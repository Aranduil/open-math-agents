import OMAStatements.S_mo_488028_c2

open Polynomial

namespace OMA.P_mo_488028_c2

open OMA.S_mo_488028_c2

/-! ### Section 1: Basic symmetries, reversal identities, and traceless-involution / Gram identities -/

lemma dt_antisymm (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j k l : Fin n) :
    dt n u v k l i j = -dt n u v i j k l := by
  unfold dt
  ring

lemma beta_ne_zero (n : ℕ) (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) :
    beta n u v ≠ 0 := by
  unfold beta
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs with h
  · exact hdt i j (ne_of_lt h)
  · exact one_ne_zero

lemma betat_ne_zero (n : ℕ) (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) :
    betat n u v ≠ 0 := by
  unfold betat
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs with h
  · exact hdt j i (ne_of_gt h)
  · exact one_ne_zero

def swapArgs {n : ℕ} (f : Fin n → Fin n → ℂ) : Fin n → Fin n → ℂ :=
  fun i j => f j i

lemma lin_swapArgs (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n) :
    lin n (swapArgs u) (swapArgs v) i j = lin n u v j i := rfl

lemma pp_swapArgs (n : ℕ) (u v : Fin n → Fin n → ℂ) (i : Fin n) :
    pp n (swapArgs u) (swapArgs v) i = pt n u v i := rfl

lemma A_swapArgs (n : ℕ) (u v : Fin n → Fin n → ℂ) :
    A n (swapArgs u) (swapArgs v) = At n u v := rfl

lemma dt_swapArgs (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j k l : Fin n) :
    dt n (swapArgs u) (swapArgs v) i j k l = dt n u v j i l k := rfl

lemma beta_swapArgs (n : ℕ) (u v : Fin n → Fin n → ℂ) :
    beta n (swapArgs u) (swapArgs v) = betat n u v := rfl

lemma D_swapArgs (n : ℕ) (u v : Fin n → Fin n → ℂ) :
    D n (swapArgs u) (swapArgs v) = Dt n u v := rfl

lemma Cr_swapArgs (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j k l : Fin n) :
    Cr n (swapArgs u) (swapArgs v) i j k l = Cr n u v i j k l := by
  unfold Cr dt swapArgs
  have h1 : (u j i * -v i j - u i j * -v j i) * (u l k * -v k l - u k l * -v l k) =
      (u i j * -v j i - u j i * -v i j) * (u k l * -v l k - u l k * -v k l) := by ring
  rw [h1, mul_comm]

lemma hdt_swapArgs (n : ℕ) (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) :
    ∀ i j : Fin n, i ≠ j → dt n (swapArgs u) (swapArgs v) i j j i ≠ 0 := by
  intro i j hij
  exact hdt j i hij.symm

lemma projMat_swapArgs (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n) :
    projMat n (swapArgs u) (swapArgs v) i j = projMat n u v j i := rfl

lemma invMat_swapArgs (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n) :
    invMat n (swapArgs u) (swapArgs v) i j = invMat n u v j i := rfl

lemma invMat_trace (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n)
    (h : dt n u v i j j i ≠ 0) :
    (invMat n u v i j).trace = 0 := by
  unfold invMat projMat
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul]
  field_simp [h]
  unfold dt
  ring

lemma invMat_sq (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n)
    (h : dt n u v i j j i ≠ 0) :
    invMat n u v i j * invMat n u v i j = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
  · unfold invMat projMat
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.reduceEq]
    field_simp [h]
    unfold dt
    ring

lemma invMat_antisymm (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n)
    (h : dt n u v i j j i ≠ 0) :
    invMat n u v j i = -invMat n u v i j := by
  have h' : dt n u v j i i j ≠ 0 := by
    rw [dt_antisymm]
    exact neg_ne_zero.mpr h
  ext r c
  fin_cases r <;> fin_cases c <;>
  · unfold invMat projMat
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    field_simp [h, h']
    unfold dt
    ring

lemma invMat_gram (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j k l : Fin n)
    (hij : dt n u v i j j i ≠ 0) (hkl : dt n u v k l l k ≠ 0) :
    (1 / 2 : ℂ) * (invMat n u v i j * invMat n u v k l).trace = 1 - 2 * Cr n u v i j k l := by
  unfold invMat projMat Cr
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ↓reduceIte, Fin.reduceEq]
  field_simp [hij, hkl]
  unfold dt
  ring

lemma projMat_eq_half_one_add_invMat (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n) :
    projMat n u v i j = (1 / 2 : ℂ) • (1 + invMat n u v i j) := by
  unfold invMat
  ext r c
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-! ### Section 2: Contraction formula `D n u v = contractionVal n (projMat n u v)` -/

def vec2 (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n) : Fin 2 → ℂ :=
  ![u i j, -v i j]

lemma projMat_mul_sympJ (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n) (r c : Fin 2) :
    (projMat n u v i j * sympJ) r c =
      vec2 n u v i j r * vec2 n u v j i c / dt n u v i j j i := by
  fin_cases r <;> fin_cases c <;>
  · unfold projMat sympJ vec2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one]
    ring

lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl
  · left; rfl
  · right; rfl

lemma prod_lin_coeff_expand {α : Type*} [DecidableEq α] (S : Finset α) (c : α → Fin 2 → ℂ)
    (k : ℕ) (hk : k ≤ S.card) :
    (∏ i ∈ S, (C (c i 0) * X + C (c i 1))).coeff (S.card - k) =
      ∑ b : { i // i ∈ S } → Fin 2,
        if (∑ i : { i // i ∈ S }, (b i).val) = k then
          ∏ i : { i // i ∈ S }, c i.1 (b i)
        else 0 := by
  have hprod : ∏ i ∈ S, (C (c i 0) * X + C (c i 1)) =
      ∑ t ∈ S.powerset, C ((∏ i ∈ t, c i 1) * (∏ i ∈ S \ t, c i 0)) * X ^ (S.card - t.card) := by
    have h1 : ∏ i ∈ S, (C (c i 0) * X + C (c i 1)) =
        ∏ i ∈ S, (C (c i 1) + C (c i 0) * X) := by
      refine Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hts : t ⊆ S := Finset.mem_powerset.mp ht
    rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod, Finset.prod_const,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hts]
    rw [← mul_assoc, ← map_mul]
  rw [hprod, finsetSum_coeff]
  have hterm : ∀ t ∈ S.powerset,
      (C ((∏ i ∈ t, c i 1) * (∏ i ∈ S \ t, c i 0)) * X ^ (S.card - t.card)).coeff (S.card - k) =
        if t.card = k then (∏ i ∈ t, c i 1) * (∏ i ∈ S \ t, c i 0) else 0 := by
    intro t ht
    have hts : t ⊆ S := Finset.mem_powerset.mp ht
    have hle : t.card ≤ S.card := Finset.card_le_card hts
    rw [coeff_C_mul_X_pow]
    have hiff : S.card - k = S.card - t.card ↔ t.card = k := by omega
    simp [hiff]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_bij (fun t _ => fun i => if i.1 ∈ t then 1 else 0) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : t₁ ⊆ S := Finset.mem_powerset.mp ht₁
    have h2 : t₂ ⊆ S := Finset.mem_powerset.mp ht₂
    ext x
    by_cases hx : x ∈ S
    · have := congr_fun heq ⟨x, hx⟩
      by_cases h1x : x ∈ t₁ <;> by_cases h2x : x ∈ t₂ <;> simp [h1x, h2x] at this ⊢
    · exact iff_of_false (fun h => hx (h1 h)) (fun h => hx (h2 h))
  · intro b _
    refine ⟨S.filter (fun x => ∃ hx : x ∈ S, b ⟨x, hx⟩ = 1), ?_, ?_⟩
    · exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    · ext ⟨x, hx⟩
      rcases fin2_eq_zero_or_one (b ⟨x, hx⟩) with h0 | h1
      · simp [hx, h0]
      · simp [hx, h1]
  · intro t ht
    have hts : t ⊆ S := Finset.mem_powerset.mp ht
    have hcard : (∑ i : { i // i ∈ S }, (if i.1 ∈ t then (1 : Fin 2) else 0).val) = t.card := by
      have h1 : (∑ i : { i // i ∈ S }, (if i.1 ∈ t then (1 : Fin 2) else 0).val) =
          ∑ i ∈ S.attach, (if i.1 ∈ t then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> rfl
      rw [h1, Finset.sum_attach S (fun x => if x ∈ t then 1 else 0)]
      simp [Finset.inter_eq_right.mpr hts]
    rw [hcard]
    split_ifs with htk
    · have hprod_eq : ∏ i : { i // i ∈ S }, c i.1 (if i.1 ∈ t then 1 else 0) =
          (∏ i ∈ t, c i 1) * (∏ i ∈ S \ t, c i 0) := by
        have h1 : ∏ i : { i // i ∈ S }, c i.1 (if i.1 ∈ t then 1 else 0) =
            ∏ x ∈ S, (if x ∈ t then c x 1 else c x 0) := by
          have h2 : (∏ i : { i // i ∈ S }, c i.1 (if i.1 ∈ t then 1 else 0)) =
              ∏ i ∈ S.attach, (if i.1 ∈ t then c i.1 1 else c i.1 0) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            split_ifs <;> rfl
          rw [h2, Finset.prod_attach S (fun x => if x ∈ t then c x 1 else c x 0)]
        rw [h1, Finset.prod_ite]
        have hf1 : S.filter (fun x => x ∈ t) = t := by
          ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hts h, h⟩⟩
        have hf2 : S.filter (fun x => x ∉ t) = S \ t := by
          ext x; simp [Finset.mem_sdiff]
        rw [hf1, hf2]
      exact hprod_eq.symm
    · rfl

lemma pp_coeff_expand (n : ℕ) (u v : Fin n → Fin n → ℂ) (j r : Fin n) :
    (pp n u v j).coeff (n - 1 - r.val) =
      ∑ b : { i : Fin n // j ≠ i } → Fin 2,
        if (∑ i : { i : Fin n // j ≠ i }, (b i).val) = r.val then
          ∏ i : { i : Fin n // j ≠ i }, vec2 n u v j i.1 (b i)
        else 0 := by
  have hpp : pp n u v j =
      ∏ i ∈ Finset.univ.erase j, (C (vec2 n u v j i 0) * X + C (vec2 n u v j i 1)) := by
    unfold pp lin vec2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp only [hij, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_neg, sub_eq_add_neg]
  have hcard : (Finset.univ.erase j).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  have hr : r.val ≤ (Finset.univ.erase j).card := by
    rw [hcard]; omega
  rw [hpp, ← hcard, prod_lin_coeff_expand (Finset.univ.erase j) (fun i => vec2 n u v j i) r.val hr]
  let e : { i // i ∈ Finset.univ.erase j } ≃ { i : Fin n // j ≠ i } :=
    { toFun := fun x => ⟨x.1, (Finset.ne_of_mem_erase x.2).symm⟩
      invFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2.symm, Finset.mem_univ _⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin 2))) _ _ fun b => ?_
  have hsum : (∑ i : { i // i ∈ Finset.univ.erase j }, (b i).val) =
      ∑ i : { i : Fin n // j ≠ i }, ((Equiv.arrowCongr e (Equiv.refl (Fin 2)) b) i).val := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    simp [Equiv.arrowCongr_apply]
  have hprod : (∏ i : { i // i ∈ Finset.univ.erase j }, vec2 n u v j i.1 (b i)) =
      ∏ i : { i : Fin n // j ≠ i }, vec2 n u v j i.1 ((Equiv.arrowCongr e (Equiv.refl (Fin 2)) b) i) := by
    refine Fintype.prod_equiv e _ _ fun x => ?_
    simp [Equiv.arrowCongr_apply, e]
  rw [hsum, hprod]

lemma D_eq_contractionVal (n : ℕ) (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) :
    D n u v = contractionVal n (projMat n u v) := by
  have hbeta : beta n u v ≠ 0 := beta_ne_zero n u v hdt
  unfold D
  rw [div_eq_iff hbeta, Matrix.det_apply]
  have hdet_eq :
      (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ j : Fin n, A n u v (σ j) j) =
      ∑ a : { p : Fin n × Fin n // p.1 ≠ p.2 } → Fin 2,
        if h : ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n,
            (σ j).val = ∑ i : Fin n, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0
        then
          (Equiv.Perm.sign (Classical.choose h) : ℂ) *
            ∏ j : Fin n, ∏ i : Fin n,
              if hij : j ≠ i then vec2 n u v j i (a ⟨(j, i), hij⟩) else 1
        else 0 := by
    let eRows : (∀ j : Fin n, { i : Fin n // j ≠ i } → Fin 2) ≃
        ({ p : Fin n × Fin n // p.1 ≠ p.2 } → Fin 2) :=
      { toFun := fun B p => B p.1.1 ⟨p.1.2, p.2⟩
        invFun := fun a j i => a ⟨(j, i.1), i.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hstep1 : ∀ σ : Equiv.Perm (Fin n),
        (∏ j : Fin n, A n u v (σ j) j) =
          ∑ a : { p : Fin n × Fin n // p.1 ≠ p.2 } → Fin 2,
            if ∀ j : Fin n,
                (σ j).val = ∑ i : Fin n, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0
            then
              ∏ j : Fin n, ∏ i : Fin n,
                if hij : j ≠ i then vec2 n u v j i (a ⟨(j, i), hij⟩) else 1
            else 0 := by
      intro σ
      have hA : ∀ j : Fin n, A n u v (σ j) j =
          ∑ b : { i : Fin n // j ≠ i } → Fin 2,
            if (∑ i : { i : Fin n // j ≠ i }, (b i).val) = (σ j).val then
              ∏ i : { i : Fin n // j ≠ i }, vec2 n u v j i.1 (b i)
            else 0 := fun j => pp_coeff_expand n u v j (σ j)
      simp_rw [hA]
      rw [Fintype.prod_sum]
      refine Fintype.sum_equiv eRows _ _ fun B => ?_
      have hrowsum : ∀ j : Fin n,
          (∑ i : { i : Fin n // j ≠ i }, (B j i).val) =
            ∑ i : Fin n, if hij : j ≠ i then (eRows B ⟨(j, i), hij⟩).val else 0 := by
        intro j
        symm
        rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun i _ => ⟨i.1, (Finset.mem_filter.mp i.2).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ heq
          exact Subtype.ext (Subtype.mk.inj heq)
        · intro y _
          exact ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        · intro _ _; rfl
      have hrowprod : ∀ j : Fin n,
          (∏ i : { i : Fin n // j ≠ i }, vec2 n u v j i.1 (B j i)) =
            ∏ i : Fin n, if hij : j ≠ i then vec2 n u v j i (eRows B ⟨(j, i), hij⟩) else 1 := by
        intro j
        symm
        rw [Finset.prod_dite, Finset.prod_const_one, mul_one]
        refine Finset.prod_bij (fun i _ => ⟨i.1, (Finset.mem_filter.mp i.2).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ heq
          exact Subtype.ext (Subtype.mk.inj heq)
        · intro y _
          exact ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        · intro _ _; rfl
      by_cases hall : ∀ j : Fin n,
          (σ j).val = ∑ i : Fin n, if hij : j ≠ i then (eRows B ⟨(j, i), hij⟩).val else 0
      · rw [if_pos hall]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hrowsum j, if_pos (hall j).symm, hrowprod j]
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨j₀, hj₀⟩
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [hrowsum j₀, if_neg (Ne.symm hj₀)]
    simp_rw [hstep1, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n,
        (σ j).val = ∑ i : Fin n, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0
    · rw [dif_pos h]
      set σ₀ := Classical.choose h
      have hσ₀ : ∀ j : Fin n,
          (σ₀ j).val = ∑ i : Fin n, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0 :=
        Classical.choose_spec h
      rw [Finset.sum_eq_single σ₀]
      · rw [if_pos hσ₀]
      · intro σ _ hne
        have hnot : ¬ ∀ j : Fin n,
            (σ j).val = ∑ i : Fin n, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0 := by
          intro hσ
          apply hne
          ext j
          exact (hσ j).trans (hσ₀ j).symm
        rw [if_neg hnot, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ σ₀)).elim
    · rw [dif_neg h]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hnot : ¬ ∀ j : Fin n,
          (σ j).val = ∑ i : Fin n, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0 :=
        fun hσ => h ⟨σ, hσ⟩
      rw [if_neg hnot, mul_zero]
  rw [hdet_eq]
  unfold contractionVal
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [mul_assoc]
    congr 1
    unfold beta
    rw [← Finset.prod_mul_distrib]
    have hpair :
        (∏ i : Fin n,
          (∏ j : Fin n,
            if hij : i < j then
              (projMat n u v i j * sympJ) (a ⟨(i, j), ne_of_lt hij⟩) (a ⟨(j, i), ne_of_gt hij⟩)
            else 1) *
          (∏ j : Fin n, if i < j then dt n u v i j j i else 1)) =
        ∏ i : Fin n, ∏ j : Fin n,
          if hij : i < j then
            vec2 n u v i j (a ⟨(i, j), ne_of_lt hij⟩) * vec2 n u v j i (a ⟨(j, i), ne_of_gt hij⟩)
          else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hij
      · rw [projMat_mul_sympJ, div_mul_cancel₀ _ (hdt i j (ne_of_lt hij))]
      · ring
    rw [hpair]
    have hsplit :
        (∏ j : Fin n, ∏ i : Fin n,
          if hij : j ≠ i then vec2 n u v j i (a ⟨(j, i), hij⟩) else 1) =
        (∏ j : Fin n, ∏ i : Fin n,
          if hij : j < i then vec2 n u v j i (a ⟨(j, i), ne_of_lt hij⟩) else 1) *
        (∏ j : Fin n, ∏ i : Fin n,
          if hij : i < j then vec2 n u v j i (a ⟨(j, i), ne_of_gt hij⟩) else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · simp [ne_of_lt hlt, hlt, not_lt_of_gt hlt]
      · simp
      · simp [ne_of_gt hgt, hgt, not_lt_of_gt hgt]
    rw [hsplit]
    have hswap :
        (∏ j : Fin n, ∏ i : Fin n,
          if hij : i < j then vec2 n u v j i (a ⟨(j, i), ne_of_gt hij⟩) else 1) =
        ∏ i : Fin n, ∏ j : Fin n,
          if hij : i < j then vec2 n u v j i (a ⟨(j, i), ne_of_gt hij⟩) else 1 :=
      Finset.prod_comm
    rw [hswap, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> ring
  · ring

lemma Dt_eq_contractionVal (n : ℕ) (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) :
    Dt n u v = contractionVal n (fun i j => projMat n u v j i) := by
  rw [← D_swapArgs, D_eq_contractionVal n (swapArgs u) (swapArgs v) (hdt_swapArgs n u v hdt)]
  rfl

/-! ### Section 3: Traceless `2 x 2` matrix identities (`sl_2(C)`) -/

lemma sl2_triple_prod (X Y Z : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.trace = 0) (hY : Y.trace = 0) (hZ : Z.trace = 0) :
    X * Y * Z =
      ((1 / 2 : ℂ) * (X * Y * Z).trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((1 / 2 : ℂ) * (X * Y).trace) • Z -
      ((1 / 2 : ℂ) * (X * Z).trace) • Y +
      ((1 / 2 : ℂ) * (Y * Z).trace) • X := by
  have hX' : X 1 1 = -X 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hX
    linear_combination hX
  have hY' : Y 1 1 = -Y 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hY
    linear_combination hY
  have hZ' : Z 1 1 = -Z 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hZ
    linear_combination hZ
  ext r c
  fin_cases r <;> fin_cases c <;>
  · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.one_apply, smul_eq_mul,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, hX', hY', hZ']
    ring

lemma sl2_triple_trace_mul (A B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ∀ i, (A i).trace = 0) (hB : ∀ i, (B i).trace = 0) :
    ((1 / 2 : ℂ) * (A 0 * A 1 * A 2).trace) * ((1 / 2 : ℂ) * (B 0 * B 1 * B 2).trace) =
      -(Matrix.of fun i j : Fin 3 => (1 / 2 : ℂ) * (A i * B j).trace).det := by
  have hA' : ∀ i : Fin 3, A i 1 1 = -A i 0 0 := fun i => by
    have hi := hA i
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hi
    linear_combination hi
  have hB' : ∀ i : Fin 3, B i 1 1 = -B i 0 0 := fun i => by
    have hi := hB i
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hi
    linear_combination hi
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    hA', hB']
  ring

/-! ### Section 4: Explicit closed forms for `n = 2`, `n = 3`, and `n = 4` -/

lemma clause3_n2 (u v : Fin 2 → Fin 2 → ℂ)
    (hdt : ∀ i j : Fin 2, i ≠ j → dt 2 u v i j j i ≠ 0) :
    D 2 u v = 1 ∧ Dt 2 u v = 1 := by
  have h01 : dt 2 u v 0 1 1 0 ≠ 0 := hdt 0 1 (by decide)
  have h10 : dt 2 u v 1 0 0 1 ≠ 0 := hdt 1 0 (by decide)
  constructor
  · unfold D A pp lin beta
    rw [Matrix.det_fin_two]
    simp [Fin.prod_univ_two, coeff_C]
    field_simp [h01]
    unfold dt
    ring
  · unfold Dt At pt lin betat
    rw [Matrix.det_fin_two]
    simp [Fin.prod_univ_two, coeff_C]
    field_simp [h10]
    unfold dt
    ring

lemma clause4_n3 (u v : Fin 3 → Fin 3 → ℂ)
    (hdt : ∀ i j : Fin 3, i ≠ j → dt 3 u v i j j i ≠ 0) :
    let g01 : ℂ := 1 - 2 * Cr 3 u v 0 1 0 2
    let g02 : ℂ := 1 - 2 * Cr 3 u v 0 1 1 2
    let g12 : ℂ := 1 - 2 * Cr 3 u v 0 2 1 2
    let L3 : ℂ := 3 + g01 - g02 + g12
    D 3 u v + Dt 3 u v = L3 / 2 ∧
    D 3 u v * Dt 3 u v =
      (L3 ^ 2 + (1 + 2 * g01 * g02 * g12 - g01 ^ 2 - g02 ^ 2 - g12 ^ 2)) / 16 := by
  have h01 : dt 3 u v 0 1 1 0 ≠ 0 := hdt 0 1 (by decide)
  have h02 : dt 3 u v 0 2 2 0 ≠ 0 := hdt 0 2 (by decide)
  have h12 : dt 3 u v 1 2 2 1 ≠ 0 := hdt 1 2 (by decide)
  set R0 := invMat 3 u v 0 1
  set R1 := invMat 3 u v 0 2
  set R2 := invMat 3 u v 1 2
  have hR0t : R0.trace = 0 := invMat_trace 3 u v 0 1 h01
  have hR1t : R1.trace = 0 := invMat_trace 3 u v 0 2 h02
  have hR2t : R2.trace = 0 := invMat_trace 3 u v 1 2 h12
  have hR0sq : R0 * R0 = 1 := invMat_sq 3 u v 0 1 h01
  have hR1sq : R1 * R1 = 1 := invMat_sq 3 u v 0 2 h02
  have hR2sq : R2 * R2 = 1 := invMat_sq 3 u v 1 2 h12
  have hg01 : 1 - 2 * Cr 3 u v 0 1 0 2 = (1 / 2 : ℂ) * (R0 * R1).trace :=
    (invMat_gram 3 u v 0 1 0 2 h01 h02).symm
  have hg02 : 1 - 2 * Cr 3 u v 0 1 1 2 = (1 / 2 : ℂ) * (R0 * R2).trace :=
    (invMat_gram 3 u v 0 1 1 2 h01 h12).symm
  have hg12 : 1 - 2 * Cr 3 u v 0 2 1 2 = (1 / 2 : ℂ) * (R1 * R2).trace :=
    (invMat_gram 3 u v 0 2 1 2 h02 h12).symm
  set t3 : ℂ := (1 / 2 : ℂ) * (R0 * R1 * R2).trace
  have hD3 : D 3 u v = (3 + (1 - 2 * Cr 3 u v 0 1 0 2) - (1 - 2 * Cr 3 u v 0 1 1 2) +
      (1 - 2 * Cr 3 u v 0 2 1 2) + t3) / 4 := by
    rw [hg01, hg02, hg12]
    dsimp only [t3, R0, R1, R2]
    unfold D A pp lin beta invMat projMat
    rw [Matrix.det_fin_three]
    simp [Fin.prod_univ_three, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      coeff_mul, coeff_C, Finset.Nat.sum_antidiagonal_succ]
    field_simp [h01, h02, h12]
    unfold dt
    ring
  have hDt3 : Dt 3 u v = (3 + (1 - 2 * Cr 3 u v 0 1 0 2) - (1 - 2 * Cr 3 u v 0 1 1 2) +
      (1 - 2 * Cr 3 u v 0 2 1 2) - t3) / 4 := by
    rw [hg01, hg02, hg12]
    dsimp only [t3, R0, R1, R2]
    have h10 : dt 3 u v 1 0 0 1 ≠ 0 := hdt 1 0 (by decide)
    have h20 : dt 3 u v 2 0 0 2 ≠ 0 := hdt 2 0 (by decide)
    have h21 : dt 3 u v 2 1 1 2 ≠ 0 := hdt 2 1 (by decide)
    unfold Dt At pt lin betat invMat projMat
    rw [Matrix.det_fin_three]
    simp [Fin.prod_univ_three, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      coeff_mul, coeff_C, Finset.Nat.sum_antidiagonal_succ]
    field_simp [h01, h02, h12, h10, h20, h21]
    unfold dt
    ring
  have ht3_sq : t3 ^ 2 = -(1 + 2 * ((1 / 2 : ℂ) * (R0 * R1).trace) *
      ((1 / 2 : ℂ) * (R0 * R2).trace) * ((1 / 2 : ℂ) * (R1 * R2).trace) -
      ((1 / 2 : ℂ) * (R0 * R1).trace) ^ 2 -
      ((1 / 2 : ℂ) * (R0 * R2).trace) ^ 2 -
      ((1 / 2 : ℂ) * (R1 * R2).trace) ^ 2) := by
    let Rvec : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![R0, R1, R2]
    have htr : ∀ i : Fin 3, (Rvec i).trace = 0 := by
      intro i; fin_cases i <;> assumption
    have hmul := sl2_triple_trace_mul Rvec Rvec htr htr
    have hR0v : Rvec 0 = R0 := rfl
    have hR1v : Rvec 1 = R1 := rfl
    have hR2v : Rvec 2 = R2 := rfl
    have hsq_eq : t3 ^ 2 = ((1 / 2 : ℂ) * (Rvec 0 * Rvec 1 * Rvec 2).trace) *
        ((1 / 2 : ℂ) * (Rvec 0 * Rvec 1 * Rvec 2).trace) := by
      rw [hR0v, hR1v, hR2v]; ring
    rw [hsq_eq, hmul, Matrix.det_fin_three]
    have h00 : (1 / 2 : ℂ) * (R0 * R0).trace = 1 := by
      rw [hR0sq]; simp [Matrix.trace]
    have h11 : (1 / 2 : ℂ) * (R1 * R1).trace = 1 := by
      rw [hR1sq]; simp [Matrix.trace]
    have h22 : (1 / 2 : ℂ) * (R2 * R2).trace = 1 := by
      rw [hR2sq]; simp [Matrix.trace]
    have h10 : (R1 * R0).trace = (R0 * R1).trace := Matrix.trace_mul_comm R1 R0
    have h20 : (R2 * R0).trace = (R0 * R2).trace := Matrix.trace_mul_comm R2 R0
    have h21 : (R2 * R1).trace = (R1 * R2).trace := Matrix.trace_mul_comm R2 R1
    simp only [Matrix.of_apply, hR0v, hR1v, hR2v, h00, h11, h22, h10, h20, h21]
    ring
  dsimp only
  rw [hD3, hDt3]
  constructor
  · ring
  · rw [hg01, hg02, hg12] at *
    linear_combination -ht3_sq / 16

/-! #### Explicit `n = 4` formula via `contractionVal 4` and 6-edge multilinearity -/

structure EdgeVec where
  z : ℂ
  a : ℂ
  b : ℂ
  c : ℂ

def bit4 (σ : Equiv.Perm (Fin 4)) (x y : Fin 4) (i j : Fin 4) : Fin 2 :=
  if σ i = 0 then 0
  else if σ i = 3 then 1
  else if σ i = 1 then (if j = x then 1 else 0)
  else (if j = y then 0 else 1)

lemma fin4_card_ne (j : Fin 4) : (∑ i : Fin 4, if j ≠ i then 1 else 0) = 3 := by
  fin_cases j <;> decide

lemma fin4_card_ne2 (j y : Fin 4) (hjy : j ≠ y) :
    (∑ i : Fin 4, if i = j ∨ i = y then 0 else 1) = 2 := by
  fin_cases j <;> fin_cases y <;> first | exact (hjy rfl).elim | decide

lemma fin4_card_ne3 (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ k : Fin 4, if k ≠ a ∧ k ≠ b ∧ k ≠ c then 1 else 0) ≤ 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact (hab rfl).elim | exact (hac rfl).elim | exact (hbc rfl).elim | decide

lemma bit4_rowSum (σ : Equiv.Perm (Fin 4)) (x y : Fin 4)
    (hx : x ≠ σ.symm 1) (hy : y ≠ σ.symm 2) (j : Fin 4) :
    (∑ i : Fin 4, if j ≠ i then (bit4 σ x y j i).val else 0) = (σ j).val := by
  have hx' : σ j = 1 → j ≠ x := fun h => by
    intro heq; apply hx; subst heq; exact (σ.symm_apply_eq.mpr h.symm).symm
  have hy' : σ j = 2 → j ≠ y := fun h => by
    intro heq; apply hy; subst heq; exact (σ.symm_apply_eq.mpr h.symm).symm
  generalize hs : σ j = s
  fin_cases s
  · change σ j = 0 at hs; simp [bit4, hs]
  · change σ j = 1 at hs
    have hjx : j ≠ x := hx' hs
    have h1 : ∀ i : Fin 4, (if j ≠ i then (bit4 σ x y j i).val else 0) = if i = x then 1 else 0 := by
      intro i
      by_cases hix : i = x
      · subst hix; simp [bit4, hs, hjx]
      · simp [bit4, hs, hix]
    simp_rw [h1]
    simp
  · change σ j = 2 at hs
    have hjy : j ≠ y := hy' hs
    have h2 : ∀ i : Fin 4, (if j ≠ i then (bit4 σ x y j i).val else 0) =
        if i = j ∨ i = y then 0 else 1 := by
      intro i
      by_cases hij : j = i
      · subst hij; simp
      · by_cases hiy : i = y
        · subst hiy; simp [bit4, hs, hij]
        · simp [bit4, hs, hij, Ne.symm hij, hiy]
    simp_rw [h2]
    exact fin4_card_ne2 j y hjy
  · change σ j = 3 at hs
    have h3 : ∀ i : Fin 4, (if j ≠ i then (bit4 σ x y j i).val else 0) = if i = j then 0 else 1 := by
      intro i
      by_cases hij : i = j
      · subst hij; simp
      · simp [bit4, hs, hij, Ne.symm hij]
    simp_rw [h3]
    fin_cases j <;> decide

lemma rowSum4_unique_bits (a : { p : Fin 4 × Fin 4 // p.1 ≠ p.2 } → Fin 2)
    (σ : Equiv.Perm (Fin 4))
    (hσ : ∀ j : Fin 4, (σ j).val = ∑ i : Fin 4, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0) :
    ∃! xy : { x : Fin 4 // x ≠ σ.symm 1 } × { y : Fin 4 // y ≠ σ.symm 2 },
      ∀ p : { p : Fin 4 × Fin 4 // p.1 ≠ p.2 }, a p = bit4 σ xy.1.1 xy.2.1 p.1.1 p.1.2 := by
  have hrow0 : ∀ j : Fin 4, σ j = 0 → ∀ (i : Fin 4) (hij : j ≠ i), a ⟨(j, i), hij⟩ = 0 := by
    intro j hj i hij
    have hs := hσ j
    rw [hj] at hs
    have hzero : ∀ k ∈ Finset.univ, (if hjk : j ≠ k then (a ⟨(j, k), hjk⟩).val else 0) = 0 :=
      Finset.sum_eq_zero_iff.mp hs.symm
    have hi := hzero i (Finset.mem_univ i)
    rw [dif_pos hij] at hi
    exact Fin.ext hi
  have hrow3 : ∀ j : Fin 4, σ j = 3 → ∀ (i : Fin 4) (hij : j ≠ i), a ⟨(j, i), hij⟩ = 1 := by
    intro j hj i hij
    have hs := hσ j
    rw [hj] at hs
    have hle : ∀ k : Fin 4, (if hjk : j ≠ k then (a ⟨(j, k), hjk⟩).val else 0) ≤
        if j ≠ k then 1 else 0 := by
      intro k; split_ifs
      · exact Nat.le_of_lt_succ (a _).isLt
      · exact le_rfl
    have hsum1 : (∑ k : Fin 4, if j ≠ k then 1 else 0) = 3 := fin4_card_ne j
    by_contra hne
    have h0 : (a ⟨(j, i), hij⟩).val = 0 := by
      rcases fin2_eq_zero_or_one (a ⟨(j, i), hij⟩) with h | h
      · exact congrArg Fin.val h
      · exact (hne h).elim
    have hlt : (∑ k : Fin 4, if hjk : j ≠ k then (a ⟨(j, k), hjk⟩).val else 0) <
        ∑ k : Fin 4, if j ≠ k then 1 else 0 := by
      refine Finset.sum_lt_sum (fun k _ => hle k) ⟨i, Finset.mem_univ i, ?_⟩
      simp [hij, h0]
    omega
  have hrow1 : ∃! x : { x : Fin 4 // x ≠ σ.symm 1 },
      ∀ (i : Fin 4) (hij : σ.symm 1 ≠ i), a ⟨(σ.symm 1, i), hij⟩ = if i = x.1 then 1 else 0 := by
    set j := σ.symm 1
    have hs := hσ j
    have hσj : σ j = 1 := σ.apply_symm_apply 1
    rw [hσj] at hs
    have hex : ∃ x : Fin 4, ∃ hne : j ≠ x, a ⟨(j, x), hne⟩ = 1 := by
      by_contra hno
      push Not at hno
      have hzero : (∑ i : Fin 4, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hij
        · rcases fin2_eq_zero_or_one (a ⟨(j, i), hij⟩) with h0 | h1
          · rw [h0]; rfl
          · exact (hno i hij h1).elim
        · rfl
      omega
    rcases hex with ⟨x₀, hjx₀, hx₀1⟩
    refine ⟨⟨x₀, hjx₀.symm⟩, ?_, ?_⟩
    · intro i hij
      by_cases hix : i = x₀
      · subst hix; simp [hx₀1]
      · simp only [hix, ↓reduceIte]
        rcases fin2_eq_zero_or_one (a ⟨(j, i), hij⟩) with h0 | h1
        · exact h0
        · exfalso
          have hsub : ({x₀, i} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset hsub
            (f := fun k => if hjk : j ≠ k then (a ⟨(j, k), hjk⟩).val else 0)
          rw [Finset.sum_pair (Ne.symm hix), dif_pos hjx₀, dif_pos hij, hx₀1, h1] at hle
          change 1 + 1 ≤ _ at hle
          omega
    · rintro ⟨x, hx⟩ hax
      have h1 := hax x₀ hjx₀
      rw [hx₀1] at h1
      have hxeq : x₀ = x := by
        by_contra hne
        simp [hne] at h1
      exact Subtype.ext hxeq.symm
  have hrow2 : ∃! y : { y : Fin 4 // y ≠ σ.symm 2 },
      ∀ (i : Fin 4) (hij : σ.symm 2 ≠ i), a ⟨(σ.symm 2, i), hij⟩ = if i = y.1 then 0 else 1 := by
    set j := σ.symm 2
    have hs := hσ j
    have hσj : σ j = 2 := σ.apply_symm_apply 2
    rw [hσj] at hs
    have hex : ∃ y : Fin 4, ∃ hne : j ≠ y, a ⟨(j, y), hne⟩ = 0 := by
      by_contra hno
      push Not at hno
      have hall1 : ∀ i : Fin 4, (if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0) =
          if j ≠ i then 1 else 0 := by
        intro i; split_ifs with hij
        · rcases fin2_eq_zero_or_one (a ⟨(j, i), hij⟩) with h0 | h1
          · exact (hno i hij h0).elim
          · rw [h1]; rfl
        · rfl
      have hsum3 : (∑ i : Fin 4, if j ≠ i then 1 else 0) = 3 := fin4_card_ne j
      simp_rw [hall1] at hs
      omega
    rcases hex with ⟨y₀, hjy₀, hy₀0⟩
    refine ⟨⟨y₀, hjy₀.symm⟩, ?_, ?_⟩
    · intro i hij
      by_cases hiy : i = y₀
      · subst hiy; simp [hy₀0]
      · simp only [hiy, ↓reduceIte]
        rcases fin2_eq_zero_or_one (a ⟨(j, i), hij⟩) with h0 | h1
        · exfalso
          have hle : (∑ k : Fin 4, if hjk : j ≠ k then (a ⟨(j, k), hjk⟩).val else 0) ≤
              ∑ k : Fin 4, if k ≠ j ∧ k ≠ y₀ ∧ k ≠ i then 1 else 0 := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hkj : k = j
            · subst hkj; simp
            · by_cases hky : k = y₀
              · subst hky; simp [hjy₀, hy₀0]
              · by_cases hki : k = i
                · subst hki; simp [hij, h0]
                · simp [hkj, Ne.symm hkj, hky, hki]; exact Nat.le_of_lt_succ (a _).isLt
          have hsum1 : (∑ k : Fin 4, if k ≠ j ∧ k ≠ y₀ ∧ k ≠ i then 1 else 0) ≤ 1 :=
            fin4_card_ne3 j y₀ i hjy₀ hij (Ne.symm hiy)
          omega
        · exact h1
    · rintro ⟨y, hy⟩ hay
      have h0 := hay y₀ hjy₀
      rw [hy₀0] at h0
      have hyeq : y₀ = y := by
        by_contra hne
        simp [hne] at h0
      exact Subtype.ext hyeq.symm
  rcases hrow1 with ⟨x, hx, hx_uniq⟩
  rcases hrow2 with ⟨y, hy, hy_uniq⟩
  refine ⟨(x, y), ?_, ?_⟩
  · rintro ⟨⟨i, j⟩, hij⟩
    generalize hs : σ i = s
    fin_cases s
    · change σ i = 0 at hs
      simp only [bit4, hs, ↓reduceIte]; exact hrow0 i hs j hij
    · change σ i = 1 at hs
      have hi : i = σ.symm 1 := by rw [← σ.symm_apply_apply i, hs]
      subst hi
      simp only [bit4, hs, ↓reduceIte, Fin.reduceEq]
      exact hx j hij
    · change σ i = 2 at hs
      have hi : i = σ.symm 2 := by rw [← σ.symm_apply_apply i, hs]
      subst hi
      simp only [bit4, hs, ↓reduceIte, Fin.reduceEq]
      exact hy j hij
    · change σ i = 3 at hs
      simp only [bit4, hs, ↓reduceIte, Fin.reduceEq]; exact hrow3 i hs j hij
  · rintro ⟨x', y'⟩ hxy'
    refine Prod.ext ?_ ?_
    · exact hx_uniq x' (fun i hij => by
        have hp := hxy' ⟨(σ.symm 1, i), hij⟩
        simp only [bit4, Equiv.apply_symm_apply, Fin.reduceEq, ↓reduceIte] at hp
        exact hp)
    · exact hy_uniq y' (fun i hij => by
        have hp := hxy' ⟨(σ.symm 2, i), hij⟩
        simp only [bit4, Equiv.apply_symm_apply, Fin.reduceEq, ↓reduceIte] at hp
        exact hp)

/-- Explicit 24-element list of all permutations of `Fin 4` paired with their signs. -/
def perm4List : List (Equiv.Perm (Fin 4) × ℤ) :=
  let s3 : List (Equiv.Perm (Fin 4) × ℤ) :=
    [ (1, 1),
      (Equiv.swap 0 1, -1),
      (Equiv.swap 0 2, -1),
      (Equiv.swap 1 2, -1),
      (Equiv.swap 0 1 * Equiv.swap 1 2, 1),
      (Equiv.swap 1 2 * Equiv.swap 0 1, 1) ]
  let cosets : List (Equiv.Perm (Fin 4) × ℤ) :=
    [ (1, 1),
      (Equiv.swap 0 3, -1),
      (Equiv.swap 1 3, -1),
      (Equiv.swap 2 3, -1) ]
  cosets.flatMap fun (c, sc) => s3.map fun (p, sp) => (c * p, sc * sp)

lemma perm4List_nodup : (perm4List.map Prod.fst).Nodup := by decide

lemma perm4List_length : (perm4List.map Prod.fst).length = Fintype.card (Equiv.Perm (Fin 4)) := by
  decide

lemma perm4List_signs : ∀ p ∈ perm4List, (Equiv.Perm.sign p.1 : ℤ) = p.2 := by
  intro p hp
  simp only [perm4List, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with ⟨⟨c, sc⟩, hc, ⟨q, sq⟩, hq, rfl⟩
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp

lemma sum_perm4_eq_list (f : Equiv.Perm (Fin 4) → ℂ) :
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * f σ) =
      (perm4List.map fun p => (p.2 : ℂ) * f p.1).sum := by
  have huniv : (perm4List.map Prod.fst).toFinset = (Finset.univ : Finset (Equiv.Perm (Fin 4))) := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup perm4List_nodup, perm4List_length]
  rw [← huniv, List.sum_toFinset _ perm4List_nodup, List.map_map]
  congr 1

/-- Concrete 24-element table `(σ 0, σ 1, σ 2, σ 3, σ⁻¹ 1, σ⁻¹ 2, sign)` matching `perm4List`. -/
def perm4Data : List (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × ℤ) :=
  [ (0, 1, 2, 3, 1, 2, 1),
    (1, 0, 2, 3, 0, 2, -1),
    (2, 1, 0, 3, 1, 0, -1),
    (0, 2, 1, 3, 2, 1, -1),
    (1, 2, 0, 3, 0, 1, 1),
    (2, 0, 1, 3, 2, 0, 1),
    (3, 1, 2, 0, 1, 2, -1),
    (1, 3, 2, 0, 0, 2, 1),
    (2, 1, 3, 0, 1, 0, 1),
    (3, 2, 1, 0, 2, 1, 1),
    (1, 2, 3, 0, 0, 1, -1),
    (2, 3, 1, 0, 2, 0, -1),
    (0, 3, 2, 1, 3, 2, -1),
    (3, 0, 2, 1, 3, 2, 1),
    (2, 3, 0, 1, 3, 0, 1),
    (0, 2, 3, 1, 3, 1, 1),
    (3, 2, 0, 1, 3, 1, -1),
    (2, 0, 3, 1, 3, 0, -1),
    (0, 1, 3, 2, 1, 3, -1),
    (1, 0, 3, 2, 0, 3, 1),
    (3, 1, 0, 2, 1, 3, 1),
    (0, 3, 1, 2, 2, 3, 1),
    (1, 3, 0, 2, 0, 3, -1),
    (3, 0, 1, 2, 2, 3, -1) ]

lemma perm4List_map_eq_data :
    perm4List.map (fun p => (p.1 0, p.1 1, p.1 2, p.1 3, p.1.symm 1, p.1.symm 2, p.2)) =
      perm4Data :=
  rfl

def bit4D (p0 p1 p2 p3 x y i j : Fin 4) : Fin 2 :=
  let si := match i.val with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3
  if si = 0 then 0
  else if si = 3 then 1
  else if si = 1 then (if j = x then 1 else 0)
  else (if j = y then 0 else 1)

lemma bit4D_eq_bit4 (σ : Equiv.Perm (Fin 4)) (x y i j : Fin 4) :
    bit4D (σ 0) (σ 1) (σ 2) (σ 3) x y i j = bit4 σ x y i j := by
  fin_cases i <;> rfl

/-- Concrete 216-tuple list built purely from `Fin 4` literals (no `Equiv.Perm` reduction). -/
def tuples216 : List (ℤ × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ×
    (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  perm4Data.flatMap fun (p0, p1, p2, p3, inv1, inv2, sgn) =>
    (([0, 1, 2, 3] : List (Fin 4)).filter (· ≠ inv1)).flatMap fun x =>
      (([0, 1, 2, 3] : List (Fin 4)).filter (· ≠ inv2)).map fun y =>
        (sgn,
          (bit4D p0 p1 p2 p3 x y 0 1, bit4D p0 p1 p2 p3 x y 1 0),
          (bit4D p0 p1 p2 p3 x y 0 2, bit4D p0 p1 p2 p3 x y 2 0),
          (bit4D p0 p1 p2 p3 x y 0 3, bit4D p0 p1 p2 p3 x y 3 0),
          (bit4D p0 p1 p2 p3 x y 1 2, bit4D p0 p1 p2 p3 x y 2 1),
          (bit4D p0 p1 p2 p3 x y 1 3, bit4D p0 p1 p2 p3 x y 3 1),
          (bit4D p0 p1 p2 p3 x y 2 3, bit4D p0 p1 p2 p3 x y 3 2))

def sum4M (M0 M1 M2 M3 M4 M5 : Fin 2 → Fin 2 → ℂ) : ℂ :=
  (tuples216.map fun t =>
    (t.1 : ℂ) *
      M0 t.2.1.1 t.2.1.2 *
      M1 t.snd.snd.fst.fst t.snd.snd.fst.snd *
      M2 t.snd.snd.snd.fst.fst t.snd.snd.snd.fst.snd *
      M3 t.snd.snd.snd.snd.fst.fst t.snd.snd.snd.snd.fst.snd *
      M4 t.snd.snd.snd.snd.snd.fst.fst t.snd.snd.snd.snd.snd.fst.snd *
      M5 t.snd.snd.snd.snd.snd.snd.fst t.snd.snd.snd.snd.snd.snd.snd).sum

lemma list_sum_flatMap_C {α β : Type*} (l : List α) (f : α → List β) (g : β → ℂ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

lemma list_mul_sum_C {α : Type*} (k : ℂ) (l : List α) (f : α → ℂ) :
    k * (l.map f).sum = (l.map fun x => k * f x).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [mul_add, ih]

lemma sum_subtype_ne_eq_list (a : Fin 4) (f : Fin 4 → ℂ) :
    (∑ x : { x : Fin 4 // x ≠ a }, f x.1) =
      ((([0, 1, 2, 3] : List (Fin 4)).filter (· ≠ a)).map f).sum := by
  have h1 : (∑ x : { x : Fin 4 // x ≠ a }, f x.1) = ∑ x ∈ Finset.univ.erase a, f x := by
    symm
    refine Finset.sum_bij (fun x hx => ⟨x, Finset.ne_of_mem_erase hx⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro y _; exact ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩
    · intro _ _; rfl
  rw [h1]
  have hnd : (([0, 1, 2, 3] : List (Fin 4)).filter (· ≠ a)).Nodup := by fin_cases a <;> decide
  have hset : (([0, 1, 2, 3] : List (Fin 4)).filter (· ≠ a)).toFinset = Finset.univ.erase a := by
    fin_cases a <;> decide
  rw [← hset, List.sum_toFinset _ hnd]

lemma contractionVal4_eq_sum4M (P : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    (64 : ℂ) * contractionVal 4 P =
      sum4M
        (fun r c => 2 * (P 0 1 * sympJ) r c)
        (fun r c => 2 * (P 0 2 * sympJ) r c)
        (fun r c => 2 * (P 0 3 * sympJ) r c)
        (fun r c => 2 * (P 1 2 * sympJ) r c)
        (fun r c => 2 * (P 1 3 * sympJ) r c)
        (fun r c => 2 * (P 2 3 * sympJ) r c) := by
  set M0 := fun r c => 2 * (P 0 1 * sympJ) r c
  set M1 := fun r c => 2 * (P 0 2 * sympJ) r c
  set M2 := fun r c => 2 * (P 0 3 * sympJ) r c
  set M3 := fun r c => 2 * (P 1 2 * sympJ) r c
  set M4 := fun r c => 2 * (P 1 3 * sympJ) r c
  set M5 := fun r c => 2 * (P 2 3 * sympJ) r c
  have hprod6 : ∀ a : { p : Fin 4 × Fin 4 // p.1 ≠ p.2 } → Fin 2,
      (64 : ℂ) * (∏ i : Fin 4, ∏ j : Fin 4,
        if hij : i < j then
          (P i j * sympJ) (a ⟨(i, j), ne_of_lt hij⟩) (a ⟨(j, i), ne_of_gt hij⟩)
        else 1) =
      M0 (a ⟨(0, 1), by decide⟩) (a ⟨(1, 0), by decide⟩) *
      M1 (a ⟨(0, 2), by decide⟩) (a ⟨(2, 0), by decide⟩) *
      M2 (a ⟨(0, 3), by decide⟩) (a ⟨(3, 0), by decide⟩) *
      M3 (a ⟨(1, 2), by decide⟩) (a ⟨(2, 1), by decide⟩) *
      M4 (a ⟨(1, 3), by decide⟩) (a ⟨(3, 1), by decide⟩) *
      M5 (a ⟨(2, 3), by decide⟩) (a ⟨(3, 2), by decide⟩) := by
    intro a
    simp only [Fin.prod_univ_four, M0, M1, M2, M3, M4, M5]
    simp only [show ¬((0 : Fin 4) < 0) by decide, show (0 : Fin 4) < 1 by decide,
      show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
      show ¬((1 : Fin 4) < 0) by decide, show ¬((1 : Fin 4) < 1) by decide,
      show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide,
      show ¬((2 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 1) by decide,
      show ¬((2 : Fin 4) < 2) by decide, show (2 : Fin 4) < 3 by decide,
      show ¬((3 : Fin 4) < 0) by decide, show ¬((3 : Fin 4) < 1) by decide,
      show ¬((3 : Fin 4) < 2) by decide, show ¬((3 : Fin 4) < 3) by decide,
      ↓reduceDIte, mul_one, one_mul]
    ring
  unfold contractionVal
  rw [Finset.mul_sum]
  have hpart :
      (∑ a : { p : Fin 4 × Fin 4 // p.1 ≠ p.2 } → Fin 2,
        64 *
          if h : ∃ σ : Equiv.Perm (Fin 4), ∀ j : Fin 4,
              (σ j).val = ∑ i : Fin 4, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0
          then
            (Equiv.Perm.sign (Classical.choose h) : ℂ) *
              ∏ i : Fin 4, ∏ j : Fin 4,
                if hij : i < j then
                  (P i j * sympJ) (a ⟨(i, j), ne_of_lt hij⟩) (a ⟨(j, i), ne_of_gt hij⟩)
                else 1
          else 0) =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
        ∑ a : { p : Fin 4 × Fin 4 // p.1 ≠ p.2 } → Fin 2,
          if ∀ j : Fin 4,
              (σ j).val = ∑ i : Fin 4, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0
          then
            M0 (a ⟨(0, 1), by decide⟩) (a ⟨(1, 0), by decide⟩) *
            M1 (a ⟨(0, 2), by decide⟩) (a ⟨(2, 0), by decide⟩) *
            M2 (a ⟨(0, 3), by decide⟩) (a ⟨(3, 0), by decide⟩) *
            M3 (a ⟨(1, 2), by decide⟩) (a ⟨(2, 1), by decide⟩) *
            M4 (a ⟨(1, 3), by decide⟩) (a ⟨(3, 1), by decide⟩) *
            M5 (a ⟨(2, 3), by decide⟩) (a ⟨(3, 2), by decide⟩)
          else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : ∃ σ : Equiv.Perm (Fin 4), ∀ j : Fin 4,
        (σ j).val = ∑ i : Fin 4, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0
    · rw [dif_pos h]
      set σ₀ := Classical.choose h
      have hσ₀ : ∀ j : Fin 4,
          (σ₀ j).val = ∑ i : Fin 4, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0 :=
        Classical.choose_spec h
      symm
      rw [Finset.sum_eq_single σ₀]
      · rw [if_pos hσ₀, ← hprod6 a]
        ring
      · intro σ _ hne
        have hnot : ¬ ∀ j : Fin 4,
            (σ j).val = ∑ i : Fin 4, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0 := by
          intro hσ; apply hne; ext j; exact (hσ j).trans (hσ₀ j).symm
        rw [if_neg hnot, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ σ₀)).elim
    · rw [dif_neg h, mul_zero]
      symm
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hnot : ¬ ∀ j : Fin 4,
          (σ j).val = ∑ i : Fin 4, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0 :=
        fun hσ => h ⟨σ, hσ⟩
      rw [if_neg hnot, mul_zero]
  rw [hpart]
  have hinner : ∀ σ : Equiv.Perm (Fin 4),
      (∑ a : { p : Fin 4 × Fin 4 // p.1 ≠ p.2 } → Fin 2,
        if ∀ j : Fin 4,
            (σ j).val = ∑ i : Fin 4, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0
        then
          M0 (a ⟨(0, 1), by decide⟩) (a ⟨(1, 0), by decide⟩) *
          M1 (a ⟨(0, 2), by decide⟩) (a ⟨(2, 0), by decide⟩) *
          M2 (a ⟨(0, 3), by decide⟩) (a ⟨(3, 0), by decide⟩) *
          M3 (a ⟨(1, 2), by decide⟩) (a ⟨(2, 1), by decide⟩) *
          M4 (a ⟨(1, 3), by decide⟩) (a ⟨(3, 1), by decide⟩) *
          M5 (a ⟨(2, 3), by decide⟩) (a ⟨(3, 2), by decide⟩)
        else 0) =
      ((([0, 1, 2, 3] : List (Fin 4)).filter (· ≠ σ.symm 1)).map fun x =>
        ((([0, 1, 2, 3] : List (Fin 4)).filter (· ≠ σ.symm 2)).map fun y =>
          M0 (bit4 σ x y 0 1) (bit4 σ x y 1 0) *
          M1 (bit4 σ x y 0 2) (bit4 σ x y 2 0) *
          M2 (bit4 σ x y 0 3) (bit4 σ x y 3 0) *
          M3 (bit4 σ x y 1 2) (bit4 σ x y 2 1) *
          M4 (bit4 σ x y 1 3) (bit4 σ x y 3 1) *
          M5 (bit4 σ x y 2 3) (bit4 σ x y 3 2)).sum).sum := by
    intro σ
    rw [← Finset.sum_filter]
    have hbij :
        (∑ a ∈ Finset.univ.filter (fun a : { p : Fin 4 × Fin 4 // p.1 ≠ p.2 } → Fin 2 =>
          ∀ j : Fin 4, (σ j).val = ∑ i : Fin 4, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0),
          M0 (a ⟨(0, 1), by decide⟩) (a ⟨(1, 0), by decide⟩) *
          M1 (a ⟨(0, 2), by decide⟩) (a ⟨(2, 0), by decide⟩) *
          M2 (a ⟨(0, 3), by decide⟩) (a ⟨(3, 0), by decide⟩) *
          M3 (a ⟨(1, 2), by decide⟩) (a ⟨(2, 1), by decide⟩) *
          M4 (a ⟨(1, 3), by decide⟩) (a ⟨(3, 1), by decide⟩) *
          M5 (a ⟨(2, 3), by decide⟩) (a ⟨(3, 2), by decide⟩)) =
        ∑ xy : { x : Fin 4 // x ≠ σ.symm 1 } × { y : Fin 4 // y ≠ σ.symm 2 },
          M0 (bit4 σ xy.1.1 xy.2.1 0 1) (bit4 σ xy.1.1 xy.2.1 1 0) *
          M1 (bit4 σ xy.1.1 xy.2.1 0 2) (bit4 σ xy.1.1 xy.2.1 2 0) *
          M2 (bit4 σ xy.1.1 xy.2.1 0 3) (bit4 σ xy.1.1 xy.2.1 3 0) *
          M3 (bit4 σ xy.1.1 xy.2.1 1 2) (bit4 σ xy.1.1 xy.2.1 2 1) *
          M4 (bit4 σ xy.1.1 xy.2.1 1 3) (bit4 σ xy.1.1 xy.2.1 3 1) *
          M5 (bit4 σ xy.1.1 xy.2.1 2 3) (bit4 σ xy.1.1 xy.2.1 3 2) := by
      symm
      refine Finset.sum_bij (fun xy _ => fun p => bit4 σ xy.1.1 xy.2.1 p.1.1 p.1.2) ?_ ?_ ?_ ?_
      · intro xy _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        exact (bit4_rowSum σ xy.1.1 xy.2.1 xy.1.2 xy.2.2 j).symm
      · intro xy₁ _ xy₂ _ heq
        have hσ : ∀ j : Fin 4,
            (σ j).val = ∑ i : Fin 4,
              if hij : j ≠ i then (bit4 σ xy₁.1.1 xy₁.2.1 j i).val else 0 := fun j =>
          (bit4_rowSum σ xy₁.1.1 xy₁.2.1 xy₁.1.2 xy₁.2.2 j).symm
        exact (rowSum4_unique_bits (fun p => bit4 σ xy₁.1.1 xy₁.2.1 p.1.1 p.1.2) σ hσ).unique
          (fun _ => rfl) (fun p => congr_fun heq p)
      · intro a ha
        have hσ := (Finset.mem_filter.mp ha).2
        rcases (rowSum4_unique_bits a σ hσ).exists with ⟨xy, hxy⟩
        exact ⟨xy, Finset.mem_univ _, funext fun p => (hxy p).symm⟩
      · intro _ _; rfl
    rw [hbij, Fintype.sum_prod_type]
    refine (sum_subtype_ne_eq_list (σ.symm 1) (fun x =>
      ∑ y : { y : Fin 4 // y ≠ σ.symm 2 },
        M0 (bit4 σ x y.1 0 1) (bit4 σ x y.1 1 0) *
        M1 (bit4 σ x y.1 0 2) (bit4 σ x y.1 2 0) *
        M2 (bit4 σ x y.1 0 3) (bit4 σ x y.1 3 0) *
        M3 (bit4 σ x y.1 1 2) (bit4 σ x y.1 2 1) *
        M4 (bit4 σ x y.1 1 3) (bit4 σ x y.1 3 1) *
        M5 (bit4 σ x y.1 2 3) (bit4 σ x y.1 3 2))).trans ?_
    congr 1
    refine List.map_congr_left fun x _ => ?_
    exact sum_subtype_ne_eq_list (σ.symm 2) (fun y =>
      M0 (bit4 σ x y 0 1) (bit4 σ x y 1 0) *
      M1 (bit4 σ x y 0 2) (bit4 σ x y 2 0) *
      M2 (bit4 σ x y 0 3) (bit4 σ x y 3 0) *
      M3 (bit4 σ x y 1 2) (bit4 σ x y 2 1) *
      M4 (bit4 σ x y 1 3) (bit4 σ x y 3 1) *
      M5 (bit4 σ x y 2 3) (bit4 σ x y 3 2))
  simp_rw [hinner]
  rw [sum_perm4_eq_list]
  unfold sum4M tuples216
  rw [← perm4List_map_eq_data, List.flatMap_map, list_sum_flatMap_C]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [list_sum_flatMap_C, list_mul_sum_C]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [List.map_map, list_mul_sum_C]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  simp only [Function.comp_def, bit4D_eq_bit4]
  ring

def edgeMat (s : ℂ) (v : EdgeVec) (r c : Fin 2) : ℂ :=
  match r.val, c.val with
  | 0, 0 => -s * v.b
  | 0, 1 => v.z + s * v.a
  | 1, 0 => -v.z + s * v.a
  | _, _ => s * v.c

def cr4H (ss : ℂ) (v1 v2 : EdgeVec) : ℂ :=
  2 * v1.z * v2.z - ss * (2 * v1.a * v2.a + v1.b * v2.c + v1.c * v2.b)

def lhs4H (v0 v1 v2 v3 v4 v5 : EdgeVec) : ℂ :=
  sum4M (edgeMat 1 v0) (edgeMat 1 v1) (edgeMat 1 v2) (edgeMat 1 v3) (edgeMat 1 v4) (edgeMat 1 v5) +
  sum4M (edgeMat (-1) v0) (edgeMat (-1) v1) (edgeMat (-1) v2) (edgeMat (-1) v3) (edgeMat (-1) v4) (edgeMat (-1) v5)

def rhs4H (v0 v1 v2 v3 v4 v5 : EdgeVec) : ℂ :=
  cr4H (-1) v0 v1 * cr4H (-1) v3 v4 * cr4H (-1) v2 v5
  + cr4H (-1) v0 v1 * cr4H 1 v3 v5 * cr4H (-1) v2 v4
  + cr4H (-1) v0 v2 * cr4H (-1) v3 v4 * cr4H 1 v1 v5
  + cr4H (-1) v0 v2 * cr4H (-1) v1 v3 * cr4H (-1) v4 v5
  + cr4H (-1) v1 v2 * cr4H 1 v0 v3 * cr4H (-1) v4 v5
  + cr4H (-1) v1 v2 * cr4H 1 v0 v4 * cr4H 1 v3 v5
  + cr4H 1 v0 v3 * cr4H 1 v1 v5 * cr4H (-1) v2 v4
  + cr4H 1 v0 v4 * cr4H (-1) v1 v3 * cr4H (-1) v2 v5
  - cr4H 1 v0 v5 * cr4H 1 v3 v2 * cr4H (-1) v1 v4
  - cr4H (-1) v0 v5 * cr4H (-1) v3 v2 * cr4H 1 v1 v4

/-! ### Section 4b: Polymorphic `SL_2(K)` action, scaling invariance, and edge `(0, 1)` normalization -/

noncomputable def linK {K : Type*} [CommRing K] {n : ℕ}
    (w : Fin n → Fin n → Fin 2 → K) (i j : Fin n) : K[X] :=
  C (w i j 0) * X + C (w i j 1)

noncomputable def ppK {K : Type*} [CommRing K] {n : ℕ}
    (w : Fin n → Fin n → Fin 2 → K) (i : Fin n) : K[X] :=
  ∏ j : Fin n, if j = i then 1 else linK w i j

noncomputable def AK {K : Type*} [CommRing K] {n : ℕ}
    (w : Fin n → Fin n → Fin 2 → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun k j => (ppK w j).coeff (n - 1 - k.val)

lemma linK_vec2 (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n) :
    linK (vec2 n u v) i j = lin n u v i j := by
  unfold linK lin vec2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg]
  ring

lemma ppK_vec2 (n : ℕ) (u v : Fin n → Fin n → ℂ) (i : Fin n) :
    ppK (vec2 n u v) i = pp n u v i := by
  unfold ppK pp
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · exact linK_vec2 n u v i j

lemma AK_vec2 (n : ℕ) (u v : Fin n → Fin n → ℂ) :
    AK (vec2 n u v) = A n u v := by
  ext k j
  simp only [AK, A, Matrix.of_apply, ppK_vec2]

noncomputable def homSubst {K : Type*} [CommRing K]
    (g : Matrix (Fin 2) (Fin 2) K) (d : ℕ) (p : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (d + 1),
    C (p.coeff i) * (C (g 0 0) * X + C (g 1 0)) ^ i * (C (g 0 1) * X + C (g 1 1)) ^ (d - i)

lemma homSubst_one {K : Type*} [CommRing K] (g : Matrix (Fin 2) (Fin 2) K) :
    homSubst g 0 1 = 1 := by
  simp [homSubst]

lemma homSubst_lin {K : Type*} [CommRing K] (g : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) :
    homSubst g 1 (C (x 0) * X + C (x 1)) =
      C ((g.mulVec x) 0) * X + C ((g.mulVec x) 1) := by
  unfold homSubst
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : (C (x 0) * X + C (x 1)).coeff 0 = x 1 := by simp
  have hc1 : (C (x 0) * X + C (x 1)).coeff 1 = x 0 := by simp
  rw [hc0, hc1]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_zero, pow_one, Nat.sub_zero,
    Nat.sub_self, mul_one, map_add, map_mul]
  ring

lemma homSubst_mul {K : Type*} [CommRing K] (g : Matrix (Fin 2) (Fin 2) K)
    (d₁ d₂ : ℕ) (p q : K[X]) (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    homSubst g (d₁ + d₂) (p * q) = homSubst g d₁ p * homSubst g d₂ q := by
  set P : K[X] := C (g 0 0) * X + C (g 1 0)
  set Q : K[X] := C (g 0 1) * X + C (g 1 1)
  have hlhs : homSubst g (d₁ + d₂) (p * q) =
      ∑ k ∈ Finset.range (d₁ + d₂ + 1),
        ∑ x ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1),
          if x.1 + x.2 = k then C (p.coeff x.1 * q.coeff x.2) * P ^ k * Q ^ (d₁ + d₂ - k)
          else 0 := by
    unfold homSubst
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
    rw [← Finset.sum_filter]
    have hfilt :
        (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun x => x.1 + x.2 = k) =
          (Finset.HasAntidiagonal.antidiagonal k).filter (fun x => x.1 < d₁ + 1 ∧ x.2 < d₂ + 1) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.HasAntidiagonal.mem_antidiagonal]
      tauto
    rw [hfilt]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
    simp only [Finset.mem_filter, hx, true_and, not_and_or, not_lt] at hnot
    rcases hnot with h1 | h2
    · have hp0 : p.coeff x.1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hp0]
    · have hq0 : q.coeff x.2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hq0]
  rw [hlhs, Finset.sum_comm]
  have hrhs : homSubst g d₁ p * homSubst g d₂ q =
      ∑ x ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1),
        (C (p.coeff x.1) * P ^ x.1 * Q ^ (d₁ - x.1)) *
          (C (q.coeff x.2) * P ^ x.2 * Q ^ (d₂ - x.2)) := by
    unfold homSubst
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hrhs]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx1 : x.1 ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).1)
  have hx2 : x.2 ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).2)
  have hmem : x.1 + x.2 ∈ Finset.range (d₁ + d₂ + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_ite_eq, if_pos hmem]
  have hexp : d₁ + d₂ - (x.1 + x.2) = (d₁ - x.1) + (d₂ - x.2) := by omega
  rw [hexp, pow_add, pow_add, map_mul]
  ring

lemma natDegree_lin_le_one {K : Type*} [CommRing K] (a b : K) :
    (C a * X + C b).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_mul_le).trans (by simp [natDegree_X_le])
  · simp

lemma homSubst_prod_lin {K : Type*} [CommRing K] {α : Type*} [DecidableEq α]
    (g : Matrix (Fin 2) (Fin 2) K) (s : Finset α) (f : α → Fin 2 → K) :
    (∏ a ∈ s, (C (f a 0) * X + C (f a 1))).natDegree ≤ s.card ∧
    homSubst g s.card (∏ a ∈ s, (C (f a 0) * X + C (f a 1))) =
      ∏ a ∈ s, (C ((g.mulVec (f a)) 0) * X + C ((g.mulVec (f a)) 1)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [homSubst_one]
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    have hdeg1 : (C (f a 0) * X + C (f a 1)).natDegree ≤ 1 := natDegree_lin_le_one _ _
    refine ⟨(natDegree_mul_le).trans (by omega), ?_⟩
    rw [add_comm t.card 1, homSubst_mul g 1 t.card _ _ hdeg1 ih.1, homSubst_lin, ih.2]

lemma homSubst_ppK {K : Type*} [CommRing K] {n : ℕ}
    (g : Matrix (Fin 2) (Fin 2) K) (w : Fin n → Fin n → Fin 2 → K) (j : Fin n) :
    homSubst g (n - 1) (ppK w j) = ppK (fun a b => g.mulVec (w a b)) j := by
  have hpp : ∀ (w' : Fin n → Fin n → Fin 2 → K),
      ppK w' j = ∏ i ∈ Finset.univ.erase j, (C (w' j i 0) * X + C (w' j i 1)) := by
    intro w'
    unfold ppK linK
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i = j)]
    have h1 : (∏ i ∈ Finset.univ.filter (fun i => i = j),
        if i = j then (1 : K[X]) else C (w' j i 0) * X + C (w' j i 1)) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    rw [h1, one_mul]
    have hfilt : Finset.univ.filter (fun i : Fin n => ¬i = j) = Finset.univ.erase j := by
      ext i; simp [Finset.mem_erase]
    rw [hfilt]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]
  rw [hpp w, hpp (fun a b => g.mulVec (w a b))]
  have hcard : (Finset.univ.erase j : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  exact (homSubst_prod_lin g (Finset.univ.erase j) (fun i => w j i)).2

noncomputable def symMat {K : Type*} [CommRing K] (n : ℕ)
    (g : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun k r =>
    ((C (g 0 0) * X + C (g 1 0)) ^ (n - 1 - r.val) *
      (C (g 0 1) * X + C (g 1 1)) ^ r.val).coeff (n - 1 - k.val)

lemma AK_mulVec {K : Type*} [CommRing K] {n : ℕ} (hn : 1 ≤ n)
    (g : Matrix (Fin 2) (Fin 2) K) (w : Fin n → Fin n → Fin 2 → K) :
    AK (fun a b => g.mulVec (w a b)) = symMat n g * AK w := by
  ext k j
  simp only [AK, symMat, Matrix.of_apply, Matrix.mul_apply]
  rw [← homSubst_ppK g w j]
  unfold homSubst
  have hrange : n - 1 + 1 = n := by omega
  rw [hrange, finsetSum_coeff]
  have hsum : (∑ i ∈ Finset.range n,
      (C ((ppK w j).coeff i) * (C (g 0 0) * X + C (g 1 0)) ^ i *
        (C (g 0 1) * X + C (g 1 1)) ^ (n - 1 - i)).coeff (n - 1 - k.val)) =
      ∑ r : Fin n,
        ((C (g 0 0) * X + C (g 1 0)) ^ (n - 1 - r.val) *
          (C (g 0 1) * X + C (g 1 1)) ^ r.val).coeff (n - 1 - k.val) *
          (ppK w j).coeff (n - 1 - r.val) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Fintype.sum_equiv Fin.revPerm _ _ fun r => ?_).symm
    have hrv : (Fin.revPerm r).val = n - 1 - r.val := by
      change (Fin.rev r).val = n - 1 - r.val
      rw [Fin.val_rev]
      omega
    have hsub : n - 1 - (n - 1 - r.val) = r.val := by omega
    rw [hrv, hsub, mul_assoc, coeff_C_mul, mul_comm]
  exact hsum

def upperShear {K : Type*} [CommRing K] (c : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, c; 0, 1]

def lowerShear {K : Type*} [CommRing K] (c : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; c, 1]

def diagSL {K : Type*} [Field K] (a : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a, 0; 0, a⁻¹]

lemma coeff_X_pow_mul_lt {K : Type*} [CommRing K] (m d : ℕ) (p : K[X]) (h : d < m) :
    (X ^ m * p).coeff d = 0 := by
  rw [mul_comm, coeff_mul_X_pow']
  simp [not_le.mpr h]

lemma coeff_X_pow_mul_self {K : Type*} [CommRing K] (m : ℕ) (p : K[X]) :
    (X ^ m * p).coeff m = p.coeff 0 := by
  rw [mul_comm, coeff_mul_X_pow']
  simp

lemma det_symMat_upperShear {K : Type*} [CommRing K] (n : ℕ) (c : K) :
    (symMat n (upperShear c)).det = 1 := by
  have htri : (symMat n (upperShear c)).BlockTriangular id := by
    intro k r hlt
    change r.val < k.val at hlt
    simp only [symMat, upperShear, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_one, map_zero, one_mul, add_zero]
    exact coeff_X_pow_mul_lt (n - 1 - r.val) (n - 1 - k.val) _ (by omega)
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun r _ => ?_
  simp only [symMat, upperShear, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_one, map_zero, one_mul, add_zero]
  rw [coeff_X_pow_mul_self, coeff_zero_eq_eval_zero]
  simp

lemma det_symMat_lowerShear {K : Type*} [Field K] (n : ℕ) (c : K) :
    (symMat n (lowerShear c)).det = 1 := by
  rw [← Matrix.det_transpose]
  have htri : (Matrix.transpose (symMat n (lowerShear c))).BlockTriangular id := by
    intro r k hlt
    change k.val < r.val at hlt
    simp only [Matrix.transpose_apply, symMat, lowerShear, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, map_zero, one_mul, zero_mul,
      zero_add, one_pow, mul_one]
    refine coeff_eq_zero_of_natDegree_lt ?_
    have hdeg : ((X + C c) ^ (n - 1 - r.val)).natDegree = n - 1 - r.val := by
      rw [(monic_X_add_C c).natDegree_pow, natDegree_X_add_C]
      ring
    omega
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun r _ => ?_
  simp only [Matrix.transpose_apply, symMat, lowerShear, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, map_zero, one_mul, zero_mul, zero_add,
    one_pow, mul_one]
  have hmon : ((X + C c) ^ (n - 1 - r.val)).Monic := (monic_X_add_C c).pow _
  have hdeg : ((X + C c) ^ (n - 1 - r.val)).natDegree = n - 1 - r.val := by
    rw [(monic_X_add_C c).natDegree_pow, natDegree_X_add_C]
    ring
  simpa [hdeg] using hmon.coeff_natDegree

lemma det_symMat_diagSL {K : Type*} [Field K] (n : ℕ) (a : K) (ha : a ≠ 0) :
    (symMat n (diagSL a)).det = 1 := by
  have hdiag : symMat n (diagSL a) =
      Matrix.diagonal (fun r : Fin n => a ^ (n - 1 - r.val) * a⁻¹ ^ r.val) := by
    ext k r
    simp only [symMat, diagSL, Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, add_zero, zero_mul, zero_add]
    have hpoly : (C a * X) ^ (n - 1 - r.val) * C a⁻¹ ^ r.val =
        C (a ^ (n - 1 - r.val) * a⁻¹ ^ r.val) * X ^ (n - 1 - r.val) := by
      rw [mul_pow, ← map_pow, ← map_pow, map_mul]
      ring
    rw [hpoly, coeff_C_mul_X_pow]
    by_cases hkr : k = r
    · subst hkr; simp
    · have hne : n - 1 - k.val ≠ n - 1 - r.val := by
        intro heq; apply hkr; ext; omega
      simp [hkr, hne]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_mul_distrib]
  have hrev : (∏ r : Fin n, a ^ (n - 1 - r.val)) = ∏ r : Fin n, a ^ r.val := by
    refine (Fintype.prod_equiv Fin.revPerm _ _ fun r => ?_).symm
    have hrv : (Fin.revPerm r).val = n - 1 - r.val := by
      change (Fin.rev r).val = n - 1 - r.val
      rw [Fin.val_rev]
      omega
    have hsub : n - 1 - (n - 1 - r.val) = r.val := by omega
    rw [hrv, hsub]
  rw [hrev, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun r _ => ?_
  rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]

lemma det_AK_mulVec_of_det_eq_one {K : Type*} [Field K] {n : ℕ}
    (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det = 1) (w : Fin n → Fin n → Fin 2 → K) :
    (AK (fun a b => g.mulVec (w a b))).det = (AK w).det := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hupper : ∀ (c : K) (w' : Fin n → Fin n → Fin 2 → K),
      (AK (fun a b => (upperShear c).mulVec (w' a b))).det = (AK w').det := fun c w' => by
    rw [AK_mulVec hn, Matrix.det_mul, det_symMat_upperShear, one_mul]
  have hlower : ∀ (c : K) (w' : Fin n → Fin n → Fin 2 → K),
      (AK (fun a b => (lowerShear c).mulVec (w' a b))).det = (AK w').det := fun c w' => by
    rw [AK_mulVec hn, Matrix.det_mul, det_symMat_lowerShear, one_mul]
  have hdiag : ∀ (a : K) (_ : a ≠ 0) (w' : Fin n → Fin n → Fin 2 → K),
      (AK (fun x y => (diagSL a).mulVec (w' x y))).det = (AK w').det := fun a ha w' => by
    rw [AK_mulVec hn, Matrix.det_mul, det_symMat_diagSL n a ha, one_mul]
  have hcase_nz : ∀ (M : Matrix (Fin 2) (Fin 2) K), M.det = 1 → M 0 0 ≠ 0 →
      ∀ (w' : Fin n → Fin n → Fin 2 → K),
        (AK (fun a b => M.mulVec (w' a b))).det = (AK w').det := by
    intro M hMd hM0 w'
    have hfac : M = lowerShear (M 1 0 / M 0 0) * diagSL (M 0 0) * upperShear (M 0 1 / M 0 0) := by
      ext r c
      fin_cases r <;> fin_cases c
      · simp only [lowerShear, diagSL, upperShear, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta]
        field_simp [hM0]; ring
      · simp only [lowerShear, diagSL, upperShear, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Fin.mk_one]
        field_simp [hM0]; ring
      · simp only [lowerShear, diagSL, upperShear, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Fin.mk_one]
        field_simp [hM0]; ring
      · simp only [lowerShear, diagSL, upperShear, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.mk_one]
        simp only [Matrix.det_fin_two] at hMd
        field_simp [hM0]
        linear_combination hMd
    have hact : (fun a b => M.mulVec (w' a b)) =
        (fun a b => (lowerShear (M 1 0 / M 0 0)).mulVec
          ((diagSL (M 0 0)).mulVec ((upperShear (M 0 1 / M 0 0)).mulVec (w' a b)))) := by
      funext a b
      conv_lhs => rw [hfac]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hact, hlower, hdiag _ hM0, hupper]
  by_cases hg0 : g 0 0 ≠ 0
  · exact hcase_nz g hg hg0 w
  · push Not at hg0
    set g' : Matrix (Fin 2) (Fin 2) K := upperShear 1 * g
    have hg'0 : g' 0 0 = g 1 0 := by
      simp only [g', upperShear, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hg0]
      ring
    have hg10 : g 1 0 ≠ 0 := by
      intro h0
      simp only [Matrix.det_fin_two, hg0, h0, zero_mul, mul_zero, sub_self] at hg
      exact zero_ne_one hg
    have hg'0_ne : g' 0 0 ≠ 0 := by rw [hg'0]; exact hg10
    have hg'_det : g'.det = 1 := by
      rw [Matrix.det_mul, hg, mul_one]
      simp [upperShear, Matrix.det_fin_two]
    have hfac : g = upperShear (-1) * g' := by
      ext r c
      fin_cases r <;> fin_cases c <;>
      · simp only [g', upperShear, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Fin.mk_one]
        ring
    have hact : (fun a b => g.mulVec (w a b)) =
        (fun a b => (upperShear (-1)).mulVec (g'.mulVec (w a b))) := by
      funext a b
      conv_lhs => rw [hfac]
      rw [Matrix.mulVec_mulVec]
    rw [hact, hupper, hcase_nz g' hg'_det hg'0_ne]

lemma br_mulVec {K : Type*} [CommRing K] (g : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    (g.mulVec x) 0 * (g.mulVec y) 1 - (g.mulVec y) 0 * (g.mulVec x) 1 =
      g.det * (x 0 * y 1 - y 0 * x 1) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

lemma normalize_edge01 (u v : Fin 4 → Fin 4 → ℂ)
    (hdt : ∀ i j : Fin 4, i ≠ j → dt 4 u v i j j i ≠ 0) :
    ∃ u' v' : Fin 4 → Fin 4 → ℂ,
      (∀ i j : Fin 4, i ≠ j → dt 4 u' v' i j j i ≠ 0) ∧
      D 4 u' v' = D 4 u v ∧
      Dt 4 u' v' = Dt 4 u v ∧
      (∀ i j k l : Fin 4, Cr 4 u' v' i j k l = Cr 4 u v i j k l) ∧
      invMat 4 u' v' 0 1 = !![1, 0; 0, -1] := by
  -- Step 1: rescale (u 0 1, v 0 1) by c = (dt 4 u v 0 1 1 0)⁻¹
  set c : ℂ := (dt 4 u v 0 1 1 0)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (hdt 0 1 (by decide))
  let u₁ : Fin 4 → Fin 4 → ℂ := fun i j => if i = 0 ∧ j = 1 then c * u i j else u i j
  let v₁ : Fin 4 → Fin 4 → ℂ := fun i j => if i = 0 ∧ j = 1 then c * v i j else v i j
  have hdt₁_eq : ∀ i j k l : Fin 4,
      dt 4 u₁ v₁ i j k l =
        (if i = 0 ∧ j = 1 then c else 1) * (if k = 0 ∧ l = 1 then c else 1) *
          dt 4 u v i j k l := by
    intro i j k l
    unfold dt
    dsimp only [u₁, v₁]
    split_ifs <;> ring
  have hdt₁ : ∀ i j : Fin 4, i ≠ j → dt 4 u₁ v₁ i j j i ≠ 0 := by
    intro i j hij
    rw [hdt₁_eq]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (hdt i j hij) <;>
    · split_ifs
      · exact hc
      · exact one_ne_zero
  have hCr₁ : ∀ i j k l : Fin 4, Cr 4 u₁ v₁ i j k l = Cr 4 u v i j k l := by
    intro i j k l
    unfold Cr
    rw [hdt₁_eq i j k l, hdt₁_eq j i l k, hdt₁_eq i j j i, hdt₁_eq k l l k]
    set s1 : ℂ := if i = 0 ∧ j = 1 then c else 1
    set s2 : ℂ := if k = 0 ∧ l = 1 then c else 1
    set s3 : ℂ := if j = 0 ∧ i = 1 then c else 1
    set s4 : ℂ := if l = 0 ∧ k = 1 then c else 1
    have hs1 : s1 ≠ 0 := by dsimp [s1]; split_ifs <;> [exact hc; exact one_ne_zero]
    have hs2 : s2 ≠ 0 := by dsimp [s2]; split_ifs <;> [exact hc; exact one_ne_zero]
    have hs3 : s3 ≠ 0 := by dsimp [s3]; split_ifs <;> [exact hc; exact one_ne_zero]
    have hs4 : s4 ≠ 0 := by dsimp [s4]; split_ifs <;> [exact hc; exact one_ne_zero]
    have hnum : s1 * s2 * dt 4 u v i j k l * (s3 * s4 * dt 4 u v j i l k) =
        (s1 * s3 * s2 * s4) * (dt 4 u v i j k l * dt 4 u v j i l k) := by ring
    have hden : s1 * s3 * dt 4 u v i j j i * (s2 * s4 * dt 4 u v k l l k) =
        (s1 * s3 * s2 * s4) * (dt 4 u v i j j i * dt 4 u v k l l k) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hs1 hs3) hs2) hs4)]
  have hpp₁ : ∀ j : Fin 4, pp 4 u₁ v₁ j = (if j = 0 then C c else 1) * pp 4 u v j := by
    intro j
    unfold pp lin
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, Fin.prod_univ_four]
      simp only [Fin.reduceEq, ↓reduceIte, u₁, v₁, and_self, and_false, one_mul, map_mul]
      ring
    · simp only [hj, ↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with hij
      · rfl
      · simp [u₁, v₁, hj]
  have hpt₁ : ∀ j : Fin 4, pt 4 u₁ v₁ j = (if j = 1 then C c else 1) * pt 4 u v j := by
    intro j
    unfold pt lin
    by_cases hj : j = 1
    · subst hj
      simp only [↓reduceIte, Fin.prod_univ_four]
      simp only [Fin.reduceEq, ↓reduceIte, u₁, v₁, and_self, false_and, mul_one, map_mul]
      ring
    · simp only [hj, ↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with hij
      · rfl
      · simp [u₁, v₁, hj]
  have hA₁ : (A 4 u₁ v₁).det = c * (A 4 u v).det := by
    have hmat : A 4 u₁ v₁ = A 4 u v * Matrix.diagonal (fun j : Fin 4 => if j = 0 then c else 1) := by
      ext k j
      simp only [A, Matrix.of_apply, Matrix.mul_diagonal, hpp₁]
      split_ifs <;> simp [mul_comm]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    simp [mul_comm]
  have hAt₁ : (At 4 u₁ v₁).det = c * (At 4 u v).det := by
    have hmat : At 4 u₁ v₁ = At 4 u v * Matrix.diagonal (fun j : Fin 4 => if j = 1 then c else 1) := by
      ext k j
      simp only [At, Matrix.of_apply, Matrix.mul_diagonal, hpt₁]
      split_ifs <;> simp [mul_comm]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    simp [mul_comm]
  have hbeta₁ : beta 4 u₁ v₁ = c * beta 4 u v := by
    unfold beta
    simp only [Fin.prod_univ_four, show ¬((0 : Fin 4) < 0) by decide,
      show (0 : Fin 4) < 1 by decide, show (0 : Fin 4) < 2 by decide,
      show (0 : Fin 4) < 3 by decide, show ¬((1 : Fin 4) < 0) by decide,
      show ¬((1 : Fin 4) < 1) by decide, show (1 : Fin 4) < 2 by decide,
      show (1 : Fin 4) < 3 by decide, show ¬((2 : Fin 4) < 0) by decide,
      show ¬((2 : Fin 4) < 1) by decide, show ¬((2 : Fin 4) < 2) by decide,
      show (2 : Fin 4) < 3 by decide, show ¬((3 : Fin 4) < 0) by decide,
      show ¬((3 : Fin 4) < 1) by decide, show ¬((3 : Fin 4) < 2) by decide,
      show ¬((3 : Fin 4) < 3) by decide, ↓reduceIte, hdt₁_eq]
    simp only [Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    ring
  have hbetat₁ : betat 4 u₁ v₁ = c * betat 4 u v := by
    unfold betat
    simp only [Fin.prod_univ_four, show ¬((0 : Fin 4) < 0) by decide,
      show (0 : Fin 4) < 1 by decide, show (0 : Fin 4) < 2 by decide,
      show (0 : Fin 4) < 3 by decide, show ¬((1 : Fin 4) < 0) by decide,
      show ¬((1 : Fin 4) < 1) by decide, show (1 : Fin 4) < 2 by decide,
      show (1 : Fin 4) < 3 by decide, show ¬((2 : Fin 4) < 0) by decide,
      show ¬((2 : Fin 4) < 1) by decide, show ¬((2 : Fin 4) < 2) by decide,
      show (2 : Fin 4) < 3 by decide, show ¬((3 : Fin 4) < 0) by decide,
      show ¬((3 : Fin 4) < 1) by decide, show ¬((3 : Fin 4) < 2) by decide,
      show ¬((3 : Fin 4) < 3) by decide, ↓reduceIte, hdt₁_eq]
    simp only [Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    ring
  have hD₁ : D 4 u₁ v₁ = D 4 u v := by
    unfold D
    rw [hA₁, hbeta₁, mul_div_mul_left _ _ hc]
  have hDt₁ : Dt 4 u₁ v₁ = Dt 4 u v := by
    unfold Dt
    rw [hAt₁, hbetat₁, mul_div_mul_left _ _ hc]
  have hdt01_one : dt 4 u₁ v₁ 0 1 1 0 = 1 := by
    rw [hdt₁_eq]
    simp only [true_and, Fin.reduceEq, and_false, ↓reduceIte, mul_one, c]
    exact inv_mul_cancel₀ (hdt 0 1 (by decide))
  -- Step 2: apply g ∈ SL_2(ℂ) sending vec2 0 1 ↦ ![1, 0] and vec2 1 0 ↦ ![0, 1]
  set g : Matrix (Fin 2) (Fin 2) ℂ := !![-v₁ 1 0, -u₁ 1 0; v₁ 0 1, u₁ 0 1]
  have hg_det : g.det = 1 := by
    rw [← hdt01_one]
    simp only [g, dt, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  let u' : Fin 4 → Fin 4 → ℂ := fun i j => (g.mulVec (vec2 4 u₁ v₁ i j)) 0
  let v' : Fin 4 → Fin 4 → ℂ := fun i j => -(g.mulVec (vec2 4 u₁ v₁ i j)) 1
  have hvec' : vec2 4 u' v' = fun i j => g.mulVec (vec2 4 u₁ v₁ i j) := by
    funext i j r
    fin_cases r
    · rfl
    · simp [vec2, v']
  have hdt'_eq : ∀ i j k l : Fin 4, dt 4 u' v' i j k l = dt 4 u₁ v₁ i j k l := by
    intro i j k l
    have hbr := br_mulVec g (vec2 4 u₁ v₁ i j) (vec2 4 u₁ v₁ k l)
    rw [hg_det, one_mul] at hbr
    unfold dt
    dsimp only [u', v']
    rw [neg_neg, neg_neg]
    simpa [vec2] using hbr
  have hdt' : ∀ i j : Fin 4, i ≠ j → dt 4 u' v' i j j i ≠ 0 := fun i j hij => by
    rw [hdt'_eq]; exact hdt₁ i j hij
  have hCr' : ∀ i j k l : Fin 4, Cr 4 u' v' i j k l = Cr 4 u v i j k l := fun i j k l => by
    rw [← hCr₁]
    unfold Cr
    simp only [hdt'_eq]
  have hbeta' : beta 4 u' v' = beta 4 u₁ v₁ := by
    unfold beta
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · exact hdt'_eq i j j i
    · rfl
  have hbetat' : betat 4 u' v' = betat 4 u₁ v₁ := by
    unfold betat
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · exact hdt'_eq j i i j
    · rfl
  have hA' : (A 4 u' v').det = (A 4 u₁ v₁).det := by
    rw [← AK_vec2, ← AK_vec2, hvec']
    exact det_AK_mulVec_of_det_eq_one g hg_det (vec2 4 u₁ v₁)
  have hAt' : (At 4 u' v').det = (At 4 u₁ v₁).det := by
    rw [← A_swapArgs, ← A_swapArgs, ← AK_vec2, ← AK_vec2]
    have hsw : vec2 4 (swapArgs u') (swapArgs v') =
        fun i j => g.mulVec (vec2 4 (swapArgs u₁) (swapArgs v₁) i j) := by
      funext i j
      exact congr_fun (congr_fun hvec' j) i
    rw [hsw]
    exact det_AK_mulVec_of_det_eq_one g hg_det (vec2 4 (swapArgs u₁) (swapArgs v₁))
  have hD' : D 4 u' v' = D 4 u v := by
    rw [← hD₁]; unfold D; rw [hA', hbeta']
  have hDt' : Dt 4 u' v' = Dt 4 u v := by
    rw [← hDt₁]; unfold Dt; rw [hAt', hbetat']
  have hu'01 : u' 0 1 = 1 := by
    rw [← hdt01_one]
    simp only [u', g, vec2, dt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hv'01 : v' 0 1 = 0 := by
    simp only [v', g, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hu'10 : u' 1 0 = 0 := by
    simp only [u', g, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hv'10 : v' 1 0 = -1 := by
    have h : -v' 1 0 = dt 4 u₁ v₁ 0 1 1 0 := by
      simp only [v', g, vec2, dt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hdt01_one] at h
    linear_combination -h
  have hinv01 : invMat 4 u' v' 0 1 = !![1, 0; 0, -1] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
    · unfold invMat projMat dt
      simp only [hu'01, hv'01, hu'10, hv'10, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
      norm_num
  exact ⟨u', v', hdt', hD', hDt', hCr', hinv01⟩

/-! ### Section 4c: Fast normalized verification for Clause 5 (`n = 4`) -/

lemma list_map_sum_filter_zero {α : Type*} (l : List α) (p : α → Bool) (f : α → ℂ)
    (h0 : ∀ x ∈ l, p x = false → f x = 0) :
    (l.map f).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih (fun x hx => h0 x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · have hfa : f a = 0 := h0 a (List.mem_cons_self) hp
      simp [hp, hfa, iht]
    · simp [hp, iht]

def pos64Data : List (ℤ × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ×
    (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) := [
  (1, (0, 0), (0, 1), (0, 1), (0, 1), (1, 1)),
  (1, (0, 1), (0, 1), (0, 0), (0, 1), (1, 1)),
  (1, (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)),
  (-1, (1, 0), (1, 1), (0, 0), (0, 1), (0, 1)),
  (-1, (0, 1), (0, 1), (0, 0), (1, 1), (0, 1)),
  (-1, (0, 1), (0, 1), (1, 0), (0, 1), (0, 1)),
  (-1, (0, 0), (0, 1), (0, 1), (1, 1), (0, 1)),
  (-1, (0, 0), (0, 1), (1, 1), (0, 1), (0, 1)),
  (-1, (0, 0), (0, 1), (0, 0), (1, 1), (1, 1)),
  (-1, (0, 0), (0, 1), (1, 0), (0, 1), (1, 1)),
  (1, (1, 0), (0, 1), (0, 0), (1, 1), (0, 1)),
  (1, (1, 0), (0, 1), (1, 0), (0, 1), (0, 1)),
  (1, (0, 0), (1, 1), (0, 0), (1, 1), (0, 1)),
  (1, (0, 0), (1, 1), (1, 0), (0, 1), (0, 1)),
  (1, (1, 0), (0, 0), (1, 1), (1, 0), (1, 0)),
  (1, (1, 1), (0, 0), (1, 0), (1, 0), (1, 0)),
  (1, (1, 1), (0, 0), (1, 1), (1, 0), (0, 0)),
  (1, (0, 0), (1, 0), (1, 1), (1, 0), (1, 0)),
  (1, (0, 1), (1, 0), (1, 0), (1, 0), (1, 0)),
  (1, (0, 1), (1, 0), (1, 1), (1, 0), (0, 0)),
  (1, (1, 1), (1, 0), (0, 1), (0, 0), (1, 0)),
  (-1, (1, 1), (0, 0), (0, 1), (1, 0), (1, 0)),
  (-1, (1, 1), (0, 0), (1, 1), (0, 0), (1, 0)),
  (-1, (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)),
  (-1, (0, 1), (1, 0), (1, 1), (0, 0), (1, 0)),
  (-1, (1, 1), (1, 0), (1, 0), (1, 0), (0, 0)),
  (-1, (1, 0), (1, 0), (1, 1), (1, 0), (0, 0)),
  (-1, (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)),
  (-1, (0, 0), (0, 1), (1, 1), (1, 0), (1, 0)),
  (-1, (0, 1), (0, 1), (1, 0), (1, 0), (1, 0)),
  (-1, (0, 1), (0, 1), (1, 1), (1, 0), (0, 0)),
  (-1, (0, 0), (0, 0), (1, 1), (1, 1), (1, 0)),
  (-1, (0, 1), (0, 0), (1, 0), (1, 1), (1, 0)),
  (-1, (0, 1), (0, 0), (1, 1), (1, 1), (0, 0)),
  (-1, (0, 0), (0, 0), (1, 1), (1, 0), (1, 1)),
  (-1, (0, 1), (0, 0), (1, 0), (1, 0), (1, 1)),
  (-1, (0, 1), (0, 0), (1, 1), (1, 0), (0, 1)),
  (1, (1, 0), (1, 1), (1, 0), (1, 0), (0, 0)),
  (1, (1, 0), (1, 0), (1, 0), (1, 1), (0, 0)),
  (1, (1, 0), (1, 0), (1, 0), (1, 0), (0, 1)),
  (1, (0, 1), (0, 1), (0, 1), (1, 0), (1, 0)),
  (1, (0, 1), (0, 1), (1, 1), (0, 0), (1, 0)),
  (1, (0, 1), (0, 0), (0, 1), (1, 1), (1, 0)),
  (1, (0, 1), (0, 0), (1, 1), (0, 1), (1, 0)),
  (1, (0, 1), (0, 0), (0, 1), (1, 0), (1, 1)),
  (1, (0, 1), (0, 0), (1, 1), (0, 0), (1, 1)),
  (-1, (0, 1), (0, 0), (0, 1), (0, 1), (1, 1)),
  (-1, (0, 1), (0, 1), (0, 1), (0, 0), (1, 1)),
  (-1, (0, 1), (0, 1), (0, 1), (0, 1), (1, 0)),
  (1, (0, 1), (0, 0), (1, 0), (1, 1), (0, 1)),
  (1, (0, 1), (0, 1), (1, 0), (1, 0), (0, 1)),
  (1, (0, 1), (0, 1), (1, 0), (1, 1), (0, 0)),
  (1, (0, 0), (0, 0), (1, 1), (1, 1), (0, 1)),
  (1, (0, 0), (0, 1), (1, 1), (1, 0), (0, 1)),
  (1, (0, 0), (0, 1), (1, 1), (1, 1), (0, 0)),
  (1, (0, 0), (0, 0), (1, 0), (1, 1), (1, 1)),
  (1, (0, 0), (0, 1), (1, 0), (1, 0), (1, 1)),
  (1, (0, 0), (0, 1), (1, 0), (1, 1), (1, 0)),
  (-1, (1, 0), (0, 0), (1, 0), (1, 1), (0, 1)),
  (-1, (1, 0), (0, 1), (1, 0), (1, 0), (0, 1)),
  (-1, (1, 0), (0, 1), (1, 0), (1, 1), (0, 0)),
  (-1, (0, 0), (1, 0), (1, 0), (1, 1), (0, 1)),
  (-1, (0, 0), (1, 1), (1, 0), (1, 0), (0, 1)),
  (-1, (0, 0), (1, 1), (1, 0), (1, 1), (0, 0))
]

def neg64Data : List (ℤ × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ×
    (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) := [
  (-1, (0, 0), (0, 1), (0, 1), (0, 1), (1, 1)),
  (-1, (0, 1), (0, 1), (0, 0), (0, 1), (1, 1)),
  (-1, (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)),
  (-1, (0, 0), (1, 1), (1, 0), (0, 1), (0, 1)),
  (-1, (1, 0), (0, 1), (1, 0), (0, 1), (0, 1)),
  (-1, (0, 0), (1, 1), (0, 0), (1, 1), (0, 1)),
  (-1, (1, 0), (0, 1), (0, 0), (1, 1), (0, 1)),
  (1, (0, 0), (0, 1), (1, 0), (1, 1), (0, 1)),
  (1, (0, 1), (1, 1), (0, 0), (0, 1), (0, 1)),
  (1, (1, 1), (0, 1), (0, 0), (0, 1), (0, 1)),
  (1, (0, 0), (1, 1), (0, 1), (0, 1), (0, 1)),
  (1, (1, 0), (0, 1), (0, 1), (0, 1), (0, 1)),
  (1, (0, 0), (1, 1), (0, 0), (0, 1), (1, 1)),
  (1, (1, 0), (0, 1), (0, 0), (0, 1), (1, 1)),
  (-1, (1, 0), (1, 0), (1, 1), (0, 0), (1, 0)),
  (-1, (1, 1), (1, 0), (1, 0), (0, 0), (1, 0)),
  (-1, (1, 1), (1, 0), (1, 1), (0, 0), (0, 0)),
  (-1, (1, 0), (1, 0), (0, 1), (1, 0), (1, 0)),
  (-1, (1, 1), (1, 0), (0, 0), (1, 0), (1, 0)),
  (-1, (1, 1), (1, 0), (0, 1), (1, 0), (0, 0)),
  (1, (0, 1), (1, 0), (1, 1), (0, 0), (1, 0)),
  (1, (1, 1), (0, 0), (1, 1), (0, 0), (1, 0)),
  (1, (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)),
  (1, (1, 1), (0, 0), (0, 1), (1, 0), (1, 0)),
  (1, (1, 1), (1, 0), (1, 0), (1, 0), (0, 0)),
  (1, (1, 0), (1, 0), (1, 1), (1, 0), (0, 0)),
  (1, (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)),
  (-1, (0, 1), (0, 0), (1, 1), (1, 0), (1, 0)),
  (1, (1, 0), (1, 1), (0, 1), (0, 0), (1, 0)),
  (1, (1, 1), (1, 1), (0, 0), (0, 0), (1, 0)),
  (1, (1, 1), (1, 1), (0, 1), (0, 0), (0, 0)),
  (1, (1, 0), (1, 0), (0, 1), (0, 1), (1, 0)),
  (1, (1, 1), (1, 0), (0, 0), (0, 1), (1, 0)),
  (1, (1, 1), (1, 0), (0, 1), (0, 1), (0, 0)),
  (1, (1, 0), (1, 0), (0, 1), (0, 0), (1, 1)),
  (1, (1, 1), (1, 0), (0, 0), (0, 0), (1, 1)),
  (1, (1, 1), (1, 0), (0, 1), (0, 0), (0, 1)),
  (-1, (1, 0), (1, 1), (1, 0), (1, 0), (0, 0)),
  (-1, (1, 0), (1, 0), (1, 0), (1, 1), (0, 0)),
  (-1, (1, 0), (1, 0), (1, 0), (1, 0), (0, 1)),
  (-1, (0, 1), (1, 1), (0, 1), (0, 0), (1, 0)),
  (-1, (1, 1), (0, 1), (0, 1), (0, 0), (1, 0)),
  (-1, (0, 1), (1, 0), (0, 1), (0, 1), (1, 0)),
  (-1, (1, 1), (0, 0), (0, 1), (0, 1), (1, 0)),
  (-1, (0, 1), (1, 0), (0, 1), (0, 0), (1, 1)),
  (-1, (1, 1), (0, 0), (0, 1), (0, 0), (1, 1)),
  (1, (0, 1), (0, 0), (0, 1), (0, 1), (1, 1)),
  (1, (0, 1), (0, 1), (0, 1), (0, 0), (1, 1)),
  (1, (0, 1), (0, 1), (0, 1), (0, 1), (1, 0)),
  (1, (1, 0), (1, 0), (1, 0), (0, 1), (0, 1)),
  (1, (1, 0), (1, 1), (1, 0), (0, 0), (0, 1)),
  (1, (1, 0), (1, 1), (1, 0), (0, 1), (0, 0)),
  (1, (1, 0), (1, 0), (0, 0), (1, 1), (0, 1)),
  (1, (1, 0), (1, 1), (0, 0), (1, 0), (0, 1)),
  (1, (1, 0), (1, 1), (0, 0), (1, 1), (0, 0)),
  (-1, (1, 1), (1, 0), (0, 0), (0, 1), (0, 1)),
  (-1, (1, 1), (1, 1), (0, 0), (0, 0), (0, 1)),
  (-1, (1, 1), (1, 1), (0, 0), (0, 1), (0, 0)),
  (-1, (1, 0), (1, 0), (0, 1), (0, 1), (0, 1)),
  (-1, (1, 0), (1, 1), (0, 1), (0, 0), (0, 1)),
  (-1, (1, 0), (1, 1), (0, 1), (0, 1), (0, 0)),
  (-1, (1, 0), (1, 0), (0, 0), (0, 1), (1, 1)),
  (-1, (1, 0), (1, 1), (0, 0), (0, 0), (1, 1)),
  (-1, (1, 0), (1, 1), (0, 0), (0, 1), (1, 0))
]

lemma tuples216_filter_pos :
    (tuples216.filter fun t => decide (t.2.1 = (0, 1))).map (fun t => (t.1, t.2.2)) =
      pos64Data :=
  rfl

lemma tuples216_filter_neg :
    (tuples216.filter fun t => decide (t.2.1 = (1, 0))).map (fun t => (t.1, t.2.2)) =
      neg64Data :=
  rfl

lemma sum4M_norm_pos (M1 M2 M3 M4 M5 : Fin 2 → Fin 2 → ℂ) :
    sum4M (edgeMat 1 ⟨1, 1, 0, 0⟩) M1 M2 M3 M4 M5 =
      (pos64Data.map fun t =>
        (t.1 : ℂ) * 2 *
          M1 t.2.1.1 t.2.1.2 *
          M2 t.snd.snd.fst.fst t.snd.snd.fst.snd *
          M3 t.snd.snd.snd.fst.fst t.snd.snd.snd.fst.snd *
          M4 t.snd.snd.snd.snd.fst.fst t.snd.snd.snd.snd.fst.snd *
          M5 t.snd.snd.snd.snd.snd.fst t.snd.snd.snd.snd.snd.snd).sum := by
  unfold sum4M
  rw [list_map_sum_filter_zero tuples216 (fun t => decide (t.2.1 = (0, 1)))]
  · rw [← tuples216_filter_pos, List.map_map]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    have h01 : t.2.1 = (0, 1) := by
      have := (List.mem_filter.mp ht).2
      simpa using this
    rcases t with ⟨sgn, ⟨r0, c0⟩, rest⟩
    dsimp only [Function.comp_def] at h01 ⊢
    rcases Prod.mk.inj h01 with ⟨rfl, rfl⟩
    have h2 : edgeMat 1 ⟨1, 1, 0, 0⟩ 0 1 = 2 := by
      simp [edgeMat]
      norm_num
    rw [h2]
  · intro t _ hne
    have hnot : t.2.1 ≠ (0, 1) := by simpa using hne
    rcases t with ⟨sgn, ⟨r0, c0⟩, rest⟩
    dsimp only at hnot ⊢
    fin_cases r0 <;> fin_cases c0
    · simp [edgeMat]
    · exact (hnot rfl).elim
    · simp [edgeMat]
    · simp [edgeMat]

lemma sum4M_norm_neg (M1 M2 M3 M4 M5 : Fin 2 → Fin 2 → ℂ) :
    sum4M (edgeMat (-1) ⟨1, 1, 0, 0⟩) M1 M2 M3 M4 M5 =
      (neg64Data.map fun t =>
        (t.1 : ℂ) * (-2) *
          M1 t.2.1.1 t.2.1.2 *
          M2 t.snd.snd.fst.fst t.snd.snd.fst.snd *
          M3 t.snd.snd.snd.fst.fst t.snd.snd.snd.fst.snd *
          M4 t.snd.snd.snd.snd.fst.fst t.snd.snd.snd.snd.fst.snd *
          M5 t.snd.snd.snd.snd.snd.fst t.snd.snd.snd.snd.snd.snd).sum := by
  unfold sum4M
  rw [list_map_sum_filter_zero tuples216 (fun t => decide (t.2.1 = (1, 0)))]
  · rw [← tuples216_filter_neg, List.map_map]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    have h10 : t.2.1 = (1, 0) := by
      have := (List.mem_filter.mp ht).2
      simpa using this
    rcases t with ⟨sgn, ⟨r0, c0⟩, rest⟩
    dsimp only [Function.comp_def] at h10 ⊢
    rcases Prod.mk.inj h10 with ⟨rfl, rfl⟩
    have h2 : edgeMat (-1) ⟨1, 1, 0, 0⟩ 1 0 = -2 := by
      simp [edgeMat]
      norm_num
    rw [h2]
  · intro t _ hne
    have hnot : t.2.1 ≠ (1, 0) := by simpa using hne
    rcases t with ⟨sgn, ⟨r0, c0⟩, rest⟩
    dsimp only at hnot ⊢
    fin_cases r0 <;> fin_cases c0
    · simp [edgeMat]
    · simp [edgeMat]
    · exact (hnot rfl).elim
    · simp [edgeMat]

lemma edgeMat_pos_00 (a b c : ℂ) : edgeMat 1 ⟨1, a, b, c⟩ 0 0 = -b := by simp [edgeMat]
lemma edgeMat_pos_01 (a b c : ℂ) : edgeMat 1 ⟨1, a, b, c⟩ 0 1 = 1 + a := by simp [edgeMat]
lemma edgeMat_pos_10 (a b c : ℂ) : edgeMat 1 ⟨1, a, b, c⟩ 1 0 = -1 + a := by simp [edgeMat]
lemma edgeMat_pos_11 (a b c : ℂ) : edgeMat 1 ⟨1, a, b, c⟩ 1 1 = c := by simp [edgeMat]
lemma edgeMat_neg_00 (a b c : ℂ) : edgeMat (-1) ⟨1, a, b, c⟩ 0 0 = b := by simp [edgeMat]
lemma edgeMat_neg_01 (a b c : ℂ) : edgeMat (-1) ⟨1, a, b, c⟩ 0 1 = 1 - a := by
  simp [edgeMat, sub_eq_add_neg]
lemma edgeMat_neg_10 (a b c : ℂ) : edgeMat (-1) ⟨1, a, b, c⟩ 1 0 = -1 - a := by
  simp [edgeMat, sub_eq_add_neg]
lemma edgeMat_neg_11 (a b c : ℂ) : edgeMat (-1) ⟨1, a, b, c⟩ 1 1 = -c := by simp [edgeMat]

set_option maxHeartbeats 800000 in
lemma lhs4H_norm_eq_rhs4H_norm (a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℂ) :
    lhs4H ⟨1, 1, 0, 0⟩ ⟨1, a1, b1, c1⟩ ⟨1, a2, b2, c2⟩ ⟨1, a3, b3, c3⟩
      ⟨1, a4, b4, c4⟩ ⟨1, a5, b5, c5⟩ =
    rhs4H ⟨1, 1, 0, 0⟩ ⟨1, a1, b1, c1⟩ ⟨1, a2, b2, c2⟩ ⟨1, a3, b3, c3⟩
      ⟨1, a4, b4, c4⟩ ⟨1, a5, b5, c5⟩ := by
  unfold lhs4H rhs4H
  rw [sum4M_norm_pos, sum4M_norm_neg]
  simp only [pos64Data, neg64Data, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, edgeMat_pos_00, edgeMat_pos_01, edgeMat_pos_10, edgeMat_pos_11,
    edgeMat_neg_00, edgeMat_neg_01, edgeMat_neg_10, edgeMat_neg_11,
    cr4H, Int.cast_one, Int.cast_neg, one_mul, neg_mul, neg_neg, zero_mul]
  ring

lemma clause5_n4 (u v : Fin 4 → Fin 4 → ℂ)
    (hdt : ∀ i j : Fin 4, i ≠ j → dt 4 u v i j j i ≠ 0) :
    D 4 u v + Dt 4 u v =
      (Cr 4 u v 1 0 0 2) * (Cr 4 u v 2 1 1 3) * (Cr 4 u v 0 3 3 2)
      + (Cr 4 u v 1 0 0 2) * (Cr 4 u v 1 2 2 3) * (Cr 4 u v 0 3 3 1)
      + (Cr 4 u v 1 0 0 3) * (Cr 4 u v 2 1 1 3) * (Cr 4 u v 0 2 2 3)
      + (Cr 4 u v 1 0 0 3) * (Cr 4 u v 0 2 2 1) * (Cr 4 u v 1 3 3 2)
      + (Cr 4 u v 2 0 0 3) * (Cr 4 u v 0 1 1 2) * (Cr 4 u v 1 3 3 2)
      + (Cr 4 u v 2 0 0 3) * (Cr 4 u v 0 1 1 3) * (Cr 4 u v 1 2 2 3)
      + (Cr 4 u v 0 1 1 2) * (Cr 4 u v 0 2 2 3) * (Cr 4 u v 0 3 3 1)
      + (Cr 4 u v 0 1 1 3) * (Cr 4 u v 0 2 2 1) * (Cr 4 u v 0 3 3 2)
      - (Cr 4 u v 0 1 2 3) * (Cr 4 u v 1 2 0 3) * (Cr 4 u v 2 0 1 3)
      - (Cr 4 u v 0 1 3 2) * (Cr 4 u v 1 2 3 0) * (Cr 4 u v 2 0 3 1) := by
  rcases normalize_edge01 u v hdt with ⟨u', v', hdt', hD', hDt', hCr', hinv01⟩
  rw [← hD', ← hDt']
  simp_rw [← hCr']
  have hD := D_eq_contractionVal 4 u' v' hdt'
  have hDt := Dt_eq_contractionVal 4 u' v' hdt'
  let evec (i j : Fin 4) : EdgeVec :=
    ⟨1, invMat 4 u' v' i j 0 0, invMat 4 u' v' i j 0 1, invMat 4 u' v' i j 1 0⟩
  have hPplus : ∀ (i j : Fin 4) (_ : i ≠ j) (r c : Fin 2),
      2 * (projMat 4 u' v' i j * sympJ) r c = edgeMat 1 (evec i j) r c := by
    intro i j hij r c
    have htr : (invMat 4 u' v' i j).trace = 0 := invMat_trace 4 u' v' i j (hdt' i j hij)
    have h11 : invMat 4 u' v' i j 1 1 = -invMat 4 u' v' i j 0 0 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr
      linear_combination htr
    rw [projMat_eq_half_one_add_invMat]
    fin_cases r <;> fin_cases c <;>
    · simp only [edgeMat, evec, sympJ, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul, h11, ↓reduceIte, Fin.zero_eta,
        Fin.mk_one, Fin.reduceEq]
      ring
  have hPminus : ∀ (i j : Fin 4) (_ : i ≠ j) (r c : Fin 2),
      2 * (projMat 4 u' v' j i * sympJ) r c = edgeMat (-1) (evec i j) r c := by
    intro i j hij r c
    have htr : (invMat 4 u' v' i j).trace = 0 := invMat_trace 4 u' v' i j (hdt' i j hij)
    have h11 : invMat 4 u' v' i j 1 1 = -invMat 4 u' v' i j 0 0 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr
      linear_combination htr
    have hanti : invMat 4 u' v' j i = -invMat 4 u' v' i j :=
      invMat_antisymm 4 u' v' i j (hdt' i j hij)
    rw [projMat_eq_half_one_add_invMat, hanti]
    fin_cases r <;> fin_cases c <;>
    · simp only [edgeMat, evec, sympJ, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.neg_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul, h11,
        ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
      ring
  have htr_mul : ∀ (i j k l : Fin 4) (_ : i ≠ j) (_ : k ≠ l),
      (invMat 4 u' v' i j * invMat 4 u' v' k l).trace =
        2 * (evec i j).a * (evec k l).a + (evec i j).b * (evec k l).c +
          (evec i j).c * (evec k l).b := by
    intro i j k l hij hkl
    have ht1 : (invMat 4 u' v' i j).trace = 0 := invMat_trace 4 u' v' i j (hdt' i j hij)
    have ht2 : (invMat 4 u' v' k l).trace = 0 := invMat_trace 4 u' v' k l (hdt' k l hkl)
    have h11a : invMat 4 u' v' i j 1 1 = -invMat 4 u' v' i j 0 0 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at ht1; linear_combination ht1
    have h11b : invMat 4 u' v' k l 1 1 = -invMat 4 u' v' k l 0 0 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at ht2; linear_combination ht2
    simp only [evec, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, h11a, h11b]
    ring
  have hCr_pos : ∀ (i j k l : Fin 4) (_ : i ≠ j) (_ : k ≠ l),
      4 * Cr 4 u' v' i j k l = cr4H 1 (evec i j) (evec k l) := by
    intro i j k l hij hkl
    have hg := invMat_gram 4 u' v' i j k l (hdt' i j hij) (hdt' k l hkl)
    rw [htr_mul i j k l hij hkl] at hg
    unfold cr4H; dsimp only [evec] at hg ⊢
    linear_combination 2 * hg
  have hCr_rev_l : ∀ (i j k l : Fin 4) (_ : i ≠ j) (_ : k ≠ l),
      4 * Cr 4 u' v' j i k l = cr4H (-1) (evec i j) (evec k l) := by
    intro i j k l hij hkl
    have hg := invMat_gram 4 u' v' j i k l (hdt' j i hij.symm) (hdt' k l hkl)
    rw [invMat_antisymm 4 u' v' i j (hdt' i j hij), Matrix.neg_mul, Matrix.trace_neg,
      htr_mul i j k l hij hkl] at hg
    unfold cr4H; dsimp only [evec] at hg ⊢
    linear_combination 2 * hg
  have hCr_rev_r : ∀ (i j k l : Fin 4) (_ : i ≠ j) (_ : k ≠ l),
      4 * Cr 4 u' v' i j l k = cr4H (-1) (evec i j) (evec k l) := by
    intro i j k l hij hkl
    have hg := invMat_gram 4 u' v' i j l k (hdt' i j hij) (hdt' l k hkl.symm)
    rw [invMat_antisymm 4 u' v' k l (hdt' k l hkl), Matrix.mul_neg, Matrix.trace_neg,
      htr_mul i j k l hij hkl] at hg
    unfold cr4H; dsimp only [evec] at hg ⊢
    linear_combination 2 * hg
  have hCr_rev_lr : ∀ (i j k l : Fin 4) (_ : i ≠ j) (_ : k ≠ l),
      4 * Cr 4 u' v' j i l k = cr4H 1 (evec i j) (evec k l) := by
    intro i j k l hij hkl
    have hg := invMat_gram 4 u' v' j i l k (hdt' j i hij.symm) (hdt' l k hkl.symm)
    rw [invMat_antisymm 4 u' v' i j (hdt' i j hij), invMat_antisymm 4 u' v' k l (hdt' k l hkl),
      neg_mul_neg, htr_mul i j k l hij hkl] at hg
    unfold cr4H; dsimp only [evec] at hg ⊢
    linear_combination 2 * hg
  have hL : (64 : ℂ) * (D 4 u' v' + Dt 4 u' v') =
      lhs4H (evec 0 1) (evec 0 2) (evec 0 3) (evec 1 2) (evec 1 3) (evec 2 3) := by
    rw [mul_add, hD, hDt, contractionVal4_eq_sum4M, contractionVal4_eq_sum4M]
    unfold lhs4H
    congr 1
    · congr 1 <;> ext r c
      · exact hPplus 0 1 (by decide) r c
      · exact hPplus 0 2 (by decide) r c
      · exact hPplus 0 3 (by decide) r c
      · exact hPplus 1 2 (by decide) r c
      · exact hPplus 1 3 (by decide) r c
      · exact hPplus 2 3 (by decide) r c
    · congr 1 <;> ext r c
      · exact hPminus 0 1 (by decide) r c
      · exact hPminus 0 2 (by decide) r c
      · exact hPminus 0 3 (by decide) r c
      · exact hPminus 1 2 (by decide) r c
      · exact hPminus 1 3 (by decide) r c
      · exact hPminus 2 3 (by decide) r c
  have hR : (64 : ℂ) * (
      (Cr 4 u' v' 1 0 0 2) * (Cr 4 u' v' 2 1 1 3) * (Cr 4 u' v' 0 3 3 2)
      + (Cr 4 u' v' 1 0 0 2) * (Cr 4 u' v' 1 2 2 3) * (Cr 4 u' v' 0 3 3 1)
      + (Cr 4 u' v' 1 0 0 3) * (Cr 4 u' v' 2 1 1 3) * (Cr 4 u' v' 0 2 2 3)
      + (Cr 4 u' v' 1 0 0 3) * (Cr 4 u' v' 0 2 2 1) * (Cr 4 u' v' 1 3 3 2)
      + (Cr 4 u' v' 2 0 0 3) * (Cr 4 u' v' 0 1 1 2) * (Cr 4 u' v' 1 3 3 2)
      + (Cr 4 u' v' 2 0 0 3) * (Cr 4 u' v' 0 1 1 3) * (Cr 4 u' v' 1 2 2 3)
      + (Cr 4 u' v' 0 1 1 2) * (Cr 4 u' v' 0 2 2 3) * (Cr 4 u' v' 0 3 3 1)
      + (Cr 4 u' v' 0 1 1 3) * (Cr 4 u' v' 0 2 2 1) * (Cr 4 u' v' 0 3 3 2)
      - (Cr 4 u' v' 0 1 2 3) * (Cr 4 u' v' 1 2 0 3) * (Cr 4 u' v' 2 0 1 3)
      - (Cr 4 u' v' 0 1 3 2) * (Cr 4 u' v' 1 2 3 0) * (Cr 4 u' v' 2 0 3 1)) =
      rhs4H (evec 0 1) (evec 0 2) (evec 0 3) (evec 1 2) (evec 1 3) (evec 2 3) := by
    unfold rhs4H
    rw [← hCr_rev_l 0 1 0 2 (by decide) (by decide),
      ← hCr_rev_l 1 2 1 3 (by decide) (by decide),
      ← hCr_rev_r 0 3 2 3 (by decide) (by decide),
      ← hCr_pos 1 2 2 3 (by decide) (by decide),
      ← hCr_rev_r 0 3 1 3 (by decide) (by decide),
      ← hCr_rev_l 0 1 0 3 (by decide) (by decide),
      ← hCr_pos 0 2 2 3 (by decide) (by decide),
      ← hCr_rev_r 0 2 1 2 (by decide) (by decide),
      ← hCr_rev_r 1 3 2 3 (by decide) (by decide),
      ← hCr_rev_l 0 2 0 3 (by decide) (by decide),
      ← hCr_pos 0 1 1 2 (by decide) (by decide),
      ← hCr_pos 0 1 1 3 (by decide) (by decide),
      ← hCr_pos 0 1 2 3 (by decide) (by decide),
      ← hCr_pos 1 2 0 3 (by decide) (by decide),
      ← hCr_rev_l 0 2 1 3 (by decide) (by decide),
      ← hCr_rev_r 0 1 2 3 (by decide) (by decide),
      ← hCr_rev_r 1 2 0 3 (by decide) (by decide),
      ← hCr_rev_lr 0 2 1 3 (by decide) (by decide)]
    ring
  have hevec01 : evec 0 1 = ⟨1, 1, 0, 0⟩ := by
    dsimp only [evec]
    rw [hinv01]
    simp
  have hmain : lhs4H (evec 0 1) (evec 0 2) (evec 0 3) (evec 1 2) (evec 1 3) (evec 2 3) =
      rhs4H (evec 0 1) (evec 0 2) (evec 0 3) (evec 1 2) (evec 1 3) (evec 2 3) := by
    rw [hevec01]
    exact lhs4H_norm_eq_rhs4H_norm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  linear_combination (hL - hR + hmain) / 64

/-! ### Section 5: Elementary `SL_2(ℚ)` Multilinear FFT and lifting `det A` to `ℂ` -/

abbrev Vec2 (K : Type*) := Fin 2 → K

def brK {K : Type*} [CommRing K] (x y : Vec2 K) : K :=
  x 0 * y 1 - x 1 * y 0

def std2 {K : Type*} [CommRing K] : Fin 2 → Vec2 K
  | 0 => ![1, 0]
  | 1 => ![0, 1]

lemma vec2_decomp {K : Type*} [CommRing K] (x : Vec2 K) :
    x = x 0 • std2 0 + x 1 • std2 1 := by
  ext i
  fin_cases i <;> simp [std2]

lemma brK_antisymm {K : Type*} [CommRing K] (x y : Vec2 K) :
    brK y x = -brK x y := by
  unfold brK; ring

lemma brK_mulVec {K : Type*} [CommRing K] (g : Matrix (Fin 2) (Fin 2) K) (x y : Vec2 K) :
    brK (g.mulVec x) (g.mulVec y) = g.det * brK x y := by
  simp only [brK, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

lemma brK_std2_01 {K : Type*} [CommRing K] : brK (std2 0 : Vec2 K) (std2 1) = 1 := by
  simp [brK, std2]

def idx20 {r : ℕ} (s : Fin r) : Fin (2 * r) := ⟨2 * s.val, by omega⟩
def idx21 {r : ℕ} (s : Fin r) : Fin (2 * r) := ⟨2 * s.val + 1, by omega⟩

def matchBracket {K : Type*} [CommRing K] (r : ℕ) (π : Equiv.Perm (Fin (2 * r)))
    (w : Fin (2 * r) → Vec2 K) : K :=
  ∏ s : Fin r, brK (w (π (idx20 s))) (w (π (idx21 s)))

def InBracketSpan (r : ℕ) (F : (Fin (2 * r) → Vec2 ℚ) → ℚ) : Prop :=
  ∃ c : Equiv.Perm (Fin (2 * r)) → ℚ,
    ∀ w, F w = ∑ π : Equiv.Perm (Fin (2 * r)), c π * matchBracket r π w

lemma InBracketSpan.zero (r : ℕ) : InBracketSpan r (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => by simp⟩

lemma InBracketSpan.add {r : ℕ} {F₁ F₂ : (Fin (2 * r) → Vec2 ℚ) → ℚ}
    (h₁ : InBracketSpan r F₁) (h₂ : InBracketSpan r F₂) :
    InBracketSpan r (fun w => F₁ w + F₂ w) := by
  rcases h₁ with ⟨c₁, hc₁⟩
  rcases h₂ with ⟨c₂, hc₂⟩
  refine ⟨fun π => c₁ π + c₂ π, fun w => ?_⟩
  simp only [hc₁, hc₂, add_mul, Finset.sum_add_distrib]

lemma InBracketSpan.smul {r : ℕ} (q : ℚ) {F : (Fin (2 * r) → Vec2 ℚ) → ℚ}
    (h : InBracketSpan r F) :
    InBracketSpan r (fun w => q * F w) := by
  rcases h with ⟨c, hc⟩
  refine ⟨fun π => q * c π, fun w => ?_⟩
  simp only [hc, Finset.mul_sum, mul_assoc]

lemma InBracketSpan.sub {r : ℕ} {F₁ F₂ : (Fin (2 * r) → Vec2 ℚ) → ℚ}
    (h₁ : InBracketSpan r F₁) (h₂ : InBracketSpan r F₂) :
    InBracketSpan r (fun w => F₁ w - F₂ w) := by
  have hneg : InBracketSpan r (fun w => (-1 : ℚ) * F₂ w) := h₂.smul (-1)
  have hadd := h₁.add hneg
  rcases hadd with ⟨c, hc⟩
  exact ⟨c, fun w => by simpa [sub_eq_add_neg] using hc w⟩

lemma InBracketSpan.sum {r : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin (2 * r) → Vec2 ℚ) → ℚ) (h : ∀ i ∈ s, InBracketSpan r (F i)) :
    InBracketSpan r (fun w => ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InBracketSpan.zero r
  | @insert a t hat ih =>
    have ha := h a (Finset.mem_insert_self a t)
    have ht := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hadd := ha.add ht
    rcases hadd with ⟨c, hc⟩
    exact ⟨c, fun w => by dsimp only; rw [Finset.sum_insert hat]; exact hc w⟩

lemma InBracketSpan.compPerm {r : ℕ} {F : (Fin (2 * r) → Vec2 ℚ) → ℚ}
    (h : InBracketSpan r F) (τ : Equiv.Perm (Fin (2 * r))) :
    InBracketSpan r (fun w => F (w ∘ τ)) := by
  rcases h with ⟨c, hc⟩
  refine ⟨fun π => c (τ⁻¹ * π), fun w => ?_⟩
  dsimp only
  rw [hc (w ∘ τ)]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun π => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  rfl

def last0 (r : ℕ) : Fin (2 * (r + 1)) := ⟨2 * r, by omega⟩
def last1 (r : ℕ) : Fin (2 * (r + 1)) := ⟨2 * r + 1, by omega⟩

def head2r {r : ℕ} (w : Fin (2 * (r + 1)) → Vec2 ℚ) : Fin (2 * r) → Vec2 ℚ :=
  fun k => w ⟨k.val, by omega⟩

def ext2 {r : ℕ} (w' : Fin (2 * r) → Vec2 ℚ) (x y : Vec2 ℚ)
    (k : Fin (2 * (r + 1))) : Vec2 ℚ :=
  if h : k.val < 2 * r then w' ⟨k.val, h⟩
  else if k.val = 2 * r then x
  else y

lemma ext2_head2r {r : ℕ} (w : Fin (2 * (r + 1)) → Vec2 ℚ) :
    ext2 (head2r w) (w (last0 r)) (w (last1 r)) = w := by
  funext k
  unfold ext2 head2r
  split_ifs with h1 h2
  · rfl
  · congr 1; ext; simp [last0, h2]
  · congr 1; ext; simp [last1]; omega

lemma ext2_swap_last {r : ℕ} (w : Fin (2 * (r + 1)) → Vec2 ℚ) :
    ext2 (head2r w) (w (last1 r)) (w (last0 r)) = w ∘ Equiv.swap (last0 r) (last1 r) := by
  funext k
  unfold ext2 head2r
  have hne : last0 r ≠ last1 r := by
    intro h; have := congrArg Fin.val h; simp [last0, last1] at this
  split_ifs with h1 h2
  · have hk0 : k ≠ last0 r := by intro h; subst h; simp [last0] at h1
    have hk1 : k ≠ last1 r := by intro h; subst h; simp [last1] at h1
    simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  · have hk0 : k = last0 r := by ext; exact h2
    subst hk0
    simp
  · have hk1 : k = last1 r := by ext; simp [last1]; omega
    subst hk1
    simp

lemma ext2_mulVec {r : ℕ} (g : Matrix (Fin 2) (Fin 2) ℚ)
    (w' : Fin (2 * r) → Vec2 ℚ) (x y : Vec2 ℚ) :
    ext2 (fun k => g.mulVec (w' k)) (g.mulVec x) (g.mulVec y) =
      fun k => g.mulVec (ext2 w' x y k) := by
  funext k
  unfold ext2
  split_ifs <;> rfl

lemma ext2_update_left {r : ℕ} [DecidableEq (Fin (2 * r))] (w' : Fin (2 * r) → Vec2 ℚ) (x y : Vec2 ℚ)
    (i : Fin (2 * r)) (v : Vec2 ℚ) :
    ext2 (Function.update w' i v) x y =
      Function.update (ext2 w' x y) ⟨i.val, by omega⟩ v := by
  funext k
  unfold ext2
  by_cases h : k.val < 2 * r
  · simp only [h, ↓reduceDIte, Function.update]
    by_cases heq : (⟨k.val, h⟩ : Fin (2 * r)) = i
    · have hk : k = ⟨i.val, by omega⟩ := Fin.ext (by simpa using congrArg Fin.val heq)
      simp [hk]
    · have hk : k ≠ ⟨i.val, by omega⟩ := fun h' => heq (Fin.ext (by simpa using congrArg Fin.val h'))
      simp [heq, hk]
  · have hk : k ≠ ⟨i.val, by omega⟩ := fun h' => h (by rw [h']; exact i.isLt)
    simp [h, Function.update, hk]

lemma ext2_update_last0 {r : ℕ} (w' : Fin (2 * r) → Vec2 ℚ) (x x' y : Vec2 ℚ) :
    ext2 w' x' y = Function.update (ext2 w' x y) (last0 r) x' := by
  funext k
  unfold ext2 Function.update
  by_cases hk : k = last0 r
  · subst hk; simp [last0]
  · have hne : k.val ≠ 2 * r := fun h => hk (by ext; exact h)
    simp [hk, hne]

lemma ext2_update_last1 {r : ℕ} (w' : Fin (2 * r) → Vec2 ℚ) (x y y' : Vec2 ℚ) :
    ext2 w' x y' = Function.update (ext2 w' x y) (last1 r) y' := by
  funext k
  unfold ext2 Function.update
  by_cases hk : k = last1 r
  · subst hk; simp [last1]
  · by_cases h1 : k.val < 2 * r
    · simp [hk, h1]
    · have h2 : k.val = 2 * r := by
        have hne : k.val ≠ 2 * r + 1 := fun h => hk (by ext; exact h)
        omega
      simp [hk, h2]

def extendPerm {r : ℕ} (π : Equiv.Perm (Fin (2 * r))) : Equiv.Perm (Fin (2 * (r + 1))) where
  toFun k := if h : k.val < 2 * r then ⟨(π ⟨k.val, h⟩).val, by omega⟩ else k
  invFun k := if h : k.val < 2 * r then ⟨(π.symm ⟨k.val, h⟩).val, by omega⟩ else k
  left_inv k := by
    dsimp only
    split_ifs with h1 h2
    · ext; simp
    · exact (h2 (π ⟨k.val, h1⟩).isLt).elim
    · simp
  right_inv k := by
    dsimp only
    split_ifs with h1 h2
    · ext; simp
    · exact (h2 (π.symm ⟨k.val, h1⟩).isLt).elim
    · simp

lemma extendPerm_injective {r : ℕ} : Function.Injective (@extendPerm r) := by
  intro π₁ π₂ h
  ext k
  have hk := congrArg (fun σ : Equiv.Perm (Fin (2 * (r + 1))) => (σ ⟨k.val, by omega⟩).val) h
  simpa [extendPerm, k.isLt] using hk

lemma matchBracket_extendPerm {r : ℕ} (π : Equiv.Perm (Fin (2 * r)))
    (w : Fin (2 * (r + 1)) → Vec2 ℚ) :
    matchBracket (r + 1) (extendPerm π) w =
      matchBracket r π (head2r w) * brK (w (last0 r)) (w (last1 r)) := by
  unfold matchBracket
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun s _ => ?_
    have h0 : extendPerm π (idx20 s.castSucc) = ⟨(π (idx20 s)).val, by omega⟩ := by
      ext; simp [extendPerm, idx20, show 2 * s.val < 2 * r by omega]
    have h1 : extendPerm π (idx21 s.castSucc) = ⟨(π (idx21 s)).val, by omega⟩ := by
      ext; simp [extendPerm, idx21, show 2 * s.val + 1 < 2 * r by omega]
    rw [h0, h1]
    rfl
  · have h0 : extendPerm π (idx20 (Fin.last r)) = last0 r := by
      ext; simp [extendPerm, idx20, last0]
    have h1 : extendPerm π (idx21 (Fin.last r)) = last1 r := by
      ext; simp [extendPerm, idx21, last1]
    rw [h0, h1]

lemma InBracketSpan.liftLast {r : ℕ} {G : (Fin (2 * r) → Vec2 ℚ) → ℚ}
    (hG : InBracketSpan r G) :
    InBracketSpan (r + 1) (fun w => brK (w (last0 r)) (w (last1 r)) * G (head2r w)) := by
  classical
  rcases hG with ⟨c, hc⟩
  refine ⟨fun σ => if h : ∃ π : Equiv.Perm (Fin (2 * r)), extendPerm π = σ then c (Classical.choose h) else 0, fun w => ?_⟩
  dsimp only
  rw [hc (head2r w), Finset.mul_sum]
  refine Finset.sum_bij_ne_zero (fun π _ _ => extendPerm π) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro π₁ _ _ π₂ _ _ h; exact extendPerm_injective h
  · intro σ _ hne
    by_cases h : ∃ π : Equiv.Perm (Fin (2 * r)), extendPerm π = σ
    · rcases h with ⟨π, rfl⟩
      refine ⟨π, Finset.mem_univ _, ?_, rfl⟩
      intro hf0
      apply hne
      rw [dif_pos ⟨π, rfl⟩]
      have heq : Classical.choose (⟨π, rfl⟩ : ∃ π', extendPerm π' = extendPerm π) = π :=
        extendPerm_injective (Classical.choose_spec (⟨π, rfl⟩ : ∃ π', extendPerm π' = extendPerm π))
      rw [heq, matchBracket_extendPerm]
      have hre : c π * (matchBracket r π (head2r w) * brK (w (last0 r)) (w (last1 r))) =
          brK (w (last0 r)) (w (last1 r)) * (c π * matchBracket r π (head2r w)) := by ring
      rw [hre, hf0]
    · exfalso; apply hne; rw [dif_neg h, zero_mul]
  · intro π _ _
    rw [dif_pos ⟨π, rfl⟩]
    have heq : Classical.choose (⟨π, rfl⟩ : ∃ π', extendPerm π' = extendPerm π) = π :=
      extendPerm_injective (Classical.choose_spec (⟨π, rfl⟩ : ∃ π', extendPerm π' = extendPerm π))
    rw [heq, matchBracket_extendPerm]
    ring

def ext2ML {r : ℕ} (F : MultilinearMap ℚ (fun _ : Fin (2 * (r + 1)) => Vec2 ℚ) ℚ)
    (u₀ u₁ : Vec2 ℚ) : MultilinearMap ℚ (fun _ : Fin (2 * r) => Vec2 ℚ) ℚ where
  toFun w' := F (ext2 w' u₀ u₁)
  map_update_add' w' i x y := by
    simp only [ext2_update_left, F.map_update_add]
  map_update_smul' w' i q x := by
    simp only [ext2_update_left, F.map_update_smul]

def compPermML {N : ℕ} (F : MultilinearMap ℚ (fun _ : Fin N => Vec2 ℚ) ℚ)
    (τ : Equiv.Perm (Fin N)) : MultilinearMap ℚ (fun _ : Fin N => Vec2 ℚ) ℚ where
  toFun w := F (w ∘ τ)
  map_update_add' w i x y := by
    have hupd : ∀ v : Vec2 ℚ, Function.update w i v ∘ τ = Function.update (w ∘ τ) (τ.symm i) v := by
      intro v; funext k
      by_cases hk : k = τ.symm i
      · subst hk; simp
      · have hne : τ k ≠ i := fun h => hk (by rw [← h, τ.symm_apply_apply])
        simp [Function.update, hk, hne]
    simp only [hupd, F.map_update_add]
  map_update_smul' w i q x := by
    have hupd : ∀ v : Vec2 ℚ, Function.update w i v ∘ τ = Function.update (w ∘ τ) (τ.symm i) v := by
      intro v; funext k
      by_cases hk : k = τ.symm i
      · subst hk; simp
      · have hne : τ k ≠ i := fun h => hk (by rw [← h, τ.symm_apply_apply])
        simp [Function.update, hk, hne]
    simp only [hupd, F.map_update_smul]

lemma ml_sub_swap_last {r : ℕ}
    (F : MultilinearMap ℚ (fun _ : Fin (2 * (r + 1)) => Vec2 ℚ) ℚ)
    (w' : Fin (2 * r) → Vec2 ℚ) (x y : Vec2 ℚ) :
    F (ext2 w' x y) - F (ext2 w' y x) =
      brK x y * (F (ext2 w' (std2 0) (std2 1)) - F (ext2 w' (std2 1) (std2 0))) := by
  have hexp : ∀ a b : Vec2 ℚ,
      F (ext2 w' a b) =
        a 0 * b 0 * F (ext2 w' (std2 0) (std2 0)) +
        a 0 * b 1 * F (ext2 w' (std2 0) (std2 1)) +
        a 1 * b 0 * F (ext2 w' (std2 1) (std2 0)) +
        a 1 * b 1 * F (ext2 w' (std2 1) (std2 1)) := by
    intro a b
    have ha := vec2_decomp a
    have hb := vec2_decomp b
    have h1 : F (ext2 w' a b) = a 0 * F (ext2 w' (std2 0) b) + a 1 * F (ext2 w' (std2 1) b) := by
      conv_lhs => rw [ha, ext2_update_last0 w' 0 _ b]
      rw [F.map_update_add, F.map_update_smul, F.map_update_smul,
        ← ext2_update_last0, ← ext2_update_last0]
      simp [smul_eq_mul]
    have h2 : ∀ u : Vec2 ℚ,
        F (ext2 w' u b) = b 0 * F (ext2 w' u (std2 0)) + b 1 * F (ext2 w' u (std2 1)) := by
      intro u
      conv_lhs => rw [hb, ext2_update_last1 w' u 0 _]
      rw [F.map_update_add, F.map_update_smul, F.map_update_smul,
        ← ext2_update_last1, ← ext2_update_last1]
      simp [smul_eq_mul]
    rw [h1, h2 (std2 0), h2 (std2 1)]
    ring
  rw [hexp x y, hexp y x]
  unfold brK
  ring

lemma sum_powerset_neg_one {α : Type*} [DecidableEq α] (A : Finset α) :
    (∑ T ∈ A.powerset, (-1 : ℚ) ^ T.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : (∑ T ∈ s.powerset.image (insert a), (-1 : ℚ) ^ T.card) =
          ∑ T ∈ s.powerset, (-1 : ℚ) ^ (T.card + 1) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun h => has (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem haT]
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha1 : a ∉ T₁ := fun h => has (Finset.mem_powerset.mp hT₁ h)
          have ha2 : a ∉ T₂ := fun h => has (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun u => u.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [himg, ← Finset.sum_add_distrib]
      have h0 : (∑ T ∈ s.powerset, ((-1 : ℚ) ^ T.card + (-1 : ℚ) ^ (T.card + 1))) = 0 := by
        refine Finset.sum_eq_zero fun T _ => ?_
        rw [pow_succ]; ring
      rw [h0, if_neg (Finset.insert_ne_empty a s)]
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
      exact has (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U))

lemma symm_sl2_ml_eq_zero {N : ℕ} (hN : 2 ≤ N)
    (H : MultilinearMap ℚ (fun _ : Fin N => Vec2 ℚ) ℚ)
    (hsymm : ∀ (σ : Equiv.Perm (Fin N)) (w : Fin N → Vec2 ℚ), H (w ∘ σ) = H w)
    (hsl2 : ∀ (g : Matrix (Fin 2) (Fin 2) ℚ), g.det = 1 →
      ∀ w, H (fun k => g.mulVec (w k)) = H w)
    (w : Fin N → Vec2 ℚ) :
    H w = 0 := by
  have hdiag_e0 : H (fun _ => std2 0) = 0 := by
    have hdet2 : (diagSL (2 : ℚ)).det = 1 := by
      simp [diagSL, Matrix.det_fin_two]
    have hmul2 : (diagSL (2 : ℚ)).mulVec (std2 0) = (2 : ℚ) • std2 0 := by
      ext r; fin_cases r <;> simp [diagSL, std2, Matrix.mulVec, dotProduct]
    have hinv := hsl2 (diagSL (2 : ℚ)) hdet2 (fun _ => std2 0)
    simp_rw [hmul2] at hinv
    rw [H.map_smul_univ (fun _ => (2 : ℚ)) (fun _ => std2 0)] at hinv
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hinv
    have hpow_ne : (2 : ℚ) ^ N ≠ 1 := by
      have hge : (4 : ℚ) ≤ (2 : ℚ) ^ N := by
        have h1 : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ N := pow_le_pow_right₀ (by norm_num) hN
        norm_num at h1 ⊢; exact h1
      linarith
    have hfac : ((2 : ℚ) ^ N - 1) * H (fun _ => std2 0) = 0 := by linear_combination hinv
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hpow_ne)
  have hdiag : ∀ v : Vec2 ℚ, H (fun _ => v) = 0 := by
    intro v
    by_cases hv0 : v 0 ≠ 0
    · set g : Matrix (Fin 2) (Fin 2) ℚ := !![v 0, 0; v 1, (v 0)⁻¹]
      have hgd : g.det = 1 := by
        simp [g, Matrix.det_fin_two, mul_inv_cancel₀ hv0]
      have hgv : g.mulVec (std2 0) = v := by
        ext r; fin_cases r <;> simp [g, std2, Matrix.mulVec, dotProduct]
      have := hsl2 g hgd (fun _ => std2 0)
      simp_rw [hgv] at this
      rw [this, hdiag_e0]
    · push Not at hv0
      by_cases hv1 : v 1 ≠ 0
      · set g : Matrix (Fin 2) (Fin 2) ℚ := !![0, -(v 1)⁻¹; v 1, 0]
        have hgd : g.det = 1 := by
          simp [g, Matrix.det_fin_two, inv_mul_cancel₀ hv1]
        have hgv : g.mulVec (std2 0) = v := by
          ext r; fin_cases r <;> simp [g, std2, Matrix.mulVec, dotProduct, hv0]
        have := hsl2 g hgd (fun _ => std2 0)
        simp_rw [hgv] at this
        rw [this, hdiag_e0]
      · push Not at hv1
        have hvz : v = 0 := by ext r; fin_cases r <;> simp [hv0, hv1]
        rw [hvz]
        have hupd : (fun _ : Fin N => (0 : Vec2 ℚ)) =
            Function.update (fun _ : Fin N => (0 : Vec2 ℚ)) ⟨0, by omega⟩ 0 := by
          funext k; simp [Function.update]
        rw [hupd, H.map_update_zero]
  have hpol :
      (∑ S : Finset (Fin N), (-1 : ℚ) ^ (N - S.card) * H (fun _ => ∑ i ∈ S, w i)) =
        ((Nat.factorial N : ℕ) : ℚ) * H w := by
    have hstep1 : ∀ S : Finset (Fin N),
        H (fun _ => ∑ i ∈ S, w i) =
          ∑ f : Fin N → Fin N, if Finset.image f Finset.univ ⊆ S then H (w ∘ f) else 0 := by
      intro S
      rw [H.map_sum_finset (fun _ i => w i) (fun _ => S), ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.image_subset_iff]
      exact ⟨fun h k _ => h k, fun h k => h k trivial⟩
    simp_rw [hstep1, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ f : Fin N → Fin N,
        (∑ S : Finset (Fin N),
          (-1 : ℚ) ^ (N - S.card) * (if Finset.image f Finset.univ ⊆ S then H (w ∘ f) else 0)) =
        (if Function.Bijective f then 1 else 0) * H (w ∘ f) := by
      intro f
      have hpull : (∑ S : Finset (Fin N),
          (-1 : ℚ) ^ (N - S.card) * (if Finset.image f Finset.univ ⊆ S then H (w ∘ f) else 0)) =
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => Finset.image f Finset.univ ⊆ S),
            (-1 : ℚ) ^ (N - S.card)) * H (w ∘ f) := by
        simp_rw [mul_ite, mul_zero]
        rw [Finset.sum_mul, ← Finset.sum_filter]
      rw [hpull]
      congr 1
      set I : Finset (Fin N) := Finset.image f Finset.univ
      have hbij : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => I ⊆ S),
          (-1 : ℚ) ^ (N - S.card)) =
          ∑ T ∈ (Finset.univ \ I).powerset, (-1 : ℚ) ^ T.card := by
        refine Finset.sum_bij (fun S _ => Finset.univ \ S) ?_ ?_ ?_ ?_
        · intro S hS
          have hIS : I ⊆ S := (Finset.mem_filter.mp hS).2
          refine Finset.mem_powerset.mpr fun x hx => ?_
          rw [Finset.mem_sdiff] at hx ⊢
          exact ⟨Finset.mem_univ x, fun hxI => hx.2 (hIS hxI)⟩
        · intro S₁ _ S₂ _ heq
          ext x
          have hx := Finset.ext_iff.mp heq x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
          tauto
        · intro T hT
          have hTI : T ⊆ Finset.univ \ I := Finset.mem_powerset.mp hT
          refine ⟨Finset.univ \ T, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hxI => ?_⟩
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ x, fun hxT => (Finset.mem_sdiff.mp (hTI hxT)).2 hxI⟩
          · ext x
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        · intro S _
          congr 1
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
            Finset.card_univ, Fintype.card_fin]
      rw [hbij, sum_powerset_neg_one]
      have hiff : Finset.univ \ I = ∅ ↔ Function.Bijective f := by
        rw [Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff]
        have hsurj : I = Finset.univ ↔ Function.Surjective f := by
          rw [Finset.eq_univ_iff_forall]
          simp [I, Function.Surjective]
        rw [hsurj]
        exact ⟨fun h => ⟨(Finite.injective_iff_surjective).mpr h, h⟩, fun h => h.2⟩
      by_cases hb : Function.Bijective f
      · rw [if_pos (hiff.mpr hb), if_pos hb]
      · rw [if_neg (mt hiff.mp hb), if_neg hb]
    simp_rw [hinner]
    have hsum_perm :
        (∑ f : Fin N → Fin N, (if Function.Bijective f then (1 : ℚ) else 0) * H (w ∘ f)) =
        ∑ σ : Equiv.Perm (Fin N), H (w ∘ σ) := by
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin N)) _ => (σ : Fin N → Fin N)) ?_ ?_ ?_ ?_
      · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
      · intro σ₁ _ σ₂ _ h; exact Equiv.coe_fn_injective h
      · intro f hf
        have hbf := (Finset.mem_filter.mp hf).2
        exact ⟨Equiv.ofBijective f hbf, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hsum_perm]
    simp_rw [hsymm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hzero :
      (∑ S : Finset (Fin N), (-1 : ℚ) ^ (N - S.card) * H (fun _ => ∑ i ∈ S, w i)) = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [hdiag, mul_zero]
  rw [hzero] at hpol
  have hfac_ne : ((Nat.factorial N : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  exact (mul_eq_zero.mp hpol.symm).resolve_left hfac_ne

lemma perm_conj_swap {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) (x y : α) :
    τ * Equiv.swap x y * τ⁻¹ = Equiv.swap (τ x) (τ y) := by
  ext k
  change τ (Equiv.swap x y (τ.symm k)) = Equiv.swap (τ x) (τ y) k
  by_cases hkx : k = τ x
  · subst hkx; simp
  · by_cases hky : k = τ y
    · subst hky; simp
    · have hx : τ.symm k ≠ x := fun h => hkx (by rw [← h, τ.apply_symm_apply])
      have hy : τ.symm k ≠ y := fun h => hky (by rw [← h, τ.apply_symm_apply])
      rw [Equiv.swap_apply_of_ne_of_ne hx hy, τ.apply_symm_apply,
        Equiv.swap_apply_of_ne_of_ne hkx hky]

theorem sl2_multilinear_fft : ∀ (r : ℕ)
    (F : MultilinearMap ℚ (fun _ : Fin (2 * r) => Vec2 ℚ) ℚ),
    (∀ (g : Matrix (Fin 2) (Fin 2) ℚ), g.det = 1 →
      ∀ w, F (fun k => g.mulVec (w k)) = F w) →
    InBracketSpan r F := by
  intro r
  induction r with
  | zero =>
    intro F _
    refine ⟨fun _ => F (fun k => Fin.elim0 k), fun w => ?_⟩
    have hw : w = fun k => Fin.elim0 k := funext fun k => Fin.elim0 k
    rw [hw]
    simp [matchBracket]
  | succ r ih =>
    intro F hFsl2
    have hswap_last : ∀ (F' : MultilinearMap ℚ (fun _ : Fin (2 * (r + 1)) => Vec2 ℚ) ℚ),
        (∀ (g : Matrix (Fin 2) (Fin 2) ℚ), g.det = 1 →
          ∀ w, F' (fun k => g.mulVec (w k)) = F' w) →
        InBracketSpan (r + 1) (fun w => F' w - F' (w ∘ Equiv.swap (last0 r) (last1 r))) := by
      intro F' hF'sl2
      let G : MultilinearMap ℚ (fun _ : Fin (2 * r) => Vec2 ℚ) ℚ :=
        ext2ML F' (std2 0) (std2 1) - ext2ML F' (std2 1) (std2 0)
      have hGsl2 : ∀ (g : Matrix (Fin 2) (Fin 2) ℚ), g.det = 1 →
          ∀ w', G (fun k => g.mulVec (w' k)) = G w' := by
        intro g hg w'
        have h1 := hF'sl2 g hg (ext2 w' (std2 0) (std2 1))
        have h2 := hF'sl2 g hg (ext2 w' (std2 1) (std2 0))
        rw [← ext2_mulVec] at h1 h2
        have hsub : G w' = F' (ext2 (fun k => g.mulVec (w' k)) (g.mulVec (std2 0)) (g.mulVec (std2 1))) -
            F' (ext2 (fun k => g.mulVec (w' k)) (g.mulVec (std2 1)) (g.mulVec (std2 0))) := by
          change F' (ext2 w' (std2 0) (std2 1)) - F' (ext2 w' (std2 1) (std2 0)) = _
          rw [h1, h2]
        rw [ml_sub_swap_last, brK_mulVec, hg, brK_std2_01, one_mul, one_mul] at hsub
        exact hsub.symm
      have hGspan : InBracketSpan r G := ih G hGsl2
      have hlift := hGspan.liftLast
      rcases hlift with ⟨c, hc⟩
      refine ⟨c, fun w => ?_⟩
      dsimp only
      have h1 : F' w = F' (ext2 (head2r w) (w (last0 r)) (w (last1 r))) :=
        congrArg F' (ext2_head2r w).symm
      have h2 : F' (w ∘ Equiv.swap (last0 r) (last1 r)) =
          F' (ext2 (head2r w) (w (last1 r)) (w (last0 r))) :=
        congrArg F' (ext2_swap_last w).symm
      rw [h1, h2, ml_sub_swap_last]
      exact hc w
    have hswap : ∀ (a b : Fin (2 * (r + 1))), a ≠ b →
        InBracketSpan (r + 1) (fun w => F w - F (w ∘ Equiv.swap a b)) := by
      intro a b hab
      let τ₁ : Equiv.Perm (Fin (2 * (r + 1))) := Equiv.swap (last0 r) a
      let τ : Equiv.Perm (Fin (2 * (r + 1))) := Equiv.swap (τ₁ (last1 r)) b * τ₁
      have h01 : last0 r ≠ last1 r := by
        intro h; have := congrArg Fin.val h; simp [last0, last1] at this
      have hτ0 : τ (last0 r) = a := by
        have h1 : τ₁ (last0 r) = a := Equiv.swap_apply_left (last0 r) a
        have hne1 : a ≠ τ₁ (last1 r) := by
          intro h
          exact h01 (τ₁.injective (h1.trans h))
        change Equiv.swap (τ₁ (last1 r)) b (τ₁ (last0 r)) = a
        rw [h1, Equiv.swap_apply_of_ne_of_ne hne1 hab]
      have hτ1 : τ (last1 r) = b := by
        change Equiv.swap (τ₁ (last1 r)) b (τ₁ (last1 r)) = b
        exact Equiv.swap_apply_left _ _
      have hconj : τ * Equiv.swap (last0 r) (last1 r) * τ⁻¹ = Equiv.swap a b := by
        rw [perm_conj_swap, hτ0, hτ1]
      have hFτ_sl2 : ∀ (g : Matrix (Fin 2) (Fin 2) ℚ), g.det = 1 →
          ∀ w, compPermML F τ⁻¹ (fun k => g.mulVec (w k)) = compPermML F τ⁻¹ w := by
        intro g hg w
        exact hFsl2 g hg (w ∘ ⇑(τ⁻¹))
      have hsp := (hswap_last (compPermML F τ⁻¹) hFτ_sl2).compPerm τ
      rcases hsp with ⟨c, hc⟩
      refine ⟨c, fun w => ?_⟩
      dsimp only
      have hlhs : (compPermML F τ⁻¹) (w ∘ τ) -
          (compPermML F τ⁻¹) ((w ∘ τ) ∘ Equiv.swap (last0 r) (last1 r)) =
          F w - F (w ∘ Equiv.swap a b) := by
        change F ((w ∘ τ) ∘ ⇑(τ⁻¹)) - F (((w ∘ τ) ∘ Equiv.swap (last0 r) (last1 r)) ∘ ⇑(τ⁻¹)) = _
        have h1 : (w ∘ τ) ∘ ⇑(τ⁻¹) = w := by funext k; exact congrArg w (τ.apply_symm_apply k)
        have h2 : ((w ∘ τ) ∘ Equiv.swap (last0 r) (last1 r)) ∘ ⇑(τ⁻¹) = w ∘ Equiv.swap a b := by
          funext k
          change w ((τ * Equiv.swap (last0 r) (last1 r) * τ⁻¹) k) = w (Equiv.swap a b k)
          rw [hconj]
        rw [h1, h2]
      rw [← hlhs]
      exact hc w
    have hall_perm : ∀ σ : Equiv.Perm (Fin (2 * (r + 1))),
        InBracketSpan (r + 1) (fun w => F w - F (w ∘ σ)) := by
      intro σ
      induction σ using Equiv.Perm.swap_induction_on with
      | one =>
        simpa using InBracketSpan.zero (r + 1)
      | swap_mul σ' a b hab ihσ =>
        have h1 := hswap a b hab
        have h2 := ihσ.compPerm (Equiv.swap a b)
        have hadd := h1.add h2
        rcases hadd with ⟨c, hc⟩
        refine ⟨c, fun w => ?_⟩
        dsimp only
        have heq : F w - F (w ∘ ⇑(Equiv.swap a b * σ')) =
            (F w - F (w ∘ Equiv.swap a b)) +
              (F (w ∘ Equiv.swap a b) - F ((w ∘ Equiv.swap a b) ∘ σ')) := by
          have hcomp : (w ∘ Equiv.swap a b) ∘ σ' = w ∘ ⇑(Equiv.swap a b * σ') := rfl
          rw [hcomp]; ring
        rw [heq]
        exact hc w
    let N : ℕ := 2 * (r + 1)
    let H : MultilinearMap ℚ (fun _ : Fin (2 * (r + 1)) => Vec2 ℚ) ℚ :=
      (((Nat.factorial N : ℕ) : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin (2 * (r + 1))), compPermML F σ
    have hH_app : ∀ w : Fin (2 * (r + 1)) → Vec2 ℚ,
        H w = (((Nat.factorial N : ℕ) : ℚ)⁻¹) * ∑ σ : Equiv.Perm (Fin (2 * (r + 1))), F (w ∘ σ) := by
      intro w
      change (((Nat.factorial N : ℕ) : ℚ)⁻¹) *
          (∑ σ : Equiv.Perm (Fin (2 * (r + 1))), compPermML F σ) w = _
      rw [sum_apply]
      rfl
    have hH_symm : ∀ (τ : Equiv.Perm (Fin (2 * (r + 1)))) (w : Fin (2 * (r + 1)) → Vec2 ℚ),
        H (w ∘ τ) = H w := by
      intro τ w
      rw [hH_app, hH_app]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl
    have hH_sl2 : ∀ (g : Matrix (Fin 2) (Fin 2) ℚ), g.det = 1 →
        ∀ w : Fin (2 * (r + 1)) → Vec2 ℚ, H (fun k => g.mulVec (w k)) = H w := by
      intro g hg w
      rw [hH_app, hH_app]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact hFsl2 g hg (w ∘ σ)
    have hH_zero : ∀ w : Fin (2 * (r + 1)) → Vec2 ℚ, H w = 0 :=
      fun w => symm_sl2_ml_eq_zero (by omega) H hH_symm hH_sl2 w
    have hsum_span : InBracketSpan (r + 1)
        (fun w => (((Nat.factorial N : ℕ) : ℚ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin (2 * (r + 1))), (F w - F (w ∘ σ))) :=
      (InBracketSpan.sum (Finset.univ : Finset (Equiv.Perm (Fin (2 * (r + 1)))))
        (fun σ w => F w - F (w ∘ σ))
        (fun σ _ => hall_perm σ)).smul _
    rcases hsum_span with ⟨c, hc⟩
    refine ⟨c, fun w => ?_⟩
    have hfac_ne : ((Nat.factorial N : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hFw : F w = (((Nat.factorial N : ℕ) : ℚ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin (2 * (r + 1))), (F w - F (w ∘ σ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul,
        ← hH_app w, hH_zero w, sub_zero]
    rw [hFw]
    exact hc w

/-! ### Section 5b: Indexing off-diagonal pairs and lifting `det A` from `ℚ` to `ℂ` -/

abbrev PairLT (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }
abbrev Idx (n : ℕ) := { p : Fin n × Fin n // p.1 ≠ p.2 }

lemma card_pairLT (n : ℕ) : Fintype.card (PairLT n) = n * (n - 1) / 2 := by
  have h1 : (Finset.univ : Finset (Fin n × Fin n)).card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card +
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card +
      (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card := by
    have hdisj1 : Disjoint
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) := by
      rw [Finset.disjoint_filter]; intro p _ hlt heq; exact ne_of_lt hlt heq
    have hdisj2 : Disjoint
        ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪
          (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2))
        (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with hlt | heq
      · exact lt_asymm hlt hp2
      · exact ne_of_gt hp2 heq
    have hunion : (Finset.univ : Finset (Fin n × Fin n)) =
        ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪
          (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2)) ∪
        (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hgt : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
  have heq : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
    have : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card =
        (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (h1.symm.trans (h.trans h2))
      · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hlt_card : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card =
      Fintype.card (PairLT n) := by
    rw [Fintype.card_subtype]
  have htot : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by
    simp
  rw [htot, hgt, heq, hlt_card] at h1
  have hmul : n * (n - 1) = 2 * Fintype.card (PairLT n) := by
    cases n with
    | zero => simp at h1 ⊢
    | succ k =>
      have hk1 : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      have hk2 : (k + 1) * (k + 1 - 1) = (k + 1) * k := rfl
      omega
  omega

noncomputable def pairEquiv (n : ℕ) : Fin (n * (n - 1) / 2) ≃ PairLT n :=
  Fintype.equivOfCardEq (by simp [card_pairLT])

noncomputable def offDiagEquiv (n : ℕ) : Idx n ≃ Fin (2 * (n * (n - 1) / 2)) where
  toFun p :=
    if hlt : p.1.1 < p.1.2 then
      idx20 ((pairEquiv n).symm ⟨p.1, hlt⟩)
    else
      idx21 ((pairEquiv n).symm ⟨(p.1.2, p.1.1), lt_of_le_of_ne (not_lt.mp hlt) p.2.symm⟩)
  invFun k :=
    let s : Fin (n * (n - 1) / 2) := ⟨k.val / 2, by omega⟩
    let e := pairEquiv n s
    if k.val % 2 = 0 then ⟨(e.1.1, e.1.2), ne_of_lt e.2⟩
    else ⟨(e.1.2, e.1.1), ne_of_gt e.2⟩
  left_inv p := by
    dsimp only
    by_cases hlt : p.1.1 < p.1.2
    · rw [dif_pos hlt]
      set s := (pairEquiv n).symm ⟨p.1, hlt⟩
      have hmod : (idx20 s).val % 2 = 0 := by simp [idx20]
      have hdiv : (⟨(idx20 s).val / 2, by omega⟩ : Fin (n * (n - 1) / 2)) = s := by
        ext; simp [idx20]
      rw [if_pos hmod, hdiv]
      ext <;> simp [s]
    · rw [dif_neg hlt]
      set s := (pairEquiv n).symm ⟨(p.1.2, p.1.1), lt_of_le_of_ne (not_lt.mp hlt) p.2.symm⟩
      have hmod : (idx21 s).val % 2 ≠ 0 := by simp [idx21]
      have hdiv : (⟨(idx21 s).val / 2, by omega⟩ : Fin (n * (n - 1) / 2)) = s := by
        ext; simp [idx21]; omega
      rw [if_neg hmod, hdiv]
      ext <;> simp [s]
  right_inv k := by
    dsimp only
    set s : Fin (n * (n - 1) / 2) := ⟨k.val / 2, by omega⟩
    set e := pairEquiv n s
    by_cases hmod : k.val % 2 = 0
    · rw [if_pos hmod, dif_pos e.2]
      have heq : (pairEquiv n).symm ⟨(e.1.1, e.1.2), e.2⟩ = s := by
        have : (⟨(e.1.1, e.1.2), e.2⟩ : PairLT n) = e := Subtype.ext (Prod.ext rfl rfl)
        rw [this, Equiv.symm_apply_apply]
      rw [heq]
      ext; simp [idx20, s]; omega
    · rw [if_neg hmod, dif_neg (not_lt_of_gt e.2)]
      have heq : (pairEquiv n).symm ⟨(e.1.1, e.1.2), lt_of_le_of_ne (le_of_lt e.2) (ne_of_lt e.2)⟩ = s := by
        have : (⟨(e.1.1, e.1.2), lt_of_le_of_ne (le_of_lt e.2) (ne_of_lt e.2)⟩ : PairLT n) = e :=
          Subtype.ext (Prod.ext rfl rfl)
        rw [this, Equiv.symm_apply_apply]
      rw [heq]
      ext; simp [idx21, s]; omega

noncomputable def toGrid {K : Type*} [CommRing K] (n : ℕ)
    (w : Fin (2 * (n * (n - 1) / 2)) → Vec2 K) (i j : Fin n) : Vec2 K :=
  if hij : i ≠ j then w (offDiagEquiv n ⟨(i, j), hij⟩) else 0

lemma toGrid_mulVec {K : Type*} [CommRing K] (n : ℕ)
    (g : Matrix (Fin 2) (Fin 2) K) (w : Fin (2 * (n * (n - 1) / 2)) → Vec2 K) (i j : Fin n) :
    toGrid n (fun k => g.mulVec (w k)) i j = g.mulVec (toGrid n w i j) := by
  unfold toGrid
  split_ifs
  · rfl
  · simp

noncomputable def detML (K : Type*) [CommRing K] (n : ℕ) :
    MultilinearMap K (fun _ : Fin (2 * (n * (n - 1) / 2)) => Vec2 K) K where
  toFun w := (AK (toGrid n w)).det
  map_update_add' w k x y := by
    set p := (offDiagEquiv n).symm k
    set j₀ := p.1.1
    set i₀ := p.1.2
    have hji : j₀ ≠ i₀ := p.2
    have hpp_other : ∀ (v : Vec2 K) (j : Fin n), j ≠ j₀ →
        ppK (toGrid n (Function.update w k v)) j = ppK (toGrid n w) j := by
      intro v j hj
      unfold ppK linK
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with hij
      · rfl
      · have hne : offDiagEquiv n ⟨(j, i), Ne.symm hij⟩ ≠ k := by
          intro heq
          have : (⟨(j, i), Ne.symm hij⟩ : Idx n) = p := by
            rw [← (offDiagEquiv n).symm_apply_apply ⟨(j, i), Ne.symm hij⟩, heq]
          exact hj (congrArg (fun q : Idx n => q.1.1) this)
        simp [toGrid, Ne.symm hij, Function.update, hne]
    have hpp_j0 : ppK (toGrid n (Function.update w k (x + y))) j₀ =
        ppK (toGrid n (Function.update w k x)) j₀ + ppK (toGrid n (Function.update w k y)) j₀ := by
      have hsplit : ∀ v : Vec2 K,
          ppK (toGrid n (Function.update w k v)) j₀ =
            linK (toGrid n (Function.update w k v)) j₀ i₀ *
              ∏ i ∈ Finset.univ.erase i₀, if i = j₀ then 1 else linK (toGrid n w) j₀ i := by
        intro v
        unfold ppK
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), if_neg hji.symm]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        split_ifs with hij
        · rfl
        · have hi_ne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          have hne : offDiagEquiv n ⟨(j₀, i), Ne.symm hij⟩ ≠ k := by
            intro heq
            have : (⟨(j₀, i), Ne.symm hij⟩ : Idx n) = p := by
              rw [← (offDiagEquiv n).symm_apply_apply ⟨(j₀, i), Ne.symm hij⟩, heq]
            exact hi_ne (congrArg (fun q : Idx n => q.1.2) this)
          simp [linK, toGrid, Ne.symm hij, Function.update, hne]
      rw [hsplit (x + y), hsplit x, hsplit y, ← add_mul]
      congr 1
      have hk_eq : offDiagEquiv n ⟨(j₀, i₀), hji⟩ = k := by
        have : (⟨(j₀, i₀), hji⟩ : Idx n) = p := Subtype.ext (Prod.ext rfl rfl)
        rw [this, Equiv.apply_symm_apply]
      have hval : ∀ v : Vec2 K, toGrid n (Function.update w k v) j₀ i₀ = v := fun v => by
        unfold toGrid
        rw [dif_pos hji, hk_eq, Function.update_self]
      unfold linK
      rw [hval (x + y), hval x, hval y]
      simp only [Pi.add_apply, map_add]
      ring
    have hmat_add : AK (toGrid n (Function.update w k (x + y))) =
        Matrix.updateCol (AK (toGrid n w)) j₀
          (fun r => (ppK (toGrid n (Function.update w k x)) j₀).coeff (n - 1 - r.val) +
            (ppK (toGrid n (Function.update w k y)) j₀).coeff (n - 1 - r.val)) := by
      ext r j
      by_cases hj : j = j₀
      · subst hj
        simp [AK, Matrix.updateCol, hpp_j0]
      · simp [AK, Matrix.updateCol, hj, hpp_other _ j hj]
    have hmat_x : AK (toGrid n (Function.update w k x)) =
        Matrix.updateCol (AK (toGrid n w)) j₀
          (fun r => (ppK (toGrid n (Function.update w k x)) j₀).coeff (n - 1 - r.val)) := by
      ext r j
      by_cases hj : j = j₀
      · subst hj; simp [AK, Matrix.updateCol]
      · simp [AK, Matrix.updateCol, hj, hpp_other _ j hj]
    have hmat_y : AK (toGrid n (Function.update w k y)) =
        Matrix.updateCol (AK (toGrid n w)) j₀
          (fun r => (ppK (toGrid n (Function.update w k y)) j₀).coeff (n - 1 - r.val)) := by
      ext r j
      by_cases hj : j = j₀
      · subst hj; simp [AK, Matrix.updateCol]
      · simp [AK, Matrix.updateCol, hj, hpp_other _ j hj]
    rw [hmat_add, hmat_x, hmat_y]
    exact Matrix.det_updateCol_add _ j₀ _ _
  map_update_smul' w k q x := by
    set p := (offDiagEquiv n).symm k
    set j₀ := p.1.1
    set i₀ := p.1.2
    have hji : j₀ ≠ i₀ := p.2
    have hpp_other : ∀ (v : Vec2 K) (j : Fin n), j ≠ j₀ →
        ppK (toGrid n (Function.update w k v)) j = ppK (toGrid n w) j := by
      intro v j hj
      unfold ppK linK
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with hij
      · rfl
      · have hne : offDiagEquiv n ⟨(j, i), Ne.symm hij⟩ ≠ k := by
          intro heq
          have : (⟨(j, i), Ne.symm hij⟩ : Idx n) = p := by
            rw [← (offDiagEquiv n).symm_apply_apply ⟨(j, i), Ne.symm hij⟩, heq]
          exact hj (congrArg (fun q : Idx n => q.1.1) this)
        simp [toGrid, Ne.symm hij, Function.update, hne]
    have hpp_j0 : ppK (toGrid n (Function.update w k (q • x))) j₀ =
        C q * ppK (toGrid n (Function.update w k x)) j₀ := by
      have hsplit : ∀ v : Vec2 K,
          ppK (toGrid n (Function.update w k v)) j₀ =
            linK (toGrid n (Function.update w k v)) j₀ i₀ *
              ∏ i ∈ Finset.univ.erase i₀, if i = j₀ then 1 else linK (toGrid n w) j₀ i := by
        intro v
        unfold ppK
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), if_neg hji.symm]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        split_ifs with hij
        · rfl
        · have hi_ne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          have hne : offDiagEquiv n ⟨(j₀, i), Ne.symm hij⟩ ≠ k := by
            intro heq
            have : (⟨(j₀, i), Ne.symm hij⟩ : Idx n) = p := by
              rw [← (offDiagEquiv n).symm_apply_apply ⟨(j₀, i), Ne.symm hij⟩, heq]
            exact hi_ne (congrArg (fun q : Idx n => q.1.2) this)
          simp [linK, toGrid, Ne.symm hij, Function.update, hne]
      rw [hsplit (q • x), hsplit x, ← mul_assoc]
      congr 1
      have hk_eq : offDiagEquiv n ⟨(j₀, i₀), hji⟩ = k := by
        have : (⟨(j₀, i₀), hji⟩ : Idx n) = p := Subtype.ext (Prod.ext rfl rfl)
        rw [this, Equiv.apply_symm_apply]
      have hval : ∀ v : Vec2 K, toGrid n (Function.update w k v) j₀ i₀ = v := fun v => by
        unfold toGrid
        rw [dif_pos hji, hk_eq, Function.update_self]
      unfold linK
      rw [hval (q • x), hval x]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    have hmat_smul : AK (toGrid n (Function.update w k (q • x))) =
        Matrix.updateCol (AK (toGrid n w)) j₀
          (q • fun r => (ppK (toGrid n (Function.update w k x)) j₀).coeff (n - 1 - r.val)) := by
      ext r j
      by_cases hj : j = j₀
      · subst hj
        simp [AK, Matrix.updateCol, hpp_j0, coeff_C_mul]
      · simp [AK, Matrix.updateCol, hj, hpp_other _ j hj]
    have hmat_x : AK (toGrid n (Function.update w k x)) =
        Matrix.updateCol (AK (toGrid n w)) j₀
          (fun r => (ppK (toGrid n (Function.update w k x)) j₀).coeff (n - 1 - r.val)) := by
      ext r j
      by_cases hj : j = j₀
      · subst hj; simp [AK, Matrix.updateCol]
      · simp [AK, Matrix.updateCol, hj, hpp_other _ j hj]
    rw [hmat_smul, hmat_x]
    exact Matrix.det_updateCol_smul _ j₀ q _

def matchBracketML (K : Type*) [CommRing K] (r : ℕ) (π : Equiv.Perm (Fin (2 * r))) :
    MultilinearMap K (fun _ : Fin (2 * r) => Vec2 K) K where
  toFun w := matchBracket r π w
  map_update_add' w k x y := by
    set s₀ : Fin r := ⟨(π.symm k).val / 2, by omega⟩
    have hother : ∀ (v : Vec2 K) (s : Fin r), s ≠ s₀ →
        brK (Function.update w k v (π (idx20 s))) (Function.update w k v (π (idx21 s))) =
          brK (w (π (idx20 s))) (w (π (idx21 s))) := by
      intro v s hs
      have hne0 : π (idx20 s) ≠ k := by
        intro heq; apply hs
        have h1 : idx20 s = π.symm k := by rw [← heq, π.symm_apply_apply]
        ext; change s.val = (π.symm k).val / 2; rw [← h1]; simp [idx20]
      have hne1 : π (idx21 s) ≠ k := by
        intro heq; apply hs
        have h1 : idx21 s = π.symm k := by rw [← heq, π.symm_apply_apply]
        ext; change s.val = (π.symm k).val / 2; rw [← h1]; simp [idx21]; omega
      simp [Function.update, hne0, hne1]
    have hsplit : ∀ v : Vec2 K,
        matchBracket r π (Function.update w k v) =
          brK (Function.update w k v (π (idx20 s₀))) (Function.update w k v (π (idx21 s₀))) *
            ∏ s ∈ Finset.univ.erase s₀, brK (w (π (idx20 s))) (w (π (idx21 s))) := by
      intro v
      unfold matchBracket
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
      congr 1
      exact Finset.prod_congr rfl fun s hs => hother v s (Finset.ne_of_mem_erase hs)
    rw [hsplit (x + y), hsplit x, hsplit y, ← add_mul]
    congr 1
    by_cases hmod : (π.symm k).val % 2 = 0
    · have h0 : π (idx20 s₀) = k := by
        have : idx20 s₀ = π.symm k := by ext; simp [idx20, s₀]; omega
        rw [this, π.apply_symm_apply]
      have h1 : π (idx21 s₀) ≠ k := by
        intro heq
        have : idx21 s₀ = π.symm k := by rw [← heq, π.symm_apply_apply]
        have := congrArg Fin.val this; simp [idx21, s₀] at this; omega
      simp only [h0, Function.update_self, Function.update_of_ne h1, brK, Pi.add_apply]
      ring
    · have h1 : π (idx21 s₀) = k := by
        have : idx21 s₀ = π.symm k := by ext; simp [idx21, s₀]; omega
        rw [this, π.apply_symm_apply]
      have h0 : π (idx20 s₀) ≠ k := by
        intro heq
        have : idx20 s₀ = π.symm k := by rw [← heq, π.symm_apply_apply]
        have := congrArg Fin.val this; simp [idx20, s₀] at this; omega
      simp only [h1, Function.update_self, Function.update_of_ne h0, brK, Pi.add_apply]
      ring
  map_update_smul' w k q x := by
    set s₀ : Fin r := ⟨(π.symm k).val / 2, by omega⟩
    have hother : ∀ (v : Vec2 K) (s : Fin r), s ≠ s₀ →
        brK (Function.update w k v (π (idx20 s))) (Function.update w k v (π (idx21 s))) =
          brK (w (π (idx20 s))) (w (π (idx21 s))) := by
      intro v s hs
      have hne0 : π (idx20 s) ≠ k := by
        intro heq; apply hs
        have h1 : idx20 s = π.symm k := by rw [← heq, π.symm_apply_apply]
        ext; change s.val = (π.symm k).val / 2; rw [← h1]; simp [idx20]
      have hne1 : π (idx21 s) ≠ k := by
        intro heq; apply hs
        have h1 : idx21 s = π.symm k := by rw [← heq, π.symm_apply_apply]
        ext; change s.val = (π.symm k).val / 2; rw [← h1]; simp [idx21]; omega
      simp [Function.update, hne0, hne1]
    have hsplit : ∀ v : Vec2 K,
        matchBracket r π (Function.update w k v) =
          brK (Function.update w k v (π (idx20 s₀))) (Function.update w k v (π (idx21 s₀))) *
            ∏ s ∈ Finset.univ.erase s₀, brK (w (π (idx20 s))) (w (π (idx21 s))) := by
      intro v
      unfold matchBracket
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
      congr 1
      exact Finset.prod_congr rfl fun s hs => hother v s (Finset.ne_of_mem_erase hs)
    rw [hsplit (q • x), hsplit x, smul_eq_mul, ← mul_assoc]
    congr 1
    by_cases hmod : (π.symm k).val % 2 = 0
    · have h0 : π (idx20 s₀) = k := by
        have : idx20 s₀ = π.symm k := by ext; simp [idx20, s₀]; omega
        rw [this, π.apply_symm_apply]
      have h1 : π (idx21 s₀) ≠ k := by
        intro heq
        have : idx21 s₀ = π.symm k := by rw [← heq, π.symm_apply_apply]
        have := congrArg Fin.val this; simp [idx21, s₀] at this; omega
      simp only [h0, Function.update_self, Function.update_of_ne h1, brK, Pi.smul_apply, smul_eq_mul]
      ring
    · have h1 : π (idx21 s₀) = k := by
        have : idx21 s₀ = π.symm k := by ext; simp [idx21, s₀]; omega
        rw [this, π.apply_symm_apply]
      have h0 : π (idx20 s₀) ≠ k := by
        intro heq
        have : idx20 s₀ = π.symm k := by rw [← heq, π.symm_apply_apply]
        have := congrArg Fin.val this; simp [idx20, s₀] at this; omega
      simp only [h1, Function.update_self, Function.update_of_ne h0, brK, Pi.smul_apply, smul_eq_mul]
      ring

lemma multilinear_ext_std2 {K : Type*} [CommRing K] {N : ℕ}
    (F₁ F₂ : MultilinearMap K (fun _ : Fin N => Vec2 K) K)
    (hstd : ∀ b : Fin N → Fin 2, F₁ (fun k => std2 (b k)) = F₂ (fun k => std2 (b k))) :
    ∀ w : Fin N → Vec2 K, F₁ w = F₂ w := by
  have haux : ∀ (j : ℕ) (_ : j ≤ N) (w : Fin N → Vec2 K),
      (∀ k : Fin N, j ≤ k.val → ∃ t : Fin 2, w k = std2 t) → F₁ w = F₂ w := by
    intro j
    induction j with
    | zero =>
      intro _ w hw
      have hchoose : ∀ k : Fin N, ∃ t : Fin 2, w k = std2 t := fun k => hw k (Nat.zero_le _)
      let b : Fin N → Fin 2 := fun k => Classical.choose (hchoose k)
      have hwb : w = fun k => std2 (b k) := funext fun k => Classical.choose_spec (hchoose k)
      rw [hwb]
      exact hstd b
    | succ j ih =>
      intro hj w hw
      set k₀ : Fin N := ⟨j, by omega⟩
      have hdecomp : w = Function.update w k₀ (w k₀ 0 • std2 0 + w k₀ 1 • std2 1) := by
        funext k
        by_cases hk : k = k₀
        · subst hk; simp [Function.update, ← vec2_decomp]
        · simp [Function.update, hk]
      rw [hdecomp, F₁.map_update_add, F₂.map_update_add, F₁.map_update_smul, F₁.map_update_smul,
        F₂.map_update_smul, F₂.map_update_smul]
      have h0 : F₁ (Function.update w k₀ (std2 0)) = F₂ (Function.update w k₀ (std2 0)) := by
        refine ih (by omega) _ fun k hk => ?_
        by_cases hkk0 : k = k₀
        · subst hkk0; exact ⟨0, by simp⟩
        · have hk' : j + 1 ≤ k.val := by
            have : k.val ≠ j := fun heq => hkk0 (by ext; exact heq)
            omega
          simpa [Function.update, hkk0] using hw k hk'
      have h1 : F₁ (Function.update w k₀ (std2 1)) = F₂ (Function.update w k₀ (std2 1)) := by
        refine ih (by omega) _ fun k hk => ?_
        by_cases hkk0 : k = k₀
        · subst hkk0; exact ⟨1, by simp⟩
        · have hk' : j + 1 ≤ k.val := by
            have : k.val ≠ j := fun heq => hkk0 (by ext; exact heq)
            omega
          simpa [Function.update, hkk0] using hw k hk'
      rw [h0, h1]
  intro w
  exact haux N le_rfl w fun k hk => (not_lt_of_ge hk k.isLt).elim

lemma det_eq_sum_matchBracket (n : ℕ) :
    ∃ c : Equiv.Perm (Fin (2 * (n * (n - 1) / 2))) → ℚ,
      ∀ w : Fin (2 * (n * (n - 1) / 2)) → Vec2 ℂ,
        (AK (toGrid n w)).det =
          ∑ π : Equiv.Perm (Fin (2 * (n * (n - 1) / 2))),
            (c π : ℂ) * matchBracket (n * (n - 1) / 2) π w := by
  set m := n * (n - 1) / 2
  have hsl2 : ∀ (g : Matrix (Fin 2) (Fin 2) ℚ), g.det = 1 →
      ∀ w : Fin (2 * m) → Vec2 ℚ,
        detML ℚ n (fun k => g.mulVec (w k)) = detML ℚ n w := by
    intro g hg w
    change (AK (toGrid n (fun k => g.mulVec (w k)))).det = (AK (toGrid n w)).det
    have hgrid : toGrid n (fun k => g.mulVec (w k)) = fun i j => g.mulVec (toGrid n w i j) := by
      funext i j; exact toGrid_mulVec n g w i j
    rw [hgrid]
    exact det_AK_mulVec_of_det_eq_one g hg (toGrid n w)
  rcases sl2_multilinear_fft m (detML ℚ n) hsl2 with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  let F₂ : MultilinearMap ℂ (fun _ : Fin (2 * m) => Vec2 ℂ) ℂ :=
    ∑ π : Equiv.Perm (Fin (2 * m)), (c π : ℂ) • matchBracketML ℂ m π
  have hF₂ : ∀ w, F₂ w = ∑ π : Equiv.Perm (Fin (2 * m)), (c π : ℂ) * matchBracket m π w := by
    intro w
    change (∑ π : Equiv.Perm (Fin (2 * m)), (c π : ℂ) • matchBracketML ℂ m π) w = _
    rw [sum_apply]
    refine Finset.sum_congr rfl fun π _ => rfl
  have hstd : ∀ b : Fin (2 * m) → Fin 2,
      detML ℂ n (fun k => std2 (b k)) = F₂ (fun k => std2 (b k)) := by
    intro b
    rw [hF₂]
    have hmap_std : ∀ (t : Fin 2) (r : Fin 2), (std2 t : Vec2 ℂ) r = ((std2 t : Vec2 ℚ) r : ℂ) := by
      intro t r; fin_cases t <;> fin_cases r <;> simp [std2]
    have hmap_grid : ∀ (i j : Fin n) (r : Fin 2),
        toGrid n (fun k => (std2 (b k) : Vec2 ℂ)) i j r =
          ((toGrid n (fun k => (std2 (b k) : Vec2 ℚ)) i j r : ℚ) : ℂ) := by
      intro i j r
      unfold toGrid
      split_ifs
      · exact hmap_std (b _) r
      · simp
    have hmap_lin : ∀ i j : Fin n,
        linK (toGrid n (fun k => (std2 (b k) : Vec2 ℂ))) i j =
          (linK (toGrid n (fun k => (std2 (b k) : Vec2 ℚ))) i j).map (Rat.castHom ℂ) := by
      intro i j
      unfold linK
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, hmap_grid]
    have hmap_pp : ∀ j : Fin n,
        ppK (toGrid n (fun k => (std2 (b k) : Vec2 ℂ))) j =
          (ppK (toGrid n (fun k => (std2 (b k) : Vec2 ℚ))) j).map (Rat.castHom ℂ) := by
      intro j
      unfold ppK
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs
      · simp
      · exact hmap_lin j i
    have hmap_AK : AK (toGrid n (fun k => (std2 (b k) : Vec2 ℂ))) =
        (AK (toGrid n (fun k => (std2 (b k) : Vec2 ℚ)))).map (Rat.castHom ℂ) := by
      ext r j
      simp [AK, hmap_pp, Polynomial.coeff_map]
    have hdet_cast : detML ℂ n (fun k => std2 (b k)) =
        ((detML ℚ n (fun k => std2 (b k)) : ℚ) : ℂ) := by
      change (AK (toGrid n (fun k => (std2 (b k) : Vec2 ℂ)))).det =
        (Rat.castHom ℂ) (AK (toGrid n (fun k => (std2 (b k) : Vec2 ℚ)))).det
      rw [hmap_AK, RingHom.map_det]
      rfl
    have hmb_cast : ∀ π : Equiv.Perm (Fin (2 * m)),
        matchBracket m π (fun k => (std2 (b k) : Vec2 ℂ)) =
          ((matchBracket m π (fun k => (std2 (b k) : Vec2 ℚ)) : ℚ) : ℂ) := by
      intro π
      unfold matchBracket
      rw [Rat.cast_prod]
      refine Finset.prod_congr rfl fun s _ => ?_
      unfold brK
      simp [hmap_std]
    rw [hdet_cast, hc (fun k => std2 (b k)), Rat.cast_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Rat.cast_mul, hmb_cast π]
  intro w
  rw [← hF₂ w]
  exact multilinear_ext_std2 (detML ℂ n) F₂ hstd w

/-! ### Section 6: Cycle-to-Trace Decomposition of Matching Bracket Products -/

def alphaPerm (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun k := if h : k.val % 2 = 0 then ⟨k.val + 1, by omega⟩ else ⟨k.val - 1, by omega⟩
  invFun k := if h : k.val % 2 = 0 then ⟨k.val + 1, by omega⟩ else ⟨k.val - 1, by omega⟩
  left_inv k := by
    dsimp only
    by_cases h1 : k.val % 2 = 0
    · rw [dif_pos h1]
      have h2 : ¬((⟨k.val + 1, by omega⟩ : Fin (2 * m)).val % 2 = 0) := by simp; omega
      rw [dif_neg h2]
      ext; simp
    · rw [dif_neg h1]
      have h2 : (⟨k.val - 1, by omega⟩ : Fin (2 * m)).val % 2 = 0 := by simp; omega
      rw [dif_pos h2]
      ext; simp; omega
  right_inv k := by
    dsimp only
    by_cases h1 : k.val % 2 = 0
    · rw [dif_pos h1]
      have h2 : ¬((⟨k.val + 1, by omega⟩ : Fin (2 * m)).val % 2 = 0) := by simp; omega
      rw [dif_neg h2]
      ext; simp
    · rw [dif_neg h1]
      have h2 : (⟨k.val - 1, by omega⟩ : Fin (2 * m)).val % 2 = 0 := by simp; omega
      rw [dif_pos h2]
      ext; simp; omega

lemma alphaPerm_invol {m : ℕ} (k : Fin (2 * m)) : alphaPerm m (alphaPerm m k) = k :=
  (alphaPerm m).left_inv k

lemma alphaPerm_mul_self {m : ℕ} : alphaPerm m * alphaPerm m = 1 := by
  ext k
  exact congrArg Fin.val (alphaPerm_invol k)

lemma alphaPerm_ne {m : ℕ} (k : Fin (2 * m)) : alphaPerm m k ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  unfold alphaPerm at hv
  change (if _ : k.val % 2 = 0 then (⟨k.val + 1, _⟩ : Fin (2 * m)) else ⟨k.val - 1, _⟩).val = k.val at hv
  split_ifs at hv
  · simp at hv
  · simp at hv; omega

lemma alphaPerm_idx20 {m : ℕ} (s : Fin m) : alphaPerm m (idx20 s) = idx21 s := by
  ext; simp [alphaPerm, idx20, idx21]

lemma alphaPerm_idx21 {m : ℕ} (s : Fin m) : alphaPerm m (idx21 s) = idx20 s := by
  ext; simp [alphaPerm, idx20, idx21]

lemma perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

lemma perm_inv_apply {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

lemma offDiagEquiv_alpha {n : ℕ} (k : Fin (2 * (n * (n - 1) / 2))) :
    ((offDiagEquiv n).symm (alphaPerm (n * (n - 1) / 2) k)).1 =
      (((offDiagEquiv n).symm k).1.2, ((offDiagEquiv n).symm k).1.1) := by
  have hval_even : k.val % 2 = 0 → (alphaPerm (n * (n - 1) / 2) k).val = k.val + 1 := fun h => by
    change (if _ : k.val % 2 = 0 then (⟨k.val + 1, _⟩ : Fin (2 * (n * (n - 1) / 2))) else _).val = k.val + 1
    rw [dif_pos h]
  have hval_odd : k.val % 2 ≠ 0 → (alphaPerm (n * (n - 1) / 2) k).val = k.val - 1 := fun h => by
    change (if _ : k.val % 2 = 0 then _ else (⟨k.val - 1, _⟩ : Fin (2 * (n * (n - 1) / 2)))).val = k.val - 1
    rw [dif_neg h]
  unfold offDiagEquiv
  simp only [Equiv.symm, Equiv.coe_fn_mk]
  by_cases hmod : k.val % 2 = 0
  · have hv := hval_even hmod
    have hdiv : (alphaPerm (n * (n - 1) / 2) k).val / 2 = k.val / 2 := by rw [hv]; omega
    have hmod' : (alphaPerm (n * (n - 1) / 2) k).val % 2 ≠ 0 := by rw [hv]; omega
    have hs : (⟨(alphaPerm (n * (n - 1) / 2) k).val / 2, by omega⟩ : Fin (n * (n - 1) / 2)) =
        ⟨k.val / 2, by omega⟩ := by
      ext; exact hdiv
    rw [if_neg hmod', if_pos hmod]
    dsimp only
    rw [hs]
  · have hv := hval_odd hmod
    have hdiv : (alphaPerm (n * (n - 1) / 2) k).val / 2 = k.val / 2 := by rw [hv]; omega
    have hmod' : (alphaPerm (n * (n - 1) / 2) k).val % 2 = 0 := by rw [hv]; omega
    have hs : (⟨(alphaPerm (n * (n - 1) / 2) k).val / 2, by omega⟩ : Fin (n * (n - 1) / 2)) =
        ⟨k.val / 2, by omega⟩ := by
      ext; exact hdiv
    rw [if_pos hmod', if_neg hmod]
    dsimp only
    rw [hs]

lemma exists_period {α : Type*} [Fintype α] (γ : Equiv.Perm α) (x : α) :
    ∃ p : ℕ, 0 < p ∧ (γ ^ p) x = x := by
  rcases Finite.exists_ne_map_eq_of_infinite (fun t : ℕ => (γ ^ t) x) with ⟨a, b, hab, heq⟩
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  refine ⟨b - a, by omega, ?_⟩
  have h1 : (γ ^ a * γ ^ (b - a)) x = (γ ^ a) x := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), heq]
  exact (γ ^ a).injective h1

noncomputable def permPeriod {α : Type*} [Fintype α] [DecidableEq α] (γ : Equiv.Perm α) (x : α) :
    ℕ :=
  Nat.find (exists_period γ x)

noncomputable def cycList {α : Type*} [Fintype α] [DecidableEq α] (γ : Equiv.Perm α) (x : α) :
    List α :=
  (List.range (permPeriod γ x)).map fun t => (γ ^ t) x

lemma permPeriod_pos {α : Type*} [Fintype α] [DecidableEq α] (γ : Equiv.Perm α) (x : α) :
    0 < permPeriod γ x :=
  (Nat.find_spec (exists_period γ x)).1

lemma permPeriod_pow {α : Type*} [Fintype α] [DecidableEq α] (γ : Equiv.Perm α) (x : α) :
    (γ ^ permPeriod γ x) x = x :=
  (Nat.find_spec (exists_period γ x)).2

lemma pow_mod_permPeriod {α : Type*} [Fintype α] [DecidableEq α] (γ : Equiv.Perm α) (x : α)
    (t : ℕ) :
    (γ ^ t) x = (γ ^ (t % permPeriod γ x)) x := by
  set p := permPeriod γ x
  have hpow_mul : ∀ q : ℕ, (γ ^ (p * q)) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [mul_add, mul_one, pow_add]
      change (γ ^ (p * q)) ((γ ^ p) x) = x
      rw [permPeriod_pow γ x, ih]
  have hdiv : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
  conv_lhs => rw [hdiv, pow_add]
  change (γ ^ (p * (t / p))) ((γ ^ (t % p)) x) = _
  rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hpow_mul]

lemma cycList_nodup {α : Type*} [Fintype α] [DecidableEq α] (γ : Equiv.Perm α) (x : α) :
    (cycList γ x).Nodup := by
  unfold cycList
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have h1 : (γ ^ i * γ ^ (j - i)) x = (γ ^ i) x := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), heq]
  have hper : (γ ^ (j - i)) x = x := (γ ^ i).injective h1
  have hmin := Nat.find_min (exists_period γ x) (show j - i < permPeriod γ x by omega)
  exact hmin ⟨by omega, hper⟩

lemma mem_cycList_iff {α : Type*} [Fintype α] [DecidableEq α] (γ : Equiv.Perm α) (x y : α) :
    y ∈ cycList γ x ↔ ∃ t : ℕ, (γ ^ t) x = y := by
  unfold cycList
  rw [List.mem_map]
  constructor
  · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t % permPeriod γ x, List.mem_range.mpr (Nat.mod_lt t (permPeriod_pos γ x)), ?_⟩
    exact (pow_mod_permPeriod γ x t).symm

lemma alpha_not_in_gamma_orbit {m : ℕ} (π : Equiv.Perm (Fin (2 * m)))
    (x : Fin (2 * m)) (t : ℕ) :
    (((π * alphaPerm m * π⁻¹) * alphaPerm m) ^ t) x ≠ alphaPerm m x := by
  set α := alphaPerm m
  set β := π * α * π⁻¹
  set γ := β * α
  have hα2 : α * α = 1 := alphaPerm_mul_self
  have hβ2 : β * β = 1 := by
    calc β * β = π * (α * (π⁻¹ * π) * α) * π⁻¹ := by simp only [β]; group
      _ = π * (α * α) * π⁻¹ := by simp
      _ = 1 := by rw [hα2]; group
  have hβ_ne : ∀ y, β y ≠ y := by
    intro y hy
    have : α (π⁻¹ y) = π⁻¹ y := by
      apply π.injective
      change (π * α * π⁻¹) y = π (π⁻¹ y)
      rw [hy, perm_apply_inv]
    exact alphaPerm_ne (π⁻¹ y) this
  have hconj : α * γ = γ⁻¹ * α := by
    have hγinv : γ⁻¹ = α * β := by
      apply inv_eq_of_mul_eq_one_right
      calc γ * (α * β) = β * (α * α) * β := by simp [γ, mul_assoc]
        _ = β * β := by rw [hα2, mul_one]
        _ = 1 := hβ2
    rw [hγinv]
    calc α * γ = α * (β * α) := rfl
      _ = (α * β) * α := (mul_assoc α β α).symm
  have hconj_pow : ∀ k : ℕ, α * γ ^ k = (γ⁻¹) ^ k * α := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hconj, ← mul_assoc, ← pow_succ]
  have hinv_cancel_pow : ∀ k : ℕ, (γ⁻¹) ^ k * γ ^ k = 1 := fun k => by
    rw [inv_pow, inv_mul_cancel]
  intro heq
  rcases Nat.even_or_odd t with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hq : (γ ^ q) x = ((γ⁻¹) ^ q) ((γ ^ (q + q)) x) := by
      rw [← Equiv.Perm.mul_apply, pow_add, ← mul_assoc, hinv_cancel_pow, one_mul]
    rw [heq] at hq
    have h2 : ((γ⁻¹) ^ q) (α x) = α ((γ ^ q) x) := by
      change (((γ⁻¹) ^ q) * α) x = (α * γ ^ q) x
      rw [hconj_pow q]
    rw [h2] at hq
    exact alphaPerm_ne ((γ ^ q) x) hq.symm
  · have hq : (γ ^ (q + 1)) x = ((γ⁻¹) ^ q) ((γ ^ (2 * q + 1)) x) := by
      have h2q : 2 * q + 1 = q + (q + 1) := by omega
      rw [h2q, ← Equiv.Perm.mul_apply, pow_add γ q (q + 1), ← mul_assoc, hinv_cancel_pow, one_mul]
    rw [heq] at hq
    have h2 : ((γ⁻¹) ^ q) (α x) = α ((γ ^ q) x) := by
      change (((γ⁻¹) ^ q) * α) x = (α * γ ^ q) x
      rw [hconj_pow q]
    rw [h2, pow_succ'] at hq
    change β (α ((γ ^ q) x)) = α ((γ ^ q) x) at hq
    exact hβ_ne (α ((γ ^ q) x)) hq

lemma exists_cycle_decomp {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) :
    let α := alphaPerm m
    let γ := (π * α * π⁻¹) * α
    ∃ cycles : List (List (Fin (2 * m))),
      (∀ L ∈ cycles, ∃ x, L = cycList γ x) ∧
      cycles.flatten.Nodup ∧
      (∀ x, x ∈ cycles.flatten → α x ∉ cycles.flatten) ∧
      (∀ x : Fin (2 * m), x ∈ cycles.flatten ∨ α x ∈ cycles.flatten) := by
  set α := alphaPerm m
  set β := π * α * π⁻¹
  set γ := β * α
  have hα_γ : ∀ y, γ (α y) = α (γ⁻¹ y) := by
    have hα2 : α * α = 1 := alphaPerm_mul_self
    have hβ2 : β * β = 1 := by
      calc β * β = π * (α * (π⁻¹ * π) * α) * π⁻¹ := by simp only [β]; group
        _ = π * (α * α) * π⁻¹ := by simp
        _ = 1 := by rw [hα2]; group
    have hγinv : γ⁻¹ = α * β := by
      apply inv_eq_of_mul_eq_one_right
      calc γ * (α * β) = β * (α * α) * β := by simp [γ, mul_assoc]
        _ = β * β := by rw [hα2, mul_one]
        _ = 1 := hβ2
    intro y
    change (γ * α) y = (α * γ⁻¹) y
    rw [hγinv]
    have hmul : γ * α = α * (α * β) := by
      calc γ * α = β * (α * α) := by simp [γ, mul_assoc]
        _ = β := by rw [hα2, mul_one]
        _ = (α * α) * β := by rw [hα2, one_mul]
        _ = α * (α * β) := mul_assoc α α β
    rw [hmul]
  have haux : ∀ (k : ℕ) (S : Finset (Fin (2 * m))), S.card = k →
      (∀ x ∈ S, γ x ∈ S) → (∀ x ∈ S, γ⁻¹ x ∈ S) → (∀ x ∈ S, α x ∈ S) →
      ∃ cycles : List (List (Fin (2 * m))),
        (∀ L ∈ cycles, ∃ x, L = cycList γ x) ∧
        cycles.flatten.Nodup ∧
        (∀ x, x ∈ cycles.flatten → x ∈ S) ∧
        (∀ x, x ∈ cycles.flatten → α x ∉ cycles.flatten) ∧
        (∀ x ∈ S, x ∈ cycles.flatten ∨ α x ∈ cycles.flatten) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hcard hγS hγiS hαS
      by_cases hne : S.Nonempty
      · rcases hne with ⟨x₀, hx₀⟩
        let L₀ := cycList γ x₀
        let A : Finset (Fin (2 * m)) := L₀.toFinset
        let B : Finset (Fin (2 * m)) := A.image α
        have hA_sub : A ⊆ S := by
          intro y hy
          have hy' : y ∈ L₀ := List.mem_toFinset.mp hy
          rcases (mem_cycList_iff γ x₀ y).mp hy' with ⟨t, rfl⟩
          clear hy hy'
          induction t with
          | zero => simpa using hx₀
          | succ t iht => rw [pow_succ']; exact hγS _ iht
        have hB_sub : B ⊆ S := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact hαS y (hA_sub hy)
        have hA_γ : ∀ y ∈ A, γ y ∈ A := by
          intro y hy
          rw [List.mem_toFinset, mem_cycList_iff] at hy ⊢
          rcases hy with ⟨t, rfl⟩
          exact ⟨t + 1, by rw [pow_succ']; rfl⟩
        have hA_γi : ∀ y ∈ A, γ⁻¹ y ∈ A := by
          intro y hy
          rw [List.mem_toFinset, mem_cycList_iff] at hy ⊢
          rcases hy with ⟨t, rfl⟩
          have hp := permPeriod_pos γ x₀
          refine ⟨t + permPeriod γ x₀ - 1, ?_⟩
          have h1 : γ ((γ ^ (t + permPeriod γ x₀ - 1)) x₀) = (γ ^ t) x₀ := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ',
              show t + permPeriod γ x₀ - 1 + 1 = t + permPeriod γ x₀ by omega,
              pow_add, Equiv.Perm.mul_apply, permPeriod_pow]
          exact γ.injective (by rw [h1, perm_apply_inv])
        have hAB_disj : ∀ y ∈ A, α y ∉ A := by
          intro y hy hαy
          rw [List.mem_toFinset, mem_cycList_iff] at hy hαy
          rcases hy with ⟨t₁, rfl⟩
          rcases hαy with ⟨t₂, ht₂⟩
          have hp := permPeriod_pos γ x₀
          have hle : t₁ ≤ permPeriod γ x₀ * t₁ := Nat.le_mul_of_pos_left t₁ hp
          have hm : (γ ^ (t₂ + permPeriod γ x₀ * t₁ - t₁)) ((γ ^ t₁) x₀) = α ((γ ^ t₁) x₀) := by
            rw [← Equiv.Perm.mul_apply, ← pow_add,
              show t₂ + permPeriod γ x₀ * t₁ - t₁ + t₁ = t₂ + permPeriod γ x₀ * t₁ by omega,
              pow_add, Equiv.Perm.mul_apply]
            have hq : (γ ^ (permPeriod γ x₀ * t₁)) x₀ = x₀ := by
              clear ht₂ hle
              induction t₁ with
              | zero => simp
              | succ q ihq =>
                rw [mul_add, mul_one, pow_add, Equiv.Perm.mul_apply, permPeriod_pow, ihq]
            rw [hq, ht₂]
          exact alpha_not_in_gamma_orbit π ((γ ^ t₁) x₀) _ hm
        have hAB_α : ∀ y, y ∈ A ∪ B ↔ α y ∈ A ∪ B := by
          intro y
          simp only [Finset.mem_union, Finset.mem_image, B]
          constructor
          · rintro (hy | ⟨z, hz, rfl⟩)
            · exact Or.inr ⟨y, hy, rfl⟩
            · exact Or.inl (by rw [alphaPerm_invol]; exact hz)
          · rintro (hαy | ⟨z, hz, heq⟩)
            · exact Or.inr ⟨α y, hαy, alphaPerm_invol y⟩
            · have hyz : y = z := by
                have := congrArg α heq
                simpa [alphaPerm_invol] using this.symm
              subst hyz
              exact Or.inl hz
        have hAB_γ : ∀ y, y ∈ A ∪ B → γ y ∈ A ∪ B := by
          intro y hy
          rw [Finset.mem_union] at hy ⊢
          rcases hy with hyA | hyB
          · exact Or.inl (hA_γ y hyA)
          · rcases Finset.mem_image.mp hyB with ⟨z, hz, rfl⟩
            rw [hα_γ z]
            exact Or.inr (Finset.mem_image.mpr ⟨γ⁻¹ z, hA_γi z hz, rfl⟩)
        have hAB_γi : ∀ y, y ∈ A ∪ B → γ⁻¹ y ∈ A ∪ B := by
          intro y hy
          rw [Finset.mem_union] at hy ⊢
          rcases hy with hyA | hyB
          · exact Or.inl (hA_γi y hyA)
          · rcases Finset.mem_image.mp hyB with ⟨z, hz, rfl⟩
            have hinv : γ⁻¹ (α z) = α (γ z) := by
              apply γ.injective
              rw [perm_apply_inv, hα_γ (γ z), perm_inv_apply]
            rw [hinv]
            exact Or.inr (Finset.mem_image.mpr ⟨γ z, hA_γ z hz, rfl⟩)
        let S' := S \ (A ∪ B)
        have hx₀A : x₀ ∈ A := by
          rw [List.mem_toFinset, mem_cycList_iff]; exact ⟨0, rfl⟩
        have hcard_lt : S'.card < k := by
          rw [← hcard]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
          intro heq
          have hx₀S' : x₀ ∈ S' := heq ▸ hx₀
          exact (Finset.mem_sdiff.mp hx₀S').2 (Finset.mem_union_left B hx₀A)
        have hγS' : ∀ x ∈ S', γ x ∈ S' := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxAB⟩
          refine Finset.mem_sdiff.mpr ⟨hγS x hxS, fun hmem => hxAB ?_⟩
          simpa using hAB_γi (γ x) hmem
        have hγiS' : ∀ x ∈ S', γ⁻¹ x ∈ S' := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxAB⟩
          refine Finset.mem_sdiff.mpr ⟨hγiS x hxS, fun hmem => hxAB ?_⟩
          simpa using hAB_γ (γ⁻¹ x) hmem
        have hαS' : ∀ x ∈ S', α x ∈ S' := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxAB⟩
          exact Finset.mem_sdiff.mpr ⟨hαS x hxS, fun hmem => hxAB ((hAB_α x).mpr hmem)⟩
        rcases ih S'.card hcard_lt S' rfl hγS' hγiS' hαS' with
          ⟨cycles', hcyc', hnodup', hsub', hdisj', hcov'⟩
        refine ⟨L₀ :: cycles', ?_, ?_, ?_, ?_, ?_⟩
        · intro L hL
          rcases List.mem_cons.mp hL with rfl | hL'
          · exact ⟨x₀, rfl⟩
          · exact hcyc' L hL'
        · rw [List.flatten_cons, List.nodup_append]
          refine ⟨cycList_nodup γ x₀, hnodup', fun y hy0 z hz' heq => ?_⟩
          subst heq
          have hyA : y ∈ A := List.mem_toFinset.mpr hy0
          exact (Finset.mem_sdiff.mp (hsub' y hz')).2 (Finset.mem_union_left B hyA)
        · intro y hy
          rw [List.flatten_cons, List.mem_append] at hy
          rcases hy with hy0 | hy'
          · exact hA_sub (List.mem_toFinset.mpr hy0)
          · exact Finset.sdiff_subset (hsub' y hy')
        · intro y hy hαy
          rw [List.flatten_cons, List.mem_append] at hy hαy
          rcases hy with hy0 | hy'
          · rcases hαy with hαy0 | hαy'
            · exact hAB_disj y (List.mem_toFinset.mpr hy0) (List.mem_toFinset.mpr hαy0)
            · have hαyB : α y ∈ B := Finset.mem_image.mpr ⟨y, List.mem_toFinset.mpr hy0, rfl⟩
              exact (Finset.mem_sdiff.mp (hsub' (α y) hαy')).2 (Finset.mem_union_right A hαyB)
          · rcases hαy with hαy0 | hαy'
            · have hyB : y ∈ B := Finset.mem_image.mpr ⟨α y, List.mem_toFinset.mpr hαy0, alphaPerm_invol y⟩
              exact (Finset.mem_sdiff.mp (hsub' y hy')).2 (Finset.mem_union_right A hyB)
            · exact hdisj' y hy' hαy'
        · intro y hyS
          by_cases hyAB : y ∈ A ∪ B
          · rw [Finset.mem_union] at hyAB
            rcases hyAB with hyA | hyB
            · exact Or.inl (by rw [List.flatten_cons, List.mem_append]; exact Or.inl (List.mem_toFinset.mp hyA))
            · rcases Finset.mem_image.mp hyB with ⟨z, hz, rfl⟩
              rw [alphaPerm_invol]
              exact Or.inr (by rw [List.flatten_cons, List.mem_append]; exact Or.inl (List.mem_toFinset.mp hz))
          · rcases hcov' y (Finset.mem_sdiff.mpr ⟨hyS, hyAB⟩) with h1 | h2
            · exact Or.inl (by rw [List.flatten_cons, List.mem_append]; exact Or.inr h1)
            · exact Or.inr (by rw [List.flatten_cons, List.mem_append]; exact Or.inr h2)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
  rcases haux (Finset.univ : Finset (Fin (2 * m))).card Finset.univ rfl
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) with
    ⟨cycles, hcyc, hnodup, _, hdisj, hcov⟩
  exact ⟨cycles, hcyc, hnodup, hdisj, fun x => hcov x (Finset.mem_univ x)⟩

def outer2 (x y : Vec2 ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![x 0 * y 1, -(x 0 * y 0); x 1 * y 1, -(x 1 * y 0)]

lemma outer2_mul (x₁ y₁ x₂ y₂ : Vec2 ℂ) :
    outer2 x₁ y₁ * outer2 x₂ y₂ = brK x₂ y₁ • outer2 x₁ y₂ := by
  ext r c
  fin_cases r <;> fin_cases c <;>
  · simp only [outer2, brK, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one]
    ring

lemma outer2_trace (x y : Vec2 ℂ) : (outer2 x y).trace = brK x y := by
  simp only [outer2, brK, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

lemma projMat_eq_outer2 (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n) :
    projMat n u v i j =
      (brK (vec2 n u v i j) (vec2 n u v j i))⁻¹ • outer2 (vec2 n u v i j) (vec2 n u v j i) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
  · unfold projMat outer2 vec2 brK dt
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
    ring

lemma outer2_list_prod {α : Type*} (L : List α) (f g : α → Vec2 ℂ) (a : α) :
    ((a :: L).map fun x => outer2 (f x) (g x)).prod =
      (List.zipWith (fun u v => brK (f v) (g u)) (a :: L) L).prod •
        outer2 (f a) (g ((a :: L).getLast (List.cons_ne_nil a L))) := by
  induction L generalizing a with
  | nil => simp
  | cons b t ih =>
    rw [List.map_cons, List.prod_cons, ih b, Matrix.mul_smul, outer2_mul, smul_smul]
    simp only [List.zipWith_cons_cons, List.prod_cons, List.getLast_cons (List.cons_ne_nil b t)]
    ring_nf

lemma trace_prod_cycList {m : ℕ} (γ : Equiv.Perm (Fin (2 * m)))
    (α : Equiv.Perm (Fin (2 * m))) (w : Fin (2 * m) → Vec2 ℂ) (x₀ : Fin (2 * m)) :
    (((cycList γ x₀).map fun x =>
        (brK (w x) (w (α x)))⁻¹ • outer2 (w x) (w (α x))).prod).trace =
      (((cycList γ x₀).map fun x => brK (w (γ x)) (w (α x))).prod) /
        (((cycList γ x₀).map fun x => brK (w x) (w (α x))).prod) := by
  have hprod_smul : ∀ (L : List (Fin (2 * m))) (s : Fin (2 * m) → ℂ)
      (M : Fin (2 * m) → Matrix (Fin 2) (Fin 2) ℂ),
      (L.map fun x => s x • M x).prod = (L.map s).prod • (L.map M).prod := by
    intro L s M
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm]
  rw [hprod_smul, Matrix.trace_smul, smul_eq_mul]
  set p := permPeriod γ x₀
  have hp : 0 < p := permPeriod_pos γ x₀
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hrange : List.range p = 0 :: (List.range q).map (· + 1) := by
    rw [hq, List.range_succ_eq_map]
  have hcyc_cons : cycList γ x₀ = x₀ :: ((List.range q).map fun t => (γ ^ (t + 1)) x₀) := by
    unfold cycList
    rw [show permPeriod γ x₀ = p from rfl, hrange, List.map_cons, List.map_map]
    simp [Function.comp_def]
  set tail := (List.range q).map fun t => (γ ^ (t + 1)) x₀
  have hlast : (x₀ :: tail).getLast (List.cons_ne_nil x₀ tail) = (γ ^ q) x₀ := by
    cases q with
    | zero => simp [tail]
    | succ q' =>
      have hne : tail ≠ [] := by simp [tail]
      rw [List.getLast_cons hne]
      simp only [tail, List.getLast_map, List.getLast_range]
      simp
  rw [hcyc_cons, outer2_list_prod tail w (fun x => w (α x)) x₀, hlast,
    Matrix.trace_smul, smul_eq_mul, outer2_trace]
  have hzip : List.zipWith (fun u v => brK (w v) (w (α u))) (x₀ :: tail) tail =
      (List.range q).map fun t => brK (w (γ ((γ ^ t) x₀))) (w (α ((γ ^ t) x₀))) := by
    have haux : ∀ (k : ℕ),
        List.zipWith (fun u v => brK (w v) (w (α u)))
          (x₀ :: (List.range k).map fun t => (γ ^ (t + 1)) x₀)
          ((List.range k).map fun t => (γ ^ (t + 1)) x₀) =
        (List.range k).map fun t => brK (w (γ ((γ ^ t) x₀))) (w (α ((γ ^ t) x₀))) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : ∀ (a : Fin (2 * m)) (l : List (Fin (2 * m))) (z : Fin (2 * m)),
            List.zipWith (fun u v => brK (w v) (w (α u))) (a :: (l ++ [z])) (l ++ [z]) =
              List.zipWith (fun u v => brK (w v) (w (α u))) (a :: l) l ++
                [brK (w z) (w (α ((a :: l).getLast (List.cons_ne_nil a l))))] := by
          intro a l z
          induction l generalizing a with
          | nil => simp
          | cons b t iht =>
            simp only [List.cons_append, List.zipWith_cons_cons, iht b,
              List.getLast_cons (List.cons_ne_nil b t)]
        rw [List.range_succ, List.map_append, List.map_singleton, List.map_append,
          List.map_singleton, hstep, ih]
        congr 2
        have hlastk : (x₀ :: (List.range k).map fun t => (γ ^ (t + 1)) x₀).getLast
            (List.cons_ne_nil _ _) = (γ ^ k) x₀ := by
          cases k with
          | zero => simp
          | succ k' =>
            rw [List.getLast_cons (by simp)]
            simp
        rw [hlastk, pow_succ']
        rfl
    exact haux q
  rw [hzip]
  have hnum : (((x₀ :: tail).map fun x => brK (w (γ x)) (w (α x))).prod) =
      (((List.range q).map fun t => brK (w (γ ((γ ^ t) x₀))) (w (α ((γ ^ t) x₀)))).prod) *
        brK (w x₀) (w (α ((γ ^ q) x₀))) := by
    rw [← hcyc_cons]
    unfold cycList
    rw [show permPeriod γ x₀ = q + 1 from hq, List.range_succ, List.map_append, List.map_singleton,
      List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, List.map_map]
    have hwrap : γ ((γ ^ q) x₀) = x₀ := by
      have : γ ((γ ^ q) x₀) = (γ ^ (q + 1)) x₀ := by rw [pow_succ']; rfl
      rw [this, ← hq]
      exact permPeriod_pow γ x₀
    rw [hwrap]
    rfl
  have hinv_prod : ∀ (L : List (Fin (2 * m))) (f : Fin (2 * m) → ℂ),
      (L.map fun x => (f x)⁻¹).prod = ((L.map f).prod)⁻¹ := by
    intro L f
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, ih, mul_inv]
  rw [hinv_prod, hnum, div_eq_inv_mul]

lemma matchBracket_div_beta_eq_prod_traces (n : ℕ)
    (π : Equiv.Perm (Fin (2 * (n * (n - 1) / 2)))) :
    ∃ (sgn : ℚ) (cycles : List (List (Idx n))),
      (cycles.map List.length).sum = n * (n - 1) / 2 ∧
      ∀ (u v : Fin n → Fin n → ℂ), (∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) →
        matchBracket (n * (n - 1) / 2) π
            (fun k => vec2 n u v ((offDiagEquiv n).symm k).1.1 ((offDiagEquiv n).symm k).1.2) /
          beta n u v =
        (sgn : ℂ) *
          (cycles.map fun L =>
            ((L.map fun a => projMat n u v a.1.1 a.1.2).prod).trace).prod := by
  let m := n * (n - 1) / 2
  set α : Equiv.Perm (Fin (2 * m)) := alphaPerm m
  set β : Equiv.Perm (Fin (2 * m)) := π * α * π⁻¹
  set γ : Equiv.Perm (Fin (2 * m)) := β * α
  rcases exists_cycle_decomp π with ⟨rawCycles, hcyc, hnodup, hdisj, hcov⟩
  let U : Finset (Fin (2 * m)) := rawCycles.flatten.toFinset
  have hU_alpha : ∀ x : Fin (2 * m), x ∈ U ↔ α x ∉ U := by
    intro x
    simp only [U, List.mem_toFinset]
    constructor
    · exact hdisj x
    · intro hnot; exact (hcov x).resolve_right hnot
  have hU_gamma : ∀ x : Fin (2 * m), x ∈ U → γ x ∈ U := by
    intro x hx
    rw [List.mem_toFinset, List.mem_flatten] at hx ⊢
    rcases hx with ⟨L, hL, hxL⟩
    refine ⟨L, hL, ?_⟩
    rcases hcyc L hL with ⟨x₀, rfl⟩
    rw [mem_cycList_iff] at hxL ⊢
    rcases hxL with ⟨t, rfl⟩
    exact ⟨t + 1, by rw [pow_succ']; rfl⟩
  have hU_gamma_inv : ∀ x : Fin (2 * m), x ∈ U → γ⁻¹ x ∈ U := by
    intro x hx
    rw [List.mem_toFinset, List.mem_flatten] at hx ⊢
    rcases hx with ⟨L, hL, hxL⟩
    refine ⟨L, hL, ?_⟩
    rcases hcyc L hL with ⟨x₀, rfl⟩
    rw [mem_cycList_iff] at hxL ⊢
    rcases hxL with ⟨t, rfl⟩
    have hp := permPeriod_pos γ x₀
    refine ⟨t + permPeriod γ x₀ - 1, ?_⟩
    have h1 : γ ((γ ^ (t + permPeriod γ x₀ - 1)) x₀) = (γ ^ t) x₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ',
        show t + permPeriod γ x₀ - 1 + 1 = t + permPeriod γ x₀ by omega,
        pow_add, Equiv.Perm.mul_apply, permPeriod_pow]
    exact γ.injective (by rw [h1, perm_apply_inv])
  have hU_beta : ∀ x : Fin (2 * m), x ∈ U ↔ β x ∉ U := by
    intro x
    have hβx : β x = γ (α x) := by
      change β x = β (α (α x))
      rw [alphaPerm_invol]
    rw [hβx]
    have hiff_γ : γ (α x) ∈ U ↔ α x ∈ U :=
      ⟨fun h => by simpa using hU_gamma_inv (γ (α x)) h, hU_gamma (α x)⟩
    rw [hiff_γ]
    exact hU_alpha x
  let pickA (s : Fin m) : Fin (2 * m) := if idx20 s ∈ U then idx20 s else idx21 s
  let sgnA (s : Fin m) : ℚ := if idx20 s ∈ U then 1 else -1
  let pickB (s : Fin m) : Fin (2 * m) := if π (idx20 s) ∈ U then π (idx20 s) else π (idx21 s)
  let sgnB (s : Fin m) : ℚ := if π (idx20 s) ∈ U then 1 else -1
  have hpickA_mem : ∀ s : Fin m, pickA s ∈ U := by
    intro s; unfold pickA; split_ifs with h
    · exact h
    · rw [← alphaPerm_idx20 s]; exact (hU_alpha (idx20 s)).not.mp h |> not_not.mp
  have hpickA_inj : Function.Injective pickA := by
    intro s₁ s₂ heq
    have hdiv : ∀ s : Fin m, (pickA s).val / 2 = s.val := by
      intro s; unfold pickA; split_ifs
      · simp [idx20]
      · simp [idx21]; omega
    ext
    rw [← hdiv s₁, ← hdiv s₂, heq]
  have hpickA_surj : ∀ x ∈ U, ∃ s : Fin m, pickA s = x := by
    intro x hx
    let s : Fin m := ⟨x.val / 2, by omega⟩
    refine ⟨s, ?_⟩
    by_cases hmod : x.val % 2 = 0
    · have hx0 : x = idx20 s := by ext; simp [idx20, s]; omega
      rw [hx0] at hx ⊢
      simp [pickA, hx]
    · have hx1 : x = idx21 s := by ext; simp [idx21, s]; omega
      rw [hx1] at hx ⊢
      have hnot0 : idx20 s ∉ U := by
        rw [← alphaPerm_idx21 s]; exact (hU_alpha (idx21 s)).mp hx
      simp [pickA, hnot0]
  have hpickB_mem : ∀ s : Fin m, pickB s ∈ U := by
    intro s; unfold pickB; split_ifs with h
    · exact h
    · have hβ0 : β (π (idx20 s)) = π (idx21 s) := by
        change π (α (π⁻¹ (π (idx20 s)))) = π (idx21 s)
        rw [perm_inv_apply, alphaPerm_idx20]
      rw [← hβ0]
      exact (hU_beta (π (idx20 s))).not.mp h |> not_not.mp
  have hpickB_inj : Function.Injective pickB := by
    intro s₁ s₂ heq
    have hdiv : ∀ s : Fin m, (π⁻¹ (pickB s)).val / 2 = s.val := by
      intro s; unfold pickB; split_ifs
      · simp [idx20]
      · simp [idx21]; omega
    ext
    rw [← hdiv s₁, ← hdiv s₂, heq]
  have hpickB_surj : ∀ x ∈ U, ∃ s : Fin m, pickB s = x := by
    intro x hx
    let y := π⁻¹ x
    let s : Fin m := ⟨y.val / 2, by omega⟩
    refine ⟨s, ?_⟩
    by_cases hmod : y.val % 2 = 0
    · have hx0 : x = π (idx20 s) := by
        have hy0 : y = idx20 s := by ext; simp [idx20, s]; omega
        rw [← hy0]; exact (perm_apply_inv π x).symm
      rw [hx0] at hx ⊢
      simp [pickB, hx]
    · have hx1 : x = π (idx21 s) := by
        have hy1 : y = idx21 s := by ext; simp [idx21, s]; omega
        rw [← hy1]; exact (perm_apply_inv π x).symm
      rw [hx1] at hx ⊢
      have hnot0 : π (idx20 s) ∉ U := by
        have hβ1 : β (π (idx21 s)) = π (idx20 s) := by
          change π (α (π⁻¹ (π (idx21 s)))) = π (idx20 s)
          rw [perm_inv_apply, alphaPerm_idx21]
        rw [← hβ1]
        exact (hU_beta (π (idx21 s))).mp hx
      simp [pickB, hnot0]
  have hcardU : U.card = m := by
    have : U.card = (Finset.univ : Finset (Fin m)).card := by
      symm
      refine Finset.card_bij (fun s _ => pickA s) (fun s _ => hpickA_mem s)
        (fun s₁ _ s₂ _ h => hpickA_inj h) (fun x hx => by
          rcases hpickA_surj x hx with ⟨s, hs⟩; exact ⟨s, Finset.mem_univ s, hs⟩)
    rw [this, Finset.card_univ, Fintype.card_fin]
  let sgn : ℚ := (∏ s : Fin m, sgnA s) * (∏ s : Fin m, sgnB s)
  let cycles : List (List (Idx n)) := rawCycles.map (List.map (offDiagEquiv n).symm)
  refine ⟨sgn, cycles, ?_, ?_⟩
  · have hlen : (cycles.map List.length).sum = rawCycles.flatten.length := by
      simp only [cycles, List.map_map, Function.comp_def, List.length_map, List.length_flatten]
    rw [hlen, ← List.toFinset_card_of_nodup hnodup]
    exact hcardU
  · intro u v hdt
    let w : Fin (2 * m) → Vec2 ℂ :=
      fun k => vec2 n u v ((offDiagEquiv n).symm k).1.1 ((offDiagEquiv n).symm k).1.2
    have hP_eq : ∀ k : Fin (2 * m),
        projMat n u v ((offDiagEquiv n).symm k).1.1 ((offDiagEquiv n).symm k).1.2 =
          (brK (w k) (w (α k)))⁻¹ • outer2 (w k) (w (α k)) := by
      intro k
      have hαk := offDiagEquiv_alpha k
      have hwα : w (α k) = vec2 n u v ((offDiagEquiv n).symm k).1.2 ((offDiagEquiv n).symm k).1.1 := by
        dsimp only [w]; rw [hαk]
      rw [hwα]
      exact projMat_eq_outer2 n u v _ _
    have hcyc_tr :
        (cycles.map fun L => ((L.map fun a => projMat n u v a.1.1 a.1.2).prod).trace).prod =
        (∏ x ∈ U, brK (w (γ x)) (w (α x))) / (∏ x ∈ U, brK (w x) (w (α x))) := by
      have h1 : (cycles.map fun L => ((L.map fun a => projMat n u v a.1.1 a.1.2).prod).trace).prod =
          (rawCycles.map fun L =>
            ((L.map fun x => brK (w (γ x)) (w (α x))).prod) /
              ((L.map fun x => brK (w x) (w (α x))).prod)).prod := by
        simp only [cycles, List.map_map]
        congr 1
        refine List.map_congr_left fun L hL => ?_
        rcases hcyc L hL with ⟨x₀, rfl⟩
        simp only [Function.comp_def, List.map_map]
        have hfun : (fun x : Fin (2 * m) =>
            projMat n u v ((offDiagEquiv n).symm x).1.1 ((offDiagEquiv n).symm x).1.2) =
            fun x => (brK (w x) (w (α x)))⁻¹ • outer2 (w x) (w (α x)) := funext hP_eq
        change (((cycList γ x₀).map (fun x =>
            projMat n u v ((offDiagEquiv n).symm x).1.1 ((offDiagEquiv n).symm x).1.2)).prod).trace = _
        rw [hfun]
        exact trace_prod_cycList γ α w x₀
      have hdiv_prod : ∀ (l : List (List (Fin (2 * m)))) (f g : List (Fin (2 * m)) → ℂ),
          (l.map fun i => f i / g i).prod = (l.map f).prod / (l.map g).prod := by
        intro l f g
        induction l with
        | nil => simp
        | cons a t ih => simp [ih, div_mul_div_comm]
      have hflat_prod : ∀ (ls : List (List (Fin (2 * m)))) (f : Fin (2 * m) → ℂ),
          (ls.map fun L => (L.map f).prod).prod = (ls.flatten.map f).prod := by
        intro ls f
        induction ls with
        | nil => simp
        | cons a t ih => simp [ih]
      rw [h1, hdiv_prod, hflat_prod, hflat_prod,
        ← List.prod_toFinset _ hnodup, ← List.prod_toFinset _ hnodup]
    have hden_eq : (∏ x ∈ U, brK (w x) (w (α x))) =
        ((∏ s : Fin m, sgnA s : ℚ) : ℂ) * beta n u v := by
      have hbij : (∏ x ∈ U, brK (w x) (w (α x))) =
          ∏ s : Fin m, brK (w (pickA s)) (w (α (pickA s))) := by
        symm
        refine Finset.prod_bij (fun s _ => pickA s) (fun s _ => hpickA_mem s)
          (fun s₁ _ s₂ _ h => hpickA_inj h) (fun x hx => by
            rcases hpickA_surj x hx with ⟨s, hs⟩; exact ⟨s, Finset.mem_univ s, hs⟩)
          (fun _ _ => rfl)
      have hstep : ∀ s : Fin m,
          brK (w (pickA s)) (w (α (pickA s))) =
            (sgnA s : ℂ) * brK (w (idx20 s)) (w (idx21 s)) := by
        intro s
        unfold pickA sgnA
        split_ifs
        · rw [alphaPerm_idx20]; simp
        · rw [alphaPerm_idx21, brK_antisymm]; simp
      have hbeta_eq : (∏ s : Fin m, brK (w (idx20 s)) (w (idx21 s))) = beta n u v := by
        have hbr_dt : ∀ s : Fin m,
            brK (w (idx20 s)) (w (idx21 s)) =
              dt n u v (pairEquiv n s).1.1 (pairEquiv n s).1.2
                (pairEquiv n s).1.2 (pairEquiv n s).1.1 := by
          intro s
          have h0 : (offDiagEquiv n).symm (idx20 s) =
              ⟨((pairEquiv n s).1.1, (pairEquiv n s).1.2), ne_of_lt (pairEquiv n s).2⟩ := by
            apply (offDiagEquiv n).injective
            rw [Equiv.apply_symm_apply]
            change idx20 s = if hlt : (pairEquiv n s).1.1 < (pairEquiv n s).1.2 then _ else _
            rw [dif_pos (pairEquiv n s).2]
            have : (⟨((pairEquiv n s).1.1, (pairEquiv n s).1.2), (pairEquiv n s).2⟩ : PairLT n) =
                pairEquiv n s := Subtype.ext (Prod.ext rfl rfl)
            rw [this, Equiv.symm_apply_apply]
          have h1 : (offDiagEquiv n).symm (idx21 s) =
              ⟨((pairEquiv n s).1.2, (pairEquiv n s).1.1), ne_of_gt (pairEquiv n s).2⟩ := by
            rw [← alphaPerm_idx20 s]
            refine Subtype.ext ?_
            rw [offDiagEquiv_alpha, h0]
          dsimp only [w]
          rw [h0, h1]
          unfold brK vec2 dt
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        simp_rw [hbr_dt]
        rw [Fintype.prod_equiv (pairEquiv n) _ (fun p : PairLT n => dt n u v p.1.1 p.1.2 p.1.2 p.1.1)
          (fun _ => rfl)]
        unfold beta
        rw [← Fintype.prod_prod_type']
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2)]
        have hnot : (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 < p.2),
            if p.1 < p.2 then dt n u v p.1 p.2 p.2 p.1 else 1) = 1 :=
          Finset.prod_eq_one fun p hp => by simp [(Finset.mem_filter.mp hp).2]
        rw [hnot, mul_one]
        refine Finset.prod_bij (fun (p : PairLT n) _ => p.1) ?_ ?_ ?_ ?_
        · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
        · intro p₁ _ p₂ _ h; exact Subtype.ext h
        · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
        · intro p _; simp [p.2]
      rw [hbij]
      simp_rw [hstep]
      rw [Finset.prod_mul_distrib, ← Rat.cast_prod, hbeta_eq]
    have hnum_eq : (∏ x ∈ U, brK (w (γ x)) (w (α x))) =
        ((∏ s : Fin m, sgnB s : ℚ) : ℂ) * matchBracket m π w := by
      have hreidx : (∏ x ∈ U, brK (w (γ x)) (w (α x))) =
          ∏ y ∈ U, brK (w y) (w (β y)) := by
        refine Finset.prod_bij (fun x _ => γ x) (fun x hx => hU_gamma x hx)
          (fun x₁ _ x₂ _ h => γ.injective h)
          (fun y hy => ⟨γ⁻¹ y, hU_gamma_inv y hy, perm_apply_inv γ y⟩) ?_
        intro x _
        have hβγ : β (γ x) = α x := by
          have hβ2 : β * β = 1 := by
            have hα2 : α * α = 1 := alphaPerm_mul_self
            calc β * β = π * (α * (π⁻¹ * π) * α) * π⁻¹ := by simp only [β]; group
              _ = π * (α * α) * π⁻¹ := by simp
              _ = 1 := by rw [hα2]; group
          change (β * (β * α)) x = α x
          rw [← mul_assoc, hβ2, one_mul]
        rw [hβγ]
      have hbij : (∏ y ∈ U, brK (w y) (w (β y))) =
          ∏ s : Fin m, brK (w (pickB s)) (w (β (pickB s))) := by
        symm
        refine Finset.prod_bij (fun s _ => pickB s) (fun s _ => hpickB_mem s)
          (fun s₁ _ s₂ _ h => hpickB_inj h) (fun y hy => by
            rcases hpickB_surj y hy with ⟨s, hs⟩; exact ⟨s, Finset.mem_univ s, hs⟩)
          (fun _ _ => rfl)
      have hstep : ∀ s : Fin m,
          brK (w (pickB s)) (w (β (pickB s))) =
            (sgnB s : ℂ) * brK (w (π (idx20 s))) (w (π (idx21 s))) := by
        intro s
        have hβ0 : β (π (idx20 s)) = π (idx21 s) := by
          change π (α (π⁻¹ (π (idx20 s)))) = π (idx21 s)
          rw [perm_inv_apply, alphaPerm_idx20]
        have hβ1 : β (π (idx21 s)) = π (idx20 s) := by
          change π (α (π⁻¹ (π (idx21 s)))) = π (idx20 s)
          rw [perm_inv_apply, alphaPerm_idx21]
        unfold pickB sgnB
        split_ifs
        · rw [hβ0]; simp
        · rw [hβ1, brK_antisymm]; simp
      rw [hreidx, hbij]
      simp_rw [hstep]
      rw [Finset.prod_mul_distrib, ← Rat.cast_prod]
      rfl
    have hsgnA_sq : ((∏ s : Fin m, sgnA s : ℚ) : ℂ) * ((∏ s : Fin m, sgnA s : ℚ) : ℂ) = 1 := by
      rw [← Rat.cast_mul, ← Finset.prod_mul_distrib]
      have : (∏ s : Fin m, sgnA s * sgnA s) = 1 :=
        Finset.prod_eq_one fun s _ => by unfold sgnA; split_ifs <;> norm_num
      rw [this]; simp
    have hsgnB_sq : ((∏ s : Fin m, sgnB s : ℚ) : ℂ) * ((∏ s : Fin m, sgnB s : ℚ) : ℂ) = 1 := by
      rw [← Rat.cast_mul, ← Finset.prod_mul_distrib]
      have : (∏ s : Fin m, sgnB s * sgnB s) = 1 :=
        Finset.prod_eq_one fun s _ => by unfold sgnB; split_ifs <;> norm_num
      rw [this]; simp
    have hsgnA_ne : ((∏ s : Fin m, sgnA s : ℚ) : ℂ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hsgnA_sq; exact zero_ne_one hsgnA_sq
    change matchBracket m π w / beta n u v = _
    rw [hcyc_tr, hnum_eq, hden_eq]
    have hcast : (sgn : ℂ) = ((∏ s : Fin m, sgnA s : ℚ) : ℂ) * ((∏ s : Fin m, sgnB s : ℚ) : ℂ) := by
      simp [sgn]
    rw [hcast]
    have hbeta_ne := beta_ne_zero n u v hdt
    field_simp [hsgnA_ne, hbeta_ne]
    rw [sq, hsgnB_sq, mul_one]

/-! ### Section 7: `TraceRep` algebra and Clause 1 (general `n >= 2`) -/

lemma totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℚ) :
    (-p).totalDegree ≤ p.totalDegree := by
  have h : -p = MvPolynomial.C (-1 : ℚ) * p := by simp
  rw [h]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℚ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ (totalDegree_neg_le q))

lemma totalDegree_list_sum_le {σ : Type*} (l : List (MvPolynomial σ ℚ)) (d : ℕ)
    (h : ∀ p ∈ l, p.totalDegree ≤ d) : l.sum.totalDegree ≤ d := by
  induction l with
  | nil => simp [MvPolynomial.totalDegree_zero]
  | cons a t ih =>
    rw [List.sum_cons]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact h a List.mem_cons_self
    · exact ih fun p hp => h p (List.mem_cons_of_mem a hp)

def crVar {n : ℕ} (a b : Idx n) : CrIdx n :=
  ⟨(a.1, b.1), a.2, b.2⟩

noncomputable def gPoly {n : ℕ} (a b : Idx n) : MvPolynomial (CrIdx n) ℚ :=
  1 - MvPolynomial.C (2 : ℚ) * MvPolynomial.X (crVar a b)

noncomputable def evalP {n : ℕ} (u v : Fin n → Fin n → ℂ) (p : MvPolynomial (CrIdx n) ℚ) : ℂ :=
  MvPolynomial.eval (crEval n u v) (MvPolynomial.map (Rat.castHom ℂ) p)

lemma evalP_zero {n : ℕ} (u v : Fin n → Fin n → ℂ) : evalP u v 0 = 0 := by
  simp [evalP]

lemma evalP_one {n : ℕ} (u v : Fin n → Fin n → ℂ) : evalP u v 1 = 1 := by
  simp [evalP]

lemma evalP_C {n : ℕ} (u v : Fin n → Fin n → ℂ) (q : ℚ) :
    evalP u v (MvPolynomial.C q) = (q : ℂ) := by
  simp [evalP]

lemma evalP_add {n : ℕ} (u v : Fin n → Fin n → ℂ) (p q : MvPolynomial (CrIdx n) ℚ) :
    evalP u v (p + q) = evalP u v p + evalP u v q := by
  simp [evalP]

lemma evalP_sub {n : ℕ} (u v : Fin n → Fin n → ℂ) (p q : MvPolynomial (CrIdx n) ℚ) :
    evalP u v (p - q) = evalP u v p - evalP u v q := by
  simp [evalP]

lemma evalP_neg {n : ℕ} (u v : Fin n → Fin n → ℂ) (p : MvPolynomial (CrIdx n) ℚ) :
    evalP u v (-p) = -evalP u v p := by
  simp [evalP]

lemma evalP_mul {n : ℕ} (u v : Fin n → Fin n → ℂ) (p q : MvPolynomial (CrIdx n) ℚ) :
    evalP u v (p * q) = evalP u v p * evalP u v q := by
  simp [evalP]

lemma evalP_pow {n : ℕ} (u v : Fin n → Fin n → ℂ) (p : MvPolynomial (CrIdx n) ℚ) (k : ℕ) :
    evalP u v (p ^ k) = (evalP u v p) ^ k := by
  simp [evalP]

lemma evalP_list_sum {n : ℕ} (u v : Fin n → Fin n → ℂ) (l : List (MvPolynomial (CrIdx n) ℚ)) :
    evalP u v l.sum = (l.map (evalP u v)).sum := by
  induction l with
  | nil => simp [evalP]
  | cons a t ih => simp [evalP_add, ih]

lemma evalP_swapArgs {n : ℕ} (u v : Fin n → Fin n → ℂ) (p : MvPolynomial (CrIdx n) ℚ) :
    evalP (swapArgs u) (swapArgs v) p = evalP u v p := by
  unfold evalP
  have hcr : crEval n (swapArgs u) (swapArgs v) = crEval n u v := by
    funext q
    exact Cr_swapArgs n u v q.val.1.1 q.val.1.2 q.val.2.1 q.val.2.2
  rw [hcr]

lemma gPoly_totalDegree {n : ℕ} (a b : Idx n) : (gPoly a b).totalDegree ≤ 1 := by
  unfold gPoly
  refine (totalDegree_sub_le _ _).trans (max_le (by simp [MvPolynomial.totalDegree_one]) ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])

lemma evalP_gPoly {n : ℕ} (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) (a b : Idx n) :
    evalP u v (gPoly a b) =
      (1 / 2 : ℂ) * (invMat n u v a.1.1 a.1.2 * invMat n u v b.1.1 b.1.2).trace := by
  rw [invMat_gram n u v a.1.1 a.1.2 b.1.1 b.1.2 (hdt a.1.1 a.1.2 a.2) (hdt b.1.1 b.1.2 b.2)]
  unfold gPoly evalP crVar crEval
  simp

noncomputable def gramDet3Poly {n : ℕ} (t₁ t₂ : Idx n × Idx n × Idx n) :
    MvPolynomial (CrIdx n) ℚ :=
  -(gPoly t₁.1 t₂.1 * gPoly t₁.2.1 t₂.2.1 * gPoly t₁.2.2 t₂.2.2
    + gPoly t₁.1 t₂.2.1 * gPoly t₁.2.1 t₂.2.2 * gPoly t₁.2.2 t₂.1
    + gPoly t₁.1 t₂.2.2 * gPoly t₁.2.1 t₂.1 * gPoly t₁.2.2 t₂.2.1
    - gPoly t₁.1 t₂.2.2 * gPoly t₁.2.1 t₂.2.1 * gPoly t₁.2.2 t₂.1
    - gPoly t₁.1 t₂.2.1 * gPoly t₁.2.1 t₂.1 * gPoly t₁.2.2 t₂.2.2
    - gPoly t₁.1 t₂.1 * gPoly t₁.2.1 t₂.2.2 * gPoly t₁.2.2 t₂.2.1)

lemma gramDet3Poly_totalDegree {n : ℕ} (t₁ t₂ : Idx n × Idx n × Idx n) :
    (gramDet3Poly t₁ t₂).totalDegree ≤ 3 := by
  have hprod3 : ∀ a₁ b₁ a₂ b₂ a₃ b₃ : Idx n,
      (gPoly a₁ b₁ * gPoly a₂ b₂ * gPoly a₃ b₃).totalDegree ≤ 3 := fun a₁ b₁ a₂ b₂ a₃ b₃ => by
    have h1 := gPoly_totalDegree a₁ b₁
    have h2 := gPoly_totalDegree a₂ b₂
    have h3 := gPoly_totalDegree a₃ b₃
    have h12 : (gPoly a₁ b₁ * gPoly a₂ b₂).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  unfold gramDet3Poly
  refine (totalDegree_neg_le _).trans ?_
  refine (totalDegree_sub_le _ _).trans (max_le ?_ (hprod3 _ _ _ _ _ _))
  refine (totalDegree_sub_le _ _).trans (max_le ?_ (hprod3 _ _ _ _ _ _))
  refine (totalDegree_sub_le _ _).trans (max_le ?_ (hprod3 _ _ _ _ _ _))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hprod3 _ _ _ _ _ _))
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hprod3 _ _ _ _ _ _) (hprod3 _ _ _ _ _ _))

noncomputable def tripleTrace {n : ℕ} (u v : Fin n → Fin n → ℂ)
    (t : Idx n × Idx n × Idx n) : ℂ :=
  (1 / 2 : ℂ) *
    (invMat n u v t.1.1.1 t.1.1.2 * invMat n u v t.snd.fst.val.fst t.snd.fst.val.snd *
      invMat n u v t.snd.snd.val.fst t.snd.snd.val.snd).trace

lemma evalP_gramDet3Poly {n : ℕ} (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0)
    (t₁ t₂ : Idx n × Idx n × Idx n) :
    evalP u v (gramDet3Poly t₁ t₂) = tripleTrace u v t₁ * tripleTrace u v t₂ := by
  let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![invMat n u v t₁.1.1.1 t₁.1.1.2, invMat n u v t₁.snd.fst.val.fst t₁.snd.fst.val.snd,
      invMat n u v t₁.snd.snd.val.fst t₁.snd.snd.val.snd]
  let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![invMat n u v t₂.1.1.1 t₂.1.1.2, invMat n u v t₂.snd.fst.val.fst t₂.snd.fst.val.snd,
      invMat n u v t₂.snd.snd.val.fst t₂.snd.snd.val.snd]
  have hA : ∀ i : Fin 3, (A i).trace = 0 := by
    intro i; fin_cases i
    · exact invMat_trace n u v _ _ (hdt _ _ t₁.1.2)
    · exact invMat_trace n u v _ _ (hdt _ _ t₁.2.1.2)
    · exact invMat_trace n u v _ _ (hdt _ _ t₁.2.2.2)
  have hB : ∀ i : Fin 3, (B i).trace = 0 := by
    intro i; fin_cases i
    · exact invMat_trace n u v _ _ (hdt _ _ t₂.1.2)
    · exact invMat_trace n u v _ _ (hdt _ _ t₂.2.1.2)
    · exact invMat_trace n u v _ _ (hdt _ _ t₂.2.2.2)
  have hmul := sl2_triple_trace_mul A B hA hB
  rw [Matrix.det_fin_three] at hmul
  have hA0 : A 0 = invMat n u v t₁.1.1.1 t₁.1.1.2 := rfl
  have hA1 : A 1 = invMat n u v t₁.snd.fst.val.fst t₁.snd.fst.val.snd := rfl
  have hA2 : A 2 = invMat n u v t₁.snd.snd.val.fst t₁.snd.snd.val.snd := rfl
  have hB0 : B 0 = invMat n u v t₂.1.1.1 t₂.1.1.2 := rfl
  have hB1 : B 1 = invMat n u v t₂.snd.fst.val.fst t₂.snd.fst.val.snd := rfl
  have hB2 : B 2 = invMat n u v t₂.snd.snd.val.fst t₂.snd.snd.val.snd := rfl
  simp only [Matrix.of_apply, hA0, hA1, hA2, hB0, hB1, hB2] at hmul
  unfold tripleTrace
  rw [hmul]
  unfold gramDet3Poly
  simp only [evalP_neg, evalP_sub, evalP_add, evalP_mul, evalP_gPoly u v hdt]
  ring

lemma tripleTrace_swapArgs {n : ℕ} (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0)
    (t : Idx n × Idx n × Idx n) :
    tripleTrace (swapArgs u) (swapArgs v) t = -tripleTrace u v t := by
  unfold tripleTrace
  simp only [invMat_swapArgs,
    invMat_antisymm n u v t.1.1.1 t.1.1.2 (hdt _ _ t.1.2),
    invMat_antisymm n u v t.snd.fst.val.fst t.snd.fst.val.snd (hdt _ _ t.2.1.2),
    invMat_antisymm n u v t.snd.snd.val.fst t.snd.snd.val.snd (hdt _ _ t.2.2.2),
    neg_mul_neg, Matrix.mul_neg, Matrix.trace_neg]
  ring

/-- Polynomial-plus-triple-trace representation of a trace expression in `sl_2(ℂ)`. -/
structure TraceRep (n : ℕ) where
  even : MvPolynomial (CrIdx n) ℚ
  odd : List ((Idx n × Idx n × Idx n) × MvPolynomial (CrIdx n) ℚ)

namespace TraceRep

noncomputable def evalEven {n : ℕ} (u v : Fin n → Fin n → ℂ) (r : TraceRep n) : ℂ :=
  evalP u v r.even

noncomputable def evalOdd {n : ℕ} (u v : Fin n → Fin n → ℂ) (r : TraceRep n) : ℂ :=
  (r.odd.map fun tp => evalP u v tp.2 * tripleTrace u v tp.1).sum

noncomputable def eval {n : ℕ} (u v : Fin n → Fin n → ℂ) (r : TraceRep n) : ℂ :=
  r.evalEven u v + r.evalOdd u v

def HasDegBound {n : ℕ} (d : ℕ) (r : TraceRep n) : Prop :=
  2 * r.even.totalDegree ≤ d ∧ ∀ tp ∈ r.odd, 2 * tp.2.totalDegree + 3 ≤ d

lemma HasDegBound.mono {n : ℕ} {d₁ d₂ : ℕ} {r : TraceRep n} (h : r.HasDegBound d₁) (hle : d₁ ≤ d₂) :
    r.HasDegBound d₂ :=
  ⟨h.1.trans hle, fun tp htp => (h.2 tp htp).trans hle⟩

noncomputable def zero {n : ℕ} : TraceRep n := ⟨0, []⟩

noncomputable def const {n : ℕ} (q : ℚ) : TraceRep n := ⟨MvPolynomial.C q, []⟩

noncomputable def add {n : ℕ} (r₁ r₂ : TraceRep n) : TraceRep n :=
  ⟨r₁.even + r₂.even, r₁.odd ++ r₂.odd⟩

noncomputable def smul {n : ℕ} (q : ℚ) (r : TraceRep n) : TraceRep n :=
  ⟨MvPolynomial.C q * r.even, r.odd.map fun tp => (tp.1, MvPolynomial.C q * tp.2)⟩

noncomputable def mulPoly {n : ℕ} (p : MvPolynomial (CrIdx n) ℚ) (r : TraceRep n) : TraceRep n :=
  ⟨p * r.even, r.odd.map fun tp => (tp.1, p * tp.2)⟩

noncomputable def oddProdPoly {n : ℕ}
    (l₁ l₂ : List ((Idx n × Idx n × Idx n) × MvPolynomial (CrIdx n) ℚ)) :
    MvPolynomial (CrIdx n) ℚ :=
  (l₁.flatMap fun tp₁ => l₂.map fun tp₂ => tp₁.2 * tp₂.2 * gramDet3Poly tp₁.1 tp₂.1).sum

noncomputable def mul {n : ℕ} (r₁ r₂ : TraceRep n) : TraceRep n :=
  ⟨r₁.even * r₂.even + oddProdPoly r₁.odd r₂.odd,
    (r₁.odd.map fun tp₁ => (tp₁.1, tp₁.2 * r₂.even)) ++
      (r₂.odd.map fun tp₂ => (tp₂.1, r₁.even * tp₂.2))⟩

lemma eval_zero {n : ℕ} (u v : Fin n → Fin n → ℂ) : (zero : TraceRep n).eval u v = 0 := by
  simp [zero, eval, evalEven, evalOdd, evalP]

lemma deg_zero {n : ℕ} (d : ℕ) : (zero : TraceRep n).HasDegBound d := by
  simp [zero, HasDegBound, MvPolynomial.totalDegree_zero]

lemma eval_const {n : ℕ} (u v : Fin n → Fin n → ℂ) (q : ℚ) :
    (const q : TraceRep n).eval u v = (q : ℂ) := by
  simp [const, eval, evalEven, evalOdd, evalP]

lemma deg_const {n : ℕ} (q : ℚ) (d : ℕ) : (const q : TraceRep n).HasDegBound d := by
  simp [const, HasDegBound, MvPolynomial.totalDegree_C]

lemma eval_add {n : ℕ} (u v : Fin n → Fin n → ℂ) (r₁ r₂ : TraceRep n) :
    (add r₁ r₂).eval u v = r₁.eval u v + r₂.eval u v := by
  simp only [add, eval, evalEven, evalOdd, evalP_add, List.map_append, List.sum_append]
  ring

lemma deg_add {n : ℕ} {d : ℕ} {r₁ r₂ : TraceRep n}
    (h₁ : r₁.HasDegBound d) (h₂ : r₂.HasDegBound d) : (add r₁ r₂).HasDegBound d := by
  refine ⟨?_, ?_⟩
  · dsimp only [add]
    have hm := MvPolynomial.totalDegree_add r₁.even r₂.even
    have := h₁.1; have := h₂.1; omega
  · intro tp htp
    rcases List.mem_append.mp htp with h | h
    · exact h₁.2 tp h
    · exact h₂.2 tp h

lemma eval_smul {n : ℕ} (u v : Fin n → Fin n → ℂ) (q : ℚ) (r : TraceRep n) :
    (smul q r).eval u v = (q : ℂ) * r.eval u v := by
  simp only [smul, eval, evalEven, evalOdd, evalP_mul, evalP_C, List.map_map]
  have h1 : (List.map ((fun tp : (Idx n × Idx n × Idx n) × MvPolynomial (CrIdx n) ℚ =>
      evalP u v tp.2 * tripleTrace u v tp.1) ∘
      fun tp => (tp.1, MvPolynomial.C q * tp.2)) r.odd).sum =
      (q : ℂ) * (r.odd.map fun tp => evalP u v tp.2 * tripleTrace u v tp.1).sum := by
    rw [list_mul_sum_C]
    congr 1
    refine List.map_congr_left fun tp _ => ?_
    simp only [Function.comp_def, evalP_mul, evalP_C]
    ring
  rw [h1]
  ring

lemma deg_smul {n : ℕ} {d : ℕ} (q : ℚ) {r : TraceRep n} (h : r.HasDegBound d) :
    (smul q r).HasDegBound d := by
  refine ⟨?_, ?_⟩
  · dsimp only [smul]
    have hm : (MvPolynomial.C q * r.even).totalDegree ≤ r.even.totalDegree :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have := h.1; omega
  · intro tp htp
    rcases List.mem_map.mp htp with ⟨tp₀, htp₀, rfl⟩
    dsimp only
    have hm : (MvPolynomial.C q * tp₀.2).totalDegree ≤ tp₀.2.totalDegree :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have := h.2 tp₀ htp₀; omega

lemma eval_mulPoly {n : ℕ} (u v : Fin n → Fin n → ℂ)
    (p : MvPolynomial (CrIdx n) ℚ) (r : TraceRep n) :
    (mulPoly p r).eval u v = evalP u v p * r.eval u v := by
  simp only [mulPoly, eval, evalEven, evalOdd, evalP_mul, List.map_map]
  have h1 : (List.map ((fun tp : (Idx n × Idx n × Idx n) × MvPolynomial (CrIdx n) ℚ =>
      evalP u v tp.2 * tripleTrace u v tp.1) ∘
      fun tp => (tp.1, p * tp.2)) r.odd).sum =
      evalP u v p * (r.odd.map fun tp => evalP u v tp.2 * tripleTrace u v tp.1).sum := by
    rw [list_mul_sum_C]
    congr 1
    refine List.map_congr_left fun tp _ => ?_
    simp only [Function.comp_def, evalP_mul]
    ring
  rw [h1]
  ring

lemma deg_mulPoly {n : ℕ} {k d : ℕ} {p : MvPolynomial (CrIdx n) ℚ} {r : TraceRep n}
    (hp : p.totalDegree ≤ k) (hr : r.HasDegBound d) :
    (mulPoly p r).HasDegBound (2 * k + d) := by
  refine ⟨?_, ?_⟩
  · dsimp only [mulPoly]
    have hm := MvPolynomial.totalDegree_mul p r.even
    have := hr.1; omega
  · intro tp htp
    rcases List.mem_map.mp htp with ⟨tp₀, htp₀, rfl⟩
    dsimp only
    have hm := MvPolynomial.totalDegree_mul p tp₀.2
    have := hr.2 tp₀ htp₀; omega

lemma eval_oddProdPoly {n : ℕ} (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0)
    (l₁ l₂ : List ((Idx n × Idx n × Idx n) × MvPolynomial (CrIdx n) ℚ)) :
    evalP u v (oddProdPoly l₁ l₂) =
      (l₁.map fun tp => evalP u v tp.2 * tripleTrace u v tp.1).sum *
      (l₂.map fun tp => evalP u v tp.2 * tripleTrace u v tp.1).sum := by
  unfold oddProdPoly
  rw [evalP_list_sum, list_sum_flatMap_C]
  have hmul_sum : ∀ (l : List ((Idx n × Idx n × Idx n) × MvPolynomial (CrIdx n) ℚ)) (c : ℂ),
      (l.map fun tp => evalP u v tp.2 * tripleTrace u v tp.1).sum * c =
        (l.map fun tp => evalP u v tp.2 * tripleTrace u v tp.1 * c).sum := by
    intro l c; induction l with
    | nil => simp
    | cons a t ih => simp [add_mul, ih]
  rw [hmul_sum]
  congr 1
  refine List.map_congr_left fun tp₁ _ => ?_
  rw [list_mul_sum_C, List.map_map]
  congr 1
  refine List.map_congr_left fun tp₂ _ => ?_
  simp only [Function.comp_def, evalP_mul, evalP_gramDet3Poly u v hdt]
  ring

lemma deg_oddProdPoly {n : ℕ} {d₁ d₂ : ℕ}
    (l₁ l₂ : List ((Idx n × Idx n × Idx n) × MvPolynomial (CrIdx n) ℚ))
    (h₁ : ∀ tp ∈ l₁, 2 * tp.2.totalDegree + 3 ≤ d₁)
    (h₂ : ∀ tp ∈ l₂, 2 * tp.2.totalDegree + 3 ≤ d₂) :
    2 * (oddProdPoly l₁ l₂).totalDegree ≤ d₁ + d₂ := by
  unfold oddProdPoly
  have hle : (l₁.flatMap fun tp₁ => l₂.map fun tp₂ =>
      tp₁.2 * tp₂.2 * gramDet3Poly tp₁.1 tp₂.1).sum.totalDegree ≤ (d₁ + d₂) / 2 := by
    refine totalDegree_list_sum_le _ _ fun p hp => ?_
    rcases List.mem_flatMap.mp hp with ⟨tp₁, htp₁, hp2⟩
    rcases List.mem_map.mp hp2 with ⟨tp₂, htp₂, rfl⟩
    have hd1 := h₁ tp₁ htp₁
    have hd2 := h₂ tp₂ htp₂
    have hg := gramDet3Poly_totalDegree tp₁.1 tp₂.1
    have hm1 := MvPolynomial.totalDegree_mul tp₁.2 tp₂.2
    have hm2 := MvPolynomial.totalDegree_mul (tp₁.2 * tp₂.2) (gramDet3Poly tp₁.1 tp₂.1)
    omega
  omega

lemma eval_mul {n : ℕ} (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0)
    (r₁ r₂ : TraceRep n) :
    (mul r₁ r₂).eval u v = r₁.eval u v * r₂.eval u v := by
  simp only [mul, eval, evalEven, evalOdd, evalP_add, evalP_mul, eval_oddProdPoly u v hdt,
    List.map_append, List.sum_append, List.map_map]
  have h1 : (List.map ((fun tp : (Idx n × Idx n × Idx n) × MvPolynomial (CrIdx n) ℚ =>
      evalP u v tp.2 * tripleTrace u v tp.1) ∘
      fun tp₁ => (tp₁.1, tp₁.2 * r₂.even)) r₁.odd).sum =
      evalP u v r₂.even * (r₁.odd.map fun tp => evalP u v tp.2 * tripleTrace u v tp.1).sum := by
    rw [list_mul_sum_C]; congr 1; refine List.map_congr_left fun tp _ => ?_
    simp only [Function.comp_def, evalP_mul]; ring
  have h2 : (List.map ((fun tp : (Idx n × Idx n × Idx n) × MvPolynomial (CrIdx n) ℚ =>
      evalP u v tp.2 * tripleTrace u v tp.1) ∘
      fun tp₂ => (tp₂.1, r₁.even * tp₂.2)) r₂.odd).sum =
      evalP u v r₁.even * (r₂.odd.map fun tp => evalP u v tp.2 * tripleTrace u v tp.1).sum := by
    rw [list_mul_sum_C]; congr 1; refine List.map_congr_left fun tp _ => ?_
    simp only [Function.comp_def, evalP_mul]; ring
  rw [h1, h2]
  ring

lemma deg_mul {n : ℕ} {d₁ d₂ : ℕ} {r₁ r₂ : TraceRep n}
    (h₁ : r₁.HasDegBound d₁) (h₂ : r₂.HasDegBound d₂) :
    (mul r₁ r₂).HasDegBound (d₁ + d₂) := by
  refine ⟨?_, ?_⟩
  · dsimp only [mul]
    have hm := MvPolynomial.totalDegree_mul r₁.even r₂.even
    have ha := MvPolynomial.totalDegree_add (r₁.even * r₂.even) (oddProdPoly r₁.odd r₂.odd)
    have ho := deg_oddProdPoly r₁.odd r₂.odd h₁.2 h₂.2
    have := h₁.1; have := h₂.1
    omega
  · intro tp htp
    rcases List.mem_append.mp htp with h | h
    · rcases List.mem_map.mp h with ⟨tp₁, htp₁, rfl⟩
      dsimp only
      have hm := MvPolynomial.totalDegree_mul tp₁.2 r₂.even
      have := h₁.2 tp₁ htp₁; have := h₂.1; omega
    · rcases List.mem_map.mp h with ⟨tp₂, htp₂, rfl⟩
      dsimp only
      have hm := MvPolynomial.totalDegree_mul r₁.even tp₂.2
      have := h₁.1; have := h₂.2 tp₂ htp₂; omega

noncomputable def listSum {n : ℕ} : List (TraceRep n) → TraceRep n
  | [] => zero
  | r :: t => add r (listSum t)

lemma eval_listSum {n : ℕ} (u v : Fin n → Fin n → ℂ) (l : List (TraceRep n)) :
    (listSum l).eval u v = (l.map fun r => r.eval u v).sum := by
  induction l with
  | nil => simp [listSum, eval_zero]
  | cons r t ih => simp [listSum, eval_add, ih]

lemma deg_listSum {n : ℕ} (l : List (TraceRep n)) (d : ℕ)
    (h : ∀ r ∈ l, r.HasDegBound d) : (listSum l).HasDegBound d := by
  induction l with
  | nil => exact deg_zero d
  | cons r t ih =>
    exact deg_add (h r List.mem_cons_self) (ih fun r' hr' => h r' (List.mem_cons_of_mem r hr'))

noncomputable def listProd {n : ℕ} : List (TraceRep n) → TraceRep n
  | [] => const 1
  | r :: t => mul r (listProd t)

lemma eval_listProd {n : ℕ} (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) (l : List (TraceRep n)) :
    (listProd l).eval u v = (l.map fun r => r.eval u v).prod := by
  induction l with
  | nil => simp [listProd, eval_const]
  | cons r t ih => simp [listProd, eval_mul u v hdt, ih]

lemma deg_listProd {n : ℕ} {α : Type*} (l : List α) (f : α → TraceRep n) (deg : α → ℕ)
    (h : ∀ a ∈ l, (f a).HasDegBound (deg a)) :
    (listProd (l.map f)).HasDegBound (l.map deg).sum := by
  induction l with
  | nil => exact deg_const 1 0
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, listProd]
    exact deg_mul (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

lemma evalEven_swapArgs {n : ℕ} (u v : Fin n → Fin n → ℂ) (r : TraceRep n) :
    r.evalEven (swapArgs u) (swapArgs v) = r.evalEven u v :=
  evalP_swapArgs u v r.even

lemma evalOdd_swapArgs {n : ℕ} (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) (r : TraceRep n) :
    r.evalOdd (swapArgs u) (swapArgs v) = -r.evalOdd u v := by
  unfold evalOdd
  have hneg : ∀ (l : List ((Idx n × Idx n × Idx n) × MvPolynomial (CrIdx n) ℚ)),
      (l.map fun tp => evalP (swapArgs u) (swapArgs v) tp.2 *
        tripleTrace (swapArgs u) (swapArgs v) tp.1).sum =
      -(l.map fun tp => evalP u v tp.2 * tripleTrace u v tp.1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, evalP_swapArgs, tripleTrace_swapArgs u v hdt]
      ring
  exact hneg r.odd

end TraceRep

noncomputable def traceWord {n : ℕ} : List (Idx n) → TraceRep n
  | [] => TraceRep.const 2
  | [_] => TraceRep.zero
  | [a, b] => ⟨MvPolynomial.C 2 * gPoly a b, []⟩
  | [a, b, c] => ⟨0, [((a, b, c), MvPolynomial.C 2)]⟩
  | a :: b :: c :: d :: rest =>
    TraceRep.add
      (TraceRep.mul ⟨0, [((a, b, c), 1)]⟩ (traceWord (d :: rest)))
      (TraceRep.add
        (TraceRep.mulPoly (gPoly a b) (traceWord (c :: d :: rest)))
        (TraceRep.add
          (TraceRep.mulPoly (-gPoly a c) (traceWord (b :: d :: rest)))
          (TraceRep.mulPoly (gPoly b c) (traceWord (a :: d :: rest)))))
termination_by L => L.length

lemma traceWord_deg {n : ℕ} (L : List (Idx n)) :
    (traceWord L).HasDegBound L.length := by
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | h k ih =>
    rw [← hlen]
    match L with
    | [] =>
      simp only [traceWord, List.length_nil]
      exact TraceRep.deg_const 2 0
    | [_] =>
      simp only [traceWord, List.length_singleton]
      exact TraceRep.deg_zero 1
    | [a, b] =>
      simp only [traceWord, List.length_cons, List.length_nil, TraceRep.HasDegBound,
        List.not_mem_nil, false_implies, implies_true, and_true]
      have hg := gPoly_totalDegree a b
      have hm : (MvPolynomial.C (2 : ℚ) * gPoly a b).totalDegree ≤ (gPoly a b).totalDegree :=
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      omega
    | [a, b, c] =>
      simp only [traceWord, List.length_cons, List.length_nil, TraceRep.HasDegBound,
        MvPolynomial.totalDegree_zero, mul_zero, Nat.zero_le, List.mem_singleton,
        forall_eq, MvPolynomial.totalDegree_C, true_and]
      omega
    | a :: b :: c :: d :: rest =>
      rw [traceWord]
      have h0 : (traceWord (d :: rest)).HasDegBound (d :: rest).length :=
        ih (d :: rest).length (by simp at hlen ⊢; omega) (d :: rest) rfl
      have hc : (traceWord (c :: d :: rest)).HasDegBound (c :: d :: rest).length :=
        ih (c :: d :: rest).length (by simp at hlen ⊢; omega) (c :: d :: rest) rfl
      have hb : (traceWord (b :: d :: rest)).HasDegBound (b :: d :: rest).length :=
        ih (b :: d :: rest).length (by simp at hlen ⊢; omega) (b :: d :: rest) rfl
      have ha : (traceWord (a :: d :: rest)).HasDegBound (a :: d :: rest).length :=
        ih (a :: d :: rest).length (by simp at hlen ⊢; omega) (a :: d :: rest) rfl
      have htri : (⟨0, [((a, b, c), (1 : MvPolynomial (CrIdx n) ℚ))]⟩ : TraceRep n).HasDegBound 3 := by
        simp [TraceRep.HasDegBound, MvPolynomial.totalDegree_zero, MvPolynomial.totalDegree_one]
      have h1 : (TraceRep.mul ⟨0, [((a, b, c), 1)]⟩ (traceWord (d :: rest))).HasDegBound
          (a :: b :: c :: d :: rest).length := by
        have := TraceRep.deg_mul htri h0
        exact this.mono (by simp; omega)
      have h2 : (TraceRep.mulPoly (gPoly a b) (traceWord (c :: d :: rest))).HasDegBound
          (a :: b :: c :: d :: rest).length :=
        (TraceRep.deg_mulPoly (gPoly_totalDegree a b) hc).mono (by simp; omega)
      have h3 : (TraceRep.mulPoly (-gPoly a c) (traceWord (b :: d :: rest))).HasDegBound
          (a :: b :: c :: d :: rest).length :=
        (TraceRep.deg_mulPoly ((totalDegree_neg_le _).trans (gPoly_totalDegree a c)) hb).mono
          (by simp; omega)
      have h4 : (TraceRep.mulPoly (gPoly b c) (traceWord (a :: d :: rest))).HasDegBound
          (a :: b :: c :: d :: rest).length :=
        (TraceRep.deg_mulPoly (gPoly_totalDegree b c) ha).mono (by simp; omega)
      exact TraceRep.deg_add h1 (TraceRep.deg_add h2 (TraceRep.deg_add h3 h4))

lemma traceWord_eval {n : ℕ} (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) (L : List (Idx n)) :
    (traceWord L).eval u v =
      ((L.map fun a => invMat n u v a.1.1 a.1.2).prod).trace := by
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | h k ih =>
    match L with
    | [] =>
      simp [traceWord, TraceRep.eval_const, Matrix.trace, Matrix.diag]
    | [a] =>
      simp [traceWord, TraceRep.eval_zero, invMat_trace n u v a.1.1 a.1.2 (hdt _ _ a.2)]
    | [a, b] =>
      simp only [traceWord, TraceRep.eval, TraceRep.evalEven, TraceRep.evalOdd, List.map_nil,
        List.sum_nil, add_zero, evalP_mul, evalP_C, evalP_gPoly u v hdt, List.map_cons,
        List.prod_cons, List.prod_nil, mul_one]
      norm_num
      ring
    | [a, b, c] =>
      simp only [traceWord, TraceRep.eval, TraceRep.evalEven, TraceRep.evalOdd, evalP_zero,
        zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, evalP_C,
        tripleTrace, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      norm_num
      ring
    | a :: b :: c :: d :: rest =>
      rw [traceWord]
      have h0 := ih (d :: rest).length (by simp at hlen ⊢; omega) (d :: rest) rfl
      have hc := ih (c :: d :: rest).length (by simp at hlen ⊢; omega) (c :: d :: rest) rfl
      have hb := ih (b :: d :: rest).length (by simp at hlen ⊢; omega) (b :: d :: rest) rfl
      have ha := ih (a :: d :: rest).length (by simp at hlen ⊢; omega) (a :: d :: rest) rfl
      rw [TraceRep.eval_add, TraceRep.eval_add, TraceRep.eval_add,
        TraceRep.eval_mul u v hdt, TraceRep.eval_mulPoly, TraceRep.eval_mulPoly,
        TraceRep.eval_mulPoly, h0, hc, hb, ha]
      have htri_eval : (⟨0, [((a, b, c), (1 : MvPolynomial (CrIdx n) ℚ))]⟩ : TraceRep n).eval u v =
          tripleTrace u v (a, b, c) := by
        simp [TraceRep.eval, TraceRep.evalEven, TraceRep.evalOdd, evalP_zero, evalP_one]
      rw [htri_eval, evalP_neg, evalP_gPoly u v hdt, evalP_gPoly u v hdt, evalP_gPoly u v hdt]
      set Ra := invMat n u v a.1.1 a.1.2
      set Rb := invMat n u v b.1.1 b.1.2
      set Rc := invMat n u v c.1.1 c.1.2
      set M := ((d :: rest).map fun x => invMat n u v x.1.1 x.1.2).prod
      have hprod : ((a :: b :: c :: d :: rest).map fun x => invMat n u v x.1.1 x.1.2).prod =
          (Ra * Rb * Rc) * M := by
        simp only [List.map_cons, List.prod_cons, Ra, Rb, Rc, M, mul_assoc]
      have hsl2 := sl2_triple_prod Ra Rb Rc
        (invMat_trace n u v _ _ (hdt _ _ a.2))
        (invMat_trace n u v _ _ (hdt _ _ b.2))
        (invMat_trace n u v _ _ (hdt _ _ c.2))
      rw [hprod, hsl2]
      simp only [add_mul, sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_add, Matrix.trace_sub,
        Matrix.trace_smul, smul_eq_mul, List.map_cons, List.prod_cons, tripleTrace, Ra, Rb, Rc, M]
      ring

def subwords {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: t => subwords t ++ (subwords t).map (a :: ·)

lemma subwords_length_le {α : Type*} (L : List α) :
    ∀ W ∈ subwords L, W.length ≤ L.length := by
  induction L with
  | nil => intro W hW; simp [subwords] at hW; subst hW; rfl
  | cons a t ih =>
    intro W hW
    simp only [subwords, List.mem_append, List.mem_map] at hW
    rcases hW with h | ⟨W', hW', rfl⟩
    · have := ih W h; simp; omega
    · have := ih W' hW'; simp; omega

lemma prod_one_add_eq_sum_subwords {α : Type*} (L : List α)
    (M : α → Matrix (Fin 2) (Fin 2) ℂ) :
    (L.map fun a => (1 : Matrix (Fin 2) (Fin 2) ℂ) + M a).prod =
      ((subwords L).map fun W => (W.map M).prod).sum := by
  have hmul_list_sum : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (ls : List (Matrix (Fin 2) (Fin 2) ℂ)),
      A * ls.sum = (ls.map (A * ·)).sum := by
    intro A ls
    induction ls with
    | nil => simp
    | cons B t ih => simp [mul_add, ih]
  induction L with
  | nil => simp [subwords]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih, subwords, List.map_append, List.sum_append,
      add_mul, one_mul]
    rw [hmul_list_sum, List.map_map, List.map_map]
    simp only [Function.comp_def, List.map_cons, List.prod_cons]

noncomputable def traceProjWord {n : ℕ} (L : List (Idx n)) : TraceRep n :=
  TraceRep.smul ((1 / 2 : ℚ) ^ L.length) (TraceRep.listSum ((subwords L).map traceWord))

lemma traceProjWord_deg {n : ℕ} (L : List (Idx n)) :
    (traceProjWord L).HasDegBound L.length := by
  unfold traceProjWord
  refine TraceRep.deg_smul _ (TraceRep.deg_listSum _ _ fun r hr => ?_)
  rcases List.mem_map.mp hr with ⟨W, hW, rfl⟩
  exact (traceWord_deg W).mono (subwords_length_le L W hW)

lemma traceProjWord_eval {n : ℕ} (u v : Fin n → Fin n → ℂ)
    (hdt : ∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) (L : List (Idx n)) :
    (traceProjWord L).eval u v =
      ((L.map fun a => projMat n u v a.1.1 a.1.2).prod).trace := by
  have hprod_smul : ∀ (ls : List (Idx n)) (c : ℂ) (M : Idx n → Matrix (Fin 2) (Fin 2) ℂ),
      (ls.map fun a => c • M a).prod = c ^ ls.length • (ls.map M).prod := by
    intro ls c M
    induction ls with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, ih, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, pow_succ']
      rw [mul_comm]
  have htrace_list_sum : ∀ (ls : List (Matrix (Fin 2) (Fin 2) ℂ)),
      ls.sum.trace = (ls.map Matrix.trace).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons A t ih => simp [Matrix.trace_add, ih]
  unfold traceProjWord
  rw [TraceRep.eval_smul, TraceRep.eval_listSum, List.map_map]
  have hP : (fun a : Idx n => projMat n u v a.1.1 a.1.2) =
      fun a => (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + invMat n u v a.1.1 a.1.2) := by
    funext a; exact projMat_eq_half_one_add_invMat n u v a.1.1 a.1.2
  rw [hP, hprod_smul, prod_one_add_eq_sum_subwords, Matrix.trace_smul, smul_eq_mul,
    htrace_list_sum, List.map_map]
  congr 1
  · push_cast; rfl
  · congr 1
    refine List.map_congr_left fun W _ => ?_
    exact traceWord_eval u v hdt W

lemma clause1_general_n (n : ℕ) (_hn : 2 ≤ n) :
    ∃ P_sum P_prod : MvPolynomial (CrIdx n) ℚ,
      P_sum.totalDegree ≤ n * (n - 1) / 2 ∧
      P_prod.totalDegree ≤ n * (n - 1) ∧
      ∀ u v : Fin n → Fin n → ℂ, (∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) →
        D n u v + Dt n u v =
          MvPolynomial.eval (crEval n u v) (MvPolynomial.map (Rat.castHom ℂ) P_sum) ∧
        D n u v * Dt n u v =
          MvPolynomial.eval (crEval n u v) (MvPolynomial.map (Rat.castHom ℂ) P_prod) := by
  let m := n * (n - 1) / 2
  rcases det_eq_sum_matchBracket n with ⟨c, hc⟩
  let sgnOf (π : Equiv.Perm (Fin (2 * m))) : ℚ :=
    Classical.choose (matchBracket_div_beta_eq_prod_traces n π)
  let cycOf (π : Equiv.Perm (Fin (2 * m))) : List (List (Idx n)) :=
    Classical.choose (Classical.choose_spec (matchBracket_div_beta_eq_prod_traces n π))
  have hcycSpec : ∀ π : Equiv.Perm (Fin (2 * m)),
      ((cycOf π).map List.length).sum = m ∧
      ∀ (u v : Fin n → Fin n → ℂ), (∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) →
        matchBracket m π
            (fun k => vec2 n u v ((offDiagEquiv n).symm k).1.1 ((offDiagEquiv n).symm k).1.2) /
          beta n u v =
        (sgnOf π : ℂ) *
          ((cycOf π).map fun L =>
            ((L.map fun a => projMat n u v a.1.1 a.1.2).prod).trace).prod :=
    fun π => Classical.choose_spec (Classical.choose_spec (matchBracket_div_beta_eq_prod_traces n π))
  let permList : List (Equiv.Perm (Fin (2 * m))) := (Finset.univ : Finset (Equiv.Perm (Fin (2 * m)))).toList
  let termRep (π : Equiv.Perm (Fin (2 * m))) : TraceRep n :=
    TraceRep.smul (c π * sgnOf π) (TraceRep.listProd ((cycOf π).map traceProjWord))
  let D_rep : TraceRep n := TraceRep.listSum (permList.map termRep)
  have hD_deg : D_rep.HasDegBound m := by
    refine TraceRep.deg_listSum _ m fun r hr => ?_
    rcases List.mem_map.mp hr with ⟨π, _, rfl⟩
    refine TraceRep.deg_smul _ ?_
    have hprod := TraceRep.deg_listProd (cycOf π) traceProjWord List.length
      (fun L _ => traceProjWord_deg L)
    rw [(hcycSpec π).1] at hprod
    exact hprod
  have hD_eval : ∀ (u v : Fin n → Fin n → ℂ),
      (∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) →
      D n u v = D_rep.eval u v := by
    intro u v hdt
    let w : Fin (2 * m) → Vec2 ℂ :=
      fun k => vec2 n u v ((offDiagEquiv n).symm k).1.1 ((offDiagEquiv n).symm k).1.2
    have hAK : AK (toGrid n w) = A n u v := by
      rw [← AK_vec2]
      ext k j
      simp only [AK, Matrix.of_apply]
      congr 1
      unfold ppK
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with hij
      · rfl
      · unfold linK toGrid
        have hji : j ≠ i := Ne.symm hij
        rw [dif_pos hji]
        dsimp only [w]
        rw [Equiv.symm_apply_apply]
    have hdet : D n u v = ∑ π : Equiv.Perm (Fin (2 * m)),
        (c π : ℂ) * (matchBracket m π w / beta n u v) := by
      unfold D
      rw [← hAK, hc w, Finset.sum_div]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [mul_div_assoc]
    rw [hdet]
    have hnd : permList.Nodup := Finset.nodup_toList _
    have hset : permList.toFinset = Finset.univ := by ext π; simp [permList]
    rw [← hset, List.sum_toFinset _ hnd]
    dsimp only [D_rep]
    rw [TraceRep.eval_listSum, List.map_map]
    congr 1
    refine List.map_congr_left fun π _ => ?_
    simp only [Function.comp_def, termRep, TraceRep.eval_smul, TraceRep.eval_listProd u v hdt,
      List.map_map, Rat.cast_mul]
    rw [show matchBracket m π w / beta n u v = (sgnOf π : ℂ) *
        ((cycOf π).map fun L => ((L.map fun a => projMat n u v a.1.1 a.1.2).prod).trace).prod from
      (hcycSpec π).2 u v hdt, mul_assoc]
    congr 2
    congr 1
    refine List.map_congr_left fun L _ => ?_
    exact (traceProjWord_eval u v hdt L).symm
  have hDt_eval : ∀ (u v : Fin n → Fin n → ℂ),
      (∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) →
      Dt n u v = D_rep.evalEven u v - D_rep.evalOdd u v := by
    intro u v hdt
    rw [← D_swapArgs, hD_eval (swapArgs u) (swapArgs v) (hdt_swapArgs n u v hdt)]
    unfold TraceRep.eval
    rw [TraceRep.evalEven_swapArgs, TraceRep.evalOdd_swapArgs u v hdt, sub_eq_add_neg]
  let P_sum : MvPolynomial (CrIdx n) ℚ := MvPolynomial.C 2 * D_rep.even
  let P_prod : MvPolynomial (CrIdx n) ℚ :=
    D_rep.even ^ 2 - TraceRep.oddProdPoly D_rep.odd D_rep.odd
  refine ⟨P_sum, P_prod, ?_, ?_, ?_⟩
  · have hm : (MvPolynomial.C (2 : ℚ) * D_rep.even).totalDegree ≤ D_rep.even.totalDegree :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    dsimp only [P_sum]
    have := hD_deg.1
    omega
  · have h1 : (D_rep.even ^ 2).totalDegree ≤ m := by
      have hp := MvPolynomial.totalDegree_pow D_rep.even 2
      have := hD_deg.1
      omega
    have h2 : (TraceRep.oddProdPoly D_rep.odd D_rep.odd).totalDegree ≤ m := by
      have ho := TraceRep.deg_oddProdPoly D_rep.odd D_rep.odd hD_deg.2 hD_deg.2
      omega
    have hsub : P_prod.totalDegree ≤ m :=
      (totalDegree_sub_le _ _).trans (max_le h1 h2)
    have hle : m ≤ n * (n - 1) := Nat.div_le_self _ 2
    exact hsub.trans hle
  · intro u v hdt
    have hD := hD_eval u v hdt
    have hDt := hDt_eval u v hdt
    unfold TraceRep.eval at hD
    constructor
    · change D n u v + Dt n u v = evalP u v P_sum
      dsimp only [P_sum]
      rw [evalP_mul, evalP_C, hD, hDt]
      unfold TraceRep.evalEven
      norm_num
      ring
    · change D n u v * Dt n u v = evalP u v P_prod
      dsimp only [P_prod]
      rw [evalP_sub, evalP_pow, TraceRep.eval_oddProdPoly u v hdt, hD, hDt]
      unfold TraceRep.evalEven TraceRep.evalOdd
      ring

end OMA.P_mo_488028_c2

/-! ### Section 8: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_488028_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact OMA.P_mo_488028_c2.clause1_general_n n hn
  · intro n u v hdt
    refine ⟨fun i j hij =>
        ⟨OMA.P_mo_488028_c2.invMat_trace n u v i j (hdt i j hij),
         OMA.P_mo_488028_c2.invMat_sq n u v i j (hdt i j hij),
         OMA.P_mo_488028_c2.invMat_antisymm n u v i j (hdt i j hij)⟩,
      fun i j k l hij hkl =>
        OMA.P_mo_488028_c2.invMat_gram n u v i j k l (hdt i j hij) (hdt k l hkl),
      fun _ => OMA.P_mo_488028_c2.D_eq_contractionVal n u v hdt⟩
  · exact OMA.P_mo_488028_c2.clause3_n2
  · exact OMA.P_mo_488028_c2.clause4_n3
  · exact OMA.P_mo_488028_c2.clause5_n4
