import OMAStatements.S_mo_420301
-- Credit: @dynamicwebpaige
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open Finset OMA.S_mo_420301

theorem OMA.solution : type_of% @OMA.S_mo_420301.main := by
  intro n d k L G hreg _hk3 _hkn hnkL _hLn
  classical
  have h_prod_rankCount : ∀ (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)),
      ∏ v ∈ S, (S.filter (fun u => π v ≤ π u)).card = S.card.factorial := by
    intro S
    induction hcard : S.card generalizing S with
    | zero =>
      intro π
      rw [card_eq_zero.mp hcard]
      simp
    | succ m ih =>
      intro π
      have hne : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨v₀, hv₀S, hv₀min⟩ := exists_min_image S π hne
      rw [← mul_prod_erase S _ hv₀S]
      have hv₀_filter : S.filter (fun u => π v₀ ≤ π u) = S := by
        ext u
        simp only [mem_filter, and_iff_left_iff_imp]
        exact hv₀min u
      rw [hv₀_filter, hcard, Nat.factorial_succ]
      congr 1
      have h_rest : ∀ v ∈ S.erase v₀,
          S.filter (fun u => π v ≤ π u) = (S.erase v₀).filter (fun u => π v ≤ π u) := by
        intro v hv
        have hvv₀ : v ≠ v₀ := (mem_erase.mp hv).1
        have hvS : v ∈ S := (mem_erase.mp hv).2
        have hlt : π v₀ < π v :=
          lt_of_le_of_ne (hv₀min v hvS) (fun h => hvv₀ (π.injective h.symm))
        ext u
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨huS, hle⟩
          refine ⟨⟨?_, huS⟩, hle⟩
          rintro rfl
          exact not_lt_of_ge hle hlt
        · rintro ⟨⟨_, huS⟩, hle⟩
          exact ⟨huS, hle⟩
      rw [prod_congr rfl (fun v hv => congrArg card (h_rest v hv))]
      exact ih (S.erase v₀) (by rw [card_erase_of_mem hv₀S, hcard]; simp) π
  have h_perm_bound : ∀ (B : Fin n → Finset (Fin n)),
      ((univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ∈ B i)).card : ℝ) ≤
        ∏ i : Fin n, rowFactor (B i).card := by
    intro B
    let P : Finset (Equiv.Perm (Fin n)) := univ.filter (fun σ => ∀ i, σ i ∈ B i)
    change (P.card : ℝ) ≤ ∏ i : Fin n, rowFactor (B i).card
    by_cases hP : P.Nonempty
    · have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hP)
      let N : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Fin n → Finset (Fin n) :=
        fun π σ i => (B i).filter (fun j => ∀ i' : Fin n, π i' < π i → j ≠ σ i')
      let c : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Fin n → ℕ :=
        fun π σ i => (N π σ i).card
      have hc_pos : ∀ π, ∀ σ ∈ P, ∀ i, 0 < c π σ i := by
        intro π σ hσ i
        refine card_pos.mpr ⟨σ i, mem_filter.mpr ⟨(mem_filter.mp hσ).2 i, ?_⟩⟩
        intro i' hi' heq
        have : i = i' := σ.injective heq
        subst this
        exact lt_irrefl _ hi'
      have h_prob_le_one : ∀ π : Equiv.Perm (Fin n),
          ∑ σ ∈ P, ∏ i : Fin n, ((c π σ i : ℝ)⁻¹) ≤ 1 := by
        intro π
        let Pt : ℕ → (Fin n → Fin n) → Finset (Equiv.Perm (Fin n)) :=
          fun t g => P.filter (fun σ => ∀ i : Fin n, (π i : ℕ) < t → σ i = g i)
        let W : ℕ → (Fin n → Fin n) → ℝ :=
          fun t g =>
            ∑ σ ∈ Pt t g, ∏ i ∈ univ.filter (fun i => t ≤ (π i : ℕ)), ((c π σ i : ℝ)⁻¹)
        have hW : ∀ k : ℕ, k ≤ n → ∀ g : Fin n → Fin n, W (n - k) g ≤ 1 := by
          intro k
          induction k with
          | zero =>
            intro _ g
            simp only [Nat.sub_zero, W]
            have hfilt : univ.filter (fun i : Fin n => n ≤ (π i : ℕ)) = ∅ := by
              ext i
              simp only [mem_filter, mem_univ, true_and, notMem_empty,
                iff_false, not_le]
              exact (π i).isLt
            simp only [hfilt, prod_empty, sum_const, nsmul_eq_mul, mul_one]
            have hcard_le : (Pt n g).card ≤ 1 := by
              refine card_le_one.mpr ?_
              intro σ₁ hσ₁ σ₂ hσ₂
              refine Equiv.ext fun i => ?_
              have h1 := (mem_filter.mp hσ₁).2 i (π i).isLt
              have h2 := (mem_filter.mp hσ₂).2 i (π i).isLt
              exact h1.trans h2.symm
            exact_mod_cast hcard_le
          | succ k ih =>
            intro hk g
            set t : ℕ := n - (k + 1)
            have ht : t < n := by omega
            have ht1 : t + 1 = n - k := by omega
            let v : Fin n := π.symm ⟨t, ht⟩
            have hπv : (π v : ℕ) = t := by simp [v]
            let A : Finset (Fin n) :=
              (B v).filter (fun j => ∀ i' : Fin n, (π i' : ℕ) < t → j ≠ g i')
            by_cases hA : A.Nonempty
            · have h_maps : ∀ σ ∈ Pt t g, σ v ∈ A := by
                intro σ hσ
                have hσP : σ ∈ P := (mem_filter.mp hσ).1
                have hσg : ∀ i', (π i' : ℕ) < t → σ i' = g i' := (mem_filter.mp hσ).2
                refine mem_filter.mpr ⟨(mem_filter.mp hσP).2 v, ?_⟩
                intro i' hi' heq
                rw [← hσg i' hi'] at heq
                have : v = i' := σ.injective heq
                subst this
                omega
              have h_c_eq : ∀ σ ∈ Pt t g, c π σ v = A.card := by
                intro σ hσ
                have hσg : ∀ i', (π i' : ℕ) < t → σ i' = g i' := (mem_filter.mp hσ).2
                dsimp only [c, N, A]
                congr 1
                ext j
                simp only [mem_filter]
                refine and_congr_right fun _ => ?_
                constructor
                · intro h i' hi'
                  rw [← hσg i' hi']
                  exact h i' (by change (π i' : ℕ) < (π v : ℕ); omega)
                · intro h i' hi'
                  have hi't : (π i' : ℕ) < t := by
                    have : (π i' : ℕ) < (π v : ℕ) := hi'
                    omega
                  rw [hσg i' hi't]
                  exact h i' hi't
              have h_filt_split :
                  univ.filter (fun i : Fin n => t ≤ (π i : ℕ)) =
                  insert v (univ.filter (fun i : Fin n => t + 1 ≤ (π i : ℕ))) := by
                ext i
                simp only [mem_filter, mem_univ, true_and, mem_insert]
                constructor
                · intro hi
                  by_cases hEq : (π i : ℕ) = t
                  · left
                    apply π.injective
                    exact Fin.ext (by omega)
                  · right; omega
                · rintro (rfl | hi) <;> omega
              have hv_notMem : v ∉ univ.filter (fun i : Fin n => t + 1 ≤ (π i : ℕ)) := by
                simp only [mem_filter, mem_univ, true_and, not_le]
                omega
              have h_fiber : ∀ j ∈ A,
                  (Pt t g).filter (fun σ => σ v = j) = Pt (t + 1) (Function.update g v j) := by
                intro j _
                ext σ
                simp only [mem_filter, Pt]
                constructor
                · rintro ⟨⟨hσP, hσg⟩, hσv⟩
                  refine ⟨hσP, ?_⟩
                  intro i hi
                  by_cases hiv : i = v
                  · subst hiv
                    simp [hσv]
                  · have hi' : (π i : ℕ) < t := by
                      have hne : (π i : ℕ) ≠ t := by
                        intro heq
                        apply hiv
                        apply π.injective
                        exact Fin.ext (by omega)
                      omega
                    simp [Function.update_of_ne hiv, hσg i hi']
                · rintro ⟨hσP, hσu⟩
                  refine ⟨⟨hσP, ?_⟩, ?_⟩
                  · intro i hi
                    have hiv : i ≠ v := by
                      rintro rfl
                      omega
                    have := hσu i (by omega)
                    simpa [Function.update_of_ne hiv] using this
                  · have := hσu v (by omega)
                    simpa using this
              calc W t g
                  = ∑ σ ∈ Pt t g, ((A.card : ℝ)⁻¹) *
                      ∏ i ∈ univ.filter (fun i => t + 1 ≤ (π i : ℕ)),
                        ((c π σ i : ℝ)⁻¹) := by
                    refine sum_congr rfl fun σ hσ => ?_
                    rw [h_filt_split, prod_insert hv_notMem, h_c_eq σ hσ]
                _ = ((A.card : ℝ)⁻¹) *
                      ∑ σ ∈ Pt t g,
                        ∏ i ∈ univ.filter (fun i => t + 1 ≤ (π i : ℕ)),
                          ((c π σ i : ℝ)⁻¹) := by
                    rw [← mul_sum]
                _ = ((A.card : ℝ)⁻¹) *
                      ∑ j ∈ A, ∑ σ ∈ (Pt t g).filter (fun σ => σ v = j),
                        ∏ i ∈ univ.filter (fun i => t + 1 ≤ (π i : ℕ)),
                          ((c π σ i : ℝ)⁻¹) := by
                    rw [sum_fiberwise_of_maps_to h_maps]
                _ = ((A.card : ℝ)⁻¹) * ∑ j ∈ A, W (t + 1) (Function.update g v j) := by
                    congr 1
                    refine sum_congr rfl fun j hj => ?_
                    rw [h_fiber j hj]
                _ ≤ ((A.card : ℝ)⁻¹) * ∑ _j ∈ A, (1 : ℝ) := by
                    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
                    refine sum_le_sum fun j _ => ?_
                    rw [ht1]
                    exact ih (by omega) (Function.update g v j)
                _ = 1 := by
                    rw [sum_const, nsmul_eq_mul, mul_one]
                    have hApos : (A.card : ℝ) ≠ 0 :=
                      Nat.cast_ne_zero.mpr (card_pos.mpr hA).ne'
                    exact inv_mul_cancel₀ hApos
            · have hPt_empty : Pt t g = ∅ := by
                rw [eq_empty_iff_forall_notMem]
                intro σ hσ
                have hσP : σ ∈ P := (mem_filter.mp hσ).1
                have hσg : ∀ i', (π i' : ℕ) < t → σ i' = g i' := (mem_filter.mp hσ).2
                have hmem : σ v ∈ A := by
                  refine mem_filter.mpr ⟨(mem_filter.mp hσP).2 v, ?_⟩
                  intro i' hi' heq
                  rw [← hσg i' hi'] at heq
                  have : v = i' := σ.injective heq
                  subst this
                  omega
                exact hA ⟨σ v, hmem⟩
              simp [W, hPt_empty]
        have h0 := hW n (le_refl n) id
        rw [Nat.sub_self] at h0
        have hPt0 : Pt 0 id = P := by
          ext σ
          simp [Pt]
        have hfilt0 : univ.filter (fun i : Fin n => 0 ≤ (π i : ℕ)) = univ := by
          ext i
          simp
        simpa only [W, hPt0, hfilt0] using h0
      have h_log_per_pi : ∀ π : Equiv.Perm (Fin n),
          (P.card : ℝ) * Real.log (P.card : ℝ) ≤
            ∑ σ ∈ P, ∑ i : Fin n, Real.log (c π σ i : ℝ) := by
        intro π
        have hstep : ∀ σ ∈ P,
            Real.log (P.card : ℝ) - ∑ i : Fin n, Real.log (c π σ i : ℝ) ≤
              (P.card : ℝ) * (∏ i : Fin n, ((c π σ i : ℝ)⁻¹)) - 1 := by
          intro σ hσ
          have hprod_pos : (0 : ℝ) < ∏ i : Fin n, ((c π σ i : ℝ)⁻¹) :=
            prod_pos fun i _ => inv_pos.mpr (Nat.cast_pos.mpr (hc_pos π σ hσ i))
          have h1 := Real.log_le_sub_one_of_pos (mul_pos hP_pos hprod_pos)
          rw [Real.log_mul hP_pos.ne' hprod_pos.ne',
            Real.log_prod (fun i _ => (inv_pos.mpr (Nat.cast_pos.mpr (hc_pos π σ hσ i))).ne')] at h1
          have h2 : ∑ i : Fin n, Real.log ((c π σ i : ℝ)⁻¹) =
              - ∑ i : Fin n, Real.log (c π σ i : ℝ) := by
            rw [← sum_neg_distrib]
            refine sum_congr rfl fun i _ => Real.log_inv _
          linarith
        have hsum := sum_le_sum hstep
        rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
          ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at hsum
        have hprob := h_prob_le_one π
        nlinarith
      have h_avg_c : ∀ σ ∈ P, ∀ i : Fin n,
          ∑ π : Equiv.Perm (Fin n), Real.log (c π σ i : ℝ) =
            (n.factorial : ℝ) * (Real.log ((B i).card.factorial : ℝ) / ((B i).card : ℝ)) := by
        intro σ hσ i
        let S : Finset (Fin n) := (B i).map σ.symm.toEmbedding
        have hScard : S.card = (B i).card := card_map _
        have hiS : i ∈ S := by
          refine mem_map.mpr ⟨σ i, (mem_filter.mp hσ).2 i, by simp⟩
        have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i, hiS⟩)
        let rc : Equiv.Perm (Fin n) → Fin n → ℕ :=
          fun π v => (S.filter (fun u => π v ≤ π u)).card
        have hc_eq_rc : ∀ π : Equiv.Perm (Fin n), c π σ i = rc π i := by
          intro π
          dsimp only [c, N, rc]
          refine card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
          · intro j hj
            rcases mem_filter.mp hj with ⟨hjB, hlt⟩
            refine mem_filter.mpr ⟨mem_map.mpr ⟨j, hjB, rfl⟩, ?_⟩
            by_contra hnot
            have hlt' : π (σ.symm j) < π i := lt_of_not_ge hnot
            exact hlt (σ.symm j) hlt' (by simp)
          · intro j₁ _ j₂ _ h
            exact σ.symm.injective h
          · intro u hu
            rcases mem_filter.mp hu with ⟨huS, hle⟩
            rcases mem_map.mp huS with ⟨j, hjB, rfl⟩
            refine ⟨j, mem_filter.mpr ⟨hjB, ?_⟩, rfl⟩
            intro i' hi' heq
            subst heq
            simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at hle
            exact not_lt_of_ge hle hi'
        have h_swap : ∀ v ∈ S,
            ∑ π : Equiv.Perm (Fin n), Real.log (rc π v : ℝ) =
              ∑ π : Equiv.Perm (Fin n), Real.log (rc π i : ℝ) := by
          intro v hvS
          let sw : Equiv.Perm (Fin n) := Equiv.swap i v
          have stable {u} (hu : u ∈ S) : sw u ∈ S := by
            by_cases h : u = i
            · subst h; simpa [sw] using hvS
            by_cases e : u = v
            · subst e; simpa [sw] using hiS
            simpa [sw,Equiv.swap_apply_of_ne_of_ne h e] using hu
          rw [← Equiv.sum_comp (Equiv.mulRight sw)]
          refine sum_congr rfl fun π _ => ?_
          congr 1
          have hrc_eq : rc (π * sw) v = rc π i := by
            dsimp only [rc]
            refine card_bij (fun u _ => sw u) ?_ ?_ ?_
            · intro u hu
              rcases mem_filter.mp hu with ⟨huS, hle⟩
              refine mem_filter.mpr ⟨stable huS, ?_⟩
              simpa [Equiv.Perm.mul_apply, sw] using hle
            · intro u₁ _ u₂ _ h
              exact sw.injective h
            · intro w hw
              rcases mem_filter.mp hw with ⟨hwS, hle⟩
              refine ⟨sw w, mem_filter.mpr ⟨stable hwS, ?_⟩, by simp [sw]⟩
              simpa [Equiv.Perm.mul_apply, sw] using hle
          exact congrArg Nat.cast hrc_eq
        have h_log_sum : ∀ π : Equiv.Perm (Fin n),
            ∑ v ∈ S, Real.log (rc π v : ℝ) = Real.log (S.card.factorial : ℝ) := by
          intro π
          have hrc_ne : ∀ v ∈ S, (rc π v : ℝ) ≠ 0 := by
            intro v hvS
            dsimp only [rc]
            exact Nat.cast_ne_zero.mpr
              (card_pos.mpr ⟨v, mem_filter.mpr ⟨hvS, le_refl (π v)⟩⟩).ne'
          rw [← Real.log_prod hrc_ne]
          congr 1
          have hnat := h_prod_rankCount S π
          exact_mod_cast hnat
        have h_total :
            (S.card : ℝ) * ∑ π : Equiv.Perm (Fin n), Real.log (rc π i : ℝ) =
              (n.factorial : ℝ) * Real.log (S.card.factorial : ℝ) := by
          calc (S.card : ℝ) * ∑ π : Equiv.Perm (Fin n), Real.log (rc π i : ℝ)
              = ∑ _v ∈ S, ∑ π : Equiv.Perm (Fin n), Real.log (rc π i : ℝ) := by
                rw [sum_const, nsmul_eq_mul]
            _ = ∑ v ∈ S, ∑ π : Equiv.Perm (Fin n), Real.log (rc π v : ℝ) := by
                refine sum_congr rfl fun v hvS => (h_swap v hvS).symm
            _ = ∑ π : Equiv.Perm (Fin n), ∑ v ∈ S, Real.log (rc π v : ℝ) := sum_comm
            _ = ∑ _π : Equiv.Perm (Fin n), Real.log (S.card.factorial : ℝ) := by
                refine sum_congr rfl fun π _ => h_log_sum π
            _ = (n.factorial : ℝ) * Real.log (S.card.factorial : ℝ) := by
                rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
                  nsmul_eq_mul]
        have h_div :
            ∑ π : Equiv.Perm (Fin n), Real.log (rc π i : ℝ) =
              (n.factorial : ℝ) * (Real.log (S.card.factorial : ℝ) / (S.card : ℝ)) := by
          have hS_ne : (S.card : ℝ) ≠ 0 := hSpos.ne'
          rw [← mul_div_assoc, eq_div_iff hS_ne, mul_comm]
          exact h_total
        rw [sum_congr rfl (fun π _ => congrArg (fun m : ℕ => Real.log (m : ℝ)) (hc_eq_rc π))]
        rw [h_div, hScard]
      have h_sum_all :
          (n.factorial : ℝ) * ((P.card : ℝ) * Real.log (P.card : ℝ)) ≤
            (n.factorial : ℝ) * ((P.card : ℝ) *
              ∑ i : Fin n, (Real.log ((B i).card.factorial : ℝ) / ((B i).card : ℝ))) := by
        calc (n.factorial : ℝ) * ((P.card : ℝ) * Real.log (P.card : ℝ))
            = ∑ _π : Equiv.Perm (Fin n), (P.card : ℝ) * Real.log (P.card : ℝ) := by
              rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
                nsmul_eq_mul]
          _ ≤ ∑ π : Equiv.Perm (Fin n), ∑ σ ∈ P, ∑ i : Fin n, Real.log (c π σ i : ℝ) :=
              sum_le_sum fun π _ => h_log_per_pi π
          _ = ∑ σ ∈ P, ∑ π : Equiv.Perm (Fin n), ∑ i : Fin n, Real.log (c π σ i : ℝ) :=
              sum_comm
          _ = ∑ σ ∈ P, ∑ i : Fin n, ∑ π : Equiv.Perm (Fin n), Real.log (c π σ i : ℝ) := by
              refine sum_congr rfl fun σ _ => sum_comm
          _ = ∑ _σ ∈ P, ∑ i : Fin n,
                (n.factorial : ℝ) * (Real.log ((B i).card.factorial : ℝ) / ((B i).card : ℝ)) := by
              refine sum_congr rfl fun σ hσ => sum_congr rfl fun i _ =>
                h_avg_c σ hσ i
          _ = (n.factorial : ℝ) * ((P.card : ℝ) *
                ∑ i : Fin n, (Real.log ((B i).card.factorial : ℝ) / ((B i).card : ℝ))) := by
              simp only [← mul_sum, sum_const, nsmul_eq_mul]
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have h_log_le :
          Real.log (P.card : ℝ) ≤
            ∑ i : Fin n, (Real.log ((B i).card.factorial : ℝ) / ((B i).card : ℝ)) := by
        have hpos : (0 : ℝ) < (n.factorial : ℝ) * (P.card : ℝ) := mul_pos hfac_pos hP_pos
        nlinarith
      have h_rf_pos : ∀ m : ℕ, (0 : ℝ) < rowFactor m := fun m =>
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) _
      have h_rhs_log :
          ∑ i : Fin n, (Real.log ((B i).card.factorial : ℝ) / ((B i).card : ℝ)) =
            Real.log (∏ i : Fin n, rowFactor (B i).card) := by
        rw [Real.log_prod (fun i _ => (h_rf_pos (B i).card).ne')]
        refine sum_congr rfl fun i _ => ?_
        dsimp only [rowFactor]
        rw [Real.log_rpow (Nat.cast_pos.mpr (Nat.factorial_pos (B i).card)), div_eq_inv_mul]
      rw [h_rhs_log] at h_log_le
      exact (Real.log_le_log_iff hP_pos (prod_pos fun i _ => h_rf_pos (B i).card)).mp h_log_le
    · rw [not_nonempty_iff_eq_empty.mp hP, card_empty, Nat.cast_zero]
      exact prod_nonneg fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  let adj : Fin n → Finset (Fin n) := fun v => univ.filter (G.Adj v)
  have hadj_card : ∀ v : Fin n, (adj v).card = d := fun v => by convert hreg v
  let BS : Finset (Fin n) → Fin n → Finset (Fin n) :=
    fun S v => if v ∈ S then insert v (adj v) else adj v
  let PS : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun S => univ.filter (fun σ => ∀ v, σ v ∈ BS S v)
  have hBS_card : ∀ S v, (BS S v).card = if v ∈ S then d + 1 else d := by
    intro S v
    dsimp only [BS]
    split_ifs with hv
    · have hv_not : v ∉ adj v := by simp [adj]
      rw [card_insert_of_notMem hv_not, hadj_card v]
    · exact hadj_card v
  have h_prod_BS : ∀ S : Finset (Fin n), S.card = L →
      ∏ v : Fin n, rowFactor (BS S v).card =
        rowFactor d ^ (n - L) * rowFactor (d + 1) ^ L := by
    intro S hSL
    simp_rw [hBS_card,apply_ite rowFactor]
    rw [prod_ite,prod_const,prod_const]
    have h₁ : univ.filter (fun v : Fin n => v ∈ S) = S := by ext; simp
    have h₂ : univ.filter (fun v : Fin n => v ∉ S) = univ \ S := by ext; simp
    rw [h₁,h₂,hSL,card_sdiff,inter_univ,card_univ,Fintype.card_fin,hSL,mul_comm]
  let U : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard L
  have h_count_per_cycle : ∀ π ∈ cycles G k,
      k.choose (L - (n - k)) ≤ (U.filter (fun S => π ∈ PS S)).card := by
    intro π hπ
    have hπ' := (mem_filter.mp hπ).2
    have hsupp_card : π.support.card = k := hπ'.2.1
    have hπ_adj : ∀ v ∈ π.support, G.Adj v (π v) := hπ'.2.2
    let F : Finset (Fin n) := univ \ π.support
    have hF_card : F.card = n - k := by
      rw [card_sdiff, inter_univ, card_univ,
        Fintype.card_fin, hsupp_card]
    have h_card_pc : (π.support.powersetCard (L - (n - k))).card = k.choose (L - (n - k)) := by
      rw [card_powersetCard, hsupp_card]
    rw [← h_card_pc]
    refine card_le_card_of_injOn (fun T => F ∪ T) ?_ ?_
    · intro T hT
      rcases mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hdisj : Disjoint F T :=
        disjoint_left.mpr fun x hxF hxT => (mem_sdiff.mp hxF).2 (hTsub hxT)
      have hcard_union : (F ∪ T).card = L := by
        rw [card_union_of_disjoint hdisj, hF_card, hTcard, Nat.add_sub_of_le hnkL]
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard_union⟩, ?_⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro v
      dsimp only [BS]
      by_cases hv : v ∈ π.support
      · have hmem_adj : π v ∈ adj v := mem_filter.mpr ⟨mem_univ _, hπ_adj v hv⟩
        split_ifs
        · exact mem_insert_of_mem hmem_adj
        · exact hmem_adj
      · have hvF : v ∈ F := mem_sdiff.mpr ⟨mem_univ _, hv⟩
        have hvFT : v ∈ F ∪ T := mem_union_left T hvF
        rw [if_pos hvFT, Equiv.Perm.notMem_support.mp hv]
        exact mem_insert_self v _
    · intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      have cancel (T : Finset (Fin n)) (h : T ∈ π.support.powersetCard (L-(n-k))) :
          (F ∪ T) \ F = T :=
        union_sdiff_cancel_left (disjoint_left.mpr fun _ hx ht =>
          (mem_sdiff.mp hx).2 ((mem_powersetCard.mp h).1 ht))
      exact (cancel _ hT₁).symm.trans ((congrArg (· \ F) heq).trans (cancel _ hT₂))
  -- Count incidences between cycles and the permitted sets of loops.
  have hU : U.card = n.choose L := by simp [U,card_powersetCard]
  rw [← hU,mul_assoc]
  rw [← nsmul_eq_mul,← nsmul_eq_mul]
  apply card_nsmul_le_card_nsmul (fun π S => π ∈ PS S)
  · exact fun π hπ => Nat.cast_le.mpr (h_count_per_cycle π hπ)
  · intro S hS
    refine le_trans (b := ((PS S).card:ℝ)) (Nat.cast_le.mpr (card_le_card ?_)) ?_
    · exact fun _ h => (mem_filter.mp h).2
    · exact (h_perm_bound (BS S)).trans_eq (h_prod_BS S (mem_powersetCard.mp hS).2)
