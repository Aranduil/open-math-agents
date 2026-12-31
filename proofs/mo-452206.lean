import OMAStatements.S_mo_452206
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-452206`: Partition sensitivity and two-index generating-polynomial recurrence

1. **Sensitivity of `generalCoeff`:** Increasing `f` by `1` solely at `⟨n, p⟩` leaves all other
   summands unchanged and strictly increases the `p`-summand because the product of factorials of
   the parts of `p` is positive.
2. **Boundary values of `bounded`:** For `L = 0` or `M = 0`, the filtered domain of antitone
   vectors is a singleton (the empty map or the zero vector), yielding `Polynomial.monomial 0 1 = 1`.
3. **Two-index recurrence:** Splitting antitone vectors `u : Fin (L + 1) → Fin (M + 2)` according
   to whether `(u 0).val < M + 1` or `(u 0).val = M + 1` establishes explicit bijections with
   antitone vectors `Fin (L + 1) → Fin (M + 1)` (via `Fin.castSucc`) and `Fin L → Fin (M + 2)`
   (via `Fin.cons (Fin.last (M + 1))`), yielding the recurrence directly via
   `Polynomial.monomial_mul_monomial`.
-/

open OMA.S_mo_452206

theorem OMA.solution : type_of% @OMA.S_mo_452206.main := by
  refine ⟨?_, ?_⟩
  · intro n _ p f
    let g : (Σ m : ℕ, Nat.Partition m) → ℕ :=
      Function.update f ⟨n, p⟩ (f ⟨n, p⟩ + 1)
    refine ⟨g, fun q hq => Function.update_of_ne hq _ f, ?_⟩
    unfold generalCoeff
    refine Finset.sum_lt_sum ?_ ⟨p, Finset.mem_univ p, ?_⟩
    · intro q _
      apply Nat.mul_le_mul_right
      simp [g,Function.update_apply]
      split <;> simp_all
    · simp only [g, Function.update_self]
      have hpos : 0 < (p.parts.map Nat.factorial).prod :=
        Multiset.prod_pos fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨k, _, rfl⟩
          exact Nat.factorial_pos k
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos
  · intro R _ a
    refine ⟨?_, ?_, ?_⟩
    · intro M
      have e (u : Fin 0 → Fin (M+1)) : Antitone u := fun i => i.elim0
      simp [bounded,e]
    · intro L
      have e (u : Fin L → Fin 1) : Antitone u := fun i j _ => le_of_eq (Subsingleton.elim _ _)
      simp [bounded,e,partWeight,Fin.eq_zero]
    · intro L M
      unfold bounded
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun u : Fin (L+1) → Fin (M+2) => (u 0).val < M+1)]
      congr 1
      · symm
        refine Finset.sum_nbij (fun v k => (v k).castSucc) ?_ ?_ ?_ ?_
        · intro v hv
          have hant : Antitone v := (Finset.mem_filter.mp hv).2
          simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          exact ⟨fun i j hij => Fin.castSucc_le_castSucc_iff.mpr (hant hij), (v 0).isLt⟩
        · exact fun _ _ _ _ h => funext fun k => Fin.ext (congr_arg (Fin.val (n := M + 2)) (congr_fun h k))
        · intro u hu
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨huS, hlt⟩
          have hant : Antitone u := (Finset.mem_filter.mp huS).2
          let v : Fin (L + 1) → Fin (M + 1) :=
            fun k => ⟨(u k).val, lt_of_le_of_lt (hant (Fin.zero_le k)) hlt⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => hant hij⟩,rfl⟩
        · exact fun _ _ => rfl
      · symm
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun v => Fin.cons (Fin.last (M + 1)) v) ?_ ?_ ?_ ?_
        · intro v hv
          have hant : Antitone v := (Finset.mem_filter.mp hv).2
          simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          refine ⟨?_,by simp⟩
          intro i j hij
          cases i using Fin.cases
          · rw [Fin.cons_zero]; exact Fin.le_last _
          cases j using Fin.cases
          · simp [Fin.le_iff_val_le_val] at hij
          simp only [Fin.cons_succ]
          exact hant (Fin.succ_le_succ_iff.mp hij)
        · intro v₁ _ v₂ _ heq
          funext k
          have hk := congr_fun heq k.succ
          simpa only [Fin.cons_succ] using hk
        · intro u hu
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨huS, hnotlt⟩
          have hant : Antitone u := (Finset.mem_filter.mp huS).2
          have hu0 : u 0 = Fin.last (M + 1) := Fin.ext (by simp;omega)
          refine ⟨fun k => u k.succ, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun i j hij => hant (Fin.succ_le_succ_iff.mpr hij)⟩, ?_⟩
          rw [← hu0]
          exact Fin.cons_self_tail u
        · intro v _
          rw [Polynomial.monomial_mul_monomial, Fin.sum_univ_succ, Fin.prod_univ_succ]
          simp [partWeight]
