import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset Matrix in
theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro Q _ _ hn g zero mono n A L w hLw ⟨u, hu, hone⟩ hdeg
  have hn : 7 ≤ n := hn
  have : NeZero n := ⟨by omega⟩
  let act := fun (v : List (Q → Q)) x => v.foldl (fun y f => f y) x
  have step : ∀ v, (∀ f ∈ v, f ∈ L) → ∀ S T : Finset Q, (∀ x ∈ S, act v x ∈ T) →
      g S ≤ g T + v.length := by
    intro v
    induction v with
    | nil => exact fun _ _ _ h => mono h
    | cons f v ih =>
      intro hv S T h
      rw [List.forall_mem_cons] at hv
      exact ((hLw f hv.1).1 S).trans
        (Nat.add_le_add_right (ih hv.2 _ T (forall_mem_image.2 h)) 1)
  have grow : ∀ S : Finset Q, 0 < #S → #S < n →
      ∃ v, (∀ f ∈ v, f ∈ L) ∧ v.length < n ∧ #S < #{x | act v x ∈ S} := by
    intro S h0 h1
    by_contra! hall
    let c : Q → ℚ := fun y => (if y ∈ S then (n : ℚ) else 0) - #S
    have hc (v) : ∑ x, c (act v x) = n * #{x | act v x ∈ S} - n * #S := by
      simp [c, sum_sub_distrib, sum_ite, mul_comm, n]
    have key : ∀ m v, v.length = m → (∀ f ∈ v, f ∈ L) → #{x | act v x ∈ S} = #S := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro v hm hv
        by_cases hmn : m < n
        · cases v with
          | nil => exact congrArg _ (filter_univ_mem S)
          | cons f v =>
            have hv' := List.forall_mem_cons.1 hv
            have hT := ih v.length (by simp [← hm]) v rfl hv'.2
            have hf (f' : Q → Q) : #{x | act (f' :: v) x ∈ S} =
                ∑ y ∈ {x | act v x ∈ S}, #{x | f' x = y} := by
              rw [sum_card_fiberwise_eq_card_filter]
              exact congrArg _ (filter_congr fun x _ => by simp [act])
            have hle : ∀ f' ∈ L, w f' * #{x | act (f' :: v) x ∈ S} ≤ w f' * #S := fun f' hf' =>
              Nat.mul_le_mul_left _ (hall _ (List.forall_mem_cons.2 ⟨hf', hv'.2⟩) (hm ▸ hmn))
            refine Nat.eq_of_mul_eq_mul_left (hLw f hv'.1).2 ((sum_eq_sum_iff_of_le hle).1 ?_ f hv'.1)
            simp only [hf, mul_sum]
            rw [sum_comm]
            simp [hdeg, hT, ← sum_mul, mul_comm]
        · let e := Fintype.equivFin Q
          let M : Matrix (Fin n) (Fin n) ℚ := of fun j r => c (act (v.drop (m - j)) (e.symm r))
          let W := fun i j : Fin n => v.take (m - i) ++ v.drop (m - j)
          let F : Matrix (Fin n) (Fin n) ℚ := of fun i j => ∑ q, c (act (W i j) q)
          have hd (j : Fin n) : ∑ q, c (act (v.drop (m - j)) q) = 0 :=
            by rw [hc, ih _ (by simp; omega) _ rfl fun f hf => hv f (List.mem_of_mem_drop hf), sub_self]
          obtain ⟨z, hz, hz'⟩ := exists_vecMul_eq_zero_iff.2 (exists_mulVec_eq_zero_iff.1
            ⟨1, one_ne_zero, show M *ᵥ 1 = 0 by
              ext j
              simpa [M, mulVec, dotProduct] using (e.symm.sum_comp _).trans (hd j)⟩)
          have hF : F.det = 0 := exists_mulVec_eq_zero_iff.1 ⟨z, hz, by
            ext i
            simp only [F, W, act, mulVec, dotProduct, of_apply, List.foldl_append, sum_mul]
            rw [sum_comm]
            refine sum_eq_zero fun q _ => ?_
            simpa [M, vecMul, dotProduct, mul_comm] using congrFun hz' (e (act (v.take (m - i)) q))⟩
          rw [det_of_isUpperTriangular] at hF
          · simp only [F, W, of_apply, List.take_append_drop, prod_const] at hF
            have := eq_zero_of_pow_eq_zero hF
            rw [hc, sub_eq_zero] at this
            exact_mod_cast mul_left_cancel₀ (by positivity) this
          · intro i j (hij : j < i)
            simp only [F, W, of_apply]
            rw [hc, ih _ (by simp; omega) _ rfl fun f hf =>
              (List.mem_append.1 hf).elim (fun h => hv f (List.mem_of_mem_take h))
                fun h => hv f (List.mem_of_mem_drop h), sub_self]
    obtain ⟨x₀, -⟩ := card_pos.1 h0
    have hconst x : act u x = act u x₀ :=
      card_le_one.1 hone _ (mem_image_of_mem _ (mem_univ x)) _ (mem_image_of_mem _ (mem_univ x₀))
    have := key _ u rfl hu
    simp only [hconst] at this
    by_cases h : act u x₀ ∈ S <;> simp [h, n] at this h1 <;> omega
  have pair : ∀ v, (∀ f ∈ v, f ∈ L) → ∀ x y, x ≠ y → act v x = act v y →
      ∃ S : Finset Q, 2 ≤ #S ∧ g S ≤ 1 := by
    intro v
    induction v with
    | nil => exact fun _ _ _ h h' => absurd h' h
    | cons f v ih =>
      intro hv x y h h'
      rw [List.forall_mem_cons] at hv
      by_cases hf : f x = f y
      · refine ⟨{x, y}, (card_pair h).ge, ?_⟩
        simpa [hf, (zero _).2] using (hLw f hv.1).1 {x, y}
      · exact ih hv.2 _ _ hf h'
  have climb : ∀ k, k + 2 ≤ n → ∃ S : Finset Q, k + 2 ≤ #S ∧ g S ≤ k * (n - 1) + 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨x, y, h⟩ := Fintype.exists_pair_of_one_lt_card (α := Q) (by omega)
      simpa using pair u hu x y h
        (card_le_one.1 hone _ (mem_image_of_mem _ (mem_univ x)) _ (mem_image_of_mem _ (mem_univ y)))
    | succ k ih =>
      intro hk
      obtain ⟨S, hS, hg⟩ := ih (by omega)
      by_cases h : #S < n
      · obtain ⟨v, hv, hl, hlt⟩ := grow S (by omega) h
        refine ⟨_, ?_, (step v hv {x | act v x ∈ S} S fun x hx => (mem_filter.1 hx).2).trans ?_⟩
        · omega
        · rw [Nat.succ_mul]; omega
      · exact ⟨S, by omega, hg.trans (by gcongr; omega)⟩
  obtain ⟨S, hS, hg⟩ := climb (n - 2) (by omega)
  rw [eq_univ_of_card S (le_antisymm (card_le_univ S) (show n ≤ #S by omega))] at hg
  have := Nat.succ_mul (n - 2) (n - 1)
  rw [show (n - 2).succ = n - 1 by omega, ← sq] at this
  change g univ ≤ (n - 1) ^ 2
  omega
