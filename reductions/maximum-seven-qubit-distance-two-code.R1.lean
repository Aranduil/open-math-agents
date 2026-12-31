import OMAStatements.S_maximum_seven_qubit_distance_two_code

-- Reduction maximum-seven-qubit-distance-two-code.R1
-- Credit: @thatoneguy006
-- Source: https://openquantumproblems.com/p/A49

namespace OMA.R_maximum_seven_qubit_distance_two_code_R1

open OMA.S_maximum_seven_qubit_distance_two_code

/-- Approximate feasibility at any requested accuracy. Use the trace to remove
the freedom to choose a different scalar at each accuracy. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : CodeOp,
    P.conjTranspose = P ∧ P * P = P ∧ P.trace = 25 ∧
    ∀ j : Fin 7, ∀ A : QubitOp, (A = pauliX ∨ A = pauliY ∨ A = pauliZ) →
      ∀ u v : Bits, ‖(P * atSite j A * P) u v -
        ((P * atSite j A * P).trace / 25) * P u v‖ ≤ ε

/-- Compactness at fixed trace, with no error-detection equations. -/
def H2 : Prop :=
  IsCompact {P : CodeOp | P.conjTranspose = P ∧ P * P = P ∧ P.trace = 25}

/-- Dimension of the image of an idempotent from its trace. -/
def H3 : Prop :=
  ∀ P : CodeOp, P * P = P → P.trace = 25 → P.rank = 25

theorem main : H1 → H2 → H3 → type_of% @OMA.S_maximum_seven_qubit_distance_two_code.main := by
  intro approx compact dim
  let K := {P : CodeOp | P.conjTranspose = P ∧ P * P = P ∧ P.trace = 25}
  change IsCompact K at compact
  let E := {ε : ℝ // 0 < ε}
  letI : Nonempty E := ⟨⟨1, by norm_num⟩⟩
  let F : E → Set CodeOp := fun ε => {P | P ∈ K ∧
    ∀ j : Fin 7, ∀ A : QubitOp, (A = pauliX ∨ A = pauliY ∨ A = pauliZ) →
      ∀ u v : Bits, ‖(P * atSite j A * P) u v -
        ((P * atSite j A * P).trace / 25) * P u v‖ ≤ ε.val}
  have dir : Directed (· ⊇ ·) F := by
    intro a b
    refine ⟨⟨min a.val b.val, lt_min a.property b.property⟩, ?_, ?_⟩
    · exact fun P h => ⟨h.1, fun j A hA u v => (h.2 j A hA u v).trans (min_le_left _ _)⟩
    · exact fun P h => ⟨h.1, fun j A hA u v => (h.2 j A hA u v).trans (min_le_right _ _)⟩
  have ne : ∀ e, (F e).Nonempty := by
    intro e
    obtain ⟨P, hp, hq, ht, h⟩ := approx e.val e.property
    exact ⟨P, ⟨hp, hq, ht⟩, h⟩
  have closed : ∀ e, IsClosed (F e) := by
    intro e
    unfold F
    rw [Set.setOf_and]
    apply compact.isClosed.inter
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun j => isClosed_iInter fun A => isClosed_iInter fun _ =>
      isClosed_iInter fun u => isClosed_iInter fun v => isClosed_le ?_ continuous_const
    fun_prop
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
    dir ne (fun e => compact.of_isClosed_subset (closed e) (fun _ h => h.1)) closed
  have h := Set.mem_iInter.mp hP
  obtain ⟨hp, hq, ht⟩ := (h ⟨1, by norm_num⟩).1
  refine ⟨P, hp, hq, dim P hq ht, ?_⟩
  intro j A hA
  refine ⟨(P * atSite j A * P).trace / 25, ?_⟩
  ext u v
  rw [Matrix.smul_apply, smul_eq_mul]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  exact le_of_forall_pos_le_add fun ε hε => by
    rw [zero_add]
    exact (h ⟨ε, hε⟩).2 j A hA u v

end OMA.R_maximum_seven_qubit_distance_two_code_R1
