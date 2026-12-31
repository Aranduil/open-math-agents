import OMAReductions.R_fixed_angle_chain_flat_state_connected_R2

/- Normalize the first edge by a common change of units. Only translations
are used as actual motions at the two ends of the pulled-back path. -/
namespace OMA.R_fixed_angle_chain_flat_state_connected_R2_H2_R1
open OMA.S_fixed_angle_chain_flat_state_connected

/-- Unit first edge, both initial vertices at the origin, no straight joint. -/
def H1 : Prop :=
  ∀ (m : ℕ) (l : Fin m → ℝ) (a : ℕ → ℝ) (hm : 6 ≤ m), (∀ e, 0 < l e) →
    l ⟨0, by omega⟩ = 1 →
    (∀ i, i + 1 < m → 0 < a i ∧ a i ≤ Real.pi) →
    (∀ i, i + 1 < m → a i < Real.pi) →
    ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
      v 0 = 0 → w 0 = 0 → JoinedIn (configurations l a) v w

/-- Same normalization with at least one straight joint. -/
def H2 : Prop :=
  ∀ (m : ℕ) (l : Fin m → ℝ) (a : ℕ → ℝ) (hm : 6 ≤ m), (∀ e, 0 < l e) →
    l ⟨0, by omega⟩ = 1 →
    (∀ i, i + 1 < m → 0 < a i ∧ a i ≤ Real.pi) →
    (∃ i, i + 1 < m ∧ a i = Real.pi) →
    ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
      v 0 = 0 → w 0 = 0 → JoinedIn (configurations l a) v w

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v : Fin (m+1) → E3}

lemma transform (hv : v ∈ configurations l a) {r : ℝ} (hr : 0 < r) (b : E3) :
    (fun i => r • v i + b) ∈ configurations (fun e => r * l e) a := by
  let F : E3 →ᵃ[ℝ] E3 := ⟨fun x => r • x + b, r • LinearMap.id, by
    intro x y
    simp [smul_add,add_assoc]⟩
  have inj : Function.Injective F :=
    fun _ _ h => smul_right_injective E3 hr.ne' (add_right_cancel h)
  have ed (e : Fin m) : edge (fun i => r • v i + b) e = F '' edge v e :=
    (image_segment ℝ F (v e.castSucc) (v e.succ)).symm
  obtain ⟨hlen,hang,htouch,hsep⟩ := hv
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    rw [dist_eq_norm,add_sub_add_right_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr,← dist_eq_norm,hlen]
  · intro e f hf
    rw [← hang e f hf]
    simp only [EuclideanGeometry.angle,vsub_eq_sub,add_sub_add_right_eq_sub,
      ← smul_sub,InnerProductGeometry.angle_smul_smul hr.ne']
  · intro e f hf
    rw [ed,ed,← Set.image_inter inj]
    rintro _ ⟨x,hx,rfl⟩
    exact Set.mem_singleton_iff.mpr (congrArg F (Set.mem_singleton_iff.mp (htouch e f hf hx)))
  · intro e f hf
    rw [ed,ed]
    exact Set.disjoint_image_of_injective inj (hsep e f hf)

lemma flat_transform (hv : IsFlat v) (r : ℝ) (b : E3) :
    IsFlat (fun i => r • v i + b) := by
  have sub : vectorSpan ℝ (Set.range fun i => r • v i + b) ≤ vectorSpan ℝ (Set.range v) := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    change r • v i + b - (r • v j + b) ∈ vectorSpan ℝ (Set.range v)
    rw [add_sub_add_right_eq_sub,← smul_sub]
    exact Submodule.smul_mem _ r (vsub_mem_vectorSpan ℝ (Set.mem_range_self i)
      (Set.mem_range_self j))
  exact (Submodule.finrank_mono sub).trans hv

lemma slide (hv : v ∈ configurations l a) (b : E3) :
    JoinedIn (configurations l a) v (fun i => v i + b) := by
  refine JoinedIn.ofLine (f := fun t i => v i + t • b)
    (by fun_prop) (by simp) (by simp) ?_
  rintro _ ⟨t,_,rfl⟩
  simpa only [one_smul,one_mul] using transform hv zero_lt_one (t • b)

theorem main : H1 → H2 → OMA.R_fixed_angle_chain_flat_state_connected_R2.H2 := by
  intro h₁ h₂ m l a hm hl ha v w hv hw fv fw
  let e : Fin m := ⟨0,by omega⟩
  let r := (l e)⁻¹
  have hr : 0 < r := inv_pos.mpr (hl e)
  let L := fun i => r * l i
  have hp : ∀ i, 0 < L i := fun i => mul_pos hr (hl i)
  have he : L e = 1 := inv_mul_cancel₀ (hl e).ne'
  let N := fun (u : Fin (m+1) → E3) i => r • u i + -(r • u 0)
  have mid : JoinedIn (configurations L a) (N v) (N w) := by
    have nv : N v ∈ configurations L a := transform hv hr _
    have nw : N w ∈ configurations L a := transform hw hr _
    have pv : IsFlat (N v) := flat_transform fv r _
    have pw : IsFlat (N w) := flat_transform fw r _
    by_cases hs : ∀ i, i+1 < m → a i < Real.pi
    · exact h₁ m L a hm hp he ha hs _ _ nv nw pv pw (add_neg_cancel _) (add_neg_cancel _)
    push Not at hs
    obtain ⟨i,hi,hge⟩ := hs
    exact h₂ m L a hm hp he ha ⟨i,hi,le_antisymm (ha i hi).2 hge⟩ _ _ nv nw pv pw
      (add_neg_cancel _) (add_neg_cancel _)
  let U := fun (u : Fin (m+1) → E3) i => r⁻¹ • u i
  have back : JoinedIn (configurations l a) (U (N v)) (U (N w)) := by
    apply (mid.map (f := U) (by unfold U; fun_prop)).mono
    rintro _ ⟨u,hu,rfl⟩
    simpa only [U,L,add_zero,inv_mul_cancel_left₀ hr.ne'] using
      transform hu (inv_pos.mpr hr) 0
  have undo (u : Fin (m+1) → E3) : U (N u) = fun i => u i + -(u 0) := by
    funext i
    simp only [U,N,smul_add,smul_neg,inv_smul_smul₀ hr.ne']
  rw [undo,undo] at back
  exact (slide hv _).trans (back.trans (slide hw _).symm)

end OMA.R_fixed_angle_chain_flat_state_connected_R2_H2_R1
