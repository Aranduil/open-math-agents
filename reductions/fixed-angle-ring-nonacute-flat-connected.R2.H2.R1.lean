import OMAReductions.R_fixed_angle_ring_nonacute_flat_connected_R2

/- For the large-ring step of @EHRobinson, discard all adjacent-edge
collision tests throughout the motion and normalize the largest length. -/
namespace OMA.R_fixed_angle_ring_nonacute_flat_connected_R2_H2_R1
open OMA.S_fixed_angle_ring_nonacute_flat_connected

/-- Equilateral case. -/
def H1 : Prop :=
  ∀ (m : ℕ) (l a : Fin m → ℝ) (hm : 8 ≤ m),
    (∀ i, Real.pi / 2 ≤ a i ∧ a i ≤ Real.pi) →
    (∀ i, l i = 1) →
    let space : Set (Fin m → E3) := {v |
      (∀ i, dist (v i) (v (finRotate m i)) = l i) ∧
      (∀ i, EuclideanGeometry.angle (v ((finRotate m).symm i)) (v i) (v (finRotate m i)) = a i) ∧
      ∀ i j, i ≠ j → finRotate m i ≠ j → finRotate m j ≠ i → Disjoint (edge v i) (edge v j)}
    ∀ v w, v ∈ space → w ∈ space → IsFlat v → IsFlat w →
      v ⟨0,by omega⟩ = 0 → w ⟨0,by omega⟩ = 0 → JoinedIn space v w

/-- Mixed lengths with maximum one. -/
def H2 : Prop :=
  ∀ (m : ℕ) (l a : Fin m → ℝ) (hm : 8 ≤ m),
    (∀ i, Real.pi / 2 ≤ a i ∧ a i ≤ Real.pi) →
    (∀ i, 0 < l i ∧ l i ≤ 1) → (∃ i, l i = 1) → (∃ i, l i < 1) →
    let space : Set (Fin m → E3) := {v |
      (∀ i, dist (v i) (v (finRotate m i)) = l i) ∧
      (∀ i, EuclideanGeometry.angle (v ((finRotate m).symm i)) (v i) (v (finRotate m i)) = a i) ∧
      ∀ i j, i ≠ j → finRotate m i ≠ j → finRotate m j ≠ i → Disjoint (edge v i) (edge v j)}
    ∀ v w, v ∈ space → w ∈ space → IsFlat v → IsFlat w →
      v ⟨0,by omega⟩ = 0 → w ⟨0,by omega⟩ = 0 → JoinedIn space v w

lemma contact {x y z : E3} (h : 0 < EuclideanGeometry.angle x y z) :
    segment ℝ x y ∩ segment ℝ y z ⊆ {y} := by
  rintro p ⟨hp,hq⟩
  apply Set.mem_singleton_iff.mpr
  by_contra ne
  have ray (u : E3) (hu : p ∈ segment ℝ y u) :
      ∃ t : ℝ, 0 < t ∧ p - y = t • (u - y) := by
    rw [segment_eq_image'] at hu
    obtain ⟨t,ht,e⟩ := hu
    change y + t • (u-y) = p at e
    have nt : t ≠ 0 := by
      intro eq
      apply ne
      simpa [eq] using e.symm
    exact ⟨t,lt_of_le_of_ne ht.1 nt.symm,by rw [← e,add_sub_cancel_left]⟩
  rw [segment_symm] at hp
  obtain ⟨s,hs,es⟩ := ray x hp
  obtain ⟨t,ht,et⟩ := ray z hq
  have hz := InnerProductGeometry.angle_self (sub_ne_zero.mpr ne)
  rw [es,InnerProductGeometry.angle_smul_left_of_pos _ _ hs,← es,et,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ht] at hz
  exact h.ne' hz

variable {m : ℕ} {l : Fin m → ℝ} {a : Fin m → ℝ} {v : Fin m → E3}

lemma transform (hv : v ∈ configurations l a) {r : ℝ} (hr : 0 < r) (b : E3) :
    (fun i => r • v i + b) ∈ configurations (fun e => r * l e) a := by
  let F : E3 →ᵃ[ℝ] E3 := ⟨fun x => r • x + b, r • LinearMap.id, by
    intro x y
    simp [smul_add,add_assoc]⟩
  have inj : Function.Injective F :=
    fun _ _ h => smul_right_injective E3 hr.ne' (add_right_cancel h)
  have ed (e : Fin m) : edge (fun i => r • v i + b) e = F '' edge v e :=
    (image_segment ℝ F (v e) (v (finRotate m e))).symm
  obtain ⟨hlen,hang,htouch,hsep⟩ := hv
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    rw [dist_eq_norm,add_sub_add_right_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr,← dist_eq_norm,hlen]
  · intro e
    rw [← hang e]
    simp only [EuclideanGeometry.angle,vsub_eq_sub,add_sub_add_right_eq_sub,
      ← smul_sub,InnerProductGeometry.angle_smul_smul hr.ne']
  · intro e f hf
    rw [ed,ed,← Set.image_inter inj]
    rintro _ ⟨x,hx,rfl⟩
    exact Set.mem_singleton_iff.mpr (congrArg F (Set.mem_singleton_iff.mp (htouch e f hf hx)))
  · intro e f hf h1 h2
    rw [ed,ed]
    exact Set.disjoint_image_of_injective inj (hsep e f hf h1 h2)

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

theorem main : H1 → H2 → OMA.R_fixed_angle_ring_nonacute_flat_connected_R2.H2 := by
  intro h₁ h₂ m l a _ hm hl ha v w hv hw fv fw
  let o : Fin m := ⟨0,by omega⟩
  obtain ⟨e,_,he⟩ := Finset.exists_max_image Finset.univ l ⟨o,Finset.mem_univ _⟩
  let r := (l e)⁻¹
  have hr : 0 < r := inv_pos.mpr (hl e)
  let L := fun i => r * l i
  have top : L e = 1 := inv_mul_cancel₀ (hl e).ne'
  have bounds (i) : 0 < L i ∧ L i ≤ 1 :=
    ⟨mul_pos hr (hl i),(mul_le_mul_of_nonneg_left (he i (Finset.mem_univ _)) hr.le).trans top.le⟩
  let N := fun (u : Fin m → E3) i => r • u i + -(r • u o)
  let space : Set (Fin m → E3) := {u |
      (∀ i, dist (u i) (u (finRotate m i)) = L i) ∧
      (∀ i, EuclideanGeometry.angle (u ((finRotate m).symm i)) (u i) (u (finRotate m i)) = a i) ∧
      ∀ i j, i ≠ j → finRotate m i ≠ j → finRotate m j ≠ i → Disjoint (edge u i) (edge u j)}
  have full : space ⊆ configurations L a := by
    rintro u ⟨len,ang,sep⟩
    refine ⟨len,ang,?_,sep⟩
    rintro i _ rfl
    have pos := (half_pos Real.pi_pos).trans_le (ha (finRotate m i)).1
    rw [← ang,Equiv.symm_apply_apply] at pos
    exact contact pos
  have normed (u) (hu : u ∈ configurations l a) : N u ∈ space := by
    have hh : N u ∈ configurations L a := transform hu hr _
    exact ⟨hh.1,hh.2.1,hh.2.2.2⟩
  have pv : IsFlat (N v) := flat_transform fv r _
  have pw : IsFlat (N w) := flat_transform fw r _
  have path : JoinedIn space (N v) (N w) := by
    by_cases eq : ∀ i, L i = 1
    · exact h₁ m L a hm ha eq _ _ (normed v hv) (normed w hw) pv pw
        (add_neg_cancel _) (add_neg_cancel _)
    obtain ⟨i,hi⟩ := not_forall.mp eq
    exact h₂ m L a hm ha bounds ⟨e,top⟩ ⟨i,lt_of_le_of_ne (bounds i).2 hi⟩ _ _
      (normed v hv) (normed w hw) pv pw (add_neg_cancel _) (add_neg_cancel _)
  have mid := path.mono full
  let U := fun (u : Fin m → E3) i => r⁻¹ • u i
  have back : JoinedIn (configurations l a) (U (N v)) (U (N w)) := by
    apply (mid.map (f := U) (by unfold U; fun_prop)).mono
    rintro _ ⟨u,hu,rfl⟩
    simpa only [U,L,add_zero,inv_mul_cancel_left₀ hr.ne'] using
      transform hu (inv_pos.mpr hr) 0
  have undo (u : Fin m → E3) : U (N u) = fun i => u i + -(u o) := by
    funext i
    simp only [U,N,smul_add,smul_neg,inv_smul_smul₀ hr.ne']
  rw [undo,undo] at back
  exact (slide hv _).trans (back.trans (slide hw _).symm)

end OMA.R_fixed_angle_ring_nonacute_flat_connected_R2_H2_R1
