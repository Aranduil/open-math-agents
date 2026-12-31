import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1

-- Credit: @ordinarybob
-- Credit: @bigdegenenergy
-- Credit: @sashaMSU for the discrete radial packing proof.
-- Take radial copies spaced δ apart between radii 1 and 2. A grid cell
-- of side δ/2 admits at most one copy, even across different radii.

open OMA.S_mo_379489

private lemma grid {δ a : ℝ} (hd : 0 < δ) (ha : δ ≤ a) :
    ∃ (m : ℕ) (g : ℝ → ℕ), (m : ℝ)*δ ≤ 9*a ∧
      (∀ x, |x| ≤ 2*a → g x < m) ∧
      ∀ x y, |x| ≤ 2*a → |y| ≤ 2*a → g x = g y → (x-y)^2 ≤ (δ/2)^2 := by
  let f (x : ℝ) := 2*(x+2*a)/δ
  have pos := hd.trans_le ha
  have hf (x : ℝ) (hx : |x| ≤ 2*a) : 0 ≤ f x := by
    exact div_nonneg (by linarith [(abs_le.mp hx).1]) hd.le
  refine ⟨⌊8*a/δ⌋₊+1, fun x => ⌊f x⌋₊, ?_, ?_, ?_⟩
  · push_cast
    linarith [(le_div_iff₀ hd).mp (Nat.floor_le (show 0 ≤ 8*a/δ by positivity))]
  · intro x hx
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hd.le)
  · intro x y hx hy he
    have H (z w : ℝ) (hw : |w| ≤ 2*a) (h : ⌊f z⌋₊ = ⌊f w⌋₊) : z-w ≤ δ/2 := by
      have l := Nat.lt_floor_add_one (f z)
      rw [h] at l
      have m := l.trans_le (add_le_add_left (Nat.floor_le (hf w hw)) 1)
      unfold f at m
      field_simp at m
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr (H x y hy he)) (sub_nonneg.mpr (H y x hx he.symm))]

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1.H1 := by
  classical
  intro δ hd _ Ω c sep U x₀ a b d ha hb hd' R sub h
  rcases R.eq_empty_or_nonempty with hR | ⟨ω,hω⟩
  · rw [hR, Finset.card_empty,Nat.cast_zero]; positivity
  let box := {z : Space 3 | z 0 ∈ Set.Icc 0 a ∧ z 1 ∈ Set.Icc 0 b ∧ z 2 ∈ Set.Icc 0 d}
  have diff (w : R) (u : Space 3) (hu : ‖u‖ ≤ δ ∨ u = w.val.val) :
      ∃ x ∈ box, ∃ y ∈ box, U.symm u = x-y := by
    obtain ⟨y,hy,ey⟩ := h _ w.property (show ∃ t ∈ Set.Icc (0:ℝ) 1,
        dist (c w) (c w + t • w.val.val) ≤ δ from
        ⟨0,by simp,by simpa using hd.le⟩)
    have mem : ∃ t ∈ Set.Icc (0:ℝ) 1, dist (c w + u) (c w + t • w.val.val) ≤ δ := by
      rcases hu with hu | rfl
      · exact ⟨0,by simp,by simpa [dist_eq_norm] using hu⟩
      · exact ⟨1,by simp,by simpa using hd.le⟩
    obtain ⟨x,hx,ex⟩ := h _ w.property mem
    refine ⟨x,hx,y,hy,?_⟩
    apply U.injective
    rw [U.apply_symm_apply,map_sub]
    change U x + x₀ = c w + u at ex
    change U y + x₀ = c w at ey
    rw [← ey, add_right_comm] at ex
    rw [add_right_cancel ex,add_sub_cancel_left]
  have width (i : Fin 3) : ∃ x ∈ box, ∃ y ∈ box, δ = x i - y i := by
    obtain ⟨x,hx,y,hy,e⟩ := diff ⟨ω,hω⟩ (U (EuclideanSpace.single i δ))
      (Or.inl (by simp [Real.norm_eq_abs,abs_of_pos hd]))
    rw [U.symm_apply_apply] at e
    exact ⟨x,hx,y,hy,by simpa using congrArg (fun z : Space 3 => z i) e⟩
  obtain ⟨x,xx,y,yy,e⟩ := width 0
  obtain ⟨m,f,mh,fm,fc⟩ := grid hd (show δ ≤ a by linarith [xx.1.2, yy.1.1])
  obtain ⟨x,xx,y,yy,e⟩ := width 1
  obtain ⟨n,g,nh,gn,gc⟩ := grid hd (show δ ≤ b by linarith [xx.2.1.2, yy.2.1.1])
  obtain ⟨x,xx,y,yy,e⟩ := width 2
  obtain ⟨l,j,lh,jl,jc⟩ := grid hd (show δ ≤ d by linarith [xx.2.2.2, yy.2.2.1])
  let q := ⌊1/δ⌋₊+1
  let ρ (i : Fin q) := 1 + (i.val:ℝ)*δ
  have hr (i : Fin q) : 1 ≤ ρ i ∧ ρ i ≤ 2 := by
    have hi : (i.val : ℝ) ≤ 1/δ :=
      (Nat.cast_le.mpr (show i.val ≤ ⌊1/δ⌋₊ from Nat.le_of_lt_succ i.isLt)).trans
        (Nat.floor_le (by positivity))
    unfold ρ
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · linarith [(le_div_iff₀ hd).mp hi]
  let P (z : R × Fin q) := ρ z.2 • U.symm z.1.val.val
  have hp (z : R × Fin q) : ‖P z‖ = ρ z.2 := by
    have hu : ‖z.1.val.val‖ = 1 := by simp
    simp [P,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hr z.2).1),hu]
  have bounds (z : R × Fin q) : |P z 0| ≤ 2*a ∧ |P z 1| ≤ 2*b ∧ |P z 2| ≤ 2*d := by
    obtain ⟨x,hx,y,hy,e⟩ := diff z.1 _ (Or.inr rfl)
    have H (i : Fin 3) (v : ℝ) (X : x i ∈ Set.Icc 0 v) (Y : y i ∈ Set.Icc 0 v) :
        |P z i| ≤ 2*v := by
      simp only [P,e,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,abs_mul,
        abs_of_nonneg (zero_le_one.trans (hr z.2).1)]
      exact mul_le_mul (hr z.2).2 (abs_le.mpr (by constructor <;>
        linarith [X.1,X.2,Y.1,Y.2])) (abs_nonneg _) (by norm_num)
    exact ⟨H _ _ hx.1 hy.1,H _ _ hx.2.1 hy.2.1,H _ _ hx.2.2 hy.2.2⟩
  let F : (R × Fin q) → Fin m × Fin n × Fin l := fun z =>
    (⟨f (P z 0),fm _ (bounds z).1⟩,⟨g (P z 1),gn _ (bounds z).2.1⟩,
      ⟨j (P z 2),jl _ (bounds z).2.2⟩)
  have inj : Function.Injective F := by
    intro z w he
    have low : ‖P z-P w‖ < δ := by
      have A := fc _ _ (bounds z).1 (bounds w).1
        (congrArg (fun x : Fin m × Fin n × Fin l => x.1.val) he)
      have B := gc _ _ (bounds z).2.1 (bounds w).2.1
        (congrArg (fun x : Fin m × Fin n × Fin l => x.2.1.val) he)
      have C := jc _ _ (bounds z).2.2 (bounds w).2.2
        (congrArg (fun x : Fin m × Fin n × Fin l => x.2.2.val) he)
      have H := EuclideanSpace.norm_sq_eq (P z-P w)
      rw [Fin.sum_univ_three] at H
      simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs] at H
      nlinarith only [H,A,B,C,hd,sq_pos_of_pos hd]
    have eq : z.2 = w.2 := by
      have t := (abs_norm_sub_norm_le (P z) (P w)).trans_lt low
      rw [hp,hp,abs_lt] at t
      apply Fin.ext
      unfold ρ at t
      rcases lt_trichotomy z.2.val w.2.val with r|r|r
      · have hl : (z.2.val : ℝ)+1 ≤ w.2.val := by exact_mod_cast r
        linarith only [t.1,mul_le_mul_of_nonneg_right hl hd.le]
      · exact r
      · have hl : (w.2.val : ℝ)+1 ≤ z.2.val := by exact_mod_cast r
        linarith only [t.2,mul_le_mul_of_nonneg_right hl hd.le]
    refine Prod.ext ?_ eq
    apply Subtype.ext
    by_contra ne
    have D := sep _ (sub z.1.property) _ (sub w.1.property) ne
    rw [dist_eq_norm] at D
    unfold P at low
    rw [eq,← smul_sub,← map_sub,norm_smul,U.symm.norm_map,Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (hr w.2).1)] at low
    exact low.not_ge (D.trans (le_mul_of_one_le_left (norm_nonneg _) (hr w.2).1))
  have hcard := Fintype.card_le_of_injective F inj
  simp at hcard
  have hc : (R.card:ℝ)*q ≤ (m:ℝ)*(n*l) := by exact_mod_cast hcard
  have hq : 1 ≤ (q:ℝ)*δ := by
    unfold q
    push_cast
    exact ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (1/δ))).le
  apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
  have g1 := mul_le_mul_of_nonneg_left hq (show 0 ≤ (R.card:ℝ)*δ^2 by positivity)
  have g2 := mul_le_mul_of_nonneg_right hc (show 0 ≤ δ^3 by positivity)
  have g3 := mul_le_mul mh (mul_le_mul nh lh (by positivity) (by positivity))
    (by positivity) (by positivity)
  linarith only [g1,g2,g3,show 0 ≤ a*b*d by positivity]
