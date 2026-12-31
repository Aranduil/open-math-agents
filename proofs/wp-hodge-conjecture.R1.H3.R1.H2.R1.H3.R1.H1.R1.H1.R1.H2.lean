import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-!
A cardinal partition of unity extends the coarse vertex tests off the
sample. On product probes the extension preserves local cocycles, since
summing over a missing coordinate contributes exactly one. For atoms over
inadmissible basepoints the product of edge lengths bounds every new
contribution. An exact rational separator would therefore have zero
pairing, a contradiction.
-/

namespace WeakCarrier

variable {E : Type} [MetricSpace E] {X : Set E} {S : Finset E} {δ : ℝ}

lemma partition (cx : IsCompact X) (nx : X.Nonempty) (hd : 0 < δ)
    (cover : ∀ x ∈ X, ∃ y ∈ S, dist x y < δ) :
    ∃ (L : ℝ) (φ : S → E → ℝ), 0 < L ∧
      (∀ x ∈ X, ∑ y, φ y x = 1) ∧
      (∀ y x, φ y x ≠ 0 → dist (y : E) x < 2*δ) ∧
      (∀ y z : S, (y : E) ∈ X → (y = z → φ z y = 1) ∧ (y ≠ z → φ z y = 0)) ∧
      (∀ y, (∀ x ∈ X, |φ y x| ≤ 1) ∧
        ∀ x ∈ X, ∀ z ∈ X, |φ y x - φ y z| ≤ L * dist x z) := by
  classical
  let A (y : S) : Set E := Set.diff (S : Set E) {↑y}
  let d (y : S) (x : E) := if (A y).Nonempty then Metric.infDist x (A y) else δ
  let w (y : S) (x : E) := max 0 (min (2*δ - dist x y) (d y x))
  have lip (y : S) : LipschitzWith 1 (w y) := by
    have l1 : LipschitzWith 1 (fun x : E => 2*δ - dist x y) := by
      apply LipschitzWith.mk_one
      intro x z
      rw [Real.dist_eq,sub_sub_sub_cancel_left]
      exact dist_dist_dist_le_left z x y |>.trans (dist_comm z x).le
    have l2 : LipschitzWith 1 (d y) := by
      by_cases h : (A y).Nonempty
      · simpa only [d,h, if_true] using Metric.lipschitz_infDist_pt (A y)
      · apply LipschitzWith.mk_one
        intro x z
        simp [d,h,dist_nonneg]
    simpa only [max_self, max_eq_right zero_le_one] using
      (LipschitzWith.const 0).max (l1.min l2)
  have nn (y : S) (x : E) : 0 ≤ w y x := le_max_left _ _
  have wz (y : S) (x : E) (h : x ∈ A y) : w y x = 0 := by
    have e : d y x = 0 := by
      simp [d,show (A y).Nonempty from ⟨x,h⟩,Metric.infDist_zero_of_mem h]
    exact le_antisymm (max_le le_rfl ((min_le_right _ _).trans e.le)) (nn y x)
  let D (x : E) := ∑ y, w y x
  have pos (x : E) (hx : x ∈ X) : 0 < D x := by
    have ex : ∃ y : S, dist x y < δ ∧ x ∉ A y := by
      by_cases h : x ∈ S
      · exact ⟨⟨x,h⟩,by simpa using hd,fun bad => bad.2 rfl⟩
      · obtain ⟨z,hz,hxz⟩ := cover x hx
        exact ⟨⟨z,hz⟩,hxz,fun bad => h bad.1⟩
    obtain ⟨y,hy,ay⟩ := ex
    have dy : 0 < d y x := by
      dsimp [d]
      split
      next h =>
        apply (Metric.infDist_pos_iff_notMem_closure h).mp
        have closed : IsClosed (A y) := (S.finite_toSet.subset (fun _ h => h.1)).isClosed
        rwa [closed.closure_eq]
      next => exact hd
    exact Finset.sum_pos' (fun i _ => nn i x)
      ⟨y,Finset.mem_univ _,lt_max_of_lt_right (lt_min (by linarith) dy)⟩
  have cont : Continuous D := continuous_finsetSum _ (fun y _ => (lip y).continuous)
  obtain ⟨x₀,h₀,minD⟩ := cx.exists_isMinOn nx cont.continuousOn
  have p₀ := pos x₀ h₀
  let C : ℝ := Fintype.card S
  let L := (1+C)/D x₀
  let φ (y : S) (x : E) := w y x / D x
  have bound (y : S) (x : E) (hx : x ∈ X) : |φ y x| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (nn y x) (pos x hx).le)]
    exact (div_le_one (pos x hx)).mpr (Finset.single_le_sum
      (f := fun i => w i x) (fun i _ => nn i x) (Finset.mem_univ y))
  refine ⟨L,φ,by unfold L C; positivity,?_,?_,?_,?_⟩
  · intro x hx
    unfold φ
    rw [← Finset.sum_div]
    exact div_self (pos x hx).ne'
  · intro y x h
    rw [dist_comm]
    by_contra! bad
    have e : w y x = 0 := le_antisymm (max_le le_rfl
      ((min_le_left _ _).trans (sub_nonpos.mpr bad))) (nn y x)
    exact h (by simp [φ,e])
  · intro y z hx
    constructor
    · rintro rfl
      have eq : D y = w y y := Finset.sum_eq_single_of_mem y (Finset.mem_univ _)
        (fun i _ hi => wz i y ⟨y.property,fun e => hi (Subtype.ext (Eq.symm e))⟩)
      unfold φ
      rw [← eq,div_self (pos y hx).ne']
    · intro h
      exact div_eq_zero_iff.mpr (Or.inl (wz z y ⟨y.property,fun e => h (Subtype.ext e)⟩))
  · intro y
    refine ⟨bound y,?_⟩
    intro x hx z hz
    have l (i : S) : |w i x - w i z| ≤ dist x z := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (lip i).dist_le_mul x z
    have dl : |D x - D z| ≤ C * dist x z := by
      unfold D
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply (Finset.sum_le_sum (fun i _ => l i)).trans
      simp [C]
    have eq : D x * (φ y x - φ y z) = (w y x - w y z) - φ y z * (D x - D z) := by
      dsimp [φ]
      field_simp [(pos x hx).ne', (pos z hz).ne']
      ring
    unfold L
    rw [div_mul_eq_mul_div, le_div_iff₀ p₀, mul_comm]
    calc
      _ ≤ D x * |φ y x - φ y z| := mul_le_mul_of_nonneg_right (minD hx) (abs_nonneg _)
      _ = _ := by rw [← eq,abs_mul, abs_of_pos (pos x hx)]
      _ ≤ |w y x - w y z| + |φ y z * (D x - D z)| := abs_sub _ _
      _ ≤ dist x z + 1 * (C * dist x z) := by
        rw [abs_mul]
        exact add_le_add (l y) (mul_le_mul (bound y z hz) dl (abs_nonneg _) zero_le_one)
      _ = _ := by ring

lemma marginal {I : Type} [Fintype I] {m : ℕ} (w : Fin (m+1) → I → ℝ)
    (j : Fin (m+1)) (unit : ∑ x, w j x = 1) (g : (Fin m → I) → ℝ) :
    ∑ z : Fin (m+1) → I, (∏ i, w i (z i)) * g (z ∘ j.succAbove) =
    ∑ y : Fin m → I, g y * ∏ i, w (j.succAbove i) (y i) := by
  classical
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => I) j), Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  change ∑ x : I, (∏ i, w i (j.insertNth (α := fun _ => I) x y i)) * g (j.insertNth (α := fun _ => I) x y ∘ j.succAbove) = _
  simp_rw [Fin.insertNth_comp_succAbove]
  conv_lhs =>
    arg 2; ext x; rw [Fin.prod_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,
    ← Finset.sum_mul,unit,one_mul]
  exact mul_comm _ _

variable {j : ℕ} {ε : ℝ}

lemma boundaryReading (φ : S → E → ℝ) (unit : ∀ x ∈ X, ∑ y, φ y x = 1)
    (near : ∀ y x, φ y x ≠ 0 → dist (y : E) x < 2*δ)
    (le : δ ≤ ε/8) (g : (Fin (j+1) → S) → ℝ)
    (closed : ∀ z : Fin (j+2) → S, (∀ i l, dist (z i : E) (z l) < ε) →
      ∑ i : Fin (j+2), (-1 : ℝ)^i.val * g (z ∘ i.succAbove) = 0)
    (t : Fin (j+2) → E) (hx : ∀ i, t i ∈ X)
    (small : ∀ i l, dist (t i) (t l) < ε/2) :
    ∑ y, g y * ∑ i : Fin (j+2), (-1 : ℝ)^i.val *
      ∏ l, φ (y l) (t (i.succAbove l)) = 0 := by
  classical
  let w := fun i y => φ y (t i)
  have eq : ∑ z : Fin (j+2) → S, (∏ i, w i (z i)) *
      ∑ i : Fin (j+2), (-1 : ℝ)^i.val * g (z ∘ i.succAbove) = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    by_cases h : (∏ i, w i (z i)) = 0
    · rw [h,zero_mul]
    have hn (i) : dist (z i : E) (t i) < 2*δ :=
      near _ _ ((Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ _))
    rw [closed z (fun i l => by
      have d := dist_triangle (z i : E) (t i) (z l)
      have e := dist_triangle (t i) (t l) (z l : E)
      rw [dist_comm (t l) (z l : E)] at e
      linarith [hn i,hn l,small i l]),mul_zero]
  rw [← eq]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin (j+2) → S))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := marginal w i (unit _ (hx i)) g
  calc
    _ = (-1 : ℝ)^i.val * ∑ y, g y * ∏ l, w (i.succAbove l) (y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [← h,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [MetricSpace E] in
lemma cardinalReading (φ : S → E → ℝ) (sub : ∀ y ∈ S, y ∈ X)
    (card : ∀ y z : S, (y : E) ∈ X → (y = z → φ z y = 1) ∧ (y ≠ z → φ z y = 0))
    (v : (Fin (j+1) → E) →₀ ℚ) (hv : ∀ z ∈ v.support, ∀ i, z i ∈ S)
    (f : ((Fin (j+1) → E) →₀ ℚ) →ₗ[ℚ] ℚ) :
    ∑ y : Fin (j+1) → S, (f (Finsupp.single (fun i => (y i : E)) 1) : ℝ) *
      (∑ z ∈ v.support, (v z : ℝ) * ∏ i, φ (y i) (z i)) = (f v : ℝ) := by
  classical
  have e : ∑ z ∈ v.support, v z • Finsupp.single z (1 : ℚ) = v := by
    simp only [Finsupp.smul_single_one]
    exact Finsupp.sum_single v
  conv_rhs => rw [← e,map_sum,Rat.cast_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  let y : Fin (j+1) → S := fun i => ⟨z i,hv z hz i⟩
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) (by
    intro b _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have ez : φ (b i) (z i) = 0 := (card (y i) (b i) (sub _ (hv z hz i))).2 (Ne.symm hi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) ez,mul_zero,mul_zero])]
  have one (i) : φ (y i) (z i) = 1 := (card (y i) (y i) (sub _ (hv z hz i))).1 rfl
  rw [Finset.prod_eq_one (fun i _ => one i),mul_one,map_smul,smul_eq_mul,Rat.cast_mul]
  exact mul_comm _ _

lemma leakage {L ζ : ℝ} (lp : 0 < L)
    (f : Fin (j+1) → E → ℝ) (test : ∀ i, (∀ y ∈ X, |f i y| ≤ 1) ∧
       ∀ y ∈ X, ∀ z ∈ X, |f i y - f i z| ≤ L * dist y z)
    {N : ℕ} (a : Fin N → ℝ) (x : Fin N → Fin (j+1) → E)
    (bad : Finset (Fin N)) (hx : ∀ r i, x r i ∈ X)
    (off : ∀ r, r ∉ bad → f 0 (x r 0) = 0)
    (mass : (∑ r ∈ bad, |a r| * ∏ i : Fin j, dist (x r i.succ) (x r 0)) < ζ) :
    |∑ r, a r * f 0 (x r 0) * ∏ i : Fin j,
      (f i.succ (x r i.succ) - f i.succ (x r 0))| ≤ ζ * L^j := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ bad) (by
    intro r _ h
    rw [off r h,mul_zero,zero_mul])]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right mass.le (pow_nonneg lp.le j))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  have b : |a r * f 0 (x r 0)| ≤ |a r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((test 0).1 _ (hx r 0))
  rw [abs_mul,Finset.abs_prod,mul_assoc]
  have p := Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _)
    (fun i _ => (test (i : Fin j).succ).2 _ (hx r i.succ) _ (hx r 0))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm] at p
  exact mul_le_mul b p (Finset.prod_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)

end WeakCarrier

open WeakCarrier

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  classical
  intro E metric j X cx ε δ hd le v good approx S sub net vertices D
  by_contra fail
  obtain ⟨f,hv,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem fail inferInstance
  have nx : X.Nonempty := by
    have h : v ≠ 0 := by
      rintro rfl
      exact hv (map_zero _)
    obtain ⟨z,hz⟩ := Finsupp.support_nonempty_iff.mpr h
    exact ⟨z 0,sub _ (vertices z hz 0)⟩
  obtain ⟨L,φ,lp,unit,near,card,test⟩ := partition cx nx hd net
  let g : (Fin (j+1) → S) → ℝ :=
    fun y => (f (Finsupp.single (fun i => (y i : E)) 1) : ℝ)
  have closed (z : Fin (j+2) → S) (small : ∀ i l, dist (z i : E) (z l) < ε) :
      ∑ i : Fin (j+2), (-1 : ℝ)^i.val * g (z ∘ i.succAbove) = 0 := by
    let t := fun i => (z i : E)
    have h : f (D t) = 0 := by
      rw [← Submodule.mem_bot (R := ℚ), ← hf]
      exact ⟨D t, Submodule.subset_span (Or.inl ⟨t,⟨fun i => (z i).property,small⟩,rfl⟩),rfl⟩
    unfold D at h
    rw [map_sum] at h
    simp only [map_smul,smul_eq_mul] at h
    have hh := congrArg (fun r : ℚ => (r : ℝ)) h
    push_cast at hh
    exact hh
  have blocked (y : Fin (j+1) → S) (hg : g y ≠ 0) : ¬ good (y 0) := by
    intro h
    apply hg
    have e : f (Finsupp.single (fun i => (y i : E)) 1) = 0 := by
      rw [← Submodule.mem_bot (R := ℚ), ← hf]
      exact ⟨_,Submodule.subset_span (Or.inr
        ⟨fun i => (y i : E),⟨(y 0).property,h⟩,rfl⟩),rfl⟩
    unfold g
    rw [e, Rat.cast_zero]
  let C := (∑ y, |g y|) * (1 + L^j)
  have cn : 0 ≤ C := by unfold C; positivity
  have nz : 0 < |(f v : ℝ)| := abs_pos.mpr (by exact_mod_cast hv)
  let ζ := |(f v : ℝ)| / (C+1)
  have zp : 0 < ζ := div_pos nz (by linarith)
  let G := Finset.univ.image (fun y : Fin (j+1) → S => fun i => φ (y i))
  obtain ⟨N,a,x,bad,M,b,t,hx,base,mass,ht,weak⟩ := approx L lp G ζ zp
  let R := fun y : Fin (j+1) → S =>
    ∑ z ∈ v.support, (v z : ℝ) * ∏ i, φ (y i) (z i)
  let B := fun (y : Fin (j+1) → S) (r : Fin M) =>
    ∑ i : Fin (j+2), (-1 : ℝ)^i.val * ∏ l, φ (y l) (t r (i.succAbove l))
  have zero : (∑ y, g y * ∑ r, b r * B y r) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp_rw [mul_left_comm (g _) (b r), ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (boundaryReading φ unit near le g closed _ (ht r).1 (ht r).2)
  have bound (y : Fin (j+1) → S) (hg : g y ≠ 0) :
      |R y - ∑ r, b r * B y r| ≤ (1 + L^j) * ζ := by
    let F := fun i => φ (y i)
    have ok := fun i => test (y i)
    have off (r) (hr : r ∉ bad) : F 0 (x r 0) = 0 := by
      by_contra ne
      exact blocked y hg (base r hr (y 0) (sub _ (y 0).property) (near _ _ ne))
    have h := leakage lp F ok a x bad hx off mass
    have e := weak F (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩) ok
    let A := ∑ r, a r * F 0 (x r 0) * ∏ i : Fin j,
      (F i.succ (x r i.succ) - F i.succ (x r 0))
    have ha : |A| ≤ ζ * L^j := h
    have he : |(R y - ∑ r, b r * B y r) - A| < ζ := e
    linarith [abs_sub_abs_le_abs_sub (R y - ∑ r, b r * B y r) A]
  have total : |(f v : ℝ)| ≤ C * ζ := by
    have read : (∑ y, g y * R y) = (f v : ℝ) := cardinalReading φ sub card v vertices f
    rw [← read,← sub_zero (∑ y, g y * R y),← zero,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    unfold C
    rw [mul_assoc,Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← mul_sub,abs_mul]
    by_cases hg : g y = 0
    · simp [hg]
    · exact mul_le_mul_of_nonneg_left (bound y hg) (abs_nonneg _)
  have he : ζ * (C+1) = |(f v : ℝ)| := div_mul_cancel₀ _ (by linarith)
  nlinarith
