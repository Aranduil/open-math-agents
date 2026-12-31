import OMAStatements.S_mo_150125_c2

namespace OMA.P_mo_150125_c2
open OMA.S_mo_150125_c2
open scoped Manifold ContDiff

/-- reflection in the horizontal axis -/
noncomputable def rho : Plane ≃ₗᵢ[ℝ] Plane := .piLpCongrRight 2 ![.refl ℝ ℝ, .neg ℝ]

/-- positions on an axis; the punctures are at `pt n (4 * k + 2)` -/
noncomputable def pt (n m : ℕ) : ℝ := (m - 2 * n) / (2 * n)

lemma pt_mono {n : ℕ} (hn : 2 ≤ n) : StrictMono (pt n) := fun x y h => by
  have : (0 : ℝ) < n := by positivity
  unfold pt; gcongr

noncomputable def S (n : ℕ) (i : Fin 2) : Finset Plane :=
  (Finset.range n).image fun k => PiLp.single 2 i (pt n (4 * k + 2))

def disc (S : Finset Plane) : TopologicalSpace.Opens Plane :=
  ⟨Metric.ball 0 1 \ (S : Set Plane), Metric.isOpen_ball.sdiff S.finite_toSet.isClosed⟩

lemma pt_eq {n a b : ℕ} (hn : 2 ≤ n) {i : Fin 2}
    (h : (PiLp.single 2 i (pt n a) : Plane) = PiLp.single 2 i (pt n b)) : a = b :=
  (pt_mono hn).injective (by simpa using congr($h i))

lemma mem_ball_pt {n m : ℕ} (i : Fin 2) (h0 : 0 < m) (h : m < 4 * n) :
    (PiLp.single 2 i (pt n m) : Plane) ∈ Metric.ball 0 1 := by
  have h1 : (0 : ℝ) < m := by exact_mod_cast h0
  have h2 : (m : ℝ) < 4 * n := by exact_mod_cast h
  have h3 : (0 : ℝ) < 2 * n := by linarith
  rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs, pt, abs_div, abs_of_pos h3, div_lt_one h3, abs_lt]
  constructor <;> linarith

lemma punctured {n : ℕ} (hn : 2 ≤ n) (i : Fin 2) : IsPuncturedDisc n (disc (S n i) : Set Plane) := by
  refine ⟨S n i, fun p hp => ?_, ?_, ⟨Homeomorph.refl _⟩⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_range] at hk
    exact mem_ball_pt i (by omega) (by omega)
  · rw [S, Finset.card_image_of_injective, Finset.card_range]
    intro j k h
    have := pt_eq hn h
    omega

lemma fixed (p : Plane) : rho p = p ↔ p 1 = 0 := by
  simp [rho, PiLp.ext_iff, Fin.forall_fin_two, CharZero.neg_eq_self_iff]

lemma image_eq {n : ℕ} (i : Fin 2) : rho '' (disc (S n i) : Set Plane) = disc (S n i) := by
  have inv : ∀ p, rho (rho p) = p := fun p => by ext j; fin_cases j <;> simp [rho]
  have hS : ∀ p ∈ S n i, rho p ∈ S n i := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_range] at hk
    fin_cases i
    · rwa [(fixed _).2 (by simp)]
    · refine Finset.mem_image.2 ⟨n - 1 - k, Finset.mem_range.2 (by omega), ?_⟩
      have : pt n (4 * (n - 1 - k) + 2) = - pt n (4 * k + 2) := by
        rw [show 4 * (n - 1 - k) + 2 = 4 * n - (4 * k + 2) by omega]
        unfold pt; rw [Nat.cast_sub (by omega)]; push_cast; ring
      ext j; fin_cases j <;> simp [rho, this]
  have key : ∀ p ∈ disc (S n i), rho p ∈ disc (S n i) := fun p hp =>
    ⟨by simpa using hp.1, fun h => hp.2 (by simpa [inv] using hS _ h)⟩
  exact (Set.image_subset_iff.2 key).antisymm fun p hp => ⟨rho p, key p hp, inv p⟩

/-- Two points of the axis in `A` on different sides of a puncture cannot be mapped to points of the
axis whose joining segment lies in `B`. -/
lemma no_cross {n : ℕ} (g : disc (S n 1) → disc (S n 0)) (hg : Continuous g)
    (hfix : ∀ b : disc (S n 1), b.1 1 = 0 → (g b).1 1 = 0)
    (b c : disc (S n 1)) (hb : b.1 1 = 0) (hc : c.1 1 = 0) (hsign : 0 ≤ b.1 0 * c.1 0)
    (k : ℕ) (hk : k < n) (h1 : (g b).1 0 < pt n (4 * k + 2)) (h2 : pt n (4 * k + 2) < (g c).1 0) :
    False := by
  have hline : ∀ p ∈ segment ℝ b.1 c.1, p 1 = 0 := by
    rintro p ⟨u, v, -, -, -, rfl⟩
    simp [hb, hc]
  have hseg : segment ℝ b.1 c.1 ⊆ disc (S n 1) := by
    intro p hp
    refine ⟨(convex_ball 0 1).segment_subset b.2.1 c.2.1 hp, fun hS => ?_⟩
    have h0 : p = 0 := by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hS
      have := hline _ hp
      simp at this
      simp [this]
    have key : ∀ q : disc (S n 1), q.1 1 = 0 → q.1 0 ≠ 0 := fun q h1 h2 => q.2.2 (by
      rw [show q.1 = p by rw [h0]; ext i; fin_cases i <;> simp [h1, h2]]; exact hS)
    obtain ⟨u, v, hu, hv, huv, h⟩ := hp
    have e := congr($h 0)
    simp [h0] at e
    have := convex_Ioi (0 : ℝ) (mul_self_pos.2 (key b hb))
      (hsign.lt_of_ne' (mul_ne_zero (key b hb) (key c hc))) hu hv huv
    simp at this
    nlinarith [congrArg (b.1 0 * ·) e]
  have := Subtype.preconnectedSpace (convex_segment (𝕜 := ℝ) b.1 c.1).isPreconnected
  obtain ⟨d, hd⟩ := intermediate_value_univ (X := segment ℝ b.1 c.1) ⟨_, left_mem_segment ℝ _ _⟩
    ⟨_, right_mem_segment ℝ _ _⟩ (f := fun p => (g (Set.inclusion hseg p)).1 0) (by fun_prop)
    ⟨h1.le, h2.le⟩
  exact (g (Set.inclusion hseg d)).2.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, by
    ext i; fin_cases i <;> simp [← hd, hfix (Set.inclusion hseg d) (hline _ d.2)]⟩)

lemma main_aux (n : ℕ) (hn : 2 ≤ n) : ¬ Question n := by
  intro H
  obtain ⟨f, hf⟩ := H (disc (S n 0)) (disc (S n 1)) (punctured hn 0) (punctured hn 1)
  replace hf := hf rho.toIsometryEquiv (image_eq 0) (image_eq 1)
  have hF : ∀ a : disc (S n 0), a.1 1 = 0 → (f a).1 1 = 0 := fun a ha =>
    (fixed _).1 (hf a a ((fixed _).2 ha).symm).symm
  have hG : ∀ b : disc (S n 1), b.1 1 = 0 → (f.symm b).1 1 = 0 := by
    intro b hb
    have hm : rho (f.symm b).1 ∈ disc (S n 0) := (image_eq 0).subset ⟨_, (f.symm b).2, rfl⟩
    have h : f ⟨_, hm⟩ = b := Subtype.ext ((hf (f.symm b) ⟨_, hm⟩ rfl).trans
      (by rw [f.apply_symm_apply]; exact (fixed _).2 hb))
    exact (fixed _).1 (congrArg Subtype.val (f.injective (h.trans (f.apply_symm_apply b).symm)))
  -- three test points on the axis, in different gaps between the punctures
  have ht : ∀ i < 3, (PiLp.single 2 0 (pt n (3 * i + 1)) : Plane) ∈ disc (S n 0) := by
    refine fun i hi => ⟨mem_ball_pt 0 (by omega) (by omega), fun h => ?_⟩
    obtain ⟨k, -, h⟩ := Finset.mem_image.1 h
    have := pt_eq hn h
    omega
  have cross : ∀ i j (hi : i < 3) (hj : j < 3), i < j →
      (f ⟨_, ht i hi⟩).1 0 * (f ⟨_, ht j hj⟩).1 0 < 0 := fun i j hi hj h =>
    lt_of_not_ge fun hs => no_cross f.symm f.symm.continuous hG _ _ (hF _ (by simp)) (hF _ (by simp)) hs
      i (by omega) (by simpa using pt_mono hn (by omega : 3 * i + 1 < 4 * i + 2))
      (by simpa using pt_mono hn (by omega : 4 * i + 2 < 3 * j + 1))
  have n1 := cross 0 1 (by omega) (by omega) (by omega)
  have n2 := cross 1 2 (by omega) (by omega) (by omega)
  have n3 := cross 0 2 (by omega) (by omega) (by omega)
  nlinarith [mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg n1 n2) n3, sq_nonneg
    ((f ⟨_, ht 0 (by omega)⟩).1 0 * (f ⟨_, ht 1 (by omega)⟩).1 0 * (f ⟨_, ht 2 (by omega)⟩).1 0)]

end OMA.P_mo_150125_c2

theorem OMA.solution : type_of% @OMA.S_mo_150125_c2.main :=  by
  exact OMA.P_mo_150125_c2.main_aux
