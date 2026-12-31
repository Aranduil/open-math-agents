import OMAReductions.R_mo_161287_R3

-- Credit: @benfavre
-- Two explicit straight-line drawings. The planar quarter uses the circulant
-- C8(1,2) on eight vertices, drawn as an inner square of even positions with
-- the odd positions on outward spikes; it is K4-free with independence number
-- two. The matchstick third uses the unit equilateral triangle. Orientation
-- determinants separate the open segments in both cases.

namespace Circulant161287
open OMA.S_mo_161287 Set

private def step (a b : Fin 8) : ℕ := (b.val + 8 - a.val) % 8
private def edge (a b : Fin 8) : Bool :=
  step a b == 1 || step a b == 7 || step a b == 2 || step a b == 6

private def G : SimpleGraph (Fin 8) where
  Adj a b := edge a b = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

private instance (a b : Fin 8) : Decidable (G.Adj a b) := inferInstanceAs (Decidable (edge a b = true))

private def xs : Array ℤ := #[10, 15, 0, -15, -10, -15, 0, 15]
private def ys : Array ℤ := #[0, 15, 10, 15, 0, -15, -10, -15]
private def x (v : Fin 8) : ℤ := xs[v.val]!
private def y (v : Fin 8) : ℤ := ys[v.val]!
private def det (a b c : Fin 8) : ℤ := (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)
private def good (a b : ℤ) : Prop := (0 ≤ a ∧ 0 < b) ∨ (0 < a ∧ 0 ≤ b) ∨
  (a ≤ 0 ∧ b < 0) ∨ (a < 0 ∧ b ≤ 0)
private instance (a b : ℤ) : Decidable (good a b) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem separate : ∀ a b : Fin 8, edge a b = true → ∀ c d : Fin 8,
    edge c d = true → s(a,b) ≠ s(c,d) →
    good (det a b c) (det a b d) ∨ good (det c d a) (det c d b) := by decide +kernel

private theorem general_position : ∀ a b v : Fin 8, edge a b = true →
    v ≠ a → v ≠ b → det a b v ≠ 0 := by decide +kernel

private theorem pt_unique : ∀ a b : Fin 8, x a = x b → y a = y b → a = b := by decide +kernel

private noncomputable def point (v : Fin 8) : Plane := WithLp.toLp 2 ![(x v : ℝ), (y v : ℝ)]
private noncomputable def orient (a b : Fin 8) (z : Plane) : ℝ :=
  ((x b : ℝ) - x a) * (z 1 - y a) - ((y b : ℝ) - y a) * (z 0 - x a)

private theorem on_point (a b c : Fin 8) : orient a b (point c) = det a b c := by
  unfold orient point det; push_cast; rfl

private theorem on_segment (a b : Fin 8) (p q : Plane) (t : ℝ) :
    orient a b ((1-t) • p + t • q) = (1-t) * orient a b p + t * orient a b q := by
  unfold orient
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem zero_edge (a b : Fin 8) {z : Plane}
    (h : z ∈ segment ℝ (point a) (point b)) : orient a b z = 0 := by
  rw [segment_eq_image] at h
  obtain ⟨t,_,rfl⟩ := h
  rw [on_segment, on_point, on_point]
  simp [det, mul_comm]

private theorem strict_edge (a b c d : Fin 8) {z : Plane}
    (g : good (det a b c) (det a b d)) (h : z ∈ openSegment ℝ (point c) (point d)) :
    orient a b z ≠ 0 := by
  rw [openSegment_eq_image] at h
  obtain ⟨t,⟨ht,lo⟩,rfl⟩ := h
  rw [on_segment, on_point, on_point]
  have ht' : 0 < 1-t := by linarith
  rcases g with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg ht'.le (by exact_mod_cast u))
      (mul_pos ht (by exact_mod_cast v)))
  · exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ht' (by exact_mod_cast u))
      (mul_nonneg ht.le (by exact_mod_cast v)))
  · exact ne_of_lt (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ht'.le (by exact_mod_cast u))
      (mul_neg_of_pos_of_neg ht (by exact_mod_cast v)))
  · exact ne_of_lt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ht' (by exact_mod_cast u))
      (mul_nonpos_of_nonneg_of_nonpos ht.le (by exact_mod_cast v)))

private theorem drawing : PlaneDrawing G point := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    apply pt_unique
    · have e := congrArg (fun z : Plane => z 0) h
      change ((x a : ℝ)) = ((x b : ℝ)) at e
      exact_mod_cast e
    · have e := congrArg (fun z : Plane => z 1) h
      change ((y a : ℝ)) = ((y b : ℝ)) at e
      exact_mod_cast e
  · intro a b v adj va vb h
    have e := zero_edge a b h
    rw [on_point] at e
    exact general_position a b v adj va vb (by exact_mod_cast e)
  · intro a b c d ab cd distinct
    rw [Set.disjoint_left]
    intro z hab hcd
    rcases separate a b ab c d cd distinct with f|f
    · exact strict_edge a b c d f hcd (zero_edge a b (openSegment_subset_segment _ _ _ hab))
    · exact strict_edge c d a b f hab (zero_edge c d (openSegment_subset_segment _ _ _ hcd))

private theorem check4 : ∀ a b c d : Fin 8, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ (edge a b && edge a c && edge a d && edge b c && edge b d && edge c d) = true := by
  decide +kernel

private theorem check3 : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c →
    (edge a b || edge a c || edge b c) = true := by decide +kernel

private theorem no_four {s : Finset (Fin 8)} (card : s.card = 4) : ¬G.IsClique (s : Set _) := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := Finset.card_eq_four.mp card
  have h := check4 a b c d ab ac ad bc bd cd
  simp only [Bool.and_eq_true] at h
  have a' : a ∈ ({a,b,c,d} : Finset (Fin 8)) := by simp
  have b' : b ∈ ({a,b,c,d} : Finset (Fin 8)) := by simp
  have c' : c ∈ ({a,b,c,d} : Finset (Fin 8)) := by simp
  have d' : d ∈ ({a,b,c,d} : Finset (Fin 8)) := by simp
  intro cl
  exact h ⟨⟨⟨⟨⟨cl a' b' ab, cl a' c' ac⟩, cl a' d' ad⟩, cl b' c' bc⟩, cl b' d' bd⟩, cl c' d' cd⟩

private theorem no_three {s : Finset (Fin 8)} (card : s.card = 3) : ¬G.IsIndepSet (s : Set _) := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp card
  have h := check3 a b c ab ac bc
  simp only [Bool.or_eq_true] at h
  have a' : a ∈ ({a,b,c} : Finset (Fin 8)) := by simp
  have b' : b ∈ ({a,b,c} : Finset (Fin 8)) := by simp
  have c' : c ∈ ({a,b,c} : Finset (Fin 8)) := by simp
  intro ind
  rcases h with (v|v)|v
  · exact ind a' b' ab v
  · exact ind a' c' ac v
  · exact ind b' c' bc v

private theorem indep_two : G.indepNum = 2 := by
  apply Nat.le_antisymm
  · obtain ⟨s,hs⟩ := G.exists_isNIndepSet_indepNum
    by_contra! big
    obtain ⟨t,sub,card⟩ := Finset.exists_subset_card_eq (s := s) (n := 3) (by have := hs.2; omega)
    exact no_three card (hs.1.mono (by exact_mod_cast sub))
  · have h : G.IsIndepSet (↑({0,3} : Finset (Fin 8))) := by
      intro a ha b hb ne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | decide
    exact (show ({0,3} : Finset (Fin 8)).card = 2 by decide) ▸ h.card_le_indepNum

theorem quarter : (1/4 : ℝ) ∈ planarRatios :=
  ⟨8, G, by norm_num, fun s hs => no_four hs.2 hs.1, ⟨point, drawing⟩, by
    norm_num [ratio, indep_two]⟩

end Circulant161287

namespace Matchstick161287
open OMA.S_mo_161287 Set

noncomputable def cx (v : Fin 3) : ℝ := ![0, 1, 1/2] v
noncomputable def cy (v : Fin 3) : ℝ := ![0, 0, Real.sqrt 3 / 2] v
noncomputable def point (v : Fin 3) : Plane := WithLp.toLp 2 ![cx v, cy v]
noncomputable def orient (a b : Fin 3) (z : Plane) : ℝ :=
  (cx b - cx a) * (z 1 - cy a) - (cy b - cy a) * (z 0 - cx a)
noncomputable def det (a b c : Fin 3) : ℝ :=
  (cx b - cx a) * (cy c - cy a) - (cy b - cy a) * (cx c - cx a)

def good (a b : ℝ) : Prop := (0 ≤ a ∧ 0 < b) ∨ (0 < a ∧ 0 ≤ b) ∨
  (a ≤ 0 ∧ b < 0) ∨ (a < 0 ∧ b ≤ 0)

theorem s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem s3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

theorem on_point (a b c : Fin 3) : orient a b (point c) = det a b c := by
  unfold orient point det cx cy; rfl

theorem on_segment (a b : Fin 3) (p q : Plane) (t : ℝ) :
    orient a b ((1-t) • p + t • q) = (1-t) * orient a b p + t * orient a b q := by
  unfold orient
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem zero_edge (a b : Fin 3) {z : Plane}
    (h : z ∈ segment ℝ (point a) (point b)) : orient a b z = 0 := by
  rw [segment_eq_image] at h
  obtain ⟨t,_,rfl⟩ := h
  rw [on_segment, on_point, on_point]
  simp [det, mul_comm]

theorem strict_edge (a b c d : Fin 3) {z : Plane}
    (g : good (det a b c) (det a b d)) (h : z ∈ openSegment ℝ (point c) (point d)) :
    orient a b z ≠ 0 := by
  rw [openSegment_eq_image] at h
  obtain ⟨t,⟨ht,lo⟩,rfl⟩ := h
  rw [on_segment, on_point, on_point]
  have ht' : 0 < 1-t := by linarith
  rcases g with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg ht'.le u) (mul_pos ht v))
  · exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ht' u) (mul_nonneg ht.le v))
  · exact ne_of_lt (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ht'.le u)
      (mul_neg_of_pos_of_neg ht v))
  · exact ne_of_lt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ht' u)
      (mul_nonpos_of_nonneg_of_nonpos ht.le v))

theorem general_position : ∀ a b v : Fin 3, a ≠ b → v ≠ a → v ≠ b → det a b v ≠ 0 := by
  intro a b v hab hva hvb
  fin_cases a <;> fin_cases b <;> fin_cases v <;>
    simp_all [det, cx, cy, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    nlinarith [s3pos]

theorem good_of (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x + y) : good x y := by
  rcases lt_or_eq_of_le hx with h1|h1
  · exact Or.inr (Or.inl ⟨h1, hy⟩)
  · exact Or.inl ⟨hx, by nlinarith⟩

theorem good_of' (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) (h : x + y < 0) : good x y := by
  rcases lt_or_eq_of_le hy with h1|h1
  · exact Or.inr (Or.inr (Or.inl ⟨hx, h1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by nlinarith, hy⟩))

theorem separate : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
    good (det a b c) (det a b d) ∨ good (det c d a) (det c d b) := by
  intro a b c d hab hcd hne
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all [det, cx, cy] <;>
    first
      | exact Or.inl (good_of _ _ (by nlinarith [s3pos]) (by nlinarith [s3pos]) (by nlinarith [s3pos]))
      | exact Or.inl (good_of' _ _ (by nlinarith [s3pos]) (by nlinarith [s3pos]) (by nlinarith [s3pos]))


theorem x_unique : ∀ a b : Fin 3, cx a = cx b → a = b := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [cx]

theorem drawing : PlaneDrawing (⊤ : SimpleGraph (Fin 3)) point := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    apply x_unique
    have e := congrArg (fun z : Plane => z 0) h
    change cx a = cx b at e
    exact e
  · intro a b v adj va vb h
    have e := zero_edge a b h
    rw [on_point] at e
    exact general_position a b v (by simpa using adj.ne) va vb e
  · intro a b c d ab cd distinct
    rw [Set.disjoint_left]
    intro z hab hcd
    rcases separate a b c d (by simpa using ab.ne) (by simpa using cd.ne) distinct with f|f
    · exact strict_edge a b c d f hcd (zero_edge a b (openSegment_subset_segment _ _ _ hab))
    · exact strict_edge c d a b f hab (zero_edge c d (openSegment_subset_segment _ _ _ hcd))

theorem unit : ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v → dist (point u) (point v) = 1 := by
  intro u v adj
  have hne : u ≠ v := by simpa using adj.ne
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  rw [Real.sqrt_eq_one]
  fin_cases u <;> fin_cases v <;>
    simp_all [point, cx, cy, Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg 3)] <;>
    nlinarith [s3]

theorem indep_one : (⊤ : SimpleGraph (Fin 3)).indepNum = 1 := by
  apply Nat.le_antisymm
  · obtain ⟨s, hs⟩ := (⊤ : SimpleGraph (Fin 3)).exists_isNIndepSet_indepNum
    by_contra! big
    obtain ⟨t, sub, card⟩ := Finset.exists_subset_card_eq (s := s) (n := 2) (by have := hs.2; omega)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp card
    have ind := hs.1.mono (show ((({a,b} : Finset (Fin 3)) : Set (Fin 3))) ⊆ (s : Set (Fin 3)) by exact_mod_cast sub)
    exact ind (by simp) (by simp) hab (by simpa using hab)
  · have h : (⊤ : SimpleGraph (Fin 3)).IsIndepSet (↑({0} : Finset (Fin 3))) := by
      intro a ha b hb ne
      simp only [Finset.mem_coe, Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) ne
    exact (show ({0} : Finset (Fin 3)).card = 1 by decide) ▸ h.card_le_indepNum

theorem third : (1/3 : ℝ) ∈ matchstickRatios :=
  ⟨3, ⊤, by norm_num, ⟨point, drawing, unit⟩, by norm_num [ratio, indep_one]⟩

end Matchstick161287

open OMA.S_mo_161287 in
theorem OMA.solution : OMA.R_mo_161287_R3.H4 :=
  ⟨Circulant161287.quarter, Matchstick161287.third⟩
