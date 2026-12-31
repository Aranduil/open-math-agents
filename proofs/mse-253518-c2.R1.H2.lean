import OMAReductions.R_mse_253518_c2_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mse_253518_c2

namespace OMA.P_mse_253518_c2_R1_H2

abbrev Tri := ℤ × ℤ × Fin 4
abbrev Quarter := ℤ × ℤ × Fin 4

def triQuarters (t : Tri) : Finset Quarter :=
  let (u, v, q) := t
  {(u, v, q), (u, v, q - 1)}

lemma triQuarters_eq (u v : ℤ) (q : Fin 4) :
    triQuarters (u, v, q) = match q with
      | 0 => {(u, v, 0), (u, v, 3)}
      | 1 => {(u, v, 0), (u, v, 1)}
      | 2 => {(u, v, 1), (u, v, 2)}
      | 3 => {(u, v, 2), (u, v, 3)} := by
  fin_cases q <;> ext r <;> simp [triQuarters] <;> tauto

def cellQuarters (p : Cell) : Finset Quarter :=
  {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}

def triEdgeAdj (t1 t2 : Tri) : Prop :=
  let (u1, v1, q1) := t1
  let (u2, v2, q2) := t2
  (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
  (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
  (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
  (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
  (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))

def triConnected (P : Finset Tri) : Prop :=
  ∀ B : Finset Tri, B ⊆ P → B.Nonempty → B ≠ P →
    ∃ t1 ∈ B, ∃ t2 ∈ P \ B, triEdgeAdj t1 t2

def rotTransTri (k : Fin 4) (dv : ℤ × ℤ) (t : Tri) : Tri :=
  let (u, v, q) := t
  let p := match k with
    | 0 => (u + dv.1, v + dv.2)
    | 1 => (-v - 1 + dv.1, u + dv.2)
    | 2 => (-u - 1 + dv.1, -v - 1 + dv.2)
    | 3 => (v + dv.1, -u - 1 + dv.2)
  (p.1, p.2, q + k)

def tgtTris (A : Finset Cell) : Finset Tri :=
  A.biUnion (fun p =>
    {(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
     (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)})


def triSet (t : Tri) : Set ℂ :=
  let (u, v, q) := t
  {z | (u : ℝ) ≤ z.re ∧ z.re ≤ (u : ℝ) + 1 ∧ (v : ℝ) ≤ z.im ∧ z.im ≤ (v : ℝ) + 1 ∧
    match q with
    | 0 => (z.re - u) + (z.im - v) ≤ 1
    | 1 => z.im - v ≤ z.re - u
    | 2 => 1 ≤ (z.re - u) + (z.im - v)
    | 3 => z.re - u ≤ z.im - v}

def triOpen (t : Tri) : Set ℂ :=
  let (u, v, q) := t
  {z | (u : ℝ) < z.re ∧ z.re < (u : ℝ) + 1 ∧ (v : ℝ) < z.im ∧ z.im < (v : ℝ) + 1 ∧
    match q with
    | 0 => (z.re - u) + (z.im - v) < 1
    | 1 => z.im - v < z.re - u
    | 2 => 1 < (z.re - u) + (z.im - v)
    | 3 => z.re - u < z.im - v}

noncomputable def triCenter (t : Tri) : ℂ :=
  let (u, v, q) := t
  match q with
  | 0 => ⟨u + 1/4, v + 1/4⟩
  | 1 => ⟨u + 3/4, v + 1/4⟩
  | 2 => ⟨u + 3/4, v + 3/4⟩
  | 3 => ⟨u + 1/4, v + 3/4⟩

def pieceSet (P : Finset Tri) : Set ℂ := ⋃ t ∈ P, triSet t
def pieceCore (P : Finset Tri) : Set ℂ := ⋃ t ∈ P, triOpen t

lemma triCenter_mem_triOpen (t : Tri) : triCenter t ∈ triOpen t := by
  rcases t with ⟨u, v, q⟩
  fin_cases q <;> simp [triCenter, triOpen] <;> norm_num

lemma isOpen_triOpen (t : Tri) : IsOpen (triOpen t) := by
  rcases t with ⟨u, v, q⟩
  have h1 : IsOpen {z : ℂ | (u : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < (u : ℝ) + 1} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | (v : ℝ) < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h4 : IsOpen {z : ℂ | z.im < (v : ℝ) + 1} := isOpen_lt Complex.continuous_im continuous_const
  fin_cases q
  · exact h1.inter (h2.inter (h3.inter (h4.inter (isOpen_lt ((Complex.continuous_re.sub continuous_const).add (Complex.continuous_im.sub continuous_const)) continuous_const))))
  · exact h1.inter (h2.inter (h3.inter (h4.inter (isOpen_lt (Complex.continuous_im.sub continuous_const) (Complex.continuous_re.sub continuous_const)))))
  · exact h1.inter (h2.inter (h3.inter (h4.inter (isOpen_lt continuous_const ((Complex.continuous_re.sub continuous_const).add (Complex.continuous_im.sub continuous_const))))))
  · exact h1.inter (h2.inter (h3.inter (h4.inter (isOpen_lt (Complex.continuous_re.sub continuous_const) (Complex.continuous_im.sub continuous_const)))))

lemma isClosed_triSet (t : Tri) : IsClosed (triSet t) := by
  rcases t with ⟨u, v, q⟩
  have h1 : IsClosed {z : ℂ | (u : ℝ) ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed {z : ℂ | z.re ≤ (u : ℝ) + 1} := isClosed_le Complex.continuous_re continuous_const
  have h3 : IsClosed {z : ℂ | (v : ℝ) ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have h4 : IsClosed {z : ℂ | z.im ≤ (v : ℝ) + 1} := isClosed_le Complex.continuous_im continuous_const
  fin_cases q
  · exact h1.inter (h2.inter (h3.inter (h4.inter (isClosed_le ((Complex.continuous_re.sub continuous_const).add (Complex.continuous_im.sub continuous_const)) continuous_const))))
  · exact h1.inter (h2.inter (h3.inter (h4.inter (isClosed_le (Complex.continuous_im.sub continuous_const) (Complex.continuous_re.sub continuous_const)))))
  · exact h1.inter (h2.inter (h3.inter (h4.inter (isClosed_le continuous_const ((Complex.continuous_re.sub continuous_const).add (Complex.continuous_im.sub continuous_const))))))
  · exact h1.inter (h2.inter (h3.inter (h4.inter (isClosed_le (Complex.continuous_re.sub continuous_const) (Complex.continuous_im.sub continuous_const)))))

lemma triOpen_subset_triSet (t : Tri) : triOpen t ⊆ triSet t := by
  rcases t with ⟨u, v, q⟩
  intro z hz
  fin_cases q <;> simp_all [triOpen, triSet] <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma comb_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : x < c) (hy : y < c) :
    a * x + b * y < c := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp at hab; subst hab; simpa using hy
  · calc a * x + b * y < a * c + b * y := by nlinarith
      _ ≤ a * c + b * c := by nlinarith
      _ = c := by rw [← add_mul, hab, one_mul]

lemma comb_gt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : c < x) (hy : c < y) :
    c < a * x + b * y := by
  have := comb_lt ha hb hab (neg_lt_neg hx) (neg_lt_neg hy)
  linarith

lemma convex_triOpen (t : Tri) : Convex ℝ (triOpen t) := by
  rcases t with ⟨u, v, q⟩
  intro x hx y hy a b ha hb hab
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
  have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
  fin_cases q
  · simp [triOpen, hre, him] at hx hy ⊢
    refine ⟨comb_gt ha hb hab hx.1 hy.1, comb_lt ha hb hab hx.2.1 hy.2.1,
      comb_gt ha hb hab hx.2.2.1 hy.2.2.1, comb_lt ha hb hab hx.2.2.2.1 hy.2.2.2.1, ?_⟩
    have hlt := comb_lt ha hb hab (x := x.re + x.im) (y := y.re + y.im) (c := (u : ℝ) + v + 1) (by linarith [hx.2.2.2.2]) (by linarith [hy.2.2.2.2])
    have heq : (u : ℝ) + v = (a + b) * (u + v) := by rw [hab, one_mul]
    linarith
  · simp [triOpen, hre, him] at hx hy ⊢
    refine ⟨comb_gt ha hb hab hx.1 hy.1, comb_lt ha hb hab hx.2.1 hy.2.1,
      comb_gt ha hb hab hx.2.2.1 hy.2.2.1, comb_lt ha hb hab hx.2.2.2.1 hy.2.2.2.1, ?_⟩
    have hlt := comb_lt ha hb hab (x := x.im - x.re) (y := y.im - y.re) (c := (v : ℝ) - u) (by linarith [hx.2.2.2.2]) (by linarith [hy.2.2.2.2])
    have heq : (v : ℝ) - u = (a + b) * (v - u) := by rw [hab, one_mul]
    linarith
  · simp [triOpen, hre, him] at hx hy ⊢
    refine ⟨comb_gt ha hb hab hx.1 hy.1, comb_lt ha hb hab hx.2.1 hy.2.1,
      comb_gt ha hb hab hx.2.2.1 hy.2.2.1, comb_lt ha hb hab hx.2.2.2.1 hy.2.2.2.1, ?_⟩
    have hgt := comb_gt ha hb hab (x := x.re + x.im) (y := y.re + y.im) (c := (u : ℝ) + v + 1) (by linarith [hx.2.2.2.2]) (by linarith [hy.2.2.2.2])
    have heq : (u : ℝ) + v = (a + b) * (u + v) := by rw [hab, one_mul]
    linarith
  · simp [triOpen, hre, him] at hx hy ⊢
    refine ⟨comb_gt ha hb hab hx.1 hy.1, comb_lt ha hb hab hx.2.1 hy.2.1,
      comb_gt ha hb hab hx.2.2.1 hy.2.2.1, comb_lt ha hb hab hx.2.2.2.1 hy.2.2.2.1, ?_⟩
    have hlt := comb_lt ha hb hab (x := x.re - x.im) (y := y.re - y.im) (c := (u : ℝ) - v) (by linarith [hx.2.2.2.2]) (by linarith [hy.2.2.2.2])
    have heq : (u : ℝ) - v = (a + b) * (u - v) := by rw [hab, one_mul]
    linarith

lemma mix_lt {ε x y c : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hx : x ≤ c) (hy : y < c) :
    (1 - ε) * x + ε * y < c := by
  nlinarith

lemma mix_gt {ε x y c : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hx : c ≤ x) (hy : c < y) :
    c < (1 - ε) * x + ε * y := by
  nlinarith

lemma mix_mem_triOpen {t : Tri} {z : ℂ} (hz : z ∈ triSet t) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ((1 - ε : ℝ) • z + ε • triCenter t) ∈ triOpen t := by
  rcases t with ⟨u, v, q⟩
  have hre : (((1 - ε : ℝ) • z + ε • triCenter (u, v, q)).re) =
      (1 - ε) * z.re + ε * (triCenter (u, v, q)).re := by simp [Complex.real_smul]
  have him : (((1 - ε : ℝ) • z + ε • triCenter (u, v, q)).im) =
      (1 - ε) * z.im + ε * (triCenter (u, v, q)).im := by simp [Complex.real_smul]
  have hc := triCenter_mem_triOpen (u, v, q)
  fin_cases q
  · simp [triOpen, triSet, hre, him] at hz hc ⊢
    refine ⟨mix_gt h0 h1 hz.1 hc.1, mix_lt h0 h1 hz.2.1 hc.2.1,
      mix_gt h0 h1 hz.2.2.1 hc.2.2.1, mix_lt h0 h1 hz.2.2.2.1 hc.2.2.2.1, ?_⟩
    have := mix_lt h0 h1 (x := z.re + z.im) (y := (triCenter (u, v, 0)).re + (triCenter (u, v, 0)).im) (c := (u : ℝ) + v + 1) (by linarith [hz.2.2.2.2]) (by linarith [hc.2.2.2.2]); linarith
  · simp [triOpen, triSet, hre, him] at hz hc ⊢
    refine ⟨mix_gt h0 h1 hz.1 hc.1, mix_lt h0 h1 hz.2.1 hc.2.1,
      mix_gt h0 h1 hz.2.2.1 hc.2.2.1, mix_lt h0 h1 hz.2.2.2.1 hc.2.2.2.1, ?_⟩
    have := mix_lt h0 h1 (x := z.im - z.re) (y := (triCenter (u, v, 1)).im - (triCenter (u, v, 1)).re) (c := (v : ℝ) - u) (by linarith [hz.2.2.2.2]) (by linarith [hc.2.2.2.2]); linarith
  · simp [triOpen, triSet, hre, him] at hz hc ⊢
    refine ⟨mix_gt h0 h1 hz.1 hc.1, mix_lt h0 h1 hz.2.1 hc.2.1,
      mix_gt h0 h1 hz.2.2.1 hc.2.2.1, mix_lt h0 h1 hz.2.2.2.1 hc.2.2.2.1, ?_⟩
    have := mix_gt h0 h1 (x := z.re + z.im) (y := (triCenter (u, v, 2)).re + (triCenter (u, v, 2)).im) (c := (u : ℝ) + v + 1) (by linarith [hz.2.2.2.2]) (by linarith [hc.2.2.2.2]); linarith
  · simp [triOpen, triSet, hre, him] at hz hc ⊢
    refine ⟨mix_gt h0 h1 hz.1 hc.1, mix_lt h0 h1 hz.2.1 hc.2.1,
      mix_gt h0 h1 hz.2.2.1 hc.2.2.1, mix_lt h0 h1 hz.2.2.2.1 hc.2.2.2.1, ?_⟩
    have := mix_lt h0 h1 (x := z.re - z.im) (y := (triCenter (u, v, 3)).re - (triCenter (u, v, 3)).im) (c := (u : ℝ) - v) (by linarith [hz.2.2.2.2]) (by linarith [hc.2.2.2.2]); linarith

lemma closure_triOpen (t : Tri) : closure (triOpen t) = triSet t := by
  apply Set.Subset.antisymm
  · exact closure_minimal (triOpen_subset_triSet t) (isClosed_triSet t)
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let d := dist z (triCenter t) + 1
    have hd : 0 < d := by positivity
    let ε := min (1/2 : ℝ) (δ / (2 * d))
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - ε : ℝ) • z + ε • triCenter t, mix_mem_triOpen hz hε0 hε1, ?_⟩
    have hsub : z - ((1 - ε : ℝ) • z + ε • triCenter t) = ε • (z - triCenter t) := by
      simp [sub_smul, smul_sub]; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hε0.le]
    have hle : ε ≤ δ / (2 * d) := min_le_right _ _
    have hdist : ‖z - triCenter t‖ < d := by rw [← dist_eq_norm]; linarith
    calc ε * ‖z - triCenter t‖ ≤ (δ / (2 * d)) * d := by nlinarith
      _ = δ / 2 := by field_simp
      _ < δ := by linarith

lemma closure_pieceCore (P : Finset Tri) : closure (pieceCore P) = pieceSet P := by
  change closure (⋃ t ∈ (P : Set Tri), triOpen t) = ⋃ t ∈ (P : Set Tri), triSet t
  rw [P.finite_toSet.closure_biUnion]
  exact Set.iUnion₂_congr fun t _ => closure_triOpen t

lemma isClosed_pieceSet (P : Finset Tri) : IsClosed (pieceSet P) :=
  P.finite_toSet.isClosed_biUnion fun t _ => isClosed_triSet t

lemma pieceCore_subset_interior (P : Finset Tri) : pieceCore P ⊆ interior (pieceSet P) := by
  apply interior_maximal
  · intro z hz
    simp only [pieceCore, pieceSet, Set.mem_iUnion, exists_prop] at hz ⊢
    rcases hz with ⟨t, ht, hzt⟩
    exact ⟨t, ht, triOpen_subset_triSet t hzt⟩
  · exact isOpen_biUnion fun t _ => isOpen_triOpen t

lemma closure_interior_pieceSet (P : Finset Tri) : closure (interior (pieceSet P)) = pieceSet P := by
  apply Set.Subset.antisymm
  · exact closure_minimal interior_subset (isClosed_pieceSet P)
  · conv_lhs => rw [← closure_pieceCore P]
    exact closure_mono (pieceCore_subset_interior P)

-- Open rectangle helper for bridge connectivity
def openBox (x0 x1 y0 y1 : ℝ) : Set ℂ :=
  {z | x0 < z.re ∧ z.re < x1 ∧ y0 < z.im ∧ z.im < y1}

lemma isOpen_openBox (x0 x1 y0 y1 : ℝ) : IsOpen (openBox x0 x1 y0 y1) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

lemma isPreconnected_openBox (x0 x1 y0 y1 : ℝ) : IsPreconnected (openBox x0 x1 y0 y1) := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb hab
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
  have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
  simp only [openBox, Set.mem_ofPred_eq, hre, him] at hx hy ⊢
  exact ⟨comb_gt ha hb hab hx.1 hy.1, comb_lt ha hb hab hx.2.1 hy.2.1,
    comb_gt ha hb hab hx.2.2.1 hy.2.2.1, comb_lt ha hb hab hx.2.2.2 hy.2.2.2⟩

lemma bridge_exists {t1 t2 : Tri} (hadj : triEdgeAdj t1 t2) :
    ∃ B : Set ℂ, IsOpen B ∧ IsPreconnected B ∧
      B ⊆ triSet t1 ∪ triSet t2 ∧
      (B ∩ triOpen t1).Nonempty ∧ (B ∩ triOpen t2).Nonempty := by
  rcases t1 with ⟨u1, v1, q1⟩
  rcases t2 with ⟨u2, v2, q2⟩
  rcases hadj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩
  · -- Same cell, hypotenuse: q2 = q1 + 2
    refine ⟨openBox (u1 : ℝ) (u1 + 1) (v1 : ℝ) (v1 + 1), isOpen_openBox _ _ _ _,
      isPreconnected_openBox _ _ _ _, ?_, ?_, ?_⟩
    · intro z hz
      simp only [openBox, Set.mem_setOf_eq] at hz
      fin_cases q1 <;> simp only [Fin.reduceAdd, Set.mem_union, triSet, Set.mem_ofPred_eq]
      · by_cases h : (z.re - u1) + (z.im - v1) ≤ 1
        · exact Or.inl ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le, h⟩
        · exact Or.inr ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le, by change 1 ≤ _; linarith⟩
      · by_cases h : z.im - v1 ≤ z.re - u1
        · exact Or.inl ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le, h⟩
        · exact Or.inr ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le, by change _ ≤ _; linarith⟩
      · by_cases h : 1 ≤ (z.re - u1) + (z.im - v1)
        · exact Or.inl ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le, h⟩
        · exact Or.inr ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le, by change _ ≤ 1; linarith⟩
      · by_cases h : z.re - u1 ≤ z.im - v1
        · exact Or.inl ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le, h⟩
        · exact Or.inr ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le, by change _ ≤ _; linarith⟩
    · refine ⟨triCenter (u1, v1, q1), ?_, triCenter_mem_triOpen _⟩
      fin_cases q1 <;> simp [openBox, triCenter] <;> norm_num
    · refine ⟨triCenter (u1, v1, q1 + 2), ?_, triCenter_mem_triOpen _⟩
      fin_cases q1 <;> simp [openBox, triCenter] <;> norm_num
  · -- Horizontal edge: v2 = v1 - 1, q1 ∈ {0,1}, q2 ∈ {2,3}
    refine ⟨openBox (u1 + 1/4) (u1 + 3/4) (v1 - 1/4) (v1 + 1/4), isOpen_openBox _ _ _ _,
      isPreconnected_openBox _ _ _ _, ?_, ?_, ?_⟩
    · intro z hz
      simp only [openBox, Set.mem_setOf_eq] at hz
      by_cases h : (v1 : ℝ) ≤ z.im
      · left; have h1' : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp_all
        rcases h1' with rfl | rfl <;> simp [triSet] <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · right; have h2' : q2 = 2 ∨ q2 = 3 := by fin_cases q2 <;> simp_all
        rcases h2' with rfl | rfl <;> simp [triSet] <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · refine ⟨⟨u1 + 1/2, v1 + 1/8⟩, by simp only [openBox, Set.mem_ofPred_eq]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]], ?_⟩
      have h1' : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp_all
      rcases h1' with rfl | rfl <;> (simp [triOpen]; norm_num)
    · refine ⟨⟨u1 + 1/2, v1 - 1/8⟩, by simp only [openBox, Set.mem_ofPred_eq]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]], ?_⟩
      have h2' : q2 = 2 ∨ q2 = 3 := by fin_cases q2 <;> simp_all
      rcases h2' with rfl | rfl <;> (simp [triOpen]; norm_num)
  · -- Horizontal edge: v1 = v2 - 1, q2 ∈ {0,1}, q1 ∈ {2,3}
    refine ⟨openBox (u1 + 1/4) (u1 + 3/4) (v2 - 1/4) (v2 + 1/4), isOpen_openBox _ _ _ _,
      isPreconnected_openBox _ _ _ _, ?_, ?_, ?_⟩
    · intro z hz
      simp only [openBox, Set.mem_setOf_eq] at hz
      by_cases h : (v2 : ℝ) ≤ z.im
      · right; have h2' : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp_all
        rcases h2' with rfl | rfl <;> simp [triSet] <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · left; have h1' : q1 = 2 ∨ q1 = 3 := by fin_cases q1 <;> simp_all
        rcases h1' with rfl | rfl <;> simp [triSet] <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · refine ⟨⟨u1 + 1/2, v2 - 1/8⟩, by simp only [openBox, Set.mem_ofPred_eq]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]], ?_⟩
      have h1' : q1 = 2 ∨ q1 = 3 := by fin_cases q1 <;> simp_all
      rcases h1' with rfl | rfl <;> (simp [triOpen]; norm_num)
    · refine ⟨⟨u1 + 1/2, v2 + 1/8⟩, by simp only [openBox, Set.mem_ofPred_eq]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]], ?_⟩
      have h2' : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp_all
      rcases h2' with rfl | rfl <;> (simp [triOpen]; norm_num)
  · -- Vertical edge: u2 = u1 - 1, q1 ∈ {0,3}, q2 ∈ {1,2}
    refine ⟨openBox (u1 - 1/4) (u1 + 1/4) (v1 + 1/4) (v1 + 3/4), isOpen_openBox _ _ _ _,
      isPreconnected_openBox _ _ _ _, ?_, ?_, ?_⟩
    · intro z hz
      simp only [openBox, Set.mem_setOf_eq] at hz
      by_cases h : (u1 : ℝ) ≤ z.re
      · left; rcases h1 with rfl | rfl <;> simp [triSet] <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · right; rcases h2 with rfl | rfl <;> simp [triSet] <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · refine ⟨⟨u1 + 1/8, v1 + 1/2⟩, by simp only [openBox, Set.mem_ofPred_eq]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]], ?_⟩
      rcases h1 with rfl | rfl <;> (simp [triOpen]; norm_num)
    · refine ⟨⟨u1 - 1/8, v1 + 1/2⟩, by simp only [openBox, Set.mem_ofPred_eq]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]], ?_⟩
      rcases h2 with rfl | rfl <;> (simp [triOpen]; norm_num)
  · -- Vertical edge: u1 = u2 - 1, q2 ∈ {0,3}, q1 ∈ {1,2}
    refine ⟨openBox (u2 - 1/4) (u2 + 1/4) (v1 + 1/4) (v1 + 3/4), isOpen_openBox _ _ _ _,
      isPreconnected_openBox _ _ _ _, ?_, ?_, ?_⟩
    · intro z hz
      simp only [openBox, Set.mem_setOf_eq] at hz
      by_cases h : (u2 : ℝ) ≤ z.re
      · right; rcases h1 with rfl | rfl <;> simp [triSet] <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · left; rcases h2 with rfl | rfl <;> simp [triSet] <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · refine ⟨⟨u2 - 1/8, v1 + 1/2⟩, by simp only [openBox, Set.mem_ofPred_eq]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]], ?_⟩
      rcases h2 with rfl | rfl <;> (simp [triOpen]; norm_num)
    · refine ⟨⟨u2 + 1/8, v1 + 1/2⟩, by simp only [openBox, Set.mem_ofPred_eq]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]], ?_⟩
      rcases h1 with rfl | rfl <;> (simp [triOpen]; norm_num)

lemma isConnected_interior_pieceSet {P : Finset Tri} (hne : P.Nonempty) (hconn : triConnected P) :
    IsConnected (interior (pieceSet P)) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := hne
    refine ⟨triCenter t, pieceCore_subset_interior P ?_⟩
    simp only [pieceCore, Set.mem_iUnion, exists_prop]
    exact ⟨t, ht, triCenter_mem_triOpen t⟩
  · intro U V hU hV hsub hneU hneV
    let B := P.filter (fun t => (triOpen t ∩ U).Nonempty)
    have hBsub : B ⊆ P := Finset.filter_subset _ _
    have hBne : B.Nonempty := by
      obtain ⟨z, hzI, hzU⟩ := hneU
      have hzcl : z ∈ closure (pieceCore P) := by
        rw [closure_pieceCore P]; exact interior_subset hzI
      obtain ⟨w, hwU, hwC⟩ := mem_closure_iff.mp hzcl U hU hzU
      simp only [pieceCore, Set.mem_iUnion, exists_prop] at hwC
      obtain ⟨t, ht, hwt⟩ := hwC
      exact ⟨t, Finset.mem_filter.mpr ⟨ht, ⟨w, hwt, hwU⟩⟩⟩
    by_cases hBeq : B = P
    · obtain ⟨z, hzI, hzV⟩ := hneV
      have hzcl : z ∈ closure (pieceCore P) := by
        rw [closure_pieceCore P]; exact interior_subset hzI
      obtain ⟨w, hwV, hwC⟩ := mem_closure_iff.mp hzcl V hV hzV
      simp only [pieceCore, Set.mem_iUnion, exists_prop] at hwC
      obtain ⟨t, ht, hwt⟩ := hwC
      have htB : t ∈ B := hBeq ▸ ht
      have htU : (triOpen t ∩ U).Nonempty := (Finset.mem_filter.mp htB).2
      have htsub : triOpen t ⊆ U ∪ V := fun x hx => hsub (pieceCore_subset_interior P (by
        simp only [pieceCore, Set.mem_iUnion, exists_prop]; exact ⟨t, ht, hx⟩))
      obtain ⟨y, hyt, hyUV⟩ := (convex_triOpen t).isPreconnected U V hU hV htsub htU ⟨w, hwt, hwV⟩
      exact ⟨y, pieceCore_subset_interior P (by
        simp only [pieceCore, Set.mem_iUnion, exists_prop]; exact ⟨t, ht, hyt⟩), hyUV⟩
    · obtain ⟨t1, ht1B, t2, ht2s, hadj⟩ := hconn B hBsub hBne hBeq
      have ht1 : t1 ∈ P := hBsub ht1B
      have ht2 : t2 ∈ P := (Finset.mem_sdiff.mp ht2s).1
      have ht2nB : t2 ∉ B := (Finset.mem_sdiff.mp ht2s).2
      have h1U : (triOpen t1 ∩ U).Nonempty := (Finset.mem_filter.mp ht1B).2
      have h2nU : ¬ (triOpen t2 ∩ U).Nonempty := fun h => ht2nB (Finset.mem_filter.mpr ⟨ht2, h⟩)
      have h2V : triOpen t2 ⊆ V := by
        intro x hx
        have := hsub (pieceCore_subset_interior P (by
          simp only [pieceCore, Set.mem_iUnion, exists_prop]; exact ⟨t2, ht2, hx⟩))
        exact this.resolve_left (fun hxU => h2nU ⟨x, hx, hxU⟩)
      by_cases h1V : (triOpen t1 ∩ V).Nonempty
      · have htsub : triOpen t1 ⊆ U ∪ V := fun x hx => hsub (pieceCore_subset_interior P (by
          simp only [pieceCore, Set.mem_iUnion, exists_prop]; exact ⟨t1, ht1, hx⟩))
        obtain ⟨y, hyt, hyUV⟩ := (convex_triOpen t1).isPreconnected U V hU hV htsub h1U h1V
        exact ⟨y, pieceCore_subset_interior P (by
          simp only [pieceCore, Set.mem_iUnion, exists_prop]; exact ⟨t1, ht1, hyt⟩), hyUV⟩
      · have h1subU : triOpen t1 ⊆ U := by
          intro x hx
          have := hsub (pieceCore_subset_interior P (by
            simp only [pieceCore, Set.mem_iUnion, exists_prop]; exact ⟨t1, ht1, hx⟩))
          exact this.resolve_right (fun hxV => h1V ⟨x, hx, hxV⟩)
        obtain ⟨M, hMopen, hMconn, hMsub, ⟨p1, hp1M, hp1t⟩, ⟨p2, hp2M, hp2t⟩⟩ := bridge_exists hadj
        have hMInt : M ⊆ interior (pieceSet P) := by
          apply interior_maximal _ hMopen
          intro x hx
          rcases hMsub hx with hx1 | hx2
          · exact Set.mem_biUnion ht1 hx1
          · exact Set.mem_biUnion ht2 hx2
        obtain ⟨y, hyM, hyUV⟩ := hMconn U V hU hV (hMInt.trans hsub)
          ⟨p1, hp1M, h1subU hp1t⟩ ⟨p2, hp2M, h2V hp2t⟩
        exact ⟨y, hMInt hyM, hyUV⟩

-- Line has measure zero in ℂ
lemma volume_line_eq_zero (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    MeasureTheory.volume {z : ℂ | a * z.re + b * z.im = c} = 0 := by
  let L : ℂ →ₗ[ℝ] ℝ := a • Complex.reLm + b • Complex.imLm
  have hne : L ≠ 0 := by
    intro h0
    rcases h with ha | hb
    · have := congr_arg (fun f : ℂ →ₗ[ℝ] ℝ => f 1) h0
      simp [L] at this; exact ha this
    · have := congr_arg (fun f : ℂ →ₗ[ℝ] ℝ => f Complex.I) h0
      simp [L] at this; exact hb this
  let S : Set ℂ := {z : ℂ | L z = c}
  have hEq : {z : ℂ | a * z.re + b * z.im = c} = S := by ext z; simp [S, L]
  rw [hEq]
  by_cases hS : S.Nonempty
  · obtain ⟨z0, hz0⟩ := hS
    have hsub : S ⊆ (fun z => z - z0) ⁻¹' (LinearMap.ker L : Set ℂ) := by
      intro z hz
      change L (z - z0) = 0
      rw [map_sub, show L z = c from hz, show L z0 = c from hz0, sub_self]
    refine MeasureTheory.measure_mono_null hsub ?_
    have : (fun z : ℂ => z - z0) ⁻¹' (LinearMap.ker L : Set ℂ) =
        (fun z : ℂ => z + (-z0)) ⁻¹' (LinearMap.ker L : Set ℂ) := by
      ext z; simp [sub_eq_add_neg]
    rw [this, MeasureTheory.measure_preimage_add_right]
    apply MeasureTheory.Measure.addHaar_submodule
    intro htop
    apply hne
    ext z
    have : z ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    simpa using this
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, MeasureTheory.measure_empty]

lemma volume_frontier_triSet (t : Tri) : MeasureTheory.volume (frontier (triSet t)) = 0 := by
  rcases t with ⟨u, v, q⟩
  have hsub : frontier (triSet (u, v, q)) ⊆
      {z : ℂ | 1 * z.re + 0 * z.im = (u : ℝ)} ∪
      {z : ℂ | 1 * z.re + 0 * z.im = (u : ℝ) + 1} ∪
      {z : ℂ | 0 * z.re + 1 * z.im = (v : ℝ)} ∪
      {z : ℂ | 0 * z.re + 1 * z.im = (v : ℝ) + 1} ∪
      {z : ℂ | 1 * z.re + 1 * z.im = (u : ℝ) + (v : ℝ) + 1} ∪
      {z : ℂ | 1 * z.re + (-1) * z.im = (u : ℝ) - (v : ℝ)} := by
    intro z hz
    have hmem : z ∈ triSet (u, v, q) := (isClosed_triSet _).closure_eq ▸ hz.1
    have hnot : z ∉ triOpen (u, v, q) := fun ho =>
      hz.2 (interior_maximal (triOpen_subset_triSet _) (isOpen_triOpen _) ho)
    fin_cases q <;> simp only [triSet, triOpen, Set.mem_setOf_eq, Set.mem_union] at hmem hnot ⊢
    all_goals
      by_contra hcon
      push_neg at hcon
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hcon
      apply hnot
      refine ⟨lt_of_le_of_ne hmem.1 (by intro he; apply h1; linarith),
        lt_of_le_of_ne hmem.2.1 (by intro he; apply h2; linarith),
        lt_of_le_of_ne hmem.2.2.1 (by intro he; apply h3; linarith),
        lt_of_le_of_ne hmem.2.2.2.1 (by intro he; apply h4; linarith), ?_⟩
      first
        | exact lt_of_le_of_ne hmem.2.2.2.2 (by intro he; apply h5; linarith)
        | exact lt_of_le_of_ne hmem.2.2.2.2 (by intro he; apply h6; linarith)
  refine MeasureTheory.measure_mono_null hsub ?_
  have v1 := volume_line_eq_zero 1 0 (u : ℝ) (Or.inl one_ne_zero)
  have v2 := volume_line_eq_zero 1 0 ((u : ℝ) + 1) (Or.inl one_ne_zero)
  have v3 := volume_line_eq_zero 0 1 (v : ℝ) (Or.inr one_ne_zero)
  have v4 := volume_line_eq_zero 0 1 ((v : ℝ) + 1) (Or.inr one_ne_zero)
  have v5 := volume_line_eq_zero 1 1 ((u : ℝ) + (v : ℝ) + 1) (Or.inl one_ne_zero)
  have v6 := volume_line_eq_zero 1 (-1) ((u : ℝ) - (v : ℝ)) (Or.inl one_ne_zero)
  exact MeasureTheory.measure_union_null (MeasureTheory.measure_union_null
    (MeasureTheory.measure_union_null (MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null v1 v2) v3) v4) v5) v6

lemma volume_frontier_pieceSet (P : Finset Tri) : MeasureTheory.volume (frontier (pieceSet P)) = 0 := by
  have hsub : frontier (pieceSet P) ⊆ ⋃ t ∈ P, frontier (triSet t) := by
    intro z hz
    have hcl : z ∈ pieceSet P := (isClosed_pieceSet P).closure_eq ▸ hz.1
    simp only [pieceSet, Set.mem_iUnion, exists_prop] at hcl ⊢
    obtain ⟨t, ht, hzt⟩ := hcl
    refine ⟨t, ht, (isClosed_triSet t).closure_eq.symm ▸ hzt, ?_⟩
    intro hint
    apply hz.2
    exact interior_mono (Set.subset_biUnion_of_mem ht) hint
  exact MeasureTheory.measure_mono_null hsub
    ((MeasureTheory.measure_biUnion_null_iff P.countable_toSet).mpr fun t _ => volume_frontier_triSet t)

lemma disjoint_triOpen_of_disjoint_quarters {t1 t2 : Tri}
    (hd : Disjoint (triQuarters t1) (triQuarters t2)) :
    Disjoint (triOpen t1) (triOpen t2) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  rcases t1 with ⟨u1, v1, q1⟩
  rcases t2 with ⟨u2, v2, q2⟩
  have hu : u1 = u2 := by
    have hb1 : (u1 : ℝ) < z.re ∧ z.re < (u1 : ℝ) + 1 := by fin_cases q1 <;> simp [triOpen] at h1 <;> exact ⟨h1.1, h1.2.1⟩
    have hb2 : (u2 : ℝ) < z.re ∧ z.re < (u2 : ℝ) + 1 := by fin_cases q2 <;> simp [triOpen] at h2 <;> exact ⟨h2.1, h2.2.1⟩
    have h1' : u1 < u2 + 1 := by exact_mod_cast (by linarith : (u1 : ℝ) < u2 + 1)
    have h2' : u2 < u1 + 1 := by exact_mod_cast (by linarith : (u2 : ℝ) < u1 + 1)
    omega
  have hv : v1 = v2 := by
    have hb1 : (v1 : ℝ) < z.im ∧ z.im < (v1 : ℝ) + 1 := by fin_cases q1 <;> simp [triOpen] at h1 <;> exact ⟨h1.2.2.1, h1.2.2.2.1⟩
    have hb2 : (v2 : ℝ) < z.im ∧ z.im < (v2 : ℝ) + 1 := by fin_cases q2 <;> simp [triOpen] at h2 <;> exact ⟨h2.2.2.1, h2.2.2.2.1⟩
    have h1' : v1 < v2 + 1 := by exact_mod_cast (by linarith : (v1 : ℝ) < v2 + 1)
    have h2' : v2 < v1 + 1 := by exact_mod_cast (by linarith : (v2 : ℝ) < v1 + 1)
    omega
  subst hu hv
  have hdisj : ∀ r : Quarter, r ∈ triQuarters (u1, v1, q1) → r ∈ triQuarters (u1, v1, q2) → False :=
    fun r hr1 hr2 => Finset.disjoint_left.mp hd hr1 hr2
  fin_cases q1 <;> fin_cases q2
  · exact hdisj (u1, v1, 0) (by simp [triQuarters]) (by simp [triQuarters])
  · exact hdisj (u1, v1, 0) (by simp [triQuarters]) (by simp [triQuarters])
  · simp [triOpen] at h1 h2; linarith
  · exact hdisj (u1, v1, 3) (by simp [triQuarters_eq]) (by simp [triQuarters_eq])
  · exact hdisj (u1, v1, 0) (by simp [triQuarters_eq]) (by simp [triQuarters_eq])
  · exact hdisj (u1, v1, 0) (by simp [triQuarters_eq]) (by simp [triQuarters_eq])
  · exact hdisj (u1, v1, 1) (by simp [triQuarters_eq]) (by simp [triQuarters_eq])
  · simp [triOpen] at h1 h2; linarith
  · simp [triOpen] at h1 h2; linarith
  · exact hdisj (u1, v1, 1) (by simp [triQuarters_eq]) (by simp [triQuarters_eq])
  · exact hdisj (u1, v1, 1) (by simp [triQuarters_eq]) (by simp [triQuarters_eq])
  · exact hdisj (u1, v1, 2) (by simp [triQuarters_eq]) (by simp [triQuarters_eq])
  · exact hdisj (u1, v1, 3) (by simp [triQuarters_eq]) (by simp [triQuarters_eq])
  · simp [triOpen] at h1 h2; linarith
  · exact hdisj (u1, v1, 2) (by simp [triQuarters]) (by simp [triQuarters])
  · exact hdisj (u1, v1, 2) (by simp [triQuarters]) (by simp [triQuarters])

lemma disjoint_interior_pieceSet {P1 P2 : Finset Tri}
    (hd : Disjoint (P1.biUnion triQuarters) (P2.biUnion triQuarters)) :
    Disjoint (interior (pieceSet P1)) (interior (pieceSet P2)) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  let W := interior (pieceSet P1) ∩ interior (pieceSet P2)
  have hWopen : IsOpen W := isOpen_interior.inter isOpen_interior
  have hz1 : z ∈ closure (pieceCore P1) := (closure_pieceCore P1).symm ▸ interior_subset h1
  obtain ⟨w1, hw1W, hw1C⟩ := mem_closure_iff.mp hz1 W hWopen ⟨h1, h2⟩
  simp only [pieceCore, Set.mem_iUnion, exists_prop] at hw1C
  obtain ⟨t1, ht1, hw1t⟩ := hw1C
  have hw12 : w1 ∈ closure (pieceCore P2) := (closure_pieceCore P2).symm ▸ interior_subset hw1W.2
  obtain ⟨w2, hw2, hw2C⟩ := mem_closure_iff.mp hw12 (triOpen t1) (isOpen_triOpen t1) hw1t
  simp only [pieceCore, Set.mem_iUnion, exists_prop] at hw2C
  obtain ⟨t2, ht2, hw2t⟩ := hw2C
  have hdt : Disjoint (triQuarters t1) (triQuarters t2) :=
    hd.mono (Finset.subset_biUnion_of_mem _ ht1) (Finset.subset_biUnion_of_mem _ ht2)
  exact Set.disjoint_left.mp (disjoint_triOpen_of_disjoint_quarters hdt) hw2 hw2t

lemma rotTransTri_image (k : Fin 4) (dv : ℤ × ℤ) (t : Tri) :
    (fun z : ℂ => Complex.I ^ k.val * z + ((dv.1 : ℂ) + (dv.2 : ℂ) * Complex.I)) '' triSet t =
      triSet (rotTransTri k dv t) := by
  rcases t with ⟨u, v, q⟩
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    fin_cases k <;> fin_cases q <;>
      simp [triSet, rotTransTri, pow_succ] at hz ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro hw
    let z := (Complex.I ^ k.val)⁻¹ * (w - ((dv.1 : ℂ) + (dv.2 : ℂ) * Complex.I))
    refine ⟨z, ?_, ?_⟩
    · fin_cases k <;> fin_cases q <;>
        simp [z, triSet, rotTransTri, pow_succ] at hw ⊢ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · have hne : (Complex.I ^ k.val : ℂ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
      simp [z, mul_inv_cancel_left₀ hne]

lemma cell_diamond_eq (p : Cell) :
    (⋃ t ∈ ({(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
             (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)} : Finset Tri), triSet t) =
      (fun z : ℂ => (1 + Complex.I) * z) ''
        {z | (p.1 : ℝ) ≤ z.re ∧ z.re ≤ (p.1 : ℝ) + 1 ∧ (p.2 : ℝ) ≤ z.im ∧ z.im ≤ (p.2 : ℝ) + 1} := by
  ext w
  constructor
  · intro hw
    let z : ℂ := (1 + Complex.I)⁻¹ * w
    have hinv : (1 + Complex.I)⁻¹ = (1 - Complex.I) / 2 := by
      have : (1 + Complex.I : ℂ) * ((1 - Complex.I) / 2) = 1 := by
        ring_nf; simp [Complex.I_sq]; norm_num
      exact inv_eq_of_mul_eq_one_right this
    have hzre : z.re = (w.re + w.im) / 2 := by simp [z, hinv]; ring
    have hzim : z.im = (w.im - w.re) / 2 := by simp [z, hinv]; ring
    refine ⟨z, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, exists_prop] at hw
      simp only [Set.mem_setOf_eq, hzre, hzim]
      rcases hw with ⟨t, rfl | rfl | rfl | rfl, ht⟩ <;>
        simp [triSet] at ht <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have hne : (1 + Complex.I : ℂ) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this
      simp [z, mul_inv_cancel_left₀ hne]
  · rintro ⟨z, hz, rfl⟩
    simp only [Set.mem_setOf_eq] at hz
    have hre : ((1 + Complex.I) * z).re = z.re - z.im := by simp [Complex.mul_re]
    have him : ((1 + Complex.I) * z).im = z.re + z.im := by simp [Complex.mul_im]; ring
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, exists_prop]
    by_cases h1 : (p.1 : ℝ) - p.2 ≤ z.re - z.im
    · by_cases h2 : (p.1 : ℝ) + p.2 + 1 ≤ z.re + z.im
      · refine ⟨(p.1 - p.2, p.1 + p.2 + 1, 0), Or.inl rfl, ?_⟩
        simp [triSet, hre, him]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · refine ⟨(p.1 - p.2, p.1 + p.2, 3), Or.inr (Or.inr (Or.inr rfl)), ?_⟩
        simp [triSet, hre, him]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · by_cases h2 : (p.1 : ℝ) + p.2 + 1 ≤ z.re + z.im
      · refine ⟨(p.1 - p.2 - 1, p.1 + p.2 + 1, 1), Or.inr (Or.inl rfl), ?_⟩
        simp [triSet, hre, him]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · refine ⟨(p.1 - p.2 - 1, p.1 + p.2, 2), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        simp [triSet, hre, him]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma tgtTris_pieceSet_eq (A : Finset Cell) :
    pieceSet (tgtTris A) = (fun z : ℂ => (1 + Complex.I) * z) '' shape A := by
  ext w
  constructor
  · intro hw
    simp only [pieceSet, tgtTris, Set.mem_iUnion, Finset.mem_biUnion, exists_prop] at hw
    obtain ⟨t, ⟨p, hp, htp⟩, hwt⟩ := hw
    have hw' : w ∈ ⋃ t ∈ ({(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
        (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)} : Finset Tri), triSet t := by
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨t, htp, hwt⟩
    rw [cell_diamond_eq p] at hw'
    obtain ⟨z, hz, rfl⟩ := hw'
    exact ⟨z, ⟨p, hp, hz⟩, rfl⟩
  · rintro ⟨z, ⟨p, hp, hz⟩, rfl⟩
    have hw' : (1 + Complex.I) * z ∈ (fun z : ℂ => (1 + Complex.I) * z) ''
        {z | (p.1 : ℝ) ≤ z.re ∧ z.re ≤ (p.1 : ℝ) + 1 ∧ (p.2 : ℝ) ≤ z.im ∧ z.im ≤ (p.2 : ℝ) + 1} :=
      ⟨z, hz, rfl⟩
    rw [← cell_diamond_eq p] at hw'
    simp only [Set.mem_iUnion, exists_prop] at hw'
    obtain ⟨t, htp, hwt⟩ := hw'
    simp only [pieceSet, tgtTris, Set.mem_iUnion, Finset.mem_biUnion, exists_prop]
    exact ⟨t, ⟨p, hp, htp⟩, hwt⟩

lemma tgtTris_disjoint_quarters {A : Finset Cell} {t1 t2 : Tri}
    (h1 : t1 ∈ tgtTris A) (h2 : t2 ∈ tgtTris A) (hne : t1 ≠ t2) :
    Disjoint (triQuarters t1) (triQuarters t2) := by
  rcases Finset.mem_biUnion.mp h1 with ⟨p1, _, ht1⟩
  rcases Finset.mem_biUnion.mp h2 with ⟨p2, _, ht2⟩
  rcases t1 with ⟨u1, v1, q1⟩
  rcases t2 with ⟨u2, v2, q2⟩
  have par1 : (q1 = 0 ∨ q1 = 2) ↔ Odd (u1 + v1) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
    rcases ht1 with h | h | h | h <;> cases h <;> simp [Int.odd_iff] <;> omega
  have par2 : (q2 = 0 ∨ q2 = 2) ↔ Odd (u2 + v2) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht2
    rcases ht2 with h | h | h | h <;> cases h <;> simp [Int.odd_iff] <;> omega
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  have hq : ∀ {u v : ℤ} {q : Fin 4}, r ∈ triQuarters (u, v, q) → r.1 = u ∧ r.2.1 = v := by
    intro u v q hr; fin_cases q <;> simp [triQuarters] at hr <;> rcases hr with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have ⟨ru1, rv1⟩ := hq hr1
  have ⟨ru2, rv2⟩ := hq hr2
  have hu : u1 = u2 := ru1.symm.trans ru2
  have hv : v1 = v2 := rv1.symm.trans rv2
  subst hu hv
  have hpar : (q1 = 0 ∨ q1 = 2) ↔ (q2 = 0 ∨ q2 = 2) := par1.trans par2.symm
  fin_cases q1 <;> fin_cases q2
  · exact hne rfl
  · simp at hpar
  · simp [triQuarters_eq] at hr1 hr2; rcases hr1 with rfl | rfl <;> rcases hr2 with h | h <;> simp at h
  · simp at hpar
  · simp at hpar
  · exact hne rfl
  · simp at hpar
  · simp [triQuarters_eq] at hr1 hr2; rcases hr1 with rfl | rfl <;> rcases hr2 with h | h <;> simp at h
  · simp [triQuarters_eq] at hr1 hr2; rcases hr1 with rfl | rfl <;> rcases hr2 with h | h <;> simp at h
  · simp at hpar
  · exact hne rfl
  · simp at hpar
  · simp at hpar
  · simp [triQuarters_eq] at hr1 hr2; rcases hr1 with rfl | rfl <;> rcases hr2 with h | h <;> simp at h
  · simp at hpar
  · exact hne rfl

lemma qtr_cover_cell {A : Finset Cell} {S : Finset Tri}
    (hcov : S.biUnion triQuarters = A.biUnion cellQuarters) :
    pieceSet S = shape A := by
  ext z
  constructor
  · intro hz
    simp only [pieceSet, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨t, ht, hzt⟩ := hz
    rcases t with ⟨u, v, q⟩
    have hqmem : (u, v, match q with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2) ∈ A.biUnion cellQuarters := by
      rw [← hcov]
      refine Finset.mem_biUnion.mpr ⟨(u, v, q), ht, ?_⟩
      fin_cases q <;> simp [triQuarters]
    rcases Finset.mem_biUnion.mp hqmem with ⟨p, hp, hpc⟩
    have hcell : (u, v) = p := by
      simp [cellQuarters] at hpc
      rcases hpc with h | h | h | h <;> exact Prod.ext h.1 h.2.1
    refine ⟨p, hp, ?_⟩
    rw [← hcell]
    fin_cases q <;> simp [triSet] at hzt <;> exact ⟨hzt.1, hzt.2.1, hzt.2.2.1, hzt.2.2.2.1⟩
  · intro hz
    obtain ⟨p, hp, hzp⟩ := hz
    -- Case split on which quarter of cell p contains z
    let dx := z.re - p.1
    let dy := z.im - p.2
    have hmem_tri : ∀ k : Fin 4,
        (∃ t ∈ S, (p.1, p.2, k) ∈ triQuarters t) := by
      intro k
      have hk : (p.1, p.2, k) ∈ A.biUnion cellQuarters := by
        refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
        fin_cases k <;> simp [cellQuarters]
      rw [← hcov] at hk
      exact Finset.mem_biUnion.mp hk
    by_cases h1 : dx + dy ≤ 1
    · by_cases h2 : dy ≤ dx
      · -- quarter S (0)
        obtain ⟨t, ht, hqt⟩ := hmem_tri 0
        rcases t with ⟨u, v, q⟩
        fin_cases q <;> simp [triQuarters_eq] at hqt
        · rcases hqt with ⟨rfl, rfl⟩; exact Set.mem_biUnion ht (by simp [triSet]; exact ⟨hzp.1, hzp.2.1, hzp.2.2.1, hzp.2.2.2, by linarith⟩)
        · rcases hqt with ⟨rfl, rfl⟩; exact Set.mem_biUnion ht (by simp [triSet]; exact ⟨hzp.1, hzp.2.1, hzp.2.2.1, hzp.2.2.2, by linarith⟩)
      · -- quarter W (3)
        obtain ⟨t, ht, hqt⟩ := hmem_tri 3
        rcases t with ⟨u, v, q⟩
        fin_cases q <;> simp [triQuarters_eq] at hqt
        · rcases hqt with ⟨rfl, rfl⟩; exact Set.mem_biUnion ht (by simp [triSet]; exact ⟨hzp.1, hzp.2.1, hzp.2.2.1, hzp.2.2.2, by linarith⟩)
        · rcases hqt with ⟨rfl, rfl⟩; exact Set.mem_biUnion ht (by simp [triSet]; exact ⟨hzp.1, hzp.2.1, hzp.2.2.1, hzp.2.2.2, by linarith⟩)
    · by_cases h2 : dy ≤ dx
      · -- quarter E (1)
        obtain ⟨t, ht, hqt⟩ := hmem_tri 1
        rcases t with ⟨u, v, q⟩
        fin_cases q <;> simp [triQuarters_eq] at hqt
        · rcases hqt with ⟨rfl, rfl⟩; exact Set.mem_biUnion ht (by simp [triSet]; exact ⟨hzp.1, hzp.2.1, hzp.2.2.1, hzp.2.2.2, by linarith⟩)
        · rcases hqt with ⟨rfl, rfl⟩; exact Set.mem_biUnion ht (by simp [triSet]; exact ⟨hzp.1, hzp.2.1, hzp.2.2.1, hzp.2.2.2, by linarith⟩)
      · -- quarter N (2)
        obtain ⟨t, ht, hqt⟩ := hmem_tri 2
        rcases t with ⟨u, v, q⟩
        fin_cases q <;> simp [triQuarters_eq] at hqt
        · rcases hqt with ⟨rfl, rfl⟩; exact Set.mem_biUnion ht (by simp [triSet]; exact ⟨hzp.1, hzp.2.1, hzp.2.2.1, hzp.2.2.2, by linarith⟩)
        · rcases hqt with ⟨rfl, rfl⟩; exact Set.mem_biUnion ht (by simp [triSet]; exact ⟨hzp.1, hzp.2.1, hzp.2.2.1, hzp.2.2.2, by linarith⟩)

theorem h2_proof : OMA.R_mse_253518_c2_R1.H2 := by
  intro A n ⟨P, copy, rot, dv, hP, hcov, hdisj, hTcov, hTdisj⟩
  have hTcov' : Finset.univ.biUnion (fun i => (P i).image (rotTransTri (rot i) (dv i))) = tgtTris A := hTcov
  have hTdisj' : Pairwise (fun i j => Disjoint ((P i).image (rotTransTri (rot i) (dv i))) ((P j).image (rotTransTri (rot j) (dv j)))) := hTdisj
  have hP' : ∀ i, (P i).Nonempty ∧ triConnected (P i) := hP
  have hcov' : ∀ c : Bool, ((Finset.univ.filter (fun i => copy i = c)).biUnion (fun i => (P i).biUnion triQuarters)) = A.biUnion cellQuarters := hcov
  have hdisj' : ∀ i j, i ≠ j → copy i = copy j → Disjoint ((P i).biUnion triQuarters) ((P j).biUnion triQuarters) := hdisj
  have hTimg : ∀ k, (fun z : ℂ => Complex.I ^ (rot k).val * z + (((dv k).1 : ℂ) + ((dv k).2 : ℂ) * Complex.I)) '' pieceSet (P k) =
      pieceSet ((P k).image (rotTransTri (rot k) (dv k))) := by
    intro k
    ext w
    simp only [pieceSet, Set.mem_image, Set.mem_iUnion, Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨z, ⟨t, ht, hzt⟩, rfl⟩
      exact ⟨rotTransTri (rot k) (dv k) t, ⟨t, ht, rfl⟩,
        (rotTransTri_image (rot k) (dv k) t).subset ⟨z, hzt, rfl⟩⟩
    · rintro ⟨t', ⟨t, ht, rfl⟩, hwt'⟩
      have := (rotTransTri_image (rot k) (dv k) t).symm.subset hwt'
      obtain ⟨z, hzt, rfl⟩ := this
      exact ⟨z, ⟨t, ht, hzt⟩, rfl⟩
  refine ⟨fun i => pieceSet (P i), copy, fun i => Complex.I ^ (rot i).val,
    fun i => ((dv i).1 : ℂ) + ((dv i).2 : ℂ) * Complex.I, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hne, hconn⟩ := hP' i
    refine ⟨isConnected_interior_pieceSet hne hconn, closure_interior_pieceSet (P i),
      volume_frontier_pieceSet (P i), by simp⟩
  · intro c
    have hEq : {z | ∃ i, copy i = c ∧ z ∈ pieceSet (P i)} =
        pieceSet ((Finset.univ.filter (fun i => copy i = c)).biUnion P) := by
      ext z
      simp [pieceSet]
    rw [hEq]
    apply qtr_cover_cell
    rw [Finset.biUnion_biUnion]
    exact hcov' c
  · intro i j hij hcc
    exact disjoint_interior_pieceSet (hdisj' i j hij hcc)
  · simp only [hTimg]
    have hEq : (⋃ i, pieceSet ((P i).image (rotTransTri (rot i) (dv i)))) =
        pieceSet (Finset.univ.biUnion fun i => (P i).image (rotTransTri (rot i) (dv i))) := by
      ext z
      simp only [pieceSet, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, exists_prop]
      exact ⟨fun ⟨i, t, ht, hz⟩ => ⟨t, ⟨i, ht⟩, hz⟩, fun ⟨t, ⟨i, ht⟩, hz⟩ => ⟨i, t, ht, hz⟩⟩
    rw [hEq, hTcov', tgtTris_pieceSet_eq]
  · intro i j hij
    simp only [hTimg]
    apply disjoint_interior_pieceSet
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rcases Finset.mem_biUnion.mp hr1 with ⟨t1, ht1, hrt1⟩
    rcases Finset.mem_biUnion.mp hr2 with ⟨t2, ht2, hrt2⟩
    have h1tgt : t1 ∈ tgtTris A := hTcov' ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht1⟩
    have h2tgt : t2 ∈ tgtTris A := hTcov' ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ht2⟩
    have hne : t1 ≠ t2 := fun h => Finset.disjoint_left.mp (hTdisj' hij) ht1 (h ▸ ht2)
    exact Finset.disjoint_left.mp (tgtTris_disjoint_quarters h1tgt h2tgt hne) hrt1 hrt2

end OMA.P_mse_253518_c2_R1_H2

theorem OMA.solution : OMA.R_mse_253518_c2_R1.H2 := OMA.P_mse_253518_c2_R1_H2.h2_proof
