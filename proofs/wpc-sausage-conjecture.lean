import OMAStatements.S_wpc_sausage_conjecture
/-
根据 Rory Stolzenberg 的 The sausage conjecture in dimensions five and higher
(arXiv:2612.12173) 及其 Apache-2.0 源码改写。
https://github.com/RoryStolzenberg/sausage-conjecture-lean
本文将共线、单元体积和远邻估计移植到 OMA。近邻部分改用正交投影递推，
五维由二次下界和两次显式积分得到，不使用外部数值证书。
-/
section
open MeasureTheory Metric Set OMA.S_wpc_sausage_conjecture
open scoped Pointwise RealInnerProductSpace
namespace OMA.R_wpc_sausage_conjecture_R3
def H1 : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.Nonempty →
    let κ := fun m : ℕ => Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)
    let D := convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin d))) + closedBall 0 1
    let b := 2 * ((C.card : ℝ) - 1) * κ (d - 1) + κ d
    ((∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y) → Collinear ℝ (C : Set (EuclideanSpace ℝ (Fin d))) → b ≤ volume.real D) ∧
    ((∃ a v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
      C = (Finset.range C.card).image (fun i : ℕ => a + (2 * (i : ℝ)) • v)) →
        volume.real D = b)
def H2 : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.Nonempty →
    let κ := fun m : ℕ => Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)
    let D := convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin d))) + closedBall 0 1
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
    let ω := (σ univ)⁻¹ • σ
    let μ := fun c : EuclideanSpace ℝ (Fin d) =>
      (2 - κ d / κ (d - 1)) * ω.real {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ∀ y ∈ convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin d))), ⟪(u : EuclideanSpace ℝ (Fin d)), y - c⟫ ≤ 0} +
      volume.real ({x | ∀ b ∈ C, dist x c ≤ dist x b} ∩ D) / κ (d - 1) - 2
    (∀ c ∈ C, 0 ≤ μ c) →
      2 * ((C.card : ℝ) - 1) * κ (d - 1) + κ d ≤ volume.real D
def H3 : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ C : Finset (EuclideanSpace ℝ (Fin d)),
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y) →
    ¬Collinear ℝ (C : Set (EuclideanSpace ℝ (Fin d))) →
    let κ := fun m : ℕ => Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)
    let D := convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin d))) + closedBall 0 1
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
    let ω := (σ univ)⁻¹ • σ
    let μ := fun c : EuclideanSpace ℝ (Fin d) =>
      (2 - κ d / κ (d - 1)) * ω.real {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ∀ y ∈ convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin d))), ⟪(u : EuclideanSpace ℝ (Fin d)), y - c⟫ ≤ 0} +
      volume.real ({x | ∀ b ∈ C, dist x c ≤ dist x b} ∩ D) / κ (d - 1) - 2
    ∀ c ∈ C, 0 ≤ μ c
private lemma hull_eq {n k : ℕ} (c : Fin k → EuclideanSpace ℝ (Fin n)) :
    hullVolume c = volume (convexHull ℝ (Set.range c) + closedBall 0 1) := by
  have hu : (⋃ i, closedBall (c i) 1) = Set.range c + closedBall 0 1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨c i, ⟨i, rfl⟩, x - c i, by simpa [dist_eq_norm] using hi, by abel⟩
    · rintro ⟨_, ⟨i, rfl⟩, z, hz, rfl⟩
      exact mem_iUnion.mpr ⟨i, by simpa [dist_eq_norm] using hz⟩
  rw [hullVolume, hu, convexHull_add, (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).convexHull_eq]
private lemma card_range_of_sep {n k : ℕ} {c : Fin k → EuclideanSpace ℝ (Fin n)}
    (h : Pairwise fun i j => 2 ≤ dist (c i) (c j)) :
    (Finset.univ.image c).card = k := by
  classical
  have hi : Function.Injective c := by
    intro i j hij
    by_contra hn
    have : 2 ≤ dist (c i) (c j) := h hn
    rw [hij, dist_self] at this
    norm_num at this
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
theorem main : H1 → H2 → H3 → type_of% @OMA.S_wpc_sausage_conjecture.main := by
  classical
  intro line sumCells localBound n hn k hk c hc
  let e : Fin n := ⟨0, by omega⟩
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single e 1
  let s := sausage n k (by omega)
  let S := Finset.univ.image s
  let C := Finset.univ.image c
  have sc (i : Fin k) : s i = 0 + (2 * (i.val : ℝ)) • v := by
    ext j
    by_cases he : j = e <;> simp [s, sausage, v, e] at he ⊢
  have hs : Function.Injective s := by
    intro i j h
    have ht := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x e) h
    change (s i) e = (s j) e at ht
    simp [s, sausage, e] at ht
    omega
  have ns : S.card = k := by
    rw [show S = Finset.univ.image s from rfl, Finset.card_image_of_injective _ hs,
      Finset.card_univ, Fintype.card_fin]
  have nc : C.card = k := card_range_of_sep hc
  have sne : S.Nonempty := Finset.card_pos.mp (by omega)
  have cne : C.Nonempty := Finset.card_pos.mp (by omega)
  have shape : S = (Finset.range S.card).image (fun i : ℕ => 0 + (2 * (i : ℝ)) • v) := by
    rw [ns]
    ext x
    constructor
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, (sc i).symm⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, sc _⟩
  have pack : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y := by
    intro x hx y hy hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact hc (fun h => hne (congrArg c h))
  have valS := (line n hn S sne).2 ⟨0, v, by simp [v], shape⟩
  have valC : 2 * ((C.card : ℝ) - 1) * (Real.sqrt Real.pi ^ (n - 1) /
      Real.Gamma (((n - 1 : ℕ) : ℝ) / 2 + 1)) +
      (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) ≤
      volume.real (convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin n))) + closedBall 0 1) := by
    by_cases h : Collinear ℝ (C : Set (EuclideanSpace ℝ (Fin n)))
    · exact (line n hn C cne).1 pack h
    exact sumCells n hn C cne (localBound n hn C pack h)
  have cs : (S : Set (EuclideanSpace ℝ (Fin n))) = Set.range s := by simp [S]
  have cc : (C : Set (EuclideanSpace ℝ (Fin n))) = Set.range c := by simp [C]
  change hullVolume s ≤ hullVolume c
  rw [hull_eq, hull_eq, ← cs, ← cc]
  apply (ENNReal.toReal_le_toReal
    ((S.finite_toSet.isCompact_convexHull ℝ).add (isCompact_closedBall _ _)).measure_lt_top.ne
    ((C.finite_toSet.isCompact_convexHull ℝ).add (isCompact_closedBall _ _)).measure_lt_top.ne).mp
  rw [ns] at valS
  rw [nc] at valC
  exact valS.le.trans valC
end OMA.R_wpc_sausage_conjecture_R3
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped Real Pointwise RealInnerProductSpace
namespace OMA.R_wpc_sausage_conjecture_R3_H3_R1
def H1 : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ C : Finset (EuclideanSpace ℝ (Fin d)),
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y) →
    ¬Collinear ℝ (C : Set (EuclideanSpace ℝ (Fin d))) →
    let κ := fun m : ℕ => Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)
    let D := convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin d))) + closedBall 0 1
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
    let ω := (σ univ)⁻¹ • σ
    let μ := fun c : EuclideanSpace ℝ (Fin d) =>
      (2 - κ d / κ (d - 1)) * ω.real {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ∀ y ∈ convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin d))), ⟪(u : EuclideanSpace ℝ (Fin d)), y - c⟫ ≤ 0} +
      volume.real ({x | ∀ b ∈ C, dist x c ≤ dist x b} ∩ D) / κ (d - 1) - 2
    ∀ c ∈ C,
    let E := EuclideanSpace ℝ (Fin d)
    let Q := (C.erase c).filter (fun b => dist b c < 2 * √2)
    let M := (
          let A := Q.image (fun b => ‖b - c‖⁻¹ • (b - c))
          let B := fun u : E => if h : A.Nonempty then A.inf' h (fun η => angle u η) else π
          let w := fun u : E => if h : Q.Nonempty then Q.inf' h (fun b =>
            if 0 < Real.cos (angle u (b - c)) then dist b c / 2 / Real.cos (angle u (b - c))
            else √2) else √2
          let r := fun u : E => min (min (w u) (√2)) (if Real.sin (B u) = 0 then √2
            else min (1 / Real.sin (B u)) (√2))
          ∫ u in {u : sphere (0 : E) 1 |
            0 < (if h : A.Nonempty then A.sup' h (fun η => ⟪(u : E), η⟫) else -1)},
            (κ d / κ (d - 1) * r (u : E) ^ d - 2) ∂ω)
    M ≤ μ c
def H2 : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ (c : EuclideanSpace ℝ (Fin d)) (Q : Finset (EuclideanSpace ℝ (Fin d))),
    (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 2 ≤ dist x y) →
    (∀ x ∈ Q, 2 ≤ dist x c ∧ dist x c < 2 * √2) →
    let E := EuclideanSpace ℝ (Fin d)
    let κ := fun m : ℕ => Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
    let ω := (σ univ)⁻¹ • σ
    0 ≤ (
        let A := Q.image (fun b => ‖b - c‖⁻¹ • (b - c))
        let B := fun u : E => if h : A.Nonempty then A.inf' h (fun η => angle u η) else π
        let w := fun u : E => if h : Q.Nonempty then Q.inf' h (fun b =>
          if 0 < Real.cos (angle u (b - c)) then dist b c / 2 / Real.cos (angle u (b - c))
          else √2) else √2
        let r := fun u : E => min (min (w u) (√2)) (if Real.sin (B u) = 0 then √2
          else min (1 / Real.sin (B u)) (√2))
        ∫ u in {u : sphere (0 : E) 1 |
          0 < (if h : A.Nonempty then A.sup' h (fun η => ⟪(u : E), η⟫) else -1)},
          (κ d / κ (d - 1) * r (u : E) ^ d - 2) ∂ω)
theorem main : H1 → H2 → OMA.R_wpc_sausage_conjecture_R3.H3 := by
  classical
  intro far near d hd C hp hcol
  dsimp only
  intro c hc
  refine le_trans ?_ (far d hd C hp hcol c hc)
  apply near d hd c ((C.erase c).filter (fun b => dist b c < 2 * √2))
  · intro a ha b hb hne
    exact hp a (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1)
      b (Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1) hne
  · intro b hb
    obtain ⟨he, hl⟩ := Finset.mem_filter.mp hb
    obtain ⟨hne, hc'⟩ := Finset.mem_erase.mp he
    exact ⟨hp b hc' c hc hne, hl⟩
end OMA.R_wpc_sausage_conjecture_R3_H3_R1
end
section
section
open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace LineCore
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def kappa (m : ℕ) : ℝ := Real.sqrt Real.pi ^ m / Real.Gamma (m / 2 + 1)
lemma kappa_pos (m : ℕ) : 0 < kappa m := by
  unfold kappa
  have : 0 < (m : ℝ) / 2 + 1 := by positivity
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos this)
lemma kappa_zero : kappa 0 = 1 := by simp [kappa]
lemma volume_closedBall_eq_kappa {d : ℕ} (hd : 1 ≤ d) (x : E d) :
    volume (closedBall x 1) = ENNReal.ofReal (kappa d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
  simp [kappa]
def IsPacking {d : ℕ} (C : Finset (E d)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y
def hullBody {d : ℕ} (C : Finset (E d)) : Set (E d) :=
  convexHull ℝ (C : Set (E d)) + closedBall (0 : E d) 1
def sausageBound (d n : ℕ) : ℝ := 2 * ((n : ℝ) - 1) * kappa (d - 1) + kappa d
def IsSausage {d : ℕ} (C : Finset (E d)) : Prop :=
  ∃ a v : E d, ‖v‖ = 1 ∧
    C = (Finset.range C.card).image (fun i : ℕ => a + (2 * (i : ℝ)) • v)
end LineCore
end
end
section
open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace LineCore
private lemma aux_line_gaps (T : Finset ℝ) (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2 ≤ |x - y|)
    (hne : T.Nonempty) :
    2 * ((T.card : ℝ) - 1) ≤ T.max' hne - T.min' hne ∧
      (T.max' hne - T.min' hne = 2 * ((T.card : ℝ) - 1) →
        T = (Finset.range T.card).image (fun i : ℕ => T.min' hne + 2 * (i : ℝ))) := by
  induction T using Finset.induction_on_max with
  | empty => exact absurd hne (by simp)
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hsep' : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 ≤ |x - y| := fun x hx y hy hxy =>
      hsep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    obtain ⟨ih1, ih2⟩ := ih hsep' hs
    have hmax : (insert a s).max' hne = a := by
      rw [Finset.max'_insert a s hs]
      exact max_eq_left (hlt _ (s.max'_mem hs)).le
    have hmin : (insert a s).min' hne = s.min' hs := by
      rw [Finset.min'_insert a s hs]
      exact min_eq_right ((s.min'_le _ (s.max'_mem hs)).trans (hlt _ (s.max'_mem hs)).le)
    have hcard : ((insert a s).card : ℝ) = s.card + 1 := by
      rw [Finset.card_insert_of_notMem has]; push_cast; ring
    have hgap : 2 ≤ a - s.max' hs := by
      have h := hsep a (Finset.mem_insert_self a s) (s.max' hs)
        (Finset.mem_insert_of_mem (s.max'_mem hs)) (hlt _ (s.max'_mem hs)).ne'
      rwa [abs_of_pos (sub_pos.2 (hlt _ (s.max'_mem hs)))] at h
    rw [hmax, hmin, hcard]
    refine ⟨by linarith, fun heq => ?_⟩
    have h1 : s.max' hs - s.min' hs = 2 * ((s.card : ℝ) - 1) := by linarith
    have h2 := ih2 h1
    have ha : a = s.min' hs + 2 * (s.card : ℝ) := by linarith
    rw [Finset.card_insert_of_notMem has, Finset.range_add_one, Finset.image_insert, ← h2, ha]
private def aux_par {d : ℕ} (p₀ e p : E d) : ℝ := ⟪p - p₀, e⟫
private lemma aux_collinear_unit {d : ℕ} {s : Set (E d)} (h : Collinear ℝ s) {p₀ q : E d}
    (hp₀ : p₀ ∈ s) (hq : q ∈ s) (hqp : q ≠ p₀) :
    ∃ e : E d, ‖e‖ = 1 ∧ ∀ p ∈ s, p = p₀ + aux_par p₀ e p • e := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp₀).1 h
  have hv0 : v ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hv q hq
    exact hqp (by simpa using hr)
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne'], ?_⟩
  intro p hp
  obtain ⟨r, hr⟩ := hv p hp
  rw [vadd_eq_add] at hr
  have hsub : p - p₀ = r • v := by rw [hr]; abel
  rw [aux_par, hsub, smul_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hr]
  rw [add_comm]
  congr 2
  field_simp
section line
variable {d : ℕ} {C : Finset (E d)} {p₀ e : E d}
private lemma aux_sub_eq (hC : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e) {p q : E d} (hp : p ∈ C)
    (hq : q ∈ C) : p - q = (aux_par p₀ e p - aux_par p₀ e q) • e := by
  calc p - q = (p₀ + aux_par p₀ e p • e) - (p₀ + aux_par p₀ e q • e) := by
          rw [← hC p hp, ← hC q hq]
    _ = _ := by rw [sub_smul]; abel
private lemma aux_dist_par (he : ‖e‖ = 1) (hC : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e) {p q : E d}
    (hp : p ∈ C) (hq : q ∈ C) : dist p q = |aux_par p₀ e p - aux_par p₀ e q| := by
  rw [dist_eq_norm, aux_sub_eq hC hp hq, norm_smul, he, mul_one, Real.norm_eq_abs]
private lemma aux_par_injOn (hC : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e) :
    Set.InjOn (aux_par p₀ e) (C : Set (E d)) := by
  intro p hp q hq hpq
  rw [hC p hp, hC q hq, hpq]
private lemma aux_image_par (hC : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e) :
    C = (C.image (aux_par p₀ e)).image (fun t : ℝ => p₀ + t • e) := by
  rw [Finset.image_image]
  ext p
  constructor
  · intro hp; exact Finset.mem_image.2 ⟨p, hp, (hC p hp).symm⟩
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    simpa [← hC q hq] using hq
private lemma aux_line_facts (he : ‖e‖ = 1) (hC : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e)
    (hne : (C.image (aux_par p₀ e)).Nonempty) :
    let T := C.image (aux_par p₀ e)
    p₀ + T.min' hne • e ∈ C ∧ p₀ + T.max' hne • e ∈ C ∧
      diam (C : Set (E d)) = T.max' hne - T.min' hne ∧
      dist (p₀ + T.min' hne • e) (p₀ + T.max' hne • e) = T.max' hne - T.min' hne ∧
      convexHull ℝ (C : Set (E d)) = segment ℝ (p₀ + T.min' hne • e) (p₀ + T.max' hne • e) := by
  intro T
  have hmemT : ∀ t ∈ T, p₀ + t • e ∈ C := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
    rwa [← hC p hp]
  have hlo := hmemT _ (T.min'_mem hne)
  have hhi := hmemT _ (T.max'_mem hne)
  have hle : T.min' hne ≤ T.max' hne := T.min'_le _ (T.max'_mem hne)
  have hab : dist (p₀ + T.min' hne • e) (p₀ + T.max' hne • e) = T.max' hne - T.min' hne := by
    rw [dist_eq_norm, show p₀ + T.min' hne • e - (p₀ + T.max' hne • e) =
      (T.min' hne - T.max' hne) • e by rw [sub_smul]; abel, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
  have hparT : ∀ p ∈ C, T.min' hne ≤ aux_par p₀ e p ∧ aux_par p₀ e p ≤ T.max' hne := fun p hp =>
    ⟨T.min'_le _ (Finset.mem_image_of_mem _ hp), T.le_max' _ (Finset.mem_image_of_mem _ hp)⟩
  refine ⟨hlo, hhi, ?_, hab, ?_⟩
  · apply le_antisymm
    · apply diam_le_of_forall_dist_le (sub_nonneg.2 hle)
      intro p hp q hq
      rw [aux_dist_par he hC hp hq, abs_le]
      have := hparT p hp; have := hparT q hq
      constructor <;> linarith
    · rw [← hab]
      exact dist_le_diam_of_mem C.finite_toSet.isBounded hlo hhi
  · apply Subset.antisymm
    · apply convexHull_min _ (convex_segment _ _)
      intro p hp
      have hp' : p ∈ C := hp
      set g : ℝ →ᵃ[ℝ] E d := AffineMap.lineMap p₀ (p₀ + e)
      have hg : ∀ t, g t = p₀ + t • e := fun t => by
        simp only [g, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left]
        abel
      rw [← hg, ← hg, ← image_segment, segment_eq_Icc hle, hC p hp', ← hg]
      exact mem_image_of_mem _ (hparT p hp')
    · exact segment_subset_convexHull hlo hhi
end line
private lemma aux_par_sep {d : ℕ} {C : Finset (E d)} {p₀ e : E d} (he : ‖e‖ = 1)
    (hC : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e) (hP : IsPacking C) :
    ∀ x ∈ C.image (aux_par p₀ e), ∀ y ∈ C.image (aux_par p₀ e), x ≠ y → 2 ≤ |x - y| := by
  intro x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
  rw [← aux_dist_par he hC hp hq]
  exact hP p hp q hq (fun h => hxy (by rw [h]))
private lemma aux_isSausage_collinear_diam {d : ℕ} {C : Finset (E d)} (hn : C.Nonempty)
    (hS : IsSausage C) :
    Collinear ℝ (C : Set (E d)) ∧ diam (C : Set (E d)) = 2 * ((C.card : ℝ) - 1) := by
  obtain ⟨a, v, hv, hCeq⟩ := hS
  set n := C.card with hn'
  have hmem : ∀ p, p ∈ C ↔ ∃ i ∈ Finset.range n, a + (2 * (i : ℝ)) • v = p := fun p => by
    rw [Finset.ext_iff.1 hCeq p, Finset.mem_image]
  have hpos : 0 < n := Finset.card_pos.2 hn
  refine ⟨?_, ?_⟩
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, v, fun p hp => ?_⟩
    obtain ⟨i, -, rfl⟩ := (hmem p).1 hp
    exact ⟨2 * i, by rw [vadd_eq_add, add_comm]⟩
  · have hd : ∀ i j : ℕ, dist (a + (2 * (i : ℝ)) • v) (a + (2 * (j : ℝ)) • v) =
        |2 * (i : ℝ) - 2 * j| := fun i j => by
      rw [dist_eq_norm, show a + (2 * (i : ℝ)) • v - (a + (2 * (j : ℝ)) • v) =
        (2 * (i : ℝ) - 2 * j) • v by rw [sub_smul]; abel, norm_smul, hv, mul_one,
        Real.norm_eq_abs]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    apply le_antisymm
    · apply diam_le_of_forall_dist_le (by linarith)
      intro p hp q hq
      obtain ⟨i, hi, rfl⟩ := (hmem p).1 hp
      obtain ⟨j, hj, rfl⟩ := (hmem q).1 hq
      rw [hd, abs_le]
      have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      constructor <;> linarith
    · have h0 : a + (2 * ((0 : ℕ) : ℝ)) • v ∈ C := (hmem _).2 ⟨0, Finset.mem_range.2 hpos, rfl⟩
      have h1 : a + (2 * ((n - 1 : ℕ) : ℝ)) • v ∈ C :=
        (hmem _).2 ⟨n - 1, Finset.mem_range.2 (by omega), rfl⟩
      have := dist_le_diam_of_mem C.finite_toSet.isBounded h0 h1
      rw [hd, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_zero, Nat.cast_one, mul_zero, zero_sub,
        abs_neg, abs_of_nonneg (by linarith)] at this
      exact this
private lemma aux_capsule_split {d : ℕ} {e : E d} (he : ‖e‖ = 1) :
    MeasurePreserving (fun q : ℝ × (ℝ ∙ e)ᗮ => q.1 • e + (q.2 : E d))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ e)ᗮ)) volume := by
  set S := (ℝ ∙ e)
  have h1 : MeasurePreserving (Prod.map (LinearIsometryEquiv.toSpanUnitSingleton e he)
      (id : S ᗮ → Sᗮ)) ((volume : Measure ℝ).prod (volume : Measure Sᗮ))
      ((volume : Measure S).prod (volume : Measure Sᗮ)) :=
    (LinearIsometryEquiv.measurePreserving _).prod (MeasurePreserving.id _)
  have h2 := (WithLp.volume_preserving_toLp S Sᗮ)
  have h3 := (S.orthogonalDecomposition.symm).measurePreserving
  exact h3.comp (h2.comp h1)
private lemma aux_capsule_real {ℓ ρ s : ℝ} (hℓ : 0 ≤ ℓ) (hρ : 0 ≤ ρ) :
    (∃ t, 0 ≤ t ∧ t ≤ ℓ ∧ (s - t) ^ 2 + ρ ^ 2 ≤ 1) ↔
      ρ ≤ 1 ∧ -√(1 - ρ ^ 2) ≤ s ∧ s ≤ ℓ + √(1 - ρ ^ 2) := by
  constructor
  · rintro ⟨t, ht0, htℓ, h⟩
    have hR := Real.abs_le_sqrt (x := s - t) (y := 1 - ρ ^ 2) (by linarith)
    rw [abs_le] at hR
    refine ⟨by nlinarith [sq_nonneg (s - t)], by linarith, by linarith⟩
  · rintro ⟨hρ1, hlo, hhi⟩
    have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    have hR2 := Real.sq_sqrt h1
    have hR0 := Real.sqrt_nonneg (1 - ρ ^ 2)
    refine ⟨max 0 (min s ℓ), le_max_left _ _, max_le hℓ (min_le_right _ _), ?_⟩
    rcases le_total s 0 with hs | hs
    · rw [min_eq_left (hs.trans hℓ), max_eq_left hs]; nlinarith
    rcases le_total s ℓ with hs' | hs'
    · rw [min_eq_left hs', max_eq_right hs]; nlinarith
    · rw [min_eq_right hs', max_eq_right hℓ]; nlinarith
private lemma aux_segment_eq_image {d : ℕ} (a e : E d) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    segment ℝ a (a + ℓ • e) = (fun t : ℝ => a + t • e) '' Icc 0 ℓ := by
  set g : ℝ →ᵃ[ℝ] E d := AffineMap.lineMap a (a + e)
  have hg : ∀ t, g t = a + t • e := fun t => by
    simp only [g, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left]
    abel
  have : (fun t : ℝ => a + t • e) = g := funext fun t => (hg t).symm
  rw [this, ← segment_eq_Icc hℓ, image_segment, hg, hg, zero_smul, add_zero]
private lemma aux_mem_capsule_iff {d : ℕ} {e : E d} (he : ‖e‖ = 1) (a : E d) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (s : ℝ) (w : (ℝ ∙ e)ᗮ) :
    a + (s • e + (w : E d)) ∈ segment ℝ a (a + ℓ • e) + closedBall (0 : E d) 1 ↔
      ‖w‖ ≤ 1 ∧ -√(1 - ‖w‖ ^ 2) ≤ s ∧ s ≤ ℓ + √(1 - ‖w‖ ^ 2) := by
  have hw0 : ⟪e, (w : E d)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
  have hnorm : ∀ t : ℝ, ‖a + (s • e + (w : E d)) - (a + t • e)‖ ^ 2 = (s - t) ^ 2 + ‖w‖ ^ 2 := by
    intro t
    have hsub : a + (s • e + (w : E d)) - (a + t • e) = (s - t) • e + (w : E d) := by
      rw [sub_smul]; abel
    have hperp : ⟪(s - t) • e, (w : E d)⟫ = 0 := by rw [real_inner_smul_left, hw0, mul_zero]
    rw [hsub, norm_add_sq_real, hperp, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      Submodule.norm_coe]
    ring
  rw [← aux_capsule_real hℓ (norm_nonneg w), aux_segment_eq_image a e hℓ]
  constructor
  · rintro ⟨y, ⟨t, ⟨ht0, htℓ⟩, rfl⟩, z, hz, hyz⟩
    refine ⟨t, ht0, htℓ, ?_⟩
    rw [← hnorm t, ← hyz, add_sub_cancel_left]
    rw [mem_closedBall_zero_iff] at hz
    nlinarith [norm_nonneg z]
  · rintro ⟨t, ht0, htℓ, h⟩
    refine ⟨a + t • e, ⟨t, ⟨ht0, htℓ⟩, rfl⟩, a + (s • e + (w : E d)) - (a + t • e), ?_,
      add_sub_cancel _ _⟩
    rw [mem_closedBall_zero_iff]
    rw [← hnorm t] at h
    nlinarith [norm_nonneg (a + (s • e + (w : E d)) - (a + t • e))]
private lemma aux_volume_capsule_slice {d : ℕ} {e : E d} (he : ‖e‖ = 1) (a : E d) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) :
    volume (segment ℝ a (a + ℓ • e) + closedBall (0 : E d) 1) =
      ∫⁻ w : (ℝ ∙ e)ᗮ, (closedBall (0 : (ℝ ∙ e)ᗮ) 1).indicator
        (fun w => ENNReal.ofReal (ℓ + 2 * √(1 - ‖w‖ ^ 2))) w := by
  set S := segment ℝ a (a + ℓ • e) + closedBall (0 : E d) 1
  have hSc : IsCompact S := by
    refine IsCompact.add ?_ (isCompact_closedBall _ _)
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  have hφ : MeasurePreserving (fun q : ℝ × (ℝ ∙ e)ᗮ => a + (q.1 • e + (q.2 : E d)))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ e)ᗮ)) volume :=
    (measurePreserving_add_left volume a).comp (aux_capsule_split he)
  rw [← hφ.measure_preimage hSm.nullMeasurableSet,
    Measure.prod_apply_symm (hφ.measurable hSm)]
  refine lintegral_congr fun w => ?_
  have hslice : (fun s : ℝ => (s, w)) ⁻¹'
      ((fun q : ℝ × (ℝ ∙ e)ᗮ => a + (q.1 • e + (q.2 : E d))) ⁻¹' S) =
      {s : ℝ | ‖w‖ ≤ 1 ∧ -√(1 - ‖w‖ ^ 2) ≤ s ∧ s ≤ ℓ + √(1 - ‖w‖ ^ 2)} := by
    ext s
    exact aux_mem_capsule_iff he a hℓ s w
  rw [hslice]
  by_cases hw : ‖w‖ ≤ 1
  · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hw)]
    have : {s : ℝ | ‖w‖ ≤ 1 ∧ -√(1 - ‖w‖ ^ 2) ≤ s ∧ s ≤ ℓ + √(1 - ‖w‖ ^ 2)} =
        Icc (-√(1 - ‖w‖ ^ 2)) (ℓ + √(1 - ‖w‖ ^ 2)) := by
      ext s; simp only [mem_ofPred_eq, mem_Icc, hw, true_and]
    rw [this, Real.volume_Icc]
    congr 1; ring
  · rw [indicator_of_notMem (fun h => hw (mem_closedBall_zero_iff.1 h))]
    have : {s : ℝ | ‖w‖ ≤ 1 ∧ -√(1 - ‖w‖ ^ 2) ≤ s ∧ s ≤ ℓ + √(1 - ‖w‖ ^ 2)} = ∅ := by
      ext s; simp only [mem_ofPred_eq, hw, false_and, mem_empty_iff_false]
    rw [this, measure_empty]
private lemma aux_volume_closedBall_orthogonal {d : ℕ} (hd : 1 ≤ d) {e : E d} (he : ‖e‖ = 1) :
    volume (closedBall (0 : (ℝ ∙ e)ᗮ) 1) = ENNReal.ofReal (kappa (d - 1)) := by
  have hfr : Module.finrank ℝ (ℝ ∙ e)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton (by rintro rfl; simp at he)
  rcases Nat.lt_or_ge 1 d with h2 | h1
  · have : Nontrivial (ℝ ∙ e)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    rw [InnerProductSpace.volume_closedBall, hfr, ENNReal.ofReal_one, one_pow, one_mul, kappa]
  · have hd1 : d = 1 := by omega
    have hfr0 : Module.finrank ℝ (ℝ ∙ e)ᗮ = 0 := by rw [hfr]; omega
    have : Subsingleton (ℝ ∙ e)ᗮ := Module.finrank_zero_iff.1 hfr0
    have hP := (stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ).volume_parallelepiped
    have h0 : (0 : (ℝ ∙ e)ᗮ) ∈ parallelepiped (stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ) :=
      (mem_parallelepiped_iff _ _).2 ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    rw [Subsingleton.eq_univ_of_nonempty ⟨0, h0⟩] at hP
    rw [Subsingleton.eq_univ_of_nonempty ⟨0, mem_closedBall_self zero_le_one⟩, hP, hd1,
      Nat.sub_self, kappa_zero, ENNReal.ofReal_one]
theorem volume_segment_add_closedBall {d : ℕ} (hd : 1 ≤ d) (a b : E d) :
    volume.real (segment ℝ a b + closedBall (0 : E d) 1) = dist a b * kappa (d - 1) + kappa d := by
  obtain ⟨ℓ, hℓ, e, he, rfl, hdist⟩ : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∃ e : E d, ‖e‖ = 1 ∧
      b = a + ℓ • e ∧ dist a b = ℓ := by
    by_cases hab : a = b
    · exact ⟨0, le_rfl, EuclideanSpace.single ⟨0, hd⟩ 1, by simp, by simp [hab], by simp [hab]⟩
    · have hpos : 0 < dist a b := dist_pos.2 hab
      refine ⟨dist a b, hpos.le, (dist a b)⁻¹ • (b - a), ?_, ?_, rfl⟩
      · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, ← dist_eq_norm, dist_comm b a,
          inv_mul_cancel₀ hpos.ne']
      · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]; abel
  rw [hdist]
  have h1 := aux_volume_capsule_slice he a hℓ
  have h0 := aux_volume_capsule_slice he a (le_refl (0 : ℝ))
  rw [zero_smul, add_zero, segment_same, singleton_add_closedBall_zero,
    volume_closedBall_eq_kappa hd] at h0
  have hsplit : ∀ w : (ℝ ∙ e)ᗮ, (closedBall (0 : (ℝ ∙ e)ᗮ) 1).indicator
      (fun w => ENNReal.ofReal (ℓ + 2 * √(1 - ‖w‖ ^ 2))) w =
      (closedBall (0 : (ℝ ∙ e)ᗮ) 1).indicator (fun _ => ENNReal.ofReal ℓ) w +
      (closedBall (0 : (ℝ ∙ e)ᗮ) 1).indicator
        (fun w => ENNReal.ofReal (0 + 2 * √(1 - ‖w‖ ^ 2))) w := by
    intro w
    by_cases hw : w ∈ closedBall (0 : (ℝ ∙ e)ᗮ) 1
    · rw [indicator_of_mem hw, indicator_of_mem hw, indicator_of_mem hw, zero_add,
        ENNReal.ofReal_add hℓ (by positivity)]
    · rw [indicator_of_notMem hw, indicator_of_notMem hw, indicator_of_notMem hw, add_zero]
  rw [Measure.real, h1, lintegral_congr hsplit,
    lintegral_add_left (measurable_const.indicator measurableSet_closedBall), ← h0,
    lintegral_indicator_const measurableSet_closedBall, aux_volume_closedBall_orthogonal hd he,
    ← ENNReal.ofReal_mul hℓ, ← ENNReal.ofReal_add (mul_nonneg hℓ (kappa_pos _).le)
    (kappa_pos d).le, ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hℓ (kappa_pos _).le)
    (kappa_pos d).le)]
theorem convexHull_eq_segment_of_collinear {d : ℕ} (C : Finset (E d)) (hn : C.Nonempty)
    (h : Collinear ℝ (C : Set (E d))) :
    ∃ a ∈ C, ∃ b ∈ C, dist a b = diam (C : Set (E d)) ∧
      convexHull ℝ (C : Set (E d)) = segment ℝ a b := by
  classical
  obtain ⟨p₀, hp₀⟩ := hn
  by_cases hs : ∃ q ∈ C, q ≠ p₀
  · obtain ⟨q, hq, hqp⟩ := hs
    obtain ⟨e, he, hC⟩ := aux_collinear_unit h (Finset.mem_coe.2 hp₀) (Finset.mem_coe.2 hq) hqp
    have hC' : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e := fun p hp => hC p hp
    have hne : (C.image (aux_par p₀ e)).Nonempty := ⟨_, Finset.mem_image_of_mem _ hp₀⟩
    obtain ⟨hlo, hhi, hdiam, hab, hconv⟩ := aux_line_facts he hC' hne
    exact ⟨_, hlo, _, hhi, hab.trans hdiam.symm, hconv⟩
  · push Not at hs
    obtain rfl : C = {p₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hp₀, hs⟩
    exact ⟨p₀, Finset.mem_singleton_self _, p₀, Finset.mem_singleton_self _, by simp,
      by simp [segment_same]⟩
theorem volume_hullBody_of_collinear {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) (hn : C.Nonempty)
    (h : Collinear ℝ (C : Set (E d))) :
    volume.real (hullBody C) = kappa d + diam (C : Set (E d)) * kappa (d - 1) := by
  obtain ⟨a, _, b, _, hab, hconv⟩ := convexHull_eq_segment_of_collinear C hn h
  rw [hullBody, hconv, volume_segment_add_closedBall hd, hab]
  ring
theorem two_mul_card_sub_one_le_diam_of_collinear {d : ℕ} {C : Finset (E d)} (hC : IsPacking C)
    (hn : C.Nonempty) (h : Collinear ℝ (C : Set (E d))) :
    2 * ((C.card : ℝ) - 1) ≤ diam (C : Set (E d)) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hn
  by_cases hs : ∃ q ∈ C, q ≠ p₀
  · obtain ⟨q, hq, hqp⟩ := hs
    obtain ⟨e, he, hC₁⟩ := aux_collinear_unit h (Finset.mem_coe.2 hp₀) (Finset.mem_coe.2 hq) hqp
    have hC' : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e := fun p hp => hC₁ p hp
    have hne : (C.image (aux_par p₀ e)).Nonempty := ⟨_, Finset.mem_image_of_mem _ hp₀⟩
    obtain ⟨-, -, hdiam, -, -⟩ := aux_line_facts he hC' hne
    have hcard := Finset.card_image_of_injOn (aux_par_injOn hC')
    have := (aux_line_gaps _ (aux_par_sep he hC' hC) hne).1
    rw [hcard] at this
    rw [hdiam]; exact this
  · push Not at hs
    obtain rfl : C = {p₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hp₀, hs⟩
    simp
theorem diam_eq_iff_isSausage_of_collinear {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) (hn : C.Nonempty) (h : Collinear ℝ (C : Set (E d))) :
    diam (C : Set (E d)) = 2 * ((C.card : ℝ) - 1) ↔ IsSausage C := by
  classical
  refine ⟨fun heq => ?_, fun hS => (aux_isSausage_collinear_diam hn hS).2⟩
  obtain ⟨p₀, hp₀⟩ := hn
  by_cases hs : ∃ q ∈ C, q ≠ p₀
  · obtain ⟨q, hq, hqp⟩ := hs
    obtain ⟨e, he, hC₁⟩ := aux_collinear_unit h (Finset.mem_coe.2 hp₀) (Finset.mem_coe.2 hq) hqp
    have hC' : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e := fun p hp => hC₁ p hp
    have hne : (C.image (aux_par p₀ e)).Nonempty := ⟨_, Finset.mem_image_of_mem _ hp₀⟩
    obtain ⟨-, -, hdiam, -, -⟩ := aux_line_facts he hC' hne
    have hcard := Finset.card_image_of_injOn (aux_par_injOn hC')
    have hT := (aux_line_gaps _ (aux_par_sep he hC' hC) hne).2 (by rw [hcard, ← hdiam]; exact heq)
    refine ⟨p₀ + (C.image (aux_par p₀ e)).min' hne • e, e, he, ?_⟩
    rw [← hcard]
    refine (aux_image_par hC').trans ((congrArg (Finset.image (fun t : ℝ => p₀ + t • e)) hT).trans ?_)
    rw [Finset.image_image]
    congr 1
    funext i
    simp only [Function.comp, add_smul, add_assoc]
  · push Not at hs
    obtain rfl : C = {p₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hp₀, hs⟩
    refine ⟨p₀, EuclideanSpace.single ⟨0, hd⟩ 1, by simp, by simp⟩
theorem isSausage_collinear_diam {d : ℕ} {C : Finset (E d)} (hn : C.Nonempty) (hS : IsSausage C) :
    Collinear ℝ (C : Set (E d)) ∧ diam (C : Set (E d)) = 2 * ((C.card : ℝ) - 1) :=
  aux_isSausage_collinear_diam hn hS
theorem volume_hullBody_of_isSausage {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hn : C.Nonempty)
    (hS : IsSausage C) : volume.real (hullBody C) = sausageBound d C.card := by
  obtain ⟨hcol, hdiam⟩ := isSausage_collinear_diam hn hS
  rw [volume_hullBody_of_collinear hd C hn hcol, hdiam, sausageBound]
  ring
theorem sausage_of_collinear {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    (hn : C.Nonempty) (h : Collinear ℝ (C : Set (E d))) :
    sausageBound d C.card ≤ volume.real (hullBody C) ∧
      (volume.real (hullBody C) = sausageBound d C.card ↔ IsSausage C) := by
  have hv := volume_hullBody_of_collinear hd C hn h
  have hgap := two_mul_card_sub_one_le_diam_of_collinear hC hn h
  have hk := kappa_pos (d - 1)
  refine ⟨?_, ?_⟩
  · rw [hv, sausageBound]; nlinarith
  · rw [← diam_eq_iff_isSausage_of_collinear hd hC hn h, hv, sausageBound]
    constructor
    · intro heq
      have : (diam (C : Set (E d)) - 2 * ((C.card : ℝ) - 1)) * kappa (d - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 hk.ne'
    · intro heq; rw [heq]; ring
end LineCore
end
end
theorem OMA.collinearBound : OMA.R_wpc_sausage_conjecture_R3.H1 := by
  intro d hd C hn
  exact ⟨fun hp hc => (LineCore.sausage_of_collinear (by omega) hp hn hc).1,
    fun h => LineCore.volume_hullBody_of_isSausage (by omega) hn h⟩
end
section
section
open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace CellCore
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def kappa (m : ℕ) : ℝ := Real.sqrt Real.pi ^ m / Real.Gamma (m / 2 + 1)
def K (d : ℕ) : ℝ := kappa d / kappa (d - 1)
lemma kappa_pos (m : ℕ) : 0 < kappa m := by
  unfold kappa
  have : 0 < (m : ℝ) / 2 + 1 := by positivity
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos this)
def hullBody {d : ℕ} (C : Finset (E d)) : Set (E d) :=
  convexHull ℝ (C : Set (E d)) + closedBall (0 : E d) 1
lemma isCompact_convexHull {d : ℕ} (C : Finset (E d)) :
    IsCompact (convexHull ℝ (C : Set (E d))) :=
  C.finite_toSet.isCompact_convexHull ℝ
lemma isCompact_hullBody {d : ℕ} (C : Finset (E d)) : IsCompact (hullBody C) :=
  (isCompact_convexHull C).add (isCompact_closedBall _ _)
def sausageBound (d n : ℕ) : ℝ := 2 * ((n : ℝ) - 1) * kappa (d - 1) + kappa d
end CellCore
end
end
section
open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace CellCore
def voronoiCell {d : ℕ} (C : Finset (E d)) (c : E d) : Set (E d) :=
  {x | ∀ b ∈ C, dist x c ≤ dist x b}
def cellPiece {d : ℕ} (C : Finset (E d)) (c : E d) : Set (E d) :=
  voronoiCell C c ∩ hullBody C
def normalCone {d : ℕ} (C : Finset (E d)) (c : E d) : Set (E d) :=
  {u | ∀ y ∈ convexHull ℝ (C : Set (E d)), ⟪u, y - c⟫ ≤ 0}
lemma normalCone_eq_of_generators {d : ℕ} (C : Finset (E d)) (c : E d) :
    normalCone C c = {u | ∀ y ∈ C, ⟪u, y - c⟫ ≤ 0} := by
  ext u
  simp only [normalCone, mem_ofPred_eq]
  constructor
  · intro h y hy
    exact h y (subset_convexHull ℝ _ (by exact_mod_cast hy))
  · intro h y hy
    have hcvx : Convex ℝ {y : E d | ⟪u, y - c⟫ ≤ 0} := by
      intro x hx z hz a b ha hb hab
      simp only [mem_ofPred_eq] at hx hz ⊢
      have : a • x + b • z - c = a • (x - c) + b • (z - c) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      rw [this, inner_add_right, inner_smul_right, inner_smul_right]
      nlinarith [mul_nonneg ha (neg_nonneg.2 hx), mul_nonneg hb (neg_nonneg.2 hz)]
    exact convexHull_min (fun y hy => h y (by exact_mod_cast hy)) hcvx hy
lemma isClosed_voronoiCell {d : ℕ} (C : Finset (E d)) (c : E d) :
    IsClosed (voronoiCell C c) := by
  have : voronoiCell C c = ⋂ b ∈ C, {x | dist x c ≤ dist x b} := by
    ext x; simp [voronoiCell]
  rw [this]
  exact isClosed_biInter fun b _ =>
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
lemma isCompact_cellPiece {d : ℕ} (C : Finset (E d)) (c : E d) : IsCompact (cellPiece C c) :=
  (isCompact_hullBody C).inter_left (isClosed_voronoiCell C c)
def omega (d : ℕ) : Measure (sphere (0 : E d) 1) :=
  ((volume : Measure (E d)).toSphere univ)⁻¹ • (volume : Measure (E d)).toSphere
lemma omega_univ {d : ℕ} (hd : 1 ≤ d) : omega d univ = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h0 : (volume : Measure (E d)).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  rw [omega, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)
instance omega_isFiniteMeasure (d : ℕ) : IsFiniteMeasure (omega d) := by
  unfold omega
  infer_instance
theorem omega_hyperplane_null {d : ℕ} {v : E d} (hv : v ≠ 0) :
    omega d {u | ⟪(u : E d), v⟫ = 0} = 0 := by
  have hS : MeasurableSet {u : sphere (0 : E d) 1 | ⟪(u : E d), v⟫ = 0} :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  rw [omega, Measure.smul_apply, Measure.toSphere_apply' _ hS]
  have h0 : volume (Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : E d) 1 → E d) '' {u : sphere (0 : E d) 1 | ⟪(u : E d), v⟫ = 0}))
      = 0 := by
    refine measure_mono_null ?_
      (Measure.addHaar_submodule volume (LinearMap.ker (innerₛₗ ℝ v)) ?_)
    · intro x hx
      obtain ⟨r, -, y, ⟨u, hu, rfl⟩, rfl⟩ := Set.mem_smul.1 hx
      simp only [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply]
      rw [inner_smul_right, real_inner_comm]
      simp only [mem_ofPred_eq] at hu
      simp [hu]
    · intro h
      have hm : v ∈ LinearMap.ker (innerₛₗ ℝ v) := h ▸ Submodule.mem_top
      simp only [LinearMap.mem_ker, innerₛₗ_apply_apply, inner_self_eq_zero] at hm
      exact hv hm
  rw [h0]
  simp
def theta {d : ℕ} (C : Finset (E d)) (c : E d) : ℝ :=
  (omega d).real {u | (u : E d) ∈ normalCone C c}
def mu {d : ℕ} (C : Finset (E d)) (c : E d) : ℝ :=
  (2 - K d) * theta C c + volume.real (cellPiece C c) / kappa (d - 1) - 2
private lemma aux_voronoi_inter_null {d : ℕ} (C : Finset (E d)) {b c : E d} (hb : b ∈ C)
    (hc : c ∈ C) (hbc : b ≠ c) : volume (voronoiCell C b ∩ voronoiCell C c) = 0 := by
  refine measure_mono_null (t := (AffineSubspace.perpBisector b c : Set (E d))) ?_
    (Measure.addHaar_affineSubspace _ _ ?_)
  · rintro x ⟨hxb, hxc⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq]
    exact le_antisymm (hxb c hc) (hxc b hb)
  · rwa [Ne, AffineSubspace.perpBisector_eq_top]
theorem iUnion_voronoiCell {d : ℕ} (C : Finset (E d)) (hn : C.Nonempty) :
    ⋃ c ∈ C, voronoiCell C c = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨c, hc, hmin⟩ := C.exists_min_image (dist x) hn
  exact mem_biUnion hc fun b hb => hmin b hb
theorem sum_volume_cellPiece {d : ℕ} (C : Finset (E d)) :
    ∑ c ∈ C, volume.real (cellPiece C c) = volume.real (hullBody C) := by
  rcases C.eq_empty_or_nonempty with rfl | hn
  · simp [hullBody]
  have hU : ⋃ c ∈ C, cellPiece C c = hullBody C := by
    simp only [cellPiece, ← iUnion₂_inter, iUnion_voronoiCell C hn, univ_inter]
  rw [← hU, measureReal_biUnion_finset₀ (f := cellPiece C)
    (fun b hb c hc hbc => measure_mono_null
      (inter_subset_inter inter_subset_left inter_subset_left)
      (aux_voronoi_inter_null C hb hc hbc))
    (fun b _ => (isCompact_cellPiece C b).isClosed.measurableSet.nullMeasurableSet)
    (fun b _ => (isCompact_cellPiece C b).measure_lt_top.ne)]
theorem omega_normalCone_inter_null {d : ℕ} (C : Finset (E d)) {b c : E d} (hb : b ∈ C)
    (hc : c ∈ C) (hbc : b ≠ c) :
    omega d {u | (u : E d) ∈ normalCone C b ∧ (u : E d) ∈ normalCone C c} = 0 := by
  refine measure_mono_null ?_ (omega_hyperplane_null (sub_ne_zero.2 hbc))
  rintro u ⟨hub, huc⟩
  have hub' : ∀ y ∈ convexHull ℝ (C : Set (E d)), ⟪(u : E d), y - b⟫ ≤ 0 := hub
  have huc' : ∀ y ∈ convexHull ℝ (C : Set (E d)), ⟪(u : E d), y - c⟫ ≤ 0 := huc
  have h1 := hub' c (subset_convexHull ℝ _ (by exact_mod_cast hc))
  have h2 := huc' b (subset_convexHull ℝ _ (by exact_mod_cast hb))
  have h3 : ⟪(u : E d), c - b⟫ = -⟪(u : E d), b - c⟫ := by rw [← inner_neg_right, neg_sub]
  show ⟪(u : E d), b - c⟫ = 0
  linarith
theorem exists_mem_normalCone {d : ℕ} (C : Finset (E d)) (hn : C.Nonempty) (u : E d) :
    ∃ c ∈ C, u ∈ normalCone C c := by
  obtain ⟨c, hc, hmax⟩ := C.exists_max_image (fun y => ⟪u, y⟫) hn
  refine ⟨c, hc, ?_⟩
  rw [normalCone_eq_of_generators]
  intro y hy
  rw [inner_sub_right]
  linarith [hmax y hy]
theorem sum_theta {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) (hn : C.Nonempty) :
    ∑ c ∈ C, theta C c = 1 := by
  have hmeas : ∀ c, MeasurableSet {u : sphere (0 : E d) 1 | (u : E d) ∈ normalCone C c} := by
    intro c
    have hcl : IsClosed (normalCone C c) := by
      have : normalCone C c = ⋂ y ∈ C, {u : E d | ⟪u, y - c⟫ ≤ 0} := by
        rw [normalCone_eq_of_generators]; ext; simp
      rw [this]
      exact isClosed_biInter fun y _ =>
        isClosed_le (continuous_id.inner continuous_const) continuous_const
    exact (hcl.preimage continuous_subtype_val).measurableSet
  have hU : ⋃ c ∈ C, {u : sphere (0 : E d) 1 | (u : E d) ∈ normalCone C c} = univ :=
    eq_univ_of_forall fun u => by
      obtain ⟨c, hc, h⟩ := exists_mem_normalCone C hn u
      exact mem_biUnion hc h
  unfold theta
  rw [← measureReal_biUnion_finset₀ (μ := omega d) ?_ (fun c _ => (hmeas c).nullMeasurableSet)
    (fun c _ => measure_ne_top _ _), hU, measureReal_def, omega_univ hd, ENNReal.toReal_one]
  intro b hb c hc hbc
  exact omega_normalCone_inter_null C hb hc hbc
theorem cell_identity {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) (hn : C.Nonempty) :
    volume.real (hullBody C) - sausageBound d C.card = kappa (d - 1) * ∑ c ∈ C, mu C c := by
  have hk : kappa (d - 1) ≠ 0 := (kappa_pos _).ne'
  have hK : kappa (d - 1) * K d = kappa d := by
    unfold K; field_simp
  simp only [mu, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, sum_volume_cellPiece, sum_theta hd C hn, Finset.sum_const, nsmul_eq_mul,
    sausageBound]
  field_simp
  linear_combination hK
theorem sausage_inequality_of_mu_nonneg {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d))
    (hn : C.Nonempty) (hμ : ∀ c ∈ C, 0 ≤ mu C c) :
    sausageBound d C.card ≤ volume.real (hullBody C) := by
  have h := cell_identity hd C hn
  have : 0 ≤ kappa (d - 1) * ∑ c ∈ C, mu C c :=
    mul_nonneg (kappa_pos _).le (Finset.sum_nonneg hμ)
  linarith
end CellCore
end
end
theorem OMA.cellBound : OMA.R_wpc_sausage_conjecture_R3.H2 := by
  intro d hd C hn
  exact CellCore.sausage_inequality_of_mu_nonneg (by omega) C hn
end
section
section
open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace WallCore
set_option maxHeartbeats 1600000 in
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
set_option maxHeartbeats 1600000 in
def kappa (m : ℕ) : ℝ := Real.sqrt Real.pi ^ m / Real.Gamma (m / 2 + 1)
set_option maxHeartbeats 1600000 in
def K (d : ℕ) : ℝ := kappa d / kappa (d - 1)
set_option maxHeartbeats 1600000 in
lemma kappa_pos (m : ℕ) : 0 < kappa m := by
  unfold kappa
  have : 0 < (m : ℝ) / 2 + 1 := by positivity
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos this)
set_option maxHeartbeats 1600000 in
lemma kappa_zero : kappa 0 = 1 := by simp [kappa]
set_option maxHeartbeats 1600000 in
lemma volume_closedBall_eq_kappa {d : ℕ} (hd : 1 ≤ d) (x : E d) :
    volume (closedBall x 1) = ENNReal.ofReal (kappa d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
  simp [kappa]
set_option maxHeartbeats 1600000 in
lemma K_pos (d : ℕ) : 0 < K d := div_pos (kappa_pos _) (kappa_pos _)
set_option maxHeartbeats 1600000 in
lemma kappa_add_two (m : ℕ) : kappa (m + 2) = 2 * Real.pi / (m + 2) * kappa m := by
  unfold kappa
  have h1 : ((m + 2 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 := by push_cast; ring
  rw [h1, Real.Gamma_add_one (by positivity), pow_add, Real.sq_sqrt Real.pi_pos.le]
  have hG : 0 < Real.Gamma ((m : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  field_simp
set_option maxHeartbeats 1600000 in
lemma kappa_one : kappa 1 = 2 := by
  unfold kappa
  norm_num
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp
set_option maxHeartbeats 1600000 in
def IsPacking {d : ℕ} (C : Finset (E d)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y
set_option maxHeartbeats 1600000 in
def hullBody {d : ℕ} (C : Finset (E d)) : Set (E d) :=
  convexHull ℝ (C : Set (E d)) + closedBall (0 : E d) 1
set_option maxHeartbeats 1600000 in
lemma isCompact_convexHull {d : ℕ} (C : Finset (E d)) :
    IsCompact (convexHull ℝ (C : Set (E d))) :=
  C.finite_toSet.isCompact_convexHull ℝ
set_option maxHeartbeats 1600000 in
lemma hullBody_eq_cthickening {d : ℕ} (C : Finset (E d)) :
    hullBody C = cthickening 1 (convexHull ℝ (C : Set (E d))) :=
  (isCompact_convexHull C).add_closedBall_zero zero_le_one
set_option maxHeartbeats 1600000 in
lemma isCompact_hullBody {d : ℕ} (C : Finset (E d)) : IsCompact (hullBody C) :=
  (isCompact_convexHull C).add (isCompact_closedBall _ _)
set_option maxHeartbeats 1600000 in
lemma convex_hullBody {d : ℕ} (C : Finset (E d)) : Convex ℝ (hullBody C) :=
  (convex_convexHull ℝ (C : Set (E d))).add (convex_closedBall _ _)
set_option maxHeartbeats 1600000 in
lemma mem_hullBody_iff {d : ℕ} (C : Finset (E d)) (hn : C.Nonempty) (x : E d) :
    x ∈ hullBody C ↔ infDist x (convexHull ℝ (C : Set (E d))) ≤ 1 := by
  have hne : (convexHull ℝ (C : Set (E d))).Nonempty := by
    obtain ⟨c, hc⟩ := hn
    exact ⟨c, subset_convexHull ℝ _ (by exact_mod_cast hc)⟩
  rw [hullBody_eq_cthickening, mem_cthickening_iff, infDist,
    ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) zero_le_one]
end WallCore
end
end
section
open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace WallCore
set_option maxHeartbeats 1600000 in
def voronoiCell {d : ℕ} (C : Finset (E d)) (c : E d) : Set (E d) :=
  {x | ∀ b ∈ C, dist x c ≤ dist x b}
set_option maxHeartbeats 1600000 in
def cellPiece {d : ℕ} (C : Finset (E d)) (c : E d) : Set (E d) :=
  voronoiCell C c ∩ hullBody C
set_option maxHeartbeats 1600000 in
def normalCone {d : ℕ} (C : Finset (E d)) (c : E d) : Set (E d) :=
  {u | ∀ y ∈ convexHull ℝ (C : Set (E d)), ⟪u, y - c⟫ ≤ 0}
set_option maxHeartbeats 1600000 in
def recCone {d : ℕ} (S : Set (E d)) : Set (E d) :=
  {u | ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → x + t • u ∈ S}
set_option maxHeartbeats 1600000 in
lemma normalCone_eq_of_generators {d : ℕ} (C : Finset (E d)) (c : E d) :
    normalCone C c = {u | ∀ y ∈ C, ⟪u, y - c⟫ ≤ 0} := by
  ext u
  simp only [normalCone, mem_ofPred_eq]
  constructor
  · intro h y hy
    exact h y (subset_convexHull ℝ _ (by exact_mod_cast hy))
  · intro h y hy
    have hcvx : Convex ℝ {y : E d | ⟪u, y - c⟫ ≤ 0} := by
      intro x hx z hz a b ha hb hab
      simp only [mem_ofPred_eq] at hx hz ⊢
      have : a • x + b • z - c = a • (x - c) + b • (z - c) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      rw [this, inner_add_right, inner_smul_right, inner_smul_right]
      nlinarith [mul_nonneg ha (neg_nonneg.2 hx), mul_nonneg hb (neg_nonneg.2 hz)]
    exact convexHull_min (fun y hy => h y (by exact_mod_cast hy)) hcvx hy
set_option maxHeartbeats 1600000 in
lemma mem_voronoiCell_iff {d : ℕ} (C : Finset (E d)) (c x : E d) :
    x ∈ voronoiCell C c ↔ ∀ b ∈ C, ⟪x - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2 := by
  simp only [voronoiCell, mem_ofPred_eq]
  refine forall₂_congr fun b _ => ?_
  have key : ‖x - b‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, b - c⟫ + ‖b - c‖ ^ 2 := by
    rw [show x - b = (x - c) - (b - c) by abel, norm_sub_sq_real]
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), key]
  constructor <;> intro h <;> linarith
set_option maxHeartbeats 1600000 in
lemma convex_voronoiCell {d : ℕ} (C : Finset (E d)) (c : E d) :
    Convex ℝ (voronoiCell C c) := by
  intro x hx z hz a b ha hb hab
  rw [mem_voronoiCell_iff] at hx hz ⊢
  intro y hy
  have hx' := hx y hy
  have hz' := hz y hy
  have : a • x + b • z - c = a • (x - c) + b • (z - c) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [this, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have h1 := mul_le_mul_of_nonneg_left hx' ha
  have h2 := mul_le_mul_of_nonneg_left hz' hb
  have : a * (‖y - c‖ ^ 2 / 2) + b * (‖y - c‖ ^ 2 / 2) = ‖y - c‖ ^ 2 / 2 := by
    rw [← add_mul, hab, one_mul]
  linarith
set_option maxHeartbeats 1600000 in
lemma isClosed_voronoiCell {d : ℕ} (C : Finset (E d)) (c : E d) :
    IsClosed (voronoiCell C c) := by
  have : voronoiCell C c = ⋂ b ∈ C, {x | dist x c ≤ dist x b} := by
    ext x; simp [voronoiCell]
  rw [this]
  exact isClosed_biInter fun b _ =>
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
set_option maxHeartbeats 1600000 in
lemma mem_voronoiCell_self {d : ℕ} (C : Finset (E d)) (c : E d) : c ∈ voronoiCell C c :=
  fun b _ => by simp
set_option maxHeartbeats 1600000 in
lemma convex_cellPiece {d : ℕ} (C : Finset (E d)) (c : E d) : Convex ℝ (cellPiece C c) :=
  (convex_voronoiCell C c).inter (convex_hullBody C)
set_option maxHeartbeats 1600000 in
lemma isCompact_cellPiece {d : ℕ} (C : Finset (E d)) (c : E d) : IsCompact (cellPiece C c) :=
  (isCompact_hullBody C).inter_left (isClosed_voronoiCell C c)
set_option maxHeartbeats 1600000 in
lemma mem_cellPiece_self {d : ℕ} (C : Finset (E d)) (c : E d) (hc : c ∈ C) :
    c ∈ cellPiece C c :=
  ⟨mem_voronoiCell_self C c, ⟨c, subset_convexHull ℝ _ (by exact_mod_cast hc), 0,
    mem_closedBall_self zero_le_one, by simp⟩⟩
set_option maxHeartbeats 1600000 in
lemma closedBall_subset_voronoiCell {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) : closedBall c 1 ⊆ voronoiCell C c := by
  intro x hx b hb
  rw [mem_closedBall] at hx
  by_cases hbc : b = c
  · rw [hbc]
  · have h2 := hC c hc b hb (Ne.symm hbc)
    have := dist_triangle c x b
    rw [dist_comm c x] at this
    linarith
set_option maxHeartbeats 1600000 in
lemma closedBall_subset_cellPiece {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) : closedBall c 1 ⊆ cellPiece C c := by
  intro x hx
  refine ⟨closedBall_subset_voronoiCell hC hc hx, ?_⟩
  refine ⟨c, subset_convexHull ℝ _ (by exact_mod_cast hc), x - c, ?_, by simp⟩
  simpa [dist_eq_norm] using hx
set_option maxHeartbeats 1600000 in
def omega (d : ℕ) : Measure (sphere (0 : E d) 1) :=
  ((volume : Measure (E d)).toSphere univ)⁻¹ • (volume : Measure (E d)).toSphere
set_option maxHeartbeats 1600000 in
lemma omega_univ {d : ℕ} (hd : 1 ≤ d) : omega d univ = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h0 : (volume : Measure (E d)).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  rw [omega, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)
set_option maxHeartbeats 1600000 in
instance omega_isFiniteMeasure (d : ℕ) : IsFiniteMeasure (omega d) := by
  unfold omega
  infer_instance
set_option maxHeartbeats 1600000 in
def theta {d : ℕ} (C : Finset (E d)) (c : E d) : ℝ :=
  (omega d).real {u | (u : E d) ∈ normalCone C c}
set_option maxHeartbeats 1600000 in
def mu {d : ℕ} (C : Finset (E d)) (c : E d) : ℝ :=
  (2 - K d) * theta C c + volume.real (cellPiece C c) / kappa (d - 1) - 2
end WallCore
end
end
section
open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace WallCore
set_option maxHeartbeats 1600000 in
def radial {d : ℕ} (S : Set (E d)) (c u : E d) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S}
set_option maxHeartbeats 1600000 in
private lemma aux_radial_le_of_subset {d : ℕ} {S : Set (E d)} {R : ℝ}
    (hR : S ⊆ closedBall (0 : E d) R) (c u : E d) {t : ℝ}
    (ht : t ∈ {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S}) : t * ‖u‖ ≤ R + ‖c‖ := by
  have h1 : ‖c + t • u‖ ≤ R := by simpa using hR ht.2
  have h2 : ‖t • u‖ ≤ ‖c + t • u‖ + ‖c‖ := by
    calc ‖t • u‖ = ‖(c + t • u) - c‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg ht.1] at h2
  linarith
set_option maxHeartbeats 1600000 in
private lemma aux_radial_bddAbove {d : ℕ} {S : Set (E d)} (hS : IsCompact S) (c : E d)
    {u : E d} (hu : u ≠ 0) : BddAbove {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S} := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : E d)
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  refine ⟨(R + ‖c‖) / ‖u‖, fun t ht => ?_⟩
  rw [le_div_iff₀ hnu]
  exact aux_radial_le_of_subset hR c u ht
set_option maxHeartbeats 1600000 in
private lemma aux_radial_isClosed {d : ℕ} {S : Set (E d)} (hS : IsClosed S) (c u : E d) :
    IsClosed {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S} :=
  isClosed_Ici.inter (hS.preimage (by fun_prop))
set_option maxHeartbeats 1600000 in
private lemma aux_radial_mem {d : ℕ} {S : Set (E d)} (hS : IsCompact S) (c : E d) {u : E d}
    (hu : u ≠ 0) (hne : {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S}.Nonempty) :
    0 ≤ radial S c u ∧ c + radial S c u • u ∈ S :=
  (aux_radial_isClosed hS.isClosed c u).csSup_mem hne (aux_radial_bddAbove hS c hu)
set_option maxHeartbeats 1600000 in
private lemma aux_radial_nonneg' {d : ℕ} (S : Set (E d)) (c u : E d) : 0 ≤ radial S c u := by
  unfold radial
  by_cases hne : {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S}.Nonempty
  · by_cases hb : BddAbove {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S}
    · obtain ⟨t, ht⟩ := hne
      exact ht.1.trans (le_csSup hb ht)
    · rw [Real.sSup_of_not_bddAbove hb]
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
set_option maxHeartbeats 1600000 in
theorem measurable_radial_of_isCompact {d : ℕ} {S : Set (E d)} (hS : IsCompact S) (c : E d) :
    Measurable (fun u : sphere (0 : E d) 1 => radial S c (u : E d)) := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : E d)
  apply measurable_of_Ici
  intro s
  apply IsClosed.measurableSet
  by_cases hs : s ≤ 0
  · have : (fun u : sphere (0 : E d) 1 => radial S c (u : E d)) ⁻¹' Ici s = univ := by
      ext u
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
      exact hs.trans (aux_radial_nonneg' S c u)
    rw [this]
    exact isClosed_univ
  have hs : 0 < s := lt_of_not_ge hs
  have key : (fun u : sphere (0 : E d) 1 => radial S c (u : E d)) ⁻¹' Ici s =
      Prod.fst '' {p : sphere (0 : E d) 1 × ℝ |
        p.2 ∈ Icc s (R + ‖c‖) ∧ c + p.2 • (p.1 : E d) ∈ S} := by
    ext u
    have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
    have hu0 : (u : E d) ≠ 0 := ne_of_mem_sphere u.2 one_ne_zero
    simp only [mem_preimage, mem_Ici]
    constructor
    · intro h
      have hne : {t : ℝ | 0 ≤ t ∧ c + t • (u : E d) ∈ S}.Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        have : radial S c u = 0 := by unfold radial; rw [hne, Real.sSup_empty]
        linarith
      obtain ⟨h0, hmem⟩ := aux_radial_mem hS c hu0 hne
      have hle := aux_radial_le_of_subset hR c u ⟨h0, hmem⟩
      rw [hu1, mul_one] at hle
      exact ⟨(u, radial S c u), ⟨⟨h, hle⟩, hmem⟩, rfl⟩
    · rintro ⟨⟨v, t⟩, ⟨⟨hst, -⟩, ht⟩, rfl⟩
      have hv0 : (v : E d) ≠ 0 := ne_of_mem_sphere v.2 one_ne_zero
      exact hst.trans (le_csSup (aux_radial_bddAbove hS c hv0) ⟨by linarith, ht⟩)
  rw [key]
  apply IsCompact.isClosed
  apply IsCompact.image _ continuous_fst
  apply (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
  · exact (isClosed_Icc.preimage continuous_snd).inter
      (hS.isClosed.preimage (by fun_prop))
  · intro p hp
    exact ⟨mem_univ _, hp.1⟩
set_option maxHeartbeats 1600000 in
theorem mem_of_le_radial {d : ℕ} {S : Set (E d)} (hS : IsCompact S) {c : E d}
    (hstar : StarConvex ℝ c S) (hc : c ∈ S) (u : E d) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ radial S c u) : c + t • u ∈ S := by
  by_cases hu : u = 0
  · simpa [hu] using hc
  have hne : {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S}.Nonempty := ⟨0, le_rfl, by simpa using hc⟩
  obtain ⟨hρ0, hρS⟩ := aux_radial_mem hS c hu hne
  rcases hρ0.eq_or_lt with hρ | hρ
  · have : t = 0 := le_antisymm (hρ ▸ ht) ht0
    simpa [this] using hc
  · have h := hstar.add_smul_sub_mem hρS (div_nonneg ht0 hρ.le) ((div_le_one hρ).2 ht)
    have he : c + (t / radial S c u) • (c + radial S c u • u - c) = c + t • u := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hρ.ne']
    rwa [he] at h
set_option maxHeartbeats 1600000 in
private lemma aux_volumeIoiPow_le {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a) :
    Measure.volumeIoiPow (d - 1) {r : Ioi (0 : ℝ) | (r : ℝ) ≤ a} =
      ENNReal.ofReal (a ^ d / d) := by
  have himg : Subtype.val '' {r : Ioi (0 : ℝ) | (r : ℝ) ≤ a} = Ioc 0 a := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hya, rfl⟩
      exact ⟨hy, hya⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨x, h0⟩, h1, rfl⟩
  rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_le measurable_subtype_coe
      measurable_const),
    setLIntegral_subtype measurableSet_Ioi _ fun x : ℝ ↦ ENNReal.ofReal (x ^ (d - 1)), himg,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow _).1,
    ← intervalIntegral.integral_of_le ha]
  · simp only [integral_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, sub_zero]
    rw [Nat.sub_add_cancel hd]
    congr 2
    push_cast [Nat.cast_sub hd]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact pow_nonneg hy.1.le _
set_option maxHeartbeats 1600000 in
private lemma aux_volume_eq_lintegral {d : ℕ} (hd : 1 ≤ d) {S : Set (E d)} {c : E d}
    (hS : IsCompact S) (hstar : StarConvex ℝ c S) (hc : c ∈ S) :
    volume S = ∫⁻ u, ENNReal.ofReal (radial S c (u : E d) ^ d / d)
      ∂((volume : Measure (E d)).toSphere) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (E d) := inferInstance
  set T : Set (E d) := (fun x => c + x) ⁻¹' S with hT
  set A : Set (sphere (0 : E d) 1 × Ioi (0 : ℝ)) :=
    {p | c + (p.2 : ℝ) • (p.1 : E d) ∈ S} with hA
  have hAm : MeasurableSet A := (hS.isClosed.preimage (by fun_prop)).measurableSet
  have hmp := (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  have hpre : (homeomorphUnitSphereProd (E d)) ⁻¹' A =
      (Subtype.val ⁻¹' T : Set ({0}ᶜ : Set (E d))) := by
    ext x
    have hx := congrArg Subtype.val ((homeomorphUnitSphereProd (E d)).symm_apply_apply x)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at hx
    simp only [mem_preimage, hA, hT, mem_ofPred_eq]
    rw [hx]
  calc volume S = volume T := (measure_preimage_add _ _ _).symm
    _ = volume (T \ {0}) := (measure_sdiff_null (measure_singleton 0)).symm
    _ = volume (Subtype.val '' (Subtype.val ⁻¹' T : Set ({0}ᶜ : Set (E d)))) := by
        rw [Subtype.image_preimage_coe, sdiff_eq, inter_comm]
    _ = (volume.comap Subtype.val) (Subtype.val ⁻¹' T : Set ({0}ᶜ : Set (E d))) :=
        (comap_subtype_coe_apply (measurableSet_singleton _).compl _ _).symm
    _ = ((volume : Measure (E d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) A := by
        rw [← hpre]
        exact hmp.measure_preimage hAm.nullMeasurableSet
    _ = ∫⁻ u, Measure.volumeIoiPow (d - 1) (Prod.mk u ⁻¹' A)
          ∂((volume : Measure (E d)).toSphere) := Measure.prod_apply hAm
    _ = _ := by
        refine lintegral_congr fun u => ?_
        have hu0 : (u : E d) ≠ 0 := ne_of_mem_sphere u.2 one_ne_zero
        have hslice : Prod.mk u ⁻¹' A = {r : Ioi (0 : ℝ) | (r : ℝ) ≤ radial S c u} := by
          ext r
          simp only [mem_preimage, hA, mem_ofPred_eq]
          constructor
          · intro h
            exact le_csSup (aux_radial_bddAbove hS c hu0) ⟨r.2.out.le, h⟩
          · intro h
            exact mem_of_le_radial hS hstar hc u r.2.out.le h
        rw [hslice, aux_volumeIoiPow_le hd (aux_radial_nonneg' S c u)]
set_option maxHeartbeats 1600000 in
theorem volume_eq_kappa_mul_integral_radial_pow {d : ℕ} (hd : 1 ≤ d) (S : Set (E d)) (c : E d)
    (hS : IsCompact S) (hstar : StarConvex ℝ c S) :
    volume.real S = kappa d * ∫ u, radial S c (u : E d) ^ d ∂(omega d) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have h0 : ∀ u : E d, radial (∅ : Set (E d)) c u = 0 := fun u => by
      simp [radial]
    simp [h0, zero_pow (by omega : d ≠ 0)]
  have hc : c ∈ S := hstar.mem hne
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hmeas := (measurable_radial_of_isCompact hS c).pow_const d
  have hball : (volume : Measure (E d)) (ball 0 1) = ENNReal.ofReal (kappa d) := by
    rw [← Measure.addHaar_closedBall_eq_addHaar_ball, volume_closedBall_eq_kappa hd]
  have huniv : (volume : Measure (E d)).toSphere univ = ENNReal.ofReal (d * kappa d) := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, hball,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hint : ∫ u, radial S c (u : E d) ^ d ∂((volume : Measure (E d)).toSphere) =
      (∫⁻ u, ENNReal.ofReal (radial S c (u : E d) ^ d)
        ∂((volume : Measure (E d)).toSphere)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun u => pow_nonneg (aux_radial_nonneg' S c u) d)
      hmeas.aestronglyMeasurable
  have hlin : ∫⁻ u, ENNReal.ofReal (radial S c (u : E d) ^ d / d)
        ∂((volume : Measure (E d)).toSphere) = ENNReal.ofReal (1 / d) *
      ∫⁻ u, ENNReal.ofReal (radial S c (u : E d) ^ d) ∂((volume : Measure (E d)).toSphere) := by
    rw [← lintegral_const_mul _ hmeas.ennreal_ofReal]
    refine lintegral_congr fun u => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hk := kappa_pos d
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Measure.real, aux_volume_eq_lintegral hd hS hstar hc, hlin, WallCore.omega,
    integral_smul_measure, hint, huniv, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  field_simp
set_option maxHeartbeats 1600000 in
lemma starConvex_cellPiece {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    StarConvex ℝ c (cellPiece C c) :=
  (convex_cellPiece C c).starConvex (mem_cellPiece_self C c hc)
set_option maxHeartbeats 1600000 in
abbrev rho {d : ℕ} (C : Finset (E d)) (c u : E d) : ℝ := radial (cellPiece C c) c u
set_option maxHeartbeats 1600000 in
theorem one_le_rho {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    {u : E d} (hu : ‖u‖ = 1) : 1 ≤ rho C c u := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  refine le_csSup (aux_radial_bddAbove (isCompact_cellPiece C c) c hu0) ⟨zero_le_one, ?_⟩
  apply closedBall_subset_cellPiece hC hc
  simp [hu]
set_option maxHeartbeats 1600000 in
theorem rho_eq_one_of_mem_normalCone {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) {u : E d} (hu : ‖u‖ = 1) (hN : u ∈ normalCone C c) : rho C c u = 1 := by
  refine le_antisymm (csSup_le ⟨0, le_rfl, by simpa using mem_cellPiece_self C c hc⟩ ?_)
    (one_le_rho hC hc hu)
  rintro t ⟨ht0, htD⟩
  by_contra hlt
  have hlt : 1 < t := lt_of_not_ge hlt
  have hn : C.Nonempty := ⟨c, hc⟩
  have hhne : (convexHull ℝ (C : Set (E d))).Nonempty :=
    ⟨c, subset_convexHull ℝ _ (by exact_mod_cast hc)⟩
  have h1 := (mem_hullBody_iff C hn _).1 htD.2
  have h2 : t ≤ infDist (c + t • u) (convexHull ℝ (C : Set (E d))) := by
    rw [le_infDist hhne]
    intro y hy
    have hin := hN y hy
    have hcs := real_inner_le_norm u (c + t • u - y)
    have hexp : ⟪u, c + t • u - y⟫ = t - ⟪u, y - c⟫ := by
      have : c + t • u - y = t • u - (y - c) := by abel
      rw [this, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
      ring
    rw [hexp, hu, one_mul, ← dist_eq_norm] at hcs
    linarith
  linarith
set_option maxHeartbeats 1600000 in
theorem mu_eq_radial {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    mu C c = K d * (∫ u, rho C c (u : E d) ^ d ∂(omega d)) - 2 + (2 - K d) * theta C c := by
  have hk : kappa (d - 1) ≠ 0 := (kappa_pos _).ne'
  have hK : K d = kappa d / kappa (d - 1) := rfl
  unfold mu
  rw [volume_eq_kappa_mul_integral_radial_pow hd _ c (isCompact_cellPiece C c)
    (starConvex_cellPiece C hc), hK]
  field_simp
  ring
set_option maxHeartbeats 1600000 in
private lemma aux_isClosed_normalCone {d : ℕ} (C : Finset (E d)) (c : E d) :
    IsClosed (normalCone C c) := by
  have h : normalCone C c = ⋂ y ∈ convexHull ℝ (C : Set (E d)), {u : E d | ⟪u, y - c⟫ ≤ 0} := by
    ext u
    simp [normalCone]
  rw [h]
  exact isClosed_biInter fun y _ => isClosed_le (by fun_prop) continuous_const
set_option maxHeartbeats 1600000 in
private lemma aux_measurableSet_normalCone {d : ℕ} (C : Finset (E d)) (c : E d) :
    MeasurableSet {u : sphere (0 : E d) 1 | (u : E d) ∈ normalCone C c} :=
  ((aux_isClosed_normalCone C c).preimage continuous_subtype_val).measurableSet
set_option maxHeartbeats 1600000 in
private lemma aux_integrable_rho_pow {d : ℕ} (C : Finset (E d)) (c : E d) (hc : c ∈ C) :
    Integrable (fun u : sphere (0 : E d) 1 => rho C c (u : E d) ^ d) (omega d) := by
  obtain ⟨R, hR⟩ := (isCompact_cellPiece C c).isBounded.subset_closedBall (0 : E d)
  have hmeas := (measurable_radial_of_isCompact (isCompact_cellPiece C c) c).pow_const d
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((R + ‖c‖) ^ d)
    (Filter.Eventually.of_forall fun u => ?_)
  have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  have h0 := aux_radial_nonneg' (cellPiece C c) c u
  have hle : rho C c u ≤ R + ‖c‖ := by
    refine csSup_le ⟨0, le_rfl, by simpa using mem_cellPiece_self C c hc⟩ fun t ht => ?_
    have := aux_radial_le_of_subset hR c u ht
    rwa [hu1, mul_one] at this
  rw [Real.norm_of_nonneg (pow_nonneg h0 d)]
  exact pow_le_pow_left₀ h0 hle d
set_option maxHeartbeats 1600000 in
private lemma aux_mu_eq_off {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    {c : E d} (hc : c ∈ C) :
    mu C c = K d * (∫ u in {u : sphere (0 : E d) 1 | (u : E d) ∉ normalCone C c},
      rho C c (u : E d) ^ d ∂(omega d)) - 2 * (1 - theta C c) := by
  set N := {u : sphere (0 : E d) 1 | (u : E d) ∈ normalCone C c} with hNdef
  have hN : MeasurableSet N := aux_measurableSet_normalCone C c
  have hcompl : {u : sphere (0 : E d) 1 | (u : E d) ∉ normalCone C c} = Nᶜ := rfl
  have hint := aux_integrable_rho_pow C c hc
  have hon : ∫ u in N, rho C c (u : E d) ^ d ∂(omega d) = theta C c := by
    rw [setIntegral_congr_fun hN (g := fun _ => (1 : ℝ)) fun u hu => by
      simp only
      rw [rho_eq_one_of_mem_normalCone hC hc (norm_eq_of_mem_sphere u) hu, one_pow]]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [mu_eq_radial hd C hc, ← integral_add_compl hN hint, hon, hcompl]
  ring
set_option maxHeartbeats 1600000 in
theorem mu_eq_integral_off_normalCone {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    {c : E d} (hc : c ∈ C) :
    mu C c = ∫ u in {u : sphere (0 : E d) 1 | (u : E d) ∉ normalCone C c},
      (K d * rho C c (u : E d) ^ d - 2) ∂(omega d) := by
  set N := {u : sphere (0 : E d) 1 | (u : E d) ∈ normalCone C c} with hNdef
  have hN : MeasurableSet N := aux_measurableSet_normalCone C c
  have hcompl : {u : sphere (0 : E d) 1 | (u : E d) ∉ normalCone C c} = Nᶜ := rfl
  have hint := (aux_integrable_rho_pow C c hc).integrableOn (s := Nᶜ)
  have hu1 : (omega d).real univ = 1 := by rw [Measure.real, omega_univ hd, ENNReal.toReal_one]
  rw [aux_mu_eq_off hd hC hc, hcompl, integral_sub (hint.const_mul (K d))
    (integrable_const (2 : ℝ)), integral_const_mul, setIntegral_const, smul_eq_mul,
    measureReal_compl hN, hu1]
  unfold theta
  ring
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real
noncomputable section
namespace WallCore
open scoped Pointwise in
set_option maxHeartbeats 1600000 in
def alphaE {d : ℕ} (Ecode : Finset (E d)) (u : E d) : ℝ :=
  if h : Ecode.Nonempty then Ecode.inf' h (fun η => angle u η) else π
set_option maxHeartbeats 1600000 in
def maxCos {d : ℕ} (Ecode : Finset (E d)) (u : E d) : ℝ :=
  if h : Ecode.Nonempty then Ecode.sup' h (fun η => ⟪u, η⟫) else -1
set_option maxHeartbeats 1600000 in
theorem alphaE_le_alphaE_add_angle {d : ℕ} (Ecode : Finset (E d)) {u v : E d} (hu : u ≠ 0)
    (hv : v ≠ 0) : alphaE Ecode u ≤ alphaE Ecode v + angle u v := by
  by_cases h : Ecode.Nonempty
  · obtain ⟨η, hη, hηv⟩ := Finset.exists_mem_eq_inf' h (fun η => angle v η)
    simp only [alphaE, h, dite_true]
    rw [hηv]
    calc Ecode.inf' h (fun η => angle u η) ≤ angle u η := Finset.inf'_le _ hη
      _ ≤ angle u v + angle v η := angle_le_angle_add_angle u v η
      _ = angle v η + angle u v := add_comm _ _
  · simp only [alphaE, h, dite_false]
    linarith [angle_nonneg u v]
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real
noncomputable section
namespace WallCore
set_option maxHeartbeats 1600000 in
def bisector {d : ℕ} (c b : E d) : Set (E d) := {x | dist x c = dist x b}
set_option maxHeartbeats 1600000 in
def IsFacetClaimant {d : ℕ} (C : Finset (E d)) (c b : E d) : Prop :=
  b ∈ C ∧ b ≠ c ∧ (voronoiCell C c ∩ bisector c b).Nonempty ∧
    Module.finrank ℝ (vectorSpan ℝ (voronoiCell C c ∩ bisector c b)) = d - 1
open Classical in
set_option maxHeartbeats 1600000 in
def claimants {d : ℕ} (C : Finset (E d)) (c : E d) : Finset (E d) :=
  C.filter (fun b => IsFacetClaimant C c b)
set_option maxHeartbeats 1600000 in
def dir {d : ℕ} (c b : E d) : E d := ‖b - c‖⁻¹ • (b - c)
set_option maxHeartbeats 1600000 in
lemma norm_dir {d : ℕ} {c b : E d} (h : b ≠ c) : ‖dir c b‖ = 1 := by
  have : b - c ≠ 0 := sub_ne_zero.2 h
  simp [dir, norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 this)]
set_option maxHeartbeats 1600000 in
def claimantDirs {d : ℕ} (C : Finset (E d)) (c : E d) : Finset (E d) :=
  (claimants C c).image (dir c)
set_option maxHeartbeats 1600000 in
def nearClaimants {d : ℕ} (C : Finset (E d)) (c : E d) : Finset (E d) :=
  (claimants C c).filter (fun b => dist b c < 2 * Real.sqrt 2)
set_option maxHeartbeats 1600000 in
lemma claimants_subset {d : ℕ} (C : Finset (E d)) (c : E d) : claimants C c ⊆ C := by
  classical
  exact Finset.filter_subset _ _
set_option maxHeartbeats 1600000 in
lemma nearClaimants_subset {d : ℕ} (C : Finset (E d)) (c : E d) :
    nearClaimants C c ⊆ claimants C c :=
  Finset.filter_subset _ _
set_option maxHeartbeats 1600000 in
private lemma aux_bisector_eq {d : ℕ} (c b : E d) :
    bisector c b = (AffineSubspace.perpBisector c b : Set (E d)) := by
  ext x
  simp [bisector, AffineSubspace.mem_perpBisector_iff_dist_eq]
set_option maxHeartbeats 1600000 in
private lemma aux_dist_le_iff {d : ℕ} (c b x : E d) :
    dist x c ≤ dist x b ↔ ⟪x - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2 := by
  have key : ‖x - b‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, b - c⟫ + ‖b - c‖ ^ 2 := by
    rw [show x - b = (x - c) - (b - c) by abel, norm_sub_sq_real]
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), key]
  constructor <;> intro h <;> linarith
set_option maxHeartbeats 1600000 in
private lemma aux_dist_lt_iff {d : ℕ} (c b x : E d) :
    dist x c < dist x b ↔ ⟪x - c, b - c⟫ < ‖b - c‖ ^ 2 / 2 := by
  have key : ‖x - b‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, b - c⟫ + ‖b - c‖ ^ 2 := by
    rw [show x - b = (x - c) - (b - c) by abel, norm_sub_sq_real]
  rw [dist_eq_norm, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), key]
  constructor <;> intro h <;> linarith
set_option maxHeartbeats 1600000 in
private lemma aux_dist_eq_iff {d : ℕ} (c b x : E d) :
    dist x c = dist x b ↔ ⟪x - c, b - c⟫ = ‖b - c‖ ^ 2 / 2 := by
  have key : ‖x - b‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, b - c⟫ + ‖b - c‖ ^ 2 := by
    rw [show x - b = (x - c) - (b - c) by abel, norm_sub_sq_real]
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), key]
  constructor <;> intro h <;> linarith
set_option maxHeartbeats 1600000 in
private lemma aux_recCone_halfspaces {d : ℕ} (S : Finset (E d)) (c : E d) :
    recCone {x | ∀ b ∈ S, ⟪x - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2} = {u | ∀ b ∈ S, ⟪u, b - c⟫ ≤ 0} := by
  ext u
  simp only [recCone, mem_ofPred_eq]
  constructor
  · intro h b hb
    by_contra hpos
    push Not at hpos
    have hc0 : ∀ b ∈ S, ⟪c - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2 := fun b _ => by
      rw [sub_self, inner_zero_left]; positivity
    set t := ‖b - c‖ ^ 2 / ⟪u, b - c⟫ + 1 with ht
    have ht0 : 0 ≤ t := by positivity
    have := h c hc0 t ht0 b hb
    rw [show c + t • u - c = t • u by abel, inner_smul_left, RCLike.conj_to_real, ht, add_mul,
      div_mul_cancel₀ _ hpos.ne'] at this
    nlinarith [sq_nonneg ‖b - c‖]
  · intro h x hx t ht b hb
    rw [show x + t • u - c = (x - c) + t • u by abel, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
    nlinarith [hx b hb, h b hb]
set_option maxHeartbeats 1600000 in
private lemma aux_voronoiCell_eq_halfspaces {d : ℕ} (C : Finset (E d)) (c : E d) :
    voronoiCell C c = {x | ∀ b ∈ C, ⟪x - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2} := by
  ext x; exact mem_voronoiCell_iff C c x
set_option maxHeartbeats 1600000 in
private lemma aux_one_le_d {d : ℕ} {c b : E d} (h : b ≠ c) : 1 ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd (by ext i; exact i.elim0) h
  · exact hd
set_option maxHeartbeats 1600000 in
private lemma aux_finrank_face {d : ℕ} {T U : Set (E d)} {c b y : E d} (hbc : b ≠ c)
    (hT : T ⊆ bisector c b) (hy : y ∈ bisector c b) (hU : IsOpen U) (hyU : y ∈ U)
    (hUT : U ∩ bisector c b ⊆ T) :
    T.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ T) = d - 1 := by
  set A := AffineSubspace.perpBisector c b
  rw [aux_bisector_eq] at hT hy hUT
  have hyT : y ∈ T := hUT ⟨hyU, hy⟩
  refine ⟨⟨y, hyT⟩, ?_⟩
  have hspan : vectorSpan ℝ T = A.direction := by
    apply le_antisymm
    · rw [AffineSubspace.direction_eq_vectorSpan]; exact vectorSpan_mono ℝ hT
    · intro w hw
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU y hyU
      set t := ε / (2 * (‖w‖ + 1)) with htdef
      have ht : 0 < t := by positivity
      have hp : t • w +ᵥ y ∈ A := AffineSubspace.vadd_mem_of_mem_direction
        (A.direction.smul_mem t hw) hy
      have hpU : t • w +ᵥ y ∈ U := by
        apply hball
        rw [Metric.mem_ball, vadd_eq_add, dist_eq_norm, add_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg ht.le, htdef]
        have h1 : 0 < ‖w‖ + 1 := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg w]
      have hmem := vsub_mem_vectorSpan ℝ (hUT ⟨hpU, hp⟩) hyT
      rw [vadd_vsub] at hmem
      have := (vectorSpan ℝ T).smul_mem t⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  rw [hspan, AffineSubspace.direction_perpBisector]
  have hd := aux_one_le_d hbc
  have : Fact (Module.finrank ℝ (E d) = d - 1 + 1) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  exact Submodule.finrank_orthogonal_span_singleton (vsub_ne_zero.2 hbc)
set_option maxHeartbeats 1600000 in
private lemma aux_redundant {d : ℕ} (C : Finset (E d)) (c : E d) (S : Finset (E d)) (hS : S ⊆ C)
    (hP : voronoiCell C c = {x | ∀ b ∈ S, dist x c ≤ dist x b}) {b : E d} (hbS : b ∈ S)
    (hbc : b ≠ c) (hnot : ¬ IsFacetClaimant C c b) :
    voronoiCell C c = {x | ∀ b' ∈ S.erase b, dist x c ≤ dist x b'} := by
  classical
  apply Subset.antisymm
  · rw [hP]; intro x hx b' hb'; exact hx b' (Finset.mem_of_mem_erase hb')
  intro x hx
  by_contra hxP
  rw [hP] at hxP
  have hviol : ¬ dist x c ≤ dist x b := by
    intro h; apply hxP; intro b' hb'
    by_cases hb'b : b' = b
    · rw [hb'b]; exact h
    · exact hx b' (Finset.mem_erase.2 ⟨hb'b, hb'⟩)
  rw [aux_dist_le_iff, not_le] at hviol
  set B := ‖b - c‖ ^ 2 / 2 with hB
  set g := ⟪x - c, b - c⟫ with hg
  have hBpos : 0 < B := by
    have : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hbc)
    positivity
  have hgpos : 0 < g := hBpos.trans hviol
  set t := B / g with ht
  have ht0 : 0 < t := div_pos hBpos hgpos
  have ht1 : t < 1 := (div_lt_one hgpos).2 hviol
  set y := c + t • (x - c) with hy
  have hyc : y - c = t • (x - c) := by rw [hy]; abel
  have hyB : y ∈ bisector c b := by
    show dist y c = dist y b
    rw [aux_dist_eq_iff, hyc, inner_smul_left, RCLike.conj_to_real, ← hg, ht,
      div_mul_cancel₀ _ hgpos.ne']
  set U : Set (E d) := ⋂ z ∈ (S.erase b).erase c, {x | dist x c < dist x z} with hUdef
  have hU : IsOpen U := isOpen_biInter_finset fun z _ =>
    isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have hyU : y ∈ U := by
    rw [hUdef, mem_iInter₂]
    intro z hz
    have hzc := Finset.ne_of_mem_erase hz
    have hz' := Finset.mem_of_mem_erase hz
    have hxz := (aux_dist_le_iff c z x).1 (hx z hz')
    rw [mem_ofPred_eq, aux_dist_lt_iff, hyc, inner_smul_left, RCLike.conj_to_real]
    have hzpos : 0 < ‖z - c‖ ^ 2 / 2 := by
      have : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
      positivity
    nlinarith
  apply hnot
  refine ⟨hS hbS, hbc, aux_finrank_face hbc inter_subset_right hyB hU hyU ?_⟩
  rintro x' ⟨hx'U, hx'B⟩
  refine ⟨?_, hx'B⟩
  rw [hP]
  intro z hz
  by_cases hzc : z = c
  · rw [hzc]
  by_cases hzb : z = b
  · rw [hzb]; exact hx'B.le
  exact (mem_iInter₂.1 hx'U z (Finset.mem_erase.2 ⟨hzc, Finset.mem_erase.2 ⟨hzb, hz⟩⟩)).le
set_option maxHeartbeats 1600000 in
private lemma aux_claimants_superset {d : ℕ} (C : Finset (E d)) (c : E d) (S : Finset (E d)) :
    S ⊆ C → voronoiCell C c = {x | ∀ b ∈ S, dist x c ≤ dist x b} →
      {x | ∀ b ∈ claimants C c, dist x c ≤ dist x b} ⊆ voronoiCell C c := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS hP
    by_cases h : ∃ b ∈ S, b ≠ c ∧ ¬ IsFacetClaimant C c b
    · obtain ⟨b, hbS, hbc, hnot⟩ := h
      exact ih (S.erase b) (Finset.erase_ssubset hbS) ((Finset.erase_subset _ _).trans hS)
        (aux_redundant C c S hS hP hbS hbc hnot)
    · push Not at h
      intro x hx
      rw [hP]
      intro b hb
      by_cases hbc : b = c
      · rw [hbc]
      · exact hx b (Finset.mem_filter.2 ⟨hS hb, h b hb hbc⟩)
set_option maxHeartbeats 1600000 in
theorem voronoiCell_eq_claimants {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    voronoiCell C c = {x | ∀ b ∈ claimants C c, dist x c ≤ dist x b} := by
  apply Subset.antisymm
  · intro x hx b hb
    exact hx b (claimants_subset C c hb)
  · exact aux_claimants_superset C c C subset_rfl rfl
set_option maxHeartbeats 1600000 in
private lemma aux_normalCone_eq_claimants {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    normalCone C c = {u | ∀ b ∈ claimants C c, ⟪u, b - c⟫ ≤ 0} := by
  rw [normalCone_eq_of_generators, ← aux_recCone_halfspaces, ← aux_voronoiCell_eq_halfspaces,
    voronoiCell_eq_claimants C hc, ← aux_recCone_halfspaces]
  congr 1
  ext x
  exact forall₂_congr fun b _ => aux_dist_le_iff c b x
set_option maxHeartbeats 1600000 in
theorem normalCone_eq_claimants {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    normalCone C c = {u | ∀ b ∈ claimants C c, ⟪u, b - c⟫ ≤ 0} :=
  aux_normalCone_eq_claimants C hc
set_option maxHeartbeats 1600000 in
theorem isFacetClaimant_of_near {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    {c b : E d} (hc : c ∈ C) (hb : b ∈ C) (hbc : b ≠ c) (hL : dist b c < 2 * Real.sqrt 2) :
    IsFacetClaimant C c b := by
  classical
  refine ⟨hb, hbc, ?_⟩
  set U : Set (E d) := ⋂ z ∈ (C.erase c).erase b, {x | dist x c < dist x z} with hUdef
  have hU : IsOpen U := isOpen_biInter_finset fun z _ =>
    isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  set y : E d := (1 / 2 : ℝ) • (c + b) with hydef
  have hyc : y - c = (1 / 2 : ℝ) • (b - c) := by rw [hydef]; module
  have hyb : y - b = (1 / 2 : ℝ) • (c - b) := by rw [hydef]; module
  have hy : y ∈ bisector c b := by
    show dist y c = dist y b
    rw [dist_eq_norm, dist_eq_norm, hyc, hyb, norm_smul, norm_smul, norm_sub_rev]
  have hyU : y ∈ U := by
    rw [hUdef, mem_iInter₂]
    intro z hz
    have hzb := Finset.ne_of_mem_erase hz
    have hz' := Finset.mem_erase.1 (Finset.mem_of_mem_erase hz)
    have hzc := hC z hz'.2 c hc hz'.1
    have hzb2 := hC z hz'.2 b hb hzb
    rw [mem_ofPred_eq]
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    rw [dist_eq_norm, dist_eq_norm, hyc, norm_smul]
    have hpar := parallelogram_law_with_norm ℝ (c - z) (b - z)
    have hyz : y - z = (1 / 2 : ℝ) • ((c - z) + (b - z)) := by rw [hydef]; module
    have hdiff : (c - z) - (b - z) = -(b - c) := by abel
    rw [hdiff, norm_neg] at hpar
    rw [hyz, norm_smul]
    rw [dist_eq_norm] at hzc hzb2 hL
    rw [norm_sub_rev] at hzc
    rw [norm_sub_rev] at hzb2
    have hL2 : ‖b - c‖ ^ 2 < 8 := by
      have h0 : 0 ≤ ‖b - c‖ := norm_nonneg _
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    simp only [one_div, norm_inv, Real.norm_ofNat]
    nlinarith [norm_nonneg (c - z), norm_nonneg (b - z)]
  refine aux_finrank_face hbc inter_subset_right hy hU hyU ?_
  rintro x ⟨hxU, hxB⟩
  refine ⟨fun z hz => ?_, hxB⟩
  by_cases hzc : z = c
  · rw [hzc]
  by_cases hzb : z = b
  · rw [hzb]; exact hxB.le
  have : z ∈ (C.erase c).erase b := Finset.mem_erase.2 ⟨hzb, Finset.mem_erase.2 ⟨hzc, hz⟩⟩
  exact (mem_iInter₂.1 hxU z this).le
set_option maxHeartbeats 1600000 in
theorem nearClaimants_eq {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) :
    nearClaimants C c = (C.erase c).filter (fun b => dist b c < 2 * Real.sqrt 2) := by
  classical
  ext b
  simp only [nearClaimants, claimants, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, hL⟩
    exact ⟨⟨h.2.1, h.1⟩, hL⟩
  · rintro ⟨⟨hbc, hb⟩, hL⟩
    exact ⟨⟨hb, isFacetClaimant_of_near hd hC hc hb hbc hL⟩, hL⟩
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real Pointwise
noncomputable section
namespace WallCore
lemma inner_nonpos_iff_pi_div_two_le_angle {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} : ⟪x,y⟫ ≤ 0 ↔ π / 2 ≤ angle x y := by
  rw [angle, ← not_lt, ← not_lt, Real.arccos_lt_pi_div_two]
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [lt_div_iff₀ (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)), zero_mul]
set_option maxHeartbeats 1600000 in
private lemma aux_mem_hullBody_of_norm {d : ℕ} (C : Finset (E d)) {p w : E d}
    (hp : p ∈ convexHull ℝ (C : Set (E d))) (hw : ‖w‖ ≤ 1) : p + w ∈ hullBody C :=
  ⟨p, hp, w, mem_closedBall_zero_iff.2 hw, rfl⟩
set_option maxHeartbeats 1600000 in
private lemma aux_angle_dir {d : ℕ} (u : E d) {c b : E d} (hbc : b ≠ c) :
    angle u (dir c b) = angle u (b - c) :=
  angle_smul_right_of_pos u (b - c) (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hbc)))
set_option maxHeartbeats 1600000 in
private lemma aux_ne_of_mem_claimants {d : ℕ} {C : Finset (E d)} {c b : E d}
    (hb : b ∈ claimants C c) : b ≠ c := by
  classical
  exact (Finset.mem_filter.1 hb).2.2.1
set_option maxHeartbeats 1600000 in
private lemma aux_nonempty_of_maxCos_pos {d : ℕ} {D : Finset (E d)} {u : E d}
    (h : 0 < maxCos D u) : D.Nonempty := by
  by_contra hne
  simp only [maxCos, hne, dite_false] at h
  norm_num at h
set_option maxHeartbeats 1600000 in
private lemma aux_alphaE_attained {d : ℕ} (D : Finset (E d)) (u : E d) (hne : D.Nonempty) :
    ∃ η ∈ D, alphaE D u = angle u η := by
  obtain ⟨η, hη, h⟩ := Finset.exists_mem_eq_inf' hne (fun η => angle u η)
  exact ⟨η, hη, by simp only [alphaE, hne, dite_true]; exact h⟩
set_option maxHeartbeats 1600000 in
private lemma aux_alphaE_le {d : ℕ} {D : Finset (E d)} {η : E d} (hη : η ∈ D) (u : E d) :
    alphaE D u ≤ angle u η := by
  have hne : D.Nonempty := ⟨η, hη⟩
  simp only [alphaE, hne, dite_true]
  exact Finset.inf'_le _ hη
set_option maxHeartbeats 1600000 in
private lemma aux_alphaE_lt_half_pi {d : ℕ} {D : Finset (E d)} {u : E d}
    (h : 0 < maxCos D u) : alphaE D u < π / 2 := by
  have hne := aux_nonempty_of_maxCos_pos h
  obtain ⟨η, hη, hηeq⟩ := Finset.exists_mem_eq_sup' hne (fun η => ⟪u, η⟫)
  have hpos : 0 < ⟪u, η⟫ := by
    simp only [maxCos, hne, dite_true] at h
    rwa [hηeq] at h
  have hang : angle u η < π / 2 := lt_of_not_ge fun h' =>
    absurd (inner_nonpos_iff_pi_div_two_le_angle.2 h') (not_le.2 hpos)
  exact (aux_alphaE_le hη u).trans_lt hang
set_option maxHeartbeats 1600000 in
theorem capsule_floor {d : ℕ} (C : Finset (E d)) {c b : E d} (hc : c ∈ C) (hb : b ∈ C)
    (hbc : b ≠ c) {u : E d} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (hH : c + t • u ∈ voronoiCell C c)
    (hsin : t * Real.sin (angle u (b - c)) ≤ 1)
    (hobtuse : π / 2 ≤ angle u (b - c) → t ≤ 1) :
    c + t • u ∈ cellPiece C c := by
  refine ⟨hH, ?_⟩
  have hcC : c ∈ convexHull ℝ (C : Set (E d)) := subset_convexHull ℝ _ (by exact_mod_cast hc)
  have hbC : b ∈ convexHull ℝ (C : Set (E d)) := subset_convexHull ℝ _ (by exact_mod_cast hb)
  have hhalf : t * ⟪u, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2 := by
    have := (mem_voronoiCell_iff C c _).1 hH b hb
    rwa [add_sub_cancel_left, real_inner_smul_left] at this
  have hL : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hbc)
  rcases le_or_gt ⟪u, b - c⟫ 0 with hneg | hpos
  · have ht1 : t ≤ 1 := hobtuse (inner_nonpos_iff_pi_div_two_le_angle.1 hneg)
    refine aux_mem_hullBody_of_norm C hcC ?_
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht]
    exact ht1
  · set s : ℝ := t * ⟪u, b - c⟫ / ‖b - c‖ ^ 2 with hs
    have hL2 : 0 < ‖b - c‖ ^ 2 := by positivity
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by
      rw [hs, div_le_one hL2]
      linarith
    have hp := (convex_convexHull ℝ (C : Set (E d))).add_smul_sub_mem hcC hbC ⟨hs0, hs1⟩
    have heq : c + t • u = (c + s • (b - c)) + (t • u - s • (b - c)) := by abel
    rw [heq]
    refine aux_mem_hullBody_of_norm C hp ?_
    have hcos : Real.cos (angle u (b - c)) = ⟪u, b - c⟫ / ‖b - c‖ := by
      rw [cos_angle, hu, one_mul]
    have hsc := Real.sin_sq_add_cos_sq (angle u (b - c))
    rw [hcos] at hsc
    have hsn := sin_angle_nonneg u (b - c)
    have key : ‖t • u - s • (b - c)‖ ^ 2 = (t * Real.sin (angle u (b - c))) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hu, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs0, mul_pow, mul_pow]
      have : Real.sin (angle u (b - c)) ^ 2 = 1 - (⟪u, b - c⟫ / ‖b - c‖) ^ 2 := by linarith
      rw [mul_pow t, this, hs]
      field_simp
      ring
    have h0 : 0 ≤ t * Real.sin (angle u (b - c)) := mul_nonneg ht hsn
    nlinarith [norm_nonneg (t • u - s • (b - c))]
set_option maxHeartbeats 1600000 in
private lemma aux_capsule_of_code {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    (S : Finset (E d)) (hS : S ⊆ claimants C c) {u : E d} (hu : ‖u‖ = 1)
    (hA : 0 < maxCos (S.image (dir c)) u) {t : ℝ} (ht : 0 ≤ t)
    (hH : c + t • u ∈ voronoiCell C c)
    (hsin : t * Real.sin (alphaE (S.image (dir c)) u) ≤ 1) :
    c + t • u ∈ cellPiece C c := by
  have hne := aux_nonempty_of_maxCos_pos hA
  obtain ⟨η, hη, hηeq⟩ := aux_alphaE_attained _ u hne
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
  have hbcl := hS hb
  have hbC := claimants_subset C c hbcl
  have hbc := aux_ne_of_mem_claimants hbcl
  have hang : angle u (b - c) = alphaE (S.image (dir c)) u := by
    rw [hηeq, aux_angle_dir u hbc]
  have hlt := aux_alphaE_lt_half_pi hA
  refine capsule_floor C hc hbC hbc hu ht hH (by rwa [hang]) fun h => ?_
  rw [hang] at h
  exact absurd h (not_le.2 hlt)
set_option maxHeartbeats 1600000 in
theorem union_route_floor {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) {u : E d}
    (hu : ‖u‖ = 1) (hA : 0 < maxCos (claimantDirs C c) u) {t : ℝ} (ht : 0 ≤ t)
    (hH : c + t • u ∈ voronoiCell C c)
    (hsin : t * Real.sin (alphaE (claimantDirs C c) u) ≤ 1) :
    c + t • u ∈ cellPiece C c :=
  aux_capsule_of_code C hc (claimants C c) subset_rfl hu hA ht hH hsin
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real
noncomputable section
namespace WallCore
set_option maxHeartbeats 1600000 in
def cscCap (x : ℝ) : ℝ :=
  if Real.sin x = 0 then Real.sqrt 2 else min (1 / Real.sin x) (Real.sqrt 2)
set_option maxHeartbeats 1600000 in
def secCap (p : ℝ) : ℝ :=
  if p < π / 2 then min (1 / Real.cos p) (Real.sqrt 2) else Real.sqrt 2
set_option maxHeartbeats 1600000 in
def wRad (L x : ℝ) : ℝ :=
  if x < π / 2 then min (min (L / 2 / Real.cos x) (Real.sqrt 2)) (cscCap x) else 1
set_option maxHeartbeats 1600000 in
abbrev hRad (p : ℝ) : ℝ := wRad 2 p
set_option maxHeartbeats 1600000 in
def wallRad {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) : ℝ :=
  if h : Q.Nonempty then
    Q.inf' h (fun b => if 0 < Real.cos (angle u (b - c)) then
      dist b c / 2 / Real.cos (angle u (b - c)) else Real.sqrt 2)
  else Real.sqrt 2
set_option maxHeartbeats 1600000 in
abbrev dirs {d : ℕ} (c : E d) (Q : Finset (E d)) : Finset (E d) := Q.image (dir c)
set_option maxHeartbeats 1600000 in
def routeRad {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) : ℝ :=
  min (min (wallRad c Q u) (Real.sqrt 2)) (cscCap (alphaE (dirs c Q) u))
set_option maxHeartbeats 1600000 in
def Mcap (d : ℕ) (c : E d) (Q : Finset (E d)) : ℝ :=
  ∫ u in {u : sphere (0 : E d) 1 | 0 < maxCos (dirs c Q) (u : E d)},
    (K d * routeRad c Q (u : E d) ^ d - 2) ∂(omega d)
set_option maxHeartbeats 1600000 in
private lemma aux_kernel_one_le_cscCap {x : ℝ} (hs : 0 ≤ Real.sin x) : 1 ≤ cscCap x := by
  unfold cscCap
  split_ifs with h
  · exact Real.one_lt_sqrt_two.le
  · have hpos : 0 < Real.sin x := lt_of_le_of_ne hs (Ne.symm h)
    refine le_min ?_ Real.one_lt_sqrt_two.le
    rw [le_div_iff₀ hpos, one_mul]
    exact Real.sin_le_one x
set_option maxHeartbeats 1600000 in
theorem one_le_cscCap {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) : 1 ≤ cscCap x :=
  aux_kernel_one_le_cscCap (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ)
set_option maxHeartbeats 1600000 in
theorem cscCap_le_sqrt_two (x : ℝ) : cscCap x ≤ Real.sqrt 2 := by
  unfold cscCap
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _
set_option maxHeartbeats 1600000 in
theorem cscCap_mul_sin_le (x : ℝ) : cscCap x * Real.sin x ≤ 1 := by
  unfold cscCap
  split_ifs with h
  · rw [h, mul_zero]; exact zero_le_one
  · rcases lt_or_gt_of_ne h with hneg | hpos
    · have hm : min (1 / Real.sin x) (Real.sqrt 2) = 1 / Real.sin x :=
        min_eq_left ((one_div_neg.2 hneg).le.trans (Real.sqrt_nonneg 2))
      rw [hm, one_div_mul_cancel h]
    · calc min (1 / Real.sin x) (Real.sqrt 2) * Real.sin x ≤ 1 / Real.sin x * Real.sin x :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le
        _ = 1 := one_div_mul_cancel h
set_option maxHeartbeats 1600000 in
theorem wRad_of_half_pi_le {L x : ℝ} (hx : π / 2 ≤ x) : wRad L x = 1 := by
  simp [wRad, not_lt.2 hx]
set_option maxHeartbeats 1600000 in
private lemma aux_kernel_cos_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x < π / 2) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx⟩
set_option maxHeartbeats 1600000 in
theorem one_le_wRad {L x : ℝ} (hL : 2 ≤ L) (hx0 : 0 ≤ x) (hxπ : x ≤ π) : 1 ≤ wRad L x := by
  unfold wRad
  split_ifs with h
  · have hcos := aux_kernel_cos_pos hx0 h
    refine le_min (le_min ?_ Real.one_lt_sqrt_two.le)
      (aux_kernel_one_le_cscCap (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ))
    rw [le_div_iff₀ hcos, one_mul]
    linarith [Real.cos_le_one x]
  · exact le_rfl
set_option maxHeartbeats 1600000 in
theorem wRad_le_sqrt_two {L x : ℝ} (hx0 : 0 ≤ x) : wRad L x ≤ Real.sqrt 2 := by
  unfold wRad
  split_ifs
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact Real.one_lt_sqrt_two.le
set_option maxHeartbeats 1600000 in
private lemma aux_kernel_measurable_cscCap : Measurable cscCap :=
  Measurable.ite (measurableSet_eq_fun Real.measurable_sin measurable_const) measurable_const
    ((measurable_const.div Real.measurable_sin).min measurable_const)
set_option maxHeartbeats 1600000 in
theorem measurable_wRad (L : ℝ) : Measurable (wRad L) :=
  Measurable.ite measurableSet_Iio
    (((measurable_const.div Real.measurable_cos).min measurable_const).min
      aux_kernel_measurable_cscCap) measurable_const
set_option maxHeartbeats 1600000 in
theorem measurable_cscCap : Measurable cscCap := aux_kernel_measurable_cscCap
set_option maxHeartbeats 1600000 in
private lemma aux_kernel_angle_continuous {d : ℕ} (e : E d) :
    Continuous fun u : sphere (0 : E d) 1 => angle (u : E d) e := by
  have h : (fun u : sphere (0 : E d) 1 => angle (u : E d) e) =
      fun u : sphere (0 : E d) 1 => Real.arccos (⟪(u : E d), e⟫ / (1 * ‖e‖)) := by
    funext u
    rw [angle, norm_eq_of_mem_sphere u]
  rw [h]
  exact Real.continuous_arccos.comp
    ((continuous_subtype_val.inner continuous_const).div_const _)
set_option maxHeartbeats 1600000 in
private lemma aux_kernel_alphaE_continuous {d : ℕ} (Ecode : Finset (E d)) :
    Continuous fun u : sphere (0 : E d) 1 => alphaE Ecode (u : E d) := by
  unfold alphaE
  by_cases h : Ecode.Nonempty
  · simp only [h, dite_true]
    exact Continuous.finset_inf'_apply h (fun η _ => aux_kernel_angle_continuous η)
  · simp only [h, dite_false]
    exact continuous_const
set_option maxHeartbeats 1600000 in
private lemma aux_kernel_maxCos_continuous {d : ℕ} (Ecode : Finset (E d)) :
    Continuous fun u : sphere (0 : E d) 1 => maxCos Ecode (u : E d) := by
  unfold maxCos
  by_cases h : Ecode.Nonempty
  · simp only [h, dite_true]
    exact Continuous.finset_sup'_apply h
      (fun η _ => continuous_subtype_val.inner continuous_const)
  · simp only [h, dite_false]
    exact continuous_const
set_option maxHeartbeats 1600000 in
theorem measurable_alphaE {d : ℕ} (Ecode : Finset (E d)) :
    Measurable fun u : sphere (0 : E d) 1 => alphaE Ecode (u : E d) :=
  (aux_kernel_alphaE_continuous Ecode).measurable
set_option maxHeartbeats 1600000 in
theorem alphaE_nonneg {d : ℕ} (Ecode : Finset (E d)) (u : E d) : 0 ≤ alphaE Ecode u := by
  unfold alphaE
  split_ifs with h
  · exact Finset.le_inf' _ _ fun η _ => angle_nonneg _ _
  · exact Real.pi_pos.le
set_option maxHeartbeats 1600000 in
theorem alphaE_le_pi {d : ℕ} (Ecode : Finset (E d)) (u : E d) : alphaE Ecode u ≤ π := by
  unfold alphaE
  split_ifs with h
  · obtain ⟨η, hη⟩ := h
    exact (Finset.inf'_le _ hη).trans (angle_le_pi _ _)
  · exact le_rfl
set_option maxHeartbeats 1600000 in
theorem measurable_routeRad {d : ℕ} (c : E d) (Q : Finset (E d)) :
    Measurable fun u : sphere (0 : E d) 1 => routeRad c Q (u : E d) := by
  have hwall : Measurable fun u : sphere (0 : E d) 1 => wallRad c Q (u : E d) := by
    unfold wallRad
    by_cases h : Q.Nonempty
    · simp only [h, dite_true]
      set g : E d → sphere (0 : E d) 1 → ℝ := fun b u =>
        if 0 < Real.cos (angle (u : E d) (b - c)) then
          dist b c / 2 / Real.cos (angle (u : E d) (b - c)) else Real.sqrt 2 with hg
      have hfun : (fun u : sphere (0 : E d) 1 => Q.inf' h (fun b => g b u)) = Q.inf' h g :=
        funext fun u => (Finset.apply_inf'_eq_inf'_comp (f := g) h
          (fun F : sphere (0 : E d) 1 → ℝ => F u) (fun _ _ => rfl)).symm
      rw [hfun]
      refine Finset.inf'_induction h g (p := Measurable) (fun _ hf _ hg' => hf.inf hg')
        fun b _ => ?_
      have hcos := (Real.continuous_cos.comp (aux_kernel_angle_continuous (b - c))).measurable
      exact Measurable.ite (measurableSet_lt measurable_const hcos)
        (measurable_const.div hcos) measurable_const
    · simp only [h, dite_false]
      exact measurable_const
  exact (hwall.min measurable_const).min (aux_kernel_measurable_cscCap.comp (measurable_alphaE _))
set_option maxHeartbeats 1600000 in
theorem routeRad_nonneg {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) : 0 ≤ routeRad c Q u := by
  unfold routeRad
  refine le_min (le_min ?_ (Real.sqrt_nonneg 2)) (zero_le_one.trans (aux_kernel_one_le_cscCap
    (Real.sin_nonneg_of_nonneg_of_le_pi (alphaE_nonneg _ u) (alphaE_le_pi _ u))))
  unfold wallRad
  split_ifs with h
  · refine Finset.le_inf' _ _ fun b _ => ?_
    split_ifs with hc
    · exact div_nonneg (div_nonneg dist_nonneg zero_le_two) hc.le
    · exact Real.sqrt_nonneg 2
  · exact Real.sqrt_nonneg 2
set_option maxHeartbeats 1600000 in
theorem routeRad_le_sqrt_two {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) :
    routeRad c Q u ≤ Real.sqrt 2 :=
  (min_le_left _ _).trans (min_le_right _ _)
set_option maxHeartbeats 1600000 in
theorem measurableSet_served {d : ℕ} (Ecode : Finset (E d)) :
    MeasurableSet {u : sphere (0 : E d) 1 | 0 < maxCos Ecode (u : E d)} :=
  (isOpen_lt continuous_const (aux_kernel_maxCos_continuous Ecode)).measurableSet
end WallCore
end
end
section
open Real
noncomputable section
namespace WallCore
set_option maxHeartbeats 1600000 in
private lemma aux_an_Gamma_sq_le {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1 / 2) ^ 2 ≤ Real.Gamma a * Real.Gamma (a + 1) := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := a) (t := a + 1)
    (a := 1 / 2) (b := 1 / 2) ha (by linarith) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * (a + 1) = a + 1 / 2 by ring] at h
  have p0 : 0 < Real.Gamma (a + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have p1 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have p2 : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsq : (Real.Gamma a ^ (1 / 2 : ℝ) * Real.Gamma (a + 1) ^ (1 / 2 : ℝ)) ^ 2
      = Real.Gamma a * Real.Gamma (a + 1) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Real.Gamma (a + 1) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul p1.le, ← Real.rpow_mul p2.le]
    norm_num
  rw [← hsq]
  exact pow_le_pow_left₀ p0.le h 2
set_option maxHeartbeats 1600000 in
theorem kappa_mul_add_two_le (m : ℕ) : kappa m * kappa (m + 2) ≤ kappa (m + 1) ^ 2 := by
  unfold kappa
  have ha : 0 < (m : ℝ) / 2 + 1 := by positivity
  have h1 : ((m + 1 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 / 2 := by push_cast; ring
  have h2 : ((m + 2 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 := by push_cast; ring
  rw [h1, h2]
  have hG := aux_an_Gamma_sq_le ha
  have p1 := Real.Gamma_pos_of_pos ha
  have p2 := Real.Gamma_pos_of_pos (by linarith : 0 < (m : ℝ) / 2 + 1 + 1)
  have p3 := Real.Gamma_pos_of_pos (by linarith : 0 < (m : ℝ) / 2 + 1 + 1 / 2)
  rw [div_mul_div_comm, div_pow, ← pow_add, ← pow_mul,
    show m + (m + 2) = (m + 1) * 2 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hG
set_option maxHeartbeats 1600000 in
theorem K_succ_le (n : ℕ) : K (n + 2) ≤ K (n + 1) := by
  unfold K
  rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
    div_le_div_iff₀ (kappa_pos _) (kappa_pos _)]
  nlinarith [kappa_mul_add_two_le n]
set_option maxHeartbeats 1600000 in
theorem K_mul_succ (n : ℕ) : K (n + 2) * K (n + 1) = 2 * π / (n + 2) := by
  unfold K
  rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, kappa_add_two]
  have := kappa_pos n
  have := kappa_pos (n + 1)
  field_simp
set_option maxHeartbeats 1600000 in
theorem kappa_two : kappa 2 = π := by
  rw [show (2 : ℕ) = 0 + 2 by rfl, kappa_add_two, kappa_zero]; push_cast; ring
set_option maxHeartbeats 1600000 in
theorem kappa_three : kappa 3 = 4 * π / 3 := by
  have h : kappa (1 + 2) = 2 * π / ((1 : ℕ) + 2) * kappa 1 := kappa_add_two 1
  rw [kappa_one] at h
  norm_num at h
  rw [h]; ring
set_option maxHeartbeats 1600000 in
theorem K_two : K 2 = π / 2 := by
  unfold K; rw [kappa_two, show (2 : ℕ) - 1 = 1 by rfl, kappa_one]
set_option maxHeartbeats 1600000 in
theorem K_three : K 3 = 4 / 3 := by
  unfold K; rw [kappa_three, show (3 : ℕ) - 1 = 2 by rfl, kappa_two]; field_simp
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real
noncomputable section
namespace WallCore
set_option maxHeartbeats 1600000 in
theorem integral_sin_pow_pos (d : ℕ) : 0 < ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) :=
  _root_.integral_sin_pow_pos (d - 2)
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real
noncomputable section
namespace WallCore
set_option maxHeartbeats 1600000 in
theorem K_eq_integral_sin_pow {d : ℕ} (hd : 1 ≤ d) :
    K d = ∫ t in (0 : ℝ)..π, Real.sin t ^ d := by
  have hrec : ∀ m : ℕ, 1 ≤ m → K (m + 2) = ((m : ℝ) + 1) / ((m : ℝ) + 2) * K m := by
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h1 := kappa_add_two (j + 1)
    have h2 := kappa_add_two j
    have hk0 := kappa_pos j
    have hk1 := kappa_pos (j + 1)
    simp only [K, show j + 1 + 2 - 1 = j + 2 by omega, show j + 1 - 1 = j by omega]
    rw [h1, h2]
    push_cast
    field_simp
    ring
  have hirec : ∀ m : ℕ, (∫ t in (0 : ℝ)..π, Real.sin t ^ (m + 2)) =
      ((m : ℝ) + 1) / ((m : ℝ) + 2) * ∫ t in (0 : ℝ)..π, Real.sin t ^ m := by
    intro m
    rw [integral_sin_pow]
    simp
  have key : ∀ n : ℕ, K (n + 1) = (∫ t in (0 : ℝ)..π, Real.sin t ^ (n + 1)) ∧
      K (n + 2) = ∫ t in (0 : ℝ)..π, Real.sin t ^ (n + 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [K, kappa_one, kappa_zero, integral_sin]; norm_num
      · rw [K_two]; simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 2 = (n + 1) + 2 by ring, hrec (n + 1) (by omega), hirec (n + 1), ih.1]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact (key n).1
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal
noncomputable section
namespace WallCore
set_option maxHeartbeats 1600000 in
def omegaOf (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] : Measure (sphere (0 : V) 1) :=
  ((volume : Measure V).toSphere univ)⁻¹ • (volume : Measure V).toSphere
set_option maxHeartbeats 1600000 in
def geod {d : ℕ} (η w : E d) (x : ℝ) : E d := Real.cos x • η + Real.sin x • w
set_option maxHeartbeats 1600000 in
theorem omega_eq_omegaOf (d : ℕ) : omega d = omegaOf (E d) := rfl
section omegaOf
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
set_option maxHeartbeats 1600000 in
instance omegaOf_isFiniteMeasure : IsFiniteMeasure (omegaOf V) := by
  unfold omegaOf
  infer_instance
set_option maxHeartbeats 1600000 in
theorem lintegral_omegaOf (f : sphere (0 : V) 1 → ℝ≥0∞) :
    ∫⁻ u, f u ∂(omegaOf V) =
      ((volume : Measure V).toSphere univ)⁻¹ * ∫⁻ u, f u ∂((volume : Measure V).toSphere) := by
  unfold omegaOf
  rw [lintegral_smul_measure, smul_eq_mul]
end omegaOf
set_option maxHeartbeats 1600000 in
theorem lintegral_eq_lintegral_toSphere {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [Nontrivial W] {h : W → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ y, h y = ∫⁻ u, (∫⁻ r in Ioi (0 : ℝ),
      h (r • (u : W)) * ENNReal.ofReal (r ^ (Module.finrank ℝ W - 1)))
        ∂((volume : Measure W).toSphere) := by
  have hmp := (volume : Measure W).measurePreserving_homeomorphUnitSphereProd
  have hm : Measurable fun p : sphere (0 : W) 1 × Ioi (0 : ℝ) => h (p.2.1 • (p.1 : W)) :=
    hh.comp (by fun_prop)
  calc ∫⁻ y, h y = ∫⁻ x : ({(0 : W)}ᶜ : Set W), h x ∂((volume : Measure W).comap (↑)) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ p, h (p.2.1 • (p.1 : W)) ∂((volume : Measure W).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ W - 1))) := by
        rw [← hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
        refine lintegral_congr fun x => ?_
        have hx : (x : W) ≠ 0 := x.2
        simp [smul_smul, norm_ne_zero_iff.2 hx]
    _ = ∫⁻ u, ∫⁻ r, h (r.1 • (u : W)) ∂(Measure.volumeIoiPow (Module.finrank ℝ W - 1))
          ∂((volume : Measure W).toSphere) := lintegral_prod _ hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun u => ?_
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
          (g := fun r : Ioi (0 : ℝ) => h (r.1 • (u : W))) (hh.comp (by fun_prop)),
          ← lintegral_subtype_comap measurableSet_Ioi]
        refine lintegral_congr fun r => ?_
        simp only [Pi.mul_apply]
        exact mul_comm _ _
set_option maxHeartbeats 1600000 in
def splitEquiv {d : ℕ} (η : E d) (hη : η ≠ 0) : (ℝ × (ℝ ∙ η)ᗮ) ≃L[ℝ] E d :=
  (((LinearEquiv.toSpanNonzeroSingleton ℝ (E d) η hη).prodCongr
    (LinearEquiv.refl ℝ (ℝ ∙ η)ᗮ)).trans
    (Submodule.prodEquivOfIsCompl (ℝ ∙ η) (ℝ ∙ η)ᗮ
      (Submodule.isCompl_orthogonal (ℝ ∙ η)))).toContinuousLinearEquiv
set_option maxHeartbeats 1600000 in
@[simp]
theorem splitEquiv_apply {d : ℕ} (η : E d) (hη : η ≠ 0) (t : ℝ) (y : (ℝ ∙ η)ᗮ) :
    splitEquiv η hη (t, y) = t • η + (y : E d) := by
  simp only [splitEquiv, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, Submodule.coe_prodEquivOfIsCompl',
    LinearEquiv.toSpanNonzeroSingleton_apply]
set_option maxHeartbeats 1600000 in
theorem exists_map_splitEquiv_eq_smul {d : ℕ} (η : E d) (hη : η ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ)).map (splitEquiv η hη) =
        c • (volume : Measure (E d)) := by
  set μ' := ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ)).map (splitEquiv η hη)
  have : μ'.IsAddHaarMeasure := (splitEquiv η hη).isAddHaarMeasure_map _
  have h := Measure.isAddLeftInvariant_eq_smul μ' (volume : Measure (E d))
  refine ⟨(Measure.addHaarScalarFactor μ' volume : ℝ≥0∞), ?_, ENNReal.coe_ne_top, ?_⟩
  · exact ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ' _).ne'
  · conv_lhs => rw [h]
    ext s _
    simp
set_option maxHeartbeats 1600000 in
theorem lintegral_halfplane_polar (n : ℕ) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t, ∫⁻ r in Ioi (0 : ℝ), G (t, r) * ENNReal.ofReal (r ^ n) =
      ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) π,
        G (ρ * Real.cos θ, ρ * Real.sin θ) * ENNReal.ofReal (ρ ^ (n + 1) * Real.sin θ ^ n) := by
  set f : ℝ × ℝ → ℝ≥0∞ :=
    {q : ℝ × ℝ | 0 < q.2}.indicator (fun q => G q * ENNReal.ofReal (q.2 ^ n)) with hf
  have hfm : Measurable f :=
    (hG.mul (by fun_prop)).indicator (measurableSet_lt measurable_const measurable_snd)
  set K : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioo (0 : ℝ) π with hK
  set k : ℝ × ℝ → ℝ≥0∞ := K.indicator (fun p => G (p.1 * Real.cos p.2, p.1 * Real.sin p.2) *
    ENNReal.ofReal (p.1 ^ (n + 1) * Real.sin p.2 ^ n)) with hk
  have hkm : Measurable k :=
    (hG.comp (by fun_prop)).mul (by fun_prop) |>.indicator (measurable_snd measurableSet_Ioo)
  have key : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • f (polarCoord.symm p) = k p := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    simp only [mem_Ioi] at hρ
    simp only [mem_Ioo] at hθ
    simp only [polarCoord_symm_apply, hf, hk, hK, smul_eq_mul, indicator, mem_ofPred_eq,
      mem_preimage, mem_Ioo]
    rcases le_or_gt θ 0 with hθ0 | hθ0
    · have hs : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ0 hθ.1.le
      have h1 : ¬ 0 < ρ * Real.sin θ := not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hρ.le hs)
      have h2 : ¬ (0 < θ ∧ θ < π) := fun h => absurd h.1 (not_lt.2 hθ0)
      simp [h1, h2]
    · have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ.2
      have h1 : 0 < ρ * Real.sin θ := mul_pos hρ hs
      simp only [h1, hθ0, hθ.2, and_self, ↓reduceIte]
      rw [← mul_assoc, mul_comm (ENNReal.ofReal ρ), mul_assoc, ← ENNReal.ofReal_mul hρ.le]
      congr 2
      ring
  calc ∫⁻ t, ∫⁻ r in Ioi (0 : ℝ), G (t, r) * ENNReal.ofReal (r ^ n)
      = ∫⁻ t, ∫⁻ r, f (t, r) := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_indicator measurableSet_Ioi]
        rfl
    _ = ∫⁻ q, f q := by rw [Measure.volume_eq_prod, lintegral_prod _ hfm.aemeasurable]
    _ = ∫⁻ p in polarCoord.target, k p := by
        rw [← lintegral_comp_polarCoord_symm f]
        exact setLIntegral_congr_fun polarCoord.open_target.measurableSet key
    _ = ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, k (ρ, θ) := by
        rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ hkm.aemeasurable]
    _ = _ := by
        refine lintegral_congr fun ρ => ?_
        have h1 : ∀ θ, k (ρ, θ) = (Ioo (0 : ℝ) π).indicator (fun θ =>
            G (ρ * Real.cos θ, ρ * Real.sin θ) * ENNReal.ofReal (ρ ^ (n + 1) * Real.sin θ ^ n))
            θ := fun θ => rfl
        simp_rw [h1]
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.2 (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)]
section geod
variable {d : ℕ}
set_option maxHeartbeats 1600000 in
theorem inner_geod_left {η w : E d} (hη : ‖η‖ = 1) (hw : ⟪η, w⟫ = 0) (x : ℝ) :
    ⟪geod η w x, η⟫ = Real.cos x := by
  simp only [geod, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hη,
    real_inner_comm η w, hw]
  ring
set_option maxHeartbeats 1600000 in
theorem inner_geod_geod {η w : E d} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) (x y : ℝ) :
    ⟪geod η w x, geod η w y⟫ = Real.cos (x - y) := by
  simp only [geod, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hη, hw, hηw, real_inner_comm η w, Real.cos_sub]
  ring
set_option maxHeartbeats 1600000 in
theorem norm_geod {η w : E d} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) (x : ℝ) :
    ‖geod η w x‖ = 1 := by
  have h := inner_geod_geod hη hw hηw x x
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (geod η w x)]
set_option maxHeartbeats 1600000 in
theorem angle_geod_left {η w : E d} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) {x : ℝ}
    (hx0 : 0 ≤ x) (hxπ : x ≤ π) : angle (geod η w x) η = x := by
  rw [angle, inner_geod_left hη hηw, norm_geod hη hw hηw, hη, one_mul, div_one,
    Real.arccos_cos hx0 hxπ]
set_option maxHeartbeats 1600000 in
theorem angle_geod_geod {η w : E d} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxπ : x ≤ π) (hy0 : 0 ≤ y) (hyπ : y ≤ π) :
    angle (geod η w x) (geod η w y) = |x - y| := by
  have hc : Real.cos (x - y) = Real.cos |x - y| := (Real.cos_abs (x - y)).symm
  have hle : |x - y| ≤ π := by rw [abs_le]; constructor <;> linarith
  have h1 := inner_geod_geod hη hw hηw x y
  have h2 := norm_geod hη hw hηw x
  have h3 := norm_geod hη hw hηw y
  unfold angle
  rw [h1, h2, h3, one_mul, div_one, hc, Real.arccos_cos (abs_nonneg _) hle]
set_option maxHeartbeats 1600000 in
theorem inner_orthogonal_singleton {η : E d} (w : (ℝ ∙ η)ᗮ) : ⟪η, (w : E d)⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
set_option maxHeartbeats 1600000 in
theorem norm_geod_of_mem_sphere {η : E d} (hη : ‖η‖ = 1) (w : sphere (0 : (ℝ ∙ η)ᗮ) 1) (x : ℝ) :
    ‖geod η (w : E d) x‖ = 1 :=
  norm_geod hη (by rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere w)
    (inner_orthogonal_singleton (w : (ℝ ∙ η)ᗮ)) x
set_option maxHeartbeats 1600000 in
def geodPolar {d : ℕ} (η : E d) (hη : ‖η‖ = 1) :
    sphere (0 : (ℝ ∙ η)ᗮ) 1 × ℝ → sphere (0 : E d) 1 :=
  fun p => ⟨geod η (p.1 : E d) p.2, by
    rw [mem_sphere_zero_iff_norm]; exact norm_geod_of_mem_sphere hη p.1 p.2⟩
set_option maxHeartbeats 1600000 in
@[simp]
theorem coe_geodPolar {η : E d} (hη : ‖η‖ = 1) (p : sphere (0 : (ℝ ∙ η)ᗮ) 1 × ℝ) :
    ((geodPolar η hη p : sphere (0 : E d) 1) : E d) = geod η (p.1 : E d) p.2 := rfl
set_option maxHeartbeats 1600000 in
theorem continuous_geodPolar {η : E d} (hη : ‖η‖ = 1) : Continuous (geodPolar η hη) := by
  refine Continuous.subtype_mk ?_ _
  show Continuous fun p : sphere (0 : (ℝ ∙ η)ᗮ) 1 × ℝ => geod η ((p.1 : (ℝ ∙ η)ᗮ) : E d) p.2
  unfold geod
  fun_prop
set_option maxHeartbeats 1600000 in
theorem measurable_geodPolar {η : E d} (hη : ‖η‖ = 1) : Measurable (geodPolar η hη) :=
  (continuous_geodPolar hη).measurable
end geod
set_option maxHeartbeats 1600000 in
def angleLaw (d : ℕ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioo 0 π)).withDensity fun x =>
    ENNReal.ofReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2))
set_option maxHeartbeats 1600000 in
private lemma aux_gp_lintegral_Ioo {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  exact (ae_restrict_iff' measurableSet_Ioo).2
    (Filter.Eventually.of_forall fun x hx => h0 x (Ioo_subset_Icc_self hx))
set_option maxHeartbeats 1600000 in
private lemma aux_gp_lintegral_sin_pow (d : ℕ) :
    ∫⁻ x in Ioo (0 : ℝ) π, ENNReal.ofReal (Real.sin x ^ (d - 2)) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..π, Real.sin x ^ (d - 2)) :=
  aux_gp_lintegral_Ioo Real.pi_pos.le (Real.continuous_sin.pow _)
    fun _ hx => pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2) _
set_option maxHeartbeats 1600000 in
theorem angleLaw_univ (d : ℕ) : angleLaw d univ = 1 := by
  have hI := integral_sin_pow_pos d
  rw [angleLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    aux_gp_lintegral_Ioo Real.pi_pos.le (f := fun x => Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π,
      Real.sin t ^ (d - 2)) ((Real.continuous_sin.pow _).div_const _) fun x hx =>
      div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2) _) hI.le,
    intervalIntegral.integral_div, div_self hI.ne', ENNReal.ofReal_one]
set_option maxHeartbeats 1600000 in
instance angleLaw_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (angleLaw d) :=
  ⟨angleLaw_univ d⟩
set_option maxHeartbeats 1600000 in
theorem lintegral_angleLaw (d : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(angleLaw d) = ∫⁻ x in Ioo (0 : ℝ) π,
      f x * ENNReal.ofReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) := by
  unfold angleLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  simp only [Pi.mul_apply, mul_comm]
set_option maxHeartbeats 1600000 in
private def aux_gp_proj {d : ℕ} (η : E d) (hη : ‖η‖ = 1) (x : E d) : sphere (0 : E d) 1 :=
  ⟨if x = 0 then η else ‖x‖⁻¹ • x, by
    split_ifs with hx
    · rwa [mem_sphere_zero_iff_norm]
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩
set_option maxHeartbeats 1600000 in
private lemma aux_gp_measurable_proj {d : ℕ} {η : E d} (hη : ‖η‖ = 1) :
    Measurable (aux_gp_proj η hη) :=
  Measurable.subtype_mk
    (Measurable.ite (measurableSet_singleton (0 : E d)) measurable_const (by fun_prop))
set_option maxHeartbeats 1600000 in
private lemma aux_gp_proj_smul {d : ℕ} {η : E d} (hη : ‖η‖ = 1) {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : E d) 1) : aux_gp_proj η hη (r • (u : E d)) = u := by
  have hu : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  have hne : r • (u : E d) ≠ 0 := smul_ne_zero hr.ne' (by rintro h; simp [h] at hu)
  apply Subtype.ext
  simp only [aux_gp_proj, hne, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu,
    mul_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
set_option maxHeartbeats 1600000 in
private def aux_gp_g {d : ℕ} (η : E d) (hη : ‖η‖ = 1) (F : sphere (0 : E d) 1 → ℝ≥0∞)
    (x : E d) : ℝ≥0∞ :=
  (Ioo (0 : ℝ) 1).indicator 1 ‖x‖ * F (aux_gp_proj η hη x)
set_option maxHeartbeats 1600000 in
private lemma aux_gp_measurable_g {d : ℕ} {η : E d} (hη : ‖η‖ = 1)
    {F : sphere (0 : E d) 1 → ℝ≥0∞} (hF : Measurable F) : Measurable (aux_gp_g η hη F) :=
  ((measurable_one.indicator measurableSet_Ioo).comp measurable_norm).mul
    (hF.comp (aux_gp_measurable_proj hη))
set_option maxHeartbeats 1600000 in
private lemma aux_gp_g_smul {d : ℕ} {η : E d} (hη : ‖η‖ = 1) (F : sphere (0 : E d) 1 → ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) (u : sphere (0 : E d) 1) :
    aux_gp_g η hη F (r • (u : E d)) = (Ioo (0 : ℝ) 1).indicator 1 r * F u := by
  rw [aux_gp_g, aux_gp_proj_smul hη hr, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    norm_eq_of_mem_sphere u, mul_one]
set_option maxHeartbeats 1600000 in
private lemma aux_gp_J (d : ℕ) :
    (∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1))) ≠ 0 ∧
    (∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1))) ≠ ⊤ := by
  have h1 : ∀ r : ℝ, (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1)) =
      (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ (d - 1))) r := by
    intro r
    by_cases hr : r ∈ Ioo (0 : ℝ) 1 <;> simp [hr]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 Ioo_subset_Ioi_self,
    aux_gp_lintegral_Ioo zero_le_one (continuous_pow _) fun x hx => pow_nonneg hx.1 _,
    integral_pow]
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  positivity
set_option maxHeartbeats 1600000 in
private lemma aux_gp_core {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) (hη0 : η ≠ 0)
    {c : ℝ≥0∞} (hc : ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ)).map
      (splitEquiv η hη0) = c • (volume : Measure (E d)))
    {F : sphere (0 : E d) 1 → ℝ≥0∞} (hF : Measurable F) :
    c * ∫⁻ u, F u ∂((volume : Measure (E d)).toSphere) =
      ∫⁻ w, (∫⁻ θ in Ioo (0 : ℝ) π, F (geodPolar η hη (w, θ)) *
        ENNReal.ofReal (Real.sin θ ^ (d - 2))) ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
  have hfr : Module.finrank ℝ (ℝ ∙ η)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton hη0
  have : Nontrivial (ℝ ∙ η)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial (E d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set g := aux_gp_g η hη F with hgdef
  have hg : Measurable g := aux_gp_measurable_g hη hF
  set J := ∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1))
    with hJdef
  obtain ⟨hJ0, hJtop⟩ := aux_gp_J d
  have hind : Measurable fun r : ℝ =>
      (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1)) :=
    (measurable_one.indicator measurableSet_Ioo).mul (by fun_prop)
  set Φ : sphere (0 : (ℝ ∙ η)ᗮ) 1 → ℝ≥0∞ := fun w => ∫⁻ θ in Ioo (0 : ℝ) π,
    F (geodPolar η hη (w, θ)) * ENNReal.ofReal (Real.sin θ ^ (d - 2)) with hΦdef
  have hFθ : Measurable fun p : sphere (0 : (ℝ ∙ η)ᗮ) 1 × ℝ =>
      F (geodPolar η hη p) * ENNReal.ofReal (Real.sin p.2 ^ (d - 2)) :=
    (hF.comp (measurable_geodPolar hη)).mul
      (((Real.continuous_sin.pow (d - 2)).measurable.comp measurable_snd).ennreal_ofReal)
  have hΦ : Measurable Φ := hFθ.lintegral_prod_right'
  have hb : ∫⁻ x, g x = (∫⁻ u, F u ∂((volume : Measure (E d)).toSphere)) * J := by
    rw [lintegral_eq_lintegral_toSphere hg, finrank_euclideanSpace_fin,
      ← lintegral_mul_const _ hF]
    refine lintegral_congr fun u => ?_
    rw [hJdef, ← lintegral_const_mul _ hind]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [hgdef, aux_gp_g_smul hη F hr u]
    ring
  have hswap := (Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioi 0))
    (f := fun q : (ℝ × sphere (0 : (ℝ ∙ η)ᗮ) 1) × ℝ =>
      g (q.1.1 • η + q.2 • ((q.1.2 : (ℝ ∙ η)ᗮ) : E d)) * ENNReal.ofReal (q.2 ^ (d - 2)))
    ((hg.comp (by fun_prop)).mul (by fun_prop))).aemeasurable
    (μ := (volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ).toSphere)
  have hc' : c * ∫⁻ x, g x = J * ∫⁻ w, Φ w ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
    calc c * ∫⁻ x, g x = ∫⁻ x, g x ∂(c • (volume : Measure (E d))) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = ∫⁻ p, g (splitEquiv η hη0 p) ∂((volume : Measure ℝ).prod
            (volume : Measure (ℝ ∙ η)ᗮ)) := by
          rw [← hc, lintegral_map hg (splitEquiv η hη0).continuous.measurable]
      _ = ∫⁻ t : ℝ, ∫⁻ y : (ℝ ∙ η)ᗮ, g (t • η + (y : E d)) := by
          rw [lintegral_prod (fun p => g (splitEquiv η hη0 p))
            (hg.comp (splitEquiv η hη0).continuous.measurable).aemeasurable]
          simp only [splitEquiv_apply]
      _ = ∫⁻ t : ℝ, ∫⁻ w, (∫⁻ r in Ioi (0 : ℝ), g (t • η + r • ((w : (ℝ ∙ η)ᗮ) : E d)) *
            ENNReal.ofReal (r ^ (d - 2))) ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
          refine lintegral_congr fun t => ?_
          rw [lintegral_eq_lintegral_toSphere (h := fun y : (ℝ ∙ η)ᗮ => g (t • η + (y : E d)))
            (hg.comp (by fun_prop)), hfr, Nat.sub_sub]
          simp only [Submodule.coe_smul]
      _ = ∫⁻ w, (∫⁻ t : ℝ, ∫⁻ r in Ioi (0 : ℝ), g (t • η + r • ((w : (ℝ ∙ η)ᗮ) : E d)) *
            ENNReal.ofReal (r ^ (d - 2))) ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
          refine lintegral_lintegral_swap ?_
          exact hswap
      _ = ∫⁻ w, (∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) π,
            g ((ρ * Real.cos θ) • η + (ρ * Real.sin θ) • ((w : (ℝ ∙ η)ᗮ) : E d)) *
            ENNReal.ofReal (ρ ^ (d - 2 + 1) * Real.sin θ ^ (d - 2)))
            ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
          refine lintegral_congr fun w => ?_
          exact lintegral_halfplane_polar (d - 2)
            (G := fun q => g (q.1 • η + q.2 • ((w : (ℝ ∙ η)ᗮ) : E d))) (hg.comp (by fun_prop))
      _ = ∫⁻ w, J * Φ w ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
          refine lintegral_congr fun w => ?_
          rw [hJdef, ← lintegral_mul_const _ hind]
          refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
          have hθm : Measurable fun θ : ℝ =>
              F (geodPolar η hη (w, θ)) * ENNReal.ofReal (Real.sin θ ^ (d - 2)) :=
            hFθ.comp measurable_prodMk_left
          rw [hΦdef]
          beta_reduce
          rw [← lintegral_const_mul _ hθm]
          refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
          have harg : (ρ * Real.cos θ) • η + (ρ * Real.sin θ) • ((w : (ℝ ∙ η)ᗮ) : E d) =
              ρ • ((geodPolar η hη (w, θ) : sphere (0 : E d) 1) : E d) := by
            rw [coe_geodPolar, geod, smul_add, smul_smul, smul_smul]
          rw [harg, hgdef, aux_gp_g_smul hη F hρ, show d - 2 + 1 = d - 1 by omega,
            ENNReal.ofReal_mul (pow_nonneg (le_of_lt hρ) _)]
          ring
      _ = J * ∫⁻ w, Φ w ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := lintegral_const_mul _ hΦ
  have h := hc'
  rw [hb, ← mul_assoc, mul_comm J] at h
  exact (ENNReal.mul_left_inj hJ0 hJtop).1 h
set_option maxHeartbeats 1600000 in
theorem lintegral_omega_eq_geodPolar {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1)
    {F : sphere (0 : E d) 1 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂(omega d) =
      ∫⁻ w, (∫⁻ x in Ioo (0 : ℝ) π, F (geodPolar η hη (w, x)) *
        ENNReal.ofReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)))
        ∂(omegaOf (ℝ ∙ η)ᗮ) := by
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  obtain ⟨c, hc0, hctop, hc⟩ := exists_map_splitEquiv_eq_smul η hη0
  have hfr : Module.finrank ℝ (ℝ ∙ η)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton hη0
  have : Nontrivial (ℝ ∙ η)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial (E d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hI : 0 < ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) := integral_sin_pow_pos d
  have hi0 : ENNReal.ofReal (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hI).ne'
  have hitop : ENNReal.ofReal (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have h1 := aux_gp_core hd hη hη0 hc hF
  have h2 := aux_gp_core hd hη hη0 hc (F := fun _ => 1) measurable_const
  simp only [one_mul, lintegral_one, aux_gp_lintegral_sin_pow, lintegral_const] at h2
  have hinner : ∀ w : sphere (0 : (ℝ ∙ η)ᗮ) 1, ∫⁻ x in Ioo (0 : ℝ) π, F (geodPolar η hη (w, x)) *
      ENNReal.ofReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) =
      (∫⁻ x in Ioo (0 : ℝ) π, F (geodPolar η hη (w, x)) * ENNReal.ofReal (Real.sin x ^ (d - 2))) *
        (ENNReal.ofReal (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)))⁻¹ := by
    intro w
    rw [← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hi0)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_div_of_pos hI, div_eq_mul_inv, mul_assoc]
  simp_rw [hinner]
  rw [omega_eq_omegaOf, lintegral_omegaOf, lintegral_omegaOf,
    lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hi0), ← h1]
  set a := (volume : Measure (E d)).toSphere univ
  set b := (volume : Measure (ℝ ∙ η)ᗮ).toSphere univ
  set i := ENNReal.ofReal (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2))
  have hb0 : b ≠ 0 := fun h => (volume : Measure (ℝ ∙ η)ᗮ).toSphere_ne_zero
    (Measure.measure_univ_eq_zero.1 h)
  have hbtop : b ≠ ⊤ := measure_ne_top _ _
  have key : b⁻¹ * c * i⁻¹ = a⁻¹ := by
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [show b⁻¹ * c * i⁻¹ * a = b⁻¹ * i⁻¹ * (c * a) by ring, h2,
      show b⁻¹ * i⁻¹ * (i * b) = (b⁻¹ * b) * (i⁻¹ * i) by ring,
      ENNReal.inv_mul_cancel hb0 hbtop, ENNReal.inv_mul_cancel hi0 hitop, one_mul]
  rw [← key]
  ring
set_option maxHeartbeats 1600000 in
theorem omega_eq_map_geodPolar {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) :
    omega d = ((omegaOf (ℝ ∙ η)ᗮ).prod (angleLaw d)).map (geodPolar η hη) := by
  ext A hA
  rw [Measure.map_apply (measurable_geodPolar hη) hA, ← lintegral_indicator_one hA,
    lintegral_omega_eq_geodPolar hd hη (measurable_one.indicator hA),
    ← lintegral_indicator_one (hA.preimage (measurable_geodPolar hη)),
    lintegral_prod _
      ((measurable_one.indicator (hA.preimage (measurable_geodPolar hη))).aemeasurable)]
  refine lintegral_congr fun w => ?_
  rw [lintegral_angleLaw d]
  · rfl
  · exact (measurable_one.indicator hA).comp
      ((measurable_geodPolar hη).comp (measurable_const.prodMk measurable_id))
set_option maxHeartbeats 1600000 in
theorem integrable_comp_geodPolar {d : ℕ} {η : E d} (hη : ‖η‖ = 1) {F : sphere (0 : E d) 1 → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ u, |F u| ≤ M) :
    Integrable (fun p => F (geodPolar η hη p)) ((omegaOf (ℝ ∙ η)ᗮ).prod (angleLaw d)) :=
  Integrable.of_bound (hF.comp (measurable_geodPolar hη)).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hM _)
set_option maxHeartbeats 1600000 in
private lemma aux_gp_integral_angleLaw (d : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(angleLaw d) =
      (∫ x in (0 : ℝ)..π, f x * Real.sin x ^ (d - 2)) /
        ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) := by
  have hI := integral_sin_pow_pos d
  have hρ : Measurable fun x => Real.toNNReal
      (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) :=
    (((Real.continuous_sin.pow (d - 2)).div_const _).measurable).real_toNNReal
  have h : angleLaw d = ((volume : Measure ℝ).restrict (Ioo 0 π)).withDensity fun x =>
      ((Real.toNNReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) : NNReal) :
        ℝ≥0∞) := rfl
  rw [h, integral_withDensity_eq_integral_smul hρ]
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun x =>
    f x * Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) fun x hx => by
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _
        (div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le) _) hI.le)]
      ring]
  rw [integral_div, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
set_option maxHeartbeats 1600000 in
theorem integral_geodPolar {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1)
    {F : sphere (0 : E d) 1 → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ u, |F u| ≤ M) :
    ∫ u, F u ∂(omega d) =
      ∫ w, (∫ x in (0 : ℝ)..π, F (geodPolar η hη (w, x)) * Real.sin x ^ (d - 2)) /
        (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) ∂(omegaOf (ℝ ∙ η)ᗮ) := by
  rw [omega_eq_map_geodPolar hd hη, integral_map (measurable_geodPolar hη).aemeasurable
    hF.aestronglyMeasurable, integral_prod _ (integrable_comp_geodPolar hη hF hM)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => aux_gp_integral_angleLaw d _)
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal Pointwise
noncomputable section
namespace WallCore
variable {d : ℕ}
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal
noncomputable section
namespace WallCore
variable {d : ℕ}
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real
noncomputable section
namespace WallCore
section FWproof
variable {d : ℕ}
end FWproof
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal
noncomputable section
namespace WallCore
variable {d : ℕ}
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal
noncomputable section
namespace WallCore
variable {d : ℕ}
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal
noncomputable section
namespace WallCore
variable {d : ℕ}
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real
noncomputable section
namespace WallCore
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real
noncomputable section
namespace WallCore
set_option maxHeartbeats 1600000 in
def fcap (d : ℕ) (x : ℝ) : ℝ := K d * cscCap x ^ d - 2
set_option maxHeartbeats 1600000 in
def gcap (d : ℕ) (x p : ℝ) : ℝ := K d * (min (secCap p) (cscCap x) ^ d - hRad p ^ d)
set_option maxHeartbeats 1600000 in
def Psi1 (d : ℕ) (x₁ : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..x₁, gcap d x (π / 2 - x₁ + x) * Real.sin x ^ (d - 2)) +
    ∫ x in x₁..(π / 2), fcap d x * Real.sin x ^ (d - 2)
set_option maxHeartbeats 1600000 in
private lemma aux_ray_gcap_diag {d : ℕ} {x : ℝ} (hx : x ≤ π / 2) : gcap d x x = 0 := by
  unfold gcap hRad wRad secCap
  rcases hx.lt_or_eq with hlt | rfl
  · simp only [hlt, ite_true]
    rw [show (2 : ℝ) / 2 = 1 by norm_num, sub_self, mul_zero]
  · have hcsc : cscCap (π / 2) = 1 := by
      unfold cscCap
      rw [Real.sin_pi_div_two]
      simp only [one_ne_zero, ite_false, div_one]
      exact min_eq_left (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    simp only [lt_irrefl, ite_false, hcsc]
    rw [min_eq_right (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num), sub_self,
      mul_zero]
set_option maxHeartbeats 1600000 in
theorem Psi1_half_pi (d : ℕ) : Psi1 d (π / 2) = 0 := by
  unfold Psi1
  rw [intervalIntegral.integral_same, add_zero]
  have h : EqOn (fun x => gcap d x (π / 2 - π / 2 + x) * Real.sin x ^ (d - 2)) (fun _ => 0)
      (uIcc 0 (π / 2)) := by
    intro x hx
    rw [uIcc_of_le (by positivity)] at hx
    simp only [sub_self, zero_add]
    rw [aux_ray_gcap_diag hx.2, zero_mul]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]
section Ray
variable {d : ℕ}
set_option maxHeartbeats 1600000 in
def capIntegrand (d : ℕ) (c : E d) (Q : Finset (E d)) (u : sphere (0 : E d) 1) : ℝ :=
  if 0 < maxCos (dirs c Q) (u : E d) then K d * routeRad c Q (u : E d) ^ d - 2 else 0
set_option maxHeartbeats 1600000 in
theorem Mcap_eq_integral_capIntegrand (c : E d) (Q : Finset (E d)) :
    Mcap d c Q = ∫ u, capIntegrand d c Q u ∂(omega d) := by
  unfold Mcap
  rw [← integral_indicator (measurableSet_served _)]
  rfl
set_option maxHeartbeats 1600000 in
theorem measurable_capIntegrand (c : E d) (Q : Finset (E d)) :
    Measurable (capIntegrand d c Q) :=
  Measurable.ite (measurableSet_served _)
    ((measurable_const.mul ((measurable_routeRad c Q).pow_const d)).sub measurable_const)
    measurable_const
set_option maxHeartbeats 1600000 in
theorem abs_capIntegrand_le (c : E d) (Q : Finset (E d)) (u : sphere (0 : E d) 1) :
    |capIntegrand d c Q u| ≤ K d * Real.sqrt 2 ^ d + 2 := by
  have hK := K_pos d
  have h0 := routeRad_nonneg c Q (u : E d)
  have hp : routeRad c Q (u : E d) ^ d ≤ Real.sqrt 2 ^ d :=
    pow_le_pow_left₀ h0 (routeRad_le_sqrt_two c Q u) d
  have hp0 : 0 ≤ routeRad c Q (u : E d) ^ d := pow_nonneg h0 d
  have hs : 0 ≤ K d * Real.sqrt 2 ^ d := mul_nonneg hK.le (pow_nonneg (Real.sqrt_nonneg 2) d)
  unfold capIntegrand
  split_ifs
  · rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hK.le hp0]
    · nlinarith [mul_le_mul_of_nonneg_left hp hK.le]
  · rw [abs_zero]; linarith
set_option maxHeartbeats 1600000 in
theorem alphaE_insert (η : E d) (Ecode : Finset (E d)) (u : E d) :
    alphaE (insert η Ecode) u = min (angle u η) (alphaE Ecode u) := by
  unfold alphaE
  by_cases h : Ecode.Nonempty
  · simp only [Finset.insert_nonempty, dite_true, h]
    rw [Finset.inf'_insert (H := h)]
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [insert_empty_eq, Finset.singleton_nonempty, dite_true, Finset.inf'_singleton,
      Finset.not_nonempty_empty, dite_false]
    exact (min_eq_left (angle_le_pi _ _)).symm
set_option maxHeartbeats 1600000 in
theorem maxCos_insert_pos_iff (η : E d) (Ecode : Finset (E d)) (u : E d) :
    0 < maxCos (insert η Ecode) u ↔ 0 < ⟪u, η⟫ ∨ 0 < maxCos Ecode u := by
  unfold maxCos
  by_cases h : Ecode.Nonempty
  · simp only [Finset.insert_nonempty, dite_true, h]
    rw [Finset.sup'_insert (H := h)]
    exact lt_sup_iff
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [insert_empty_eq, Finset.singleton_nonempty, dite_true, Finset.sup'_singleton,
      Finset.not_nonempty_empty, dite_false]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · norm_num at h
set_option maxHeartbeats 1600000 in
theorem half_pi_le_alphaE_iff (Ecode : Finset (E d)) (u : E d) :
    π / 2 ≤ alphaE Ecode u ↔ maxCos Ecode u ≤ 0 := by
  unfold maxCos alphaE
  split_ifs with hne
  · rw [Finset.sup'_le_iff, Finset.le_inf'_iff]
    exact forall₂_congr fun η _ => inner_nonpos_iff_pi_div_two_le_angle.symm
  · constructor
    · intro _; norm_num
    · intro _; linarith [Real.pi_pos]
set_option maxHeartbeats 1600000 in
private lemma aux_ray_angle_dir (u c b : E d) : angle u (dir c b) = angle u (b - c) := by
  by_cases h : b = c
  · subst h
    simp [dir]
  · exact angle_smul_right_of_pos u (b - c) (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 h)))
set_option maxHeartbeats 1600000 in
private lemma aux_ray_min_min_of_le {t W s : ℝ} (h : s ≤ t) : min (min t W) s = min W s := by
  rw [min_comm t W, min_assoc, min_eq_right h]
set_option maxHeartbeats 1600000 in
theorem wallRad_insert_far {c f : E d} (hf : 2 * Real.sqrt 2 ≤ dist f c) (Q : Finset (E d))
    (u : E d) :
    min (wallRad c (insert f Q) u) (Real.sqrt 2) = min (wallRad c Q u) (Real.sqrt 2) := by
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hterm : Real.sqrt 2 ≤ (if 0 < Real.cos (angle u (f - c)) then
      dist f c / 2 / Real.cos (angle u (f - c)) else Real.sqrt 2) := by
    split_ifs with hcos
    · rw [le_div_iff₀ hcos]
      nlinarith [Real.cos_le_one (angle u (f - c))]
    · exact le_rfl
  unfold wallRad
  by_cases hQ : Q.Nonempty
  · simp only [Finset.insert_nonempty, hQ, dite_true]
    rw [Finset.inf'_insert (H := hQ)]
    exact aux_ray_min_min_of_le hterm
  · rw [Finset.not_nonempty_iff_eq_empty] at hQ
    subst hQ
    simp only [insert_empty_eq, Finset.singleton_nonempty, dite_true, Finset.inf'_singleton,
      Finset.not_nonempty_empty, dite_false, min_self]
    exact min_eq_right hterm
set_option maxHeartbeats 1600000 in
theorem wallRad_eq_sqrt_two_of_half_pi_le (c : E d) (Q : Finset (E d)) {u : E d}
    (h : π / 2 ≤ alphaE (dirs c Q) u) : wallRad c Q u = Real.sqrt 2 := by
  unfold wallRad
  split_ifs with hQ
  · refine le_antisymm ?_ (Finset.le_inf' _ _ fun b hb => ?_)
    · obtain ⟨b, hb⟩ := hQ
      refine (Finset.inf'_le _ hb).trans ?_
      split_ifs with hcos
      · exfalso
        have hle : alphaE (dirs c Q) u ≤ angle u (dir c b) := by
          have hne : (dirs c Q).Nonempty := Finset.image_nonempty.2 ⟨b, hb⟩
          simp only [alphaE, hne, dite_true]
          exact Finset.inf'_le _ (Finset.mem_image_of_mem _ hb)
        rw [aux_ray_angle_dir] at hle
        have := Real.cos_nonpos_of_pi_div_two_le_of_le (h.trans hle)
          (by linarith [angle_le_pi u (b - c), Real.pi_pos])
        linarith
      · exact le_rfl
    · split_ifs
      · exfalso
        rename_i hcos
        have hle : alphaE (dirs c Q) u ≤ angle u (dir c b) := by
          simp only [alphaE, hQ.image (dir c), dite_true]
          exact Finset.inf'_le _ (Finset.mem_image_of_mem _ hb)
        rw [aux_ray_angle_dir] at hle
        have := Real.cos_nonpos_of_pi_div_two_le_of_le (h.trans hle)
          (by linarith [angle_le_pi u (b - c), Real.pi_pos])
        linarith
      · exact le_rfl
  · rfl
set_option maxHeartbeats 1600000 in
private lemma aux_ray_secCap_le_sqrt_two (p : ℝ) : secCap p ≤ Real.sqrt 2 := by
  unfold secCap
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl
set_option maxHeartbeats 1600000 in
theorem secCap_le_wallRad (c : E d) (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c) (u : E d) :
    secCap (alphaE (dirs c Q) u) ≤ wallRad c Q u := by
  unfold wallRad
  split_ifs with hne
  · refine Finset.le_inf' _ _ fun b hb => ?_
    split_ifs with hcos
    · set θ := angle u (b - c) with hθ
      have hle : alphaE (dirs c Q) u ≤ θ := by
        simp only [alphaE, hne.image (dir c), dite_true]
        rw [hθ, ← aux_ray_angle_dir]
        exact Finset.inf'_le _ (Finset.mem_image_of_mem _ hb)
      have hθπ : θ ≤ π := angle_le_pi _ _
      have hθ2 : θ < π / 2 := by
        by_contra hc
        push Not at hc
        have := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith [Real.pi_pos])
        linarith
      have hα0 := alphaE_nonneg (dirs c Q) u
      have hαlt : alphaE (dirs c Q) u < π / 2 := lt_of_le_of_lt hle hθ2
      have hcc : Real.cos θ ≤ Real.cos (alphaE (dirs c Q) u) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hα0 hθπ hle
      have hsec : secCap (alphaE (dirs c Q) u) ≤ 1 / Real.cos θ := by
        simp only [secCap, hαlt, ite_true]
        exact (min_le_left _ _).trans (one_div_le_one_div_of_le hcos hcc)
      refine hsec.trans ?_
      exact div_le_div_of_nonneg_right (by linarith [hQ b hb]) hcos.le
    · exact aux_ray_secCap_le_sqrt_two _
  · exact aux_ray_secCap_le_sqrt_two _
set_option maxHeartbeats 1600000 in
theorem routeRad_insert_far {c f : E d} (hf : 2 * Real.sqrt 2 ≤ dist f c) (Q : Finset (E d))
    (u : E d) :
    routeRad c (insert f Q) u = min (min (wallRad c Q u) (Real.sqrt 2))
      (cscCap (min (angle u (dir c f)) (alphaE (dirs c Q) u))) := by
  unfold routeRad
  rw [wallRad_insert_far hf Q u, dirs, Finset.image_insert, alphaE_insert]
set_option maxHeartbeats 1600000 in
private lemma aux_ray_sqrt_two_mul_half : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linarith
set_option maxHeartbeats 1600000 in
private lemma aux_ray_cscCap_eq_sqrt_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    cscCap x = Real.sqrt 2 := by
  unfold cscCap
  split_ifs with hs
  · rfl
  · have hs0 : 0 < Real.sin x := lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi h0
      (by linarith [Real.pi_pos])) (Ne.symm hs)
    have hs4 : Real.sin x ≤ Real.sqrt 2 / 2 := by
      rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) h1
    refine min_eq_right ?_
    rw [le_div_iff₀ hs0]
    have := mul_le_mul_of_nonneg_left hs4 (Real.sqrt_nonneg 2)
    linarith [aux_ray_sqrt_two_mul_half]
set_option maxHeartbeats 1600000 in
private lemma aux_ray_cscCap_eq_inv_sin {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x ≤ π / 2) :
    cscCap x = 1 / Real.sin x ∧ Real.sqrt 2 / 2 ≤ Real.sin x := by
  have hs4 : Real.sqrt 2 / 2 ≤ Real.sin x := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 h0
  have hs0 : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hs4
  refine ⟨?_, hs4⟩
  unfold cscCap
  simp only [hs0.ne', ↓reduceIte]
  refine min_eq_left ?_
  rw [div_le_iff₀ hs0]
  have := mul_le_mul_of_nonneg_left hs4 (Real.sqrt_nonneg 2)
  linarith [aux_ray_sqrt_two_mul_half]
set_option maxHeartbeats 1600000 in
private lemma aux_ray_one_le_cscCap {x : ℝ} (hx : x ∈ Icc 0 (π / 2)) : 1 ≤ cscCap x :=
  one_le_cscCap hx.1 (by linarith [hx.2, Real.pi_pos])
set_option maxHeartbeats 1600000 in
theorem cscCap_antitoneOn : AntitoneOn cscCap (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0
    have : cscCap 0 = Real.sqrt 2 := by simp [cscCap]
    rw [this]
    exact cscCap_le_sqrt_two y
  · have hsx : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [hx.2, Real.pi_pos])
    have hsxy : Real.sin x ≤ Real.sin y :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy.2 hxy
    have hsy : Real.sin y ≠ 0 := by linarith
    unfold cscCap
    simp only [hsx.ne', hsy, ↓reduceIte]
    exact min_le_min_right _ (one_div_le_one_div_of_le hsx hsxy)
set_option maxHeartbeats 1600000 in
theorem fcap_antitoneOn (d : ℕ) : AntitoneOn (fcap d) (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  unfold fcap
  have h := cscCap_antitoneOn hx hy hxy
  have h1 := aux_ray_one_le_cscCap hy
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h d)
    (K_pos d).le) 2
set_option maxHeartbeats 1600000 in
theorem hRad_eq_min_secCap_cscCap {p : ℝ} (hp : p < π / 2) :
    hRad p = min (secCap p) (cscCap p) := by
  simp only [hRad, wRad, secCap, hp, ite_true]
  rw [show (2 : ℝ) / 2 / Real.cos p = 1 / Real.cos p by ring]
set_option maxHeartbeats 1600000 in
private lemma aux_ray_sec_regime {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ π / 4) :
    secCap p = 1 / Real.cos p ∧ hRad p = 1 / Real.cos p ∧ 1 / Real.cos p ≤ Real.sqrt 2 := by
  have hp : p < π / 2 := by linarith [Real.pi_pos]
  have hc : 0 < Real.cos p := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hp⟩
  have hc4 : Real.sqrt 2 / 2 ≤ Real.cos p := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  have hsec : 1 / Real.cos p ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ hc]
    have := mul_le_mul_of_nonneg_left hc4 (Real.sqrt_nonneg 2)
    linarith [aux_ray_sqrt_two_mul_half]
  have hs : secCap p = 1 / Real.cos p := by simp only [secCap, hp, ite_true, min_eq_left hsec]
  refine ⟨hs, ?_, hsec⟩
  rw [hRad_eq_min_secCap_cscCap hp, hs, aux_ray_cscCap_eq_sqrt_two h0 h1, min_eq_left hsec]
set_option maxHeartbeats 1600000 in
private lemma aux_ray_csc_regime {p : ℝ} (h0 : π / 4 ≤ p) (h1 : p ≤ π / 2) :
    secCap p = Real.sqrt 2 ∧ hRad p = cscCap p := by
  rcases h1.lt_or_eq with hp | rfl
  · have hc : 0 < Real.cos p := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hp⟩
    have hc4 : Real.cos p ≤ Real.sqrt 2 / 2 := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) h0
    have hsec : Real.sqrt 2 ≤ 1 / Real.cos p := by
      rw [le_div_iff₀ hc]
      have := mul_le_mul_of_nonneg_left hc4 (Real.sqrt_nonneg 2)
      linarith [aux_ray_sqrt_two_mul_half]
    have hs : secCap p = Real.sqrt 2 := by simp only [secCap, hp, ite_true, min_eq_right hsec]
    refine ⟨hs, ?_⟩
    rw [hRad_eq_min_secCap_cscCap hp, hs]
    exact min_eq_right (cscCap_le_sqrt_two p)
  · refine ⟨by simp [secCap], ?_⟩
    rw [hRad, wRad_of_half_pi_le le_rfl, (aux_ray_cscCap_eq_inv_sin h0 le_rfl).1,
      Real.sin_pi_div_two, div_one]
set_option maxHeartbeats 1600000 in
private lemma aux_ray_hRad_le {x p : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ p) (hp : p ≤ π / 2) :
    0 ≤ hRad p ∧ hRad p ≤ min (secCap p) (cscCap x) := by
  have hxI : x ∈ Icc 0 (π / 2) := ⟨hx0, hxp.trans hp⟩
  have hpI : p ∈ Icc 0 (π / 2) := ⟨hx0.trans hxp, hp⟩
  rcases hp.lt_or_eq with hlt | rfl
  · have hc : 0 < Real.cos p := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have hsec0 : 0 ≤ secCap p := by
      simp only [secCap, hlt, ite_true]
      exact le_min (by positivity) (Real.sqrt_nonneg 2)
    rw [hRad_eq_min_secCap_cscCap hlt]
    exact ⟨le_min hsec0 (zero_le_one.trans (aux_ray_one_le_cscCap hpI)),
      min_le_min_left _ (cscCap_antitoneOn hxI hpI hxp)⟩
  · rw [hRad, wRad_of_half_pi_le le_rfl]
    refine ⟨zero_le_one, le_min ?_ (aux_ray_one_le_cscCap hxI)⟩
    simp only [secCap, lt_irrefl, ite_false]
    exact Real.one_lt_sqrt_two.le
set_option maxHeartbeats 1600000 in
theorem gcap_nonneg (d : ℕ) {x p : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ p) (hp : p ≤ π / 2) :
    0 ≤ gcap d x p := by
  obtain ⟨h0, hle⟩ := aux_ray_hRad_le hx0 hxp hp
  unfold gcap
  exact mul_nonneg (K_pos d).le (sub_nonneg.2 (pow_le_pow_left₀ h0 hle d))
set_option maxHeartbeats 1600000 in
private lemma aux_ray_gcap_csc (d : ℕ) (x : ℝ) {p : ℝ} (h0 : π / 4 ≤ p) (h1 : p ≤ π / 2) :
    gcap d x p = K d * (cscCap x ^ d - cscCap p ^ d) := by
  obtain ⟨hs, hh⟩ := aux_ray_csc_regime h0 h1
  unfold gcap
  rw [hs, hh, min_eq_right (cscCap_le_sqrt_two x)]
set_option maxHeartbeats 1600000 in
theorem gcap_mono_p (d : ℕ) {x p p' : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ p) (hpp' : p ≤ p')
    (hp' : p' ≤ π / 2) : gcap d x p ≤ gcap d x p' := by
  by_cases h4 : p ≤ π / 4
  · obtain ⟨hs, hh, -⟩ := aux_ray_sec_regime (hx0.trans hxp) h4
    have hzero : gcap d x p = 0 := by
      unfold gcap
      rw [hs, hh, aux_ray_cscCap_eq_sqrt_two hx0 (hxp.trans h4),
        min_eq_left (aux_ray_sec_regime (hx0.trans hxp) h4).2.2, sub_self, mul_zero]
    rw [hzero]
    exact gcap_nonneg d hx0 (hxp.trans hpp') hp'
  · push Not at h4
    have hxI : x ∈ Icc 0 (π / 2) := ⟨hx0, hxp.trans (hpp'.trans hp')⟩
    have hpI : p ∈ Icc 0 (π / 2) := ⟨hx0.trans hxp, hpp'.trans hp'⟩
    have hp'I : p' ∈ Icc 0 (π / 2) := ⟨(hx0.trans hxp).trans hpp', hp'⟩
    have h1 := aux_ray_one_le_cscCap hxI
    rw [aux_ray_gcap_csc d x h4.le (hpp'.trans hp'),
      aux_ray_gcap_csc d x (h4.le.trans hpp') hp']
    have hmono := cscCap_antitoneOn hpI hp'I hpp'
    have hp'1 := aux_ray_one_le_cscCap hp'I
    have := pow_le_pow_left₀ (by linarith) hmono d
    exact mul_le_mul_of_nonneg_left (by linarith) (K_pos d).le
set_option maxHeartbeats 1600000 in
theorem min_pow_sub_mono (d : ℕ) {a₀ a e c : ℝ} (h0 : 0 ≤ a₀) (haa : a₀ ≤ a) (he : 0 ≤ e)
    (hec : e ≤ c) : min a₀ c ^ d - min a₀ e ^ d ≤ min a c ^ d - min a e ^ d := by
  by_cases h : a₀ ≤ e
  · rw [min_eq_left (h.trans hec), min_eq_left h, sub_self]
    exact sub_nonneg.2 (pow_le_pow_left₀ (le_min (h0.trans haa) he) (min_le_min_left _ hec) d)
  · push Not at h
    rw [min_eq_right h.le, min_eq_right (h.le.trans haa)]
    exact sub_le_sub_right (pow_le_pow_left₀ (le_min h0 (he.trans hec))
      (min_le_min_right _ haa) d) _
set_option maxHeartbeats 1600000 in
def rayAngle (c : E d) (Q : Finset (E d)) (η w : E d) (x : ℝ) : ℝ :=
  alphaE (dirs c Q) (geod η w x)
set_option maxHeartbeats 1600000 in
theorem rayAngle_le_add (c : E d) (Q : Finset (E d)) {η w : E d} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1)
    (hηw : ⟪η, w⟫ = 0) {x y : ℝ} (hx : x ∈ Icc 0 π) (hy : y ∈ Icc 0 π) :
    rayAngle c Q η w x ≤ rayAngle c Q η w y + |x - y| := by
  have hne : ∀ t, geod η w t ≠ 0 := fun t h0 => by
    have := norm_geod hη hw hηw t
    rw [h0, norm_zero] at this
    norm_num at this
  have h := alphaE_le_alphaE_add_angle (dirs c Q) (hne x) (hne y)
  rwa [angle_geod_geod hη hw hηw hx.1 hx.2 hy.1 hy.2] at h
set_option maxHeartbeats 1600000 in
def rayCut (c : E d) (Q : Finset (E d)) (η w : E d) : Set ℝ :=
  {x | x ∈ Ico 0 (π / 2) ∧ π / 2 ≤ rayAngle c Q η w x}
set_option maxHeartbeats 1600000 in
private lemma aux_ray_maxCos_nonpos_iff (D : Finset (E d)) (u : E d) :
    maxCos D u ≤ 0 ↔ ∀ e ∈ D, ⟪u, e⟫ ≤ 0 := by
  unfold maxCos
  split_ifs with hne
  · exact Finset.sup'_le_iff _ _
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp
set_option maxHeartbeats 1600000 in
private lemma aux_ray_rayCut_eq (c : E d) (Q : Finset (E d)) (η w : E d) :
    rayCut c Q η w = Ico 0 (π / 2) ∩ {x | maxCos (dirs c Q) (geod η w x) ≤ 0} := by
  ext x
  simp only [rayCut, rayAngle, half_pi_le_alphaE_iff, mem_inter_iff, mem_ofPred_eq]
set_option maxHeartbeats 1600000 in
private lemma aux_ray_continuous_maxCos_geod (D : Finset (E d)) (η w : E d) :
    Continuous fun x : ℝ => maxCos D (geod η w x) := by
  have hg : Continuous fun x : ℝ => geod η w x := by
    unfold geod
    fun_prop
  unfold maxCos
  by_cases h : D.Nonempty
  · simp only [h, dite_true]
    exact Continuous.finset_sup'_apply h (fun e _ => hg.inner continuous_const)
  · simp only [h, dite_false]
    exact continuous_const
set_option maxHeartbeats 1600000 in
theorem measurableSet_rayCut (c : E d) (Q : Finset (E d)) (η w : E d) :
    MeasurableSet (rayCut c Q η w) := by
  rw [aux_ray_rayCut_eq]
  exact measurableSet_Ico.inter (measurableSet_le
    (aux_ray_continuous_maxCos_geod _ η w).measurable measurable_const)
set_option maxHeartbeats 1600000 in
private lemma aux_ray_inner_geod (η w v : E d) (x : ℝ) :
    ⟪geod η w x, v⟫ = Real.cos x * ⟪η, v⟫ + Real.sin x * ⟪w, v⟫ := by
  simp only [geod, inner_add_left, real_inner_smul_left]
set_option maxHeartbeats 1600000 in
theorem rayCut_ordConnected (c : E d) (Q : Finset (E d)) {η w : E d} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1)
    (hηw : ⟪η, w⟫ = 0) : (rayCut c Q η w).OrdConnected := by
  rw [aux_ray_rayCut_eq]
  refine ⟨fun x₁ h₁ x₂ h₂ x hx => ⟨⟨h₁.1.1.trans hx.1, lt_of_le_of_lt hx.2 h₂.1.2⟩, ?_⟩⟩
  have h₁' := (aux_ray_maxCos_nonpos_iff _ _).1 h₁.2
  have h₂' := (aux_ray_maxCos_nonpos_iff _ _).1 h₂.2
  show maxCos (dirs c Q) (geod η w x) ≤ 0
  rw [aux_ray_maxCos_nonpos_iff]
  intro v hv
  have g₁ := h₁' v hv
  have g₂ := h₂' v hv
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with heq | hlt
  · have : x = x₁ := le_antisymm (heq ▸ hx.2) hx.1
    rw [this]; exact g₁
  · rw [aux_ray_inner_geod] at g₁ g₂ ⊢
    have hπ := Real.pi_pos
    have hs : 0 < Real.sin (x₂ - x₁) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h₂.1.2, h₁.1.1])
    have hs1 : 0 ≤ Real.sin (x₂ - x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [h₂.1.2, h₁.1.1, hx.1])
    have hs2 : 0 ≤ Real.sin (x - x₁) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [h₂.1.2, h₁.1.1, hx.2])
    have key : Real.sin (x₂ - x₁) * (Real.cos x * ⟪η, v⟫ + Real.sin x * ⟪w, v⟫) =
        Real.sin (x₂ - x) * (Real.cos x₁ * ⟪η, v⟫ + Real.sin x₁ * ⟪w, v⟫) +
          Real.sin (x - x₁) * (Real.cos x₂ * ⟪η, v⟫ + Real.sin x₂ * ⟪w, v⟫) := by
      simp only [Real.sin_sub]
      ring
    have hR : Real.sin (x₂ - x₁) * (Real.cos x * ⟪η, v⟫ + Real.sin x * ⟪w, v⟫) ≤ 0 := by
      rw [key]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs1 g₁)
        (mul_nonpos_of_nonneg_of_nonpos hs2 g₂)
    by_contra hc
    push Not at hc
    linarith [mul_pos hs hc]
set_option maxHeartbeats 1600000 in
theorem csInf_mem_rayCut (c : E d) (Q : Finset (E d)) (η w : E d)
    (hne : (rayCut c Q η w).Nonempty) : sInf (rayCut c Q η w) ∈ rayCut c Q η w := by
  rw [aux_ray_rayCut_eq] at hne ⊢
  set S := Ico 0 (π / 2) ∩ {x | maxCos (dirs c Q) (geod η w x) ≤ 0} with hS
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hcl : closure S ⊆ Icc 0 (π / 2) ∩ {x | maxCos (dirs c Q) (geod η w x) ≤ 0} :=
    closure_minimal (inter_subset_inter_left _ Ico_subset_Icc_self)
      (isClosed_Icc.inter (isClosed_le (aux_ray_continuous_maxCos_geod _ η w)
        continuous_const))
  have hmem := hcl (csInf_mem_closure hne hbdd)
  obtain ⟨s, hs⟩ := hne
  exact ⟨⟨hmem.1.1, lt_of_le_of_lt (csInf_le hbdd hs) hs.1.2⟩, hmem.2⟩
set_option maxHeartbeats 1600000 in
def rayDelta (d : ℕ) (c : E d) (Q : Finset (E d)) {f : E d} (hfc : f ≠ c)
    (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) (x : ℝ) : ℝ :=
  capIntegrand d c (insert f Q) (geodPolar (dir c f) (norm_dir hfc) (w, x)) -
    capIntegrand d c Q (geodPolar (dir c f) (norm_dir hfc) (w, x))
set_option maxHeartbeats 1600000 in
private lemma aux_ray_frame {c f : E d} (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) :
    ‖dir c f‖ = 1 ∧ ‖(w : E d)‖ = 1 ∧ ⟪dir c f, (w : E d)⟫ = 0 :=
  ⟨norm_dir hfc, by rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere w,
    inner_orthogonal_singleton (w : (ℝ ∙ dir c f)ᗮ)⟩
set_option maxHeartbeats 1600000 in
private lemma aux_ray_rayDelta_eq (c : E d) (Q : Finset (E d)) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1)
    (x : ℝ) :
    rayDelta d c Q hfc w x =
      (if 0 < Real.cos x ∨ 0 < maxCos (dirs c Q) (geod (dir c f) (w : E d) x) then
        K d * min (min (wallRad c Q (geod (dir c f) (w : E d) x)) (Real.sqrt 2))
          (cscCap (min (angle (geod (dir c f) (w : E d) x) (dir c f))
            (alphaE (dirs c Q) (geod (dir c f) (w : E d) x)))) ^ d - 2 else 0) -
      (if 0 < maxCos (dirs c Q) (geod (dir c f) (w : E d) x) then
        K d * routeRad c Q (geod (dir c f) (w : E d) x) ^ d - 2 else 0) := by
  obtain ⟨hη, -, hηw⟩ := aux_ray_frame hfc w
  unfold rayDelta capIntegrand
  rw [coe_geodPolar, show dirs c (insert f Q) = insert (dir c f) (dirs c Q) from
    Finset.image_insert _ _ _]
  simp only [maxCos_insert_pos_iff, inner_geod_left hη hηw, routeRad_insert_far hf]
set_option maxHeartbeats 1600000 in
private lemma aux_ray_maxCos_pos {D : Finset (E d)} {u : E d} (h : alphaE D u < π / 2) :
    0 < maxCos D u :=
  lt_of_not_ge fun h' => absurd ((half_pi_le_alphaE_iff D u).2 h') (not_le.2 h)
set_option maxHeartbeats 1600000 in
theorem rayDelta_eq_zero_of_half_pi_le (c : E d) (Q : Finset (E d)) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) {x : ℝ}
    (hx : π / 2 ≤ x) (hxπ : x ≤ π) : rayDelta d c Q hfc w x = 0 := by
  obtain ⟨hη, hw, hηw⟩ := aux_ray_frame hfc w
  have hcos : ¬ 0 < Real.cos x :=
    not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le hx (by linarith [Real.pi_pos]))
  have hang := angle_geod_left hη hw hηw (by linarith [Real.pi_pos]) hxπ
  rw [aux_ray_rayDelta_eq c Q hf hfc w x]
  simp only [hcos, false_or]
  split_ifs with hs
  · have hα : alphaE (dirs c Q) (geod (dir c f) (w : E d) x) < π / 2 :=
      lt_of_not_ge fun h => absurd ((half_pi_le_alphaE_iff _ _).1 h) (not_le.2 hs)
    rw [hang, min_eq_right (by linarith : alphaE (dirs c Q) (geod (dir c f) (w : E d) x) ≤ x)]
    unfold routeRad
    ring
  · ring
set_option maxHeartbeats 1600000 in
theorem rayDelta_eq_fcap_of_mem_rayCut (c : E d) (Q : Finset (E d)) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) {x : ℝ}
    (hx : x ∈ rayCut c Q (dir c f) (w : E d)) : rayDelta d c Q hfc w x = fcap d x := by
  obtain ⟨hη, hw, hηw⟩ := aux_ray_frame hfc w
  obtain ⟨hxI, hα⟩ := hx
  change π / 2 ≤ alphaE (dirs c Q) (geod (dir c f) (w : E d) x) at hα
  have hm : ¬ 0 < maxCos (dirs c Q) (geod (dir c f) (w : E d) x) :=
    not_lt.2 ((half_pi_le_alphaE_iff _ _).1 hα)
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hxI.1], hxI.2⟩
  have hang := angle_geod_left hη hw hηw hxI.1 (by linarith [Real.pi_pos, hxI.2])
  rw [aux_ray_rayDelta_eq c Q hf hfc w x]
  simp only [hcos, true_or, hm, ↓reduceIte]
  rw [hang, min_eq_left (hxI.2.le.trans hα), wallRad_eq_sqrt_two_of_half_pi_le c Q hα, min_self,
    min_eq_right (cscCap_le_sqrt_two x), sub_zero]
  rfl
set_option maxHeartbeats 1600000 in
theorem gcap_le_rayDelta (c : E d) (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) {x : ℝ}
    (hx : x ∈ Ico 0 (π / 2)) (hxφ : x < rayAngle c Q (dir c f) (w : E d) x)
    (hφ : rayAngle c Q (dir c f) (w : E d) x < π / 2) :
    gcap d x (rayAngle c Q (dir c f) (w : E d) x) ≤ rayDelta d c Q hfc w x := by
  obtain ⟨hη, hw, hηw⟩ := aux_ray_frame hfc w
  have hang := angle_geod_left hη hw hηw hx.1 (by linarith [Real.pi_pos, hx.2])
  change x < alphaE (dirs c Q) (geod (dir c f) (w : E d) x) at hxφ
  change alphaE (dirs c Q) (geod (dir c f) (w : E d) x) < π / 2 at hφ
  change gcap d x (alphaE (dirs c Q) (geod (dir c f) (w : E d) x)) ≤ _
  have hm := aux_ray_maxCos_pos hφ
  rw [aux_ray_rayDelta_eq c Q hf hfc w x]
  simp only [hm, or_true, ↓reduceIte]
  rw [hang, min_eq_left hxφ.le]
  set u := geod (dir c f) (w : E d) x
  set φ := alphaE (dirs c Q) u
  have hφ0 : 0 ≤ φ := alphaE_nonneg _ _
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  have hsec0 : 0 ≤ secCap φ := by
    simp only [secCap, hφ, ite_true]
    exact le_min (by positivity) (Real.sqrt_nonneg 2)
  have hsa : secCap φ ≤ min (wallRad c Q u) (Real.sqrt 2) :=
    le_min (secCap_le_wallRad c Q hQ u) (aux_ray_secCap_le_sqrt_two _)
  have he : 0 ≤ cscCap φ := zero_le_one.trans (aux_ray_one_le_cscCap ⟨hφ0, hφ.le⟩)
  have hec : cscCap φ ≤ cscCap x :=
    cscCap_antitoneOn ⟨hx.1, hx.2.le⟩ ⟨hφ0, hφ.le⟩ hxφ.le
  have key := mul_le_mul_of_nonneg_left (min_pow_sub_mono d hsec0 hsa he hec) (K_pos d).le
  unfold gcap routeRad
  rw [hRad_eq_min_secCap_cscCap hφ]
  linarith
set_option maxHeartbeats 1600000 in
theorem measurable_rayDelta (c : E d) (Q : Finset (E d)) {f : E d} (hfc : f ≠ c)
    (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) : Measurable (rayDelta d c Q hfc w) := by
  have hg : Measurable fun x : ℝ => geodPolar (dir c f) (norm_dir hfc) (w, x) :=
    (measurable_geodPolar _).comp (measurable_const.prodMk measurable_id)
  exact ((measurable_capIntegrand c _).comp hg).sub ((measurable_capIntegrand c Q).comp hg)
set_option maxHeartbeats 1600000 in
theorem abs_rayDelta_le (c : E d) (Q : Finset (E d)) {f : E d} (hfc : f ≠ c)
    (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) (x : ℝ) :
    |rayDelta d c Q hfc w x| ≤ 2 * (K d * Real.sqrt 2 ^ d + 2) := by
  unfold rayDelta
  have h1 := abs_capIntegrand_le c (insert f Q) (geodPolar (dir c f) (norm_dir hfc) (w, x))
  have h2 := abs_capIntegrand_le c Q (geodPolar (dir c f) (norm_dir hfc) (w, x))
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
end Ray
end WallCore
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real
noncomputable section
namespace WallCore
section FarAssembly
variable {d : ℕ}
set_option maxHeartbeats 1600000 in
private lemma aux_far_abs_sin_pow_le (n : ℕ) (x : ℝ) : |Real.sin x ^ n| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)
set_option maxHeartbeats 1600000 in
private lemma aux_far_sin_pow_nonneg (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    0 ≤ Real.sin x ^ n :=
  pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ) n
set_option maxHeartbeats 1600000 in
private lemma aux_far_abs_mul_sin_le {a M : ℝ} (h : |a| ≤ M) (n : ℕ) (x : ℝ) :
    |a * Real.sin x ^ n| ≤ M := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (aux_far_abs_sin_pow_le n x)).trans h
set_option maxHeartbeats 1600000 in
private lemma aux_far_intervalIntegrable {g : ℝ → ℝ} (hg : Measurable g) {a b M : ℝ}
    (hab : a ≤ b) (hM : ∀ x ∈ Ioo a b, |g x| ≤ M) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact Measure.integrableOn_of_bounded measure_Ioo_lt_top.ne hg.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => by
      rw [Real.norm_eq_abs]; exact hM x hx)
set_option maxHeartbeats 1600000 in
private lemma aux_far_ray_facts {c f : E d} (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) :
    ‖dir c f‖ = 1 ∧ ‖(w : E d)‖ = 1 ∧ ⟪dir c f, (w : E d)⟫ = 0 :=
  ⟨norm_dir hfc, by rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere w,
    inner_orthogonal_singleton (w : (ℝ ∙ dir c f)ᗮ)⟩
set_option maxHeartbeats 1600000 in
private lemma aux_far_measurable_fcap (d : ℕ) : Measurable (fcap d) := by
  unfold fcap
  exact (measurable_const.mul (measurable_cscCap.pow_const d)).sub measurable_const
set_option maxHeartbeats 1600000 in
private lemma aux_far_measurable_gcap (d : ℕ) (a : ℝ) : Measurable fun x => gcap d x (a + x) := by
  have hsec : Measurable secCap := Measurable.ite measurableSet_Iio
    ((measurable_const.div Real.measurable_cos).min measurable_const) measurable_const
  have hp : Measurable fun x : ℝ => a + x := measurable_const.add measurable_id
  unfold gcap
  exact measurable_const.mul ((((hsec.comp hp).min measurable_cscCap).pow_const d).sub
    (((measurable_wRad 2).comp hp).pow_const d))
set_option maxHeartbeats 1600000 in
private lemma aux_far_abs_fcap_le (d : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    |fcap d x| ≤ K d * Real.sqrt 2 ^ d + 2 := by
  have h1 := one_le_cscCap hx0 hxπ
  have h2 := cscCap_le_sqrt_two x
  have hp : 0 ≤ cscCap x ^ d := pow_nonneg (by linarith) d
  have hq : cscCap x ^ d ≤ Real.sqrt 2 ^ d := pow_le_pow_left₀ (by linarith) h2 d
  have hK := K_pos d
  unfold fcap
  rw [abs_le]
  constructor <;> nlinarith
set_option maxHeartbeats 1600000 in
private lemma aux_far_rayDelta_nonneg_off_cut (c : E d) (Q : Finset (E d)) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) {x : ℝ}
    (hφ : rayAngle c Q (dir c f) (w : E d) x < π / 2) :
    0 ≤ rayDelta d c Q hfc w x := by
  have hφ' : alphaE (dirs c Q) (geod (dir c f) (w : E d) x) < π / 2 := hφ
  have hsQ : 0 < maxCos (dirs c Q) (geod (dir c f) (w : E d) x) := by
    by_contra h
    exact absurd ((half_pi_le_alphaE_iff _ _).2 (not_lt.1 h)) (not_le.2 hφ')
  have hsF : 0 < maxCos (dirs c (insert f Q)) (geod (dir c f) (w : E d) x) := by
    simp only [dirs, Finset.image_insert]
    exact (maxCos_insert_pos_iff _ _ _).2 (Or.inr hsQ)
  have hcsc : cscCap (alphaE (dirs c Q) (geod (dir c f) (w : E d) x)) ≤
      cscCap (min (angle (geod (dir c f) (w : E d) x) (dir c f))
        (alphaE (dirs c Q) (geod (dir c f) (w : E d) x))) := by
    have h0 : 0 ≤ min (angle (geod (dir c f) (w : E d) x) (dir c f))
        (alphaE (dirs c Q) (geod (dir c f) (w : E d) x)) :=
      le_min (angle_nonneg _ _) (alphaE_nonneg _ _)
    exact cscCap_antitoneOn ⟨h0, (min_le_right _ _).trans hφ'.le⟩
      ⟨alphaE_nonneg _ _, hφ'.le⟩ (min_le_right _ _)
  have hr : routeRad c Q (geod (dir c f) (w : E d) x) ≤
      routeRad c (insert f Q) (geod (dir c f) (w : E d) x) := by
    rw [routeRad_insert_far hf]
    unfold routeRad
    exact min_le_min_left _ hcsc
  have hpow := pow_le_pow_left₀ (routeRad_nonneg c Q _) hr d
  have hK := K_pos d
  unfold rayDelta capIntegrand
  simp only [coe_geodPolar, hsF, hsQ, ↓reduceIte]
  nlinarith
set_option maxHeartbeats 1600000 in
private lemma aux_far_abs_capIntegrand_sub_le (c : E d) (Q : Finset (E d)) (f : E d)
    (u : sphere (0 : E d) 1) :
    |capIntegrand d c (insert f Q) u - capIntegrand d c Q u| ≤ 2 * (K d * Real.sqrt 2 ^ d + 2) := by
  have h1 := abs_capIntegrand_le c (insert f Q) u
  have h2 := abs_capIntegrand_le c Q u
  exact (abs_sub _ _).trans (by linarith)
set_option maxHeartbeats 1600000 in
private def aux_far_A (d : ℕ) (x₁ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..x₁, gcap d x (π / 2 - x₁ + x) * Real.sin x ^ (d - 2)
set_option maxHeartbeats 1600000 in
private def aux_far_B (d : ℕ) (S : Set ℝ) (x₁ : ℝ) : ℝ :=
  ∫ x in x₁..(π / 2), S.indicator (fcap d) x * Real.sin x ^ (d - 2)
set_option maxHeartbeats 1600000 in
private lemma aux_far_Psi1_eq (d : ℕ) (x₁ : ℝ) :
    Psi1 d x₁ = aux_far_A d x₁ + ∫ x in x₁..(π / 2), fcap d x * Real.sin x ^ (d - 2) := rfl
set_option maxHeartbeats 1600000 in
private lemma aux_far_A_nonneg (d : ℕ) {x₁ : ℝ} (h0 : 0 ≤ x₁) (h1 : x₁ ≤ π / 2) :
    0 ≤ aux_far_A d x₁ := by
  unfold aux_far_A
  refine intervalIntegral.integral_nonneg h0 fun x hx => ?_
  exact mul_nonneg (gcap_nonneg d hx.1 (by linarith [hx.2]) (by linarith [hx.2]))
    (aux_far_sin_pow_nonneg _ hx.1 (by linarith [hx.2, Real.pi_pos]))
set_option maxHeartbeats 1600000 in
private lemma aux_far_B_integrable (d : ℕ) {S : Set ℝ} (hS : MeasurableSet S) {x₁ : ℝ}
    (h0 : 0 ≤ x₁) (h1 : x₁ ≤ π / 2) :
    IntervalIntegrable (fun x => S.indicator (fcap d) x * Real.sin x ^ (d - 2)) volume x₁
      (π / 2) := by
  refine aux_far_intervalIntegrable
    (((aux_far_measurable_fcap d).indicator hS).mul (Real.continuous_sin.pow _).measurable) h1
    (M := K d * Real.sqrt 2 ^ d + 2) fun x hx => aux_far_abs_mul_sin_le ?_ _ _
  have hM := aux_far_abs_fcap_le d (x := x) (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  by_cases hxS : x ∈ S
  · rwa [indicator_of_mem hxS]
  · rw [indicator_of_notMem hxS, abs_zero]
    exact (abs_nonneg _).trans hM
set_option maxHeartbeats 1600000 in
private lemma aux_far_fcap_integrable (d : ℕ) {x₁ : ℝ} (h0 : 0 ≤ x₁) (h1 : x₁ ≤ π / 2) :
    IntervalIntegrable (fun x => fcap d x * Real.sin x ^ (d - 2)) volume x₁ (π / 2) :=
  aux_far_intervalIntegrable
    ((aux_far_measurable_fcap d).mul (Real.continuous_sin.pow _).measurable) h1
    (M := K d * Real.sqrt 2 ^ d + 2) fun x hx => aux_far_abs_mul_sin_le
      (aux_far_abs_fcap_le d (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])) _ _
set_option maxHeartbeats 1600000 in
private lemma aux_far_ray_lower (c : E d) (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c)
    {f : E d} (hf : 2 * Real.sqrt 2 ≤ dist f c) (hfc : f ≠ c)
    (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) (hne : (rayCut c Q (dir c f) (w : E d)).Nonempty) :
    aux_far_A d (sInf (rayCut c Q (dir c f) (w : E d))) +
        aux_far_B d (rayCut c Q (dir c f) (w : E d)) (sInf (rayCut c Q (dir c f) (w : E d))) ≤
      ∫ x in (0 : ℝ)..π, rayDelta d c Q hfc w x * Real.sin x ^ (d - 2) := by
  obtain ⟨hη, hw, hηw⟩ := aux_far_ray_facts hfc w
  have hx₁S := csInf_mem_rayCut c Q (dir c f) (w : E d) hne
  set S := rayCut c Q (dir c f) (w : E d) with hSdef
  set x₁ := sInf S with hx₁def
  have hx₁0 : 0 ≤ x₁ := hx₁S.1.1
  have hx₁π : x₁ < π / 2 := hx₁S.1.2
  have hφx₁ : π / 2 ≤ rayAngle c Q (dir c f) (w : E d) x₁ := hx₁S.2
  have hbdd : BddBelow S := ⟨0, fun y hy => hy.1.1⟩
  have hpi : π / 2 ≤ π := by linarith [Real.pi_pos]
  set M := 2 * (K d * Real.sqrt 2 ^ d + 2) with hMdef
  set g : ℝ → ℝ := fun x => rayDelta d c Q hfc w x * Real.sin x ^ (d - 2) with hg
  have hgm : Measurable g :=
    (measurable_rayDelta c Q hfc w).mul (Real.continuous_sin.pow _).measurable
  have hgM : ∀ x, |g x| ≤ M := fun x => aux_far_abs_mul_sin_le (abs_rayDelta_le c Q hfc w x) _ _
  have hgI : ∀ a b : ℝ, a ≤ b → IntervalIntegrable g volume a b := fun a b hab =>
    aux_far_intervalIntegrable hgm hab fun x _ => hgM x
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgI 0 x₁ hx₁0)
      (hgI x₁ π (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (hgI x₁ (π / 2) hx₁π.le)
      (hgI (π / 2) π hpi)]
  have h3 : 0 ≤ ∫ x in (π / 2)..π, g x := intervalIntegral.integral_nonneg hpi fun x hx => by
    simp only [hg]
    rw [rayDelta_eq_zero_of_half_pi_le c Q hf hfc w hx.1 hx.2, zero_mul]
  have hA : ∀ x ∈ Ioo 0 x₁, 0 ≤ gcap d x (π / 2 - x₁ + x) * Real.sin x ^ (d - 2) ∧
      gcap d x (π / 2 - x₁ + x) * Real.sin x ^ (d - 2) ≤ g x := by
    intro x hx
    have hs := aux_far_sin_pow_nonneg (d - 2) hx.1.le (by linarith [hx.2])
    have hxS : x ∉ S := fun h => absurd (csInf_le hbdd h) (not_le.2 hx.2)
    have hxI : x ∈ Ico 0 (π / 2) := ⟨hx.1.le, by linarith [hx.2]⟩
    have hφ : rayAngle c Q (dir c f) (w : E d) x < π / 2 := by
      by_contra h
      exact hxS ⟨hxI, not_lt.1 h⟩
    have hlip := rayAngle_le_add c Q hη hw hηw (x := x₁) (y := x)
      ⟨hx₁0, by linarith⟩ ⟨hx.1.le, by linarith [hx.2]⟩
    rw [abs_of_pos (by linarith [hx.2])] at hlip
    have hp1 : x ≤ π / 2 - x₁ + x := by linarith
    have hp2 : π / 2 - x₁ + x ≤ rayAngle c Q (dir c f) (w : E d) x := by linarith
    have hxφ : x < rayAngle c Q (dir c f) (w : E d) x := by linarith
    refine ⟨mul_nonneg (gcap_nonneg d hx.1.le hp1 (by linarith [hx.2])) hs, ?_⟩
    exact mul_le_mul_of_nonneg_right ((gcap_mono_p d hx.1.le hp1 hp2 hφ.le).trans
      (gcap_le_rayDelta c Q hQ hf hfc w hxI hxφ hφ)) hs
  have hAI : IntervalIntegrable (fun x => gcap d x (π / 2 - x₁ + x) * Real.sin x ^ (d - 2))
      volume 0 x₁ :=
    aux_far_intervalIntegrable ((aux_far_measurable_gcap d (π / 2 - x₁)).mul
      (Real.continuous_sin.pow _).measurable) hx₁0 (M := M) fun x hx => by
        show |gcap d x (π / 2 - x₁ + x) * Real.sin x ^ (d - 2)| ≤ M
        rw [abs_of_nonneg (hA x hx).1]
        exact (hA x hx).2.trans ((le_abs_self _).trans (hgM x))
  have h1 : aux_far_A d x₁ ≤ ∫ x in (0 : ℝ)..x₁, g x :=
    intervalIntegral.integral_mono_on_of_le_Ioo hx₁0 hAI (hgI 0 x₁ hx₁0)
      fun x hx => (hA x hx).2
  have h2 : aux_far_B d S x₁ ≤ ∫ x in x₁..(π / 2), g x := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hx₁π.le
      (aux_far_B_integrable d (measurableSet_rayCut c Q _ _) hx₁0 hx₁π.le)
      (hgI x₁ (π / 2) hx₁π.le) fun x hx => ?_
    simp only [hg]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, rayDelta_eq_fcap_of_mem_rayCut c Q hf hfc w hxS]
    · rw [indicator_of_notMem hxS, zero_mul]
      have hxI : x ∈ Ico 0 (π / 2) := ⟨by linarith [hx.1], hx.2⟩
      have hφ : rayAngle c Q (dir c f) (w : E d) x < π / 2 := by
        by_contra h
        exact hxS ⟨hxI, not_lt.1 h⟩
      exact mul_nonneg (aux_far_rayDelta_nonneg_off_cut c Q hf hfc w hφ)
        (aux_far_sin_pow_nonneg _ hxI.1 (by linarith [hx.2]))
  linarith
set_option maxHeartbeats 1600000 in
private lemma aux_far_C_le_B (c : E d) (Q : Finset (E d)) {η w : E d} (hη : ‖η‖ = 1)
    (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) (hne : (rayCut c Q η w).Nonempty)
    (hy : ∃ y ∈ rayCut c Q η w, fcap d y < 0) :
    (∫ x in sInf (rayCut c Q η w)..(π / 2), fcap d x * Real.sin x ^ (d - 2)) ≤
      aux_far_B d (rayCut c Q η w) (sInf (rayCut c Q η w)) := by
  obtain ⟨y, hyS, hy0⟩ := hy
  have hx₁S := csInf_mem_rayCut c Q η w hne
  set S := rayCut c Q η w with hSdef
  set x₁ := sInf S with hx₁def
  have hx₁0 : 0 ≤ x₁ := hx₁S.1.1
  have hx₁π : x₁ < π / 2 := hx₁S.1.2
  have hbdd : BddBelow S := ⟨0, fun y hy => hy.1.1⟩
  refine intervalIntegral.integral_mono_on_of_le_Ioo hx₁π.le
    (aux_far_fcap_integrable d hx₁0 hx₁π.le)
    (aux_far_B_integrable d (measurableSet_rayCut c Q _ _) hx₁0 hx₁π.le) fun x hx => ?_
  by_cases hxS : x ∈ S
  · rw [indicator_of_mem hxS]
  · rw [indicator_of_notMem hxS, zero_mul]
    have hyx : y < x := by
      by_contra h
      exact hxS ((rayCut_ordConnected c Q hη hw hηw).out hx₁S hyS ⟨hx.1.le, not_lt.1 h⟩)
    have hfx : fcap d x ≤ fcap d y := fcap_antitoneOn d ⟨hyS.1.1, hyS.1.2.le⟩
      ⟨by linarith [hx.1], hx.2.le⟩ hyx.le
    have hs := aux_far_sin_pow_nonneg (d - 2) (x := x) (by linarith [hx.1])
      (by linarith [hx.2, Real.pi_pos])
    nlinarith
set_option maxHeartbeats 1600000 in
private lemma aux_far_B_nonneg (c : E d) (Q : Finset (E d)) {η w : E d}
    (hne : (rayCut c Q η w).Nonempty) (hpos : ∀ y ∈ rayCut c Q η w, 0 ≤ fcap d y) :
    0 ≤ aux_far_B d (rayCut c Q η w) (sInf (rayCut c Q η w)) := by
  have hx₁S := csInf_mem_rayCut c Q η w hne
  unfold aux_far_B
  refine intervalIntegral.integral_nonneg hx₁S.1.2.le fun x hx => ?_
  have hs := aux_far_sin_pow_nonneg (d - 2) (x := x) (by linarith [hx.1, hx₁S.1.1])
    (by linarith [hx.2, Real.pi_pos])
  by_cases hxS : x ∈ rayCut c Q η w
  · rw [indicator_of_mem hxS]
    exact mul_nonneg (hpos x hxS) hs
  · rw [indicator_of_notMem hxS, zero_mul]
set_option maxHeartbeats 1600000 in
theorem ray_gain_nonneg (hd : 3 ≤ d) (hΨ : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x) (c : E d)
    (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c) {f : E d} (hf : 2 * Real.sqrt 2 ≤ dist f c)
    (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) :
    0 ≤ ∫ x in (0 : ℝ)..π, rayDelta d c Q hfc w x * Real.sin x ^ (d - 2) := by
  rcases (rayCut c Q (dir c f) (w : E d)).eq_empty_or_nonempty with hS | hne
  · refine intervalIntegral.integral_nonneg Real.pi_pos.le fun x hx => ?_
    rcases lt_or_ge x (π / 2) with hxπ | hxπ
    · have hφ : rayAngle c Q (dir c f) (w : E d) x < π / 2 := by
        by_contra h
        have hmem : x ∈ rayCut c Q (dir c f) (w : E d) := ⟨⟨hx.1, hxπ⟩, not_lt.1 h⟩
        rw [hS] at hmem
        exact hmem
      exact mul_nonneg (aux_far_rayDelta_nonneg_off_cut c Q hf hfc w hφ)
        (aux_far_sin_pow_nonneg _ hx.1 hx.2)
    · rw [rayDelta_eq_zero_of_half_pi_le c Q hf hfc w hxπ hx.2, zero_mul]
  · obtain ⟨hη, hw, hηw⟩ := aux_far_ray_facts hfc w
    have hx₁S := csInf_mem_rayCut c Q (dir c f) (w : E d) hne
    refine le_trans ?_ (aux_far_ray_lower c Q hQ hf hfc w hne)
    have hA := aux_far_A_nonneg d hx₁S.1.1 hx₁S.1.2.le
    by_cases hy : ∃ y ∈ rayCut c Q (dir c f) (w : E d), fcap d y < 0
    · have hC := aux_far_C_le_B c Q hη hw hηw hne hy
      have hΨx := hΨ _ ⟨hx₁S.1.1, hx₁S.1.2.le⟩
      rw [aux_far_Psi1_eq] at hΨx
      linarith
    · push Not at hy
      linarith [aux_far_B_nonneg c Q hne hy]
set_option maxHeartbeats 1600000 in
theorem Mcap_insert_sub_eq (hd : 3 ≤ d) (c : E d) (Q : Finset (E d)) {f : E d} (hfc : f ≠ c) :
    Mcap d c (insert f Q) - Mcap d c Q =
      ∫ w, (∫ x in (0 : ℝ)..π, rayDelta d c Q hfc w x * Real.sin x ^ (d - 2)) /
        (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) ∂(omegaOf (ℝ ∙ dir c f)ᗮ) := by
  have hd2 : 2 ≤ d := by omega
  have hF : Measurable fun u => capIntegrand d c (insert f Q) u - capIntegrand d c Q u :=
    (measurable_capIntegrand c _).sub (measurable_capIntegrand c Q)
  have hM := aux_far_abs_capIntegrand_sub_le (d := d) c Q f
  have hI : ∀ Q' : Finset (E d), Integrable (capIntegrand d c Q') (omega d) := fun Q' =>
    Integrable.of_bound (measurable_capIntegrand c Q').aestronglyMeasurable
      (K d * Real.sqrt 2 ^ d + 2) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact abs_capIntegrand_le c Q' u)
  rw [Mcap_eq_integral_capIntegrand, Mcap_eq_integral_capIntegrand, ← integral_sub (hI _) (hI _),
    integral_geodPolar hd2 (norm_dir hfc) hF hM]
  rfl
end FarAssembly
set_option maxHeartbeats 1600000 in
theorem far_monotone {d : ℕ} (hd : 3 ≤ d) (hΨ : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x)
    (c : E d) (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) : Mcap d c Q ≤ Mcap d c (insert f Q) := by
  have hfc : f ≠ c := by
    rintro rfl
    rw [dist_self] at hf
    linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  rw [← sub_nonneg, Mcap_insert_sub_eq hd c Q hfc]
  exact integral_nonneg fun w =>
    div_nonneg (ray_gain_nonneg hd hΨ c Q hQ hf hfc w) (integral_sin_pow_pos d).le
set_option maxHeartbeats 1600000 in
theorem Mcap_mono_far {d : ℕ} (hd : 3 ≤ d) (hΨ : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x)
    (c : E d) {Q Q' : Finset (E d)} (hsub : Q ⊆ Q') (hQ' : ∀ b ∈ Q', 2 ≤ dist b c)
    (hfar : ∀ b ∈ Q', b ∉ Q → 2 * Real.sqrt 2 ≤ dist b c) : Mcap d c Q ≤ Mcap d c Q' := by
  classical
  have key : ∀ S : Finset (E d), (∀ b ∈ S, 2 * Real.sqrt 2 ≤ dist b c ∧ 2 ≤ dist b c) →
      Mcap d c Q ≤ Mcap d c (Q ∪ S) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert f S hfS ih =>
      intro hS
      have hS' : ∀ b ∈ S, 2 * Real.sqrt 2 ≤ dist b c ∧ 2 ≤ dist b c :=
        fun b hb => hS b (Finset.mem_insert_of_mem hb)
      have hfQ : 2 * Real.sqrt 2 ≤ dist f c := (hS f (Finset.mem_insert_self _ _)).1
      have hnorm : ∀ b ∈ Q ∪ S, 2 ≤ dist b c := by
        intro b hb
        rcases Finset.mem_union.1 hb with h | h
        · exact hQ' b (hsub h)
        · exact (hS' b h).2
      calc Mcap d c Q ≤ Mcap d c (Q ∪ S) := ih hS'
        _ ≤ Mcap d c (insert f (Q ∪ S)) := far_monotone hd hΨ c (Q ∪ S) hnorm hfQ
        _ = Mcap d c (Q ∪ insert f S) := by rw [Finset.union_insert]
  have h := key (Q' \ Q) fun b hb => ⟨hfar b (Finset.mem_sdiff.1 hb).1 (Finset.mem_sdiff.1 hb).2,
    hQ' b (Finset.mem_sdiff.1 hb).1⟩
  rwa [Finset.union_sdiff_of_subset hsub] at h
set_option maxHeartbeats 1600000 in
private lemma aux_peel_nonempty_of_maxCos_pos {d : ℕ} {D : Finset (E d)} {u : E d}
    (h : 0 < maxCos D u) : D.Nonempty := by
  by_contra hne
  simp only [maxCos, hne, dite_false] at h
  norm_num at h
set_option maxHeartbeats 1600000 in
private lemma aux_peel_le_rho {d : ℕ} {C : Finset (E d)} {c u : E d} (hu : ‖u‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) (hD : c + t • u ∈ cellPiece C c) : t ≤ rho C c u := by
  obtain ⟨R, hR⟩ := (isCompact_cellPiece C c).isBounded.subset_closedBall c
  refine le_csSup ⟨R, ?_⟩ ⟨ht, hD⟩
  rintro s ⟨hs0, hsD⟩
  have := hR hsD
  rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
    Real.norm_of_nonneg hs0] at this
set_option maxHeartbeats 1600000 in
private lemma aux_peel_integrable_rho_pow {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    Integrable (fun u : sphere (0 : E d) 1 => rho C c (u : E d) ^ d) (omega d) := by
  obtain ⟨R, hR⟩ := (isCompact_cellPiece C c).isBounded.subset_closedBall c
  have hmeas := (measurable_radial_of_isCompact (isCompact_cellPiece C c) c).pow_const d
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max R 0 ^ d)
    (Filter.Eventually.of_forall fun u => ?_)
  have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  have hcD : c + (0 : ℝ) • (u : E d) ∈ cellPiece C c := by
    simpa using mem_cellPiece_self C c hc
  have h0 : 0 ≤ rho C c u := aux_peel_le_rho hu1 le_rfl hcD
  have hle : rho C c u ≤ max R 0 := by
    refine csSup_le ⟨0, le_rfl, hcD⟩ fun t ht => ?_
    have := hR ht.2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one,
      Real.norm_of_nonneg ht.1] at this
    exact this.trans (le_max_left _ _)
  rw [Real.norm_of_nonneg (pow_nonneg h0 d)]
  exact pow_le_pow_left₀ h0 hle d
set_option maxHeartbeats 1600000 in
private lemma aux_peel_integrable_route_pow {d : ℕ} (c : E d) (Q : Finset (E d)) :
    Integrable (fun u : sphere (0 : E d) 1 => routeRad c Q (u : E d) ^ d) (omega d) :=
  Integrable.of_bound ((measurable_routeRad c Q).pow_const d).aestronglyMeasurable
    (Real.sqrt 2 ^ d) (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (pow_nonneg (routeRad_nonneg c Q u) d)]
      exact pow_le_pow_left₀ (routeRad_nonneg c Q u) (routeRad_le_sqrt_two c Q u) d)
set_option maxHeartbeats 1600000 in
private lemma aux_peel_inner_eq_norm_mul_dir {d : ℕ} (u : E d) {c b : E d} (hbc : b ≠ c) :
    ⟪u, b - c⟫ = ‖b - c‖ * ⟪u, dir c b⟫ := by
  have hL : ‖b - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hbc)
  rw [dir, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]
set_option maxHeartbeats 1600000 in
private lemma aux_peel_inner_dir_nonpos {d : ℕ} {c b : E d} (hbc : b ≠ c) (u : E d) :
    ⟪u, dir c b⟫ ≤ 0 ↔ ⟪u, b - c⟫ ≤ 0 := by
  have hpos : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hbc)
  rw [aux_peel_inner_eq_norm_mul_dir u hbc]
  constructor
  · intro h; exact mul_nonpos_of_nonneg_of_nonpos hpos.le h
  · intro h; by_contra h'; push Not at h'; nlinarith
set_option maxHeartbeats 1600000 in
theorem mu_ge_Mcap {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) : Mcap d c (claimants C c) ≤ mu C c := by
  classical
  rw [mu_eq_integral_off_normalCone hd hC hc]
  set S := {u : sphere (0 : E d) 1 | 0 < maxCos (claimantDirs C c) (u : E d)} with hSdef
  have hSeq : {u : sphere (0 : E d) 1 | (u : E d) ∉ normalCone C c} = S := by
    ext u
    simp only [S, mem_ofPred_eq]
    rw [normalCone_eq_claimants C hc, mem_ofPred_eq, ← not_le, not_iff_not]
    unfold maxCos
    split_ifs with hne
    · rw [Finset.sup'_le_iff]
      constructor
      · intro h η hη
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
        exact (aux_peel_inner_dir_nonpos (Finset.mem_filter.1 hb).2.2.1 _).2 (h b hb)
      · intro h b hb
        exact (aux_peel_inner_dir_nonpos (Finset.mem_filter.1 hb).2.2.1 _).1
          (h _ (Finset.mem_image_of_mem _ hb))
    · have he : claimants C c = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        exact fun h => hne (h.image _)
      simp only [he, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_iff]
      norm_num
  rw [hSeq]
  have hMcap : Mcap d c (claimants C c) =
      ∫ u in S, (K d * routeRad c (claimants C c) (u : E d) ^ d - 2) ∂(omega d) := rfl
  rw [hMcap]
  refine setIntegral_mono_on
    ((aux_peel_integrable_route_pow c _).integrableOn.const_mul (K d) |>.sub (integrable_const _))
    ((aux_peel_integrable_rho_pow C hc).integrableOn.const_mul (K d) |>.sub (integrable_const _))
    (measurableSet_served _) fun u hu => ?_
  have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  have hA : 0 < maxCos (claimantDirs C c) (u : E d) := hu
  set t := routeRad c (claimants C c) (u : E d) with htdef
  have ht0 : 0 ≤ t := routeRad_nonneg _ _ _
  have hne : (claimants C c).Nonempty := by
    obtain ⟨η, hη⟩ := aux_peel_nonempty_of_maxCos_pos hA
    obtain ⟨b, hb, -⟩ := Finset.mem_image.1 hη
    exact ⟨b, hb⟩
  have hH : c + t • (u : E d) ∈ voronoiCell C c := by
    rw [voronoiCell_eq_claimants C hc]
    intro b hb
    have hbc : b ≠ c := (Finset.mem_filter.1 hb).2.2.1
    have hpos : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hbc)
    have hcosd : Real.cos (angle (u : E d) (b - c)) = ⟪(u : E d), b - c⟫ / ‖b - c‖ := by
      rw [cos_angle, hu1, one_mul]
    have hin : ⟪(u : E d), b - c⟫ = ‖b - c‖ * Real.cos (angle (u : E d) (b - c)) := by
      rw [hcosd]; field_simp
    have key : t * ⟪(u : E d), b - c⟫ ≤ ‖b - c‖ ^ 2 / 2 := by
      rw [hin]
      by_cases hcb : 0 < Real.cos (angle (u : E d) (b - c))
      · have htw : t ≤ dist b c / 2 / Real.cos (angle (u : E d) (b - c)) := by
          have h1 : t ≤ wallRad c (claimants C c) (u : E d) :=
            (min_le_left _ _).trans (min_le_left _ _)
          have h2 : wallRad c (claimants C c) (u : E d) ≤
              dist b c / 2 / Real.cos (angle (u : E d) (b - c)) := by
            simp only [wallRad, hne, dite_true]
            refine (Finset.inf'_le _ hb).trans ?_
            simp only [hcb, ite_true, le_refl]
          exact h1.trans h2
        rw [le_div_iff₀ hcb, dist_eq_norm] at htw
        nlinarith
      · push Not at hcb
        have : t * (‖b - c‖ * Real.cos (angle (u : E d) (b - c))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ht0 (mul_nonpos_of_nonneg_of_nonpos hpos.le hcb)
        nlinarith
    have hx : ⟪c + t • (u : E d) - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2 := by
      rwa [add_sub_cancel_left, real_inner_smul_left]
    have := (mem_voronoiCell_iff ({b} : Finset (E d)) c (c + t • (u : E d))).2 (by simpa using hx)
    exact this b (Finset.mem_singleton_self b)
  have hsin : t * Real.sin (alphaE (claimantDirs C c) (u : E d)) ≤ 1 := by
    have hs0 : 0 ≤ Real.sin (alphaE (claimantDirs C c) (u : E d)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (alphaE_nonneg _ _) (alphaE_le_pi _ _)
    have htc : t ≤ cscCap (alphaE (claimantDirs C c) (u : E d)) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right htc hs0).trans (cscCap_mul_sin_le _)
  have hD := union_route_floor C hc hu1 hA ht0 hH hsin
  have hρ := aux_peel_le_rho hu1 ht0 hD
  have := pow_le_pow_left₀ ht0 hρ d
  linarith [mul_le_mul_of_nonneg_left this (K_pos d).le]
end WallCore
end
end
section
open Real
noncomputable section
namespace WallCore.Cert
set_option maxHeartbeats 1600000 in
def J2 (a b : ℝ) : ℝ := cos a / sin a - cos b / sin b
end WallCore.Cert
end
end
section
open Real
noncomputable section
namespace WallCore.Cert1D
set_option maxHeartbeats 1600000 in
def Jsin : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => b - a
  | 1, a, b => cos a - cos b
  | n + 2, a, b =>
    (sin a ^ (n + 1) * cos a - sin b ^ (n + 1) * cos b) / (n + 2) + (n + 1) / (n + 2) * Jsin n a b
set_option maxHeartbeats 1600000 in
def J3n (n : ℕ) (a b δ : ℝ) : ℝ :=
  ((sin b / sin (b + δ)) ^ (n - 1) - (sin a / sin (a + δ)) ^ (n - 1)) / ((n - 1 : ℝ) * sin δ)
set_option maxHeartbeats 1600000 in
def Psi1cfG (d : ℕ) (x₁ : ℝ) : ℝ :=
  if x₁ ≤ π / 4 then
    K d * (√2 ^ d * Jsin (d - 2) 0 x₁ - J3n d 0 x₁ (π / 2 - x₁))
      + (K d * √2 ^ d - 2) * Jsin (d - 2) x₁ (π / 4) + K d * WallCore.Cert.J2 (π / 4) (π / 2)
      - 2 * Jsin (d - 2) (π / 4) (π / 2)
  else
    K d * (√2 ^ d * Jsin (d - 2) (x₁ - π / 4) (π / 4) + WallCore.Cert.J2 (π / 4) x₁
      - J3n d (x₁ - π / 4) x₁ (π / 2 - x₁))
      + K d * WallCore.Cert.J2 x₁ (π / 2) - 2 * Jsin (d - 2) x₁ (π / 2)
end WallCore.Cert1D
end
end
section
open Real WallCore
namespace WallCore.Cert
set_option maxHeartbeats 1600000 in
private lemma aux_pc_sqrt_two_sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
set_option maxHeartbeats 1600000 in
private lemma aux_pc_sin_mono {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π / 2) :
    sin x ≤ sin y :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy hxy
set_option maxHeartbeats 1600000 in
private lemma aux_pc_cos_pos {p : ℝ} (h0 : 0 ≤ p) (h1 : p < π / 2) : 0 < cos p :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
set_option maxHeartbeats 1600000 in
private lemma aux_pc_secCap_le (p : ℝ) : secCap p ≤ √2 := by
  unfold secCap
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl
set_option maxHeartbeats 1600000 in
theorem cscCap_eq_sqrt_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) : cscCap x = √2 := by
  unfold cscCap
  split_ifs with hs
  · rfl
  · have hs0 : 0 < sin x := lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi h0
      (by linarith [Real.pi_pos])) (Ne.symm hs)
    have hs4 : sin x ≤ √2 / 2 := by
      rw [← Real.sin_pi_div_four]; exact aux_pc_sin_mono h0 h1 (by linarith [Real.pi_pos])
    have hsq := aux_pc_sqrt_two_sq
    apply min_eq_right
    rw [le_div_iff₀ hs0]; nlinarith [Real.sqrt_nonneg 2]
set_option maxHeartbeats 1600000 in
theorem cscCap_eq_inv_sin {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x ≤ π / 2) : cscCap x = 1 / sin x := by
  have hs4 : √2 / 2 ≤ sin x := by
    rw [← Real.sin_pi_div_four]; exact aux_pc_sin_mono (by linarith [Real.pi_pos]) h0 h1
  have hs0 : 0 < sin x := lt_of_lt_of_le (by positivity) hs4
  have hsq := aux_pc_sqrt_two_sq
  unfold cscCap
  simp only [hs0.ne', ↓reduceIte]
  apply min_eq_left
  rw [div_le_iff₀ hs0]; nlinarith [Real.sqrt_nonneg 2]
set_option maxHeartbeats 1600000 in
theorem secCap_eq_inv_cos {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ π / 4) : secCap p = 1 / cos p := by
  have hp2 : p < π / 2 := by linarith [Real.pi_pos]
  have hc := aux_pc_cos_pos h0 hp2
  have hc4 : √2 / 2 ≤ cos p := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  have hsq := aux_pc_sqrt_two_sq
  unfold secCap
  simp only [hp2, ↓reduceIte]
  apply min_eq_left
  rw [div_le_iff₀ hc]; nlinarith [Real.sqrt_nonneg 2]
set_option maxHeartbeats 1600000 in
theorem secCap_eq_sqrt_two {p : ℝ} (h0 : π / 4 ≤ p) (h1 : p ≤ π / 2) : secCap p = √2 := by
  unfold secCap
  split_ifs with hp2
  · have hc := aux_pc_cos_pos (by linarith [Real.pi_pos]) hp2
    have hc4 : cos p ≤ √2 / 2 := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) h0
    have hsq := aux_pc_sqrt_two_sq
    apply min_eq_right
    rw [le_div_iff₀ hc]; nlinarith [Real.sqrt_nonneg 2]
  · rfl
set_option maxHeartbeats 1600000 in
theorem hRad_eq_inv_cos {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ π / 4) : hRad p = 1 / cos p := by
  have hp2 : p < π / 2 := by linarith [Real.pi_pos]
  have hsec : secCap p = 1 / cos p := secCap_eq_inv_cos h0 h1
  have hsec2 : 1 / cos p ≤ √2 := hsec ▸ aux_pc_secCap_le p
  have hcsc : 1 / cos p ≤ cscCap p := by
    rw [cscCap_eq_sqrt_two h0 h1]; exact hsec2
  change wRad 2 p = _
  unfold wRad
  simp only [hp2, ↓reduceIte]
  rw [show (2 : ℝ) / 2 / cos p = 1 / cos p by ring, min_eq_left hsec2,
    min_eq_left hcsc]
set_option maxHeartbeats 1600000 in
theorem hRad_eq_inv_sin {p : ℝ} (h0 : π / 4 ≤ p) (h1 : p ≤ π / 2) : hRad p = 1 / sin p := by
  rcases h1.lt_or_eq with hp2 | rfl
  · have hc := aux_pc_cos_pos (by linarith [Real.pi_pos]) hp2
    have hcs : cos p ≤ sin p := by
      rw [← Real.sin_pi_div_two_sub]
      exact aux_pc_sin_mono (by linarith) (by linarith) h1
    have hsec : 1 / sin p ≤ 1 / cos p := one_div_le_one_div_of_le hc hcs
    have hcsc : cscCap p = 1 / sin p := cscCap_eq_inv_sin h0 h1
    have hcsc2 : 1 / sin p ≤ √2 := hcsc ▸ cscCap_le_sqrt_two p
    change wRad 2 p = _
    unfold wRad
    simp only [hp2, ↓reduceIte]
    rw [show (2 : ℝ) / 2 / cos p = 1 / cos p by ring, hcsc,
      min_eq_right (le_min hsec hcsc2)]
  · change wRad 2 (π / 2) = _
    rw [wRad_of_half_pi_le le_rfl, Real.sin_pi_div_two, div_one]
set_option maxHeartbeats 1600000 in
theorem secCap_le_sqrt_two (p : ℝ) : secCap p ≤ √2 := by
  exact aux_pc_secCap_le p
set_option maxHeartbeats 1600000 in
theorem gcap_eq_zero_of_le_quarter {d : ℕ} {x p : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p)
    (hp : p ≤ π / 4) : gcap d x p = 0 := by
  have hp0 : 0 ≤ p := hx.trans hxp
  have hsec2 : 1 / cos p ≤ √2 := secCap_eq_inv_cos hp0 hp ▸ secCap_le_sqrt_two p
  unfold gcap
  rw [secCap_eq_inv_cos hp0 hp, cscCap_eq_sqrt_two hx (hxp.trans hp), min_eq_left hsec2,
    hRad_eq_inv_cos hp0 hp, sub_self, mul_zero]
set_option maxHeartbeats 1600000 in
theorem gcap_eq_of_quarter_le {d : ℕ} {x p : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p) (hp : π / 4 ≤ p)
    (hp' : p ≤ π / 2) : gcap d x p = K d * (cscCap x ^ d - (1 / sin p) ^ d) := by
  unfold gcap
  rw [secCap_eq_sqrt_two hp hp', min_eq_right (cscCap_le_sqrt_two x), hRad_eq_inv_sin hp hp']
end WallCore.Cert
end
section
open Real WallCore MeasureTheory Set
namespace WallCore.Cert
set_option maxHeartbeats 1600000 in
theorem aux_pi_integral_inv_sin_sq_lt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    ∫ x in a..b, 1 / sin x ^ 2 = J2 a b := by
  have hsin : ∀ x ∈ uIcc a b, 0 < sin x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt
      (fun y => -(cos y / sin y)) (1 / sin x ^ 2) x := by
    intro x hx
    have hs := (hsin x hx).ne'
    have h := ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs).neg
    convert! h using 1
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · unfold J2; ring
  · refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.div (Real.continuous_sin.continuousOn.pow 2)
      fun x hx => pow_ne_zero 2 (hsin x hx).ne'
set_option maxHeartbeats 1600000 in
theorem integral_inv_sin_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    ∫ x in a..b, 1 / sin x ^ 2 = J2 a b :=
  aux_pi_integral_inv_sin_sq_lt ha hab hb
end WallCore.Cert
end
section
open Real WallCore MeasureTheory Set
namespace WallCore.Cert1D
set_option maxHeartbeats 1600000 in
theorem integral_sin_pow_eq_Jsin (n : ℕ) (a b : ℝ) : ∫ x in a..b, sin x ^ n = Jsin n a b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [Jsin]
    | 1, _ => simp [Jsin, integral_sin]
    | k + 2, ih =>
      rw [integral_sin_pow, ih k (by omega), Jsin]
set_option maxHeartbeats 1600000 in
theorem integral_J3n {n : ℕ} (hn : 2 ≤ n) {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b + δ ≤ π / 2) :
    ∫ x in a..b, sin x ^ (n - 2) / sin (x + δ) ^ n = J3n n a b δ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsinpos : ∀ x ∈ uIcc a b, 0 < sin (x + δ) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1])
      (by linarith [hx.2, Real.pi_pos])
  have hsd : 0 < sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt
      (fun y => (sin y / sin (y + δ)) ^ (m + 1) / (((m : ℝ) + 1) * sin δ))
      (sin x ^ m / sin (x + δ) ^ (m + 2)) x := by
    intro x hx
    have hs := (hsinpos x hx).ne'
    have hsh : HasDerivAt (fun y => sin (y + δ)) (cos (x + δ)) x := by
      have := ((hasDerivAt_id' x).add_const δ).sin
      simpa using this
    have h := (((Real.hasDerivAt_sin x).div hsh hs).pow (m + 1)).div_const
      (((m : ℝ) + 1) * sin δ)
    convert! h using 1
    have hid : cos x * sin (x + δ) - sin x * cos (x + δ) = sin δ := by
      have := Real.sin_sub (x + δ) x
      rw [show x + δ - x = δ by ring] at this
      rw [this]; ring
    simp only [Pi.div_apply, Nat.add_sub_cancel]
    rw [hid]
    push_cast
    field_simp
    rw [div_pow, pow_add]
    field_simp
  simp only [Nat.add_sub_cancel]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · unfold J3n
    rw [show m + 2 - 1 = m + 1 by omega]
    push_cast
    ring_nf
  · refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuous_sin.continuousOn.pow m).div
      ((Real.continuous_sin.comp (continuous_id.add continuous_const)).continuousOn.pow (m + 2)) ?_
    intro x hx
    exact pow_ne_zero (m + 2) (hsinpos x hx).ne'
set_option maxHeartbeats 1600000 in
theorem intervalIntegrable_gcap_sin_pow (d : ℕ) {x₁ a b : ℝ} (hx₁ : 0 ≤ x₁) (hx₁' : x₁ ≤ π / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    IntervalIntegrable (fun x => gcap d x (π / 2 - x₁ + x) * sin x ^ (d - 2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hmeas : Measurable (fun x => gcap d x (π / 2 - x₁ + x) * sin x ^ (d - 2)) := by
    unfold gcap
    have hsec : Measurable secCap :=
      Measurable.ite measurableSet_Iio
        ((measurable_const.div Real.measurable_cos).min measurable_const) measurable_const
    have hp : Measurable (fun x : ℝ => π / 2 - x₁ + x) := measurable_const.add measurable_id
    refine Measurable.mul (measurable_const.mul (Measurable.sub ?_ ?_))
      (Real.measurable_sin.pow_const (d - 2))
    · exact ((hsec.comp hp).min measurable_cscCap).pow_const d
    · exact ((measurable_wRad 2).comp hp).pow_const d
  refine Measure.integrableOn_of_bounded
    (M := |K d| * (Real.sqrt 2 ^ d + Real.sqrt 2 ^ d)) measure_Icc_lt_top.ne
    hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 ≤ x := ha.trans hx.1
  have hxb : x ≤ π / 2 := hx.2.trans hb
  set p := π / 2 - x₁ + x with hpdef
  have hp0 : 0 ≤ p := by linarith
  have hpπ : p ≤ π := by linarith
  have hsec0 : 0 ≤ secCap p := by
    unfold secCap
    split_ifs with h
    · have hc : 0 < cos p :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
      exact le_min (by positivity) (Real.sqrt_nonneg 2)
    · exact Real.sqrt_nonneg 2
  have hm0 : 0 ≤ min (secCap p) (cscCap x) :=
    le_min hsec0 (zero_le_one.trans (one_le_cscCap hx0 (by linarith [Real.pi_pos])))
  have hm1 : min (secCap p) (cscCap x) ≤ Real.sqrt 2 :=
    (min_le_right _ _).trans (cscCap_le_sqrt_two x)
  have hh0 : 1 ≤ hRad p := one_le_wRad le_rfl hp0 hpπ
  have hh1 : hRad p ≤ Real.sqrt 2 := wRad_le_sqrt_two hp0
  have hA : |min (secCap p) (cscCap x) ^ d| ≤ Real.sqrt 2 ^ d := by
    rw [abs_pow, abs_of_nonneg hm0]
    exact pow_le_pow_left₀ hm0 hm1 d
  have hB : |hRad p ^ d| ≤ Real.sqrt 2 ^ d := by
    rw [abs_pow, abs_of_nonneg (by linarith)]
    exact pow_le_pow_left₀ (by linarith) hh1 d
  have hS : |sin x ^ (d - 2)| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)
  simp only [gcap]
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hD : |min (secCap p) (cscCap x) ^ d - hRad p ^ d| ≤
      Real.sqrt 2 ^ d + Real.sqrt 2 ^ d :=
    (abs_sub _ _).trans (add_le_add hA hB)
  calc |K d| * |min (secCap p) (cscCap x) ^ d - hRad p ^ d| * |sin x ^ (d - 2)|
      ≤ |K d| * (Real.sqrt 2 ^ d + Real.sqrt 2 ^ d) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hD (abs_nonneg _)) hS (abs_nonneg _)
          (by positivity)
    _ = |K d| * (Real.sqrt 2 ^ d + Real.sqrt 2 ^ d) := mul_one _
set_option maxHeartbeats 1600000 in
theorem intervalIntegrable_fcap_sin_pow (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ π / 2) :
    IntervalIntegrable (fun x => fcap d x * sin x ^ (d - 2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hmeas : Measurable (fun x => fcap d x * sin x ^ (d - 2)) := by
    unfold fcap
    exact ((measurable_const.mul (measurable_cscCap.pow_const d)).sub measurable_const).mul
      (Real.measurable_sin.pow_const (d - 2))
  refine Measure.integrableOn_of_bounded
    (M := |K d| * Real.sqrt 2 ^ d + 2) measure_Icc_lt_top.ne
    hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 ≤ x := ha.trans hx.1
  have hc1 : 1 ≤ cscCap x := one_le_cscCap hx0 (by linarith [hx.2, Real.pi_pos])
  have hc2 : cscCap x ≤ Real.sqrt 2 := cscCap_le_sqrt_two x
  have hA : |cscCap x ^ d| ≤ Real.sqrt 2 ^ d := by
    rw [abs_pow, abs_of_nonneg (by linarith)]
    exact pow_le_pow_left₀ (by linarith) hc2 d
  have hS : |sin x ^ (d - 2)| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)
  have hF : |K d * cscCap x ^ d - 2| ≤ |K d| * Real.sqrt 2 ^ d + 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    exact add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) le_rfl
  rw [Real.norm_eq_abs, abs_mul]
  calc |K d * cscCap x ^ d - 2| * |sin x ^ (d - 2)| ≤ (|K d| * Real.sqrt 2 ^ d + 2) * 1 :=
        mul_le_mul hF hS (abs_nonneg _) (by positivity)
    _ = |K d| * Real.sqrt 2 ^ d + 2 := mul_one _
end WallCore.Cert1D
end
section
open Real WallCore MeasureTheory
namespace WallCore.Cert1D
open WallCore.Cert
set_option maxHeartbeats 1600000 in
private lemma aux_cf_sin_pos {y : ℝ} (h0 : 0 < y) (h1 : y ≤ π / 2) : 0 < sin y :=
  Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
set_option maxHeartbeats 1600000 in
private lemma aux_cf_ii_sin_pow (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => sin x ^ n) volume a b :=
  (Real.continuous_sin.pow n).intervalIntegrable a b
set_option maxHeartbeats 1600000 in
private lemma aux_cf_ii_inv_sin_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    IntervalIntegrable (fun x => 1 / sin x ^ 2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.div continuousOn_const (Real.continuous_sin.pow 2).continuousOn
  intro x hx
  exact pow_ne_zero _ (aux_cf_sin_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'
set_option maxHeartbeats 1600000 in
private lemma aux_cf_ii_J3n (d : ℕ) {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b + δ ≤ π / 2) :
    IntervalIntegrable (fun x => sin x ^ (d - 2) / sin (x + δ) ^ d) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  exact pow_ne_zero _ (aux_cf_sin_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'
set_option maxHeartbeats 1600000 in
private lemma aux_cf_inv_pow_mul {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : s ≠ 0) :
    (1 / s) ^ d * s ^ (d - 2) = 1 / s ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [Nat.add_sub_cancel, one_div_pow, pow_add]
  have hm : s ^ m ≠ 0 := pow_ne_zero _ hs
  field_simp
set_option maxHeartbeats 1600000 in
private lemma aux_cf_g_zero (d : ℕ) {a b δ : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b + δ ≤ π / 4) :
    ∫ x in a..b, gcap d x (δ + x) * sin x ^ (d - 2) = 0 := by
  have heq : Set.EqOn (fun x => gcap d x (δ + x) * sin x ^ (d - 2)) (fun _ => (0 : ℝ))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    rw [gcap_eq_zero_of_le_quarter (by linarith [hx.1]) (by linarith) (by linarith [hx.2]),
      zero_mul]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
set_option maxHeartbeats 1600000 in
private lemma aux_cf_g_lo {d : ℕ} (hd : 2 ≤ d) {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb4 : b ≤ π / 4) (haδ : π / 4 ≤ a + δ) (hbδ : b + δ ≤ π / 2) :
    ∫ x in a..b, gcap d x (δ + x) * sin x ^ (d - 2)
      = K d * (√2 ^ d * Jsin (d - 2) a b - J3n d a b δ) := by
  have heq : Set.EqOn (fun x => gcap d x (δ + x) * sin x ^ (d - 2))
      (fun x => K d * √2 ^ d * sin x ^ (d - 2)
        - K d * (sin x ^ (d - 2) / sin (x + δ) ^ d))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    rw [gcap_eq_of_quarter_le (by linarith [hx.1]) (by linarith) (by linarith [hx.1])
        (by linarith [hx.2]),
      cscCap_eq_sqrt_two (by linarith [hx.1]) (by linarith [hx.2]), add_comm δ x,
      one_div_pow]
    ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_pow_eq_Jsin, integral_J3n hd hδ ha hab hbδ]
  · ring
  · exact (aux_cf_ii_sin_pow _ a b).const_mul _
  · exact (aux_cf_ii_J3n d hδ ha hab hbδ).const_mul _
set_option maxHeartbeats 1600000 in
private lemma aux_cf_g_hi {d : ℕ} (hd : 2 ≤ d) {a b δ : ℝ} (hδ : 0 < δ) (ha : π / 4 ≤ a)
    (hab : a ≤ b) (hbδ : b + δ ≤ π / 2) :
    ∫ x in a..b, gcap d x (δ + x) * sin x ^ (d - 2) = K d * (J2 a b - J3n d a b δ) := by
  have hpi := Real.pi_pos
  have heq : Set.EqOn (fun x => gcap d x (δ + x) * sin x ^ (d - 2))
      (fun x => K d * (1 / sin x ^ 2) - K d * (sin x ^ (d - 2) / sin (x + δ) ^ d))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    have hs : sin x ≠ 0 := (aux_cf_sin_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'
    rw [gcap_eq_of_quarter_le (by linarith [hx.1]) (by linarith) (by linarith [hx.1])
        (by linarith [hx.2]),
      cscCap_eq_inv_sin (by linarith [hx.1]) (by linarith [hx.2]), add_comm δ x,
      ← aux_cf_inv_pow_mul hd hs]
    ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_sin_sq (by linarith) hab (by linarith), integral_J3n hd hδ (by linarith) hab hbδ]
  · ring
  · exact (aux_cf_ii_inv_sin_sq (by linarith) hab (by linarith)).const_mul _
  · exact (aux_cf_ii_J3n d hδ (by linarith) hab hbδ).const_mul _
set_option maxHeartbeats 1600000 in
private lemma aux_cf_f_lo (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 4) :
    ∫ x in a..b, fcap d x * sin x ^ (d - 2) = (K d * √2 ^ d - 2) * Jsin (d - 2) a b := by
  have heq : Set.EqOn (fun x => fcap d x * sin x ^ (d - 2))
      (fun x => (K d * √2 ^ d - 2) * sin x ^ (d - 2)) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    rw [fcap, cscCap_eq_sqrt_two (by linarith [hx.1]) (by linarith [hx.2])]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
    integral_sin_pow_eq_Jsin]
set_option maxHeartbeats 1600000 in
private lemma aux_cf_f_hi {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : π / 4 ≤ a) (hab : a ≤ b)
    (hb : b ≤ π / 2) :
    ∫ x in a..b, fcap d x * sin x ^ (d - 2) = K d * J2 a b - 2 * Jsin (d - 2) a b := by
  have hpi := Real.pi_pos
  have heq : Set.EqOn (fun x => fcap d x * sin x ^ (d - 2))
      (fun x => K d * (1 / sin x ^ 2) - 2 * sin x ^ (d - 2)) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    have hs : sin x ≠ 0 := (aux_cf_sin_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'
    rw [fcap, cscCap_eq_inv_sin (by linarith [hx.1]) (by linarith [hx.2]), sub_mul, mul_assoc,
      aux_cf_inv_pow_mul hd hs]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_sin_sq (by linarith) hab (by linarith), integral_sin_pow_eq_Jsin]
  · exact (aux_cf_ii_inv_sin_sq (by linarith) hab hb).const_mul _
  · exact (aux_cf_ii_sin_pow _ a b).const_mul _
set_option maxHeartbeats 1600000 in
theorem Psi1_eq_cfG {d : ℕ} (hd : 2 ≤ d) {x₁ : ℝ} (h0 : 0 ≤ x₁) (h1 : x₁ < π / 2) :
    Psi1 d x₁ = Psi1cfG d x₁ := by
  have hpi := Real.pi_pos
  have hδ : 0 < π / 2 - x₁ := by linarith
  unfold Psi1 Psi1cfG
  split_ifs with hq
  ·
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 4)
        (intervalIntegrable_fcap_sin_pow d h0 hq (by linarith))
        (intervalIntegrable_fcap_sin_pow d (by linarith) (by linarith) le_rfl),
      aux_cf_g_lo hd hδ le_rfl h0 hq (by linarith) (by linarith), aux_cf_f_lo d h0 hq,
      aux_cf_f_hi hd le_rfl (by linarith) le_rfl]
    · ring
    · exact le_rfl
  ·
    replace hq : π / 4 < x₁ := not_le.mp hq
    have hg : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ π / 2 →
        IntervalIntegrable (fun x => gcap d x (π / 2 - x₁ + x) * sin x ^ (d - 2)) volume a b :=
      fun ha hab hb => intervalIntegrable_gcap_sin_pow d h0 h1.le ha hab hb
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 4)
        (hg le_rfl (by linarith) (by linarith)) (hg (by linarith) hq.le h1.le),
      ← intervalIntegral.integral_add_adjacent_intervals (b := x₁ - π / 4)
        (hg le_rfl (by linarith) (by linarith)) (hg (by linarith) (by linarith) (by linarith)),
      aux_cf_g_zero d hδ.le le_rfl (by linarith) (by linarith),
      aux_cf_g_lo hd hδ (by linarith) (by linarith) le_rfl (by linarith) (by linarith),
      aux_cf_g_hi hd hδ le_rfl hq.le (by linarith),
      aux_cf_f_hi hd hq.le h1.le le_rfl]
    simp only [J3n]
    ring
end WallCore.Cert1D
end
section
open Real
noncomputable section
namespace WallCore.AllD
set_option maxHeartbeats 1600000 in
theorem mul_K_sq_le {d : ℕ} (hd : 2 ≤ d) : (d : ℝ) * K d ^ 2 ≤ 2 * π := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hp := K_mul_succ n
  have hm := K_succ_le n
  have hK2 := K_pos (n + 2)
  have hd0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have : 2 * π = ((n : ℝ) + 2) * (K (n + 2) * K (n + 1)) := by
    rw [hp]; field_simp
  rw [this]
  push_cast
  exact mul_le_mul_of_nonneg_left (by nlinarith) hd0.le
set_option maxHeartbeats 1600000 in
theorem K_le_two_mul_pred_div {d : ℕ} (hd : 3 ≤ d) : K d ≤ 2 * ((d : ℝ) - 1) / d := by
  rcases hd.lt_or_eq with hd | rfl
  swap
  · rw [K_three]; norm_num
  have h1 := mul_K_sq_le (d := d) (by omega)
  have hK := K_pos d
  have hpi := Real.pi_lt_four
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h2 : ((d : ℝ) * K d) ^ 2 ≤ (2 * ((d : ℝ) - 1)) ^ 2 := by
    have h3 : π * (d : ℝ) ≤ 2 * ((d : ℝ) - 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hd0.le]
  have h4 : (d : ℝ) * K d ≤ 2 * ((d : ℝ) - 1) :=
    (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).1 h2
  rw [le_div_iff₀ hd0]
  linarith
set_option maxHeartbeats 1600000 in
theorem integral_sin_pow_mul_cos (n : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, sin t ^ n * cos t = sin x ^ (n + 1) / ((n : ℝ) + 1) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt
      (fun t => sin t ^ (n + 1) / ((n : ℝ) + 1)) (sin t ^ n * cos t) t := by
    intro t _
    have h := ((Real.hasDerivAt_sin t).pow (n + 1)).div_const ((n : ℝ) + 1)
    convert! h using 1
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t => sin t ^ n * cos t).intervalIntegrable _ _)]
  simp
set_option maxHeartbeats 1600000 in
theorem J2_quarter_half : Cert.J2 (π / 4) (π / 2) = 1 := by
  rw [Cert.J2, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two,
    Real.sin_pi_div_two, div_self (by positivity), zero_div, sub_zero]
end WallCore.AllD
end
end
section
open Real WallCore MeasureTheory Set
noncomputable section
namespace WallCore.AllD
set_option maxHeartbeats 1600000 in
private lemma aux_psl_half (n : ℕ) :
    ∫ x in (0 : ℝ)..(π / 2), sin x ^ n = ∫ x in (π / 2)..π, sin x ^ n := by
  have h := intervalIntegral.integral_comp_sub_left (f := fun x => sin x ^ n) (a := 0)
    (b := π / 2) π
  simp only [Real.sin_pi_sub, sub_zero, show π - π / 2 = π / 2 by ring] at h
  exact h
set_option maxHeartbeats 1600000 in
theorem two_mul_integral_sin_pow_half {d : ℕ} (hd : 2 ≤ d) :
    2 * ∫ x in (0 : ℝ)..(π / 2), sin x ^ (d - 2) = (d : ℝ) / ((d : ℝ) - 1) * K d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have hc : Continuous fun x : ℝ => sin x ^ m := by fun_prop
  have hfull : ∫ x in (0 : ℝ)..π, sin x ^ m = 2 * ∫ x in (0 : ℝ)..(π / 2), sin x ^ m := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), ← aux_psl_half]
    ring
  have hK := K_eq_integral_sin_pow (d := m + 2) (by omega)
  rw [integral_sin_pow] at hK
  simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero,
    zero_div, zero_add] at hK
  rw [← hfull, hK]
  have h1 : ((m : ℝ) + 2 - 1) ≠ 0 := by
    rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]; positivity
  push_cast
  field_simp
  ring
set_option maxHeartbeats 1600000 in
theorem Psi1_zero_eq {d : ℕ} (hd : 2 ≤ d) :
    Psi1 d 0 = K d * √2 ^ d * (∫ x in (0 : ℝ)..(π / 4), sin x ^ (d - 2)) + K d
      - 2 * ∫ x in (0 : ℝ)..(π / 2), sin x ^ (d - 2) := by
  have hpi := Real.pi_pos
  have hc : Continuous fun x : ℝ => sin x ^ (d - 2) := by fun_prop
  have h4 : (0 : ℝ) ≤ π / 4 := by positivity
  rw [Cert1D.Psi1_eq_cfG hd le_rfl (by positivity), Cert1D.Psi1cfG]
  simp only [h4, ↓reduceIte, ← Cert1D.integral_sin_pow_eq_Jsin, intervalIntegral.integral_same]
  have hJ3 : Cert1D.J3n d 0 0 (π / 2 - 0) = 0 := by simp [Cert1D.J3n]
  rw [hJ3, J2_quarter_half, ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := π / 4)
    (c := π / 2) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  ring
set_option maxHeartbeats 1600000 in
theorem Psi1_zero_ge {d : ℕ} (hd : 2 ≤ d) : (√2 - 1) * K d / ((d : ℝ) - 1) ≤ Psi1 d 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hpi := Real.pi_pos
  have hK := K_pos (m + 2)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Psi1_zero_eq (by omega), Nat.add_sub_cancel]
  have hhalf := two_mul_integral_sin_pow_half (d := m + 2) (by omega)
  rw [Nat.add_sub_cancel] at hhalf
  set S4 := ∫ x in (0 : ℝ)..(π / 4), sin x ^ m with hS4
  set S2 := ∫ x in (0 : ℝ)..(π / 2), sin x ^ m with hS2
  have hlow : (√2 / 2) ^ (m + 1) / ((m : ℝ) + 1) ≤ S4 := by
    rw [← Real.sin_pi_div_four, ← integral_sin_pow_mul_cos, hS4]
    refine intervalIntegral.integral_mono_on (by positivity)
      ((by fun_prop : Continuous fun t => sin t ^ m * cos t).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => sin t ^ m).intervalIntegrable _ _) fun t ht => ?_
    exact mul_le_of_le_one_right
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])) m)
      (Real.cos_le_one t)
  have h2 : √2 ^ (m + 2) * (√2 / 2) ^ (m + 1) = √2 := by
    have hs : √2 * (√2 / 2) = 1 := by
      rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; norm_num
    calc √2 ^ (m + 2) * (√2 / 2) ^ (m + 1) = (√2 * (√2 / 2)) ^ (m + 1) * √2 := by ring
      _ = √2 := by rw [hs, one_pow, one_mul]
  have hX : √2 / ((m : ℝ) + 1) ≤ √2 ^ (m + 2) * S4 := by
    calc √2 / ((m : ℝ) + 1) = (√2 ^ (m + 2) * (√2 / 2) ^ (m + 1)) / ((m : ℝ) + 1) := by rw [h2]
      _ = √2 ^ (m + 2) * ((√2 / 2) ^ (m + 1) / ((m : ℝ) + 1)) := by ring
      _ ≤ √2 ^ (m + 2) * S4 := mul_le_mul_of_nonneg_left hlow (by positivity)
  have hKX := mul_le_mul_of_nonneg_left hX hK.le
  have hh2 : 2 * S2 = K (m + 2) + K (m + 2) / ((m : ℝ) + 1) := by
    rw [hhalf]
    push_cast
    have h1 : ((m : ℝ) + 2 - 1) ≠ 0 := by
      rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]; positivity
    field_simp
    ring
  push_cast
  calc (√2 - 1) * K (m + 2) / ((m : ℝ) + 2 - 1)
      = K (m + 2) * (√2 / ((m : ℝ) + 1)) - K (m + 2) / ((m : ℝ) + 1) := by
        rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]; field_simp
    _ ≤ K (m + 2) * (√2 ^ (m + 2) * S4) - K (m + 2) / ((m : ℝ) + 1) := by linarith [hKX]
    _ = K (m + 2) * √2 ^ (m + 2) * S4 + K (m + 2) - 2 * S2 := by rw [hh2]; ring
set_option maxHeartbeats 1600000 in
def psiF (d : ℕ) (x : ℝ) : ℝ :=
  K d * (√2 ^ d * (∫ t in (0 : ℝ)..x, sin t ^ (d - 2)) - sin x ^ (d - 1) / (((d : ℝ) - 1) * cos x))
    + (K d * √2 ^ d - 2) * (∫ t in x..(π / 4), sin t ^ (d - 2)) + K d
    - 2 * ∫ t in (π / 4)..(π / 2), sin t ^ (d - 2)
set_option maxHeartbeats 1600000 in
theorem Psi1_eq_psiF {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    Psi1 d x = psiF d x := by
  have hpi := Real.pi_pos
  rw [Cert1D.Psi1_eq_cfG hd h0 (by linarith), Cert1D.Psi1cfG, psiF]
  simp only [h1, ↓reduceIte, ← Cert1D.integral_sin_pow_eq_Jsin]
  have hJ3 : Cert1D.J3n d 0 x (π / 2 - x) = sin x ^ (d - 1) / (((d : ℝ) - 1) * cos x) := by
    rw [Cert1D.J3n, show x + (π / 2 - x) = π / 2 by ring, Real.sin_pi_div_two, div_one, zero_add,
      Real.sin_zero, zero_div, zero_pow (by omega), sub_zero, Real.sin_pi_div_two_sub]
  rw [hJ3, J2_quarter_half]
  ring
set_option maxHeartbeats 1600000 in
theorem hasDerivAt_psiF {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt (psiF d)
      (sin x ^ (d - 2) * (2 - K d) - K d * sin x ^ d / (((d : ℝ) - 1) * cos x ^ 2)) x := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have hm1 : ((m : ℝ) + 2 - 1) ≠ 0 := by
    rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]; positivity
  have hc : Continuous fun t : ℝ => sin t ^ m := by fun_prop
  have hI1 : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, sin t ^ m) (sin x ^ m) x :=
    (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hI2 : HasDerivAt (fun y => ∫ t in y..(π / 4), sin t ^ m) (-(sin x ^ m)) x :=
    intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hQ := ((Real.hasDerivAt_sin x).pow (m + 1)).div
    ((Real.hasDerivAt_cos x).const_mul ((m : ℝ) + 2 - 1)) (mul_ne_zero hm1 hx)
  have h := ((((hI1.const_mul (√2 ^ (m + 2))).sub hQ).const_mul (K (m + 2))).add
    (hI2.const_mul (K (m + 2) * √2 ^ (m + 2) - 2))).add_const (K (m + 2)) |>.sub_const
    (2 * ∫ t in (π / 4)..(π / 2), sin t ^ m)
  convert! h using 1
  · funext y
    simp only [psiF, Nat.add_sub_cancel, e1, Pi.add_apply, Pi.sub_apply, Pi.div_apply,
      Pi.pow_apply]
    push_cast
    ring
  · simp only [Nat.add_sub_cancel, Pi.pow_apply]
    push_cast
    field_simp
    ring
set_option maxHeartbeats 1600000 in
private lemma aux_psl_deriv_nonneg {d : ℕ} (hd : 3 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (π / 4)) :
    0 ≤ sin y ^ (d - 2) * (2 - K d) - K d * sin y ^ d / (((d : ℝ) - 1) * cos y ^ 2) := by
  have hpi := Real.pi_pos
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hy1 := hy.1
  have hy2 := hy.2
  have hs : 0 < sin y := Real.sin_pos_of_pos_of_lt_pi hy1 (by linarith)
  have hc : 0 < cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsc : sin y ≤ cos y := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hK := K_pos (m + 2)
  have hKle := K_le_two_mul_pred_div (d := m + 2) hd
  have hm1 : (0 : ℝ) < (m : ℝ) + 2 - 1 := by
    rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]; positivity
  push_cast at hKle ⊢
  rw [sub_nonneg, div_le_iff₀ (by positivity)]
  have hsm : 0 ≤ sin y ^ m := by positivity
  have hs2 : sin y ^ 2 ≤ cos y ^ 2 := pow_le_pow_left₀ hs.le hsc 2
  have hKd : K (m + 2) ≤ (2 - K (m + 2)) * ((m : ℝ) + 2 - 1) := by
    rw [le_div_iff₀ (by positivity)] at hKle
    linarith
  calc K (m + 2) * sin y ^ (m + 2) = K (m + 2) * sin y ^ m * sin y ^ 2 := by ring
    _ ≤ K (m + 2) * sin y ^ m * cos y ^ 2 := by gcongr
    _ ≤ (2 - K (m + 2)) * ((m : ℝ) + 2 - 1) * sin y ^ m * cos y ^ 2 := by gcongr
    _ = sin y ^ m * (2 - K (m + 2)) * (((m : ℝ) + 2 - 1) * cos y ^ 2) := by ring
set_option maxHeartbeats 1600000 in
theorem Psi1_zero_le_of_le_quarter {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    Psi1 d 0 ≤ Psi1 d x := by
  have hpi := Real.pi_pos
  have hd2 : 2 ≤ d := by omega
  rw [Psi1_eq_psiF hd2 le_rfl (by positivity), Psi1_eq_psiF hd2 h0 h1]
  have hder : ∀ y ∈ Icc (0 : ℝ) (π / 4), HasDerivAt (psiF d)
      (sin y ^ (d - 2) * (2 - K d) - K d * sin y ^ d / (((d : ℝ) - 1) * cos y ^ 2)) y :=
    fun y hy => hasDerivAt_psiF hd2
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩).ne'
  have hmono : MonotoneOn (psiF d) (Icc 0 (π / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hder y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hder y (Ioo_subset_Icc_self hy)).deriv]
    exact aux_psl_deriv_nonneg hd hy
  exact hmono ⟨le_rfl, by positivity⟩ ⟨h0, h1⟩ h0
end WallCore.AllD
end
end
section
open Real WallCore MeasureTheory Set
noncomputable section
namespace WallCore.AllD
set_option maxHeartbeats 1600000 in
def psiR (d : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d - 1), sin x ^ k * (sin x - cos x) ^ (d - 2 - k)) / ((d : ℝ) - 1)
set_option maxHeartbeats 1600000 in
def psiG (d : ℕ) (x : ℝ) : ℝ :=
  K d * √2 ^ d * (∫ t in (x - π / 4)..(π / 4), sin t ^ (d - 2)) + K d - K d * psiR d x
    - 2 * ∫ t in x..(π / 2), sin t ^ (d - 2)
set_option maxHeartbeats 1600000 in
def psiQ (d : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d - 1), ((k : ℝ) + 1) * (1 - cos x / sin x) ^ k) / ((d : ℝ) - 1)
set_option maxHeartbeats 1600000 in
private lemma aux_psh_sum_identity (n : ℕ) (u : ℝ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1) * u ^ k) * (1 - u) ^ 2
      = 1 - ((n : ℝ) + 1) * u ^ n + n * u ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring
set_option maxHeartbeats 1600000 in
theorem psiR_eq_quot {d : ℕ} {x : ℝ} (hx : cos x ≠ 0) :
    psiR d x = (sin x ^ (d - 1) - (sin x - cos x) ^ (d - 1)) / (((d : ℝ) - 1) * cos x) := by
  have h := geom_sum₂_mul (sin x) (sin x - cos x) (d - 1)
  rw [sub_sub_cancel] at h
  rw [psiR, ← h, mul_div_mul_right _ _ hx]
  congr 1
set_option maxHeartbeats 1600000 in
theorem J3n_eq_psiR {d : ℕ} {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x < π / 2) :
    Cert1D.J3n d (x - π / 4) x (π / 2 - x) = psiR d x := by
  have hpi := Real.pi_pos
  have hc : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  rw [psiR_eq_quot hc.ne', Cert1D.J3n, show x + (π / 2 - x) = π / 2 by ring,
    show x - π / 4 + (π / 2 - x) = π / 4 by ring, Real.sin_pi_div_two, div_one,
    Real.sin_pi_div_two_sub, Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h2 : (sin x * (√2 / 2) - cos x * (√2 / 2)) / (√2 / 2) = sin x - cos x := by
    field_simp
  rw [h2]
set_option maxHeartbeats 1600000 in
theorem Psi1_eq_psiG {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x < π / 2) :
    Psi1 d x = psiG d x := by
  have hpi := Real.pi_pos
  rw [Cert1D.Psi1_eq_cfG hd (by linarith) h1, Cert1D.Psi1cfG, psiG]
  simp only [← Cert1D.integral_sin_pow_eq_Jsin]
  split_ifs with hq
  · have hx : x = π / 4 := le_antisymm hq h0
    subst hx
    have hJ3 := J3n_eq_psiR (d := d) le_rfl h1
    rw [sub_self] at hJ3 ⊢
    rw [hJ3, J2_quarter_half, intervalIntegral.integral_same]
    ring
  · rw [J3n_eq_psiR h0 h1]
    have hJ2 : Cert.J2 (π / 4) x + Cert.J2 x (π / 2) = 1 := by
      rw [← J2_quarter_half]; simp only [Cert.J2]; ring
    linear_combination K d * hJ2
set_option maxHeartbeats 1600000 in
theorem psiG_half_pi {d : ℕ} (hd : 2 ≤ d) : psiG d (π / 2) = 0 := by
  have hd1 : ((d : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hR : psiR d (π / 2) = 1 := by
    rw [psiR]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero, one_pow, mul_one,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_self hd1]
  rw [psiG, hR, show π / 2 - π / 4 = π / 4 by ring, intervalIntegral.integral_same,
    intervalIntegral.integral_same]
  ring
set_option maxHeartbeats 1600000 in
private lemma aux_psh_hasDerivAt_I1 (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ t in (y - π / 4)..(π / 4), sin t ^ n) (-(sin (x - π / 4) ^ n)) x := by
  have hc : Continuous fun t : ℝ => sin t ^ n := by fun_prop
  have h := intervalIntegral.integral_hasDerivAt_left (f := fun t => sin t ^ n) (a := x - π / 4)
    (b := π / 4) (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact HasDerivAt.comp_sub_const x (π / 4) h
set_option maxHeartbeats 1600000 in
private lemma aux_psh_hasDerivAt_I2 (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ t in y..(π / 2), sin t ^ n) (-(sin x ^ n)) x := by
  have hc : Continuous fun t : ℝ => sin t ^ n := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
set_option maxHeartbeats 1600000 in
theorem continuous_psiR (d : ℕ) : Continuous (psiR d) := by
  unfold psiR
  exact (continuous_finsetSum _ fun k _ => by fun_prop).div_const _
set_option maxHeartbeats 1600000 in
theorem continuous_psiG (d : ℕ) : Continuous (psiG d) := by
  have h1 : Continuous fun x : ℝ => ∫ t in (x - π / 4)..(π / 4), sin t ^ (d - 2) :=
    continuous_iff_continuousAt.2 fun x => (aux_psh_hasDerivAt_I1 _ x).continuousAt
  have h2 : Continuous fun x : ℝ => ∫ t in x..(π / 2), sin t ^ (d - 2) :=
    continuous_iff_continuousAt.2 fun x => (aux_psh_hasDerivAt_I2 _ x).continuousAt
  unfold psiG
  exact (((h1.const_mul _).add continuous_const).sub ((continuous_psiR d).const_mul _)).sub
    (h2.const_mul 2)
set_option maxHeartbeats 1600000 in
theorem hasDerivAt_psiG {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (h0 : 0 < x) (h1 : x < π / 2) :
    HasDerivAt (psiG d) (sin x ^ (d - 2) * ((2 - K d) - K d * psiQ d x)) x := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hpi := Real.pi_pos
  have hs : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have hm1 : (((m + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
    rw [show ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 by push_cast; ring]; positivity
  have hRq := (((Real.hasDerivAt_sin x).pow (m + 1)).sub
    (((Real.hasDerivAt_sin x).sub (Real.hasDerivAt_cos x)).pow (m + 1))).div
    ((Real.hasDerivAt_cos x).const_mul (((m + 2 : ℕ) : ℝ) - 1)) (mul_ne_zero hm1 hc.ne')
  have hR := hRq.congr_of_eventuallyEq (f₁ := psiR (m + 2)) (by
    have hopen : IsOpen {y : ℝ | cos y ≠ 0} := isOpen_ne_fun Real.continuous_cos continuous_const
    filter_upwards [hopen.mem_nhds hc.ne'] with y hy
    rw [psiR_eq_quot hy, e1]
    simp only [Pi.div_apply, Pi.sub_apply, Pi.pow_apply])
  have h := ((((aux_psh_hasDerivAt_I1 m x).const_mul (K (m + 2) * √2 ^ (m + 2))).add_const
    (K (m + 2))).sub (hR.const_mul (K (m + 2)))).sub ((aux_psh_hasDerivAt_I2 m x).const_mul 2)
  convert! h using 1
  ·
    simp only [psiQ, e1, Nat.add_sub_cancel, Pi.sub_apply, Pi.pow_apply]
    set u := 1 - cos x / sin x with hu
    have hsum := aux_psh_sum_identity (m + 1) u
    rw [hu, sub_sub_cancel, ← hu] at hsum
    have hsumEq : ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) * u ^ k
        = (1 - (((m + 1 : ℕ) : ℝ) + 1) * u ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * u ^ (m + 1 + 1))
          / (cos x / sin x) ^ 2 :=
      eq_div_of_mul_eq (pow_ne_zero 2 (div_ne_zero hc.ne' hs.ne')) hsum
    rw [hsumEq, hu, Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four,
      show sin x * (√2 / 2) - cos x * (√2 / 2) = √2 / 2 * (sin x - cos x) by ring, mul_pow]
    have h2 : (√2 / 2) ^ m = 2 / √2 ^ (m + 2) := by
      rw [eq_div_iff (by positivity)]
      have hs2 : √2 / 2 * √2 = 1 := by
        rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]; norm_num
      calc (√2 / 2) ^ m * √2 ^ (m + 2) = (√2 / 2 * √2) ^ m * √2 ^ 2 := by ring
        _ = 2 := by rw [hs2, one_pow, one_mul, Real.sq_sqrt (by norm_num)]
    have hs' : sin x ≠ 0 := hs.ne'
    have hc' : cos x ≠ 0 := hc.ne'
    have hm1' : (m : ℝ) + 2 - 1 ≠ 0 := by
      rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]; positivity
    rw [h2, show 1 - cos x / sin x = (sin x - cos x) / sin x by field_simp]
    simp only [div_pow]
    push_cast
    field_simp
    ring
set_option maxHeartbeats 1600000 in
theorem psiQ_mono {d : ℕ} (hd : 1 ≤ d) : MonotoneOn (psiQ d) (Ico (π / 4) (π / 2)) := by
  intro x hx y hy hxy
  have hpi := Real.pi_pos
  have hsx : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hsy : 0 < sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
  have hcx : 0 ≤ cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2.le⟩
  have hcot : cos y / sin y ≤ cos x / sin x := by
    rw [div_le_div_iff₀ hsy hsx]
    have h1 : cos y ≤ cos x :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hy.2]) hxy
    have h2 : sin x ≤ sin y :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) hy.2.le hxy
    exact mul_le_mul h1 h2 hsx.le hcx
  have hu0 : 0 ≤ 1 - cos x / sin x := by
    rw [sub_nonneg, div_le_one hsx, ← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.2]) hx.2.le (by linarith [hx.1])
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold psiQ
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) hd1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 (by linarith) k) (by positivity)
set_option maxHeartbeats 1600000 in
theorem psiG_pos {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x < π / 2)
    (hq : 0 < psiG d (π / 4)) : 0 < psiG d x := by
  have hpi := Real.pi_pos
  have hK := K_pos d
  have hcont := continuous_psiG d
  have hd1 : 1 ≤ d := by omega
  by_cases hlam : 0 < K d * psiQ d x - (2 - K d)
  · have hanti : StrictAntiOn (psiG d) (Icc x (π / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun y hy => ?_
      rw [interior_Icc] at hy
      rw [(hasDerivAt_psiG hd (by linarith [hy.1]) hy.2).deriv]
      have hsy : 0 < sin y ^ (d - 2) :=
        pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])) _
      have hQ : psiQ d x ≤ psiQ d y := psiQ_mono hd1 ⟨h0, h1⟩ ⟨by linarith [hy.1], hy.2⟩ hy.1.le
      have : (2 - K d) - K d * psiQ d y < 0 := by
        nlinarith [mul_le_mul_of_nonneg_left hQ hK.le]
      exact mul_neg_of_pos_of_neg hsy this
    have := hanti ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1
    rwa [psiG_half_pi hd] at this
  · rw [not_lt] at hlam
    have hmono : MonotoneOn (psiG d) (Icc (π / 4) x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn (fun y hy => ?_)
        fun y hy => ?_
      · rw [interior_Icc] at hy
        exact (hasDerivAt_psiG hd (by linarith [hy.1]) (by linarith [hy.2])).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc] at hy
        rw [(hasDerivAt_psiG hd (by linarith [hy.1]) (by linarith [hy.2])).deriv]
        have hsy : 0 ≤ sin y ^ (d - 2) :=
          pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1])
            (by linarith [hy.2])) _
        have hQ : psiQ d y ≤ psiQ d x :=
          psiQ_mono hd1 ⟨hy.1.le, by linarith [hy.2]⟩ ⟨h0, h1⟩ hy.2.le
        have : 0 ≤ (2 - K d) - K d * psiQ d y := by
          nlinarith [mul_le_mul_of_nonneg_left hQ hK.le]
        exact mul_nonneg hsy this
    exact hq.trans_le (hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0)
end WallCore.AllD
end
end
section
open Real WallCore Set
noncomputable section
namespace WallCore.AllD
set_option maxHeartbeats 1600000 in
theorem Psi1_pos_aux {d : ℕ} (hd : 3 ≤ d) : ∀ x ∈ Ico (0 : ℝ) (π / 2), 0 < Psi1 d x := by
  intro x hx
  have hpi := Real.pi_pos
  have hd2 : 2 ≤ d := by omega
  have h0 : 0 < Psi1 d 0 := by
    refine lt_of_lt_of_le ?_ (Psi1_zero_ge hd2)
    have h1 : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_pos (mul_pos (by linarith) (K_pos d)) (by linarith)
  rcases le_or_gt x (π / 4) with hq | hq
  · exact h0.trans_le (Psi1_zero_le_of_le_quarter hd hx.1 hq)
  · rw [Psi1_eq_psiG hd2 hq.le hx.2]
    refine psiG_pos hd2 hq.le hx.2 ?_
    rw [← Psi1_eq_psiG hd2 le_rfl (by linarith)]
    exact h0.trans_le (Psi1_zero_le_of_le_quarter hd (by positivity) le_rfl)
end WallCore.AllD
end
end
open MeasureTheory Metric Set InnerProductGeometry
open scoped Real Pointwise RealInnerProductSpace
open WallCore
set_option maxHeartbeats 1600000 in
theorem OMA.wallBound : OMA.R_wpc_sausage_conjecture_R3_H3_R1.H1 := by
  classical
  intro d hd C hp hcol
  dsimp only
  intro c hc
  have hΨ : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ Psi1 d x := by
    intro x hx
    rcases hx.2.lt_or_eq with h | h
    · exact (WallCore.AllD.Psi1_pos_aux (by omega) x ⟨hx.1, h⟩).le
    · rw [h, Psi1_half_pi]
  have hmono : Mcap d c (nearClaimants C c) ≤ Mcap d c (claimants C c) := by
    apply Mcap_mono_far (by omega) hΨ c (nearClaimants_subset C c)
    · intro b hb
      exact hp b (claimants_subset C c hb) c hc (Finset.mem_filter.mp hb).2.2.1
    · intro b hb hn
      by_contra hh
      exact hn (Finset.mem_filter.mpr ⟨hb, lt_of_not_ge hh⟩)
  have h := hmono.trans (mu_ge_Mcap (by omega) hp hc)
  rw [nearClaimants_eq (by omega) hp hc] at h
  exact h
end
open MeasureTheory Metric Set
open scoped Real RealInnerProductSpace
noncomputable section
namespace Sausage.Axis
def threshold (k : ℕ) : ℝ := 2 * (k : ℝ) / ((k : ℝ) + 1)
def cut (q m : ℝ) := π / 2 - Real.arctan (q * m)
def ray (n : ℕ) (q : ℝ) (g : ℝ → ℝ) (m : ℝ) :=
  ∫ x in (0 : ℝ)..cut q m, g x * Real.sin x ^ (n-2)
inductive Good : ℕ → ℕ → ℝ → (ℝ → ℝ) → Prop
  | done {n k a f} (h : ∀ m : ℝ, 0 ≤ m → 0 ≤ f m) : Good n k a f
  | step {n k a f} (hn : 2 ≤ n) (hm : Measurable f)
      (hb : ∃ B : ℝ, ∀ m : ℝ, 0 ≤ m → |f m| ≤ B)
      (h0 : 0 ≤ f 0)
      (hhi : ∀ q : ℝ, 0 < q → threshold (k+2) ≤ a + q^2 → 0 ≤ f (1/q))
      (child : ∀ q : ℝ, 0 < q → threshold (k+1) ≤ a + q^2 → a + q^2 < threshold (k+2) →
        Good (n-1) (k+1) (a+q^2) (ray n q (fun x => f (Real.cos x / q)))) :
      Good n k a f
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def peak (P : Finset V) (u : V) : ℝ := P.fold max 0 (fun p => ⟪u,p⟫)
def Wins (P : Finset V) (p u : V) : Prop :=
  0 < ⟪u,p⟫ ∧ ∀ b ∈ P, b ≠ p → ⟪u,b⟫ < ⟪u,p⟫
def SeparatedRows (k : ℕ) (a : ℝ) (P : Finset V) : Prop :=
  ∀ x : V, ∀ S : Finset V, S ⊆ P → (∀ p ∈ S, 1 ≤ ⟪x,p⟫) →
    threshold (k + S.card) ≤ a + ‖x‖ ^ 2
def axis (p : V) := ‖p‖⁻¹ • p
def Interior (P : Finset V) (p : V) :=
  ∀ b ∈ P, b ≠ p → ⟪(1/‖p‖) • axis p,b⟫ < 1
end Sausage.Axis
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped Real RealInnerProductSpace ENNReal
noncomputable section
namespace Sausage
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
set_option maxHeartbeats 1600000 in
theorem integral_sin_pow_pos (d : ℕ) :
    0 < ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) :=
  _root_.integral_sin_pow_pos (d - 2)
def omegaOf (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] : Measure (sphere (0 : V) 1) :=
  ((volume : Measure V).toSphere univ)⁻¹ • (volume : Measure V).toSphere
def geod (η w : V) (x : ℝ) : V := Real.cos x • η + Real.sin x • w
instance omegaOf_isFiniteMeasure : IsFiniteMeasure (omegaOf V) := by
  unfold omegaOf
  infer_instance
set_option maxHeartbeats 1600000 in
theorem lintegral_omegaOf (f : sphere (0 : V) 1 → ℝ≥0∞) :
    ∫⁻ u, f u ∂(omegaOf V) =
      ((volume : Measure V).toSphere univ)⁻¹ * ∫⁻ u, f u ∂((volume : Measure V).toSphere) := by
  unfold omegaOf
  rw [lintegral_smul_measure, smul_eq_mul]
set_option maxHeartbeats 1600000 in
theorem lintegral_eq_lintegral_toSphere {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [Nontrivial W] {h : W → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ y, h y = ∫⁻ u, (∫⁻ r in Ioi (0 : ℝ),
      h (r • (u : W)) * ENNReal.ofReal (r ^ (Module.finrank ℝ W - 1)))
        ∂((volume : Measure W).toSphere) := by
  have hmp := (volume : Measure W).measurePreserving_homeomorphUnitSphereProd
  have hm : Measurable fun p : sphere (0 : W) 1 × Ioi (0 : ℝ) => h (p.2.1 • (p.1 : W)) :=
    hh.comp (by fun_prop)
  calc ∫⁻ y, h y = ∫⁻ x : ({(0 : W)}ᶜ : Set W), h x ∂((volume : Measure W).comap (↑)) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ p, h (p.2.1 • (p.1 : W)) ∂((volume : Measure W).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ W - 1))) := by
        rw [← hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
        refine lintegral_congr fun x => ?_
        have hx : (x : W) ≠ 0 := x.2
        simp [smul_smul, norm_ne_zero_iff.2 hx]
    _ = ∫⁻ u, ∫⁻ r, h (r.1 • (u : W)) ∂(Measure.volumeIoiPow (Module.finrank ℝ W - 1))
          ∂((volume : Measure W).toSphere) := lintegral_prod _ hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun u => ?_
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
          (g := fun r : Ioi (0 : ℝ) => h (r.1 • (u : W))) (hh.comp (by fun_prop)),
          ← lintegral_subtype_comap measurableSet_Ioi]
        refine lintegral_congr fun r => ?_
        simp only [Pi.mul_apply]
        exact mul_comm _ _
def splitEquiv (η : V) (hη : η ≠ 0) : (ℝ × (ℝ ∙ η)ᗮ) ≃L[ℝ] V :=
  (((LinearEquiv.toSpanNonzeroSingleton ℝ (V) η hη).prodCongr
    (LinearEquiv.refl ℝ (ℝ ∙ η)ᗮ)).trans
    (Submodule.prodEquivOfIsCompl (ℝ ∙ η) (ℝ ∙ η)ᗮ
      (Submodule.isCompl_orthogonal (ℝ ∙ η)))).toContinuousLinearEquiv
set_option maxHeartbeats 1600000 in
theorem splitEquiv_apply (η : V) (hη : η ≠ 0) (t : ℝ) (y : (ℝ ∙ η)ᗮ) :
    splitEquiv η hη (t, y) = t • η + (y : V) := by
  simp only [splitEquiv, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, Submodule.coe_prodEquivOfIsCompl',
    LinearEquiv.toSpanNonzeroSingleton_apply]
set_option maxHeartbeats 1600000 in
theorem exists_map_splitEquiv_eq_smul (η : V) (hη : η ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ)).map (splitEquiv η hη) =
        c • (volume : Measure (V)) := by
  set μ' := ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ)).map (splitEquiv η hη)
  have : μ'.IsAddHaarMeasure := (splitEquiv η hη).isAddHaarMeasure_map _
  have h := Measure.isAddLeftInvariant_eq_smul μ' (volume : Measure (V))
  refine ⟨(Measure.addHaarScalarFactor μ' volume : ℝ≥0∞), ?_, ENNReal.coe_ne_top, ?_⟩
  · exact ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ' _).ne'
  · conv_lhs => rw [h]
    ext s _
    simp
set_option maxHeartbeats 1600000 in
theorem lintegral_halfplane_polar (n : ℕ) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t, ∫⁻ r in Ioi (0 : ℝ), G (t, r) * ENNReal.ofReal (r ^ n) =
      ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) π,
        G (ρ * Real.cos θ, ρ * Real.sin θ) * ENNReal.ofReal (ρ ^ (n + 1) * Real.sin θ ^ n) := by
  set f : ℝ × ℝ → ℝ≥0∞ :=
    {q : ℝ × ℝ | 0 < q.2}.indicator (fun q => G q * ENNReal.ofReal (q.2 ^ n)) with hf
  have hfm : Measurable f :=
    (hG.mul (by fun_prop)).indicator (measurableSet_lt measurable_const measurable_snd)
  set K : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioo (0 : ℝ) π with hK
  set k : ℝ × ℝ → ℝ≥0∞ := K.indicator (fun p => G (p.1 * Real.cos p.2, p.1 * Real.sin p.2) *
    ENNReal.ofReal (p.1 ^ (n + 1) * Real.sin p.2 ^ n)) with hk
  have hkm : Measurable k :=
    (hG.comp (by fun_prop)).mul (by fun_prop) |>.indicator (measurable_snd measurableSet_Ioo)
  have key : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • f (polarCoord.symm p) = k p := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    simp only [mem_Ioi] at hρ
    simp only [mem_Ioo] at hθ
    simp only [polarCoord_symm_apply, hf, hk, hK, smul_eq_mul, indicator, mem_ofPred_eq,
      mem_preimage, mem_Ioo]
    rcases le_or_gt θ 0 with hθ0 | hθ0
    · have hs : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ0 hθ.1.le
      have h1 : ¬ 0 < ρ * Real.sin θ := not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hρ.le hs)
      have h2 : ¬ (0 < θ ∧ θ < π) := fun h => absurd h.1 (not_lt.2 hθ0)
      simp [h1, h2]
    · have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ.2
      have h1 : 0 < ρ * Real.sin θ := mul_pos hρ hs
      simp only [h1, hθ0, hθ.2, and_self, ↓reduceIte]
      rw [← mul_assoc, mul_comm (ENNReal.ofReal ρ), mul_assoc, ← ENNReal.ofReal_mul hρ.le]
      congr 2
      ring
  calc ∫⁻ t, ∫⁻ r in Ioi (0 : ℝ), G (t, r) * ENNReal.ofReal (r ^ n)
      = ∫⁻ t, ∫⁻ r, f (t, r) := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_indicator measurableSet_Ioi]
        rfl
    _ = ∫⁻ q, f q := by rw [Measure.volume_eq_prod, lintegral_prod _ hfm.aemeasurable]
    _ = ∫⁻ p in polarCoord.target, k p := by
        rw [← lintegral_comp_polarCoord_symm f]
        exact setLIntegral_congr_fun polarCoord.open_target.measurableSet key
    _ = ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, k (ρ, θ) := by
        rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ hkm.aemeasurable]
    _ = _ := by
        refine lintegral_congr fun ρ => ?_
        have h1 : ∀ θ, k (ρ, θ) = (Ioo (0 : ℝ) π).indicator (fun θ =>
            G (ρ * Real.cos θ, ρ * Real.sin θ) * ENNReal.ofReal (ρ ^ (n + 1) * Real.sin θ ^ n))
            θ := fun θ => rfl
        simp_rw [h1]
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.2 (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)]
set_option maxHeartbeats 1600000 in
theorem inner_geod_geod {η w : V} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) (x y : ℝ) :
    ⟪geod η w x, geod η w y⟫ = Real.cos (x - y) := by
  simp only [geod, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hη, hw, hηw, real_inner_comm η w, Real.cos_sub]
  ring
set_option maxHeartbeats 1600000 in
theorem norm_geod {η w : V} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) (x : ℝ) :
    ‖geod η w x‖ = 1 := by
  have h := inner_geod_geod hη hw hηw x x
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (geod η w x)]
set_option maxHeartbeats 1600000 in
theorem inner_orthogonal_singleton {η : V} (w : (ℝ ∙ η)ᗮ) : ⟪η, (w : V)⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
set_option maxHeartbeats 1600000 in
theorem norm_geod_of_mem_sphere {η : V} (hη : ‖η‖ = 1) (w : sphere (0 : (ℝ ∙ η)ᗮ) 1) (x : ℝ) :
    ‖geod η (w : V) x‖ = 1 :=
  norm_geod hη (by rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere w)
    (inner_orthogonal_singleton (w : (ℝ ∙ η)ᗮ)) x
def geodPolar (η : V) (hη : ‖η‖ = 1) :
    sphere (0 : (ℝ ∙ η)ᗮ) 1 × ℝ → sphere (0 : V) 1 :=
  fun p => ⟨geod η (p.1 : V) p.2, by
    rw [mem_sphere_zero_iff_norm]; exact norm_geod_of_mem_sphere hη p.1 p.2⟩
set_option maxHeartbeats 1600000 in
theorem coe_geodPolar {η : V} (hη : ‖η‖ = 1) (p : sphere (0 : (ℝ ∙ η)ᗮ) 1 × ℝ) :
    ((geodPolar η hη p : sphere (0 : V) 1) : V) = geod η (p.1 : V) p.2 := rfl
set_option maxHeartbeats 1600000 in
theorem continuous_geodPolar {η : V} (hη : ‖η‖ = 1) : Continuous (geodPolar η hη) := by
  refine Continuous.subtype_mk ?_ _
  show Continuous fun p : sphere (0 : (ℝ ∙ η)ᗮ) 1 × ℝ => geod η ((p.1 : (ℝ ∙ η)ᗮ) : V) p.2
  unfold geod
  fun_prop
set_option maxHeartbeats 1600000 in
theorem measurable_geodPolar {η : V} (hη : ‖η‖ = 1) : Measurable (geodPolar η hη) :=
  (continuous_geodPolar hη).measurable
def angleLaw (d : ℕ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioo 0 π)).withDensity fun x =>
    ENNReal.ofReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2))
set_option maxHeartbeats 1600000 in
private lemma aux_gp_lintegral_Ioo {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  exact (ae_restrict_iff' measurableSet_Ioo).2
    (Filter.Eventually.of_forall fun x hx => h0 x (Ioo_subset_Icc_self hx))
set_option maxHeartbeats 1600000 in
private lemma aux_gp_lintegral_sin_pow (d : ℕ) :
    ∫⁻ x in Ioo (0 : ℝ) π, ENNReal.ofReal (Real.sin x ^ (d - 2)) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..π, Real.sin x ^ (d - 2)) :=
  aux_gp_lintegral_Ioo Real.pi_pos.le (Real.continuous_sin.pow _)
    fun _ hx => pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2) _
set_option maxHeartbeats 1600000 in
theorem angleLaw_univ (d : ℕ) : angleLaw d univ = 1 := by
  have hI := integral_sin_pow_pos d
  rw [angleLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    aux_gp_lintegral_Ioo Real.pi_pos.le (f := fun x => Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π,
      Real.sin t ^ (d - 2)) ((Real.continuous_sin.pow _).div_const _) fun x hx =>
      div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2) _) hI.le,
    intervalIntegral.integral_div, div_self hI.ne', ENNReal.ofReal_one]
instance angleLaw_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (angleLaw d) :=
  ⟨angleLaw_univ d⟩
set_option maxHeartbeats 1600000 in
theorem lintegral_angleLaw (d : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(angleLaw d) = ∫⁻ x in Ioo (0 : ℝ) π,
      f x * ENNReal.ofReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) := by
  unfold angleLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  simp only [Pi.mul_apply, mul_comm]
private def aux_gp_proj (η : V) (hη : ‖η‖ = 1) (x : V) : sphere (0 : V) 1 := by
  classical
  exact ⟨if x = 0 then η else ‖x‖⁻¹ • x, by
    split_ifs with hx
    · rwa [mem_sphere_zero_iff_norm]
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩
set_option maxHeartbeats 1600000 in
private lemma aux_gp_measurable_proj {η : V} (hη : ‖η‖ = 1) :
    Measurable (aux_gp_proj η hη) :=
  Measurable.subtype_mk
    (Measurable.ite (measurableSet_singleton (0 : V)) measurable_const (by fun_prop))
set_option maxHeartbeats 1600000 in
private lemma aux_gp_proj_smul {η : V} (hη : ‖η‖ = 1) {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : V) 1) : aux_gp_proj η hη (r • (u : V)) = u := by
  have hu : ‖(u : V)‖ = 1 := norm_eq_of_mem_sphere u
  have hne : r • (u : V) ≠ 0 := smul_ne_zero hr.ne' (by rintro h; simp [h] at hu)
  apply Subtype.ext
  simp only [aux_gp_proj, hne, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu,
    mul_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
private def aux_gp_g (η : V) (hη : ‖η‖ = 1) (F : sphere (0 : V) 1 → ℝ≥0∞)
    (x : V) : ℝ≥0∞ :=
  (Ioo (0 : ℝ) 1).indicator 1 ‖x‖ * F (aux_gp_proj η hη x)
set_option maxHeartbeats 1600000 in
private lemma aux_gp_measurable_g {η : V} (hη : ‖η‖ = 1)
    {F : sphere (0 : V) 1 → ℝ≥0∞} (hF : Measurable F) : Measurable (aux_gp_g η hη F) :=
  ((measurable_one.indicator measurableSet_Ioo).comp measurable_norm).mul
    (hF.comp (aux_gp_measurable_proj hη))
set_option maxHeartbeats 1600000 in
private lemma aux_gp_g_smul {η : V} (hη : ‖η‖ = 1) (F : sphere (0 : V) 1 → ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) (u : sphere (0 : V) 1) :
    aux_gp_g η hη F (r • (u : V)) = (Ioo (0 : ℝ) 1).indicator 1 r * F u := by
  rw [aux_gp_g, aux_gp_proj_smul hη hr, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    norm_eq_of_mem_sphere u, mul_one]
set_option maxHeartbeats 1600000 in
private lemma aux_gp_J (d : ℕ) :
    (∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1))) ≠ 0 ∧
    (∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1))) ≠ ⊤ := by
  have h1 : ∀ r : ℝ, (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1)) =
      (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ (d - 1))) r := by
    intro r
    by_cases hr : r ∈ Ioo (0 : ℝ) 1 <;> simp [hr]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 Ioo_subset_Ioi_self,
    aux_gp_lintegral_Ioo zero_le_one (continuous_pow _) fun x hx => pow_nonneg hx.1 _,
    integral_pow]
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  positivity
set_option maxHeartbeats 1600000 in
private lemma aux_gp_core (hd : 2 ≤ (Module.finrank ℝ V)) {η : V} (hη : ‖η‖ = 1) (hη0 : η ≠ 0)
    {c : ℝ≥0∞} (hc : ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ)).map
      (splitEquiv η hη0) = c • (volume : Measure (V)))
    {F : sphere (0 : V) 1 → ℝ≥0∞} (hF : Measurable F) :
    c * ∫⁻ u, F u ∂((volume : Measure (V)).toSphere) =
      ∫⁻ w, (∫⁻ θ in Ioo (0 : ℝ) π, F (geodPolar η hη (w, θ)) *
        ENNReal.ofReal (Real.sin θ ^ ((Module.finrank ℝ V) - 2))) ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
  have hfr : Module.finrank ℝ (ℝ ∙ η)ᗮ = (Module.finrank ℝ V) - 1 := by
    have : Fact (Module.finrank ℝ (V) = ((Module.finrank ℝ V) - 1) + 1) :=
      ⟨by omega⟩
    exact Submodule.finrank_orthogonal_span_singleton hη0
  have : Nontrivial (ℝ ∙ η)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial (V) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set g := aux_gp_g η hη F with hgdef
  have hg : Measurable g := aux_gp_measurable_g hη hF
  set J := ∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ ((Module.finrank ℝ V) - 1))
    with hJdef
  obtain ⟨hJ0, hJtop⟩ := aux_gp_J (Module.finrank ℝ V)
  have hind : Measurable fun r : ℝ =>
      (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ ((Module.finrank ℝ V) - 1)) :=
    (measurable_one.indicator measurableSet_Ioo).mul (by fun_prop)
  set Φ : sphere (0 : (ℝ ∙ η)ᗮ) 1 → ℝ≥0∞ := fun w => ∫⁻ θ in Ioo (0 : ℝ) π,
    F (geodPolar η hη (w, θ)) * ENNReal.ofReal (Real.sin θ ^ ((Module.finrank ℝ V) - 2)) with hΦdef
  have hFθ : Measurable fun p : sphere (0 : (ℝ ∙ η)ᗮ) 1 × ℝ =>
      F (geodPolar η hη p) * ENNReal.ofReal (Real.sin p.2 ^ ((Module.finrank ℝ V) - 2)) :=
    (hF.comp (measurable_geodPolar hη)).mul
      (((Real.continuous_sin.pow ((Module.finrank ℝ V) - 2)).measurable.comp measurable_snd).ennreal_ofReal)
  have hΦ : Measurable Φ := hFθ.lintegral_prod_right'
  have hb : ∫⁻ x, g x = (∫⁻ u, F u ∂((volume : Measure (V)).toSphere)) * J := by
    rw [lintegral_eq_lintegral_toSphere hg,
      ← lintegral_mul_const _ hF]
    refine lintegral_congr fun u => ?_
    rw [hJdef, ← lintegral_const_mul _ hind]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [hgdef, aux_gp_g_smul hη F hr u]
    ring
  have hswap := (Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioi 0))
    (f := fun q : (ℝ × sphere (0 : (ℝ ∙ η)ᗮ) 1) × ℝ =>
      g (q.1.1 • η + q.2 • ((q.1.2 : (ℝ ∙ η)ᗮ) : V)) * ENNReal.ofReal (q.2 ^ ((Module.finrank ℝ V) - 2)))
    ((hg.comp (by fun_prop)).mul (by fun_prop))).aemeasurable
    (μ := (volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ).toSphere)
  have hc' : c * ∫⁻ x, g x = J * ∫⁻ w, Φ w ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
    calc c * ∫⁻ x, g x = ∫⁻ x, g x ∂(c • (volume : Measure (V))) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = ∫⁻ p, g (splitEquiv η hη0 p) ∂((volume : Measure ℝ).prod
            (volume : Measure (ℝ ∙ η)ᗮ)) := by
          rw [← hc, lintegral_map hg (splitEquiv η hη0).continuous.measurable]
      _ = ∫⁻ t : ℝ, ∫⁻ y : (ℝ ∙ η)ᗮ, g (t • η + (y : V)) := by
          rw [lintegral_prod (fun p => g (splitEquiv η hη0 p))
            (hg.comp (splitEquiv η hη0).continuous.measurable).aemeasurable]
          simp only [splitEquiv_apply]
      _ = ∫⁻ t : ℝ, ∫⁻ w, (∫⁻ r in Ioi (0 : ℝ), g (t • η + r • ((w : (ℝ ∙ η)ᗮ) : V)) *
            ENNReal.ofReal (r ^ ((Module.finrank ℝ V) - 2))) ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
          refine lintegral_congr fun t => ?_
          rw [lintegral_eq_lintegral_toSphere (h := fun y : (ℝ ∙ η)ᗮ => g (t • η + (y : V)))
            (hg.comp (by fun_prop)), hfr, Nat.sub_sub]
          simp only [Submodule.coe_smul]
      _ = ∫⁻ w, (∫⁻ t : ℝ, ∫⁻ r in Ioi (0 : ℝ), g (t • η + r • ((w : (ℝ ∙ η)ᗮ) : V)) *
            ENNReal.ofReal (r ^ ((Module.finrank ℝ V) - 2))) ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
          refine lintegral_lintegral_swap ?_
          exact hswap
      _ = ∫⁻ w, (∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) π,
            g ((ρ * Real.cos θ) • η + (ρ * Real.sin θ) • ((w : (ℝ ∙ η)ᗮ) : V)) *
            ENNReal.ofReal (ρ ^ ((Module.finrank ℝ V) - 2 + 1) * Real.sin θ ^ ((Module.finrank ℝ V) - 2)))
            ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
          refine lintegral_congr fun w => ?_
          exact lintegral_halfplane_polar ((Module.finrank ℝ V) - 2)
            (G := fun q => g (q.1 • η + q.2 • ((w : (ℝ ∙ η)ᗮ) : V))) (hg.comp (by fun_prop))
      _ = ∫⁻ w, J * Φ w ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
          refine lintegral_congr fun w => ?_
          rw [hJdef, ← lintegral_mul_const _ hind]
          refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
          have hθm : Measurable fun θ : ℝ =>
              F (geodPolar η hη (w, θ)) * ENNReal.ofReal (Real.sin θ ^ ((Module.finrank ℝ V) - 2)) :=
            hFθ.comp measurable_prodMk_left
          rw [hΦdef]
          beta_reduce
          rw [← lintegral_const_mul _ hθm]
          refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
          have harg : (ρ * Real.cos θ) • η + (ρ * Real.sin θ) • ((w : (ℝ ∙ η)ᗮ) : V) =
              ρ • ((geodPolar η hη (w, θ) : sphere (0 : V) 1) : V) := by
            rw [coe_geodPolar, geod, smul_add, smul_smul, smul_smul]
          rw [harg, hgdef, aux_gp_g_smul hη F hρ, show (Module.finrank ℝ V) - 2 + 1 = (Module.finrank ℝ V) - 1 by omega,
            ENNReal.ofReal_mul (pow_nonneg (le_of_lt hρ) _)]
          ring
      _ = J * ∫⁻ w, Φ w ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := lintegral_const_mul _ hΦ
  have h := hc'
  rw [hb, ← mul_assoc, mul_comm J] at h
  exact (ENNReal.mul_left_inj hJ0 hJtop).1 h
set_option maxHeartbeats 1600000 in
theorem lintegral_omega_eq_geodPolar (hd : 2 ≤ (Module.finrank ℝ V)) {η : V} (hη : ‖η‖ = 1)
    {F : sphere (0 : V) 1 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂(omegaOf V) =
      ∫⁻ w, (∫⁻ x in Ioo (0 : ℝ) π, F (geodPolar η hη (w, x)) *
        ENNReal.ofReal (Real.sin x ^ ((Module.finrank ℝ V) - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ ((Module.finrank ℝ V) - 2)))
        ∂(omegaOf (ℝ ∙ η)ᗮ) := by
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  obtain ⟨c, hc0, hctop, hc⟩ := exists_map_splitEquiv_eq_smul η hη0
  have hfr : Module.finrank ℝ (ℝ ∙ η)ᗮ = (Module.finrank ℝ V) - 1 := by
    have : Fact (Module.finrank ℝ (V) = ((Module.finrank ℝ V) - 1) + 1) :=
      ⟨by omega⟩
    exact Submodule.finrank_orthogonal_span_singleton hη0
  have : Nontrivial (ℝ ∙ η)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial (V) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hI : 0 < ∫ t in (0 : ℝ)..π, Real.sin t ^ ((Module.finrank ℝ V) - 2) := integral_sin_pow_pos (Module.finrank ℝ V)
  have hi0 : ENNReal.ofReal (∫ t in (0 : ℝ)..π, Real.sin t ^ ((Module.finrank ℝ V) - 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hI).ne'
  have hitop : ENNReal.ofReal (∫ t in (0 : ℝ)..π, Real.sin t ^ ((Module.finrank ℝ V) - 2)) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have h1 := aux_gp_core hd hη hη0 hc hF
  have h2 := aux_gp_core hd hη hη0 hc (F := fun _ => 1) measurable_const
  simp only [one_mul, lintegral_one, aux_gp_lintegral_sin_pow, lintegral_const] at h2
  have hinner : ∀ w : sphere (0 : (ℝ ∙ η)ᗮ) 1, ∫⁻ x in Ioo (0 : ℝ) π, F (geodPolar η hη (w, x)) *
      ENNReal.ofReal (Real.sin x ^ ((Module.finrank ℝ V) - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ ((Module.finrank ℝ V) - 2)) =
      (∫⁻ x in Ioo (0 : ℝ) π, F (geodPolar η hη (w, x)) * ENNReal.ofReal (Real.sin x ^ ((Module.finrank ℝ V) - 2))) *
        (ENNReal.ofReal (∫ t in (0 : ℝ)..π, Real.sin t ^ ((Module.finrank ℝ V) - 2)))⁻¹ := by
    intro w
    rw [← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hi0)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_div_of_pos hI, div_eq_mul_inv, mul_assoc]
  simp_rw [hinner]
  rw [lintegral_omegaOf, lintegral_omegaOf,
    lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hi0), ← h1]
  set a := (volume : Measure (V)).toSphere univ
  set b := (volume : Measure (ℝ ∙ η)ᗮ).toSphere univ
  set i := ENNReal.ofReal (∫ t in (0 : ℝ)..π, Real.sin t ^ ((Module.finrank ℝ V) - 2))
  have hb0 : b ≠ 0 := fun h => (volume : Measure (ℝ ∙ η)ᗮ).toSphere_ne_zero
    (Measure.measure_univ_eq_zero.1 h)
  have hbtop : b ≠ ⊤ := measure_ne_top _ _
  have key : b⁻¹ * c * i⁻¹ = a⁻¹ := by
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [show b⁻¹ * c * i⁻¹ * a = b⁻¹ * i⁻¹ * (c * a) by ring, h2,
      show b⁻¹ * i⁻¹ * (i * b) = (b⁻¹ * b) * (i⁻¹ * i) by ring,
      ENNReal.inv_mul_cancel hb0 hbtop, ENNReal.inv_mul_cancel hi0 hitop, one_mul]
  rw [← key]
  ring
set_option maxHeartbeats 1600000 in
theorem omega_eq_map_geodPolar (hd : 2 ≤ (Module.finrank ℝ V)) {η : V} (hη : ‖η‖ = 1) :
    omegaOf V = ((omegaOf (ℝ ∙ η)ᗮ).prod (angleLaw (Module.finrank ℝ V))).map (geodPolar η hη) := by
  ext A hA
  rw [Measure.map_apply (measurable_geodPolar hη) hA, ← lintegral_indicator_one hA,
    lintegral_omega_eq_geodPolar hd hη (measurable_one.indicator hA),
    ← lintegral_indicator_one (hA.preimage (measurable_geodPolar hη)),
    lintegral_prod _
      ((measurable_one.indicator (hA.preimage (measurable_geodPolar hη))).aemeasurable)]
  refine lintegral_congr fun w => ?_
  rw [lintegral_angleLaw (Module.finrank ℝ V)]
  · rfl
  · exact (measurable_one.indicator hA).comp
      ((measurable_geodPolar hη).comp (measurable_const.prodMk measurable_id))
set_option maxHeartbeats 1600000 in
theorem integrable_comp_geodPolar {η : V} (hη : ‖η‖ = 1) {F : sphere (0 : V) 1 → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ u, |F u| ≤ M) :
    Integrable (fun p => F (geodPolar η hη p)) ((omegaOf (ℝ ∙ η)ᗮ).prod (angleLaw (Module.finrank ℝ V))) :=
  Integrable.of_bound (hF.comp (measurable_geodPolar hη)).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hM _)
set_option maxHeartbeats 1600000 in
private lemma aux_gp_integral_angleLaw (d : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(angleLaw d) =
      (∫ x in (0 : ℝ)..π, f x * Real.sin x ^ (d - 2)) /
        ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) := by
  have hI := integral_sin_pow_pos d
  have hρ : Measurable fun x => Real.toNNReal
      (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) :=
    (((Real.continuous_sin.pow (d - 2)).div_const _).measurable).real_toNNReal
  have h : angleLaw d = ((volume : Measure ℝ).restrict (Ioo 0 π)).withDensity fun x =>
      ((Real.toNNReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) : NNReal) :
        ℝ≥0∞) := rfl
  rw [h, integral_withDensity_eq_integral_smul hρ]
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun x =>
    f x * Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) fun x hx => by
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _
        (div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le) _) hI.le)]
      ring]
  rw [integral_div, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
set_option maxHeartbeats 1600000 in
theorem integral_geodPolar (hd : 2 ≤ (Module.finrank ℝ V)) {η : V} (hη : ‖η‖ = 1)
    {F : sphere (0 : V) 1 → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ u, |F u| ≤ M) :
    ∫ u, F u ∂(omegaOf V) =
      ∫ w, (∫ x in (0 : ℝ)..π, F (geodPolar η hη (w, x)) * Real.sin x ^ ((Module.finrank ℝ V) - 2)) /
        (∫ t in (0 : ℝ)..π, Real.sin t ^ ((Module.finrank ℝ V) - 2)) ∂(omegaOf (ℝ ∙ η)ᗮ) := by
  rw [omega_eq_map_geodPolar hd hη, integral_map (measurable_geodPolar hη).aemeasurable
    hF.aestronglyMeasurable, integral_prod _ (integrable_comp_geodPolar hη hF hM)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => aux_gp_integral_angleLaw (Module.finrank ℝ V) _)
set_option maxHeartbeats 1600000 in
theorem integral_slice {n : ℕ} (hd : 2 ≤ n) (hn : Module.finrank ℝ V = n)
    {e : V} (he : ‖e‖ = 1) {F : V → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ u, ‖u‖ = 1 → |F u| ≤ M) :
    (∫ u : sphere (0 : V) 1, F u ∂(omegaOf V)) =
      (∫ w : sphere (0 : (ℝ ∙ e)ᗮ) 1,
        (∫ x in (0 : ℝ)..π,
          F (Real.cos x • e + Real.sin x • ((w : (ℝ ∙ e)ᗮ) : V)) *
            Real.sin x ^ (n - 2)) ∂(omegaOf (ℝ ∙ e)ᗮ)) /
        (∫ t in (0 : ℝ)..π, Real.sin t ^ (n - 2)) := by
  have h := integral_geodPolar (V := V) (by omega : 2 ≤ Module.finrank ℝ V) he
    (hF.comp measurable_subtype_coe)
    (fun u => hM u (mem_sphere_zero_iff_norm.mp u.property))
  simpa only [hn, geodPolar, geod, integral_div, Function.comp_apply] using h
end Sausage
end
end
open MeasureTheory Metric Set
open scoped Real RealInnerProductSpace
noncomputable section
namespace Sausage.Axis
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem norm_axis {p : V} (hp : p ≠ 0) : ‖axis p‖ = 1 := by
  simp [axis, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
lemma axis_scale (p : V) : ‖p‖ • axis p = p := by
  by_cases hp : p = 0
  · simp [hp]
  rw [axis, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]
lemma inner_axis_scale (u p : V) : ⟪u,p⟫ = ‖p‖ * ⟪u,axis p⟫ := by
  rw [← real_inner_smul_right, axis_scale]
lemma axis_recip {p : V} (hp : p ≠ 0) : ⟪(1/‖p‖) • axis p,p⟫ = 1 := by
  rw [real_inner_smul_left, inner_axis_scale, real_inner_self_eq_norm_sq, norm_axis hp]
  field_simp [norm_ne_zero_iff.mpr hp]
  <;> ring
lemma peak_nn (P : Finset V) (u : V) : 0 ≤ peak P u :=
  (Finset.le_fold_max _).mpr (Or.inl le_rfl)
lemma peak_upper {P : Finset V} {p : V} (hp : p ∈ P) (u : V) : ⟪u,p⟫ ≤ peak P u :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨p,hp,le_rfl⟩)
lemma peak_win {P : Finset V} {p u : V} (hp : p ∈ P) (hw : Wins P p u) :
    peak P u = ⟪u,p⟫ := by
  refine (Finset.fold_max_le _).mpr ⟨hw.1.le, fun b hb => ?_⟩ |>.antisymm (peak_upper hp u)
  by_cases h : b = p
  · rw [h]
  exact (hw.2 b hb h).le
lemma peak_continuous (P : Finset V) : Continuous (peak P) := by
  classical
  unfold peak
  induction P using Finset.induction_on with
  | empty => simp only [Finset.fold_empty]; exact continuous_const
  | insert a P ha ih =>
    simp only [Finset.fold_insert ha]
    exact (continuous_id.inner continuous_const).max ih
lemma row_radius {P : Finset V} {k : ℕ} {a : ℝ} (hs : SeparatedRows k a P)
    {p : V} (hp : p ∈ P) (hp0 : p ≠ 0) :
    threshold (k+1) ≤ a + (1/‖p‖)^2 := by
  have h := hs ((1/‖p‖) • axis p) {p} (Finset.singleton_subset_iff.mpr hp)
    (by simp only [Finset.mem_singleton, forall_eq, axis_recip hp0, le_refl])
  simpa [norm_smul, norm_axis hp0] using h
lemma row_interior {P : Finset V} {k : ℕ} {a : ℝ} (hs : SeparatedRows k a P)
    {p : V} (hp : p ∈ P) (hp0 : p ≠ 0) (h : a + (1/‖p‖)^2 < threshold (k+2)) :
    Interior P p := by
  classical
  intro b hb hne
  by_contra! hh
  have ht := hs ((1/‖p‖) • axis p) {b,p}
    (by simp [Finset.insert_subset_iff, hp, hb]) (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hh
      · exact (axis_recip hp0).ge)
  exact (not_le.mpr h) (by simpa [hne, norm_smul, norm_axis hp0] using ht)
variable [FiniteDimensional ℝ V]
open Classical in
def project (p b : V) : (ℝ ∙ axis p)ᗮ :=
  (1 - ⟪(1 / ‖p‖) • axis p,b⟫)⁻¹ • ((ℝ ∙ axis p)ᗮ.orthogonalProjectionOnto b)
open Classical in
def nextRows (P : Finset V) (p : V) : Finset (ℝ ∙ axis p)ᗮ :=
  (P.erase p).image (project p)
lemma orth_axis {e : V} (w : (ℝ ∙ e)ᗮ) : ⟪e, (w : V)⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
lemma inner_project (p b : V) (w : (ℝ ∙ axis p)ᗮ) :
    ⟪w,project p b⟫ = ⟪(w : V),b⟫ / (1 - ⟪(1/‖p‖) • axis p,b⟫) := by
  rw [project, real_inner_smul_right, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← div_eq_inv_mul]
lemma project_valid {P : Finset V} {k : ℕ} {a : ℝ} (hs : SeparatedRows k a P)
    {p : V} (hp : p ∈ P) (hp0 : p ≠ 0) (hint : Interior P p) :
    SeparatedRows (k+1) (a+(1/‖p‖)^2) (nextRows P p) := by
  classical
  intro x S hS hx
  have pre : ∀ b : S, ∃ z ∈ P.erase p, project p z = b := by
    intro b
    exact Finset.mem_image.mp (hS b.property)
  choose f hf he using pre
  have hfi : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    rw [← he i, ← he j, hij]
  let R := Finset.univ.image f
  have hpR : p ∉ R := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp (hf i)).1 hi
  have card : (insert p R).card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem hpR, show R = _ from rfl,
      Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_coe]
  let z := (1/‖p‖) • axis p + (x : V)
  have hz : ‖z‖^2 = (1/‖p‖)^2 + ‖x‖^2 := by
    rw [show z = _ from rfl, norm_add_sq_real, real_inner_smul_left, orth_axis x,
      norm_smul, norm_axis hp0, Submodule.norm_coe]
    simp
  have hsub : insert p R ⊆ P := by
    rw [Finset.insert_subset_iff]
    refine ⟨hp, fun b hb => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_of_mem_erase (hf i)
  have hbig : ∀ b ∈ insert p R, 1 ≤ ⟪z,b⟫ := by
    intro b hb
    rw [show z = _ from rfl, inner_add_left]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [axis_recip hp0, inner_axis_scale (x : V), real_inner_comm, orth_axis x]
      simp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp (hf i)
    have hr := hx i i.property
    rw [← he i, inner_project, le_div_iff₀ (sub_pos.mpr (hint _ hb hne))] at hr
    linarith
  have H := hs z _ hsub hbig
  rw [hz, card, show k + (S.card + 1) = k+1+S.card by omega, ← add_assoc] at H
  exact H
lemma angle_cut {x q m : ℝ} (hx : 0 < x) (hxp : x < π/2) :
    x < cut q m ↔ q*m < Real.cos x / Real.sin x := by
  have ht : Real.tan (π/2-x) = Real.cos x / Real.sin x := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  rw [← ht, ← Real.arctan_lt_arctan_iff (x := q*m), Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)]
  unfold cut
  constructor <;> intro h <;> linarith
lemma wins_iff {P : Finset V} {p : V} (hp : p ≠ 0) (hint : Interior P p)
    (w : (ℝ ∙ axis p)ᗮ) {x : ℝ} (hx : 0 < x) (hxp : x < π) :
    Wins P p (Real.cos x • axis p + Real.sin x • (w : V)) ↔
      x < cut (1/‖p‖) (peak (nextRows P p) w) := by
  classical
  let q := 1/‖p‖
  have hp' := norm_pos_iff.mpr hp
  have hq : 0 < q := by unfold q; positivity
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx hxp
  have hor : ⟪(w : V),axis p⟫ = 0 := by rw [real_inner_comm, orth_axis]
  have hax : ⟪Real.cos x • axis p + Real.sin x • (w : V),axis p⟫ = Real.cos x := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_axis hp, hor]
    ring
  unfold Wins
  rw [inner_axis_scale _ p, hax]
  by_cases hl : x < π/2
  · have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hl⟩
    rw [and_iff_right (mul_pos hp' hc), angle_cut hx hl, mul_comm (1/‖p‖),
      ← lt_div_iff₀ hq, peak, Finset.fold_max_lt, and_iff_right (div_pos (div_pos hc hs) hq)]
    have each : ∀ b ∈ P.erase p,
        ⟪w, project p b⟫ < Real.cos x / Real.sin x / q ↔
        ⟪Real.cos x • axis p + Real.sin x • (w : V), b⟫ < ‖p‖ * Real.cos x := by
      intro b hb
      obtain ⟨hne, hb'⟩ := Finset.mem_erase.mp hb
      rw [inner_project, div_lt_iff₀ (sub_pos.mpr (hint b hb' hne)), inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
      unfold q
      field_simp
      <;> constructor <;> intro h <;> linarith
    constructor
    · intro h b hb
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
      exact (each z hz).mpr (h z (Finset.mem_of_mem_erase hz) (Finset.mem_erase.mp hz).1)
    · intro h b hb hne
      have he := Finset.mem_erase.mpr ⟨hne,hb⟩
      exact (each b he).mp (h _ (Finset.mem_image_of_mem _ he))
  · have hc : Real.cos x ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
      (not_lt.mp hl) (by linarith [Real.pi_pos])
    have hc' : Real.arctan (1 / ‖p‖ * peak (nextRows P p) w) ≥ 0 :=
      Real.arctan_nonneg.mpr (mul_nonneg hq.le (peak_nn _ _))
    exact iff_of_false (fun h => not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hp'.le hc) h.1)
      (by unfold cut; linarith)
open scoped Pointwise
variable [MeasurableSpace V] [BorelSpace V]
theorem null_orth {v : V} (hv : v ≠ 0) :
    omegaOf V {u | ⟪(u : V), v⟫ = 0} = 0 := by
  have hS : MeasurableSet {u : sphere (0 : V) 1 | ⟪(u : V), v⟫ = 0} :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  rw [omegaOf, Measure.smul_apply, Measure.toSphere_apply' _ hS]
  have h0 : volume (Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : V) 1 → V) '' {u : sphere (0 : V) 1 | ⟪(u : V), v⟫ = 0}))
      = 0 := by
    refine measure_mono_null ?_
      (Measure.addHaar_submodule volume (LinearMap.ker (innerₛₗ ℝ v)) ?_)
    · intro x hx
      obtain ⟨r, -, y, ⟨u, hu, rfl⟩, rfl⟩ := Set.mem_smul.1 hx
      simp only [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply]
      rw [inner_smul_right, real_inner_comm]
      simp only [mem_ofPred_eq] at hu
      simp [hu]
    · intro h
      have hm : v ∈ LinearMap.ker (innerₛₗ ℝ v) := h ▸ Submodule.mem_top
      simp only [LinearMap.mem_ker, innerₛₗ_apply_apply, inner_self_eq_zero] at hm
      exact hv hm
  rw [h0]
  simp
lemma no_ties (P : Finset V) : ∀ᵐ u : sphere (0 : V) 1 ∂omegaOf V,
    ∀ p : P, ∀ b : P, (p : V) ≠ (b : V) → ⟪(u : V), (p : V)⟫ ≠ ⟪(u : V), (b : V)⟫ := by
  rw [ae_all_iff]
  intro p
  rw [ae_all_iff]
  intro b
  by_cases h : (p : V) = (b : V)
  · exact Filter.Eventually.of_forall fun u hh => False.elim (hh h)
  have hz : ∀ᵐ u : sphere (0 : V) 1 ∂omegaOf V, ⟪(u : V), (p : V) - (b : V)⟫ ≠ 0 := by
    rw [ae_iff]
    simpa using null_orth (sub_ne_zero.mpr h)
  filter_upwards [hz] with u hu
  rw [inner_sub_right, sub_ne_zero] at hu
  exact fun _ => hu
def piece (P : Finset V) (p : V) (g : ℝ → ℝ) : V → ℝ :=
  {u | Wins P p u}.indicator (fun u => g (Real.arccos ⟪u,axis p⟫))
lemma piece_on {P : Finset V} {p u : V} (h : Wins P p u) (g : ℝ → ℝ) :
    piece P p g u = g (Real.arccos ⟪u,axis p⟫) :=
  indicator_of_mem (show u ∈ {v | Wins P p v} from h) _
lemma piece_off {P : Finset V} {p u : V} (h : ¬ Wins P p u) (g : ℝ → ℝ) :
    piece P p g u = 0 :=
  indicator_of_notMem (show u ∉ {v | Wins P p v} from h) _
lemma piece_meas (P : Finset V) (p : V) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (piece P p g) := by
  have hs : IsOpen {u | Wins P p u} := by
    classical
    have he : {u | Wins P p u} = {u | 0 < ⟪u,p⟫} ∩
        ⋂ b ∈ P.erase p, {u | ⟪u,b⟫ < ⟪u,p⟫} := by
      ext u
      simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, Finset.mem_erase, Wins]
      exact ⟨fun h => ⟨h.1, fun i hi => h.2 i hi.2 hi.1⟩,
        fun h => ⟨h.1, fun i hi hne => h.2 i ⟨hne,hi⟩⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
      (isOpen_biInter_finset fun b _ =>
        isOpen_lt (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
  exact (hg.comp (Real.continuous_arccos.comp
    (continuous_id.inner continuous_const)).measurable).indicator hs.measurableSet
lemma piece_bound (P : Finset V) (p : V) {g : ℝ → ℝ} {B : ℝ}
    (hb : ∀ x ∈ Icc (0 : ℝ) (π/2), |g x| ≤ B) (u : V) :
    |piece P p g u| ≤ B := by
  by_cases h : Wins P p u
  · rw [piece_on h]
    have hcos : 0 < ⟪u,axis p⟫ := by
      have h1 := h.1
      rw [inner_axis_scale] at h1
      exact pos_of_mul_pos_right h1 (norm_nonneg _)
    exact hb _ ⟨Real.arccos_nonneg _, (Real.arccos_lt_pi_div_two.mpr hcos).le⟩
  · rw [piece_off h, abs_zero]
    exact (abs_nonneg _).trans (hb 0 ⟨le_rfl, by positivity⟩)
lemma ray_piece {P : Finset V} {p : V} (hp : p ≠ 0) (hint : Interior P p)
    (n : ℕ) (g : ℝ → ℝ) (w : (ℝ ∙ axis p)ᗮ) :
    (∫ x in (0:ℝ)..π, piece P p g (Real.cos x • axis p + Real.sin x • (w : V)) *
      Real.sin x ^ (n-2)) =
    ray n (1/‖p‖) g (peak (nextRows P p) w) := by
  let m := peak (nextRows P p) w
  let z := cut (1/‖p‖) m
  have hz : 0 < z := sub_pos.mpr (Real.arctan_lt_pi_div_two _)
  have hz' : z ≤ π := by
    have hh : 0 ≤ Real.arctan (1/‖p‖ * m) := Real.arctan_nonneg.mpr
      (mul_nonneg (by positivity) (peak_nn _ _))
    unfold z cut
    linarith [Real.pi_pos]
  unfold ray
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le hz.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hi : Ioo 0 z = Ioo 0 π ∩ Iio z := by
    ext x
    simp only [mem_Ioo, mem_inter_iff, mem_Iio]
    exact ⟨fun h => ⟨⟨h.1,lt_of_lt_of_le h.2 hz'⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
  rw [hi, ← setIntegral_indicator measurableSet_Iio]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have he : ⟪Real.cos x • axis p + Real.sin x • (w : V), axis p⟫ = Real.cos x := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_axis hp, real_inner_comm (axis p) (w : V), orth_axis w]
    ring
  have hw := wins_iff hp hint w hx.1 hx.2
  by_cases h : x < z
  · rw [piece_on (hw.mpr h), he, Real.arccos_cos hx.1.le hx.2.le,
      indicator_of_mem (show x ∈ Iio z from h)]
  rw [piece_off (mt hw.mp h), indicator_of_notMem (show x ∉ Iio z from h), zero_mul]
lemma piece_pos {P : Finset V} {p : V} (hp : p ≠ 0) (hint : Interior P p)
    {n : ℕ} (hn : 2 ≤ n) (hn' : Module.finrank ℝ V = n)
    {g : ℝ → ℝ} (hg : Measurable g) (hb : ∃ B : ℝ, ∀ x ∈ Icc (0:ℝ) (π/2), |g x| ≤ B)
    (h : 0 ≤ ∫ w : sphere (0 : (ℝ ∙ axis p)ᗮ) 1,
      ray n (1/‖p‖) g (peak (nextRows P p) w) ∂omegaOf (ℝ ∙ axis p)ᗮ) :
    0 ≤ ∫ u : sphere (0 : V) 1, piece P p g u ∂omegaOf V := by
  obtain ⟨B, hB⟩ := hb
  rw [integral_slice hn hn' (norm_axis hp) (piece_meas P p hg)
    (M := B) (fun u _ => piece_bound P p hB u)]
  apply div_nonneg _ (integral_sin_pow_pos n).le
  simp_rw [ray_piece hp hint]
  exact h
lemma combine {P T : Finset V} (ht : T ⊆ P)
    {F : V → ℝ} (hi : Integrable (fun u : sphere (0 : V) 1 => F u) (omegaOf V))
    (hz : ∀ u : V, ‖u‖ = 1 → peak P u = 0 → 0 ≤ F u)
    (hout : ∀ p ∈ P, p ∉ T → ∀ u : V, ‖u‖ = 1 → Wins P p u → 0 ≤ F u)
    (g : V → ℝ → ℝ)
    (hg : ∀ p ∈ T, Measurable (g p))
    (hb : ∀ p ∈ T, ∃ B : ℝ, ∀ x ∈ Icc (0:ℝ) (π/2), |g p x| ≤ B)
    (hlo : ∀ p ∈ T, ∀ u : V, ‖u‖ = 1 → Wins P p u →
      g p (Real.arccos ⟪u,axis p⟫) ≤ F u)
    (hpos : ∀ p ∈ T, 0 ≤ ∫ u : sphere (0 : V) 1, piece P p (g p) u ∂omegaOf V) :
    0 ≤ ∫ u : sphere (0 : V) 1, F u ∂omegaOf V := by
  classical
  let f := fun p : V => fun u : sphere (0 : V) 1 => piece P p (g p) u
  haveI : IsFiniteMeasure (omegaOf V) := by unfold omegaOf; infer_instance
  have hi' : ∀ p ∈ T, Integrable (f p) (omegaOf V) := by
    intro p hp
    obtain ⟨B, hB⟩ := hb p hp
    exact Integrable.of_bound ((piece_meas P p (hg p hp)).comp
      measurable_subtype_coe).aestronglyMeasurable B (Filter.Eventually.of_forall
        fun u => by rw [Real.norm_eq_abs]; exact piece_bound P p hB u)
  have hs : 0 ≤ ∫ u, ∑ p ∈ T, f p u ∂omegaOf V := by
    rw [integral_finsetSum T hi']
    exact Finset.sum_nonneg hpos
  refine hs.trans (integral_mono_ae (integrable_finsetSum T hi') hi ?_)
  filter_upwards [no_ties P] with u hu
  have hunit := norm_eq_of_mem_sphere u
  by_cases hz' : peak P u = 0
  · rw [Finset.sum_eq_zero]
    · exact hz u hunit hz'
    intro p hp
    have hw : ¬ Wins P p u := fun h => h.1.not_ge (hz' ▸ peak_upper (ht hp) u)
    exact piece_off hw _
  have hpk : 0 < peak P u := lt_of_le_of_ne (peak_nn P u) (Ne.symm hz')
  obtain ⟨p, hp, he⟩ : ∃ p ∈ P, peak P u ≤ ⟪(u : V),p⟫ :=
    ((Finset.le_fold_max (peak P u)).mp (le_refl (peak P u))).resolve_left hpk.not_ge
  have win : Wins P p u := by
    refine ⟨hpk.trans_le he, fun b hbp hne => ?_⟩
    exact lt_of_le_of_ne ((peak_upper hbp u).trans he) (hu ⟨b,hbp⟩ ⟨p,hp⟩ hne)
  have vanish : ∀ b ∈ T, b ≠ p → f b u = 0 := by
    intro b hbt hne
    exact piece_off (show ¬ Wins P b u from
      fun hw => (win.2 b (ht hbt) hne).not_ge (hw.2 p hp hne.symm).le) _
  by_cases hpt : p ∈ T
  · rw [Finset.sum_eq_single_of_mem p hpt vanish]
    unfold f
    rw [piece_on win]
    exact hlo p hpt u hunit win
  rw [Finset.sum_eq_zero (fun b hbt => vanish b hbt (by rintro rfl; contradiction))]
  exact hout p hp hpt u hunit win
lemma dim_child {n : ℕ} (hn : 2 ≤ n) (hdim : Module.finrank ℝ V = n)
    {p : V} (hp : p ≠ 0) : Module.finrank ℝ (ℝ ∙ axis p)ᗮ = n-1 := by
  have : Fact (Module.finrank ℝ V = (n-1)+1) := ⟨by omega⟩
  exact Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp
    ((norm_axis hp).trans_ne one_ne_zero))
theorem Good.positive {n k : ℕ} {a : ℝ} {f : ℝ → ℝ} (h : Good n k a f) :
    ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      [MeasurableSpace W] [BorelSpace W], Module.finrank ℝ W = n →
      ∀ P : Finset W, SeparatedRows k a P →
        0 ≤ ∫ u : sphere (0 : W) 1, f (peak P u) ∂omegaOf W := by
  classical
  induction h with
  | done h =>
    intro W _ _ _ _ _ hn P hP
    exact integral_nonneg fun u => h _ (peak_nn P _)
  | @step n k a f hn hm hb h0 hhi child ih =>
    intro W _ _ _ _ _ hdim P hsep
    obtain ⟨B, hB⟩ := hb
    let T := P.filter (fun p => p ≠ 0 ∧ a + (1 / ‖p‖)^2 < threshold (k+2))
    have ht : T ⊆ P := Finset.filter_subset _ _
    haveI : IsFiniteMeasure (omegaOf W) := by unfold omegaOf; infer_instance
    have hi : Integrable (fun u : sphere (0 : W) 1 => f (peak P u)) (omegaOf W) :=
      Integrable.of_bound (hm.comp ((peak_continuous P).measurable.comp
        measurable_subtype_coe)).aestronglyMeasurable B (Filter.Eventually.of_forall
          fun u => by rw [Real.norm_eq_abs]; exact hB _ (peak_nn P u))
    refine combine ht (F := fun u => f (peak P u)) hi
      (fun u _ hu => hu.symm ▸ h0) ?_
      (fun p x => f (Real.cos x / (1 / ‖p‖)))
      (fun p _ => hm.comp (Real.continuous_cos.div_const _).measurable) ?_ ?_ ?_
    · intro p hp hpt u hu hw
      have hnz : p ≠ 0 := by intro he; have hh := hw.1; simp [he] at hh
      have hge : threshold (k+2) ≤ a + (1/‖p‖)^2 :=
        le_of_not_gt fun hlt => hpt (Finset.mem_filter.mpr ⟨hp,hnz,hlt⟩)
      have hs : ⟪u,p⟫ ≤ ‖p‖ := by simpa [hu] using real_inner_le_norm u p
      have hq := one_div_le_one_div_of_le hw.1 hs
      rw [peak_win hp hw, ← one_div_one_div ⟪u,p⟫]
      exact hhi _ (one_div_pos.mpr hw.1)
        (hge.trans (add_le_add_right (pow_le_pow_left₀ (by positivity) hq 2) _))
    · intro p _
      refine ⟨B, fun x hx => hB _ (div_nonneg ?_ (by positivity))⟩
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hx.1,Real.pi_pos], hx.2⟩
    · intro p hp u hu hw
      have hp0 := (Finset.mem_filter.mp hp).2.1
      have hc : |⟪u,axis p⟫| ≤ 1 := by
        simpa [hu, norm_axis hp0] using abs_real_inner_le_norm u (axis p)
      rw [Real.cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2, peak_win (ht hp) hw,
        inner_axis_scale u p, one_div, div_inv_eq_mul, mul_comm]
    · intro p hp
      obtain ⟨hpP, hp0, hlt⟩ := Finset.mem_filter.mp hp
      have hint := row_interior hsep hpP hp0 hlt
      apply piece_pos hp0 hint hn hdim (hm.comp (Real.continuous_cos.div_const _).measurable)
      · refine ⟨B, fun x hx => hB _ (div_nonneg ?_ (by positivity))⟩
        exact Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      exact ih _ (one_div_pos.mpr (norm_pos_iff.mpr hp0)) (row_radius hsep hpP hp0) hlt
        (dim_child hn hdim hp0) _ (project_valid hsep hpP hp0 hint)
theorem total {n : ℕ} (hn : 2 ≤ n) (hdim : Module.finrank ℝ V = n)
    {P : Finset V} (hsep : SeparatedRows 0 0 P)
    (hp : ∀ p ∈ P, p ≠ 0 ∧ Interior P p)
    {F : V → ℝ} (hi : Integrable (fun u : sphere (0 : V) 1 => F u) (omegaOf V))
    (hz : ∀ u : V, ‖u‖ = 1 → peak P u = 0 → 0 ≤ F u)
    (g : V → ℝ → ℝ)
    (hg : ∀ p ∈ P, Measurable (g p))
    (hb : ∀ p ∈ P, ∃ B : ℝ, ∀ x ∈ Icc (0:ℝ) (π/2), |g p x| ≤ B)
    (hlo : ∀ p ∈ P, ∀ u : V, ‖u‖ = 1 → Wins P p u →
      g p (Real.arccos ⟪u,axis p⟫) ≤ F u)
    (hgood : ∀ p ∈ P, Good (n-1) 1 ((1 / ‖p‖)^2) (ray n (1 / ‖p‖) (g p))) :
    0 ≤ ∫ u : sphere (0 : V) 1, F u ∂(omegaOf V) := by
  refine combine (Finset.Subset.refl P) hi hz (by intro p h hh; exact (hh h).elim)
    g hg hb hlo ?_
  intro p h
  obtain ⟨hp0, hint⟩ := hp p h
  apply piece_pos hp0 hint hn hdim (hg p h) (hb p h)
  exact (hgood p h).positive (dim_child hn hdim hp0) _ (by
    simpa only [zero_add] using project_valid hsep h hp0 hint)
end Sausage.Axis
end
section
open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Sausage
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def kappa (m : ℕ) : ℝ := Real.sqrt Real.pi ^ m / Real.Gamma (m / 2 + 1)
def K (d : ℕ) : ℝ := kappa d / kappa (d - 1)
def T (d : ℕ) : ℝ := 2 / K d
def tau (d : ℕ) : ℝ := T d ^ ((1 : ℝ) / d)
lemma kappa_pos (m : ℕ) : 0 < kappa m := by
  unfold kappa
  have : 0 < (m : ℝ) / 2 + 1 := by positivity
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos this)
lemma kappa_zero : kappa 0 = 1 := by simp [kappa]
lemma K_pos (d : ℕ) : 0 < K d := div_pos (kappa_pos _) (kappa_pos _)
lemma T_pos (d : ℕ) : 0 < T d := div_pos two_pos (K_pos d)
lemma tau_pos (d : ℕ) : 0 < tau d := Real.rpow_pos_of_pos (T_pos d) _
lemma kappa_add_two (m : ℕ) : kappa (m + 2) = 2 * Real.pi / (m + 2) * kappa m := by
  unfold kappa
  have h1 : ((m + 2 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 := by push_cast; ring
  rw [h1, Real.Gamma_add_one (by positivity), pow_add, Real.sq_sqrt Real.pi_pos.le]
  have hG : 0 < Real.Gamma ((m : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  field_simp
lemma kappa_one : kappa 1 = 2 := by
  unfold kappa
  norm_num
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp
lemma K_five : K 5 = 16 / 15 := by
  unfold K
  rw [show (5 - 1 : ℕ) = 2 + 2 from rfl, show (5 : ℕ) = 3 + 2 from rfl, kappa_add_two,
    kappa_add_two, show (3 : ℕ) = 1 + 2 from rfl, kappa_add_two, show (2 : ℕ) = 0 + 2 from rfl,
    kappa_add_two, kappa_one, kappa_zero]
  have := Real.pi_pos
  field_simp
  norm_num
lemma T_five : T 5 = 15 / 8 := by
  unfold T; rw [K_five]; norm_num
lemma tau_pow {d : ℕ} (hd : 1 ≤ d) : tau d ^ d = T d := by
  unfold tau
  rw [← Real.rpow_natCast, ← Real.rpow_mul (T_pos d).le]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [one_div, inv_mul_cancel₀ this, Real.rpow_one]
end Sausage
end
end
section
open Real
noncomputable section
namespace Sausage
private lemma aux_an_Gamma_sq_le {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1 / 2) ^ 2 ≤ Real.Gamma a * Real.Gamma (a + 1) := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := a) (t := a + 1)
    (a := 1 / 2) (b := 1 / 2) ha (by linarith) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * (a + 1) = a + 1 / 2 by ring] at h
  have p0 : 0 < Real.Gamma (a + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have p1 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have p2 : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsq : (Real.Gamma a ^ (1 / 2 : ℝ) * Real.Gamma (a + 1) ^ (1 / 2 : ℝ)) ^ 2
      = Real.Gamma a * Real.Gamma (a + 1) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Real.Gamma (a + 1) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul p1.le, ← Real.rpow_mul p2.le]
    norm_num
  rw [← hsq]
  exact pow_le_pow_left₀ p0.le h 2
theorem kappa_mul_add_two_le (m : ℕ) : kappa m * kappa (m + 2) ≤ kappa (m + 1) ^ 2 := by
  unfold kappa
  have ha : 0 < (m : ℝ) / 2 + 1 := by positivity
  have h1 : ((m + 1 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 / 2 := by push_cast; ring
  have h2 : ((m + 2 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 := by push_cast; ring
  rw [h1, h2]
  have hG := aux_an_Gamma_sq_le ha
  have p1 := Real.Gamma_pos_of_pos ha
  have p2 := Real.Gamma_pos_of_pos (by linarith : 0 < (m : ℝ) / 2 + 1 + 1)
  have p3 := Real.Gamma_pos_of_pos (by linarith : 0 < (m : ℝ) / 2 + 1 + 1 / 2)
  rw [div_mul_div_comm, div_pow, ← pow_add, ← pow_mul,
    show m + (m + 2) = (m + 1) * 2 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hG
theorem K_succ_le (n : ℕ) : K (n + 2) ≤ K (n + 1) := by
  unfold K
  rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
    div_le_div_iff₀ (kappa_pos _) (kappa_pos _)]
  nlinarith [kappa_mul_add_two_le n]
theorem K_mul_succ (n : ℕ) : K (n + 2) * K (n + 1) = 2 * π / (n + 2) := by
  unfold K
  rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, kappa_add_two]
  have := kappa_pos n
  have := kappa_pos (n + 1)
  field_simp
theorem kappa_two : kappa 2 = π := by
  rw [show (2 : ℕ) = 0 + 2 by rfl, kappa_add_two, kappa_zero]; push_cast; ring
theorem kappa_three : kappa 3 = 4 * π / 3 := by
  have h : kappa (1 + 2) = 2 * π / ((1 : ℕ) + 2) * kappa 1 := kappa_add_two 1
  rw [kappa_one] at h
  norm_num at h
  rw [h]; ring
theorem K_two : K 2 = π / 2 := by
  unfold K; rw [kappa_two, show (2 : ℕ) - 1 = 1 by rfl, kappa_one]
theorem T_succ_le {d : ℕ} (hd : 2 ≤ d) : T (d + 1) ≤ T d * (((d : ℝ) + 1) / d) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hm := K_succ_le n
  have hp1 := K_mul_succ n
  have hp2 := K_mul_succ (n + 1)
  have ha := K_pos (n + 1)
  have hb := K_pos (n + 2)
  have hc := K_pos (n + 1 + 2)
  have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  push_cast at hp2 ⊢
  rw [show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring] at hp2
  rw [show n + 2 + 1 = n + 1 + 2 by ring]
  have hkey : K (n + 2) * ((n : ℝ) + 2) ≤ K (n + 1 + 2) * ((n : ℝ) + 2 + 1) := by
    have e1 : K (n + 2) * K (n + 1) * ((n : ℝ) + 2) = 2 * π := by
      rw [hp1]; field_simp
    have e2 : K (n + 1 + 2) * K (n + 2) * ((n : ℝ) + 3) = 2 * π := by
      rw [hp2]; field_simp
    have h3 : K (n + 2) * (K (n + 2) * ((n : ℝ) + 2)) ≤
        K (n + 2) * (K (n + 1 + 2) * ((n : ℝ) + 2 + 1)) := by
      have : K (n + 2) * K (n + 2) * ((n : ℝ) + 2) ≤ K (n + 2) * K (n + 1) * ((n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hb.le) hn0.le
      nlinarith
    exact le_of_mul_le_mul_left h3 hb
  unfold T
  rw [div_mul_div_comm, div_le_div_iff₀ hc (by positivity)]
  nlinarith
private lemma aux_an_kappa_four : kappa 4 = π ^ 2 / 2 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, kappa_add_two, kappa_two]; push_cast; ring
private lemma aux_an_kappa_six : kappa 6 = π ^ 3 / 6 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, kappa_add_two, aux_an_kappa_four]; push_cast; ring
private lemma aux_an_kappa_eight : kappa 8 = π ^ 4 / 24 := by
  rw [show (8 : ℕ) = 6 + 2 from rfl, kappa_add_two, aux_an_kappa_six]; push_cast; ring
private lemma aux_an_kappa_five : kappa 5 = 8 * π ^ 2 / 15 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, kappa_add_two, kappa_three]; push_cast; ring
private lemma aux_an_kappa_seven : kappa 7 = 16 * π ^ 3 / 105 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, kappa_add_two, aux_an_kappa_five]; push_cast; ring
theorem T_eight : T 8 = 256 / (35 * π) := by
  unfold T K
  rw [show (8 - 1 : ℕ) = 7 from rfl, aux_an_kappa_eight, aux_an_kappa_seven]
  have := Real.pi_pos.ne'
  field_simp
  ring
theorem T_le_four_thirds_pow {d : ℕ} (hd : 8 ≤ d) :
    T d ≤ ((4 : ℝ) / 3) ^ (((d : ℝ) - 2) / 2) := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [show (((8 : ℕ) : ℝ) - 2) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, T_eight,
      div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d2]
  | succ n hn ih =>
    have hs := T_succ_le (by omega : 2 ≤ n)
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have hr : ((n : ℝ) + 1) / n ≤ 9 / 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hsq : (9 / 8 : ℝ) ≤ (4 / 3) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hexp : (((n + 1 : ℕ) : ℝ) - 2) / 2 = ((n : ℝ) - 2) / 2 + 1 / 2 := by push_cast; ring
    rw [hexp, Real.rpow_add (by norm_num)]
    calc T (n + 1) ≤ T n * (((n : ℝ) + 1) / n) := hs
      _ ≤ ((4 : ℝ) / 3) ^ (((n : ℝ) - 2) / 2) * (9 / 8) :=
          mul_le_mul ih hr (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
end Sausage
end
end
section
noncomputable section
namespace Sausage
open MeasureTheory Set
open scoped Real
variable {d : ℕ}
def rho2 (ℓ : ℝ) : ℝ := Real.sqrt (4 / 3 - ℓ ^ 2)
theorem tau_sq_le_four_thirds (hd : 8 ≤ d) : tau d ^ 2 ≤ 4 / 3 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hT := T_le_four_thirds_pow hd
  have hT0 := (T_pos d).le
  have hle : ((4 : ℝ) / 3) ^ (((d : ℝ) - 2) / 2) ≤ (4 / 3) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : tau d ^ 2 = T d ^ ((2 : ℝ) / d) := by
    rw [tau, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; congr 1; push_cast; ring
  rw [h2]
  calc T d ^ ((2 : ℝ) / d) ≤ (((4 : ℝ) / 3) ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) :=
        Real.rpow_le_rpow hT0 (hT.trans hle) (by positivity)
    _ = 4 / 3 := by
        rw [← Real.rpow_mul (by norm_num), show (d : ℝ) / 2 * (2 / d) = 1 by field_simp,
          Real.rpow_one]
private lemma aux_np_rpow_neg_d_half {w : ℝ} (hw : 0 ≤ w) :
    w ^ (-(d : ℝ) / 2) = (Real.sqrt w ^ d)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hw, ← Real.rpow_neg hw]
  congr 1; ring
theorem near_integrand_nonneg (hd : 1 ≤ d) {ℓ s : ℝ} (h : tau d ^ 2 ≤ ℓ ^ 2 + s ^ 2) :
    0 ≤ 1 - T d * (ℓ ^ 2 + s ^ 2) ^ (-(d : ℝ) / 2) := by
  have hτ := tau_pos d
  have hw : 0 ≤ ℓ ^ 2 + s ^ 2 := by positivity
  rw [aux_np_rpow_neg_d_half hw]
  have hs : tau d ≤ Real.sqrt (ℓ ^ 2 + s ^ 2) := Real.le_sqrt_of_sq_le h
  have hp := pow_le_pow_left₀ hτ.le hs d
  rw [tau_pow hd] at hp
  have hT := T_pos d
  have : T d * (Real.sqrt (ℓ ^ 2 + s ^ 2) ^ d)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hp
  linarith
def Nprofile (d : ℕ) (ℓ R : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..R, (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2)
private lemma aux_np_continuous_rpow {ℓ : ℝ} (hℓ : 0 < ℓ) (a : ℝ) :
    Continuous fun t : ℝ => (ℓ ^ 2 + t ^ 2) ^ a :=
  (continuous_const.add (continuous_pow 2)).rpow_const fun t =>
    Or.inl (add_pos_of_pos_of_nonneg (pow_pos hℓ 2) (sq_nonneg t)).ne'
private lemma aux_np_hasDerivAt_phi (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (d - 1) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) - 1) / 2))
      (((d : ℝ) - 1) * ℓ ^ 2 * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2))) t := by
  have hw : 0 < ℓ ^ 2 + t ^ 2 := by positivity
  have h1 := hasDerivAt_pow (d - 1) t
  have h2 : HasDerivAt (fun t : ℝ => ℓ ^ 2 + t ^ 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1)) t :=
    (hasDerivAt_pow 2 t).const_add _
  have h3 := h2.rpow_const (p := -((d : ℝ) - 1) / 2) (Or.inl hw.ne')
  convert! h1.mul h3 using 1
  have hA : (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) - 1) / 2) =
      (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2) * (ℓ ^ 2 + t ^ 2) := by
    rw [show -((d : ℝ) - 1) / 2 = -((d : ℝ) + 1) / 2 + 1 by ring, Real.rpow_add hw,
      Real.rpow_one]
  have hB : (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) =
      (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2) := by
    congr 1; ring
  have hC : t ^ (d - 1) = t ^ (d - 2) * t := by rw [← pow_succ]; congr 1; omega
  rw [hA, hB, show d - 1 - 1 = d - 2 by omega, Nat.cast_sub (by omega : 1 ≤ d), hC]
  push_cast
  ring
theorem hand_bound (hd : 3 ≤ d) {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) ≤
      R ^ (d - 1) / (((d : ℝ) - 1) * ℓ ^ 2 * (ℓ ^ 2 + R ^ 2) ^ (((d : ℝ) - 2) / 2)) := by
  have hW : 0 < ℓ ^ 2 + R ^ 2 := by positivity
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hψc : Continuous fun t : ℝ =>
      ((d : ℝ) - 1) * ℓ ^ 2 * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2)) :=
    continuous_const.mul ((continuous_pow _).mul (aux_np_continuous_rpow hℓ _))
  have hfc : Continuous fun t : ℝ => t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) :=
    (continuous_pow _).mul (aux_np_continuous_rpow hℓ _)
  set K := (ℓ ^ 2 + R ^ 2) ^ ((1 : ℝ) / 2) / (((d : ℝ) - 1) * ℓ ^ 2) with hKdef
  calc ∫ t in (0 : ℝ)..R, t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)
      ≤ ∫ t in (0 : ℝ)..R, K *
          (((d : ℝ) - 1) * ℓ ^ 2 * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2))) := by
        refine intervalIntegral.integral_mono_on hR (hfc.intervalIntegrable _ _)
          ((continuous_const.mul hψc).intervalIntegrable _ _) fun t ht => ?_
        have ht0 := ht.1
        have hw : 0 < ℓ ^ 2 + t ^ 2 := by positivity
        have hsplit : (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) =
            (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2) * (ℓ ^ 2 + t ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hw]; congr 1; ring
        have hle : (ℓ ^ 2 + t ^ 2) ^ ((1 : ℝ) / 2) ≤ (ℓ ^ 2 + R ^ 2) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hw.le (by nlinarith [ht.2]) (by norm_num)
        have hE : 0 ≤ t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2) := by positivity
        have hK : K * (((d : ℝ) - 1) * ℓ ^ 2 *
            (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2))) =
            t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2) *
              (ℓ ^ 2 + R ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [hKdef]; field_simp
        rw [hK, hsplit, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hle hE
    _ = K * ∫ t in (0 : ℝ)..R,
          ((d : ℝ) - 1) * ℓ ^ 2 * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2)) :=
        intervalIntegral.integral_const_mul _ _
    _ = K * (R ^ (d - 1) * (ℓ ^ 2 + R ^ 2) ^ (-((d : ℝ) - 1) / 2) -
          0 ^ (d - 1) * (ℓ ^ 2 + 0 ^ 2) ^ (-((d : ℝ) - 1) / 2)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => aux_np_hasDerivAt_phi (by omega) hℓ t) (hψc.intervalIntegrable _ _)]
    _ = R ^ (d - 1) * ((ℓ ^ 2 + R ^ 2) ^ ((1 : ℝ) / 2) *
          (ℓ ^ 2 + R ^ 2) ^ (-((d : ℝ) - 1) / 2)) / (((d : ℝ) - 1) * ℓ ^ 2) := by
        rw [zero_pow (by omega : d - 1 ≠ 0), zero_mul, sub_zero, hKdef]; ring
    _ = R ^ (d - 1) / (((d : ℝ) - 1) * ℓ ^ 2 * (ℓ ^ 2 + R ^ 2) ^ (((d : ℝ) - 2) / 2)) := by
        rw [← Real.rpow_add hW, show (1 : ℝ) / 2 + -((d : ℝ) - 1) / 2 = -(((d : ℝ) - 2) / 2) by
          ring, Real.rpow_neg hW.le, ← div_eq_mul_inv, div_div,
          mul_comm ((ℓ ^ 2 + R ^ 2) ^ (((d : ℝ) - 2) / 2))]
theorem Nprofile_rho2_nonneg (hd : 8 ≤ d) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ^ 2 ≤ 4 / 3) :
    0 ≤ Nprofile d ℓ (rho2 ℓ) := by
  have hR : 0 ≤ rho2 ℓ := Real.sqrt_nonneg _
  have hW : ℓ ^ 2 + rho2 ℓ ^ 2 = 4 / 3 := by
    unfold rho2; rw [Real.sq_sqrt (by linarith)]; ring
  have hℓ0 : 0 < ℓ := by linarith
  have hcont := aux_np_continuous_rpow hℓ0 (-(d : ℝ) / 2)
  have hsplit : Nprofile d ℓ (rho2 ℓ) = (∫ t in (0 : ℝ)..rho2 ℓ, t ^ (d - 2)) -
      T d * ∫ t in (0 : ℝ)..rho2 ℓ, t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) := by
    unfold Nprofile
    have e : ∀ t : ℝ, (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2) =
        t ^ (d - 2) - T d * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) := fun t => by ring
    simp_rw [e]
    have hc1 : Continuous fun t : ℝ => t ^ (d - 2) := continuous_pow _
    have hc2 : Continuous fun t : ℝ =>
        T d * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) :=
      continuous_const.mul ((continuous_pow _).mul hcont)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (8 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpow : ∫ t in (0 : ℝ)..rho2 ℓ, t ^ (d - 2) = rho2 ℓ ^ (d - 1) / ((d : ℝ) - 1) := by
    rw [integral_pow, zero_pow (by omega), sub_zero, show d - 2 + 1 = d - 1 by omega]
    congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
  have hHB := hand_bound (by omega : 3 ≤ d) hℓ0 hR
  rw [hW] at hHB
  have hT := T_le_four_thirds_pow hd
  have hP : 0 < ((4 : ℝ) / 3) ^ (((d : ℝ) - 2) / 2) := by positivity
  set P := ((4 : ℝ) / 3) ^ (((d : ℝ) - 2) / 2)
  set A := rho2 ℓ ^ (d - 1)
  have hA : 0 ≤ A := pow_nonneg hR _
  rw [hsplit, hpow]
  have hTP : T d ≤ ℓ ^ 2 * P := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ ℓ ^ 2 by nlinarith) hP.le]
  have key : T d * (A / (((d : ℝ) - 1) * ℓ ^ 2 * P)) ≤ A / ((d : ℝ) - 1) := by
    have : T d * (A / (((d : ℝ) - 1) * ℓ ^ 2 * P)) = A / ((d : ℝ) - 1) * (T d / (ℓ ^ 2 * P)) := by
      field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hTP)
  have := mul_le_mul_of_nonneg_left hHB (T_pos d).le
  linarith
namespace Deep
def rho3 (ℓ : ℝ) : ℝ := Real.sqrt (3 / 2 - ℓ ^ 2)
end Deep
end Sausage
end
end
section
open scoped Real
noncomputable section
namespace Sausage.Deep
private lemma aux_dc_kappa_four : kappa 4 = π ^ 2 / 2 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, kappa_add_two, kappa_two]; push_cast; ring
private lemma aux_dc_kappa_five : kappa 5 = 8 * π ^ 2 / 15 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, kappa_add_two, kappa_three]; push_cast; ring
private lemma aux_dc_kappa_six : kappa 6 = π ^ 3 / 6 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, kappa_add_two, aux_dc_kappa_four]; push_cast; ring
private lemma aux_dc_kappa_seven : kappa 7 = 16 * π ^ 3 / 105 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, kappa_add_two, aux_dc_kappa_five]; push_cast; ring
theorem T_six : T 6 = 32 / (5 * π) := by
  unfold T K
  rw [show (6 - 1 : ℕ) = 5 from rfl, aux_dc_kappa_six, aux_dc_kappa_five]
  have := Real.pi_pos.ne'
  field_simp
  ring
theorem T_seven : T 7 = 35 / 16 := by
  unfold T K
  rw [show (7 - 1 : ℕ) = 6 from rfl, aux_dc_kappa_seven, aux_dc_kappa_six]
  have := Real.pi_pos.ne'
  field_simp
  ring
private lemma aux_dc_tau_sq_le {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c)
    (hT : T d ≤ c ^ ((d : ℝ) / 2)) : tau d ^ 2 ≤ c := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hT0 := (T_pos d).le
  have h2 : tau d ^ 2 = T d ^ ((2 : ℝ) / d) := by
    rw [tau, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; congr 1; push_cast; ring
  rw [h2]
  calc T d ^ ((2 : ℝ) / d) ≤ (c ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) :=
        Real.rpow_le_rpow hT0 hT (by positivity)
    _ = c := by
        rw [← Real.rpow_mul hc.le, show (d : ℝ) / 2 * (2 / d) = 1 by field_simp, Real.rpow_one]
private lemma aux_dc_four_thirds_three : ((4 : ℝ) / 3) ^ ((6 : ℕ) / (2 : ℝ)) = 64 / 27 := by
  rw [show ((6 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
theorem tau_six_sq_le : tau 6 ^ 2 ≤ 4 / 3 := by
  refine aux_dc_tau_sq_le (by norm_num) (by norm_num) ?_
  rw [aux_dc_four_thirds_three, T_six, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.pi_gt_three]
theorem tau_seven_sq_le : tau 7 ^ 2 ≤ 4 / 3 := by
  refine aux_dc_tau_sq_le (by norm_num) (by norm_num) ?_
  rw [T_seven]
  have h1 : ((4 : ℝ) / 3) ^ ((7 : ℕ) / (2 : ℝ)) = 64 / 27 * (4 / 3) ^ ((1 : ℝ) / 2) := by
    rw [show ((7 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 4 / 3), Real.rpow_natCast]
    norm_num
  have h2 : (1 : ℝ) ≤ (4 / 3) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by norm_num)
  rw [h1]
  nlinarith
theorem tau_sq_le_four_thirds_of_six_seven {d : ℕ} (hd : 6 ≤ d) (hd' : d ≤ 7) :
    tau d ^ 2 ≤ 4 / 3 := by
  interval_cases d
  · exact tau_six_sq_le
  · exact tau_seven_sq_le
theorem rho3_pos {ℓ : ℝ} (hℓ : ℓ ^ 2 < 3 / 2) : 0 < rho3 ℓ :=
  Real.sqrt_pos.2 (by linarith)
theorem sq_add_rho3_sq {ℓ : ℝ} (hℓ : ℓ ^ 2 ≤ 3 / 2) : ℓ ^ 2 + rho3 ℓ ^ 2 = 3 / 2 := by
  unfold rho3; rw [Real.sq_sqrt (by linarith)]; ring
private lemma aux_dc_continuous_rpow {ℓ : ℝ} (hℓ : 0 < ℓ) (a : ℝ) :
    Continuous fun t : ℝ => (ℓ ^ 2 + t ^ 2) ^ a :=
  (continuous_const.add (continuous_pow 2)).rpow_const fun t =>
    Or.inl (add_pos_of_pos_of_nonneg (pow_pos hℓ 2) (sq_nonneg t)).ne'
theorem continuous_near_integrand (d : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Continuous fun t : ℝ => (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2) :=
  (continuous_const.sub (continuous_const.mul (aux_dc_continuous_rpow hℓ _))).mul
    (continuous_pow _)
theorem Nprofile_mono_of_tau_sq_le {d : ℕ} (hd : 1 ≤ d) {ℓ a b : ℝ} (hℓ : 0 < ℓ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hτ : tau d ^ 2 ≤ ℓ ^ 2 + a ^ 2) :
    Nprofile d ℓ a ≤ Nprofile d ℓ b := by
  have hc := continuous_near_integrand d hℓ
  unfold Nprofile
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a b)]
  have : 0 ≤ ∫ t in a..b, (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2) := by
    refine intervalIntegral.integral_nonneg hab fun t ht => ?_
    exact mul_nonneg (near_integrand_nonneg hd (by nlinarith [ht.1]))
      (pow_nonneg (ha.trans ht.1) _)
  linarith
theorem Nprofile_rho3_nonneg {d : ℕ} (hd : 6 ≤ d) (hd' : d ≤ 7) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hℓ' : ℓ ^ 2 ≤ 3 / 2) : 0 ≤ Nprofile d ℓ (rho3 ℓ) := by
  have hR : 0 ≤ rho3 ℓ := Real.sqrt_nonneg _
  have hW : ℓ ^ 2 + rho3 ℓ ^ 2 = 3 / 2 := sq_add_rho3_sq hℓ'
  have hℓ0 : 0 < ℓ := by linarith
  have hcont := aux_dc_continuous_rpow hℓ0 (-(d : ℝ) / 2)
  have hsplit : Nprofile d ℓ (rho3 ℓ) = (∫ t in (0 : ℝ)..rho3 ℓ, t ^ (d - 2)) -
      T d * ∫ t in (0 : ℝ)..rho3 ℓ, t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) := by
    unfold Nprofile
    have e : ∀ t : ℝ, (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2) =
        t ^ (d - 2) - T d * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) := fun t => by ring
    simp_rw [e]
    have hc1 : Continuous fun t : ℝ => t ^ (d - 2) := continuous_pow _
    have hc2 : Continuous fun t : ℝ =>
        T d * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) :=
      continuous_const.mul ((continuous_pow _).mul hcont)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (6 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpow : ∫ t in (0 : ℝ)..rho3 ℓ, t ^ (d - 2) = rho3 ℓ ^ (d - 1) / ((d : ℝ) - 1) := by
    rw [integral_pow, zero_pow (by omega), sub_zero, show d - 2 + 1 = d - 1 by omega]
    congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
  have hHB := hand_bound (by omega : 3 ≤ d) hℓ0 hR
  rw [hW] at hHB
  have hT : T d ≤ ((3 : ℝ) / 2) ^ (((d : ℝ) - 2) / 2) := by
    interval_cases d
    · rw [T_six, show (((6 : ℕ) : ℝ) - 2) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    · rw [T_seven, show (((7 : ℕ) : ℝ) - 2) / 2 = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2), Real.rpow_natCast]
      have h2 : (1 : ℝ) ≤ (3 / 2) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by norm_num)
      nlinarith
  have hP : 0 < ((3 : ℝ) / 2) ^ (((d : ℝ) - 2) / 2) := by positivity
  set P := ((3 : ℝ) / 2) ^ (((d : ℝ) - 2) / 2)
  set A := rho3 ℓ ^ (d - 1)
  have hA : 0 ≤ A := pow_nonneg hR _
  rw [hsplit, hpow]
  have hTP : T d ≤ ℓ ^ 2 * P := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ ℓ ^ 2 by nlinarith) hP.le]
  have key : T d * (A / (((d : ℝ) - 1) * ℓ ^ 2 * P)) ≤ A / ((d : ℝ) - 1) := by
    have : T d * (A / (((d : ℝ) - 1) * ℓ ^ 2 * P)) = A / ((d : ℝ) - 1) * (T d / (ℓ ^ 2 * P)) := by
      field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hTP)
  have := mul_le_mul_of_nonneg_left hHB (T_pos d).le
  linarith
theorem tau_sq_le_three_halves_of_six_seven {d : ℕ} (hd : 6 ≤ d) (hd' : d ≤ 7) :
    tau d ^ 2 ≤ 3 / 2 :=
  (tau_sq_le_four_thirds_of_six_seven hd hd').trans (by norm_num)
end Sausage.Deep
end
end
section
open scoped Real
noncomputable section
namespace Sausage.Deep
private lemma aux_tri7_continuous_rpow {m : ℝ} (hm : 0 < m) (q a : ℝ) :
    Continuous fun t : ℝ => (m + q ^ 2 * t ^ 2) ^ a :=
  (continuous_const.add (continuous_const.mul (continuous_pow 2))).rpow_const fun t =>
    Or.inl (add_pos_of_pos_of_nonneg hm (mul_nonneg (sq_nonneg q) (sq_nonneg t))).ne'
private lemma aux_tri7_continuous_Nprofile (d : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Continuous (Nprofile d ℓ) := by
  have hc : Continuous fun t : ℝ => (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2) := by
    refine (continuous_const.sub (continuous_const.mul ?_)).mul (continuous_pow _)
    exact (continuous_const.add (continuous_pow 2)).rpow_const fun t =>
      Or.inl (add_pos_of_pos_of_nonneg (pow_pos hℓ 2) (sq_nonneg t)).ne'
  exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
private lemma aux_tri7_Nprofile_ge {d : ℕ} (hd : 3 ≤ d) {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 0 ≤ R) :
    R ^ (d - 1) / ((d : ℝ) - 1) * (1 - T d / ℓ ^ 2 * (ℓ ^ 2 + R ^ 2) ^ (-((d : ℝ) - 2) / 2))
      ≤ Nprofile d ℓ R := by
  have hW : 0 < ℓ ^ 2 + R ^ 2 := by positivity
  have hcont : Continuous fun t : ℝ => (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) :=
    (continuous_const.add (continuous_pow 2)).rpow_const fun t =>
      Or.inl (add_pos_of_pos_of_nonneg (pow_pos hℓ 2) (sq_nonneg t)).ne'
  have hsplit : Nprofile d ℓ R = (∫ t in (0 : ℝ)..R, t ^ (d - 2)) -
      T d * ∫ t in (0 : ℝ)..R, t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) := by
    unfold Nprofile
    have e : ∀ t : ℝ, (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2) =
        t ^ (d - 2) - T d * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) := fun t => by ring
    simp_rw [e]
    have hc1 : Continuous fun t : ℝ => t ^ (d - 2) := continuous_pow _
    have hc2 : Continuous fun t : ℝ =>
        T d * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) :=
      continuous_const.mul ((continuous_pow _).mul hcont)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpow : ∫ t in (0 : ℝ)..R, t ^ (d - 2) = R ^ (d - 1) / ((d : ℝ) - 1) := by
    rw [integral_pow, zero_pow (by omega), sub_zero, show d - 2 + 1 = d - 1 by omega]
    congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
  have hHB := hand_bound hd hℓ hR
  have hP : 0 < (ℓ ^ 2 + R ^ 2) ^ (((d : ℝ) - 2) / 2) := Real.rpow_pos_of_pos hW _
  have hneg : (ℓ ^ 2 + R ^ 2) ^ (-((d : ℝ) - 2) / 2) =
      ((ℓ ^ 2 + R ^ 2) ^ (((d : ℝ) - 2) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg hW.le]
  set P := (ℓ ^ 2 + R ^ 2) ^ (((d : ℝ) - 2) / 2)
  rw [hsplit, hpow, hneg]
  have := mul_le_mul_of_nonneg_left hHB (T_pos d).le
  have e2 : R ^ (d - 1) / ((d : ℝ) - 1) * (1 - T d / ℓ ^ 2 * P⁻¹) =
      R ^ (d - 1) / ((d : ℝ) - 1) - T d * (R ^ (d - 1) / (((d : ℝ) - 1) * ℓ ^ 2 * P)) := by
    field_simp
  rw [e2]
  linarith
private lemma aux_tri7_hasDerivAt_phi {m q : ℝ} (hm : 0 < m) (u : ℝ) :
    HasDerivAt (fun u : ℝ => u ^ 5 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2))
      (5 * m * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2))) u := by
  have hw : 0 < m + q ^ 2 * u ^ 2 := add_pos_of_pos_of_nonneg hm (by positivity)
  have h1 := hasDerivAt_pow 5 u
  have h2 : HasDerivAt (fun u : ℝ => m + q ^ 2 * u ^ 2) (q ^ 2 * (((2 : ℕ) : ℝ) * u ^ (2 - 1))) u :=
    ((hasDerivAt_pow 2 u).const_mul (q ^ 2)).const_add m
  have h3 := h2.rpow_const (p := -(5 : ℝ) / 2) (Or.inl hw.ne')
  convert! h1.mul h3 using 1
  have hA : (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2) =
      (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2) * (m + q ^ 2 * u ^ 2) := by
    rw [show -(5 : ℝ) / 2 = -(7 : ℝ) / 2 + 1 by ring, Real.rpow_add hw, Real.rpow_one]
  have hB : (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2 - 1) = (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2) := by
    congr 1; ring
  rw [hA, hB]
  push_cast
  ring
private lemma aux_tri7_hb2 {m q U : ℝ} (hm : 0 < m) (hU : 0 ≤ U) :
    ∫ u in (0 : ℝ)..U, u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2) ≤
      (m + q ^ 2 * U ^ 2) / (5 * m) * (U ^ 5 * (m + q ^ 2 * U ^ 2) ^ (-(5 : ℝ) / 2)) := by
  have hψc : Continuous fun u : ℝ => 5 * m * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2)) :=
    continuous_const.mul ((continuous_pow _).mul (aux_tri7_continuous_rpow hm q _))
  have hfc : Continuous fun u : ℝ => u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2) :=
    (continuous_pow _).mul (aux_tri7_continuous_rpow hm q _)
  set K := (m + q ^ 2 * U ^ 2) / (5 * m) with hKdef
  calc ∫ u in (0 : ℝ)..U, u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2)
      ≤ ∫ u in (0 : ℝ)..U, K * (5 * m * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2))) := by
        refine intervalIntegral.integral_mono_on hU (hfc.intervalIntegrable _ _)
          ((continuous_const.mul hψc).intervalIntegrable _ _) fun u hu => ?_
        have hw : 0 < m + q ^ 2 * u ^ 2 := add_pos_of_pos_of_nonneg hm (by positivity)
        have hA : (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2) =
            (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2) * (m + q ^ 2 * u ^ 2) := by
          rw [show -(5 : ℝ) / 2 = -(7 : ℝ) / 2 + 1 by ring, Real.rpow_add hw, Real.rpow_one]
        have hle : m + q ^ 2 * u ^ 2 ≤ m + q ^ 2 * U ^ 2 := by
          have : u ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
          nlinarith [sq_nonneg q]
        have hE : 0 ≤ u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2) := by
          have := Real.rpow_nonneg hw.le (-(7 : ℝ) / 2)
          positivity
        have hK : K * (5 * m * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2))) =
            u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2) * (m + q ^ 2 * U ^ 2) := by
          rw [hKdef]; field_simp
        rw [hK, hA, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hle hE
    _ = K * ∫ u in (0 : ℝ)..U, 5 * m * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2)) :=
        intervalIntegral.integral_const_mul _ _
    _ = K * (U ^ 5 * (m + q ^ 2 * U ^ 2) ^ (-(5 : ℝ) / 2) -
          0 ^ 5 * (m + q ^ 2 * 0 ^ 2) ^ (-(5 : ℝ) / 2)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ => aux_tri7_hasDerivAt_phi (q := q) hm u) (hψc.intervalIntegrable _ _)]
    _ = K * (U ^ 5 * (m + q ^ 2 * U ^ 2) ^ (-(5 : ℝ) / 2)) := by
        rw [zero_pow (by norm_num), zero_mul, sub_zero]
private lemma aux_tri7_three_halves : ((3 : ℝ) / 2) ^ (-(5 : ℝ) / 2) ≤ 10 / 27 := by
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  have hs : (6 / 5 : ℝ) ≤ √(3 / 2) := by
    rw [show (6 / 5 : ℝ) = √((6 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hP : ((3 : ℝ) / 2) ^ ((5 : ℝ) / 2) = 9 / 4 * √(3 / 2) := by
    rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add h32, Real.sqrt_eq_rpow,
      Real.rpow_two]
    norm_num
  rw [neg_div, Real.rpow_neg h32.le, hP]
  calc (9 / 4 * √(3 / 2))⁻¹ ≤ (27 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    _ = 10 / 27 := by norm_num
private lemma aux_tri7_inner {ℓ q U : ℝ} (hℓ : 1 ≤ ℓ) (hU : 0 ≤ U)
    (hW : ℓ ^ 2 + q ^ 2 + q ^ 2 * U ^ 2 = 3 / 2) (hm : 4 / 3 ≤ ℓ ^ 2 + q ^ 2) :
    0 ≤ ∫ u in (0 : ℝ)..U,
      u ^ 4 * (1 - T 7 / ℓ ^ 2 * (ℓ ^ 2 + q ^ 2 + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2)) := by
  set m := ℓ ^ 2 + q ^ 2 with hmdef
  have hm0 : 0 < m := by linarith
  have hℓ2 : 1 ≤ ℓ ^ 2 := by nlinarith
  set c := T 7 / ℓ ^ 2 with hcdef
  have hc0 : 0 ≤ c := div_nonneg (T_pos 7).le (by positivity)
  have hc : c ≤ 35 / 16 := by
    rw [hcdef, T_seven, div_le_iff₀ (by positivity)]; nlinarith
  have hsplit : (∫ u in (0 : ℝ)..U, u ^ 4 * (1 - c * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2))) =
      (∫ u in (0 : ℝ)..U, u ^ 4) -
        c * ∫ u in (0 : ℝ)..U, u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2) := by
    have e : ∀ u : ℝ, u ^ 4 * (1 - c * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2)) =
        u ^ 4 - c * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2)) := fun u => by ring
    simp_rw [e]
    have hc2 : Continuous fun u : ℝ => c * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2)) :=
      continuous_const.mul ((continuous_pow _).mul (aux_tri7_continuous_rpow hm0 q _))
    rw [intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  rw [hsplit, integral_pow]
  have hHB := aux_tri7_hb2 (q := q) hm0 hU
  rw [hW] at hHB
  have hs := aux_tri7_three_halves
  have hs0 : 0 ≤ ((3 : ℝ) / 2) ^ (-(5 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  set s := ((3 : ℝ) / 2) ^ (-(5 : ℝ) / 2)
  have hU5 : 0 ≤ U ^ 5 := pow_nonneg hU 5
  have h1 := mul_le_mul_of_nonneg_left hHB hc0
  have key : c * (3 / 2 / (5 * m) * (U ^ 5 * s)) ≤ U ^ 5 / 5 := by
    have e : c * (3 / 2 / (5 * m) * (U ^ 5 * s)) = U ^ 5 / 5 * (c * (3 / 2) * s / m) := by
      field_simp
    rw [e]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one hm0).2 ?_)
    have : c * (3 / 2) * s ≤ 35 / 16 * (3 / 2) * (10 / 27) := by
      have := mul_le_mul hc (le_refl (3 / 2 : ℝ)) (by norm_num) (by norm_num)
      exact mul_le_mul this hs hs0 (by norm_num)
    linarith
  norm_num
  linarith
theorem tri_hb {d : ℕ} (hd : 3 ≤ d) {ℓ q A : ℝ} (hℓ : 0 < ℓ) (hq : 0 < q) (hA0 : 0 ≤ A)
    (hA : A < π / 2) :
    q ^ (d - 1) / ((d : ℝ) - 1) *
        ∫ u in (0 : ℝ)..Real.tan A,
          u ^ (d - 3) * (1 - T d / ℓ ^ 2 * (ℓ ^ 2 + q ^ 2 + q ^ 2 * u ^ 2) ^ (-((d : ℝ) - 2) / 2))
      ≤ ∫ x in (0 : ℝ)..A, Nprofile d ℓ (q / Real.cos x) * Real.sin x ^ (d - 3) := by
  have hcosA : ∀ x ∈ Set.Icc 0 A, 0 < Real.cos x := fun x hx =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  have hm0 : 0 < ℓ ^ 2 + q ^ 2 := by positivity
  set g : ℝ → ℝ := fun u => u ^ (d - 3) *
    (1 - T d / ℓ ^ 2 * (ℓ ^ 2 + q ^ 2 + q ^ 2 * u ^ 2) ^ (-((d : ℝ) - 2) / 2)) with hg
  have hgc : Continuous g := (continuous_pow _).mul
    (continuous_const.sub (continuous_const.mul (aux_tri7_continuous_rpow hm0 q _)))
  have huIcc : Set.uIcc 0 A = Set.Icc 0 A := Set.uIcc_of_le hA0
  have hcos2 : ContinuousOn (fun x => 1 / Real.cos x ^ 2) (Set.Icc 0 A) :=
    continuousOn_const.div (Real.continuous_cos.pow 2).continuousOn
      fun x hx => (pow_pos (hcosA x hx) 2).ne'
  have hsub : ∫ u in (0 : ℝ)..Real.tan A, g u =
      ∫ x in (0 : ℝ)..A, (g ∘ Real.tan) x * (1 / Real.cos x ^ 2) := by
    rw [intervalIntegral.integral_comp_mul_deriv (f := Real.tan)
      (f' := fun x => 1 / Real.cos x ^ 2) ?_ ?_ hgc, Real.tan_zero]
    · intro x hx; rw [huIcc] at hx; exact Real.hasDerivAt_tan (hcosA x hx).ne'
    · rw [huIcc]; exact hcos2
  calc q ^ (d - 1) / ((d : ℝ) - 1) * ∫ u in (0 : ℝ)..Real.tan A, g u
      = ∫ x in (0 : ℝ)..A, q ^ (d - 1) / ((d : ℝ) - 1) *
          ((g ∘ Real.tan) x * (1 / Real.cos x ^ 2)) := by
        rw [hsub, intervalIntegral.integral_const_mul]
    _ ≤ ∫ x in (0 : ℝ)..A, Nprofile d ℓ (q / Real.cos x) * Real.sin x ^ (d - 3) := by
        refine intervalIntegral.integral_mono_on hA0 ?_ ?_ fun x hx => ?_
        · refine ContinuousOn.intervalIntegrable ?_
          rw [huIcc]
          exact continuousOn_const.mul ((hgc.comp_continuousOn
            (Real.continuousOn_tan.mono fun x hx => (hcosA x hx).ne')).mul hcos2)
        · refine ContinuousOn.intervalIntegrable ?_
          rw [huIcc]
          exact ((aux_tri7_continuous_Nprofile d hℓ).comp_continuousOn
            (continuousOn_const.div Real.continuous_cos.continuousOn
              fun x hx => (hcosA x hx).ne')).mul (Real.continuous_sin.pow _).continuousOn
        · have hc := hcosA x hx
          have hs0 : 0 ≤ Real.sin x :=
            Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [Real.pi_pos, hx.2])
          have key := aux_tri7_Nprofile_ge hd hℓ (div_pos hq hc).le
          have hbase : ℓ ^ 2 + q ^ 2 + q ^ 2 * Real.tan x ^ 2 = ℓ ^ 2 + (q / Real.cos x) ^ 2 := by
            rw [Real.tan_eq_sin_div_cos, div_pow, div_pow]
            field_simp
            linear_combination q ^ 2 * Real.sin_sq_add_cos_sq x
          have e : q ^ (d - 1) / ((d : ℝ) - 1) * ((g ∘ Real.tan) x * (1 / Real.cos x ^ 2)) =
              (q / Real.cos x) ^ (d - 1) / ((d : ℝ) - 1) *
                (1 - T d / ℓ ^ 2 * (ℓ ^ 2 + (q / Real.cos x) ^ 2) ^ (-((d : ℝ) - 2) / 2)) *
                Real.sin x ^ (d - 3) := by
            simp only [Function.comp, hg]
            rw [hbase, Real.tan_eq_sin_div_cos]
            generalize (1 - T d / ℓ ^ 2 * (ℓ ^ 2 + (q / Real.cos x) ^ 2) ^ (-((d : ℝ) - 2) / 2))
              = F
            rw [show d - 1 = (d - 3) + 2 by omega, pow_add, div_pow, div_pow, pow_add]
            have hd1 : (d : ℝ) - 1 ≠ 0 := by
              have : (3 : ℝ) ≤ d := by exact_mod_cast hd
              linarith
            field_simp
            ring
          rw [e]
          exact mul_le_mul_of_nonneg_right key (pow_nonneg hs0 _)
theorem tan_arccos_sq {q ρ : ℝ} (hq : 0 < q) (hqρ : q ≤ ρ) :
    Real.tan (Real.arccos (q / ρ)) ^ 2 = ρ ^ 2 / q ^ 2 - 1 := by
  have hρ : 0 < ρ := lt_of_lt_of_le hq hqρ
  have ht1 : q / ρ ≤ 1 := (div_le_one hρ).2 hqρ
  have ht0 : 0 < q / ρ := div_pos hq hρ
  rw [Real.tan_arccos, div_pow, Real.sq_sqrt (by nlinarith)]
  field_simp
theorem tri_seven {ℓ q : ℝ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ < tau 7) (hq2 : rho2 ℓ ≤ q)
    (hq3 : q < rho3 ℓ) :
    0 ≤ ∫ x in (0 : ℝ)..Real.arccos (q / rho3 ℓ),
      Nprofile 7 ℓ (q / Real.cos x) * Real.sin x ^ 4 := by
  have hτ := tau_seven_sq_le
  have hℓ0 : 0 < ℓ := by linarith
  have hℓsq : ℓ ^ 2 < 4 / 3 := by
    have := pow_lt_pow_left₀ hℓ' hℓ0.le two_ne_zero
    linarith
  have hρ3 := rho3_pos (ℓ := ℓ) (by linarith)
  have hsum := sq_add_rho3_sq (ℓ := ℓ) (by linarith)
  have hρ2sq : rho2 ℓ ^ 2 = 4 / 3 - ℓ ^ 2 := Real.sq_sqrt (by linarith)
  have hρ2pos : 0 < rho2 ℓ := Real.sqrt_pos.2 (by linarith)
  have hq : 0 < q := lt_of_lt_of_le hρ2pos hq2
  have hqsq : rho2 ℓ ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hρ2pos.le hq2 2
  have hA0 := Real.arccos_nonneg (q / rho3 ℓ)
  have hA := Real.arccos_lt_pi_div_two.2 (div_pos hq hρ3)
  have hU0 := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hA0 hA.le
  have hU2 := tan_arccos_sq hq hq3.le
  have hW : ℓ ^ 2 + q ^ 2 + q ^ 2 * Real.tan (Real.arccos (q / rho3 ℓ)) ^ 2 = 3 / 2 := by
    have : q ^ 2 * (rho3 ℓ ^ 2 / q ^ 2 - 1) = rho3 ℓ ^ 2 - q ^ 2 := by field_simp
    rw [hU2, this]; linarith
  have h := tri_hb (d := 7) (by norm_num) hℓ0 hq hA0 hA
  have hin := aux_tri7_inner hℓ hU0 hW (by linarith)
  refine le_trans ?_ h
  have e : (-(((7 : ℕ) : ℝ) - 2) / 2) = -(5 : ℝ) / 2 := by norm_num
  rw [e]
  exact mul_nonneg (div_nonneg (pow_nonneg hq.le _) (by norm_num)) hin
end Sausage.Deep
end
end
section
open scoped Real
noncomputable section
namespace Sausage.Deep
private lemma aux_tri6_phi_deriv {s : ℝ} (hs : -1 < s) :
    HasDerivAt
      (fun s : ℝ => s ^ 2 / 2 - 2 * s ^ 3 / 3 + 3 * s ^ 4 / 4 - Real.log (1 + s) + s / (1 + s))
      (s ^ 4 * (4 + 3 * s) / (1 + s) ^ 2) s := by
  have h1 : (1 + s) ≠ 0 := by linarith
  have hl : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + s)) s := by
    have := ((hasDerivAt_id s).const_add 1).log h1
    simpa using this
  have hd : HasDerivAt (fun s : ℝ => s / (1 + s)) ((1 * (1 + s) - s * 1) / (1 + s) ^ 2) s :=
    (hasDerivAt_id s).div ((hasDerivAt_id s).const_add 1) h1
  have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2 - 2 * s ^ 3 / 3 + 3 * s ^ 4 / 4)
      (s - 2 * s ^ 2 + 3 * s ^ 3) s := by
    have := (((hasDerivAt_pow 2 s).div_const 2).sub
      (((hasDerivAt_pow 3 s).const_mul 2).div_const 3)).add
      (((hasDerivAt_pow 4 s).const_mul 3).div_const 4)
    convert! this using 1
    push_cast; ring
  convert! (hp.sub hl).add hd using 1
  field_simp
  ring
theorem log_sub_div_le {s : ℝ} (hs : 0 ≤ s) :
    Real.log (1 + s) - s / (1 + s) ≤ s ^ 2 / 2 - 2 * s ^ 3 / 3 + 3 * s ^ 4 / 4 := by
  set φ : ℝ → ℝ :=
    fun s => s ^ 2 / 2 - 2 * s ^ 3 / 3 + 3 * s ^ 4 / 4 - Real.log (1 + s) + s / (1 + s)
    with hφ
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun s => s ^ 4 * (4 + 3 * s) / (1 + s) ^ 2) ?_ ?_ ?_
    · intro x hx
      exact (aux_tri6_phi_deriv (by simp at hx; linarith)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (aux_tri6_phi_deriv (by simp at hx; linarith)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      simp at hx
      positivity
  have := hmono (Set.mem_Ici.2 le_rfl) hs hs
  simp [φ] at this
  linarith
private lemma aux_tri6_rpow {w : ℝ} (hw : 0 < w) :
    w ^ (-((6 : ℝ) - 2) / 2) = (w ^ 2)⁻¹ := by
  rw [show -((6 : ℝ) - 2) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw.le,
    Real.rpow_natCast]
private lemma aux_tri6_Phi_deriv {m q : ℝ} (hm : 0 < m) (hq : 0 < q) (u : ℝ) :
    HasDerivAt (fun u : ℝ => 1 / (2 * q ^ 4) *
        (Real.log (m ^ 2 + q ^ 2 * u ^ 2) + m ^ 2 / (m ^ 2 + q ^ 2 * u ^ 2)))
      (u ^ 3 * ((m ^ 2 + q ^ 2 * u ^ 2) ^ 2)⁻¹) u := by
  have hw : 0 < m ^ 2 + q ^ 2 * u ^ 2 := by positivity
  have hg : HasDerivAt (fun u : ℝ => m ^ 2 + q ^ 2 * u ^ 2) (q ^ 2 * (2 * u)) u := by
    have := ((hasDerivAt_pow 2 u).const_mul (q ^ 2)).const_add (m ^ 2)
    convert! this using 1; push_cast; ring
  have h1 := hg.log hw.ne'
  have h2 := (hasDerivAt_const u (m ^ 2)).div hg hw.ne'
  convert! ((h1.add h2).const_mul (1 / (2 * q ^ 4))) using 1
  field_simp
  ring
theorem integral_u3_rpow {m q U : ℝ} (hm : 0 < m) (hq : 0 < q) (hU : 0 ≤ U) :
    ∫ u in (0 : ℝ)..U, u ^ 3 * (m ^ 2 + q ^ 2 * u ^ 2) ^ (-((6 : ℝ) - 2) / 2) =
      1 / (2 * q ^ 4) *
        (Real.log (1 + q ^ 2 * U ^ 2 / m ^ 2) -
          (q ^ 2 * U ^ 2 / m ^ 2) / (1 + q ^ 2 * U ^ 2 / m ^ 2)) := by
  have hw : ∀ u : ℝ, 0 < m ^ 2 + q ^ 2 * u ^ 2 := fun u => by positivity
  have hcongr : (fun u : ℝ => u ^ 3 * (m ^ 2 + q ^ 2 * u ^ 2) ^ (-((6 : ℝ) - 2) / 2)) =
      fun u => u ^ 3 * ((m ^ 2 + q ^ 2 * u ^ 2) ^ 2)⁻¹ := by
    funext u; rw [aux_tri6_rpow (hw u)]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => aux_tri6_Phi_deriv hm hq u)]
  · have hm2 : 0 < m ^ 2 := by positivity
    have hW := hw U
    have hlog : Real.log (1 + q ^ 2 * U ^ 2 / m ^ 2) =
        Real.log (m ^ 2 + q ^ 2 * U ^ 2) - Real.log (m ^ 2) := by
      rw [← Real.log_div hW.ne' hm2.ne']
      congr 1; field_simp
    rw [hlog]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    field_simp
    ring
  · exact (Continuous.intervalIntegrable (by
      exact (continuous_pow 3).mul
        (Continuous.inv₀ (by fun_prop) fun u => (pow_pos (hw u) 2).ne')) _ _)
theorem box_ineq_six {ℓ x : ℝ} (hℓ : 1 ≤ ℓ) (hx : 4 / 3 ≤ x) (hx' : x ≤ 3 / 2) :
    T 6 * (23 / 6 - 13 / (2 * x) + 27 / (8 * x ^ 2)) ≤ x ^ 2 * ℓ ^ 2 := by
  have hpi := Real.pi_gt_d2
  have hx0 : 0 < x := by linarith
  have hB : 23 / 6 - 13 / (2 * x) + 27 / (8 * x ^ 2) =
      (92 * x ^ 2 - 156 * x + 81) / (24 * x ^ 2) := by
    field_simp; ring
  have hBpos : 0 ≤ (92 * x ^ 2 - 156 * x + 81) := by nlinarith [sq_nonneg (x - 1)]
  have hl2 : x ^ 2 ≤ x ^ 2 * ℓ ^ 2 := le_mul_of_one_le_right (sq_nonneg x) (by nlinarith)
  refine le_trans ?_ hl2
  rw [T_six, hB, div_mul_div_comm, div_le_iff₀ (by positivity)]
  have hpoly : 32 * (92 * x ^ 2 - 156 * x + 81) ≤ 3.14 * (5 * (24 * x ^ 4)) := by
    nlinarith [sq_nonneg (x - 4 / 3),
      mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (x - 4 / 3)), pow_le_pow_left₀ (by norm_num) hx 2]
  have : 3.14 * (5 * (24 * x ^ 4)) ≤ π * (5 * (24 * x ^ 4)) :=
    mul_le_mul_of_nonneg_right hpi.le (by positivity)
  nlinarith
theorem tri_six {ℓ q : ℝ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ < tau 6) (hq2 : rho2 ℓ ≤ q)
    (hq3 : q < rho3 ℓ) :
    0 ≤ ∫ x in (0 : ℝ)..Real.arccos (q / rho3 ℓ),
      Nprofile 6 ℓ (q / Real.cos x) * Real.sin x ^ 3 := by
  have hT6 : 0 < T 6 := by rw [T_six]; positivity
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ2 : ℓ ^ 2 < 4 / 3 :=
    lt_of_lt_of_le (pow_lt_pow_left₀ hℓ' hℓ0.le (by norm_num)) tau_six_sq_le
  have hρ2 : rho2 ℓ ^ 2 = 4 / 3 - ℓ ^ 2 := Real.sq_sqrt (by linarith)
  have hρ2pos : 0 < rho2 ℓ := Real.sqrt_pos.2 (by linarith)
  have hq0 : 0 < q := lt_of_lt_of_le hρ2pos hq2
  have hq2' : 4 / 3 - ℓ ^ 2 ≤ q ^ 2 := by
    rw [← hρ2]; exact pow_le_pow_left₀ hρ2pos.le hq2 2
  have hρ3sq : ℓ ^ 2 + rho3 ℓ ^ 2 = 3 / 2 := sq_add_rho3_sq (by linarith)
  have hρ3pos : 0 < rho3 ℓ := rho3_pos (by linarith)
  have hq3' : q ^ 2 < rho3 ℓ ^ 2 := pow_lt_pow_left₀ hq3 hq0.le (by norm_num)
  have hA0 : 0 ≤ Real.arccos (q / rho3 ℓ) := Real.arccos_nonneg _
  have hA : Real.arccos (q / rho3 ℓ) < π / 2 :=
    Real.arccos_lt_pi_div_two.2 (div_pos hq0 hρ3pos)
  have hU0 : 0 ≤ Real.tan (Real.arccos (q / rho3 ℓ)) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hA0 hA.le
  have hU2 : Real.tan (Real.arccos (q / rho3 ℓ)) ^ 2 = rho3 ℓ ^ 2 / q ^ 2 - 1 :=
    tan_arccos_sq hq0 hq3.le
  have hb := tri_hb (d := 6) (by norm_num) hℓ0 hq0 hA0 hA
  simp only [Nat.cast_ofNat, show (6 : ℕ) - 3 = 3 from rfl, show (6 : ℕ) - 1 = 5 from rfl] at hb
  refine le_trans ?_ hb
  set U := Real.tan (Real.arccos (q / rho3 ℓ)) with hUdef
  set m := Real.sqrt (ℓ ^ 2 + q ^ 2) with hmdef
  have hm2 : m ^ 2 = ℓ ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
  set c := T 6 / ℓ ^ 2 with hc
  have hw : ∀ u : ℝ, 0 < m ^ 2 + q ^ 2 * u ^ 2 := fun u => by positivity
  have hfun :
      (fun u : ℝ => u ^ 3 * (1 - c * (ℓ ^ 2 + q ^ 2 + q ^ 2 * u ^ 2) ^ (-((6 : ℝ) - 2) / 2)))
      = fun u => u ^ 3 - c * (u ^ 3 * (m ^ 2 + q ^ 2 * u ^ 2) ^ (-((6 : ℝ) - 2) / 2)) := by
    funext u; rw [hm2]; ring
  have hcont : Continuous fun u : ℝ => u ^ 3 * (m ^ 2 + q ^ 2 * u ^ 2) ^ (-((6 : ℝ) - 2) / 2) :=
    (continuous_pow 3).mul ((by fun_prop : Continuous fun u : ℝ => m ^ 2 + q ^ 2 * u ^ 2).rpow_const
      fun u => Or.inl (hw u).ne')
  rw [hfun, intervalIntegral.integral_sub ((continuous_pow 3).intervalIntegrable _ _)
    ((hcont.const_mul c).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    integral_pow, integral_u3_rpow hm hq0 hU0]
  set x := m ^ 2 with hx
  have hV : q ^ 2 * U ^ 2 = 3 / 2 - x := by
    rw [hU2, hm2]; field_simp; linarith
  set s := q ^ 2 * U ^ 2 / x with hsdef
  have hx0 : 0 < x := by positivity
  have hx43 : 4 / 3 ≤ x := by rw [hm2]; linarith
  have hx32 : x ≤ 3 / 2 := by rw [hm2]; linarith
  have hs0 : 0 ≤ s := div_nonneg (by positivity) hx0.le
  have hsx : q ^ 2 * U ^ 2 = s * x := by rw [hsdef]; field_simp
  have hs : s = 3 / (2 * x) - 1 := by rw [hsdef, hV]; field_simp
  have hB : 1 - 4 * s / 3 + 3 * s ^ 2 / 2 = 23 / 6 - 13 / (2 * x) + 27 / (8 * x ^ 2) := by
    rw [hs]; field_simp; ring
  have hbox := box_ineq_six hℓ hx43 hx32
  rw [← hB] at hbox
  have hg := log_sub_div_le hs0
  set g := Real.log (1 + s) - s / (1 + s)
  have hU4 : U ^ 4 = (s * x) ^ 2 / q ^ 4 := by
    rw [← hsx]; field_simp
  have hc0 : 0 ≤ c := by positivity
  have hnum : 0 ≤ ℓ ^ 2 * (s * x) ^ 2 - 2 * T 6 * g := by
    have h1 : 2 * T 6 * g ≤ 2 * T 6 * (s ^ 2 / 2 - 2 * s ^ 3 / 3 + 3 * s ^ 4 / 4) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    have h2 : 0 ≤ s ^ 2 * (x ^ 2 * ℓ ^ 2 - T 6 * (1 - 4 * s / 3 + 3 * s ^ 2 / 2)) :=
      mul_nonneg (sq_nonneg s) (sub_nonneg.2 hbox)
    nlinarith
  refine mul_nonneg (by positivity) ?_
  convert! (show 0 ≤ (ℓ ^ 2 * (s * x) ^ 2 - 2 * T 6 * g) / (4 * ℓ ^ 2 * q ^ 4) by positivity)
    using 1
  rw [show (3 : ℕ) + 1 = 4 from rfl, hU4, hc]
  push_cast
  field_simp
  ring
end Sausage.Deep
end
end
section
noncomputable section
open MeasureTheory Set
namespace Sausage
private def f5 (ℓ r : ℝ) : ℝ := 1 - T 5 * (ℓ ^ 2 + r ^ 2) ^ (-(5 : ℝ) / 2)
theorem Nprofile_five_eq_integral (ℓ R : ℝ) :
    Nprofile 5 ℓ R = ∫ t in (0 : ℝ)..R, f5 ℓ t * t ^ 3 := by
  unfold Nprofile f5
  norm_num
private lemma aux_kn_w_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) : 0 < ℓ ^ 2 + t ^ 2 := by positivity
private lemma aux_kn_continuous_f5 {ℓ : ℝ} (hℓ : 0 < ℓ) : Continuous (f5 ℓ) := by
  change Continuous fun r : ℝ => 1 - T 5 * (ℓ ^ 2 + r ^ 2) ^ (-(5 : ℝ) / 2)
  exact continuous_const.sub (continuous_const.mul
    ((continuous_const.add (continuous_pow 2)).rpow_const fun t =>
      Or.inl (aux_kn_w_pos hℓ t).ne'))
private lemma aux_kn_hasDerivAt_F {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 4 / 4 - T 5 * (2 / (3 * ℓ) - (ℓ ^ 2 + t ^ 2) ^ (-(1 : ℝ) / 2) +
      ℓ ^ 2 / 3 * (ℓ ^ 2 + t ^ 2) ^ (-(3 : ℝ) / 2))) (f5 ℓ t * t ^ 3) t := by
  have hw := aux_kn_w_pos hℓ t
  have h2 : HasDerivAt (fun t : ℝ => ℓ ^ 2 + t ^ 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1)) t :=
    (hasDerivAt_pow 2 t).const_add _
  have hA := h2.rpow_const (p := -(1 : ℝ) / 2) (Or.inl hw.ne')
  have hB := h2.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hw.ne')
  have h4 := (hasDerivAt_pow 4 t).div_const 4
  have := h4.sub ((((hasDerivAt_const t (2 / (3 * ℓ))).sub hA).add
    (hB.const_mul (ℓ ^ 2 / 3))).const_mul (T 5))
  convert! this using 1
  have e1 : (ℓ ^ 2 + t ^ 2) ^ (-(1 : ℝ) / 2 - 1) =
      (ℓ ^ 2 + t ^ 2) ^ (-(5 : ℝ) / 2) * (ℓ ^ 2 + t ^ 2) := by
    rw [show -(1 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 + 1 by norm_num, Real.rpow_add hw, Real.rpow_one]
  have e2 : (ℓ ^ 2 + t ^ 2) ^ (-(3 : ℝ) / 2 - 1) = (ℓ ^ 2 + t ^ 2) ^ (-(5 : ℝ) / 2) := by
    congr 1; norm_num
  rw [e1, e2, f5]
  norm_num
  ring
theorem Nprofile_five_eq {ℓ ρ : ℝ} (hℓ : 0 < ℓ) (hρ : 0 ≤ ρ) :
    Nprofile 5 ℓ ρ = ρ ^ 4 / 4 - T 5 * (2 / (3 * ℓ) - (ℓ ^ 2 + ρ ^ 2) ^ (-(1 : ℝ) / 2) +
      ℓ ^ 2 / 3 * (ℓ ^ 2 + ρ ^ 2) ^ (-(3 : ℝ) / 2)) := by
  have _ := hρ
  rw [Nprofile_five_eq_integral, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => aux_kn_hasDerivAt_F hℓ t)
    (((aux_kn_continuous_f5 hℓ).mul (continuous_pow 3)).intervalIntegrable _ _)]
  have hsq : ∀ x : ℝ, (ℓ ^ 2 + (0 : ℝ) ^ 2) ^ x = ℓ ^ (2 * x) := by
    intro x
    rw [show ℓ ^ 2 + (0 : ℝ) ^ 2 = ℓ ^ 2 by ring, ← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]
    norm_num
  have h1 : (ℓ ^ 2 + (0 : ℝ) ^ 2) ^ (-(1 : ℝ) / 2) = ℓ⁻¹ := by
    rw [hsq, show 2 * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have h3 : (ℓ ^ 2 + (0 : ℝ) ^ 2) ^ (-(3 : ℝ) / 2) = (ℓ ^ 3)⁻¹ := by
    rw [hsq, show 2 * (-(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hℓ.le,
      Real.rpow_natCast]
  have hz : 2 / (3 * ℓ) - ℓ⁻¹ + ℓ ^ 2 / 3 * (ℓ ^ 3)⁻¹ = 0 := by
    field_simp; ring
  rw [h1, h3, hz]
  ring
set_option maxHeartbeats 1600000 in
private lemma five_rational {z : ℝ} (ha : (11547/10000 : ℝ) ≤ z)
    (hb : z ≤ (1265/1000 : ℝ)) :
    -(79/2000:ℝ) + 73/200*(z^2-4/3) - 71/200*(z^2-4/3)^2 ≤
      1/4 - 5*(2*z+1)/(8*z^3*(z+1)^2) := by
  have hz : 0 < z := by linarith
  have hd : 0 < 8*z^3*(z+1)^2 := by positivity
  apply (le_sub_iff_add_le).2
  rw [add_comm]
  apply (le_sub_iff_add_le).1 ?_
  apply (div_le_iff₀ hd).2
  let t : ℝ := z - 11547/10000
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 ≤ (1103/10000 : ℝ) - t := by dsimp [t]; linarith
  have hp : 0 ≤ (56243853430918102883967633674316673/12500000000000000000000000000000000000 : ℝ) +
      (71712598825375889534961378663637/2500000000000000000000000000000000 : ℝ) * (1103/10000-t) +
      (115126600867394099344405418643/62500000000000000000000000000 : ℝ) * t * (1103/10000-t) +
      (12456883576713734331610566851/56250000000000000000000000 : ℝ) * t^3 +
      (7157341814432009786724299/11250000000000000000000 : ℝ) * t^4 +
      (862814538321864644017/1125000000000000000 : ℝ) * t^5 +
      (9309224520596779/18750000000000 : ℝ) * t^6 +
      (339630201653/1875000000 : ℝ) * t^7 +
      (8798533/250000 : ℝ) * t^8 +
      (71/25 : ℝ) * t^9 := by positivity
  dsimp [t] at hp
  nlinarith only [hp]
set_option maxHeartbeats 1600000 in
private lemma five_closed {l r z : ℝ} (hl : 0 < l) (hr : 0 ≤ r)
    (hz : 0 < z) (he : l^2+r^2 = z^2) :
    Nprofile 5 l r = r^4 * (1/4 - 5*(2*z+l)/(8*l*z^3*(z+l)^2)) := by
  rw [Nprofile_five_eq hl hr, T_five, he]
  have hpow (a : ℝ) : (z^2)^a = z^(2*a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    norm_num
  have h1 : (z^2)^(-(1:ℝ)/2) = z⁻¹ := by
    rw [hpow]; norm_num [Real.rpow_neg_one]
  have h3 : (z^2)^(-(3:ℝ)/2) = (z^3)⁻¹ := by
    rw [hpow, show (2:ℝ)*(-3/2) = -((3:ℕ):ℝ) by norm_num,
      Real.rpow_neg hz.le, Real.rpow_natCast]
  rw [h1, h3]
  have h4 : r^4 = (z^2-l^2)^2 := by
    rw [show r^4 = (r^2)^2 by ring, show r^2 = z^2-l^2 by linarith]
  rw [h4]
  have hzl : z+l ≠ 0 := ne_of_gt (add_pos hz hl)
  field_simp [ne_of_gt hl, ne_of_gt hz, hzl]
  <;> ring
set_option maxHeartbeats 1600000 in
private lemma five_reduce {l z : ℝ} (hl : 1 ≤ l) (hz : 0 < z) :
    1/4 - 5*(2*z+1)/(8*z^3*(z+1)^2) ≤
      1/4 - 5*(2*z+l)/(8*l*z^3*(z+l)^2) := by
  have hl0 : 0 < l := by linarith
  suffices hh : 5*(2*z+l)/(8*l*z^3*(z+l)^2) ≤
      5*(2*z+1)/(8*z^3*(z+1)^2) by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hl1 : 0 ≤ l-1 := sub_nonneg.mpr hl
  have hp : 0 ≤ (l-1) * (2*z^3 + (4*l+4)*z^2 +
      (2*l^2+4*l+2)*z + l^2+l) := by positivity
  have hm := mul_nonneg hp (show 0 ≤ 40*z^3 by positivity)
  nlinarith only [hm]
theorem five_poly {l r : ℝ} (hl : 1 ≤ l) (hr : 0 < r)
    (hx : 4/3 ≤ l^2+r^2) (hy : l^2+r^2 ≤ 8/5) :
    r^4 * (-(79/2000:ℝ) + 73/200*(l^2+r^2-4/3) -
      71/200*(l^2+r^2-4/3)^2) ≤ Nprofile 5 l r := by
  let z := Real.sqrt (l^2+r^2)
  have hsum : 0 ≤ l^2+r^2 := by positivity
  have hzsq : z^2 = l^2+r^2 := Real.sq_sqrt hsum
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz : 0 < z := by nlinarith
  have ha : (11547/10000:ℝ) ≤ z := by nlinarith
  have hb : z ≤ (1265/1000:ℝ) := by nlinarith
  rw [five_closed (by linarith) hr.le hz hzsq.symm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← hzsq]
  exact le_trans (five_rational ha hb) (five_reduce hl hz)
end Sausage
end
end
noncomputable section
namespace Sausage.Deep
open scoped Real
lemma nLow {d : ℕ} (hd : 1 ≤ d) {l r : ℝ} (hl : 1 ≤ l) (hr : 0 < r)
    (h : tau d ^ 2 ≤ l ^ 2) : 0 ≤ Nprofile d l r := by
  have hs := Nprofile_mono_of_tau_sq_le hd (show 0 < l by linarith) le_rfl hr.le (by simpa using h)
  simpa [Nprofile] using hs
lemma nHigh {d : ℕ} (hd : 8 ≤ d) {l r : ℝ} (hl : 1 ≤ l) (hr : 0 < r)
    (hb : 4/3 ≤ l^2+r^2) : 0 ≤ Nprofile d l r := by
  have ht := tau_sq_le_four_thirds hd
  by_cases ha : l^2 ≤ 4/3
  · have hs : rho2 l ≤ r := Real.sqrt_le_iff.mpr ⟨hr.le, by linarith⟩
    refine (Nprofile_rho2_nonneg hd hl ha).trans
      (Nprofile_mono_of_tau_sq_le (by omega) (by linarith) (Real.sqrt_nonneg _) hs ?_)
    unfold rho2
    rw [Real.sq_sqrt (sub_nonneg.mpr ha)]
    linarith
  exact nLow (by omega) hl hr (by linarith)
lemma nBand {d : ℕ} (hd : 5 ≤ d) {l r : ℝ} (hl : 1 ≤ l) (hr : 0 < r)
    (hb : 3/2 ≤ l^2+r^2) (hb' : l^2+r^2 ≤ 8/5) : 0 ≤ Nprofile d l r := by
  by_cases hhigh : 8 ≤ d
  · exact nHigh hhigh hl hr (by linarith)
  by_cases h5 : d = 5
  · subst d
    refine le_trans ?_ (five_poly hl hr (by linarith) hb')
    apply mul_nonneg (by positivity)
    generalize he : l^2 + r^2 - 4/3 = t
    have h1 : 0 ≤ t-1/6 := by linarith
    have h2 : 0 ≤ 4/15-t := by linarith
    nlinarith only [mul_nonneg h1 h2, h1]
  have h6 : 6 ≤ d := by omega
  have h7 : d ≤ 7 := by omega
  have ht := tau_sq_le_three_halves_of_six_seven h6 h7
  by_cases ha : l^2 ≤ 3/2
  · have hs : rho3 l ≤ r := Real.sqrt_le_iff.mpr ⟨hr.le, by linarith⟩
    refine (Nprofile_rho3_nonneg h6 h7 hl ha).trans
      (Nprofile_mono_of_tau_sq_le (by omega) (by linarith) (Real.sqrt_nonneg _) hs ?_)
    rw [sq_add_rho3_sq ha]
    exact ht
  exact nLow (by omega) hl hr (by linarith)
lemma nTri {d : ℕ} (hd : 6 ≤ d) {l q : ℝ} (hl : 1 ≤ l) (hq : 0 < q)
    (hb : 4/3 ≤ l^2+q^2) (hb' : l^2+q^2 < 3/2) :
    0 ≤ ∫ x in (0 : ℝ)..Real.arccos (q / Real.sqrt (3/2-l^2)),
      Nprofile d l (q / Real.cos x) * Real.sin x ^ (d-3) := by
  have hq2 : rho2 l ≤ q := Real.sqrt_le_iff.mpr ⟨hq.le, by linarith⟩
  have hq3 : q < rho3 l := Real.lt_sqrt_of_sq_lt (by linarith)
  by_cases h : d ≤ 7 ∧ l < tau d
  · obtain ⟨h7, ht⟩ := h
    interval_cases d
    · exact tri_six hl ht hq2 hq3
    · exact tri_seven hl ht hq2 hq3
  have hpos := hq.trans hq3
  have hA : Real.arccos (q / rho3 l) < π/2 :=
    Real.arccos_lt_pi_div_two.mpr (div_pos hq hpos)
  refine intervalIntegral.integral_nonneg (Real.arccos_nonneg _) fun x hx => ?_
  have h0 := hx.1
  have h1 : x < π/2 := lt_of_le_of_lt hx.2 hA
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  refine mul_nonneg ?_ (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)) _)
  by_cases hh : 8 ≤ d
  · have hqr : q ≤ q / Real.cos x := le_div_iff₀ hc |>.mpr
      (mul_le_of_le_one_right hq.le (Real.cos_le_one x))
    exact nHigh hh hl (div_pos hq hc) (by nlinarith)
  have ht : tau d ≤ l := le_of_not_gt fun he => h ⟨by omega, he⟩
  exact nLow (by omega) hl (div_pos hq hc) (pow_le_pow_left₀ (tau_pos d).le ht 2)
end Sausage.Deep
end
section
open MeasureTheory Set
noncomputable section
namespace Sausage
def cscCap (x : ℝ) : ℝ :=
  if Real.sin x = 0 then Real.sqrt 2 else min (1 / Real.sin x) (Real.sqrt 2)
def wRad (L x : ℝ) : ℝ :=
  if x < Real.pi / 2 then min (min (L / 2 / Real.cos x) (Real.sqrt 2)) (cscCap x) else 1
def F (d : ℕ) (l x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (wRad (2*l) t ^ d - T d) * Real.sin t ^ (d-2)
private lemma profile_cos_pos {x : ℝ} (hx : 0 ≤ x) (hx' : x < Real.pi / 2) :
    0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx'⟩
private lemma profile_radius_sq (l x : ℝ) (hc : Real.cos x ≠ 0) :
    l ^ 2 + (l * Real.tan x) ^ 2 = (l / Real.cos x) ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, mul_pow, div_pow, div_pow]
  field_simp [hc]
  linear_combination l ^ 2 * Real.sin_sq_add_cos_sq x
theorem wRad_eq_sec_of_profile_bound {l x : ℝ} (hl : 1 ≤ l)
    (hx : 0 ≤ x) (hx' : x < Real.pi / 2)
    (ha : l ^ 2 + (l * Real.tan x) ^ 2 ≤ 8 / 5) :
    wRad (2*l) x = l / Real.cos x := by
  have hc := profile_cos_pos hx hx'
  have hl0 : 0 < l := by linarith
  have hq : 0 < l / Real.cos x := div_pos hl0 hc
  have hq2 : (l / Real.cos x) ^ 2 ≤ 8 / 5 := by
    rw [← profile_radius_sq l x hc.ne']; exact ha
  have hcap : l / Real.cos x ≤ Real.sqrt 2 := by
    apply (sq_le_sq₀ hq.le (Real.sqrt_nonneg 2)).1
    rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hR : l * Real.tan x ≤ 1 := by
    nlinarith [sq_nonneg (l - 1), sq_nonneg (l * Real.tan x - 1)]
  have hprod : l / Real.cos x * Real.sin x = l * Real.tan x := by
    rw [Real.tan_eq_sin_div_cos]; ring
  have hcsc : l / Real.cos x ≤ cscCap x := by
    unfold cscCap
    split_ifs with hs
    · exact hcap
    · have hs0 : 0 < Real.sin x := lt_of_le_of_ne
        (Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])) (Ne.symm hs)
      exact le_min ((le_div_iff₀ hs0).2 (by rw [hprod]; exact hR)) hcap
  simp only [wRad, if_pos hx']
  rw [show 2*l/2 = l by ring, min_eq_left hcap, min_eq_left hcsc]
private lemma profile_rpow (d : ℕ) {l x : ℝ} (hl : 0 < l) (hc : 0 < Real.cos x) :
    (l ^ 2 + (l * Real.tan x) ^ 2) ^ (-(d : ℝ) / 2) =
      ((l / Real.cos x) ^ d)⁻¹ := by
  rw [profile_radius_sq l x hc.ne', ← Real.rpow_natCast (l / Real.cos x) 2,
    ← Real.rpow_mul (div_pos hl hc).le]
  push_cast
  rw [show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring,
    Real.rpow_neg (div_pos hl hc).le, Real.rpow_natCast]
theorem profile_change_integrand {d : ℕ} (hd : 2 ≤ d) {l x : ℝ}
    (hl : 0 < l) (hc : 0 < Real.cos x) :
    ((l / Real.cos x) ^ d - T d) * Real.sin x ^ (d - 2) =
      l * (((1 - T d * (l ^ 2 + (l * Real.tan x) ^ 2) ^ (-(d : ℝ) / 2)) *
        (l * Real.tan x) ^ (d - 2)) * (l * (1 / Real.cos x ^ 2))) := by
  rw [profile_rpow d hl hc, Real.tan_eq_sin_div_cos]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  simp only [Nat.add_sub_cancel, pow_add, pow_two, div_pow, mul_pow]
  field_simp [hl.ne', hc.ne']
  <;> ring
private lemma profile_density_continuous (d : ℕ) {l : ℝ} (hl : 0 < l) :
    Continuous (fun r : ℝ => (1 - T d * (l ^ 2 + r ^ 2) ^ (-(d : ℝ) / 2)) * r ^ (d - 2)) := by
  have hpow : Continuous (fun r : ℝ => (l ^ 2 + r ^ 2) ^ (-(d : ℝ) / 2)) :=
    (continuous_const.add (continuous_pow 2)).rpow_const fun r =>
      Or.inl (add_pos_of_pos_of_nonneg (pow_pos hl 2) (sq_nonneg r)).ne'
  exact (continuous_const.sub (continuous_const.mul hpow)).mul (continuous_pow _)
set_option maxHeartbeats 1600000 in
theorem F_eq {d : ℕ} (hd : 5 ≤ d) {l x : ℝ} (hl : 1 ≤ l)
    (hx : 0 ≤ x) (hx' : x < Real.pi/2)
    (ha : l^2 + (l * Real.tan x)^2 ≤ 8/5) :
    F d l x = l * Nprofile d l (l * Real.tan x) := by
  have hl0 : 0 < l := by linarith
  have hcos : ∀ t ∈ Icc 0 x, 0 < Real.cos t := fun t ht =>
    profile_cos_pos ht.1 (lt_of_le_of_lt ht.2 hx')
  let g : ℝ → ℝ := fun r =>
    (1 - T d * (l ^ 2 + r ^ 2) ^ (-(d : ℝ) / 2)) * r ^ (d - 2)
  have hg : Continuous g := profile_density_continuous d hl0
  have hder : ∀ t ∈ uIcc 0 x,
      HasDerivAt (fun t => l * Real.tan t) (l * (1 / Real.cos t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    exact (Real.hasDerivAt_tan (hcos t ht).ne').const_mul l
  have hdc : ContinuousOn (fun t => l * (1 / Real.cos t ^ 2)) (uIcc 0 x) := by
    rw [uIcc_of_le hx]
    exact continuousOn_const.mul (continuousOn_const.div (Real.continuous_cos.pow 2).continuousOn
      (fun t ht => (pow_pos (hcos t ht) 2).ne'))
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := x) (f := fun t => l * Real.tan t)
    (f' := fun t => l * (1 / Real.cos t ^ 2)) (g := g) hder hdc hg
  simp only [Real.tan_zero, mul_zero] at hsub
  unfold F Nprofile
  calc
    (∫ t in (0 : ℝ)..x, (wRad (2*l) t ^ d - T d) * Real.sin t ^ (d-2)) =
        ∫ t in (0 : ℝ)..x, l * ((g ∘ (fun t => l * Real.tan t)) t *
          (l * (1 / Real.cos t ^ 2))) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx] at ht
      have htan : Real.tan t ≤ Real.tan x :=
        Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hx'⟩
          ⟨by linarith [Real.pi_pos], hx'⟩ ht.2
      have htan0 : 0 ≤ Real.tan t := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
          (hcos t ht).le
      have hR : l * Real.tan t ≤ l * Real.tan x := mul_le_mul_of_nonneg_left htan hl0.le
      have hat : l ^ 2 + (l * Real.tan t) ^ 2 ≤ 8 / 5 := by
        have hs := pow_le_pow_left₀ (mul_nonneg hl0.le htan0) hR 2
        linarith
      dsimp only
      rw [wRad_eq_sec_of_profile_bound hl ht.1 (lt_of_le_of_lt ht.2 hx') hat]
      exact profile_change_integrand (by omega) hl0 (hcos t ht)
    _ = l * (∫ r in (0 : ℝ)..(l * Real.tan x), g r) := by
      rw [intervalIntegral.integral_const_mul, hsub]
theorem wRad_mono_L {L L' x : ℝ} (hLL : L ≤ L') (hx0 : 0 ≤ x) :
    wRad L x ≤ wRad L' x := by
  unfold wRad
  split_ifs with h
  · have hcos := profile_cos_pos hx0 h
    exact min_le_min_right _ (min_le_min_right _
      (div_le_div_of_nonneg_right (by linarith) hcos.le))
  · exact le_rfl
open Real
theorem K_eq_integral_sin_pow {d : ℕ} (hd : 1 ≤ d) :
    K d = ∫ t in (0 : ℝ)..π, Real.sin t ^ d := by
  have hrec : ∀ m : ℕ, 1 ≤ m → K (m + 2) = ((m : ℝ) + 1) / ((m : ℝ) + 2) * K m := by
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h1 := kappa_add_two (j + 1)
    have h2 := kappa_add_two j
    have hk0 := kappa_pos j
    have hk1 := kappa_pos (j + 1)
    simp only [K, show j + 1 + 2 - 1 = j + 2 by omega, show j + 1 - 1 = j by omega]
    rw [h1, h2]
    push_cast
    field_simp
    ring
  have hirec : ∀ m : ℕ, (∫ t in (0 : ℝ)..π, Real.sin t ^ (m + 2)) =
      ((m : ℝ) + 1) / ((m : ℝ) + 2) * ∫ t in (0 : ℝ)..π, Real.sin t ^ m := by
    intro m
    rw [integral_sin_pow]
    simp
  have key : ∀ n : ℕ, K (n + 1) = (∫ t in (0 : ℝ)..π, Real.sin t ^ (n + 1)) ∧
      K (n + 2) = ∫ t in (0 : ℝ)..π, Real.sin t ^ (n + 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [K, kappa_one, kappa_zero, integral_sin]; norm_num
      · rw [K_two]; simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 2 = (n + 1) + 2 by ring, hrec (n + 1) (by omega), hirec (n + 1), ih.1]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact (key n).1
private lemma aux_kernel_one_le_cscCap {x : ℝ} (hs : 0 ≤ Real.sin x) : 1 ≤ cscCap x := by
  unfold cscCap
  split_ifs with h
  · exact Real.one_lt_sqrt_two.le
  · have hpos : 0 < Real.sin x := lt_of_le_of_ne hs (Ne.symm h)
    refine le_min ?_ Real.one_lt_sqrt_two.le
    rw [le_div_iff₀ hpos, one_mul]
    exact Real.sin_le_one x
theorem one_le_wRad {L x : ℝ} (hL : 2 ≤ L) (hx0 : 0 ≤ x) (hxπ : x ≤ π) : 1 ≤ wRad L x := by
  unfold wRad
  split_ifs with h
  · have hcos := profile_cos_pos hx0 h
    refine le_min (le_min ?_ Real.one_lt_sqrt_two.le)
      (aux_kernel_one_le_cscCap (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ))
    rw [le_div_iff₀ hcos, one_mul]
    linarith [Real.cos_le_one x]
  · exact le_rfl
theorem wRad_le_sqrt_two {L x : ℝ} (hx0 : 0 ≤ x) : wRad L x ≤ Real.sqrt 2 := by
  unfold wRad
  split_ifs
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact Real.one_lt_sqrt_two.le
private lemma aux_kernel_measurable_cscCap : Measurable cscCap :=
  Measurable.ite (measurableSet_eq_fun Real.measurable_sin measurable_const) measurable_const
    ((measurable_const.div Real.measurable_sin).min measurable_const)
theorem measurable_wRad (L : ℝ) : Measurable (wRad L) :=
  Measurable.ite measurableSet_Iio
    (((measurable_const.div Real.measurable_cos).min measurable_const).min
      aux_kernel_measurable_cscCap) measurable_const
theorem wRad_of_half_pi_le {L x : ℝ} (hx : π / 2 ≤ x) : wRad L x = 1 := by
  simp [wRad, not_lt.mpr hx]
theorem wRad_two_eq_sec {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    wRad 2 x = 1 / Real.cos x := by
  have hxπ : x < π / 2 := by linarith [Real.pi_pos]
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hxπ⟩
  have hsc : Real.sin x ≤ Real.cos x := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)
  have hc4 : Real.sqrt 2 / 2 ≤ Real.cos x := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsec : 1 / Real.cos x ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ hc]; nlinarith
  have hcsc : 1 / Real.cos x ≤ cscCap x := by
    unfold cscCap
    split_ifs with hs
    · exact hsec
    · have hs0 : 0 < Real.sin x := lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [Real.pi_pos])) (Ne.symm hs)
      exact le_min (one_div_le_one_div_of_le hs0 hsc) hsec
  unfold wRad
  simp only [hxπ, ↓reduceIte]
  rw [show (2 : ℝ) / 2 / Real.cos x = 1 / Real.cos x by ring,
    min_eq_left hsec, min_eq_left hcsc]
theorem wRad_two_eq_csc {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x < π / 2) :
    wRad 2 x = 1 / Real.sin x := by
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hcs : Real.cos x ≤ Real.sin x := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)
  have hs4 : Real.sqrt 2 / 2 ≤ Real.sin x := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1.le h0
  have hs : 0 < Real.sin x := lt_of_lt_of_le hc hcs
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcsc : 1 / Real.sin x ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ hs]; nlinarith
  have hsec : 1 / Real.sin x ≤ 1 / Real.cos x := one_div_le_one_div_of_le hc hcs
  unfold wRad cscCap
  simp only [h1, hs.ne', ↓reduceIte]
  rw [show (2 : ℝ) / 2 / Real.cos x = 1 / Real.cos x by ring,
    min_eq_left hcsc, min_eq_right (le_min hsec hcsc)]
private lemma aux_kp_piece_sec (n : ℕ) :
    ∫ x in (0 : ℝ)..π / 4, wRad 2 x ^ (n + 2) * Real.sin x ^ n = 1 / ((n : ℝ) + 1) := by
  have hcos : ∀ x ∈ uIcc (0 : ℝ) (π / 4), Real.cos x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le (by positivity)] at hx
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], by
      linarith [Real.pi_pos, hx.2]⟩).ne'
  have heq : EqOn (fun x => wRad 2 x ^ (n + 2) * Real.sin x ^ n)
      (fun x => Real.tan x ^ n * (1 / Real.cos x ^ 2)) (uIcc 0 (π / 4)) := by
    intro x hx
    have hc := hcos x hx
    rw [uIcc_of_le (by positivity)] at hx
    simp only
    rw [wRad_two_eq_sec hx.1 hx.2, Real.tan_eq_sin_div_cos]
    ring
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (π / 4), HasDerivAt
      (fun y => Real.tan y ^ (n + 1) / ((n : ℝ) + 1))
      (Real.tan x ^ n * (1 / Real.cos x ^ 2)) x := by
    intro x hx
    have h := ((Real.hasDerivAt_tan (hcos x hx)).pow (n + 1)).div_const ((n : ℝ) + 1)
    convert! h using 1
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp [Real.tan_pi_div_four]
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul ?_ ?_
    · exact (Real.continuousOn_tan.mono fun x hx => hcos x hx).pow n
    · exact continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2)
        fun x hx => pow_ne_zero 2 (hcos x hx)
private lemma aux_kp_piece_csc (n : ℕ) :
    ∫ x in π / 4..π / 2, wRad 2 x ^ (n + 2) * Real.sin x ^ n = 1 := by
  have hsin : ∀ x ∈ uIcc (π / 4) (π / 2), 0 < Real.sin x := by
    intro x hx
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hx.1])
      (by linarith [Real.pi_pos, hx.2])
  have heq : EqOn (fun x => wRad 2 x ^ (n + 2) * Real.sin x ^ n)
      (fun x => 1 / Real.sin x ^ 2) (uIcc (π / 4) (π / 2)) := by
    intro x hx
    have hs := (hsin x hx).ne'
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
    simp only
    rcases hx.2.lt_or_eq with hlt | heq
    · rw [wRad_two_eq_csc hx.1 hlt, div_pow, one_pow, pow_add]
      field_simp
    · rw [heq, wRad_of_half_pi_le le_rfl, Real.sin_pi_div_two]; simp
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ x ∈ uIcc (π / 4) (π / 2), HasDerivAt
      (fun y => -(Real.cos y / Real.sin y)) (1 / Real.sin x ^ 2) x := by
    intro x hx
    have hs := (hsin x hx).ne'
    have h := ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs).neg
    convert! h using 1
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · have h4 : Real.sin (π / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
    simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
  · refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.div (Real.continuous_sin.continuousOn.pow 2)
      fun x hx => pow_ne_zero 2 (hsin x hx).ne'
theorem profile_kernel_integrable (d : ℕ) {L a b : ℝ} (hL : 2 ≤ L)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    IntervalIntegrable (fun t => wRad L t ^ d * Real.sin t ^ (d-2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := Real.sqrt 2 ^ d) measure_Icc_lt_top.ne
    (((measurable_wRad L).pow_const _).mul
      (Real.continuous_sin.measurable.pow_const (d-2))).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 ≤ t := ha.trans ht.1
  have htp : t ≤ π := ht.2.trans hb
  have hw0 : 0 ≤ wRad L t := le_trans (by norm_num) (one_le_wRad hL ht0 htp)
  have hw : |wRad L t ^ d| ≤ Real.sqrt 2 ^ d := by
    rw [abs_pow, abs_of_nonneg hw0]
    exact pow_le_pow_left₀ hw0 (wRad_le_sqrt_two ht0) d
  have hs : |Real.sin t| ^ (d-2) ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
  rw [Real.norm_eq_abs, abs_mul, abs_pow (Real.sin t)]
  calc
    _ ≤ Real.sqrt 2 ^ d * 1 := mul_le_mul hw hs (by positivity) (by positivity)
    _ = _ := mul_one _
theorem profile_integrable (d : ℕ) {l a b : ℝ} (hl : 1 ≤ l)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    IntervalIntegrable (fun t => (wRad (2*l) t ^ d - T d) * Real.sin t ^ (d-2))
      volume a b := by
  simp_rw [sub_mul]
  exact (profile_kernel_integrable d (by linarith) ha hab hb).sub
    (((Real.continuous_sin.pow (d-2)).const_mul (T d)).intervalIntegrable _ _)
theorem F_one_half_pi {d : ℕ} (hd : 2 ≤ d) : F d 1 (π/2) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n+2 := ⟨d-2, by omega⟩
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hsin : (∫ t in (0:ℝ)..π/2, Real.sin t ^ n) =
      (∫ t in (0:ℝ)..π, Real.sin t ^ n) / 2 := by
    have hsym : (∫ t in (0:ℝ)..π/2, Real.sin t ^ n) =
        ∫ t in π/2..π, Real.sin t ^ n := by
      have h := intervalIntegral.integral_comp_sub_left (fun t => Real.sin t ^ n)
        (a := π/2) (b := π) π
      simp only [Real.sin_pi_sub, sub_self] at h
      rw [show π - π/2 = π/2 by ring] at h
      exact h.symm
    have his : Continuous (fun t : ℝ => sin t ^ n) := by fun_prop
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (his.intervalIntegrable 0 (π/2)) (his.intervalIntegrable (π/2) π)
    rw [← hsplit, ← hsym]
    ring
  have hK : K (n+2) = ((n:ℝ)+1)/((n:ℝ)+2) *
      (∫ t in (0:ℝ)..π, Real.sin t ^ n) := by
    rw [K_eq_integral_sin_pow (by omega), integral_sin_pow]
    simp
  have hkpos : 0 < K (n+2) := div_pos (kappa_pos _) (kappa_pos _)
  have hint : T (n+2) * (∫ t in (0:ℝ)..π/2, Real.sin t ^ n) =
      1 / ((n:ℝ)+1) + 1 := by
    rw [T, hsin]
    have hi : (∫ t in (0:ℝ)..π, Real.sin t ^ n) =
        K (n+2) * ((n:ℝ)+2) / ((n:ℝ)+1) := by
      rw [hK]; field_simp [hn, hn2]
    rw [hi]
    field_simp [hkpos.ne', hn, hn2]
    <;> ring
  have hi1 := profile_kernel_integrable (n+2) (L := 2) (a := 0) (b := π/4)
    le_rfl le_rfl (by positivity) (by linarith [Real.pi_pos])
  have hi2 := profile_kernel_integrable (n+2) (L := 2) (a := π/4) (b := π/2)
    le_rfl (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simp only [Nat.add_sub_cancel] at hi1 hi2
  have hi := hi1.trans hi2
  unfold F
  simp only [mul_one, Nat.add_sub_cancel]
  simp_rw [sub_mul]
  have hil : IntervalIntegrable (fun x => T (n+2) * sin x ^ n) volume 0 (π/2) :=
    (show Continuous (fun x => T (n+2) * sin x ^ n) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi hil,
    intervalIntegral.integral_const_mul, hint,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    aux_kp_piece_sec, aux_kp_piece_csc]
  ring
theorem F_mono_l {d : ℕ} {l l' x : ℝ} (hl : 1 ≤ l) (hll : l ≤ l')
    (hx : 0 ≤ x) (hxp : x ≤ π) : F d l x ≤ F d l' x := by
  apply intervalIntegral.integral_mono_on hx
    (profile_integrable d hl le_rfl hx hxp)
    (profile_integrable d (hl.trans hll) le_rfl hx hxp)
  intro t ht
  have htp : t ≤ π := ht.2.trans hxp
  apply mul_le_mul_of_nonneg_right
  · exact sub_le_sub_right (pow_le_pow_left₀
      (le_trans (by norm_num) (one_le_wRad (by linarith) ht.1 htp))
      (wRad_mono_L (by linarith) ht.1) d) _
  · exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 htp) _
theorem F_half_pi_nonneg {d : ℕ} (hd : 2 ≤ d) {l : ℝ} (hl : 1 ≤ l) :
    0 ≤ F d l (π/2) := by
  rw [← F_one_half_pi hd]
  exact F_mono_l le_rfl hl (by positivity) (by linarith [Real.pi_pos])
theorem profile_wRad_tail {l t : ℝ} (hl : 1 ≤ l)
    (ht : π/4 ≤ t) (ht' : t ≤ π/2) : wRad (2*l) t = 1 / Real.sin t := by
  rcases ht'.lt_or_eq with hlt | heq
  · have ht0 : 0 ≤ t := by linarith [Real.pi_pos]
    have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    apply le_antisymm
    · simp only [wRad, if_pos hlt, cscCap, if_neg hs.ne']
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← wRad_two_eq_csc ht hlt]
      exact wRad_mono_L (by linarith) ht0
  · subst t
    rw [wRad_of_half_pi_le le_rfl, Real.sin_pi_div_two, div_one]
theorem profile_wRad_antitone_tail {l : ℝ} (hl : 1 ≤ l) :
    AntitoneOn (wRad (2*l)) (Icc (π/4) (π/2)) := by
  intro s hs t ht hst
  rw [profile_wRad_tail hl hs.1 hs.2, profile_wRad_tail hl ht.1 ht.2]
  apply one_div_le_one_div_of_le
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hs.1])
      (by linarith [Real.pi_pos, hs.2])
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, hs.1]) ht.2 hst
theorem F_tail_nonneg {d : ℕ} (hd : 2 ≤ d) {l x : ℝ} (hl : 1 ≤ l)
    (hx : π/4 ≤ x) (hx' : x ≤ π/2) (hmid : 0 ≤ F d l (π/4)) :
    0 ≤ F d l x := by
  have hx0 : 0 ≤ x := by linarith [Real.pi_pos]
  have hxp : x ≤ π := by linarith [Real.pi_pos]
  have hwx0 : 0 ≤ wRad (2*l) x :=
    le_trans (by norm_num) (one_le_wRad (by linarith) hx0 hxp)
  by_cases hsign : T d ≤ wRad (2*l) x ^ d
  · have hadd := intervalIntegral.integral_add_adjacent_intervals
      (profile_integrable d hl (a := 0) le_rfl (b := π/4) (by positivity)
        (by linarith [Real.pi_pos]))
      (profile_integrable d hl (by positivity) hx hxp)
    have hpos : 0 ≤ ∫ t in π/4..x,
        (wRad (2*l) t ^ d - T d) * Real.sin t ^ (d-2) := by
      apply intervalIntegral.integral_nonneg hx
      intro t ht
      have ht0 : 0 ≤ t := by linarith [Real.pi_pos, ht.1]
      have htp : t ≤ π := ht.2.trans hxp
      apply mul_nonneg
      · apply sub_nonneg.mpr
        exact hsign.trans (pow_le_pow_left₀ hwx0
          (profile_wRad_antitone_tail hl ⟨ht.1, ht.2.trans hx'⟩ ⟨hx, hx'⟩ ht.2) d)
      · exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htp) _
    change F d l (π/4) + _ = F d l x at hadd
    linarith
  · have hadd := intervalIntegral.integral_add_adjacent_intervals
      (profile_integrable d hl le_rfl hx0 hxp)
      (profile_integrable d hl hx0 hx' (by linarith [Real.pi_pos]))
    have hneg : (∫ t in x..π/2,
        (wRad (2*l) t ^ d - T d) * Real.sin t ^ (d-2)) ≤ 0 := by
      calc
        _ ≤ ∫ _t in x..π/2, (0:ℝ) := by
          apply intervalIntegral.integral_mono_on hx'
            (profile_integrable d hl hx0 hx' (by linarith [Real.pi_pos]))
            (continuous_const.intervalIntegrable _ _)
          intro t ht
          have ht0 : 0 ≤ t := hx0.trans ht.1
          have htp : t ≤ π := by linarith [ht.2, Real.pi_pos]
          apply mul_nonpos_of_nonpos_of_nonneg
          · apply sub_nonpos.mpr
            exact (pow_le_pow_left₀
              (le_trans (by norm_num) (one_le_wRad (by linarith) ht0 htp))
              (profile_wRad_antitone_tail hl ⟨hx, hx'⟩ ⟨hx.trans ht.1, ht.2⟩ ht.1) d).trans
              (le_of_not_ge hsign)
          · exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htp) _
        _ = 0 := by simp
    change F d l x + _ = F d l (π/2) at hadd
    have hend := F_half_pi_nonneg hd hl
    linarith
end Sausage
end
end
noncomputable section
open scoped Real
namespace Sausage
lemma T_edge {d : ℕ} (hd : 5 ≤ d) : T d ≤ (Real.sqrt (8/5)) ^ d := by
  by_cases h5 : d = 5
  · subst d
    rw [T_five]
    have hs : (6:ℝ)/5 ≤ Real.sqrt (8/5) := Real.le_sqrt_of_sq_le (by norm_num)
    exact le_trans (by norm_num : (15:ℝ)/8 ≤ (6/5:ℝ)^5)
      (pow_le_pow_left₀ (by norm_num) hs 5)
  have ht : tau d ^ 2 ≤ 4/3 := by
    by_cases h8 : 8 ≤ d
    · exact tau_sq_le_four_thirds h8
    exact Deep.tau_sq_le_four_thirds_of_six_seven (by omega) (by omega)
  rw [← tau_pow (by omega : 1 ≤ d)]
  exact pow_le_pow_left₀ (tau_pos d).le (Real.le_sqrt_of_sq_le (by linarith)) _
lemma edge_nonneg {d : ℕ} (hd : 5 ≤ d) {l x : ℝ} (hl : 1 ≤ l)
    (hx : 0 ≤ x) (hx' : x < π/2) (h : l / Real.cos x = Real.sqrt (8/5)) :
    0 ≤ F d l x := by
  have he : l^2 + (l * Real.tan x)^2 = 8/5 := by
    rw [profile_radius_sq l x (profile_cos_pos hx hx').ne', h, Real.sq_sqrt (by norm_num)]
  rw [F_eq hd hl hx hx' he.le]
  refine mul_nonneg (by linarith) ?_
  have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
  have ht : 0 ≤ Real.tan x := by
    rw [Real.tan_eq_sin_div_cos]; exact div_nonneg hs (profile_cos_pos hx hx').le
  rcases (mul_nonneg (by linarith : 0 ≤ l) ht).eq_or_lt with hz|hp
  · rw [← hz]; simp [Nprofile]
  exact Deep.nBand hd hl hp (by linarith) he.le
lemma quarter_nonneg {d : ℕ} (hd : 5 ≤ d) {l x : ℝ} (hl : 1 ≤ l)
    (hx : 0 ≤ x) (hx' : x ≤ π/4) (ha : 8/5 ≤ l^2 + (l * Real.tan x)^2) :
    0 ≤ F d l x := by
  let s := Real.sqrt (8/5)
  have hs : 1 ≤ s := Real.le_sqrt_of_sq_le (by norm_num)
  have hs0 : 0 < s := by linarith
  have hx2 : x < π/2 := by linarith [Real.pi_pos]
  have hxπ : x ≤ π := by linarith [Real.pi_pos]
  have hxcos := profile_cos_pos hx hx2
  by_cases h : 1 ≤ s * Real.cos x
  · have h0 : s * Real.cos x ≤ l := by
      apply (le_div_iff₀ hxcos).mp
      apply (Real.sqrt_le_iff).mpr
      rw [profile_radius_sq l x hxcos.ne'] at ha
      exact ⟨div_nonneg (by linarith) hxcos.le, ha⟩
    exact (edge_nonneg hd h hx hx2 (mul_div_cancel_right₀ s hxcos.ne')).trans
      (F_mono_l h h0 hx hxπ)
  let y := Real.arccos (1/s)
  have hy : 0 ≤ y := Real.arccos_nonneg _
  have he : Real.cos y = 1/s :=
    Real.cos_arccos (by linarith [one_div_pos.mpr hs0]) ((div_le_one hs0).mpr hs)
  have hxy : y ≤ x := by
    have h1 : Real.cos x ≤ 1/s := (le_div_iff₀ hs0).mpr (by rw [mul_comm]; exact le_of_not_ge h)
    simpa only [Real.arccos_cos hx hxπ] using Real.antitone_arccos h1
  have hstart : 0 ≤ F d 1 y := edge_nonneg hd le_rfl hy (hxy.trans_lt hx2)
    (by rw [he, one_div_one_div])
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (profile_integrable d (l := 1) le_rfl le_rfl hy (hxy.trans hxπ))
    (profile_integrable d le_rfl hy hxy hxπ)
  have hint : 0 ≤ ∫ t in y..x, (wRad (2*1) t ^ d - T d) * Real.sin t ^ (d-2) := by
    refine intervalIntegral.integral_nonneg hxy fun t ht => ?_
    have ht0 := hy.trans ht.1
    have htπ := ht.2.trans hxπ
    have hcos := profile_cos_pos ht0 (ht.2.trans_lt hx2)
    refine mul_nonneg (sub_nonneg.mpr ?_) (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htπ) _)
    rw [mul_one, wRad_two_eq_sec ht0 (ht.2.trans hx')]
    refine (T_edge hd).trans (pow_le_pow_left₀ hs0.le ?_ _)
    have htc := Real.cos_le_cos_of_nonneg_of_le_pi hy htπ ht.1
    rw [he] at htc
    exact (le_div_iff₀ hcos).mpr (by rw [mul_comm]; exact (le_div_iff₀ hs0).mp htc)
  refine le_trans ?_ (F_mono_l le_rfl hl hx hxπ)
  unfold F
  rw [← hadd]
  exact add_nonneg hstart hint
theorem F_safe {d : ℕ} (hd : 5 ≤ d) {l x : ℝ} (hl : 1 ≤ l)
    (hx : 0 ≤ x) (hx' : x ≤ π/2)
    (ha : x = π/2 ∨ 8/5 ≤ l^2 + (l * Real.tan x)^2) : 0 ≤ F d l x := by
  by_cases h : π/4 ≤ x
  · apply F_tail_nonneg (by omega) hl h hx'
    apply quarter_nonneg hd hl (by positivity) le_rfl
    rw [Real.tan_pi_div_four]
    nlinarith
  exact quarter_nonneg hd hl hx (le_of_not_ge h) (ha.resolve_left (by linarith [Real.pi_pos]))
end Sausage
end
section
namespace Sausage
open scoped Real
open MeasureTheory Set
noncomputable def lp (t : ℝ) := -(79/2000:ℝ) + 73/200*t - 71/200*t^2
noncomputable def Jp (a q y : ℝ) :=
  ∫ x in (0:ℝ)..Real.arctan (y/q),
    (q / Real.cos x)^4 * lp (a + (q / Real.cos x)^2 - 4/3) * Real.sin x ^ 2
noncomputable def momentPrimitive (t q y : ℝ) :=
  q * (lp t * y^3 / 3 + (73/200 - 71/100*t) * y^5 / 5 - (71/200) * y^7 / 7)
lemma momentPrimitive_deriv (t q y : ℝ) :
    HasDerivAt (momentPrimitive t q) (q * y^2 * lp (t+y^2)) y := by
  unfold momentPrimitive
  convert! (((((hasDerivAt_id y).pow 3).const_mul (lp t)).div_const 3).add
    ((((hasDerivAt_id y).pow 5).const_mul (73/200 - 71/100*t)).div_const 5) |>.sub
    ((((hasDerivAt_id y).pow 7).const_mul (71/200)).div_const 7)).const_mul q using 1 <;>
    dsimp <;> unfold lp <;> ring
lemma cos_pos_interval {v x : ℝ} (hv : v < Real.pi / 2)
    (hx : x ∈ Icc 0 v) : 0 < Real.cos x := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have := Real.pi_pos; linarith [hx.1]
  · exact hx.2.trans_lt hv
set_option maxHeartbeats 1600000 in
lemma Jp_eq {a q y : ℝ} (hq : 0 < q) (hy : 0 ≤ y) :
    Jp a q y = momentPrimitive (a+q^2-4/3) q y := by
  have hv : 0 ≤ Real.arctan (y/q) := Real.arctan_nonneg.mpr (div_nonneg hy hq.le)
  have hc : ∀ x ∈ uIcc 0 (Real.arctan (y/q)), Real.cos x ≠ 0 := by
    intro x hx
    exact (cos_pos_interval (Real.arctan_lt_pi_div_two _) (by simpa [uIcc_of_le hv] using hx)).ne'
  have hd : ∀ x ∈ uIcc 0 (Real.arctan (y/q)),
      HasDerivAt (fun x => momentPrimitive (a+q^2-4/3) q (q*Real.tan x))
        ((q / Real.cos x)^4 * lp (a + (q / Real.cos x)^2 - 4/3) * Real.sin x ^ 2) x := by
    intro x hx
    have hsq : (q / Real.cos x)^2 = q^2 + (q*Real.tan x)^2 := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hc x hx]
      linarith [Real.sin_sq_add_cos_sq x]
    have ha : a+q^2-4/3+(q*Real.tan x)^2 = a+(q/Real.cos x)^2-4/3 := by
      rw [hsq]; ring
    convert! (momentPrimitive_deriv (a+q^2-4/3) q (q*Real.tan x)).comp x
      ((Real.hasDerivAt_tan (hc x hx)).const_mul q) using 1
    rw [ha, Real.tan_eq_sin_div_cos]
    field_simp [hc x hx]
    <;> ring
  have hi : IntervalIntegrable (fun x =>
      (q / Real.cos x)^4 * lp (a + (q / Real.cos x)^2 - 4/3) * Real.sin x ^ 2)
      volume 0 (Real.arctan (y/q)) := by
    apply ContinuousOn.intervalIntegrable
    have hquot : ContinuousOn (fun x : ℝ => q/Real.cos x)
        (uIcc 0 (Real.arctan (y/q))) :=
      continuousOn_const.div Real.continuous_cos.continuousOn hc
    unfold lp
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  unfold Jp
  rw [he, Real.tan_arctan, Real.tan_zero, mul_zero]
  have hcancel : q*(y/q) = y := by field_simp [hq.ne']
  rw [hcancel]
  simp [momentPrimitive]
set_option maxHeartbeats 1600000 in
lemma moment_quadratic_nonneg {t s r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/6)
    (hs : 1/6-t ≤ s) (hs' : s ≤ 4/15-t) (hr : r = 4/15-t) :
    0 ≤ lp t + 3/10*(73/200-71/100*t)*(r+s) - (71/200)/7*(r^2+r*s+s^2) := by
  let u := s+t-1/6
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : u ≤ 1/10 := by dsimp [u]; linarith
  have he : lp t + 3/10*(73/200-71/100*t)*(r+s) - (71/200)/7*(r^2+r*s+s^2) =
      143/210000 + 11141/105000*t + 447/7000*u +
      71/875*t*(1/6-t) + 71/1400*u*(1/10-u) + 213/3500*u*(1/6-t) := by
    rw [hr]; dsimp [u, lp]; ring
  rw [he]
  have h₁ := mul_nonneg ht (sub_nonneg.mpr ht')
  have h₂ := mul_nonneg hu (sub_nonneg.mpr hu')
  have h₃ := mul_nonneg hu (sub_nonneg.mpr ht')
  nlinarith
theorem Jp_pos {a q R : ℝ} (hq : 0 < q) (hb : 4/3 ≤ a+q^2)
    (hb' : a+q^2 < 3/2) (hr : 0 < R) (hr' : a+q^2+R^2 = 8/5) :
    0 ≤ Jp a q R := by
  rw [Jp_eq hq hr.le]
  have h := moment_quadratic_nonneg (t := a+q^2-4/3) (s := R^2) (r := R^2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have he : momentPrimitive (a+q^2-4/3) q R = q*R^3/3 *
      (lp (a+q^2-4/3) + 3/10*(73/200-71/100*(a+q^2-4/3))*(R^2+R^2) -
        (71/200)/7*((R^2)^2+R^2*R^2+(R^2)^2)) := by
    unfold momentPrimitive; ring
  rw [he]
  exact mul_nonneg (by positivity) h
noncomputable def outerPrimitive (t p q y : ℝ) :=
  p*q*(lp t*y^2/6 + (73/200-71/100*t)*y^4/20 - (71/200)*y^6/42)
lemma outerPrimitive_deriv (t p q y : ℝ) :
    HasDerivAt (outerPrimitive t p q)
      (p*q*(lp t*y/3 + (73/200-71/100*t)*y^3/5 - (71/200)*y^5/7)) y := by
  unfold outerPrimitive
  convert! (((((hasDerivAt_id y).pow 2).const_mul (lp t)).div_const 6).add
    ((((hasDerivAt_id y).pow 4).const_mul (73/200 - 71/100*t)).div_const 20) |>.sub
    ((((hasDerivAt_id y).pow 6).const_mul (71/200)).div_const 42)).const_mul (p*q) using 1 <;>
    dsimp <;> ring
set_option maxHeartbeats 1600000 in
lemma Lp_eq {a q R p : ℝ} (hq : 0 < q) (hr : 0 < R) (hp : 0 < p) (hp' : p < R) :
    (∫ x in (0:ℝ)..Real.arccos (p/R), Jp a q (p / Real.cos x) * Real.sin x) =
    p*q*(R^2-p^2)/6 * (lp (a+q^2-4/3) +
      3/10*(73/200-71/100*(a+q^2-4/3))*(R^2+p^2) -
      (71/200)/7*(R^4+R^2*p^2+p^4)) := by
  have hv := Real.arccos_nonneg (p/R)
  have hv' : Real.arccos (p/R) < Real.pi/2 :=
    Real.arccos_lt_pi_div_two.mpr (div_pos hp hr)
  have hc : ∀ x ∈ uIcc 0 (Real.arccos (p/R)), 0 < Real.cos x := by
    intro x hx
    exact cos_pos_interval hv' (by simpa [uIcc_of_le hv] using hx)
  have he : (∫ x in (0:ℝ)..Real.arccos (p/R), Jp a q (p / Real.cos x) * Real.sin x) =
      ∫ x in (0:ℝ)..Real.arccos (p/R),
        momentPrimitive (a+q^2-4/3) q (p/Real.cos x) * Real.sin x := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [Jp_eq hq (div_nonneg hp.le (hc x hx).le)]
  rw [he]
  have hd : ∀ x ∈ uIcc 0 (Real.arccos (p/R)),
      HasDerivAt (fun x => outerPrimitive (a+q^2-4/3) p q (p/Real.cos x))
        (momentPrimitive (a+q^2-4/3) q (p/Real.cos x)*Real.sin x) x := by
    intro x hx
    convert! (outerPrimitive_deriv (a+q^2-4/3) p q (p/Real.cos x)).comp x
      ((hasDerivAt_const x p).div (Real.hasDerivAt_cos x) (hc x hx).ne') using 1
    unfold momentPrimitive
    field_simp [(hc x hx).ne']
    <;> ring
  have hi : IntervalIntegrable (fun x =>
      momentPrimitive (a+q^2-4/3) q (p/Real.cos x)*Real.sin x)
      volume 0 (Real.arccos (p/R)) := by
    apply ContinuousOn.intervalIntegrable
    have hquot : ContinuousOn (fun x : ℝ => p/Real.cos x)
        (uIcc 0 (Real.arccos (p/R))) :=
      continuousOn_const.div Real.continuous_cos.continuousOn (fun x hx => (hc x hx).ne')
    unfold momentPrimitive
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hpr : p/R ≤ 1 := (div_le_one hr).mpr hp'.le
  have hpr' : -1 ≤ p/R := by have := div_pos hp hr; linarith
  rw [Real.cos_arccos hpr' hpr, Real.cos_zero, div_one]
  have hcanc : p/(p/R) = R := by field_simp [hp.ne', hr.ne']
  rw [hcanc]
  unfold outerPrimitive
  ring
theorem Lp_pos {a q R p : ℝ} (hq : 0 < q) (hb : 4/3 ≤ a+q^2)
    (hb' : a+q^2 < 3/2) (hr : 0 < R) (hr' : a+q^2+R^2 = 8/5)
    (hp : 0 < p) (hp' : p < R) (hbound : 3/2 ≤ a+q^2+p^2) :
    0 ≤ ∫ x in (0:ℝ)..Real.arccos (p/R), Jp a q (p / Real.cos x) * Real.sin x := by
  rw [Lp_eq hq hr hp hp']
  have hs : p^2 ≤ R^2 := by nlinarith
  have h := moment_quadratic_nonneg (t := a+q^2-4/3) (s := p^2) (r := R^2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have he : (R^2)^2 = R^4 := by ring
  have he' : (p^2)^2 = p^4 := by ring
  rw [he, he'] at h
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hp.le hq.le) (sub_nonneg.mpr hs))
    (by norm_num)) h
end Sausage
end
section
open MeasureTheory Set
open scoped Real
noncomputable section
namespace Sausage.Axis
theorem cut_zero (q : ℝ) : cut q 0 = Real.pi / 2 := by simp [cut]
theorem cut_pos (q m : ℝ) : 0 < cut q m := by
  have := Real.arctan_lt_pi_div_two (q*m)
  dsimp [cut]; linarith
theorem cut_le_half_pi {q m : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m) :
    cut q m ≤ Real.pi / 2 := by
  have := Real.arctan_nonneg.mpr (mul_nonneg hq hm)
  dsimp [cut]; linarith
theorem cut_eq_arctan {q m : ℝ} (hq : 0 < q) (hm : 0 < m) :
    cut q m = Real.arctan (1 / (q*m)) := by
  simpa [cut, one_div] using (Real.arctan_inv_of_pos (mul_pos hq hm)).symm
theorem cut_lt_half_pi {q m : ℝ} (hq : 0 < q) (hm : 0 < m) :
    cut q m < Real.pi / 2 := by
  rw [cut_eq_arctan hq hm]
  exact Real.arctan_lt_pi_div_two _
theorem mul_tan_cut {q m : ℝ} (hq : 0 < q) (hm : 0 < m) :
    q * Real.tan (cut q m) = 1/m := by
  rw [cut_eq_arctan hq hm, Real.tan_arctan]
  field_simp
def first (d : ℕ) (l : ℝ) : ℝ → ℝ :=
  ray d l (fun x => wRad (2*l) x ^ d - T d)
theorem first_eq_F (d : ℕ) (l m : ℝ) : first d l m = F d l (cut l m) := rfl
section ProfileInterfaces
variable
  (hF_eq : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
    0 ≤ x → x < Real.pi/2 → l^2 + (l * Real.tan x)^2 ≤ 8/5 →
    F d l x = l * Nprofile d l (l * Real.tan x))
  (hF_nonneg : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
    0 ≤ x → x ≤ Real.pi/2 →
    (x = Real.pi/2 ∨ 8/5 ≤ l^2 + (l * Real.tan x)^2) → 0 ≤ F d l x)
include hF_eq in
theorem first_profile {d : ℕ} (hd : 5 ≤ d) {l m : ℝ} (hl : 1 ≤ l)
    (hm : 0 < m) (ha : l^2 + (1/m)^2 ≤ 8/5) :
    first d l m = l * Nprofile d l (1/m) := by
  have hl0 : 0 < l := by linarith
  rw [first_eq_F, hF_eq hd hl (cut_pos l m).le (cut_lt_half_pi hl0 hm)
    (by simpa only [mul_tan_cut hl0 hm] using ha), mul_tan_cut hl0 hm]
include hF_nonneg in
theorem first_zero_nonneg {d : ℕ} (hd : 5 ≤ d) {l : ℝ} (hl : 1 ≤ l) :
    0 ≤ first d l 0 := by
  rw [first_eq_F, cut_zero]
  exact hF_nonneg hd hl (by positivity) le_rfl (Or.inl rfl)
include hF_nonneg in
theorem first_far_nonneg {d : ℕ} (hd : 5 ≤ d) {l m : ℝ}
    (hl : 1 ≤ l) (hm : 0 < m) (ha : 8/5 ≤ l^2 + (1/m)^2) :
    0 ≤ first d l m := by
  have hl0 : 0 < l := by linarith
  rw [first_eq_F]
  exact hF_nonneg hd hl (cut_pos l m).le (cut_le_half_pi hl0.le hm.le)
    (Or.inr (by simpa only [mul_tan_cut hl0 hm] using ha))
include hF_eq hF_nonneg in
theorem first_nonneg_of_profile_band {d : ℕ} (hd : 5 ≤ d) {l c : ℝ}
    (hl : 1 ≤ l)
    (hN : ∀ r : ℝ, 0 < r → c ≤ l^2+r^2 → l^2+r^2 ≤ 8/5 →
      0 ≤ Nprofile d l r)
    {m : ℝ} (hm : 0 < m) (ha : c ≤ l^2+(1/m)^2) :
    0 ≤ first d l m := by
  by_cases hb : l^2+(1/m)^2 ≤ 8/5
  · rw [first_profile hF_eq hd hl hm hb]
    exact mul_nonneg (by linarith) (hN _ (by positivity) ha hb)
  · exact first_far_nonneg hF_nonneg hd hl hm (le_of_not_ge hb)
end ProfileInterfaces
theorem integral_nonneg_of_prefix_bound {f g : ℝ → ℝ} {b c : ℝ}
    (hb : 0 ≤ b) (hbc : b ≤ c)
    (hf : IntervalIntegrable f volume 0 b)
    (hg : IntervalIntegrable g volume 0 b)
    (ht : IntervalIntegrable g volume b c)
    (hfg : ∀ x ∈ Icc 0 b, f x ≤ g x)
    (hprefix : 0 ≤ ∫ x in (0:ℝ)..b, f x)
    (htail : ∀ x ∈ Icc b c, 0 ≤ g x) :
    0 ≤ ∫ x in (0:ℝ)..c, g x := by
  have hle := intervalIntegral.integral_mono_on hb hf hg hfg
  have hn := intervalIntegral.integral_nonneg (μ := volume) hbc htail
  rw [← intervalIntegral.integral_add_adjacent_intervals hg ht]
  linarith
theorem five_first_lower
    (hF_eq : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
      0 ≤ x → x < Real.pi/2 → l^2 + (l * Real.tan x)^2 ≤ 8/5 →
      F d l x = l * Nprofile d l (l * Real.tan x))
    (hpoly : ∀ {l r : ℝ}, 1 ≤ l → 0 < r → 4/3 ≤ l^2+r^2 →
      l^2+r^2 ≤ 8/5 → r^4 * lp (l^2+r^2-4/3) ≤ Nprofile 5 l r)
    {l q x : ℝ} (hl : 1 ≤ l) (hq : 0 < q) (hc : 0 < Real.cos x)
    (ha : 4/3 ≤ l^2+(q/Real.cos x)^2)
    (hb : l^2+(q/Real.cos x)^2 ≤ 8/5) :
    l * ((q/Real.cos x)^4 * lp (l^2+(q/Real.cos x)^2-4/3)) ≤
      first 5 l (Real.cos x/q) := by
  have he : 1/(Real.cos x/q) = q/Real.cos x := by field_simp
  rw [first_profile hF_eq (by omega) hl (div_pos hc hq) (by simpa only [he] using hb), he]
  exact mul_le_mul_of_nonneg_left (hpoly hl (div_pos hq hc) ha hb) (by linarith)
end Sausage.Axis
namespace Sausage.Axis
lemma sec_sq_identity {q x : ℝ} (hc : Real.cos x ≠ 0) :
    (q / Real.cos x)^2 = q^2 + (q * Real.tan x)^2 := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
  nlinarith [congrArg (fun z : ℝ => q^2*z) (Real.sin_sq_add_cos_sq x)]
lemma sec_bounds {q y x : ℝ} (hq : 0 < q) (hy : 0 ≤ y)
    (hx : x ∈ Icc 0 (Real.arctan (y/q))) :
    0 < Real.cos x ∧ q^2 ≤ (q/Real.cos x)^2 ∧
      (q/Real.cos x)^2 ≤ q^2+y^2 := by
  have hv := Real.arctan_lt_pi_div_two (y/q)
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hx.1], hx.2.trans_lt hv⟩
  have ht0 : 0 ≤ Real.tan x := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1
      (by linarith [hx.2, Real.pi_pos])) hc.le
  have htm : Real.tan x ≤ y/q := by
    rw [← Real.tan_arctan (y/q)]
    apply Real.strictMonoOn_tan.monotoneOn
    · exact ⟨by linarith [Real.pi_pos, hx.1], hx.2.trans_lt hv⟩
    · exact Real.arctan_mem_Ioo _
    · exact hx.2
  have hqt : q * Real.tan x ≤ y := by
    have := (le_div_iff₀ hq).mp htm
    nlinarith
  refine ⟨hc, ?_, ?_⟩
  · rw [sec_sq_identity hc.ne']; nlinarith [sq_nonneg (q*Real.tan x)]
  · rw [sec_sq_identity hc.ne']
    have := pow_le_pow_left₀ (mul_nonneg hq.le ht0) hqt 2
    linarith
lemma Nprofile_continuous {d : ℕ} {l : ℝ} (hl : 0 < l) :
    Continuous (Nprofile d l) := by
  have hc : Continuous (fun r : ℝ =>
      (1-T d*(l^2+r^2)^(-(d:ℝ)/2))*r^(d-2)) := by
    have hp : Continuous (fun r : ℝ => (l^2+r^2)^(-(d:ℝ)/2)) :=
      (continuous_const.add (continuous_pow 2)).rpow_const fun r =>
        Or.inl (add_pos_of_pos_of_nonneg (pow_pos hl 2) (sq_nonneg r)).ne'
    exact (continuous_const.sub (continuous_const.mul hp)).mul (continuous_pow _)
  exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
section Five
variable
  (hF_eq : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
    0 ≤ x → x < Real.pi/2 → l^2 + (l * Real.tan x)^2 ≤ 8/5 →
    F d l x = l * Nprofile d l (l * Real.tan x))
  (hpoly : ∀ {l r : ℝ}, 1 ≤ l → 0 < r → 4/3 ≤ l^2+r^2 →
    l^2+r^2 ≤ 8/5 → r^4 * lp (l^2+r^2-4/3) ≤ Nprofile 5 l r)
include hF_eq hpoly in
theorem five_Jp_lower {l q y : ℝ} (hl : 1 ≤ l) (hq : 0 < q) (hy : 0 ≤ y)
    (hb : 4/3 ≤ l^2+q^2) (he : l^2+q^2+y^2 ≤ 8/5) :
    l * Jp (l^2) q y ≤
      ∫ x in (0:ℝ)..Real.arctan (y/q), first 5 l (Real.cos x/q) * Real.sin x^2 := by
  have hv : 0 ≤ Real.arctan (y/q) := Real.arctan_nonneg.mpr (div_nonneg hy hq.le)
  have hc : ∀ x ∈ uIcc 0 (Real.arctan (y/q)), Real.cos x ≠ 0 := by
    intro x hx
    exact (sec_bounds hq hy (by simpa only [uIcc_of_le hv] using hx)).1.ne'
  have hnear : ∀ x ∈ Icc 0 (Real.arctan (y/q)),
      first 5 l (Real.cos x/q) = l*Nprofile 5 l (q/Real.cos x) := by
    intro x hx
    obtain ⟨hcx, _, hupper⟩ := sec_bounds hq hy hx
    have hr : 1/(Real.cos x/q) = q/Real.cos x := by field_simp
    rw [first_profile hF_eq (by omega) hl (div_pos hcx hq) (by rw [hr]; linarith), hr]
  have hf : IntervalIntegrable (fun x =>
      l*((q/Real.cos x)^4*lp (l^2+(q/Real.cos x)^2-4/3))*Real.sin x^2)
      volume 0 (Real.arctan (y/q)) := by
    apply ContinuousOn.intervalIntegrable
    unfold lp
    have hqc : ContinuousOn (fun x : ℝ => q / Real.cos x) (uIcc 0 (Real.arctan (y/q))) :=
      continuousOn_const.div Real.continuous_cos.continuousOn hc
    fun_prop (disch := exact hc)
  have hg : IntervalIntegrable (fun x => first 5 l (Real.cos x/q)*Real.sin x^2)
      volume 0 (Real.arctan (y/q)) := by
    have hcont : ContinuousOn (fun x => l*Nprofile 5 l (q/Real.cos x)*Real.sin x^2)
        (uIcc 0 (Real.arctan (y/q))) := by
      have hN := Nprofile_continuous (d := 5) (l := l) (by linarith)
      have hqc : ContinuousOn (fun x : ℝ => q / Real.cos x) (uIcc 0 (Real.arctan (y/q))) :=
        continuousOn_const.div Real.continuous_cos.continuousOn hc
      fun_prop (disch := exact hc)
    apply ContinuousOn.intervalIntegrable
    apply hcont.congr
    intro x hx
    dsimp only
    rw [hnear x (by simpa only [uIcc_of_le hv] using hx)]
  have hle := intervalIntegral.integral_mono_on hv hf hg (fun x hx =>
    mul_le_mul_of_nonneg_right
      (five_first_lower hF_eq hpoly hl hq (sec_bounds hq hy hx).1
        (by linarith [(sec_bounds hq hy hx).2.1])
        (by linarith [(sec_bounds hq hy hx).2.2])) (sq_nonneg _))
  simpa only [mul_assoc, intervalIntegral.integral_const_mul, Jp] using hle
end Five
theorem five_second_nonneg_of_Jp
    (hJ : ∀ {a q R : ℝ}, 0 < q → 4/3 ≤ a+q^2 → a+q^2 < 3/2 →
      0 < R → a+q^2+R^2 = 8/5 → 0 ≤ Jp a q R)
    {l q R c : ℝ} {g : ℝ → ℝ}
    (hl : 0 ≤ l) (hq : 0 < q) (hb : 4/3 ≤ l^2+q^2)
    (hb' : l^2+q^2 < 3/2) (hr : 0 < R) (hr' : l^2+q^2+R^2 = 8/5)
    (hc : Real.arctan (R/q) ≤ c)
    (hg : IntervalIntegrable g volume 0 (Real.arctan (R/q)))
    (ht : IntervalIntegrable g volume (Real.arctan (R/q)) c)
    (hbound : l*Jp (l^2) q R ≤ ∫ x in (0:ℝ)..Real.arctan (R/q), g x)
    (htail : ∀ x ∈ Icc (Real.arctan (R/q)) c, 0 ≤ g x) :
    0 ≤ ∫ x in (0:ℝ)..c, g x := by
  have hn := mul_nonneg hl (hJ hq hb hb' hr hr')
  have hnt := intervalIntegral.integral_nonneg (μ := volume) hc htail
  rw [← intervalIntegral.integral_add_adjacent_intervals hg ht]
  linarith
theorem five_third_nonneg_of_Lp
    (hL : ∀ {a q R p : ℝ}, 0 < q → 4/3 ≤ a+q^2 → a+q^2 < 3/2 →
      0 < R → a+q^2+R^2 = 8/5 → 0 < p → p < R → 3/2 ≤ a+q^2+p^2 →
      0 ≤ ∫ x in (0:ℝ)..Real.arccos (p/R), Jp a q (p/Real.cos x)*Real.sin x)
    {l q R p c : ℝ} {g : ℝ → ℝ}
    (hl : 0 ≤ l) (hq : 0 < q) (hb : 4/3 ≤ l^2+q^2)
    (hb' : l^2+q^2 < 3/2) (hr : 0 < R) (hr' : l^2+q^2+R^2 = 8/5)
    (hp : 0 < p) (hp' : p < R) (hbound : 3/2 ≤ l^2+q^2+p^2)
    (hc : Real.arccos (p/R) ≤ c)
    (hf : IntervalIntegrable (fun x => l*Jp (l^2) q (p/Real.cos x)*Real.sin x)
      volume 0 (Real.arccos (p/R)))
    (hg : IntervalIntegrable g volume 0 (Real.arccos (p/R)))
    (ht : IntervalIntegrable g volume (Real.arccos (p/R)) c)
    (hle : ∀ x ∈ Icc 0 (Real.arccos (p/R)),
      l*Jp (l^2) q (p/Real.cos x)*Real.sin x ≤ g x)
    (htail : ∀ x ∈ Icc (Real.arccos (p/R)) c, 0 ≤ g x) :
    0 ≤ ∫ x in (0:ℝ)..c, g x := by
  apply integral_nonneg_of_prefix_bound (Real.arccos_nonneg _) hc hf hg ht hle
  · simp only [mul_assoc, intervalIntegral.integral_const_mul]
    exact mul_nonneg hl (hL hq hb hb' hr hr' hp hp' hbound)
  · exact htail
end Sausage.Axis
namespace Sausage.Axis
def Regular (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ B : ℝ, ∀ m : ℝ, 0 ≤ m → |f m| ≤ B
def Saturated (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ f 0 ∧ ∀ q : ℝ, 0 < q → b ≤ a+q^2 → 0 ≤ f (1/q)
lemma ray_nonneg_of_saturated {n : ℕ} {a b q m : ℝ} {f : ℝ → ℝ}
    (hs : Saturated a b f) (hq : 0 < q) (hb : b ≤ a+q^2) (hm : 0 ≤ m) :
    0 ≤ ray n q (fun x => f (Real.cos x/q)) m := by
  apply intervalIntegral.integral_nonneg (cut_pos q m).le
  intro x hx
  have hxp : x ≤ Real.pi/2 := hx.2.trans (cut_le_half_pi hq.le hm)
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hx.1, Real.pi_pos], hxp⟩
  have hf : 0 ≤ f (Real.cos x/q) := by
    rcases eq_or_lt_of_le hc with hz | hp
    · simpa only [← hz, zero_div] using hs.1
    · have hrad : q ≤ q/Real.cos x := by
        apply (le_div_iff₀ hp).2
        exact mul_le_of_le_one_right hq.le (Real.cos_le_one x)
      have hsq := pow_le_pow_left₀ hq.le hrad 2
      have he : 1/(q/Real.cos x) = Real.cos x/q := by field_simp
      simpa only [he] using hs.2 (q/Real.cos x) (div_pos hq hp) (by linarith)
  exact mul_nonneg hf (pow_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [Real.pi_pos])) _)
theorem good_of_saturated {n k : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (hn : 2 ≤ n) (hr : Regular f) (hs : Saturated a b f)
    (hb : b ≤ threshold (k+1)) (hb' : b ≤ threshold (k+2)) : Good n k a f := by
  apply Good.step hn hr.1 hr.2 hs.1
  · intro q hq ha
    exact hs.2 q hq (hb'.trans ha)
  · intro q hq ha _
    exact Good.done (fun m hm => ray_nonneg_of_saturated hs hq (hb.trans ha) hm)
theorem five_dispatch_of_layer_bounds {a : ℝ} {f : ℝ → ℝ}
    (hr : Regular f) (hs : Saturated a (3/2) f)
    (hsecond : ∀ q : ℝ, 0 < q → 4/3 ≤ a+q^2 → a+q^2 < 3/2 →
      Regular (ray 4 q (fun x => f (Real.cos x/q))) ∧
      Saturated (a+q^2) (8/5) (ray 4 q (fun x => f (Real.cos x/q))))
    (hthird : ∀ q : ℝ, 0 < q → 4/3 ≤ a+q^2 → a+q^2 < 3/2 →
      ∀ p : ℝ, 0 < p → 3/2 ≤ a+q^2+p^2 → a+q^2+p^2 < 8/5 →
      Regular (ray 3 p (fun x =>
        ray 4 q (fun t => f (Real.cos t/q)) (Real.cos x/p))) ∧
      Saturated (a+q^2+p^2) (8/5) (ray 3 p (fun x =>
        ray 4 q (fun t => f (Real.cos t/q)) (Real.cos x/p)))) :
    Good 4 1 a f := by
  apply Good.step (by omega) hr.1 hr.2 hs.1
  · intro q hq ha
    apply hs.2 q hq
    norm_num [threshold] at ha ⊢
    exact ha
  · intro q hq ha hb
    norm_num [threshold] at ha hb
    obtain ⟨hr2, hs2⟩ := hsecond q hq ha hb
    apply Good.step (by omega) hr2.1 hr2.2 hs2.1
    · intro p hp hc
      apply hs2.2 p hp
      norm_num [threshold] at hc ⊢
      exact hc
    · intro p hp hc hd
      norm_num [threshold] at hc hd
      obtain ⟨hr3, hs3⟩ := hthird q hq ha hb p hp hc hd
      exact good_of_saturated (by omega) hr3 hs3
        (by norm_num [threshold]) (by norm_num [threshold])
theorem dispatch_ge_six_of_layer_bounds {d : ℕ} (hd : 6 ≤ d)
    {a : ℝ} {f : ℝ → ℝ} (hr : Regular f) (hs : Saturated a (3/2) f)
    (hsecond : ∀ q : ℝ, 0 < q → 4/3 ≤ a+q^2 → a+q^2 < 3/2 →
      Regular (ray (d-1) q (fun x => f (Real.cos x/q))) ∧
      Saturated (a+q^2) (3/2) (ray (d-1) q (fun x => f (Real.cos x/q)))) :
    Good (d-1) 1 a f := by
  apply Good.step (by omega) hr.1 hr.2 hs.1
  · intro q hq ha
    apply hs.2 q hq
    norm_num [threshold] at ha ⊢
    exact ha
  · intro q hq ha hb
    norm_num [threshold] at ha hb
    obtain ⟨hr2, hs2⟩ := hsecond q hq ha hb
    exact good_of_saturated (by omega) hr2 hs2
      (by norm_num [threshold]) (by norm_num [threshold])
end Sausage.Axis
namespace Sausage.Axis
theorem ray_continuous_bounded {n : ℕ} {q : ℝ} {g : ℝ → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x ∈ Icc (0:ℝ) Real.pi, |g x| ≤ B) :
    Continuous (ray n q g) ∧ ∃ C : ℝ, ∀ m : ℝ, |ray n q g m| ≤ C := by
  let f : ℝ → ℝ := fun x => g x * Real.sin x^(n-2)
  have hfm : Measurable f := hg.mul (Real.continuous_sin.measurable.pow_const _)
  have hfb : ∀ x ∈ Icc (0:ℝ) Real.pi, ‖f x‖ ≤ B := by
    intro x hx
    simp only [f, Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |g x| * |Real.sin x|^(n-2) ≤ |g x| * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)) (abs_nonneg _)
      _ ≤ B := by simpa using hb x hx
  have hi : IntegrableOn f (Icc (0:ℝ) Real.pi) := by
    apply IntegrableOn.of_bound (by simp) hfm.aestronglyMeasurable.restrict B
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hfb x hx
  have hprim : ContinuousOn (fun b => ∫ x in (0:ℝ)..b, f x) (uIcc 0 Real.pi) :=
    intervalIntegral.continuousOn_primitive_interval (by
      simpa only [uIcc_of_le Real.pi_pos.le] using hi)
  have hcut : ∀ m : ℝ, cut q m ∈ Icc (0:ℝ) Real.pi := by
    intro m
    refine ⟨(cut_pos q m).le, ?_⟩
    have := Real.neg_pi_div_two_lt_arctan (q*m)
    dsimp [cut]; linarith
  constructor
  · apply hprim.comp_continuous
    · unfold cut; fun_prop
    · intro m
      simpa only [uIcc_of_le Real.pi_pos.le] using hcut m
  · refine ⟨B*Real.pi, fun m => ?_⟩
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := cut q m) (C := B) (f := f) (fun x hx => by
        rw [uIoc_of_le (cut_pos q m).le] at hx
        exact hfb x ⟨hx.1.le, hx.2.trans (hcut m).2⟩)
    have habs : |cut q m - 0| = cut q m := by
      simp only [sub_zero, abs_of_nonneg (cut_pos q m).le]
    rw [habs, Real.norm_eq_abs] at he
    exact he.trans (mul_le_mul_of_nonneg_left (hcut m).2 hB)
lemma wRad_nonneg_le_sqrt_two {l x : ℝ} (hl : 1 ≤ l) (hx : 0 ≤ x) :
    0 ≤ wRad (2*l) x ∧ wRad (2*l) x ≤ Real.sqrt 2 := by
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsqrt1 : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  unfold wRad
  split_ifs with hp
  · have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], hp⟩
    have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx
      (by linarith [Real.pi_pos])
    have hcap : 0 ≤ cscCap x := by
      unfold cscCap
      split_ifs
      · exact hsqrt
      · exact le_min (div_nonneg (by norm_num) hs) hsqrt
    constructor
    · exact le_min (le_min (by positivity) hsqrt) hcap
    · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact ⟨by norm_num, hsqrt1⟩
lemma first_continuous_bounded {d : ℕ} {l : ℝ} (hl : 1 ≤ l) :
    Continuous (first d l) ∧ ∃ C : ℝ, ∀ m : ℝ, |first d l m| ≤ C := by
  apply ray_continuous_bounded (B := Real.sqrt 2 ^ d + |T d|)
  · exact ((measurable_wRad _).pow_const d).sub measurable_const
  · positivity
  · intro x hx
    obtain ⟨hw0, hw⟩ := wRad_nonneg_le_sqrt_two hl hx.1
    calc
      |wRad (2*l) x^d - T d| ≤ |wRad (2*l) x^d| + |T d| := abs_sub _ _
      _ ≤ Real.sqrt 2 ^ d + |T d| := by
        rw [abs_of_nonneg (pow_nonneg hw0 _)]
        exact add_le_add_left (pow_le_pow_left₀ hw0 hw _) _
lemma first_regular {d : ℕ} {l : ℝ} (hl : 1 ≤ l) : Regular (first d l) := by
  obtain ⟨hc, C, hb⟩ := first_continuous_bounded (d := d) hl
  exact ⟨hc.measurable, C, fun m _ => hb m⟩
end Sausage.Axis
namespace Sausage.Axis
section ScalarEight
variable
  (hF_eq : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
    0 ≤ x → x < Real.pi/2 → l^2 + (l * Real.tan x)^2 ≤ 8/5 →
    F d l x = l * Nprofile d l (l * Real.tan x))
  (hF_nonneg : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
    0 ≤ x → x ≤ Real.pi/2 →
    (x = Real.pi/2 ∨ 8/5 ≤ l^2 + (l * Real.tan x)^2) → 0 ≤ F d l x)
include hF_eq hF_nonneg in
lemma first_saturated {d : ℕ} (hd : 5 ≤ d) {l c : ℝ} (hl : 1 ≤ l)
    (hN : ∀ r : ℝ, 0 < r → c ≤ l^2+r^2 → l^2+r^2 ≤ 8/5 →
      0 ≤ Nprofile d l r) : Saturated (l^2) c (first d l) := by
  refine ⟨first_zero_nonneg hF_nonneg hd hl, ?_⟩
  intro q hq hb
  apply first_nonneg_of_profile_band hF_eq hF_nonneg hd hl hN (by positivity)
  simpa only [one_div_one_div] using hb
end ScalarEight
end Sausage.Axis
namespace Sausage.Axis
lemma cut_reciprocal {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    cut q (1/r) = Real.arctan (r/q) := by
  rw [cut_eq_arctan hq (by positivity)]
  congr 1
  field_simp
section FiveSaturation
variable
  (hF_eq : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
    0 ≤ x → x < Real.pi/2 → l^2 + (l * Real.tan x)^2 ≤ 8/5 →
    F d l x = l * Nprofile d l (l * Real.tan x))
  (hF_nonneg : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
    0 ≤ x → x ≤ Real.pi/2 →
    (x = Real.pi/2 ∨ 8/5 ≤ l^2 + (l * Real.tan x)^2) → 0 ≤ F d l x)
  (hpoly : ∀ {l r : ℝ}, 1 ≤ l → 0 < r → 4/3 ≤ l^2+r^2 →
    l^2+r^2 ≤ 8/5 → r^4 * lp (l^2+r^2-4/3) ≤ Nprofile 5 l r)
  (hJ : ∀ {a q R : ℝ}, 0 < q → 4/3 ≤ a+q^2 → a+q^2 < 3/2 →
    0 < R → a+q^2+R^2 = 8/5 → 0 ≤ Jp a q R)
include hF_nonneg in
lemma five_first_tail {l q R x : ℝ} (hl : 1 ≤ l) (hq : 0 < q)
    (hr : 0 < R) (he : l^2+q^2+R^2 = 8/5)
    (hx : Real.arctan (R/q) ≤ x) (hx' : x ≤ Real.pi/2) :
    0 ≤ first 5 l (Real.cos x/q) := by
  have hv : 0 < Real.arctan (R/q) := Real.arctan_pos.mpr (div_pos hr hq)
  rcases eq_or_lt_of_le hx' with hz | hp
  · rw [hz, Real.cos_pi_div_two, zero_div]
    exact first_zero_nonneg hF_nonneg (by omega) hl
  · have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], hp⟩
    have ht : R/q ≤ Real.tan x := by
      rw [← Real.tan_arctan (R/q)]
      exact Real.strictMonoOn_tan.monotoneOn (Real.arctan_mem_Ioo _)
        ⟨by linarith [Real.pi_pos], hp⟩ hx
    have hqt : R ≤ q*Real.tan x := by
      have := (div_le_iff₀ hq).mp ht
      nlinarith
    have hs := pow_le_pow_left₀ hr.le hqt 2
    apply first_far_nonneg hF_nonneg (by omega) hl (div_pos hc hq)
    have hi : 1/(Real.cos x/q) = q/Real.cos x := by field_simp
    rw [hi, sec_sq_identity hc.ne']
    linarith
include hF_eq hF_nonneg hpoly hJ in
theorem five_second_nonneg_at_angle {l q R c : ℝ}
    (hl : 1 ≤ l) (hq : 0 < q) (hb : 4/3 ≤ l^2+q^2)
    (hb' : l^2+q^2 < 3/2) (hr : 0 < R) (he : l^2+q^2+R^2 = 8/5)
    (hc : Real.arctan (R/q) ≤ c) (hc' : c ≤ Real.pi/2) :
    0 ≤ ∫ x in (0:ℝ)..c, first 5 l (Real.cos x/q)*Real.sin x^2 := by
  have hf := (first_continuous_bounded (d := 5) hl).1
  have hg : Continuous (fun x => first 5 l (Real.cos x/q)*Real.sin x^2) := by fun_prop
  apply five_second_nonneg_of_Jp hJ (by linarith) hq hb hb' hr he hc
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    (five_Jp_lower hF_eq hpoly hl hq hr.le hb he.le)
  intro x hx
  exact mul_nonneg (five_first_tail hF_nonneg hl hq hr he hx.1 (hx.2.trans hc'))
    (sq_nonneg _)
include hF_eq hF_nonneg hpoly hJ in
theorem five_second_saturated {l q R : ℝ}
    (hl : 1 ≤ l) (hq : 0 < q) (hb : 4/3 ≤ l^2+q^2)
    (hb' : l^2+q^2 < 3/2) (hr : 0 < R) (he : l^2+q^2+R^2 = 8/5) :
    Saturated (l^2+q^2) (8/5) (ray 4 q (fun x => first 5 l (Real.cos x/q))) := by
  constructor
  · change 0 ≤ ∫ x in (0:ℝ)..cut q 0, first 5 l (Real.cos x/q)*Real.sin x^2
    rw [cut_zero]
    exact five_second_nonneg_at_angle hF_eq hF_nonneg hpoly hJ hl hq hb hb' hr he
      (Real.arctan_lt_pi_div_two _).le le_rfl
  · intro r hr0 hbnd
    change 0 ≤ ∫ x in (0:ℝ)..cut q (1/r), first 5 l (Real.cos x/q)*Real.sin x^2
    rw [cut_reciprocal hq hr0]
    have hRr : R ≤ r := by nlinarith
    exact five_second_nonneg_at_angle hF_eq hF_nonneg hpoly hJ hl hq hb hb' hr he
      (Real.arctan_mono ((div_le_div_iff_of_pos_right hq).mpr hRr))
      (Real.arctan_lt_pi_div_two _).le
end FiveSaturation
end Sausage.Axis
namespace Sausage.Axis
lemma ray_iterate_continuous_bounded {n : ℕ} {q : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hb : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) :
    Continuous (ray n q (fun x => f (Real.cos x/q))) ∧
      ∃ C : ℝ, ∀ m : ℝ, |ray n q (fun x => f (Real.cos x/q)) m| ≤ C := by
  obtain ⟨C, hC⟩ := hb
  apply ray_continuous_bounded (B := C)
  · fun_prop
  · exact (abs_nonneg (f 0)).trans (hC 0)
  · exact fun x _ => hC _
lemma Jp_continuousOn_radius {a q R : ℝ} (hq : 0 < q) (hR : 0 ≤ R) :
    ContinuousOn (Jp a q) (Icc 0 R) := by
  let v := Real.arctan (R/q)
  have hv : 0 ≤ v := Real.arctan_nonneg.mpr (div_nonneg hR hq.le)
  have hc : ∀ x ∈ uIcc 0 v, Real.cos x ≠ 0 := by
    intro x hx
    exact (sec_bounds hq hR (by simpa only [uIcc_of_le hv] using hx)).1.ne'
  have hi : IntervalIntegrable (fun x => (q/Real.cos x)^4 *
      lp (a+(q/Real.cos x)^2-4/3)*Real.sin x^2) volume 0 v := by
    apply ContinuousOn.intervalIntegrable
    unfold lp
    have hqc : ContinuousOn (fun x : ℝ => q / Real.cos x) (uIcc 0 v) :=
      continuousOn_const.div Real.continuous_cos.continuousOn hc
    fun_prop (disch := exact hc)
  have hp := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  apply hp.comp
  · fun_prop
  · intro y hy
    rw [uIcc_of_le hv]
    exact ⟨Real.arctan_nonneg.mpr (div_nonneg hy.1 hq.le),
      Real.arctan_mono ((div_le_div_iff_of_pos_right hq).mpr hy.2)⟩
lemma radius_at_arccos {p R x : ℝ} (hp : 0 < p) (hR : 0 < R) (hpR : p < R)
    (hx : x ∈ Icc 0 (Real.arccos (p/R))) :
    0 < Real.cos x ∧ 0 < p/Real.cos x ∧ p/Real.cos x ≤ R := by
  have hpr0 : 0 < p/R := div_pos hp hR
  have hpr1 : p/R ≤ 1 := (div_le_one hR).mpr hpR.le
  have hcos : p/R ≤ Real.cos x := by
    rw [← Real.cos_arccos (by linarith : -1 ≤ p/R) hpr1]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (Real.arccos_le_pi _) hx.2
  have hc := hpr0.trans_le hcos
  refine ⟨hc, div_pos hp hc, ?_⟩
  apply (div_le_iff₀ hc).mpr
  have := (div_le_iff₀ hR).mp hcos
  nlinarith
lemma arccos_le_arctan_of_radius {p R z : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hz : 0 < z) (hr : R^2 ≤ p^2+z^2) :
    Real.arccos (p/R) ≤ Real.arctan (z/p) := by
  let v := Real.arctan (z/p)
  have hc : 0 < Real.cos v := Real.cos_arctan_pos _
  have ht : p*Real.tan v = z := by
    dsimp [v]; rw [Real.tan_arctan]; field_simp
  have he : (p/Real.cos v)^2 = p^2+z^2 := by
    rw [sec_sq_identity hc.ne', ht]
  have hsec : R ≤ p/Real.cos v := by
    have hpos := div_pos hp hc
    nlinarith
  have hcos : Real.cos v ≤ p/R := by
    apply (le_div_iff₀ hR).mpr
    have := (le_div_iff₀ hc).mp hsec
    nlinarith
  have h := Real.arccos_le_arccos hcos
  rw [Real.arccos_cos (Real.arctan_nonneg.mpr (div_nonneg hz.le hp.le))
    (by linarith [Real.arctan_lt_pi_div_two (z/p), Real.pi_pos])] at h
  exact h
section ThirdSaturation
variable
  (hF_eq : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
    0 ≤ x → x < Real.pi/2 → l^2 + (l * Real.tan x)^2 ≤ 8/5 →
    F d l x = l * Nprofile d l (l * Real.tan x))
  (hF_nonneg : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
    0 ≤ x → x ≤ Real.pi/2 →
    (x = Real.pi/2 ∨ 8/5 ≤ l^2 + (l * Real.tan x)^2) → 0 ≤ F d l x)
  (hpoly : ∀ {l r : ℝ}, 1 ≤ l → 0 < r → 4/3 ≤ l^2+r^2 →
    l^2+r^2 ≤ 8/5 → r^4 * lp (l^2+r^2-4/3) ≤ Nprofile 5 l r)
  (hJ : ∀ {a q R : ℝ}, 0 < q → 4/3 ≤ a+q^2 → a+q^2 < 3/2 →
    0 < R → a+q^2+R^2 = 8/5 → 0 ≤ Jp a q R)
  (hL : ∀ {a q R p : ℝ}, 0 < q → 4/3 ≤ a+q^2 → a+q^2 < 3/2 →
    0 < R → a+q^2+R^2 = 8/5 → 0 < p → p < R → 3/2 ≤ a+q^2+p^2 →
    0 ≤ ∫ x in (0:ℝ)..Real.arccos (p/R), Jp a q (p/Real.cos x)*Real.sin x)
include hF_eq hF_nonneg hpoly hJ hL in
theorem five_third_nonneg_at_angle {l q R p c : ℝ}
    (hl : 1 ≤ l) (hq : 0 < q) (hb : 4/3 ≤ l^2+q^2)
    (hb' : l^2+q^2 < 3/2) (hr : 0 < R) (he : l^2+q^2+R^2 = 8/5)
    (hp : 0 < p) (hpR : p < R) (hbase : 3/2 ≤ l^2+q^2+p^2)
    (hc : Real.arccos (p/R) ≤ c) (hc' : c ≤ Real.pi/2) :
    0 ≤ ∫ x in (0:ℝ)..c,
      ray 4 q (fun t => first 5 l (Real.cos t/q)) (Real.cos x/p)*Real.sin x := by
  let f2 := ray 4 q (fun t => first 5 l (Real.cos t/q))
  obtain ⟨hf1, hb1⟩ := first_continuous_bounded (d := 5) hl
  have hf2 := (ray_iterate_continuous_bounded (n := 4) (q := q) hf1 hb1).1
  have hg : Continuous (fun x => f2 (Real.cos x/p)*Real.sin x) := by fun_prop
  have hf : IntervalIntegrable (fun x => l*Jp (l^2) q (p/Real.cos x)*Real.sin x)
      volume 0 (Real.arccos (p/R)) := by
    apply ContinuousOn.intervalIntegrable
    have hcos : ∀ x ∈ uIcc 0 (Real.arccos (p/R)), Real.cos x ≠ 0 := by
      intro x hx
      exact (radius_at_arccos hp hr hpR (by
        simpa only [uIcc_of_le (Real.arccos_nonneg _)] using hx)).1.ne'
    have hcomp : ContinuousOn (fun x => Jp (l^2) q (p/Real.cos x))
        (uIcc 0 (Real.arccos (p/R))) := by
      apply (Jp_continuousOn_radius hq hr.le).comp
      · fun_prop (disch := exact hcos _ ‹_›)
      · intro x hx
        have hh := radius_at_arccos hp hr hpR (by
          simpa only [uIcc_of_le (Real.arccos_nonneg _)] using hx)
        exact ⟨hh.2.1.le, hh.2.2⟩
    exact (continuousOn_const.mul hcomp).mul Real.continuous_sin.continuousOn
  apply five_third_nonneg_of_Lp hL (by linarith) hq hb hb' hr he hp hpR hbase hc
    hf (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  · intro x hx
    obtain ⟨hcos, hy, hyR⟩ := radius_at_arccos hp hr hpR hx
    have hs := pow_le_pow_left₀ hy.le hyR 2
    have hlo := five_Jp_lower hF_eq hpoly hl hq hy.le hb (by linarith)
    have hcut : cut q (Real.cos x/p) = Real.arctan ((p/Real.cos x)/q) := by
      rw [cut_eq_arctan hq (div_pos hcos hp)]
      congr 1
      field_simp
    change l*Jp (l^2) q (p/Real.cos x)*Real.sin x ≤
      (∫ t in (0:ℝ)..cut q (Real.cos x/p), first 5 l (Real.cos t/q)*Real.sin t^2)*Real.sin x
    rw [hcut]
    exact mul_le_mul_of_nonneg_right hlo (Real.sin_nonneg_of_nonneg_of_le_pi hx.1
      (hx.2.trans (Real.arccos_le_pi _)))
  · intro x hx
    have hs2 := five_second_saturated hF_eq hF_nonneg hpoly hJ hl hq hb hb' hr he
    have hx0 : 0 ≤ x := (Real.arccos_nonneg _).trans hx.1
    have hxp : x ≤ Real.pi/2 := hx.2.trans hc'
    have hfn : 0 ≤ f2 (Real.cos x/p) := by
      rcases eq_or_lt_of_le hxp with hz | hlt
      · simpa only [hz, Real.cos_pi_div_two, zero_div] using hs2.1
      · have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos], hlt⟩
        have hcosle : Real.cos x ≤ p/R := by
          rw [← Real.cos_arccos (by linarith [div_pos hp hr] : -1 ≤ p/R)
            ((div_le_one hr).mpr hpR.le)]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
            (by linarith [Real.pi_pos]) hx.1
        have hRy : R ≤ p/Real.cos x := by
          apply (le_div_iff₀ hcos).mpr
          have := (le_div_iff₀ hr).mp hcosle
          nlinarith
        have hsq := pow_le_pow_left₀ hr.le hRy 2
        have hn := hs2.2 (p/Real.cos x) (div_pos hp hcos) (by linarith)
        have hi : 1/(p/Real.cos x) = Real.cos x/p := by field_simp
        simpa only [hi] using hn
    exact mul_nonneg hfn (Real.sin_nonneg_of_nonneg_of_le_pi hx0
      (by linarith [Real.pi_pos]))
end ThirdSaturation
end Sausage.Axis
namespace Sausage.Axis
lemma regular_of_continuous_bounded {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) : Regular f := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨hf.measurable, C, fun x _ => hC x⟩
section FinishFive
variable
  (hF_eq : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
    0 ≤ x → x < Real.pi/2 → l^2 + (l * Real.tan x)^2 ≤ 8/5 →
    F d l x = l * Nprofile d l (l * Real.tan x))
  (hF_nonneg : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
    0 ≤ x → x ≤ Real.pi/2 →
    (x = Real.pi/2 ∨ 8/5 ≤ l^2 + (l * Real.tan x)^2) → 0 ≤ F d l x)
  (hpoly : ∀ {l r : ℝ}, 1 ≤ l → 0 < r → 4/3 ≤ l^2+r^2 →
    l^2+r^2 ≤ 8/5 → r^4 * lp (l^2+r^2-4/3) ≤ Nprofile 5 l r)
  (hJ : ∀ {a q R : ℝ}, 0 < q → 4/3 ≤ a+q^2 → a+q^2 < 3/2 →
    0 < R → a+q^2+R^2 = 8/5 → 0 ≤ Jp a q R)
  (hL : ∀ {a q R p : ℝ}, 0 < q → 4/3 ≤ a+q^2 → a+q^2 < 3/2 →
    0 < R → a+q^2+R^2 = 8/5 → 0 < p → p < R → 3/2 ≤ a+q^2+p^2 →
    0 ≤ ∫ x in (0:ℝ)..Real.arccos (p/R), Jp a q (p/Real.cos x)*Real.sin x)
include hF_eq hF_nonneg hpoly hJ hL in
lemma five_third_saturated {l q R p : ℝ}
    (hl : 1 ≤ l) (hq : 0 < q) (hb : 4/3 ≤ l^2+q^2)
    (hb' : l^2+q^2 < 3/2) (hr : 0 < R) (he : l^2+q^2+R^2 = 8/5)
    (hp : 0 < p) (hpR : p < R) (hbase : 3/2 ≤ l^2+q^2+p^2) :
    Saturated (l^2+q^2+p^2) (8/5) (ray 3 p (fun x =>
      ray 4 q (fun t => first 5 l (Real.cos t/q)) (Real.cos x/p))) := by
  constructor
  · change 0 ≤ ∫ x in (0:ℝ)..cut p 0,
      ray 4 q (fun t => first 5 l (Real.cos t/q)) (Real.cos x/p)*Real.sin x^1
    simp only [cut_zero, pow_one]
    exact five_third_nonneg_at_angle hF_eq hF_nonneg hpoly hJ hL hl hq hb hb' hr he hp hpR hbase
      (Real.arccos_le_pi_div_two.mpr (div_nonneg hp.le hr.le)) le_rfl
  · intro z hz hbound
    change 0 ≤ ∫ x in (0:ℝ)..cut p (1/z),
      ray 4 q (fun t => first 5 l (Real.cos t/q)) (Real.cos x/p)*Real.sin x^1
    simp only [cut_reciprocal hp hz, pow_one]
    exact five_third_nonneg_at_angle hF_eq hF_nonneg hpoly hJ hL hl hq hb hb' hr he hp hpR hbase
      (arccos_le_arctan_of_radius hp hr hz (by linarith)) (Real.arctan_lt_pi_div_two _).le
include hF_eq hF_nonneg hpoly hJ hL in
theorem scalar_five
    (hN5 : ∀ l : ℝ, 1 ≤ l → ∀ r : ℝ, 0 < r →
      3/2 ≤ l^2+r^2 → l^2+r^2 ≤ 8/5 → 0 ≤ Nprofile 5 l r)
    (l : ℝ) (hl : 1 ≤ l) :
    Good 4 1 (l^2) (ray 5 l (fun x => wRad (2*l) x^5 - T 5)) := by
  obtain ⟨hf1, hb1⟩ := first_continuous_bounded (d := 5) hl
  apply five_dispatch_of_layer_bounds (first_regular hl)
    (first_saturated hF_eq hF_nonneg (by omega) hl (hN5 l hl))
  · intro q hq ha hb
    let R := Real.sqrt (8/5-(l^2+q^2))
    have hr : 0 < R := Real.sqrt_pos.mpr (by linarith)
    have he : l^2+q^2+R^2 = 8/5 := by
      dsimp [R]; rw [Real.sq_sqrt (by linarith)]; ring
    obtain ⟨hf2, hb2⟩ := ray_iterate_continuous_bounded (n := 4) (q := q) hf1 hb1
    exact ⟨regular_of_continuous_bounded hf2 hb2,
      five_second_saturated hF_eq hF_nonneg hpoly hJ hl hq ha hb hr he⟩
  · intro q hq ha hb p hp hc hd
    let R := Real.sqrt (8/5-(l^2+q^2))
    have hr : 0 < R := Real.sqrt_pos.mpr (by linarith)
    have he : l^2+q^2+R^2 = 8/5 := by
      dsimp [R]; rw [Real.sq_sqrt (by linarith)]; ring
    have hpR : p < R := by nlinarith
    obtain ⟨hf2, hb2⟩ := ray_iterate_continuous_bounded (n := 4) (q := q) hf1 hb1
    obtain ⟨hf3, hb3⟩ := ray_iterate_continuous_bounded (n := 3) (q := p) hf2 hb2
    exact ⟨regular_of_continuous_bounded hf3 hb3,
      five_third_saturated hF_eq hF_nonneg hpoly hJ hL hl hq ha hb hr he hp hpR hc⟩
end FinishFive
end Sausage.Axis
namespace Sausage.Axis
section Six
variable
  (hF_eq : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
    0 ≤ x → x < Real.pi/2 → l^2 + (l * Real.tan x)^2 ≤ 8/5 →
    F d l x = l * Nprofile d l (l * Real.tan x))
  (hF_nonneg : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
    0 ≤ x → x ≤ Real.pi/2 →
    (x = Real.pi/2 ∨ 8/5 ≤ l^2 + (l * Real.tan x)^2) → 0 ≤ F d l x)
  (hN : ∀ d : ℕ, 5 ≤ d → ∀ l : ℝ, 1 ≤ l → ∀ r : ℝ, 0 < r →
    3/2 ≤ l^2+r^2 → l^2+r^2 ≤ 8/5 → 0 ≤ Nprofile d l r)
  (hI : ∀ d : ℕ, 6 ≤ d → ∀ l : ℝ, 1 ≤ l → ∀ q : ℝ, 0 < q →
    4/3 ≤ l^2+q^2 → l^2+q^2 < 3/2 →
    0 ≤ ∫ x in (0:ℝ)..Real.arccos (q/Real.sqrt (3/2-l^2)),
      Nprofile d l (q/Real.cos x)*Real.sin x^(d-3))
include hF_eq hF_nonneg hN hI in
lemma six_second_nonneg_at_angle {d : ℕ} (hd : 6 ≤ d) {l q c : ℝ}
    (hl : 1 ≤ l) (hq : 0 < q) (hb : 4/3 ≤ l^2+q^2)
    (hb' : l^2+q^2 < 3/2)
    (hc : Real.arccos (q/Real.sqrt (3/2-l^2)) ≤ c) (hc' : c ≤ Real.pi/2) :
    0 ≤ ∫ x in (0:ℝ)..c, first d l (Real.cos x/q)*Real.sin x^(d-3) := by
  let S := Real.sqrt (3/2-l^2)
  have hS : 0 < S := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg q])
  have hSsq : S^2 = 3/2-l^2 := Real.sq_sqrt (by nlinarith [sq_nonneg q])
  have hqS : q < S := by nlinarith
  have hf := (first_continuous_bounded (d := d) hl).1
  have hg : Continuous (fun x => first d l (Real.cos x/q)*Real.sin x^(d-3)) := by fun_prop
  have hprefix : 0 ≤ ∫ x in (0:ℝ)..Real.arccos (q/S),
      first d l (Real.cos x/q)*Real.sin x^(d-3) := by
    have heq : (∫ x in (0:ℝ)..Real.arccos (q/S),
        first d l (Real.cos x/q)*Real.sin x^(d-3)) =
        l*(∫ x in (0:ℝ)..Real.arccos (q/S), Nprofile d l (q/Real.cos x)*Real.sin x^(d-3)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (Real.arccos_nonneg _)] at hx
      obtain ⟨hcos, hy, hyS⟩ := radius_at_arccos hq hS hqS hx
      have hsq := pow_le_pow_left₀ hy.le hyS 2
      have hi : 1/(Real.cos x/q) = q/Real.cos x := by field_simp
      dsimp only
      rw [first_profile hF_eq (by omega : 5 ≤ d) hl (div_pos hcos hq)
        (by rw [hi]; linarith), hi]
      ring
    rw [heq]
    exact mul_nonneg (by linarith) (hI d hd l hl q hq hb hb')
  have hs := first_saturated hF_eq hF_nonneg (by omega : 5 ≤ d) hl (hN d (by omega) l hl)
  have htail : 0 ≤ ∫ x in Real.arccos (q/S)..c,
      first d l (Real.cos x/q)*Real.sin x^(d-3) := by
    apply intervalIntegral.integral_nonneg hc
    intro x hx
    have hx0 : 0 ≤ x := (Real.arccos_nonneg _).trans hx.1
    have hxp : x ≤ Real.pi/2 := hx.2.trans hc'
    have hfn : 0 ≤ first d l (Real.cos x/q) := by
      rcases eq_or_lt_of_le hxp with hz | hlt
      · simpa only [hz, Real.cos_pi_div_two, zero_div] using hs.1
      · have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos], hlt⟩
        have hcosle : Real.cos x ≤ q/S := by
          rw [← Real.cos_arccos (by linarith [div_pos hq hS] : -1 ≤ q/S)
            ((div_le_one hS).mpr hqS.le)]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
            (by linarith [Real.pi_pos]) hx.1
        have hSy : S ≤ q/Real.cos x := by
          apply (le_div_iff₀ hcos).mpr
          have := (le_div_iff₀ hS).mp hcosle
          nlinarith
        have hsq := pow_le_pow_left₀ hS.le hSy 2
        have hn := hs.2 (q/Real.cos x) (div_pos hq hcos) (by linarith)
        have hi : 1/(q/Real.cos x) = Real.cos x/q := by field_simp
        simpa only [hi] using hn
    exact mul_nonneg hfn (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx0
      (by linarith [Real.pi_pos])) _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 (Real.arccos (q/S)))
    (hg.intervalIntegrable (Real.arccos (q/S)) c)]
  linarith
include hF_eq hF_nonneg hN hI in
lemma six_second_saturated {d : ℕ} (hd : 6 ≤ d) {l q : ℝ}
    (hl : 1 ≤ l) (hq : 0 < q) (hb : 4/3 ≤ l^2+q^2) (hb' : l^2+q^2 < 3/2) :
    Saturated (l^2+q^2) (3/2) (ray (d-1) q (fun x => first d l (Real.cos x/q))) := by
  have hexp : d-1-2 = d-3 := by omega
  constructor
  · simp only [ray, hexp, cut_zero]
    exact six_second_nonneg_at_angle hF_eq hF_nonneg hN hI hd hl hq hb hb'
      (Real.arccos_le_pi_div_two.mpr (by positivity)) le_rfl
  · intro r hr ha
    simp only [ray, hexp, cut_reciprocal hq hr]
    have hS : 0 < Real.sqrt (3/2-l^2) := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg q])
    have hSsq : Real.sqrt (3/2-l^2)^2 = 3/2-l^2 := Real.sq_sqrt (by nlinarith [sq_nonneg q])
    exact six_second_nonneg_at_angle hF_eq hF_nonneg hN hI hd hl hq hb hb'
      (arccos_le_arctan_of_radius hq hS hr (by linarith)) (Real.arctan_lt_pi_div_two _).le
include hF_eq hF_nonneg hN hI in
theorem scalar_ge_six (d : ℕ) (hd : 6 ≤ d) (l : ℝ) (hl : 1 ≤ l) :
    Good (d-1) 1 (l^2) (ray d l (fun x => wRad (2*l) x^d - T d)) := by
  obtain ⟨hf1, hb1⟩ := first_continuous_bounded (d := d) hl
  apply dispatch_ge_six_of_layer_bounds hd (first_regular hl)
    (first_saturated hF_eq hF_nonneg (by omega) hl (hN d (by omega) l hl))
  intro q hq ha hb
  obtain ⟨hf2, hb2⟩ := ray_iterate_continuous_bounded (n := d-1) (q := q) hf1 hb1
  exact ⟨regular_of_continuous_bounded hf2 hb2,
    six_second_saturated hF_eq hF_nonneg hN hI hd hl hq ha hb⟩
end Six
theorem scalar
    (hF_eq : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
      0 ≤ x → x < Real.pi/2 → l^2 + (l * Real.tan x)^2 ≤ 8/5 →
      F d l x = l * Nprofile d l (l * Real.tan x))
    (hF_nonneg : ∀ {d : ℕ}, 5 ≤ d → ∀ {l x : ℝ}, 1 ≤ l →
      0 ≤ x → x ≤ Real.pi/2 →
      (x = Real.pi/2 ∨ 8/5 ≤ l^2 + (l * Real.tan x)^2) → 0 ≤ F d l x)
    (hN : ∀ d : ℕ, 5 ≤ d → ∀ l : ℝ, 1 ≤ l → ∀ r : ℝ, 0 < r →
      3/2 ≤ l^2+r^2 → l^2+r^2 ≤ 8/5 → 0 ≤ Nprofile d l r)
    (hI : ∀ d : ℕ, 6 ≤ d → ∀ l : ℝ, 1 ≤ l → ∀ q : ℝ, 0 < q →
      4/3 ≤ l^2+q^2 → l^2+q^2 < 3/2 →
      0 ≤ ∫ x in (0:ℝ)..Real.arccos (q/Real.sqrt (3/2-l^2)),
        Nprofile d l (q/Real.cos x)*Real.sin x^(d-3))
    (hpoly : ∀ {l r : ℝ}, 1 ≤ l → 0 < r → 4/3 ≤ l^2+r^2 →
      l^2+r^2 ≤ 8/5 → r^4 * lp (l^2+r^2-4/3) ≤ Nprofile 5 l r)
    (hJ : ∀ {a q R : ℝ}, 0 < q → 4/3 ≤ a+q^2 → a+q^2 < 3/2 →
      0 < R → a+q^2+R^2 = 8/5 → 0 ≤ Jp a q R)
    (hL : ∀ {a q R p : ℝ}, 0 < q → 4/3 ≤ a+q^2 → a+q^2 < 3/2 →
      0 < R → a+q^2+R^2 = 8/5 → 0 < p → p < R → 3/2 ≤ a+q^2+p^2 →
      0 ≤ ∫ x in (0:ℝ)..Real.arccos (p/R), Jp a q (p/Real.cos x)*Real.sin x)
    (d : ℕ) (hd : 5 ≤ d) (l : ℝ) (hl : 1 ≤ l) (_hl' : l < Real.sqrt 2) :
    Good (d-1) 1 (l^2) (ray d l (fun x => wRad (2*l) x^d - T d)) := by
  by_cases h5 : d = 5
  · subst d
    exact scalar_five hF_eq hF_nonneg hpoly hJ hL (hN 5 (by omega)) l hl
  · exact scalar_ge_six hF_eq hF_nonneg hN hI d (by omega) l hl
end Sausage.Axis
end
end
section
open MeasureTheory Metric Set InnerProductGeometry
open scoped Real RealInnerProductSpace
noncomputable section
namespace Sausage
def dir {d : ℕ} (c b : E d) : E d := ‖b-c‖⁻¹ • (b-c)
def alphaE {d : ℕ} (A : Finset (E d)) (u : E d) : ℝ :=
  if h : A.Nonempty then A.inf' h (fun η => angle u η) else π
def maxCos {d : ℕ} (A : Finset (E d)) (u : E d) : ℝ :=
  if h : A.Nonempty then A.sup' h (fun η => ⟪u,η⟫) else -1
def wallRad {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) : ℝ :=
  if h : Q.Nonempty then Q.inf' h (fun b =>
    if 0 < Real.cos (angle u (b-c)) then dist b c / 2 / Real.cos (angle u (b-c))
    else √2) else √2
abbrev dirs {d : ℕ} (c : E d) (Q : Finset (E d)) : Finset (E d) := Q.image (dir c)
def routeRad {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) : ℝ :=
  min (min (wallRad c Q u) (√2)) (cscCap (alphaE (dirs c Q) u))
def Mcap (d : ℕ) (c : E d) (Q : Finset (E d)) : ℝ :=
  ∫ u in {u : sphere (0 : E d) 1 | 0 < maxCos (dirs c Q) (u : E d)},
    (K d * routeRad c Q (u : E d) ^ d - 2) ∂(omegaOf (E d))
end Sausage
end
open MeasureTheory Metric Set
open scoped Real RealInnerProductSpace
noncomputable section
namespace Sausage.Axis
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def invPoint (v : V) : V := (2 / ‖v‖ ^ 2) • v
theorem norm_invPoint {v : V} (hv : v ≠ 0) : ‖invPoint v‖ = 2 / ‖v‖ := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [invPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp
theorem invPoint_ne_zero {v : V} (hv : v ≠ 0) : invPoint v ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_invPoint hv]
  exact div_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hv)
theorem invPoint_involutive (v : V) : invPoint (invPoint v) = v := by
  by_cases hv : v = 0
  · simp [hv, invPoint]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [invPoint, norm_invPoint hv, invPoint, smul_smul]
  have h : (2 / (2 / ‖v‖) ^ 2) * (2 / ‖v‖ ^ 2) = 1 := by field_simp
  rw [h, one_smul]
theorem invPoint_injective : Function.Injective (invPoint : V → V) := by
  intro v w h
  simpa only [invPoint_involutive] using congrArg invPoint h
theorem axis_invPoint {v : V} (hv : v ≠ 0) : axis (invPoint v) = ‖v‖⁻¹ • v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [axis, norm_invPoint hv, invPoint, smul_smul]
  congr 1
  field_simp
theorem foot_invPoint {v : V} (hv : v ≠ 0) :
    (1 / ‖invPoint v‖) • axis (invPoint v) = (1 / 2 : ℝ) • v := by
  rw [axis_invPoint hv, norm_invPoint hv, smul_smul]
  congr 1
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  field_simp
theorem invPoint_interior {v w : V} (hv : v ≠ 0) (hw : w ≠ 0)
    (hv2 : ‖v‖ < 2 * √2) (hw2 : 2 ≤ ‖w‖) (hvw : 2 ≤ ‖v - w‖) :
    ⟪(1 / ‖invPoint v‖) • axis (invPoint v), invPoint w⟫ < 1 := by
  have hs : ‖v‖ ^ 2 < 8 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), norm_nonneg v,
      Real.sqrt_nonneg 2]
  have hwpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hdiff := norm_sub_sq_real v w
  have hi : ⟪v,w⟫ < ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖w‖ - 2), sq_nonneg (‖v-w‖ - 2)]
  rw [foot_invPoint hv, invPoint, real_inner_smul_left, real_inner_smul_right]
  have heq : (1 / 2 : ℝ) * (2 / ‖w‖ ^ 2 * ⟪v,w⟫) = ⟪v,w⟫ / ‖w‖ ^ 2 := by ring
  rw [heq, div_lt_one hwpos]
  exact hi
theorem closedBall_bound (S : Finset V) (hn : 0 < S.card)
    (hsep : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 2 ≤ dist v w)
    (z : V) (r : ℝ) (hr : ∀ v ∈ S, ‖v-z‖ ^ 2 ≤ r ^ 2) :
    2 * ((S.card : ℝ) - 1) / S.card ≤ r ^ 2 := by
  classical
  have hterm : ∀ v ∈ S, ∀ w ∈ S,
      ‖v-w‖ ^ 2 ≤ 2 * r ^ 2 - 2 * ⟪v-z,w-z⟫ := by
    intro v hv w hw
    rw [show v-w = (v-z)-(w-z) by abel, norm_sub_sq_real]
    linarith [hr v hv, hr w hw]
  have hsum : (∑ v ∈ S, ∑ w ∈ S, ‖v-w‖ ^ 2) ≤
      (S.card : ℝ) * S.card * (2*r^2) - 2 * ‖∑ v ∈ S, (v-z)‖ ^ 2 := by
    calc _ ≤ ∑ v ∈ S, ∑ w ∈ S, (2*r^2 - 2*⟪v-z,w-z⟫) :=
        Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => hterm v hv w hw
      _ = _ := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp_rw [inner_sum]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
  have hrow : ∀ v ∈ S, ((S.card : ℝ)-1)*4 ≤ ∑ w ∈ S, ‖v-w‖ ^ 2 := by
    intro v hv
    rw [← Finset.add_sum_erase S _ hv, sub_self, norm_zero]
    have h4 : ∀ w ∈ S.erase v, (4 : ℝ) ≤ ‖v-w‖ ^ 2 := by
      intro w hw
      obtain ⟨hwv, hwS⟩ := Finset.mem_erase.mp hw
      have h := hsep v hv w hwS hwv.symm
      rw [dist_eq_norm] at h
      nlinarith [norm_nonneg (v-w)]
    have h := Finset.card_nsmul_le_sum (S.erase v) _ 4 h4
    rw [Finset.card_erase_of_mem hv, nsmul_eq_mul, Nat.cast_pred hn] at h
    linarith
  have hlow := Finset.card_nsmul_le_sum S _ _ hrow
  rw [nsmul_eq_mul] at hlow
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hn
  rw [div_le_iff₀ hpos]
  have hkey : (S.card : ℝ) * (2 * ((S.card : ℝ)-1)) ≤
      (S.card : ℝ) * (r^2*S.card) := by
    nlinarith [sq_nonneg ‖∑ v ∈ S, (v-z)‖]
  exact le_of_mul_le_mul_left hkey hpos
theorem invPoint_ball {v x : V} (hv : v ≠ 0) (hx : 1 ≤ ⟪x,invPoint v⟫) :
    ‖v-x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hn : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hi : ‖v‖ ^ 2 ≤ 2 * ⟪x,v⟫ := by
    rw [invPoint, real_inner_smul_right] at hx
    have he : 2 / ‖v‖ ^ 2 * ⟪x,v⟫ = (2 * ⟪x,v⟫) / ‖v‖ ^ 2 := by ring
    rw [he, le_div_iff₀ hn, one_mul] at hx
    exact hx
  rw [norm_sub_sq_real, real_inner_comm]
  linarith
def inverted (c : V) (Q : Finset V) : Finset V := by
  classical
  exact Q.image (fun b => invPoint (b-c))
lemma mem_inverted {p c : V} {Q : Finset V} :
    p ∈ inverted c Q ↔ ∃ b ∈ Q, invPoint (b-c) = p := by
  classical
  exact Finset.mem_image
theorem inverted_good (c : V) (Q : Finset V)
    (hsep : ∀ b ∈ Q, ∀ b' ∈ Q, b ≠ b' → 2 ≤ dist b b')
    (hr : ∀ b ∈ Q, 2 ≤ dist b c ∧ dist b c < 2 * √2) :
    ∀ p ∈ inverted c Q, p ≠ 0 ∧ Interior (inverted c Q) p := by
  classical
  intro p hp
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
  have hb0 : b-c ≠ 0 := by
    have h := (hr b hb).1
    rw [dist_eq_norm] at h
    intro he; rw [he, norm_zero] at h; linarith
  refine ⟨invPoint_ne_zero hb0, ?_⟩
  intro p' hp' hne
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hp'
  have hb'0 : b'-c ≠ 0 := by
    have h := (hr b' hb').1
    rw [dist_eq_norm] at h
    intro he; rw [he, norm_zero] at h; linarith
  apply invPoint_interior hb0 hb'0
  · simpa only [dist_eq_norm] using (hr b hb).2
  · simpa only [dist_eq_norm] using (hr b' hb').1
  · rw [show b-c-(b'-c) = b-b' by abel, ← dist_eq_norm]
    apply hsep b hb b' hb'
    intro he; subst b'; exact hne rfl
theorem inverted_separated (c : V) (Q : Finset V)
    (hsep : ∀ b ∈ Q, ∀ b' ∈ Q, b ≠ b' → 2 ≤ dist b b')
    (hr : ∀ b ∈ Q, 2 ≤ dist b c) : SeparatedRows 0 0 (inverted c Q) := by
  classical
  intro x S hS hx
  let B := Q.filter (fun b => invPoint (b-c) ∈ S)
  have hBc : c ∉ B := by
    intro h
    have hh := hr c (Finset.mem_filter.mp h).1
    simp only [dist_self] at hh
    linarith
  have hBim : B.image (fun b => invPoint (b-c)) = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hb).2
    · intro hp
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp (hS hp)
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, he.symm ▸ hp⟩, he⟩
  have hcard : B.card = S.card := by
    rw [← hBim]
    symm
    apply Finset.card_image_of_injective
    intro b b' he
    exact sub_left_injective (invPoint_injective he)
  have hpack : ∀ b ∈ insert c B, ∀ b' ∈ insert c B, b ≠ b' → 2 ≤ dist b b' := by
    intro b hb b' hb' hne
    rcases Finset.mem_insert.mp hb with rfl | hb
    · have hb' : b' ∈ B := (Finset.mem_insert.mp hb').resolve_left (Ne.symm hne)
      rw [dist_comm]
      exact hr b' (Finset.mem_filter.mp hb').1
    · rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact hr b (Finset.mem_filter.mp hb).1
      · exact hsep b (Finset.mem_filter.mp hb).1 b' (Finset.mem_filter.mp hb').1 hne
  have hball : ∀ b ∈ insert c B, ‖b-(c+x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simp [sub_add_eq_sub_sub]
    · have hbQ := (Finset.mem_filter.mp hb).1
      have hb0 : b-c ≠ 0 := by
        have hh := hr b hbQ
        rw [dist_eq_norm] at hh
        intro he; rw [he, norm_zero] at hh; linarith
      rw [show b-(c+x) = (b-c)-x by abel]
      exact invPoint_ball hb0 (hx _ (Finset.mem_filter.mp hb).2)
  have hh := closedBall_bound (insert c B) (by simp) hpack (c+x) ‖x‖ hball
  rw [Finset.card_insert_of_notMem hBc, hcard] at hh
  simpa [threshold, Nat.cast_add, Nat.cast_one] using hh
end Sausage.Axis
end
open MeasureTheory Metric Set InnerProductGeometry
open scoped Real RealInnerProductSpace
noncomputable section
namespace Sausage
theorem cscCap_le_sqrt_two (x : ℝ) : cscCap x ≤ Real.sqrt 2 := by
  unfold cscCap
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _
private lemma aux_kernel_angle_continuous {d : ℕ} (e : E d) :
    Continuous fun u : sphere (0 : E d) 1 => angle (u : E d) e := by
  have h : (fun u : sphere (0 : E d) 1 => angle (u : E d) e) =
      fun u : sphere (0 : E d) 1 => Real.arccos (⟪(u : E d), e⟫ / (1 * ‖e‖)) := by
    funext u
    have hu : ‖(u : E d)‖ = 1 := by simpa using u.property
    rw [angle, hu]
  rw [h]
  exact Real.continuous_arccos.comp
    ((continuous_subtype_val.inner continuous_const).div_const _)
private lemma aux_kernel_alphaE_continuous {d : ℕ} (Ecode : Finset (E d)) :
    Continuous fun u : sphere (0 : E d) 1 => alphaE Ecode (u : E d) := by
  unfold alphaE
  by_cases h : Ecode.Nonempty
  · simp only [h, dite_true]
    exact Continuous.finset_inf'_apply h (fun η _ => aux_kernel_angle_continuous η)
  · simp only [h, dite_false]
    exact continuous_const
private lemma aux_kernel_maxCos_continuous {d : ℕ} (Ecode : Finset (E d)) :
    Continuous fun u : sphere (0 : E d) 1 => maxCos Ecode (u : E d) := by
  unfold maxCos
  by_cases h : Ecode.Nonempty
  · simp only [h, dite_true]
    exact Continuous.finset_sup'_apply h
      (fun η _ => continuous_subtype_val.inner continuous_const)
  · simp only [h, dite_false]
    exact continuous_const
theorem measurable_alphaE {d : ℕ} (Ecode : Finset (E d)) :
    Measurable fun u : sphere (0 : E d) 1 => alphaE Ecode (u : E d) :=
  (aux_kernel_alphaE_continuous Ecode).measurable
theorem alphaE_nonneg {d : ℕ} (Ecode : Finset (E d)) (u : E d) : 0 ≤ alphaE Ecode u := by
  unfold alphaE
  split_ifs with h
  · exact Finset.le_inf' _ _ fun η _ => angle_nonneg _ _
  · exact Real.pi_pos.le
theorem alphaE_le_pi {d : ℕ} (Ecode : Finset (E d)) (u : E d) : alphaE Ecode u ≤ π := by
  unfold alphaE
  split_ifs with h
  · obtain ⟨η, hη⟩ := h
    exact (Finset.inf'_le _ hη).trans (angle_le_pi _ _)
  · exact le_rfl
theorem measurable_routeRad {d : ℕ} (c : E d) (Q : Finset (E d)) :
    Measurable fun u : sphere (0 : E d) 1 => routeRad c Q (u : E d) := by
  have hwall : Measurable fun u : sphere (0 : E d) 1 => wallRad c Q (u : E d) := by
    unfold wallRad
    by_cases h : Q.Nonempty
    · simp only [h, dite_true]
      set g : E d → sphere (0 : E d) 1 → ℝ := fun b u =>
        if 0 < Real.cos (angle (u : E d) (b - c)) then
          dist b c / 2 / Real.cos (angle (u : E d) (b - c)) else Real.sqrt 2 with hg
      have hfun : (fun u : sphere (0 : E d) 1 => Q.inf' h (fun b => g b u)) = Q.inf' h g :=
        funext fun u => (Finset.apply_inf'_eq_inf'_comp (f := g) h
          (fun F : sphere (0 : E d) 1 → ℝ => F u) (fun _ _ => rfl)).symm
      rw [hfun]
      refine Finset.inf'_induction h g (p := Measurable) (fun _ hf _ hg' => hf.inf hg')
        fun b _ => ?_
      have hcos := (Real.continuous_cos.comp (aux_kernel_angle_continuous (b - c))).measurable
      exact Measurable.ite (measurableSet_lt measurable_const hcos)
        (measurable_const.div hcos) measurable_const
    · simp only [h, dite_false]
      exact measurable_const
  exact (hwall.min measurable_const).min (aux_kernel_measurable_cscCap.comp (measurable_alphaE _))
theorem routeRad_nonneg {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) : 0 ≤ routeRad c Q u := by
  unfold routeRad
  refine le_min (le_min ?_ (Real.sqrt_nonneg 2)) (zero_le_one.trans (aux_kernel_one_le_cscCap
    (Real.sin_nonneg_of_nonneg_of_le_pi (alphaE_nonneg _ u) (alphaE_le_pi _ u))))
  unfold wallRad
  split_ifs with h
  · refine Finset.le_inf' _ _ fun b _ => ?_
    split_ifs with hc
    · exact div_nonneg (div_nonneg dist_nonneg zero_le_two) hc.le
    · exact Real.sqrt_nonneg 2
  · exact Real.sqrt_nonneg 2
theorem routeRad_le_sqrt_two {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) :
    routeRad c Q u ≤ Real.sqrt 2 :=
  (min_le_left _ _).trans (min_le_right _ _)
theorem measurableSet_served {d : ℕ} (Ecode : Finset (E d)) :
    MeasurableSet {u : sphere (0 : E d) 1 | 0 < maxCos Ecode (u : E d)} :=
  (isOpen_lt continuous_const (aux_kernel_maxCos_continuous Ecode)).measurableSet
theorem cscCap_antitoneOn : AntitoneOn cscCap (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0
    have : cscCap 0 = Real.sqrt 2 := by simp [cscCap]
    rw [this]
    exact cscCap_le_sqrt_two y
  · have hsx : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [hx.2, Real.pi_pos])
    have hsxy : Real.sin x ≤ Real.sin y :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy.2 hxy
    have hsy : Real.sin y ≠ 0 := by linarith
    unfold cscCap
    simp only [hsx.ne', hsy, ↓reduceIte]
    exact min_le_min_right _ (one_div_le_one_div_of_le hsx hsxy)
end Sausage
end
open MeasureTheory Metric Set InnerProductGeometry
open scoped Real RealInnerProductSpace
noncomputable section
namespace Sausage.Axis
lemma sub_ne_zero_of_sep {d : ℕ} {c b : E d} (h : 2 ≤ dist b c) : b-c ≠ 0 := by
  rw [dist_eq_norm] at h
  intro he
  rw [he, norm_zero] at h
  linarith
lemma invPoint_parameter {d : ℕ} {c b : E d} (h : 2 ≤ dist b c) :
    1 / ‖invPoint (b-c)‖ = dist b c / 2 := by
  rw [norm_invPoint (sub_ne_zero_of_sep h), dist_eq_norm]
  field_simp
lemma invPoint_inner {d : ℕ} {c b u : E d} (hu : ‖u‖ = 1) :
    ⟪u,invPoint (b-c)⟫ = 2 / ‖b-c‖ * Real.cos (angle u (b-c)) := by
  rw [invPoint, real_inner_smul_right, cos_angle, hu, one_mul]
  ring
lemma angle_axis {d : ℕ} {p u : E d} (hp : p ≠ 0) (hu : ‖u‖ = 1) :
    angle u (axis p) = Real.arccos ⟪u,axis p⟫ := by
  rw [angle, hu, norm_axis hp, mul_one, div_one]
lemma winner_axis_positive {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : Finset V} {p u : V} (h : Wins P p u) : 0 < ⟪u,axis p⟫ := by
  have hp : p ≠ 0 := by intro he; simpa [he] using h.1
  rw [axis, real_inner_smul_right]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hp)) h.1
lemma served_of_wins {d : ℕ} {c : E d} {Q : Finset (E d)}
    (hr : ∀ b ∈ Q, 2 ≤ dist b c) {p u : E d}
    (hp : p ∈ inverted c Q) (hw : Wins (inverted c Q) p u) :
    0 < maxCos (dirs c Q) u := by
  classical
  obtain ⟨b, hb, rfl⟩ := mem_inverted.mp hp
  have hb0 := sub_ne_zero_of_sep (hr b hb)
  have hdir : dir c b = axis (invPoint (b-c)) := (axis_invPoint hb0).symm
  have hbD : dir c b ∈ dirs c Q := Finset.mem_image_of_mem _ hb
  rw [maxCos, dif_pos ⟨_, hbD⟩]
  apply lt_of_lt_of_le _ (Finset.le_sup' (fun η => ⟪u,η⟫) hbD)
  rw [hdir]
  exact winner_axis_positive hw
lemma not_served_of_peak_zero {d : ℕ} {c : E d} {Q : Finset (E d)}
    (hr : ∀ b ∈ Q, 2 ≤ dist b c) {u : E d}
    (hz : peak (inverted c Q) u = 0) : ¬ 0 < maxCos (dirs c Q) u := by
  classical
  apply not_lt.mpr
  unfold maxCos
  split_ifs with hn
  · apply Finset.sup'_le
    intro η hη
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hη
    have hb0 := sub_ne_zero_of_sep (hr b hb)
    have hle : ⟪u,invPoint (b-c)⟫ ≤ 0 := by
      rw [← hz]
      exact peak_upper (mem_inverted.mpr ⟨b,hb,rfl⟩) u
    rw [show dir c b = axis (invPoint (b-c)) from (axis_invPoint hb0).symm,
      axis, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  · norm_num
lemma radius_lower_of_wins {d : ℕ} {c : E d} {Q : Finset (E d)}
    (hr : ∀ b ∈ Q, 2 ≤ dist b c) {p u : E d}
    (hp : p ∈ inverted c Q) (hu : ‖u‖ = 1) (hw : Wins (inverted c Q) p u) :
    wRad (2 * (1 / ‖p‖)) (Real.arccos ⟪u,axis p⟫) ≤ routeRad c Q u := by
  classical
  obtain ⟨b, hb, rfl⟩ := mem_inverted.mp hp
  have hb0 := sub_ne_zero_of_sep (hr b hb)
  let p := invPoint (b-c)
  let θ := Real.arccos ⟪u,axis p⟫
  have hp0 : p ≠ 0 := invPoint_ne_zero hb0
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθ : θ < π/2 := Real.arccos_lt_pi_div_two.mpr (winner_axis_positive hw)
  have hθa : θ = angle u (dir c b) := by
    rw [show dir c b = axis p from (axis_invPoint hb0).symm]
    exact (angle_axis hp0 hu).symm
  have ha0 := alphaE_nonneg (dirs c Q) u
  have hamin : alphaE (dirs c Q) u ≤ θ := by
    rw [hθa, alphaE, dif_pos ⟨_, Finset.mem_image_of_mem (dir c) hb⟩]
    exact Finset.inf'_le _ (Finset.mem_image_of_mem (dir c) hb)
  have hcsc : cscCap θ ≤ cscCap (alphaE (dirs c Q) u) :=
    cscCap_antitoneOn ⟨ha0, hamin.trans hθ.le⟩ ⟨hθ0,hθ.le⟩ hamin
  have hcos : Real.cos θ = ⟪u,p⟫ / ‖p‖ := by
    unfold θ
    rw [← angle_axis hp0 hu, cos_angle, hu, norm_axis hp0, mul_one, div_one,
      axis, real_inner_smul_right]
    ring
  have hterm : (2*(1/‖p‖))/2/Real.cos θ = 1/⟪u,p⟫ := by
    rw [hcos]
    have hn := norm_ne_zero_iff.mpr hp0
    have hi := ne_of_gt hw.1
    field_simp
  have hwall : min (min ((2*(1/‖p‖))/2/Real.cos θ) (√2)) (cscCap θ) ≤ wallRad c Q u := by
    rw [wallRad, dif_pos ⟨b,hb⟩]
    apply Finset.le_inf'
    intro b' hb'
    split_ifs with hcos'
    · have hbp : 0 < ⟪u,invPoint (b'-c)⟫ := by
        rw [invPoint_inner hu]
        exact mul_pos (div_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero_of_sep (hr b' hb')))) hcos'
      have hle : ⟪u,invPoint (b'-c)⟫ ≤ ⟪u,p⟫ := by
        by_cases he : invPoint (b'-c) = p
        · rw [he]
        · exact (hw.2 _ (mem_inverted.mpr ⟨b',hb',rfl⟩) he).le
      have heq : dist b' c / 2 / Real.cos (angle u (b'-c)) = 1/⟪u,invPoint (b'-c)⟫ := by
        rw [invPoint_inner hu, dist_eq_norm]
        field_simp
      rw [heq]
      apply le_trans ((min_le_left _ _).trans (min_le_left _ _))
      rw [hterm]
      exact one_div_le_one_div_of_le hbp hle
    · exact (min_le_left _ _).trans (min_le_right _ _)
  change wRad (2*(1/‖p‖)) θ ≤ _
  rw [wRad, if_pos hθ, routeRad]
  exact le_min (le_min hwall ((min_le_left _ _).trans (min_le_right _ _)))
    ((min_le_right _ _).trans hcsc)
end Sausage.Axis
end
open MeasureTheory Metric Set InnerProductGeometry
open scoped Real RealInnerProductSpace
open MeasureTheory Metric Set
open scoped Real RealInnerProductSpace
noncomputable section
namespace Sausage.Axis
def Total : Prop := ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ} (hn : 2 ≤ n) (hdim : Module.finrank ℝ V = n)
    {P : Finset V} (hsep : SeparatedRows 0 0 P)
    (hp : ∀ p ∈ P, p ≠ 0 ∧ Interior P p)
    {F : V → ℝ} (hi : Integrable (fun u : sphere (0 : V) 1 => F u) (omegaOf V))
    (hz : ∀ u : V, ‖u‖ = 1 → peak P u = 0 → 0 ≤ F u)
    (g : V → ℝ → ℝ)
    (hg : ∀ p ∈ P, Measurable (g p))
    (hb : ∀ p ∈ P, ∃ B : ℝ, ∀ x ∈ Icc (0:ℝ) (π/2), |g p x| ≤ B)
    (hlo : ∀ p ∈ P, ∀ u : V, ‖u‖ = 1 → Wins P p u →
      g p (Real.arccos ⟪u,axis p⟫) ≤ F u)
    (hgood : ∀ p ∈ P, Good (n-1) 1 ((1 / ‖p‖)^2) (ray n (1 / ‖p‖) (g p))),
    0 ≤ ∫ u : sphere (0 : V) 1, F u ∂(omegaOf V)
def servedKernel (d : ℕ) (c : E d) (Q : Finset (E d)) (u : E d) : ℝ :=
  if 0 < maxCos (dirs c Q) u then routeRad c Q u ^ d - T d else 0
lemma kernel_abs_bound (d : ℕ) {l x : ℝ} (hl : 1 ≤ l) (hx : x ∈ Icc (0:ℝ) (π/2)) :
    |wRad (2*l) x ^ d - T d| ≤ √2 ^ d + |T d| := by
  have hnon : 0 ≤ wRad (2*l) x := (by norm_num : (0:ℝ) ≤ 1).trans
    (one_le_wRad (by linarith) hx.1 (by linarith [hx.2, Real.pi_pos]))
  calc _ ≤ |wRad (2*l) x ^ d| + |T d| := abs_sub _ _
    _ ≤ √2 ^ d + |T d| := by
      rw [abs_of_nonneg (pow_nonneg hnon d)]
      exact add_le_add_left (pow_le_pow_left₀ hnon (wRad_le_sqrt_two hx.1) d) _
lemma integrable_servedKernel (d : ℕ) (c : E d) (Q : Finset (E d)) :
    Integrable (fun u : sphere (0 : E d) 1 => servedKernel d c Q u) (omegaOf (E d)) := by
  have hm : Measurable (fun u : sphere (0 : E d) 1 => servedKernel d c Q u) :=
    Measurable.ite (measurableSet_served _) (((measurable_routeRad c Q).pow_const d).sub measurable_const)
      measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable (√2 ^ d + |T d|)
  apply Filter.Eventually.of_forall
  intro u
  rw [Real.norm_eq_abs]
  unfold servedKernel
  split_ifs
  · calc _ ≤ |routeRad c Q u ^ d| + |T d| := abs_sub _ _
      _ ≤ √2 ^ d + |T d| := by
        rw [abs_of_nonneg (pow_nonneg (routeRad_nonneg c Q u) d)]
        exact add_le_add_left (pow_le_pow_left₀ (routeRad_nonneg c Q u)
          (routeRad_le_sqrt_two c Q u) d) _
  · simp only [abs_zero]
    positivity
lemma Mcap_eq_integral (d : ℕ) (c : E d) (Q : Finset (E d)) :
    Mcap d c Q = K d * ∫ u : sphere (0 : E d) 1, servedKernel d c Q u ∂(omegaOf (E d)) := by
  rw [Mcap, ← integral_indicator (measurableSet_served _), ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  by_cases h : 0 < maxCos (dirs c Q) (u : E d)
  · rw [Set.indicator_of_mem (show u ∈ {u : sphere (0 : E d) 1 | 0 < maxCos (dirs c Q) (u : E d)} from h)]
    simp only [servedKernel, if_pos h, T]
    field_simp [ne_of_gt (K_pos d)] <;> ring
  · simp [h, servedKernel]
lemma invPoint_parameter_bounds {d : ℕ} {c : E d} {Q : Finset (E d)}
    (hr : ∀ b ∈ Q, 2 ≤ dist b c ∧ dist b c < 2*√2) {p : E d} (hp : p ∈ inverted c Q) :
    1 ≤ 1/‖p‖ ∧ 1/‖p‖ < √2 := by
  classical
  obtain ⟨b,hb,rfl⟩ := mem_inverted.mp hp
  rw [invPoint_parameter (hr b hb).1]
  constructor <;> linarith [(hr b hb).1, (hr b hb).2]
theorem finish (total : Total)
    (hgood : ∀ d : ℕ, 5 ≤ d → ∀ l : ℝ, 1 ≤ l → l < √2 →
      Good (d-1) 1 (l^2) (ray d l (fun x => wRad (2*l) x ^ d - T d))) :
    OMA.R_wpc_sausage_conjecture_R3_H3_R1.H2 := by
  classical
  intro d hd c Q hsep hr
  change 0 ≤ Mcap d c Q
  rw [Mcap_eq_integral]
  apply mul_nonneg (K_pos d).le
  refine total (V := E d) (n := d) (by omega) (by simp)
    (inverted_separated c Q hsep (fun b hb => (hr b hb).1))
    (inverted_good c Q hsep hr) (integrable_servedKernel d c Q) ?_
    (fun p x => wRad (2*(1/‖p‖)) x ^ d - T d) ?_ ?_ ?_ ?_
  · intro u hu hz
    simp only [servedKernel, if_neg (not_served_of_peak_zero (fun b hb => (hr b hb).1) hz)]
    exact le_rfl
  · intro p hp
    exact ((measurable_wRad _).pow_const d).sub measurable_const
  · intro p hp
    exact ⟨√2^d+|T d|, fun x hx => kernel_abs_bound d (invPoint_parameter_bounds hr hp).1 hx⟩
  · intro p hp u hu hw
    simp only [servedKernel, if_pos (served_of_wins (fun b hb => (hr b hb).1) hp hw)]
    apply sub_le_sub_right
    apply pow_le_pow_left₀ _ (radius_lower_of_wins (fun b hb => (hr b hb).1) hp hu hw)
    exact (by norm_num : (0:ℝ) ≤ 1).trans (one_le_wRad
      (by linarith [(invPoint_parameter_bounds hr hp).1]) (Real.arccos_nonneg _) (Real.arccos_le_pi _))
  · intro p hp
    exact hgood d hd _ (invPoint_parameter_bounds hr hp).1 (invPoint_parameter_bounds hr hp).2
end Sausage.Axis
end
end
open Sausage Sausage.Axis in
theorem OMA.nearBound : OMA.R_wpc_sausage_conjecture_R3_H3_R1.H2 := by
  apply finish (@total)
  exact scalar F_eq F_safe (fun _ hd _ hl _ hr => Deep.nBand hd hl hr)
    (fun _ hd _ hl _ hq => Deep.nTri hd hl hq) five_poly Jp_pos Lp_pos
theorem OMA.solution : type_of% @OMA.S_wpc_sausage_conjecture.main :=
  OMA.R_wpc_sausage_conjecture_R3.main OMA.collinearBound OMA.cellBound
    (OMA.R_wpc_sausage_conjecture_R3_H3_R1.main OMA.wallBound OMA.nearBound)

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
