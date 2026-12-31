import OMAReductions.R_mo_449522_R1


namespace OMA.Mo449522

open OMA.S_mo_449522
open scoped BigOperators

/-- Longitudinal and transverse coordinates with every mirror at a fixed transverse value. -/
def ParallelFamily {m : ℕ} (a b : Fin m → Plane) : Prop :=
  ∃ (l r : Plane →ₗ[ℝ] ℝ) (d w : Plane),
    l d = 1 ∧ l w = 0 ∧ r d = 0 ∧ r w = 1 ∧ ∀ i, r (a i) = r (b i)

/-- A family with a common mirror direction has an escaping straight ray from every point. -/
theorem parallel_has_ray {m : ℕ} {a b : Fin m → Plane}
    (h : ParallelFamily a b) (p : Plane) :
    ∃ v : Plane, v ≠ 0 ∧
      ∀ t : ℝ, 0 < t → ∀ i, p + t • v ∉ openSegment ℝ (a i) (b i) := by
  obtain ⟨l, r, d, w, hld, hlw, hrd, hrw, hmirrors⟩ := h
  let L : ℝ := 1 + ∑ i : Fin m, (|l (a i) - l p| + |l (b i) - l p|)
  let R : ℝ := 1 + ∑ i : Fin m, |r (a i) - r p|⁻¹
  have hL : 0 < L := by
    dsimp [L]
    positivity
  have hR : 0 < R := by
    dsimp [R]
    positivity
  let ε : ℝ := (L * R)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  let v : Plane := d + ε • w
  have hlv : l v = 1 := by simp [v, hld, hlw]
  have hrv : r v = ε := by simp [v, hrd, hrw]
  have hv : v ≠ 0 := by
    intro hv0
    simp [hv0] at hlv
  refine ⟨v, hv, ?_⟩
  intro t ht i hhit
  obtain ⟨α, β, hα, hβ, hab, hseg⟩ := hhit
  have hsize :
      |l (a i) - l p| + |l (b i) - l p| ≤
        ∑ j : Fin m, (|l (a j) - l p| + |l (b j) - l p|) :=
    Finset.single_le_sum (f := fun j => |l (a j) - l p| + |l (b j) - l p|)
      (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ _)
  have hla : l (a i) < l p + L := by
    dsimp only [L]
    linarith [le_abs_self (l (a i) - l p), abs_nonneg (l (b i) - l p)]
  have hlb : l (b i) < l p + L := by
    dsimp only [L]
    linarith [le_abs_self (l (b i) - l p), abs_nonneg (l (a i) - l p)]
  have hlong : α * l (a i) + β * l (b i) = l p + t := by
    simpa [map_add, map_smul, smul_eq_mul, hlv] using congrArg l hseg
  have hweighted : α * (l p + L) + β * (l p + L) = l p + L := by
    rw [← add_mul, hab, one_mul]
  have htL : t < L := by
    linarith only [hlong, hweighted, mul_lt_mul_of_pos_left hla hα,
      mul_lt_mul_of_pos_left hlb hβ]
  have hnormalA : r (α • a i + β • b i) = r (a i) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hmirrors i, ← add_mul,
      hab, one_mul]
  have hnormalB : r (p + t • v) = r p + t * ε := by simp [hrv, smul_eq_mul]
  have hnormal := congrArg r hseg
  rw [hnormalA, hnormalB] at hnormal
  have hgap : r (a i) - r p = t * ε := by linarith
  have hgap_pos : 0 < r (a i) - r p := by rw [hgap]; exact mul_pos ht hε
  have hsingle : |r (a i) - r p|⁻¹ ≤ ∑ j : Fin m, |r (a j) - r p|⁻¹ :=
    Finset.single_le_sum (f := fun j => |r (a j) - r p|⁻¹)
      (fun j _ => inv_nonneg.mpr (abs_nonneg _)) (Finset.mem_univ _)
  have hinv : (r (a i) - r p)⁻¹ < R := by
    rw [abs_of_pos hgap_pos] at hsingle
    dsimp only [R]
    linarith
  have hRmul : 1 < R * (r (a i) - r p) :=
    (div_lt_iff₀ hgap_pos).1 (by simpa only [one_div] using hinv)
  have hlower : 1/R < r (a i) - r p := (div_lt_iff₀ hR).2 (by simpa [mul_comm] using hRmul)
  have hεL : ε * L = 1/R := by
    dsimp only [ε]
    field_simp [hL.ne', hR.ne']
  have hupper : t * ε < ε * L := by simpa [mul_comm] using mul_lt_mul_of_pos_right htL hε
  linarith only [hlower, hupper, hgap, hεL]

/-- Segments whose displacement vectors are multiples of a common nonzero vector
admit longitudinal and transverse coordinates. -/
theorem parallelFamily_of_direction {m : ℕ} {a b : Fin m → Plane}
    (u : Plane) (hu : u ≠ 0) (h : ∀ i, ∃ s : ℝ, b i - a i = s • u) :
    ParallelFamily a b := by
  let D : ℝ := (u 0)^2 + (u 1)^2
  have hD : D ≠ 0 := by
    intro hD0
    have hsum : (u 0)^2 + (u 1)^2 = 0 := hD0
    have h0 : u 0 = 0 := eq_zero_of_pow_eq_zero (by nlinarith [sq_nonneg (u 1)] : (u 0)^2 = 0)
    have h1 : u 1 = 0 := eq_zero_of_pow_eq_zero (by nlinarith [sq_nonneg (u 0)] : (u 1)^2 = 0)
    apply hu
    ext i
    fin_cases i <;> simp [h0, h1]
  let e (i : Fin 2) : Plane →ₗ[ℝ] ℝ := PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i
  let l : Plane →ₗ[ℝ] ℝ := D⁻¹ • (u 0 • e 0 + u 1 • e 1)
  let r : Plane →ₗ[ℝ] ℝ := D⁻¹ • (-(u 1) • e 0 + u 0 • e 1)
  let w : Plane := EuclideanSpace.single (0 : Fin 2) (-(u 1)) + EuclideanSpace.single 1 (u 0)
  have hl (x : Plane) : l x = D⁻¹ * (u 0 * x 0 + u 1 * x 1) := rfl
  have hr (x : Plane) : r x = D⁻¹ * (-(u 1) * x 0 + u 0 * x 1) := rfl
  have hw0 : w 0 = -(u 1) := by
    simp [w, EuclideanSpace.single, show (0 : Fin 2) ≠ 1 by decide]
  have hw1 : w 1 = u 0 := by
    simp [w, EuclideanSpace.single, show (1 : Fin 2) ≠ 0 by decide]
  have hru : r u = 0 := by rw [hr]; ring
  refine ⟨l, r, u, w, ?_, ?_, hru, ?_, ?_⟩
  · rw [hl, show u 0 * u 0 + u 1 * u 1 = D by dsimp [D]; ring, inv_mul_cancel₀ hD]
  · rw [hl, hw0, hw1]
    ring
  · rw [hr, hw0, hw1, show -(u 1) * -(u 1) + u 0 * u 0 = D by dsimp [D]; ring,
      inv_mul_cancel₀ hD]
  · intro i
    obtain ⟨s, hs⟩ := h i
    have he := congrArg r hs
    rw [map_sub, map_smul, hru, smul_zero] at he
    exact (sub_eq_zero.mp he).symm

end OMA.Mo449522

theorem OMA.solution : OMA.R_mo_449522_R1.H1 := by
  intro m a b p ⟨u, hu, h⟩
  have basis := OMA.Mo449522.parallelFamily_of_direction u hu h
  obtain ⟨v, hv, clear⟩ := OMA.Mo449522.parallel_has_ray basis p
  exact OMA.Mo449522.escape_of_ray hv clear
