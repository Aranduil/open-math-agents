import Mathlib
/-! An arbitrary finite Cayley graph: the spectral weight omitted when its normalized
Laplacian eigenvalues exceed L is at most 1/(2L) for any unit-edge-Lipschitz function. -/
open Finset
open scoped BigOperators
noncomputable section
namespace CayleyFourierEnergy
variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]

def lap (S : Finset G) (f : G → ℝ) (g : G) : ℝ := ∑ s ∈ S, (f g - f (g*s))

lemma dirichlet (S : Finset G) (f : G → ℝ) :
    (∑ g, ∑ s ∈ S, (f g-f (g*s))^2) = 2*∑ g, f g*lap S f g := by
  classical
  have hedge (s : G) : (∑ g, (f g-f (g*s))^2) = 2*∑ g, f g*(f g-f (g*s)) := by
    have hperm : (∑ g, f (g*s)^2) = ∑ g, f g^2 :=
      Fintype.sum_equiv (Equiv.mulRight s) _ _ (by simp)
    calc
      _ = ∑ g, (f g^2 + f (g*s)^2 - 2*(f g*f (g*s))) := by apply sum_congr rfl; intros; ring
      _ = _ := by
        simp_rw [mul_sub, ← sq, sum_sub_distrib, sum_add_distrib, ← mul_sum, hperm]; ring
  unfold lap
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [hedge]
  rw [← mul_sum, sum_comm]
  simp only [mul_sum]

def Ortho (b : I → G → ℝ) : Prop :=
  ∀ i j, ∑ g, b i g*b j g = if i=j then (Fintype.card G:ℝ) else 0

omit [Group G] [Fintype I] in
lemma projected_inner (b : I → G → ℝ) (h : Ortho b) (c : I → ℝ) (A : Finset I) (j : I) :
    (∑ g, (∑ i ∈ A, c i*b i g)*b j g) =
      if j ∈ A then c j*(Fintype.card G:ℝ) else 0 := by
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  unfold Ortho at h
  simp_rw [← mul_sum, h]
  simp [mul_ite]

omit [Group G] [Fintype I] in
lemma parseval (b : I → G → ℝ) (h : Ortho b) (c : I → ℝ) (A : Finset I) :
    (∑ g, (∑ i ∈ A, c i*b i g)^2) = (Fintype.card G:ℝ)*∑ i ∈ A, c i^2 := by
  simp only [pow_two, mul_sum] 
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have e (g : G) : (∑ i ∈ A, c i*b i g)*(c j*b j g) =
      c j*((∑ i ∈ A, c i*b i g)*b j g) := by ring
  simp_rw [e, ← mul_sum, projected_inner b h c A j, if_pos hj]
  ring

lemma spectral_identity (S : Finset G) (f : G → ℝ) (b : I → G → ℝ) (h : Ortho b)
    (c eigenvalue : I → ℝ) (hf : ∀ g, f g = ∑ i, c i*b i g)
    (he : ∀ i g, lap S (b i) g = S.card * eigenvalue i * b i g) :
    (∑ g, ∑ s ∈ S, (f g-f (g*s))^2) =
      2*S.card*(Fintype.card G:ℝ)*∑ i, eigenvalue i*c i^2 := by
  have hl (g : G) : lap S f g = ∑ i, (S.card*eigenvalue i*c i)*b i g := by
    unfold lap
    simp_rw [hf, ← sum_sub_distrib, ← mul_sub]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum]
    change c i * lap S (b i) g = _
    rw [he]; ring
  have hi (i : I) : (∑ g, f g*((S.card*eigenvalue i*c i)*b i g)) =
      (S.card*eigenvalue i*c i)*(c i*Fintype.card G) := by
    have hp : (∑ g, f g * b i g) = c i * Fintype.card G := by
      simpa only [hf, mem_univ, if_true] using projected_inner b h c univ i
    rw [← hp, mul_sum]
    apply sum_congr rfl; intros; ring
  rw [dirichlet]
  calc
    _ = 2*∑ g, ∑ i, f g*((S.card*eigenvalue i*c i)*b i g) := by simp only [hl, mul_sum]
    _ = 2*∑ i, ∑ g, f g*((S.card*eigenvalue i*c i)*b i g) := by rw [sum_comm]
    _ = _ := by
      simp_rw [hi]
      rw [mul_sum, mul_sum]
      apply sum_congr rfl; intros; ring

/-- Finite-group, normalized-uniform L² tail for any union of discarded eigenmodes.
Whole irreducible-representation blocks are obtained by including all their modes. -/
theorem discarded_energy (S : Finset G) (hS : S.Nonempty) (f : G → ℝ)
    (hfLip : ∀ g, ∀ s ∈ S, |f g-f (g*s)| ≤ 1) (b : I → G → ℝ) (h : Ortho b)
    (c eigenvalue : I → ℝ) (hf : ∀ g, f g = ∑ i, c i*b i g)
    (he : ∀ i g, lap S (b i) g = S.card*eigenvalue i*b i g)
    (hn : ∀ i, 0 ≤ eigenvalue i) (A : Finset I) (L : ℝ) (hL : 0 < L)
    (hA : ∀ i ∈ A, L ≤ eigenvalue i) : (∑ i ∈ A, c i^2) ≤ 1/(2*L) := by
  have ht : L * (∑ i ∈ A, c i^2) ≤ ∑ i, eigenvalue i*c i^2 := calc
    _ = ∑ i ∈ A, L*c i^2 := mul_sum ..
    _ ≤ ∑ i ∈ A, eigenvalue i*c i^2 := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hA i hi) (sq_nonneg _))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg (hn i) (sq_nonneg _))
  have hd : (∑ g, ∑ s ∈ S, (f g-f (g*s))^2) ≤ (Fintype.card G:ℝ)*S.card := calc
    _ ≤ ∑ _g : G, ∑ _s ∈ S, (1:ℝ) := by
      apply sum_le_sum; intro g _; apply sum_le_sum; intro s hs
      have hh := hfLip g s hs
      nlinarith [sq_abs (f g-f (g*s)), mul_nonneg (abs_nonneg (f g-f (g*s))) (sub_nonneg.mpr hh)]
    _ = _ := by simp
  rw [spectral_identity S f b h c eigenvalue hf he] at hd
  have ht' : 2*(∑ i, eigenvalue i*c i^2) ≤ 1 := by
    have hpos : 0 < (Fintype.card G:ℝ)*S.card := by
      have : 0 < S.card := card_pos.mpr hS
      positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [hd]
  rw [le_div_iff₀ (by positivity)]
  linarith

def wordDistance (S : Finset G) (g : G) : ℝ := (SimpleGraph.mulCayley (S : Set G)).dist 1 g

lemma wordDistance_edge (S : Finset G) (g s : G) (hs : s ∈ S) :
    |wordDistance S g-wordDistance S (g*s)| ≤ 1 := by
  by_cases hh : g = g*s
  · rw [← hh]; simp
  let C := SimpleGraph.mulCayley (S:Set G)
  have he : C.Adj g (g*s) := (SimpleGraph.mulCayley_adj' _ _ _).mpr ⟨hh,s,hs,Or.inl rfl⟩
  have ha := he.reachable.dist_triangle_right (1:G)
  have hb := he.symm.reachable.dist_triangle_right (1:G)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr he] at ha
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr he.symm] at hb
  change |(C.dist 1 g:ℝ)-(C.dist 1 (g*s):ℝ)| ≤ 1
  apply abs_le.mpr
  have ha' : (C.dist 1 (g*s):ℝ) ≤ (C.dist 1 g:ℝ)+1 := by exact_mod_cast ha
  have hb' : (C.dist 1 g:ℝ) ≤ (C.dist 1 (g*s):ℝ)+1 := by exact_mod_cast hb
  constructor <;> linarith

theorem wordDistance_tail (S : Finset G) (hS : S.Nonempty)
    (b : I → G → ℝ) (h : Ortho b) (c eigenvalue : I → ℝ)
    (hf : ∀ g, wordDistance S g = ∑ i, c i*b i g)
    (he : ∀ i g, lap S (b i) g = S.card*eigenvalue i*b i g)
    (hn : ∀ i, 0 ≤ eigenvalue i) (A : Finset I) (L : ℝ) (hL : 0 < L)
    (hA : ∀ i ∈ A, L ≤ eigenvalue i) : (∑ i ∈ A, c i^2) ≤ 1/(2*L) :=
  discarded_energy S hS (wordDistance S) (wordDistance_edge S) b h c eigenvalue hf he hn A L hL hA

end CayleyFourierEnergy
#print axioms CayleyFourierEnergy.wordDistance_tail
#print axioms CayleyFourierEnergy.discarded_energy
#print axioms CayleyFourierEnergy.parseval
