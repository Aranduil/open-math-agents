import OMAReductions.R_granville_hyperelliptic_twist_count_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Claude Opus 5.5 and Codex, gpt-6.3-astra)
-- Source: https://github.com/mjkang-estrella/open-math-agents/blob/28512c9bb8cdf64176fe298fc1b92b4cda577efe/research/gln-applications/mathlib/Twists.lean
open Polynomial Filter Topology
open scoped Classical

/- Clearing denominators of points on the affine curve.
The lemmas `hom_eq`, `hom_bound`, `rational_squarefree_int`, `squarefree_unique`
and `rad_square_le` (with the defs `hom`, `weight`) are taken from
research/gln-applications/mathlib/Twists.lean (namespace GLNTwists.MO),
Credit: @mjkang-estrella (Codex, gpt-6.3-astra). `height` is inlined as
`max x.num.natAbs x.den`. -/
namespace OMA.GTailArith
open Polynomial Finset

def hom (f : Polynomial ℤ) (x : ℚ) : ℤ :=
  ∑ i ∈ range (f.natDegree + 1), f.coeff i * x.num^i * (x.den:ℤ)^(f.natDegree-i)

def weight (f : Polynomial ℤ) : ℕ :=
  ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs

theorem hom_eq (f : Polynomial ℤ) (x : ℚ) :
    (hom f x : ℚ) = (x.den:ℚ)^f.natDegree * Polynomial.aeval x f := by
  rw [hom, aeval_def, eval₂_eq_sum_range, mul_sum, Int.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, algebraMap_int_eq, Int.coe_castRingHom]
  rw [← Rat.mul_den_eq_num x, mul_pow]
  have he : (x.den:ℚ)^i * (x.den:ℚ)^(f.natDegree-i) = (x.den:ℚ)^f.natDegree := by
    rw [← pow_add, Nat.add_sub_of_le hi']
  calc
    _ = (f.coeff i : ℚ) * x^i * ((x.den:ℚ)^i * (x.den:ℚ)^(f.natDegree-i)) := by ring
    _ = _ := by rw [he]; ring

theorem hom_bound (f : Polynomial ℤ) (x : ℚ) :
    (hom f x).natAbs ≤ weight f * (max x.num.natAbs x.den) ^ f.natDegree := by
  rw [hom, weight, sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (max x.num.natAbs x.den) ^ i * (max x.num.natAbs x.den) ^ (f.natDegree - i) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
        (Nat.pow_le_pow_left (le_max_right _ _) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi']

theorem rational_squarefree_int {z : ℤ} {d : ℕ} (hd : Squarefree d) (t : ℚ)
    (hz : (z:ℚ) = d * t^2 ∨ (z:ℚ) = -(d:ℚ) * t^2) :
    ∃ v : ℕ, z.natAbs = d * v^2 := by
  have he : z.natAbs * t.den^2 = d * t.num.natAbs^2 := by
    rcases hz with he | he
    · have ht : z * (t.den:ℤ)^2 = (d:ℤ) * t.num^2 := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [he, ← Rat.mul_den_eq_num t]
        ring
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs ht
    · have ht : z * (t.den:ℤ)^2 = -(d:ℤ) * t.num^2 := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [he, ← Rat.mul_den_eq_num t]
        ring
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs ht
  have hdvd : t.den^2 ∣ d := by
    apply ((t.reduced.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_left _ _
  have hone := Nat.isUnit_iff.mp (hd t.den (by simpa [pow_two] using hdvd))
  exact ⟨t.num.natAbs, by simpa [hone] using he⟩

theorem squarefree_unique {d e t v : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (ht : t ≠ 0) (hv : v ≠ 0) (h : d*t^2 = e*v^2) : d = e := by
  apply Nat.factorization_inj hd.ne_zero he.ne_zero
  apply Finsupp.ext
  intro p
  have hd' := (Nat.squarefree_iff_factorization_le_one hd.ne_zero).mp hd p
  have he' := (Nat.squarefree_iff_factorization_le_one he.ne_zero).mp he p
  have ha := congrArg (fun n : ℕ => n.factorization p) h
  simp only [Nat.factorization_mul hd.ne_zero (pow_ne_zero _ ht),
    Nat.factorization_mul he.ne_zero (pow_ne_zero _ hv), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at ha
  omega

theorem rad_square_le {z d t : ℕ} (hz : z ≠ 0) (he : z = d * t^2) :
    (∏ p ∈ z.primeFactors, p) ^ 2 ≤ d * z := by
  have hd : d ≠ 0 := fun h => hz (by simp [he,h])
  have ht : t ≠ 0 := fun h => hz (by simp [he,h])
  have hp : z.primeFactors = (d*t).primeFactors := by
    rw [he, Nat.primeFactors_mul hd (pow_ne_zero _ ht), Nat.primeFactors_pow t (by decide),
      Nat.primeFactors_mul hd ht]
  rw [hp]
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hd)
    (Nat.pos_of_ne_zero ht)) (Nat.prod_primeFactors_dvd _)) 2).trans_eq (by rw [he]; ring)

/-! New helpers for `OMA.R_granville_hyperelliptic_twist_count_R1_H2_R1.H2`. -/

theorem signed_of_int {d : ℤ} {z t : ℚ} (h : z = (d:ℚ) * t^2) :
    z = (d.natAbs:ℚ) * t^2 ∨ z = -(d.natAbs:ℚ) * t^2 := by
  rcases Int.natAbs_eq d with h1 | h1
  · left
    have hc : (d:ℚ) = (d.natAbs:ℚ) := by rw [← Int.cast_natCast]; exact congrArg _ h1
    rw [h, hc]
  · right
    have hc : (d:ℚ) = -(d.natAbs:ℚ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg _ h1
    rw [h, hc]

theorem twist_unique {d e : ℤ} {y w : ℚ} (hd : Squarefree d) (he : Squarefree e)
    (he0 : e ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (h : (d:ℚ) * y^2 = (e:ℚ) * w^2) : d = e := by
  have hq : (e:ℚ) = (d:ℚ) * (y/w)^2 := by
    rw [div_pow, ← mul_div_assoc, h, mul_div_assoc, div_self (pow_ne_zero 2 hw), mul_one]
  obtain ⟨v, hv⟩ := rational_squarefree_int (Int.squarefree_natAbs.mpr hd) (y/w)
    (signed_of_int hq)
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact he0 (Int.natAbs_eq_zero.mp (by simpa using hv))
  have habs : e.natAbs = d.natAbs :=
    squarefree_unique (Int.squarefree_natAbs.mpr he) (Int.squarefree_natAbs.mpr hd)
      one_ne_zero hv0 (by rw [hv]; ring)
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h2 | h2
  · exact h2.symm
  · exfalso
    have hd0 : (d:ℚ) ≠ 0 := by
      intro h0
      apply he0
      rw [h2]
      simpa using h0
    rw [h2] at h
    push_cast at h
    have h3 : (d:ℚ) * (y^2 + w^2) = 0 := by linarith
    have h4 := (mul_eq_zero.mp h3).resolve_left hd0
    have h5 : 0 < y^2 + w^2 := by positivity
    linarith

theorem finite_height (N : ℕ) : {x : ℚ | max x.num.natAbs x.den ≤ N}.Finite := by
  refine (((Set.finite_Icc (-(N:ℤ)) N).prod (Set.finite_Icc (0:ℕ) N)).image
    (fun p : ℤ × ℕ => (p.1:ℚ) / p.2)).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq, max_le_iff] at hx
  refine ⟨(x.num, x.den), ⟨?_, ?_⟩, Rat.num_div_den x⟩
  · simp only [Set.mem_Icc]
    omega
  · simp [hx.2]

end OMA.GTailArith

open OMA.GTailArith in
theorem OMA.solution : OMA.R_granville_hyperelliptic_twist_count_R1_H2_R1.H2 := by
  intro g hg f hf
  have hn : f.natDegree ≤ 2*g+2 := by omega
  refine ⟨((weight f:ℝ)+1) * 2^(g+1), by positivity, fun B M hB hM => ?_⟩
  let P : ℤ × ℚ → Prop := fun p => p.1 ≠ 0 ∧ ((|p.1| : ℤ):ℝ) ≤ B ∧ Squarefree p.1 ∧
    (∃ y : ℚ, y ≠ 0 ∧ (p.1:ℚ)*y^2 = aeval p.2 f) ∧
    M ≤ ((max p.2.num.natAbs p.2.den : ℕ):ℝ) ∧
    ((max p.2.num.natAbs p.2.den : ℕ):ℝ) < 2*M
  have hfin : {p | P p}.Finite := by
    obtain ⟨N, hN⟩ := exists_nat_ge (max B (2*M))
    refine ((Set.finite_Icc (-(N:ℤ)) N).prod (finite_height N)).subset ?_
    rintro ⟨d, x⟩ ⟨-, hdB, -, -, -, hx⟩
    have h1 : ((|d|:ℤ):ℝ) ≤ N := hdB.trans ((le_max_left _ _).trans hN)
    have h2 : ((max x.num.natAbs x.den : ℕ):ℝ) ≤ N := hx.le.trans ((le_max_right _ _).trans hN)
    have h1' : |d| ≤ (N:ℤ) := by exact_mod_cast h1
    have h2' : max x.num.natAbs x.den ≤ N := by exact_mod_cast h2
    exact ⟨abs_le.mp h1', h2'⟩
  refine ⟨hfin.toFinset, fun p => hfin.mem_toFinset, ?_, ?_⟩
  · intro p hp q hq hpq
    rw [Set.Finite.coe_toFinset] at hp hq
    obtain ⟨-, -, hds, ⟨y, hy, hyx⟩, -⟩ := hp
    obtain ⟨he0, -, hes, ⟨w, hw, hwx⟩, -⟩ := hq
    exact Prod.ext (twist_unique hds hes he0 hy hw (by rw [hyx, hwx, hpq])) hpq
  · rintro ⟨d, x⟩ hp
    rw [Set.Finite.mem_toFinset] at hp
    obtain ⟨hd0, hdB, hds, ⟨y, hy, hyx⟩, -, hx2M⟩ := hp
    dsimp only at hd0 hdB hds hyx hx2M ⊢
    obtain ⟨z, hzdef⟩ : ∃ z : ℤ, z = (x.den:ℤ)^(2*g+2-f.natDegree) * hom f x := ⟨_, rfl⟩
    have hz : (z:ℚ) = (x.den:ℚ)^(2*g+2) * aeval x f := by
      rw [hzdef]; push_cast
      rw [hom_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
    have hden : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hzq : (z:ℚ) ≠ 0 := by
      rw [hz, ← hyx]
      exact mul_ne_zero (pow_ne_zero _ hden) (mul_ne_zero (by exact_mod_cast hd0) (pow_ne_zero _ hy))
    have hz0 : z ≠ 0 := by exact_mod_cast hzq
    refine ⟨z, hz0, hz, ?_⟩
    have hsq : (z:ℚ) = (d:ℚ) * ((x.den:ℚ)^(g+1) * y)^2 := by rw [hz, ← hyx]; ring
    obtain ⟨v, hv⟩ := rational_squarefree_int (Int.squarefree_natAbs.mpr hds) _ (signed_of_int hsq)
    have hrad := rad_square_le (Int.natAbs_ne_zero.mpr hz0) hv
    have hzb : z.natAbs ≤ weight f * (max x.num.natAbs x.den)^(2*g+2) := by
      rw [hzdef, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      calc _ ≤ (max x.num.natAbs x.den)^(2*g+2-f.natDegree) *
              (weight f * (max x.num.natAbs x.den)^f.natDegree) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_right _ _) _) (hom_bound f x)
        _ = _ := by rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hn]
    have h1 : (((∏ l ∈ z.natAbs.primeFactors, l : ℕ)):ℝ)^2 ≤ (d.natAbs:ℝ) * (z.natAbs:ℝ) := by
      exact_mod_cast hrad
    have h2 : (d.natAbs:ℝ) ≤ B := by rw [Nat.cast_natAbs]; exact hdB
    have h3 : (z.natAbs:ℝ) ≤ (weight f:ℝ) * ((max x.num.natAbs x.den : ℕ):ℝ)^(2*g+2) := by
      exact_mod_cast hzb
    have h4 : (((max x.num.natAbs x.den : ℕ)):ℝ)^(2*g+2) ≤ (2*M)^(2*g+2) :=
      pow_le_pow_left₀ (by positivity) hx2M.le _
    have hW : (weight f:ℝ) ≤ ((weight f:ℝ)+1)^2 := by nlinarith
    have hR : (((∏ l ∈ z.natAbs.primeFactors, l : ℕ)):ℝ)^2 ≤
        (((weight f:ℝ)+1) * 2^(g+1) * Real.sqrt B * M^(g+1))^2 := by
      calc _ ≤ (d.natAbs:ℝ) * (z.natAbs:ℝ) := h1
        _ ≤ B * ((weight f:ℝ) * (2*M)^(2*g+2)) :=
          mul_le_mul h2 (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
            (by positivity) (by linarith)
        _ ≤ B * (((weight f:ℝ)+1)^2 * (2*M)^(2*g+2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW (by positivity)) (by linarith)
        _ = _ := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
          ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hR
