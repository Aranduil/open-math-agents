import OMAStatements.S_mo_324534
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq

-- Problem: Classification of algebras of finite global dimension via determinants of certain
-- 0-1-matrices (MathOverflow 324534)
-- Credit: @yhay81
-- With d = gcd(n, w) > 1 and c(k) = [d ∣ k], the vector x(j) = c(j) - c(j+1) is nonzero and
-- each row sum telescopes: Σ_{t<w} (c(i+t) - c(i+t+1)) = c(i) - c(i+w) = 0 since d ∣ w.

namespace OMA.P324534

open OMA.S_mo_324534

theorem sol :
    ∀ n w : ℕ, 2 ≤ w → w ≤ n → 1 < Nat.gcd n w → (cyclicBand n w).det = 0 := by
  intro n w hw hwn hg
  have hn : 0 < n := by omega
  set d := Nat.gcd n w with hd
  have hdn : d ∣ n := Nat.gcd_dvd_left n w
  have hdw : d ∣ w := Nat.gcd_dvd_right n w
  let c : ℕ → ℤ := fun k => if d ∣ k then 1 else 0
  have hc : ∀ a k : ℕ, c (a % n + k) = c (a + k) := by
    intro a k
    have e : a + k = n * (a / n) + (a % n + k) := by
      have := Nat.div_add_mod a n; omega
    have hiff : d ∣ a % n + k ↔ d ∣ a + k := by
      rw [e]; exact (Nat.dvd_add_right (Dvd.dvd.mul_right hdn _)).symm
    simp only [c, hiff]
  let x : Fin n → ℤ := fun j => c j.val - c (j.val + 1)
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨x, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, hn⟩
    have h1 : ¬ d ∣ 1 := by
      intro h1; have := Nat.le_of_dvd one_pos h1; omega
    simp [x, c, h1] at h0
  · funext i
    have hfil : (Finset.univ.filter fun j : Fin n => ∃ t < w, (i.val + t) % n = j.val) =
        (Finset.range w).image (fun t => (⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
      ext j
      simp [Fin.ext_iff]
    have hinj : Set.InjOn (fun t => (⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n))
        (Finset.range w : Set ℕ) := by
      intro s hs t ht hst
      simp only [Finset.coe_range, Set.mem_Iio] at hs ht
      have h1 : (i.val + s) % n = (i.val + t) % n := congrArg Fin.val hst
      have h2 : s ≡ t [MOD n] := Nat.ModEq.add_left_cancel' i.val h1
      have := Nat.mod_eq_of_lt (lt_of_lt_of_le hs hwn)
      have := Nat.mod_eq_of_lt (lt_of_lt_of_le ht hwn)
      unfold Nat.ModEq at h2
      omega
    have hrow : Matrix.mulVec (cyclicBand n w) x i =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => ∃ t < w, (i.val + t) % n = j.val), x j := by
      simp only [Matrix.mulVec, dotProduct, cyclicBand, Matrix.of_apply, ite_mul, one_mul,
        zero_mul]
      rw [Finset.sum_filter]
    rw [hrow, hfil, Finset.sum_image hinj]
    have hs : ∀ t ∈ Finset.range w,
        x (⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n) = c (i.val + t) - c (i.val + t + 1) := by
      intro t _
      simp only [x]
      have e1 := hc (i.val + t) 0
      have e2 := hc (i.val + t) 1
      simp only [add_zero] at e1
      rw [e1, e2]
    rw [Finset.sum_congr rfl hs]
    have := Finset.sum_range_sub' (fun t => c (i.val + t)) w
    simp only [add_assoc] at this ⊢
    rw [this]
    have hw' : c (i.val + w) = c (i.val + 0) := by
      simp only [c, add_zero]
      have : d ∣ i.val + w ↔ d ∣ i.val := (Nat.dvd_add_left hdw)
      simp [this]
    rw [hw']
    simp

end OMA.P324534

theorem OMA.solution : type_of% @OMA.S_mo_324534.main := OMA.P324534.sol
