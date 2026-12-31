import OMAReductions.R_oeis_a064224_R2_H1_R1

namespace OddProduct

private theorem no_gap_square {q z v : ℤ} (hq : 1 ≤ q) (hz : 0 ≤ z)
    (lo : (q-1)^2 < v) (hi : v < q^2) : z^2 ≠ v := by
  intro he
  rcases le_or_gt q z with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ z+q by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ q-1-z by omega) (show 0 ≤ q-1+z by omega)]

private theorem small : ∀ y : Fin 17, 1 < y.val → ∀ k ∈ ([5,7,9] : List ℕ),
    let v := 4*(∏ i ∈ Finset.range k, (y.val+i))+1
    (Nat.sqrt v)^2 ≠ v := by decide +kernel

set_option maxHeartbeats 1400000 in
/-- At each of lengths 5, 7 and 9 a square midpoint is impossible at any start y>1. -/
theorem square_centers (k x y s : ℕ) (hk : k=5 ∨ k=7 ∨ k=9) (hy : 1 < y)
    (hmid : y+k/2=s^2) : x*(x+1) ≠ ∏ i ∈ Finset.range k, (y+i) := by
  intro he
  have hz : (2*x+1)^2=4*(∏ i ∈ Finset.range k, (y+i))+1 := by linear_combination 4*he
  by_cases hs : s < 5
  · have hys : y < 17 := by
      have := Nat.pow_le_pow_left (show s ≤ 4 by omega) 2
      omega
    have hbad := small ⟨y,hys⟩ hy k (by rcases hk with rfl|rfl|rfl <;> simp)
    change (Nat.sqrt (4*(∏ i ∈ Finset.range k, (y+i))+1))^2 ≠ _ at hbad
    rw [←hz,Nat.sqrt_eq'] at hbad
    exact hbad rfl
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 5 ≤ s by omega)
  let t : ℤ := (a:ℤ)+5
  have ht : (s:ℤ)=t := by dsimp [t]; omega
  have ha0 : 0 ≤ (a:ℤ) := by positivity
  have hdisc : (2*(x:ℤ)+1)^2=4*(∏ i ∈ Finset.range k, ((y:ℤ)+i))+1 := by exact_mod_cast hz
  have hm : (y:ℤ)+(k/2:ℕ)=t^2 := by rw [←ht]; exact_mod_cast hmid
  have finish (q : ℤ) (hq : 1 ≤ q) (lo : (q-1)^2 < 4*(∏ i ∈ Finset.range k, ((y:ℤ)+i))+1)
      (hi : 4*(∏ i ∈ Finset.range k, ((y:ℤ)+i))+1 < q^2) : False :=
    no_gap_square hq (by positivity) lo hi hdisc
  rcases hk with rfl|rfl|rfl
  · norm_num at hm
    have ey : (y:ℤ)=t^2-2 := by omega
    apply finish (2*t^5-5*t) <;> simp only [ey, Finset.prod_range_succ, Finset.prod_range_zero,t] <;> push_cast <;> first | (apply sub_nonneg.mp; ring_nf; positivity) | (apply sub_pos.mp; ring_nf; positivity)
  · norm_num at hm
    have ey : (y:ℤ)=t^2-3 := by omega
    apply finish (2*t^7-14*t^3) <;> simp only [ey, Finset.prod_range_succ, Finset.prod_range_zero,t] <;> push_cast <;> first | (apply sub_nonneg.mp; ring_nf; positivity) | (apply sub_pos.mp; ring_nf; positivity)
  · norm_num at hm
    have ey : (y:ℤ)=t^2-4 := by omega
    apply finish (2*t^9-30*t^5+48*t) <;> simp only [ey, Finset.prod_range_succ, Finset.prod_range_zero,t] <;> push_cast <;> first | (apply sub_nonneg.mp; ring_nf; positivity) | (apply sub_pos.mp; ring_nf; positivity)
end OddProduct

theorem OMA.solution : OMA.R_oeis_a064224_R2_H1_R1.H1 := OddProduct.square_centers
