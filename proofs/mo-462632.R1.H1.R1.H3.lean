import OMAReductions.R_mo_462632_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

namespace TwistLocalLifts

/-- The correction term for an odd square root uses one less power
of two than the modulus. -/
private theorem rootTwo (a : ℤ) (ha : a%8 = 1) (m : ℕ) :
    ∃ x : ℤ, (2:ℤ)^m ∣ a-x^2 := by
  have step : ∀ k : ℕ, ∃ x y : ℤ, x = 1+2*y ∧ (2:ℤ)^(k+3) ∣ a-x^2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨1,0,by norm_num,?_⟩
      norm_num
      omega
    | succ k ih =>
      obtain ⟨x,y,hx,z,hz⟩ := ih
      refine ⟨x + 2^(k+2)*z, y+2^(k+1)*z,?_, -y*z-2^k*z^2,?_⟩
      · rw [hx]; ring
      · rw [hx] at hz ⊢
        linear_combination hz
  obtain ⟨x,_,_,hx⟩ := step m
  exact ⟨x,dvd_trans (pow_dvd_pow _ (show m ≤ m+3 by omega)) hx⟩

private theorem rootThree (a : ℤ) (ha : a%3 = 1) (m : ℕ) :
    ∃ x : ℤ, (3:ℤ)^m ∣ a-x^2 := by
  have step : ∀ k : ℕ, ∃ x y : ℤ, x = 1+3*y ∧ (3:ℤ)^(k+1) ∣ a-x^2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨1,0,by norm_num,?_⟩
      norm_num
      omega
    | succ k ih =>
      obtain ⟨x,y,hx,z,hz⟩ := ih
      refine ⟨x + 2*3^(k+1)*z, y+2*3^k*z,?_, -(1+4*y)*z-4*3^k*z^2,?_⟩
      · rw [hx]; ring
      · rw [hx] at hz ⊢
        linear_combination hz
  obtain ⟨x,_,_,hx⟩ := step m
  exact ⟨x,dvd_trans (pow_dvd_pow _ (show m ≤ m+1 by omega)) hx⟩

/-- In the split case use the point at infinity and the three points
of order two. -/
private theorem split (p : ℕ) (a b c q : ℤ) (m : ℕ)
    (hq : q = 2 ∨ q = 3) (hr : ∃ r : ℤ, q^m ∣ (p : ℤ)-r^2)
    (h : (a,b,c) ∈ ({(1,1,1),(-1,-3,3),(3,1,3),(-3,-3,1)} : Finset (ℤ × ℤ × ℤ))) :
    ∃ s t w n : ℤ, (n%q ≠ 0 ∨ (b*t^2)%q ≠ 0) ∧
        b*t^2 - a*s^2 ≡ 9*(p:ℤ)*n^2 [ZMOD q^m] ∧
        c*w^2 - b*t^2 ≡ 3*(p:ℤ)*n^2 [ZMOD q^m] := by
  obtain ⟨r,z,hz⟩ := hr
  have h1 : 1%q ≠ 0 := by rcases hq with rfl|rfl <;> decide
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨1,1,1,0,Or.inr (by simpa using h1),by simp,by simp⟩
  · refine ⟨3*r,0,r,1,Or.inl h1,Int.modEq_iff_dvd.mpr ⟨9*z,?_⟩,
      Int.modEq_iff_dvd.mpr ⟨3*z,?_⟩⟩
    · linear_combination 9*hz
    · linear_combination 3*hz
  · refine ⟨0,3*r,2*r,1,Or.inl h1,Int.modEq_iff_dvd.mpr ⟨9*z,?_⟩,
      Int.modEq_iff_dvd.mpr ⟨3*z,?_⟩⟩
    · linear_combination 9*hz
    · linear_combination 3*hz
  · refine ⟨2*r,r,0,1,Or.inl h1,Int.modEq_iff_dvd.mpr ⟨9*z,?_⟩,
      Int.modEq_iff_dvd.mpr ⟨3*z,?_⟩⟩
    · linear_combination 9*hz
    · linear_combination 3*hz

theorem lift : OMA.R_mo_462632_R1_H1_R1.H3 := by
  intro p h6 a b c h q hq m
  by_cases case1 : p%8 = 1
  · rw [if_pos case1] at h
    refine split p a b c q m hq ?_ h
    rcases hq with rfl|rfl
    · exact rootTwo p (by omega) m
    · exact rootThree p (by omega) m
  rw [if_neg case1] at h
  rcases hq with rfl|rfl
  · by_cases case5 : p%8 = 5
    · rw [if_pos case5] at h
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact ⟨1,1,1,0,Or.inr (by decide),by simp,by simp⟩
      obtain ⟨s,x,hx⟩ := rootTwo (12+9*(p:ℤ)) (by omega) m
      obtain ⟨w,y,hy⟩ := rootTwo ((p:ℤ)-4) (by omega) m
      refine ⟨s,2,w,1,Or.inl (by decide),Int.modEq_iff_dvd.mpr ⟨x,?_⟩,
        Int.modEq_iff_dvd.mpr ⟨3*y,?_⟩⟩
      · linear_combination hx
      · linear_combination 3*hy
    rw [if_neg case5] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨1,1,1,0,Or.inr (by decide),by simp,by simp⟩
    obtain ⟨t,h1,h2⟩ : ∃ t : ℤ, (3*(p:ℤ)+t^2)%8=1 ∧ (3*(p:ℤ)-3*t^2)%8=1 := by
      by_cases case3 : p%8 = 3
      · exact ⟨0,by norm_num;omega,by norm_num;omega⟩
      · exact ⟨2,by norm_num;omega,by norm_num;omega⟩
    obtain ⟨s,x,hx⟩ := rootTwo (3*(p:ℤ)+t^2) h1 m
    obtain ⟨w,y,hy⟩ := rootTwo (3*(p:ℤ)-3*t^2) h2 m
    refine ⟨s,t,w,1,Or.inl (by decide),Int.modEq_iff_dvd.mpr ⟨3*x,?_⟩,
      Int.modEq_iff_dvd.mpr ⟨y,?_⟩⟩
    · linear_combination 3*hx
    · linear_combination hy
  · refine split p a b c 3 m (Or.inr rfl) (rootThree p (by omega) m) ?_
    split at h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢ <;> tauto

end TwistLocalLifts

theorem OMA.solution : OMA.R_mo_462632_R1_H1_R1.H3 := TwistLocalLifts.lift
