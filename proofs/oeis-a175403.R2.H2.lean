import OMAReductions.R_oeis_a175403_R2
import Mathlib.Tactic.Ring

/-
# Four coordinates for a decimal digit product

Credit: @retiredrats
Source: https://oeis.org/A175403
The two bounded coordinates come from 2500 = 2^2 * 5^4.
-/
namespace DecimalProducts

lemma coordinates (L : List ℕ) (digits : ∀ d ∈ L, d ≤ 9) (pos : L.prod ≠ 0) :
    ∃ i j k l : ℕ, L.prod = 2^i*3^j*5^k*7^l := by
  induction L with
  | nil => exact ⟨0,0,0,0,by decide⟩
  | cons d ds ih =>
    rw [List.prod_cons] at pos ⊢
    have hd : d ≤ 9 := digits d (by simp)
    obtain ⟨i,j,k,l,h⟩ := ih (fun c hc => digits c (List.mem_cons_of_mem _ hc))
      (fun z => pos (by rw [z,mul_zero]))
    obtain ⟨u,v,w,t,e⟩ : ∃ u v w t : ℕ, d = 2^u*3^v*5^w*7^t := by
      have pd : d ≠ 0 := fun e => pos (by rw [e,zero_mul])
      interval_cases d
      · contradiction
      · exact ⟨0,0,0,0,rfl⟩
      · exact ⟨1,0,0,0,rfl⟩
      · exact ⟨0,1,0,0,rfl⟩
      · exact ⟨2,0,0,0,rfl⟩
      · exact ⟨0,0,1,0,rfl⟩
      · exact ⟨1,1,0,0,rfl⟩
      · exact ⟨0,0,0,1,rfl⟩
      · exact ⟨3,0,0,0,rfl⟩
      · exact ⟨0,2,0,0,rfl⟩
    refine ⟨u+i,v+j,w+k,t+l,?_⟩
    rw [e,h,pow_add,pow_add,pow_add,pow_add]
    ring

end DecimalProducts

theorem OMA.solution : OMA.R_oeis_a175403_R2.H2 := by
  intro L digits no
  obtain ⟨i,j,k,l,h⟩ := DecimalProducts.coordinates L digits
    (fun z => no (by rw [z];exact dvd_zero _))
  refine ⟨i,j,k,l,h,?_⟩
  by_contra! large
  apply no
  rw [h,show 2^i*3^j*5^k*7^l = 2^i*5^k*(3^j*7^l) by ring]
  exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul
    (pow_dvd_pow 2 large.1) (pow_dvd_pow 5 large.2)) _
