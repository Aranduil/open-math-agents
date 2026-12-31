import OMAReductions.R_oeis_a003679_R3

/-!
# A003679: a triangular shift followed by a binary norm

Source: https://oeis.org/A003679
Credit: @retiredrats

For s = x+y+z, A = x-y and B = y-z the exact identity is
  pent x + pent y + pent z = s(s-1)/2 + A²+AB+B².
We seek s congruent to n modulo 3. The norm equation then gives
the sign needed to undo division by 3. The cone 4(A²+AB+B²) ≤ s²
suffices for all three reconstructed indices to be nonnegative.

H1 turns a modular root into a small norm using a square pigeonhole box.
H2 is an interval certificate even with all three indices at least 5.
H3 remains open. For each candidate s it only asks for a square factor
and a root of the third cyclotomic polynomial modulo the cofactor.
-/

namespace OMA.R_oeis_a003679_R3_H3_R2

open OMA.S_oeis_a003679

def H1 : Prop :=
  ∀ d w : ℕ, 0 < d → d ∣ w^2 + w + 1 → ∃ a b : ℤ, a^2 + a*b + b^2 = d

def H2 : Prop :=
  ∀ n : ℕ, 33066 < n → n < 2097152 →
    ∃ x y z : ℕ, 5 ≤ x ∧ 5 ≤ y ∧ 5 ≤ z ∧ n = pent x + pent y + pent z

def H3 : Prop :=
  ∀ n : ℕ, 2097152 ≤ n → ¬ (3^7 ∣ 24*n+3) →
    ∃ s g d w : ℕ, s%3=n%3 ∧ 2*n+s=s^2+2*g^2*d ∧
      4*g^2*d ≤ s^2 ∧ 0 < d ∧ d ∣ w^2+w+1

theorem doublePent (x : ℕ) : 2*(pent x : ℤ) = 3*(x:ℤ)^2-x := by
  by_cases h : x=0
  · subst x; decide
  have hx : 1 ≤ 3*x := by omega
  have hv : 2 ∣ x*(3*x-1) := by
    by_cases q : 2 ∣ x
    · exact dvd_mul_of_dvd_left q _
    · exact dvd_mul_of_dvd_right (by omega : 2 ∣ 3*x-1) _
  have eq : 2*pent x = x*(3*x-1) := Nat.mul_div_cancel' hv
  have eq' : 2*(pent x : ℤ) = (x:ℤ)*((3*x-1:ℕ):ℤ) := by exact_mod_cast eq
  rw [eq', Nat.cast_sub hx]
  push_cast
  ring

theorem orientation (n s a b : ℤ) (hs : s%3=n%3)
    (h : 2*n+s=s^2+2*(a^2+a*b+b^2)) :
    3 ∣ s-a+b ∨ 3 ∣ s+a-b := by
  have hsq : 3 ∣ (s-a+b)*(s+a-b) := by
    have hn : 3 ∣ n-s := by omega
    obtain ⟨j,hj⟩ := hn
    refine ⟨s + 2*j - (a^2+b^2), ?_⟩
    linarith
  exact (by norm_num : Prime (3:ℤ)).dvd_or_dvd hsq

theorem indices (n s a b : ℤ) (hs : 0 ≤ s)
    (h : 2*n+s=s^2+2*(a^2+a*b+b^2))
    (bound : 4*(a^2+a*b+b^2) ≤ s^2) (div : 3 ∣ s-a+b) :
    ∃ x y z : ℕ, n = (pent x:ℤ) + pent y + pent z := by
  obtain ⟨j,hj⟩ := div
  have pos (u : ℤ) (hu : u^2 ≤ 4*(a^2+a*b+b^2)) : 0 ≤ s+u := by
    by_contra! e
    nlinarith only [hs, e, hu, bound, mul_pos (show 0 < -u-s by omega) (show 0 < s-u by omega)]
  have hx : 0 ≤ j+a := by
    have := pos (2*a+b) (by nlinarith only [sq_nonneg b])
    omega
  have hy : 0 ≤ j := by
    have := pos (b-a) (by nlinarith only [sq_nonneg (a+b)])
    omega
  have hz : 0 ≤ j-b := by
    have := pos (-a-2*b) (by nlinarith only [sq_nonneg a])
    omega
  refine ⟨(j+a).toNat, j.toNat, (j-b).toNat, ?_⟩
  have ex := doublePent (j+a).toNat
  have ey := doublePent j.toNat
  have ez := doublePent (j-b).toNat
  rw [Int.toNat_of_nonneg hx] at ex
  rw [Int.toNat_of_nonneg hy] at ey
  rw [Int.toNat_of_nonneg hz] at ez
  rw [show s=3*j+a-b by omega] at h
  linarith only [h,ex,ey,ez]

theorem fromNorm (n s : ℕ) (a b : ℤ) (hs : s%3=n%3)
    (h : 2*(n:ℤ)+s=(s:ℤ)^2+2*(a^2+a*b+b^2))
    (bound : 4*(a^2+a*b+b^2) ≤ (s:ℤ)^2) : n ∉ NotSum3 := by
  have repr : ∃ x y z : ℕ, (n:ℤ) = (pent x:ℤ) + pent y + pent z := by
    rcases orientation n s a b (by omega) h with hd|hd
    · exact indices _ _ _ _ (by omega) h bound hd
    · have e : (-a)^2+(-a)*(-b)+(-b)^2=a^2+a*b+b^2 := by ring
      exact indices _ s (-a) (-b) (by omega) (by rwa [e]) (by rwa [e]) (by omega)
  obtain ⟨x,y,z,e⟩ := repr
  exact fun hn => hn ⟨x,y,z,by exact_mod_cast e⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a003679_R3.H3 := by
  intro h₁ h₂ h₃ n hn ht
  by_cases hb : n < 2097152
  · obtain ⟨x,y,z,_,_,_,e⟩ := h₂ n hn hb
    exact fun hx => hx ⟨x,y,z,e⟩
  obtain ⟨s,g,d,w,hs,e,hb',hd,hw⟩ := h₃ n (by omega) ht
  obtain ⟨a,b,h⟩ := h₁ d w hd hw
  have he : ((g:ℤ)*a)^2 + (g*a)*(g*b) + (g*b)^2 = (g:ℤ)^2*d := by
    linear_combination (g:ℤ)^2 * h
  refine fromNorm n s (g*a) (g*b) hs ?_ ?_
  · rw [he, ← mul_assoc]
    exact_mod_cast e
  · rw [he, ← mul_assoc]
    exact_mod_cast hb'

end OMA.R_oeis_a003679_R3_H3_R2
