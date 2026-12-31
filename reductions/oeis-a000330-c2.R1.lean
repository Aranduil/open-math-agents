import OMAStatements.S_oeis_a000330_c2

/-!
# A000330, square case: from local points to a split quadratic

Source: https://oeis.org/A000330
Credit: @retiredrats

Write P for the square pyramid polynomial. The identity
  P(a) + P(b) + P(c) = P(s) - u v w
for s = a+b+c+1, u = b+c+1, v = c+a+1, w = a+b+1 has an integral inverse.
Here u+v+w = 2s+1. Thus, after extracting a divisor u, one need only
test a discriminant for a square. Its parity takes care of itself.

H1 gives local points even on the binary slice. H2 handles a finite initial
interval. H3 asks for local-to-global on the remaining positive targets in
the factor coordinates. It is the open part. The elementary shifted-square
families are removed unconditionally.
-/

namespace OMA.R_oeis_a000330_c2_R1

open OMA.S_oeis_a000330_c2

def H1 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ z : ℤ, ∃ a b : ℤ,
    squarePyramidal a + squarePyramidal b ≡ z [ZMOD (m : ℤ)]

def H2 : Prop :=
  ∀ z : ℤ, 0 ≤ z → z ≤ 127 → ∃ a b c : ℤ,
    z = squarePyramidal a + squarePyramidal b + squarePyramidal c

def H3 : Prop :=
  ∀ z : ℤ, 127 < z →
    (∀ t k : ℤ, z ≠ squarePyramidal t + k ^ 2 ∧ z ≠ squarePyramidal t - k ^ 2) →
    (∀ m : ℕ, 0 < m → ∃ s u v w : ℤ, u + v + w = 2*s + 1 ∧
      squarePyramidal s - u*v*w ≡ z [ZMOD (m : ℤ)]) →
    ∃ s u q d : ℤ, squarePyramidal s - z = u*q ∧ (2*s + 1 - u)^2 - 4*q = d^2

theorem six (x : ℤ) : 6 * squarePyramidal x = x * (x+1) * (2*x+1) := by
  apply Int.mul_ediv_cancel'
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
  push_cast
  generalize (x : ZMod 6) = y
  exact (by decide : ∀ y : ZMod 6, y * (y + 1) * (2 * y + 1) = 0) y

theorem reflectP (x : ℤ) : squarePyramidal (-x-1) = -squarePyramidal x := by
  linarith only [six (-x-1), six x]

theorem squares (x : ℤ) : squarePyramidal x + squarePyramidal (-x) = x^2 := by
  linarith only [six x, six (-x)]

theorem factorIdentity (a b c : ℤ) :
    squarePyramidal (a+b+c+1) - (b+c+1)*(c+a+1)*(a+b+1) =
      squarePyramidal a + squarePyramidal b + squarePyramidal c := by
  linarith only [six a, six b, six c, six (a+b+c+1)]

theorem splitQuadratic (t q d : ℤ) (h : t^2 - 4*q = d^2) :
    ∃ v w : ℤ, v+w=t ∧ v*w=q := by
  have hpar : 2 ∣ t + d := by
    have hsq : 2 ∣ (t+d)^2 := ⟨d^2 + 2*q + t*d, by linarith⟩
    exact (by norm_num : Prime (2 : ℤ)).dvd_of_dvd_pow hsq
  obtain ⟨v, hv⟩ := hpar
  refine ⟨v, t-v, by ring, ?_⟩
  have hd : d = 2*v-t := by omega
  rw [hd] at h
  linarith

theorem positive (h₁ : H1) (h₂ : H2) (h₃ : H3) (z : ℤ) (hz : 0 ≤ z) :
    ∃ a b c : ℤ, z = squarePyramidal a + squarePyramidal b + squarePyramidal c := by
  by_cases h : z ≤ 127
  · exact h₂ z hz h
  by_cases he : ∀ t k : ℤ, z ≠ squarePyramidal t + k^2 ∧ z ≠ squarePyramidal t - k^2
  · have hl : ∀ m : ℕ, 0 < m → ∃ s u v w : ℤ, u + v + w = 2*s + 1 ∧
        squarePyramidal s - u*v*w ≡ z [ZMOD (m : ℤ)] := by
      intro m hm
      obtain ⟨a,b,hab⟩ := h₁ m hm z
      refine ⟨a+b+0+1, b+0+1, 0+a+1, a+b+1, by ring, ?_⟩
      rw [factorIdentity, show squarePyramidal 0 = 0 by decide, add_zero]
      exact hab
    obtain ⟨s,u,q,d,hq,hd⟩ := h₃ z (by omega) he hl
    obtain ⟨v,w,hs,hvw⟩ := splitQuadratic _ _ _ hd
    refine ⟨s-u, s-v, s-w, ?_⟩
    rw [← factorIdentity, show s-u+(s-v)+(s-w)+1=s by omega,
      show s-v+(s-w)+1=u by omega, show s-w+(s-u)+1=v by omega,
      show s-u+(s-v)+1=w by omega, mul_assoc, hvw]
    omega
  · push Not at he
    obtain ⟨t,k,hk⟩ := he
    by_cases hp : z = squarePyramidal t + k^2
    · exact ⟨t,k,-k, by linarith only [hp, squares k]⟩
    · exact ⟨t,-k-1,-(-k)-1, by rw [reflectP, reflectP]; linarith only [hk hp, squares k]⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a000330_c2.main := by
  intro h₁ h₂ h₃ z
  by_cases hz : 0 ≤ z
  · exact positive h₁ h₂ h₃ z hz
  obtain ⟨a,b,c,h⟩ := positive h₁ h₂ h₃ (-z) (by omega)
  exact ⟨-a-1,-b-1,-c-1, by rw [reflectP, reflectP, reflectP]; omega⟩

end OMA.R_oeis_a000330_c2_R1
