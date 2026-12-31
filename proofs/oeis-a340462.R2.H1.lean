import OMAReductions.R_oeis_a340462_R2

namespace TriangularPrimitive

/-- The half-sum w of the discriminant roots cannot be within two of 2s.
A defect of zero or one contradicts primitivity; two fails modulo eight. -/
private theorem defect {s h w t : ℤ} (hh : 0 < h) (hs : h < s)
    (co : IsCoprime s h) (ht : 0 < t) (hw : s < w)
    (circle : w^2+t^2 = 4*s^2+1) (prod : w*t = 2*h^2) : 3 ≤ 2*s-w := by
  have hlow : 0 ≤ 2*s-w := by
    by_contra! e
    have grow := sq_le_sq' (by omega : -w ≤ 2*s+1) (by omega : 2*s+1 ≤ w)
    nlinarith only [grow,circle,sq_nonneg t,hh,hs]
  by_contra! small
  have cases : w = 2*s ∨ w = 2*s-1 ∨ w = 2*s-2 := by omega
  rcases cases with e|e|e
  · rw [e] at circle prod
    have ht1 : t = 1 := by
      by_contra ne
      have big := sq_le_sq' (by omega : -t ≤ 2) (by omega : 2 ≤ t)
      nlinarith only [circle,big]
    rw [ht1] at prod
    have he : s = h*h := by linarith only [prod]
    have hu := co.isUnit_of_dvd' (show h ∣ s from ⟨h,he⟩) (dvd_refl h)
    rcases Int.isUnit_iff.mp hu with h1|h1 <;> rw [h1] at he <;> omega
  · rw [e] at circle prod
    let j := t/2
    have par : t = 2*j ∨ t = 2*j+1 := by dsimp [j]; omega
    rcases par with even|odd
    · rw [even] at circle prod
      have sq : s = j*j := by linarith only [circle]
      have dj : j ∣ h^2 := ⟨2*s-1,by linarith only [prod]⟩
      have cp : IsCoprime s (h^2) := by simpa [pow_two] using co.mul_right co
      have hu := cp.isUnit_of_dvd' (show j ∣ s from ⟨j,sq⟩) dj
      rcases Int.isUnit_iff.mp hu with h1|h1 <;> rw [h1] at sq <;> omega
    · rw [odd] at circle
      have bad : 4*(s-j^2-j) = 1 := by linarith only [circle]
      omega
  · rw [e] at circle
    have eqn : t^2 = 8*s-3 := by linarith only [circle]
    have mod8 := congrArg (fun a : ℤ => (a : ZMod 8)) eqn
    push_cast at mod8
    have check : ∀ k : ZMod 8, k^2 ≠ 5 := by decide
    rw [show (8 : ZMod 8) = 0 by decide, zero_mul] at mod8
    exact check t (mod8.trans (by decide))

theorem band : OMA.R_oeis_a340462_R2.H1 := by
  intro s h w t hh hs co ht hw hcross circle prod
  let d := 2*s-w
  have hd : 3 ≤ d := defect hh hs co ht hw circle prod
  have hdt : d < t := by dsimp [d]; omega
  have sq := sq_lt_sq' (by omega : -t < d) hdt
  have id : 4*s*d = t^2+d^2-1 := by dsimp [d]; linarith only [circle]
  have upper : 6*s < t^2 := by
    nlinarith only [sq,id,mul_nonneg (show 0 ≤ s by omega) (show 0 ≤ d-3 by omega)]
  have ts : t*s < 2*h^2 := by nlinarith only [prod,mul_pos ht (sub_pos.mpr hw)]
  have squares := sq_lt_sq' (by nlinarith only [mul_pos ht (show 0<s by omega),sq_nonneg h] :
    -(2*h^2) < t*s) ts
  nlinarith only [squares,mul_lt_mul_of_pos_right upper (sq_pos_of_pos (show 0<s by omega))]

end TriangularPrimitive

theorem OMA.solution : OMA.R_oeis_a340462_R2.H1 := TriangularPrimitive.band
