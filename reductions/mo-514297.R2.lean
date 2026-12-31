import OMAStatements.S_mo_514297
import Mathlib

-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/514297

/- A reversible search on the projective parameter plane.
One square test and two square-residue tests suffice. All conditions
are homogeneous under simultaneous integer rescaling by a nonzero factor
at the level of existence of the tested roots. Smaller triples suffice
when enumerating rational directions.
The modular lemma is proved below so it is available independently. -/

namespace OMA.R_mo_514297_R2

/-
Project X² + 3 D² = Z² + T² from (1,1,-2,0), with direction (a,0,b,c).
Retain both signs, since only the squares of the four forms are used.
The inverse direction for any original point is
(a,b,c) = (x²-y², z²+2y², t²).
-/
def H1 : Prop :=
  ∃ a b c : ℤ,
    let D := (c^2+b^2-a^2).natAbs
    let X := (c^2+b^2+a^2+4*a*b).natAbs
    let Z := (2*(a^2+b^2+a*b-c^2)).natAbs
    let T := (2*c*(a+2*b)).natAbs
    let M := D*X*Z*T
    0 < M ∧ IsSquare M ∧
      (∃ r : ℕ, r^2 ≡ D*X [MOD M]) ∧ (∃ s : ℕ, s^2 ≡ D*Z [MOD M])

/- The modulus being a square is essential, as seen with d = m = 2. -/
def H2 : Prop :=
  ∀ m d r : ℕ, IsSquare m → d ∣ m → r^2 ≡ d [MOD m] → IsSquare d

lemma cone (a b c : ℤ) :
    (c^2+b^2+a^2+4*a*b).natAbs^2 + 3*(c^2+b^2-a^2).natAbs^2 =
    (2*(a^2+b^2+a*b-c^2)).natAbs^2 + (2*c*(a+2*b)).natAbs^2 := by
  zify
  simp only [sq_abs]
  ring

lemma liftPoint (D X Z T : ℕ) (he : X^2 + 3*D^2 = Z^2 + T^2)
    (hp : 0 < D*X*Z*T) (hm : IsSquare (D*X*Z*T))
    (hx : IsSquare (D*X)) (hz : IsSquare (D*Z)) :
    ∃ x y z t : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < t ∧
      x^4 + 3*y^4 = z^4 + t^4 := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hz
  obtain ⟨w, hw⟩ := hm
  have hD : 0 < D := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hp))
  have hX := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hp))
  have hZ := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hp)
  have hU : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ Nat.mul_pos hD hX : 0 < u*u)
  have hV : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ Nat.mul_pos hD hZ : 0 < v*v)
  have hW : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ hp : 0 < w*w)
  refine ⟨u*(u*v), D*(u*v), v*(u*v), D*w, by positivity, by positivity,
    by positivity, by positivity, ?_⟩
  have ht : (D*w)^2 = (D*T)*(u*v)^2 := by
    rw [mul_pow D w, mul_pow u v, pow_two w, pow_two u, pow_two v, ← hw, ← hu, ← hv]
    ring
  have hs := congrArg (fun n : ℕ => D^2*(u*v)^4*n) he
  calc
    _ = D^2*(u*v)^4*(X^2+3*D^2) := by
      rw [mul_pow u (u*v), show u^4 = (D*X)^2 by rw [hu]; ring]
      ring
    _ = D^2*(u*v)^4*(Z^2+T^2) := hs
    _ = _ := by
      rw [mul_pow v (u*v), show v^4 = (D*Z)^2 by rw [hv]; ring,
        show (D*w)^4 = ((D*T)*(u*v)^2)^2 by rw [← ht]; ring]
      ring


/- Project back from any solution. The sign of the Z coordinate
of the base point ensures the scale is strictly positive. -/
lemma project (x y z t : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t)
    (he : x^4 + 3*y^4 = z^4 + t^4) : H1 := by
  let a : ℤ := (x:ℤ)^2 - (y:ℤ)^2
  let b : ℤ := (z:ℤ)^2 + 2*(y:ℤ)^2
  let c : ℤ := (t:ℤ)^2
  let L : ℕ := 2*(x^2 + 2*z^2 + 3*y^2)
  have hL : 0 < L := by unfold L; positivity
  have hi : (x:ℤ)^4 + 3*(y:ℤ)^4 = (z:ℤ)^4 + (t:ℤ)^4 := by exact_mod_cast he
  have hd : c^2+b^2-a^2 = ((L*y^2:ℕ):ℤ) := by
    unfold a b c L
    push_cast
    linear_combination -hi
  have hf : c^2+b^2+a^2+4*a*b = ((L*x^2:ℕ):ℤ) := by
    unfold a b c L
    push_cast
    linear_combination -hi
  have hg : 2*(a^2+b^2+a*b-c^2) = ((L*z^2:ℕ):ℤ) := by
    unfold a b c L
    push_cast
    linear_combination 2*hi
  have hk : 2*c*(a+2*b) = ((L*t^2:ℕ):ℤ) := by
    unfold a b c L
    push_cast
    ring
  refine ⟨a, b, c, ?_⟩
  dsimp only
  rw [hd, hf, hg, hk]
  simp only [Int.natAbs_natCast]
  refine ⟨by positivity, ⟨L^2*x*y*z*t, by ring⟩, ⟨L*y*x, ?_⟩, ⟨L*y*z, ?_⟩⟩
  · rw [show (L*y*x)^2 = L*y^2*(L*x^2) by ring]
  · rw [show (L*y*z)^2 = L*y^2*(L*z^2) by ring]

lemma squareDivisor : H2 := by
  rintro _ d r ⟨w, rfl⟩ hd hr
  have hg := hr.gcd_eq
  rw [Nat.gcd_eq_left hd, ← pow_two w] at hg
  obtain ⟨a,b,hab,ha,hb⟩ := Nat.exists_coprime r w
  refine ⟨r.gcd w, ?_⟩
  calc
    d = Nat.gcd (r^2) (w^2) := hg.symm
    _ = Nat.gcd ((a*(r.gcd w))^2) ((b*(r.gcd w))^2) :=
      congrArg₂ Nat.gcd (congrArg (· ^ 2) ha) (congrArg (· ^ 2) hb)
    _ = _ := by rw [mul_pow, mul_pow, Nat.gcd_mul_right, (hab.pow 2 2).gcd_eq_one, one_mul, pow_two]

theorem main : H1 → H2 → type_of% @OMA.S_mo_514297.main := by
  rintro ⟨a,b,c,h⟩ h2
  dsimp only at h
  obtain ⟨hp, hm, ⟨r,hr⟩, ⟨s,hs⟩⟩ := h
  exact liftPoint _ _ _ _ (cone a b c) hp hm
    (h2 _ _ r hm (by exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hr)
    (h2 _ _ s hm (by apply dvd_mul_of_dvd_left; rw [mul_right_comm]; exact dvd_mul_right _ _) hs)

end OMA.R_mo_514297_R2
