import OMAReductions.R_oeis_a254573_R1

-- Reduction oeis-a254573.R1.H1.R1 of step oeis-a254573.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a254573_R1_H1_R1

open OMA.S_oeis_a254573

/- Find one odd value of the binary norm in the indicated interval.
The level has bounded 2-part and squarefree odd part. -/
def H1 : Prop := ∀ N : ℕ, 20824 < N → N%3 = 1 → ¬ 1024 ∣ N →
    (∀ p : ℕ, p.Prime → 3 < p → ¬ p^2 ∣ N) →
    ∃ a : ℕ, N < 18*a^2 ∧ 9*a^2 < N ∧ (N-9*a^2)%2 = 1 ∧
      ∃ b c : ℕ, 0 < c ∧ b^2 + 3*c^2 = N-9*a^2

/- Fourteen fixed multipliers of a prime square. Either large coordinate suffices. -/
def H2 : Prop := ∀ D ∈ ({1, 4, 7, 13, 19, 31, 34, 37, 46, 52, 70, 91, 139, 439} : Finset ℕ),
    ∀ p : ℕ, p.Prime → 3 < p → 20824 < p^2*D →
    ∃ a b c : ℕ, 0 < a ∧ 0 < c ∧ 9*a^2 + b^2 + 3*c^2 = p^2*D ∧
      (((a+c)%2 = 1 ∧ 5*(p^2*D) < 24*c^2) ∨
       ((b+c)%2 = 1 ∧ p^2*D < 18*a^2))

lemma coordinate_bounds {n x y z : ℕ}
    (e : x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = n) :
    x ≤ n ∧ y ≤ n ∧ z ≤ n := by
  have hx : x ≤ x*(x+1) := by nlinarith
  have hy : 2*y ≤ y*(3*y+1) := by nlinarith [Nat.le_mul_self y]
  have hz : 2*z ≤ z*(3*z-1) := by
    cases z with
    | zero => simp
    | succ z =>
      rw [show 3 * (z+1) - 1 = 3*z + 2 by omega]
      nlinarith
  omega

lemma two_triples (n x y z r s t : ℕ)
    (e : x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = n)
    (f : r*(r+1) + s*(3*s+1)/2 + t*(3*t-1)/2 = n)
    (d : (x,y,z) ≠ (r,s,t) ∨ n ∈ ({0, 1, 4, 6, 10, 11, 23} : Finset ℕ)) :
    0 < a n ∧ (a n = 1 → n ∈ ({0, 1, 4, 6, 10, 11, 23} : Finset ℕ)) := by
  let S := ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun u =>
    u.1 * (u.1 + 1) + u.2.1 * (3 * u.2.1 + 1) / 2 + u.2.2 * (3 * u.2.2 - 1) / 2 = n)
  have mem (i j k : ℕ) (h : i*(i+1) + j*(3*j+1)/2 + k*(3*k-1)/2 = n) :
      (i,j,k) ∈ S := by
    obtain ⟨hi,hj,hk⟩ := coordinate_bounds h
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩,h⟩
  refine ⟨Finset.card_pos.mpr ⟨(x,y,z), mem x y z e⟩, ?_⟩
  intro h
  rcases d with hd | hd
  · have hlarge : 1 < S.card := Finset.one_lt_card.mpr
      ⟨(x,y,z), mem x y z e, (r,s,t), mem r s t f, hd⟩
    change S.card = 1 at h
    omega
  · exact hd

/- Use w = 2x+1, t = y+z and v = 3(y-z)+1.
The equation becomes 3w²+9t²+v² = 4(3n+1). We can recover
nonnegative y and positive z whenever |v| < 3|t| and the two
congruence conditions in split_pair hold. -/
lemma signed_sq {u v : ℤ} (h : u = v ∨ u = -v) : u^2 = v^2 := by
  rcases h with h | h
  · rw [h]
  · rw [h]; ring

lemma split_pair (t v : ℤ) (hb : v^2 < 9*t^2) (hv : v%3 ≠ 0)
    (hp : (t+v)%2 = 1) :
    ∃ y z : ℕ, 0 < z ∧ ((y : ℤ) + z)^2 = t^2 ∧ (3*((y : ℤ) - z) + 1)^2 = v^2 := by
  let u := |t|
  let r := if v%3 = 1 then v else -v
  have hu : u = t ∨ u = -t := abs_choice t
  have hr : r = v ∨ r = -v := by unfold r; split <;> simp
  have hpos : 0 ≤ u := abs_nonneg _
  have ht := signed_sq hu
  have hs := signed_sq hr
  have hl : -(3*u) < r := by nlinarith
  have hh : r < 3*u := by nlinarith
  have hm : r%3 = 1 := by unfold r; split <;> omega
  have ho : (u+r)%2 = 1 := by omega
  let y := ((3*u+r-1)/6).toNat
  let z := ((3*u-r+1)/6).toNat
  have hy : 6*(y:ℤ) = 3*u+r-1 := by unfold y; omega
  have hz : 6*(z:ℤ) = 3*u-r+1 := by unfold z; omega
  refine ⟨y,z,by omega,?_,?_⟩
  · rw [show (y:ℤ)+z = u by omega,ht]
  · rw [show 3*((y:ℤ)-z)+1 = r by omega,hs]

lemma even_form (k : ℕ) : (3*k^2)%2 = k%2 := by
  rw [pow_two, Nat.mul_mod, Nat.mul_mod k k]
  have h := Nat.mod_lt k (by decide : 0 < 2)
  rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with h0 | h1
  · rw [h0]
  · rw [h1]

lemma norm_eq (x y z : ℕ) :
    3*(2*(x:ℤ)+1)^2 + 9*((y:ℤ)+z)^2 + (3*((y:ℤ)-z)+1)^2 =
      12*((x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 : ℕ):ℤ) + 4 := by
  have ey : 2*(y*(3*y+1)/2) = 3*y^2 + y := by
    have e : y*(3*y+1) = 3*y^2+y := by ring
    have := even_form y
    omega
  have ez : 2*(z*(3*z-1)/2) + z = 3*z^2 := by
    have e : z*(3*z-1)+z = 3*z^2 := by
      cases z with
      | zero => simp
      | succ k => rw [show 3 * (k+1) - 1 = 3*k+2 by omega]; ring
    have := even_form z
    omega
  have ey' : 2*((y*(3*y+1)/2:ℕ):ℤ) = 3*(y:ℤ)^2+y := by exact_mod_cast ey
  have ez' : 2*((z*(3*z-1)/2:ℕ):ℤ)+z = 3*(z:ℤ)^2 := by exact_mod_cast ez
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  linarith only [ey',ez']

lemma decode (n : ℕ) (w t v : ℤ) (hw : w%2 = 1)
    (hp : (t+v)%2 = 1) (hv : v%3 ≠ 0) (hb : v^2 < 9*t^2)
    (he : 3*w^2 + 9*t^2 + v^2 = 12*(n:ℤ) + 4) :
    ∃ x y z : ℕ, 0 < z ∧ (2*(x:ℤ)+1)^2 = w^2 ∧
      x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = n := by
  obtain ⟨y,z,hz,h1,h2⟩ := split_pair t v hb hv hp
  let x := (w.natAbs-1)/2
  have hx : (2*(x:ℤ)+1)^2 = w^2 := signed_sq (by unfold x; omega)
  refine ⟨x,y,z,hz,hx,?_⟩
  rw [← hx, ← h1, ← h2, norm_eq] at he
  omega

lemma two_rows (n : ℕ) (w t v W T V : ℤ)
    (h1 : w%2 = 1) (h2 : (t+v)%2 = 1) (h3 : v%3 ≠ 0) (h4 : v^2 < 9*t^2)
    (h5 : 3*w^2 + 9*t^2 + v^2 = 12*(n:ℤ)+4)
    (k1 : W%2 = 1) (k2 : (T+V)%2 = 1) (k3 : V%3 ≠ 0) (k4 : V^2 < 9*T^2)
    (k5 : 3*W^2 + 9*T^2 + V^2 = 12*(n:ℤ)+4) (hne : w^2 ≠ W^2) :
    ∃ x y z r s t : ℕ, x ≠ r ∧ 0 < z ∧ 0 < t ∧
      x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = n ∧
      r*(r+1) + s*(3*s+1)/2 + t*(3*t-1)/2 = n := by
  obtain ⟨x,y,z,hz,hx,e⟩ := decode n w t v h1 h2 h3 h4 h5
  obtain ⟨r,s,t',ht,hr,f⟩ := decode n W T V k1 k2 k3 k4 k5
  refine ⟨x,y,z,r,s,t',?_,hz,ht,e,f⟩
  intro eq
  rw [eq] at hx
  exact hne (hx.symm.trans hr)

/- Start at level 3n+1. The two signs of the first rotation give
first coordinates from |3a ± c|. In the second use |b ± c|.
The sector bound in each case suffices for both signs. -/
lemma rotate (n : ℕ) (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : 9*a^2 + b^2 + 3*c^2 = 3*(n:ℤ)+1)
    (hor : ((a+c)%2 = 1 ∧ 4*b^2 < 9*(a-c)^2) ∨
           ((b+c)%2 = 1 ∧ (b+3*c)^2 < 36*a^2)) :
    ∃ x y z r s t : ℕ, x ≠ r ∧ 0 < z ∧ 0 < t ∧
      x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = n ∧
      r*(r+1) + s*(3*s+1)/2 + t*(3*t-1)/2 = n := by
  have h3 : b%3 ≠ 0 := by
    intro h
    have : (b^2)%3 = 0 := by rw [pow_two, Int.mul_emod, h]; rfl
    omega
  rcases hor with ⟨hp,hbnd⟩ | ⟨hp,hbnd⟩
  · apply two_rows n (3*a+c) (a-c) (2*b) (3*a-c) (a+c) (2*b)
    · omega
    · omega
    · omega
    · linarith
    · linarith
    · omega
    · omega
    · omega
    · nlinarith
    · linarith
    · nlinarith
  · apply two_rows n (b+c) (2*a) (b-3*c) (b-c) (2*a) (b+3*c)
    · omega
    · omega
    · omega
    · nlinarith
    · linarith
    · omega
    · omega
    · omega
    · linarith
    · linarith
    · nlinarith

lemma cone_c (N u v w : ℤ)
    (he : 9*u^2 + v^2 + 3*w^2 = N) (hu : u ≠ 0) (hv : v ≠ 0)
    (hp : (u+w)%2 = 1)
    (h1 : 3*u + 2*v < 3*w) (h2 : 3*u - 2*v < 3*w)
    (h3 : -3*u + 2*v < 3*w) (h4 : -3*u - 2*v < 3*w) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 9*a^2 + b^2 + 3*c^2 = N ∧
    (((a+c)%2 = 1 ∧ 4*b^2 < 9*(a-c)^2) ∨
     ((b+c)%2 = 1 ∧ (b+3*c)^2 < 36*a^2)) := by
  have su := abs_choice u
  have sv := abs_choice v
  refine ⟨|u|,|v|,w,abs_pos.mpr hu,abs_pos.mpr hv,by omega,?_,Or.inl ⟨by omega,?_⟩⟩
  · simpa only [sq_abs] using he
  · have h : 2*|v| < 3*(w-|u|) := by omega
    nlinarith [abs_nonneg v]

lemma cone_a (N u v w : ℤ)
    (he : 9*u^2 + v^2 + 3*w^2 = N) (hv : v ≠ 0) (hw : w ≠ 0)
    (hp : (v+w)%2 = 1)
    (h1 : v + 3*w < 6*u) (h2 : v - 3*w < 6*u)
    (h3 : -v + 3*w < 6*u) (h4 : -v - 3*w < 6*u) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 9*a^2 + b^2 + 3*c^2 = N ∧
    (((a+c)%2 = 1 ∧ 4*b^2 < 9*(a-c)^2) ∨
     ((b+c)%2 = 1 ∧ (b+3*c)^2 < 36*a^2)) := by
  have sv := abs_choice v
  have sw := abs_choice w
  refine ⟨u,|v|,|w|,by omega,abs_pos.mpr hv,abs_pos.mpr hw,?_,Or.inr ⟨by omega,?_⟩⟩
  · simpa only [sq_abs] using he
  · have h : |v| + 3*|w| < 6*u := by omega
    nlinarith [abs_nonneg v, abs_nonneg w]

/- Each matrix multiplies the norm by 256. Depending on the parity
of u, the first or the last three matrices cover the positive region
including u = 0. The linear tests select an image in the required sector. -/
set_option maxHeartbeats 1600000 in
lemma four_turns (u v w : ℤ) (ha : 0 ≤ u) (hb : 0 < v) (hc : 0 < w)
    (hp : (u+v)%2 = 1) (ho : w%2 = 1) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 9*a^2 + b^2 + 3*c^2 = 256 * (9*u^2 + v^2 + 3*w^2) ∧
    (((a+c)%2 = 1 ∧ 4*b^2 < 9*(a-c)^2) ∨
     ((b+c)%2 = 1 ∧ (b+3*c)^2 < 36*a^2)) := by
  by_cases h : u%2 = 0
  · by_cases hL : 45*w < 111*u+2*v ∧ 57*w < 51*u+26*v
    · apply cone_c _ (10*u-4*v+2*w) (9*u-2*v-27*w) (21*u+6*v+w)
      · ring
      all_goals omega
    by_cases hR : 26*v < 21*u+63*w
    · apply cone_c _ (10*u-4*v-2*w) (27*u+10*v-15*w) (15*u+2*v+13*w)
      · ring
      all_goals omega
    · apply cone_c _ (-2*u+4*v-6*w) (45*u-2*v-9*w) (9*u+6*v+11*w)
      · ring
      all_goals omega
  · by_cases hL : 114*u+23*v ≤ 15*w
    · apply cone_a _ (-10*u+v+7*w) (36*u-2*v+18*w) (6*u+9*v-w)
      · ring
      all_goals omega
    by_cases hR : 78*u+63*w ≤ 7*v
    · apply cone_a _ (-2*u+5*v+3*w) (36*u-2*v+18*w) (18*u+3*v-11*w)
      · ring
      all_goals omega
    · apply cone_a _ (10*u+3*v+5*w) (-36*u+10*v+6*w) (6*u+5*v-13*w)
      · ring
      all_goals omega

lemma power_lift {m n : ℕ} (hn : 3*n+1 = 1024*(3*m+1)) (hm : 0 < a m) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 9*a^2 + b^2 + 3*c^2 = 3*(n:ℤ)+1 ∧
    (((a+c)%2 = 1 ∧ 4*b^2 < 9*(a-c)^2) ∨
     ((b+c)%2 = 1 ∧ (b+3*c)^2 < 36*a^2)) := by
  obtain ⟨⟨x,y,z⟩,h⟩ := Finset.card_pos.mp hm
  have hh : x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = m := (Finset.mem_filter.mp h).2
  let u : ℤ := y + (z:ℤ)
  let v : ℤ := 3*((y:ℤ)-z)+1
  let w : ℤ := 2*(x:ℤ)+1
  have hu : 0 ≤ u := by unfold u; omega
  have hv : 0 < |v| := abs_pos.mpr (by unfold v; omega)
  have hw : 0 < w := by unfold w; omega
  have hp : (u+|v|)%2 = 1 := by
    have := abs_choice v
    unfold u v at *
    omega
  have hw' : w%2 = 1 := by unfold w; omega
  have hr := four_turns u |v| w hu hv hw hp hw'
  have he : 3*w^2 + 9*u^2 + v^2 = 12*(m:ℤ)+4 := by
    have e := norm_eq x y z
    rw [hh] at e
    exact e
  have ht : 256 * (9*u^2 + |v|^2 + 3*w^2) = 3*(n:ℤ)+1 := by
    rw [sq_abs]
    omega
  rwa [ht] at hr

/- Scaling the three signed coordinates by an odd factor prime to
three preserves the strict inequality in split_pair. Keeping track of
the positive first coordinate ensures that two solutions stay distinct. -/
lemma odd_scale_one (m n x y z : ℕ) (d : ℤ) (hd : 0 < d)
    (hp : d%2 = 1) (hq : d%3 ≠ 0)
    (he : 3*(n:ℤ)+1 = d^2 * (3*(m:ℤ)+1))
    (hz : 0 < z) (e : x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = m) :
    ∃ X Y Z : ℕ, 0 < Z ∧ 2*(X:ℤ)+1 = d*(2*(x:ℤ)+1) ∧
      X*(X+1) + Y*(3*Y+1)/2 + Z*(3*Z-1)/2 = n := by
  let w : ℤ := 2*(x:ℤ)+1
  let u : ℤ := (y:ℤ)+z
  let v : ℤ := 3*((y:ℤ)-z)+1
  have hw : (d*w)%2 = 1 := by
    rw [Int.mul_emod, hp, show w%2 = 1 by unfold w; omega]
    rfl
  have huv : (d*u+d*v)%2 = 1 := by
    rw [← mul_add, Int.mul_emod, hp, show (u+v)%2 = 1 by unfold u v; omega]
    rfl
  have hv : (d*v)%3 ≠ 0 := by
    rw [Int.mul_emod, show v%3 = 1 by unfold v; omega, mul_one, Int.emod_emod]
    exact hq
  have hs : v^2 < 9*u^2 := by
    have hl : -(3*u) < v := by unfold u v; omega
    have hr : v < 3*u := by unfold u v; omega
    nlinarith
  have hb : (d*v)^2 < 9*(d*u)^2 := by
    rw [mul_pow, mul_pow]
    linarith only [mul_lt_mul_of_pos_left hs (sq_pos_of_pos hd)]
  have hwv : 3*w^2 + 9*u^2 + v^2 = 12*(m:ℤ)+4 := by
    have h := norm_eq x y z
    rw [e] at h
    exact h
  have hsum : 3*(d*w)^2 + 9*(d*u)^2 + (d*v)^2 = 12*(n:ℤ)+4 := by
    linear_combination d^2 * hwv - 4 * he
  obtain ⟨X,Y,Z,hZ,hX,h⟩ := decode n (d*w) (d*u) (d*v) hw huv hv hb hsum
  refine ⟨X,Y,Z,?_,?_,h⟩
  · exact hZ
  · change 2*(X:ℤ)+1 = d*w
    have hwpos : 0 < w := by unfold w; omega
    nlinarith [mul_pos hd hwpos]

lemma odd_scale (m n : ℕ) (d : ℤ) (hd : 0 < d) (hp : d%2 = 1) (hq : d%3 ≠ 0)
    (he : 3*(n:ℤ)+1 = d^2 * (3*(m:ℤ)+1))
    (hm : ∃ x y z r s t : ℕ, x ≠ r ∧ 0 < z ∧ 0 < t ∧
      x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = m ∧
      r*(r+1) + s*(3*s+1)/2 + t*(3*t-1)/2 = m) :
    ∃ x y z r s t : ℕ, x ≠ r ∧ 0 < z ∧ 0 < t ∧
      x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = n ∧
      r*(r+1) + s*(3*s+1)/2 + t*(3*t-1)/2 = n := by
  obtain ⟨x,y,z,r,s,t,hne,hz,ht,e,f⟩ := hm
  obtain ⟨X,Y,Z,hZ,hX,h⟩ := odd_scale_one m n x y z d hd hp hq he hz e
  obtain ⟨R,S,T,hT,hR,k⟩ := odd_scale_one m n r s t d hd hp hq he ht f
  refine ⟨X,Y,Z,R,S,T,?_,hZ,hT,h,k⟩
  intro hxr
  rw [hxr] at hX
  have := mul_left_cancel₀ hd.ne' (hX.symm.trans hR)
  omega

/- For each n in increasing order, the six base-32 digits starting at
position 6n encode the two triples. The kernel checks both equations,
the required distinctness, and the side conditions for odd scaling. -/
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1500000 in
lemma small (n : ℕ) (hn : n < 592) :
    (0 < a n ∧ (a n = 1 → n ∈ ({0, 1, 4, 6, 10, 11, 23} : Finset ℕ))) ∧
    (n ∉ ({0, 1, 2, 4, 6, 8, 10, 11, 12, 15, 17, 23, 30, 46, 146} : Finset ℕ) →
      ∃ x y z r s t : ℕ, x ≠ r ∧ 0 < z ∧ 0 < t ∧
      x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = n ∧
      r*(r+1) + s*(3*s+1)/2 + t*(3*t-1)/2 = n) := by
  let cert : ℕ := 0x68653305ce0d00054433300b30b9c0828ea8822a116603c88498e472cca382c92409ec2c541988d1495701c54024c524066424ca23c872400d228a6482c649857014ca1828c4981ec24ca04c46790a641ae01988b0588531ae0063c67904d2248e382c27901ec1cc828a4705826028a6263c498864714c8198c69880530cc808a44c7864708a608a0ac781ec0c8e098c51484d213d8098871480b2235c154073184d20b5c0914b31826119a408a09310a2734c038286a808f1296435bc93106423cc22540331003234c028284a800b214c21904e689a600cc205bc70504b20cc008a05050052296407309228d2e53d285bc5140642306456b0f14022631e239144b786432c4e47306b7814f28a446b4722860831e2263852281cb306449106e60a2719e216b44c7045219e207302c700713a9e46b42e600321c4e2900ad6820828a4234472206431c4e1144f2200520c4e078d901a98d28a409048688a43106419008f50d4f10640894a6886261c861890c68814f0c8609046f50a42129e06b09200e081c4c23bd0f505cb1c8419044f502260c84081cb200a08144c06b072085e553962900320816d3410189472001cb0c100818cd6092f1b960340b0391ca2b1a18944d60491131a0884cd601e91a5e214491284711922181c712812f092203409120de9125e03b92a69e2320e22144703894e1bd2143c91208710bd2034070385ca18e2089030382231a9c22b5912020143d0434042885ca129c18848288223129c081866806221b94143c46802230b94041e0b529ab14460818487862212da188068781ab0ada03bc90306220b56088450301e80c440685b10092e1bd00798d10856c2c0a388031080cf292037247100070225c2530e871604240a280ca778890125c179c6e48a050a5c053467784900c0a072427782041920079c4e481e43bca680c8a6896c18e0262c6f384cf1c0825342f3820028e014386a6820408e0080c6c588cf1408078ce7714af22d814384c584cf0ad8080c4c58200219e0808687050d338e580c287004f315e33b890181e5240238084f3042f340035308f301e4295e26a470105c7240224b45010200115e15254961a01095e06a449686000c0203b849681e5140005ac6d485e1338c53b82d4810d23ca162847701c713ca05ac4a605845bc836282a6002f238e15ac2c5010d1b8e01bc4b5804f1bc827050b515a63bc056a0637850d13c8178c637804f13c801352e219a72a1a1238ad4084f0a1a04b06f189c6109e07886d40589185e178c2d401c6085e04b04f181e11b8c05a86f109e01b122334a9605854b10578829601e1131215a84f101e01312042ce470d0c23c217144b505e00bc203348b501a713c002384e284cb4a547524ee2810c1b4e171064705a6234e033464701c323103134e85994a22182704ae20968309c3700a668988121812b48e205c31a1803342e2004e131010a1c6681a61310042cae091c3109c17008568da6089c05990d09dc30b4c00b4cd2154a0b86070465689c21294042c8e00c2b51d82618a5685682384170445680ec0b8406908e0092a21d8042c6e0850940d877002e08168191a26188e000e949186690685892a191a159caa48d68111a00b488584cb330a5690485812a12d011346a4886c32d00520ad205a31a5415242d201653a5401344a48143530a43ac6c304cb2b4621342c301842b44359c626808c234613ac41685851b46068461681093344259c4758565319645206758185134416844b3846c234406804b381472b0a15204d0848c130a06802d081092b0835202d0006c191814a42a400cb111800b0894814723082514e35986c119611306b30984099606088c18c6c0b0800b06b3054718d801304b301642b0244096c18980221230b042605651a8e260c22600e9299440b02c18109128e16084160165128e058ca458caa2a1211ac8c105650a1202a4ec1018012ca0514a4589641b021510cb115800b0201ac64584aa230001a8c45816411941320e6495271994051483589081ac815888b18ce912c80510a35842b1a4e241ca35810811d215146b1892709d201212b10d080a4e0320cb184aa0a1005144b1802b095403246b10960185601a88a2842a2a4c35882a280c73ac223244b100e81ac022a48838d2612c211a866485600ac2051046481260ac00500a838923324c01a84a2054319d0141c2a200c731d001a82838089205432a44350122328622a0aa0108832843494454842a1286141865480891a86050469285421054132049280c34854049068308891284150446405232284041826400691912150428300c7211205002a08061581244902a0012318d2212469200a729104408c5408c718d214848730d2310d20124454050132443120a5400c71246139842484a7224604846248122118e14806730488118e040c87300e42a44112089088880a44030109008e5191000a089084c61a08148029080a71208012069000e421ca210147194c6114e10a068188e5094e040862408c609ca019c88184e4198c012028180a33a023408424008532003314614044721c8240821400e02a022218881010011c8138c662890109c8029483389000a020300c6284e12200019c26280e0204e338863380c2288e22946718461418642184718027108e1304a7108e0188e029444304a3284e138824300e1104e0294271004339c02198452808519c213048520ce009c2030083304c219c0018cc33008511861284a520881318601148608cc2110a130065204a3190a0094852008419841208a60886511840114660086131462280860848410ca130026080a308ca01144600084094602088508ca2110800944228404200a2084c22806411441284412848021440280412804320c8118c650842228c8028025080232102320845000612100318c42204602086320822200002902218c241002319002104831804311021100831088009020084810904309000080831046110860104631006010461100601846108460084601806008c20080620884200c00100420082208441084420840110440100220800010002084220000108021080210800008020080010000000000
  let digit (i : ℕ) := (cert >>> (5*i)) % 32
  let ok (k : ℕ) :=
    let x := digit (6*k)
    let y := digit (6*k+1)
    let z := digit (6*k+2)
    let r := digit (6*k+3)
    let s := digit (6*k+4)
    let t := digit (6*k+5)
    decide (x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = k ∧
      r*(r+1) + s*(3*s+1)/2 + t*(3*t-1)/2 = k ∧
      ((x,y,z) ≠ (r,s,t) ∨ k ∈ ({0, 1, 4, 6, 10, 11, 23} : Finset ℕ)) ∧
      ((x ≠ r ∧ 0 < z ∧ 0 < t) ∨ k ∈ ({0, 1, 2, 4, 6, 8, 10, 11, 12, 15, 17, 23, 30, 46, 146} : Finset ℕ)))
  let run : ℕ → Bool := Nat.rec (motive := fun _ => Bool) true (fun i b => b && ok i)
  have step (k : ℕ) : run (k+1) = (run k && ok k) := by rfl
  have good (k : ℕ) (h : run k = true) : ∀ i < k, ok i = true := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [step, Bool.and_eq_true] at h
      intro i hi
      by_cases e : i = k
      · rw [e]
        exact h.2
      exact ih h.1 i (by omega)
  have h := good 592 (by decide +kernel) n hn
  simp only [ok, decide_eq_true_eq] at h
  obtain ⟨e,f,d,r⟩ := h
  refine ⟨two_triples n _ _ _ _ _ _ e f d, fun hbad => ?_⟩
  obtain ⟨hne,hz,ht⟩ := r.resolve_right hbad
  exact ⟨_,_,_,_,_,_,hne,hz,ht,e,f⟩

lemma square_factor {n p : ℕ} (hp : p.Prime) (hgt : 3 < p) (hd : p^2 ∣ 3*n+1) :
    ∃ m < n, 3*n+1 = p^2 * (3*m+1) ∧ (p:ℤ)%2 = 1 ∧ (p:ℤ)%3 ≠ 0 := by
  obtain ⟨k,e⟩ := hd
  have hm : p%3 ≠ 0 ∧ k%3 = 1 := by
    have h : (p^2*k)%3 = 1 := by omega
    rw [Nat.mul_mod, pow_two, Nat.mul_mod p p] at h
    rcases (show p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 by omega) with h0 | h1 | h2
    · rw [h0] at h
      simp at h
    · rw [h1] at h
      norm_num at h
      omega
    · rw [h2] at h
      norm_num at h
      omega
  have hk : k = 3*(k/3)+1 := by omega
  have hw : 16*k ≤ p^2*k := Nat.mul_le_mul_right _ (by nlinarith)
  obtain ⟨q,hq⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨k/3, by omega, e.trans (congrArg (p^2 * ·) hk), by omega, by omega⟩

/- Cauchy bounds on 3a+2b and b+3c turn the two coordinate
thresholds into sufficient conditions for the two rotations. -/
lemma caps (n a b c : ℕ) (ha : 0 < a) (hc : 0 < c)
    (e : 9*a^2 + b^2 + 3*c^2 = 3*n+1)
    (h : ((a+c)%2 = 1 ∧ 5*(3*n+1) < 24*c^2) ∨
         ((b+c)%2 = 1 ∧ 3*n+1 < 18*a^2)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 9*a^2 + b^2 + 3*c^2 = 3*(n:ℤ)+1 ∧
    (((a+c)%2 = 1 ∧ 4*b^2 < 9*(a-c)^2) ∨
     ((b+c)%2 = 1 ∧ (b+3*c)^2 < 36*a^2)) := by
  have hb : 0 < b := by
    by_contra! hz
    rw [show b = 0 by omega] at e
    norm_num at e
    omega
  have he : 9*(a:ℤ)^2 + (b:ℤ)^2 + 3*(c:ℤ)^2 = 3*(n:ℤ)+1 := by exact_mod_cast e
  refine ⟨a,b,c,by omega,by omega,by omega,he,?_⟩
  rcases h with ⟨hp,hw⟩ | ⟨hp,hw⟩
  · refine Or.inl ⟨by omega,?_⟩
    have hn : 5*(3*(n:ℤ)+1) < 24*(c:ℤ)^2 := by exact_mod_cast hw
    have hsq : (3*(a:ℤ)+2*b)^2 < (3*(c:ℤ))^2 := by
      linarith only [he,hn,sq_nonneg (6*(a:ℤ)-b)]
    have hlt : 3*(a:ℤ)+2*b < 3*c := by nlinarith
    nlinarith
  · refine Or.inr ⟨by omega,?_⟩
    have hn : 3*(n:ℤ)+1 < 18*(a:ℤ)^2 := by exact_mod_cast hw
    linarith only [he,hn,sq_nonneg ((b:ℤ)-c)]

lemma by_interval (n : ℕ) (h : ∃ a : ℕ, 3*n+1 < 18*a^2 ∧ 9*a^2 < 3*n+1 ∧
    (3*n+1-9*a^2)%2 = 1 ∧ ∃ b c : ℕ, 0 < c ∧ b^2 + 3*c^2 = 3*n+1-9*a^2) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 9*a^2 + b^2 + 3*c^2 = 3*(n:ℤ)+1 ∧
    (((a+c)%2 = 1 ∧ 4*b^2 < 9*(a-c)^2) ∨
     ((b+c)%2 = 1 ∧ (b+3*c)^2 < 36*a^2)) := by
  obtain ⟨a,hlo,hhi,hodd,b,c,hc,e⟩ := h
  have ha : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega] at hlo
    simp at hlo
  apply caps n a b c ha hc (by omega)
  have hb : (3*b^2)%2 = b%2 := even_form b
  have hw : (3*c^2)%2 = c%2 := even_form c
  exact Or.inr ⟨by omega, hlo⟩

/- Each successive block stores positive triples (a,b,c), with 6,7,7 bits
respectively, least significant bits first. Check a single point at each
level. The two rotations turn every such point into two witnesses. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma medium (n : ℕ) (lo : 592 ≤ n) (hi : n < 6942) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 9*a^2 + b^2 + 3*c^2 = 3*(n:ℤ)+1 ∧
    (((a+c)%2 = 1 ∧ 4*b^2 < 9*(a-c)^2) ∨
     ((b+c)%2 = 1 ∧ (b+3*c)^2 < 36*a^2)) := by
  let ok (code i k : ℕ) :=
    let u := (code >>> (20*i)) % 64
    let v := (code >>> (20*i+6)) % 128
    let w := (code >>> (20*i+13)) % 128
    decide (0 < u ∧ 0 < v ∧ 0 < w ∧ 9*u^2 + v^2 + 3*w^2 = 3*k+1 ∧
      (((u+w)%2 = 1 ∧ (3*u+2*v < 3*w ∨ 3*w+2*v < 3*u)) ∨
       ((v+w)%2 = 1 ∧ v+3*w < 6*u)))
  let run (code start : ℕ) : ℕ → Bool := Nat.rec (motive := fun _ => Bool) true
    (fun i b => b && ok code i (start+i))
  have step (d s i : ℕ) : run d s (i+1) = (run d s i && ok d i (s+i)) := by rfl
  have good (d s k : ℕ) (h : run d s k = true) :
      ∀ i < k, ok d i (s+i) = true := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [step, Bool.and_eq_true] at h
      intro i hi'
      by_cases e : i = k
      · rw [e]
        exact h.2
      exact ih h.1 i (by omega)
  have block (s k d : ℕ) (cert : run d s k = true) (hs : s ≤ n) (hk : n < s+k) :
      ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 9*a^2 + b^2 + 3*c^2 = 3*(n:ℤ)+1 ∧
      (((a+c)%2 = 1 ∧ 4*b^2 < 9*(a-c)^2) ∨
       ((b+c)%2 = 1 ∧ (b+3*c)^2 < 36*a^2)) := by
    have h := good d s k cert (n-s) (by omega)
    rw [show s+(n-s) = n by omega] at h
    let u := (d >>> (20*(n-s))) % 64
    let v := (d >>> (20*(n-s)+6)) % 128
    let w := (d >>> (20*(n-s)+13)) % 128
    have h' : 0 < u ∧ 0 < v ∧ 0 < w ∧ 9*u^2 + v^2 + 3*w^2 = 3*n+1 ∧
        (((u+w)%2 = 1 ∧ (3*u+2*v < 3*w ∨ 3*w+2*v < 3*u)) ∨
         ((v+w)%2 = 1 ∧ v+3*w < 6*u)) := of_decide_eq_true h
    obtain ⟨hu,hv,hw,e,hcase⟩ := h'
    refine ⟨u,v,w,by omega,by omega,by omega,by exact_mod_cast e,?_⟩
    rcases hcase with ⟨hp,hb⟩ | ⟨hp,hb⟩
    · refine Or.inl ⟨by omega,?_⟩
      have h1 : 3*(u:ℤ)+2*v < 3*w ∨ 3*(w:ℤ)+2*v < 3*u := by omega
      rcases h1 with h1 | h1 <;> nlinarith
    · refine Or.inr ⟨by omega,?_⟩
      have h1 : (v:ℤ)+3*w < 6*u := by omega
      nlinarith
  by_cases bound0 : n < 1104
  · exact block 592 512
      0x3c5c34208242042400854004536706367c4148ce3c4c53e4043e4c240381387433e2063a34834883348c13258a3e1c6402834034136802125113c2873c5c13a6823e1462808f2804f3e3843a2c838703347c53e0863e4423c207387413a2883a5c4348813c1c736686367c240281401433e40236744401033c147365080a59140083400433a5843e2c4387013c4c312a0c3664634803401c13e284364c83c385344c93e3823614a3c501401413a4063a04840101347453e2043a5c240081400412e38c3e1c43040b3c4c1328823674234801386431a70e3e144384073c2c53a5823e2c238681087cf3e0843a4c43c285245cd3e2823a346344092844d367022e2cc048ce347c1365860698d3c205386413e202327c43c3833c1c53238a3e1c23c401385c33a5023664434587347433a2863e1423c105384c53280236348346853c0453e0823a4c238583382c7365062e14c3c3813c2c3366823a1c630881385c10e98c362c83c2833474132686327c234507384453a38432744382070c8cd3a0863664238581381c702b0a3a344385033c2c1362083264634701381473a402324c83c2813c14332704364463c103384c33210a3a2c4346833c043361082e44a3c201307c33a28436048308013c1c13a382327422c04c383452e40a32448307053c141365043a3423c101384c12a28c3a1c4346813c041365820688d2034e307c132702364c438403144cf3a1043a2c238285107cd3a0843a04434387346413a2822e34a34505384412e5883264438205345c32a10c362c638383381c5365023644438401344c5362863a1c22c20b38343325061e50d30703342c7326822e7c238085307413a102322c830507345c13a0823a04238381382c332288325c42c08b344451e28e326423828338341363842e4c830701341c72e7043644234503301c9325843634438203341470e98a3244630683382c1364023214834087344c3321082e742382813814332406362c4381031464d1670c325c2345013064336284261cc382012c7c1363822a08b30681381c12e7022614c0464e344c132582363422828b381412608c324c438101342c50698a3234638081306412e3882e644305052c34936104362c2085ce305c336084360441074c3444136282322c62c703304c53250232444343832c7412e6821e28d34401302c7362022e2c82c2893434332404324c234105305c1322062e5c434085340450258e2e6422c70130445361021670b34381342c3360823604230581301c72e5842e1c82c6833434132086324422c109301470650e32344301072c44702a080298934203304c3324022e0482c585342c12a4082e5c230385089492a702322c42c681341432e5041668b3410330345322840280b34083340432e582262ca34201304c12a3882a6442c3872c64132204323422c505302c50e80a321c430403341410288a2228b34101282c92a5063214434081340412a682322c228289304412e5022e4442c5832c2c7322822a4c630383301c52a2882a5c4287012c5c12e4042a6420834e30343322022210b301052c4452a208321c230085300452a5842a1c82c5812c1c71668a3214230381302c3321022a1480c1ce2c147320822e44230283303412a4062e344284072c4c30628e2a5c228681184cb2e4020270b30203243492a5041e28b2c501302c1263882e2c4088c82c3452a5820a68b30281286412e2842a4c4301032c4c12e3822a34630083285c31a50a1a04c302012c2c52e2042e3422c403301c12210a2e1c42c285
      (by decide +kernel) (by omega) (by omega)
  by_cases bound512 : n < 1616
  · exact block 1104 512
      0x4494146804467464c207501414a5064e2c44c5814c1c74a682428c650081500414e284427c804dce4c1474e3824a4c6486854834946706429444c087448c34e2043eac210d4e40a414238c4e1c440a0344747429823e7ca4c50148741468024e144485074c3454e1044e2c244805402cd4e0844e04444883448c14e282425ca44707484c74a4064274840a014c2c546686429424c403409454e202467444c285447c54a5044e1c248683485c54620a428c4448814c4414a5824e1424c205484474e1024a4c44c3834c1c54e0823ea424c401486434610a4214c446874c3434608a3e94648681282d3428844204c4c0853cac136210467420c7543834f4a5024a4444c3814c2c34a286428c240981486413ea02361504c2834c3414a4044a4c244801485c346702360502c2d244449465864a1c64c203484c53e984426483c68b4c2c1428824a14648583409414a384466444c281447c1428044a4424c103485c14240a4a3444c0834c0430ec8e3e64a4c201484454a4023e944445873ca414668212b8f48581408c342706427c4485034c1413e982464c64c101407474a284465c44c0814c0414a3824664244703484c34280216b0f40805447414a2044a3423ca01408c1465844a1c4485013c94506c8e3e94240589483453e28c4a1443c58b444c74a104427c244701484c14a0843e8c43438f441c94a282465c240881482c53e80602e0b3c983445c5465044264648285401cb4a202424c84050944447465824a1c240687484413e884464c440803446434208a4a14248383481c53aa021a5133c9813c9434a0823e8c228152483433e688424484810504dcb12b8e425c648085407c346502464444080144641462860ac8d48381482c3427023e6483c8853c9413e882464c24828348341462063a7c840409444c53e8043e7463c40b407c1423883a94444583442c706d0c4614608bce482c1463844234844287445c13a9824644248281407433e7063e7c44810344445426823614e480834804346402422c838a01441c70ab8e424c644503481c13e802425c43c8833c8c106a103a9423c70740741462842280f48101444c3463823e2ca4808148041425843a8c4443853c7c5462043e7c244501404c73a8063e7443c881443453e5081e88f3c20b401c942406461443850b444c146104425c240683405c53a884460443c687442c5462823a7c638981389433e10a02d0b442853c4c9425823a8c2405854064346202424c440407444411e7103e74240681387c7029903e448443833c7c33640c461423c80138941461023a64804d4a443433a882460423c705406413e7024244440505440453a8043a7463c409405c33a40a2270f443813c7c142404424c208ace388c3422063e64444283443413208e421c640583387473a7063a7c43c5873c7433a38a4214644203405c142384362cc38805442c13e6823694238883388c13a8024234444281441433658a3e4c640581401c7424023e5c4405033c741367083e64244201387c50a890422c440107441c13a6863a7c238881404c33e5843a7443820b44141423823e4463c701381cb368843e1484050144041422044234238687403453e406421c4388033c5c53a704368c23c109404c136688421443c0893c4473e504422c2188ce38745420844204440403349413e5823a74240285387c306a0e3e4c43880134649368823a5c63440b404414220212a0d387050c8cf36804421c240383401c53a7023234c404013c6413a586421423c505387c13e5023e44440105
      (by decide +kernel) (by omega) (by omega)
  by_cases bound1024 : n < 2128
  · exact block 1616 512
      0x5c141564084a94a5c10148c43567024aa485c0815c041565864abc24cb03585c1528845a2c44c58d547c34e986527c654801584455a2845664458207544495a382528c25858148c414e88856348585034c8c95a2044ea424cb0158147565065a1c450807547c14ab824e94650981509434e70a5a14414dd24ca45528825a2c248b8520bd35a084565c458501547435a2825664250689583454ea020b00f546854cac14ab044205250885509415a202561c84468f0cd534e8085a1c254703582c54e984527c45840354741561085a1425828508ed15a10256048542894464f5a08246c424c40d48bc1528024aac4582054ca43565044e64a54701581c54ab024e94458401541c956582522ca48989583434e38c564c454683545c54e982527c250883508c14aa0652744507074ca41525080ef8f48b81582c35220a461504c985546434680c4aac258283583415650256444546814c2cd527044e9425088148ac55210a02d13582034c5cb56404564c24ca01582c146b844aa4448a07546414e70846bc258281581434e8064a8c848b03545c322b92525c65808358043563844e14c5820144c414a986564424c10d581c152702563444c983542c74aa0446ac64c70958141564023651348b01545c146b824aa4258081580414e6885264450705544454a50c4a9464c80748a4556284523484c9814c943563821ec9154503507c1525064e6484870b541474e882563425410748ac14aa02561c454087544c34e8044e746505875074352288525c448a054c941561045264254501489474a984560444438f44bc15628246a464c40b08dd15258446ac444b83544c14e38a4a8c64868b5074146b024a7c8505074c8c352108561c254403405cf4e8024a944542854c74702f8e525c24838d504c7561024664c44b81544414a982560424c80548a41420904a34c48a034c8c15258246ac254401505c51a9944e7444c589543434e5085234654105504474e20a4a748540854c7c54258e4a94250585506434a28c46a4448a01542c34e704522c65068148945525024a8c45428354341522864e04a4c509487494a8064a1cc4c6874c14b524044e7424c80350641522064e44850505542c142b824e5c644b01505c34a8844274c5428144ac34e40846a4254103504c54e7020ad11540834c7c34e5864a8c24c801502c74a6885234444987541c14270c12c9148981505c1524024e64404c5244ac14288a4244e541015044546a02522c4540814c7c14a8824a44a50581487c75228426a1150503449474e6824a74648885489414698442ac44c5874c743522045234250087504c342b024e5c44c68544a434640c4e642503854064d4a7064a7c4505010cad352104522c240b81488c34e584469444438d4c741522824e4464c507504c14a8024e1484c28944a414698242ac244a03502c5522024e04850403448c702e8e4e5c24c701488c1361123a450487074c1c94e5044a7c248589504415210242a444c6834c5c54e5824694244a01487c54a20a4e4c450401449454658a4a64648881503434258c468c44c5854c6434a7044a14a500855004546806461cc40b0104ecd42a044e2c65038140ac34e5024e444449834404d4e28642a425028350341468844a4484c3874c6414e4044e4c24c505487454e2063a2d0502034c5c34a408468c24480740ac14a702424cc44981449434a5864e146502815014342a0216b114c5834c2c74e0864e44250083500434a3884a644502014c5c1468824644a147d4487c14e4024a34844885
      (by decide +kernel) (by omega) (by omega)
  by_cases bound1536 : n < 2640
  · exact block 2128 512
      0x54c45626825e7c66450150dc36620256bc4604096434552d0452d425c10d607c15e688625c454c83644c152c86626425c709587cb661025605054b87642c566082660426440350dc16258452bc858b032cc555e88262446606856034956b8456a4854c81644415e80456bc264205507cf52d02620486070354c435a50c625c264401607415a70a4a1d458b016434362504131916410558ac35e7065e7c450d055c9416258256ac65450f58a455aa02624c46070154c4156b82623465898750d435e8025674c64283643415a808568ca6068358ac15a9845a44c601095c8c35a68a622c66420350c47625026244454b85642c156b044edc26058550d410b1125e744642816414362404624c26068118c576220652c4450d035c8c152c8252bc66420158a43569885e4c858809641c15a98256a4660387606416238456ac46050564141620866244264101605c356b026234450d0154bc15638e5e7425c20b58a41624025694854b835c1cb52b8652c4260583588c756a06622c45c6875c14b5e40816f935c803605c15e7025a8c45c08b5c4c96238256ac25828d50c455a8065a1cc54b815c7454ed044ed4260581589455e38852bc4605035c7c35298a4a4d25c801601475a88456a44601074cdc162104622c25c705604c362084620445080d547cb5e6825a8c2589835804d5a6885e2c8605015c7c1569865e4c650c81603454ed025e5c45850b4c4d156a0452bc22805a604c1568885a648588075c7435a88256a425898158943621025e1c860403548c9620826204254b0150bc55670a5e1485050f54ac352a0852ac65c70350c414ec845e048602055c74152b825e5c2603835894156a025a7c460401544cd5e504528ca5470b603430f0124e450601054cd415e5824ea4a5c701600455a8025e4c450a095c1c952b045e34660381588c34e70e4ec445c6835c5c54ec824ebc660283603414a690567c85c0895c4475a6865a7c25440d585c95e502569446020354a435e28652a464cd01588c15a20a52ac45c68114ed3569825e4c26028150bc152b025a4c8601035464b5a7044ec4250b83600435a10a4eac86020154a415a08a5e14658881601c15e3845674850b055c5c35e086569424c111601415628c5e344601015c4c55658a52ac250b81600415e4024ebc44cc835c2c756708527ca54a01509495a7025e2c44cb875c5c15a586464524c80d50ac55e28452a444c98b5c4455e3824e5ce5c207587c34ad025a6444cc815c1c75e2045e3425c503584494eb845e1c450b034cc43529864ebc25c10718c555a5065e1445c0875c4c35a6825e2c25450b587c15e0845e0445c3854cbc55e28252a425c501508c95a2885a5c450b014cc41568825a6425858750ac35e2020b10f5050d5c4c14eb825e1c25868550a455a5845a1c8546895c2c50718e5e1425c403504cd52a025a14858703549415e0825e0424ca0950ac1567064ac44585075c4414ac825a5c25c20510a57529844a8cc5c3834cbc35a5045634a5c40150947568024665048d01548c35a582528c65c105581c94e9885a4c45c0855c045367144ea465868350a434a88c4eac45c3814cbc14ab864ac4254805584474eb02567444cb83548c1529825a2c658585586435a5025a44458407542cb5a286566465868150a414ea06564c850a035c2c1567045a4c250985508c75a2064abc44cb815c1434a98a4eac25c103586415228c4a1505c0835c0435258a567425c201585c35a384528c450a015c1c15a0865a44248c8150945528064ea445408b
      (by decide +kernel) (by omega) (by omega)
  by_cases bound2048 : n < 3152
  · exact block 2640 512
      0x5cdc35ec8662bc264b017014166a02564546c68164ac36a6866a7c260c81700416e3846a744211d464a456e0866e44258e8560c43669846e344649875cdc162a0862ac66c50558ec35ed026a4c86880564ac162b825ec4668883688c16a10a6e2c4687076c4c56a08a628ca64a0560c416e284669446c583649476e38256f426828b58ec16638c6a4485cc876c5c1669826e3426888158dc75ec846e1c46468b64a436a4086244e58e83681cb5ae025adc46c5815cd436e1046e2c26c503608cb6e0846e044688036c1476e282669426c10760bc36a38862ac46c08764a416658a5abca58e816874562b025ec4458e055cd415ec826e1c26c501687c36680662948688016c3456a6825adc25cd0360bc16e1026a2c8687056c4c16e0826e04264a0158bcb668846a5c464887649455ab8a62ac26c403687c15e88c568d05cc85647495eb8656ec25cd0158dc556e845ac485c68f6c441525146a44660b81687436220e5ad4458e0354f416a1085e64e6c401609496a406628c86020f6c343668826a5c26c10560ac56258c5ebc4687035cc45668046674664807687416640a5e15058e016494356e826274a6828958c49628886a4c45cc836c3415ad045ad426058d58dc366706667c468701647c75ac8656dc66c203681c95eb845ea4864885649415e58e5ebc268683685c5668026a4445cc816c1436a28656c4a6c10358dc162a02131156c0835cc4356e046a4c26c201686435ad02567d0684076c1c166686667c268681604cd62984667446070b54ec15eb826a1466c10160ac16a3845e74c6c0815cc416a0866a4426480568641527126a34454e83648c1667046264a5cb07685c356e0256dc464589642cb5eb046604a4c51558d436238c6a2c45cb85647c562982667426858360a436a2846644854e815c8cb6a382665c668287685c15e98852054542935cbc36a2046a3426450958d41667025ac44646876414b5ac8256dc26858160a415eb026a14458d03644c96a1046a2c260985608c76a084628c4681075cbc16a2825e34e68087684c35ea06663485cb83647c30f292568ce64801605cb6a20256c4858d0164449666825ac4254e03609456288456d4454b8b54a4d5e28e6a14264409684c16a102665c45cb81647c16a082628c25c80b682c5626885ea44684035c94952e825e1ce54e0158c45665845abc464587647435a98a6644654a0d684415e58c626486468554dc36288256d4258c83681c56640666048684015c04f5ea04665c260981609435e88806d196810564741665045ea4268085680455ab8456bc86428954dc1665825abc258c81682c362706627c450413644c76238a663465cb016094156d025e4cc093505cac30af9656c465c50d606495ea022ed15646835ca455aa085aac664109682c1665026644454c87644475ab82622ca6828158c4152e0252dc4681035cac166404627c2680836804356c84627446468154d43625085e8c650e81681c16220a5e7c8608055c9475ab046264660883608c1663845e9446810164641627046644268081680416210a663445c68b54d415e98252dc25c80958bc36640256c445840f644c556c8262742608815015352d065aac464583642c756b08625c65888b601cb5ab025e748642875ca41663825e9425ca0358bc16270252c486080364445662046634254d01604c95aa0652d4464581641c756b8656c4264503607455e8066264458b0564147661045aac25ca01607c3660846604450e01644c3662825a7ca58b8158a475e8845e04c60705
      (by decide +kernel) (by omega) (by omega)
  by_cases bound2560 : n < 3664
  · exact block 3152 512
      0x64ec1765045e056782837834166e0266dc46498f6cbc16ac8262f427470368c4762990764c464e83747417288266d467098368d416aa0a622d46c98964353728047274678281781437240a6ea4468d03744c762e865f0427470178043765027644464e816ca475f00466dc270981781c172706727c4746835d0c176404764c260f837814166d0662ec468d016cac56ea04761c678081780417280262dc874585746436a2106ea427088570941763846abc4746816c04f760867644260f8168bc75f00266d447040b64dc572686727c21905a68c45764027274474387746417250862ec264e0360f436ea02762c460d0b745c366a0c726466cb01707476ab846aa486488f6cac3763826abc268b8760dc96e9846e44c745836ca4566d0466d4264e0160f4166b0a761c46c987745c166c867274268c8160ec55ef8476144053d66cac162e82762c27420768c43760846e944745815d0416ab822ee99708816894b727026a74c7020b6c9476e98262dc67410768bc566d026e34c7408764dc15ea10761c25d00368c417238872644708036ca435ef827614274501704c9761025ef4460e0774345760826e9421135660ec3725066694c6498d744c1726825a1565d001707c366c846e8c4708016ca416e7085eec66ca03704496e8066aac46c9856c8c76298e726421c12160ec16ab026e14c7040974441722085ef4274205707c162e0262dc474383741c5664106e7c66ca01607516aa0666c446c8877434366c826e8c27410568bc172406720487408564d415ee866aac268b837034966a0a5e95074381742c3725046a7ca60e8160acd62c886e6485cf83743416e88262dc26c709707416688c5eec470507648cd6e80466c4268b8168a4762d065edc864c85742c162b8a6a14e64d01704c75b0025a5d45cf816c9436a986722c67410368ac5725026e7c474083740436aa046a74a7420160dc56a88862d445ce87741c1724045eec260c89704476e8025ebcc60e036c9416680c6a94674101706436a70a66050740817404162a0c721467068111355723846a4cc64c835cf416e6866e7c254117688c96aa026e74460e016c8c362d0462d42703877064172402625d0705056c7475ee826e64634d5860dc36a984722c464c816c5c96e7046e14a6c805704c57228462bc86c8836c8c1723825edc67058368ac16650e6a7c86c5896494b5af826e7427028760dc162d025af445ce8564bc55671462c465ce07704456a38c721445900164c416a982722c270581701c76e70272044705035cd4972282462da64b0768a435a3946294c6c6876c14b6688a6a5ca6c803704c3722026e64460d055cec15e98e5af42703856864b669886e348705016c7456a58a721425cb0d68a415ee025edc45ce8364bc36e682720426c801704c166b026e2c8604116c4495ae865ed466c705702c56e28862c44704035c94f62c826e6427028560d416a884628cc5ce8164bc162b086a7c65ce05704416e5845aec460d036434f5a1145edc270383701c56a6885adc8704016c7436e108667ca58f81703435ed066e0486c6856c34962b8662c4268983700456620e66a4460d0164a476a8826a44a7038158f435e6905ec4860a0b6c7416e5825aec270283703415ae845ed446880764ac5669866e34668981689431341262bc4702036c4c766a046674a6c70158f415ae066a7c45c88f6c1c96a38a66a4270281701436e5026e4446c6836c5c56e286669465ce01689416a80252754702016c4475ae825ed4260b87701c162b845ad486c585
      (by decide +kernel) (by omega) (by omega)
  by_cases bound3072 : n < 4176
  · exact block 3664 512
      0x74bc576b047e4468008570dc37a8067e1486c89174c417e10872aca8038178a4172d026aec8651836cf416ee827e5c28028380341671026ed487c5877c7437e50476a461935a70dc172b88670c4802037c3497e5827a8c274a09802c176b027e4c465181748cb7638e7e346802818014372c8476948801037c74136e1c6ec4a800838004376a067a648802016c4d37a8826704670c87690417e5027e4446ce857c4c77a804670c27c701801417a40a66bd08010174bc16af827e4c280081800417e2066af44690037c5c572c8272bc67c10968f477a70676a44788077c44772b087e14678981789436ee026edc47c5856cec17e0867e4427c40770d417a8027e34469001650c5769866ed4665103787c77e4026a3546ce837494976a046af4268f857894176888670447c3877c6417a68676a427c505786497e2847a7447840b7c5c3631826edc265101702d17670a66dcc6ce817c4c57e2047e34274b03788c36ed0672bc47c5837c2c77a7047a14a7838b7874776a027e1447c2877c5c17e104670426c21368f457e0846aec4788057c4457e2827a74274b01788c1769846ed447c58174ac37668a7a5c67c50368d4b7e20272a486c093650c17a40872bc270c83787c57a702767c8749877c4c366f867e14268f81705cf7e102769447c38574ac17e0826aec27c501781cb670027a644785097c345769826ed4270c8168f436eb0a7a348788037c4c172b825a3996ce0170c436ae067274c155567c2c57a682728ca7c403787456310266ec87c2856cdc32319a769427480968f417a288630c4788017c4416ae827a6426118170c416ed02768c47c38365043767086ec467c401704cf66f847a1c864f876cdc16e5106adc674a03787c16eb887a148749857c0457a10872a4670b85113597688472ac47c381650410f418630c2785877874372b0262bd07c2837c3416ae04768c274a0170bc3766887294868e077494566f826e74e6500368ec372a0666f44787037c2c16ab0c7a3467088b787415611a766487c2816cd437688272ac27c10370bc1630066ec44749837c0436ec8266ec66500168ec16ae026adc4787017c1c17a286621567098968dc76ea0a6304464f856cd417a40466f427c101785c576706767c4611017c0417638a7a1c670b8170a476e88c62dcc7080b6ca4b6eb866ec4278585786437680262f4878407747c772a046adc268e81610c3728887a34468e057494162e8a630426cd01707cb7a4025e8d470a0764f4563004767c278387786417270a66ec464f8364ec77650866ace6cb09610c17a28466dc8310d8748c37a3827664668691784c572a026ad447438b6cc45767047a3427858368dc57610a7a1c464f81745c9728086e94a74805785c1630027a14468e03748c17a10466ec27470770a4566e847a04464e8764f437a282728c678581781c762594727c878503747c56ad046ad4220c5e70ac1767027294468e0164dc96ac867a1c278087784c362e0a0b4176100564f416eb827a14278385610437a102766447850164ec566e827a042748037834562f8466d487408b6cbc55e3966aaca7068b784c16ad0272748708096cc41766825f0c2645136104162e88762c878403747c36e88a764c6748017064b6ab88728c460a117444972708766427470570a41728066a94c61003250d962f826ea4678383781c56ac8462f4478401747c17210c7644668c87783436eb027614868d056cbc376108727c67808578045764066e94861001747436698e728c27838168d436ea066e64c74685
      (by decide +kernel) (by omega) (by omega)
  by_cases bound3584 : n < 4688
  · exact block 4176 512
      0x749517eb8276ace882838834186406828c471101847c182708865c278c89786516f106821cc74f837cc436f1827304278b8b882c17ab0a8214c845878474386582766528828180a4182884864c480a037cbc57e88a76ec2880838804376e847abc874f817cc416b282828c284703881c17e9882f31b78a0d8474172f867ea467cb07710c17ad026b2446930174f43862866f0c68808188041730026f0486d1856d1c382882864c28470171045862067e9487880f74dc976e82827467c70d78dc17ea0676d488468374f416ef8a86146809838004d7ac8472ec8807096d1c1860866b2424cc5c787cf82706827c484585846438238a7e7ca84407784d1864026add0846817cbc16f00876c4a80981809436f1027ea446d1837c34f76e0472bce74a0f71043862846f0c484387846417ac827abc67cb0578d4372e887a8cc74e85845c386204827c280885809417aa0a827446d18174ec37ea047e74a78b89710417e8888614484583842c772f827ea427c20f78d4176e026b1c484287845c1862826f0c269281808c37e70a7aac87100374ec18208a76d467ca0770f47862027e4cc8458174dc76ae8e827427cb03805c97ea028244874e8384147767108614280883808c1861027abc471001844c3860826b1c270e89802cb827026b0c8843857c8c982586762d27cb01807c56b1847a05074e817cac372e087e8c68088169241823886f0448020b844c172e867a94a70c8d78c457ab847e9447c987842c57a58e7abc2844038014b8250676d44808037cac17e982761526d10178ac96b10672ec470b0f844416b182824c67ca0570f4582288825c48438374dc57aa086f04284401807c36ae0e7e748808016d0c37ab827e94278c818044982584821c8807057ca4376d0476d426d00778c4376b0a7e8c484381842c376c8672ec270f81807c172e8482048842836d0c17ab04825c274e01691c37680e6b0487850f7ca41825046adce7ca0378c416f0026aecc7c985842c1825827e7c6806858034976d02824c484281841436af8a6724284103691c17e6887aac4807038404372e826a4d67ca0170f417ab026eec87c88774dc17a38e6ef468028970ec582502824447c58b841417e88272dc68410178bc36b1027a64c80701840417e804824c26d005801c96ef846b0c47c9836d0436a8147aac280683805c56a416764506cf8774bc972e04821466918178bc1823847e7c43d05a057d5820868244278b83806437670e76c447c9816d04176c826b0468068170ec37e8027a8c8691056cec96ef826b0c26ca1170d4976a0a6ef446900974c477a9867e2ca78b818064172e0272dc47c88574d41823827e7c27470f70ec17a8887e7446cb8f7c64982204671c274d0378ac57e20a821c470b0d6cdcb6ae0c7a9466d001802c7671848214478a07652417e7046ef4280287805c18208482044691037c7478228272dc274d01804457aa026b044802077c5c96ee087e74270e8169047822027e4487c8837c8c16ee86821c27c707801477a9846adcc6910174bc767182821428008778ac37e7026af487c28b74c4582082820428038578a4576b846eec47c8816cf456ae8a6b04278987690c37e3887a9446cf836cec76b004720527c50978ac17a38c7e348690076cd4b7a9825a09b7c803802c57e5067a34c70e037c4c97e682670c680285690c17650e7e2c86cf817c74576b826eec27088f804416ee847e5c48020574c43671047a9427c80178a436b0026a5d470e01651c17e2081b29b7c705803437e5847a8c480105
      (by decide +kernel) (by omega) (by omega)
  by_cases bound4096 : n < 5200
  · exact block 4688 512
      0x8c3497ee86868ca8838d901418a8848a04c75281751c782a0c8a7c69008188a41733028e44488a038c74186b048a8c28898580dc58a6887b0448c2898494b82d04771c280c89790c58e206770c8791037524382c868e1c68c701885cb771848a64888a0184c418a88286a4688887889458e38486ac47cf838c5c58a8048e44284b078874986b028e34479101752417ae8a7b042194de7134382d0286948713058c6437b004732468898380dc3771068a7c47cf81848cb771820f89978f89790c373284731c88850b84bc38e3826f3c28440f713418a8028294c790078c6418e2048e3428898180dc182c848e1c480b0b8c5c37ee828a2ca117da790c17b00286a448438f84bc18e1048a7c288689887c78e0848a744713037cf4173282770c688885889418a20a770488c2878c5c1869868a64684b0580bc98e2027324475185751c382c828e1c28c2077035986888828cc7130184a477ee0486a428c50380d438e1027e7d07cb8d8c1478e0828a74275107887477af848a4488c087751c17300c8a5c680b8980c478288c864cc79005847cb82b86732428c50180d417710282ac8887077cec38a5867adca84b03882cb7ee02770c4751838c4c18680876f4a8828b887c5869848a644743978c2c57af826f34288881790416ea167af448c2857cec18298a868c684b0178ec98a506867c8751816d3c18a682770468c205710cb7ec88869447900384a4573186770c28c401712458a2888a5c4849878c343869828a642751058874582b84731c48c08584ac18a2087af4275009887c38a5848a1c8790018c2c36ab968a44671281711c76f3027ec488c2838c3417ae088694280c8380ac9770067ed4488409740577ae868a5c28c203887c18250e868c48468b8c2c182b82731c2848097124386806770448c2818c1438a582828ca80c8188743731847aec48c0838c0438610c8a3468c20180c43868847adc87110984a417ed047ed427ce03712417300a76f48887038c1417ec86868c275101887418a5028a4448c0818c0418a286770428828980c416f2847ebc88428d6d341731827aec27ce01711c57ae8482ac488701750c3868828a1c678f81881c97ed021f41d8458b7cdc3868047ec4688683885c58a3848294880a098414d76f868a4426d30378f4382a068a34484983750c16f282768d28858580bc377002867c4884077cdc17ae8282ac28868178dc97ec846f24474e8b750458228e827ca6d30178f418680272ecc84981849438a3827adc68838780bc18220e82a44885057c4d18a2048a34280b83885c376e0a8a1c471107847c786686867c27cd05711c18258c7ec4480b05849417ec826f24288583882c776f848a04478a0f7cd438a2828664680b81885c173102864c88080b750438670482a4271183884458a202730c474f87848c38608a8a1c28858178ec38270a6ea54885037cd417eb867ec4270f8b710c77ae027adc480a077504176f828a04271181884c382a0276f446d283848c16f186730468838578ec1867026e15888501842cb86586730c27500388345829846f1c471105847c57e98a76ec67cd01884c16b302866446d281743557e80c7adc27ca0b80ac36ef8c827c88840374dcb6ee8e76f427500180a457ad0682944846877cbc7866827e94a78e81884417eb847ea4874f856d243829826f1c28838380ac186288865c4884018474576e868664270b91883436f1847304471103847c386208825ca848018804586584827486d1876d2417ea088294288381882c36f00a76ec47c98b
      (by decide +kernel) (by omega) (by omega)
  by_cases bound4608 : n < 5712
  · exact block 5200 512
      0x946438ad047b34294407793c3962848eac4946818cc41963827b1ca88c8980f4b8eb027f1c47d2837d2457b304963429098388a4d86d0a961c494387946418669282eca94505793c192802830448cb85945c396104962c28ca090985d8ad02960447d28184f45962828eac290981909437239c82dcc81103754c1774047f1c28c40f88dc37b3029274494287945c17b286961c290689793457f1848ea448c88b7d24382e8a830429088590941961028e8c8811018cbc196082960429450388dc17f00a8265475483941478e9869204a9410778ed1774028a4507d1877d24186e82927428cb05810c37f10686d48943857d04b7f1828ea42945019074786a0e773c475481943458ac827b24688c8779343830028a8cc7930584f41925867e5d690883810c17b2847b1c89070784ec57af8e86c4a9440388d438ea0292644942857d0c986e04864d28ca07793418a88c82ec88c08f944418ab86773c29088188c478e9847f04894383941c592682773469440188d417b10a922c890509943437b2828e8c6941059014b82f84925c4793037d1c37ef8a926428cb01904c986e027b2449438184ec3922087e4d68c50d9074592584921c894283943418e98286d4688c858104376f9092148793017d1c17f00886bca75403792477f102920489070584ec182f82925c28888d7904d8ab847f0c49428194143925047b24294103810418e28c773447d18394043734827ea527540188c4586d068e8c480a11941c18e70882ec690587907438e8068e1cc81003941418aa087f0469410180f478a50e86c487d181940418ab827f0c284e05885cf9250286d4490703753c392286773428898b907418611286650810018ca41924048e8c288c81790cb9220682c4c8c9858c8c777304921c67928388c437a0987b1c490701753c18a88a9214680991901c9923848e6488c28d84dc58e88286d428ca0188bc58a98882ec48c8878c9458e8048aa467928188c41924027f04484b8b8c7497e9927e056905859064377302922c488b0775345772867b1c29068180f45922848e7c48c9838c04d9238286aca84e017924386d027ef4888a097d0479220482ec2903879064173402921c49050584dc37ee8a7f0427d10188bc386b88921448c9818c9437f004922c2714817924192084733c4097dc7c655922828e7c290583902c786c848aa447cf8984dc17b182772467530588bc1922028a8c88c8858c94182e82921c288b83791c577284771c8902078c6498e7049214290581901c77f0027e5d4905037534192082733c28059380f418a88886c44752878c8c386c828aa4288b81904c3825128e4487900b7d04586b087b0c690385889497710a7b0489050184d43772827ef467530388ac58e7027aecc8c8838c8c17b10476f4e79185904c18aa027724488a0784c4786b8686c428808f902c57ef848e64488b0384d418a8087ebce75301099598a9848e3488c881752478a68a8664e84d03791c182e0282dc4902057d0438e6828a8c690383901c57b10273344714018c14b8698a772428c80388ac38e2887b0c4752858c4c97ef828e64284d0180ec18a38c7ef448468f7d0418a982865ce90381902c38e5848e1c88870b8c7c30fa9682dc28c80188ac186b8486a487518984bc78e10873342791818035382d068a7489020384c4582b8a7b0c28c409902c18a28c7abd07cb8f8c7c1733047ef4280e81713c17e9908a8c475283752458e58286ac67d00188a438a806771c4902018c74386b828e3468480d901c17300e7ec4c7cf85
      (by decide +kernel) (by omega) (by omega)
  by_cases bound5120 : n < 6224
  · exact block 5712 512
      0x8c9517f4829a7429c50190dc39658c871c49438f94bc1969868334290591988c38ee848ebcc852839c4c196a04831ca9838b813c39a7028adcc949899c2c57b58296a429c40390dc18ee0683248891039464d9650c9694698883988c19a3889a644796019c4418ae8a871c29c205813c18eb8c7b5449c3839c1c58ee8292bc69c401987c596a028ed48891017d4c39a6822b89d9888190bc9833029a2c87d48585243832867f3c694a07981cb969849a5c49c3819c2c37f4049a64294b03890c39288c7f050988037d4c192b867b54285109984c98b0027f3488518785241871829a4469c2039874592290969447881b9c2c19a1089264e94b01890c19a4069a0489880194ac3969829a5c29c103812497f40292bc47d4839c0439a504832469c201890458ae0a92150949879c1c19a582965ca9470b987c18ee027f3c48130594ac17f28a969429c101902d18af84870487d4819c0417f3088ed4694a059874392b84968c490a0b949478710492bc298685813419a5029a44490b097d3c77b4868adca7958190bc78ec887b4c4987038cec1832827f3c29480998741968849604c985078cdc78af827f3467d40588a518ed0683244813039464b92b82968c290c83984c7871029274c98701851c19a0869a44294a03890417f18c870c494985948c782c927b4c298683985c59a4028ed448130184ecd96882830ca90c81812477ef909a2c485183945cb968048324294a01795417b484867d494887949459a38287046986819094b7f30682dd08110b7d3c59a204870c28128590bc5967067f344851819414d8ed048ed429838790c4192b029a144949838cdc59a1049a2c27d401985c3968029a04490b078c6517b48282ece8ce03984c592a068aec48cb8b7d34783186962ca98583982c79a2028adc89498194943966867f34298287985c18ed02831c49070d7d3c3965089a1428ce0190bc39a1028704498207947c79a0829a0429858188f458eb8892a449850394941967048aec288f8388ec78ae84928c8981077d3c19608a9604a8128190bc18ec8486f48849931d9db92986831c290b8388acf8ae06830c8985018cdc192a048704288f81983457f3028e45090b05947477b4047754285101794c1967027f0cc1995c7d3458ae829294690b8188f438300a8ec4494883948c18ec828ebc6982859094996388966448cc87850c386f868adc68cd058124192a029634898205947c583182868d27948388f417b4028e350948818cd43966828ac4a9420b9834392984962c890b03850c18ae048ec4298085811c5962887b3c4946877d3437b28a9664279481982c37f2847f1c87d18b8cd417b30886f469828398341965849294490b01947458a98e830c68cd0390ac39238c8ebc4982037d3419298282dce94801982c18ae028adc47d28794449831047b3c29828188ec37f10a7f04c981038c2d17f2827b3468cd0190ac186e889274898201947c196582929427d303981c18eb847f24490a05850439258a774c28cb0988ec18ac88928c4981019474386f828adc298081811c18310286f4494685755417ec92962c67d30190a4396502830c47930985041962868eac69470380ecd928849204c79403947418eb827f24281183793c57b3068ac488cb878c5cf7a09a928c288e8190a41926887b34490a0384f478239686f4294701810c7963848a65079401941c977482830c281181902cd82a1296344946838cc439288286d4a85001793479640286c4c90a0194447928049274690887909458e988962c481105
      (by decide +kernel) (by omega) (by omega)
  by_cases bound5632 : n < 6736
  · exact block 6224 512
      0xa41419e9828f1c29cb01893c387406a24c48d281a40410fa20a234698b89a07c18f18407f1784f9394f4196e049e5ca7442198d418730a9abc49c98794ec59a98a9e942a0587893c193002a2444816039cac18358286f52a0685a03498b3029e8c4893078534ba2404a24c29ca05988cd8f1068b0cca07039c9478f182a21c698c85910c196e0283544816018d2419e10c9abc2a0289893459e88496acc854859ca4387404a244294e07910458ab94a2344a070194ec392d0c9e8c28859998bc7a2402873489c38d854c19aa089aac6a068398c4596c88a22c4a01099ca419ab82835429ca03a0447a22848f0489c98594ec19e88292dca98c83a0643874028b1c8a040794dc78f104a2342a0681893439e40aa21c4854839c5cb92f827f6429ca01910438710e873c49c8879c945a2104a22c298c81a0641a208496d448d1857d6c1a2282833ca94711893419a988871cc8548194acd8b28292ec694e05910418f1029aac49c9839c04d96a0ca21c28158398bc59ab028b2449850f8d1c18330c873c2a028798c41a21029a9488930385349a208296d429c807a04459aa06834c49c9819c94396c868724a81581a01c77f60292c4c8d18394dc592e869aac298b85a01478718c96bc8893019c7c79e7048b24294e03a04c39e10a8ebd09c8859c9419e08a96aca90f8598bc396d0292ec48d1819c64983110834c29c40b8154392d0a92dc88910b850cf965109e5c694e01a04c1873068aa548c2979c8c39a9869a04e8540398bc19e70287344a040394dc39aa049a74a98b838154196c84928d090b0f9c5c98b18692ec29c805a044192e848f0449c8839c8c18b1089a94685401a01c59a70a8b1c4a04017d64182a187f54698b81a03437f5848edcca01059c7c5834828734289283892459aa0296c449c8818d0c596c8296bc690f81a02c3834069e5c49498d853c392e828f042a0283a03419a9848724894c878d0478f0048b1c28928190f439e5848b0c898b039c4c97f58292dc68d101a02c18b1849a7c805cda853c196b8696c42a0281a01439e4069a944a01039c7c38ef869e5c27d60190f41873027f54498b018d0c39a9829664e9c705a01c18f002870cc9850d94d419e582833c681485a01418b10696bc4a01019c7c18b1829e346a0081892417f4889a7489870b8d0c19680c9a94290b8d814c19a28c833489c5879c7439a58a7f54280b97904d392e0292dc494c858d0459e2869694a94d01891c596b8496a4881407852499e40496bc29c70390ec3834029a14c9488d9c7419a10c8b0c68148398a4387284871c8988098534386f8e9a7c68530580d559e384833c48518b94c458b10492dc29c70190ec19a6889e34488e0f9c1c996b82922d28148198a419e402831cc7d583853418ef82968ca90e83891c38710a8ef44852877d545872829a44a9480d813c79e28492c489c5859c6439e382833c29c407813497b6027f4c47d5818d0419e2049e34290e81891c18ec8c8b0c48140594c439288e8324a9858b987499a7069a7c49c3879c6419e1048ef428d00388ecd9e08496ac49810d9c5c39e282870ca8530190bcb96b028a7d49870994c4192d047f4c290691890499e202969489c5839c2c78ee868b0c28d00190dc596a069664c988079c5c19a6869a7c289181989439e1029a744814037d5419e08296ac29c207813c59a20a833449c5819c1c79628e9a6469c503987c792d027f3c88910594bc39a70492c4698885989418b00696a44814019c4c3871869a04a8500d90c4992b88968c89c385
      (by decide +kernel) (by omega) (by omega)
  exact block 6736 206
      0xa62c28560198ec1a6084a6044a0a01a4641a6282930c6a4505a0945a2706a27c49c98ba45c39e88a8f24698e83894c1a62029ac4881701a44c596f82a61c295005a014da280283644a45839504392f8a87542a09838924d8b4029eac489407a45c1a6082a604298e8198acd9eb028734c855859cbc5a2686a27c289483911c396c8c8b3c4a458195041930089e34ea0981816c3931028f04c982138d3418f282836429cb0798bcb9ab0a930c48d287a44c3a27049eac289481911c18f1888f2449cb8594f4796e0896d4aa4501816c196b0e9abc88528fa4345836048b3c28d303893c79e20e9ea4485583a44c18730c8b34695001893499ad029e8c8854898554587486930c2a4403a08c3a2702874c4894058c3599e9868f2428d301910c79ab8883548855819cbc19ea049e74a9118198c4983602a26449cb83a41c5874089ea42a4401a08c19ac84a2348a0707a434392e0c9e9469cb05a02cb93006968d08d285a4045a2682874c2a028ba07c596e84a22c89cb818554383014a24c6a088198dc19ea028b34489403a43418f186a26429c20f893c5874849ac448d1899cac59ac829abc6a4203a014b9e9848f1c4a0803855419ab08a24469ca07816439aa0a873c889401a414396e829e8c69cb03910c5a240696d488d283a404392e8a8b342a4201a07c38728c9e944a0801a41c1874827f6c294d0b81641835849aac8a0705
      (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a254573_R1.H1 := by
  intro h1 h2
  have aux (n : ℕ) :
      (0 < a n ∧ (a n = 1 → n ∈ ({0, 1, 4, 6, 10, 11, 23} : Finset ℕ))) ∧
      (n ∉ ({0, 1, 2, 4, 6, 8, 10, 11, 12, 15, 17, 23, 30, 46, 146} : Finset ℕ) →
        ∃ x y z r s t : ℕ, x ≠ r ∧ 0 < z ∧ 0 < t ∧
        x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = n ∧
        r*(r+1) + s*(3*s+1)/2 + t*(3*t-1)/2 = n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 592
      · exact small n hn
      have make (q : ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 9*a^2 + b^2 + 3*c^2 = 3*(n:ℤ)+1 ∧
          (((a+c)%2 = 1 ∧ 4*b^2 < 9*(a-c)^2) ∨
           ((b+c)%2 = 1 ∧ (b+3*c)^2 < 36*a^2))) :
          ∃ x y z r s t : ℕ, x ≠ r ∧ 0 < z ∧ 0 < t ∧
          x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = n ∧
          r*(r+1) + s*(3*s+1)/2 + t*(3*t-1)/2 = n := by
        obtain ⟨u,v,w,hu,hv,hw,e,hs⟩ := q
        exact rotate n u v w hu hv hw e hs
      have st : ∃ x y z r s t : ℕ, x ≠ r ∧ 0 < z ∧ 0 < t ∧
          x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2 = n ∧
          r*(r+1) + s*(3*s+1)/2 + t*(3*t-1)/2 = n := by
        by_cases hmid : n < 6942
        · exact make (medium n (by omega) hmid)
        by_cases hpow : 1024 ∣ 3*n+1
        · obtain ⟨k,hk⟩ := hpow
          have hl : 3*n+1 = 1024*(3*(k/3)+1) := by omega
          exact make (power_lift hl (ih (k/3) (by omega)).1.1)
        by_cases hf : ∀ p : ℕ, p.Prime → 3 < p → ¬ p^2 ∣ 3*n+1
        · exact make (by_interval n (h1 (3*n+1) (by omega) (by omega) hpow hf))
        push Not at hf
        obtain ⟨p,hp,hgt,hd⟩ := hf
        obtain ⟨m,hlt,e,hodd,h3⟩ := square_factor hp hgt hd
        have he : 3*(n:ℤ)+1 = (p:ℤ)^2 * (3*(m:ℤ)+1) := by exact_mod_cast e
        by_cases hb : m ∈ ({0, 1, 2, 4, 6, 8, 10, 11, 12, 15, 17, 23, 30, 46, 146} : Finset ℕ)
        · -- For base 8 the multiplier 3m+1 is 25. Divide out 25 first.
          by_cases hm : m = 8
          · have hd5 : 5^2 ∣ 3*n+1 := by
              refine ⟨p^2, ?_⟩
              rw [e,hm]
              ring
            obtain ⟨j,hj,ej,hj2,hj3⟩ := square_factor (by decide : Nat.Prime 5) (by decide) hd5
            have hjb : j ∉ ({0, 1, 2, 4, 6, 8, 10, 11, 12, 15, 17, 23, 30, 46, 146} : Finset ℕ) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              omega
            apply odd_scale j n 5 (by decide) hj2 hj3 _ ((ih j hj).2 hjb)
            exact_mod_cast ej
          have hD : 3*m+1 ∈ ({1, 4, 7, 13, 19, 31, 34, 37, 46, 52, 70, 91, 139, 439} : Finset ℕ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢
            omega
          have h := h2 (3*m+1) hD p hp hgt (by omega)
          rw [← e] at h
          obtain ⟨u,v,w,hu,hw,eq,hs⟩ := h
          exact make (caps n u v w hu hw eq hs)
        exact odd_scale m n p (by omega) hodd h3 he ((ih m hlt).2 hb)
      refine ⟨?_, fun _ => st⟩
      obtain ⟨x,y,z,r,s,t,hne,_,_,e,f⟩ := st
      exact two_triples n x y z r s t e f (Or.inl (fun h => hne (congrArg Prod.fst h)))
  exact fun n => (aux n).1

end OMA.R_oeis_a254573_R1_H1_R1
