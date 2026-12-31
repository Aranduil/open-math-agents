import OMAReductions.R_oeis_a394957_R1_H2_R2_H2_R2
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An effective per-span bound for balanced collisions in Pascal's triangle
Source: https://oeis.org/A394957, F. Huber's question on nonlocal collisions.
Credit: @mikkolaaks0
We use the equal-gap inequalities of @para1lel, PR #265035.

Write x=t+d and let m be one of the last three indices i+d-r.
Choose r so that v=x²-x-2m is 1 modulo 3. After clearing, m divides
a product of d factors of the form x+h or x+h+m. Pairing each with
x-1-h replaces it modulo m by v-h(h+1), nonzero by the choice of r.
Every replacement has absolute value at most d². This gives both
a size bound and a smoothness test on m for every possible collision.
The remaining tasks are finite for each d, even when the central
parameter t grows without an a priori bound.
-/
namespace OMA.R_oeis_a394957_R1_H2_R2_H2_R2_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a394957.R1.H2.R2.H2.R3.lean

-- The common denominator argument in the next two lemmas is adapted
-- from @adamtaheri, reduction oeis-a394957.R1.H2.R2.H2.R3.
private theorem select_scale (n i d r : ℕ) (hr : r ≤ d) :
    n.choose (i+r) * (i+1).ascFactorial d =
      n.choose i * ((n-i).descFactorial r * (i+r+1).ascFactorial (d-r)) := by
  have h := Nat.choose_mul (n := n) (k := i+r) (s := i) (by omega)
  rw [Nat.choose_symm_add, Nat.add_sub_cancel_left] at h
  have he : (i+1).ascFactorial d =
      (i+1).ascFactorial r * (i+r+1).ascFactorial (d-r) := by
    rw [show i+r+1 = i+1+r by omega, Nat.ascFactorial_mul_ascFactorial,
      Nat.add_sub_of_le hr]
  rw [he, Nat.ascFactorial_eq_factorial_mul_choose i r,
    Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ = (n.choose (i+r) * (i+r).choose r) * r.factorial *
        (i+r+1).ascFactorial (d-r) := by ring
    _ = _ := by rw [h]; ring

private theorem select_cleared (n i d a b : ℕ) (hi : i ≤ n) (ha : a ≤ d) (hb : b ≤ d)
    (he : n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+b)) :
    (i+1).ascFactorial d + (n-i).descFactorial d =
      (n-i).descFactorial a * (i+a+1).ascFactorial (d-a) +
      (n-i).descFactorial b * (i+b+1).ascFactorial (d-b) := by
  have h := congrArg (fun z => z * (i+1).ascFactorial d) he
  rw [add_mul, add_mul, select_scale n i d d le_rfl, select_scale n i d a ha,
    select_scale n i d b hb, Nat.sub_self, Nat.ascFactorial_zero, mul_one,
    ← mul_add, ← mul_add] at h
  exact Nat.mul_left_cancel (Nat.choose_pos hi) h


private theorem select_reverse (x k : ℕ) :
    (x+k).descFactorial k = (x+1).ascFactorial k := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose]

-- The factor indexed by d-r occurs in every tail starting before it.
private theorem select_hit (i d a r : ℕ) (h : a+r < d) :
    i+d-r ∣ (i+a+1).ascFactorial (d-a) := by
  have hs : (i+a+1).ascFactorial (d-a) =
      (i+a+1).ascFactorial (d-a-r-1) * (i+d-r).ascFactorial (1+r) := by
    rw [show i+d-r = i+a+1+(d-a-r-1) by omega, Nat.ascFactorial_mul_ascFactorial,
      show d-a-r-1+(1+r) = d-a by omega]
  rw [hs, ← Nat.ascFactorial_mul_ascFactorial]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (show i+d-r ∣ (i+d-r).ascFactorial 1 by simp [Nat.ascFactorial_succ]) _) _

-- With two exceptional factors, their product difference factors again.
private theorem select_pair (u m t r : ℕ) (hm : u+1 = m+r) :
    (u+t+2).ascFactorial 2 =
      u.ascFactorial 2 + (t+2)*(t+1+2*r) + m*(2*(t+2)) := by
  calc
    _ = u.ascFactorial 2 + (t+2)*(t+1+2*(u+1)) := by
      norm_num [Nat.ascFactorial_succ] <;> ring
    _ = _ := by rw [hm]; ring

private theorem select_dvd (n i d a t r : ℕ) (hd : 7 ≤ d) (ha : 0 < a) (had : a+a ≤ d)
    (hn : n = 2*(i+d)+t) (hr : r ≤ 2)
    (he : n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+d-a)) :
    (i+d-r ∣ (i+(t+d)+1).ascFactorial d) ∨
    (i+d-r ∣ (i+(t+d)+2).ascFactorial (d-1) * (t+1)) ∨
    (i+d-r ∣ (i+(t+d)+3).ascFactorial (d-2) * (t+2) * (t+1+2*r)) := by
  let m := i+d-r
  rw [show i+d-a = i+(d-a) by omega] at he
  have h := select_cleared n i d a (d-a) (by omega) (by omega) (by omega) he
  have hl : m ∣ (i+1).ascFactorial d := by
    simpa only [Nat.add_zero, Nat.sub_zero] using select_hit i d 0 r (by omega)
  have hb : m ∣ (n-i).descFactorial a * (i+a+1).ascFactorial (d-a) :=
    dvd_mul_of_dvd_right (select_hit i d a r (by omega)) _
  have hrev : (n-i).descFactorial d = (i+(t+d)+1).ascFactorial d := by
    rw [show n-i = i+(t+d)+d by omega, select_reverse]
  by_cases hsmall : r < a
  · left
    rw [← hrev]
    have hs : m ∣ (i+1).ascFactorial d + (n-i).descFactorial d := by
      rw [h]
      exact dvd_add hb (dvd_mul_of_dvd_right (select_hit i d (d-a) r (by omega)) _)
    have hh := Nat.dvd_sub hs hl
    rwa [Nat.add_sub_cancel_left] at hh
  have cut (k : ℕ) (hk : k ≤ d) :
      (n-i).descFactorial (d-k) = (i+(t+d)+k+1).ascFactorial (d-k) := by
    rw [show n-i = i+(t+d)+k+(d-k) by omega, select_reverse]
  have front (k : ℕ) (hk : k ≤ d) :
      (n-i).descFactorial d =
        (i+(t+d)+1).ascFactorial k * (i+(t+d)+k+1).ascFactorial (d-k) := by
    rw [hrev, show i+(t+d)+k+1 = i+(t+d)+1+k by omega,
      Nat.ascFactorial_mul_ascFactorial, Nat.add_sub_of_le hk]
  have diff (e : ℕ)
      (hs : (n-i).descFactorial d =
        (n-i).descFactorial (d-a) * (i+(d-a)+1).ascFactorial (d-(d-a)) + e) : m ∣ e := by
    have h' : (i+1).ascFactorial d + e =
        (n-i).descFactorial a * (i+a+1).ascFactorial (d-a) := by omega
    have hh := Nat.dvd_sub hb hl
    rwa [← h', Nat.add_sub_cancel_left] at hh
  right
  rcases (show a = 1 ∨ a = 2 by omega) with h1 | h2
  · left
    subst a
    apply diff
    rw [front 1 (by omega), cut 1 (by omega), show d-(d-1) = 1 by omega,
      show i+(d-1)+1 = i+d by omega, show i+(t+d)+1+1 = i+(t+d)+2 by omega]
    rw [show (i+(t+d)+1).ascFactorial 1 = i+(t+d)+1 by simp [Nat.ascFactorial_succ],
      show (i+d).ascFactorial 1 = i+d by simp [Nat.ascFactorial_succ]]
    ring
  · right
    subst a
    let w := (i+(t+d)+3).ascFactorial (d-2)
    have hs : m ∣ w*(t+2)*(t+1+2*r) + m*(2*w*(t+2)) := by
      apply diff
      rw [front 2 (by omega), cut 2 (by omega), show d-(d-2) = 2 by omega,
        show i+(t+d)+2+1 = i+(t+d)+3 by omega,
        show i+(t+d)+1 = i+(d-2)+1+t+2 by omega,
        select_pair (i+(d-2)+1) m t r (by dsimp only [m]; omega)]
      dsimp only [w]
      ring
    have hm : m ∣ m*(2*w*(t+2)) := ⟨_, rfl⟩
    have hh := Nat.dvd_sub hs hm
    rwa [Nat.add_sub_cancel] at hh

/- The displayed witness is a multiple of u modulo m. The two bounds
let us discard a row before evaluating any binomial coefficients. -/
private theorem not_pronic (v h : ℤ) (hv : v % 3 = 1) : v ≠ h*(h+1) := by
  intro he
  rw [he, Int.mul_emod, Int.add_emod] at hv
  rcases (show h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2 by omega) with hh|hh|hh <;>
    norm_num [hh] at hv

private theorem pair_small (x m d u : ℕ) (v : ℤ)
    (hv : v % 3 = 1) (hl : -(d : ℤ) ≤ v) (hu : v ≤ (d : ℤ)^2)
    (he : (x : ℤ)^2 - x = v + 2*m)
    (h : ℤ) (h₁ : 1 - (d : ℤ) ≤ h) (h₂ : h < (d : ℤ))
    (hf : (u : ℤ) = x + h ∨ (u : ℤ) = x + h + m) :
    (∃ z b c : ℤ, z = (u : ℤ)*b + m*c ∧ z ≠ 0 ∧ z.natAbs ≤ (d^2)^1) ∧
    (∀ p : ℕ, p.Prime → p ∣ u → p ∣ m → p ≤ d^2) := by
  let z := v - h*(h+1)
  have hn : z ≠ 0 := sub_ne_zero.mpr (not_pronic v h hv)
  have hp : 0 ≤ h*(h+1) := by
    rcases le_or_gt 0 h with hh|hh
    · exact mul_nonneg hh (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hq : h*(h+1) ≤ (d : ℤ)^2 - d := by
    nlinarith only [mul_nonneg (show 0 ≤ (d : ℤ)-1-h by omega)
      (show 0 ≤ (d : ℤ)+h by omega)]
  have hs : z.natAbs ≤ d^2 := by
    have hu' : v ≤ ((d^2 : ℕ) : ℤ) := by push_cast; exact hu
    have hq' : h*(h+1) ≤ ((d^2 : ℕ) : ℤ) - d := by push_cast; exact hq
    unfold z
    omega
  have hz : ∃ b c : ℤ, z = (u : ℤ)*b + m*c := by
    refine ⟨(x : ℤ)-1-h, ?_⟩
    rcases hf with eq|eq
    · refine ⟨-2, ?_⟩
      rw [eq]
      unfold z
      linear_combination -he
    · refine ⟨-2-((x : ℤ)-1-h), ?_⟩
      rw [eq]
      unfold z
      linear_combination -he
  obtain ⟨b,c,hz⟩ := hz
  refine ⟨⟨z,b,c,hz,hn,by simpa using hs⟩, ?_⟩
  intro p _ hpu hpm
  have hpz : (p : ℤ) ∣ z := by
    rw [hz]
    exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpu) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpm) _)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpz))).trans hs

private theorem pair_mul {m d u w j k : ℕ}
    (hu : (∃ z b c : ℤ, z = (u : ℤ)*b + m*c ∧ z ≠ 0 ∧ z.natAbs ≤ (d^2)^j) ∧
      (∀ p : ℕ, p.Prime → p ∣ u → p ∣ m → p ≤ d^2))
    (hw : (∃ z b c : ℤ, z = (w : ℤ)*b + m*c ∧ z ≠ 0 ∧ z.natAbs ≤ (d^2)^k) ∧
      (∀ p : ℕ, p.Prime → p ∣ w → p ∣ m → p ≤ d^2)) :
    (∃ z b c : ℤ, z = ((u*w : ℕ) : ℤ)*b + m*c ∧ z ≠ 0 ∧ z.natAbs ≤ (d^2)^(j+k)) ∧
      (∀ p : ℕ, p.Prime → p ∣ u*w → p ∣ m → p ≤ d^2) := by
  obtain ⟨⟨z,b,c,hz,hn,hl⟩,hu⟩ := hu
  obtain ⟨⟨Z,B,C,hZ,hN,hL⟩,hw⟩ := hw
  refine ⟨⟨z*Z,b*B,(u : ℤ)*b*C + c*Z,?_,mul_ne_zero hn hN,?_⟩, ?_⟩
  · push_cast
    rw [hz,hZ]
    ring
  · rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul hl hL
  · intro p pr hp hpm
    rcases pr.dvd_mul.mp hp with h|h
    · exact hu p pr h hpm
    · exact hw p pr h hpm

private theorem pair_asc (x m d s k : ℕ) (v : ℤ)
    (hv : v % 3 = 1) (hl : -(d : ℤ) ≤ v) (hu : v ≤ (d : ℤ)^2)
    (he : (x : ℤ)^2 - x = v + 2*m)
    (hlo : m+x < s+d) (hhi : s+k ≤ m+x+d) :
    (∃ z b c : ℤ, z = (s.ascFactorial k : ℤ)*b + m*c ∧ z ≠ 0 ∧ z.natAbs ≤ (d^2)^k) ∧
    (∀ p : ℕ, p.Prime → p ∣ s.ascFactorial k → p ∣ m → p ≤ d^2) := by
  induction k with
  | zero =>
    simp only [Nat.ascFactorial_zero, Nat.cast_one, pow_zero]
    refine ⟨⟨1,1,0,by simp,by decide,by decide⟩, ?_⟩
    exact fun p hp h _ => (hp.not_dvd_one h).elim
  | succ k ih =>
    rw [Nat.ascFactorial_succ, mul_comm]
    have h := pair_small x m d (s+k) v hv hl hu he ((s : ℤ)+k-x-m)
      (by omega) (by omega) (Or.inr (by omega))
    exact pair_mul (ih (by omega)) h

private theorem apply_pair {d m u : ℕ} (hm : m ∣ u)
    (hu : (∃ z b c : ℤ, z = (u : ℤ)*b + m*c ∧ z ≠ 0 ∧ z.natAbs ≤ (d^2)^d) ∧
      (∀ p : ℕ, p.Prime → p ∣ u → p ∣ m → p ≤ d^2)) :
    m ≤ (d^2)^d ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ d^2 := by
  obtain ⟨⟨z,b,c,hz,hn,hl⟩,h⟩ := hu
  refine ⟨?_, fun p hp hpm => h p hp (hpm.trans hm) hpm⟩
  have hmz : (m : ℤ) ∣ z := by
    rw [hz]
    exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hm) _) (dvd_mul_right _ _)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hmz))).trans hl

/-- A fixed span gives a finite search. In fact one of the last three
indices is small and has no prime divisor greater than the squared span. -/
theorem equal_gap_bound (n i d a t : ℕ) (hd : 7 ≤ d) (ha : 0 < a) (had : a+a ≤ d)
    (hn : n = 2*(i+d)+t) (hrow : n+1 < 3*(i+d))
    (hlo : n+(d-2*a)+2 ≤ (t+d)^2) (hhi : (t+d)^2 ≤ n+(d-1)^2+2)
    (he : n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+d-a)) :
    n < 3*((d^2)^d+2) ∧ (∃ r : ℕ, r ≤ 2 ∧
      (((t : ℤ)+d)^2 - (t+d : ℕ) - 2*↑(i+d-r)) % 3 = 1 ∧
      i+d-r ≤ (d^2)^d ∧ ∀ p : ℕ, p.Prime → p ∣ i+d-r → p ≤ d^2) := by
  let x := t+d
  let w : ℤ := (x : ℤ)^2 - x - 2*↑(i+d)
  obtain ⟨r, hr, hw⟩ : ∃ r : ℕ, r ≤ 2 ∧ (w + 2*r) % 3 = 1 := by
    by_cases h : w % 3 = 1
    · exact ⟨0, by decide, by omega⟩
    by_cases h' : w % 3 = 2
    · exact ⟨1, by decide, by omega⟩
    exact ⟨2, by decide, by omega⟩
  let m := i+d-r
  let v : ℤ := w + 2*r
  have eq : (x : ℤ)^2 - x = v + 2*m := by unfold v w m; omega
  have hx : (x : ℤ)^2 = ((t+d : ℕ)^2 : ℕ) := by
    unfold x
    push_cast
    rfl
  have hL : -(d : ℤ) ≤ v := by
    have e : x = t+d := rfl
    unfold m at eq
    omega
  have hU : v ≤ (d : ℤ)^2 := by
    have hb : (↑((d-1)^2 : ℕ) : ℤ) - d + 6 ≤ (d : ℤ)^2 := by
      rw [Nat.cast_pow, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
      have hdz : 7 ≤ (d : ℤ) := by omega
      nlinarith
    have e : x = t+d := rfl
    unfold m at eq
    omega
  have key : m ≤ (d^2)^d ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ d^2 := by
    rcases select_dvd n i d a t r hd ha had hn hr he with h|h|h
    · exact apply_pair h (pair_asc x m d (i+x+1) d v hw hL hU eq
        (by unfold m; omega) (by unfold m; omega))
    · have h₁ := pair_asc x m d (i+x+2) (d-1) v hw hL hU eq
        (by unfold m; omega) (by unfold m; omega)
      have h₂ := pair_small x m d (t+1) v hw hL hU eq (1-(d : ℤ))
        (by omega) (by omega) (Or.inl (by unfold x; omega))
      have h₃ := pair_mul h₁ h₂
      rw [show d-1+1 = d by omega] at h₃
      exact apply_pair h h₃
    · have h₁ := pair_asc x m d (i+x+3) (d-2) v hw hL hU eq
        (by unfold m; omega) (by unfold m; omega)
      have h₂ := pair_small x m d (t+2) v hw hL hU eq (2-(d : ℤ))
        (by omega) (by omega) (Or.inl (by unfold x; omega))
      have h₃ := pair_small x m d (t+1+2*r) v hw hL hU eq (1+2*(r : ℤ)-d)
        (by omega) (by omega) (Or.inl (by unfold x; omega))
      have h₄ := pair_mul (pair_mul h₁ h₂) h₃
      rw [show d-2+1+1 = d by omega] at h₄
      exact apply_pair h h₄
  have hm := key.1
  unfold m at hm
  refine ⟨by omega, r, hr, ?_, key⟩
  rw [← Nat.cast_add]
  change ((x : ℤ)^2 - x - 2*m) % 3 = 1
  rw [eq, add_sub_cancel_right]
  exact hw

/-- Unit outer gaps, i.e. equal first differences. -/
def H1 : Prop :=
  ∀ n i d t : ℕ, 400 < n → 7 ≤ d → n = 2*(i+d)+t → n+1 < 3*(i+d) →
    n+(d-2)+2 ≤ (t+d)^2 → (t+d)^2 ≤ n+(d-1)^2+2 →
    n < 3*((d^2)^d+2) →
    (∃ r : ℕ, r ≤ 2 ∧ (((t : ℤ)+d)^2 - (t+d : ℕ) - 2*↑(i+d-r)) % 3 = 1 ∧
      i+d-r ≤ (d^2)^d ∧ ∀ p : ℕ, p.Prime → p ∣ i+d-r → p ≤ d^2) →
    n.choose i + n.choose (i+d) = n.choose (i+1) + n.choose (i+d-1) →
    ∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2)

/-- Equal longer outer blocks, including the case of coincident middle indices. -/
def H2 : Prop :=
  ∀ n i d a t : ℕ, 400 < n → 7 ≤ d → 2 ≤ a → a+a ≤ d →
    n = 2*(i+d)+t → n+1 < 3*(i+d) →
    n+(d-2*a)+2 ≤ (t+d)^2 → (t+d)^2 ≤ n+(d-1)^2+2 →
    n < 3*((d^2)^d+2) →
    (∃ r : ℕ, r ≤ 2 ∧ (((t : ℤ)+d)^2 - (t+d : ℕ) - 2*↑(i+d-r)) % 3 = 1 ∧
      i+d-r ≤ (d^2)^d ∧ ∀ p : ℕ, p.Prime → p ∣ i+d-r → p ≤ d^2) →
    n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+d-a) →
    ∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2)

theorem main : H1 → H2 → OMA.R_oeis_a394957_R1_H2_R2_H2_R2.H2 := by
  intro single blocks n i d a t hn hd ha had hrow hj hL hU he
  obtain ⟨hb,hp⟩ := equal_gap_bound n i d a t hd ha had hrow hj hL hU he
  rcases (show a = 1 ∨ 2 ≤ a by omega) with h|h
  · subst a
    exact single n i d t hn hd hrow hj hL hU hb hp he
  · exact blocks n i d a t hn hd h had hrow hj hL hU hb hp he

end OMA.R_oeis_a394957_R1_H2_R2_H2_R2_H2_R1
