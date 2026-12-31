import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2

/-!
# The regular row obstruction, separating finite weights and fixed powers

In the square case, write B = a². Removing the initial factor B from
the difference of rows, keep four terms modulo B⁴. Multiplication by
a cubic in B gives a multiple of B⁴ that is odd and has magnitude
strictly less than B⁴ throughout this window. This is the four-layer
calculation of xg15 using the row series of o4 and xg7's formal root.

The other powers split into the finite weight checks, the range of
the fixed-power interpolation identities, and the residual H4. The
larger threshold at power six accommodates the size of that identity.
-/


namespace RegularSquare
open Finset

lemma first (a r : ℕ) (ha : 127 ≤ a) (hr : 4 ≤ r)
    (h : (∑ i ∈ range (r+1), (r.choose i*a^i)^2) ≡
      (∑ i ∈ range (r+1+1), ((r+1).choose i*a^i)^2) [MOD a^(2*(r+1))]) :
    let d (i : ℕ) := ((r+1).choose i:ℤ)^2 - (r.choose i:ℤ)^2
    let q := (a:ℤ)^2
    q^4 ∣ d 1+q*d 2+q^2*d 3+q^3*d 4 := by
  intro d q
  let f (i : ℕ) := q^i*d (i+1)
  have eq : (∑ i ∈ range (r+1+1), (((r+1).choose i:ℤ)*(a:ℤ)^i)^2) -
      (∑ i ∈ range (r+1), ((r.choose i:ℤ)*(a:ℤ)^i)^2) = q*∑ i ∈ range (r+1), f i := by
    have ex : (∑ i ∈ range (r+1), ((r.choose i:ℤ)*(a:ℤ)^i)^2) =
        ∑ i ∈ range (r+1+1), ((r.choose i:ℤ)*(a:ℤ)^i)^2 := by
      rw [sum_range_succ _ (r+1)]; simp
    rw [ex,← sum_sub_distrib, sum_range_succ' _ (r+1), mul_sum]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_pow, sub_self, add_zero]
    refine sum_congr rfl fun i _ => ?_
    dsimp [f,d,q]
    rw [pow_succ]
    ring
  have hd := Nat.modEq_iff_dvd.mp h
  push_cast at hd
  rw [eq, pow_mul] at hd
  have hd' : q^5 ∣ q*∑ i ∈ range (r+1), f i := (pow_dvd_pow q (by omega : 5 ≤ r+1)).trans hd
  have hq : q ≠ 0 := by
    by_contra! hc
    have : a = 0 := by simpa [q] using hc
    omega
  rw [show q^5 = q*q^4 by ring] at hd'
  have ht := (mul_dvd_mul_iff_left hq).mp hd'
  have endd : q^4 ∣ ∑ i ∈ range (r+1-4), f (4+i) := by
    exact dvd_sum fun i _ => dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [show r+1=4+(r+1-4) by omega,sum_range_add] at ht
  have low := (dvd_add_left endd).mp ht
  norm_num [sum_range_succ,f] at low
  exact low

lemma poly (x q v w : ℤ) (h3 : 12*v = x^2*(x-1)^2*(2*x-1))
    (h4 : 72*w = x^2*(x-2)^2*(x-1)^3)
    (h : q^4 ∣ 2*x+1+q*x^3+q^2*v+q^3*w) :
    q^4 ∣ 9*(2048*x+1024-128*q-48*q^2-25*q^3) := by
  let c0 : ℤ := 9216
  let c1 : ℤ := -4608*x^2+2304*x-1152
  let c2 : ℤ := 1536*x^4-960*x^2+864*x-432
  let c3 : ℤ := -448*x^6-480*x^5+848*x^4-72*x^3-484*x^2+450*x-225
  have e0 : c0*(2*x+1) = 9*(2048*x+1024) := by dsimp [c0]; ring
  have e1 : c1*(2*x+1)+c0*x^3 = -9*128 := by dsimp [c0,c1]; ring
  have e2 : c2*(2*x+1)+c1*x^3+c0*v = -9*48 := by
    dsimp [c0,c1,c2]; linear_combination 768*h3
  have e3 : c3*(2*x+1)+c2*x^3+c1*v+c0*w = -9*25 := by
    dsimp [c0,c1,c2,c3]
    linear_combination (-384*x^2+192*x-96)*h3+128*h4
  obtain ⟨k,hk⟩ := h
  refine ⟨k*(c0+q*c1+q^2*c2+q^3*c3)-
    (c1*w+c2*v+c3*x^3+q*(c2*w+c3*v)+q^2*c3*w),?_⟩
  linear_combination (c0+q*c1+q^2*c2+q^3*c3)*hk-e0-q*e1-q^2*e2-q^3*e3

lemma digits (r : ℕ) (hr : 4 ≤ r) :
    let d (i : ℕ) := ((r+1).choose i:ℤ)^2-(r.choose i:ℤ)^2
    let x : ℤ := r
    d 1 = 2*x+1 ∧ d 2 = x^3 ∧ 12*d 3 = x^2*(x-1)^2*(2*x-1) ∧
      72*d 4 = x^2*(x-2)^2*(x-1)^3 := by
  intro d x
  have eq (n k : ℕ) : (k.factorial:ℤ)^2*(n.choose k:ℤ)^2 = (n.descFactorial k:ℤ)^2 := by
    rw [← mul_pow, Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have aux (n : ℕ) (hn : 4 ≤ n) :
      4*(n.choose 2:ℤ)^2 = ((n:ℤ)*(n-1))^2 ∧
      36*(n.choose 3:ℤ)^2 = ((n:ℤ)*(n-1)*(n-2))^2 ∧
      576*(n.choose 4:ℤ)^2 = ((n:ℤ)*(n-1)*(n-2)*(n-3))^2 := by
    have h2 := eq n 2
    have h3 := eq n 3
    have h4 := eq n 4
    norm_num [Nat.descFactorial_succ,Nat.factorial,Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n)] at h2 h3 h4
    exact ⟨by linarith only [h2],by linarith only [h3],by linarith only [h4]⟩
  obtain ⟨u,v,w⟩ := aux r hr
  obtain ⟨u',v',w'⟩ := aux (r+1) (by omega)
  push_cast at u' v' w'
  dsimp [d,x]
  refine ⟨by simp; ring,?_,?_,?_⟩
  · linarith only [u,u']
  · linarith only [v,v']
  · linarith only [w,w']

lemma even_contra (q x : ℤ) (hq : 16129 ≤ q) (hx : 0 ≤ x) (hu : x ≤ 4096*q^2)
    (odd : Odd q) (h : q^4 ∣ 9*(2048*x+1024-128*q-48*q^2-25*q^3)) : False := by
  have hp : 0 < q := by linarith
  have hp' : 1 ≤ q^2 := by nlinarith
  have abs : |9*(2048*x+1024-128*q-48*q^2-25*q^3)| < q^4 := by
    rw [abs_lt]
    constructor <;> linarith only [hx,hu,hp,hp',hq,
      mul_le_mul_of_nonneg_right hq hp.le,mul_le_mul_of_nonneg_right hq (sq_nonneg q),
      mul_le_mul_of_nonneg_right hq (show 0 ≤ q^3 by positivity)]
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs,abs_of_pos (by positivity : 0 < q^4)]
    exact abs)
  obtain ⟨k,hk⟩ := odd.pow (n:=3)
  omega

theorem square (a r : ℕ) (ha : 127 ≤ a) (ho : Odd a) (hr : a ≤ r)
    (hu : r+1 < 128*(a+1)^4*2^4) :
    let D (k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^2
    ¬ D r ≡ D (r+1) [MOD a^(2*(r+1))] := by
  intro D h
  have up : r ≤ 4096*(a^2)^2 := by
    have t := Nat.pow_le_pow_left (by omega : 10*(a+1) ≤ 11*a) 4
    linarith only [hu,t,show 0 ≤ a^4 by positivity]
  have e := first a r ha (by omega) h
  obtain ⟨e1,e2,e3,e4⟩ := digits r (by omega)
  dsimp only at e e1 e2 e3 e4
  rw [e1,e2] at e
  have oh : Odd (a:ℤ) := by
    obtain ⟨u,hu⟩ := ho
    exact ⟨u,by exact_mod_cast hu⟩
  exact even_contra ((a:ℤ)^2) r (by exact_mod_cast (by nlinarith : 16129 ≤ a^2))
    (by positivity) (by exact_mod_cast up) (oh.pow) (poly _ _ _ _ e3 e4 e)

end RegularSquare

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2_H3_R1
open Finset

/-- Finite weights at the low powers, including the sextic bridge. -/
def H1 : Prop :=
  let D (a l k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^l
  ∀ a l r : ℕ, 127 ≤ a → Odd a → 3 ≤ l → l ≤ 6 →
    (a ≤ 1001 ∨ (l = 6 ∧ a ≤ 1349)) →
    l < 128*a → a ≤ r → r+1 < 128*(a+1)^4*l^4 → a^l ∣ (r+1)^l-r^l →
    ¬ D a l r ≡ D a l (r+1) [MOD a^(l*(r+1))]

/-- Fixed powers at larger weights. -/
def H2 : Prop :=
  let D (a l k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^l
  ∀ a l r : ℕ, 1003 ≤ a → Odd a → 3 ≤ l → l ≤ 7 →
    (l ≠ 6 ∨ 1351 ≤ a) →
    l < 128*a → a ≤ r → r+1 < 128*(a+1)^4*l^4 → a^l ∣ (r+1)^l-r^l →
    ¬ D a l r ≡ D a l (r+1) [MOD a^(l*(r+1))]

/-- The first 500 odd weights above one, at the higher powers. -/
def H3 : Prop :=
  let D (a l k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^l
  ∀ a l r : ℕ, 3 ≤ a → Odd a → a ≤ 1001 → 7 ≤ l →
    l < 128*a → a ≤ r → r+1 < 128*(a+1)^4*l^4 → a^l ∣ (r+1)^l-r^l →
    ¬ D a l r ≡ D a l (r+1) [MOD a^(l*(r+1))]

/-- The remaining regular window. -/
def H4 : Prop :=
  let D (a l k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^l
  ∀ a l r : ℕ, 1003 ≤ a → Odd a → 8 ≤ l →
    l < 128*a → a ≤ r → r+1 < 128*(a+1)^4*l^4 → a^l ∣ (r+1)^l-r^l →
    ¬ D a l r ≡ D a l (r+1) [MOD a^(l*(r+1))]

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2.H3 := by
  intro low fixed high remaining a l r ha ho hl reg lim hr hu hd
  obtain ⟨k,hk⟩ := ho
  have odd : Odd a := ⟨k,hk⟩
  by_cases sq : l = 2
  · subst l
    exact RegularSquare.square a r (by omega) odd hr hu
  by_cases small : a ≤ 1001
  · by_cases big : 7 ≤ l
    · exact high a l r ha odd small big lim hr hu hd
    · exact low a l r (by omega) odd (by omega) (by omega) (.inl small) lim hr hu hd
  have large : 1003 ≤ a := by omega
  by_cases big : 8 ≤ l
  · exact remaining a l r large odd big lim hr hu hd
  by_cases bridge : l = 6 ∧ a ≤ 1349
  · exact low a l r (by omega) odd (by omega) (by omega) (.inr bridge) lim hr hu hd
  exact fixed a l r large odd (by omega) (by omega) (by omega) lim hr hu hd

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2_H3_R1
