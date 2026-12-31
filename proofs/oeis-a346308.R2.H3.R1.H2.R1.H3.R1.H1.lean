import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @sashaMSU for the transfer and the two polynomial estimates below.
-- Reuse the exponent-60 plane cover from @MonMothma1ABY, #403398 and #406291,
-- and the two proofs in #408349 and #408368, including RothPart2 by @ordinarybob.
-- The other reduction branch is not imported by this target. Its necessary
-- definitions and proofs are included here with local namespace names.

namespace PlaneEstimate
open Real Finset
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  ∃ P : Finset (ℤ × ℤ × ℤ), (0,0,0) ∉ P ∧
    ∀ u v z : ℤ, u ≠ 0 → v ≠ 0 →
      (|(u:ℝ)| * |(v:ℝ)| * |u*a+v*b-z|)^60 *
        max (max |(u:ℝ)| |(v:ℝ)|) |(z:ℝ)| < 1 →
      ∃ p ∈ P, p.1*u + p.2.1*v + p.2.2*z = 0

lemma sep_sqrt (d R : ℕ) (hd : Irrational √(d:ℝ)) (h : 0 < √(d:ℝ))
    (h' : √(d:ℝ) ≤ 2) (hr : 0 < R) :
    ∀ i : ℕ, 0 < i → i ≤ R → ∀ z : ℤ, 1/(16*(R:ℝ)) ≤ |i*(1/√(d:ℝ))-z| := by
  intro i hi hi' z
  by_contra! hc
  exact (Nat.not_lt.mpr hi') (OMA.R_oeis_a346308_R2_H3_R1.obstruct hd h h' hi hr
    (z:=z) (hc.trans (div_lt_div_of_pos_right (by norm_num) (by positivity))))

lemma axis_form (d : ℕ) (hd : Irrational √(d:ℝ)) (h : 0 < √(d:ℝ))
    (h' : √(d:ℝ) ≤ 2) (u z : ℤ) (hu : u ≠ 0) (D : ℝ) (hD : 16 ≤ D) :
    1 ≤ D * |(u:ℝ)| * |u*(1/√(d:ℝ))-z| := by
  have hn : 0 < u.natAbs := Int.natAbs_pos.mpr hu
  have h0 (y : ℤ) := sep_sqrt d u.natAbs hd h h' hn _ hn le_rfl y
  have h1 (y : ℤ) : 1 ≤ D * |(u:ℝ)| * |(|(u:ℝ)|) * (1/√(d:ℝ))-y| := by
    have b := (div_le_iff₀ (by positivity : 0 < 16*(u.natAbs:ℝ))).mp (h0 y)
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,mul_comm _ (16*_)] at b
    refine b.trans ?_
    gcongr
  rcases le_total 0 (u:ℝ) with hp|hp
  · have h2 := h1 z
    rw [abs_of_nonneg hp] at h2 ⊢
    exact h2
  · have h2 := h1 (-z)
    rw [abs_of_nonpos hp,Int.cast_neg,show -(u:ℝ)*(1/√(d:ℝ))- -z = -((u:ℝ)*(1/√(d:ℝ))-z) by ring,abs_neg] at h2
    rw [abs_of_nonpos hp]
    exact h2

end PlaneEstimate
namespace PlanePoly

open Real Finset Matrix MvPolynomial
open scoped Classical

-- Geometry adapted from an earlier draft by @MonMothma1ABY for this
-- step. The auxiliary-polynomial method goes back to Schmidt. See
-- J.-H. Evertse, On the quantitative subspace theorem, arXiv:1008.2268,
-- Section 6, and Notes on Diophantine Approximation, Theorem 10.1.2.
--
-- We construct a pair of integral directions in each thin box,
-- select widely spaced heights, count the high weight monomials,
-- and construct an integral polynomial annihilating those terms
-- in the basis of the three linear forms. To apply the rational
-- point lemma, we then extract a minimal parameter exponent after
-- taking an affine section. Only the two polynomial estimates below
-- are assumed.
--
-- H1 is a coefficient bound on real boxes. Rescale to a unit cube,
-- then set every variable outside the desired exponent's support
-- to zero. At most S variables remain. Expand in tensor products
-- of Chebyshev polynomials of total degree at most S. Orthogonality
-- bounds each expansion coefficient by 2^S B. There are at most
-- binom(2S,S) such products and each has coefficient norm at most
-- 3^S by the Chebyshev recurrence. Finally use that a nonzero
-- integer coefficient has magnitude at least one.
def H1 : Prop :=
  ∀ (m S : ℕ) (P : MvPolynomial (Fin m × Fin 3) ℤ) (r : Fin m → ℝ) (B : ℝ),
    P.totalDegree ≤ S → (∀ i, 0 < r i) →
    (∀ x : Fin m × Fin 3 → ℝ, (∀ i, |x (i,0)| ≤ 1 ∧ |x (i,1)| ≤ 1 ∧ |x (i,2)| ≤ r i) →
      |aeval x P| ≤ B) →
    ∀ e ∈ P.support, ∏ i, r i ^ e (i,2) ≤ 2^(6*S)*B

-- H2 is the ordinary rational-point form of Roth's lemma. For a
-- related Lean result see RothPart2.roth_lemma in the proof of
-- mo-67057.R1.H2. Take eta=1/100000 and enlarge B to dominate
-- both the inverse degree ratio and 21 times its height exponent.
-- Here the plane-to-point argument and denominator estimate are
-- proved explicitly. No logarithmic height of a polynomial over a
-- rational function field is needed.
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ B : ℕ, 0 < B ∧
    ∀ (P : MvPolynomial (Fin m) ℤ) (d : Fin m → ℕ) (p : Fin m → ℚ),
      P ≠ 0 → (∀ i, 0 < d i) → (∀ i j, i < j → B*d j ≤ d i) →
      (∀ e ∈ P.support, (∀ i, e i ≤ d i) ∧ (P.coeff e).natAbs ≤ 2^(20*∑ i, d i)) →
      (∀ i, 2^(B*∑ j, d j) < (p i).den ^ d i) →
      ∃ e ∈ (aeval (fun i => X i + C (p i)) P).support,
        (∑ i, (e i:ℝ) / (d i:ℝ)) < 1/100000

lemma denominator_dvd (a b : ℤ) (ha : a ≠ 0) :
    a ∣ ((-(b:ℚ)/a).den:ℤ)*b := by
  let r := -(b:ℚ) / a
  have h : (r.num:ℚ) / r.den = -(b:ℚ) / a := r.num_div_den
  have e := (div_eq_div_iff (by exact_mod_cast r.den_ne_zero)
      (by exact_mod_cast ha)).mp h
  refine ⟨-r.num,?_⟩
  have he : (r.den:ℚ)*b = a*(-(r.num:ℚ)) := by linarith
  change (r.den:ℤ) * b = a * (-r.num)
  exact_mod_cast he

lemma large_ratio (x t : Fin 3 → ℤ) (ht : x ⬝ᵥ t = 1) (n : ℕ) (hn : 0 < n)
    (hx : ∃ i, (2:ℝ)^n ≤ |(x i:ℝ)|) :
    ∃ i j : Fin 3, i ≠ j ∧ x i ≠ 0 ∧ 2^n ≤ (-(x j:ℚ)/x i).den^2 := by
  obtain ⟨i,hi⟩ := hx
  have h : 2^n ≤ (x i).natAbs := by
    have hh : (2:ℤ)^n ≤ |x i| := by exact_mod_cast hi
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have h1 : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
  have hnz : x i ≠ 0 := by intro e;rw [e,Int.natAbs_zero] at h;omega
  let q := fun j => (-(x j:ℚ)/x i).den
  have qi : q i = 1 := by
    unfold q
    rw [neg_div,div_self (by exact_mod_cast hnz)]
    norm_num
  let D := ∏ j, q j
  have dp : 0 < D := prod_pos fun j _ => Rat.den_pos _
  have div : x i ∣ (D:ℤ) := by
    rw [← mul_one (D:ℤ), ← ht,dotProduct,mul_sum]
    apply dvd_sum
    intro j hj
    obtain ⟨l,hl⟩ := (show q j ∣ D from dvd_prod_of_mem q hj)
    rw [hl,Nat.cast_mul,show (q j:ℤ)*l*(x j*t j) = (q j*x j)*(l*t j) by ring]
    exact dvd_mul_of_dvd_left (denominator_dvd _ _ hnz) _
  have lb := h.trans (Int.natAbs_le_of_dvd_ne_zero div (by exact_mod_cast dp.ne'))
  rw [Int.natAbs_natCast] at lb
  obtain ⟨j,hj,hmax⟩ := exists_max_image (univ.erase i) q
    (by apply card_pos.mp; simp)
  refine ⟨i,j,(mem_erase.mp hj).1.symm,hnz,lb.trans ?_⟩
  unfold D
  rw [← mul_prod_erase _ q (mem_univ i),qi,one_mul]
  calc
    _ ≤ ∏ _k ∈ univ.erase i, q j := prod_le_prod' (fun k hk => hmax k hk)
    _ = _ := by rw [prod_const];simp [q]

-- Choose an affine section of each plane, using a pair of coordinates
-- whose slope already has large reduced denominator.
lemma minors (y z : Fin 3 → ℤ) (i j : Fin 3) (hne : i ≠ j)
    (hi : crossProduct y z i ≠ 0) :
    ∃ l, i ≠ l ∧ j ≠ l ∧ y j*z l-y l*z j ≠ 0 ∧
      crossProduct y z i * (y i*z l-y l*z i) =
        -crossProduct y z j * (y j*z l-y l*z j) := by
  obtain ⟨l,hil,hjl⟩ : ∃ l : Fin 3, i ≠ l ∧ j ≠ l := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  refine ⟨l,hil,hjl,?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals
    simp [crossProduct] at hi ⊢
    constructor
    · intro he
      apply hi
      linarith
    · ring

lemma two_rows (u v a b c d : ℚ) (h : a*d-b*c ≠ 0) (p : ℚ)
    (hp : u*d-v*c = p*(a*d-b*c)) :
    ∃ s t f g q : ℚ, s*a+t*b=1 ∧ f*a+g*b=0 ∧ s*c+t*d=0 ∧ f*c+g*d=1 ∧
      s*u+t*v=p ∧ f*u+g*v=q := by
  refine ⟨d/(a*d-b*c), -c/(a*d-b*c), -b/(a*d-b*c), a/(a*d-b*c),
    -b/(a*d-b*c)*u+a/(a*d-b*c)*v,?_,?_,?_,?_,?_,rfl⟩
  all_goals rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff h]
  all_goals first | ring1 | linarith only [hp]

lemma affine_eval {m : ℕ} (j : Fin m) (s t f g a b p q : ℚ)
    (hp : s*a+t*b=p) (hq : f*a+g*b=q) :
    (C s + C f * X j) * C a + (C t + C g * X j) * C b =
      C p + C q * X j := by
  rw [← hp,← hq]
  simp only [map_add,map_mul]
  ring

lemma graph {m : ℕ} (r : Fin m) (y z : Fin 3 → ℤ)
    (i j : Fin 3) (hne : i ≠ j) (hi : crossProduct y z i ≠ 0) :
    ∃ (l : Fin 3) (s t : MvPolynomial (Fin m) ℚ) (q : ℚ),
      (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧
      (s*C (y j:ℚ)+t*C (z j:ℚ) = 1 ∧ s*C (y l:ℚ)+t*C (z l:ℚ) = X r) ∧
      s*C (y i:ℚ)+t*C (z i:ℚ) = C (-(crossProduct y z j : ℚ)/crossProduct y z i) + C q * X r := by
  obtain ⟨l,hil,hjl,hn,he⟩ := minors y z i j hne hi
  let p := -(crossProduct y z j : ℚ)/crossProduct y z i
  have hn' : (y j:ℚ)*z l-z j*y l ≠ 0 := by rw [mul_comm (z j:ℚ)];exact_mod_cast hn
  have hp : (y i:ℚ)*z l-z i*y l=p*((y j:ℚ)*z l-z j*y l) := by
    unfold p
    rw [div_mul_eq_mul_div,eq_div_iff (by exact_mod_cast hi),mul_comm (z i:ℚ),
      mul_comm (z j:ℚ),mul_comm _ (crossProduct y z i:ℚ)]
    exact_mod_cast he
  obtain ⟨s,t,f,g,q,h1,h2,h3,h4,h5,h6⟩ := two_rows _ _ _ _ _ _ hn' p hp
  refine ⟨l,C s+C f*X r,C t+C g*X r,q,⟨hne,hil,hjl⟩,⟨?_,?_⟩,?_⟩
  · simpa only [map_one,map_zero,zero_mul,add_zero,zero_add,one_mul] using affine_eval r _ _ _ _ _ _ _ _ h1 h2
  · simpa only [map_one,map_zero,zero_mul,add_zero,zero_add,one_mul] using affine_eval r _ _ _ _ _ _ _ _ h3 h4
  · simpa only [p] using affine_eval r _ _ _ _ _ _ _ _ h5 h6

-- Extract a minimal parameter exponent after a triangular substitution.
lemma first_layer {m : ℕ} (s : Finset (Fin m →₀ ℕ)) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ f : (Fin m →₀ ℕ) → MvPolynomial (Fin m) ℚ,
      coeff a (∑ b ∈ s, monomial b 1 * f b) = constantCoeff (f a) := by
  obtain ⟨a,ha,hl⟩ := Finset.exists_minimalFor id s hs
  refine ⟨a,ha,fun f => ?_⟩
  rw [coeff_sum, sum_eq_single_of_mem a ha]
  · rw [coeff_monomial_mul',if_pos le_rfl,tsub_self,one_mul,constantCoeff_eq]
  · intro b hb hba
    rw [coeff_monomial_mul',if_neg (fun e => hba (le_antisymm e (hl hb e)))]

lemma shear_constant {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (p q : Fin m → ℚ)
    (e : Fin m →₀ ℕ) :
    constantCoeff (coeff e (aeval (fun i => X i + C (C (p i) + C (q i) * X i)) P)) =
      coeff e (aeval (fun i => X i + C (p i)) P) := by
  rw [← coeff_map]
  have h : (MvPolynomial.map (constantCoeff : MvPolynomial (Fin m) ℚ →+* ℚ)).comp
        (aeval (R:=ℤ) (fun i => X i + C (C (p i) + C (q i) * X i))).toRingHom =
      (aeval (R:=ℤ) (fun i => X i + C (p i))).toRingHom := by
    ext <;> simp
  exact congrArg (coeff e) (DFunLike.congr_fun h P)

lemma low_layer {m : ℕ} (S : Finset (Fin m →₀ ℕ)) (hs : S.Nonempty)
    (A : (Fin m →₀ ℕ) → MvPolynomial (Fin m) ℤ) (p q : Fin m → ℚ)
    (n : Fin m → ℕ) (D : ℕ)
    (hv : ∀ e : Fin m →₀ ℕ, 100000 * ∑ i, n i * e i < D →
        ∑ a ∈ S, monomial a 1 * coeff e
          (aeval (fun i => X i + C (C (p i) + C (q i) * X i)) (A a)) = 0) :
    ∃ a ∈ S, ∀ e ∈ (aeval (fun i => X i + C (p i)) (A a)).support,
      D ≤ 100000 * ∑ i, n i * e i := by
  obtain ⟨a,ha,hmin⟩ := first_layer S hs
  refine ⟨a,ha,fun e he => ?_⟩
  by_contra! h
  have eq := hmin (fun b => coeff e
    (aeval (fun i => X i + C (C (p i) + C (q i) * X i)) (A b)))
  rw [hv e h,coeff_zero,shear_constant] at eq
  exact (mem_support_iff.mp he) eq.symm

-- Convert a spacing condition on the scales to Roth's height and
-- degree hypotheses. The factor two accounts for the denominator
-- estimate in dimension three.
lemma balanced {m : ℕ} (n d : Fin m → ℕ) (D B : ℕ)
    (hD : 0 < D)
    (hn : ∀ i, 2*B*m+1 ≤ n i)
    (hg : ∀ i j, i < j → B*n i ≤ n j)
    (hd : ∀ i, d i*n i = D)
    (p : Fin m → ℚ) (hp : ∀ i, 2^n i ≤ (p i).den^2) :
    (∀ i, 0 < d i) ∧ (∀ i j, i < j → B*d j ≤ d i) ∧
    (∀ i, 2^(B*∑ j, d j) < (p i).den ^ d i) := by
  have dp : ∀ i, 0 < d i := fun i =>
    Nat.pos_of_ne_zero (fun e => by have hh := hd i;rw [e,zero_mul] at hh;omega)
  refine ⟨dp,?_,?_⟩
  · intro i j h
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n i by have := hn i;omega)
    rw [hd,show B*d j*n i=d j*(B*n i) by ring]
    exact (Nat.mul_le_mul_left _ (hg i j h)).trans_eq (hd j)
  · intro i
    have h : (2*B*m+1) * (∑ j, d j) ≤ m*D := by
      rw [mul_sum]
      calc
        _ ≤ ∑ _j : Fin m, D := sum_le_sum fun j _ =>
          (Nat.mul_le_mul_right _ (hn j)).trans_eq ((Nat.mul_comm _ _).trans (hd j))
        _ = _ := by simp
    have hs : 0 < ∑ j, d j := sum_pos (fun j _ => dp j) ⟨i,mem_univ _⟩
    have hlt : B*(∑ j, d j)*2 < D := by
      apply Nat.lt_of_mul_lt_mul_left (a:=m)
      rw [add_mul,one_mul] at h
      rw [show m*(B*(∑ j, d j)*2) = 2*B*m*(∑ j, d j) by ring]
      omega
    apply lt_of_not_ge
    intro hn'
    have hw := Nat.pow_le_pow_left hn' 2
    have hu := Nat.pow_le_pow_left (hp i) (d i)
    rw [← pow_mul,Nat.mul_comm (n i),hd,← pow_mul,Nat.mul_comm 2] at hu
    rw [← pow_mul,← pow_mul] at hw
    exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hlt).not_ge (hu.trans hw)

lemma low_weight {m : ℕ} (n d : Fin m → ℕ) (D : ℕ) (hD : 0 < D)
    (hd : ∀ i, d i*n i = D) (e : Fin m →₀ ℕ)
    (he : (∑ i, (e i:ℝ) / (d i:ℝ)) < 1/100000) :
    100000 * ∑ i, n i * e i < D := by
  have hd' (i) : (d i:ℝ) * (n i:ℝ) = D := by exact_mod_cast hd i
  have dp : (0:ℝ) < D := by exact_mod_cast hD
  have eq : (∑ i, (e i:ℝ) / (d i:ℝ)) * D = ∑ i, (n i:ℝ) * (e i:ℝ) := by
    rw [sum_mul]
    refine sum_congr rfl (fun i _ => ?_)
    have h : (d i:ℝ) ≠ 0 := left_ne_zero_of_mul ((hd' i).trans_ne dp.ne')
    rw [← hd' i, ← mul_assoc, div_mul_cancel₀ _ h, mul_comm]
  have h := mul_lt_mul_of_pos_right he dp
  rw [eq] at h
  have h' : (100000:ℝ) * ∑ i, (n i:ℝ) * (e i:ℝ) < D := by linarith
  exact_mod_cast h'

lemma log_width (n : ℕ) (U : ℝ) (h : 1 ≤ U) (hh : U ≤ ((2:ℝ)^n)^2166) :
    0 ≤ logb 2 U ∧ logb 2 U ≤ 2166*n := by
  refine ⟨logb_nonneg (by norm_num) h,
    (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith) hh).trans_eq ?_⟩
  rw [← pow_mul, ← Real.rpow_natCast,logb_rpow (by norm_num) (by norm_num)]
  push_cast
  ring

lemma unscale (n : ℕ) (k j : Fin 3) (x y b : ℝ)
    (hy : |y| ≤ if j=k then 1/((2:ℝ)^n)^2 else 2)
    (he : x = y*2^b) :
    |x| ≤ 2 * 2^(b - if j=k then 2*(n:ℝ) else 0) := by
  rw [he,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^b)]
  split_ifs at hy ⊢
  · rw [Real.rpow_sub (by norm_num),show 2*(n:ℝ) = (↑(n*2:ℕ):ℝ) by push_cast;ring,
      Real.rpow_natCast,pow_mul]
    apply (mul_le_mul_of_nonneg_right hy (by positivity : (0:ℝ)≤2^b)).trans
    rw [one_div, inv_mul_eq_div]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · rw [sub_zero]
    gcongr

lemma rows (U V : ℝ) (hu : 0 < U) (hv : 0 < V) (dual : Bool)
    (x : Fin 3 → ℤ) :
    let F := if dual then
        ![((x 0:ℝ)+x 2*(1/√2))*U, ((x 1:ℝ)+x 2*(1/√3))*V, -(x 2:ℝ)/(U*V)]
      else ![(x 0:ℝ)/U, (x 1:ℝ)/V, (x 0*(1/√2)+x 1*(1/√3)-x 2)*(U*V)]
    let G := if dual then
        ![(x 0:ℝ)+x 2*(1/√2), (x 1:ℝ)+x 2*(1/√3), -(x 2:ℝ)]
      else ![(x 0:ℝ), (x 1:ℝ), x 0*(1/√2)+x 1*(1/√3)-x 2]
    let a := logb 2 U
    let b := logb 2 V
    let v := if dual then ![-a,-b,a+b] else ![a,b,-(a+b)]
    ∀ j, G j = F j * 2^(v j) := by
  have u : (2:ℝ)^logb 2 U = U := rpow_logb (by norm_num) (by norm_num) hu
  have v : (2:ℝ)^logb 2 V = V := rpow_logb (by norm_num) (by norm_num) hv
  intro F G a b w j
  cases dual <;> fin_cases j <;>
    simp [G,F,w,a,b,Real.rpow_neg (by norm_num : (0:ℝ)≤2),
      Real.rpow_add (by norm_num : (0:ℝ)<2),u,v] <;> field_simp

-- Exact base-two widths. The two positive scales cancel in the sum
-- of the logarithms, and the pivot supplies the deficit.
lemma weights (n : ℕ) (U V : ℝ) (dual : Bool) (k : Fin 3)
    (hu : 1 ≤ U) (hu' : U ≤ ((2:ℝ)^n)^2166)
    (hv : 1 ≤ V) (hv' : V ≤ ((2:ℝ)^n)^2166) :
    let F := fun x : Fin 3 → ℤ =>
      if dual then
        ![((x 0:ℝ)+x 2*(1/√2))*U, ((x 1:ℝ)+x 2*(1/√3))*V, -(x 2:ℝ)/(U*V)]
      else ![(x 0:ℝ)/U, (x 1:ℝ)/V, (x 0*(1/√2)+x 1*(1/√3)-x 2)*(U*V)]
    let G := fun x : Fin 3 → ℤ =>
      if dual then
        ![(x 0:ℝ)+x 2*(1/√2), (x 1:ℝ)+x 2*(1/√3), -(x 2:ℝ)]
      else ![(x 0:ℝ), (x 1:ℝ), x 0*(1/√2)+x 1*(1/√3)-x 2]
    ∃ w : Fin 3 → ℝ, (∀ j, |w j| ≤ 4334*n) ∧ (∑ j, w j) = -2*n ∧
      ∀ x j, |F x j| ≤ (if j=k then 1/((2:ℝ)^n)^2 else 2) →
        |G x j| ≤ 2*2^(w j) := by
  intro F G
  let a := logb 2 U
  let b := logb 2 V
  let v := if dual then ![-a,-b,a+b] else ![a,b,-(a+b)]
  have hz : ∑ j, v j = 0 := by
    cases dual <;> simp [v,Fin.sum_univ_three]
    ring
  have hbound (j) : |v j| ≤ 4332*(n:ℝ) := by
    have ha := log_width n U hu hu'
    have hb := log_width n V hv hv'
    rw [abs_le]
    cases dual <;> fin_cases j <;> simp [v,a,b] <;> constructor <;> linarith
  refine ⟨fun j => v j - if j=k then 2*(n:ℝ) else 0, ?_, ?_, ?_⟩
  · intro j
    have h := abs_le.mp (hbound j)
    dsimp only
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
  · rw [sum_sub_distrib,hz]
    simp
  · intro x j h
    exact unscale n k j _ _ (v j) h (rows U V (by linarith) (by linarith) dual x j)

-- A finite product of the sets of weak compositions into three parts.
lemma exponent_set {m : ℕ} (d : Fin m → ℕ) :
    ∃ E : Finset (Fin m → Fin 3 → ℕ), ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i := by
  let T := Fintype.piFinset (fun i : Fin m =>
    Fintype.piFinset (fun _ : Fin 3 => range (d i+1)))
  refine ⟨T.filter (fun e => ∀ i, ∑ j, e i j = d i),fun e => ?_⟩
  rw [mem_filter]
  refine and_iff_right_of_imp ?_
  intro he
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Fintype.mem_piFinset.mpr
  intro j
  exact mem_range.mpr (Nat.lt_succ_of_le
    ((single_le_sum (f:=e i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq (he i)))

-- The covariance of distinct blocks vanishes. Cycle the three
-- coordinates of just one block and sum the three equal totals.
lemma zero_mixed {m : ℕ} (d : Fin m → ℕ)
    (E : Finset (Fin m → Fin 3 → ℕ)) (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i)
    (w : Fin m → Fin 3 → ℝ) (D : ℕ)
    (hs : ∀ i, (∑ j, w i j) * d i = -2 * D)
    (i k : Fin m) (hik : i ≠ k) :
    let f := fun i (e : Fin m → Fin 3 → ℕ) => 3*(∑ j, w i j * e i j) + 2*D
    ∑ e ∈ E, f i e * f k e = 0 := by
  intro f
  let T := fun (a : Fin 3) (e : Fin m → Fin 3 → ℕ) (l : Fin m) (j : Fin 3) =>
    if l=i then e l (j+a) else e l j
  have mem (a : Fin 3) (e) (he : e ∈ E) : T a e ∈ E := by
    apply (hE _).mpr
    intro l
    by_cases hl : l=i
    · simp only [T,if_pos hl]
      exact (Equiv.sum_comp (Equiv.addRight a) (e l)).trans ((hE e).mp he l)
    · simp only [T,if_neg hl]
      exact (hE e).mp he l
  have inv (a : Fin 3) (e) : T (-a) (T a e) = e := by
    funext l j
    by_cases hl : l=i <;> simp [T,hl]
  have rotate (a : Fin 3) :
      ∑ e ∈ E, f i e * f k e = ∑ e ∈ E, f i (T a e) * f k e := by
    symm
    apply sum_nbij' (T a) (T (-a)) (mem _) (mem _) (fun e _ => inv a e)
      (fun e _ => by simpa using inv (-a) e)
    intro e _
    have h : f k (T a e) = f k e := by simp only [f,T,if_neg hik.symm]
    rw [h]
  have center (e) (he : e ∈ E) : ∑ a : Fin 3, f i (T a e) = 0 := by
    have cycle (j : Fin 3) : ∑ a : Fin 3, (e i (j+a):ℝ) = d i := by
      exact_mod_cast (Equiv.sum_comp (Equiv.addLeft j) (e i)).trans ((hE e).mp he i)
    unfold f
    simp only [T,if_true,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [sum_comm]
    simp_rw [← mul_sum,cycle,← sum_mul,hs]
    norm_num
    ring
  have h : ∑ _a : Fin 3, ∑ e ∈ E, f i e * f k e = 0 := by
    rw [sum_congr rfl (fun a _ => rotate a),sum_comm]
    exact sum_eq_zero fun e he => by rw [← sum_mul,center e he,zero_mul]
  simpa using h

lemma second_moment {α : Type} {m : ℕ} (E : Finset α) (f : Fin m → α → ℝ)
    (D : ℝ) (h : ∀ i, ∀ e ∈ E, |f i e| ≤ 13004*D)
    (hz : ∀ i k, i ≠ k → ∑ e ∈ E, f i e*f k e = 0) :
    ∑ e ∈ E, (∑ i, f i e)^2 ≤ (m:ℝ)*E.card*(13004*D)^2 := by
  have diagonal (i : Fin m) :
      (∑ k, ∑ e ∈ E, f i e*f k e) ≤ (E.card:ℝ)*(13004*D)^2 := by
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hk => hz i k hk.symm)]
    refine (sum_le_card_nsmul E _ ((13004*D)^2) (fun e he => ?_)).trans_eq (by simp)
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i e he) _
  simp_rw [sq (∑ i, f i _),sum_mul_sum]
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ (E.card*(13004*D)^2) (fun i _ => ?_)).trans_eq ?_
  · rw [sum_comm]
    exact diagonal i
  · simp [mul_assoc]

lemma tail_card {α : Type} {m : ℕ} (E T : Finset α) (ht : T ⊆ E) (f : Fin m → α → ℝ)
    (D : ℝ) (hd : 0 < D) (hm : (8:ℝ)*13004^2 ≤ m)
    (hb : ∀ e ∈ T, (m:ℝ)*D ≤ ∑ i, f i e)
    (h : ∑ e ∈ E, (∑ i, f i e)^2 ≤ (m:ℝ)*E.card*(13004*D)^2) :
    8*T.card ≤ E.card := by
  have lo : (T.card:ℝ)*((m:ℝ)*D)^2 ≤ (m:ℝ)*E.card*(13004*D)^2 := by
    calc
      _ = ∑ _e ∈ T, ((m:ℝ)*D)^2 := by simp
      _ ≤ ∑ e ∈ T, (∑ i, f i e)^2 :=
        sum_le_sum fun e he => pow_le_pow_left₀ (by positivity) (hb e he) _
      _ ≤ ∑ e ∈ E, (∑ i, f i e)^2 :=
        sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := h
  have mp : (0:ℝ) < m := lt_of_lt_of_le (by norm_num) hm
  have h' : 8*(T.card:ℝ) ≤ E.card := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((m:ℝ)*D)^2 by positivity)
    calc
      _ = 8*((T.card:ℝ)*((m:ℝ)*D)^2) := by ring
      _ ≤ 8*((m:ℝ)*E.card*(13004*D)^2) := by gcongr
      _ = 8*13004^2*((m:ℝ)*E.card*D^2) := by ring
      _ ≤ (m:ℝ)*((m:ℝ)*E.card*D^2) := by gcongr
      _ = _ := by ring
  exact_mod_cast h'

lemma count_bad {m : ℕ} (hm : (8:ℝ)*13004^2 ≤ m)
    (n d : Fin m → ℕ) (D : ℕ) (hD : 0 < D) (hd : ∀ i, d i*n i=D)
    (w : Fin m → Fin 3 → ℝ) (hw : ∀ i j, |w i j| ≤ 4334*n i)
    (hw' : ∀ i, (∑ j, w i j) = -2*n i) :
    ∃ E : Finset (Fin m → Fin 3 → ℕ), (∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) ∧
      8*(E.filter (fun e => -(m:ℝ)*D < 3*∑ i, ∑ j, w i j*e i j)).card ≤ E.card := by
  obtain ⟨E,hE⟩ := exponent_set d
  let f := fun i (e : Fin m → Fin 3 → ℕ) => 3*(∑ j, w i j * e i j) + 2*D
  have hnd (i) : (n i:ℝ) * d i = D := by rw [mul_comm];exact_mod_cast hd i
  have hs (i) : (∑ j, w i j)*d i = -2*D := by rw [hw',mul_assoc,hnd]
  have hbound (i) (e) (he : e ∈ E) : |f i e| ≤ 13004*D := by
    have hsum : ∑ j, (e i j:ℝ) = d i := by exact_mod_cast (hE e).mp he i
    have hwgt : |∑ j, w i j * e i j| ≤ 4334*D := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ j, 4334*(n i:ℝ)*e i j := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (e i j))]
          exact mul_le_mul_of_nonneg_right (hw i j) (by positivity)
        _ = _ := by rw [← mul_sum,hsum,mul_assoc,hnd]
    unfold f
    rw [abs_le] at hwgt ⊢
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) D]
  refine ⟨E,hE,tail_card E _ (filter_subset _ _) f D (by positivity) hm ?_
    (second_moment E f D hbound (zero_mixed d E hE w D hs))⟩
  intro e he
  have hh := (mem_filter.mp he).2
  unfold f
  rw [sum_add_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

-- A product of entries of the involution has four rational
-- coordinates. Clear six per factor and bound each integer separately.
lemma multiply_entry (a b : ℝ) (ha : a^2 = 1/2) (hb : b^2 = 1/3)
    (x : ℝ) (hx : x = 0 ∨ x = 1 ∨ x = -1 ∨ x = a ∨ x = b)
    (u : Fin 4 → ℤ) (B : ℕ) (hu : ∀ j, (u j).natAbs ≤ B) :
    let r := ![(1:ℝ),a,b,a*b]
    ∃ v : Fin 4 → ℤ, (∀ j, (v j).natAbs ≤ 6*B) ∧
      6*x*(∑ j, (u j:ℝ)*r j) = ∑ j, (v j:ℝ)*r j := by
  intro r
  have h (c : ℤ) (i : Fin 4) (hc : c.natAbs ≤ 6) : (c*u i).natAbs ≤ 6*B := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hc (hu i)
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by simp,by simp⟩
  · refine ⟨fun j => 6*u j,fun j => h _ _ (by decide),?_⟩
    rw [mul_one,mul_sum]
    exact sum_congr rfl fun j _ => by push_cast;ring
  · refine ⟨fun j => -6*u j,fun j => h _ _ (by decide),?_⟩
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by push_cast;ring
  · refine ⟨![3*u 1,6*u 0,3*u 3,6*u 2],?_,?_⟩
    · intro j
      fin_cases j <;> exact h _ _ (by decide)
    simp [r,Fin.sum_univ_succ]
    linear_combination 6*((u 1:ℝ)+(u 3:ℝ)*b)*ha
  · refine ⟨![2*u 2,2*u 3,6*u 0,6*u 1],?_,?_⟩
    · intro j
      fin_cases j <;> exact h _ _ (by decide)
    simp [r,Fin.sum_univ_succ]
    linear_combination 6*((u 2:ℝ)+(u 3:ℝ)*a)*hb

lemma product_entries {α : Type} (s : Finset α)
    (a b : ℝ) (ha : a^2 = 1/2) (hb : b^2 = 1/3)
    (x : α → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1 ∨ x i = a ∨ x i = b) :
    let r := ![(1:ℝ),a,b,a*b]
    ∃ v : Fin 4 → ℤ, (∀ j, (v j).natAbs ≤ 6^s.card) ∧
      6^s.card * (∏ i ∈ s, x i) = ∑ j, (v j:ℝ)*r j := by
  intro r
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨![1,0,0,0],?_,?_⟩
    · intro j; fin_cases j <;> simp
    · simp [r,Fin.sum_univ_succ]
  | @insert i s hi ih =>
    obtain ⟨u,hu,e⟩ := ih
    obtain ⟨v,hv,f⟩ := multiply_entry a b ha hb (x i) (hx i) u _ hu
    refine ⟨v,?_,?_⟩
    · rw [card_insert_of_notMem hi,pow_succ']
      exact hv
    rw [card_insert_of_notMem hi,pow_succ',prod_insert hi]
    refine Eq.trans ?_ f
    rw [← e]
    ring
lemma involution (a b : ℝ) (dual : Bool) :
    let G := fun x : Fin 3 → ℝ =>
      if dual then ![x 0+x 2*a,x 1+x 2*b,-x 2]
      else ![x 0,x 1,x 0*a+x 1*b-x 2]
    ∃ A : Fin 3 → Fin 3 → ℝ,
      (∀ j k, A j k = 0 ∨ A j k = 1 ∨ A j k = -1 ∨ A j k = a ∨ A j k = b) ∧
      ∀ x j, x j = ∑ k, A j k * G x k := by
  intro G
  cases dual
  · refine ⟨![![1,0,0],![0,1,0],![a,b,-1]],?_,?_⟩
    · intro j k; fin_cases j <;> fin_cases k <;> simp
    · intro x j; fin_cases j <;> simp [G,Fin.sum_univ_three]; ring
  · refine ⟨![![1,0,a],![0,1,b],![0,0,-1]],?_,?_⟩
    · intro j k; fin_cases j <;> fin_cases k <;> simp
    · intro x j; fin_cases j <;> simp [G,Fin.sum_univ_three] <;> ring

lemma words {m : ℕ} (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) (a : E) :
    let T := Σ i : Fin m, Σ j : Fin 3, Fin (a.val i j)
    Fintype.card T = ∑ i, d i ∧
    (∀ x : Fin m → Fin 3 → ℝ, (∏ i, ∏ j, x i j ^ a.val i j) =
      ∏ t : T, x t.1 t.2.1) ∧
    ∃ f : (T → Fin 3) → E, ∀ u (x : Fin m → Fin 3 → ℝ),
      (∏ t : T, x t.1 (u t)) = ∏ i, ∏ j, x i j ^ (f u).val i j := by
  intro T
  have ha := (hE _).mp a.property
  refine ⟨?_,?_,?_⟩
  · simp [T,Fintype.card_sigma,ha]
  · intro x
    simp [T,Fintype.prod_sigma]
  let b := fun (u : T → Fin 3) (i : Fin m) (j : Fin 3) =>
    ∑ t : T, if t.1=i ∧ u t=j then 1 else (0:ℕ)
  have mem (u) : b u ∈ E := by
    apply (hE _).mpr
    intro i
    unfold b
    rw [sum_comm]
    have he (t : T) :
        (∑ j : Fin 3, if t.1=i ∧ u t=j then 1 else (0:ℕ)) = if t.1=i then 1 else 0 := by
      by_cases h : t.1=i <;> simp [h]
    simp_rw [he]
    unfold T
    rw [Fintype.sum_sigma]
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [Fintype.card_sigma,ha]
    · intro l _ hl
      simp [hl]
  refine ⟨fun u => ⟨b u,mem u⟩,fun u x => ?_⟩
  change _ = ∏ i, ∏ j, x i j ^ b u i j
  unfold b
  simp_rw [← prod_pow_eq_pow_sum]
  have swap (i : Fin m) :
      (∏ j, ∏ t : T, x i j ^ (if t.1=i ∧ u t=j then 1 else (0:ℕ))) =
        ∏ t : T, ∏ j, x i j ^ (if t.1=i ∧ u t=j then 1 else (0:ℕ)) := prod_comm
  simp_rw [swap]
  rw [prod_comm]
  apply prod_congr rfl
  intro t _
  rw [prod_eq_single_of_mem t.1 (mem_univ _)]
  · rw [prod_eq_single_of_mem (u t) (mem_univ _)]
    · simp
    · intro j _ hj
      simp [hj.symm]
  · intro i _ hi
    simp [hi.symm]
-- Sum all the words with the same output exponents.
lemma reindex_words {β α : Type} [Fintype α] [Fintype β] (f : α → β)
    (c : α → Fin 4 → ℤ) (r : Fin 4 → ℝ) (B : ℕ)
    (h : ∀ a j, (c a j).natAbs ≤ B) :
    ∃ L : β → Fin 4 → ℤ, (∀ b j, (L b j).natAbs ≤ Fintype.card α * B) ∧
      ∀ M : β → ℝ, ∑ a, (∑ j, (c a j:ℝ)*r j)*M (f a) =
        ∑ b, (∑ j, (L b j:ℝ)*r j)*M b := by
  let U := fun b => univ.filter (fun a => f a = b)
  refine ⟨fun b j => ∑ a ∈ U b, c a j, ?_,fun M => ?_⟩
  · intro b j
    have h' : |∑ a ∈ U b, c a j| ≤ ((Fintype.card α:ℤ)*B) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _a ∈ U b, (B:ℤ) := sum_le_sum fun a _ =>
          by rw [← Int.natCast_natAbs]; exact_mod_cast h a j
        _ = ((U b).card:ℤ)*B := by simp
        _ ≤ _ := by gcongr;exact card_le_univ _
    rw [← Int.natCast_natAbs] at h'
    exact_mod_cast h'
  rw [← sum_fiberwise univ f]
  refine sum_congr rfl fun b _ => ?_
  change (∑ a ∈ U b, (∑ j, (c a j:ℝ)*r j)*M (f a)) =
    (∑ j, (↑(∑ a ∈ U b, c a j):ℝ)*r j)*M b
  push_cast
  simp_rw [sum_mul]
  rw [sum_comm (s:=univ) (t:=U b)]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

lemma expand_one {m : ℕ} (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) (dual : Fin m → Bool) (a : E) :
    let S := ∑ i, d i
    let r := fun j => ![(1:ℝ),1/√2,1/√3,1/√2*(1/√3)] j / 6^S
    let G := fun (i : Fin m) (x : Fin 3 → ℝ) =>
      if dual i then ![x 0+x 2*(1/√2), x 1+x 2*(1/√3), -x 2]
      else ![x 0, x 1, x 0*(1/√2)+x 1*(1/√3)-x 2]
    let M := fun (a : E) (x : Fin m → Fin 3 → ℝ) => ∏ i, ∏ j, x i j ^ a.val i j
    ∃ L : E → Fin 4 → ℤ, (∀ b j, (L b j).natAbs ≤ 18^S) ∧
      ∀ x, M a x = ∑ b, (∑ j, (L b j:ℝ)*r j)*M b (fun i => G i (x i)) := by
  intro S r G M
  let T := Σ i : Fin m, Σ j : Fin 3, Fin (a.val i j)
  obtain ⟨hc,hx,f,hf⟩ := words d E hE a
  change Fintype.card T = S at hc
  choose A hA hrow using fun i => involution (1/√2) (1/√3) (dual i)
  let g := fun (t : T) k => A t.1 t.2.1 k
  have ha : ((1:ℝ)/√2)^2=1/2 := by rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)]
  have hb : ((1:ℝ)/√3)^2=1/3 := by rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)]
  have word (u : T → Fin 3) : ∃ c : Fin 4 → ℤ, (∀ j, (c j).natAbs ≤ 6^S) ∧
      (∏ t, g t (u t)) = ∑ j, (c j:ℝ) * r j := by
    obtain ⟨c,hc',e⟩ := product_entries univ _ _ ha hb
      (fun t : T => g t (u t)) (fun t => hA _ _ _)
    rw [card_univ,hc] at hc' e
    refine ⟨c,hc',?_⟩
    unfold r
    simp_rw [← mul_div_assoc _ _ ((6:ℝ)^S),← sum_div]
    rw [eq_div_iff (by positivity),mul_comm]
    exact e
  choose c hcoeff eq using word
  obtain ⟨L,hL,he⟩ := reindex_words f c r _ hcoeff
  refine ⟨L,fun b j => (hL b j).trans_eq ?_,fun x => ?_⟩
  · rw [Fintype.card_fun,Fintype.card_fin,hc,← mul_pow]
    rfl
  rw [← he]
  have row (t : T) : x t.1 t.2.1 = ∑ k, g t k * G t.1 (x t.1) k :=
    hrow t.1 _ _
  unfold M
  rw [hx x]
  simp_rw [row]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [prod_mul_distrib, eq u,hf u (fun i => G i (x i))]
lemma basis_change :
  ∀ (m : ℕ) (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ)),
    (∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) →
    ∀ dual : Fin m → Bool,
    let G := fun (i : Fin m) (x : Fin 3 → ℝ) =>
      if dual i then ![x 0+x 2*(1/√2), x 1+x 2*(1/√3), -x 2]
      else ![x 0, x 1, x 0*(1/√2)+x 1*(1/√3)-x 2]
    let M := fun (a : E) (x : Fin m → Fin 3 → ℝ) => ∏ i, ∏ j, x i j ^ a.val i j
    ∃ (L : E → E → Fin 4 → ℤ) (r : Fin 4 → ℝ),
      (∀ b a j, (L b a j).natAbs ≤ 18^(∑ i, d i)) ∧ (∀ j, |r j| ≤ 4) ∧
      ∀ a x, M a x = ∑ b, (∑ j, (L b a j:ℝ)*r j)*M b (fun i => G i (x i)) := by
  intro m d E hE dual G M
  let S := ∑ i, d i
  let r := fun j => ![(1:ℝ),1/√2,1/√3,1/√2*(1/√3)] j / 6^S
  choose L hL eval using expand_one d E hE dual
  refine ⟨fun b a => L a b,r,fun b a j => hL a b j,?_,eval⟩
  intro j
  have h6 : (1:ℝ) ≤ 6^S := one_le_pow₀ (by norm_num)
  have h2 : (1:ℝ)/√2 ≤ 1 := (div_le_one (by positivity)).mpr (by norm_num)
  have h3 : (1:ℝ)/√3 ≤ 1 := (div_le_one (by positivity)).mpr (by norm_num)
  have h : |![(1:ℝ),1/√2,1/√3,1/√2*(1/√3)] j| ≤ 1 := by
    fin_cases j
    · exact abs_one.le
    · exact (abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/√2)).le.trans h2
    · exact (abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/√3)).le.trans h3
    · exact (abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/√2*(1/√3))).le.trans
        (mul_le_one₀ h2 (by positivity) h3)
  unfold r
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 6^S),div_le_iff₀ (by positivity)]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f47d9cb68cd48e51a110c0080777a3c559eb208e/proofs/mo-67057.R1.H2.lean#L40-L109 (via LTS Wiki)
lemma siegel_lemma {M N : ℕ} (L : Fin M → Fin N → ℤ) (A B : ℕ)
    (hA : ∀ i j, (L i j).natAbs ≤ A)
    (hcard : (2 * N * A * B + 1) ^ M < (B + 1) ^ N) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, (x j).natAbs ≤ B) ∧
      ∀ i : Fin M, ∑ j : Fin N, L i j * x j = 0 := by
  classical
  -- Map `y : Fin N → Fin (B + 1)` to `Fin M → Fin (2 * N * A * B + 1)` by shifting by `N * A * B`.
  let S := N * A * B
  have hsum_bound : ∀ (y : Fin N → Fin (B + 1)) (i : Fin M),
      0 ≤ (∑ j : Fin N, L i j * (y j : ℤ)) + (S : ℤ) ∧
      (∑ j : Fin N, L i j * (y j : ℤ)) + (S : ℤ) < (2 * S + 1 : ℤ) := by
    intro y i
    have habs : (∑ j : Fin N, L i j * (y j : ℤ)).natAbs ≤ S := by
      calc (∑ j : Fin N, L i j * (y j : ℤ)).natAbs
          ≤ ∑ j : Fin N, (L i j * (y j : ℤ)).natAbs := by
            have := Finset.abs_sum_le_sum_abs (f := fun j : Fin N => L i j * (y j : ℤ)) Finset.univ
            exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using this)
        _ = ∑ j : Fin N, (L i j).natAbs * (y j : ℕ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ ≤ ∑ _j : Fin N, A * B := by
            refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hA i j) (Nat.lt_succ_iff.mp (y j).isLt)
        _ = N * (A * B) := by simp
        _ = S := by simp [S, mul_assoc]
    have hle1 : -(S : ℤ) ≤ ∑ j : Fin N, L i j * (y j : ℤ) := by
      have := neg_abs_le (∑ j : Fin N, L i j * (y j : ℤ))
      have h1 : |∑ j : Fin N, L i j * (y j : ℤ)| ≤ (S : ℤ) := by
        simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr habs
      linarith
    have hle2 : ∑ j : Fin N, L i j * (y j : ℤ) ≤ (S : ℤ) := by
      have := le_abs_self (∑ j : Fin N, L i j * (y j : ℤ))
      have h1 : |∑ j : Fin N, L i j * (y j : ℤ)| ≤ (S : ℤ) := by
        simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr habs
      linarith
    omega
  let f : (Fin N → Fin (B + 1)) → (Fin M → Fin (2 * S + 1)) := fun y i =>
    ⟨((∑ j : Fin N, L i j * (y j : ℤ)) + (S : ℤ)).toNat, by
      have hb := hsum_bound y i
      omega⟩
  have hlt : Fintype.card (Fin M → Fin (2 * S + 1)) < Fintype.card (Fin N → Fin (B + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    have h2S : 2 * S + 1 = 2 * N * A * B + 1 := by simp [S, mul_assoc]
    rw [h2S]
    exact hcard
  obtain ⟨y₁, y₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  refine ⟨fun j => (y₁ j : ℤ) - (y₂ j : ℤ), ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hne
    funext j
    have hj := hall j
    exact Fin.ext (by omega)
  · intro j
    dsimp only
    have h1 := (y₁ j).isLt
    have h2 := (y₂ j).isLt
    omega
  · intro i
    have hi : (f y₁ i).val = (f y₂ i).val := congrArg Fin.val (congrFun hfeq i)
    dsimp only [f] at hi
    have hb1 := hsum_bound y₁ i
    have hb2 := hsum_bound y₂ i
    have hsum_eq : ∑ j : Fin N, L i j * (y₁ j : ℤ) = ∑ j : Fin N, L i j * (y₂ j : ℤ) := by
      omega
    calc ∑ j : Fin N, L i j * ((y₁ j : ℤ) - (y₂ j : ℤ))
        = ∑ j : Fin N, (L i j * (y₁ j : ℤ) - L i j * (y₂ j : ℤ)) := by
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j : Fin N, L i j * (y₁ j : ℤ)) - ∑ j : Fin N, L i j * (y₂ j : ℤ) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hsum_eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f47d9cb68cd48e51a110c0080777a3c559eb208e/proofs/mo-67057.R1.H2.lean#L115-L132 (via LTS Wiki)
lemma siegel_lemma_half {M N : ℕ} (L : Fin M → Fin N → ℤ) (A : ℕ)
    (hN : 0 < N) (hMN : 2 * M ≤ N) (hA : ∀ i j, (L i j).natAbs ≤ A) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, (x j).natAbs ≤ 2 * N * A + 1) ∧
      ∀ i : Fin M, ∑ j : Fin N, L i j * x j = 0 := by
  let B := 2 * N * A + 1
  apply siegel_lemma L A B hA
  have hB1 : 1 ≤ B := by omega
  have h1 : 2 * N * A * B + 1 ≤ B * B := by
    dsimp [B]
    nlinarith
  have h2 : (2 * N * A * B + 1) ^ M ≤ B ^ (2 * M) := by
    calc (2 * N * A * B + 1) ^ M
        ≤ (B * B) ^ M := Nat.pow_le_pow_left h1 M
      _ = (B ^ 2) ^ M := by rw [sq]
      _ = B ^ (2 * M) := by rw [← pow_mul]
  have h3 : B ^ (2 * M) ≤ B ^ N := Nat.pow_le_pow_right hB1 hMN
  have h4 : B ^ N < (B + 1) ^ N := Nat.pow_lt_pow_left (Nat.lt_succ_self B) (by omega)
  omega

lemma card_exponents {m : ℕ} (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) :
    0 < Fintype.card E ∧ Fintype.card E ≤ 8^(∑ i, d i) := by
  have mem : (fun i => ![d i,0,0]) ∈ E := (hE _).mpr (by simp [Fin.sum_univ_three])
  refine ⟨Fintype.card_pos_iff.mpr ⟨_,mem⟩,?_⟩
  have small (e : E) (i : Fin m) (j : Fin 3) : e.val i j < 2^(d i) :=
    ((single_le_sum (f:=e.val i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq
      ((hE _).mp e.property i)).trans_lt Nat.lt_two_pow_self
  let f : E → ((i : Fin m) → Fin 3 → Fin (2^(d i))) :=
    fun e i j => ⟨e.val i j,small e i j⟩
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (funext fun i => funext fun j =>
      congrArg Fin.val (congrFun (congrFun h i) j))
  refine (Fintype.card_le_of_injective f inj).trans_eq ?_
  rw [Fintype.card_pi,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul,Nat.mul_comm,pow_mul]
  rfl

lemma kernel_vector {α β : Type} [Fintype α] [Fintype β]
    (L : α → β → ℤ) (S : ℕ) (hs : 0 < S)
    (hm : 2*Fintype.card α ≤ Fintype.card β)
    (hn : 0 < Fintype.card β) (hn' : Fintype.card β ≤ 8^S)
    (h : ∀ i j, (L i j).natAbs ≤ 18^S) :
    ∃ x : β → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, (x j).natAbs ≤ 2^(20*S)) ∧
      ∀ i, ∑ j, L i j * x j = 0 := by
  let u := Fintype.equivFin α
  let v := Fintype.equivFin β
  obtain ⟨z,⟨j,hj⟩,hz,he⟩ := siegel_lemma_half (fun i j => L (u.symm i) (v.symm j))
    (18^S) hn hm (fun i j => h _ _)
  refine ⟨fun b => z (v b),⟨v.symm j,by simpa⟩,fun j => (hz _).trans ?_,?_⟩
  · have h1 : 1 ≤ Fintype.card β * 18^S := Nat.mul_pos hn (by positivity)
    calc
      _ ≤ 4*(8^S*18^S) := by nlinarith [Nat.mul_le_mul_right (18^S) hn']
      _ ≤ 4^S*(8^S*18^S) := Nat.mul_le_mul_right _ (le_self_pow₀ (by decide) hs.ne')
      _ = (4*(8*18))^S := by rw [mul_pow,mul_pow]
      _ ≤ (2^20)^S := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [pow_mul]
  · intro i
    have e := he (u i)
    rw [← Equiv.sum_comp v] at e
    simpa only [Equiv.symm_apply_apply] using e
lemma transformed_bound {α : Type} [Fintype α] (S : ℕ) (hs : 0 < S)
    (hcard : Fintype.card α ≤ 8^S)
    (L : α → Fin 4 → ℤ) (hL : ∀ a j, (L a j).natAbs ≤ 18^S)
    (P : α → ℤ) (hP : ∀ a, (P a).natAbs ≤ 2^(20*S))
    (r : Fin 4 → ℝ) (hr : ∀ j, |r j| ≤ 4) :
    |∑ j, (↑(∑ a, L a j*P a):ℝ)*r j| ≤ 2^(32*S) := by
  have hsum (j : Fin 4) :
      |(↑(∑ a, L a j*P a):ℝ)| ≤ 8^S*(18^S*2^(20*S)) := by
    push_cast
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _a : α, (18:ℝ)^S*2^(20*S) := by
        refine sum_le_sum fun a _ => ?_
        rw [abs_mul]
        have hl : |(L a j:ℝ)| ≤ 18^S := by
          have u : |L a j| ≤ (18:ℤ)^S := by rw [← Int.natCast_natAbs];exact_mod_cast hL a j
          exact_mod_cast u
        have hp : |(P a:ℝ)| ≤ 2^(20*S) := by
          have u : |P a| ≤ (2:ℤ)^(20*S) := by rw [← Int.natCast_natAbs];exact_mod_cast hP a
          exact_mod_cast u
        gcongr
      _ = (Fintype.card α:ℝ)*(18^S*2^(20*S)) := by simp
      _ ≤ _ := by gcongr; exact_mod_cast hcard
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 4, (8:ℝ)^S*(18^S*2^(20*S))*4 :=
      sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hsum j) (hr j) (abs_nonneg _) (by positivity)
    _ = 16*(8^S*(18^S*(2^20)^S)) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_mul]
      norm_num
      ring
    _ ≤ 16^S*(8^S*(18^S*(2^20)^S)) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hs.ne') (by positivity)
    _ = (16*(8*(18*2^20)))^S := by simp only [mul_pow]
    _ ≤ ((2:ℝ)^32)^S := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := by rw [pow_mul]

lemma rearrange {α γ : Type} [Fintype α]
    (M N : α → γ → ℝ) (L : α → α → Fin 4 → ℤ) (r : Fin 4 → ℝ)
    (he : ∀ a x, M a x = ∑ b, (∑ j, (L b a j:ℝ)*r j)*N b x)
    (P : α → ℤ) (x : γ) :
    ∑ a, (P a:ℝ)*M a x =
      ∑ b, (∑ j, (↑(∑ a, L b a j*P a):ℝ)*r j)*N b x := by
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  push_cast
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
-- There are four integer equations for each forbidden coefficient.
-- The real change of basis gives a polynomial identity on all inputs.
lemma auxiliary {m : ℕ} (d : Fin m → ℕ) (hs : 0 < ∑ i, d i)
    (E : Finset (Fin m → Fin 3 → ℕ)) (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i)
    (w : Fin m → Fin 3 → ℝ) (D : ℕ) (dual : Fin m → Bool)
    (hcount : 8*(E.filter (fun e => -(m:ℝ)*D < 3*∑ i, ∑ j, w i j*e i j)).card ≤ E.card) :
    let G := fun (i : Fin m) (x : Fin 3 → ℝ) =>
      if dual i then ![x 0+x 2*(1/√2), x 1+x 2*(1/√3), -x 2]
      else ![x 0, x 1, x 0*(1/√2)+x 1*(1/√3)-x 2]
    let M := fun (a : E) (x : Fin m → Fin 3 → ℝ) => ∏ i, ∏ j, x i j ^ a.val i j
    ∃ (P : E → ℤ) (R : E → ℝ), (∃ a, P a ≠ 0) ∧
      (∀ a, (P a).natAbs ≤ 2^(20*∑ i, d i)) ∧ (∀ a, |R a| ≤ 2^(32*∑ i, d i)) ∧
      (∀ b, R b ≠ 0 → 3*(∑ i, ∑ j, w i j*b.val i j) ≤ -(m:ℝ)*D) ∧
      (∀ x, ∑ a, (P a:ℝ)*M a x = ∑ b, R b*M b (fun i => G i (x i))) := by
  intro G M
  let B := E.filter (fun e => -(m:ℝ)*D < 3*∑ i, ∑ j, w i j*e i j)
  let inc := fun b : B => (⟨b.val,(mem_filter.mp b.property).1⟩ : E)
  obtain ⟨L,r,hL,hr,he⟩ := basis_change m d E hE dual
  have hsize : 2*Fintype.card (B × Fin 4) ≤ Fintype.card E := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe]
    change 8*B.card ≤ E.card at hcount
    omega
  obtain ⟨hn,hc⟩ := card_exponents d E hE
  obtain ⟨P,hP,hp,hzero⟩ := kernel_vector
    (fun b : B × Fin 4 => fun a => L (inc b.1) a b.2) _ hs hsize hn hc
    (fun b a => hL _ _ _)
  refine ⟨P,fun b => ∑ j, (↑(∑ a, L b a j*P a):ℝ)*r j,hP,hp,
    fun b => transformed_bound _ hs hc (L b) (hL b) P hp r hr,?_,
    rearrange M (fun b x => M b (fun i => G i (x i))) L r he P⟩
  intro b hb
  by_contra! hh
  let bad : B := ⟨b.val,mem_filter.mpr ⟨b.property,hh⟩⟩
  apply hb
  refine sum_eq_zero fun j _ => ?_
  have h : ∑ a, L b a j*P a = 0 := hzero (bad,j)
  rw [h,Int.cast_zero,zero_mul]


-- Bound the polynomial on a real box, then use the coefficient
-- estimate before specializing the two direction parameters.
lemma thin_degree {m : ℕ} (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i)
    (P : E → ℤ) (y z : Fin m → Fin 3 → ℤ) (I : Fin m → Fin 3) :
    let T := fun i j => C (y i j) * X (i,(0:Fin 3)) + C (z i j) * X (i,1)
      + if j=I i then X (i,2) else 0
    let Q := ∑ a : E, C (P a)*∏ i, ∏ j, T i j ^ a.val i j
    Q.totalDegree ≤ ∑ i, d i := by
  intro T Q
  have h (i j) : (T i j).totalDegree ≤ 1 := by
    unfold T
    refine (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans
      (max_le ((totalDegree_mul ..).trans ?_) ((totalDegree_mul ..).trans ?_))) ?_)
    · rw [totalDegree_C,totalDegree_X]
    · rw [totalDegree_C,totalDegree_X]
    · split_ifs <;> simp
  apply totalDegree_finsetSum_le
  intro a _
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd ..).trans (sum_le_sum fun i _ => ?_)
  rw [← (hE _).mp a.property i]
  refine (totalDegree_finsetProd ..).trans (sum_le_sum fun j _ => ?_)
  exact (totalDegree_pow ..).trans (mul_le_of_le_one_right (Nat.zero_le _) (h i j))

lemma thin_projection {m : ℕ} (P : MvPolynomial (Fin m × Fin 3) ℤ)
    (s t : Fin m → MvPolynomial (Fin m) ℚ) (e : Fin m →₀ ℕ) :
    let Y : Fin m × Fin 3 → MvPolynomial (Fin m) (MvPolynomial (Fin m) ℚ) :=
      fun p => ![C (s p.1),C (t p.1), X p.1] p.2
    coeff e (aeval Y P) ≠ 0 → ∃ u ∈ P.support, ∀ i, u (i,2) = e i := by
  intro Y
  by_contra! h
  obtain ⟨hne,hn⟩ := h
  apply hne
  rw [P.as_sum,map_sum,coeff_sum]
  refine sum_eq_zero fun u hu => ?_
  let v : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => u (i,2))
  have hv : v ≠ e := by
    obtain ⟨i,hi⟩ := hn u hu
    exact fun eq => hi (congrArg (fun w : Fin m →₀ ℕ => w i) eq)
  have id : (∏ i, (X i : MvPolynomial (Fin m) (MvPolynomial (Fin m) ℚ)) ^ u (i,2)) =
      monomial v 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_one,one_mul]
    rfl
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three, show ∀ i, Y (i,2) = X i from fun _ => rfl,
    show ∀ i, Y (i,0) = C (s i) from fun _ => rfl,
    show ∀ i, Y (i,1) = C (t i) from fun _ => rfl]
  rw [prod_mul_distrib,id,← mul_assoc]
  have hC : (algebraMap ℤ (MvPolynomial (Fin m) (MvPolynomial (Fin m) ℚ))) (coeff u P) =
      C ((coeff u P : ℤ) : MvPolynomial (Fin m) ℚ) := by simp
  rw [hC]
  simp only [← map_pow,← map_mul,← map_prod]
  rw [C_mul_monomial,coeff_monomial,if_neg hv]

lemma weight_product {m : ℕ} (d : Fin m → ℕ) (a : Fin m → Fin 3 → ℕ)
    (ha : ∀ i, ∑ j, a i j=d i) (D : ℕ) (w x : Fin m → Fin 3 → ℝ)
    (hw : 3*(∑ i, ∑ j, w i j*a i j) ≤ -(m:ℝ)*D)
    (h : ∀ i j, |x i j| ≤ 8*2^(w i j)) :
    |∏ i, ∏ j, x i j ^ a i j| ≤ (8:ℝ)^(∑ i, d i)*2^(-(m:ℝ)*D/3) := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have aux (i) : |∏ j, x i j ^ a i j| ≤
      (8:ℝ)^d i * 2^(∑ j, w i j*a i j) := by
    rw [abs_prod,← ha i,← prod_pow_eq_pow_sum,Real.rpow_sum_of_pos h2,← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => ?_)
    rw [abs_pow,Real.rpow_mul_natCast h2.le,← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
  rw [abs_prod]
  refine (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => aux i)).trans ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,← Real.rpow_sum_of_pos h2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith)) (by positivity)

lemma weight_total {m : ℕ} (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i)
    (D : ℕ) (w x : Fin m → Fin 3 → ℝ) (R : E → ℝ)
    (hr : ∀ a, |R a| ≤ 2^(32*∑ i, d i))
    (hw : ∀ a, R a ≠ 0 → 3*(∑ i, ∑ j, w i j*a.val i j) ≤ -(m:ℝ)*D)
    (h : ∀ i j, |x i j| ≤ 8*2^(w i j)) :
    |∑ a : E, R a * ∏ i, ∏ j, x i j ^ a.val i j| ≤
      2^(38*∑ i, d i)*2^(-(m:ℝ)*D/3) := by
  let S := ∑ i, d i
  have hc : (Fintype.card E:ℝ) ≤ 8^S := by exact_mod_cast (card_exponents d E hE).2
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let b := 2^(32*S)*((8:ℝ)^S*2^(-(m:ℝ)*D/3))
  refine (sum_le_card_nsmul univ _ b ?_).trans ?_
  · intro a _
    by_cases hz : R a = 0
    · rw [hz,zero_mul,abs_zero];unfold b;positivity
    rw [abs_mul]
    exact mul_le_mul (hr a) (weight_product d _ ((hE _).mp a.property) D w x (hw a hz) h)
      (abs_nonneg _) (by positivity)
  · rw [card_univ,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (by unfold b;positivity : 0 ≤ b)).trans_eq ?_
    unfold b S
    rw [show (8:ℝ)=2^3 by norm_num,← pow_mul,show 38*(∑ i, d i) =
        3*(∑ i, d i) + 32*(∑ i, d i) + 3*(∑ i, d i) by omega,pow_add,pow_add]
    ring

lemma inside_row (dual : Bool) (y z : Fin 3 → ℤ) (i j : Fin 3)
    (s t u w : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hu : |u| ≤ 2^w) :
    let G := fun x : Fin 3 → ℝ =>
      if dual then ![x 0+x 2*(1/√2), x 1+x 2*(1/√3), -x 2]
      else ![x 0, x 1, x 0*(1/√2)+x 1*(1/√3)-x 2]
    |G (fun l => y l) j| ≤ 2*2^w → |G (fun l => z l) j| ≤ 2*2^w →
    |G (fun l => (y l:ℝ)*s + (z l:ℝ)*t + if l=i then u else 0) j| ≤ 8*2^w := by
  intro G hy hz
  let a := fun l => (y l:ℝ)
  let b := fun l => (z l:ℝ)
  let c := fun l => if l=i then u else 0
  have eq : G (fun l => (y l:ℝ)*s + (z l:ℝ)*t + if l=i then u else 0) j =
      G a j*s + G b j*t + G c j := by
    change G (fun l => a l*s+b l*t+c l) j = _
    cases dual <;> fin_cases j <;> simp [G] <;> ring
  have hv (l) : |c l| ≤ 2^w := by
    unfold c
    split_ifs
    · exact hu
    · rw [abs_zero];positivity
  have H (l) (x : ℝ) (hx : |x| ≤ 1) : |c l*x| ≤ 2^w := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (hv _)
  have h2 := H 2 (1/√2) (by rw [abs_of_pos (by positivity),div_le_one (by positivity)];norm_num)
  have h3 := H 2 (1/√3) (by rw [abs_of_pos (by positivity),div_le_one (by positivity)];norm_num)
  have h0 := H 0 (1/√2) (by rw [abs_of_pos (by positivity),div_le_one (by positivity)];norm_num)
  have h1 := H 1 (1/√3) (by rw [abs_of_pos (by positivity),div_le_one (by positivity)];norm_num)
  have h4 : |G c j| ≤ 4*2^w := by
    have v0 := hv 0
    have v1 := hv 1
    have v2 := hv 2
    rw [abs_le] at v0 v1 v2 h2 h3 h0 h1 ⊢
    simp only [one_div] at h2 h3 h0 h1
    cases dual <;> fin_cases j <;> simp [G] <;> constructor <;> linarith
  have yy : |G a j*s| ≤ 2*2^w := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans hy
  have zz : |G b j*t| ≤ 2*2^w := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hz
  rw [eq,abs_le]
  rw [abs_le] at yy zz h4
  constructor <;> linarith

lemma large_weight {m : ℕ} (n d : Fin m → ℕ) (D : ℕ) (hD : 0 < D)
    (hm : 0 < m) (hn : ∀ i, 256 ≤ n i) (hd : ∀ i, d i*n i=D)
    (e : Fin m →₀ ℕ) (he : 100000*(∑ i, n i*e i)<D) :
    (2:ℝ)^(6*∑ i, d i) * (2^(38*∑ i, d i)*2^(-(m:ℝ)*D/3)) <
      ∏ i, ((2:ℝ)^(-4334*(n i:ℝ)))^(e i) := by
  have hsum : 256*(∑ i, d i) ≤ m*D := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _i : Fin m, D := sum_le_sum fun i _ =>
        (Nat.mul_le_mul_right _ (hn i)).trans_eq ((Nat.mul_comm _ _).trans (hd i))
      _ = _ := by simp
  have h1 : 256*(∑ i, (d i:ℝ)) ≤ (m:ℝ)*D := by exact_mod_cast hsum
  have h2 : 100000*(∑ i, (n i:ℝ)*e i)<(m:ℝ)*D := by
    exact_mod_cast he.trans_le (Nat.le_mul_of_pos_left D hm)
  have hp : (0:ℝ) < 2 := by norm_num
  simp_rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_sum_of_pos hp]
  rw [← Real.rpow_natCast,← Real.rpow_natCast (2:ℝ) (38*∑ i, d i),
    ← Real.rpow_add hp,← Real.rpow_add hp]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  push_cast
  simp_rw [mul_assoc,← mul_sum]
  linarith [show (0:ℝ)<(m:ℝ)*D by positivity]

lemma small_box (box : H1) {m : ℕ} (hm : 0 < m)
    (n d : Fin m → ℕ) (D : ℕ) (hD : 0 < D)
    (hn : ∀ i, 256 ≤ n i) (hd : ∀ i, d i*n i = D)
    (w : Fin m → Fin 3 → ℝ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hw : ∀ i j, |w i j| ≤ 4334*n i)
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) (dual : Fin m → Bool) :
    let G := fun (i : Fin m) (x : Fin 3 → ℝ) =>
      if dual i then ![x 0+x 2*(1/√2), x 1+x 2*(1/√3), -x 2]
      else ![x 0, x 1, x 0*(1/√2)+x 1*(1/√3)-x 2]
    let M := fun (a : E) (x : Fin m → Fin 3 → ℝ) => ∏ i, ∏ j, x i j ^ a.val i j
    ∀ (P : E → ℤ) (R : E → ℝ), (∀ a, |R a| ≤ 2^(32*∑ i, d i)) →
    (∀ b, R b ≠ 0 → 3*(∑ i, ∑ j, w i j*b.val i j) ≤ -(m:ℝ)*D) →
    (∀ x, ∑ a, (P a:ℝ)*M a x = ∑ b, R b*M b (fun i => G i (x i))) →
    ∀ y z : Fin m → Fin 3 → ℤ,
      (∀ i j, |G i (fun l => y i l) j| ≤ 2*2^(w i j) ∧
              |G i (fun l => z i l) j| ≤ 2*2^(w i j)) →
    ∀ I : Fin m → Fin 3,
    let T := fun i j => C (y i j) * X (i,(0:Fin 3)) + C (z i j) * X (i,1)
      + if j=I i then X (i,2) else 0
    let Q := ∑ a : E, C (P a)*∏ i, ∏ j, T i j ^ a.val i j
    ∀ u ∈ Q.support, D ≤ 100000 * ∑ i, n i*u (i,2) := by
  intro G M P R hr hr' he y z hy I T Q u hu
  let r := fun i => (2:ℝ)^(-4334*(n i:ℝ))
  let B := (2:ℝ)^(38*∑ i, d i)*2^(-(m:ℝ)*D/3)
  have hb (x : Fin m × Fin 3 → ℝ)
      (hx : ∀ i, |x (i,0)| ≤ 1 ∧ |x (i,1)| ≤ 1 ∧ |x (i,2)| ≤ r i) :
      |aeval x Q| ≤ B := by
    let v := fun i j => (y i j:ℝ)*x (i,0) + (z i j:ℝ)*x (i,1) +
      if j=I i then x (i,2) else 0
    have ht (i j) : aeval x (T i j) = v i j := by
      unfold T v
      split_ifs <;> simp
    have hh (i j) : |G i (v i) j| ≤ 8*2^(w i j) := by
      have hl : r i ≤ 2^(w i j) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [(abs_le.mp (hw i j)).1])
      exact inside_row _ _ _ (I i) j _ _ _ _ (hx i).1 (hx i).2.1
        ((hx i).2.2.trans hl) (hy i j).1 (hy i j).2
    have hq : aeval x Q = ∑ a, (P a:ℝ)*M a v := by
      unfold Q M
      simp only [map_sum,map_mul,map_prod,map_pow,ht,aeval_C,algebraMap_int_eq]
      rfl
    rw [hq,he]
    exact weight_total d E hE D w _ R hr hr' hh
  have h := box m _ Q r B (thin_degree d E hE P y z I) (fun i => by unfold r; positivity) hb u hu
  by_contra! hlow
  let e : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => u (i,2))
  exact (large_weight n d D hD hm hn hd e hlow).not_ge h

lemma product_three (I J L : Fin 3) (h : I ≠ J ∧ I ≠ L ∧ J ≠ L)
    {R : Type} [CommMonoid R] (f : Fin 3 → R) :
    ∏ j, f j = f I * f J * f L := by
  obtain ⟨a,b,c⟩ := h
  rw [Fin.prod_univ_three]
  fin_cases I <;> fin_cases J <;> fin_cases L <;> first | contradiction | ac_rfl

lemma chart_injective {m : ℕ} (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) (I J L : Fin m → Fin 3)
    (h : ∀ i, I i ≠ J i ∧ I i ≠ L i ∧ J i ≠ L i)
    (a b : E) (hi : ∀ i, a.val i (I i) = b.val i (I i))
    (hl : ∀ i, a.val i (L i) = b.val i (L i)) : a = b := by
  apply Subtype.ext
  funext i j
  have hsum := ((hE _).mp a.property i).trans ((hE _).mp b.property i).symm
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at hsum
  have aux (r s t : Fin 3) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
      (hr : a.val i r = b.val i r) (ht : a.val i t = b.val i t) :
      a.val i j = b.val i j := by
    fin_cases r <;> fin_cases s <;> fin_cases t <;> try contradiction
    all_goals fin_cases j <;> simp at hr ht ⊢ <;> omega
  exact aux _ _ _ (h i).1 (h i).2.1 (h i).2.2 (hi i) (hl i)

lemma chart_poly {m : ℕ} {α : Type} [Fintype α] (f g : α → Fin m →₀ ℕ)
    (inj : ∀ a b, f a = f b → g a = g b → a=b)
    (P : α → ℤ) (hp : ∃ a, P a ≠ 0) (d : Fin m → ℕ)
    (hf : ∀ a i, f a i ≤ d i) (hb : ∀ a, (P a).natAbs ≤ 2^(20*∑ i, d i)) :
    let S := (univ.filter (fun a => P a ≠ 0)).image g
    let A := fun b => ∑ a ∈ univ.filter (fun a => g a=b), monomial (f a) (P a)
    S.Nonempty ∧ ∀ b ∈ S, A b ≠ 0 ∧ ∀ e ∈ (A b).support, (∀ i, e i ≤ d i) ∧
      ((A b).coeff e).natAbs ≤ 2^(20*∑ i, d i) := by
  intro S A
  have eq (a : α) : (A (g a)).coeff (f a) = P a := by
    unfold A
    rw [coeff_sum,sum_eq_single_of_mem a (by simp)]
    · rw [coeff_monomial,if_pos rfl]
    · intro c hc hca
      rw [coeff_monomial,if_neg (fun h => hca (inj _ _ h (mem_filter.mp hc).2))]
  obtain ⟨a,ha⟩ := hp
  refine ⟨⟨g a,mem_image_of_mem g (by simp [ha])⟩,?_⟩
  intro b h
  obtain ⟨c,hc,rfl⟩ := mem_image.mp h
  refine ⟨fun hz => (mem_filter.mp hc).2 (by rw [← eq c,hz,coeff_zero]),?_⟩
  intro e he
  by_cases hex : ∃ a, f a=e ∧ g a=g c
  · obtain ⟨a,rfl,hg⟩ := hex
    rw [← hg,eq]
    exact ⟨hf a,hb a⟩
  exfalso
  apply (mem_support_iff.mp he)
  unfold A
  rw [coeff_sum]
  refine sum_eq_zero fun a ha' => ?_
  rw [coeff_monomial,if_neg (fun h => hex ⟨a,h,(mem_filter.mp ha').2⟩)]
lemma group_chart {m : ℕ} {α : Type} [Fintype α] (f g : α → Fin m →₀ ℕ)
    (P : α → ℤ) (Y : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin m) ℚ)) :
    let S := (univ.filter (fun a => P a ≠ 0)).image g
    let A := fun b => ∑ a ∈ univ.filter (fun a => g a=b), monomial (f a) (P a)
    ∑ b ∈ S, C (monomial b 1) * aeval Y (A b) =
      ∑ a, C (monomial (g a) 1) * aeval Y (monomial (f a) (P a)) := by
  intro S A
  let F := fun a => C (monomial (g a) 1) * aeval Y (monomial (f a) (P a))
  let U := univ.filter (fun a => P a ≠ 0)
  have H : ∀ a ∈ U, g a ∈ S := fun a h => mem_image_of_mem g h
  have sub (b) :
      ∑ a ∈ univ.filter (fun a => g a=b), monomial (f a) (P a) =
        ∑ a ∈ U.filter (fun a => g a=b), monomial (f a) (P a) := by
    symm
    refine sum_subset (filter_subset_filter _ (filter_subset _ _)) ?_
    intro a ha hn
    have h : P a = 0 := by
      by_contra he
      exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,(mem_filter.mp ha).2⟩)
    simp [h]
  refine Eq.trans ?_ (show ∑ a ∈ U, F a = ∑ a, F a from ?_)
  · rw [← sum_fiberwise_of_maps_to H]
    refine sum_congr rfl fun b _ => ?_
    unfold A
    rw [sub,map_sum,mul_sum]
    exact sum_congr rfl fun a ha => by unfold F; rw [(mem_filter.mp ha).2]
  · apply sum_subset (filter_subset _ _)
    intro a ha h
    have h0 : P a = 0 := by simpa [U] using h
    simp [F,h0]

lemma substitute_term {m : ℕ} (I J L : Fin m → Fin 3)
    (h : ∀ i, I i ≠ J i ∧ I i ≠ L i ∧ J i ≠ L i)
    (y z : Fin m → Fin 3 → ℤ) (s t : Fin m → MvPolynomial (Fin m) ℚ)
    (a : Fin m → Fin 3 → ℕ) (c : ℤ) :
    let V := fun i j => s i * C (y i j : ℚ) + t i * C (z i j : ℚ)
    let T := fun i j => C (y i j) * X (i,(0:Fin 3)) + C (z i j) * X (i,1)
      + if j=I i then X (i,2) else 0
    let Y : Fin m × Fin 3 → MvPolynomial (Fin m) (MvPolynomial (Fin m) ℚ) :=
      fun p => ![C (s p.1),C (t p.1), X p.1] p.2
    let f := Finsupp.equivFunOnFinite.symm (fun i => a i (I i))
    let g := Finsupp.equivFunOnFinite.symm (fun i => a i (L i))
    (∀ i, V i (J i) = 1 ∧ V i (L i) = X i) →
    C (monomial g 1) * aeval (fun i => X i + C (V i (I i))) (monomial f c) =
      aeval Y (C c * ∏ i, ∏ j, T i j ^ a i j) := by
  intro V T Y f g hv
  have ht (i j) : aeval Y (T i j) = C (V i j) + if j=I i then X i else 0 := by
    have y0 : Y (i,0) = C (s i) := rfl
    have y1 : Y (i,1) = C (t i) := rfl
    have y2 : Y (i,2) = X i := rfl
    unfold T V
    split_ifs <;> simp [y0,y1,y2] <;> ring
  have block (i) :
      ∏ j, aeval Y (T i j) ^ a i j =
        (X i+C (V i (I i))) ^ f i * C ((X i) ^ g i) := by
    rw [product_three _ _ _ (h i),ht,ht,ht,(hv i).1,(hv i).2,
      if_pos rfl,if_neg (h i).1.symm,if_neg (h i).2.1.symm,map_one,add_zero,add_zero,
      one_pow,mul_one,add_comm,map_pow]
    rfl
  rw [map_mul,aeval_C,map_prod]
  simp_rw [map_prod,map_pow,block]
  rw [prod_mul_distrib,← map_prod,monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_one,one_mul,aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  ring
lemma specialize {m : ℕ} (n d : Fin m → ℕ) (D : ℕ)
    (E : Finset (Fin m → Fin 3 → ℕ)) (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i)
    (P : E → ℤ) (hp : ∃ a, P a ≠ 0) (hb : ∀ a, (P a).natAbs ≤ 2^(20*∑ i, d i))
    (y z : Fin m → Fin 3 → ℤ) (I J L : Fin m → Fin 3)
    (h : ∀ i, I i ≠ J i ∧ I i ≠ L i ∧ J i ≠ L i) :
    let T := fun i j => C (y i j) * X (i,(0:Fin 3)) + C (z i j) * X (i,1)
      + if j=I i then X (i,2) else 0
    let Q := ∑ a : E, C (P a)*∏ i, ∏ j, T i j ^ a.val i j
    (∀ u ∈ Q.support, D ≤ 100000 * ∑ i, n i*u (i,2)) →
    ∃ S : Finset (Fin m →₀ ℕ), S.Nonempty ∧
      ∃ A : (Fin m →₀ ℕ) → MvPolynomial (Fin m) ℤ,
      (∀ a ∈ S, A a ≠ 0 ∧ ∀ e ∈ (A a).support, (∀ i, e i ≤ d i) ∧
        ((A a).coeff e).natAbs ≤ 2^(20*∑ i, d i)) ∧
      ∀ s t : Fin m → MvPolynomial (Fin m) ℚ,
      let T := fun i j => s i * C (y i j : ℚ) + t i * C (z i j : ℚ)
      (∀ i, T i (J i) = 1 ∧ T i (L i) = X i) →
      ∀ e : Fin m →₀ ℕ, 100000 * ∑ i, n i * e i < D →
        ∑ a ∈ S, monomial a 1 * coeff e
          (aeval (fun i => X i + C (T i (I i))) (A a)) = 0 := by
  intro T Q hvan
  let f := fun a : E => Finsupp.equivFunOnFinite.symm (fun i => a.val i (I i))
  let g := fun a : E => Finsupp.equivFunOnFinite.symm (fun i => a.val i (L i))
  have inj (a b) (hf : f a = f b) (hg : g a = g b) : a=b :=
    chart_injective d E hE I J L h a b
      (fun i => DFunLike.congr_fun hf i) (fun i => DFunLike.congr_fun hg i)
  have bound (a : E) (i) : f a i ≤ d i :=
    (single_le_sum (f:=a.val i) (fun _ _ => Nat.zero_le _) (mem_univ (I i))).trans_eq
      ((hE _).mp a.property i)
  let S := (univ.filter (fun a => P a ≠ 0)).image g
  let A := fun b => ∑ a ∈ univ.filter (fun a => g a=b), monomial (f a) (P a)
  obtain ⟨hs,ha⟩ := chart_poly f g inj P hp d bound hb
  refine ⟨S,hs,A,ha,?_⟩
  intro s t V hv e he
  let Y := fun p : Fin m × Fin 3 =>
    (![C (s p.1),C (t p.1), X p.1] p.2 : MvPolynomial (Fin m) (MvPolynomial (Fin m) ℚ))
  have eq : ∑ b ∈ S, C (monomial b 1) * aeval (fun i => X i + C (V i (I i))) (A b) =
      aeval Y Q := by
    refine (group_chart f g P (fun i => X i + C (V i (I i)))).trans ?_
    unfold Q
    rw [map_sum]
    exact sum_congr rfl fun a _ => substitute_term I J L h y z s t a.val _ hv
  have zero : coeff e (aeval Y Q) = 0 := by
    by_contra hn
    obtain ⟨u,hu,heq⟩ := thin_projection Q s t e hn
    have low := hvan u hu
    simp_rw [heq] at low
    exact he.not_ge low
  rw [← eq,coeff_sum] at zero
  simp_rw [coeff_C_mul] at zero
  exact zero

lemma normalise (u v z : ℤ) (hu : u ≠ 0) :
    ∃ (d : ℤ) (x t : Fin 3 → ℤ), 0 < d ∧ x ⬝ᵥ t = 1 ∧
      d * x 0 = u ∧ d * x 1 = v ∧ d * x 2 = z := by
  let g : ℤ := Int.gcd u v
  let d : ℤ := Int.gcd g z
  have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left v hu
  have hd : 0 < d := by unfold d; exact_mod_cast Int.gcd_pos_of_ne_zero_left z hg.ne'
  have hgd : d ∣ g := Int.gcd_dvd_left _ _
  obtain ⟨i,hi⟩ := dvd_trans hgd (Int.gcd_dvd_left u v)
  obtain ⟨j,hj⟩ := dvd_trans hgd (Int.gcd_dvd_right u v)
  obtain ⟨k,hk⟩ := (show d ∣ z from Int.gcd_dvd_right _ _)
  refine ⟨d, ![i,j,k], ![Int.gcdA u v * Int.gcdA g z, Int.gcdB u v * Int.gcdA g z,
    Int.gcdB g z], hd, ?_, hi.symm,hj.symm,hk.symm⟩
  simp [dotProduct,Fin.sum_univ_three]
  apply mul_left_cancel₀ hd.ne'
  calc
    _ = (d*i*Int.gcdA u v+d*j*Int.gcdB u v)*Int.gcdA g z+d*k*Int.gcdB g z := by ring
    _ = d*1 := by rw [← hi, ← hj, ← hk, ← Int.gcd_eq_gcd_ab, mul_one]; exact (Int.gcd_eq_gcd_ab _ _).symm

lemma frame (x : Fin 3 → ℤ) (hu : x 0 ≠ 0) :
    ∃ y z, crossProduct y z = x := by
  let g : ℤ := Int.gcd (x 0) (x 1)
  have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left (x 1) hu
  obtain ⟨i,hi⟩ := (show g ∣ x 0 from Int.gcd_dvd_left _ _)
  obtain ⟨j,hj⟩ := (show g ∣ x 1 from Int.gcd_dvd_right _ _)
  let s := Int.gcdA (x 0) (x 1)
  let t := Int.gcdB (x 0) (x 1)
  have h : i*s+j*t = 1 := by
    apply mul_left_cancel₀ hg.ne'
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← hi, ← hj, mul_one]
    exact (Int.gcd_eq_gcd_ab _ _).symm
  refine ⟨![-j,i,0], ![-s*x 2,-t*x 2,g],?_⟩
  funext k
  fin_cases k <;> simp [crossProduct]
  · rw [mul_comm]; exact hi.symm
  · rw [mul_comm]; exact hj.symm
  · linear_combination (x 2) * h

lemma cross_lift (x y z t : Fin 3 → ℤ) (h : crossProduct y z = x)
    (ht : x ⬝ᵥ t = 1) :
    y ⬝ᵥ crossProduct z t = 1 ∧ crossProduct x (crossProduct y t) = y := by
  subst x
  simp [dotProduct, Fin.sum_univ_three,crossProduct] at ht ⊢
  constructor
  · linear_combination ht
  · funext i
    fin_cases i <;> simp
    · linear_combination (y 0)*ht
    · linear_combination (y 1)*ht
    · linear_combination (y 2)*ht

lemma small_det (x y : Fin 3 → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ k, |crossProduct x y k| ≤ r) (i j : Fin 3) :
    |x i * y j - x j * y i| ≤ r := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [crossProduct] at h0 h1 h2
  fin_cases i <;> fin_cases j <;> simp <;> first | assumption | rw [abs_sub_comm]; assumption

lemma rounding (x y : Fin 3 → ℝ) (r h : ℝ) (hr : 0 ≤ r)
    (hc : ∀ k, |crossProduct x y k| ≤ r)
    (hp : 0 < h) (hx : ∀ j, |x j| ≤ h) (i : Fin 3) (hi : |x i| = h) :
    ∃ n : ℤ, |y i - n * x i| ≤ h/2 ∧ ∀ j, |y j - n * x j| ≤ h/2 + r/h := by
  have hn : x i ≠ 0 := abs_pos.mp (hi.symm ▸ hp)
  let n := ⌊y i / x i + 1/2⌋
  have he : |y i / x i - n| ≤ 1/2 := by
    apply abs_le.mpr
    unfold n
    constructor <;> linarith [Int.floor_le (y i/x i + 1/2),Int.lt_floor_add_one (y i/x i+1/2)]
  have h0 : |y i - n * x i| ≤ h/2 := by
    rw [← div_mul_cancel₀ (y i) hn, ← sub_mul,abs_mul,hi]
    nlinarith
  refine ⟨n,h0,fun j => ?_⟩
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = |x i * y j - x j * y i + x j * (y i - n * x i)| := by
      rw [← hi, ← abs_mul]; congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by
      rw [abs_mul]
      have b := mul_le_mul (hx j) h0 (abs_nonneg _) hp.le
      rw [mul_add,mul_div_cancel₀ _ hp.ne']
      linarith [small_det x y r hr hc i j])

lemma dual_basis (a b U V : ℝ) (hU : 0 < U) (hV : 0 < V) :
    let A := fun x : Fin 3 → ℤ =>
      ![(x 0:ℝ)/U, (x 1:ℝ)/V, (x 0*a+x 1*b-x 2)*(U*V)]
    let B := fun x : Fin 3 → ℤ =>
      ![((x 0:ℝ)+x 2*a)*U, ((x 1:ℝ)+x 2*b)*V, -(x 2:ℝ)/(U*V)]
    (∀ x y, crossProduct (A x) (A y) = - B (crossProduct x y)) ∧
    (∀ x y, crossProduct (B x) (B y) = - A (crossProduct x y)) ∧
    (∀ x y (n : ℤ) i, A (y-n • x) i = A y i - n * A x i) ∧
    (∀ x y (n : ℤ) i, B (y-n • x) i = B y i - n * B x i) ∧
    (∀ x, (∀ i, B x i = 0) → x = 0) := by
  intro A B
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y
    funext i
    fin_cases i <;> simp [A,B,crossProduct] <;> field_simp <;> ring
  · intro x y
    funext i
    fin_cases i <;> simp [A,B,crossProduct] <;> field_simp <;> ring
  · intro x y n i
    fin_cases i <;> simp [A] <;> ring
  · intro x y n i
    fin_cases i <;> simp [B] <;> ring
  · intro x h
    have e := h 2
    have nz := mul_ne_zero hU.ne' hV.ne'
    simp [B,div_eq_zero_iff,nz] at e
    have p := h 0
    have q := h 1
    simp [B,e,hU.ne',hV.ne'] at p q
    funext i
    fin_cases i <;> simp [p,q,e]

lemma reduce_pair (x y z : Fin 3 → ℤ) (n : ℤ) (hc : crossProduct y z = x) :
    crossProduct y (z - n • y) = x ∧ crossProduct (z - n • y) (-y) = x := by
  subst x
  constructor <;> funext i <;> fin_cases i <;> simp [crossProduct] <;> ring

-- A near minimum suffices and avoids a discreteness argument.
lemma near_min (x : Fin 3 → ℤ) (hu : x 0 ≠ 0) (B : (Fin 3 → ℤ) → Fin 3 → ℝ)
    (c : ℝ) (hc : 0 < c) :
    ∃ y z i, crossProduct y z = x ∧ (∀ j, |B y j| ≤ |B y i|) ∧
      ∀ w t, crossProduct w t = x → ∀ R : ℝ, (∀ j, |B w j| ≤ R) → |B y i| < R+c := by
  let S := {r : ℝ | ∃ y z, crossProduct y z = x ∧ ∀ j, |B y j| ≤ r}
  have h : S.Nonempty := by
    obtain ⟨y,z,e⟩ := frame x hu
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |B y j|) univ_nonempty
    exact ⟨_,y,z,e,fun j => hi j (mem_univ _)⟩
  have b : BddBelow S := by
    refine ⟨0,?_⟩
    rintro r ⟨y,z,_,k⟩
    exact (abs_nonneg _).trans (k 0)
  obtain ⟨r,⟨y,z,e,k⟩,hr⟩ := exists_lt_of_csInf_lt h (lt_add_of_pos_right (sInf S) hc)
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |B y j|) univ_nonempty
  refine ⟨y,z,i,e,fun j => hi j (mem_univ _),fun w t p R hp => ?_⟩
  exact ((k i).trans_lt hr).trans_le (add_le_add_left (csInf_le b ⟨w,t,p,hp⟩) _)

lemma approx_size (Q h : ℝ) (hq : 16 ≤ Q) (_hp : 0 < h)
    (hm : h < h/2 + (1/Q^6)/h + 1/Q^2/4) : h ≤ 1/Q^2 := by
  have hQ : 0 < Q := by linarith
  by_contra! ht
  have r : (1/Q^6)/h ≤ (1/Q^6)/(1/Q^2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) ht.le
  have t : (1/Q^6)/(1/Q^2) ≤ 1/Q^2/4 := by
    field_simp
    nlinarith
  linarith

-- Reduce a basis of the perpendicular lattice, switching back to the
-- original coordinates if its shortest vector is already very small.
lemma select_pair (A B : (Fin 3 → ℤ) → Fin 3 → ℝ)
    (ab : ∀ x y, crossProduct (A x) (A y) = - B (crossProduct x y))
    (ba : ∀ x y, crossProduct (B x) (B y) = - A (crossProduct x y))
    (al : ∀ x y (n : ℤ) i, A (y-n • x) i = A y i - n * A x i)
    (bl : ∀ x y (n : ℤ) i, B (y-n • x) i = B y i - n * B x i)
    (bn : ∀ x, (∀ i, B x i = 0) → x = 0)
    (x t : Fin 3 → ℤ) (hu : x 0 ≠ 0) (ht : x ⬝ᵥ t = 1)
    (Q : ℝ) (hq : 16 ≤ Q) (hA : ∀ j, |A x j| ≤ 1/Q^6) (h0 : |A x 0| = 1/Q^6) :
    (∃ y z i, crossProduct y z = x ∧ ∀ j,
      |B y j| ≤ (if j=i then 1/Q^2 else 2) ∧ |B z j| ≤ (if j=i then 1/Q^2 else 2)) ∨
    (∃ y s z, y ⬝ᵥ s = 1 ∧ (∀ j, |B y j| ≤ 1/Q^6) ∧ crossProduct x z = y ∧ ∀ j,
      |A x j| ≤ (if j=0 then 1/Q^2 else 2) ∧ |A z j| ≤ (if j=0 then 1/Q^2 else 2)) := by
  have hQ : 0 < Q := by linarith
  have h1 : 1/Q^2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have h6 : 1/Q^6 ≤ 1/Q^2 := by gcongr; all_goals norm_num <;> linarith
  obtain ⟨y,z,i,hc,hy,hm⟩ := near_min x hu B (1/Q^2/4) (by positivity)
  have hp : 0 < |B y i| := by
    by_contra! hn
    have h := bn y fun j => abs_nonpos_iff.mp ((hy j).trans hn)
    rw [h,map_zero] at hc
    exact hu (by rw [← hc];rfl)
  have cb : ∀ j, |crossProduct (B y) (B z) j| ≤ 1/Q^6 := by
    intro j
    rw [ba,hc,Pi.neg_apply,abs_neg];exact hA j
  obtain ⟨n,hi,hn⟩ := rounding _ _ _ _ (by positivity) cb hp hy i rfl
  obtain ⟨ha,hb⟩ := reduce_pair x y z n hc
  have hb' (j) : |B (z - n • y) j| ≤ |B y i|/2 + (1/Q^6)/|B y i| := by
    rw [bl];exact hn j
  have hs := approx_size Q _ hq hp (hm _ _ hb _ hb')
  rcases le_total (1/Q^6) |B y i| with h|h
  · left
    refine ⟨y,z-n • y,i,ha,fun j => ?_⟩
    split_ifs with hj
    · subst j; rw [bl];exact ⟨hs,by linarith⟩
    · have hd := (div_le_one hp).mpr h
      exact ⟨by linarith [hy j], by linarith [hb' j]⟩
  right
  obtain ⟨hprim,hlift⟩ := cross_lift x y z t hc ht
  have ca : ∀ j, |crossProduct (A x) (A (crossProduct y t)) j| ≤ |B y i| := by
    intro j
    rw [ab,hlift,Pi.neg_apply,abs_neg]; exact hy j
  obtain ⟨k,hj,hk⟩ := rounding _ _ _ _ hp.le ca (by positivity) hA 0 h0
  refine ⟨y,_,crossProduct y t - k • x,hprim,fun j => (hy j).trans h,
    (reduce_pair _ _ _ k hlift).1,fun j => ?_⟩
  rw [al]
  split_ifs with hj'
  · subst j; exact ⟨(hA 0).trans h6,by linarith⟩
  · have hd := (div_le_one (by positivity : (0:ℝ) < 1/Q^6)).mpr h
    exact ⟨by linarith [hA j],by linarith [hk j]⟩

-- Bounded primitive parts give a finite list of normals (v,-u,0).
lemma big_primitive (a b : ℝ) (M : ℝ)
    (hf : ¬ ∃ P : Finset (ℤ × ℤ × ℤ), (0,0,0) ∉ P ∧
      ∀ u v z : ℤ, u ≠ 0 → v ≠ 0 →
        (|(u:ℝ)| * |(v:ℝ)| * |u*a+v*b-z|)^60 *
          max (max |(u:ℝ)| |(v:ℝ)|) |(z:ℝ)| < 1 →
        ∃ p ∈ P, p.1*u + p.2.1*v + p.2.2*z = 0) :
    ∃ x t : Fin 3 → ℤ, x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x ⬝ᵥ t = 1 ∧
      let H := max (max |(x 0:ℝ)| |(x 1:ℝ)|) |(x 2:ℝ)|
      M ≤ H ∧ (|(x 0:ℝ)| * |(x 1:ℝ)| * |x 0*a+x 1*b-x 2|)^60 * H < 1 := by
  by_contra hn
  let S := Icc (-⌈M⌉) ⌈M⌉
  let P := (S ×ˢ S).image (fun p => (p.2,-p.1,(0:ℤ)))
  apply hf
  refine ⟨P.erase (0,0,0),notMem_erase _ _,?_⟩
  intro u v z hu hv h
  obtain ⟨d,x,t,hd,ht,h0,h1,h2⟩ := normalise u v z hu
  have hx : x 0 ≠ 0 := by intro e;rw [e,mul_zero] at h0;exact hu h0.symm
  have hy : x 1 ≠ 0 := by intro e;rw [e,mul_zero] at h1;exact hv h1.symm
  let H := max (max |(x 0:ℝ)| |(x 1:ℝ)|) |(x 2:ℝ)|
  have hl : H < M := by
    by_contra! hM
    apply hn
    refine ⟨x,t,hx,hy,ht,hM,?_⟩
    have d1 : (1:ℝ) ≤ d := by exact_mod_cast (show (1:ℤ) ≤ d by omega)
    have dn : (0:ℝ) ≤ d := by linarith
    rw [← h0,← h1,← h2] at h
    push_cast at h
    rw [show (d:ℝ)*x 0*a+d*x 1*b-d*x 2 = d*(x 0*a+x 1*b-x 2) by ring] at h
    simp only [abs_mul,abs_of_nonneg dn] at h
    refine lt_of_le_of_lt ?_ h
    gcongr <;> exact le_mul_of_one_le_left (abs_nonneg _) d1
  have mem (i : ℤ) (hi : |(i:ℝ)| ≤ H) : i ∈ S := by
    rw [mem_Icc, ← abs_le]
    exact_mod_cast (hi.trans (hl.le.trans (Int.le_ceil M)))
  have le0 := (le_max_left |(x 0:ℝ)| |(x 1:ℝ)|).trans (le_max_left _ |(x 2:ℝ)|)
  have le1 := (le_max_right |(x 0:ℝ)| |(x 1:ℝ)|).trans (le_max_left _ |(x 2:ℝ)|)
  refine ⟨(x 1,-x 0,0),mem_erase.mpr ⟨by simp [hy],mem_image.mpr
    ⟨(x 0,x 1),mem_product.mpr ⟨mem _ le0,mem _ le1⟩,rfl⟩⟩,?_⟩
  rw [← h0,← h1]
  ring

lemma choose_scale (H : ℝ) (N : ℕ) (h : ((2:ℝ)^1080)^(N+4) ≤ H) :
    ∃ n : ℕ, N ≤ n ∧ 16 ≤ (2:ℝ)^n ∧ ((2:ℝ)^n)^1080 ≤ H ∧ H ≤ ((2:ℝ)^n)^2160 := by
  have hb : (1:ℝ) < 2^1080 := one_lt_pow₀ (by norm_num) (by decide)
  obtain ⟨n,h1,h2⟩ := exists_nat_pow_near ((one_le_pow₀ hb.le).trans h) hb
  have h3 : N+4 < n+1 := (pow_lt_pow_iff_right₀ hb).mp (h.trans_lt h2)
  refine ⟨n,by omega,?_,?_,?_⟩
  · calc
      _ = (2:ℝ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  · rwa [← pow_mul,Nat.mul_comm,pow_mul]
  · refine h2.le.trans ?_
    rw [← pow_mul,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    omega

lemma tall_dual (a b Q U V : ℝ) (hq : 16 ≤ Q) (hu : 1 ≤ U) (hv : 1 ≤ V)
    (sep : ∀ r p : ℤ, r ≠ 0 → 1 ≤ 16 * |(r:ℝ)| * |r*a-p|)
    (y s : Fin 3 → ℤ) (hs : y ⬝ᵥ s = 1)
    (hy : ∀ j : Fin 3, |![((y 0:ℝ)+y 2*a)*U, ((y 1:ℝ)+y 2*b)*V, -(y 2:ℝ)/(U*V)] j| ≤ 1/Q^6) :
    Q ≤ |(y 2:ℝ)| := by
  have hQ : 0 < Q := by linarith
  have h6 : 16*Q < Q^6 := by
    have f : Q^3 ≤ Q^6 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith [show 256 ≤ Q^2 by nlinarith, mul_le_mul_of_nonneg_right
      (show 256 ≤ Q^2 by nlinarith) hQ.le]
  have hlt : 1/Q^6 < 1 := by rw [div_lt_one (by positivity)];linarith
  have hp : |(y 0:ℝ)+y 2*a| ≤ 1/Q^6 := by
    have e := hy 0
    simp only [cons_val_zero,abs_mul,abs_of_pos (show 0 < U by linarith)] at e
    exact (le_mul_of_one_le_right (abs_nonneg _) hu).trans e
  have hn : y 2 ≠ 0 := by
    intro h
    have f := hy 1
    simp [h,abs_mul,abs_of_pos (show 0 < V by linarith)] at f hp
    rw [one_div] at hlt
    have h0 : y 0 = 0 := by
      by_contra hn
      exact hlt.not_ge ((show (1:ℝ) ≤ |(y 0:ℝ)| by exact_mod_cast Int.one_le_abs hn).trans hp)
    have h1 : y 1 = 0 := by
      by_contra hn
      have l : (1:ℝ) ≤ |(y 1:ℝ)| := by exact_mod_cast Int.one_le_abs hn
      exact hlt.not_ge (le_trans (one_le_mul_of_one_le_of_one_le l hv) f)
    simp [dotProduct,Fin.sum_univ_three,h,h0,h1] at hs
  have e := sep (y 2) (-(y 0)) hn
  rw [Int.cast_neg,sub_neg_eq_add,add_comm (_ * a)] at e
  by_contra! h
  have bound : 16 * |(y 2:ℝ)| * |(y 0:ℝ)+y 2*a| ≤ 16*Q*(1/Q^6) := by gcongr
  have bnd := e.trans bound
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul] at bnd
  exact h6.not_ge bnd

set_option maxRecDepth 4096 in
lemma normalize_box (a b Q : ℝ) (x : Fin 3 → ℤ) (hq : 16 ≤ Q)
    (hu : x 0 ≠ 0) (hv : x 1 ≠ 0)
    (H : ℝ) (h0 : |(x 0:ℝ)| ≤ H) (h1 : |(x 1:ℝ)| ≤ H)
    (hs : Q^1080 ≤ H) (hl : H ≤ Q^2160)
    (hit : (|(x 0:ℝ)| * |(x 1:ℝ)| * |x 0*a+x 1*b-x 2|)^60 * H < 1) :
    ∃ U V : ℝ, 1 ≤ U ∧ U ≤ Q^2166 ∧ 1 ≤ V ∧ V ≤ Q^2166 ∧
     (∀ j : Fin 3, |![(x 0:ℝ)/U, (x 1:ℝ)/V, (x 0*a+x 1*b-x 2)*(U*V)] j| ≤ 1/Q^6) ∧
     |(x 0:ℝ)/U| = 1/Q^6 := by
  have hQ : 0 < Q := by linarith
  have hq' : 1 ≤ Q^6 := one_le_pow₀ (by linarith)
  have hU : 1 ≤ |(x 0:ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have hV : 1 ≤ |(x 1:ℝ)| := by exact_mod_cast Int.one_le_abs hv
  have hU' : 0 < |(x 0:ℝ)| := by linarith
  have hV' : 0 < |(x 1:ℝ)| := by linarith
  have e (r : ℝ) (hr : 0 < |r|) : |r/(|r| * Q^6)| = 1/Q^6 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < |r| * Q^6)]
    field_simp
  have hb (r : ℝ) (hr : r ≤ H) : r*Q^6 ≤ Q^2166 := by
    rw [show 2166 = 2160+6 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (hr.trans hl) (by positivity)
  refine ⟨_,_,one_le_mul_of_one_le_of_one_le hU hq',hb _ h0,
    one_le_mul_of_one_le_of_one_le hV hq',hb _ h1,?_,e _ hU'⟩
  intro j
  fin_cases j
  · exact (e _ hU').le
  · exact (e _ hV').le
  change |((x 0:ℝ)*a+x 1*b-x 2)*(_*_)| ≤ 1/Q^6
  rw [abs_mul,abs_of_pos (by positivity : 0 < |(x 0:ℝ)| * Q^6*(|(x 1:ℝ)| * Q^6)),
    le_div_iff₀ (by positivity)]
  let t := |(x 0:ℝ)| * |(x 1:ℝ)| * |x 0*a+x 1*b-x 2|
  have he : (t*Q^18)^60 < 1^60 := by
    rw [one_pow,mul_pow,← pow_mul,show 18*60 = 1080 by decide]
    have htp : 0 ≤ t^60 := Even.pow_nonneg (by decide : Even 60) _
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs htp) hit
  have ht : t*Q^18 ≤ 1 := le_of_not_gt fun h =>
    he.not_ge (pow_le_pow_left₀ (by norm_num) h.le _)
  unfold t at ht
  exact le_trans (le_of_eq (by ring)) ht

lemma large_plane
    (sep : ∀ r p : ℤ, r ≠ 0 → 1 ≤ 16 * |(r:ℝ)| * |r*(1/√2)-p|)
    (hf : ¬ PlaneEstimate.H1) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      let Q := (2:ℝ)^n
      ∃ (U V : ℝ) (dual : Bool) (k : Fin 3) (y z : Fin 3 → ℤ),
      1 ≤ U ∧ U ≤ Q^2166 ∧ 1 ≤ V ∧ V ≤ Q^2166 ∧
      (∃ t : Fin 3 → ℤ, crossProduct y z ⬝ᵥ t = 1) ∧
      (∃ j, Q ≤ |(crossProduct y z j:ℝ)|) ∧
      let F := fun x : Fin 3 → ℤ =>
        if dual then
          ![((x 0:ℝ)+x 2*(1/√2))*U, ((x 1:ℝ)+x 2*(1/√3))*V, -(x 2:ℝ)/(U*V)]
        else ![(x 0:ℝ)/U, (x 1:ℝ)/V, (x 0*(1/√2)+x 1*(1/√3)-x 2)*(U*V)]
      ∀ j, |F y j| ≤ (if j=k then 1/Q^2 else 2) ∧ |F z j| ≤ (if j=k then 1/Q^2 else 2) := by
  obtain ⟨x,t,hu,hv,ht,hM,hx⟩ :=
    big_primitive (1/√2) (1/√3) (((2:ℝ)^1080)^(N+4)) hf
  let H := max (max |(x 0:ℝ)| |(x 1:ℝ)|) |(x 2:ℝ)|
  obtain ⟨n,hn,hq,hs,hl⟩ := choose_scale H N hM
  let Q := (2:ℝ)^n
  obtain ⟨U,V,hU,hu',hV,hv',ha,ha0⟩ :=
    normalize_box (1/√2) (1/√3) Q x hq hu hv H
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) hs hl hx
  have up : 0 < U := by linarith
  have vp : 0 < V := by linarith
  obtain ⟨ab,ba,al,bl,bn⟩ := dual_basis (1/√2) (1/√3) U V up vp
  refine ⟨n,hn,U,V,?_⟩
  rcases select_pair _ _ ab ba al bl bn x t hu ht Q hq ha ha0 with
    ⟨y,z,i,e,b⟩ | ⟨y,s,z,p,h,e,b⟩
  · refine ⟨true,i,y,z,hU,hu',hV,hv',⟨t,by rw [e];exact ht⟩,?_,b⟩
    rw [e]
    have hQ : Q ≤ H := le_trans (le_self_pow₀ (by unfold Q; linarith) (by decide : 1080 ≠ 0)) hs
    rcases le_max_iff.mp hQ with h|h
    · rcases le_max_iff.mp h with h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · refine ⟨false,0,x,z,hU,hu',hV,hv',⟨s,by rw [e];exact p⟩,⟨2,?_⟩,b⟩
    rw [e]
    exact tall_dual _ _ _ _ _ hq hU hV sep y s p h

lemma widely_spaced (G : ℕ → Prop) (h : ∀ N, ∃ n, N ≤ n ∧ G n) (m K : ℕ)
    (hk : 1 ≤ K) :
    ∃ (n d : Fin m → ℕ) (D : ℕ), 0 < D ∧ (∀ i, K ≤ n i) ∧
      (∀ i j, i < j → K*n i ≤ n j) ∧ (∀ i, d i*n i=D) ∧ ∀ i, G (n i) := by
  choose f hf hg using h
  let g := Nat.rec (motive := fun _ => ℕ) (f K) (fun _ x => f (K*x))
  have step (a : ℕ) : K*g a ≤ g (a+1) := hf (K*g a)
  have mon : Monotone g :=
    monotone_nat_of_le_succ fun i => (Nat.le_mul_of_pos_left _ hk).trans (step i)
  have lo (a : ℕ) : K ≤ g a := (hf K).trans (mon (Nat.zero_le a))
  let n := fun i : Fin m => g i.val
  let D := ∏ i, n i
  refine ⟨n,fun i => D / n i,D,prod_pos (fun i _ => hk.trans (lo i.val)),fun i => lo i.val,
    fun i j hij => (step i.val).trans (mon hij),?_,?_⟩
  · exact fun i => Nat.div_mul_cancel (dvd_prod_of_mem _ (mem_univ i))
  · intro i
    change G (g i.val)
    cases i.val with
    | zero => exact hg K
    | succ a => exact hg (K*g a)

theorem main : H1 → H2 → PlaneEstimate.H1 := by
  have sep : ∀ r p : ℤ, r ≠ 0 → 1 ≤ 16 * |(r:ℝ)| * |r*(1/√2)-p| := by
    intro r p hr
    have h := PlaneEstimate.axis_form 2 (by simpa using irrational_sqrt_two)
      (by positivity) (by norm_num) r p hr 16 le_rfl
    norm_num only [Nat.cast_ofNat] at h
    exact h
  intro box roth
  let L : ℕ := 256
  obtain ⟨m,hm,hsize⟩ : ∃ m : ℕ, 0 < m ∧ (8:ℝ)*13004^2 ≤ m :=
    ⟨2^32, by positivity, by norm_num⟩
  by_contra hf
  obtain ⟨B,hB,point⟩ := roth m hm
  let K := max L (2*B*m+1)
  have hL : L ≤ K := le_max_left _ _
  have hK : 2*B*m+1 ≤ K := le_max_right _ _
  have hBK : B ≤ K := by
    have : B ≤ 2*B*m := (show B ≤ 2*B by omega).trans (Nat.le_mul_of_pos_right _ hm)
    omega
  obtain ⟨n,d,D,hD,hn,hgap,hd,hp⟩ :=
    widely_spaced _ (large_plane sep hf) m K (hB.trans_le hBK)
  choose U V dual k y z hU hU' hV hV' hprim htall hpair using hp
  let N := fun i => crossProduct (y i) (z i)
  have coord (i) : ∃ a b, a ≠ b ∧ N i a ≠ 0 ∧ 2^n i ≤ (-(N i b:ℚ)/N i a).den^2 := by
    obtain ⟨t,ht⟩ := hprim i
    exact large_ratio _ t ht _ (hB.trans_le (hBK.trans (hn i))) (htall i)
  choose I J hIJ hI hden using coord
  let p := fun i => -(N i (J i):ℚ)/N i (I i)
  choose l s t q distinct norm sec using
    fun i => graph i (y i) (z i) (I i) (J i) (hIJ i) (hI i)
  choose w hw hsum hwidth using fun i =>
    weights (n i) (U i) (V i) (dual i) (k i) (hU i) (hU' i) (hV i) (hV' i)
  obtain ⟨E,hE,hcount⟩ := count_bad hsize n d D hD hd w hw hsum
  obtain ⟨hdp,hdec,hheight⟩ := balanced n d D B hD (fun i => hK.trans (hn i))
    (fun i j hij => (Nat.mul_le_mul_right _ hBK).trans (hgap i j hij)) hd p hden
  have hs' : 0 < ∑ i, d i := sum_pos (fun i _ => hdp i) ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨P,R,hP,hp',hr',hsupp,heq⟩ := auxiliary d hs' E hE w D dual hcount
  have hthin := small_box box hm n d D hD (fun i => hL.trans (hn i)) hd w E hw hE dual
    P R hr' hsupp heq y z
    (fun i j => ⟨hwidth i _ _ (hpair i j).1,hwidth i _ _ (hpair i j).2⟩) I
  obtain ⟨S,hs,A,ha,hvan⟩ :=
    specialize n d D E hE P hP hp' y z I J l distinct hthin
  have hv := hvan s t norm
  dsimp only at hv
  simp_rw [sec] at hv
  obtain ⟨a,has,hhigh⟩ := low_layer S hs A p q n D hv
  obtain ⟨e,he,hlt⟩ :=
    point (A a) d p (ha a has).1 hdp hdec (ha a has).2 hheight
  exact (low_weight n d D hD hd e hlt).not_ge (hhigh e he)

end PlanePoly
section

-- Credit: @sashaMSU
-- Interpolate first along radial lines to isolate the homogeneous component.
-- Then interpolate on the product grid of the target exponents. Each
-- competing monomial of that degree falls short in some coordinate.
namespace BoxInterpolation
noncomputable section
lemma fact_pow (n : ℕ) : (n : ℝ)^n ≤ 4^n * n.factorial := by
  have h : n ^ n ≤ 4 ^ n * n.factorial := by
    calc
      n ^ n ≤ (n + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ n) _
      _ ≤ (n + 1).ascFactorial n := Nat.pow_succ_le_ascFactorial _ _
      _ = n.centralBinom * n.factorial := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.centralBinom_eq_two_mul_choose,
          two_mul, Nat.mul_comm]
      _ ≤ 4 ^ n * n.factorial := Nat.mul_le_mul_right _ (Nat.centralBinom_le_four_pow n)
  exact_mod_cast h
open Finset

noncomputable def node (n i : ℕ) : ℝ := 2 * i / n - 1

lemma node_abs (n i : ℕ) (hi : i ≤ n) : |node n i| ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    norm_num [node]
  have pos : 0 < (n : ℝ) := by positivity
  have cmp : (i : ℝ) ≤ n := by exact_mod_cast hi
  have bound : 2 * (i : ℝ) / n ≤ 2 :=
    (div_le_iff₀ pos).mpr (mul_le_mul_of_nonneg_left cmp (by norm_num))
  have lo : 0 ≤ 2 * (i : ℝ) / n := by positivity
  unfold node
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma node_inj (n : ℕ) : Set.InjOn (node n) (↑(range (n+1)) : Set ℕ) := by
  intro i hi j hj he
  by_cases hn : n = 0
  · have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  have pos : (n : ℝ) ≠ 0 := by positivity
  unfold node at he
  have h := (div_left_inj' pos).mp (sub_left_inj.mp he)
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h)

private lemma grid_distances (n i : ℕ) (hi : i ≤ n) :
    (∏ j ∈ (range (n+1)).erase i, |(i : ℝ) - j|) =
      (i.factorial : ℝ) * (n-i).factorial := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [range_add_one, erase_insert notMem_range_self, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, mul_one, ← Nat.descFactorial_self i, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod]
    refine prod_congr rfl ?_
    intro j hj
    have h := (mem_range.mp hj).le
    rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  | succ n h ih =>
    have ne : n+1 ≠ i := by omega
    have out : n+1 ∉ (range (n+1)).erase i :=
      fun hm => notMem_range_self (mem_erase.mp hm).2
    have dist : |(i : ℝ) - ↑(n+1)| = ((n+1-i : ℕ) : ℝ) := by
      rw [abs_sub_comm, Nat.cast_sub (by omega), abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast (show i ≤ n+1 by omega))
    rw [range_add_one, erase_insert_of_ne ne, prod_insert out, ih, dist,
      show n + 1 - i = n - i + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    ring

lemma node_den (n i : ℕ) (hi : i ≤ n) :
    |(∏ j ∈ (range (n+1)).erase i, (node n i - node n j))⁻¹| ≤
      (↑(n.choose i) : ℝ) * 2^n := by
  have hd (j : ℕ) : |node n i - node n j| = 2 * |(i : ℝ) - j| / n := by
    have h : node n i - node n j = 2 * ((i : ℝ) - j) / n := by
      unfold node
      ring
    rw [h, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hc : ((range (n+1)).erase i).card = n := by
    rw [card_erase_of_mem (mem_range.mpr (by omega : i < n+1)), card_range]
    omega
  rw [abs_inv, Finset.abs_prod]
  simp_rw [hd]
  rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_const, hc,
    grid_distances n i hi, inv_div]
  have fp : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have gp : (0 : ℝ) < (n-i).factorial := by exact_mod_cast Nat.factorial_pos (n-i)
  apply (div_le_iff₀ (by positivity)).mpr
  refine (fact_pow n).trans_eq ?_
  have eq : (n.factorial : ℝ) =
      (n.choose i : ℝ) * i.factorial * (n-i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm
  rw [eq, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  ring
open Finset Polynomial

lemma num_bound (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ s, |x i| ≤ 1) (k : ℕ) :
    |(∏ j ∈ s, (X - C (x j))).coeff k| ≤ (2 : ℝ)^s.card := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [prod_empty, coeff_one, card_empty, pow_zero]
    split <;> simp
  | @insert i s hi ih =>
    have prev := ih (fun j hj => hx j (mem_insert_of_mem hj))
    rw [prod_insert hi, sub_mul, coeff_sub, coeff_C_mul, card_insert_of_notMem hi,
      pow_succ, mul_two, sub_eq_add_neg]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · cases k with
      | zero =>
        rw [coeff_X_mul_zero, abs_zero]
        exact pow_nonneg (by exact zero_le_two) _
      | succ k =>
        rw [coeff_X_mul]
        exact prev k
    · rw [abs_neg, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hx i (mem_insert_self _ _))).trans (prev k)

-- Interpolation on an equally spaced grid in [-1,1].
noncomputable def weight (n k i : ℕ) : ℝ :=
  (Lagrange.basis (range (n+1)) (node n) i).coeff k

lemma extract (n k l : ℕ) (hl : l ≤ n) :
    ∑ i ∈ range (n+1), weight n k i * node n i ^ l = if l = k then 1 else 0 := by
  have hd : (X ^ l : ℝ[X]).degree < ↑(range (n+1)).card := by
    rw [degree_X_pow, card_range]
    exact_mod_cast Nat.lt_succ_of_le hl
  have H := congrArg (fun p : ℝ[X] => p.coeff k) (Lagrange.eq_interpolate (node_inj n) hd)
  simp only [coeff_X_pow, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    eval_pow, eval_X] at H
  simp only [eq_comm (a := l) (b := k), H]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma weight_norm (n k : ℕ) : ∑ i ∈ range (n+1), |weight n k i| ≤ 8^n := by
  have aux (i : ℕ) (hi : i ∈ range (n+1)) :
      |weight n k i| ≤ (n.choose i : ℝ) * 2^n * 2^n := by
    unfold weight Lagrange.basis Lagrange.basisDivisor
    rw [prod_mul_distrib, ← map_prod, prod_inv_distrib, coeff_C_mul, abs_mul]
    apply mul_le_mul (node_den n i (Nat.le_of_lt_succ (mem_range.mp hi))) _
      (abs_nonneg _) (by positivity)
    have h := num_bound ((range (n+1)).erase i) (node n)
      (fun j hj => node_abs n j (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2))) k
    rw [card_erase_of_mem hi, card_range, Nat.add_sub_cancel] at h
    exact h
  apply (sum_le_sum aux).trans
  rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_pow, ← mul_pow]
  norm_num
section
variable (w : ℕ → ℕ → ℕ → ℝ)
variable (hw : ∀ n k l : ℕ, l ≤ n →
    ∑ i ∈ range (n+1), w n k i * node n i ^ l = if l = k then 1 else 0)
variable (hb : ∀ n k : ℕ, ∑ i ∈ range (n+1), |w n k i| ≤ 8^n)
variable (ha : ∀ n i : ℕ, i ≤ n → |node n i| ≤ 1)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

include hw in
lemma tensor_id (e d : ι →₀ ℕ) (h : ∑ i, d i = ∑ i, e i) :
    (∑ x ∈ Fintype.piFinset (fun i => range (e i+1)),
      (∏ i, w (e i) (e i) (x i)) * ∏ i, node (e i) (x i) ^ d i) =
    if d = e then 1 else 0 := by
  simp_rw [← prod_mul_distrib]
  rw [← prod_univ_sum (fun i => range (e i+1))
    (fun i j => w (e i) (e i) j * node (e i) j ^ d i)]
  split
  next he =>
    subst d
    exact prod_eq_one fun i _ => by rw [hw _ _ _ le_rfl, if_pos rfl]
  next he =>
    have : ∃ i, d i < e i := by
      by_contra! hle
      have hh : ∃ i, e i < d i := by
        by_contra! hge
        exact he (Finsupp.ext fun i => le_antisymm (hge i) (hle i))
      obtain ⟨i, hi⟩ := hh
      exact (sum_lt_sum (fun j (_ : j ∈ univ) => hle j) ⟨i, mem_univ i, hi⟩).ne h.symm
    obtain ⟨i, hi⟩ := this
    exact prod_eq_zero (mem_univ i) (by rw [hw _ _ _ hi.le, if_neg hi.ne])

include hb in
lemma tensor_norm (e : ι →₀ ℕ) :
    (∑ x ∈ Fintype.piFinset (fun i => range (e i+1)),
      |∏ i, w (e i) (e i) (x i)|) ≤ 8 ^ (∑ i, e i) := by
  simp_rw [abs_prod]
  rw [← prod_univ_sum (fun i => range (e i+1)) (fun i j => |w (e i) (e i) j|),
      ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun _ _ => hb _ _)

lemma weighted {α : Type} (s : Finset α) (a f : α → ℝ) {B C : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, |f i| ≤ B) (hc : ∑ i ∈ s, |a i| ≤ C) :
    |∑ i ∈ s, a i * f i| ≤ C * B := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hB)
  rw [sum_mul]
  exact sum_le_sum fun i hi => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

include hw hb ha in
lemma box (S : ℕ) (D : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → ℝ)
    (hd : ∀ d ∈ D, ∑ i, d i ≤ S) (B : ℝ) (hp : 0 ≤ B)
    (H : ∀ z : ι → ℝ, (∀ i, |z i| ≤ 1) → |∑ d ∈ D, a d * ∏ i, z i ^ d i| ≤ B)
    (e : ι →₀ ℕ) (he : e ∈ D) : |a e| ≤ 2^(6*S)*B := by
  let k := ∑ i, e i
  let A := D.filter (fun d => ∑ i, d i = k)
  have heA : e ∈ A := mem_filter.mpr ⟨he, rfl⟩
  have hom (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) :
      |∑ d ∈ A, a d * ∏ i, z i ^ d i| ≤ 8^S * B := by
    let g := fun j => ∑ d ∈ D, a d * ∏ i, (node S j * z i) ^ d i
    have hg : ∀ j ∈ range (S+1), |g j| ≤ B := by
      intro j hj
      apply H
      intro i
      rw [abs_mul]
      exact mul_le_one₀ (ha _ _ (Nat.le_of_lt_succ (mem_range.mp hj))) (abs_nonneg _) (hz i)
    have h := weighted _ (w S k) g hp hg (hb _ _)
    unfold g at h
    simp_rw [mul_sum] at h
    rw [sum_comm] at h
    suffices hEq : (∑ d ∈ D, ∑ j ∈ range (S+1),
        w S k j * (a d * ∏ i, (node S j * z i) ^ d i)) =
        ∑ d ∈ A, a d * ∏ i, z i ^ d i by rw [← hEq]; exact h
    unfold A
    rw [sum_filter]
    refine sum_congr rfl fun d hd' => ?_
    simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [← show (∑ j ∈ range (S+1), w S k j * node S j ^ (∑ i, d i)) *
        (a d * ∏ i, z i ^ d i) = (if ∑ i, d i = k then a d * ∏ i, z i ^ d i else 0) by
          rw [hw _ _ _ (hd d hd'), ite_mul, one_mul, zero_mul], sum_mul]
    exact sum_congr rfl fun j _ => by ring
  let grid := Fintype.piFinset (fun i => range (e i+1))
  let wt := fun x : ι → ℕ => ∏ i, w (e i) (e i) (x i)
  let g := fun x : ι → ℕ => ∑ d ∈ A, a d * ∏ i, node (e i) (x i) ^ d i
  have hg : ∀ x ∈ grid, |g x| ≤ 8^S * B :=
    fun x hx => hom _ fun i => ha _ _ (Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hx i)))
  have h := weighted grid wt g (by positivity) hg (tensor_norm w hb e)
  have hEq : (∑ x ∈ grid, wt x * g x) = a e := by
    unfold g
    simp_rw [mul_sum]
    rw [sum_comm]
    have aux (d) (hd' : d ∈ A) :
        (∑ x ∈ grid, wt x * (a d * ∏ i, node (e i) (x i) ^ d i)) =
        (if d = e then 1 else 0) * a d := by
      rw [← tensor_id w hw e d (mem_filter.mp hd').2, sum_mul]
      exact sum_congr rfl fun x _ => by unfold wt; ring
    rw [sum_congr rfl aux]
    simp [ite_mul, heA]
  rw [hEq] at h
  apply h.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp
  calc
    _ ≤ (8:ℝ)^S * 8^S := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hd e he)) (by positivity)
    _ = _ := by rw [← mul_pow, pow_mul]; norm_num

open MvPolynomial
include hw hb ha in
lemma scaled : PlanePoly.H1 := by
  intro m S P r B hd hr h e he
  let R := fun i : Fin m × Fin 3 => if i.2 = 2 then r i.1 else (1:ℝ)
  let a := fun d : (Fin m × Fin 3) →₀ ℕ => (↑(P.coeff d : ℤ) : ℝ) * ∏ i, R i ^ d i
  have hp : 0 ≤ B := (abs_nonneg _).trans (h (fun _ => 0) fun i => by simp [(hr i).le])
  have deg : ∀ d ∈ P.support, ∑ i, d i ≤ S := by
    intro d hmem
    have H := (le_totalDegree hmem).trans hd
    rw [Finsupp.sum_fintype _ _ (by simp)] at H
    exact H
  have bound : ∀ z : Fin m × Fin 3 → ℝ, (∀ i, |z i| ≤ 1) →
      |∑ d ∈ P.support, a d * ∏ i, z i ^ d i| ≤ B := by
    intro z hz
    have hz' : ∀ i, |R (i,0) * z (i,0)| ≤ 1 ∧ |R (i,1) * z (i,1)| ≤ 1 ∧
        |R (i,2) * z (i,2)| ≤ r i := by
      intro i
      simp only [R, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        if_false, if_true, one_mul]
      refine ⟨hz _, hz _, ?_⟩
      rw [abs_mul, abs_of_pos (hr i)]
      exact mul_le_of_le_one_right (hr i).le (hz _)
    have H := h (fun i => R i * z i) hz'
    change |P.eval₂ (algebraMap ℤ ℝ) (fun i => R i * z i)| ≤ B at H
    rw [eval₂_eq'] at H
    simpa only [a, mul_pow, prod_mul_distrib, mul_assoc, algebraMap_int_eq, Int.coe_castRingHom] using H
  have H := box w hw hb ha S P.support a deg B hp bound e he
  apply le_trans _ H
  unfold a
  rw [abs_mul, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three, R, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, if_false, if_true, one_pow, one_mul]
  have hc : 1 ≤ |(↑(P.coeff e : ℤ) : ℝ)| := by
    have hi := MvPolynomial.mem_support_iff.mp he
    exact_mod_cast (show (1:ℤ) ≤ |P.coeff e| by have := abs_pos.mpr hi; omega)
  exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hc)

end
end
end BoxInterpolation

open BoxInterpolation in
private theorem realBox : PlanePoly.H1 :=
  scaled weight extract weight_norm node_abs
end
section

-- Credit: @sashaMSU for the shifted coefficient identity and quantitative specialization.
-- The RothPart2 namespace below is copied from @ordinarybob, receipt 172691.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c9f8605459e8b5a1affac6addb98a8bc70bd277/proofs/mo-67057.R1.H2.lean
-- Only the self-contained proof of Roth’s lemma and its dependencies are used.

namespace RothPart2

open Finset

-- ### 1. Height and coordinate-wise degree bounds

noncomputable def polyHeight {m : ℕ} (P : MvPolynomial (Fin m) ℤ) : ℕ :=
  P.support.sup fun β => (MvPolynomial.coeff β P).natAbs

lemma coeff_natAbs_le_polyHeight {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (β : Fin m →₀ ℕ) :
    (MvPolynomial.coeff β P).natAbs ≤ polyHeight P := by
  by_cases hβ : β ∈ P.support
  · exact Finset.le_sup (f := fun γ => (MvPolynomial.coeff γ P).natAbs) hβ
  · have h0 : MvPolynomial.coeff β P = 0 := MvPolynomial.notMem_support_iff.mp hβ
    simp [h0]

lemma polyHeight_le_iff {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (B : ℕ) :
    polyHeight P ≤ B ↔ ∀ β : Fin m →₀ ℕ, (MvPolynomial.coeff β P).natAbs ≤ B := by
  constructor
  · intro h β
    exact (coeff_natAbs_le_polyHeight P β).trans h
  · intro h
    exact Finset.sup_le fun β _ => h β

lemma polyHeight_pos_of_ne_zero {m : ℕ} {P : MvPolynomial (Fin m) ℤ} (hP : P ≠ 0) :
    0 < polyHeight P := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨β, hβ⟩ := hne
  have hc : MvPolynomial.coeff β P ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
  have hpos : 0 < (MvPolynomial.coeff β P).natAbs := Int.natAbs_pos.mpr hc
  exact lt_of_lt_of_le hpos (coeff_natAbs_le_polyHeight P β)

def DegLe {R : Type*} [CommRing R] {m : ℕ} (P : MvPolynomial (Fin m) R) (d : Fin m → ℕ) : Prop :=
  ∀ β ∈ P.support, ∀ j : Fin m, β j ≤ d j

lemma degLe_zero {R : Type*} [CommRing R] {m : ℕ} (d : Fin m → ℕ) :
    DegLe (0 : MvPolynomial (Fin m) R) d := by
  intro β hβ
  simp at hβ

lemma degLe_add {R : Type*} [CommRing R] {m : ℕ} {P Q : MvPolynomial (Fin m) R} {d : Fin m → ℕ}
    (hP : DegLe P d) (hQ : DegLe Q d) : DegLe (P + Q) d := by
  intro β hβ j
  rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with h | h
  · exact hP β h j
  · exact hQ β h j

lemma degLe_neg {R : Type*} [CommRing R] {m : ℕ} {P : MvPolynomial (Fin m) R} {d : Fin m → ℕ}
    (hP : DegLe P d) : DegLe (-P) d := by
  intro β hβ j
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_neg, neg_ne_zero] at hβ
  exact hP β (MvPolynomial.mem_support_iff.mpr hβ) j

lemma degLe_smul {R : Type*} [CommRing R] {m : ℕ} {P : MvPolynomial (Fin m) R} {d : Fin m → ℕ}
    (c : R) (hP : DegLe P d) : DegLe (c • P) d := by
  intro β hβ j
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hβ
  have hne : MvPolynomial.coeff β P ≠ 0 := fun h => hβ (by simp [h])
  exact hP β (MvPolynomial.mem_support_iff.mpr hne) j

lemma degLe_mul {R : Type*} [CommRing R] {m : ℕ} {P Q : MvPolynomial (Fin m) R}
    {d₁ d₂ : Fin m → ℕ} (hP : DegLe P d₁) (hQ : DegLe Q d₂) :
    DegLe (P * Q) (fun j => d₁ j + d₂ j) := by
  intro β hβ j
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hβ)
  simpa only [Finsupp.add_apply] using Nat.add_le_add (hP a ha j) (hQ b hb j)

lemma degLe_sum {R : Type*} [CommRing R] {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) R) (d : Fin m → ℕ)
    (hf : ∀ i ∈ s, DegLe (f i) d) : DegLe (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degLe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact degLe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma degLe_prod {R : Type*} [CommRing R] {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) R) (d : Fin m → ℕ)
    (hf : ∀ i ∈ s, DegLe (f i) d) : DegLe (∏ i ∈ s, f i) (fun j => s.card * d j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul]
    intro β hβ j
    have h1 : β = 0 := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hβ
      by_contra hne
      exact hβ (if_neg (Ne.symm hne))
    simp [h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := degLe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    intro β hβ j
    have := h1 β hβ j
    linarith

lemma degLe_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    {P : MvPolynomial (Fin m) R} {d : Fin m → ℕ} (hP : DegLe P d) :
    DegLe (MvPolynomial.map f P) d := by
  intro β hβ j
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hβ
  have hne : MvPolynomial.coeff β P ≠ 0 := fun h => hβ (by simp [h])
  exact hP β (MvPolynomial.mem_support_iff.mpr hne) j

lemma support_card_le_of_degLe {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} {d : Fin m → ℕ} (hP : DegLe P d) :
    P.support.card ≤ ∏ j : Fin m, (d j + 1) := by
  classical
  let Box : Finset (Fin m → ℕ) := Fintype.piFinset fun j => Finset.range (d j + 1)
  have hcard : Box.card = ∏ j : Fin m, (d j + 1) := by
    simp [Box, Fintype.card_piFinset]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun β : Fin m →₀ ℕ => (β : Fin m → ℕ)) ?_ ?_
  · intro β hβ
    refine Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_
    exact Nat.lt_succ_of_le (hP β hβ j)
  · intro a _ b _ hab
    ext j
    exact congrFun hab j

lemma polyHeight_add_le {m : ℕ} (P Q : MvPolynomial (Fin m) ℤ) :
    polyHeight (P + Q) ≤ polyHeight P + polyHeight Q := by
  rw [polyHeight_le_iff]
  intro β
  rw [MvPolynomial.coeff_add]
  exact (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (coeff_natAbs_le_polyHeight P β) (coeff_natAbs_le_polyHeight Q β))

lemma polyHeight_neg {m : ℕ} (P : MvPolynomial (Fin m) ℤ) :
    polyHeight (-P) = polyHeight P := by
  apply le_antisymm
  · rw [polyHeight_le_iff]
    intro β
    rw [MvPolynomial.coeff_neg, Int.natAbs_neg]
    exact coeff_natAbs_le_polyHeight P β
  · rw [polyHeight_le_iff]
    intro β
    have := coeff_natAbs_le_polyHeight (-P) β
    rwa [MvPolynomial.coeff_neg, Int.natAbs_neg] at this

lemma polyHeight_sum_le {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℤ) :
    polyHeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyHeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, polyHeight_le_iff]
    intro β; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyHeight_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma polyHeight_mul_le {m : ℕ} (P Q : MvPolynomial (Fin m) ℤ) :
    polyHeight (P * Q) ≤ P.support.card * polyHeight P * polyHeight Q := by
  classical
  rw [polyHeight_le_iff]
  intro β
  rw [MvPolynomial.coeff_mul]
  have h1 : (∑ x ∈ HasAntidiagonal.antidiagonal β, MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q).natAbs ≤
      ∑ x ∈ (HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support),
        (MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q).natAbs := by
    have hfilt : ∑ x ∈ HasAntidiagonal.antidiagonal β, MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q =
        ∑ x ∈ (HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support),
          MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x hx hnot
      have h0 : MvPolynomial.coeff x.1 P = 0 := by
        rw [Finset.mem_filter] at hnot
        exact MvPolynomial.notMem_support_iff.mp (fun hm => hnot ⟨hx, hm⟩)
      simp [h0]
    rw [hfilt]
    have := Finset.abs_sum_le_sum_abs
      (f := fun x : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) => MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q)
      ((HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support))
    exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using this)
  have hcard : ((HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support)).card ≤ P.support.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hfst
      have hx1 : x.1 + x.2 = β := mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have hy1 : y.1 + y.2 = β := mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      have h2 : x.2 = y.2 := add_left_cancel (by rw [hx1, ← hy1, hfst])
      exact Prod.ext hfst h2
  calc (∑ x ∈ HasAntidiagonal.antidiagonal β, MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q).natAbs
      ≤ ∑ x ∈ (HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support),
          (MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q).natAbs := h1
    _ ≤ ∑ _x ∈ (HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support),
          polyHeight P * polyHeight Q := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (coeff_natAbs_le_polyHeight P x.1) (coeff_natAbs_le_polyHeight Q x.2)
    _ = ((HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support)).card * (polyHeight P * polyHeight Q) := by
        simp
    _ ≤ P.support.card * (polyHeight P * polyHeight Q) := Nat.mul_le_mul_right _ hcard
    _ = P.support.card * polyHeight P * polyHeight Q := by ring

-- ### 2. Divided Partial Derivatives (`divDeriv`)

/-- Divided partial derivative `(1/α!) ∂^α P`, defined directly over any commutative ring `R`. -/
noncomputable def divDeriv {R : Type*} [CommRing R] {m : ℕ} (α : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) R) : MvPolynomial (Fin m) R :=
  ∑ β ∈ P.support,
    if α ≤ β then
      MvPolynomial.monomial (β - α)
        ((∏ j : Fin m, (Nat.choose (β j) (α j) : R)) * MvPolynomial.coeff β P)
    else 0

lemma coeff_divDeriv {R : Type*} [CommRing R] {m : ℕ} (α γ : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) R) :
    MvPolynomial.coeff γ (divDeriv α P) =
      (∏ j : Fin m, (Nat.choose ((γ + α) j) (α j) : R)) * MvPolynomial.coeff (γ + α) P := by
  classical
  unfold divDeriv
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : γ + α ∈ P.support
  · rw [Finset.sum_eq_single (γ + α)]
    · have hle : α ≤ γ + α := le_add_left le_rfl
      rw [if_pos hle, add_tsub_cancel_right, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro β _ hne
      split_ifs with hle
      · rw [MvPolynomial.coeff_monomial]
        split_ifs with hsub
        · exfalso
          apply hne
          have h1 : β - α + α = β := tsub_add_cancel_of_le hle
          rw [← h1, hsub]
        · rfl
      · simp
    · intro habs; exact absurd hmem habs
  · have hzero : MvPolynomial.coeff (γ + α) P = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun β hβ => ?_
    split_ifs with hle
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with hsub
      · exfalso
        apply hmem
        have h1 : β - α + α = β := tsub_add_cancel_of_le hle
        rw [← hsub, h1]
        exact hβ
      · rfl
    · simp

lemma divDeriv_zero {R : Type*} [CommRing R] {m : ℕ} (P : MvPolynomial (Fin m) R) :
    divDeriv 0 P = P := by
  ext γ
  rw [coeff_divDeriv]
  simp

lemma divDeriv_zero_poly {R : Type*} [CommRing R] {m : ℕ} (α : Fin m →₀ ℕ) :
    divDeriv α (0 : MvPolynomial (Fin m) R) = 0 := by
  ext γ
  simp [coeff_divDeriv]

lemma divDeriv_add {R : Type*} [CommRing R] {m : ℕ} (α : Fin m →₀ ℕ)
    (P Q : MvPolynomial (Fin m) R) :
    divDeriv α (P + Q) = divDeriv α P + divDeriv α Q := by
  ext γ
  simp only [MvPolynomial.coeff_add, coeff_divDeriv]
  ring

lemma divDeriv_neg {R : Type*} [CommRing R] {m : ℕ} (α : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) R) :
    divDeriv α (-P) = -divDeriv α P := by
  ext γ
  simp only [MvPolynomial.coeff_neg, coeff_divDeriv]
  ring

lemma divDeriv_smul {R : Type*} [CommRing R] {m : ℕ} (α : Fin m →₀ ℕ) (c : R)
    (P : MvPolynomial (Fin m) R) :
    divDeriv α (c • P) = c • divDeriv α P := by
  ext γ
  simp only [MvPolynomial.coeff_smul, coeff_divDeriv, smul_eq_mul]
  ring

lemma divDeriv_sum {R : Type*} [CommRing R] {m : ℕ} {ι : Type*} (α : Fin m →₀ ℕ)
    (s : Finset ι) (f : ι → MvPolynomial (Fin m) R) :
    divDeriv α (∑ i ∈ s, f i) = ∑ i ∈ s, divDeriv α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divDeriv_zero_poly]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, divDeriv_add, ih]

lemma divDeriv_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (α : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (divDeriv α P) = divDeriv α (MvPolynomial.map f P) := by
  ext γ
  simp [MvPolynomial.coeff_map, coeff_divDeriv, map_mul, map_prod]

lemma divDeriv_monomial {R : Type*} [CommRing R] {m : ℕ} (α β : Fin m →₀ ℕ) (c : R) :
    divDeriv α (MvPolynomial.monomial β c) =
      if α ≤ β then
        MvPolynomial.monomial (β - α) ((∏ j : Fin m, (Nat.choose (β j) (α j) : R)) * c)
      else 0 := by
  ext γ
  rw [coeff_divDeriv, MvPolynomial.coeff_monomial]
  split_ifs with h1 h2 h3
  · rw [MvPolynomial.coeff_monomial]
    have hsub : β - α = γ := by
      rw [h1, add_tsub_cancel_right]
    rw [if_pos hsub, ← h1]
  · exfalso
    exact h2 (h1 ▸ le_add_left le_rfl)
  · rw [MvPolynomial.coeff_monomial]
    split_ifs with hsub
    · exfalso
      apply h1
      have := tsub_add_cancel_of_le h3
      rw [hsub] at this
      exact this.symm
    · simp
  · simp

lemma divDeriv_divDeriv {R : Type*} [CommRing R] {m : ℕ} (α β : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) R) :
    divDeriv α (divDeriv β P) =
      (∏ j : Fin m, (Nat.choose ((α + β) j) (α j) : R)) • divDeriv (α + β) P := by
  ext γ
  simp only [MvPolynomial.coeff_smul, coeff_divDeriv, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, add_assoc]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Finsupp.add_apply]
  norm_cast
  have hle1 : α j ≤ (α j + β j) := Nat.le_add_right _ _
  have hle2 : α j + β j ≤ γ j + (α j + β j) := Nat.le_add_left _ _
  congr 1
  have hfac1 := Nat.choose_mul_factorial_mul_factorial hle2
  have hfac2 := Nat.choose_mul_factorial_mul_factorial hle1
  have hfac3 := Nat.choose_mul_factorial_mul_factorial (show α j ≤ γ j + α j by omega)
  have hfac4 := Nat.choose_mul_factorial_mul_factorial (show β j ≤ γ j + (α j + β j) by omega)
  rw [show γ j + (α j + β j) - (α j + β j) = γ j by omega] at hfac1
  rw [show α j + β j - α j = β j by omega] at hfac2
  rw [show γ j + α j - α j = γ j by omega] at hfac3
  rw [show γ j + (α j + β j) - β j = γ j + α j by omega] at hfac4
  have hpos : 0 < (γ j).factorial * (α j).factorial * (β j).factorial := by positivity
  have heq1 : (γ j + α j).choose (α j) * (γ j + (α j + β j)).choose (β j) *
      ((γ j).factorial * (α j).factorial * (β j).factorial) =
      (γ j + (α j + β j)).factorial := by
    calc (γ j + α j).choose (α j) * (γ j + (α j + β j)).choose (β j) *
          ((γ j).factorial * (α j).factorial * (β j).factorial)
        = (γ j + (α j + β j)).choose (β j) * (β j).factorial *
          ((γ j + α j).choose (α j) * (α j).factorial * (γ j).factorial) := by ring
      _ = (γ j + (α j + β j)).choose (β j) * (β j).factorial * (γ j + α j).factorial := by
          rw [hfac3]
      _ = (γ j + (α j + β j)).factorial := hfac4
  have heq2 : (α j + β j).choose (α j) * (γ j + (α j + β j)).choose (α j + β j) *
      ((γ j).factorial * (α j).factorial * (β j).factorial) =
      (γ j + (α j + β j)).factorial := by
    calc (α j + β j).choose (α j) * (γ j + (α j + β j)).choose (α j + β j) *
          ((γ j).factorial * (α j).factorial * (β j).factorial)
        = (γ j + (α j + β j)).choose (α j + β j) *
          ((α j + β j).choose (α j) * (α j).factorial * (β j).factorial) * (γ j).factorial := by ring
      _ = (γ j + (α j + β j)).choose (α j + β j) * (α j + β j).factorial * (γ j).factorial := by
          rw [hfac2]
      _ = (γ j + (α j + β j)).factorial := hfac1
  exact Nat.eq_of_mul_eq_mul_right hpos (heq1.trans heq2.symm)

/-- Leibniz product rule for divided partial derivatives. -/
lemma divDeriv_mul {R : Type*} [CommRing R] {m : ℕ} (γ : Fin m →₀ ℕ)
    (P Q : MvPolynomial (Fin m) R) :
    divDeriv γ (P * Q) =
      ∑ ab ∈ HasAntidiagonal.antidiagonal γ, divDeriv ab.1 P * divDeriv ab.2 Q := by
  classical
  -- Prove by bilinearity on monomials!
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    induction Q using MvPolynomial.induction_on' with
    | monomial v d =>
      rw [MvPolynomial.monomial_mul, divDeriv_monomial]
      have hterm : ∀ ab : (Fin m →₀ ℕ) × (Fin m →₀ ℕ),
          divDeriv ab.1 (MvPolynomial.monomial u c) * divDeriv ab.2 (MvPolynomial.monomial v d) =
          if ab.1 ≤ u ∧ ab.2 ≤ v then
            MvPolynomial.monomial ((u - ab.1) + (v - ab.2))
              (((∏ j : Fin m, (Nat.choose (u j) (ab.1 j) : R)) *
                (∏ j : Fin m, (Nat.choose (v j) (ab.2 j) : R))) * (c * d))
          else 0 := by
        intro ab
        rw [divDeriv_monomial, divDeriv_monomial]
        by_cases h1 : ab.1 ≤ u <;> by_cases h2 : ab.2 ≤ v
        · simp only [h1, h2, and_self, ↓reduceIte, MvPolynomial.monomial_mul]
          congr 1; ring
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      simp_rw [hterm]
      ext w
      rw [MvPolynomial.coeff_sum]
      by_cases hle : γ ≤ u + v
      · rw [if_pos hle, MvPolynomial.coeff_monomial]
        by_cases hw : u + v - γ = w
        · rw [if_pos hw]
          have hchoose : (∏ j : Fin m, (Nat.choose ((u + v) j) (γ j) : R)) =
              ∑ ab ∈ HasAntidiagonal.antidiagonal γ,
                (∏ j : Fin m, (Nat.choose (u j) (ab.1 j) : R)) *
                (∏ j : Fin m, (Nat.choose (v j) (ab.2 j) : R)) := by
            have h1 : (∏ j : Fin m, (Nat.choose ((u + v) j) (γ j) : R)) =
                ∏ j : Fin m, ∑ k ∈ HasAntidiagonal.antidiagonal (γ j),
                  (Nat.choose (u j) k.1 : R) * (Nat.choose (v j) k.2 : R) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              simp only [Finsupp.add_apply]
              rw [Nat.add_choose_eq]
              push_cast
              rfl
            rw [h1, Finset.prod_univ_sum]
            -- Biject `Fintype.piFinset (fun j => antidiagonal (γ j))` with `antidiagonal γ`!
            refine Finset.sum_bij
              (fun f _ => (Finsupp.equivFunOnFinite.symm (fun j => (f j).1),
                           Finsupp.equivFunOnFinite.symm (fun j => (f j).2)))
              ?_ ?_ ?_ ?_
            · intro f hf
              rw [HasAntidiagonal.mem_antidiagonal]
              ext j
              have hj := HasAntidiagonal.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hf j)
              simpa [Finsupp.equivFunOnFinite] using hj
            · intro f₁ _ f₂ _ hfeq
              funext j
              have h1' : (f₁ j).1 = (f₂ j).1 := by
                have := congrArg (fun p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) => p.1 j) hfeq
                simpa [Finsupp.equivFunOnFinite] using this
              have h2' : (f₁ j).2 = (f₂ j).2 := by
                have := congrArg (fun p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) => p.2 j) hfeq
                simpa [Finsupp.equivFunOnFinite] using this
              exact Prod.ext h1' h2'
            · intro ab hab
              have hab' := HasAntidiagonal.mem_antidiagonal.mp hab
              refine ⟨fun j => (ab.1 j, ab.2 j), ?_, ?_⟩
              · refine Fintype.mem_piFinset.mpr fun j => HasAntidiagonal.mem_antidiagonal.mpr ?_
                have := congrArg (fun f : Fin m →₀ ℕ => f j) hab'
                simpa using this
              · ext j <;> simp [Finsupp.equivFunOnFinite]
            · intro f _
              simp [Finset.prod_mul_distrib]
          rw [hchoose, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ab hab => ?_
          have hab' := mem_antidiagonal.mp hab
          by_cases h12 : ab.1 ≤ u ∧ ab.2 ≤ v
          · rw [if_pos h12, MvPolynomial.coeff_monomial]
            have hsub : u - ab.1 + (v - ab.2) = w := by
              rw [← hw]
              ext j
              have h1 := h12.1 j
              have h2 := h12.2 j
              have h3 : ab.1 j + ab.2 j = γ j := by
                have := congrArg (fun f : Fin m →₀ ℕ => f j) hab'
                simpa using this
              simp only [Finsupp.add_apply, Finsupp.tsub_apply]
              omega
            rw [if_pos hsub]
          · rw [if_neg h12, MvPolynomial.coeff_zero]
            have hzero : (∏ j : Fin m, (Nat.choose (u j) (ab.1 j) : R)) *
                (∏ j : Fin m, (Nat.choose (v j) (ab.2 j) : R)) = 0 := by
              push Not at h12
              by_cases h1 : ab.1 ≤ u
              · have h2 := h12 h1
                obtain ⟨j, hj⟩ : ∃ j, v j < ab.2 j := by
                  by_contra hall
                  push Not at hall
                  exact h2 fun j => hall j
                have hprod : (∏ i : Fin m, (Nat.choose (v i) (ab.2 i) : R)) = 0 := by
                  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
                  simp [Nat.choose_eq_zero_of_lt hj]
                rw [hprod, mul_zero]
              · obtain ⟨j, hj⟩ : ∃ j, u j < ab.1 j := by
                  by_contra hall
                  push Not at hall
                  exact h1 fun j => hall j
                have hprod : (∏ i : Fin m, (Nat.choose (u i) (ab.1 i) : R)) = 0 := by
                  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
                  simp [Nat.choose_eq_zero_of_lt hj]
                rw [hprod, zero_mul]
            rw [hzero, zero_mul]
        · rw [if_neg hw]
          symm
          refine Finset.sum_eq_zero fun ab hab => ?_
          split_ifs with h12
          · rw [MvPolynomial.coeff_monomial, if_neg]
            intro heq
            apply hw
            rw [← heq]
            have hab' := mem_antidiagonal.mp hab
            ext j
            have h1 := h12.1 j
            have h2 := h12.2 j
            have h3 : ab.1 j + ab.2 j = γ j := by
              have := congrArg (fun f : Fin m →₀ ℕ => f j) hab'
              simpa using this
            simp only [Finsupp.add_apply, Finsupp.tsub_apply]
            omega
          · simp
      · rw [if_neg hle, MvPolynomial.coeff_zero]
        symm
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hnot : ¬ (ab.1 ≤ u ∧ ab.2 ≤ v) := by
          rintro ⟨h1, h2⟩
          apply hle
          have hab' := mem_antidiagonal.mp hab
          rw [← hab']
          exact add_le_add h1 h2
        rw [if_neg hnot, MvPolynomial.coeff_zero]
    | add Q₁ Q₂ ih₁ ih₂ =>
      simp only [mul_add, divDeriv_add, ih₁, ih₂, Finset.sum_add_distrib]
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [add_mul, divDeriv_add, ih₁, ih₂, Finset.sum_add_distrib]

/-- Connection to Mathlib's `MvPolynomial.pderiv`: `divDeriv (single j 1) P = pderiv j P`. -/
lemma divDeriv_single_one_eq_pderiv {R : Type*} [CommRing R] {m : ℕ} (j : Fin m)
    (P : MvPolynomial (Fin m) R) :
    divDeriv (Finsupp.single j 1) P = MvPolynomial.pderiv j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [divDeriv_monomial, MvPolynomial.pderiv_monomial]
    by_cases h : Finsupp.single j 1 ≤ u
    · have huj : 1 ≤ u j := by simpa using h j
      rw [if_pos h]
      have hprod : (∏ i : Fin m, (Nat.choose (u i) (Finsupp.single j 1 i) : R)) = (u j : R) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have herase : ∏ i ∈ Finset.univ.erase j,
            (Nat.choose (u i) (Finsupp.single j 1 i) : R) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [Finsupp.single_eq_of_ne hij]
        simp [herase]
      rw [hprod, mul_comm]
    · have huj : u j = 0 := by
        by_contra hne
        apply h
        intro i
        by_cases hij : i = j
        · subst hij; simp; omega
        · simp [Finsupp.single_eq_of_ne hij]
      rw [if_neg h, huj]
      simp
  | add P₁ P₂ ih₁ ih₂ =>
    rw [divDeriv_add, map_add, ih₁, ih₂]

/-- Exact multivariate Taylor formula via `divDeriv` (no calculus required!). -/
lemma eval_eq_taylor_divDeriv {R : Type*} [CommRing R] {m : ℕ}
    (P : MvPolynomial (Fin m) R) (d : Fin m → ℕ) (hP : DegLe P d) (x ξ : Fin m → R) :
    let Box := Fintype.piFinset fun j : Fin m => Finset.range (d j + 1)
    MvPolynomial.eval x P =
      ∑ α ∈ Box,
        MvPolynomial.eval ξ (divDeriv (Finsupp.equivFunOnFinite.symm α) P) *
          ∏ j : Fin m, (x j - ξ j) ^ (α j) := by
  classical
  intro Box
  -- Reduce by linearity to `P = ∑ β ∈ P.support, monomial β (coeff β P)`.
  have hPeq : P = ∑ β ∈ P.support, MvPolynomial.monomial β (MvPolynomial.coeff β P) :=
    P.as_sum
  conv_lhs => rw [hPeq]
  rw [map_sum]
  have hterm : ∀ β ∈ P.support,
      MvPolynomial.eval x (MvPolynomial.monomial β (MvPolynomial.coeff β P)) =
      ∑ α ∈ Box,
        MvPolynomial.eval ξ (divDeriv (Finsupp.equivFunOnFinite.symm α)
          (MvPolynomial.monomial β (MvPolynomial.coeff β P))) *
          ∏ j : Fin m, (x j - ξ j) ^ (α j) := by
    intro β hβ
    rw [MvPolynomial.eval_monomial]
    have hexp : (∏ j : Fin m, x j ^ β j) =
        ∏ j : Fin m, ∑ k ∈ Finset.range (d j + 1),
          if k ≤ β j then (Nat.choose (β j) k : R) * (x j - ξ j) ^ k * (ξ j) ^ (β j - k) else 0 := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hbd : β j ≤ d j := hP β hβ j
      have h1 : x j = (x j - ξ j) + ξ j := by ring
      conv_lhs => rw [h1, add_pow]
      have hsub : Finset.range (β j + 1) ⊆ Finset.range (d j + 1) :=
        Finset.range_mono (Nat.succ_le_succ hbd)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkle : k ≤ β j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [if_pos hkle]; ring
      · intro k _ hk
        have hgt : ¬ k ≤ β j := by
          intro hle; exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        rw [if_neg hgt]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hexp,
      Finset.prod_univ_sum (t := fun j => Finset.range (d j + 1)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [divDeriv_monomial]
    let αf : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm α
    by_cases hle : αf ≤ β
    · have hle' : ∀ j, α j ≤ β j := fun j => by simpa [αf] using hle j
      rw [if_pos hle, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hite : (∏ j : Fin m,
          if α j ≤ β j then (Nat.choose (β j) (α j) : R) * (x j - ξ j) ^ α j * ξ j ^ (β j - α j) else 0) =
          (∏ j : Fin m, (Nat.choose (β j) (α j) : R)) *
          (∏ j : Fin m, (x j - ξ j) ^ α j) *
          (∏ j : Fin m, ξ j ^ (β j - α j)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [if_pos (hle' j)]
      rw [hite]
      have hsub_eq : (∏ j : Fin m, ξ j ^ (β - αf) j) = ∏ j : Fin m, ξ j ^ (β j - α j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [αf]
      have hch_eq : (∏ j : Fin m, (Nat.choose (β j) (αf j) : R)) =
          ∏ j : Fin m, (Nat.choose (β j) (α j) : R) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [αf]
      rw [hsub_eq, hch_eq]
      ring
    · rw [if_neg hle, map_zero, zero_mul]
      obtain ⟨j, hj⟩ : ∃ j, ¬ α j ≤ β j := by
        by_contra hall
        push Not at hall
        exact hle fun j => by simpa [αf] using hall j
      have hz : (∏ i : Fin m,
          if α i ≤ β i then (Nat.choose (β i) (α i) : R) * (x i - ξ i) ^ α i * ξ i ^ (β i - α i) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [hz, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [hPeq]
  rw [divDeriv_sum, map_sum]

lemma degLe_divDeriv {R : Type*} [CommRing R] {m : ℕ} {P : MvPolynomial (Fin m) R}
    {d : Fin m → ℕ} (hP : DegLe P d) (α : Fin m →₀ ℕ) :
    DegLe (divDeriv α P) d := by
  intro γ hγ j
  rw [MvPolynomial.mem_support_iff, coeff_divDeriv] at hγ
  have hne : MvPolynomial.coeff (γ + α) P ≠ 0 := fun h => hγ (by simp [h])
  have hle := hP (γ + α) (MvPolynomial.mem_support_iff.mpr hne) j
  simp only [Finsupp.add_apply] at hle
  omega

lemma polyHeight_divDeriv_le {m : ℕ} {P : MvPolynomial (Fin m) ℤ} {d : Fin m → ℕ}
    (hP : DegLe P d) (α : Fin m →₀ ℕ) :
    polyHeight (divDeriv α P) ≤ (∏ j : Fin m, 2 ^ (d j)) * polyHeight P := by
  rw [polyHeight_le_iff]
  intro γ
  rw [coeff_divDeriv, Int.natAbs_mul]
  by_cases hmem : γ + α ∈ P.support
  · have hprod : (∏ j : Fin m, (Nat.choose ((γ + α) j) (α j) : ℤ)).natAbs ≤
        ∏ j : Fin m, 2 ^ (d j) := by
      have hcast : (∏ j : Fin m, (Nat.choose ((γ + α) j) (α j) : ℤ)).natAbs =
          ∏ j : Fin m, Nat.choose ((γ + α) j) (α j) := by
        rw [← Nat.cast_prod, Int.natAbs_natCast]
      rw [hcast]
      refine Finset.prod_le_prod' fun j _ => ?_
      have hle : (γ + α) j ≤ d j := hP (γ + α) hmem j
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) hle)
    exact Nat.mul_le_mul hprod (coeff_natAbs_le_polyHeight P (γ + α))
  · have h0 : MvPolynomial.coeff (γ + α) P = 0 := MvPolynomial.notMem_support_iff.mp hmem
    simp [h0]

-- ### 3. Weighted Vanishing Predicate `VanishesBelow`

/-- `P` has weighted index at least `θ` at `ξ` with respect to degree weights `d`:
every divided partial derivative `divDeriv α P` with `∑ j, α_j / d_j < θ` vanishes at `ξ`. -/
def VanishesBelow {R : Type*} [CommRing R] {m : ℕ}
    (P : MvPolynomial (Fin m) R) (ξ : Fin m → R) (d : Fin m → ℕ) (θ : ℝ) : Prop :=
  ∀ α : Fin m →₀ ℕ, (∑ j : Fin m, (α j : ℝ) / (d j : ℝ)) < θ →
    MvPolynomial.eval ξ (divDeriv α P) = 0

lemma vanishesBelow_of_le {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ₁ θ₂ : ℝ}
    (h : VanishesBelow P ξ d θ₂) (hle : θ₁ ≤ θ₂) : VanishesBelow P ξ d θ₁ :=
  fun α hα => h α (lt_of_lt_of_le hα hle)

lemma vanishesBelow_nonpos {R : Type*} [CommRing R] {m : ℕ}
    (P : MvPolynomial (Fin m) R) (ξ : Fin m → R) (d : Fin m → ℕ) {θ : ℝ} (hθ : θ ≤ 0) :
    VanishesBelow P ξ d θ := by
  intro α hα
  exfalso
  have h0 : (0 : ℝ) ≤ ∑ j : Fin m, (α j : ℝ) / (d j : ℝ) :=
    Finset.sum_nonneg fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

lemma vanishesBelow_add {R : Type*} [CommRing R] {m : ℕ}
    {P Q : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ : ℝ}
    (hP : VanishesBelow P ξ d θ) (hQ : VanishesBelow Q ξ d θ) :
    VanishesBelow (P + Q) ξ d θ := by
  intro α hα
  rw [divDeriv_add, map_add, hP α hα, hQ α hα, add_zero]

lemma vanishesBelow_neg {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ : ℝ}
    (hP : VanishesBelow P ξ d θ) : VanishesBelow (-P) ξ d θ := by
  intro α hα
  rw [divDeriv_neg, map_neg, hP α hα, neg_zero]

lemma vanishesBelow_smul {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ : ℝ}
    (c : R) (hP : VanishesBelow P ξ d θ) : VanishesBelow (c • P) ξ d θ := by
  intro α hα
  rw [divDeriv_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hP α hα, mul_zero]

lemma vanishesBelow_sum {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m) R) (ξ : Fin m → R) (d : Fin m → ℕ) (θ : ℝ)
    (hf : ∀ i ∈ s, VanishesBelow (f i) ξ d θ) : VanishesBelow (∑ i ∈ s, f i) ξ d θ := by
  intro α hα
  rw [divDeriv_sum, map_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi α hα

lemma vanishesBelow_mul {R : Type*} [CommRing R] {m : ℕ}
    {P Q : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ₁ θ₂ : ℝ}
    (hP : VanishesBelow P ξ d θ₁) (hQ : VanishesBelow Q ξ d θ₂) :
    VanishesBelow (P * Q) ξ d (θ₁ + θ₂) := by
  intro γ hγ
  rw [divDeriv_mul, map_sum]
  refine Finset.sum_eq_zero fun ab hab => ?_
  rw [map_mul]
  have hab' := mem_antidiagonal.mp hab
  have hsum : (∑ j : Fin m, (ab.1 j : ℝ) / (d j : ℝ)) +
      (∑ j : Fin m, (ab.2 j : ℝ) / (d j : ℝ)) =
      ∑ j : Fin m, (γ j : ℝ) / (d j : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ab.1 j + ab.2 j = γ j := by
      have := congrArg (fun f : Fin m →₀ ℕ => f j) hab'
      simpa using this
    rw [← add_div, ← Nat.cast_add, hj]
  by_cases h1 : (∑ j : Fin m, (ab.1 j : ℝ) / (d j : ℝ)) < θ₁
  · rw [hP ab.1 h1, zero_mul]
  · have h2 : (∑ j : Fin m, (ab.2 j : ℝ) / (d j : ℝ)) < θ₂ := by linarith
    rw [hQ ab.2 h2, mul_zero]

lemma vanishesBelow_prod {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m) R) (ξ : Fin m → R) (d : Fin m → ℕ)
    (θ : ι → ℝ) (hf : ∀ i ∈ s, VanishesBelow (f i) ξ d (θ i)) :
    VanishesBelow (∏ i ∈ s, f i) ξ d (∑ i ∈ s, θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact vanishesBelow_nonpos _ _ _ le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact vanishesBelow_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma vanishesBelow_divDeriv {R : Type*} [CommRing R] [CharZero R] [IsDomain R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ : ℝ}
    (hP : VanishesBelow P ξ d θ) (β : Fin m →₀ ℕ) :
    VanishesBelow (divDeriv β P) ξ d (θ - ∑ j : Fin m, (β j : ℝ) / (d j : ℝ)) := by
  intro α hα
  rw [divDeriv_divDeriv, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  have hsum : (∑ j : Fin m, ((α + β) j : ℝ) / (d j : ℝ)) < θ := by
    have heq : (∑ j : Fin m, ((α + β) j : ℝ) / (d j : ℝ)) =
        (∑ j : Fin m, (α j : ℝ) / (d j : ℝ)) + (∑ j : Fin m, (β j : ℝ) / (d j : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finsupp.add_apply, Nat.cast_add, add_div]
    linarith
  rw [hP (α + β) hsum, mul_zero]

lemma vanishesBelow_scale_weights {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {r : ℕ} (hr : 0 < r) {θ : ℝ} :
    VanishesBelow P ξ (fun j => r * d j) (θ / (r : ℝ)) ↔ VanishesBelow P ξ d θ := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsum : ∀ α : Fin m →₀ ℕ,
      (∑ j : Fin m, (α j : ℝ) / ((r * d j : ℕ) : ℝ)) =
        (∑ j : Fin m, (α j : ℝ) / (d j : ℝ)) / (r : ℝ) := by
    intro α
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [div_div, mul_comm]
  constructor <;> intro h α hα
  · apply h α
    rw [hsum]
    exact div_lt_div_of_pos_right hα hrR
  · apply h α
    rw [hsum] at hα
    exact (div_lt_div_iff_of_pos_right hrR).mp hα

/-- Any nonzero polynomial has some divided derivative not vanishing at `ξ` (by Taylor expansion). -/
lemma exists_eval_divDeriv_ne_zero {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} (hP : P ≠ 0) (ξ : Fin m → R) :
    ∃ α : Fin m →₀ ℕ, MvPolynomial.eval ξ (divDeriv α P) ≠ 0 := by
  classical
  -- Use `d j = sup of β j over support P`, then apply Taylor at `X`? Even simpler:
  -- Work by induction on total degree or use `P(X + ξ) ≠ 0` directly via `MvPolynomial.aeval`!
  -- Actually `eval_eq_taylor_divDeriv` over `MvPolynomial (Fin m) R` itself, with `x j = X j` and `ξ' j = C (ξ j)`!
  let d : Fin m → ℕ := fun j => P.support.sup fun β => β j
  have hdeg : DegLe P d := fun β hβ j => Finset.le_sup (f := fun γ : Fin m →₀ ℕ => γ j) hβ
  have hdegC : DegLe (MvPolynomial.map (MvPolynomial.C (σ := Fin m) (R := R)) P) d :=
    degLe_map (MvPolynomial.C (σ := Fin m) (R := R)) hdeg
  by_contra hall
  push Not at hall
  have hzero : MvPolynomial.eval MvPolynomial.X
      (MvPolynomial.map (MvPolynomial.C (σ := Fin m) (R := R)) P) = 0 := by
    rw [eval_eq_taylor_divDeriv _ d hdegC MvPolynomial.X (fun j => MvPolynomial.C (ξ j))]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [← divDeriv_map]
    have hev : MvPolynomial.eval (fun j => MvPolynomial.C (ξ j))
        (MvPolynomial.map (MvPolynomial.C (σ := Fin m) (R := R))
          (divDeriv (Finsupp.equivFunOnFinite.symm α) P)) =
        MvPolynomial.C (MvPolynomial.eval ξ (divDeriv (Finsupp.equivFunOnFinite.symm α) P)) := by
      rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
    rw [hev, hall, map_zero, zero_mul]
  have hid : MvPolynomial.eval MvPolynomial.X
      (MvPolynomial.map (MvPolynomial.C (σ := Fin m) (R := R)) P) = P := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
    conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact hP (hid.symm.trans hzero)

-- ### 1. Constant-ratio lemma (`pderiv_ratio_const`)

private lemma leadingCoeff_derivative_of_pos {K : Type*} [Field K] [CharZero K]
    {f : Polynomial K} (hf : 0 < f.natDegree) :
    f.derivative.natDegree = f.natDegree - 1 ∧
      f.derivative.leadingCoeff = (f.natDegree : K) * f.leadingCoeff := by
  have hcast : ((f.natDegree - 1 : ℕ) : K) + 1 = (f.natDegree : K) := by
    exact_mod_cast Nat.sub_add_cancel hf
  have hne : f.derivative.coeff (f.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have h1 : f.natDegree - 1 + 1 = f.natDegree := Nat.sub_add_cancel hf
    rw [h1]
    have hlc : f.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by
        rw [h0, Polynomial.natDegree_zero] at hf; omega
    have hdeg : (f.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Polynomial.leadingCoeff, hcast]
    exact mul_ne_zero hlc hdeg
  have hle : f.derivative.natDegree ≤ f.natDegree - 1 := Polynomial.natDegree_derivative_le _
  have hge : f.natDegree - 1 ≤ f.derivative.natDegree := Polynomial.le_natDegree_of_ne_zero hne
  have heq : f.derivative.natDegree = f.natDegree - 1 := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_derivative, Nat.sub_add_cancel hf, mul_comm,
    ← Polynomial.leadingCoeff, hcast]

/-- Univariate constant-ratio lemma over a field of characteristic zero. -/
lemma poly_derivative_ratio_const {K : Type*} [Field K] [CharZero K]
    (g Δ : Polynomial K) (hΔ : Δ ≠ 0)
    (h : Δ * g.derivative = g * Δ.derivative) :
    ∃ q : K, g = Polynomial.C q * Δ := by
  let q := g / Δ
  let r := g % Δ
  have hdiv : g = Δ * q + r := by
    have := EuclideanDomain.div_add_mod g Δ
    simpa [q, r] using this.symm
  have hr_deg : r.degree < Δ.degree := Polynomial.degree_mod_lt g hΔ
  have hdiff : Δ * (Δ * q.derivative + r.derivative) = r * Δ.derivative := by
    have h1 : g.derivative = Δ.derivative * q + Δ * q.derivative + r.derivative := by
      conv_lhs => rw [hdiv]
      rw [Polynomial.derivative_add, Polynomial.derivative_mul]
    rw [h1] at h
    conv_rhs at h => rw [hdiv]
    linear_combination h
  have hqd : q.derivative = 0 := by
    by_contra hqne
    have h1 : r.derivative.degree < (Δ * q.derivative).degree := by
      have hrl : r.derivative.degree ≤ r.degree := Polynomial.degree_derivative_le
      have hlt : r.derivative.degree < Δ.degree := lt_of_le_of_lt hrl hr_deg
      rw [Polynomial.degree_mul]
      have h0 : (0 : WithBot ℕ) ≤ q.derivative.degree :=
        Polynomial.zero_le_degree_iff.mpr hqne
      calc r.derivative.degree < Δ.degree := hlt
        _ = Δ.degree + 0 := (add_zero _).symm
        _ ≤ Δ.degree + q.derivative.degree := add_le_add_right h0 _
    have hdeg_lhs : (Δ * (Δ * q.derivative + r.derivative)).degree =
        Δ.degree + Δ.degree + q.derivative.degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_add_eq_left_of_degree_lt h1,
        Polynomial.degree_mul, add_assoc]
    have hdeg_rhs : (r * Δ.derivative).degree < Δ.degree + Δ.degree := by
      rcases eq_or_ne r 0 with hr0 | hrne
      · rw [hr0, zero_mul, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hΔ]
        exact WithBot.bot_lt_coe _
      · rcases eq_or_ne Δ.derivative 0 with hd0 | hdne
        · rw [hd0, mul_zero, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hΔ]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hrne,
            Polynomial.degree_eq_natDegree hdne, Polynomial.degree_eq_natDegree hΔ]
          have hrn : r.natDegree < Δ.natDegree := by
            rw [Polynomial.degree_eq_natDegree hrne, Polynomial.degree_eq_natDegree hΔ] at hr_deg
            exact WithBot.coe_lt_coe.mp hr_deg
          have hdn : Δ.derivative.natDegree ≤ Δ.natDegree :=
            (Polynomial.natDegree_derivative_le Δ).trans (Nat.sub_le _ _)
          have hlt : r.natDegree + Δ.derivative.natDegree < Δ.natDegree + Δ.natDegree := by omega
          exact_mod_cast hlt
    rw [hdiff] at hdeg_lhs
    have h0 : (0 : WithBot ℕ) ≤ q.derivative.degree :=
      Polynomial.zero_le_degree_iff.mpr hqne
    have hge : Δ.degree + Δ.degree ≤ (r * Δ.derivative).degree := by
      rw [hdeg_lhs]
      simpa [add_zero] using add_le_add_right h0 (Δ.degree + Δ.degree)
    exact not_lt_of_ge hge hdeg_rhs
  rw [hqd, mul_zero, zero_add] at hdiff
  have hr0 : r = 0 := by
    by_contra hrne
    have hnat : r.natDegree < Δ.natDegree := by
      rw [Polynomial.degree_eq_natDegree hrne, Polynomial.degree_eq_natDegree hΔ] at hr_deg
      exact WithBot.coe_lt_coe.mp hr_deg
    have hΔpos : 0 < Δ.natDegree := by omega
    by_cases hrpos : r.natDegree = 0
    · have hrd : r.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hrpos, Polynomial.derivative_C]
      rw [hrd, mul_zero] at hdiff
      have hΔd : Δ.derivative ≠ 0 := by
        intro h0
        have := Polynomial.derivative_eq_zero.mp h0
        omega
      exact (mul_ne_zero hrne hΔd) hdiff.symm
    · have hrpos' : 0 < r.natDegree := by omega
      have hlc1 : (Δ * r.derivative).leadingCoeff =
          Δ.leadingCoeff * ((r.natDegree : K) * r.leadingCoeff) := by
        rw [Polynomial.leadingCoeff_mul, (leadingCoeff_derivative_of_pos hrpos').2]
      have hlc2 : (r * Δ.derivative).leadingCoeff =
          r.leadingCoeff * ((Δ.natDegree : K) * Δ.leadingCoeff) := by
        rw [Polynomial.leadingCoeff_mul, (leadingCoeff_derivative_of_pos hΔpos).2]
      have hlceq := congrArg Polynomial.leadingCoeff hdiff
      rw [hlc1, hlc2] at hlceq
      have hne1 : Δ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hΔ
      have hne2 : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hrne
      have hdeg_eq : (r.natDegree : K) = (Δ.natDegree : K) := by
        have hsub : ((r.natDegree : K) - (Δ.natDegree : K)) * (Δ.leadingCoeff * r.leadingCoeff) = 0 := by
          linear_combination hlceq
        have h0 := (mul_eq_zero.mp hsub).resolve_right (mul_ne_zero hne1 hne2)
        exact sub_eq_zero.mp h0
      have hnat_eq : r.natDegree = Δ.natDegree := Nat.cast_injective hdeg_eq
      omega
  have hq_const : q = Polynomial.C (q.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hqd)
  refine ⟨q.coeff 0, ?_⟩
  conv_lhs => rw [hdiv, hr0, add_zero, hq_const, mul_comm]

/-- Multivariate constant-ratio lemma in `MvPolynomial (Fin m) ℚ`. -/
theorem pderiv_ratio_const : ∀ (m : ℕ) (g Δ : MvPolynomial (Fin m) ℚ),
    Δ ≠ 0 →
    (∀ j : Fin m, Δ * MvPolynomial.pderiv j g = g * MvPolynomial.pderiv j Δ) →
    ∃ q : ℚ, g = MvPolynomial.C q * Δ := by
  intro m
  induction m with
  | zero =>
    intro g Δ hΔ _
    have hg : g = MvPolynomial.C (MvPolynomial.coeff 0 g) := by
      ext β; have hβ : β = 0 := Subsingleton.elim β 0; subst hβ; simp
    have hΔc : Δ = MvPolynomial.C (MvPolynomial.coeff 0 Δ) := by
      ext β; have hβ : β = 0 := Subsingleton.elim β 0; subst hβ; simp
    have hcne : MvPolynomial.coeff 0 Δ ≠ 0 := by
      intro h0; apply hΔ; rw [hΔc, h0, map_zero]
    refine ⟨MvPolynomial.coeff 0 g / MvPolynomial.coeff 0 Δ, ?_⟩
    calc g = MvPolynomial.C (MvPolynomial.coeff 0 g) := hg
      _ = MvPolynomial.C (MvPolynomial.coeff 0 g / MvPolynomial.coeff 0 Δ * MvPolynomial.coeff 0 Δ) := by
          rw [div_mul_cancel₀ _ hcne]
      _ = MvPolynomial.C (MvPolynomial.coeff 0 g / MvPolynomial.coeff 0 Δ) *
            MvPolynomial.C (MvPolynomial.coeff 0 Δ) := map_mul MvPolynomial.C _ _
      _ = MvPolynomial.C (MvPolynomial.coeff 0 g / MvPolynomial.coeff 0 Δ) * Δ := by rw [← hΔc]
  | succ m ih =>
    intro g Δ hΔ hpderiv
    let e := MvPolynomial.finSuccEquiv ℚ m
    let K := FractionRing (MvPolynomial (Fin m) ℚ)
    let ι : MvPolynomial (Fin m) ℚ →+* K := algebraMap _ K
    have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
    let g₁ : Polynomial (MvPolynomial (Fin m) ℚ) := e g
    let Δ₁ : Polynomial (MvPolynomial (Fin m) ℚ) := e Δ
    have hΔ₁ : Δ₁ ≠ 0 := fun h => hΔ (e.injective (by simpa [Δ₁] using h))
    have hderiv0 : ∀ P : MvPolynomial (Fin (m + 1)) ℚ,
        (e P).derivative = e (MvPolynomial.pderiv 0 P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c =>
        simp [e, MvPolynomial.finSuccEquiv_apply]
      | add P₁ P₂ ih₁ ih₂ =>
        rw [map_add, Polynomial.derivative_add, ih₁, ih₂, map_add, map_add]
      | mul_X P i ihP =>
        rw [map_mul, Polynomial.derivative_mul, ihP, Derivation.leibniz]
        simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.pderiv_X]
        refine Fin.cases ?_ ?_ i
        · simp [e, MvPolynomial.finSuccEquiv_X_zero]; ring
        · intro j
          have h0 : e (MvPolynomial.X j.succ) = Polynomial.C (MvPolynomial.X j) :=
            MvPolynomial.finSuccEquiv_X_succ
          rw [h0, Polynomial.derivative_C]
          simp [Fin.succ_ne_zero]; ring
    have h1 : Δ₁ * g₁.derivative = g₁ * Δ₁.derivative := by
      rw [hderiv0 g, hderiv0 Δ, ← map_mul, ← map_mul]
      exact congrArg e (hpderiv 0)
    have h1K : Δ₁.map ι * (g₁.map ι).derivative = g₁.map ι * (Δ₁.map ι).derivative := by
      rw [Polynomial.derivative_map, Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul, h1]
    have hΔK : Δ₁.map ι ≠ 0 := by
      intro h0
      apply hΔ₁
      exact Polynomial.map_injective ι hι_inj (by simpa using h0)
    obtain ⟨qK, hqK⟩ := poly_derivative_ratio_const (g₁.map ι) (Δ₁.map ι) hΔK h1K
    obtain ⟨⟨a, ⟨b, hbmem⟩⟩, hqab⟩ :=
      IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin m) ℚ)) qK
    have hb : b ≠ 0 := nonZeroDivisors.ne_zero hbmem
    have hbg_K : (Polynomial.C b * g₁).map ι = (Polynomial.C a * Δ₁).map ι := by
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hqK,
        ← mul_assoc, ← Polynomial.C_mul]
      have hcomm : ι b * qK = ι a := by simpa [ι, mul_comm] using hqab
      rw [hcomm]
    have hbg1 : Polynomial.C b * g₁ = Polynomial.C a * Δ₁ :=
      Polynomial.map_injective ι hι_inj hbg_K
    let a' : MvPolynomial (Fin (m + 1)) ℚ := MvPolynomial.rename Fin.succ a
    let b' : MvPolynomial (Fin (m + 1)) ℚ := MvPolynomial.rename Fin.succ b
    have heC : ∀ u : MvPolynomial (Fin m) ℚ, e (MvPolynomial.rename Fin.succ u) = Polynomial.C u := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C c =>
        simp [e, MvPolynomial.finSuccEquiv_apply]
      | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
      | mul_X u j ihu =>
        rw [map_mul, MvPolynomial.rename_X, map_mul, ihu]
        have hX : e (MvPolynomial.X j.succ) = Polynomial.C (MvPolynomial.X j) :=
          MvPolynomial.finSuccEquiv_X_succ
        rw [hX, ← Polynomial.C_mul]
    have hbg : b' * g = a' * Δ := by
      apply e.injective
      rw [map_mul, map_mul, heC b, heC a]
      exact hbg1
    have hba_pderiv : ∀ j : Fin m, b * MvPolynomial.pderiv j a = a * MvPolynomial.pderiv j b := by
      intro j
      have hp_ren : ∀ u : MvPolynomial (Fin m) ℚ,
          MvPolynomial.pderiv j.succ (MvPolynomial.rename Fin.succ u) =
            MvPolynomial.rename Fin.succ (MvPolynomial.pderiv j u) := by
        intro u
        induction u using MvPolynomial.induction_on with
        | C c => simp
        | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X u i ihu =>
          rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, Derivation.leibniz]
          simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_X, ihu]
          by_cases hij : i = j
          · subst hij; simp
          · have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective m h)
            simp [hij, hij']
      have hd := congrArg (MvPolynomial.pderiv j.succ) hbg
      rw [Derivation.leibniz, Derivation.leibniz] at hd
      simp only [smul_eq_mul] at hd
      have hmul : (b' * MvPolynomial.pderiv j.succ a' - a' * MvPolynomial.pderiv j.succ b') * (Δ * Δ) = 0 := by
        have hstep := hpderiv j.succ
        linear_combination b' * Δ * (-hd) + b' * b' * hstep +
          (b' * MvPolynomial.pderiv j.succ Δ + Δ * MvPolynomial.pderiv j.succ b') * hbg
      have hΔ2 : Δ * Δ ≠ 0 := mul_ne_zero hΔ hΔ
      have h0' : b' * MvPolynomial.pderiv j.succ a' = a' * MvPolynomial.pderiv j.succ b' :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hΔ2)
      rw [hp_ren a, hp_ren b, ← map_mul, ← map_mul] at h0'
      exact MvPolynomial.rename_injective _ (Fin.succ_injective m) h0'
    obtain ⟨q, hq⟩ := ih a b hb hba_pderiv
    refine ⟨q, ?_⟩
    have ha' : a' = MvPolynomial.C q * b' := by
      dsimp only [a', b']
      rw [hq, map_mul, MvPolynomial.rename_C]
    have hb' : b' ≠ 0 := by
      intro h0
      exact hb (MvPolynomial.rename_injective _ (Fin.succ_injective m) (by simpa [b'] using h0))
    rw [ha'] at hbg
    have hmul' : b' * (g - MvPolynomial.C q * Δ) = 0 := by linear_combination hbg
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_left hb')

-- ### 2. Zero-error arithmetic sum lemma for Roth's Lemma

lemma sum_max_sub_div_ge {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hrd : r ≤ d + 1) :
    (r : ℝ) * (θ ^ 2 / 2) ≤ ∑ t : Fin r, max 0 (θ - (t.val : ℝ) / (d : ℝ)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsum_range : ∑ t : Fin r, max 0 (θ - (t.val : ℝ) / (d : ℝ)) =
      ∑ t ∈ Finset.range r, max 0 (θ - (t : ℝ) / (d : ℝ)) :=
    Fin.sum_univ_eq_sum_range (fun t : ℕ => max 0 (θ - (t : ℝ) / (d : ℝ))) r
  rw [hsum_range]
  by_cases hcase : ((r - 1 : ℕ) : ℝ) ≤ θ * (d : ℝ)
  · have hsum_eq : ∑ t ∈ Finset.range r, max 0 (θ - (t : ℝ) / (d : ℝ)) =
        ∑ t ∈ Finset.range r, (θ - (t : ℝ) / (d : ℝ)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htr : t ≤ r - 1 := by
        have := Finset.mem_range.mp ht; omega
      have hle : (t : ℝ) ≤ θ * (d : ℝ) := (Nat.cast_le.mpr htr).trans hcase
      have hge : 0 ≤ θ - (t : ℝ) / (d : ℝ) := by
        rw [sub_nonneg, div_le_iff₀ hdR]; exact hle
      exact max_eq_right hge
    rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div]
    have htri : (∑ t ∈ Finset.range r, (t : ℝ)) = (r : ℝ) * ((r - 1 : ℕ) : ℝ) / 2 := by
      have h2 : 2 * (∑ t ∈ Finset.range r, t) = r * (r - 1) := by
        rw [Finset.sum_range_id, Nat.mul_div_cancel']
        exact Nat.even_mul_pred_self r |>.two_dvd
      have h2R : (2 : ℝ) * (∑ t ∈ Finset.range r, (t : ℝ)) = (r : ℝ) * ((r - 1 : ℕ) : ℝ) := by
        have hcast := congrArg (Nat.cast (R := ℝ)) h2
        simpa [Nat.cast_mul, Nat.cast_sum] using hcast
      linarith
    rw [htri]
    have h1 : (r : ℝ) * ((r - 1 : ℕ) : ℝ) / 2 / (d : ℝ) ≤ (r : ℝ) * θ / 2 := by
      rw [div_le_iff₀ hdR]
      have hmul := mul_le_mul_of_nonneg_left hcase (Nat.cast_nonneg r)
      linarith
    have h2 : (r : ℝ) * (θ ^ 2 / 2) ≤ (r : ℝ) * (θ / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
      nlinarith
    linarith
  · push Not at hcase
    let k := ⌊θ * (d : ℝ)⌋₊
    have hk_le : (k : ℝ) ≤ θ * (d : ℝ) := Nat.floor_le (mul_nonneg hθ0 hdR.le)
    have hlt_succ : θ * (d : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt_r : k + 1 ≤ r := by
      have hlt : (k : ℝ) < ((r - 1 : ℕ) : ℝ) := lt_of_le_of_lt hk_le hcase
      have hltN : k < r - 1 := Nat.cast_lt.mp hlt
      omega
    have hsub : ∑ t ∈ Finset.range (k + 1), (θ - (t : ℝ) / (d : ℝ)) ≤
        ∑ t ∈ Finset.range r, max 0 (θ - (t : ℝ) / (d : ℝ)) := by
      calc ∑ t ∈ Finset.range (k + 1), (θ - (t : ℝ) / (d : ℝ))
          ≤ ∑ t ∈ Finset.range (k + 1), max 0 (θ - (t : ℝ) / (d : ℝ)) :=
            Finset.sum_le_sum fun t _ => le_max_right _ _
        _ ≤ ∑ t ∈ Finset.range r, max 0 (θ - (t : ℝ) / (d : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_lt_r)
              fun _ _ _ => le_max_left _ _
    have heval : ∑ t ∈ Finset.range (k + 1), (θ - (t : ℝ) / (d : ℝ)) =
        ((k + 1 : ℕ) : ℝ) * θ - ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2 / (d : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div]
      congr 1
      have h2 : 2 * (∑ t ∈ Finset.range (k + 1), t) = (k + 1) * k := by
        rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_div_cancel']
        exact Nat.even_mul_pred_self (k + 1) |>.two_dvd
      have h2R : (2 : ℝ) * (∑ t ∈ Finset.range (k + 1), (t : ℝ)) =
          ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
        have hcast := congrArg (Nat.cast (R := ℝ)) h2
        simpa [Nat.cast_mul, Nat.cast_sum] using hcast
      have hsum_eq : (∑ t ∈ Finset.range (k + 1), (t : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2 := by
        linarith
      rw [hsum_eq]
    have halg : (θ ^ 2 * (d : ℝ) + θ) / 2 ≤
        ((k + 1 : ℕ) : ℝ) * θ - ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2 / (d : ℝ) := by
      rw [← mul_le_mul_iff_left₀ hdR]
      have hlhs : (θ ^ 2 * (d : ℝ) + θ) / 2 * (d : ℝ) = ((θ * (d : ℝ)) ^ 2 + θ * (d : ℝ)) / 2 := by
        ring
      have hrhs : (((k + 1 : ℕ) : ℝ) * θ - ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2 / (d : ℝ)) * (d : ℝ) =
          ((k : ℝ) + 1) * (θ * (d : ℝ)) - ((k : ℝ) + 1) * (k : ℝ) / 2 := by
        push_cast
        field_simp [hdR.ne']
      rw [hlhs, hrhs]
      nlinarith
    have hfinal : (r : ℝ) * (θ ^ 2 / 2) ≤ (θ ^ 2 * (d : ℝ) + θ) / 2 := by
      have hrdR : (r : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hrd
      have hθsq : θ ^ 2 ≤ θ := by nlinarith
      nlinarith
    exact hfinal.trans (halg.trans (heval ▸ hsub))

-- ### 3. Base case `m = 1`: linear power divisibility over `ℤ[X]`

lemma isPrimitive_linear {p : ℤ} {q : ℕ} (hcop : IsCoprime p (q : ℤ)) :
    (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p).IsPrimitive := by
  intro r hr
  obtain ⟨g, hg⟩ := hr
  have h0 : r ∣ -p := by
    have hc := congrArg (fun f => f.coeff 0) hg
    simp at hc
    exact ⟨g.coeff 0, hc⟩
  have h0' : r ∣ p := dvd_neg.mp h0
  have h1 : r ∣ (q : ℤ) := by
    have hc := congrArg (fun f => f.coeff 1) hg
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, sub_zero] at hc
    exact ⟨g.coeff 1, hc⟩
  obtain ⟨u, v, huv⟩ := hcop
  have hdvd1 : r ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right h0' u) (dvd_mul_of_dvd_right h1 v)
  exact isUnit_of_dvd_one hdvd1

private lemma isPrimitive_pow {f : Polynomial ℤ} (hf : f.IsPrimitive) (k : ℕ) :
    (f ^ k).IsPrimitive := by
  induction k with
  | zero => simp [Polynomial.isPrimitive_one]
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hf

lemma linear_pow_dvd_int_poly {P : Polynomial ℤ} {p : ℤ} {q k : ℕ}
    (hq : 0 < q) (hcop : IsCoprime p (q : ℤ))
    (hdivQ : (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ k ∣ P.map (Int.castRingHom ℚ)) :
    (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ k ∣ P := by
  have hprim : ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ k).IsPrimitive :=
    isPrimitive_pow (isPrimitive_linear hcop) k
  rw [hprim.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ)]
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmap : ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ k).map (Int.castRingHom ℚ) =
      Polynomial.C ((q : ℚ) ^ k) * (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ k := by
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, Polynomial.map_X]
    have hlin : Polynomial.C ((Int.castRingHom ℚ) (q : ℤ)) * Polynomial.X -
        Polynomial.C ((Int.castRingHom ℚ) p) =
        Polynomial.C (q : ℚ) * (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) := by
      rw [mul_sub, ← Polynomial.C_mul]
      have hqp : (q : ℚ) * ((p : ℚ) / (q : ℚ)) = (p : ℚ) := mul_div_cancel₀ _ hq0
      rw [hqp]
      simp
    rw [hlin, mul_pow, Polynomial.C_pow]
  change ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ k).map (Int.castRingHom ℚ) ∣
    P.map (Int.castRingHom ℚ)
  rw [hmap]
  obtain ⟨Q, hQ⟩ := hdivQ
  refine ⟨Polynomial.C (((q : ℚ) ^ k)⁻¹) * Q, ?_⟩
  rw [hQ]
  have hqk : (q : ℚ) ^ k ≠ 0 := pow_ne_zero k hq0
  calc (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ k * Q
      = Polynomial.C ((q : ℚ) ^ k) * Polynomial.C (((q : ℚ) ^ k)⁻¹) *
          ((Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ k * Q) := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ hqk, map_one, one_mul]
    _ = Polynomial.C ((q : ℚ) ^ k) * (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ k *
          (Polynomial.C (((q : ℚ) ^ k)⁻¹) * Q) := by ring

-- ### 4. Generalized Wronskian Lemma (arbitrary `m`) and 1D Wronskian

lemma pderiv_divDeriv_eq {m : ℕ} (k : Fin m) (α : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) ℚ) :
    MvPolynomial.pderiv k (divDeriv α P) =
      ((α k + 1 : ℕ) : ℚ) • divDeriv (α + Finsupp.single k 1) P := by
  let ek : Fin m →₀ ℕ := Finsupp.single k 1
  change MvPolynomial.pderiv k (divDeriv α P) = ((α k + 1 : ℕ) : ℚ) • divDeriv (α + ek) P
  rw [← divDeriv_single_one_eq_pderiv, divDeriv_divDeriv, add_comm ek α]
  congr 1
  have hprod : (∏ j : Fin m, (Nat.choose ((α + ek) j) (ek j) : ℚ)) =
      (Nat.choose ((α + ek) k) (ek k) : ℚ) := by
    refine Finset.prod_eq_single k (fun j _ hjk => ?_) (fun h => absurd (Finset.mem_univ k) h)
    have h0 : ek j = 0 := by simp [ek, Ne.symm hjk]
    simp [h0]
  rw [hprod]
  simp [ek, Finsupp.single_eq_same, Nat.choose_one_right]

/-- Generalized Wronskian Lemma over `MvPolynomial (Fin m) ℚ`:
for any `r` `ℚ`-linearly independent polynomials `f : Fin r → MvPolynomial (Fin m) ℚ`,
there exist multi-indices `α : Fin r → (Fin m →₀ ℕ)` of total order `∑ j, α s j ≤ s.val`
whose generalized Wronskian determinant `det (divDeriv (α s) (f t))` is nonzero. -/
theorem exists_generalized_wronskian_ne_zero {m : ℕ} :
    ∀ (r : ℕ) (f : Fin r → MvPolynomial (Fin m) ℚ),
      LinearIndependent ℚ f →
      ∃ α : Fin r → (Fin m →₀ ℕ),
        (∀ s : Fin r, (∑ j : Fin m, α s j) ≤ s.val) ∧
        (Matrix.of fun s t : Fin r => divDeriv (α s) (f t)).det ≠ 0 := by
  intro r
  induction r with
  | zero =>
    intro f _
    refine ⟨Fin.elim0, fun s => Fin.elim0 s, ?_⟩
    simp
  | succ r ih =>
    intro f hf
    let f' : Fin r → MvPolynomial (Fin m) ℚ := fun t => f t.castSucc
    have hf' : LinearIndependent ℚ f' := hf.comp Fin.castSucc (Fin.castSucc_injective r)
    obtain ⟨α', hα'ord, hΔ⟩ := ih f' hf'
    let B : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) ℚ) :=
      Matrix.of fun s t => divDeriv (α' s) (f' t)
    let Δ : MvPolynomial (Fin m) ℚ := B.det
    have hΔne : Δ ≠ 0 := hΔ
    let M : (Fin m →₀ ℕ) → Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin m) ℚ) :=
      fun β => Matrix.of fun s t =>
        Fin.lastCases (divDeriv β (f t)) (fun s' => divDeriv (α' s') (f t)) s
    let minor : Fin (r + 1) → MvPolynomial (Fin m) ℚ := fun j =>
      (-1 : MvPolynomial (Fin m) ℚ) ^ (r + j.val) *
        (Matrix.of fun s t : Fin r => divDeriv (α' s) (f (j.succAbove t))).det
    have hdet_exp : ∀ β : Fin m →₀ ℕ,
        (M β).det = ∑ j : Fin (r + 1), minor j * divDeriv β (f j) := by
      intro β
      rw [Matrix.det_succ_row (M β) (Fin.last r)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrow : M β (Fin.last r) j = divDeriv β (f j) := by simp [M]
      have hsub : (M β).submatrix (Fin.last r).succAbove j.succAbove =
          Matrix.of fun s t : Fin r => divDeriv (α' s) (f (j.succAbove t)) := by
        ext s t
        simp [M, Fin.succAbove_last]
      rw [hrow, hsub]
      simp only [minor, Fin.val_last]
      ring
    have hminor_last : minor (Fin.last r) = Δ := by
      simp only [minor, Fin.val_last]
      have hsign : (-1 : MvPolynomial (Fin m) ℚ) ^ (r + r) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      have hmat : (Matrix.of fun s t : Fin r => divDeriv (α' s) (f ((Fin.last r).succAbove t))) = B := by
        ext s t
        simp [B, f', Fin.succAbove_last]
      rw [hsign, one_mul, hmat]
    by_contra hall
    push Not at hall
    have hzero_le : ∀ β : Fin m →₀ ℕ, (∑ j : Fin m, β j) ≤ r → (M β).det = 0 := by
      intro β hβ
      let α : Fin (r + 1) → (Fin m →₀ ℕ) := Fin.lastCases β α'
      have hord : ∀ s : Fin (r + 1), (∑ j : Fin m, α s j) ≤ s.val := by
        intro s
        refine Fin.lastCases ?_ ?_ s
        · simpa [α] using hβ
        · intro s'
          simpa [α] using hα'ord s'
      have hM : (Matrix.of fun s t : Fin (r + 1) => divDeriv (α s) (f t)) = M β := by
        ext s t
        refine Fin.lastCases ?_ ?_ s <;> simp [M, α]
      rw [← hM]
      exact hall α hord
    have hrow_zero : ∀ s : Fin r, ∑ j : Fin (r + 1), minor j * divDeriv (α' s) (f j) = 0 := by
      intro s
      rw [← hdet_exp (α' s)]
      refine Matrix.det_zero_of_row_eq (i := Fin.last r) (j := s.castSucc) (Fin.castSucc_ne_last s).symm ?_
      ext t
      simp [M]
    have hratio : ∀ (t : Fin r) (k : Fin m),
        Δ * MvPolynomial.pderiv k (minor t.castSucc) = minor t.castSucc * MvPolynomial.pderiv k Δ := by
      intro t k
      have hderiv_row : ∀ s : Fin r,
          ∑ j : Fin (r + 1), MvPolynomial.pderiv k (minor j) * divDeriv (α' s) (f j) = 0 := by
        intro s
        have h0 := congrArg (MvPolynomial.pderiv k) (hrow_zero s)
        rw [map_zero, map_sum] at h0
        have hleib : ∑ j : Fin (r + 1), MvPolynomial.pderiv k (minor j * divDeriv (α' s) (f j)) =
            (∑ j : Fin (r + 1), MvPolynomial.pderiv k (minor j) * divDeriv (α' s) (f j)) +
            (∑ j : Fin (r + 1), minor j * MvPolynomial.pderiv k (divDeriv (α' s) (f j))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Derivation.leibniz]
          simp only [smul_eq_mul]
          ring
        rw [hleib] at h0
        have hsec : ∑ j : Fin (r + 1), minor j * MvPolynomial.pderiv k (divDeriv (α' s) (f j)) = 0 := by
          have hfac : ∑ j : Fin (r + 1), minor j * MvPolynomial.pderiv k (divDeriv (α' s) (f j)) =
              MvPolynomial.C ((α' s k + 1 : ℕ) : ℚ) *
                ∑ j : Fin (r + 1), minor j * divDeriv (α' s + Finsupp.single k 1) (f j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pderiv_divDeriv_eq, MvPolynomial.smul_eq_C_mul]
            ring
          rw [hfac, ← hdet_exp (α' s + Finsupp.single k 1)]
          let ek : Fin m →₀ ℕ := Finsupp.single k 1
          have hord1 : (∑ j : Fin m, (α' s + ek) j) ≤ r := by
            have hsum_add : (∑ j : Fin m, (α' s + ek) j) = (∑ j : Fin m, α' s j) + 1 := by
              have h1 : (∑ j : Fin m, ek j) = 1 := by
                rw [Finset.sum_eq_single k (fun j _ hjk => by simp [ek, Ne.symm hjk])
                  (fun h => absurd (Finset.mem_univ k) h)]
                simp [ek]
              rw [← h1, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => rfl
            have hs := hα'ord s
            have hsr : s.val < r := s.isLt
            omega
          rw [hzero_le _ hord1, mul_zero]
        rw [hsec, add_zero] at h0
        exact h0
      let v : Fin r → MvPolynomial (Fin m) ℚ := fun i =>
        Δ * MvPolynomial.pderiv k (minor i.castSucc) - minor i.castSucc * MvPolynomial.pderiv k Δ
      have hBv : B.mulVec v = 0 := by
        ext s
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, B, Matrix.of_apply, f', v]
        have h1 := hrow_zero s
        have h2 := hderiv_row s
        rw [Fin.sum_univ_castSucc, hminor_last] at h1
        rw [Fin.sum_univ_castSucc, hminor_last] at h2
        have hlhs : ∑ i : Fin r, divDeriv (α' s) (f i.castSucc) *
              (Δ * MvPolynomial.pderiv k (minor i.castSucc) -
                minor i.castSucc * MvPolynomial.pderiv k Δ) =
            Δ * (∑ i : Fin r, MvPolynomial.pderiv k (minor i.castSucc) * divDeriv (α' s) (f i.castSucc)) -
            (MvPolynomial.pderiv k Δ) *
              (∑ i : Fin r, minor i.castSucc * divDeriv (α' s) (f i.castSucc)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hlhs]
        have h1' : ∑ i : Fin r, minor i.castSucc * divDeriv (α' s) (f i.castSucc) =
            -(Δ * divDeriv (α' s) (f (Fin.last r))) := eq_neg_of_add_eq_zero_left h1
        have h2' : ∑ i : Fin r, MvPolynomial.pderiv k (minor i.castSucc) * divDeriv (α' s) (f i.castSucc) =
            -(MvPolynomial.pderiv k Δ * divDeriv (α' s) (f (Fin.last r))) :=
          eq_neg_of_add_eq_zero_left h2
        rw [h1', h2']
        ring
      have hΔv : Δ • v = 0 := by
        have h1 := congrArg B.adjugate.mulVec hBv
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
          Matrix.smul_mulVec, Matrix.one_mulVec] at h1
        exact h1
      have hvt : Δ * v t = 0 := by
        have := congrFun hΔv t
        simpa [smul_eq_mul] using this
      exact sub_eq_zero.mp ((mul_eq_zero.mp hvt).resolve_left hΔne)
    have hconst : ∀ t : Fin r, ∃ q : ℚ, minor t.castSucc = MvPolynomial.C q * Δ :=
      fun t => pderiv_ratio_const m (minor t.castSucc) Δ hΔne (hratio t)
    choose q hq using hconst
    have h0det : (M 0).det = 0 := hzero_le 0 (by simp)
    rw [hdet_exp 0, Fin.sum_univ_castSucc, hminor_last] at h0det
    let cvec : Fin (r + 1) → ℚ := Fin.lastCases (1 : ℚ) q
    have hsum_zero : ∑ j : Fin (r + 1), cvec j • f j = 0 := by
      have hΔmul : Δ * (∑ j : Fin (r + 1), cvec j • f j) = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [cvec, Fin.lastCases_castSucc, Fin.lastCases_last, one_smul]
        rw [mul_add, Finset.mul_sum]
        have hterm : ∑ i : Fin r, Δ * (q i • f i.castSucc) =
            ∑ i : Fin r, minor i.castSucc * divDeriv 0 (f i.castSucc) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hq i, divDeriv_zero, MvPolynomial.smul_eq_C_mul]
          ring
        rw [hterm, ← divDeriv_zero (f (Fin.last r))]
        exact h0det
      exact (mul_eq_zero.mp hΔmul).resolve_left hΔne
    have h1eq0 : cvec (Fin.last r) = 0 :=
      Fintype.linearIndependent_iff.mp hf cvec hsum_zero (Fin.last r)
    simp [cvec] at h1eq0

/-- 1D Wronskian corollary: for `r` linearly independent univariate polynomials in `MvPolynomial (Fin 1) ℚ`,
the standard Wronskian `det (divDeriv (single 0 s) (g t))` is nonzero. -/
theorem wronskian_one_ne_zero {r : ℕ} (g : Fin r → MvPolynomial (Fin 1) ℚ)
    (hg : LinearIndependent ℚ g) :
    (Matrix.of fun s t : Fin r => divDeriv (Finsupp.single 0 s.val) (g t)).det ≠ 0 := by
  obtain ⟨α, hαord, hdet⟩ := exists_generalized_wronskian_ne_zero r g hg
  have hlt : ∀ s : Fin r, α s 0 < r := by
    intro s
    have h1 := hαord s
    simp only [Fin.sum_univ_one] at h1
    omega
  let φ : Fin r → Fin r := fun s => ⟨α s 0, hlt s⟩
  have hα_eq : ∀ s : Fin r, α s = Finsupp.single 0 (φ s).val := by
    intro s
    refine Finsupp.ext fun j => ?_
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    simp [φ]
  have hinj : Function.Injective φ := by
    intro s₁ s₂ hφ
    by_contra hne
    apply hdet
    refine Matrix.det_zero_of_row_eq hne ?_
    ext t
    simp only [Matrix.of_apply]
    rw [hα_eq s₁, hα_eq s₂, hφ]
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj)
  have hsub : (Matrix.of fun s t : Fin r => divDeriv (α s) (g t)) =
      (Matrix.of fun s t : Fin r => divDeriv (Finsupp.single 0 s.val) (g t)).submatrix σ id := by
    ext s t
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    rw [hα_eq s]
    rfl
  rw [hsub, Matrix.det_permute] at hdet
  intro h0
  rw [h0, mul_zero] at hdet
  exact hdet rfl

-- ### 5. Variable Splitting, Outer Product, and Primitive Integer Factorization

noncomputable def embLeft {R : Type*} [CommRing R] {m : ℕ} :
    MvPolynomial (Fin m) R →+* MvPolynomial (Fin (m + 1)) R :=
  (MvPolynomial.rename Fin.castSucc).toRingHom

noncomputable def embRight {R : Type*} [CommRing R] {m : ℕ} :
    MvPolynomial (Fin 1) R →+* MvPolynomial (Fin (m + 1)) R :=
  (MvPolynomial.rename (fun _ : Fin 1 => Fin.last m)).toRingHom

noncomputable def splitLeft {m : ℕ} (γ : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j : Fin m => γ j.castSucc)

noncomputable def splitRight {m : ℕ} (γ : Fin (m + 1) →₀ ℕ) : Fin 1 →₀ ℕ :=
  Finsupp.single 0 (γ (Fin.last m))

noncomputable def joinIdx {m : ℕ} (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) : Fin (m + 1) →₀ ℕ :=
  Finsupp.mapDomain Fin.castSucc α + Finsupp.single (Fin.last m) (β 0)

@[simp] lemma joinIdx_castSucc {m : ℕ} (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) (j : Fin m) :
    joinIdx α β j.castSucc = α j := by
  simp only [joinIdx, Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castSucc_injective m),
    Finsupp.single_apply, if_neg (Fin.castSucc_ne_last j).symm, add_zero]

@[simp] lemma joinIdx_last {m : ℕ} (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    joinIdx α β (Fin.last m) = β 0 := by
  simp only [joinIdx, Finsupp.add_apply, Finsupp.single_eq_same]
  have h0 : Finsupp.mapDomain Fin.castSucc α (Fin.last m) = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    exact Fin.castSucc_ne_last j hj
  rw [h0, zero_add]

lemma joinIdx_split {m : ℕ} (γ : Fin (m + 1) →₀ ℕ) :
    joinIdx (splitLeft γ) (splitRight γ) = γ := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [splitRight]
  · intro i
    simp [splitLeft]

lemma splitLeft_joinIdx {m : ℕ} (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    splitLeft (joinIdx α β) = α := by
  ext j; simp [splitLeft]

lemma splitRight_joinIdx {m : ℕ} (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    splitRight (joinIdx α β) = β := by
  refine Finsupp.ext fun j => ?_
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  simp [splitRight]

lemma joinIdx_add {m : ℕ} (α₁ α₂ : Fin m →₀ ℕ) (β₁ β₂ : Fin 1 →₀ ℕ) :
    joinIdx (α₁ + α₂) (β₁ + β₂) = joinIdx α₁ β₁ + joinIdx α₂ β₂ := by
  ext j
  refine Fin.lastCases ?_ ?_ j <;> simp

lemma embLeft_monomial {R : Type*} [CommRing R] {m : ℕ} (α : Fin m →₀ ℕ) (c : R) :
    embLeft (MvPolynomial.monomial α c) =
      MvPolynomial.monomial (Finsupp.mapDomain Fin.castSucc α) c := by
  simp [embLeft, AlgHom.toRingHom_eq_coe, MvPolynomial.rename_monomial]

lemma embRight_monomial {R : Type*} [CommRing R] {m : ℕ} (β : Fin 1 →₀ ℕ) (c : R) :
    embRight (m := m) (MvPolynomial.monomial β c) =
      MvPolynomial.monomial (Finsupp.single (Fin.last m) (β 0)) c := by
  simp only [embRight, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_monomial]
  congr 1
  have hβ : β = Finsupp.single 0 (β 0) := by
    refine Finsupp.ext fun i => ?_
    have hi : i = 0 := Fin.eq_zero i; subst hi; simp
  conv_lhs => rw [hβ, Finsupp.mapDomain_single]

/-- Exact outer-product coefficient identity for `embLeft U * embRight V`. -/
lemma coeff_joinIdx_embLeft_mul_embRight {R : Type*} [CommRing R] {m : ℕ}
    (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R)
    (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    MvPolynomial.coeff (joinIdx α β) (embLeft U * embRight V) =
      MvPolynomial.coeff α U * MvPolynomial.coeff β V := by
  induction U using MvPolynomial.induction_on' with
  | monomial u c₁ =>
    induction V using MvPolynomial.induction_on' with
    | monomial v c₂ =>
      rw [embLeft_monomial, embRight_monomial, MvPolynomial.monomial_mul]
      change MvPolynomial.coeff (joinIdx α β) (MvPolynomial.monomial (joinIdx u v) (c₁ * c₂)) =
        MvPolynomial.coeff α (MvPolynomial.monomial u c₁) *
          MvPolynomial.coeff β (MvPolynomial.monomial v c₂)
      simp only [MvPolynomial.coeff_monomial]
      by_cases h1 : u = α
      · subst h1
        by_cases h2 : v = β
        · subst h2; simp
        · have hne : joinIdx u v ≠ joinIdx u β := fun h => h2 (by
            have := congrArg splitRight h
            simpa [splitRight_joinIdx] using this)
          simp [h2, hne]
      · have hne : joinIdx u v ≠ joinIdx α β := fun h => h1 (by
          have := congrArg splitLeft h
          simpa [splitLeft_joinIdx] using this)
        simp [h1, hne]
    | add V₁ V₂ ih₁ ih₂ =>
      rw [map_add, mul_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, mul_add, ih₁, ih₂]
  | add U₁ U₂ ih₁ ih₂ =>
    rw [map_add, add_mul, MvPolynomial.coeff_add, MvPolynomial.coeff_add, add_mul, ih₁, ih₂]

lemma embLeft_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (U : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (embLeft U) = embLeft (MvPolynomial.map f U) := by
  simp [embLeft, AlgHom.toRingHom_eq_coe, MvPolynomial.map_rename]

lemma embRight_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (V : MvPolynomial (Fin 1) R) :
    MvPolynomial.map f (embRight (m := m) V) = embRight (MvPolynomial.map f V) := by
  simp [embRight, AlgHom.toRingHom_eq_coe, MvPolynomial.map_rename]

lemma eval_embLeft {R : Type*} [CommRing R] {m : ℕ}
    (ξ : Fin (m + 1) → R) (U : MvPolynomial (Fin m) R) :
    MvPolynomial.eval ξ (embLeft U) = MvPolynomial.eval (fun j => ξ j.castSucc) U := by
  simp [embLeft, AlgHom.toRingHom_eq_coe, MvPolynomial.eval_rename, Function.comp_def]

lemma eval_embRight {R : Type*} [CommRing R] {m : ℕ}
    (ξ : Fin (m + 1) → R) (V : MvPolynomial (Fin 1) R) :
    MvPolynomial.eval ξ (embRight (m := m) V) = MvPolynomial.eval (fun _ => ξ (Fin.last m)) V := by
  simp [embRight, AlgHom.toRingHom_eq_coe, MvPolynomial.eval_rename, Function.comp_def]

lemma divDeriv_joinIdx_embLeft_mul_embRight {R : Type*} [CommRing R] {m : ℕ}
    (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R)
    (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    divDeriv (joinIdx α β) (embLeft U * embRight V) =
      embLeft (divDeriv α U) * embRight (divDeriv β V) := by
  ext γ
  rw [← joinIdx_split γ]
  set α' := splitLeft γ
  set β' := splitRight γ
  rw [coeff_divDeriv, coeff_joinIdx_embLeft_mul_embRight, ← joinIdx_add,
    coeff_joinIdx_embLeft_mul_embRight, coeff_divDeriv, coeff_divDeriv]
  rw [Fin.prod_univ_castSucc]
  simp only [joinIdx_castSucc, joinIdx_last]
  have h1 : (∏ j : Fin 1, (Nat.choose ((β' + β) j) (β j) : R)) =
      (Nat.choose ((β' + β) 0) (β 0) : R) := Fin.prod_univ_one _
  rw [h1]
  simp only [Finsupp.add_apply]
  ring

lemma degLe_of_embLeft_mul_embRight {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    {U : MvPolynomial (Fin m) R} {V : MvPolynomial (Fin 1) R} {d : Fin (m + 1) → ℕ}
    (hU : U ≠ 0) (hV : V ≠ 0) (hUV : DegLe (embLeft U * embRight V) d) :
    DegLe U (fun j => d j.castSucc) ∧ DegLe V (fun _ => d (Fin.last m)) := by
  obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hU
  obtain ⟨β₀, hβ₀⟩ := MvPolynomial.support_nonempty.mpr hV
  constructor
  · intro α hα j
    have hmem : joinIdx α β₀ ∈ (embLeft U * embRight V).support := by
      rw [MvPolynomial.mem_support_iff, coeff_joinIdx_embLeft_mul_embRight]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hα) (MvPolynomial.mem_support_iff.mp hβ₀)
    have hle := hUV (joinIdx α β₀) hmem j.castSucc
    simpa using hle
  · intro β hβ j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hmem : joinIdx α₀ β ∈ (embLeft U * embRight V).support := by
      rw [MvPolynomial.mem_support_iff, coeff_joinIdx_embLeft_mul_embRight]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hα₀) (MvPolynomial.mem_support_iff.mp hβ)
    have hle := hUV (joinIdx α₀ β) hmem (Fin.last m)
    simpa using hle

/-- Exact height multiplicativity for polynomials in disjoint variable blocks (no Gelfond lemma needed!). -/
lemma polyHeight_embLeft_mul_embRight {m : ℕ}
    (U : MvPolynomial (Fin m) ℤ) (V : MvPolynomial (Fin 1) ℤ) :
    polyHeight (embLeft U * embRight V) = polyHeight U * polyHeight V := by
  apply le_antisymm
  · rw [polyHeight_le_iff]
    intro γ
    rw [← joinIdx_split γ, coeff_joinIdx_embLeft_mul_embRight, Int.natAbs_mul]
    exact Nat.mul_le_mul (coeff_natAbs_le_polyHeight U _) (coeff_natAbs_le_polyHeight V _)
  · by_cases hU : U = 0
    · simp [hU, polyHeight]
    by_cases hV : V = 0
    · simp [hV, polyHeight]
    obtain ⟨α, _, hαmax⟩ := Finset.exists_mem_eq_sup U.support
      (MvPolynomial.support_nonempty.mpr hU) (fun γ => (MvPolynomial.coeff γ U).natAbs)
    obtain ⟨β, _, hβmax⟩ := Finset.exists_mem_eq_sup V.support
      (MvPolynomial.support_nonempty.mpr hV) (fun γ => (MvPolynomial.coeff γ V).natAbs)
    have h1 : polyHeight U * polyHeight V =
        (MvPolynomial.coeff (joinIdx α β) (embLeft U * embRight V)).natAbs := by
      rw [coeff_joinIdx_embLeft_mul_embRight, Int.natAbs_mul, ← hαmax, ← hβmax]
      rfl
    rw [h1]
    exact coeff_natAbs_le_polyHeight _ _

/-- Splitting the vanishing index of a product in disjoint variable blocks. -/
lemma vanishesBelow_mul_split {m : ℕ}
    {U : MvPolynomial (Fin m) ℚ} {V : MvPolynomial (Fin 1) ℚ}
    {ξ : Fin (m + 1) → ℚ} {d : Fin (m + 1) → ℕ} {θ : ℝ}
    (hU : U ≠ 0) (hV : V ≠ 0)
    (hUV : VanishesBelow (embLeft U * embRight V) ξ d θ) :
    ∃ θ₁ θ₂ : ℝ, 0 ≤ θ₁ ∧ 0 ≤ θ₂ ∧ θ ≤ θ₁ + θ₂ ∧
      VanishesBelow U (fun j => ξ j.castSucc) (fun j => d j.castSucc) θ₁ ∧
      VanishesBelow V (fun _ => ξ (Fin.last m)) (fun _ => d (Fin.last m)) θ₂ := by
  classical
  have hmin : ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℚ) (hP : P ≠ 0)
      (ζ : Fin n → ℚ) (w : Fin n → ℕ),
      ∃ α₀ : Fin n →₀ ℕ,
        MvPolynomial.eval ζ (divDeriv α₀ P) ≠ 0 ∧
        VanishesBelow P ζ w (∑ j : Fin n, (α₀ j : ℝ) / (w j : ℝ)) := by
    intro n P hP ζ w
    let degP : Fin n → ℕ := fun j => P.support.sup fun γ => γ j
    let Box : Finset (Fin n →₀ ℕ) :=
      (Fintype.piFinset fun j : Fin n => Finset.range (degP j + 1)).image
        Finsupp.equivFunOnFinite.symm
    let NonZero : Finset (Fin n →₀ ℕ) := Box.filter fun α => MvPolynomial.eval ζ (divDeriv α P) ≠ 0
    have hmemBox : ∀ α : Fin n →₀ ℕ, MvPolynomial.eval ζ (divDeriv α P) ≠ 0 → α ∈ Box := by
      intro α hα
      have hne : divDeriv α P ≠ 0 := fun h0 => hα (by rw [h0, map_zero])
      obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hne
      rw [MvPolynomial.mem_support_iff, coeff_divDeriv] at hγ
      have hPne : MvPolynomial.coeff (γ + α) P ≠ 0 := fun h0 => hγ (by simp [h0])
      have hPmem : γ + α ∈ P.support := MvPolynomial.mem_support_iff.mpr hPne
      refine Finset.mem_image.mpr ⟨(α : Fin n → ℕ), ?_, by ext j; rfl⟩
      refine Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_
      have hle1 : α j ≤ (γ + α) j := by simp
      have hle2 : (γ + α) j ≤ degP j := Finset.le_sup (f := fun β : Fin n →₀ ℕ => β j) hPmem
      omega
    have hneNZ : NonZero.Nonempty := by
      obtain ⟨α, hα⟩ := exists_eval_divDeriv_ne_zero hP ζ
      exact ⟨α, Finset.mem_filter.mpr ⟨hmemBox α hα, hα⟩⟩
    obtain ⟨α₀, hα₀mem, hα₀min⟩ :=
      Finset.exists_min_image NonZero (fun α => ∑ j : Fin n, (α j : ℝ) / (w j : ℝ)) hneNZ
    refine ⟨α₀, (Finset.mem_filter.mp hα₀mem).2, ?_⟩
    intro α hαlt
    by_contra hne
    have hmem : α ∈ NonZero := Finset.mem_filter.mpr ⟨hmemBox α hne, hne⟩
    exact not_lt_of_ge (hα₀min α hmem) hαlt
  obtain ⟨α₀, hα₀ne, hUvan⟩ := hmin U hU (fun j => ξ j.castSucc) (fun j => d j.castSucc)
  obtain ⟨β₀, hβ₀ne, hVvan⟩ := hmin V hV (fun _ => ξ (Fin.last m)) (fun _ => d (Fin.last m))
  refine ⟨∑ j : Fin m, (α₀ j : ℝ) / (d j.castSucc : ℝ),
    ∑ j : Fin 1, (β₀ j : ℝ) / (d (Fin.last m) : ℝ),
    Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    ?_, hUvan, hVvan⟩
  by_contra hlt
  push Not at hlt
  have hsum_eq : (∑ j : Fin (m + 1), (joinIdx α₀ β₀ j : ℝ) / (d j : ℝ)) =
      (∑ j : Fin m, (α₀ j : ℝ) / (d j.castSucc : ℝ)) +
        (∑ j : Fin 1, (β₀ j : ℝ) / (d (Fin.last m) : ℝ)) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_one]
    simp
  have h0 := hUV (joinIdx α₀ β₀) (by linarith)
  rw [divDeriv_joinIdx_embLeft_mul_embRight, map_mul, eval_embLeft, eval_embRight] at h0
  exact mul_ne_zero hα₀ne hβ₀ne h0

/-- Primitive integer factorization of a split polynomial `W.map ℚ = embLeft U * embRight V`. -/
lemma factor_int_split {m : ℕ} {W : MvPolynomial (Fin (m + 1)) ℤ}
    {U : MvPolynomial (Fin m) ℚ} {V : MvPolynomial (Fin 1) ℚ}
    (hW : W ≠ 0)
    (hfac : MvPolynomial.map (Int.castRingHom ℚ) W = embLeft U * embRight V) :
    ∃ (U₀ : MvPolynomial (Fin m) ℤ) (V₀ : MvPolynomial (Fin 1) ℤ),
      W = embLeft U₀ * embRight V₀ ∧ U₀ ≠ 0 ∧ V₀ ≠ 0 := by
  classical
  -- Step 1: Clear denominators of U
  let D : ℕ := ∏ α ∈ U.support, (MvPolynomial.coeff α U).den
  have hDpos : 0 < D := Finset.prod_pos fun α _ => (MvPolynomial.coeff α U).pos
  have hDQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let U' : MvPolynomial (Fin m) ℤ :=
    ∑ α ∈ U.support, MvPolynomial.monomial α
      ((MvPolynomial.coeff α U).num * ((D / (MvPolynomial.coeff α U).den : ℕ) : ℤ))
  have hU'map : MvPolynomial.map (Int.castRingHom ℚ) U' = ((D : ℚ)) • U := by
    ext α
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    simp only [U', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, map_sum]
    by_cases hmem : α ∈ U.support
    · rw [Finset.sum_eq_single α (fun β _ hβα => by simp [hβα]) (fun h => absurd hmem h)]
      simp only [ite_true, map_mul, eq_intCast, Int.cast_natCast]
      set q := MvPolynomial.coeff α U
      have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem (fun β => (MvPolynomial.coeff β U).den) hmem
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hmul : (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      calc (q.num : ℚ) * ((D / q.den : ℕ) : ℚ)
          = (q.num : ℚ) / (q.den : ℚ) * ((q.den : ℚ) * ((D / q.den : ℕ) : ℚ)) := by
            field_simp [hden_ne]
        _ = q * (D : ℚ) := by rw [hmul, Rat.num_div_den]
        _ = (D : ℚ) * q := mul_comm _ _
    · rw [Finset.sum_eq_zero (fun β hβ => by simp [show β ≠ α from fun h => hmem (h ▸ hβ)])]
      have h0 : MvPolynomial.coeff α U = 0 := MvPolynomial.notMem_support_iff.mp hmem
      simp [h0]
  have hU'ne : U' ≠ 0 := by
    intro h0
    have hU0 : U = 0 := by
      have h1 : ((D : ℚ)) • U = 0 := by rw [← hU'map, h0, map_zero]
      exact (smul_eq_zero.mp h1).resolve_left hDQ
    have hW0 : MvPolynomial.map (Int.castRingHom ℚ) W = 0 := by rw [hfac, hU0, map_zero, zero_mul]
    exact hW (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hW0))
  -- Step 2: Divide U' by the gcd of its coefficients to obtain primitive U₀
  let g : ℕ := U'.support.gcd (fun α => (MvPolynomial.coeff α U').natAbs)
  have hgpos : 0 < g := by
    by_contra hg0
    have hg0' : g = 0 := by omega
    obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hU'ne
    have hdvd : g ∣ (MvPolynomial.coeff α U').natAbs := Finset.gcd_dvd hα
    rw [hg0', zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
    exact MvPolynomial.mem_support_iff.mp hα hdvd
  let U₀ : MvPolynomial (Fin m) ℤ :=
    ∑ α ∈ U'.support, MvPolynomial.monomial α (MvPolynomial.coeff α U' / (g : ℤ))
  have hU'eq : U' = MvPolynomial.C (g : ℤ) * U₀ := by
    ext α
    rw [MvPolynomial.coeff_C_mul]
    simp only [U₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hmem : α ∈ U'.support
    · rw [Finset.sum_eq_single α (fun β _ hβα => by simp [hβα]) (fun h => absurd hmem h)]
      simp only [ite_true]
      have hdvdN : g ∣ (MvPolynomial.coeff α U').natAbs := Finset.gcd_dvd hmem
      have hdvdZ : (g : ℤ) ∣ MvPolynomial.coeff α U' := Int.natCast_dvd.mpr hdvdN
      exact (Int.mul_ediv_cancel' hdvdZ).symm
    · rw [Finset.sum_eq_zero (fun β hβ => by simp [show β ≠ α from fun h => hmem (h ▸ hβ)])]
      have h0 : MvPolynomial.coeff α U' = 0 := MvPolynomial.notMem_support_iff.mp hmem
      simp [h0]
  have hU₀gcd : U₀.support.gcd (fun α => (MvPolynomial.coeff α U₀).natAbs) = 1 := by
    set g₀ := U₀.support.gcd (fun α => (MvPolynomial.coeff α U₀).natAbs)
    have hdvd : g * g₀ ∣ g := by
      refine Finset.dvd_gcd fun α hα => ?_
      have hcoeff : MvPolynomial.coeff α U' = (g : ℤ) * MvPolynomial.coeff α U₀ := by
        rw [hU'eq, MvPolynomial.coeff_C_mul]
      rw [hcoeff, Int.natAbs_mul, Int.natAbs_natCast]
      have hmem0 : α ∈ U₀.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0
        rw [h0, mul_zero] at hcoeff
        exact MvPolynomial.mem_support_iff.mp hα hcoeff
      exact Nat.mul_dvd_mul_left g (Finset.gcd_dvd hmem0)
    have hle : g * g₀ ≤ g := Nat.le_of_dvd hgpos hdvd
    have hg₀pos : 0 < g₀ := by
      by_contra h0
      have h0' : g₀ = 0 := by omega
      have hU₀ne : U₀ ≠ 0 := fun h => hU'ne (by rw [hU'eq, h, mul_zero])
      obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hU₀ne
      have hd : g₀ ∣ (MvPolynomial.coeff α U₀).natAbs := Finset.gcd_dvd hα
      rw [h0', zero_dvd_iff, Int.natAbs_eq_zero] at hd
      exact MvPolynomial.mem_support_iff.mp hα hd
    nlinarith
  -- Step 3: Set V'' = (g / D) • V so W.map ℚ = embLeft (U₀.map ℚ) * embRight V''
  let V'' : MvPolynomial (Fin 1) ℚ := ((g : ℚ) / (D : ℚ)) • V
  have hfac2 : MvPolynomial.map (Int.castRingHom ℚ) W =
      embLeft (MvPolynomial.map (Int.castRingHom ℚ) U₀) * embRight V'' := by
    have hU₀map : MvPolynomial.map (Int.castRingHom ℚ) U₀ = ((D : ℚ) / (g : ℚ)) • U := by
      have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
      have h1 : ((g : ℚ)) • MvPolynomial.map (Int.castRingHom ℚ) U₀ = ((D : ℚ)) • U := by
        rw [← hU'map, hU'eq, map_mul, MvPolynomial.map_C, MvPolynomial.smul_eq_C_mul]
        simp
      have h2 := congrArg (fun x => ((g : ℚ)⁻¹) • x) h1
      simp only [smul_smul, inv_mul_cancel₀ hgQ, one_smul] at h2
      simpa [div_eq_inv_mul] using h2
    rw [hU₀map, hfac]
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
    have hL : embLeft (((D : ℚ) / (g : ℚ)) • U) =
        MvPolynomial.C ((D : ℚ) / (g : ℚ)) * embLeft U := by
      rw [MvPolynomial.smul_eq_C_mul, map_mul]
      simp [embLeft, AlgHom.toRingHom_eq_coe]
    have hR : embRight (m := m) V'' =
        MvPolynomial.C ((g : ℚ) / (D : ℚ)) * embRight V := by
      dsimp only [V'']
      rw [MvPolynomial.smul_eq_C_mul, map_mul]
      simp [embRight, AlgHom.toRingHom_eq_coe]
    rw [hL, hR]
    have hmul1 : MvPolynomial.C (σ := Fin (m + 1)) ((D : ℚ) / (g : ℚ)) *
        MvPolynomial.C ((g : ℚ) / (D : ℚ)) = 1 := by
      rw [← map_mul MvPolynomial.C]
      have h1 : (D : ℚ) / (g : ℚ) * ((g : ℚ) / (D : ℚ)) = 1 := by field_simp [hDQ, hgQ]
      rw [h1, map_one]
    calc embLeft U * embRight V
        = 1 * (embLeft U * embRight V) := (one_mul _).symm
      _ = (MvPolynomial.C ((D : ℚ) / (g : ℚ)) * MvPolynomial.C ((g : ℚ) / (D : ℚ))) *
            (embLeft U * embRight V) := by rw [hmul1]
      _ = (MvPolynomial.C ((D : ℚ) / (g : ℚ)) * embLeft U) *
            (MvPolynomial.C ((g : ℚ) / (D : ℚ)) * embRight V) := by ring
  -- Step 4: Every coefficient of V'' has denominator 1
  have hden1 : ∀ β : Fin 1 →₀ ℕ, (MvPolynomial.coeff β V'').den = 1 := by
    intro β
    set q := MvPolynomial.coeff β V''
    have hdvd_all : ∀ α ∈ U₀.support, q.den ∣ (MvPolynomial.coeff α U₀).natAbs := by
      intro α _
      have heq := congrArg (MvPolynomial.coeff (joinIdx α β)) hfac2
      rw [MvPolynomial.coeff_map, coeff_joinIdx_embLeft_mul_embRight, MvPolynomial.coeff_map] at heq
      have heq' : ((MvPolynomial.coeff (joinIdx α β) W : ℤ) : ℚ) =
          ((MvPolynomial.coeff α U₀ : ℤ) : ℚ) * q := by
        simpa using heq
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hQ : ((MvPolynomial.coeff (joinIdx α β) W * (q.den : ℤ) : ℤ) : ℚ) =
          ((MvPolynomial.coeff α U₀ * q.num : ℤ) : ℚ) := by
        push_cast
        have hqmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
        calc ((MvPolynomial.coeff (joinIdx α β) W : ℤ) : ℚ) * (q.den : ℚ)
            = ((MvPolynomial.coeff α U₀ : ℤ) : ℚ) * (q * (q.den : ℚ)) := by rw [heq']; ring
          _ = ((MvPolynomial.coeff α U₀ : ℤ) : ℚ) * (q.num : ℚ) := by rw [hqmul]
      have hZ : MvPolynomial.coeff (joinIdx α β) W * (q.den : ℤ) = MvPolynomial.coeff α U₀ * q.num :=
        Int.cast_injective hQ
      have hdvd_prod : q.den ∣ (MvPolynomial.coeff α U₀).natAbs * q.num.natAbs := by
        rw [← Int.natAbs_mul, ← hZ, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_left q.den _
      exact q.reduced.symm.dvd_of_dvd_mul_right hdvd_prod
    have hdvd1 : q.den ∣ 1 := by
      rw [← hU₀gcd]
      exact Finset.dvd_gcd hdvd_all
    exact Nat.dvd_one.mp hdvd1
  let V₀ : MvPolynomial (Fin 1) ℤ :=
    ∑ β ∈ V''.support, MvPolynomial.monomial β (MvPolynomial.coeff β V'').num
  have hV₀map : MvPolynomial.map (Int.castRingHom ℚ) V₀ = V'' := by
    ext β
    rw [MvPolynomial.coeff_map]
    simp only [V₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, map_sum]
    by_cases hmem : β ∈ V''.support
    · rw [Finset.sum_eq_single β (fun γ _ hγβ => by simp [hγβ]) (fun h => absurd hmem h)]
      simp only [ite_true, Int.coe_castRingHom]
      have h1 := hden1 β
      have hq : ((MvPolynomial.coeff β V'').num : ℚ) / ((MvPolynomial.coeff β V'').den : ℚ) =
          MvPolynomial.coeff β V'' := Rat.num_div_den _
      rw [h1, Nat.cast_one, div_one] at hq
      exact hq
    · rw [Finset.sum_eq_zero (fun γ hγ => by simp [show γ ≠ β from fun h => hmem (h ▸ hγ)])]
      have h0 : MvPolynomial.coeff β V'' = 0 := MvPolynomial.notMem_support_iff.mp hmem
      simp [h0]
  have hWeq : W = embLeft U₀ * embRight V₀ := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_mul, embLeft_map, embRight_map, hV₀map, hfac2]
  have hU₀ne : U₀ ≠ 0 := fun h => hW (by rw [hWeq, h, map_zero, zero_mul])
  have hV₀ne : V₀ ≠ 0 := fun h => hW (by rw [hWeq, h, map_zero, mul_zero])
  exact ⟨U₀, V₀, hWeq, hU₀ne, hV₀ne⟩

-- ### 6. Univariate Base Case (`roth_lemma_one_bound`)

private noncomputable def mvOneToPoly {R : Type*} [CommRing R] :
    MvPolynomial (Fin 1) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 => Polynomial.X)

private lemma coeff_mvOneToPoly {R : Type*} [CommRing R] (P : MvPolynomial (Fin 1) R) (k : ℕ) :
    (mvOneToPoly P).coeff k = MvPolynomial.coeff (Finsupp.single 0 k) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial α c =>
    have hα : α = Finsupp.single 0 (α 0) := by
      refine Finsupp.ext fun j => ?_
      have hj : j = 0 := Fin.eq_zero j; subst hj; simp
    have heval : mvOneToPoly (MvPolynomial.monomial α c) = Polynomial.monomial (α 0) c := by
      simp only [mvOneToPoly, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_one, Polynomial.C_mul_X_pow_eq_monomial]
    rw [heval, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : α 0 = k
    · have h1 : α = Finsupp.single 0 k := by rw [hα, h]
      rw [if_pos h, if_pos h1]
    · have h1 : α ≠ Finsupp.single 0 k := fun heq => h (by
        have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) heq; simpa using this)
      rw [if_neg h, if_neg h1]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, ih₁, ih₂]

private lemma mvOneToPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Fin 1) R) :
    mvOneToPoly (MvPolynomial.map f P) = (mvOneToPoly P).map f := by
  ext k
  rw [coeff_mvOneToPoly, Polynomial.coeff_map, MvPolynomial.coeff_map, coeff_mvOneToPoly]

/-- Univariate Roth bound: if `Q ∈ ℤ[X_0]` is nonzero of degree `≤ D` (`1 ≤ D`) and vanishes to
weighted index `≥ θ > 0` at a reduced fraction `p/q` (`q > 0`, `IsCoprime p q`), then
`q ^ ⌈θ * D⌉₊ ≤ polyHeight Q`. -/
theorem roth_lemma_one_bound {Q : MvPolynomial (Fin 1) ℤ} {D : ℕ} {p : ℤ} {q : ℕ} {θ : ℝ}
    (hQ : Q ≠ 0) (hdeg : DegLe Q (fun _ => D)) (hD : 1 ≤ D)
    (hq : 0 < q) (hcop : IsCoprime p (q : ℤ)) (_hθ : 0 < θ)
    (hvan : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) Q)
      (fun _ => (p : ℚ) / (q : ℚ)) (fun _ => D) θ) :
    q ^ ⌈θ * (D : ℝ)⌉₊ ≤ polyHeight Q := by
  classical
  set k := ⌈θ * (D : ℝ)⌉₊
  set r : ℚ := (p : ℚ) / (q : ℚ)
  let Q₁ : Polynomial ℤ := mvOneToPoly Q
  let Q_Q : MvPolynomial (Fin 1) ℚ := MvPolynomial.map (Int.castRingHom ℚ) Q
  have hQ₁ne : Q₁ ≠ 0 := by
    intro h0
    apply hQ
    ext α
    have hα : α = Finsupp.single 0 (α 0) := by
      refine Finsupp.ext fun j => ?_
      have hj : j = 0 := Fin.eq_zero j; subst hj; simp
    rw [hα, ← coeff_mvOneToPoly]
    change Q₁.coeff (α 0) = _
    rw [h0, Polynomial.coeff_zero, MvPolynomial.coeff_zero]
  have hdivQ : (Polynomial.X - Polynomial.C r) ^ k ∣ Q₁.map (Int.castRingHom ℚ) := by
    rw [← mvOneToPoly_map]
    let Q_P : MvPolynomial (Fin 1) (Polynomial ℚ) := MvPolynomial.map Polynomial.C Q_Q
    have hdegP : DegLe Q_P (fun _ => D) :=
      degLe_map Polynomial.C (degLe_map (Int.castRingHom ℚ) hdeg)
    have htay := eval_eq_taylor_divDeriv Q_P (fun _ => D) hdegP
      (fun _ => Polynomial.X) (fun _ => Polynomial.C r)
    have hlhs : MvPolynomial.eval (fun _ => Polynomial.X) Q_P = mvOneToPoly Q_Q := by
      simp [Q_P, mvOneToPoly, MvPolynomial.eval_map]
    rw [hlhs] at htay
    rw [htay]
    refine Finset.dvd_sum fun α _ => ?_
    rw [Fin.prod_univ_one]
    by_cases hlt : α 0 < k
    · have hαlt : ((α 0 : ℕ) : ℝ) < θ * (D : ℝ) := Nat.lt_ceil.mp hlt
      have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
      have hwlt : (∑ j : Fin 1, ((Finsupp.equivFunOnFinite.symm α) j : ℝ) / ((D : ℕ) : ℝ)) < θ := by
        rw [Fin.sum_univ_one]
        simpa [div_lt_iff₀ hDR] using hαlt
      have hzero : MvPolynomial.eval (fun _ => r)
          (divDeriv (Finsupp.equivFunOnFinite.symm α) Q_Q) = 0 := hvan _ hwlt
      have hevC : MvPolynomial.eval (fun _ => Polynomial.C r)
          (divDeriv (Finsupp.equivFunOnFinite.symm α) Q_P) =
          Polynomial.C (MvPolynomial.eval (fun _ => r)
            (divDeriv (Finsupp.equivFunOnFinite.symm α) Q_Q)) := by
        rw [← divDeriv_map Polynomial.C, MvPolynomial.eval_map, MvPolynomial.eval₂_eq',
          MvPolynomial.eval_eq', map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_mul, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
      rw [hevC, hzero, map_zero, zero_mul]
      exact dvd_zero _
    · have hge : k ≤ α 0 := by omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ hge) _
  obtain ⟨R, hR⟩ := linear_pow_dvd_int_poly hq hcop hdivQ
  have hRne : R ≠ 0 := fun h0 => hQ₁ne (by rw [hR, h0, mul_zero])
  have hlin_lc : (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p).leadingCoeff = (q : ℤ) := by
    have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    have hdeg1 : (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p).natDegree = 1 := by
      have h1 : (Polynomial.C (q : ℤ) * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul_X _ hqZ]
      have h2 : (Polynomial.C p).natDegree = 0 := Polynomial.natDegree_C p
      have hlt : (Polynomial.C p).degree < (Polynomial.C (q : ℤ) * Polynomial.X).degree := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero (Polynomial.C_ne_zero.mpr hqZ) Polynomial.X_ne_zero),
          h1]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      rw [sub_eq_add_neg]
      have hlt' : (-Polynomial.C p).degree < (Polynomial.C (q : ℤ) * Polynomial.X).degree := by
        rwa [Polynomial.degree_neg]
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt', h1]
    rw [Polynomial.leadingCoeff, hdeg1]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, sub_zero]
  have hlc : Q₁.leadingCoeff = (q : ℤ) ^ k * R.leadingCoeff := by
    rw [hR, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, hlin_lc]
  have hRlc_pos : 1 ≤ R.leadingCoeff.natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hRne))
  have hqk_le : q ^ k ≤ Q₁.leadingCoeff.natAbs := by
    rw [hlc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right (q ^ k) hRlc_pos
  have hlc_le : Q₁.leadingCoeff.natAbs ≤ polyHeight Q := by
    rw [Polynomial.leadingCoeff, coeff_mvOneToPoly]
    exact coeff_natAbs_le_polyHeight Q _
  exact hqk_le.trans hlc_le

-- ### 7. Height Bound on Products and Determinants, and Full Roth's Lemma

private lemma polyHeight_prod_le {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℤ) (d : Fin m → ℕ) (B : ℕ)
    (hdeg : ∀ i ∈ s, DegLe (f i) d)
    (hB : ∀ i ∈ s, polyHeight (f i) ≤ B) :
    polyHeight (∏ i ∈ s, f i) ≤ ((∏ j : Fin m, 2 ^ (d j)) * B) ^ s.card := by
  classical
  set T := ∏ j : Fin m, 2 ^ (d j)
  have hcard : ∀ i ∈ s, (f i).support.card ≤ T := fun i hi =>
    (support_card_le_of_degLe (hdeg i hi)).trans
      (Finset.prod_le_prod' fun j _ => Nat.lt_two_pow_self)
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, polyHeight_le_iff]
    intro β
    rw [MvPolynomial.coeff_one]
    split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hmul := polyHeight_mul_le (f a) (∏ i ∈ s, f i)
    have ha1 := hcard a (Finset.mem_insert_self a s)
    have ha2 := hB a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hdeg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hB i (Finset.mem_insert_of_mem hi))
      (fun i hi => hcard i (Finset.mem_insert_of_mem hi))
    calc polyHeight (f a * ∏ i ∈ s, f i)
        ≤ (f a).support.card * polyHeight (f a) * polyHeight (∏ i ∈ s, f i) := hmul
      _ ≤ (T * B) * (T * B) ^ s.card :=
          Nat.mul_le_mul (Nat.mul_le_mul ha1 ha2) ih'

private lemma polyHeight_units_smul {m : ℕ} (u : ℤˣ) (P : MvPolynomial (Fin m) ℤ) :
    polyHeight (u • P) = polyHeight P := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simpa using polyHeight_neg P

private lemma ratio_chain {m : ℕ} {d : Fin (m + 2) → ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hrat : ∀ j : Fin (m + 1), (d j.succ : ℝ) ≤ γ * (d j.castSucc : ℝ)) :
    ∀ k : Fin (m + 1), (d (Fin.last (m + 1)) : ℝ) ≤ γ * (d k.castSucc : ℝ) := by
  have hstep : ∀ (a b : ℕ) (ha : a < m + 2) (hb : b < m + 2), a + 1 ≤ b →
      (d ⟨b, hb⟩ : ℝ) ≤ γ * (d ⟨a, ha⟩ : ℝ) := by
    intro a b ha hb hab
    induction b, hab using Nat.le_induction with
    | base =>
      have h := hrat ⟨a, by omega⟩
      simpa [Fin.succ, Fin.castSucc] using h
    | succ b hle ih =>
      have h1 := hrat ⟨b, by omega⟩
      have h2 := ih (by omega)
      have h1' : (d ⟨b + 1, hb⟩ : ℝ) ≤ γ * (d ⟨b, by omega⟩ : ℝ) := by
        simpa [Fin.succ, Fin.castSucc] using h1
      calc (d ⟨b + 1, hb⟩ : ℝ)
          ≤ γ * (d ⟨b, by omega⟩ : ℝ) := h1'
        _ ≤ γ * (γ * (d ⟨a, ha⟩ : ℝ)) := mul_le_mul_of_nonneg_left h2 hγ0
        _ ≤ 1 * (γ * (d ⟨a, ha⟩ : ℝ)) :=
            mul_le_mul_of_nonneg_right hγ1 (mul_nonneg hγ0 (Nat.cast_nonneg _))
        _ = γ * (d ⟨a, ha⟩ : ℝ) := one_mul _
  intro k
  exact hstep k.val (m + 1) (by omega) (by omega) (by have := k.isLt; omega)

/-- **Roth's Lemma (1955), qualitative existential form:**
For every `m ≥ 0` (working in `m + 1` variables) and every `η > 0`, there exist `γ ∈ (0, 1]`
and `B ≥ 1` such that no nonzero integer polynomial `P` of coordinate degrees `≤ d` satisfying
the degree-ratio decay `d_{j+1} ≤ γ d_j` and height-denominator domination
`(H(P) * ∏ 2^{d_i})^B < q_j^{d_j}` can vanish to weighted index `≥ η` at reduced rationals `p_j / q_j`. -/
theorem roth_lemma : ∀ (m : ℕ) (η : ℝ), 0 < η →
    ∃ (γ : ℝ) (B : ℕ), 0 < γ ∧ γ ≤ 1 ∧ 1 ≤ B ∧
      ∀ (P : MvPolynomial (Fin (m + 1)) ℤ) (d : Fin (m + 1) → ℕ)
        (p : Fin (m + 1) → ℤ) (q : Fin (m + 1) → ℕ),
        P ≠ 0 →
        DegLe P d →
        (∀ j, 1 ≤ d j) →
        (∀ j, 0 < q j) →
        (∀ j, IsCoprime (p j) (q j : ℤ)) →
        (∀ j : Fin m, (d j.succ : ℝ) ≤ γ * (d j.castSucc : ℝ)) →
        (∀ j : Fin (m + 1),
          ((polyHeight P : ℝ) * (∏ i : Fin (m + 1), (2 : ℝ) ^ (d i))) ^ B < (q j : ℝ) ^ (d j)) →
        ¬ VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
            (fun j => (p j : ℚ) / (q j : ℚ)) d η := by
  intro m
  induction m with
  | zero =>
    intro η hη
    let B := ⌈1 / η⌉₊ + 1
    refine ⟨1, B, zero_lt_one, le_rfl, by omega, ?_⟩
    intro P d p q hP hdeg hd hq hcop _ hdom hvan
    have hdeg0 : DegLe P (fun _ => d 0) := fun α hα j => by
      rw [Fin.eq_zero j]; exact hdeg α hα 0
    have hvan0 : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
        (fun _ => (p 0 : ℚ) / (q 0 : ℚ)) (fun _ => d 0) η := by
      have hξ : (fun j : Fin 1 => (p j : ℚ) / (q j : ℚ)) = (fun _ => (p 0 : ℚ) / (q 0 : ℚ)) :=
        funext fun j => by rw [Fin.eq_zero j]
      intro α hα
      rw [← hξ]
      apply hvan α
      simpa [Fin.sum_univ_one] using hα
    have h1 : q 0 ^ ⌈η * (d 0 : ℝ)⌉₊ ≤ polyHeight P :=
      roth_lemma_one_bound hP hdeg0 (hd 0) (hq 0) (hcop 0) hη hvan0
    have hB_ge : 1 ≤ η * (B : ℝ) := by
      have hceil : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil (1 / η)
      have hle : (⌈1 / η⌉₊ : ℝ) ≤ (B : ℝ) := by
        dsimp only [B]; push_cast; linarith
      have := (div_le_iff₀ hη).mp (hceil.trans hle)
      linarith
    set k := ⌈η * (d 0 : ℝ)⌉₊
    have hdk : d 0 ≤ B * k := by
      have hk : η * (d 0 : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
      have hR : (d 0 : ℝ) ≤ (B : ℝ) * (k : ℝ) := by
        calc (d 0 : ℝ) = 1 * (d 0 : ℝ) := (one_mul _).symm
          _ ≤ (η * (B : ℝ)) * (d 0 : ℝ) :=
              mul_le_mul_of_nonneg_right hB_ge (Nat.cast_nonneg _)
          _ = (B : ℝ) * (η * (d 0 : ℝ)) := by ring
          _ ≤ (B : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
      exact_mod_cast hR
    have hq_ge1 : (1 : ℝ) ≤ (q 0 : ℝ) := by exact_mod_cast hq 0
    have hpow : (q 0 : ℝ) ^ (d 0) ≤ (polyHeight P : ℝ) ^ B := by
      calc (q 0 : ℝ) ^ (d 0)
          ≤ (q 0 : ℝ) ^ (B * k) := pow_le_pow_right₀ hq_ge1 hdk
        _ = ((q 0 : ℝ) ^ k) ^ B := by rw [mul_comm, pow_mul]
        _ ≤ (polyHeight P : ℝ) ^ B := by
            gcongr
            exact_mod_cast h1
    have h2ge1 : (1 : ℝ) ≤ ∏ i : Fin 1, (2 : ℝ) ^ (d i) := by
      rw [Fin.prod_univ_one]
      exact one_le_pow₀ (by norm_num)
    have hHge0 : (0 : ℝ) ≤ (polyHeight P : ℝ) := Nat.cast_nonneg _
    have hle_dom : (polyHeight P : ℝ) ^ B ≤
        ((polyHeight P : ℝ) * (∏ i : Fin 1, (2 : ℝ) ^ (d i))) ^ B := by
      gcongr
      exact le_mul_of_one_le_right hHge0 h2ge1
    exact not_lt_of_ge (hpow.trans hle_dom) (hdom 0)
  | succ m ih =>
    intro η hη
    let η₀ := min η 1
    have hη₀_pos : 0 < η₀ := lt_min hη zero_lt_one
    have hη₀_le1 : η₀ ≤ 1 := min_le_right η 1
    have hη₀_leη : η₀ ≤ η := min_le_left η 1
    let η' := η₀ ^ 2 / 16
    have hη'_pos : 0 < η' := by positivity
    obtain ⟨γ', B', hγ'_pos, hγ'_le1, hB'_ge1, hIH⟩ := ih η' hη'_pos
    let γ := min γ' (η₀ / 2)
    have hγ_pos : 0 < γ := lt_min hγ'_pos (by linarith)
    have hγ_le1 : γ ≤ 1 := (min_le_left _ _).trans hγ'_le1
    have hγ_leγ' : γ ≤ γ' := min_le_left _ _
    have hγ_leη2 : γ ≤ η₀ / 2 := min_le_right _ _
    let K := ⌈1 / η'⌉₊ + 1
    let B := max (4 * B') (3 * K)
    have hB_ge1 : 1 ≤ B := le_trans (by omega) (le_max_left (4 * B') (3 * K))
    refine ⟨γ, B, hγ_pos, hγ_le1, hB_ge1, ?_⟩
    intro P d p q hP hdeg hd hq hcop hrat hdom hvan
    have hvan0 : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
        (fun j => (p j : ℚ) / (q j : ℚ)) d η₀ := vanishesBelow_of_le hvan hη₀_leη
    -- Step 1: Decompose P.map ℚ = ∑_{t : Fin r} embLeft (u t) * embRight (v t) with u, v linearly independent
    let dm := d (Fin.last (m + 1))
    have hdm_pos : 1 ≤ dm := hd (Fin.last (m + 1))
    let Pcoeff : Fin (dm + 1) → MvPolynomial (Fin (m + 1)) ℚ := fun k =>
      ∑ α ∈ P.support.image splitLeft,
        MvPolynomial.monomial α
          ((MvPolynomial.coeff (joinIdx α (Finsupp.single 0 k.val)) P : ℤ) : ℚ)
    have hP_decomp_raw : MvPolynomial.map (Int.castRingHom ℚ) P =
        ∑ k : Fin (dm + 1), embLeft (Pcoeff k) * embRight (MvPolynomial.X 0 ^ k.val) := by
      ext γ'
      rw [← joinIdx_split γ', MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
      set α := splitLeft γ'
      set β := splitRight γ'
      have hterm : ∀ k : Fin (dm + 1),
          MvPolynomial.coeff (joinIdx α β)
            (embLeft (Pcoeff k) * embRight (MvPolynomial.X 0 ^ k.val)) =
          if β 0 = k.val then MvPolynomial.coeff α (Pcoeff k) else 0 := by
        intro k
        rw [coeff_joinIdx_embLeft_mul_embRight]
        have hX : MvPolynomial.X (R := ℚ) (0 : Fin 1) ^ k.val =
            MvPolynomial.monomial (Finsupp.single 0 k.val) (1 : ℚ) := by
          rw [MvPolynomial.X_pow_eq_monomial]
        rw [hX, MvPolynomial.coeff_monomial]
        have hiff : Finsupp.single (0 : Fin 1) k.val = β ↔ β 0 = k.val := by
          constructor
          · intro h; have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h; simpa using this.symm
          · intro h; refine Finsupp.ext fun j => ?_; have hj : j = 0 := Fin.eq_zero j; subst hj; simp [h]
        by_cases h : β 0 = k.val
        · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
        · rw [if_neg (fun he => h (hiff.mp he)), if_neg h, mul_zero]
      simp only [hterm]
      by_cases hβle : β 0 ≤ dm
      · let k₀ : Fin (dm + 1) := ⟨β 0, by omega⟩
        rw [Finset.sum_eq_single k₀ (fun k _ hk => if_neg (fun h => hk (Fin.ext h.symm)))
          (fun h => absurd (Finset.mem_univ k₀) h), if_pos rfl]
        simp only [Pcoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hmem : α ∈ P.support.image splitLeft
        · rw [Finset.sum_eq_single α (fun a _ ha => if_neg ha) (fun h => absurd hmem h), if_pos rfl]
          have hβeq : Finsupp.single 0 k₀.val = β := by
            refine Finsupp.ext fun j => ?_; have hj : j = 0 := Fin.eq_zero j; subst hj; simp [k₀]
          rw [hβeq]; rfl
        · rw [Finset.sum_eq_zero (fun a ha => if_neg (fun h => hmem (by rwa [← h])))]
          have hnot : joinIdx α β ∉ P.support := fun h =>
            hmem (Finset.mem_image.mpr ⟨joinIdx α β, h, splitLeft_joinIdx α β⟩)
          have h0 := MvPolynomial.notMem_support_iff.mp hnot
          simp [h0]
      · rw [Finset.sum_eq_zero (fun k _ => if_neg (fun h => hβle (by omega)))]
        have hnot : joinIdx α β ∉ P.support := fun h => by
          have hle := hdeg (joinIdx α β) h (Fin.last (m + 1))
          simp only [joinIdx_last] at hle
          exact hβle hle
        have h0 := MvPolynomial.notMem_support_iff.mp hnot
        simp [h0]
    let Msub : Submodule ℚ (MvPolynomial (Fin (m + 1)) ℚ) :=
      Submodule.span ℚ (Set.range Pcoeff)
    have hfinM : Module.Finite ℚ Msub :=
      Module.Finite.span_of_finite ℚ (Set.finite_range Pcoeff)
    let r := Module.finrank ℚ Msub
    let b : Module.Basis (Fin r) ℚ Msub := Module.finBasis ℚ Msub
    have hr_le : r ≤ dm + 1 := by
      have hspan : Module.finrank ℚ Msub ≤ (Finset.univ.image Pcoeff).card := by
        simpa [Msub] using finrank_span_le_card (R := ℚ) (s := Set.range Pcoeff)
      exact hspan.trans (by simpa using (Finset.card_image_le (s := Finset.univ) (f := Pcoeff)))
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr0' : r = 0 := by omega
      have hsub_bot : Msub = ⊥ := Submodule.finrank_eq_zero.mp hr0'
      have hall0 : ∀ k : Fin (dm + 1), Pcoeff k = 0 := by
        intro k
        have hmem : Pcoeff k ∈ Msub := Submodule.subset_span (Set.mem_range_self k)
        rw [hsub_bot, Submodule.mem_bot] at hmem
        exact hmem
      have hP0 : MvPolynomial.map (Int.castRingHom ℚ) P = 0 := by
        rw [hP_decomp_raw]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hall0 k, map_zero, zero_mul]
      exact hP (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hP0))
    let u : Fin r → MvPolynomial (Fin (m + 1)) ℚ := fun t => (b t : MvPolynomial (Fin (m + 1)) ℚ)
    let ccoef : Fin (dm + 1) → Fin r → ℚ := fun k t =>
      b.repr ⟨Pcoeff k, Submodule.subset_span (Set.mem_range_self k)⟩ t
    let v : Fin r → MvPolynomial (Fin 1) ℚ := fun t =>
      ∑ k : Fin (dm + 1), MvPolynomial.C (ccoef k t) * MvPolynomial.X 0 ^ k.val
    have hu_li : LinearIndependent ℚ u :=
      b.linearIndependent.map' Msub.subtype (Submodule.ker_subtype Msub)
    have hv_li : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hgk : ∀ k : Fin (dm + 1), ∑ t : Fin r, g t * ccoef k t = 0 := by
        intro k
        have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single 0 k.val)) hg
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
        have hterm : ∀ t : Fin r,
            MvPolynomial.coeff (Finsupp.single 0 k.val) (g t • v t) = g t * ccoef k t := by
          intro t
          rw [MvPolynomial.coeff_smul, smul_eq_mul]
          congr 1
          simp only [v, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single k (fun k' _ hk' => ?_) (fun h => absurd (Finset.mem_univ k) h)]
          · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.coeff_monomial, if_pos rfl]
          · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.coeff_monomial, if_neg]
            intro heq
            apply hk'
            ext
            have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) heq
            simpa using this
        simpa [hterm] using hcoeff
      let φ : Msub →ₗ[ℚ] ℚ := b.constr ℚ g
      have hφ_zero : ∀ x : Msub, φ x = 0 := by
        intro ⟨x, hx⟩
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨k, rfl⟩ := hy
          have hrep := (b.sum_repr ⟨Pcoeff k, Submodule.subset_span (Set.mem_range_self k)⟩).symm
          conv_lhs => rw [hrep]
          rw [map_sum]
          have : ∑ t : Fin r, φ (ccoef k t • b t) = ∑ t : Fin r, g t * ccoef k t := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [map_smul, smul_eq_mul, Module.Basis.constr_basis, mul_comm]
          rw [this, hgk k]
        | zero => exact map_zero φ
        | add x y hx hy ihx ihy =>
          change φ (⟨x, hx⟩ + ⟨y, hy⟩) = 0
          rw [map_add, ihx, ihy, add_zero]
        | smul a x hx ihx =>
          change φ (a • ⟨x, hx⟩) = 0
          rw [map_smul, ihx, smul_zero]
      intro t
      have := hφ_zero (b t)
      simpa [φ] using this
    have hP_uv : MvPolynomial.map (Int.castRingHom ℚ) P =
        ∑ t : Fin r, embLeft (u t) * embRight (v t) := by
      rw [hP_decomp_raw]
      have hPk : ∀ k : Fin (dm + 1), Pcoeff k = ∑ t : Fin r, (ccoef k t) • u t := by
        intro k
        have h := (b.sum_repr ⟨Pcoeff k, Submodule.subset_span (Set.mem_range_self k)⟩).symm
        have hsub := congrArg Msub.subtype h
        rw [map_sum] at hsub
        simp only [map_smul, Submodule.subtype_apply] at hsub
        exact hsub
      calc ∑ k : Fin (dm + 1), embLeft (Pcoeff k) * embRight (MvPolynomial.X 0 ^ k.val)
          = ∑ k : Fin (dm + 1), ∑ t : Fin r,
              MvPolynomial.C (ccoef k t) * embLeft (u t) * embRight (MvPolynomial.X 0 ^ k.val) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hPk k, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [MvPolynomial.smul_eq_C_mul, map_mul]
            simp [embLeft, AlgHom.toRingHom_eq_coe]
        _ = ∑ t : Fin r, ∑ k : Fin (dm + 1),
              embLeft (u t) * (MvPolynomial.C (ccoef k t) * embRight (MvPolynomial.X 0 ^ k.val)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ t : Fin r, embLeft (u t) * embRight (v t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            simp [v, map_sum, map_mul, embRight, AlgHom.toRingHom_eq_coe]
    -- Step 2: Construct generalized Wronskian W over ℤ and factor W = embLeft U₀ * embRight V₀
    obtain ⟨α, hαord, hUdet⟩ := exists_generalized_wronskian_ne_zero r u hu_li
    have hVdet := wronskian_one_ne_zero v hv_li
    let M_int : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (m + 2)) ℤ) :=
      Matrix.of fun s t => divDeriv (joinIdx (α s) (Finsupp.single 0 t.val)) P
    let W : MvPolynomial (Fin (m + 2)) ℤ := M_int.det
    let Umat : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (m + 1)) ℚ) :=
      Matrix.of fun s k => divDeriv (α s) (u k)
    let Vmat : Matrix (Fin r) (Fin r) (MvPolynomial (Fin 1) ℚ) :=
      Matrix.of fun t k => divDeriv (Finsupp.single 0 t.val) (v k)
    have hWfac : MvPolynomial.map (Int.castRingHom ℚ) W = embLeft Umat.det * embRight Vmat.det := by
      rw [show W = M_int.det from rfl, RingHom.map_det]
      have hMprod : M_int.map (MvPolynomial.map (Int.castRingHom ℚ)) =
          (Umat.map embLeft) * (Vmat.map embRight).transpose := by
        ext s t
        simp only [Matrix.map_apply, M_int, Matrix.of_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Umat, Vmat]
        rw [divDeriv_map, hP_uv, divDeriv_sum]
        simp_rw [divDeriv_joinIdx_embLeft_mul_embRight]
      change (M_int.map (MvPolynomial.map (Int.castRingHom ℚ))).det = _
      rw [hMprod, Matrix.det_mul, Matrix.det_transpose]
      congr 1
      · exact (RingHom.map_det embLeft Umat).symm
      · exact (RingHom.map_det embRight Vmat).symm
    have hWne : W ≠ 0 := by
      intro h0
      have h0Q : MvPolynomial.map (Int.castRingHom ℚ) W = 0 := by rw [h0, map_zero]
      rw [hWfac] at h0Q
      have hembL : embLeft (m := m + 1) Umat.det ≠ 0 := fun h =>
        hUdet (MvPolynomial.rename_injective _ (Fin.castSucc_injective (m + 1))
          (by simpa [embLeft, AlgHom.toRingHom_eq_coe] using h))
      have hembR : embRight (m := m + 1) Vmat.det ≠ 0 := by
        intro h
        apply hVdet
        have hinj : Function.Injective (fun _ : Fin 1 => Fin.last (m + 1)) := fun a b _ =>
          (Fin.eq_zero a).trans (Fin.eq_zero b).symm
        exact MvPolynomial.rename_injective _ hinj
          (by simpa [embRight, AlgHom.toRingHom_eq_coe] using h)
      exact mul_ne_zero hembL hembR h0Q
    obtain ⟨U₀, V₀, hWUV, hU₀ne, hV₀ne⟩ := factor_int_split hWne hWfac
    -- Step 3: Degree and Height bounds on W, U₀, V₀
    have hM_deg : ∀ s t : Fin r, DegLe (M_int s t) d := fun s t => degLe_divDeriv hdeg _
    have hW_deg : DegLe W (fun j => r * d j) := by
      rw [show W = M_int.det from rfl, Matrix.det_apply]
      refine degLe_sum Finset.univ _ _ fun σ _ => ?_
      have hprod := degLe_prod Finset.univ (fun i : Fin r => M_int (σ i) i) d (fun i _ => hM_deg (σ i) i)
      simp only [Finset.card_univ, Fintype.card_fin] at hprod
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · simpa [h1] using hprod
      · simpa [h1] using degLe_neg hprod
    obtain ⟨hU₀_deg, hV₀_deg⟩ := degLe_of_embLeft_mul_embRight hU₀ne hV₀ne (hWUV ▸ hW_deg)
    let T := ∏ j : Fin (m + 2), 2 ^ (d j)
    have hW_ht : polyHeight W ≤ (polyHeight P * T ^ 3) ^ r := by
      rw [show W = M_int.det from rfl, Matrix.det_apply]
      have hterm : ∀ σ : Equiv.Perm (Fin r),
          polyHeight ((Equiv.Perm.sign σ) • ∏ i : Fin r, M_int (σ i) i) ≤
            (T * (T * polyHeight P)) ^ r := by
        intro σ
        rw [polyHeight_units_smul]
        have h := polyHeight_prod_le Finset.univ (fun i : Fin r => M_int (σ i) i) d
          (T * polyHeight P) (fun i _ => hM_deg (σ i) i)
          (fun i _ => polyHeight_divDeriv_le hdeg _)
        simpa [T, Finset.card_univ, Fintype.card_fin] using h
      have hsum := (polyHeight_sum_le Finset.univ _).trans
        (Finset.sum_le_card_nsmul Finset.univ _ ((T * (T * polyHeight P)) ^ r) (fun σ _ => hterm σ))
      simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul] at hsum
      have hfac_le : r.factorial ≤ T ^ r := by
        have h1 : r.factorial ≤ r ^ r := Nat.factorial_le_pow r
        have h2 : r ≤ T := by
          have hr1 : r ≤ 2 ^ dm := hr_le.trans Nat.lt_two_pow_self
          have h2T : 2 ^ dm ≤ T := by
            have hmem : Fin.last (m + 1) ∈ (Finset.univ : Finset (Fin (m + 2))) := Finset.mem_univ _
            have hdvd := Finset.dvd_prod_of_mem (fun j : Fin (m + 2) => 2 ^ (d j)) hmem
            have hTpos : 0 < T := Finset.prod_pos fun j _ => pow_pos (by omega) _
            exact Nat.le_of_dvd hTpos hdvd
          exact hr1.trans h2T
        exact h1.trans (Nat.pow_le_pow_left h2 r)
      calc polyHeight (∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ) • ∏ i : Fin r, M_int (σ i) i)
          ≤ r.factorial * (T * (T * polyHeight P)) ^ r := hsum
        _ ≤ T ^ r * (T * (T * polyHeight P)) ^ r := Nat.mul_le_mul_right _ hfac_le
        _ = (polyHeight P * T ^ 3) ^ r := by rw [← mul_pow]; congr 1; ring
    have hht_split : polyHeight U₀ * polyHeight V₀ = polyHeight W := by
      rw [hWUV, polyHeight_embLeft_mul_embRight]
    have hU₀_ht : polyHeight U₀ ≤ polyHeight W := by
      rw [← hht_split]
      exact Nat.le_mul_of_pos_right _ (polyHeight_pos_of_ne_zero hV₀ne)
    have hV₀_ht : polyHeight V₀ ≤ polyHeight W := by
      rw [← hht_split]
      exact Nat.le_mul_of_pos_left _ (polyHeight_pos_of_ne_zero hU₀ne)
    -- Step 4: Vanishing index of W is at least r * (η₀^2 / 8)
    have hratio_last : ∀ k : Fin (m + 1), (dm : ℝ) ≤ γ * (d k.castSucc : ℝ) :=
      ratio_chain hγ_pos.le hγ_le1 hrat
    have hM_van : ∀ s t : Fin r,
        VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) (M_int s t))
          (fun j => (p j : ℚ) / (q j : ℚ)) d (max 0 (η₀ / 2 - (t.val : ℝ) / (dm : ℝ))) := by
      intro s t
      have h1 : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) (M_int s t))
          (fun j => (p j : ℚ) / (q j : ℚ)) d
          (η₀ - ∑ j : Fin (m + 2), ((joinIdx (α s) (Finsupp.single 0 t.val)) j : ℝ) / (d j : ℝ)) := by
        simp only [M_int, Matrix.of_apply]
        rw [divDeriv_map]
        exact vanishesBelow_divDeriv hvan0 _
      have hα_sum : (∑ j : Fin (m + 1), (α s j : ℝ) / (d j.castSucc : ℝ)) ≤ γ := by
        have hdmR : (0 : ℝ) < dm := Nat.cast_pos.mpr (by omega)
        have hle1 : ∀ j : Fin (m + 1),
            (α s j : ℝ) / (d j.castSucc : ℝ) ≤ (α s j : ℝ) * (γ / (dm : ℝ)) := by
          intro j
          have hdjR : (0 : ℝ) < d j.castSucc := Nat.cast_pos.mpr (by have := hd j.castSucc; omega)
          rw [div_le_iff₀ hdjR]
          have hratj := hratio_last j
          have h1' : (α s j : ℝ) * (dm : ℝ) ≤ (α s j : ℝ) * (γ * (d j.castSucc : ℝ)) :=
            mul_le_mul_of_nonneg_left hratj (Nat.cast_nonneg _)
          have h2' : (α s j : ℝ) * (γ / (dm : ℝ)) * (d j.castSucc : ℝ) =
              ((α s j : ℝ) * (γ * (d j.castSucc : ℝ))) / (dm : ℝ) := by ring
          rw [h2', le_div_iff₀ hdmR]
          exact h1'
        calc (∑ j : Fin (m + 1), (α s j : ℝ) / (d j.castSucc : ℝ))
            ≤ ∑ j : Fin (m + 1), (α s j : ℝ) * (γ / (dm : ℝ)) :=
              Finset.sum_le_sum fun j _ => hle1 j
          _ = (∑ j : Fin (m + 1), (α s j : ℝ)) * (γ / (dm : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (s.val : ℝ) * (γ / (dm : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hγ_pos.le hdmR.le)
              exact_mod_cast hαord s
          _ ≤ (dm : ℝ) * (γ / (dm : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hγ_pos.le hdmR.le)
              have hs : s.val ≤ dm := by have := s.isLt; omega
              exact_mod_cast hs
          _ = γ := mul_div_cancel₀ γ hdmR.ne'
      have hjoin_sum : (∑ j : Fin (m + 2),
            ((joinIdx (α s) (Finsupp.single 0 t.val)) j : ℝ) / (d j : ℝ)) =
          (∑ j : Fin (m + 1), (α s j : ℝ) / (d j.castSucc : ℝ)) + (t.val : ℝ) / (dm : ℝ) := by
        rw [Fin.sum_univ_castSucc]
        simp [dm]
      by_cases hneg : η₀ / 2 - (t.val : ℝ) / (dm : ℝ) ≤ 0
      · rw [max_eq_left hneg]
        exact vanishesBelow_nonpos _ _ _ le_rfl
      · rw [max_eq_right (le_of_not_ge hneg)]
        refine vanishesBelow_of_le h1 ?_
        rw [hjoin_sum]
        linarith
    have hW_van : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) W)
        (fun j => (p j : ℚ) / (q j : ℚ)) d ((r : ℝ) * (η₀ ^ 2 / 8)) := by
      rw [show W = M_int.det from rfl, Matrix.det_apply, map_sum]
      refine vanishesBelow_sum Finset.univ _ _ _ _ fun σ _ => ?_
      have hprod_van : VanishesBelow (∏ i : Fin r, MvPolynomial.map (Int.castRingHom ℚ) (M_int (σ i) i))
          (fun j => (p j : ℚ) / (q j : ℚ)) d
          (∑ i : Fin r, max 0 (η₀ / 2 - (i.val : ℝ) / (dm : ℝ))) :=
        vanishesBelow_prod Finset.univ _ _ _ _ fun i _ => hM_van (σ i) i
      have hsum_ge : (r : ℝ) * (η₀ ^ 2 / 8) ≤
          ∑ i : Fin r, max 0 (η₀ / 2 - (i.val : ℝ) / (dm : ℝ)) := by
        have h := sum_max_sub_div_ge (θ := η₀ / 2) (by linarith) (by linarith) hdm_pos hr_pos hr_le
        have heq : (r : ℝ) * ((η₀ / 2) ^ 2 / 2) = (r : ℝ) * (η₀ ^ 2 / 8) := by ring
        linarith
      have hprod_van' := vanishesBelow_of_le hprod_van hsum_ge
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · simpa [h1, map_prod] using hprod_van'
      · simpa [h1, map_prod] using vanishesBelow_neg hprod_van'
    have hW_van_scaled : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) W)
        (fun j => (p j : ℚ) / (q j : ℚ)) (fun j => r * d j) (η₀ ^ 2 / 8) := by
      have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (r : ℝ) * (η₀ ^ 2 / 8) / (r : ℝ) = η₀ ^ 2 / 8 := mul_div_cancel_left₀ _ hrR
      rw [← heq]
      exact (vanishesBelow_scale_weights (by omega : 0 < r)).mpr hW_van
    -- Step 5: Split W.map ℚ = embLeft (U₀.map ℚ) * embRight (V₀.map ℚ) and contradict IH or Base Case
    have hW_split_Q : MvPolynomial.map (Int.castRingHom ℚ) W =
        embLeft (MvPolynomial.map (Int.castRingHom ℚ) U₀) *
          embRight (MvPolynomial.map (Int.castRingHom ℚ) V₀) := by
      rw [hWUV, map_mul, embLeft_map, embRight_map]
    have hU₀Q_ne : MvPolynomial.map (Int.castRingHom ℚ) U₀ ≠ 0 := fun h0 =>
      hU₀ne (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
    have hV₀Q_ne : MvPolynomial.map (Int.castRingHom ℚ) V₀ ≠ 0 := fun h0 =>
      hV₀ne (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
    obtain ⟨θ₁, θ₂, _, _, hθsum, hU₀_van, hV₀_van⟩ :=
      vanishesBelow_mul_split hU₀Q_ne hV₀Q_ne (hW_split_Q ▸ hW_van_scaled)
    have hHge1 : (1 : ℝ) ≤ (polyHeight P : ℝ) := by exact_mod_cast polyHeight_pos_of_ne_zero hP
    have hTR : (T : ℝ) = ∏ i : Fin (m + 2), (2 : ℝ) ^ (d i) := by
      dsimp only [T]; push_cast; rfl
    have hTge1 : (1 : ℝ) ≤ (T : ℝ) := by
      rw [hTR]
      exact Finset.one_le_prod fun i _ => one_le_pow₀ (by norm_num)
    have hHTge1 : (1 : ℝ) ≤ (polyHeight P : ℝ) * (T : ℝ) := one_le_mul_of_one_le_of_one_le hHge1 hTge1
    by_cases hcase : η' ≤ θ₁
    · -- Contradict IH on U₀
      apply hIH U₀ (fun j => r * d j.castSucc) (fun j => p j.castSucc) (fun j => q j.castSucc)
        hU₀ne hU₀_deg
        (fun j => Nat.mul_pos (by omega) (by have := hd j.castSucc; omega))
        (fun j => hq j.castSucc)
        (fun j => hcop j.castSucc)
      · intro j
        have hj := hrat j.castSucc
        have hsucc : (j.castSucc).succ = j.succ.castSucc := rfl
        rw [hsucc] at hj
        push_cast
        have h1 : (d j.succ.castSucc : ℝ) ≤ γ' * (d j.castSucc.castSucc : ℝ) :=
          hj.trans (mul_le_mul_of_nonneg_right hγ_leγ' (Nat.cast_nonneg _))
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      · intro j
        have hprodU : (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc)) ≤ (T : ℝ) ^ r := by
          have h1 : (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc)) =
              (∏ i : Fin (m + 1), (2 : ℝ) ^ (d i.castSucc)) ^ r := by
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun i _ => by rw [mul_comm, pow_mul]
          have hsub : (∏ i : Fin (m + 1), (2 : ℝ) ^ (d i.castSucc)) ≤ (T : ℝ) := by
            rw [hTR]
            conv_rhs => rw [Fin.prod_univ_castSucc]
            exact le_mul_of_one_le_right
              (Finset.prod_nonneg fun i _ => pow_nonneg (by norm_num) _)
              (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          rw [h1]
          exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => pow_nonneg (by norm_num) _) hsub r
        have hU_htR : (polyHeight U₀ : ℝ) ≤ ((polyHeight P : ℝ) * (T : ℝ) ^ 3) ^ r := by
          have h1 : polyHeight U₀ ≤ (polyHeight P * T ^ 3) ^ r := hU₀_ht.trans hW_ht
          exact_mod_cast h1
        have hbase : (polyHeight U₀ : ℝ) * (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc)) ≤
            (((polyHeight P : ℝ) * (T : ℝ)) ^ 4) ^ r := by
          calc (polyHeight U₀ : ℝ) * (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc))
              ≤ ((polyHeight P : ℝ) * (T : ℝ) ^ 3) ^ r * (T : ℝ) ^ r :=
                mul_le_mul hU_htR hprodU (Finset.prod_nonneg fun _ _ => pow_nonneg (by norm_num) _)
                  (pow_nonneg (by positivity) _)
            _ = ((polyHeight P : ℝ) * (T : ℝ) ^ 4) ^ r := by rw [← mul_pow]; congr 1; ring
            _ ≤ (((polyHeight P : ℝ) * (T : ℝ)) ^ 4) ^ r := by
                gcongr
                have hP4 : (polyHeight P : ℝ) ≤ (polyHeight P : ℝ) ^ 4 :=
                  le_self_pow₀ hHge1 (by omega)
                calc (polyHeight P : ℝ) * (T : ℝ) ^ 4
                    ≤ (polyHeight P : ℝ) ^ 4 * (T : ℝ) ^ 4 :=
                      mul_le_mul_of_nonneg_right hP4 (pow_nonneg (by linarith) _)
                  _ = ((polyHeight P : ℝ) * (T : ℝ)) ^ 4 := (mul_pow _ _ _).symm
        calc ((polyHeight U₀ : ℝ) * (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc))) ^ B'
            ≤ ((((polyHeight P : ℝ) * (T : ℝ)) ^ 4) ^ r) ^ B' := by gcongr
          _ = (((polyHeight P : ℝ) * (T : ℝ)) ^ (4 * B')) ^ r := by
              rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
          _ ≤ (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r := by
              gcongr
              exact le_max_left (4 * B') (3 * K)
          _ < ((q j.castSucc : ℝ) ^ (d j.castSucc)) ^ r := by
              gcongr
              simpa [← hTR] using hdom j.castSucc
          _ = (q j.castSucc : ℝ) ^ (r * d j.castSucc) := by rw [← pow_mul, mul_comm]
      · exact vanishesBelow_of_le hU₀_van hcase
    · -- Contradict Base Case on V₀
      have hθ₂ : η' ≤ θ₂ := by dsimp only [η'] at *; linarith
      have h1 : q (Fin.last (m + 1)) ^ ⌈η' * ((r * dm : ℕ) : ℝ)⌉₊ ≤ polyHeight V₀ :=
        roth_lemma_one_bound hV₀ne hV₀_deg (Nat.mul_pos (by omega) hdm_pos)
          (hq (Fin.last (m + 1))) (hcop (Fin.last (m + 1))) hη'_pos
          (vanishesBelow_of_le hV₀_van hθ₂)
      have hK_ge : 1 ≤ η' * (K : ℝ) := by
        have hceil : 1 / η' ≤ (⌈1 / η'⌉₊ : ℝ) := Nat.le_ceil (1 / η')
        have hle : (⌈1 / η'⌉₊ : ℝ) ≤ (K : ℝ) := by
          dsimp only [K]; push_cast; linarith
        have := (div_le_iff₀ hη'_pos).mp (hceil.trans hle)
        linarith
      set k := ⌈η' * ((r * dm : ℕ) : ℝ)⌉₊
      have hrdk : r * dm ≤ K * k := by
        have hk : η' * ((r * dm : ℕ) : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
        have hR : ((r * dm : ℕ) : ℝ) ≤ (K : ℝ) * (k : ℝ) := by
          calc ((r * dm : ℕ) : ℝ) = 1 * ((r * dm : ℕ) : ℝ) := (one_mul _).symm
            _ ≤ (η' * (K : ℝ)) * ((r * dm : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hK_ge (Nat.cast_nonneg _)
            _ = (K : ℝ) * (η' * ((r * dm : ℕ) : ℝ)) := by ring
            _ ≤ (K : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
        exact_mod_cast hR
      have hqm_ge1 : (1 : ℝ) ≤ (q (Fin.last (m + 1)) : ℝ) := by
        exact_mod_cast hq (Fin.last (m + 1))
      have hV_htR : (polyHeight V₀ : ℝ) ≤ (((polyHeight P : ℝ) * (T : ℝ)) ^ 3) ^ r := by
        have h1' : (polyHeight V₀ : ℝ) ≤ ((polyHeight P : ℝ) * (T : ℝ) ^ 3) ^ r := by
          exact_mod_cast hV₀_ht.trans hW_ht
        refine h1'.trans ?_
        gcongr
        have hP3 : (polyHeight P : ℝ) ≤ (polyHeight P : ℝ) ^ 3 :=
          le_self_pow₀ hHge1 (by omega)
        calc (polyHeight P : ℝ) * (T : ℝ) ^ 3
            ≤ (polyHeight P : ℝ) ^ 3 * (T : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right hP3 (pow_nonneg (by linarith) _)
          _ = ((polyHeight P : ℝ) * (T : ℝ)) ^ 3 := (mul_pow _ _ _).symm
      have hupper : (q (Fin.last (m + 1)) : ℝ) ^ (r * dm) ≤
          (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r := by
        calc (q (Fin.last (m + 1)) : ℝ) ^ (r * dm)
            ≤ (q (Fin.last (m + 1)) : ℝ) ^ (K * k) := pow_le_pow_right₀ hqm_ge1 hrdk
          _ = ((q (Fin.last (m + 1)) : ℝ) ^ k) ^ K := by rw [mul_comm, pow_mul]
          _ ≤ (polyHeight V₀ : ℝ) ^ K := by gcongr; exact_mod_cast h1
          _ ≤ ((((polyHeight P : ℝ) * (T : ℝ)) ^ 3) ^ r) ^ K := by gcongr
          _ = (((polyHeight P : ℝ) * (T : ℝ)) ^ (3 * K)) ^ r := by
              rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
          _ ≤ (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r := by
              gcongr
              exact le_max_right (4 * B') (3 * K)
      have hlower : (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r <
          (q (Fin.last (m + 1)) : ℝ) ^ (r * dm) := by
        calc (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r
            < ((q (Fin.last (m + 1)) : ℝ) ^ dm) ^ r := by
              gcongr
              simpa [← hTR, dm] using hdom (Fin.last (m + 1))
          _ = (q (Fin.last (m + 1)) : ℝ) ^ (r * dm) := by rw [← pow_mul, mul_comm]
      exact not_lt_of_ge hupper hlower

end RothPart2

namespace BoxRoth
open Finset MvPolynomial RothPart2

-- Evaluate the Taylor formula in the polynomial ring itself. Enlarge the
-- expansion box to guarantee that it contains the coefficient being read.
lemma translate {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (p : Fin m → ℚ)
    (d : Fin m → ℕ) (hd : DegLe P d) (e : Fin m →₀ ℕ) :
    coeff e (aeval (fun i => X i + C (p i)) P) =
    eval p (divDeriv e (MvPolynomial.map (Int.castRingHom ℚ) P)) := by
  classical
  let Q := MvPolynomial.map (Int.castRingHom ℚ) P
  let D := fun i => d i + e i
  let Xp := fun i => (X i + C (p i) : MvPolynomial (Fin m) ℚ)
  let c : ℚ →+* MvPolynomial (Fin m) ℚ := C
  have hD : DegLe Q D := fun b hb j =>
    le_trans (degLe_map (Int.castRingHom ℚ) hd b hb j) (Nat.le_add_right _ _)
  have heq : aeval Xp P = eval Xp (MvPolynomial.map c Q) := by
    rw [eval_map]
    unfold Q
    rw [eval₂_map]
    have eq : c.comp (Int.castRingHom ℚ) = algebraMap ℤ (MvPolynomial (Fin m) ℚ) :=
      Subsingleton.elim _ _
    rw [eq]
    rfl
  change coeff e (aeval Xp P) = _
  rw [heq, eval_eq_taylor_divDeriv _ D (degLe_map c hD) Xp (c ∘ p), coeff_sum]
  let E := Finsupp.equivFunOnFinite (α := Fin m) (M := ℕ)
  have term (a : Fin m → ℕ) :
      eval (c ∘ p) (divDeriv (E.symm a) (MvPolynomial.map c Q)) *
        (∏ j, (Xp j - (c ∘ p) j)^a j) =
      monomial (E.symm a) (eval p (divDeriv (E.symm a) Q)) := by
    rw [← divDeriv_map, eval_map, ← eval₂_comp, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Xp, c, E]
  rw [sum_eq_single (E e)]
  · rw [term, Equiv.symm_apply_apply, coeff_monomial, if_pos rfl]
  · intro a _ ha
    rw [term, coeff_monomial, if_neg]
    exact fun h => ha ((E.symm_apply_eq).mp h)
  · intro h
    exact (h (Fintype.mem_piFinset.mpr fun j => mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_add_left _ _)))).elim

end BoxRoth

open Finset MvPolynomial RothPart2

private theorem rationalPoint : PlanePoly.H2 := by
  rintro (_ | m) hm
  · omega
  obtain ⟨γ, b, hγ, _, hb, roth⟩ := roth_lemma m (1/100000) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (1/γ)
  let B := max N (21*b)
  have hB : 21*b ≤ B := le_max_right _ _
  refine ⟨B, by omega, ?_⟩
  intro P d p hp hd hgap hcoef hden
  have deg : DegLe P d := fun e he => (hcoef e he).1
  have gap (j : Fin m) : (d j.succ : ℝ) ≤ γ * d j.castSucc := by
    have le : N * d j.succ ≤ d j.castSucc :=
      (Nat.mul_le_mul_right _ (le_max_left N (21*b))).trans (hgap _ _ j.castSucc_lt_succ)
    have hle : (N : ℝ) * d j.succ ≤ d j.castSucc := by exact_mod_cast le
    have hn := (div_lt_iff₀ hγ).mp hN
    calc
      _ = 1 * (d j.succ : ℝ) := (one_mul _).symm
      _ ≤ (N * γ) * d j.succ := mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg _)
      _ = γ * (N * (d j.succ : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle hγ.le
  let s := ∑ j, d j
  have height : polyHeight P ≤ 2^(20*s) := Finset.sup_le fun e he => (hcoef e he).2
  have hbound (j : Fin (m+1)) :
      ((polyHeight P : ℝ) * (∏ i, (2:ℝ)^d i)) ^ b < ((p j).den : ℝ) ^ d j := by
    rw [prod_pow_eq_pow_sum]
    suffices h : (polyHeight P * 2^s)^b < (p j).den ^ d j by exact_mod_cast h
    calc
      _ ≤ (2^(20*s) * 2^s)^b := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ height) _
      _ = 2^(21*b*s) := by rw [← pow_add, ← pow_mul]; ring_nf
      _ ≤ 2^(B*s) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hB)
      _ < _ := hden j
  have cop (i : Fin (m+1)) : IsCoprime (p i).num ((p i).den : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact (p i).reduced
  have hv := roth P d (fun i => (p i).num) (fun i => (p i).den) hp deg hd
    (fun i => (p i).den_pos) cop gap hbound
  simp only [Rat.num_div_den] at hv
  by_contra hn
  apply hv
  intro e he
  rw [← BoxRoth.translate P p d deg e]
  exact notMem_support_iff.mp (fun h => hn ⟨e, h, he⟩)
end

open Real Finset

-- The strict smallness forces |z| ≤ |h| + |k| by integrality. Thus
-- the exponent-60 plane cover also works for the exponent-32 condition.
private theorem transfer (planes : PlaneEstimate.H1) :
    OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H3_R1.H1 := by
  obtain ⟨S,hS,hcov⟩ := planes
  refine ⟨S, fun v hv he => hS (by subst v; exact hv), ?_⟩
  intro h k z hh hk hsmall
  apply hcov h k z hh hk
  let L := (h:ℝ)*(1/√2) + k*(1/√3)
  let t := |(h:ℝ)| * |(k:ℝ)| * |L-z|
  let R := |(h:ℝ)| + |(k:ℝ)|
  change R * t^32 < 1 at hsmall
  have hh' : 1 ≤ |(h:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |h| by have := abs_pos.mpr hh; omega)
  have hk' : 1 ≤ |(k:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |k| by have := abs_pos.mpr hk; omega)
  have hr : 1 ≤ R := by unfold R; linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have ht1 : t < 1 := by
    by_contra! hge
    exact hsmall.not_ge (one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hge))
  have hl : |L-z| < 1 := lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _)
    (one_le_mul_of_one_le_of_one_le hh' hk')) ht1
  have hL : |L| ≤ R := by
    unfold L R
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1/√2),
      abs_of_pos (by positivity : 0 < 1/√3)]
    apply add_le_add
    · exact mul_le_of_le_one_right (abs_nonneg _)
        ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact Real.le_sqrt_of_sq_le (by norm_num)))
    · exact mul_le_of_le_one_right (abs_nonneg _)
        ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact Real.le_sqrt_of_sq_le (by norm_num)))
  have hz : |(z:ℝ)| ≤ R := by
    have hu : |(z:ℝ)| < R + 1 := by
      have ha := abs_sub_le L 0 (L-z)
      rw [sub_zero, zero_sub, abs_neg, sub_sub_cancel] at ha
      linarith
    have hi : |z| < |h| + |k| + 1 := by unfold R at hu; exact_mod_cast hu
    unfold R
    exact_mod_cast (show |z| ≤ |h| + |k| by omega)
  have hm : max (max |(h:ℝ)| |(k:ℝ)|) |(z:ℝ)| ≤ R :=
    max_le (max_le (by unfold R; linarith) (by unfold R; linarith)) hz
  change t^60 * _ < 1
  rw [mul_comm]
  exact lt_of_le_of_lt (mul_le_mul hm (pow_le_pow_of_le_one ht ht1.le (by decide : 32 ≤ 60))
    (by positivity) (by linarith)) hsmall

theorem OMA.solution : OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H3_R1.H1 :=
  transfer (PlanePoly.main realBox rationalPoint)
