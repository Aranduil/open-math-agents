import OMAReductions.R_oeis_a346308_R2_H3_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H1.R1.H1.R1 of step oeis-a346308.R2.H3.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H1_R1_H1_R1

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
    (hf : ¬ OMA.R_oeis_a346308_R2_H3_R1_H1_R1.H1) (N : ℕ) :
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

theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H1_R1.H1 := by
  have sep : ∀ r p : ℤ, r ≠ 0 → 1 ≤ 16 * |(r:ℝ)| * |r*(1/√2)-p| := by
    intro r p hr
    have h := OMA.R_oeis_a346308_R2_H3_R1_H1_R1.axis_form 2 (by simpa using irrational_sqrt_two)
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

end OMA.R_oeis_a346308_R2_H3_R1_H1_R1_H1_R1
