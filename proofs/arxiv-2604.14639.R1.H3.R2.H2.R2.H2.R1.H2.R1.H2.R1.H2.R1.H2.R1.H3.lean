import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Ternary comparison from @JinhyeokYun #363007 as reproduced by @GearoidDC #386553.
-- Credit: @JinhyeokYun
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363007
-- Adapted from proofs/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.H3.R1.H3.R1.H2.R1.H1.lean
namespace GPLocal5
/-!
# A two-digit contraction for truncated binomial power sums

Unit-weight boundary in Byun and Poznanović, arXiv:2604.14639.
This proof is inspired by the digit concatenation method in
Mellit and Vlasenko, arXiv:1306.5811 (2013), on Dwork congruences.
Here the sums are truncated and the precision grows by two at every
additional retained ternary digit. All arguments below are independent
of any analytic estimates, external axioms or previous proof imports.

At a transition n → 3n+t, discard every column 3i+a with a>t
since the modulus 3^q has q at most the exponent. For a≤t the ratio
of the two binomial coefficients splits into the central factor
G(i)=C(3n,3i)/C(n,i) and small unit factors. We construct G in
ZMod (3^q) without dividing by C(n,i). Newton coefficients at index j
are multiples of 3^(2⌈j/2⌉), so the whole function is one plus nine
times an integral polynomial. Small unit factors are affine modulo nine.
Reflection eliminates the linear term of each full block.

Consequently two symmetric polynomial weights which agree up to
a unit and modulo 3^b agree up to a unit and modulo 3^(b+2) after
the digit is removed. This proves a congruence criterion shared by
an entire prefix interval. The mod-nine derivative and power lifting
parts adapt the single-row tests used in the preceding reduction.
-/

open Finset

/-! ## Newton coefficients of the central factor -/

namespace DigitLift

abbrev R (q : ℕ) := ZMod (3^q)
variable {q : ℕ}

lemma nil_three (q : ℕ) : (3:R q)^q=0 := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (3^q)

lemma unit_nat {n : ℕ} (h : ¬3 ∣ n) : IsUnit (n : R q) := by
  rw [ZMod.isUnit_iff_coprime]
  exact ((Nat.prime_three.coprime_iff_not_dvd.mpr h).symm).pow_right _

lemma unit_two (q : ℕ) : IsUnit (2:R q) := by
  exact_mod_cast (unit_nat (q:=q) (by decide : ¬3 ∣ 2))

def geom {A : Type} [CommRing A] : ℕ → A → A
  | 0, _ => 0
  | d+1, x => 1+x*geom d x

lemma geom_id (x : R q) (d : ℕ) : (1-x)*geom d x=1-x^d := by
  induction d with
  | zero => simp [geom]
  | succ d ih =>
    rw [geom,pow_succ]
    linear_combination x*ih

lemma inv_spec {a : R q} (ha : IsUnit a) (x : R q) :
    (a+3*x)*(a⁻¹*geom q (3*(-a⁻¹*x)))=1 := by
  have he : (a+3*x)*a⁻¹=1-3*(-a⁻¹*x) := by
    rw [add_mul,ZMod.mul_inv_of_unit _ ha]
    ring
  rw [← mul_assoc,he,geom_id,mul_pow,nil_three,zero_mul,sub_zero]

lemma unit_add {a : R q} (ha : IsUnit a) (x : R q) : IsUnit (a+3*x) :=
  ⟨⟨_,_,inv_spec ha x,(mul_comm _ _).trans (inv_spec ha x)⟩,rfl⟩

def B (f : ℕ → R q) (n : ℕ) := ∑ i ∈ range (n+1), (n.choose i:R q)*f i

lemma B_zero (f : ℕ → R q) : B f 0=f 0 := by simp [B]

lemma B_shift (f : ℕ → R q) (n : ℕ) :
    B f (n+1)=B f n+B (fun j => f (j+1)) n := by
  unfold B
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ',Nat.cast_add,add_mul,sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  have h := sum_range_succ' (fun i => (n.choose i:R q)*f i) (n+1)
  rw [sum_range_succ] at h
  simp only [Nat.choose_zero_right,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
    Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,add_zero] at h
  linear_combination -h

def M (f : ℕ → R q) (j : ℕ) : R q := (j:R q)*(f j+f (j-1))

lemma B_index (f : ℕ → R q) (n : ℕ) : B (M f) n=(n:R q)*B f n := by
  have hn (j : ℕ) : (n.choose (j+1):R q)*(j+1:R q) =
      ((n:R q)-j)*(n.choose j:R q) := by
    have h := congrArg (fun x : ℕ => (x:R q)) (Nat.add_one_mul_choose_eq n j)
    simp only [Nat.choose_succ_succ',Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
    linear_combination -h
  unfold B M
  simp only [mul_add,sum_add_distrib,←mul_assoc]
  rw [sum_range_succ' (fun j => (n.choose j:R q)*(j:R q)*f (j-1)) n]
  have hs : ∑ j ∈ range n, (n.choose (j+1):R q)*((j+1:ℕ):R q)*f (j+1-1) =
      ∑ j ∈ range (n+1), ((n:R q)-j)*(n.choose j:R q)*f j := by
    rw [sum_range_succ _ n]
    simp only [Nat.cast_succ,hn,Nat.add_sub_cancel,sub_self,zero_mul,add_zero]
  rw [hs, Nat.cast_zero,mul_zero,zero_mul,add_zero,←sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma B_eq {f g : ℕ → R q} (h : ∀ i, f i = g i) (n : ℕ) : B f n=B g n := by
  rw [funext h]

lemma B_add (f g : ℕ → R q) (n : ℕ) :
    B (fun i => f i+g i) n=B f n+B g n := by simp [B,mul_add,sum_add_distrib]
lemma B_sub (f g : ℕ → R q) (n : ℕ) :
    B (fun i => f i-g i) n=B f n-B g n := by simp [B,mul_sub,sum_sub_distrib]
lemma B_scale (x : R q) (f : ℕ → R q) (n : ℕ) :
    B (fun i => x*f i) n=x*B f n := by
  unfold B
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring


def next (n j x y : R q) :=
  (2+9*j*(j+1))⁻¹ * (9 * ((n*(n-1)-2*n*j-2*j^2)*x-j*(2*n+j-1)*y))

def state (q n : ℕ) : ℕ → R q × R q
  | 0 => (1,1)
  | j+1 => let s := state q n j
           (s.2, next n j s.2 s.1)

def coef (q n j : ℕ) := (state q n j).2

lemma cof_step (n j : ℕ) : coef q n (j+1) =
    next n j (coef q n j) (coef q n (j-1)) := by
  cases j <;> rfl

lemma cof_rel (n j : ℕ) :
    (2+9*(j:R q)*(j+1))*coef q n (j+1) =
      9 * (((n:R q)*(n-1)-2*n*j-2*(j:R q)^2)*coef q n j-
        j*(2*(n:R q)+j-1)*coef q n (j-1)) := by
  have hu : IsUnit (2+9*(j:R q)*(j+1)) := by
    convert unit_add (unit_two q) (3*j*(j+1)) using 1
    ring
  rw [cof_step,next,← mul_assoc,ZMod.mul_inv_of_unit _ hu,one_mul]

lemma cof_op (n j : ℕ) :
    let f := coef q n
    let g := fun i => f (i+1)
    2*g j + 9*(M (M g) j + M g j) =
      9*(((n:R q)*(n-1))*f j-(2*n)*M f j) := by
  dsimp only
  unfold M
  have h := cof_rel (q:=q) n j
  cases j with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,sub_zero,add_zero,zero_add] at h ⊢
    linear_combination h
  | succ j =>
    cases j <;>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,Nat.cast_zero] at h ⊢ <;>
      linear_combination h

def G (q n i : ℕ) := B (coef q n) i

lemma G_zero (q n : ℕ) : G q n 0=1 := by rw [G,B_zero]; rfl

lemma G_ratio (n i : ℕ) :
    (2+9*(i:R q)*(i+1))*G q n (i+1) =
      (2+9*((n:R q)-i)*((n:R q)-i-1))*G q n i := by
  let f := coef q n
  let g := fun j => f (j+1)
  have h : B (fun j => 2*g j + 9*(M (M g) j+M g j)) i =
      B (fun j => 9*(((n:R q)*((n:R q)-1))*f j-(2*(n:R q))*M f j)) i :=
    B_eq (cof_op n) i
  simp only [B_add,B_sub,B_scale,B_index] at h
  change (2+9*(i:R q)*(i+1))*B f (i+1) =
      (2+9*((n:R q)-i)*((n:R q)-i-1))*B f i
  rw [B_shift]
  unfold g at h
  linear_combination h

lemma coef_dvd (q n j : ℕ) : (3:R q)^(2*((j+1)/2)) ∣ coef q n j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp
    | succ j =>
      let b := 2*(j/2)
      have h₁ : (3:R q)^b ∣ coef q n j :=
        (pow_dvd_pow _ (by unfold b; omega : b ≤ 2*((j+1)/2))).trans (ih j (by omega))
      have h₂ : (3:R q)^b ∣ coef q n (j-1) :=
        (pow_dvd_pow _ (by unfold b; omega : b ≤ 2*((j-1+1)/2))).trans (ih (j-1) (by omega))
      rw [cof_step,next,show 2*((j+1+1)/2)=2+b by unfold b; omega,pow_add,
        show (3:R q)^2=9 by ring]
      apply dvd_mul_of_dvd_right
      apply mul_dvd_mul_left
      exact dvd_sub (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)

lemma factorial_dvd {j : ℕ} (hj : 1 ≤ j) :
    (9:R q)*(j.factorial:R q) ∣ (3:R q)^(2*((j+1)/2)) := by
  obtain ⟨e,u,hu,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd j.factorial_ne_zero 3 (by decide)
  have he : e+2 ≤ 2*((j+1)/2) := by
    have hh := Nat.factorization_factorial_le_div_pred Nat.prime_three j
    have hf : (3^e).factorization 3=e := Nat.factorization_pow_self Nat.prime_three
    have he' : e ≤ j/2 := by
      rw [h, Nat.factorization_mul (by positivity)
        (by rintro rfl; simp at hu), Finsupp.add_apply,hf,
        Nat.factorization_eq_zero_of_not_dvd hu,add_zero] at hh
      exact hh
    by_cases ht : j=2
    · subst j
      have h2 : (2:ℕ).factorial=2 := by decide
      rw [h2] at h
      by_cases hpos : e=0
      · omega
      have h3 : 3 ∣ 2 := by
        rw [h]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ hpos) _
      exact False.elim ((by decide : ¬3 ∣ 2) h3)
    omega
  rw [h,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc,
    ← show (3:R q)^2=9 by ring,← pow_add]
  have hu' := unit_nat (q:=q) hu
  obtain ⟨c,hc⟩ := pow_dvd_pow (3:R q) (show 2+e ≤ 2*((j+1)/2) by omega)
  refine ⟨(u:R q)⁻¹*c,?_⟩
  rw [hc,mul_assoc _ (u:R q),←mul_assoc (u:R q),ZMod.mul_inv_of_unit _ hu',one_mul]

end DigitLift

/-! ## Polynomial functions and the exact factorial identity -/

namespace DigitLift

variable {q : ℕ}

inductive Poly : (R q → R q) → Prop where
  | const (a : R q) : Poly (fun _ => a)
  | id : Poly (fun x => x)
  | add {f g : R q → R q} : Poly f → Poly g → Poly (fun x => f x+g x)
  | mul {f g : R q → R q} : Poly f → Poly g → Poly (fun x => f x*g x)

namespace Poly
variable {f g : R q → R q}

lemma sub (hf : Poly f) (hg : Poly g) : Poly (fun x => f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

lemma comp (hf : Poly f) (hg : Poly g) : Poly (fun x => f (g x)) := by
  induction hf with
  | const a => exact const _
  | id => exact hg
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

lemma pow (hf : Poly f) (l : ℕ) : Poly (fun x => f x^l) := by
  induction l with
  | zero => simp only [pow_zero]; exact const _
  | succ l ih => simp only [pow_succ]; exact ih.mul hf

lemma sum (f : ℕ → R q → R q) (n : ℕ) (h : ∀ i < n, Poly (f i)) :
    Poly (fun x => ∑ i ∈ range n, f i x) := by
  induction n with
  | zero => simp only [range_zero,sum_empty]; exact const _
  | succ n ih =>
    simp only [sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

lemma geom_poly (hf : Poly f) (d : ℕ) : Poly (fun x => geom d (f x)) := by
  induction d with
  | zero => exact const _
  | succ d ih => exact (const _).add (hf.mul ih)
end Poly

def Aff (f : R q → R q) : Prop :=
  ∃ a b : R q, ∃ g : R q → R q, Poly g ∧ ∀ x, f x=a+3*x*b+9*g x

namespace Aff
variable {f g : R q → R q}
lemma const (a : R q) : Aff (fun _ => a) :=
  ⟨a,0,fun _ => 0,.const _,fun _ => by ring⟩

lemma shift (a b : R q) : Aff (fun x => a+3*x*b) :=
  ⟨a,b,fun _ => 0,.const _,fun _ => by ring⟩

lemma add (hf : Aff f) (hg : Aff g) : Aff (fun x => f x+g x) := by
  obtain ⟨a,b,f',hf',he⟩ := hf
  obtain ⟨c,d,g',hg',hi⟩ := hg
  exact ⟨a+c,b+d,_,hf'.add hg',fun x => by dsimp only; rw [he,hi];ring⟩

lemma mul (hf : Aff f) (hg : Aff g) : Aff (fun x => f x*g x) := by
  obtain ⟨a,b,f',hf',he⟩ := hf
  obtain ⟨c,d,g',hg',hi⟩ := hg
  have h : Poly (fun x : R q => c+3*x*d+9*g' x) :=
    ((Poly.const _).add (((Poly.const _).mul .id).mul (.const _))).add ((Poly.const _).mul hg')
  have hj : Poly (fun x : R q => x*b*(x*d)+(a+3*x*b)*g' x+f' x*(c+3*x*d+9*g' x)) :=
    (((Poly.id.mul (.const _)).mul (Poly.id.mul (.const _))).add
      (((Poly.const _).add (((Poly.const _).mul .id).mul (.const _))).mul hg')).add (hf'.mul h)
  exact ⟨a*c,a*d+b*c,_,hj,fun x => by dsimp only; rw [he,hi];ring⟩

lemma pow (hf : Aff f) (l : ℕ) : Aff (fun x => f x^l) := by
  induction l with
  | zero => simp only [pow_zero]; exact const _
  | succ l ih => simp only [pow_succ]; exact ih.mul hf

lemma comp (hf : Poly f) (hg : Aff g) : Aff (fun x => f (g x)) := by
  induction hf with
  | const a => exact const _
  | id => exact hg
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

lemma sum (f : ℕ → R q → R q) (n : ℕ) (h : ∀ i < n, Aff (f i)) :
    Aff (fun x => ∑ i ∈ range n, f i x) := by
  induction n with
  | zero => simp only [range_zero,sum_empty]; exact const _
  | succ n ih =>
    simp only [sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

lemma pure (hf : Aff f) (n : ℕ) (hn : 1 ≤ n)
    (hs : ∀ i j : ℕ, i+j=n → f i=f j) :
    ∃ g : R q → R q, Poly g ∧ (∀ i j : ℕ, i+j=n → g i=g j) ∧
      ∀ i : ℕ, i ≤ n → f i=f 0+9*g i := by
  obtain ⟨a,b,p,hp,h⟩ := hf
  have ha := hs 0 n (by omega)
  have hb := hs 1 (n-1) (by omega)
  simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_sub hn,h] at ha hb
  let c := (2:R q)⁻¹*(p 0-p n-p 1+p ((n:R q)-1))
  have hc : 3*b=9*c := by
    apply (unit_two q).mul_left_cancel
    unfold c
    rw [show (2:R q)*(9*(2⁻¹*(p 0-p n-p 1+p ((n:R q)-1)))) =
      9*(2*2⁻¹)*(p 0-p n-p 1+p ((n:R q)-1)) by ring,
      ZMod.mul_inv_of_unit _ (unit_two q)]
    linear_combination hb-ha
  let g := fun x => x*c+p x-p 0
  have hg : Poly g := ((Poly.id.mul (.const _)).add hp).sub (.const _)
  have he (x : R q) : f x=f 0+9*g x := by
    rw [h,h]
    unfold g
    linear_combination x*hc
  refine ⟨fun x => (2:R q)⁻¹*(g x + g ((n:R q)-x)),
    (Poly.const _).mul (hg.add (hg.comp ((Poly.const _).sub .id))),?_,?_⟩
  · intro i j hij
    dsimp only
    rw [← hij,Nat.cast_add,add_sub_cancel_left,add_sub_cancel_right,add_comm (g i)]
  · intro i hi
    dsimp only
    have h' : f ((n:R q)-i)=f i := by
      rw [← Nat.cast_sub hi]
      exact hs _ _ (by omega)
    apply (unit_two q).mul_left_cancel
    rw [mul_add (2:R q),show (2:R q)*(9*(2⁻¹*(g i+g ((n:R q)-i)))) =
      9*(2*2⁻¹)*(g i+g ((n:R q)-i)) by ring,ZMod.mul_inv_of_unit _ (unit_two q)]
    linear_combination he i + he ((n:R q)-i) - h'
end Aff

def falling (q : ℕ) : ℕ → R q → R q
  | 0, _ => 1
  | j+1,x => (x-j)*falling q j x

lemma falling_poly (q j : ℕ) : Poly (falling q j) := by
  induction j with
  | zero => exact .const _
  | succ j ih => exact (Poly.id.sub (.const _)).mul ih

lemma falling_eval (q i j : ℕ) :
    falling q j (i:R q)=(j.factorial:R q)*(i.choose j:R q) := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [falling,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have h := congrArg (fun a : ℕ => (a:R q)) (Nat.add_one_mul_choose_eq i j)
    simp only [Nat.choose_succ_succ',Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
    linear_combination (j.factorial:R q)*h

lemma G_poly (q n : ℕ) :
    ∃ f : R q → R q, Poly f ∧ ∀ i : ℕ, i ≤ n → G q n i=1+9*f i := by
  have hd : ∀ j : ℕ, ∃ a : R q, coef q n (j+1)=9*((j+1).factorial:R q)*a := by
    intro j
    exact (factorial_dvd (j:=j+1) (by omega)).trans (coef_dvd q n (j+1))
  choose a ha using hd
  let p := fun (j : ℕ) (x : R q) => falling q (j+1) x * a j
  refine ⟨_,Poly.sum p n (fun i _ => (falling_poly q (i+1)).mul (.const _)),?_⟩
  intro i hi
  have he : G q n i=∑ j ∈ range (n+1), (i.choose j:R q)*coef q n j := by
    unfold G B
    refine sum_subset (range_mono (Nat.add_le_add_right hi 1)) ?_
    intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega),Nat.cast_zero,zero_mul]
  rw [he,sum_range_succ',mul_sum,Nat.choose_zero_right,Nat.cast_one,one_mul,
    show coef q n 0=1 from rfl,add_comm]
  congr 1
  exact sum_congr rfl fun j _ => by
    unfold p
    rw [ha,falling_eval]
    ring

def unitFac : ℕ → ℕ
  | 0 => 1
  | i+1 => unitFac i * ((3*i+1)*(3*i+2))

lemma fact_block (i : ℕ) : (3*i).factorial=3^i*i.factorial*unitFac i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ, Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,
      Nat.factorial_succ,pow_succ,unitFac,ih]
    ring

lemma unitFac_unit (i : ℕ) : IsUnit (unitFac i : R q) := by
  induction i with
  | zero => simp [unitFac]
  | succ i ih =>
    rw [unitFac,Nat.cast_mul,Nat.cast_mul]
    exact ih.mul ((unit_nat (by omega)).mul (unit_nat (by omega)))

lemma fact_choose (n i : ℕ) (hi : i ≤ n) :
    (3*n).choose (3*i) * (unitFac i * unitFac (n-i)) = n.choose i * unitFac n := by
  have he := Nat.choose_mul_factorial_mul_factorial (show 3*i ≤ 3*n by omega)
  rw [← Nat.mul_sub, fact_block,fact_block,fact_block] at he
  have hp : 3^n=3^i*3^(n-i) := by rw [←pow_add, Nat.add_sub_of_le hi]
  have h := Nat.choose_mul_factorial_mul_factorial hi
  rw [hp,← h] at he
  apply Nat.mul_left_cancel (show 0 < (3^i*3^(n-i)) * (i.factorial*(n-i).factorial) by
    exact Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity))
      (Nat.mul_pos i.factorial_pos (n-i).factorial_pos))
  linear_combination he

lemma G_exact (n i : ℕ) (hi : i ≤ n) :
    G q n i * ((unitFac i:R q)*unitFac (n-i))=(unitFac n:R q) := by
  induction i with
  | zero => simp [G_zero,unitFac]
  | succ i ih =>
    have hh := ih (by omega)
    have hni : n-i=n-(i+1)+1 := by omega
    rw [hni,unitFac] at hh
    have hr := G_ratio (q:=q) n i
    have hunit := unitFac_unit (q:=q) (n-(i+1))
    rw [unitFac]
    push_cast at hh ⊢
    have hs : (↑(n-(i+1)):R q)=(n:R q)-i-1 := by
      rw [Nat.cast_sub hi,Nat.cast_succ];ring
    rw [hs] at hh
    linear_combination hh + ((unitFac i:R q)*unitFac (n-(i+1)))*hr

lemma G_choose (n i : ℕ) (hi : i ≤ n) :
    ((3*n).choose (3*i):R q)=(n.choose i:R q)*G q n i := by
  have he := congrArg (fun k : ℕ => (k:R q)) (fact_choose n i hi)
  simp only [Nat.cast_mul] at he
  apply ((unitFac_unit (q:=q) i).mul (unitFac_unit (n-i))).mul_right_cancel
  rw [he,mul_assoc,G_exact n i hi]

end DigitLift

/-! ## Unit factors at one ternary digit -/

namespace DigitLift

variable {q : ℕ}

lemma Aff.neg {f : R q → R q} (hf : Aff f) : Aff (fun x => -f x) := by
  simpa only [neg_one_mul] using (Aff.const (-1)).mul hf

lemma Aff.inv {f : R q → R q} (hf : Aff f) (hu : IsUnit (f 0)) :
    Aff (fun x => (f x)⁻¹) := by
  have hp : Aff (fun x => 1-(f 0)⁻¹ * f x) := by
    simpa only [sub_eq_add_neg] using (Aff.const 1).add ((Aff.const (f 0)⁻¹).mul hf).neg
  have hg : Aff (fun x => (f 0)⁻¹ * geom q (1-(f 0)⁻¹*f x)) :=
    (Aff.const _).mul (Aff.comp (Poly.id.geom_poly q) hp)
  have he (x : R q) : (f x)⁻¹ = (f 0)⁻¹ * geom q (1-(f 0)⁻¹*f x) := by
    obtain ⟨a,b,g,_,h⟩ := hf
    let u := x*b+3*(g x-g 0)
    have ht : f x=f 0+3*u := by
      rw [h,h]; unfold u;ring
    have hs : 1-(f 0)⁻¹*f x=3*(-(f 0)⁻¹*u) := by
      rw [ht,mul_add,ZMod.inv_mul_of_unit _ hu];ring
    rw [hs,ht]
    exact ZMod.inv_eq_of_mul_eq_one _ _ _ (inv_spec hu u)
  convert hg using 1
  exact funext he

def part (x : R q) : ℕ → R q
  | 0 => 1
  | i+1 => (3*x+1+i)*part x i

lemma part_nat (n i : ℕ) : part (n:R q) i=((3*n+1).ascFactorial i:R q) := by
  induction i with
  | zero => simp [part]
  | succ i ih => simp only [part,ih,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_ofNat,Nat.cast_one]

lemma part_unit (x : R q) (t : ℕ) (ht : t < 3) : IsUnit (part x t) := by
  induction t with
  | zero => exact isUnit_one
  | succ t ih =>
    rw [part,show 3*x+1+t=(↑(t+1):R q)+3*x by push_cast;ring]
    exact (unit_add (unit_nat (by omega)) _).mul (ih (by omega))

lemma part_aff (n t : ℕ) : Aff (fun x : R q => part ((n:R q)-x) t) ∧
    Aff (fun x : R q => part x t) := by
  induction t with
  | zero => exact ⟨.const _,.const _⟩
  | succ t ih =>
    have hg : Aff (fun x : R q => 3*((n:R q)-x)+1+t) := by
      convert Aff.shift (3*(n:R q)+1+(t:R q)) (-1) using 1
      ext x
      ring
    have hh : Aff (fun x : R q => 3*x+1+t) := by
      convert Aff.shift (1+(t:R q)) 1 using 1
      ext x
      ring
    exact ⟨hg.mul ih.1,hh.mul ih.2⟩

lemma digit_factor {n i t a : ℕ} (hi : i ≤ n) (ha : a ≤ t) :
    (3*n+t).choose (3*i+a) * ((3*i+1).ascFactorial a *
      (3*(n-i)+1).ascFactorial (t-a)) =
        (3*n).choose (3*i) * (3*n+1).ascFactorial t := by
  have h := Nat.choose_mul_factorial_mul_factorial (show 3*i+a ≤ 3*n+t by omega)
  have h' := Nat.choose_mul_factorial_mul_factorial (show 3*i ≤ 3*n by omega)
  rw [show 3*n+t-(3*i+a)=3*(n-i)+(t-a) by omega,←Nat.factorial_mul_ascFactorial,
    ← Nat.factorial_mul_ascFactorial,←Nat.factorial_mul_ascFactorial,←h',
    ← Nat.mul_sub] at h
  apply Nat.mul_left_cancel (Nat.mul_pos (3*i).factorial_pos (3*(n-i)).factorial_pos)
  linear_combination h

lemma part_digit {n i t a : ℕ} (hi : i ≤ n) (ha : a ≤ t) :
    ((3*n+t).choose (3*i+a):R q) *
      (part (i:R q) a * part ((n:R q)-(i:R q)) (t-a)) =
      (n.choose i:R q) * G q n i * part (n:R q) t := by
  have h := congrArg (fun b : ℕ => (b:R q)) (digit_factor hi ha)
  simp only [Nat.cast_mul] at h
  rw [← Nat.cast_sub hi,part_nat,part_nat,part_nat,← G_choose n i hi]
  exact h

noncomputable def shape (q n : ℕ) : R q → R q :=
  fun x => 1+9*(G_poly q n).choose x

lemma shape_aff (q n : ℕ) : Aff (shape q n) := by
  refine ⟨1,0,_,(G_poly q n).choose_spec.1,?_⟩
  intro x
  simp [shape]

lemma shape_nat {n i : ℕ} (hi : i ≤ n) : shape q n i=G q n i :=
  ((G_poly q n).choose_spec.2 i hi).symm

lemma shape_sym {n i j : ℕ} (h : i+j=n) : shape q n i=shape q n j := by
  rw [shape_nat (by omega),shape_nat (by omega)]
  have h1 := G_exact (q:=q) n i (by omega)
  have h2 := G_exact (q:=q) n j (by omega)
  rw [show n-i=j by omega] at h1
  rw [show n-j=i by omega,mul_comm (unitFac j:R q)] at h2
  exact ((unitFac_unit (q:=q) i).mul (unitFac_unit j)).mul_right_cancel (h1.trans h2.symm)

noncomputable def cell (q n t a : ℕ) (x : R q) : R q :=
  shape q n x * part (n:R q) t * (part x a * part ((n:R q)-x) (t-a))⁻¹

lemma cell_aff (q n t a : ℕ) (ht : t < 3) (ha : a ≤ t) : Aff (cell q n t a) := by
  have h := (part_aff (q:=q) n a).2.mul (part_aff n (t-a)).1
  exact ((shape_aff q n).mul (.const _)).mul
    (h.inv ((part_unit _ _ (by omega)).mul (part_unit _ _ (by omega))))

lemma cell_nat {n i t a : ℕ} (hi : i ≤ n) (ht : t < 3) (ha : a ≤ t) :
    ((3*n+t).choose (3*i+a):R q)=(n.choose i:R q)*cell q n t a i := by
  unfold cell
  rw [shape_nat hi,← mul_assoc,← mul_assoc,← part_digit hi ha,mul_assoc,
    ZMod.mul_inv_of_unit _ ((part_unit _ _ (by omega)).mul (part_unit _ _ (by omega))),mul_one]

lemma cell_sym {n i j t a b : ℕ} (h : i+j=n) (ht : a+b=t) :
    cell q n t a i=cell q n t b j := by
  unfold cell
  rw [shape_sym h,show t-a=b by omega,show t-b=a by omega,
    ← Nat.cast_sub (show i ≤ n by omega),← Nat.cast_sub (show j ≤ n by omega),
    show n-i=j by omega,show n-j=i by omega,mul_comm (part (i:R q) a)]

end DigitLift

/-! ## Contraction on symmetric weights -/

namespace DigitLift
variable {q : ℕ}

def Sym (n : ℕ) (f : R q → R q) : Prop := ∀ i j : ℕ, i+j=n → f i=f j

def Nice (n : ℕ) (f : R q → R q) : Prop := Poly f ∧ Sym n f

def Good (n : ℕ) (f : R q → R q) : Prop :=
  Nice n f ∧ IsUnit (f 0) ∧ ∀ i : ℕ, i ≤ n → (3:R q) ∣ f i-f 0

lemma Aff.poly {f : R q → R q} (h : Aff f) : Poly f := by
  obtain ⟨a,b,g,hg,he⟩ := h
  rw [funext he]
  exact ((Poly.const _).add (((Poly.const _).mul .id).mul (.const _))).add
    ((Poly.const _).mul hg)

lemma Aff.step (a : R q) : Aff (fun x => 3*x+a) := by
  convert Aff.shift a 1 using 1
  exact funext fun x => by ring

lemma good_one (q n : ℕ) : Good n (fun _ : R q => 1) :=
  ⟨⟨.const _,fun _ _ _ => rfl⟩,isUnit_one,fun _ _ => by simp⟩

noncomputable def roll (l n t : ℕ) (f : R q → R q) (x : R q) : R q :=
  ∑ a ∈ range (t+1), (cell q n t a x)^l * f (3*x+a)

lemma roll_aff {f : R q → R q} {t : ℕ} (l n : ℕ) (ht : t < 3) (hf : Poly f) :
    Aff (roll l n t f) := by
  exact Aff.sum (fun a x => (cell q n t a x)^l*f (3*x+a)) (t+1)
    (fun a ha => ((cell_aff q n t a ht (by omega)).pow _).mul (.comp hf (.step _)))

lemma roll_sym {n t : ℕ} (l : ℕ) {f : R q → R q} (hf : Sym (3*n+t) f) :
    Sym n (roll l n t f) := by
  intro i j hij
  unfold roll
  rw [← sum_range_reflect (fun a => (cell q n t a j)^l*f (3*(j:R q)+a)) (t+1)]
  refine sum_congr rfl ?_
  intro a ha
  simp only [mem_range] at ha
  have h := hf (3*i+a) (3*j+(t+1-1-a)) (by omega)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [cell_sym hij (show a+(t+1-1-a)=t by omega),h]

lemma roll_pure {n t : ℕ} (l : ℕ) {f : R q → R q} (hf : Nice (3*n+t) f)
    (hn : 1 ≤ n) (ht : t < 3) :
    ∃ g : R q → R q, Nice n g ∧
      ∀ i : ℕ, i ≤ n → roll l n t f i=roll l n t f 0+9*g i := by
  obtain ⟨g,hg,hs,h⟩ := (roll_aff l n ht hf.1).pure n hn (roll_sym l hf.2)
  exact ⟨g,⟨hg,hs⟩,h⟩

lemma lucas {n i t a : ℕ} (ht : t < 3) (ha : a < 3) :
    (3*n+t).choose (3*i+a) ≡ t.choose a*n.choose i [MOD 3] := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p:=3) (n:=3*n+t) (k:=3*i+a)
  rwa [show (3*n+t)%3=t by omega,show (3*i+a)%3=a by omega,
    show (3*n+t)/3=n by omega,show (3*i+a)/3=i by omega] at h

lemma odd_mod3 {l : ℕ} (hl : Odd l) (x : ZMod 3) : x^l=x := by
  obtain ⟨j,rfl⟩ := hl
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)+1=2*j+1+2 by omega,pow_add,ih]
    exact (show ∀ x : ZMod 3, x*x^2=x by decide) x

lemma cell_sum_unit {l n t : ℕ} (hl : Odd l) (ht : t < 3) :
    IsUnit (∑ a ∈ range (t+1), cell q n t a 0 ^ l) := by
  have he : (∑ a ∈ range (t+1), cell q n t a 0 ^ l) =
      ((∑ a ∈ range (t+1), (3*n+t).choose a ^ l : ℕ):R q) := by
    simp only [Nat.cast_sum,Nat.cast_pow]
    refine sum_congr rfl fun a ha => ?_
    have h := cell_nat (q:=q) (show 0 ≤ n by omega) ht (show a ≤ t by simpa using ha)
    simp only [mul_zero,zero_add,Nat.choose_zero_right,Nat.cast_one,
      Nat.cast_zero,one_mul] at h
    rw [h]
  rw [he]
  apply unit_nat
  rw [← ZMod.natCast_eq_zero_iff]
  have hsum : ((∑ a ∈ range (t+1), (3*n+t).choose a ^ l : ℕ):ZMod 3) = 2^t := by
    have he' := congrArg (fun x : ℕ => (x:ZMod 3)) (Nat.sum_range_choose t)
    simp only [Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] at he' ⊢
    rw [← he']
    refine sum_congr rfl fun a ha => ?_
    have h := lucas (n:=n) (i:=0) ht (a:=a) (by simp only [mem_range] at ha;omega)
    simp only [mul_zero,zero_add,Nat.choose_zero_right,mul_one] at h
    rw [odd_mod3 hl]
    exact ZMod.natCast_eq_natCast_iff _ _ _ |>.mpr h
  rw [hsum]
  interval_cases t <;> decide

lemma roll_unit {l n t : ℕ} {f : R q → R q} (hl : Odd l) (ht : t < 3)
    (hf : Good (3*n+t) f) : IsUnit (roll l n t f 0) := by
  have h : (3:R q) ∣ roll l n t f 0 -
      (∑ a ∈ range (t+1), cell q n t a 0 ^ l)*f 0 := by
    unfold roll
    rw [sum_mul,← sum_sub_distrib]
    refine dvd_sum fun a ha => ?_
    rw [mul_zero,zero_add,←mul_sub]
    apply dvd_mul_of_dvd_right
    exact hf.2.2 a (by simp only [mem_range] at ha; omega)
  obtain ⟨y,hy⟩ := h
  rw [show roll l n t f 0=(∑ a ∈ range (t+1), cell q n t a 0 ^ l)*f 0+3*y by
    linear_combination hy]
  exact unit_add ((cell_sum_unit hl ht).mul hf.2.1) _

lemma roll_good {l n t : ℕ} {f : R q → R q} (hl : Odd l) (hn : 1 ≤ n) (ht : t < 3)
    (hf : Good (3*n+t) f) : Good n (roll l n t f) := by
  refine ⟨⟨(roll_aff l n ht hf.1.1).poly,roll_sym l hf.1.2⟩,roll_unit hl ht hf,?_⟩
  obtain ⟨g,_,h⟩ := roll_pure l hf.1 hn ht
  intro i hi
  refine ⟨3*g i,?_⟩
  rw [h i hi]
  ring

def Near (n b : ℕ) (f g : R q → R q) :=
  ∃ a : R q, IsUnit a ∧ ∃ h : R q → R q, Nice n h ∧
    ∀ i : ℕ, i ≤ n → f i=a*g i+3^b*h i

lemma shift_near {l n t : ℕ} (hl : Odd l) (hn : 1 ≤ n) (ht : t < 3) :
    Near n 2 (roll l n t (fun _ : R q => 1)) (fun _ => 1) := by
  obtain ⟨g,hg,h⟩ := roll_pure l (good_one q (3*n+t)).1 hn ht
  refine ⟨_,roll_unit (n:=n) hl ht (good_one q (3*n+t)),g,hg,?_⟩
  intro i hi
  simp only [h i hi,mul_one]
  ring

lemma roll_linear {n t b : ℕ} {a : R q} {f g h : R q → R q}
    (hr : ∀ i : ℕ, i ≤ 3*n+t → f i=a*g i+3^b*h i) (l i : ℕ) (hi : i ≤ n) :
    roll l n t f i=a*roll l n t g i+3^b*roll l n t h i := by
  unfold roll
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have he := hr (3*i+j) (by simp only [mem_range] at hj;omega)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
  rw [he]
  ring

lemma roll_near {l n t b : ℕ} {f g : R q → R q} (hl : Odd l) (hn : 1 ≤ n) (ht : t < 3)
    (hb : 1 ≤ b) (hg : Good (3*n+t) g) (h : Near (3*n+t) b f g) :
    Near n (b+2) (roll l n t f) (roll l n t g) := by
  obtain ⟨a,ha,h,hh,hf⟩ := h
  obtain ⟨h₁,hh₁,he⟩ := roll_pure l hh hn ht
  obtain ⟨g₁,hg₁,ge⟩ := roll_pure l hg.1 hn ht
  let c := roll l n t h 0 * (roll l n t g 0)⁻¹
  have hc : c*roll l n t g 0=roll l n t h 0 := by
    unfold c
    rw [mul_assoc,ZMod.inv_mul_of_unit _ (roll_unit hl ht hg),mul_one]
  have hu : IsUnit (a+3^b*c) := by
    obtain ⟨j,hj⟩ : (3:R q) ∣ (3:R q)^b := dvd_pow_self _ (by omega)
    rw [hj,mul_assoc]
    exact unit_add ha _
  refine ⟨_,hu,fun x => h₁ x-c*g₁ x,
    ⟨hh₁.1.sub ((Poly.const _).mul hg₁.1),?_⟩,?_⟩
  · intro i j hij
    dsimp only
    rw [hh₁.2 i j hij,hg₁.2 i j hij]
  · intro i hi
    dsimp only
    rw [roll_linear hf l i hi,he i hi,ge i hi,pow_add]
    linear_combination -(3:R q)^b * hc

end DigitLift

/-! ## Preservation of divisibility after removing a suffix -/

namespace DigitLift
variable {q : ℕ}

def Admiss (n : ℕ) := n%3=2 ∨ 3 ∣ n.choose (n/3)

lemma Admiss.step {n t : ℕ} (h : Admiss n) (ht : t < 3) : Admiss (3*n+t) := by
  unfold Admiss
  rw [show (3*n+t)%3=t by omega,show (3*n+t)/3=n by omega]
  by_cases he : t=2
  · exact Or.inl he
  right
  have hm := lucas (n:=n) (i:=n/3) ht (a:=n%3) (by omega)
  rw [show 3*(n/3)+n%3=n by omega] at hm
  refine Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr ?_))
  rcases h with hr|hb
  · rw [Nat.choose_eq_zero_of_lt (by omega : t < n%3)]
    simp
  · exact dvd_mul_of_dvd_right hb _

def Tr (l n : ℕ) (f : R q → R q) :=
  ∑ i ∈ range (n/3+1), (n.choose i:R q)^l * f i

lemma blocks (x : ℕ → R q) (n : ℕ) :
    (∑ i ∈ range (n*3), x i) =
    ∑ j ∈ range n, ∑ a ∈ range 3, x (3*j+a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_succ _ n,←ih]
    rw [show n*3+3=n*3+1+1+1 by omega,sum_range_succ _ (n*3+1+1),
      sum_range_succ _ (n*3+1),sum_range_succ _ (n*3)]
    simp only [sum_range_succ,range_zero,sum_empty,zero_add,Nat.add_zero,Nat.mul_comm 3 n]
    ring

lemma three_kill {n l : ℕ} (h : 3 ∣ n) (hl : q ≤ l) : (n:R q)^l=0 := by
  obtain ⟨x,rfl⟩ := h
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,show l=q+(l-q) by omega,pow_add,nil_three]
  simp

lemma digit_weight {n i t a l : ℕ} (hl : q ≤ l) (hi : i ≤ n)
    (ht : t < 3) (ha : a < 3) (f : R q → R q) :
    ((3*n+t).choose (3*i+a):R q)^l * f (↑(3*i+a):R q) =
      if a ≤ t then
        (n.choose i:R q)^l*(cell q n t a i^l*f (3*(i:R q)+a))
      else 0 := by
  split
  · rename_i hat
    rw [cell_nat hi ht hat,mul_pow,mul_assoc]
    push_cast
    rfl
  · rename_i hat
    have hh := lucas (n:=n) (i:=i) ht ha
    rw [Nat.choose_eq_zero_of_lt (by omega : t < a),zero_mul] at hh
    rw [three_kill (Nat.modEq_zero_iff_dvd.mp hh) hl,zero_mul]

lemma Tr_step {l n t : ℕ} (hl : q ≤ l) (ha : Admiss n) (ht : t < 3) (f : R q → R q) :
    Tr l (3*n+t) f=Tr l n (roll l n t f) := by
  let w := fun i : ℕ => ((3*n+t).choose i:R q)^l * f i
  have he : Tr l (3*n+t) f = ∑ i ∈ range ((n/3+1)*3), w i := by
    unfold Tr
    rw [show (3*n+t)/3=n by omega]
    refine sum_subset (range_mono (by omega : n+1 ≤ (n/3+1)*3)) ?_
    intro i hi hj
    simp only [mem_range] at hi hj
    have hi' : i=3*(n/3)+i%3 := by omega
    have hd := lucas (n:=n) (i:=n/3) ht (a:=i%3) (by omega)
    rw [← hi'] at hd
    have hb : 3 ∣ n.choose (n/3) := ha.resolve_left (by omega)
    have hz := Nat.modEq_zero_iff_dvd.mp (hd.trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hb _)))
    rw [three_kill hz hl,zero_mul]
  rw [he,blocks]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := by simp only [mem_range] at hi;omega
  unfold w roll
  rw [mul_sum]
  calc
    _ = ∑ a ∈ range 3, if a ≤ t then
          (n.choose i:R q)^l*(cell q n t a i^l*f (3*(i:R q)+a)) else 0 :=
      sum_congr rfl fun a ha => digit_weight hl hi' ht (mem_range.mp ha) f
    _ = _ := by
      rw [← sum_filter]
      exact sum_congr (by ext a; simp only [mem_filter,mem_range];omega) (fun _ _ => rfl)

lemma down {a d n t : ℕ} (ht : t < 3)
    (h₀ : a*3^(d+1) ≤ 3*n+t) (h₁ : 3*n+t < (a+1)*3^(d+1)) :
    a*3^d ≤ n ∧ n < (a+1)*3^d := by
  rw [pow_succ,←mul_assoc] at h₀ h₁
  omega

lemma descends {a d n : ℕ} (ha : Admiss a)
    (h₀ : a*3^d ≤ n) (h₁ : n < (a+1)*3^d) : Admiss n := by
  induction d generalizing n with
  | zero =>
    rw [pow_zero,mul_one] at h₀ h₁
    rwa [show n=a by omega]
  | succ d ih =>
    obtain ⟨j,t,ht,rfl⟩ : ∃ j t : ℕ, t < 3 ∧ n=3*j+t := ⟨n/3,n%3,by omega,by omega⟩
    obtain ⟨hj,hj'⟩ := down ht h₀ h₁
    exact (ih hj hj').step ht

lemma lower {a d n : ℕ} (ha : 1 ≤ a) (h₀ : a*3^d ≤ n) : 1 ≤ n :=
  le_trans (Nat.mul_pos ha (show 0 < 3^d by positivity)) h₀

lemma tr_near {a d n l b : ℕ} {f g : R q → R q}
    (hl : Odd l) (hq : q ≤ l) (ha : Admiss a) (hpos : 1 ≤ a)
    (h₀ : a*3^d ≤ n) (h₁ : n < (a+1)*3^d)
    (hb : 1 ≤ b) (he : q ≤ b+2*d) (hg : Good n g) (hn : Near n b f g) :
    Tr l n f=0 ↔ Tr l n g=0 := by
  induction d generalizing n b f g with
  | zero =>
    obtain ⟨c,hc,h,_,hh⟩ := hn
    have hz : (3:R q)^b=0 := by
      rw [show b=q+(b-q) by omega,pow_add,nil_three,zero_mul]
    have h : Tr l n f=c*Tr l n g := by
      unfold Tr
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [hh i (by simp only [mem_range] at hi;omega),hz,zero_mul,add_zero,mul_left_comm]
    rw [h]
    exact ⟨fun h' => hc.mul_left_cancel (by simpa using h'),fun h' => by rw [h',mul_zero]⟩
  | succ d ih =>
    obtain ⟨j,t,ht,rfl⟩ : ∃ j t : ℕ, t < 3 ∧ n=3*j+t := ⟨n/3,n%3,by omega,by omega⟩
    obtain ⟨hj,hj'⟩ := down ht h₀ h₁
    have hja := descends ha hj hj'
    have hjp := lower hpos hj
    rw [Tr_step hq hja ht,Tr_step hq hja ht]
    exact ih hj hj' (show 1 ≤ b+2 by omega) (by omega)
      (roll_good hl hjp ht hg) (roll_near hl hjp ht hb hg hn)

def short (l n : ℕ) := ∑ i ∈ range (n/3+1), n.choose i ^ l

lemma cast_short (l n q : ℕ) : (short l n:R q)=Tr l n (fun _ => 1) := by
  simp only [short,Tr,Nat.cast_sum,Nat.cast_pow,mul_one]

theorem digit_zero {a d n l t : ℕ}
    (hl : Odd l) (hq : q ≤ l) (ha : Admiss a) (hpos : 1 ≤ a)
    (h₀ : a*3^d ≤ n) (h₁ : n < (a+1)*3^d)
    (ht : t < 3) (he : q ≤ 2*d+2) :
    3^q ∣ short l (3*n+t) ↔ 3^q ∣ short l n := by
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff,cast_short,cast_short,
    Tr_step hq (descends ha h₀ h₁) ht]
  exact tr_near hl hq ha hpos h₀ h₁ (by decide : 1 ≤ 2) (by omega) (good_one q n)
    (shift_near hl (lower hpos h₀) ht)

theorem prefix_zero {a d n l b m : ℕ}
    (hl : Odd l) (hq : q ≤ l) (ha : Admiss a) (hpos : 1 ≤ a)
    (h₀ : a*3^d ≤ n) (h₁ : n < (a+1)*3^d)
    (hm₀ : n*3^b ≤ m) (hm₁ : m < (n+1)*3^b) (he : q ≤ 2*d+2) :
    3^q ∣ short l m ↔ 3^q ∣ short l n := by
  induction b generalizing m with
  | zero =>
    rw [pow_zero,mul_one] at hm₀ hm₁
    rw [show m=n by omega]
  | succ b ih =>
    obtain ⟨j,t,ht,rfl⟩ : ∃ j t : ℕ, t < 3 ∧ m=3*j+t := ⟨m/3,m%3,by omega,by omega⟩
    obtain ⟨hj,hj'⟩ := down ht hm₀ hm₁
    have h₂ : a*3^(d+b) ≤ j := by
      rw [pow_add,←mul_assoc]
      exact (Nat.mul_le_mul_right _ h₀).trans hj
    have h₃ : j < (a+1)*3^(d+b) := by
      rw [pow_add,←mul_assoc]
      exact hj'.trans_le (Nat.mul_le_mul_right _ h₁)
    exact (digit_zero hl hq ha hpos h₂ h₃ ht (by omega)).trans (ih hj hj')

end DigitLift

/-! ## The nonzero derivative on all relevant prefix intervals -/

namespace DigitLift

abbrev N := R 2

lemma nine : (9:N)=0 := by decide
lemma Gmod (n i : ℕ) (hi : i ≤ n) : G 2 n i=1 := by
  obtain ⟨f,_,hf⟩ := G_poly 2 n
  rw [hf i hi,nine,zero_mul,add_zero]

def coeff9 (n i : ℕ) := (n.choose i:N)

lemma cell9 {n i t a : ℕ} (hi : i ≤ n) (ht : t < 3) (ha : a ≤ t) :
    coeff9 (3*n+t) (3*i+a) =
      coeff9 n i*(part (n:N) t * (part (i:N) a * part ((n:N)-(i:N)) (t-a))⁻¹) := by
  unfold coeff9
  rw [cell_nat hi ht ha,cell,shape_nat hi,Gmod _ _ hi,one_mul]

lemma nine_shift (n : ℕ) (hr : n%3=1) : (3:N)*n=3 := by
  have h := congrArg (fun a : ℕ => (a:N)) (Nat.mod_add_div n 3)
  rw [hr] at h
  push_cast at h
  linear_combination -3*h + (↑(n/3):N)*nine

lemma part_one {n i : ℕ} (hi : i ≤ n) :
    coeff9 (3*n+1) (3*i) = coeff9 n i*(1+3*(i:N)) ∧
    coeff9 (3*n+1) (3*i+1) = coeff9 n i*(1+3*((n:N)-i)) ∧
    coeff9 (3*n+1) (3*i+2)^3=0 ∧ coeff9 (3*n+1) (3*i+2)^7=0 := by
  have h0 := cell9 hi (t:=1) (by decide) (a:=0) (by decide)
  have h1 := cell9 hi (t:=1) (by decide) (a:=1) (by decide)
  have h : ∀ u v : N,
      part u 1 * (part v 0 * part (u-v) (1-0))⁻¹=1+3*v ∧
      part u 1 * (part v 1 * part (u-v) (1-1))⁻¹=1+3*(u-v) := by decide +kernel
  have h2 := lucas (n:=n) (i:=i) (t:=1) (a:=2) (by decide) (by decide)
  rw [Nat.choose_eq_zero_of_lt (by decide : 1 < 2),zero_mul] at h2
  have hd := Nat.modEq_zero_iff_dvd.mp h2
  rw [(h _ _).1] at h0
  rw [(h _ _).2] at h1
  exact ⟨h0,h1,three_kill hd (by decide),three_kill hd (by decide)⟩

lemma part_two {n i : ℕ} (hi : i ≤ n) :
    coeff9 (3*n+2) (3*i) = coeff9 n i ∧
    coeff9 (3*n+2) (3*i+1) = coeff9 n i*(2+3*(n:N)) ∧
    coeff9 (3*n+2) (3*i+2) = coeff9 n i := by
  have h0 := cell9 hi (t:=2) (by decide) (a:=0) (by decide)
  have h1 := cell9 hi (t:=2) (by decide) (a:=1) (by decide)
  have h2 := cell9 hi (t:=2) (by decide) (a:=2) (by decide)
  have h : ∀ u v : N,
      part u 2 * (part v 0 * part (u-v) (2-0))⁻¹=1 ∧
      part u 2 * (part v 1 * part (u-v) (2-1))⁻¹=2+3*u ∧
      part u 2 * (part v 2 * part (u-v) (2-2))⁻¹=1 := by decide +kernel
  rw [(h _ _).1,mul_one] at h0
  rw [(h _ _).2.1] at h1
  rw [(h _ _).2.2,mul_one] at h2
  exact ⟨h0,h1,h2⟩

def S9 (n j : ℕ) : N := short j n

lemma S9_eq (n j : ℕ) : S9 n j=∑ i ∈ range (n/3+1), coeff9 n i ^ j := by
  simp only [S9,short,Nat.cast_sum,Nat.cast_pow,coeff9]

lemma advance9 (n t j : ℕ) (hr : n%3=1) (H : N)
    (hc : ∀ i : ℕ, i ≤ n →
    coeff9 (3*n+t) (3*i)^j + coeff9 (3*n+t) (3*i+1)^j +
      coeff9 (3*n+t) (3*i+2)^j=H*coeff9 n i^j) (ht : t < 3) :
    S9 (3*n+t) j + coeff9 (3*n+t) (3*(n/3)+2)^j=H*S9 n j := by
  rw [S9_eq,S9_eq,show (3*n+t)/3=n by omega,
    show 3*(n/3)+2=n+1 by omega,← sum_range_succ]
  rw [show (n+1+1)=(n/3+1)*3 by omega,blocks,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,Nat.add_zero]
  exact hc i (by simp only [mem_range] at hi;omega)

lemma one_step9 {n : ℕ} (hr : n%3=1) :
    S9 (3*n+1) 3=2*S9 n 3 ∧ S9 (3*n+1) 7=5*S9 n 7 := by
  have h3 (i : ℕ) (hi : i ≤ n) :
      coeff9 (3*n+1) (3*i)^3 + coeff9 (3*n+1) (3*i+1)^3 +
      coeff9 (3*n+1) (3*i+2)^3=2*coeff9 n i^3 := by
    obtain ⟨h0,h1,h2,_⟩ := part_one hi
    rw [h0,h1,h2,mul_pow,mul_pow,add_zero,←mul_add]
    have hh : ∀ x : N, (1+3*x)^3=1 := by decide
    rw [hh,hh];ring
  have h7 (i : ℕ) (hi : i ≤ n) :
      coeff9 (3*n+1) (3*i)^7 + coeff9 (3*n+1) (3*i+1)^7 +
      coeff9 (3*n+1) (3*i+2)^7=5*coeff9 n i^7 := by
    obtain ⟨h0,h1,_,h2⟩ := part_one hi
    rw [h0,h1,h2,mul_pow,mul_pow,add_zero,←mul_add]
    have hh : ∀ x : N, (1+3*x)^7=1+3*x := by decide
    rw [hh,hh,mul_sub,nine_shift n hr];ring
  have h := part_one (show n/3 ≤ n by omega)
  have ha := advance9 n 1 3 hr 2 h3 (by decide)
  have hb := advance9 n 1 7 hr 5 h7 (by decide)
  rw [h.2.2.1,add_zero] at ha
  rw [h.2.2.2,add_zero] at hb
  exact ⟨ha,hb⟩

lemma two_step9 {n : ℕ} (hr : n%3=1) :
    S9 (3*n+2) 3 + coeff9 n (n/3)^3= S9 n 3 ∧
    S9 (3*n+2) 7 + coeff9 n (n/3)^7= 7*S9 n 7 := by
  have h3 (i : ℕ) (hi : i ≤ n) :
      coeff9 (3*n+2) (3*i)^3 + coeff9 (3*n+2) (3*i+1)^3 +
      coeff9 (3*n+2) (3*i+2)^3=1*coeff9 n i^3 := by
    obtain ⟨h0,h1,h2⟩ := part_two hi
    rw [h0,h1,h2,mul_pow,nine_shift n hr,show ((2:N)+3)^3= -1 by decide];ring
  have h7 (i : ℕ) (hi : i ≤ n) :
      coeff9 (3*n+2) (3*i)^7 + coeff9 (3*n+2) (3*i+1)^7 +
      coeff9 (3*n+2) (3*i+2)^7=7*coeff9 n i^7 := by
    obtain ⟨h0,h1,h2⟩ := part_two hi
    rw [h0,h1,h2,mul_pow,nine_shift n hr,show ((2:N)+3)^7=5 by decide];ring
  have h := part_two (show n/3 ≤ n by omega)
  have ha := advance9 n 2 3 hr 1 h3 (by decide)
  have hb := advance9 n 2 7 hr 7 h7 (by decide)
  rw [h.2.2,one_mul] at ha
  rw [h.2.2] at hb
  exact ⟨ha,hb⟩

lemma lead_nine (s u : ℕ) (hs : 2 ≤ s) (hu : 2*u+1=3^s) :
    u%3=1 ∧ (u/3)%3=1 ∧ coeff9 u (u/3)=4 ∧
      S9 u 3=2^(s-1) ∧ S9 u 7=5^(s-1) := by
  induction s,hs using Nat.le_induction generalizing u with
  | base =>
    have : u=4 := by norm_num at hu;omega
    subst u
    decide
  | succ s hs ih =>
    rw [pow_succ] at hu
    obtain ⟨r,hr,rfl⟩ : ∃ r : ℕ, 2*r+1=3^s ∧ u=3*r+1 := ⟨u/3,by omega,by omega⟩
    obtain ⟨h0,h1,h2,h3,h7⟩ := ih r hr
    obtain ⟨ha,hb⟩ := one_step9 h0
    have hw := (part_one (show r/3 ≤ r by omega)).2.1
    rw [show 3*(r/3)+1=r by omega,h2,mul_sub,nine_shift _ h0,nine_shift _ h1] at hw
    rw [show (3*r+1)/3=r by omega]
    refine ⟨by omega,h0,hw.trans (by decide),?_⟩
    rw [ha,hb,h3,h7,show s+1-1=s-1+1 by omega,pow_succ (2:N) (s-1),pow_succ (5:N) (s-1)]
    exact ⟨mul_comm _ _,mul_comm _ _⟩

lemma pair_start {s u : ℕ} (hs : 3 ≤ s) (hs' : s%6=1 ∨ s%6=3) (hu : 2*u+1=3^s) :
    (3^2 ∣ short 3 (3*u+2) ∧ ¬3^2 ∣ short 7 (3*u+2)) ∨
    (¬3^2 ∣ short 3 (3*u+2) ∧ 3^2 ∣ short 7 (3*u+2)) := by
  obtain ⟨hr,_,hc,h3,h7⟩ := lead_nine s u (by omega) hu
  obtain ⟨ha,hb⟩ := two_step9 hr
  rw [hc,h3] at ha
  rw [hc,h7] at hb
  have he : S9 (3*u+2) 3=2^(s-1)-4^3 := eq_sub_of_add_eq ha
  have hf : S9 (3*u+2) 7=7*5^(s-1)-4^7 := eq_sub_of_add_eq hb
  have hs9 (j n : ℕ) : 3^2 ∣ short j n ↔ S9 n j=0 := (ZMod.natCast_eq_zero_iff _ _).symm
  simp only [hs9,he,hf]
  rcases hs' with h|h
  · rw [show s-1=6*(s/6) by omega,pow_mul,pow_mul,
      show (2:N)^6=1 by decide,show (5:N)^6=1 by decide,one_pow]
    decide
  · rw [show s-1=6*(s/6)+2 by omega,pow_add,pow_add,pow_mul,pow_mul,
      show (2:N)^6=1 by decide,show (5:N)^6=1 by decide,one_pow]
    decide

lemma pair_deriv {s u n d : ℕ} (hs : 3 ≤ s) (hs' : s%6=1 ∨ s%6=3)
    (hu : 2*u+1=3^s) (h₀ : (3*u+2)*3^d ≤ n) (h₁ : n < (3*u+3)*3^d) :
    S9 n 3 - S9 n 7 ≠ 0 := by
  have ha : Admiss (3*u+2) := Or.inl (by omega)
  have hp : 1 ≤ 3*u+2 := by omega
  have ht : (3*u+2)*3^0 ≤ 3*u+2 := by simp
  have hv : 3*u+2 < (3*u+2+1)*3^0 := by simp
  have h3 := prefix_zero (l:=3) (by decide) (show 2 ≤ 3 by decide)
    ha hp ht hv h₀ h₁ (by decide)
  have h7 := prefix_zero (l:=7) (by decide) (show 2 ≤ 7 by decide)
    ha hp ht hv h₀ h₁ (by decide)
  have he : S9 n 3=0 ↔ 3^2 ∣ short 3 (3*u+2) :=
    (ZMod.natCast_eq_zero_iff _ _).trans h3
  have hf : S9 n 7=0 ↔ 3^2 ∣ short 7 (3*u+2) :=
    (ZMod.natCast_eq_zero_iff _ _).trans h7
  intro h
  have hh := sub_eq_zero.mp h
  rw [hh] at he
  rcases pair_start hs hs' hu with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact h2 (hf.mp (he.mpr h1))
  · exact h1 (he.mp (hf.mpr h2))

end DigitLift

/-! ## Transfer between odd exponents -/

namespace DigitLift.Root

abbrev R := ZMod 9
lemma nine : (9:R)=0 := by decide
def J (n j l : ℕ) : ℤ := ∑ i ∈ range j, (n.choose i : ℤ)^l

lemma times_nonzero (x y : R) (hx : x^6 = 1) (hy : y ≠ 0) : x*y ≠ 0 := by
  intro h
  apply hy
  calc y = 1*y := (one_mul y).symm
       _ = x^5*(x*y) := by rw [←hx,pow_succ,mul_assoc]
       _ = 0 := by rw [h,mul_zero]

lemma unit_mod {u : ℕ} (hu : ¬3 ∣ u) : (u:R)^6 = 1 := by
  have ht : (3:R)*(u:R) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=3) (R:=R), ← Nat.cast_mul,
      Ne, ZMod.natCast_eq_zero_iff]
    change ¬ (9:ℕ) ∣ 3*u
    rintro ⟨j,hj⟩
    exact hu ⟨j,by omega⟩
  exact (show ∀ x : R, 3*x ≠ 0 → x^6=1 from by decide) _ ht


lemma one_lift (y : ℤ) (hy : (3:ℤ) ∣ y-1) (u v : ℕ) :
    ∃ b : ℤ, y^(3^v*u) = 1 + (3:ℤ)^v * ((u:ℤ)*(y-1)+9*b) := by
  obtain ⟨t,ht⟩ := hy
  have he : y = 1+3*t := by omega
  induction v with
  | zero =>
    simp only [pow_zero,one_mul]
    induction u with
    | zero => exact ⟨0,by simp⟩
    | succ u ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨b + (u:ℤ)*t^2 + 3*t*b,?_⟩
      rw [pow_succ,hb,Nat.cast_succ,he]
      ring
  | succ v ih =>
    obtain ⟨b,hb⟩ := ih
    let w := (u:ℤ)*t+3*b
    refine ⟨b + (3:ℤ)^v*w^2 + ((3:ℤ)^v)^2*w^3,?_⟩
    rw [show 3^(v+1)*u = 3^v*u*3 by rw [pow_succ]; ring, pow_mul, hb, ht, pow_succ (3:ℤ)]
    unfold w
    ring

lemma square_unit (x : ℤ) (hx : ¬ (3:ℤ) ∣ x) : (3:ℤ) ∣ x^2 - 1 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with h|h
  · refine ⟨(x/3)*(x+1),?_⟩
    have h1 : x-1=3*(x/3) := by omega
    linear_combination (x+1)*h1
  · refine ⟨(x/3+1)*(x-1),?_⟩
    have h1 : x+1=3*(x/3+1) := by omega
    linear_combination (x-1)*h1

lemma derivative_mod {j : ℕ} (hj : 3 ≤ j) (ho : Odd j) (x : R) :
    x^j*(x^2-1)=x^3-x^7 := by
  obtain ⟨i,hi⟩ := ho
  obtain ⟨k,hk⟩ : ∃ k : ℕ, j=3+2*k := ⟨i-1,by omega⟩
  rw [hk]
  clear hj hi hk
  induction k with
  | zero => exact (show ∀ x : R, x^(3+2*0)*(x^2-1)=x^3-x^7 by decide) x
  | succ k ih =>
    rw [show 3+2*(k+1)=3+2*k+2 by omega,pow_add,mul_right_comm,ih]
    exact (show ∀ x : R, (x^3-x^7)*x^2=x^3-x^7 by decide) x

lemma power_lift (x : ℤ) (u v j : ℕ) (hj : 3 ≤ j) (ho : Odd j) (hv : v+2 ≤ j) :
    ∃ b : ℤ, x^(j+2*(3^v*u)) - x^j = (3:ℤ)^v * ((u:ℤ)*(x^3-x^7)+9*b) := by
  by_cases hd : (3:ℤ) ∣ x
  · obtain ⟨a,ha⟩ : (3:ℤ)^(v+2) ∣ x^j :=
      (pow_dvd_pow _ hv).trans (pow_dvd_pow_of_dvd hd _)
    obtain ⟨b,hb⟩ : (3:ℤ)^2 ∣ x^3 - x^7 := by
      apply dvd_sub <;>
        exact (pow_dvd_pow _ (by decide)).trans (pow_dvd_pow_of_dvd hd _)
    refine ⟨a*(x^(2*(3^v*u))-1)-(u:ℤ)*b,?_⟩
    rw [pow_add x,ha,hb,pow_add (3:ℤ)]
    ring
  · obtain ⟨a,ha⟩ := one_lift (x^2) (square_unit x hd) u v
    have hz : (9:ℤ) ∣ x^j*(x^2-1) - (x^3-x^7) := by
      rw [← show ((9:ℕ):ℤ)=9 by norm_num,← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr (derivative_mod hj ho _)
    obtain ⟨b,hb⟩ := hz
    refine ⟨x^j*a+(u:ℤ)*b,?_⟩
    rw [pow_add,pow_mul,ha]
    linear_combination ((3:ℤ)^v*(u:ℤ))*hb

lemma sum_lift (n m u v j : ℕ) (hj : 3 ≤ j) (ho : Odd j) (hv : v+2 ≤ j) :
    ∃ b : ℤ, J n m (j+2*(3^v*u)) - J n m j =
      (3:ℤ)^v * ((u:ℤ)*(J n m 3 - J n m 7)+9*b) := by
  induction m with
  | zero => exact ⟨0,by simp [J]⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := power_lift (n.choose m:ℤ) u v j hj ho hv
    refine ⟨a+b,?_⟩
    unfold J at ha ⊢
    simp only [sum_range_succ]
    linear_combination ha + hb
lemma root_congr {n m i j e : ℕ} (hi : 3 ≤ i) (ho : Odd i) (hj : Odd j)
    (hij : i ≤ j) (he : e+1 ≤ i) (hd : (J n m 3:R)-(J n m 7:R) ≠ 0)
    (hp : (3:ℤ)^(e+1) ∣ J n m i) (hq : (3:ℤ)^(e+1) ∣ J n m j) :
    3^e ∣ j-i := by
  by_cases heq : i = j
  · rw [heq,Nat.sub_self]
    exact dvd_zero _
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := hj
  obtain ⟨v,u,hu,hf⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=b-a) (by omega) 3 (by decide)
  have hj' : j=i+2*(3^v*u) := by omega
  by_cases hv : e ≤ v
  · rw [hj',Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hv).trans (dvd_mul_right _ _)) _
  obtain ⟨c,hc⟩ := sum_lift n m u v i hi ⟨a,ha⟩ (by omega)
  have hz : (3:ℤ)^(v+2) ∣ J n m j-J n m i :=
    (pow_dvd_pow _ (show v+2 ≤ e+1 by omega)).trans (dvd_sub hq hp)
  obtain ⟨d,hd'⟩ := hz
  rw [hj',hc,pow_add (3:ℤ),mul_assoc] at hd'
  have ht := mul_left_cancel₀ (by positivity : (3:ℤ)^v ≠ 0) hd'
  have hh := congrArg (fun x : ℤ => (x:R)) ht
  simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,Int.cast_pow,
    Int.cast_sub,show (3:R)^2=0 by decide,nine,zero_mul,add_zero] at hh
  exact False.elim (times_nonzero _ _ (unit_mod hu) hd hh)


lemma div_three (n m : ℕ) : (3:ℤ) ∣ J n m 3-J n m 7 := by
  rw [← show ((3:ℕ):ℤ)=3 by norm_num,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [J,Int.cast_sub,Int.cast_sum,Int.cast_pow,Int.cast_natCast,
    DigitLift.odd_mod3 (by decide : Odd 3),DigitLift.odd_mod3 (by decide : Odd 7),sub_self]

lemma period {n m i j q : ℕ} (hi : 3 ≤ i) (ho : Odd i) (hj : Odd j)
    (hij : i ≤ j) (hq : 2 ≤ q) (he : q ≤ i) (h : 3^(q-1) ∣ j-i) :
    (3:ℤ)^q ∣ J n m j - J n m i := by
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := hj
  have hc : Nat.Coprime (3^(q-1)) 2 := (show Nat.Coprime 3 2 by decide).pow_left _
  obtain ⟨u,hu⟩ : 3^(q-1) ∣ b-a :=
    hc.dvd_of_dvd_mul_left (show 3^(q-1) ∣ 2*(b-a) by rwa [show 2*(b-a)=j-i by omega])
  have hj' : j = i+2*(3^(q-2)*(3*u)) := by
    rw [show q-1=q-2+1 by omega,pow_succ,mul_assoc] at hu
    omega
  obtain ⟨d,hd⟩ := sum_lift n m (3*u) (q-2) i hi ⟨a,ha⟩ (by omega)
  obtain ⟨c,hc'⟩ := div_three n m
  refine ⟨(u:ℤ)*c+d,?_⟩
  rw [hj',hd,hc',show (3:ℤ)^q=3^(q-2)*3^2 by rw [←pow_add,show q-2+2=q by omega]]
  push_cast
  ring

lemma equiv {n m i j q : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j) (ho : Odd i) (ho' : Odd j)
    (hq : 2 ≤ q) (he : q ≤ i) (he' : q ≤ j) (hd : (J n m 3:R)-(J n m 7:R) ≠ 0)
    (hp : (3:ℤ)^q ∣ J n m i) :
    (3:ℤ)^q ∣ J n m j ↔ 3^(q-1) ∣ Nat.dist j i := by
  constructor
  · intro h
    have hp' : (3:ℤ)^(q-1+1) ∣ J n m i := by rwa [show q-1+1=q by omega]
    have h' : (3:ℤ)^(q-1+1) ∣ J n m j := by rwa [show q-1+1=q by omega]
    rcases le_total i j with hij|hji
    · rw [Nat.dist_eq_sub_of_le_right hij]
      exact root_congr hi ho ho' hij (by omega) hd hp' h'
    · rw [Nat.dist_eq_sub_of_le hji]
      exact root_congr hj ho' ho hji (by omega) hd h' hp'
  · intro h
    rcases le_total i j with hij|hji
    · rw [Nat.dist_eq_sub_of_le_right hij] at h
      exact (dvd_sub_left hp).mp (period hi ho ho' hij hq he h)
    · rw [Nat.dist_eq_sub_of_le hji] at h
      exact (dvd_sub_right hp).mp (period hj ho' ho hji hq he' h)

lemma castJ (n l : ℕ) : J n (n/3+1) l = (short l n:ℤ) := by
  simp only [J,short,Nat.cast_sum,Nat.cast_pow]

end DigitLift.Root

namespace DigitLift

lemma root_iff {s u n d l j q : ℕ} (hs : 3 ≤ s) (hs' : s%6=1 ∨ s%6=3)
    (hu : 2*u+1=3^s) (h₀ : (3*u+2)*3^d ≤ n) (h₁ : n < (3*u+3)*3^d)
    (hl : 3 ≤ l) (hj : 3 ≤ j) (ho : Odd l) (ho' : Odd j)
    (hq : 2 ≤ q) (he : q ≤ l) (he' : q ≤ j) (hp : 3^q ∣ short l n) :
    3^q ∣ short j n ↔ 3^(q-1) ∣ Nat.dist j l := by
  have hd := pair_deriv hs hs' hu h₀ h₁
  have hh : (Root.J n (n/3+1) 3 : Root.R)-(Root.J n (n/3+1) 7 : Root.R) ≠ 0 := by
    rw [Root.castJ,Root.castJ,Int.cast_natCast,Int.cast_natCast]
    exact hd
  have hp' : (3:ℤ)^q ∣ Root.J n (n/3+1) l := by rw [Root.castJ];exact_mod_cast hp
  have hr := Root.equiv hl hj ho ho' hq he he' hh hp'
  rw [Root.castJ] at hr
  exact_mod_cast hr

end DigitLift

/-! ## Position and spacing of the candidates -/

namespace DigitLift

lemma depth_size (r : ℕ) : 6*(2*r+1)^2 < 41*3^r := by
  by_cases h : r=0
  · subst r;decide
  have hr : 1 ≤ r := by omega
  clear h
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ 3 r]
    nlinarith

lemma depth_lt {s u r b n k l : ℕ} (hs : 3 ≤ s) (hu : 2*u+1=3^s)
    (h₀ : (3*u+2)*3^r ≤ n) (hm₀ : n*3^b ≤ 3*k+1)
    (hk : k+1 < 2*l^2) : 2*r+2 ≤ l := by
  have hp := Nat.pow_le_pow_right (show 0 < 3 by decide) hs
  have hu' : 41 ≤ 3*u+2 := by norm_num at hp;omega
  have hn := (Nat.mul_le_mul_right (3^r) hu').trans h₀
  have hnm := (Nat.le_mul_of_pos_right n (show 0 < 3^b by positivity)).trans hm₀
  by_contra h
  have ht := Nat.pow_le_pow_left (show l ≤ 2*r+1 by omega) 2
  have hd := depth_size r
  omega

lemma interval_height {s u r b n k l : ℕ} (hs : 3 ≤ s) (hu : 2*u+1=3^s)
    (h₁ : n < (3*u+3)*3^r) (hm₁ : 3*k+1 < (n+1)*3^b)
    (hk : 3*l < 5*(k+1)) : l < 3^(s+r+b) := by
  have hp := Nat.pow_le_pow_right (show 0 < 3 by decide) hs
  norm_num at hp
  have hn := Nat.mul_le_mul_right (3^b) h₁
  have he : 3*k+2 ≤ (3*u+3)*3^(r+b) := by
    rw [pow_add,←mul_assoc]
    exact hm₁.trans_le hn
  have hu' : 5*(3*u+3)+5 ≤ 9*3^s := by omega
  have hv := Nat.mul_le_mul_right (3^(r+b)) hu'
  have hb : 0 < 3^(r+b) := by positivity
  rw [add_assoc s r b,pow_add 3 s (r+b)]
  rw [add_mul, mul_assoc 9,mul_assoc 5] at hv
  omega

lemma close_rows {r b n k m : ℕ}
    (hk : n*3^b ≤ 3*k+1) (hk' : 3*k+1 < (n+1)*3^b)
    (hm : n*3^b ≤ 3*m+1) (hm' : 3*m+1 < (n+1)*3^b)
    (hb : b ≤ 2*r+2) : Nat.dist m k < 3^(2*r+1) := by
  have hp : 3^b ≤ 3^(2*r+1)*3 := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hb
  rw [add_mul,one_mul] at hk' hm'
  unfold Nat.dist
  omega

lemma prefix_root {s u r b n l k j q : ℕ}
    (hs : 3 ≤ s) (hs' : s%6=1 ∨ s%6=3) (hu : 2*u+1=3^s)
    (h₀ : (3*u+2)*3^r ≤ n) (h₁ : n < (3*u+3)*3^r)
    (hk : n*3^b ≤ 3*k+1) (hk' : 3*k+1 < (n+1)*3^b)
    (hl : 7 ≤ l) (ho : Odd l)
    (hpl : 3^l ∣ ∑ i ∈ range (k+1), ((3*k+1).choose i)^l)
    (hq : 2 ≤ q) (he : q ≤ 2*r+2) (hel : q ≤ l)
    (hj : 3 ≤ j) (hoj : Odd j) (hej : q ≤ j) :
    3^q ∣ short j n ↔ 3^(q-1) ∣ Nat.dist j l := by
  have ha : Admiss (3*u+2) := Or.inl (by omega)
  have hp : 3^q ∣ short l (3*k+1) := by
    unfold short
    rw [show (3*k+1)/3=k by omega]
    exact (pow_dvd_pow _ hel).trans hpl
  exact root_iff hs hs' hu h₀ h₁ (by omega) hj ho hoj hq hel hej
    ((prefix_zero ho hel ha (by omega) h₀ h₁ hk hk' he).mp hp)

end DigitLift
end GPLocal5
theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro v u a n hv hv' hu hn hn'
  constructor
  · intro k b l q hk hk' hl ho hp hq he hel
    change 3^l ∣ ∑ i ∈ Finset.range ((3*k+1)/3+1), (3*k+1).choose i ^ l at hp
    rw [show (3*k+1)/3=k by omega] at hp
    exact (GPLocal5.DigitLift.prefix_root hv hv' hu hn hn' hk hk' hl ho hp
      hq he hel (by omega : 3 ≤ l) ho hel).mpr (by simp [Nat.dist])
  · intro l j q hl hj ho ho' hq he he' hp hp'
    exact (GPLocal5.DigitLift.root_iff hv hv' hu hn hn' hl hj ho ho' hq he he' hp).mp hp'
