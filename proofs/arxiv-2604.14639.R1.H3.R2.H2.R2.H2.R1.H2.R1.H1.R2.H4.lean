import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2
-- Exceptional center via xg7’s expansion with scaled moment estimates and global Taylor bounds.

namespace Center
open Finset ModalBound

lemma tail_next (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (f g : ℕ → ℝ) (hf : f 0 = 0)
    (step : ∀ j, f (j+1) = f j + (x-1)*g j)
    (pre : ∀ j : ℕ, |g j| ≤ (j:ℝ)^k * |x-1|^k * |x^j-1|) (l : ℕ) :
    |f l| ≤ (l:ℝ)^(k+1) * |x-1|^(k+1) * |x^l-1| := by
  induction l with
  | zero => rw [hf,abs_zero]; positivity
  | succ l ih =>
    rw [step]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    apply (add_le_add ih (mul_le_mul_of_nonneg_left (pre l) (abs_nonneg _))).trans
    have he : |x^l-1| ≤ |x^(l+1)-1| := by
      rcases le_total x 1 with t|t
      · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hx t)),
          abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hx t)), pow_succ]
        linarith only [mul_le_mul_of_nonneg_left t (pow_nonneg hx l)]
      · rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ t)),
          abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ t)), pow_succ]
        linarith only [mul_le_mul_of_nonneg_left t (pow_nonneg hx l)]
    calc
      _ = ((l:ℝ)+1)*(l:ℝ)^k * |x-1|^(k+1) * |x^l-1| := by
        rw [pow_succ _ k, pow_succ _ k]
        ring
      _ ≤ _ := by
        rw [Nat.cast_add,Nat.cast_one, pow_succ ((l:ℝ)+1), mul_comm (((l:ℝ)+1)^k)]
        gcongr
        linarith

noncomputable def T0 (x : ℝ) (l : ℕ) : ℝ := x^l-1
lemma tail0 (x : ℝ) (_hx : 0 ≤ x) (l : ℕ) :
    |T0 x l| ≤ (l:ℝ)^0 * |x-1|^0 * |x^l-1| := by
  simp [T0]

noncomputable def T1 (x : ℝ) (l : ℕ) : ℝ := x^l-1-(l:ℝ)*(x-1)
lemma tail1 (x : ℝ) (hx : 0 ≤ x) (l : ℕ) :
    |T1 x l| ≤ (l:ℝ)^1 * |x-1|^1 * |x^l-1| := by
  refine tail_next x hx 0 (T1 x) (T0 x) (by norm_num [T1]) ?_ (tail0 x hx) l
  intro j
  simp only [T1,T0,Nat.cast_add,Nat.cast_one,pow_succ x j]
  ring

noncomputable def T2 (x : ℝ) (l : ℕ) : ℝ := x^l-1-(l:ℝ)*(x-1)-(l:ℝ)*(l-1)/2*(x-1)^2
lemma tail2 (x : ℝ) (hx : 0 ≤ x) (l : ℕ) :
    |T2 x l| ≤ (l:ℝ)^2 * |x-1|^2 * |x^l-1| := by
  refine tail_next x hx 1 (T2 x) (T1 x) (by norm_num [T2]) ?_ (tail1 x hx) l
  intro j
  simp only [T2,T1,Nat.cast_add,Nat.cast_one,pow_succ x j]
  ring

noncomputable def T3 (x : ℝ) (l : ℕ) : ℝ := x^l-1-(l:ℝ)*(x-1)-(l:ℝ)*(l-1)/2*(x-1)^2-(l:ℝ)*(l-1)*(l-2)/6*(x-1)^3
lemma tail3 (x : ℝ) (hx : 0 ≤ x) (l : ℕ) :
    |T3 x l| ≤ (l:ℝ)^3 * |x-1|^3 * |x^l-1| := by
  refine tail_next x hx 2 (T3 x) (T2 x) (by norm_num [T3]) ?_ (tail2 x hx) l
  intro j
  simp only [T3,T2,Nat.cast_add,Nat.cast_one,pow_succ x j]
  ring

noncomputable def T4 (x : ℝ) (l : ℕ) : ℝ := x^l-1-(l:ℝ)*(x-1)-(l:ℝ)*(l-1)/2*(x-1)^2-(l:ℝ)*(l-1)*(l-2)/6*(x-1)^3-(l:ℝ)*(l-1)*(l-2)*(l-3)/24*(x-1)^4
lemma tail4 (x : ℝ) (hx : 0 ≤ x) (l : ℕ) :
    |T4 x l| ≤ (l:ℝ)^4 * |x-1|^4 * |x^l-1| := by
  refine tail_next x hx 3 (T4 x) (T3 x) (by norm_num [T4]) ?_ (tail3 x hx) l
  intro j
  simp only [T4,T3,Nat.cast_add,Nat.cast_one,pow_succ x j]
  ring

noncomputable def c (l b : ℝ) := 1/(l*(1+b))
noncomputable def j (l b : ℝ) := (b*l-b+l+1)/(2*l*(1+b))
noncomputable def α (l : ℝ) := (l-1)/2
noncomputable def β (l b : ℝ) := (b-1)*(l^2-1)/12
noncomputable def γ (l b : ℝ) := (l^2-1)*(b^2-b*l+1)/24

lemma bounds (l b : ℝ) (hl : 2 ≤ l) (hb : 0 < b) (hb' : b ≤ 1) (hbl : b*l ≤ 1) :
    0 ≤ c l b ∧ c l b*l ≤ 1 ∧ |j l b| ≤ 1 ∧ |α l| ≤ l/2 ∧
    |β l b| ≤ l^2/12 ∧ |γ l b| ≤ l^2/12 := by
  have lp : 0 < l := by linarith
  unfold c j α β γ
  refine ⟨by positivity, ?_,?_,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  · rw [abs_le]
    constructor
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]
    constructor <;> nlinarith [show 0 ≤ b*(l^2-1) by apply mul_nonneg hb.le; nlinarith,
      show 0 ≤ (1-b)*(l^2-1) by apply mul_nonneg (by linarith); nlinarith]
  · rw [abs_le]
    have lo : 0 ≤ b^2-b*l+1 := by nlinarith
    have hi : b^2-b*l+1 ≤ 2 := by nlinarith
    constructor <;> nlinarith [mul_nonneg (by nlinarith : 0 ≤ l^2-1) lo,
      mul_le_mul_of_nonneg_left hi (by nlinarith : 0 ≤ l^2-1)]

lemma joint (Y Z b : ℝ) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hb : 0 < b) (hb' : b ≤ 1)
    (hz : Z-1 = -b*(Y-1)) (l k : ℕ) (g : ℝ → ℕ → ℝ)
    (ht : ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, |g x n| ≤ (n:ℝ)^(k+1) * |x-1| ^(k+1) * |x^n-1|) :
    |g Y l| + (1/b)* |g Z l| ≤ (l:ℝ)^(k+1) * |Y-1| ^k * ((Y-1)*(Y^l-Z^l)) := by
  have ez := ht Z hZ l
  rw [hz,abs_mul,abs_neg,abs_of_pos hb,mul_pow] at ez
  have h : 1/b* |g Z l| ≤ (l:ℝ)^(k+1) * |Y-1| ^(k+1) * |Z^l-1| := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb, one_mul]
    apply ez.trans
    have hb1 : b^(k+1) ≤ b := by rw [pow_succ]; simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (n:=k) hb.le hb') hb.le
    rw [show (l:ℝ)^(k+1) * |Y-1| ^(k+1) * |Z^l-1| * b =
      (l:ℝ)^(k+1)*(b* |Y-1| ^(k+1))* |Z^l-1| by ring]
    gcongr
  have g1 : |Y-1| * |Y^l-1| = (Y-1)*(Y^l-1) := by
    rw [← abs_mul,abs_of_nonneg (step_size Y hY l).1]
  have g2 : |Y-1| * |Z^l-1| = -(Y-1)*(Z^l-1) := by
    have he : |Z-1| * |Z^l-1| = (Z-1)*(Z^l-1) := by
      rw [← abs_mul, abs_of_nonneg (step_size Z hZ l).1]
    rw [hz,abs_mul,abs_neg,abs_of_pos hb] at he
    apply mul_left_cancel₀ hb.ne'
    linarith only [he]
  apply (add_le_add (ht Y hY l) h).trans
  rw [pow_succ |Y-1| k]
  linarith only [congrArg (fun z : ℝ => (l:ℝ)^(k+1)* |Y-1| ^k*z) g1,
    congrArg (fun z : ℝ => (l:ℝ)^(k+1)* |Y-1| ^k*z) g2]

lemma abs_sum3 (x y z : ℝ) : |x-y-z| ≤ |x|+|y|+|z| :=
  (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)

set_option maxHeartbeats 1500000 in
lemma approx (Y Z b : ℝ) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hb : 0 < b) (hb' : b ≤ 1)
    (hz : Z-1 = -b*(Y-1)) (l : ℕ) (hl : 2 ≤ (l:ℝ)) (hbl : b*l ≤ 1) :
    let y := Y-1
    let L := Y^l-Z^l
    let G := y*L
    let H := Y^l+(1/b)*Z^l-(1+1/b)
    0 ≤ G ∧ |y*Y^l - c l b*L - j l b*G| ≤ 3*l* |y| *G ∧
    |y^2*Y^l - c l b*G| ≤ 2* |y| *G ∧
    |H - (α l+β l b*y+γ l b*y^2)*G| ≤ 2*(l:ℝ)^4* |y| ^3*G := by
  intro y L G H
  have h1 := joint Y Z b hY hZ hb hb' hz l 0 T1 tail1
  have h2 := joint Y Z b hY hZ hb hb' hz l 1 T2 tail2
  have h3 := joint Y Z b hY hZ hb hb' hz l 2 T3 tail3
  have h4 := joint Y Z b hY hZ hb hb' hz l 3 T4 tail4
  norm_num only [Nat.reduceAdd,pow_zero,pow_one,mul_one] at h1 h2 h3 h4
  change _ ≤ (l:ℝ)*G at h1
  change _ ≤ (l:ℝ)^2* |y| *G at h2
  change _ ≤ (l:ℝ)^3* |y| ^2*G at h3
  have lp : 0 < (l:ℝ) := by linarith
  have g0 : 0 ≤ G := nonneg_of_mul_nonneg_right (le_trans (by positivity) h1) lp
  have scale : 1 ≤ 1/b := (le_div_iff₀ hb).mpr (by linarith)
  have hsub (X Z : ℝ) : |X-Z| ≤ |X|+(1/b)* |Z| := by
    apply (abs_sub _ _).trans
    linarith only [mul_le_mul_of_nonneg_right scale (abs_nonneg Z)]
  have d1 := (hsub _ _).trans h1
  have d2 := (hsub _ _).trans h2
  have d3 := (hsub _ _).trans h3
  have d4 : |T4 Y l + (1/b)*T4 Z l| ≤ (l:ℝ)^4* |y| ^3*G := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1/b)]
    exact h4
  have e1 : |T1 Y l| ≤ (l:ℝ)*G := le_trans (le_add_of_nonneg_right (by positivity)) h1
  have e0 : |y| * |Y^l-1| ≤ G := by
    rw [← abs_mul,abs_of_nonneg (step_size Y hY l).1]
    have h := (step_size Z hZ l).1
    rw [hz] at h
    have hh : 0 ≤ -(Y-1)*(Z^l-1) := nonneg_of_mul_nonneg_right
      (by linarith only [h] : 0 ≤ b*(-(Y-1)*(Z^l-1))) hb
    dsimp [G,L,y]
    linarith only [hh]
  obtain ⟨hc,hc',hj,ha,hbe,hg⟩ := bounds l b hl hb hb' hbl
  have hx1 : |c l b| * |T1 Y l-T1 Z l| ≤ G := by
    rw [abs_of_nonneg hc]
    linarith only [mul_le_mul_of_nonneg_left d1 hc,mul_le_mul_of_nonneg_right hc' g0]
  have hx2 : |c l b| * |T2 Y l-T2 Z l| ≤ l* |y| *G := by
    rw [abs_of_nonneg hc]
    linarith only [mul_le_mul_of_nonneg_left d2 hc,
      mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (l:ℝ)* |y| *G)]
  have corner : Z = 1-b*(Y-1) := by linarith only [hz]
  refine ⟨g0, ?_, ?_, ?_⟩
  · have e : y*Y^l-c l b*L-j l b*G =
        y*T1 Y l-c l b*(T2 Y l-T2 Z l)-j l b*y*(T1 Y l-T1 Z l) := by
      dsimp [G,L,y,T1,T2,c,j]
      rw [corner]
      field_simp
      ring
    rw [e]
    apply (abs_sum3 _ _ _).trans
    simp only [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left e1 (abs_nonneg y),hx2,
      mul_le_mul_of_nonneg_left (mul_le_mul hj d1 (abs_nonneg _) zero_le_one) (abs_nonneg y)]
  · have e : y^2*Y^l-c l b*G = y*(y*(Y^l-1)-c l b*(T1 Y l-T1 Z l)) := by
      dsimp [G,L,y,T1,c]
      rw [corner]
      field_simp
      ring
    rw [e,abs_mul]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)).trans
    simp only [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left e0 (abs_nonneg y),mul_le_mul_of_nonneg_left hx1 (abs_nonneg y)]
  · have e : H-(α l+β l b*y+γ l b*y^2)*G =
        T4 Y l+(1/b)*T4 Z l-α l*y*(T3 Y l-T3 Z l)-
          β l b*y^2*(T2 Y l-T2 Z l)-γ l b*y^3*(T1 Y l-T1 Z l) := by
      dsimp [H,G,L,y,T1,T2,T3,T4,α,β,γ]
      rw [corner]
      field_simp
      ring
    rw [e]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_sum3 _ _ _) le_rfl).trans
    rw [abs_mul (α l*y), abs_mul (α l),abs_mul (β l b*y^2),abs_mul (β l b),
      abs_mul (γ l b*y^3),abs_mul (γ l b),abs_pow,abs_pow]
    linarith only [d4,mul_le_mul_of_nonneg_left (mul_le_mul ha d3 (abs_nonneg _) (by positivity)) (abs_nonneg y),
      mul_le_mul_of_nonneg_left (mul_le_mul hbe d2 (abs_nonneg _) (by positivity)) (sq_nonneg |y|),
      mul_le_mul_of_nonneg_left (mul_le_mul hg d1 (abs_nonneg _) (by positivity)) (by positivity : 0 ≤ |y| ^3),
      mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (l:ℝ)^3 * |y|^3 * G),
      show 0 ≤ (l:ℝ)^4* |y| ^3*G by positivity]

lemma sizes (h t l M2 M4 R2 R4 S1 S3 : ℝ)
    (hp : 0 < h) (tp : 0 < t) (lp : 2 ≤ l)
    (small : 1000*h*l ≤ 1) (tiny : 1000*h ≤ t^2)
    (r2 : 0 ≤ R2) (r4 : 0 ≤ R4)
    (b2 : R2 ≤ h*(5*M2+3*h^2)) (b4 : R4 ≤ 40*h*(M4+h^4))
    (c2 : l*M2 ≤ 2*h+l^2*R2) (c4 : l*M4 ≤ 2*R2+l^2*R4)
    (s1 : 2*t*S1 ≤ t^2*h+R2) (s3 : 2*t*S3 ≤ t^2*R2+R4) :
    S1 ≤ t*h ∧ l*S3 ≤ 7*t*h^2 := by
  have l0 : 0 < l := by linarith
  have z2 : l*R2 ≤ 12*h^2 := by
    linarith only [mul_le_mul_of_nonneg_left b2 l0.le, mul_le_mul_of_nonneg_left c2 hp.le,
      mul_le_mul_of_nonneg_right small (sq_nonneg h),
      mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ l*R2),sq_nonneg h]
  have z4 : l^2*R4 ≤ 1100*h^3 := by
    have p : h^2*l^2 ≤ 1 := by nlinarith only [pow_le_pow_left₀ (by positivity) small 2]
    linarith only [mul_le_mul_of_nonneg_left b4 (sq_nonneg l),
      mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ h*l),
      mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ l^2*R4),
      mul_le_mul_of_nonneg_left z2 hp.le,
      mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ h^3),show 0 ≤ h^3 by positivity]
  constructor
  · apply le_of_mul_le_mul_left _ tp
    linarith only [s1,z2,mul_le_mul_of_nonneg_right lp r2,mul_le_mul_of_nonneg_right tiny hp.le,sq_nonneg h]
  · apply le_of_mul_le_mul_left _ tp
    linarith only [mul_le_mul_of_nonneg_left s3 l0.le,mul_le_mul_of_nonneg_left z2 (sq_nonneg t),
      z4,mul_le_mul_of_nonneg_right lp (by positivity : 0 ≤ l*R4),
      mul_le_mul_of_nonneg_right tiny (sq_nonneg h), show 0 ≤ h^3 by positivity]

noncomputable def K (l b : ℝ) := β l b*(2*j l b-1)+3*c l b*γ l b

lemma scalar (h t l b M1 M2 R1 R2 S1 S3 H : ℝ) (hp : 0 < h) (tp : 0 < t)
    (hl : 2 ≤ l) (hb : 0 < b) (hb' : b ≤ 1) (hbl : b*l ≤ 1)
    (ht : 3*l*t ≤ 1) (ht' : 7*h ≤ t)
    (s1 : S1 ≤ t*h) (s3 : l*S3 ≤ 7*t*h^2)
    (e1 : R1 = h*(2*M1-h)) (e2 : R2 = h*(3*M2-3*h*M1+h^2))
    (m1 : |M1-j l b*h| ≤ 3*l*S1) (m2 : |M2-c l b*h| ≤ 2*S1)
    (hh : |H-α l*h-β l b*R1-γ l b*R2| ≤ 2*l^4*S3) :
    α l*h+K l b*h^2-16*l^3*t*h^2 ≤ H := by
  obtain ⟨_,_,hj,_,hbe,hg⟩ := bounds l b hl hb hb' hbl
  have lp : 0 < l := by linarith
  have u : |M1-j l b*h| ≤ 3*l*t*h := by
    linarith only [m1,mul_le_mul_of_nonneg_left s1 lp.le]
  have v : |M1| ≤ 2*h := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp u).1,(abs_le.mp u).2,
      mul_le_mul_of_nonneg_right ht hp.le,mul_le_mul_of_nonneg_right (abs_le.mp hj).1 hp.le,
      mul_le_mul_of_nonneg_right (abs_le.mp hj).2 hp.le]
  have p : |R1-(2*j l b-1)*h^2| ≤ 6*l*t*h^2 := by
    rw [e1,show h*(2*M1-h)-(2*j l b-1)*h^2 = 2*h*(M1-j l b*h) by ring,
      abs_mul,abs_of_pos (by positivity : 0 < 2*h)]
    linarith only [mul_le_mul_of_nonneg_left u hp.le]
  have q : |R2-3*c l b*h^2| ≤ 7*t*h^2 := by
    rw [e2,abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left (abs_le.mp m2).1 hp.le,
      mul_le_mul_of_nonneg_left (abs_le.mp m2).2 hp.le,
      mul_le_mul_of_nonneg_left (abs_le.mp v).1 (sq_nonneg h),
      mul_le_mul_of_nonneg_left (abs_le.mp v).2 (sq_nonneg h),
      mul_le_mul_of_nonneg_left s1 hp.le, mul_le_mul_of_nonneg_right ht' (sq_nonneg h),
      show 0 ≤ h^3 by positivity]
  have u1 := mul_le_mul hbe p (abs_nonneg _) (by positivity)
  have u2 := mul_le_mul hg q (abs_nonneg _) (by positivity)
  rw [← abs_mul, abs_le] at u1 u2
  unfold K
  linarith only [u1.1,u2.1,(abs_le.mp hh).1,
    mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ l^3),
    mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ l^2*t*h^2),
    show 0 ≤ l^2*t*h^2 by positivity]

lemma moment2 (y h : ℝ) :
    3*y^2-3*h*y+h^2 ≤ 5*y^2+3*h^2 := by nlinarith [sq_nonneg (y+h)]
lemma moment4 (y h : ℝ) (hp : 0 ≤ h) :
    y^5-(y-h)^5 ≤ 40*h*(y^4+h^4) := by
  have h1 : 5*y^4-10*y^3*h+10*y^2*h^2-5*y*h^3+h^4 ≤ 40*(y^4+h^4) := by
    linarith only [sq_nonneg (y^2+y*h),sq_nonneg (y*h+h^2),sq_nonneg (y^2-h^2),
      show 0 ≤ y^4 by positivity,show 0 ≤ h^4 by positivity]
  linarith only [mul_le_mul_of_nonneg_left h1 hp]

lemma young (t y : ℝ) : 2*t* |y| ≤ t^2+y^2 := by
  have m := sq_nonneg (t- |y|)
  linarith only [m,sq_abs y]

lemma abs_total (S : Finset ℕ) (f g : ℕ → ℝ) (h : ∀ i ∈ S, |f i| ≤ g i) :
    |∑ i ∈ S, f i| ≤ ∑ i ∈ S, g i := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

set_option maxHeartbeats 2200000 in
lemma summed (S : Finset ℕ) (y U V W : ℕ → ℝ) (a l b h t : ℝ)
    (hp : 0 < h) (tp : 0 < t) (hl : 2 ≤ l) (hb : 0 < b) (hb' : b ≤ 1) (hbl : b*l ≤ 1)
    (small : 1000*h*l ≤ 1) (tiny : 1000*h ≤ t^2) (ht : 3*l*t ≤ 1) (ht' : 7*h ≤ t)
    (u0 : ∀ i ∈ S, 0 ≤ U i) (us : ∑ i ∈ S, U i = 1) (vs : ∑ i ∈ S, V i = 1)
    (moment : ∀ P : ℝ → ℝ, ∑ i ∈ S, P (y i)*V i = ∑ i ∈ S, P (y i-h)*U i)
    (est : ∀ i ∈ S,
      let G := y i*(U i-V i)
      0 ≤ G ∧ |y i*U i-c l b*(U i-V i)-j l b*G| ≤ 3*l* |y i| *G ∧
      |y i^2*U i-c l b*G| ≤ 2* |y i| *G ∧
      |U i+a*V i-(a+1)*W i-(α l+β l b*y i+γ l b*y i^2)*G| ≤ 2*l^4* |y i|^3*G) :
    α l*h+K l b*h^2-16*l^3*t*h^2 ≤ (a+1)*(1-∑ i ∈ S, W i) := by
  let G (i : ℕ) := y i*(U i-V i)
  let M (k : ℕ) := ∑ i ∈ S, (y i)^k*U i
  let R (k : ℕ) := ∑ i ∈ S, (y i)^k*G i
  let B (k : ℕ) := ∑ i ∈ S, |y i|^k*G i
  have g0 (i) (hi : i ∈ S) : 0 ≤ G i := (est i hi).1
  have lp : 0 < l := by linarith
  have r2 : 0 ≤ R 2 := sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (g0 i hi)
  have r4 : 0 ≤ R 4 := sum_nonneg fun i hi => mul_nonneg (by positivity) (g0 i hi)
  have gs : ∑ i ∈ S, G i = h := by
    have e := moment id
    simp only [id,sub_mul,sum_sub_distrib,← mul_sum,us] at e
    simp only [G,mul_sub,sum_sub_distrib,e,mul_one]
    ring
  have diff (k : ℕ) : R k = ∑ i ∈ S, (y i^(k+1)-(y i-h)^(k+1))*U i := by
    simp only [R,G,pow_succ,mul_sub,sub_mul,sum_sub_distrib,← mul_assoc]
    simpa only [mul_sub,sub_mul,sum_sub_distrib,← mul_assoc] using congrArg (fun z => (∑ i ∈ S, y i^k*y i*U i)-z) (moment fun z => z^k*z)
  have e1 : R 1 = h*(2*M 1-h) := by
    rw [diff]
    calc
      _ = ∑ i ∈ S, ((2*h)*(y i^1*U i)-h^2*U i) := sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_sub_distrib,← mul_sum,← mul_sum,us]; dsimp [M]; ring
  have e2 : R 2 = h*(3*M 2-3*h*M 1+h^2) := by
    rw [diff]
    calc
      _ = ∑ i ∈ S, ((3*h)*(y i^2*U i)-(3*h^2)*(y i^1*U i)+h^3*U i) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,us]; dsimp [M]; ring
  have b2 : R 2 ≤ h*(5*M 2+3*h^2) := by
    rw [e2]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have eq : 3*M 2-3*h*M 1+h^2 ≤ 5*M 2+3*h^2 := by
      have p := sum_le_sum (s:=S) fun i hi =>
        mul_le_mul_of_nonneg_right (moment2 (y i) h) (u0 i hi)
      simp only [add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,us] at p
      simpa only [M,pow_one,mul_assoc,mul_one] using p
    exact eq
  have b4 : R 4 ≤ 40*h*(M 4+h^4) := by
    rw [diff]
    have p := sum_le_sum (s:=S) fun i hi =>
      mul_le_mul_of_nonneg_right (moment4 (y i) h hp.le) (u0 i hi)
    apply p.trans
    simp only [mul_assoc,add_mul,sum_add_distrib,← mul_sum,us,M,mul_one,le_refl]
  obtain ⟨_,hc,_,_,_,_⟩ := bounds l b hl hb hb' hbl
  have yp (i) (hi : i ∈ S) : l*(y i^2*U i) ≤ (2+l^2*y i^2)*G i := by
    have p := (abs_le.mp (est i hi).2.2.1).2
    have q : 2*l* |y i| ≤ 1+l^2*y i^2 := by
      linarith only [sq_nonneg (1-l* |y i|), congrArg (fun z => l^2*z) (sq_abs (y i))]
    linarith only [mul_le_mul_of_nonneg_left p lp.le,
      mul_le_mul_of_nonneg_right hc (g0 i hi),mul_le_mul_of_nonneg_right q (g0 i hi)]
  have c2 : l*M 2 ≤ 2*h+l^2*R 2 := by
    have p := sum_le_sum yp
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,gs] at p
    exact p
  have c4 : l*M 4 ≤ 2*R 2+l^2*R 4 := by
    have p (i) (hi : i ∈ S) : l*(y i^4*U i) ≤ 2*(y i^2*G i)+l^2*(y i^4*G i) := by
      linarith only [mul_le_mul_of_nonneg_left (yp i hi) (sq_nonneg (y i))]
    simpa only [sum_add_distrib,← mul_sum] using sum_le_sum p
  have y1 : 2*t*B 1 ≤ t^2*h+R 2 := by
    have p := sum_le_sum (s:=S) fun i hi =>
      mul_le_mul_of_nonneg_right (young t (y i)) (g0 i hi)
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,gs] at p
    simpa only [B,R,pow_one,mul_assoc] using p
  have y3 : 2*t*B 3 ≤ t^2*R 2+R 4 := by
    have p (i) (hi : i ∈ S) : 2*t*(|y i|^3*G i) ≤ t^2*(y i^2*G i)+y i^4*G i := by
      have z := mul_le_mul_of_nonneg_right (young t (y i)) (mul_nonneg (sq_nonneg |y i|) (g0 i hi))
      rw [show |y i|^3 = |y i| * |y i|^2 by ring, sq_abs] 
      rw [sq_abs] at z
      linarith only [z]
    simpa only [sum_add_distrib,← mul_sum] using sum_le_sum p
  obtain ⟨s1,s3⟩ := sizes h t l (M 2) (M 4) (R 2) (R 4) (B 1) (B 3) hp tp hl
    small tiny r2 r4 b2 b4 c2 c4 y1 y3
  apply scalar h t l b (M 1) (M 2) (R 1) (R 2) (B 1) (B 3) _ hp tp hl hb hb' hbl ht ht' s1 s3 e1 e2
  · have p := abs_total S (fun i => y i*U i-c l b*(U i-V i)-j l b*G i)
      (fun i => 3*l* |y i| *G i) (fun i hi => (est i hi).2.1)
    simpa only [M,B,pow_one,mul_assoc,sum_sub_distrib,← mul_sum,gs,us,vs,sub_self,mul_zero,sub_zero] using p
  · have p := abs_total S (fun i => y i^2*U i-c l b*G i)
      (fun i => 2* |y i| *G i) (fun i hi => (est i hi).2.2.1)
    simpa only [M,B,pow_one,mul_assoc,sum_sub_distrib,← mul_sum,gs] using p
  · have p := abs_total S (fun i => U i+a*V i-(a+1)*W i-(α l+β l b*y i+γ l b*y i^2)*G i)
      (fun i => 2*l^4* |y i|^3*G i) (fun i hi => (est i hi).2.2.2)
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,us,vs] at p
    have z : ∑ i ∈ S, (α l+β l b*y i+γ l b*y i^2)*G i = α l*h+β l b*R 1+γ l b*R 2 := by
      simp only [R,add_mul,mul_assoc,pow_one,sum_add_distrib,← mul_sum,gs]
    rw [z,show 1+a*1-(a+1)*(∑ i ∈ S, W i)-(α l*h+β l b*R 1+γ l b*R 2) =
        (a+1)*(1-∑ i ∈ S, W i)-α l*h-β l b*R 1-γ l b*R 2 by ring] at p
    simpa only [B,mul_assoc,← mul_sum] using p

lemma full_est (r l : ℕ) (a t : ℝ) (ha : 280 ≤ a) (hl : 2 ≤ (l:ℝ))
    (tp : 0 < t) (ht : 3*l*t ≤ 1) (hbl : 1/a*l ≤ 1) :
    let h := (a+1)/((r:ℝ)+1)
    let D (m : ℕ) := ∑ i ∈ range (m+1), ((m.choose i:ℝ)*a^i)^l
    1000*h*l ≤ 1 → 1000*h ≤ t^2 → 7*h ≤ t →
    α l*h + K l (1/a)*h^2 - 16*(l:ℝ)^3*t*h^2 ≤
      (a+1)*(1-D (r+1)/((a+1)^l*D r)) := by
  intro h D small tiny ht'
  have hl' : 2 ≤ l := by exact_mod_cast hl
  let n : ℝ := r+1
  let A := a+1
  have ha0 : 0 < a := by linarith
  have hp : 0 < n := by dsimp [n]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  let Y (i : ℕ) := A*(n-i)/n
  let Z (i : ℕ) := A*i/(a*n)
  let y (i : ℕ) := Y i - 1
  let W (i : ℕ) := (((r+1).choose i:ℝ)*a^i)^l / (A^l*D r)
  let U (i : ℕ) := W i * Y i ^ l
  let V (i : ℕ) := W i * Z i ^ l
  let S := range (r+1+1)
  have dp : 0 < D r := pos_sum r r l a ha0.le
  have w0 (i) : 0 ≤ W i := by dsimp [W]; positivity
  have y0 (i) (hi : i ∈ S) : 0 ≤ Y i := by
    have ii : i ≤ r+1 := Nat.le_of_lt_succ (mem_range.mp hi)
    have hi' : (i:ℝ) ≤ n := by dsimp [n]; exact_mod_cast ii
    dsimp [Y]; exact div_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hi')) hp.le
  have u (i : ℕ) (hi : i ≤ r+1) : U i = ((r.choose i:ℝ)*a^i)^l / D r := by
    have e : (r.choose i:ℝ)*n = ((r+1).choose i:ℝ)*(n-i) := by
      have e' := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq r i)
      push_cast [Nat.cast_sub hi] at e'
      exact e'
    have e' : ((r+1).choose i:ℝ)*a^i * Y i = (r.choose i:ℝ)*a^i * A := by
      dsimp [Y]
      field_simp
      linarith only [e]
    dsimp [U,W]
    rw [div_mul_eq_mul_div, ← mul_pow, e', mul_pow]
    field_simp
  have v (i : ℕ) : V (i+1) = ((r.choose i:ℝ)*a^i)^l / D r := by
    have e : n*(r.choose i:ℝ) = ((r+1).choose (i+1):ℝ)*((i:ℝ)+1) := by
      dsimp [n]; exact_mod_cast Nat.add_one_mul_choose_eq r i
    have e' : ((r+1).choose (i+1):ℝ)*a^(i+1) * Z (i+1) = (r.choose i:ℝ)*a^i * A := by
      dsimp [Z]
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      linarith only [e]
    dsimp [V,W]
    rw [div_mul_eq_mul_div, ← mul_pow, e', mul_pow]
    field_simp
  have ul : U (r+1) = 0 := by rw [u _ le_rfl]; simp [zero_pow (by omega : l ≠ 0)]
  have vf : V 0 = 0 := by simp [V,Z,zero_pow (by omega : l ≠ 0)]
  have us : ∑ i ∈ S, U i = 1 := by
    dsimp [S]
    rw [sum_range_succ, ul, add_zero]
    calc
      _ = ∑ i ∈ range (r+1), ((r.choose i:ℝ)*a^i)^l / D r :=
        sum_congr rfl fun i hi => u i (mem_range.mp hi).le
      _ = 1 := by rw [← sum_div]; exact div_self dp.ne'
  have moment (P : ℝ → ℝ) :
      ∑ i ∈ S, P (y i)*V i = ∑ i ∈ S, P (y i-h)*U i := by
    dsimp [S]
    rw [sum_range_succ' _ (r+1), vf, mul_zero, add_zero, sum_range_succ _ (r+1), ul, mul_zero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [u _ (mem_range.mp hi).le, v, show y (i+1) = y i-h by
      dsimp [y,Y,h,A,n]; push_cast; ring]
  have vs : ∑ i ∈ S, V i = 1 := by simpa [us] using moment (fun _ => 1)
  have ws : ∑ i ∈ S, W i = D (r+1)/(A^l*D r) := by dsimp [S,W]; rw [← sum_div]
  rw [← ws]

  have hb : 0 < 1/a := by positivity
  have hb' : 1/a ≤ 1 := (div_le_one ha0).mpr (by linarith)
  apply summed S y U V W a l (1/a) h t (by dsimp [h]; positivity) tp hl hb hb' hbl
    small tiny ht ht' (fun i hi => mul_nonneg (w0 i) (pow_nonneg (y0 i hi) _)) us vs moment
  intro i hi G
  have hz : Z i-1 = -(1/a)*(Y i-1) := by dsimp [Z,Y,A]; field_simp; ring
  have en : 1/(1/a) = a := by simp
  have point := approx (Y i) (Z i) (1/a) (y0 i hi) (by dsimp [Z]; positivity) hb hb' hz l hl hbl
  dsimp only at point
  rw [en, add_comm 1 a] at point
  obtain ⟨p0,p1,p2,p3⟩ := point
  have eg : G = W i*(y i*(Y i^l-Z i^l)) := by dsimp [G,U,V]; ring
  refine ⟨by rw [eg]; exact mul_nonneg (w0 i) p0, ?_, ?_, ?_⟩
  · rw [abs_le] at p1 ⊢
    have low := mul_le_mul_of_nonneg_left p1.1 (w0 i)
    have up := mul_le_mul_of_nonneg_left p1.2 (w0 i)
    dsimp [G,y,U,V]
    constructor <;> linarith only [low,up]
  · rw [abs_le] at p2 ⊢
    have low := mul_le_mul_of_nonneg_left p2.1 (w0 i)
    have up := mul_le_mul_of_nonneg_left p2.2 (w0 i)
    dsimp [G,y,U,V]
    constructor <;> linarith only [low,up]
  · rw [abs_le] at p3 ⊢
    have low := mul_le_mul_of_nonneg_left p3.1 (w0 i)
    have up := mul_le_mul_of_nonneg_left p3.2 (w0 i)
    dsimp [G,y,U,V]
    constructor <;> linarith only [low,up]

lemma lead (a l : ℝ) (ha : 280 ≤ a) (hl : 2 ≤ l) :
    (a+1)*l/50 ≤ (a+1)*K l (1/a)+(l-1)^3/(8*l) := by
  have ha0 : 0 < a := by linarith
  have hl0 : 0 < l := by linarith
  have e : (a+1)*K l (1/a)+(l-1)^3/(8*l) =
      (l-1)*((a+1)^2*l+(a+1)^2-7*(a+1)*l+5*(a+1)+7*l-5)/(24*l*a) := by
    unfold K β γ j c
    field_simp
    ring
  rw [e,le_div_iff₀ (by positivity)]
  have p : 97/100*(a+1)*a*l ≤ (a+1)^2*l+(a+1)^2-7*(a+1)*l+5*(a+1)+7*l-5 := by
    linarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ a*l),
      show 0 ≤ (a+1)^2 by positivity,ha0,hl0,show 0 ≤ a*l by positivity]
  linarith only [mul_le_mul_of_nonneg_left p (by linarith : 0 ≤ l-1),
    mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (a+1)*a*l),
    show 0 ≤ (a+1)*a*l^2 by positivity]

lemma pref (F n : ℝ) (l : ℕ) (hl : 2 ≤ (l:ℝ)) (hn : 0 < n)
    (hf : 0 ≤ F) (eq : 2*(l:ℝ)*n*(1-F) = l-1) :
    n^2*(1-F^l) ≤ α l*n-((l:ℝ)-1)^3/(8*l)+(l:ℝ)^3/n := by
  have lp : 0 < (l:ℝ) := by linarith
  have t : F ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(l:ℝ)*n by positivity)
    linarith only [eq,hl]
  have lo : 0 ≤ 1-F := by linarith
  have h : n* |F-1| ≤ 1 := by
    rw [abs_of_nonpos (by linarith : F-1 ≤ 0)]
    apply le_of_mul_le_mul_left _ lp
    linarith only [eq,hl]
  have e : n* |F^l-1| ≤ l := by
    rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hf t))]
    have hh := h
    rw [abs_of_nonpos (by linarith : F-1 ≤ 0)] at hh
    linarith only [mul_le_mul_of_nonneg_left hh lp.le, mul_le_mul_of_nonneg_left (bern F hf l) hn.le]
  have err : n^3* |T2 F l| ≤ (l:ℝ)^3 := by
    calc
      _ ≤ n^3*((l:ℝ)^2* |F-1|^2* |F^l-1|) := by gcongr; exact tail2 F hf l
      _ = (l:ℝ)^2*(n* |F-1|)^2*(n* |F^l-1|) := by ring
      _ ≤ (l:ℝ)^2*1^2*l := by gcongr
      _ = _ := by ring
  have e1 : n^2*(l:ℝ)*(l-1)/2*(F-1)^2 = ((l:ℝ)-1)^3/(8*l) := by
    rw [eq_div_iff (by positivity)]
    linarith only [congrArg (fun z => ((l:ℝ)-1)*z^2) eq]
  rw [← e1]
  unfold α
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add, mul_div_cancel₀ _ hn.ne']
  have e2 := mul_le_mul_of_nonneg_left (neg_le_abs (T2 F l)) (show 0 ≤ n^3 by positivity)
  unfold T2 at err e2
  linarith only [err,e2,congrArg (fun z => n^2*z) eq]

lemma small_h (A n l : ℝ) (ha : 280 ≤ A) (hl : 2 ≤ l)
    (hn : 128*A^4*l^4 ≤ n) :
    let h := A/n
    let t := 1/(1400*l^2)
    1000*h*l ≤ 1 ∧ 1000*h ≤ t^2 ∧ 7*h ≤ t ∧ 3*l*t ≤ 1 ∧ l^3/n ≤ A*l/200 := by
  intro h t
  have hA : 0 < A := by linarith
  have lp : 0 < l := by linarith
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h1 : 1960000000*A*l^4 ≤ n := by
    linarith only [hn,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha 3)
      (by positivity : 0 ≤ A*l^4),show 0 ≤ A*l^4 by positivity]
  have h2 : 9800*A*l^2 ≤ n := by
    linarith only [h1, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ l)
      (by decide : 2 ≤ 4)) hA.le,show 0 ≤ A*l^2 by positivity]
  have h3 : 200*l^2 ≤ A*n := by
    linarith only [h2,mul_le_mul_of_nonneg_right ha np.le,
      mul_le_mul_of_nonneg_right ha (sq_nonneg l),sq_nonneg l]
  dsimp [h,t]
  refine ⟨?_,?_,?_,?_,?_⟩
  · field_simp
    linarith only [h2,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ A*l),show 0 ≤ A*l by positivity]
  · field_simp
    linarith only [h1]
  · field_simp
    linarith only [h2]
  · field_simp
    linarith only [hl]
  · field_simp
    linarith only [h3]

lemma finish (a F R n : ℝ) (l : ℕ) (ha : 280 ≤ a) (hl : 2 ≤ (l:ℝ)) (hn : 0 < n)
    (hf : 0 ≤ F) (eq : 2*(l:ℝ)*n*(1-F) = l-1)
    (tiny : (l:ℝ)^3/n ≤ (a+1)*l/200)
    (den : α l*((a+1)/n) + K l (1/a)*((a+1)/n)^2 -
      16*(l:ℝ)^3*(1/(1400*(l:ℝ)^2))*((a+1)/n)^2 ≤ (a+1)*(1-R)) :
    R < F^l := by
  have lp : 0 < (l:ℝ) := by linarith
  have ap : 0 < a+1 := by linarith
  have e : α l*n + (a+1)*K l (1/a) - (a+1)*l/80 ≤ n^2*(1-R) := by
    have en : (α l*((a+1)/n) + K l (1/a)*((a+1)/n)^2 -
        16*(l:ℝ)^3*(1/(1400*(l:ℝ)^2))*((a+1)/n)^2)*n^2 =
        (a+1)*(α l*n+(a+1)*K l (1/a)-(a+1)*l*(16/1400)) := by
      field_simp
    apply le_of_mul_le_mul_left _ ap
    linarith only [en,mul_le_mul_of_nonneg_right den (sq_nonneg n),show 0 ≤ (a+1)^2*l by positivity]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg n)
  linarith only [e,pref F n l hl hn hf eq,lead a l ha hl,tiny,show 0 < (a+1)*l by positivity]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem classify (a l : ℕ) (ha : 3 ≤ a) (hb : a ≤ 279) (hl : 2 ≤ l)
    (reg : 7 ≤ l ∨ 127 ≤ a) (hd : 2*l ∣ a+1)
    (hm : (l-1)^l ≡ ((a-1)*(l+1))^l [MOD a]) :
    False := by
  have tab : ((List.range 139).all fun i =>
      let k := i+2
      (List.range (280/(2*k))).all fun j =>
        let b := 2*k*(j+1)-1
        (!(decide (7 ≤ k ∨ 127 ≤ b))) || (k-1)^k % b != ((b-1)*(k+1))^k % b) = true := by
    decide +kernel
  have h := Nat.le_of_dvd (by omega : 0 < a+1) hd
  obtain ⟨t,ht⟩ := hd
  have ht0 : 1 ≤ t := by by_contra! hz; rw [show t = 0 by omega, mul_zero] at ht; omega
  have ht1 : t ≤ 280/(2*l) := by
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    omega
  have e : 2*l*(t-1+1)-1 = a := by rw [Nat.sub_add_cancel ht0]; omega
  have row := List.all_eq_true.mp tab (l-2) (List.mem_range.mpr (by omega))
  dsimp only at row
  rw [Nat.sub_add_cancel hl] at row
  have ok := List.all_eq_true.mp row (t-1) (List.mem_range.mpr (by omega))
  rw [e] at ok
  change (l-1)^l % a = ((a-1)*(l+1))^l % a at hm
  simp [reg, hm] at ok


open OMA.S_arxiv_2604_14639

set_option maxHeartbeats 1400000 in
theorem large (a l m r : ℕ) (ha : 280 ≤ a) (hl : 2 ≤ l)
    (hd : 2*l ∣ a+1) (h : 128*(a+1)^4*l^4 ≤ r+1)
    (exact_c : 2*l*((a+1)*(r+1))+(a+1) = l*(a+1)+2*l*(a*(m-r)))
    (tie : x m l a r = x m l a (r+1)) : False := by
  have hm' : 2*r+1 ≤ m := by
    by_contra! hc
    have e : a*(m-r) ≤ a*r := Nat.mul_le_mul_left a (by omega)
    have u := Nat.mul_le_mul_left (2*l) e
    nlinarith only [exact_c,u,show 0 ≤ 2*l*r by positivity,hl,ha,
      show 0 ≤ l*a by positivity]
  have ll := Nat.le_of_dvd (by omega : 0 < a+1) hd
  have hmr : r ≤ m := by omega
  let A : ℝ := a+1
  let n : ℝ := r+1
  let D (k : ℕ) := ∑ i ∈ range (k+1), ((k.choose i:ℝ)*(a:ℝ)^i)^l
  let N (k : ℕ) := ∑ i ∈ range (k+1), ((m.choose i:ℝ)*(a:ℝ)^i)^l
  let B := (a:ℝ)*((m:ℝ)-r)/n
  let F := B/A
  let R := D (r+1)/(A^l*D r)
  have ha3 : (3:ℝ) ≤ a := by exact_mod_cast (by omega : 3 ≤ a)
  have ha4 : 4 ≤ A := by dsimp [A]; linarith
  have hn0 : 0 < n := by dsimp [n]; positivity
  have hA : 0 < A := by linarith
  have hf : 0 ≤ F := by
    have : (0:ℝ) ≤ m-r := sub_nonneg.mpr (by exact_mod_cast hmr)
    dsimp [F,B]; positivity
  have eq : A*n*(1-F) = A*n-a*((m:ℝ)-r) := by dsimp [F,B]; field_simp
  have dp (k : ℕ) : 0 < D k := pos_sum k k l a (by positivity)
  have np : 0 < N r := pos_sum m r l a (by positivity)
  change N r / D r = N (r+1) / D (r+1) at tie
  have link : A^l * R = N (r+1)/N r := by
    have e := (div_eq_div_iff (dp r).ne' (dp (r+1)).ne').mp tie
    have dr := dp r
    dsimp [R]
    rw [← mul_div_assoc, div_eq_div_iff (by positivity) np.ne']
    linarith only [congrArg (fun x : ℝ => A^l*x) e]
  have num : 1 ≤ n*(A^l*R-(A*F)^l) ∧ n*(A^l*R-(A*F)^l) ≤ 4*l := by
    rw [link, show A*F=B by dsimp [F]; field_simp]
    exact numerator m r l a ha3 (by omega) hm'

  have cc : 2*(l:ℝ)*(A*n)+A = l*A+2*l*(a*((m:ℝ)-r)) := by
    dsimp [A,n]; rw [← Nat.cast_sub hmr]; exact_mod_cast exact_c
  have feq : 2*(l:ℝ)*n*(1-F) = l-1 := by
    apply mul_left_cancel₀ hA.ne'
    linarith only [cc,congrArg (fun z => (l:ℝ)*z) eq]
  have hn : 128*A^4*(l:ℝ)^4 ≤ n := by dsimp [A,n]; exact_mod_cast h
  have ha' : (280:ℝ) ≤ a := by exact_mod_cast ha
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hbl : 1/(a:ℝ)*l ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),one_mul,one_mul]
    exact_mod_cast (by omega : l ≤ a)
  obtain ⟨small,tiny,ht',ht,loss⟩ := small_h A n l (by dsimp [A]; linarith only [ha']) hl' hn
  have den := full_est r l a (1/(1400*(l:ℝ)^2)) ha' hl' (by positivity) ht hbl small tiny ht'
  have sign := finish a F R n l ha' hl' hn0 hf feq loss den
  have fs : A^l*R < (A*F)^l := by rw [mul_pow]; exact mul_lt_mul_of_pos_left sign (pow_pos hA _)
  linarith only [num.1,mul_lt_mul_of_pos_left fs hn0]

end Center

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2.H4 := by
  intro a l r m ha _ hl reg hd hm h _ cc _ _ tie
  by_cases hb : 280 ≤ a
  · exact Center.large a l m r hb hl hd h cc tie
  exact Center.classify a l ha (by omega) hl reg hd hm
