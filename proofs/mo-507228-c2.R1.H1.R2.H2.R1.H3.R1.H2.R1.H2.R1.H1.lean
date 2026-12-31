import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Scott Patterson with OpenAI Codex. Adapted from sun-consecutive-lcm at 5cb1ddc.

-- DivisorNets
section
namespace SunNets

def Cover (X V W D : ℕ) : Prop :=
  ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ W*q →
    ∃ d : ℕ, 0 < d ∧ d ∣ D ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)

variable {X V W D : ℕ}

theorem one (X : ℕ) : Cover X 1 (X+1) 1 := by
  intro n q hq lo hi
  exact ⟨1, Nat.zero_lt_one, dvd_refl _, lo, by simpa using hi⟩

theorem stretch {u v : ℕ} (hx : 0 < X) (hu : 0 < u) (hv : 0 < v)
    (net : Cover X V W D) (join : X*(V*u) ≤ W*v) :
    Cover X (V*v) (W*u) (D*(u*v)) := by
  intro n q hq lo hi
  by_cases small : X*n ≤ W*(v*q)
  · rw [Nat.mul_assoc] at lo
    obtain ⟨d, hd, hdv, hlo, hhi⟩ := net n (v*q) (Nat.mul_pos hv hq) lo small
    refine ⟨d*v, Nat.mul_pos hd hv, Nat.mul_dvd_mul hdv (Nat.dvd_mul_left _ _), ?_, ?_⟩
    · rw [Nat.mul_assoc]; exact hlo
    · rw [Nat.mul_assoc d v q]; exact hhi
  · have lower : V*(u*q) ≤ n := by
      apply Nat.le_of_mul_le_mul_left _ hx
      calc
        X*(V*(u*q)) = X*(V*u)*q := by ac_rfl
        _ ≤ W*v*q := Nat.mul_le_mul_right q join
        _ = W*(v*q) := by ac_rfl
        _ ≤ X*n := by omega
    rw [Nat.mul_assoc W] at hi
    obtain ⟨d, hd, hdv, hlo, hhi⟩ := net n (u*q) (Nat.mul_pos hu hq) lower hi
    refine ⟨d*u, Nat.mul_pos hd hu, Nat.mul_dvd_mul hdv (Nat.dvd_mul_right _ _), ?_, ?_⟩
    · rw [Nat.mul_assoc]; exact hlo
    · rw [Nat.mul_assoc d u q]; exact hhi

def Chain (X : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Prop
  | [], U, V => U = 1 ∧ V = 1
  | (u,v)::ps, U, V =>
      ∃ a b, Chain X ps a b ∧ 0 < v ∧ v ≤ u ∧ X*(b*u) ≤ ((X+1)*a)*v ∧
        U = a*u ∧ V = b*v

theorem pairs {ps : List (ℕ × ℕ)} {U : ℕ} (hx : 0 < X) (c : Chain X ps U V) :
    Cover X V ((X+1)*U) (U*V) := by
  induction ps generalizing U V with
  | nil =>
    obtain ⟨rfl,rfl⟩ := c
    simpa using one X
  | cons d ps ih =>
    obtain ⟨u,v⟩ := d
    obtain ⟨a,b,cert,hv,hvu,join,rfl,rfl⟩ := c
    have h := stretch hx (Nat.lt_of_lt_of_le hv hvu) hv (ih cert) join
    rw [show (a*b)*(u*v) = a*u*(b*v) by ac_rfl, Nat.mul_assoc (X+1)] at h
    exact h

theorem factor {p : ℕ} (hx : 0 < X) (net : Cover X V W D)
    (hp : 0 < p) (join : X*(V*p) ≤ W) :
    Cover X V (W*p) (D*p) := by
  simpa only [Nat.mul_one] using
    stretch hx hp Nat.zero_lt_one net (by simpa only [Nat.mul_one] using join)

theorem powers (hx : 0 < X) (net : Cover X V W D) (join : X*(V*2) ≤ W)
    (t : ℕ) : Cover X V (W*2^t) (D*2^t) := by
  induction t with
  | zero => simpa using net
  | succ t ih =>
    have h1 : W ≤ W*2^t := Nat.le_mul_of_pos_right W (Nat.pow_pos (by decide))
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact factor hx ih (by decide) (join.trans h1)

theorem extend {m : ℕ} (hx : 0 < X) (net : Cover X V W D) (hm : 0 < m)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ m → X*(V*p) ≤ W) :
    Cover X V (W*m) (D*m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases eq : m = 1
    · simpa [eq] using net
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd eq
    have cap := smooth p hp dvd
    obtain ⟨r,rfl⟩ := dvd
    have hr : 0 < r := Nat.pos_of_ne_zero (by intro z; rw [z,Nat.mul_zero] at hm; omega)
    have lt : r < p*r := by
      simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hr
    have small := ih r lt hr (fun g hg hd => smooth g hg (hd.trans (Nat.dvd_mul_left _ _)))
    have wide : W ≤ W*r := Nat.le_mul_of_pos_right _ hr
    have h := factor hx small hp.pos (cap.trans wide)
    rw [show W*(p*r) = W*r*p by ac_rfl, show D*(p*r) = D*r*p by ac_rfl]
    exact h

theorem ratio {ps : List (ℕ × ℕ)} {U m t : ℕ}
    (hx : 0 < X) (chain : Chain X ps U V) (wide : X*(V*2) ≤ (X+1)*U)
    (hm : 0 < m) (smooth : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) :
    Cover X V ((X+1)*U*2^t*m) (U*V*2^t*m) := by
  apply extend hx (powers hx (pairs hx chain) wide t) hm
  intro p hp hd
  have v : X*V ≤ (X+1)*U := (Nat.mul_le_mul_left X
    (Nat.le_mul_of_pos_right V (by decide : 0 < 2))).trans wide
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul v (smooth p hp hd)

theorem addPoint {d : ℕ} (net : Cover X V W D) (hx : 0 < X)
    (hd : 0 < d) (dvd : d ∣ D) (join : X*d ≤ W) :
    Cover X V ((X+1)*d) D := by
  intro n q hq lo hi
  by_cases ok : X*n ≤ W*q
  · exact net _ _ hq lo ok
  refine ⟨d,hd,dvd,?_,by rwa [← Nat.mul_assoc]⟩
  apply Nat.le_of_mul_le_mul_left _ hx
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right q join).trans (by omega)

theorem start {d : ℕ} (X : ℕ) (hd : 0 < d) (dvd : d ∣ D) (low : d ≤ V) :
    Cover X V ((X+1)*d) D := by
  intro n q hq lo hi
  exact ⟨d,hd,dvd,(Nat.mul_le_mul_right q low).trans lo,by rwa [← Nat.mul_assoc]⟩

theorem cyclic {m t : ℕ} (hx : 0 < X) (net : Cover X V W D)
    (join : X*(V*2) ≤ W) (hm : 0 < m)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) :
    Cover X V (W*2^t*m) (D*2^t*m) := by
  apply extend hx (powers hx net join t) hm
  intro p hp hd
  have v : X*V ≤ W := (Nat.mul_le_mul_left X
    (Nat.le_mul_of_pos_right V (by decide : 0 < 2))).trans join
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul v (smooth p hp hd)

theorem reciprocal {n q : ℕ} (net : Cover X V W D)
    (hx : 0 < X) (hD : 0 < D) (hn : 0 < n)
    (lo : (X+1)*D*q ≤ W*n) (hi : V*(X*n) ≤ (X+1)*D*q) :
    ∃ a : ℕ, 0 < a ∧ a ∣ D ∧ a*q ≤ n ∧ X*n ≤ (X+1)*(a*q) := by
  have top : X*((X+1)*D*q) ≤ W*(X*n) := by
    rw [show W*(X*n) = X*(W*n) by ac_rfl]
    exact Nat.mul_le_mul_left _ lo
  obtain ⟨d,hd,dvd,h₁,h₂⟩ := net _ _ (Nat.mul_pos hx hn) hi top
  obtain ⟨a,rfl⟩ := dvd
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at hD; omega)
  refine ⟨a,ha,Nat.dvd_mul_left _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hx (Nat.mul_pos (Nat.succ_pos X) hd))
    exact (show X*((X+1)*d)*(a*q) = X*((X+1)*(d*a)*q) by ac_rfl).le.trans
      (h₂.trans (show (X+1)*(d*(X*n)) = X*((X+1)*d)*n by ac_rfl).le)
  · apply Nat.le_of_mul_le_mul_left _ hd
    exact h₁.trans (show (X+1)*(d*a)*q = d*((X+1)*(a*q)) by ac_rfl).le

end SunNets
end

-- SunDescent
section
namespace SunDescent
open SunNets

theorem approximate {X V W D : ℕ} {z : ℚ} (net : Cover X V W D)
    (lo : (V : ℚ) ≤ z) (hi : (X : ℚ)*z ≤ W) :
    ∃ d : ℕ, 0 < d ∧ d ∣ D ∧ (d : ℚ) ≤ z ∧ (X : ℚ)*(z-d) ≤ z := by
  have hz : 0 ≤ z := le_trans (Nat.cast_nonneg V) lo
  let n := z.num.toNat
  let q := z.den
  have hq : 0 < q := z.den_pos
  have hqr : 0 < (q : ℚ) := by exact_mod_cast hq
  have h : (n : ℚ)/(q : ℚ) = z := by
    have he : (n : ℤ) = z.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hz)
    rw [← Int.cast_natCast, he]
    exact Rat.num_div_den z
  rw [← h] at lo hi ⊢
  rw [le_div_iff₀ hqr] at lo
  rw [← mul_div_assoc, div_le_iff₀ hqr] at hi
  obtain ⟨d,hd,dvd,low,high⟩ := net n q hq (by exact_mod_cast lo) (by exact_mod_cast hi)
  have dl : (d : ℚ) ≤ (n : ℚ)/q := (le_div_iff₀ hqr).2 (by exact_mod_cast low)
  have du : (X : ℚ)*((n : ℚ)/q) ≤ ((X : ℚ)+1)*d := by
    rw [← mul_div_assoc, div_le_iff₀ hqr, mul_assoc ((X : ℚ)+1)]
    exact_mod_cast high
  exact ⟨d,hd,dvd,dl,by linarith⟩

theorem solve {p q c R B ρ V : ℚ} (order : p < q)
    (lo : (q-p)*V ≤ B-p*R-(c-p)*ρ)
    (hi : (q-p)*V ≤ q*R-B-(q-c)*ρ) :
    ∃ u v : ℚ, V ≤ u ∧ V ≤ v ∧ u + v = R-ρ ∧ p*u + q*v = B-c*ρ := by
  have gap : 0 < q-p := sub_pos.mpr order
  let v := (B-p*R-(c-p)*ρ)/(q-p)
  have hv : (q-p)*v = B-p*R-(c-p)*ρ := by
    unfold v
    rw [mul_div_cancel₀ _ gap.ne']
  refine ⟨R-ρ-v,v,?_,?_,by ring,by linarith⟩
  · apply le_of_mul_le_mul_left _ gap
    linarith
  · apply le_of_mul_le_mul_left _ gap
    linarith

theorem step {X V W₁ W₂ D₁ D₂ R Z : ℕ} {p q c B A f ρ L : ℚ}
    (hx : 0 < X) (ha : 0 ≤ A) (hf : 2 ≤ f)
    (rle : (R : ℚ) ≤ A) (base : 2 ≤ ρ)
    (target : (X : ℚ)*ρ = (f-1)*A)
    (floorlo : (Z : ℚ)*X ≤ f*A) (floorhi : f*A < ((Z : ℚ)+1)*X)
    (order : p < q) (lp : |p-c| ≤ L) (lq : |q-c| ≤ L)
    (lo : (q-p)*(V : ℚ) ≤ B-p*R-(c-p)*ρ)
    (hi : (q-p)*(V : ℚ) ≤ q*R-B-(q-c)*ρ)
    (left : Cover X V W₁ D₁) (right : Cover X V W₂ D₂)
    (wide₁ : (X : ℚ)*A ≤ W₁) (wide₂ : (X : ℚ)*A ≤ W₂) :
    ∃ x y r : ℕ, 0 < x ∧ x ∣ D₁ ∧ 0 < y ∧ y ∣ D₂ ∧
      R + 2 = x + y + r ∧ Z ≤ 2*r ∧ r ≤ Z ∧
      f * |(B-p*((x : ℚ)-1)-q*((y : ℚ)-1))-c*r| ≤ L*(r : ℚ) := by
  have xpos : 0 < (X : ℚ) := by exact_mod_cast hx
  have vpos : 0 ≤ (V : ℚ) := Nat.cast_nonneg _
  obtain ⟨u,v,hu,hv,mass,moment⟩ := solve order lo hi
  obtain ⟨x,px,dx,sx,ex⟩ := approximate (z := 1+u) left (by linarith)
    ((mul_le_mul_of_nonneg_left (by linarith : 1+u ≤ A) xpos.le).trans wide₁)
  obtain ⟨y,py,dy,sy,ey⟩ := approximate (z := 1+v) right (by linarith)
    ((mul_le_mul_of_nonneg_left (by linarith : 1+v ≤ A) xpos.le).trans wide₂)
  let a : ℚ := 1+u-x
  let b : ℚ := 1+v-y
  have pa : 0 ≤ a := sub_nonneg.mpr sx
  have pb : 0 ≤ b := sub_nonneg.mpr sy
  have err : (X : ℚ)*(a+b) ≤ A := by unfold a b; linarith
  have sub : x+y ≤ R+2 := by
    have h : (x : ℚ)+y ≤ (R : ℚ)+2 := by linarith
    exact_mod_cast h
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le sub
  have hrq : (R : ℚ)+2 = (x : ℚ)+y+r := by exact_mod_cast hr
  have re : (r : ℚ) = ρ+a+b := by unfold a b; linarith
  have reX : (X : ℚ)*r = (f-1)*A + (X : ℚ)*(a+b) := by
    rw [re,← target]; ring
  have size : f*(a+b) ≤ (r : ℚ) := by
    have aux := mul_le_mul_of_nonneg_left err (by linarith : 0 ≤ f-1)
    apply le_of_mul_le_mul_left _ xpos
    linarith
  refine ⟨x,y,r,px,dx,py,dy,hr,?_,?_,?_⟩
  · have lower : (Z : ℚ) ≤ 2*r := by
      apply le_of_mul_le_mul_left _ xpos
      have h1 := mul_nonneg (by linarith : 0 ≤ f-2) ha
      have h2 := mul_nonneg xpos.le (add_nonneg pa pb)
      linarith
    exact_mod_cast lower
  · have upper : (r : ℚ) < (Z : ℚ)+1 := by
      apply lt_of_mul_lt_mul_left _ xpos.le
      linarith
    have : r < Z+1 := by exact_mod_cast upper
    omega
  · have iden : (B-p*((x : ℚ)-1)-q*((y : ℚ)-1))-c*r =
        (p-c)*a+(q-c)*b := by
      rw [re]; unfold a b; linarith
    rw [iden]
    have bound : |(p-c)*a+(q-c)*b| ≤ L*(a+b) := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg pa, abs_of_nonneg pb, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right lp pa) (mul_le_mul_of_nonneg_right lq pb)
    calc
      _ ≤ f*(L*(a+b)) := mul_le_mul_of_nonneg_left bound (by linarith)
      _ = L*(f*(a+b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left size ((abs_nonneg _).trans lp)

end SunDescent
end

-- SunDigits
section
namespace SunDigits

abbrev Digit := ℕ × ℕ

def width : List Digit → ℕ
  | [] => 1
  | (b, _) :: ds => b * width ds

def Ready (k G z j : ℕ) : ℕ → List Digit → Prop
  | P, [] => 2 ≤ z ∧ z < k ∧ j + 1 ≤ k ∧
      ∀ a : ℕ, 0 < a → a ≤ z → a * P ∣ G
  | P, (b, i) :: ds => 2 ≤ b ∧ i + 1 ≤ k ∧
      (∀ a : ℕ, 0 < a → a < 2*b → a * P ∣ G) ∧
      Ready k G z j (b*P) ds

def Place (G P b i e v : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ∣ G ∧ y ∣ G ∧
    x + y = (b+1)*P + e ∧ i*x + (i+1)*y = (i*b+(i+1))*P + v

def Reach (G z j : ℕ) : ℕ → List Digit → ℕ → ℕ → Prop
  | P, [], R, V => Place G P z j R V
  | P, (b, i) :: ds, R, V =>
      ∃ a v r w : ℕ, Place G P b i a v ∧ Reach G z j (b*P) ds r w ∧
        R = a + r ∧ V = v + w

private theorem place {G P b e u : ℕ} (i : ℕ) (hP : 0 < P)
    (hu : u < b) (h₁ : (b-u)*P ∣ G) (h₂ : (1+u+e)*P ∣ G) :
    Place G P b i (e*P) (((i+1)*e+u)*P) := by
  refine ⟨(b-u)*P, (1+u+e)*P, Nat.mul_pos (by omega) hP, Nat.mul_pos (by omega) hP,
    h₁, h₂, ?_, ?_⟩
  · conv => rhs; rw [show b = (b-u)+u by omega]
    ring
  · conv => rhs; rw [show b = (b-u)+u by omega]
    ring

private theorem last_lt {G k z j P : ℕ} {ds : List Digit}
    (h : Ready k G z j P ds) : z < k := by
  induction ds generalizing P with
  | nil => exact h.2.1
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    exact ih (P := b*P) h.2.2.2

theorem window {k G z j P R : ℕ} {ds : List Digit} (hP : 0 < P)
    (h : Ready k G z j P ds) (hr : R < width ds) :
    ∃ Y : ℕ, Y ≤ k*R ∧ ∀ u : ℕ, u < width ds * z →
      Reach G z j P ds (R*P) ((Y+u)*P) := by
  induction ds generalizing P R with
  | nil =>
    simp only [width, Nat.one_mul] at hr ⊢
    obtain rfl : R = 0 := by omega
    obtain ⟨_, _, _, hdiv⟩ := h
    refine ⟨0, Nat.zero_le _, ?_⟩
    intro u hu
    simpa only [Reach, Nat.mul_zero, Nat.zero_add, Nat.add_zero] using
      place (G := G) (P := P) (e := 0) j hP hu
        (hdiv _ (by omega) (by omega)) (hdiv _ (by omega) (by omega))
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    obtain ⟨hb, hi, hdiv, htail⟩ := h
    have bp : 0 < b := by omega
    simp only [width] at hr ⊢
    have hr' : R / b < width ds := (Nat.div_lt_iff_lt_mul bp).2 (by
      rw [Nat.mul_comm]; exact hr)
    obtain ⟨Y, hy, fill⟩ := ih (Nat.mul_pos bp hP) htail hr'
    refine ⟨(i+1)*(R%b)+b*Y, ?_, ?_⟩
    · calc
        _ ≤ k*(R%b)+b*(k*(R/b)) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_left _ hy)
        _ = k * (R%b + b*(R/b)) := by ring
        _ = k * R := by rw [Nat.mod_add_div]
    intro u hu
    have hu' : u / b < width ds * z := (Nat.div_lt_iff_lt_mul bp).2 (by
      rw [Nat.mul_comm _ b, ← Nat.mul_assoc]; exact hu)
    have eur := Nat.mod_lt R bp
    have eu := Nat.mod_lt u bp
    have top := place (G := G) (P := P) (e := R % b) i hP eu
      (hdiv _ (by omega) (by omega)) (hdiv _ (by omega) (by omega))
    refine ⟨_, _, _, _, top, fill _ hu', ?_, ?_⟩
    · calc
        R*P = (R%b + b*(R/b))*P := by rw [Nat.mod_add_div]
        _ = _ := by ring
    · calc
        _ = ((i+1)*(R%b)+b*Y+(u%b+b*(u/b)))*P := by rw [Nat.mod_add_div]
        _ = _ := by ring

theorem interval {k G z j R V : ℕ} {ds : List Digit}
    (h : Ready k G z j 1 ds) (hr : R < width ds)
    (lo : k*R ≤ V) (hi : V < width ds * z) :
    Reach G z j 1 ds R V := by
  obtain ⟨Y, hy, fill⟩ := window (by decide : 0 < 1) h hr
  have good := fill (V-Y) (by omega)
  rw [Nat.mul_one, Nat.mul_one, Nat.add_sub_of_le (hy.trans lo)] at good
  exact good

theorem correction {k G z j R B T : ℕ} {ds : List Digit}
    (h : Ready k G z j 1 ds) (ht : T = width ds * z)
    (stop : 2*k*R + 2 ≤ T) (moment : B ≤ k*R) :
    Reach G z j 1 ds R (T/2+B) := by
  rw [Nat.mul_assoc] at stop
  apply interval h
  · by_contra hn
    have lower := Nat.mul_le_mul (Nat.le_of_not_lt hn) (Nat.le_of_lt (last_lt h))
    rw [Nat.mul_comm R k] at lower
    omega
  · omega
  · omega

end SunDigits
end

-- SunSchedule
section
namespace SunSchedule

open SunNets SunDigits

set_option maxHeartbeats 1200000 in
structure Region where
  cap : ℕ
  center : ℚ
  radius : ℚ

set_option maxHeartbeats 1200000 in
structure Pair where
  p : ℕ
  q : ℕ
  X : ℕ
  V : ℕ
  W₁ : ℕ
  W₂ : ℕ
  D₁ : ℕ
  D₂ : ℕ
  f : ℚ
  ρ : ℚ
  L : ℚ
  dest : Region

set_option maxHeartbeats 1200000 in
def Inside (a : Region) (R : ℕ) (B : ℤ) : Prop :=
  a.cap ≤ 2*R ∧ R ≤ a.cap ∧ |(B : ℚ)-a.center*R| ≤ a.radius*R

set_option maxHeartbeats 1200000 in
structure Legal (a : Region) (m : Pair) : Prop where
  xpos : 0 < m.X
  shrink : 2 ≤ m.f
  reserve : 2 ≤ m.ρ
  goal : (m.X : ℚ)*m.ρ = (m.f-1)*a.cap
  capLow : (m.dest.cap : ℚ)*m.X ≤ m.f*a.cap
  capHigh : m.f*a.cap < ((m.dest.cap : ℚ)+1)*m.X
  order : m.p < m.q
  distLow : |(m.p : ℚ)-m.dest.center| ≤ m.L
  distHigh : |(m.q : ℚ)-m.dest.center| ≤ m.L
  fits : m.L ≤ m.f*m.dest.radius
  gapLow : 0 ≤ a.center-a.radius-m.p
  gapHigh : 0 ≤ (m.q : ℚ)-a.center-a.radius
  shareLow : ((m.q : ℚ)-m.p)*m.V ≤
    (a.center-a.radius-m.p)*(a.cap/2:ℚ)-(m.dest.center-m.p)*m.ρ
  shareHigh : ((m.q : ℚ)-m.p)*m.V ≤
    ((m.q : ℚ)-a.center-a.radius)*(a.cap/2:ℚ)-((m.q : ℚ)-m.dest.center)*m.ρ
  netLow : Cover m.X m.V m.W₁ m.D₁
  netHigh : Cover m.X m.V m.W₂ m.D₂
  wideLow : (m.X : ℚ)*a.cap ≤ m.W₁
  wideHigh : (m.X : ℚ)*a.cap ≤ m.W₂

set_option maxHeartbeats 1200000 in
def remainder (B : ℤ) (m : Pair) (x y : ℕ) :=
  B - (m.p : ℤ)*((x : ℤ)-1) - (m.q : ℤ)*((y : ℤ)-1)

set_option maxHeartbeats 1200000 in
theorem advance {a : Region} {m : Pair} {R : ℕ} {B : ℤ}
    (h : Legal a m) (state : Inside a R B) :
    ∃ x y r : ℕ, 0 < x ∧ x ∣ m.D₁ ∧ 0 < y ∧ y ∣ m.D₂ ∧
       R+2=x+y+r ∧ Inside m.dest r (remainder B m x y) := by
  obtain ⟨hR,hA,moment⟩ := state
  have bound : (a.cap : ℚ) ≤ 2*(R : ℚ) := by exact_mod_cast hR
  have half : (a.cap : ℚ)/2 ≤ (R : ℚ) := by linarith
  obtain ⟨below,above⟩ := abs_le.mp moment
  have lo : ((m.q : ℚ)-m.p)*m.V ≤ (B : ℚ)-(m.p : ℚ)*R-(m.dest.center-m.p)*m.ρ := by
    have g := mul_le_mul_of_nonneg_left half h.gapLow
    linarith only [below,g,h.shareLow]
  have hi : ((m.q : ℚ)-m.p)*m.V ≤ (m.q : ℚ)*R-(B : ℚ)-((m.q : ℚ)-m.dest.center)*m.ρ := by
    have g := mul_le_mul_of_nonneg_left half h.gapHigh
    linarith only [above,g,h.shareHigh]
  obtain ⟨x,y,r,px,dx,py,dy,mass,lower,upper,err⟩ :=
    SunDescent.step (R := R) (Z := m.dest.cap) (A := a.cap) h.xpos (Nat.cast_nonneg _)
      h.shrink (by exact_mod_cast hA) h.reserve h.goal h.capLow h.capHigh
      (by exact_mod_cast h.order) h.distLow h.distHigh lo hi h.netLow h.netHigh
      h.wideLow h.wideHigh
  refine ⟨x,y,r,px,dx,py,dy,mass,lower,upper,?_⟩
  have fp : 0 < m.f := by linarith only [h.shrink]
  apply le_of_mul_le_mul_left _ fp
  unfold remainder
  push_cast
  refine err.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.fits (Nat.cast_nonneg _)

set_option maxHeartbeats 1200000 in
def Valid (k T : ℕ) : Region → List Pair → Prop
  | a, [] => 2*k*a.cap+2 ≤ T ∧ 0 ≤ a.center-a.radius ∧ a.center+a.radius ≤ k
  | a, m::ms => Legal a m ∧ Valid k T m.dest ms

set_option maxHeartbeats 1200000 in
def Realizes (G T z j : ℕ) (ds : List Digit) : List Pair → ℕ → ℤ → Prop
  | [], R, B => ∃ b : ℕ, B = (b : ℤ) ∧ Reach G z j 1 ds R (T/2+b)
  | m::ms, R, B => ∃ x y r : ℕ, 0 < x ∧ x ∣ m.D₁ ∧ 0 < y ∧ y ∣ m.D₂ ∧
      R+2=x+y+r ∧ Realizes G T z j ds ms r (remainder B m x y)

set_option maxHeartbeats 1200000 in
theorem realize {k G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B) :
    Realizes G T z j ds ms R B := by
  induction ms generalizing a R B with
  | nil =>
    obtain ⟨small,left,right⟩ := plan
    obtain ⟨_,cap,moment⟩ := initial
    obtain ⟨l,r⟩ := abs_le.mp moment
    have nonneg : (0 : ℚ) ≤ B := by
      linarith only [l,mul_nonneg left (Nat.cast_nonneg R)]
    have high : (B : ℚ) ≤ (k : ℚ)*R := by
      linarith only [r,mul_le_mul_of_nonneg_right right (Nat.cast_nonneg R)]
    have hb : 0 ≤ B := by exact_mod_cast nonneg
    have htop : B ≤ ((k*R : ℕ) : ℤ) := by
      have h' : B ≤ (k : ℤ)*(R : ℤ) := by exact_mod_cast high
      simpa using h'
    have enough : 2*k*R + 2 ≤ T :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left (2*k) cap) 2).trans small
    exact ⟨B.toNat,(Int.toNat_of_nonneg hb).symm,
      SunDigits.correction digits period enough (by omega)⟩
  | cons m ms ih =>
    obtain ⟨h,tail⟩ := plan
    obtain ⟨x,y,r,px,dx,py,dy,mass,next⟩ := advance h initial
    exact ⟨x,y,r,px,dx,py,dy,mass,ih tail next⟩

end SunSchedule
end

-- SunTotals
section
namespace SunTotals

open SunDigits SunSchedule

structure Slot where
  site : ℕ
  modulus : ℕ
  base : ℕ

abbrev Row := ℕ × ℕ

def mass : List Row → ℕ
  | [] => 0
  | (_,x)::xs => x + mass xs

def moment : List Row → ℕ
  | [] => 0
  | (i,x)::xs => i*x + moment xs

def base : List Slot → List Row
  | [] => []
  | s::ss => (s.site,s.base)::base ss

def Accepts : List Slot → List Row → Prop
  | [], [] => True
  | s::ss, (i,x)::xs =>
    i = s.site ∧ 0 < x ∧ x ∣ s.modulus ∧ Accepts ss xs
  | _,_ => False

def digitsAt (G z j : ℕ) : ℕ → List Digit → List Slot
  | P, [] => [⟨j,G,z*P⟩, ⟨j+1,G,P⟩]
  | P, (b,i)::ds => ⟨i,G,b*P⟩ :: ⟨i+1,G,P⟩ :: digitsAt G z j (b*P) ds

def layout (G z j : ℕ) (ds : List Digit) : List Pair → List Slot
  | [] => digitsAt G z j 1 ds
  | m::ms => ⟨m.p,m.D₁,1⟩ :: ⟨m.q,m.D₂,1⟩ :: layout G z j ds ms

theorem reserved {G z j P R V : ℕ} {ds : List Digit}
    (h : Reach G z j P ds R V) :
    let slots := digitsAt G z j P ds
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      moment xs = moment (base slots) + V := by
  induction ds generalizing P R V with
  | nil =>
    obtain ⟨x,y,px,py,dx,dy,a,b⟩ := h
    refine ⟨[(j,x), (j+1,y)], ⟨rfl,px,dx,rfl,py,dy,trivial⟩, ?_, ?_⟩
    · simp only [digitsAt,base,mass,Nat.add_zero]
      rw [a]
      ring
    · simp only [digitsAt,base,moment,Nat.add_zero]
      rw [b]
      ring
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    obtain ⟨a,v,r,w,⟨x,y,px,py,dx,dy,e,f⟩,tail,rfl,rfl⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := ih tail
    refine ⟨(i,x)::(i+1,y)::xs, ⟨rfl,px,dx,rfl,py,dy,fit⟩, ?_, ?_⟩
    · simp only [digitsAt,base,mass]
      rw [← Nat.add_assoc,e,me]
      ring
    · simp only [digitsAt,base,moment]
      rw [← Nat.add_assoc,f,mo]
      ring

theorem assemble {G T z j R : ℕ} {B : ℤ} {ds : List Digit} {ms : List Pair}
    (h : Realizes G T z j ds ms R B) :
    let slots := layout G z j ds ms
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      (moment xs : ℤ) = (moment (base slots) : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  induction ms generalizing R B with
  | nil =>
    obtain ⟨b,rfl,g⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := reserved g
    refine ⟨xs,fit,me,?_⟩
    rw [mo,layout]
    simp only [Nat.cast_add]
    ring
  | cons m ms ih =>
    obtain ⟨x,y,r,px,dx,py,dy,eqn,g⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := ih g
    refine ⟨(m.p,x)::(m.q,y)::xs,⟨rfl,px,dx,rfl,py,dy,fit⟩,?_,?_⟩
    · simp only [layout,base,mass]
      omega
    · simp only [layout,base,moment]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      rw [mo]
      unfold remainder
      ring

def atStart (s : ℕ) : List Row → ℕ
  | [] => 0
  | (i,x)::xs => (s+i)*x + atStart s xs

theorem split (s : ℕ) (xs : List Row) :
    atStart s xs = mass xs * s + moment xs := by
  induction xs with
  | nil => simp [atStart,mass,moment]
  | cons d xs ih =>
    obtain ⟨i,x⟩ := d
    simp only [atStart,mass,moment,ih]
    ring

theorem totals {k G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B) :
    let slots := layout G z j ds ms
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      (moment xs : ℤ) = (moment (base slots) : ℤ) + ((T/2 : ℕ) : ℤ) + B ∧
      ∀ s : ℕ, (atStart s xs : ℤ) =
        (atStart s (base slots) : ℤ) + R * (s : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  obtain ⟨xs,fit,me,mo⟩ := assemble (realize digits period plan initial)
  refine ⟨xs,fit,me,mo,?_⟩
  intro s
  rw [split,split,me]
  simp only [Nat.cast_add,Nat.cast_mul]
  rw [mo]
  ring

end SunTotals
end

-- SunLayout
section
namespace SunLayout
open SunTotals SunDigits SunSchedule

private theorem graph {rs : List Row} (nd : (rs.map Prod.fst).Nodup) :
    ∃ f : ℕ → ℕ, ∀ x ∈ rs, f x.1 = x.2 := by
  induction rs with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨g,hg⟩ := ih nd.2
    refine ⟨fun i => if i = x.1 then x.2 else g i, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · simp
    · have ne : y.1 ≠ x.1 := by
        intro e
        exact nd.1 (List.mem_map.mpr ⟨y,h,e⟩)
      simpa only [if_neg ne] using hg y h

private theorem transport {k : ℕ} {rs : List Row}
    (p : (rs.map Prod.fst).Perm (List.range k)) (f : ℕ → ℕ) :
    (∑ i : Fin k, f i.val) = ((rs.map Prod.fst).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range, ← List.toFinset_range, List.sum_toFinset f List.nodup_range]
  exact (p.map f).sum_eq.symm

private theorem recover {rs : List Row} {f : ℕ → ℕ}
    (hg : ∀ x ∈ rs, f x.1 = x.2) :
    ((rs.map Prod.fst).map f).sum = mass rs ∧
    ((rs.map Prod.fst).map (fun i => f i * i)).sum = moment rs := by
  induction rs with
  | nil => simp [mass,moment]
  | cons x xs ih =>
    obtain ⟨i,y⟩ := x
    obtain ⟨a,b⟩ := ih (fun t ht => hg t (List.mem_cons_of_mem _ ht))
    have eq : f i = y := hg (i,y) (by simp)
    simp only [List.map_cons,List.sum_cons,eq,a,b,mass,moment,Nat.mul_comm y i,and_self]

theorem vector {k : ℕ} {rs : List Row}
    (p : (rs.map Prod.fst).Perm (List.range k)) :
    ∃ a : Fin k → ℕ, (∀ i, (i.val, a i) ∈ rs) ∧
      (∀ i x, (Fin.val i, x) ∈ rs → a i = x) ∧
      (∑ i, a i) = mass rs ∧ (∑ i, a i * i.val) = moment rs := by
  obtain ⟨f,hf⟩ := graph (p.nodup_iff.mpr List.nodup_range)
  obtain ⟨m,b⟩ := recover hf
  refine ⟨fun i => f i.val,?_,fun i x hx => hf (i.val,x) hx,
    (transport p f).trans m,(transport p (fun i => f i*i)).trans b⟩
  intro i
  have mem := p.mem_iff.mpr (List.mem_range.mpr i.isLt)
  obtain ⟨⟨u,x⟩,h,e⟩ := List.mem_map.mp mem
  change u = i.val at e
  subst u
  have q : f i.val = x := hf (i.val,x) h
  simpa only [q] using h

private theorem validSites {ss : List Slot} {rs : List Row} (h : Accepts ss rs) :
    rs.map Prod.fst = ss.map Slot.site ∧
    ∀ row ∈ rs, ∃ s ∈ ss, row.1 = s.site ∧ 0 < row.2 ∧ row.2 ∣ s.modulus := by
  induction ss generalizing rs with
  | nil =>
    cases rs with
    | nil => simp
    | cons => contradiction
  | cons s ss ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨i,x⟩ := r
      obtain ⟨e,px,dx,h'⟩ := h
      obtain ⟨left,right⟩ := ih h'
      refine ⟨by simp only [List.map_cons,e,left],?_⟩
      intro row hr
      rcases List.mem_cons.mp hr with rfl | hm
      · exact ⟨s,List.mem_cons_self,e,px,dx⟩
      · obtain ⟨t,ht,g⟩ := right row hm
        exact ⟨t,List.mem_cons_of_mem _ ht,g⟩

private theorem add (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧
    moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons x xs ih =>
    obtain ⟨i,t⟩ := x
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

theorem fill {k G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (fixed : List Row)
    (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (layout G z j ds ms).map Slot.site).Perm
      (List.range k)) :
    let ss := layout G z j ds ms
    ∃ c : Fin k → ℕ,
      (∀ i x, (Fin.val i,x) ∈ fixed → c i = x) ∧
      (∀ i, (i.val,c i) ∈ fixed ∨
        ∃ s ∈ ss, i.val = s.site ∧ 0 < c i ∧ c i ∣ s.modulus) ∧
      (∑ i, c i) = mass fixed + mass (base ss) + R ∧
      ((∑ i, c i * i.val : ℕ) : ℤ) =
        (moment fixed : ℤ) + (moment (base ss) : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  obtain ⟨xs,fit,me,mo,_⟩ := totals digits period plan initial
  obtain ⟨sites,spec⟩ := validSites fit
  have p : ((fixed ++ xs).map Prod.fst).Perm (List.range k) := by
    rw [List.map_append,sites]
    exact perm
  obtain ⟨c,m,e,a₀,b₀⟩ := vector p
  refine ⟨c,fun i x hx => e i x (List.mem_append_left _ hx),?_,?_,?_⟩
  · intro i
    exact (List.mem_append.mp (m i)).imp_right (spec _)
  · rw [a₀,(add fixed xs).1,me,Nat.add_assoc]
  · rw [b₀,(add fixed xs).2,Nat.cast_add,mo]
    ring

end SunLayout
end

-- SunBlock
section
namespace SunBlock
open Finset SunDigits SunSchedule SunTotals SunLayout

def available {k : ℕ} (r : ℕ) (i : Fin k) : ℕ :=
  Nat.gcd (k-1).factorial (∏ t ∈ univ.erase i, (r+t.val))

def cap {k : ℕ} (i : Fin k) : ℕ :=
  i.val.factorial * (k-1-i.val).factorial

def Protected (k r : ℕ) (fixed : List Row) : Prop :=
  ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
    (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      ∃ x : ℕ, (j.val,x) ∈ fixed ∧ p ^ (cap j).factorization p ∣ x

def Block (k n G₀ : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ c : Fin k → ℕ,
    (∀ i, 0 < c i ∧ (c i ∣ cap i ∨
      (c i ∣ Nat.lcm G₀ (cap i) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
      (50 ≤ k ∧ c i ∣ available r i))) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (cap j).factorization p ∣ c j) ∧
    (∑ i, c i) ≤ (k-1).factorial ∧
    (∑ i, c i) * r + (∑ i, c i * i.val) = n

theorem build {k n r G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (fixed : List Row) (hk : 50 ≤ k) (hr : 0 < r)
    (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (layout G z j ds ms).map Slot.site).Perm
      (List.range k))
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed →
      0 < x ∧ (x ∣ cap i ∨ x ∣ available r i))
    (flex : ∀ s ∈ layout G z j ds ms, ∀ i : Fin k, i.val = s.site →
      s.modulus ∣ available r i)
    (guarded : Protected k r fixed)
    (small : mass fixed + mass (base (layout G z j ds ms)) + R ≤ (k-1).factorial)
    (target : (n : ℤ) = ↑((mass fixed + mass (base (layout G z j ds ms)) + R) * r) +
      (moment fixed : ℤ) + (moment (base (layout G z j ds ms)) : ℤ) +
      ((T/2 : ℕ) : ℤ) + B) : ∀ G₀, Block k n G₀ := by
  obtain ⟨c,pin,member,me,mo⟩ := fill fixed digits period plan initial perm
  intro G₀
  refine ⟨r,hr,c,?_,?_,me.trans_le small,?_⟩
  · intro i
    rcases member i with h | ⟨s,hs,e,pos,dvd⟩
    · obtain ⟨pos,allowed⟩ := already i (c i) h
      exact ⟨pos,allowed.imp_right (fun d => Or.inr ⟨hk,d⟩)⟩
    · exact ⟨pos,Or.inr (Or.inr ⟨hk,dvd_trans dvd (flex s hs i e)⟩)⟩
  · intro p hp pk
    obtain ⟨i,hmax,x,hx,dvd⟩ := guarded p hp pk
    refine ⟨i,hmax,?_⟩
    rw [pin i x hx]
    exact dvd
  · apply (Nat.cast_injective (R := ℤ))
    rw [Nat.cast_add,mo,me,target]
    ring

end SunBlock
end

-- SunFill
section
namespace SunFill
open SunTotals

def vacant (k : ℕ) (used : List ℕ) : List ℕ :=
  (List.range k).filter fun i => decide (i ∉ used)

def pad (k : ℕ) (used : List ℕ) : List Row := (vacant k used).map fun i => (i,1)

theorem pad_sites {k : ℕ} {used : List ℕ} :
    (pad k used).map Prod.fst = vacant k used := by
  simp [pad,Function.comp_def]

theorem complete {k : ℕ} {used : List ℕ}
    (fresh : used.Nodup) (bound : ∀ i ∈ used, i < k) :
    (vacant k used ++ used).Perm (List.range k) := by
  have dis : (vacant k used).Disjoint used := by
    apply List.disjoint_left.mpr
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have nd : (vacant k used).Nodup := List.nodup_range.filter _
  apply (List.perm_ext_iff_of_nodup (nd.append fresh dis) List.nodup_range).mpr
  intro a
  constructor
  · intro ha
    rcases List.mem_append.mp ha with l|u
    · exact (List.mem_filter.mp l).1
    · exact List.mem_range.mpr (bound a u)
  · intro ha
    apply List.mem_append.mpr
    by_cases mem : a ∈ used
    · exact Or.inr mem
    · exact Or.inl (List.mem_filter.mpr ⟨ha,decide_eq_true mem⟩)

theorem mass_append (a b : List Row) : mass (a ++ b) = mass a + mass b := by
  induction a with
  | nil => simp [mass]
  | cons j js ih =>
    obtain ⟨i,x⟩ := j
    simp only [List.cons_append,mass,ih,Nat.add_assoc]

theorem mass_pad (k : ℕ) (used : List ℕ) : mass (pad k used) = (pad k used).length := by
  unfold pad
  induction vacant k used with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,mass,List.length_cons,ih,Nat.add_comm]

theorem moment_bound {k : ℕ} (a : List Row) (h : ∀ i ∈ a.map Prod.fst, i < k) :
    moment a ≤ k * mass a := by
  induction a with
  | nil => simp [mass,moment]
  | cons j js ih =>
    obtain ⟨i,x⟩ := j
    have l : i < k := h i (List.mem_cons_self ..)
    have t : ∀ i ∈ js.map Prod.fst, i < k := fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [moment,mass,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right x l.le) (ih t)

theorem base_sites (ss : List Slot) : (base ss).map Prod.fst = ss.map Slot.site := by
  induction ss with
  | nil => rfl
  | cons a ss ih => simp only [base,List.map_cons,ih]

theorem extend {k r : ℕ} {fixed : List Row} {ss : List Slot}
    (fresh : (fixed.map Prod.fst ++ ss.map Slot.site).Nodup)
    (bound : ∀ i ∈ fixed.map Prod.fst ++ ss.map Slot.site, i < k)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i)
    (protect : SunBlock.Protected k r fixed) :
    ∃ ext : List Row, (ext.map Prod.fst ++ ss.map Slot.site).Perm (List.range k) ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ ext → 0 < x ∧
        (x ∣ SunBlock.cap i ∨ x ∣ SunBlock.available r i)) ∧
      SunBlock.Protected k r ext ∧ mass ext + ss.length ≤ mass fixed + k ∧
      moment ext + moment (base ss) ≤ k * (mass ext + mass (base ss)) := by
  let used := fixed.map Prod.fst ++ ss.map Slot.site
  let e := pad k used ++ fixed
  have perm : (e.map Prod.fst ++ ss.map Slot.site).Perm (List.range k) := by
    dsimp only [e]
    rw [List.map_append,pad_sites,List.append_assoc]
    exact complete fresh bound
  refine ⟨e,perm,?_,?_,?_,?_⟩
  · intro i x hx
    rcases List.mem_append.mp hx with p | f
    · obtain ⟨_,_,h⟩ := List.mem_map.mp p
      have x1 := (Prod.mk.inj h).2
      subst x
      exact ⟨Nat.zero_lt_one,Or.inl (one_dvd _)⟩
    · exact ⟨(already i x f).1,Or.inl (already i x f).2⟩
  · intro p hp lt
    obtain ⟨j,m,x,u,v⟩ := protect p hp lt
    exact ⟨j,m,x,List.mem_append.mpr (Or.inr u),v⟩
  · have h := perm.length_eq
    rw [List.length_append,List.length_map,List.length_map,List.length_range] at h
    dsimp only [e] at h ⊢
    rw [List.length_append] at h
    rw [mass_append,mass_pad]
    omega
  · have cap (i : ℕ) (hi : i ∈ e.map Prod.fst ++ ss.map Slot.site) : i < k :=
      List.mem_range.mp (perm.mem_iff.mp hi)
    rw [Nat.mul_add]
    apply Nat.add_le_add
    · exact moment_bound e (fun i hi => cap i (List.mem_append.mpr (Or.inl hi)))
    · apply moment_bound
      rw [base_sites]
      exact fun i hi => cap i (List.mem_append.mpr (Or.inr hi))

end SunFill
end

-- SunSpacing
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 1000000 in
def Fresh (A : Finset ℕ) (xs : List ℕ) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, x ∈ A

set_option maxHeartbeats 1000000 in
theorem Fresh.perm {A : Finset ℕ} {xs ys : List ℕ} (h : Fresh A xs) (g : xs.Perm ys) :
    Fresh A ys :=
  ⟨g.nodup_iff.mp h.1,fun i hi => h.2 i (g.symm.subset hi)⟩

set_option maxHeartbeats 1000000 in
theorem Fresh.merge {A : Finset ℕ} {xs ys : List ℕ}
    (h : Fresh A xs) (g : Fresh (A \ xs.toFinset) ys) : Fresh A (xs++ys) := by
  refine ⟨List.nodup_append.mpr ⟨h.1,g.1,?_⟩,?_⟩
  · intro i hi j hj e
    subst j
    exact (Finset.mem_sdiff.mp (g.2 i hj)).2 (List.mem_toFinset.mpr hi)
  · intro i hi
    rcases List.mem_append.mp hi with l|r
    · exact h.2 _ l
    · exact (Finset.mem_sdiff.mp (g.2 i r)).1

set_option maxHeartbeats 1000000 in
theorem Fresh.weaken {A B : Finset ℕ} {xs : List ℕ}
    (h : Fresh A xs) (sub : A ⊆ B) : Fresh B xs :=
  ⟨h.1,fun i hi => sub (h.2 i hi)⟩

set_option maxHeartbeats 1000000 in
theorem Fresh.initialPart {A : Finset ℕ} {xs ys : List ℕ}
    (h : Fresh A (xs++ys)) : Fresh A xs :=
  ⟨(List.nodup_append.mp h.1).1,fun i hi => h.2 i (List.mem_append_left _ hi)⟩

set_option maxHeartbeats 1000000 in
theorem Fresh.remaining {A : Finset ℕ} {xs : List ℕ} (h : Fresh A xs) :
    A.card ≤ (A \ xs.toFinset).card + xs.length := by
  rw [← List.toFinset_card_of_nodup h.1]
  exact Finset.card_le_card_sdiff_add_card

set_option maxHeartbeats 1000000 in
def Strip (k j : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, j ≤ a ∧ a+j < k

set_option maxHeartbeats 1000000 in
theorem outside {A : Finset ℕ} (size : 2 ≤ A.card) :
    ∃ p q : ℕ, p < q ∧ Fresh A [p,q] ∧ p+A.card ≤ q+1 ∧
      ∀ i ∈ A \ [p,q].toFinset, p < i ∧ i < q := by
  have ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let p := A.min' ne
  let q := A.max' ne
  have p₁ : p ∈ A := Finset.min'_mem _ _
  have q₁ : q ∈ A := Finset.max'_mem _ _
  have sub : A ⊆ Icc p q := fun i hi => mem_Icc.mpr ⟨min'_le A i hi,le_max' A i hi⟩
  have span := card_le_card sub
  rw [Nat.card_Icc] at span
  have pq : p < q := by omega
  refine ⟨p,q,pq,⟨by simp [pq.ne],?_⟩,by omega,?_⟩
  · intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> assumption
  · intro i h
    obtain ⟨hi,no⟩ := mem_sdiff.mp h
    have range := mem_Icc.mp (sub hi)
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at no
    omega

set_option maxHeartbeats 1000000 in
def starts (A : Finset ℕ) : Finset ℕ := A.filter fun i => i+1 ∈ A

set_option maxHeartbeats 1000000 in
theorem startCount {k j : ℕ} {A : Finset ℕ} (room : 2*j ≤ k) (inStrip : Strip k j A) :
    2*A.card + 2*j ≤ k+1+(starts A).card := by
  let B := A.image Nat.succ
  have eq : A ∩ B = (starts A).image Nat.succ := by
    ext i
    constructor
    · intro h
      obtain ⟨ia,ib⟩ := mem_inter.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ib
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,ia⟩,rfl⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨xa,sxa⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨sxa,mem_image.mpr ⟨x,xa,rfl⟩⟩
  have sub : A ∪ B ⊆ Icc j (k-j) := by
    intro i hi
    apply mem_Icc.mpr
    rcases mem_union.mp hi with h|h
    · have g := inStrip _ h
      omega
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have g := inStrip _ ha
      omega
  have size := card_le_card sub
  rw [Nat.card_Icc] at size
  have e := card_union_add_card_inter A B
  rw [eq,card_image_of_injective _ Nat.succ_injective,
    show B.card=A.card from card_image_of_injective _ Nat.succ_injective] at e
  omega

set_option maxHeartbeats 1000000 in
def four (p D : ℕ) : List ℕ := [p,p+1,p+D,p+D+1]

set_option maxHeartbeats 1000000 in
theorem reserve {k s P D₀ : ℕ} {A : Finset ℕ}
    (length : 2 ≤ D₀) (wide : D₀+2*s+2*P+2 ≤ k)
    (count : k ≤ A.card+2*s+P) (interior : Strip k s A) :
    ∃ p D : ℕ, D₀ ≤ D ∧ D+2*s+2 ≤ k ∧ p+D+1 ≤ k-1 ∧ Fresh A (four p D) := by
  have e := startCount (by omega : 2*s ≤ k) interior
  obtain ⟨p,q,_,both,span,_⟩ := outside (show 2 ≤ (starts A).card by omega)
  obtain ⟨hp,hp'⟩ := mem_filter.mp (both.2 p (by simp))
  obtain ⟨hq,hq'⟩ := mem_filter.mp (both.2 q (by simp))
  have l := interior _ hp
  have u := interior _ hq'
  refine ⟨p,q-p,by omega,by omega,by omega,?_⟩
  rw [four,show p+(q-p)=q by omega]
  refine ⟨?_,?_⟩
  · simp
    omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption

end SunSpacing
end

-- SunPairing
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 1200000 in
structure Pattern where
  k : ℕ
  P : ℕ
  s : ℕ
  g : ℕ
  J : ℕ
  D₀ : ℕ

set_option maxHeartbeats 1200000 in
structure Enough (z : Pattern) : Prop where
  positive : 1 ≤ z.g
  adjacent : 2 ≤ z.D₀
  space : z.D₀+2*z.s+2*z.P+2 ≤ z.k
  nested : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1

set_option maxHeartbeats 1200000 in
structure Pair where
  p : ℕ
  q : ℕ

set_option maxHeartbeats 1200000 in
def sites : List Pair → List ℕ
  | [] => []
  | x::xs => x.p :: x.q :: sites xs

set_option maxHeartbeats 1200000 in
def Zone (z : Pattern) (j : ℕ) (x : Pair) : Prop :=
  x.p < x.q ∧ min j z.s ≤ x.p ∧ x.q+min j z.s < z.k ∧
    (j < z.s → x.p+z.k ≤ x.q+2*j+z.P+1) ∧
    (z.s ≤ j → x.p+z.g+2*(j-z.s) ≤ x.q)

set_option maxHeartbeats 1200000 in
def Links (z : Pattern) (j : ℕ) (x y : Pair) : Prop :=
  if j < z.s then x.p < y.p ∧ y.q < x.q else y.p < x.p ∧ x.q < y.q

set_option maxHeartbeats 1200000 in
def Sequence (z : Pattern) : ℕ → List Pair → Prop
  | _, [] => True
  | j, x::xs => Zone z j x ∧ (∀ y ∈ xs, Links z j x y) ∧ Sequence z (j+1) xs

set_option maxHeartbeats 1200000 in
theorem sites_append (xs ys : List Pair) :
    sites (xs++ys) = sites xs ++ sites ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,sites,ih]

set_option maxHeartbeats 1200000 in
theorem members {x : Pair} {xs : List Pair} (h : x ∈ xs) :
    x.p ∈ sites xs ∧ x.q ∈ sites xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | e
    · simp [sites]
    · obtain ⟨p,q⟩ := ih e
      simp [sites,p,q]

set_option maxHeartbeats 1200000 in
private theorem extend {xs : List Pair} {x : Pair} {z : Pattern} {j : ℕ}
    (start : z.s ≤ j) (seq : Sequence z j xs)
    (ord : Zone z (j+xs.length) x)
    (inside : ∀ y ∈ xs, x.p < y.p ∧ y.q < x.q) :
    Sequence z j (xs++[x]) := by
  induction xs generalizing j with
  | nil => exact ⟨ord,by simp,trivial⟩
  | cons y ys ih =>
    obtain ⟨zone,link,tail⟩ := seq
    refine ⟨zone,?_,ih (by omega) tail ?_ (fun w hw => inside w (List.mem_cons_of_mem _ hw))⟩
    · intro w hw
      rcases List.mem_append.mp hw with a | b
      · exact link w a
      · rw [List.mem_singleton] at b
        subst w
        rw [Links,if_neg (by omega)]
        exact inside y List.mem_cons_self
    · rw [show j+1+ys.length=j+(y::ys).length by simp;omega]
      exact ord

set_option maxHeartbeats 1200000 in
private theorem inner {A : Finset ℕ} {z : Pattern} {n : ℕ}
    (positive : 1 ≤ z.g) (inside : Strip z.k z.s A) (count : 2*n+z.g ≤ A.card+1) :
    ∃ xs : List Pair, xs.length=n ∧ Sequence z z.s xs ∧ Fresh A (sites xs) := by
  induction n generalizing A with
  | zero => exact ⟨[],rfl,trivial,by simp [Fresh,sites]⟩
  | succ n ih =>
    obtain ⟨p,q,pq,both,width,smaller⟩ := outside (show 2 ≤ A.card by omega)
    let B := A \ [p,q].toFinset
    have plenty : A.card ≤ B.card+2 := both.remaining
    have sub : B ⊆ A := sdiff_subset
    obtain ⟨xs,len,seq,fresh⟩ := ih (A := B) (fun i hi => inside i (sub hi)) (by omega)
    have lp := inside p (both.2 p (by simp))
    have uq := inside q (both.2 q (by simp))
    let x : Pair := ⟨p,q⟩
    have good : Zone z (z.s+xs.length) x := by
      dsimp [Zone,x]
      omega
    have prior : ∀ y ∈ xs, p < y.p ∧ y.q < q := by
      intro y hy
      obtain ⟨hp,hq⟩ := members hy
      exact ⟨(smaller _ (fresh.2 _ hp)).1,(smaller _ (fresh.2 _ hq)).2⟩
    refine ⟨xs++[x],by simp [len],extend le_rfl seq good prior,?_⟩
    rw [sites_append]
    exact (both.merge fresh).perm List.perm_append_comm

set_option maxHeartbeats 1200000 in
private theorem peel {z : Pattern} (ok : Enough z)
    {j n : ℕ} {A : Finset ℕ} (rem : j+n=z.s)
    (strip : Strip z.k j A) (count : z.k ≤ A.card+2*j+z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=n+z.J ∧ Sequence z j xs ∧
      z.D₀ ≤ D ∧ D+2*z.s+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧
      Fresh A (sites xs ++ four p D) := by
  induction n generalizing A j with
  | zero =>
    rw [Nat.add_zero] at rem
    subst j
    obtain ⟨p,D,lo,hi,room,good⟩ := reserve ok.adjacent ok.space count strip
    let B := A \ (four p D).toFinset
    have plenty : A.card ≤ B.card+4 := good.remaining
    have sub : B ⊆ A := sdiff_subset
    have total := ok.nested
    obtain ⟨xs,len,ord,spec⟩ := inner (z := z) (A := B) ok.positive
      (fun i hi => strip i (sub hi)) (by omega : 2*z.J+z.g ≤ B.card+1)
    exact ⟨xs,p,D,by omega,ord,lo,hi,room,(good.merge spec).perm List.perm_append_comm⟩
  | succ n ih =>
    have wide := ok.space
    obtain ⟨p,q,pq,both,width,smaller⟩ := outside (show 2 ≤ A.card by omega)
    let B := A \ [p,q].toFinset
    have plenty : A.card ≤ B.card+2 := both.remaining
    have lp := strip p (both.2 p (by simp))
    have uq := strip q (both.2 q (by simp))
    have restricted : Strip z.k (j+1) B := by
      intro i hi
      have both' := smaller i hi
      omega
    obtain ⟨xs,t,D,len,ord,lo,hi,room,spec⟩ := ih (by omega) restricted (by omega)
    let x : Pair := ⟨p,q⟩
    have good : Zone z j x := by
      dsimp [Zone,x]
      omega
    have prior : ∀ y ∈ xs, Links z j x y := by
      intro y hy
      obtain ⟨hp,hq⟩ := members hy
      rw [Links,if_pos (by omega)]
      exact ⟨(smaller _ (spec.initialPart.2 _ hp)).1,(smaller _ (spec.initialPart.2 _ hq)).2⟩
    refine ⟨x::xs,t,D,by simp; omega,⟨good,prior,ord⟩,lo,hi,room,?_⟩
    exact both.merge spec

set_option maxHeartbeats 1200000 in
theorem placement {z : Pattern} (ok : Enough z) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D+2*z.s+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  have h : Fresh (Finset.range z.k) paid :=
    ⟨nd,fun i hi => Finset.mem_range.mpr (inBounds i hi)⟩
  let A := Finset.range z.k \ paid.toFinset
  have strip : Strip z.k 0 A := by
    intro i hi
    exact ⟨Nat.zero_le _,Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1⟩
  have bound := h.remaining
  rw [Finset.card_range] at bound
  have count : z.k ≤ A.card+2*0+z.P := by unfold A; omega
  obtain ⟨xs,p,D,len,ord,lo,hi,room,spec⟩ := peel ok (Nat.zero_add z.s) strip count
  exact ⟨xs,p,D,len,ord,lo,hi,room,h.merge spec⟩

end SunSpacing
end

-- SunFour
section
namespace SunFour

structure Endgame where
  F : ℕ
  p : ℕ
  D : ℕ
  L : ℕ
  U : ℕ
  N : ℕ
  a₀ : ℕ
  b₀ : ℕ

def Endgame.T (f : Endgame) : ℕ := f.a₀ + f.b₀

def Endgame.Z (f : Endgame) : ℕ := f.p * f.T + f.D * f.b₀ + f.T / 2

def Ready (f : Endgame) (K : ℕ) : Prop :=
  2 ≤ f.D ∧ f.p + f.D + 1 ≤ K ∧
  2*f.D*(f.L+1) + (2*f.p+1)*f.N ≤ 2*f.D*f.b₀ ∧
  2*f.D*f.b₀ + 2*K*f.N ≤ 2*f.D*f.U + (2*f.p+1)*f.N ∧
  2*f.D*(f.L+1) + 2*K*f.N ≤ 2*f.D*f.a₀ + (2*(f.p+f.D)+1)*f.N ∧
  2*f.D*f.a₀ + (2*(f.p+f.D)+1)*f.N ≤ 2*f.D*f.U

def Covers (F L U D : ℕ) : Prop :=
  ∀ a b : ℕ, L ≤ a → a ≤ U → L ≤ b → b ≤ U →
  ∀ h : ℤ, -(D : ℤ) ≤ 2*h → 2*h ≤ D →
  ∃ u x v y : ℕ, (0 < u ∧ u ∣ F) ∧ (0 < x ∧ x ∣ F) ∧
    (0 < v ∧ v ∣ F) ∧ (0 < y ∧ y ∣ F) ∧ u+x+v+y = a+b ∧
    ((D*(v+y)+x+y : ℕ) : ℤ) = ((D*b+(a+b)/2 : ℕ) : ℤ)+h

def Local (f : Endgame) : Prop :=
  ∀ a b : ℕ, f.L ≤ a → a ≤ f.U → f.L ≤ b → b ≤ f.U → a+b ≤ f.T+f.N →
  ∀ h : ℤ, -(f.D : ℤ) ≤ 2*h → 2*h ≤ f.D →
  ∃ u x v y : ℕ, (0 < u ∧ u ∣ f.F) ∧ (0 < x ∧ x ∣ f.F) ∧
    (0 < v ∧ v ∣ f.F) ∧ (0 < y ∧ y ∣ f.F) ∧ u+x+v+y = a+b ∧
    ((f.D*(v+y)+x+y : ℕ) : ℤ) = ((f.D*b+(a+b)/2 : ℕ) : ℤ)+h

theorem restrict {f : Endgame} (h : Covers f.F f.L f.U f.D) : Local f :=
  fun a b la ua lb ub _ => h a b la ua lb ub

private theorem nearest (D Y : ℤ) (hd : 0 < D) :
    ∃ b h : ℤ, Y = D*b+h ∧ -D ≤ 2*h ∧ 2*h ≤ D := by
  have i := Int.emod_nonneg (Y+D/2) hd.ne'
  have j := Int.emod_lt_of_pos (Y+D/2) hd
  have k := Int.mul_ediv_add_emod (Y+D/2) D
  refine ⟨(Y+D/2)/D,(Y+D/2)%D-D/2,?_,?_,?_⟩ <;> omega

private theorem fit {K p D L U N a₀ b₀ R B b h X Y : ℤ}
    (hp : 0 ≤ p) (hd : 2 ≤ D) (hk : p+D+1 ≤ K)
    (hb₁ : 2*D*(L+1) + (2*p+1)*N ≤ 2*D*b₀)
    (hb₂ : 2*D*b₀ + 2*K*N ≤ 2*D*U + (2*p+1)*N)
    (ha₁ : 2*D*(L+1) + 2*K*N ≤ 2*D*a₀ + (2*(p+D)+1)*N)
    (ha₂ : 2*D*a₀ + (2*(p+D)+1)*N ≤ 2*D*U)
    (hr : R ≤ N) (hz : 0 ≤ B) (hb : B ≤ K*R)
    (he : D*b₀ + X + B - p*R - Y = D*b+h)
    (hm : -D ≤ 2*h) (hp' : 2*h ≤ D)
    (ht : -1 ≤ 2*(Y-X)-R) (ht' : 2*(Y-X)-R ≤ 1) :
    L ≤ a₀+b₀+R-b ∧ a₀+b₀+R-b ≤ U ∧ L ≤ b ∧ b ≤ U := by
  have dp : 0 ≤ D := by omega
  have r := sub_nonneg.mpr hr
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! bad
    have hi := mul_le_mul_of_nonneg_left bad.le dp
    have d := mul_nonneg (show 0 ≤ 2*K-(2*(p+D)+1) by omega) r
    linarith only [d,ha₁,hd,hi,hb,he,hm,ht]
  · by_contra! bad
    have lo := mul_le_mul_of_nonneg_left (show U+1 ≤ a₀+b₀+R-b by omega) dp
    have d := mul_nonneg (show 0 ≤ 2*(p+D)+1 by omega) r
    linarith only [d,ha₂,hd,lo,hz,he,hp',ht']
  · by_contra! bad
    have hi := mul_le_mul_of_nonneg_left bad.le dp
    have d := mul_nonneg (show 0 ≤ 2*p+1 by omega) r
    linarith only [d,hb₁,hd,hi,hz,he,hp',ht']
  · by_contra! bad
    have lo := mul_le_mul_of_nonneg_left (show U+1 ≤ b by omega) dp
    have d := mul_nonneg (show 0 ≤ 2*K-(2*p+1) by omega) r
    linarith only [d,hb₂,hd,lo,hb,he,hm,ht]

theorem correctLocal {K R B : ℕ} {f : Endgame}
    (ok : Ready f K) (table : Local f)
    (hr : R ≤ f.N) (hb : B ≤ K*R) :
    ∃ u x v y : ℕ, (0 < u ∧ u ∣ f.F) ∧ (0 < x ∧ x ∣ f.F) ∧
      (0 < v ∧ v ∣ f.F) ∧ (0 < y ∧ y ∣ f.F) ∧
      u+x+v+y = f.T+R ∧
      f.p*u + (f.p+1)*x + (f.p+f.D)*v + (f.p+f.D+1)*y = f.Z+B := by
  obtain ⟨hd,hk,hb₁,hb₂,ha₁,ha₂⟩ := ok
  let X := (↑(f.T/2) : ℤ)
  let Y := (↑((f.T+R)/2) : ℤ)
  obtain ⟨b,h,he,hm,hp⟩ := nearest f.D
    ((f.D : ℤ)*f.b₀ + X + B - (f.p : ℤ)*R - Y) (by omega)
  let a := (f.a₀ : ℤ)+f.b₀+R-b
  have fit' : (f.L : ℤ) ≤ a ∧ a ≤ f.U ∧ (f.L : ℤ) ≤ b ∧ b ≤ f.U := by
    apply fit (K := K) (p := f.p) (D := f.D) (N := f.N) (B := B)
      (h := h) (X := X) (Y := Y) (by omega) (by omega) (by omega)
    · exact_mod_cast hb₁
    · exact_mod_cast hb₂
    · exact_mod_cast ha₁
    · exact_mod_cast ha₂
    · exact_mod_cast hr
    · omega
    · exact_mod_cast hb
    · exact he
    · exact hm
    · exact hp
    · unfold X Y
      omega
    · unfold X Y
      omega
  have mass : a.toNat + b.toNat = f.T+R := by
    unfold a Endgame.T at *
    omega
  obtain ⟨u,x,v,y,hu,hx,hv,hy,hT,hZ⟩ :=
    table a.toNat b.toNat (by omega) (by omega) (by omega) (by omega) (by omega) h hm hp
  rw [mass] at hT hZ
  have be : (↑b.toNat : ℤ) = b := by omega
  refine ⟨u,x,v,y,hu,hx,hv,hy,hT,?_⟩
  apply Int.ofNat_inj.mp
  unfold Endgame.Z
  have hm' := congrArg (fun z : ℕ => (f.p : ℤ)*z) hT
  unfold X Y at he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,be] at hm' hZ ⊢
  linarith only [hm',he,hZ]

theorem correct {K R B : ℕ} {f : Endgame}
    (ok : Ready f K) (table : Covers f.F f.L f.U f.D)
    (hr : R ≤ f.N) (hb : B ≤ K*R) :
    ∃ u x v y : ℕ, (0 < u ∧ u ∣ f.F) ∧ (0 < x ∧ x ∣ f.F) ∧
      (0 < v ∧ v ∣ f.F) ∧ (0 < y ∧ y ∣ f.F) ∧
      u+x+v+y = f.T+R ∧
      f.p*u + (f.p+1)*x + (f.p+f.D)*v + (f.p+f.D+1)*y = f.Z+B :=
  correctLocal ok (restrict table) hr hb

end SunFour
end

-- SunBaseline
section
namespace SunFour

theorem ceilBounds (x d : ℕ) (hd : 0 < d) :
    x ≤ d*((x+d-1)/d) ∧ d*((x+d-1)/d) < x+d := by
  have h := Nat.mod_add_div (x+d-1) d
  have r := Nat.mod_lt (x+d-1) hd
  omega

def baseline (F K p D L U N : ℕ) : Endgame :=
  ⟨F,p,D,L,U,N,L+1+((2*K-(2*(p+D)+1))*N+2*D-1)/(2*D),
     L+1+((2*p+1)*N+2*D-1)/(2*D)⟩

theorem ready {F K p D L U N : ℕ} (hd : 2 ≤ D) (hk : p+D+1 ≤ K)
    (cut : (L+2)*D + K*N ≤ U*D) :
    Ready (baseline F K p D L U N) K := by
  let j := 2*K-(2*(p+D)+1)
  have h : j+(2*(p+D)+1) = 2*K := by unfold j; omega
  have h' : j*N+(2*(p+D)+1)*N = 2*K*N := by rw [← Nat.add_mul,h]
  obtain ⟨a₁,a₂⟩ := ceilBounds (j*N) (2*D) (by omega)
  obtain ⟨b₁,b₂⟩ := ceilBounds ((2*p+1)*N) (2*D) (by omega)
  refine ⟨hd,hk,?_,?_,?_,?_⟩
  · dsimp [baseline]
    linarith only [b₁]
  · dsimp [baseline]
    linarith only [b₂,cut]
  · dsimp [baseline]
    linarith only [a₁,h']
  · dsimp [baseline]
    linarith only [a₂,h',cut]

theorem baselineBounds {K : ℕ} {f : Endgame} (h : Ready f K) :
    f.T ≤ 2*f.U ∧ f.Z ≤ K*f.T := by
  obtain ⟨hd,hk,_,hb,_,ha⟩ := h
  have h₁ := Nat.mul_le_mul_right f.N (show 2*f.p+1 ≤ 2*K by omega)
  have b : f.b₀ ≤ f.U := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*f.D by omega)
    omega
  have a : f.a₀ ≤ f.U := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*f.D by omega)
    omega
  have step := Nat.mul_le_mul_left f.D (show f.b₀ ≤ f.T by unfold Endgame.T; omega)
  have top := Nat.mul_le_mul_right f.T hk
  constructor
  · unfold Endgame.T
    omega
  · unfold Endgame.Z
    have half : f.T / 2 ≤ f.T := by omega
    linarith only [step,top,half]

theorem envelope {F K p D L U N : ℕ} (hd : 2 ≤ D) (hk : p+D+1 ≤ K) :
    ((baseline F K p D L U N).T+N)*D < (2*L+4)*D+K*N := by
  let j := 2*K-(2*(p+D)+1)
  have h : j+(2*(p+D)+1) = 2*K := by unfold j; omega
  have h' : j*N+(2*(p+D)+1)*N = 2*K*N := by rw [← Nat.add_mul,h]
  have a := (ceilBounds (j*N) (2*D) (by omega)).2
  have b := (ceilBounds ((2*p+1)*N) (2*D) (by omega)).2
  dsimp [Endgame.T,baseline]
  linarith only [a,b,h']

end SunFour
end

-- SunKernel
section
namespace SunPack

structure Data where
  F : Nat
  n : Nat
  forward : Nat
  reverse : Nat
  padding : Nat

def parts (d : Data) (t : Nat) : Nat :=
  d.forward &&& ((d.reverse <<< (13*t)) >>> (13*d.n))

def bit (E i : Nat) : Nat := if E.testBit (13*i) then 1 else 0

def reach (d : Data) (S t : Nat) : Nat :=
  (parts d t * parts d (S-t) + d.padding) >>> 12

def shifted (d : Data) (S t D j : Nat) : Nat :=
  (reach d S (t+j*D) >>> (13*j)) ||| (reach d S (t-j*D) <<< (13*j))

def missing (ask got : Nat) : Nat := ask ^^^ (ask &&& got)

def adjust (d : Data) (S t D J : Nat) : Nat → Nat → Bool
  | 0, ask => ask == 0
  | n+1, ask =>
    let next := missing ask (shifted d S t D (J-n))
    next == 0 || adjust d S t D J n next

def byDistance (d : Data) (S t J lo ask : Nat) : Nat → Bool
  | 0 => true
  | n+1 => n+1 < lo ||
    (adjust d S t (n+1) J J ask && byDistance d S t J lo ask n)

def byHeight (d : Data) (S J lo hi ask : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let t := S/2-n
    let rem := missing ask (reach d S t)
    (rem == 0 || byDistance d S t J (max lo (2*n)) rem hi) &&
      byHeight d S J lo hi ask n

structure Plan where
  d : Data
  L : Nat
  U : Nat
  J : Nat
  lo : Nat
  hi : Nat
  budget : Nat
  mask : Nat

def radius (p : Plan) (S : Nat) : Nat :=
  if S ≤ 2*p.L+4 then p.hi else min p.hi (p.budget / (S-(2*p.L+4)))

def askAt (p : Plan) (S : Nat) : Nat :=
  p.mask &&& ((1 <<< (13*(S-p.L+1)))-1)

def row (p : Plan) (S : Nat) : Bool :=
  let upper := radius p S
  byHeight p.d S p.J p.lo upper (askAt p S) (upper/2+1)

def batch (p : Plan) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => row p (start+n) && batch p start n

end SunPack
end

-- SunMasks
section
namespace SunPack

def plan23 : Plan :=
  ⟨⟨40548366802944000,1665,
    0x100000000000000000000000000000000000000000000040000000000000000000000000000000000000040000000000000000001000000000000000000000020000000000000001000000000200000080000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000000000000000000008000000000000000000000100000000000000000000000001000000000000000000000000000000000000000000800000000000000000000010008000000001000000000000000000040000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000100000000000000000000000000000000000200000000040000000000000000000000000000000000000040000000000000000000000800000000000000040000010000000000000000000000000000000000000000000000000001000000000000000000000000000000004000001000000000200000000000000000000000000000000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000000000040000000000000000000000000000200000080000000000000000000001000000000200000000000000010000000000000000000000000000000040000000000000000001000000000000000000000000000000000000000000000400000000000040000000008000000001000000000000000000000000000000000002000000000000000000000000000010000000000001000000000000100000000000000008000000000000000000000100000000000000008004000000000000000000000000000000000000000000001000000000000000000040000000000000000001000000000000000000000000000000000000000000800000000100000000000000000000002001000000000000000000000000010008000000000000000000000000000000000000000000000001000000000200000000000000000000004000001000000000000000000000000000000000000001000000000000000000040000000000000000000000000000000000000000000000008000000001000000000000000000000000010000000000001000000000000000000040000000000000000000000000000200000000040000010000000000000000000000000000000000000000000000002000000000000000100000000000000000000000001000000000000100000000000000000000000001000000400000000000000000000008000000000000000000000100000000000000000000000001000000000200000000040000000000000002000000000000000100000000000000000000000000000000000000000000040000010000000000001000000000000000000000000000000000000001000000000000000000000020010000000000000000000000000000000040000010000000000000000000000000100000000000000008000000001000000000200000000000000000000000000001000000000000000000000000010000004000000000000000200000000000000000000000000001000800000000000080000000000000000000001000000000000000000040000000000000000001000000400000000000000000000000000000001000000000000100000000000000008000000000000000000000100000040000010000000000000000800000000000000000000000000000000001000000000000000000040000000008000000000000000400000000000000000000000000000001000000000000100000000020010000000000000000000000200000000000000000008000000001000000000000000000040000000000000000000000000000000100000040000000000000000001000000000000000000000000010000000000001000000000000000000000000000000004000001000000000200000000000000010000000000001000000000000000000040000010000000000000000000000200000000000000000008000000000000000000200100000000000000000000000001000000000000000080040000000000000000000000000000000100000040000010000000000000000000000200000000000000000000000000001000000000000100000000000000008000000001000000000000000000000020000008000000001000000000000000000000000000000004000001000000400000000000000000010000000002000000000000000000000040000000008000000001000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000000080040000000000000000001000000000200000000000000000000000000001000000000000100000040000000008000000000000000000200100000000000000000000000000000000400000000000040000010000000000001000800000000000000000000010000000000001000000000200000000000000010000000000000000000000200100000040000000000000000001000000000000100000000000000008004000000000000400000000000040000000000000000001000000000000100080000000000000000000001000000000000000000040000000008000000001000800000000000000040000010000000000000000000400200100000000000000000000000001000000000200000000000020000000000000001000000400000100000000000000000000000001000000000200000000000000010008000000001000000000000100000040000000000000002001000000000000100000040000000008004000000000000000000000000000000010000000000001000000000200000000000000010008004000000000000000000000000040000010000000000001000000000000000000040000000000000002001000800000000100000000000000008000000001000000000000100000040000010000000000001000000000200000000040000000000000000001000000400200000000000000010000000000000000800000200100000040000000000004000001000000000000100000000000010008000000001000000400000000080000020000008000000001000000400000000000040000000008000000001000000000200100000000020010000000000001000000000000000000040020010000000000001000000000000100000040000010008000000001000000400200000080000000000000004000001000000000000100080000000000008004000001000000000200000000040000010000000000001000000400200100000040000000008000000001000800000000100000000000010008000002001000000400000100000040020000000000000001000800000200000000040000010000004000001000000000200100000040000010008004000001000800000000000080040000010000000002001000000000200100000040020010008000000001000000400000100000040020010008000000001000000000200100080040000010008004002001000000000200100000040000010008004000001000800400200100000040000010008004002001000000400200100080040020010008004002001000800400200100080040020010008004002000,
    0x100080040020010008004002001000800400200100080040020010008004002001000800000200100080040020000008000002001000800400200000080040020000008000002001000000000200100080040020000008004002001000000000200000000040020010008000002000000800000200000000040020010008000002001000000000200100000000020000008004000000000000400200000080040020000008000002001000000000200000080000020000008000000001000000400200000000000000010008000002000000800000200100000040020000000000002000000000400200000000040000000008000002001000800000200000000000020000008000000001000000000200000080040000000000004002000000000000200000080000000000000004000001000800000200000000040020000008000002000000000000200000000000020010008000000000000000000200000000000020010000000002001000000000200000000040000000008000000000000800000200000000040000010000004000000000800000200000000040020000000000002000000000000200000080000000000008000002001000000400000000000000020000000000000001000800000200000000000000000008000000001000000000200000000000020000008000002000000000000200000000040000000000000002000000000400200100000000000000008000000000000000000200000000000020000008000000000000000000000000080040020000000000000001000000000200000000000020000000000000000000000000000000080040000000008000002000000000000200100000000000000008000002000000000000200000000040020000000000000001000000000200000000000000000000000002000000800000200000000000000010000000000001000000000200000000000000000000000002001000800000000000000000020000008000000000000000400200000000040000000008000000000000000000200000000000000000000004002000000000000200000000000000000008000000000000800000000000080040000000000000002000000000000200000000000000000008000002001000000000000000000000020000000000000001000000000200000000000020000000000000000000000400200000000000020000008000000000000800000000000000000000000000000002001000000000000000000040000000008000002000000000000200000000000000000000000000001000000000200000000000000000008004000000000000000200000000000000000000000002000000000000200000000000020000000000000000000000000200000000040000000008000000000000000000000100000000020000000000000000000800000200000080000000000000000000000000000000200000000040000010000000000000000000000200000000040000000000000002000000000000200000000000000000000000000001000000000000000000000020000008000002000000000000000000000000000000008004000000000000000200000000000000000000000002001000000000000000000040000000000000000001000000000000000000000020000008000000000000000000200000000000020000000000000001000000000200000080000000000000000000000000000000200000000000020000000000000000000000000200000000000000000008000002000000000000000000000000000000008000000000000000000200000000040000000000000000001000000000000000000000020010000000002000000000000200000000000000000000000000000000800000000000000040000000008000000000000000000200000000000000000000000000000000000400000000000000020000008000002000000000000000000000040000000000000002000000000000200000000000000000000000000000000800000200000000000000000008000000000000000000200000000000000000000004000000000000400200000000000000000000000000001000000000000000080000020000000000000000000000000200000000000000000000000000001000000000200000000040000000000000002000000000000000000000000020000008000000000000000000000000000000020010000000000000000000000200000000000000000000000000000000000000200000000000020000008000000000000000000000000000000000000000000002000000000000000100000000000000008000000001000000000200000000000000000000000002000000000000000000000040000000000000000000000800000200000000000000000000000002000000000000200000000000000000000000002000000000000000100000000000000000000000000000000000000000000000020000008000000001000000000000000000000000000008000000000000000000200000000000020000000000000000000000000200000000040000000000000000000000000000000000000000000000008000000000000000000200000000000000000000000000000000000000200000080000000000000000000001000000000200000000000000000000000000000000000000000000000040020000000000000000000000000200100000000000000000000002000000000400000000000000000000000000000000000000000200000000000000000008000000000000000000200000000000000000000000000000000000000000000080040000000000000002000000000000000000000040000000000000002000000000000200000000000020000000000000000000000000000100000000000000000000000000000000000200000000040000000008000000000000800000000000000000000000000000000000000000000200000000000000000008000000000000000000000000000000020000000000000001000000000200000000000000000000004000001000000000000000000000000000008000000000000000000000000000000000000000000002000000000000200000000000020000000000000000000000000000000000000000000000000000001000000000200000080000000000000000000000000000000200000000000000000000000000000000000000000000000000020000008000000000000000400000000000000000000008000000000000000000000000000000000000008000000001000000000000000000000000000000000002000000000000200000000000000000000000000000000000000200000000000000000000000002000000000000000000000000000000008000000000000000000200000000040020000000000000000000000400000000000000000000000000000000000000000200000000000000000000000002000000000000000000000040000000000000000000000000000200000000000000000000000000000000000000200000000000020000000000000000000000000000000000000000000000004000001000000000200000000000000010000000000000000000000200000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000000000002000,
    0x1ffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff⟩,
  128,1660,4,2,28,15300,
  0x10008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

def plan32 : Plan :=
  ⟨⟨182547200669950556504064000000,2660,
    0x1000000000000000000040000000000000000001000800000000000080000000000000000000000000000000200000000040000000000004000000000000000000000000040000000000000000001000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000100000040000000000000000000000000000200000000000000010000000000000000000000000100000040000010000000000000000000000000000000000000000000000000000000000400000000000000000000000000000001000000000000000000000000000008000000001000000000000000000000000010008000000001000000000000000000000000000000000000001000000000000100000000000000008000000000000000400000000000000020010000000000000000000000200000000000000000000004000001000000000000000000000000000000000000001000000000000100080040000000000000000000000000000000000000040000000008000000000000000000000000000000000000000000000001000000000000000000040000010000000000000000800000000000000000000010000000000001000800000000000000000000000000000000000000000000000000000000000010000000000001000000000200000000040000000000000000001000000000000000000000000000000000000000000000000200000000000000010000000000000000000000000000000040000000000000000001000000000000100000000000000008000000000000000000000100000000000000000000000001000000000200000080000000000000000000001000000000000000000040020000000000000000000000400000000000040000000000000000001000000000000100000000000000000000002001000000000000000000000000000008000000000000000000000000000000000000000004000001000000000200100000000000010000000000000000000000000000000000000000008000002001000000000000000000000000010008000000000000000400000000000000000000000000000001000000000000100000000000000000000000000000000000200000000040000000008000000000000000000000000000000000010000000002000000000000000000000000000000000000000001000000000000100000040000000000000000001000000000000000000000020000000004000001000000000000000000000000010008000000000000000000000000000040000000000000000000000000000000000000040000000000000000001000000000000100000040000000000000000001000000000000000000000000000000004000000000000000200100000000000000000000000001000800000000000000000000000000000000000000000400200100000000000000008000000000000000000200000000000000010000000000001000000000000100000000000010000000000000000000000000000000000000010000000000000000800000200000000040000000000000000001000000000000000000040000000000000000001000000000000000000000020000000000000001000000000000000000040000000008000000000000000000000100000000000010000000000000000000000000000000040000000000000002000000000000200000000000000000008000000001000000400000000000000000000008004000001000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000000000000000000008000000001000000000000100000000000000000000000000000000000000000000000000000000000000001000000400000000000040000010000000000000000000000200000000040000000000000000000000000000000000080000000010008000000001000000000000100000000000000008000000000000000400000100000000000000000000000001000000000000100000000000000000000002001000000000200000000000000000000000000001000800000000000000040000000000000002000000000000200100000000000000000000000000000000000000000000000000000008000000001000000000000000000040000010000000000000000000400000100000000000000000000000001000000000200000000040000000000000000000000000000000000000040000000000000000001000000000000000000000020010000000000001000000000200000080000000010000004000000000000000000000000000000010000000000001000800000000000000000000000000000000001000000000200000000000000000008000000000000000000000100000040000010000000000001000000000000000000000000000000004000000000800000000000000000000010008000000001000000000000000000040000000000000000000000000000000100080040000000000000000001000000000000100000000000000000000000001000000000000100080000000000000000000001000000000200000000040000000008000000000000000000000100000040000000000000000000000800000000000000040000010000000000000000000400200000000000000000000000000001000000000000000000000000000000004000001000000400200000000000020000000000000000000000000000000000000000010000000000001000000000000100000000000000008000000001000000000000000000040000000000000000001000000000200000080000000010000000000001000000000200100000000000010000000000000000000000000000000040000000000000000001000000000000000000000000000000004000000000000400000000000040000000008000000001000000000000000000000000000008000002000000000000200000000040000010000000000001000000000000100000000000010008000000000000000000000100000000000010008004000000000000000000000000000020000000000000001000000000000000000040000000000004000001000000000000000000040000010000000000000000800000000100000000000000000000002001000000000000000000040000010008000000000000000000200000000000000000000000000001000000000200100000000000000000004000001000000000000000000000000000000004000001000000000200000000040000000000000000000000000000000100000000000000008000000001000000400000000000000000010000000000001000000000000000000040000000008000000000000800000200000000040000010000000000001000000000000000000000000000000000002001000000400000100000000000000000000000001000000000000100000000020000000000000001000000400000000000000000000008000000000000000000000100000000000000000000000001000000400200000000040000000000000002001000000000000100000000000000008000000000000000000200000000040000010008000000001000000000000000080000000010000000000001000000000000000000000020010000000000000000000000000100000040000010000004000000000000000000100000000000000008000000001000000000200000000040000000000000000001000000000200000000000000010000004000000000000000200000000000000000000000000001000800000000000080040000010000000000001000000000000100000040000000000000000001000000400000000000000000000000000000001000800000200100000000000000008000000000000000000000100000040000010000000000000000800400000000000040000010000000000001000000000000000000040000000008000000000000000400000000000000000000000000000001000000000200100000000020010000000000001000000000200000000000000000008000000001000000000000100000040000000000004002000000000000000100000040000000000000000001000000000000000000000000010008004000001000000000000000080000000000000004000001000000000200000000000000010008000000001000000400000000000040000010000000000001000000000200000000000000010008000000000000000000200100000000020000000000000001000000000000000080040020000000000000000000000000000100000040000010000000000001000000000200000000040000000000004000001000000400000100000000000000008000000001000000000000000080000020000008000000001000000000000000000000000000008004000001000000400000100000000000010000004002000000000000000000000040000000008000002001000000000200100000000000010000000000001000000000200100000000000000000000000001000000400000000080040000000000000002001000000000200000000000000010000000000001000800000000100000040000000008000000000000000000200100000040000000000000000001000800400000000000040000010000000000001000800000000000000000000010000000000001000800000200000000040000010000000000000000000000200100000040000000000004000001000000000000100000000000010008004002000000000400000000000040000000008000000001000000000000100080000000000000000000001000000000200100000040000010008000000001000800000000000000040000010000000000000000000400200100000000020000008004000001000000000200000000000020000000000000001000000400000100000040000000000000000001000000400200000080000000010008000000001000000000000100080040000000000000002001000000000000100000040020000008004000001000000000000100000000000010000000000001000000000200000000000000010008004000001000000000200000080040020010000000000001000000000000000000040000000000000002001000800400000100080000000000008000000001000000400000100000040000010000000000001000800000200000000040000000000004000001000000400200000000000000010008000000001000800000200100000040000000000004000001000000000200100000000000010008000002001000000400000100080000020000008000000001000000400000000000040000010008004000001000000000200100000000020010000000002001000000000000000000040020010008000000001000800000000100000040000010008000000001000000400200000080040000010000004000001000000000000100080040000000008004000001000000000200000000040020010000000000001000800400200100000040000000008000002001000800000000100000040000010008000002001000000400000100000040020010000000000001000800000200100080040000010000004000001000000000200100000040000010008004000001000800000200100080040000010008000002001000000000200100000040020010008000000001000000400200100000040020010008004000001000000400200100080040000010008004002001000000400200100000040000010008004000001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002000,
    0x80040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100000040020010000004000001000800400000100080040020010000004002001000800400000100000040020010008004000001000800400000100000000020010008004000001000800000000100080000020010000004002001000800000200100000040020010000004000001000800000000100000040000010000004002001000800000200100000000000010008004000001000000400000100080000020010000004000001000000000200100080000020000000004000001000800400200100000000000010008004000000000800000000100000040020000000004002001000000000000100000040000010000004002000000800400000100000000020010000004000001000000000200100000000020010008004000000000000000000100080000000010008000000001000800000000100000040020010000004000000000000400000100000000020000008000002001000000400000100080000020010000000000001000800000000100000040000000000004000001000800000200100000000020010000000000000000800400000100000040000000000004000000000800000200100000000000010000004000001000000400000100000000020000000000002001000000400200100080000000000000004000000000000000000100000000000010008004002000000800000000100000040020010000000000000000800000000100000000000010000000000001000000000000100000040020000008004000001000000000000100080000000000000004002001000000000000100000000020010000000002000000800400000100000000000000000004000001000000400000100000000000000008000000000000800000000100000040020000008000000001000800400000000000000000010000004000000000000000200100000000020010000004000001000800000000100000000000000000000002001000000000000100000000020000000004000000000000400000000080040020010000000000001000000000000100000040000000000004000001000800000000000000000000010000004000000000800000200100000000000010000000000000000000000200100000000000010000004000000000000400200100000000000000000004000001000800000000000000000020000000004000001000000000200100000000000010000000000000000800000000100080000000000000004002000000000400000100000000000000000000000001000800000000100000000000010000000000001000800000000100080000020000000004000000000000000000000080040000010000000000001000000400000100000040020000000000000000000000000000100000000020000008000002000000000000000100000000020000000000000001000000400000100000040000000000004000000000800000000100000000000010000004000001000000000000000000000000000008004002000000000000000100000000000000008000000001000800000000000000000020010000000000000000800000000100000000000010000004000000000000400000100000000020010000000000000000800000000100000040000000000000002000000000000000100000040020010000000000000000000000000100000000000000000004000001000000000000000080040000000000004000001000000000000100000000020000000000000000000800000000100000000000010008000000001000800000000100000000000000000000000000000000400000000000000020000000004000000000000000000100000000000010000004000000000000400200000000000000010000004000001000000000000000000000020000000000000001000800000200100000000000000000000000000000000400000100000000000000000004000001000000000000100000000000010000004002000000000000200100000000000000000000000000000800000000000000040000010000000000000000800000000100000000000000000004000000000800000000100000000020000000000000001000000000000000000040000010000004000001000000000000000000000000010008000000000000000000000100000000000010000000002000000000000000100000000020010000004000000000800000000000000000020000000000000001000000000000100080000000000000004000000000800400000100000000000000000000000001000000000000000000000020000000000000000000000400000100000000000000008000000001000000000000100000000000000000000000001000000400000100080000000000000000000000000000000000100000000000010000004000000000800000200000000000020000000004000000000000000000100000000000010000000000000000000400000100000000020000000000000001000000000000000000000000000000004000000000800000000100000040000000000000000000000000000000100000040000000000000000001000800000000100000000000000000000000000000800000000000000000020010000004000000000000000000100080000000000000000000001000000000200000000000000010000004000000000000000000100000040000000000004000000000000000000100000000000000008000000000000000000000000000040020010000000000001000000000000000000000020010000000000001000000000000100000000000010000004000000000800000000000080000020000000000000000000000000000100000000020000000004000000000000400000000000040000000000000000000000000000000100000000000000000004000000000000000000000000000000010000000000001000800000000100000000000010000000002000000800000000100000000000000000004000000000000000000100000000020000000000000001000000000000100000000000010000000000000000000000000000000000000000008000000000000800400000100000040000000000000000000000000000000100000000000000000000000000000800400000000000000000010000004000000000000000200000000000000000000004000001000000000000000000000020000000004000000000800000000100000000000000000000002001000000000000100000000000000000000000001000000000000100000000000000000004002001000000000000000000000000000000004000000000000000000100000000020010000000000000000000000200000000040000000000000000000000000000000100000000000010000004000001000000000000000000000020000000000000000000800000000100000000000000000000000000000000000200100000000000010000000000000000000000000000000040000010000000002000000800000000100000000000010008000000000000000000000100000000000000000004000000000000000000000000000000000000004000000000800000000100000000000000000000000001000000400000000000000000010000004000000000000000000100000000020000000000000000000000000000000000000000000000000000001000800000000000080000000000000004000000000000000200100000000000000000000000000000800000000100080000000000000000000001000000000000100000000000000000000000001000000400000000000000020000000000000001000000000000100000000020010000000002000000000000000000000000000000000004000000000800000000000000000000010000004000000000000400000100000000000000000000000000000000000000000000000000000000000000001000000000000100000000020000000000000000000000000000100000000000010000000000000000000000000100000000000000000000000001000000000000100000040020000000000000000000000400000100000000020000000000000000000800000000000080000000000000004000000000000000000000000000000010000000000001000000000000000000000020000000004000000000000000000100000000000000008000000000000000000000100000000000000000004000000000000000000100000000000000000004000000000800000200000000000000010000000000000000000000000000000000000010000000000001000000000000100000000000010000000000000000800000000000000000020000000000000001000800400000000000000000000000000000000000000000200100000000000000000000000001000800000000000000040000000000000000000000000000000100000000000000000004000001000000000000100000000000000000004000000000000000000000000000000000000004000000000000000000000000000020010000000000000000000000000100000040000000008000000000000000000000100000000000000000004000001000000000000100000000000000000000000000000000000000000080000000010000000000000000000000000000000000020000000004000000000800000000000000000000000000000000001000000000000100000000000000000000000000000000400000000000000020010000000000000000000000000100080000020000000000000000000000000000000000000000010000000000001000800000000100000040000000000000000000000000000000000000000020000000000000000000000000000100080000000000000000000001000000000000100000000000000000004000000000000400000000000000000000008004000000000000000000100000000000000000000002000000800000000100000000000000000000000001000000000000000000000020000000000000001000000000000100000000000000000004000000000000000000000000000000010000000000000000800000000000000000000000000000000000000000000000100000000000000000004000000000800000000100000000000010000000000000000000000000000000000000000000000000000000000000200100000000000010000000000000000000000200000000000000010000004000000000000000000100000000000000000000000000000000000000000000000020000000004000000000000000000000000000000000000004002001000000000000100000000000000000000000000000000000000100000040000000000000000000000800000000000000000000010008000000000000000400000000000000020000000000000001000000000000100000000000000000000000000000000000000100000000020010000000000000000000000000100000000020000000000000000000000000000100000000000000000000000000000000400000000000000000000000000000000000000000000000000000000010000004000001000000000000000000000000010000000000000000800000000000000000000000000004000001000000000000000000000000010000000000000000000000000100000000000000000000000001000000000000100000000000000000004000000000000000000000000040000000000004000000000800000000000000000000000000000002000000000000200100000000000000000004000000000000000000100000000000000000000000000,
    0x7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff⟩,
  256,2658,1,4,41,24000,
  0x40020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

end SunPack
end

-- SunMaskCheck
section
namespace SunPack

def tiles (F n : Nat) (place : Nat → Nat) : Nat → Nat → Nat
  | 0, x => if 0 < x ∧ x < n ∧ F%x=0 then 1 <<< (13*place x) else 0
  | e+1, x => tiles F n place e x ||| tiles F n place e (x+2^e)

def laneOnes (n : Nat) := ((1 <<< (13*n))-1)/8191

def maskCheck (p : Plan) : Bool :=
  decide (p.d.n ≤ 4096) &&
  p.d.forward == tiles p.d.F p.d.n id 12 0 &&
  p.d.reverse == tiles p.d.F p.d.n (fun x => p.d.n-x) 12 0 &&
  p.d.padding == 4095*laneOnes (2*p.d.n) &&
  p.mask == (laneOnes (p.U+1) ^^^ laneOnes p.L)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem test23 : maskCheck plan23 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem test32 : maskCheck plan32 = true := by decide +kernel

end SunPack
end

-- SunPack
section
namespace SunPack
open Finset

set_option maxHeartbeats 1000000 in
def pack (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * 8192^i

set_option maxHeartbeats 1000000 in
theorem unpack (n : ℕ) (f : ℕ → ℕ) :
    pack (n+1) f = f 0 + 8192 * pack n (fun i => f (i+1)) := by
  unfold pack
  rw [sum_range_succ',Nat.pow_zero,Nat.mul_one,Nat.add_comm,mul_sum]
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [Nat.pow_succ]
  ring

set_option maxHeartbeats 1000000 in
theorem test {n i k : ℕ} {f : ℕ → ℕ} (small : ∀ j, f j < 8192)
    (hk : k < 13) :
    (pack n f).testBit (13*i+k) =
      (decide (i < n) && (f i).testBit k) := by
  induction n generalizing i f with
  | zero => simp [pack]
  | succ n ih =>
    rw [unpack]
    cases i with
    | zero =>
      have q : (f 0 + 8192*pack n (fun i => f (i+1))) % (2^13) = f 0 := by
        rw [show 2^13 = (8192 : ℕ) by decide, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (small 0)
      have e := Nat.testBit_mod_two_pow (f 0 + 8192*pack n (fun i => f (i+1))) 13 k
      rw [q] at e
      simpa [hk] using e.symm
    | succ i =>
      rw [show 13*(i+1)+k = 13*i+k+13 by omega,Nat.testBit_add]
      rw [show 2^13 = (8192 : ℕ) by decide,Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt (small 0), Nat.zero_add]
      simpa only [Nat.succ_lt_succ_iff] using
        ih (i := i) (f := fun i => f (i+1)) (fun j => small (j+1))

set_option maxHeartbeats 1000000 in
def contrib (n : ℕ) (f g : ℕ → ℕ) (i x : ℕ) : ℕ :=
  if x ≤ i ∧ i < x+n then f x * g (i-x) else 0

set_option maxHeartbeats 1000000 in
def coeff (n : ℕ) (f g : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ x ∈ range n, contrib n f g i x

set_option maxHeartbeats 1000000 in
private theorem prodRow {n x : ℕ} {f g : ℕ → ℕ} (hx : x < n) :
    ∑ y ∈ range n, (f x * 8192^x) * (g y * 8192^y) =
    ∑ i ∈ range (2*n), contrib n f g i x * 8192^i := by
  let s := (range (2*n)).filter (fun i => x ≤ i ∧ i < x+n)
  calc
    _ = ∑ i ∈ s, (f x*g (i-x)) * 8192^i := by
      refine sum_bij (fun y _ => x+y) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [s,mem_filter,mem_range] at *
        omega
      · intro a _ b _ eq
        omega
      · intro i hi
        simp only [s,mem_filter,mem_range] at hi
        exact ⟨i-x,mem_range.mpr (by omega),by omega⟩
      · intro y _
        rw [Nat.add_sub_cancel_left,pow_add]
        ring
    _ = _ := by
      unfold s contrib
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      split <;> simp

set_option maxHeartbeats 1000000 in
theorem multiply {n : ℕ} {f g : ℕ → ℕ} :
    pack n f * pack n g = pack (2*n) (coeff n f g) := by
  unfold pack coeff
  rw [sum_mul_sum]
  simp_rw [sum_mul]
  rw [sum_comm (s := range (2*n))]
  exact sum_congr rfl (fun _ hx => prodRow (mem_range.mp hx))

set_option maxHeartbeats 1000000 in
private theorem coeffBound {n i : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ x, f x ≤ 1) (hg : ∀ x, g x ≤ 1) :
    coeff n f g i ≤ n := by
  have h : ∀ x ∈ range n, contrib n f g i x ≤ 1 := by
    intro x _
    unfold contrib
    split
    · simpa only [Nat.one_mul] using Nat.mul_le_mul (hf x) (hg (i-x))
    · exact Nat.zero_le _
  simpa [coeff] using sum_le_sum h

set_option maxHeartbeats 1000000 in
def bias (n : ℕ) : ℕ := pack (2*n) (fun _ => 4095)

set_option maxHeartbeats 1000000 in
theorem hit {n i : ℕ} {f g : ℕ → ℕ}
    (len : n ≤ 4096) (hf : ∀ x, f x ≤ 1) (hg : ∀ x, g x ≤ 1)
    (yes : (pack n f * pack n g + bias n).testBit (13*i+12) = true) :
    ∃ x y, x < n ∧ y < n ∧ f x = 1 ∧ g y = 1 ∧ x+y=i := by
  have eq : pack n f * pack n g + bias n =
      pack (2*n) (fun i => coeff n f g i + 4095) := by
    rw [multiply]
    unfold pack bias
    simp only [pack,add_mul,sum_add_distrib]
  have bounded : ∀ j, coeff n f g j + 4095 < 8192 := by
    intro j
    have h := coeffBound (n := n) (i := j) hf hg
    omega
  rw [eq,test bounded (by decide : 12 < 13),Bool.and_eq_true] at yes
  by_contra bad
  have no : coeff n f g i = 0 := by
    apply sum_eq_zero
    intro x hx
    unfold contrib
    split
    · rename_i hi
      by_cases e : f x = 0
      · simp [e]
      have ez : g (i-x) = 0 := by
        by_contra h
        have a := hf x
        have b := hg (i-x)
        exact bad ⟨x,i-x,mem_range.mp hx,by omega,by omega,by omega,by omega⟩
      simp [ez]
    · rfl
  have impossible := yes.2
  rw [no] at impossible
  exact (by decide : (0+4095 : ℕ).testBit 12 ≠ true) impossible

end SunPack
end

-- SunSplit
section
namespace SunPack

set_option maxHeartbeats 1000000 in
structure Sound (d : Data) : Prop where
  length : d.n ≤ 4096
  pads : d.padding = bias d.n
  fwd : ∀ i, d.forward.testBit i = true → ∃ x, i=13*x ∧ x<d.n ∧ 0<x ∧ x ∣ d.F
  rev : ∀ i, d.reverse.testBit i = true → ∃ y, i+13*y=13*d.n ∧ 0<y ∧ y ∣ d.F

set_option maxHeartbeats 1000000 in
theorem partSpec {d : Data} (good : Sound d) {t i : ℕ}
    (yes : (parts d t).testBit i = true) :
    ∃ x y, i=13*x ∧ x<d.n ∧ (0<x ∧ x ∣ d.F) ∧ (0<y ∧ y ∣ d.F) ∧ x+y=t := by
  unfold parts at yes
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨x,rfl,hx,pos,dvd⟩ := good.fwd _ yes.1
  obtain ⟨y,ey,py,dy⟩ := good.rev _ yes.2.2
  exact ⟨x,y,rfl,hx,⟨pos,dvd⟩,⟨py,dy⟩,by omega⟩

set_option maxHeartbeats 1000000 in
private theorem bitSmall (E i : ℕ) : bit E i ≤ 1 := by
  unfold bit
  split <;> decide

set_option maxHeartbeats 1000000 in
private theorem stored {E n : ℕ}
    (h : ∀ j, E.testBit j = true → ∃ x, j=13*x ∧ x<n) :
    E = pack n (bit E) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have small : ∀ t, bit E t < 8192 := fun t => (bitSmall E t).trans_lt (by decide)
  have he : 13*(j/13)+(j%13) = j := Nat.div_add_mod _ _
  have e := test (n := n) (i := j/13) small (show j%13 < 13 by omega)
  rw [he] at e
  rw [e]
  by_cases z : j%13 = 0
  · have m : 13*(j/13) = j := by omega
    unfold bit
    rw [z,m]
    cases b : E.testBit j
    · simp
    · obtain ⟨x,g,hx⟩ := h _ b
      have u : j/13 < n := by omega
      simp [u]
  · have zero : E.testBit j = false := by
      cases b : E.testBit j with
      | false => rfl
      | true =>
        obtain ⟨x,g,_⟩ := h _ b
        omega
    have lt : bit E (j/13) < 2^(j%13) := by
      apply (bitSmall _ _).trans_lt
      exact Nat.one_lt_two_pow z
    rw [zero,Nat.testBit_lt_two_pow lt,Bool.and_false]

set_option maxHeartbeats 1000000 in
private theorem partPack {d : Data} (good : Sound d) (t : ℕ) :
    parts d t = pack d.n (bit (parts d t)) := by
  apply stored
  intro j h
  obtain ⟨x,_,eq,hx,_⟩ := partSpec good h
  exact ⟨x,eq,hx⟩

set_option maxHeartbeats 1000000 in
theorem reachSound {d : Data} (good : Sound d) {S t A : ℕ}
    (yes : (reach d S t).testBit (13*A) = true) :
    ∃ u x v y, (0<u ∧ u ∣ d.F) ∧ (0<x ∧ x ∣ d.F) ∧
      (0<v ∧ v ∣ d.F) ∧ (0<y ∧ y ∣ d.F) ∧
      u+x=A ∧ x+y=t ∧ u+x+v+y=S := by
  unfold reach at yes
  rw [Nat.testBit_shiftRight,Nat.add_comm 12,good.pads,
    partPack good t,partPack good (S-t)] at yes
  obtain ⟨a,b,_,_,ea,eb,es⟩ := hit good.length (bitSmall _) (bitSmall _) yes
  simp only [bit] at ea eb
  have ha : (parts d t).testBit (13*a) = true := by
    by_contra bad
    simp [bad] at ea
  have hb : (parts d (S-t)).testBit (13*b) = true := by
    by_contra bad
    simp [bad] at eb
  obtain ⟨x,y,ex,_,hx,hy,et⟩ := partSpec good ha
  obtain ⟨u,v,eu,_,hu,hv,ec⟩ := partSpec good hb
  exact ⟨u,x,v,y,hu,hx,hv,hy,by omega,et,by omega⟩

end SunPack
end

-- SunLanes
section
namespace SunPack

set_option maxHeartbeats 1000000 in
def Solves (F S t D a : ℕ) : Prop :=
  ∃ u x v y : ℕ, (0<u ∧ u ∣ F) ∧ (0<x ∧ x ∣ F) ∧ (0<v ∧ v ∣ F) ∧
    (0<y ∧ y ∣ F) ∧ u+x+v+y=S ∧ D*(v+y)+x+y+D*a=D*S+t

set_option maxHeartbeats 1000000 in
theorem reflect {F S t D a b : ℕ} (sum : a+b=S) (ht : t ≤ S)
    (sol : Solves F S (S-t) D b) : Solves F S t D a := by
  obtain ⟨u,x,v,y,hu,hx,hv,hy,me,mo⟩ := sol
  refine ⟨y,v,x,u,hy,hv,hx,hu,by omega,?_⟩
  have h1 := congrArg (fun z => D*z) sum
  have h2 := congrArg (fun z => D*z) me
  have h3 : S-t+t=S := Nat.sub_add_cancel ht
  linarith only [me,mo,h1,h2,h3]

set_option maxHeartbeats 1000000 in
private theorem basic {d : Data} {S t D a : ℕ} (good : Sound d)
    (h : (reach d S t).testBit (13*a) = true) : Solves d.F S t D a := by
  obtain ⟨u,x,v,y,hu,hx,hv,hy,e1,e2,e3⟩ := reachSound good h
  refine ⟨u,x,v,y,hu,hx,hv,hy,e3,?_⟩
  rw [← e1,← e2,← e3]
  ring

set_option maxHeartbeats 1000000 in
theorem shiftedSound {d : Data} {S t D j a : ℕ} (good : Sound d)
    (h : (shifted d S t D j).testBit (13*a) = true) : Solves d.F S t D a := by
  unfold shifted at h
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨ha,h⟩
  · rw [← Nat.mul_add] at h
    obtain ⟨u,x,v,y,hu,hx,hv,hy,e1,e2,e3⟩ := reachSound good h
    refine ⟨u,x,v,y,hu,hx,hv,hy,e3,?_⟩
    have e := congrArg (fun z => D*z) e1
    rw [← e3]
    linarith only [e,e2]
  · rw [← Nat.mul_sub] at h
    obtain ⟨u,x,v,y,hu,hx,hv,hy,e1,e2,e3⟩ := reachSound good h
    refine ⟨u,x,v,y,hu,hx,hv,hy,e3,?_⟩
    have e := congrArg (fun z => D*z) (show u+x+j=a by omega)
    have e' : x+y+j*D=t := by omega
    rw [← e3]
    linarith only [e,e']

set_option maxHeartbeats 1000000 in
private theorem missed {ask got i : ℕ} (on : ask.testBit i = true) :
    got.testBit i = true ∨ (missing ask got).testBit i = true := by
  unfold missing
  rw [Nat.testBit_xor,Nat.testBit_and,on]
  cases got.testBit i <;> decide

set_option maxHeartbeats 1000000 in
private theorem nonempty {ask i : ℕ} (on : ask.testBit i = true) :
    (ask == 0) = false := by
  by_cases eqn : ask=0
  · simp [eqn] at on
  · simp [eqn]

set_option maxHeartbeats 1000000 in
theorem adjustSound {d : Data} {S t D J n ask a : ℕ} (good : Sound d)
    (on : ask.testBit (13*a) = true)
    (yes : adjust d S t D J n ask = true) : Solves d.F S t D a := by
  induction n generalizing ask with
  | zero => rw [adjust,nonempty on] at yes; contradiction
  | succ n ih =>
    rcases missed (got := shifted d S t D (J-n)) on with hit | remains
    · exact shiftedSound good hit
    · rw [adjust] at yes
      simp only [nonempty remains,Bool.false_or] at yes
      exact ih remains yes

set_option maxHeartbeats 1000000 in
theorem distanceSound {d : Data} {S t D J lo hi ask a : ℕ} (good : Sound d)
    (on : ask.testBit (13*a) = true) (pos : 0 < D) (low : lo ≤ D) (high : D ≤ hi)
    (yes : byDistance d S t J lo ask hi = true) : Solves d.F S t D a := by
  induction hi with
  | zero => omega
  | succ n ih =>
    have h : ¬ n+1 < lo := by omega
    simp only [byDistance,h,decide_false,Bool.false_or,Bool.and_eq_true] at yes
    rcases Nat.eq_or_lt_of_le high with e | e
    · subst D
      exact adjustSound good on yes.1
    · exact ih (by omega) yes.2

set_option maxHeartbeats 1000000 in
theorem heightSound {d : Data} {S D J lo hi ask a h n : ℕ} (good : Sound d)
    (on : ask.testBit (13*a) = true) (pos : 0 < D) (low : lo ≤ D) (high : D ≤ hi)
    (wide : 2*h ≤ D) (included : h < n)
    (yes : byHeight d S J lo hi ask n = true) : Solves d.F S (S/2-h) D a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [byHeight] at yes
    obtain ⟨head,tail⟩ := Bool.and_eq_true _ _ |>.mp yes
    by_cases e : h=n
    · subst h
      rcases missed (got := reach d S (S/2-n)) on with hit | remain
      · exact basic good hit
      · simp only [nonempty remain,Bool.false_or] at head
        exact distanceSound good remain pos (max_le low wide) high head
    · exact ih (by omega) tail

end SunPack
end

-- SunBatches
section
namespace SunPack

def RangeOK (p : Plan) (lo hi : Nat) : Prop :=
  ∀ S : Nat, lo ≤ S → S < hi → row p S = true

theorem ofBatch {p : Plan} {lo n : Nat} (h : batch p lo n = true) :
    RangeOK p lo (lo+n) := by
  intro S h₁ h₂
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at h
    by_cases top : S=lo+n
    · exact top ▸ h.1
    · exact ih h.2 (by omega)

theorem stitch {p : Plan} {a b c : Nat} (l : RangeOK p a b) (r : RangeOK p b c) :
    RangeOK p a c := by
  intro S hs hu
  by_cases h : S < b
  · exact l S hs h
  · exact r S (by omega) hu

end SunPack
end

-- SunPackRange
section
namespace SunPack

set_option maxHeartbeats 1000000 in
structure Good (p : Plan) : Prop where
  data : Sound p.d
  mask : ∀ a : ℕ, p.L ≤ a → a ≤ p.U → p.mask.testBit (13*a) = true

set_option maxHeartbeats 1000000 in
private theorem askOn {p : Plan} (data : Good p) {a S : ℕ}
    (lo : p.L ≤ a) (hi : a ≤ p.U) (other : a+p.L ≤ S) :
    (askAt p S).testBit (13*a) = true := by
  unfold askAt
  rw [Nat.testBit_and,data.mask a lo hi,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow_sub_one]
  simp only [Bool.true_and,decide_eq_true_eq]
  omega

set_option maxHeartbeats 1000000 in
private theorem radiusOK {p : Plan} {D S : ℕ} (top : D ≤ p.hi)
    (cost : (S-(2*p.L+4))*D ≤ p.budget) : D ≤ radius p S := by
  unfold radius
  split
  · exact top
  · rename_i h
    have pos : 0 < S-(2*p.L+4) := by omega
    refine le_min top ((Nat.le_div_iff_mul_le pos).2 ?_)
    exact (Nat.mul_comm _ _).le.trans cost

set_option maxHeartbeats 1000000 in
private theorem halfRow {p : Plan} {D a b S t : ℕ}
    (good : Good p) (ok : row p S = true)
    (top : D ≤ radius p S) (low : p.lo ≤ D) (pos : 0 < D)
    (alo : p.L ≤ a) (ahi : a ≤ p.U) (blo : p.L ≤ b) (sum : a+b=S)
    (ht : t ≤ S/2) (near : 2*(S/2-t) ≤ D) : Solves p.d.F S t D a := by
  have on := askOn good alo ahi (S := S) (by omega)
  have got := heightSound good.data on pos low top near (by omega : S/2-t < radius p S / 2 + 1) ok
  rwa [show S/2-(S/2-t)=t by omega] at got

set_option maxHeartbeats 1000000 in
theorem rowSound {p : Plan} {D a b S t : ℕ}
    (good : Good p) (ok : row p S = true)
    (low : p.lo ≤ D) (top : D ≤ p.hi) (pos : 0 < D)
    (cost : (S-(2*p.L+4))*D ≤ p.budget)
    (alo : p.L ≤ a) (ahi : a ≤ p.U) (blo : p.L ≤ b) (bhi : b ≤ p.U)
    (sum : a+b=S) (ht : t ≤ S) (near : 2*(S/2-t) ≤ D) (near' : 2*(t-S/2) ≤ D) :
    Solves p.d.F S t D a := by
  have upper := radiusOK top cost
  by_cases below : t ≤ S/2
  · exact halfRow good ok upper low pos alo ahi blo sum below near
  · apply reflect sum ht
    exact halfRow good ok upper low pos blo bhi alo (by omega) (by omega) (by omega)

set_option maxHeartbeats 1000000 in
theorem split {p : Plan} (good : Good p)
    (checked : RangeOK p (2*p.L) (p.L+p.U+2))
    {D a b : ℕ} (pos : 0 < D) (low : p.lo ≤ D) (top : D ≤ p.hi)
    (wide : D ≤ 2*p.L)
    (alo : p.L ≤ a) (ahi : a ≤ p.U) (blo : p.L ≤ b) (bhi : b ≤ p.U)
    (size : a+b ≤ p.L+p.U+1) (cost : (a+b-(2*p.L+4))*D ≤ p.budget)
    (h : ℤ) (hn : -(D : ℤ) ≤ 2*h) (hp : 2*h ≤ D) :
    ∃ u x v y : ℕ, (0 < u ∧ u ∣ p.d.F) ∧ (0 < x ∧ x ∣ p.d.F) ∧
      (0 < v ∧ v ∣ p.d.F) ∧ (0 < y ∧ y ∣ p.d.F) ∧ u+x+v+y = a+b ∧
      ((D*(v+y)+x+y : ℕ) : ℤ) = ((D*b+(a+b)/2 : ℕ) : ℤ)+h := by
  let t := (((a+b)/2 : ℕ) + h).toNat
  have ok := checked (a+b) (by omega) (by omega)
  obtain ⟨u,x,v,y,hu,hx,hv,hy,hm,he⟩ :=
    rowSound (a := a) (b := b) (t := t) good ok low top pos cost alo ahi blo bhi
      rfl (by unfold t; omega) (by unfold t; omega) (by unfold t; omega)
  refine ⟨u,x,v,y,hu,hx,hv,hy,hm,?_⟩
  rw [Nat.mul_add D a b] at he
  unfold t at he
  omega

end SunPack
end

-- SunGood
section
namespace SunPack

set_option maxHeartbeats 1000000 in
private theorem tileSound {F n e start i : ℕ} {place : ℕ → ℕ}
    (yes : (tiles F n place e start).testBit i = true) :
    ∃ x, 0 < x ∧ x < n ∧ x ∣ F ∧ i=13*place x := by
  induction e generalizing start with
  | zero =>
    rw [tiles] at yes
    split at yes
    · rename_i h
      rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at yes
      exact ⟨start,h.1,h.2.1,Nat.dvd_of_mod_eq_zero h.2.2,yes.symm⟩
    · simp at yes
  | succ e ih =>
    rw [tiles,Nat.testBit_or,Bool.or_eq_true] at yes
    exact yes.elim (fun h => ih h) (fun h => ih h)

set_option maxHeartbeats 1000000 in
theorem laneOnes_eq (n : ℕ) : laneOnes n = pack n (fun _ => 1) := by
  have e : 8191 * pack n (fun _ => 1) + 1 = 8192^n := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [unpack,pow_succ,← ih]
      ring
  unfold laneOnes
  rw [Nat.shiftLeft_eq,Nat.one_mul,pow_mul,show 2^13=(8192 : ℕ) by decide,← e,
    Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

set_option maxHeartbeats 1000000 in
private theorem selectLane (n i : ℕ) :
    (laneOnes n).testBit (13*i) = decide (i<n) := by
  have h := test (n := n) (i := i) (f := fun _ => 1)
    (fun _ => by decide) (show 0 < 13 by decide)
  rw [laneOnes_eq]
  simpa using h

set_option maxHeartbeats 1000000 in
theorem ofMaskCheck {p : Plan} (yes : maskCheck p = true) : Good p := by
  unfold maskCheck at yes
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨len,forward⟩,reverse⟩,pad⟩,mask⟩ := yes
  refine ⟨⟨len,?_,?_,?_⟩,?_⟩
  · rw [pad,laneOnes_eq]
    unfold bias pack
    rw [Finset.mul_sum]
    simp only [one_mul]
  · intro i h
    rw [forward] at h
    obtain ⟨x,hx,hn,hd,he⟩ := tileSound h
    exact ⟨x,he,hn,hx,hd⟩
  · intro i h
    rw [reverse] at h
    obtain ⟨y,hy,hn,hd,he⟩ := tileSound h
    exact ⟨y,by omega,hy,hd⟩
  · intro a lo hi
    rw [mask,Nat.testBit_xor,selectLane,selectLane]
    simp [show a < p.U+1 by omega,show ¬a<p.L by omega]

set_option maxHeartbeats 1000000 in
theorem good23 : Good plan23 := ofMaskCheck test23
set_option maxHeartbeats 1000000 in
theorem good32 : Good plan32 := ofMaskCheck test32

end SunPack
end

-- SunTerminal
section
namespace SunTerminal
open SunPack SunFour

set_option maxHeartbeats 1000000 in
def forLength (k : ℕ) : Plan := if k ≤ 32 then plan23 else plan32

set_option maxHeartbeats 1000000 in
def cutoff (k D₀ : ℕ) : ℕ :=
  let z := forLength k
  (z.U-z.L-2)*D₀/(k-1)

set_option maxHeartbeats 1000000 in
def terminal (k p D D₀ : ℕ) : Endgame :=
  let z := forLength k
  baseline z.d.F (k-1) p D z.L z.U (cutoff k D₀)

set_option maxHeartbeats 1000000 in
structure Space (k p D D₀ : ℕ) : Prop where
  bottom : 23 ≤ k
  top : k ≤ 49
  room : p+D+1 ≤ k-1
  start : (forLength k).lo ≤ D₀
  ordered : D₀ ≤ D
  bound : D₀ ≤ 10
  limit : D ≤ (forLength k).hi

end SunTerminal
end

-- SunBalance
section
namespace SunAffine

set_option maxHeartbeats 1000000 in
structure Site where
  i : ℕ
  F : ℕ
  lo : ℚ
  hi : ℚ

set_option maxHeartbeats 1000000 in
structure Step where
  x : Site
  y : Site
  L : ℚ
  U : ℚ
  ρ : ℚ
  a : ℚ
  b : ℚ

set_option maxHeartbeats 1000000 in
def InRange (s : Site) (z : ℚ) : Prop := s.lo ≤ z ∧ z ≤ s.hi

set_option maxHeartbeats 1000000 in
def left (m : Step) (s : Site) : ℚ := max (m.L - s.i) 0

set_option maxHeartbeats 1000000 in
def right (m : Step) (s : Site) : ℚ := max ((s.i : ℚ) - m.U) 0

set_option maxHeartbeats 1000000 in
def shortfall (m : Step) (z : ℚ) : ℚ := m.a*z + m.b

set_option maxHeartbeats 1000000 in
def lowCost (m : Step) (z w : ℚ) : ℚ :=
  left m m.x * shortfall m z + left m m.y * shortfall m w

set_option maxHeartbeats 1000000 in
def highCost (m : Step) (z w : ℚ) : ℚ :=
  right m m.x * shortfall m z + right m m.y * shortfall m w

set_option maxHeartbeats 1000000 in
structure Ideal (m : Step) (R B H z w : ℚ) : Prop where
  zfit : InRange m.x z
  wfit : InRange m.y w
  mass : z+w = R+2-m.ρ
  moment : m.x.i*z + m.y.i*w = B+m.x.i+m.y.i-H

set_option maxHeartbeats 1000000 in
theorem mixWeights {l u : ℚ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    ∃ r s : ℚ, 0 ≤ r ∧ 0 ≤ s ∧ r+s=1 ∧ r*l=s*u := by
  by_cases h : l+u = 0
  · exact ⟨1,0,by decide,le_rfl,by ring,by linarith only [hl,hu,h]⟩
  have d : 0 < l+u := lt_of_le_of_ne (add_nonneg hl hu) (Ne.symm h)
  refine ⟨u/(l+u),l/(l+u),div_nonneg hu d.le,div_nonneg hl d.le,?_,?_⟩
  · rw [← add_div, add_comm u, div_self h]
  · field_simp

set_option maxHeartbeats 1000000 in
theorem within {r s z w : ℚ} {i : Site} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : r+s = 1) (hz : InRange i z) (hw : InRange i w) :
    InRange i (r*z+s*w) := by
  constructor
  · have t := congrArg (fun c => c*i.lo) h
    linarith only [t,mul_le_mul_of_nonneg_left hz.1 hr,mul_le_mul_of_nonneg_left hw.1 hs]
  · have t := congrArg (fun c => c*i.hi) h
    linarith only [t,mul_le_mul_of_nonneg_left hz.2 hr,mul_le_mul_of_nonneg_left hw.2 hs]

set_option maxHeartbeats 1000000 in
private theorem blend {R B H J z w u v r s : ℚ} {m : Step}
    (hl : Ideal m R B H z w) (hu : Ideal m R B J u v)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r+s=1) :
    Ideal m R B (r*H+s*J) (r*z+s*u) (r*w+s*v) := by
  refine ⟨within hr hs h hl.zfit hu.zfit,within hr hs h hl.wfit hu.wfit,?_,?_⟩
  · calc
      _ = r*(z+w)+s*(u+v) := by ring
      _ = (r+s)*(R+2-m.ρ) := by rw [hl.mass,hu.mass]; ring
      _ = _ := by rw [h,one_mul]
  · calc
      _ = r*(m.x.i*z + m.y.i*w)+s*(m.x.i*u + m.y.i*v) := by ring
      _ = (r+s)*(B+m.x.i+m.y.i)-(r*H+s*J) := by rw [hl.moment,hu.moment]; ring
      _ = _ := by rw [h,one_mul]

set_option maxHeartbeats 1000000 in
private theorem mixCost (m : Step) {r s : ℚ} (z w u v : ℚ) (h : r+s=1) :
    lowCost m (r*z+s*u) (r*w+s*v) =
      r*lowCost m z w + s*lowCost m u v := by
  have e : ∀ z u, shortfall m (r*z+s*u) = r*shortfall m z+s*shortfall m u := by
    intro z u
    unfold shortfall
    calc
      _ = m.a*(r*z+s*u)+(r+s)*m.b := by rw [h,one_mul]
      _ = _ := by ring
  unfold lowCost
  rw [e z u,e w v]
  ring

set_option maxHeartbeats 1000000 in
theorem balance {R B : ℚ} {m : Step}
    (low : ∃ z w, Ideal m R B (m.L*m.ρ) z w)
    (high : ∃ z w, Ideal m R B (m.U*m.ρ) z w)
    (guard : ∀ H z w, Ideal m R B H z w →
      0 ≤ lowCost m z w ∧ 0 ≤ highCost m z w ∧
      lowCost m z w + highCost m z w ≤ (m.U-m.L)*m.ρ) :
    ∃ H z w, Ideal m R B H z w ∧
      lowCost m z w ≤ H-m.L*m.ρ ∧ highCost m z w ≤ m.U*m.ρ-H := by
  obtain ⟨z,w,hl⟩ := low
  obtain ⟨u,v,hu⟩ := high
  obtain ⟨l,_,_⟩ := guard _ _ _ hl
  obtain ⟨_,e,f⟩ := guard _ _ _ hu
  obtain ⟨r,s,hr,hs,h,hcost⟩ := mixWeights l
    (show 0 ≤ (m.U-m.L)*m.ρ-lowCost m u v by linarith only [e,f])
  have sol := blend hl hu hr hs h
  have eqn : lowCost m (r*z+s*u) (r*w+s*v) = r*(m.L*m.ρ)+s*(m.U*m.ρ)-m.L*m.ρ := by
    rw [mixCost m z w u v h]
    have one : (r+s)*(m.L*m.ρ) = m.L*m.ρ := by rw [h,one_mul]
    linarith only [hcost,one]
  obtain ⟨_,_,hgu⟩ := guard _ _ _ sol
  exact ⟨_,_,_,sol,eqn.le,by linarith only [eqn,hgu]⟩

set_option maxHeartbeats 1000000 in
structure Limits (m : Step) (A E d : ℚ) : Prop where
  lx : 0 ≤ m.x.lo
  ly : 0 ≤ m.y.lo
  slope : 0 ≤ m.a
  intercept : 0 ≤ m.b
  dist : 0 ≤ d
  dx : left m m.x + right m m.x ≤ d
  dy : left m m.y + right m m.y ≤ d
  err : m.a*(A+2-m.ρ)+2*m.b ≤ E
  fits : d*E ≤ (m.U-m.L)*m.ρ

set_option maxHeartbeats 1000000 in
private theorem shortBound {R B H z w A E d : ℚ} {m : Step}
    (lim : Limits m A E d) (hR : R ≤ A) (h : Ideal m R B H z w) :
    shortfall m z + shortfall m w ≤ E := by
  have r := mul_le_mul_of_nonneg_left hR lim.slope
  have eqn : m.a*(z+w) = m.a*(R+2-m.ρ) := by rw [h.mass]
  unfold shortfall
  linarith only [r,lim.err,eqn]

set_option maxHeartbeats 1000000 in
theorem budget {R B A E d : ℚ} {m : Step}
    (lim : Limits m A E d) (hR : R ≤ A) :
    ∀ H z w, Ideal m R B H z w →
      0 ≤ lowCost m z w ∧ 0 ≤ highCost m z w ∧
      lowCost m z w + highCost m z w ≤ (m.U-m.L)*m.ρ := by
  intro H z w h
  have hz : 0 ≤ shortfall m z :=
    add_nonneg (mul_nonneg lim.slope (lim.lx.trans h.zfit.1)) lim.intercept
  have hw : 0 ≤ shortfall m w :=
    add_nonneg (mul_nonneg lim.slope (lim.ly.trans h.wfit.1)) lim.intercept
  have x := mul_le_mul_of_nonneg_right lim.dx hz
  have y := mul_le_mul_of_nonneg_right lim.dy hw
  have sum := mul_le_mul_of_nonneg_left (shortBound lim hR h) lim.dist
  unfold lowCost highCost
  refine ⟨?_,?_,?_⟩
  · exact add_nonneg (mul_nonneg (le_max_right _ _) hz) (mul_nonneg (le_max_right _ _) hw)
  · exact add_nonneg (mul_nonneg (le_max_right _ _) hz) (mul_nonneg (le_max_right _ _) hw)
  · linarith only [x,y,sum,lim.fits]

set_option maxHeartbeats 1000000 in
def Net (m : Step) (s : Site) : Prop :=
  ∀ z, InRange s z → ∃ x : ℕ, 0 < x ∧ x ∣ s.F ∧ (x : ℚ) ≤ z ∧ z-x ≤ shortfall m z

set_option maxHeartbeats 1000000 in
private theorem charge {e t c : ℚ} (he : 0 ≤ e) (ht : e ≤ t) :
    c*e ≤ max c 0*t :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) he).trans
    (mul_le_mul_of_nonneg_left ht (le_max_right _ _))

set_option maxHeartbeats 1000000 in
def remMass (R : ℚ) (x y : ℕ) : ℚ := R+2-x-y

set_option maxHeartbeats 1000000 in
def remMoment (m : Step) (B : ℚ) (x y : ℕ) : ℚ :=
  B+m.x.i+m.y.i-m.x.i*(x : ℚ)-m.y.i*(y : ℚ)

set_option maxHeartbeats 1000000 in
theorem roundPair {R B A E d : ℚ} {m : Step}
    (lim : Limits m A E d) (hR : R ≤ A)
    (low : ∃ z w, Ideal m R B (m.L*m.ρ) z w)
    (high : ∃ z w, Ideal m R B (m.U*m.ρ) z w)
    (nx : Net m m.x) (ny : Net m m.y) :
    ∃ x y : ℕ, (0 < x ∧ x ∣ m.x.F) ∧ (0 < y ∧ y ∣ m.y.F) ∧
      m.ρ ≤ remMass R x y ∧ remMass R x y ≤ m.ρ+E ∧
      m.L * remMass R x y ≤ remMoment m B x y ∧
      remMoment m B x y ≤ m.U * remMass R x y := by
  obtain ⟨H,z,w,sol,lowOK,highOK⟩ := balance low high (budget lim hR)
  obtain ⟨x,px,dx,ex,tx⟩ := nx _ sol.zfit
  obtain ⟨y,py,dy,ey,ty⟩ := ny _ sol.wfit
  have fm : remMass R x y = m.ρ+(z-x)+(w-y) := by
    unfold remMass
    linarith only [sol.mass]
  have fz : remMoment m B x y = H+m.x.i*(z-x)+m.y.i*(w-y) := by
    unfold remMoment
    linarith only [sol.moment]
  refine ⟨x,y,⟨px,dx⟩,⟨py,dy⟩,?_,?_,?_,?_⟩
  · linarith only [fm,ex,ey]
  · linarith only [fm,tx,ty,shortBound lim hR sol]
  · rw [fm,fz]
    have xcost := charge (c := m.L-m.x.i) (sub_nonneg.mpr ex) tx
    have ycost := charge (c := m.L-m.y.i) (sub_nonneg.mpr ey) ty
    unfold lowCost left at lowOK
    linarith only [xcost,ycost,lowOK]
  · rw [fm,fz]
    have xcost := charge (c := (m.x.i : ℚ)-m.U) (sub_nonneg.mpr ex) tx
    have ycost := charge (c := (m.y.i : ℚ)-m.U) (sub_nonneg.mpr ey) ty
    unfold highCost right at highOK
    linarith only [xcost,ycost,highOK]

end SunAffine
end

-- SunCorners
section
namespace SunAffine

set_option maxHeartbeats 1000000 in
structure Region where
  minMass : ℚ
  cap : ℕ
  low : ℚ
  high : ℚ

set_option maxHeartbeats 1000000 in
def Inside (f : Region) (R B : ℕ) : Prop :=
  f.minMass ≤ R ∧ R ≤ f.cap ∧ f.low*R ≤ B ∧ (B : ℚ) ≤ f.high*R

set_option maxHeartbeats 1000000 in
def Corners (f : Region) (m : Step) (H : ℚ) : Prop :=
  (∃ z w, Ideal m f.minMass (f.low*f.minMass) H z w) ∧
  (∃ z w, Ideal m f.cap (f.low*f.cap) H z w) ∧
  (∃ z w, Ideal m f.minMass (f.high*f.minMass) H z w) ∧
  (∃ z w, Ideal m f.cap (f.high*f.cap) H z w)

set_option maxHeartbeats 1000000 in
private theorem span {m : Step} {X Y t H p q a b : ℚ}
    (hx : X ≤ t) (hy : t ≤ Y)
    (A : ∃ z w, Ideal m (p*X+q) (a*X+b) H z w)
    (B : ∃ z w, Ideal m (p*Y+q) (a*Y+b) H z w) :
    ∃ z w, Ideal m (p*t+q) (a*t+b) H z w := by
  obtain ⟨z,w,hl⟩ := A
  obtain ⟨u,v,hu⟩ := B
  obtain ⟨r,s,hr,hs,h,he⟩ := mixWeights (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have dist : r*X+s*Y = t := by
    have e : (r+s)*t = t := by rw [h,one_mul]
    linarith only [e,he]
  refine ⟨_,_,within hr hs h hl.zfit hu.zfit,within hr hs h hl.wfit hu.wfit,?_,?_⟩
  · calc
      _ = r*(z+w)+s*(u+v) := by ring
      _ = p*(r*X+s*Y)+(r+s)*(q+2-m.ρ) := by rw [hl.mass,hu.mass]; ring
      _ = _ := by rw [dist,h]; ring
  · calc
      _ = r*(m.x.i*z + m.y.i*w)+s*(m.x.i*u + m.y.i*v) := by ring
      _ = a*(r*X+s*Y)+(r+s)*(b+m.x.i+m.y.i-H) := by rw [hl.moment,hu.moment]; ring
      _ = _ := by rw [dist,h]; ring

set_option maxHeartbeats 1000000 in
theorem targets {f : Region} {m : Step} {H : ℚ} {R B : ℕ}
    (c : Corners f m H) (s : Inside f R B) :
    ∃ z w, Ideal m R B H z w := by
  have line : ∀ t : ℚ, (∃ z w, Ideal m f.minMass (t*f.minMass) H z w) →
      (∃ z w, Ideal m f.cap (t*f.cap) H z w) → ∃ z w, Ideal m R (t*R) H z w := by
    intro t u v
    have hi : (R : ℚ) ≤ f.cap := by exact_mod_cast s.2.1
    simpa only [one_mul,add_zero] using
      span (m := m) (p := 1) (q := 0) (a := t) (b := 0) (H := H) s.1 hi
        (by simpa only [one_mul,add_zero] using u) (by simpa only [one_mul,add_zero] using v)
  obtain ⟨a,b,c,d⟩ := c
  simpa only [zero_mul,zero_add,one_mul,add_zero] using
    span (m := m) (p := 0) (q := R) (a := 1) (b := 0) (H := H) s.2.2.1 s.2.2.2
      (by simpa only [zero_mul,zero_add,one_mul,add_zero] using line f.low a b)
      (by simpa only [zero_mul,zero_add,one_mul,add_zero] using line f.high c d)

end SunAffine
end

-- SunMove
section
namespace SunAffine

set_option maxHeartbeats 1000000 in
structure Move where
  step : Step
  E : ℚ
  d : ℚ
  nextMin : ℚ
  nextCap : ℕ

set_option maxHeartbeats 1000000 in
def Move.dest (t : Move) : Region :=
  ⟨t.nextMin,t.nextCap,t.step.L,t.step.U⟩

set_option maxHeartbeats 1000000 in
structure Legal (f : Region) (t : Move) : Prop where
  limits : Limits t.step f.cap t.E t.d
  low : Corners f t.step (t.step.L*t.step.ρ)
  high : Corners f t.step (t.step.U*t.step.ρ)
  nx : Net t.step t.step.x
  ny : Net t.step t.step.y
  positive : 0 ≤ t.step.ρ
  moment : 0 ≤ t.step.L
  under : t.nextMin ≤ t.step.ρ
  over : t.step.ρ+t.E < t.nextCap+1

set_option maxHeartbeats 1000000 in
private theorem residual {X Y : ℕ} {z : ℚ} (he : (X : ℚ)-Y=z) (hz : 0 ≤ z) :
    ∃ b : ℕ, X=Y+b ∧ (b : ℚ)=z := by
  have u : (Y : ℚ) ≤ X := by linarith only [he,hz]
  have v : Y ≤ X := by exact_mod_cast u
  refine ⟨X-Y,by omega,?_⟩
  rw [Nat.cast_sub v,he]

set_option maxHeartbeats 1000000 in
theorem advance {f : Region} {t : Move} {R B : ℕ}
    (h : Legal f t) (s : Inside f R B) :
    ∃ x y r b : ℕ, (0 < x ∧ x ∣ t.step.x.F) ∧ (0 < y ∧ y ∣ t.step.y.F) ∧
      R+2=x+y+r ∧ B+t.step.x.i+t.step.y.i=t.step.x.i*x+t.step.y.i*y+b ∧
      Inside t.dest r b := by
  have hR : (R : ℚ) ≤ f.cap := by exact_mod_cast s.2.1
  obtain ⟨x,y,dx,dy,lo,hi,lower,upper⟩ :=
    roundPair h.limits hR (targets h.low s) (targets h.high s) h.nx h.ny
  have pos := h.positive.trans lo
  have nr : ((R+2 : ℕ) : ℚ) - ((x+y : ℕ) : ℚ) = remMass R x y := by
    unfold remMass
    push_cast
    ring
  have nb : ((B+t.step.x.i+t.step.y.i : ℕ) : ℚ) -
      ((t.step.x.i*x+t.step.y.i*y : ℕ) : ℚ) = remMoment t.step B x y := by
    unfold remMoment
    push_cast
    ring
  obtain ⟨r,er,cr⟩ := residual nr pos
  obtain ⟨b,eb,cb⟩ := residual nb ((mul_nonneg h.moment pos).trans lower)
  rw [← cr] at lo hi lower upper
  rw [← cb] at lower upper
  refine ⟨x,y,r,b,dx,dy,er,eb,h.under.trans lo,?_,lower,upper⟩
  have ceiling : r < t.nextCap+1 := by exact_mod_cast hi.trans_lt h.over
  exact Nat.le_of_lt_succ ceiling

end SunAffine
end

-- SunMidBlock
section
namespace SunMiddle
open SunTotals SunBlock SunAffine SunFour

set_option maxHeartbeats 1000000 in
def slots (f : Endgame) : List Move → List Slot
  | [] => [⟨f.p,f.F,0⟩,⟨f.p+1,f.F,0⟩,⟨f.p+f.D,f.F,0⟩,⟨f.p+f.D+1,f.F,0⟩]
  | t::ts => ⟨t.step.x.i,t.step.x.F,1⟩ :: ⟨t.step.y.i,t.step.y.F,1⟩ :: slots f ts

set_option maxHeartbeats 1000000 in
def Valid (K : ℕ) (f : Endgame) : Region → List Move → Prop
  | a, [] => a.cap ≤ f.N ∧ a.high ≤ K
  | a, t::ts => Legal a t ∧ Valid K f t.dest ts

set_option maxHeartbeats 1000000 in
def Matches (ss : List Slot) (xs : List Row) : Prop :=
  xs.map Prod.fst = ss.map Slot.site ∧
    ∀ i x, (i,x) ∈ xs → ∃ s ∈ ss, i=s.site ∧ 0 < x ∧ x ∣ s.modulus

set_option maxHeartbeats 1000000 in
private theorem push {ss : List Slot} {xs : List Row} {i x F n : ℕ}
    (h : 0 < x ∧ x ∣ F) (a : Matches ss xs) :
    Matches (⟨i,F,n⟩::ss) ((i,x)::xs) := by
  refine ⟨by simp only [List.map_cons,a.1],?_⟩
  intro j y hj
  rcases List.mem_cons.mp hj with e | g
  · cases e
    exact ⟨_,List.mem_cons_self,rfl,h⟩
  · obtain ⟨s,hs,w⟩ := a.2 _ _ g
    exact ⟨s,List.mem_cons_of_mem _ hs,w⟩

set_option maxHeartbeats 1000000 in
theorem construct {K R B : ℕ} {f : Endgame} {a : Region} {ts : List Move}
    (ok : Ready f K) (table : Local f)
    (plan : Valid K f a ts) (s : Inside a R B) :
    ∃ xs : List Row, Matches (slots f ts) xs ∧
      mass xs = mass (base (slots f ts)) + f.T + R ∧
      moment xs = moment (base (slots f ts)) + f.Z + B := by
  induction ts generalizing a R B with
  | nil =>
    obtain ⟨hn,hk⟩ := plan
    have hB : B ≤ K*R := by
      have top := s.2.2.2.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg R))
      exact_mod_cast top
    obtain ⟨u,x,v,y,hu,hx,hv,hy,me,mo⟩ := correctLocal ok table (s.2.1.trans hn) hB
    refine ⟨[(f.p,u),(f.p+1,x),(f.p+f.D,v),(f.p+f.D+1,y)],?_,?_,?_⟩
    · exact push hu (push hx (push hv (push hy ⟨rfl,by simp⟩)))
    · simp only [slots,base,mass]
      omega
    · simp only [slots,base,moment,Nat.mul_zero]
      omega
  | cons t ts ih =>
    obtain ⟨h,next⟩ := plan
    obtain ⟨x,y,r,b,dx,dy,em,ez,inside⟩ := advance h s
    obtain ⟨ys,fit,me,mo⟩ := ih next inside
    refine ⟨(t.step.x.i,x)::(t.step.y.i,y)::ys,push dx (push dy fit),?_,?_⟩
    · simp only [slots,base,mass]
      omega
    · simp only [slots,base,moment,Nat.mul_one]
      omega

set_option maxHeartbeats 1000000 in
private theorem totals (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧ moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons x xs ih =>
    obtain ⟨i,t⟩ := x
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

set_option maxHeartbeats 1000000 in
theorem build {k n r G R B : ℕ} {f : Endgame} {a : Region} {ts : List Move}
    (fixed : List Row) (hr : 0 < r)
    (ok : Ready f (k-1)) (table : Local f)
    (plan : Valid (k-1) f a ts) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (slots f ts).map Slot.site).Perm (List.range k))
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (flex : ∀ s ∈ slots f ts, ∀ i : Fin k, i.val=s.site →
      s.modulus ∣ Nat.lcm G (cap i))
    (guarded : Protected k r fixed)
    (small : mass fixed + mass (base (slots f ts)) + f.T + R ≤ (k-1).factorial)
    (target : (mass fixed + mass (base (slots f ts)) + f.T + R) * r +
      (moment fixed + moment (base (slots f ts)) + f.Z + B) = n) :
    Block k n G := by
  obtain ⟨xs,fit,me,mo⟩ := construct ok table plan initial
  have p : ((fixed++xs).map Prod.fst).Perm (List.range k) := by
    rw [List.map_append,fit.1]
    exact perm
  have apart := (List.nodup_append.mp (perm.nodup_iff.mpr List.nodup_range)).2.2
  obtain ⟨c,mem,pin,hm,hb⟩ := SunLayout.vector p
  rw [(totals fixed xs).1,me,← Nat.add_assoc,← Nat.add_assoc] at hm
  rw [(totals fixed xs).2,mo,← Nat.add_assoc,← Nat.add_assoc] at hb
  refine ⟨r,hr,c,?_,?_,hm.trans_le small,by rw [hm,hb,target]⟩
  · intro i
    rcases List.mem_append.mp (mem i) with h | h
    · obtain ⟨pos,dvd⟩ := already i _ h
      exact ⟨pos,Or.inl dvd⟩
    · obtain ⟨u,hu,eq,pos,dvd⟩ := fit.2 _ _ h
      refine ⟨pos,Or.inr (Or.inl ⟨dvd_trans dvd (flex u hu i eq),?_⟩)⟩
      intro z hz zk
      obtain ⟨j,hj,x,hx,_⟩ := guarded z hz zk
      refine ⟨j,?_,hj i⟩
      intro e
      apply apart j.val (List.mem_map.mpr ⟨(j.val,x),hx,rfl⟩)
        u.site (List.mem_map.mpr ⟨u,hu,rfl⟩)
      exact (congrArg Fin.val e).trans eq
  · intro z hz zk
    obtain ⟨j,hj,x,hx,dvd⟩ := guarded z hz zk
    refine ⟨j,hj,?_⟩
    rw [pin j x (List.mem_append_left _ hx)]
    exact dvd

end SunMiddle
end

-- SunBase
section
namespace SunExact
open Finset
def G (k : ℕ) : ℕ :=
  Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id)

def BlockAt (k : ℕ) : Prop := ∀ n : ℕ, k.factorial ≤ n →
    SunBlock.Block k n (G k)

end SunExact
end

-- SunMidReady
section
namespace SunMiddle
open SunFour SunTerminal SunBlock SunAffine SunTotals

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem supports {k : ℕ} (lo : 23 ≤ k) (hi : k ≤ 49) :
    (forLength k).d.F ∣ SunExact.G k := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def Fits (k : ℕ) (s : Site) : Prop :=
  ∀ i : Fin k, i.val=s.i → s.F ∣ Nat.lcm (SunExact.G k) (cap i)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def Free (k : ℕ) (ts : List Move) : Prop :=
  ∀ t ∈ ts, Fits k t.step.x ∧ Fits k t.step.y

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem allFree {k p D D₀ : ℕ} {ts : List Move}
    (s : Space k p D D₀) (free : Free k ts) :
    ∀ b ∈ slots (terminal k p D D₀) ts, ∀ i : Fin k, i.val=b.site →
      b.modulus ∣ Nat.lcm (SunExact.G k) (cap i) := by
  have f : (terminal k p D D₀).F ∣ SunExact.G k := supports s.bottom s.top
  induction ts with
  | nil =>
    intro b hb i _
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> exact f.trans (Nat.dvd_lcm_left _ _)
  | cons t ts ih =>
    obtain ⟨x,y⟩ := free t List.mem_cons_self
    intro b hb i eq
    simp only [slots,List.mem_cons] at hb
    rcases hb with rfl | rfl | ht
    · exact x i eq
    · exact y i eq
    · exact ih (fun u hu => free u (List.mem_cons_of_mem _ hu)) b ht i eq

end SunMiddle
end

-- SunIndependent
section

end

-- SunDefects
section
open Finset
namespace SunDefects

theorem truncated {α : Type*} (s : Finset α) (f : α → ℕ) (b : ℕ) :
    (∑ i ∈ s, (f i-b)) ≤ (∑ i ∈ s, f i)-b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    omega

theorem generic {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ} (x : α → ℕ)
    (hm : M ≠ 0) (hx : ∀ i, x i ≠ 0) (hd : M ∣ ∏ i, x i) :
    (∏ i, M / Nat.gcd M (∏ j ∈ univ.erase i, x j)) ∣ M := by
  let W := ∏ i, x i
  let w := fun i => ∏ j ∈ univ.erase i, x j
  let g := fun i => Nat.gcd M (w i)
  let d := fun i => M / g i
  have hw (i) : w i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hx j)
  have hp : W ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hx j)
  have hg (i) : g i ≠ 0 := Nat.gcd_ne_zero_left hm
  have eq (i) : d i * g i = M := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hn (i) : d i ≠ 0 := by
    intro h
    exact hm ((eq i).symm.trans (by rw [h,zero_mul]))
  change (∏ i, d i) ∣ M
  apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)) hm).mp
  intro p
  have low : M.factorization p ≤ W.factorization p :=
    (Nat.factorization_le_iff_dvd hm hp).mpr hd p
  let excess := W.factorization p-M.factorization p
  have each (i) : (d i).factorization p = (x i).factorization p - excess := by
    have e : x i * w i = W := Finset.mul_prod_erase _ x (mem_univ i)
    have e1 := congrArg (fun a : ℕ => a.factorization p) e
    have e2 := congrArg (fun a : ℕ => a.factorization p) (eq i)
    rw [Nat.factorization_mul (hx _) (hw _),Finsupp.add_apply] at e1
    rw [Nat.factorization_mul (hn _) (hg _),Finsupp.add_apply] at e2
    have e3 : (g i).factorization p = min (M.factorization p) ((w i).factorization p) := by
      dsimp only [g]
      rw [Nat.factorization_gcd hm (hw i), Finsupp.inf_apply]
    dsimp only [excess]
    omega
  rw [Nat.factorization_prod_apply (fun i _ => hn i)]
  simp_rw [each]
  refine (truncated univ (fun i => (x i).factorization p) excess).trans ?_
  rw [← Nat.factorization_prod_apply (fun i _ => hx i)]
  change W.factorization p - (W.factorization p - M.factorization p) ≤ M.factorization p
  omega

def loss {k : ℕ} (r : ℕ) (i : Fin k) : ℕ :=
  (k-1).factorial / SunBlock.available r i

theorem product {k r : ℕ} (hr : 0 < r) :
    (∏ i : Fin k, loss r i) ∣ (k-1).factorial := by
  apply generic (fun i : Fin k => r+i.val) (Nat.factorial_ne_zero _)
    (fun i => (Nat.add_pos_left hr _).ne')
  rw [Fin.prod_univ_eq_prod_range (fun i => r + i), ← Nat.ascFactorial_eq_prod_range]
  exact dvd_trans (Nat.factorial_dvd_factorial (Nat.sub_le k 1))
    (r.factorial_dvd_ascFactorial k)

theorem cap_dvd {k r : ℕ} (i : Fin k) : SunBlock.cap i ∣ SunBlock.available r i := by
  refine Nat.dvd_gcd ?_ (OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1.slotCap_dvd_W i)
  have e : Nat.choose (k-1) i.val * i.val.factorial * (k-1-i.val).factorial = (k-1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [mul_assoc] at e
  exact ⟨Nat.choose (k-1) i.val,by rw [mul_comm]; exact e.symm⟩

end SunDefects
end

-- PrimeBound
section
namespace SunPrimeBound
open Nat Finset

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def over (n : ℕ) : ℕ :=
  if n ≤ 60 ∨ n.gcd (Nat.factorial 60) = 1 then 1 else 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
private theorem bound_next (n : ℕ) :
    (n+1).primeCounting ≤ n.primeCounting + over (n+1) := by
  simp only [← primesLE_card_eq_primeCounting, primesLE_succ]
  split
  next hp =>
    rw [Finset.card_insert_of_notMem (Nat.notMem_primesLE n)]
    have h : n+1 ≤ 60 ∨ (n+1).gcd (Nat.factorial 60) = 1 := by
      by_cases hn : n+1 ≤ 60
      · exact Or.inl hn
      · exact Or.inr (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one
    simp only [over, if_pos h, le_refl]
  next => exact Nat.le_add_right _ _

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, b, c => decide (b ≤ c)
  | r+1, a, b, c =>
    let b' := b + over (a+1)
    decide (a+1 < 4096 ∨ 25*b' ≤ 4*(a+1)) && scan r (a+1) b' c

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem scan_ok {r a b c : ℕ} (test : scan r a b c = true)
    (hb : a.primeCounting ≤ b) :
    (a+r).primeCounting ≤ c ∧
      ∀ n, a < n → n ≤ a+r → 4096 ≤ n → 25*n.primeCounting ≤ 4*n := by
  induction r generalizing a b with
  | zero =>
    simp only [scan, decide_eq_true_eq] at test
    exact ⟨hb.trans test,by intros; omega⟩
  | succ r ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at test
    have step := (bound_next a).trans (Nat.add_le_add_right hb (over (a+1)))
    obtain ⟨endpt,rest⟩ := ih test.2 step
    rw [show a+r.succ = a+1+r by omega]
    refine ⟨endpt,?_⟩
    intro n hlo hhi hn
    by_cases he : n = a+1
    · subst n
      omega
    · exact rest n (by omega) hhi hn

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def boxes : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | c :: cs, a, b => scan 256 a b c && boxes cs (a+256) c

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem boxes_ok {cs : List ℕ} {a b : ℕ} (h : boxes cs a b = true)
    (hb : a.primeCounting ≤ b) :
    ∀ n, a < n → n ≤ a+256*cs.length → 4096 ≤ n → 25*n.primeCounting ≤ 4*n := by
  induction cs generalizing a b with
  | nil => simp only [List.length_nil]; intros; omega
  | cons c cs ih =>
    simp only [boxes, Bool.and_eq_true] at h
    obtain ⟨endpt,before⟩ := scan_ok h.1 hb
    intro n hlo hhi hn
    rw [List.length_cons] at hhi
    by_cases le : n ≤ a+256
    · exact before n hlo le hn
    · exact ih h.2 endpt n (by omega) (by omega) hn

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def cs : List ℕ := [97, 140, 178, 215, 250, 285, 321, 352, 385, 418, 452, 482, 511, 545, 576, 609, 640, 671, 701, 738, 764, 798, 835, 865, 902, 930, 967, 996, 1027, 1063, 1096, 1128, 1160, 1193, 1225, 1261, 1297, 1328, 1362, 1395, 1427, 1461, 1495, 1528, 1560, 1589, 1626, 1661, 1696, 1729, 1764, 1797, 1828, 1860, 1896, 1927, 1962, 1996, 2030, 2068, 2100, 2135, 2171, 2203]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem range_check : boxes cs 0 0 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem base {n : ℕ} (lo : 4096 ≤ n) (hi : n ≤ 16384) :
    25*n.primeCounting ≤ 4*n := by
  have h : cs.length = 64 := by decide
  exact boxes_ok range_check (by simp) n (by omega) (by rw [h]; omega) lo

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem upper_half {n : ℕ} (h : 16384 ≤ n) :
    13*(n.primeCounting - ((n+1)/2).primeCounting) ≤ n := by
  let m := (n+1)/2
  let s := primesLE n \ primesLE m
  have hm : m ≤ n := by unfold m; omega
  have lower : (2^13)^s.card ≤ ∏ p ∈ s, p := by
    calc
      _ = ∏ _p ∈ s, (2^13 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ s, p := by
        refine Finset.prod_le_prod (by intros; omega) ?_
        intro p hp
        simp only [s, Finset.mem_sdiff, Nat.mem_primesLE, m] at hp
        by_contra small
        exact hp.2 ⟨by omega,hp.1.2⟩
  have dvd : (∏ p ∈ s, p) ∣ Nat.choose n m := by
    refine Finset.prod_primes_dvd _ (fun _ hp =>
      (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).prime) ?_
    intro p hp
    simp only [s, Finset.mem_sdiff, Nat.mem_primesLE] at hp
    have pgt : m < p := by
      by_contra hn
      exact hp.2 ⟨by omega,hp.1.2⟩
    exact hp.1.2.dvd_choose pgt (by unfold m at *; omega) hp.1.1
  have pow := lower.trans ((Nat.le_of_dvd (Nat.choose_pos hm) dvd).trans
    (Nat.choose_le_two_pow n m))
  have card : s.card = n.primeCounting - m.primeCounting := by
    rw [show s = primesLE n \ primesLE m from rfl, Finset.card_sdiff_of_subset
      (Nat.primesLE_mono hm), primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting]
  rw [← pow_mul, card] at pow
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp pow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem main (n : ℕ) (h : 4096 ≤ n) : 25*n.primeCounting ≤ 4*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 16384
    · exact base h small
    have a := upper_half (n := n) (by omega)
    have b := ih ((n+1)/2) (by omega) (by omega)
    omega

end SunPrimeBound
end

-- SunOwners
section
open Finset
namespace SunStart

def owners {k : ℕ} (J : ℕ → Fin k) : Finset (Fin k) := k.primesBelow.image J

def payment {k : ℕ} (J : ℕ → Fin k) (i : Fin k) : ℕ :=
  ∏ p ∈ k.primesBelow with J p = i, p ^ (SunBlock.cap i).factorization p

theorem cap_pos {k : ℕ} (i : Fin k) : 0 < SunBlock.cap i :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem partial_prod (s : Finset ℕ) {m : ℕ} (h : 0 < m) :
    (∏ p ∈ s, p^m.factorization p) ∣ m := by
  let t := s ∪ m.primeFactors
  have sub : m.primeFactors ⊆ t := subset_union_right
  have hprod : ∏ p ∈ t, p ^ m.factorization p = m := by
    calc
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        apply (Finset.prod_subset sub _).symm
        intro p _ hout
        have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hout
        simp [hz]
      _ = m := (Nat.prod_primeFactors_pow_factorization h.ne').symm
  exact (Finset.prod_dvd_prod_of_subset s t (fun p => p ^ m.factorization p)
    subset_union_left).trans hprod.dvd

theorem pay_cap {k : ℕ} (J : ℕ → Fin k) (i : Fin k) :
    payment J i ∣ SunBlock.cap i := partial_prod _ (cap_pos i)

theorem pay_pos {k : ℕ} (J : ℕ → Fin k) (i : Fin k) : 0 < payment J i := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1).pos _

theorem pay_max {k : ℕ} (J : ℕ → Fin k) {p : ℕ} (hp : p.Prime) (h : p < k) :
    p ^ (SunBlock.cap (J p)).factorization p ∣ payment J (J p) :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨h,hp⟩, rfl⟩)

theorem cap_budget {k : ℕ} (i : Fin k) : SunBlock.cap i ∣ (k-1).factorial :=
  (SunDefects.cap_dvd (r := 1) i).trans (Nat.gcd_dvd_left _ _)

theorem pay_product {k : ℕ} (J : ℕ → Fin k) :
    (∏ i ∈ owners J, payment J i) ∣ (k-1).factorial := by
  let f := fun p : ℕ => p ^ (SunBlock.cap (J p)).factorization p
  have e : (∏ i ∈ owners J, payment J i) = ∏ p ∈ k.primesBelow, f p := by
    rw [← Finset.prod_fiberwise_of_maps_to
      (show ∀ p ∈ k.primesBelow, J p ∈ owners J from fun p hp => mem_image_of_mem J hp) f]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro p hp
    dsimp only [f]
    rw [(mem_filter.mp hp).2]
  rw [e]
  apply dvd_trans _ (partial_prod k.primesBelow (Nat.factorial_pos (k-1)))
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  exact pow_dvd_pow p
    ((Nat.factorization_le_iff_dvd (cap_pos (J p)).ne' (Nat.factorial_ne_zero _)).mpr
      (cap_budget (J p)) p)

theorem pay_odd {k : ℕ} (J : ℕ → Fin k) {i : Fin k} (ne : J 2 ≠ i) :
    ¬2 ∣ payment J i := by
  intro hd
  obtain ⟨p,hp,d⟩ := Nat.prime_two.prime.exists_mem_finset_dvd hd
  obtain ⟨prime,pay⟩ := mem_filter.mp hp
  have e : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow d
  have t := (Nat.dvd_prime (Nat.prime_of_mem_primesBelow prime)).mp e
  rcases t with h|h
  · omega
  · exact ne (by rw [h]; exact pay)

theorem pay_small {k : ℕ} (J : ℕ → Fin k) {i : Fin k} (ne : J 2 ≠ i) :
    payment J i ≤ (k-1).factorial / 2^((k-1).factorial.factorization 2) := by
  apply (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < (2:ℕ)) _)).mpr
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  exact (Nat.prime_two.coprime_pow_of_not_dvd (pay_odd J ne)).mul_dvd_of_dvd_of_dvd
    ((pay_cap J i).trans (cap_budget i)) (Nat.ordProj_dvd _ _)

theorem owner_count {k : ℕ} (J : ℕ → Fin k) : (owners J).card ≤ k.primeCounting := by
  refine Finset.card_image_le.trans ?_
  rw [Nat.primesBelow_card_eq_primeCounting',← Nat.primeCounting_sub_one]
  exact Nat.monotone_primeCounting (Nat.sub_le _ _)

end SunStart
end

-- SunStartAPI
section
namespace SunStart

def Selection (k n : ℕ) : Prop :=
  ∀ ell : ℕ, 2^ell ≤ k → k < 2^(ell+1) → ∀ s : ℕ, 0 < s →
    (31 : ℕ).factorial ∣ s → s ≤ (k-1).factorial →
    ∃ r q : ℕ, ∃ fixed : List SunTotals.Row,
      0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      (fixed.map Prod.fst).Nodup ∧ (∀ x ∈ fixed, x.1 < k) ∧ 25*fixed.length ≤ 4*k ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i) ∧
      SunBlock.Protected k r fixed ∧
      (let h := k/2-1-2^(ell+1)/32
       let M := (k-1).factorial
       SunTotals.mass fixed ≤ max (h.factorial*(k-1-h).factorial)
         (M / 2^(M.factorization 2)) + k*Nat.sqrt M)

end SunStart
end

-- SunCircle
section
namespace SunStart
open Finset

theorem circle (n L : ℕ) (hl : 0 < L) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 31 ∧ ∃ b : ℕ,
      q*n ≤ b*(32*L)+L ∧ b*(32*L) ≤ q*n+L := by
  let D := 32*L
  let v := fun i : ℕ => i*n % D
  let a := fun i : ℕ => i*n / D
  have decomp (i) : v i + a i * D = i*n := by
    rw [Nat.mul_comm (a i) D]
    exact Nat.mod_add_div _ _
  have inside (i j : ℕ) (e : v i / L = v j / L) : v i ≤ v j + L := by
    have a1 := Nat.mod_add_div (v i) L
    have a2 := Nat.mod_add_div (v j) L
    have a3 := Nat.mod_lt (v i) hl
    rw [e] at a1
    omega
  by_contra! no
  let bin := fun i : ℕ => v i / L
  have map : Set.MapsTo bin (↑(Icc (1:ℕ) 31)) (↑(Icc (1:ℕ) 30)) := by
    intro i h
    obtain ⟨ih,iu⟩ := Finset.mem_Icc.mp h
    have l : L < v i := by
      by_contra! e
      have j := no i ih iu (a i)
      have := decomp i
      change (i*n ≤ a i*D+L → i*n+L < a i*D) at j
      omega
    have u : v i < 31 * L := by
      by_contra! e
      have j := no i ih iu (a i + 1)
      have := decomp i
      have sub : v i < D := Nat.mod_lt _ (by dsimp [D]; omega)
      change (i*n ≤ (a i+1)*D+L → i*n+L < (a i+1)*D) at j
      rw [Nat.add_mul, Nat.one_mul] at j
      have hd : D = 32*L := rfl
      omega
    apply Finset.mem_Icc.mpr
    constructor
    · exact (Nat.le_div_iff_mul_le hl).mpr (by omega)
    · have h' := (Nat.div_lt_iff_lt_mul hl).mpr u
      exact Nat.le_of_lt_succ h'
  have clash (i j : ℕ) (hij : j < i) (hu : i ≤ 31) (e : bin i = bin j) : False := by
    have left := inside i j e
    have right := inside j i e.symm
    have e1 := decomp i
    have e2 := decomp j
    have le : a j ≤ a i := Nat.div_le_div_right (Nat.mul_le_mul_right n hij.le)
    have t := no (i-j) (by omega) (by omega) (a i - a j)
    change ((i-j)*n ≤ (a i-a j)*D+L → (i-j)*n+L < (a i-a j)*D) at t
    rw [Nat.sub_mul,Nat.sub_mul] at t
    omega
  obtain ⟨i,hi,j,hj,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show (Icc (1:ℕ) 30).card < (Icc (1:ℕ) 31).card by decide) map
  rcases lt_or_gt_of_ne ne with h|h
  · exact clash j i h (Finset.mem_Icc.mp hj).2 e.symm
  · exact clash i j h (Finset.mem_Icc.mp hi).2 e

end SunStart
end

-- SunPosition
section
namespace SunStart

theorem scale {B s : ℕ} (n : ℕ) (hb : 32 ∣ B) (pb : 0 < B)
    (ps : 0 < s) (div : (31 : ℕ).factorial ∣ s) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ 31 ∧ 0 < s/q ∧ s/q ≤ s ∧
      n ≤ b*B*(s/q)+(B/32)*(s/q) ∧ b*B*(s/q) ≤ n+(B/32)*(s/q) := by
  have fac := Nat.mul_div_cancel' hb
  have pos : 0 < B/32 := by omega
  obtain ⟨q,hl,hu,b,left,right⟩ := circle n ((B/32)*s) (Nat.mul_pos pos ps)
  have qd : q ∣ s := (Nat.dvd_factorial hl hu).trans div
  have qs := Nat.mul_div_cancel' qd
  have h : 0 < s/q := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at qs
    omega
  rw [← Nat.mul_assoc 32, fac] at left right
  refine ⟨q,b,hl,hu,h,Nat.div_le_self _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q*n ≤ b*(B*s)+(B/32)*s := left
      _ = b*(B*(q*(s/q)))+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q * (b*B*(s/q)) = b*(B*(q*(s/q))) := by ring
      _ = b*(B*s) := by rw [qs]
      _ ≤ q*n+(B/32)*s := right
      _ = q*n+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring

theorem round_start {n k S : ℕ} (hs : 0 < S) (hk : 3 ≤ k) (target : k*S ≤ n) :
    ∃ r : ℕ, 0 < r ∧ (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S := by
  let x := 2*n+S-k*S
  let r := x/(2*S)
  have e := Nat.mod_add_div x (2*S)
  have v := Nat.mod_lt x (show 0 < 2*S by omega)
  have u : 3*S ≤ k*S := Nat.mul_le_mul_right _ hk
  have b : 0 < r := (Nat.le_div_iff_mul_le (show 0 < 2*S by omega)).mpr
    (by dsimp [x]; omega)
  have h : x = 2*n+S-k*S := rfl
  change x % (2*S) + 2*S*r = x at e
  rw [show 2*S*r=2*r*S by ring] at e
  refine ⟨r,b,?_,?_⟩
  · rw [Nat.sub_mul,Nat.add_mul,Nat.one_mul]
    omega
  · rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega

def Central {k : ℕ} (r B : ℕ) (h : ℕ) (j : Fin k) : Prop :=
  h ≤ j.val ∧ h ≤ k-1-j.val ∧ B ∣ r+j.val

theorem central {n k S B r b : ℕ} (hs : 0 < S) (hk : 50 ≤ k) (hb : B ≤ 2*k)
    (lo : (2*r+k-1)*S ≤ 2*n) (hi : 2*n ≤ (2*r+k+1)*S)
    (left : n ≤ b*B*S+(B/32)*S) (right : b*B*S ≤ n+(B/32)*S) :
    ∃ j : Fin k, Central r B (k/2-1-B/32) j := by
  have a : 2*r+k-1 ≤ 2*(b*B)+2*(B/32) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2]
    omega
  have c : 2*(b*B) ≤ 2*r+k+1+2*(B/32) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2]
    omega
  refine ⟨⟨b*B-r,by omega⟩,?_,?_,?_⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp
    rw [Nat.add_sub_of_le (show r ≤ b*B by omega)]
    exact dvd_mul_left _ _

theorem position {k n s ell : ℕ} (hk : 50 ≤ k) (hn : k.factorial ≤ n)
    (low : 2^ell ≤ k) (high : k < 2^(ell+1)) (ps : 0 < s)
    (div : (31 : ℕ).factorial ∣ s) (lim : s ≤ (k-1).factorial) :
    ∃ r q : ℕ, 0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      ∃ j : Fin k, Central r (2^(ell+1)) (k/2-1-2^(ell+1)/32) j := by
  have he : 5 ≤ ell+1 := by
    by_contra! f
    have h : 2^(ell+1) ≤ (2:ℕ)^5 := Nat.pow_le_pow_right (by decide) f.le
    omega
  have hb : 32 ∣ (2:ℕ)^(ell+1) := pow_dvd_pow 2 he
  obtain ⟨q,b,ql,qu,h,p,left,right⟩ := scale n hb (pow_pos (by decide) _) ps div
  have hl : k*(s/q) ≤ n := by
    apply (Nat.mul_le_mul_left k (p.trans lim)).trans
    rwa [Nat.mul_factorial_pred (by omega)]
  obtain ⟨r,pr,back,ahead⟩ := round_start h (by omega) hl
  have hu : 2^(ell+1) ≤ 2*k := by rw [pow_succ]; omega
  exact ⟨r,q,pr,ql,qu,⟨back,ahead⟩,central h hk hu back ahead left right⟩

theorem top_two {k ell r h : ℕ} {j : Fin k}
    (hr : 0 < r) (hu : k < 2^(ell+1)) (c : Central r (2^(ell+1)) h j)
    (i : Fin k) (le : (r+j.val).factorization 2 ≤ (r+i.val).factorization 2) : i = j := by
  have d : 2^(ell+1) ∣ r+i.val :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
    (((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp c.2.2).trans le)
  ext
  by_contra ne
  rcases lt_or_gt_of_ne ne with e|e
  · have := Nat.le_of_dvd (show 0 < r+j.val-(r+i.val) by omega) (Nat.dvd_sub c.2.2 d)
    omega
  · have := Nat.le_of_dvd (show 0 < r+i.val-(r+j.val) by omega) (Nat.dvd_sub d c.2.2)
    omega

end SunStart
end

-- SunCost
section
namespace SunStart
open Finset

theorem sum_budget {α : Type*} {M C : ℕ} (s : Finset α) (f : α → ℕ)
    (hm : 0 < M) (all : (∏ i ∈ s, f i) ∣ M)
    (bound : ∀ i ∈ s, f i ≤ C) :
    ∑ i ∈ s, f i ≤ C + s.card * Nat.sqrt M := by
  classical
  rcases s.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image s f ne
  have each (i) (hi : i ∈ s.erase j) : f i ≤ Nat.sqrt M := by
    obtain ⟨e,mem⟩ := Finset.mem_erase.mp hi
    apply Nat.le_sqrt.mpr
    refine (Nat.mul_le_mul_left (f i) (h i mem)).trans (Nat.le_of_dvd hm ?_)
    have sub : ({i,j} : Finset α) ⊆ s := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact mem
      · exact hj
    have d := (Finset.prod_dvd_prod_of_subset _ _ f sub).trans all
    simpa [Finset.prod_insert,e] using d
  rw [← Finset.add_sum_erase _ f hj]
  apply Nat.add_le_add (bound j hj)
  calc
    _ ≤ ∑ _i ∈ s.erase j, Nat.sqrt M := Finset.sum_le_sum each
    _ = (s.erase j).card * Nat.sqrt M := by simp
    _ ≤ s.card * Nat.sqrt M := Nat.mul_le_mul_right _ (Finset.card_le_card (erase_subset _ _))

theorem opposite_bound {h n i : ℕ} (lo : h ≤ i) (hi : h+i ≤ n) :
    i.factorial*(n-i).factorial ≤ h.factorial*(n-h).factorial := by
  have step (j : ℕ) (hj : j ≤ n/2) (le : h ≤ j) : n.choose h ≤ n.choose j := by
    induction j, le using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have c : n.choose h ≤ n.choose i := by
    rcases le_or_gt i (n/2) with l|l
    · exact step i l lo
    · rw [← Nat.choose_symm (show i ≤ n by omega)]
      exact step _ (by omega) (by omega)
  have e1 := Nat.choose_mul_factorial_mul_factorial (show h ≤ n by omega)
  have e2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ n by omega)
  rw [Nat.mul_assoc] at e1 e2
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show h ≤ n by omega))
  exact (Nat.mul_le_mul_right _ c).trans (e2.trans e1.symm).le

noncomputable def rows {k : ℕ} (J : ℕ → Fin k) : List SunTotals.Row :=
  (owners J).toList.map (fun i => (i.val,payment J i))

theorem rows_mass {k : ℕ} (J : ℕ → Fin k) :
    SunTotals.mass (rows J) = ∑ i ∈ owners J, payment J i := by
  have e (is : List (Fin k)) :
      SunTotals.mass (is.map (fun i => (i.val,payment J i))) = (is.map (payment J)).sum := by
    induction is with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,SunTotals.mass,List.sum_cons,ih]
  exact (e _).trans (Finset.sum_map_toList _ _)

theorem cost {k h : ℕ} (J : ℕ → Fin k) (lo : h ≤ (J 2).val)
    (hi : h ≤ k-1-(J 2).val) :
    let M := (k-1).factorial
    SunTotals.mass (rows J) ≤ max (h.factorial*(k-1-h).factorial)
      (M/2^(M.factorization 2)) + k*Nat.sqrt M := by
  dsimp only
  rw [rows_mass]
  have count : (owners J).card ≤ k :=
    (Finset.card_le_univ _).trans (Fintype.card_fin k).le
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)
  apply sum_budget _ _ (Nat.factorial_pos _) (pay_product J)
  intro i _
  by_cases e : J 2 = i
  · subst i
    apply le_trans _ (le_max_left _ _)
    apply (Nat.le_of_dvd (cap_pos _) (pay_cap _ _)).trans
    exact opposite_bound lo (by omega)
  · exact (pay_small J e).trans (le_max_right _ _)

end SunStart
end

-- SunSelection
section
namespace SunStart
open Finset

def Maxima {k : ℕ} (r : ℕ) (J : ℕ → Fin k) : Prop :=
  ∀ p : ℕ, ∀ i : Fin k,
    (r+i.val).factorization p ≤ (r+(J p).val).factorization p

theorem choose_max {k : ℕ} (r : ℕ) (hk : 0 < k) : ∃ J : ℕ → Fin k, Maxima r J := by
  have n : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  have ex (p : ℕ) : ∃ j : Fin k, ∀ i : Fin k,
      (r+i.val).factorization p ≤ (r+j.val).factorization p := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i : Fin k => (r+i.val).factorization p) n
    exact ⟨j,fun i => hj i (mem_univ _)⟩
  exact ⟨fun p => (ex p).choose, fun p => (ex p).choose_spec⟩

theorem distinct {k : ℕ} (J : ℕ → Fin k) : ((rows J).map Prod.fst).Nodup := by
  simp only [rows, List.map_map,Function.comp_def]
  exact (owners J).nodup_toList.map Fin.val_injective

theorem all_lt {k : ℕ} (J : ℕ → Fin k) : ∀ x ∈ rows J, x.1 < k := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact i.isLt

theorem fixed_goods {k : ℕ} (J : ℕ → Fin k) (i : Fin k) (x : ℕ)
    (h : (i.val,x) ∈ rows J) : 0 < x ∧ x ∣ SunBlock.cap i := by
  obtain ⟨j,_,e⟩ := List.mem_map.mp h
  obtain ⟨eq,ex⟩ := Prod.mk.inj e
  have ji : j = i := Fin.ext eq
  subst j
  subst x
  exact ⟨pay_pos J i,pay_cap J i⟩

theorem protected_rows {k r : ℕ} {J : ℕ → Fin k} (mx : Maxima r J) :
    SunBlock.Protected k r (rows J) := by
  intro p hp lt
  have mem : J p ∈ owners J := mem_image_of_mem J (Nat.mem_primesBelow.mpr ⟨lt,hp⟩)
  exact ⟨J p,mx p,payment J (J p),List.mem_map.mpr
    ⟨J p,Finset.mem_toList.mpr mem,rfl⟩,pay_max J hp lt⟩

theorem selection {k n : ℕ} (hk : 4096 ≤ k) (hn : k.factorial ≤ n) : Selection k n := by
  intro ell low high s ps div lim
  obtain ⟨r,q,pr,ql,qu,center,j,central⟩ :=
    position (by omega) hn low high ps div lim
  obtain ⟨J,mx⟩ := choose_max (k := k) r (by omega)
  have align : J 2 = j := top_two pr high central (J 2) (mx 2 j)
  have count : 25*(rows J).length ≤ 4*k := by
    rw [rows,List.length_map,Finset.length_toList]
    exact (Nat.mul_le_mul_left 25 (owner_count J)).trans (SunPrimeBound.main k hk)
  refine ⟨r,q,rows J,pr,ql,qu,center,distinct J,all_lt J,count,fixed_goods J,
    protected_rows mx,?_⟩
  dsimp only
  apply cost
  · rw [align]
    exact central.1
  · rw [align]
    exact central.2.1

end SunStart
end

-- SunSmaller
section
namespace SunStart
open Finset

def SmallSelection (k n : ℕ) : Prop :=
  ∀ ell : ℕ, 2^ell ≤ k → k < 2^(ell+1) → ∀ s : ℕ, 0 < s →
    (Finset.Icc 1 31).lcm id ∣ s → s ≤ (k-1).factorial →
    ∃ r q : ℕ, ∃ fixed : List SunTotals.Row,
      0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      (fixed.map Prod.fst).Nodup ∧ (∀ x ∈ fixed, x.1 < k) ∧ fixed.length ≤ k.primeCounting' ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i) ∧
      SunBlock.Protected k r fixed ∧
      (let h := k/2-1-2^(ell+1)/32
       let M := (k-1).factorial
       SunTotals.mass fixed ≤ max (h.factorial*(k-1-h).factorial)
         (M / 2^(M.factorization 2)) + k.primeCounting'*Nat.sqrt M)

theorem scale_lcm {B s : ℕ} (n : ℕ) (hb : 32 ∣ B) (pb : 0 < B)
    (ps : 0 < s) (div : (Finset.Icc 1 31).lcm id ∣ s) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ 31 ∧ 0 < s/q ∧ s/q ≤ s ∧
      n ≤ b*B*(s/q)+(B/32)*(s/q) ∧ b*B*(s/q) ≤ n+(B/32)*(s/q) := by
  have fac := Nat.mul_div_cancel' hb
  have pos : 0 < B/32 := by omega
  obtain ⟨q,hl,hu,b,left,right⟩ := circle n ((B/32)*s) (Nat.mul_pos pos ps)
  have qd : q ∣ s := (Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨hl,hu⟩)).trans div
  have qs := Nat.mul_div_cancel' qd
  have h : 0 < s/q := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at qs
    omega
  rw [← Nat.mul_assoc 32, fac] at left right
  refine ⟨q,b,hl,hu,h,Nat.div_le_self _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q*n ≤ b*(B*s)+(B/32)*s := left
      _ = b*(B*(q*(s/q)))+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q * (b*B*(s/q)) = b*(B*(q*(s/q))) := by ring
      _ = b*(B*s) := by rw [qs]
      _ ≤ q*n+(B/32)*s := right
      _ = q*n+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring

theorem position_lcm {k n s ell : ℕ} (hk : 50 ≤ k) (hn : k.factorial ≤ n)
    (low : 2^ell ≤ k) (high : k < 2^(ell+1)) (ps : 0 < s)
    (div : (Finset.Icc 1 31).lcm id ∣ s) (lim : s ≤ (k-1).factorial) :
    ∃ r q : ℕ, 0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      ∃ j : Fin k, Central r (2^(ell+1)) (k/2-1-2^(ell+1)/32) j := by
  have he : 5 ≤ ell+1 := by
    by_contra! f
    have h : 2^(ell+1) ≤ (2:ℕ)^5 := Nat.pow_le_pow_right (by decide) f.le
    omega
  have hb : 32 ∣ (2:ℕ)^(ell+1) := pow_dvd_pow 2 he
  obtain ⟨q,b,ql,qu,h,p,left,right⟩ := scale_lcm n hb (pow_pos (by decide) _) ps div
  have hl : k*(s/q) ≤ n := by
    apply (Nat.mul_le_mul_left k (p.trans lim)).trans
    rwa [Nat.mul_factorial_pred (by omega)]
  obtain ⟨r,pr,back,ahead⟩ := round_start h (by omega) hl
  have hu : 2^(ell+1) ≤ 2*k := by rw [pow_succ]; omega
  exact ⟨r,q,pr,ql,qu,⟨back,ahead⟩,central h hk hu back ahead left right⟩

theorem owner_exact {k : ℕ} (J : ℕ → Fin k) :
    (owners J).card ≤ k.primeCounting' := by
  rw [← Nat.primesBelow_card_eq_primeCounting']
  exact Finset.card_image_le

theorem cost_exact {k h : ℕ} (J : ℕ → Fin k) (lo : h ≤ (J 2).val)
    (hi : h ≤ k-1-(J 2).val) :
    let M := (k-1).factorial
    SunTotals.mass (rows J) ≤ max (h.factorial*(k-1-h).factorial)
      (M/2^(M.factorization 2)) + k.primeCounting'*Nat.sqrt M := by
  dsimp only
  rw [rows_mass]
  have count : (owners J).card ≤ k.primeCounting' := owner_exact J
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)
  apply sum_budget _ _ (Nat.factorial_pos _) (pay_product J)
  intro i _
  by_cases e : J 2 = i
  · subst i
    apply le_trans _ (le_max_left _ _)
    apply (Nat.le_of_dvd (cap_pos _) (pay_cap _ _)).trans
    exact opposite_bound lo (by omega)
  · exact (pay_small J e).trans (le_max_right _ _)

theorem small_selection {k n : ℕ} (hk : 50 ≤ k) (hn : k.factorial ≤ n) : SmallSelection k n := by
  intro ell low high s ps div lim
  obtain ⟨r,q,pr,ql,qu,center,j,central⟩ :=
    position_lcm hk hn low high ps div lim
  obtain ⟨J,mx⟩ := choose_max (k := k) r (by omega)
  have align : J 2 = j := top_two pr high central (J 2) (mx 2 j)
  have count : (rows J).length ≤ k.primeCounting' := by
    rw [rows,List.length_map,Finset.length_toList]
    exact owner_exact J
  refine ⟨r,q,rows J,pr,ql,qu,center,distinct J,all_lt J,count,fixed_goods J,
    protected_rows mx,?_⟩
  dsimp only
  apply cost_exact
  · rw [align]
    exact central.1
  · rw [align]
    exact central.2.1

end SunStart
end

-- SunMidCircle
section
namespace SunMiddle
open Finset SunStart

set_option maxHeartbeats 1200000 in
theorem circle {w L : ℕ} (n : ℕ) (hw : 1 ≤ w) (hl : 0 < L) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ w ∧
      q*n ≤ b*((w+1)*L)+L ∧ b*((w+1)*L) ≤ q*n+L := by
  let D := (w+1)*L
  let v := fun i : ℕ => i*n % D
  let a := fun i : ℕ => i*n / D
  have decomp (i) : v i+a i*D=i*n := by
    rw [Nat.mul_comm (a i) D]
    exact Nat.mod_add_div _ _
  have inside (i j : ℕ) (e : v i / L = v j / L) : v i ≤ v j + L := by
    have a₁ := Nat.mod_add_div (v i) L
    have a₂ := Nat.mod_add_div (v j) L
    have a₃ := Nat.mod_lt (v i) hl
    rw [e] at a₁
    omega
  by_contra no
  have away (i b : ℕ) (h : 1 ≤ i) (u : i ≤ w) (l : i*n ≤ b*D+L) : i*n+L < b*D :=
    lt_of_not_ge fun e => no ⟨i,b,h,u,l,e⟩
  let bin := fun i : ℕ => v i / L
  have map : Set.MapsTo bin (↑(Icc (1 : ℕ) w)) (↑(Icc (1 : ℕ) (w-1))) := by
    intro i h
    obtain ⟨ih,iu⟩ := Finset.mem_Icc.mp h
    have d := decomp i
    have l : L < v i := by
      by_contra! e
      have j := away i (a i) ih iu (by omega)
      omega
    have u : v i < w*L := by
      have sub : v i < D := Nat.mod_lt _ (Nat.mul_pos (by omega) hl)
      have e : D = w*L+L := by unfold D; ring
      have j := away i (a i+1) ih iu (by rw [Nat.add_mul,Nat.one_mul];omega)
      rw [Nat.add_mul,Nat.one_mul] at j
      omega
    apply Finset.mem_Icc.mpr
    constructor
    · exact (Nat.le_div_iff_mul_le hl).mpr (by omega)
    · have j := (Nat.div_lt_iff_lt_mul hl).mpr u
      unfold bin
      omega
  have clash (i j : ℕ) (hij : j < i) (hu : i ≤ w) (e : bin i = bin j) : False := by
    have left := inside i j e
    have right := inside j i e.symm
    have e₁ := decomp i
    have e₂ := decomp j
    have le : a j ≤ a i := Nat.div_le_div_right (Nat.mul_le_mul_right n hij.le)
    have t := away (i-j) (a i-a j) (by omega) (by omega)
    rw [Nat.sub_mul,Nat.sub_mul] at t
    omega
  have card : (Icc (1 : ℕ) (w-1)).card < (Icc (1 : ℕ) w).card := by
    rw [Nat.card_Icc,Nat.card_Icc]
    omega
  obtain ⟨i,hi,j,hj,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card map
  rcases lt_or_gt_of_ne ne with h|h
  · exact clash j i h (Finset.mem_Icc.mp hj).2 e.symm
  · exact clash i j h (Finset.mem_Icc.mp hi).2 e

set_option maxHeartbeats 1200000 in
theorem scale {w s : ℕ} (n : ℕ) (hw : 1 ≤ w) (ps : 0 < s)
    (div : (Finset.Icc 1 w).lcm id ∣ s) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ w ∧ 0 < s/q ∧ s/q ≤ s ∧
      (w+1)*n ≤ (w+1)*(b*32)*(s/q)+32*(s/q) ∧
      (w+1)*(b*32)*(s/q) ≤ (w+1)*n+32*(s/q) := by
  obtain ⟨q,b,ql,qu,left,right⟩ := circle ((w+1)*n) hw (show 0 < 32*s by omega)
  have qd : q ∣ s := (Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨ql,qu⟩)).trans div
  have qs := Nat.mul_div_cancel' qd
  have pos : 0 < s/q := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at qs
    omega
  refine ⟨q,b,ql,qu,pos,Nat.div_le_self _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ ql
    calc
      _ ≤ b*((w+1)*(32*s))+32*s := left
      _ = b*((w+1)*(32*(q*(s/q))))+32*(q*(s/q)) := by rw [qs]
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ ql
    calc
      _ = b*((w+1)*(32*(q*(s/q)))) := by ring
      _ = b*((w+1)*(32*s)) := by rw [qs]
      _ ≤ q*((w+1)*n)+32*s := right
      _ = q*((w+1)*n)+32*(q*(s/q)) := by rw [qs]
      _ = _ := by ring

set_option maxHeartbeats 1200000 in
private theorem centralIndex {K B S n r W h : ℕ}
    (ps : 0 < S) (pr : 0 < r) (window : W*(2*h)+64 < W*(K+1))
    (lo : (2*r+K-1)*S ≤ 2*n) (hi : 2*n ≤ (2*r+K+1)*S)
    (left : W*n ≤ W*B*S+32*S) (right : W*B*S ≤ W*n+32*S) :
    r+h ≤ B ∧ B+h ≤ r+K := by
  have e : (2*r+K-1)+1=2*r+K := by omega
  have below : W*(2*r+K) ≤ W*(2*B)+W+64 := by
    apply Nat.le_of_mul_le_mul_right _ ps
    have eq := congrArg (fun x => W*x*S) e
    have lower := Nat.mul_le_mul_left W lo
    linarith only [eq,lower,left]
  have above : W*(2*B) ≤ W*(2*r+K)+W+64 := by
    apply Nat.le_of_mul_le_mul_right _ ps
    have upper := Nat.mul_le_mul_left W hi
    linarith only [upper,right]
  constructor
  · by_contra! bad
    have v := Nat.mul_le_mul_left W (show B+1 ≤ r+h by omega)
    linarith only [v,below,window]
  · by_contra! bad
    have v := Nat.mul_le_mul_left W (show r+K+1 ≤ B+h by omega)
    linarith only [v,above,window]

set_option maxHeartbeats 1200000 in
theorem position {k w s h n : ℕ} (hk : 33 ≤ k) (hn : k.factorial ≤ n)
    (hw : 1 ≤ w) (ps : 0 < s) (div : (Finset.Icc 1 w).lcm id ∣ s)
    (lim : s ≤ (k-1).factorial)
    (window : (w+1)*(2*h)+64 < (w+1)*k) (unique : k-1-h < 32) :
    ∃ q r : ℕ, ∃ J : ℕ → Fin k, 1 ≤ q ∧ q ≤ w ∧ 0 < r ∧ Maxima r J ∧
      h ≤ (J 2).val ∧ h ≤ k-1-(J 2).val ∧
      (2*r+(k-1)-1)*(s/q) ≤ 2*n ∧ 2*n ≤ (2*r+(k-1)+1)*(s/q) := by
  obtain ⟨q,b,ql,qu,hs,cap,left,right⟩ := scale n hw ps div
  have target : (k-1)*(s/q) ≤ n := by
    apply (Nat.mul_le_mul (Nat.sub_le k 1) (cap.trans lim)).trans
    rwa [Nat.mul_factorial_pred (by omega)]
  obtain ⟨r,hr,lo,hi⟩ := round_start hs (by omega) target
  have win : (w+1)*(2*h)+64 < (w+1)*(k-1+1) := by
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  obtain ⟨hl,hu⟩ := centralIndex hs hr win lo hi left right
  let i : Fin k := ⟨b*32-r,by omega⟩
  have divi : 2^5 ∣ r+i.val := by
    change 32 ∣ r+(b*32-r)
    rw [Nat.add_sub_of_le (by omega : r ≤ b*32)]
    exact dvd_mul_left _ _
  obtain ⟨J,mx⟩ := choose_max (k := k) r (by omega)
  have divj : 2^5 ∣ r+(J 2).val :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
      (((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp divi).trans (mx 2 i))
  have a : h ≤ i.val := by unfold i; dsimp; omega
  have c : i.val+h ≤ k-1 := by unfold i; dsimp; omega
  have e : (J 2).val = i.val := by
    by_contra ne
    have range := (J 2).isLt
    rcases lt_or_gt_of_ne ne with f|f
    · have step := Nat.le_of_dvd (show 0 < r+i.val-(r+(J 2).val) by omega)
        (Nat.dvd_sub divi divj)
      omega
    · have step := Nat.le_of_dvd (show 0 < r+(J 2).val-(r+i.val) by omega)
        (Nat.dvd_sub divj divi)
      omega
  exact ⟨q,r,J,ql,qu,hr,mx,by omega,by omega,lo,hi⟩

end SunMiddle
end

-- SunCentered
section
namespace SunMiddle
open SunTotals SunStart Finset

set_option maxHeartbeats 1200000 in
def deviation (K i : ℕ) : ℕ := (2*i-K)+(K-2*i)

set_option maxHeartbeats 1200000 in
private theorem weightBudget {α : Type*} {M C K : ℕ} (s : Finset α)
    (f g : α → ℕ) (hm : 0 < M) (all : (∏ i ∈ s, f i) ∣ M)
    (bounded : ∀ i ∈ s, g i ≤ K) (cost : ∀ i ∈ s, g i * f i ≤ C) :
    ∑ i ∈ s, g i * f i ≤ C + K*(s.card * Nat.sqrt M) := by
  classical
  rcases s.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image s f ne
  have each (i) (hi : i ∈ s.erase j) : g i * f i ≤ K*Nat.sqrt M := by
    obtain ⟨e,mem⟩ := Finset.mem_erase.mp hi
    apply Nat.mul_le_mul (bounded i mem)
    apply Nat.le_sqrt.mpr
    refine (Nat.mul_le_mul_left (f i) (h i mem)).trans (Nat.le_of_dvd hm ?_)
    have sub : ({i,j} : Finset α) ⊆ s := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact mem
      · exact hj
    have d := (Finset.prod_dvd_prod_of_subset _ _ f sub).trans all
    simpa [Finset.prod_insert,e] using d
  rw [← Finset.add_sum_erase _ (fun i => g i * f i) hj]
  apply Nat.add_le_add (cost j hj)
  calc
    _ ≤ ∑ _i ∈ s.erase j, K*Nat.sqrt M := Finset.sum_le_sum each
    _ = (s.erase j).card * (K*Nat.sqrt M) := by simp
    _ ≤ s.card * (K*Nat.sqrt M) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card (erase_subset _ _))
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem rows_moment {k : ℕ} (J : ℕ → Fin k) :
    moment (rows J) = ∑ i ∈ owners J, i.val*payment J i := by
  have e (is : List (Fin k)) :
      moment (is.map (fun i => (i.val,payment J i))) =
        (is.map (fun i => i.val*payment J i)).sum := by
    induction is with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,moment,List.sum_cons,ih]
  exact (e _).trans (Finset.sum_map_toList _ _)

set_option maxHeartbeats 1200000 in
def Centered (K M Z : ℕ) (rs : List Row) : Prop :=
  mass rs ≤ M ∧ 2*moment rs ≤ K*mass rs+Z ∧ K*mass rs ≤ 2*moment rs+Z

set_option maxHeartbeats 1200000 in
theorem centeredOfWeights {k C Z : ℕ} {J : ℕ → Fin k}
    (m : mass (rows J) ≤ C)
    (cost : ∑ i ∈ owners J, deviation (k-1) i.val * payment J i ≤ Z) :
    Centered (k-1) C Z (rows J) := by
  refine ⟨m,?_,?_⟩
  · apply le_trans _ (Nat.add_le_add_left cost _)
    rw [rows_mass,rows_moment,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h : 2*i.val ≤ (k-1)+deviation (k-1) i.val := by unfold deviation; omega
    rw [← Nat.mul_assoc,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ h
  · apply le_trans _ (Nat.add_le_add_left cost _)
    rw [rows_mass,rows_moment,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h : k-1 ≤ 2*i.val+deviation (k-1) i.val := by unfold deviation; omega
    rw [← Nat.mul_assoc,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ h

set_option maxHeartbeats 1200000 in
def peak (k h : ℕ) := h.factorial * (k-1-h).factorial

set_option maxHeartbeats 1200000 in
def oddPart (k : ℕ) := (k-1).factorial / 2^((k-1).factorial.factorization 2)

set_option maxHeartbeats 1200000 in
def incidental (k : ℕ) := k.primeCounting' * Nat.sqrt (k-1).factorial

set_option maxHeartbeats 1200000 in
def ownerMass (k h : ℕ) := max (peak k h) (oddPart k) + incidental k

set_option maxHeartbeats 1200000 in
def ownerMoment (k h : ℕ) :=
  max ((k-1-2*h)*peak k h) ((k-1)*oddPart k) + (k-1)*incidental k

set_option maxHeartbeats 1200000 in
theorem centered {k h : ℕ} (J : ℕ → Fin k)
    (lo : h ≤ (J 2).val) (hi : h ≤ k-1-(J 2).val) :
    Centered (k-1) (ownerMass k h) (ownerMoment k h) (rows J) := by
  let g := fun i : Fin k => deviation (k-1) i.val
  have bounded (i : Fin k) (_ : i ∈ owners J) : g i ≤ k-1 := by
    unfold g deviation
    omega
  have cost (i : Fin k) (hi' : i ∈ owners J) :
      g i * payment J i ≤ max ((k-1-2*h)*peak k h) ((k-1)*oddPart k) := by
    by_cases e : J 2 = i
    · subst i
      apply le_trans _ (le_max_left _ _)
      apply Nat.mul_le_mul (by unfold g deviation;omega)
      exact (Nat.le_of_dvd (cap_pos _) (pay_cap _ _)).trans (opposite_bound lo (by omega))
    · apply le_trans _ (le_max_right _ _)
      exact Nat.mul_le_mul (bounded i hi') (pay_small J e)
  apply centeredOfWeights (cost_exact J lo hi)
  have bill := weightBudget (owners J) (payment J) g (Nat.factorial_pos _)
    (pay_product J) bounded cost
  exact bill.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (owner_exact J))) _)

set_option maxHeartbeats 1200000 in
theorem initialOwners {k w s h n : ℕ} (hk : 33 ≤ k) (hn : k.factorial ≤ n)
    (hw : 1 ≤ w) (ps : 0 < s) (div : (Finset.Icc 1 w).lcm id ∣ s)
    (lim : s ≤ (k-1).factorial)
    (window : (w+1)*(2*h)+64 < (w+1)*k) (unique : k-1-h < 32) :
    ∃ q r : ℕ, ∃ fixed : List Row, 1 ≤ q ∧ q ≤ w ∧ 0 < r ∧
      (2*r+(k-1)-1)*(s/q) ≤ 2*n ∧ 2*n ≤ (2*r+(k-1)+1)*(s/q) ∧
      (fixed.map Prod.fst).Nodup ∧ (∀ x ∈ fixed, x.1 < k) ∧
      fixed.length ≤ k.primeCounting' ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i) ∧
      SunBlock.Protected k r fixed ∧
      Centered (k-1) (ownerMass k h) (ownerMoment k h) fixed := by
  obtain ⟨q,r,J,ql,qu,hr,mx,lo,hi,left,right⟩ := position hk hn hw ps div lim window unique
  refine ⟨q,r,rows J,ql,qu,hr,left,right,distinct J,all_lt J,?_,fixed_goods J,
    protected_rows mx,centered J lo hi⟩
  rw [rows,List.length_map,Finset.length_toList]
  exact owner_exact J

end SunMiddle
end

-- SunResidual
section
namespace SunMiddle
open SunAffine

set_option maxHeartbeats 1200000 in
def Close (K n r S W e : ℕ) : Prop :=
  W*(2*r+K)*S ≤ 2*W*n+e*S ∧ 2*W*n ≤ W*(2*r+K)*S+e*S

set_option maxHeartbeats 1200000 in
theorem closeOfNearest {r K S n : ℕ} (hr : 0 < r)
    (lo : (2*r+K-1)*S ≤ 2*n) (hi : 2*n ≤ (2*r+K+1)*S) :
    Close K n r S 1 1 := by
  have e : (2*r+K-1)+1 = 2*r+K := by omega
  have h := congrArg (fun y => y*S) e
  constructor <;> linarith only [lo,hi,h]

set_option maxHeartbeats 1200000 in
structure Start (a : Region) (K S C Z W e : ℕ) : Prop where
  pos : 0 < W
  mass : C ≤ S
  lower : a.minMass ≤ (S : ℚ)-C
  upper : S ≤ a.cap
  low : 0 ≤ a.low
  left : 2*a.low ≤ K
  right : (K : ℚ) ≤ 2*a.high
  smallL : ((e*S+W*Z : ℕ) : ℚ) ≤ (W : ℚ)*(K-2*a.low)*((S : ℚ)-C)
  smallU : ((e*S+W*Z : ℕ) : ℚ) ≤ (W : ℚ)*(2*a.high-K)*((S : ℚ)-C)

set_option maxHeartbeats 1200000 in
private theorem middle {K n r S C Z W e M J R : ℕ} {a : Region}
    (start : Start a K S C Z W e) (near : Close K n r S W e)
    (paid : M ≤ C) (bound₁ : 2*J ≤ K*M+Z) (bound₂ : K*M ≤ 2*J+Z)
    (sum : M+R=S) :
    a.low*R ≤ (n : ℚ)-S*r-J ∧ (n : ℚ)-S*r-J ≤ a.high*R := by
  have rel : (S : ℚ)-C ≤ R := by
    have q : S ≤ C+R := by omega
    apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact_mod_cast q
  have pos : 0 < (W : ℚ) := by exact_mod_cast start.pos
  have d : 0 < (2 : ℚ)*W := mul_pos (by decide) pos
  have cash : (W : ℚ)*K*(M+(R : ℚ)) = (W : ℚ)*K*S := by
    exact_mod_cast congrArg (fun t => W*K*t) sum
  obtain ⟨nl,nu⟩ := near
  have j₁ := Nat.mul_le_mul_left W bound₁
  have j₂ := Nat.mul_le_mul_left W bound₂
  have nl' : (W : ℚ)*(2*r+K)*S ≤ 2*(W : ℚ)*n+e*S := by exact_mod_cast nl
  have nu' : 2*(W : ℚ)*n ≤ (W : ℚ)*(2*r+K)*S+e*S := by exact_mod_cast nu
  have b₁ : (W : ℚ)*(2*J) ≤ (W : ℚ)*(K*M+Z) := by exact_mod_cast j₁
  have b₂ : (W : ℚ)*(K*M) ≤ (W : ℚ)*(2*J+Z) := by exact_mod_cast j₂
  constructor
  · have h := start.smallL.trans
      (mul_le_mul_of_nonneg_left rel (mul_nonneg pos.le (sub_nonneg.mpr start.left)))
    push_cast at h
    apply le_of_mul_le_mul_left _ d
    linarith only [h,nl',b₁,cash]
  · have h := start.smallU.trans
      (mul_le_mul_of_nonneg_left rel (mul_nonneg pos.le (sub_nonneg.mpr start.right)))
    push_cast at h
    apply le_of_mul_le_mul_left _ d
    linarith only [h,nu',b₂,cash]

set_option maxHeartbeats 1200000 in
theorem initialResidual {K n r S C Z W e M J : ℕ} {a : Region}
    (start : Start a K S C Z W e) (near : Close K n r S W e)
    (paid : M ≤ C) (bound₁ : 2*J ≤ K*M+Z) (bound₂ : K*M ≤ 2*J+Z) :
    ∃ R B : ℕ, Inside a R B ∧ M+R=S ∧ S*r+(J+B)=n := by
  let R := S-M
  have total : M+R = S := Nat.add_sub_of_le (paid.trans start.mass)
  obtain ⟨lo,hi⟩ := middle start near paid bound₁ bound₂ total
  have residual : S*r+J ≤ n := by
    have h := (mul_nonneg start.low (Nat.cast_nonneg R)).trans lo
    have e : (S : ℚ)*r+J ≤ n := by linarith only [h]
    exact_mod_cast e
  let B := n-(S*r+J)
  have exactB : (n : ℚ)-S*r-J = B := by
    unfold B
    rw [Nat.cast_sub residual,Nat.cast_add,Nat.cast_mul]
    ring
  rw [exactB] at lo hi
  have hR : (S : ℚ)-C ≤ R := by
    have h : S ≤ R+C := by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast h)
  refine ⟨R,B,⟨start.lower.trans hR,?_,lo,hi⟩,total,?_⟩
  · exact (Nat.sub_le S M).trans start.upper
  · unfold B
    omega

end SunMiddle
end

-- SunOwned
section
namespace SunMiddle
open SunAffine SunBlock SunFour SunTerminal SunTotals

set_option maxHeartbeats 1600000 in
def ones (us : List ℕ) : List Row := us.map fun i => (i,1)

set_option maxHeartbeats 1600000 in
def extras (us : List ℕ) (f : Endgame) (ts : List Move) : List Row :=
  ones us ++ base (slots f ts)

set_option maxHeartbeats 1600000 in
def fullMass (k C : ℕ) := C+k+2*(forLength k).U

set_option maxHeartbeats 1600000 in
def fullSkew (k Z : ℕ) := Z+(k-1)*(k+2*(forLength k).U)

set_option maxHeartbeats 1600000 in
def Layout (k S W e C Z : ℕ) (paid : List ℕ) : Prop :=
  ∃ p D D₀ : ℕ, ∃ us : List ℕ, ∃ a : Region, ∃ ts : List Move,
    let f := terminal k p D D₀
    Space k p D D₀ ∧
    (paid ++ us ++ (slots f ts).map Slot.site).Perm (List.range k) ∧
    Free k ts ∧ Start a (k-1) S (fullMass k C) (fullSkew k Z) W e ∧
    Valid (k-1) f a ts

set_option maxHeartbeats 1600000 in
private theorem plus (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧ moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons u xs ih =>
    obtain ⟨i,x⟩ := u
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

set_option maxHeartbeats 1600000 in
private theorem ordinary {xs : List Row} {K : ℕ}
    (ok : ∀ r ∈ xs, r.1 ≤ K ∧ r.2 ≤ 1) :
    mass xs ≤ xs.length ∧ moment xs ≤ K*mass xs := by
  induction xs with
  | nil => simp [mass,moment]
  | cons r xs ih =>
    obtain ⟨i,x⟩ := r
    have li : i ≤ K := (ok _ List.mem_cons_self).1
    have lx : x ≤ 1 := (ok _ List.mem_cons_self).2
    obtain ⟨m,b⟩ := ih (fun r h => ok r (List.mem_cons_of_mem _ h))
    simp only [mass,moment,List.length_cons,Nat.mul_add]
    exact ⟨by omega,Nat.add_le_add (Nat.mul_le_mul_right _ li) b⟩

set_option maxHeartbeats 1600000 in
private theorem baseFacts (f : Endgame) (ts : List Move) :
    (base (slots f ts)).map Prod.fst = (slots f ts).map Slot.site ∧
    ∀ r ∈ base (slots f ts), r.2 ≤ 1 := by
  induction ts with
  | nil => simp [slots,base]
  | cons t ts ih =>
    refine ⟨by simp [slots,base,ih.1],?_⟩
    intro r hr
    simp only [slots,base,List.mem_cons] at hr
    rcases hr with rfl|rfl|h
    · exact le_rfl
    · exact le_rfl
    · exact ih.2 r h

set_option maxHeartbeats 1600000 in
private theorem onesSites (us : List ℕ) : (ones us).map Prod.fst = us := by
  simp [ones,List.map_map,Function.comp_def]

set_option maxHeartbeats 1600000 in
private theorem extraBounds {k : ℕ} {paid us : List ℕ} {f : Endgame} {ts : List Move}
    (perm : (paid ++ us ++ (slots f ts).map Slot.site).Perm (List.range k)) :
    mass (extras us f ts) ≤ k ∧ moment (extras us f ts) ≤ (k-1)*mass (extras us f ts) := by
  have p : (paid ++ (extras us f ts).map Prod.fst).Perm (List.range k) := by
    rw [extras,List.map_append,onesSites,(baseFacts f ts).1,← List.append_assoc]
    exact perm
  have l := p.length_eq
  simp only [List.length_append,List.length_map,List.length_range] at l
  have ok : ∀ r ∈ extras us f ts, r.1 ≤ k-1 ∧ r.2 ≤ 1 := by
    intro r hr
    have rm := p.mem_iff.mp (List.mem_append_right paid (List.mem_map.mpr ⟨r,hr,rfl⟩))
    have h : r.1 < k := List.mem_range.mp rm
    refine ⟨by omega,?_⟩
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact le_rfl
    · exact (baseFacts f ts).2 r h
  obtain ⟨m,b⟩ := ordinary ok
  exact ⟨m.trans (by omega),b⟩

set_option maxHeartbeats 1600000 in
private theorem addBudget {k C Z u v T Y m j : ℕ}
    (paid : m ≤ C) (b₁ : 2*j ≤ (k-1)*m+Z) (b₂ : (k-1)*m ≤ 2*j+Z)
    (base₁ : u ≤ k) (base₂ : v ≤ (k-1)*u)
    (end₁ : T ≤ 2*(forLength k).U) (end₂ : Y ≤ (k-1)*T) :
    m+u+T ≤ fullMass k C ∧
    2*(j+v+Y) ≤ (k-1)*(m+u+T)+fullSkew k Z ∧
    (k-1)*(m+u+T) ≤ 2*(j+v+Y)+fullSkew k Z := by
  unfold fullMass fullSkew
  have cap := Nat.mul_le_mul_left (k-1) (Nat.add_le_add base₁ end₁)
  simp only [Nat.mul_add] at cap ⊢
  omega

end SunMiddle
end

-- SunUpper
section
namespace SunMiddle
open SunBlock SunAffine SunTotals

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
structure Setup where
  w : ℕ
  h : ℕ
  slope : ℕ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def parameters : ℕ → Setup
  | 33 => ⟨10,13,15014775206948111986214786760⟩
  | 34 => ⟨8,13,249982018733650063155907657080⟩
  | 35 => ⟨8,13,5380019050649186934748687502160⟩
  | 36 => ⟨8,14,119570244774960141901158638425200⟩
  | 37 => ⟨7,14,1860438484984485069620360006697780⟩
  | 38 => ⟨7,14,52803590858561153336099903488975260⟩
  | 39 => ⟨7,15,925658844776901828789710196232077360⟩
  | 40 => ⟨7,15,31849089348781421522029269077090130240⟩
  | 41 => ⟨9,17,200240691134253409472777452584628776000⟩
  | 42 => ⟨7,16,7750342547326785766803811670971659056220⟩
  | 43 => ⟨7,17,151799541467864180305670048581344919706820⟩
  | 44 => ⟨7,17,5757597134080684441213031550716969738712900⟩
  | 45 => ⟨7,18,71117294550960204308744101544877888761907960⟩
  | 46 => ⟨7,18,2822219103305360027438676499493142781116607140⟩
  | 47 => ⟨8,19,51841835070689630579454738907372597863935522040⟩
  | 48 => ⟨7,19,2903203006032326981962671480757501807324463393700⟩
  | 49 => ⟨7,20,13131616942702928597364261267291832133974004906340⟩
  | _ => ⟨0,0,0⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Applicable (k : ℕ) (z : Setup) : Prop :=
  1 ≤ z.w ∧ 0 < z.slope ∧ (Finset.Icc 1 z.w).lcm id ∣ z.slope ∧
  z.slope ≤ (k-1).factorial ∧ (z.w+1)*(2*z.h)+64 < (z.w+1)*k ∧ k-1-z.h < 32

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem validParameters {k : ℕ} (lo : 33 ≤ k) (hi : k ≤ 49) :
    Applicable k (parameters k) := by
  unfold Applicable
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def UpperTables (k : ℕ) : Prop :=
  let z := parameters k
  ∀ q : ℕ, 1 ≤ q → q ≤ z.w →
  ∀ paid : List ℕ, paid.Nodup → (∀ i ∈ paid, i < k) → paid.length ≤ k.primeCounting' →
  Layout k (z.slope/q) 1 1 (ownerMass k z.h) (ownerMoment k z.h) paid

end SunMiddle
end

-- SunRouting
section
namespace SunRouting
open SunSpacing SunAffine SunMiddle SunTerminal SunFour SunTotals

set_option maxHeartbeats 1400000 in
structure Route where
  shape : Pattern
  steps : ℕ
  entry : ℕ → SunSpacing.Pair → Region

set_option maxHeartbeats 1400000 in
def Uses (k : ℕ) (x : SunSpacing.Pair) (m : Move) : Prop :=
  m.step.x.i=x.p ∧ m.step.y.i=x.q ∧ Fits k m.step.x ∧ Fits k m.step.y

set_option maxHeartbeats 1400000 in
structure LegalRoute (r : Route) : Prop where
  enough : Enough r.shape
  small : 23 ≤ r.shape.k
  large : r.shape.k ≤ 49
  bottom : (forLength r.shape.k).lo ≤ r.shape.D₀
  tight : r.shape.D₀ ≤ 10
  upper : r.shape.k ≤ (forLength r.shape.k).hi+2*r.shape.s+2
  positive : 1 ≤ r.steps
  length : r.steps ≤ r.shape.s+r.shape.J
  step : ∀ j, j+1 < r.steps → ∀ x y,
    Zone r.shape j x → Zone r.shape (j+1) y → Links r.shape j x y →
    ∃ m : Move, Uses r.shape.k x m ∧ Legal (r.entry j x) m ∧ m.dest=r.entry (j+1) y
  last : ∀ j, j+1 = r.steps → ∀ x, Zone r.shape j x →
    ∃ m : Move, Uses r.shape.k x m ∧ Legal (r.entry j x) m ∧
      m.dest.cap ≤ cutoff r.shape.k r.shape.D₀ ∧ m.dest.high ≤ (r.shape.k-1 : ℕ)

set_option maxHeartbeats 1400000 in
def Entry (r : Route) (S W e C Z : ℕ) : Prop :=
  ∀ x, Zone r.shape 0 x →
    Start (r.entry 0 x) (r.shape.k-1) S (fullMass r.shape.k C)
      (fullSkew r.shape.k Z) W e

set_option maxHeartbeats 1400000 in
def active : List Move → List ℕ
  | [] => []
  | m::ms => m.step.x.i :: m.step.y.i :: active ms

set_option maxHeartbeats 1400000 in
theorem slotSites (f : Endgame) (ms : List Move) :
    (slots f ms).map Slot.site = active ms ++ four f.p f.D := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [slots,List.map_cons,active,List.cons_append,ih]

set_option maxHeartbeats 1400000 in
private theorem routed {r : Route} (ok : LegalRoute r)
    {p D j n : ℕ} {x : SunSpacing.Pair} {xs : List SunSpacing.Pair}
    (ordered : Sequence r.shape j (x::xs)) (length : n ≤ xs.length)
    (left : j+n+1=r.steps) :
    ∃ ms : List Move,
      Valid (r.shape.k-1) (terminal r.shape.k p D r.shape.D₀) (r.entry j x) ms ∧
      Free r.shape.k ms ∧ (active ms).Sublist (sites (x::xs)) := by
  induction n generalizing j x xs with
  | zero =>
    obtain ⟨m,⟨p',q',fit₁,fit₂⟩,legal,cap,endpt⟩ := ok.last j left x ordered.1
    refine ⟨[m],⟨legal,cap,endpt⟩,?_,?_⟩
    · intro t ht
      rw [List.mem_singleton] at ht
      subst t
      exact ⟨fit₁,fit₂⟩
    · rw [active,p',q',sites]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
  | succ n ih =>
    cases xs with
    | nil => simp at length
    | cons y ys =>
      obtain ⟨zone,links,tail⟩ := ordered
      obtain ⟨m,⟨p',q',fit₁,fit₂⟩,legal,dest⟩ :=
        ok.step j (by omega) x y zone tail.1 (links y List.mem_cons_self)
      obtain ⟨ms,valid,free,sub⟩ := ih tail (by simp at length;omega) (by omega)
      refine ⟨m::ms,⟨legal,by rw [dest]; exact valid⟩,?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | h
        · exact ⟨fit₁,fit₂⟩
        · exact free _ h
      · rw [active,p',q',sites]
        exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ sub)

set_option maxHeartbeats 1400000 in
theorem obtainLayout {r : Route} (ok : LegalRoute r) {S W e C Z : ℕ}
    (initial : Entry r S W e C Z)
    {paid : List ℕ} (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < r.shape.k)
    (few : paid.length ≤ r.shape.P) : Layout r.shape.k S W e C Z paid := by
  obtain ⟨xs,p,D,len,ordered,lo,hi,room,all⟩ := placement ok.enough nd inBounds few
  have s : Space r.shape.k p D r.shape.D₀ :=
    ⟨ok.small,ok.large,room,ok.bottom,lo,ok.tight,by have h := ok.upper;omega⟩
  have length := ok.length
  have pos := ok.positive
  cases xs with
  | nil => simp at len; omega
  | cons x xs =>
    simp only [List.length_cons] at len
    obtain ⟨ms,valid,free,sub⟩ := routed (p := p) (D := D) ok ordered
      (n := r.steps-1) (by omega) (by omega)
    let f := terminal r.shape.k p D r.shape.D₀
    let flex := (slots f ms).map Slot.site
    have parts : flex.Sublist (sites (x::xs) ++ four p D) := by
      rw [show flex=active ms ++ four f.p f.D from slotSites _ _]
      exact sub.append_right _
    have picked := parts.append_left paid
    have fresh : (paid++flex).Nodup := all.1.sublist picked
    have good : ∀ i ∈ paid++flex, i < r.shape.k :=
      fun i hi => Finset.mem_range.mp (all.2 i (picked.subset hi))
    let us := SunFill.vacant r.shape.k (paid++flex)
    have perm : (paid++us++flex).Perm (List.range r.shape.k) := by
      apply List.Perm.trans (List.perm_append_comm.append_right flex)
      rw [List.append_assoc]
      exact SunFill.complete fresh good
    exact ⟨p,D,r.shape.D₀,us,r.entry 0 x,ms,s,perm,free,initial x ordered.1,valid⟩

set_option maxHeartbeats 1400000 in
def LocalTables (k : ℕ) : Prop :=
  let z := parameters k
  ∀ q : ℕ, 1 ≤ q → q ≤ z.w → ∃ r, r.shape.k=k ∧
    k.primeCounting' ≤ r.shape.P ∧ LegalRoute r ∧
    Entry r (z.slope/q) 1 1 (ownerMass k z.h) (ownerMoment k z.h)

end SunRouting
end

-- SunCriterion
section
namespace SunCriterion
open SunMiddle SunAffine

set_option maxHeartbeats 1400000 in
def lam (k m : ℕ) : ℕ :=
  if k = 25 then 80 else if k = 26 ∧ m = 77 then 43 else 61

set_option maxHeartbeats 1400000 in
def twiceQ (k _m : ℕ) : ℕ := if k = 25 then 86 else 83

set_option maxHeartbeats 1400000 in
def A (k m S e C Z : ℕ) : Prop :=
  100*C + lam k m*S ≤ 100*S ∧
  100*(e*S+m*Z) + m*(100-twiceQ k m)*(k-1)*C ≤ m*(100-twiceQ k m)*(k-1)*S

set_option maxHeartbeats 1400000 in
def region (k m S : ℕ) : Region :=
  let L := (twiceQ k m : ℚ)*(k-1 : ℕ)/200
  ⟨(lam k m : ℚ)*S/100,S,L,((k-1 : ℕ) : ℚ)-L⟩

set_option maxHeartbeats 1400000 in
def Local (k m S P : ℕ) : Prop :=
  ∃ r : SunRouting.Route, r.shape.k=k ∧ P ≤ r.shape.P ∧ SunRouting.LegalRoute r ∧
    ∀ x, SunSpacing.Zone r.shape 0 x → r.entry 0 x = region k m S

set_option maxHeartbeats 1400000 in
theorem starts {k m S e C Z : ℕ} (hm : 0 < m) (h : A k m S e C Z) :
    Start (region k m S) (k-1) S C Z m e := by
  have mass : C ≤ S := by have := h.1; omega
  have l : 100*(C : ℚ)+(lam k m : ℚ)*S ≤ 100*S := by exact_mod_cast h.1
  have q : twiceQ k m ≤ 100 := by unfold twiceQ; split <;> decide
  have q' : (twiceQ k m : ℚ) ≤ 100 := by exact_mod_cast q
  have p := mul_le_mul_of_nonneg_right q' (Nat.cast_nonneg (α := ℚ) (k-1))
  have bound :
      100*((e*S+m*Z : ℕ) : ℚ)+(m : ℚ)*((100-twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*C ≤
        (m : ℚ)*((100-twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*S := by exact_mod_cast h.2
  rw [Nat.cast_sub q,Nat.cast_ofNat] at bound
  refine ⟨hm,mass,?_,le_rfl,?_,?_,?_,?_,?_⟩
  · dsimp [region]
    linarith only [l]
  · dsimp [region]
    positivity
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [bound]
  · dsimp [region]
    linarith only [bound]

set_option maxHeartbeats 1400000 in
theorem layout {k m S P e C Z : ℕ} {paid : List ℕ}
    (hm : 0 < m)
    (h : A k m S e (SunMiddle.fullMass k C) (SunMiddle.fullSkew k Z))
    (cert : Local k m S P)
    (nd : paid.Nodup) (bd : ∀ i ∈ paid, i<k) (few : paid.length ≤ P) :
    SunMiddle.Layout k S m e C Z paid := by
  obtain ⟨r,eq,pmax,ok,source⟩ := cert
  subst k
  apply SunRouting.obtainLayout ok _ nd bd (few.trans pmax)
  intro x hx
  rw [source x hx]
  exact starts hm h

end SunCriterion
end

-- SunCensus
section
namespace SunTail
open Finset

theorem common_le_G {k : ℕ} (_hk : 50 ≤ k) : ((k-1)/2).factorial ∣ SunExact.G k := by
  apply Nat.dvd_gcd (Nat.factorial_dvd_factorial (Nat.div_le_self _ _))
  have hv : (Icc 1 (k/2)).lcm (id : ℕ → ℕ) ∣ (k/2).factorial := by
    apply Finset.lcm_dvd
    intro j hj
    exact Nat.dvd_factorial (m := j) (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have hk : k/2 ≤ k := Nat.div_le_self _ _
  have dv := hv.trans (Nat.factorial_dvd_factorial hk)
  apply (Nat.dvd_div_iff_mul_dvd dv).mpr
  exact (mul_dvd_mul hv (Nat.factorial_dvd_factorial (by omega : (k-1)/2 ≤ k-k/2))).trans
    (Nat.factorial_mul_factorial_dvd_factorial hk)

def mark (n : ℕ) : ℕ :=
  if 2 ≤ n ∧ n.gcd (min (n-1) 64).factorial = 1 then 1 else 0

theorem count_step (n : ℕ) :
    (n+1).primeCounting' ≤ n.primeCounting' + mark n := by
  rw [← Nat.primesBelow_card_eq_primeCounting',← Nat.primesBelow_card_eq_primeCounting',
      Nat.primesBelow_succ]
  split
  next hp =>
    have h := hp.two_le
    have e := (hp.coprime_factorial_of_lt (by omega : min (n-1) 64 < n)).gcd_eq_one
    rw [card_insert_of_notMem (by simp [Nat.mem_primesBelow])]
    simp only [mark,if_pos (And.intro h e),le_refl]
  next => exact Nat.le_add_right _ _

def tally : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | n+1, a, b => tally n (a+1) (b+mark a)

theorem tally_ok {n a b : ℕ} (hb : a.primeCounting' ≤ b) :
    (a+n).primeCounting' ≤ tally n a b := by
  induction n generalizing a b with
  | zero => exact hb
  | succ n ih =>
    rw [show a+(n+1) = a+1+n by omega, tally]
    exact ih ((count_step a).trans (Nat.add_le_add_right hb _))

def census (n : ℕ) := tally n 0 0

theorem census_ok (k : ℕ) : k.primeCounting' ≤ census k := by
  simpa only [Nat.zero_add,census] using tally_ok (n := k) (a := 0) (b := 0) (by decide)

theorem count_bound {k n b : ℕ} (h : k ≤ n) (hb : census n ≤ b) :
    k.primeCounting' ≤ b := (Nat.monotone_primeCounting' h).trans ((census_ok n).trans hb)

end SunTail
end

-- SunFold
section

end

-- SunRest
section
namespace SunAdjust
open Finset SunStart SunMiddle SunTotals

set_option maxHeartbeats 1200000 in
theorem rest {α : Type*} [DecidableEq α] {u v M : ℕ} {s : Finset α}
    {i : α} (f : α → ℕ) (hm : 0 < M) (total : ∏ j ∈ s, f j ∣ M)
    (sq : M < (u+1)*(u+1)) (cube : M ≤ v*v*v)
    (hi : i ∈ s) (top : ∀ j ∈ s, f j ≤ f i) :
    ∑ a ∈ s.erase i, f a ≤ u + s.card*v := by
  rcases (s.erase i).eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨j,hj,sec⟩ := exists_max_image _ f ne
  obtain ⟨ji,js⟩ := mem_erase.mp hj
  have bd : f j ≤ u := by
    have sub : ({j,i} : Finset α) ⊆ s := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact js
      · exact hi
    have prod := Nat.le_of_dvd hm ((prod_dvd_prod_of_subset _ _ f sub).trans total)
    simp only [prod_insert (show j ∉ ({i} : Finset α) by simpa using ji),prod_singleton] at prod
    have pp := (Nat.mul_le_mul_left (f j) (top _ js)).trans prod
    by_contra! h
    exact sq.not_ge ((Nat.mul_le_mul h h).trans pp)
  have small (a) (ha : a ∈ (s.erase i).erase j) : f a ≤ v := by
    obtain ⟨aj,h⟩ := mem_erase.mp ha
    obtain ⟨ai,hs⟩ := mem_erase.mp h
    have sub : ({a,j,i} : Finset α) ⊆ s := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact hs
      · exact js
      · exact hi
    have prod := Nat.le_of_dvd hm ((prod_dvd_prod_of_subset _ _ f sub).trans total)
    rw [prod_insert (by simp [aj,ai]),prod_insert (by simp [ji]),prod_singleton,← mul_assoc] at prod
    have b := (Nat.mul_le_mul (Nat.mul_le_mul_left (f a) (sec _ h)) (top _ hs)).trans
      (prod.trans cube)
    by_contra! big
    have x1 := Nat.pow_lt_pow_left big (by decide : (3:ℕ) ≠ 0)
    rw [show (3:ℕ) = 2+1 by decide, pow_succ, pow_succ (f a) 2, pow_two,pow_two] at x1
    exact x1.not_ge b
  rw [← Finset.add_sum_erase _ f hj]
  apply Nat.add_le_add bd
  calc
    _ ≤ ∑ _a ∈ (s.erase i).erase j, v := sum_le_sum small
    _ = ((s.erase i).erase j).card*v := by simp
    _ ≤ s.card*v := Nat.mul_le_mul_right _ (card_le_card
      ((erase_subset _ _).trans (erase_subset _ _)))

variable {k c P u v : ℕ} {J : ℕ → Fin k}

set_option maxHeartbeats 1200000 in
def Peak (J : ℕ → Fin k) (i : Fin k) : Prop :=
  i ∈ owners J ∧ ∀ j ∈ owners J, payment J j ≤ payment J i

set_option maxHeartbeats 1200000 in
theorem peak_exists (J : ℕ → Fin k) (hk : 3 ≤ k) : ∃ i : Fin k, Peak J i := by
  have yes : (owners J).Nonempty := ⟨J 2,mem_image_of_mem J
    (Nat.mem_primesBelow.mpr ⟨by omega,Nat.prime_two⟩)⟩
  obtain ⟨i,hi,top⟩ := exists_max_image _ (payment J) yes
  exact ⟨i,hi,top⟩

set_option maxHeartbeats 1200000 in
theorem center {i : Fin k} (peak : Peak J i) (price : payment J i ≤ c)
    (bound : k.primeCounting' ≤ P)
    (sq : (k-1).factorial < (u+1)*(u+1)) (cube : (k-1).factorial ≤ v*v*v) :
    Centered (k-1) (c+(u+P*v)) (deviation (k-1) i.val*c+(k-1)*(u+P*v)) (rows J) := by
  have budget := (rest (payment J) (Nat.factorial_pos _) (pay_product J) sq cube
    peak.1 peak.2).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ ((owner_exact J).trans bound)) u)
  apply centeredOfWeights
  · rw [rows_mass,← add_sum_erase _ _ peak.1]
    exact Nat.add_le_add price budget
  · rw [← add_sum_erase _ _ peak.1]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ price) (le_trans ?_ (Nat.mul_le_mul_left _ budget))
    rw [mul_sum]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by unfold deviation;omega)

end SunAdjust
end

-- SunPrefer
section
open Finset SunStart SunMiddle
namespace SunAdjust
variable {k r p a : ℕ} {J : ℕ → Fin k} {f : ℕ → ℕ}

set_option maxHeartbeats 1200000 in
def Pref (r : ℕ) (f : ℕ → ℕ) (J : ℕ → Fin k) : Prop :=
  ∀ p : ℕ, ∀ i : Fin k, f i.val < f (J p).val →
    (r+i.val).factorization p < (r+(J p).val).factorization p

set_option maxHeartbeats 1200000 in
theorem prefer (r : ℕ) (f : ℕ → ℕ) (pk : 0 < k) :
    ∃ J : ℕ → Fin k, Maxima r J ∧ Pref r f J := by
  obtain ⟨B,hB⟩ := choose_max r pk
  let x := fun p (i : Fin k) => (r+i.val).factorization p
  have ex (p : ℕ) : ∃ j : Fin k,
      (∀ i, x p i ≤ x p j) ∧ (∀ i : Fin k, f i.val < f j.val → x p i < x p j) := by
    let U := univ.filter (fun i => x p i = x p (B p))
    have ne : U.Nonempty := ⟨B p,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    obtain ⟨j,hj,least⟩ := exists_min_image U (fun i => f i.val) ne
    have eq := (mem_filter.mp hj).2
    have h (i) : x p i ≤ x p j := (hB p i).trans eq.ge
    refine ⟨j,h,fun i l => lt_of_le_of_ne (h i) ?_⟩
    intro e
    exact l.not_ge (least i (mem_filter.mpr ⟨mem_univ _,e.trans eq⟩))
  exact ⟨fun p => (ex p).choose,fun p => (ex p).choose_spec.1,
    fun p => (ex p).choose_spec.2⟩

set_option maxHeartbeats 1200000 in
theorem among {H : ℕ} (pos : 0 < H) (le : H ≤ k) (r : ℕ) :
    ∃ j : Fin k, H ∣ r+j.val := by
  by_cases d : r%H = 0
  · exact ⟨⟨0,by omega⟩, Nat.dvd_of_mod_eq_zero d⟩
  have b := Nat.mod_lt r pos
  refine ⟨⟨H-r%H,by omega⟩,r/H+1,?_⟩
  change r+(H-r%H) = _
  rw [Nat.mul_add,Nat.mul_one]
  have e := Nat.mod_add_div r H
  omega

set_option maxHeartbeats 1200000 in
theorem gets_from (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J) (i : Fin k)
    (div : p^a ∣ r+i.val) : p^a ∣ r+(J p).val :=
  (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mpr
    (((hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp div).trans (mx p i))

set_option maxHeartbeats 1200000 in
theorem gets_power (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (le : p^a ≤ k) : p^a ∣ r+(J p).val := by
  obtain ⟨i,hi⟩ := among (pow_pos hp.pos _) le r
  exact gets_from hr hp mx i hi

set_option maxHeartbeats 1200000 in
theorem gets_more (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (pick : Pref r f J) (le : p^a ≤ k)
    (other : ∃ i : Fin k, f i.val < f (J p).val ∧
      (i.val = (J p).val+p^a ∨ (J p).val = i.val+p^a)) :
    p*p^a ∣ r+(J p).val := by
  obtain ⟨i,less,e⟩ := other
  have dv := gets_power hr hp mx le
  have d : p^a ∣ r+i.val := by
    rcases e with e|e
    · rw [e,← Nat.add_assoc]
      exact dvd_add dv (dvd_refl _)
    · rw [e,← Nat.add_assoc] at dv
      exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr dv
  have t := (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp d
  rw [mul_comm,← pow_succ]
  exact (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mpr
    (t.trans_lt (pick p i less))

set_option maxHeartbeats 1200000 in
def against (j x : ℕ) := if j=x then 1 else 0

set_option maxHeartbeats 1200000 in
theorem center_more (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (pick : Pref r (deviation (k-1)) J) (le : p^a ≤ k)
    (far : p^a < deviation (k-1) (J p).val) : p*p^a ∣ r+(J p).val := by
  apply gets_more hr hp mx pick le
  have pp := pow_pos hp.pos a
  unfold deviation at *
  by_cases b : 2*(J p).val ≤ k-1
  · refine ⟨⟨(J p).val+p^a,by omega⟩,?_,Or.inl rfl⟩
    dsimp only
    omega
  · refine ⟨⟨(J p).val-p^a,by omega⟩,?_,Or.inr ?_⟩ <;> dsimp only <;> omega

set_option maxHeartbeats 1200000 in
theorem against_more (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (pick : Pref r (against (J p).val) J) (le : p^a ≤ k)
    (near : p^a ≤ max (J p).val (k-1-(J p).val)) : p*p^a ∣ r+(J p).val := by
  apply gets_more hr hp mx pick le
  have pp := pow_pos hp.pos a
  by_cases b : p^a ≤ (J p).val
  · refine ⟨⟨(J p).val-p^a,by omega⟩,?_,Or.inr ?_⟩
    · simp [against, show (J p).val ≠ (J p).val-p^a by omega]
    · dsimp only
      omega
  · refine ⟨⟨(J p).val+p^a,by omega⟩,?_,Or.inl rfl⟩
    simp [against,hp.ne_zero]

end SunAdjust
end

-- SunRescale
section
open SunMiddle
namespace SunAdjust

set_option maxHeartbeats 1400000 in
def gap (a b : ℕ) := (a-b)+(b-a)

set_option maxHeartbeats 1400000 in
def err (K i m j : ℕ) := 1+gap (m*(2*j)+K) (m*K+2*i)

set_option maxHeartbeats 1400000 in
theorem begin_at {k n S : ℕ} (hk : 3 ≤ k) (hn : k.factorial ≤ n)
    (ps : 0 < S) (lim : S ≤ (k-1).factorial) :
    ∃ r : ℕ, 0 < r ∧ Close (k-1) n r S 1 1 := by
  have h : k*(k-1).factorial = k.factorial := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using (Nat.factorial_succ (k-1)).symm
  have bound := (Nat.mul_le_mul_left k lim).trans (h.le.trans hn)
  let r := (2*n+S-(k-1)*S)/(2*S)
  have h2 : 0 < 2*S := by omega
  have hx : (k-1)*S + S = k*S := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have he := Nat.mod_add_div (2*n+S-(k-1)*S) (2*S)
  have ht := Nat.mod_lt (2*n+S-(k-1)*S) h2
  change _ + 2*S*r = _ at he
  have p : 0 < r := (Nat.le_div_iff_mul_le h2).mpr (by omega)
  rw [show 2*S*r = 2*r*S by ring] at he
  refine ⟨r,p,?_⟩
  unfold Close
  simp only [one_mul,mul_one,Nat.add_mul]
  constructor <;> omega

set_option maxHeartbeats 1400000 in
theorem change_block {K n S r m i j : ℕ} (hn : (K+1)*(m*S) ≤ n)
    (cp : Close K n r S 1 1) (ps : 0 < S) (hm : 0 < m)
    (dv : m ∣ r+i) (fit : err K i m j < m*K) :
    ∃ r' : ℕ, 0 < r' ∧ r+i = m*(r'+j) ∧ Close K n r' (m*S) m (err K i m j) := by
  let e := err K i m j
  have b1 : m*(2*j)+K+1 ≤ m*K+2*i+e := by unfold e err gap;omega
  have b2 : m*K+2*i+1 ≤ m*(2*j)+K+e := by unfold e err gap;omega
  obtain ⟨lo,hi⟩ := cp
  simp only [one_mul,mul_one] at lo hi
  have big : 2*(K+1)*m ≤ 2*r+K+1 := by
    apply Nat.le_of_mul_le_mul_right _ ps
    calc
      2*(K+1)*m*S = 2*((K+1)*(m*S)) := by ring
      _ ≤ 2*n := Nat.mul_le_mul_left _ hn
      _ ≤ (2*r+K)*S+S := hi
      _ = _ := by ring
  have pos : m*j < r+i := by
    change e < m*K at fit
    rw [show 2*(K+1)*m=2*(m*K)+2*m by ring] at big
    rw [show m*(2*j)=2*(m*j) by ring] at b1
    omega
  obtain ⟨q,eq⟩ := dv
  rw [eq] at pos
  have hq := Nat.lt_of_mul_lt_mul_left pos
  let t := q-j
  have eq' : r+i = m*(t+j) := by rwa [show t+j = q from Nat.sub_add_cancel hq.le]
  refine ⟨t,Nat.sub_pos_of_lt hq,eq',?_⟩
  have a : (2*t+K)*m+1 ≤ 2*r+K+e := by
    rw [show (2*t+K)*m=2*(m*t)+m*K by ring]
    rw [show m*(2*j)=2*(m*j) by ring] at b2
    rw [Nat.mul_add] at eq'
    omega
  have b : 2*r+K+1 ≤ (2*t+K)*m+e := by
    rw [show (2*t+K)*m=2*(m*t)+m*K by ring]
    rw [show m*(2*j)=2*(m*j) by ring] at b1
    rw [Nat.mul_add] at eq'
    omega
  have x := Nat.mul_le_mul_right S a
  have y := Nat.mul_le_mul_right S b
  simp only [Nat.add_mul,one_mul] at x y lo hi
  have lo' : (2*t+K)*m*S ≤ 2*n+e*S := by simp only [Nat.add_mul];omega
  have hi' : 2*n ≤ (2*t+K)*m*S+e*S := by simp only [Nat.add_mul];omega
  constructor
  · change _ ≤ 2*m*n+e*(m*S)
    convert Nat.mul_le_mul_left m lo' using 1 <;> ring
  · change _ ≤ _+e*(m*S)
    convert Nat.mul_le_mul_left m hi' using 1 <;> ring

end SunAdjust
end

-- SunCell
section
open SunStart SunMiddle Finset
namespace SunAdjust

set_option maxHeartbeats 1000000 in
structure Cell where
  p : ℕ
  a : ℕ
  b : ℕ
  u : ℕ

set_option maxHeartbeats 1000000 in
def Cell.good (h : Cell) (k y : ℕ) : Prop :=
  h.p^h.a ≤ k ∧ h.p^h.b ∣ y ∧ ¬h.u ∣ y

set_option maxHeartbeats 1000000 in
def State (k y : ℕ) (xs : List Cell) : Prop :=
  (∀ x ∈ xs, x.good k y) ∧ ∀ p ∈ k.primesBelow, ∃ x ∈ xs, x.p = p

set_option maxHeartbeats 1000000 in
def lows : List Cell → ℕ
  | [] => 1
  | x::xs => Nat.lcm (x.p^x.b) (lows xs)

set_option maxHeartbeats 1000000 in
theorem lows_dvd {k y : ℕ} {xs : List Cell} (live : State k y xs) : lows xs ∣ y := by
  have yes := live.1
  clear live
  induction xs with
  | nil => exact one_dvd _
  | cons x xs ih =>
    exact Nat.lcm_dvd (yes x List.mem_cons_self).2.1
      (ih (fun w hw => yes w (List.mem_cons_of_mem _ hw)))

set_option maxHeartbeats 1000000 in
def refineCell (p b : ℕ) (on : Bool) (x : Cell) : Cell :=
  if x.p = p then (if on then {x with b := b} else {x with u := p^b}) else x

set_option maxHeartbeats 1000000 in
theorem down {k y : ℕ} {xs : List Cell} (live : State k y xs) (p b : ℕ) (on : Bool)
    (test : on = decide (p^b ∣ y)) : State k y (xs.map (refineCell p b on)) := by
  constructor
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨h,d,n⟩ := live.1 w hw
    unfold refineCell
    split
    next e =>
      subst p
      split
      next t => exact ⟨h,of_decide_eq_true (test.symm.trans t),n⟩
      next t => exact ⟨h,d,fun u => t (test.trans (decide_eq_true u))⟩
    next => exact ⟨h,d,n⟩
  · intro q hq
    obtain ⟨x,hx,e⟩ := live.2 _ hq
    refine ⟨_,List.mem_map_of_mem hx,?_⟩
    unfold refineCell
    split
    · split <;> exact e
    · exact e

set_option maxHeartbeats 1000000 in
def start (ps : List (ℕ × ℕ)) : List Cell :=
  ps.map fun v => ⟨v.1,v.2,0,0⟩

set_option maxHeartbeats 1000000 in
def initTest (k : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  decide ((∀ z ∈ ps, z.1^z.2 ≤ k) ∧ (∀ p ∈ k.primesBelow, p ∈ ps.map Prod.fst))

set_option maxHeartbeats 1000000 in
theorem init_ok {k y : ℕ} {ps : List (ℕ × ℕ)} (hy : 0 < y) (h : initTest k ps = true) :
    State k y (start ps) := by
  unfold initTest at h
  obtain ⟨le,cov⟩ := of_decide_eq_true h
  constructor
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact ⟨le z hz,by simp,by simp [hy.ne']⟩
  · intro p hp
    obtain ⟨z,hz,e⟩ := List.mem_map.mp (cov p hp)
    exact ⟨_,List.mem_map_of_mem hz,e⟩

end SunAdjust
end

-- SunWindow
section
namespace SunAdjust
open SunStart SunMiddle

set_option maxHeartbeats 1200000 in
def firstMask (K i : ℕ) (x : Cell) : Bool :=
  let H := x.p^x.a
  decide (¬x.u ∣ H ∧ (H < deviation K i → ¬x.u ∣ x.p*H))

set_option maxHeartbeats 1200000 in
def secondMask (K m j i : ℕ) (x : Cell) : Bool :=
  let H := x.p^x.a
  if i = j then
    decide (¬x.u ∣ m*H ∧ (H ≤ max j (K-j) → ¬x.u ∣ m*(x.p*H)))
  else
    decide (x.p^x.b ∣ m*gap i j ∧ ¬(x.u ∣ m*H ∧ x.u ∣ m*gap i j))

set_option maxHeartbeats 1200000 in
theorem gap_dvd {m a i j r : ℕ} (hi : a ∣ m*(r+i)) (hj : a ∣ m*(r+j)) :
    a ∣ m*gap i j := by
  unfold gap
  rw [Nat.mul_add]
  apply dvd_add
  · simpa only [← Nat.mul_sub,Nat.add_sub_add_left] using Nat.dvd_sub hi hj
  · simpa only [← Nat.mul_sub,Nat.add_sub_add_left] using Nat.dvd_sub hj hi

set_option maxHeartbeats 1200000 in
theorem gap_back {m a i j r : ℕ} (hi : a ∣ m*(r+i)) (d : a ∣ m*gap i j) :
    a ∣ m*(r+j) := by
  by_cases ord : i ≤ j
  · rw [show gap i j = j-i by unfold gap;omega] at d
    rw [show r+j = (r+i)+(j-i) by omega,Nat.mul_add]
    exact dvd_add hi d
  · rw [show gap i j = i-j by unfold gap;omega] at d
    rw [show r+i = (r+j)+(i-j) by omega,Nat.mul_add] at hi
    exact (Nat.dvd_add_iff_left d).mpr hi

variable {k r m y : ℕ} {J : ℕ → Fin k} {x : Cell} {i j : Fin k}

set_option maxHeartbeats 1200000 in
theorem first_ok (hr : 0 < r) (mx : Maxima r J)
    (pref : Pref r (deviation (k-1)) J) (prime : x.p.Prime)
    (owner : J x.p = i) (cell : x.good k (r+i.val)) :
    firstMask (k-1) i.val x = true := by
  subst i
  obtain ⟨le,_,bad⟩ := cell
  exact decide_eq_true (And.intro
    (fun d => bad (dvd_trans d (gets_power hr prime mx le)))
    (fun b d => bad (dvd_trans d (center_more hr prime mx pref le b))))

set_option maxHeartbeats 1200000 in
theorem lower_at (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J) (prime : x.p.Prime)
    (owner : J x.p = i) (cell : x.good k (m*(r+j.val))) :
    x.p^x.b ∣ m*gap i.val j.val := by
  have dd := cell.2.1
  apply gap_dvd _ dd
  apply (prime.pow_dvd_iff_le_factorization (Nat.mul_pos hm (Nat.add_pos_left hr i.val)).ne').mpr
  have hl := (prime.pow_dvd_iff_le_factorization (Nat.mul_pos hm (Nat.add_pos_left hr j.val)).ne').mp dd
  rw [Nat.factorization_mul hm.ne' (Nat.add_pos_left hr j.val).ne',Finsupp.add_apply] at hl
  rw [Nat.factorization_mul hm.ne' (Nat.add_pos_left hr i.val).ne',Finsupp.add_apply,← owner]
  exact hl.trans (Nat.add_le_add_left (mx x.p j) _)

set_option maxHeartbeats 1200000 in
theorem second_ok (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J)
    (pref : Pref r (against j.val) J) (prime : x.p.Prime)
    (owner : J x.p = i) (cell : x.good k (m*(r+j.val))) :
    secondMask (k-1) m j.val i.val x = true := by
  have all := lower_at hr hm mx prime owner cell
  subst i
  obtain ⟨le,_,bad⟩ := cell
  have hi := Nat.mul_dvd_mul_left m (gets_power hr prime mx le)
  unfold secondMask
  dsimp only
  split
  next eq =>
    have e := Fin.ext eq
    subst j
    exact decide_eq_true (And.intro (fun d => bad (dvd_trans d hi))
      (fun b d => bad (dvd_trans d (Nat.mul_dvd_mul_left m (against_more hr prime mx pref le b)))))
  next => exact decide_eq_true (And.intro all (fun t => bad (gap_back (t.1.trans hi) t.2)))

end SunAdjust
end

-- SunPrices
section
open Finset SunStart SunMiddle
namespace SunAdjust

set_option maxHeartbeats 1200000 in
def bill (k i w : ℕ) (xs : List Cell) (f : Cell → Bool) :=
  let A := i.factorial * (k-1-i).factorial
  let u := ((xs.filter f).map Cell.p).prod
  Nat.gcd A (u^w)

variable {k r m w y : ℕ} {J : ℕ → Fin k} {i j : Fin k} {xs : List Cell}

set_option maxHeartbeats 1200000 in
theorem price (state : State k y xs) (bound : (k-1).factorial < 2^w)
    {f : Cell → Bool} (adm : ∀ x ∈ xs, x.p.Prime → J x.p = i → f x = true) :
    payment J i ≤ bill k i.val w xs f := by
  let u := ((xs.filter f).map Cell.p).prod
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (u^w) (cap_pos i))
  apply Nat.dvd_gcd (pay_cap J i)
  by_cases z : u^w = 0
  · rw [z]
    exact dvd_zero _
  apply (Nat.factorization_le_iff_dvd (pay_pos J i).ne' z).mp
  intro p
  by_cases pr : p.Prime
  · by_cases d : p ∣ payment J i
    · obtain ⟨q,hq,dq⟩ := pr.prime.exists_mem_finset_dvd d
      obtain ⟨qprime,own⟩ := mem_filter.mp hq
      have eq : p = q := ((Nat.dvd_prime (Nat.prime_of_mem_primesBelow qprime)).mp
        (pr.dvd_of_dvd_pow dq)).resolve_left pr.ne_one
      subst q
      obtain ⟨x,hx,ex⟩ := state.2 p qprime
      have ok := adm x hx (by rwa [ex]) (by rwa [ex])
      have dp : p ∣ u := List.dvd_prod (List.mem_map.mpr
        ⟨x,List.mem_filter.mpr ⟨hx,ok⟩,ex⟩)
      have cap : p ^ (payment J i).factorization p ≤ (k-1).factorial := by
        apply Nat.le_of_dvd (Nat.factorial_pos _)
        exact (Nat.ordProj_dvd _ _).trans ((pay_cap J i).trans (cap_budget i))
      have lt : (payment J i).factorization p ≤ w := by
        by_contra! gt
        exact bound.not_ge (((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) gt.le).trans
          (Nat.pow_le_pow_left pr.two_le _)).trans cap)
      exact (pr.pow_dvd_iff_le_factorization z).mp
        ((Nat.pow_dvd_pow p lt).trans (pow_dvd_pow_of_dvd dp w))
    · have hz : (payment J i).factorization p = 0 := by
        by_contra ne
        have one := (pr.pow_dvd_iff_le_factorization (pay_pos J i).ne').mpr
          (show 1 ≤ (payment J i).factorization p from Nat.pos_of_ne_zero ne)
        rw [pow_one] at one
        exact d one
      simp [hz]
  · simp [Nat.factorization_eq_zero_of_not_prime _ pr]

set_option maxHeartbeats 1200000 in
def elsewhere (K m j : ℕ) (x : Cell) : Bool :=
  let Q := x.p^x.b
  decide (Q ≤ Nat.gcd Q m * max j (K-j))

set_option maxHeartbeats 1200000 in
theorem can_leave (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J)
    {x : Cell} (prime : x.p.Prime) (owner : J x.p = i) (cell : x.good k (m*(r+j.val)))
    (ne : i ≠ j) : elsewhere (k-1) m j.val x = true := by
  have a := Nat.dvd_gcd_mul_iff_dvd_mul.mpr (lower_at hr hm mx prime owner cell)
  have pos : 0 < gap i.val j.val := by
    have t : i.val ≠ j.val := fun h => ne (Fin.ext h)
    unfold gap
    omega
  exact decide_eq_true (le_trans
    (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left m (pow_pos prime.pos _)) pos) a)
    (Nat.mul_le_mul_left _ (by unfold gap;omega)))

set_option maxHeartbeats 1200000 in
theorem size_bound (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J)
    (state : State k (m*(r+j.val)) xs) :
    (owners J).card ≤ (xs.filter (elsewhere (k-1) m j.val)).length + 1 := by
  let ys := xs.filter (elsewhere (k-1) m j.val)
  have sub : owners J ⊆ insert j ((ys.map (fun x => J x.p)).toFinset) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    by_cases eq : J p = j
    · exact mem_insert.mpr (Or.inl eq)
    obtain ⟨x,hx,e⟩ := state.2 p hp
    have pr : x.p.Prime := by rw [e];exact Nat.prime_of_mem_primesBelow hp
    have d := can_leave hr hm mx pr (by rw [e] : J x.p = J p) (state.1 x hx) eq
    exact mem_insert.mpr (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨x,List.mem_filter.mpr ⟨hx,d⟩,congrArg J e⟩)))
  apply (card_le_card sub).trans
  apply (card_insert_le ..).trans
  simpa only [List.length_map] using Nat.add_le_add_right
    (List.toFinset_card_le (ys.map (fun x => J x.p))) 1

end SunAdjust
end

-- SunAnchor
section
namespace SunAdjust
open SunStart SunMiddle

def innerMask (K i : ℕ) (x : Cell) : Bool :=
  firstMask K i x &&
    decide (x.p = 3 → 9 ≤ i → i+9 ≤ K → ¬ x.u ∣ 27)

theorem both_sides {k r : ℕ} {J : ℕ → Fin k} {i : Fin k}
    (hr : 0 < r) (mx : Maxima r J) (owner : J 3 = i)
    (lo : 9 ≤ i.val) (hi : i.val+9 ≤ k-1) : 27 ∣ r+i.val := by
  have h3 : Nat.Prime 3 := by decide
  have hk := i.isLt
  have d : 9 ∣ r+i.val := by
    rw [← owner]
    exact gets_power (a:=2) hr h3 mx (by change 9 ≤ k;omega)
  have any (j : Fin k) (h : 27 ∣ r + j.val) : 27 ∣ r+i.val := by
    rw [← owner]
    exact gets_from (a:=3) hr h3 mx j h
  have one : 27 ∣ r+(i.val-9) ∨ 27 ∣ r+i.val ∨ 27 ∣ r+(i.val+9) := by omega
  rcases one with a|a|a
  · exact any ⟨i.val-9,by omega⟩ a
  · exact a
  · exact any ⟨i.val+9,by omega⟩ a

theorem inner_ok {k r : ℕ} {J : ℕ → Fin k} {x : Cell} {i : Fin k}
    (hr : 0 < r) (mx : Maxima r J)
    (pref : Pref r (deviation (k-1)) J) (prime : x.p.Prime)
    (owner : J x.p = i) (cell : x.good k (r+i.val)) :
    innerMask (k-1) i.val x = true := by
  simp only [innerMask, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨first_ok hr mx pref prime owner cell, ?_⟩
  intro eq lo hi d
  rw [eq] at owner
  exact cell.2.2 (d.trans (both_sides hr mx owner lo hi))

end SunAdjust
end

-- Sun20Criterion
section
namespace SunMiddle
open SunBlock SunTotals

def Layout20 (k S W e C Z : ℕ) (paid : List ℕ) : Prop :=
  ∀ {n r : ℕ} {fixed : List Row}, fixed.map Prod.fst = paid →
    0 < r → S ≤ (k-1).factorial →
    (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i) →
    Protected k r fixed →
    Centered (k-1) C Z fixed → Close (k-1) n r S W e → Block k n (SunExact.G k)

theorem chooseBlock20 {k n r S W e C Z : ℕ} {fixed : List Row}
    (hr : 0 < r) (small : S ≤ (k-1).factorial)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (guarded : Protected k r fixed)
    (center : Centered (k-1) C Z fixed) (near : Close (k-1) n r S W e)
    (layout : Layout20 k S W e C Z (fixed.map Prod.fst)) : Block k n (SunExact.G k) :=
  layout rfl hr small already guarded center near

end SunMiddle

namespace Sun20Criterion
open SunMiddle SunAffine

set_option maxHeartbeats 1800000 in
def fullMass (k C : ℕ) := C+k+2*4000

set_option maxHeartbeats 1800000 in
def fullSkew (k Z : ℕ) := Z+(k-1)*(k+2*4000)

set_option maxHeartbeats 1800000 in
def lam (_k m : ℕ) : ℕ :=
  if m=1 then 80 else if m ≤ 3 then 75 else if m=4 then 60 else if m ≤ 64 then 65 else 52

set_option maxHeartbeats 1800000 in
def twiceQ (_k m : ℕ) : ℕ :=
  if m=1 then 86 else if m ≤ 3 then 82 else if m=4 then 85 else if m ≤ 64 then 78 else 76

set_option maxHeartbeats 1800000 in
def A (k m S e C Z : ℕ) : Prop :=
  100*C + lam k m*S ≤ 100*S ∧
  100*(e*S+m*Z) + m*(100-twiceQ k m)*(k-1)*C ≤ m*(100-twiceQ k m)*(k-1)*S

set_option maxHeartbeats 1800000 in
def Local (k m S P : ℕ) : Prop :=
  ∀ {e C Z : ℕ} {paid : List ℕ}, 0 < m →
    A k m S e (fullMass k C) (fullSkew k Z) →
    paid.Nodup → (∀ i ∈ paid, i < k) → paid.length ≤ P →
    Layout20 k S m e C Z paid

set_option maxHeartbeats 1800000 in
theorem layout {k m S P e C Z : ℕ} {paid : List ℕ}
    (hm : 0 < m) (h : A k m S e (fullMass k C) (fullSkew k Z))
    (cert : Local k m S P)
    (nd : paid.Nodup) (bd : ∀ i ∈ paid, i<k) (few : paid.length ≤ P) :
    Layout20 k S m e C Z paid := cert hm h nd bd few

end Sun20Criterion
end

-- SunPolicy20
section
namespace SunAdjust20
open SunAdjust
open SunStart SunMiddle Sun20Criterion

set_option maxHeartbeats 1200000 in
structure Family where
  S : ℕ
  P : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  fields : List (ℕ × ℕ)
  jobs : List (ℕ × ℕ)

set_option maxHeartbeats 1200000 in
def Jobs (k : ℕ) (z : Family) : Prop :=
  ∀ j ∈ z.jobs, Local k j.1 (j.1*z.S) j.2

set_option maxHeartbeats 1200000 in
def Safe (k : ℕ) (z : Family) : Prop :=
  3 ≤ k ∧ 0 < z.S ∧ z.S ≤ (k-1).factorial ∧
  SunTail.census k ≤ z.P ∧ (k-1).factorial < (z.u+1)*(z.u+1) ∧
  (k-1).factorial ≤ z.v*z.v*z.v ∧ (k-1).factorial < 2^z.w ∧
  initTest k z.fields = true ∧ (1,z.P) ∈ z.jobs

set_option maxHeartbeats 1200000 in
instance (k : ℕ) (z : Family) : Decidable (Safe k z) := by unfold Safe;infer_instance

set_option maxHeartbeats 1200000 in
def Adequate (k : ℕ) (z : Family) (m e i c : ℕ) : Prop :=
  let E := z.u+z.P*z.v
  A k m (m*z.S) e (Sun20Criterion.fullMass k (c+E)) (Sun20Criterion.fullSkew k (deviation (k-1) i*c+(k-1)*E))

set_option maxHeartbeats 1200000 in
instance (k : ℕ) (z : Family) (m e i c : ℕ) : Decidable (Adequate k z m e i c) := by
  unfold Adequate A
  dsimp only
  infer_instance

set_option maxHeartbeats 1200000 in
inductive Tree
  | keep
  | move (m j P : ℕ)
  | test (p b : ℕ) (no yes : Tree)

set_option maxHeartbeats 1200000 in
def moveOK (k : ℕ) (z : Family) (i : ℕ) (xs : List Cell) (m j P : ℕ) : Bool :=
  let e := err (k-1) i m j
  decide (0 < m ∧ j < k ∧ m ∣ lows xs ∧ m*z.S ≤ (k-1).factorial ∧ e < m*(k-1) ∧
          (m,P) ∈ z.jobs ∧ min z.P ((xs.filter (elsewhere (k-1) m j)).length+1) ≤ P) &&
    (List.range k).all (fun a => decide (Adequate k z m e a
      (bill k a z.w xs (secondMask (k-1) m j a))))

set_option maxHeartbeats 1200000 in
def testTree (k : ℕ) (z : Family) (i : ℕ) : Tree → List Cell → Bool
  | .keep, xs => decide (Adequate k z 1 1 i (bill k i z.w xs (innerMask (k-1) i)))
  | .move m j P, xs => moveOK k z i xs m j P
  | .test p b no yes, xs =>
      testTree k z i no (xs.map (refineCell p b false)) &&
      testTree k z i yes (xs.map (refineCell p b true))

variable {k n m r P c e : ℕ} {z : Family} {J : ℕ → Fin k} {i : Fin k}

set_option maxHeartbeats 1200000 in
theorem use_site (safe : Safe k z) (jobs : Jobs k z) (hm : 0 < m) (hr : 0 < r)
    (lim : m*z.S ≤ (k-1).factorial) (near : Close (k-1) n r (m*z.S) m e)
    (mx : Maxima r J) (peak : Peak J i) (cost : payment J i ≤ c)
    (enough : Adequate k z m e i.val c) (job : (m,P) ∈ z.jobs) (size : (owners J).card ≤ P) :
    SunBlock.Block k n (SunExact.G k) := by
  obtain ⟨_,_,_,count,sq,cube,_⟩ := safe
  have cnt := (SunTail.census_ok k).trans count
  have ready := center peak cost cnt sq cube
  have nd := distinct J
  have valid : ∀ t ∈ (rows J).map Prod.fst, t < k := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact all_lt J _ ha
  have length : ((rows J).map Prod.fst).length ≤ P := by
    rw [List.length_map,rows,List.length_map,Finset.length_toList]
    exact size
  have cert : Local k m (m*z.S) P := jobs _ job
  exact chooseBlock20 hr lim (fixed_goods J) (protected_rows mx) ready near
    (Sun20Criterion.layout hm enough cert nd valid length)

end SunAdjust20
end

-- SunJump20
section
namespace SunAdjust20
open SunAdjust
open SunStart SunMiddle

variable {k n r m j P : ℕ} {z : Family} {J : ℕ → Fin k} {i : Fin k} {xs : List Cell}

set_option maxHeartbeats 1200000 in
theorem jump (safe : Safe k z) (jobs : Jobs k z) (hn : k.factorial ≤ n)
    (cp : Close (k-1) n r z.S 1 1) (live : State k (r+i.val) xs)
    (ok : moveOK k z i.val xs m j P = true) :
    SunBlock.Block k n (SunExact.G k) := by
  simp only [moveOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hm,hj,div,lim,fit,valid,room⟩,steps⟩ := ok
  have separate := safe
  obtain ⟨hk,ps,_,count,_,_,large,_⟩ := separate
  have dv := div.trans (lows_dvd live)
  have eq : k-1+1 = k := Nat.sub_add_cancel (by omega)
  have bound : (k-1+1)*(m*z.S) ≤ n := by
    apply (Nat.mul_le_mul_left _ lim).trans
    rw [← Nat.factorial_succ,eq]
    exact hn
  obtain ⟨t,ht,change,near⟩ := change_block bound cp ps hm dv fit
  let anchor : Fin k := ⟨j,hj⟩
  obtain ⟨H,mx,pref⟩ := prefer t (against anchor.val) (by omega : 0 < k)
  obtain ⟨a,peak⟩ := peak_exists H hk
  rw [change] at live
  have adjusted : State k (m*(t+anchor.val)) xs := live
  have pay : payment H a ≤ bill k a.val z.w xs (secondMask (k-1) m j a.val) :=
    price adjusted large fun x hx prime own =>
      second_ok ht hm mx pref prime own (adjusted.1 x hx)
  have few : (owners H).card ≤ P :=
    le_trans (le_min ((owner_exact H).trans ((SunTail.census_ok k).trans count))
      (size_bound ht hm mx adjusted)) room
  exact use_site safe jobs hm ht lim near mx peak pay
    (steps a.val (List.mem_range.mpr a.isLt)) valid few

set_option maxHeartbeats 1200000 in
theorem cover (safe : Safe k z) (jobs : Jobs k z) (hn : k.factorial ≤ n)
    (hr : 0 < r) (cp : Close (k-1) n r z.S 1 1)
    (mx : Maxima r J) (pref : Pref r (deviation (k-1)) J) (peak : Peak J i)
    (live : State k (r+i.val) xs) {T : Tree} (ok : testTree k z i.val T xs = true) :
    SunBlock.Block k n (SunExact.G k) := by
  induction T generalizing xs with
  | keep =>
    have h := safe
    obtain ⟨_,_,lim,count,_,_,large,_,job⟩ := h
    have pay : payment J i ≤ bill k i.val z.w xs (innerMask (k-1) i.val) :=
      price live large fun x hx prime own => inner_ok hr mx pref prime own (live.1 x hx)
    simp only [testTree,decide_eq_true_eq] at ok
    exact use_site safe jobs (by decide : 0 < 1) hr (by simpa only [Nat.one_mul] using lim)
      (by simpa only [Nat.one_mul] using cp) mx peak pay ok job
      ((owner_exact J).trans ((SunTail.census_ok k).trans count))
  | move m j P => exact jump safe jobs hn cp live ok
  | test p b no yes left right =>
    simp only [testTree,Bool.and_eq_true] at ok
    cases h : decide (p^b ∣ r+i.val) with
    | false => exact left (down live p b false h.symm) ok.1
    | true => exact right (down live p b true h.symm) ok.2

set_option maxHeartbeats 1200000 in
def run (k : ℕ) (z : Family) : ℕ → List Tree → Bool
  | _, [] => true
  | a, T::ts => testTree k z a T (start z.fields) && run k z (a+1) ts

set_option maxHeartbeats 1200000 in
def Covered (k : ℕ) (z : Family) (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → ∃ t, testTree k z i t (start z.fields) = true

set_option maxHeartbeats 1200000 in
theorem run_ok {a : ℕ} {ts : List Tree} (h : run k z a ts = true) :
    Covered k z a (a+ts.length) := by
  induction ts generalizing a with
  | nil =>
    intro i hi low
    rw [List.length_nil] at low
    omega
  | cons t ts ih =>
    simp only [run,Bool.and_eq_true] at h
    intro i hi low
    rw [List.length_cons] at low
    rcases hi.eq_or_lt with rfl|more
    · exact ⟨t,h.1⟩
    · exact ih h.2 i more (by omega)

set_option maxHeartbeats 1200000 in
theorem combine {a b c : ℕ} (left : Covered k z a b) (right : Covered k z b c) :
    Covered k z a c := by
  intro i lo hi
  rcases lt_or_ge i b with e|e
  · exact left i lo e
  · exact right i e hi

set_option maxHeartbeats 1200000 in
theorem adjusted (safe : Safe k z) (jobs : Jobs k z) (checked : Covered k z 0 k) :
    SunExact.BlockAt k := by
  intro n hn
  have h := safe
  obtain ⟨hk,hs,lim,_,_,_,_,init,_⟩ := h
  obtain ⟨r,hr,cp⟩ := begin_at hk hn hs lim
  obtain ⟨J,mx,pref⟩ := prefer r (deviation (k-1)) (by omega : 0 < k)
  obtain ⟨i,peak⟩ := peak_exists J hk
  obtain ⟨T,test⟩ := checked i.val (Nat.zero_le _) i.isLt
  exact cover safe jobs hn hr cp mx pref peak (init_ok (Nat.add_pos_left hr _) init) test

end SunAdjust20
end

-- SunFamily20
section
namespace SunAdjust20
open SunAdjust

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
def family20 : Family := ⟨9932111872,8,348776576,524288,57,[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],[(1, 8), (2, 7), (3, 7), (4, 7), (5, 6), (6, 6), (7, 6), (8, 6), (9, 6), (11, 6), (12, 6), (21, 6), (32, 6), (33, 6), (64, 6), (288, 5)]⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem safe20 : Safe 20 family20 := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
def Pass (i : ℕ) (xs : List Cell) : Prop :=
  ∃ t, testTree 20 family20 i t xs = true

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem branch {i : ℕ} {xs : List Cell} (p b : ℕ)
    (left : Pass i (xs.map (refineCell p b false)))
    (right : Pass i (xs.map (refineCell p b true))) : Pass i xs := by
  obtain ⟨t,ht⟩ := left
  obtain ⟨u,hu⟩ := right
  refine ⟨.test p b t u, ?_⟩
  simp only [testTree,ht,hu,Bool.and_self]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem sole {i : ℕ} (a : Pass i (start family20.fields)) :
    Covered 20 family20 i (i+1) := by
  intro j l u
  have e : j = i := by omega
  exact e.symm ▸ a

end SunAdjust20
end

-- SunCase20P00
section
namespace SunAdjust20
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0L := (start family20.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 7 8 6))) (.test 11 2 (.test 13 1 .keep (.move 7 9 6)) (.test 13 1 (.test 17 1 .keep (.move 7 8 6)) (.move 7 8 6)))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 3 7 7)) (.test 11 2 (.test 13 1 .keep (.move 3 7 7)) (.move 3 6 7))))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 5 8 6))) (.test 11 2 (.test 13 1 .keep (.move 11 9 6)) (.move 11 9 6))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 3 6 7))) (.test 11 2 (.test 13 1 .keep (.move 3 7 7)) (.move 3 6 7))) (.test 11 1 (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 7 8 6)) (.move 5 8 6)) (.move 3 7 7)) (.move 3 6 7)))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 3 7 7))) (.test 11 2 (.test 13 1 .keep (.move 7 9 6)) (.move 33 9 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 3 7 7)) (.move 3 6 7)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 3 7 7))) (.test 11 2 (.test 13 1 .keep (.move 3 7 7)) (.move 11 9 6))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 21 9 6)) (.move 3 6 7)) (.test 11 1 (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 3 6 7)) (.move 3 6 7)) (.move 3 7 7)) (.move 3 6 7)))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 3 7 7))) (.test 11 2 (.test 13 1 .keep (.move 7 9 6)) (.move 33 9 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 3 7 7)) (.move 3 6 7)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 9 8 6)) (.test 11 2 (.test 13 1 .keep (.move 3 7 7)) (.move 11 9 6))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 9 8 6)) (.move 3 6 7)) (.move 9 8 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0L : Pass 0 x0L :=
  ⟨t0L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0R := (start family20.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RL := x0R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 2 5 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RL : Pass 0 x0RL :=
  ⟨t0RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RR := x0R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRL := x0RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 11 9 6)))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 2 4 7)))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 2 5 7))) (.test 17 1 (.test 19 1 .keep (.move 2 4 7)) (.move 2 5 7))) (.test 11 2 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 11 9 6))))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 4 7 7)))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 2 5 7)))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 7 7)) (.move 4 7 7)) (.move 5 9 6)))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.test 7 2 (.move 2 4 7) (.move 4 7 7))))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 7 1 (.move 2 5 7) (.move 3 6 7)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.move 3 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 4 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 4 7 7))) (.move 4 7 7))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 4 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 4 7 7))) (.move 4 7 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RRL : Pass 0 x0RRL :=
  ⟨t0RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRR := x0RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRL := x0RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 11 9 6)))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 2 4 7)))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 7 7)) (.move 4 7 7)) (.move 4 7 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.move 3 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 12 9 6) (.test 7 2 (.move 12 9 6) (.move 32 9 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 9 9 6) (.test 7 2 (.move 9 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RRRL : Pass 0 x0RRRL :=
  ⟨t0RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRR := x0RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRL := x0RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 11 9 6)))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 2 4 7)))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 7 7)) (.move 4 7 7)) (.move 4 7 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.move 3 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RRRRL : Pass 0 x0RRRRL :=
  ⟨t0RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRR := x0RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRL := x0RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 11 9 6)))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 2 4 7)))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 7 7)) (.move 4 7 7)) (.move 4 7 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.move 3 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RRRRRL : Pass 0 x0RRRRRL :=
  ⟨t0RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRR := x0RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRRL := x0RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 11 9 6)))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 2 4 7)))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 7 7)) (.move 4 7 7)) (.move 4 7 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.move 3 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 8 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 64 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RRRRRRL : Pass 0 x0RRRRRRL :=
  ⟨t0RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRRR := x0RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRRRL := x0RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 11 9 6)))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 2 4 7)))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 7 7)) (.move 4 7 7)) (.move 4 7 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.move 3 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 8 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RRRRRRRL : Pass 0 x0RRRRRRRL :=
  ⟨t0RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRRRR := x0RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRRRRL := x0RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 11 9 6)))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 2 4 7)))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 7 7)) (.move 4 7 7)) (.move 4 7 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.move 3 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 8 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RRRRRRRRL : Pass 0 x0RRRRRRRRL :=
  ⟨t0RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRRRRR := x0RRRRRRRR.map (refineCell 2 12 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRRRRRL := x0RRRRRRRRR.map (refineCell 2 13 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 11 9 6)))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 2 4 7)))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 7 7)) (.move 4 7 7)) (.move 4 7 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.move 3 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 8 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RRRRRRRRRL : Pass 0 x0RRRRRRRRRL :=
  ⟨t0RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRRRRRR := x0RRRRRRRRR.map (refineCell 2 13 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRRRRRRL := x0RRRRRRRRRR.map (refineCell 2 14 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 11 9 6)))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 2 4 7)))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 7 7)) (.move 4 7 7)) (.move 4 7 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.move 3 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 8 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RRRRRRRRRRL : Pass 0 x0RRRRRRRRRRL :=
  ⟨t0RRRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRRRRRRR := x0RRRRRRRRRR.map (refineCell 2 14 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRRRRRRRL := x0RRRRRRRRRRR.map (refineCell 2 15 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RRRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 11 9 6)))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 2 4 7)))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 7 7)) (.move 4 7 7)) (.move 4 7 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.move 3 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 8 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RRRRRRRRRRRL : Pass 0 x0RRRRRRRRRRRL :=
  ⟨t0RRRRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRRRRRRRR := x0RRRRRRRRRRR.map (refineCell 2 15 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RRRRRRRRRRRR : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 11 9 6)))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 2 4 7)))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 7 7)) (.move 4 7 7)) (.move 4 7 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 4 7 7))) (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 6 7))) (.move 3 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 8 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RRRRRRRRRRRR : Pass 0 x0RRRRRRRRRRRR :=
  ⟨t0RRRRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked20_0 : Covered 20 family20 0 1 :=
  sole (branch 2 4 h0L (branch 2 5 h0RL (branch 2 6 h0RRL (branch 2 7 h0RRRL (branch 2 8 h0RRRRL (branch 2 9 h0RRRRRL (branch 2 10 h0RRRRRRL (branch 2 11 h0RRRRRRRL (branch 2 12 h0RRRRRRRRL (branch 2 13 h0RRRRRRRRRL (branch 2 14 h0RRRRRRRRRRL (branch 2 15 h0RRRRRRRRRRRL h0RRRRRRRRRRRR))))))))))))

end SunAdjust20
end

-- SunCase20P01
section
namespace SunAdjust20
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1L := (start family20.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 7 8 6)))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 3 7 7))))) (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 9 6))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 3 6 7))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 5 8 6)) (.move 3 7 7)) (.move 3 7 7)))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 33 9 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 3 7 7)))) (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 9 6))) (.test 7 2 (.test 11 1 .keep (.move 3 6 7)) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 3 7 7)) (.move 3 7 7)) (.move 3 7 7)))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 33 9 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 3 7 7)))) (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 9 6))) (.test 7 2 (.test 11 1 .keep (.move 3 6 7)) (.move 9 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1L : Pass 1 x1L :=
  ⟨t1L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1R := (start family20.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RL := x1R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 2 5 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1RL : Pass 1 x1RL :=
  ⟨t1RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RR := x1R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRL := x1RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 2 5 7))) (.test 11 2 (.test 13 1 .keep (.move 2 5 7)) (.move 11 9 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.test 7 2 (.move 2 6 7) (.test 11 1 (.move 2 5 7) (.move 4 7 7)))))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 7 1 (.move 2 5 7) (.move 3 7 7)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 4 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 4 7 7))) (.move 4 7 7))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 4 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 4 7 7))) (.move 4 7 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1RRL : Pass 1 x1RRL :=
  ⟨t1RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRR := x1RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRL := x1RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 7 7)) (.test 11 2 (.test 13 1 .keep (.move 2 5 7)) (.move 11 9 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 12 9 6) (.test 7 2 (.move 12 9 6) (.move 32 9 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 9 9 6) (.test 7 2 (.move 9 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1RRRL : Pass 1 x1RRRL :=
  ⟨t1RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRR := x1RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRL := x1RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 7 7)) (.move 8 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1RRRRL : Pass 1 x1RRRRL :=
  ⟨t1RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRR := x1RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRRL := x1RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 7 7)) (.move 8 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1RRRRRL : Pass 1 x1RRRRRL :=
  ⟨t1RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRRR := x1RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRRRL := x1RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 7 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 64 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1RRRRRRL : Pass 1 x1RRRRRRL :=
  ⟨t1RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRRRR := x1RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRRRRL := x1RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 7 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1RRRRRRRL : Pass 1 x1RRRRRRRL :=
  ⟨t1RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRRRRR := x1RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRRRRRL := x1RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 7 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1RRRRRRRRL : Pass 1 x1RRRRRRRRL :=
  ⟨t1RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRRRRRR := x1RRRRRRRR.map (refineCell 2 12 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRRRRRRL := x1RRRRRRRRR.map (refineCell 2 13 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 7 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1RRRRRRRRRL : Pass 1 x1RRRRRRRRRL :=
  ⟨t1RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRRRRRRR := x1RRRRRRRRR.map (refineCell 2 13 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRRRRRRRL := x1RRRRRRRRRR.map (refineCell 2 14 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 7 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1RRRRRRRRRRL : Pass 1 x1RRRRRRRRRRL :=
  ⟨t1RRRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRRRRRRRR := x1RRRRRRRRRR.map (refineCell 2 14 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 7 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 7 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 4 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 4 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 2 5 7) (.test 7 2 (.move 2 5 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1RRRRRRRRRRR : Pass 1 x1RRRRRRRRRRR :=
  ⟨t1RRRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked20_1 : Covered 20 family20 1 2 :=
  sole (branch 2 4 h1L (branch 2 5 h1RL (branch 2 6 h1RRL (branch 2 7 h1RRRL (branch 2 8 h1RRRRL (branch 2 9 h1RRRRRL (branch 2 10 h1RRRRRRL (branch 2 11 h1RRRRRRRL (branch 2 12 h1RRRRRRRRL (branch 2 13 h1RRRRRRRRRL (branch 2 14 h1RRRRRRRRRRL h1RRRRRRRRRRR)))))))))))

end SunAdjust20
end

-- SunCase20P02
section
namespace SunAdjust20
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2L := (start family20.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 3 7 7)) (.move 3 7 7)))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 3 7 7))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 3 7 7)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2L : Pass 2 x2L :=
  ⟨t2L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2R := (start family20.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RL := x2R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2RL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 7 8 6))) (.test 11 2 (.test 13 1 .keep (.move 4 8 7)) (.move 11 9 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 5 9 6)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 5 8 6))) (.test 11 2 (.test 13 1 .keep (.move 4 8 7)) (.move 11 9 6))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 7 9 6)) (.move 2 6 7))))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 3 8 7))) (.test 5 2 (.test 7 1 .keep (.move 1 2 8)) (.move 3 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 3 7 7)) (.move 3 7 7)) (.test 11 2 (.test 13 1 (.test 17 1 .keep (.move 2 6 7)) (.move 3 7 7)) (.move 2 6 7))) (.test 7 2 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 6 7)) (.move 3 7 7)) (.move 7 9 6)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 6 7)) (.move 2 7 7)) (.move 5 9 6)) (.move 1 2 8)) (.move 2 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.move 1 2 8)) (.move 2 6 7))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.move 1 2 8)) (.move 2 6 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2RL : Pass 2 x2RL :=
  ⟨t2RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RR := x2R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRL := x2RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 2 5 7))) (.test 11 2 (.test 13 1 .keep (.move 2 5 7)) (.move 11 9 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 2 6 7))) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.move 2 6 7) (.test 11 2 (.move 2 6 7) (.move 3 7 7))) (.test 7 2 (.test 11 1 (.move 2 6 7) (.move 7 9 6)) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.test 11 1 (.move 2 6 7) (.move 5 9 6)) (.test 7 2 (.test 11 1 (.move 2 6 7) (.move 5 9 6)) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 4 7 7))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 4 7 7))) (.move 4 7 7))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 4 7 7))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 4 7 7))) (.move 4 7 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2RRL : Pass 2 x2RRL :=
  ⟨t2RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRR := x2RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRL := x2RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.test 11 2 (.test 13 1 .keep (.move 2 5 7)) (.move 11 9 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 12 9 6) (.test 7 2 (.move 12 9 6) (.move 32 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 9 9 6) (.test 7 2 (.move 9 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2RRRL : Pass 2 x2RRRL :=
  ⟨t2RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRR := x2RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRL := x2RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 8 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2RRRRL : Pass 2 x2RRRRL :=
  ⟨t2RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRR := x2RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRRL := x2RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 8 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2RRRRRL : Pass 2 x2RRRRRL :=
  ⟨t2RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRRR := x2RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRRRL := x2RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 64 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2RRRRRRL : Pass 2 x2RRRRRRL :=
  ⟨t2RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRRRR := x2RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRRRRL := x2RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2RRRRRRRL : Pass 2 x2RRRRRRRL :=
  ⟨t2RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRRRRR := x2RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRRRRRL := x2RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2RRRRRRRRL : Pass 2 x2RRRRRRRRL :=
  ⟨t2RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRRRRRR := x2RRRRRRRR.map (refineCell 2 12 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRRRRRRL := x2RRRRRRRRR.map (refineCell 2 13 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2RRRRRRRRRL : Pass 2 x2RRRRRRRRRL :=
  ⟨t2RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRRRRRRR := x2RRRRRRRRR.map (refineCell 2 13 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRRRRRRRL := x2RRRRRRRRRR.map (refineCell 2 14 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2RRRRRRRRRRL : Pass 2 x2RRRRRRRRRRL :=
  ⟨t2RRRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRRRRRRRR := x2RRRRRRRRRR.map (refineCell 2 14 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2RRRRRRRRRRR : Pass 2 x2RRRRRRRRRRR :=
  ⟨t2RRRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked20_2 : Covered 20 family20 2 3 :=
  sole (branch 2 4 h2L (branch 2 5 h2RL (branch 2 6 h2RRL (branch 2 7 h2RRRL (branch 2 8 h2RRRRL (branch 2 9 h2RRRRRL (branch 2 10 h2RRRRRRL (branch 2 11 h2RRRRRRRL (branch 2 12 h2RRRRRRRRL (branch 2 13 h2RRRRRRRRRL (branch 2 14 h2RRRRRRRRRRL h2RRRRRRRRRRR)))))))))))

end SunAdjust20
end

-- SunCase20P03
section
namespace SunAdjust20
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3L := (start family20.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t3L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 3 7 7)))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 3 7 7)))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 9 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h3L : Pass 3 x3L :=
  ⟨t3L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3R := (start family20.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RL := x3R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t3RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 9 6))) (.test 7 2 (.test 11 1 .keep (.move 4 9 7)) (.move 2 6 7))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 3 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 7 7)) (.test 11 2 (.test 13 1 .keep (.move 2 7 7)) (.move 2 6 7))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 2 7 7)) (.move 4 9 7)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 7 7)) (.move 4 9 7)) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 1 3 8)) (.move 1 3 8)) (.move 2 6 7))) (.move 2 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 2 6 7))) (.move 2 6 7))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 2 6 7))) (.move 2 6 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h3RL : Pass 3 x3RL :=
  ⟨t3RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RR := x3R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRL := x3RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t3RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 7 7) (.test 7 2 (.move 2 7 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 2 7 7) (.test 7 2 (.move 2 7 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 7 7) (.test 7 2 (.move 2 7 7) (.move 4 7 7))) (.test 5 2 (.test 7 1 (.move 2 7 7) (.test 7 2 (.move 2 7 7) (.move 4 8 7))) (.move 4 7 7))) (.test 5 1 (.test 7 1 (.move 2 7 7) (.test 7 2 (.move 2 7 7) (.move 4 7 7))) (.test 5 2 (.test 7 1 (.move 2 7 7) (.test 7 2 (.move 2 7 7) (.move 4 8 7))) (.move 4 7 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h3RRL : Pass 3 x3RRL :=
  ⟨t3RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRR := x3RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRRL := x3RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t3RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 6 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 12 9 6) (.test 7 2 (.move 12 9 6) (.move 32 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 9 9 6) (.test 7 2 (.move 9 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h3RRRL : Pass 3 x3RRRL :=
  ⟨t3RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRRR := x3RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRRRL := x3RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t3RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 6 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h3RRRRL : Pass 3 x3RRRRL :=
  ⟨t3RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRRRR := x3RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRRRRL := x3RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t3RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 6 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h3RRRRRL : Pass 3 x3RRRRRL :=
  ⟨t3RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRRRRR := x3RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRRRRRL := x3RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t3RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 6 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 64 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h3RRRRRRL : Pass 3 x3RRRRRRL :=
  ⟨t3RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRRRRRR := x3RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRRRRRRL := x3RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t3RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 6 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h3RRRRRRRL : Pass 3 x3RRRRRRRL :=
  ⟨t3RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRRRRRRR := x3RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRRRRRRRL := x3RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t3RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 6 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h3RRRRRRRRL : Pass 3 x3RRRRRRRRL :=
  ⟨t3RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRRRRRRRR := x3RRRRRRRR.map (refineCell 2 12 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t3RRRRRRRRR : Tree := (.test 2 13 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 6 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 6 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 6 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 6 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h3RRRRRRRRR : Pass 3 x3RRRRRRRRR :=
  ⟨t3RRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked20_3 : Covered 20 family20 3 4 :=
  sole (branch 2 4 h3L (branch 2 5 h3RL (branch 2 6 h3RRL (branch 2 7 h3RRRL (branch 2 8 h3RRRRL (branch 2 9 h3RRRRRL (branch 2 10 h3RRRRRRL (branch 2 11 h3RRRRRRRL (branch 2 12 h3RRRRRRRRL h3RRRRRRRRR)))))))))

end SunAdjust20
end

-- SunCase20P04
section
namespace SunAdjust20
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4L := (start family20.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t4L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 3 7 7)))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 3 7 7)))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 9 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h4L : Pass 4 x4L :=
  ⟨t4L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4R := (start family20.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RL := x4R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t4RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 3 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 4 9 7)) (.test 7 2 (.test 11 1 .keep (.move 4 9 7)) (.move 2 7 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 4 9 7)) (.test 7 2 (.test 11 1 .keep (.move 3 9 7)) (.move 2 7 7))) (.move 2 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 8 7) (.test 7 2 (.move 3 8 7) (.move 2 7 7))) (.test 5 2 (.test 7 1 (.move 3 8 7) (.test 7 2 (.move 3 8 7) (.move 2 7 7))) (.move 2 7 7))) (.test 5 1 (.test 7 1 (.move 3 8 7) (.test 7 2 (.move 3 8 7) (.move 2 7 7))) (.test 5 2 (.test 7 1 (.move 3 8 7) (.test 7 2 (.move 3 8 7) (.move 2 7 7))) (.move 2 7 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h4RL : Pass 4 x4RL :=
  ⟨t4RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RR := x4R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRL := x4RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t4RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 7 7) (.test 7 2 (.move 2 7 7) (.move 3 8 7))) (.test 5 2 (.test 7 1 (.move 2 7 7) (.test 7 2 (.move 2 7 7) (.move 3 8 7))) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 7 7) (.test 7 2 (.move 2 7 7) (.move 4 7 7))) (.test 5 2 (.test 7 1 (.move 2 7 7) (.test 7 2 (.move 2 7 7) (.move 4 8 7))) (.move 4 7 7))) (.test 5 1 (.test 7 1 (.move 2 7 7) (.test 7 2 (.move 2 7 7) (.move 4 7 7))) (.test 5 2 (.test 7 1 (.move 2 7 7) (.test 7 2 (.move 2 7 7) (.move 4 8 7))) (.move 4 7 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h4RRL : Pass 4 x4RRL :=
  ⟨t4RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRR := x4RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRRL := x4RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t4RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 8 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 12 9 6) (.test 7 2 (.move 12 9 6) (.move 32 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 9 9 6) (.test 7 2 (.move 9 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h4RRRL : Pass 4 x4RRRL :=
  ⟨t4RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRRR := x4RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRRRL := x4RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t4RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 8 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h4RRRRL : Pass 4 x4RRRRL :=
  ⟨t4RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRRRR := x4RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRRRRL := x4RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t4RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 8 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h4RRRRRL : Pass 4 x4RRRRRL :=
  ⟨t4RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRRRRR := x4RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRRRRRL := x4RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t4RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 8 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 64 9 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h4RRRRRRL : Pass 4 x4RRRRRRL :=
  ⟨t4RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRRRRRR := x4RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRRRRRRL := x4RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t4RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 8 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h4RRRRRRRL : Pass 4 x4RRRRRRRL :=
  ⟨t4RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRRRRRRR := x4RRRRRRR.map (refineCell 2 11 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t4RRRRRRRR : Tree := (.test 2 12 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 8 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 2 13 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 8 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 8 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 8 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 8 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 8 7) (.test 5 2 (.move 4 8 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h4RRRRRRRR : Pass 4 x4RRRRRRRR :=
  ⟨t4RRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked20_4 : Covered 20 family20 4 5 :=
  sole (branch 2 4 h4L (branch 2 5 h4RL (branch 2 6 h4RRL (branch 2 7 h4RRRL (branch 2 8 h4RRRRL (branch 2 9 h4RRRRRL (branch 2 10 h4RRRRRRL (branch 2 11 h4RRRRRRRL h4RRRRRRRR))))))))

end SunAdjust20
end

-- SunMasks20
section
namespace SunPack

def plan20 : Plan :=
  ⟨⟨965437304832000,2210,
    0x10000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000200000000040000000000000000000000000000000000000000000010000000002000000000000000000000000000000000000000001000000000000000000040000000000000000001000000000000000000000000000000004000000000000000000000000000000010008000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000000000000000000000000000000000000000200000000000000000000000000001000000000000000000000000000000000000000000000400000100000000000000008000000000000000000200000000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000001000000000000000000040000000000000000000000000000000000000000020000000000000001000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000000000040000000000000000000000000000200000000000000000000000000001000000400000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000200000000040000000000000000000000000000000000000000000010000000000000000000000000100000000000000008000000000000000400000000000000000000000000000000000000000000000000000000000000000002001000000000000000000000000000000000000001000000000000000000040000000000000000000000000000200100000000000000000000000000000000000000000000000000000008000000001000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000000000040000000000000000000000000000000000000040000000000000000001000000000000000000000020000000000000001000000000000000080000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000000000000000000008000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000800000000000000000000010008000000001000000000000000000040000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000100000000000000000000000000000000000200000000040000000000000000000000000000000000000000000000000000000000000800000000000000040000010000000000000000000000000000000000000000000000000001000000000000000000000000000000004000001000000000200000000000000000000000000000000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000000000040000000000000000000000000000200000080000000000000000000001000000000200000000000000010000000000000000000000000000000040000000000000000001000000000000000000000000000000000000000000000400000000000040000000000000000001000000000000000000000000000000000002000000000000000000000000000010000000000001000000000000100000000000000008000000000000000000000100000000000000008000000000000000000000000000000000000000000000001000000000000000000040000000000000000001000000000000000000000000000000000000000000800000000100000000000000000000000001000000000000000000000000010008000000000000000000000000000000000000000000000001000000000200000000000000000000004000001000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000008000000001000000000000000000000000010000000000001000000000000000000040000000000000000000000000000200000000040000010000000000000000000000000000000000000000000000002000000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000000000000000000008000000000000000000000100000000000000000000000001000000000200000000040000000000000002000000000000000100000000000000000000000000000000000000000000040000010000000000001000000000000000000000000000000000000001000000000000000000000020010000000000000000000000000000000040000010000000000000000000000000000000000000000008000000001000000000200000000000000000000000000001000000000000000000000000010000004000000000000000200000000000000000000000000001000800000000000000000000000000000000001000000000000000000040000000000000000001000000400000000000000000000000000000001000000000000100000000000000008000000000000000000000100000000000010000000000000000800000000000000000000000000000000001000000000000000000040000000008000000000000000400000000000000000000000000000001000000000000100000000000010000000000000000000000200000000000000000008000000001000000000000000000040000000000000000000000000000000100000040000000000000000001000000000000000000000000000000000000001000000000000000000000000000000004000001000000000200000000000000010000000000001000000000000000000040000010000000000000000000000200000000000000000000000000000000000000200100000000000000000000000001000000000000000080040000000000000000000000000000000100000040000010000000000000000000000200000000000000000000000000001000000000000100000000000000008000000001000000000000000000000020000008000000001000000000000000000000000000000004000001000000400000000000000000010000000000000000000000000000000040000000008000000001000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000000080040000000000000000000000000000200000000000000000000000000001000000000000100000040000000008000000000000000000200100000000000000000000000000000000400000000000040000010000000000001000000000000000000000000010000000000001000000000200000000000000010000000000000000000000200100000040000000000000000001000000000000100000000000000008004000000000000000000000000040000000000000000001000000000000100080000000000000000000001000000000000000000040000000008000000001000800000000000000040000010000000000000000000400000100000000000000000000000001000000000200000000000020000000000000001000000400000100000000000000000000000001000000000200000000000000010008000000001000000000000000000040000000000000002001000000000000100000040000000008004000000000000000000000000000000010000000000001000000000200000000000000010008004000000000000000000000000040000010000000000001000000000000000000040000000000000002001000800000000100000000000000008000000001000000000000100000040000010000000000001000000000200000000000000000000000000001000000400200000000000000010000000000000000800000200100000040000000000004000001000000000000100000000000010008000000001000000400000000080000000000008000000001000000400000000000040000000008000000001000000000200100000000020010000000000001000000000000000000040020010000000000001000000000000100000040000000008000000001000000400200000080000000000000004000001000000000000100080000000000008004000001000000000200000000040000010000000000001000000400200100000040000000000000000001000800000000100000000000010008000002001000000400000100000040020000000000000001000800000200000000040000010000004000001000000000200100000040000010008000000001000800000000000080040000010000000002001000000000200100000040020010008000000001000000400000100000040020010008000000001000000000200100080040000010008004000001000000000200100000040000010008004000001000800400200100000040000010008004002001000000400200100080040020010008004002001000800400200100080040020010008004002000,
    0x2001000800400200100080040020010008004002001000800400200100080040020010000004002001000800400000100000040020010008004000001000800400000100000040020000000004000001000800400000100080040020000000004000000000800400200100000040000010000004000000000800400200100000040020000000004002000000000400000100080000000000008004000000000800400000100000040020000000004000001000000400000100000000020000008004000000000000000200100000040000010000004002000000800400000000000040000000008004000000000000000000100000040020010000004000000000000400000100000000020000000004000001000800000000000080040000000000004000001000000000000000080000020010000004000000000800000000100000040000000000004000000000000400200100000000000000000004000000000000400200000000040020000000004000000000800000000100000000000010000004000000000800000000000080000000010000004000000000800400000000000040000000000004000001000000000000100000040020000008000000000000000400000000000000020010000004000000000000000000000000000020000000004000000000000400000100000040000000000004000000000800000000000000040000000008004002000000000000000100000000000000000004000000000000400000100000000000000000000000001000800400000000000000020000000004000000000000400000000000000000000000000000001000800000000100000040000000000004002000000000000000100000000000000000004000000000800400000000000000020000000004000000000000000000000000040000010000004000000000000000200000000000020000000004000000000000000000000000040000010000000000000000000400000100000000000000008004000000000800000000100000000000000000004000000000000000000000080040000000000004000000000000000000100000000000000000000000001000800000000000000040000000000004000000000000000000100000040020000000000000000000000400000000000000020000000004000000000000400000000000000000000000004000000000000400000100000000000010000000000000000000000000000000040020000000000000000000800000000100000040000000000004000000000000000000000000000020000000000000000000000000000100080000000000000004000000000000000000000000040000000000004000000000000400000000000000000000000004000000000800000000100000000000000000000000000000000400000000000000000010000004000001000000000000000000000000000000004000000000800000200000000000000000000004000000000800000000000000040000000000004000000000000000000000000000020000000000000000000000400000100000040000000000000000000000000000000100080000000000000004000000000000000000000000040020000000000000000000000000000000000000020000000000000000000000400000100000000000000000004000000000000400000000000000020000000004000001000000000000000000000000000000004000000000000000000000000000000000000004000000000000000000100000040000000000000000000000000000000100000000000000000004000000000800000000000000000020000000000000000000000400000000000040000000000004000000000000000000000000000000010000000000000000800000000100000000000000000004000000000000000000000000000000000008000000000000000400000000000040000000000000000000000800000000000000040000000000004000000000000000000000000000000010000004000000000000000000100000000000000000004000000000000000000000000000000000008004000000000000000000000000000020000000000000001000000400000000000000000000000004000000000000000000000000000020000000004000000000800000000000000000000000000000000000000000400000100000000000000000000000000000000400200000000000000000000004000000000000000000000000000000000000004000000000000400000100000000000000000000000000000000000000000000040000000000000002000000000000000100000000020000000004000000000000000000000000040000000000000000000000800000000000000000000000000004000000000000000000000000040000000000004000000000000000000000000040000000000000002000000000000000000000000000000000000000000000000400000100000000020000000000000000000000000000100000000000000000004000000000000400000000000000000000000004000000000800000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000004000001000000000000000000000020000000004000000000000000000000000000000000000000000000000800400000000000000000000000004000000000000000000000000040000000008000000000000000000000000000000000000000004000000000000000000100000000000000000004000000000000000000000000000000000000000000000000800000000000000040000000000000000000000800000000000000040000000000004000000000000400000000000000000000000000002000000000000000000000000000000000004000000000000000000100000000000010000000000000000000000000000000000000000000004000000000000000000100000000000000000000000000000000400000000000000020000000004000000000000000000000080000020000000000000000000000000000100000000000000000000000000000000000000000000040000000000004000000000000400000000000000000000000000000000000000000000000000000020000000004000001000000000000000000000000000000004000000000000000000000000000000000000000000000000000400000100000000000000008000000000000000000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000040000000000004000000000000000000000000000000000000004000000000000000000000000040000000000000000000000000000000100000000000000000004000000000800400000000000000000000008000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000800000000000000000000000000004000000000000000000000000000000000000004000000000000400000000000000000000000000000000000000000000000080000000000000004000000000000000200000000000000000000004000000000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000000000040000000000000000000000000400000000000000000000000004000000000800000000000000000000000000000000000000000000000000000040020000000000000000000000000000100000000000000000004000000000000000000000000000000000000004002000000000000000000000000000000000000000000000000000000000000000000010000000000000000800000000000000040000000000000000000000000400000000000000000000000000000000000000000000100000000020000000000000000000000400000000000000000000000004000000000000000000000000000000000000000000000000000000000000000040000000000004000000000000000000000000000000000000004000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000010000004000000000000000000000000000020000000000000000000000000000100000000000000000000000000000000400000000000040000000000000000000000000000000000000000000000000004000000000000000200000000000000000000000000000000000000000100000000000000000004000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000004000000000000000000000000000020000000000000000000800000000000000040000010000000000000000000000000000000000000000000004000000000000000000000000000020000000000000000000000000000000000000000000000004000000000000000000000000040000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000001000000000000000000000000000000004000000000000000000100000000000000000004000000000000000000000000000000000000000002000000000400000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000400000000000000000000000004000000000000000000000000000000000000000000000000000400000000000000000000000000000000,
    0x7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff⟩,
  120,4000,18,2,18,31024,
  0x10008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

end SunPack
end

-- SunGood20
section
namespace SunPack

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem good20 : Good plan20 := ofMaskCheck (by decide +kernel)

end SunPack
end

-- SunThin20
section
namespace SunPack

def thin20 : Plan := { plan20 with budget := 15512 }

end SunPack
end

-- Sun20Bridge
section
namespace SunAt20
open SunPack SunFour SunTerminal SunMiddle SunAffine SunBlock SunTotals

set_option maxHeartbeats 1800000 in
def cutoff20 (k D₀ : ℕ) : ℕ := (plan20.U-plan20.L-2)*D₀/(k-1)

set_option maxHeartbeats 1800000 in
def terminal20 (k p D D₀ : ℕ) : Endgame :=
  baseline plan20.d.F (k-1) p D plan20.L plan20.U (cutoff20 k D₀)

set_option maxHeartbeats 1800000 in
def Table : Prop := RangeOK plan20 240 1440 ∧ RangeOK thin20 1440 4122

set_option maxHeartbeats 1800000 in
private theorem thinGood : Good thin20 := ⟨good20.data,good20.mask⟩

set_option maxHeartbeats 1800000 in
private theorem splitOne {p : Plan} (good : Good p)
    {D a b : ℕ} (pos : 0 < D) (low : p.lo ≤ D) (top : D ≤ p.hi)
    (wide : D ≤ 2*p.L)
    (alo : p.L ≤ a) (ahi : a ≤ p.U) (blo : p.L ≤ b) (bhi : b ≤ p.U)
    (ok : row p (a+b) = true) (cost : (a+b-(2*p.L+4))*D ≤ p.budget)
    (h : ℤ) (hn : -(D : ℤ) ≤ 2*h) (hp : 2*h ≤ D) :
    ∃ u x v y : ℕ, (0 < u ∧ u ∣ p.d.F) ∧ (0 < x ∧ x ∣ p.d.F) ∧
      (0 < v ∧ v ∣ p.d.F) ∧ (0 < y ∧ y ∣ p.d.F) ∧ u+x+v+y = a+b ∧
      ((D*(v+y)+x+y : ℕ) : ℤ) = ((D*b+(a+b)/2 : ℕ) : ℤ)+h := by
  let t := (((a+b)/2 : ℕ) + h).toNat
  obtain ⟨u,x,v,y,hu,hx,hv,hy,hm,he⟩ :=
    rowSound (a := a) (b := b) (t := t) good ok low top pos cost alo ahi blo bhi
      rfl (by unfold t; omega) (by unfold t; omega) (by unfold t; omega)
  refine ⟨u,x,v,y,hu,hx,hv,hy,hm,?_⟩
  rw [Nat.mul_add D a b] at he
  unfold t at he
  omega

set_option maxHeartbeats 1800000 in
structure Room (k p D D₀ : ℕ) : Prop where
  length : k = 20
  room : p+D+1 ≤ k-1
  start : plan20.lo ≤ D₀
  ordered : D₀ ≤ D
  bound : D₀ ≤ 4
  limit : D ≤ plan20.hi

set_option maxHeartbeats 1800000 in
private theorem constants :
    let z := thin20
    2 ≤ z.lo ∧ z.hi ≤ 2*z.L ∧ z.L+2 ≤ z.U ∧ (z.U-z.L-2)*4 ≤ z.budget := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem certified20 {k p D D₀ : ℕ} (ran : Table) (s : Room k p D D₀) :
    Ready (terminal20 k p D D₀) (k-1) ∧ Local (terminal20 k p D D₀) := by
  let z := thin20
  let N := cutoff20 k D₀
  obtain ⟨lo,hi,wide,bud⟩ := constants
  have hd : 2 ≤ D := lo.trans (s.start.trans s.ordered)
  have limit : (k-1)*N ≤ (z.U-z.L-2)*D₀ := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have cost : (k-1)*N ≤ z.budget :=
    limit.trans ((Nat.mul_le_mul_left _ s.bound).trans bud)
  have cut : (z.L+2)*D+(k-1)*N ≤ z.U*D := by
    have t := limit.trans (Nat.mul_le_mul_left _ s.ordered)
    have eq : (z.L+2)*D+(z.U-z.L-2)*D = z.U*D := by
      rw [← Nat.add_mul,show z.L+2+(z.U-z.L-2)=z.U by change z.L+2 ≤ z.U at wide; omega]
    exact (Nat.add_le_add_left t _).trans eq.le
  refine ⟨ready hd s.room cut,?_⟩
  intro a b alo ahi blo bhi total h hn hp
  have env := envelope (F := z.d.F) (U := z.U) (L := z.L) (N := N) hd s.room
  have scaled : (a+b)*D < (2*z.L+4)*D+(k-1)*N :=
    (Nat.mul_le_mul_right D total).trans_lt env
  have size : a+b ≤ z.L+z.U+1 := by
    by_contra! bad
    have e := Nat.mul_le_mul_right D (show z.L+z.U+2 ≤ a+b by omega)
    linarith only [e,scaled,cut]
  have cash : (a+b-(2*z.L+4))*D ≤ z.budget := by
    rw [Nat.sub_mul]
    omega
  by_cases small : a+b < 1440
  · have ok := ran.1 (a+b) (by change 120 ≤ a at alo; change 120 ≤ b at blo; omega) small
    have larger := cash.trans (show thin20.budget ≤ plan20.budget by decide +kernel)
    exact splitOne good20 (by omega : 0<D) (s.start.trans s.ordered) s.limit
      (s.limit.trans hi) alo ahi blo bhi ok larger h hn hp
  · have ok := ran.2 (a+b) (by omega) (by change a+b ≤ 4121 at size; omega)
    exact splitOne thinGood (by omega : 0<D) (s.start.trans s.ordered) s.limit
      (s.limit.trans hi) alo ahi blo bhi ok cash h hn hp

set_option maxHeartbeats 1800000 in
private theorem divisibility {k p D D₀ : ℕ} {ts : List Move}
    (s : Room k p D D₀) (free : Free k ts) :
    ∀ b ∈ slots (terminal20 k p D D₀) ts, ∀ i : Fin k, i.val=b.site →
      b.modulus ∣ Nat.lcm (SunExact.G k) (cap i) := by
  have f : (terminal20 k p D D₀).F ∣ SunExact.G k  := by
    have eq := s.length
    subst k
    change plan20.d.F ∣ SunExact.G 20
    decide +kernel
  induction ts with
  | nil =>
    intro b hb i _
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> exact f.trans (Nat.dvd_lcm_left _ _)
  | cons t ts ih =>
    obtain ⟨x,y⟩ := free t List.mem_cons_self
    intro b hb i eq
    simp only [slots,List.mem_cons] at hb
    rcases hb with rfl | rfl | ht
    · exact x i eq
    · exact y i eq
    · exact ih (fun u hu => free u (List.mem_cons_of_mem _ hu)) b ht i eq

set_option maxHeartbeats 1800000 in
def Prepared (k S W e C Z : ℕ) (paid : List ℕ) : Prop :=
  ∃ p D D₀ : ℕ, ∃ us : List ℕ, ∃ a : Region, ∃ ts : List Move,
    let f := terminal20 k p D D₀
    Room k p D D₀ ∧
    (paid ++ us ++ (slots f ts).map Slot.site).Perm (List.range k) ∧
    Free k ts ∧ Start a (k-1) S (Sun20Criterion.fullMass k C) (Sun20Criterion.fullSkew k Z) W e ∧
    Valid (k-1) f a ts

set_option maxHeartbeats 1800000 in
private theorem plus (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧ moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons u xs ih =>
    obtain ⟨i,x⟩ := u
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

set_option maxHeartbeats 1800000 in
private theorem ordinary {xs : List Row} {K : ℕ}
    (ok : ∀ r ∈ xs, r.1 ≤ K ∧ r.2 ≤ 1) :
    mass xs ≤ xs.length ∧ moment xs ≤ K*mass xs := by
  induction xs with
  | nil => simp [mass,moment]
  | cons r xs ih =>
    obtain ⟨i,x⟩ := r
    have li : i ≤ K := (ok _ List.mem_cons_self).1
    have lx : x ≤ 1 := (ok _ List.mem_cons_self).2
    obtain ⟨m,b⟩ := ih (fun r h => ok r (List.mem_cons_of_mem _ h))
    simp only [mass,moment,List.length_cons,Nat.mul_add]
    exact ⟨by omega,Nat.add_le_add (Nat.mul_le_mul_right _ li) b⟩

set_option maxHeartbeats 1800000 in
private theorem baseFacts (f : Endgame) (ts : List Move) :
    (base (slots f ts)).map Prod.fst = (slots f ts).map Slot.site ∧
    ∀ r ∈ base (slots f ts), r.2 ≤ 1 := by
  induction ts with
  | nil => simp [slots,base]
  | cons t ts ih =>
    refine ⟨by simp [slots,base,ih.1],?_⟩
    intro r hr
    simp only [slots,base,List.mem_cons] at hr
    rcases hr with rfl|rfl|h
    · exact le_rfl
    · exact le_rfl
    · exact ih.2 r h

set_option maxHeartbeats 1800000 in
private theorem onesSites (us : List ℕ) : (ones us).map Prod.fst = us := by
  simp [ones,List.map_map,Function.comp_def]

set_option maxHeartbeats 1800000 in
private theorem extraBounds {k : ℕ} {paid us : List ℕ} {f : Endgame} {ts : List Move}
    (perm : (paid ++ us ++ (slots f ts).map Slot.site).Perm (List.range k)) :
    mass (extras us f ts) ≤ k ∧ moment (extras us f ts) ≤ (k-1)*mass (extras us f ts) := by
  have p : (paid ++ (extras us f ts).map Prod.fst).Perm (List.range k) := by
    rw [extras,List.map_append,onesSites,(baseFacts f ts).1,← List.append_assoc]
    exact perm
  have l := p.length_eq
  simp only [List.length_append,List.length_map,List.length_range] at l
  have ok : ∀ r ∈ extras us f ts, r.1 ≤ k-1 ∧ r.2 ≤ 1 := by
    intro r hr
    have rm := p.mem_iff.mp (List.mem_append_right paid (List.mem_map.mpr ⟨r,hr,rfl⟩))
    have h : r.1 < k := List.mem_range.mp rm
    refine ⟨by omega,?_⟩
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact le_rfl
    · exact (baseFacts f ts).2 r h
  obtain ⟨m,b⟩ := ordinary ok
  exact ⟨m.trans (by omega),b⟩

set_option maxHeartbeats 1800000 in
private theorem addBudget {k C Z u v T Y m j : ℕ}
    (paid : m ≤ C) (b₁ : 2*j ≤ (k-1)*m+Z) (b₂ : (k-1)*m ≤ 2*j+Z)
    (base₁ : u ≤ k) (base₂ : v ≤ (k-1)*u)
    (end₁ : T ≤ 2*4000) (end₂ : Y ≤ (k-1)*T) :
    m+u+T ≤ Sun20Criterion.fullMass k C ∧
    2*(j+v+Y) ≤ (k-1)*(m+u+T)+Sun20Criterion.fullSkew k Z ∧
    (k-1)*(m+u+T) ≤ 2*(j+v+Y)+Sun20Criterion.fullSkew k Z := by
  unfold Sun20Criterion.fullMass Sun20Criterion.fullSkew
  have cap := Nat.mul_le_mul_left (k-1) (Nat.add_le_add base₁ end₁)
  simp only [Nat.mul_add] at cap ⊢
  omega

set_option maxHeartbeats 1800000 in
theorem realize {k S W e C Z : ℕ} {paid : List ℕ}
    (ran : Table) (layout : Prepared k S W e C Z paid) : Layout20 k S W e C Z paid := by
  intro n r fixed eq hr small already guarded center near
  subst paid
  obtain ⟨p,D,D₀,us,a,ts,space,perm,free,start,plan⟩ := layout
  let f := terminal20 k p D D₀
  obtain ⟨ub,vb⟩ := extraBounds perm
  obtain ⟨tb,yb⟩ := baselineBounds (certified20 ran space).1
  obtain ⟨m,z₁,z₂⟩ := center
  have budget := addBudget m z₁ z₂ ub vb tb yb
  obtain ⟨R,B,inside,hM,hZ⟩ := initialResidual start near budget.1 budget.2.1 budget.2.2
  have hm : mass (fixed ++ ones us) + mass (base (slots f ts)) + f.T + R = S := by
    rw [(plus fixed (ones us)).1,Nat.add_assoc (mass fixed)]
    rw [extras,(plus _ _).1] at hM
    exact hM
  obtain ⟨ready,table⟩ := certified20 ran space
  refine build (R := R) (B := B) (f := f) (fixed++ones us) hr ready table plan
    inside ?_ ?_ (divisibility space free) ?_ (hm.trans_le small) ?_
  · rw [List.map_append,onesSites]
    exact perm
  · intro i x h
    rcases List.mem_append.mp h with h|h
    · exact already i x h
    · obtain ⟨u,_,eq⟩ := List.mem_map.mp h
      have : x=1 := (Prod.mk.inj eq).2.symm
      rw [this]
      exact ⟨by decide,one_dvd _⟩
  · intro z zp zk
    obtain ⟨i,hi,x,hx,dvd⟩ := guarded z zp zk
    exact ⟨i,hi,x,List.mem_append_left _ hx,dvd⟩
  · rw [hm,(plus fixed (ones us)).2,Nat.add_assoc (moment fixed)]
    rw [extras,(plus _ _).2] at hZ
    exact hZ

end SunAt20
end

-- SunPlace21Core
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 900000 in
def Enough21 (z : Pattern) : Prop :=
  z.k = 21 ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧
    (z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ (z.P = 8 ∧ z.s = 1 ∧ z.D₀ = 2)) ∧
    2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1

set_option maxHeartbeats 900000 in
instance (z : Pattern) : Decidable (Enough21 z) := by unfold Enough21;infer_instance

set_option maxHeartbeats 900000 in
private theorem extend21 {xs : List Pair} {x : Pair} {z : Pattern} {j : ℕ}
    (start : z.s ≤ j) (seq : Sequence z j xs)
    (ord : Zone z (j+xs.length) x)
    (inside : ∀ y ∈ xs, x.p < y.p ∧ y.q < x.q) :
    Sequence z j (xs++[x]) := by
  induction xs generalizing j with
  | nil => exact ⟨ord,by simp,trivial⟩
  | cons y ys ih =>
    obtain ⟨zone,link,tail⟩ := seq
    refine ⟨zone,?_,ih (by omega) tail ?_ (fun w hw => inside w (List.mem_cons_of_mem _ hw))⟩
    · intro w hw
      rcases List.mem_append.mp hw with a | b
      · exact link w a
      · rw [List.mem_singleton] at b
        subst w
        rw [Links,if_neg (by omega)]
        exact inside y List.mem_cons_self
    · rw [show j+1+ys.length=j+(y::ys).length by simp;omega]
      exact ord

set_option maxHeartbeats 900000 in
private theorem inner21 {A : Finset ℕ} {z : Pattern} {n : ℕ}
    (positive : 1 ≤ z.g) (inside : Strip z.k z.s A) (count : 2*n+z.g ≤ A.card+1) :
    ∃ xs : List Pair, xs.length=n ∧ Sequence z z.s xs ∧ Fresh A (sites xs) := by
  induction n generalizing A with
  | zero => exact ⟨[],rfl,trivial,by simp [Fresh,sites]⟩
  | succ n ih =>
    obtain ⟨p,q,pq,both,width,smaller⟩ := outside (show 2 ≤ A.card by omega)
    let B := A \ [p,q].toFinset
    have plenty : A.card ≤ B.card+2 := both.remaining
    have sub : B ⊆ A := sdiff_subset
    obtain ⟨xs,len,seq,fresh⟩ := ih (A := B) (fun i hi => inside i (sub hi)) (by omega)
    have lp := inside p (both.2 p (by simp))
    have uq := inside q (both.2 q (by simp))
    let x : Pair := ⟨p,q⟩
    have good : Zone z (z.s+xs.length) x := by
      dsimp [Zone,x]
      omega
    have prior : ∀ y ∈ xs, p < y.p ∧ y.q < q := by
      intro y hy
      obtain ⟨hp,hq⟩ := members hy
      exact ⟨(smaller _ (fresh.2 _ hp)).1,(smaller _ (fresh.2 _ hq)).2⟩
    refine ⟨xs++[x],by simp [len],extend21 le_rfl seq good prior,?_⟩
    rw [sites_append]
    exact (both.merge fresh).perm List.perm_append_comm

set_option maxHeartbeats 900000 in
theorem adjacency21 {A : Finset ℕ} {a b : ℕ} (order : a ≤ b)
    (inside : ∀ i ∈ A, a ≤ i ∧ i ≤ b) :
    2*A.card+a ≤ b+2+(starts A).card := by
  have strip : Strip (a+b+1) a A := by
    intro i hi
    obtain ⟨l,u⟩ := inside i hi
    exact ⟨l,by omega⟩
  have w := startCount (by omega : 2*a ≤ a+b+1) strip
  omega

set_option maxHeartbeats 900000 in
theorem nested21 {z : Pattern} {p q : ℕ} {A : Finset ℕ}
    (hk : z.k = 21) (hp : z.P = 8) (hs : z.s = 1) (hg : 1 ≤ z.g)
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1)
    (width : p+12 ≤ q) (endq : q ≤ 20)
    (after : ∀ i ∈ A, p < i ∧ i < q) (many : 7 ≤ A.card) :
    ∃ ys : List Pair, (⟨p,q⟩::ys).length = z.s+z.J ∧
      Sequence z 0 (⟨p,q⟩::ys) ∧ Fresh A (sites ys) := by
  have strip : Strip z.k z.s A := by
    intro i hi
    obtain ⟨a,b⟩ := after i hi
    omega
  obtain ⟨ys,len,ord,fresh⟩ := inner21 (z:=z) hg strip
    (by omega : 2*z.J+z.g ≤ A.card+1)
  have good : Zone z 0 ⟨p,q⟩ := by dsimp [Zone]; omega
  have link : ∀ y ∈ ys, Links z 0 ⟨p,q⟩ y := by
    intro y hy
    obtain ⟨a,b⟩ := members hy
    rw [Links,if_pos (by omega)]
    exact ⟨(after _ (fresh.2 _ a)).1,(after _ (fresh.2 _ b)).2⟩
  rw [hs] at ord
  exact ⟨ys,by simp;omega,⟨good,link,ord⟩,fresh⟩

end SunSpacing
end

-- SunPick20
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 1200000 in
theorem pick20 {U V : Finset ℕ} (enough : 3 ≤ U.card)
    (sub : V ⊆ U) (thin : ∀ x ∈ V, ∀ y ∈ V, y ≤ x+1) :
    ∃ a ∈ U, ∃ b ∈ U, a+2 ≤ b ∧
      ∀ t ∈ V, (t ≤ a+1 ∧ a ≤ t+1) ∨ (t ≤ b+1 ∧ b ≤ t+1) := by
  have non : U.Nonempty := card_pos.mp (by omega)
  let l := U.min' non
  let u := U.max' non
  have hl : l ∈ U := min'_mem U non
  have hu : u ∈ U := max'_mem U non
  have lower : ∀ i ∈ U, l ≤ i := fun i hi => min'_le U i hi
  have upper : ∀ i ∈ U, i ≤ u := fun i hi => le_max' U i hi
  have far : l+2 ≤ u := by
    have size := card_le_card (s:=U) (t:=Icc l u)
      (fun i hi => mem_Icc.mpr ⟨lower _ hi,upper _ hi⟩)
    rw [Nat.card_Icc] at size
    omega
  by_cases ne : V.Nonempty
  · obtain ⟨x,hx⟩ := ne
    by_cases high : l+2 ≤ x
    · exact ⟨l,hl,x,sub hx,high,fun t ht => Or.inr ⟨thin x hx t ht,thin t ht x hx⟩⟩
    by_cases low : x+2 ≤ u
    · exact ⟨x,sub hx,u,hu,low,fun t ht => Or.inl ⟨thin x hx t ht,thin t ht x hx⟩⟩
    refine ⟨l,hl,u,hu,far,?_⟩
    intro t ht
    have lo := lower t (sub ht)
    have hi := upper t (sub ht)
    omega
  · exact ⟨l,hl,u,hu,far,fun t ht => False.elim (ne ⟨t,ht⟩)⟩

set_option maxHeartbeats 1200000 in
theorem ends20 {A : Finset ℕ} {a b : ℕ} (ha : a ∈ starts A)
    (hb : b ∈ starts A) (sep : a+2 ≤ b) : Fresh A (four a (b-a)) := by
  obtain ⟨a0,a1⟩ := mem_filter.mp ha
  obtain ⟨b0,b1⟩ := mem_filter.mp hb
  have eq : a+(b-a)=b := by omega
  refine ⟨?_,?_⟩
  · simp [four,eq]
    omega
  · intro i hi
    simp only [four,eq,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption

set_option maxHeartbeats 1200000 in
theorem reserve20 {A B : Finset ℕ} (sub : B ⊆ A)
    (count : 3 ≤ (starts A).card) (thin : ∀ x ∈ starts B, ∀ y ∈ starts B, y ≤ x+1) :
    ∃ a D, 2 ≤ D ∧ Fresh A (four a D) ∧
      ¬ (∀ t ∈ four a D, t ∈ B) ∧
      ∀ t ∈ starts (A \ (four a D).toFinset), t ∉ B ∨ t+1 ∉ B := by
  have sub' : starts B ⊆ starts A := by
    intro i hi
    obtain ⟨p,q⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨sub p,sub q⟩
  obtain ⟨a,ha,b,hb,sep,cover⟩ := pick20 count sub' thin
  have eq : a+(b-a)=b := by omega
  refine ⟨a,b-a,by omega,ends20 ha hb sep,?_,?_⟩
  · intro all
    have ra : a ∈ starts B := mem_filter.mpr ⟨all _ (by simp [four]),all _ (by simp [four])⟩
    have rb : b ∈ starts B := mem_filter.mpr ⟨all _ (by simp [four,eq]),all _ (by simp [four,eq])⟩
    have h := thin a ra b rb
    omega
  · intro i hi
    by_contra! neg
    obtain ⟨l,u⟩ := mem_filter.mp hi
    have avoid := (mem_sdiff.mp l).2
    have avoid' := (mem_sdiff.mp u).2
    simp only [List.mem_toFinset,four,eq,List.mem_cons,List.not_mem_nil] at avoid avoid'
    have a := cover i (mem_filter.mpr neg)
    omega

end SunSpacing
end

-- SunSpan20
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 1800000 in
private theorem charge20 {A B : Finset ℕ} {l r : ℕ}
    (shape : ∀ i ∈ starts A, (i ≤ l ∧ i ∈ B) ∨ (r ≤ i+1 ∧ i+1 ∈ B))
    (ord : l+2 ≤ r) : (starts A).card ≤ B.card := by
  let f : ℕ → ℕ := fun i => if i ≤ l then i else i+1
  apply card_le_card_of_injOn f
  · intro i hi
    dsimp [f]
    split
    next h =>
      rcases shape i hi with g|g
      · exact g.2
      · rcases g with ⟨g,_⟩
        -- The ambiguous crossing does not occur when the middle has positive span.
        omega
    next h => exact ((shape i hi).resolve_left (fun e => h e.1)).2
  · intro i _ j _ eq
    dsimp [f] at eq
    split_ifs at eq <;> omega

set_option maxHeartbeats 1800000 in
theorem span20 {C : Finset ℕ} {p q l r : ℕ}
    (many : 8 ≤ C.card) (gap : l+2 ≤ r)
    (bounds : ∀ i ∈ C, p ≤ i ∧ i ≤ q)
    (inside : ∀ i ∈ C, i = p ∨ i = q ∨ (l ≤ i ∧ i ≤ r))
    (missing : ¬ (p ∈ C ∧ q ∈ C ∧ l ∈ C ∧ r ∈ C))
    (touch : ∀ i ∈ starts C, i ≤ l ∨ r ≤ i+1)
    {a b : ℕ} (ab : a < b) (first : a ∈ C) (last : b ∈ C) (ext : ∀ i ∈ C, a ≤ i ∧ i ≤ b)
    {D : Finset ℕ} (inner : ∀ i ∈ D, i ∈ C ∧ a < i ∧ i < b)
    (ample : 6 ≤ D.card) {u v : ℕ} (uv : u < v)
    (endD : ∀ i ∈ D, u ≤ i ∧ i ≤ v) : a+C.card+3 ≤ b ∧ u+D.card+3 ≤ v := by
  have no : ¬ ({p,q,l,r} : Finset ℕ) ⊆ C := by
    intro h
    exact missing ⟨h (by simp),h (by simp),h (by simp),h (by simp)⟩
  let X := ({p,q,l,r} : Finset ℕ) ∩ C
  have size : X.card ≤ 3 := by
    have h : X ⊂ ({p,q,l,r} : Finset ℕ) := by
      refine ⟨inter_subset_left,fun h => no ?_⟩
      exact h.trans inter_subset_right
    have top : ({p,q,l,r} : Finset ℕ).card ≤ 4 := by
      have a := card_insert_le p ({q,l,r} : Finset ℕ)
      have b := card_insert_le q ({l,r} : Finset ℕ)
      have c := card_insert_le l ({r} : Finset ℕ)
      rw [card_singleton] at c
      omega
    exact Nat.le_of_lt_succ ((card_lt_card h).trans_le top)
  have dec : (starts C).card ≤ X.card := by
    apply charge20 (l:=l) (r:=r) _ (by omega)
    intro i hi
    obtain ⟨ii,ij⟩ := mem_filter.mp hi
    rcases touch i hi with h|h
    · refine Or.inl ⟨h,mem_inter.mpr ⟨?_,ii⟩⟩
      have x := inside i ii
      simp only [mem_insert,mem_singleton]
      omega
    · refine Or.inr ⟨h,mem_inter.mpr ⟨?_,ij⟩⟩
      have x := inside (i+1) ij
      simp only [mem_insert,mem_singleton]
      omega
  have mark : ∀ i ∈ starts D, (i ≤ l ∧ i = l ∧ i ∈ D) ∨
      (r ≤ i+1 ∧ i+1 = r ∧ i+1 ∈ D) := by
    intro i hi
    obtain ⟨ii,ij⟩ := mem_filter.mp hi
    obtain ⟨left,lo,_⟩ := inner i ii
    obtain ⟨right,_,up⟩ := inner (i+1) ij
    have xl := inside i left
    have xr := inside (i+1) right
    have bl := bounds i left
    have br := bounds (i+1) right
    have ba := bounds a (by
      -- The first and last positions are supplied by the chosen extremes.
      exact first)
    have bb := bounds b last
    rcases touch i (mem_filter.mpr ⟨left,right⟩) with h|h
    · exact Or.inl ⟨h,by omega,ii⟩
    · exact Or.inr ⟨h,by omega,ij⟩
  have noBoth : ¬ (l ∈ D ∧ r ∈ D) := by
    rintro ⟨x,y⟩
    obtain ⟨lc,al,_⟩ := inner l x
    obtain ⟨rc,_,rb⟩ := inner r y
    have pa := inside a first
    have pb := inside b last
    have lo := bounds a first
    have up := bounds b last
    exact missing ⟨(show a=p by omega) ▸ first,(show b=q by omega) ▸ last,lc,rc⟩
  have sparse : (starts D).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    rcases mark x hx with ⟨_,eq,m⟩|⟨_,eq,m⟩ <;>
    rcases mark y hy with ⟨_,eq',n⟩|⟨_,eq',n⟩
    · omega
    · exact False.elim (noBoth ⟨eq ▸ m,eq' ▸ n⟩)
    · exact False.elim (noBoth ⟨eq' ▸ n,eq ▸ m⟩)
    · omega
  have big := adjacency21 ab.le ext
  have small := adjacency21 uv.le endD
  omega

end SunSpacing
end

-- SunWidths20
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 1800000 in
def surrounds (p q : ℕ) (A : Finset ℕ) : Prop := ∀ i ∈ A, p < i ∧ i < q
set_option maxHeartbeats 1800000 in
def closed (p q : ℕ) (A : Finset ℕ) : Prop := ∀ i ∈ A, p ≤ i ∧ i ≤ q

set_option maxHeartbeats 1800000 in
theorem close20 {A : Finset ℕ} {p q : ℕ} (pq : p < q)
    (inside : surrounds p q (A \ [p,q].toFinset)) : closed p q A := by
  intro i hi
  by_cases n : i=p ∨ i=q
  · omega
  · have b := inside i (mem_sdiff.mpr ⟨hi,by simp;omega⟩)
    omega

set_option maxHeartbeats 1800000 in
theorem widths20 {A : Finset ℕ} (many : 12 ≤ A.card) (cap : ∀ i ∈ A, i ≤ 19) :
    ∃ t D, 2 ≤ D ∧ Fresh A (four t D) ∧
    let C := A \ (four t D).toFinset
    ∀ a b, a < b → a ∈ C → b ∈ C → closed a b C →
    let R := C \ [a,b].toFinset
    ∀ u v, u < v → closed u v R → a+A.card ≤ b+1 ∧ u+A.card ≤ v+3 := by
  obtain ⟨p,q,pq,first,width,inner⟩ := outside (by omega : 2 ≤ A.card)
  let F := A \ [p,q].toFinset
  have nf : A.card ≤ F.card+2 := first.remaining
  have bound := close20 pq inner
  obtain ⟨l,r,lr,second,width',inside⟩ := outside (by omega : 2 ≤ F.card)
  let B := F \ [l,r].toFinset
  have sb : B ⊆ A := (sdiff_subset (s:=F)).trans sdiff_subset
  have pl := (inner l (second.2 l (by simp))).1
  have rq := (inner r (second.2 r (by simp))).2
  have lp : l ∈ A := (mem_sdiff.mp (second.2 l (by simp))).1
  have rp : r ∈ A := (mem_sdiff.mp (second.2 r (by simp))).1
  have pp : p ∈ A := first.2 p (by simp)
  have qp : q ∈ A := first.2 q (by simp)
  have shape : ∀ i ∈ A, i=p ∨ i=q ∨ (l ≤ i ∧ i ≤ r) := by
    intro i hi
    by_cases d : i=p ∨ i=q
    · tauto
    · exact Or.inr (Or.inr (close20 lr inside i (mem_sdiff.mpr ⟨hi,by simp;omega⟩)))
  by_cases thin : ∀ x ∈ starts B, ∀ y ∈ starts B, y ≤ x+1
  · have full := adjacency21 (by decide : 0 ≤ 19) (A:=A)
      (fun i hi => ⟨Nat.zero_le _,cap i hi⟩)
    obtain ⟨t,D,lo,fin,no,left⟩ := reserve20 sb (by omega) thin
    refine ⟨t,D,lo,fin,?_⟩
    intro C a b ab ac bc ext R u v uv endR
    have nc : A.card ≤ C.card+4 := fin.remaining
    have sr : R ⊆ C := sdiff_subset
    have nr := card_le_card_sdiff_add_card (s:=C) (t:=[a,b].toFinset)
    have nr' := List.toFinset_card_le (l:=[a,b])
    change C.card ≤ R.card+[a,b].toFinset.card at nr
    change [a,b].toFinset.card ≤ 2 at nr'
    have sc : C ⊆ A := sdiff_subset
    have missing : ¬ (p ∈ C ∧ q ∈ C ∧ l ∈ C ∧ r ∈ C) := by
      rintro ⟨x,y,x',y'⟩
      apply no
      intro i hi
      have away : i ∉ C := fun ci => (mem_sdiff.mp ci).2 (List.mem_toFinset.mpr hi)
      have ip : i ≠ p := fun e => away (e.symm ▸ x)
      have iq : i ≠ q := fun e => away (e.symm ▸ y)
      have il : i ≠ l := fun e => away (e.symm ▸ x')
      have ir : i ≠ r := fun e => away (e.symm ▸ y')
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨fin.2 _ hi,by simp [ip,iq]⟩,by simp [il,ir]⟩
    have touch : ∀ i ∈ starts C, i ≤ l ∨ r ≤ i+1 := by
      intro i hi
      by_contra! bad
      obtain ⟨x,y⟩ := mem_filter.mp hi
      apply (left i hi).elim
      · intro h
        exact h (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sc x,by simp;omega⟩,by simp;omega⟩)
      · intro h
        exact h (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sc y,by simp;omega⟩,by simp;omega⟩)
    have peel : ∀ i ∈ R, i ∈ C ∧ a < i ∧ i < b := by
      intro i hi
      obtain ⟨x,y⟩ := mem_sdiff.mp hi
      have e := ext i x
      simp at y
      exact ⟨x,by omega⟩
    have spans := span20 (by omega : 8 ≤ C.card) (by omega : l+2 ≤ r)
      (fun i hi => bound i (sc hi)) (fun i hi => shape i (sc hi))
      missing touch ab ac bc ext peel (by omega) uv endR
    omega
  · push Not at thin
    obtain ⟨x,hx,y,hy,d⟩ := thin
    have take := ends20 hx hy (by omega)
    refine ⟨x,y-x,by omega,take.weaken sb,?_⟩
    intro C a b ab _ _ ext R u v uv endR
    have keep : ∀ i ∈ A, (i=p ∨ i=q ∨ i=l ∨ i=r) → i ∈ C := by
      intro i hi he
      refine mem_sdiff.mpr ⟨hi,?_⟩
      intro mem
      obtain ⟨lo,up⟩ := inside i (take.2 i (List.mem_toFinset.mp mem))
      omega
    have left := ext p (keep _ pp (by simp))
    have right := ext q (keep _ qp (by simp))
    have lR : l ∈ R := mem_sdiff.mpr ⟨keep _ lp (by simp),by simp;omega⟩
    have rR : r ∈ R := mem_sdiff.mpr ⟨keep _ rp (by simp),by simp;omega⟩
    have lo := endR l lR
    have up := endR r rR
    omega

end SunSpacing
end

-- SunPlacement20
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 1400000 in
def Extra (z : Pattern) : Prop :=
  z.k ≤ 20 ∧ z.P+12 ≤ z.k ∧ z.D₀ = 2 ∧ (z.s = 1 ∨ z.s = 2)

set_option maxHeartbeats 1400000 in
instance (z : Pattern) : Decidable (Extra z) := by unfold Extra; infer_instance

set_option maxHeartbeats 1400000 in
def Enough20 (z : Pattern) : Prop :=
  z.k = 20 ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧
  (z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ Extra z) ∧ 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1

set_option maxHeartbeats 1400000 in
instance (z : Pattern) : Decidable (Enough20 z) := by unfold Enough20; infer_instance

set_option maxHeartbeats 1400000 in
private theorem extend20 {xs : List Pair} {x : Pair} {z : Pattern} {j : ℕ}
    (start : z.s ≤ j) (seq : Sequence z j xs)
    (ord : Zone z (j+xs.length) x)
    (inside : ∀ y ∈ xs, x.p < y.p ∧ y.q < x.q) :
    Sequence z j (xs++[x]) := by
  induction xs generalizing j with
  | nil => exact ⟨ord,by simp,trivial⟩
  | cons y ys ih =>
    obtain ⟨zone,link,tail⟩ := seq
    refine ⟨zone,?_,ih (by omega) tail ?_ (fun w hw => inside w (List.mem_cons_of_mem _ hw))⟩
    · intro w hw
      rcases List.mem_append.mp hw with a | b
      · exact link w a
      · rw [List.mem_singleton] at b
        subst w
        rw [Links,if_neg (by omega)]
        exact inside y List.mem_cons_self
    · rw [show j+1+ys.length=j+(y::ys).length by simp;omega]
      exact ord

set_option maxHeartbeats 1400000 in
theorem nested {A : Finset ℕ} {z : Pattern} {n : ℕ}
    (positive : 1 ≤ z.g) (inside : Strip z.k z.s A) (count : 2*n+z.g ≤ A.card+1) :
    ∃ xs : List Pair, xs.length=n ∧ Sequence z z.s xs ∧ Fresh A (sites xs) := by
  induction n generalizing A with
  | zero => exact ⟨[],rfl,trivial,by simp [Fresh,sites]⟩
  | succ n ih =>
    obtain ⟨p,q,pq,both,width,smaller⟩ := outside (show 2 ≤ A.card by omega)
    let B := A \ [p,q].toFinset
    have plenty : A.card ≤ B.card+2 := both.remaining
    have sub : B ⊆ A := sdiff_subset
    obtain ⟨xs,len,seq,fresh⟩ := ih (A := B) (fun i hi => inside i (sub hi)) (by omega)
    have lp := inside p (both.2 p (by simp))
    have uq := inside q (both.2 q (by simp))
    let x : Pair := ⟨p,q⟩
    have good : Zone z (z.s+xs.length) x := by
      dsimp [Zone,x]
      omega
    have prior : ∀ y ∈ xs, p < y.p ∧ y.q < q := by
      intro y hy
      obtain ⟨hp,hq⟩ := members hy
      exact ⟨(smaller _ (fresh.2 _ hp)).1,(smaller _ (fresh.2 _ hq)).2⟩
    refine ⟨xs++[x],by simp [len],extend20 le_rfl seq good prior,?_⟩
    rw [sites_append]
    exact (both.merge fresh).perm List.perm_append_comm

set_option maxHeartbeats 1400000 in
theorem exceptional {A : Finset ℕ} {z : Pattern}
    (extra : Extra z) (positive : 1 ≤ z.g)
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1)
    (room : z.k ≤ A.card+z.P) (bounds : ∀ i ∈ A, i < z.k) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧ Fresh A (sites xs ++ four p D) := by
  obtain ⟨top,wide,adj,mode⟩ := extra
  have count : 12 ≤ A.card := by omega
  obtain ⟨t,D,d2,res,span⟩ := widths20 count (fun i hi => by have := bounds i hi;omega)
  have endD := bounds _ (res.2 (t+D+1) (by simp [four]))
  let C := A \ (four t D).toFinset
  have nc : A.card ≤ C.card+4 := res.remaining
  obtain ⟨a,b,ab,first,_,inC⟩ := outside (by omega : 2 ≤ C.card)
  have ac := first.2 a (by simp)
  have bc := first.2 b (by simp)
  have bk := bounds b (mem_sdiff.mp bc).1
  let R := C \ [a,b].toFinset
  have nr : C.card ≤ R.card+2 := first.remaining
  obtain ⟨u,v,uv,second,_,inR⟩ := outside (by omega : 2 ≤ R.card)
  obtain ⟨width,width'⟩ := span a b ab ac bc (close20 ab inC) u v uv (close20 uv inR)
  have z0 : Zone z 0 ⟨a,b⟩ := by dsimp [Zone];omega
  have links : ∀ xs : List Pair, Fresh R (sites xs) → ∀ y ∈ xs, Links z 0 ⟨a,b⟩ y := by
    intro xs good y hy
    obtain ⟨p,q⟩ := members hy
    rw [Links,if_pos (by omega)]
    exact ⟨(inC _ (good.2 _ p)).1,(inC _ (good.2 _ q)).2⟩
  rcases mode with mode|mode
  · have strip : Strip z.k z.s R := by
      intro i hi
      have h := inC i hi
      omega
    obtain ⟨xs,n,seq,all⟩ := nested (z:=z) positive strip
      (by omega : 2*z.J+z.g ≤ R.card+1)
    rw [mode] at seq
    exact ⟨⟨a,b⟩::xs,t,D,by simp;omega,⟨z0,links xs all,seq⟩,by omega,by omega,by omega,
      (res.merge (first.merge all)).perm List.perm_append_comm⟩
  · have au := inC u (second.2 u (by simp))
    have bv := inC v (second.2 v (by simp))
    let B := R \ [u,v].toFinset
    have nb : R.card ≤ B.card+2 := second.remaining
    have strip : Strip z.k z.s B := by
      intro i hi
      have h := inR i hi
      omega
    obtain ⟨xs,n,seq,all⟩ := nested (z:=z) positive strip
      (by omega : 2*z.J+z.g ≤ B.card+1)
    rw [mode] at seq
    have z1 : Zone z 1 ⟨u,v⟩ := by dsimp [Zone];omega
    have link1 : ∀ y ∈ xs, Links z 1 ⟨u,v⟩ y := by
      intro y hy
      obtain ⟨p,q⟩ := members hy
      rw [Links,if_pos (by omega)]
      exact ⟨(inR _ (all.2 _ p)).1,(inR _ (all.2 _ q)).2⟩
    have both : Fresh R (sites (⟨u,v⟩::xs)) := second.merge all
    exact ⟨⟨a,b⟩::⟨u,v⟩::xs,t,D,by simp;omega,⟨z0,links _ both,z1,link1,seq⟩,
      by omega,by omega,by omega,(res.merge (first.merge both)).perm List.perm_append_comm⟩

set_option maxHeartbeats 1400000 in
theorem extraPlacement {z : Pattern} (positive : 1 ≤ z.g) (adj : 2 ≤ z.D₀)
    (space : z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ Extra z)
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  rcases space with normal|extra
  · obtain ⟨xs,p,D,len,sp,lo,up,hi,all⟩ := placement (z:=z) ⟨positive,adj,normal,budget⟩ nd inBounds few
    exact ⟨xs,p,D,len,sp,lo,by omega,hi,all⟩
  · have ready : Fresh (Finset.range z.k) paid :=
      ⟨nd,fun i hi => Finset.mem_range.mpr (inBounds i hi)⟩
    let A := Finset.range z.k \ paid.toFinset
    have bound : (Finset.range z.k).card ≤ A.card + paid.length := ready.remaining
    rw [card_range] at bound
    obtain ⟨xs,p,D,len,order,lo,hi,room,sites_ok⟩ := exceptional (A:=A)
      extra positive budget (by omega) (fun _ hi => mem_range.mp (mem_sdiff.mp hi).1)
    exact ⟨xs,p,D,len,order,lo,hi,room,ready.merge sites_ok⟩

set_option maxHeartbeats 1400000 in
theorem placement20 {z : Pattern} (ok : Enough20 z) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D ≤ 18 ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  obtain ⟨hk,positive,adj,space,budget⟩ := ok
  obtain ⟨xs,p,D,len,sp,lo,up,hi,all⟩ := extraPlacement positive adj space budget nd inBounds few
  exact ⟨xs,p,D,len,sp,lo,by omega,hi,all⟩

end SunSpacing
end

-- SunEnvelope
section
namespace SunAffine

set_option maxHeartbeats 2000000 in
def spanWidth (m : Step) : ℚ := (m.y.i : ℚ)-m.x.i

set_option maxHeartbeats 2000000 in
structure Guard (f : Region) (m : Step) (t c : ℚ) : Prop where
  mass : 0 ≤ f.minMass
  cap : f.minMass ≤ f.cap
  ordered : f.low ≤ f.high
  width : 0 < spanWidth m
  share : 0 ≤ t
  slack : t ≤ 1
  reserve : 0 ≤ m.ρ
  lower : t*spanWidth m ≤ f.low-m.x.i
  upper : t*spanWidth m ≤ (m.y.i : ℚ)-f.high
  order : m.L ≤ m.U
  left : (m.y.i : ℚ)-m.L ≤ c*spanWidth m
  right : m.U-m.x.i ≤ c*spanWidth m
  minX : 1 ≤ m.x.lo
  minY : 1 ≤ m.y.lo
  lowX : m.x.lo ≤ 1+t*f.minMass-c*m.ρ
  lowY : m.y.lo ≤ 1+t*f.minMass-c*m.ρ
  maxes :
    (1+(f.cap : ℚ) ≤ m.x.hi ∧ 1+(f.cap : ℚ) ≤ m.y.hi) ∨
    ((m.x.i : ℚ) ≤ m.L ∧ m.U ≤ m.y.i ∧
      1+(1-t)*f.cap ≤ m.x.hi ∧ 1+(1-t)*f.cap ≤ m.y.hi)

set_option maxHeartbeats 2000000 in
private theorem lowBound {t c A R ρ D M H L : ℚ} (hD : 0 < D)
    (ha : 0 ≤ A) (hr : A ≤ R) (ht : 0 ≤ t) (hp : 0 ≤ ρ)
    (hM : t*D ≤ M) (hH : H ≤ c*D) (hL : L ≤ 1+t*A-c*ρ) :
    L ≤ 1 + (M*R-H*ρ)/D := by
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ hD).mpr
  have u := mul_le_mul hM hr ha ((mul_nonneg ht hD.le).trans hM)
  have v := mul_le_mul_of_nonneg_right hH hp
  have w := mul_le_mul_of_nonneg_right hL hD.le
  linarith only [u,v,w]

set_option maxHeartbeats 2000000 in
private theorem highBound {t A R ρ D M H : ℚ} (hD : 0 < D)
    (hR : 0 ≤ R) (hr : R ≤ A) (ht : t ≤ 1) (hp : 0 ≤ ρ)
    (hM : M ≤ (1-t)*D) (hH : 0 ≤ H) :
    1 + (M*R-H*ρ)/D ≤ 1+(1-t)*A := by
  apply add_le_add_right
  apply (div_le_iff₀ hD).mpr
  have u := mul_le_mul hM hr hR (mul_nonneg (sub_nonneg.mpr ht) hD.le)
  linarith only [u,mul_nonneg hH hp]

set_option maxHeartbeats 2000000 in
theorem Guard.corner {f : Region} {m : Step} {t c R μ θ : ℚ} (g : Guard f m t c)
    (ra : f.minMass ≤ R) (rb : R ≤ f.cap) (ml : f.low ≤ μ) (mu : μ ≤ f.high)
    (tl : m.L ≤ θ) (tu : θ ≤ m.U) :
    ∃ z w, Ideal m R (μ*R) (θ*m.ρ) z w := by
  let p : ℚ := m.x.i
  let q : ℚ := m.y.i
  let z : ℚ := 1+((q-μ)*R-(q-θ)*m.ρ)/spanWidth m
  let w : ℚ := 1+((μ-p)*R-(θ-p)*m.ρ)/spanWidth m
  have dz := g.width.ne'
  have tm : t*spanWidth m ≤ q-μ := g.upper.trans (sub_le_sub_left mu _)
  have tn : t*spanWidth m ≤ μ-p := g.lower.trans (sub_le_sub_right ml _)
  have lo : m.x.lo ≤ z := lowBound g.width g.mass ra g.share g.reserve tm
    ((sub_le_sub_left tl _).trans g.left) g.lowX
  have lw : m.y.lo ≤ w := lowBound g.width g.mass ra g.share g.reserve tn
    ((sub_le_sub_right tu _).trans g.right) g.lowY
  have sum : z+w = R+2-m.ρ := by
    dsimp [z,w,p,q]
    field_simp
    unfold spanWidth
    ring
  have hn : z ≤ m.x.hi ∧ w ≤ m.y.hi := by
    rcases g.maxes with ⟨a,b⟩|⟨a,b,h,k⟩
    · constructor
      · exact le_trans (by linarith only [sum,g.minY,lw,rb,g.reserve]) a
      · exact le_trans (by linarith only [sum,g.minX,lo,rb,g.reserve]) b
    · have D : spanWidth m = q-p := rfl
      constructor
      · apply le_trans _ h
        exact highBound g.width (g.mass.trans ra) rb g.slack g.reserve
          (by linarith only [D,tn]) (sub_nonneg.mpr (tu.trans b))
      · apply le_trans _ k
        exact highBound g.width (g.mass.trans ra) rb g.slack g.reserve
          (by linarith only [D,tm]) (sub_nonneg.mpr (a.trans tl))
  refine ⟨z,w,⟨lo,hn.1⟩,⟨lw,hn.2⟩,sum,?_⟩
  dsimp [z,w,p,q]
  field_simp
  unfold spanWidth
  ring

set_option maxHeartbeats 2000000 in
theorem Guard.endpoints {f : Region} {m : Step} {t c θ : ℚ} (g : Guard f m t c)
    (tl : m.L ≤ θ) (tu : θ ≤ m.U) : Corners f m (θ*m.ρ) :=
  ⟨g.corner le_rfl g.cap le_rfl g.ordered tl tu,
   g.corner g.cap le_rfl le_rfl g.ordered tl tu,
   g.corner le_rfl g.cap g.ordered le_rfl tl tu,
   g.corner g.cap le_rfl g.ordered le_rfl tl tu⟩

end SunAffine
end

-- SunGeometry
section
namespace SunGeo
open SunSpacing SunAffine

set_option maxHeartbeats 1700000 in
structure Head where
  cap : ℕ
  minimum : ℚ
  trim : ℚ

set_option maxHeartbeats 1700000 in
def w (x : SunSpacing.Pair) : ℚ := (x.q : ℚ)-x.p

set_option maxHeartbeats 1700000 in
def frame (h : Head) (x : SunSpacing.Pair) : Region :=
  ⟨h.minimum,h.cap,(x.p : ℚ)+h.trim*w x,(x.q : ℚ)-h.trim*w x⟩

set_option maxHeartbeats 1700000 in
def incoming (z : Pattern) (j : ℕ) (h : Head) (x : SunSpacing.Pair) : Region :=
  frame h (if j=0 then ⟨0,z.k-1⟩ else x)

set_option maxHeartbeats 1700000 in
def Directed (z : Pattern) (j : ℕ) (x y : SunSpacing.Pair) : Prop :=
  if j < z.s then Zone z (j+1) y ∧ x.p < y.p ∧ y.q < x.q
  else z.s ≤ y.p ∧ y.p ≤ x.p ∧ x.q ≤ y.q ∧ y.q+z.s < z.k

set_option maxHeartbeats 1700000 in
theorem follow {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair}
    (hy : Zone z (j+1) y) (link : Links z j x y) : Directed z j x y := by
  unfold Directed
  unfold Links at link
  split
  next e => exact ⟨hy,(if_pos e).mp link⟩
  next e =>
    rw [if_neg e] at link
    unfold Zone at hy
    omega

set_option maxHeartbeats 1700000 in
theorem endStep {z : Pattern} {j : ℕ} {x : SunSpacing.Pair}
    (hx : Zone z j x) (hj : z.s ≤ j) : Directed z j x x := by
  rw [Directed,if_neg (not_lt.mpr hj)]
  unfold Zone at hx
  omega

set_option maxHeartbeats 1700000 in
theorem width_pos {x : SunSpacing.Pair} (h : x.p < x.q) : 0 < w x :=
  sub_pos.mpr (by exact_mod_cast h)

set_option maxHeartbeats 1700000 in
theorem frame_bounds {x : SunSpacing.Pair} {h : Head} (ord : x.p < x.q)
    (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1) :
    (x.p : ℚ) ≤ (frame h x).low ∧ (frame h x).low ≤ (frame h x).high ∧
      (frame h x).high ≤ x.q := by
  have m := mul_nonneg pos (width_pos ord).le
  have n := mul_le_mul_of_nonneg_right size (width_pos ord).le
  dsimp [frame]
  refine ⟨le_add_of_nonneg_right m,?_,sub_le_self _ m⟩
  unfold w at n ⊢
  linarith only [n]

set_option maxHeartbeats 1700000 in
def Accept (z : Pattern) (j : ℕ) (Q t : ℚ) : Prop :=
  if j=0 then
    t*(((z.k-1 : ℕ) : ℚ)-z.P) ≤ Q*(z.k-1 : ℕ)-z.P
  else t ≤ Q

set_option maxHeartbeats 1700000 in
theorem shares {z : Pattern} {j : ℕ} {x : SunSpacing.Pair} {h : Head} {t : ℚ}
    (hs : 1 ≤ z.s) (hx : Zone z j x) (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1)
    (ht : 0 ≤ t) (small : t ≤ 1) (ok : Accept z j h.trim t) :
    (incoming z j h x).low ≤ (incoming z j h x).high ∧
      t*w x ≤ (incoming z j h x).low-x.p ∧
      t*w x ≤ (x.q : ℚ)-(incoming z j h x).high := by
  unfold incoming
  unfold Accept at ok
  by_cases first : j=0
  · subst j
    rw [if_pos rfl] at ok ⊢
    have ord : 0 < z.k-1 := by unfold Zone at hx; omega
    refine ⟨(frame_bounds (x := ⟨0,z.k-1⟩) ord pos size).2.1,?_,?_⟩
    · have b : (x.q : ℚ) ≤ (z.k-1 : ℕ) := by
        exact_mod_cast (by unfold Zone at hx; omega : x.q ≤ z.k-1)
      have a : (x.p : ℚ) ≤ z.P := by
        exact_mod_cast (by unfold Zone at hx; omega : x.p ≤ z.P)
      have e := mul_le_mul_of_nonneg_left b ht
      have f := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr a)
      simp only [w,frame,Nat.cast_zero,sub_zero,zero_add]
      linarith only [ok,e,f]
    · have a : ((z.k-1 : ℕ) : ℚ) ≤ x.q+(z.P : ℚ) := by
        exact_mod_cast (by unfold Zone at hx; omega : z.k-1 ≤ x.q+z.P)
      have e := mul_nonneg ht (Nat.cast_nonneg (α := ℚ) x.p)
      have f := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr a)
      simp only [w,frame,Nat.cast_zero,sub_zero,zero_add]
      linarith only [ok,e,f]
  · rw [if_neg first] at ok ⊢
    have e := mul_le_mul_of_nonneg_right ok (width_pos hx.1).le
    refine ⟨(frame_bounds hx.1 pos size).2.1,?_,?_⟩ <;> dsimp [frame] <;> linarith only [e]

set_option maxHeartbeats 1700000 in
def Push (z : Pattern) (j : ℕ) (r : ℚ) : Prop :=
  0 ≤ r ∧ (j < z.s →
    if j+1 < z.s then
      (z.P : ℚ)+1 ≤ r*(z.k-1-2*(j+1)-z.P : ℕ)
    else ((z.k-1-2*j : ℕ) : ℚ)-z.g ≤ r*z.g)

set_option maxHeartbeats 1700000 in
theorem moves {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {r : ℚ}
    (hx : Zone z j x) (ny : Zone z (j+1) y)
    (ext : j < z.s) (push : Push z j r) :
    (y.p : ℚ)-x.p ≤ r*w y ∧ (x.q : ℚ)-y.q ≤ r*w y := by
  have move := push.2 ext
  unfold Zone at hx ny
  split at move
  · have span : ((z.k-1-2*(j+1)-z.P : ℕ) : ℚ) ≤ w y := by
      rw [w,le_sub_iff_add_le]
      exact_mod_cast (by omega : z.k-1-2*(j+1)-z.P+y.p ≤ y.q)
    have m := move.trans (mul_le_mul_of_nonneg_left span push.1)
    constructor
    · refine le_trans ?_ m
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : y.p ≤ z.P+1+x.p)
    · refine le_trans ?_ m
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : x.q ≤ z.P+1+y.q)
  · have span : (z.g : ℚ) ≤ w y := by
      rw [w,le_sub_iff_add_le]
      exact_mod_cast (by omega : z.g+y.p ≤ y.q)
    have m := move.trans (mul_le_mul_of_nonneg_left span push.1)
    constructor
    · refine le_trans ?_ m
      rw [sub_le_iff_le_add,sub_add_eq_add_sub,le_sub_iff_add_le]
      exact_mod_cast (by omega : y.p+z.g ≤ z.k-1-2*j+x.p)
    · refine le_trans ?_ m
      rw [sub_le_iff_le_add,sub_add_eq_add_sub,le_sub_iff_add_le]
      exact_mod_cast (by omega : x.q+z.g ≤ z.k-1-2*j+y.q)

set_option maxHeartbeats 1700000 in
theorem ordered {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair}
    (hx : Zone z j x) (rel : Directed z j x y) : y.p < y.q := by
  unfold Directed at rel
  split at rel
  · exact rel.1.1
  · have := hx.1;omega

set_option maxHeartbeats 1700000 in
theorem shift {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {r : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y) (push : Push z j r) :
    (y.p : ℚ)-x.p ≤ r*w y ∧ (x.q : ℚ)-y.q ≤ r*w y := by
  have pos := mul_nonneg push.1 (width_pos (ordered hx rel)).le
  unfold Directed at rel
  split at rel
  next e => exact moves hx rel.1 e push
  · exact ⟨le_trans (sub_nonpos.mpr (by exact_mod_cast rel.2.1)) pos,
      le_trans (sub_nonpos.mpr (by exact_mod_cast rel.2.2.1)) pos⟩

end SunGeo
end

-- SunDistances
section
namespace SunGeo
open SunSpacing SunAffine

set_option maxHeartbeats 1800000 in
def Limit (z : Pattern) (j : ℕ) (c : ℚ) : Prop :=
  if j < z.s then 1 ≤ c
  else 0 ≤ c ∧ ((z.k-1-2*z.s : ℕ) : ℚ) ≤ c*(z.g+2*(j-z.s) : ℕ)

set_option maxHeartbeats 1800000 in
theorem exterior {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head}
    (hx : Zone z j x) (rel : Directed z j x y) (outer : j < z.s)
    (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1) :
    (x.p : ℚ) ≤ (frame h y).low ∧ (frame h y).high ≤ x.q := by
  obtain ⟨l,_,u⟩ := frame_bounds (ordered hx rel) pos size
  rw [Directed,if_pos outer] at rel
  exact ⟨le_trans (by exact_mod_cast rel.2.1.le) l,u.trans (by exact_mod_cast rel.2.2.le)⟩

set_option maxHeartbeats 1800000 in
theorem retention {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head} {c : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y) (bound : Limit z j c)
    (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1) :
    (x.q : ℚ)-(frame h y).low ≤ c*w x ∧ (frame h y).high-x.p ≤ c*w x := by
  unfold Limit at bound
  split at bound
  next e =>
    obtain ⟨a,b⟩ := exterior hx rel e pos size
    have d : w x ≤ c*w x := le_mul_of_one_le_left (width_pos hx.1).le bound
    exact ⟨le_trans (sub_le_sub_left a _) d,le_trans (sub_le_sub_right b _) d⟩
  next e =>
    obtain ⟨l,_,u⟩ := frame_bounds (ordered hx rel) pos size
    rw [Directed,if_neg e] at rel
    unfold Zone at hx
    have width : ((z.g+2*(j-z.s) : ℕ) : ℚ) ≤ w x := by
      rw [w,le_sub_iff_add_le]
      exact_mod_cast (by omega : z.g+2*(j-z.s)+x.p ≤ x.q)
    have R := bound.2.trans (mul_le_mul_of_nonneg_left width bound.1)
    constructor
    · refine le_trans (sub_le_sub_left l _) (le_trans ?_ R)
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : x.q ≤ z.k-1-2*z.s+y.p)
    · refine le_trans (sub_le_sub_right u _) (le_trans ?_ R)
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : y.q ≤ z.k-1-2*z.s+x.p)

set_option maxHeartbeats 1800000 in
theorem separation {L U p d : ℚ} (ord : L ≤ U) (pos : 0 ≤ d)
    (l : L-p ≤ d) (u : p-U ≤ d) : max (L-p) 0 + max (p-U) 0 ≤ d := by
  rcases le_total p U with e|e
  · rw [max_eq_right (sub_nonpos.mpr e),add_zero]
    exact max_le l pos
  · rw [max_eq_right (sub_nonpos.mpr (ord.trans e)),zero_add]
    exact max_le u pos

set_option maxHeartbeats 1800000 in
def distance (h : Head) (y : SunSpacing.Pair) (δ : ℚ) : ℚ :=
  δ*((frame h y).high-(frame h y).low)

set_option maxHeartbeats 1800000 in
theorem reach {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head} {δ : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y)
    (push : Push z j (δ*(1-2*h.trim)-h.trim)) :
    (frame h y).low-x.p ≤ distance h y δ ∧ (x.q : ℚ)-(frame h y).high ≤ distance h y δ := by
  obtain ⟨a,b⟩ := shift hx rel push
  dsimp [distance,frame]
  unfold w at *
  constructor
  · linarith only [a]
  · linarith only [b]

set_option maxHeartbeats 1800000 in
theorem range {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head} {δ : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y)
    (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1)
    (dd : 0 ≤ δ) (push : Push z j (δ*(1-2*h.trim)-h.trim))
    {i : ℕ} (li : x.p ≤ i) (ui : i ≤ x.q) :
    max ((frame h y).low-i) 0 + max ((i : ℚ)-(frame h y).high) 0 ≤ distance h y δ := by
  have ord := (frame_bounds (ordered hx rel) pos size).2.1
  obtain ⟨a,b⟩ := reach hx rel push
  exact separation ord (mul_nonneg dd (sub_nonneg.mpr ord))
    (le_trans (sub_le_sub_left (by exact_mod_cast li : (x.p : ℚ) ≤ i) _) a)
    (le_trans (sub_le_sub_right (by exact_mod_cast ui : (i : ℚ) ≤ x.q) _) b)

end SunGeo
end

-- SunProfileKernel
section
namespace SunProfile

structure Grid where
  F : Nat
  H : Nat
  width : Nat
  bottom : Nat
  top : Nat
  levels : Nat

def ratio (p : Grid) (j : Nat) : Nat := ((p.levels >>> (24*j)) &&& 16777215)+1

def worst (p : Grid) (a : Nat) : Nat → Nat
  | 0 => ratio p a
  | r+1 => max (worst p a r) (ratio p (a+r+1))

def gap (x y L U R : Nat) : Bool :=
  if y=0 then decide (R*U ≤ (R+1)*x)
  else decide (y ≤ L) || decide (R*y ≤ (R+1)*x)

def len (code : Nat) := (code >>> 2) &&& 65535

def point (code a : Nat) := (code >>> 18) &&& ((1 <<< (a+2))-1)

def lhs (code start : Nat) := (code >>> start) &&& ((1 <<< len code)-1)

def rhs (code start : Nat) := code >>> (start + len code)

def check (p : Grid) (L U : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, a,b,x,y,_ => gap x y L U (worst p a (b-a))
  | n+1, a,b,x,y,code =>
    if code=0 then gap x y L U (worst p a (b-a))
    else if (code &&& 2)=0 then
      let mid := (a+b)/2
      decide (a<b) &&
        check p L U n a mid x y (lhs code 18) &&
        check p L U n (mid+1) b x y (rhs code 18)
    else
      let d := point code a
      let u := d <<< (p.H-a)
      decide (0<d) && p.F%(d <<< (b-a)) == 0 &&
        check p L U n a b x u (lhs code (20+a)) &&
        check p L U n a b u y (rhs code (20+a))

def unit (p : Grid) : Nat := 1 <<< (p.H-p.width)

def tile (p : Grid) (i code : Nat) : Bool :=
  check p (i*unit p) ((i+1)*unit p) 48 p.bottom p.top 0 0 code

end SunProfile
end

-- SunProfileJoin
section
namespace SunProfile

def Tiles (p : Grid) (a b : Nat) : Prop :=
  ∀ i : Nat, a ≤ i → i < b → ∃ code : Nat, tile p i code = true

theorem one {p : Grid} {i code : Nat} (ok : tile p i code = true) :
    Tiles p i (i+1) := by
  intro j hj hl
  have e : j=i := by omega
  subst j
  exact ⟨code,ok⟩

theorem join {p : Grid} {a b c : Nat} (l : Tiles p a b) (r : Tiles p b c) :
    Tiles p a c := by
  intro i lo hi
  by_cases h : i<b
  · exact l i lo h
  · exact r i (by omega) hi

end SunProfile
end

-- SunProfileSound
section
namespace SunProfile

set_option maxHeartbeats 1200000 in
def Denominators (p : Grid) : Prop :=
  ∀ j : ℕ, p.bottom ≤ j → j ≤ p.top → ∀ z : ℚ,
    2^j ≤ z → z ≤ 2^(j+1) →
    ∃ d : ℕ, 0 < d ∧ d ∣ p.F ∧ (d : ℚ) ≤ z ∧
      (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*d

set_option maxHeartbeats 1200000 in
private def Hit (p : Grid) (j : ℕ) (z : ℚ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ∣ p.F ∧ ((d * 2^(p.H-j) : ℕ) : ℚ) ≤ z ∧
   (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*((d * 2^(p.H-j) : ℕ) : ℚ)

set_option maxHeartbeats 1200000 in
private def Segment (p : Grid) (L U a b x y : ℕ) : Prop :=
  ∀ j : ℕ, a ≤ j → j ≤ b → ∀ z : ℚ, (L : ℚ) ≤ z → z ≤ U →
    ((ratio p j : ℚ)+1)*x < (ratio p j : ℚ)*z →
    (y=0 ∨ z < y) → Hit p j z

set_option maxHeartbeats 1200000 in
private theorem bounded {p : Grid} {a j n : ℕ} (lo : a ≤ j) (hi : j ≤ a+n) :
    ratio p j ≤ worst p a n := by
  induction n with
  | zero =>
    have eq : j=a := by omega
    rw [eq,worst]
  | succ n ih =>
    rw [worst]
    by_cases q : j ≤ a+n
    · exact le_max_of_le_left (ih q)
    · have eq : j=a+n+1 := by omega
      rw [eq]
      exact le_max_right _ _

set_option maxHeartbeats 1200000 in
private theorem shorten {r R x y : ℕ} (le : r ≤ R) (ok : R*y ≤ (R+1)*x) :
    (r : ℚ)*y ≤ ((r : ℚ)+1)*x := by
  suffices r*y ≤ (r+1)*x by exact_mod_cast this
  have h := Nat.mul_le_mul_right (y-x) le
  rw [Nat.mul_sub,Nat.mul_sub] at h
  rw [Nat.add_mul,Nat.one_mul] at ok ⊢
  omega

set_option maxHeartbeats 1200000 in
private theorem closed {p : Grid} {L U a b x y : ℕ}
    (h : gap x y L U (worst p a (b-a)) = true) :
    Segment p L U a b x y := by
  intro j lo hi z hz hu left right
  have le : ratio p j ≤ worst p a (b-a) := bounded lo (by omega)
  have pos : (0 : ℚ) ≤ ratio p j := Nat.cast_nonneg _
  unfold gap at h
  split at h
  · have g := shorten le (of_decide_eq_true h)
    exact False.elim (left.not_ge ((mul_le_mul_of_nonneg_left hu pos).trans g))
  · rcases right with e | t
    · contradiction
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h | h
    · have e : (y : ℚ) ≤ L := by exact_mod_cast h
      exact False.elim (t.not_ge (e.trans hz))
    · exact False.elim (left.not_ge ((mul_le_mul_of_nonneg_left t.le pos).trans (shorten le h)))

set_option maxHeartbeats 1200000 in
private theorem insert {p : Grid} {L U a b x y d : ℕ}
    (hb : b ≤ p.H) (hd : 0 < d) (dv : p.F%(d <<< (b-a)) = 0)
    (l : Segment p L U a b x (d <<< (p.H-a)))
    (r : Segment p L U a b (d <<< (p.H-a)) y) : Segment p L U a b x y := by
  intro j lo hi z hz hu left right
  by_cases above : (↑(d <<< (p.H-a)) : ℚ) ≤ z
  · by_cases near : (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*↑(d <<< (p.H-a))
    · rw [Nat.shiftLeft_eq] at dv above near
      have div : d * 2^(j-a) ∣ p.F :=
        dvd_trans (Nat.mul_dvd_mul_left d (pow_dvd_pow 2 (by omega : j-a ≤ b-a)))
          (Nat.dvd_of_mod_eq_zero dv)
      refine ⟨d * 2^(j-a),by positivity,div,?_⟩
      rw [Nat.mul_assoc,← pow_add,show j-a+(p.H-j) = p.H-a by omega]
      exact ⟨above,near⟩
    · exact r j lo hi z hz hu (lt_of_not_ge near) right
  · exact l j lo hi z hz hu left (.inr (lt_of_not_ge above))

set_option maxHeartbeats 1200000 in
private theorem sound {p : Grid} {L U n a b x y c : ℕ} (hb : b ≤ p.H)
    (h : check p L U n a b x y c = true) : Segment p L U a b x y := by
  induction n generalizing a b x y c with
  | zero =>
    rw [check] at h
    exact closed h
  | succ n ih =>
    rw [check] at h
    split at h
    · exact closed h
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨ab,l⟩,r⟩ := h
      intro j lo hi
      by_cases m : j ≤ (a+b)/2
      · exact ih (by omega) l j lo m
      · exact ih hb r j (by omega) hi
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      obtain ⟨⟨⟨pos,dv⟩,l⟩,r⟩ := h
      exact insert hb pos dv (ih hb l) (ih hb r)

set_option maxHeartbeats 1200000 in
private theorem span {p : Grid} {a m : ℕ} (hm : 0 < m) (ht : p.top ≤ p.H)
    (tiles : Tiles p a (a+m)) : Segment p (a*unit p) ((a+m)*unit p) p.bottom p.top 0 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    obtain ⟨c,h⟩ := tiles (a+m) (by omega) (by omega)
    have t := sound ht (show check p ((a+m)*unit p) ((a+m+1)*unit p) 48 p.bottom p.top 0 0 c = true from by exact h)
    intro j lo hi z hz hu left right
    by_cases e : (↑((a+m)*unit p) : ℚ) ≤ z
    · exact t j lo hi z e hu left right
    · have pos : 0 < m := by
        by_contra he
        have eq : m=0 := by omega
        rw [eq,Nat.add_zero] at e
        contradiction
      have sub : Tiles p a (a+m) := fun i h1 h2 => tiles i h1 (by omega)
      exact ih pos sub j lo hi z hz (le_of_not_ge e) left right

set_option maxHeartbeats 1200000 in
theorem ofTiles {p : Grid} (ht : p.top ≤ p.H) (hw : p.width ≤ p.H)
    (tiles : Tiles p (2^p.width) (2^p.width+2^p.width)) : Denominators p := by
  intro j lo hi z hz hu
  have bot : 2^p.width * unit p = 2^p.H := by
    unfold unit
    rw [Nat.shiftLeft_eq,one_mul,← pow_add,show p.width + (p.H-p.width) = p.H by omega]
  have top : (2^p.width+2^p.width) * unit p = 2^(p.H+1) := by
    rw [Nat.add_mul,bot,pow_succ,Nat.mul_two]
  have step := span (by positivity : 0 < 2^p.width) ht tiles
  rw [bot,top] at step
  have l := mul_le_mul_of_nonneg_right hz (by positivity : (0 : ℚ) ≤ 2^(p.H-j))
  have h := mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℚ) ≤ 2^(p.H-j))
  rw [← pow_add,show j+(p.H-j) = p.H by omega] at l
  rw [← pow_add (2 : ℚ) (j+1) (p.H-j),show j+1+(p.H-j) = p.H+1 by omega] at h
  have pos : 0 < z := lt_of_lt_of_le (by positivity) hz
  have rpos : (0 : ℚ) < ratio p j := by unfold ratio; positivity
  obtain ⟨d,hd,dv,a,b⟩ := step j lo hi (z*2^(p.H-j)) (by exact_mod_cast l)
    (by exact_mod_cast h) (by rw [Nat.cast_zero,mul_zero]; positivity) (.inl rfl)
  push_cast at a b
  rw [← mul_assoc,← mul_assoc] at b
  exact ⟨d,hd,dv,le_of_mul_le_mul_right a (by positivity),le_of_mul_le_mul_right b (by positivity)⟩

end SunProfile
end

-- SunRebase
section
namespace SunProfile

set_option maxHeartbeats 1200000 in
def Certified (qs : List Grid) : Prop := ∀ q ∈ qs, Denominators q

set_option maxHeartbeats 1200000 in
theorem cons {q : Grid} {qs : List Grid} (h : Denominators q) (rest : Certified qs) :
    Certified (q::qs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl|m
  · exact h
  · exact rest g m

set_option maxHeartbeats 1200000 in
theorem nil : Certified [] := by simp [Certified]

set_option maxHeartbeats 1200000 in
structure Lift where
  idx : ℕ
  scale : ℕ
  low : ℕ
  high : ℕ

set_option maxHeartbeats 1200000 in
def Lift.test (x : Lift) (p q : Grid) (j : ℕ) : Bool :=
  decide (0 < x.scale ∧ x.scale*q.F ∣ p.F ∧ q.bottom ≤ x.low ∧
    x.low ≤ x.high ∧ x.high ≤ x.low+1 ∧ x.high ≤ q.top ∧
    x.scale*2^x.low ≤ 2^j ∧ 2^(j+1) ≤ x.scale*2^(x.high+1) ∧
    ratio p j ≤ ratio q x.low ∧ ratio p j ≤ ratio q x.high)

set_option maxHeartbeats 1200000 in
def verify (p : Grid) (qs : List Grid) : ℕ → List Lift → Bool
  | j, [] => decide (p.top < j)
  | j, x::xs =>
    match qs[x.idx]? with
    | none => false
    | some q => x.test p q j && verify p qs (j+1) xs

set_option maxHeartbeats 1200000 in
private theorem weaken {z : ℚ} {d x y : ℕ} (lo : (d : ℚ) ≤ z)
    (h : (y : ℚ)*z ≤ (y+1 : ℚ)*d) (small : x ≤ y) :
    (x : ℚ)*z ≤ (x+1 : ℚ)*d := by
  have q : (x : ℚ) ≤ y := by exact_mod_cast small
  have e := mul_le_mul_of_nonneg_right q (sub_nonneg.mpr lo)
  linarith only [e,h]

set_option maxHeartbeats 1200000 in
private theorem lift_round {x : Lift} {p q : Grid} {j : ℕ} {z : ℚ}
    (net : Denominators q) (ok : x.test p q j = true)
    (zl : 2^j ≤ z) (zh : z ≤ 2^(j+1)) :
    ∃ d : ℕ, 0 < d ∧ d ∣ p.F ∧ (d : ℚ) ≤ z ∧
      (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*d := by
  unfold Lift.test at ok
  obtain ⟨pos,dv,lo,ord,near,hi,low,high,r,s⟩ := of_decide_eq_true ok
  have hp : (0 : ℚ) < x.scale := by exact_mod_cast pos
  have l : (2 : ℚ)^x.low ≤ z/x.scale := by
    rw [le_div_iff₀ hp,mul_comm]
    exact le_trans (by exact_mod_cast low) zl
  have h : z/x.scale ≤ (2 : ℚ)^(x.high+1) := by
    rw [div_le_iff₀ hp,mul_comm]
    exact zh.trans (by exact_mod_cast high)
  obtain ⟨i,il,iu,a,b,y⟩ : ∃ i, q.bottom ≤ i ∧ i ≤ q.top ∧ 2^i ≤ z/x.scale ∧
      z/x.scale ≤ 2^(i+1) ∧ ratio p j ≤ ratio q i := by
    by_cases e : x.low=x.high
    · exact ⟨x.low,lo,ord.trans hi,l,by rw [e];exact h,r⟩
    have step : x.high=x.low+1 := by omega
    rcases le_total (z/x.scale) (2^x.high) with m | m
    · exact ⟨x.low,lo,ord.trans hi,l,by rw [← step];exact m,r⟩
    · exact ⟨x.high,lo.trans ord,hi,m,h,s⟩
  obtain ⟨d,dp,div,under,rel⟩ := net i il iu _ a b
  have relative := weaken under rel y
  rw [← mul_div_assoc,div_le_iff₀ hp] at relative
  rw [le_div_iff₀ hp,mul_comm] at under
  refine ⟨x.scale*d,Nat.mul_pos pos dp,(Nat.mul_dvd_mul_left x.scale div).trans dv,?_,?_⟩
  · rw [Nat.cast_mul]
    exact under
  · rw [Nat.cast_mul,mul_comm (x.scale : ℚ),← mul_assoc]
    exact relative

set_option maxHeartbeats 1200000 in
private theorem from_range {p : Grid} {qs : List Grid} {i j : ℕ} {xs : List Lift}
    (cert : Certified qs) (verified : verify p qs i xs = true)
    (lo : i ≤ j) (hi : j ≤ p.top) :
    ∃ q x, Denominators q ∧ Lift.test x p q j = true := by
  induction xs generalizing i with
  | nil =>
    rw [verify] at verified
    have := of_decide_eq_true verified
    omega
  | cons x xs ih =>
    rw [verify] at verified
    split at verified
    · contradiction
    next q h =>
      obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp verified
      by_cases e : i=j
      · subst i
        exact ⟨q,x,cert q (List.mem_of_getElem? h),ok⟩
      · exact ih tail (by omega)

set_option maxHeartbeats 1200000 in
theorem rebase {p : Grid} {qs : List Grid} {xs : List Lift}
    (cert : Certified qs) (verified : verify p qs p.bottom xs = true) :
    Denominators p := by
  intro j lo hi z zl zh
  obtain ⟨q,x,net,check⟩ := from_range cert verified lo hi
  exact lift_round net check zl zh

end SunProfile
end

-- SunProfileNet
section
namespace SunProfile
open SunAffine

set_option maxHeartbeats 1300000 in
def checks (p : Grid) (a b h : ℚ) (j : ℕ) : ℕ → Bool
  | 0 =>
    let v := min (2^(j+1)) h
    decide (v ≤ ((ratio p j : ℚ)+1)*(a*v+b))
  | n+1 =>
    let u := j+n+1
    let v := min (2^(u+1)) h
    decide (v ≤ ((ratio p u : ℚ)+1)*(a*v+b)) && checks p a b h j n

set_option maxHeartbeats 1300000 in
def test (p : Grid) (a b l h : ℚ) (i j : ℕ) : Bool :=
  decide (p.bottom ≤ i ∧ i ≤ j ∧ j ≤ p.top ∧ 2^i ≤ l ∧ h ≤ 2^(j+1)) &&
  checks p a b h i (j-i)

set_option maxHeartbeats 1300000 in
def Good (p : Grid) (a b l h : ℚ) : Prop :=
  ∃ i j, test p a b l h i j = true

set_option maxHeartbeats 1300000 in
private theorem exists_index {p : Grid} {a b h z : ℚ} {i n : ℕ}
    (lo : 2^i ≤ z) (hi : z ≤ 2^(i+n+1)) (target : z ≤ h)
    (ok : checks p a b h i n = true) :
    ∃ j : ℕ, i ≤ j ∧ j ≤ i+n ∧ 2^j ≤ z ∧ z ≤ 2^(j+1) ∧
      ∃ v : ℚ, z ≤ v ∧ v ≤ ((ratio p j : ℚ)+1)*(a*v+b) := by
  induction n with
  | zero =>
    rw [checks] at ok
    exact ⟨i,le_rfl,le_rfl,lo,hi,_,le_min hi target,of_decide_eq_true ok⟩
  | succ n ih =>
    rw [checks] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    rcases le_total z (2^(i+n+1)) with low | high
    · obtain ⟨j,jl,ju,h1,h2,v⟩ := ih low rest
      exact ⟨j,jl,by omega,h1,h2,v⟩
    · exact ⟨i+n+1,by omega,le_rfl,high,hi,_,le_min hi target,of_decide_eq_true first⟩

set_option maxHeartbeats 1300000 in
private theorem last {a b v z : ℚ} {X : ℕ} (hb : 0 ≤ b)
    (hz : 0 ≤ z) (h : z ≤ v) (endpt : v ≤ (X+1 : ℚ)*(a*v+b)) :
    z ≤ (X+1 : ℚ)*(a*z+b) := by
  by_cases slope : 0 ≤ 1-(X+1 : ℚ)*a
  · have e := mul_le_mul_of_nonneg_left h slope
    linarith only [endpt,e]
  · have e := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge slope) hz
    have pos := mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℚ) X) zero_le_one) hb
    linarith only [e,pos]

set_option maxHeartbeats 1300000 in
theorem round {p : Grid} {a b l h z : ℚ} (proved : Denominators p)
    (ok : Good p a b l h) (hb : 0 ≤ b) (lo : l ≤ z) (hi : z ≤ h) :
    ∃ d : ℕ, 0 < d ∧ d ∣ p.F ∧ (d : ℚ) ≤ z ∧ z-d ≤ a*z+b := by
  obtain ⟨i,j,c⟩ := ok
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨il,ij,ju,low,high⟩,cs⟩ := c
  have eq : i+(j-i)=j := by omega
  obtain ⟨r,rl,ru,zl,zu,v,vz,ve⟩ :=
    exists_index (low.trans lo) (by rw [eq]; exact hi.trans high) hi cs
  obtain ⟨d,dp,dv,dz,qd⟩ := proved r (il.trans rl) (ru.trans (le_of_eq eq |>.trans ju)) z zl zu
  have pos : 0 < (ratio p r + 1 : ℚ) := by positivity
  have dx : (ratio p r + 1 : ℚ)*(z-d) ≤ z := by linarith only [qd]
  exact ⟨d,dp,dv,dz,le_of_mul_le_mul_left
    (dx.trans (last hb ((Nat.cast_nonneg d).trans dz) vz ve)) pos⟩

set_option maxHeartbeats 1300000 in
theorem net {p : Grid} {m : Step} {s : Site} (proved : Denominators p)
    (ok : Good p m.a m.b s.lo s.hi) (hb : 0 ≤ m.b) (dv : p.F ∣ s.F) :
    Net m s := by
  intro z hz
  obtain ⟨d,pd,div,lo,hi⟩ := round proved ok hb hz.1 hz.2
  exact ⟨d,pd,div.trans dv,lo,hi⟩

end SunProfile
end

-- SunFields
section
namespace SunProfile
open SunAffine

set_option maxHeartbeats 1000000 in
def modulus (k i : ℕ) : ℕ :=
  Nat.lcm (SunExact.G k) (i.factorial * (k-1-i).factorial)

set_option maxHeartbeats 1000000 in
def change (p : Grid) (F : ℕ) : Grid := { p with F := F }

set_option maxHeartbeats 1000000 in
def Field (k : ℕ) (p : Grid) : Prop :=
  ∀ i, i < k → Denominators (change p (modulus k i))

set_option maxHeartbeats 1000000 in
def dominates (p q : Grid) (i : ℕ) : ℕ → Bool
  | 0 => decide (ratio p i ≤ ratio q i)
  | n+1 => decide (ratio p (i+n+1) ≤ ratio q (i+n+1)) && dominates p q i n

set_option maxHeartbeats 1000000 in
def conforms (p q : Grid) : Bool :=
  decide (q.bottom ≤ p.bottom ∧ p.top ≤ q.top) && dominates p q p.bottom (p.top-p.bottom)

set_option maxHeartbeats 1000000 in
def supported (k : ℕ) (p : Grid) (qs : List Grid) : Bool :=
  qs.all (conforms p) && (List.range k).all fun i =>
    qs.any fun q => decide (q.F ∣ modulus k i)

set_option maxHeartbeats 1000000 in
private theorem good_ratio {p q : Grid} {i j n : ℕ} (h : dominates p q i n = true)
    (lo : i ≤ j) (hi : j ≤ i+n) : ratio p j ≤ ratio q j := by
  induction n with
  | zero =>
    have e : j=i := by omega
    rw [e]
    rw [dominates] at h
    exact of_decide_eq_true h
  | succ n ih =>
    rw [dominates] at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : j = i+n+1
    · rw [e]
      exact of_decide_eq_true a
    · exact ih b (by omega)

set_option maxHeartbeats 1000000 in
theorem extend {q : Grid} {F : ℕ} (net : Denominators q) (dv : q.F ∣ F) :
    Denominators (change q F) := by
  intro j lo hi z l u
  obtain ⟨d,p,m,h,g⟩ := net j lo hi z l u
  exact ⟨d,p,m.trans dv,h,g⟩

set_option maxHeartbeats 1000000 in
theorem common {k : ℕ} {q : Grid} (net : Denominators q) (dv : q.F ∣ SunExact.G k) :
    Field k q := fun _ _ => extend net (dv.trans (Nat.dvd_lcm_left _ _))

set_option maxHeartbeats 1000000 in
theorem shared {k : ℕ} {p : Grid} {qs : List Grid} (cert : Certified qs)
    (ok : supported k p qs = true) : Field k p := by
  simp only [supported,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  intro i h j lo hi z l u
  obtain ⟨q,hq,dv⟩ := ok.2 i (List.mem_range.mpr h)
  have cover := ok.1 q hq
  simp only [conforms,Bool.and_eq_true,decide_eq_true_eq] at cover
  change p.bottom ≤ j at lo
  change j ≤ p.top at hi
  obtain ⟨d,pos,div,le,bound⟩ := cert q hq j (cover.1.1.trans lo) (hi.trans cover.1.2) z l u
  have rel : (ratio p j : ℚ) ≤ ratio q j := by
    exact_mod_cast good_ratio cover.2 lo (by omega)
  have gap := mul_le_mul_of_nonneg_right rel (sub_nonneg.mpr le)
  refine ⟨d,pos,div.trans dv,le,?_⟩
  change (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*d
  linarith only [gap,bound]

set_option maxHeartbeats 1000000 in
private theorem checks_change (p : Grid) (F i n : ℕ) (a b h : ℚ) :
    checks (change p F) a b h i n = checks p a b h i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [checks,checks,ih]
    rfl

set_option maxHeartbeats 1000000 in
private theorem good_change {p : Grid} {a b l h : ℚ} (F : ℕ) (ok : Good p a b l h) :
    Good (change p F) a b l h := by
  obtain ⟨i,j,e⟩ := ok
  refine ⟨i,j,?_⟩
  unfold test at *
  rw [checks_change]
  exact e

set_option maxHeartbeats 1000000 in
theorem supply {k : ℕ} {p : Grid} {m : Step} {s : Site} (field : Field k p)
    (i : s.i < k) (F : s.F=modulus k s.i)
    (ok : Good p m.a m.b s.lo s.hi) (hb : 0 ≤ m.b) : Net m s :=
  net (field s.i i) (good_change _ ok) hb (by rw [F]; exact dvd_refl _)

set_option maxHeartbeats 1000000 in
theorem fits {k : ℕ} {s : Site} (h : s.F = modulus k s.i) : SunMiddle.Fits k s := by
  intro i e
  rw [h,← e]
  exact dvd_refl _

end SunProfile
end

-- SunOne
section
namespace SunGeo
open SunSpacing SunAffine SunRouting

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
structure Row where
  h : Head
  δ : ℚ
  E : ℚ
  a : ℚ
  b : ℚ
  t : ℚ
  c : ℚ
  lo : ℚ
  hi : ℚ
  first : ℕ
  last : ℕ

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
def site (k i : ℕ) (r : Row) : Site :=
  ⟨i,SunProfile.modulus k i,r.lo,r.hi⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
def make (k : ℕ) (x y : SunSpacing.Pair) (r : Row) (h : Head) : Move :=
  ⟨⟨site k x.p r,site k x.q r,(frame h y).low,(frame h y).high,r.δ*r.E,r.a,r.b⟩,
    r.E,distance h y r.δ,h.minimum,h.cap⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
def Quant (z : Pattern) (j : ℕ) (r : Row) (h : Head) : Prop :=
  0 ≤ r.h.minimum ∧ r.h.minimum ≤ r.h.cap ∧ 0 ≤ r.h.trim ∧ 2*r.h.trim ≤ 1 ∧
  0 ≤ r.δ ∧ 0 ≤ r.E ∧ 0 ≤ r.a ∧ 0 ≤ r.b ∧
  0 ≤ r.t ∧ r.t ≤ 1 ∧ 1 ≤ r.lo ∧
  r.lo ≤ 1+r.t*r.h.minimum-r.c*(r.δ*r.E) ∧
  (if j < z.s then 1+(1-r.t)*r.h.cap ≤ r.hi else 1+(r.h.cap : ℚ) ≤ r.hi) ∧
  0 ≤ h.trim ∧ 2*h.trim ≤ 1 ∧
  h.minimum ≤ r.δ*r.E ∧ r.δ*r.E+r.E < h.cap+1 ∧
  r.a*(r.h.cap+2-r.δ*r.E)+2*r.b ≤ r.E ∧
  Accept z j r.h.trim r.t ∧
  Limit z j r.c ∧
  Push z j (r.δ*(1-2*h.trim)-h.trim)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
instance (z : Pattern) (j : ℕ) (r : Row) (h : Head) : Decidable (Quant z j r h) := by
  unfold Quant Accept Limit Push
  infer_instance

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
def rowTest (z : Pattern) (p : SunProfile.Grid) (j : ℕ) (r : Row) (h : Head) : Bool :=
  decide (Quant z j r h) && SunProfile.test p r.a r.b r.lo r.hi r.first r.last

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem uses {k : ℕ} {x y : SunSpacing.Pair} {r : Row} {h : Head} :
    Uses k x (make k x y r h) :=
  ⟨rfl,rfl,SunProfile.fits rfl,SunProfile.fits rfl⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem row {z : Pattern} {p : SunProfile.Grid} {j : ℕ}
    {x y : SunSpacing.Pair} {r : Row} {h : Head}
    (cert : SunProfile.Field z.k p) (hs : 1 ≤ z.s)
    (hx : Zone z j x) (rel : Directed z j x y) (checked : rowTest z p j r h = true) :
    Legal (incoming z j r.h x) (make z.k x y r h) := by
  rw [rowTest] at checked
  obtain ⟨test,net⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨mass,cap,trim,half,d,e,a,b,t,small,one,low,large,q,u,under,over,err,
    accept,limit,push⟩ := of_decide_eq_true test
  obtain ⟨order,left,right⟩ := shares hs hx trim half t small accept
  obtain ⟨first,ord,_⟩ := frame_bounds (ordered hx rel) q u
  obtain ⟨l,g⟩ := retention hx rel limit q u
  have pos := mul_nonneg d e
  have guard : Guard (incoming z j r.h x) (make z.k x y r h).step r.t r.c := by
    refine ⟨mass,cap,order,width_pos hx.1,t,small,pos,left,right,ord,l,g,one,one,low,low,?_⟩
    split at large
    next outer =>
      obtain ⟨lb,ub⟩ := exterior hx rel outer q u
      exact .inr ⟨lb,ub,large,large⟩
    · exact .inl ⟨large,large⟩
  have dx := range hx rel q u d push (i := x.p) le_rfl hx.1.le
  have dy := range hx rel q u d push (i := x.q) hx.1.le le_rfl
  have bound : distance h y r.δ*r.E =
      ((frame h y).high-(frame h y).low)*(r.δ*r.E) := by
    unfold distance
    ring
  have within : x.p < z.k ∧ x.q < z.k := by unfold Zone at hx; omega
  have lower : (0 : ℚ) ≤ r.lo := le_trans zero_le_one one
  have suitable : SunProfile.Good p r.a r.b r.lo r.hi := ⟨_,_,net⟩
  refine ⟨⟨lower,lower,a,b,mul_nonneg d (sub_nonneg.mpr ord),dx,dy,err,bound.le⟩,
    guard.endpoints le_rfl ord,guard.endpoints ord le_rfl,?_,?_,pos,
    le_trans (Nat.cast_nonneg _) first,under,over⟩
  · exact SunProfile.supply cert within.1 rfl suitable b
  · exact SunProfile.supply cert within.2 rfl suitable b

end SunGeo
end

-- SunRun
section
namespace SunGeo
open SunSpacing SunAffine SunRouting SunTerminal

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
def head (z : Pattern) : List Row → Head
  | [] => ⟨cutoff z.k z.D₀,0,0⟩
  | r::_ => r.h

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
def sweep (z : Pattern) (p : SunProfile.Grid) : ℕ → List Row → Bool
  | _,[] => true
  | j,r::rs => rowTest z p j r (head z rs) && sweep z p (j+1) rs

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
def bounds (z : Pattern) (n : ℕ) : Prop :=
  1 ≤ z.s ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧ z.D₀+2*z.s+2*z.P+2 ≤ z.k ∧
  2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1 ∧ 23 ≤ z.k ∧ z.k ≤ 49 ∧
  (forLength z.k).lo ≤ z.D₀ ∧ z.D₀ ≤ 10 ∧ z.k ≤ (forLength z.k).hi+2*z.s+2 ∧
  z.s < n ∧ n ≤ z.s+z.J

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
instance (z : Pattern) (n : ℕ) : Decidable (bounds z n) := by
  unfold bounds
  infer_instance

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
def test (z : Pattern) (p : SunProfile.Grid) (xs : List Row) : Bool :=
  decide (bounds z xs.length) && sweep z p 0 xs

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
def route (z : Pattern) (xs : List Row) : Route :=
  ⟨z,xs.length,fun j x => incoming z j (head z (xs.drop j)) x⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
private theorem locate {z : Pattern} {p : SunProfile.Grid} {a j : ℕ} {xs : List Row}
    (ok : sweep z p a xs = true) (hj : j < xs.length) :
    ∃ r, head z (xs.drop j)=r.h ∧ rowTest z p (a+j) r (head z (xs.drop (j+1))) = true := by
  induction j generalizing a xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons r rs =>
      rw [sweep] at ok
      exact ⟨r,rfl,(Bool.and_eq_true_iff.mp ok).1⟩
  | succ j ih =>
    cases xs with
    | nil => contradiction
    | cons r rs =>
      rw [sweep] at ok
      obtain ⟨v,eq,h⟩ := ih (Bool.and_eq_true_iff.mp ok).2 (by simp at hj;omega)
      rw [show a+1+j=a+(j+1) by omega] at h
      exact ⟨v,eq,h⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
theorem legal {z : Pattern} {p : SunProfile.Grid} {xs : List Row}
    (cert : SunProfile.Field z.k p) (ok : test z p xs = true) :
    LegalRoute (route z xs) := by
  unfold test at ok
  obtain ⟨b,e⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,g,d,space,nested,lo,hi,start,stop,limit,more,length⟩ := of_decide_eq_true b
  refine ⟨⟨g,d,space,nested⟩,lo,hi,start,stop,limit,?_,length,?_,?_⟩
  · exact s.trans more.le
  · intro j hj x y hx hy link
    change j+1 < xs.length at hj
    obtain ⟨r,hr,w⟩ := locate e (by omega : j < xs.length)
    rw [zero_add] at w
    refine ⟨make z.k x y r (head z (xs.drop (j+1))),uses,?_,?_⟩
    · change Legal (incoming z j (head z (xs.drop j)) x) _
      rw [hr]
      exact row cert s hx (follow hy link) w
    · dsimp [route,incoming]
      rfl
  · intro j hj x hx
    change j+1 = xs.length at hj
    obtain ⟨r,hr,w⟩ := locate e (by omega : j < xs.length)
    rw [zero_add,hj,List.drop_length] at w
    refine ⟨make z.k x x r (head z []),uses,?_,le_rfl,?_⟩
    · change Legal (incoming z j (head z (xs.drop j)) x) _
      rw [hr]
      exact row cert s hx (endStep hx (by omega)) w
    · change (frame (head z []) x).high ≤ (z.k-1 : ℕ)
      simp only [head,frame,zero_mul,sub_zero]
      change Zone z j x at hx
      exact_mod_cast (by unfold Zone at hx;omega : x.q ≤ z.k-1)

end SunGeo
end

-- Sun20Schedule
section
namespace SunAt20
open SunSpacing SunAffine SunRouting SunTerminal SunMiddle SunGeo

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
def head20 (z : Pattern) : List Row → Head
  | [] => ⟨cutoff20 z.k z.D₀,0,0⟩
  | r::_ => r.h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
def sweep20 (z : Pattern) (p : SunProfile.Grid) : ℕ → List Row → Bool
  | _,[] => true
  | j,r::rs => rowTest z p j r (head20 z rs) && sweep20 z p (j+1) rs

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
def admissible (z : Pattern) (n : ℕ) : Prop :=
  1 ≤ z.s ∧ Enough20 z ∧ SunPack.plan20.lo ≤ z.D₀ ∧ z.D₀ ≤ 4 ∧
  z.s < n ∧ n ≤ z.s+z.J

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
instance (z : Pattern) (n : ℕ) : Decidable (admissible z n) := by
  unfold admissible
  infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
def test (z : Pattern) (p : SunProfile.Grid) (xs : List Row) : Bool :=
  decide (admissible z xs.length) && sweep20 z p 0 xs

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem steps {z : Pattern} {p : SunProfile.Grid} {u D j : ℕ}
    {x : SunSpacing.Pair} {xs : List SunSpacing.Pair} {r : Row} {rs : List Row}
    (cert : SunProfile.Field z.k p) (hs : 1 ≤ z.s)
    (ok : sweep20 z p j (r::rs) = true)
    (seq : Sequence z j (x::xs)) (length : rs.length ≤ xs.length)
    (ends : z.s ≤ j+rs.length) :
    ∃ ms : List Move,
      Valid (z.k-1) (terminal20 z.k u D z.D₀) (incoming z j r.h x) ms ∧
      Free z.k ms ∧ (active ms).Sublist (sites (x::xs)) := by
  induction rs generalizing j x xs r with
  | nil =>
    rw [sweep20] at ok
    have hx := seq.1
    have leg := row cert hs hx (endStep hx (by simpa using ends)) (Bool.and_eq_true_iff.mp ok).1
    let m := make z.k x x r (head20 z [])
    refine ⟨[m],⟨leg,le_rfl,?_⟩,?_,?_⟩
    · change (frame (head20 z []) x).high ≤ (z.k-1 : ℕ)
      simp only [head20,frame,zero_mul,sub_zero]
      exact_mod_cast (by unfold Zone at hx;omega : x.q ≤ z.k-1)
    · intro s h
      rw [List.mem_singleton] at h
      subst s
      exact ⟨SunProfile.fits rfl,SunProfile.fits rfl⟩
    · exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
  | cons v vs ih =>
    cases xs with
    | nil => simp at length
    | cons y ys =>
      rw [sweep20] at ok
      obtain ⟨test,passed⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨hx,links,tail⟩ := seq
      obtain ⟨ms,valid,free,sub⟩ := ih passed tail (by simpa using length)
        (by simp only [List.length_cons] at ends;omega)
      have leg := row cert hs hx (follow tail.1 (links y List.mem_cons_self)) test
      let m := make z.k x y r v.h
      have eq : m.dest = incoming z (j+1) v.h y := by
        dsimp [incoming]
        rfl
      refine ⟨m::ms,⟨leg,by rw [eq];exact valid⟩,?_,?_⟩
      · intro s h
        rcases List.mem_cons.mp h with rfl|ht
        · exact ⟨SunProfile.fits rfl,SunProfile.fits rfl⟩
        · exact free _ ht
      · exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ sub)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
def starts (k m S : ℕ) (h : Head) : Prop :=
  h.cap=S ∧ h.minimum=(Sun20Criterion.lam k m : ℚ)*S/100 ∧
    h.trim=(Sun20Criterion.twiceQ k m : ℚ)/200

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
instance (k m S : ℕ) (h : Head) : Decidable (starts k m S h) := by
  unfold starts
  infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
def region (k m S : ℕ) : Region :=
  let L := (Sun20Criterion.twiceQ k m : ℚ)*(k-1 : ℕ)/200
  ⟨(Sun20Criterion.lam k m : ℚ)*S/100,S,L,((k-1 : ℕ) : ℚ)-L⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem budget {k m S e C Z : ℕ} (hm : 0 < m) (h : Sun20Criterion.A k m S e C Z) :
    Start (region k m S) (k-1) S C Z m e := by
  have mass : C ≤ S := by have := h.1; omega
  have l : 100*(C : ℚ)+(Sun20Criterion.lam k m : ℚ)*S ≤ 100*S := by exact_mod_cast h.1
  have q : Sun20Criterion.twiceQ k m ≤ 100 := by unfold Sun20Criterion.twiceQ; split_ifs <;> decide
  have q' : (Sun20Criterion.twiceQ k m : ℚ) ≤ 100 := by exact_mod_cast q
  have p := mul_le_mul_of_nonneg_right q' (Nat.cast_nonneg (α := ℚ) (k-1))
  have bound :
      100*((e*S+m*Z : ℕ) : ℚ)+(m : ℚ)*((100-Sun20Criterion.twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*C ≤
        (m : ℚ)*((100-Sun20Criterion.twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*S := by exact_mod_cast h.2
  rw [Nat.cast_sub q,Nat.cast_ofNat] at bound
  refine ⟨hm,mass,?_,le_rfl,?_,?_,?_,?_,?_⟩
  · dsimp [region]
    linarith only [l]
  · dsimp [region]
    positivity
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [bound]
  · dsimp [region]
    linarith only [bound]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem lower {k m S P : ℕ} {z : Pattern} {xs : List Row} {p : SunProfile.Grid}
    (ran : Table) (hk : z.k=k) (hc : P ≤ z.P) (cert : SunProfile.Field k p)
    (ok : test z p xs = true) (start : starts k m S (head20 z xs)) :
    Sun20Criterion.Local k m S P := by
  subst k
  intro e C Z paid hm h nd bd few
  apply realize ran
  unfold test at ok
  obtain ⟨b,tests⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,enough,startD,stopD,more,length⟩ := of_decide_eq_true b
  obtain ⟨ys,u,D,len,seq,lo,hi,room,all⟩ := placement20 enough nd bd (few.trans hc)
  have lim : 18 ≤ SunPack.plan20.hi := by decide +kernel
  have spaceOK : Room z.k u D z.D₀ := ⟨enough.1,room,startD,lo,stopD,hi.trans lim⟩
  cases ys with
  | nil => simp at len;omega
  | cons x ys =>
    cases xs with
    | nil => simp at more
    | cons r rs =>
      simp only [List.length_cons] at len more length
      obtain ⟨ms,valid,free,sub⟩ := steps (u := u) (D := D) cert s tests seq (by omega) (by omega)
      let f := terminal20 z.k u D z.D₀
      let flex := (slots f ms).map (fun t => t.site)
      have parts : flex.Sublist (sites (x::ys) ++ four u D) := by
        rw [show flex=active ms ++ four f.p f.D from slotSites _ _]
        exact sub.append_right _
      have picked := parts.append_left paid
      have fresh : (paid++flex).Nodup := all.1.sublist picked
      have good : ∀ i ∈ paid++flex, i < z.k :=
        fun i hi => Finset.mem_range.mp (all.2 i (picked.subset hi))
      let us := SunFill.vacant z.k (paid++flex)
      have perm : (paid++us++flex).Perm (List.range z.k) := by
        apply List.Perm.trans (List.perm_append_comm.append_right flex)
        rw [List.append_assoc]
        exact SunFill.complete fresh good
      refine ⟨u,D,z.D₀,us,incoming z 0 r.h x,ms,spaceOK,perm,free,?_,valid⟩
      obtain ⟨c,v,t⟩ := show starts z.k m S r.h from start
      have frameEq : incoming z 0 r.h x = region z.k m S := by
        dsimp [incoming,frame,w,region]
        simp only [c,v,t,zero_add,sub_zero]
        ring_nf
      rw [frameEq]
      exact budget hm h

end SunAt20
end

-- SunMatrix20
section
namespace SunProfile

def matrix20_0 : Grid := ⟨2896311914496000,41,2,1,41,0x3b00003b00004c00004c00006900009700009d0000ae0000b50000b50000df0000df0000df00010000010000015d0001440001140001000000fe0000df0000df0000d90000b50000950000a900009d00008700006900004c00004100003900002d00001f00001300000b000005000002000000000000000000000000⟩

def matrix20_1 : Grid := ⟨6758061133824000,41,2,1,41,0x3b00003b00004c00004c00006900009700009d0000ae0000b50000b50000df0000df0000df00010000010000015d0001440001140001000000fe0000df0000df0000d90000b50000950000a900009d00008700006900004c00004100003900002d00001f00001300000b000005000002000000000000000000000000⟩

def fields20 : List Grid := [matrix20_0, matrix20_1]

end SunProfile
end

-- SunSectors20P01
section
namespace SunProfile

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector20_0_4 : tile matrix20_0 4 0x27c45f00000018019a9fa5b5050022f3c2dc8000000c00cd9cb63400000060066a75a53580008ba79c9aa10017dcdd8d900000030033535e750550000e66cacc0000018019a9942eb38000069a625aa8003ce9c197dcc009372f59f5800000060070cb8eb480000034beb4100000cf006752d0c972e0000e5481910000018019a94aa90300000695db0820003cf24afcbde80000724c218000000d25d5a1800033c019d49aef116002c7914d828000000300386466f48000001c85418000000300335207df7000000d2234f8000079c03818f670900000003003851d7071000000060106c7b38480000038e502100000068ec0ec000019e0134a37a283a00001a405e1f4002eba47da5b8005cba4f89052007fda62458a800badc6853100000030033519aef6400000e2cbd320000000c00e18b7d9c00000068c373c000019e00cea2b054d800001a31f55e7801efc52a03c000003003362582380000018019a89bc23b40022f1076f7800000060070c3ced68000003441dbde0000cf006750e2c1ea60000d110429c000f7d11ae5ae4012bd15483a67021de14d1e40000000c00e142c7d3400000958041b091d24000000d0a68f2000033c019d42e65a7c0043b8373c840000068425d5800019e00cea0bf879800001a10e6ef80015bc10a9f150000381287400000060066c01bfe000000300334ff6f88080000d01950a400079d035d8e1000f2d04f8af700159d0ce130e003b0d1b5724e007d9e7d582800069fca400053cf418d0000d3db11000a74f88be0053e77200000060052a75550000069dcec000cbce34000000c00a54e11a00000d396c6801974e8d60008fd3c2dc805239aa65500000e6ac00000060052a6bf560034e9b50e00127ccc8000000c00a54ce2d0003bd342aa001974d1fc0008fe6290b000069913800053cbb4000000c00a54ba4100000d2f99e001974c1dfc008fd32990004334ddd9802ace5a700000060052a58ecb8000696af3200cbca9fe80000d2b208000a74afb500053e518180000694ca400053c9bff60000d27d70000a74a00b50053d2a14c003439289200001a4b5440014f22a108000348dd400029d243c80014f91080000018014b21371000034854180029e3f3e8000071dbe000003002951e8f0000ef47c2a00065d2071a002e3488d3e0170d2628b009ab4b73a7049ae39880000060052a381b8000068e771800cbc699200000d1ac9c000a746d0e80053e2f680000060052a30dcf001de8c862000cbc59c000000c00a545a650003bd16fb38019745dcdd008fd19cca005238a65100001a2ab320014f12c11c000344e2600029d140040014f883b7bc0000e21100000060052a224b90034e88f6800127c3d7300000e1bde4000068751c00053a1fde0003e6890b2002c7a2b4b0012ef0ca61000034346760029e15ef800006859e0c0053a17c440029f09e40000030029509550000034289340065e11080000060052c1f0e80000d07ef8000a7422f8e008ed0a4180051f837c0000018014b0579800003418e300029e07515000068230f80053a0a1200029f021fdd00001c074000000c00a540943a0069d02dc20024f807a6e0001fff8000001801427fbfc00001a0092c00326809580016fa0646000cf68381a005a7a1b4a9829f68ec0ec14db8a39b3cb9000069efa000939e340000d3df40045cf1a0000d3df400879e3400030000400c90087403794ee400034fb005679d5540003000066d4380001800029b64000e74dee000bdcdb20000736c800030000400cd4e00019f0087538d011cd398013cd3b00192e6640001a680003fcc2c0003969c000034b8980049cb69000072da400030000400cd006752ed00c2d2fe00e2d3200121d3560180e55a80000c00014a6000034ad0015b941400003000064c516000180002939f000e792a180003497a00049c97a0000725e8000392f400030000400c90065402654920000349d405cb4a38072391adc000391ba800060000a44ec00030000401a99105000030000520c0000d2210056e3fdc0000c000147b800038e8000068f0000fe904804ae92180e5e9600224f1a64800060000a354006da37000adc5d300001c6000003001f51670000d1880075d1940095e29b60000c00018a0f00003000051300000d1440056e22c0001c42200001c3ad00001a1ef40024e1ef40003875a0001800020066a20000cf8043b0cf2000070cf20001800020068a1c000d5a2200321a24a039fa2bc0537c280000342cc007f83f7c0003423d80049c23d800060000a1000001802a30579800060000a0ce006da0e800ada134024bc142400018000303230000702fc0001800020068a07c00d5a0800115c04ac00018000280e801b7ffe0001a010003da0460129a0a80329a1840671a38c0e7dcec0000d3ec00779d800030000400b99a0000d380035ca3800060000a520018720c0003492001de490000d29800e7290000c0001002d401e1480000696012ed300293c6e0000c00018980001a28800ef1300006000080172880000d18012dc28000707400030000601000060000a0800bf42003ce8700aed1e0353cc00038800069000be0000802c2800030457453ed = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector20_0_5 : tile matrix20_0 5 0x17b9845000000c00cd5f5adda4001175fc9d303001e7bc27de7cc00003bbc9f98000006bca121800019e00cedcca3300000001801c20094802e37328cc000000d751f88000033c019d5da8e5140039fb8700a00000060066ae36b4668008bae50b4cc000f3af4d8af8004f3db7ca7800000300336d692940000000c00e15b0163400000958041b69a478000000d6b494a000033c019d5b3a1e4c0043bb340cb4000000300386cd032d0000018019ab41d69c40047eb44eba600061f62ebcfe00000ec133ea0000018019b5d75f8000000c00cd57ce56c2c0117588b3b86002fb59332350004975bd2c27800f5fabb8b18000000300386ad0ddc000001ab054f80000678033aace909600061ead71a838007bf530a30800000060070d48149e00000354c28c20000cf006755494b56000c3e9f9f280000018019aa86b4ba00022ea8966924003ceaaa29a1800d274d032e800000060070d309700000003003354cd1e0000045c01e552bb7180000035340cba0002ff00f369369100000018019aa5482ad80022f46f529000000060070d15e9b000000351bd4a40000cf006754434f1940000d48a174a000f7e823cfe400001cfd2da8280003500d1290000cf50a9f5100026b539ff11b00f0756fd8fd001be3bfbf800001df70e40000d7e681800a7be4af60001de6be00000d7abd0000a75ee0160053d7cad20029bbc0dd80001dd6a9e0000d76bb0000a75deee00053ee7f3400007723200000300296dec40000003002e56f4b09e0001ae17f9c001bfb8140000018014ab8700a01b3ae39980081eb9946602d1ae933e00ddebc86800517db95b40000eda780000060052dad8000000c00a55b0c98003bd6c524001975b5cc000caed559f8000768f000000300296cf0e200006b447040053ad348f00476b589c001c3d98cb00000ec66d300006b214de0053aca5b00029f626000000300295617c300003afd7c00001ac0c9c8014eb07ed000a7ac5b7800716b366900365ade388020275ea0000003002955da1000003ae510000018014b5c0c000003002955c3f9000ef575d7e00a0eb5f200000757716300001d5dc58c0001d5f0000000c00a555b9000000c0245560a9f00d1d59258003ef567f2a0125d5b2d4005e3aaf5500001d5252d58000754aa00000300296a6b1000006a9f5600053aab1a3805e7516ae80003a7940000018014aa7abac0077aa05d00032ea84248011faa4c2000716ab4de80437d346000000c00a5537636003be9667000006a612e00053a99a3c0029f49b4880003a37a9480000e8dea520000e8e800000060052a8d200000060122a8f8de0068ea3f1d001f7a918820092ea5528002f1d168a00000e8776000006a23fea0053a8a92e0029f4260e00003a0500000018014b3f94800003501f900029d4175c0023b50baf400e1d464b4006c7539460045fd5eaf00267f11f86f95a40001df2b4800060000801c2bf0a001c7bf0a0000c0001003457e800dcef21a0000ef10c00030000400d15e8001ab5eec022b5f0002abba780006bb0800ff7124000076f6200006b81400093b7b10000d71240045dc0a0000ee050000c000100324019500bc56dc0000d728015bd73e017bd77601daed3f00000ed52800030000400d15ad801abb34c0000359fa60049d9a6000060000ad000069802a363f5000060000ac88006dacb000adad1e024bd85200001800035fea000060000abe00001ac1600add70300001ab9440024eb8180003ae060001d6d600018000200648032a0132d654000356a0007f578004cf589807ff5b200fbbab72000030000557c0036ea800001aaa8003faac0007fd4b7c0001d46c800060000801a3502e800075000000c007d53ac0003546001d7a6fe000030000696670000c000152e000db5320015b538802b354e8072fa48800074652000060000a8d2006da8e800ada90400edd0c00003510c007f9ff600003000053ef0000d40a0056d41c0076d45000d5d4a001aad584046aef400035f000d76dc00035cd001dee50000c0001002e56c0001d940000ecb0000c0001002e5600001ad001e35d8094f5a80003ad400030000400b9aa0000d560035d320000c0001a3a000180002a5002fe80000351000d6a800aed5e02b7df0000c0001580003a00006a800be00008042280003039a44011 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector20_0_6 : tile matrix20_0 6 0x1bdffb0900000f727a100000018019bb72324000000c00cdd9f443c00000030038763a530000001b67e3180000678033adaf1e2500061edc603920009e6ddd361ec00dafac28a980000006d71a8d800000e3007175c6a36000001ead95200000036b10b100000cf009a751cae00000018019ad38f93000000600f2b4d0ce2c00001b5373c570017fe8f0de40000001801c3a18de5800000da3c379000033c019dcf7e0b40000060066b3a68d6380001b4087f44000f3b4af00db402e1b608d2ee0078de677220000003003372db20e0000018019acc5939a00022f8f9d6b000000060070e36aed800000363e75ac0000cf0067591661ee800c3d9351c95000f7d95422df9012bf18e3010000018019b87c782000000c00cd623e96c8001176296d630001e7c1bcae00000003003840129614f0f400000b9804ab819ec0000000c00cd0045583795c000057d857cfc00008bc02fdc053fa00000060066afe4e98180001b02af978000f3b0c7f74fc044bb195a67400697b3761e3800b39efc7c80000f78780000060052b7a424001dedf2f6000cbee66800000c00a56eb740003bf71b80000060052b6fc9000006dc9e8400cbb77aaf807a7b65ac00003d9f8c60001b6a5f00014fb1d2980003d7b7700001b6154e0014ed9878000f9b6f36c00917add6800003d621620001b593a00014faa9000000300295a9d4800003d417500001b51cae0014ed5a9800171e9acbc0000f465a5c00003d179000001b471c00014e00a6b494b68049ed2c930017be86379600007a0d000000300295a006580003cf16800001b3e9100014ed0f2f001cdb4f2d801106d747e00751e6de000000c00a567198e003bf35c7000006cd90b00053e62c9cd0000799100000030029597e6800003cafaa00001b2e1640014eccdc5601cde51dfc8000180002007cb274d88000791a00000030029591d33000ef64be460065f1fce0000078ed6000003002958dff80000363cdce0065d909dd002e36539ac01ebf198c0000060052e2b8000000c00a562f9d0003bf14e80000060052b1509c001dec5573800cbe20d900000f0d25d00006c3c6c00053b12aa4003e784b4800003c15c0000000c00b90040705700000060052b06f2b8046ec22518016fe067b00000efefe000006c04bc00053b03810003e6c2be7e0361b1a3aa81d7ecea7200f6d876a3bee0000f77850000c0001dbf2400036e6680049ee000003001f5ba0007adbc200d0dbd800f0f6a1280001ed425000060000801c2da97c01c7d987800036cc600049ecc600007b3180003d98c00030000400c90065402656d60062bd7f28000300005ae50000db040056db120076db6c0240f5700001e9930000180002d3f801b6d4a002b6d54803b7a38e000060000b480006de7e800036834007f688000ff697802d76b40062bcf16800030000736a80000f36f000030000400d1672001abcbf340003cc000006003eb2c80001b32200ebb330012be4f00003c86400003c8000006003eb1e00001b23400ebb246012bb2a001a9e35c40001e331800060000801a2c6000007895520000c0001626a0007380003878d800060000b0fc006db138018db15c01cde11e80001e12700007849c00030000400cd0067582c0000d85d00bdeffd00000c00015fa000036030015b607c01db618005cf639c0c8f679816b3dd0000f6b000060000ea50000dad00077d6800030000400b96900006d80096db801c1e720000c0001ca8000180002cc002ff13800060000e0b0000c0001618017ec60079d900129b4004a3d0000600008014ac000302a8436fd = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector20_0_7 : tile matrix20_0 7 0x7fb7c40400003fc483a8000000300387ef6ebc000001bf440b80000678033afadfd35100006fd83dda0007befe47a4600095ff238a0000000c00cd7c192a400000300797dc0f110000018019af7ec40440022fea6fbd800000060070fa0de880000037a9bef60000cf00677cab9780000000c00e1004a40171f1c8a800000060066bc8c37000008b803caf0d6df5800006f345a6200096ef679177801126f9c262e001ae7dbbb67000000060070f780878000003ed22560000006edddb3800019e0134bbde23e1e01edf588a70000003003379fe5fe0000000c00e1e87c040000006e9b164000019e00ceba898f2c80187baf25a7800279bb077d04002e1f27b2100000001801c20094b99df83000005cc0255e571a80000000c00d9e571a800000060066b99df8300011bf22cfa0000003727b2100000cf012878c37390000000c00e1e206cb0000006e30dce400019e00ceb8e0de0800187b9d08d68005b1efefdc000000300335c08068000045c01e56f7fec240000370644618002ff70b1347c003cf73c9c3fe010cf78139bd801cd7fef0100001bfdfe00014ffb91800003fc636c0001bf440b8014efe826000f9fdaf000000c00a57d5e900000df703040197f9d20000018014af99d680001fc33500000df238a000a77d315100b8df845c005c7f6cc0000018014af6ad060001bddc220032fea6fbd80001fab8000000c00a57aea9a0069fd18a000006f4bd800053bda22000737e68b4c40001f9d1000000c00a5f2e1800001bcbc340014fe391500003f0780000018014af05eb00001bc46140032ef230dc0171bcfdc500cf6f7fbc006cff79a000000c00a57766400000ddf0f100197edddb380000fb776ce0000fb776ce000180002007abb9dc0003de014abb62b000007d92500000376912b0029ddd3474058bea9c0000018014aeaee800077bad4f00032fd331900003e87c040001ba3e540014eea34e000f9bafff8009afd010000003002979c7fe00006e773800053f32c000000c00a572f9600000f93d9080006e59d400053b9aa1c005c7c63800000300295c766d000efe206cb00000f87a8000006e23b0000538029ae29c800127b8bb0c005efc1e3e00003dfdfb80001b816180014ee1884000f9b9167d00f96e82a600719bbebd8039861afeff800003fe2740003fd4580006000080002008ebf480001bfae013bfdaf00001fe000003001f5f530000fe580001be90003fbf160169fbfde000180002f7800007ec30000dee0001ffd2f60000fd3b000030000400d179e00003f1500006f24000fef30001fef570074ef8a00cf7dfe2000060000bbc40001f6a70000180002ed8001b6ee0002b7d6a7800060000f5774000180002eb2001b7d0d800006e91600093e9160000fa458000600008019a00ceba020001ba7001c5ba800205bb10035df32c0003e4980006e58000ffc3d400006e29c80093e23b0000f87a80007c638000600008019200ca804cae38007a7c03e000060000b7dc0001b81c00adb84000edb8fa0355b9c00451bc1e09c5fe00006ff001afcf000060000bcc00037b80256fa0065fb6000060000ba800037700257c80001f000006e1001adce009fbc0033fe00006f000be00008020ac0003020742a25 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector20_1_4 : tile matrix20_1 4 0x13f4b6a0a0000e78dfd20000018019b39b163b00000d3b3379170033d3de020c000ace6f49090000000c00e19aa65500000069b67e2800019e00cecd1611e000003003353486b6600045d34c4b5500079e60eeeeb00001a634c8dc00067a6571a68000cfa7065f7300417cb57990000003003352e97d0680045e56d2d40000018019a95010f5a0000695db0820003ce96419b500056f256c6d000000c00cd499511100011749f120a4001e791508400000060066a43201a800001a46c5916000f3a47da5b80015ba52aa40c0031da5f0dccc40639c7e35183000038e658f40000060066c6c830c000003003351bd141d00045d1dac242000bed1e1683e000f2e2ec3f99180000e2dad230000018019a8ac15360000068c16e07c0058f1275f6800000c00cd87e6c400000060066a2259384a008ba262b4c60017da28197c4001e5a335dec800417c33e2e5000003438b07a9800cf85347900000060066c212eac00000300335087377c00045d096eb6d00079d0b9969f000f2e0a5f580000018019a82153e2a0000682fe1e60003cf0250e8000000c00cd807299400000600669ff340ac00001a0235daa000f3a0597e47c01e5a0de59f9803a7a1d4629800729a405e1f400ec1cfb1fe0000d3f948000a79e4b700001a7a8300014e9f117c00a7ceaaa00000d3aec5000a79c23400001a71f860014e9ce28000a7a777d80068735fab000034da8700029e67732000069a3f800053a6a3e00029f31485800034c89c00029e5e600000060052a5d2080000697ccf000cba60efe0047e996c900219a6eecc010372d38000003002952c765c00034b57990065e54ff4000069596a60053a580f00029f28ed7000034a65200029e4ea00000060052a4d2600000693bde000cba5029c0047e950a600219c97a000000c00a59289200001a4a8600014f22a108000348dd400029d243c80014f9038d00001a426e20014f1e58000003002951e8f0000ef47c2a00065d1f9f40023f487344010cd2628b009074b803404ade387a0000068e77180053c699200000d1ac9c000a746db920053e30dcf000068c86200053c5d3000000c00a545a6500000d177374019745fba0008fd19cca004338af00000018014b14ca2000034556640029e2518c0000689aa980053a280080029f1087940003444f6c0029e1d4700000687ae600053a1fde00029e88f68001a1a2c6b00102f0d19d800034369530029e1627c0000685d7a20053a18e500029f09a6a400034290600029e0fdf0000068430a00053a123a48029e853c9801a1c16f1c0000d066f9800a781d4540001a08c3e0014e82848000a7c058e680000701d0000003002950250e801a740b7080093fff4200000d006ff800a3404ac00052d03230004e741cbc00233d0e06c0109f4761f00886c46059e5c800034f7d00049cf1a000069efa0022e78d0000600008019a0114a7d001cba7de020bceaaa0001800029d8001b73614000069b84800939b640000e6d90000600008019a9c00033e010ea70c01c5a7300205a77202f1ccc800034d00007f985800072d38000069729c009396d20000e5b48000600008019a00cea5da0185a5fc01c5a6400243a6ac0301cab5000018000294c0000695a002b72828000060000a4ea0001c950c00018000292400006930002b694700667220a000060000a442006da45e00adc7fb8000180002904801b71e00000d1ee001fd20c0095d243012bd2c002ade3700001a38c003fc69920001800028ca00007174c000071800000c007d459c0003462001d746a803af8a6d80003000062740001a288003fc48e0000180002892801b71088000070eb40000687bd0009387bd0000e1d68000600008019a8800033e010ea1c00001a220024da2600339a2bc0463c33c80001800030b30000d0c2001fe0fdf0000d08f60012708f60001800028400000600a8a134015fc1760000180002833801b683a002b685000a2f03230000702fc0001800020068a07c00d5a08a0115c04ac00018000280e801b7ffe0001a010003da0460129a0a802bda1b006b1a3a00e27cec0000d3ec00779f400030000400b99a0000d380035ca60000c00014b0017f20c0003492001dc00014800006930068d30019bc6e0000c00018980001a28800ef1300006000080172880000d18012dc28000707400030000601000060000a0800bf42003ce8700aed1e0353cc00038800069000be0000802c28000303db44929 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector20_1_5 : tile matrix20_1 5 0xbeb9ad4000000300386f772fc000001afae6b50000678033abfb384080061f786e77a00000d7a6c57c00033eeb24ad400001dcf230800000300336e1c0280000018019ab8dad19a0022eb91da0a0003ceba41533080796bb51ca2800acf6ec788400000ed31bbb7100000ed348f0000001ad70b700000678033ab61dbd6e0058eb6743c980072f674b4c000000c00cd5967093600003b19b4c00000060066d8267d4000003003355f395b0b0000d61e8f3c00079d63fde62000f2d683ad388019fd6f4b09e0031feb7ec7e800001d643fb6a0000356b8d41c000cfaac68e00000060066aad9d2380008bd4c28c20000001801c3520527800000d53c0ea000033c019da6819740000003003869a065d0000018019aa73fe2360047ea81b73c80061eaa4a5ab000dd6abed87de0133f495a5b000000c00cd52a4156c00117a33dcb80000003003868af4d8000001a8e57180000678033aa3e790e30061ea450ba50007bf42c411800000c00cd50e83ff0001179fa5b50500006a01a25200019ea0b0d4520033ea1e18bf0008a6a5a13ee001766aed4ded0032af7f7f000003beb9ad40000efae6b50000c00015f8500003ec01a15f2d400000d7e6818034bbdc02c0001de2f720000d79af8000a75eaf400053d7c95ec029bbb5d800001dcfe680000d7499f000a75d6a9e0053ee547d000077028000003002957037c000ef5c43600065d71ccc0023f5cddc000e2d77bb8006cbb72b680001db4f000000c00a5b5afb80001ad8a480014eb6b980011dda3c000000c00a55a691e003bece06500006b404800053ad11c10029eb533b001c5d94b600000ec4c00000060052ac5290001deb1a62000cbac8a040047f60fda00003af57800001abf5f00014eb0327200a7ac2f8600536b319600365ade38801e4f5cfb400003ade1700001ab87f20014f59fca80003ab97bc0001ab054f8014eac92c000a7ab5f200053755eaa00003a9ac400001aa81100014eaa78a000a7d45aba0000e9e500000060052a9eaeb001dea8174000cbaa10920047ea9308001c5aad37a00d974dd8d80003a5b2b00001a984b80014ea68bbe00a7d27ad80000e8fc7400006a462080053a92ea80029ea55280014dd192d00000e89b00000060052a87d7800006a2841000cba8b4500047f42230000039fe2500001a80fc80014ea09c5c00a7a85ff000536a395c60365a9ca3001a96aef5100d49874937cb500006bf0a00093bf0a0000c0001003457c00000d7e800afef21a0000ef10c00030000400d15dd800035e80022b5eec02abb9f00006ba7800ff71240000771240001dc490000c000100334019db7b100003000056dc0000d6f80056d7280113d7610172ed3f00000ed52800030000400d1b3f4c0003b4000006003ead1e00abad6c01bfd8fd4000180002b22001b6b2c002b6b32803b76148000060000d7fa8000180002af800006b05802b75c0c000075c0c0001d7030000c000100334019d56a00003574802f757a80377589806a75b200d7bab72000030000557c0036d5840056ea800001aaa8003faac0007fd4b7c0001d49a000060000801a3502e800075000000c007d54380157546001d7a6fe00003000054c80000d4e20056d4eb0076d53a0195e9400001a958003fd1d000035208007f524400ffa32900003000068860001a8a0003fd0700003a00400003000053ef0000d40a0056d4300095d469012ad4b801e8d5950492ef400035f000d76f800035cd001dee50000c0001002e56c0001d940000ecb0000c0001002e5600001ad001e35d8094f5a80003ad400030000400b9aa0000d560035d320000c0001a3a000180002a5002fe80000351000d6a800aed5e02b7df0000c0001580003a00006a800be00008042280003039a43c1d = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector20_1_6 : tile matrix20_1 6 0x1badc50800000c00cd6f3f57ea001176fc0cb83801e7db919200000060066b7180e480008bec413b80000001801c20094ec413b80000036cd3dd00000cf00675b04697700000db5142d080109db97e666001b6f5cb5840000018019bab6548000000c00cd6b208d8c00117d4589240000060066b4d0ce2c00001b5373c57000f3e890769000003cf098e9800006d021fd100019ed22250ba004d6d7a9f489011cf99dc88000000c00cd66ec3c7000117cbda2600000060066b2be93e400001b3164e68000f3e4dd457800003c7dae400000060066b1c4c24700001b22cc3dd000f3b2967bbb001c1e2e2f8d000003c3e3c100000060066b11f4b640008bb14b6b18000f3e0de570000003003358483b6400045f014fe80000018019abfb3840800006c0d431fc003cec31fdd3f00936c6ac1478011d6ce9a358e02547bf69800003deb2140001b7c4838014fbadd000003dc6e0000018014adc9e840077b73b900032ede0fa80171ede6d80000f6a5f000006db2d600053ecace60000f5eddc00006d855380053b636e80029ed9f8c6014db6fc9000a67add6800003d5b2a40001b593a00014fa9d4800003d417500001b521540014ed52dc000f9e9acbc0000f494b680006d2c9300053e8bc800000c00a56879780000f41a00000060052e7dd100000da0065800a7685410008eda372e8047769e5b001c3dae8fc00c3fcea7200001e6f4a40000d9c663800a7cd26600001e644000000c00a565f9a00000d992180019766b8e000b8f2bea8000079477f2000060000801f2c9d3620001b29cd6003d791a00000030029591d33000efc773880001b1fce00014ec84ee800a7b25f2300716cb859003b3e35c400000f17ce800006c648f00053e269d90000f106c800006c4aa900053b158d0003e78658200003c24e0000018014ac225180001b0af9f8032f8266c00003bfdc600001b014fe8014ec0e04000a7b0702c00536c39d9e0311b1bff0016a6cf352e0cbf864b3bee0000f77850000c00016e8000036f08015b6f6001dbdbf24000300005b6c0000f661e0000db46800127b3180001ecc60000f68d0000c0001003240195009975fca0000c00016c1000db6c48015b6d6005ab6e400783d6800007a940000daa9001fdab8003ff4e040000c0001d1c70000300005a400036da5e0056f3f40001b41a003fb440007fb4fe0217b5ca0353e75c0003cdaa00003cdbc0000c0001003472fcd0000f3000001800facc8802aeccc003aece4007ff93c0000d950001ff21900000f2000001800fac7800006c8d003aec91804aecb2007a78d71000060000b1800001e2310000180003878d800060000b0fc006db1380119b15c0159e11e80001e12700007849c00030000400cd0067582c0000d85d00bdeffd00000c00015fb400036030015b607c01db618005cf63880ad76798149fdd0000f6b000060000ea50000dad00077d6800030000400b96900006d80096db801c1e720000c0001ca8000180002c80000d980095e0b0000c0001618017ec4004ad8c00cbb400453d0000600008014ac00030294431ad = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector20_1_7 : tile matrix20_1 7 0x7e932a000000300335fc8f48c00045dff340ac00079feb7f4d440001fca835000000300337dc0f110000018019af85719960022ef9c262e0005f6fc292dac0092fe9b962800000c00cd79c962f0000037aedacaa401e7f2130d2000007de2bf4000000c00cd78139bd80011778849f3d801e779a2d310003837b3c8bbc00707ec669ad1400003ed53eec0000060066f5a2856200003760efa08000cfe91bd3c000000300387a1f0100000018019ae9bb63600047fce846b400000dceca11900033dd44c7964012af9226da0000018019ae3a52cc980006e53cb528003cfc40d96000000060070b8c3739000004ac020de158c50000006e2809c000019e00ceb832230c00001efc0cb838000370124d30000cf71c1bc10006a773054f3800a2b77340c4801403ff06600001bfed3c0014ffb91800003fc636c0001bf440b8014efe826000f9fd94980000fe819000006fabd200053fc8e280000fdfef000006f866a00053be541a803e6fbab580245fb49860000dee2fe000a7f5700000018014af57a800077fa31400000de97b0000a77af55c00b8fcc900000060052bcb86000007e334800003791fd00029fc17ac00007deaee0000377e9bc0029de1d51401f379e30c015edeee1100af7ee770000018014bdb1580000376f8900029fb0c4f00007d6a780000375d4100029dd9bb0001f3ea34e00001f4a3600000dd362c800a7e87c040001f3b9c00000dcfae8000a7747ca8007cdd57a48048be622d80001b9aa1c0014fc9ec840003e3f1c00001b919f80014ee59d4000f9f15f500000f882de00006e29c800053f078f80000f7f7ee00006e058600053b86210003e6e34b800245b9c7fe0122eeecc8009df8522bfe00000ff7380000ff73800030000400d17e9000037f5c022bfb5e00003fc000006003ebea60001fc5000037cb0007f7d2000ff7e2c0353f7000007e97b000060000bd40006dbd8600adf9800003f0060000300005e0f0036de2a0056de480076de7800b5df02016afb800001f6a70000180003d6a7800060000bb10006dbb600119f5240003e8080006e8c000fee9c001feeb2003f7ccb0000f9260001b960003ff0f500001b8a720024f88ec0003e1ea0001f18e00018000200648032a0132b8e001e9f00f8000180002df700006e07002b6e10003b6e3e80d56e7001146ef101d8ff80001bfc006bf70000fcc00037a800d6fa004ffb6000060000ba800037700257c80001f000006e1001adce009fbc0033fe00006f000be00008020ac000301f14246d = true := by decide +kernel

end SunProfile
end

-- SunFields20
section
namespace SunProfile

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem den_matrix20_0 : Denominators matrix20_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector20_0_4) (one sector20_0_5)) (join (one sector20_0_6) (one sector20_0_7)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem den_matrix20_1 : Denominators matrix20_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector20_1_4) (one sector20_1_5)) (join (one sector20_1_6) (one sector20_1_7)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem cert20 : Certified fields20 := (cons den_matrix20_0 (cons den_matrix20_1 nil))

end SunProfile
end

-- SunSupport20
section
namespace SunProfile

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
def p20 : Grid := ⟨965437304832000,41,0,1,41,0x3b00003b00004c00004c00006900009700009d0000ae0000b50000b50000df0000df0000df00010000010000015d0001440001140001000000fe0000df0000df0000d90000b50000950000a900009d00008700006900004c00004100003900002d00001f00001300000b000005000002000000000000000000000000⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem field20 : Field 20 p20 :=
  shared cert20 (by decide +kernel)

end SunProfile
end

-- SunConditional20
section
namespace SunCases

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_1 : SunSpacing.Pattern := ⟨20,8,2,1,2,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_1 : List SunGeo.Row := [
  ⟨⟨9932111872,39728447488/5,43/100⟩,11/8,79456894992/1475,1/183,0,17/1100,1,3952980604971/81125,2689119289619/275,25,33⟩,
  ⟨⟨127939068,1407329748/19,1/10⟩,651/40,315264920461888165040/829074826891059,50581873649/19903650678639,705112569018318848/19903650678639,1/10,1,4569139867325740878081/3750576597840505,575725811/5,20,26⟩,
  ⟨⟨6569010,4276425510/691,1/122⟩,1/120,48521870880/1647059,59/13725,8388608/13725,1/122,15,3266176314788594/69425183909,6569011,15,22⟩,
  ⟨⟨29705,29705/121,1/122⟩,0,2405915/8346,49/8346,237568/4173,1/122,5,44467/14762,29706,1,14⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_1 : SunAt20.test z20_1 SunProfile.p20 r20_1 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_1 (h : SunAt20.Table) : Sun20Criterion.Local 20 1 9932111872 8 :=
  SunAt20.lower (z := z20_1) (xs := r20_1) h rfl (by decide +kernel)
    SunProfile.field20 check20_1 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_2 : SunSpacing.Pattern := ⟨20,7,1,2,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_2 : List SunGeo.Row := [
  ⟨⟨19864223744,14898167808,41/100⟩,179/20,397284474920/3699,1/176,0,79/1200,1,1806713308741/92475,1391737176139/75,24,34⟩,
  ⟨⟨1068661942,191290487618/199,1/42⟩,1/40,42746477760/9001,1/225,0,1/42,17/2,822942401896192/37615179,1068661943,24,29⟩,
  ⟨⟨4867807,118727,1/42⟩,1/40,1737016840/78437,59/13725,8388608/13725,1/42,17/4,446984687/941244,4867808,8,22⟩,
  ⟨⟨22699,22699/41,1/42⟩,0,2062621/8346,49/8346,237568/4173,1/42,17/6,24421/1722,22700,3,14⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_2 : SunAt20.test z20_2 SunProfile.p20 r20_2 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_2 (h : SunAt20.Table) : Sun20Criterion.Local 20 2 19864223744 7 :=
  SunAt20.lower (z := z20_2) (xs := r20_2) h rfl (by decide +kernel)
    SunProfile.field20 check20_2 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_3 : SunSpacing.Pattern := ⟨20,7,1,2,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_3 : List SunGeo.Row := [
  ⟨⟨29796335616,22347251712,41/100⟩,179/20,595926712360/3699,1/176,0,79/1200,1,2710069921349/92475,695868588057/25,24,34⟩,
  ⟨⟨1602992913,286935731427/199,1/42⟩,1/40,64119716600/9001,1/225,0,1/42,17/2,411471194690740/12538393,1602992914,24,30⟩,
  ⟨⟨7301711,7301711/41,1/42⟩,1/40,17903131320/549059,59/13725,8388608/13725,1/42,17/4,209832558689/270137028,7301712,9,22⟩,
  ⟨⟨33422,33422/41,1/42⟩,0,4539728/14659,77/14659,983040/14659,1/42,17/6,17572/861,33423,4,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_3 : SunAt20.test z20_3 SunProfile.p20 r20_3 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_3 (h : SunAt20.Table) : Sun20Criterion.Local 20 3 29796335616 7 :=
  SunAt20.lower (z := z20_3) (xs := r20_3) h rfl (by decide +kernel)
    SunProfile.field20 check20_3 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_4 : SunSpacing.Pattern := ⟨20,7,1,2,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_4 : List SunGeo.Row := [
  ⟨⟨39728447488,119185342464/5,17/40⟩,179/20,794568949800/3359,1/159,0,43/480,1,1535752873233/83975,542541611023/15,24,35⟩,
  ⟨⟨2353665093,421306051647/199,1/42⟩,1/40,94146603800/9001,1/225,0,1/42,17/2,604160736126820/12538393,2353665094,25,31⟩,
  ⟨⟨10721060,10721060/41,1/42⟩,1/40,5342022062753200/117491936917,10310917/2937040650,639071420416/163168925,1/42,17/4,40350102094608677/28903016481582,10721061,10,23⟩,
  ⟨⟨46603,46603/41,1/42⟩,0,40545/107,77/14659,983040/14659,1/42,17/6,48325/1722,46604,4,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_4 : SunAt20.test z20_4 SunProfile.p20 r20_4 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_4 (h : SunAt20.Table) : Sun20Criterion.Local 20 4 39728447488 7 :=
  SunAt20.lower (z := z20_4) (xs := r20_4) h rfl (by decide +kernel)
    SunProfile.field20 check20_4 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_5 : SunSpacing.Pattern := ⟨20,6,1,3,3,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_5 : List SunGeo.Row := [
  ⟨⟨49660559360,32279363584,39/100⟩,45/8,397284474896/1317,1/159,0,141/1300,1,19801527298033/10975,2877829414977/65,30,35⟩,
  ⟨⟨1998488721,89931992445/53,1/42⟩,1/40,79939548920/9001,1/225,0,1/42,17/3,784268947281749/20036226,1998488722,25,30⟩,
  ⟨⟨9103214,9103214/41,1/42⟩,1/40,150860556106272640/3799819144981,322030981/94987427850,13999938732032/3166247595,1/42,17/5,31289126323378999748/16358221419143205,9103215,10,23⟩,
  ⟨⟨40694,40694/41,1/42⟩,0,5099672/14659,77/14659,983040/14659,1/42,17/7,21208/861,40695,4,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_5 : SunAt20.test z20_5 SunProfile.p20 r20_5 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_5 (h : SunAt20.Table) : Sun20Criterion.Local 20 5 49660559360 6 :=
  SunAt20.lower (z := z20_5) (xs := r20_5) h rfl (by decide +kernel)
    SunProfile.field20 check20_5 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_6 : SunSpacing.Pattern := ⟨20,6,1,3,3,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_6 : List SunGeo.Row := [
  ⟨⟨59592671232,193676181504/5,39/100⟩,45/8,476741369872/1317,1/159,0,141/1300,1,118809163777973/54875,17266976489797/325,31,35⟩,
  ⟨⟨2398186465,107918390925/53,1/42⟩,1/40,95927458680/9001,1/225,0,1/42,17/3,313707577552471/6678742,2398186466,25,31⟩,
  ⟨⟨10923857,10923857/41,1/42⟩,1/40,120349003507645160/2604566687603,229289603/65108434950,13999938732032/3617135275,1/42,17/5,7743511044829196477/3203617025751690,10923858,11,23⟩,
  ⟨⟨47362,47362/41,1/42⟩,0,5613108/14659,77/14659,983040/14659,1/42,17/7,3506/123,47363,4,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_6 : SunAt20.test z20_6 SunProfile.p20 r20_6 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_6 (h : SunAt20.Table) : Sun20Criterion.Local 20 6 59592671232 6 :=
  SunAt20.lower (z := z20_6) (xs := r20_6) h rfl (by decide +kernel)
    SunProfile.field20 check20_6 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_7 : SunSpacing.Pattern := ⟨20,6,1,3,3,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_7 : List SunGeo.Row := [
  ⟨⟨69524783104,225955545088/5,39/100⟩,45/8,185399421616/439,1/159,0,141/1300,1,138610691065781/54875,20144805904709/325,31,35⟩,
  ⟨⟨2797884210,125904789450/53,1/42⟩,1/40,111915368480/9001,1/225,0,1/42,17/3,548988259212754/10018113,2797884211,25,31⟩,
  ⟨⟨12744500,12744500/41,1/42⟩,1/40,350423903525002000/6618447605431,595127431/165446311950,97999571124224/27574385325,1/42,17/5,16534327857618694471/5698483388276091,12744501,11,23⟩,
  ⟨⟨54270,54270/41,1/42⟩,0,6145024/14659,77/14659,983040/14659,1/42,17/7,9332/287,54271,5,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_7 : SunAt20.test z20_7 SunProfile.p20 r20_7 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_7 (h : SunAt20.Table) : Sun20Criterion.Local 20 7 69524783104 6 :=
  SunAt20.lower (z := z20_7) (xs := r20_7) h rfl (by decide +kernel)
    SunProfile.field20 check20_7 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_8 : SunSpacing.Pattern := ⟨20,6,1,3,3,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_8 : List SunGeo.Row := [
  ⟨⟨79456894976,258234908672/5,39/100⟩,45/8,635655159824/1269,1/153,0,141/1300,1,49069598719991/17625,23022635319621/325,31,36⟩,
  ⟨⟨3318530680,149333880600/53,1/42⟩,1/40,132741227280/9001,1/225,0,1/42,17/3,217049055549013/3339371,3318530681,25,31⟩,
  ⟨⟨15116071,15116071/41,1/42⟩,1/40,5945219793606920/96070698037,8784037/2401547850,3962587578368/1200773925,1/42,17/5,70996964036417983/20174846587770,15116072,11,23⟩,
  ⟨⟨63430,63430/41,1/42⟩,0,6850344/14659,77/14659,983040/14659,1/42,17/7,32576/861,63431,5,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_8 : SunAt20.test z20_8 SunProfile.p20 r20_8 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_8 (h : SunAt20.Table) : Sun20Criterion.Local 20 8 79456894976 6 :=
  SunAt20.lower (z := z20_8) (xs := r20_8) h rfl (by decide +kernel)
    SunProfile.field20 check20_8 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_9 : SunSpacing.Pattern := ⟨20,6,1,3,3,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_9 : List SunGeo.Row := [
  ⟨⟨89389006848,290514272256/5,39/100⟩,45/8,715112054800/1269,1/153,0,141/1300,1,55203298557943/17625,25900464734533/325,31,36⟩,
  ⟨⟨3733347015,168000615675/53,1/42⟩,1/40,149333880680/9001,1/225,0,1/42,17/3,1465081122454463/20036226,3733347016,26,31⟩,
  ⟨⟨17005580,17005580/41,1/42⟩,1/40,80165866000/1161107,107/29025,92274688/29025,1/42,17/5,4006709798447/999713127,17005581,11,24⟩,
  ⟨⟨70768,70768/41,1/42⟩,0,25852874/51039,269/51039,3407872/51039,1/42,17/7,36245/861,70769,5,16⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_9 : SunAt20.test z20_9 SunProfile.p20 r20_9 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_9 (h : SunAt20.Table) : Sun20Criterion.Local 20 9 89389006848 6 :=
  SunAt20.lower (z := z20_9) (xs := r20_9) h rfl (by decide +kernel)
    SunProfile.field20 check20_9 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_11 : SunSpacing.Pattern := ⟨20,6,1,3,3,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_11 : List SunGeo.Row := [
  ⟨⟨109253230592,355072999424/5,39/100⟩,45/8,874025844752/1269,1/153,0,141/1300,1,67470698233847/17625,31656123564357/325,31,36⟩,
  ⟨⟨4562979685,205334085825/53,1/42⟩,1/40,182519187480/7321,1/183,0,1/42,17/3,481897810949851/5432182,4562979686,26,32⟩,
  ⟨⟨25554182,25554182/41,1/42⟩,1/40,116753882560/1161107,107/29025,92274688/29025,1/42,17/5,31459683088552/4998565635,25554183,12,24⟩,
  ⟨⟨103067,103067/41,1/42⟩,0,34541305/51039,269/51039,3407872/51039,1/42,17/7,104789/1722,103068,5,16⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_11 : SunAt20.test z20_11 SunProfile.p20 r20_11 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_11 (h : SunAt20.Table) : Sun20Criterion.Local 20 11 109253230592 6 :=
  SunAt20.lower (z := z20_11) (xs := r20_11) h rfl (by decide +kernel)
    SunProfile.field20 check20_11 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_12 : SunSpacing.Pattern := ⟨20,6,1,3,3,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_12 : List SunGeo.Row := [
  ⟨⟨119185342464,387352363008/5,39/100⟩,45/8,953482739728/1269,1/153,0,141/1300,1,73604398071799/17625,34533952979269/325,31,36⟩,
  ⟨⟨4977796021,224000820945/53,1/42⟩,1/40,199111840920/7321,1/183,0,1/42,17/3,525706702466923/5432182,4977796022,26,32⟩,
  ⟨⟨27877289,27877289/41,1/42⟩,1/40,126696780520/1161107,107/29025,92274688/29025,1/42,17/5,69129535302323/9997131270,27877290,12,24⟩,
  ⟨⟨111845,111845/41,1/42⟩,0,36902587/51039,269/51039,3407872/51039,1/42,17/7,113567/1722,111846,6,16⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_12 : SunAt20.test z20_12 SunProfile.p20 r20_12 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_12 (h : SunAt20.Table) : Sun20Criterion.Local 20 12 119185342464 6 :=
  SunAt20.lower (z := z20_12) (xs := r20_12) h rfl (by decide +kernel)
    SunProfile.field20 check20_12 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_21 : SunSpacing.Pattern := ⟨20,6,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_21 : List SunGeo.Row := [
  ⟨⟨208574349312,677866635264/5,39/100⟩,173/154,32120449794356/16651,1/107,0,141/1300,1,26095140957264237/2081375,60434417713477/325,33,37⟩,
  ⟨⟨4096079047,708621675131/327,3/20⟩,171/10,13653596830/807,1/225,0,3/20,1,20959636987079/586420,69633343819/20,25,31⟩,
  ⟨⟨306233088,52365858048/181,1/32⟩,1/30,9186992700/7741,1/258,0,1/32,15,11836206910195/1401121,306233089,23,28⟩,
  ⟨⟨1226356,1226356/31,1/32⟩,1/30,1845652689006420/289112396927,35486177/9635897025,9001499623424/9635897025,1/32,5,12423402723624539/71699874437896,1226357,7,20⟩,
  ⟨⟨6596,6596/31,1/32⟩,0,1578334/15477,197/15477,139264/15477,1/32,3,1897/248,6597,2,12⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_21 : SunAt20.test z20_21 SunProfile.p20 r20_21 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_21 (h : SunAt20.Table) : Sun20Criterion.Local 20 21 208574349312 6 :=
  SunAt20.lower (z := z20_21) (xs := r20_21) h rfl (by decide +kernel)
    SunProfile.field20 check20_21 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_32 : SunSpacing.Pattern := ⟨20,6,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_32 : List SunGeo.Row := [
  ⟨⟨317827579904,1032939634688/5,39/100⟩,449/352,111875308126912/27905,1/78,0,141/1300,1,12063960229104999/697625,92090541277509/325,34,38⟩,
  ⟨⟨9123092331,1365422818873/267,9/50⟩,673/40,364923693320/7993,1/183,0,9/50,1,5419180735839467/35568850,374046785621/50,27,32⟩,
  ⟨⟨813807685,547692572005/713,1/42⟩,1/40,32552307480/9001,1/225,0,1/42,15,4564226835237421/269543946,813807686,24,29⟩,
  ⟨⟨3706934,3706934/41,1/42⟩,1/40,1991677352792000/116497333629,4151143/970707335,1813934768128/2912122005,1/42,5,79523456159872/4776390678789,3706935,4,21⟩,
  ⟨⟨17523,17523/41,1/42⟩,0,602999/2782,49/8346,237568/4173,1/42,3,6415/574,17524,3,14⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_32 : SunAt20.test z20_32 SunProfile.p20 r20_32 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_32 (h : SunAt20.Table) : Sun20Criterion.Local 20 32 317827579904 6 :=
  SunAt20.lower (z := z20_32) (xs := r20_32) h rfl (by decide +kernel)
    SunProfile.field20 check20_32 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_33 : SunSpacing.Pattern := ⟨20,6,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_33 : List SunGeo.Row := [
  ⟨⟨327759691776,1065218998272/5,39/100⟩,449/352,115371411505856/27905,1/78,0,141/1300,1,12440958986243431/697625,94968370692421/325,34,38⟩,
  ⟨⟨9408188966,4224276845734/801,9/50⟩,673/40,376327558720/7993,1/183,0,9/50,1,2794265066352956/17784425,192867873828/25,27,32⟩,
  ⟨⟨839239176,564807965448/713,1/42⟩,1/40,33569567120/9001,1/225,0,1/42,15,784476486695929/44923991,839239177,24,29⟩,
  ⟨⟨3822775,3822775/41,1/42⟩,1/40,3986158592802680/226382972467,24233467/5658968475,3507412271104/5658968475,1/42,5,7780361950347229/389831478588174,3822776,4,21⟩,
  ⟨⟨18048,18048/41,1/42⟩,0,305787/1391,49/8346,237568/4173,1/42,3,3295/287,18049,3,14⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_33 : SunAt20.test z20_33 SunProfile.p20 r20_33 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_33 (h : SunAt20.Table) : Sun20Criterion.Local 20 33 327759691776 6 :=
  SunAt20.lower (z := z20_33) (xs := r20_33) h rfl (by decide +kernel)
    SunProfile.field20 check20_33 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_64 : SunSpacing.Pattern := ⟨20,6,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_64 : List SunGeo.Row := [
  ⟨⟨635655159808,2065879269376/5,39/100⟩,449/352,44750123250624/5581,1/78,0,141/1300,1,24127920457534823/697625,184181082554693/325,35,39⟩,
  ⟨⟨18246184662,2730845637746/267,9/50⟩,673/40,729847386560/7993,1/183,0,9/50,1,5419180721049892/17784425,374046785596/25,28,33⟩,
  ⟨⟨1627615371,1095385144683/713,1/42⟩,1/40,65104614920/9001,1/225,0,1/42,15,3042817802479253/89847982,1627615372,25,30⟩,
  ⟨⟨7413868,7413868/41,1/42⟩,1/40,2595403120/78437,59/13725,8388608/13725,1/42,5,1642579375/9647751,7413869,7,22⟩,
  ⟨⟨33916,33916/41,1/42⟩,0,4577766/14659,77/14659,983040/14659,1/42,3,17819/861,33917,4,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_64 : SunAt20.test z20_64 SunProfile.p20 r20_64 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_64 (h : SunAt20.Table) : Sun20Criterion.Local 20 64 635655159808 6 :=
  SunAt20.lower (z := z20_64) (xs := r20_64) h rfl (by decide +kernel)
    SunProfile.field20 check20_64 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z20_288 : SunSpacing.Pattern := ⟨20,5,2,2,3,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r20_288 : List SunGeo.Row := [
  ⟨⟨2860448219136,37185826848768/25,19/50⟩,31/38,108697032327244/2349,1/61,0,111/700,1,2036000536969915513/10276875,421201000267951/175,37,41⟩,
  ⟨⟨84023383193,2604724878983/69,3/25⟩,79/10,840233831950/1609,1/153,0,3/25,1,374240149575947/925175,1848514430271/25,28,36⟩,
  ⟨⟨4647657616,367164951664/89,1/42⟩,1/40,185906304720/7321,1/183,0,1/42,15/2,182694111226958/1954707,4647657617,26,32⟩,
  ⟨⟨26028406,26028406/41,1/42⟩,1/40,118783561280/1161107,107/29025,92274688/29025,1/42,15/4,5523821328778/999713127,26028407,12,24⟩,
  ⟨⟨104859,104859/41,1/42⟩,0,11674451/17013,269/51039,3407872/51039,1/42,5/2,35527/574,104860,5,16⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check20_288 : SunAt20.test z20_288 SunProfile.p20 r20_288 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route20_288 (h : SunAt20.Table) : Sun20Criterion.Local 20 288 2860448219136 5 :=
  SunAt20.lower (z := z20_288) (xs := r20_288) h rfl (by decide +kernel)
    SunProfile.field20 check20_288 (by decide +kernel)

end SunCases
end

-- SunCheck20Part01
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_240 : batch plan20 240 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_244 : batch plan20 244 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_248 : batch plan20 248 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_252 : batch plan20 252 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_256 : batch plan20 256 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_260 : batch plan20 260 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_264 : batch plan20 264 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_268 : batch plan20 268 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_272 : batch plan20 272 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_276 : batch plan20 276 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_1 : RangeOK plan20 240 280 :=
  (stitch (stitch (stitch (ofBatch line20_240) (ofBatch line20_244)) (stitch (ofBatch line20_248) (stitch (ofBatch line20_252) (ofBatch line20_256)))) (stitch (stitch (ofBatch line20_260) (ofBatch line20_264)) (stitch (ofBatch line20_268) (stitch (ofBatch line20_272) (ofBatch line20_276)))))

end SunPack
end

-- SunCheck20Part02
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_280 : batch plan20 280 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_284 : batch plan20 284 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_288 : batch plan20 288 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_292 : batch plan20 292 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_296 : batch plan20 296 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_300 : batch plan20 300 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_304 : batch plan20 304 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_308 : batch plan20 308 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_312 : batch plan20 312 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_316 : batch plan20 316 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_2 : RangeOK plan20 280 320 :=
  (stitch (stitch (stitch (ofBatch line20_280) (ofBatch line20_284)) (stitch (ofBatch line20_288) (stitch (ofBatch line20_292) (ofBatch line20_296)))) (stitch (stitch (ofBatch line20_300) (ofBatch line20_304)) (stitch (ofBatch line20_308) (stitch (ofBatch line20_312) (ofBatch line20_316)))))

end SunPack
end

-- SunCheck20Part03
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_320 : batch plan20 320 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_324 : batch plan20 324 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_328 : batch plan20 328 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_332 : batch plan20 332 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_336 : batch plan20 336 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_340 : batch plan20 340 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_344 : batch plan20 344 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_348 : batch plan20 348 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_352 : batch plan20 352 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_356 : batch plan20 356 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_3 : RangeOK plan20 320 360 :=
  (stitch (stitch (stitch (ofBatch line20_320) (ofBatch line20_324)) (stitch (ofBatch line20_328) (stitch (ofBatch line20_332) (ofBatch line20_336)))) (stitch (stitch (ofBatch line20_340) (ofBatch line20_344)) (stitch (ofBatch line20_348) (stitch (ofBatch line20_352) (ofBatch line20_356)))))

end SunPack
end

-- SunCheck20Part04
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_360 : batch plan20 360 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_364 : batch plan20 364 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_368 : batch plan20 368 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_372 : batch plan20 372 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_376 : batch plan20 376 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_380 : batch plan20 380 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_384 : batch plan20 384 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_388 : batch plan20 388 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_392 : batch plan20 392 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_396 : batch plan20 396 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_4 : RangeOK plan20 360 400 :=
  (stitch (stitch (stitch (ofBatch line20_360) (ofBatch line20_364)) (stitch (ofBatch line20_368) (stitch (ofBatch line20_372) (ofBatch line20_376)))) (stitch (stitch (ofBatch line20_380) (ofBatch line20_384)) (stitch (ofBatch line20_388) (stitch (ofBatch line20_392) (ofBatch line20_396)))))

end SunPack
end

-- SunCheck20Part05
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_400 : batch plan20 400 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_404 : batch plan20 404 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_408 : batch plan20 408 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_412 : batch plan20 412 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_416 : batch plan20 416 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_420 : batch plan20 420 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_424 : batch plan20 424 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_428 : batch plan20 428 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_432 : batch plan20 432 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_436 : batch plan20 436 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_5 : RangeOK plan20 400 440 :=
  (stitch (stitch (stitch (ofBatch line20_400) (ofBatch line20_404)) (stitch (ofBatch line20_408) (stitch (ofBatch line20_412) (ofBatch line20_416)))) (stitch (stitch (ofBatch line20_420) (ofBatch line20_424)) (stitch (ofBatch line20_428) (stitch (ofBatch line20_432) (ofBatch line20_436)))))

end SunPack
end

-- SunCheck20Part06
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_440 : batch plan20 440 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_444 : batch plan20 444 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_448 : batch plan20 448 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_452 : batch plan20 452 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_456 : batch plan20 456 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_460 : batch plan20 460 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_464 : batch plan20 464 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_468 : batch plan20 468 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_472 : batch plan20 472 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_476 : batch plan20 476 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_6 : RangeOK plan20 440 480 :=
  (stitch (stitch (stitch (ofBatch line20_440) (ofBatch line20_444)) (stitch (ofBatch line20_448) (stitch (ofBatch line20_452) (ofBatch line20_456)))) (stitch (stitch (ofBatch line20_460) (ofBatch line20_464)) (stitch (ofBatch line20_468) (stitch (ofBatch line20_472) (ofBatch line20_476)))))

end SunPack
end

-- SunCheck20Part07
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_480 : batch plan20 480 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_484 : batch plan20 484 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_488 : batch plan20 488 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_492 : batch plan20 492 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_496 : batch plan20 496 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_500 : batch plan20 500 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_504 : batch plan20 504 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_508 : batch plan20 508 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_512 : batch plan20 512 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_516 : batch plan20 516 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_7 : RangeOK plan20 480 520 :=
  (stitch (stitch (stitch (ofBatch line20_480) (ofBatch line20_484)) (stitch (ofBatch line20_488) (stitch (ofBatch line20_492) (ofBatch line20_496)))) (stitch (stitch (ofBatch line20_500) (ofBatch line20_504)) (stitch (ofBatch line20_508) (stitch (ofBatch line20_512) (ofBatch line20_516)))))

end SunPack
end

-- SunCheck20Part08
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_520 : batch plan20 520 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_524 : batch plan20 524 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_528 : batch plan20 528 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_532 : batch plan20 532 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_536 : batch plan20 536 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_540 : batch plan20 540 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_544 : batch plan20 544 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_548 : batch plan20 548 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_552 : batch plan20 552 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_556 : batch plan20 556 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_8 : RangeOK plan20 520 560 :=
  (stitch (stitch (stitch (ofBatch line20_520) (ofBatch line20_524)) (stitch (ofBatch line20_528) (stitch (ofBatch line20_532) (ofBatch line20_536)))) (stitch (stitch (ofBatch line20_540) (ofBatch line20_544)) (stitch (ofBatch line20_548) (stitch (ofBatch line20_552) (ofBatch line20_556)))))

end SunPack
end

-- SunCheck20Part09
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_560 : batch plan20 560 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_564 : batch plan20 564 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_568 : batch plan20 568 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_572 : batch plan20 572 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_576 : batch plan20 576 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_580 : batch plan20 580 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_584 : batch plan20 584 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_588 : batch plan20 588 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_592 : batch plan20 592 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_596 : batch plan20 596 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_9 : RangeOK plan20 560 600 :=
  (stitch (stitch (stitch (ofBatch line20_560) (ofBatch line20_564)) (stitch (ofBatch line20_568) (stitch (ofBatch line20_572) (ofBatch line20_576)))) (stitch (stitch (ofBatch line20_580) (ofBatch line20_584)) (stitch (ofBatch line20_588) (stitch (ofBatch line20_592) (ofBatch line20_596)))))

end SunPack
end

-- SunCheck20Part10
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_600 : batch plan20 600 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_604 : batch plan20 604 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_608 : batch plan20 608 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_612 : batch plan20 612 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_616 : batch plan20 616 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_620 : batch plan20 620 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_624 : batch plan20 624 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_628 : batch plan20 628 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_632 : batch plan20 632 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_636 : batch plan20 636 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_10 : RangeOK plan20 600 640 :=
  (stitch (stitch (stitch (ofBatch line20_600) (ofBatch line20_604)) (stitch (ofBatch line20_608) (stitch (ofBatch line20_612) (ofBatch line20_616)))) (stitch (stitch (ofBatch line20_620) (ofBatch line20_624)) (stitch (ofBatch line20_628) (stitch (ofBatch line20_632) (ofBatch line20_636)))))

end SunPack
end

-- SunCheck20Part11
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_640 : batch plan20 640 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_644 : batch plan20 644 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_648 : batch plan20 648 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_652 : batch plan20 652 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_656 : batch plan20 656 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_660 : batch plan20 660 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_664 : batch plan20 664 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_668 : batch plan20 668 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_672 : batch plan20 672 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_676 : batch plan20 676 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_11 : RangeOK plan20 640 680 :=
  (stitch (stitch (stitch (ofBatch line20_640) (ofBatch line20_644)) (stitch (ofBatch line20_648) (stitch (ofBatch line20_652) (ofBatch line20_656)))) (stitch (stitch (ofBatch line20_660) (ofBatch line20_664)) (stitch (ofBatch line20_668) (stitch (ofBatch line20_672) (ofBatch line20_676)))))

end SunPack
end

-- SunCheck20Part12
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_680 : batch plan20 680 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_684 : batch plan20 684 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_688 : batch plan20 688 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_692 : batch plan20 692 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_696 : batch plan20 696 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_700 : batch plan20 700 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_704 : batch plan20 704 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_708 : batch plan20 708 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_712 : batch plan20 712 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_716 : batch plan20 716 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_12 : RangeOK plan20 680 720 :=
  (stitch (stitch (stitch (ofBatch line20_680) (ofBatch line20_684)) (stitch (ofBatch line20_688) (stitch (ofBatch line20_692) (ofBatch line20_696)))) (stitch (stitch (ofBatch line20_700) (ofBatch line20_704)) (stitch (ofBatch line20_708) (stitch (ofBatch line20_712) (ofBatch line20_716)))))

end SunPack
end

-- SunCheck20Part13
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_720 : batch plan20 720 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_724 : batch plan20 724 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_728 : batch plan20 728 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_732 : batch plan20 732 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_736 : batch plan20 736 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_740 : batch plan20 740 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_744 : batch plan20 744 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_748 : batch plan20 748 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_752 : batch plan20 752 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_756 : batch plan20 756 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_13 : RangeOK plan20 720 760 :=
  (stitch (stitch (stitch (ofBatch line20_720) (ofBatch line20_724)) (stitch (ofBatch line20_728) (stitch (ofBatch line20_732) (ofBatch line20_736)))) (stitch (stitch (ofBatch line20_740) (ofBatch line20_744)) (stitch (ofBatch line20_748) (stitch (ofBatch line20_752) (ofBatch line20_756)))))

end SunPack
end

-- SunCheck20Part14
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_760 : batch plan20 760 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_764 : batch plan20 764 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_768 : batch plan20 768 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_772 : batch plan20 772 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_776 : batch plan20 776 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_780 : batch plan20 780 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_784 : batch plan20 784 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_788 : batch plan20 788 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_792 : batch plan20 792 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_796 : batch plan20 796 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_14 : RangeOK plan20 760 800 :=
  (stitch (stitch (stitch (ofBatch line20_760) (ofBatch line20_764)) (stitch (ofBatch line20_768) (stitch (ofBatch line20_772) (ofBatch line20_776)))) (stitch (stitch (ofBatch line20_780) (ofBatch line20_784)) (stitch (ofBatch line20_788) (stitch (ofBatch line20_792) (ofBatch line20_796)))))

end SunPack
end

-- SunCheck20Part15
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_800 : batch plan20 800 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_804 : batch plan20 804 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_808 : batch plan20 808 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_812 : batch plan20 812 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_816 : batch plan20 816 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_820 : batch plan20 820 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_824 : batch plan20 824 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_828 : batch plan20 828 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_832 : batch plan20 832 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_836 : batch plan20 836 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_15 : RangeOK plan20 800 840 :=
  (stitch (stitch (stitch (ofBatch line20_800) (ofBatch line20_804)) (stitch (ofBatch line20_808) (stitch (ofBatch line20_812) (ofBatch line20_816)))) (stitch (stitch (ofBatch line20_820) (ofBatch line20_824)) (stitch (ofBatch line20_828) (stitch (ofBatch line20_832) (ofBatch line20_836)))))

end SunPack
end

-- SunCheck20Part16
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_840 : batch plan20 840 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_844 : batch plan20 844 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_848 : batch plan20 848 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_852 : batch plan20 852 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_856 : batch plan20 856 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_860 : batch plan20 860 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_864 : batch plan20 864 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_868 : batch plan20 868 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_872 : batch plan20 872 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_876 : batch plan20 876 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_16 : RangeOK plan20 840 880 :=
  (stitch (stitch (stitch (ofBatch line20_840) (ofBatch line20_844)) (stitch (ofBatch line20_848) (stitch (ofBatch line20_852) (ofBatch line20_856)))) (stitch (stitch (ofBatch line20_860) (ofBatch line20_864)) (stitch (ofBatch line20_868) (stitch (ofBatch line20_872) (ofBatch line20_876)))))

end SunPack
end

-- SunCheck20Part17
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_880 : batch plan20 880 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_884 : batch plan20 884 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_888 : batch plan20 888 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_892 : batch plan20 892 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_896 : batch plan20 896 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_900 : batch plan20 900 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_904 : batch plan20 904 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_908 : batch plan20 908 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_912 : batch plan20 912 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_916 : batch plan20 916 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_17 : RangeOK plan20 880 920 :=
  (stitch (stitch (stitch (ofBatch line20_880) (ofBatch line20_884)) (stitch (ofBatch line20_888) (stitch (ofBatch line20_892) (ofBatch line20_896)))) (stitch (stitch (ofBatch line20_900) (ofBatch line20_904)) (stitch (ofBatch line20_908) (stitch (ofBatch line20_912) (ofBatch line20_916)))))

end SunPack
end

-- SunCheck20Part18
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_920 : batch plan20 920 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_924 : batch plan20 924 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_928 : batch plan20 928 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_932 : batch plan20 932 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_936 : batch plan20 936 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_940 : batch plan20 940 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_944 : batch plan20 944 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_948 : batch plan20 948 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_952 : batch plan20 952 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_956 : batch plan20 956 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_18 : RangeOK plan20 920 960 :=
  (stitch (stitch (stitch (ofBatch line20_920) (ofBatch line20_924)) (stitch (ofBatch line20_928) (stitch (ofBatch line20_932) (ofBatch line20_936)))) (stitch (stitch (ofBatch line20_940) (ofBatch line20_944)) (stitch (ofBatch line20_948) (stitch (ofBatch line20_952) (ofBatch line20_956)))))

end SunPack
end

-- SunCheck20Part19
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_960 : batch plan20 960 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_964 : batch plan20 964 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_968 : batch plan20 968 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_972 : batch plan20 972 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_976 : batch plan20 976 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_980 : batch plan20 980 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_984 : batch plan20 984 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_988 : batch plan20 988 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_992 : batch plan20 992 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_996 : batch plan20 996 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_19 : RangeOK plan20 960 1000 :=
  (stitch (stitch (stitch (ofBatch line20_960) (ofBatch line20_964)) (stitch (ofBatch line20_968) (stitch (ofBatch line20_972) (ofBatch line20_976)))) (stitch (stitch (ofBatch line20_980) (ofBatch line20_984)) (stitch (ofBatch line20_988) (stitch (ofBatch line20_992) (ofBatch line20_996)))))

end SunPack
end

-- SunCheck20Part20
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1000 : batch plan20 1000 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1004 : batch plan20 1004 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1008 : batch plan20 1008 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1012 : batch plan20 1012 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1016 : batch plan20 1016 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1020 : batch plan20 1020 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1024 : batch plan20 1024 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1028 : batch plan20 1028 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1032 : batch plan20 1032 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1036 : batch plan20 1036 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_20 : RangeOK plan20 1000 1040 :=
  (stitch (stitch (stitch (ofBatch line20_1000) (ofBatch line20_1004)) (stitch (ofBatch line20_1008) (stitch (ofBatch line20_1012) (ofBatch line20_1016)))) (stitch (stitch (ofBatch line20_1020) (ofBatch line20_1024)) (stitch (ofBatch line20_1028) (stitch (ofBatch line20_1032) (ofBatch line20_1036)))))

end SunPack
end

-- SunCheck20Part21
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1040 : batch plan20 1040 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1044 : batch plan20 1044 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1048 : batch plan20 1048 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1052 : batch plan20 1052 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1056 : batch plan20 1056 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1060 : batch plan20 1060 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1064 : batch plan20 1064 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1068 : batch plan20 1068 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1072 : batch plan20 1072 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1076 : batch plan20 1076 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_21 : RangeOK plan20 1040 1080 :=
  (stitch (stitch (stitch (ofBatch line20_1040) (ofBatch line20_1044)) (stitch (ofBatch line20_1048) (stitch (ofBatch line20_1052) (ofBatch line20_1056)))) (stitch (stitch (ofBatch line20_1060) (ofBatch line20_1064)) (stitch (ofBatch line20_1068) (stitch (ofBatch line20_1072) (ofBatch line20_1076)))))

end SunPack
end

-- SunCheck20Part22
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1080 : batch plan20 1080 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1084 : batch plan20 1084 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1088 : batch plan20 1088 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1092 : batch plan20 1092 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1096 : batch plan20 1096 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1100 : batch plan20 1100 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1104 : batch plan20 1104 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1108 : batch plan20 1108 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1112 : batch plan20 1112 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1116 : batch plan20 1116 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_22 : RangeOK plan20 1080 1120 :=
  (stitch (stitch (stitch (ofBatch line20_1080) (ofBatch line20_1084)) (stitch (ofBatch line20_1088) (stitch (ofBatch line20_1092) (ofBatch line20_1096)))) (stitch (stitch (ofBatch line20_1100) (ofBatch line20_1104)) (stitch (ofBatch line20_1108) (stitch (ofBatch line20_1112) (ofBatch line20_1116)))))

end SunPack
end

-- SunCheck20Part23
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1120 : batch plan20 1120 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1124 : batch plan20 1124 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1128 : batch plan20 1128 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1132 : batch plan20 1132 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1136 : batch plan20 1136 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1140 : batch plan20 1140 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1144 : batch plan20 1144 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1148 : batch plan20 1148 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1152 : batch plan20 1152 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1156 : batch plan20 1156 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_23 : RangeOK plan20 1120 1160 :=
  (stitch (stitch (stitch (ofBatch line20_1120) (ofBatch line20_1124)) (stitch (ofBatch line20_1128) (stitch (ofBatch line20_1132) (ofBatch line20_1136)))) (stitch (stitch (ofBatch line20_1140) (ofBatch line20_1144)) (stitch (ofBatch line20_1148) (stitch (ofBatch line20_1152) (ofBatch line20_1156)))))

end SunPack
end

-- SunCheck20Part24
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1160 : batch plan20 1160 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1164 : batch plan20 1164 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1168 : batch plan20 1168 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1172 : batch plan20 1172 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1176 : batch plan20 1176 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1180 : batch plan20 1180 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1184 : batch plan20 1184 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1188 : batch plan20 1188 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1192 : batch plan20 1192 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1196 : batch plan20 1196 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_24 : RangeOK plan20 1160 1200 :=
  (stitch (stitch (stitch (ofBatch line20_1160) (ofBatch line20_1164)) (stitch (ofBatch line20_1168) (stitch (ofBatch line20_1172) (ofBatch line20_1176)))) (stitch (stitch (ofBatch line20_1180) (ofBatch line20_1184)) (stitch (ofBatch line20_1188) (stitch (ofBatch line20_1192) (ofBatch line20_1196)))))

end SunPack
end

-- SunCheck20Part25
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1200 : batch plan20 1200 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1204 : batch plan20 1204 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1208 : batch plan20 1208 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1212 : batch plan20 1212 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1216 : batch plan20 1216 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1220 : batch plan20 1220 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1224 : batch plan20 1224 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1228 : batch plan20 1228 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1232 : batch plan20 1232 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1236 : batch plan20 1236 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_25 : RangeOK plan20 1200 1240 :=
  (stitch (stitch (stitch (ofBatch line20_1200) (ofBatch line20_1204)) (stitch (ofBatch line20_1208) (stitch (ofBatch line20_1212) (ofBatch line20_1216)))) (stitch (stitch (ofBatch line20_1220) (ofBatch line20_1224)) (stitch (ofBatch line20_1228) (stitch (ofBatch line20_1232) (ofBatch line20_1236)))))

end SunPack
end

-- SunCheck20Part26
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1240 : batch plan20 1240 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1244 : batch plan20 1244 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1248 : batch plan20 1248 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1252 : batch plan20 1252 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1256 : batch plan20 1256 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1260 : batch plan20 1260 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1264 : batch plan20 1264 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1268 : batch plan20 1268 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1272 : batch plan20 1272 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1276 : batch plan20 1276 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_26 : RangeOK plan20 1240 1280 :=
  (stitch (stitch (stitch (ofBatch line20_1240) (ofBatch line20_1244)) (stitch (ofBatch line20_1248) (stitch (ofBatch line20_1252) (ofBatch line20_1256)))) (stitch (stitch (ofBatch line20_1260) (ofBatch line20_1264)) (stitch (ofBatch line20_1268) (stitch (ofBatch line20_1272) (ofBatch line20_1276)))))

end SunPack
end

-- SunCheck20Part27
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1280 : batch plan20 1280 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1284 : batch plan20 1284 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1288 : batch plan20 1288 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1292 : batch plan20 1292 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1296 : batch plan20 1296 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1300 : batch plan20 1300 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1304 : batch plan20 1304 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1308 : batch plan20 1308 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1312 : batch plan20 1312 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1316 : batch plan20 1316 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_27 : RangeOK plan20 1280 1320 :=
  (stitch (stitch (stitch (ofBatch line20_1280) (ofBatch line20_1284)) (stitch (ofBatch line20_1288) (stitch (ofBatch line20_1292) (ofBatch line20_1296)))) (stitch (stitch (ofBatch line20_1300) (ofBatch line20_1304)) (stitch (ofBatch line20_1308) (stitch (ofBatch line20_1312) (ofBatch line20_1316)))))

end SunPack
end

-- SunCheck20Part28
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1320 : batch plan20 1320 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1324 : batch plan20 1324 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1328 : batch plan20 1328 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1332 : batch plan20 1332 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1336 : batch plan20 1336 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1340 : batch plan20 1340 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1344 : batch plan20 1344 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1348 : batch plan20 1348 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1352 : batch plan20 1352 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1356 : batch plan20 1356 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_28 : RangeOK plan20 1320 1360 :=
  (stitch (stitch (stitch (ofBatch line20_1320) (ofBatch line20_1324)) (stitch (ofBatch line20_1328) (stitch (ofBatch line20_1332) (ofBatch line20_1336)))) (stitch (stitch (ofBatch line20_1340) (ofBatch line20_1344)) (stitch (ofBatch line20_1348) (stitch (ofBatch line20_1352) (ofBatch line20_1356)))))

end SunPack
end

-- SunCheck20Part29
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1360 : batch plan20 1360 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1364 : batch plan20 1364 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1368 : batch plan20 1368 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1372 : batch plan20 1372 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1376 : batch plan20 1376 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1380 : batch plan20 1380 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1384 : batch plan20 1384 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1388 : batch plan20 1388 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1392 : batch plan20 1392 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1396 : batch plan20 1396 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_29 : RangeOK plan20 1360 1400 :=
  (stitch (stitch (stitch (ofBatch line20_1360) (ofBatch line20_1364)) (stitch (ofBatch line20_1368) (stitch (ofBatch line20_1372) (ofBatch line20_1376)))) (stitch (stitch (ofBatch line20_1380) (ofBatch line20_1384)) (stitch (ofBatch line20_1388) (stitch (ofBatch line20_1392) (ofBatch line20_1396)))))

end SunPack
end

-- SunCheck20Part30
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1400 : batch plan20 1400 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1404 : batch plan20 1404 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1408 : batch plan20 1408 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1412 : batch plan20 1412 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1416 : batch plan20 1416 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1420 : batch plan20 1420 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1424 : batch plan20 1424 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1428 : batch plan20 1428 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1432 : batch plan20 1432 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1436 : batch plan20 1436 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_30 : RangeOK plan20 1400 1440 :=
  (stitch (stitch (stitch (ofBatch line20_1400) (ofBatch line20_1404)) (stitch (ofBatch line20_1408) (stitch (ofBatch line20_1412) (ofBatch line20_1416)))) (stitch (stitch (ofBatch line20_1420) (ofBatch line20_1424)) (stitch (ofBatch line20_1428) (stitch (ofBatch line20_1432) (ofBatch line20_1436)))))

end SunPack
end

-- SunCheck20Part31
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1440 : batch thin20 1440 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1444 : batch thin20 1444 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1448 : batch thin20 1448 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1452 : batch thin20 1452 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1456 : batch thin20 1456 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1460 : batch thin20 1460 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1464 : batch thin20 1464 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1468 : batch thin20 1468 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1472 : batch thin20 1472 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1476 : batch thin20 1476 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_31 : RangeOK thin20 1440 1480 :=
  (stitch (stitch (stitch (ofBatch line20_1440) (ofBatch line20_1444)) (stitch (ofBatch line20_1448) (stitch (ofBatch line20_1452) (ofBatch line20_1456)))) (stitch (stitch (ofBatch line20_1460) (ofBatch line20_1464)) (stitch (ofBatch line20_1468) (stitch (ofBatch line20_1472) (ofBatch line20_1476)))))

end SunPack
end

-- SunCheck20Part32
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1480 : batch thin20 1480 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1484 : batch thin20 1484 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1488 : batch thin20 1488 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1492 : batch thin20 1492 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1496 : batch thin20 1496 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1500 : batch thin20 1500 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1504 : batch thin20 1504 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1508 : batch thin20 1508 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1512 : batch thin20 1512 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1516 : batch thin20 1516 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_32 : RangeOK thin20 1480 1520 :=
  (stitch (stitch (stitch (ofBatch line20_1480) (ofBatch line20_1484)) (stitch (ofBatch line20_1488) (stitch (ofBatch line20_1492) (ofBatch line20_1496)))) (stitch (stitch (ofBatch line20_1500) (ofBatch line20_1504)) (stitch (ofBatch line20_1508) (stitch (ofBatch line20_1512) (ofBatch line20_1516)))))

end SunPack
end

-- SunCheck20Part33
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1520 : batch thin20 1520 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1524 : batch thin20 1524 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1528 : batch thin20 1528 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1532 : batch thin20 1532 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1536 : batch thin20 1536 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1540 : batch thin20 1540 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1544 : batch thin20 1544 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1548 : batch thin20 1548 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1552 : batch thin20 1552 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1556 : batch thin20 1556 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_33 : RangeOK thin20 1520 1560 :=
  (stitch (stitch (stitch (ofBatch line20_1520) (ofBatch line20_1524)) (stitch (ofBatch line20_1528) (stitch (ofBatch line20_1532) (ofBatch line20_1536)))) (stitch (stitch (ofBatch line20_1540) (ofBatch line20_1544)) (stitch (ofBatch line20_1548) (stitch (ofBatch line20_1552) (ofBatch line20_1556)))))

end SunPack
end

-- SunCheck20Part34
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1560 : batch thin20 1560 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1564 : batch thin20 1564 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1568 : batch thin20 1568 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1572 : batch thin20 1572 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1576 : batch thin20 1576 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1580 : batch thin20 1580 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1584 : batch thin20 1584 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1588 : batch thin20 1588 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1592 : batch thin20 1592 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1596 : batch thin20 1596 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_34 : RangeOK thin20 1560 1600 :=
  (stitch (stitch (stitch (ofBatch line20_1560) (ofBatch line20_1564)) (stitch (ofBatch line20_1568) (stitch (ofBatch line20_1572) (ofBatch line20_1576)))) (stitch (stitch (ofBatch line20_1580) (ofBatch line20_1584)) (stitch (ofBatch line20_1588) (stitch (ofBatch line20_1592) (ofBatch line20_1596)))))

end SunPack
end

-- SunCheck20Part35
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1600 : batch thin20 1600 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1604 : batch thin20 1604 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1608 : batch thin20 1608 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1612 : batch thin20 1612 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1616 : batch thin20 1616 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1620 : batch thin20 1620 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1624 : batch thin20 1624 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1628 : batch thin20 1628 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1632 : batch thin20 1632 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1636 : batch thin20 1636 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_35 : RangeOK thin20 1600 1640 :=
  (stitch (stitch (stitch (ofBatch line20_1600) (ofBatch line20_1604)) (stitch (ofBatch line20_1608) (stitch (ofBatch line20_1612) (ofBatch line20_1616)))) (stitch (stitch (ofBatch line20_1620) (ofBatch line20_1624)) (stitch (ofBatch line20_1628) (stitch (ofBatch line20_1632) (ofBatch line20_1636)))))

end SunPack
end

-- SunCheck20Part36
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1640 : batch thin20 1640 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1644 : batch thin20 1644 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1648 : batch thin20 1648 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1652 : batch thin20 1652 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1656 : batch thin20 1656 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1660 : batch thin20 1660 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1664 : batch thin20 1664 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1668 : batch thin20 1668 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1672 : batch thin20 1672 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1676 : batch thin20 1676 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_36 : RangeOK thin20 1640 1680 :=
  (stitch (stitch (stitch (ofBatch line20_1640) (ofBatch line20_1644)) (stitch (ofBatch line20_1648) (stitch (ofBatch line20_1652) (ofBatch line20_1656)))) (stitch (stitch (ofBatch line20_1660) (ofBatch line20_1664)) (stitch (ofBatch line20_1668) (stitch (ofBatch line20_1672) (ofBatch line20_1676)))))

end SunPack
end

-- SunCheck20Part37
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1680 : batch thin20 1680 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1684 : batch thin20 1684 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1688 : batch thin20 1688 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1692 : batch thin20 1692 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1696 : batch thin20 1696 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1700 : batch thin20 1700 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1704 : batch thin20 1704 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1708 : batch thin20 1708 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1712 : batch thin20 1712 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1716 : batch thin20 1716 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_37 : RangeOK thin20 1680 1720 :=
  (stitch (stitch (stitch (ofBatch line20_1680) (ofBatch line20_1684)) (stitch (ofBatch line20_1688) (stitch (ofBatch line20_1692) (ofBatch line20_1696)))) (stitch (stitch (ofBatch line20_1700) (ofBatch line20_1704)) (stitch (ofBatch line20_1708) (stitch (ofBatch line20_1712) (ofBatch line20_1716)))))

end SunPack
end

-- SunCheck20Part38
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1720 : batch thin20 1720 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1724 : batch thin20 1724 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1728 : batch thin20 1728 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1732 : batch thin20 1732 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1736 : batch thin20 1736 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1740 : batch thin20 1740 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1744 : batch thin20 1744 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1748 : batch thin20 1748 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1752 : batch thin20 1752 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1756 : batch thin20 1756 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_38 : RangeOK thin20 1720 1760 :=
  (stitch (stitch (stitch (ofBatch line20_1720) (ofBatch line20_1724)) (stitch (ofBatch line20_1728) (stitch (ofBatch line20_1732) (ofBatch line20_1736)))) (stitch (stitch (ofBatch line20_1740) (ofBatch line20_1744)) (stitch (ofBatch line20_1748) (stitch (ofBatch line20_1752) (ofBatch line20_1756)))))

end SunPack
end

-- SunCheck20Part39
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1760 : batch thin20 1760 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1764 : batch thin20 1764 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1768 : batch thin20 1768 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1772 : batch thin20 1772 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1776 : batch thin20 1776 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1780 : batch thin20 1780 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1784 : batch thin20 1784 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1788 : batch thin20 1788 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1792 : batch thin20 1792 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1796 : batch thin20 1796 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_39 : RangeOK thin20 1760 1800 :=
  (stitch (stitch (stitch (ofBatch line20_1760) (ofBatch line20_1764)) (stitch (ofBatch line20_1768) (stitch (ofBatch line20_1772) (ofBatch line20_1776)))) (stitch (stitch (ofBatch line20_1780) (ofBatch line20_1784)) (stitch (ofBatch line20_1788) (stitch (ofBatch line20_1792) (ofBatch line20_1796)))))

end SunPack
end

-- SunCheck20Part40
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1800 : batch thin20 1800 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1804 : batch thin20 1804 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1808 : batch thin20 1808 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1812 : batch thin20 1812 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1816 : batch thin20 1816 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1820 : batch thin20 1820 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1824 : batch thin20 1824 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1828 : batch thin20 1828 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1832 : batch thin20 1832 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1836 : batch thin20 1836 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_40 : RangeOK thin20 1800 1840 :=
  (stitch (stitch (stitch (ofBatch line20_1800) (ofBatch line20_1804)) (stitch (ofBatch line20_1808) (stitch (ofBatch line20_1812) (ofBatch line20_1816)))) (stitch (stitch (ofBatch line20_1820) (ofBatch line20_1824)) (stitch (ofBatch line20_1828) (stitch (ofBatch line20_1832) (ofBatch line20_1836)))))

end SunPack
end

-- SunCheck20Part41
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1840 : batch thin20 1840 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1844 : batch thin20 1844 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1848 : batch thin20 1848 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1852 : batch thin20 1852 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1856 : batch thin20 1856 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1860 : batch thin20 1860 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1864 : batch thin20 1864 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1868 : batch thin20 1868 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1872 : batch thin20 1872 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1876 : batch thin20 1876 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_41 : RangeOK thin20 1840 1880 :=
  (stitch (stitch (stitch (ofBatch line20_1840) (ofBatch line20_1844)) (stitch (ofBatch line20_1848) (stitch (ofBatch line20_1852) (ofBatch line20_1856)))) (stitch (stitch (ofBatch line20_1860) (ofBatch line20_1864)) (stitch (ofBatch line20_1868) (stitch (ofBatch line20_1872) (ofBatch line20_1876)))))

end SunPack
end

-- SunCheck20Part42
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1880 : batch thin20 1880 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1884 : batch thin20 1884 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1888 : batch thin20 1888 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1892 : batch thin20 1892 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1896 : batch thin20 1896 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1900 : batch thin20 1900 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1904 : batch thin20 1904 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1908 : batch thin20 1908 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1912 : batch thin20 1912 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1916 : batch thin20 1916 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_42 : RangeOK thin20 1880 1920 :=
  (stitch (stitch (stitch (ofBatch line20_1880) (ofBatch line20_1884)) (stitch (ofBatch line20_1888) (stitch (ofBatch line20_1892) (ofBatch line20_1896)))) (stitch (stitch (ofBatch line20_1900) (ofBatch line20_1904)) (stitch (ofBatch line20_1908) (stitch (ofBatch line20_1912) (ofBatch line20_1916)))))

end SunPack
end

-- SunCheck20Part43
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1920 : batch thin20 1920 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1924 : batch thin20 1924 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1928 : batch thin20 1928 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1932 : batch thin20 1932 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1936 : batch thin20 1936 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1940 : batch thin20 1940 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1944 : batch thin20 1944 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1948 : batch thin20 1948 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1952 : batch thin20 1952 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1956 : batch thin20 1956 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_43 : RangeOK thin20 1920 1960 :=
  (stitch (stitch (stitch (ofBatch line20_1920) (ofBatch line20_1924)) (stitch (ofBatch line20_1928) (stitch (ofBatch line20_1932) (ofBatch line20_1936)))) (stitch (stitch (ofBatch line20_1940) (ofBatch line20_1944)) (stitch (ofBatch line20_1948) (stitch (ofBatch line20_1952) (ofBatch line20_1956)))))

end SunPack
end

-- SunCheck20Part44
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1960 : batch thin20 1960 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1964 : batch thin20 1964 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1968 : batch thin20 1968 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1972 : batch thin20 1972 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1976 : batch thin20 1976 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1980 : batch thin20 1980 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1984 : batch thin20 1984 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1988 : batch thin20 1988 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1992 : batch thin20 1992 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_1996 : batch thin20 1996 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_44 : RangeOK thin20 1960 2000 :=
  (stitch (stitch (stitch (ofBatch line20_1960) (ofBatch line20_1964)) (stitch (ofBatch line20_1968) (stitch (ofBatch line20_1972) (ofBatch line20_1976)))) (stitch (stitch (ofBatch line20_1980) (ofBatch line20_1984)) (stitch (ofBatch line20_1988) (stitch (ofBatch line20_1992) (ofBatch line20_1996)))))

end SunPack
end

-- SunCheck20Part45
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2000 : batch thin20 2000 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2004 : batch thin20 2004 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2008 : batch thin20 2008 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2012 : batch thin20 2012 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2016 : batch thin20 2016 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2020 : batch thin20 2020 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2024 : batch thin20 2024 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2028 : batch thin20 2028 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2032 : batch thin20 2032 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2036 : batch thin20 2036 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_45 : RangeOK thin20 2000 2040 :=
  (stitch (stitch (stitch (ofBatch line20_2000) (ofBatch line20_2004)) (stitch (ofBatch line20_2008) (stitch (ofBatch line20_2012) (ofBatch line20_2016)))) (stitch (stitch (ofBatch line20_2020) (ofBatch line20_2024)) (stitch (ofBatch line20_2028) (stitch (ofBatch line20_2032) (ofBatch line20_2036)))))

end SunPack
end

-- SunCheck20Part46
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2040 : batch thin20 2040 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2044 : batch thin20 2044 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2048 : batch thin20 2048 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2052 : batch thin20 2052 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2056 : batch thin20 2056 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2060 : batch thin20 2060 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2064 : batch thin20 2064 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2068 : batch thin20 2068 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2072 : batch thin20 2072 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2076 : batch thin20 2076 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_46 : RangeOK thin20 2040 2080 :=
  (stitch (stitch (stitch (ofBatch line20_2040) (ofBatch line20_2044)) (stitch (ofBatch line20_2048) (stitch (ofBatch line20_2052) (ofBatch line20_2056)))) (stitch (stitch (ofBatch line20_2060) (ofBatch line20_2064)) (stitch (ofBatch line20_2068) (stitch (ofBatch line20_2072) (ofBatch line20_2076)))))

end SunPack
end

-- SunCheck20Part47
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2080 : batch thin20 2080 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2084 : batch thin20 2084 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2088 : batch thin20 2088 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2092 : batch thin20 2092 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2096 : batch thin20 2096 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2100 : batch thin20 2100 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2104 : batch thin20 2104 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2108 : batch thin20 2108 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2112 : batch thin20 2112 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2116 : batch thin20 2116 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_47 : RangeOK thin20 2080 2120 :=
  (stitch (stitch (stitch (ofBatch line20_2080) (ofBatch line20_2084)) (stitch (ofBatch line20_2088) (stitch (ofBatch line20_2092) (ofBatch line20_2096)))) (stitch (stitch (ofBatch line20_2100) (ofBatch line20_2104)) (stitch (ofBatch line20_2108) (stitch (ofBatch line20_2112) (ofBatch line20_2116)))))

end SunPack
end

-- SunCheck20Part48
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2120 : batch thin20 2120 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2124 : batch thin20 2124 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2128 : batch thin20 2128 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2132 : batch thin20 2132 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2136 : batch thin20 2136 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2140 : batch thin20 2140 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2144 : batch thin20 2144 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2148 : batch thin20 2148 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2152 : batch thin20 2152 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2156 : batch thin20 2156 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_48 : RangeOK thin20 2120 2160 :=
  (stitch (stitch (stitch (ofBatch line20_2120) (ofBatch line20_2124)) (stitch (ofBatch line20_2128) (stitch (ofBatch line20_2132) (ofBatch line20_2136)))) (stitch (stitch (ofBatch line20_2140) (ofBatch line20_2144)) (stitch (ofBatch line20_2148) (stitch (ofBatch line20_2152) (ofBatch line20_2156)))))

end SunPack
end

-- SunCheck20Part49
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2160 : batch thin20 2160 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2164 : batch thin20 2164 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2168 : batch thin20 2168 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2172 : batch thin20 2172 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2176 : batch thin20 2176 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2180 : batch thin20 2180 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2184 : batch thin20 2184 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2188 : batch thin20 2188 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2192 : batch thin20 2192 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2196 : batch thin20 2196 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_49 : RangeOK thin20 2160 2200 :=
  (stitch (stitch (stitch (ofBatch line20_2160) (ofBatch line20_2164)) (stitch (ofBatch line20_2168) (stitch (ofBatch line20_2172) (ofBatch line20_2176)))) (stitch (stitch (ofBatch line20_2180) (ofBatch line20_2184)) (stitch (ofBatch line20_2188) (stitch (ofBatch line20_2192) (ofBatch line20_2196)))))

end SunPack
end

-- SunCheck20Part50
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2200 : batch thin20 2200 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2204 : batch thin20 2204 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2208 : batch thin20 2208 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2212 : batch thin20 2212 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2216 : batch thin20 2216 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2220 : batch thin20 2220 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2224 : batch thin20 2224 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2228 : batch thin20 2228 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2232 : batch thin20 2232 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2236 : batch thin20 2236 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_50 : RangeOK thin20 2200 2240 :=
  (stitch (stitch (stitch (ofBatch line20_2200) (ofBatch line20_2204)) (stitch (ofBatch line20_2208) (stitch (ofBatch line20_2212) (ofBatch line20_2216)))) (stitch (stitch (ofBatch line20_2220) (ofBatch line20_2224)) (stitch (ofBatch line20_2228) (stitch (ofBatch line20_2232) (ofBatch line20_2236)))))

end SunPack
end

-- SunCheck20Part51
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2240 : batch thin20 2240 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2244 : batch thin20 2244 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2248 : batch thin20 2248 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2252 : batch thin20 2252 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2256 : batch thin20 2256 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2260 : batch thin20 2260 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2264 : batch thin20 2264 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2268 : batch thin20 2268 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2272 : batch thin20 2272 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2276 : batch thin20 2276 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_51 : RangeOK thin20 2240 2280 :=
  (stitch (stitch (stitch (ofBatch line20_2240) (ofBatch line20_2244)) (stitch (ofBatch line20_2248) (stitch (ofBatch line20_2252) (ofBatch line20_2256)))) (stitch (stitch (ofBatch line20_2260) (ofBatch line20_2264)) (stitch (ofBatch line20_2268) (stitch (ofBatch line20_2272) (ofBatch line20_2276)))))

end SunPack
end

-- SunCheck20Part52
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2280 : batch thin20 2280 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2284 : batch thin20 2284 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2288 : batch thin20 2288 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2292 : batch thin20 2292 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2296 : batch thin20 2296 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2300 : batch thin20 2300 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2304 : batch thin20 2304 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2308 : batch thin20 2308 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2312 : batch thin20 2312 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2316 : batch thin20 2316 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_52 : RangeOK thin20 2280 2320 :=
  (stitch (stitch (stitch (ofBatch line20_2280) (ofBatch line20_2284)) (stitch (ofBatch line20_2288) (stitch (ofBatch line20_2292) (ofBatch line20_2296)))) (stitch (stitch (ofBatch line20_2300) (ofBatch line20_2304)) (stitch (ofBatch line20_2308) (stitch (ofBatch line20_2312) (ofBatch line20_2316)))))

end SunPack
end

-- SunCheck20Part53
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2320 : batch thin20 2320 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2324 : batch thin20 2324 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2328 : batch thin20 2328 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2332 : batch thin20 2332 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2336 : batch thin20 2336 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2340 : batch thin20 2340 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2344 : batch thin20 2344 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2348 : batch thin20 2348 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2352 : batch thin20 2352 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2356 : batch thin20 2356 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_53 : RangeOK thin20 2320 2360 :=
  (stitch (stitch (stitch (ofBatch line20_2320) (ofBatch line20_2324)) (stitch (ofBatch line20_2328) (stitch (ofBatch line20_2332) (ofBatch line20_2336)))) (stitch (stitch (ofBatch line20_2340) (ofBatch line20_2344)) (stitch (ofBatch line20_2348) (stitch (ofBatch line20_2352) (ofBatch line20_2356)))))

end SunPack
end

-- SunCheck20Part54
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2360 : batch thin20 2360 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2364 : batch thin20 2364 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2368 : batch thin20 2368 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2372 : batch thin20 2372 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2376 : batch thin20 2376 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2380 : batch thin20 2380 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2384 : batch thin20 2384 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2388 : batch thin20 2388 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2392 : batch thin20 2392 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2396 : batch thin20 2396 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_54 : RangeOK thin20 2360 2400 :=
  (stitch (stitch (stitch (ofBatch line20_2360) (ofBatch line20_2364)) (stitch (ofBatch line20_2368) (stitch (ofBatch line20_2372) (ofBatch line20_2376)))) (stitch (stitch (ofBatch line20_2380) (ofBatch line20_2384)) (stitch (ofBatch line20_2388) (stitch (ofBatch line20_2392) (ofBatch line20_2396)))))

end SunPack
end

-- SunCheck20Part55
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2400 : batch thin20 2400 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2404 : batch thin20 2404 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2408 : batch thin20 2408 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2412 : batch thin20 2412 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2416 : batch thin20 2416 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2420 : batch thin20 2420 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2424 : batch thin20 2424 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2428 : batch thin20 2428 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2432 : batch thin20 2432 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2436 : batch thin20 2436 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_55 : RangeOK thin20 2400 2440 :=
  (stitch (stitch (stitch (ofBatch line20_2400) (ofBatch line20_2404)) (stitch (ofBatch line20_2408) (stitch (ofBatch line20_2412) (ofBatch line20_2416)))) (stitch (stitch (ofBatch line20_2420) (ofBatch line20_2424)) (stitch (ofBatch line20_2428) (stitch (ofBatch line20_2432) (ofBatch line20_2436)))))

end SunPack
end

-- SunCheck20Part56
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2440 : batch thin20 2440 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2444 : batch thin20 2444 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2448 : batch thin20 2448 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2452 : batch thin20 2452 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2456 : batch thin20 2456 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2460 : batch thin20 2460 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2464 : batch thin20 2464 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2468 : batch thin20 2468 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2472 : batch thin20 2472 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2476 : batch thin20 2476 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_56 : RangeOK thin20 2440 2480 :=
  (stitch (stitch (stitch (ofBatch line20_2440) (ofBatch line20_2444)) (stitch (ofBatch line20_2448) (stitch (ofBatch line20_2452) (ofBatch line20_2456)))) (stitch (stitch (ofBatch line20_2460) (ofBatch line20_2464)) (stitch (ofBatch line20_2468) (stitch (ofBatch line20_2472) (ofBatch line20_2476)))))

end SunPack
end

-- SunCheck20Part57
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2480 : batch thin20 2480 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2484 : batch thin20 2484 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2488 : batch thin20 2488 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2492 : batch thin20 2492 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2496 : batch thin20 2496 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2500 : batch thin20 2500 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2504 : batch thin20 2504 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2508 : batch thin20 2508 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2512 : batch thin20 2512 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2516 : batch thin20 2516 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_57 : RangeOK thin20 2480 2520 :=
  (stitch (stitch (stitch (ofBatch line20_2480) (ofBatch line20_2484)) (stitch (ofBatch line20_2488) (stitch (ofBatch line20_2492) (ofBatch line20_2496)))) (stitch (stitch (ofBatch line20_2500) (ofBatch line20_2504)) (stitch (ofBatch line20_2508) (stitch (ofBatch line20_2512) (ofBatch line20_2516)))))

end SunPack
end

-- SunCheck20Part58
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2520 : batch thin20 2520 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2524 : batch thin20 2524 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2528 : batch thin20 2528 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2532 : batch thin20 2532 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2536 : batch thin20 2536 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2540 : batch thin20 2540 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2544 : batch thin20 2544 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2548 : batch thin20 2548 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2552 : batch thin20 2552 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2556 : batch thin20 2556 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_58 : RangeOK thin20 2520 2560 :=
  (stitch (stitch (stitch (ofBatch line20_2520) (ofBatch line20_2524)) (stitch (ofBatch line20_2528) (stitch (ofBatch line20_2532) (ofBatch line20_2536)))) (stitch (stitch (ofBatch line20_2540) (ofBatch line20_2544)) (stitch (ofBatch line20_2548) (stitch (ofBatch line20_2552) (ofBatch line20_2556)))))

end SunPack
end

-- SunCheck20Part59
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2560 : batch thin20 2560 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2564 : batch thin20 2564 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2568 : batch thin20 2568 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2572 : batch thin20 2572 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2576 : batch thin20 2576 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2580 : batch thin20 2580 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2584 : batch thin20 2584 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2588 : batch thin20 2588 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2592 : batch thin20 2592 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2596 : batch thin20 2596 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_59 : RangeOK thin20 2560 2600 :=
  (stitch (stitch (stitch (ofBatch line20_2560) (ofBatch line20_2564)) (stitch (ofBatch line20_2568) (stitch (ofBatch line20_2572) (ofBatch line20_2576)))) (stitch (stitch (ofBatch line20_2580) (ofBatch line20_2584)) (stitch (ofBatch line20_2588) (stitch (ofBatch line20_2592) (ofBatch line20_2596)))))

end SunPack
end

-- SunCheck20Part60
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2600 : batch thin20 2600 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2604 : batch thin20 2604 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2608 : batch thin20 2608 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2612 : batch thin20 2612 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2616 : batch thin20 2616 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2620 : batch thin20 2620 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2624 : batch thin20 2624 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2628 : batch thin20 2628 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2632 : batch thin20 2632 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2636 : batch thin20 2636 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_60 : RangeOK thin20 2600 2640 :=
  (stitch (stitch (stitch (ofBatch line20_2600) (ofBatch line20_2604)) (stitch (ofBatch line20_2608) (stitch (ofBatch line20_2612) (ofBatch line20_2616)))) (stitch (stitch (ofBatch line20_2620) (ofBatch line20_2624)) (stitch (ofBatch line20_2628) (stitch (ofBatch line20_2632) (ofBatch line20_2636)))))

end SunPack
end

-- SunCheck20Part61
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2640 : batch thin20 2640 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2644 : batch thin20 2644 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2648 : batch thin20 2648 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2652 : batch thin20 2652 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2656 : batch thin20 2656 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2660 : batch thin20 2660 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2664 : batch thin20 2664 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2668 : batch thin20 2668 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2672 : batch thin20 2672 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2676 : batch thin20 2676 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_61 : RangeOK thin20 2640 2680 :=
  (stitch (stitch (stitch (ofBatch line20_2640) (ofBatch line20_2644)) (stitch (ofBatch line20_2648) (stitch (ofBatch line20_2652) (ofBatch line20_2656)))) (stitch (stitch (ofBatch line20_2660) (ofBatch line20_2664)) (stitch (ofBatch line20_2668) (stitch (ofBatch line20_2672) (ofBatch line20_2676)))))

end SunPack
end

-- SunCheck20Part62
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2680 : batch thin20 2680 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2684 : batch thin20 2684 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2688 : batch thin20 2688 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2692 : batch thin20 2692 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2696 : batch thin20 2696 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2700 : batch thin20 2700 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2704 : batch thin20 2704 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2708 : batch thin20 2708 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2712 : batch thin20 2712 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2716 : batch thin20 2716 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_62 : RangeOK thin20 2680 2720 :=
  (stitch (stitch (stitch (ofBatch line20_2680) (ofBatch line20_2684)) (stitch (ofBatch line20_2688) (stitch (ofBatch line20_2692) (ofBatch line20_2696)))) (stitch (stitch (ofBatch line20_2700) (ofBatch line20_2704)) (stitch (ofBatch line20_2708) (stitch (ofBatch line20_2712) (ofBatch line20_2716)))))

end SunPack
end

-- SunCheck20Part63
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2720 : batch thin20 2720 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2724 : batch thin20 2724 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2728 : batch thin20 2728 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2732 : batch thin20 2732 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2736 : batch thin20 2736 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2740 : batch thin20 2740 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2744 : batch thin20 2744 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2748 : batch thin20 2748 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2752 : batch thin20 2752 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2756 : batch thin20 2756 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_63 : RangeOK thin20 2720 2760 :=
  (stitch (stitch (stitch (ofBatch line20_2720) (ofBatch line20_2724)) (stitch (ofBatch line20_2728) (stitch (ofBatch line20_2732) (ofBatch line20_2736)))) (stitch (stitch (ofBatch line20_2740) (ofBatch line20_2744)) (stitch (ofBatch line20_2748) (stitch (ofBatch line20_2752) (ofBatch line20_2756)))))

end SunPack
end

-- SunCheck20Part64
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2760 : batch thin20 2760 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2764 : batch thin20 2764 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2768 : batch thin20 2768 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2772 : batch thin20 2772 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2776 : batch thin20 2776 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2780 : batch thin20 2780 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2784 : batch thin20 2784 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2788 : batch thin20 2788 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2792 : batch thin20 2792 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2796 : batch thin20 2796 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_64 : RangeOK thin20 2760 2800 :=
  (stitch (stitch (stitch (ofBatch line20_2760) (ofBatch line20_2764)) (stitch (ofBatch line20_2768) (stitch (ofBatch line20_2772) (ofBatch line20_2776)))) (stitch (stitch (ofBatch line20_2780) (ofBatch line20_2784)) (stitch (ofBatch line20_2788) (stitch (ofBatch line20_2792) (ofBatch line20_2796)))))

end SunPack
end

-- SunCheck20Part65
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2800 : batch thin20 2800 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2804 : batch thin20 2804 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2808 : batch thin20 2808 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2812 : batch thin20 2812 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2816 : batch thin20 2816 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2820 : batch thin20 2820 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2824 : batch thin20 2824 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2828 : batch thin20 2828 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2832 : batch thin20 2832 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2836 : batch thin20 2836 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_65 : RangeOK thin20 2800 2840 :=
  (stitch (stitch (stitch (ofBatch line20_2800) (ofBatch line20_2804)) (stitch (ofBatch line20_2808) (stitch (ofBatch line20_2812) (ofBatch line20_2816)))) (stitch (stitch (ofBatch line20_2820) (ofBatch line20_2824)) (stitch (ofBatch line20_2828) (stitch (ofBatch line20_2832) (ofBatch line20_2836)))))

end SunPack
end

-- SunCheck20Part66
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2840 : batch thin20 2840 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2844 : batch thin20 2844 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2848 : batch thin20 2848 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2852 : batch thin20 2852 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2856 : batch thin20 2856 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2860 : batch thin20 2860 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2864 : batch thin20 2864 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2868 : batch thin20 2868 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2872 : batch thin20 2872 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2876 : batch thin20 2876 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_66 : RangeOK thin20 2840 2880 :=
  (stitch (stitch (stitch (ofBatch line20_2840) (ofBatch line20_2844)) (stitch (ofBatch line20_2848) (stitch (ofBatch line20_2852) (ofBatch line20_2856)))) (stitch (stitch (ofBatch line20_2860) (ofBatch line20_2864)) (stitch (ofBatch line20_2868) (stitch (ofBatch line20_2872) (ofBatch line20_2876)))))

end SunPack
end

-- SunCheck20Part67
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2880 : batch thin20 2880 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2884 : batch thin20 2884 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2888 : batch thin20 2888 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2892 : batch thin20 2892 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2896 : batch thin20 2896 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2900 : batch thin20 2900 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2904 : batch thin20 2904 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2908 : batch thin20 2908 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2912 : batch thin20 2912 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2916 : batch thin20 2916 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_67 : RangeOK thin20 2880 2920 :=
  (stitch (stitch (stitch (ofBatch line20_2880) (ofBatch line20_2884)) (stitch (ofBatch line20_2888) (stitch (ofBatch line20_2892) (ofBatch line20_2896)))) (stitch (stitch (ofBatch line20_2900) (ofBatch line20_2904)) (stitch (ofBatch line20_2908) (stitch (ofBatch line20_2912) (ofBatch line20_2916)))))

end SunPack
end

-- SunCheck20Part68
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2920 : batch thin20 2920 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2924 : batch thin20 2924 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2928 : batch thin20 2928 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2932 : batch thin20 2932 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2936 : batch thin20 2936 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2940 : batch thin20 2940 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2944 : batch thin20 2944 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2948 : batch thin20 2948 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2952 : batch thin20 2952 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2956 : batch thin20 2956 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_68 : RangeOK thin20 2920 2960 :=
  (stitch (stitch (stitch (ofBatch line20_2920) (ofBatch line20_2924)) (stitch (ofBatch line20_2928) (stitch (ofBatch line20_2932) (ofBatch line20_2936)))) (stitch (stitch (ofBatch line20_2940) (ofBatch line20_2944)) (stitch (ofBatch line20_2948) (stitch (ofBatch line20_2952) (ofBatch line20_2956)))))

end SunPack
end

-- SunCheck20Part69
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2960 : batch thin20 2960 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2964 : batch thin20 2964 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2968 : batch thin20 2968 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2972 : batch thin20 2972 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2976 : batch thin20 2976 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2980 : batch thin20 2980 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2984 : batch thin20 2984 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2988 : batch thin20 2988 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2992 : batch thin20 2992 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_2996 : batch thin20 2996 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_69 : RangeOK thin20 2960 3000 :=
  (stitch (stitch (stitch (ofBatch line20_2960) (ofBatch line20_2964)) (stitch (ofBatch line20_2968) (stitch (ofBatch line20_2972) (ofBatch line20_2976)))) (stitch (stitch (ofBatch line20_2980) (ofBatch line20_2984)) (stitch (ofBatch line20_2988) (stitch (ofBatch line20_2992) (ofBatch line20_2996)))))

end SunPack
end

-- SunCheck20Part70
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3000 : batch thin20 3000 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3004 : batch thin20 3004 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3008 : batch thin20 3008 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3012 : batch thin20 3012 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3016 : batch thin20 3016 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3020 : batch thin20 3020 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3024 : batch thin20 3024 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3028 : batch thin20 3028 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3032 : batch thin20 3032 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3036 : batch thin20 3036 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_70 : RangeOK thin20 3000 3040 :=
  (stitch (stitch (stitch (ofBatch line20_3000) (ofBatch line20_3004)) (stitch (ofBatch line20_3008) (stitch (ofBatch line20_3012) (ofBatch line20_3016)))) (stitch (stitch (ofBatch line20_3020) (ofBatch line20_3024)) (stitch (ofBatch line20_3028) (stitch (ofBatch line20_3032) (ofBatch line20_3036)))))

end SunPack
end

-- SunCheck20Part71
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3040 : batch thin20 3040 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3044 : batch thin20 3044 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3048 : batch thin20 3048 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3052 : batch thin20 3052 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3056 : batch thin20 3056 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3060 : batch thin20 3060 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3064 : batch thin20 3064 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3068 : batch thin20 3068 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3072 : batch thin20 3072 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3076 : batch thin20 3076 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_71 : RangeOK thin20 3040 3080 :=
  (stitch (stitch (stitch (ofBatch line20_3040) (ofBatch line20_3044)) (stitch (ofBatch line20_3048) (stitch (ofBatch line20_3052) (ofBatch line20_3056)))) (stitch (stitch (ofBatch line20_3060) (ofBatch line20_3064)) (stitch (ofBatch line20_3068) (stitch (ofBatch line20_3072) (ofBatch line20_3076)))))

end SunPack
end

-- SunCheck20Part72
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3080 : batch thin20 3080 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3084 : batch thin20 3084 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3088 : batch thin20 3088 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3092 : batch thin20 3092 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3096 : batch thin20 3096 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3100 : batch thin20 3100 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3104 : batch thin20 3104 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3108 : batch thin20 3108 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3112 : batch thin20 3112 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3116 : batch thin20 3116 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_72 : RangeOK thin20 3080 3120 :=
  (stitch (stitch (stitch (ofBatch line20_3080) (ofBatch line20_3084)) (stitch (ofBatch line20_3088) (stitch (ofBatch line20_3092) (ofBatch line20_3096)))) (stitch (stitch (ofBatch line20_3100) (ofBatch line20_3104)) (stitch (ofBatch line20_3108) (stitch (ofBatch line20_3112) (ofBatch line20_3116)))))

end SunPack
end

-- SunCheck20Part73
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3120 : batch thin20 3120 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3124 : batch thin20 3124 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3128 : batch thin20 3128 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3132 : batch thin20 3132 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3136 : batch thin20 3136 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3140 : batch thin20 3140 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3144 : batch thin20 3144 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3148 : batch thin20 3148 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3152 : batch thin20 3152 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3156 : batch thin20 3156 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_73 : RangeOK thin20 3120 3160 :=
  (stitch (stitch (stitch (ofBatch line20_3120) (ofBatch line20_3124)) (stitch (ofBatch line20_3128) (stitch (ofBatch line20_3132) (ofBatch line20_3136)))) (stitch (stitch (ofBatch line20_3140) (ofBatch line20_3144)) (stitch (ofBatch line20_3148) (stitch (ofBatch line20_3152) (ofBatch line20_3156)))))

end SunPack
end

-- SunCheck20Part74
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3160 : batch thin20 3160 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3164 : batch thin20 3164 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3168 : batch thin20 3168 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3172 : batch thin20 3172 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3176 : batch thin20 3176 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3180 : batch thin20 3180 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3184 : batch thin20 3184 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3188 : batch thin20 3188 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3192 : batch thin20 3192 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3196 : batch thin20 3196 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_74 : RangeOK thin20 3160 3200 :=
  (stitch (stitch (stitch (ofBatch line20_3160) (ofBatch line20_3164)) (stitch (ofBatch line20_3168) (stitch (ofBatch line20_3172) (ofBatch line20_3176)))) (stitch (stitch (ofBatch line20_3180) (ofBatch line20_3184)) (stitch (ofBatch line20_3188) (stitch (ofBatch line20_3192) (ofBatch line20_3196)))))

end SunPack
end

-- SunCheck20Part75
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3200 : batch thin20 3200 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3204 : batch thin20 3204 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3208 : batch thin20 3208 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3212 : batch thin20 3212 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3216 : batch thin20 3216 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3220 : batch thin20 3220 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3224 : batch thin20 3224 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3228 : batch thin20 3228 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3232 : batch thin20 3232 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3236 : batch thin20 3236 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_75 : RangeOK thin20 3200 3240 :=
  (stitch (stitch (stitch (ofBatch line20_3200) (ofBatch line20_3204)) (stitch (ofBatch line20_3208) (stitch (ofBatch line20_3212) (ofBatch line20_3216)))) (stitch (stitch (ofBatch line20_3220) (ofBatch line20_3224)) (stitch (ofBatch line20_3228) (stitch (ofBatch line20_3232) (ofBatch line20_3236)))))

end SunPack
end

-- SunCheck20Part76
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3240 : batch thin20 3240 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3244 : batch thin20 3244 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3248 : batch thin20 3248 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3252 : batch thin20 3252 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3256 : batch thin20 3256 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3260 : batch thin20 3260 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3264 : batch thin20 3264 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3268 : batch thin20 3268 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3272 : batch thin20 3272 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3276 : batch thin20 3276 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_76 : RangeOK thin20 3240 3280 :=
  (stitch (stitch (stitch (ofBatch line20_3240) (ofBatch line20_3244)) (stitch (ofBatch line20_3248) (stitch (ofBatch line20_3252) (ofBatch line20_3256)))) (stitch (stitch (ofBatch line20_3260) (ofBatch line20_3264)) (stitch (ofBatch line20_3268) (stitch (ofBatch line20_3272) (ofBatch line20_3276)))))

end SunPack
end

-- SunCheck20Part77
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3280 : batch thin20 3280 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3284 : batch thin20 3284 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3288 : batch thin20 3288 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3292 : batch thin20 3292 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3296 : batch thin20 3296 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3300 : batch thin20 3300 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3304 : batch thin20 3304 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3308 : batch thin20 3308 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3312 : batch thin20 3312 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3316 : batch thin20 3316 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_77 : RangeOK thin20 3280 3320 :=
  (stitch (stitch (stitch (ofBatch line20_3280) (ofBatch line20_3284)) (stitch (ofBatch line20_3288) (stitch (ofBatch line20_3292) (ofBatch line20_3296)))) (stitch (stitch (ofBatch line20_3300) (ofBatch line20_3304)) (stitch (ofBatch line20_3308) (stitch (ofBatch line20_3312) (ofBatch line20_3316)))))

end SunPack
end

-- SunCheck20Part78
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3320 : batch thin20 3320 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3324 : batch thin20 3324 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3328 : batch thin20 3328 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3332 : batch thin20 3332 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3336 : batch thin20 3336 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3340 : batch thin20 3340 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3344 : batch thin20 3344 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3348 : batch thin20 3348 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3352 : batch thin20 3352 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3356 : batch thin20 3356 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_78 : RangeOK thin20 3320 3360 :=
  (stitch (stitch (stitch (ofBatch line20_3320) (ofBatch line20_3324)) (stitch (ofBatch line20_3328) (stitch (ofBatch line20_3332) (ofBatch line20_3336)))) (stitch (stitch (ofBatch line20_3340) (ofBatch line20_3344)) (stitch (ofBatch line20_3348) (stitch (ofBatch line20_3352) (ofBatch line20_3356)))))

end SunPack
end

-- SunCheck20Part79
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3360 : batch thin20 3360 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3364 : batch thin20 3364 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3368 : batch thin20 3368 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3372 : batch thin20 3372 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3376 : batch thin20 3376 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3380 : batch thin20 3380 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3384 : batch thin20 3384 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3388 : batch thin20 3388 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3392 : batch thin20 3392 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3396 : batch thin20 3396 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_79 : RangeOK thin20 3360 3400 :=
  (stitch (stitch (stitch (ofBatch line20_3360) (ofBatch line20_3364)) (stitch (ofBatch line20_3368) (stitch (ofBatch line20_3372) (ofBatch line20_3376)))) (stitch (stitch (ofBatch line20_3380) (ofBatch line20_3384)) (stitch (ofBatch line20_3388) (stitch (ofBatch line20_3392) (ofBatch line20_3396)))))

end SunPack
end

-- SunCheck20Part80
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3400 : batch thin20 3400 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3404 : batch thin20 3404 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3408 : batch thin20 3408 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3412 : batch thin20 3412 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3416 : batch thin20 3416 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3420 : batch thin20 3420 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3424 : batch thin20 3424 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3428 : batch thin20 3428 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3432 : batch thin20 3432 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3436 : batch thin20 3436 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_80 : RangeOK thin20 3400 3440 :=
  (stitch (stitch (stitch (ofBatch line20_3400) (ofBatch line20_3404)) (stitch (ofBatch line20_3408) (stitch (ofBatch line20_3412) (ofBatch line20_3416)))) (stitch (stitch (ofBatch line20_3420) (ofBatch line20_3424)) (stitch (ofBatch line20_3428) (stitch (ofBatch line20_3432) (ofBatch line20_3436)))))

end SunPack
end

-- SunCheck20Part81
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3440 : batch thin20 3440 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3444 : batch thin20 3444 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3448 : batch thin20 3448 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3452 : batch thin20 3452 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3456 : batch thin20 3456 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3460 : batch thin20 3460 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3464 : batch thin20 3464 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3468 : batch thin20 3468 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3472 : batch thin20 3472 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3476 : batch thin20 3476 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_81 : RangeOK thin20 3440 3480 :=
  (stitch (stitch (stitch (ofBatch line20_3440) (ofBatch line20_3444)) (stitch (ofBatch line20_3448) (stitch (ofBatch line20_3452) (ofBatch line20_3456)))) (stitch (stitch (ofBatch line20_3460) (ofBatch line20_3464)) (stitch (ofBatch line20_3468) (stitch (ofBatch line20_3472) (ofBatch line20_3476)))))

end SunPack
end

-- SunCheck20Part82
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3480 : batch thin20 3480 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3484 : batch thin20 3484 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3488 : batch thin20 3488 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3492 : batch thin20 3492 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3496 : batch thin20 3496 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3500 : batch thin20 3500 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3504 : batch thin20 3504 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3508 : batch thin20 3508 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3512 : batch thin20 3512 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3516 : batch thin20 3516 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_82 : RangeOK thin20 3480 3520 :=
  (stitch (stitch (stitch (ofBatch line20_3480) (ofBatch line20_3484)) (stitch (ofBatch line20_3488) (stitch (ofBatch line20_3492) (ofBatch line20_3496)))) (stitch (stitch (ofBatch line20_3500) (ofBatch line20_3504)) (stitch (ofBatch line20_3508) (stitch (ofBatch line20_3512) (ofBatch line20_3516)))))

end SunPack
end

-- SunCheck20Part83
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3520 : batch thin20 3520 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3524 : batch thin20 3524 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3528 : batch thin20 3528 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3532 : batch thin20 3532 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3536 : batch thin20 3536 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3540 : batch thin20 3540 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3544 : batch thin20 3544 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3548 : batch thin20 3548 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3552 : batch thin20 3552 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3556 : batch thin20 3556 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_83 : RangeOK thin20 3520 3560 :=
  (stitch (stitch (stitch (ofBatch line20_3520) (ofBatch line20_3524)) (stitch (ofBatch line20_3528) (stitch (ofBatch line20_3532) (ofBatch line20_3536)))) (stitch (stitch (ofBatch line20_3540) (ofBatch line20_3544)) (stitch (ofBatch line20_3548) (stitch (ofBatch line20_3552) (ofBatch line20_3556)))))

end SunPack
end

-- SunCheck20Part84
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3560 : batch thin20 3560 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3564 : batch thin20 3564 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3568 : batch thin20 3568 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3572 : batch thin20 3572 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3576 : batch thin20 3576 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3580 : batch thin20 3580 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3584 : batch thin20 3584 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3588 : batch thin20 3588 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3592 : batch thin20 3592 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3596 : batch thin20 3596 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_84 : RangeOK thin20 3560 3600 :=
  (stitch (stitch (stitch (ofBatch line20_3560) (ofBatch line20_3564)) (stitch (ofBatch line20_3568) (stitch (ofBatch line20_3572) (ofBatch line20_3576)))) (stitch (stitch (ofBatch line20_3580) (ofBatch line20_3584)) (stitch (ofBatch line20_3588) (stitch (ofBatch line20_3592) (ofBatch line20_3596)))))

end SunPack
end

-- SunCheck20Part85
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3600 : batch thin20 3600 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3604 : batch thin20 3604 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3608 : batch thin20 3608 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3612 : batch thin20 3612 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3616 : batch thin20 3616 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3620 : batch thin20 3620 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3624 : batch thin20 3624 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3628 : batch thin20 3628 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3632 : batch thin20 3632 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3636 : batch thin20 3636 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_85 : RangeOK thin20 3600 3640 :=
  (stitch (stitch (stitch (ofBatch line20_3600) (ofBatch line20_3604)) (stitch (ofBatch line20_3608) (stitch (ofBatch line20_3612) (ofBatch line20_3616)))) (stitch (stitch (ofBatch line20_3620) (ofBatch line20_3624)) (stitch (ofBatch line20_3628) (stitch (ofBatch line20_3632) (ofBatch line20_3636)))))

end SunPack
end

-- SunCheck20Part86
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3640 : batch thin20 3640 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3644 : batch thin20 3644 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3648 : batch thin20 3648 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3652 : batch thin20 3652 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3656 : batch thin20 3656 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3660 : batch thin20 3660 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3664 : batch thin20 3664 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3668 : batch thin20 3668 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3672 : batch thin20 3672 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3676 : batch thin20 3676 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_86 : RangeOK thin20 3640 3680 :=
  (stitch (stitch (stitch (ofBatch line20_3640) (ofBatch line20_3644)) (stitch (ofBatch line20_3648) (stitch (ofBatch line20_3652) (ofBatch line20_3656)))) (stitch (stitch (ofBatch line20_3660) (ofBatch line20_3664)) (stitch (ofBatch line20_3668) (stitch (ofBatch line20_3672) (ofBatch line20_3676)))))

end SunPack
end

-- SunCheck20Part87
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3680 : batch thin20 3680 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3684 : batch thin20 3684 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3688 : batch thin20 3688 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3692 : batch thin20 3692 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3696 : batch thin20 3696 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3700 : batch thin20 3700 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3704 : batch thin20 3704 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3708 : batch thin20 3708 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3712 : batch thin20 3712 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3716 : batch thin20 3716 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_87 : RangeOK thin20 3680 3720 :=
  (stitch (stitch (stitch (ofBatch line20_3680) (ofBatch line20_3684)) (stitch (ofBatch line20_3688) (stitch (ofBatch line20_3692) (ofBatch line20_3696)))) (stitch (stitch (ofBatch line20_3700) (ofBatch line20_3704)) (stitch (ofBatch line20_3708) (stitch (ofBatch line20_3712) (ofBatch line20_3716)))))

end SunPack
end

-- SunCheck20Part88
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3720 : batch thin20 3720 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3724 : batch thin20 3724 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3728 : batch thin20 3728 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3732 : batch thin20 3732 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3736 : batch thin20 3736 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3740 : batch thin20 3740 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3744 : batch thin20 3744 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3748 : batch thin20 3748 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3752 : batch thin20 3752 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3756 : batch thin20 3756 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_88 : RangeOK thin20 3720 3760 :=
  (stitch (stitch (stitch (ofBatch line20_3720) (ofBatch line20_3724)) (stitch (ofBatch line20_3728) (stitch (ofBatch line20_3732) (ofBatch line20_3736)))) (stitch (stitch (ofBatch line20_3740) (ofBatch line20_3744)) (stitch (ofBatch line20_3748) (stitch (ofBatch line20_3752) (ofBatch line20_3756)))))

end SunPack
end

-- SunCheck20Part89
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3760 : batch thin20 3760 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3764 : batch thin20 3764 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3768 : batch thin20 3768 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3772 : batch thin20 3772 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3776 : batch thin20 3776 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3780 : batch thin20 3780 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3784 : batch thin20 3784 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3788 : batch thin20 3788 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3792 : batch thin20 3792 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3796 : batch thin20 3796 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_89 : RangeOK thin20 3760 3800 :=
  (stitch (stitch (stitch (ofBatch line20_3760) (ofBatch line20_3764)) (stitch (ofBatch line20_3768) (stitch (ofBatch line20_3772) (ofBatch line20_3776)))) (stitch (stitch (ofBatch line20_3780) (ofBatch line20_3784)) (stitch (ofBatch line20_3788) (stitch (ofBatch line20_3792) (ofBatch line20_3796)))))

end SunPack
end

-- SunCheck20Part90
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3800 : batch thin20 3800 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3804 : batch thin20 3804 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3808 : batch thin20 3808 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3812 : batch thin20 3812 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3816 : batch thin20 3816 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3820 : batch thin20 3820 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3824 : batch thin20 3824 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3828 : batch thin20 3828 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3832 : batch thin20 3832 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3836 : batch thin20 3836 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_90 : RangeOK thin20 3800 3840 :=
  (stitch (stitch (stitch (ofBatch line20_3800) (ofBatch line20_3804)) (stitch (ofBatch line20_3808) (stitch (ofBatch line20_3812) (ofBatch line20_3816)))) (stitch (stitch (ofBatch line20_3820) (ofBatch line20_3824)) (stitch (ofBatch line20_3828) (stitch (ofBatch line20_3832) (ofBatch line20_3836)))))

end SunPack
end

-- SunCheck20Part91
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3840 : batch thin20 3840 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3844 : batch thin20 3844 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3848 : batch thin20 3848 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3852 : batch thin20 3852 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3856 : batch thin20 3856 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3860 : batch thin20 3860 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3864 : batch thin20 3864 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3868 : batch thin20 3868 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3872 : batch thin20 3872 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3876 : batch thin20 3876 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_91 : RangeOK thin20 3840 3880 :=
  (stitch (stitch (stitch (ofBatch line20_3840) (ofBatch line20_3844)) (stitch (ofBatch line20_3848) (stitch (ofBatch line20_3852) (ofBatch line20_3856)))) (stitch (stitch (ofBatch line20_3860) (ofBatch line20_3864)) (stitch (ofBatch line20_3868) (stitch (ofBatch line20_3872) (ofBatch line20_3876)))))

end SunPack
end

-- SunCheck20Part92
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3880 : batch thin20 3880 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3884 : batch thin20 3884 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3888 : batch thin20 3888 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3892 : batch thin20 3892 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3896 : batch thin20 3896 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3900 : batch thin20 3900 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3904 : batch thin20 3904 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3908 : batch thin20 3908 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3912 : batch thin20 3912 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3916 : batch thin20 3916 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_92 : RangeOK thin20 3880 3920 :=
  (stitch (stitch (stitch (ofBatch line20_3880) (ofBatch line20_3884)) (stitch (ofBatch line20_3888) (stitch (ofBatch line20_3892) (ofBatch line20_3896)))) (stitch (stitch (ofBatch line20_3900) (ofBatch line20_3904)) (stitch (ofBatch line20_3908) (stitch (ofBatch line20_3912) (ofBatch line20_3916)))))

end SunPack
end

-- SunCheck20Part93
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3920 : batch thin20 3920 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3924 : batch thin20 3924 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3928 : batch thin20 3928 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3932 : batch thin20 3932 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3936 : batch thin20 3936 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3940 : batch thin20 3940 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3944 : batch thin20 3944 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3948 : batch thin20 3948 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3952 : batch thin20 3952 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3956 : batch thin20 3956 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_93 : RangeOK thin20 3920 3960 :=
  (stitch (stitch (stitch (ofBatch line20_3920) (ofBatch line20_3924)) (stitch (ofBatch line20_3928) (stitch (ofBatch line20_3932) (ofBatch line20_3936)))) (stitch (stitch (ofBatch line20_3940) (ofBatch line20_3944)) (stitch (ofBatch line20_3948) (stitch (ofBatch line20_3952) (ofBatch line20_3956)))))

end SunPack
end

-- SunCheck20Part94
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3960 : batch thin20 3960 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3964 : batch thin20 3964 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3968 : batch thin20 3968 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3972 : batch thin20 3972 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3976 : batch thin20 3976 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3980 : batch thin20 3980 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3984 : batch thin20 3984 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3988 : batch thin20 3988 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3992 : batch thin20 3992 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_3996 : batch thin20 3996 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_94 : RangeOK thin20 3960 4000 :=
  (stitch (stitch (stitch (ofBatch line20_3960) (ofBatch line20_3964)) (stitch (ofBatch line20_3968) (stitch (ofBatch line20_3972) (ofBatch line20_3976)))) (stitch (stitch (ofBatch line20_3980) (ofBatch line20_3984)) (stitch (ofBatch line20_3988) (stitch (ofBatch line20_3992) (ofBatch line20_3996)))))

end SunPack
end

-- SunCheck20Part95
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4000 : batch thin20 4000 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4004 : batch thin20 4004 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4008 : batch thin20 4008 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4012 : batch thin20 4012 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4016 : batch thin20 4016 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4020 : batch thin20 4020 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4024 : batch thin20 4024 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4028 : batch thin20 4028 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4032 : batch thin20 4032 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4036 : batch thin20 4036 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_95 : RangeOK thin20 4000 4040 :=
  (stitch (stitch (stitch (ofBatch line20_4000) (ofBatch line20_4004)) (stitch (ofBatch line20_4008) (stitch (ofBatch line20_4012) (ofBatch line20_4016)))) (stitch (stitch (ofBatch line20_4020) (ofBatch line20_4024)) (stitch (ofBatch line20_4028) (stitch (ofBatch line20_4032) (ofBatch line20_4036)))))

end SunPack
end

-- SunCheck20Part96
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4040 : batch thin20 4040 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4044 : batch thin20 4044 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4048 : batch thin20 4048 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4052 : batch thin20 4052 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4056 : batch thin20 4056 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4060 : batch thin20 4060 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4064 : batch thin20 4064 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4068 : batch thin20 4068 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4072 : batch thin20 4072 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4076 : batch thin20 4076 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_96 : RangeOK thin20 4040 4080 :=
  (stitch (stitch (stitch (ofBatch line20_4040) (ofBatch line20_4044)) (stitch (ofBatch line20_4048) (stitch (ofBatch line20_4052) (ofBatch line20_4056)))) (stitch (stitch (ofBatch line20_4060) (ofBatch line20_4064)) (stitch (ofBatch line20_4068) (stitch (ofBatch line20_4072) (ofBatch line20_4076)))))

end SunPack
end

-- SunCheck20Part97
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4080 : batch thin20 4080 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4084 : batch thin20 4084 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4088 : batch thin20 4088 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4092 : batch thin20 4092 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4096 : batch thin20 4096 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4100 : batch thin20 4100 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4104 : batch thin20 4104 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4108 : batch thin20 4108 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4112 : batch thin20 4112 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4116 : batch thin20 4116 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_97 : RangeOK thin20 4080 4120 :=
  (stitch (stitch (stitch (ofBatch line20_4080) (ofBatch line20_4084)) (stitch (ofBatch line20_4088) (stitch (ofBatch line20_4092) (ofBatch line20_4096)))) (stitch (stitch (ofBatch line20_4100) (ofBatch line20_4104)) (stitch (ofBatch line20_4108) (stitch (ofBatch line20_4112) (ofBatch line20_4116)))))

end SunPack
end

-- SunCheck20Part98
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line20_4120 : batch thin20 4120 2 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check20_98 : RangeOK thin20 4120 4122 :=
  (ofBatch line20_4120)

end SunPack
end

-- SunChecks20
section
namespace SunPack

theorem checked20 : RangeOK plan20 240 1440 ∧ RangeOK thin20 1440 4122 :=
  ⟨(stitch (stitch (stitch (stitch check20_1 (stitch check20_2 check20_3)) (stitch (stitch check20_4 check20_5) (stitch check20_6 check20_7))) (stitch (stitch (stitch check20_8 check20_9) (stitch check20_10 check20_11)) (stitch (stitch check20_12 check20_13) (stitch check20_14 check20_15)))) (stitch (stitch (stitch check20_16 (stitch check20_17 check20_18)) (stitch (stitch check20_19 check20_20) (stitch check20_21 check20_22))) (stitch (stitch (stitch check20_23 check20_24) (stitch check20_25 check20_26)) (stitch (stitch check20_27 check20_28) (stitch check20_29 check20_30))))),
   (stitch (stitch (stitch (stitch (stitch (stitch check20_31 check20_32) (stitch check20_33 check20_34)) (stitch (stitch check20_35 check20_36) (stitch check20_37 check20_38))) (stitch (stitch (stitch check20_39 check20_40) (stitch check20_41 check20_42)) (stitch (stitch check20_43 check20_44) (stitch check20_45 (stitch check20_46 check20_47))))) (stitch (stitch (stitch (stitch check20_48 check20_49) (stitch check20_50 check20_51)) (stitch (stitch check20_52 check20_53) (stitch check20_54 check20_55))) (stitch (stitch (stitch check20_56 check20_57) (stitch check20_58 check20_59)) (stitch (stitch check20_60 check20_61) (stitch check20_62 (stitch check20_63 check20_64)))))) (stitch (stitch (stitch (stitch (stitch check20_65 check20_66) (stitch check20_67 check20_68)) (stitch (stitch check20_69 check20_70) (stitch check20_71 check20_72))) (stitch (stitch (stitch check20_73 check20_74) (stitch check20_75 check20_76)) (stitch (stitch check20_77 check20_78) (stitch check20_79 (stitch check20_80 check20_81))))) (stitch (stitch (stitch (stitch check20_82 check20_83) (stitch check20_84 check20_85)) (stitch (stitch check20_86 check20_87) (stitch check20_88 check20_89))) (stitch (stitch (stitch check20_90 check20_91) (stitch check20_92 check20_93)) (stitch (stitch check20_94 check20_95) (stitch check20_96 (stitch check20_97 check20_98)))))))⟩

end SunPack
end

-- SunRoute20
section
namespace SunCases

theorem case20_1 : Sun20Criterion.Local 20 1 9932111872 8 := route20_1 SunPack.checked20

theorem case20_2 : Sun20Criterion.Local 20 2 19864223744 7 := route20_2 SunPack.checked20

theorem case20_3 : Sun20Criterion.Local 20 3 29796335616 7 := route20_3 SunPack.checked20

theorem case20_4 : Sun20Criterion.Local 20 4 39728447488 7 := route20_4 SunPack.checked20

theorem case20_5 : Sun20Criterion.Local 20 5 49660559360 6 := route20_5 SunPack.checked20

theorem case20_6 : Sun20Criterion.Local 20 6 59592671232 6 := route20_6 SunPack.checked20

theorem case20_7 : Sun20Criterion.Local 20 7 69524783104 6 := route20_7 SunPack.checked20

theorem case20_8 : Sun20Criterion.Local 20 8 79456894976 6 := route20_8 SunPack.checked20

theorem case20_9 : Sun20Criterion.Local 20 9 89389006848 6 := route20_9 SunPack.checked20

theorem case20_11 : Sun20Criterion.Local 20 11 109253230592 6 := route20_11 SunPack.checked20

theorem case20_12 : Sun20Criterion.Local 20 12 119185342464 6 := route20_12 SunPack.checked20

theorem case20_21 : Sun20Criterion.Local 20 21 208574349312 6 := route20_21 SunPack.checked20

theorem case20_32 : Sun20Criterion.Local 20 32 317827579904 6 := route20_32 SunPack.checked20

theorem case20_33 : Sun20Criterion.Local 20 33 327759691776 6 := route20_33 SunPack.checked20

theorem case20_64 : Sun20Criterion.Local 20 64 635655159808 6 := route20_64 SunPack.checked20

theorem case20_288 : Sun20Criterion.Local 20 288 2860448219136 5 := route20_288 SunPack.checked20

end SunCases
end

-- SunJoin20
section
namespace SunAdjust20
open SunCases

set_option maxHeartbeats 2000000 in
theorem jobs20 : Jobs 20 family20 := by
  unfold Jobs
  simp only [family20, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case20_1, case20_2, case20_3, case20_4, case20_5, case20_6, case20_7, case20_8, case20_9, case20_11, case20_12, case20_21, case20_32, case20_33, case20_64, case20_288⟩

theorem part : Covered 20 family20 0 5 := combine checked20_0 (combine checked20_1 (combine checked20_2 (combine checked20_3 (checked20_4))))

end SunAdjust20
end

open SunAdjust SunAdjust20
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n r J t hn hr cp hm pref peak lo hi
  obtain ⟨T,test⟩ := part t.val lo hi
  exact SunAdjust20.cover safe20 jobs20 hn hr cp hm pref peak
    (init_ok (Nat.add_pos_left hr _) safe20.2.2.2.2.2.2.2.1) test
