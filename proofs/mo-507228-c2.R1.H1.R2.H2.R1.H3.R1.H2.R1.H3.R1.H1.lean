import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H3_R1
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

-- SunCheck23Part01
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_256 : batch plan23 256 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_260 : batch plan23 260 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_264 : batch plan23 264 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_268 : batch plan23 268 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_272 : batch plan23 272 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_276 : batch plan23 276 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_280 : batch plan23 280 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_284 : batch plan23 284 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_288 : batch plan23 288 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_292 : batch plan23 292 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_296 : batch plan23 296 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_300 : batch plan23 300 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_1 : RangeOK plan23 256 304 :=
  (stitch (stitch (stitch (ofBatch line23_256) (stitch (ofBatch line23_260) (ofBatch line23_264))) (stitch (ofBatch line23_268) (stitch (ofBatch line23_272) (ofBatch line23_276)))) (stitch (stitch (ofBatch line23_280) (stitch (ofBatch line23_284) (ofBatch line23_288))) (stitch (ofBatch line23_292) (stitch (ofBatch line23_296) (ofBatch line23_300)))))

end SunPack
end

-- SunCheck23Part02
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_304 : batch plan23 304 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_308 : batch plan23 308 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_312 : batch plan23 312 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_316 : batch plan23 316 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_320 : batch plan23 320 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_324 : batch plan23 324 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_328 : batch plan23 328 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_332 : batch plan23 332 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_336 : batch plan23 336 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_340 : batch plan23 340 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_344 : batch plan23 344 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_348 : batch plan23 348 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_2 : RangeOK plan23 304 352 :=
  (stitch (stitch (stitch (ofBatch line23_304) (stitch (ofBatch line23_308) (ofBatch line23_312))) (stitch (ofBatch line23_316) (stitch (ofBatch line23_320) (ofBatch line23_324)))) (stitch (stitch (ofBatch line23_328) (stitch (ofBatch line23_332) (ofBatch line23_336))) (stitch (ofBatch line23_340) (stitch (ofBatch line23_344) (ofBatch line23_348)))))

end SunPack
end

-- SunCheck23Part03
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_352 : batch plan23 352 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_356 : batch plan23 356 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_360 : batch plan23 360 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_364 : batch plan23 364 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_368 : batch plan23 368 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_372 : batch plan23 372 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_376 : batch plan23 376 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_380 : batch plan23 380 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_384 : batch plan23 384 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_388 : batch plan23 388 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_392 : batch plan23 392 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_396 : batch plan23 396 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_3 : RangeOK plan23 352 400 :=
  (stitch (stitch (stitch (ofBatch line23_352) (stitch (ofBatch line23_356) (ofBatch line23_360))) (stitch (ofBatch line23_364) (stitch (ofBatch line23_368) (ofBatch line23_372)))) (stitch (stitch (ofBatch line23_376) (stitch (ofBatch line23_380) (ofBatch line23_384))) (stitch (ofBatch line23_388) (stitch (ofBatch line23_392) (ofBatch line23_396)))))

end SunPack
end

-- SunCheck23Part04
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_400 : batch plan23 400 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_404 : batch plan23 404 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_408 : batch plan23 408 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_412 : batch plan23 412 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_416 : batch plan23 416 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_420 : batch plan23 420 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_424 : batch plan23 424 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_428 : batch plan23 428 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_432 : batch plan23 432 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_436 : batch plan23 436 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_440 : batch plan23 440 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_444 : batch plan23 444 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_4 : RangeOK plan23 400 448 :=
  (stitch (stitch (stitch (ofBatch line23_400) (stitch (ofBatch line23_404) (ofBatch line23_408))) (stitch (ofBatch line23_412) (stitch (ofBatch line23_416) (ofBatch line23_420)))) (stitch (stitch (ofBatch line23_424) (stitch (ofBatch line23_428) (ofBatch line23_432))) (stitch (ofBatch line23_436) (stitch (ofBatch line23_440) (ofBatch line23_444)))))

end SunPack
end

-- SunCheck23Part05
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_448 : batch plan23 448 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_452 : batch plan23 452 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_456 : batch plan23 456 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_460 : batch plan23 460 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_464 : batch plan23 464 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_468 : batch plan23 468 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_472 : batch plan23 472 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_476 : batch plan23 476 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_480 : batch plan23 480 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_484 : batch plan23 484 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_488 : batch plan23 488 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_492 : batch plan23 492 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_5 : RangeOK plan23 448 496 :=
  (stitch (stitch (stitch (ofBatch line23_448) (stitch (ofBatch line23_452) (ofBatch line23_456))) (stitch (ofBatch line23_460) (stitch (ofBatch line23_464) (ofBatch line23_468)))) (stitch (stitch (ofBatch line23_472) (stitch (ofBatch line23_476) (ofBatch line23_480))) (stitch (ofBatch line23_484) (stitch (ofBatch line23_488) (ofBatch line23_492)))))

end SunPack
end

-- SunCheck23Part06
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_496 : batch plan23 496 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_500 : batch plan23 500 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_504 : batch plan23 504 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_508 : batch plan23 508 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_512 : batch plan23 512 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_516 : batch plan23 516 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_520 : batch plan23 520 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_524 : batch plan23 524 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_528 : batch plan23 528 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_532 : batch plan23 532 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_536 : batch plan23 536 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_540 : batch plan23 540 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_6 : RangeOK plan23 496 544 :=
  (stitch (stitch (stitch (ofBatch line23_496) (stitch (ofBatch line23_500) (ofBatch line23_504))) (stitch (ofBatch line23_508) (stitch (ofBatch line23_512) (ofBatch line23_516)))) (stitch (stitch (ofBatch line23_520) (stitch (ofBatch line23_524) (ofBatch line23_528))) (stitch (ofBatch line23_532) (stitch (ofBatch line23_536) (ofBatch line23_540)))))

end SunPack
end

-- SunCheck23Part07
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_544 : batch plan23 544 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_548 : batch plan23 548 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_552 : batch plan23 552 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_556 : batch plan23 556 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_560 : batch plan23 560 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_564 : batch plan23 564 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_568 : batch plan23 568 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_572 : batch plan23 572 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_576 : batch plan23 576 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_580 : batch plan23 580 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_584 : batch plan23 584 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_588 : batch plan23 588 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_7 : RangeOK plan23 544 592 :=
  (stitch (stitch (stitch (ofBatch line23_544) (stitch (ofBatch line23_548) (ofBatch line23_552))) (stitch (ofBatch line23_556) (stitch (ofBatch line23_560) (ofBatch line23_564)))) (stitch (stitch (ofBatch line23_568) (stitch (ofBatch line23_572) (ofBatch line23_576))) (stitch (ofBatch line23_580) (stitch (ofBatch line23_584) (ofBatch line23_588)))))

end SunPack
end

-- SunCheck23Part08
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_592 : batch plan23 592 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_596 : batch plan23 596 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_600 : batch plan23 600 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_604 : batch plan23 604 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_608 : batch plan23 608 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_612 : batch plan23 612 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_616 : batch plan23 616 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_620 : batch plan23 620 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_624 : batch plan23 624 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_628 : batch plan23 628 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_632 : batch plan23 632 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_636 : batch plan23 636 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_8 : RangeOK plan23 592 640 :=
  (stitch (stitch (stitch (ofBatch line23_592) (stitch (ofBatch line23_596) (ofBatch line23_600))) (stitch (ofBatch line23_604) (stitch (ofBatch line23_608) (ofBatch line23_612)))) (stitch (stitch (ofBatch line23_616) (stitch (ofBatch line23_620) (ofBatch line23_624))) (stitch (ofBatch line23_628) (stitch (ofBatch line23_632) (ofBatch line23_636)))))

end SunPack
end

-- SunCheck23Part09
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_640 : batch plan23 640 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_644 : batch plan23 644 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_648 : batch plan23 648 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_652 : batch plan23 652 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_656 : batch plan23 656 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_660 : batch plan23 660 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_664 : batch plan23 664 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_668 : batch plan23 668 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_672 : batch plan23 672 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_676 : batch plan23 676 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_680 : batch plan23 680 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_684 : batch plan23 684 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_9 : RangeOK plan23 640 688 :=
  (stitch (stitch (stitch (ofBatch line23_640) (stitch (ofBatch line23_644) (ofBatch line23_648))) (stitch (ofBatch line23_652) (stitch (ofBatch line23_656) (ofBatch line23_660)))) (stitch (stitch (ofBatch line23_664) (stitch (ofBatch line23_668) (ofBatch line23_672))) (stitch (ofBatch line23_676) (stitch (ofBatch line23_680) (ofBatch line23_684)))))

end SunPack
end

-- SunCheck23Part10
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_688 : batch plan23 688 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_692 : batch plan23 692 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_696 : batch plan23 696 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_700 : batch plan23 700 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_704 : batch plan23 704 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_708 : batch plan23 708 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_712 : batch plan23 712 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_716 : batch plan23 716 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_720 : batch plan23 720 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_724 : batch plan23 724 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_728 : batch plan23 728 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_732 : batch plan23 732 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_10 : RangeOK plan23 688 736 :=
  (stitch (stitch (stitch (ofBatch line23_688) (stitch (ofBatch line23_692) (ofBatch line23_696))) (stitch (ofBatch line23_700) (stitch (ofBatch line23_704) (ofBatch line23_708)))) (stitch (stitch (ofBatch line23_712) (stitch (ofBatch line23_716) (ofBatch line23_720))) (stitch (ofBatch line23_724) (stitch (ofBatch line23_728) (ofBatch line23_732)))))

end SunPack
end

-- SunCheck23Part11
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_736 : batch plan23 736 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_740 : batch plan23 740 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_744 : batch plan23 744 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_748 : batch plan23 748 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_752 : batch plan23 752 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_756 : batch plan23 756 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_760 : batch plan23 760 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_764 : batch plan23 764 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_768 : batch plan23 768 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_772 : batch plan23 772 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_776 : batch plan23 776 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_780 : batch plan23 780 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_11 : RangeOK plan23 736 784 :=
  (stitch (stitch (stitch (ofBatch line23_736) (stitch (ofBatch line23_740) (ofBatch line23_744))) (stitch (ofBatch line23_748) (stitch (ofBatch line23_752) (ofBatch line23_756)))) (stitch (stitch (ofBatch line23_760) (stitch (ofBatch line23_764) (ofBatch line23_768))) (stitch (ofBatch line23_772) (stitch (ofBatch line23_776) (ofBatch line23_780)))))

end SunPack
end

-- SunCheck23Part12
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_784 : batch plan23 784 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_788 : batch plan23 788 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_792 : batch plan23 792 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_796 : batch plan23 796 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_800 : batch plan23 800 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_804 : batch plan23 804 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_808 : batch plan23 808 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_812 : batch plan23 812 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_816 : batch plan23 816 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_820 : batch plan23 820 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_824 : batch plan23 824 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_828 : batch plan23 828 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_12 : RangeOK plan23 784 832 :=
  (stitch (stitch (stitch (ofBatch line23_784) (stitch (ofBatch line23_788) (ofBatch line23_792))) (stitch (ofBatch line23_796) (stitch (ofBatch line23_800) (ofBatch line23_804)))) (stitch (stitch (ofBatch line23_808) (stitch (ofBatch line23_812) (ofBatch line23_816))) (stitch (ofBatch line23_820) (stitch (ofBatch line23_824) (ofBatch line23_828)))))

end SunPack
end

-- SunCheck23Part13
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_832 : batch plan23 832 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_836 : batch plan23 836 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_840 : batch plan23 840 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_844 : batch plan23 844 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_848 : batch plan23 848 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_852 : batch plan23 852 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_856 : batch plan23 856 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_860 : batch plan23 860 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_864 : batch plan23 864 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_868 : batch plan23 868 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_872 : batch plan23 872 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_876 : batch plan23 876 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_13 : RangeOK plan23 832 880 :=
  (stitch (stitch (stitch (ofBatch line23_832) (stitch (ofBatch line23_836) (ofBatch line23_840))) (stitch (ofBatch line23_844) (stitch (ofBatch line23_848) (ofBatch line23_852)))) (stitch (stitch (ofBatch line23_856) (stitch (ofBatch line23_860) (ofBatch line23_864))) (stitch (ofBatch line23_868) (stitch (ofBatch line23_872) (ofBatch line23_876)))))

end SunPack
end

-- SunCheck23Part14
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_880 : batch plan23 880 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_884 : batch plan23 884 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_888 : batch plan23 888 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_892 : batch plan23 892 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_896 : batch plan23 896 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_900 : batch plan23 900 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_904 : batch plan23 904 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_908 : batch plan23 908 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_912 : batch plan23 912 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_916 : batch plan23 916 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_920 : batch plan23 920 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_924 : batch plan23 924 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_14 : RangeOK plan23 880 928 :=
  (stitch (stitch (stitch (ofBatch line23_880) (stitch (ofBatch line23_884) (ofBatch line23_888))) (stitch (ofBatch line23_892) (stitch (ofBatch line23_896) (ofBatch line23_900)))) (stitch (stitch (ofBatch line23_904) (stitch (ofBatch line23_908) (ofBatch line23_912))) (stitch (ofBatch line23_916) (stitch (ofBatch line23_920) (ofBatch line23_924)))))

end SunPack
end

-- SunCheck23Part15
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_928 : batch plan23 928 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_932 : batch plan23 932 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_936 : batch plan23 936 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_940 : batch plan23 940 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_944 : batch plan23 944 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_948 : batch plan23 948 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_952 : batch plan23 952 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_956 : batch plan23 956 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_960 : batch plan23 960 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_964 : batch plan23 964 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_968 : batch plan23 968 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_972 : batch plan23 972 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_15 : RangeOK plan23 928 976 :=
  (stitch (stitch (stitch (ofBatch line23_928) (stitch (ofBatch line23_932) (ofBatch line23_936))) (stitch (ofBatch line23_940) (stitch (ofBatch line23_944) (ofBatch line23_948)))) (stitch (stitch (ofBatch line23_952) (stitch (ofBatch line23_956) (ofBatch line23_960))) (stitch (ofBatch line23_964) (stitch (ofBatch line23_968) (ofBatch line23_972)))))

end SunPack
end

-- SunCheck23Part16
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_976 : batch plan23 976 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_980 : batch plan23 980 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_984 : batch plan23 984 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_988 : batch plan23 988 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_992 : batch plan23 992 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_996 : batch plan23 996 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1000 : batch plan23 1000 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1004 : batch plan23 1004 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1008 : batch plan23 1008 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1012 : batch plan23 1012 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1016 : batch plan23 1016 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1020 : batch plan23 1020 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_16 : RangeOK plan23 976 1024 :=
  (stitch (stitch (stitch (ofBatch line23_976) (stitch (ofBatch line23_980) (ofBatch line23_984))) (stitch (ofBatch line23_988) (stitch (ofBatch line23_992) (ofBatch line23_996)))) (stitch (stitch (ofBatch line23_1000) (stitch (ofBatch line23_1004) (ofBatch line23_1008))) (stitch (ofBatch line23_1012) (stitch (ofBatch line23_1016) (ofBatch line23_1020)))))

end SunPack
end

-- SunCheck23Part17
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1024 : batch plan23 1024 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1028 : batch plan23 1028 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1032 : batch plan23 1032 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1036 : batch plan23 1036 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1040 : batch plan23 1040 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1044 : batch plan23 1044 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1048 : batch plan23 1048 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1052 : batch plan23 1052 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1056 : batch plan23 1056 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1060 : batch plan23 1060 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1064 : batch plan23 1064 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1068 : batch plan23 1068 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_17 : RangeOK plan23 1024 1072 :=
  (stitch (stitch (stitch (ofBatch line23_1024) (stitch (ofBatch line23_1028) (ofBatch line23_1032))) (stitch (ofBatch line23_1036) (stitch (ofBatch line23_1040) (ofBatch line23_1044)))) (stitch (stitch (ofBatch line23_1048) (stitch (ofBatch line23_1052) (ofBatch line23_1056))) (stitch (ofBatch line23_1060) (stitch (ofBatch line23_1064) (ofBatch line23_1068)))))

end SunPack
end

-- SunCheck23Part18
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1072 : batch plan23 1072 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1076 : batch plan23 1076 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1080 : batch plan23 1080 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1084 : batch plan23 1084 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1088 : batch plan23 1088 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1092 : batch plan23 1092 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1096 : batch plan23 1096 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1100 : batch plan23 1100 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1104 : batch plan23 1104 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1108 : batch plan23 1108 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1112 : batch plan23 1112 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1116 : batch plan23 1116 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_18 : RangeOK plan23 1072 1120 :=
  (stitch (stitch (stitch (ofBatch line23_1072) (stitch (ofBatch line23_1076) (ofBatch line23_1080))) (stitch (ofBatch line23_1084) (stitch (ofBatch line23_1088) (ofBatch line23_1092)))) (stitch (stitch (ofBatch line23_1096) (stitch (ofBatch line23_1100) (ofBatch line23_1104))) (stitch (ofBatch line23_1108) (stitch (ofBatch line23_1112) (ofBatch line23_1116)))))

end SunPack
end

-- SunCheck23Part19
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1120 : batch plan23 1120 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1124 : batch plan23 1124 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1128 : batch plan23 1128 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1132 : batch plan23 1132 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1136 : batch plan23 1136 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1140 : batch plan23 1140 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1144 : batch plan23 1144 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1148 : batch plan23 1148 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1152 : batch plan23 1152 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1156 : batch plan23 1156 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1160 : batch plan23 1160 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1164 : batch plan23 1164 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_19 : RangeOK plan23 1120 1168 :=
  (stitch (stitch (stitch (ofBatch line23_1120) (stitch (ofBatch line23_1124) (ofBatch line23_1128))) (stitch (ofBatch line23_1132) (stitch (ofBatch line23_1136) (ofBatch line23_1140)))) (stitch (stitch (ofBatch line23_1144) (stitch (ofBatch line23_1148) (ofBatch line23_1152))) (stitch (ofBatch line23_1156) (stitch (ofBatch line23_1160) (ofBatch line23_1164)))))

end SunPack
end

-- SunCheck23Part20
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1168 : batch plan23 1168 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1172 : batch plan23 1172 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1176 : batch plan23 1176 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1180 : batch plan23 1180 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1184 : batch plan23 1184 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1188 : batch plan23 1188 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1192 : batch plan23 1192 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1196 : batch plan23 1196 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1200 : batch plan23 1200 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1204 : batch plan23 1204 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1208 : batch plan23 1208 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1212 : batch plan23 1212 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_20 : RangeOK plan23 1168 1216 :=
  (stitch (stitch (stitch (ofBatch line23_1168) (stitch (ofBatch line23_1172) (ofBatch line23_1176))) (stitch (ofBatch line23_1180) (stitch (ofBatch line23_1184) (ofBatch line23_1188)))) (stitch (stitch (ofBatch line23_1192) (stitch (ofBatch line23_1196) (ofBatch line23_1200))) (stitch (ofBatch line23_1204) (stitch (ofBatch line23_1208) (ofBatch line23_1212)))))

end SunPack
end

-- SunCheck23Part21
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1216 : batch plan23 1216 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1220 : batch plan23 1220 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1224 : batch plan23 1224 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1228 : batch plan23 1228 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1232 : batch plan23 1232 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1236 : batch plan23 1236 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1240 : batch plan23 1240 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1244 : batch plan23 1244 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1248 : batch plan23 1248 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1252 : batch plan23 1252 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1256 : batch plan23 1256 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1260 : batch plan23 1260 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_21 : RangeOK plan23 1216 1264 :=
  (stitch (stitch (stitch (ofBatch line23_1216) (stitch (ofBatch line23_1220) (ofBatch line23_1224))) (stitch (ofBatch line23_1228) (stitch (ofBatch line23_1232) (ofBatch line23_1236)))) (stitch (stitch (ofBatch line23_1240) (stitch (ofBatch line23_1244) (ofBatch line23_1248))) (stitch (ofBatch line23_1252) (stitch (ofBatch line23_1256) (ofBatch line23_1260)))))

end SunPack
end

-- SunCheck23Part22
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1264 : batch plan23 1264 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1268 : batch plan23 1268 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1272 : batch plan23 1272 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1276 : batch plan23 1276 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1280 : batch plan23 1280 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1284 : batch plan23 1284 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1288 : batch plan23 1288 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1292 : batch plan23 1292 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1296 : batch plan23 1296 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1300 : batch plan23 1300 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1304 : batch plan23 1304 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1308 : batch plan23 1308 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_22 : RangeOK plan23 1264 1312 :=
  (stitch (stitch (stitch (ofBatch line23_1264) (stitch (ofBatch line23_1268) (ofBatch line23_1272))) (stitch (ofBatch line23_1276) (stitch (ofBatch line23_1280) (ofBatch line23_1284)))) (stitch (stitch (ofBatch line23_1288) (stitch (ofBatch line23_1292) (ofBatch line23_1296))) (stitch (ofBatch line23_1300) (stitch (ofBatch line23_1304) (ofBatch line23_1308)))))

end SunPack
end

-- SunCheck23Part23
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1312 : batch plan23 1312 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1316 : batch plan23 1316 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1320 : batch plan23 1320 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1324 : batch plan23 1324 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1328 : batch plan23 1328 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1332 : batch plan23 1332 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1336 : batch plan23 1336 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1340 : batch plan23 1340 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1344 : batch plan23 1344 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1348 : batch plan23 1348 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1352 : batch plan23 1352 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1356 : batch plan23 1356 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_23 : RangeOK plan23 1312 1360 :=
  (stitch (stitch (stitch (ofBatch line23_1312) (stitch (ofBatch line23_1316) (ofBatch line23_1320))) (stitch (ofBatch line23_1324) (stitch (ofBatch line23_1328) (ofBatch line23_1332)))) (stitch (stitch (ofBatch line23_1336) (stitch (ofBatch line23_1340) (ofBatch line23_1344))) (stitch (ofBatch line23_1348) (stitch (ofBatch line23_1352) (ofBatch line23_1356)))))

end SunPack
end

-- SunCheck23Part24
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1360 : batch plan23 1360 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1364 : batch plan23 1364 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1368 : batch plan23 1368 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1372 : batch plan23 1372 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1376 : batch plan23 1376 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1380 : batch plan23 1380 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1384 : batch plan23 1384 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1388 : batch plan23 1388 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1392 : batch plan23 1392 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1396 : batch plan23 1396 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1400 : batch plan23 1400 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1404 : batch plan23 1404 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_24 : RangeOK plan23 1360 1408 :=
  (stitch (stitch (stitch (ofBatch line23_1360) (stitch (ofBatch line23_1364) (ofBatch line23_1368))) (stitch (ofBatch line23_1372) (stitch (ofBatch line23_1376) (ofBatch line23_1380)))) (stitch (stitch (ofBatch line23_1384) (stitch (ofBatch line23_1388) (ofBatch line23_1392))) (stitch (ofBatch line23_1396) (stitch (ofBatch line23_1400) (ofBatch line23_1404)))))

end SunPack
end

-- SunCheck23Part25
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1408 : batch plan23 1408 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1412 : batch plan23 1412 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1416 : batch plan23 1416 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1420 : batch plan23 1420 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1424 : batch plan23 1424 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1428 : batch plan23 1428 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1432 : batch plan23 1432 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1436 : batch plan23 1436 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1440 : batch plan23 1440 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1444 : batch plan23 1444 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1448 : batch plan23 1448 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1452 : batch plan23 1452 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_25 : RangeOK plan23 1408 1456 :=
  (stitch (stitch (stitch (ofBatch line23_1408) (stitch (ofBatch line23_1412) (ofBatch line23_1416))) (stitch (ofBatch line23_1420) (stitch (ofBatch line23_1424) (ofBatch line23_1428)))) (stitch (stitch (ofBatch line23_1432) (stitch (ofBatch line23_1436) (ofBatch line23_1440))) (stitch (ofBatch line23_1444) (stitch (ofBatch line23_1448) (ofBatch line23_1452)))))

end SunPack
end

-- SunCheck23Part26
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1456 : batch plan23 1456 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1460 : batch plan23 1460 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1464 : batch plan23 1464 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1468 : batch plan23 1468 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1472 : batch plan23 1472 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1476 : batch plan23 1476 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1480 : batch plan23 1480 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1484 : batch plan23 1484 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1488 : batch plan23 1488 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1492 : batch plan23 1492 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1496 : batch plan23 1496 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1500 : batch plan23 1500 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_26 : RangeOK plan23 1456 1504 :=
  (stitch (stitch (stitch (ofBatch line23_1456) (stitch (ofBatch line23_1460) (ofBatch line23_1464))) (stitch (ofBatch line23_1468) (stitch (ofBatch line23_1472) (ofBatch line23_1476)))) (stitch (stitch (ofBatch line23_1480) (stitch (ofBatch line23_1484) (ofBatch line23_1488))) (stitch (ofBatch line23_1492) (stitch (ofBatch line23_1496) (ofBatch line23_1500)))))

end SunPack
end

-- SunCheck23Part27
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1504 : batch plan23 1504 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1508 : batch plan23 1508 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1512 : batch plan23 1512 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1516 : batch plan23 1516 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1520 : batch plan23 1520 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1524 : batch plan23 1524 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1528 : batch plan23 1528 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1532 : batch plan23 1532 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1536 : batch plan23 1536 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1540 : batch plan23 1540 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1544 : batch plan23 1544 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1548 : batch plan23 1548 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_27 : RangeOK plan23 1504 1552 :=
  (stitch (stitch (stitch (ofBatch line23_1504) (stitch (ofBatch line23_1508) (ofBatch line23_1512))) (stitch (ofBatch line23_1516) (stitch (ofBatch line23_1520) (ofBatch line23_1524)))) (stitch (stitch (ofBatch line23_1528) (stitch (ofBatch line23_1532) (ofBatch line23_1536))) (stitch (ofBatch line23_1540) (stitch (ofBatch line23_1544) (ofBatch line23_1548)))))

end SunPack
end

-- SunCheck23Part28
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1552 : batch plan23 1552 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1556 : batch plan23 1556 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1560 : batch plan23 1560 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1564 : batch plan23 1564 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1568 : batch plan23 1568 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1572 : batch plan23 1572 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1576 : batch plan23 1576 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1580 : batch plan23 1580 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1584 : batch plan23 1584 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1588 : batch plan23 1588 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1592 : batch plan23 1592 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1596 : batch plan23 1596 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_28 : RangeOK plan23 1552 1600 :=
  (stitch (stitch (stitch (ofBatch line23_1552) (stitch (ofBatch line23_1556) (ofBatch line23_1560))) (stitch (ofBatch line23_1564) (stitch (ofBatch line23_1568) (ofBatch line23_1572)))) (stitch (stitch (ofBatch line23_1576) (stitch (ofBatch line23_1580) (ofBatch line23_1584))) (stitch (ofBatch line23_1588) (stitch (ofBatch line23_1592) (ofBatch line23_1596)))))

end SunPack
end

-- SunCheck23Part29
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1600 : batch plan23 1600 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1604 : batch plan23 1604 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1608 : batch plan23 1608 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1612 : batch plan23 1612 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1616 : batch plan23 1616 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1620 : batch plan23 1620 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1624 : batch plan23 1624 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1628 : batch plan23 1628 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1632 : batch plan23 1632 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1636 : batch plan23 1636 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1640 : batch plan23 1640 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1644 : batch plan23 1644 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_29 : RangeOK plan23 1600 1648 :=
  (stitch (stitch (stitch (ofBatch line23_1600) (stitch (ofBatch line23_1604) (ofBatch line23_1608))) (stitch (ofBatch line23_1612) (stitch (ofBatch line23_1616) (ofBatch line23_1620)))) (stitch (stitch (ofBatch line23_1624) (stitch (ofBatch line23_1628) (ofBatch line23_1632))) (stitch (ofBatch line23_1636) (stitch (ofBatch line23_1640) (ofBatch line23_1644)))))

end SunPack
end

-- SunCheck23Part30
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1648 : batch plan23 1648 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1652 : batch plan23 1652 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1656 : batch plan23 1656 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1660 : batch plan23 1660 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1664 : batch plan23 1664 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1668 : batch plan23 1668 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1672 : batch plan23 1672 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1676 : batch plan23 1676 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1680 : batch plan23 1680 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1684 : batch plan23 1684 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1688 : batch plan23 1688 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1692 : batch plan23 1692 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_30 : RangeOK plan23 1648 1696 :=
  (stitch (stitch (stitch (ofBatch line23_1648) (stitch (ofBatch line23_1652) (ofBatch line23_1656))) (stitch (ofBatch line23_1660) (stitch (ofBatch line23_1664) (ofBatch line23_1668)))) (stitch (stitch (ofBatch line23_1672) (stitch (ofBatch line23_1676) (ofBatch line23_1680))) (stitch (ofBatch line23_1684) (stitch (ofBatch line23_1688) (ofBatch line23_1692)))))

end SunPack
end

-- SunCheck23Part31
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1696 : batch plan23 1696 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1700 : batch plan23 1700 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1704 : batch plan23 1704 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1708 : batch plan23 1708 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1712 : batch plan23 1712 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1716 : batch plan23 1716 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1720 : batch plan23 1720 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1724 : batch plan23 1724 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1728 : batch plan23 1728 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1732 : batch plan23 1732 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1736 : batch plan23 1736 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1740 : batch plan23 1740 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_31 : RangeOK plan23 1696 1744 :=
  (stitch (stitch (stitch (ofBatch line23_1696) (stitch (ofBatch line23_1700) (ofBatch line23_1704))) (stitch (ofBatch line23_1708) (stitch (ofBatch line23_1712) (ofBatch line23_1716)))) (stitch (stitch (ofBatch line23_1720) (stitch (ofBatch line23_1724) (ofBatch line23_1728))) (stitch (ofBatch line23_1732) (stitch (ofBatch line23_1736) (ofBatch line23_1740)))))

end SunPack
end

-- SunCheck23Part32
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1744 : batch plan23 1744 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1748 : batch plan23 1748 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1752 : batch plan23 1752 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1756 : batch plan23 1756 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1760 : batch plan23 1760 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1764 : batch plan23 1764 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1768 : batch plan23 1768 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1772 : batch plan23 1772 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1776 : batch plan23 1776 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1780 : batch plan23 1780 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1784 : batch plan23 1784 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line23_1788 : batch plan23 1788 2 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check23_32 : RangeOK plan23 1744 1790 :=
  (stitch (stitch (stitch (ofBatch line23_1744) (stitch (ofBatch line23_1748) (ofBatch line23_1752))) (stitch (ofBatch line23_1756) (stitch (ofBatch line23_1760) (ofBatch line23_1764)))) (stitch (stitch (ofBatch line23_1768) (stitch (ofBatch line23_1772) (ofBatch line23_1776))) (stitch (ofBatch line23_1780) (stitch (ofBatch line23_1784) (ofBatch line23_1788)))))

end SunPack
end

-- SunChecks23
section
namespace SunPack

theorem checked23 : RangeOK plan23 256 1790 :=
  (stitch (stitch (stitch (stitch (stitch check23_1 check23_2) (stitch check23_3 check23_4)) (stitch (stitch check23_5 check23_6) (stitch check23_7 check23_8))) (stitch (stitch (stitch check23_9 check23_10) (stitch check23_11 check23_12)) (stitch (stitch check23_13 check23_14) (stitch check23_15 check23_16)))) (stitch (stitch (stitch (stitch check23_17 check23_18) (stitch check23_19 check23_20)) (stitch (stitch check23_21 check23_22) (stitch check23_23 check23_24))) (stitch (stitch (stitch check23_25 check23_26) (stitch check23_27 check23_28)) (stitch (stitch check23_29 check23_30) (stitch check23_31 check23_32)))))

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

-- Sun21Criterion
section
namespace SunMiddle
open SunBlock SunTotals

def Layout21 (k S W e C Z : ℕ) (paid : List ℕ) : Prop :=
  ∀ {n r : ℕ} {fixed : List Row}, fixed.map Prod.fst = paid →
    0 < r → S ≤ (k-1).factorial →
    (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i) →
    Protected k r fixed →
    Centered (k-1) C Z fixed → Close (k-1) n r S W e → Block k n (SunExact.G k)

theorem chooseBlock21 {k n r S W e C Z : ℕ} {fixed : List Row}
    (hr : 0 < r) (small : S ≤ (k-1).factorial)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (guarded : Protected k r fixed)
    (center : Centered (k-1) C Z fixed) (near : Close (k-1) n r S W e)
    (layout : Layout21 k S W e C Z (fixed.map Prod.fst)) : Block k n (SunExact.G k) :=
  layout rfl hr small already guarded center near

end SunMiddle

namespace Sun21Criterion
open SunMiddle SunAffine

set_option maxHeartbeats 1800000 in
def lam (_k m : ℕ) : ℕ :=
  if m=1 then 80 else if m ≤ 4 then 71 else if m ≤ 16 then 80 else if m ≤ 32 then 86 else 61

set_option maxHeartbeats 1800000 in
def twiceQ (_k m : ℕ) : ℕ :=
  if m=1 then 86 else if m ≤ 4 then 85 else if m ≤ 16 then 86 else if m ≤ 32 then 89 else 83

set_option maxHeartbeats 1800000 in
def A (k m S e C Z : ℕ) : Prop :=
  100*C + lam k m*S ≤ 100*S ∧
  100*(e*S+m*Z) + m*(100-twiceQ k m)*(k-1)*C ≤ m*(100-twiceQ k m)*(k-1)*S

set_option maxHeartbeats 1800000 in
def Local (k m S P : ℕ) : Prop :=
  ∀ {e C Z : ℕ} {paid : List ℕ}, 0 < m →
    A k m S e (fullMass k C) (fullSkew k Z) →
    paid.Nodup → (∀ i ∈ paid, i < k) → paid.length ≤ P →
    Layout21 k S m e C Z paid

set_option maxHeartbeats 1800000 in
theorem layout {k m S P e C Z : ℕ} {paid : List ℕ}
    (hm : 0 < m) (h : A k m S e (fullMass k C) (fullSkew k Z))
    (cert : Local k m S P)
    (nd : paid.Nodup) (bd : ∀ i ∈ paid, i<k) (few : paid.length ≤ P) :
    Layout21 k S m e C Z paid := cert hm h nd bd few

end Sun21Criterion
end

-- SunPolicy21
section
namespace SunAdjust21
open SunAdjust
open SunStart SunMiddle Sun21Criterion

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
  A k m (m*z.S) e (fullMass k (c+E)) (fullSkew k (deviation (k-1) i*c+(k-1)*E))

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
  exact chooseBlock21 hr lim (fixed_goods J) (protected_rows mx) ready near
    (Sun21Criterion.layout hm enough cert nd valid length)

end SunAdjust21
end

-- SunJump21
section
namespace SunAdjust21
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

end SunAdjust21
end

-- SunFamily21
section
namespace SunAdjust21
open SunAdjust

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
def family21 : Family := ⟨34359738368,8,1559776268,2097152,62,[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],[(1, 8), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7), (7, 7), (8, 7), (9, 7), (10, 7), (11, 7), (12, 7), (13, 7), (14, 7), (15, 7), (16, 7), (17, 7), (18, 7), (21, 7), (32, 7), (33, 6), (42, 6), (49, 6), (64, 6), (72, 6), (77, 6), (128, 6), (1024, 5), (1152, 5)]⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem safe21 : Safe 21 family21 := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
def Pass (i : ℕ) (xs : List Cell) : Prop :=
  ∃ t, testTree 21 family21 i t xs = true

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
theorem sole {i : ℕ} (a : Pass i (start family21.fields)) :
    Covered 21 family21 i (i+1) := by
  intro j l u
  have e : j = i := by omega
  exact e.symm ▸ a

end SunAdjust21
end

-- SunCase21P00
section
namespace SunAdjust21
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0L := (start family21.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0L : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 77 10 6))))))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 21 10 7)))))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 10 7))) (.test 11 2 (.test 13 1 .keep (.move 49 10 6)) (.test 13 1 (.test 17 1 .keep (.move 11 10 7)) (.move 11 10 7)))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 8 7)) (.test 11 2 (.test 13 1 .keep (.move 7 9 7)) (.move 3 7 7))))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 17 9 7))) (.test 17 1 .keep (.move 5 8 7))) (.test 11 2 (.test 13 1 (.test 17 1 .keep (.move 5 8 7)) (.move 5 8 7)) (.test 13 1 (.test 17 1 .keep (.move 5 8 7)) (.move 5 8 7)))) (.test 7 2 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 5 8 7)) (.move 5 8 7)) (.move 11 9 7)) (.move 7 9 7))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 10 7))) (.test 11 2 (.test 13 1 .keep (.move 21 10 7)) (.move 33 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 8 7)) (.move 3 7 7)))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 3 7 7))) (.test 17 1 .keep (.move 5 8 7))) (.test 11 2 (.test 13 1 (.test 17 1 .keep (.move 3 7 7)) (.move 5 8 7)) (.move 33 10 6))) (.test 7 2 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 5 8 7)) (.move 5 8 7)) (.move 11 9 7)) (.move 7 9 7))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 9 10 7))) (.test 11 2 (.test 13 1 .keep (.move 9 10 7)) (.move 33 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 8 7)) (.move 3 7 7)))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 3 7 7))) (.test 17 1 .keep (.move 5 8 7))) (.test 11 2 (.test 13 1 (.test 17 1 .keep (.move 3 7 7)) (.move 5 8 7)) (.move 33 10 6))) (.move 9 9 7))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0L : Pass 0 x0L :=
  ⟨t0L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0R := (start family21.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RL := x0R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 9 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 9 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move 21 10 7)) (.test 5 2 (.move 15 10 7) (.move 2 5 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 2 5 7)))))))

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
private def t0RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 10 10 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 18 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 15 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 2 5 7))) (.move 6 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 4 7 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 4 7 7)))))))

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
private def t0RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 9 9 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 16 9 7)))))))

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
private def t0RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 8 7))) (.move 8 9 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 32 10 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 32 10 7)))))))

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
private def t0RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 16 10 7)) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.move 16 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 8 7))) (.move 8 9 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 32 10 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 32 10 7)))))))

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
private def t0RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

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
private def t0RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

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
private def t0RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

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
private def t0RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RRRRRRRRRL : Pass 0 x0RRRRRRRRRL :=
  ⟨t0RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x0RRRRRRRRRR := x0RRRRRRRRR.map (refineCell 2 13 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t0RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5)))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h0RRRRRRRRRR : Pass 0 x0RRRRRRRRRR :=
  ⟨t0RRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked21_0 : Covered 21 family21 0 1 :=
  sole (branch 2 4 h0L (branch 2 5 h0RL (branch 2 6 h0RRL (branch 2 7 h0RRRL (branch 2 8 h0RRRRL (branch 2 9 h0RRRRRL (branch 2 10 h0RRRRRRL (branch 2 11 h0RRRRRRRL (branch 2 12 h0RRRRRRRRL (branch 2 13 h0RRRRRRRRRL h0RRRRRRRRRR))))))))))

end SunAdjust21
end

-- SunCase21P01
section
namespace SunAdjust21
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1L := (start family21.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 10 7))) (.test 11 2 (.test 13 1 .keep (.move 49 10 6)) (.test 13 1 .keep (.move 11 10 7)))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 8 7)) (.test 11 2 (.test 13 1 .keep (.move 7 9 7)) (.move 3 7 7))))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 5 8 7))) (.test 11 2 (.test 13 1 .keep (.move 5 8 7)) (.test 13 1 (.test 17 1 .keep (.move 5 8 7)) (.move 5 8 7)))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 5 8 7)) (.move 11 9 7)) (.move 7 9 7))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 10 7))) (.test 11 2 (.test 13 1 .keep (.move 21 10 7)) (.move 33 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 8 7)) (.move 3 7 7)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 5 8 7))) (.test 11 2 (.test 13 1 .keep (.move 5 8 7)) (.move 33 10 6))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 5 8 7)) (.move 11 9 7)) (.move 7 9 7))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 9 9 7))) (.test 11 2 (.test 13 1 .keep (.move 9 10 7)) (.move 33 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 8 7)) (.move 3 7 7)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 5 8 7))) (.test 11 2 (.test 13 1 .keep (.move 5 8 7)) (.move 33 10 6))) (.move 9 9 7))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1L : Pass 1 x1L :=
  ⟨t1L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1R := (start family21.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RL := x1R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move 21 10 7)) (.test 5 2 (.move 15 10 7) (.move 2 6 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 2 6 7)))))))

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
private def t1RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.test 11 1 (.test 13 1 .keep (.move 2 5 7)) (.move 11 10 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 10 10 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 6 7)) (.move 2 5 7)) (.move 2 6 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 15 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 2 6 7))) (.move 6 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 4 7 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 4 7 7)))))))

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
private def t1RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.test 11 1 (.test 13 1 .keep (.move 2 5 7)) (.move 11 10 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 6 7)) (.move 2 5 7)) (.move 2 6 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 9 9 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 16 9 7)))))))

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
private def t1RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 8 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 8 7))) (.move 8 9 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 8 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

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
private def t1RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 16 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 8 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 8 7))) (.move 8 9 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 8 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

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
private def t1RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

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
private def t1RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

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
private def t1RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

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
private def t1RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1RRRRRRRRRL : Pass 1 x1RRRRRRRRRL :=
  ⟨t1RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x1RRRRRRRRRR := x1RRRRRRRRR.map (refineCell 2 13 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t1RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5)))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h1RRRRRRRRRR : Pass 1 x1RRRRRRRRRR :=
  ⟨t1RRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked21_1 : Covered 21 family21 1 2 :=
  sole (branch 2 4 h1L (branch 2 5 h1RL (branch 2 6 h1RRL (branch 2 7 h1RRRL (branch 2 8 h1RRRRL (branch 2 9 h1RRRRRL (branch 2 10 h1RRRRRRL (branch 2 11 h1RRRRRRRL (branch 2 12 h1RRRRRRRRL (branch 2 13 h1RRRRRRRRRL h1RRRRRRRRRR))))))))))

end SunAdjust21
end

-- SunCase21P02
section
namespace SunAdjust21
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2L := (start family21.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 5 8 7)))) (.test 7 2 (.test 11 1 .keep (.move 11 9 7)) (.move 7 9 7))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 33 10 6))) (.test 7 2 (.test 11 1 .keep (.move 11 9 7)) (.move 7 9 7))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 33 10 6))) (.move 9 9 7))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2L : Pass 2 x2L :=
  ⟨t2L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2R := (start family21.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RL := x2R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2RL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 9 7)) (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 9 7)) (.test 11 2 (.test 13 1 .keep (.move 4 9 7)) (.move 2 6 7))))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 5 8 7)) (.move 11 9 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 9 10 7))) (.test 5 2 (.test 7 1 .keep (.move 1 2 8)) (.move 9 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 3 7 7)) (.move 3 8 7)) (.move 11 9 7)) (.test 7 2 (.move 7 9 7) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.move 5 8 7) (.move 1 2 8)) (.move 2 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.move 21 10 7)) (.test 5 2 (.move 15 10 7) (.move 2 6 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 2 6 7)))))))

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
private def t2RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 9 7)) (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 10 10 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 5 8 7)) (.move 2 6 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 6 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 6 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 6 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 4 7 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 4 7 7)))))))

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
private def t2RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 6 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 9 9 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 16 10 7)))))))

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
private def t2RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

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
private def t2RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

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
private def t2RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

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
private def t2RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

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
private def t2RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2RRRRRRRRL : Pass 2 x2RRRRRRRRL :=
  ⟨t2RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x2RRRRRRRRR := x2RRRRRRRR.map (refineCell 2 12 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t2RRRRRRRRR : Tree := (.test 2 13 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h2RRRRRRRRR : Pass 2 x2RRRRRRRRR :=
  ⟨t2RRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked21_2 : Covered 21 family21 2 3 :=
  sole (branch 2 4 h2L (branch 2 5 h2RL (branch 2 6 h2RRL (branch 2 7 h2RRRL (branch 2 8 h2RRRRL (branch 2 9 h2RRRRRL (branch 2 10 h2RRRRRRL (branch 2 11 h2RRRRRRRL (branch 2 12 h2RRRRRRRRL h2RRRRRRRRR)))))))))

end SunAdjust21
end

-- SunCase21P03
section
namespace SunAdjust21
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3L := (start family21.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t3L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 9 7))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 9 7))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 9 9 7))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h3L : Pass 3 x3L :=
  ⟨t3L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3R := (start family21.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RL := x3R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t3RL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 2 7 7))))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 5 8 7)) (.move 11 9 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 9 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 3 8 7))) (.move 9 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 3 8 7)) (.move 3 8 7)) (.move 11 9 7)) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 5 9 7) (.move 7 10 7)) (.move 2 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 8 7) (.move 7 10 7)) (.test 5 2 (.move 15 10 7) (.move 2 7 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 2 7 7)))))))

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
private def t3RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 5 8 7)) (.move 2 7 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 6 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 7 7) (.move 7 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 7 7) (.move 7 10 7)) (.test 5 2 (.move 10 10 7) (.move 8 9 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 8 9 7)))))))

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
private def t3RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 7 7)) (.move 4 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 7 7) (.move 7 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 9 9 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 16 10 7)))))))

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
private def t3RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 8 9 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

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
private def t3RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 8 9 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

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
private def t3RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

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
private def t3RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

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
private def t3RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h3RRRRRRRRL : Pass 3 x3RRRRRRRRL :=
  ⟨t3RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x3RRRRRRRRR := x3RRRRRRRR.map (refineCell 2 12 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t3RRRRRRRRR : Tree := (.test 2 13 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h3RRRRRRRRR : Pass 3 x3RRRRRRRRR :=
  ⟨t3RRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked21_3 : Covered 21 family21 3 4 :=
  sole (branch 2 4 h3L (branch 2 5 h3RL (branch 2 6 h3RRL (branch 2 7 h3RRRL (branch 2 8 h3RRRRL (branch 2 9 h3RRRRRL (branch 2 10 h3RRRRRRL (branch 2 11 h3RRRRRRRL (branch 2 12 h3RRRRRRRRL h3RRRRRRRRR)))))))))

end SunAdjust21
end

-- SunCase21P04
section
namespace SunAdjust21
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4L := (start family21.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t4L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 9 7))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 9 7))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 9 9 7))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h4L : Pass 4 x4L :=
  ⟨t4L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4R := (start family21.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RL := x4R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t4RL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 2 7 7))))) (.test 7 1 (.test 11 1 .keep (.move 11 9 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 3 9 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 3 8 7))) (.move 3 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 3 8 7)) (.move 11 9 7)) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 5 9 7) (.move 7 10 7)) (.move 2 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 8 7) (.move 7 10 7)) (.test 5 2 (.move 15 10 7) (.move 2 7 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 2 7 7)))))))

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
private def t4RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 7 1 (.test 11 1 .keep (.move 2 7 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 2 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 7 7) (.move 7 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 8 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 8 9 7)))))))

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
private def t4RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 7 1 (.test 11 1 .keep (.move 2 7 7)) (.move 4 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 2 7 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 7 7) (.move 7 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 16 10 7)))))))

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
private def t4RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 8 9 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 32 10 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 32 10 7)))))))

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
private def t4RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 8 9 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 32 10 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 32 10 7)))))))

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
private def t4RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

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
private def t4RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h4RRRRRRRL : Pass 4 x4RRRRRRRL :=
  ⟨t4RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRRRRRRR := x4RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRRRRRRRL := x4RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t4RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h4RRRRRRRRL : Pass 4 x4RRRRRRRRL :=
  ⟨t4RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x4RRRRRRRRR := x4RRRRRRRR.map (refineCell 2 12 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t4RRRRRRRRR : Tree := (.test 2 13 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 2 7 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h4RRRRRRRRR : Pass 4 x4RRRRRRRRR :=
  ⟨t4RRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked21_4 : Covered 21 family21 4 5 :=
  sole (branch 2 4 h4L (branch 2 5 h4RL (branch 2 6 h4RRL (branch 2 7 h4RRRL (branch 2 8 h4RRRRL (branch 2 9 h4RRRRRL (branch 2 10 h4RRRRRRL (branch 2 11 h4RRRRRRRL (branch 2 12 h4RRRRRRRRL h4RRRRRRRRR)))))))))

end SunAdjust21
end

-- Sun21Bridge
section
namespace SunAt21
open SunPack SunFour SunTerminal SunMiddle SunAffine SunBlock SunTotals

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
def terminal21 (k p D D₀ : ℕ) : Endgame :=
  let z := forLength k
  baseline (SunExact.G k) (k-1) p D z.L z.U (cutoff k D₀)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
private theorem finiteTransfer :
    (List.range 1790).all (fun i => decide (i ∣ (forLength 21).d.F → i ∣ SunExact.G 21)) = true :=
  by decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
theorem transfer {k d : ℕ} (hk : k=21) (small : d ≤ 1789)
    (dvd : d ∣ (forLength k).d.F) : d ∣ SunExact.G k := by
  subst k
  have t := List.all_eq_true.mp finiteTransfer d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true t dvd

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
structure Room (k p D D₀ : ℕ) : Prop where
  length : k = 21
  room : p+D+1 ≤ k-1
  start : (forLength k).lo ≤ D₀
  ordered : D₀ ≤ D
  bound : D₀ ≤ 10
  limit : D ≤ (forLength k).hi

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
private theorem constants (k : ℕ) (hk : k=21) :
    let z := forLength k
    Good z ∧ RangeOK z (2*z.L) (z.L+z.U+2) ∧
    2 ≤ z.lo ∧ z.hi ≤ 2*z.L ∧ z.L+2 ≤ z.U ∧ (z.U-z.L-2)*10 ≤ z.budget := by
  subst k
  exact ⟨good23,checked23,by decide,by decide,by decide,by decide⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
theorem certified21 {k p D D₀ : ℕ} (s : Room k p D D₀) :
    Ready (terminal21 k p D D₀) (k-1) ∧ Local (terminal21 k p D D₀) := by
  let z := forLength k
  let N := cutoff k D₀
  obtain ⟨good,ran,lo,hi,wide,bud⟩ := constants k s.length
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
  have span : z.L+z.U+1 ≤ 1789 := by
    unfold z
    rw [s.length]
    decide +kernel
  have bound := size.trans span
  obtain ⟨u,x,v,y,du,dx,dv,dy,mass,mo⟩ := SunPack.split good ran
    (by omega : 0<D) (s.start.trans s.ordered) s.limit
    (s.limit.trans hi) alo ahi blo bhi size cash h hn hp
  exact ⟨u,x,v,y,⟨du.1,transfer s.length (by omega) du.2⟩,
    ⟨dx.1,transfer s.length (by omega) dx.2⟩,⟨dv.1,transfer s.length (by omega) dv.2⟩,
    ⟨dy.1,transfer s.length (by omega) dy.2⟩,mass,mo⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
private theorem divisibility {k p D D₀ : ℕ} {ts : List Move}
    (_s : Room k p D D₀) (free : Free k ts) :
    ∀ b ∈ slots (terminal21 k p D D₀) ts, ∀ i : Fin k, i.val=b.site →
      b.modulus ∣ Nat.lcm (SunExact.G k) (cap i) := by
  have f : (terminal21 k p D D₀).F ∣ SunExact.G k := dvd_refl _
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
set_option maxRecDepth 12000 in
def Prepared (k S W e C Z : ℕ) (paid : List ℕ) : Prop :=
  ∃ p D D₀ : ℕ, ∃ us : List ℕ, ∃ a : Region, ∃ ts : List Move,
    let f := terminal21 k p D D₀
    Room k p D D₀ ∧
    (paid ++ us ++ (slots f ts).map Slot.site).Perm (List.range k) ∧
    Free k ts ∧ Start a (k-1) S (fullMass k C) (fullSkew k Z) W e ∧
    Valid (k-1) f a ts

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
private theorem plus (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧ moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons u xs ih =>
    obtain ⟨i,x⟩ := u
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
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
set_option maxRecDepth 12000 in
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
set_option maxRecDepth 12000 in
private theorem onesSites (us : List ℕ) : (ones us).map Prod.fst = us := by
  simp [ones,List.map_map,Function.comp_def]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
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
set_option maxRecDepth 12000 in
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

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
theorem realize {k S W e C Z : ℕ} {paid : List ℕ}
    (layout : Prepared k S W e C Z paid) : Layout21 k S W e C Z paid := by
  intro n r fixed eq hr small already guarded center near
  subst paid
  obtain ⟨p,D,D₀,us,a,ts,space,perm,free,start,plan⟩ := layout
  let f := terminal21 k p D D₀
  obtain ⟨ub,vb⟩ := extraBounds perm
  obtain ⟨tb,yb⟩ := baselineBounds (certified21 space).1
  obtain ⟨m,z₁,z₂⟩ := center
  have budget := addBudget m z₁ z₂ ub vb tb yb
  obtain ⟨R,B,inside,hM,hZ⟩ := initialResidual start near budget.1 budget.2.1 budget.2.2
  have hm : mass (fixed ++ ones us) + mass (base (slots f ts)) + f.T + R = S := by
    rw [(plus fixed (ones us)).1,Nat.add_assoc (mass fixed)]
    rw [extras,(plus _ _).1] at hM
    exact hM
  obtain ⟨ready,table⟩ := certified21 space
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

end SunAt21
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

-- SunPlacement21
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem special {z : Pattern} {A : Finset ℕ}
    (hk : z.k = 21) (hp : z.P = 8) (hs : z.s = 1) (hd : z.D₀=2) (hg : 1 ≤ z.g)
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1)
    (fresh : ∀ i ∈ A, i ≤ 20) (many : 13 ≤ A.card) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D ≤ 28 ∧ p+D+1 ≤ z.k-1 ∧ Fresh A (sites xs ++ four p D) := by
  obtain ⟨p,q,pq,both,wide,inside⟩ := outside (many.trans' (by decide : 2 ≤ 13))
  have qp := fresh q (both.2 q (by simp))
  let B := A \ [p,q].toFinset
  have size : A.card ≤ B.card+2 := both.remaining
  have left : p+1 ≤ q-1 := by omega
  have adj := adjacency21 (A:=B) left (by
    intro i hi
    have x := inside i hi
    omega)
  obtain ⟨r,t,rt,ends,span,_⟩ := outside (by omega : 2 ≤ (starts B).card)
  obtain ⟨r₁,r₂⟩ := mem_filter.mp (ends.2 r (by simp))
  obtain ⟨t₁,t₂⟩ := mem_filter.mp (ends.2 t (by simp))
  by_cases far : r+2 ≤ t
  · have finish : Fresh B (four r (t-r)) := by
      rw [four,show r+(t-r)=t by omega]
      refine ⟨?_,?_⟩
      · simp
        omega
      · intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl|rfl|rfl <;> assumption
    let C := B \ (four r (t-r)).toFinset
    have pay : B.card ≤ C.card+4 := finish.remaining
    obtain ⟨ys,len,order,ys_ok⟩ := nested21 (p:=p) (q:=q) (A:=C)
      hk hp hs hg budget (by omega) qp
      (fun _ hi => inside _ (mem_sdiff.mp hi).1) (by omega)
    have top := inside _ t₂
    exact ⟨⟨p,q⟩::ys,r,t-r,len,order,by omega,by omega,by omega,
      both.merge ((finish.merge ys_ok).perm List.perm_append_comm)⟩
  · have sc : (starts B).card ≤ 2 := by omega
    have eq : p=0 ∧ q=20 := by omega
    have one : 1 ∈ B := by
      by_contra notOne
      have bad := adjacency21 (A:=B) (by decide : 2 ≤ 19) (by
        intro i hi
        have x := inside i hi
        have y : i ≠ 1 := fun e => notOne (e ▸ hi)
        omega)
      omega
    have last : 19 ∈ B := by
      by_contra notLast
      have bad := adjacency21 (A:=B) (by decide : 1 ≤ 18) (by
        intro i hi
        have x := inside i hi
        have y : i ≠ 19 := fun e => notLast (e ▸ hi)
        omega)
      omega
    have fin : Fresh A (four 0 19) := by
      have h0 : 0 ∈ A := eq.1 ▸ both.2 p (by simp)
      have h1 : 1 ∈ A := (mem_sdiff.mp one).1
      have h19 : 19 ∈ A := (mem_sdiff.mp last).1
      have h20 : 20 ∈ A := eq.2 ▸ both.2 q (by simp)
      simp [Fresh,four,h0,h1,h19,h20]
    let C := A \ (four 0 19).toFinset
    have pay : A.card ≤ C.card+4 := fin.remaining
    have sub : C ⊆ B := by
      intro i hi
      obtain ⟨ia,ne⟩ := mem_sdiff.mp hi
      refine mem_sdiff.mpr ⟨ia,?_⟩
      simp [four] at ne
      simp [eq.1,eq.2]
      omega
    have bound : (starts C).card ≤ 2 := by
      refine le_trans (card_le_card ?_) sc
      intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨sub a,sub b⟩
    obtain ⟨u,v,uv,chosen,_,smaller⟩ := outside (by omega : 2 ≤ C.card)
    have wide' := adjacency21 (A:=C) uv.le (by
      intro i hi
      by_cases iu : i=u
      · omega
      by_cases iv : i=v
      · omega
      have x := smaller i (mem_sdiff.mpr ⟨hi,by simp [iu,iv]⟩)
      omega)
    have vmax := fresh v (mem_sdiff.mp (chosen.2 v (by simp))).1
    let R := C \ [u,v].toFinset
    have amt : C.card ≤ R.card+2 := chosen.remaining
    obtain ⟨ys,len,order,ys_ok⟩ := nested21 (p:=u) (q:=v) (A:=R)
      hk hp hs hg budget (by omega) vmax smaller (by omega)
    exact ⟨⟨u,v⟩::ys,0,19,len,order,by omega,by decide,by omega,
      (fin.merge (chosen.merge ys_ok)).perm List.perm_append_comm⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem placement21 {z : Pattern} (ok : Enough21 z) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D ≤ 28 ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  obtain ⟨hk,hg,hd,normal|⟨hp,hs,h2⟩,budget⟩ := ok
  · obtain ⟨xs,p,D,len,sp,lo,_,hi,all⟩ := placement (z:=z) ⟨hg,hd,normal,budget⟩ nd inBounds few
    exact ⟨xs,p,D,len,sp,lo,by omega,hi,all⟩
  · have ready : Fresh (Finset.range z.k) paid :=
      ⟨nd,fun i hi => Finset.mem_range.mpr (inBounds i hi)⟩
    let A := Finset.range z.k \ paid.toFinset
    have bound : (Finset.range z.k).card ≤ A.card + paid.length := ready.remaining
    rw [card_range] at bound
    obtain ⟨xs,p,D,len,order,lo,hi,room,sites_ok⟩ := special (A:=A)
      hk hp hs h2 hg budget (by
        intro i hi
        have t := mem_range.mp (mem_sdiff.mp hi).1
        omega) (by omega)
    exact ⟨xs,p,D,len,order,lo,hi,room,ready.merge sites_ok⟩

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

-- Sun21Schedule
section
namespace SunAt21
open SunSpacing SunAffine SunRouting SunTerminal SunMiddle SunGeo

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 8000 in
def admissible (z : Pattern) (n : ℕ) : Prop :=
  1 ≤ z.s ∧ Enough21 z ∧ (forLength z.k).lo ≤ z.D₀ ∧ z.D₀ ≤ 10 ∧
  z.s < n ∧ n ≤ z.s+z.J

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 8000 in
instance (z : Pattern) (n : ℕ) : Decidable (admissible z n) := by
  unfold admissible
  infer_instance

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 8000 in
def test (z : Pattern) (p : SunProfile.Grid) (xs : List Row) : Bool :=
  decide (admissible z xs.length) && sweep z p 0 xs

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 8000 in
private theorem steps {z : Pattern} {p : SunProfile.Grid} {u D j : ℕ}
    {x : SunSpacing.Pair} {xs : List SunSpacing.Pair} {r : Row} {rs : List Row}
    (cert : SunProfile.Field z.k p) (hs : 1 ≤ z.s)
    (ok : sweep z p j (r::rs) = true)
    (seq : Sequence z j (x::xs)) (length : rs.length ≤ xs.length)
    (ends : z.s ≤ j+rs.length) :
    ∃ ms : List Move,
      Valid (z.k-1) (terminal21 z.k u D z.D₀) (incoming z j r.h x) ms ∧
      Free z.k ms ∧ (active ms).Sublist (sites (x::xs)) := by
  induction rs generalizing j x xs r with
  | nil =>
    rw [sweep] at ok
    have hx := seq.1
    have leg := row cert hs hx (endStep hx (by simpa using ends)) (Bool.and_eq_true_iff.mp ok).1
    let m := make z.k x x r (head z [])
    refine ⟨[m],⟨leg,le_rfl,?_⟩,?_,?_⟩
    · change (frame (head z []) x).high ≤ (z.k-1 : ℕ)
      simp only [head,frame,zero_mul,sub_zero]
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
      rw [sweep] at ok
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

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 8000 in
def starts (k m S : ℕ) (h : Head) : Prop :=
  h.cap=S ∧ h.minimum=(Sun21Criterion.lam k m : ℚ)*S/100 ∧
    h.trim=(Sun21Criterion.twiceQ k m : ℚ)/200

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 8000 in
instance (k m S : ℕ) (h : Head) : Decidable (starts k m S h) := by
  unfold starts
  infer_instance

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 8000 in
def region (k m S : ℕ) : Region :=
  let L := (Sun21Criterion.twiceQ k m : ℚ)*(k-1 : ℕ)/200
  ⟨(Sun21Criterion.lam k m : ℚ)*S/100,S,L,((k-1 : ℕ) : ℚ)-L⟩

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 8000 in
private theorem budget {k m S e C Z : ℕ} (hm : 0 < m) (h : Sun21Criterion.A k m S e C Z) :
    Start (region k m S) (k-1) S C Z m e := by
  have mass : C ≤ S := by have := h.1; omega
  have l : 100*(C : ℚ)+(Sun21Criterion.lam k m : ℚ)*S ≤ 100*S := by exact_mod_cast h.1
  have q : Sun21Criterion.twiceQ k m ≤ 100 := by unfold Sun21Criterion.twiceQ; split_ifs <;> decide
  have q' : (Sun21Criterion.twiceQ k m : ℚ) ≤ 100 := by exact_mod_cast q
  have p := mul_le_mul_of_nonneg_right q' (Nat.cast_nonneg (α := ℚ) (k-1))
  have bound :
      100*((e*S+m*Z : ℕ) : ℚ)+(m : ℚ)*((100-Sun21Criterion.twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*C ≤
        (m : ℚ)*((100-Sun21Criterion.twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*S := by exact_mod_cast h.2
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

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 8000 in
theorem lower {k m S P : ℕ} {z : Pattern} {xs : List Row} {p : SunProfile.Grid}
    (hk : z.k=k) (hc : P ≤ z.P) (cert : SunProfile.Field k p)
    (ok : test z p xs = true) (start : starts k m S (head z xs)) :
    Sun21Criterion.Local k m S P := by
  subst k
  intro e C Z paid hm h nd bd few
  apply realize
  unfold test at ok
  obtain ⟨b,tests⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,enough,startD,stopD,more,length⟩ := of_decide_eq_true b
  obtain ⟨ys,u,D,len,seq,lo,hi,room,all⟩ := placement21 enough nd bd (few.trans hc)
  have lim : 28 ≤ (forLength z.k).hi := by rw [enough.1];decide +kernel
  have spaceOK : Room z.k u D z.D₀ := ⟨enough.1,room,startD,lo,stopD,hi.trans lim⟩
  cases ys with
  | nil => simp at len;omega
  | cons x ys =>
    cases xs with
    | nil => simp at more
    | cons r rs =>
      simp only [List.length_cons] at len more length
      obtain ⟨ms,valid,free,sub⟩ := steps (u := u) (D := D) cert s tests seq (by omega) (by omega)
      let f := terminal21 z.k u D z.D₀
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

end SunAt21
end

-- SunMatrix21
section
namespace SunProfile

def matrix21_0 : Grid := ⟨20274183401472000,44,2,0,44,0x3f00003f00003f0000590000690000b10000b50000d00000e70000fb00011400015d00015d0001670001670001670001b70001b90001b90001ac00016700016700016700015d0001590001140000fb0000e70000d00000b500009700006900005900004b00004800003600002300001e00001500000e000008000004000001000000000000⟩

def fields21 : List Grid := [matrix21_0]

end SunProfile
end

-- SunSectors21P01
section
namespace SunProfile

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector21_0_4 : tile matrix21_0 4 0x27bc04180000069f426db00006b8035a9fa5b505000fbcf1bfa4000000c00d54ee2718a00000d3ce4d508001f79cd8b1d800000060076ce3f0c0000000c00d54e5b1a0000047c01f54e6c58ec0008fd3ad29ac00031700fb66f49090000006006aa7065f7300023f33522fa9a00000e6a99540000006006acd1611e000000d34c4b550000d7995c69a000001cc48b15000000d31c73900000d74cd2a040000a0c06214c1dddd600000d35e750550082f4da3957900241d3b3379170113b971d6900000003003865c75a40000006006aa5a4a590000006018ea5d2fa0d0006cf2c8336a000003956dbc4000001a576c2080001ae0140ca5548180000003003b652aa40c00000727c48290000034a2a3a9c00035c02814a8087ad000ffd2a9c8daa004d74b4325cb8021de4ad8da0000006932a22200006b8035a935de22c000fbc8d8b22c0000003003b6489374800000721900d400000348a6c14000035d2362c8b0001af00d6640fbee0000006006ac785a0f80000003003b63d9c240000000c00e18f73960000001801aa8f0b41f000001c6fbf66000000d1ccb1e80000d7476b09080006bc05a147e35183001c7d213e4afa00913492bf2f7a03afd270737ff012634be1b99880830e36ae49c000006006ac66bbd9000000c00d54694b66e00047e305b81f0000068c7d579e0006bc5b5a46000000e2b58e1e0000068b2f4c800006b80503140cbe2000003452a03c000035c01ad45520e99c007de24ebed0000006898ad3180006b8035b0f2a664a600000e20edef00000070f3b5a0000003003550ea314c00000343ec0fc00007dc03a1444b270940135d11ae5ae4005af44de11da0021ed1761fcc8c0ee7867c5ca000001a1b9a7d20001ae00d6c2e65a7c00000c00d5430d46e880047e12dd6da0000001801db0a68f2000000060070c29a3c8000000c00d5426dd8e000000e10975600000068472b8500006b8099306f2cfcc0000341dac11210035d0afe6c98007f38297d60000001801aa827c57b800001a0bf87980003ee0166c0d7638400000c00d5410a9f1500047e0033a4c5600001c065429000000e0053aa0000006807299400006b805027fb7c40400001a03c8979a0091e8165f91f002b3a0c7e9c700168e87160f5300c67a375ca6c305c3f3ec7f80001a7ebec000ab9ed8880000e792dc000034f49e6801569f117c007fe773b000003002a53bbec00079cea58b800069d7628002ae72d8d000039c43e80000d38fc300055a73e6f801ff4f0b7200b373709000001801529bb1b2003ce6d438000034dabc280157354caa0001cd2680000060054a68554000034d377b0033e9afd5800bce66cacc0003995c69a00003994c800000c00a94c7b3800006996c900097e621b80000397f6800000c00a94bf1e600006983bf80067d3169400179a67d980074f4e013081d0f2f59f58000072ebd13000034bd67d6002de5e60000003002a4025d4ba410000072d252c8000072cc80000018015296af32006cd2e00d0012fcafb50000072b20800001801529596a6003cd2bc85600cfa58ecb802f3950a600000e51dae000034a5b5a001572814e00001c9bff60000693bde0002ad28832000ffa54ff4004a79314580000e4a24800003496a880015723ed2dc00007241dbd00003920ede8000300005243000007d8034a91ba800000d243c8001a7807f2919bd20000e4469f0000348b458001569243a801c0e42a0c000039029460000d20adf40055c7dbdc000071e1683e000071dbe000001a3cb00000ab005551d87c00001a3d9c24030b47f2a4008be90e68801c1d2673fe08ada5f33c0220b8e06e00000d1ca0420055c6d0e8000071a8e560001a35938000ab46e9cf003ff19cca00001c64310000068ca384002ae2faf4c00038b7d9c0000d1773740055a30dcf001ff4685310094f15a5800001801528afd77003ce2994400003455664001571389800001801528a0020003ce25dda0000344d54c001568a237400bce235cb5c80001c47b400000018018311b600000180152890b2000b1e2148940003444f6c001570fef0000018015287e6c40000e1d462980000e1d68000003002a50e6a860001a1e76b4025f4421e50094e8946300285d16994008a7c36953000070ca6100001a1a33b000ab85d7a20000e15ef80000342cf06001568622f0007fe1449a00003848e920000d09a6a40055c1fbe0000060054a10c28000f383bdbe0000d07c3a00055a117c7002f3429e4c00b37066f980001c16f1c00006831c60002ae09a450000381e7e10000d0461f00055a0a5f5801ff8191800000c00a940b7080000701950a400006810fee8000c380ca8520001a043fba0016f01d000000180152012ea02c734000340943a009af009aa00001ffe8400000c00a53fed3c000068024b00066d00f4dc0177a06fafc0ab741c0d00200e87036006e6d1cee301bc58e8b33f9480003000067be8000073c68000034f5060025e7a830000e7972000180002006aa78d000034f7d004773c6800034f7d0021c00010055404614fa0066b4fbc06eb9d1ac0001ceaaa0001800020000802429d8003ff38d0000d398001fd3b900dee6f70000073614000034db200025d37090012f9b0a0000d36c80045cdb20000c000100335380008ac02a94d58000399f660001cd000003001f66598000060000a664006fa698015bcc5a50000c00014c8000df97f00006985800fe992004b69c3017af2da4000034b94e0025e580f0000696640004ba5a700025f2d380001a5c4c008b96d20001800020066a5800001805532a14c00034ab500025e553000030000400d14ad002474bb408a793eb80001a50500012f28280001800020068a51c0123c9a4c0000e4e7c00030000400d192a180001c936800060000801a29300035e93a807b694c00e3f237500003000052430037e4565800060000c85d00000e42e800030000400d1488401af48bc030b8fcfa0001a3fdc0012f2000000c007d482401f38f4780001800031dbe00003000051e00037d1ee008ed20c014ad24802a3d2f306f3e387a000060000c6b270000c000146e000df4718023b8cf52800038cf52800060000801ca8cc400001a34c9004cf19880001800020068a3280001c5fba0000e2e24000068bda0004bc5d3000060000a3000069802a28b3800068c4007b68d5011df14db00003456500025e29b60000e29b6000180002006aa2b2801af000040281451000038980000689d000ff121640003000051160000e2110000070eb40000343d730025d0fef0012f875a0000d0f7a0045c3ad0000c000100335100008ac02a943800003444005cb449407a745780d97865e00001a19e40012f0cf20001800020068a1840001c2a680000e153400030000400d142cc01af42f0022f847b00001c1fbe0000d088400097847b0000c0001420000030054509a00d6e0e5e000060000a0d00001a0e800afa14002dbc17600000e0bb000030000400d18284800018000282a001bf03c400003813300001a05f80012e819180097c0bf000060000801a281f006e6822807e7012b000038095800038095800060000801aa0000803ea80e805a7ffe0001a010003da0460225a0ce0621a1b00c33a3a0198fcec0001a7d001cc00014e0000e5fc000300004000194c00039060000e418000600008017a924017f49800f9c980003930000c0001002c401654b0120d3005f34d0196e370000d1e000e71e0000c0001002d62bc00038a2000180002005ea260000e26000180002005aa3005df0a0000686c0073870000600008016b06800060000c0f800060000a010000c000141005fd08029f440139d200a839800030000620000e20001800020052a4014f00004029940003059b47f2d = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector21_0_5 : tile matrix21_0 5 0x5f5adda40000003003b6fc720e80000077b984500000035f39616000035c0281bca1218000001801aabd1ee2410008fafe4e981800be776a39450000000c00edbbc9f98000001dd6495a800000d76ba6b80000d700a06e791840000000c00e1b9e4610000001801aab942d330000018063aba415330801b3dbd2c2780000003003b6e021fb00000076df29e0000003003556d5c28d0000035bb1e2100007dc03a15c32417fb0147d71b5a334005f75e13ef3e603c1ed559f80000006006aad63927600023e00fada57f3c000000c00d5b3de9a0000001801aab3507b8000001803eab41d69c40011fad31bbb71008676299e839e00000ec9991a800000762ebcfe00000358ff798800035c0281588b3b8600000ec0c9c80000006006aac133ea000023e00fad76a6f680000003003b6bc9fa100000075cba060000003003555bf63f4000003575414400007dc03a157ce56c2c0147d60e79026008335967093600365d6c3b7adc015b3ace9096000001ab5c6a0e0001ae00d6d57022c000000d56ce91c0000d7006b557db0fbc001f75643fb6a000b3ea6146100000001801da009aaa9296ac00000bf804db53c0ea0000003003555494b5600011fa90293c000001aa6146100001ae01d0d40db9e400000c00d5544b349200047e9cff88d800006a7a131454006baaaef865c8147f4c253c60000035340cba000035c01ada4a2e2ad28000074a19faa000003a450ba5000001a92b4b600001ae0140d130eca00000003003b40135005f68dea5200000074606b2000000060070d15e9b0000000c00d55130eca000000d467b97000031f0132547cf21c6006d752c7b332002d8e84c1c00000006006a8023a00b2a854fa8800035e0142a86fddd9b0059f40344a4000003504c84c000035c01ad4fd2da8280000d4161a8a4002cf510d3c65001d2d4dbe07be0164f56c5e34b009f4efd132000035fcfd0001577d735a8000077d735a80003beb9ad400030000400f95f2d40000060150defa1000006be5690002ad7dc390027fdebf00000060054de8d1400006bd4a91002aeef27e600000eef77000003002a5781bb000d9af17b90025f5e604100616bdc02c017eeed74d700000eed76000003002a6ea3f1000035d7a28001577328cc0001ae7f34000ab5d267c002af715ab00001ae3b92400abb8087ec00003b7b1000000d7028000055802aab81be00097edcada000035bc71000156b8700a0117d72a3e8032faee12c00c0fb6743c980003b65b000000d6d73000055802ab6b85b80001ad8a48000abb533b00000d6aacfc0055ad6bee00157b4afe7800003b46d000000c00a9b404800000c00a959ef4d00006b447040067ecb3849b0000ecb65000003002a56632c000d9acd9a40025f59e1c400616b4d23c01ebec7ea000003002a5634c400001ac85378019fb0f479e000180002007eac2f8600003589276803e6b1889800a7ec0376c0003581939001575f4f500001d77a8800006af450b002ad5f98ca00ffac1fb4003ff593a6c01476b6d492063beb87f200003573ed0001575aaff40001ab65a8000ab56f0b8002af58ec200001ab2b14400ababb8b1800003abb8b180001d5f0000000600548034b569bd00001aae5ef000ab560a9f00806acfe540180ea954000003002a554f1400079aab1a38019fa96f800000c00a954c44d001e6a9e0750067d541df00125d42a00000060054aa2d5d000f3548a300033f4fcf940001d3a6c5400001d3a6c540000e9d60000003002a54e51800001a9e5000025300bf54e0b1e0001a9eaeb004b354212400c0ea92630023ed55eaa00771d34600000060054d3347800006a68bbe002ae95db8c000352ea9000156a612e00055e92ea800003527ad800157487400000180152a3f1d00000e8ca4000003002a54709180079a8e5718019f523104007cea53cc80179e8af4d800035181ac8015743ebc00001a88ffa800ab514208002af4223000000060060d088c0000060054a84c1c001fb50baf40054f40c1480001d00200000060054a7f89400003501f900033ea0bae000bcd4393280377a8c96800aef53763602cdeaebafc0c29c6541bfdc60001800037dc39000077dc390000c0001003957cb5000035f8500099ef96a0000ef96a000180002006aafc2801af000057c00000c03015fa006475fb406c7bd7e00001debf000060000801a3790d00003bbf200001af10c0012f78860001ddf90000c000100334019d5dd800035e8004275eec0653bae0a0001800037418000030000574f0037d760008eee680001dc7330000ee06f80006b8920004bdc0a00006b8920022ee248000600008019a0114dba4f0000edc210000c00015bd8801b600008035ab7c00516b9400e76b9f0106ebb8016df6d730000300006d8a4800060000ad90006fadb4011dda7440000d6a9400097b4fc0000ed528000600008019a00ceda3680000ecf0e20000ecf0e20001d9b34800060000801c200e2acd3000006b3f4c01a3d9a6000060000ad000069802a2b3280006b4780d16b5b01437634c40003b1bc0000c000100345644006bd650008bec2f860000ec2f860001800020072ac2900000761480001800020068d7fa80000ec000001800fab05802b75ea0000d5f0001fd6260194d658025fd6dc05d3eb9f6800075b5800003570300025eb6b000035728801175c0c00030000400cd008a6b4d4b0000c0001566100000c000156a001cb5748067bac92c00018000356e400003ab720000c00010034557c006bd584008bd59500e2ea81100006aa78a004bd5000003001f6a4d000006a9ac4004bd49a000060000801a2a9d0048eaaa0096f50a800003a79400001a9fd60012f5000000c007d54380287a68c00001a9bf80012f4d180001800020068a9c40123a9d60163aa300325aac005ffd31740000c0001a5600006a5c000ff4975400030000691cf000060000a922006fd1d000035208007f52800337a2d140001a8ca40012f46520001800020068d0eec0000c0001510c00df5140015fa11180001800034175c00030000541c0037e7fd8000074000000c007d4fbc0003502801db50c0049351a4093353200f3f5780273bbd00003b7c00035ca0039aee0039eec0001dd8000600008016200b2af806ef6440001d910000c0001002f565002fe0000ad00476b60151d7c0001d580001ab5001ceac0001abe0037d78000600008016200eaaa800074c800074820001d1d0000c0001002f54500006a5001f3a5000074a0001800020058802cb400003510019d50054f580263ed0000c0001a800030000540001ac01070000402514000304f046e69 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector21_0_6 : tile matrix21_0 6 0x37bff612000006006ab79fabf5000006df819707000fbee5f99980000003003b775b8a10000007b822a380000036e6b7f4000035c0281db164dc000001801abb25813e0000036cfa21e000035c01ad6d450b420007ddb707b1cdc03eb6ee9b0f60022ff63a5300000006006ab608d2ee00000600faeb4871740000003003b75c6a360000007ab30adc0000036b208d8c00035dad21c5d0001af00d674d0ce2c0000001801dba8b1248000003d34338b000001b4fab0200001ae0140b5373c570007fed7a9f489004d5e810fe880000003003b5a312fb2d20004df4483b48000006d1e1bc800006be810fe8800000f3c263a6000006cf7e0b400006bb431bcb00005060282b3a68d63800006d22250ba00425b4af00db401246d8eeb83b80b5be6c8580000000c00d50047599dc880000003008f59b5e48800028700d772be93e40000001801db98f66f0000003cafa4f9000001b2db20e00001aecbc42f40000d7806b2caa116fc80001b3385d46f00b5f9186e6000000364be460000035c01ad64d472540007dc02cdc79b9c0000001801aac7ceb5800008fb215de700003ee0166e3560a3c0000003003b71ab051e0000078b8be34000003632b4ce800035c02816389848e000ffd91661ee8007eb652cf776002f5f0f8f040000000c00e1c39d9e0000001801aac4382d80001238063b853c3d000000300355863fba7e0011f6257bd5500156f06f2b80000000c00e1004a706f2b80000006006ab042ace000000601b2e00fafe000000d8157cbc0000d7006b57f274c0c00003606a18fe000b3d8431eb5d00753629b0dec80396d9ca0794802607df8f900000f79896000036f590a00156df2f600055f735bfa00000dbadc50800187badc508000300005b9dc800001b75ba0001ab00955bb39a00211ee301c900001edf92000006dc6e00002ac0155db91920000db79b600055b727a1003b36f07d401257b62c9b800007b62c9b80003daf8000000c00a96d4be000006db24000094c02fd6d425000007b2b3980001b669ee800ab6d0e84002afb104ee0001ebf940000060054ebc9ca00006d7b770002adb07bd20123b63f120039b6d96b0015efad21c5d00006d71a8d8000c3d64e800000dad84000055802aad625d00000f54b70000000c00c16a6e78ae0001b55e0c600073f564c000003d4ea400000daa5b800055803fba90aa00001b524ad800ab6ad95200c57a796c00001e9649800006d2f546002ada6b2f000abb505d4002abd1f2e00000f4483b480000f4536000003002a74087f440000f41a00000006005a80002d02f000000c01f1685410005f6d0f2f000e9da32d2e0301e7cbcc000079d4e400001b3c00c000ab679a97002aed0032c00aada4a5b40555b5cb584194bcde9480000f3243000003002a599b8ac0079b349980019f66c85800497983400000180152cbda260000f2b95000003002a595f5400079b2c9450019f65c2c800496cc65af0124f28efe40003c934680000d92f9180055b274d880157c864000000c00a9c805000000c00a9642774001e78e79f60001b1e6e7000ab63ed72002aec8c3730123d950a2003f1e34755000078b393a0001b17ce8000ab632478002af89a7640001e1f1e080006c44d54002ad89552000abb1509c002abc349740000f0a787a00000f0969000003002a5844a300001b0af9f8025f6196080061782b800000180153819ec00001b04cd8000abbfdc600000d806e100055b01cfe0015760de570088ec39d9e0253d8dabb607fbb38cc702207153077c80001b7dc003feebe00000f75f000030000400d16e8000036f08022f6f5402afdbf240001ee000003001f76be0001b6d8003fed0e840001ed0e8400030000400e56d1a00073f645c00006d98c0004bed1a00007b22e0001b6630008bd98c0001ed1a00018000200648032a01bcebaa80000dafa400097d8000006003eb60800f9b6240139b6b00521b720068beb75a0000c0001d64e8000180002d5c00006d68002bfaa5b80003000075200001b528003fb55200ede9c080000f4e0400030000400d1d17900001b47cb8012fa38e000180002d20001a600a8b4980163b4bc01a3e86a00000c0001d0400006d06800fed10003b6d3f80f96d7281ab79f7440003000073ae0001b3cc003fe6a440000d9b7800097cd71c0003000059b54006de6de0000c0001003340279cb9b80001b30680012f9800000c007d664401f366600273672006dfcb0700001800039440000d950001ff2634000060000e40280000d90c800097c8000006003eb23400f9b2460139b27801e7b2c80313e35c40000f17ce80006c6630004be331800060000b1800001802a38ac680003000058ae0037d8e2012df11880000789a8000180002c400000600a8e1c100000f0e0800030000400d16180000361f8022f627004dbc2d300001e0e640000d849c00097c1a40000d849c0045e1270000c0001003340229c0f80006c16000ff7fe800003bff40000c0001003457ed0000d80c008bd81000abd85d0216d8f004d9d9fa08eff7b0000c0001dac000300005b800bbd4800036b40039eb400030000400b5ce4000300005a000bb690048db0036bca8000300005900003c080003618003980002c00001b10032ec600ffb30070fb800060000e6000180002c0000da0083e0000c00010027402ed40003034645131 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector21_0_7 : tile matrix21_0 7 0x3f91e9180000001801daff6f8808000026e0112ff6857c000000dff340ac0000d7fd26540000001801aafc6e382000001bf60f7680003eefe47a4600016780aa3f7b75e000000060070fdedd78000000c00d57d7a27e000000c031d7e1496d6000d9fe7098b80000001801daf871de5000000060112fd31510000000c00d5f90c39c000001be7098b80001ae0164be15c665800006fadfd3510032bfbed960000000c00d5f679177800001bdc0f1100001ae0164f9c962f00000003003b5e5a4a3d0000000c0225f537dec000001fa0de88000000c00d5f345a62000001bce4b1780001aef485058000165808eaf5db595480395f8e4540000000c00d500475e4261a4000167008f7c09cdec000006f0d6df580006b8035af1093e7b000fbbca7ccc6880aa6f7ec40440089df7340c480000003003b7b9a0624000006eee3a4880006bf64e9aa000000ddaa7dd80000d776eed9c00006bc0431ec1df41000001801aaec669ad14008ff55e920000000c00d500477a6ed8d80000001801da009af4ddb1b000000fa380d80000000c00e1004a7a1f0100000006006ab9fe5fe0000006e91bd3c0001b380a22ea263cb20036bbad142b1001227ccfb477e700000f9a30320000006e74235a00006bf244db4000000dca796a50000d773054f380006bc0431722cccc100000f8589a3e0000001801dbc3b7c2c00000371560ec000035f8092698000006e0d640800006bb8589a3e00035e0218b7e065c1c00006e2f1dc4e00343b8e94b32600ebee79387fc00739bbde23e1e041a7feff00000180152ffb4f0003cffa098000037f833000157fbdcb20001fe3f00000060054bf18db000037e88170033efd9e900092dfc99ce01cffdd5ac00007f40c80000180152fa62a2003cdf57a4000cfbeca4c0024bf99d680000fe19a8000037c5fd800156f91c500055df3a33a0155bf08b8006f3f770880000fd95c000003002a5ed26180079bdc5fc0019ff4ec000000c00a97ab054801e7e7258bc00007e648000001bce880000ab00555e78c30012fbd0e780030b7a5c380076ef5eab8017ffcab9780003f180380000de391500055bc8fe800157f090f60000fc018000003002a7be1e20000377e9bc00156f05eb00091de230a001cdbcbc34006ef7bed9602267dcee00000180152ee9a3a003cfb5c4a0000376f89000157d96c400001f5d41000006ebffe0002add8627800abbb4895802abeb114e0000fa8d38000037532ee00156eabd240055fa51b000003002a5d315160079f4153000006e87c04002add1f2a000abba75254039f75bb4e80de7cee700000180152e71ff80000f9a3032000060000801fbcc153ce00007cbe580000180152e622d8006cdcd50e001d1f27b2100007c7e380000180152e3d5b20000dc8b3e800cfb932940024b72b8d40073fc667260001f0edf0b00001f0cb00000060054b881b2c01b371404e004bee2ec3000c2f83590200007c0e00000018015200d2b83c7c001efdfdfb80000dc0b0c00055b8187e4015770ac6280936e3b3680268dcf4ce20a3fbbc57e8230b11197fea8000060000bffc006ffee700000dfd04c0097fdce0000c000100345fa40000dfd700b1dfe000d1fefc100007f608000037daf00025fed78000300005f800034c01517d4c00037e2c03dbfa064000180003f28b8000300005f140000df2c0057df4800aedf9501e4fde00001fb4440000c0001f5700006f61800fef70003b7e8c500003f40b0000c000100347ce88000060000f970c0000c0001798000df79e0023bf1360000180002f15001bef1b802bef24003bef5000d86f810142fdf5ec0003780300025fc000001800faf07803e7dbe240003773b80025fb800001800fbd9bb00003ecac0000c000100345db0006bdddc0107dde20127faea080007d6a7800060000800020090f57740000c0001752400037590015fe946c000180003d14f0000300005d010000dd180057dd3800aedd8801c4f9bc640000c000100005ce0004cf9864000060000f27b210000c00017265280001b95c6a0064f932940001b95c6a004ff2652800060000801c2013280002e5800a56e5b00b56e6580e0fc90800003000078afa80006e34b8004bf0cb00000dc3d400097711d8004bf8c700003e1ea0000dc4760045f0f50000dc6c80087e31c00030000400c900874040171c0073b71f407bbdff200001f0000003001f5bee0000dc0e0076dc200096dc9302fbdcf20568de14094fffc0000c00017e0000fde0000fcc0000dea000e7ea0000fdc00030000400b100595e000037d00dafb10000c0001e70000300005d400bbe10000371c003980002e00001b90032eee01ebf2000180002e0000de0083f0000c0001002740245400030302449d1 = true := by decide +kernel

end SunProfile
end

-- SunFields21
section
namespace SunProfile

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem den_matrix21_0 : Denominators matrix21_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector21_0_4) (one sector21_0_5)) (join (one sector21_0_6) (one sector21_0_7)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem cert21 : Certified fields21 := (cons den_matrix21_0 nil)

end SunProfile
end

-- SunSupport21
section
namespace SunProfile

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
def p21 : Grid := ⟨20274183401472000,44,0,0,44,0x3f00003f00003f0000590000690000b10000b50000d00000e70000fb00011400015d00015d0001670001670001670001b70001b90001b90001ac00016700016700016700015d0001590001140000fb0000e70000d00000b500009700006900005900004b00004800003600002300001e00001500000e000008000004000001000000000000⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem field21 : Field 21 p21 :=
  shared cert21 (by decide +kernel)

end SunProfile
end

-- SunRoute21
section
namespace SunCases

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_1 : SunSpacing.Pattern := ⟨21,8,1,2,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_1 : List SunGeo.Row := [
  ⟨⟨34359738368,137438953472/5,43/100⟩,163/16,549755813920/4611,1/278,0,1/20,1,18416819872373/115275,163208757253/5,27,34⟩,
  ⟨⟨1333852346,217417932398/179,1/18⟩,1/16,21341637568/5777,1/361,0,1/18,9,608672181844718/9306747,1333852347,25,30⟩,
  ⟨⟨3925132,3925132/17,1/18⟩,1/16,27514525364237600/2245870999967,361568399/140344339473,150226709512192/140344339473,1/18,9/2,3224029263604381048/343618262994951,3925133,13,21⟩,
  ⟨⟨13016,13016/17,1/18⟩,0,13630/91,9/1001,16384/1001,1/18,3,6661/153,13017,5,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_1 : SunAt21.test z21_1 SunProfile.p21 r21_1 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_1 : Sun21Criterion.Local 21 1 34359738368 8 :=
  SunAt21.lower (z := z21_1) (xs := r21_1) rfl (by decide +kernel)
    SunProfile.field21 check21_1 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_2 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_2 : List SunGeo.Row := [
  ⟨⟨68719476736,1219770712064/25,17/40⟩,89/4,91625968984/367,1/253,0,3/26,1,8913488894957/119275,790273982477/13,26,35⟩,
  ⟨⟨5804642449,516613177961/93,1/14⟩,1/12,69655709412/4213,1/351,0,1/14,18,2040453723753383/5485326,5804642450,28,32⟩,
  ⟨⟨17911310,17911310/13,1/14⟩,1/12,513145346698568640/10156162559041,2300404261/846155179565,779426889990144/846155179565,1/14,6,67607898938696326466/924210792872731,17911311,16,24⟩,
  ⟨⟨54735,54735/13,1/14⟩,1/12,219583051956/563406539,178655/46935657,4259774464/46935657,1/14,18/5,94756811327327/512699950490,54736,7,15⟩,
  ⟨⟨422,422/13,1/14⟩,0,3633064/251045,4993/251045,758016/251045,1/14,18/7,302/91,423,1,8⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_2 : SunAt21.test z21_2 SunProfile.p21 r21_2 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_2 : Sun21Criterion.Local 21 2 68719476736 7 :=
  SunAt21.lower (z := z21_2) (xs := r21_2) rfl (by decide +kernel)
    SunProfile.field21 check21_2 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_3 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_3 : List SunGeo.Row := [
  ⟨⟨103079215104,1829656068096/25,17/40⟩,165/8,824633720848/2029,1/233,0,3/26,1,40935333850351/659425,1185410973709/13,25,36⟩,
  ⟨⟨8788912870,1450170623550/173,1/26⟩,1/24,210933908928/8425,1/351,0,1/26,18,5753050999767896/18947825,8788912871,28,33⟩,
  ⟨⟨26079860,5215972/5,1/26⟩,1/24,2205019689916429680/30148512233071,3435832711/1256044850015,1134888727609344/1256044850015,1/26,6,42797287516831072321/1959653295149615,26079861,14,24⟩,
  ⟨⟨76186,76186/25,1/26⟩,1/24,687060768/1410077,245/58743,4980736/58743,1/26,18/5,20678125746/458275025,76187,5,16⟩,
  ⟨⟨507,507/25,1/26⟩,0,1339301/80845,1737/80845,227584/80845,1/26,18/7,89/50,508,0,8⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_3 : SunAt21.test z21_3 SunProfile.p21 r21_3 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_3 : Sun21Criterion.Local 21 3 103079215104 7 :=
  SunAt21.lower (z := z21_3) (xs := r21_3) rfl (by decide +kernel)
    SunProfile.field21 check21_3 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_4 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_4 : List SunGeo.Row := [
  ⟨⟨137438953472,2439541424128/25,17/40⟩,165/8,1099511627792/2029,1/233,0,3/26,1,54580444949743/659425,1580547964941/13,26,36⟩,
  ⟨⟨11718550493,1933560831345/173,1/26⟩,1/24,56249042376/1685,1/351,0,1/26,18,236022604918463/583010,11718550494,28,33⟩,
  ⟨⟨34773146,34773146/25,1/26⟩,1/24,2418870831136/24891629,8535/3111098,1392508928/1555549,1/26,6,236254959447042/8089779425,34773147,14,25⟩,
  ⟨⟨101225,4049,1/26⟩,1/24,834290088/1410077,245/58743,4980736/58743,1/26,18/5,12461662159/183310010,101226,6,16⟩,
  ⟨⟨616,616/25,1/26⟩,0,48326/2553,55/2553,7168/2553,1/26,18/7,633/325,617,0,9⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_4 : SunAt21.test z21_4 SunProfile.p21 r21_4 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_4 : Sun21Criterion.Local 21 4 137438953472 7 :=
  SunAt21.lower (z := z21_4) (xs := r21_4) rfl (by decide +kernel)
    SunProfile.field21 check21_4 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_5 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_5 : List SunGeo.Row := [
  ⟨⟨171798691840,137438953472,43/100⟩,89/4,687194767368/929,1/210,0,8/65,1,27590869958319/60385,1958505086989/13,28,37⟩,
  ⟨⟨17198362046,1530654222094/93,1/14⟩,1/12,206380344576/3337,1/278,0,1/14,18,2352366165257762/2172387,17198362047,30,34⟩,
  ⟨⟨66999912,66999912/13,1/14⟩,1/12,2309657206808/12447237,8535/3111098,1392508928/1555549,1/14,6,44556231658625/161814081,66999913,18,25⟩,
  ⟨⟨201018,201018/13,1/14⟩,1/12,38437008/38443,26/6405,196608/2135,1/14,18/5,14090177408/17491565,201019,9,17⟩,
  ⟨⟨1083,1083/13,1/14⟩,0,29221/1036,9/1036,2432/259,1/14,18/7,1265/182,1084,2,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_5 : SunAt21.test z21_5 SunProfile.p21 r21_5 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_5 : Sun21Criterion.Local 21 5 171798691840 7 :=
  SunAt21.lower (z := z21_5) (xs := r21_5) rfl (by decide +kernel)
    SunProfile.field21 check21_5 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_6 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_6 : List SunGeo.Row := [
  ⟨⟨206158430208,824633720832/5,43/100⟩,89/4,824633720840/929,1/210,0,8/65,1,165545219701099/301925,11751030521921/65,29,37⟩,
  ⟨⟨20638034455,1836785066495/93,1/14⟩,1/12,247656413484/3337,1/278,0,1/14,18,5645678795704337/4344774,20638034456,30,34⟩,
  ⟨⟨80399894,80399894/13,1/14⟩,1/12,18970524781987370208/89914163500907,14159748719/7491666979349,221217370385940480/7491666979349,1/14,6,2751393911894249090002/8182188878582537,80399895,18,26⟩,
  ⟨⟨228566,17582,1/14⟩,1/12,42734496/38443,26/6405,196608/2135,1/14,18/5,1242395362/1345505,228567,9,17⟩,
  ⟨⟨1204,1204/13,1/14⟩,0,2165/74,9/1036,2432/259,1/14,18/7,99/13,1205,2,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_6 : SunAt21.test z21_6 SunProfile.p21 r21_6 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_6 : Sun21Criterion.Local 21 6 206158430208 7 :=
  SunAt21.lower (z := z21_6) (xs := r21_6) rfl (by decide +kernel)
    SunProfile.field21 check21_6 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_7 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_7 : List SunGeo.Row := [
  ⟨⟨240518168576,962072674304/5,43/100⟩,89/4,962072674312/929,1/210,0,8/65,1,193136089610603/301925,13709535608897/65,29,37⟩,
  ⟨⟨24077706865,2142915910985/93,1/14⟩,1/12,288932482404/3337,1/278,0,1/14,18,6586625261166707/4344774,24077706866,30,34⟩,
  ⟨⟨93799876,93799876/13,1/14⟩,1/12,27577241809930160808/115634584751041,18997142221/9634632300735,258086930741198848/9634632300735,1/14,6,4168500875874958363425/10522747212344731,93799877,18,26⟩,
  ⟨⟨258359,258359/13,1/14⟩,1/12,47382204/38443,26/6405,196608/2135,1/14,18/5,36760116623/34983130,258360,10,17⟩,
  ⟨⟨1335,1335/13,1/14⟩,0,31489/1036,9/1036,2432/259,1/14,18/7,1517/182,1336,3,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_7 : SunAt21.test z21_7 SunProfile.p21 r21_7 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_7 : Sun21Criterion.Local 21 7 240518168576 7 :=
  SunAt21.lower (z := z21_7) (xs := r21_7) rfl (by decide +kernel)
    SunProfile.field21 check21_7 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_8 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_8 : List SunGeo.Row := [
  ⟨⟨274877906944,1099511627776/5,43/100⟩,89/4,1099511627784/929,1/210,0,8/65,1,220726959520107/301925,15668040695873/65,29,37⟩,
  ⟨⟨27517379274,816348918462/31,1/14⟩,1/12,330208551312/3337,1/278,0,1/14,18,179227898246560/103447,27517379275,30,34⟩,
  ⟨⟨107199859,8246143,1/14⟩,1/12,9434915828700376812/35338751980153,5958634021/2944399445511,73739123461980160/2944399445511,1/14,6,225364486211499884337/494742527722142,107199860,18,26⟩,
  ⟨⟨289233,289233/13,1/14⟩,1/12,793746828/587347,187/48930,3014656/24465,1/14,18/5,90463182283/76355110,289234,10,18⟩,
  ⟨⟨1464,1464/13,1/14⟩,0,16325/518,9/1036,2432/259,1/14,18/7,823/91,1465,3,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_8 : SunAt21.test z21_8 SunProfile.p21 r21_8 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_8 : Sun21Criterion.Local 21 8 274877906944 7 :=
  SunAt21.lower (z := z21_8) (xs := r21_8) rfl (by decide +kernel)
    SunProfile.field21 check21_8 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_9 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_9 : List SunGeo.Row := [
  ⟨⟨309237645312,1236950581248/5,43/100⟩,89/4,1236950581256/929,1/210,0,8/65,1,248317829429611/301925,17626545782849/65,29,37⟩,
  ⟨⟨30957051683,2755177599787/93,1/14⟩,1/12,371484620220/3337,1/278,0,1/14,18,8468518191544333/4344774,30957051684,30,34⟩,
  ⟨⟨120599841,120599841/13,1/14⟩,1/12,8242964629970026028/27845904861791,14335964793/6960281551715,165913027101589504/6960281551715,1/14,6,2608106985460534052645/5067954684845962,120599842,18,26⟩,
  ⟨⟨320689,320689/13,1/14⟩,1/12,45491268/30913,187/48930,3014656/24465,1/14,18/5,37176309951/28130830,320690,10,18⟩,
  ⟨⟨1594,1594/13,1/14⟩,0,8455/259,9/1036,2432/259,1/14,18/7,888/91,1595,3,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_9 : SunAt21.test z21_9 SunProfile.p21 r21_9 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_9 : Sun21Criterion.Local 21 9 309237645312 7 :=
  SunAt21.lower (z := z21_9) (xs := r21_9) rfl (by decide +kernel)
    SunProfile.field21 check21_9 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_10 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_10 : List SunGeo.Row := [
  ⟨⟨343597383680,274877906944,43/100⟩,799/40,13743895347280/8119,1/183,0,8/65,1,9139690829753/527735,3917010173965/13,24,38⟩,
  ⟨⟨35506614719,28369785160481/839,1/42⟩,1/40,1420264588840/10121,1/253,0,1/42,18,264609318354177235/356643798,35506614720,29,35⟩,
  ⟨⟨143836696,143836696/41,1/42⟩,1/40,244886932372820690960/705503887058041,37060434241/17636670665595,395761410824470528/17636670665595,1/42,6,19112134187689853572085/607438846756973301,143836697,14,27⟩,
  ⟨⟨355786,355786/41,1/42⟩,1/40,3143639200/1957387,187/48930,3014656/24465,1/42,18/5,106290154190/1685310207,355787,5,18⟩,
  ⟨⟨1646,1646/41,1/42⟩,0,8572/259,9/1036,2432/259,1/42,18/7,1684/861,1647,0,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_10 : SunAt21.test z21_10 SunProfile.p21 r21_10 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_10 : Sun21Criterion.Local 21 10 343597383680 7 :=
  SunAt21.lower (z := z21_10) (xs := r21_10) rfl (by decide +kernel)
    SunProfile.field21 check21_10 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_11 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_11 : List SunGeo.Row := [
  ⟨⟨377957122048,1511828488192/5,43/100⟩,799/40,657316734000/353,1/183,0,8/65,1,2185578232683/114725,21543555956801/65,24,38⟩,
  ⟨⟨39057276191,31206763676609/839,1/42⟩,1/40,1562291047720/10121,1/253,0,1/42,18,291070250154802675/356643798,39057276192,29,35⟩,
  ⟨⟨158220365,158220365/41,1/42⟩,1/40,30223802303261230472/79752025946203,21126469375/9968475081541,217668774990446592/9968475081541,1/42,6,24058619263770062773717/686664943396807830,158220366,15,27⟩,
  ⟨⟨388446,388446/41,1/42⟩,1/40,3387936000/1957387,187/48930,3014656/24465,1/42,18/5,39774574956/561770069,388447,6,18⟩,
  ⟨⟨1774,1774/41,1/42⟩,0,8860/259,9/1036,2432/259,1/42,18/7,1748/861,1775,1,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_11 : SunAt21.test z21_11 SunProfile.p21 r21_11 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_11 : Sun21Criterion.Local 21 11 377957122048 7 :=
  SunAt21.lower (z := z21_11) (xs := r21_11) rfl (by decide +kernel)
    SunProfile.field21 check21_11 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_12 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_12 : List SunGeo.Row := [
  ⟨⟨412316860416,1649267441664/5,43/100⟩,799/40,16492674416720/8119,1/183,0,8/65,1,54838144554653/2638675,23502061043777/65,24,38⟩,
  ⟨⟨42607937663,34043742192737/839,1/42⟩,1/40,1704317506600/10121,1/253,0,1/42,18,317531181955428115/356643798,42607937664,29,35⟩,
  ⟨⟨172604035,172604035/41,1/42⟩,1/40,18278204979690904936/44476831913165,11861360905/5559307455123,118728422972194816/5559307455123,1/42,6,14778484475397211729681/382945522772350650,172604036,15,27⟩,
  ⟨⟨421234,10274,1/42⟩,1/40,3633190240/1957387,187/48930,3014656/24465,1/42,18/5,16147362962/205525635,421235,6,18⟩,
  ⟨⟨1902,1902/41,1/42⟩,0,9148/259,9/1036,2432/259,1/42,18/7,604/287,1903,1,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_12 : SunAt21.test z21_12 SunProfile.p21 r21_12 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_12 : Sun21Criterion.Local 21 12 412316860416 7 :=
  SunAt21.lower (z := z21_12) (xs := r21_12) rfl (by decide +kernel)
    SunProfile.field21 check21_12 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_13 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_13 : List SunGeo.Row := [
  ⟨⟨446676598784,1786706395136/5,43/100⟩,799/40,17867063951440/8119,1/183,0,8/65,1,4569845365969/202975,1958505086981/5,24,38⟩,
  ⟨⟨46158599135,36880720708865/839,1/42⟩,1/40,1846343965480/10121,1/253,0,1/42,18,343992113756053555/356643798,46158599136,29,35⟩,
  ⟨⟨186987705,186987705/41,1/42⟩,1/40,43486515827690172472/98155301706457,26318974245/12268754738951,257244916898332672/12268754738951,1/42,6,11869060974683575134369/281705715897531590,186987706,15,27⟩,
  ⟨⟨454113,454113/41,1/42⟩,1/40,3879125160/1957387,187/48930,3014656/24465,1/42,18/5,485097809747/5617700690,454114,6,18⟩,
  ⟨⟨2031,2031/41,1/42⟩,0,258127/7030,63/7030,32512/3515,1/42,18/7,1251/574,2032,1,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_13 : SunAt21.test z21_13 SunProfile.p21 r21_13 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_13 : Sun21Criterion.Local 21 13 446676598784 7 :=
  SunAt21.lower (z := z21_13) (xs := r21_13) rfl (by decide +kernel)
    SunProfile.field21 check21_13 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_14 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_14 : List SunGeo.Row := [
  ⟨⟨481036337152,1924145348608/5,43/100⟩,799/40,19241453486160/8119,1/183,0,8/65,1,63977834960541/2638675,27419071217729/65,24,38⟩,
  ⟨⟨49709260607,39717699224993/839,1/42⟩,1/40,1988370424360/10121,1/253,0,1/42,18,370453045556678995/356643798,49709260608,29,35⟩,
  ⟨⟨201371374,201371374/41,1/42⟩,1/40,510141193640725304960/1073569389468559,57830452999/26837788975389,554065972953088000/26837788975389,1/42,6,42209260705357087108748/924343244332429299,201371375,15,27⟩,
  ⟨⟨487061,487061/41,1/42⟩,1/40,4125576200/1957387,187/48930,3014656/24465,1/42,18/5,317355690545/3370620414,487062,6,18⟩,
  ⟨⟨2160,2160/41,1/42⟩,0,4210/111,1/111,1024/111,1/42,18/7,647/287,2161,1,11⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_14 : SunAt21.test z21_14 SunProfile.p21 r21_14 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_14 : Sun21Criterion.Local 21 14 481036337152 7 :=
  SunAt21.lower (z := z21_14) (xs := r21_14) rfl (by decide +kernel)
    SunProfile.field21 check21_14 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_15 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_15 : List SunGeo.Row := [
  ⟨⟨515396075520,412316860416,43/100⟩,799/40,20615843020880/8119,1/183,0,8/65,1,13709536032697/527735,5875515260941/13,24,38⟩,
  ⟨⟨53259922079,42554677741121/839,1/42⟩,1/40,2130396883240/10121,1/253,0,1/42,18,56701996765329205/50949114,53259922080,30,35⟩,
  ⟨⟨215755044,215755044/41,1/42⟩,1/40,591392216152164205360/1165585768269829,63022957869/29138068632799,593642114860974080/29138068632799,1/42,6,16454401070903284361421/334523115493440923,215755045,15,27⟩,
  ⟨⟨520062,520062/41,1/42⟩,1/40,4372423680/1957387,187/48930,3014656/24465,1/42,18/5,286412497068/2808850345,520063,6,18⟩,
  ⟨⟨2289,2289/41,1/42⟩,0,4339/111,1/111,1024/111,1/42,18/7,191/82,2290,1,11⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_15 : SunAt21.test z21_15 SunProfile.p21 r21_15 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_15 : Sun21Criterion.Local 21 15 515396075520 7 :=
  SunAt21.lower (z := z21_15) (xs := r21_15) rfl (by decide +kernel)
    SunProfile.field21 check21_15 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_16 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_16 : List SunGeo.Row := [
  ⟨⟨549755813888,2199023255552/5,43/100⟩,799/40,21990232555600/8119,1/183,0,8/65,1,73117525366429/2638675,31336081391681/65,24,38⟩,
  ⟨⟨56810583551,45391656257249/839,1/42⟩,1/40,2272423342120/10121,1/253,0,1/42,18,423374909157929875/356643798,56810583552,30,35⟩,
  ⟨⟨230138714,230138714/41,1/42⟩,1/40,678618220785480937760/1257602147071099,68215462739/31438348290209,633218256768860160/31438348290209,1/42,6,57069010006294560317878/1082795448628216239,230138715,15,27⟩,
  ⟨⟨553103,553103/41,1/42⟩,1/40,5551315400/2358173,213/58949,10485760/58949,1/42,18/5,448030474033/4060773906,553104,6,19⟩,
  ⟨⟨2412,2412/41,1/42⟩,0,219191278/5415949,49857/5415949,49418240/5415949,1/42,18/7,689/287,2413,1,11⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_16 : SunAt21.test z21_16 SunProfile.p21 r21_16 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_16 : Sun21Criterion.Local 21 16 549755813888 7 :=
  SunAt21.lower (z := z21_16) (xs := r21_16) rfl (by decide +kernel)
    SunProfile.field21 check21_16 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_17 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_17 : List SunGeo.Row := [
  ⟨⟨584115552256,12558484373504/25,89/200⟩,89/4,2336462209032/821,1/183,0,19/130,1,13472187127165323/1334125,32418413150273/65,33,38⟩,
  ⟨⟨66166560730,5888823904970/93,1/14⟩,1/12,793998728784/3037,1/253,0,1/14,18,8166839343016456/1977087,66166560731,31,35⟩,
  ⟨⟨283228610,283228610/13,1/14⟩,1/12,105153418013175233712/159022665225269,29149341353/13249459656993,13338351113338880/697339981947,1/14,6,2533631166655314319804/2067294647928497,283228611,20,28⟩,
  ⟨⟨716351,716351/13,1/14⟩,1/12,694218836/235867,213/58949,10485760/58949,1/14,18/5,655510703327/214638970,716352,11,19⟩,
  ⟨⟨3188,3188/13,1/14⟩,0,381256550/7626773,78569/7626773,65310720/7626773,1/14,18/7,1685/91,3189,4,11⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_17 : SunAt21.test z21_17 SunProfile.p21 r21_17 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_17 : Sun21Criterion.Local 21 17 584115552256 7 :=
  SunAt21.lower (z := z21_17) (xs := r21_17) rfl (by decide +kernel)
    SunProfile.field21 check21_17 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_18 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_18 : List SunGeo.Row := [
  ⟨⟨618475290624,13297218748416/25,89/200⟩,89/4,2473901162504/821,1/183,0,19/130,1,14264668722819467/1334125,34325378629697/65,33,38⟩,
  ⟨⟨70058711362,6235225311218/93,1/14⟩,1/12,840704536368/2797,1/233,0,1/14,18,7899014619795868/1820847,70058711363,32,36⟩,
  ⟨⟨325621468,325621468/13,1/14⟩,1/12,422476488287046706440/558071124135041,102751845797/46497364357437,874083475144048640/46497364357437,1/14,6,71637339912042811475805/50784472296288731,325621469,20,28⟩,
  ⟨⟨820115,820115/13,1/14⟩,1/12,782625764/235867,213/58949,10485760/58949,1/14,18/5,753748128923/214638970,820116,11,19⟩,
  ⟨⟨3594,3594/13,1/14⟩,0,483804436/8783467,93591/8783467,73625600/8783467,1/14,18/7,1888/91,3595,4,11⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_18 : SunAt21.test z21_18 SunProfile.p21 r21_18 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_18 : Sun21Criterion.Local 21 18 618475290624 7 :=
  SunAt21.lower (z := z21_18) (xs := r21_18) rfl (by decide +kernel)
    SunProfile.field21 check21_18 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_21 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_21 : List SunGeo.Row := [
  ⟨⟨721554505728,15513421873152/25,89/200⟩,89/4,577243604584/161,1/179,0,19/130,1,2856814677007359/261625,40046275067969/65,33,39⟩,
  ⟨⟨83359713084,2473004821492/31,1/14⟩,1/12,1000316557032/2797,1/233,0,1/14,18,3132894204149595/606949,83359713085,32,36⟩,
  ⟨⟨387442356,387442356/13,1/14⟩,1/12,121289197905353386824/135239361552293,25013837273/11267862309585,10947712186843136/593045384715,1/14,6,2954297461995204388475/1758111700179809,387442357,20,28⟩,
  ⟨⟨971585,971585/13,1/14⟩,1/12,911678204/235867,213/58949,10485760/58949,1/14,18/5,897150685253/214638970,971586,12,19⟩,
  ⟨⟨4187,4187/13,1/14⟩,0,1245071/19943,219/19943,163840/19943,1/14,18/7,4369/182,4188,4,12⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_21 : SunAt21.test z21_21 SunProfile.p21 r21_21 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_21 : Sun21Criterion.Local 21 21 721554505728 7 :=
  SunAt21.lower (z := z21_21) (xs := r21_21) rfl (by decide +kernel)
    SunProfile.field21 check21_21 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_32 : SunSpacing.Pattern := ⟨21,7,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_32 : List SunGeo.Row := [
  ⟨⟨1099511627776,23639499997184/25,89/200⟩,89/4,4398046511112/805,1/179,0,19/130,1,4353241412475903/261625,61022895341633/65,33,39⟩,
  ⟨⟨127024324699,11305164898211/93,1/14⟩,1/12,1524291896412/2797,1/233,0,1/14,18,28643604150245225/3641694,127024324700,32,36⟩,
  ⟨⟨590388352,590388352/13,1/14⟩,1/12,1457995124661288558312/891532521882227,205712168159/74277234142839,24762682305413120/74277234142839,1/14,6,196836511131596830189413/81129459491282657,590388353,21,29⟩,
  ⟨⟨1771662,1771662/13,1/14⟩,1/12,456368192/70353,114/35167,13107200/35167,1/14,18/5,83114031374/10670205,1771663,12,20⟩,
  ⟨⟨7027,7027/13,1/14⟩,0,1867031/19943,219/19943,163840/19943,1/14,18/7,7209/182,7028,5,12⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_32 : SunAt21.test z21_32 SunProfile.p21 r21_32 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_32 : Sun21Criterion.Local 21 32 1099511627776 7 :=
  SunAt21.lower (z := z21_32) (xs := r21_32) rfl (by decide +kernel)
    SunProfile.field21 check21_32 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_33 : SunSpacing.Pattern := ⟨21,6,1,2,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_33 : List SunGeo.Row := [
  ⟨⟨1133871366144,17291538333696/25,83/200⟩,127/12,13606456393752/2275,1/179,0,23/140,1,81790596136063/1625,33165737459747/35,35,39⟩,
  ⟨⟨69278294459,8798343396293/139,1/14⟩,1/12,831339533532/2797,1/233,0,1/14,9,23395626435684529/5442962,69278294460,32,36⟩,
  ⟨⟨321994218,24768786,1/14⟩,1/12,412710750181742107440/551140272770791,101442408547/45919902530187,864346650066288640/45919902530187,1/14,9/2,820310839267930146910/551140272770791,321994219,20,28⟩,
  ⟨⟨811233,811233/13,1/14⟩,1/12,775058300/235867,213/58949,10485760/58949,1/14,3,156120869155/42927794,811234,11,19⟩,
  ⟨⟨3559,3559/13,1/14⟩,0,59310457/1085469,11537/1085469,9113600/1085469,1/14,9/4,3741/182,3560,4,11⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_33 : SunAt21.test z21_33 SunProfile.p21 r21_33 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_33 : Sun21Criterion.Local 21 33 1133871366144 6 :=
  SunAt21.lower (z := z21_33) (xs := r21_33) rfl (by decide +kernel)
    SunProfile.field21 check21_33 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_42 : SunSpacing.Pattern := ⟨21,6,1,2,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_42 : List SunGeo.Row := [
  ⟨⟨1443109011456,22007412424704/25,83/200⟩,127/12,17317308137496/1411,1/107,0,23/140,1,2598021422527729/176375,6030134083589/5,33,40⟩,
  ⟨⟨142163113106,18054715364462/139,1/14⟩,1/12,1705957357296/2521,1/210,0,1/14,9,3073292333981504/350419,142163113107,33,37⟩,
  ⟨⟨733090230,733090230/13,1/14⟩,1/12,2251036367963622679968/1108565382200501,255800527337/92359131806097,30748032882442240/92359131806097,1/14,9/2,329522710326392748394298/100879449780245591,733090231,21,29⟩,
  ⟨⟨2199800,2199800/13,1/14⟩,1/12,1744823676723000/224709048517,40582417/18722372175,28064345489408/18722372175,1/14,3,207483192341815097/20448523415047,2199801,13,21⟩,
  ⟨⟨8411,647,1/14⟩,0,8345/77,9/1001,16384/1001,1/14,9/4,661/14,8412,5,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_42 : SunAt21.test z21_42 SunProfile.p21 r21_42 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_42 : Sun21Criterion.Local 21 42 1443109011456 6 :=
  SunAt21.lower (z := z21_42) (xs := r21_42) rfl (by decide +kernel)
    SunProfile.field21 check21_42 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_49 : SunSpacing.Pattern := ⟨21,6,1,2,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_49 : List SunGeo.Row := [
  ⟨⟨1683627180032,25675314495488/25,83/200⟩,127/12,20203526160408/1411,1/107,0,23/140,1,3031024992924913/176375,7035156430853/5,34,40⟩,
  ⟨⟨165856965290,21063834591830/139,1/14⟩,1/12,1990283583504/2521,1/210,0,1/14,9,25098554060392604/2452933,165856965291,33,37⟩,
  ⟨⟨855271935,855271935/13,1/14⟩,1/12,5988978766878356484/2528104414543,583371691/210626753571,70063876997120/210626753571,1/14,9/2,125247815270270669107/32865357389059,855271936,21,29⟩,
  ⟨⟨2566373,2566373/13,1/14⟩,1/12,1279322108989404/148132476727,28783483/12341974437,16370482282496/12341974437,1/14,3,321980992847047603/26960110764314,2566374,13,21⟩,
  ⟨⟨9356,9356/13,1/14⟩,0,116990/1001,9/1001,16384/1001,1/14,9/4,4769/91,9357,5,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_49 : SunAt21.test z21_49 SunProfile.p21 r21_49 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_49 : Sun21Criterion.Local 21 49 1683627180032 6 :=
  SunAt21.lower (z := z21_49) (xs := r21_49) rfl (by decide +kernel)
    SunProfile.field21 check21_49 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_64 : SunSpacing.Pattern := ⟨21,6,1,2,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_64 : List SunGeo.Row := [
  ⟨⟨2199023255552,33535104647168/25,83/200⟩,127/12,26388279066648/1411,1/107,0,23/140,1,27712228506432151/1234625,64321430224931/35,34,40⟩,
  ⟨⟨216629505685,27511947221995/139,1/14⟩,1/12,2599554068244/2521,1/210,0,1/14,9,65563569788953143/4905866,216629505686,33,37⟩,
  ⟨⟨1117089874,1117089874/13,1/14⟩,1/12,1915011216/619,1/361,0,1/14,9/2,280389614586/56329,1117089875,22,30⟩,
  ⟨⟨3351527,3351527/13,1/14⟩,1/12,40037737359972/3746073719,3914407/1560537849,1781570994176/1560537849,1/14,3,10734031948757045/681785416858,3351528,13,21⟩,
  ⟨⟨11578,11578/13,1/14⟩,0,136988/1001,9/1001,16384/1001,1/14,9/4,840/13,11579,6,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_64 : SunAt21.test z21_64 SunProfile.p21 r21_64 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_64 : Sun21Criterion.Local 21 64 2199023255552 6 :=
  SunAt21.lower (z := z21_64) (xs := r21_64) rfl (by decide +kernel)
    SunProfile.field21 check21_64 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_72 : SunSpacing.Pattern := ⟨21,6,1,2,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_72 : List SunGeo.Row := [
  ⟨⟨2473901162496,37726992728064/25,83/200⟩,127/12,1746283173528/83,1/107,0,23/140,1,1833897474682919/72625,72361609003043/35,34,40⟩,
  ⟨⟨243708193895,30950940624665/139,1/14⟩,1/12,2924498326764/2521,1/210,0,1/14,9,73759016011774273/4905866,243708193896,33,37⟩,
  ⟨⟨1256726108,1256726108/13,1/14⟩,1/12,15080713320/4333,1/361,0,1/14,9/2,315438309320/56329,1256726109,22,30⟩,
  ⟨⟨3770468,290036,1/14⟩,1/12,698150498806632/59034123001,12595189/4918460651,5344712982528/4918460651,1/14,3,1048522902186917/59034123001,3770469,14,21⟩,
  ⟨⟨12811,12811/13,1/14⟩,0,21155/143,9/1001,16384/1001,1/14,9/4,12993/182,12812,6,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_72 : SunAt21.test z21_72 SunProfile.p21 r21_72 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_72 : Sun21Criterion.Local 21 72 2473901162496 6 :=
  SunAt21.lower (z := z21_72) (xs := r21_72) rfl (by decide +kernel)
    SunProfile.field21 check21_72 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_77 : SunSpacing.Pattern := ⟨21,6,1,2,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_77 : List SunGeo.Row := [
  ⟨⟨2645699854336,40346922778624/25,83/200⟩,181/18,47622597378084/1819,1/91,0,23/140,1,426548234733421/227375,11055245819909/5,30,41⟩,
  ⟨⟨289441600337,52388929660997/199,1/20⟩,1/18,5209948806102/3295,1/183,0,1/20,9,32450745024391247/2622820,289441600338,33,38⟩,
  ⟨⟨1669010745,1669010745/19,1/20⟩,1/18,1254030925674888035838/271263879993487,292154314051/105475278091131,2692437864611840/8113482930087,1/20,9/2,66721899116136073427653/20616054879505012,1669010746,21,30⟩,
  ⟨⟨4879747,4879747/19,1/20⟩,1/18,77865432714/5269973,761/292734,153092096/146367,1/20,3,1094034743229/105399460,4879748,13,22⟩,
  ⟨⟨15596,15596/19,1/20⟩,0,173150/1001,9/1001,16384/1001,1/20,9/4,3994/95,15597,5,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_77 : SunAt21.test z21_77 SunProfile.p21 r21_77 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_77 : Sun21Criterion.Local 21 77 2645699854336 6 :=
  SunAt21.lower (z := z21_77) (xs := r21_77) rfl (by decide +kernel)
    SunProfile.field21 check21_77 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_128 : SunSpacing.Pattern := ⟨21,6,1,2,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_128 : List SunGeo.Row := [
  ⟨⟨4398046511104,67070209294336/25,83/200⟩,181/18,79164837199908/1819,1/91,0,23/140,1,4963470366962683/1591625,128642860449827/35,31,41⟩,
  ⟨⟨481149673287,87088090864947/199,1/20⟩,1/18,8660694119202/3295,1/183,0,1/20,9,53944095623180497/2622820,481149673288,34,38⟩,
  ⟨⟨2774459421,2774459421/19,1/20⟩,1/18,49940269614/6499,1/361,0,1/20,9/2,13286888633369/2469620,2774459422,22,31⟩,
  ⟨⟨8111206,8111206/19,1/20⟩,1/18,49894713972640176/2126687295629,938189805/354395760949,352966505136128/354395760949,1/20,3,7045404171000756557/404070586169510,8111207,14,22⟩,
  ⟨⟨24764,24764/19,1/20⟩,0,2381738/9737,75/9737,262144/9737,1/20,9/4,6286/95,24765,6,14⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_128 : SunAt21.test z21_128 SunProfile.p21 r21_128 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_128 : Sun21Criterion.Local 21 128 4398046511104 6 :=
  SunAt21.lower (z := z21_128) (xs := r21_128) rfl (by decide +kernel)
    SunProfile.field21 check21_128 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_1024 : SunSpacing.Pattern := ⟨21,5,2,1,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_1024 : List SunGeo.Row := [
  ⟨⟨35184372088832,536561674354688/25,83/200⟩,37/26,914793674309684/1727,1/65,0,11/50,1,4282892459304797093/1079375,686095255732249/25,41,44⟩,
  ⟨⟨1283506335608,6784247773928/9,1/4⟩,239/12,15402076027320/2387,1/179,0,1/4,1,1287677731215907/21483,962629751707,35,39⟩,
  ⟨⟨134964428252,32256498352228/251,1/14⟩,1/12,1619573139048/2797,1/233,0,1/14,16,41316592943428739/4914329,134964428253,32,36⟩,
  ⟨⟨627292659,627292659/13,1/14⟩,1/12,411659803850627907828/236914913756327,54666394979/19738353946779,6577640282521600/19738353946779,1/14,16/3,16473760741683015763433/6159787757664502,627292660,21,29⟩,
  ⟨⟨1882383,1882383/13,1/14⟩,1/12,481612580/70353,114/35167,13107200/35167,1/14,16/5,327209494687/38412738,1882384,13,20⟩,
  ⟨⟨7416,7416/13,1/14⟩,0,1952222/19943,219/19943,163840/19943,1/14,16/7,3799/91,7417,5,12⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_1024 : SunAt21.test z21_1024 SunProfile.p21 r21_1024 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_1024 : Sun21Criterion.Local 21 1024 35184372088832 5 :=
  SunAt21.lower (z := z21_1024) (xs := r21_1024) rfl (by decide +kernel)
    SunProfile.field21 check21_1024 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z21_1152 : SunSpacing.Pattern := ⟨21,5,2,1,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r21_1152 : List SunGeo.Row := [
  ⟨⟨39582418599936,603631883649024/25,83/200⟩,37/26,1029142883598388/1727,1/65,0,11/50,1,4818254016717767589/1079375,771857162698777/25,42,44⟩,
  ⟨⟨1443944627559,848030971741,1/4⟩,239/12,17327335530732/2387,1/179,0,1/4,1,643838865606999/9548,4331833882681/4,35,39⟩,
  ⟨⟨151834981783,36288560646137/251,1/14⟩,1/12,1822019781420/2521,1/210,0,1/14,16,82946691381890331/8858794,151834981784,33,37⟩,
  ⟨⟨782964999,782964999/13,1/14⟩,1/12,321082739552081716884/148052383812691,34163321407/12334851707607,4104991539200000/12334851707607,1/14,16/3,89947835445616691146343/26945533853909762,782965000,21,29⟩,
  ⟨⟨2349436,2349436/13,1/14⟩,1/12,6176935744858392/761755034603,142546655/63467707329,89920058687488/63467707329,1/14,16/5,3725115148525094239/346598540744365,2349437,13,21⟩,
  ⟨⟨8784,8784/13,1/14⟩,0,111842/1001,9/1001,16384/1001,1/14,16/7,4483/91,8785,5,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check21_1152 : SunAt21.test z21_1152 SunProfile.p21 r21_1152 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case21_1152 : Sun21Criterion.Local 21 1152 39582418599936 5 :=
  SunAt21.lower (z := z21_1152) (xs := r21_1152) rfl (by decide +kernel)
    SunProfile.field21 check21_1152 (by decide +kernel)

end SunCases
end

-- SunJoin21
section
namespace SunAdjust21
open SunCases

set_option maxHeartbeats 2000000 in
theorem jobs21 : Jobs 21 family21 := by
  unfold Jobs
  simp only [family21, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case21_1, case21_2, case21_3, case21_4, case21_5, case21_6, case21_7, case21_8, case21_9, case21_10, case21_11, case21_12, case21_13, case21_14, case21_15, case21_16, case21_17, case21_18, case21_21, case21_32, case21_33, case21_42, case21_49, case21_64, case21_72, case21_77, case21_128, case21_1024, case21_1152⟩

theorem part : Covered 21 family21 0 5 := combine checked21_0 (combine checked21_1 (combine checked21_2 (combine checked21_3 (checked21_4))))

end SunAdjust21
end

open SunAdjust SunAdjust21
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro n r J t hn hr cp hm pref peak lo hi
  obtain ⟨T,test⟩ := part t.val lo hi
  exact SunAdjust21.cover safe21 jobs21 hn hr cp hm pref peak
    (init_ok (Nat.add_pos_left hr _) safe21.2.2.2.2.2.2.2.1) test
