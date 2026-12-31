import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1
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

-- SunCheck32Part01
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_512 : batch plan32 512 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_516 : batch plan32 516 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_520 : batch plan32 520 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_524 : batch plan32 524 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_528 : batch plan32 528 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_532 : batch plan32 532 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_536 : batch plan32 536 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_540 : batch plan32 540 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_544 : batch plan32 544 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_548 : batch plan32 548 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_552 : batch plan32 552 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_556 : batch plan32 556 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_1 : RangeOK plan32 512 560 :=
  (stitch (stitch (stitch (ofBatch line32_512) (stitch (ofBatch line32_516) (ofBatch line32_520))) (stitch (ofBatch line32_524) (stitch (ofBatch line32_528) (ofBatch line32_532)))) (stitch (stitch (ofBatch line32_536) (stitch (ofBatch line32_540) (ofBatch line32_544))) (stitch (ofBatch line32_548) (stitch (ofBatch line32_552) (ofBatch line32_556)))))

end SunPack
end

-- SunCheck32Part02
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_560 : batch plan32 560 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_564 : batch plan32 564 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_568 : batch plan32 568 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_572 : batch plan32 572 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_576 : batch plan32 576 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_580 : batch plan32 580 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_584 : batch plan32 584 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_588 : batch plan32 588 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_592 : batch plan32 592 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_596 : batch plan32 596 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_600 : batch plan32 600 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_604 : batch plan32 604 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_2 : RangeOK plan32 560 608 :=
  (stitch (stitch (stitch (ofBatch line32_560) (stitch (ofBatch line32_564) (ofBatch line32_568))) (stitch (ofBatch line32_572) (stitch (ofBatch line32_576) (ofBatch line32_580)))) (stitch (stitch (ofBatch line32_584) (stitch (ofBatch line32_588) (ofBatch line32_592))) (stitch (ofBatch line32_596) (stitch (ofBatch line32_600) (ofBatch line32_604)))))

end SunPack
end

-- SunCheck32Part03
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_608 : batch plan32 608 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_612 : batch plan32 612 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_616 : batch plan32 616 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_620 : batch plan32 620 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_624 : batch plan32 624 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_628 : batch plan32 628 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_632 : batch plan32 632 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_636 : batch plan32 636 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_640 : batch plan32 640 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_644 : batch plan32 644 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_648 : batch plan32 648 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_652 : batch plan32 652 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_3 : RangeOK plan32 608 656 :=
  (stitch (stitch (stitch (ofBatch line32_608) (stitch (ofBatch line32_612) (ofBatch line32_616))) (stitch (ofBatch line32_620) (stitch (ofBatch line32_624) (ofBatch line32_628)))) (stitch (stitch (ofBatch line32_632) (stitch (ofBatch line32_636) (ofBatch line32_640))) (stitch (ofBatch line32_644) (stitch (ofBatch line32_648) (ofBatch line32_652)))))

end SunPack
end

-- SunCheck32Part04
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_656 : batch plan32 656 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_660 : batch plan32 660 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_664 : batch plan32 664 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_668 : batch plan32 668 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_672 : batch plan32 672 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_676 : batch plan32 676 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_680 : batch plan32 680 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_684 : batch plan32 684 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_688 : batch plan32 688 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_692 : batch plan32 692 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_696 : batch plan32 696 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_700 : batch plan32 700 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_4 : RangeOK plan32 656 704 :=
  (stitch (stitch (stitch (ofBatch line32_656) (stitch (ofBatch line32_660) (ofBatch line32_664))) (stitch (ofBatch line32_668) (stitch (ofBatch line32_672) (ofBatch line32_676)))) (stitch (stitch (ofBatch line32_680) (stitch (ofBatch line32_684) (ofBatch line32_688))) (stitch (ofBatch line32_692) (stitch (ofBatch line32_696) (ofBatch line32_700)))))

end SunPack
end

-- SunCheck32Part05
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_704 : batch plan32 704 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_708 : batch plan32 708 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_712 : batch plan32 712 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_716 : batch plan32 716 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_720 : batch plan32 720 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_724 : batch plan32 724 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_728 : batch plan32 728 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_732 : batch plan32 732 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_736 : batch plan32 736 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_740 : batch plan32 740 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_744 : batch plan32 744 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_748 : batch plan32 748 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_5 : RangeOK plan32 704 752 :=
  (stitch (stitch (stitch (ofBatch line32_704) (stitch (ofBatch line32_708) (ofBatch line32_712))) (stitch (ofBatch line32_716) (stitch (ofBatch line32_720) (ofBatch line32_724)))) (stitch (stitch (ofBatch line32_728) (stitch (ofBatch line32_732) (ofBatch line32_736))) (stitch (ofBatch line32_740) (stitch (ofBatch line32_744) (ofBatch line32_748)))))

end SunPack
end

-- SunCheck32Part06
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_752 : batch plan32 752 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_756 : batch plan32 756 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_760 : batch plan32 760 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_764 : batch plan32 764 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_768 : batch plan32 768 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_772 : batch plan32 772 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_776 : batch plan32 776 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_780 : batch plan32 780 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_784 : batch plan32 784 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_788 : batch plan32 788 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_792 : batch plan32 792 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_796 : batch plan32 796 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_6 : RangeOK plan32 752 800 :=
  (stitch (stitch (stitch (ofBatch line32_752) (stitch (ofBatch line32_756) (ofBatch line32_760))) (stitch (ofBatch line32_764) (stitch (ofBatch line32_768) (ofBatch line32_772)))) (stitch (stitch (ofBatch line32_776) (stitch (ofBatch line32_780) (ofBatch line32_784))) (stitch (ofBatch line32_788) (stitch (ofBatch line32_792) (ofBatch line32_796)))))

end SunPack
end

-- SunCheck32Part07
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_800 : batch plan32 800 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_804 : batch plan32 804 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_808 : batch plan32 808 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_812 : batch plan32 812 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_816 : batch plan32 816 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_820 : batch plan32 820 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_824 : batch plan32 824 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_828 : batch plan32 828 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_832 : batch plan32 832 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_836 : batch plan32 836 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_840 : batch plan32 840 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_844 : batch plan32 844 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_7 : RangeOK plan32 800 848 :=
  (stitch (stitch (stitch (ofBatch line32_800) (stitch (ofBatch line32_804) (ofBatch line32_808))) (stitch (ofBatch line32_812) (stitch (ofBatch line32_816) (ofBatch line32_820)))) (stitch (stitch (ofBatch line32_824) (stitch (ofBatch line32_828) (ofBatch line32_832))) (stitch (ofBatch line32_836) (stitch (ofBatch line32_840) (ofBatch line32_844)))))

end SunPack
end

-- SunCheck32Part08
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_848 : batch plan32 848 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_852 : batch plan32 852 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_856 : batch plan32 856 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_860 : batch plan32 860 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_864 : batch plan32 864 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_868 : batch plan32 868 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_872 : batch plan32 872 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_876 : batch plan32 876 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_880 : batch plan32 880 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_884 : batch plan32 884 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_888 : batch plan32 888 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_892 : batch plan32 892 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_8 : RangeOK plan32 848 896 :=
  (stitch (stitch (stitch (ofBatch line32_848) (stitch (ofBatch line32_852) (ofBatch line32_856))) (stitch (ofBatch line32_860) (stitch (ofBatch line32_864) (ofBatch line32_868)))) (stitch (stitch (ofBatch line32_872) (stitch (ofBatch line32_876) (ofBatch line32_880))) (stitch (ofBatch line32_884) (stitch (ofBatch line32_888) (ofBatch line32_892)))))

end SunPack
end

-- SunCheck32Part09
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_896 : batch plan32 896 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_900 : batch plan32 900 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_904 : batch plan32 904 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_908 : batch plan32 908 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_912 : batch plan32 912 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_916 : batch plan32 916 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_920 : batch plan32 920 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_924 : batch plan32 924 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_928 : batch plan32 928 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_932 : batch plan32 932 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_936 : batch plan32 936 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_940 : batch plan32 940 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_9 : RangeOK plan32 896 944 :=
  (stitch (stitch (stitch (ofBatch line32_896) (stitch (ofBatch line32_900) (ofBatch line32_904))) (stitch (ofBatch line32_908) (stitch (ofBatch line32_912) (ofBatch line32_916)))) (stitch (stitch (ofBatch line32_920) (stitch (ofBatch line32_924) (ofBatch line32_928))) (stitch (ofBatch line32_932) (stitch (ofBatch line32_936) (ofBatch line32_940)))))

end SunPack
end

-- SunCheck32Part10
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_944 : batch plan32 944 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_948 : batch plan32 948 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_952 : batch plan32 952 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_956 : batch plan32 956 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_960 : batch plan32 960 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_964 : batch plan32 964 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_968 : batch plan32 968 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_972 : batch plan32 972 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_976 : batch plan32 976 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_980 : batch plan32 980 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_984 : batch plan32 984 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_988 : batch plan32 988 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_10 : RangeOK plan32 944 992 :=
  (stitch (stitch (stitch (ofBatch line32_944) (stitch (ofBatch line32_948) (ofBatch line32_952))) (stitch (ofBatch line32_956) (stitch (ofBatch line32_960) (ofBatch line32_964)))) (stitch (stitch (ofBatch line32_968) (stitch (ofBatch line32_972) (ofBatch line32_976))) (stitch (ofBatch line32_980) (stitch (ofBatch line32_984) (ofBatch line32_988)))))

end SunPack
end

-- SunCheck32Part11
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_992 : batch plan32 992 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_996 : batch plan32 996 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1000 : batch plan32 1000 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1004 : batch plan32 1004 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1008 : batch plan32 1008 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1012 : batch plan32 1012 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1016 : batch plan32 1016 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1020 : batch plan32 1020 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1024 : batch plan32 1024 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1028 : batch plan32 1028 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1032 : batch plan32 1032 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1036 : batch plan32 1036 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_11 : RangeOK plan32 992 1040 :=
  (stitch (stitch (stitch (ofBatch line32_992) (stitch (ofBatch line32_996) (ofBatch line32_1000))) (stitch (ofBatch line32_1004) (stitch (ofBatch line32_1008) (ofBatch line32_1012)))) (stitch (stitch (ofBatch line32_1016) (stitch (ofBatch line32_1020) (ofBatch line32_1024))) (stitch (ofBatch line32_1028) (stitch (ofBatch line32_1032) (ofBatch line32_1036)))))

end SunPack
end

-- SunCheck32Part12
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1040 : batch plan32 1040 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1044 : batch plan32 1044 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1048 : batch plan32 1048 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1052 : batch plan32 1052 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1056 : batch plan32 1056 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1060 : batch plan32 1060 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1064 : batch plan32 1064 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1068 : batch plan32 1068 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1072 : batch plan32 1072 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1076 : batch plan32 1076 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1080 : batch plan32 1080 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1084 : batch plan32 1084 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_12 : RangeOK plan32 1040 1088 :=
  (stitch (stitch (stitch (ofBatch line32_1040) (stitch (ofBatch line32_1044) (ofBatch line32_1048))) (stitch (ofBatch line32_1052) (stitch (ofBatch line32_1056) (ofBatch line32_1060)))) (stitch (stitch (ofBatch line32_1064) (stitch (ofBatch line32_1068) (ofBatch line32_1072))) (stitch (ofBatch line32_1076) (stitch (ofBatch line32_1080) (ofBatch line32_1084)))))

end SunPack
end

-- SunCheck32Part13
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1088 : batch plan32 1088 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1092 : batch plan32 1092 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1096 : batch plan32 1096 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1100 : batch plan32 1100 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1104 : batch plan32 1104 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1108 : batch plan32 1108 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1112 : batch plan32 1112 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1116 : batch plan32 1116 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1120 : batch plan32 1120 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1124 : batch plan32 1124 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1128 : batch plan32 1128 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1132 : batch plan32 1132 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_13 : RangeOK plan32 1088 1136 :=
  (stitch (stitch (stitch (ofBatch line32_1088) (stitch (ofBatch line32_1092) (ofBatch line32_1096))) (stitch (ofBatch line32_1100) (stitch (ofBatch line32_1104) (ofBatch line32_1108)))) (stitch (stitch (ofBatch line32_1112) (stitch (ofBatch line32_1116) (ofBatch line32_1120))) (stitch (ofBatch line32_1124) (stitch (ofBatch line32_1128) (ofBatch line32_1132)))))

end SunPack
end

-- SunCheck32Part14
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1136 : batch plan32 1136 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1140 : batch plan32 1140 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1144 : batch plan32 1144 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1148 : batch plan32 1148 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1152 : batch plan32 1152 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1156 : batch plan32 1156 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1160 : batch plan32 1160 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1164 : batch plan32 1164 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1168 : batch plan32 1168 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1172 : batch plan32 1172 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1176 : batch plan32 1176 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1180 : batch plan32 1180 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_14 : RangeOK plan32 1136 1184 :=
  (stitch (stitch (stitch (ofBatch line32_1136) (stitch (ofBatch line32_1140) (ofBatch line32_1144))) (stitch (ofBatch line32_1148) (stitch (ofBatch line32_1152) (ofBatch line32_1156)))) (stitch (stitch (ofBatch line32_1160) (stitch (ofBatch line32_1164) (ofBatch line32_1168))) (stitch (ofBatch line32_1172) (stitch (ofBatch line32_1176) (ofBatch line32_1180)))))

end SunPack
end

-- SunCheck32Part15
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1184 : batch plan32 1184 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1188 : batch plan32 1188 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1192 : batch plan32 1192 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1196 : batch plan32 1196 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1200 : batch plan32 1200 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1204 : batch plan32 1204 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1208 : batch plan32 1208 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1212 : batch plan32 1212 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1216 : batch plan32 1216 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1220 : batch plan32 1220 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1224 : batch plan32 1224 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1228 : batch plan32 1228 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_15 : RangeOK plan32 1184 1232 :=
  (stitch (stitch (stitch (ofBatch line32_1184) (stitch (ofBatch line32_1188) (ofBatch line32_1192))) (stitch (ofBatch line32_1196) (stitch (ofBatch line32_1200) (ofBatch line32_1204)))) (stitch (stitch (ofBatch line32_1208) (stitch (ofBatch line32_1212) (ofBatch line32_1216))) (stitch (ofBatch line32_1220) (stitch (ofBatch line32_1224) (ofBatch line32_1228)))))

end SunPack
end

-- SunCheck32Part16
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1232 : batch plan32 1232 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1236 : batch plan32 1236 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1240 : batch plan32 1240 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1244 : batch plan32 1244 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1248 : batch plan32 1248 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1252 : batch plan32 1252 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1256 : batch plan32 1256 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1260 : batch plan32 1260 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1264 : batch plan32 1264 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1268 : batch plan32 1268 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1272 : batch plan32 1272 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1276 : batch plan32 1276 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_16 : RangeOK plan32 1232 1280 :=
  (stitch (stitch (stitch (ofBatch line32_1232) (stitch (ofBatch line32_1236) (ofBatch line32_1240))) (stitch (ofBatch line32_1244) (stitch (ofBatch line32_1248) (ofBatch line32_1252)))) (stitch (stitch (ofBatch line32_1256) (stitch (ofBatch line32_1260) (ofBatch line32_1264))) (stitch (ofBatch line32_1268) (stitch (ofBatch line32_1272) (ofBatch line32_1276)))))

end SunPack
end

-- SunCheck32Part17
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1280 : batch plan32 1280 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1284 : batch plan32 1284 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1288 : batch plan32 1288 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1292 : batch plan32 1292 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1296 : batch plan32 1296 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1300 : batch plan32 1300 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1304 : batch plan32 1304 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1308 : batch plan32 1308 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1312 : batch plan32 1312 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1316 : batch plan32 1316 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1320 : batch plan32 1320 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1324 : batch plan32 1324 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_17 : RangeOK plan32 1280 1328 :=
  (stitch (stitch (stitch (ofBatch line32_1280) (stitch (ofBatch line32_1284) (ofBatch line32_1288))) (stitch (ofBatch line32_1292) (stitch (ofBatch line32_1296) (ofBatch line32_1300)))) (stitch (stitch (ofBatch line32_1304) (stitch (ofBatch line32_1308) (ofBatch line32_1312))) (stitch (ofBatch line32_1316) (stitch (ofBatch line32_1320) (ofBatch line32_1324)))))

end SunPack
end

-- SunCheck32Part18
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1328 : batch plan32 1328 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1332 : batch plan32 1332 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1336 : batch plan32 1336 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1340 : batch plan32 1340 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1344 : batch plan32 1344 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1348 : batch plan32 1348 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1352 : batch plan32 1352 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1356 : batch plan32 1356 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1360 : batch plan32 1360 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1364 : batch plan32 1364 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1368 : batch plan32 1368 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1372 : batch plan32 1372 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_18 : RangeOK plan32 1328 1376 :=
  (stitch (stitch (stitch (ofBatch line32_1328) (stitch (ofBatch line32_1332) (ofBatch line32_1336))) (stitch (ofBatch line32_1340) (stitch (ofBatch line32_1344) (ofBatch line32_1348)))) (stitch (stitch (ofBatch line32_1352) (stitch (ofBatch line32_1356) (ofBatch line32_1360))) (stitch (ofBatch line32_1364) (stitch (ofBatch line32_1368) (ofBatch line32_1372)))))

end SunPack
end

-- SunCheck32Part19
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1376 : batch plan32 1376 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1380 : batch plan32 1380 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1384 : batch plan32 1384 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1388 : batch plan32 1388 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1392 : batch plan32 1392 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1396 : batch plan32 1396 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1400 : batch plan32 1400 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1404 : batch plan32 1404 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1408 : batch plan32 1408 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1412 : batch plan32 1412 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1416 : batch plan32 1416 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1420 : batch plan32 1420 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_19 : RangeOK plan32 1376 1424 :=
  (stitch (stitch (stitch (ofBatch line32_1376) (stitch (ofBatch line32_1380) (ofBatch line32_1384))) (stitch (ofBatch line32_1388) (stitch (ofBatch line32_1392) (ofBatch line32_1396)))) (stitch (stitch (ofBatch line32_1400) (stitch (ofBatch line32_1404) (ofBatch line32_1408))) (stitch (ofBatch line32_1412) (stitch (ofBatch line32_1416) (ofBatch line32_1420)))))

end SunPack
end

-- SunCheck32Part20
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1424 : batch plan32 1424 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1428 : batch plan32 1428 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1432 : batch plan32 1432 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1436 : batch plan32 1436 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1440 : batch plan32 1440 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1444 : batch plan32 1444 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1448 : batch plan32 1448 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1452 : batch plan32 1452 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1456 : batch plan32 1456 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1460 : batch plan32 1460 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1464 : batch plan32 1464 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1468 : batch plan32 1468 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_20 : RangeOK plan32 1424 1472 :=
  (stitch (stitch (stitch (ofBatch line32_1424) (stitch (ofBatch line32_1428) (ofBatch line32_1432))) (stitch (ofBatch line32_1436) (stitch (ofBatch line32_1440) (ofBatch line32_1444)))) (stitch (stitch (ofBatch line32_1448) (stitch (ofBatch line32_1452) (ofBatch line32_1456))) (stitch (ofBatch line32_1460) (stitch (ofBatch line32_1464) (ofBatch line32_1468)))))

end SunPack
end

-- SunCheck32Part21
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1472 : batch plan32 1472 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1476 : batch plan32 1476 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1480 : batch plan32 1480 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1484 : batch plan32 1484 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1488 : batch plan32 1488 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1492 : batch plan32 1492 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1496 : batch plan32 1496 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1500 : batch plan32 1500 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1504 : batch plan32 1504 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1508 : batch plan32 1508 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1512 : batch plan32 1512 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1516 : batch plan32 1516 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_21 : RangeOK plan32 1472 1520 :=
  (stitch (stitch (stitch (ofBatch line32_1472) (stitch (ofBatch line32_1476) (ofBatch line32_1480))) (stitch (ofBatch line32_1484) (stitch (ofBatch line32_1488) (ofBatch line32_1492)))) (stitch (stitch (ofBatch line32_1496) (stitch (ofBatch line32_1500) (ofBatch line32_1504))) (stitch (ofBatch line32_1508) (stitch (ofBatch line32_1512) (ofBatch line32_1516)))))

end SunPack
end

-- SunCheck32Part22
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1520 : batch plan32 1520 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1524 : batch plan32 1524 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1528 : batch plan32 1528 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1532 : batch plan32 1532 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1536 : batch plan32 1536 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1540 : batch plan32 1540 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1544 : batch plan32 1544 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1548 : batch plan32 1548 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1552 : batch plan32 1552 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1556 : batch plan32 1556 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1560 : batch plan32 1560 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1564 : batch plan32 1564 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_22 : RangeOK plan32 1520 1568 :=
  (stitch (stitch (stitch (ofBatch line32_1520) (stitch (ofBatch line32_1524) (ofBatch line32_1528))) (stitch (ofBatch line32_1532) (stitch (ofBatch line32_1536) (ofBatch line32_1540)))) (stitch (stitch (ofBatch line32_1544) (stitch (ofBatch line32_1548) (ofBatch line32_1552))) (stitch (ofBatch line32_1556) (stitch (ofBatch line32_1560) (ofBatch line32_1564)))))

end SunPack
end

-- SunCheck32Part23
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1568 : batch plan32 1568 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1572 : batch plan32 1572 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1576 : batch plan32 1576 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1580 : batch plan32 1580 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1584 : batch plan32 1584 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1588 : batch plan32 1588 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1592 : batch plan32 1592 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1596 : batch plan32 1596 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1600 : batch plan32 1600 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1604 : batch plan32 1604 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1608 : batch plan32 1608 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1612 : batch plan32 1612 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_23 : RangeOK plan32 1568 1616 :=
  (stitch (stitch (stitch (ofBatch line32_1568) (stitch (ofBatch line32_1572) (ofBatch line32_1576))) (stitch (ofBatch line32_1580) (stitch (ofBatch line32_1584) (ofBatch line32_1588)))) (stitch (stitch (ofBatch line32_1592) (stitch (ofBatch line32_1596) (ofBatch line32_1600))) (stitch (ofBatch line32_1604) (stitch (ofBatch line32_1608) (ofBatch line32_1612)))))

end SunPack
end

-- SunCheck32Part24
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1616 : batch plan32 1616 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1620 : batch plan32 1620 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1624 : batch plan32 1624 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1628 : batch plan32 1628 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1632 : batch plan32 1632 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1636 : batch plan32 1636 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1640 : batch plan32 1640 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1644 : batch plan32 1644 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1648 : batch plan32 1648 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1652 : batch plan32 1652 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1656 : batch plan32 1656 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1660 : batch plan32 1660 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_24 : RangeOK plan32 1616 1664 :=
  (stitch (stitch (stitch (ofBatch line32_1616) (stitch (ofBatch line32_1620) (ofBatch line32_1624))) (stitch (ofBatch line32_1628) (stitch (ofBatch line32_1632) (ofBatch line32_1636)))) (stitch (stitch (ofBatch line32_1640) (stitch (ofBatch line32_1644) (ofBatch line32_1648))) (stitch (ofBatch line32_1652) (stitch (ofBatch line32_1656) (ofBatch line32_1660)))))

end SunPack
end

-- SunCheck32Part25
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1664 : batch plan32 1664 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1668 : batch plan32 1668 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1672 : batch plan32 1672 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1676 : batch plan32 1676 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1680 : batch plan32 1680 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1684 : batch plan32 1684 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1688 : batch plan32 1688 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1692 : batch plan32 1692 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1696 : batch plan32 1696 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1700 : batch plan32 1700 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1704 : batch plan32 1704 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1708 : batch plan32 1708 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_25 : RangeOK plan32 1664 1712 :=
  (stitch (stitch (stitch (ofBatch line32_1664) (stitch (ofBatch line32_1668) (ofBatch line32_1672))) (stitch (ofBatch line32_1676) (stitch (ofBatch line32_1680) (ofBatch line32_1684)))) (stitch (stitch (ofBatch line32_1688) (stitch (ofBatch line32_1692) (ofBatch line32_1696))) (stitch (ofBatch line32_1700) (stitch (ofBatch line32_1704) (ofBatch line32_1708)))))

end SunPack
end

-- SunCheck32Part26
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1712 : batch plan32 1712 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1716 : batch plan32 1716 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1720 : batch plan32 1720 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1724 : batch plan32 1724 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1728 : batch plan32 1728 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1732 : batch plan32 1732 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1736 : batch plan32 1736 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1740 : batch plan32 1740 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1744 : batch plan32 1744 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1748 : batch plan32 1748 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1752 : batch plan32 1752 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1756 : batch plan32 1756 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_26 : RangeOK plan32 1712 1760 :=
  (stitch (stitch (stitch (ofBatch line32_1712) (stitch (ofBatch line32_1716) (ofBatch line32_1720))) (stitch (ofBatch line32_1724) (stitch (ofBatch line32_1728) (ofBatch line32_1732)))) (stitch (stitch (ofBatch line32_1736) (stitch (ofBatch line32_1740) (ofBatch line32_1744))) (stitch (ofBatch line32_1748) (stitch (ofBatch line32_1752) (ofBatch line32_1756)))))

end SunPack
end

-- SunCheck32Part27
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1760 : batch plan32 1760 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1764 : batch plan32 1764 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1768 : batch plan32 1768 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1772 : batch plan32 1772 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1776 : batch plan32 1776 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1780 : batch plan32 1780 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1784 : batch plan32 1784 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1788 : batch plan32 1788 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1792 : batch plan32 1792 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1796 : batch plan32 1796 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1800 : batch plan32 1800 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1804 : batch plan32 1804 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_27 : RangeOK plan32 1760 1808 :=
  (stitch (stitch (stitch (ofBatch line32_1760) (stitch (ofBatch line32_1764) (ofBatch line32_1768))) (stitch (ofBatch line32_1772) (stitch (ofBatch line32_1776) (ofBatch line32_1780)))) (stitch (stitch (ofBatch line32_1784) (stitch (ofBatch line32_1788) (ofBatch line32_1792))) (stitch (ofBatch line32_1796) (stitch (ofBatch line32_1800) (ofBatch line32_1804)))))

end SunPack
end

-- SunCheck32Part28
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1808 : batch plan32 1808 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1812 : batch plan32 1812 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1816 : batch plan32 1816 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1820 : batch plan32 1820 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1824 : batch plan32 1824 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1828 : batch plan32 1828 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1832 : batch plan32 1832 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1836 : batch plan32 1836 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1840 : batch plan32 1840 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1844 : batch plan32 1844 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1848 : batch plan32 1848 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1852 : batch plan32 1852 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_28 : RangeOK plan32 1808 1856 :=
  (stitch (stitch (stitch (ofBatch line32_1808) (stitch (ofBatch line32_1812) (ofBatch line32_1816))) (stitch (ofBatch line32_1820) (stitch (ofBatch line32_1824) (ofBatch line32_1828)))) (stitch (stitch (ofBatch line32_1832) (stitch (ofBatch line32_1836) (ofBatch line32_1840))) (stitch (ofBatch line32_1844) (stitch (ofBatch line32_1848) (ofBatch line32_1852)))))

end SunPack
end

-- SunCheck32Part29
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1856 : batch plan32 1856 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1860 : batch plan32 1860 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1864 : batch plan32 1864 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1868 : batch plan32 1868 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1872 : batch plan32 1872 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1876 : batch plan32 1876 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1880 : batch plan32 1880 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1884 : batch plan32 1884 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1888 : batch plan32 1888 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1892 : batch plan32 1892 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1896 : batch plan32 1896 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1900 : batch plan32 1900 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_29 : RangeOK plan32 1856 1904 :=
  (stitch (stitch (stitch (ofBatch line32_1856) (stitch (ofBatch line32_1860) (ofBatch line32_1864))) (stitch (ofBatch line32_1868) (stitch (ofBatch line32_1872) (ofBatch line32_1876)))) (stitch (stitch (ofBatch line32_1880) (stitch (ofBatch line32_1884) (ofBatch line32_1888))) (stitch (ofBatch line32_1892) (stitch (ofBatch line32_1896) (ofBatch line32_1900)))))

end SunPack
end

-- SunCheck32Part30
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1904 : batch plan32 1904 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1908 : batch plan32 1908 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1912 : batch plan32 1912 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1916 : batch plan32 1916 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1920 : batch plan32 1920 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1924 : batch plan32 1924 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1928 : batch plan32 1928 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1932 : batch plan32 1932 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1936 : batch plan32 1936 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1940 : batch plan32 1940 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1944 : batch plan32 1944 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1948 : batch plan32 1948 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_30 : RangeOK plan32 1904 1952 :=
  (stitch (stitch (stitch (ofBatch line32_1904) (stitch (ofBatch line32_1908) (ofBatch line32_1912))) (stitch (ofBatch line32_1916) (stitch (ofBatch line32_1920) (ofBatch line32_1924)))) (stitch (stitch (ofBatch line32_1928) (stitch (ofBatch line32_1932) (ofBatch line32_1936))) (stitch (ofBatch line32_1940) (stitch (ofBatch line32_1944) (ofBatch line32_1948)))))

end SunPack
end

-- SunCheck32Part31
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1952 : batch plan32 1952 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1956 : batch plan32 1956 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1960 : batch plan32 1960 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1964 : batch plan32 1964 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1968 : batch plan32 1968 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1972 : batch plan32 1972 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1976 : batch plan32 1976 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1980 : batch plan32 1980 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1984 : batch plan32 1984 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1988 : batch plan32 1988 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1992 : batch plan32 1992 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_1996 : batch plan32 1996 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_31 : RangeOK plan32 1952 2000 :=
  (stitch (stitch (stitch (ofBatch line32_1952) (stitch (ofBatch line32_1956) (ofBatch line32_1960))) (stitch (ofBatch line32_1964) (stitch (ofBatch line32_1968) (ofBatch line32_1972)))) (stitch (stitch (ofBatch line32_1976) (stitch (ofBatch line32_1980) (ofBatch line32_1984))) (stitch (ofBatch line32_1988) (stitch (ofBatch line32_1992) (ofBatch line32_1996)))))

end SunPack
end

-- SunCheck32Part32
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2000 : batch plan32 2000 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2004 : batch plan32 2004 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2008 : batch plan32 2008 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2012 : batch plan32 2012 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2016 : batch plan32 2016 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2020 : batch plan32 2020 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2024 : batch plan32 2024 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2028 : batch plan32 2028 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2032 : batch plan32 2032 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2036 : batch plan32 2036 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2040 : batch plan32 2040 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2044 : batch plan32 2044 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_32 : RangeOK plan32 2000 2048 :=
  (stitch (stitch (stitch (ofBatch line32_2000) (stitch (ofBatch line32_2004) (ofBatch line32_2008))) (stitch (ofBatch line32_2012) (stitch (ofBatch line32_2016) (ofBatch line32_2020)))) (stitch (stitch (ofBatch line32_2024) (stitch (ofBatch line32_2028) (ofBatch line32_2032))) (stitch (ofBatch line32_2036) (stitch (ofBatch line32_2040) (ofBatch line32_2044)))))

end SunPack
end

-- SunCheck32Part33
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2048 : batch plan32 2048 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2052 : batch plan32 2052 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2056 : batch plan32 2056 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2060 : batch plan32 2060 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2064 : batch plan32 2064 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2068 : batch plan32 2068 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2072 : batch plan32 2072 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2076 : batch plan32 2076 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2080 : batch plan32 2080 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2084 : batch plan32 2084 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2088 : batch plan32 2088 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2092 : batch plan32 2092 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_33 : RangeOK plan32 2048 2096 :=
  (stitch (stitch (stitch (ofBatch line32_2048) (stitch (ofBatch line32_2052) (ofBatch line32_2056))) (stitch (ofBatch line32_2060) (stitch (ofBatch line32_2064) (ofBatch line32_2068)))) (stitch (stitch (ofBatch line32_2072) (stitch (ofBatch line32_2076) (ofBatch line32_2080))) (stitch (ofBatch line32_2084) (stitch (ofBatch line32_2088) (ofBatch line32_2092)))))

end SunPack
end

-- SunCheck32Part34
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2096 : batch plan32 2096 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2100 : batch plan32 2100 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2104 : batch plan32 2104 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2108 : batch plan32 2108 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2112 : batch plan32 2112 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2116 : batch plan32 2116 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2120 : batch plan32 2120 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2124 : batch plan32 2124 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2128 : batch plan32 2128 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2132 : batch plan32 2132 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2136 : batch plan32 2136 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2140 : batch plan32 2140 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_34 : RangeOK plan32 2096 2144 :=
  (stitch (stitch (stitch (ofBatch line32_2096) (stitch (ofBatch line32_2100) (ofBatch line32_2104))) (stitch (ofBatch line32_2108) (stitch (ofBatch line32_2112) (ofBatch line32_2116)))) (stitch (stitch (ofBatch line32_2120) (stitch (ofBatch line32_2124) (ofBatch line32_2128))) (stitch (ofBatch line32_2132) (stitch (ofBatch line32_2136) (ofBatch line32_2140)))))

end SunPack
end

-- SunCheck32Part35
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2144 : batch plan32 2144 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2148 : batch plan32 2148 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2152 : batch plan32 2152 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2156 : batch plan32 2156 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2160 : batch plan32 2160 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2164 : batch plan32 2164 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2168 : batch plan32 2168 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2172 : batch plan32 2172 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2176 : batch plan32 2176 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2180 : batch plan32 2180 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2184 : batch plan32 2184 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2188 : batch plan32 2188 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_35 : RangeOK plan32 2144 2192 :=
  (stitch (stitch (stitch (ofBatch line32_2144) (stitch (ofBatch line32_2148) (ofBatch line32_2152))) (stitch (ofBatch line32_2156) (stitch (ofBatch line32_2160) (ofBatch line32_2164)))) (stitch (stitch (ofBatch line32_2168) (stitch (ofBatch line32_2172) (ofBatch line32_2176))) (stitch (ofBatch line32_2180) (stitch (ofBatch line32_2184) (ofBatch line32_2188)))))

end SunPack
end

-- SunCheck32Part36
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2192 : batch plan32 2192 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2196 : batch plan32 2196 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2200 : batch plan32 2200 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2204 : batch plan32 2204 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2208 : batch plan32 2208 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2212 : batch plan32 2212 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2216 : batch plan32 2216 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2220 : batch plan32 2220 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2224 : batch plan32 2224 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2228 : batch plan32 2228 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2232 : batch plan32 2232 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2236 : batch plan32 2236 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_36 : RangeOK plan32 2192 2240 :=
  (stitch (stitch (stitch (ofBatch line32_2192) (stitch (ofBatch line32_2196) (ofBatch line32_2200))) (stitch (ofBatch line32_2204) (stitch (ofBatch line32_2208) (ofBatch line32_2212)))) (stitch (stitch (ofBatch line32_2216) (stitch (ofBatch line32_2220) (ofBatch line32_2224))) (stitch (ofBatch line32_2228) (stitch (ofBatch line32_2232) (ofBatch line32_2236)))))

end SunPack
end

-- SunCheck32Part37
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2240 : batch plan32 2240 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2244 : batch plan32 2244 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2248 : batch plan32 2248 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2252 : batch plan32 2252 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2256 : batch plan32 2256 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2260 : batch plan32 2260 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2264 : batch plan32 2264 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2268 : batch plan32 2268 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2272 : batch plan32 2272 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2276 : batch plan32 2276 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2280 : batch plan32 2280 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2284 : batch plan32 2284 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_37 : RangeOK plan32 2240 2288 :=
  (stitch (stitch (stitch (ofBatch line32_2240) (stitch (ofBatch line32_2244) (ofBatch line32_2248))) (stitch (ofBatch line32_2252) (stitch (ofBatch line32_2256) (ofBatch line32_2260)))) (stitch (stitch (ofBatch line32_2264) (stitch (ofBatch line32_2268) (ofBatch line32_2272))) (stitch (ofBatch line32_2276) (stitch (ofBatch line32_2280) (ofBatch line32_2284)))))

end SunPack
end

-- SunCheck32Part38
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2288 : batch plan32 2288 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2292 : batch plan32 2292 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2296 : batch plan32 2296 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2300 : batch plan32 2300 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2304 : batch plan32 2304 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2308 : batch plan32 2308 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2312 : batch plan32 2312 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2316 : batch plan32 2316 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2320 : batch plan32 2320 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2324 : batch plan32 2324 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2328 : batch plan32 2328 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2332 : batch plan32 2332 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_38 : RangeOK plan32 2288 2336 :=
  (stitch (stitch (stitch (ofBatch line32_2288) (stitch (ofBatch line32_2292) (ofBatch line32_2296))) (stitch (ofBatch line32_2300) (stitch (ofBatch line32_2304) (ofBatch line32_2308)))) (stitch (stitch (ofBatch line32_2312) (stitch (ofBatch line32_2316) (ofBatch line32_2320))) (stitch (ofBatch line32_2324) (stitch (ofBatch line32_2328) (ofBatch line32_2332)))))

end SunPack
end

-- SunCheck32Part39
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2336 : batch plan32 2336 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2340 : batch plan32 2340 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2344 : batch plan32 2344 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2348 : batch plan32 2348 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2352 : batch plan32 2352 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2356 : batch plan32 2356 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2360 : batch plan32 2360 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2364 : batch plan32 2364 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2368 : batch plan32 2368 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2372 : batch plan32 2372 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2376 : batch plan32 2376 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2380 : batch plan32 2380 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_39 : RangeOK plan32 2336 2384 :=
  (stitch (stitch (stitch (ofBatch line32_2336) (stitch (ofBatch line32_2340) (ofBatch line32_2344))) (stitch (ofBatch line32_2348) (stitch (ofBatch line32_2352) (ofBatch line32_2356)))) (stitch (stitch (ofBatch line32_2360) (stitch (ofBatch line32_2364) (ofBatch line32_2368))) (stitch (ofBatch line32_2372) (stitch (ofBatch line32_2376) (ofBatch line32_2380)))))

end SunPack
end

-- SunCheck32Part40
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2384 : batch plan32 2384 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2388 : batch plan32 2388 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2392 : batch plan32 2392 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2396 : batch plan32 2396 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2400 : batch plan32 2400 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2404 : batch plan32 2404 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2408 : batch plan32 2408 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2412 : batch plan32 2412 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2416 : batch plan32 2416 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2420 : batch plan32 2420 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2424 : batch plan32 2424 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2428 : batch plan32 2428 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_40 : RangeOK plan32 2384 2432 :=
  (stitch (stitch (stitch (ofBatch line32_2384) (stitch (ofBatch line32_2388) (ofBatch line32_2392))) (stitch (ofBatch line32_2396) (stitch (ofBatch line32_2400) (ofBatch line32_2404)))) (stitch (stitch (ofBatch line32_2408) (stitch (ofBatch line32_2412) (ofBatch line32_2416))) (stitch (ofBatch line32_2420) (stitch (ofBatch line32_2424) (ofBatch line32_2428)))))

end SunPack
end

-- SunCheck32Part41
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2432 : batch plan32 2432 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2436 : batch plan32 2436 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2440 : batch plan32 2440 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2444 : batch plan32 2444 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2448 : batch plan32 2448 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2452 : batch plan32 2452 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2456 : batch plan32 2456 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2460 : batch plan32 2460 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2464 : batch plan32 2464 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2468 : batch plan32 2468 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2472 : batch plan32 2472 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2476 : batch plan32 2476 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_41 : RangeOK plan32 2432 2480 :=
  (stitch (stitch (stitch (ofBatch line32_2432) (stitch (ofBatch line32_2436) (ofBatch line32_2440))) (stitch (ofBatch line32_2444) (stitch (ofBatch line32_2448) (ofBatch line32_2452)))) (stitch (stitch (ofBatch line32_2456) (stitch (ofBatch line32_2460) (ofBatch line32_2464))) (stitch (ofBatch line32_2468) (stitch (ofBatch line32_2472) (ofBatch line32_2476)))))

end SunPack
end

-- SunCheck32Part42
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2480 : batch plan32 2480 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2484 : batch plan32 2484 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2488 : batch plan32 2488 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2492 : batch plan32 2492 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2496 : batch plan32 2496 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2500 : batch plan32 2500 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2504 : batch plan32 2504 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2508 : batch plan32 2508 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2512 : batch plan32 2512 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2516 : batch plan32 2516 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2520 : batch plan32 2520 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2524 : batch plan32 2524 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_42 : RangeOK plan32 2480 2528 :=
  (stitch (stitch (stitch (ofBatch line32_2480) (stitch (ofBatch line32_2484) (ofBatch line32_2488))) (stitch (ofBatch line32_2492) (stitch (ofBatch line32_2496) (ofBatch line32_2500)))) (stitch (stitch (ofBatch line32_2504) (stitch (ofBatch line32_2508) (ofBatch line32_2512))) (stitch (ofBatch line32_2516) (stitch (ofBatch line32_2520) (ofBatch line32_2524)))))

end SunPack
end

-- SunCheck32Part43
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2528 : batch plan32 2528 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2532 : batch plan32 2532 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2536 : batch plan32 2536 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2540 : batch plan32 2540 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2544 : batch plan32 2544 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2548 : batch plan32 2548 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2552 : batch plan32 2552 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2556 : batch plan32 2556 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2560 : batch plan32 2560 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2564 : batch plan32 2564 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2568 : batch plan32 2568 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2572 : batch plan32 2572 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_43 : RangeOK plan32 2528 2576 :=
  (stitch (stitch (stitch (ofBatch line32_2528) (stitch (ofBatch line32_2532) (ofBatch line32_2536))) (stitch (ofBatch line32_2540) (stitch (ofBatch line32_2544) (ofBatch line32_2548)))) (stitch (stitch (ofBatch line32_2552) (stitch (ofBatch line32_2556) (ofBatch line32_2560))) (stitch (ofBatch line32_2564) (stitch (ofBatch line32_2568) (ofBatch line32_2572)))))

end SunPack
end

-- SunCheck32Part44
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2576 : batch plan32 2576 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2580 : batch plan32 2580 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2584 : batch plan32 2584 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2588 : batch plan32 2588 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2592 : batch plan32 2592 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2596 : batch plan32 2596 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2600 : batch plan32 2600 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2604 : batch plan32 2604 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2608 : batch plan32 2608 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2612 : batch plan32 2612 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2616 : batch plan32 2616 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2620 : batch plan32 2620 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_44 : RangeOK plan32 2576 2624 :=
  (stitch (stitch (stitch (ofBatch line32_2576) (stitch (ofBatch line32_2580) (ofBatch line32_2584))) (stitch (ofBatch line32_2588) (stitch (ofBatch line32_2592) (ofBatch line32_2596)))) (stitch (stitch (ofBatch line32_2600) (stitch (ofBatch line32_2604) (ofBatch line32_2608))) (stitch (ofBatch line32_2612) (stitch (ofBatch line32_2616) (ofBatch line32_2620)))))

end SunPack
end

-- SunCheck32Part45
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2624 : batch plan32 2624 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2628 : batch plan32 2628 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2632 : batch plan32 2632 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2636 : batch plan32 2636 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2640 : batch plan32 2640 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2644 : batch plan32 2644 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2648 : batch plan32 2648 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2652 : batch plan32 2652 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2656 : batch plan32 2656 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2660 : batch plan32 2660 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2664 : batch plan32 2664 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2668 : batch plan32 2668 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_45 : RangeOK plan32 2624 2672 :=
  (stitch (stitch (stitch (ofBatch line32_2624) (stitch (ofBatch line32_2628) (ofBatch line32_2632))) (stitch (ofBatch line32_2636) (stitch (ofBatch line32_2640) (ofBatch line32_2644)))) (stitch (stitch (ofBatch line32_2648) (stitch (ofBatch line32_2652) (ofBatch line32_2656))) (stitch (ofBatch line32_2660) (stitch (ofBatch line32_2664) (ofBatch line32_2668)))))

end SunPack
end

-- SunCheck32Part46
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2672 : batch plan32 2672 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2676 : batch plan32 2676 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2680 : batch plan32 2680 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2684 : batch plan32 2684 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2688 : batch plan32 2688 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2692 : batch plan32 2692 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2696 : batch plan32 2696 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2700 : batch plan32 2700 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2704 : batch plan32 2704 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2708 : batch plan32 2708 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2712 : batch plan32 2712 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2716 : batch plan32 2716 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_46 : RangeOK plan32 2672 2720 :=
  (stitch (stitch (stitch (ofBatch line32_2672) (stitch (ofBatch line32_2676) (ofBatch line32_2680))) (stitch (ofBatch line32_2684) (stitch (ofBatch line32_2688) (ofBatch line32_2692)))) (stitch (stitch (ofBatch line32_2696) (stitch (ofBatch line32_2700) (ofBatch line32_2704))) (stitch (ofBatch line32_2708) (stitch (ofBatch line32_2712) (ofBatch line32_2716)))))

end SunPack
end

-- SunCheck32Part47
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2720 : batch plan32 2720 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2724 : batch plan32 2724 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2728 : batch plan32 2728 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2732 : batch plan32 2732 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2736 : batch plan32 2736 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2740 : batch plan32 2740 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2744 : batch plan32 2744 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2748 : batch plan32 2748 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2752 : batch plan32 2752 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2756 : batch plan32 2756 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2760 : batch plan32 2760 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2764 : batch plan32 2764 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_47 : RangeOK plan32 2720 2768 :=
  (stitch (stitch (stitch (ofBatch line32_2720) (stitch (ofBatch line32_2724) (ofBatch line32_2728))) (stitch (ofBatch line32_2732) (stitch (ofBatch line32_2736) (ofBatch line32_2740)))) (stitch (stitch (ofBatch line32_2744) (stitch (ofBatch line32_2748) (ofBatch line32_2752))) (stitch (ofBatch line32_2756) (stitch (ofBatch line32_2760) (ofBatch line32_2764)))))

end SunPack
end

-- SunCheck32Part48
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2768 : batch plan32 2768 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2772 : batch plan32 2772 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2776 : batch plan32 2776 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2780 : batch plan32 2780 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2784 : batch plan32 2784 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2788 : batch plan32 2788 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2792 : batch plan32 2792 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2796 : batch plan32 2796 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2800 : batch plan32 2800 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2804 : batch plan32 2804 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2808 : batch plan32 2808 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2812 : batch plan32 2812 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_48 : RangeOK plan32 2768 2816 :=
  (stitch (stitch (stitch (ofBatch line32_2768) (stitch (ofBatch line32_2772) (ofBatch line32_2776))) (stitch (ofBatch line32_2780) (stitch (ofBatch line32_2784) (ofBatch line32_2788)))) (stitch (stitch (ofBatch line32_2792) (stitch (ofBatch line32_2796) (ofBatch line32_2800))) (stitch (ofBatch line32_2804) (stitch (ofBatch line32_2808) (ofBatch line32_2812)))))

end SunPack
end

-- SunCheck32Part49
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2816 : batch plan32 2816 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2820 : batch plan32 2820 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2824 : batch plan32 2824 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2828 : batch plan32 2828 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2832 : batch plan32 2832 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2836 : batch plan32 2836 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2840 : batch plan32 2840 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2844 : batch plan32 2844 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2848 : batch plan32 2848 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2852 : batch plan32 2852 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2856 : batch plan32 2856 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2860 : batch plan32 2860 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_49 : RangeOK plan32 2816 2864 :=
  (stitch (stitch (stitch (ofBatch line32_2816) (stitch (ofBatch line32_2820) (ofBatch line32_2824))) (stitch (ofBatch line32_2828) (stitch (ofBatch line32_2832) (ofBatch line32_2836)))) (stitch (stitch (ofBatch line32_2840) (stitch (ofBatch line32_2844) (ofBatch line32_2848))) (stitch (ofBatch line32_2852) (stitch (ofBatch line32_2856) (ofBatch line32_2860)))))

end SunPack
end

-- SunCheck32Part50
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2864 : batch plan32 2864 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2868 : batch plan32 2868 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2872 : batch plan32 2872 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2876 : batch plan32 2876 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2880 : batch plan32 2880 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2884 : batch plan32 2884 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2888 : batch plan32 2888 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2892 : batch plan32 2892 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2896 : batch plan32 2896 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2900 : batch plan32 2900 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2904 : batch plan32 2904 4 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2908 : batch plan32 2908 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_50 : RangeOK plan32 2864 2912 :=
  (stitch (stitch (stitch (ofBatch line32_2864) (stitch (ofBatch line32_2868) (ofBatch line32_2872))) (stitch (ofBatch line32_2876) (stitch (ofBatch line32_2880) (ofBatch line32_2884)))) (stitch (stitch (ofBatch line32_2888) (stitch (ofBatch line32_2892) (ofBatch line32_2896))) (stitch (ofBatch line32_2900) (stitch (ofBatch line32_2904) (ofBatch line32_2908)))))

end SunPack
end

-- SunCheck32Part51
section
namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line32_2912 : batch plan32 2912 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check32_51 : RangeOK plan32 2912 2916 :=
  (ofBatch line32_2912)

end SunPack
end

-- SunChecks32
section
namespace SunPack

theorem checked32 : RangeOK plan32 512 2916 :=
  (stitch (stitch (stitch (stitch (stitch check32_1 (stitch check32_2 check32_3)) (stitch check32_4 (stitch check32_5 check32_6))) (stitch (stitch check32_7 (stitch check32_8 check32_9)) (stitch check32_10 (stitch check32_11 check32_12)))) (stitch (stitch (stitch check32_13 (stitch check32_14 check32_15)) (stitch check32_16 (stitch check32_17 check32_18))) (stitch (stitch check32_19 (stitch check32_20 check32_21)) (stitch (stitch check32_22 check32_23) (stitch check32_24 check32_25))))) (stitch (stitch (stitch (stitch check32_26 (stitch check32_27 check32_28)) (stitch check32_29 (stitch check32_30 check32_31))) (stitch (stitch check32_32 (stitch check32_33 check32_34)) (stitch (stitch check32_35 check32_36) (stitch check32_37 check32_38)))) (stitch (stitch (stitch check32_39 (stitch check32_40 check32_41)) (stitch check32_42 (stitch check32_43 check32_44))) (stitch (stitch check32_45 (stitch check32_46 check32_47)) (stitch (stitch check32_48 check32_49) (stitch check32_50 check32_51))))))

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

set_option maxHeartbeats 1000000 in
private theorem constants (k : ℕ) :
    let z := forLength k
    Good z ∧ RangeOK z (2*z.L) (z.L+z.U+2) ∧
    2 ≤ z.lo ∧ z.hi ≤ 2*z.L ∧ z.L+2 ≤ z.U ∧ (z.U-z.L-2)*10 ≤ z.budget := by
  unfold forLength
  split
  · exact ⟨good23,checked23,by decide,by decide,by decide,by decide⟩
  · exact ⟨good32,checked32,by decide,by decide,by decide,by decide⟩

set_option maxHeartbeats 1000000 in
theorem certified {k p D D₀ : ℕ} (s : Space k p D D₀) :
    Ready (terminal k p D D₀) (k-1) ∧ Local (terminal k p D D₀) := by
  let z := forLength k
  let N := cutoff k D₀
  obtain ⟨good,ran,lo,hi,wide,bud⟩ := constants k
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
  exact SunPack.split good ran (by omega : 0<D) (s.start.trans s.ordered) s.limit
    (s.limit.trans hi) alo ahi blo bhi size cash h hn hp

set_option maxHeartbeats 1000000 in
theorem finish {k p D D₀ R B : ℕ} (s : Space k p D D₀)
    (hr : R ≤ cutoff k D₀) (hb : B ≤ (k-1)*R) :
    let f := terminal k p D D₀
    ∃ u x v y : ℕ, (0 < u ∧ u ∣ f.F) ∧ (0 < x ∧ x ∣ f.F) ∧
      (0 < v ∧ v ∣ f.F) ∧ (0 < y ∧ y ∣ f.F) ∧
      u+x+v+y = f.T+R ∧ p*u+(p+1)*x+(p+D)*v+(p+D+1)*y=f.Z+B :=
  correctLocal (certified s).1 (certified s).2 hr hb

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

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem applySchedule {k p D D₀ n r R B : ℕ} {a : Region} {ts : List Move}
    {f : Endgame} (finish : f=terminal k p D D₀)
    (fixed : List Row) (hr : 0 < r) (s : Space k p D D₀)
    (plan : Valid (k-1) f a ts) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (slots f ts).map Slot.site).Perm (List.range k))
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (free : Free k ts)
    (guarded : Protected k r fixed)
    (small : mass fixed + mass (base (slots f ts)) + f.T + R ≤ (k-1).factorial)
    (target : (mass fixed + mass (base (slots f ts)) + f.T + R) * r +
      (moment fixed + moment (base (slots f ts)) + f.Z + B) = n) :
    Block k n (SunExact.G k) := by
  subst f
  obtain ⟨ok,table⟩ := certified s
  exact build fixed hr ok table plan initial perm already (allFree s free) guarded small target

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

set_option maxHeartbeats 1600000 in
theorem chooseBlock {k n r S W e C Z : ℕ} {fixed : List Row}
    (hr : 0 < r) (small : S ≤ (k-1).factorial)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (guarded : Protected k r fixed)
    (center : Centered (k-1) C Z fixed) (near : Close (k-1) n r S W e)
    (layout : Layout k S W e C Z (fixed.map Prod.fst)) : Block k n (SunExact.G k) := by
  obtain ⟨p,D,D₀,us,a,ts,space,perm,free,start,plan⟩ := layout
  let f := terminal k p D D₀
  obtain ⟨ub,vb⟩ := extraBounds perm
  obtain ⟨tb,yb⟩ := baselineBounds (certified space).1
  obtain ⟨m,z₁,z₂⟩ := center
  have budget := addBudget m z₁ z₂ ub vb tb yb
  obtain ⟨R,B,inside,hM,hZ⟩ := initialResidual start near budget.1 budget.2.1 budget.2.2
  have hm : mass (fixed ++ ones us) + mass (base (slots f ts)) + f.T + R = S := by
    rw [(plus fixed (ones us)).1,Nat.add_assoc (mass fixed)]
    rw [extras,(plus _ _).1] at hM
    exact hM
  refine applySchedule (R := R) (B := B) (f := f) rfl (fixed++ones us) hr space plan
    inside ?_ ?_ free ?_ (hm.trans_le small) ?_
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem upper {k : ℕ} (lo : 33 ≤ k) (hi : k ≤ 49) (tables : UpperTables k) :
    SunExact.BlockAt k := by
  intro n hn
  obtain ⟨hw,ps,div,lim,window,unique⟩ := validParameters lo hi
  obtain ⟨q,r,paid,ql,qu,hr,left,right,nd,all,count,fixed,guard,center⟩ :=
    initialOwners lo hn hw ps div lim window unique
  have good (i : ℕ) (h : i ∈ paid.map Prod.fst) : i < k := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact all x hx
  have plan := tables q ql qu (paid.map Prod.fst) nd good (by simpa only [List.length_map] using count)
  exact chooseBlock hr ((Nat.div_le_self _ _).trans lim) fixed guard center
    (closeOfNearest hr left right) plan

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

set_option maxHeartbeats 1400000 in
theorem upperFromLocal {k : ℕ} (lo : 33 ≤ k) (hi : k ≤ 49) (localData : LocalTables k) :
    SunExact.BlockAt k := by
  apply SunMiddle.upper lo hi
  intro q ql qu paid nd inBounds few
  obtain ⟨r,eq,num,ok,entry⟩ := localData q ql qu
  subst k
  exact obtainLayout ok entry nd inBounds (few.trans num)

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

-- Sun22Criterion
section
namespace SunMiddle
open SunBlock SunTotals

def Layout22 (k S W e C Z : ℕ) (paid : List ℕ) : Prop :=
  ∀ {n r : ℕ} {fixed : List Row}, fixed.map Prod.fst = paid →
    0 < r → S ≤ (k-1).factorial →
    (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i) →
    Protected k r fixed →
    Centered (k-1) C Z fixed → Close (k-1) n r S W e → Block k n (SunExact.G k)

theorem chooseBlock22 {k n r S W e C Z : ℕ} {fixed : List Row}
    (hr : 0 < r) (small : S ≤ (k-1).factorial)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (guarded : Protected k r fixed)
    (center : Centered (k-1) C Z fixed) (near : Close (k-1) n r S W e)
    (layout : Layout22 k S W e C Z (fixed.map Prod.fst)) : Block k n (SunExact.G k) :=
  layout rfl hr small already guarded center near

end SunMiddle

namespace Sun22Criterion
open SunMiddle SunAffine

set_option maxHeartbeats 1800000 in
def lam (_k m : ℕ) : ℕ := if m ≤ 4 then 90 else if m ≤ 11 then 96 else 61

set_option maxHeartbeats 1800000 in
def twiceQ (_k m : ℕ) : ℕ :=
  if m=1 then 87 else if m=2 then 88 else if m ≤ 4 then 89 else if m ≤ 11 then 90 else 83

set_option maxHeartbeats 1800000 in
def A (k m S e C Z : ℕ) : Prop :=
  100*C + lam k m*S ≤ 100*S ∧
  100*(e*S+m*Z) + m*(100-twiceQ k m)*(k-1)*C ≤ m*(100-twiceQ k m)*(k-1)*S

set_option maxHeartbeats 1800000 in
def Local (k m S P : ℕ) : Prop :=
  ∀ {e C Z : ℕ} {paid : List ℕ}, 0 < m →
    A k m S e (fullMass k C) (fullSkew k Z) →
    paid.Nodup → (∀ i ∈ paid, i < k) → paid.length ≤ P →
    Layout22 k S m e C Z paid

set_option maxHeartbeats 1800000 in
theorem layout {k m S P e C Z : ℕ} {paid : List ℕ}
    (hm : 0 < m) (h : A k m S e (fullMass k C) (fullSkew k Z))
    (cert : Local k m S P)
    (nd : paid.Nodup) (bd : ∀ i ∈ paid, i<k) (few : paid.length ≤ P) :
    Layout22 k S m e C Z paid := cert hm h nd bd few

end Sun22Criterion
end

-- SunPolicy22
section
namespace SunAdjust22
open SunAdjust
open SunStart SunMiddle Sun22Criterion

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
  | .keep, xs => decide (Adequate k z 1 1 i (bill k i z.w xs (firstMask (k-1) i)))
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
  exact chooseBlock22 hr lim (fixed_goods J) (protected_rows mx) ready near
    (Sun22Criterion.layout hm enough cert nd valid length)

end SunAdjust22
end

-- SunJump22
section
namespace SunAdjust22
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
    have pay : payment J i ≤ bill k i.val z.w xs (firstMask (k-1) i.val) :=
      price live large fun x hx prime own => first_ok hr mx pref prime own (live.1 x hx)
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

end SunAdjust22
end

-- SunFamily22
section
namespace SunAdjust22

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
def family22 : Family := ⟨274877906944,8,7147792818,4194304,66,[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],[(1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8), (8, 8), (9, 8), (11, 8), (13, 7), (14, 7), (15, 7), (16, 7), (32, 6), (33, 6), (77, 6), (88, 6), (128, 6), (132, 6), (484, 6), (3872, 4)]⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem safe22 : Safe 22 family22 := by decide +kernel
end SunAdjust22
end

-- SunBranch22_0_1
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_0_1 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 10 7))) (.test 11 2 (.test 13 1 .keep (.test 17 1 .keep (.move 7 9 8))) (.test 11 3 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 11 10 8))) (.test 17 1 (.test 19 1 .keep (.move 7 9 8)) (.move 7 9 8))) (.test 11 4 (.test 13 1 (.test 17 1 .keep (.move 11 10 8)) (.move 11 10 8)) (.test 13 1 (.test 17 1 .keep (.move 11 10 8)) (.move 11 10 8)))))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 3 7 8)) (.move 3 7 8)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 10 7))) (.test 11 2 (.test 13 1 .keep (.move 3 7 8)) (.test 11 3 (.test 13 1 (.test 17 1 .keep (.move 5 8 8)) (.move 3 7 8)) (.test 11 4 (.test 13 1 (.test 17 1 .keep (.move 5 8 8)) (.move 3 7 8)) (.test 13 1 (.test 17 1 .keep (.move 5 8 8)) (.move 3 7 8)))))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 5 8 8)) (.move 11 10 8)) (.move 5 8 8))))))) (.test 2 5 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 (.test 7 1 .keep (.move 2 5 8)) (.move 2 5 8)))) (.test 2 6 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 14 10 7)) (.move 13 10 7)) (.test 11 2 (.move 11 10 8) (.move 14 10 7))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 7 9 8))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 5 8 8)) (.move 13 10 7)) (.move 5 8 8)) (.move 5 9 8)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 2 6 8)) (.move 4 7 8)) (.test 5 1 (.test 7 1 (.move 3 7 8) (.move 8 10 8)) (.move 4 7 8)))) (.test 2 7 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 8 8)) (.move 13 10 7)) (.move 4 8 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 8 8)) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 8)) (.move 2 5 8)) (.move 4 8 8)) (.move 5 9 8)))) (.test 3 3 (.test 5 1 (.move 2 5 8) (.test 5 2 (.move 2 5 8) (.move 9 9 8))) (.test 5 1 (.test 7 1 (.move 3 7 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 3 7 8) (.move 8 9 8)) (.move 16 10 7))))) (.test 2 8 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 8 8)) (.move 8 9 8)) (.move 4 8 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 8 8)) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 8)) (.move 2 5 8)) (.move 4 8 8)) (.move 5 9 8)))) (.test 3 3 (.test 5 1 (.move 2 5 8) (.move 8 10 8)) (.test 5 1 (.test 7 1 (.move 3 7 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 3 7 8) (.move 14 10 7)) (.move 16 10 7))))) (.test 2 9 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.move 16 10 7) (.move 4 8 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 8 8)) (.move 16 10 7))) (.test 3 3 (.test 5 1 (.move 2 5 8) (.move 8 10 8)) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.test 11 1 (.move 16 10 7) (.move 88 10 6)) (.test 7 2 (.test 11 1 (.move 14 10 7) (.move 77 10 6)) (.move 32 10 6))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.move 16 10 7) (.move 4 8 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 8 8)) (.move 16 10 7))) (.test 3 3 (.test 5 1 (.move 2 5 8) (.move 8 10 8)) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.test 11 1 (.move 128 10 6) (.test 11 2 (.move 128 10 6) (.test 11 3 (.move 132 10 6) (.test 11 4 (.move 484 10 6) (.move 3872 10 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_0_1 : Covered 22 family22 0 1 :=
  run_ok (ts := rules22_0_1) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_1_2
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_1_2 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.test 11 3 (.test 13 1 .keep (.test 17 1 .keep (.move 7 9 8))) (.test 11 4 (.test 13 1 .keep (.move 11 10 8)) (.test 13 1 .keep (.move 11 10 8)))))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 9 8)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 10 7))) (.test 11 2 (.test 13 1 .keep (.test 17 1 .keep (.move 3 7 8))) (.test 11 3 (.test 13 1 (.test 17 1 .keep (.move 5 8 8)) (.move 11 9 8)) (.test 11 4 (.test 13 1 (.test 17 1 .keep (.move 5 8 8)) (.move 11 10 8)) (.test 13 1 (.test 17 1 .keep (.move 5 8 8)) (.move 11 10 8)))))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 13 10 7)) (.move 11 10 8)) (.move 5 8 8))))))) (.test 2 5 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 (.test 7 1 .keep (.move 2 6 8)) (.move 2 6 8)))) (.test 2 6 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 13 10 7)) (.test 11 2 (.move 11 10 8) (.move 14 10 7))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 7 9 8))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 6 8)) (.move 2 6 8)) (.move 5 8 8)) (.move 5 9 8)))) (.test 3 3 (.test 5 1 (.move 2 6 8) (.move 8 10 8)) (.test 5 1 (.test 7 1 (.move 2 6 8) (.move 8 10 8)) (.move 8 10 8)))) (.test 2 7 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 13 10 7)) (.move 4 8 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 8 8)) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 6 8)) (.move 2 6 8)) (.move 4 8 8)) (.move 5 9 8)))) (.test 3 3 (.test 5 1 (.move 2 6 8) (.test 5 2 (.move 2 6 8) (.move 9 9 8))) (.test 5 1 (.test 7 1 (.move 2 6 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 6 8) (.move 8 9 8)) (.move 16 10 7))))) (.test 2 8 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 8 9 8)) (.move 4 8 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 8 8)) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 6 8)) (.move 2 6 8)) (.move 4 8 8)) (.move 5 9 8)))) (.test 3 3 (.test 5 1 (.move 2 6 8) (.move 8 10 8)) (.test 5 1 (.test 7 1 (.move 2 6 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 6 8) (.move 14 10 7)) (.move 16 10 7))))) (.test 2 9 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 10 7))) (.test 5 2 (.test 7 1 .keep (.move 4 8 8)) (.move 16 10 7))) (.test 3 3 (.test 5 1 (.move 2 6 8) (.move 8 10 8)) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.test 11 1 (.move 16 10 7) (.move 88 10 6)) (.test 7 2 (.test 11 1 (.move 14 10 7) (.move 77 10 6)) (.move 32 10 6))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 10 7))) (.test 5 2 (.test 7 1 .keep (.move 4 8 8)) (.move 16 10 7))) (.test 3 3 (.test 5 1 (.move 2 6 8) (.move 8 10 8)) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.test 11 1 (.move 128 10 6) (.test 11 2 (.move 128 10 6) (.test 11 3 (.move 132 10 6) (.test 11 4 (.move 484 10 6) (.move 3872 10 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_1_2 : Covered 22 family22 1 2 :=
  run_ok (ts := rules22_1_2) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_2_3
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_2_3 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 11 3 (.test 13 1 .keep (.move 11 9 8)) (.test 11 4 (.test 13 1 .keep (.move 11 10 8)) (.test 13 1 .keep (.move 11 10 8)))))) (.test 7 2 (.test 11 1 .keep (.move 11 10 8)) (.move 7 10 8))))))) (.test 2 5 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 .keep (.move 2 6 8)))) (.test 2 6 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 10 8)) (.test 11 2 (.move 11 10 8) (.move 14 10 7))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 7 9 8))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 6 8)) (.move 2 7 8)) (.move 5 9 8)))) (.test 3 3 (.test 5 1 (.move 2 6 8) (.move 8 10 8)) (.test 5 1 (.test 7 1 (.move 2 6 8) (.move 8 10 8)) (.move 8 10 8)))) (.test 2 7 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 10 8)) (.move 4 8 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 8 8)) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 6 8)) (.move 2 7 8)) (.move 4 9 8)))) (.test 3 3 (.test 5 1 (.move 2 6 8) (.test 5 2 (.move 2 6 8) (.move 9 9 8))) (.test 5 1 (.test 7 1 (.move 2 6 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 6 8) (.move 8 9 8)) (.move 16 10 7))))) (.test 2 8 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.move 8 10 8) (.move 4 8 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 8 8)) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 6 8)) (.move 2 7 8)) (.move 4 9 8)))) (.test 3 3 (.test 5 1 (.move 2 6 8) (.move 8 10 8)) (.test 5 1 (.test 7 1 (.move 2 6 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 6 8) (.move 14 10 7)) (.move 16 10 7))))) (.test 2 9 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 10 7))) (.test 5 2 (.test 7 1 .keep (.move 4 8 8)) (.move 16 10 7))) (.test 3 3 (.test 5 1 (.move 2 6 8) (.move 8 10 8)) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.test 11 1 (.move 16 10 7) (.move 88 10 6)) (.test 7 2 (.test 11 1 (.move 14 10 7) (.move 77 10 6)) (.move 32 10 6))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 10 7))) (.test 5 2 (.test 7 1 .keep (.move 4 8 8)) (.move 16 10 7))) (.test 3 3 (.test 5 1 (.move 2 6 8) (.move 8 10 8)) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.test 11 1 (.move 128 10 6) (.test 11 2 (.move 128 10 6) (.test 11 3 (.move 132 10 6) (.test 11 4 (.move 484 10 6) (.move 3872 10 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_2_3 : Covered 22 family22 2 3 :=
  run_ok (ts := rules22_2_3) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_3_4
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_3_4 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 10 8))))))) (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 9 8))) (.move 5 9 8)))) (.test 3 3 (.test 5 1 .keep (.move 2 7 8)) (.test 5 1 (.test 7 1 (.move 3 8 8) (.move 2 7 8)) (.move 2 7 8)))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.move 2 7 8) (.move 5 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 (.move 2 7 8) (.move 8 10 8)) (.move 8 10 8)))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.move 2 7 8) (.move 4 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 (.move 2 7 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 7 8) (.move 8 10 8)) (.move 16 10 7))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.move 2 7 8) (.move 4 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 (.move 2 7 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 7 8) (.move 14 10 7)) (.move 16 10 7))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 10 7))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.test 11 1 (.move 16 10 7) (.move 88 10 6)) (.test 7 2 (.test 11 1 (.move 14 10 7) (.move 77 10 6)) (.move 32 10 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 10 7))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.test 11 1 (.move 128 10 6) (.test 11 2 (.move 128 10 6) (.test 11 3 (.move 132 10 6) (.test 11 4 (.move 484 10 6) (.move 3872 10 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_3_4 : Covered 22 family22 3 4 :=
  run_ok (ts := rules22_3_4) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_4_5
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_4_5 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 10 8))))))) (.test 2 5 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 7 10 8))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 7 9 8))) (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 11 3 (.test 13 1 .keep (.move 2 7 8)) (.move 11 10 8)))) (.move 5 9 8)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 2 7 8)) (.move 2 7 8)) (.test 5 1 (.test 7 1 (.move 3 8 8) (.move 2 7 8)) (.move 2 7 8)))) (.test 2 6 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 7 10 8))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 8 8))) (.test 7 1 (.move 2 7 8) (.move 5 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 (.move 2 7 8) (.move 8 10 8)) (.move 8 10 8)))) (.test 2 7 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 4 9 8))))) (.test 5 2 (.test 7 1 .keep (.move 4 9 8)) (.test 7 1 (.move 2 7 8) (.move 4 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 (.move 2 7 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 7 8) (.move 8 10 8)) (.move 16 10 7))))) (.test 2 8 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 4 9 8))))) (.test 5 2 (.test 7 1 .keep (.move 4 9 8)) (.test 7 1 (.move 2 7 8) (.move 4 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 (.move 2 7 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 7 8) (.move 14 10 7)) (.move 16 10 7))))) (.test 2 9 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 10 7))) (.test 5 2 (.test 7 1 .keep (.move 4 9 8)) (.move 16 10 7))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.test 11 1 (.move 16 10 7) (.move 88 10 6)) (.test 7 2 (.test 11 1 (.move 14 10 7) (.move 77 10 6)) (.move 32 10 6))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 10 7))) (.test 5 2 (.test 7 1 .keep (.move 4 9 8)) (.move 16 10 7))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.test 11 1 (.move 128 10 6) (.test 11 2 (.move 128 10 6) (.test 11 3 (.move 132 10 6) (.test 11 4 (.move 484 10 6) (.move 3872 10 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_4_5 : Covered 22 family22 4 5 :=
  run_ok (ts := rules22_4_5) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_5_6
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_5_6 : List Tree := [
  (.test 2 4 .keep (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 (.test 13 1 .keep (.move 5 9 8)) (.test 11 3 (.test 13 1 .keep (.move 5 9 8)) (.move 11 10 8)))) (.move 5 9 8)))) (.test 3 3 (.test 5 1 .keep (.move 2 7 8)) (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 3 8 8)) (.move 4 10 8)) (.test 5 2 (.move 2 7 8) (.move 4 10 8))))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 7 8)) (.move 5 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 8 10 8)) (.move 8 10 8)))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 7 8)) (.move 4 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 8 10 8)) (.move 16 10 7))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 7 8)) (.move 4 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 14 10 7)) (.move 16 10 7))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 10 7))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.test 11 1 (.move 16 10 7) (.move 88 10 6)) (.test 7 2 (.test 11 1 (.move 14 10 7) (.move 77 10 6)) (.move 32 10 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 10 7))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.test 11 1 (.move 128 10 6) (.test 11 2 (.move 128 10 6) (.test 11 3 (.move 132 10 6) (.test 11 4 (.move 484 10 6) (.move 3872 10 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_5_6 : Covered 22 family22 5 6 :=
  run_ok (ts := rules22_5_6) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_6_8
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_6_8 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 (.test 13 1 .keep (.move 15 10 7)) (.test 11 3 (.test 13 1 .keep (.move 15 10 7)) (.move 33 10 6)))))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 10 8))))))) (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 10 8)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 (.test 13 1 .keep (.move 8 10 8)) (.test 11 3 (.test 13 1 .keep (.move 11 10 8)) (.test 11 4 (.test 13 1 .keep (.move 11 10 8)) (.test 13 1 .keep (.move 11 10 8)))))) (.test 7 2 (.test 11 1 .keep (.move 3 9 8)) (.test 11 1 (.move 9 10 8) (.move 3 9 8)))) (.move 4 10 8)) (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 4 10 8)) (.move 4 10 8)) (.move 4 10 8)))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 5 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 8 10 8)) (.move 8 10 8)))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 8 10 8)) (.move 16 10 7))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 14 10 7)) (.move 16 10 7))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 10 7))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.test 11 1 (.move 16 10 7) (.move 88 10 6)) (.test 7 2 (.test 11 1 (.move 14 10 7) (.move 77 10 6)) (.move 32 10 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 10 7))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.test 11 1 (.move 128 10 6) (.test 11 2 (.move 128 10 6) (.test 11 3 (.move 132 10 6) (.test 11 4 (.move 484 10 6) (.move 3872 10 4))))))))))))))))),
  (.test 2 4 .keep (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 10 8)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 3 10 8)) (.move 3 10 8)) (.test 5 1 (.test 7 1 .keep (.move 4 10 8)) (.move 4 10 8)))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 .keep (.move 8 10 8)) (.move 8 10 8)))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 .keep (.move 14 10 7)) (.test 5 2 (.test 7 1 .keep (.move 8 10 8)) (.move 16 10 7))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 9 8)))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.test 7 1 .keep (.move 14 10 7)) (.test 5 2 (.test 7 1 .keep (.move 14 10 7)) (.move 16 10 7))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 10 7))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.test 11 1 (.move 16 10 7) (.move 88 10 6)) (.test 7 2 (.test 11 1 (.move 14 10 7) (.move 77 10 6)) (.move 32 10 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 10 7))) (.test 3 3 (.move 6 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.test 11 1 (.move 128 10 6) (.test 11 2 (.move 128 10 6) (.test 11 3 (.move 132 10 6) (.test 11 4 (.move 484 10 6) (.move 3872 10 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_6_8 : Covered 22 family22 6 8 :=
  run_ok (ts := rules22_6_8) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_8_10
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_8_10 : List Tree := [
  (.test 2 4 .keep (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 10 8)) (.test 11 1 .keep (.move 4 10 8)))) (.test 7 1 .keep (.move 4 10 8)))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 4 10 8)) (.move 4 10 8)) (.move 4 10 8)))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 2 9 8)) (.test 11 1 .keep (.move 2 9 8)))) (.test 7 1 .keep (.move 2 9 8)))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 (.move 2 9 8) (.move 8 10 8)) (.move 8 10 8)))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 2 9 8)) (.test 11 1 .keep (.move 2 9 8)))) (.test 7 1 .keep (.move 2 9 8)))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 (.move 2 9 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 9 8) (.move 8 10 8)) (.move 16 10 7))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 2 9 8)) (.test 11 1 .keep (.move 2 9 8)))) (.test 7 1 .keep (.move 2 9 8)))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 (.move 2 9 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 9 8) (.move 14 10 7)) (.move 16 10 7))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 2 9 8)) (.move 16 9 7))) (.move 16 10 7))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.test 11 1 (.move 16 10 7) (.move 88 10 6)) (.test 7 2 (.test 11 1 (.move 14 10 7) (.move 77 10 6)) (.move 32 10 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 2 9 8)) (.move 16 9 7))) (.move 16 10 7))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.test 11 1 (.move 128 10 6) (.test 11 2 (.move 128 10 6) (.test 11 3 (.move 132 10 6) (.test 11 4 (.move 484 10 6) (.move 3872 10 4))))))))))))))))),
  (.test 2 4 .keep (.test 2 5 (.test 3 2 .keep (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 4 10 8)) (.move 4 10 8)) (.move 4 10 8)))) (.test 2 6 (.test 3 2 .keep (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 (.move 2 10 8) (.move 8 10 8)) (.move 8 10 8)))) (.test 2 7 (.test 3 2 .keep (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 (.move 2 10 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 10 8) (.move 8 10 8)) (.move 16 10 7))))) (.test 2 8 (.test 3 2 .keep (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 (.move 2 10 8) (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 10 8) (.move 14 10 7)) (.move 16 10 7))))) (.test 2 9 (.test 3 2 .keep (.test 3 3 (.move 3 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.test 11 1 (.move 16 10 7) (.move 88 10 6)) (.test 7 2 (.test 11 1 (.move 14 10 7) (.move 77 10 6)) (.move 32 10 6))))))) (.test 3 2 .keep (.test 3 3 (.move 3 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.test 11 1 (.move 128 10 6) (.test 11 2 (.move 128 10 6) (.test 11 3 (.move 132 10 6) (.test 11 4 (.move 484 10 6) (.move 3872 10 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_8_10 : Covered 22 family22 8 10 :=
  run_ok (ts := rules22_8_10) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_10_11
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_10_11 : List Tree := [
  (.test 2 4 .keep (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 10 8)) (.test 11 1 .keep (.move 4 10 8)))) (.test 7 1 .keep (.move 4 10 8)))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 .keep (.move 4 10 8)) (.move 4 10 8)))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 8 10 8)) (.test 11 1 .keep (.move 7 10 8)))) (.test 7 1 .keep (.move 2 10 8)))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 .keep (.move 8 10 8)) (.move 8 10 8)))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 10 8)) (.test 11 1 .keep (.move 4 10 8)))) (.test 7 1 .keep (.move 2 10 8)))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 .keep (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 10 8) (.move 8 10 8)) (.move 16 10 7))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 10 8)) (.test 11 1 .keep (.move 4 10 8)))) (.test 7 1 .keep (.move 2 10 8)))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 .keep (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 10 8) (.move 14 10 7)) (.move 16 10 7))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 10 8)) (.move 16 9 7))) (.move 16 10 7))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.test 11 1 (.move 16 10 7) (.move 88 10 6)) (.test 7 2 (.test 11 1 (.move 14 10 7) (.move 77 10 6)) (.move 32 10 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 10 8)) (.move 16 9 7))) (.move 16 10 7))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.test 11 1 (.move 128 10 6) (.test 11 2 (.move 128 10 6) (.test 11 3 (.move 132 10 6) (.test 11 4 (.move 484 10 6) (.move 3872 10 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_10_11 : Covered 22 family22 10 11 :=
  run_ok (ts := rules22_10_11) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_11_13
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_11_13 : List Tree := [
  (.test 2 4 .keep (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 11 8)) (.test 11 1 .keep (.move 4 11 8)))) (.test 7 1 .keep (.move 4 11 8)))) (.test 3 3 (.move 3 11 8) (.test 5 1 (.test 7 1 .keep (.move 4 11 8)) (.move 4 11 8)))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 8 11 8)) (.test 11 1 .keep (.move 7 11 8)))) (.test 7 1 .keep (.move 2 11 8)))) (.test 3 3 (.move 3 11 8) (.test 5 1 (.test 7 1 .keep (.move 8 11 8)) (.move 8 11 8)))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 11 8)) (.test 11 1 .keep (.move 4 11 8)))) (.test 7 1 .keep (.move 2 11 8)))) (.test 3 3 (.move 3 11 8) (.test 5 1 (.test 7 1 .keep (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 11 8) (.move 8 11 8)) (.move 16 11 7))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 11 8)) (.test 11 1 .keep (.move 4 11 8)))) (.test 7 1 .keep (.move 2 11 8)))) (.test 3 3 (.move 3 11 8) (.test 5 1 (.test 7 1 .keep (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 11 8) (.move 14 11 7)) (.move 16 11 7))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 11 8)) (.move 16 12 7))) (.move 16 11 7))) (.test 3 3 (.move 3 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.test 11 1 (.move 16 11 7) (.move 88 11 6)) (.test 7 2 (.test 11 1 (.move 14 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 11 8)) (.move 16 12 7))) (.move 16 11 7))) (.test 3 3 (.move 3 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.move 32 11 6) (.test 7 2 (.move 32 11 6) (.test 11 1 (.move 128 11 6) (.test 11 2 (.move 128 11 6) (.test 11 3 (.move 132 11 6) (.test 11 4 (.move 484 11 6) (.move 3872 11 4))))))))))))))))),
  (.test 2 4 .keep (.test 2 5 (.test 3 2 .keep (.test 3 3 (.move 3 11 8) (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 4 11 8)) (.move 4 11 8)) (.move 4 11 8)))) (.test 2 6 (.test 3 2 .keep (.test 3 3 (.move 3 11 8) (.test 5 1 (.test 7 1 (.move 2 11 8) (.move 8 11 8)) (.move 8 11 8)))) (.test 2 7 (.test 3 2 .keep (.test 3 3 (.move 3 11 8) (.test 5 1 (.test 7 1 (.move 2 11 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 11 8) (.move 8 11 8)) (.move 16 11 7))))) (.test 2 8 (.test 3 2 .keep (.test 3 3 (.move 3 11 8) (.test 5 1 (.test 7 1 (.move 2 11 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 11 8) (.move 14 11 7)) (.move 16 11 7))))) (.test 2 9 (.test 3 2 .keep (.test 3 3 (.move 3 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.test 11 1 (.move 16 11 7) (.move 88 11 6)) (.test 7 2 (.test 11 1 (.move 14 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 .keep (.test 3 3 (.move 3 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.move 32 11 6) (.test 7 2 (.move 32 11 6) (.test 11 1 (.move 128 11 6) (.test 11 2 (.move 128 11 6) (.test 11 3 (.move 132 11 6) (.test 11 4 (.move 484 11 6) (.move 3872 11 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_11_13 : Covered 22 family22 11 13 :=
  run_ok (ts := rules22_11_13) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_13_15
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_13_15 : List Tree := [
  (.test 2 4 .keep (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 11 8)) (.test 11 1 .keep (.move 4 11 8)))) (.test 7 1 .keep (.move 4 11 8)))) (.test 3 3 (.move 3 11 8) (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 4 11 8)) (.move 4 11 8)) (.move 4 11 8)))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 2 12 8)) (.test 11 1 .keep (.move 2 12 8)))) (.test 7 1 .keep (.move 2 12 8)))) (.test 3 3 (.move 3 11 8) (.test 5 1 (.test 7 1 (.move 2 12 8) (.move 8 11 8)) (.move 8 11 8)))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 2 12 8)) (.test 11 1 .keep (.move 2 12 8)))) (.test 7 1 .keep (.move 2 12 8)))) (.test 3 3 (.move 3 11 8) (.test 5 1 (.test 7 1 (.move 2 12 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 12 8) (.move 8 11 8)) (.move 16 11 7))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 2 12 8)) (.test 11 1 .keep (.move 2 12 8)))) (.test 7 1 .keep (.move 2 12 8)))) (.test 3 3 (.move 3 11 8) (.test 5 1 (.test 7 1 (.move 2 12 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 12 8) (.move 14 11 7)) (.move 16 11 7))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 2 12 8)) (.move 16 12 7))) (.move 16 11 7))) (.test 3 3 (.move 3 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.test 11 1 (.move 16 11 7) (.move 88 11 6)) (.test 7 2 (.test 11 1 (.move 14 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 2 12 8)) (.move 16 12 7))) (.move 16 11 7))) (.test 3 3 (.move 3 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.move 32 11 6) (.test 7 2 (.move 32 11 6) (.test 11 1 (.move 128 11 6) (.test 11 2 (.move 128 11 6) (.test 11 3 (.move 132 11 6) (.test 11 4 (.move 484 11 6) (.move 3872 11 4))))))))))))))))),
  (.test 2 4 .keep (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 11 8)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 3 11 8)) (.move 3 11 8)) (.test 5 1 (.test 7 1 .keep (.move 4 11 8)) (.move 4 11 8)))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 .keep (.move 8 11 8)) (.move 8 11 8)))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 .keep (.move 14 11 7)) (.test 5 2 (.test 7 1 .keep (.move 8 11 8)) (.move 16 11 7))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 .keep (.move 14 11 7)) (.test 5 2 (.test 7 1 .keep (.move 14 11 7)) (.move 16 11 7))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 11 7))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.test 11 1 (.move 16 11 7) (.move 88 11 6)) (.test 7 2 (.test 11 1 (.move 14 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 11 7))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.move 32 11 6) (.test 7 2 (.move 32 11 6) (.test 11 1 (.move 128 11 6) (.test 11 2 (.move 128 11 6) (.test 11 3 (.move 132 11 6) (.test 11 4 (.move 484 11 6) (.move 3872 11 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_13_15 : Covered 22 family22 13 15 :=
  run_ok (ts := rules22_13_15) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_15_16
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_15_16 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 (.test 13 1 .keep (.move 15 11 7)) (.test 11 3 (.test 13 1 .keep (.move 15 11 7)) (.move 33 11 6)))))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 11 8))))))) (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 11 8)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 (.test 13 1 .keep (.move 8 11 8)) (.test 11 3 (.test 13 1 .keep (.move 11 11 8)) (.test 11 4 (.test 13 1 .keep (.move 11 11 8)) (.test 13 1 .keep (.move 11 11 8)))))) (.test 7 2 (.test 11 1 .keep (.move 3 12 8)) (.test 11 1 (.move 9 11 8) (.move 3 12 8)))) (.move 4 11 8)) (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 4 11 8)) (.move 4 11 8)) (.move 4 11 8)))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 5 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 13 8) (.move 8 11 8)) (.move 8 11 8)))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 13 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 13 8) (.move 8 11 8)) (.move 16 11 7))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 13 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 13 8) (.move 14 11 7)) (.move 16 11 7))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 11 7))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.test 11 1 (.move 16 11 7) (.move 88 11 6)) (.test 7 2 (.test 11 1 (.move 14 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 11 7))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.move 32 11 6) (.test 7 2 (.move 32 11 6) (.test 11 1 (.move 128 11 6) (.test 11 2 (.move 128 11 6) (.test 11 3 (.move 132 11 6) (.test 11 4 (.move 484 11 6) (.move 3872 11 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_15_16 : Covered 22 family22 15 16 :=
  run_ok (ts := rules22_15_16) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_16_17
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_16_17 : List Tree := [
  (.test 2 4 .keep (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 (.test 13 1 .keep (.move 5 12 8)) (.test 11 3 (.test 13 1 .keep (.move 5 12 8)) (.move 11 11 8)))) (.move 5 12 8)))) (.test 3 3 (.test 5 1 .keep (.move 2 14 8)) (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 3 13 8)) (.move 4 11 8)) (.test 5 2 (.move 2 14 8) (.move 4 11 8))))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 14 8)) (.move 5 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 13 8) (.move 8 11 8)) (.move 8 11 8)))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 14 8)) (.move 4 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 13 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 13 8) (.move 8 11 8)) (.move 16 11 7))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 14 8)) (.move 4 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 13 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 13 8) (.move 14 11 7)) (.move 16 11 7))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 11 7))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.test 11 1 (.move 16 11 7) (.move 88 11 6)) (.test 7 2 (.test 11 1 (.move 14 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 11 7))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.move 32 11 6) (.test 7 2 (.move 32 11 6) (.test 11 1 (.move 128 11 6) (.test 11 2 (.move 128 11 6) (.test 11 3 (.move 132 11 6) (.test 11 4 (.move 484 11 6) (.move 3872 11 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_16_17 : Covered 22 family22 16 17 :=
  run_ok (ts := rules22_16_17) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_17_18
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_17_18 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 11 8))))))) (.test 2 5 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 7 11 8))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 7 12 8))) (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 11 3 (.test 13 1 .keep (.move 2 14 8)) (.move 11 11 8)))) (.move 5 12 8)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 2 14 8)) (.move 2 14 8)) (.test 5 1 (.test 7 1 (.move 3 13 8) (.move 2 14 8)) (.move 2 14 8)))) (.test 2 6 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 7 11 8))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 8))) (.test 7 1 (.move 2 14 8) (.move 5 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 14 8) (.move 8 11 8)) (.move 8 11 8)))) (.test 2 7 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 4 12 8))))) (.test 5 2 (.test 7 1 .keep (.move 4 12 8)) (.test 7 1 (.move 2 14 8) (.move 4 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 14 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 14 8) (.move 8 11 8)) (.move 16 11 7))))) (.test 2 8 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 4 12 8))))) (.test 5 2 (.test 7 1 .keep (.move 4 12 8)) (.test 7 1 (.move 2 14 8) (.move 4 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 14 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 14 8) (.move 14 11 7)) (.move 16 11 7))))) (.test 2 9 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 11 7))) (.test 5 2 (.test 7 1 .keep (.move 4 12 8)) (.move 16 11 7))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.test 11 1 (.move 16 11 7) (.move 88 11 6)) (.test 7 2 (.test 11 1 (.move 14 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 11 7))) (.test 5 2 (.test 7 1 .keep (.move 4 12 8)) (.move 16 11 7))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.move 32 11 6) (.test 7 2 (.move 32 11 6) (.test 11 1 (.move 128 11 6) (.test 11 2 (.move 128 11 6) (.test 11 3 (.move 132 11 6) (.test 11 4 (.move 484 11 6) (.move 3872 11 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_17_18 : Covered 22 family22 17 18 :=
  run_ok (ts := rules22_17_18) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_18_19
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_18_19 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 11 8))))))) (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 12 8))) (.move 5 12 8)))) (.test 3 3 (.test 5 1 .keep (.move 2 14 8)) (.test 5 1 (.test 7 1 (.move 3 13 8) (.move 2 14 8)) (.move 2 14 8)))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.move 2 14 8) (.move 5 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 14 8) (.move 8 11 8)) (.move 8 11 8)))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.move 2 14 8) (.move 4 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 14 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 14 8) (.move 8 11 8)) (.move 16 11 7))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.move 2 14 8) (.move 4 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 14 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 14 8) (.move 14 11 7)) (.move 16 11 7))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 11 7))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.test 11 1 (.move 16 11 7) (.move 88 11 6)) (.test 7 2 (.test 11 1 (.move 14 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 16 11 7))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.move 32 11 6) (.test 7 2 (.move 32 11 6) (.test 11 1 (.move 128 11 6) (.test 11 2 (.move 128 11 6) (.test 11 3 (.move 132 11 6) (.test 11 4 (.move 484 11 6) (.move 3872 11 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_18_19 : Covered 22 family22 18 19 :=
  run_ok (ts := rules22_18_19) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_19_20
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_19_20 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 11 3 (.test 13 1 .keep (.move 11 12 8)) (.test 11 4 (.test 13 1 .keep (.move 11 11 8)) (.test 13 1 .keep (.move 11 11 8)))))) (.test 7 2 (.test 11 1 .keep (.move 11 11 8)) (.move 7 11 8))))))) (.test 2 5 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 .keep (.move 2 15 8)))) (.test 2 6 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 11 8)) (.test 11 2 (.move 11 11 8) (.move 14 11 7))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 7 12 8))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 15 8)) (.move 2 14 8)) (.move 5 12 8)))) (.test 3 3 (.test 5 1 (.move 2 15 8) (.move 8 11 8)) (.test 5 1 (.test 7 1 (.move 2 15 8) (.move 8 11 8)) (.move 8 11 8)))) (.test 2 7 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 11 8)) (.move 4 13 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 13 8)) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 15 8)) (.move 2 14 8)) (.move 4 12 8)))) (.test 3 3 (.test 5 1 (.move 2 15 8) (.test 5 2 (.move 2 15 8) (.move 9 12 8))) (.test 5 1 (.test 7 1 (.move 2 15 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 15 8) (.move 8 12 8)) (.move 16 11 7))))) (.test 2 8 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.move 8 11 8) (.move 4 13 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 13 8)) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 15 8)) (.move 2 14 8)) (.move 4 12 8)))) (.test 3 3 (.test 5 1 (.move 2 15 8) (.move 8 11 8)) (.test 5 1 (.test 7 1 (.move 2 15 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 15 8) (.move 14 11 7)) (.move 16 11 7))))) (.test 2 9 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 11 7))) (.test 5 2 (.test 7 1 .keep (.move 4 13 8)) (.move 16 11 7))) (.test 3 3 (.test 5 1 (.move 2 15 8) (.move 8 11 8)) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.test 11 1 (.move 16 11 7) (.move 88 11 6)) (.test 7 2 (.test 11 1 (.move 14 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 11 7))) (.test 5 2 (.test 7 1 .keep (.move 4 13 8)) (.move 16 11 7))) (.test 3 3 (.test 5 1 (.move 2 15 8) (.move 8 11 8)) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.move 32 11 6) (.test 7 2 (.move 32 11 6) (.test 11 1 (.move 128 11 6) (.test 11 2 (.move 128 11 6) (.test 11 3 (.move 132 11 6) (.test 11 4 (.move 484 11 6) (.move 3872 11 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_19_20 : Covered 22 family22 19 20 :=
  run_ok (ts := rules22_19_20) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_20_21
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_20_21 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.test 11 3 (.test 13 1 .keep (.test 17 1 .keep (.move 7 12 8))) (.test 11 4 (.test 13 1 .keep (.move 11 11 8)) (.test 13 1 .keep (.move 11 11 8)))))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 12 8)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 11 7))) (.test 11 2 (.test 13 1 .keep (.test 17 1 .keep (.move 3 14 8))) (.test 11 3 (.test 13 1 (.test 17 1 .keep (.move 5 13 8)) (.move 11 12 8)) (.test 11 4 (.test 13 1 (.test 17 1 .keep (.move 5 13 8)) (.move 11 11 8)) (.test 13 1 (.test 17 1 .keep (.move 5 13 8)) (.move 11 11 8)))))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 13 11 7)) (.move 11 11 8)) (.move 5 13 8))))))) (.test 2 5 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 (.test 7 1 .keep (.move 2 15 8)) (.move 2 15 8)))) (.test 2 6 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 13 11 7)) (.test 11 2 (.move 11 11 8) (.move 14 11 7))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 7 12 8))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 15 8)) (.move 2 15 8)) (.move 5 13 8)) (.move 5 12 8)))) (.test 3 3 (.test 5 1 (.move 2 15 8) (.move 8 11 8)) (.test 5 1 (.test 7 1 (.move 2 15 8) (.move 8 11 8)) (.move 8 11 8)))) (.test 2 7 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 13 11 7)) (.move 4 13 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 13 8)) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 15 8)) (.move 2 15 8)) (.move 4 13 8)) (.move 5 12 8)))) (.test 3 3 (.test 5 1 (.move 2 15 8) (.test 5 2 (.move 2 15 8) (.move 9 12 8))) (.test 5 1 (.test 7 1 (.move 2 15 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 15 8) (.move 8 12 8)) (.move 16 11 7))))) (.test 2 8 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 8 12 8)) (.move 4 13 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 13 8)) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 15 8)) (.move 2 15 8)) (.move 4 13 8)) (.move 5 12 8)))) (.test 3 3 (.test 5 1 (.move 2 15 8) (.move 8 11 8)) (.test 5 1 (.test 7 1 (.move 2 15 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 15 8) (.move 14 11 7)) (.move 16 11 7))))) (.test 2 9 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 11 7))) (.test 5 2 (.test 7 1 .keep (.move 4 13 8)) (.move 16 11 7))) (.test 3 3 (.test 5 1 (.move 2 15 8) (.move 8 11 8)) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.test 11 1 (.move 16 11 7) (.move 88 11 6)) (.test 7 2 (.test 11 1 (.move 14 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 11 7))) (.test 5 2 (.test 7 1 .keep (.move 4 13 8)) (.move 16 11 7))) (.test 3 3 (.test 5 1 (.move 2 15 8) (.move 8 11 8)) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.move 32 11 6) (.test 7 2 (.move 32 11 6) (.test 11 1 (.move 128 11 6) (.test 11 2 (.move 128 11 6) (.test 11 3 (.move 132 11 6) (.test 11 4 (.move 484 11 6) (.move 3872 11 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_20_21 : Covered 22 family22 20 21 :=
  run_ok (ts := rules22_20_21) (by decide +kernel)
end SunAdjust22
end

-- SunBranch22_21_22
section
namespace SunAdjust22

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
def rules22_21_22 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 11 7))) (.test 11 2 (.test 13 1 .keep (.test 17 1 .keep (.move 7 12 8))) (.test 11 3 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 11 11 8))) (.test 17 1 (.test 19 1 .keep (.move 7 12 8)) (.move 7 12 8))) (.test 11 4 (.test 13 1 (.test 17 1 .keep (.move 11 11 8)) (.move 11 11 8)) (.test 13 1 (.test 17 1 .keep (.move 11 11 8)) (.move 11 11 8)))))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 3 14 8)) (.move 3 14 8)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 11 7))) (.test 11 2 (.test 13 1 .keep (.move 3 14 8)) (.test 11 3 (.test 13 1 (.test 17 1 .keep (.move 5 13 8)) (.move 3 14 8)) (.test 11 4 (.test 13 1 (.test 17 1 .keep (.move 5 13 8)) (.move 3 14 8)) (.test 13 1 (.test 17 1 .keep (.move 5 13 8)) (.move 3 14 8)))))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 5 13 8)) (.move 11 11 8)) (.move 5 13 8))))))) (.test 2 5 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 (.test 7 1 .keep (.move 2 16 8)) (.move 2 16 8)))) (.test 2 6 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 14 11 7)) (.move 13 11 7)) (.test 11 2 (.move 11 11 8) (.move 14 11 7))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 7 12 8))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 5 13 8)) (.move 13 11 7)) (.move 5 13 8)) (.move 5 12 8)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 2 15 8)) (.move 4 14 8)) (.test 5 1 (.test 7 1 (.move 3 14 8) (.move 8 11 8)) (.move 4 14 8)))) (.test 2 7 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 13 8)) (.move 13 11 7)) (.move 4 13 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 13 8)) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 16 8)) (.move 2 16 8)) (.move 4 13 8)) (.move 5 12 8)))) (.test 3 3 (.test 5 1 (.move 2 16 8) (.test 5 2 (.move 2 16 8) (.move 9 12 8))) (.test 5 1 (.test 7 1 (.move 3 14 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 3 14 8) (.move 8 12 8)) (.move 16 11 7))))) (.test 2 8 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 4 13 8)) (.move 8 12 8)) (.move 4 13 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 13 8)) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 16 8)) (.move 2 16 8)) (.move 4 13 8)) (.move 5 12 8)))) (.test 3 3 (.test 5 1 (.move 2 16 8) (.move 8 11 8)) (.test 5 1 (.test 7 1 (.move 3 14 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 3 14 8) (.move 14 11 7)) (.move 16 11 7))))) (.test 2 9 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.move 16 11 7) (.move 4 13 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 13 8)) (.move 16 11 7))) (.test 3 3 (.test 5 1 (.move 2 16 8) (.move 8 11 8)) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.test 11 1 (.move 16 11 7) (.move 88 11 6)) (.test 7 2 (.test 11 1 (.move 14 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.move 16 11 7) (.move 4 13 8)))) (.test 5 2 (.test 7 1 .keep (.move 4 13 8)) (.move 16 11 7))) (.test 3 3 (.test 5 1 (.move 2 16 8) (.move 8 11 8)) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.move 32 11 6) (.test 7 2 (.move 32 11 6) (.test 11 1 (.move 128 11 6) (.test 11 2 (.move 128 11 6) (.test 11 3 (.move 132 11 6) (.test 11 4 (.move 484 11 6) (.move 3872 11 4)))))))))))))))))]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem checked22_21_22 : Covered 22 family22 21 22 :=
  run_ok (ts := rules22_21_22) (by decide +kernel)
end SunAdjust22
end

-- SunAdaptive22
section
namespace SunAdjust22
theorem adaptive22 (schedules : Jobs 22 family22) : SunExact.BlockAt 22 :=
  adjusted safe22 schedules (combine checked22_0_1 (combine checked22_1_2 (combine checked22_2_3 (combine checked22_3_4 (combine checked22_4_5 (combine checked22_5_6 (combine checked22_6_8 (combine checked22_8_10 (combine checked22_10_11 (combine checked22_11_13 (combine checked22_13_15 (combine checked22_15_16 (combine checked22_16_17 (combine checked22_17_18 (combine checked22_18_19 (combine checked22_19_20 (combine checked22_20_21 checked22_21_22)))))))))))))))))
end SunAdjust22
end

-- Sun22Bridge
section
namespace SunAt22
open SunPack SunFour SunTerminal SunMiddle SunAffine SunBlock SunTotals

set_option maxHeartbeats 1800000 in
structure Room (k p D D₀ : ℕ) : Prop where
  length : k = 22
  room : p+D+1 ≤ k-1
  start : (forLength k).lo ≤ D₀
  ordered : D₀ ≤ D
  bound : D₀ ≤ 10
  limit : D ≤ (forLength k).hi

set_option maxHeartbeats 1800000 in
private theorem constants (k : ℕ) :
    let z := forLength k
    Good z ∧ RangeOK z (2*z.L) (z.L+z.U+2) ∧
    2 ≤ z.lo ∧ z.hi ≤ 2*z.L ∧ z.L+2 ≤ z.U ∧ (z.U-z.L-2)*10 ≤ z.budget := by
  unfold forLength
  split
  · exact ⟨good23,checked23,by decide,by decide,by decide,by decide⟩
  · exact ⟨good32,checked32,by decide,by decide,by decide,by decide⟩

set_option maxHeartbeats 1800000 in
theorem certified22 {k p D D₀ : ℕ} (s : Room k p D D₀) :
    Ready (terminal k p D D₀) (k-1) ∧ Local (terminal k p D D₀) := by
  let z := forLength k
  let N := cutoff k D₀
  obtain ⟨good,ran,lo,hi,wide,bud⟩ := constants k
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
  exact SunPack.split good ran (by omega : 0<D) (s.start.trans s.ordered) s.limit
    (s.limit.trans hi) alo ahi blo bhi size cash h hn hp

set_option maxHeartbeats 1800000 in
private theorem divisibility {k p D D₀ : ℕ} {ts : List Move}
    (s : Room k p D D₀) (free : Free k ts) :
    ∀ b ∈ slots (terminal k p D D₀) ts, ∀ i : Fin k, i.val=b.site →
      b.modulus ∣ Nat.lcm (SunExact.G k) (cap i) := by
  have f : (terminal k p D D₀).F ∣ SunExact.G k  := by
    have eq := s.length
    subst k
    change (forLength 22).d.F ∣ SunExact.G 22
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
    let f := terminal k p D D₀
    Room k p D D₀ ∧
    (paid ++ us ++ (slots f ts).map Slot.site).Perm (List.range k) ∧
    Free k ts ∧ Start a (k-1) S (fullMass k C) (fullSkew k Z) W e ∧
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
    (end₁ : T ≤ 2*(forLength k).U) (end₂ : Y ≤ (k-1)*T) :
    m+u+T ≤ fullMass k C ∧
    2*(j+v+Y) ≤ (k-1)*(m+u+T)+fullSkew k Z ∧
    (k-1)*(m+u+T) ≤ 2*(j+v+Y)+fullSkew k Z := by
  unfold fullMass fullSkew
  have cap := Nat.mul_le_mul_left (k-1) (Nat.add_le_add base₁ end₁)
  simp only [Nat.mul_add] at cap ⊢
  omega

set_option maxHeartbeats 1800000 in
theorem realize {k S W e C Z : ℕ} {paid : List ℕ}
    (layout : Prepared k S W e C Z paid) : Layout22 k S W e C Z paid := by
  intro n r fixed eq hr small already guarded center near
  subst paid
  obtain ⟨p,D,D₀,us,a,ts,space,perm,free,start,plan⟩ := layout
  let f := terminal k p D D₀
  obtain ⟨ub,vb⟩ := extraBounds perm
  obtain ⟨tb,yb⟩ := baselineBounds (certified22 space).1
  obtain ⟨m,z₁,z₂⟩ := center
  have budget := addBudget m z₁ z₂ ub vb tb yb
  obtain ⟨R,B,inside,hM,hZ⟩ := initialResidual start near budget.1 budget.2.1 budget.2.2
  have hm : mass (fixed ++ ones us) + mass (base (slots f ts)) + f.T + R = S := by
    rw [(plus fixed (ones us)).1,Nat.add_assoc (mass fixed)]
    rw [extras,(plus _ _).1] at hM
    exact hM
  obtain ⟨ready,table⟩ := certified22 space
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

end SunAt22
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

-- Sun22Schedule
section
namespace SunAt22
open SunSpacing SunAffine SunRouting SunTerminal SunMiddle SunGeo

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
def admissible (z : Pattern) (n : ℕ) : Prop :=
  1 ≤ z.s ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧ z.D₀+2*z.s+2*z.P+2 ≤ z.k ∧
  2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1 ∧ z.k = 22 ∧
  (forLength z.k).lo ≤ z.D₀ ∧ z.D₀ ≤ 10 ∧ z.k ≤ (forLength z.k).hi+2*z.s+2 ∧
  z.s < n ∧ n ≤ z.s+z.J

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
instance (z : Pattern) (n : ℕ) : Decidable (admissible z n) := by
  unfold admissible
  infer_instance

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
def test (z : Pattern) (p : SunProfile.Grid) (xs : List Row) : Bool :=
  decide (admissible z xs.length) && sweep z p 0 xs

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private theorem steps {z : Pattern} {p : SunProfile.Grid} {u D j : ℕ}
    {x : SunSpacing.Pair} {xs : List SunSpacing.Pair} {r : Row} {rs : List Row}
    (cert : SunProfile.Field z.k p) (hs : 1 ≤ z.s)
    (ok : sweep z p j (r::rs) = true)
    (seq : Sequence z j (x::xs)) (length : rs.length ≤ xs.length)
    (ends : z.s ≤ j+rs.length) :
    ∃ ms : List Move,
      Valid (z.k-1) (terminal z.k u D z.D₀) (incoming z j r.h x) ms ∧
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

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
def starts (k m S : ℕ) (h : Head) : Prop :=
  h.cap=S ∧ h.minimum=(Sun22Criterion.lam k m : ℚ)*S/100 ∧
    h.trim=(Sun22Criterion.twiceQ k m : ℚ)/200

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
instance (k m S : ℕ) (h : Head) : Decidable (starts k m S h) := by
  unfold starts
  infer_instance

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
def region (k m S : ℕ) : Region :=
  let L := (Sun22Criterion.twiceQ k m : ℚ)*(k-1 : ℕ)/200
  ⟨(Sun22Criterion.lam k m : ℚ)*S/100,S,L,((k-1 : ℕ) : ℚ)-L⟩

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private theorem budget {k m S e C Z : ℕ} (hm : 0 < m) (h : Sun22Criterion.A k m S e C Z) :
    Start (region k m S) (k-1) S C Z m e := by
  have mass : C ≤ S := by have := h.1; omega
  have l : 100*(C : ℚ)+(Sun22Criterion.lam k m : ℚ)*S ≤ 100*S := by exact_mod_cast h.1
  have q : Sun22Criterion.twiceQ k m ≤ 100 := by unfold Sun22Criterion.twiceQ; split_ifs <;> decide
  have q' : (Sun22Criterion.twiceQ k m : ℚ) ≤ 100 := by exact_mod_cast q
  have p := mul_le_mul_of_nonneg_right q' (Nat.cast_nonneg (α := ℚ) (k-1))
  have bound :
      100*((e*S+m*Z : ℕ) : ℚ)+(m : ℚ)*((100-Sun22Criterion.twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*C ≤
        (m : ℚ)*((100-Sun22Criterion.twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*S := by exact_mod_cast h.2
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

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
theorem lower {k m S P : ℕ} {z : Pattern} {xs : List Row} {p : SunProfile.Grid}
    (hk : z.k=k) (hc : P ≤ z.P) (cert : SunProfile.Field k p)
    (ok : test z p xs = true) (start : starts k m S (head z xs)) :
    Sun22Criterion.Local k m S P := by
  subst k
  intro e C Z paid hm h nd bd few
  apply realize
  unfold test at ok
  obtain ⟨b,tests⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,g,d,space,nested,eq,startD,stopD,lim,more,length⟩ := of_decide_eq_true b
  have enough : Enough z := ⟨g,d,space,nested⟩
  obtain ⟨ys,u,D,len,seq,lo,hi,room,all⟩ := placement enough nd bd (few.trans hc)
  have spaceOK : Room z.k u D z.D₀ := ⟨eq,room,startD,lo,stopD,by omega⟩
  cases ys with
  | nil => simp at len;omega
  | cons x ys =>
    cases xs with
    | nil => simp at more
    | cons r rs =>
      simp only [List.length_cons] at len more length
      obtain ⟨ms,valid,free,sub⟩ := steps (u := u) (D := D) cert s tests seq (by omega) (by omega)
      let f := terminal z.k u D z.D₀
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

end SunAt22
end

-- SunMatrix22
section
namespace SunProfile

def matrix22_0 : Grid := ⟨81096733605888000,49,2,0,49,0x1500001500001500003f00004b00004c0000590000690000b10000b50000d00000e70000fb00011400015d00015d00015d00015d0001670001b70001b90001b90001b90001b900019b00016700016700016700015d0001540001140000fb0000e70000d00000b500009000006900005900004b00004800003600002300001d00001500000e000008000004000001000000000000⟩

def matrix22_1 : Grid := ⟨283838567620608000,49,2,0,49,0x1500001500001500003f00004b00004c0000590000690000b10000b50000d00000e70000fb00011400015d00015d00015d00015d0001670001b70001b90001b90001b90001b900019b00016700016700016700015d0001540001140000fb0000e70000d00000b500009000006900005900004b00004800003600002300001d00001500000e000008000004000001000000000000⟩

def matrix22_2 : Grid := ⟨608225502044160000,49,2,0,49,0x1500001500001500003f00004b00004c0000590000690000b10000b50000d00000e70000fb00011400015d00015d00015d00015d0001670001b70001b90001b90001b90001b900019b00016700016700016700015d0001540001140000fb0000e70000d00000b500009000006900005900004b00004800003600002300001d00001500000e000008000004000001000000000000⟩

def fields22 : List Grid := [matrix22_0, matrix22_1, matrix22_2]

end SunProfile
end

-- SunSectors22P01
section
namespace SunProfile

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector22_0_4 : tile matrix22_0 4 0x9fa5b50500000006007ecfa136d8000000d3f4b6a0a0000e79dc4e314000001a79c9aa100001ce9ef010600000e7809033832fb980000000c00fd9d694d60000001ce5b1a00000000c00e5004b401759bd24240000001801ca9b472af2000001a7065f73000042e9cd8b1d800025d80d0b3486b6600000034d312d54000039c01cd4d79d415400085d3b337917000b0f983bbbac000000072a9c8daa0000000d2d0c972e000003fc02f998d32370000001a6571a6800001cf2e3ad200000003003952e97d06800012f4be1b998800085d307777580002ff95db0820000001a59066d400001cf2955206000000393e24148000001a5151d4e00001ce954e46d5000159a5a192e5c000ace05fec9756860000000c00e54995111000004bc021549c1cdffc00097e427c95f40000001801fb1e1683e00000000c00fd46f4507400000003009151f8d460c00000a3c038d4807432bc18003d79224dd20000001c8a6c1400000001801e2009cc8a6c140000000c00e5909f257d000001a43201a800001ce91b1645800023dc7b38480000000c00e547e3518300004be39963d00000000c00f18e658f40000001801ca8de8a0e8000001a3b58484000069e8f0b41f000021ba405e1f40000e66072ec694b66e00000003003f636ae49c0000007187a7740000003466bbd90000039d1a52d9b80001cf00e651bae5361800527492bf2f7a006b2d33522fa9a02e7b8b6b48c00000003003c62dad23000000060072a2b58e1e000000601a6c4de11da00000003003f629501e000000060072a28197c400000071275f6800000030039511ae5ae400000344c5698c000085c051145520e99c001a7e20edef00000000c00f187d81f80000001a214894000001ce00e6a2208538000069e021ac25badb400000003003f50afe6c980000051d0e2c1ea60000091c034587518a60000001c33e2e50000000d0dcd3e900000e785ccb4f8000001c26dd8e00000001801e30a68f2000000030039610e6ef8000000684b75b68000073a15fcd930000866861a8dd10002ff8132a879533253006b5a2259384a00259f042a7c540000000c00fd82fe1e60000001a0de59f980001cf042a7c540000038165f91f000001a06bb1c200001ce827c57b800015980acb011aed500000030039501e44bcd00012fff6f88080000000c00f9ff9a056000000300384fadfd35100000340067498ac00d4d076b0448400d3f45d87f32300b3ce7e96d4140001cfd7d800001801633e22f8000069f63fc000b39e831a000039e16e4000034f1bfa40059a7b62200085e75d8a00000e73e6f80000d3a962e0016738fc30000073804c2000069c43e8000b34e5b1a0010ba76f88e0137e6d00900000d36cfc500167354caa00007345847800069a6ef6000b34d7eac0010bcca1759c00003991380000034cb30000059802ca99a5408027b98a42c000034c71ce40059cbfb400000180162983bf8000fb97acfac00034bf1e600059a616f3c00c4d33b990010ae9bb1b200d3796e74e000034b8eb480059cb258000001801632c0780000060058a58ecb8003ee56d2d40000d2bc856001669692964040b950a6000003002c52a40c8801f728ed700000694b6b4000b393f1d400003937fec0000349cf62c0059a50d5d70085d2adb7880bb7254300000060058a4ad8da003ed25d5a18035f23ed2dc00000e46ea000000c00b149076f400e3c8a84200001a466f48002cd24c218007bf21cd100000720adf400006909b88000b38fe548000038f0b41f0000071e1683e000071e5800000060058a3b7c000000d1e8f00004de0190a3d9c24010dd1f6f70009d69029460064f488d3e0048ba4ce7fc042ed2ebd1303c371c3d00000060058a394084003ed1cee300035f1ba73c000071a8e56000068d9061800b346fbf66010bc6732800001801628cf528000fb8c85e85000007190c40000060058a30dcf00000d194708004f717737400007165e99000068b7d9c000b345f5e98010ba34298801e8e2a08080000d15656d80167140cbe200000e2713000000d141e000016600b2a2853a0009ee2582380000d135530001668a54078049388d72d720000711b600000060058a227b600000e1fde000000c00b1441dbde007da214894006be1d4629800001c3ad000000180162879dad001c787036000003002c50da54c00006873543001af43f3620026da247db60299d15faee023870c351ba20000e188bc00000c00b142ebd100001a194c20009ee15ef800000c00b1429e4c00001c269a900001a1449a0002cd0b1f4d0062708be38000070814c8800068425d5800b383bdbe00003831c6000003002c5066f98001f68373c8401af41eca5e0189a123a480176e09a4500000d052fac001670403f7000070302798000681bebf000b341187c0010bc0b70800001801628128740000380ca8520000380e80000003002c401b94058e680001a043fba00ade00dff00000ffed3c00001a0053aa002bd00f4dc00426817399807db416f1c0065da1a33b006bad1d81d80771e3a3acff12800060000a7de0000e7a83000034f7d0001373cb90000d3df40023e7be800030000400d1008d53c6800069f4004379d1ac0000e738a000180002006aa760006de70c0000d38d001069cc001074ee401e1cddd9800060000cd8500000736140000c00010035536c8036f33ecc0001cd000001801029a6001634d5800f3ccb64800060000a6480000e62d28000398b4a00018000200008024b2fe00006985800834c800185a664013cd37b815ef2da400001a5ca70009b9713000060000801aa976802539603c0000e5800000c00814b3200b1a5a70079e542980003000052a9801c72814e000180002941400e34a3800b3a530007ad2b4007a7269300001c9a4c00030000400d549800001c950c0000725430000c00010035646ea0000391ba800060000801aa921801b74920011da4bd011ce45a2c00030000642e80000390ba000060000801aa910801b78fcfa0000d1fee0004dc8000001801028f70000348240141a41800c1d22f00d4693a80e534bcc0c33c76f8000060000a3c00038e387a00003000051c6001c68e8001678da1d0000c00018ce650000d1a648004d800028d50017f8ba600000d17ee8004dc6000001801028c4001ff46500141a33100c1d1b800cd71670000714db00001a2b280009b8a6d80007159400018000200688034b13a000068a20008345780213c4940001c4859000060000c4400001a22c0020d123803ce898002eb45ba044bc3fbc000070eb400001a1eb98009b875a0000687bd0011f0f7a0001800020068a200008dc02b9438a0001c32f000006867900026e19e4000180002006aa1840000d0d8005af0a9a00001c2a6800030000400d542cc00dbc23d80000707ef80001a11080009b847b0000708f60001800020068a1000000c022941d00001a1340130d0a000a8e85e0080383400003828480000c000141140001a0a80059d05d803d703c400001c0b7080006819180026e06460001c0bf000060000801a200d2a0460000e0256000038095800060000801abffe0000d008000fe80e802b740f803bba0df02b9d1088392e8f2c306b9d80001a7d000ef3b0000600008017334c000300005340001a70012b979800060000a5f8018e0000a6001879480001ca6000180002005cc8bc00030000520c0003492004fe490000c0001002e526015ba5804974c80de7194000346e001de3a0000c0001002e51e00f7c59c00038af0000c00010030626000068a2003bc4c0001c4c00030000400b5005b5100001a30049385e000180002850000e0d000060000c08c000381f0000c000100305008000300005040123a10036f4380a06900330e7000060000cb0000c00014c00af8c000180003080003000051002bd2006ee40003000040001003a4050140003076847d95 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector22_0_5 : tile matrix22_0 5 0x5e8f7120800000035fc9d303000000ff007f6fc720e80000006bfb38408000073dee611400000001801e2be72c2c0000013b008b6f772fc00000006be72c2c00000738039abd362be0000001de7261a0000000c00e55e1b9de8000000d7a3dc4820002175f5adda400021bc0b21bbc9f980000001801cb759256a00000035da8e514000039c02f9b9e46100000001801cb723b41400000035ca16998000039c02f95d20a9984000d0d784fbcf980076bb61dbd6e00000006007edbb1e210000000d6f4b09e00000e7b58e49d8000001ad876f5b80001ceb6ae14680000e780903659c24d80000000c00fdb340cb400000003003c6cf7a68000000060072acd41ee00000006010aad075a71000072f63fde62000000359332350000039d659c24d80001cf01cc6c133ea000000060072ac1cf204c00025eb116770c00010b805fab14cf41cf001a3ad31bbb710019d6b86482ff6009efd643fb6a0000000356c5e34b000000ff007f6bd322a200000075d505100000003003955bf63f40000003576a6f68000085eb3a4258000000756ce91c000000355f6c3ef000039d590feda80001cf56c5e34b0000e6c0861a896692400000006007ed4c28c200000001801e353c0ea00000003a90293c0000001aa61461000001ce0158aa9296ac00008675036e790000003544b3492000039c06e5a58f666400000006007ed340cba0000000c00e5536f81ef80004bd4e7fc46c000217a5482ad8000001a9684fb800001cea6129e300000e780b62a7a1314540039faaaef865c80212f4434f1940000000d47cf21c6000003fc01fda450ba50000001d19ee5c00000001801e2a261d9400000003008b68dea520000000744c3b2800000035181ac80000039c02b1510d3c65000000d47cf21c6000657020867e96d4140000001a82c35148000007f803fb42a7d4400000039fa5b505000001a806894800001cea0b0d4520000e7807329d99bc8b800001a86fddd9b000e1ea4a2e2ad280951abe72b616005fe77f3f40000060058afd13200000d7f8f680035f7ce58580006beb9ad400b35f70e4000b3defa1000001801637afc00000060058af700b0003ed7bb97e0035f79810400006bd1a28000b35ea548800b3af92bd8015ceee12c00000c00b15de4fcc007daf03760006beeb54f00000d75f89f00166bb5d35c0167b9e461000035d267c00059dca8fa00001dc56ac00001ae40712002cd7328cc0042eba8fc40042f5e2f72004addbd8800000180162b78a54000035c043f600d7db3a1e4c00003b65b00000035b5cc000059802cab602c6800035b6a4900197adcada000f8ed480a80000d6aacfc00167680900000060058ad11c10003ed68d9710035eb4d23c002635ad7dc0023dd967093600003b2d94000003002c56681968038eb3a5a60027bb1fa8000003002c563369800006b214de001af593a6c00131d88b3b860001d87a3cf0000761e8f3c00030000400fd007f40305585f0c00001ac493b40100ec133ea0000ebf31940000d601bb600166b098f5c021758c44c003bfacf7a68039cd70e0140368f5dea20000060058abc9fa1003ed5e8a160035f5c3f9000006ae5d03000b3575d7e000b3d6cb50000018016359fca800006ad57fa000b3ac87f6d40000758ec20000060058ab054f80000d593444004f6acac510032f56de6a6031fd588e00000180162ab4377000fb55cbde000d7d5335720001aab1a38002cd55c08b002cf524c600000001801b3524c60000000c00cda9308000003002c5530a308065ea9e075003e3a89669240003a8700000003002c401b9545aba00101d4212400001aa125eb002cd52052780836aa0ef80096355dc58c0747d3a6c540001a9eaeb0002ce9a300000000c00c1a68c0000003002c402015345df00001a9bb1b000bfd4e0b1e007674b427dc00000e9754800000c00b152bb7180001a98209a009ee93d6c00000c00b1526d2200001d2285d2800003a43a0000003002c548c4100038ea4ad2d8027b529e640026da98d670022ee8cf72e0000d472b8c0016744c3b280006a2bd36000b35181ac800b3d0faf0000018016342ebd000006a1c994000b3a0bae00000000c00d95098380000024600fed05d70000000350983800000cf006754161a8a40000d42a7d440013ee82eb800000d4223000016600b2a8271700000e7e96d4140001a806894800067cffb0000001801629f63fc000035022fd801a5a8588230309d445cdd81e6ea3e3780136753f3e5011a7abe9ea00faac6ffdbfdc60000c00015ffa0071df70e40000efb8720000efb87200018000200728039abe5a80000d7e14001abdf2d400035f850008fbf0a0000c0001003457c000006015cafd001bcd7ed00eef7afc0000180002bdd800e3bc8680000eefc8000035e2180013778860000ef10c0003bbf200018000200668033a0138af400121d7a380a16bdec06f3bb800003baf450000c00015d3c0001aec00059ee680000ee248000035c7330013771240000ee24800030000400d10069570280006b94003a75d060255aeec01e5edd2780003b78e20001db842000180002006cadec400db800020146adb80000edae60000300006d8a480003000056c8001c6b6d00247b54a00000c0001b4e880000c00015a7e0071da3680000767bd340003b3c3880003b3c38800060000801ca00e6acd9a4000359fa6006af680000060040acd30000d68f00baeb5b0089fb2c00003b220000359400041d8d31000060000d85f0c0000ec2f860000ec2f8600018000200728039a0000ac4c00c0ebfd400003b0000003002055f000006b05801e758520135ac6f01d4d665012b6b7c019b7af000003ae0600000d5cfb4004dd728800030000400d556d60001aba400b5eb4d4b000060000ab30800003000055950000756e400001d5b9000030000400d555f000dbab11008ed5a800a27540880001aa9e28009baa00000300205554003ff53588000180002a934000354e800b3d3fac00007500000060040aa150058e9d60000d4f280106a8c002eb558003ebd37f0000060000a9a30000e98ba00003000054b800006a6400167a4f5b0000c000152800071d239e000060000a9040000d491002cea560034fa2d140000d46520004dd159000030000400d551a40129d0eec000060000a8860038d450002cf4260e0001800034175c000180002a0e000e39ff600000c00014fbc0001a8010059d40a003d6a18004b351d004f9a9c40464d5ea047b77a0001af8006bb7c0001ae6800ef7280006000080172b60000ec4c000180002b220063d96000180002005cac000035a00556bb015beb080006ad4003bd6a000180002005cd460000c0001550017eab004ae99000060000d1d0000e8a0000c0001002e54a00bbd0c0000c00015000006a2004ad500219abc081fb60001af800cf680006000080153540003000056002be8800060000a80001aa0087d0000c000100274051940003053946ca9 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector22_0_6 : tile matrix22_0 6 0x1bba6c3d80000000c00fddeffd848000001b7e065c1c0001cfbadc508000000300395bba6c3d800012fdc603920000001b72fcccc00001cede7eafd40001f180d2bb5e3c4a0000003d9f443c00000003003c767d10f000000060072b64b027c0000006da8a16840001a780a32db83d8e6e002b1eb48717400000003003f5af53e9120000051f4af00db40000001b5373c570000007f80883b0469770000003d72d6100000001801cad690e2e8000001b5ea7d22400042fab30adc0000003d45892400000003003c74fab0200000006d45892400000738039ba4b7b2e000000369a19c58000039da9b9e2b800051b6b208d8c0001b9c0badcf098e9800000006007eb3a68d63800000018048ba18de580000003003973f0c0c000000060072b4087f44000025ed120ed200001a1e6d79220000000c00e566ec3c7000004bd9d346b1c0002176784c74c0000bfc080d68c4becb4802b8db1dd7077001c47cbc42f400000003003c72f10bd000000060072b2be93e40000006cc5939a00001a78086b91661ee80000000f0c7f74fc0000001b14d86f64000007fb1c4c247000000ff807f394b3ddd8000003c97c8c00000001801ca0096b230dcc00000006012ee3e75ac00000001801e2c85779c0000013b008b71f3ad600000006c85779c00000738039ac713091c000001b22cc3dd0000ae6c9a8e4a800047fe29b0dec800000d8b8be3400000e7c4382d800000003003c40139c3e3c100000001801cb8605f280000003003958483b640000003618fee9f800085d88fa5b200005ab632b4ce8000217c140d65508b7e400625f042ace00000000c00f1004e706f2b8000000060072b042ace00000006010ab0350c7f00000060262dfc9d30300000003003f6fece10200000060072af09f79f3000006c0135dca0401adb0863d6ba00129ecce1751bc01417efc0cb8380003df8f9000003002c5bfbf700038fbd642800006df120e000b3ddeabe00003dcee4000003002c771b8000000c00b16e4f420007db735bfa006bdbadc50806b6de6258004bfdbf24000003002c5b7232400007b5e3c4a00000f6a5f000000c00b1da1d08000036d34dd80059b6c593700caf6567300000f60f7a40000db104ee00166d8fc48001676cd3dd00165b7045470241f5e4e500000f5a438ba00001eb274000001b5b0800002cc0165d5b2a4000036b10b100059b5c6a3600f7f5373c5700001ea752000001b54b700002cc01656a495b00001e9c7c980001b4fab02002cda8b124802ced5783180547d2bc036d00007a59260000060058b4bd5180071f4483b4800001e897000000180162d19697001c768f0de4013db494b6800cbf42a0800000003003640121d0a82000000060066b4087f4400001e83400000001801820084e834000000180162d02f00000036854100017f80762d0032c00003cf098e98000079d4e4000006cf1680000b3005959e3eb8004f6cf7e0b4032f67ecb4001f1b431bcb0323da6b2f002736d7d76541f87ce10d500003cd26600000000c00d966c8580000024600fee6b8e00000003003373522000000c00b1cc7b378000366772200059b36bc91016df3068000000c00b165ed1300001e567f240001b2c9450002cd96d907002cecc65af003c7ca3bf900003c934680000364be4600059b274d880059f215de70000f2014000000c00b1c79b9c0000363ed7200059b213ba00097d9186e600786ca73580073fc6d5db00003c5c5f1a0000078be740000060058b1672740000d8c7180804f6c68eaa0032fc5427000003002c712aa400000c00b16269d90007de1cecf00001b0f8f04002cd889aa8002cec55738004bfc302f940003c25a4000003002c70894600000d845acc80166c29e1e8025fc133600000000c00d90048704cd800000018019b82b8000000060060e0ae000000180162c133600000300ad70350c7f00001e070200000180162c10ab3801c7bfc7b400003600fafe0059b01cfe00059d83795c01416c3497400e7f639e7d80c99b39ff900b59c6155df2000036fb80041eebe0001b7840020dbd50020fb7e480001ee00000180102db6000036e4000f3ed600001ed030800060000ec8b800007b22e0000c000100355b318036eda34031b6d92020fb74001c2f5eddc0003d8000003002075bad0000300005ae5001c6d82002c7d64e80000c00016ae00001ea96e000060000b5280000daa9002ced680034fd38100000f4e04000180002006ab4bc0000da7f00477a2f200001b47cb8009bd1c7000060000b4800035c015968800001e8200001b4350020da4c008bed480079f6c48079de7dd1000060000e75c0001b3cc0020f352200003cd48800060000801aacdbc01b7cb9b80000d98340004de5cdc000300005980001ae00acb32200b5d998006b6ce400617cb0700000c0001ca20000365400041e4c68000060000b2460000f201400003c80000030020590c802c6c8d001e764f001e7b2c8018df1ae200003c5f3a0000d8cc60004de35c40003000058c00000600ace2b1a000060000b15c0038d8e2009a788c400001e23100003000058800000600acb135008ef0f1b000030000586780006c3f0016762700253e169800007839900001b09380009bc24e00007849c00018000200688034b82c00006c1a40083c0800003bff4000360300041b03e0061d85d00d8ec78011c767e810bfef90000c0001d89000060000b6080006dac009fed6000180002005cb7002b76e80647ad00003d260001b52800efab80007ad0000c0001002d4016dce40001e72000180002005cb40017769003c6d80158f288000795000060000801738c0001b20006bc16000180002c00000d860095b1001976600897b0000f00001b2002fb4005fe0000c000100274025d40003046f44dd9 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector22_0_7 : tile matrix22_0 7 0x1fedf10100000000c00fd7e1496d600000003f857199600000006fadfd351000001fe0220ff6857c0000000c00e57fb7c40400004bff1b8e080000006fd83dda0000073bf91e918000039ff7b75e0000000300397e74674000000060072fc861ce0000000c00e57ce1317000004bdf5bfa6a2000343f703c4400000003003c7dc0f11000000060072bd9e45de0000006f7ec40440001a7be1c7794000086efc292dac00053982043e5a4a3d00000000c00fd00517d372c500000000c00f1f4850580000001bd582a4000001ce00e6bce4b1780000006021abd76d6552000c17e2127cf60000000c00fdf2130d20000001f8139bd8000000de2127cf60000e700ac7b54fbb00000000c00f1ed53eec0000001bb776ce000001ce00e6bb9a0624000069eeee3a48800021b80a3aef788f878002b3bca7ccc68801517cf270ff80000000dd44c7964000003fc01fdeb114e00000001801ca0096bad142b100002eeec1df41000012ff3fcbfc00000001801e2e91bd3c0000013b008b7a380d8000000060072b9fe5fe00000006e91bd3c000010b805fae9bb63600002ddf3b28464000000dcf270ff80000e775131e5900021bc0c99e60a9e70000001f22cccc1000000dca796a500000e700ac5ccfb477e7002fbe16268f800000006007eb7e065c1c0000001b8bc7713800001238068bc5583b0000000300395c3b7c2c00000037178ee27000085f832230c0000007bf032e0e00000370124d30000039dc2c4d1f00002b301a55b707b1cdc0000371d29664c002d4dd8cd35a2801f3fff6f880800007fe0cc000006ff7f80000b300595fda15f00007fbdcb200006fe4ce7000b3fd9e9000003002c5fa4ca800007f8fc00000060058fdedd780001bf18db0002cdfa205c004befdb948004bffabd2000003002c5f5e89f801f7f40c80000060058be746740000df4c5440035ff2187380007efb65800006f83254800b37c4604000b3be541a800b2df7030400f17ee078880007ecae00000060058bd7aae00000ded26180035fe9b96280007e68b4c400000fcd169880000fcc90000000c00b179786800001bce8800009bc032179e30c0021bbd06f44013ade90a0b00b3ef560a900703f230dc00003f1360000003002c5e1d51400006f18038001af78e45400131f803000000180162efd37800003ee68189000007dbe24000006ee7700000b300595dd3474004f6ef15fa0032f77c3c4001f1bc1a3e20190de55cbc01576f7708801633ed712800003ec9d354000376912b00059f5f85140001f55e9200001bac4538002cdd6ed3a002ceec313c002cbea34e000003002c5d3a92a00007d237a780006e998c8000b3e87c0400003e7738000003002c5ce3ff000006e7a671001af73fcbfc0131ba380d800f1dd4cbb800f17cd181900007cc153ce00000f97cb000000c00b172b8d400001b988b60009ef9226da0000f8fc7000000c00b1e3b3680000371ead900059b9167d00097dc9ec8400787c61b9c80007c3b7c2c00000f8658000000c00b1710365800e3b8a0270009edc5583b0065fc20b40000060058b8359020000f7f7ee00000dc0806800166e08f0f8016770ac62801e3b8cce4c0242dcd96580241eedddb38208f12987fed3c000300005fe000006fff00167fdce00000dfd04c004dfee700003fdce0000c00010034401a5fca800037e900041bfae0109fed78000037df8200137f80000060040fd4c0001bec10020fe8190000300005f2c00007f1400006f8d400837d200135bf16017bfdd30000def000107ed110000180003eae00006f61800837b6600f3fa31400007e8c50000c000100357cc90000de7800107e5c30000180002f2400003f13600000c000178a80071bc6e0059de600069ef4ec068b7c08053df7d7b00006f00600026fc000000c0081779a0001bc1e00a0fb7c480003773b800137dc0000060040f6a70000060000bb2b0000ddb0002ceeee003e7eba820000fafff80007d6a7800060000801b20000803fbd5380006eb200083e946c0000fa458000180002006aba70006dfa1b0000dd1800106ea48033f762003d1f378c800060000b9c00038dcf2002cfcc320000180002e5b00003e4f6420001f2b8d40001f2b8d400030000400e500735c994a000180002e498000372c00211b9960182f8e00000dc7d00107c57d40001f0cb000006e1ea00026dc4760009bf0cb00003711d8008fe23b0000f87a8000600008019a00ce80602e1000003dff200000f8000000c00816fb80001b81c0079dc638113ee4840a277404098fbc2808ccff4800060000bf000037f80257f2c000300005ee0001f920000c0001798017ef5004adf4015ff620000c0001e8c000180002ea002fddc00f3f2c0000c0001e38000180002e4002ff80000370800d6e700aede002bbfd0000c0001ea0001f20001800020054b80001bc00dbf0000c00010027403a54000303b644ad1 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector22_1_4 : tile matrix22_1 4 0x13db9013a0000030039671d1407a0000001801fb3ad29ac00000030039539ccd8200000034eccde45c00085e6efc52b80000069c197dcc000073a71d1407a00039e02d8a78b84402e00e7e9f5a05c04004a9cd79d415400000c00e59a435b30000001801ca9a654f10a00097ccb17c9b800000e60eeeeb000000698d32370000073805632dedeff30000034ba5f41a000039c01cd4bed26e1a00085d33522fa9a005f74d91aacca90287e57e97f100000060072c9c1cdffc0000003003f652aa40c0000006954e46d5000073c9a025b4000000d27c482900000e74a2a3a9c000073c04814956858e4c0000d2ac8cac87806f791504a6a00000006007ea403a195e0c00001c8a82535000000d2362c8b00000e7909f257d000001c7e35183000000d202f0fa00000e748768b820000acc0565490191b19001fce3a8bb7800000060072a385678600000068ed6121000010b805fa8dd729b0c00001a3daa7b1a80085e9257e5ef4006f7a59bf5b89002fbf1a6b8f5000000300396305b81f00000060072c5ad0ffd000000e29c3d7c00000068ad63878000073805628bb0fe6460017da326ae71f000a1f127b373a0000000c00fd89bc23b4000001c42bfcfc000000d11ae5ae40000e7449ecdce800073c039943ef22c9e00000e1bebbf2800000687160f530000738039b0c61b8d800000385344436800001a171ca3c00001ce0158a19cfd368d805f6879533253002fba279a13e84019d7087377c000000300395078086f000000342313596c00085c02fd831fa71c000001a0de59f980001ce00e6a0a91f7e980000683b5822420017fc10a9f15000000e0597e47c00000681c9e69100007380563011aed5000000300395022650ff20012fffc082f800000300384fd16819ac0000340067498ac0084d04c1dadd80080742658265700405d1b0f10f3d025ef9fd851db000073f5f60000060058a7d8ff00000d3ff3ff804f73df382000073d1a74000069eabae400b34f88be0010bcf0b7200001cedb8000001801629d62c6c00034edf11c00d7ce7cdf00001ce3a280f400039c7e1800003002c5384c7a000069cb6340027b4ea58b801efa78dfd201e8e6ec6c80000e6c013d800001cd7eac00001801629b4024001c74db8ae0013dcd377b00001cd060fd00000399f66000003002c5336566000069a2c23c027b4d532a801efccb17c9b80003996c9000003002c5322cdc00007315bd80000698e39c800b39825420000397acfac00034bf1e600059a616f3c0085d334a8100d4e9c026100fc7971d6900003964b0000003002c52d252c801f696e74e001af9624c48000395b4b5000034af21580059a58ecb80085e5481910000e51dae00000c00b14a5b5a0007da533464006be50d5d70000e4eaec40000d27e3a800166945786c02174ab6de202edc99cff80001c950c0000018016292b636800fb497568600d7c8dd400000180162920ede800fb919bd20000348dd2320059a49843000c4e439a200000c00b1487e2d0007dc82b7d00001a4254bc002ce3edee00000c00b147eae38007dc79186a0001a3dce58002cd20469800626914d82806d749bff60072fa5d7a2606dde3b7c000000c00b18e771800003002c51d7071001f68ec0ec001af8e338e000038dd39e0000346fbf660059a39963d0085e351cac0000e33bd400000c00b14651c200001a342988006be30dcf00000e2ee6e80000d17d7a6001668c548f8021746c830c02edc597a640001c5595b60001a2bf5dc002ce29501e0000e2853a00000c00b189bc23b400007135530000060058a271d8c0071d1446e8006e68a8202004d7893afb4000388bb6b0000344772a80059c4335620001c409f8000018016287e6c400003441dbde00d7a224b9000c4d12c11c00bb68b7d9c00e2b87518a60000070ea380000060058a1cd50c0000e1c0d800000c00b143695300001a1c845d006be19e4000000c00b18630dc6c000070c45e0000060058a18fbf80071e1678300000d0baf4400166868cec004d78520c000003002c50a68f2001f709a6a40000684e752800b3845f1c0000383dc06000034212eac0059a123a480085d0aec0800bb706e790800070638c0000060058c16f1c000018016282e3d1400fb419be600153c1348a00001c100fdc0001a087f76002cd052fac0042f0312440000701c0a0000060058a043fba003ed028c480035f00f4dc00007ffeccc0000d006ff80015e80b1cd0021340df5f802eba0ef6f80356d0f3b5a03df68f13fa83b371db467f8940003000053ef000073d4180001a7be80009b9e5c800069efa0011f3df400018000200688046a9e3400034fa0021bce8d60000739c50000c0001003553b00036f386000069c6800834e600083a77200f0e6eecc0003000066c28000039b0a000060000801aa9b6401b799f660000e6800000c00814d3000b1a6ac0079e65b2400030000662f80000398be000060000a6400035c01594c90011dcbcc0001a5fc0020d30b0020e999005274dee0595cb690000069729c0026e5c4c000180002006aa5a70000e580f0000396000003002052b400006966401e7950a60000c00014a600001ca06c000060000c9a4c0000726c40000c000149800001802b293a8023b4a0a01cfa51c0108d2a980c17254300001c950c00030000400d549200001c8dd40000723750000c00010035645a2c0003000052210000691780167490c01cfc8300001c7e7d000068ff700026e4000000c00818edf00000e3c00000c0081479600b1a3dc0079d209008ce90b4056b497a0623a5da0624e387a00003000051c6001c71b43a00018000319dea0001800028d5000e346e00123c6500001c5d30000068c0380026e3000000c00818b38000345ba0041a31000c0d1988080f14db00001a2b280009b8a6d80007159400018000200688034a8a2000038980000344e80041c4859000060000a2470038e1fde00003875a00000d0f5cc004dc3ad0000343de8008f87bd0000c0001003451000046e015ca2110133d11000aa688b005d7449403dfa2bc033ae197800003433c8001370cf20000c0001003550d8004a70bc00006861000838520c0000d0af7c004dc2a680003000050a00000600aca1390000e11ec0000383f7c0000d08840004dc23d8000384a50000c000100345080000060114c1be0001a0e80020d09a00a868598091f82ec0003828480000c000181e200000e05b84000340c8c0013703230000e05f800030000400d10069503e007768228043f415002d1c0740001c04ac000060000fff800034020003fa0280078d023005ce83400a0f438a0c05a3a00babe76000069f4003bcec000180002005ccd30000c00014d000069c004ae5e600018000297e006380002980061e5200007298000600008017322f0000c00014830000d248013f92400030000400b9498056e960125d320379c650000d1b800778e800030000400b947803df16b0000e2bc00030000400c18980001a28800ef1300007130000c0001002d4016d44000068c0124e17800060000a14000383400018000301400030000504005fa1001e743806f69002cee7000060000cb0000c00014c00af8c000180003080003000051002bd2006ee40003000040001003a4050140003070647ab1 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector22_1_5 : tile matrix22_1 5 0x17e71a767000003be0688b2000001afad6ed200001ce0158de8f7120800000c00e55ee8709a08004bee9054cc20000001801fb75ca98080000035dbc7bda800039ee735ffe000000771b5a3340000035cb6b438000039d7482a6610002b30159570c905fec000035e13ef3e6001f6d79696befc008c3b61dbd6e00000006007edb570a34000000ed6392760000006b61dbd6e00007380562b7584de3be021fd9fc9fdc000000d690c6a1f0000e700736cbaf424000000763fde6200000035925d4ac000039c02b1ae30a7f880000006b073c813000001fe00fed88b3b86000000ec133ea000000060072abe72b616000006b073c81300010bd76a6f68000000eb434cdb0000006ad8bc696000073ab8c29fe200039eaf4c8a880001cd810c2b14cf41cf00577acd1519e1201d9eb4c6eedc4008e5adf781a8b002faf56ce91c00000030039557624fa000012f00855583316a980025faa805750000001801cb5021e4218700000ea61461000000060072aa3a574400000075036e790000003545cd5de400039c03e1a73fe236000001d3094f18000000d4d48d4d00000e700ac54f42628a8002fb54eaeb7c580241d5577c32e400b1ba5482ad8000001801cb47398b2000000352285d28000039c01cda2a7d4e0000001801caa21a78ca0000018042aa2f928ca70012fa928b8ab4a00ab7420eddd00000039fd851db000001a81dd2e700001ce0158a7d681701000006a157f29f7401f1a86fddd9b000996a57b05f8e0068fab23d6177803a977f6708100000efe7e800000c00b15f9a0600001aff1ed0009eef8ba4a0000d7ce58580166bed96700167bd5e8000003002c57a952200006bdc02c001afbc47b4e000007781bb0000060058af17b900071d798104004f6bce4c34032f5eee5f80321dd8db500001aed8458002cee9054cc20001dd267c0000180162ba005f400035d47e20013daeb54f000cbee547d00000d7328cc00167712d3a800077010fd80006b8700a000b35c77248010bae7d298010bd7793f30144f6ec788400000edd27800000c00b15b7ca780001ade0916009eed9d0f2600001db2d8000001801636b494a00006b602c6800b35b498e00195da691e00001ad480a8002cecf7a680000d68583e00166b46cb8801675aab3f001bfd96c7c9000003b296c000003597b8000059802cab25ee14000359a065a0197d8c44c0000180162b19b4c000fb58e038c00d7ac853780098ec459dc300001d88b3b860001d86e000000180162b0be1800003009b56131eb80006b124ed00437b02b2400003afab04a0000075f4f50000060058abd142c0000d5f98ca004f6b04cfa803df589a37004bdace96980448d6f690803a1f5d75f800006aedf87800b3ae30a7f8800075c3f90000060058d6bfe900001ab6f353002cd5cba06006575958a200006acfe54000b3ac153e00003561c9de0059ab268880059d5aaff4006ff5686ee00006ab97bc000b3aac68e00003557022c0059aaca7a90059ea9296ac00001d5077c0000180163526100000060058aa61461003ed53c0ea0035f516ae80000750604e00006a86579000b354867a0010baa99ab901bbd5787530163f4eb85e00006a7abac000b3a68f3000003002c54d177c00006a6ec6c001af5382c780131d2d09f7000003a5d52000003002c54aedc600006a608268027ba4da4400003a4620800003002c68fc63c200001d1f8e80000180162a4141a001c752460e801b9a94a1c70135d4c6b380116f4606b200006a33dcb800b3a1f5e000003002c5444f6b001f6a261d9401af515e9b00131d0b10460001a865eb4002ce841dbba00001d05d7000001a844600002cc0165504e2e00001cffcffe0001a8117ec002cd4230c800926a1c994006ab51cae3005eba9f9f28069ad5e4fd0860be32f0dfee3000060000affd0038efb872000077dc39000077dc390000c00010039401cd5f2d400006beed800d5ef96a0001afc280047df85000060000801a2be00000300ae57e800de6bf680777bd7e00000c00015eec0071de6be0000777e400001af1a98009bbc430000778860001ddf90000c000100334019d5e800139805eabbb000035e8e02c7af7b01ddeebd14000300005761001c774180006ba780083b89200000d7221c004ddc4900003b8920000c00010034401a55ca00191dba4f000076f1c40003b708400030000400d95bd8801b700004028d5be001b7ae0500fcd73401036bb800b07b6b980000c00015b680071db149000060000ad8e0038d6c8002cf6a94000018000369d10000180002b4fc00e3b39f70000d68090004dda00000180102b34c00035a3c0141ad6c0152ecb00000ec880000d65000107634c4000180002b1300003aff500000ec000000c0081582c00b1ac290079d61b804d6b1bc04535994032dadb803fdebc1180003af000003002055ea002c75c0c00001ab9f68009bae51000060000801aaadac00035748016bd69a960000c000156610000060000ab2a0000eaf80000d58880106ad40035bab11c0000c0001556e0001d502200006aa78a0026ea800000c0081a9ac40000c000154e80071aaa800d8ea300000e9fd600003a8000003002069d60000d4f280106a8540267549a01b5aae0024de9bf800003000054d1800074c5d0000180002a5c00003532000b3d27ad800074a0000060040d239e000060000a9220038e8e80000d48200106a56003cba2d140000d46520004dd165400030000400d551400001d0eec000060000d0983800060000a8600038d4430048f4175c000180002a0c800e39ff600000c00014fbc0001a8010059d40a003d6a0e003d351a404f9a9c40483d5f004ac77a0001af8006bb7c0001ae6800ef7280006000080172b60000ec4c000180002b220063d96000180002005cac000035a00556bb015beb080006ad4003bd6a000180002005cd460000c0001550017eab004ae99000060000d1d0000e8a0000c0001002e54a00bbd0c0000c00015000006a2004ad500219abc081fb60001af800cf680006000080153540003000056002be8800060000a80001aa0087d0000c000100274051940003053946865 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector22_1_6 : tile matrix22_1 6 0x6e5203fb400000036fc0cb83800000ff007f77e9b12d0000007bcfd5fa80000036f7fec24000039f7381c470000007b8c0724000000300395b72b8b900000036e5203fb400085dbba6c3d80003e301de76bc78940000007b3d565100000036d450b42000039c02b1d8eeb83b800001ebfbf308000000db04697700000e700ac5b2986cc68002fb6dc1ec737001b6f51e01eac0000001801fbad21c5d0000003d5206d24000001b57d193400001ce0158e9e855be000000c00e56a25a65b6e004bf496f65c00000060072e88397fb800000f3ea5c3a0000006d021fd1000007380562d1897d9690017db4ba05aae800a1ed71fee29f00623e6d79220000000c00e566ee34b5c0004bd9d346b1c00021700bf72a845bf20000001801fac9adef47510000079907ede8000003cbc42f40000001801cacafa4f90000001b2fe1652000042f937515e0000003c8951e83000001b25252a880001ceca7867af00015980ef2cce1751bc00503e3984398280000d8f9ccca38000e7c5361bd900000006007ee2d0329a000000d8cad33a00000e7c4200714000001b12ede1c00001cec5361bd90000e7809038431eb5d0000000c00fdc2aed9d9800001b0c7f74fc0001cf8380c670000003c0d431fc000001b04f07ac00001cec218f5ae80015980acac3916426200379dfd9c204000000c00e55ee8709a080000d8026bb940802176349d062200438d9db38eee3021c7df8f9000003002c5bf7ca4001f7bd0694400000f7989600000c00b16f010f80001b7ac850009edbe4b280065fba2600000060058b75b8a1003ef70d7b40000db93d0800166dcd6fe801676ef55f001e3edc8c900001ed78f12800003dac57800003002c767e3180000db4d37600166db164dc032bd8e94c000036cace600059ebebb2a0001b60f7a4002cdb104ee002ced9a7ba0037f6de2050045feb5a49f000003d6b493e00003d6c20000003002c5ac9d0000006d6cb300026f00c85ae351b0086faa40da480000f53a9000000c00b16aa6aa800e3b56ca90009edac42c40065fa8b12480007a6a06200006d38f93000b369fbd6000b3b524ad800b2f49fb5d0000f465a5c0000da3c37900166d252da00167d0a82000003002c5a065f800006d0c6f2c01afcf1f5c0000367bf05a0059b3f0c0c0059da26675808f6d2f546007f76bc9ca00a77e73ff200001e6b2bfc0001b36bc91002cd9c21aa002cf99dc8800007983bd0000060058b2f68980000d98cb5e0035ecc7b3780263668c90401e3e5928a00001e54288000018016393a6c400006ca3bf9000b36567f24012fe4a4a55100003c9346800003002c59186e600006c95e7d0027bc7dae40000364188300059b215de70059d92f91800a8ecb6c83809bbc73cfb00003c638c04000363475500059b1b576c0059f14d86f640001e2a1380000180162c59c9d001c7c4aa9000003002c5889aa800006c4d3b2001af62727600131b1728240163f0e76780000f0a787a0000d8605f280166c3497400167c13c1eb00000782a0f0000060058b06f2b80071d83d26c004f781a863f80000f01cfe00000d81c0800016600b2dffc6640001b014fe8002cd821567007bec24db3007bf61f1e08059db1e6e70053dd9d562904eae288eef900001b7dc0020f7840000f744c00003dd000003002076fc900003dc00000300205b90002c6dd7c03476f540225ed600001b6c90020f68184000300007645c00003d917000060000801aad98c01b7d7b770000f6000000c00816c1000b1b6240079db4680b06db60070bd6eb40000c0001d64e80000c00016b300071b5a00059f54b70000300005aa9001c7a9000006d4a000836ae00135e9c0800007a7020000c00010035745e4000036902a00137a38e0000c00016900006b802b2d26002d7697801ade86a0001e7dd1000060000b3f40038da08002ced104026b69fc043fb5ca03adf3900000d9d7001079a9100001e6a4400030000400d566600001e60d000007980000060040b2ea0000d991003cecdbc04a3cb0700000c0001ca20000365400041e4c68000060000b2460000f201400003c80000030020590c802c6c8d001e764f001e7b2c8018df1b8840003c5f3a0000d8cc60004de35c40003000058c00000600ace2b1a000060000b15c0038d8e2009a788c400001e23100003000058800000600acb135008ef0f1b000030000586780006c3f0016762700253e169800007839900001b09380009bc24e00007849c00018000200688034b82c00006c1a40083c0800003bff4000360300041b03e0061d85d00d8ec78011c767980f95ef90000c0001d89000060000b6080006dac009fed6000180002005cb7002b76e80647ad00003d260001b52800efab80007ad0000c0001002d4016dce40001e72000180002005cb40017769003c6d80158f288000795000060000801738c0001b20006bc16000180002c00000d860095b1001976600897b0000f00001b2002fb4005fe0000c000100274025d40003046f44e45 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector22_1_7 : tile matrix22_1 7 0x7f23d2300000001801e3fc8f48c000000300395fabc17300000037f7b37cd0000d3c0435fadfd35100000006007ebf065ac6495000a3fdcdcea5400000df8525b580000e7f931bab0000001be7da7e700001cefadfd3510000e780903ee10fd020000000c00fdf7ec4044000001fab5942c000000decf22ef00000e77b843f40800073c03997c1c447aa80149dfa2d0335800d1bf2f6e2d2000001bcfeefd400001ce00e6f8849f3d80000003003f7c98e0e000000060072bc62c9970000007def11f0f00000378139bd8000039de2127cf60001cf01325e53e6634400657edddb380000001801caee6818900000978042aed451981140001bbc1c228180068ef475bd2fa806bff5acd10c000000dd83be8200000e700737a1037fd80000001801fbd237a78000000300395d33d3e0a00012f75131e59000085f9d942320000006e840dff6000073ba201dc4000039e02d8f22cccc100000003003f794f2d4a0000006e61475d2800073f178ee27000000dc74a59930000e7722cccc1000073c0481733ed1df9c0183dd55cf05b800e33e0f78fa6000001801cae1a7c253600097efc0cb8380000003003f77e9b12d00000060072b6e0f639b800006e01698165a01adb89c9cfd9000caeec669ad1400c35ffb7c40400003ff0660000037fbfc000059802cafff6660027bfe7734000037f6857c0059fec9b700001fe31b600001bf260d6002cdfa4ca8002cefdee59002cbfb818200003fabd2000003002c7e819000000c00b17d31510007dbebd13f00a9fe541a80000fe1c779400001fc5fd80000180163eee110000060058bdf6cb0003edf064a90035ef90c39c04277ce8ce802c5bef6ebc0291fdc0f110000fd8789c0000ded261800167eac15200007e837a200006f48505800b37a6e58a00b3bd754d000b2fce4b17800001f9e30c0000180163e5e1a0000060058bccee41003efc6f82c0000de461b800166f2ae5e00167f18b265c00007e230a000006f19a40000b300595e1d51400007def11f0f0000de04e6f600033fbe1e200000ddfe2000016600b2bbc57e80000de075a8007fef090f6004b378d24b00449bcfdc5003b3dee791682a27dbe240000060058bb9da86003efb74f5c0000ddbbb6700167da44ac00007d7e14500006ec313c000b3764e9aa00b3bb54fbb00b2fac45380000fa752540000dd472b700166eabd2400167e92a0a00003e7f97f80003743e0200059ba380d80059dd3151600596eb769d00647e76508c800007ce3ff000006e77380000b300595cd965800007cc28eba50000f988b600000c00b1e571a800003002c5cb434a001f6e677e0c0373e489b680003e355c9c000371ead900059b90df8c0059dca09c400597c5583b00007c3b7c2c00000f8621000000c00b170ac6280001b881b2c009edc501380065fc1ac8100007c03e00000060058b7ef9480000dc080680035ee08f0f80263709b93601e3b8c37390242dcf4ce202916ee9a3a022c3130f7fc19800037fda780137fe0000060040fee7000006fe8260026ff7380001fee7000060000801a200d2bfae00c8dffe00b47f6bc00001befc10009bfc00000300205f8b003fefca802837e900183fd032000060000be900038df53002cff1400006f8d400837cb00083bec100dcfdd30000def000107ed110000180003eae00006f61800837b6600f3fa31400007e8c50000c000100357cb860000300005e64801c6f3c00167f1b80003f0a0000378960041bc900061de9d80b4ef8100997efaf60000de00c0004df800000180103dbe240001bb9dc0009bee00000300205ddc003feef340283ed4e00000c0001ec40000376560041bb600079faea08000300007aa70000dd6400107d28d80001f48b000030000400d574600001ba70008edd490057eebd00527e6f190000f9c00000c008173c800b1ba020079f9924800030000794740000300005cb0001c6e5b00167732c0165f1f40001b9210020f8a7200003e105a0000dc32c0004db886500137e19600006e23b0011fc4760001f0f50000c000100334019d708000018070ae31c0637dff200000f8000000c00816fb80001b81c0079dc7001246e4980aab74360871bc1e079dff4800060000bf000037f80257f2c000300005ee0001f920000c0001798017ef5004adf4015ff620000c0001e8c000180002ea002fddc00f3f2c0000c0001e38000180002e4002ff80000370800d6e700aede002bbfd0000c0001ea0001f20001800020054b80001bc00dbf0000c00010027403a54000303b6445d1 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector22_2_4 : tile matrix22_2 4 0x4fe021ae000000e79c9aa100000069eecc6bc000073a7d09b6c000039e01cccee2718a000000c00e54f068148e0004be732f904a8000069d271e30ec0073cdd8ba26800000d3832fb980000e700736690d6cc00000069abc2d7b0000738039a9b366ffdc0010bcca1759c000000e60eeeeb000000698d32370000073805632e97d068000003003952f46ffe0a8012f4bfc689eb00085d33522fa9a005f74e3889d08802fbe59066d400000060072ca8087ad000000d2a9c8daa0000e7007352b56b36960021792ead0c0000001801ca930b26ba800097a4e4ae22800042e017ea4f00830b20068e93e894e2c00217a522d0f6f000a2f242a3c380000030039523257085c00003900e865783000007213e4afa000003487df7d8000039e3d558ae00000068fc6a306000073a405e1f4000039e0240c7239dfef80000d1d6fffe28000e748a236d3ec01e4d24afcbde800a8f4b52e386700566e36ae49c00000060072c642f428000000c00e5468ef36ec8004be2b58e1e00000068b5fe72d0000738039a8bb0fe6460010ba2fe5899ec005ff13784768000003003951450081280012f89028f4e000001c4155bb1000000d112c9c250000e700ac61cec2f200000060072c30d46e880000003003f619c261c00000070afe6c9800000342f45877800039c02b143651c6ad0010fd0f2a664a600653449933c826028cd1496c47f100d2f84d0d949000001801cb081406dc0000030039508adac1c80012f827c57b8000001801ca82f5ee7e1a0097a0d55c9d100042e83b5822420017fc0d76384000000c00e580a74b8c000001801ca81206178c00097fff9f392000001801c27ea4ae5dd00001a0033a4c56004268049ba9ae0017da07e76d81200e4684f9b715b40797a375ca6c3004a9f3f9480000060058a7f4458003ee7d8ff00000d3edc11001673db110000060058a7aaeb90000e78dfd20000d3d0634001669f117c003139dbe23800039d4b17000034ecae600059ce5b1a00001ce118110000039c43e800003002c53804c2000069c7da54027b4e7cdf001efa785b9001a9e6ddf380000e6ba3ee0000d3680480016734ddec0000733ecc0000060058a66cacc0000d3437cf0035e9aa65500313996c9000003002c6644e000000c00b14ca621a007dcc521600001a63cd18002ce60eeeeb00001cc15f8000018016297e3cc000039767c4000034bd67d60059a616f3c00f7d334a81011369bb1b200f2796f02300003965a99c00034b579900059cb01e0000018016295e42b00003956dbc400034ada5a80059a58ecb800c4e53abfe0000e519ae40000d296d680016727e3a80000726ffd800006939ec5800b34a1abae010ba5481910137e4bab430000e49fea60000d256c6d00167241dbd00007239870000060058a466f480000d23fefa0035e92610c0031390c806a0000072150600000690e688000b3005952234f8004f71fee00000060058a40a518003ed20e7f60035f1f6f70000060058a3dce580000e3bf9c80000d1e52ac001668fd5c70031348a842004a9a4ce7fc03f7d2e3ad2037f71cee30000060058a39963d0000e387a000000c00b146fbf660001a394084006be3641860000e3399400000c00b14685310007da351cac006bd1ba73c00627190c40000060058a325cd8003ee2faf4c0000d186e780016716fb380000715faee000068b2f4c800b345dcdd0010ba328e100176e2a08080000e288dd00000d14a80f00167134f7e000071275f68000689608e000b344f1894010bc476f84c0000388db0000003002c51125c8000071011a880006885225000b3879dad000038751c000003002c61c0d800000c00b1439aa18007da1e251000a9d0fcd880081688fc5c0089b4564e480715c3695300001c30d46e880003433e2e50000cf8622f00000343298400059802ca85d7a200003434676001ffc2bdf000001801628534790000384dbb1c000342933900059a163e9a00c4e123a480000e105fac0000d08be3800167077b7c00007066f98000068373c8400b341eca5e010ba134d480137e0b17090000e09a4500000d052fac001670403f7000070302798000681bebf000b34112ca0010bc0943a00001c058e680001a037fc6002ce00dff00000fffcf9c900003ffd0800000600569fe2ce80000d00136b804e6807a6e003d740b00f0034fa0c30f4030bd0dcde70372e8eb838839831d3967f8940003000053ef000073d4180001a7be80009b9e5c800069efa0011f3df400018000200688046a9e3400034fa0021bce8d60000739c50000c0001003553b00036f388000069c6800834e600083a77200f0e6eecc0003000066c28000039b0a000060000801aa9b6401b799f660000e6800000c00814d3000b1a6ac0079e65b2400030000662f64000398b4a0001800020000a6400049c01a94c900145cbcc0001a5fc0020d30b0020e999005774dee05bdcb690000069729c0026e5c4c000180002006aa5a70000e580f0000396000003002052b400006966401e7950a60000c00014a600001ca053800060000c9a4c0000726930000c000149800001802b293a8023b4a0a01cfa51c0108d2a980c17254300001c950c00030000400d549200001c8e1d8000723750000c00010035645a2c00030000522f001c69218031b90ba00000e42e8000180002006aa4180000e3f3e8000347fb800137200000060040c76f8000071e0000060040a3cb0058d1ee003ce9048046748840391a4bd035ed2ed0338f1c3d00001800028e3000e38da1d0000c00018cfdc0000c000146a80071a3700091e3280000e2e980000345fba00137180000060040c59c0001a2dd0020d188006068cc404078a6d80000d15940004dc536c00038aca0000c00010034401a545100001c4c00001a2740020e242c8000300005123801c70fef00001c3ad00000687ae60026e1d680001a1ef40047c3de800060000801a28800023700ae51088099e88800553445c02eba24a01efd15e019d70cbc00001a1a548009b8679000060000801aa86c0025385e0000343080041c290600006857be0026e1534000180002850000030056509c8000708f600001c1fbe00006844200026e11ec0001c23d800060000801a284000003008a60df0000d0740010684d0054342cc048fc1760001c1424000060000a08a0000d054002cf03c400001c0b7080006819180026e06460001c0bf000060000801a200d2a0460000e0256000038095800060000801abffe0000d008000fe80e802b740f803bba0d00298d0e2830be8e802f039d80001a7d000ef3b0000600008017334c000300005340001a70012b979800060000a5f8018e0000a6001879480001ca6000180002005cc8bc00030000520c0003492004fe490000c0001002e526015ba5804974c80de7194000346e001de3a0000c0001002e51e00f7c59c00038af0000c00010030626000068a2003bc4c0001c4c00030000400b5005b5100001a30049385e000180002850000e0d000060000c08c000381f0000c000100305008000300005040123a10036f4380a06900330e7000060000cb0000c00014c00af8c000180003080003000051002bd2006ee40003000040001003a4050140003076847e11 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector22_2_5 : tile matrix22_2 5 0xbfb38408000001df5adda4000000d7e0fd8980000e700ac6f3930d000000060072af0dcef40000006bd0e565d80010b805fabdb44ffd4001a3af7dc1632e0085f76a394500000035de90112000039c01cdb9699286000001ae7c4c0cc0001ce00e6aea87622900042f6f4b09e00000030039570c905fec0012f5c715d0db80085d784fbcf980080fb6ae1468000001801cb6b1c93b000000300396d075a7100000060072ad31bbb7100025eb5f766539801a1d9955db3000000ec7fbcc40000006b28b969400007380563622cee18000003003956299e839e0012faf4c8a88000001ac03567a00001ce00e6d6d752fe800000d5c8c35e00000e7007355d3a7bfaf002175832b04a7a0144d6734d74b400b075b76efb5880450eb21fdb500000075686664300000355f6c3ef000039c02b1aa35653a800001801caaabbe197200097ab378eb3da80a1f5036e7900000035450238d000039c01cd546dc993e00085e9cff88d80000074cbd12e2000003536f81ef800039c02b1530287cda00000d4f42628a8003e354bd3ff73e01f1e9520ab600000060072d22be0efc00000e8c6db698000006a3bda5f8000073805634434f194000003003954566145940012f52517156940143e82c351480000060072a84babd8080025f3ff0e0ed000003003953c1a0523800003500811bed70085d437eeecd80051352b645c8e80346d5a9a4900c01ca3bfb38408000077f3f40000060058afcd0300000d7f8f68004f77c6dd800006be72c2c00b35f669b800b3deaf400000180162bd4a91000035ee016000d7de1b9de800003bc0dd800003002c578b5fd0038ebcc0820027b5e7261a0197af772fc0190eee12c00000c00b1bb360e000035dae9ae0059dd267c0000180162ba6906000fb5d47e2000d7aeb54f00098ee547d00000d7328cc00167718280000060058ae1c0280000edf65b80000d7010fd80166b8ee49003135cf23080295aef27e602d3edd27800000c00b1b6ae1468000076cb60000006b6b980000b3005956da924004f6b714dcc032fb5c2dc000035b016340059ad8d2700059ed348f00000d6a40540016768672f00007674b4c00006b3de9a000b35a365c4010bad5846c010beca5b000000c00b159389380001acbceae006bec66d300000d63c85280166b214de00167b0be1800003002c56131eb80006b10a44001afb01fe400003afa7a800003002c55ebedf80006afcc65001af58267d40189ac522160189d66a0f7016a6b78a54017d7aebafc00003577363e0059d6fd8fd000003ae1fc800003002c6b65a800000c00b156abfd00001ab6f353006bd5cba060084f590feda80000eb1d8400000c00b1564d11000e3ab2b144009eeae5ef00000d57aa8400166ac153e00167567f2a002a3d59a100000180163558d1c00006aae045800b3a9e0750000355189200059aa99ab90059ea593a4200001d498400000180163516ae800006a90293c00b3a8302700003a7abac0000353f3e500059aa21d3e0085d530a3080be6ab437700b1ba6c9c2000035382c780059d3041340001a995c08002cd4d177c002cf4a9055b00000e93d6c00000d4aa5000016600b2a9369100000d4aedc60065f48af83bf0000e9188200000c00b15202df80001d1cae300001a8f3d31002cd49183a007bea5b23680873a2bd36000035181ac80059d0faf00000180162a1c99400003511737600d7a8987650098e854fa8800001d098380000180162a0de404000350b1046013dd0305200001cff12800001801629fd116000035016ee000d7a82717000c4d435d5e00de6a33dcb80c1f53a6c540cb9abd142c0c89c6399bfdc60000c00015ffa0071df850000077cdc00001afa75c009bbe6e00006bf0a0011f7e140001800020068af800000c02b95fa00267afda0154ef5f800003000057bb001c779e860001ddfe800006bc4300026d790d0009bde2180003bc430000eefc8000600008019a00ceaf40009cc02f55dd80001af47018ad7bd8102775e8a000180002bb0800e3ba0c00035d3c0041dc49000006b8e660026ee2480001dc49000060000801a200d2ae5000c8edd2780003b78e20001db842000180002006cadec400db800020146adf000dbd702807e6b9a0081b5dc00583db5cc000060000adb40038ed8a48000300006d52800003000056b6001c6b6400247b4e880000c0001b46d00000ecf7a6800060000acdc60000359fa600317680000060040ad1e00e1ecca0000d66980106b4fc05efb2800003b1a620000c000158de0071ac880059ec429100007621488000761ffd0000c00010039401cd00005614800076065c000180002afc80003582c00b3ac4c015bd658010b6b6e0137baef510000ebc00000c0081ae0600000d5cfb4004dd728800030000400d557480129d6847000060000ab500038d5b5802cf58880007566840001aadc80009bab72000060000aac00000c0159556e0001aaf800d6d595008bf540880001aa9e28009baa00000300206a6b1000030000553a001c751800006a9340083a7f580000ea000000c008153ca0001d37f0000060000a9c40038d4eb002cea85403cf5550045bd3200001d2e00001a9810020e93d6c0003a50000030020691f58000300005491001c747400006a410008352b001e5d168a00006a32900026e8ac8000180002006aa8a00000e8776000030000684c1c000300005430001c6a2180247a0bae0000c000150280001cffb0000060000a7de0000d400802cea0e0034f51a404b7a9a303f0d5ea048f77a0001af8006bb7c0001ae6800ef7280006000080172b60000ec4c000180002b220063d96000180002005cac000035a00556bb015beb080006ad4003bd6a000180002005cd460000c0001550017eab004ae99000060000d1d0000e8a0000c0001002e54a00bbd0c0000c00015000006a2004ad500219abc081fb60001af800cf680006000080153540003000056002be8800060000a80001aa0087d0000c000100274051940003053946979 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector22_2_6 : tile matrix22_2 6 0x37fd5a8fe000007bcfd5fa80000036f7fec24000039c02b16ed01892160000f7180e48000000600728025bb66e9760000003da5232a0000001801cad979e788000001b6a285a1000042e01f0b6e0f639b800856dc90ba17c00343b7515a7fd000edfb02b93068900000f63bae0ee000007add1d3ab0000036bd4fa44800039db04697700001cf00e6755ab67f3a00006d613ffe9e00073e9df11a500000003003f74f997940000007a4b7b2e000000369a19c58000039c02b1d10fdac3800001801cad096c4d6c00001b4625f65a40042ed4c2be8920039db64693df1001d979f2e8b78000003ce9a358e000001b3c263a600001ce0158e6b27472000000c00e5cb994951000001b3153fe100001ce00e6b3385d46f00042ecdcb9b58720215e57d27c8000000c00e5c927d4b980000006007ee4dd4578000000f20fb45c8000006c8dd0966800073805638cad33a00000036389848e000039c01cd63c79123200085d945eaa80e0073b65afe65be40253f103b79380000001801fac470e5bd2700028f88fa5b20000003c2862a8c000001b0c7f74fc0001cec3ba83940000e780732c1b09235200001b1400aeb9800e1f81a863f800000300396fece10200000060072af7dc1632e00006c0135dca04010bb05ace367000856c5904336300683b3fd8af35004057bf612cc00000f7e3e400000c00b16f890700001ef3c900000180163bbd57c00006de021f000b36f4d0ac012fee76cf00001b74ff88002cf7045470000db87e1d00166dc9e84001676eb714201bfedc8c900001ed34dd80001b6ac950002cdb62c9b802cfb2b39800006d9a7ba000b3d83de9000036c56fc40059b63a5300059db3f18c006fedbbf7e406fbd7939400003d6eb4000003002c75885880000dacfb5600166d71a8d8025fd54b409e00007aa5b80000060058b52f5b40000daaf063004f7a71f2600006d3eac0800b36a2c49200b3b56ca900151f4d65e00000c00b1697aa300001e964980000180163a3c37900006d252da000b36971688012fe8637960001b44f1a8002cf3f0c0c0000da05d5b00166d07c328016768cb4b801bfb4dbef0023bdafafd8026b79e6a5c000079c21aa00006ce7fe4000b3676a4de00b3e6a4400000180162ccee440000366bd45000d7e5f9a00000180162cbda26000036632d7800d7b31ecde0098d9b5e4880aef964a2800007950a20000060058e4e9b100001b28efe4002cd959fc9004bf924fa9730000f24d1a00000c00b1c839d000003002c590aef3801f6c8c373001afc73cfb0000363cdce00059b1f6b900059d92f91800c7ecb6c8380ab3c68eaa00003c5361bd9000078a84e0000060058b1672740071d8bbc98004f6c638c04032fc44d5400003624eee60059e1aa7100001b0e7678002cd87c782002cec4d3b20037fc265a000003002c5853c3d001f783795c00006c2102d000b36116b3200b3e05bd280001b042ace002ceff1ed00000d803ebf80166c053fa0016760a7f5201bfb0c0be501fdd8dabb6022d6cf7e0b42673132577c80000dbee00107b9dc80001ee80000180102dd7c01636f0800f3b7aa009af6fc900003dc000003002076c90000db6c00107b40c2000180002da3400e3d91700000f645c000180002006ab6240000db3180476dac004236e400385ebdbb80007b00000060040eb6c0001b5ca0020f593a0000300005ab800007aa5b8000180002d4a000036aa400b3b5a000d3f4e0400003d381000060000801aad2f0000369fc011de90e880007a29b00001b471c0009bd1c7000060000b4400000da40002b600eeb4350000f3ee880003000059fa001c6d04001676930032fb5200267db04020af9c800006ceb80083cd90b0000c0001cb9b80000d98340004de5cdc000300005980001ae00acb32200b5d9a2806b6cdbc04bfcb0700000c0001ca20000365400041e4c68000060000b2460000f201400003c80000030020590c802c6c8d001e764f001e7b2c8018df1ae200003c5f3a0000d8cc60004de35c40003000058c00000600ace2b1a000060000b15c0038d8e2009a788c400001e23100003000058800000600acb135008ef0f1b000030000586780006c3f0016762700253e169800007839900001b09380009bc24e00007849c00018000200688034b82c00006c1a40083c0800003bff4000360300041b03e0061d85d00d8ec78011c767980fa3ef90000c0001d89000060000b6080006dac009fed6000180002005cb7002b76e80647ad00003d260001b52800efab80007ad0000c0001002d4016dce40001e72000180002005cb40017769003c6d80158f288000795000060000801738c0001b20006bc16000180002c00000d860095b1001976600897b0000f00001b2002fb4005fe0000c000100274025d40003046f44e21 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector22_2_7 : tile matrix22_2 7 0x3fad4ec40000006ff6f88080000738039afe37bfe5ba0001fe1496d6000000df9e0d54e0000e700737e35f2d8c0000001801fbf384c5c000000300395f49d0b9d00012f7d6fe9a8800085fdfb10110000006f8d7cb63000073be46fb52000039e02d8bedc7279f800e7efd495cbba0051dfa54923c800000deb38f1e80000e700735ed07459e800217f327b52f000001801cbdef11f0f0000000c00fd780c1a9e42800147f1093e7b000001f7d03285000000de04e6f600000e7ee681890000001f653aa4f000000ddb573f8c0000e77771d2440000acc064978e30388180235de53e66344009bf79f3ea476002f4dede8a807780fb7ec1df410000001801cbd2f6ec48000003751a4198000039c01cd7598eb0df80085f9d942320000006e79387fc0000738039ae86d7c3fc0010bba3469ff28005ffc8b333040000000c00fde60a9e70000001f22cccc1000000dca796a500000e700ac78bc771380000060072b8dd4ffa1f8025fc2c4d1f0000003003977fd5a8fe0000060072b7680c490b00006e081068f08010bb87e2aa4d400856e67da3bf3805b1bb19a6b450028affefe3580007fda15f00006ff1674000b3fdb8e37400007fb3d20000060058bf7b9640071ff18db00000df995ee80166fd2654001677f337a00249fdc0c100001fd242200001bea215a002cdf5e89f802cff3050600007f064a900006f88b51c00b37c861ce00b3be7467400b2df7b75e00c8feee110000060058bdd1d980000fda4c300000dee078880167ebaa6800007e90a0b00006f4dcb1400b37ab054800b3bd8227a00b2fcfdc500000fcbc3400000c00b179572f00001bcd7f7c006bde6dc3b004c7e2f773380000fc834000000fc461400000de3348000166010abc3aa280000fbfc4000000c00b1ef878800003002c5df7342001f6f044ca002a778487b001adbc8af6601fade837a2018c6f7db2c013a3ee9a3a00003edc4a70000377226600059f6912b00001f5f85140001bb182c8002cdd93a6a802ceed53eec02cbeb114e00003ea0391800037532ee00059baaf4900059fa4ced40000f9fe5fe0000dd0f80800166e8e0360016774d8b200165badda740191f9ca76d0000f982a79c00001f2cea000001b986400002cc016572b67480001b99df8300cbdcdb15c007c7c96f4580007c88b00000060058f1cfbe00001b8f56c8002cdc8b3e8004bee4f642003c3e31ba600003e1dbe16000007c31080000060058b881b2c0071dc50138004f6e2ac1d8032fe105a000003002c5c1ac8100007bfead47f0000f7f7ee00000c00b16f890700001b8100d0009edc168d40065ee158c50058f7199c980569b9e99c4054fdde2bf4044f622e8ff90400006ffd080026ffc00000c0081fe8260000c00017f5c0071bffc00d8ff7380000300007f2a0000dfa400106fde801e7fb5e00000df7e08004dfe00000180103f5300006fb040083fa0640000c0001f8d400037cb00041be900079df8b00ad7ef000006f8100083f6bc10000c00017b0c0001bdb30059dee9803d7e8c500001fa31400030000400d579e00001bd3b008efcb860000300005e4800007e26c0000180002f15000e378dc00b3bcc900d3deae00d1ef8a00a83efaf60000de00c0004df800000180102ef340003783c0141f6f8900006ee7700026fb800000c0081ed4e00000c000176560001bb600059dddc007cfd75040001f5fff0000fad4f0000c0001003640001007f7aa70000dd6400107d28d80001f48b000030000400d574600001ba70008edd4c0057eec400723e6f190000f9c00000c008173c800b1ba020079f98640000300007943bc000300005cb0001c6e5b00167732c0165f1f40001b9210020f8afa80003e105a0000dc32c0004db888a80137e19600006e23b0011fc4760001f0f50000c000100334019d708000018070ae31c0637dff200000f8000000c00816fb80001b81c0079dc7001246e4980aab74360871bc28081dff4800060000bf000037f80257f2c000300005ee0001f920000c0001798017ef5004adf4015ff620000c0001e8c000180002ea002fddc00f3f2c0000c0001e38000180002e4002ff80000370800d6e700aede002bbfd0000c0001ea0001f20001800020054b80001bc00dbf0000c00010027403a54000303b644755 = true := by decide +kernel

end SunProfile
end

-- SunFields22
section
namespace SunProfile

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem den_matrix22_0 : Denominators matrix22_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector22_0_4) (one sector22_0_5)) (join (one sector22_0_6) (one sector22_0_7)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem den_matrix22_1 : Denominators matrix22_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector22_1_4) (one sector22_1_5)) (join (one sector22_1_6) (one sector22_1_7)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem den_matrix22_2 : Denominators matrix22_2 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector22_2_4) (one sector22_2_5)) (join (one sector22_2_6) (one sector22_2_7)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem cert22 : Certified fields22 := (cons den_matrix22_0 (cons den_matrix22_1 (cons den_matrix22_2 nil)))

end SunProfile
end

-- SunSupport22
section
namespace SunProfile

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
def p22 : Grid := ⟨40548366802944000,49,0,0,49,0x1500001500001500003f00004b00004c0000590000690000b10000b50000d00000e70000fb00011400015d00015d00015d00015d0001670001b70001b90001b90001b90001b900019b00016700016700016700015d0001540001140000fb0000e70000d00000b500009000006900005900004b00004800003600002300001d00001500000e000008000004000001000000000000⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem field22 : Field 22 p22 :=
  shared cert22 (by decide +kernel)

end SunProfile
end

-- SunRoute22
section
namespace SunCases

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_1 : SunSpacing.Pattern := ⟨22,8,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_1 : List SunGeo.Row := [
  ⟨⟨274877906944,1236950581248/5,87/200⟩,841/40,10995116277840/10961,1/253,0,227/2600,1,9059340172792807/17811625,81535659147589/325,28,37⟩,
  ⟨⟨22093553144,18580678194104/881,1/42⟩,1/40,883742125840/14041,1/351,0,1/42,19,6456807779639521/13672239,22093553145,28,34⟩,
  ⟨⟨64513615,64513615/41,1/42⟩,1/40,4449550054456/24890491,8535/3111098,1392508928/1555549,1/42,19/3,654414321021731/71435709170,64513616,13,25⟩,
  ⟨⟨183234,183234/41,1/42⟩,1/40,118875680/128113,26/6405,196608/2135,1/42,19/5,3540329614/183842155,183235,4,17⟩,
  ⟨⟨951,951/41,1/42⟩,0,66751/2553,55/2553,7168/2553,1/42,19/7,891/574,952,0,9⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_1 : SunAt22.test z22_1 SunProfile.p22 r22_1 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_1 : Sun22Criterion.Local 22 1 274877906944 8 :=
  SunAt22.lower (z := z22_1) (xs := r22_1) rfl (by decide +kernel)
    SunProfile.field22 check22_1 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_2 : SunSpacing.Pattern := ⟨22,8,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_2 : List SunGeo.Row := [
  ⟨⟨549755813888,2473901162496/5,11/25⟩,521/24,13194139533360/6113,1/233,0,31/325,1,3374676071791863/9933625,161628209283397/325,28,38⟩,
  ⟨⟨49013073543,25535811315903/545,1/26⟩,1/24,235262753016/1685,1/351,0,1/26,19,8077736826613787/4775290,49013073544,30,35⟩,
  ⟨⟨145439387,145439387/25,1/26⟩,1/24,37647217820363347272/107367276661751,9409751423/4473244454597,100042789122736128/4473244454597,1/26,19/3,27473871234094266657311/209366189490414450,145439388,17,27⟩,
  ⟨⟨365249,365249/25,1/26⟩,1/24,1928653464/1174507,187/48930,3014656/24465,1/26,19/5,231260351123/763429550,365250,8,18⟩,
  ⟨⟨1710,342/5,1/26⟩,0,8716/259,9/1036,2432/259,1/26,19/7,236/65,1711,1,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_2 : SunAt22.test z22_2 SunProfile.p22 r22_2 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_2 : Sun22Criterion.Local 22 2 549755813888 8 :=
  SunAt22.lower (z := z22_2) (xs := r22_2) rfl (by decide +kernel)
    SunProfile.field22 check22_2 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_3 : SunSpacing.Pattern := ⟨22,8,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_3 : List SunGeo.Row := [
  ⟨⟨824633720832,3710851743744/5,89/200⟩,841/40,32985348833360/9241,1/210,0,269/2600,1,26102801192676847/15016625,240277650407749/325,30,39⟩,
  ⟨⟨78617282551,66117134625391/881,1/42⟩,1/40,1048230434040/3707,1/278,0,1/42,19,226672572496325513/137166414,78617282552,30,36⟩,
  ⟨⟨289839815,289839815/41,1/42⟩,1/40,27613180525990263368/40988171654437,11220945025/5123240933179,99685456567861248/5123240933179,1/42,19/3,1036033571602525629139/16805150378319170,289839816,15,28⟩,
  ⟨⟨690528,690528/41,1/42⟩,1/40,6722176400/2358173,213/58949,10485760/58949,1/42,19/5,88794070329/676795651,690529,7,19⟩,
  ⟨⟨2921,2921/41,1/42⟩,0,32046599/686609,6869/686609,5984256/686609,1/42,19/7,4643/1722,2922,1,11⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_3 : SunAt22.test z22_3 SunProfile.p22 r22_3 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_3 : Sun22Criterion.Local 22 3 824633720832 8 :=
  SunAt22.lower (z := z22_3) (xs := r22_3) rfl (by decide +kernel)
    SunProfile.field22 check22_3 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_4 : SunSpacing.Pattern := ⟨22,8,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_4 : List SunGeo.Row := [
  ⟨⟨1099511627776,4947802324992/5,89/200⟩,841/40,43980465111120/9241,1/210,0,269/2600,1,34803734919474671/15016625,320370200543557/325,31,39⟩,
  ⟨⟨104823043401,88156179500241/881,1/42⟩,1/40,4192921736120/11121,1/278,0,1/42,19,302230096615240363/137166414,104823043402,31,36⟩,
  ⟨⟨386453086,386453086/41,1/42⟩,1/40,2011841971899340540160/2257589109093631,124644951031/56436611603565,1063311533972389888/56436611603565,1/42,19/3,161963726029657511926612/1943784222929616291,386453087,16,28⟩,
  ⟨⟨913424,913424/41,1/42⟩,1/40,8621250320/2358173,213/58949,10485760/58949,1/42,19/5,1869305621023/10151934765,913425,7,19⟩,
  ⟨⟨3747,3747/41,1/42⟩,0,131403457/2304841,24813/2304841,19189760/2304841,1/42,19/7,1823/574,3748,1,11⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_4 : SunAt22.test z22_4 SunProfile.p22 r22_4 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_4 : Sun22Criterion.Local 22 4 1099511627776 8 :=
  SunAt22.lower (z := z22_4) (xs := r22_4) rfl (by decide +kernel)
    SunProfile.field22 check22_4 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_5 : SunSpacing.Pattern := ⟨22,8,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_5 : List SunGeo.Row := [
  ⟨⟨1374389534720,6597069766656/5,9/20⟩,521/24,32985348833328/4913,1/183,0,29/260,1,2264169320755803/1596725,15874199126029/13,30,40⟩,
  ⟨⟨152461285655,15886465965251/109,1/26⟩,1/24,3659070855768/6073,1/253,0,1/26,19,88269077436693383/17210882,152461285656,32,37⟩,
  ⟨⟨627619321,627619321/25,1/26⟩,1/24,1635893948145121125288/1140161525822573,105852980933/47502319701735,863435804339339264/47502319701735,1/26,19/3,1304960670499893473161699/2223314975354017350,627619322,19,29⟩,
  ⟨⟨1494574,1494574/25,1/26⟩,1/24,786384256/140687,114/35167,13107200/35167,1/26,19/5,194139798812/137169825,1494575,10,20⟩,
  ⟨⟨5822,5822/25,1/26⟩,0,43328/539,219/19943,163840/19943,1/26,19/7,3236/325,5823,3,12⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_5 : SunAt22.test z22_5 SunProfile.p22 r22_5 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_5 : Sun22Criterion.Local 22 5 1374389534720 8 :=
  SunAt22.lower (z := z22_5) (xs := r22_5) rfl (by decide +kernel)
    SunProfile.field22 check22_5 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_6 : SunSpacing.Pattern := ⟨22,8,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_6 : List SunGeo.Row := [
  ⟨⟨1649267441664,39582418599936/25,9/20⟩,521/24,39582418599984/4913,1/183,0,29/260,1,13585015923276743/7983625,95245194756161/65,30,40⟩,
  ⟨⟨182953542786,95318795791506/545,1/26⟩,1/24,4390885026912/6073,1/253,0,1/26,19,264807232301528554/43027205,182953542787,32,37⟩,
  ⟨⟨753143186,753143186/25,1/26⟩,1/24,4745217891229867636896/2762148039257891,257020077131/115078792465865,2072245932065292288/115078792465865,1/26,19/3,1899537134898831904105114/2693094338276443725,753143187,19,29⟩,
  ⟨⟨1789525,71581,1/26⟩,1/24,920881912/140687,114/35167,13107200/35167,1/26,19/5,94248152069/54867930,1789526,10,20⟩,
  ⟨⟨6818,6818/25,1/26⟩,0,260180/2849,219/19943,163840/19943,1/26,19/7,3734/325,6819,3,12⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_6 : SunAt22.test z22_6 SunProfile.p22 r22_6 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_6 : Sun22Criterion.Local 22 6 1649267441664 8 :=
  SunAt22.lower (z := z22_6) (xs := r22_6) rfl (by decide +kernel)
    SunProfile.field22 check22_6 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_7 : SunSpacing.Pattern := ⟨22,8,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_7 : List SunGeo.Row := [
  ⟨⟨1924145348608,46179488366592/25,9/20⟩,521/24,46179488366640/4913,1/183,0,29/260,1,15849185242774471/7983625,111119393882177/65,30,40⟩,
  ⟨⟨213445799917,111205261756757/545,1/26⟩,1/24,5122699198056/6073,1/253,0,1/26,19,617883542022647301/86054410,213445799918,32,37⟩,
  ⟨⟨878667050,35146682,1/26⟩,1/24,6491672009750309185632/3243973023032123,302334192035/135152945368337,2417620252700442624/135152945368337,1/26,19/3,104212334466900687182830/126514947898252797,878667051,19,29⟩,
  ⟨⟨2084529,2084529/25,1/26⟩,1/24,1055403736/140687,114/35167,13107200/35167,1/26,19/5,554216830429/274339650,2084530,10,20⟩,
  ⟨⟨7814,7814/25,1/26⟩,0,2039384/19943,219/19943,163840/19943,1/26,19/7,4232/325,7815,3,12⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_7 : SunAt22.test z22_7 SunProfile.p22 r22_7 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_7 : Sun22Criterion.Local 22 7 1924145348608 8 :=
  SunAt22.lower (z := z22_7) (xs := r22_7) rfl (by decide +kernel)
    SunProfile.field22 check22_7 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_8 : SunSpacing.Pattern := ⟨22,8,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_8 : List SunGeo.Row := [
  ⟨⟨2199023255552,52776558133248/25,9/20⟩,521/24,52776558133296/4913,1/183,0,29/260,1,18113354562272199/7983625,126993593008193/65,31,40⟩,
  ⟨⟨243938057048,127091727722008/545,1/26⟩,1/24,5854513369200/6073,1/253,0,1/26,19,353076309721118747/43027205,243938057049,32,37⟩,
  ⟨⟨1004190914,1004190914/25,1/26⟩,1/24,8511150262502274049056/3725798006806355,347648306939/155227098270809,2762994573335592960/155227098270809,1/26,19/3,684454871022957363002426/726530611327239225,1004190915,19,29⟩,
  ⟨⟨2379565,475913/5,1/26⟩,1/24,6375733822313160/779325420613,73367293/32468835555,45536593313792/32468835555,1/26,19/5,239758556695595149/101312304679690,2379566,11,21⟩,
  ⟨⟨8521,8521/25,1/26⟩,0,109475/1001,9/1001,16384/1001,1/26,19/7,9171/650,8522,3,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_8 : SunAt22.test z22_8 SunProfile.p22 r22_8 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_8 : Sun22Criterion.Local 22 8 2199023255552 8 :=
  SunAt22.lower (z := z22_8) (xs := r22_8) rfl (by decide +kernel)
    SunProfile.field22 check22_8 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_9 : SunSpacing.Pattern := ⟨22,8,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_9 : List SunGeo.Row := [
  ⟨⟨2473901162496,59373627899904/25,9/20⟩,521/24,3492566347056/289,1/183,0,29/260,1,1198677875398231/469625,142867792134209/65,31,40⟩,
  ⟨⟨274430314178,142978193686738/545,1/26⟩,1/24,6586327540320/6073,1/253,0,1/26,19,397210848429466442/43027205,274430314179,33,37⟩,
  ⟨⟨1129714779,1129714779/25,1/26⟩,1/24,2700458283956418658248/1047157198754455,98257382767/43627455890487,758138755298099200/43627455890487,1/26,19/3,431871621355615017347027/408391307514237450,1129714780,20,30⟩,
  ⟨⟨2686299,2686299/25,1/26⟩,1/24,4285992678771672/479464840069,47342653/19975729059,25703206092800/19975729059,1/26,19/5,847197492701641571/311652146044850,2686300,11,21⟩,
  ⟨⟨9311,9311/25,1/26⟩,0,16655/143,9/1001,16384/1001,1/26,19/7,9961/650,9312,3,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_9 : SunAt22.test z22_9 SunProfile.p22 r22_9 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_9 : Sun22Criterion.Local 22 9 2473901162496 8 :=
  SunAt22.lower (z := z22_9) (xs := r22_9) rfl (by decide +kernel)
    SunProfile.field22 check22_9 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_10 : SunSpacing.Pattern := ⟨22,8,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_10 : List SunGeo.Row := [
  ⟨⟨2748779069440,13194139533312/5,9/20⟩,841/40,5235769656080/381,1/179,0,29/260,1,668843394813247/123825,31748398252045/13,32,41⟩,
  ⟨⟨302671461089,254546698775849/881,1/42⟩,1/40,12106858443640/9321,1/233,0,1/42,19,239982248996898857/38321738,302671461090,32,38⟩,
  ⟨⟨1331351776,1331351776/41,1/42⟩,1/40,716935513146758532080/236139749295451,13309156771/5903161003467,102109148958687232/5903161003467,1/42,19/3,59456506790939005282993/203316324143383311,1331351777,18,30⟩,
  ⟨⟨3111966,3111966/41,1/42⟩,1/40,8093216716240128/805415975657,248538325/100670783499,119104387678208/100670783499,1/42,19/5,4932686399174043652/5778859625338975,3111967,9,21⟩,
  ⟨⟨10299,10299/41,1/42⟩,0,11407/91,9/1001,16384/1001,1/42,19/7,4007/574,10300,2,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_10 : SunAt22.test z22_10 SunProfile.p22 r22_10 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_10 : Sun22Criterion.Local 22 10 2748779069440 8 :=
  SunAt22.lower (z := z22_10) (xs := r22_10) rfl (by decide +kernel)
    SunProfile.field22 check22_10 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_11 : SunSpacing.Pattern := ⟨22,8,1,1,4,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_11 : List SunGeo.Row := [
  ⟨⟨3023656976384,72567767433216/25,9/20⟩,841/40,120946279055440/8001,1/179,0,29/260,1,77251412099903191/13001625,174616190386241/65,32,41⟩,
  ⟨⟨332938607198,280001368653518/881,1/42⟩,1/40,13317544288000/9321,1/233,0,1/42,19,131990236946425740/19160869,332938607199,32,38⟩,
  ⟨⟨1464486953,1464486953/41,1/42⟩,1/40,724225055757933799800/216970224278161,12235292521/5423949724641,93600053167390720/5423949724641,1/42,19/3,120290474815176183811205/373622726206993242,1464486954,18,30⟩,
  ⟨⟨3421348,3421348/41,1/42⟩,1/40,50374376548392080/4630900418303,291542423/115765221897,130945372389376/115765221897,1/42,19/5,2718268584046067801/2848003757256345,3421349,9,21⟩,
  ⟨⟨11149,11149/41,1/42⟩,0,133127/1001,9/1001,16384/1001,1/42,19/7,12871/1722,11150,2,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_11 : SunAt22.test z22_11 SunProfile.p22 r22_11 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_11 : Sun22Criterion.Local 22 11 3023656976384 8 :=
  SunAt22.lower (z := z22_11) (xs := r22_11) rfl (by decide +kernel)
    SunProfile.field22 check22_11 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_13 : SunSpacing.Pattern := ⟨22,7,1,2,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_13 : List SunGeo.Row := [
  ⟨⟨3573412790272,54494545051648/25,83/200⟩,67/6,21440476741644/1141,1/179,0,49/400,1,40784309363776127/713125,78391743086617/25,35,41⟩,
  ⟨⟨228623254767,15317758069389/73,1/14⟩,1/12,2743479057228/3037,1/253,0,1/14,19/2,22150164039642993/1551907,228623254768,33,37⟩,
  ⟨⟨978630988,978630988/13,1/14⟩,1/12,237582199731282493512/106706597639705,338421173653/151139478225111,2692667371826446336/151139478225111,1/14,19/4,12472940693698466614489/2774371538632330,978630989,22,29⟩,
  ⟨⟨2412041,2412041/13,1/14⟩,1/12,1098901542812532/133069493473,25208125/11087023779,15386023559168/11087023779,1/14,19/6,57474748640584937/5189710245447,2412042,13,21⟩,
  ⟨⟨8946,8946/13,1/14⟩,0,10300/91,9/1001,16384/1001,1/14,19/8,652/13,8947,5,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_13 : SunAt22.test z22_13 SunProfile.p22 r22_13 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_13 : Sun22Criterion.Local 22 13 3573412790272 7 :=
  SunAt22.lower (z := z22_13) (xs := r22_13) rfl (by decide +kernel)
    SunProfile.field22 check22_13 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_14 : SunSpacing.Pattern := ⟨22,7,1,2,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_14 : List SunGeo.Row := [
  ⟨⟨3848290697216,58686433132544/25,83/200⟩,67/6,23089744183308/1141,1/179,0,49/400,1,43921563930172031/713125,84421877170201/25,35,41⟩,
  ⟨⟨246209658980,16496047151660/73,1/14⟩,1/12,2954515907784/3037,1/253,0,1/14,19/2,23854022811819498/1551907,246209658981,33,37⟩,
  ⟨⟨1053910295,1053910295/13,1/14⟩,1/12,586659056674738290852/244813255883143,45699625435/20397296354809,362474453952626688/20397296354809,1/14,19/4,431494718151567382038163/89112025141464052,1053910296,22,29⟩,
  ⟨⟨2596049,2596049/13,1/14⟩,1/12,146170294173636/16780987661,3274553/1398142759,1839975628800/1398142759,1/14,19/6,54820628954732843/4581209631453,2596050,13,21⟩,
  ⟨⟨9436,9436/13,1/14⟩,0,117710/1001,9/1001,16384/1001,1/14,19/8,687/13,9437,5,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_14 : SunAt22.test z22_14 SunProfile.p22 r22_14 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_14 : Sun22Criterion.Local 22 14 3848290697216 7 :=
  SunAt22.lower (z := z22_14) (xs := r22_14) rfl (by decide +kernel)
    SunProfile.field22 check22_14 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_15 : SunSpacing.Pattern := ⟨22,7,1,2,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_15 : List SunGeo.Row := [
  ⟨⟨4123168604160,12575664242688/5,83/200⟩,67/6,24739011624972/1141,1/179,0,49/400,1,9411763699313587/142625,18090402250757/5,35,41⟩,
  ⟨⟨263796063193,17674336233931/73,1/14⟩,1/12,3165552758340/3037,1/253,0,1/14,19/2,25557881583996003/1551907,263796063194,33,37⟩,
  ⟨⟨1129189602,1129189602/13,1/14⟩,1/12,5395836831063476035728/2093507418242623,392839942171/174426214858371,3031145259917639680/174426214858371,1/14,19/4,987621055518293602778097/190509175060078693,1129189603,22,30⟩,
  ⟨⟨2792199,2792199/13,1/14⟩,1/12,1175391248044068/127630018343,25511339/10633708917,13358242201600/10633708917,1/14,19/6,149970104293819653/11614331669213,2792200,13,21⟩,
  ⟨⟨9976,9976/13,1/14⟩,0,17510/143,9/1001,16384/1001,1/14,19/8,5079/91,9977,5,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_15 : SunAt22.test z22_15 SunProfile.p22 r22_15 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_15 : Sun22Criterion.Local 22 15 4123168604160 7 :=
  SunAt22.lower (z := z22_15) (xs := r22_15) rfl (by decide +kernel)
    SunProfile.field22 check22_15 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_16 : SunSpacing.Pattern := ⟨22,7,1,2,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_16 : List SunGeo.Row := [
  ⟨⟨4398046511104,67070209294336/25,83/200⟩,67/6,26388279066636/1141,1/179,0,49/400,1,50196073062963839/713125,96482145337369/25,36,41⟩,
  ⟨⟨281382467406,18852625316202/73,1/14⟩,1/12,3376589608896/2797,1/233,0,1/14,19/2,24999425318105628/1429267,281382467407,34,38⟩,
  ⟨⟨1307819834,1307819834/13,1/14⟩,1/12,38420356002496792624/12882694404931,7259134221/3220068673381,55724637106995200/3220068673381,1/14,19/4,1624659129511549745801/270536582503551,1307819835,22,30⟩,
  ⟨⟨3230849,3230849/13,1/14⟩,1/12,2207376116213124/212986109549,44177177/17745161031,20609066598400/17745161031,1/14,19/6,873224029411135387/58145207906877,3230850,13,21⟩,
  ⟨⟨11227,11227/13,1/14⟩,0,133829/1001,9/1001,16384/1001,1/14,19/8,11409/182,11228,5,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_16 : SunAt22.test z22_16 SunProfile.p22 r22_16 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_16 : Sun22Criterion.Local 22 16 4398046511104 7 :=
  SunAt22.lower (z := z22_16) (xs := r22_16) rfl (by decide +kernel)
    SunProfile.field22 check22_16 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_17 : SunSpacing.Pattern := ⟨22,7,1,2,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_17 : List SunGeo.Row := [
  ⟨⟨4672924418048,71262097375232/25,83/200⟩,67/6,4005363786900/163,1/179,0,49/400,1,7619046804194249/101875,102512279420953/25,36,41⟩,
  ⟨⟨298968871619,20030914398473/73,1/14⟩,1/12,3587626459452/2797,1/233,0,1/14,19/2,26561889400409613/1429267,298968871620,34,38⟩,
  ⟨⟨1389558573,106889121,1/14⟩,1/12,4103659806273921687180/1295506709033603,243416570351/107938607705271,1865033947251998720/107938607705271,1/14,19/4,231468953511061055840565/36274187852940884,1389558574,22,30⟩,
  ⟨⟨3431577,3431577/13,1/14⟩,1/12,1521604459296972/139546437919,146482127/58132142289,65668433575936/58132142289,1/14,19/6,4140923096017131/259157670421,3431578,13,21⟩,
  ⟨⟨11812,11812/13,1/14⟩,0,139094/1001,9/1001,16384/1001,1/14,19/8,5997/91,11813,6,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_17 : SunAt22.test z22_17 SunProfile.p22 r22_17 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_17 : Sun22Criterion.Local 22 17 4672924418048 7 :=
  SunAt22.lower (z := z22_17) (xs := r22_17) rfl (by decide +kernel)
    SunProfile.field22 check22_17 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_18 : SunSpacing.Pattern := ⟨22,7,1,2,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_18 : List SunGeo.Row := [
  ⟨⟨4947802324992,75453985456128/25,83/200⟩,67/6,29686813949964/1141,1/179,0,49/400,1,56470582195755647/713125,108542413504537/25,36,41⟩,
  ⟨⟨316555275832,21209203480744/73,1/14⟩,1/12,3798663310008/2797,1/233,0,1/14,19/2,28124353482713598/1429267,316555275833,34,38⟩,
  ⟨⟨1471297313,1471297313/13,1/14⟩,1/12,1535179675988241035820/457866265918871,86056804307/38148350759547,658247275658608640/38148350759547,1/14,19/4,1126121175200905155145225/166663320794469044,1471297314,22,30⟩,
  ⟨⟨3632308,3632308/13,1/14⟩,1/12,17322278182780344/1513013857907,320865863/126057749337,139019449532416/126057749337,1/14,19/6,6996085772311763696/413052783208611,3632309,14,21⟩,
  ⟨⟨12402,954,1/14⟩,0,11108/77,9/1001,16384/1001,1/14,19/8,484/7,12403,6,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_18 : SunAt22.test z22_18 SunProfile.p22 r22_18 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_18 : Sun22Criterion.Local 22 18 4947802324992 7 :=
  SunAt22.lower (z := z22_18) (xs := r22_18) rfl (by decide +kernel)
    SunProfile.field22 check22_18 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_30 : SunSpacing.Pattern := ⟨22,6,1,3,4,6⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_30 : List SunGeo.Row := [
  ⟨⟨8246337208320,25151328485376/5,83/200⟩,85/12,98956046499864/1369,1/107,0,181/1000,1,340941152566603583/855625,168843754340377/25,38,42⟩,
  ⟨⟨584291241203,49664755502255/97,1/14⟩,1/12,7011494894460/2521,1/210,0,1/14,19/3,360538663268253709/10270554,584291241204,35,39⟩,
  ⟨⟨3013005210,3013005210/13,1/14⟩,1/12,5165151792/619,1/361,0,1/14,19/5,3918413556756/281645,3013005211,23,31⟩,
  ⟨⟨9039710,9039710/13,1/14⟩,1/12,125212702164378240/4812913209841,1067251861/400987163165,393371196063744/400987163165,1/14,19/7,2739544717850171878/62567871727933,9039711,15,23⟩,
  ⟨⟨28183,28183/13,1/14⟩,0,2638163/9737,75/9737,262144/9737,1/14,19/9,28365/182,28184,7,14⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_30 : SunAt22.test z22_30 SunProfile.p22 r22_30 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_30 : Sun22Criterion.Local 22 30 8246337208320 6 :=
  SunAt22.lower (z := z22_30) (xs := r22_30) rfl (by decide +kernel)
    SunProfile.field22 check22_30 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_32 : SunSpacing.Pattern := ⟨22,6,1,3,4,6⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_32 : List SunGeo.Row := [
  ⟨⟨8796093022208,134140418588672/25,83/200⟩,85/12,105553116266520/1369,1/107,0,181/1000,1,1818352813688302651/4278125,900500023148669/125,38,42⟩,
  ⟨⟨623243990616,52975739202360/97,1/14⟩,1/12,7478927887416/2521,1/210,0,1/14,19/3,192287287075896799/5135277,623243990617,35,39⟩,
  ⟨⟨3213872224,3213872224/13,1/14⟩,1/12,38566466712/4333,1/361,0,1/14,19/5,4179641108463/281645,3213872225,23,31⟩,
  ⟨⟨9642358,9642358/13,1/14⟩,1/12,47750961993267808/1725293421939,1151019933/431227437157,419595968577536/431227437157,1/14,19/7,22005694346091240446/471005104189347,9642359,15,23⟩,
  ⟨⟨29983,29983/13,1/14⟩,0,2773163/9737,75/9737,262144/9737,1/14,19/9,30165/182,29984,7,14⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_32 : SunAt22.test z22_32 SunProfile.p22 r22_32 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_32 : Sun22Criterion.Local 22 32 8796093022208 6 :=
  SunAt22.lower (z := z22_32) (xs := r22_32) rfl (by decide +kernel)
    SunProfile.field22 check22_32 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_33 : SunSpacing.Pattern := ⟨22,6,1,3,4,6⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_33 : List SunGeo.Row := [
  ⟨⟨9070970929152,138332306669568/25,83/200⟩,85/12,108851651149848/1369,1/107,0,181/1000,1,1875176339115945019/4278125,928640648872061/125,38,42⟩,
  ⟨⟨642720365323,54631231052455/97,1/14⟩,1/12,7712644383900/2521,1/210,0,1/14,19/3,132197509864624023/3423518,642720365324,35,39⟩,
  ⟨⟨3314305731,3314305731/13,1/14⟩,1/12,39771668796/4333,1/361,0,1/14,19/5,1231501395519/80470,3314305732,23,31⟩,
  ⟨⟨9943682,9943682/13,1/14⟩,1/12,30545464367401584/1071472758761,1192903969/446347574153,432708354834432/446347574153,1/14,19/7,4698562221516413648/97504021047251,9943683,15,23⟩,
  ⟨⟨30883,30883/13,1/14⟩,0,405809/1391,75/9737,262144/9737,1/14,19/9,31065/182,30884,7,14⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_33 : SunAt22.test z22_33 SunProfile.p22 r22_33 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_33 : Sun22Criterion.Local 22 33 9070970929152 6 :=
  SunAt22.lower (z := z22_33) (xs := r22_33) rfl (by decide +kernel)
    SunProfile.field22 check22_33 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_77 : SunSpacing.Pattern := ⟨22,6,2,1,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_77 : List SunGeo.Row := [
  ⟨⟨21165598834688,322775382228992/25,83/200⟩,467/416,8804889115231040/38323,1/91,0,181/1000,1,248976391218526607537/119759375,2166828180701309/125,40,43⟩,
  ⟨⟨487676428542,227744892129114/883,9/50⟩,253/12,5852117142528/3049,1/233,0,9/50,1,401113131017288912/67306675,9997366785136/25,32,38⟩,
  ⟨⟨42385783392,10723603198176/265,1/14⟩,1/12,508629400728/4213,1/351,0,1/14,17,21252634465443069/7815115,42385783393,31,35⟩,
  ⟨⟨130789267,130789267/13,1/14⟩,1/12,14852392444089009996/46658347610977,8087578093/3887521669407,89965471788433408/3887521669407,1/14,17/3,2068259553433737352531/3639351113656206,130789268,19,26⟩,
  ⟨⟨344849,344849/13,1/14⟩,1/12,918549132/587347,187/48930,3014656/24465,1/14,17/5,776432029251/534485770,344850,10,18⟩,
  ⟨⟨1694,1694/13,1/14⟩,0,1240/37,9/1036,2432/259,1/14,17/7,134/13,1695,3,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_77 : SunAt22.test z22_77 SunProfile.p22 r22_77 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_77 : Sun22Criterion.Local 22 77 21165598834688 6 :=
  SunAt22.lower (z := z22_77) (xs := r22_77) rfl (by decide +kernel)
    SunProfile.field22 check22_77 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_88 : SunSpacing.Pattern := ⟨22,6,2,1,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_88 : List SunGeo.Row := [
  ⟨⟨24189255811072,368886151118848/25,83/200⟩,467/416,10062730417406784/32915,1/78,0,181/1000,1,47881802640111238813/20571875,2476375063658621/125,41,44⟩,
  ⟨⟨648917298531,303044378413977/883,9/50⟩,253/12,7787007582396/3049,1/233,0,9/50,1,1067467009443872857/134613350,26605609239821/50,32,38⟩,
  ⟨⟨56399830800,2853831438480/53,1/14⟩,1/12,676797969624/4213,1/351,0,1/14,17,5655882193852929/1563023,56399830801,31,35⟩,
  ⟨⟨174032233,174032233/13,1/14⟩,1/12,55826704173165494772/134817769687025,23980511549/11232815764623,239421663224004608/11232815764623,1/14,17/3,55994000904659094677411/73610502249115650,174032234,19,27⟩,
  ⟨⟨448597,448597/13,1/14⟩,1/12,60597876/30913,187/48930,3014656/24465,1/14,17/5,53741373773/28130830,448598,10,18⟩,
  ⟨⟨2123,2123/13,1/14⟩,0,1391/37,1/111,1024/111,1/14,17/7,2305/182,2124,3,11⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_88 : SunAt22.test z22_88 SunProfile.p22 r22_88 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_88 : Sun22Criterion.Local 22 88 24189255811072 6 :=
  SunAt22.lower (z := z22_88) (xs := r22_88) rfl (by decide +kernel)
    SunProfile.field22 check22_88 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_128 : SunSpacing.Pattern := ⟨22,6,2,1,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_128 : List SunGeo.Row := [
  ⟨⟨35184372088832,536561674354688/25,83/200⟩,467/416,14636698788954944/32915,1/78,0,181/1000,1,69646258385607261853/20571875,3602000092594301/125,41,44⟩,
  ⟨⟨943879706955,440791823147985/883,9/50⟩,253/12,11326556483484/2773,1/210,0,9/50,1,91550479540469489/24485590,7739813597041/10,31,39⟩,
  ⟨⟨90201270228,22820921367684/265,1/14⟩,1/12,1082415242760/3337,1/278,0,1/14,17,35232210251467839/6190135,90201270229,32,36⟩,
  ⟨⟨351398415,351398415/13,1/14⟩,1/12,10321725994490261092/12709973992783,6999388425/3176910215827,60428743054721024/3176910215827,1/14,17/3,32212548203995691974397/20818937400178554,351398416,20,28⟩,
  ⟨⟨879771,879771/13,1/14⟩,1/12,833452676/235867,213/58949,10485760/58949,1/14,17/5,2468602468879/643916910,879772,11,19⟩,
  ⟨⟨3828,3828/13,1/14⟩,0,78349930/1350019,14607/1350019,11202560/1350019,1/14,17/7,2005/91,3829,4,11⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_128 : SunAt22.test z22_128 SunProfile.p22 r22_128 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_128 : Sun22Criterion.Local 22 128 35184372088832 6 :=
  SunAt22.lower (z := z22_128) (xs := r22_128) rfl (by decide +kernel)
    SunProfile.field22 check22_128 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_132 : SunSpacing.Pattern := ⟨22,6,2,1,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_132 : List SunGeo.Row := [
  ⟨⟨36283883716608,553329226678272/25,83/200⟩,467/416,13298762666176/29,1/78,0,181/1000,1,316399576916990591/90625,3714562595487869/125,41,44⟩,
  ⟨⟨973375947797,454566567621199/883,9/50⟩,253/12,11680511373588/2773,1/210,0,9/50,1,472057160127251343/122427950,39908413859727/50,31,39⟩,
  ⟨⟨93020059923,23534075160519/265,1/14⟩,1/12,1116240719100/3337,1/278,0,1/14,17,10380919091937489/1768610,93020059924,32,36⟩,
  ⟨⟨362379616,362379616/13,1/14⟩,1/12,528164039741097639768/631156475157421,115954428361/52586710060755,997074261778628608/52586710060755,1/14,17/3,274988386504284189544679/172305717717975933,362379617,20,28⟩,
  ⟨⟨906554,906554/13,1/14⟩,1/12,856271792/235867,213/58949,10485760/58949,1/14,17/5,1272855135284/321958455,906555,11,19⟩,
  ⟨⟨3932,3932/13,1/14⟩,0,578481278/9746429,106097/9746429,80547840/9746429,1/14,17/7,2057/91,3933,4,11⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_132 : SunAt22.test z22_132 SunProfile.p22 r22_132 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_132 : Sun22Criterion.Local 22 132 36283883716608 6 :=
  SunAt22.lower (z := z22_132) (xs := r22_132) rfl (by decide +kernel)
    SunProfile.field22 check22_132 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_192 : SunSpacing.Pattern := ⟨22,6,2,1,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_192 : List SunGeo.Row := [
  ⟨⟨52776558133248,804842511532032/25,83/200⟩,41/26,1372190511464500/2043,1/77,0,181/1000,1,30440138294414901757/6384375,5403000138891389/125,42,45⟩,
  ⟨⟨1730802444898,70962900240818/67,1/4⟩,253/12,20769629338800/2449,1/183,0,1/4,1,28216406858210007/328166,2596203667349/2,36,40⟩,
  ⟨⟨187285687177,47383278855781/265,1/14⟩,1/12,2247428246148/3037,1/253,0,1/14,17,132090909605894637/11267270,187285687178,33,37⟩,
  ⟨⟨801683876,801683876/13,1/14⟩,1/12,2694102216878276576808/1474373326059041,274543266221/122841565232735,2205803865176014848/122841565232735,1/14,17/3,203665387014818459429867/57500559716302599,801683877,21,29⟩,
  ⟨⟨1979560,1979560/13,1/14⟩,1/12,503768936/70353,114/35167,13107200/35167,1/14,17/5,849773280947/96031845,1979561,13,20⟩,
  ⟨⟨7757,7757/13,1/14⟩,0,2026901/19943,219/19943,163840/19943,1/14,17/7,7939/182,7758,5,12⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_192 : SunAt22.test z22_192 SunProfile.p22 r22_192 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_192 : Sun22Criterion.Local 22 192 52776558133248 6 :=
  SunAt22.lower (z := z22_192) (xs := r22_192) rfl (by decide +kernel)
    SunProfile.field22 check22_192 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_484 : SunSpacing.Pattern := ⟨22,6,2,1,4,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_484 : List SunGeo.Row := [
  ⟨⟨133040906960896,2028873831153664/25,83/200⟩,41/26,1153021193661116/577,1/65,0,181/1000,1,20804231636571185271/1803125,13620062850121853/125,43,46⟩,
  ⟨⟨5149474735054,211128464137214/67,1/4⟩,253/12,61793696820672/2401,1/179,0,1/4,1,78882228729178629/321734,7724212102583/2,37,41⟩,
  ⟨⟨568351022403,143792808667959/265,1/14⟩,1/12,6820212268860/2521,1/210,0,1/14,17,326655771678194199/9352910,568351022404,35,39⟩,
  ⟨⟨2930806541,225446657,1/14⟩,1/12,5024239788/619,1/361,0,1/14,17/3,319007045585/25998,2930806542,23,31⟩,
  ⟨⟨8793096,676392,1/14⟩,1/12,118179692226370152/4664380803623,1032972515/388612319259,382639564914688/388612319259,1/14,17/5,6715589290060376671/163253328126805,8793097,15,23⟩,
  ⟨⟨27448,27448/13,1/14⟩,0,2583038/9737,75/9737,262144/9737,1/14,17/7,13815/91,27449,7,14⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_484 : SunAt22.test z22_484 SunProfile.p22 r22_484 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_484 : Sun22Criterion.Local 22 484 133040906960896 6 :=
  SunAt22.lower (z := z22_484) (xs := r22_484) rfl (by decide +kernel)
    SunProfile.field22 check22_484 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z22_3872 : SunSpacing.Pattern := ⟨22,4,3,1,4,6⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r22_3872 : List SunGeo.Row := [
  ⟨⟨1064327255687168,16230990649229312/25,83/200⟩,7/6,1277192706824604/29,1/23,0,943/3400,1,39651744732212903783/308125,326881508402921897/425,46,49⟩,
  ⟨⟨95422443613332,667957105293324/13,1/4⟩,33/26,2480983533946684/1723,1/65,0,1/4,1,246786294795001426/22399,71566832710000,43,46⟩,
  ⟨⟨3267512578750,107827915098750/59,1/4⟩,75/4,13070050315008/791,1/179,0,1/4,1,13728454099693763/93338,4901268868127/2,37,41⟩,
  ⟨⟨326338171582,24475362868650/79,1/14⟩,1/12,3916058059008/2797,1/233,0,1/14,15,31521819840064486/1546741,326338171583,34,38⟩,
  ⟨⟨1516766618,1516766618/13,1/14⟩,1/12,3264833803783480537680/944693038611997,177585081649/78709621127529,1357179796722810880/78709621127529,1/14,5,592647903518773928596100/85967066513691727,1516766619,22,30⟩,
  ⟨⟨3743970,3743970/13,1/14⟩,1/12,18552110970095280/1578403906741,336386881/131505626655,143293091938304/131505626655,1/14,3,2532831547546396696/143634755513431,3743971,14,21⟩,
  ⟨⟨12733,12733/13,1/14⟩,0,147383/1001,9/1001,16384/1001,1/14,15/7,1845/26,12734,6,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check22_3872 : SunAt22.test z22_3872 SunProfile.p22 r22_3872 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem case22_3872 : Sun22Criterion.Local 22 3872 1064327255687168 4 :=
  SunAt22.lower (z := z22_3872) (xs := r22_3872) rfl (by decide +kernel)
    SunProfile.field22 check22_3872 (by decide +kernel)

end SunCases
end

-- SunJoin22
section
namespace SunAdjust22
open SunCases

set_option maxHeartbeats 2000000 in
theorem jobs22 : Jobs 22 family22 := by
  unfold Jobs
  simp only [family22, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case22_1, case22_2, case22_3, case22_4, case22_5, case22_6, case22_7, case22_8, case22_9, case22_11, case22_13, case22_14, case22_15, case22_16, case22_32, case22_33, case22_77, case22_88, case22_128, case22_132, case22_484, case22_3872⟩

set_option maxHeartbeats 2000000 in
theorem at22 : SunExact.BlockAt 22 := adaptive22 jobs22

end SunAdjust22
end

theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H4 := SunAdjust22.at22
