import OMAReductions.R_arxiv_1801_04770_R2_H1_R2
import Mathlib

/-!
# A fourth-power test and local witnesses for the unramified odd trace

Source: https://arxiv.org/abs/1801.04770, Conjecture 32
Source: https://github.com/lefttosolve2/open-math-agents/pull/378933
Credit: @Antimony67

The fourth-power product with arbitrary bases handles both exponents
8 and 12. At exponent 10 the four indices 3, 5, 7, 17 yield explicit
equations. Indices 1 modulo 10 lead to a statement which does not
require the index to be prime or the seed to be a perfect power.

For the remaining primes one local witness suffices. The multiplicity
of 1 - T_p(z) at an eligible prime q is twice that of T_q(z) - z,
where z = 1 - g^10. The order is signed by the quadratic character
of -2. A necessary condition modulo 25 couples the two parameters.
The theorem necessary recovers the local witness from the target.

The separate theorem from_square_class gives a sufficient estimate on
the squarefree part of a^10 - 2. It uses a finite residual check on
six indices. The numerical implication spectral_transfer identifies
one possible input for it. This estimate is a premise only, inspired by
the degree-twelve method in OpenAI, The Erdos-Mollin-Walsh conjecture
and gaps in powerful progressions (2026), Sections 3 and 15, and
D. Goel, hexagon:2612.02373v2, Appendix B. No such external theorem
is used to justify the main implication.
-/

namespace OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1
open Polynomial Polynomial.Chebyshev Real
open OMA.R_arxiv_1801_04770_R2 OMA.R_arxiv_1801_04770_R2_H1_R2

/-- The exponent-four equation, including both even bases. -/
def H1 : Prop :=
  ∀ a b w : ℕ, 2≤a → 2≤b → (a^4-2)*(b^4-2)=w^2 → a=b

/-- Four fixed equations of degrees one, two, three and eight in the seed.
The last two only need the residue classes reached below. -/
def H2 : Prop :=
  ∀ g t : ℕ, 3≤g →
    2*g^10≠t^5+3 ∧
    (¬5 ∣ g → 4*g^20+5≠10*g^10+t^5) ∧
    (¬7 ∣ g → ((g:ℤ)^10%25=0 ∨ (g:ℤ)^10%25=1) →
      (t:ℤ)^5≠8*(g:ℤ)^30-28*(g:ℤ)^20+28*(g:ℤ)^10-7) ∧
    (g^16<t → ¬17 ∣ t → (25:ℤ) ∣ (g:ℤ)^10-1 →
      let z := 2*((g:ℤ)^10-1)
      (t:ℤ)^5≠z^8-z^7-7*z^6+6*z^5+15*z^4-10*z^3-10*z^2+4*z+1)

/-- A family with no primality or perfect-power requirement on the seed. -/
def H3 : Prop :=
  ∀ x t r : ℕ, 59049≤x → 0<r →
    (T ℤ ((10*r+1:ℕ):ℤ)).eval ((x:ℤ)-1)+1≠(x:ℤ)*(t:ℤ)^10

/-- A single prime at which the Frobenius difference detects the obstruction. -/
def H4 : Prop :=
  ∀ g p : ℕ, 3≤g → p.Prime → 13≤p → p≠17 → ¬p ∣ g → p%5≠1 →
    (g%5=1 ∨ g%5=4 ∨ (5 ∣ g ∧ (p%25=7 ∨ p%25=18 ∨ p%25=24)) ∨
      ((g%5=2 ∨ g%5=3) ∧ p%30=29)) →
    let z := 1-(g:ℤ)^10
    ∃ q : ℕ, q.Prime ∧ p<q ∧ ¬q ∣ g ∧
      (((q%8=1 ∨ q%8=3) ∧ p ∣ q-1) ∨ ((q%8=5 ∨ q%8=7) ∧ p ∣ q+1)) ∧
      (q:ℤ) ∣ 1-(T ℤ (p:ℤ)).eval z ∧
      ¬ 5 ∣ ((T ℤ (q:ℤ)).eval z - z).natAbs.factorization q

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396238
lemma half_polys {x : ℕ} (hx : 3≤x) (F : ℕ → ℕ)
    (hf : ∀ i : ℕ, (x:ℤ)*(F i:ℤ) =
      (T ℤ ((i:ℤ)+1)).eval ((x:ℤ)-1) + (T ℤ (i:ℤ)).eval ((x:ℤ)-1)) :
    (F 1:ℤ)=2*x-3 ∧ (F 2:ℤ)=4*(x:ℤ)^2-10*x+5 ∧
    (F 3:ℤ)=8*(x:ℤ)^3-28*(x:ℤ)^2+28*x-7 := by
  have h₁ := half_step hx F hf 0
  have h₂ := half_step hx F hf 1
  have h₃ := half_step hx F hf 2
  have hT₂ : T ℤ 2=2*X^2-1 := by
    have hh := T_add_two ℤ 0
    rw [zero_add,zero_add,T_one,T_zero] at hh
    rw [hh];ring
  have hT₃ : T ℤ 3=2*X*(2*X^2-1)-X := by
    have hh := T_add_two ℤ 1
    rw [show (1:ℤ)+2=3 by decide,one_add_one_eq_two,hT₂,T_one] at hh
    exact hh
  rw [half_zero hx F hf] at h₁
  norm_num only [Nat.cast_zero,zero_add,Nat.cast_one,Nat.cast_ofNat,one_add_one_eq_two,
    show (2:ℤ)+1=3 by decide,show (2:ℕ)+1=3 by decide,T_one,hT₂,hT₃,eval_X,eval_ofNat,
    eval_mul,eval_pow,eval_sub,eval_one] at h₁ h₂ h₃
  refine ⟨?_,?_,?_⟩
  · linear_combination h₁
  · linear_combination h₂-h₁
  · linear_combination h₃-h₂+h₁

lemma fifth_value {g p t i : ℕ} (hg : 3≤g) (hi : p=2*i+1)
    (h : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10) :
    ∃ F : ℕ → ℕ, (∀ j : ℕ, ((g^10:ℕ):ℤ)*(F j:ℤ) =
      (T ℤ ((j:ℤ)+1)).eval (((g^10:ℕ):ℤ)-1) + (T ℤ (j:ℤ)).eval (((g^10:ℕ):ℤ)-1)) ∧
        F i=t^5 := by
  have hx : 3≤g^10 := (show 3≤3^10 by decide).trans (Nat.pow_le_pow_left hg 10)
  obtain ⟨F,hf⟩ := half_values _ hx
  have hv := half_product hx F hf i
  rw [← show (p:ℤ)=2*(i:ℤ)+1 by exact_mod_cast hi] at hv
  push_cast at hv h
  rw [h,mul_pow] at hv
  have hh := mul_left_cancel₀ (by positivity : (g:ℤ)^10≠0) hv
  refine ⟨F,hf,Nat.pow_left_injective (by decide : (2:ℕ)≠0) ?_⟩
  change (F i)^2=(t^5)^2
  rw [← pow_mul]
  exact_mod_cast hh.symm

lemma trace_rec {x : ℕ} (hx : 3≤x) (F : ℕ → ℕ)
    (hf : ∀ i : ℕ, (x:ℤ)*(F i:ℤ) =
      (T ℤ ((i:ℤ)+1)).eval ((x:ℤ)-1) + (T ℤ (i:ℤ)).eval ((x:ℤ)-1))
    (i : ℕ) : (F (i+2):ℤ)=2*((x:ℤ)-1)*F (i+1)-F i := by
  let r := (x:ℤ)-1
  have h (n : ℤ) : (T ℤ (n+2)).eval r=2*r*(T ℤ (n+1)).eval r-(T ℤ n).eval r := by
    rw [T_add_two,eval_sub,eval_mul,eval_mul,eval_ofNat,eval_X]
  apply mul_left_cancel₀ (show (x:ℤ)≠0 by omega)
  rw [mul_sub,mul_left_comm (x:ℤ) (2*((x:ℤ)-1)),hf,hf,hf,Nat.cast_add,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one,show (i:ℤ)+2+1=i+1+2 by ring,
    show (i:ℤ)+1+1=i+2 by ring]
  unfold r at h
  have hh := h ((i:ℤ)+1)
  rw [show (i:ℤ)+1+1=i+2 by ring] at hh
  linear_combination hh+h i

lemma explicit17 (z : ℤ) (F : ℕ → ℕ)
    (hz : F 0=1) (ho : (F 1:ℤ)=z-1)
    (hr : ∀ i, (F (i+2):ℤ)=z*F (i+1)-F i) :
    (F 8:ℤ)=z^8-z^7-7*z^6+6*z^5+15*z^4-10*z^3-10*z^2+4*z+1 := by
  have h₂ := hr 0
  have h₃ := hr 1
  have h₄ := hr 2
  have h₅ := hr 3
  have h₆ := hr 4
  have h₇ := hr 5
  have h₈ := hr 6
  norm_num only [Nat.reduceAdd] at h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [h₈,h₇,h₆,h₅,h₄,h₃,h₂,ho,hz,Nat.cast_one]
  ring

lemma case17 {g t : ℕ} (hg : 3≤g)
    (he : (T ℤ 17).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10) :
    let z := 2*((g:ℤ)^10-1)
    (t:ℤ)^5=z^8-z^7-7*z^6+6*z^5+15*z^4-10*z^3-10*z^2+4*z+1 := by
  have h := fifth_value hg (by decide : 17=2*8+1) (t:=t) (by simpa only [Nat.cast_ofNat] using he)
  obtain ⟨F,hf,hF⟩ := h
  have hx : 3≤g^10 := (show 3≤3^10 by decide).trans (Nat.pow_le_pow_left hg 10)
  have h₁ := (half_polys hx F hf).1
  have hr := trace_rec hx F hf
  push_cast at h₁ hr
  have hh := explicit17 (2*((g:ℤ)^10-1)) F (half_zero hx F hf) (by linarith only [h₁]) hr
  rw [hF,Nat.cast_pow] at hh
  exact hh

lemma exact_seed_mod {g p t : ℕ} (hg : 3≤g) (hp : Odd p)
    (h : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10) :
    (g:ℤ)^10 ∣ (t:ℤ)^5-(-1:ℤ)^(p/2)*p := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨F,hf,hF⟩ := fifth_value hg hi h
  have hx : 3≤g^10 := (show 3≤3^10 by decide).trans (Nat.pow_le_pow_left hg 10)
  have hh := half_mod hx F hf i
  rw [hF,← show (p:ℤ)=2*(i:ℤ)+1 by exact_mod_cast hi] at hh
  rw [show p/2=i by omega]
  push_cast at hh
  exact hh

lemma trace_six (k : ℤ) :
    (T ℤ (6*k+1)).eval (-2) ≡ -2+10*k [ZMOD 25] := by
  let a := fun j : ℤ => (T ℤ (6*j+1)).eval (-2)
  let E := fun j => a j ≡ -2+10*j [ZMOD 25]
  have h₆ : (T ℤ 6).eval (-2)=1351 := by
    have h (i : ℤ) : (T ℤ (i+2)).eval (-2)= -4*(T ℤ (i+1)).eval (-2)-(T ℤ i).eval (-2) := by
      rw [T_add_two,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat]
      ring
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    have h₄ := h 4
    norm_num only [T_zero,T_one,eval_one,eval_X] at h₀ h₁ h₂ h₃ h₄
    linarith only [h₀,h₁,h₂,h₃,h₄]
  have h₀ : E 0 := by simp [E,a]
  have h₁ : E 1 := by
    have h := (trace_product (-2) 6 1)
    have h' := (trace_product (-2) 3 2)
    have h₂ := trace_product (-2) 1 1
    have h₃ := trace_product (-2) 2 1
    norm_num only [T_zero,T_one,eval_one,eval_X,h₆] at h h' h₂ h₃
    rw [show (T ℤ 2).eval (-2)=7 by linarith only [h₂]] at h₃ h'
    unfold E a
    norm_num only
    rw [show (T ℤ 7).eval (-2)= -5042 by linarith only [h₃,h',h]]
    decide
  have hrec (j : ℤ) : a (j+1)+a (j-1)=2702*a j := by
    have h := trace_product (-2) (6*j+1) 6
    rw [h₆] at h
    unfold a
    rw [show 6*(j+1)+1=6*j+1+6 by ring,show 6*(j-1)+1=6*j+1-6 by ring]
    linarith only [h]
  suffices E k ∧ E (k+1) from this.1
  induction k using Int.induction_on with
  | zero => exact ⟨h₀,by simpa using h₁⟩
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    have h := hrec ((k:ℤ)+1)
    rw [add_sub_cancel_right] at h
    have hl := ih.1
    have hr := ih.2
    simp only [E,Int.modEq_iff_dvd] at hl hr ⊢
    omega
  | pred k ih =>
    rw [sub_add_cancel]
    refine ⟨?_,ih.1⟩
    have h := hrec (-(k:ℤ))
    have hl := ih.1
    have hr := ih.2
    simp only [E,Int.modEq_iff_dvd] at hl hr ⊢
    omega

lemma tenth_mod (a : ℕ) :
    (a:ℤ)^10%25=0 ∨ (a:ℤ)^10%25=1 ∨ (a:ℤ)^10%25=24 := by
  have ht : ∀ x : ZMod 25, (x^10).val=0 ∨ (x^10).val=1 ∨ (x^10).val=24 := by decide +kernel
  have h := ht (a:ZMod 25)
  have h' := ZMod.val_intCast (n:=25) ((a:ℤ)^10)
  push_cast at h'
  omega

lemma seed_mod (g : ℕ) : 5 ∣ g ∨ g%5=1 ∨ g%5=4 ∨ (g:ℤ)^10%25=24 := by
  have ht : ∀ x : ZMod 25, x.val%5=0 ∨ x.val%5=1 ∨ x.val%5=4 ∨ (x^10).val=24 := by
    decide +kernel
  have h := ht (g:ZMod 25)
  have h' := ZMod.val_intCast (n:=25) ((g:ℤ)^10)
  have h'' := ZMod.val_natCast (n:=25) g
  push_cast at h'
  omega

lemma five_seed {g p t : ℕ} (hg : 3≤g) (hp : p.Prime) (ho : Odd p)
    (hp' : 7≤p) (hne : p%5≠1) (h5 : 5 ∣ g)
    (h : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10) :
    p%25=7 ∨ p%25=18 ∨ p%25=24 := by
  have hh : (25:ℤ) ∣ (t:ℤ)^5-(-1:ℤ)^(p/2)*p := by
    apply dvd_trans _ (exact_seed_mod hg ho h)
    have hd : 5 ∣ (g:ℤ) := by exact_mod_cast h5
    exact dvd_trans (pow_dvd_pow_of_dvd hd 2) (pow_dvd_pow _ (by decide : 2≤10))
  have he : (25:ℤ) ∣ (t:ℤ)^10-(p:ℤ)^2 := by
    have hd := dvd_mul_of_dvd_right hh ((t:ℤ)^5+(-1:ℤ)^(p/2)*p)
    have eps : ((-1:ℤ)^(p/2))^2=1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      norm_num
    rw [← sq_sub_sq,mul_pow,eps,one_mul,← pow_mul] at hd
    exact hd
  have hx : ¬5 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h
    omega
  have ht : ∀ a : ZMod 25, a.val%5≠0 → a.val%5≠1 →
      ((a^2).val=0 ∨ (a^2).val=1 ∨ (a^2).val=24) →
      a.val=7 ∨ a.val=18 ∨ a.val=24 := by decide +kernel
  have hl := ZMod.val_natCast (n:=25) p
  have hv := ZMod.val_intCast (n:=25) ((p:ℤ)^2)
  push_cast at hv
  have hs := ht p (by omega) (by omega) (by have := tenth_mod t;omega)
  omega

lemma near_minus {g p t : ℕ} (hp : p.Prime) (ho : Odd p) (hp' : 7≤p)
    (hne : p%5≠1) (hx : (g:ℤ)^10%25=24)
    (h : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10) :
    p%30=29 := by
  have h3 : ¬3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
    omega
  obtain ⟨k,hk⟩ : ∃ k : ℤ, 6*k+1=p ∨ 6*k+1= -(p:ℤ) := by
    have := Nat.odd_iff.mp ho
    rcases (by omega : p%6=1 ∨ p%6=5) with he|he
    · exact ⟨(p:ℤ)/6,Or.inl (by omega)⟩
    exact ⟨(-(p:ℤ)-1)/6,Or.inr (by omega)⟩
  have ht := trace_six k
  have hu : T ℤ (6*k+1)=T ℤ (p:ℤ) := by
    rcases hk with hk|hk
    · rw [hk]
    rw [hk,T_neg]
  rw [hu,Int.modEq_iff_dvd] at ht
  have he := dvd_trans (show (25:ℤ) ∣ ((g:ℤ)^10-1)-(-2) by omega)
    (Polynomial.sub_dvd_eval_sub _ _ (T ℤ (p:ℤ)))
  have hi := tenth_mod (g*t)
  omega

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396238
lemma ring_trace {K : Type*} [Field K] (Y : ℤ) (z : K) (h : 2*(Y:K)*z=1+z^2) (n : ℕ) :
    2*(((T ℤ (n:ℤ)).eval Y:ℤ):K)*z^n=1+z^(2*n) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num;exact h
  | more n h₀ h₁ =>
    rw [show ((n+2:ℕ):ℤ)=(n:ℤ)+2 by norm_num,T_add_two,eval_sub,eval_mul,
      eval_mul,eval_ofNat,eval_X,← show ((n+1:ℕ):ℤ)=(n:ℤ)+1 by norm_num]
    rw [show 2*(n+1)=2*n+2 by omega,pow_add z (2*n) 2] at h₁
    rw [show 2*(n+2)=2*n+4 by omega,pow_add z (2*n)]
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_ofNat]
    rw [pow_add z n 2]
    rw [pow_succ z n] at h₁
    linear_combination 2*(Y:K)*z*h₁-z^2*h₀+(1+z^(2*n)*z^2)*h

/- If q divides the odd-index trace quotient, the two possible orders
are distinguished just by q mod 8. Take w with w+w⁻¹=2(1-g^10).
Then (w-1)^2=-2*g^10*w, and Frobenius reads off the sign. -/
set_option maxHeartbeats 750000 in
lemma signed_order {p q g : ℕ} (ho : Odd p) (hq : q.Prime) (hq' : 2<q)
    (hg : ¬q ∣ g) (hpq : p ∣ q-1 ∨ p ∣ q+1)
    (hd : (q:ℤ) ∣ 1-(T ℤ (p:ℤ)).eval (1-(g:ℤ)^10)) :
    ((q%8=1 ∨ q%8=3) ∧ p ∣ q-1) ∨ ((q%8=5 ∨ q%8=7) ∧ p ∣ q+1) := by
  letI : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  let f : ZMod q →+* K := algebraMap _ _
  let Y := 1-(g:ℤ)^10
  have hoq := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have htwo : (2:ZMod q)≠0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact hq'.not_ge (Nat.le_of_dvd (by decide) this)
  have htwo' : (2:K)≠0 := by
    have h := (map_ne_zero_iff f f.injective).mpr htwo
    rwa [map_ofNat] at h
  have hgz : (g:ZMod q)≠0 := by simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using hg
  have hgk : (g:K)^(q-1)=1 := by
    simpa only [map_pow,map_natCast,map_one] using congrArg f (ZMod.pow_card_sub_one_eq_one hgz)
  have hgk' : (g:K)≠0 := by
    have h := (map_ne_zero_iff f f.injective).mpr hgz
    rwa [map_natCast] at h
  have ht : (((T ℤ (p:ℤ)).eval Y:ℤ):K)=1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,sub_eq_zero] at hd
    simpa only [Y,map_one,map_intCast] using congrArg f hd.symm
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq ((Y:K)^2-1) (by decide : 0<2)
  let w := (Y:K)+r
  have hw : 2*(Y:K)*w=1+w^2 := by unfold w;linear_combination -hr
  have hw₁ : (w-1)^2=(-2:K)*g^10*w := by
    have h := hw
    unfold Y at h
    push_cast at h
    linear_combination -h
  have hw' : w≠1 := by
    intro he
    rw [he,sub_self,zero_pow (by decide : 2≠0),mul_one] at hw₁
    exact (mul_ne_zero (neg_ne_zero.mpr htwo') (pow_ne_zero 10 hgk')) hw₁.symm
  have hp : w^p=1 := by
    have h := ring_trace Y w hw p
    rw [ht,Nat.mul_comm,pow_mul] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination -h : (w^p-1)^2=0))
  have hF : w^q-1=(-2:K)^(q/2)*w^(q/2)*(w-1) := by
    calc
      _ = (w-1)^q := by rw [sub_pow_char,one_pow]
      _ = ((w-1)^2)^(q/2)*(w-1) := by rw [← pow_mul,← pow_succ,show 2*(q/2)+1=q by omega]
      _ = _ := by
        rw [hw₁,mul_pow,mul_pow,← pow_mul,show 10*(q/2)=(q-1)*5 by omega,pow_mul,hgk,one_pow,mul_one]
  have hE : (q%8=1 ∨ q%8=3) ↔ (-2:K)^(q/2)=1 := by
    rw [← ZMod.exists_sq_eq_neg_two_iff (p:=q) (by omega),
        ZMod.euler_criterion q (neg_ne_zero.mpr htwo),← f.injective.eq_iff]
    rw [map_pow,map_neg,map_ofNat,map_one]
  have lift (n : ℕ) (hn : p ∣ 2*n) : w^n=1 := by
    obtain ⟨a,ha⟩ := ho.coprime_two_right.dvd_of_dvd_mul_left hn
    rw [ha,pow_mul,hp,one_pow]
  rcases hpq with hm|hm
  · have h := lift (q/2) (by rwa [show 2*(q/2)=q-1 by omega])
    have hu : w^q=w := by
      calc
        _ = (w^(q/2))^2*w := by rw [← pow_mul,← pow_succ,show q/2*2+1=q by omega]
        _ = _ := by rw [h,one_pow,one_mul]
    rw [hu,h,mul_one] at hF
    exact Or.inl ⟨hE.mpr (mul_right_cancel₀ (sub_ne_zero.mpr hw') (hF.symm.trans (one_mul _).symm)),hm⟩
  have h := lift (q/2+1) (by rwa [show 2*(q/2+1)=q+1 by omega])
  have hh : w^q=w^(q/2) := by
    calc
      _ = w^(q/2+1)*w^(q/2) := by rw [← pow_add,show q/2+1+q/2=q by omega]
      _ = _ := by rw [h,one_mul]
  have hn : ¬ (q%8=1 ∨ q%8=3) := by
    intro he
    rw [hh,hE.mp he,one_mul,mul_sub,← pow_succ,h,mul_one] at hF
    have hu : w^(q/2)=1 := by
      apply mul_left_cancel₀ htwo'
      linear_combination hF
    rw [pow_succ,hu,one_mul] at h
    exact hw' h
  exact Or.inr ⟨by omega,hm⟩

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382608
lemma discard_unit {b : ℤ} {q : ℕ} (a : ℤ) (hb : ¬ (q:ℤ) ∣ b) :
    (a*b).natAbs.factorization q = a.natAbs.factorization q := by
  have hu : ¬ q ∣ b.natAbs := fun h =>
    hb (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have hb0 : b.natAbs ≠ 0 := fun h => hu (by rw [h]; exact dvd_zero _)
  by_cases ha : a.natAbs = 0
  · simp [Int.natAbs_mul,ha]
  rw [Int.natAbs_mul,Nat.factorization_mul ha hb0,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hu,add_zero]

/-- Once the trace is 1 mod q, multiplying its index by a number
prime to q leaves its distance from 1 unchanged in q-adic order. -/
lemma preserve (z : ℤ) (n m q : ℕ) (hq : q.Prime) (hm : ¬ q ∣ m)
    (hn : (q:ℤ) ∣ 1 - (T ℤ (n:ℤ)).eval z) :
    (1 - (T ℤ ((n*m:ℕ):ℤ)).eval z).natAbs.factorization q =
    (1 - (T ℤ (n:ℤ)).eval z).natAbs.factorization q := by
  rw [trace_mult]
  let a := (T ℤ (n:ℤ)).eval z
  obtain ⟨u,hu⟩ := linear_term a m
  change (1 - (T ℤ (m:ℤ)).eval a).natAbs.factorization q = _
  rw [hu,show 1 - (1 + (m:ℤ)^2 * (a-1) + (a-1)^2 * u) =
    (1-a)*((m:ℤ)^2 - (1-a)*u) by ring]
  apply discard_unit
  intro h
  have hq2 : (q:ℤ) ∣ (m:ℤ)^2 := by
    have hd : (q:ℤ) ∣ (1-a)*u := dvd_mul_of_dvd_left hn u
    simpa only [sub_add_cancel] using dvd_add h hd
  exact hm (hq.dvd_of_dvd_pow (show q ∣ m^2 by exact_mod_cast hq2))

lemma compare_orders (z : ℤ) (n m q : ℕ) (hq : q.Prime) (hn : ¬ q ∣ n) (hm : ¬ q ∣ m)
    (hn' : (q:ℤ) ∣ 1 - (T ℤ (n:ℤ)).eval z)
    (hm' : (q:ℤ) ∣ 1 - (T ℤ (m:ℤ)).eval z) :
    (1 - (T ℤ (n:ℤ)).eval z).natAbs.factorization q =
    (1 - (T ℤ (m:ℤ)).eval z).natAbs.factorization q := by
  rw [← preserve z n m q hq hm hn',← preserve z m n q hq hn hm',Nat.mul_comm n m]

lemma adjacent_product (z : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    (1 - (T ℤ ((q+1:ℕ):ℤ)).eval z) * (1 - (T ℤ ((q-1:ℕ):ℤ)).eval z) =
    ((T ℤ (q:ℤ)).eval z - z)^2 := by
  have h := (trace_pair z q 1).1
  rw [T_one,eval_X] at h
  rw [Nat.cast_add,Nat.cast_sub hq,Nat.cast_one,← h]
  ring


/-- For an odd n, both neighbors cannot contribute unless q divides
the seed. No restriction on the size of n relative to q is needed. -/
theorem local_order (z : ℤ) {n q : ℕ} (hn : Odd n) (hq : q.Prime) (ho : Odd q)
    (hqn : ¬ q ∣ n) (hz : ¬ (q:ℤ) ∣ 1-z)
    (hd : (q:ℤ) ∣ 1 - (T ℤ (n:ℤ)).eval z) :
    (1 - (T ℤ (n:ℤ)).eval z).natAbs.factorization q =
      2 * ((T ℤ (q:ℤ)).eval z - z).natAbs.factorization q := by
  have hq2 := hq.two_le
  have hm : ¬ q ∣ q-1 := fun h => by
    have := Nat.le_of_dvd (show 0 < q-1 by omega) h
    omega
  have hp : ¬ q ∣ q+1 := fun h =>
    hq.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp h)
  have disj (hplus : (q:ℤ) ∣ 1 - (T ℤ ((q+1:ℕ):ℤ)).eval z)
      (hminus : (q:ℤ) ∣ 1 - (T ℤ ((q-1:ℕ):ℤ)).eval z) : False := by
    have h₂ := trace_sub (show q-1 ≤ q+1 by omega) hplus hminus
    rw [show q+1-(q-1)=2 by omega] at h₂
    have h := trace_gcd n 2 hd h₂
    rw [hn.coprime_two_right.gcd_eq_one,Nat.cast_one,T_one,eval_X] at h
    exact hz h
  have pair := congrArg (fun a : ℤ => a.natAbs.factorization q)
    (adjacent_product z q (by omega))
  rw [Int.natAbs_pow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at pair
  obtain ⟨m,hm',h⟩ := neighbor_one z hq ho
  rcases hm' with rfl|rfl
  · rw [mul_comm (1 - (T ℤ ((q+1:ℕ):ℤ)).eval z),
      discard_unit _ (fun h' => disj h' h)] at pair
    exact (compare_orders z n (q-1) q hq hqn hm hd h).trans pair
  · rw [discard_unit _ (disj h)] at pair
    exact (compare_orders z n (q+1) q hq hqn hp hd h).trans pair

/-- A common test for every odd multiplier of the seed. -/
lemma local_value (V : ℕ → ℕ → ℕ)
    (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
    {x n q : ℕ} (hx : 3 ≤ x) (hn : Odd n) (hq : q.Prime) (ho : Odd q)
    (hqn : ¬ q ∣ n) (hz : ¬ q ∣ x) (hd : q ∣ V x n) :
    let z : ℤ := 1-x
    (V x n).factorization q = 2 * ((T ℤ (q:ℤ)).eval z - z).natAbs.factorization q := by
  let z : ℤ := 1-x
  have he : (V x n : ℤ) = 1 - (T ℤ (n:ℤ)).eval z := odd_value V hv hx hn
  have hqz : ¬ (q:ℤ) ∣ 1-z := by
    simp only [z,sub_sub_cancel]
    exact fun h => hz (by exact_mod_cast h)
  have hd' : (q:ℤ) ∣ 1 - (T ℤ (n:ℤ)).eval z := by rw [← he]; exact_mod_cast hd
  have hh := local_order z hn hq ho hqn hqz hd'
  rw [← he,Int.natAbs_natCast] at hh
  exact hh

lemma reconstruct {u e : ℕ} (hu : 0 < u)
    (h : ∀ q : ℕ, q.Prime → q ∣ u → e ∣ u.factorization q) :
    ∃ t : ℕ, u = t^e := by
  refine ⟨∏ q ∈ u.primeFactors, q^(u.factorization q / e),?_⟩
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization hu.ne').trans ?_
  apply Finset.prod_congr rfl
  intro q hq
  rw [← pow_mul,Nat.div_mul_cancel (h q (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq))]

lemma drop_factor {q a b : ℕ} (ha : ¬ q ∣ a) :
    (a*b).factorization q = b.factorization q := by
  have ha₀ : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  by_cases hb : b = 0
  · simp [hb]
  rw [Nat.factorization_mul ha₀ hb,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ha,zero_add]

section Base
variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

/- A local test for the entire prime-index equation. One exceptional q
is enough. Its congruence class mod 8 fixes the order condition. -/
set_option maxHeartbeats 720000 in
theorem local_test {g p : ℕ} (hg : 3≤g) (hp : p.Prime) (ho : Odd p) (hd : ¬p ∣ g) :
    (∃ t : ℕ, V (g^10) p=(g*t)^10) ↔
      ∀ q : ℕ, q.Prime → p<q → ¬q ∣ g →
        (((q%8=1 ∨ q%8=3) ∧ p ∣ q-1) ∨ ((q%8=5 ∨ q%8=7) ∧ p ∣ q+1)) →
        (q:ℤ) ∣ 1-(T ℤ (p:ℤ)).eval (1-(g:ℤ)^10) →
        5 ∣ ((T ℤ (q:ℤ)).eval (1-(g:ℤ)^10)-(1-(g:ℤ)^10)).natAbs.factorization q := by
  have hx := large_seed (by omega : 2≤g) (by decide : 3≤10)
  have eq : (V (g^10) p:ℤ)=1-(T ℤ (p:ℤ)).eval (1-(g:ℤ)^10) := by
    rw [odd_value V hv hx ho,Nat.cast_pow]
  have hval (q : ℕ) (hq : q.Prime) (hlt : p<q) (hqx : ¬q ∣ g^10)
      (hqv : q ∣ V (g^10) p) :
      (V (g^10) p).factorization q=
        2*((T ℤ (q:ℤ)).eval (1-(g:ℤ)^10)-(1-(g:ℤ)^10)).natAbs.factorization q := by
    have hqn : ¬q ∣ p := fun h => hlt.not_ge (Nat.le_of_dvd hp.pos h)
    have hqo := hq.odd_of_ne_two (by have := hp.two_le;omega)
    have h := local_value V hv hx ho hq hqo hqn hqx hqv
    dsimp only at h
    rwa [Nat.cast_pow] at h
  constructor
  · rintro ⟨t,ht⟩ q hq hlt hqg _ hqd
    have hqx : ¬q ∣ g^10 := fun he => hqg (hq.dvd_of_dvd_pow he)
    rw [← eq] at hqd
    have h := hval q hq hlt hqx (by exact_mod_cast hqd)
    rw [ht,mul_pow,drop_factor hqx,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h
    exact ⟨t.factorization q,by omega⟩
  intro H
  obtain ⟨u,hu,hm⟩ := quotient_value V hv hx ho
  have hpos : 0<u := by
    have h := le_value V hv hx hp.pos
    by_contra! hn
    rw [hu,show u=0 by omega,mul_zero] at h
    omega
  suffices ∃ t : ℕ, u=t^10 by
    obtain ⟨t,ht⟩ := this
    exact ⟨t,by rw [hu,ht,mul_pow]⟩
  apply reconstruct hpos
  intro q hq hqu
  have hlt : p<q := by
    by_contra! hle
    obtain ⟨heq,hx'⟩ := prime_multiplier V hv hx hp ho hu hm hq hle hqu
    subst q
    exact hd (hp.dvd_of_dvd_pow hx')
  have hqx : ¬q ∣ g^10 := fun h => hlt.not_ge (Nat.le_of_dvd hp.pos (divides_index hq hqu h hm))
  have hqg : ¬q ∣ g := fun h => hqx (dvd_pow h (by decide : 10≠0))
  have hqv : q ∣ V (g^10) p := by rw [hu];exact dvd_mul_of_dvd_right hqu _
  have hqd : (q:ℤ) ∣ 1-(T ℤ (p:ℤ)).eval (1-(g:ℤ)^10) := by rw [← eq];exact_mod_cast hqv
  have hord := prime_order V hv (j:=0) hx hp ho hq hlt (by simpa using hqv)
    (by simpa [first_value V hv hx] using hqx)
  have hs := signed_order ho hq (by have := hp.two_le;omega) hqg (by simpa using hord.1) hqd
  have h := hval q hq hlt hqx hqv
  rw [hu,drop_factor hqx] at h
  obtain ⟨a,ha⟩ := H q hq hlt hqg hs hqd
  exact ⟨a,by omega⟩

end Base

lemma fifth_test {u t q : ℕ} (hu : u=t^5) (hq : q.Prime) (hc : q%5=1) :
    (u%q)^(q/5+1)%q=u%q := by
  rw [← Nat.pow_mod]
  haveI : Fact (q.Prime) := ⟨hq⟩
  change u^(q/5+1) ≡ u [MOD q]
  rw [← ZMod.natCast_eq_natCast_iff,hu,Nat.cast_pow,Nat.cast_pow,← pow_mul,
    show 5*(q/5+1)=q+4 by omega,pow_add,ZMod.pow_card]
  ring

lemma fifth_recurrence {g p t i : ℕ} (hg : 3≤g) (hi : p=2*i+1)
    (h : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10) :
    let z := 2*g^10-2
    ((fun y : ℕ × ℕ => (y.2, z*y.2-y.1))^[i] (1,z-1)).1=t^5 := by
  obtain ⟨F,hf,hF⟩ := fifth_value hg hi h
  let x := g^10
  have hx : 3≤x := (show 3≤3^10 by decide).trans (Nat.pow_le_pow_left hg 10)
  let z := 2*x-2
  have hz : z+2=2*x := by omega
  have hin : F 1=z-1 := by
    have h₁ := (half_polys hx F hf).1
    omega
  have hrec (j : ℕ) : F (j+2) + F j = z * F (j+1) := by
    have ha := half_step hx F hf j
    have hb := half_step hx F hf (j+1)
    have hc := hf (j+1)
    rw [Nat.cast_add,Nat.cast_one] at hb hc
    have hd : (F (j+2):ℤ)+ F j + 2 * F (j+1) = 2 * ((x:ℤ) * F (j+1)) := by
      linear_combination ha+hb-2*hc
    have he : F (j+2)+F j+2*F (j+1) = (z+2)*F (j+1) := by
      rw [hz,mul_assoc];exact_mod_cast hd
    rw [add_mul] at he
    omega
  have hr (j : ℕ) : (fun y : ℕ × ℕ => (y.2, z*y.2-y.1))^[j] (1,z-1) =
      (F j,F (j+1)) := by
    induction j with
    | zero => simp [half_zero hx F hf,hin]
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih]
      exact Prod.ext rfl (Nat.sub_eq_of_eq_add (hrec j).symm)
  change ((fun y : ℕ × ℕ => (y.2, z*y.2-y.1))^[i] (1,z-1)).1=t^5
  rw [hr]; exact hF

lemma sieve_finite {g p t i b : ℕ} (hg : 3≤g) (hi : p=2*i+1)
    (h : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10)
    (hb : g<b)
    (checks : ∀ a : Fin b, 3≤a.val →
      let z := 2*a.val^10-2
      let u := ((fun y : ℕ × ℕ => (y.2, z*y.2-y.1))^[i] (1,z-1)).1
      (List.all [11,31,41,61,71,101,131,151,181,191,211,241,251,271,281]
        (fun q => (u%q)^(q/5+1)%q == u%q)) = false) : False := by
  have primes : ∀ q : ℕ, q ∈ [11,31,41,61,71,101,131,151,181,191,211,241,251,271,281] →
      q.Prime ∧ q%5=1 := by decide +kernel
  have check := checks ⟨g,hb⟩ hg
  have he := fifth_recurrence hg hi h
  let z := 2*g^10-2
  let u := ((fun y : ℕ × ℕ => (y.2, z*y.2-y.1))^[i] (1,z-1)).1
  suffices hpass : (List.all [11,31,41,61,71,101,131,151,181,191,211,241,251,271,281]
      (fun q => (u%q)^(q/5+1)%q == u%q)) = true from Bool.noConfusion (check.symm.trans hpass)
  apply List.all_eq_true.mpr
  intro q hq
  exact beq_iff_eq.mpr (fifth_test he (primes q hq).1 (primes q hq).2)

/-- The constant 240 is in bits. No term of the prime-index trace enters this
sufficient condition for all primes starting at 13. -/
lemma forced_small {g p t : ℕ} (hg : 3≤g) (hp : 13≤p) (ho : Odd p)
    (ht : g^(p-1)<t)
    (he : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10)
    (gap : ∀ a d : ℕ, 3^13≤a → 0<d →
      (∃ w : ℤ, (d:ℤ)*((a:ℤ)^10-2)=w^2) → a^6≤2^240*d^5) :
    g^(6*p-50)<2^240 := by
  have hgt : g^p<g*t := by
    apply lt_of_eq_of_lt _ (Nat.mul_lt_mul_of_pos_left ht (by omega : 0<g))
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤p)]
  have hs : 3^13 ≤ g*t := (Nat.pow_le_pow_left hg 13).trans
    ((Nat.pow_le_pow_right (by omega : 0<g) hp).trans hgt.le)
  have hx : 3≤g^10 := (show 3≤3^10 by decide).trans (Nat.pow_le_pow_left hg 10)
  obtain ⟨i,hi⟩ := ho
  have h := (odd_trace_identities ((g:ℤ)^10-1) i).2
  rw [← show (p:ℤ)=2*(i:ℤ)+1 by exact_mod_cast hi] at h
  let d := g^10-2
  have hd : (d:ℤ)=(g:ℤ)^10-2 := by
    dsimp [d]
    rw [Nat.cast_sub (by omega : 2≤g^10),Nat.cast_pow,Nat.cast_ofNat]
  have hgap := gap (g*t) d hs (by unfold d;omega)
    ⟨(T ℤ ((i:ℤ)+1)).eval ((g:ℤ)^10-1) - (T ℤ (i:ℤ)).eval ((g:ℤ)^10-1), by
      rw [hd,← he,← h];ring⟩
  have ha : g^(6*p)<2^240*g^50 := calc
    _ = (g^p)^6 := by rw [← pow_mul,Nat.mul_comm p 6]
    _ < (g*t)^6 := Nat.pow_lt_pow_left hgt (by decide)
    _ ≤ 2^240*d^5 := hgap
    _ ≤ 2^240*(g^10)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 5)
    _ = 2^240*g^50 := by rw [← pow_mul]
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (g^50))
  rw [← pow_add,Nat.sub_add_cancel (by omega : 50≤6*p)]
  exact ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma last_box {g p t : ℕ} (hg : 3≤g) (hp : 13≤p) (hpr : p.Prime)
    (hsmall : g^(6*p-50)<2^240)
    (he : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10) : False := by
  have cut (r b : ℕ) (hr : r≤6*p-50) (hb : 2^240≤b^r) : g<b := by
    by_contra! h
    exact (not_le_of_gt hsmall) (hb.trans ((Nat.pow_le_pow_left h r).trans
      (Nat.pow_le_pow_right (by omega : 0<g) hr)))
  have hlim : p<34 := by
    by_contra! h
    exact (not_lt_of_ge hg) (cut 154 3 (by omega) (by decide))
  have h₂ := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
  have h₃ : ¬3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hpr).mp h
    omega
  have h₅ : ¬5 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hpr).mp h
    omega
  have box : ∀ j : Fin 34, 13≤j.val → j.val.Prime →
      j.val=13 ∨ j.val=17 ∨ j.val=19 ∨ j.val=23 ∨ j.val=29 ∨ j.val=31 := by decide +kernel
  rcases box ⟨p,hlim⟩ hp hpr with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact sieve_finite hg (by decide : 13=2*6+1) he
      (cut 28 400 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 17=2*8+1) he
      (cut 52 26 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 19=2*9+1) he
      (cut 64 14 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 23=2*11+1) he
      (cut 88 7 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 29=2*14+1) he
      (cut 124 4 (by decide) (by decide)) (by decide +kernel)
  exact sieve_finite hg (by decide : 31=2*15+1) he
    (cut 136 4 (by decide) (by decide)) (by decide +kernel)

theorem from_shifted_bound
    (gap : ∀ a d : ℕ, 3^13≤a → 0<d →
      (∃ w : ℤ, (d:ℤ)*((a:ℤ)^10-2)=w^2) → a^6≤2^240*d^5)
    {g p t : ℕ} (hg : 3≤g) (hp : 13≤p) (hpr : p.Prime) (ht : g^(p-1)<t) :
    (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1≠((g*t:ℕ):ℤ)^10 :=
  fun he => last_box hg hp hpr
    (forced_small hg hp (hpr.odd_of_ne_two (by omega)) ht he gap) he

lemma log_of_nat (n : ℕ) :
    log (n:ℝ)=∑ q ∈ n.primeFactors, (n.factorization q:ℝ) * log q := by
  exact Real.log_nat_eq_sum_factorization n

/-- Primes with exponent one are paid for by the other factor of the square. -/
lemma multiple_weight {y d w : ℕ} (hy : 0<y) (hd : 0<d) (hw : d*y=w^2) :
    log (y:ℝ) ≤ log (d:ℝ) +
      ∑ q ∈ y.primeFactors,
        if 2≤y.factorization q then (y.factorization q:ℝ)*log q else 0 := by
  let S := y.primeFactors.filter fun q => y.factorization q=1
  have hpos (q : ℕ) (hq : q ∈ S) : 1≤d.factorization q := by
    have h₁ := (Finset.mem_filter.mp hq).2
    have hf := congrArg (fun n : ℕ => n.factorization q) hw
    rw [Nat.factorization_mul hd.ne' hy.ne',Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hf
    omega
  have hsd : S⊆d.primeFactors := by
    intro q hq
    exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (hpos q hq))
  have hs : ∑ q ∈ S, log (q:ℝ) ≤ log (d:ℝ) := by
    rw [log_of_nat d]
    calc
      _ ≤ ∑ q ∈ S, (d.factorization q:ℝ)*log q := by
        refine Finset.sum_le_sum fun q hq => le_mul_of_one_le_left (log_natCast_nonneg _) ?_
        exact_mod_cast hpos q hq
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsd fun q _ _ =>
        mul_nonneg (by positivity) (log_natCast_nonneg q)
  apply le_trans _ (add_le_add hs le_rfl)
  rw [log_of_nat y,show S=y.primeFactors.filter (fun q => y.factorization q=1) from rfl,
    Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  by_cases hq₂ : 2≤y.factorization q
  · simp [hq₂,show y.factorization q≠1 by omega]
  have hn : y.factorization q≠0 := Finsupp.mem_support_iff.mp hq
  simp [show y.factorization q=1 by omega]

lemma tame_tenth (a : ℕ) :
    (∑ q ∈ (a^10).primeFactors,
      max (1-((a^10).factorization q:ℝ)/12) 0 * log q) ≤ log ((a^10:ℕ):ℝ)/60 := by
  rw [log_of_nat (a^10),Finset.sum_div]
  apply Finset.sum_le_sum
  intro q hq
  have hn : (a^10).factorization q≠0 := Finsupp.mem_support_iff.mp hq
  have hl : 10≤(a^10).factorization q := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hn ⊢
    omega
  have hl' : (10:ℝ)≤(a^10).factorization q := by exact_mod_cast hl
  rw [← div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
  exact max_le (by linarith) (by positivity)

/-- Sufficient numerical inequality, after the local terms of a degree 12
cover are grouped over the rational primes. This is an explicit premise. -/
lemma spectral_transfer (height : ∀ x : ℕ, 3^130≤x → ¬3 ∣ x-2 → ¬4 ∣ x-2 →
    (40/191:ℝ)*(∑ q ∈ (x-2).primeFactors,
      if 2≤(x-2).factorization q then ((x-2).factorization q:ℝ)*log q else 0)
    ≤ log (x:ℝ)/6 +
      (∑ q ∈ x.primeFactors, max (1-(x.factorization q:ℝ)/12) 0 * log q) + 67/10) :
    ∀ a d : ℕ, 3^13≤a → 0<d →
      (∃ w : ℤ, (d:ℤ)*((a:ℤ)^10-2)=w^2) → a^6≤2^240*d^5 := by
  intro a d ha hd h
  obtain ⟨w,hw⟩ := h
  have hx : 3^130≤a^10 := by
    have HH := Nat.pow_le_pow_left ha 10
    rw [← pow_mul] at HH
    exact HH
  have hy : 0<a^10-2 := by omega
  have h₃ : a^10%3≠2 := by
    rw [Nat.pow_mod]
    exact (by decide : ∀ u : Fin 3, u.val^10%3≠2) ⟨a%3,by omega⟩
  have h₄ : a^10%4≠2 := by
    rw [Nat.pow_mod]
    exact (by decide : ∀ u : Fin 4, u.val^10%4≠2) ⟨a%4,by omega⟩
  have hu : d*(a^10-2)=w.natAbs^2 := by
    have hu' : ((d*(a^10-2):ℕ):ℤ)=w^2 := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : 2≤a^10),Nat.cast_pow,Nat.cast_ofNat]
      exact hw
    simpa only [Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs hu'
  have hh := height (a^10) hx (by omega) (by omega)
  have hc := multiple_weight hy hd hu
  have ht := tame_tenth a
  have hl : log ((a^10:ℕ):ℝ) ≤ log 2 + log ((a^10-2:ℕ):ℝ) := by
    rw [← log_mul (by norm_num) (by positivity)]
    apply log_le_log (by positivity)
    exact_mod_cast (show a^10≤2*(a^10-2) by omega)
  have hp : 0<a := by omega
  have hlog : log ((a^10:ℕ):ℝ) = 10*log (a:ℝ) := by
    rw [Nat.cast_pow,log_pow];norm_num
  have hi : 6 * log (a:ℝ) ≤ 240 * log 2 + 5 * log (d:ℝ) := by
    linarith only [log_two_gt_d9,log_natCast_nonneg a,hlog,hl,ht,hc,hh]
  have hj : log ((a^6:ℕ):ℝ) ≤ log ((2^240*d^5:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    norm_num
    exact hi
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hj

lemma witness_from_exclusion (H : ∀ g p t : ℕ, 3≤g → p.Prime → Odd p → 13≤p → p≠17 →
    ¬p ∣ g → g^(p-1)<t →
    (∀ q : ℕ, q.Prime → q ∣ t →
      p < q ∧ ¬q ∣ g ∧ (p ∣ q-1 ∨ p ∣ q+1) ∧ 2*p ≤ q+1) →
    (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1≠((g*t:ℕ):ℤ)^10) : H4 := by
  intro g p hg hp hl hne hd _ _
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨V,hv⟩ := realize
  by_contra hn
  have h := (local_test V hv hg hp ho hd).mpr (by
    intro q hq hlt hqg hsign hqd
    exact of_not_not fun h => hn ⟨q,hq,hlt,hqg,hsign,hqd,h⟩)
  obtain ⟨t,ht⟩ := h
  have h₀ : 2≤g := by omega
  have h₁ : 3≤10 := by decide
  have hx := large_seed h₀ h₁
  have hr (q : ℕ) (hq : q.Prime) (hle : q≤p) : ¬q ∣ t := by
    intro hqt
    obtain ⟨u,hu,hm⟩ := quotient_value V hv hx ho
    have hu' : u=t^10 :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0<g^10) (by rw [← hu,ht,mul_pow])
    have hqu : q ∣ u := by rw [hu'];exact dvd_pow hqt (by decide : 10≠0)
    obtain ⟨heq,hd'⟩ := prime_multiplier V hv hx hp ho hu hm hq hle hqu
    subst q
    exact hd (hp.dvd_of_dvd_pow hd')
  apply H g p t hg hp ho hl hne hd
    (base_size V hv h₀ h₁ hp.one_lt ht) (first_factors V hv h₀ h₁ hp ho ht hr)
  have he := hv (g^10) p hx
  rw [ht,Nat.cast_pow g] at he
  exact_mod_cast he.symm

/-- Any proof of the assigned statement must give the indicated prime. -/
theorem necessary (H : OMA.R_arxiv_1801_04770_R2_H1_R2.H1) : H4 := by
  apply witness_from_exclusion
  intro g p t hg hp ho _ _ hd ht hf
  exact H g 10 p t hg (Or.inr (Or.inl rfl)) hp ho hd ht hf

/-- A sufficient bound containing neither Chebyshev polynomials nor indices. -/
theorem from_square_class (gap : ∀ a d : ℕ, 3^13≤a → 0<d →
    (∃ w : ℤ, (d:ℤ)*((a:ℤ)^10-2)=w^2) → a^6≤2^240*d^5) : H4 := by
  apply witness_from_exclusion
  intro g p t hg hp _ hl _ _ ht _
  exact from_shifted_bound gap hg hl hp ht

lemma small_cases (h₂ : H2) {g p t : ℕ} (hg : 3≤g) (hp : p.Prime) (ho : Odd p)
    (hd : ¬p ∣ g)
    (he : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10) : 7≤p := by
  have hx := large_seed (by omega : 2≤g) (by decide : 3≤10)
  by_contra! h
  have hp' : p=3 ∨ p=5 := by
    have := hp.two_le
    have := Nat.odd_iff.mp ho
    omega
  rcases hp' with rfl|rfl
  · obtain ⟨F,hf,hF⟩ := fifth_value hg (by decide : 3=2*1+1) he
    have hh := (half_polys hx F hf).1
    rw [hF] at hh
    push_cast at hh
    apply (h₂ g t hg).1
    exact_mod_cast (show 2*(g:ℤ)^10=(t:ℤ)^5+3 by omega)
  obtain ⟨F,hf,hF⟩ := fifth_value hg (by decide : 5=2*2+1) he
  have hh := (half_polys hx F hf).2.1
  rw [hF] at hh
  push_cast at hh
  apply (h₂ g t hg).2.1 hd
  exact_mod_cast (show 4*(g:ℤ)^20+5=10*(g:ℤ)^10+(t:ℤ)^5 by linear_combination -hh)

lemma regular_cases (h₃ : H3) {g p t : ℕ} (hg : 3≤g) (ho : Odd p) (hl : 7≤p)
    (he : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10) : p%5≠1 := by
  intro h
  have := Nat.odd_iff.mp ho
  have hx := Nat.pow_le_pow_left hg 10
  apply h₃ (g^10) t (p/10) hx (by omega)
  rw [show 10*(p/10)+1=p by omega,Nat.cast_pow,he,Nat.cast_mul,mul_pow]

lemma quartic_trace {a b p : ℕ} (ha : 2<a) (hb : 2<b) (ho : Odd p)
    (h : (T ℤ (p:ℤ)).eval ((a:ℤ)^4-1)+1=(b:ℤ)^4) :
    ∃ w : ℕ, (a^4-2)*(b^4-2)=w^2 := by
  obtain ⟨i,hi⟩ := ho
  have hi' : (p:ℤ)=2*(i:ℤ)+1 := by exact_mod_cast hi
  have hv := (odd_trace_identities ((a:ℤ)^4-1) i).2
  rw [← hi',show (T ℤ (p:ℤ)).eval ((a:ℤ)^4-1)-1=(b:ℤ)^4-2 by omega,
      show (a:ℤ)^4-1-1=(a:ℤ)^4-2 by ring] at hv
  let w := (T ℤ ((i:ℤ)+1)).eval ((a:ℤ)^4-1)-(T ℤ (i:ℤ)).eval ((a:ℤ)^4-1)
  have hh : ((a:ℤ)^4-2)*((b:ℤ)^4-2)=((w.natAbs:ℕ):ℤ)^2 := by
    rw [Int.natCast_natAbs,sq_abs]
    exact hv
  have ha' := Nat.pow_le_pow_left (show 3≤a from ha) 4
  have hb' := Nat.pow_le_pow_left (show 3≤b from hb) 4
  refine ⟨w.natAbs,?_⟩
  rw [← Nat.cast_inj (R:=ℤ),Nat.cast_mul,Nat.cast_sub (by omega : 2≤a^4),
    Nat.cast_sub (by omega : 2≤b^4)]
  push_cast
  simpa only [Int.natCast_natAbs] using hh

lemma fourth_power (h₁ : H1) {g e p t k : ℕ}
    (hg : 3≤g) (ho : Odd p) (ht : 1<t) (hk : 0<k) (he : e=k*4)
    (hv : (T ℤ (p:ℤ)).eval ((g:ℤ)^e-1)+1=((g*t:ℕ):ℤ)^e) : False := by
  have hga : 2<g^k := lt_of_lt_of_le (by omega : 2<g) (Nat.le_self_pow hk.ne' g)
  have hgt : g<g*t := by simpa using Nat.mul_lt_mul_of_pos_left ht (by omega : 0<g)
  have hgg := Nat.pow_lt_pow_left hgt hk.ne'
  have hh : (T ℤ (p:ℤ)).eval (((g^k:ℕ):ℤ)^4-1)+1=(((g*t)^k:ℕ):ℤ)^4 := by
    rw [Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul,← he]
    exact hv
  obtain ⟨w,hw⟩ := quartic_trace hga (hga.trans hgg) ho hh
  exact hgg.ne (h₁ _ _ w hga.le (hga.trans hgg).le hw)

lemma high_cases (h₂ : H2) {g p t : ℕ} (hg : 3≤g) (hp : p.Prime)
    (ho : Odd p) (hd : ¬p ∣ g) (ht : g^(p-1)<t) (hf : ¬p ∣ t)
    (hl : 7≤p) (hr : p%5≠1)
    (he : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10) :
    13≤p ∧ p≠17 := by
  have h₃ : ¬3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  have hoo := Nat.odd_iff.mp ho
  constructor
  · by_contra! h
    have heq : p=7 :=
      (by decide +kernel : ∀ i : Fin 13, 7 ≤ i.val → i.val.Prime → i.val%5≠1 → i.val=7)
        ⟨p,h⟩ hl hp hr
    subst p
    have h₀ : (g:ℤ)^10%25=0 ∨ (g:ℤ)^10%25=1 := by
      rcases tenth_mod g with h'|h'|h'
      · exact .inl h'
      · exact .inr h'
      have := near_minus hp ho hl hr h' he
      omega
    apply (h₂ g t hg).2.2.1 hd h₀
    obtain ⟨F,hF,hF'⟩ := fifth_value hg (by decide : 7=2*3+1) he
    have hx := large_seed (by omega : 2≤g) (by decide : 3≤10)
    have hh := (half_polys hx F hF).2.2
    rw [hF'] at hh
    push_cast at hh
    linear_combination hh
  intro h
  subst p
  have h₀ : (25:ℤ) ∣ (g:ℤ)^10-1 := by
    rcases tenth_mod g with h'|h'|h'
    · have hd' : (5:ℤ) ∣ (g:ℤ)^10 := by omega
      have hv : 5 ∣ g^10 := by exact_mod_cast hd'
      have := five_seed hg hp ho hl hr (Nat.prime_five.dvd_of_dvd_pow hv) he
      omega
    · omega
    have := near_minus hp ho hl hr h' he
    omega
  apply (h₂ g t hg).2.2.2 ht hf h₀
  exact case17 hg (t:=t) (by simpa only [Nat.cast_ofNat] using he)

lemma screened (h₂ : H2) (h₃ : H3) (h₄ : H4) {g p t : ℕ} (hg : 3≤g)
    (hp : p.Prime) (ho : Odd p) (hd : ¬p ∣ g) (ht : g^(p-1)<t) (hf : ¬p ∣ t)
    (he : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10) : False := by
  have hl := small_cases h₂ hg hp ho hd he
  have hr := regular_cases h₃ hg ho hl he
  obtain ⟨hl₁,hs₁⟩ := high_cases h₂ hg hp ho hd ht hf hl hr he
  have hh := h₄ g p hg hp hl₁ hs₁ hd hr
  have hm : g%5=1 ∨ g%5=4 ∨ (5 ∣ g ∧ (p%25=7 ∨ p%25=18 ∨ p%25=24)) ∨
      ((g%5=2 ∨ g%5=3) ∧ p%30=29) := by
    rcases seed_mod g with h|h|h|h
    · exact Or.inr (Or.inr (Or.inl ⟨h,five_seed hg hp ho hl hr h he⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    have h' := near_minus hp ho hl hr h he
    by_cases h₅ : 5 ∣ g
    · exact Or.inr (Or.inr (Or.inl ⟨h₅,five_seed hg hp ho hl hr h₅ he⟩))
    omega
  obtain ⟨q,hq,hlt,hqg,hs,hqd,hfail⟩ := hh hm
  obtain ⟨V,hv⟩ := realize
  have hv' : V (g^10) p=(g*t)^10 := by
    have h := hv (g^10) p (large_seed (by omega) (by decide))
    rw [Nat.cast_pow g,he] at h
    exact_mod_cast h
  exact hfail ((local_test V hv hg hp ho hd).mp ⟨t,hv'⟩ q hq hlt hqg hs hqd)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1801_04770_R2_H1_R2.H1 := by
  intro h₁ h₂ h₃ h₄ g e p t hg he hp ho hd ht hf hv
  have ht' : 1<t := lt_of_le_of_lt (Nat.one_le_pow (p-1) g (by omega)) ht
  rcases he with rfl|rfl|rfl
  · exact fourth_power h₁ hg ho ht' (by decide : 0<2) rfl hv
  · have hf₁ : ¬p ∣ t := fun h => (lt_irrefl p) (hf p hp h).1
    exact screened h₂ h₃ h₄ hg hp ho hd ht hf₁ hv
  exact fourth_power h₁ hg ho ht' (by decide : 0<3) rfl hv

end OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1
