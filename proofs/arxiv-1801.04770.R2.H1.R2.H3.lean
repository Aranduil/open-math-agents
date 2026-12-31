import OMAReductions.R_arxiv_1801_04770_R2_H1_R2
import Mathlib

/-!
# The base two branch via two quartics and a binary quintic

An odd index contributing a power gives a solution to a generalized
Pell equation. Together with the unit solution, two different indices
would give three solutions. This treats exponents 8 and 12 subject to a
classical quartic bound. In exponent 10, a short vector in a quadratic
order gives an explicit binary quintic of right-hand side one.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f62666c86b860088eee602054349baf4c5c55af1/reductions/arxiv-1801.04770.R2.H1.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/reductions/arxiv-1801.04770.R2.lean (odd_trace_identities by @yuka30240)

namespace OMA.R_arxiv_1801_04770_R2_H1_R2_H3_R1

open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2 OMA.R_arxiv_1801_04770_R2_H1_R2

/-- Two instances of Akhtari, arXiv:0903.1742. The solution (1,1)
already accounts for one of the at most two positive solutions. -/
def H1 : Prop :=
  ∀ a x y u v : ℤ, (a = 128 ∨ a = 2048) → 1 < x → 1 < y →
    a*x^4 - (a-1)*u^2 = 1 → a*y^4 - (a-1)*v^2 = 1 → x = y

/-- A single Thue equation in two integers. -/
def H2 : Prop :=
  ∀ x y : ℤ, x^5 - 1275*x^4*y - 3830*x^3*y^2 + 322570*x^2*y^3 +
    406405*x*y^4 - 4047615*y^5 = 1 → y = 0

section ShortVector
open QuadraticAlgebra

lemma small_vector (t : ℕ) (ht : 1 ≤ t) (a b : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧
      -(3*(t:ℤ)) ≤ u ∧ u ≤ 3*t ∧ -(t:ℤ) ≤ 3*v ∧ 3*v ≤ t ∧
      (t:ℤ)^2 ∣ v*a-b*u := by
  let : NeZero (t^2) := ⟨pow_ne_zero _ (by omega)⟩
  let L := fun w : Fin (3*t+1) × Fin (t/3+1) =>
    (((w.2.val:ℤ)*a-b*(w.1.val:ℤ) : ℤ) : ZMod (t^2))
  have hc : Fintype.card (ZMod (t^2)) <
      Fintype.card (Fin (3*t+1) × Fin (t/3+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    nlinarith [show t < 3*(t/3+1) by omega]
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt L hc
  refine ⟨(x.1.val:ℤ)-y.1.val,(x.2.val:ℤ)-y.2.val,?_,by omega,by omega,by omega,by omega,?_⟩
  · by_contra! h
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have hv := sub_eq_zero.mpr he
    dsimp only [L] at hv
    rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
    push_cast at hv
    convert hv using 1
    ring

lemma norm_range (t : ℕ) (u v : ℤ) (hne : u ≠ 0 ∨ v ≠ 0)
    (hu : -(3*(t:ℤ)) ≤ u) (hu' : u ≤ 3*t)
    (hv : -(t:ℤ) ≤ 3*v) (hv' : 3*v ≤ t) :
    let w : QuadraticAlgebra ℤ (-128) 1 := ⟨u,v⟩
    0 < w.norm ∧ 9*w.norm ≤ 218*(t:ℤ)^2 := by
  dsimp only [norm_def]
  constructor
  · have h : 0 < u^2+v^2 := by
      rcases hne with h|h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
    nlinarith [sq_nonneg (u+v),sq_nonneg v]
  · have ha := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu')
    have hb := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hv')
    have hab : u*v ≤ (t:ℤ)^2 := by
      have h₀ := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv')
      have h₁ := mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv)
      nlinarith only [h₀,h₁]
    nlinarith only [ha,hb,hab]

end ShortVector


section Denominators
open QuadraticAlgebra

set_option maxHeartbeats 900000 in
lemma trace_five (η : QuadraticAlgebra ℤ (-128) 1) :
    let s := 2*η.re+η.im
    s^5 = 2*(η^5).re+(η^5).im + 5*η.norm*s*(s^2-η.norm) := by
  simp only [norm_def,pow_succ,pow_zero,re_one,im_one,re_mul,im_mul]
  ring

/-- A rational prime not dividing 511 has reduced residue algebra. -/
lemma prime_root (η : QuadraticAlgebra ℤ (-128) 1) {k : ℤ}
    (hp : Prime k) (hs : ¬ k ∣ 511)
    (he : (k:QuadraticAlgebra ℤ (-128) 1) ∣ η^5) :
    ∃ v : QuadraticAlgebra ℤ (-128) 1, η = v*(k:QuadraticAlgebra ℤ (-128) 1) := by
  obtain ⟨d,hd⟩ := he
  have hn := congrArg QuadraticAlgebra.norm hd
  rw [map_pow,map_mul,norm_intCast] at hn
  have hk' : k ∣ η.norm := by
    apply hp.dvd_of_dvd_pow (n := 5)
    rw [hn]
    exact dvd_mul_of_dvd_left (dvd_pow_self k (by decide : (2:ℕ) ≠ 0)) _
  let s := 2*η.re+η.im
  have ht : k ∣ s := by
    apply hp.dvd_of_dvd_pow (n := 5)
    have h5 := trace_five η
    change s^5 = _ at h5
    rw [h5,hd]
    simp only [re_mul,im_mul,re_intCast,im_intCast,mul_zero,zero_mul,add_zero]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_mul_right k _) _)
      (dvd_mul_right k _)) (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hk' _) _) _)
  have hD : k ∣ 511 * η.im^2 := by
    rw [show 511*η.im^2 = 4*η.norm-s^2 by dsimp only [s,norm_def]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hk' 4) (dvd_pow ht (by decide : (2:ℕ) ≠ 0))
  have hi := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hD).resolve_left hs)
  have hr : k ∣ η.re := by
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [show η.re^2 = η.norm - (η.re+128*η.im)*η.im by rw [norm_def];ring]
    exact dvd_sub hk' (dvd_mul_of_dvd_right hi _)
  obtain ⟨r,hr⟩ := hr
  obtain ⟨i,hi⟩ := hi
  refine ⟨⟨r,i⟩,?_⟩
  ext <;> simp [hr,hi] <;> ring

lemma divide_prime (η d : QuadraticAlgebra ℤ (-128) 1) {k : ℤ}
    (hp : Prime k) (hs : ¬ k ∣ 511)
    (he : η^5 = d * (k:QuadraticAlgebra ℤ (-128) 1)^5) :
    ∃ v : QuadraticAlgebra ℤ (-128) 1, v^5 = d := by
  have hd : (k:QuadraticAlgebra ℤ (-128) 1) ∣ η^5 := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : (5:ℕ) ≠ 0)) _
  obtain ⟨v,hv⟩ := prime_root η hp hs hd
  rw [hv,mul_pow,← Int.cast_pow] at he
  refine ⟨v,?_⟩
  have hnz := pow_ne_zero 5 hp.ne_zero
  ext
  · apply mul_right_cancel₀ hnz
    simpa only [re_mul,re_intCast,im_intCast,Int.cast_id,mul_zero,add_zero] using congrArg QuadraticAlgebra.re he
  · apply mul_right_cancel₀ hnz
    simpa only [im_mul,re_intCast,im_intCast,Int.cast_id,mul_zero,add_zero,zero_add] using congrArg QuadraticAlgebra.im he

/-- Content two actually forces content 32 because the original norm is odd. -/
lemma parity_lift (α η d : QuadraticAlgebra ℤ (-128) 1)
    (ho : Odd α.norm) (hd : η^5 = α*d)
    (hr : (2:ℤ) ∣ d.re) (hi : (2:ℤ) ∣ d.im) : (32:ℤ) ∣ d.im := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨i,hi⟩ := hi
  have he : ((2:ℤ):QuadraticAlgebra ℤ (-128) 1) ∣ η^5 := by
    rw [hd]
    apply dvd_mul_of_dvd_right
    refine ⟨⟨r,i⟩,?_⟩
    ext <;> simp [hr,hi]
  have hp : Prime (2:ℤ) := by norm_num
  obtain ⟨v,hv⟩ := prime_root η hp (by decide) he
  have heq : algebraMap ℤ (QuadraticAlgebra ℤ (-128) 1) α.norm*d =
      ((32:ℤ):QuadraticAlgebra ℤ (-128) 1) * (star α * v^5) := by
    rw [algebraMap_norm_eq_mul_star,mul_comm α (star α),mul_assoc,← hd,hv]
    push_cast
    ring
  have hdiv : (32:ℤ) ∣ α.norm*d.im := by
    refine ⟨(star α * v^5).im,?_⟩
    simpa using congrArg QuadraticAlgebra.im heq
  have hc : IsCoprime (2:ℤ) α.norm := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨-j,1,by rw [hj];ring⟩
  have hcp : IsCoprime ((2:ℤ)^5) α.norm := hc.pow_left
  norm_num at hcp
  exact hcp.dvd_of_dvd_mul_left hdiv


end Denominators

section Residual
open QuadraticAlgebra

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Multiplying the norm equation by four leaves one square to test
for each possible nonzero imaginary coordinate. -/
lemma residual_table :
    (List.range 25).all (fun c => (List.range 249).all (fun i =>
      let s := Nat.sqrt (4*c^5-511*(i+1)^2)
      decide (s^2 + 511*(i+1)^2 = 4*c^5 → 4 ∣ i+1 ∧ 4 ∣ s ∧ ¬32 ∣ i+1))) = true := by
  decide +kernel

lemma bounded_form {s b c : ℕ} (hc : c ≤ 24)
    (h : s^2+511*b^2 = 4*c^5) (hn : b ≠ 0) : 4 ∣ b ∧ 4 ∣ s ∧ ¬32 ∣ b := by
  have h₁ := Nat.pow_le_pow_left hc 5
  have hb : b < 250 := by
    by_contra! he
    have h₂ := Nat.pow_le_pow_left he 2
    omega
  obtain ⟨i,hi⟩ : ∃ i, b=i+1 := ⟨b-1,by omega⟩
  subst b
  have ht := residual_table
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  have hr := ht c (by omega) i (by omega)
  rw [show 4*c^5-511*(i+1)^2 = s^2 by omega,Nat.sqrt_eq'] at hr
  exact hr h

lemma rational_small (d : QuadraticAlgebra ℤ (-128) 1) (c : ℤ)
    (hc : 0 < c) (hsmall : c ≤ 24) (h : d.norm = c^5)
    (hlift : (2:ℤ) ∣ d.re → (2:ℤ) ∣ d.im → (32:ℤ) ∣ d.im) :
    d.im = 0 := by
  have h' : (2*d.re+d.im)^2 + 511*d.im^2 = 4*c^5 := by
    rw [← h,norm_def]
    ring
  have h'' : (2*d.re+d.im).natAbs^2+511*d.im.natAbs^2 = 4*c.toNat^5 := by
    zify
    rw [Int.toNat_of_nonneg hc.le,sq_abs,sq_abs]
    exact h'
  by_contra hne
  obtain ⟨hb,hs,hn⟩ := bounded_form (by omega : c.toNat ≤ 24) h'' (by omega)
  have hb' : (4:ℤ) ∣ d.im := Int.dvd_natAbs.mp (by exact_mod_cast hb)
  have hs' : (4:ℤ) ∣ 2*d.re+d.im := Int.dvd_natAbs.mp (by exact_mod_cast hs)
  have hh := hlift (by omega) (by omega)
  exact hn (by exact_mod_cast (Int.dvd_natAbs.mpr hh))

/-- Small rational residuals are already fifth powers of integers. -/
lemma rational_fifth {z c : ℤ} (hc : 0 < c) (hsmall : c ≤ 24) (hz : z^2 = c^5) :
    ∃ w : ℤ, (w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4) ∧ (z = w^5 ∨ z = -w^5) := by
  have hs : IsSquare c := by
    have hd : (c^2)^2 ∣ z^2 := ⟨c,by rw [hz];ring⟩
    obtain ⟨w,hw⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp hd
    refine ⟨w,?_⟩
    apply mul_left_cancel₀ (show c^4 ≠ 0 by positivity)
    rw [hw] at hz
    linear_combination -hz
  obtain ⟨w,hw⟩ := hs
  let v := |w|
  have hv : v^2 = c := by rw [show v = |w| from rfl,sq_abs,sq,hw]
  have hv0 : 0 ≤ v := abs_nonneg _
  have hl : v < 5 := by nlinarith
  have hu : v ≠ 0 := by rintro h; rw [h] at hv; norm_num at hv; omega
  refine ⟨v,by omega,?_⟩
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [hz,← hv,← pow_mul,← pow_mul]

end Residual


section Descent
open QuadraticAlgebra

/-- The linear condition is Tr(ωα)=1, for ω²=ω−128. -/
lemma conjugate_coprime (α : QuadraticAlgebra ℤ (-128) 1)
    (h : α.re-255*α.im = 1) : IsCoprime α (star α) := by
  refine ⟨⟨0,1⟩,⟨1,-1⟩,?_⟩
  ext <;> simp <;> linarith

lemma short_multiple {t : ℕ} (ht : 1 ≤ t)
    (α : QuadraticAlgebra ℤ (-128) 1) (h : α.re-255*α.im = 1)
    (hn : α.norm = (t:ℤ)^10) :
    ∃ η : QuadraticAlgebra ℤ (-128) 1,
      0 < η.norm ∧ 9*η.norm ≤ 218*(t:ℤ)^2 ∧ α ∣ η^5 := by
  obtain ⟨u,v,hnz,hu,hu',hv,hv',k,hk⟩ := small_vector t ht α.re α.im
  let η : QuadraticAlgebra ℤ (-128) 1 := ⟨u,v⟩
  have hη := norm_range t u v hnz hu hu' hv hv'
  refine ⟨η,hη.1,hη.2,?_⟩
  have hc : (η * star α).re = (t:ℤ)^2 *
      ((u-255*v)*(t:ℤ)^8+(255*α.re+383*α.im)*k) := by
    rw [norm_def] at hn
    simp only [η,re_mul,re_star,im_star]
    linear_combination
      -(u*(α.re+α.im)+128*α.im*v) * h + (u-255*v)*hn +
        (255*α.re+383*α.im)*hk
  have hd : (η * star α).im = (t:ℤ)^2*k := by
    simp only [η,im_mul,re_star,im_star]
    linarith only [hk]
  let β : QuadraticAlgebra ℤ (-128) 1 :=
    ⟨(u-255*v)*(t:ℤ)^8+(255*α.re+383*α.im)*k,k⟩
  have hβ : η * star α = (algebraMap ℤ _ ((t:ℤ)^2))*β := by
    ext
    · simpa only [β,re_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using hc
    · simpa only [β,im_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using hd
  apply (show IsCoprime α ((star α)^5) from
    (conjugate_coprime α h).pow_right).dvd_of_dvd_mul_right
  rw [← mul_pow,hβ,mul_pow,← map_pow,← pow_mul]
  change α ∣ algebraMap ℤ _ ((t:ℤ)^10)*β^5
  rw [← hn,algebraMap_norm_eq_mul_star,mul_assoc]
  exact dvd_mul_right _ _

lemma small_power {t : ℕ} (ht : 1 ≤ t) (ho : Odd t)
    (α : QuadraticAlgebra ℤ (-128) 1) (h : α.re-255*α.im = 1)
    (hn : α.norm = (t:ℤ)^10) :
    ∃ (η : QuadraticAlgebra ℤ (-128) 1) (w : ℤ),
      (w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4) ∧ η^5 = α * (w:QuadraticAlgebra ℤ (-128) 1)^5 := by
  obtain ⟨η,hpos,hb,d,hd⟩ := short_multiple ht α h hn
  have hh := congrArg QuadraticAlgebra.norm hd
  rw [map_pow,map_mul,hn,show 10 = (2:ℕ)*5 by decide,pow_mul] at hh
  obtain ⟨c,hc⟩ :=
    (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (5:ℕ) ≠ 0)).mp
      (show ((t:ℤ)^2)^5 ∣ η.norm^5 from ⟨d.norm,hh⟩)
  have ht' : 0 < (t:ℤ)^2 := by positivity
  rw [hc] at hpos hb hh
  have hc₀ := pos_of_mul_pos_right hpos ht'.le
  have hle : c ≤ 24 := by
    have hs : 9*c ≤ 218 := by
      apply le_of_mul_le_mul_left _ ht'
      linarith only [hb]
    omega
  rw [mul_pow] at hh
  have hnorm : d.norm = c^5 :=
    (mul_left_cancel₀ (pow_ne_zero _ ht'.ne') hh).symm
  have htodd : Odd (t:ℤ) := by exact_mod_cast ho
  have hodd : Odd α.norm := by rw [hn]; exact htodd.pow
  have hzero := rational_small d c hc₀ hle hnorm (parity_lift α η d hodd hd)
  have hr : d = (d.re : QuadraticAlgebra ℤ (-128) 1) := by ext <;> simp [hzero]
  have hsq : d.re^2 = c^5 := by
    rw [← hnorm,hr,norm_intCast] <;> simp
  obtain ⟨w,hw,hww⟩ := rational_fifth hc₀ hle hsq
  rcases hww with he|he
  · refine ⟨η,w,hw,?_⟩
    calc
      η^5 = α*d := hd
      _ = α*(d.re : QuadraticAlgebra ℤ (-128) 1) := congrArg (α * ·) hr
      _ = _ := by rw [he,Int.cast_pow]
  · refine ⟨-η,w,hw,?_⟩
    rw [show (-η)^5 = -(η^5) by ring,hd]
    have hd' : d = (-((w:QuadraticAlgebra ℤ (-128) 1)^5)) := by
      exact hr.trans (by rw [he,Int.cast_neg,Int.cast_pow])
    rw [hd',mul_neg,neg_neg]

end Descent


section Extraction
open QuadraticAlgebra

theorem principal (t : ℕ) (ht : 1 ≤ t) (ho : Odd t)
    (α : QuadraticAlgebra ℤ (-128) 1) (h : α.re-255*α.im = 1)
    (hn : α.norm = (t:ℤ)^10) :
    ∃ β : QuadraticAlgebra ℤ (-128) 1, β^5 = α := by
  obtain ⟨η,w,hw,he⟩ := small_power ht ho α h hn
  have h2 : Prime (2:ℤ) := by norm_num
  have h3 : Prime (3:ℤ) := by norm_num
  have hd2 : ¬ (2:ℤ) ∣ 511 := by decide
  have hd3 : ¬ (3:ℤ) ∣ 511 := by decide
  rcases hw with rfl|rfl|rfl|rfl
  · exact ⟨η, by simpa using he⟩
  · exact divide_prime η α h2 hd2 he
  · exact divide_prime η α h3 hd3 he
  · let γ := α * (((2:ℤ):QuadraticAlgebra ℤ (-128) 1)^5)
    have hγ : η^5 = γ * (((2:ℤ):QuadraticAlgebra ℤ (-128) 1)^5) := by
      rw [he]
      dsimp only [γ]
      push_cast
      ring
    obtain ⟨v,hv⟩ := divide_prime η γ h2 hd2 hγ
    exact divide_prime v α h2 hd2 hv

end Extraction


section Quintic
open QuadraticAlgebra

/-- The sign of y can be chosen so that y=1+256h. -/
lemma orientation {T y : ℤ} (he : 512*T - 511*y^2 = 1) :
    ∃ h : ℤ, T = 1 + 511*h + 65408*h^2 := by
  have hodd : ¬ (2:ℤ) ∣ y := by
    intro hy
    have := dvd_pow hy (by decide : (2:ℕ) ≠ 0)
    omega
  obtain ⟨Y,hY,j,hj⟩ : ∃ Y : ℤ, Y^2 = y^2 ∧ (4:ℤ) ∣ Y-1 := by
    by_cases h : (4:ℤ) ∣ y-1
    · exact ⟨y,rfl,h⟩
    exact ⟨-y,by ring,by omega⟩
  have hy : Y = 4*j+1 := by omega
  have hd : (256:ℤ) ∣ (Y-1)*(2*j+1) := by
    refine ⟨Y^2-T,?_⟩
    rw [← hY] at he
    rw [hy] at he ⊢
    linarith only [he]
  have hc : IsCoprime (2:ℤ) (2*j+1) := ⟨-j,1,by ring⟩
  have hc' : IsCoprime ((2:ℤ)^8) (2*j+1) := hc.pow_left
  norm_num at hc'
  obtain ⟨h,hh⟩ := hc'.dvd_of_dvd_mul_right hd
  have hY' : Y = 256*h+1 := by omega
  rw [← hY,hY'] at he
  refine ⟨h,?_⟩
  linarith only [he]

set_option maxHeartbeats 1300000 in
lemma trace_form (η : QuadraticAlgebra ℤ (-128) 1) :
    let x := η.re
    let y := η.im
    (η^5).re-255*(η^5).im = x^5 - 1275*x^4*y - 3830*x^3*y^2 + 322570*x^2*y^3 +
      406405*x*y^4 - 4047615*y^5 := by
  simp only [pow_succ,pow_zero,re_one,im_one,re_mul,im_mul]
  ring

theorem tenth (h₂ : H2) {t : ℕ} (ht : 1 ≤ t) (ho : Odd t) (y : ℤ)
    (he : 512*(t:ℤ)^10 - 511*y^2 = 1) : t = 1 := by
  obtain ⟨b,hb⟩ := orientation he
  let α : QuadraticAlgebra ℤ (-128) 1 := ⟨1+255*b,b⟩
  have h : α.re-255*α.im = 1 := by simp [α]
  have hn : α.norm = (t:ℤ)^10 := by rw [hb,norm_def]; dsimp only [α];ring
  obtain ⟨η,hη⟩ := principal t ht ho α h hn
  have hi : η.im = 0 := by
    apply h₂ η.re
    have hF := trace_form η
    rw [hη,h] at hF
    exact hF.symm
  have hzero : b = 0 := by
    have hi' := congrArg QuadraticAlgebra.im hη
    simpa [α,pow_succ,hi] using hi'.symm
  rw [hzero] at hb
  norm_num at hb
  exact hb

end Quintic


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382608
/-- The companion quotient is integral: a polynomial difference has a factor r-1. -/
lemma companion (A : ℤ) (ha : 3 ≤ A) {n : ℕ} (hn : Odd n) :
    ∃ y : ℤ, (T ℤ (n:ℤ)).eval (A-1) + 1 - (A-2)*y^2 = 2 := by
  obtain ⟨i,hi⟩ := hn
  have hi' : (n:ℤ) = 2*(i:ℤ)+1 := by exact_mod_cast hi
  have h := (odd_trace_identities (A-1) i).2
  have h₁ := Polynomial.sub_dvd_eval_sub (A-1) 1 (T ℤ ((i:ℤ)+1))
  have h₂ := Polynomial.sub_dvd_eval_sub (A-1) 1 (T ℤ (i:ℤ))
  rw [T_eval_one] at h₁ h₂
  obtain ⟨y,hy⟩ := dvd_sub h₁ h₂
  rw [sub_sub_sub_cancel_right] at hy
  rw [hy,mul_pow] at h
  have he := mul_left_cancel₀ (show A-1-1 ≠ 0 by omega)
    (show (A-1-1)*((T ℤ (2*(i:ℤ)+1)).eval (A-1)-1) = (A-1-1)*((A-1-1)*y^2) by
      rw [h]; ring)
  refine ⟨y,?_⟩
  rw [hi']
  linarith only [he]



lemma norm_solution {n t e : ℕ} (he : e = 8 ∨ e = 10 ∨ e = 12) (hn : Odd n)
    (h : (T ℤ (n:ℤ)).eval ((2:ℤ)^e-1) + 1 = ((2*t:ℕ):ℤ)^e) :
    ∃ y : ℤ, 2^(e-1)*(t:ℤ)^e - (2^(e-1)-1)*y^2 = 1 := by
  have hA : (3:ℤ) ≤ 2^e := by rcases he with rfl|rfl|rfl <;> norm_num
  obtain ⟨y,hy⟩ := companion _ hA hn
  rw [h,Nat.cast_mul,Nat.cast_ofNat,mul_pow] at hy
  have hpow : (2:ℤ)^e=2^(e-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hpow] at hy
  exact ⟨y, by linarith only [hy]⟩

lemma quartic_case (h₁ : H1) {e t u : ℕ} (he : e = 8 ∨ e = 12)
    (ht : 1 < t) (hu : 1 < u) (x y : ℤ)
    (hx : 2^(e-1)*(t:ℤ)^e - (2^(e-1)-1)*x^2 = 1)
    (hy : 2^(e-1)*(u:ℤ)^e - (2^(e-1)-1)*y^2 = 1) : t = u := by
  have hc : (2:ℤ)^(e-1) = 128 ∨ (2:ℤ)^(e-1) = 2048 := by
    rcases he with rfl|rfl <;> norm_num
  obtain ⟨k,hk⟩ : 4 ∣ e := by omega
  have hk0 : k ≠ 0 := by omega
  have htk : 1 < (t:ℤ)^k := by exact_mod_cast ht.trans_le (Nat.le_self_pow hk0 _)
  have huk : 1 < (u:ℤ)^k := by exact_mod_cast hu.trans_le (Nat.le_self_pow hk0 _)
  have h := h₁ _ _ _ x y hc htk huk
    (by rw [← pow_mul,Nat.mul_comm k 4,← hk];exact hx)
    (by rw [← pow_mul,Nat.mul_comm k 4,← hk];exact hy)
  exact Nat.pow_left_injective hk0 (show t^k = u^k by exact_mod_cast h)

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H1_R2.H3 := by
  intro h₁ h₂ e p q t u he _ hop _ hoq ht hu hrough _ hpt hqu
  have htl : 1 < t := lt_of_le_of_lt (Nat.one_le_pow (p-1) 2 (by decide)) ht
  have hul : 1 < u := lt_of_le_of_lt (Nat.one_le_pow (q-1) 2 (by decide)) hu
  obtain ⟨x,hx⟩ := norm_solution he hop hpt
  obtain ⟨y,hy⟩ := norm_solution he hoq hqu
  have htu : t = u := by
    by_cases h : e = 10
    · subst e
      have htodd : Odd t := by
        apply Nat.not_even_iff_odd.mp
        intro hev
        have hr := (hrough 2 Nat.prime_two (even_iff_two_dvd.mp hev)).2.1
        exact hr (dvd_refl _)
      have heq := tenth h₂ htl.le htodd x (by norm_num at hx;exact hx)
      exact (htl.ne' heq).elim
    exact quartic_case h₁ (by omega : e = 8 ∨ e = 12) htl hul x y hx hy
  obtain ⟨V,hv⟩ := realize
  have hA : 3 ≤ (2:ℕ)^e := large_seed (by decide) (by omega)
  apply (mono_value V hv hA).injective
  have hh : (V (2^e) p:ℤ) = V (2^e) q := by
    rw [hv _ _ hA,hv _ _ hA,Nat.cast_pow,Nat.cast_ofNat,hpt,hqu,htu]
  exact_mod_cast hh

end OMA.R_arxiv_1801_04770_R2_H1_R2_H3_R1

section
namespace OmaArxiv180104770Part0

/-!
# Two quartic Pell equations

Akhtari's theorem bounds the number of positive points on aX⁴−bY²=1
by two. The point (1,1) accounts for one of them when b=a−1.
We give direct proofs for a=128 and a=2048, showing that there
are no further positive points in these cases.

In each discriminant, two square extractions leave one binary form.
For −2047 the extra obstruction is the trace modulo 89, applied
to exclude nonreal residuals and divisibility of the scalar by 23.
The small denominators are certified by homogeneous polynomials.
For the large range, paired conjugates reduce the problem to two
logarithms. The interpolation estimate is proved once for both cases.

See TwoLogs.D127.signed and TwoLogs.D2047.signed for the stronger results.
-/

-- Credit: @Antimony67
-- Source: https://arxiv.org/pdf/0903.1742 (Akhtari, Theorem 1.1, general bound)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382749 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387047 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387403
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388075
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388289
-- Source: https://math.deweger.net/papers/%5B6%5DTzdW-Thue-JNumTh%5B1989%5D.pdf
-- Source: https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf
-- PARI/GP was used to identify candidate units. All certificates are proved below.


/-!
# Weighted Rolle operators for an auxiliary exponential polynomial

A jet is a sequence of functions. The differential operators below are
linear even on arbitrary sequences. The analytic premise enters only
when Rolle's theorem is applied to an actual tower of derivatives.
-/
noncomputable section
namespace TwoLogs
open Set Real

abbrev Jet := ℕ → ℝ → ℝ

def Smooth (f : Jet) : Prop := ∀ i x, HasDerivAt (f i) (f (i+1) x) x

def op (a : ℝ) : Jet →ₗ[ℝ] Jet where
  toFun f i x := f (i+1) x - a*f i x
  map_add' f g := by ext i x;simp;ring
  map_smul' c f := by ext i x;simp;ring

lemma op_apply (a : ℝ) (f : Jet) (i : ℕ) (x : ℝ) :
    op a f i x=f (i+1) x-a*f i x := rfl

def chain : List ℝ → Jet →ₗ[ℝ] Jet
  | [] => LinearMap.id
  | a::l => (op a).comp (chain l)

lemma chain_nil (f : Jet) : chain [] f=f := rfl

lemma chain_cons (a : ℝ) (l : List ℝ) (f : Jet) :
    chain (a::l) f=op a (chain l f) := rfl

lemma chain_add (l m : List ℝ) (f : Jet) :
    chain (l++m) f=chain l (chain m f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,chain_cons,ih,chain_cons]

lemma op_comm (a b : ℝ) (f : Jet) : op a (op b f)=op b (op a f) := by
  ext i x
  simp only [op_apply]
  ring

lemma op_chain (a : ℝ) (l : List ℝ) (f : Jet) :
    op a (chain l f)=chain l (op a f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [chain_cons,op_comm,ih,chain_cons]

lemma chain_perm {l m : List ℝ} (h : l.Perm m) (f : Jet) :
    chain l f=chain m f := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [chain_cons,chain_cons,ih]
  | swap a b l => rw [chain_cons,chain_cons,chain_cons,chain_cons,op_comm]
  | trans h₁ h₂ h₃ h₄ => exact h₃.trans h₄

lemma smooth_zero : Smooth 0 := fun _ _ => hasDerivAt_const _ 0

lemma Smooth.add {f g : Jet} (hf : Smooth f) (hg : Smooth g) : Smooth (f+g) :=
  fun i x => (hf i x).add (hg i x)

lemma Smooth.sub {f g : Jet} (hf : Smooth f) (hg : Smooth g) : Smooth (f-g) :=
  fun i x => (hf i x).sub (hg i x)

lemma Smooth.smul {f : Jet} (hf : Smooth f) (a : ℝ) : Smooth (a • f) :=
  fun i x => (hf i x).const_mul a

lemma smooth_sum {ι : Type} (s : Finset ι) (f : ι → Jet) (hf : ∀ i ∈ s, Smooth (f i)) :
    Smooth (∑ i ∈ s, f i) := by
  intro n x
  simp only [Finset.sum_apply]
  exact HasDerivAt.sum (fun i hi => hf i hi n x)

lemma Smooth.op {f : Jet} (hf : Smooth f) (a : ℝ) : Smooth (TwoLogs.op a f) :=
  fun i x => (hf (i+1) x).sub ((hf i x).const_mul a)

lemma Smooth.chain {f : Jet} (hf : Smooth f) (l : List ℝ) : Smooth (TwoLogs.chain l f) := by
  induction l with
  | nil => exact hf
  | cons a l ih => rw [chain_cons];exact ih.op a

def Zeros (m : ℕ) (f : Jet) : Prop :=
  ∃ u : Fin m → ℝ, StrictMono u ∧ ∀ i, u i ∈ Icc (0:ℝ) 1 ∧ f 0 (u i)=0

lemma zeros_finset {f : Jet} {s : Finset ℝ} {m : ℕ} (hs : s.card=m)
    (h : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1 ∧ f 0 x=0) : Zeros m f :=
  ⟨s.orderEmbOfFin hs,(s.orderEmbOfFin hs).strictMono,
    fun i => h _ (s.orderEmbOfFin_mem hs i)⟩

lemma rolle {f : Jet} (hf : Smooth f) (a : ℝ) {u v : ℝ} (huv : u < v)
    (hu : f 0 u=0) (hv : f 0 v=0) :
    ∃ c ∈ Ioo u v, op a f 0 c=0 := by
  let g : ℝ → ℝ := fun t => f 0 t*exp (-a*t)
  have h (t : ℝ) : HasDerivAt g (op a f 0 t*exp (-a*t)) t := by
    have he := (hf 0 t).mul (((hasDerivAt_id' t).const_mul (-a)).exp)
    rw [op_apply,show (f (0+1) t-a*f 0 t)*exp (-a*t) =
        f (0+1) t * exp (-a*t) + f 0 t * (exp (-a*t) * (-a*1)) by ring]
    exact he
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_zero (f:=g) (f':=fun t => op a f 0 t*exp (-a*t))
    huv (fun t _ => (h t).continuousAt.continuousWithinAt)
    (by simp [g,hu,hv]) (fun t _ => h t)
  exact ⟨c,hc,(mul_eq_zero.mp he).resolve_right (Real.exp_ne_zero _)⟩

lemma Zeros.step {f : Jet} {m : ℕ} (hz : Zeros (m+1) f) (hf : Smooth f) (a : ℝ) :
    Zeros m (op a f) := by
  obtain ⟨u,hs,hu⟩ := hz
  have hh (i : Fin m) := rolle hf a (hs (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
    (hu i.castSucc).2 (hu i.succ).2
  choose v hv h using hh
  refine ⟨v,?_,?_⟩
  · intro i j hij
    have hle : i.succ ≤ j.castSucc := hij
    exact (hv i).2.trans_le ((hs.monotone hle).trans (hv j).1.le)
  intro i
  exact ⟨⟨(hu i.castSucc).1.1.trans (hv i).1.le,(hv i).2.le.trans (hu i.succ).1.2⟩,h i⟩

lemma Zeros.chain {f : Jet} (hf : Smooth f) (l : List ℝ) (m : ℕ)
    (hz : Zeros (m+l.length) f) : Zeros m (TwoLogs.chain l f) := by
  induction l generalizing m with
  | nil => exact hz
  | cons a l ih =>
    rw [chain_cons]
    apply Zeros.step _ (hf.chain l)
    exact ih (m+1) (by rwa [show m+1+l.length=m+(a::l).length by simp;omega])

lemma chain_zero {f : Jet} (hf : Smooth f) (l : List ℝ) (hz : Zeros (l.length+1) f) :
    ∃ x ∈ Icc (0:ℝ) 1, chain l f 0 x=0 := by
  obtain ⟨u,_,hu⟩ := Zeros.chain hf l 1 (by rwa [Nat.add_comm])
  exact ⟨u 0,(hu 0).1,(hu 0).2⟩

lemma chain_bound {B H : ℝ} (hb : 0 ≤ B) (l : List ℝ) (f : Jet)
    (i : ℕ) (x : ℝ) (hl : ∀ a ∈ l, |a| ≤ B)
    (hf : ∀ k, i ≤ k → k ≤ i+l.length → |f k x| ≤ H) :
    |chain l f i x| ≤ (1+B)^l.length * H := by
  induction l generalizing i with
  | nil => simpa [chain_nil] using hf i le_rfl (by simp)
  | cons a l ih =>
    have h₀ := hl a (List.mem_cons_self ..)
    have h₁ (b : ℝ) (h : b ∈ l) := hl b (List.mem_cons_of_mem a h)
    simp only [List.length_cons] at hf ⊢
    have ht := ih i h₁ (fun k h h' => hf k h (by omega))
    have hs := ih (i+1) h₁ (fun k h h' => hf k (by omega) (by omega))
    rw [chain_cons,op_apply,pow_succ]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add hs (mul_le_mul h₀ ht (abs_nonneg _) hb)).trans_eq (by ring)

/-! ## Polynomial times exponential -/

def sequence (a : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0,k,x => x^k * exp (a*x)
  | i+1,0,x => a * sequence a i 0 x
  | i+1,k+1,x => ((k:ℝ)+1)*sequence a i k x + a*sequence a i (k+1) x

def atom (a : ℝ) (k : ℕ) : Jet := fun i x => sequence a i k x

lemma atom_zero (a : ℝ) (k : ℕ) (x : ℝ) : atom a k 0 x=x^k*exp (a*x) := by
  simp only [atom,sequence]

lemma atom_low (a : ℝ) (i : ℕ) (x : ℝ) : atom a 0 (i+1) x=a*atom a 0 i x := by
  simp only [atom,sequence]

lemma atom_step (a : ℝ) (k i : ℕ) (x : ℝ) :
    atom a (k+1) (i+1) x = ((k:ℝ)+1)*atom a k i x+a*atom a (k+1) i x := by
  simp only [atom,sequence]

lemma smooth_atom (a : ℝ) (k : ℕ) : Smooth (atom a k) := by
  intro i x
  induction i generalizing k with
  | zero =>
    have he := ((hasDerivAt_id' x).const_mul a).exp
    cases k with
    | zero =>
      rw [atom_low]
      simp only [show atom a 0 0=(fun z : ℝ => exp (a*z)) by ext;simp [atom_zero]]
      convert! he using 1;ring
    | succ k =>
      rw [atom_step,atom_zero,atom_zero]
      rw [show atom a (k+1) 0=(fun z : ℝ => z^(k+1)*exp (a*z)) from funext (atom_zero a (k+1))]
      convert! (hasDerivAt_pow (k+1) x).mul he using 1
      push_cast
      ring
  | succ i ih =>
    cases k with
    | zero =>
      rw [atom_low,show atom a 0 (i+1)=(fun y => a*atom a 0 i y) from funext (atom_low a i)]
      exact (ih 0).const_mul a
    | succ k =>
      rw [atom_step]
      rw [show atom a (k+1) (i+1)=(fun y => ((k:ℝ)+1)*atom a k i y+
        a*atom a (k+1) i y) from funext (atom_step a k i)]
      exact ((ih k).const_mul _).add ((ih (k+1)).const_mul _)

lemma op_low (a b : ℝ) : op b (atom a 0)=(a-b) • atom a 0 := by
  ext i x
  simp only [op_apply,atom_low,Pi.smul_apply,smul_eq_mul]
  ring

lemma op_step (a : ℝ) (k : ℕ) : op a (atom a (k+1))=((k:ℝ)+1) • atom a k := by
  ext i x
  simp only [op_apply,atom_step,Pi.smul_apply,smul_eq_mul]
  ring

lemma top_atom (a : ℝ) (k : ℕ) :
    chain (List.replicate k a) (atom a k)=(k.factorial:ℝ) • atom a 0 := by
  induction k with
  | zero => simp [chain_nil]
  | succ k ih =>
    rw [List.replicate_succ,chain_cons,op_chain,op_step,map_smul,ih,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_smul]

lemma kill_atom (a : ℝ) (k m : ℕ) (h : k < m) : chain (List.replicate m a) (atom a k)=0 := by
  rw [show m=m-(k+1)+(k+1) by omega,List.replicate_add,chain_add,
    List.replicate_succ,chain_cons,top_atom,map_smul,op_low,sub_self,zero_smul,smul_zero,map_zero]

lemma eigen (l : List ℝ) (a : ℝ) :
    chain l (atom a 0)=(l.map (fun t => a-t)).prod • atom a 0 := by
  induction l with
  | nil => simp [chain_nil]
  | cons b l ih =>
    rw [chain_cons,ih,map_smul,op_low,List.map_cons,List.prod_cons,smul_smul,mul_comm]

lemma atom_bound (a x : ℝ) (k i : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    |atom a k i x| ≤ ((k:ℝ)+|a|)^i*exp |a| := by
  induction i generalizing k with
  | zero =>
    rw [atom_zero,pow_zero,one_mul,abs_mul,abs_pow,abs_of_nonneg hx.1,abs_of_pos (exp_pos _)]
    have hh : a*x ≤ |a| := (mul_le_mul_of_nonneg_right (le_abs_self a) hx.1).trans
      (mul_le_of_le_one_right (abs_nonneg _) hx.2)
    exact (mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ hx.1 hx.2)).trans (exp_le_exp.mpr hh)
  | succ i ih =>
    cases k with
    | zero =>
      rw [atom_low,abs_mul,Nat.cast_zero,zero_add,pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa using ih 0) (abs_nonneg _)
    | succ k =>
      rw [atom_step,Nat.cast_succ]
      have hh : |atom a k i x| ≤ ((k:ℝ)+1+|a|)^i*exp |a| := by
        apply (ih k).trans
        gcongr
        linarith
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (k:ℝ)+1)]
      have hh' := ih (k+1)
      rw [Nat.cast_succ] at hh'
      exact (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
        (mul_le_mul_of_nonneg_left hh' (abs_nonneg _))).trans_eq (by ring)


/-! ## Real interpolation with controlled derivatives -/

def raise (a : ℝ) (f : Jet) : Jet := fun n x =>
  (x-a)*f n x+(n:ℝ)*f (n-1) x

lemma Smooth.raise {f : Jet} (hf : Smooth f) (a : ℝ) : Smooth (TwoLogs.raise a f) := by
  intro i x
  have h := (hasDerivAt_id' x).sub_const a
  cases i with
  | zero =>
    convert! (h.mul (hf 0 x)).add ((hf (0-1) x).const_mul (0:ℝ)) using 1
    all_goals (try funext y); simp [TwoLogs.raise] <;> ring
  | succ i =>
    convert! (h.mul (hf (i+1) x)).add ((hf i x).const_mul ((i:ℝ)+1)) using 1
    all_goals (try funext y); simp [TwoLogs.raise] <;> ring

def nodes : List ℝ → Jet
  | [] => atom 0 0
  | a::l => raise a (nodes l)

lemma smooth_nodes (l : List ℝ) : Smooth (nodes l) := by
  induction l with
  | nil => exact smooth_atom 0 0
  | cons a l ih => exact ih.raise a

lemma nodes_eval (l : List ℝ) (x : ℝ) :
    nodes l 0 x=(l.map (fun a => x-a)).prod := by
  induction l with
  | nil => simp [nodes,atom_zero]
  | cons a l ih => simp [nodes,raise,ih]

lemma nodes_list (s : Finset ℝ) (x : ℝ) : nodes s.toList 0 x=∏ a ∈ s, (x-a) := by
  rw [nodes_eval,Finset.prod_map_toList]

lemma nodes_zero (l : List ℝ) (k : ℕ) (x : ℝ) (hk : l.length < k) :
    nodes l k x=0 := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k => simp [nodes,atom_low]
  | cons a l ih =>
    simp only [List.length_cons] at hk
    rw [nodes]
    simp only [raise,ih k (by omega),ih (k-1) (by omega),mul_zero,add_zero]

lemma nodes_top (l : List ℝ) (x : ℝ) :
    nodes l l.length x=(l.length.factorial:ℝ) := by
  induction l with
  | nil => simp [nodes,atom_zero]
  | cons a l ih =>
    simp only [List.length_cons,nodes,raise,Nat.add_sub_cancel,
      nodes_zero l (l.length+1) x (by omega),ih,mul_zero,zero_add,Nat.factorial_succ,Nat.cast_mul]

lemma nodes_bound (l : List ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hl : ∀ a ∈ l, a ∈ Icc (0:ℝ) 1) (M k : ℕ) (hk : k ≤ M) :
    |nodes l k x| ≤ (1+(M:ℝ))^l.length := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [nodes,atom_zero]
    | succ k => simp [nodes,atom_low]
  | cons a l ih =>
    have ha := hl a (List.mem_cons_self ..)
    have hr : |x-a| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,ha.2],by linarith [hx.2,ha.1]⟩
    have ht (b : ℝ) (hb : b ∈ l) := hl b (List.mem_cons_of_mem a hb)
    rw [nodes,List.length_cons,pow_succ',add_mul]
    unfold raise
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    exact add_le_add (mul_le_mul hr (ih ht k hk) (abs_nonneg _) (by norm_num))
      (mul_le_mul (by exact_mod_cast hk) (ih ht (k-1) (by omega)) (abs_nonneg _) (by positivity))

lemma nodes_ne {s : Finset ℝ} {x : ℝ} (hx : x ∉ s) : nodes s.toList 0 x ≠ 0 := by
  rw [nodes_list]
  exact Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (by rintro rfl;exact hx ha)

lemma nodes_mem {s : Finset ℝ} {x : ℝ} (hx : x ∈ s) : nodes s.toList 0 x = 0 := by
  rw [nodes_list]
  exact Finset.prod_eq_zero hx (sub_self x)

lemma lagrange {s : Finset ℝ} {f : Jet} {D E : ℝ}
    (hs : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1)
    (hd : 1 ≤ D) (hsep : ∀ x ∈ s, ∀ y ∈ s, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ s, |f 0 x| ≤ E) (M : ℕ) :
    ∃ P : Jet, Smooth P ∧ (∀ x ∈ s, P 0 x=f 0 x) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ k ≤ M,
        |P k x| ≤ (s.card:ℝ)*(E*D^s.card*(1+(M:ℝ))^s.card) := by
  classical
  let H := fun a : ℝ => nodes (s.erase a).toList
  let c := fun a => f 0 a/H a 0 a
  have hn (a : ℝ) : H a 0 a ≠ 0 := nodes_ne (Finset.notMem_erase a s)
  have hp : 0 ≤ D := by linarith
  have hc (a : ℝ) (ha : a ∈ s) : |c a| ≤ E*D^s.card := by
    have hl : 1 ≤ ∏ b ∈ s.erase a, (D*|a-b|) := Finset.one_le_prod fun b hb =>
      hsep a ha b (Finset.mem_of_mem_erase hb) (Ne.symm (Finset.mem_erase.mp hb).1)
    rw [Finset.prod_mul_distrib,Finset.prod_const,← Finset.abs_prod,← nodes_list] at hl
    have hh : 1 ≤ D^s.card*|H a 0 a| := hl.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hd Finset.card_erase_le) (abs_nonneg _))
    unfold c
    rw [abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (hn a))).mpr
    rw [mul_assoc]
    exact (he a ha).trans (le_mul_of_one_le_right hz hh)
  refine ⟨∑ a ∈ s, c a • H a,smooth_sum _ _ (fun a _ => (smooth_nodes _).smul _),?_,?_⟩
  · intro x hx
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem x hx]
    · exact div_mul_cancel₀ _ (hn x)
    intro a ha hne
    rw [show H a 0 x=0 from nodes_mem (Finset.mem_erase.mpr ⟨Ne.symm hne,hx⟩),mul_zero]
  intro x hx k hk
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a ha
  have hl (b : ℝ) (hb : b ∈ (s.erase a).toList) := hs b
    (Finset.mem_of_mem_erase (Finset.mem_toList.mp hb))
  rw [abs_mul]
  have hh := nodes_bound _ hx hl M k hk
  rw [Finset.length_toList] at hh
  exact mul_le_mul (hc a ha) (hh.trans (pow_le_pow_right₀ (by simp) Finset.card_erase_le))
    (abs_nonneg _) (by positivity)


lemma shift (m i : ℕ) (f : Jet) (x : ℝ) :
    chain (List.replicate m 0) f i x = f (i+m) x := by
  induction m generalizing i with
  | zero => simp [chain_nil]
  | succ m ih =>
    rw [List.replicate_succ,chain_cons,op_apply,zero_mul,sub_zero,ih]
    rw [show i+1+m=i+(m+1) by omega]

lemma ordinary_rolle {f : Jet} (hf : Smooth f) {m : ℕ} (hz : Zeros (m+1) f) :
    ∃ x ∈ Icc (0:ℝ) 1, f m x=0 := by
  obtain ⟨x,hx,h⟩ := chain_zero hf (List.replicate m 0) (by simpa using hz)
  rw [shift,zero_add] at h
  exact ⟨x,hx,h⟩

lemma nodes_unit (s : Finset ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hs : ∀ a ∈ s, a ∈ Icc (0:ℝ) 1) : |nodes s.toList 0 x| ≤ 1 := by
  have hl : ∀ a ∈ s.toList, a ∈ Icc (0:ℝ) 1 := by simpa using hs
  simpa using nodes_bound s.toList hx hl 0 0 le_rfl

/-- Interpolation remainder in absolute value, with no lower bound
on the separation of the additional point z from the original nodes. -/
lemma remainder {s : Finset ℝ} {f : Jet} (hf : Smooth f)
    (hs : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1)
    (hz : ∀ x ∈ s, f 0 x=0) (z : ℝ) (h : z ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Icc (0:ℝ) 1, |f 0 z| * s.card.factorial ≤ |f s.card x| := by
  classical
  by_cases ht : z ∈ s
  · exact ⟨z,h,by simp [hz z ht]⟩
  let c := f 0 z / nodes s.toList 0 z
  have hc : c*nodes s.toList 0 z=f 0 z := div_mul_cancel₀ _ (nodes_ne ht)
  have he : Zeros (s.card+1) (f-c • nodes s.toList) := by
    apply zeros_finset (Finset.card_insert_of_notMem ht)
    intro a ha
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact ⟨h,sub_eq_zero.mpr hc.symm⟩
    exact ⟨hs a ha,by rw [hz a ha,nodes_mem ha];ring⟩
  obtain ⟨x,hx,heq⟩ := ordinary_rolle (hf.sub ((smooth_nodes s.toList).smul c)) he
  have htop := nodes_top s.toList x
  rw [Finset.length_toList] at htop
  change f s.card x-c*nodes s.toList s.card x=0 at heq
  rw [htop] at heq
  refine ⟨x,hx,?_⟩
  rw [sub_eq_zero.mp heq,abs_mul,abs_of_nonneg (Nat.cast_nonneg s.card.factorial : (0:ℝ) ≤ s.card.factorial),← hc,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (nodes_unit s h hs))
    (Nat.cast_nonneg _)

/-- Derivative bound plus the expense of correcting small, nonzero samples. -/
lemma extrapolate {s : Finset ℝ} {f : Jet} {D E H : ℝ} (hf : Smooth f)
    (hs : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1)
    (hd : 1 ≤ D) (hsep : ∀ x ∈ s, ∀ y ∈ s, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ s, |f 0 x| ≤ E)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, |f s.card x| ≤ H*(s.card.factorial:ℝ))
    (z : ℝ) (h : z ∈ Icc (0:ℝ) 1) :
    |f 0 z| ≤ H+2*((s.card:ℝ)*(E*D^s.card*(1+(s.card:ℝ))^s.card)) := by
  obtain ⟨P,hp,heq,hb⟩ := lagrange hs hd hsep hz he s.card
  let C := (s.card:ℝ)*(E*D^s.card*(1+(s.card:ℝ))^s.card)
  obtain ⟨x,hx,hr⟩ := remainder (hf.sub hp) hs
    (fun x hx => sub_eq_zero.mpr (heq x hx).symm) z h
  simp only [Pi.sub_apply] at hr
  have h₁ : |P s.card x| ≤ C := hb x hx _ le_rfl
  have h₂ : |P 0 z| ≤ C := hb z h _ (Nat.zero_le _)
  have ht := hr.trans ((abs_sub _ _).trans (add_le_add (hh x hx) h₁))
  have hfac : (1:ℝ) ≤ s.card.factorial := by exact_mod_cast Nat.factorial_pos _
  have hc : 0 ≤ C := (abs_nonneg _).trans h₂
  have h₃ : |f 0 z-P 0 z| ≤ H+C := by
    apply le_of_mul_le_mul_right _ (by linarith only [hfac] : (0:ℝ) < s.card.factorial)
    rw [add_mul]
    exact ht.trans (add_le_add_right (le_mul_of_one_le_right hc hfac) _)
  have h₄ := abs_add_le (f 0 z-P 0 z) (P 0 z)
  rw [sub_add_cancel] at h₄
  change |f 0 z| ≤ H+2*C
  linarith only [h₄,h₂,h₃]


/-! ## Isolating one nonzero coefficient -/

def blocks {ι : Type} (b : ι → ℝ) (k : ℕ) (l : List ι) :=
  l.flatMap (fun i => List.replicate k (b i))

lemma block_cons {ι : Type} (b : ι → ℝ) (k : ℕ) (i : ι) (l : List ι) :
    blocks b k (i::l)=List.replicate k (b i) ++ blocks b k l := by simp [blocks]

lemma block_length {ι : Type} (b : ι → ℝ) (k : ℕ) (l : List ι) :
    (blocks b k l).length=l.length*k := by
  induction l with
  | nil => simp [blocks]
  | cons i l ih => rw [block_cons,List.length_append,List.length_replicate,ih,List.length_cons];ring

lemma block_property {ι : Type} {b : ι → ℝ} {k : ℕ} {l : List ι} {P : ℝ → Prop}
    (h : ∀ i ∈ l, P (b i)) : ∀ x ∈ blocks b k l, P x := by
  intro x hx
  obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp hx
  rw [(List.mem_replicate.mp hh).2]
  exact h i hi

lemma chain_comm (l m : List ℝ) (f : Jet) : chain l (chain m f)=chain m (chain l f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [chain_cons,ih,op_chain,chain_cons]

lemma block_kill {ι : Type} (b : ι → ℝ) {k n : ℕ} {l : List ι} (i : ι) (hi : i ∈ l)
    (hn : n < k) : chain (blocks b k l) (atom (b i) n)=0 := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [block_cons,chain_add]
    rcases List.mem_cons.mp hi with h|h
    · subst j
      rw [chain_comm,kill_atom _ _ _ hn,map_zero]
    rw [ih h,map_zero]

def poly {ι : Type} [Fintype ι] {K : ℕ} (b : ι → ℝ) (c : ι → Fin K → ℝ) : Jet :=
  ∑ i, ∑ k, c i k • atom (b i) k.val

lemma smooth_poly {ι : Type} [Fintype ι] {K : ℕ} (b : ι → ℝ) (c : ι → Fin K → ℝ) :
    Smooth (poly b c) :=
  smooth_sum _ _ fun i _ => smooth_sum _ _ fun k _ => (smooth_atom _ _).smul (c i k)

lemma isolate {ι : Type} [Fintype ι] {K : ℕ} (b : ι → ℝ) (c : ι → Fin K → ℝ)
    (i : ι) (k : Fin K) (hk : ∀ j, k < j → c i j=0)
    (l : List ι) (hl : ∀ j, j ≠ i → j ∈ l) :
    let d := blocks b K l
    chain (d ++ List.replicate k.val (b i)) (poly b c) =
      (c i k * (k.val.factorial:ℝ) * (d.map fun a => b i-a).prod) • atom (b i) 0 := by
  classical
  dsimp only
  rw [chain_add,chain_comm]
  simp only [poly,map_sum,map_smul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · rw [chain_comm,top_atom,map_smul,eigen]
      simp only [smul_smul,mul_assoc]
    · intro j _ hne
      rcases hne.lt_or_gt with hj|hj
      · rw [chain_comm,kill_atom _ _ _ (show j.val < k.val from hj),map_zero,smul_zero]
      rw [hk _ hj,zero_smul]
    simp
  · intro j _ hne
    apply Finset.sum_eq_zero
    intro t _
    rw [block_kill b j (hl j hne) t.isLt,map_zero,smul_zero]
  simp

lemma product_lower {d : ℝ} (hd : 0 ≤ d) (a : ℝ) {l : List ℝ}
    (h : ∀ x ∈ l, d ≤ |a-x|) :
    d^l.length ≤ |(l.map fun x => a-x).prod| := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.length_cons,pow_succ',List.map_cons,List.prod_cons,abs_mul]
    exact mul_le_mul (h b (List.mem_cons_self ..))
      (ih fun x hx => h _ (List.mem_cons_of_mem _ hx)) (by positivity) (abs_nonneg _)

lemma Zeros.mono {f : Jet} {m n : ℕ} (hz : Zeros m f) (hn : n ≤ m) : Zeros n f := by
  obtain ⟨u,hu,h⟩ := hz
  exact ⟨fun i => u (Fin.castLE hn i),fun _ _ hij => hu hij,fun _ => h _⟩

lemma leading {ι : Type} {K : ℕ} {c : ι → Fin K → ℝ}
    (h : ∃ i k, c i k ≠ 0) :
    ∃ i k, c i k ≠ 0 ∧ ∀ j, k < j → c i j=0 := by
  classical
  obtain ⟨i,k,hk⟩ := h
  let s := Finset.univ.filter (fun j => c i j ≠ 0)
  have hs : s.Nonempty := ⟨k,by simp [s,hk]⟩
  refine ⟨i,s.max' hs,(Finset.mem_filter.mp (Finset.max'_mem s hs)).2,?_⟩
  intro j hj
  by_contra hne
  exact hj.not_ge (Finset.le_max' s j (by simp [s,hne]))


/-! ## Separation on a real grid -/

/-- A nonzero exponential polynomial with separated nonnegative
frequencies and nonzero coefficients of size at least one cannot
have very small values on an entire separated grid. -/
theorem separation {ι : Type} [Fintype ι] {K : ℕ}
    (b : ι → ℝ) (c : ι → Fin K → ℝ) (grid : Finset ℝ)
    {B d D E : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hfreq : ∀ i, 0 ≤ b i ∧ b i ≤ B)
    (hgap : ∀ i j, i ≠ j → d ≤ |b i-b j|)
    (hc : ∀ i j, c i j ≠ 0 → 1 ≤ |c i j|)
    (hne : ∃ i j, c i j ≠ 0)
    (hcard : grid.card = Fintype.card ι * K)
    (hs : ∀ x ∈ grid, x ∈ Icc (0:ℝ) 1) (hD : 1 ≤ D)
    (hsep : ∀ x ∈ grid, ∀ y ∈ grid, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ grid, |poly b c 0 x| ≤ E) :
    d^grid.card ≤
      (1+B)^grid.card * ((grid.card:ℝ)*(E*D^grid.card*(1+(grid.card:ℝ))^grid.card)) := by
  classical
  obtain ⟨P,hp,hP,hbound⟩ := lagrange hs hD hsep hz he grid.card
  obtain ⟨i,k,hk,hle⟩ := leading hne
  let l := (Finset.univ.erase i).toList
  have hm (j : ι) (hj : j ≠ i) : j ∈ l := by simp [l,hj]
  let A := blocks b K l
  let U := A++List.replicate k.val (b i)
  have hA : A.length+K=grid.card := by
    have hl : l.length+1=Fintype.card ι := by
      simpa [l] using Finset.card_erase_add_one (Finset.mem_univ i)
    unfold A
    rw [block_length,hcard,← hl,add_mul,one_mul]
  have hU : U.length+1 ≤ grid.card := by
    rw [show U.length=A.length+k.val by simp [U]]
    omega
  have hZ : Zeros grid.card (poly b c-P) := by
    apply zeros_finset (s:=grid) rfl
    intro x hx
    exact ⟨hs x hx,sub_eq_zero.mpr (hP x hx).symm⟩
  obtain ⟨x,hx,heq⟩ := chain_zero ((smooth_poly b c).sub hp) U (hZ.mono hU)
  rw [map_sub] at heq
  have hu : chain U (poly b c) 0 x=chain U P 0 x := sub_eq_zero.mp heq
  have hlow : d^grid.card ≤ |chain U (poly b c) 0 x| := by
    have hg : ∀ a ∈ A, d ≤ |b i-a| := by
      apply block_property
      intro j hj
      exact hgap i j (Ne.symm (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1)
    have h₁ := product_lower hd (b i) hg
    have h₂ : 1 ≤ |c i k * (k.val.factorial:ℝ)| := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k.val.factorial : (0:ℝ) ≤ k.val.factorial)]
      exact one_le_mul_of_one_le_of_one_le (hc i k hk) (by exact_mod_cast Nat.factorial_pos _)
    have h₃ : 1 ≤ |atom (b i) 0 0 x| := by
      rw [atom_zero,pow_zero,one_mul,abs_of_pos (exp_pos _),one_le_exp_iff]
      exact mul_nonneg (hfreq i).1 hx.1
    have hid : chain U (poly b c) =
        (c i k * (k.val.factorial:ℝ) * (A.map fun a => b i-a).prod) • atom (b i) 0 :=
      isolate b c i k hle l hm
    rw [hid,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul]
    exact le_trans (pow_le_pow_of_le_one hd hd' (by omega : A.length ≤ grid.card))
      ((h₁.trans (le_mul_of_one_le_left (abs_nonneg _) h₂)).trans
        (le_mul_of_one_le_right (by positivity) h₃))
  rw [hu] at hlow
  have hl : ∀ a ∈ U, |a| ≤ B := by
    have h₁ (j : ι) : |b j| ≤ B := (abs_of_nonneg (hfreq j).1).le.trans (hfreq j).2
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact block_property (b:=b) (P:=fun t => |t| ≤ B) (fun j _ => h₁ j) a h
    rw [(List.mem_replicate.mp h).2]
    exact h₁ i
  have hhi := chain_bound hb U P 0 x hl (fun n _ hn => hbound x hx n (by omega))
  exact (hlow.trans hhi).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+B) (by omega : U.length ≤ grid.card)) (by positivity))


/-! ## Integer linear relations on the small grid

A subring of real tuples is used only through a lower bound on the
product of the coordinates of each nonzero element. -/

section Box

variable {I J U : Type} [Fintype I] [Fintype J] [Fintype U]

def DiscreteNorm (S : Subring (I → ℝ)) : Prop :=
  ∀ a ∈ S, a ≠ 0 → 1 ≤ ∏ i, |a i|

lemma force_zero {S : Subring (I → ℝ)} (hs : DiscreteNorm S)
    {a : I → ℝ} (ha : a ∈ S) (i : I) {B : ℝ} (hb : 1 ≤ B)
    (h : ∀ j, |a j| ≤ B) (hsmall : |a i| * B^(Fintype.card I) < 1) : a=0 := by
  classical
  by_contra hn
  have hl := hs a ha hn
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hl
  have hu : ∏ j ∈ Finset.univ.erase i, |a j| ≤ B^(Fintype.card I) := by
    apply le_trans (Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => h j))
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hb Finset.card_erase_le
  exact hsmall.not_ge (hl.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _)))

lemma box_exists (V : J → U → I → ℝ) {S : Subring (I → ℝ)} (hs : DiscreteNorm S)
    (hn : Nonempty I) (hv : ∀ j u, V j u ∈ S)
    (H L : ℕ)
    (hcard : (2*L+1)^(Fintype.card J*Fintype.card I) < (H+1)^(Fintype.card U))
    (hsize : ∀ (c : U → Fin (H+1)) (j : J) (i : I),
      |∑ u, ((c u).val:ℝ)*V j u i| ≤ L) :
    ∃ c : U → ℤ, (∃ u, c u ≠ 0) ∧ (∀ u, |c u| ≤ H) ∧
      ∀ j i, ∑ u, (c u:ℝ)*V j u i=0 := by
  classical
  let Y := fun (c : U → Fin (H+1)) (j : J) (i : I) =>
    (∑ u, ((c u).val:ℝ)*V j u i)+(L:ℝ)
  have hY (c : U → Fin (H+1)) (j : J) (i : I) : 0 ≤ Y c j i ∧ Y c j i ≤ 2*L := by
    have hh := abs_le.mp (hsize c j i)
    unfold Y
    constructor <;> linarith
  let box := fun (c : U → Fin (H+1)) (ji : J × I) =>
    (⟨⌊Y c ji.1 ji.2⌋₊,by
      apply (Nat.floor_lt (hY c _ _).1).mpr
      push_cast
      linarith [(hY c ji.1 ji.2).2]⟩ : Fin (2*L+1))
  have hlt : Fintype.card (J × I → Fin (2*L+1)) <
      Fintype.card (U → Fin (H+1)) := by
    simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using hcard
  obtain ⟨c,d,hcd,hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hlt
  let e : U → ℤ := fun u => ((c u).val:ℤ)-(d u).val
  refine ⟨e,?_,?_,?_⟩
  · by_contra! h
    apply hcd
    ext u
    have hu := h u
    unfold e at hu
    omega
  · intro u
    unfold e
    rw [abs_le]
    constructor <;> omega
  intro j
  let v : I → ℝ := ∑ u, (e u:I → ℝ)*V j u
  have hm : v ∈ S := S.sum_mem (fun u _ => S.mul_mem (intCast_mem S _) (hv j u))
  have he (i : I) : v i = Y c j i-Y d j i := by
    unfold v
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply,Pi.intCast_apply]
    simp only [e,Int.cast_sub,
      Int.cast_natCast,sub_mul,Finset.sum_sub_distrib,Y]
    ring
  have hclose (i : I) : |v i| < 1 := by
    have ht : ⌊Y c j i⌋₊=⌊Y d j i⌋₊ :=
      congrArg Fin.val (congrFun hbox (j,i))
    have h₁ := Nat.floor_le (hY c j i).1
    have h₂ := Nat.lt_floor_add_one (Y c j i)
    rw [ht] at h₁ h₂
    rw [he]
    exact abs_lt.mpr (by
      constructor <;> linarith [Nat.floor_le (hY d j i).1,Nat.lt_floor_add_one (Y d j i)])
  obtain ⟨i⟩ := hn
  have hv0 := force_zero hs hm i (B:=1) le_rfl (fun j => (hclose j).le) (by simpa using hclose i)
  intro j'
  simpa only [v,Finset.sum_apply,Pi.mul_apply,Pi.intCast_apply,Pi.zero_apply] using
    congrFun hv0 j'

end Box


/-! ## Propagation of small values -/

lemma poly_bound {ι : Type} [Fintype ι] {K : ℕ} (b : ι → ℝ) (c : ι → Fin K → ℝ)
    {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hb' : ∀ i, |b i| ≤ B) (hc' : ∀ i j, |c i j| ≤ C)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (s : ℕ) :
    |poly b c s x| ≤ ((Fintype.card ι:ℝ) * K)*(C*exp B)*((K:ℝ)+B)^s := by
  have h (i : ι) (j : Fin K) :
      |c i j * atom (b i) j.val s x| ≤ C*(((K:ℝ)+B)^s*exp B) := by
    rw [abs_mul]
    apply mul_le_mul (hc' i j) _ (abs_nonneg _) hc
    apply (atom_bound (b i) x j.val s hx).trans
    have hh : (j.val:ℝ) ≤ K := by exact_mod_cast j.isLt.le
    have hh' := hb' i
    gcongr
  simp only [poly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- On the larger grid the exponential polynomial is either tiny or
at least A in absolute value. It cannot be tiny on all of the
smaller grid if its high derivative and nonzero coefficients obey
the displayed bounds. -/
theorem propagation {ι : Type} [Fintype ι] {K : ℕ}
    (b : ι → ℝ) (c : ι → Fin K → ℝ) (s g : Finset ℝ)
    {B d D E H A : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hfreq : ∀ i, 0 ≤ b i ∧ b i ≤ B)
    (hgap : ∀ i j, i ≠ j → d ≤ |b i-b j|)
    (hc : ∀ i j, c i j ≠ 0 → 1 ≤ |c i j|)
    (hne : ∃ i j, c i j ≠ 0)
    (hcard : g.card = Fintype.card ι * K) (hsg : s ⊆ g)
    (hg : ∀ x ∈ g, x ∈ Icc (0:ℝ) 1) (hD : 1 ≤ D)
    (hsep : ∀ x ∈ g, ∀ y ∈ g, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ s, |poly b c 0 x| ≤ E)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, |poly b c s.card x| ≤ H*(s.card.factorial:ℝ))
    (ha : ∀ x ∈ g, |poly b c 0 x| ≤ E ∨ A ≤ |poly b c 0 x|)
    (hr : H+2*((s.card:ℝ)*(E*D^s.card*(1+(s.card:ℝ))^s.card)) < A) :
    d^g.card ≤ (1+B)^g.card * ((g.card:ℝ)*(E*D^g.card*(1+(g.card:ℝ))^g.card)) := by
  apply separation b c g hb hd hd' hfreq hgap hc hne hcard hg hD hsep hz
  intro x hx
  refine (ha x hx).resolve_right (not_le.mpr ?_)
  exact (extrapolate (smooth_poly b c) (fun y hy => hg _ (hsg hy)) hD
    (fun y hy z hz => hsep _ (hsg hy) _ (hsg hz)) hz he hh x (hg x hx)).trans_lt hr

lemma factorial_bound {m : ℕ} {R : ℝ} (hr : 0 ≤ R)
    (h : R*exp 9 ≤ m) : R^m ≤ exp (-8*m)*(m.factorial:ℝ) := by
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ R*exp 9) h m
  rw [mul_pow,← exp_nat_mul] at ht
  have hs := Real.pow_div_factorial_le_exp (x:=(m:ℝ)) (by positivity) m
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)).mp hs
  apply le_of_mul_le_mul_right _ (exp_pos ((m:ℝ)*9))
  apply (ht.trans hh).trans_eq
  rw [mul_right_comm,← exp_add,show -8*(m:ℝ)+m*9=m by ring]


/-! ## Explicit estimates for real exponentials -/

lemma exp_distance {x y A : ℝ} (hx : x ≤ A) (hy : y ≤ A) :
    |exp x - exp y| ≤ exp A * |x-y| := by
  have hh (s t : ℝ) (hs : s ≤ A) (hst : t ≤ s) :
      exp s-exp t ≤ exp A * (s-t) := by
    have he := Real.add_one_le_exp (t-s)
    rw [exp_sub] at he
    have hl := (le_div_iff₀ (exp_pos s)).mp he
    exact le_trans (b:=exp s*(s-t)) (by linarith only [hl])
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hs) (sub_nonneg.mpr hst))
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh x y hx h
  rw [abs_sub_comm (exp x) (exp y),abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact hh y x hy h

lemma geometric_bound {a A : ℝ} (h : |a| ≤ exp A) (n : ℕ) :
    |a^n| ≤ exp ((n:ℝ)*A) := by
  rw [abs_pow,exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h n

lemma sum_size {ι : Type} (s : Finset ι) (f : ι → ℝ) (C : ℝ)
    (h : ∀ i ∈ s, |f i| ≤ C) : |∑ i ∈ s, f i| ≤ (s.card:ℝ)*C := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul]))

lemma mesh_error {m n i j : ℕ} (hn : 0 < n)
    (a b : ℝ) (l : ℕ) :
    (l:ℝ)*(i*a+j*b) - ((l:ℝ)*a/n)*(i*(n:ℝ)+j*m) =
      -((l:ℝ)*j/n)*(m*a-n*b) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

lemma scale_exp {x y a b : ℝ} {i j l : ℕ} (ha : x=exp a) (hb : y=exp b) :
    (x^i*y^j)^l = exp ((l:ℝ)*(i*a+j*b)) := by
  rw [ha,hb,exp_nat_mul,exp_add,exp_nat_mul,exp_nat_mul]

lemma mesh_separated {m n : ℕ} (hc : Nat.Coprime m n)
    {i i' j j' : ℕ} (hj : j < n) (hj' : j' < n)
    (h : i*n+j*m=i'*n+j'*m) : i=i' ∧ j=j' := by
  have hh : j*m ≡ j'*m [MOD n] := by
    have h₁ : i*n+j*m ≡ j*m [MOD n] := by
      simp
    have h₂ : i'*n+j'*m ≡ j'*m [MOD n] := by
      simp
    rw [h] at h₁
    exact h₁.symm.trans h₂
  have hjj := Nat.ModEq.cancel_right_of_coprime hc.symm hh
  have hje : j=j' := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj'] using hjj
  rw [hje] at h
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (Nat.add_right_cancel h),hje⟩


/-! ## The two nested grids -/

abbrev Pad (R : ℕ) := Fin R × Fin R

def weight (m n : ℕ) {R : ℕ} (w : Pad R) : ℕ := w.1.val*n+w.2.val*m

def sample (m n : ℕ) (D : ℝ) {R : ℕ} (w : Pad R) : ℝ :=
  (weight m n w:ℝ)/D

def grid (m n R : ℕ) (D : ℝ) : Finset ℝ :=
  Finset.univ.image (fun w : Pad R => sample m n D w)

lemma weight_inj {m n R : ℕ} (hc : Nat.Coprime m n) (hr : R ≤ n) :
    Function.Injective (weight m n (R:=R)) := by
  intro a b h
  have hh := mesh_separated hc (a.2.isLt.trans_le hr) (b.2.isLt.trans_le hr) h
  exact Prod.ext (Fin.ext hh.1) (Fin.ext hh.2)

lemma sample_inj {m n R : ℕ} (hc : Nat.Coprime m n) (hr : R ≤ n)
    {D : ℝ} (hd : 0 < D) : Function.Injective (sample m n D (R:=R)) := by
  intro a b h
  unfold sample at h
  have he := (div_left_inj' hd.ne').mp h
  exact weight_inj hc hr (by exact_mod_cast he)

lemma grid_card {m n R : ℕ} (hc : Nat.Coprime m n) (hr : R ≤ n)
    {D : ℝ} (hd : 0 < D) : (grid m n R D).card=R^2 := by
  unfold grid
  rw [Finset.card_image_of_injective _ (sample_inj hc hr hd)]
  simp [Pad,sq]

lemma grid_subset {m n R S : ℕ} (hrs : R ≤ S) (D : ℝ) :
    grid m n R D ⊆ grid m n S D := by
  intro t ht
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨(Fin.castLE hrs w.1,Fin.castLE hrs w.2),Finset.mem_univ _,rfl⟩

lemma weight_le {m n R : ℕ} (hm : m ≤ n) (w : Pad R) :
    weight m n w ≤ 2*R*n := by
  unfold weight
  have h := Nat.mul_le_mul w.1.isLt.le (le_refl n)
  have h' := Nat.mul_le_mul w.2.isLt.le hm
  nlinarith only [h,h']

lemma in_grid {m n R : ℕ} (hm : m ≤ n) {D : ℝ} (hd : 0 < D)
    (h : 2*(R:ℝ)*n ≤ D) : ∀ x ∈ grid m n R D, x ∈ Icc (0:ℝ) 1 := by
  intro x hx
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
  unfold sample
  exact ⟨by positivity,(div_le_iff₀ hd).mpr (by
    rw [one_mul]
    exact le_trans (by exact_mod_cast weight_le hm w) h)⟩

lemma separated_grid (m n R : ℕ) {D : ℝ} (hd : 0 < D) :
    ∀ x ∈ grid m n R D, ∀ y ∈ grid m n R D, x≠y → 1 ≤ D*|x-y| := by
  intro x hx y hy hxy
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
  have h : weight m n a ≠ weight m n b := by
    intro he
    exact hxy (by unfold sample;rw [he])
  have ht : (1:ℤ) ≤ |(weight m n a:ℤ)-weight m n b| := by
    have := abs_pos.mpr (show (weight m n a:ℤ)-weight m n b ≠ 0 by omega)
    omega
  unfold sample
  rw [← sub_div,abs_div,abs_of_pos hd,mul_div_cancel₀ _ hd.ne']
  exact_mod_cast ht


/-! ## Evaluation of the coefficient box at a grid point -/

section Entries

variable {I : Type} {P K R : ℕ}

def entry (a b : I → ℝ) (m n : ℕ) (w : Pad R) (q : Fin P × Fin K) (i : I) :=
  (weight m n w:ℝ)^q.2.val * ((a i)^w.1.val*(b i)^w.2.val)^q.1.val

def evaluate (a b : I → ℝ) (m n : ℕ) (c : Fin P × Fin K → ℤ) (w : Pad R) : I → ℝ :=
  ∑ q, (c q:I → ℝ) * entry a b m n w q

lemma entry_mem {S : Subring (I → ℝ)} {a b : I → ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (m n : ℕ) (w : Pad R) (q : Fin P × Fin K) : entry a b m n w q ∈ S := by
  have h := S.mul_mem (S.pow_mem (natCast_mem S (weight m n w)) q.2.val)
    (S.pow_mem (S.mul_mem (S.pow_mem ha w.1.val) (S.pow_mem hb w.2.val)) q.1.val)
  exact h

lemma evaluate_mem {S : Subring (I → ℝ)} {a b : I → ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (m n : ℕ) (c : Fin P × Fin K → ℤ) (w : Pad R) : evaluate a b m n c w ∈ S :=
  S.sum_mem (fun q _ => S.mul_mem (intCast_mem S _) (entry_mem ha hb m n w q))

lemma evaluate_apply (a b : I → ℝ) (m n : ℕ) (c : Fin P × Fin K → ℤ)
    (w : Pad R) (i : I) : evaluate a b m n c w i =
      ∑ q, (c q:ℝ)*entry a b m n w q i := by
  simp only [evaluate,Finset.sum_apply,Pi.mul_apply,Pi.intCast_apply]

lemma power_bound {a b : ℝ} (ha : |a| ≤ exp 50) (hb : |b| ≤ exp 50)
    (w : Pad R) (q : Fin P) {B : ℝ} (h : 100*(R:ℝ)*P ≤ B) :
    |(a^w.1.val*b^w.2.val)^q.val| ≤ exp B := by
  have h₁ := geometric_bound ha w.1.val
  have h₂ := geometric_bound hb w.2.val
  have hh := mul_le_mul h₁ h₂ (abs_nonneg _) (exp_pos _).le
  rw [← abs_mul,← exp_add] at hh
  have hr : (w.1.val:ℝ)*50+(w.2.val:ℝ)*50 ≤ 100*(R:ℝ) := by
    have hu : (w.1.val:ℝ) ≤ R := by exact_mod_cast w.1.isLt.le
    have hv : (w.2.val:ℝ) ≤ R := by exact_mod_cast w.2.isLt.le
    linarith
  refine (geometric_bound hh q.val).trans (exp_le_exp.mpr (le_trans ?_ h))
  rw [mul_comm (100*(R:ℝ))]
  exact mul_le_mul (by exact_mod_cast q.isLt.le) hr (by positivity) (by positivity)

lemma weight_bound {m n : ℕ} (hm : m ≤ n) (w : Pad R) {D : ℝ}
    (hd : 1 ≤ D) (hs : 2*(R:ℝ)*n ≤ D) (j : Fin K) :
    (weight m n w:ℝ)^j.val ≤ D^K := by
  have hle : (weight m n w:ℝ) ≤ D := (by exact_mod_cast weight_le hm w :
      (weight m n w:ℝ) ≤ 2*(R:ℝ)*n).trans hs
  exact (pow_le_pow_left₀ (by positivity) hle _).trans (pow_le_pow_right₀ hd j.isLt.le)

lemma entry_bound {a b : I → ℝ} {m n : ℕ} (hm : m ≤ n) (w : Pad R)
    {D B : ℝ} (hd : 1 ≤ D) (hs : 2*(R:ℝ)*n ≤ D) (hB : 100*(R:ℝ)*P ≤ B)
    (q : Fin P × Fin K) (i : I) (ha : |a i| ≤ exp 50) (hb : |b i| ≤ exp 50) :
    |entry a b m n w q i| ≤ D^K * exp B := by
  unfold entry
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (weight m n w:ℝ)^q.2.val)]
  exact mul_le_mul (weight_bound hm w hd hs _) (power_bound ha hb w _ hB)
    (abs_nonneg _) (by positivity)

lemma table_bound {a b : I → ℝ} {m n : ℕ} (hm : m ≤ n) (w : Pad R)
    {D B H : ℝ} (hd : 1 ≤ D) (hs : 2*(R:ℝ)*n ≤ D) (hB : 100*(R:ℝ)*P ≤ B)
    (i : I) (ha : |a i| ≤ exp 50) (hb : |b i| ≤ exp 50)
    (c : Fin P × Fin K → ℝ) (hc : ∀ q, |c q| ≤ H) :
    |∑ q, c q*entry a b m n w q i| ≤ (P:ℝ)*K*(H*D^K*exp B) := by
  have h (q : Fin P × Fin K) (_ : q ∈ Finset.univ) :
      |c q*entry a b m n w q i| ≤ H*D^K*exp B := by
    rw [abs_mul,mul_assoc H]
    exact mul_le_mul (hc q) (entry_bound hm w hd hs hB q i ha hb)
      (abs_nonneg _) ((abs_nonneg _).trans (hc q))
  simpa using sum_size Finset.univ (fun q => c q*entry a b m n w q i) _ h

end Entries


section Evaluation

variable {I : Type} [Fintype I] {P K R : ℕ}

def scaled (D : ℝ) (c : Fin P × Fin K → ℤ) (l : Fin P) (k : Fin K) :=
  (c (l,k):ℝ)*D^k.val

def freq (a D : ℝ) (n : ℕ) (l : Fin P) := (l.val:ℝ)*a/n*D

lemma scaled_gt {c : Fin P × Fin K → ℤ} {D : ℝ} (hd : 1 ≤ D)
    (i : Fin P) (j : Fin K) (h : scaled D c i j ≠ 0) : 1 ≤ |scaled D c i j| := by
  have h₁ : c (i,j) ≠ 0 := by intro hc;simp [scaled,hc] at h
  have h₂ : (1:ℤ) ≤ |c (i,j)| := by have := abs_pos.mpr h₁;omega
  rw [scaled,abs_mul,abs_of_nonneg (by positivity : 0 ≤ D^j.val)]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast h₂) (one_le_pow₀ hd)

lemma scaled_ne {c : Fin P × Fin K → ℤ} {D : ℝ} (hd : 1 ≤ D)
    (hne : ∃ j, c j ≠ 0) : ∃ i j, scaled D c i j ≠ 0 := by
  obtain ⟨⟨i,j⟩,h⟩ := hne
  exact ⟨i,j,mul_ne_zero (by exact_mod_cast h) (pow_ne_zero _ (by linarith : D ≠ 0))⟩

lemma scaled_le {c : Fin P × Fin K → ℤ} {D : ℝ} (hd : 1 ≤ D)
    {H : ℕ} (h : ∀ q, |c q| ≤ H) (l : Fin P) (j : Fin K) :
    |scaled D c l j| ≤ H*D^K := by
  rw [scaled,abs_mul,abs_of_nonneg (by positivity : 0 ≤ D^j.val)]
  exact mul_le_mul (by exact_mod_cast h (l,j)) (pow_le_pow_right₀ hd j.isLt.le)
    (by positivity) (by positivity)

lemma small_relations (S : Subring (I → ℝ)) (hs : DiscreteNorm S)
    (a b : I → ℝ) (ha : a ∈ S) (hb : b ∈ S) (hα : ∀ i, |a i| ≤ exp 50)
    (hβ : ∀ i, |b i| ≤ exp 50) (hi : Nonempty I)
    {m n : ℕ} (hm : m ≤ n) {D B : ℝ} (hd : 1 ≤ D)
    (hw : 2*(R:ℝ)*n ≤ D) (hB : 100*(R:ℝ)*P ≤ B) (H L : ℕ)
    (hsize : (P:ℝ)*K*((H:ℝ)*D^K*exp B) ≤ L)
    (hcard : (2*L+1)^(R^2*Fintype.card I)<(H+1)^(P*K)) :
    ∃ c : Fin P × Fin K → ℤ, (∃ u, c u ≠ 0) ∧ (∀ u, |c u| ≤ H) ∧
      ∀ w : Pad R, ∀ i, evaluate a b m n c w i=0 := by
  have hcount : (2*L+1)^(Fintype.card (Pad R)*Fintype.card I) <
      (H+1)^Fintype.card (Fin P × Fin K) := by simpa [Pad,sq] using hcard
  obtain ⟨c,hne,hh,hv⟩ := box_exists
    (fun (w : Pad R) (q : Fin P × Fin K) => entry a b m n w q) hs hi
    (fun w q => entry_mem ha hb m n w q) H L hcount (by
      intro c w i
      refine (table_bound hm w hd hw hB i (hα i) (hβ i) (fun u => ((c u).val:ℝ)) ?_).trans hsize
      intro u
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Nat.le_of_lt_succ (c u).isLt))
  exact ⟨c,hne,hh,fun w i => by rw [evaluate_apply];exact hv w i⟩

lemma poly_eval (a D : ℝ) (m n : ℕ) (hd : 1 ≤ D)
    (c : Fin P × Fin K → ℤ) (w : Pad R) :
    poly (freq a D n) (scaled D c) 0 (sample m n D w) =
      ∑ q : Fin P × Fin K, (c q:ℝ)*(weight m n w:ℝ)^q.2.val *
        exp (((q.1.val:ℝ)*a/n)*(weight m n w:ℝ)) := by
  have hz : D ≠ 0 := by linarith
  simp only [poly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atom_zero]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  unfold scaled freq sample
  rw [mul_assoc _ D, mul_div_cancel₀ _ hz]
  rw [← mul_assoc, mul_assoc _ (D^_),← mul_pow,mul_div_cancel₀ _ hz]

omit [Fintype I] in
lemma distance_at (a b : I → ℝ) (z : I) {α β D B L : ℝ}
    (ha : a z=exp α) (hb : b z=exp β)
    {m n H : ℕ} (hm : m ≤ n) (hn : 0 < n) (hr : R ≤ n)
    (hd : 1 ≤ D) (hs : 2*(R:ℝ)*n ≤ D)
    (hδ : |m*α-n*β| ≤ exp (-L)) (c : Fin P × Fin K → ℤ) (hc : ∀ q, |c q| ≤ H)
    (w : Pad R)
    (hleft : ∀ l : Fin P, (l.val:ℝ)*(w.1.val*α+w.2.val*β) ≤ B)
    (hright : ∀ l : Fin P, (l.val:ℝ)*α/n*(weight m n w:ℝ) ≤ B) :
    |evaluate a b m n c w z - poly (freq α D n) (scaled D c) 0 (sample m n D w)| ≤
      ((P:ℝ)*K*(H*D^K*exp B))*P*exp (-L) := by
  rw [evaluate_apply,poly_eval _ _ _ _ hd,← Finset.sum_sub_distrib]
  let V := (H:ℝ)*D^K*(exp B*(P*exp (-L)))
  have h (q : Fin P × Fin K) :
      |(c q:ℝ)*entry a b m n w q z - (c q:ℝ)*(weight m n w:ℝ)^q.2.val *
        exp (((q.1.val:ℝ)*α/n)*(weight m n w:ℝ))| ≤ V := by
    have hmul : (q.1.val:ℝ)*w.2.val/n ≤ P := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
      exact mul_le_mul (by exact_mod_cast q.1.isLt.le)
        (by exact_mod_cast w.2.isLt.le.trans hr) (by positivity) (by positivity)
    have hdiff := exp_distance (hleft q.1) (hright q.1)
    have he : (q.1.val:ℝ)*(w.1.val*α+w.2.val*β) - (q.1.val:ℝ)*α/n*(weight m n w:ℝ) =
        -((q.1.val:ℝ)*w.2.val/n)*(m*α-n*β) := by
      simpa only [weight,Nat.cast_add,Nat.cast_mul] using
        mesh_error (m:=m) (i:=w.1.val) (j:=w.2.val) hn α β q.1.val
    rw [he,abs_mul,abs_neg,abs_of_nonneg (by positivity :
      0 ≤ (q.1.val:ℝ)*w.2.val/n)] at hdiff
    have hdist := hdiff.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hmul hδ (abs_nonneg _) (by positivity)) (exp_pos _).le)
    rw [entry,scale_exp ha hb,← mul_assoc,← mul_sub,abs_mul,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (weight m n w:ℝ)^q.2.val)]
    exact mul_le_mul (mul_le_mul (by exact_mod_cast hc q) (weight_bound hm w hd hs _)
      (by positivity) (by positivity)) hdist (abs_nonneg _) (by positivity)
  apply le_trans (sum_size _ _ V (fun q _ => h q))
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,V]
  apply le_of_eq
  ring

end Evaluation


/-! ## Quantitative criterion with separate scalar hypotheses -/

structure Layout where
  R : ℕ
  T : ℕ
  P : ℕ
  K : ℕ
  H : ℕ
  Z : ℕ
  m : ℕ
  n : ℕ
  L : ℝ
  D : ℝ
  B : ℝ
  d : ℝ
  V : ℝ
  E : ℝ
  A : ℝ
  J : ℝ
  npos : 0 < n
  index : m ≤ n
  coprime : Nat.Coprime m n
  left : R ≤ T
  right : T ≤ n
  count : T^2=P*K
  Ddef : D=2*(T:ℝ)*n
  Dmin : 1 ≤ D
  Bdef : B=100*(T:ℝ)*P
  dpos : 0 ≤ d
  dmax : d ≤ 1
  Epos : 0 ≤ E
  Vmin : 1 ≤ V
  Vmax : V ≤ Z
  boxes : (2*Z+1)^(R^2*24)<(H+1)^(P*K)
  amplitudes : (P:ℝ)*K*((H:ℝ)*D^K*exp B) ≤ V
  accuracy : V*P*exp (-L) ≤ E
  exactness : (A+E)*V^24 < 1
  threshold : 0 ≤ A
  derivative : ((K:ℝ)+B)*exp 9 ≤ ((R^2:ℕ):ℝ)
  decay : V*exp (-8*((R^2:ℕ):ℝ)) ≤ J
  extend : J+2*(((R^2:ℕ):ℝ)*(E*D^(R^2)*(1+((R^2:ℕ):ℝ))^(R^2))) < A
  independent : (1+B)^(T^2) * (((T^2:ℕ):ℝ)*(E*D^(T^2)*(1+((T^2:ℕ):ℝ))^(T^2))) < d^(T^2)

namespace Layout

variable (p : Layout)

lemma Bpos : 0 ≤ p.B := by rw [p.Bdef];positivity

lemma mesh (r : ℕ) (h : r ≤ p.T) : 2*(r:ℝ)*p.n ≤ p.D := by
  rw [p.Ddef];gcongr

lemma frequencies {α : ℝ} (hα : p.d ≤ α) (hu : α ≤ 50) (i : Fin p.P) :
    0 ≤ freq α p.D p.n i ∧ freq α p.D p.n i ≤ p.B := by
  have ha := p.dpos.trans hα
  have hn := p.npos
  have hi : (i.val:ℝ) ≤ p.P := by exact_mod_cast i.isLt.le
  rw [freq,p.Ddef,p.Bdef]
  refine ⟨by positivity,?_⟩
  rw [show (i.val:ℝ)*α/p.n*(2*p.T*p.n) = 2*p.T*(i.val:ℝ)*α by
    have hh : (p.n:ℝ) ≠ 0 := by positivity
    field_simp]
  have hh := mul_le_mul hi hu ha (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg p.T : (0:ℝ) ≤ p.T)]

lemma distances {α : ℝ} (hα : p.d ≤ α) (i j : Fin p.P) (hij : i≠j) :
    p.d ≤ |freq α p.D p.n i-freq α p.D p.n j| := by
  have hp := p.dpos.trans hα
  have hn : (p.n:ℝ) ≠ 0 := by exact_mod_cast p.npos.ne'
  have ht : 0 < p.T := by
    by_contra! h
    have hd := p.Dmin
    rw [p.Ddef,show p.T=0 by omega] at hd
    norm_num at hd
  have hi : (1:ℤ) ≤ |(i.val:ℤ)-j.val| := by
    have := abs_pos.mpr (show (i.val:ℤ)-j.val ≠ 0 by omega)
    omega
  have hr : (1:ℝ) ≤ |(i.val:ℝ)-j.val| := by exact_mod_cast hi
  have he : freq α p.D p.n i-freq α p.D p.n j =
      (((i.val:ℝ)-j.val)*(2*p.T))*α := by
    rw [freq,freq,p.Ddef];field_simp
  rw [he,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*p.T)]
  have ht' : (1:ℝ) ≤ 2*p.T := by exact_mod_cast (show 1 ≤ 2*p.T by omega)
  exact hα.trans (le_mul_of_one_le_left hp (one_le_mul_of_one_le_of_one_le hr ht'))

lemma approximate {I : Type} (a b : I → ℝ) (z : I)
    {α β : ℝ} (ha : a z=exp α) (hb : b z=exp β)
    (hα : p.d ≤ α) (hα' : α ≤ 50) (hβ : β ≤ 50)
    (hδ : |p.m*α-p.n*β| ≤ exp (-p.L))
    (c : Fin p.P × Fin p.K → ℤ) (hc : ∀ q, |c q| ≤ p.H)
    {r : ℕ} (hr : r ≤ p.T) (w : Pad r) :
    |evaluate a b p.m p.n c w z - poly (freq α p.D p.n) (scaled p.D c)
      0 (sample p.m p.n p.D w)| ≤ p.E := by
  have h₁ (l : Fin p.P) : (l.val:ℝ)*(w.1.val*α+w.2.val*β) ≤ p.B := by
    have ha : (w.1.val:ℝ) ≤ p.T := by exact_mod_cast w.1.isLt.le.trans hr
    have hb : (w.2.val:ℝ) ≤ p.T := by exact_mod_cast w.2.isLt.le.trans hr
    have hl : (l.val:ℝ) ≤ p.P := by exact_mod_cast l.isLt.le
    have h : (w.1.val:ℝ)*α+w.2.val*β ≤ 100*p.T := by
      linarith only [ha,hb,mul_le_mul_of_nonneg_left hα' (Nat.cast_nonneg w.1.val),
        mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg w.2.val)]
    rw [p.Bdef,mul_comm (100*(p.T:ℝ))]
    exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ l.val)).trans
      (mul_le_mul_of_nonneg_right hl (by positivity))
  have h₂ (l : Fin p.P) : (l.val:ℝ)*α/p.n*(weight p.m p.n w:ℝ) ≤ p.B := by
    have hh : (weight p.m p.n w:ℝ) ≤ p.D :=
      le_trans (by exact_mod_cast weight_le p.index w) (p.mesh r hr)
    have hp := p.dpos.trans hα
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (p.frequencies hα hα' l).2
  refine (distance_at a b z ha hb p.index p.npos (hr.trans p.right) p.Dmin
    (p.mesh _ hr) hδ c hc w h₁ h₂).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p.amplitudes
    (Nat.cast_nonneg _)) (exp_pos _).le).trans p.accuracy


set_option maxHeartbeats 1400000 in
theorem lower {I : Type} [Fintype I] (S : Subring (I → ℝ)) (hs : DiscreteNorm S)
    (deg : Fintype.card I ≤ 24)
    (a b : I → ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (hua : ∀ i, |a i| ≤ exp 50) (hub : ∀ i, |b i| ≤ exp 50)
    (z : I) (α β : ℝ) (hea : a z=exp α) (heb : b z=exp β)
    (hα : p.d ≤ α) (hα' : α ≤ 50) (hβ : β ≤ 50) :
    exp (-p.L) < |p.m*α-p.n*β| := by
  by_contra! hδ
  have hd := p.Dmin
  have hd' : 0 < p.D := by linarith
  have hb0 := p.Bpos
  have hB (r : ℕ) (hr : r ≤ p.T) : 100*(r:ℝ)*p.P ≤ p.B := by rw [p.Bdef];gcongr
  have hcard : (2*p.Z+1)^(p.R^2*Fintype.card I)<(p.H+1)^(p.P*p.K) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ deg)) p.boxes
  obtain ⟨c,hc₀,hc,he⟩ := small_relations (K:=p.K) S hs a b ha hb hua hub ⟨z⟩ p.index
    p.Dmin (p.mesh p.R p.left) (hB p.R p.left) p.H p.Z (p.amplitudes.trans p.Vmax) hcard
  let s := grid p.m p.n p.R p.D
  let g := grid p.m p.n p.T p.D
  let y := poly (freq α p.D p.n) (scaled p.D c)
  have hdist {r : ℕ} (hr : r ≤ p.T) (w : Pad r) := p.approximate a b z hea heb hα hα' hβ hδ c hc hr w
  have hsmall : ∀ x ∈ s, |y 0 x| ≤ p.E := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    simpa only [he w z,zero_sub,abs_neg] using hdist p.left w
  have hall : ∀ x ∈ g, |y 0 x| ≤ p.E ∨ p.A ≤ |y 0 x| := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    have h := hdist (le_refl p.T) w
    let f := evaluate a b p.m p.n c w
    have hu (i : I) : |f i| ≤ p.V := by
      unfold f
      rw [evaluate_apply]
      exact (table_bound p.index w hd (p.mesh p.T le_rfl) (hB _ le_rfl) i (hua i) (hub i)
        (fun q => (c q:ℝ)) (H:=(p.H:ℝ)) (fun q => by exact_mod_cast hc q)).trans p.amplitudes
    apply Or.symm
    by_cases hh : p.A ≤ |y 0 (sample p.m p.n p.D w)|
    · exact .inl hh
    right
    have ht : |f z| ≤ p.A+p.E := by
      have hv := abs_sub_abs_le_abs_sub (f z) (y 0 (sample p.m p.n p.D w))
      have he' := hv.trans h
      linarith only [hh,he']
    have hf : f=0 := force_zero hs (evaluate_mem ha hb _ _ _ _) z p.Vmin hu
      (lt_of_le_of_lt (mul_le_mul ht (pow_le_pow_right₀ p.Vmin deg) (pow_nonneg (le_trans zero_le_one p.Vmin) _)
        (by exact add_nonneg p.threshold p.Epos)) p.exactness)
    change |f z-y 0 (sample p.m p.n p.D w)| ≤ p.E at h
    simpa only [hf,Pi.zero_apply,zero_sub,abs_neg] using h
  have hg : g.card=p.T^2 := grid_card p.coprime p.right hd'
  have hsc : s.card=p.R^2 := grid_card p.coprime (p.left.trans p.right) hd'
  have hh : ∀ x ∈ Icc (0:ℝ) 1, |y s.card x| ≤ p.J*(s.card.factorial:ℝ) := by
    intro x hx
    have hf (i : Fin p.P) : |freq α p.D p.n i| ≤ p.B := by
      have h := p.frequencies hα hα' i
      rw [abs_of_nonneg h.1];exact h.2
    have ht := poly_bound _ _ hb0 (by positivity : 0 ≤ (p.H:ℝ)*p.D^p.K) hf
      (scaled_le hd hc) x hx s.card
    rw [Fintype.card_fin] at ht
    refine ht.trans ?_
    have hd1 := factorial_bound (by positivity : 0 ≤ (p.K:ℝ)+p.B) p.derivative
    rw [hsc]
    exact (mul_le_mul p.amplitudes hd1 (by positivity) (le_trans zero_le_one p.Vmin)).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right p.decay (Nat.cast_nonneg _)))
  have hc' := propagation (freq α p.D p.n) (scaled p.D c) s g hb0 p.dpos p.dmax
    (p.frequencies hα hα') (p.distances hα) (scaled_gt hd) (scaled_ne hd hc₀)
    (by rw [hg,Fintype.card_fin,p.count]) (grid_subset p.left _)
    (in_grid p.index hd' (p.mesh p.T le_rfl)) hd (separated_grid _ _ _ hd') p.Epos
    hsmall hh hall (by rw [hsc];exact p.extend)
  rw [hg] at hc'
  exact p.independent.not_ge hc'

end Layout


/-! ## A choice of parameters for degree at most 24 -/

lemma nine_exp : exp 9 ≤ 10000 := by
  have h : exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
  have hh := pow_le_pow_left₀ (exp_pos _).le h 9
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith only [hh]

lemma exp_hundred : (10:ℝ)^29 ≤ exp 100 := by
  have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 100
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith only [h]

def side (t : ℕ) := 10^13*t
def levels (t : ℕ) := 10^6*t
def powers (t : ℕ) := 64*10^20*t

lemma count_eq (t : ℕ) : (8*side t)^2=levels t * powers t := by
  unfold side levels powers
  ring

lemma side_large {t : ℕ} (ht : 100 ≤ t) :
    10^6 ≤ ((side t^2:ℕ):ℝ) := by
  have hh : (10:ℕ)^6 ≤ side t^2 := by
    have hx : 10^3 ≤ side t := by unfold side;omega
    exact (show (10:ℕ)^6=(10^3)^2 by norm_num).le.trans (Nat.pow_le_pow_left hx 2)
  exact_mod_cast hh

lemma card_upper {t : ℕ} (ht : 100 ≤ t) :
    1+(((8*side t)^2:ℕ):ℝ) ≤ exp (2*t) := by
  have h₁ := Real.pow_div_factorial_le_exp (x:=(t:ℝ)) (Nat.cast_nonneg t : (0:ℝ) ≤ t) 2
  have h₂ : (10:ℝ)^29 ≤ exp t :=
    exp_hundred.trans (Real.exp_le_exp.mpr (by exact_mod_cast ht))
  have h₃ := mul_le_mul h₂ h₁ (by positivity) (exp_pos _).le
  rw [← exp_add,← two_mul] at h₃
  norm_num [Nat.factorial] at h₃
  unfold side
  push_cast
  have hh : (100:ℝ) ≤ t := by exact_mod_cast ht
  nlinarith only [h₃,pow_le_pow_left₀ (by norm_num) hh 2]


lemma width_upper {t n : ℕ} (ht : 100 ≤ t) (hn : (n:ℝ) ≤ exp t) :
    2*((8*side t:ℕ):ℝ)*n ≤ exp (2*t) := by
  have ha : (50:ℝ) ≤ t/2 := by linarith [show (100:ℝ) ≤ t by exact_mod_cast ht]
  have hb := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 50
  rw [← exp_nat_mul] at hb
  norm_num at hb
  have hc := hb.trans (exp_le_exp.mpr ha)
  have hd : (t:ℝ)/2 ≤ exp (t/2) := by linarith [Real.add_one_le_exp ((t:ℝ)/2)]
  have h := mul_le_mul hc hd (by positivity) (exp_pos _).le
  rw [← exp_add,add_halves] at h
  have he : 2*((8*side t:ℕ):ℝ) ≤ exp t := by
    unfold side
    push_cast
    linarith only [h,(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  rw [two_mul (t:ℝ),exp_add]
  exact mul_le_mul he hn (by positivity) (exp_pos _).le

lemma count_box (M N : ℕ) (hm : 10^6 ≤ (M:ℝ)) (hn : N=64*M) :
    (2*⌈exp ((M:ℝ)/700)⌉₊+1)^(M*24)<(⌊exp ((M:ℝ)/1000)⌋₊+1)^N := by
  let z := ⌈exp ((M:ℝ)/700)⌉₊
  let h := ⌊exp ((M:ℝ)/1000)⌋₊
  have hz : (z:ℝ) < exp ((M:ℝ)/700)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hh : exp ((M:ℝ)/1000)<(h:ℝ)+1 := Nat.lt_floor_add_one _
  have h₀ : (2:ℝ)*z+1 ≤ exp ((M:ℝ)/500) := by
    have h₁ : 5 ≤ exp ((M:ℝ)/500-M/700) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have h₂ : 1 ≤ exp ((M:ℝ)/700) := one_le_exp (by positivity)
    have h₃ := mul_le_mul_of_nonneg_right h₁ (exp_pos ((M:ℝ)/700)).le
    rw [← exp_add,sub_add_cancel] at h₃
    linarith
  have ht := pow_le_pow_left₀ (by positivity) h₀ (M*24)
  have hu := pow_le_pow_left₀ (exp_pos _).le hh.le N
  rw [← exp_nat_mul] at ht hu
  have h : ((M*24:ℕ):ℝ)*((M:ℝ)/500) < (N:ℝ)*((M:ℝ)/1000) := by
    rw [hn]
    push_cast
    nlinarith
  exact_mod_cast lt_of_le_of_lt ht (lt_of_lt_of_le (exp_lt_exp.mpr h) hu)


lemma amplitude_bound {M P K : ℕ} {t D B : ℝ}
    (hM : 10^6*t ≤ M) (hK : t*K=64*(M:ℝ)/10^6)
    (hB : B=(M:ℝ)/12500) (hN : (P:ℝ)*K ≤ exp (2*t))
    (hD : D ≤ exp (2*t)) (hd : 0 ≤ D) :
    (P:ℝ)*K*((⌊exp ((M:ℝ)/1000)⌋₊:ℝ)*D^K*exp B) ≤ exp ((M:ℝ)/700) := by
  calc
    _ ≤ exp (2*t)*(exp ((M:ℝ)/1000)*(exp (2*t))^K*exp B) := by
      gcongr
      exact Nat.floor_le (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
      linarith only [hM,hK,hB,(Nat.cast_nonneg M : (0:ℝ) ≤ M)]

lemma correction {j N : ℕ} {t L D : ℝ}
    (ht : 0 ≤ t) (hj : j ≤ N) (hn : 1 ≤ (N:ℝ)) (hN : 1+(N:ℝ) ≤ exp (2*t))
    (hD : D ≤ exp (2*t)) (hd : 0 ≤ D) :
    (j:ℝ)*(exp (-L/2)*D^j*(1+(j:ℝ))^j) ≤ exp (6*t*N-L/2) := by
  have hh : 1+(j:ℝ) ≤ exp (2*t) :=
    (add_le_add_right (by exact_mod_cast hj : (j:ℝ) ≤ N) 1).trans hN
  have hh' : (j:ℝ) ≤ exp (2*t) := by linarith only [hh]
  have he : 1 ≤ exp (2*t) := one_le_exp (by positivity)
  calc
    _ ≤ exp (2*t)*(exp (-L/2)*exp (2*t)^N*exp (2*t)^N) := by
      have h₁ := (pow_le_pow_left₀ hd hD j).trans (pow_le_pow_right₀ he hj)
      have h₂ := (pow_le_pow_left₀ (by positivity) hh j).trans (pow_le_pow_right₀ he hj)
      gcongr
    _ ≤ _ := by
      simp only [← exp_nat_mul,← exp_add,exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left hn ht]

lemma exact_norm {M : ℕ} (hM : (2:ℝ) ≤ M) {L : ℝ} (hL : 2*(M:ℝ) ≤ L) :
    (exp (-(M:ℝ))+exp (-L/2))*exp ((M:ℝ)/700)^24 < 1 := by
  rw [← exp_nat_mul]
  have hh : exp (-L/2) ≤ exp (-(M:ℝ)) := exp_le_exp.mpr (by linarith only [hL])
  calc
    _ ≤ (exp 1*exp (-(M:ℝ)))*exp ((24:ℕ)*((M:ℝ)/700)) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact le_trans (by linarith only [hh] : _ ≤ 2*exp (-(M:ℝ)))
        (mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos _).le)
    _ < _ := by
      rw [← exp_add,← exp_add,exp_lt_one_iff]
      push_cast
      linarith only [hM,hL]

lemma derivative_budget {M K : ℕ} {B t : ℝ} (ht : 100 ≤ t)
    (hK : t*K=64*(M:ℝ)/10^6) (hB : B=(M:ℝ)/12500) :
    ((K:ℝ)+B)*exp 9 ≤ M := by
  have hb : 0 ≤ B := by rw [hB];positivity
  have hk := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg K)
  exact (mul_le_mul_of_nonneg_left nine_exp (by positivity : (0:ℝ) ≤ K+B)).trans
    (by linarith only [hk,hK,hB,(Nat.cast_nonneg M : (0:ℝ) ≤ M)])

lemma two_errors {t L D : ℝ} {M N : ℕ}
    (ht : 100 ≤ t) (hm : 10^6*t ≤ M) (hn : N=64*M)
    (he : 1+(N:ℝ) ≤ exp (2*t)) (hd : 0 ≤ D) (hD : D ≤ exp (2*t))
    (hL : (2000+20*t)*N ≤ L/10) :
    exp (-7*(M:ℝ)) + 2*((M:ℝ)*(exp (-L/2)*D^M*(1+(M:ℝ))^M)) < exp (-(M:ℝ)) ∧
    ∀ B : ℝ, 0 ≤ B → B ≤ N →
      (1+B)^N*((N:ℝ)*(exp (-L/2)*D^N*(1+(N:ℝ))^N)) < exp (-1200)^N := by
  have ht0 : 0 ≤ t := by linarith
  have hm1 : 1 ≤ (M:ℝ) := by linarith
  have hmn : M ≤ N := by omega
  have hn1 : 1 ≤ (N:ℝ) := hm1.trans (by exact_mod_cast hmn)
  have hnm : (N:ℝ)=64*M := by exact_mod_cast hn
  have htn := mul_le_mul_of_nonneg_left hn1 ht0
  have hc {j : ℕ} (hj : j ≤ N) := correction (L:=L) ht0 hj hn1 he hD hd
  constructor
  · have hu := (hc hmn).trans (exp_le_exp.mpr
      (by linarith only [hL,htn,ht,hm1,hnm] : 6*t*N-L/2 ≤ -7*(M:ℝ)))
    have hh : 3 < exp (6*(M:ℝ)) := by linarith [Real.add_one_le_exp (6*(M:ℝ))]
    have hh' := mul_lt_mul_of_pos_right hh (exp_pos (-7*(M:ℝ)))
    rw [← exp_add,show 6*(M:ℝ)+ -7*M= -(M:ℝ) by ring] at hh'
    linarith only [hu,hh']
  intro B hb hB
  have hh : 1+B ≤ exp (2*t) := le_trans (by linarith) he
  have hu := mul_le_mul (pow_le_pow_left₀ (by positivity) hh N) (hc (le_refl N))
    (by positivity) (by positivity)
  apply lt_of_le_of_lt hu
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_lt_exp]
  linarith only [hL,htn,ht,hn1]

def scalars (t m n : ℕ) (L : ℝ) (ht : 100 ≤ t) (hmn : m ≤ n) (hcop : m.Coprime n)
    (hr : 8*side t ≤ n) (hn : (n:ℝ) ≤ exp t)
    (hL : (2000+20*(t:ℝ))*(((8*side t)^2:ℕ):ℝ) ≤ L/10) : Layout := by
  let R := side t
  let T := 8*R
  let P := levels t
  let K := powers t
  let M := R^2
  let N := T^2
  let D := 2*(T:ℝ)*n
  let B := 100*(T:ℝ)*P
  have ht' : (100:ℝ) ≤ t := by exact_mod_cast ht
  have hr0 : 0 < R := by unfold R side;omega
  have hn0 : 0 < n := by unfold R at hr0;omega
  have hcnt : N=P*K := count_eq t
  have hnm : N=64*M := by unfold N T M;ring
  have hnm' : (N:ℝ)=64*M := by exact_mod_cast hnm
  have hm : 10^6*(t:ℝ) ≤ M := by
    unfold M R side
    push_cast
    nlinarith [sq_nonneg ((t:ℝ)-100)]
  have hm1 : (2:ℝ) ≤ M := by linarith only [hm,ht']
  have htK : (t:ℝ)*K=64*(M:ℝ)/10^6 := by
    unfold M K R side powers
    push_cast
    ring
  have hB : B=(M:ℝ)/12500 := by
    unfold B T M P R levels side
    push_cast
    ring
  have hN : 1+(N:ℝ) ≤ exp (2*(t:ℝ)) := card_upper ht
  have hT : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by unfold T;omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hd : 1 ≤ D := by unfold D;nlinarith
  have hD : D ≤ exp (2*(t:ℝ)) := width_upper ht hn
  have hsum : (P:ℝ)*K ≤ exp (2*(t:ℝ)) := by
    rw [← Nat.cast_mul,← hcnt];linarith
  have hbig : (2000+20*(t:ℝ))*(N:ℝ) ≤ L/10 := hL
  have hpair := two_errors ht' hm hnm hN (by linarith : 0 ≤ D) hD hbig
  have hL' : 2*(M:ℝ) ≤ L := by
    have hh : 0 ≤ (t:ℝ)*N := by positivity
    linarith only [hbig,hnm',hm1,hh]
  refine {
    R:=R,T:=T,P:=P,K:=K,H:=⌊exp ((M:ℝ)/1000)⌋₊,Z:=⌈exp ((M:ℝ)/700)⌉₊,
    m:=m,n:=n,L:=L,D:=D,B:=B,d:=exp (-1200),V:=exp ((M:ℝ)/700),
    E:=exp (-L/2),A:=exp (-(M:ℝ)),J:=exp (-7*(M:ℝ)),
    npos:=hn0,index:=hmn,coprime:=hcop,left:=(by unfold T;omega),
    right:=hr,count:=hcnt,Ddef:=rfl,Dmin:=hd,Bdef:=rfl,
    dpos:=(exp_pos _).le,dmax:=exp_le_one_iff.mpr (by norm_num),Epos:=(exp_pos _).le,
    Vmin:=one_le_exp (by positivity),Vmax:=Nat.le_ceil _,
    boxes:=count_box M (P*K) (side_large ht) (hcnt ▸ hnm),
    amplitudes:=amplitude_bound hm htK hB hsum hD (by linarith),accuracy:=?_,
    exactness:=exact_norm hm1 hL',threshold:=(exp_pos _).le,
    derivative:=derivative_budget ht' htK hB,decay:=?_,extend:=hpair.1,
    independent:=hpair.2 B (by rw [hB];positivity) (by linarith only [hB,hnm',hm1]) }
  · have hp : (P:ℝ) ≤ exp (2*(t:ℝ)) := by
      have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by unfold K powers;omega)
      exact (le_mul_of_one_le_right (by positivity) hk).trans hsum
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
      (exp_pos ((M:ℝ)/700)).le) (exp_pos (-L)).le
    exact hx.trans (by
      rw [← exp_add,← exp_add,exp_le_exp]
      linarith only [hL',hm,ht'])
  rw [← exp_add,exp_le_exp]
  linarith only [hm1]

lemma exp_three : (10:ℝ) ≤ exp 3 := by
  have ht : (5:ℝ)/2 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) ht 3
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith only [hh]

lemma log_large {L : ℝ} (hl : 10^44 ≤ L) : 80 ≤ log L := by
  have h := pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le 80
  rw [← exp_nat_mul] at h
  norm_num at h
  apply (Real.le_log_iff_exp_le (by linarith : 0 < L)).mpr
  linarith only [h,hl]

lemma threshold {L : ℝ} (hl : 10^44 ≤ L) :
    ∃ t : ℕ, 100 ≤ t ∧ 10^31*L ≤ exp t ∧
      (2000+20*(t:ℝ))*(((8*side t)^2:ℕ):ℝ) ≤ L/10 := by
  let z := log L
  let t := 100 + ⌈z⌉₊
  have hz : 80 ≤ z := log_large hl
  have ht : 100 ≤ t := by unfold t;omega
  have ht' : (100:ℝ) ≤ t := by exact_mod_cast ht
  have hpos : 0 < L := by linarith
  have h₀ : exp z=L := Real.exp_log hpos
  have ht4 : (t:ℝ) ≤ 4*z := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ z by linarith)
    unfold t
    push_cast
    linarith only [hh,hz]
  refine ⟨t,ht,?_,?_⟩
  · have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) exp_three 31
    rw [← exp_nat_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_right h₁ hpos.le
    conv_rhs at h₂ => rw [← h₀,← exp_add]
    refine h₂.trans (exp_le_exp.mpr ?_)
    unfold t
    push_cast
    linarith [Nat.le_ceil z]
  let x := exp (z/8)
  have hx : 0 < x := exp_pos _
  have hx8 : x^8=L := by
    unfold x
    rw [← exp_nat_mul,show ((8:ℕ):ℝ)*(z/8)=z by push_cast;ring,h₀]
  have hx0 : 200000 ≤ x := by
    by_contra! h
    have h' := pow_le_pow_left₀ hx.le h.le 8
    linarith only [h',hx8,hl]
  have hx7 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 200000) hx0 7
  have hzx : z^3 ≤ 3072*x := by
    have hh := Real.pow_div_factorial_le_exp (x:=z/8) (by linarith) 3
    norm_num [Nat.factorial] at hh
    unfold x
    linarith only [hh]
  have ht3 : (t:ℝ)^3 ≤ 64*3072*x := by
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ t) ht4 3
    linarith only [hh,hzx]
  have hcard : (((8*side t)^2:ℕ):ℝ) = 64*10^26*(t:ℝ)^2 := by
    unfold side
    push_cast
    ring
  rw [hcard]
  have hxL := mul_le_mul_of_nonneg_right hx7 hx.le
  have h2 := mul_le_mul_of_nonneg_right ht' (sq_nonneg (t:ℝ))
  linarith only [hxL,hx8,hx,ht3,h2]


section UnitBound
variable {I : Type} [Fintype I] {S : Subring (I → ℝ)}

/-- The distinguished coordinate accounts for one of the degree slots. -/
lemma lower_coordinate (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {a : I → ℝ} (ha : a ∈ S) (z : I) (hn : a z ≠ 0) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i, |a i| ≤ exp B) : 1 ≤ |a z| * exp (23*B) := by
  classical
  have h₁ := hs a ha (by intro hh;apply hn;rw [hh];rfl)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  refine le_trans (Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => h i)) ?_
  rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ z),Finset.card_univ,← exp_nat_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show Fintype.card I-1 ≤ 23 by omega)) hb)

lemma unit_gap (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {a : I → ℝ} (ha : a ∈ S) (z : I) (h : ∀ i, |a i| ≤ exp 50)
    {α : ℝ} (hα : 0 < α) (he : a z=exp α) : exp (-1200) ≤ α := by
  by_contra! hsmall
  have h1 : α ≤ 1 := hsmall.le.trans (exp_le_one_iff.mpr (by norm_num))
  have hne : (a-1) z≠0 := by
    change a z - 1 ≠ 0
    rw [he]
    exact sub_ne_zero.mpr (one_lt_exp_iff.mpr hα).ne'
  have hb (i : I) : |(a-1) i| ≤ exp 51 := by
    change |a i-1| ≤ exp 51
    have hh := mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos 50).le
    rw [← exp_add,show (50:ℝ)+1=51 by norm_num] at hh
    linarith only [hh,abs_sub (a i) 1,h i,(show |(1:ℝ)|=1 from abs_one),one_le_exp (by norm_num : (0:ℝ) ≤ 50)]
  have hnorm := lower_coordinate hs deg (S.sub_mem ha S.one_mem) z hne (by norm_num) hb
  change 1 ≤ |a z-1| * exp (23*51) at hnorm
  have hd := exp_distance h1 (by norm_num : (0:ℝ) ≤ 1)
  rw [exp_zero,sub_zero,abs_of_pos hα] at hd
  rw [he] at hnorm
  have ht := hnorm.trans (mul_le_mul_of_nonneg_right
    (hd.trans (mul_le_mul_of_nonneg_left hsmall.le (exp_pos _).le)) (exp_pos _).le)
  rw [← exp_add,← exp_add,one_le_exp_iff] at ht
  norm_num at ht


lemma tiny_index (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {a b : I → ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hua : ∀ i, |a i| ≤ exp 50) (hub : ∀ i, |b i| ≤ exp 50)
    (z : I) {α β : ℝ} (hea : a z=exp α) (heb : b z=exp β)
    (hα : α ≤ 50) (hβ : β ≤ 50) {m n : ℕ} (hm : m ≤ n)
    {L : ℝ} (hl : 2000*((n:ℝ)+1) ≤ L)
    (hne : (m:ℝ)*α - n*β ≠ 0) : exp (-L) < |m*α-n*β| := by
  have ht : (m:ℝ) ≤ n := by exact_mod_cast hm
  have h (i : I) : |(a^m-b^n) i| ≤ exp ((n:ℝ)*50+1) := by
    simp only [Pi.sub_apply,Pi.pow_apply]
    have h₁ := (geometric_bound (hua i) m).trans
      (exp_le_exp.mpr (by linarith only [ht] : (m:ℝ)*50 ≤ n*50))
    have h₂ := geometric_bound (hub i) n
    rw [exp_add]
    apply (abs_sub _ _).trans
    have hh := mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos ((n:ℝ)*50)).le
    linarith only [hh,h₁,h₂]
  have he : (a^m-b^n) z=exp ((m:ℝ)*α)-exp ((n:ℝ)*β) := by
    rw [Pi.sub_apply,Pi.pow_apply,Pi.pow_apply,hea,heb,exp_nat_mul,exp_nat_mul]
  have hne' : (a^m-b^n) z ≠ 0 := by
    rw [he,ne_eq,sub_eq_zero,exp_eq_exp]
    exact sub_ne_zero.mp hne
  have hnorm := lower_coordinate hs deg (S.sub_mem (S.pow_mem ha m) (S.pow_mem hb n))
    z hne' (by positivity) h
  have hx : (m:ℝ)*α ≤ n*50 :=
    (mul_le_mul_of_nonneg_left hα (by positivity)).trans (by linarith)
  have hy : (n:ℝ)*β ≤ n*50 := mul_le_mul_of_nonneg_left hβ (by positivity)
  rw [he] at hnorm
  by_contra! hδ
  have hh := hnorm.trans (mul_le_mul_of_nonneg_right
    ((exp_distance hx hy).trans (mul_le_mul_of_nonneg_left hδ (exp_pos _).le))
    (exp_pos _).le)
  rw [← exp_add,← exp_add,one_le_exp_iff] at hh
  linarith only [hl,hh,(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem primitive (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {a b : I → ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hua : ∀ i, |a i| ≤ exp 50) (hub : ∀ i, |b i| ≤ exp 50)
    (z : I) {α β : ℝ} (hea : a z=exp α) (heb : b z=exp β)
    (hα : 0 < α) (hα' : α ≤ 50) (hβ : β ≤ 50)
    {m n : ℕ} (hm : m ≤ n) (hc : m.Coprime n)
    {L : ℝ} (hl : 10^44 ≤ L) (hn : (n:ℝ) ≤ 10^31*L)
    (hne : (m:ℝ)*α - n*β ≠ 0) : exp (-L) < |m*α-n*β| := by
  obtain ⟨t,ht,hN,hbig⟩ := threshold hl
  by_cases hr : 8*side t ≤ n
  · let p := scalars t m n L ht hm hc hr (hn.trans hN) hbig
    exact p.lower S hs deg a b ha hb hua hub z α β hea heb
      (unit_gap hs deg ha z hua hα hea) hα' hβ
  have hsn : (n:ℝ)+1 ≤ ((8*side t:ℕ):ℝ) := by exact_mod_cast (show n+1 ≤ 8*side t by omega)
  have hsq : (n:ℝ)+1 ≤ (((8*side t)^2:ℕ):ℝ) := by
    push_cast at hsn ⊢
    nlinarith only [hsn,sq_nonneg ((n:ℝ)+1),sq_nonneg ((8:ℝ)*side t-1),
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hs' := mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)
    (Nat.cast_nonneg ((8*side t)^2) : (0:ℝ) ≤ ((8*side t)^2:ℕ))
  exact tiny_index hs deg ha hb hua hub z hea heb hα' hβ hm
    (by linarith only [hs',hbig,hsq,hl]) hne

end UnitBound


/-! ## Removing coprimality, order and sign restrictions -/

section Coefficients

variable {I : Type} {S : Subring (I → ℝ)} {z : I}

/-- Realize both signs of the logarithm by integral elements whose
conjugates satisfy the uniform size bound. -/
def Admissible (S : Subring (I → ℝ)) (z : I) (α : ℝ) : Prop :=
  ∀ γ : ℝ, γ=α ∨ γ= -α → ∃ a ∈ S, (∀ i, |a i| ≤ exp 50) ∧ a z=exp γ

lemma Admissible.neg {α : ℝ} (h : Admissible S z α) : Admissible S z (-α) := by
  intro γ hγ
  rw [neg_neg] at hγ
  exact h γ hγ.symm

lemma Admissible.upper {α : ℝ} (h : Admissible S z α) : α ≤ 50 := by
  obtain ⟨a,_,ha,he⟩ := h α (.inl rfl)
  exact exp_le_exp.mp (he ▸ ((le_abs_self _).trans (ha z)))

variable [Fintype I]

lemma Admissible.gap {α : ℝ} (h : Admissible S z α)
    (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24) (hne : α ≠ 0) :
    exp (-1200) ≤ |α| := by
  obtain ⟨a,ha,hu,he⟩ := h |α| (abs_choice α)
  exact unit_gap hs deg ha z hu (abs_pos.mpr hne) he

lemma ordered_positive (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {α β : ℝ} (ha : Admissible S z α) (hb : Admissible S z β)
    (hpos : 0 < α) {m n : ℕ} (hm : m ≤ n)
    {L : ℝ} (hl : 10^44 ≤ L) (hn : (n:ℝ) ≤ 10^31*L)
    (hne : (m:ℝ)*α - n*β ≠ 0) : exp (-L) < |m*α-n*β| := by
  have hn0 : 0 < n := by
    by_contra! ht
    have hm0 : m=0 := by omega
    simp [hm0,show n=0 by omega] at hne
  let g := m.gcd n
  let i := m/g
  let j := n/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn0
  have h₁ : g*i=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : g*j=n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hij : i ≤ j := Nat.div_le_div_right hm
  have hc : i.Coprime j := Nat.coprime_div_gcd_div_gcd hg
  have ht : (m:ℝ)*α-n*β=(g:ℝ)*((i:ℝ)*α-j*β) := by
    rw [mul_sub,← mul_assoc,← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,h₁,h₂]
  rw [ht] at hne ⊢
  obtain ⟨a,ha',hu,he⟩ := ha _ (.inl rfl)
  obtain ⟨b,hb',hv,hf⟩ := hb _ (.inl rfl)
  have hsmall : (j:ℝ) ≤ 10^31*L := le_trans
    (by exact_mod_cast (show j ≤ n from Nat.div_le_self n g)) hn
  have hlb := primitive hs deg ha' hb' hu hv z he hf hpos ha.upper hb.upper
    hij hc hl hsmall (right_ne_zero_of_mul hne)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg g : (0:ℝ) ≤ g)]
  exact hlb.trans_le (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hg))

lemma ordered (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {α β : ℝ} (ha : Admissible S z α) (hb : Admissible S z β)
    {m n : ℕ} (hm : m ≤ n) {L : ℝ} (hl : 10^44 ≤ L) (hn : (n:ℝ) ≤ 10^31*L)
    (hne : (m:ℝ)*α - n*β ≠ 0) : exp (-L) < |m*α-n*β| := by
  rcases lt_trichotomy 0 α with h|h|h
  · exact ordered_positive hs deg ha hb h hm hl hn hne
  · subst α
    rw [mul_zero,zero_sub] at hne ⊢
    have hn0 : (n:ℝ) ≠ 0 := left_ne_zero_of_mul (neg_ne_zero.mp hne)
    have hβ : β ≠ 0 := right_ne_zero_of_mul (neg_ne_zero.mp hne)
    rw [abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hh : 1 ≤ (n:ℝ) := by
      have : n ≠ 0 := by exact_mod_cast hn0
      exact_mod_cast (show 1 ≤ n by omega)
    exact (exp_lt_exp.mpr (by linarith : -L < -1200)).trans_le
      ((hb.gap hs deg hβ).trans (le_mul_of_one_le_left (abs_nonneg _) hh))
  · have ht := ordered_positive hs deg ha.neg hb.neg (neg_pos.mpr h) hm hl hn
      (by rw [show (m:ℝ)*(-α)-n*(-β)= -(m*α-n*β) by ring];exact neg_ne_zero.mpr hne)
    rwa [show (m:ℝ)*(-α)-n*(-β)= -(m*α-n*β) by ring,abs_neg] at ht

omit [Fintype I] in
lemma sign_change {α : ℝ} (ha : Admissible S z α) (m : ℤ) :
    ∃ a : ℝ, Admissible S z a ∧ (m:ℝ)*α=(m.natAbs:ℝ)*a := by
  by_cases h : 0 ≤ m
  · exact ⟨α,ha,by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast h : (0:ℝ) ≤ m)]⟩
  exact ⟨-α,ha.neg,by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_neg (by exact_mod_cast not_le.mp h : (m:ℝ) < 0)];ring⟩

theorem two_logs (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {α β : ℝ} (ha : Admissible S z α) (hb : Admissible S z β)
    {L : ℝ} (hl : 10^44 ≤ L) (m n : ℤ)
    (hm : |(m:ℝ)| ≤ 10^31*L) (hn : |(n:ℝ)| ≤ 10^31*L)
    (hne : (m:ℝ)*α+n*β ≠ 0) : exp (-L) < |m*α+n*β| := by
  obtain ⟨a,h₁,he⟩ := sign_change ha m
  obtain ⟨b,h₂,hf⟩ := sign_change hb n
  rw [he,hf,← sub_neg_eq_add,← mul_neg] at hne ⊢
  rcases le_total m.natAbs n.natAbs with h|h
  · exact ordered hs deg h₁ h₂.neg h hl (by simpa using hn) hne
  rw [abs_sub_comm]
  exact ordered hs deg h₂.neg h₁ h hl (by simpa using hm)
    (sub_ne_zero.mpr (sub_ne_zero.mp hne).symm)

end Coefficients


/-! ## Specialization to algebraic integers

Only elements all of whose images are real are needed. The norm
argument itself is in the full complex embedding set.
-/
section NumberFields

variable (K : Type) [Field K] [CharZero K]

abbrev Emb (K : Type) [Field K] [CharZero K] := K →ₐ[ℚ] ℂ

def images : Subring (Emb K → ℝ) where
  carrier := {v | ∃ x : K, IsIntegral ℤ x ∧ ∀ σ : Emb K, σ x=(v σ:ℂ)}
  zero_mem' := ⟨0,isIntegral_zero,by simp⟩
  one_mem' := ⟨1,isIntegral_one,by simp⟩
  add_mem' := by
    rintro a b ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x+y,hx.add hy,fun σ => by simp [he,hf]⟩
  mul_mem' := by
    rintro a b ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x*y,hx.mul hy,fun σ => by simp [he,hf]⟩
  neg_mem' := by
    rintro a ⟨x,hx,he⟩
    exact ⟨-x,hx.neg,fun σ => by simp [he]⟩

variable [FiniteDimensional ℚ K]
open scoped Classical

lemma images_discrete : DiscreteNorm (images K) := by
  rintro a ⟨x,hx,he⟩ ha
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply ha
    ext σ
    simpa using (he σ).symm
  have hint : IsIntegral ℤ (Algebra.norm ℚ x) := Algebra.isIntegral_norm ℚ hx
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact Algebra.norm_ne_zero_iff.mpr hx0 hz.symm
  have hprod : (z:ℂ) = ∏ σ : Emb K, (a σ:ℂ) := by
    have hh := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    rw [← hz,← IsScalarTower.algebraMap_apply] at hh
    simpa [he] using hh
  have hn := congrArg (fun u : ℂ => ‖u‖) hprod
  simp only [Complex.norm_intCast,norm_prod,Complex.norm_real,Real.norm_eq_abs] at hn
  have h : (1:ℤ) ≤ |z| := by have := abs_pos.mpr hz0;omega
  rw [← hn]
  exact_mod_cast h

omit [FiniteDimensional ℚ K] in
lemma image_ratio (x y : K) (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y⁻¹)
    (A B : Emb K → ℝ) (ha : ∀ σ, σ x=(A σ:ℂ)) (hb : ∀ σ, σ y=(B σ:ℂ))
    (hA : ∀ σ, |A σ| ≤ exp 25) (hB : ∀ σ, exp (-25) ≤ |B σ|)
    (s : Emb K) (ha0 : A s ≠ 0) :
    ∃ a ∈ images K, (∀ i, |a i| ≤ exp 50) ∧
      a s=exp (log |A s|-log |B s|) := by
  let v := fun i => A i/B i
  have hv : v ∈ images K := by
    refine ⟨x*y⁻¹,hx.mul hy,fun i => ?_⟩
    simp [ha,hb,v,div_eq_mul_inv]
  have hu (i : Emb K) : |v i| ≤ exp 50 := by
    rw [show v i=A i/B i from rfl,abs_div]
    have hp := (exp_pos _).trans_le (hB i)
    rw [div_le_iff₀ hp]
    exact (hA i).trans (le_trans
      (show exp 25 ≤ exp 50*exp (-25) by rw [← exp_add];norm_num)
      (mul_le_mul_of_nonneg_left (hB i) (exp_pos _).le))
  have he : exp (log |A s|-log |B s|)=|v s| := by
    rw [exp_sub,exp_log (abs_pos.mpr ha0),exp_log ((exp_pos _).trans_le (hB s))]
    exact (abs_div _ _).symm
  rcases abs_choice (v s) with hl|hl
  · exact ⟨v,hv,hu,(he.trans hl).symm⟩
  refine ⟨-v,(images K).neg_mem hv,?_,(he.trans hl).symm⟩
  intro i
  simpa using hu i

omit [FiniteDimensional ℚ K] in
lemma ratios (x y : K)
    (hx : IsIntegral ℤ x) (hx' : IsIntegral ℤ x⁻¹)
    (hy : IsIntegral ℤ y) (hy' : IsIntegral ℤ y⁻¹)
    (A B : Emb K → ℝ) (ha : ∀ σ, σ x=(A σ:ℂ)) (hb : ∀ σ, σ y=(B σ:ℂ))
    (hA : ∀ σ, exp (-25) ≤ |A σ| ∧ |A σ| ≤ exp 25)
    (hB : ∀ σ, exp (-25) ≤ |B σ| ∧ |B σ| ≤ exp 25) (s : Emb K) :
    Admissible (images K) s (log |A s|-log |B s|) := by
  rintro γ (rfl|rfl)
  · exact image_ratio K x y hx hy' A B ha hb (fun i => (hA i).2) (fun i => (hB i).1) s
      (abs_pos.mp ((exp_pos _).trans_le (hA s).1))
  rw [neg_sub]
  exact image_ratio K y x hy hx' B A hb ha (fun i => (hB i).2) (fun i => (hA i).1) s
    (abs_pos.mp ((exp_pos _).trans_le (hB s).1))

end NumberFields


section Statement
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

lemma real_member (u : K) (hu : IsIntegral ℤ u) :
    (fun σ : Emb K => (σ u).re) ∈ images K := by
  refine ⟨u,hu,?_⟩
  intro σ
  have h := NumberField.IsTotallyReal.complexEmbedding_isReal σ.toRingHom
  exact (h.coe_embedding_apply u).symm

lemma norm_real (σ : Emb K) (u : K) : ‖σ u‖ = |(σ u).re| := by
  have h := NumberField.IsTotallyReal.complexEmbedding_isReal σ.toRingHom
  have he : σ u=(((σ u).re:ℝ):ℂ) := (h.coe_embedding_apply u).symm
  conv_lhs => rw [he]
  exact Complex.norm_real _

lemma signed_image (σ : Emb K) (u : K) (hu : IsIntegral ℤ u)
    (hs : ∀ τ : Emb K, ‖τ u‖ ≤ exp 50) :
    ∃ a ∈ images K, (∀ i, |a i| ≤ exp 50) ∧ a σ=‖σ u‖ := by
  let a := fun τ : Emb K => (τ u).re
  have hh (τ : Emb K) : |a τ| ≤ exp 50 := (norm_real τ u).symm.le.trans (hs τ)
  have ha : a ∈ images K := real_member u hu
  rw [norm_real]
  rcases abs_choice (a σ) with h|h
  · exact ⟨a,ha,hh,h.symm⟩
  exact ⟨-a,(images K).neg_mem ha,fun i => by simpa using hh i,h.symm⟩

lemma unit_admissible (σ : Emb K) (u : K) (hu : IsIntegral ℤ u) (hui : IsIntegral ℤ u⁻¹)
    (hs : ∀ τ : Emb K, exp (-50) ≤ ‖τ u‖ ∧ ‖τ u‖ ≤ exp 50) :
    Admissible (images K) σ (log ‖σ u‖) := by
  have hp : 0 < ‖σ u‖ := (exp_pos _).trans_le (hs σ).1
  rintro γ (rfl|rfl)
  · rw [exp_log hp]
    exact signed_image σ u hu (fun τ => (hs τ).2)
  rw [exp_neg,exp_log hp,← norm_inv,← map_inv₀]
  apply signed_image σ u⁻¹ hui
  intro τ
  rw [map_inv₀,norm_inv]
  have ht := (hs τ).1
  rw [exp_neg] at ht
  simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (by positivity) ht

/-- A fully explicit bound for a nonzero linear form in two logarithms.
The hypotheses on u and v say they are algebraic integer units whose
conjugates and inverses have absolute value at most exp(50). -/
theorem unit_log_bound (hK : Module.finrank ℚ K ≤ 24)
    (σ : K →ₐ[ℚ] ℂ) (u v : K)
    (hu : IsIntegral ℤ u) (hui : IsIntegral ℤ u⁻¹)
    (hv : IsIntegral ℤ v) (hvi : IsIntegral ℤ v⁻¹)
    (hs : ∀ τ : K →ₐ[ℚ] ℂ, exp (-50) ≤ ‖τ u‖ ∧ ‖τ u‖ ≤ exp 50)
    (ht : ∀ τ : K →ₐ[ℚ] ℂ, exp (-50) ≤ ‖τ v‖ ∧ ‖τ v‖ ≤ exp 50)
    (L : ℝ) (hL : 10^44 ≤ L) (m n : ℤ)
    (hm : |(m:ℝ)| ≤ 10^31*L) (hn : |(n:ℝ)| ≤ 10^31*L)
    (hne : (m:ℝ)*log ‖σ u‖+(n:ℝ)*log ‖σ v‖ ≠ 0) :
    exp (-L) < |(m:ℝ)*log ‖σ u‖+(n:ℝ)*log ‖σ v‖| := by
  have hcard : Fintype.card (Emb K) ≤ 24 := by
    rw [← Nat.card_eq_fintype_card]
    exact (card_algHom_le_finrank ℚ K ℂ).trans hK
  exact two_logs (images_discrete K) hcard (unit_admissible σ u hu hui hs)
    (unit_admissible σ v hv hvi ht) hL m n hm hn hne

end Statement


/-! ## Working in the field generated by two real roots -/

section Pair
open IntermediateField
open scoped Classical

abbrev PairField (x y : ℝ) := IntermediateField.adjoin ℚ ({x,y} : Set ℝ)

def chosen (x y : ℝ) : Emb (PairField x y) :=
  Complex.ofRealHom.toRatAlgHom.comp (PairField x y).val

lemma chosen_val (x y : ℝ) (z : PairField x y) : chosen x y z = ((z:ℝ):ℂ) := rfl

lemma pair_card (x y : ℝ) [FiniteDimensional ℚ (PairField x y)]
    (s : Finset ℂ) (hs : s.card ≤ 4)
    (h₁ : ∀ τ : Emb (PairField x y), τ (AdjoinPair.gen₁ ℚ x y) ∈ s)
    (h₂ : ∀ τ : Emb (PairField x y), τ (AdjoinPair.gen₂ ℚ x y) ∈ s) :
    Fintype.card (Emb (PairField x y)) ≤ 24 := by
  let f : Emb (PairField x y) → s × s := fun τ =>
    (⟨_,h₁ τ⟩,⟨_,h₂ τ⟩)
  have hf : Function.Injective f := by
    intro σ τ he
    have ha : σ (AdjoinPair.gen₁ ℚ x y)=τ (AdjoinPair.gen₁ ℚ x y) :=
      congrArg (fun t : s × s => t.1.val) he
    have hb : σ (AdjoinPair.gen₂ ℚ x y)=τ (AdjoinPair.gen₂ ℚ x y) :=
      congrArg (fun t : s × s => t.2.val) he
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h|h
    · subst z
      exact ha
    have h' := Set.mem_singleton_iff.mp h
    subst z
    exact hb
  refine (Fintype.card_le_of_injective f hf).trans ?_
  rw [Fintype.card_prod,Fintype.card_coe]
  nlinarith

open Polynomial

lemma cubic_integer {R : Type} [CommRing R] [Algebra ℤ R] (x : R)
    (a b c : ℤ) (h : x^3+a*x^2+b*x+c=0) : IsIntegral ℤ x := by
  refine ⟨X^3+C a*X^2+C b*X+C c,by monicity <;> decide,?_⟩
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
  simpa using h

lemma quartic_integer {R : Type} [CommRing R] [Algebra ℤ R] (x : R)
    (a b c d : ℤ) (h : x^4+a*x^3+b*x^2+c*x+d=0) : IsIntegral ℤ x := by
  refine ⟨X^4+C a*X^3+C b*X^2+C c*X+C d,by monicity <;> decide,?_⟩
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
  simpa using h

end Pair


/-! ## Certified fixed-point intervals with integer endpoints -/
namespace Boxes

def scale : ℤ := 10^240

lemma scale_pos : 0 < (scale:ℝ) := by
  have h : 0 < scale := by unfold scale;positivity
  exact_mod_cast h

structure Box where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

def Holds (p : Box) (x : ℝ) : Prop :=
  (p.lo:ℝ) ≤ scale*x ∧ (scale:ℝ)*x ≤ p.hi

def cint (a : ℤ) : Box := ⟨a*scale,a*scale⟩
def plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def minus (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def opp (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def quot (a : Box) (n : ℤ) : Box := ⟨a.lo/n,-((-a.hi)/n)⟩
def magnitude (a : Box) : Box := if 0 ≤ a.lo then a else opp a

def bounds (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def times (a b : Box) := quot (bounds a b) scale

lemma rounded (a b : ℤ) (hb : 0 < b) :
    ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b < ((a/b:ℤ):ℝ)+1 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hp).mpr
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  apply (div_lt_iff₀ hp).mpr
  have h : a < (a/b+1)*b := by
    rw [add_mul,one_mul]
    have he := Int.emod_add_ediv_mul a b
    have hm := Int.emod_lt_of_pos a hb
    omega
  exact_mod_cast h

lemma divide_box {a : Box} {x : ℝ} (h : (a.lo:ℝ) ≤ x ∧ x ≤ a.hi) {b : ℤ} (hb : 0 < b) :
    ((quot a b).lo:ℝ) ≤ x/b ∧ x/b ≤ (quot a b).hi := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  refine ⟨(rounded a.lo b hb).1.trans (div_le_div_of_nonneg_right h.1 hb'.le),?_⟩
  apply (div_le_div_of_nonneg_right h.2 hb'.le).trans
  have hh := (rounded (-a.hi) b hb).1
  rw [Int.cast_neg,neg_div] at hh
  exact (le_neg.mpr hh : (a.hi:ℝ)/b ≤ -(((-a.hi/b:ℤ)):ℝ)).trans_eq (by simp [quot])

lemma const_ok (n : ℤ) : Holds (cint n) (n:ℝ) := by
  simp [Holds,cint,mul_comm]

lemma add {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (plus a b) (x+y) := by
  unfold Holds plus
  simp only [Int.cast_add,mul_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

lemma sub {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (minus a b) (x-y) := by
  unfold Holds minus
  simp only [Int.cast_sub,mul_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

lemma neg {a : Box} {x : ℝ} (ha : Holds a x) : Holds (opp a) (-x) := by
  simp only [Holds,opp,Int.cast_neg,mul_neg,neg_le_neg_iff]
  exact ⟨ha.2,ha.1⟩

lemma abs_box {a : Box} {x : ℝ} (ha : Holds a x) (hs : 0 ≤ a.lo ∨ a.hi ≤ 0) :
    Holds (magnitude a) |x| := by
  unfold magnitude
  split_ifs with h
  · have hp := (by exact_mod_cast h : (0:ℝ) ≤ a.lo).trans ha.1
    rwa [abs_of_nonneg (nonneg_of_mul_nonneg_right hp scale_pos)]
  have h' : a.hi ≤ 0 := hs.resolve_left h
  have hp := ha.2.trans (by exact_mod_cast h' : (a.hi:ℝ) ≤ 0)
  rw [abs_of_nonpos (nonpos_of_mul_nonpos_right hp scale_pos)]
  exact neg ha

lemma div {a : Box} {x : ℝ} (ha : Holds a x) {n : ℤ} (hn : 0 < n) :
    Holds (quot a n) (x/n) := by
  unfold Holds
  rw [← mul_div_assoc]
  exact divide_box ha hn

lemma corners {l u a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d)
    (hl : l ≤ a*c ∧ l ≤ a*d ∧ l ≤ b*c ∧ l ≤ b*d)
    (hu : a*c ≤ u ∧ a*d ≤ u ∧ b*c ≤ u ∧ b*d ≤ u) :
    l ≤ x*y ∧ x*y ≤ u := by
  have line (v : ℝ) (h₁ : l ≤ v*c) (h₂ : l ≤ v*d) (h₃ : v*c ≤ u) (h₄ : v*d ≤ u) :
      l ≤ v*y ∧ v*y ≤ u := by
    rcases le_total 0 v with h|h
    · exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hc h),(mul_le_mul_of_nonneg_left hd h).trans h₄⟩
    exact ⟨h₂.trans (mul_le_mul_of_nonpos_left hd h),(mul_le_mul_of_nonpos_left hc h).trans h₃⟩
  have h₁ := line a hl.1 hl.2.1 hu.1 hu.2.1
  have h₂ := line b hl.2.2.1 hl.2.2.2 hu.2.2.1 hu.2.2.2
  rcases le_total 0 y with h|h
  · exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_right ha h),
      (mul_le_mul_of_nonneg_right hb h).trans h₂.2⟩
  exact ⟨h₂.1.trans (mul_le_mul_of_nonpos_right hb h),
    (mul_le_mul_of_nonpos_right ha h).trans h₁.2⟩

lemma mul {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (times a b) (x*y) := by
  have h : ((bounds a b).lo:ℝ) ≤ scale*x*(scale*y) ∧
      (scale:ℝ)*x*(scale*y) ≤ (bounds a b).hi := by
    apply corners ha.1 ha.2 hb.1 hb.2
    · norm_cast
      simp [bounds]
    norm_cast
    simp [bounds]
  have hd := divide_box h (by exact_mod_cast scale_pos : 0 < scale)
  rw [show (scale:ℝ)*x*(scale*y)/scale = scale*(x*y) by
    have := scale_pos
    field_simp] at hd
  exact hd


/-! ## The odd logarithm series with downward rounding -/

def series (A B : ℤ) : ℕ → ℤ × ℤ
  | 0 => (scale*A/B,0)
  | k+1 => let x := series A B k
           (x.1*A^2/B^2,x.2+x.1/(2*(k:ℤ)+1))

def partialSum (x : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, x^(2*i+1)/(2*(i:ℝ)+1)

lemma series_ok {A B : ℤ} (hb : 0 < B) (x : ℝ) (he : x=(A:ℝ)/B)
    (hx : 0 ≤ x) (hx' : x ≤ 1/3) (n : ℕ) :
    let p := series A B n
    (p.1:ℝ) ≤ scale*x^(2*n+1) ∧ scale*x^(2*n+1) ≤ (p.1:ℝ)+2 ∧
    (p.2:ℝ) ≤ scale*partialSum x n ∧ scale*partialSum x n ≤ (p.2:ℝ)+3*n := by
  have hx2 : x^2 ≤ 1/9 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x+1/3) (by linarith : x-1/3 ≤ 0)]
  induction n with
  | zero =>
    have h := rounded (scale*A) B hb
    rw [Int.cast_mul,mul_div_assoc,← he] at h
    simp only [series,partialSum,Finset.range_zero,Finset.sum_empty,Int.cast_zero,
      Nat.cast_zero,mul_zero,zero_add,pow_one,le_refl,and_true]
    exact ⟨h.1,by linarith only [h.2]⟩
  | succ n ih =>
    let a := (series A B n).1
    let b := (series A B n).2
    have h₁ := rounded (a*A^2) (B^2) (by positivity)
    rw [Int.cast_mul,Int.cast_pow,Int.cast_pow,mul_div_assoc,← div_pow,← he] at h₁
    have h₂ := rounded a (2*(n:ℤ)+1) (by omega)
    rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] at h₂
    have h₃ : (a:ℝ)*x^2 ≤ scale*x^(2*n+1)*x^2 :=
      mul_le_mul_of_nonneg_right ih.1 (sq_nonneg x)
    have h₄ : (scale:ℝ)*x^(2*n+1)*x^2 ≤ ((a:ℝ)+2)*x^2 :=
      mul_le_mul_of_nonneg_right ih.2.1 (sq_nonneg x)
    have hd : 0 < 2*(n:ℝ)+1 := by positivity
    have h₅ := div_le_div_of_nonneg_right ih.1 hd.le
    have h₆ := div_le_div_of_nonneg_right ih.2.1 hd.le
    rw [add_div] at h₆
    have h₇ : (2:ℝ)/(2*n+1) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have hs : partialSum x (n+1) = partialSum x n + x^(2*n+1)/(2*(n:ℝ)+1) :=
      Finset.sum_range_succ _ _
    have hh : series A B (n+1)=(a*A^2/B^2,b+a/(2*(n:ℤ)+1)) := by rw [series]
    dsimp only
    rw [hh,show 2*(n+1)+1=2*n+1+2 by omega,pow_add,← mul_assoc,hs,mul_add,← mul_div_assoc,
      Nat.cast_succ]
    simp only [Int.cast_add]
    refine ⟨h₁.1.trans h₃,?_,?_,?_⟩
    · linarith only [h₁.2,h₄,hx2]
    · exact add_le_add ih.2.2.1 (h₂.1.trans h₅)
    · have hh' : (scale:ℝ)*partialSum x n ≤ (b:ℝ)+3*n := ih.2.2.2
      linarith only [hh',h₂.2,h₆,h₇]

def nearLog (a b : ℤ) : Box :=
  let z := 2*(series (a-b) (a+b) 270).2
  ⟨z,z+1622⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma tail {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/3) :
    (scale:ℝ)*(x^541/(1-x^2)) ≤ 1 := by
  have h₂ : x^2 ≤ 1/9 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x+1/3) (by linarith : x-1/3 ≤ 0)]
  have h₃ : (2:ℝ)*scale ≤ 3^541 := by
    rw [show (541:ℕ)=200+200+141 by decide,pow_add,pow_add]
    norm_num [scale]
  have h₄ := pow_le_pow_left₀ hx ht 541
  rw [div_pow,one_pow] at h₄
  have hh : 2*(scale:ℝ)*x^541 ≤ 1 := by
    apply le_trans (mul_le_mul h₃ h₄ (pow_nonneg hx _) (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) _))
    rw [mul_one_div,div_self (pow_ne_zero 541 (by norm_num : (3:ℝ) ≠ 0))]
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-x^2)]
  linarith only [hh,h₂]

set_option maxHeartbeats 1000000 in
lemma near_ok (a b : ℤ) (hb : 0 < b) (ha : b ≤ a) (hu : a ≤ 2*b) :
    Holds (nearLog a b) (log ((a:ℝ)/b)) := by
  let x := ((a-b:ℤ):ℝ)/((a+b:ℤ):ℝ)
  have ha' : (b:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hu' : (a:ℝ) ≤ 2*b := by exact_mod_cast hu
  have hpos : 0 < (a:ℝ)+b := by linarith
  have he : x=((a:ℝ)-b)/(a+b) := by simp [x]
  have hx : 0 ≤ x := by rw [he];exact div_nonneg (sub_nonneg.mpr ha') hpos.le
  have ht : x ≤ 1/3 := by rw [he,div_le_iff₀ hpos];linarith
  have ratio : (1+x)/(1-x)=(a:ℝ)/b := by
    rw [he]
    have hne : 1-((a:ℝ)-b)/(a+b) ≠ 0 := by rw [← he];linarith
    apply (div_eq_div_iff hne hb'.ne').mpr
    field_simp
    ring
  have h := series_ok (A:=a-b) (B:=a+b) (by omega) x rfl hx ht 270
  have h₁ := Real.sum_range_le_log_div hx (show x<1 by linarith) 270
  have h₂ := Real.log_div_le_sum_range_add hx (show x<1 by linarith) 270
  rw [ratio] at h₁ h₂
  change partialSum x 270 ≤ _ at h₁
  change _ ≤ partialSum x 270 + x^541/(1-x^2) at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ scale_pos.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ scale_pos.le
  simp only [nearLog,Holds,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  have hs := h.2.2.2
  norm_num only [Nat.cast_ofNat] at hs
  constructor
  · linarith only [h.2.2.1,h₃]
  · linarith only [hs,h₄,tail hx ht]


/-! ## Integer power-of-two range reduction -/

def ready (a : Box) (p q : ℕ) : Bool :=
  decide (0 < a.lo ∧ a.lo ≤ a.hi ∧
    scale*2^p ≤ a.lo*2^q ∧ a.hi*2^q ≤ 2*(scale*2^p))

def logBox (a : Box) (p q : ℕ) : Box :=
  let l := nearLog (a.lo*2^q) (scale*2^p)
  let u := nearLog (a.hi*2^q) (scale*2^p)
  plus ⟨l.lo,u.hi⟩ (times (cint ((p:ℤ)-q)) (nearLog 2 1))

lemma log_two : Holds (nearLog 2 1) (log 2) := by
  simpa only [Int.cast_ofNat,Int.cast_one,div_one] using near_ok 2 1 (by decide) (by decide) (by decide)

lemma log_ok {a : Box} {x : ℝ} {p q : ℕ} (h : Holds a x) (hc : ready a p q=true) :
    0 < x ∧ Holds (logBox a p q) (log x) := by
  simp only [ready,decide_eq_true_eq] at hc
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hc
  have hscale := scale_pos
  have hs : 0 < scale := by exact_mod_cast hscale
  have hx : 0 < x := pos_of_mul_pos_right
    ((by exact_mod_cast h₀ : (0:ℝ) < a.lo).trans_le h.1) hscale.le
  have h₄ := mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℤ) ≤ 2^q)
  have hp : 0 < scale*2^p := by positivity
  have hl := near_ok _ _ hp h₂ (h₄.trans h₃)
  have hu := near_ok _ _ hp (h₂.trans h₄) h₃
  let y := x*2^q/2^p
  have hlow : (((a.lo*2^q:ℤ):ℝ)/((scale*2^p:ℤ):ℝ)) ≤ y := by
    unfold y
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert! mul_le_mul_of_nonneg_right h.1 (by positivity : (0:ℝ) ≤ 2^q*2^p) using 1 <;> ring
  have hhigh : y ≤ (((a.hi*2^q:ℤ):ℝ)/((scale*2^p:ℤ):ℝ)) := by
    unfold y
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert! mul_le_mul_of_nonneg_right h.2 (by positivity : (0:ℝ) ≤ 2^q*2^p) using 1 <;> ring
  have hp' : 0 < (((a.lo*2^q:ℤ):ℝ)/((scale*2^p:ℤ):ℝ)) := by positivity
  have hn : Holds ⟨(nearLog (a.lo*2^q) (scale*2^p)).lo,
      (nearLog (a.hi*2^q) (scale*2^p)).hi⟩ (log y) :=
    ⟨hl.1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hp' hlow) hscale.le),
     (mul_le_mul_of_nonneg_left (Real.log_le_log (hp'.trans_le hlow) hhigh) hscale.le).trans hu.2⟩
  have hs' : log x=log y+(((p:ℤ)-q:ℤ):ℝ)*log 2 := by
    unfold y
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
    push_cast
    ring
  refine ⟨hx,?_⟩
  rw [hs']
  exact add hn (mul (const_ok _) log_two)

lemma interval {a : Box} {x : ℝ} {l u : ℤ} (h : Holds a x)
    (hl : l*scale ≤ a.lo) (hu : a.hi ≤ u*scale) : (l:ℝ) ≤ x ∧ x ≤ (u:ℝ) := by
  have ht : (l:ℝ)*scale ≤ a.lo := by exact_mod_cast hl
  have hb : (a.hi:ℝ) ≤ (u:ℝ)*scale := by exact_mod_cast hu
  constructor
  · apply le_of_mul_le_mul_left _ scale_pos
    rw [mul_comm _ (l:ℝ)]
    exact ht.trans h.1
  apply le_of_mul_le_mul_left _ scale_pos
  rw [mul_comm _ (u:ℝ)]
  exact h.2.trans hb


def small (a : Box) (w : ℤ) : Bool :=
  decide (-scale ≤ a.lo*w ∧ a.hi*w ≤ scale)

def away (a : Box) (w : ℤ) : Bool :=
  decide (scale ≤ a.lo*w ∨ a.hi*w ≤ -scale)

lemma small_ok {a : Box} {x : ℝ} (h : Holds a x) {w : ℤ} (hw : 0 < w)
    (hs : small a w=true) : |x| ≤ 1/(w:ℝ) := by
  simp only [small,decide_eq_true_eq] at hs
  have h₁ : -(scale:ℝ) ≤ (a.lo:ℝ)*w := by exact_mod_cast hs.1
  have h₂ : (a.hi:ℝ)*w ≤ scale := by exact_mod_cast hs.2
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  have ha := mul_le_mul_of_nonneg_right h.1 hp.le
  have hb := mul_le_mul_of_nonneg_right h.2 hp.le
  rw [abs_le,← neg_div]
  constructor
  · apply (div_le_iff₀ hp).mpr
    apply le_of_mul_le_mul_left _ scale_pos
    linarith only [h₁,ha]
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ scale_pos
  linarith only [h₂,hb]

lemma away_ok {a : Box} {x : ℝ} (h : Holds a x) {w : ℤ} (hw : 0 < w)
    (hs : away a w=true) : 1/(w:ℝ) ≤ |x| := by
  simp only [away,decide_eq_true_eq] at hs
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  rcases hs with hs|hs
  · have ht : (scale:ℝ) ≤ (a.lo:ℝ)*w := by exact_mod_cast hs
    apply le_trans _ (le_abs_self _)
    apply (div_le_iff₀ hp).mpr
    apply le_of_mul_le_mul_left _ scale_pos
    linarith only [ht,mul_le_mul_of_nonneg_right h.1 hp.le]
  have ht : (a.hi:ℝ)*w ≤ -(scale:ℝ) := by exact_mod_cast hs
  apply le_trans _ (neg_le_abs _)
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ scale_pos
  linarith only [ht,mul_le_mul_of_nonneg_right h.2 hp.le]

def logAbs (a : Box) (e : ℕ × ℕ) := logBox (magnitude a) e.1 e.2
def valid (a : Box) (e : ℕ × ℕ) : Bool :=
  decide (0 ≤ a.lo ∨ a.hi ≤ 0) && ready (magnitude a) e.1 e.2 &&
  decide (-25*scale ≤ (logAbs a e).lo ∧ (logAbs a e).hi ≤ 25*scale)

lemma valid_ok {a : Box} {x : ℝ} {e : ℕ × ℕ} (h : Holds a x) (hv : valid a e=true) :
    Holds (logAbs a e) (log |x|) ∧
    -25 ≤ log |x| ∧ log |x| ≤ 25 ∧ exp (-25) ≤ |x| ∧ |x| ≤ exp 25 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hv
  obtain ⟨ha,hb,hc,hd⟩ := hv
  obtain ⟨hp,ht⟩ := log_ok (abs_box h ha) hb
  have hl : (-25:ℝ) ≤ log |x| ∧ log |x| ≤ 25 := by
    simpa only [Int.cast_ofNat,Int.cast_neg] using interval ht hc hd
  exact ⟨ht,hl.1,hl.2,(le_log_iff_exp_le hp).mp hl.1,(log_le_iff_le_exp hp).mp hl.2⟩

def goodRow (a b : Box) (p q : ℤ) : Bool :=
  decide (|p| ≤ 10^140) && small (minus (times (cint p) b) (times (cint q) a)) (10^79)

def goodMatrix (a b : Box) (p q r s : ℤ) : Bool :=
  decide (p*s-r*q ≠ 0) && away a 1000 && goodRow a b p q && goodRow a b r s

lemma row_zero {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y)
    {p q : ℤ} (hk : goodRow a b p q=true) (hx : 1/1000 ≤ |x|)
    (m n : ℤ) (hn : |(n:ℝ)| ≤ 10^75)
    (he : |(m:ℝ)*x+n*y| ≤ 1/10^200) : p*m+q*n=0 := by
  simp only [goodRow,Bool.and_eq_true,decide_eq_true_eq] at hk
  have hp : |(p:ℝ)| ≤ 10^140 := by exact_mod_cast hk.1
  have hd : |(p:ℝ)*y-q*x| ≤ 1/10^79 := by
    simpa only [Int.cast_pow,Int.cast_ofNat] using small_ok
      (sub (mul (const_ok p) hb) (mul (const_ok q) ha)) (by norm_num) hk.2
  by_contra h
  have hu : (1:ℤ) ≤ |p*m+q*n| := by have := abs_pos.mpr h;omega
  have ht : (1:ℝ) ≤ |(p:ℝ)*m+(q:ℝ)*n| := by exact_mod_cast hu
  have hlo := mul_le_mul ht hx (by norm_num) (abs_nonneg _)
  rw [← abs_mul,show ((p:ℝ)*m+(q:ℝ)*n)*x=p*((m:ℝ)*x+n*y)-n*((p:ℝ)*y-q*x) by ring] at hlo
  have hh := hlo.trans (abs_sub _ _)
  rw [abs_mul,abs_mul] at hh
  have h₁ := mul_le_mul hp he (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hn hd (abs_nonneg _) (by positivity)
  linarith only [hh,h₁,h₂]

lemma matrix_zero {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y)
    {p q r s : ℤ} (hk : goodMatrix a b p q r s=true)
    (m n : ℤ) (hn : |(n:ℝ)| ≤ 10^75)
    (he : |(m:ℝ)*x+n*y| ≤ 1/10^200) : m=0 ∧ n=0 := by
  simp only [goodMatrix,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hk
  obtain ⟨hd,hx,h₁,h₂⟩ := hk
  have hx' : 1/1000 ≤ |x| := by simpa only [Int.cast_ofNat] using away_ok ha (by decide) hx
  have u := row_zero ha hb h₁ hx' m n hn he
  have v := row_zero ha hb h₂ hx' m n hn he
  constructor
  · apply (mul_eq_zero.mp (show (p*s-r*q)*m=0 by linear_combination s*u-q*v)).resolve_left hd
  exact (mul_eq_zero.mp (show (p*s-r*q)*n=0 by linear_combination p*v-r*u)).resolve_left hd


end Boxes

/-- Exactly the joint consequence used for an exceptional large
denominator. The certificate needs a bound on the second coefficient
only after the two-logarithm estimate. -/
def Separation (x y : ℝ) : Prop :=
  ∀ (Q : ℝ) (m n : ℤ), 10^500 < Q →
    |(m:ℝ)| ≤ 10^31*log Q → |(n:ℝ)| ≤ 10^31*log Q →
    |(m:ℝ)*x+n*y| * Q^3 ≤ 10^20 → (m:ℝ)*x+n*y=0

theorem finish {I : Type} [Fintype I] {S : Subring (I → ℝ)} {z : I}
    (hs : DiscreteNorm S) (hd : Fintype.card I ≤ 24)
    {x y : ℝ} (hx : Admissible S z x) (hy : Admissible S z y)
    {a b : Boxes.Box} (ha : Boxes.Holds a x) (hb : Boxes.Holds b y)
    {p q r s : ℤ} (hc : Boxes.goodMatrix a b p q r s=true) : Separation x y := by
  intro Q m n hQ hm hn hgap
  have hbig : (10:ℝ)^220 ≤ Q := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 220 ≤ 500)).trans hQ.le
  have hpos : 1 ≤ Q := by linarith only [hbig]
  have hq : 0 < Q := zero_lt_one.trans_le hpos
  have h2 : 10^20 < Q^2 := by nlinarith only [hbig,hpos,sq_nonneg (Q-1)]
  have hsmall : |(m:ℝ)*x+n*y| ≤ 1/10^200 := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 10^200)).mpr
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 10^20)
    have h₃ : 10^220 ≤ Q^3 := hbig.trans (by simpa using pow_le_pow_right₀ hpos (by decide : 1≤3))
    have ht := mul_le_mul_of_nonneg_left h₃ (abs_nonneg ((m:ℝ)*x+n*y))
    linarith only [ht,hgap]
  by_contra hne
  have hL : log Q < 10^44 := by
    by_contra! h
    have hh := two_logs hs hd hx hy h m n hm hn hne
    rw [exp_neg,exp_log hq] at hh
    have hu := mul_lt_mul_of_pos_right hh (by positivity : 0 < Q^3)
    rw [show Q⁻¹*Q^3=Q^2 by field_simp] at hu
    exact h2.not_ge (hu.le.trans hgap)
  have hcoeff : |(n:ℝ)| ≤ 10^75 := by
    linarith only [hn,mul_le_mul_of_nonneg_left hL.le (by positivity : (0:ℝ) ≤ 10^31)]
  obtain ⟨rfl,rfl⟩ := Boxes.matrix_zero ha hb hc m n hcoeff hsmall
  simp at hne

/-! ## Simultaneous approximation in at most three coordinates -/

section Approximation
variable {ι : Type} [Fintype ι]

lemma simultaneous (d : Fintype.card ι ≤ 3) (t : ι → ℝ) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 10^12 ∧ ∃ c : ι → ℤ,
      ∀ i, |(h:ℝ)*t i-c i| ≤ 1/10000 := by
  classical
  let X := fun (a : Fin (10^12+1)) i => (a.val:ℝ)*t i
  let Y := fun a i => 10000*Int.fract (X a i)
  have ht (a i) : 0 ≤ Y a i ∧ Y a i < 10000 :=
    ⟨mul_nonneg (by norm_num) (Int.fract_nonneg _),by
      unfold Y
      linarith only [Int.fract_lt_one (X a i)]⟩
  let box := fun a i => (⟨⌊Y a i⌋₊,by
    apply (Nat.floor_lt (ht a i).1).mpr
    simpa using (ht a i).2⟩ : Fin 10000)
  have hcard : Fintype.card (ι → Fin 10000) < Fintype.card (Fin (10^12+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) d) (by decide)
  have h : ∃ a b, b < a ∧ box a=box b := by
    obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
    rcases hne.lt_or_gt with h|h
    · exact ⟨b,a,h,he.symm⟩
    exact ⟨a,b,h,he⟩
  obtain ⟨a,b,hlt,he⟩ := h
  refine ⟨a.val-b.val,by omega,by omega,fun i => ⌊X a i⌋-⌊X b i⌋,?_⟩
  intro i
  have he' : ⌊Y a i⌋₊=⌊Y b i⌋₊ := congrArg Fin.val (congrFun he i)
  have h₁ := Nat.floor_le (ht a i).1
  have h₂ := Nat.lt_floor_add_one (Y a i)
  rw [he'] at h₁ h₂
  have h₃ := Nat.floor_le (ht b i).1
  have h₄ := Nat.lt_floor_add_one (Y b i)
  have hh : |Y a i-Y b i| ≤ 1 := abs_le.mpr ⟨by linarith only [h₁,h₄],
    by linarith only [h₂,h₃]⟩
  rw [Nat.cast_sub (show b.val ≤ a.val by omega),Int.cast_sub]
  unfold Y at hh
  rw [abs_le] at hh ⊢
  have ha := Int.floor_add_fract (X a i)
  have hb := Int.floor_add_fract (X b i)
  change (⌊X a i⌋:ℝ)+Int.fract (X a i)=(a.val:ℝ)*t i at ha
  change (⌊X b i⌋:ℝ)+Int.fract (X b i)=(b.val:ℝ)*t i at hb
  constructor <;> linarith only [ha,hb,hh.1,hh.2]

def IntegralTrace (S : Subring (ι → ℝ)) : Prop :=
  ∀ a ∈ S, ∃ n : ℤ, ∑ i, a i=(n:ℝ)

def UnitAt (S : Subring (ι → ℝ)) (a : ι → ℝ) : Prop :=
  a ∈ S ∧ a⁻¹ ∈ S ∧ ∀ i, a i ≠ 0

lemma close_one {x : ℝ} (hx : x ≠ 0) (h : |log x| ≤ 1/100) :
    (x^2-1)^2 ≤ 1/16 := by
  have ht : |2*log x| ≤ 2/100 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hh := Real.abs_exp_sub_one_le (ht.trans (by norm_num))
  have hr : exp (2*log x)=x^2 := by
    rw [show 2*log x=log (x^2) by rw [Real.log_pow];norm_num,exp_log (sq_pos_of_ne_zero hx)]
  rw [hr] at hh
  have hd : |x^2-1| ≤ 1/4 := by linarith only [ht,hh]
  have he := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at he
  linarith only [he]

lemma rigid {S : Subring (ι → ℝ)} (d : Fintype.card ι ≤ 4)
    (hs : IntegralTrace S) (v : ι → ℝ) (hv : v ∈ S)
    (hp : ∀ i, v i ≠ 0) (hh : ∀ i, |log (v i)| ≤ 1/100) :
    ∀ i, log (v i)=0 := by
  obtain ⟨n,hn⟩ := hs _ (S.pow_mem (S.sub_mem (S.pow_mem hv 2) S.one_mem) 2)
  simp only [Pi.sub_apply,Pi.pow_apply,Pi.one_apply] at hn
  have hsum : ∑ i, (v i^2-1)^2 ≤ ∑ _i : ι, (1:ℝ)/16 :=
    Finset.sum_le_sum fun i _ => close_one (hp i) (hh i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hn] at hsum
  have hcard : (Fintype.card ι:ℝ) ≤ 4 := by exact_mod_cast d
  have hn' : (n:ℝ)<1 := (hsum.trans (mul_le_mul_of_nonneg_right hcard (by norm_num))).trans_lt (by norm_num)
  have hn0 : (n:ℝ) ≤ 0 := by
    have : n < 1 := by exact_mod_cast hn'
    exact_mod_cast (show n ≤ 0 by omega)
  intro i
  have hl : (v i^2-1)^2 ≤ ∑ j, (v j^2-1)^2 := Finset.single_le_sum
    (f:=fun j => (v j^2-1)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hn] at hl
  have he : v i^2=1 := by nlinarith only [hl,hn0]
  have ht := Real.log_pow (v i) 2
  rw [he,Real.log_one] at ht
  norm_num only [Nat.cast_ofNat] at ht
  linarith only [ht]


variable {κ : Type} [Fintype κ]

omit [Fintype ι] in
lemma UnitAt.power {S : Subring (ι → ℝ)} {a : ι → ℝ} (h : UnitAt S a)
    (z : ℤ) : (fun i => a i^z) ∈ S := by
  cases z with
  | ofNat n =>
    exact S.pow_mem h.1 n
  | negSucc n =>
    convert! S.pow_mem h.2.1 (n+1) using 1
    ext i
    simp [zpow_negSucc,inv_pow]

lemma force_relation {S : Subring (ι → ℝ)} (hs : IntegralTrace S)
    (d : Fintype.card ι ≤ 4) (r : Fintype.card κ ≤ 3)
    (b : ι → ℝ) (w : κ → ι → ℝ) (hb : UnitAt S b) (hw : ∀ j, UnitAt S (w j))
    (hw' : ∀ j i, |log (w j i)| ≤ 25)
    (t : κ → ℝ) (ht : ∀ i, log (b i)=∑ j, t j*log (w j i)) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 10^12 ∧ ∃ c : κ → ℤ,
      (∀ j, |(c j:ℝ)| ≤ 10^12*|t j|+1) ∧
      ∀ i, (h:ℝ)*log (b i)=∑ j, (c j:ℝ)*log (w j i) := by
  obtain ⟨h,hp,hh,c,hc⟩ := simultaneous r t
  let q : ι → ℝ := ∏ j, fun i => w j i^(-c j)
  let v := b^h*q
  have hv : v ∈ S := S.mul_mem (S.pow_mem hb.1 h)
    (S.prod_mem (fun j _ => (hw j).power (-c j)))
  have hq (i : ι) : q i≠0 := by
    simp only [q,Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ ((hw j).2.2 i)
  have hn (i : ι) : v i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hb.2.2 i)) (hq i)
  have he (i : ι) : log (v i)=(h:ℝ)*log (b i)-∑ j, (c j:ℝ)*log (w j i) := by
    change log ((b i)^h*q i)=_
    rw [Real.log_mul (pow_ne_zero _ (hb.2.2 i)) (hq i),Real.log_pow]
    simp only [q,Finset.prod_apply]
    rw [Real.log_prod (fun j _ => zpow_ne_zero _ ((hw j).2.2 i))]
    simp only [Real.log_zpow,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  have hl (i : ι) : |log (v i)| ≤ 1/100 := by
    rw [he,ht,Finset.mul_sum,← Finset.sum_sub_distrib]
    have hs (j : κ) (_ : j ∈ Finset.univ) :
        |(h:ℝ)*(t j*log (w j i))-(c j:ℝ)*log (w j i)| ≤ 1/10000*25 := by
      rw [← mul_assoc,← sub_mul,abs_mul]
      exact mul_le_mul (hc j) (hw' j i) (abs_nonneg _) (by norm_num)
    apply le_trans (sum_size _ _ _ hs)
    rw [Finset.card_univ]
    have hcard : (Fintype.card κ:ℝ) ≤ 3 := by exact_mod_cast r
    exact (mul_le_mul_of_nonneg_right hcard (by norm_num : (0:ℝ) ≤ 1/10000*25)).trans (by norm_num)
  have hh' := rigid d hs v hv hn hl
  refine ⟨h,hp,hh,c,?_,fun i => sub_eq_zero.mp ((he i).symm.trans (hh' i))⟩
  intro j
  have he' := (abs_sub_abs_le_abs_sub ((c j:ℝ)) ((h:ℝ)*t j))
  rw [abs_sub_comm (c j:ℝ) ((h:ℝ)*t j),abs_mul,abs_of_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h)] at he'
  have hh₁ := mul_le_mul_of_nonneg_right (by exact_mod_cast hh : (h:ℝ) ≤ 10^12) (abs_nonneg (t j))
  linarith only [hc j,he',hh₁]

end Approximation

/-! ## Logarithmic comparison at an isolated conjugate -/

lemma denom_large {Q : ℝ} (hQ : 10^500 < Q) : 1000 ≤ Q :=
  (show (1000:ℝ) ≤ 10^3 by norm_num).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 3 ≤ 500)).trans hQ.le)

lemma log_large_denom {Q : ℝ} (hQ : 10^500 < Q) : 1 ≤ log Q := by
  have h := denom_large hQ
  exact (Real.le_log_iff_exp_le (by linarith only [h])).mpr (by linarith only [exp_one_lt_three,h])

lemma tiny_log {v δ s : ℝ} (hv : 1000 ≤ |v|) (hs : 1 ≤ |s|) (hd : |δ| * |v|^2 ≤ 8) :
    0 < 1+δ/(v*s) ∧ |log (1+δ/(v*s))| * |v|^3 ≤ 16 := by
  let t := δ/(v*s)
  have hv0 : 0 < |v| := by linarith only [hv]
  have hs0 : 0 < |s| := by linarith only [hs]
  have ht : |t| * |v|^3 ≤ 8 := by
    unfold t
    rw [abs_div,abs_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right hd hv0.le
    have h₂ := mul_le_mul_of_nonneg_left hs hv0.le
    linarith only [h₁,h₂]
  have hhalf : |t| ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hv 3) (abs_nonneg t)
    linarith only [h,ht]
  have h₁ := Real.abs_log_sub_add_sum_range_le
    (show |-t|<1 by rw [abs_neg];linarith only [hhalf]) 0
  simp only [Finset.range_zero,Finset.sum_empty,zero_add,sub_neg_eq_add,abs_neg,pow_one] at h₁
  have h₂ : |log (1+t)| ≤ 2*|t| := by
    apply h₁.trans
    rw [div_le_iff₀ (by linarith only [hhalf] : 0 < 1-|t|)]
    nlinarith only [mul_le_mul_of_nonneg_left hhalf (abs_nonneg t)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show (0:ℝ) ≤ |v|^3 by positivity)
  change 0 < 1+t ∧ |log (1+t)| * |v|^3 ≤ 16
  exact ⟨by linarith only [neg_le_abs t,hhalf],by linarith only [h₃,ht]⟩

lemma compare_log {u v x y z : ℝ} (hv : 1000 ≤ |v|)
    (hy : 1 ≤ |x-y|) (hz : 1 ≤ |x-z|) (hne : y≠z)
    (hδ : u-v*x ≠ 0) (he : |u-v*x| * |v|^2 ≤ 8) :
    let L := log (u-v*y)-log (u-v*z)-(log (x-y)-log (x-z))
    L ≠ 0 ∧ |L| * |v|^3 ≤ 32 := by
  let d := u-v*x
  let t (a : ℝ) := 1+d/(v*(x-a))
  have hv0 := abs_pos.mp (show 0 < |v| by linarith only [hv])
  have hy0 := abs_pos.mp (show 0 < |x-y| by linarith only [hy])
  have hz0 := abs_pos.mp (show 0 < |x-z| by linarith only [hz])
  have h₁ := tiny_log hv hy he
  have h₂ := tiny_log hv hz he
  have ht (a : ℝ) (ha : 0 < t a) (hd : x-a ≠ 0) :
      log (u-v*a)=log v+log (x-a)+log (t a) := by
    have h : u-v*a=v*(x-a)*t a := by
      unfold t d
      rw [mul_add,mul_div_cancel₀ _ (mul_ne_zero hv0 hd)]
      ring
    rw [h,Real.log_mul (mul_ne_zero hv0 hd) ha.ne',Real.log_mul hv0 hd]
  dsimp only
  rw [ht y h₁.1 hy0,ht z h₂.1 hz0,show log v+log (x-y)+log (t y)-
    (log v+log (x-z)+log (t z))-(log (x-y)-log (x-z))=log (t y)-log (t z) by ring]
  constructor
  · intro h
    have hh : t y=t z := Real.log_injOn_pos h₁.1 h₂.1 (sub_eq_zero.mp h)
    have heq : d/(v*(x-y))=d/(v*(x-z)) := add_left_cancel hh
    have he' := (div_eq_div_iff (mul_ne_zero hv0 hy0) (mul_ne_zero hv0 hz0)).mp heq
    have hg := mul_left_cancel₀ hv0 (mul_left_cancel₀ hδ he')
    exact hne (by linarith only [hg])
  have hh := mul_le_mul_of_nonneg_right (abs_sub (log (t y)) (log (t z)))
    (show (0:ℝ) ≤ |v|^3 by positivity)
  rw [add_mul] at hh
  exact hh.trans ((add_le_add h₁.2 h₂.2).trans_eq (by norm_num))


set_option maxHeartbeats 800000 in
lemma cannot_approximate {x y z u v A B : ℝ}
    (h : Separation A B) (hv : 10^500 < |v|) (hy : 1 ≤ |x-y|) (hz : 1 ≤ |x-z|)
    (hne : y ≠ z) (hδ : u-v*x ≠ 0) (he : |u-v*x| * |v|^2 ≤ 8)
    {k c : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 8) (hc : 0 < c) (hc' : c ≤ 10^12)
    (hA : A=(k:ℝ)*(log (x-y)-log (x-z)))
    (m n : ℤ) (hm : |(m:ℝ)| ≤ 10^28*log |v|) (hn : |(n:ℝ)| ≤ 10^28*log |v|)
    (hlin : (c:ℝ)*(log (u-v*y)-log (u-v*z))=(m:ℝ)*A+n*B) : False := by
  have ht := compare_log (denom_large hv) hy hz hne hδ he
  let L := log (u-v*y)-log (u-v*z)-(log (x-y)-log (x-z))
  have hL : L ≠ 0 := ht.1
  have hsmall : |L| * |v|^3 ≤ 32 := ht.2
  let a : ℤ := (k:ℤ)*m-c
  let b : ℤ := (k:ℤ)*n
  have hid : (a:ℝ)*A+b*B=(k:ℝ)*c*L := by
    unfold a b L
    push_cast
    linear_combination -(k:ℝ)*hlin-(c:ℝ)*hA
  have h₁ : (k:ℝ) ≤ 8 := by exact_mod_cast hk'
  have h₂ : (c:ℝ) ≤ 10^12 := by exact_mod_cast hc'
  have hl := log_large_denom hv
  have ha : |(a:ℝ)| ≤ 10^31*log |v| := by
    unfold a
    push_cast
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k),
      abs_of_nonneg (Nat.cast_nonneg c : (0:ℝ) ≤ c)]
    linarith only [h₂,hl,mul_le_mul h₁ hm (abs_nonneg _) (by norm_num)]
  have hb : |(b:ℝ)| ≤ 10^31*log |v| := by
    unfold b
    push_cast
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    linarith only [hl,mul_le_mul h₁ hn (abs_nonneg _) (by norm_num)]
  have hs : |(a:ℝ)*A+b*B| * |v|^3 ≤ 10^20 := by
    rw [hid,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)*c),mul_assoc]
    have hkc := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by norm_num)
    exact (mul_le_mul hkc hsmall (by positivity) (by positivity)).trans (by norm_num)
  have eq := h |v| a b hv ha hb hs
  rw [hid] at eq
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  exact (mul_ne_zero (mul_ne_zero hk0 (by positivity)) hL) eq


namespace Quartic
open Boxes

def f (x : ℝ) := x^4-252*x^3-570*x^2+7684*x+4961
def D (x : ℝ) := (2*x+1)^2/127
def U (x : ℝ) := (D x)^2
def W (x : ℝ) := (-3107-5347*x-741*x^2+3*x^3)/1016

def UI (x : Box) : Box :=
  let a := plus (times (cint 2) x) (cint 1)
  let b := quot (times a a) 127
  times b b

def WI (x : Box) : Box :=
  quot (plus (minus (minus (cint (-3107)) (times (cint 5347) x))
    (times (cint 741) (times x x))) (times (cint 3) (times (times x x) x))) 1016

lemma UI_ok {b : Box} {x : ℝ} (h : Holds b x) : Holds (UI b) (U x) := by
  have ha := Boxes.add (Boxes.mul (const_ok 2) h) (const_ok 1)
  have hb := Boxes.div (Boxes.mul ha ha) (by decide : (0:ℤ)<127)
  simpa only [U,D,UI,sq,Int.cast_ofNat,Int.cast_one] using Boxes.mul hb hb

lemma WI_ok {b : Box} {x : ℝ} (h : Holds b x) : Holds (WI b) (W x) := by
  have ht := Boxes.div (Boxes.add (Boxes.sub (Boxes.sub (const_ok (-3107))
    (Boxes.mul (const_ok 5347) h)) (Boxes.mul (const_ok 741) (Boxes.mul h h)))
    (Boxes.mul (const_ok 3) (Boxes.mul (Boxes.mul h h) h))) (by decide : (0:ℤ)<1016)
  simpa only [W,WI,show x^3=x*x*x by ring,sq,Int.cast_ofNat,Int.cast_neg] using ht

def num (m : ℤ) := m^4-252*m^3*scale-570*m^2*scale^2+7684*m*scale^3+4961*scale^4

def contains (b : Box) : Bool :=
  decide (b.lo ≤ b.hi ∧
    ((num b.lo ≤ 0 ∧ 0 ≤ num b.hi) ∨ (num b.hi ≤ 0 ∧ 0 ≤ num b.lo)))

lemma locate (b : Box) (hb : contains b=true) : ∃ x : ℝ, f x=0 ∧ Holds b x := by
  simp only [contains,decide_eq_true_eq] at hb
  have hs := scale_pos
  have hm (m : ℤ) : f ((m:ℝ)/scale)=(num m:ℝ)/(scale:ℝ)^4 := by
    unfold f num
    push_cast
    field_simp
  have lo (m : ℤ) (h : num m ≤ 0) : f ((m:ℝ)/scale) ≤ 0 := by
    rw [hm]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)
  have hi (m : ℤ) (h : 0 ≤ num m) : 0 ≤ f ((m:ℝ)/scale) := by
    rw [hm]
    exact div_nonneg (by exact_mod_cast h) (by positivity)
  have hf : Continuous f := by unfold f;fun_prop
  have hh : (b.lo:ℝ)/scale ≤ (b.hi:ℝ)/scale :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb.1) hs.le
  have hI : (0:ℝ) ∈ f '' Icc ((b.lo:ℝ)/scale) ((b.hi:ℝ)/scale) := by
    rcases hb.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact intermediate_value_Icc hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
    exact intermediate_value_Icc' hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
  obtain ⟨x,⟨hl,hu⟩,hx⟩ := hI
  refine ⟨x,hx,?_⟩
  unfold Holds
  rw [mul_comm (scale:ℝ)]
  exact ⟨(div_le_iff₀ hs).mp hl,(le_div_iff₀ hs).mp hu⟩

def case_ok (b : Box) (i : ℤ) (p q : ℕ × ℕ) : Bool :=
  contains b && decide (i*scale ≤ b.lo ∧ b.hi ≤ (i+1)*scale) &&
    valid (UI b) p && valid (WI b) q

def logU (b : Box) (e : ℕ × ℕ) := logAbs (UI b) e
def logW (b : Box) (e : ℕ × ℕ) := logAbs (WI b) e

def detI (a b c d : Box) := minus (times a d) (times b c)

lemma det_ok {a b c d : Box} {x y z w : ℝ}
    (ha : Holds a x) (hb : Holds b y) (hc : Holds c z) (hd : Holds d w) :
    Holds (detI a b c d) (x*w-y*z) :=
  Boxes.sub (Boxes.mul ha hd) (Boxes.mul hb hc)

def b0 : Box := ⟨-6389745181993361049168384037741776638128386520284819723428939438625563032973679437102788456654690766388892075524805824167775126601046268091459637151853728084408224185375824540035275118164290570621498801451947904654644953644529195421323889632,
  -6389745181993361049168384037741776638128386520284819723428939438625563032973679437102788456654690766388892075524805824167775126601046268091459637151853728084408224185375824540035275118164290570621498801451947904654644953644529195421323889631⟩
def l0 := logU b0 (0,0)
def m0 := logW b0 (0,6)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root0 : case_ok b0 (-7) (0,0) (0,6)=true := by decide +kernel

def b1 : Box := ⟨-624693806302434302212706767521480398857455778172216077788501994945249473660236902414315584868857860915525158918123977359689708131341333044132425720913236366942994407228851620579836077582496031409907792283137552152745936459701522766687922970,
  -624693806302434302212706767521480398857455778172216077788501994945249473660236902414315584868857860915525158918123977359689708131341333044132425720913236366942994407228851620579836077582496031409907792283137552152745936459701522766687922969⟩
def l1 := logU b1 (0,22)
def m1 := logW b1 (0,5)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root1 : case_ok b1 (-1) (0,22) (0,5)=true := by decide +kernel

def b2 : Box := ⟨4890725577919542116119098067778407691266847329952146956242526918314489874222753605432249995494967456316328525083821901138565222676101288787534221490653046108137489525414087144348096037631809854505082951498478396869094489213775311457144958972,
  4890725577919542116119098067778407691266847329952146956242526918314489874222753605432249995494967456316328525083821901138565222676101288787534221490653046108137489525414087144348096037631809854505082951498478396869094489213775311457144958973⟩
def l2 := logU b2 (0,1)
def m2 := logW b2 (5,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root2 : case_ok b2 4 (0,1) (5,0)=true := by decide +kernel

def b3 : Box := ⟨254123713410376253235261992737484849345718994968504888844974914515256322632411162734084854046028581170988088709359107900388899612056286312348057841382113918343213729067190589016267015158114976747526323642236607059938296400890455406730866853628,
  254123713410376253235261992737484849345718994968504888844974914515256322632411162734084854046028581170988088709359107900388899612056286312348057841382113918343213729067190589016267015158114976747526323642236607059938296400890455406730866853629⟩
def l3 := logU b3 (21,0)
def m3 := logW b3 (4,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root3 : case_ok b3 254 (21,0) (4,0)=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma volume : away (detI l0 m0 l1 m1) 1=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma pair0 : goodMatrix l0 m0
    69388562959790381028307071966178463023726804852035160948316275608718109462277321643890430947844290486042347197
    (-1499488675327475831506417122836979806577006248915251840626309887346022508012638700911029604180410473076700103451)
    69513030303095108114337375390556838241191095973514062850917845491753021640797143264638269228760795191378974852
    (-1502178417898476889852649125688077259752169976213606016911240341716327666095094563695652562261173946120542947783)=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma pair1 : goodMatrix l1 m1
    1098154205363840383975757179060378556635197889104121976712906399227110904212750663715628864305032541433146803
    207948037165666735219485799489071426561750865795627510935464489865479757971899188372802966663863470079612761
    4816044015533485422767017825242729784532517117993261341988893955148756793551768248912159388672671377102059976
    911972922420154564622779092773565910296008810923571480018542306605730733960240016269527227489357415252692179=true := by decide +kernel


/-! ## The involution on the roots and two relative units -/

def level {K : Type} [Field K] (x : K) :=
  (4*x^3-1010*x^2-1648*x+31560)/127

def dMap {K : Type} [Field K] (x : K) := (2*x+1)^2/127
def wMap {K : Type} [Field K] (x : K) := (-3107-5347*x-741*x^2+3*x^3)/1016

section FieldFacts
variable {K : Type} [Field K] [CharZero K]

lemma level_eq (x : K) (h : x^4-252*x^3-570*x^2+7684*x+4961=0) :
    2*x^2-64=level x*(2*x+1) ∧ (level x)^2=252*level x+380 := by
  have hx : 2*x^2-64=level x*(2*x+1) := by
    have hs : 127*level x=4*x^3-1010*x^2-1648*x+31560 := by
      unfold level;rw [mul_div_cancel₀ _ (by norm_num : (127:K) ≠ 0)]
    apply mul_left_cancel₀ (show (127:K) ≠ 0 by norm_num)
    linear_combination -8*h-(2*x+1)*hs
  have hne : 2*x+1 ≠ 0 := by
    intro he
    have hf : (127:K)=0 := by linear_combination (2*x-1)*he-2*hx-2*level x*he
    norm_num at hf
  refine ⟨hx,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hne)
  linear_combination 4*h - (level x*(2*x+1)+(2*x^2-64)-252*(2*x+1))*hx

lemma d_quadratic (x s : K) (hx : 2*x^2-64=s*(2*x+1)) (hs : s^2=252*s+380) :
    dMap x^2-(8*s+14)*dMap x+1=0 := by
  let y := s-x
  have h₁ : (2*x+1)*(2*y+1)= -127 := by unfold y;linear_combination -2*hx
  have hp : dMap x*dMap y=1 := by
    unfold dMap
    rw [div_mul_div_comm,← mul_pow,h₁]
    norm_num
  have ht : dMap x+dMap y=8*s+14 := by
    unfold dMap y
    field_simp
    linear_combination 4*hx+4*hs
  linear_combination dMap x*ht-hp

lemma w_linear (x s : K) (hx : 2*x^2-64=s*(2*x+1)) (hs : s^2=252*s+380) :
    2032*wMap x=(33*s-8222)*x+207*s-52498 := by
  have hw : 1016*wMap x= -3107-5347*x-741*x^2+3*x^3 := by
    unfold wMap;rw [mul_div_cancel₀ _ (by norm_num : (1016:K) ≠ 0)]
  linear_combination 2*hw+(3*x-741+3*s)*hx+(6*x+3)*hs

set_option maxHeartbeats 1200000 in
lemma w_quadratic (x s : K) (hx : 2*x^2-64=s*(2*x+1)) (hs : s^2=252*s+380) :
    4*wMap x^2-(s-182)*wMap x-4=0 := by
  have hh : x^2=s*x+(s+64)/2 := by linear_combination hx/2
  have ht : s^3=63884*s+95760 := by linear_combination (s+252)*hs
  apply mul_left_cancel₀ (pow_ne_zero 2 (by norm_num : (2032:K) ≠ 0))
  have he := w_linear x s hx hs
  rw [show (2032:K)^2*(4*wMap x^2-(s-182)*wMap x-4) =
    4*(2032*wMap x)^2-2032*(s-182)*(2032*wMap x)-4*2032^2 by ring,he]
  ring_nf
  rw [hh]
  ring_nf
  rw [ht,hs]
  ring

lemma poly_dual (x : K) (h : x^4-252*x^3-570*x^2+7684*x+4961=0) :
    dMap x^4-2044*dMap x^3+4102*dMap x^2-2044*dMap x+1=0 ∧
    wMap x^4+28*wMap x^3-822*wMap x^2-28*wMap x+1=0 := by
  obtain ⟨hx,hs⟩ := level_eq x h
  have hd := d_quadratic x _ hx hs
  have hw := w_quadratic x _ hx hs
  constructor
  · linear_combination (dMap x^2-(8*(252-level x)+14)*dMap x+1)*hd+64*dMap x^2*hs
  apply mul_left_cancel₀ (show (16:K)≠0 by norm_num)
  linear_combination (4*wMap x^2-((252-level x)-182)*wMap x-4)*hw+wMap x^2*hs

end FieldFacts

structure Opp (x y : ℝ) : Prop where
  fx : f x=0
  fy : f y=0
  distinct : x≠y
  same : level x=level y

lemma Opp.swap {x y : ℝ} (h : Opp x y) : Opp y x :=
  ⟨h.fy,h.fx,h.distinct.symm,h.same.symm⟩

lemma Opp.sum {x y : ℝ} (h : Opp x y) : x+y=level x := by
  have hx := (level_eq x h.fx).1
  have hy := (level_eq y h.fy).1
  rw [← h.same] at hy
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) (sub_ne_zero.mpr h.distinct))
  linear_combination hx-hy

lemma Opp.pair {x y : ℝ} (h : Opp x y) : 2*x*y+x+y+64=0 := by
  have hx := (level_eq x h.fx).1
  rw [← h.sum] at hx
  linear_combination -hx

lemma Opp.relative {x y : ℝ} (h : Opp x y) :
    U x*U y=1 ∧ W x*W y= -1 := by
  have hp : (2*x+1)*(2*y+1)= -127 := by linear_combination 2*h.pair
  have hd : D x*D y=1 := by
    unfold D
    rw [div_mul_div_comm,← mul_pow,hp]
    norm_num
  have hw (u : ℝ) (hu : f u=0) : 2032*W u=(33*level u-8222)*u+207*level u-52498 :=
    w_linear u _ (level_eq u hu).1 (level_eq u hu).2
  have h₁ := hw x h.fx
  have h₂ := hw y h.fy
  rw [← h.same] at h₂
  have h₃ : 4*(W x+W y)=level x-182 := by
    apply mul_left_cancel₀ (by norm_num : (508:ℝ)≠0)
    linear_combination h₁+h₂+(33*level x-8222)*h.sum+33*(level_eq x h.fx).2
  constructor
  · rw [U,U,← mul_pow,hd,one_pow]
  have h₄ : 4*W x^2-(level x-182)*W x-4=0 :=
    w_quadratic x _ (level_eq x h.fx).1 (level_eq x h.fx).2
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  linear_combination W x*h₃-h₄

lemma same_branch {x y : ℝ} (hx : f x=0) (hy : f y=0) (hs : 0 < level x*level y) :
    level x=level y := by
  have h₁ := (level_eq x hx).2
  have h₂ := (level_eq y hy).2
  by_contra h
  have he : level x+level y=252 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination h₁-h₂
  nlinarith only [hs,h₁,congrArg (fun v => level x*v) he]

lemma other_branch {x y : ℝ} (hx : f x=0) (hy : f y=0) (hs : level x≠level y) :
    level x+level y=252 ∧ level x*level y= -380 := by
  have h₁ := (level_eq x hx).2
  have h₂ := (level_eq y hy).2
  have he : level x+level y=252 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs)
    linear_combination h₁-h₂
  exact ⟨he,by linear_combination level x*he-h₁⟩



/-- The complementary pair contributes a fourth power of a root-difference ratio. -/
lemma cross_sq {x y z : ℝ} (hx : f x=0) (p : Opp y z) (hn : level y ≠ level x) :
    D y * (x-z)^2=(x-y)^2 := by
  obtain ⟨h₁,h₂⟩ := other_branch p.fx hx hn
  rw [← p.sum] at h₁ h₂
  have hc : (2*y+1)*(x-z)^2+(2*z+1)*(x-y)^2=0 := by
    linear_combination (y+z+1)*(level_eq x hx).1+(2*x+1)*(h₁+h₂)+(y+z-1-4*x)*p.pair
  unfold D
  rw [div_mul_eq_mul_div,div_eq_iff (by norm_num : (127:ℝ) ≠ 0)]
  linear_combination (2*y+1)*hc-2*(x-y)^2*p.pair

lemma cross_log {x y z : ℝ} (hx : f x=0) (p : Opp y z) (hn : level y ≠ level x) :
    log (U y)=4*(log (x-y)-log (x-z)) := by
  have hy : x-y≠0 := sub_ne_zero.mpr (by rintro rfl;exact hn rfl)
  have hz : x-z≠0 := sub_ne_zero.mpr (by rintro rfl;exact hn p.same)
  have hd := (eq_div_iff (pow_ne_zero 2 hz)).mpr (cross_sq hx p hn)
  rw [U,hd,Real.log_pow,Real.log_div (pow_ne_zero 2 hy) (pow_ne_zero 2 hz),
    Real.log_pow,Real.log_pow]
  push_cast
  ring

def form (u v : ℝ) := u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4

lemma factor_pair {a c : ℝ} (p : Opp a c) (u v : ℝ) :
    (u-v*a)*(u-v*c)=u^2-level a*u*v-(level a+64)*v^2/2 := by
  rw [← p.sum]
  linear_combination v^2*p.pair/2

lemma factor_four {a b c d : ℝ} (p : Opp a c) (q : Opp b d) (hn : level a ≠ level b)
    (u v : ℝ) : (u-v*a)*(u-v*b)*(u-v*c)*(u-v*d)=form u v := by
  rw [show (u-v*a)*(u-v*b)*(u-v*c)*(u-v*d)=
    ((u-v*a)*(u-v*c))*((u-v*b)*(u-v*d)) by ring,factor_pair p,factor_pair q]
  obtain ⟨h₁,h₂⟩ := other_branch p.fx q.fx hn
  unfold form
  linear_combination (u*v+v^2/2)^2*h₂-(u*v+v^2/2)*(u^2-32*v^2)*h₁


/-- Information retained from the fixed-point logarithm calculations. -/
def Good (x : ℝ) :=
    |log (U x)| ≤ 25 ∧ |log (W x)| ≤ 25 ∧
    (exp (-25) ≤ |U x| ∧ |U x| ≤ exp 25) ∧
    (exp (-25) ≤ |W x| ∧ |W x| ≤ exp 25)

lemma read_box {b : Box} {i : ℤ} {p q : ℕ × ℕ} (h : case_ok b i p q=true) :
    ∃ x : ℝ, f x=0 ∧ i ≤ x ∧ x ≤ (i:ℝ)+1 ∧ Good x ∧
      Holds (logU b p) (log (U x)) ∧ Holds (logW b q) (log (W x)) := by
  simp only [case_ok,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨h₁,hl,hu,h₂,h₃⟩ := h
  obtain ⟨x,hx,hb⟩ := locate b h₁
  obtain ⟨h₄,h₅⟩ := interval hb hl hu
  rw [Int.cast_add,Int.cast_one] at h₅
  obtain ⟨hU,lU,uU,hU'⟩ := valid_ok (UI_ok hb) h₂
  obtain ⟨hW,lW,uW,hW'⟩ := valid_ok (WI_ok hb) h₃
  rw [Real.log_abs] at hU lU uU
  rw [Real.log_abs] at hW lW uW
  exact ⟨x,hx,h₄,h₅,⟨abs_le.mpr ⟨lU,uU⟩,abs_le.mpr ⟨lW,uW⟩,hU',hW'⟩,hU,hW⟩


lemma int_root {x : ℝ} (h : f x=0) : IsIntegral ℤ x := by
  refine quartic_integer x (-252) (-570) 7684 4961 ?_
  unfold f at h
  push_cast
  linear_combination h

lemma int_unit {K : Type} [Field K] [CharZero K] (x : K)
    (a b c : ℤ) (h : x^4+a*x^3+b*x^2+c*x+1=0) :
    IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := by
  have hn : x ≠ 0 := by rintro rfl;norm_num at h
  refine ⟨quartic_integer x a b c 1 (by simpa using h),
    quartic_integer x⁻¹ c b a 1 ?_⟩
  rw [Int.cast_one]
  apply mul_left_cancel₀ (pow_ne_zero 4 hn)
  rw [mul_zero,← h]
  field_simp
  ring

def uMap {K : Type} [Field K] (x : K) := (dMap x)^2

lemma map_integral {K : Type} [Field K] [CharZero K] {x : K}
    (h : x^4-252*x^3-570*x^2+7684*x+4961=0) :
    (IsIntegral ℤ (uMap x) ∧ IsIntegral ℤ (uMap x)⁻¹) ∧
    (IsIntegral ℤ (wMap x) ∧ IsIntegral ℤ (wMap x)⁻¹) := by
  obtain ⟨hd,hw⟩ := poly_dual x h
  have hi := int_unit (dMap x) (-2044) 4102 (-2044) (by push_cast;linear_combination hd)
  refine ⟨⟨hi.1.pow 2,?_⟩,int_unit (wMap x) 28 (-822) (-28) (by push_cast;linear_combination hw)⟩
  rw [uMap,← inv_pow]
  exact hi.2.pow 2

structure Frame (a b c d : ℝ) : Prop where
  p : Opp a c
  q : Opp b d
  apart : level a ≠ level b
  ga : Good a
  gb : Good b
  gc : Good c
  gd : Good d



open IntermediateField
open scoped Classical

lemma conjugates {a b c d : ℝ} (r : Frame a b c d)
    (x : ℂ) (hx : x^4-252*x^3-570*x^2+7684*x+4961=0) :
    x ∈ ({(a:ℂ),(b:ℂ),(c:ℂ),(d:ℂ)} : Finset ℂ) := by
  have pair {y z : ℝ} (p : Opp y z) :
      (x-y)*(x-z)=x^2-Complex.ofReal (level y)*x-(Complex.ofReal (level y)+64)/2 := by
    have hh : 2*(y:ℂ)*z+y+z+64=0 := by exact_mod_cast p.pair
    rw [← p.sum,Complex.ofReal_add]
    linear_combination hh/2
  have h := other_branch r.p.fx r.q.fx r.apart
  have h₁ : Complex.ofReal (level a)+Complex.ofReal (level b)=252 := by exact_mod_cast h.1
  have h₂ : Complex.ofReal (level a)*Complex.ofReal (level b)= -380 := by exact_mod_cast h.2
  have ht : (x-a)*(x-b)*(x-c)*(x-d)=0 := by
    rw [show (x-a)*(x-b)*(x-c)*(x-d)=((x-a)*(x-c))*((x-b)*(x-d)) by ring,
      pair r.p,pair r.q]
    linear_combination hx+(x+1/2)^2*h₂-(x+1/2)*(x^2-32)*h₁
  simpa only [Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,or_assoc] using ht

lemma unit_images {K : Type} [Field K] [CharZero K] {x : K}
    (h : ∀ σ : Emb K, ∃ u : ℝ, σ x=(u:ℂ) ∧ Good u) :
    (∀ σ : Emb K, σ (uMap x)=(U (σ x).re:ℂ)) ∧
    (∀ σ : Emb K, σ (wMap x)=(W (σ x).re:ℂ)) ∧
    (∀ σ : Emb K, exp (-25) ≤ |U (σ x).re| ∧ |U (σ x).re| ≤ exp 25) ∧
    (∀ σ : Emb K, exp (-25) ≤ |W (σ x).re| ∧ |W (σ x).re| ≤ exp 25) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro σ
    obtain ⟨u,hu,_⟩ := h σ
    simp [uMap,dMap,U,D,hu,map_ofNat]
  · intro σ
    obtain ⟨u,hu,_⟩ := h σ
    simp [wMap,W,hu,map_ofNat]
  · intro σ
    obtain ⟨u,hu,hh⟩ := h σ
    rw [hu,Complex.ofReal_re]
    exact hh.2.2.1
  intro σ
  obtain ⟨u,hu,hh⟩ := h σ
  rw [hu,Complex.ofReal_re]
  exact hh.2.2.2



set_option maxHeartbeats 1400000 in
lemma certify {a b c d : ℝ} (r : Frame a b c d)
    (x : ℝ) (hx : f x=0)
    {l w : Box} (ha : Holds l (log (U x))) (hb : Holds w (log (W x)))
    {p q m n : ℤ} (hc : goodMatrix l w p q m n=true) :
    Separation (log (U x)) (log (W x)) := by
  let K := PairField x x
  have hi : IsIntegral ℚ x := IsIntegral.tower_top (A:=ℚ) (int_root hx)
  let : FiniteDimensional ℚ (PairField x x) :=
    IntermediateField.finiteDimensional_adjoin_pair hi hi
  let X : K := AdjoinPair.gen₁ ℚ x x
  let z := chosen x x
  have hx' : z X=(x:ℂ) := rfl
  have hX : X^4-252*X^3-570*X^2+7684*X+4961=0 := by
    apply z.injective
    simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_zero]
    change (z X)^4-252*(z X)^3-570*(z X)^2+7684*z X+4961=0
    rw [hx']
    unfold f at hx
    exact_mod_cast hx
  let s : Finset ℂ := {(a:ℂ),(b:ℂ),(c:ℂ),(d:ℂ)}
  have hs : s.card ≤ 4 := by
    have h := Finset.card_insert_le (a:ℂ) ({(b:ℂ),(c:ℂ),(d:ℂ)} : Finset ℂ)
    have h' := Finset.card_insert_le (b:ℂ) ({(c:ℂ),(d:ℂ)} : Finset ℂ)
    have h'' := Finset.card_insert_le (c:ℂ) ({(d:ℂ)} : Finset ℂ)
    unfold s
    rw [Finset.card_singleton] at h''
    omega
  have hj (σ : Emb K) : σ X ∈ s := by
    apply conjugates r
    simpa [map_ofNat] using congrArg σ hX
  have ht (σ : Emb K) : ∃ u : ℝ, σ X=(u:ℂ) ∧ Good u := by
    have h := hj σ
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h|h
    · exact ⟨_,h,r.ga⟩
    · exact ⟨_,h,r.gb⟩
    · exact ⟨_,h,r.gc⟩
    exact ⟨_,h,r.gd⟩
  have hd := pair_card x x s hs hj hj
  obtain ⟨⟨i₁,i₂⟩,⟨i₃,i₄⟩⟩ := map_integral hX
  obtain ⟨α,β,γ,δ⟩ := unit_images ht
  have hi' : IsIntegral ℤ (1:K)⁻¹ := by rw [inv_one];exact isIntegral_one
  have eo (σ : Emb K) : σ 1=((1:ℝ):ℂ) := by simp
  have ho (_ : Emb K) : exp (-25) ≤ |(1:ℝ)| ∧ |(1:ℝ)| ≤ exp 25 := by
    rw [abs_one,Real.exp_le_one_iff,Real.one_le_exp_iff]
    norm_num
  have hU := ratios K (uMap X) 1 i₁ i₂ isIntegral_one hi'
    (fun σ => U (σ X).re) (fun _ => 1) α eo γ ho z
  have hW := ratios K (wMap X) 1 i₃ i₄ isIntegral_one hi'
    (fun σ => W (σ X).re) (fun _ => 1) β eo δ ho z
  simp only [hx',Complex.ofReal_re,Real.log_abs,Real.log_one,sub_zero] at hU hW
  exact finish (images_discrete K) hd hU hW ha hb hc


structure Four (a b c d : ℝ) : Prop extends Frame a b c d where
  ba : |a| ≤ 300
  bb : |b| ≤ 300
  bc : |c| ≤ 300
  bd : |d| ≤ 300
  ab : 2 ≤ |a-b|
  ac : 2 ≤ |a-c|
  ad : 2 ≤ |a-d|
  bcGap : 2 ≤ |b-c|
  bdGap : 2 ≤ |b-d|
  cd : 2 ≤ |c-d|
  det : 1 ≤ |log (U a)*log (W b)-log (W a)*log (U b)|
  first : Separation (log (U a)) (log (W a))
  second : Separation (log (U b)) (log (W b))

set_option maxHeartbeats 1800000 in
lemma quartet : ∃ a b c d : ℝ, Four a b c d := by
  obtain ⟨a,fa,la,ua,ga,sa,wa⟩ := read_box root0
  obtain ⟨b,fb,lb,ub,gb,sb,wb⟩ := read_box root1
  obtain ⟨c,fc,lc,uc,gc,_,_⟩ := read_box root2
  obtain ⟨d,fd,ld,ud,gd,_,_⟩ := read_box root3
  norm_num at la ua lb ub lc uc ld ud
  have ha : level a < 0 := by
    by_contra! hh
    nlinarith only [(level_eq a fa).1,ua,sq_nonneg (a+6),
      mul_nonpos_of_nonneg_of_nonpos hh (show 2*a+1 ≤ 0 by linarith only [ua])]
  have hb : 0 < level b := by
    unfold level
    apply div_pos _ (by norm_num)
    nlinarith only [lb,ub,mul_nonneg (sq_nonneg b) (show 0 ≤ b+1 by linarith only [lb]),
      mul_nonpos_of_nonpos_of_nonneg ub (show 0 ≤ b+1 by linarith only [lb])]
  have hc : level c < 0 := by
    by_contra! hh
    nlinarith only [(level_eq c fc).1,mul_nonneg hh (show 0 ≤ 2*c+1 by linarith only [lc]),
      mul_nonneg (show 0 ≤ c by linarith only [lc]) (show 0 ≤ 5-c by linarith only [uc]),uc]
  have hd : 0 < level d := by
    by_contra! hh
    nlinarith only [(level_eq d fd).1,ld,sq_nonneg (d-254),
      mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ 2*d+1 by linarith only [ld])]
  have r : Frame a b c d :=
    ⟨⟨fa,fc,by linarith only [ua,lc],same_branch fa fc (mul_pos_of_neg_of_neg ha hc)⟩,
     ⟨fb,fd,by linarith only [ub,ld],same_branch fb fd (mul_pos hb hd)⟩,
     (ha.trans hb).ne,ga,gb,gc,gd⟩
  have hdet := away_ok (det_ok sa wa sb wb) (by decide : (0:ℤ)<1) volume
  refine ⟨a,b,c,d,r,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    certify r a fa sa wa pair0,certify r b fb sb wb pair1⟩
  · rw [abs_le];constructor <;> linarith only [la,ua]
  · rw [abs_le];constructor <;> linarith only [lb,ub]
  · rw [abs_le];constructor <;> linarith only [lc,uc]
  · rw [abs_le];constructor <;> linarith only [ld,ud]
  · exact (by linarith only [ua,lb] : 2 ≤ -(a-b)).trans (neg_le_abs _)
  · exact (by linarith only [ua,lc] : 2 ≤ -(a-c)).trans (neg_le_abs _)
  · exact (by linarith only [ua,ld] : 2 ≤ -(a-d)).trans (neg_le_abs _)
  · exact (by linarith only [ub,lc] : 2 ≤ -(b-c)).trans (neg_le_abs _)
  · exact (by linarith only [ub,ld] : 2 ≤ -(b-d)).trans (neg_le_abs _)
  · exact (by linarith only [uc,ld] : 2 ≤ -(c-d)).trans (neg_le_abs _)
  simpa only [Int.cast_one,div_one] using hdet



/-! ## Integral trace via a four-dimensional rational span

We work with tuples. Stability under multiplication on the span is
closed under products by composition. This avoids any assumption that
the four roots generate the full ring of integers.
-/

abbrev Vec := Fin 4 → ℝ

def span4 (r z : Vec) : Prop :=
  ∃ a b c d : ℚ, ∀ i, z i=(a:ℝ)+b*r i+c*(r i)^2+d*(r i)^3

def stable (r : Vec) : Subring Vec where
  carrier := {v | ∀ z, span4 r z → span4 r (v*z)}
  one_mem' := by intro z h;simpa using h
  zero_mem' := by intro z _;exact ⟨0,0,0,0,by simp⟩
  add_mem' := by
    intro u v hu hv z hz
    obtain ⟨a,b,c,d,h⟩ := hu z hz
    obtain ⟨e,g,k,l,h'⟩ := hv z hz
    refine ⟨a+e,b+g,c+k,d+l,fun i => ?_⟩
    rw [add_mul,Pi.add_apply,h,h']
    push_cast
    ring
  neg_mem' := by
    intro u hu z hz
    obtain ⟨a,b,c,d,h⟩ := hu z hz
    refine ⟨-a,-b,-c,-d,fun i => ?_⟩
    rw [neg_mul,Pi.neg_apply,h]
    push_cast
    ring
  mul_mem' := by
    intro u v hu hv z hz
    rw [mul_assoc]
    exact hu _ (hv _ hz)

lemma stable_root (r : Vec) (hr : ∀ i, f (r i)=0) : r ∈ stable r := by
  rintro z ⟨a,b,c,d,h⟩
  refine ⟨-4961*d,a-7684*d,b+570*d,c+252*d,fun i => ?_⟩
  rw [Pi.mul_apply,h]
  push_cast
  have he := hr i
  unfold f at he
  linear_combination (d:ℝ)*he

lemma stable_rat (r : Vec) (q : ℚ) : (fun _ => (q:ℝ)) ∈ stable r := by
  rintro z ⟨a,b,c,d,h⟩
  refine ⟨q*a,q*b,q*c,q*d,fun i => ?_⟩
  rw [Pi.mul_apply,h]
  push_cast
  ring

def order (r : Vec) : Subring Vec where
  carrier := {v | v ∈ stable r ∧ ∀ i, IsIntegral ℤ (v i)}
  one_mem' := ⟨(stable r).one_mem,fun _ => isIntegral_one⟩
  zero_mem' := ⟨(stable r).zero_mem,fun _ => isIntegral_zero⟩
  add_mem' := by intro u v hu hv;exact ⟨(stable r).add_mem hu.1 hv.1,fun i => (hu.2 i).add (hv.2 i)⟩
  neg_mem' := by intro u hu;exact ⟨(stable r).neg_mem hu.1,fun i => (hu.2 i).neg⟩
  mul_mem' := by intro u v hu hv;exact ⟨(stable r).mul_mem hu.1 hv.1,fun i => (hu.2 i).mul (hv.2 i)⟩

lemma int_of_rat {s : ℝ} (hi : IsIntegral ℤ s) (q : ℚ) (he : s=q) :
    ∃ n : ℤ, s=(n:ℝ) := by
  have hh : IsIntegral ℤ (algebraMap ℚ ℝ q) := by rw [he] at hi;exact hi
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp hh)
  refine ⟨n,?_⟩
  rw [he,← hn]
  simp



lemma Opp.powers {x y : ℝ} (p : Opp x y) :
    x^2+y^2=253*level x+444 ∧ x^3+y^3=64358*level x+96330 := by
  have h := (level_eq x p.fx).2
  rw [← p.sum] at h ⊢
  constructor
  · linear_combination h-p.pair
  linear_combination (2*(x+y)+507)*h/2-3*(x+y)*p.pair/2

lemma trace_ok (r : Vec) (p : Opp (r 0) (r 2)) (q : Opp (r 1) (r 3))
    (hn : level (r 0) ≠ level (r 1)) : IntegralTrace (order r) := by
  rintro z ⟨hh,hi⟩
  have he : span4 r 1 := ⟨1,0,0,0,by simp⟩
  have hd : span4 r z := by simpa only [mul_one] using hh 1 he
  obtain ⟨a,b,c,d,h⟩ := hd
  have ht := (other_branch p.fx q.fx hn).1
  have h₁ : r 0+r 1+r 2+r 3=252 := by linear_combination p.sum+q.sum+ht
  have h₂ : r 0^2+r 1^2+r 2^2+r 3^2=253*252+888 := by
    linear_combination p.powers.1+q.powers.1+253*ht
  have h₃ : r 0^3+r 1^3+r 2^3+r 3^3=64358*252+192660 := by
    linear_combination p.powers.2+q.powers.2+64358*ht
  apply int_of_rat (IsIntegral.sum z (fun i _ => hi i))
    (4*a+252*b+(253*252+888)*c+(64358*252+192660)*d)
  rw [Fin.sum_univ_four,h,h,h,h]
  push_cast
  linear_combination (b:ℝ)*h₁+(c:ℝ)*h₂+(d:ℝ)*h₃



def other (r : Vec) := fun i => level (r i)-r i
def Xvec (r : Vec) := fun i => U (r i)
def Yvec (r : Vec) := fun i => W (r i)
def beta (r : Vec) (u v : ℤ) := fun i => (u:ℝ)-v*r i

lemma stable_div {r z : Vec} (h : z ∈ stable r) (n : ℕ) :
    (fun i => z i / (n:ℝ)) ∈ stable r := by
  have hm := (stable r).mul_mem h (stable_rat r (n:ℚ)⁻¹)
  simp only [Rat.cast_inv,Rat.cast_natCast] at hm
  simp only [div_eq_mul_inv]
  exact hm

lemma other_mem {r : Vec} (hr : ∀ i, f (r i)=0) : other r ∈ stable r := by
  let S := stable r
  have h := stable_root r hr
  have hh : (4*r^3-1010*r^2-1648*r+31560 : Vec) ∈ S :=
    S.add_mem (S.sub_mem (S.sub_mem
      (S.mul_mem (by exact_mod_cast natCast_mem S 4) (S.pow_mem h 3))
      (S.mul_mem (by exact_mod_cast natCast_mem S 1010) (S.pow_mem h 2)))
      (S.mul_mem (by exact_mod_cast natCast_mem S 1648) h))
      (by exact_mod_cast natCast_mem S 31560)
  have he := S.sub_mem (stable_div hh 127) h
  convert! he using 1

lemma vectors_mem {r z : Vec} (hz : z ∈ stable r) (hf : ∀ i, f (z i)=0) :
    Xvec z ∈ order r ∧ Yvec z ∈ order r := by
  let S := stable r
  have hD : (2*z+1 : Vec) ∈ S :=
    S.add_mem (S.mul_mem (by exact_mod_cast natCast_mem S 2) hz) S.one_mem
  have hW : (-3107-5347*z-741*z^2+3*z^3 : Vec) ∈ S :=
    S.add_mem (S.sub_mem (S.sub_mem
      (S.neg_mem (by exact_mod_cast natCast_mem S 3107))
      (S.mul_mem (by exact_mod_cast natCast_mem S 5347) hz))
      (S.mul_mem (by exact_mod_cast natCast_mem S 741) (S.pow_mem hz 2)))
      (S.mul_mem (by exact_mod_cast natCast_mem S 3) (S.pow_mem hz 3))
  have hi (i : Fin 4) := map_integral (x:=z i) (hf i)
  refine ⟨⟨?_,fun i => (hi i).1.1⟩,⟨?_,fun i => (hi i).2.1⟩⟩
  · convert! S.pow_mem (stable_div (S.pow_mem hD 2) 127) 2 using 1
  convert! stable_div hW 1016 using 1

lemma of_inverse {S : Subring Vec} {x z : Vec} (hx : x ∈ S) (hz : z ∈ S)
    (he : ∀ i, x i*z i=1) : UnitAt S x := by
  have hh : x⁻¹=z := by
    ext i
    exact inv_eq_of_mul_eq_one_right (he i)
  exact ⟨hx,hh.symm ▸ hz,fun i => left_ne_zero_of_mul_eq_one (he i)⟩


lemma units {r : Vec} (hp : ∀ i, Opp (r i) (other r i)) :
    UnitAt (order r) (Xvec r) ∧ UnitAt (order r) (Yvec r) := by
  have hr (i : Fin 4) := (hp i).fx
  have h := vectors_mem (stable_root r hr) hr
  have h' := vectors_mem (other_mem hr) (fun i => (hp i).fy)
  refine ⟨of_inverse h.1 h'.1 (fun i => (hp i).relative.1),
    of_inverse h.2 ((order r).neg_mem h'.2) ?_⟩
  intro i
  change W (r i) * -W (other r i)=1
  rw [mul_neg,(hp i).relative.2,neg_neg]

lemma unit_beta {r z : Vec} (hz : z ∈ stable r) (hf : ∀ i, f (z i)=0)
    (u v : ℤ) (he : form u v=1) : UnitAt (order r) (beta z u v) := by
  let S := order r
  have hmem : z ∈ S := ⟨hz,fun i => int_root (hf i)⟩
  have hm : beta z u v ∈ S := S.sub_mem (intCast_mem S u) (S.mul_mem (intCast_mem S v) hmem)
  let b := beta z u v
  let w : Vec := ((4*u^3-756*u^2*v-1140*u*v^2+7684*v^3:ℤ):Vec)-
    ((6*u^2-756*u*v-570*v^2:ℤ):Vec)*b+((4*u-252*v:ℤ):Vec)*b^2-b^3
  have hw : w ∈ S := S.sub_mem (S.add_mem
    (S.sub_mem (intCast_mem _ _) (S.mul_mem (intCast_mem _ _) hm))
    (S.mul_mem (intCast_mem _ _) (S.pow_mem hm _))) (S.pow_mem hm _)
  apply of_inverse hm hw
  intro i
  have ht := hf i
  unfold f at ht
  unfold form at he
  simp only [w,b,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.intCast_apply,beta]
  push_cast
  linear_combination he-(v:ℝ)^4*ht

def quotient (r : Vec) (u v : ℤ) := beta r u v * (beta (other r) u v)⁻¹

lemma ratio_unit {r : Vec} (hp : ∀ i, Opp (r i) (other r i))
    (u v : ℤ) (he : form u v=1) :
    UnitAt (order r) (quotient r u v) ∧ ∀ i,
      log (quotient r u v i)=log ((u:ℝ)-v*r i)-log ((u:ℝ)-v*other r i) := by
  have hr (i : Fin 4) := (hp i).fx
  have h := unit_beta (stable_root r hr) hr u v he
  have h' := unit_beta (other_mem hr) (fun i => (hp i).fy) u v he
  refine ⟨⟨(order r).mul_mem h.1 h'.2.1,?_,fun i =>
    mul_ne_zero (h.2.2 i) (inv_ne_zero (h'.2.2 i))⟩,?_⟩
  · unfold quotient
    rw [mul_inv,inv_inv]
    exact (order r).mul_mem h.2.1 h'.1
  intro i
  change log (beta r u v i * (beta (other r) u v i)⁻¹)=_
  rw [Real.log_mul (h.2.2 i) (inv_ne_zero (h'.2.2 i)),Real.log_inv,← sub_eq_add_neg]
  rfl


lemma paired (r : Vec) (p : Opp (r 0) (r 2)) (q : Opp (r 1) (r 3)) :
    (∀ i, Opp (r i) (other r i)) ∧
    other r 0=r 2 ∧ other r 1=r 3 ∧ other r 2=r 0 ∧ other r 3=r 1 := by
  have ha : other r 0=r 2 := by unfold other;linear_combination -p.sum
  have hb : other r 1=r 3 := by unfold other;linear_combination -q.sum
  have hc : other r 2=r 0 := by unfold other;linear_combination -p.swap.sum
  have hd : other r 3=r 1 := by unfold other;linear_combination -q.swap.sum
  refine ⟨?_,ha,hb,hc,hd⟩
  intro i
  fin_cases i
  · exact ha.symm ▸ p
  · exact hb.symm ▸ q
  · exact hc.symm ▸ p.swap
  exact hd.symm ▸ q.swap


def skew (x : Vec) : Prop := x 0+x 2=0 ∧ x 1+x 3=0

lemma opposite_logs {a b : ℝ} (h : a*b=1 ∨ a*b= -1) : log a+log b=0 := by
  have hn : a*b ≠ 0 := by rcases h with h|h <;> rw [h] <;> norm_num
  rw [← Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  rcases h with h|h <;> rw [h] <;> norm_num

lemma det_size {a b c d L R : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ R)
    (hc : |c| ≤ L) (hd : |d| ≤ R) :
    |a*b-c*d| ≤ 2*L*R := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hl := (abs_nonneg _).trans ha
  exact (add_le_add (mul_le_mul ha hb (abs_nonneg _) hl)
    (mul_le_mul hc hd (abs_nonneg _) hl)).trans_eq (by ring)

lemma grid_coordinates (x y b : Vec) (L : ℝ)
    (hx : skew x) (hy : skew y) (hb : skew b)
    (hu : ∀ i, |x i| ≤ 25) (hv : ∀ i, |y i| ≤ 25) (hw : ∀ i, |b i| ≤ 20*L)
    (hd : 1 ≤ |x 0*y 1-y 0*x 1|) :
    ∃ t : Fin 2 → ℝ, (∀ i, |t i| ≤ 1000*L) ∧
      ∀ i, b i=∑ j : Fin 2, t j*(![x,y] j i) := by
  let D := x 0*y 1-y 0*x 1
  have hn : D ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hd)
  let t := ![(b 0*y 1-b 1*y 0)/D,(b 1*x 0-b 0*x 1)/D]
  have hmag (p : ℝ) (h : |p| ≤ 2*(20*L)*25) : |p/D| ≤ 1000*L := by
    rw [abs_div]
    exact le_trans (div_le_self (abs_nonneg p) hd) (by linarith only [h])
  have ha : b 0=t 0*x 0+t 1*y 0 := by
    simp only [t,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp
    unfold D
    ring
  have ha' : b 1=t 0*x 1+t 1*y 1 := by
    simp only [t,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp
    unfold D
    ring
  refine ⟨t,?_,?_⟩
  · intro i
    fin_cases i
    · exact hmag _ (det_size (hw 0) (hv 1) (hw 1) (hv 0))
    exact hmag _ (det_size (hw 1) (hu 0) (hw 0) (hu 1))
  intro i
  rw [Fin.sum_univ_two]
  change b i=t 0*x i+t 1*y i
  fin_cases i
  · exact ha
  · exact ha'
  · change b 2=t 0*x 2+t 1*y 2
    linear_combination hb.1-ha-t 0*hx.1-t 1*hy.1
  change b 3=t 0*x 3+t 1*y 3
  linear_combination hb.2-ha'-t 0*hx.2-t 1*hy.2

lemma bounded_relation (S : Subring Vec) (hs : IntegralTrace S)
    (X Y b : Vec) (hX : UnitAt S X) (hY : UnitAt S Y) (hb : UnitAt S b)
    (h₁ : skew (fun i => log (X i))) (h₂ : skew (fun i => log (Y i)))
    (h₃ : skew (fun i => log (b i)))
    (hx : ∀ i, |log (X i)| ≤ 25) (hy : ∀ i, |log (Y i)| ≤ 25)
    (hd : 1 ≤ |log (X 0)*log (Y 1)-log (Y 0)*log (X 1)|)
    (L : ℝ) (hl : 1 ≤ L) (hm : ∀ i, |log (b i)| ≤ 20*L) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 10^12 ∧ ∃ m n : ℤ,
      |(m:ℝ)| ≤ 10^16*L ∧ |(n:ℝ)| ≤ 10^16*L ∧
      ∀ i, (h:ℝ)*log (b i)=(m:ℝ)*log (X i)+(n:ℝ)*log (Y i) := by
  obtain ⟨t,ht,he⟩ := grid_coordinates (fun i => log (X i)) (fun i => log (Y i))
    (fun i => log (b i)) L h₁ h₂ h₃ hx hy hm hd
  let w := ![X,Y]
  have hw (j : Fin 2) : UnitAt S (w j) := by fin_cases j; exact hX;exact hY
  have hw' (j : Fin 2) (i : Fin 4) : |log (w j i)| ≤ 25 := by fin_cases j;exact hx i;exact hy i
  have h (i : Fin 4) : log (b i)=∑ j, t j*log (w j i) := by
    simpa [Fin.sum_univ_two,w] using he i
  obtain ⟨k,hk,hkl,c,hc,hh⟩ := force_relation hs (by decide) (by decide) b w hb hw hw' t h
  have hbound (i : Fin 2) : |(c i:ℝ)| ≤ 10^16*L := by
    linarith only [hc i,ht i,hl]
  refine ⟨k,hk,hkl,c 0,c 1,hbound 0,hbound 1,?_⟩
  intro i
  simpa [w,Fin.sum_univ_two] using hh i


lemma small_gap {u v a b : ℝ} (hv : 1000 ≤ |v|)
    (ha : |u-v*a| ≤ 1) (hb : 2 ≤ |a-b|) : |v| ≤ |u-v*b| := by
  have h := abs_sub (u-v*b) (u-v*a)
  rw [show u-v*b-(u-v*a)=v*(a-b) by ring,abs_mul] at h
  have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg v)
  linarith only [h,hh,ha,hv]

lemma beta_upper {u v a b : ℝ} (hv : 1000 ≤ |v|)
    (ha : |u-v*a| ≤ 1) (hla : |a| ≤ 300) (hlb : |b| ≤ 300) :
    |u-v*b| ≤ |v|^2 := by
  have h := abs_add_le (u-v*a) (v*(a-b))
  rw [show u-v*a+v*(a-b)=u-v*b by ring,abs_mul] at h
  have ht := (abs_sub a b).trans (add_le_add hla hlb)
  have hh := mul_le_mul_of_nonneg_left ht (abs_nonneg v)
  nlinarith only [ha,h,hh,hv,sq_nonneg (|v|-1000)]


lemma close_factor {a b c d : ℝ} (hp : a*b*c*d=1) :
    |a| ≤ 1 ∨ |b| ≤ 1 ∨ |c| ≤ 1 ∨ |d| ≤ 1 := by
  by_contra! h
  have h₁ := one_lt_mul_of_lt_of_le h.1 h.2.1.le
  have hh := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le h₁ h.2.2.1.le) h.2.2.2.le
  rw [← abs_mul,← abs_mul,← abs_mul,hp,abs_one] at hh
  exact lt_irrefl _ hh

lemma sizes {V : Vec} {L : ℝ} (hp : V 0*V 1*V 2*V 3=1)
    (h : ∀ i, log (V i) ≤ 2*L) (hl : 1 ≤ L) : ∀ i, |log (V i)| ≤ 10*L := by
  have hn := ne_zero_of_eq_one hp
  have h₁ := left_ne_zero_of_mul hn
  have h₂ := left_ne_zero_of_mul h₁
  have hs : log (V 0)+log (V 1)+log (V 2)+log (V 3)=0 := by
    rw [← Real.log_mul (left_ne_zero_of_mul h₂) (right_ne_zero_of_mul h₂),
      ← Real.log_mul h₂ (right_ne_zero_of_mul h₁),← Real.log_mul h₁ (right_ne_zero_of_mul hn),
      hp,Real.log_one]
  intro i
  have lo : -(10*L) ≤ log (V i) := by
    fin_cases i
    · change -(10*L) ≤ log (V 0)
      linarith only [hl,hs,h 1,h 2,h 3]
    · change -(10*L) ≤ log (V 1)
      linarith only [hl,hs,h 0,h 2,h 3]
    · change -(10*L) ≤ log (V 2)
      linarith only [hl,hs,h 0,h 1,h 3]
    change -(10*L) ≤ log (V 3)
    linarith only [hl,hs,h 0,h 1,h 2]
  exact abs_le.mpr ⟨lo,by linarith only [hl,h i]⟩

lemma log_diff {x y L : ℝ} (hx : |x| ≤ 10*L) (hy : |y| ≤ 10*L) : |x-y| ≤ 20*L :=
  (abs_sub _ _).trans ((add_le_add hx hy).trans_eq (by ring))


lemma compare_point (u v : ℝ) {x y z t : ℝ}
    (hx : |u-v*x| ≤ 1) (hxy : 2 ≤ |x-y|) (hxz : 2 ≤ |x-z|) (hxt : 2 ≤ |x-t|)
    (hv : 10^500 < |v|) (hf : f x=0) (p : Opp y z) (hap : level y ≠ level x)
    (he : (u-v*x)*(u-v*y)*(u-v*z)*(u-v*t)=1)
    (hd : Separation (log (U y)) (log (W y)))
    {k : ℕ} (hk : 0 < k) (hl : k ≤ 10^12) (m n : ℤ)
    (hm : |(m:ℝ)| ≤ 10^16*log |v|) (hn : |(n:ℝ)| ≤ 10^16*log |v|)
    (hlin : (k:ℝ)*(log (u-v*y)-log (u-v*z))=(m:ℝ)*log (U y)+n*log (W y)) :
    False := by
  have hh := denom_large hv
  have hbp := small_gap hh hx hxy
  have hcp := small_gap hh hx hxz
  have htp := small_gap hh hx hxt
  have h₀ : |u-v*x| * |v|^2 ≤ 8 := by
    rw [sq]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hbp hcp (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    rw [← mul_assoc,← abs_mul,← abs_mul]
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ |u-v*t| by linarith only [hh,htp])
      (abs_nonneg ((u-v*x)*(u-v*y)*(u-v*z)))
    rw [mul_one,← abs_mul,he,abs_one] at h
    exact h.trans (by norm_num)
  have hne := left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (ne_zero_of_eq_one he)))
  have hwide : 10^16*log |v| ≤ 10^28*log |v| := by
    linarith only [log_large_denom hv]
  exact cannot_approximate hd hv ((by norm_num : (1:ℝ) ≤ 2).trans hxy)
    ((by norm_num : (1:ℝ) ≤ 2).trans hxz) p.distinct hne h₀ (k:=4) (by decide) (by decide)
    hk hl (by simpa only [Nat.cast_ofNat] using cross_log hf p hap)
    m n (hm.trans hwide) (hn.trans hwide) hlin



lemma relation (r : Vec) (p : Opp (r 0) (r 2)) (q : Opp (r 1) (r 3))
    (ha : level (r 0) ≠ level (r 1)) (hg : ∀ i, Good (r i))
    (hd : 1 ≤ |log (U (r 0))*log (W (r 1))-log (W (r 0))*log (U (r 1))|)
    (u v : ℤ) (he : form u v=1) (hl : 1 ≤ log |(v:ℝ)|)
    (hb : ∀ i, |log (beta r u v i)| ≤ 10*log |(v:ℝ)|) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 10^12 ∧ ∃ m n : ℤ,
      |(m:ℝ)| ≤ 10^16*log |(v:ℝ)| ∧ |(n:ℝ)| ≤ 10^16*log |(v:ℝ)| ∧
      (k:ℝ)*(log (beta r u v 0)-log (beta r u v 2))=(m:ℝ)*log (U (r 0))+n*log (W (r 0)) ∧
      (k:ℝ)*(log (beta r u v 1)-log (beta r u v 3))=(m:ℝ)*log (U (r 1))+n*log (W (r 1)) := by
  obtain ⟨hp,h₀,h₁,h₂,h₃⟩ := paired r p q
  obtain ⟨hX,hY⟩ := units hp
  obtain ⟨hV,hh⟩ := ratio_unit hp u v he
  let Z := quotient r u v
  have h0 : log (Z 0)=log (beta r u v 0)-log (beta r u v 2) := by
    simp only [Z,hh,h₀,beta]
  have h1 : log (Z 1)=log (beta r u v 1)-log (beta r u v 3) := by
    simp only [Z,hh,h₁,beta]
  have h2 : log (Z 2)=log (beta r u v 2)-log (beta r u v 0) := by
    simp only [Z,hh,h₂,beta]
  have h3 : log (Z 3)=log (beta r u v 3)-log (beta r u v 1) := by
    simp only [Z,hh,h₃,beta]
  have hx : skew (fun i => log (Xvec r i)) :=
    ⟨opposite_logs (.inl p.relative.1),opposite_logs (.inl q.relative.1)⟩
  have hy : skew (fun i => log (Yvec r i)) :=
    ⟨opposite_logs (.inr p.relative.2),opposite_logs (.inr q.relative.2)⟩
  have hz : skew (fun i => log (Z i)) := by
    exact ⟨show log (Z 0)+log (Z 2)=0 by rw [h0,h2];ring,
      show log (Z 1)+log (Z 3)=0 by rw [h1,h3];ring⟩
  have hmag (i : Fin 4) : |log (Z i)| ≤ 20*log |(v:ℝ)| := by
    fin_cases i
    · exact h0.symm ▸ log_diff (hb 0) (hb 2)
    · exact h1.symm ▸ log_diff (hb 1) (hb 3)
    · exact h2.symm ▸ log_diff (hb 2) (hb 0)
    exact h3.symm ▸ log_diff (hb 3) (hb 1)
  obtain ⟨k,hk,hk',m,n,hm,hn,hlin⟩ := bounded_relation (order r) (trace_ok r p q ha)
    (Xvec r) (Yvec r) Z hX hY hV hx hy hz (fun i => (hg i).1)
    (fun i => (hg i).2.1) hd _ hl hmag
  refine ⟨k,hk,hk',m,n,hm,hn,?_,?_⟩
  · rw [← h0];exact hlin 0
  rw [← h1];exact hlin 1


set_option maxHeartbeats 1700000 in
theorem no_point (u v : ℤ) (hv : 10^500 < |v|)
    (hu : u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1) : False := by
  obtain ⟨a,b,c,d,h⟩ := quartet
  let r : Vec := ![a,b,c,d]
  have hr (i : Fin 4) : f (r i)=0 := by
    fin_cases i;exact h.p.fx;exact h.q.fx;exact h.p.fy;exact h.q.fy
  have hg (i : Fin 4) : Good (r i) := by
    fin_cases i;exact h.ga;exact h.gb;exact h.gc;exact h.gd
  let V := beta r u v
  let Q := |(v:ℝ)|
  have hq : 10^500 < Q := by
    have h' : ((10^500:ℤ):ℝ) < ((|v|:ℤ):ℝ) := Int.cast_lt.mpr hv
    rw [Int.cast_pow,Int.cast_ofNat,Int.cast_abs] at h'
    exact h'
  have hl := log_large_denom hq
  have hq' := denom_large hq
  have hf : form u v=1 := by unfold form;exact_mod_cast hu
  have hp : V 0*V 1*V 2*V 3=1 := (factor_four h.p h.q h.apart u v).trans hf
  have hh := close_factor hp
  obtain ⟨t,h₀,h₁⟩ : ∃ t : ℝ, |t| ≤ 300 ∧ |(u:ℝ)-v*t| ≤ 1 := by
    rcases hh with hh|hh|hh|hh
    · exact ⟨a,h.ba,hh⟩
    · exact ⟨b,h.bb,hh⟩
    · exact ⟨c,h.bc,hh⟩
    exact ⟨d,h.bd,hh⟩
  have hV := unit_beta (stable_root r hr) hr u v hf
  have hub (i : Fin 4) : log (V i) ≤ 2*log Q := by
    have hroot : |r i| ≤ 300 := by fin_cases i;exact h.ba;exact h.bb;exact h.bc;exact h.bd
    have he : |V i| ≤ Q^2 := beta_upper hq' h₁ h₀ hroot
    have ht := Real.log_le_log (abs_pos.mpr (hV.2.2 i)) he
    rw [Real.log_abs,Real.log_pow] at ht
    norm_num only [Nat.cast_ofNat] at ht
    exact ht
  obtain ⟨k,hk,hk',m,n,hm,hn,ha,hb⟩ :=
    relation r h.p h.q h.apart hg h.det u v hf hl (sizes hp hub hl)
  have flip {x y : ℝ} (he : 2 ≤ |x-y|) : 2 ≤ |y-x| := by rw [abs_sub_comm];exact he
  rcases hh with hh|hh|hh|hh
  · have he : V 0*V 1*V 3*V 2=1 := by linear_combination hp
    exact compare_point u v (x:=a) (y:=b) (z:=d) (t:=c) hh h.ab h.ad h.ac
      hq h.p.fx h.q h.apart.symm he h.second hk hk' m n hm hn hb
  · have he : V 1*V 0*V 2*V 3=1 := by linear_combination hp
    exact compare_point u v (x:=b) (y:=a) (z:=c) (t:=d) hh (flip h.ab) h.bcGap h.bdGap
      hq h.q.fx h.p h.apart he h.first hk hk' m n hm hn ha
  · have he : V 2*V 1*V 3*V 0=1 := by linear_combination hp
    exact compare_point u v (x:=c) (y:=b) (z:=d) (t:=a) hh (flip h.bcGap) h.cd (flip h.ac)
      hq h.p.fy h.q (by rw [← h.p.same];exact h.apart.symm) he h.second hk hk' m n hm hn hb
  have he : V 3*V 0*V 2*V 1=1 := by linear_combination hp
  exact compare_point u v (x:=d) (y:=a) (z:=c) (t:=b) hh (flip h.ad) (flip h.cd) (flip h.bdGap)
    hq h.q.fy h.p (by rw [← h.q.same];exact h.apart) he h.first hk hk' m n hm hn ha


end Quartic

/-!
# Finite denominator certificates for integral binary quartics

For x,y positive integers one weighted denominator is r*x+s*y.
A positive-coefficient test excludes x ≤ k*y. The coordinates at
the next step are y and x-k*y. Only the list of k's is provided.
-/
namespace QuarticCones

def form (a b c d e x y : ℤ) := a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+e*y^4

def clear (a b c d e : ℤ) : Bool :=
  decide ((2 ≤ a ∧ 8 ≤ b ∧ 12 ≤ c ∧ 8 ≤ d ∧ 2 ≤ e) ∨
          (a ≤ -2 ∧ b ≤ -8 ∧ c ≤ -12 ∧ d ≤ -8 ∧ e ≤ -2))

lemma large {a b c d e x y : ℤ} (ha : 2 ≤ a) (hb : 8 ≤ b)
    (hc : 12 ≤ c) (hd : 8 ≤ d) (he : 2 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*(x+y)^4 ≤ form a b c d e x y := by
  have h₁ := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ x^4)
  have h₂ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x^3*y)
  have h₃ := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ x^2*y^2)
  have h₄ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ x*y^3)
  have h₅ := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ y^4)
  unfold form
  linear_combination h₁+h₂+h₃+h₄+h₅

lemma clear_sound {a b c d e x y : ℤ} (h : clear a b c d e = true)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 2*(x+y)^4 ≤ |form a b c d e x y| := by
  simp only [clear,decide_eq_true_eq] at h
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩|⟨h₁,h₂,h₃,h₄,h₅⟩
  · exact (large h₁ h₂ h₃ h₄ h₅ hx hy).trans (le_abs_self _)
  have hh := large (a:= -a) (b:= -b) (c:= -c) (d:= -d) (e:= -e)
    (by omega) (by omega) (by omega) (by omega) (by omega) hx hy
  rw [show form (-a) (-b) (-c) (-d) (-e) x y = -form a b c d e x y by unfold form;ring] at hh
  exact hh.trans (neg_le_abs _)

lemma cut {a b c d e k x y : ℤ}
    (hok : clear (form a b c d e k 1) (b*k^3+2*c*k^2+3*d*k+4*e)
      (c*k^2+3*d*k+6*e) (d*k+4*e) e = true)
    (hx : 0 < x) (hy : 0 < y) (he : |form a b c d e x y| = 1) :
    k*y < x := by
  by_contra! h
  have hk : 0 < k := pos_of_mul_pos_left (hx.trans_le h) hy.le
  have h₁ := clear_sound hok hx.le (sub_nonneg.mpr h)
  have hid : form (form a b c d e k 1) (b*k^3+2*c*k^2+3*d*k+4*e)
      (c*k^2+3*d*k+6*e) (d*k+4*e) e x (k*y-x) =
      k^4*form a b c d e x y := by unfold form;ring
  rw [hid,abs_mul,he,mul_one,abs_of_pos (by positivity : 0 < k^4),
      show x+(k*y-x)=k*y by ring,mul_pow] at h₁
  have h₂ := one_le_pow₀ (by omega : 1 ≤ y) (n:=4)
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ k^4),
    show 0 < k^4 by positivity]

def check (N : ℤ) : List ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | [],_,_,_,_,_,r,s => decide (N < r+s)
  | k::ks,a,b,c,d,e,r,s =>
    let q := (k:ℤ)
    let A := form a b c d e q 1
    clear A (b*q^3+2*c*q^2+3*d*q+4*e) (c*q^2+3*d*q+6*e) (d*q+4*e) e &&
      check N ks A (4*a*q^3+3*b*q^2+2*c*q+d) (6*a*q^2+3*b*q+c) (4*a*q+b) a (r*q+s) r

lemma check_sound {N a b c d e r s x y : ℤ} {ks : List ℕ}
    (h : check N ks a b c d e r s = true) (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hy : 0 < y) (he : |form a b c d e x y| = 1) :
    N < r*x+s*y := by
  induction ks generalizing a b c d e r s x y with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    have h₁ := mul_le_mul_of_nonneg_left (by omega : 1 ≤ x) hr.le
    have h₂ := mul_le_mul_of_nonneg_left (by omega : 1 ≤ y) hs.le
    linarith only [h,h₁,h₂]
  | cons k ks ih =>
    simp only [check,Bool.and_eq_true] at h
    have hz := sub_pos.mpr (cut h.1 hx hy he)
    have h₁ := ih h.2 (by positivity) hr hy hz (by
      rw [show form (form a b c d e k 1) (4*a*(k:ℤ)^3+3*b*(k:ℤ)^2+2*c*k+d)
        (6*a*(k:ℤ)^2+3*b*k+c) (4*a*k+b) a y (x-(k:ℤ)*y) =
          form a b c d e x y by unfold form;ring]
      exact he)
    linarith only [h₁]


def pathA : List ℕ := [
    0,1,1,1,3,3,3,16,4,1,2,17,4,1,4,1,1,2,9,2,4,1,4,3,31,3,6,23,1,1,1,1,1,
    1,6,2,4,1,6,1,4,5,5,1,1,1,1,1,1,10,3,2,1,3,1,1,2,8,11,1,3,1,1,1,6,2,
    51,1,1,109,1,2,1,1,2,1,1,8,1,2,1,1,4,1,1,9,4,1,56,1,2,2,2,2,1,3,21,47,2,
    1,3,2,36,1,1,7,1,3,45,1,2,2,1,1,1,2,1,1,2,2,9,5,3,1,3,11,3,1,1,1,478,1,
    9,1,3,4,1,1,4,1,1,1,1,3,1,8,2,3,16,251,3,2,1,5,1,2,3,6,4,11,1,11,3,7,1,
    19,2,4,1,19,1,88,13,12,1,4,74,1,3,10,2,1,1,4,2,1,2,3,7,11,1,2,10,1,1,2,1,10,
    1,1,1,3,8,3,3,16,3,3,3,2,1,1,1,1,1,1,2,5,12,1,1,17,1,1,34548,2,358,4,1,2,1,
    3,1,3,17,7,3,3,10,1,1254,2,1,1,1,2,1,2,1,12,1,1,1,5,1,14,2,1,2,1,31,4,4,1,
    1,3,1,1,1,1,4,1,13,4,7,14,2,1,13,1,2,1,1,1,1,4,2,1,2,2,3,1,1,3,1,2,1,
    1,1,5,1,1,1,1,1,7,1,1,1,2,4,5,2,4,17,1,1,1,6,1,4,2,3,14,1,9,2,1,13,5,
    7,2,13,1,8,2,12,1,1,5,3,3,3,1,6,4,3,1,11,7,10,2,1,4,1,6,33,1,55,7,3,1,3,
    3,1,6,1,1,30,7,1,12,2,1,43,1,1,3,1,1,1,1,2,1,2,1,1,3,11,1,1,1,1,1,1,2,
    2,1,2,1,1,2,7,1,2,2,5,1,2,18,1,1,3,1,4,1,2,1,4,2,3,1,5,1,3,3,12,1,4,
    1,4,2,1,1,2,5,1,13,1,3,2,3,1,1,1,1,1,1,89,1,12,4,1,1,1,11,2,1,2,9,2,4,
    4,13,1,1,1,1,4,1,1,9,1,83,7,15,1,1,40,7,1,163,8,4,2,24,1,364,1,1,1,2,126,1,1,
    1,2,2,2,1,1,12,5,1,5,2,1,1,1,1,1,2,1,10,2,69,7,12,1,2,4,1,6,2,1,4,4,1,
    3,1,1,1,2,2,1,2,33,2,3,1,2,1,5,6,2,5,3,6,5,1,5,10,15,1,6,2,1,1,2,1,3,
    1,4,1,1,3,3,1,2,7,2,6,3,7,2,1,1,1,1,1,11,11,1,8,1,57,1,1,5,1,2,6,1,37,
    1,19,1,8,1,2,1,1,1,3,3,11,2,6,6,1,16,2,2,7,1,2,5,3,4,361,1,2,1,3,2,85,1,
    1,3,2,15,1,2,11,20,1,3,3,2,1,1,1,54,1,1,5,1,1,3,1,58,2,10,5,5,1,4,1,1,1,
    4,1,16,3,2,1,2,1,2,3,4,1,1,11,1,2,6,1,1,1,2,10,1,9,2,4,1,12,2,7,3,8,4,
    1,2,2,11,1,3,1,5,1,8,1,2,3,6,1,4,3,2,1,5,2,10,10,5,1,4,1,1,2,2,4,4,1,
    1,3,1,10,1,4,1,1,2,15,1,7,1,19,1,97,4,129,3,1,1,2,1,1,4,4,5,2,2,149,1,2,1,
    8,1,18,3,1,1,1,2,1,2,1,1,5,2,1,11,11,6,1,3,5,15,1,28,9,1,1,2,3,1,1,26,17,
    1,3,3,5,2,12,1,1,1,10,1,2,1,37,2,2,2,8,6,1,1,1,1,5,40,1,63,1,1,1,9,1,2,
    1,1,40,2,16,1,1,1,7,1,1,36,1,3,1,66,1,22,1,5,2,2,1,1,1,2,1,3,4,1,38,1,35,
    3,1,2,1,6,1,8,2,3,3,1,21,2,5,4,2,1,14,62,1,7,1,1,1,1,6,1,4,1,3,9,1,13,
    4,6,1,1,1,3,4,2,5,1,7,1,7,5,1,8,1,2,5,2,1,10,2,1,3,1,1,1,27,4,14,2,1,
    2,1,7,1,2,3,8,13,9,1,1,3,3,377,2,1,1,3,1,9,6,2,4,2,1,1,3,8,2,1,1,2,4,
    1,1,1,1,8,1,1,1,2,1,5,6,3,2,4,2,1,1,2,1,69,1,12]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathA_path : check (10^500) pathA 12080 25568 9240 (-10184) (-5935) 1 1 = true := by decide +kernel

def pathB : List ℕ := [
    1,1,1,1,50,2,2,7,1,19,1,1,413,2,3,1,4,1,12,3,1,1,1,1,6,40,9,1,2,5,3,1,2,
    101,1,1,14,1,2,1,1,1,2,1,2,1,4,2,243,1,2,1,1,9,1,1,7,1,3,1,1,1,1,3,2,17,
    5,1,9,1,2,75,1,2,1,15,14,10,1,2,1,3,5,6,1,1,2,2,1,3,2,2,1,1,1,6,1,3,2,
    1,3,3,1,1,2,127,3,1,1,3,4,4,2,3,1,1,6,1,7,1,3,1,1,1,2,1,13,1,2,11,1,4,
    1,3,2,3,1,1,2,1,1,42,1,6,3,6,1,81,2,3,4,2,1,1,1,3,4,4,1,7,2,7,2,7,1,
    1,3,6,3,36,29,7,4,3,1,2,3,2,1,20,3,1,8,2,1,6,1,1,6,1,1,2,1,2,1,2,3,9,
    3,63,1,1,2,1,8,2,8,1,1,2,6,1,1,1,7,1,2,1,2,1,1,104,2,1,1,1,4,1,1,7,3,
    11,1,2,32,3,1,2,1,2,9,1,1,1,1,6,4,1,9,1,6,29,1,1,1,2,10,16,2,6,1,1,6,3,
    6,1,2,8,11,12,7,2,1,1,3,1,3,3,1,1,4,2,1,1,33,1,32,2,7,1,1,13,2,11,3,1,1,
    4,2,336,1,15,1,2,1,3,7,1,3,10,4,1,2,5,11,2,1,1,2,1,8,40,2,1,771,1,1,4,4,8,
    1,2,5,2,2,1,1,1,2,1,1,1,2,1,3,1,1,1,1,1,1,55,1,5,71,30,1,6,1,1,3,5,90,
    1,7,1,6,2,9,1,1,1,25,4,5,2,2,2,3,2,1,1,1,1,9,1,2,1,371,1,52,3,6,1,2,2,
    25,1,132,1,2,4,1,4,1,1,1,8,16,1,3,1,5,3,1,6,8,4,31,2,2,2,11,4,4,1,1,4,1,
    4,1,1,2,3,1,2,2,1,13,1,1,2,8010,2,3,1,3,3,1,2,3,2,2,116,14,1,1,29,1,6,1,1,
    15,1,1,3,1,2,3,1,2,8,1,3,2,8,1,1,11,1,31,3,1,2,1,2,3,1,1,2,5,1,3,1,5,
    1,8,20,5,1,1,2,4,7,1,5,107,5,5,3,1,6,1,162,1,45,1,1,1,1,5,1,1,59,3,1,5,3,
    2,2,6,25,1,1,1,2,6,2,1,10,2,2,2,1,2,2,2,1,1,1,12,31,12,2,1,1,1,4,2,1,1,
    1,1,12,13,1,3,2,1,3,2,8,1,1,6,1,1,8,10,1,2,120,41,18,1,3,4,1,2,112,1,20,7,1,
    1,3,1,1,4,3,1,7,8,1,4,1,1,74,1,2,3,2,3,7,1,2,9,37,2,12,6,2,1,1,9,1,3,
    8,2,1,1,78,4,1,1,4,1,5,1,5,7,2,4,1,2,11,54,1,1,7,2,1,3,5,2,7,14,1,2,1,
    10,1,1,2,13,1,6,1,1,3,1,3,9,3,1,7,3,3,1,1,1,4,2,2,13,4,3,1,1,11,1,1,10,
    4,11,6,1,1,2,1,173,17,1,9,1,1,103,3,7,1,4,1,3,1,1,1,28,11,1,7,6,6,1,6,1,2,
    2,2,8,2,2,4,5,2,1,1,6,4,5,475,1,21,1,1,11,2,2,7,2,9,27,1,1,2,1,1,1,2,6,
    2,1,3,1,1,1,1,2,2,1,5,4,1,2,2,5,2,1,2,1,1,19,1,1,15,3,9,7,1,5,4,1,1,
    1,4,1,13,1,1,1,2,6,1,2,11,1,11,3,7,1,1,2,3,3,1,1,1,5,1,1,3,3,21,1,2,2,
    24,2,1,5,1,3,1,6,1,2,6,10,1,31,21,1,6,4,1,1,11,2,4,1,1,1,20,1,1,1,7,1,1,
    3,1,1,4,1,2,1,3,1,1,4,13,1,52,5,9,1,1,2,4,2,2,2,3,1,1,3,1,1,5,1,1,6,
    1,1,3,1,1,9,1,3,1,4,1,1,2,1,1,2,1,7,2,1,2,1,4,2,1,3,19,1,1,55,2,21,2,
    3,1,1,1,3,3,1,165,1,1,1,1,6,27,2,15,1,24,1,2,3,2,1,9,6,2,9,2,1,1,9,1,1,
    17,3,1,1,2,4,20,2,4,2,7,1,2,1,2,1,3]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathB_path : check (10^500) pathB (-3040) (-4096) 6144 12160 4961 1 1 = true := by decide +kernel

def pathC : List ℕ := [
    0,8,6,1,1,1,1,3,5,1,2,21,3,1,1,3,1,15,4,1,652,1,7,1,7,1,5,9,1,1,6,1,5,
    1,6,7,2,19,6,6,1,3,3,2,1,4,1,1,2,9,4,1,1,4,6,1,1,1,4,2,2,1,33,3,4,3,
    1,1,2,1,1,3,13,1,1,2,2,6,3,2,12,3,4,1,16,2,2,15,2,1,3,1,1,24,2,1,2,3,2,
    10,1,43,2,11,5,1,3,3,1,47,11,132,1,4,12,1,2,1,3,32,1,1,49,2,1,12,1,4,1,2,170,1,
    1,7,1,1,10,3,15,1,26,2,1,1,1,1,4,1,42,2,1,6,28,1,2,10,6,1,2,1,8,1,8,1,38,
    1,2,12,1,123,1,1,2,2,3,1,2,1,5,1,3,2,1,8,3,1,6,2,8,1,1,17,6,16,1,1,2,1,
    9,1,2,2,1,1,3,1,9,70,12,1,1,1,1,1,1,4,271,1,4,1,1,1,4,3,2,1,1,18,18,4,3,
    2,1,14,1,2,12,5,3,2,9,2,4,1,2,4,1,38,3,1,9,2,1,1,462,16,1,1,4,1,1,1,10,2,
    6,1,3,5,2,2,3,1,1,45,1,5,2,2,7,2,2,7,1,1,1,3,7,1,2,2,1,1,70,3,6,1,5,
    1,1,2,87,4,1,44,1,6,1,1,2,1,2,4,2,2,2,2,1,4,3,3,1,1,1,1,1,1,1,38,2,2,
    3,1,2,7,1,2,13,1,1,4,1,1,4,13,7,1,1,6,1,1,4,1,1,27,2,14,1,1,1,4,1,1,1,
    241,4,1,1,1,3,4,3,2,1,1,12,20,2,17,12,4,9,1,2,1,1,2,1,10,5,2,1,10,1,1,2,2,
    3,16,7,2,20,1,2,3,53,1,4,2,3,3,1,1,1,1,1,11,2,1,4,9,1,5,5,20,1,1,18,2,1,
    11,1,2,1,2,1,1,1,1,1,1,1,2,545,3,243,1,2,1,1,24,7,7,9,1,3,2,1,1,3,2,1,1,
    2,1,1,25,4,2,20,1,15,2,1,4,2,3,4,7,5,4,3,1,7,10,1,2,2,1,1,1,7,2,1,1,3,
    1,1,7,1,14,2,1,4,1,3,1,12,2,5,1,1,1,1,3,1,1,83,2,3,1,6,1,2,1,2,2,3,1,
    1,1,4,1,6,3,1,1,1,4,2,1,6,1,3,1,2,33,4,7,2,5,1,1,24,5,1,2,1,2,1,7,1,
    5,1,2,2,3,1,13,2,1,1,3,1,1,1,6,3,7,1,84,79,1,1,7,1,1,5,1,1,4,6,2,14,5,
    1,1,22,2,1,32,7,2,1,1,1,3,4,13,1,1,1,1,1,2,4,2,2,1,1,1,1,2,1,6,1,2,1,
    4,10,3,1,18,2,1,2,1,33,3,1,1,50,1,3,1,4,1,4,1,2,1,1,8,2,13,6,1,3,4,1,20,
    1,3,67,1,1,2,1,3,9,1,12,1,22,1,1,2,5,3,2,2,2,1,2,16,2,1,1,1,3,2,8,1,4,
    1,1,1,2,1,2,1,3,4,13,1,7,1,5,106,1,1,66,2,1,4,3,1,2,11,43,27,1,1,1,3,10,1,
    38,1,2,6,1,1,3,2,1,2,1,70,1,1,4,2,1,3,3,1,1,1,1,11,6,1,1,3,1,13,5,1231,2,
    2,3,6,18,6,1,1,1,10,5,1,3,6,2,33,3,2,6,1,2,2,1,4,1,28,31,1,3,1,4,14,4,2,
    44,10,1,2,1,1,1,1,1,9,4,2,1,3,1,1,1,2,3,2,1,5,1,3,13,4,1,1,6,2,2,1,1,
    8,33,1,8,1,5,2,2,14,3,4,29,2,2,1,1,1,5,23,2,2,5,1,1,1,28,1,1,5,1,1,1,1,
    1,2,1,1,1,57,1,96,1,1,2,2,2,1,1,9,15,8,2,1,5,5,1,2,1,16,1,56,3,16,2,2,1,
    1,3,2,1,1,10,2,3,5,1,3,1,1,7,1,4,1,1,7,187,7,1,5,1,22,2,190,2,63,55,53,5,2,
    1,3,2,3,1,1,1,1,3,4,1,4,5,4,3,1,2,1,1,1,1,1,1,2,2,1,52,4,6,14,4,3,1,
    2,3,2,5,4,11,8,3]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathC_path : check (10^500) pathC 10705 34104 34584 9440 (-1744) 1 1 = true := by decide +kernel

def pathD : List ℕ := [
    7,12,51,3,1,8,3,6,1,7,1,3,1,38,2,4,1,1,1,8,3,24,2,1,1,1,4,20,5,1,4,39,1,
    5,3,6,3,3,12,2,446,1,1,1,90,2,1,3,2,1,6,1,1,1,3,2,12,2,6,1,1,1,15,1,3,3,
    4,1,5,4,6,55,4,1,2,1,6,1,99,130,1,3,11,9,1,5,8,1,1,2,3,3,1,1,1,1,1,1,7,
    2,3,3,1,16,9,3,2,3,2,2,3,1,1,1,4,2,2,1,1,10,1,9,148,1,1,3,1,2,3,3,8,1,
    1,1,5,3,2,2,1,2,1,5,3,12,1,14,1,3,1,3,1,2,3,1,142,2,1,2,4,4,5,1,1,1,10,
    1,2,1,1,3,1,1,1,1,1,1,9,1,3,2,2,1,3,1,1,23,1,2,15,3,1,3,3,1,4,2,2,2,
    1,1,4,1,3,14,1,12,1,3,1,202,5,3,1,3,49,1,1,1,1,8,1,12,2,5,1,1,2,1,1,19,1,
    160,20,1,2,1,1,2,21,1,1,1,1,1,4,10,6,12,1,4,2,1,7,4,7,9,5,19,4,1,2,39,9,1,
    12,1,6,3,4,1,2,1,1,1,2,15,6,3,1,1,2,2,3,1,2,1,6,1,15,4,5,1,2,1,1,4,11,
    1,2,1,5,3,18,1,1,3,3,16,19,1,5,7,1,2,18,1,5,2,10,1,7,3,2,5,1,2,1,8,37,2,
    2,10,4,1,1,1,1,1,2,1,1,7,4,7,68,1,1,1,2,1,1,1,1,3,1,1,1,53,1,2,10,2,62,
    8,2,7,1,2,5,5,1,2,2,1,1,2,1,1,8,17,1,30,1,1,1,36,1,4,4,57,2,1,1,2,2,3,
    1,2,1,14,2,1,3,1,1065,2,376,1,3,1,7,686,1,24,1,3,4,16,1,1,62,1,1,3,2,126,1,14,6,
    4,10,37,17,1,2,1,2,1,1,1,1,31,2,6,2,4,2,61,7,1,1,1,8,1,10,1,1,5,7,1,61,1,
    2,2,1,1,7,1,1,4,2,1,1,3,2,1,5,1,1,8,2,2,5,660,6,1,1,11,3,1,2,2,1,2,3,
    1,1,1,3,1,3,21,18,1,1,6,2,1,1,4,1,1,3,11,5,1,15,3,1,1,1,48,1,7,2,4,2,17,
    1,1,2,1,4,1,12,1,4,1,2,4,2,2,1,173,1,3,1,8,3,7,1,2,1,56,1,1,3,2,4,1,28,
    5,1,1,11,4,3,14,4,2,4,140,2,1,4,1,1,14,1,4,43,13,2,13,1,6,1,10,2,1,1,1,2,8,
    3,3,1,3,5,40,1,13,4,25,2,1,5,1,6,1,4,2,1,7,1,4,1,1,1,1,4,6,2,1,2,2,1,
    12,17,3,1,2,8,4,1,14,1,2,1,85,4,3,2,3,4,9,1,58,3,2,1,1,4,2,3,1,1,2,2,13,
    2,5,2,5,1,1,1,6,1,9,1,1,1,1,3,2,3,2,7,4,1,7,1,10,10,3,1,3,1,4,5,1,1,
    1,2,3,1,1,10,1,5,1,61,3,2,3,1,3,90,3,1,9,3,19,2,15,1,2,13,1,6,1,2,3,2,2,
    32,4,39,1,16,5,1,1,1,20,1,4,20,7,2,25,1,1,1,4,1,1,1,6,1,1,1,6,6,2,5,4,1,
    2,1,12,13,2,1,3,2,1,14,13,17,2,2,1,6,5,1,1,3,3,1,1,1,6,2,1,9,2,1,1,6,1,
    421,1,5,1,1,1,1,1,1,1,2,1,7,11,1,8,1,1,1,21,1,5,1,4,4,1,1,1,4,2,1,1,2,
    5,1,1,1,5,1,1,7,360,6,457,8,1,1,2,1,7,12,3,1,1,1,1,3,1,3,1,49,3,109,515,1,1,
    2,2,4,2,14,1,63,1,2,4,1,4,1,5,1,31,12,1,11,1,2,5,2,1,1,3,3,10,3,1,1,25,1,
    1,2,3,3,13,1,3,1,1,4,1,1,1,1,2,3,8,223,1,3,1,1,1,2,22,3,2,1,16,1,5,4,1,
    11,2,36,1,2,3,9,1]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathD_path : check (10^500) pathD (-2043295) 8319104 37411584 41693440 14644256 1 1 = true := by decide +kernel

def F (u v : ℤ) := form 1 (-252) (-570) 7684 4961 u v

def band (i : ℤ) : Bool :=
  let a := F i 1
  let b := 4*i^3-756*i^2-1140*i+7684
  let c := 6*i^2-756*i-570
  let d := 4*i-252
  clear a (4*a+b) (6*a+3*b+c) (4*a+3*b+2*c+d) (F (i+1) 1)

set_option maxHeartbeats 1200000 in
lemma band_sound (i x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : band i=true) :
    2*(x+y)^4 ≤ |F (i*(x+y)+y) (x+y)| := by
  let a := F i 1
  let b := 4*i^3-756*i^2-1140*i+7684
  let c := 6*i^2-756*i-570
  let d := 4*i-252
  have he : F (i*(x+y)+y) (x+y)=
      form a (4*a+b) (6*a+3*b+c) (4*a+3*b+2*c+d) (F (i+1) 1) x y := by
    unfold a b c d F form
    ring
  rw [he]
  exact clear_sound h hx hy

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma bands : ∀ j : Fin 270, let i := (j.val:ℤ)-10
    i = -7 ∨ i = -1 ∨ i = 4 ∨ i = 254 ∨ band i=true := by decide +kernel

lemma between (u v : ℤ) (hv : 0 < v) (he : F u v=1) :
    -10*v ≤ u ∧ u < 260*v := by
  have hv4 := one_le_pow₀ (show 1 ≤ v by omega) (n:=4)
  constructor
  · by_contra! h
    let x := -10*v-u
    have hx : 0 < x := by unfold x;omega
    have hi : F u v = x^4+292*x^3*v+7590*x^2*v^2+60516*x*v^3+133121*v^4 := by
      unfold x F form;ring
    rw [hi] at he
    have hp : 0 ≤ x^4+292*x^3*v+7590*x^2*v^2+60516*x*v^3 := by positivity
    linarith only [hv4,he,hp]
  by_contra! h
  let x := u-260*v
  have hx : 0 ≤ x := by unfold x;omega
  have hi : F u v = x^4+788*x^3*v+208470*x^2*v^2+18909684*x*v^3+104078801*v^4 := by
    unfold x F form;ring
  rw [hi] at he
  have hp : 0 ≤ x^4+788*x^3*v+208470*x^2*v^2+18909684*x*v^3 := by positivity
  linarith only [hv4,he,hp]

lemma chart (u v : ℤ) (hv : 0 < v) (he : F u v=1) :
    ∃ i x y : ℤ, 0 < x ∧ 0 ≤ y ∧ v=x+y ∧ u=i*(x+y)+y ∧
      (i= -7 ∨ i= -1 ∨ i=4 ∨ i=254) := by
  let i := u/v
  let y := u%v
  let x := v-y
  have hy : 0 ≤ y := Int.emod_nonneg _ hv.ne'
  have hx : 0 < x := sub_pos.mpr (Int.emod_lt_of_pos _ hv)
  have hv' : v=x+y := by unfold x;ring
  have hu : u=i*v+y := by
    unfold i y
    rw [mul_comm,add_comm,Int.emod_add_mul_ediv]
  have h := between u v hv he
  have h1 : -10 ≤ i := by
    by_contra! ht
    have hmul := mul_le_mul_of_nonneg_right (show i ≤ -11 by omega) hv.le
    omega
  have h2 : i < 260 := by
    by_contra! ht
    have hmul := mul_le_mul_of_nonneg_right ht hv.le
    omega
  have h3 := bands ⟨(i+10).toNat,by omega⟩
  dsimp only at h3
  rw [show (((i+10).toNat:ℕ):ℤ)-10=i by omega] at h3
  refine ⟨i,x,y,hx,hy,hv',by rwa [← hv'],?_⟩
  rcases h3 with h3|h3|h3|h3|h3
  · exact .inl h3
  · exact .inr (.inl h3)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr h3))
  have hh := band_sound i x y hx.le hy h3
  rw [← hv',← hu,he,abs_one] at hh
  have := one_le_pow₀ (show 1 ≤ v by omega) (n:=4)
  omega

lemma start {a b c d e x y : ℤ} {ks : List ℕ}
    (h : check (10^500) ks a b c d e 1 1=true) (ha : 2 ≤ |a|)
    (hx : 0 < x) (hy : 0 ≤ y) (he : form a b c d e x y=1) :
    10^500 < x+y := by
  by_cases h0 : y=0
  · subst y
    simp [form] at he
    have hh := mul_le_mul ha (one_le_pow₀ (show 1 ≤ x by omega) (n:=4))
      (by decide : (0:ℤ) ≤ 1) (abs_nonneg _)
    rw [← abs_of_pos (by positivity : 0 < x^4),← abs_mul,he,abs_one] at hh
    omega
  have := check_sound h (by decide) (by decide) hx (by omega : 0 < y) (by rw [he,abs_one])
  rwa [one_mul,one_mul] at this


theorem positive_denominator (u v : ℤ) (hv : 0 < v) (he : F u v=1) :
    10^500 < v := by
  obtain ⟨i,x,y,hx,hy,hv',hu,hi⟩ := chart u v hv he
  rw [hv']
  rw [hv',hu] at he
  rcases hi with rfl|rfl|rfl|rfl
  · apply start pathA_path (by decide) hx hy
    refine Eq.trans ?_ he
    unfold F form
    ring
  · apply start pathB_path (by decide) hx hy
    refine Eq.trans ?_ he
    unfold F form
    ring
  · apply start pathC_path (by decide) hx hy
    refine Eq.trans ?_ he
    unfold F form
    ring
  apply start pathD_path (by decide) hx hy
  refine Eq.trans ?_ he
  unfold F form
  ring

theorem denominator (u v : ℤ)
    (he : u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1)
    (hb : |v| ≤ 10^500) : v=0 := by
  rcases lt_trichotomy 0 v with hv|hv|hv
  · rw [abs_of_pos hv] at hb
    exact (hb.not_gt (positive_denominator u v hv (by unfold F form;linear_combination he))).elim
  · exact hv.symm
  rw [abs_of_neg hv] at hb
  exact (hb.not_gt (positive_denominator (-u) (-v) (by omega)
    (by unfold F form;linear_combination he))).elim

end QuarticCones

/-!
# The integral quartic at 127

The proof combines the binary form, the finite certificate and the
relative-unit argument for all larger denominators.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387047
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387403
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388075
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386648
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382749
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383020
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382899
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/88216 (by @lettucrisp)

namespace D127
open QuadraticAlgebra

section Geometry

lemma rectangle (X s : ℕ) (hs : 0 < s) :
    X < (Nat.sqrt (s*X)+1)*(Nat.sqrt (X/s)+1) := by
  have h₁ : s*X < (Nat.sqrt (s*X)+1)^2 := Nat.lt_succ_sqrt' _
  have h₂ : X/s < (Nat.sqrt (X/s)+1)^2 := Nat.lt_succ_sqrt' _
  have h₃ := (Nat.div_lt_iff_lt_mul hs).mp h₂
  have hh := Nat.mul_lt_mul_of_lt_of_lt h₁ h₃
  by_contra! h
  have hpow := Nat.mul_le_mul_left s (Nat.pow_le_pow_left h 2)
  nlinarith only [hh,hpow]

lemma line_point (X s : ℕ) (hX : 0 < X) (hs : 0 < s) (a b : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧
      u^2 ≤ (s:ℤ)*X ∧ v^2*s ≤ (X:ℤ) ∧ (X:ℤ) ∣ v*a-b*u := by
  let : NeZero X := ⟨hX.ne'⟩
  let U := Nat.sqrt (s*X)
  let V := Nat.sqrt (X/s)
  let L := fun w : Fin (U+1) × Fin (V+1) =>
    (((w.2.val:ℤ)*a-b*(w.1.val:ℤ) : ℤ) : ZMod X)
  have hc : Fintype.card (ZMod X) < Fintype.card (Fin (U+1) × Fin (V+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact rectangle X s hs
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt L hc
  let u : ℤ := (i.1.val:ℤ)-j.1.val
  let v : ℤ := (i.2.val:ℤ)-j.2.val
  refine ⟨u,v,?_,?_,?_,?_⟩
  · dsimp only [u,v]
    by_contra! h
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have hu : u.natAbs ≤ U := by unfold u;omega
    have h := (Nat.pow_le_pow_left hu 2).trans (Nat.sqrt_le' (s*X))
    zify at h
    rw [sq_abs] at h
    exact h
  · have hv : v.natAbs ≤ V := by unfold v;omega
    have h := (Nat.pow_le_pow_left hv 2).trans (Nat.sqrt_le' (X/s))
    have h' := (Nat.le_div_iff_mul_le hs).mp h
    zify at h'
    rw [sq_abs] at h'
    exact h'
  · have hv := sub_eq_zero.mpr he
    dsimp only [L] at hv
    rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
    dsimp only [u,v]
    convert hv using 1
    ring


lemma norm_bounds (K : ℕ) (hK : 1 ≤ K)
    (X u v : ℤ) (hne : u ≠ 0 ∨ v ≠ 0)
    (hu : u^2 ≤ (Nat.sqrt K:ℤ)*X) (hv : v^2*Nat.sqrt K ≤ X) :
    0 < u^2+u*v+(K:ℤ)*v^2 ∧
      u^2+u*v+(K:ℤ)*v^2 ≤ (2*(Nat.sqrt K:ℤ)+3)*X := by
  let s : ℤ := Nat.sqrt K
  have hp : 0 < s := by
    have hh := Nat.sqrt_le_add K
    change 0 < (Nat.sqrt K:ℤ)
    by_contra! h
    rw [show Nat.sqrt K = 0 by omega] at hh
    omega
  have hs : (K:ℤ) ≤ s*s+s+s := by unfold s; exact_mod_cast Nat.sqrt_le_add K
  have hk : (1:ℤ) ≤ K := by exact_mod_cast hK
  change u^2 ≤ s*X at hu
  change v^2*s ≤ X at hv
  have huu : 0 < u^2 + v^2 := by
    rcases hne with h|h <;> positivity
  have huv : u*v ≤ X := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hu,mul_le_mul_of_nonneg_left hv hp.le,sq_nonneg (u-s*v)]
  constructor
  · nlinarith only [huu,sq_nonneg (u+v),mul_le_mul_of_nonneg_right hk (sq_nonneg v)]
  change u^2+u*v+(K:ℤ)*v^2 ≤ (2*s+3)*X
  nlinarith only [hu,hv,huv,mul_le_mul_of_nonneg_left hv hp.le,
    mul_le_mul_of_nonneg_right hs (sq_nonneg v)]

end Geometry

section Algebra

lemma clear_power {R : Type} [CommRing R] {p : ℕ} (hp : 0 < p)
    (a b x η : R) (hc : IsCoprime a b)
    (hn : x^p ∣ a*b) (he : x ∣ η*b) : x^p ∣ η^p*b := by
  have h₁ : x^p ∣ a*(η^p*b) := by
    rw [show a*(η^p*b) = η^p*(a*b) by ring]
    exact dvd_mul_of_dvd_right hn _
  have h₂ : x^p ∣ b^(p-1)*(η^p*b) := by
    have h := pow_dvd_pow_of_dvd he p
    rw [mul_pow] at h
    rw [show b^(p-1)*(η^p*b) = η^p*b^p by
      calc
        _ = η^p*(b^(p-1)*b) := by ring
        _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hp]]
    exact h
  obtain ⟨m,n,h⟩ := (show IsCoprime a (b^(p-1)) from hc.pow_right)
  rw [← one_mul (η^p*b),← h,add_mul,mul_assoc,mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)


lemma scalar_cancel {D n : ℤ} {β γ : QuadraticAlgebra ℤ D 1} (hn : n ≠ 0)
    (h : algebraMap ℤ _ n * β = algebraMap ℤ _ n * γ) : β = γ := by
  ext
  · apply mul_left_cancel₀ hn
    simpa only [re_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using
      congrArg QuadraticAlgebra.re h
  · apply mul_left_cancel₀ hn
    simpa only [im_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using
      congrArg QuadraticAlgebra.im h

end Algebra

lemma drop_coprime {R : Type} [CommRing R] {a b t z : R} (h : IsCoprime a b)
    (ha : t ∣ a*z) (hb : t ∣ b*z) : t ∣ z := by
  obtain ⟨u,v,hu⟩ := h
  rw [← one_mul z,← hu,add_mul,mul_assoc,mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)

lemma flip_dvd {x : ℤ} {a : (QuadraticAlgebra ℤ (-32) 1)} (h : algebraMap ℤ _ x ∣ a) :
    algebraMap ℤ _ x ∣ star a := by
  obtain ⟨hr,hi⟩ := algebraMap_dvd_iff.mp h
  rw [algebraMap_dvd_iff,re_star,im_star]
  simpa using And.intro (dvd_add hr hi) hi

/-- A single linear congruence suffices even without trace one.
Both uses of coprimality are essential at the second extraction. -/
lemma product_coords (α : (QuadraticAlgebra ℤ (-32) 1)) (ha : IsCoprime α (star α))
    (X u v : ℤ) (hn : X ∣ α.norm) (hl : X ∣ v*α.re-α.im*u) :
    let η : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
    algebraMap ℤ _ X ∣ η*star α ∧ X ∣ η.norm := by
  let η : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
  let z := η*star α
  let C := algebraMap ℤ (QuadraticAlgebra ℤ (-32) 1)
  have hi : X ∣ z.im := by
    rw [show z.im=v*α.re-α.im*u by simp only [z,η,im_mul,re_star,im_star];ring]
    exact hl
  have h₁ : C X ∣ α*z := by
    rw [show α*z=η*C α.norm by unfold C z;rw [algebraMap_norm_eq_mul_star];ring]
    exact dvd_mul_of_dvd_right (map_dvd C hn) _
  have h₂ : C X ∣ z-C z.re := by
    rw [algebraMap_dvd_iff]
    simp [C,hi]
  have h₃ : C X ∣ α*C z.re := by
    have h := dvd_sub h₁ (dvd_mul_of_dvd_right h₂ α)
    rwa [mul_sub,sub_sub_cancel] at h
  have h₄ := flip_dvd h₃
  rw [star_mul,show star (C z.re) = C z.re by ext <;> simp [C],mul_comm] at h₄
  have hd : C X ∣ z := (sub_add_cancel z (C z.re)) ▸
    dvd_add h₂ (drop_coprime ha h₃ h₄)
  refine ⟨hd,?_⟩
  apply (algebraMap_dvd_iff_dvd (a:=(-32:ℤ)) (b:=(1:ℤ))).mp
  change C X ∣ C η.norm
  have hb : C X ∣ (star α)*C η.norm := by
    rw [show (star α)*C η.norm=star η*z by unfold C z;rw [algebraMap_norm_eq_mul_star];ring]
    exact dvd_mul_of_dvd_right hd _
  have hh := flip_dvd hb
  rw [star_mul,star_star,show star (C η.norm)=C η.norm by ext <;> simp [C],mul_comm] at hh
  exact drop_coprime ha hh hb

/-- At all primes at most 13 the algebra modulo p is reduced. -/
lemma prime_square {p : ℕ} (hp : p.Prime) (hle : p ≤ 13) (z : (QuadraticAlgebra ℤ (-32) 1))
    (hd : algebraMap ℤ _ (p:ℤ) ∣ z^2) : algebraMap ℤ _ (p:ℤ) ∣ z := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hs : ¬(p:ℤ) ∣ (127:ℤ) := by
    intro hd'
    have hh := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 127)).mp
      (by exact_mod_cast hd')
    omega
  have hn : (p:ℤ) ∣ z.norm := by
    obtain ⟨a,ha⟩ := hd
    have h := congrArg QuadraticAlgebra.norm ha
    rw [map_pow,map_mul,QuadraticAlgebra.norm_algebraMap] at h
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_,h⟩
  obtain ⟨hr,hi⟩ := algebraMap_dvd_iff.mp hd
  have ht : (p:ℤ) ∣ 2*z.re+z.im := by
    apply hpi.dvd_of_dvd_pow (n:=2)
    rw [show (2*z.re+z.im)^2=(2*(z^2).re+(z^2).im)+2*z.norm by
      simp [sq,norm_def];ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hr _) hi) (dvd_mul_of_dvd_right hn _)
  have hb : (p:ℤ) ∣ z.im := by
    have hh : (p:ℤ) ∣ 127*z.im^2 := by
      rw [show 127*z.im^2=4*z.norm-(2*z.re+z.im)^2 by rw [norm_def];ring]
      exact dvd_sub (dvd_mul_of_dvd_right hn _) (dvd_pow ht (by decide : (2:ℕ)≠0))
    exact hpi.dvd_of_dvd_pow ((hpi.dvd_or_dvd hh).resolve_left hs)
  have ha : (p:ℤ) ∣ z.re := by
    apply hpi.dvd_of_dvd_pow (n:=2)
    rw [show z.re^2=z.norm-z.im*(z.re+32*z.im) by rw [norm_def];ring]
    exact dvd_sub hn (dvd_mul_of_dvd_left hb _)
  exact algebraMap_dvd_iff.mpr ⟨ha,hb⟩


/-- Remove a rational factor at most 13 from a square of a primitive element. -/
lemma remove_scalar (α : (QuadraticAlgebra ℤ (-32) 1)) (ha : IsCoprime α (star α)) (c : ℕ)
    (hc : 0 < c) (hle : c ≤ 13) (z : (QuadraticAlgebra ℤ (-32) 1))
    (he : z^2=α*algebraMap ℤ _ (c:ℤ)) : ∃ w : (QuadraticAlgebra ℤ (-32) 1), α=w^2 := by
  induction c using Nat.strong_induction_on generalizing z with
  | h c ih =>
    by_cases hc1 : c=1
    · exact ⟨z,by simpa [hc1] using he.symm⟩
    obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd hc1
    let C := algebraMap ℤ (QuadraticAlgebra ℤ (-32) 1)
    have hd : C (p:ℤ) ∣ z^2 := by
      rw [he]
      exact dvd_mul_of_dvd_right (map_dvd C (show (p:ℤ) ∣ c by exact_mod_cast hpc)) _
    obtain ⟨v,hv⟩ := prime_square hp ((Nat.le_of_dvd hc hpc).trans hle) z hd
    rw [hv,mul_pow,← map_pow] at he
    have h₁ : C ((p:ℤ)^2) ∣ α*C (c:ℤ) := ⟨_,he.symm⟩
    have h₂ := flip_dvd h₁
    rw [star_mul,show star (C (c:ℤ))=C (c:ℤ) by ext <;> simp [C],mul_comm] at h₂
    have h₃ : (p:ℤ)^2 ∣ (c:ℤ) := algebraMap_dvd_iff_dvd.mp (drop_coprime ha h₁ h₂)
    obtain ⟨d,hd⟩ : p^2 ∣ c := by exact_mod_cast h₃
    have hpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd;omega)
    have hlt : d < c := by
      rw [hd]
      exact lt_mul_of_one_lt_left hpos (by nlinarith [hp.two_le])
    rw [hd,Nat.cast_mul,Nat.cast_pow,map_mul,mul_left_comm α] at he
    exact ih d hlt hpos (by omega) v (scalar_cancel
      (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)) he)

lemma small_residual (δ : (QuadraticAlgebra ℤ (-32) 1)) (c : ℤ) (hc : 1 ≤ c) (hle : c ≤ 13)
    (hd : δ.norm=c^2) : (δ.re=c ∨ δ.re= -c) ∧ δ.im=0 := by
  have ht : (2*δ.re+δ.im)^2+127*δ.im^2=4*c^2 := by rw [← hd,norm_def];ring
  have hhi : -2 ≤ δ.im ∧ δ.im ≤ 2 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg (2*δ.re+δ.im)]
  have hr : -14 ≤ δ.re ∧ δ.re ≤ 14 := by
    have h₁ : -26 ≤ 2*δ.re+δ.im ∧ 2*δ.re+δ.im ≤ 26 := by
      constructor <;> by_contra! h <;> nlinarith [sq_nonneg δ.im]
    omega
  have chk : ∀ i : Fin 13, ∀ j : Fin 5, ∀ k : Fin 29,
      let a := (i.val:ℤ)+1
      let b := (j.val:ℤ)-2
      let t := (k.val:ℤ)-14
      (2*t+b)^2+127*b^2=4*a^2 → b=0 := by decide +kernel
  have hh := chk ⟨(c-1).toNat,by omega⟩ ⟨(δ.im+2).toNat,by omega⟩
    ⟨(δ.re+14).toNat,by omega⟩
  dsimp only at hh
  rw [show (((c-1).toNat:ℕ):ℤ)+1=c by omega,
      show (((δ.im+2).toNat:ℕ):ℤ)-2=δ.im by omega,
      show (((δ.re+14).toNat:ℕ):ℤ)-14=δ.re by omega] at hh
  have h := hh ht
  rw [norm_def,h] at hd
  have hs : δ.re^2=c^2 := by simpa [sq] using hd
  exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp hs,h⟩

lemma extract_sign (α : (QuadraticAlgebra ℤ (-32) 1)) (ha : IsCoprime α (star α)) {X : ℕ} (hx : 0 < X)
    (hn : α.norm=(X:ℤ)^2) : ∃ w : (QuadraticAlgebra ℤ (-32) 1), α=w^2 ∨ α= -(w^2) := by
  obtain ⟨u,v,hne,hu,hv,hl⟩ := line_point X (Nat.sqrt 32) hx (by decide +kernel) α.re α.im
  let η : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
  have hn' : (X:ℤ) ∣ α.norm := by rw [hn];exact dvd_pow_self _ two_ne_zero
  obtain ⟨hprod,c,hc⟩ := product_coords α ha X u v hn' hl
  have hη : η.norm=c*X := hc.trans (mul_comm _ _)
  have hb := norm_bounds 32 (by decide) X u v hne hu hv
  have hz : u^2+u*v+((32:ℕ):ℤ)*v^2=c*X := by
    rw [← hη]
    dsimp only [η,norm_def]
    ring
  rw [hz] at hb
  have hx' : (0:ℤ) < X := by exact_mod_cast hx
  have hpos := pos_of_mul_pos_left hb.1 hx'.le
  have hle := le_of_mul_le_mul_right hb.2 hx'
  rw [show Nat.sqrt 32=5 by decide +kernel] at hle
  norm_num at hle
  let C := algebraMap ℤ (QuadraticAlgebra ℤ (-32) 1)
  have hnorm : α*star α=C (X:ℤ)^2 := by
    unfold C
    rw [← algebraMap_norm_eq_mul_star,hn,map_pow]
  obtain ⟨δ,hδ⟩ := clear_power (by decide : (0:ℕ)<2) α (star α) (C X) η ha
    (by rw [hnorm]) hprod
  have hmul : η^2=α*δ := by
    apply scalar_cancel (pow_ne_zero 2 hx'.ne')
    rw [map_pow]
    change C (X:ℤ)^2*η^2=C (X:ℤ)^2*(α*δ)
    linear_combination α*hδ - η^2*hnorm
  have h := congrArg QuadraticAlgebra.norm hmul
  rw [map_pow,map_mul,hn,hη,mul_pow] at h
  have hd : δ.norm=c^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx'.ne')
    rw [← h,mul_comm]
  obtain ⟨hs,hi⟩ := small_residual δ c (by omega) hle hd
  have her : δ=C δ.re := by ext <;> simp [C,hi]
  rw [her] at hmul
  rcases hs with hs|hs
  · rw [hs] at hmul
    obtain ⟨w,hw⟩ := remove_scalar α ha c.toNat (by omega) (by omega) η
      (by rw [Int.toNat_of_nonneg hpos.le];exact hmul)
    exact ⟨w,.inl hw⟩
  rw [hs,map_neg,mul_neg,← neg_mul] at hmul
  have ha' : IsCoprime (-α) (star (-α)) := by rw [star_neg];exact ha.neg_left.neg_right
  obtain ⟨w,hw⟩ := remove_scalar (-α) ha' c.toNat (by omega) (by omega) η
    (by rw [Int.toNat_of_nonneg hpos.le];exact hmul)
  exact ⟨w,.inr (by rw [← hw,neg_neg])⟩

/-- The sign of y can be chosen so that y=1+64h. -/
lemma orientation {T y : ℤ} (he : 128*T - 127*y^2 = 1) :
    ∃ h : ℤ, T = 1 + 127*h + 4064*h^2 := by
  have hodd : ¬ (2:ℤ) ∣ y := by
    intro hy
    have := dvd_pow hy (by decide : (2:ℕ) ≠ 0)
    omega
  obtain ⟨Y,hY,j,hj⟩ : ∃ Y : ℤ, Y^2 = y^2 ∧ (4:ℤ) ∣ Y-1 := by
    by_cases h : (4:ℤ) ∣ y-1
    · exact ⟨y,rfl,h⟩
    exact ⟨-y,by ring,by omega⟩
  have hy : Y = 4*j+1 := by omega
  have hd : (64:ℤ) ∣ (Y-1)*(2*j+1) := by
    refine ⟨Y^2-T,?_⟩
    rw [← hY] at he
    rw [hy] at he ⊢
    linarith only [he]
  have hc : IsCoprime (2:ℤ) (2*j+1) := ⟨-j,1,by ring⟩
  have hc' : IsCoprime ((2:ℤ)^6) (2*j+1) := hc.pow_left
  norm_num at hc'
  obtain ⟨h,hh⟩ := hc'.dvd_of_dvd_mul_right hd
  have hY' : Y = 64*h+1 := by omega
  rw [← hY,hY'] at he
  refine ⟨h,?_⟩
  linarith only [he]

set_option maxHeartbeats 1300000 in
lemma trace_form (z : (QuadraticAlgebra ℤ (-32) 1)) :
    (z^4).re-63*(z^4).im=z.re^4-252*z.re^3*z.im-570*z.re^2*z.im^2+
      7684*z.re*z.im^3+4961*z.im^4 := by
  simp only [pow_succ,pow_zero,re_one,im_one,re_mul,im_mul]
  ring

lemma fourth {X : ℕ} (hx : 0 < X) (α : (QuadraticAlgebra ℤ (-32) 1))
    (ha : α.re-63*α.im=1) (hn : α.norm=(X:ℤ)^4) :
    ∃ z : (QuadraticAlgebra ℤ (-32) 1), z.norm=(X:ℤ) ∧ (z^4).re-63*(z^4).im=1 := by
  have hc : IsCoprime α (star α) := by
    refine ⟨⟨0,1⟩,⟨1,-1⟩,?_⟩
    ext <;> simp;linarith
  have he : α.norm=((X^2:ℕ):ℤ)^2 := by rw [hn,Nat.cast_pow];ring
  obtain ⟨β,hβ⟩ := extract_sign α hc (by positivity : 0 < X^2) he
  have hb : IsCoprime β (star β) := by
    have h₁ : β ∣ α := by
      rcases hβ with h|h <;> rw [h] <;> simp [sq]
    obtain ⟨v,hv⟩ := h₁
    exact hc.mono ⟨_,hv⟩ ⟨star v,by rw [hv,star_mul,mul_comm]⟩
  have pos (z : (QuadraticAlgebra ℤ (-32) 1)) : 0 ≤ z.norm := by
    rw [norm_def]
    nlinarith [sq_nonneg (2*z.re+z.im),sq_nonneg z.im]
  have hb' : β.norm=(X:ℤ)^2 := by
    have hh : β.norm^2=((X:ℤ)^2)^2 := by
      rw [Nat.cast_pow] at he
      rcases hβ with h|h
      · rwa [h,map_pow] at he
      rwa [h,QuadraticAlgebra.norm_neg,map_pow] at he
    nlinarith only [hh,pos β,sq_nonneg (X:ℤ)]
  obtain ⟨z,hz⟩ := extract_sign β hb hx hb'
  have heq : z.norm^2=(X:ℤ)^2 := by
    rcases hz with h|h
    · rwa [h,map_pow] at hb'
    rwa [h,QuadraticAlgebra.norm_neg,map_pow] at hb'
  refine ⟨z,by nlinarith only [heq,pos z,(Nat.cast_nonneg X : (0:ℤ) ≤ X)],?_⟩
  have h4 : β^2=z^4 := by rcases hz with h|h <;> rw [h] <;> ring
  rw [h4] at hβ
  rcases hβ with h|h
  · rwa [h] at ha
  rw [h,re_neg,im_neg] at ha
  have hneg : z.re^4-252*z.re^3*z.im-570*z.re^2*z.im^2+
      7684*z.re*z.im^3+4961*z.im^4 = -1 := by
    rw [← trace_form z]
    linarith only [ha]
  have hmod : (4:ℤ) ∣ (z.re^2+z.im^2)^2+1 := by
    refine ⟨63*z.re^3*z.im+143*z.re^2*z.im^2-1921*z.re*z.im^3-1240*z.im^4,?_⟩
    linear_combination hneg
  have bad : ∀ x : ℤ, ¬ (4:ℤ) ∣ x^2+1 := by
    intro x hd
    have ht := Int.mod_modEq x 4
    have he' := ((ht.pow 2).add (Int.ModEq.refl 1)).trans (Int.modEq_zero_iff_dvd.mpr hd)
    have : 0 ≤ x%4 := by omega
    have : x%4 < 4 := by omega
    interval_cases x%4 <;> norm_num [Int.ModEq] at he'
  exact (bad _ hmod).elim

theorem quartic_form {x y : ℕ} (hx : 1 < x) (h : 127*y^2+1=128*x^4) :
    ∃ u v : ℤ, u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1 ∧
      (x:ℤ)=u^2+u*v+32*v^2 := by
  have he : 128*(x:ℤ)^4-127*(y:ℤ)^2=1 := by
    have hh : 127*(y:ℤ)^2+1=128*(x:ℤ)^4 := by exact_mod_cast h
    linarith
  obtain ⟨k,hk⟩ := orientation he
  let α : (QuadraticAlgebra ℤ (-32) 1) := ⟨1+63*k,k⟩
  have ht : α.re-63*α.im=1 := by simp [α]
  have hn : α.norm=(x:ℤ)^4 := by
    dsimp only [α,norm_def]
    linear_combination -hk
  obtain ⟨z,hnz,hz⟩ := fourth (by omega : 0 < x) α ht hn
  exact ⟨z.re,z.im,by rw [← trace_form z];exact hz,by rw [← hnz,norm_def];ring⟩

/-- Reconstruct the full integral equation from the binary form. -/
theorem restore (u v : ℤ)
    (h : u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1) :
    let z : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
    128*(u^2+u*v+32*v^2)^4-127*(1+64*(z^4).im)^2=1 := by
  let z : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
  have ht : (z^4).re-63*(z^4).im=1 := (trace_form z).trans h
  have hn : u^2+u*v+32*v^2=z.norm := by simp [z,norm_def];ring
  change 128*(u^2+u*v+32*v^2)^4-127*(1+64*(z^4).im)^2=1
  rw [hn,← map_pow,norm_def,show (z^4).re = 1+63*(z^4).im by linarith only [ht]]
  ring


theorem form_solution (u v : ℤ) (h : u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1) :
    (u=1 ∨ u= -1) ∧ v=0 := by
  have hv : v=0 := by
    rcases le_or_gt |v| (10^500) with hs|hl
    · exact QuarticCones.denominator u v h hs
    exact (Quartic.no_point u v hl h).elim
  subst v
  simp at h
  have hh : (u^2)^2=1 := by rw [← pow_mul];exact h
  have hu : u^2=1 := by nlinarith [sq_nonneg u]
  exact ⟨sq_eq_one_iff.mp hu,rfl⟩

theorem complete (x y : ℕ) : 127*y^2+1=128*x^4 ↔ x=1 ∧ y=1 := by
  constructor
  · intro h
    by_cases hx : 1 < x
    · obtain ⟨u,v,hu,he⟩ := quartic_form hx h
      obtain ⟨hu',rfl⟩ := form_solution u v hu
      rcases hu' with rfl|rfl <;> norm_num at he <;> omega
    have hle : x ≤ 1 := by omega
    interval_cases x
    · norm_num at h
    norm_num at h
    exact ⟨rfl,by nlinarith⟩
  rintro ⟨rfl,rfl⟩
  decide

theorem signed (x y : ℤ) :
    127*y^2+1=128*x^4 ↔ (x=1 ∨ x= -1) ∧ (y=1 ∨ y= -1) := by
  constructor
  · intro h
    have hc : 127*y.natAbs^2+1=128*x.natAbs^4 := by
      zify
      rw [sq_abs,show |x|^4=x^4 by rw [show 4=2*2 by decide,pow_mul,sq_abs,← pow_mul]]
      exact h
    have hh := (complete _ _).mp hc
    omega
  rintro ⟨rfl|rfl,rfl|rfl⟩ <;> norm_num

end D127

namespace Wide
open Boxes

def f (x : ℝ) := x^4-4092*x^3-9210*x^2+2088964*x+1308161
def D (x : ℝ) := (2*x+1)^2/2047
def U (x : ℝ) := (D x)^2
def W (x : ℝ) := (-181437134981-298026558839*x-12347734655*x^2+3033747*x^3)/65504

def UI (x : Box) : Box :=
  let a := plus (times (cint 2) x) (cint 1)
  let b := quot (times a a) 2047
  times b b

def WI (x : Box) : Box :=
  quot (plus (minus (minus (cint (-181437134981)) (times (cint 298026558839) x))
    (times (cint 12347734655) (times x x))) (times (cint 3033747) (times (times x x) x))) 65504

lemma UI_ok {b : Box} {x : ℝ} (h : Holds b x) : Holds (UI b) (U x) := by
  have ha := Boxes.add (Boxes.mul (const_ok 2) h) (const_ok 1)
  have hb := Boxes.div (Boxes.mul ha ha) (by decide : (0:ℤ)<2047)
  simpa only [U,D,UI,sq,Int.cast_ofNat,Int.cast_one] using Boxes.mul hb hb

lemma WI_ok {b : Box} {x : ℝ} (h : Holds b x) : Holds (WI b) (W x) := by
  have ht := Boxes.div (Boxes.add (Boxes.sub (Boxes.sub (const_ok (-181437134981))
    (Boxes.mul (const_ok 298026558839) h)) (Boxes.mul (const_ok 12347734655) (Boxes.mul h h)))
    (Boxes.mul (const_ok 3033747) (Boxes.mul (Boxes.mul h h) h))) (by decide : (0:ℤ)<65504)
  simpa only [W,WI,show x^3=x*x*x by ring,sq,Int.cast_ofNat,Int.cast_neg] using ht

def num (m : ℤ) := m^4-4092*m^3*scale-9210*m^2*scale^2+2088964*m*scale^3+1308161*scale^4

def contains (b : Box) : Bool :=
  decide (b.lo ≤ b.hi ∧
    ((num b.lo ≤ 0 ∧ 0 ≤ num b.hi) ∨ (num b.hi ≤ 0 ∧ 0 ≤ num b.lo)))

lemma locate (b : Box) (hb : contains b=true) : ∃ x : ℝ, f x=0 ∧ Holds b x := by
  simp only [contains,decide_eq_true_eq] at hb
  have hs := scale_pos
  have hm (m : ℤ) : f ((m:ℝ)/scale)=(num m:ℝ)/(scale:ℝ)^4 := by
    unfold f num
    push_cast
    field_simp
  have lo (m : ℤ) (h : num m ≤ 0) : f ((m:ℝ)/scale) ≤ 0 := by
    rw [hm]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)
  have hi (m : ℤ) (h : 0 ≤ num m) : 0 ≤ f ((m:ℝ)/scale) := by
    rw [hm]
    exact div_nonneg (by exact_mod_cast h) (by positivity)
  have hf : Continuous f := by unfold f;fun_prop
  have hh : (b.lo:ℝ)/scale ≤ (b.hi:ℝ)/scale :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb.1) hs.le
  have hI : (0:ℝ) ∈ f '' Icc ((b.lo:ℝ)/scale) ((b.hi:ℝ)/scale) := by
    rcases hb.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact intermediate_value_Icc hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
    exact intermediate_value_Icc' hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
  obtain ⟨x,⟨hl,hu⟩,hx⟩ := hI
  refine ⟨x,hx,?_⟩
  unfold Holds
  rw [mul_comm (scale:ℝ)]
  exact ⟨(div_le_iff₀ hs).mp hl,(le_div_iff₀ hs).mp hu⟩

def case_ok (b : Box) (i : ℤ) (p q : ℕ × ℕ) : Bool :=
  contains b && decide (i*scale ≤ b.lo ∧ b.hi ≤ (i+1)*scale) &&
    valid (UI b) p && valid (WI b) q

def logU (b : Box) (e : ℕ × ℕ) := logAbs (UI b) e
def logW (b : Box) (e : ℕ × ℕ) := logAbs (WI b) e

def detI (a b c d : Box) := minus (times a d) (times b c)

lemma det_ok {a b c d : Box} {x y z w : ℝ}
    (ha : Holds a x) (hb : Holds b y) (hc : Holds c z) (hd : Holds d w) :
    Holds (detI a b c d) (x*w-y*z) :=
  Boxes.sub (Boxes.mul ha hd) (Boxes.mul hb hc)

def b0 : Box := ⟨-23373242552453106330683419026188165658062915246971894348858576400805428721615060467452354285513336604545529090733159045878360794297839016739576794496638276950853536071842600904221280793009947904867936476172107590311176401645283125619551326920,
  -23373242552453106330683419026188165658062915246971894348858576400805428721615060467452354285513336604545529090733159045878360794297839016739576794496638276950853536071842600904221280793009947904867936476172107590311176401645283125619551326919⟩
def l0 := logU b0 (0,0)
def m0 := logW b0 (0,28)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root0 : case_ok b0 (-24) (0,0) (0,28)=true := by decide +kernel

def b1 : Box := ⟨-624980922554424352369168305675673757134274550344952480506130342221778937774010756914975142519285555251421143778532037153841736019983602358319753702110293457556521303716744520975928013644154795571662853504721500170921096864492636839054467354,
  -624980922554424352369168305675673757134274550344952480506130342221778937774010756914975142519285555251421143778532037153841736019983602358319753702110293457556521303716744520975928013644154795571662853504721500170921096864492636839054467353⟩
def l1 := logU b1 (0,30)
def m1 := logW b1 (0,6)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root1 : case_ok b1 (-1) (0,30) (0,6)=true := by decide +kernel

def b2 : Box := ⟨21873303602515066552921598995504628187535853264250692187769033299395397103388138299949773795878541956212466588783291339759234222622283883277779691557590329885055634930519955097012298771971442058496940923992113334269024181179539624566690165550,
  21873303602515066552921598995504628187535853264250692187769033299395397103388138299949773795878541956212466588783291339759234222622283883277779691557590329885055634930519955097012298771971442058496940923992113334269024181179539624566690165551⟩
def l2 := logU b2 (0,1)
def m2 := logW b2 (27,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root2 : case_ok b2 21 (0,1) (27,0)=true := by decide +kernel

def b3 : Box := ⟨4094124919872492464130130988336359211227661336533066154641595673443631810556000932924417555632154080203584483645728399743272968307695538735820116856641158240523354422445039390328184910034682660641942658405684715756213073317330236137891915628722,
  4094124919872492464130130988336359211227661336533066154641595673443631810556000932924417555632154080203584483645728399743272968307695538735820116856641158240523354422445039390328184910034682660641942658405684715756213073317330236137891915628723⟩
def l3 := logU b3 (29,0)
def m3 := logW b3 (5,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root3 : case_ok b3 4094 (29,0) (5,0)=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma volume : away (detI l0 m0 l1 m1) 1=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma pair0 : goodMatrix l0 m0
    117001650057582710566232499358605843253327192991346028373827832982669226097582535929279639814573
    (-50489475907807867068428365680587799903611191757452000887845846118465975646700118354557506036922015)
    416408762763798919106762481423817065144487002274623662211463802458825556093771866000294520535332
    (-179691997377949412750954615424986476849530855405512951798033271844585509704113339090016989559235623)=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma pair1 : goodMatrix l1 m1
    2815642458036109272623221206773294697263630733813418663778615923473654540237777467331811213462403
    532307557584620527049043830726750396806476757092384434468549320284131718696741772732942807805397
    5688416241223583303881616887354087413250961911441682072934449754490829982475459062799905448574773
    1075416002215854045303040847447155913209303228736892207927299895925731907507193309787349696381960=true := by decide +kernel


/-! ## The involution on the roots and two relative units -/

def level {K : Type} [Field K] (x : K) :=
  (4*x^3-16370*x^2-26608*x+8369160)/2047

def dMap {K : Type} [Field K] (x : K) := (2*x+1)^2/2047
def wMap {K : Type} [Field K] (x : K) := (-181437134981-298026558839*x-12347734655*x^2+3033747*x^3)/65504

section FieldFacts
variable {K : Type} [Field K] [CharZero K]

lemma level_eq (x : K) (h : x^4-4092*x^3-9210*x^2+2088964*x+1308161=0) :
    2*x^2-1024=level x*(2*x+1) ∧ (level x)^2=4092*level x+6140 := by
  have hx : 2*x^2-1024=level x*(2*x+1) := by
    have hs : 2047*level x=4*x^3-16370*x^2-26608*x+8369160 := by
      unfold level;rw [mul_div_cancel₀ _ (by norm_num : (2047:K) ≠ 0)]
    apply mul_left_cancel₀ (show (2047:K) ≠ 0 by norm_num)
    linear_combination -8*h-(2*x+1)*hs
  have hne : 2*x+1 ≠ 0 := by
    intro he
    have hf : (2047:K)=0 := by linear_combination (2*x-1)*he-2*hx-2*level x*he
    norm_num at hf
  refine ⟨hx,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hne)
  linear_combination 4*h - (level x*(2*x+1)+(2*x^2-1024)-4092*(2*x+1))*hx

lemma d_quadratic (x s : K) (hx : 2*x^2-1024=s*(2*x+1)) (hs : s^2=4092*s+6140) :
    dMap x^2-(8*s+14)*dMap x+1=0 := by
  let y := s-x
  have h₁ : (2*x+1)*(2*y+1)= -2047 := by unfold y;linear_combination -2*hx
  have hp : dMap x*dMap y=1 := by
    unfold dMap
    rw [div_mul_div_comm,← mul_pow,h₁]
    norm_num
  have ht : dMap x+dMap y=8*s+14 := by
    unfold dMap y
    field_simp
    linear_combination 4*hx+4*hs
  linear_combination dMap x*ht-hp

lemma w_linear (x s : K) (hx : 2*x^2-1024=s*(2*x+1)) (hs : s^2=4092*s+6140) :
    131008*wMap x=((8185*3033747-2*12347734655)*s+(13304*3033747-2*298026558839))*x+
    (5116*3033747-12347734655)*s+(6140*3033747-2*181437134981-1024*12347734655) := by
  have hw : 65504*wMap x= -181437134981-298026558839*x-12347734655*x^2+3033747*x^3 := by
    unfold wMap;rw [mul_div_cancel₀ _ (by norm_num : (65504:K) ≠ 0)]
  linear_combination 2*hw+(3033747*x-12347734655+3033747*s)*hx+(6067494*x+3033747)*hs

set_option maxHeartbeats 1200000 in
lemma w_quadratic (x s : K) (hx : 2*x^2-1024=s*(2*x+1)) (hs : s^2=4092*s+6140) :
    4*wMap x^2-(187537*s-767682902)*wMap x+4=0 := by
  have hh : x^2=s*x+(s+1024)/2 := by linear_combination hx/2
  have ht : s^3=16750604*s+25124880 := by linear_combination (s+4092)*hs
  apply mul_left_cancel₀ (pow_ne_zero 2 (by norm_num : (131008:K) ≠ 0))
  have he := w_linear x s hx hs
  rw [show (131008:K)^2*(4*wMap x^2-(187537*s-767682902)*wMap x+4) =
    4*(131008*wMap x)^2-131008*(187537*s-767682902)*(131008*wMap x)+4*131008^2 by ring,he]
  ring_nf
  rw [hh]
  ring_nf
  rw [ht,hs]
  ring

set_option maxHeartbeats 800000 in
lemma poly_dual (x : K) (h : x^4-4092*x^3-9210*x^2+2088964*x+1308161=0) :
    dMap x^4-32764*dMap x^3+65542*dMap x^2-32764*dMap x+1=0 ∧
    wMap x^4+191991100*wMap x^3+9789102598*wMap x^2+191991100*wMap x+1=0 := by
  obtain ⟨hx,hs⟩ := level_eq x h
  have hd := d_quadratic x _ hx hs
  have hw := w_quadratic x _ hx hs
  constructor
  · linear_combination (dMap x^2-(8*(4092-level x)+14)*dMap x+1)*hd+64*dMap x^2*hs
  apply mul_left_cancel₀ (show (16:K)≠0 by norm_num)
  linear_combination (4*wMap x^2-(187537*(4092-level x)-767682902)*wMap x+4)*hw+187537^2*wMap x^2*hs

end FieldFacts

structure Opp (x y : ℝ) : Prop where
  fx : f x=0
  fy : f y=0
  distinct : x≠y
  same : level x=level y

lemma Opp.swap {x y : ℝ} (h : Opp x y) : Opp y x :=
  ⟨h.fy,h.fx,h.distinct.symm,h.same.symm⟩

lemma Opp.sum {x y : ℝ} (h : Opp x y) : x+y=level x := by
  have hx := (level_eq x h.fx).1
  have hy := (level_eq y h.fy).1
  rw [← h.same] at hy
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) (sub_ne_zero.mpr h.distinct))
  linear_combination hx-hy

lemma Opp.pair {x y : ℝ} (h : Opp x y) : 2*x*y+x+y+1024=0 := by
  have hx := (level_eq x h.fx).1
  rw [← h.sum] at hx
  linear_combination -hx

set_option maxHeartbeats 800000 in
lemma Opp.relative {x y : ℝ} (h : Opp x y) :
    U x*U y=1 ∧ W x*W y=1 := by
  have hp : (2*x+1)*(2*y+1)= -2047 := by linear_combination 2*h.pair
  have hd : D x*D y=1 := by
    unfold D
    rw [div_mul_div_comm,← mul_pow,hp]
    norm_num
  have hw (u : ℝ) (hu : f u=0) : 131008*W u=((8185*3033747-2*12347734655)*level u+(13304*3033747-2*298026558839))*u+
    (5116*3033747-12347734655)*level u+(6140*3033747-2*181437134981-1024*12347734655) :=
    w_linear u _ (level_eq u hu).1 (level_eq u hu).2
  have h₁ := hw x h.fx
  have h₂ := hw y h.fy
  rw [← h.same] at h₂
  have h₃ : 4*(W x+W y)=187537*level x-767682902 := by
    apply mul_left_cancel₀ (by norm_num : (32752:ℝ)≠0)
    linear_combination h₁+h₂+((8185*3033747-2*12347734655)*level x+
      (13304*3033747-2*298026558839))*h.sum+(8185*3033747-2*12347734655)*(level_eq x h.fx).2
  constructor
  · rw [U,U,← mul_pow,hd,one_pow]
  have h₄ : 4*W x^2-(187537*level x-767682902)*W x+4=0 :=
    w_quadratic x _ (level_eq x h.fx).1 (level_eq x h.fx).2
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  linear_combination W x*h₃-h₄

lemma same_branch {x y : ℝ} (hx : f x=0) (hy : f y=0) (hs : 0 < level x*level y) :
    level x=level y := by
  have h₁ := (level_eq x hx).2
  have h₂ := (level_eq y hy).2
  by_contra h
  have he : level x+level y=4092 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination h₁-h₂
  nlinarith only [hs,h₁,congrArg (fun v => level x*v) he]

lemma other_branch {x y : ℝ} (hx : f x=0) (hy : f y=0) (hs : level x≠level y) :
    level x+level y=4092 ∧ level x*level y= -6140 := by
  have h₁ := (level_eq x hx).2
  have h₂ := (level_eq y hy).2
  have he : level x+level y=4092 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs)
    linear_combination h₁-h₂
  exact ⟨he,by linear_combination level x*he-h₁⟩



/-- The complementary pair contributes a fourth power of a root-difference ratio. -/
lemma cross_sq {x y z : ℝ} (hx : f x=0) (p : Opp y z) (hn : level y ≠ level x) :
    D y * (x-z)^2=(x-y)^2 := by
  obtain ⟨h₁,h₂⟩ := other_branch p.fx hx hn
  rw [← p.sum] at h₁ h₂
  have hc : (2*y+1)*(x-z)^2+(2*z+1)*(x-y)^2=0 := by
    linear_combination (y+z+1)*(level_eq x hx).1+(2*x+1)*(h₁+h₂)+(y+z-1-4*x)*p.pair
  unfold D
  rw [div_mul_eq_mul_div,div_eq_iff (by norm_num : (2047:ℝ) ≠ 0)]
  linear_combination (2*y+1)*hc-2*(x-y)^2*p.pair

lemma cross_log {x y z : ℝ} (hx : f x=0) (p : Opp y z) (hn : level y ≠ level x) :
    log (U y)=4*(log (x-y)-log (x-z)) := by
  have hy : x-y≠0 := sub_ne_zero.mpr (by rintro rfl;exact hn rfl)
  have hz : x-z≠0 := sub_ne_zero.mpr (by rintro rfl;exact hn p.same)
  have hd := (eq_div_iff (pow_ne_zero 2 hz)).mpr (cross_sq hx p hn)
  rw [U,hd,Real.log_pow,Real.log_div (pow_ne_zero 2 hy) (pow_ne_zero 2 hz),
    Real.log_pow,Real.log_pow]
  push_cast
  ring

def form (u v : ℝ) := u^4-4092*u^3*v-9210*u^2*v^2+2088964*u*v^3+1308161*v^4

lemma factor_pair {a c : ℝ} (p : Opp a c) (u v : ℝ) :
    (u-v*a)*(u-v*c)=u^2-level a*u*v-(level a+1024)*v^2/2 := by
  rw [← p.sum]
  linear_combination v^2*p.pair/2

lemma factor_four {a b c d : ℝ} (p : Opp a c) (q : Opp b d) (hn : level a ≠ level b)
    (u v : ℝ) : (u-v*a)*(u-v*b)*(u-v*c)*(u-v*d)=form u v := by
  rw [show (u-v*a)*(u-v*b)*(u-v*c)*(u-v*d)=
    ((u-v*a)*(u-v*c))*((u-v*b)*(u-v*d)) by ring,factor_pair p,factor_pair q]
  obtain ⟨h₁,h₂⟩ := other_branch p.fx q.fx hn
  unfold form
  linear_combination (u*v+v^2/2)^2*h₂-(u*v+v^2/2)*(u^2-512*v^2)*h₁


/-- Information retained from the fixed-point logarithm calculations. -/
def Good (x : ℝ) :=
    |log (U x)| ≤ 25 ∧ |log (W x)| ≤ 25 ∧
    (exp (-25) ≤ |U x| ∧ |U x| ≤ exp 25) ∧
    (exp (-25) ≤ |W x| ∧ |W x| ≤ exp 25)

lemma read_box {b : Box} {i : ℤ} {p q : ℕ × ℕ} (h : case_ok b i p q=true) :
    ∃ x : ℝ, f x=0 ∧ i ≤ x ∧ x ≤ (i:ℝ)+1 ∧ Good x ∧
      Holds (logU b p) (log (U x)) ∧ Holds (logW b q) (log (W x)) := by
  simp only [case_ok,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨h₁,hl,hu,h₂,h₃⟩ := h
  obtain ⟨x,hx,hb⟩ := locate b h₁
  obtain ⟨h₄,h₅⟩ := interval hb hl hu
  rw [Int.cast_add,Int.cast_one] at h₅
  obtain ⟨hU,lU,uU,hU'⟩ := valid_ok (UI_ok hb) h₂
  obtain ⟨hW,lW,uW,hW'⟩ := valid_ok (WI_ok hb) h₃
  rw [Real.log_abs] at hU lU uU
  rw [Real.log_abs] at hW lW uW
  exact ⟨x,hx,h₄,h₅,⟨abs_le.mpr ⟨lU,uU⟩,abs_le.mpr ⟨lW,uW⟩,hU',hW'⟩,hU,hW⟩


lemma int_root {x : ℝ} (h : f x=0) : IsIntegral ℤ x := by
  refine quartic_integer x (-4092) (-9210) 2088964 1308161 ?_
  unfold f at h
  push_cast
  linear_combination h

lemma int_unit {K : Type} [Field K] [CharZero K] (x : K)
    (a b c : ℤ) (h : x^4+a*x^3+b*x^2+c*x+1=0) :
    IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := by
  have hn : x ≠ 0 := by rintro rfl;norm_num at h
  refine ⟨quartic_integer x a b c 1 (by simpa using h),
    quartic_integer x⁻¹ c b a 1 ?_⟩
  rw [Int.cast_one]
  apply mul_left_cancel₀ (pow_ne_zero 4 hn)
  rw [mul_zero,← h]
  field_simp
  ring

def uMap {K : Type} [Field K] (x : K) := (dMap x)^2

lemma map_integral {K : Type} [Field K] [CharZero K] {x : K}
    (h : x^4-4092*x^3-9210*x^2+2088964*x+1308161=0) :
    (IsIntegral ℤ (uMap x) ∧ IsIntegral ℤ (uMap x)⁻¹) ∧
    (IsIntegral ℤ (wMap x) ∧ IsIntegral ℤ (wMap x)⁻¹) := by
  obtain ⟨hd,hw⟩ := poly_dual x h
  have hi := int_unit (dMap x) (-32764) 65542 (-32764) (by push_cast;linear_combination hd)
  refine ⟨⟨hi.1.pow 2,?_⟩,int_unit (wMap x) 191991100 9789102598 191991100 (by push_cast;linear_combination hw)⟩
  rw [uMap,← inv_pow]
  exact hi.2.pow 2

structure Frame (a b c d : ℝ) : Prop where
  p : Opp a c
  q : Opp b d
  apart : level a ≠ level b
  ga : Good a
  gb : Good b
  gc : Good c
  gd : Good d



open IntermediateField
open scoped Classical

lemma conjugates {a b c d : ℝ} (r : Frame a b c d)
    (x : ℂ) (hx : x^4-4092*x^3-9210*x^2+2088964*x+1308161=0) :
    x ∈ ({(a:ℂ),(b:ℂ),(c:ℂ),(d:ℂ)} : Finset ℂ) := by
  have pair {y z : ℝ} (p : Opp y z) :
      (x-y)*(x-z)=x^2-Complex.ofReal (level y)*x-(Complex.ofReal (level y)+1024)/2 := by
    have hh : 2*(y:ℂ)*z+y+z+1024=0 := by exact_mod_cast p.pair
    rw [← p.sum,Complex.ofReal_add]
    linear_combination hh/2
  have h := other_branch r.p.fx r.q.fx r.apart
  have h₁ : Complex.ofReal (level a)+Complex.ofReal (level b)=4092 := by exact_mod_cast h.1
  have h₂ : Complex.ofReal (level a)*Complex.ofReal (level b)= -6140 := by exact_mod_cast h.2
  have ht : (x-a)*(x-b)*(x-c)*(x-d)=0 := by
    rw [show (x-a)*(x-b)*(x-c)*(x-d)=((x-a)*(x-c))*((x-b)*(x-d)) by ring,
      pair r.p,pair r.q]
    linear_combination hx+(x+1/2)^2*h₂-(x+1/2)*(x^2-512)*h₁
  simpa only [Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,or_assoc] using ht

lemma unit_images {K : Type} [Field K] [CharZero K] {x : K}
    (h : ∀ σ : Emb K, ∃ u : ℝ, σ x=(u:ℂ) ∧ Good u) :
    (∀ σ : Emb K, σ (uMap x)=(U (σ x).re:ℂ)) ∧
    (∀ σ : Emb K, σ (wMap x)=(W (σ x).re:ℂ)) ∧
    (∀ σ : Emb K, exp (-25) ≤ |U (σ x).re| ∧ |U (σ x).re| ≤ exp 25) ∧
    (∀ σ : Emb K, exp (-25) ≤ |W (σ x).re| ∧ |W (σ x).re| ≤ exp 25) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro σ
    obtain ⟨u,hu,_⟩ := h σ
    simp [uMap,dMap,U,D,hu,map_ofNat]
  · intro σ
    obtain ⟨u,hu,_⟩ := h σ
    simp [wMap,W,hu,map_ofNat]
  · intro σ
    obtain ⟨u,hu,hh⟩ := h σ
    rw [hu,Complex.ofReal_re]
    exact hh.2.2.1
  intro σ
  obtain ⟨u,hu,hh⟩ := h σ
  rw [hu,Complex.ofReal_re]
  exact hh.2.2.2



set_option maxHeartbeats 1400000 in
lemma certify {a b c d : ℝ} (r : Frame a b c d)
    (x : ℝ) (hx : f x=0)
    {l w : Box} (ha : Holds l (log (U x))) (hb : Holds w (log (W x)))
    {p q m n : ℤ} (hc : goodMatrix l w p q m n=true) :
    Separation (log (U x)) (log (W x)) := by
  let K := PairField x x
  have hi : IsIntegral ℚ x := IsIntegral.tower_top (A:=ℚ) (int_root hx)
  let : FiniteDimensional ℚ (PairField x x) :=
    IntermediateField.finiteDimensional_adjoin_pair hi hi
  let X : K := AdjoinPair.gen₁ ℚ x x
  let z := chosen x x
  have hx' : z X=(x:ℂ) := rfl
  have hX : X^4-4092*X^3-9210*X^2+2088964*X+1308161=0 := by
    apply z.injective
    simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_zero]
    change (z X)^4-4092*(z X)^3-9210*(z X)^2+2088964*z X+1308161=0
    rw [hx']
    unfold f at hx
    exact_mod_cast hx
  let s : Finset ℂ := {(a:ℂ),(b:ℂ),(c:ℂ),(d:ℂ)}
  have hs : s.card ≤ 4 := by
    have h := Finset.card_insert_le (a:ℂ) ({(b:ℂ),(c:ℂ),(d:ℂ)} : Finset ℂ)
    have h' := Finset.card_insert_le (b:ℂ) ({(c:ℂ),(d:ℂ)} : Finset ℂ)
    have h'' := Finset.card_insert_le (c:ℂ) ({(d:ℂ)} : Finset ℂ)
    unfold s
    rw [Finset.card_singleton] at h''
    omega
  have hj (σ : Emb K) : σ X ∈ s := by
    apply conjugates r
    simpa [map_ofNat] using congrArg σ hX
  have ht (σ : Emb K) : ∃ u : ℝ, σ X=(u:ℂ) ∧ Good u := by
    have h := hj σ
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h|h
    · exact ⟨_,h,r.ga⟩
    · exact ⟨_,h,r.gb⟩
    · exact ⟨_,h,r.gc⟩
    exact ⟨_,h,r.gd⟩
  have hd := pair_card x x s hs hj hj
  obtain ⟨⟨i₁,i₂⟩,⟨i₃,i₄⟩⟩ := map_integral hX
  obtain ⟨α,β,γ,δ⟩ := unit_images ht
  have hi' : IsIntegral ℤ (1:K)⁻¹ := by rw [inv_one];exact isIntegral_one
  have eo (σ : Emb K) : σ 1=((1:ℝ):ℂ) := by simp
  have ho (_ : Emb K) : exp (-25) ≤ |(1:ℝ)| ∧ |(1:ℝ)| ≤ exp 25 := by
    rw [abs_one,Real.exp_le_one_iff,Real.one_le_exp_iff]
    norm_num
  have hU := ratios K (uMap X) 1 i₁ i₂ isIntegral_one hi'
    (fun σ => U (σ X).re) (fun _ => 1) α eo γ ho z
  have hW := ratios K (wMap X) 1 i₃ i₄ isIntegral_one hi'
    (fun σ => W (σ X).re) (fun _ => 1) β eo δ ho z
  simp only [hx',Complex.ofReal_re,Real.log_abs,Real.log_one,sub_zero] at hU hW
  exact finish (images_discrete K) hd hU hW ha hb hc


structure Four (a b c d : ℝ) : Prop extends Frame a b c d where
  ba : |a| ≤ 5000
  bb : |b| ≤ 5000
  bc : |c| ≤ 5000
  bd : |d| ≤ 5000
  ab : 2 ≤ |a-b|
  ac : 2 ≤ |a-c|
  ad : 2 ≤ |a-d|
  bcGap : 2 ≤ |b-c|
  bdGap : 2 ≤ |b-d|
  cd : 2 ≤ |c-d|
  det : 1 ≤ |log (U a)*log (W b)-log (W a)*log (U b)|
  first : Separation (log (U a)) (log (W a))
  second : Separation (log (U b)) (log (W b))

set_option maxHeartbeats 1800000 in
lemma quartet : ∃ a b c d : ℝ, Four a b c d := by
  obtain ⟨a,fa,la,ua,ga,sa,wa⟩ := read_box root0
  obtain ⟨b,fb,lb,ub,gb,sb,wb⟩ := read_box root1
  obtain ⟨c,fc,lc,uc,gc,_,_⟩ := read_box root2
  obtain ⟨d,fd,ld,ud,gd,_,_⟩ := read_box root3
  norm_num at la ua lb ub lc uc ld ud
  have ha : level a < 0 := by
    by_contra! hh
    nlinarith only [(level_eq a fa).1,ua,sq_nonneg (a+23),
      mul_nonpos_of_nonneg_of_nonpos hh (show 2*a+1 ≤ 0 by linarith only [ua])]
  have hb : 0 < level b := by
    unfold level
    apply div_pos _ (by norm_num)
    nlinarith only [lb,ub,mul_nonneg (sq_nonneg b) (show 0 ≤ b+1 by linarith only [lb]),
      mul_nonpos_of_nonpos_of_nonneg ub (show 0 ≤ b+1 by linarith only [lb])]
  have hc : level c < 0 := by
    by_contra! hh
    nlinarith only [(level_eq c fc).1,mul_nonneg hh (show 0 ≤ 2*c+1 by linarith only [lc]),
      mul_nonneg (show 0 ≤ c by linarith only [lc]) (show 0 ≤ 22-c by linarith only [uc]),uc]
  have hd : 0 < level d := by
    by_contra! hh
    nlinarith only [(level_eq d fd).1,ld,sq_nonneg (d-4094),
      mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ 2*d+1 by linarith only [ld])]
  have r : Frame a b c d :=
    ⟨⟨fa,fc,by linarith only [ua,lc],same_branch fa fc (mul_pos_of_neg_of_neg ha hc)⟩,
     ⟨fb,fd,by linarith only [ub,ld],same_branch fb fd (mul_pos hb hd)⟩,
     (ha.trans hb).ne,ga,gb,gc,gd⟩
  have hdet := away_ok (det_ok sa wa sb wb) (by decide : (0:ℤ)<1) volume
  refine ⟨a,b,c,d,r,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    certify r a fa sa wa pair0,certify r b fb sb wb pair1⟩
  · rw [abs_le];constructor <;> linarith only [la,ua]
  · rw [abs_le];constructor <;> linarith only [lb,ub]
  · rw [abs_le];constructor <;> linarith only [lc,uc]
  · rw [abs_le];constructor <;> linarith only [ld,ud]
  · exact (by linarith only [ua,lb] : 2 ≤ -(a-b)).trans (neg_le_abs _)
  · exact (by linarith only [ua,lc] : 2 ≤ -(a-c)).trans (neg_le_abs _)
  · exact (by linarith only [ua,ld] : 2 ≤ -(a-d)).trans (neg_le_abs _)
  · exact (by linarith only [ub,lc] : 2 ≤ -(b-c)).trans (neg_le_abs _)
  · exact (by linarith only [ub,ld] : 2 ≤ -(b-d)).trans (neg_le_abs _)
  · exact (by linarith only [uc,ld] : 2 ≤ -(c-d)).trans (neg_le_abs _)
  simpa only [Int.cast_one,div_one] using hdet



/-! ## Integral trace via a four-dimensional rational span

We work with tuples. Stability under multiplication on the span is
closed under products by composition. This avoids any assumption that
the four roots generate the full ring of integers.
-/

open Quartic (Vec span4 stable)

lemma stable_root (r : Vec) (hr : ∀ i, f (r i)=0) : r ∈ stable r := by
  rintro z ⟨a,b,c,d,h⟩
  refine ⟨-1308161*d,a-2088964*d,b+9210*d,c+4092*d,fun i => ?_⟩
  rw [Pi.mul_apply,h]
  push_cast
  have he := hr i
  unfold f at he
  linear_combination (d:ℝ)*he

open Quartic (order stable_rat int_of_rat)

lemma Opp.powers {x y : ℝ} (p : Opp x y) :
    x^2+y^2=4093*level x+7164 ∧ x^3+y^3=16758278*level x+25134090 := by
  have h := (level_eq x p.fx).2
  rw [← p.sum] at h ⊢
  constructor
  · linear_combination h-p.pair
  linear_combination (2*(x+y)+8187)*h/2-3*(x+y)*p.pair/2

lemma trace_ok (r : Vec) (p : Opp (r 0) (r 2)) (q : Opp (r 1) (r 3))
    (hn : level (r 0) ≠ level (r 1)) : IntegralTrace (order r) := by
  rintro z ⟨hh,hi⟩
  have he : span4 r 1 := ⟨1,0,0,0,by simp⟩
  have hd : span4 r z := by simpa only [mul_one] using hh 1 he
  obtain ⟨a,b,c,d,h⟩ := hd
  have ht := (other_branch p.fx q.fx hn).1
  have h₁ : r 0+r 1+r 2+r 3=4092 := by linear_combination p.sum+q.sum+ht
  have h₂ : r 0^2+r 1^2+r 2^2+r 3^2=4093*4092+14328 := by
    linear_combination p.powers.1+q.powers.1+4093*ht
  have h₃ : r 0^3+r 1^3+r 2^3+r 3^3=16758278*4092+50268180 := by
    linear_combination p.powers.2+q.powers.2+16758278*ht
  apply int_of_rat (IsIntegral.sum z (fun i _ => hi i))
    (4*a+4092*b+(4093*4092+14328)*c+(16758278*4092+50268180)*d)
  rw [Fin.sum_univ_four,h,h,h,h]
  push_cast
  linear_combination (b:ℝ)*h₁+(c:ℝ)*h₂+(d:ℝ)*h₃



def other (r : Vec) := fun i => level (r i)-r i
def Xvec (r : Vec) := fun i => U (r i)
def Yvec (r : Vec) := fun i => W (r i)
def beta (r : Vec) (u v : ℤ) := fun i => (u:ℝ)-v*r i

open Quartic (stable_div)

lemma other_mem {r : Vec} (hr : ∀ i, f (r i)=0) : other r ∈ stable r := by
  let S := stable r
  have h := stable_root r hr
  have hh : (4*r^3-16370*r^2-26608*r+8369160 : Vec) ∈ S :=
    S.add_mem (S.sub_mem (S.sub_mem
      (S.mul_mem (by exact_mod_cast natCast_mem S 4) (S.pow_mem h 3))
      (S.mul_mem (by exact_mod_cast natCast_mem S 16370) (S.pow_mem h 2)))
      (S.mul_mem (by exact_mod_cast natCast_mem S 26608) h))
      (by exact_mod_cast natCast_mem S 8369160)
  have he := S.sub_mem (stable_div hh 2047) h
  convert! he using 1

lemma vectors_mem {r z : Vec} (hz : z ∈ stable r) (hf : ∀ i, f (z i)=0) :
    Xvec z ∈ order r ∧ Yvec z ∈ order r := by
  let S := stable r
  have hD : (2*z+1 : Vec) ∈ S :=
    S.add_mem (S.mul_mem (by exact_mod_cast natCast_mem S 2) hz) S.one_mem
  have hW : (-181437134981-298026558839*z-12347734655*z^2+3033747*z^3 : Vec) ∈ S :=
    S.add_mem (S.sub_mem (S.sub_mem
      (S.neg_mem (by exact_mod_cast natCast_mem S 181437134981))
      (S.mul_mem (by exact_mod_cast natCast_mem S 298026558839) hz))
      (S.mul_mem (by exact_mod_cast natCast_mem S 12347734655) (S.pow_mem hz 2)))
      (S.mul_mem (by exact_mod_cast natCast_mem S 3033747) (S.pow_mem hz 3))
  have hi (i : Fin 4) := map_integral (x:=z i) (hf i)
  refine ⟨⟨?_,fun i => (hi i).1.1⟩,⟨?_,fun i => (hi i).2.1⟩⟩
  · convert! S.pow_mem (stable_div (S.pow_mem hD 2) 2047) 2 using 1
  convert! stable_div hW 65504 using 1

open Quartic (of_inverse)

lemma units {r : Vec} (hp : ∀ i, Opp (r i) (other r i)) :
    UnitAt (order r) (Xvec r) ∧ UnitAt (order r) (Yvec r) := by
  have hr (i : Fin 4) := (hp i).fx
  have h := vectors_mem (stable_root r hr) hr
  have h' := vectors_mem (other_mem hr) (fun i => (hp i).fy)
  refine ⟨of_inverse h.1 h'.1 (fun i => (hp i).relative.1),
    of_inverse h.2 h'.2 (fun i => (hp i).relative.2)⟩

lemma unit_beta {r z : Vec} (hz : z ∈ stable r) (hf : ∀ i, f (z i)=0)
    (u v : ℤ) (he : form u v=1) : UnitAt (order r) (beta z u v) := by
  let S := order r
  have hmem : z ∈ S := ⟨hz,fun i => int_root (hf i)⟩
  have hm : beta z u v ∈ S := S.sub_mem (intCast_mem S u) (S.mul_mem (intCast_mem S v) hmem)
  let b := beta z u v
  let w : Vec := ((4*u^3-12276*u^2*v-18420*u*v^2+2088964*v^3:ℤ):Vec)-
    ((6*u^2-12276*u*v-9210*v^2:ℤ):Vec)*b+((4*u-4092*v:ℤ):Vec)*b^2-b^3
  have hw : w ∈ S := S.sub_mem (S.add_mem
    (S.sub_mem (intCast_mem _ _) (S.mul_mem (intCast_mem _ _) hm))
    (S.mul_mem (intCast_mem _ _) (S.pow_mem hm _))) (S.pow_mem hm _)
  apply of_inverse hm hw
  intro i
  have ht := hf i
  unfold f at ht
  unfold form at he
  simp only [w,b,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.intCast_apply,beta]
  push_cast
  linear_combination he-(v:ℝ)^4*ht

def quotient (r : Vec) (u v : ℤ) := beta r u v * (beta (other r) u v)⁻¹

lemma ratio_unit {r : Vec} (hp : ∀ i, Opp (r i) (other r i))
    (u v : ℤ) (he : form u v=1) :
    UnitAt (order r) (quotient r u v) ∧ ∀ i,
      log (quotient r u v i)=log ((u:ℝ)-v*r i)-log ((u:ℝ)-v*other r i) := by
  have hr (i : Fin 4) := (hp i).fx
  have h := unit_beta (stable_root r hr) hr u v he
  have h' := unit_beta (other_mem hr) (fun i => (hp i).fy) u v he
  refine ⟨⟨(order r).mul_mem h.1 h'.2.1,?_,fun i =>
    mul_ne_zero (h.2.2 i) (inv_ne_zero (h'.2.2 i))⟩,?_⟩
  · unfold quotient
    rw [mul_inv,inv_inv]
    exact (order r).mul_mem h.2.1 h'.1
  intro i
  change log (beta r u v i * (beta (other r) u v i)⁻¹)=_
  rw [Real.log_mul (h.2.2 i) (inv_ne_zero (h'.2.2 i)),Real.log_inv,← sub_eq_add_neg]
  rfl


lemma paired (r : Vec) (p : Opp (r 0) (r 2)) (q : Opp (r 1) (r 3)) :
    (∀ i, Opp (r i) (other r i)) ∧
    other r 0=r 2 ∧ other r 1=r 3 ∧ other r 2=r 0 ∧ other r 3=r 1 := by
  have ha : other r 0=r 2 := by unfold other;linear_combination -p.sum
  have hb : other r 1=r 3 := by unfold other;linear_combination -q.sum
  have hc : other r 2=r 0 := by unfold other;linear_combination -p.swap.sum
  have hd : other r 3=r 1 := by unfold other;linear_combination -q.swap.sum
  refine ⟨?_,ha,hb,hc,hd⟩
  intro i
  fin_cases i
  · exact ha.symm ▸ p
  · exact hb.symm ▸ q
  · exact hc.symm ▸ p.swap
  exact hd.symm ▸ q.swap


open Quartic (skew opposite_logs bounded_relation small_gap)

lemma beta_upper {u v a b : ℝ} (hv : 100000 ≤ |v|)
    (ha : |u-v*a| ≤ 1) (hla : |a| ≤ 5000) (hlb : |b| ≤ 5000) :
    |u-v*b| ≤ |v|^2 := by
  have h := abs_add_le (u-v*a) (v*(a-b))
  rw [show u-v*a+v*(a-b)=u-v*b by ring,abs_mul] at h
  have ht := (abs_sub a b).trans (add_le_add hla hlb)
  have hh := mul_le_mul_of_nonneg_left ht (abs_nonneg v)
  nlinarith only [ha,h,hh,hv,sq_nonneg (|v|-100000)]


open Quartic (close_factor sizes log_diff)

lemma compare_point (u v : ℝ) {x y z t : ℝ}
    (hx : |u-v*x| ≤ 1) (hxy : 2 ≤ |x-y|) (hxz : 2 ≤ |x-z|) (hxt : 2 ≤ |x-t|)
    (hv : 10^500 < |v|) (hf : f x=0) (p : Opp y z) (hap : level y ≠ level x)
    (he : (u-v*x)*(u-v*y)*(u-v*z)*(u-v*t)=1)
    (hd : Separation (log (U y)) (log (W y)))
    {k : ℕ} (hk : 0 < k) (hl : k ≤ 10^12) (m n : ℤ)
    (hm : |(m:ℝ)| ≤ 10^16*log |v|) (hn : |(n:ℝ)| ≤ 10^16*log |v|)
    (hlin : (k:ℝ)*(log (u-v*y)-log (u-v*z))=(m:ℝ)*log (U y)+n*log (W y)) :
    False := by
  have hh := denom_large hv
  have hbp := small_gap hh hx hxy
  have hcp := small_gap hh hx hxz
  have htp := small_gap hh hx hxt
  have h₀ : |u-v*x| * |v|^2 ≤ 8 := by
    rw [sq]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hbp hcp (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    rw [← mul_assoc,← abs_mul,← abs_mul]
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ |u-v*t| by linarith only [hh,htp])
      (abs_nonneg ((u-v*x)*(u-v*y)*(u-v*z)))
    rw [mul_one,← abs_mul,he,abs_one] at h
    exact h.trans (by norm_num)
  have hne := left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (ne_zero_of_eq_one he)))
  have hwide : 10^16*log |v| ≤ 10^28*log |v| := by
    linarith only [log_large_denom hv]
  exact cannot_approximate hd hv ((by norm_num : (1:ℝ) ≤ 2).trans hxy)
    ((by norm_num : (1:ℝ) ≤ 2).trans hxz) p.distinct hne h₀ (k:=4) (by decide) (by decide)
    hk hl (by simpa only [Nat.cast_ofNat] using cross_log hf p hap)
    m n (hm.trans hwide) (hn.trans hwide) hlin



lemma relation (r : Vec) (p : Opp (r 0) (r 2)) (q : Opp (r 1) (r 3))
    (ha : level (r 0) ≠ level (r 1)) (hg : ∀ i, Good (r i))
    (hd : 1 ≤ |log (U (r 0))*log (W (r 1))-log (W (r 0))*log (U (r 1))|)
    (u v : ℤ) (he : form u v=1) (hl : 1 ≤ log |(v:ℝ)|)
    (hb : ∀ i, |log (beta r u v i)| ≤ 10*log |(v:ℝ)|) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 10^12 ∧ ∃ m n : ℤ,
      |(m:ℝ)| ≤ 10^16*log |(v:ℝ)| ∧ |(n:ℝ)| ≤ 10^16*log |(v:ℝ)| ∧
      (k:ℝ)*(log (beta r u v 0)-log (beta r u v 2))=(m:ℝ)*log (U (r 0))+n*log (W (r 0)) ∧
      (k:ℝ)*(log (beta r u v 1)-log (beta r u v 3))=(m:ℝ)*log (U (r 1))+n*log (W (r 1)) := by
  obtain ⟨hp,h₀,h₁,h₂,h₃⟩ := paired r p q
  obtain ⟨hX,hY⟩ := units hp
  obtain ⟨hV,hh⟩ := ratio_unit hp u v he
  let Z := quotient r u v
  have h0 : log (Z 0)=log (beta r u v 0)-log (beta r u v 2) := by
    simp only [Z,hh,h₀,beta]
  have h1 : log (Z 1)=log (beta r u v 1)-log (beta r u v 3) := by
    simp only [Z,hh,h₁,beta]
  have h2 : log (Z 2)=log (beta r u v 2)-log (beta r u v 0) := by
    simp only [Z,hh,h₂,beta]
  have h3 : log (Z 3)=log (beta r u v 3)-log (beta r u v 1) := by
    simp only [Z,hh,h₃,beta]
  have hx : skew (fun i => log (Xvec r i)) :=
    ⟨opposite_logs (.inl p.relative.1),opposite_logs (.inl q.relative.1)⟩
  have hy : skew (fun i => log (Yvec r i)) :=
    ⟨opposite_logs (.inl p.relative.2),opposite_logs (.inl q.relative.2)⟩
  have hz : skew (fun i => log (Z i)) := by
    exact ⟨show log (Z 0)+log (Z 2)=0 by rw [h0,h2];ring,
      show log (Z 1)+log (Z 3)=0 by rw [h1,h3];ring⟩
  have hmag (i : Fin 4) : |log (Z i)| ≤ 20*log |(v:ℝ)| := by
    fin_cases i
    · exact h0.symm ▸ log_diff (hb 0) (hb 2)
    · exact h1.symm ▸ log_diff (hb 1) (hb 3)
    · exact h2.symm ▸ log_diff (hb 2) (hb 0)
    exact h3.symm ▸ log_diff (hb 3) (hb 1)
  obtain ⟨k,hk,hk',m,n,hm,hn,hlin⟩ := bounded_relation (order r) (trace_ok r p q ha)
    (Xvec r) (Yvec r) Z hX hY hV hx hy hz (fun i => (hg i).1)
    (fun i => (hg i).2.1) hd _ hl hmag
  refine ⟨k,hk,hk',m,n,hm,hn,?_,?_⟩
  · rw [← h0];exact hlin 0
  rw [← h1];exact hlin 1


set_option maxHeartbeats 1700000 in
theorem no_point (u v : ℤ) (hv : 10^500 < |v|)
    (hu : u^4-4092*u^3*v-9210*u^2*v^2+2088964*u*v^3+1308161*v^4=1) : False := by
  obtain ⟨a,b,c,d,h⟩ := quartet
  let r : Vec := ![a,b,c,d]
  have hr (i : Fin 4) : f (r i)=0 := by
    fin_cases i;exact h.p.fx;exact h.q.fx;exact h.p.fy;exact h.q.fy
  have hg (i : Fin 4) : Good (r i) := by
    fin_cases i;exact h.ga;exact h.gb;exact h.gc;exact h.gd
  let V := beta r u v
  let Q := |(v:ℝ)|
  have hq : 10^500 < Q := by
    have h' : ((10^500:ℤ):ℝ) < ((|v|:ℤ):ℝ) := Int.cast_lt.mpr hv
    rw [Int.cast_pow,Int.cast_ofNat,Int.cast_abs] at h'
    exact h'
  have hl := log_large_denom hq
  have hq' : 100000 ≤ Q := by
    exact (show (100000:ℝ) ≤ 10^5 by norm_num).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 5 ≤ 500)).trans hq.le)
  have hf : form u v=1 := by unfold form;exact_mod_cast hu
  have hp : V 0*V 1*V 2*V 3=1 := (factor_four h.p h.q h.apart u v).trans hf
  have hh := close_factor hp
  obtain ⟨t,h₀,h₁⟩ : ∃ t : ℝ, |t| ≤ 5000 ∧ |(u:ℝ)-v*t| ≤ 1 := by
    rcases hh with hh|hh|hh|hh
    · exact ⟨a,h.ba,hh⟩
    · exact ⟨b,h.bb,hh⟩
    · exact ⟨c,h.bc,hh⟩
    exact ⟨d,h.bd,hh⟩
  have hV := unit_beta (stable_root r hr) hr u v hf
  have hub (i : Fin 4) : log (V i) ≤ 2*log Q := by
    have hroot : |r i| ≤ 5000 := by fin_cases i;exact h.ba;exact h.bb;exact h.bc;exact h.bd
    have he : |V i| ≤ Q^2 := beta_upper hq' h₁ h₀ hroot
    have ht := Real.log_le_log (abs_pos.mpr (hV.2.2 i)) he
    rw [Real.log_abs,Real.log_pow] at ht
    norm_num only [Nat.cast_ofNat] at ht
    exact ht
  obtain ⟨k,hk,hk',m,n,hm,hn,ha,hb⟩ :=
    relation r h.p h.q h.apart hg h.det u v hf hl (sizes hp hub hl)
  have flip {x y : ℝ} (he : 2 ≤ |x-y|) : 2 ≤ |y-x| := by rw [abs_sub_comm];exact he
  rcases hh with hh|hh|hh|hh
  · have he : V 0*V 1*V 3*V 2=1 := by linear_combination hp
    exact compare_point u v (x:=a) (y:=b) (z:=d) (t:=c) hh h.ab h.ad h.ac
      hq h.p.fx h.q h.apart.symm he h.second hk hk' m n hm hn hb
  · have he : V 1*V 0*V 2*V 3=1 := by linear_combination hp
    exact compare_point u v (x:=b) (y:=a) (z:=c) (t:=d) hh (flip h.ab) h.bcGap h.bdGap
      hq h.q.fx h.p h.apart he h.first hk hk' m n hm hn ha
  · have he : V 2*V 1*V 3*V 0=1 := by linear_combination hp
    exact compare_point u v (x:=c) (y:=b) (z:=d) (t:=a) hh (flip h.bcGap) h.cd (flip h.ac)
      hq h.p.fy h.q (by rw [← h.p.same];exact h.apart.symm) he h.second hk hk' m n hm hn hb
  have he : V 3*V 0*V 2*V 1=1 := by linear_combination hp
  exact compare_point u v (x:=d) (y:=a) (z:=c) (t:=b) hh (flip h.ad) (flip h.cd) (flip h.bdGap)
    hq h.q.fy h.p (by rw [← h.q.same];exact h.apart) he h.first hk hk' m n hm hn ha


end Wide

namespace D2047
open QuadraticAlgebra

open D127 (line_point norm_bounds clear_power scalar_cancel drop_coprime)

lemma flip_dvd {x : ℤ} {a : (QuadraticAlgebra ℤ (-512) 1)} (h : algebraMap ℤ _ x ∣ a) :
    algebraMap ℤ _ x ∣ star a := by
  obtain ⟨hr,hi⟩ := algebraMap_dvd_iff.mp h
  rw [algebraMap_dvd_iff,re_star,im_star]
  simpa using And.intro (dvd_add hr hi) hi

/-- A single linear congruence suffices even without trace one.
Both uses of coprimality are essential at the second extraction. -/
lemma product_coords (α : (QuadraticAlgebra ℤ (-512) 1)) (ha : IsCoprime α (star α))
    (X u v : ℤ) (hn : X ∣ α.norm) (hl : X ∣ v*α.re-α.im*u) :
    let η : (QuadraticAlgebra ℤ (-512) 1) := ⟨u,v⟩
    algebraMap ℤ _ X ∣ η*star α ∧ X ∣ η.norm := by
  let η : (QuadraticAlgebra ℤ (-512) 1) := ⟨u,v⟩
  let z := η*star α
  let C := algebraMap ℤ (QuadraticAlgebra ℤ (-512) 1)
  have hi : X ∣ z.im := by
    rw [show z.im=v*α.re-α.im*u by simp only [z,η,im_mul,re_star,im_star];ring]
    exact hl
  have h₁ : C X ∣ α*z := by
    rw [show α*z=η*C α.norm by unfold C z;rw [algebraMap_norm_eq_mul_star];ring]
    exact dvd_mul_of_dvd_right (map_dvd C hn) _
  have h₂ : C X ∣ z-C z.re := by
    rw [algebraMap_dvd_iff]
    simp [C,hi]
  have h₃ : C X ∣ α*C z.re := by
    have h := dvd_sub h₁ (dvd_mul_of_dvd_right h₂ α)
    rwa [mul_sub,sub_sub_cancel] at h
  have h₄ := flip_dvd h₃
  rw [star_mul,show star (C z.re) = C z.re by ext <;> simp [C],mul_comm] at h₄
  have hd : C X ∣ z := (sub_add_cancel z (C z.re)) ▸
    dvd_add h₂ (drop_coprime ha h₃ h₄)
  refine ⟨hd,?_⟩
  apply (algebraMap_dvd_iff_dvd (a:=(-512:ℤ)) (b:=(1:ℤ))).mp
  change C X ∣ C η.norm
  have hb : C X ∣ (star α)*C η.norm := by
    rw [show (star α)*C η.norm=star η*z by unfold C z;rw [algebraMap_norm_eq_mul_star];ring]
    exact dvd_mul_of_dvd_right hd _
  have hh := flip_dvd hb
  rw [star_mul,star_star,show star (C η.norm)=C η.norm by ext <;> simp [C],mul_comm] at hh
  exact drop_coprime ha hh hb



/-! ## The extra ramified prime in discriminant -2047

Reduce the trace modulo 89. The fourth power of the trace is fixed
for both extractions, even if the first square occurs with a minus sign.
This excludes a nonreal residual and also the scalars divisible by 23.
-/

abbrev A := QuadraticAlgebra ℤ (-512) 1

def tau (x : A) : ZMod 89 := ((2*x.re+x.im:ℤ) : ZMod 89)

lemma tau_mul (x y : A) : 2*tau (x*y)=tau x*tau y := by
  unfold tau
  rw [re_mul,im_mul]
  push_cast
  have hd : (2047:ZMod 89)=0 := by decide +kernel
  linear_combination -(x.im:ZMod 89)*y.im*hd

lemma tau_square (x : A) : (tau x)^2=2*tau (x^2) := by
  rw [sq,sq,tau_mul]

lemma tau_seed (x : A) (hx : x.re-1023*x.im=1) : tau x=2 := by
  have he : 2*x.re+x.im=2+2047*x.im := by linear_combination 2*hx
  unfold tau
  rw [he]
  push_cast
  rw [show (2047:ZMod 89)=0 by decide +kernel,zero_mul,add_zero]

lemma tau_root (x y : A) (hx : tau x=2) (h : x=y^2 ∨ x= -(y^2)) :
    (tau y)^4=16 := by
  rw [show 4=2*2 by decide,pow_mul,tau_square]
  rcases h with h|h
  · rw [← h,hx];norm_num
  have hh : tau (-y^2)= -(tau (y^2)) := by
    unfold tau
    rw [re_neg,im_neg,show 2* -(y^2).re+ -(y^2).im= -(2*(y^2).re+(y^2).im) by ring,Int.cast_neg]
  rw [h,hh] at hx
  rw [neg_eq_iff_eq_neg.mp hx]
  norm_num

lemma tau_excludes (α δ z : A) (hα : tau α ^ 4=16) (h : z^2=α*δ) :
    let t := 2*δ.re+δ.im
    t^2≠33^2 ∧ t^2≠46^2 ∧ t^2≠92^2 := by
  have hr : (tau z)^8=16*((tau δ)^2)^2 := by
    rw [show 8=2*4 by decide,pow_mul,tau_square,h,tau_mul,mul_pow,hα,← pow_mul]
  have bad : ∀ b : ZMod 89, b^8≠16*(33^2)^2 ∧ b^8≠16*(46^2)^2 ∧ b^8≠16*(92^2)^2 :=
    by decide +kernel
  have hb := bad (tau z)
  rw [hr] at hb
  unfold tau at hb
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro he
    apply hb.1
    rw [← Int.cast_pow,he,Int.cast_pow,Int.cast_ofNat]
  · intro he
    apply hb.2.1
    rw [← Int.cast_pow,he,Int.cast_pow,Int.cast_ofNat]
  intro he
  apply hb.2.2
  rw [← Int.cast_pow,he,Int.cast_pow,Int.cast_ofNat]

set_option maxHeartbeats 2600000 in
lemma small_residual (α δ z : A) (hα : tau α ^ 4=16) (he : z^2=α*δ)
    (c : ℤ) (hc : 1 ≤ c) (hle : c ≤ 47) (hd : δ.norm=c^2) :
    (δ.re=c ∨ δ.re= -c) ∧ δ.im=0 ∧ ¬(23:ℤ) ∣ c := by
  obtain ⟨h33,h46,h92⟩ := tau_excludes α δ z hα he
  let t := 2*δ.re+δ.im
  have ht : t^2+2047*δ.im^2=4*c^2 := by unfold t;rw [← hd,norm_def];ring
  have hhi : |δ.im| ≤ 2 := by
    rw [abs_le]
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg t]
  have hht : |t| ≤ 94 := by
    rw [abs_le]
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg δ.im]
  have chk : ∀ i : Fin 47, ∀ j : Fin 3, ∀ k : Fin 95,
      let a := (i.val:ℤ)+1
      let b := (j.val:ℤ)
      let r := (k.val:ℤ)
      r^2+2047*b^2=4*a^2 → r^2≠33^2 → r^2≠46^2 → r^2≠92^2 →
        b=0 ∧ ¬(23:ℤ) ∣ a := by decide +kernel
  have h := chk ⟨(c-1).toNat,by omega⟩ ⟨δ.im.natAbs,by apply (Nat.cast_lt (α:=ℤ)).mp;rw [Int.natCast_natAbs,Nat.cast_ofNat];omega⟩ ⟨t.natAbs,by apply (Nat.cast_lt (α:=ℤ)).mp;rw [Int.natCast_natAbs,Nat.cast_ofNat];omega⟩
  dsimp only at h
  rw [show (((c-1).toNat:ℕ):ℤ)+1=c by omega,Int.natCast_natAbs,
    Int.natCast_natAbs,sq_abs,sq_abs] at h
  obtain ⟨hi,hc'⟩ := h ht h33 h46 h92
  have hi' : δ.im=0 := abs_eq_zero.mp hi
  rw [norm_def,hi'] at hd
  have hs : δ.re^2=c^2 := by simpa [sq] using hd
  exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp hs,hi',hc'⟩

lemma prime_square {p : ℕ} (hp : p.Prime) (hle : p ≤ 47) (h23 : p ≠ 23) (z : (QuadraticAlgebra ℤ (-512) 1))
    (hd : algebraMap ℤ _ (p:ℤ) ∣ z^2) : algebraMap ℤ _ (p:ℤ) ∣ z := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hs : ¬(p:ℤ) ∣ (2047:ℤ) := by
    intro hd'
    have hh : p ∣ 23*89 := by
      rw [show 23*89=2047 by decide]
      exact_mod_cast hd'
    rcases hp.dvd_mul.mp hh with h|h
    · exact h23 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 23)).mp h)
    have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 89)).mp h
    omega
  have hn : (p:ℤ) ∣ z.norm := by
    obtain ⟨a,ha⟩ := hd
    have h := congrArg QuadraticAlgebra.norm ha
    rw [map_pow,map_mul,QuadraticAlgebra.norm_algebraMap] at h
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_,h⟩
  obtain ⟨hr,hi⟩ := algebraMap_dvd_iff.mp hd
  have ht : (p:ℤ) ∣ 2*z.re+z.im := by
    apply hpi.dvd_of_dvd_pow (n:=2)
    rw [show (2*z.re+z.im)^2=(2*(z^2).re+(z^2).im)+2*z.norm by
      simp [sq,norm_def];ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hr _) hi) (dvd_mul_of_dvd_right hn _)
  have hb : (p:ℤ) ∣ z.im := by
    have hh : (p:ℤ) ∣ 2047*z.im^2 := by
      rw [show 2047*z.im^2=4*z.norm-(2*z.re+z.im)^2 by rw [norm_def];ring]
      exact dvd_sub (dvd_mul_of_dvd_right hn _) (dvd_pow ht (by decide : (2:ℕ)≠0))
    exact hpi.dvd_of_dvd_pow ((hpi.dvd_or_dvd hh).resolve_left hs)
  have ha : (p:ℤ) ∣ z.re := by
    apply hpi.dvd_of_dvd_pow (n:=2)
    rw [show z.re^2=z.norm-z.im*(z.re+512*z.im) by rw [norm_def];ring]
    exact dvd_sub hn (dvd_mul_of_dvd_left hb _)
  exact algebraMap_dvd_iff.mpr ⟨ha,hb⟩


/-- Remove a rational factor at most 47 from a square of a primitive element. -/
lemma remove_scalar (α : (QuadraticAlgebra ℤ (-512) 1)) (ha : IsCoprime α (star α)) (c : ℕ)
    (hc : 0 < c) (hle : c ≤ 47) (hr : ¬ 23 ∣ c) (z : (QuadraticAlgebra ℤ (-512) 1))
    (he : z^2=α*algebraMap ℤ _ (c:ℤ)) : ∃ w : (QuadraticAlgebra ℤ (-512) 1), α=w^2 := by
  induction c using Nat.strong_induction_on generalizing z with
  | h c ih =>
    by_cases hc1 : c=1
    · exact ⟨z,by simpa [hc1] using he.symm⟩
    obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd hc1
    let C := algebraMap ℤ (QuadraticAlgebra ℤ (-512) 1)
    have hd : C (p:ℤ) ∣ z^2 := by
      rw [he]
      exact dvd_mul_of_dvd_right (map_dvd C (show (p:ℤ) ∣ c by exact_mod_cast hpc)) _
    obtain ⟨v,hv⟩ := prime_square hp ((Nat.le_of_dvd hc hpc).trans hle) (by rintro rfl;exact hr hpc) z hd
    rw [hv,mul_pow,← map_pow] at he
    have h₁ : C ((p:ℤ)^2) ∣ α*C (c:ℤ) := ⟨_,he.symm⟩
    have h₂ := flip_dvd h₁
    rw [star_mul,show star (C (c:ℤ))=C (c:ℤ) by ext <;> simp [C],mul_comm] at h₂
    have h₃ : (p:ℤ)^2 ∣ (c:ℤ) := algebraMap_dvd_iff_dvd.mp (drop_coprime ha h₁ h₂)
    obtain ⟨d,hd⟩ : p^2 ∣ c := by exact_mod_cast h₃
    have hpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd;omega)
    have hlt : d < c := by
      rw [hd]
      exact lt_mul_of_one_lt_left hpos (by nlinarith [hp.two_le])
    rw [hd,Nat.cast_mul,Nat.cast_pow,map_mul,mul_left_comm α] at he
    have hr' : ¬23 ∣ d := fun h => hr (hd.symm ▸ dvd_mul_of_dvd_right h (p^2))
    exact ih d hlt hpos (by omega) hr' v (scalar_cancel
      (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)) he)


lemma extract_sign (α : A) (ht : tau α ^ 4=16) (ha : IsCoprime α (star α)) {X : ℕ} (hx : 0 < X)
    (hn : α.norm=(X:ℤ)^2) : ∃ w : (QuadraticAlgebra ℤ (-512) 1), α=w^2 ∨ α= -(w^2) := by
  obtain ⟨u,v,hne,hu,hv,hl⟩ := line_point X (Nat.sqrt 512) hx (by decide +kernel) α.re α.im
  let η : (QuadraticAlgebra ℤ (-512) 1) := ⟨u,v⟩
  have hn' : (X:ℤ) ∣ α.norm := by rw [hn];exact dvd_pow_self _ two_ne_zero
  obtain ⟨hprod,c,hc⟩ := product_coords α ha X u v hn' hl
  have hη : η.norm=c*X := hc.trans (mul_comm _ _)
  have hb := norm_bounds 512 (by decide) X u v hne hu hv
  have hz : u^2+u*v+((512:ℕ):ℤ)*v^2=c*X := by
    rw [← hη]
    dsimp only [η,norm_def]
    ring
  rw [hz] at hb
  have hx' : (0:ℤ) < X := by exact_mod_cast hx
  have hpos := pos_of_mul_pos_left hb.1 hx'.le
  have hle := le_of_mul_le_mul_right hb.2 hx'
  rw [show Nat.sqrt 512=22 by decide +kernel] at hle
  norm_num at hle
  let C := algebraMap ℤ (QuadraticAlgebra ℤ (-512) 1)
  have hnorm : α*star α=C (X:ℤ)^2 := by
    unfold C
    rw [← algebraMap_norm_eq_mul_star,hn,map_pow]
  obtain ⟨δ,hδ⟩ := clear_power (by decide : (0:ℕ)<2) α (star α) (C X) η ha
    (by rw [hnorm]) hprod
  have hmul : η^2=α*δ := by
    apply scalar_cancel (pow_ne_zero 2 hx'.ne')
    rw [map_pow]
    change C (X:ℤ)^2*η^2=C (X:ℤ)^2*(α*δ)
    linear_combination α*hδ - η^2*hnorm
  have h := congrArg QuadraticAlgebra.norm hmul
  rw [map_pow,map_mul,hn,hη,mul_pow] at h
  have hd : δ.norm=c^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx'.ne')
    rw [← h,mul_comm]
  obtain ⟨hs,hi,h23⟩ := small_residual α δ η ht hmul c (by omega) hle hd
  have her : δ=C δ.re := by ext <;> simp [C,hi]
  rw [her] at hmul
  rcases hs with hs|hs
  · rw [hs] at hmul
    obtain ⟨w,hw⟩ := remove_scalar α ha c.toNat (by omega) (by omega) (by omega) η
      (by rw [Int.toNat_of_nonneg hpos.le];exact hmul)
    exact ⟨w,.inl hw⟩
  rw [hs,map_neg,mul_neg,← neg_mul] at hmul
  have ha' : IsCoprime (-α) (star (-α)) := by rw [star_neg];exact ha.neg_left.neg_right
  obtain ⟨w,hw⟩ := remove_scalar (-α) ha' c.toNat (by omega) (by omega) (by omega) η
    (by rw [Int.toNat_of_nonneg hpos.le];exact hmul)
  exact ⟨w,.inr (by rw [← hw,neg_neg])⟩

/-- The sign of y can be chosen so that y=1+1024h. -/
lemma orientation {T y : ℤ} (he : 2048*T - 2047*y^2 = 1) :
    ∃ h : ℤ, T = 1 + 2047*h + 1048064*h^2 := by
  have hodd : ¬ (2:ℤ) ∣ y := by
    intro hy
    have := dvd_pow hy (by decide : (2:ℕ) ≠ 0)
    omega
  obtain ⟨Y,hY,j,hj⟩ : ∃ Y : ℤ, Y^2 = y^2 ∧ (4:ℤ) ∣ Y-1 := by
    by_cases h : (4:ℤ) ∣ y-1
    · exact ⟨y,rfl,h⟩
    exact ⟨-y,by ring,by omega⟩
  have hy : Y = 4*j+1 := by omega
  have hd : (1024:ℤ) ∣ (Y-1)*(2*j+1) := by
    refine ⟨Y^2-T,?_⟩
    rw [← hY] at he
    rw [hy] at he ⊢
    linarith only [he]
  have hc : IsCoprime (2:ℤ) (2*j+1) := ⟨-j,1,by ring⟩
  have hc' : IsCoprime ((2:ℤ)^10) (2*j+1) := hc.pow_left
  norm_num at hc'
  obtain ⟨h,hh⟩ := hc'.dvd_of_dvd_mul_right hd
  have hY' : Y = 1024*h+1 := by omega
  rw [← hY,hY'] at he
  refine ⟨h,?_⟩
  linarith only [he]

set_option maxHeartbeats 1300000 in
lemma trace_form (z : (QuadraticAlgebra ℤ (-512) 1)) :
    (z^4).re-1023*(z^4).im=z.re^4-4092*z.re^3*z.im-9210*z.re^2*z.im^2+
      2088964*z.re*z.im^3+1308161*z.im^4 := by
  simp only [pow_succ,pow_zero,re_one,im_one,re_mul,im_mul]
  ring

lemma fourth {X : ℕ} (hx : 0 < X) (α : (QuadraticAlgebra ℤ (-512) 1))
    (ha : α.re-1023*α.im=1) (hn : α.norm=(X:ℤ)^4) :
    ∃ z : (QuadraticAlgebra ℤ (-512) 1), z.norm=(X:ℤ) ∧ (z^4).re-1023*(z^4).im=1 := by
  have hc : IsCoprime α (star α) := by
    refine ⟨⟨0,1⟩,⟨1,-1⟩,?_⟩
    ext <;> simp;linarith
  have he : α.norm=((X^2:ℕ):ℤ)^2 := by rw [hn,Nat.cast_pow];ring
  have ht := tau_seed α ha
  obtain ⟨β,hβ⟩ := extract_sign α (by rw [ht];norm_num) hc (by positivity : 0 < X^2) he
  have hb : IsCoprime β (star β) := by
    have h₁ : β ∣ α := by
      rcases hβ with h|h <;> rw [h] <;> simp [sq]
    obtain ⟨v,hv⟩ := h₁
    exact hc.mono ⟨_,hv⟩ ⟨star v,by rw [hv,star_mul,mul_comm]⟩
  have pos (z : (QuadraticAlgebra ℤ (-512) 1)) : 0 ≤ z.norm := by
    rw [norm_def]
    nlinarith [sq_nonneg (2*z.re+z.im),sq_nonneg z.im]
  have hb' : β.norm=(X:ℤ)^2 := by
    have hh : β.norm^2=((X:ℤ)^2)^2 := by
      rw [Nat.cast_pow] at he
      rcases hβ with h|h
      · rwa [h,map_pow] at he
      rwa [h,QuadraticAlgebra.norm_neg,map_pow] at he
    nlinarith only [hh,pos β,sq_nonneg (X:ℤ)]
  obtain ⟨z,hz⟩ := extract_sign β (tau_root α β ht hβ) hb hx hb'
  have heq : z.norm^2=(X:ℤ)^2 := by
    rcases hz with h|h
    · rwa [h,map_pow] at hb'
    rwa [h,QuadraticAlgebra.norm_neg,map_pow] at hb'
  refine ⟨z,by nlinarith only [heq,pos z,(Nat.cast_nonneg X : (0:ℤ) ≤ X)],?_⟩
  have h4 : β^2=z^4 := by rcases hz with h|h <;> rw [h] <;> ring
  rw [h4] at hβ
  rcases hβ with h|h
  · rwa [h] at ha
  rw [h,re_neg,im_neg] at ha
  have hneg : z.re^4-4092*z.re^3*z.im-9210*z.re^2*z.im^2+
      2088964*z.re*z.im^3+1308161*z.im^4 = -1 := by
    rw [← trace_form z]
    linarith only [ha]
  have hmod : (4:ℤ) ∣ (z.re^2+z.im^2)^2+1 := by
    refine ⟨1023*z.re^3*z.im+2303*z.re^2*z.im^2-522241*z.re*z.im^3-327040*z.im^4,?_⟩
    linear_combination hneg
  have bad : ∀ x : ℤ, ¬ (4:ℤ) ∣ x^2+1 := by
    intro x hd
    have ht := Int.mod_modEq x 4
    have he' := ((ht.pow 2).add (Int.ModEq.refl 1)).trans (Int.modEq_zero_iff_dvd.mpr hd)
    have : 0 ≤ x%4 := by omega
    have : x%4 < 4 := by omega
    interval_cases x%4 <;> norm_num [Int.ModEq] at he'
  exact (bad _ hmod).elim

theorem quartic_form {x y : ℕ} (hx : 1 < x) (h : 2047*y^2+1=2048*x^4) :
    ∃ u v : ℤ, u^4-4092*u^3*v-9210*u^2*v^2+2088964*u*v^3+1308161*v^4=1 ∧
      (x:ℤ)=u^2+u*v+512*v^2 := by
  have he : 2048*(x:ℤ)^4-2047*(y:ℤ)^2=1 := by
    have hh : 2047*(y:ℤ)^2+1=2048*(x:ℤ)^4 := by exact_mod_cast h
    linarith
  obtain ⟨k,hk⟩ := orientation he
  let α : (QuadraticAlgebra ℤ (-512) 1) := ⟨1+1023*k,k⟩
  have ht : α.re-1023*α.im=1 := by simp [α]
  have hn : α.norm=(x:ℤ)^4 := by
    dsimp only [α,norm_def]
    linear_combination -hk
  obtain ⟨z,hnz,hz⟩ := fourth (by omega : 0 < x) α ht hn
  exact ⟨z.re,z.im,by rw [← trace_form z];exact hz,by rw [← hnz,norm_def];ring⟩

/-- Reconstruct the full integral equation from the binary form. -/
theorem restore (u v : ℤ)
    (h : u^4-4092*u^3*v-9210*u^2*v^2+2088964*u*v^3+1308161*v^4=1) :
    let z : (QuadraticAlgebra ℤ (-512) 1) := ⟨u,v⟩
    2048*(u^2+u*v+512*v^2)^4-2047*(1+1024*(z^4).im)^2=1 := by
  let z : (QuadraticAlgebra ℤ (-512) 1) := ⟨u,v⟩
  have ht : (z^4).re-1023*(z^4).im=1 := (trace_form z).trans h
  have hn : u^2+u*v+512*v^2=z.norm := by simp [z,norm_def];ring
  change 2048*(u^2+u*v+512*v^2)^4-2047*(1+1024*(z^4).im)^2=1
  rw [hn,← map_pow,norm_def,show (z^4).re = 1+1023*(z^4).im by linarith only [ht]]
  ring


end D2047

/-!
# Finite denominator certificates for integral binary quartics

For x,y positive integers one weighted denominator is r*x+s*y.
A positive-coefficient test excludes x ≤ k*y. The coordinates at
the next step are y and x-k*y. Only the list of k's is provided.
-/
namespace WideCones

open QuarticCones (form clear clear_sound check check_sound)

def pathA : List ℕ := [
    0,1,1,2,8,1,1,15,2,1,1,2,1,5,2,2,1,1,1,1,4,1,2,1,2,1,7,2,3,8,4,2,1,
    11,1,1,1,1,1,1,4,1,2,1,3,2,1,1,1,2,6,1,3,2,2,1,15,4,1,1,2,1,1,2,1,2,
    1,5,1,9,2,2,1,1,1,7,31,5,1,7,3,1,10,2,6,1,1,1,6,6,21359,30,1,1,1,1,2,1,2,
    2,3,1,11,5,5,6,8,1,370,1,10,6,12,2,16,1,35,10,1,1,21,3,5,1,1,1,2,1,1,4,3,2,
    11,2,11,1,1,7,12,19,1,1,12,2,1,1,5,2,2,5,1,3,1,4,2,1,3,1,1,1,1,1,1,1,1,
    5,1,3,1,1,1,1,16,1,2,4,2,58,1,6,1,3,1,2,2,4,1,1,1,23,1,1,2,4,7,8,4,5,
    1,4,2,141,1,20,1,2,39,1,4,1,131,1,3,1,118,1,4,2,3,96,1,4,1,3,1,1,5,3,67,1,1,
    8,1,1,2,1,1,1,1,1,1,13,10,1,2,34,3,2,1,1,3,1,2,1,3,1,2,1,1,22,1,2,4,2,
    4,1,1,1,1,1,2,1,3,2,1,1,9,4,1,1,2,1,3,4,2,3,1,4,3,10,2,1,10,4,7,1,1,
    27,1,15,8,16,3,7,1,4,14,3,8,1,1,2,62,5,22,1,1,1,1,2,1,5,1,2,1,2,21,1,2,1,
    3,1,13,1,100,12,16,1,16,1,1,6,2,2,1,2,12,4,2,1,1,1,3,7,47,1,12,1,23,5,11,1,1,
    1,1,7,2,1,90,1,2,6,1,5,1,4,2,1,1,1,1,3,1,235,1,3,1,28,2,11,1,43,2,1,1,1,
    2,10,1,1,1,13,3,157,1,2,6,1,51,1,3,1,5,4,1,1,1,85,1,4,41,2,2,1,1,1,1,18,1,
    9,2,12,1,1,2,1,10,2,1,2,1,1,2,19,31,1,4,2,1,38,2,1,23,6,1,8,2,1,59,42,1,3,
    3,3,2,1,1,3,1,2,2,4,3,1,7,1,1,2,6,5,1,1,1,1,1,1,2,3,2,3,2,4,1,2,2,
    1,10,2,2,3,14,4,4,1,2,1,3,1,1,1,6,5,7,2,2,2,2,2,4,6,1,6,1,1,10,1,75,4,
    1,1,3,1,1,1,5,8,1,1,12,1,113,3,2,41,4,13,4,1,37,1,67,2,1,2,1,1,1,1,2,3,4,
    3,2,1,17,3,1,1,35,20,8,1,2,1,1,3,1,2,2,4,4,1,1,1,28,1,2,9,6,3,1,83,1,6,
    21,1,1,4,3,1,3,13,1,1,8,2,634,1,1,6,1,1,6,1,47,1,9,1,4,2,1,1,2,6,1,1,1,
    3,1,1,3,1,1,4,1,2,1,2,6,1,10,2,1,26,3,1,3,2,12,1,1,1,8,1,2,5,1,14,1,1,
    1,1,1,1,4,1,6,4,1,127,1,4,3,8,1,1,1,5,1,1,1,1,1,12,4,1,2,3,1,2,2,1,1,
    1,8,2,335,1,1,1,2,2,4,2,2,3,2,2,1,2,1,1,1,3,10,1,28,73,1,2,1,1,42,10,1,1,
    9,1,11,1,2,2,6,1,3,35,3,2,3,2,2,94,30,4,6,1,2,1,2,5,3,3,1,12,1,1,1,1,1,
    12,2,1,1,1,1,23,1,2,1,53,2,7,2,9,3,2,5,13,1,3,2,9,2,1,2,1,1,1,3,12,1,2,
    1,2,5,1,4,1,2,1,10,26,1,2,3,1,3,2,2,1,2,4,2,1,54,1,1029,1,4,5,2,3,1,2,4,
    1,4,5,4,5,1,1,3,1,19,1,5,1,4,7,5,4,6,1,1,2,37,1,2,76,5,3,1,3,5,3,314,2,
    1,4,1,1,1,2,4,3,4,1,4,3,6,1,14,12,1,1,1,1,3,1,1,2,1,7,13,3,1,1,2,8,1,
    1,2,2,1,1,5,1,4,22,3,6,2,2,1,1,1,158,1,2,3,18,10,5,4,1,2,3,7,1,2,4,1,12,
    2,10,1,1,6,1,2,3,1,23,1,2,9,2,3,1,2,4,5,7,2,1,3,2,5,203,1,43,2,1,1,1,1,
    6,1,67,36,1,7,4,58,5,3,1,4,1,2,4]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathA_path : check (10^500) pathA 2767649 6475368 3109080 (-2141536) (-1542896) 1 1 = true := by decide +kernel

def pathB : List ℕ := [
    1,1,1,1,818,2,2,7,1,1,1,1,1,3,3,2,7,6,1,1,2,5,1,40653,1,8,1,33,1,2,328,3,1,
    11,1,1,1,6,9,1,1,5,11,9,1,22,1,8,4,2,1,3,2,2,2,1,1,2,2,7,5,1,1,3,2,7,
    24,10,3,22,5,1,1,1,1,1,1,1,1,2,6,1,40,1,1,3,6,1,1,1,2,1,5,1,3,1,1,6,1,
    1,1,3,1,2,1,1,1,1,11,1,7,11,4,2,2,1,3,3,5,1,4,1,1,1,122,1,1,2,3,17,6,1,
    1,1,9,6,27,1,1,1,4,3,1,1,2,1,2,1,2,1,1,3,6,1,132,23,1,3,1,1,9,1,1,36,2,
    2,17,1,3,2,1,10,1,4,5,1,2,5,7,2,2,4,3,1,1,16,4,2,2,4,15,1,4,23,1,2,4,14,
    1,1,6,1,1,1,2,3,1,4,23,1,5,7,1,1,1,13,5,16,1,1,1,1,2,2,1,5,4,1,1,1,1,
    1,5,3,5,6,1,14,11,1,2,1,3,3,1,52,1,2,17,2,2,1,1127,1,8,1,26,9,1,1,1,1,1,7,
    1,1,4,1,4,2,2,1,15,4,1,1,10,9,2,1,112,1,27,1,3,1,1,5,21,2,15,1,6,47,1,4,1,
    2,33,5,10,1,2,2,3,1,16,1,1,1,3,2,1,1,1,1,1,2,19,1,3,2,2,3,6,3,1,35,4,2,
    1,1,1,1,6,1,4,13,3,6,12,2,1,2,113,1,151,1,4,1,1,1,2,1,2,2,3,4,5,1,10,2,2,
    6,1,1,2,7,9,1,6,2,1,1,1,1,1,1,10,6,4,1,1,9,1,4,2,1,1,7,4,1,12,1,1,3,
    1,2,1,3,8,1,1,1,17,2,1,1,12,2,9,1,5,1,4,7,10,1,1,1,1,1,2,1,2,2,1,1,3,
    4,1,1,4,1,24,1,11,1,3,2,1,27,2,3,2,1,3,2,1,1,6,1,6,1,1,60,1,2,1,5,84,14,
    6,5,2,1,20,2,2,4,10,1,5,1,1,88,3,2,4,1,5,5,2,1,26,4,1,1,2,77,5,39,1,1,2,
    16,1,8,1,2,11,2,2,1,1,7,1,1,1,3,1,1,2,56,1,5,10,3,13,1,8,1,10,2,2,2,1,1,
    6,2,5,1,6,13,10,23,1,1,2,1,1,17,3,1,1,4,6,1,1,1,822,7,1,1,7,1,1,1,44,1,2,
    1,1,2,5,3,9,1,1,6,1,57,1,2,2,1,1,2,12,3,6,2,1,4,15,3,3,13,8,2,4,1,1,2,
    1,1,1,22,1,7,4,17,2,2,1,1,1,27,1,1,3,1,1,1,5,1,2,10,1,5,2,14,1,1,2,44,1,
    4,3,1,1,1,8,1,9,1,1,7,1,2,3,4,3,1,1,3,1,1,1,7,1,5,2,2,1,4,18,7,1,13,
    2,1,13,4,6,6,1,11,3,2,35,8,3,3,1,5,3,15,2,1,2,3,2,11,1,2,1,3,2,1,3,2,6,
    1,3,4,1,14,2,1,15,23,1,10,1,9,2,3,5,2,194,1,2,1,17,1,1,2,1,1,1,2,1,1,8,2,
    4,25,1,2,1,1,1,1,3,4,2,1,81,1,19,4,1,1,1,36,1,3,2,61,1,3,1,26,1,1,1,1,5,
    1,4,2,1,1,20,1,2,5,1,1,19,2,1,1,2,4,6,4,1,2,1,7,3,1,3,1,5,1,1,1,1,16,
    5,8,3,6,5,1,22,3,2,3,6,1,1,7,3,8,5,1,1,7,2,1,2,1,17,3,23,1,10,40,1,1,2,
    12,15,10,1,1,1,14,3,1,10,2,1,5,1,1,2,1,3,3,4,1,37,3,4,32,9,1,1,1,9,1,10,2,
    2,1,1,67,9,4,11,3,3,1,5,1,7,1,1,1,1,5,1,3,1,1,2,5,1,1,3,7,2,1,3,3,1,
    1,3,1,2,1,4,7,1,16,1,1,2,2,5,1,1,1,1,2,1,2,1,4,1,2,1,59,11,4,1,5,4,2,
    1,1,5,3,1,1,1,3,3,2,1,11,1,1,10,1,1,6,1,1,6,1,9,1,5,1,2,1,4,2,26,3,11,
    3,1,6,1,1,1,6,2,1,1,100,5,1,5,2,7,1,3,1,2,2,14,2,11]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathB_path : check (10^500) pathB (-785920) (-1048576) 1572864 3143680 1308161 1 1 = true := by decide +kernel

def pathC : List ℕ := [
    0,6,1,8,2,1,46,2,1,1,1,3,5,1,25,1,2,1,2,2,2,8,4,1,14,47,1,1,3,1,2,2,1,
    1,1,1,1,5,2,7,1,3,3,4,1,10,3,3,1,1,4,1,1,6,1,3,6,1,1,6,2,1,3,1,40,3,
    2,1,1,1,1,21,16,1,3,3,1,17,4,5,10,4,9,1,4,3,1,3,3,1,29,4,1,2,4,37,10,1,1,
    3,4,1,2,3,1,21,2,1,1,3,3,3,3,4,9,12,2,1,1,1,1,1,2,1,9,1,1,2,1,1,6,4,
    7,7,1,2,9,2,1,1,3,17,1,5,4,1,1,1,1,4,2,2,1,1,5,14,3,4,5,2,1,3,7,18,2,
    3,1,3,1,1,10,1,6,3,59,3,1,1,1,3,1,1,5,16,10,1,1,2,2,1,1,1,1,1,2,1,2,18,
    3,2,1,1,2,3,11,3,3,22,2,2,2,1,7,1,1,1,2,2,1,6,13,4,1,2,3,54,1,2,1,2,1,
    1,1,7,33,4,1,4,1,8,1,6,3,17,1,6,1,1,1,1,1,9,1,2,1,1,1,4,1,3,3,4,2,8,
    2,1,9,1,1,2,1,2,2,3,1,1,481,13,6,3,1,4,1,2,1,18,1,87,1,1,1,1,1,3,3,1,7,
    2,31,134,1,1,1,5,2,6,44,52,1,3,20,76,7,1,1,1,1,1,1,57,3,9,1,32,1,1,1,1,48,7,
    2,2,3,1,1,4,7,1,9,1,2,1,43,21,13,3,1,4,81,14,1,1,207,10,2,3,69,1,1,3,1,1,1,
    21,2,1,5,1,68,6,1,21,2,1,2,2,1,2,3,5,2,1,1,2,1,2,2,1,5,13,4,1,84,1,9,1,
    4,8,5,1,3,1,1,24,1,1,1,1,3,283,6,10,2,570,3,3,7,5,2,1,1,2,105,5,1,1,7,1,1,
    1,6,2,31,7,2,1,1,5,1,18,1,2,1,2,3,1,14,1,1,1,3,2,1,2,2,1,1,5,2,23,3,5,
    1,9,1,2,1,1,4,2,1,1,3,9,1,11,1,5,1,4,42,1,1,1,20,1,2,1,596,4,1,16,4,29,1,
    4,1,1,1,3,2,17,1,3,1,3,1,7,6,1,22,1,2,3,1,50,1,2,1,7,2,3,1,7,2,20,1,1,
    2,2,1,3,1,3,1,3,5,3,1,52,2,1,4,1,3,1,1,2,4,20,11,4,1,27,2,1,5,5,1,2,5,
    2,6,1,6,2,1,1,3,2,2,2,1,3,8,5,1,4,3,1,4,1,42,1,68,1,1,28,4,1,22,3,1,25,
    1,6,3,1,2,1,1,4,1,4,12,1,2,1,2,2,4,1,1,6,3,12,69,1,1,1,1,6,6,1,4,3,1,
    1,1,39,6,1,61,1,1,9,1,4,1,3,1,1,1,11,42,1,2,1,3,5,19,2,1,1,1,5,4,5,2,1,
    1,2,1,2,1,1,1,6,2,25,1,7,2,1,2,30,2,1,17,15,1,1,3,8,2,38,8,1,3,18,2,1,6,
    2,1,1,1,7,2,1,113,26,1,1,1,1,1,1,14,1,2,20,1,1,7,7,1,4,4,1,3,3,9,1,8,1,
    17,4,1,8,5,1,1,1,1,3,1,1,3,2,2,1,2,1,2,3,6,1,4,1,2,1,3,1,1,8,1,1,1,
    1,4,59,1,10,1,3,1,1,5,15,2,1,2,1,48,1,1,1,14,2,1,14,1,26,2,5,1,2,1,2,1,1,
    2,11,3,1,1,1,3,1,1,32,8,13,1,2,4,2,1,1,14,1,16,5,1,10,1,17,1,1,2,1,1,13,3,
    1,3,4,2,1,1,13,7,2,2,2,1,15,1,2,2,1,1,1,1,1,2,14,1,6,1,1,9,3,1,182,2,1,
    1,1,1,1,19,4,2,1,74,4,5,1,1,3,8,2,12,1,1,7,221,3,4,6,2,3,13,2,70,1,1216,1,1,
    90,6,2,1,1,16,2,3,69,1,1,110,38,1,35,33,12,1,28,1,1,5,9,2,1,1,1,1,1,1,1,9,1,
    1,2,1,7,1,3,3,2,1,20,2,1,1,5,2,1,8,2,3,3,1,3,7,1,18,3,5,1]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathC_path : check (10^500) pathC 3413264 9978528 9191640 2096744 (-529631) 1 1 = true := by decide +kernel

def pathD : List ℕ := [
    7,194,1,7,9,12,1,2,3,2,1,1,1,2,3,1,1,2,3,19,1,1,3,3,3,1,288,1,67,3,1,14,2,
    3,4,11,1,22,3,1,1,3,2,11,70,1,1,1,12,3,11,3,1,5,21,1,6,1,21,1,1,3,2,2,4,7,
    1,2,1,2,1,3,2,7,1,2,1,4,14,2,3,1,3,7,1,2,2,2,2,3,1,7,1,2,8,5,1,11,30,
    1,10,9,1,36,7,1,1,1,3,1,31,16,12,8,93,2,3,1,213,1,3,1,1,3,1,1,1,1,1,1,1,3,
    3,2,3,1,110,3,2,1,1,3,3,1,8,12,1,2,1,3,1,5,4,1,30,3,1,12,1,1,34,1,25,1,496,
    3,1,76,2,2,3,1,4,3,1,8,3,7,1,5,5,1,1,2,14,1,2,2,9,1,16,1,1,7,4,4,9,1,
    3,3,3,1,1,1,7,16,1,11,1,1,1,2,2,173,1,1,2,2,3,2,1,1,462,2,8,1,5,1,1,9,2,
    5,4,3,1,1,4,2,1,23,2,4,11,3,2,1,4,2,2,4,9,2,5,11,4,1,3,3,1,2,7,27,3,1,
    1,9,1,5,2,1,6,12,4,17,1,9,7,2,2,2,1,5,3,4,2,5,1,5,9,1,1,1,2,2,5,4,19,
    1,1,1,1,112,2,2,1,1,4,2,1,2,6,1,5,5,6,2,10,1,1,6,5,2,2,1,1,3,1,1,2,1,
    1,1,2,1,8,8,12,1,2,1,1,1,1,2,3,2,1,7,14,1,2,1,1,2,1,14,1,2,4,4,2,1,2,
    1,1,2,3,20,3,2,2,499,3,4,7,1,2,2,2,21,10,1085,1,1,1,27,1,1,2,1,1,3,1,3,1,5,
    13,3,1,1,3,1,4,5,1,1,3,1,2,3,2,1,2,3,10,1,1,2,9,1,2,2,2,2,1,1,1,7,1,
    6,1,5,1,16,1,6,1,1,1,24,5,5,40,1,3,2,1,6,1,2,1,7,1,1,1,1,3,1,12,1,1,1,
    1,1,7,1,2,1,14,1,3,1,5,1,1,1,8,33,1,22,1,10,1,1,3,1,1,2,1,3,5,3,1,3,15,
    11,1,78,1,3,1,5,1,6,3,1,1,3,4,1,1,1,1,4,1,10,1,2,4,1,6,1,1,4,1,2,7,1,
    4,2,1,1,5,11,2,6,3,3,2,1,2,3,31,1,1,9,1,1,6,5,1,3,1,5,1,1,1,3,14,3,2,
    4,6,1,2,1,8,1,3,1,1,1,2,1,1,3,2,1,1,14,1,12,2,10,1,39,3,18,434,4,8,11,10,1,
    1,1,2,2,2,1,1,9,1,3,2,55,6,1,3,2,1,1,1,2,1,3,3,1,1,1,16,9,14,8,2,4,1,
    5,1,9,1,2,1,1,3,2,4,1,1,10,1,3,3,1,3,10,1,1,3,1,3,1,4,2,4,2,1,5,3,45,
    2,8,1,1,4,29,3,6,1,4,1,1,1,2,34,3,1,6,1,4,1,39,2,2,13,6,1,2,1,1,2,37,29,
    8,2,4,1,4,1,1,1,1,1,1,9,2,1,2,3,2,3,12,13,3,1,2,1,3,1,15,1,1,1,2,4,5,
    2,2,6,1,2,3,1,3,1,4,8,8,5,11,1,9,2,1,7,1,2,1,1,1,16,1,1,4,2,3,1,9,34,
    1,1,1,5,6,174,1,1,4,2,9,2,109,3,1,1,1,2,5,1,2,3,8,29,1,1,1,6,1,5,1,7,1,
    1,1,44,1,4,4,3,1,1,1,23,4,2,16,3,1,12,5,6,15,20,6,1,8,1,3,2,1,17,1,1,1,61,
    5,2,1,1,2,4,6,1,3,15,2,5,18,5,3,2,10,15,10,2,1,4,1,3,2,2,1,2,2,1,1,1,3,
    40,1,3,1,3,1,1,1,2,1,1,1,1,2,4,1,5,25,1,1,1,2,2,2,15,1,8,7,111,1,19,4,2,
    4,3,1,2,13,2,1,2,3,76,1,13,1,1,50,21,1,3,3,12,1,3,2,13,2,4,6,1,34,2,1,1,1,
    1,4,8,1,1,2,8,2,4,1,4,1,2,3,1,2,2,1,181,1,20,38,1,5,1,8,6,1,1,1,1,2,2,
    5,2,1,1,155]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathD_path : check (10^500) pathD (-8576047615) 34341914624 154532327424 171734732800 60120367616 1 1 = true := by decide +kernel

def F (u v : ℤ) := form 1 (-4092) (-9210) 2088964 1308161 u v

def band (i : ℤ) : Bool :=
  let a := F i 1
  let b := 4*i^3-12276*i^2-18420*i+2088964
  let c := 6*i^2-12276*i-9210
  let d := 4*i-4092
  clear a (4*a+b) (6*a+3*b+c) (4*a+3*b+2*c+d) (F (i+1) 1)

set_option maxHeartbeats 1200000 in
lemma band_sound (i x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : band i=true) :
    2*(x+y)^4 ≤ |F (i*(x+y)+y) (x+y)| := by
  let a := F i 1
  let b := 4*i^3-12276*i^2-18420*i+2088964
  let c := 6*i^2-12276*i-9210
  let d := 4*i-4092
  have he : F (i*(x+y)+y) (x+y)=
      form a (4*a+b) (6*a+3*b+c) (4*a+3*b+2*c+d) (F (i+1) 1) x y := by
    unfold a b c d F form
    ring
  rw [he]
  exact clear_sound h hx hy

set_option maxRecDepth 6000 in
set_option maxHeartbeats 28000000 in
lemma bands : ∀ j : Fin 16, ∀ k : Fin 260, let i := 260*(j.val:ℤ)+k.val-60
    i = -24 ∨ i = -1 ∨ i = 21 ∨ i = 4094 ∨ band i=true := by decide +kernel

lemma between (u v : ℤ) (hv : 0 < v) (he : F u v=1) :
    -60*v ≤ u ∧ u < 4100*v := by
  have hv4 := one_le_pow₀ (show 1 ≤ v by omega) (n:=4)
  constructor
  · by_contra! h
    let x := -60*v-u
    have hx : 0 < x := by unfold x;omega
    have hi : F u v = x^4+4332*x^3*v+748950*x^2*v^2+41863436*x*v^3+739646321*v^4 := by
      unfold x F form;ring
    rw [hi] at he
    have hp : 0 ≤ x^4+4332*x^3*v+748950*x^2*v^2+41863436*x*v^3 := by positivity
    linarith only [hv4,he,hp]
  by_contra! h
  let x := u-4100*v
  have hx : 0 ≤ x := by unfold x;omega
  have hi : F u v = x^4+12308*x^3*v+50519190*x^2*v^2+69251006964*x*v^3+405113960561*v^4 := by
    unfold x F form;ring
  rw [hi] at he
  have hp : 0 ≤ x^4+12308*x^3*v+50519190*x^2*v^2+69251006964*x*v^3 := by positivity
  linarith only [hv4,he,hp]

lemma chart (u v : ℤ) (hv : 0 < v) (he : F u v=1) :
    ∃ i x y : ℤ, 0 < x ∧ 0 ≤ y ∧ v=x+y ∧ u=i*(x+y)+y ∧
      (i= -24 ∨ i= -1 ∨ i=21 ∨ i=4094) := by
  let i := u/v
  let y := u%v
  let x := v-y
  have hy : 0 ≤ y := Int.emod_nonneg _ hv.ne'
  have hx : 0 < x := sub_pos.mpr (Int.emod_lt_of_pos _ hv)
  have hv' : v=x+y := by unfold x;ring
  have hu : u=i*v+y := by
    unfold i y
    rw [mul_comm,add_comm,Int.emod_add_mul_ediv]
  have h := between u v hv he
  have h1 : -60 ≤ i := by
    by_contra! ht
    have hmul := mul_le_mul_of_nonneg_right (show i ≤ -61 by omega) hv.le
    omega
  have h2 : i < 4100 := by
    by_contra! ht
    have hmul := mul_le_mul_of_nonneg_right ht hv.le
    omega
  have h3 := bands ⟨((i+60)/260).toNat,by omega⟩ ⟨((i+60)%260).toNat,by omega⟩
  dsimp only at h3
  rw [show 260*((((i+60)/260).toNat:ℕ):ℤ)+((((i+60)%260).toNat:ℕ):ℤ)-60=i by omega] at h3
  refine ⟨i,x,y,hx,hy,hv',by rwa [← hv'],?_⟩
  rcases h3 with h3|h3|h3|h3|h3
  · exact .inl h3
  · exact .inr (.inl h3)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr h3))
  have hh := band_sound i x y hx.le hy h3
  rw [← hv',← hu,he,abs_one] at hh
  have := one_le_pow₀ (show 1 ≤ v by omega) (n:=4)
  omega

open QuarticCones (start)

theorem positive_denominator (u v : ℤ) (hv : 0 < v) (he : F u v=1) :
    10^500 < v := by
  obtain ⟨i,x,y,hx,hy,hv',hu,hi⟩ := chart u v hv he
  rw [hv']
  rw [hv',hu] at he
  rcases hi with rfl|rfl|rfl|rfl
  · apply start pathA_path (by decide) hx hy
    refine Eq.trans ?_ he
    unfold F form
    ring
  · apply start pathB_path (by decide) hx hy
    refine Eq.trans ?_ he
    unfold F form
    ring
  · apply start pathC_path (by decide) hx hy
    refine Eq.trans ?_ he
    unfold F form
    ring
  apply start pathD_path (by decide) hx hy
  refine Eq.trans ?_ he
  unfold F form
  ring

theorem denominator (u v : ℤ)
    (he : u^4-4092*u^3*v-9210*u^2*v^2+2088964*u*v^3+1308161*v^4=1)
    (hb : |v| ≤ 10^500) : v=0 := by
  rcases lt_trichotomy 0 v with hv|hv|hv
  · rw [abs_of_pos hv] at hb
    exact (hb.not_gt (positive_denominator u v hv (by unfold F form;linear_combination he))).elim
  · exact hv.symm
  rw [abs_of_neg hv] at hb
  exact (hb.not_gt (positive_denominator (-u) (-v) (by omega)
    (by unfold F form;linear_combination he))).elim

end WideCones

namespace D2047

theorem form_solution (u v : ℤ) (h : u^4-4092*u^3*v-9210*u^2*v^2+2088964*u*v^3+1308161*v^4=1) :
    (u=1 ∨ u= -1) ∧ v=0 := by
  have hv : v=0 := by
    rcases le_or_gt |v| (10^500) with hs|hl
    · exact WideCones.denominator u v h hs
    exact (Wide.no_point u v hl h).elim
  subst v
  simp at h
  have hh : (u^2)^2=1 := by rw [← pow_mul];exact h
  have hu : u^2=1 := by nlinarith [sq_nonneg u]
  exact ⟨sq_eq_one_iff.mp hu,rfl⟩

theorem complete (x y : ℕ) : 2047*y^2+1=2048*x^4 ↔ x=1 ∧ y=1 := by
  constructor
  · intro h
    by_cases hx : 1 < x
    · obtain ⟨u,v,hu,he⟩ := quartic_form hx h
      obtain ⟨hu',rfl⟩ := form_solution u v hu
      rcases hu' with rfl|rfl <;> norm_num at he <;> omega
    have hle : x ≤ 1 := by omega
    interval_cases x
    · norm_num at h
    norm_num at h
    exact ⟨rfl,by nlinarith⟩
  rintro ⟨rfl,rfl⟩
  decide

theorem signed (x y : ℤ) :
    2047*y^2+1=2048*x^4 ↔ (x=1 ∨ x= -1) ∧ (y=1 ∨ y= -1) := by
  constructor
  · intro h
    have hc : 2047*y.natAbs^2+1=2048*x.natAbs^4 := by
      zify
      rw [sq_abs,show |x|^4=x^4 by rw [show 4=2*2 by decide,pow_mul,sq_abs,← pow_mul]]
      exact h
    have hh := (complete _ _).mp hc
    omega
  rintro ⟨rfl|rfl,rfl|rfl⟩ <;> norm_num

end D2047

end TwoLogs
end

theorem omaChildProof0 : OMA.R_arxiv_1801_04770_R2_H1_R2_H3_R1.H1 := by
  intro a x y u v ha hx _ he _
  rcases ha with rfl|rfl
  · have hh := ((TwoLogs.D127.signed x u).mp (by linarith only [he])).1
    omega
  have hh := ((TwoLogs.D2047.signed x u).mp (by linarith only [he])).1
  omega

end OmaArxiv180104770Part0

end

section
namespace OmaArxiv180104770Part1

/-!
# The quintic trace form at discriminant −511

The proof has three parts.
* An explicit lower bound for four logarithms in a ring of real tuples.
  Project the frequencies perpendicular to the coefficient vector.
  Pigeonholing kills the moments on a short initial grid. Hermite
  interpolation doubles the grid with a controlled loss of derivative
  indices. A Vandermonde matrix gives the final contradiction.
* A calculation in the quintic field. Four units are verified by
  polynomial identities. An integral trace and simultaneous approximation
  give a bounded unit relation. The derivative-free chord identity uses
  a pair of neighboring roots to absorb the extra constant. Three
  simultaneous forms and integer rows modulo two close the remaining
  range of coefficients by descent.
* Polynomial transformations rule out every nonzero denominator of
  absolute value at most 10^640. The check covers either sign.

The main entry points are TwoLogs.Many.four_logs, TwoLogs.Fifth.separated,
TwoLogs.Fifth.roots_exist, TwoLogs.Fifth.large, TwoLogs.QuinticCones.denominator
and TwoLogs.Fifth.complete. No output of an equation solver is assumed.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382749 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388075
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388289
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388628
-- Source: https://doi.org/10.1016/0022-314X(89)90014-0 (Tzanakis and de Weger, unit method)
-- Source: https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf
-- Source: https://github.com/jcobosmeta/lean-matveev-theorem (Baker method, background)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/mo-151684.lean (qualitative Baker method, background)
-- PARI/GP helped find the units and integer rows. The Lean proof checks
-- every identity and bound from the supplied integer data.


/-!
# Weighted Rolle operators for an auxiliary exponential polynomial

A jet is a sequence of functions. The differential operators below are
linear even on arbitrary sequences. The analytic premise enters only
when Rolle's theorem is applied to an actual tower of derivatives.
-/
noncomputable section
namespace TwoLogs
open Set Real

abbrev Jet := ℕ → ℝ → ℝ

def Smooth (f : Jet) : Prop := ∀ i x, HasDerivAt (f i) (f (i+1) x) x

def op (a : ℝ) : Jet →ₗ[ℝ] Jet where
  toFun f i x := f (i+1) x - a*f i x
  map_add' f g := by ext i x;simp;ring
  map_smul' c f := by ext i x;simp;ring

lemma op_apply (a : ℝ) (f : Jet) (i : ℕ) (x : ℝ) :
    op a f i x=f (i+1) x-a*f i x := rfl

def chain : List ℝ → Jet →ₗ[ℝ] Jet
  | [] => LinearMap.id
  | a::l => (op a).comp (chain l)

lemma chain_nil (f : Jet) : chain [] f=f := rfl

lemma chain_cons (a : ℝ) (l : List ℝ) (f : Jet) :
    chain (a::l) f=op a (chain l f) := rfl

lemma chain_add (l m : List ℝ) (f : Jet) :
    chain (l++m) f=chain l (chain m f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,chain_cons,ih,chain_cons]

lemma op_comm (a b : ℝ) (f : Jet) : op a (op b f)=op b (op a f) := by
  ext i x
  simp only [op_apply]
  ring

lemma op_chain (a : ℝ) (l : List ℝ) (f : Jet) :
    op a (chain l f)=chain l (op a f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [chain_cons,op_comm,ih,chain_cons]

lemma chain_perm {l m : List ℝ} (h : l.Perm m) (f : Jet) :
    chain l f=chain m f := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [chain_cons,chain_cons,ih]
  | swap a b l => rw [chain_cons,chain_cons,chain_cons,chain_cons,op_comm]
  | trans h₁ h₂ h₃ h₄ => exact h₃.trans h₄

lemma smooth_zero : Smooth 0 := fun _ _ => hasDerivAt_const _ 0

lemma Smooth.add {f g : Jet} (hf : Smooth f) (hg : Smooth g) : Smooth (f+g) :=
  fun i x => (hf i x).add (hg i x)

lemma Smooth.sub {f g : Jet} (hf : Smooth f) (hg : Smooth g) : Smooth (f-g) :=
  fun i x => (hf i x).sub (hg i x)

lemma Smooth.smul {f : Jet} (hf : Smooth f) (a : ℝ) : Smooth (a • f) :=
  fun i x => (hf i x).const_mul a

lemma smooth_sum {ι : Type} (s : Finset ι) (f : ι → Jet) (hf : ∀ i ∈ s, Smooth (f i)) :
    Smooth (∑ i ∈ s, f i) := by
  intro n x
  simp only [Finset.sum_apply]
  exact HasDerivAt.sum (fun i hi => hf i hi n x)

lemma Smooth.op {f : Jet} (hf : Smooth f) (a : ℝ) : Smooth (TwoLogs.op a f) :=
  fun i x => (hf (i+1) x).sub ((hf i x).const_mul a)

lemma Smooth.chain {f : Jet} (hf : Smooth f) (l : List ℝ) : Smooth (TwoLogs.chain l f) := by
  induction l with
  | nil => exact hf
  | cons a l ih => rw [chain_cons];exact ih.op a

def Zeros (m : ℕ) (f : Jet) : Prop :=
  ∃ u : Fin m → ℝ, StrictMono u ∧ ∀ i, u i ∈ Icc (0:ℝ) 1 ∧ f 0 (u i)=0

lemma zeros_finset {f : Jet} {s : Finset ℝ} {m : ℕ} (hs : s.card=m)
    (h : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1 ∧ f 0 x=0) : Zeros m f :=
  ⟨s.orderEmbOfFin hs,(s.orderEmbOfFin hs).strictMono,
    fun i => h _ (s.orderEmbOfFin_mem hs i)⟩

lemma rolle {f : Jet} (hf : Smooth f) (a : ℝ) {u v : ℝ} (huv : u < v)
    (hu : f 0 u=0) (hv : f 0 v=0) :
    ∃ c ∈ Ioo u v, op a f 0 c=0 := by
  let g : ℝ → ℝ := fun t => f 0 t*exp (-a*t)
  have h (t : ℝ) : HasDerivAt g (op a f 0 t*exp (-a*t)) t := by
    have he := (hf 0 t).mul (((hasDerivAt_id' t).const_mul (-a)).exp)
    rw [op_apply,show (f (0+1) t-a*f 0 t)*exp (-a*t) =
        f (0+1) t * exp (-a*t) + f 0 t * (exp (-a*t) * (-a*1)) by ring]
    exact he
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_zero (f:=g) (f':=fun t => op a f 0 t*exp (-a*t))
    huv (fun t _ => (h t).continuousAt.continuousWithinAt)
    (by simp [g,hu,hv]) (fun t _ => h t)
  exact ⟨c,hc,(mul_eq_zero.mp he).resolve_right (Real.exp_ne_zero _)⟩

lemma Zeros.step {f : Jet} {m : ℕ} (hz : Zeros (m+1) f) (hf : Smooth f) (a : ℝ) :
    Zeros m (op a f) := by
  obtain ⟨u,hs,hu⟩ := hz
  have hh (i : Fin m) := rolle hf a (hs (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
    (hu i.castSucc).2 (hu i.succ).2
  choose v hv h using hh
  refine ⟨v,?_,?_⟩
  · intro i j hij
    have hle : i.succ ≤ j.castSucc := hij
    exact (hv i).2.trans_le ((hs.monotone hle).trans (hv j).1.le)
  intro i
  exact ⟨⟨(hu i.castSucc).1.1.trans (hv i).1.le,(hv i).2.le.trans (hu i.succ).1.2⟩,h i⟩

lemma Zeros.chain {f : Jet} (hf : Smooth f) (l : List ℝ) (m : ℕ)
    (hz : Zeros (m+l.length) f) : Zeros m (TwoLogs.chain l f) := by
  induction l generalizing m with
  | nil => exact hz
  | cons a l ih =>
    rw [chain_cons]
    apply Zeros.step _ (hf.chain l)
    exact ih (m+1) (by rwa [show m+1+l.length=m+(a::l).length by simp;omega])

lemma chain_zero {f : Jet} (hf : Smooth f) (l : List ℝ) (hz : Zeros (l.length+1) f) :
    ∃ x ∈ Icc (0:ℝ) 1, chain l f 0 x=0 := by
  obtain ⟨u,_,hu⟩ := Zeros.chain hf l 1 (by rwa [Nat.add_comm])
  exact ⟨u 0,(hu 0).1,(hu 0).2⟩

lemma chain_bound {B H : ℝ} (hb : 0 ≤ B) (l : List ℝ) (f : Jet)
    (i : ℕ) (x : ℝ) (hl : ∀ a ∈ l, |a| ≤ B)
    (hf : ∀ k, i ≤ k → k ≤ i+l.length → |f k x| ≤ H) :
    |chain l f i x| ≤ (1+B)^l.length * H := by
  induction l generalizing i with
  | nil => simpa [chain_nil] using hf i le_rfl (by simp)
  | cons a l ih =>
    have h₀ := hl a (List.mem_cons_self ..)
    have h₁ (b : ℝ) (h : b ∈ l) := hl b (List.mem_cons_of_mem a h)
    simp only [List.length_cons] at hf ⊢
    have ht := ih i h₁ (fun k h h' => hf k h (by omega))
    have hs := ih (i+1) h₁ (fun k h h' => hf k (by omega) (by omega))
    rw [chain_cons,op_apply,pow_succ]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add hs (mul_le_mul h₀ ht (abs_nonneg _) hb)).trans_eq (by ring)

/-! ## Polynomial times exponential -/

def sequence (a : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0,k,x => x^k * exp (a*x)
  | i+1,0,x => a * sequence a i 0 x
  | i+1,k+1,x => ((k:ℝ)+1)*sequence a i k x + a*sequence a i (k+1) x

def atom (a : ℝ) (k : ℕ) : Jet := fun i x => sequence a i k x

lemma atom_zero (a : ℝ) (k : ℕ) (x : ℝ) : atom a k 0 x=x^k*exp (a*x) := by
  simp only [atom,sequence]

lemma atom_low (a : ℝ) (i : ℕ) (x : ℝ) : atom a 0 (i+1) x=a*atom a 0 i x := by
  simp only [atom,sequence]

lemma atom_step (a : ℝ) (k i : ℕ) (x : ℝ) :
    atom a (k+1) (i+1) x = ((k:ℝ)+1)*atom a k i x+a*atom a (k+1) i x := by
  simp only [atom,sequence]

lemma smooth_atom (a : ℝ) (k : ℕ) : Smooth (atom a k) := by
  intro i x
  induction i generalizing k with
  | zero =>
    have he := ((hasDerivAt_id' x).const_mul a).exp
    cases k with
    | zero =>
      rw [atom_low]
      simp only [show atom a 0 0=(fun z : ℝ => exp (a*z)) by ext;simp [atom_zero]]
      convert! he using 1;ring
    | succ k =>
      rw [atom_step,atom_zero,atom_zero]
      rw [show atom a (k+1) 0=(fun z : ℝ => z^(k+1)*exp (a*z)) from funext (atom_zero a (k+1))]
      convert! (hasDerivAt_pow (k+1) x).mul he using 1
      push_cast
      ring
  | succ i ih =>
    cases k with
    | zero =>
      rw [atom_low,show atom a 0 (i+1)=(fun y => a*atom a 0 i y) from funext (atom_low a i)]
      exact (ih 0).const_mul a
    | succ k =>
      rw [atom_step]
      rw [show atom a (k+1) (i+1)=(fun y => ((k:ℝ)+1)*atom a k i y+
        a*atom a (k+1) i y) from funext (atom_step a k i)]
      exact ((ih k).const_mul _).add ((ih (k+1)).const_mul _)

lemma op_low (a b : ℝ) : op b (atom a 0)=(a-b) • atom a 0 := by
  ext i x
  simp only [op_apply,atom_low,Pi.smul_apply,smul_eq_mul]
  ring

lemma op_step (a : ℝ) (k : ℕ) : op a (atom a (k+1))=((k:ℝ)+1) • atom a k := by
  ext i x
  simp only [op_apply,atom_step,Pi.smul_apply,smul_eq_mul]
  ring

lemma top_atom (a : ℝ) (k : ℕ) :
    chain (List.replicate k a) (atom a k)=(k.factorial:ℝ) • atom a 0 := by
  induction k with
  | zero => simp [chain_nil]
  | succ k ih =>
    rw [List.replicate_succ,chain_cons,op_chain,op_step,map_smul,ih,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_smul]

lemma kill_atom (a : ℝ) (k m : ℕ) (h : k < m) : chain (List.replicate m a) (atom a k)=0 := by
  rw [show m=m-(k+1)+(k+1) by omega,List.replicate_add,chain_add,
    List.replicate_succ,chain_cons,top_atom,map_smul,op_low,sub_self,zero_smul,smul_zero,map_zero]

lemma eigen (l : List ℝ) (a : ℝ) :
    chain l (atom a 0)=(l.map (fun t => a-t)).prod • atom a 0 := by
  induction l with
  | nil => simp [chain_nil]
  | cons b l ih =>
    rw [chain_cons,ih,map_smul,op_low,List.map_cons,List.prod_cons,smul_smul,mul_comm]

lemma atom_bound (a x : ℝ) (k i : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    |atom a k i x| ≤ ((k:ℝ)+|a|)^i*exp |a| := by
  induction i generalizing k with
  | zero =>
    rw [atom_zero,pow_zero,one_mul,abs_mul,abs_pow,abs_of_nonneg hx.1,abs_of_pos (exp_pos _)]
    have hh : a*x ≤ |a| := (mul_le_mul_of_nonneg_right (le_abs_self a) hx.1).trans
      (mul_le_of_le_one_right (abs_nonneg _) hx.2)
    exact (mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ hx.1 hx.2)).trans (exp_le_exp.mpr hh)
  | succ i ih =>
    cases k with
    | zero =>
      rw [atom_low,abs_mul,Nat.cast_zero,zero_add,pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa using ih 0) (abs_nonneg _)
    | succ k =>
      rw [atom_step,Nat.cast_succ]
      have hh : |atom a k i x| ≤ ((k:ℝ)+1+|a|)^i*exp |a| := by
        apply (ih k).trans
        gcongr
        linarith
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (k:ℝ)+1)]
      have hh' := ih (k+1)
      rw [Nat.cast_succ] at hh'
      exact (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
        (mul_le_mul_of_nonneg_left hh' (abs_nonneg _))).trans_eq (by ring)


/-! ## Real interpolation with controlled derivatives -/

def raise (a : ℝ) (f : Jet) : Jet := fun n x =>
  (x-a)*f n x+(n:ℝ)*f (n-1) x

lemma Smooth.raise {f : Jet} (hf : Smooth f) (a : ℝ) : Smooth (TwoLogs.raise a f) := by
  intro i x
  have h := (hasDerivAt_id' x).sub_const a
  cases i with
  | zero =>
    convert! (h.mul (hf 0 x)).add ((hf (0-1) x).const_mul (0:ℝ)) using 1
    all_goals (try funext y); simp [TwoLogs.raise] <;> ring
  | succ i =>
    convert! (h.mul (hf (i+1) x)).add ((hf i x).const_mul ((i:ℝ)+1)) using 1
    all_goals (try funext y); simp [TwoLogs.raise] <;> ring

def nodes : List ℝ → Jet
  | [] => atom 0 0
  | a::l => raise a (nodes l)

lemma smooth_nodes (l : List ℝ) : Smooth (nodes l) := by
  induction l with
  | nil => exact smooth_atom 0 0
  | cons a l ih => exact ih.raise a

lemma nodes_eval (l : List ℝ) (x : ℝ) :
    nodes l 0 x=(l.map (fun a => x-a)).prod := by
  induction l with
  | nil => simp [nodes,atom_zero]
  | cons a l ih => simp [nodes,raise,ih]

lemma nodes_list (s : Finset ℝ) (x : ℝ) : nodes s.toList 0 x=∏ a ∈ s, (x-a) := by
  rw [nodes_eval,Finset.prod_map_toList]

lemma nodes_zero (l : List ℝ) (k : ℕ) (x : ℝ) (hk : l.length < k) :
    nodes l k x=0 := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k => simp [nodes,atom_low]
  | cons a l ih =>
    simp only [List.length_cons] at hk
    rw [nodes]
    simp only [raise,ih k (by omega),ih (k-1) (by omega),mul_zero,add_zero]

lemma nodes_top (l : List ℝ) (x : ℝ) :
    nodes l l.length x=(l.length.factorial:ℝ) := by
  induction l with
  | nil => simp [nodes,atom_zero]
  | cons a l ih =>
    simp only [List.length_cons,nodes,raise,Nat.add_sub_cancel,
      nodes_zero l (l.length+1) x (by omega),ih,mul_zero,zero_add,Nat.factorial_succ,Nat.cast_mul]

lemma nodes_bound (l : List ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hl : ∀ a ∈ l, a ∈ Icc (0:ℝ) 1) (M k : ℕ) (hk : k ≤ M) :
    |nodes l k x| ≤ (1+(M:ℝ))^l.length := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [nodes,atom_zero]
    | succ k => simp [nodes,atom_low]
  | cons a l ih =>
    have ha := hl a (List.mem_cons_self ..)
    have hr : |x-a| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,ha.2],by linarith [hx.2,ha.1]⟩
    have ht (b : ℝ) (hb : b ∈ l) := hl b (List.mem_cons_of_mem a hb)
    rw [nodes,List.length_cons,pow_succ',add_mul]
    unfold raise
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    exact add_le_add (mul_le_mul hr (ih ht k hk) (abs_nonneg _) (by norm_num))
      (mul_le_mul (by exact_mod_cast hk) (ih ht (k-1) (by omega)) (abs_nonneg _) (by positivity))

lemma nodes_ne {s : Finset ℝ} {x : ℝ} (hx : x ∉ s) : nodes s.toList 0 x ≠ 0 := by
  rw [nodes_list]
  exact Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (by rintro rfl;exact hx ha)

lemma nodes_mem {s : Finset ℝ} {x : ℝ} (hx : x ∈ s) : nodes s.toList 0 x = 0 := by
  rw [nodes_list]
  exact Finset.prod_eq_zero hx (sub_self x)

lemma lagrange {s : Finset ℝ} {f : Jet} {D E : ℝ}
    (hs : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1)
    (hd : 1 ≤ D) (hsep : ∀ x ∈ s, ∀ y ∈ s, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ s, |f 0 x| ≤ E) (M : ℕ) :
    ∃ P : Jet, Smooth P ∧ (∀ x ∈ s, P 0 x=f 0 x) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ k ≤ M,
        |P k x| ≤ (s.card:ℝ)*(E*D^s.card*(1+(M:ℝ))^s.card) := by
  classical
  let H := fun a : ℝ => nodes (s.erase a).toList
  let c := fun a => f 0 a/H a 0 a
  have hn (a : ℝ) : H a 0 a ≠ 0 := nodes_ne (Finset.notMem_erase a s)
  have hp : 0 ≤ D := by linarith
  have hc (a : ℝ) (ha : a ∈ s) : |c a| ≤ E*D^s.card := by
    have hl : 1 ≤ ∏ b ∈ s.erase a, (D*|a-b|) := Finset.one_le_prod fun b hb =>
      hsep a ha b (Finset.mem_of_mem_erase hb) (Ne.symm (Finset.mem_erase.mp hb).1)
    rw [Finset.prod_mul_distrib,Finset.prod_const,← Finset.abs_prod,← nodes_list] at hl
    have hh : 1 ≤ D^s.card*|H a 0 a| := hl.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hd Finset.card_erase_le) (abs_nonneg _))
    unfold c
    rw [abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (hn a))).mpr
    rw [mul_assoc]
    exact (he a ha).trans (le_mul_of_one_le_right hz hh)
  refine ⟨∑ a ∈ s, c a • H a,smooth_sum _ _ (fun a _ => (smooth_nodes _).smul _),?_,?_⟩
  · intro x hx
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem x hx]
    · exact div_mul_cancel₀ _ (hn x)
    intro a ha hne
    rw [show H a 0 x=0 from nodes_mem (Finset.mem_erase.mpr ⟨Ne.symm hne,hx⟩),mul_zero]
  intro x hx k hk
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a ha
  have hl (b : ℝ) (hb : b ∈ (s.erase a).toList) := hs b
    (Finset.mem_of_mem_erase (Finset.mem_toList.mp hb))
  rw [abs_mul]
  have hh := nodes_bound _ hx hl M k hk
  rw [Finset.length_toList] at hh
  exact mul_le_mul (hc a ha) (hh.trans (pow_le_pow_right₀ (by simp) Finset.card_erase_le))
    (abs_nonneg _) (by positivity)


lemma shift (m i : ℕ) (f : Jet) (x : ℝ) :
    chain (List.replicate m 0) f i x = f (i+m) x := by
  induction m generalizing i with
  | zero => simp [chain_nil]
  | succ m ih =>
    rw [List.replicate_succ,chain_cons,op_apply,zero_mul,sub_zero,ih]
    rw [show i+1+m=i+(m+1) by omega]

lemma ordinary_rolle {f : Jet} (hf : Smooth f) {m : ℕ} (hz : Zeros (m+1) f) :
    ∃ x ∈ Icc (0:ℝ) 1, f m x=0 := by
  obtain ⟨x,hx,h⟩ := chain_zero hf (List.replicate m 0) (by simpa using hz)
  rw [shift,zero_add] at h
  exact ⟨x,hx,h⟩

lemma nodes_unit (s : Finset ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hs : ∀ a ∈ s, a ∈ Icc (0:ℝ) 1) : |nodes s.toList 0 x| ≤ 1 := by
  have hl : ∀ a ∈ s.toList, a ∈ Icc (0:ℝ) 1 := by simpa using hs
  simpa using nodes_bound s.toList hx hl 0 0 le_rfl

/-- Interpolation remainder in absolute value, with no lower bound
on the separation of the additional point z from the original nodes. -/
lemma remainder {s : Finset ℝ} {f : Jet} (hf : Smooth f)
    (hs : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1)
    (hz : ∀ x ∈ s, f 0 x=0) (z : ℝ) (h : z ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Icc (0:ℝ) 1, |f 0 z| * s.card.factorial ≤ |f s.card x| := by
  classical
  by_cases ht : z ∈ s
  · exact ⟨z,h,by simp [hz z ht]⟩
  let c := f 0 z / nodes s.toList 0 z
  have hc : c*nodes s.toList 0 z=f 0 z := div_mul_cancel₀ _ (nodes_ne ht)
  have he : Zeros (s.card+1) (f-c • nodes s.toList) := by
    apply zeros_finset (Finset.card_insert_of_notMem ht)
    intro a ha
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact ⟨h,sub_eq_zero.mpr hc.symm⟩
    exact ⟨hs a ha,by rw [hz a ha,nodes_mem ha];ring⟩
  obtain ⟨x,hx,heq⟩ := ordinary_rolle (hf.sub ((smooth_nodes s.toList).smul c)) he
  have htop := nodes_top s.toList x
  rw [Finset.length_toList] at htop
  change f s.card x-c*nodes s.toList s.card x=0 at heq
  rw [htop] at heq
  refine ⟨x,hx,?_⟩
  rw [sub_eq_zero.mp heq,abs_mul,abs_of_nonneg (Nat.cast_nonneg s.card.factorial : (0:ℝ) ≤ s.card.factorial),← hc,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (nodes_unit s h hs))
    (Nat.cast_nonneg _)

/-- Derivative bound plus the expense of correcting small, nonzero samples. -/
lemma extrapolate {s : Finset ℝ} {f : Jet} {D E H : ℝ} (hf : Smooth f)
    (hs : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1)
    (hd : 1 ≤ D) (hsep : ∀ x ∈ s, ∀ y ∈ s, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ s, |f 0 x| ≤ E)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, |f s.card x| ≤ H*(s.card.factorial:ℝ))
    (z : ℝ) (h : z ∈ Icc (0:ℝ) 1) :
    |f 0 z| ≤ H+2*((s.card:ℝ)*(E*D^s.card*(1+(s.card:ℝ))^s.card)) := by
  obtain ⟨P,hp,heq,hb⟩ := lagrange hs hd hsep hz he s.card
  let C := (s.card:ℝ)*(E*D^s.card*(1+(s.card:ℝ))^s.card)
  obtain ⟨x,hx,hr⟩ := remainder (hf.sub hp) hs
    (fun x hx => sub_eq_zero.mpr (heq x hx).symm) z h
  simp only [Pi.sub_apply] at hr
  have h₁ : |P s.card x| ≤ C := hb x hx _ le_rfl
  have h₂ : |P 0 z| ≤ C := hb z h _ (Nat.zero_le _)
  have ht := hr.trans ((abs_sub _ _).trans (add_le_add (hh x hx) h₁))
  have hfac : (1:ℝ) ≤ s.card.factorial := by exact_mod_cast Nat.factorial_pos _
  have hc : 0 ≤ C := (abs_nonneg _).trans h₂
  have h₃ : |f 0 z-P 0 z| ≤ H+C := by
    apply le_of_mul_le_mul_right _ (by linarith only [hfac] : (0:ℝ) < s.card.factorial)
    rw [add_mul]
    exact ht.trans (add_le_add_right (le_mul_of_one_le_right hc hfac) _)
  have h₄ := abs_add_le (f 0 z-P 0 z) (P 0 z)
  rw [sub_add_cancel] at h₄
  change |f 0 z| ≤ H+2*C
  linarith only [h₄,h₂,h₃]



/-! ## Rolle's theorem with repeated nodes -/
namespace Many
open scoped Classical
noncomputable section

def Van (l : List ℝ) (f : Jet) : Prop :=
  ∀ a k, k < l.count a → f k a=0

lemma Van.tail {l : List ℝ} {a : ℝ} {f : Jet} (h : Van (a::l) f) : Van l f := by
  intro x k hk
  apply h
  rw [List.count_cons]
  split <;> omega

lemma Van.first {l : List ℝ} {a : ℝ} {f : Jet} (h : Van (a::l) f) : f 0 a=0 := by
  apply h
  rw [List.count_cons_self]
  omega

lemma vanish_step {f : Jet} (hf : Smooth f) (a : ℝ) (l : List ℝ)
    (hs : (a::l).Pairwise (· ≤ ·)) (hu : ∀ x ∈ a::l, x ∈ Icc (0:ℝ) 1)
    (hz : Van (a::l) f) :
    ∃ m : List ℝ, m.length=l.length ∧ (∀ x ∈ m, x ∈ Icc a 1) ∧
      m.count a ≤ l.count a ∧ Van m (op 0 f) := by
  induction l generalizing a with
  | nil =>
    refine ⟨[],rfl,by simp,le_rfl,?_⟩
    intro x i h
    simp at h
  | cons b l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hs
    have hab := h₁ b (by simp)
    obtain ⟨m,hm,hl,hc,he⟩ := ih b h₂ (fun x hx => hu x (List.mem_cons_of_mem _ hx)) hz.tail
    rcases hab.eq_or_lt with rfl|hlt
    · refine ⟨a::m,by simp [hm],?_,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨le_rfl,(hu x (by simp)).2⟩
        exact hl x hx
      · rw [List.count_cons_self,List.count_cons_self];omega
      intro x k hk
      by_cases hx : x=a
      · subst x
        rw [List.count_cons_self] at hk
        have hh := hz a (k+1) (by rw [List.count_cons_self,List.count_cons_self];omega)
        simpa [op_apply] using hh
      apply he
      simpa [List.count_cons,Ne.symm hx] using hk
    obtain ⟨c,⟨hlo,hhi⟩,hc0⟩ := rolle hf 0 hlt hz.first hz.tail.first
    have hn (x : ℝ) (hx : x<b) : x ∉ m := fun h => hx.not_ge (hl x h).1
    refine ⟨c::m,by simp [hm],?_,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨hlo.le,hhi.le.trans (hu b (by simp)).2⟩
      exact ⟨hlt.le.trans (hl x hx).1,(hl x hx).2⟩
    · rw [List.count_eq_zero_of_not_mem (by
        intro h
        rcases List.mem_cons.mp h with h|h
        · exact hlo.ne h
        exact hn a hlt h)]
      exact Nat.zero_le _
    intro x k hk
    by_cases hx : x=c
    · subst x
      rw [List.count_cons_self,List.count_eq_zero_of_not_mem (hn c hhi)] at hk
      rw [show k=0 by omega];exact hc0
    apply he
    simpa [List.count_cons,Ne.symm hx] using hk

lemma repeated_rolle {f : Jet} (hf : Smooth f) (n : ℕ) (l : List ℝ) (hl : l.length=n+1)
    (hu : ∀ x ∈ l, x ∈ Icc (0:ℝ) 1) (hz : Van l f) :
    ∃ x ∈ Icc (0:ℝ) 1, f n x=0 := by
  induction n generalizing f l with
  | zero =>
    cases l with
    | nil => simp at hl
    | cons a l => exact ⟨a,hu a (by simp),hz.first⟩
  | succ n ih =>
    obtain ⟨a,u,hs,hp⟩ : ∃ a u, (a::u).Pairwise (· ≤ ·) ∧ (a::u).Perm l := by
      have hp := List.perm_insertionSort (· ≤ ·) l
      have hm := List.pairwise_insertionSort (· ≤ ·) l
      cases heq : List.insertionSort (· ≤ ·) l with
      | nil =>
        rw [heq] at hp
        have h := hp.length_eq
        simp [hl] at h
      | cons a t =>
        rw [heq] at hp hm
        exact ⟨a,t,hm,hp⟩
    have ht (x) (hx : x ∈ a::u) := hu x (hp.mem_iff.mp hx)
    have h₁ : Van (a::u) f := by
      intro x k hk
      apply hz
      rwa [← hp.count_eq x]
    obtain ⟨m,hm,hb,_,hv⟩ := vanish_step hf a u hs ht h₁
    have hu' (x) (hx : x ∈ m) : x ∈ Icc (0:ℝ) 1 :=
      ⟨(ht a (by simp)).1.trans (hb x hx).1,(hb x hx).2⟩
    have hlen : m.length=n+1 := by
      have h := hp.length_eq
      simp only [List.length_cons] at h
      omega
    obtain ⟨x,hx,hh⟩ := ih (hf.op 0) m hlen hu' hv
    exact ⟨x,hx,by simpa [op_apply] using hh⟩

end
end Many


namespace Many
open scoped Classical
noncomputable section

def Dist (l : List ℝ) (D : ℝ) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, x ≠ y → 1 ≤ D*|x-y|

lemma Dist.tail {a D : ℝ} {l : List ℝ} (h : Dist (a::l) D) : Dist l D :=
  fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

lemma van_nodes (l : List ℝ) : Van l (nodes l) := by
  induction l with
  | nil => intro x k hk;simp at hk
  | cons a l ih =>
    intro x k hk
    by_cases h : x=a
    · subst x
      rw [List.count_cons_self] at hk
      by_cases h0 : k=0
      · simp [nodes,raise,h0]
      simp only [nodes,raise,sub_self,zero_mul,zero_add,ih a (k-1) (by omega),mul_zero]
    have ht : k < l.count x := by simpa [List.count_cons,Ne.symm h] using hk
    simp only [nodes,raise,ih x k ht,ih x (k-1) (by omega),mul_zero,add_zero]

lemma lead {l : List ℝ} {D : ℝ} (hd : 1 ≤ D) (x : ℝ)
    (hs : ∀ y ∈ l, x ≠ y → 1 ≤ D*|x-y|) :
    1 ≤ D^l.length*|nodes l (l.count x) x| := by
  have hd0 := zero_le_one.trans hd
  induction l with
  | nil => simp [nodes,atom_zero]
  | cons a l ih =>
    have hh := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,pow_succ]
    by_cases h : x=a
    · subst x
      rw [List.count_cons_self,nodes,raise,sub_self,zero_mul,zero_add,
        Nat.add_sub_cancel,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      have h₁ : (1:ℝ) ≤ ((l.count a+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos (l.count a)
      rw [mul_assoc,← mul_assoc D]
      exact hh.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hd h₁))
        (pow_nonneg hd0 _))
    have hx : (a::l).count x=l.count x := by simp [Ne.symm h]
    rw [hx,nodes,raise]
    have hz : (l.count x:ℝ) * nodes l (l.count x-1) x=0 := by
      by_cases he : l.count x=0
      · simp [he]
      rw [van_nodes l x (l.count x-1) (by omega),mul_zero]
    rw [hz,add_zero,abs_mul,mul_assoc,← mul_assoc D]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (abs_nonneg _) (hs a (by simp) h))
      (pow_nonneg hd0 _))

end
end Many


namespace Many
open scoped Classical
noncomputable section

def Amp (D : ℝ) (M : ℕ) := 1+2*D^M*(1+(M:ℝ))^M

lemma hermite {l : List ℝ} {D E : ℝ} {f : Jet} {M : ℕ}
    (hd : 1 ≤ D) (hE : 0 ≤ E) (hM : l.length ≤ M) (hs : Dist l D)
    (hu : ∀ x ∈ l, x ∈ Icc (0:ℝ) 1) (hf : ∀ x k, k < l.count x → |f k x| ≤ E) :
    ∃ p : Jet, Smooth p ∧ Van l (f-p) ∧ (∀ x k, l.length ≤ k → p k x=0) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ k ≤ M, |p k x| ≤ Amp D M ^ l.length * E := by
  have hd0 := zero_le_one.trans hd
  have hA : 1 ≤ Amp D M := le_add_of_nonneg_right (by positivity)
  induction l with
  | nil =>
    refine ⟨0,smooth_zero,?_,by simp,?_⟩
    · intro x k hk;simp at hk
    intro x hx k hk
    simpa using hE
  | cons a l ih =>
    have hml : l.length ≤ M := by simp at hM;omega
    have hn : l.count a ≤ l.length := List.count_le_length
    have ht (x) (hx : x ∈ l) := hu x (List.mem_cons_of_mem _ hx)
    have hh (x k) (hk : k < l.count x) : |f k x| ≤ E := by
      apply hf
      rw [List.count_cons]
      split <;> omega
    obtain ⟨p,hp,hv,hz,hb⟩ := ih hml hs.tail ht hh
    let C := Amp D M ^ l.length * E
    have hEC : E ≤ C := le_mul_of_one_le_left hE (one_le_pow₀ hA)
    have hC := hE.trans hEC
    let i := l.count a
    have hi : i ≤ M := hn.trans hml
    let z := nodes l i a
    have hz1 : 1 ≤ D^M * |z| := (lead hd a (l:=l) (fun y hy =>
        hs a (by simp) y (List.mem_cons_of_mem _ hy))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd hml) (abs_nonneg _))
    have hz0 : 0 < |z| := pos_of_mul_pos_right (zero_lt_one.trans_le hz1) (by positivity)
    let c := (f i a-p i a)/z
    have hc : c*z=f i a-p i a := div_mul_cancel₀ _ (abs_pos.mp hz0)
    have hcb : |c| ≤ 2*C*D^M := by
      unfold c
      rw [abs_div,div_le_iff₀ hz0,mul_assoc]
      have h₁ := (hf a i (by unfold i;rw [List.count_cons_self];omega)).trans hEC
      have h₂ : |p i a| ≤ C := hb a (hu a (by simp)) i hi
      refine (abs_sub _ _).trans ?_
      exact (show |f i a|+|p i a| ≤ 2*C by linarith only [h₁,h₂]).trans
        (le_mul_of_one_le_right (by positivity) hz1)
    refine ⟨p+c • nodes l,hp.add ((smooth_nodes l).smul c),?_,?_,?_⟩
    · intro x k hk
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      by_cases h : k < l.count x
      · have he : f k x-p k x=0 := hv x k h
        rw [van_nodes l x k h,mul_zero,add_zero,he]
      have hx : x=a := by
        by_contra hx
        exact h (by simpa [List.count_cons,Ne.symm hx] using hk)
      subst x
      rw [List.count_cons_self] at hk
      rw [show k=i by unfold i;omega]
      change f i a-(p i a+c*z)=0
      linear_combination -hc
    · intro x k hk
      rw [List.length_cons] at hk
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz x k (by omega),
        nodes_zero l k x (by omega),mul_zero,zero_add]
    intro x hx k hk
    have hu' : |nodes l k x| ≤ (1+(M:ℝ))^M :=
      (nodes_bound l hx ht M k hk).trans (pow_le_pow_right₀ (by simp) hml)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,List.length_cons,pow_succ]
    apply le_trans (add_le_add (hb x hx k hk)
      (mul_le_mul hcb hu' (abs_nonneg _) (by positivity)))
    change C+2*C*D^M*(1+(M:ℝ))^M ≤ _
    rw [mul_right_comm (Amp D M ^ l.length)]
    change C+2*C*D^M*(1+(M:ℝ))^M ≤ C*Amp D M
    unfold Amp
    exact le_of_eq (by ring)

end
end Many



namespace Many
open scoped Classical
noncomputable section

lemma nodes_nonzero {l : List ℝ} {z : ℝ} (hz : z ∉ l) : nodes l 0 z ≠ 0 := by
  induction l with
  | nil => simp [nodes,atom_zero]
  | cons a l ih =>
    rw [List.mem_cons,not_or] at hz
    simpa [nodes,raise] using mul_ne_zero (sub_ne_zero.mpr hz.1) (ih hz.2)

lemma remainder_many {l : List ℝ} {f : Jet} (hf : Smooth f)
    (hu : ∀ x ∈ l, x ∈ Icc (0:ℝ) 1) (hz : Van l f)
    (z : ℝ) (h : z ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Icc (0:ℝ) 1, |f 0 z| * l.length.factorial ≤ |f l.length x| := by
  by_cases ht : z ∈ l
  · have hh := hz z 0 (List.count_pos_iff.mpr ht)
    exact ⟨z,h,by simp [hh]⟩
  let c := f 0 z/nodes l 0 z
  have hc : c*nodes l 0 z=f 0 z := div_mul_cancel₀ _ (nodes_nonzero ht)
  have hv : Van (z::l) (f-c • nodes l) := by
    intro x k hk
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hx : x=z
    · subst x
      rw [List.count_cons_self,List.count_eq_zero_of_not_mem ht] at hk
      rw [show k=0 by omega,hc,sub_self]
    have hh : k < l.count x := by simpa [List.count_cons,Ne.symm hx] using hk
    rw [hz x k hh,van_nodes l x k hh,mul_zero,sub_self]
  have hl (x) (hx : x ∈ z::l) : x ∈ Icc (0:ℝ) 1 := by
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h
    exact hu x hx
  obtain ⟨x,hx,he⟩ := repeated_rolle (hf.sub ((smooth_nodes l).smul c))
    l.length (z::l) rfl hl hv
  change f l.length x-c*nodes l l.length x=0 at he
  rw [nodes_top] at he
  refine ⟨x,hx,?_⟩
  rw [sub_eq_zero.mp he,abs_mul,abs_of_nonneg (Nat.cast_nonneg l.length.factorial : (0:ℝ) ≤ _),
    ← hc,abs_mul]
  have ht' : |nodes l 0 z| ≤ 1 := by simpa using nodes_bound l h hu 0 0 le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) ht') (Nat.cast_nonneg _)

end
end Many



namespace Many
open scoped Classical
noncomputable section

lemma hermite_estimate {l : List ℝ} {D E H : ℝ} {f : Jet}
    (hf : Smooth f) (hd : 1 ≤ D) (hE : 0 ≤ E) (hs : Dist l D)
    (hu : ∀ x ∈ l, x ∈ Icc (0:ℝ) 1) (he : ∀ x k, k < l.count x → |f k x| ≤ E)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, |f l.length x| ≤ H*l.length.factorial)
    (z : ℝ) (h : z ∈ Icc (0:ℝ) 1) :
    |f 0 z| ≤ H+Amp D l.length ^ l.length * E := by
  obtain ⟨p,hp,hv,hz,hb⟩ := hermite hd hE le_rfl hs hu he
  obtain ⟨x,hx,hr⟩ := remainder_many (hf.sub hp) hu hv z h
  simp only [Pi.sub_apply,hz x l.length le_rfl,sub_zero] at hr
  have hr' : |f 0 z-p 0 z| ≤ H :=
    le_of_mul_le_mul_right (hr.trans (hM x hx))
      (by exact_mod_cast l.length.factorial_pos : (0:ℝ)< l.length.factorial)
  calc
    _ = |f 0 z-p 0 z+p 0 z| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hr' (hb z h _ (Nat.zero_le _)))

def knots (r s : ℕ) := (List.range r).flatMap
  (fun j : ℕ => List.replicate s ((j:ℝ)/(2*(r:ℝ))))

lemma knots_length (r s : ℕ) : (knots r s).length=r*s := by
  unfold knots
  rw [List.length_flatMap]
  simp

lemma knots_count (r s : ℕ) {j : ℕ} (hj : j < r) :
    (knots r s).count ((j:ℝ)/(2*(r:ℝ)))=s := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  let p := fun i : ℕ => (i:ℝ)/(2*(r:ℝ))
  have hp : Function.Injective p := by
    intro i k h
    exact_mod_cast (div_left_inj' (show (2:ℝ)*r ≠ 0 by positivity)).mp h
  have hh (l : List ℕ) :
      (l.flatMap fun i => List.replicate s (p i)).count (p j) = l.count j*s := by
    induction l with
    | nil => simp
    | cons i l ih =>
      by_cases h : i=j
      · subst i
        simp only [List.flatMap_cons,List.count_append,ih,List.count_cons_self,
          List.count_replicate_self,add_mul,one_mul]
        exact Nat.add_comm _ _
      simp [h,hp.ne h,List.count_replicate,ih]
  change ((List.range r).flatMap (fun i => List.replicate s (p i))).count (p j)=s
  rw [hh]
  simp [List.count_range,hj]


lemma knots_index {r s : ℕ} {x : ℝ} (h : x ∈ knots r s) :
    ∃ j : ℕ, j < r ∧ x=(j:ℝ)/(2*r) := by
  obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp h
  exact ⟨j,List.mem_range.mp hj,(List.mem_replicate.mp hx).2⟩

lemma knots_unit {r s : ℕ} (x : ℝ) (hx : x ∈ knots r s) :
    x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨j,hj,rfl⟩ := knots_index hx
  have hr : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (by omega : j ≤ 2*r)

lemma knots_dist (r s : ℕ) : Dist (knots r s) (2*r) := by
  intro x hx y hy hne
  obtain ⟨i,hi,rfl⟩ := knots_index hx
  obtain ⟨j,hj,rfl⟩ := knots_index hy
  have hr : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hij : i≠j := by rintro rfl;exact hne rfl
  rw [← sub_div,abs_div,abs_of_pos (show 0 < 2*(r:ℝ) by positivity),
      mul_div_cancel₀ _ (by positivity)]
  have hh : (1:ℤ) ≤ |(i:ℤ)-(j:ℤ)| := by
    have hh := abs_pos.mpr (show (i:ℤ)-(j:ℤ) ≠ 0 by omega)
    omega
  exact_mod_cast hh

end
end Many


namespace Many
open scoped Classical
noncomputable section

lemma on_grid {r s : ℕ} (hr : 0 < r) {f : Jet} (hf : Smooth f)
    {E H : ℝ} (hE : 0 ≤ E)
    (he : ∀ j : ℕ, j < r → ∀ k : ℕ, k < s → |f k ((j:ℝ)/(2*r))| ≤ E)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, |f (r*s) x| ≤ H*(r*s).factorial)
    (j : ℕ) (hj : j < 2*r) :
    |f 0 ((j:ℝ)/(2*r))| ≤ H+Amp (2*r) (r*s) ^ (r*s) * E := by
  have hr' : (1:ℝ) ≤ 2*r := by exact_mod_cast (by omega : 1 ≤ 2*r)
  have ha (x k) (h : k < (knots r s).count x) : |f k x| ≤ E := by
    obtain ⟨i,hi,rfl⟩ := knots_index (List.count_pos_iff.mp (Nat.zero_le k |>.trans_lt h))
    rw [knots_count r s hi] at h
    exact he i hi k h
  have hb : (j:ℝ)/(2*r) ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hj.le
  have hc := hermite_estimate hf hr' hE (knots_dist r s) knots_unit ha
    (H:=H) (by simpa only [knots_length] using hM) _ hb
  simpa only [knots_length] using hc

end
end Many


/-! ## Integer linear relations on the small grid

A subring of real tuples is used only through a lower bound on the
product of the coordinates of each nonzero element. -/

section Box

variable {I J U : Type} [Fintype I] [Fintype J] [Fintype U]

def DiscreteNorm (S : Subring (I → ℝ)) : Prop :=
  ∀ a ∈ S, a ≠ 0 → 1 ≤ ∏ i, |a i|

lemma force_zero {S : Subring (I → ℝ)} (hs : DiscreteNorm S)
    {a : I → ℝ} (ha : a ∈ S) (i : I) {B : ℝ} (hb : 1 ≤ B)
    (h : ∀ j, |a j| ≤ B) (hsmall : |a i| * B^(Fintype.card I) < 1) : a=0 := by
  classical
  by_contra hn
  have hl := hs a ha hn
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hl
  have hu : ∏ j ∈ Finset.univ.erase i, |a j| ≤ B^(Fintype.card I) := by
    apply le_trans (Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => h j))
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hb Finset.card_erase_le
  exact hsmall.not_ge (hl.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _)))

lemma box_exists (V : J → U → I → ℝ) {S : Subring (I → ℝ)} (hs : DiscreteNorm S)
    (hn : Nonempty I) (hv : ∀ j u, V j u ∈ S)
    (H L : ℕ)
    (hcard : (2*L+1)^(Fintype.card J*Fintype.card I) < (H+1)^(Fintype.card U))
    (hsize : ∀ (c : U → Fin (H+1)) (j : J) (i : I),
      |∑ u, ((c u).val:ℝ)*V j u i| ≤ L) :
    ∃ c : U → ℤ, (∃ u, c u ≠ 0) ∧ (∀ u, |c u| ≤ H) ∧
      ∀ j i, ∑ u, (c u:ℝ)*V j u i=0 := by
  classical
  let Y := fun (c : U → Fin (H+1)) (j : J) (i : I) =>
    (∑ u, ((c u).val:ℝ)*V j u i)+(L:ℝ)
  have hY (c : U → Fin (H+1)) (j : J) (i : I) : 0 ≤ Y c j i ∧ Y c j i ≤ 2*L := by
    have hh := abs_le.mp (hsize c j i)
    unfold Y
    constructor <;> linarith
  let box := fun (c : U → Fin (H+1)) (ji : J × I) =>
    (⟨⌊Y c ji.1 ji.2⌋₊,by
      apply (Nat.floor_lt (hY c _ _).1).mpr
      push_cast
      linarith [(hY c ji.1 ji.2).2]⟩ : Fin (2*L+1))
  have hlt : Fintype.card (J × I → Fin (2*L+1)) <
      Fintype.card (U → Fin (H+1)) := by
    simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using hcard
  obtain ⟨c,d,hcd,hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hlt
  let e : U → ℤ := fun u => ((c u).val:ℤ)-(d u).val
  refine ⟨e,?_,?_,?_⟩
  · by_contra! h
    apply hcd
    ext u
    have hu := h u
    unfold e at hu
    omega
  · intro u
    unfold e
    rw [abs_le]
    constructor <;> omega
  intro j
  let v : I → ℝ := ∑ u, (e u:I → ℝ)*V j u
  have hm : v ∈ S := S.sum_mem (fun u _ => S.mul_mem (intCast_mem S _) (hv j u))
  have he (i : I) : v i = Y c j i-Y d j i := by
    unfold v
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply,Pi.intCast_apply]
    simp only [e,Int.cast_sub,
      Int.cast_natCast,sub_mul,Finset.sum_sub_distrib,Y]
    ring
  have hclose (i : I) : |v i| < 1 := by
    have ht : ⌊Y c j i⌋₊=⌊Y d j i⌋₊ :=
      congrArg Fin.val (congrFun hbox (j,i))
    have h₁ := Nat.floor_le (hY c j i).1
    have h₂ := Nat.lt_floor_add_one (Y c j i)
    rw [ht] at h₁ h₂
    rw [he]
    exact abs_lt.mpr (by
      constructor <;> linarith [Nat.floor_le (hY d j i).1,Nat.lt_floor_add_one (Y d j i)])
  obtain ⟨i⟩ := hn
  have hv0 := force_zero hs hm i (B:=1) le_rfl (fun j => (hclose j).le) (by simpa using hclose i)
  intro j'
  simpa only [v,Finset.sum_apply,Pi.mul_apply,Pi.intCast_apply,Pi.zero_apply] using
    congrFun hv0 j'

end Box


lemma exp_three : (10:ℝ) ≤ exp 3 := by
  have ht : (5:ℝ)/2 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) ht 3
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith only [hh]

lemma geometric_bound {a A : ℝ} (h : |a| ≤ exp A) (n : ℕ) :
    |a^n| ≤ exp ((n:ℝ)*A) := by
  rw [abs_pow,exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h n

lemma sum_size {ι : Type} (s : Finset ι) (f : ι → ℝ) (C : ℝ)
    (h : ∀ i ∈ s, |f i| ≤ C) : |∑ i ∈ s, f i| ≤ (s.card:ℝ)*C := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul]))

lemma factorial_bound {m : ℕ} {R : ℝ} (hr : 0 ≤ R)
    (h : R*exp 9 ≤ m) : R^m ≤ exp (-8*m)*(m.factorial:ℝ) := by
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ R*exp 9) h m
  rw [mul_pow,← exp_nat_mul] at ht
  have hs := Real.pow_div_factorial_le_exp (x:=(m:ℝ)) (by positivity) m
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)).mp hs
  apply le_of_mul_le_mul_right _ (exp_pos ((m:ℝ)*9))
  apply (ht.trans hh).trans_eq
  rw [mul_right_comm,← exp_add,show -8*(m:ℝ)+m*9=m by ring]
lemma exp_distance {x y A : ℝ} (hx : x ≤ A) (hy : y ≤ A) :
    |exp x - exp y| ≤ exp A * |x-y| := by
  have hh (s t : ℝ) (hs : s ≤ A) (hst : t ≤ s) :
      exp s-exp t ≤ exp A * (s-t) := by
    have he := Real.add_one_le_exp (t-s)
    rw [exp_sub] at he
    have hl := (le_div_iff₀ (exp_pos s)).mp he
    exact le_trans (b:=exp s*(s-t)) (by linarith only [hl])
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hs) (sub_nonneg.mpr hst))
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh x y hx h
  rw [abs_sub_comm (exp x) (exp y),abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact hh y x hy h



/-! ## Scale of the four-logarithm estimate -/
namespace Many

def width (t : ℕ) := 10^32*t^5
def loss (t : ℕ) := 10^8*width t
def startR (t : ℕ) := 10^5*t^2
def degree (t : ℕ) := t*loss t
def total (t : ℕ) := width t^4

lemma scale_choice {L : ℝ} (hl : 10^560 ≤ L) :
    ∃ t : ℕ, 4000 ≤ t ∧ 10^40*L ≤ exp t ∧ 10^356*(t:ℝ)^51 ≤ L := by
  let z := log (L / 10^560)
  let t := 4000+⌈z⌉₊
  have he : 1 ≤ L / 10^560 := (one_le_div (by positivity)).mpr hl
  have hz : 0 ≤ z := Real.log_nonneg he
  have ht : 4000 ≤ t := by unfold t;omega
  have hu : exp z = L / 10^560 := Real.exp_log (zero_lt_one.trans_le he)
  refine ⟨t,ht,?_,?_⟩
  · have hm := pow_le_pow_left₀ (show (0:ℝ) ≤ 10 by norm_num) exp_three 600
    rw [← Real.exp_nat_mul] at hm
    have hh := mul_le_mul_of_nonneg_right hm (exp_pos z).le
    rw [← Real.exp_add,hu] at hh
    have heq : 10^40*L=10^600*(L/10^560) := by
      rw [show (600:ℕ)=40+560 by decide,pow_add,mul_assoc,mul_div_cancel₀ _ (by positivity)]
    rw [heq]
    apply hh.trans
    apply Real.exp_le_exp.mpr
    unfold t
    push_cast
    linarith only [Nat.le_ceil z]
  have ht' : (t:ℝ) ≤ 10^4*exp (z/51) := by
    unfold t
    push_cast
    linarith only [Real.add_one_le_exp (z/51),Nat.ceil_lt_add_one hz,hz]
  have h := pow_le_pow_left₀ (Nat.cast_nonneg t : (0:ℝ) ≤ t) ht' 51
  rw [mul_pow,← pow_mul,← Real.exp_nat_mul,show (51:ℕ)*(z/51)=z by push_cast;ring,hu] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 10^356)).trans_eq
  rw [← mul_assoc,← pow_add,show (356:ℕ)+4*51=560 by decide,mul_div_cancel₀ _ (by positivity)]

lemma width_size {t : ℕ} (ht : 4000 ≤ t) : (width t:ℝ) ≤ exp ((t:ℝ)/16) := by
  have ht' : (4000:ℝ) ≤ t := by exact_mod_cast ht
  have h₀ : (t:ℝ) ≤ 10^3*exp ((t:ℝ)/1000) := by
    linarith only [Real.add_one_le_exp ((t:ℝ)/1000)]
  unfold width
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg t : (0:ℝ) ≤ t) h₀ 5)
    (by positivity : (0:ℝ) ≤ 10^32)).trans
  rw [mul_pow,← pow_mul,← mul_assoc,← pow_add,← Real.exp_nat_mul]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) exp_three (32+3*5)
  rw [← Real.exp_nat_mul] at h
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [ht']

lemma total_size {t : ℕ} (ht : 4000 ≤ t) : (total t:ℝ) ≤ exp ((t:ℝ)/4) := by
  unfold total
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) (width_size ht) 4).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma enough_steps {t : ℕ} (ht : 4000 ≤ t) : total t ≤ 2^t := by
  have hh : exp (1/4) ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (show (4:ℕ)≠0 by decide) (by norm_num : (0:ℝ) ≤ 2)
    rw [← Real.exp_nat_mul,show (4:ℕ)*((1:ℝ)/4)=1 by norm_num]
    linarith only [Real.exp_one_lt_three]
  have h := pow_le_pow_left₀ (Real.exp_pos _).le hh t
  rw [← Real.exp_nat_mul,show (t:ℝ)*(1/4)=(t:ℝ)/4 by ring] at h
  exact_mod_cast (total_size ht).trans h

lemma scale_slack {t r : ℕ} (hr : r ≤ total t) {L : ℝ} (hl : 10^356*(t:ℝ)^51 ≤ L) :
    10^20*((r:ℝ)*loss t)^2*t ≤ L := by
  apply le_trans _ hl
  have hh : (r:ℝ) ≤ total t := by exact_mod_cast hr
  calc
    _ ≤ 10^20*((total t:ℝ)*loss t)^2*t := by gcongr
    _ = _ := by
      rw [show (356:ℕ)=178+178 by decide,pow_add]
      unfold total loss width
      push_cast
      ring

lemma slots {t : ℕ} (ht : 4000 ≤ t) :
    100 * (startR t * (degree t+1)^3) ≤ total t := by
  have ht0 : 0 < t := by omega
  have hd : 0 < degree t := by unfold degree loss width;positivity
  have h : degree t+1 ≤ 2*degree t := by omega
  calc
    _ ≤ 100 * (startR t * (2*degree t)^3) := by gcongr
    _ = (100*8)*10^125*t^20 := by unfold startR degree loss width;ring
    _ ≤ total t := by
      unfold total width
      ring_nf
      gcongr;norm_num

end Many


/-! ## The projection perpendicular to the coefficient vector -/
namespace Many
open scoped Classical

abbrev Idx (t : ℕ) := Fin 4 → Fin (width t)
abbrev Orders := Fin 3 → ℕ
def form (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) := ∑ j, (b j:ℝ)*a j
def Free (a : Fin 4 → ℝ) := ∀ b, form b a=0 → ∀ j, b j=0

variable {t : ℕ}

def logFreq (a : Fin 4 → ℝ) (i : Idx t) := ∑ j, ((i j).val:ℝ)*a j

def weight (b : Fin 4 → ℤ) (i : Idx t) (j : Fin 3) :=
  b 3*(i j.castSucc).val-b j.castSucc*(i 3).val

def moment (b : Fin 4 → ℤ) (k : Orders) (i : Idx t) :=
  ∏ j : Fin 3, weight b i j ^ k j

def raiseIndex (k : Orders) (j : Fin 3) : Orders := fun a => k a+if a=j then 1 else 0

lemma moment_add (b : Fin 4 → ℤ) (k : Orders) (i : Idx t) (j : Fin 3) :
    moment b (raiseIndex k j) i=moment b k i*weight b i j := by
  simp only [moment,raiseIndex,pow_add,Finset.prod_mul_distrib]
  congr 1
  simp [apply_ite]

def projection (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (i : Idx t) :=
  ∑ j : Fin 3, (weight b i j:ℝ)*(a j.castSucc / b 3)

lemma displacement (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (i : Idx t) (hb : b 3≠0) :
    logFreq a i-projection b a i=(i 3).val*form b a / (b 3:ℝ) := by
  have hn : (b 3:ℝ) ≠ 0 := by exact_mod_cast hb
  unfold logFreq projection form weight
  rw [Fin.sum_univ_four,Fin.sum_univ_three,Fin.sum_univ_four]
  change (i 0).val*a 0+(i 1).val*a 1+(i 2).val*a 2+(i 3).val*a 3-
    (↑(b 3*(i 0).val-b 0*(i 3).val)*(a 0/b 3)+
     ↑(b 3*(i 1).val-b 1*(i 3).val)*(a 1/b 3)+
     ↑(b 3*(i 2).val-b 2*(i 3).val)*(a 2/b 3))=_
  push_cast
  field_simp
  ring

lemma distinct {a : Fin 4 → ℝ} (ha : Free a) : Function.Injective (logFreq (t:=t) a) := by
  intro i j hij
  let b : Fin 4 → ℤ := fun k => ((i k).val:ℤ)-(j k).val
  have he : form b a=0 := by
    simp only [form,b,Int.cast_sub,Int.cast_natCast,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hij
  ext k
  have h := ha b he k
  unfold b at h
  omega

lemma pivot_approx {b : Fin 4 → ℤ} {a : Fin 4 → ℝ} {L : ℝ}
    (hb : b 3 ≠ 0) (he : |form b a| ≤ exp (-L)) (i : Idx t) :
    |logFreq a i-projection b a i| ≤ width t*exp (-L) := by
  have h₁ : (1:ℤ) ≤ |b 3| := by have := abs_pos.mpr hb;omega
  rw [displacement b a i hb,abs_div,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (i 3).val : (0:ℝ) ≤ _)]
  exact (div_le_self (by positivity) (by exact_mod_cast h₁)).trans
    (mul_le_mul (by exact_mod_cast (i 3).isLt.le) he (abs_nonneg _) (by positivity))

lemma logFreq_bound {a : Fin 4 → ℝ} (h : ∀ j, |a j| ≤ 100) (i : Idx t) :
    |logFreq a i| ≤ 400*(width t:ℝ) := by
  unfold logFreq
  have ht := sum_size Finset.univ (fun j => ((i j).val:ℝ)*a j) ((width t:ℝ)*100)
    (fun j _ => by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)]
      exact mul_le_mul (by exact_mod_cast (i j).isLt.le) (h j) (abs_nonneg _) (by positivity))
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at ht
  exact ht.trans_eq (by ring)

lemma projection_bound {a : Fin 4 → ℝ} {b : Fin 4 → ℤ} {L : ℝ}
    (hb : b 3 ≠ 0) (he : |form b a| ≤ exp (-L)) (hl : 0 ≤ L)
    (h : ∀ j, |a j| ≤ 100) (i : Idx t) :
    |projection b a i| ≤ 401*(width t:ℝ) := by
  have h₁ := pivot_approx hb he i
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl))
    (Nat.cast_nonneg (width t) : (0:ℝ) ≤ _)
  have h₃ := (abs_sub (logFreq a i) (logFreq a i-projection b a i))
  rw [sub_sub_cancel] at h₃
  linarith only [h₁,h₂,h₃,logFreq_bound h i]

end Many



namespace Many

def size (t r : ℕ) : ℝ := (r:ℝ)*loss t
def big (t : ℕ) := size t (startR t)

structure Phase (t r : ℕ) : Prop where
  ht : 4000 ≤ t
  begin_le : startR t ≤ r

variable {t r : ℕ}

lemma Phase.tpos (h : Phase t r) : 0<t := lt_of_lt_of_le (by decide) h.ht
lemma Phase.rpos (h : Phase t r) : 0<r := by
  have := h.tpos
  exact lt_of_lt_of_le (by unfold startR;positivity) h.begin_le
lemma Phase.spos (h : Phase t r) : 0<loss t := by
  have := h.tpos
  unfold loss width
  positivity
lemma Phase.mass (h : Phase t r) : 10^5*(t:ℝ)^2*loss t ≤ size t r := by
  have hh : ((startR t):ℝ) ≤ r := by exact_mod_cast h.begin_le
  unfold startR at hh
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact mul_le_mul_of_nonneg_right hh (by positivity)
lemma Phase.start (h : Phase t r) : big t ≤ size t r :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h.begin_le : ((startR t):ℝ) ≤ r)
    (Nat.cast_nonneg _)
lemma Phase.mt (h : Phase t r) : 10^5*(t:ℝ) ≤ size t r := by
  have h₁ : (1:ℝ) ≤ loss t := by exact_mod_cast h.spos
  have h₂ : (1:ℝ) ≤ t := by exact_mod_cast h.tpos
  apply le_trans _ h.mass
  apply le_trans _ (le_mul_of_one_le_right (by positivity) h₁)
  gcongr
  exact le_self_pow₀ h₂ (by decide)
lemma Phase.mmin (h : Phase t r) : 10^6 ≤ size t r := by
  have hh : (4000:ℝ) ≤ t := by exact_mod_cast h.ht
  linarith only [h.mt,hh]
lemma Phase.mpos (h : Phase t r) : 0 < size t r := by linarith only [h.mmin]

lemma Phase.k (h : Phase t r) : (t:ℝ)*degree t ≤ size t r/10^5 := by
  unfold degree
  push_cast
  linarith only [h.mass]

lemma card_exp (M : ℝ) (n j : ℕ) (hm : 10^6 ≤ M) (hn : 0<n) (hj : 4*j ≤ n) :
    (2*⌈exp (M/700)⌉₊+1)^j < (⌊exp (M/1000)⌋₊+1)^n := by
  let Z := ⌈exp (M/700)⌉₊
  let H := ⌊exp (M/1000)⌋₊
  have hz : (Z:ℝ) < exp (M/700)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hh : exp (M/1000)<(H:ℝ)+1 := Nat.lt_floor_add_one _
  have h₀ : (2:ℝ)*Z+1 ≤ exp (M/500) := by
    have h₁ : 5 ≤ exp (M/500-M/700) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have h₂ : 1 ≤ exp (M/700) := one_le_exp (by positivity)
    have h₃ := mul_le_mul_of_nonneg_right h₁ (exp_pos (M/700)).le
    rw [← exp_add,sub_add_cancel] at h₃
    linarith
  have ht := pow_le_pow_left₀ (by positivity) h₀ j
  have hu := pow_le_pow_left₀ (exp_pos _).le hh.le n
  rw [← exp_nat_mul] at ht hu
  have h1 : (2:ℝ)*j < n := by exact_mod_cast (by omega : 2*j<n)
  have h : (j:ℝ)*(M/500) < (n:ℝ)*(M/1000) := by
    linarith only [mul_lt_mul_of_pos_right h1 (show 0<M by linarith only [hm])]
  exact_mod_cast lt_of_le_of_lt ht (lt_of_lt_of_le (exp_lt_exp.mpr h) hu)

end Many


/-! ## Derivatives of the projected exponential sum -/
namespace Many
open scoped Classical

section Combine
variable {t : ℕ}

def coeff (c : Idx t → ℤ) (b : Fin 4 → ℤ) (k : Orders) (i : Idx t) : ℝ :=
  (c i:ℝ)*moment b k i

def freq (r : ℕ) (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (i : Idx t) :=
  2*(r:ℝ)*projection b a i

def funJet (r : ℕ) (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (c : Idx t → ℤ) (k : Orders) : Jet :=
  ∑ i : Idx t, (coeff c b k i) • atom (freq r b a i) 0

lemma funJet_smooth (r : ℕ) (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (c : Idx t → ℤ) (k : Orders) :
    Smooth (funJet r b a c k) :=
  smooth_sum _ _ (fun _ _ => (smooth_atom _ _).smul _)

lemma atom_eval (x z : ℝ) (n : ℕ) : atom x 0 n z=x^n*exp (x*z) := by
  induction n with
  | zero => simp [atom_zero]
  | succ n ih => rw [atom_low,ih,pow_succ',mul_assoc]

lemma funJet_eval (r : ℕ) (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (c : Idx t → ℤ) (k : Orders)
    (n : ℕ) (x : ℝ) :
    funJet r b a c k n x=∑ i, coeff c b k i*freq r b a i^n*exp (freq r b a i*x) := by
  simp only [funJet,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atom_eval,mul_assoc]

lemma derivative_zero (r : ℕ) (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (c : Idx t → ℤ)
    {d : ℕ} {z : Idx t → ℝ}
    (h : ∀ k : Orders, (∀ j, k j ≤ d) → ∑ i, coeff c b k i*z i=0)
    (n : ℕ) (k : Orders) (hk : ∀ j, k j+n ≤ d) :
    ∑ i, coeff c b k i * freq r b a i^n * z i=0 := by
  induction n generalizing k with
  | zero => simpa only [pow_zero,mul_one] using h k (fun j => hk j)
  | succ n ih =>
    have hh (j : Fin 3) := ih (raiseIndex k j) (by
      intro u
      unfold raiseIndex
      have := hk u
      split <;> omega)
    let w := fun j : Fin 3 => 2*(r:ℝ)*(a j.castSucc / b 3)
    calc
      _ = ∑ i : Idx t, ∑ j : Fin 3,
          w j*(coeff c b (raiseIndex k j) i * freq r b a i^n * z i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        have he : freq r b a i=∑ j : Fin 3, (weight b i j:ℝ)*w j := by
          unfold freq projection w
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [show coeff c b k i*(freq r b a i^n*freq r b a i)*z i=
          (coeff c b k i*freq r b a i^n*z i) * (∑ j : Fin 3, (weight b i j:ℝ)*w j) by
            rw [← he];ring,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [coeff,coeff,moment_add,Int.cast_mul]
        ring
      _ = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero (fun j _ => by rw [← Finset.mul_sum,hh j,mul_zero])

end Combine
end Many



namespace Many
open scoped Classical
variable {t r : ℕ} {b : Fin 4 → ℤ} {a : Fin 4 → ℝ} {c : Idx t → ℤ}

def Vanish (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (c : Idx t → ℤ) (r d : ℕ) : Prop :=
  ∀ j : ℕ, j < r → ∀ k : Orders, (∀ z, k z ≤ d) →
    ∑ i, coeff c b k i * exp (logFreq a i * j)=0

lemma cardinal (t : ℕ) : Fintype.card (Idx t)=total t := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rfl

lemma finish_grid {d : ℕ} (ha : Free a) (hc : ∃ i, c i ≠ 0)
    (hv : Vanish b a c r d) (hr : total t ≤ r) : False := by
  let e := (Fintype.equivFinOfCardEq (cardinal t)).symm
  let f : Fin (total t) → ℝ := fun j => exp (logFreq a (e j))
  let v : Fin (total t) → ℝ := fun j => (c (e j):ℝ)
  have hi : Function.Injective f := fun i j h =>
    e.injective (distinct ha (Real.exp_injective h))
  have hz (k : Fin (total t)) : ∑ j, v j*f j^k.val=0 := by
    have h := hv k.val (k.isLt.trans_le hr) 0 (fun _ => Nat.zero_le _)
    simp only [coeff,moment,Pi.zero_apply,pow_zero,Finset.prod_const_one,
      Int.cast_one,mul_one,mul_comm (logFreq a _) _,Real.exp_nat_mul] at h
    exact (e.sum_comp (fun i => (c i:ℝ)*exp (logFreq a i)^k.val)).trans h
  have h := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi hz
  obtain ⟨i,hi⟩ := hc
  obtain ⟨j,rfl⟩ := e.surjective i
  exact hi (by exact_mod_cast (show (c (e j):ℝ)=0 from congrFun h j))

lemma double_grid (ht : 4000 ≤ t) (ha : Free a) (hc : ∃ i, c i ≠ 0)
    (h₀ : Vanish b a c (startR t) (degree t))
    (step : ∀ r d, Phase t r → r ≤ total t → d+loss t ≤ degree t →
      Vanish b a c r (d+loss t) → Vanish b a c (2*r) d) : False := by
  have hR : 0 < startR t := by
    have : 0 < t := by omega
    unfold startR;positivity
  suffices ∀ i : ℕ, i ≤ t → ∀ r, Phase t r → total t ≤ 2^i*r →
      Vanish b a c r (i*loss t) → False by
    exact this t le_rfl (startR t) ⟨ht,le_rfl⟩
      ((enough_steps ht).trans (Nat.le_mul_of_pos_right _ hR)) h₀
  intro i
  induction i with
  | zero =>
    intro _ r _ hr hv
    exact finish_grid ha hc hv (by simpa using hr)
  | succ i ih =>
    intro hi r h hr hv
    rcases le_total (total t) r with h1|h1
    · exact finish_grid ha hc hv h1
    rw [Nat.succ_mul] at hv
    have hd : i*loss t+loss t ≤ degree t := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    exact ih (by omega) (2*r) ⟨ht,h.begin_le.trans (by omega)⟩
      (by rw [← mul_assoc,← pow_succ];exact hr) (step r _ h h1 hd hv)

end Many



/-! ## Algebraic integer values of the moments -/
namespace Many
open scoped Classical

variable {t r : ℕ}

lemma weight_bound (ht : 4000 ≤ t) {b : Fin 4 → ℤ} (hb : ∀ j, |(b j:ℝ)| ≤ exp t)
    (i : Idx t) (j : Fin 3) : |(weight b i j:ℝ)| ≤ exp (2*t) := by
  have h₁ (k l : Fin 4) : |(b k:ℝ)*(i l).val| ≤ exp t*exp ((t:ℝ)/16) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)]
    exact mul_le_mul (hb k)
      ((show ((i l).val:ℝ) ≤ width t by exact_mod_cast (i l).isLt.le).trans (width_size ht))
      (by positivity) (exp_pos _).le
  have ht' : (4000:ℝ) ≤ t := by exact_mod_cast ht
  unfold weight
  push_cast
  apply (abs_sub _ _).trans
  apply (add_le_add (h₁ _ _) (h₁ _ _)).trans
  rw [← two_mul,← exp_add]
  have hh : 2 ≤ exp (2*(t:ℝ)-(t+t/16)) :=
    le_trans (by linarith only [ht']) (Real.add_one_le_exp _)
  exact (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq (by rw [← exp_add,sub_add_cancel])

lemma moment_bound (ht : 4000 ≤ t) {b : Fin 4 → ℤ} (hb : ∀ j, |(b j:ℝ)| ≤ exp t)
    (i : Idx t) {k : Orders} (hk : ∀ j, k j ≤ degree t) :
    |(moment b k i:ℝ)| ≤ exp (6*t*degree t) := by
  have h (j : Fin 3) : |(weight b i j:ℝ)^k j| ≤ exp ((degree t:ℝ)*(2*t)) :=
    (geometric_bound (weight_bound ht hb i j) _).trans
      (exp_le_exp.mpr (by gcongr;exact hk j))
  unfold moment
  rw [Int.cast_prod,Finset.abs_prod]
  push_cast
  apply (Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => h j)).trans_eq
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

section Rows
variable {I : Type}

def unitMonomial (v : Fin 4 → I → ℝ) (i : Idx t) (u : I) :=
  ∏ j, v j u ^ (i j).val

def row (v : Fin 4 → I → ℝ) (b : Fin 4 → ℤ) (k : Orders) (j : ℕ) (i : Idx t)
    (u : I) : ℝ := (moment b k i:ℝ)*unitMonomial v i u ^ j

def evaluate (v : Fin 4 → I → ℝ) (b : Fin 4 → ℤ) (k : Orders) (j : ℕ)
    (c : Idx t → ℤ) : I → ℝ := ∑ i, (c i:I → ℝ) * row v b k j i

lemma row_mem {S : Subring (I → ℝ)} {v : Fin 4 → I → ℝ} (hv : ∀ j, v j ∈ S)
    (b : Fin 4 → ℤ) (k : Orders) (j : ℕ) (i : Idx t) : row v b k j i ∈ S := by
  have hu : unitMonomial v i ∈ S := by
    have hm : (∏ l, (v l)^(i l).val) ∈ S := S.prod_mem (fun l _ => S.pow_mem (hv l) _)
    have he : unitMonomial v i=∏ l, (v l)^(i l).val := by
      ext u
      simp only [unitMonomial,Finset.prod_apply,Pi.pow_apply]
    rw [he];exact hm
  exact S.mul_mem (intCast_mem _ _) (S.pow_mem hu _)

lemma evaluate_mem {S : Subring (I → ℝ)} {v : Fin 4 → I → ℝ} (hv : ∀ j, v j ∈ S)
    (b : Fin 4 → ℤ) (k : Orders) (j : ℕ) (c : Idx t → ℤ) : evaluate v b k j c ∈ S :=
  S.sum_mem (fun i _ => S.mul_mem (intCast_mem S _) (row_mem hv b k j i))

lemma evaluate_apply (v : Fin 4 → I → ℝ) (b : Fin 4 → ℤ) (k : Orders) (j : ℕ)
    (c : Idx t → ℤ) (u : I) :
    evaluate v b k j c u=∑ i, (c i:ℝ)*row v b k j i u := by
  simp only [evaluate,Finset.sum_apply,Pi.mul_apply,Pi.intCast_apply]

lemma chosen_apply {v : Fin 4 → I → ℝ} {a : Fin 4 → ℝ} {u : I}
    (h : ∀ j, v j u=exp (a j)) (b : Fin 4 → ℤ) (k : Orders)
    (j : ℕ) (c : Idx t → ℤ) :
    evaluate v b k j c u=∑ i, coeff c b k i*exp (logFreq a i*j) := by
  rw [evaluate_apply]
  apply Finset.sum_congr rfl
  intro i _
  have he : unitMonomial v i u=exp (logFreq a i) := by
    simp only [unitMonomial,h,logFreq,Real.exp_sum,Real.exp_nat_mul]
  rw [row,he,coeff,mul_comm (logFreq a i),Real.exp_nat_mul,mul_assoc]

lemma monomial_bound {v : Fin 4 → I → ℝ} (hv : ∀ j u, |v j u| ≤ exp 100)
    (i : Idx t) (u : I) : |unitMonomial v i u| ≤ exp (400*width t) := by
  have h (j : Fin 4) : |v j u ^ (i j).val| ≤ exp ((width t:ℝ)*100) :=
    (geometric_bound (hv j u) _).trans
      (exp_le_exp.mpr (by gcongr;exact (i j).isLt.le))
  rw [unitMonomial,Finset.abs_prod]
  apply (Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => h j)).trans_eq
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end Rows
end Many



namespace Many
open scoped Classical

variable {t r : ℕ} {I : Type} {v : Fin 4 → I → ℝ} {b : Fin 4 → ℤ} {k : Orders}

lemma Phase.freq_size (_h : Phase t r) :
    802*(r:ℝ)*width t ≤ size t r/100000 := by
  unfold size loss
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)
    (Nat.cast_nonneg (width t) : (0:ℝ) ≤ _)]

lemma Phase.small_total (h : Phase t r) :
    (total t:ℝ) ≤ exp (size t r/10000) := by
  apply (total_size h.ht).trans
  rw [Real.exp_le_exp]
  linarith only [h.mt,(Nat.cast_nonneg t : (0:ℝ) ≤ t)]

lemma Phase.small_moment (h : Phase t r) (hb : ∀ j, |(b j:ℝ)| ≤ exp t)
    (hk : ∀ j, k j ≤ degree t) (i : Idx t) :
    |(moment b k i:ℝ)| ≤ exp (size t r/10000) := by
  apply (moment_bound h.ht hb i hk).trans
  rw [Real.exp_le_exp]
  linarith only [h.k,h.mpos]

lemma Phase.row_bound (h : Phase t r) (hv : ∀ j u, |v j u| ≤ exp 100)
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hk : ∀ j, k j ≤ degree t)
    {j : ℕ} (hj : j < 2*r) (i : Idx t) (u : I) :
    |row v b k j i u| ≤ exp (size t r/10000)*exp (size t r/10000) := by
  rw [row,abs_mul]
  apply mul_le_mul (h.small_moment hb hk i) _ (abs_nonneg _) (exp_pos _).le
  apply (geometric_bound (monomial_bound hv i u) j).trans
  rw [Real.exp_le_exp]
  have ht : (j:ℝ) ≤ 2*r := by exact_mod_cast hj.le
  have hh := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (width t) : (0:ℝ) ≤ _)
  linarith only [hh,h.freq_size,h.mpos,mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)
    (Nat.cast_nonneg (width t) : (0:ℝ) ≤ _)]

lemma sum_bound (h : Phase t r) (f : Idx t → ℝ) (h₁ : ∀ i,
    |f i| ≤ exp (big t/1000)*(exp (size t r/10000)*exp (size t r/10000))) :
    |∑ i, f i| ≤ exp (size t r/700) := by
  have hh := sum_size Finset.univ f _ (fun i _ => h₁ i)
  rw [Finset.card_univ,cardinal] at hh
  apply hh.trans
  apply (mul_le_mul_of_nonneg_right h.small_total (by positivity)).trans
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [h.start,h.mpos]

lemma evaluate_bound (h : Phase t r) (hv : ∀ j u, |v j u| ≤ exp 100)
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hk : ∀ j, k j ≤ degree t)
    {j : ℕ} (hj : j < 2*r) {c : Idx t → ℤ} (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000)) (u : I) :
    |evaluate v b k j c u| ≤ exp (size t r/700) := by
  rw [evaluate_apply]
  apply sum_bound h
  intro i
  rw [abs_mul]
  exact mul_le_mul (hc i) (h.row_bound hv hb hk hj i u) (abs_nonneg _) (exp_pos _).le

end Many


namespace Many
open scoped Classical

abbrev Constraints (t : ℕ) := Fin (startR t) × (Fin 3 → Fin (degree t+1))

lemma initial {I : Type} [Fintype I] {S : Subring (I → ℝ)} (hs : DiscreteNorm S)
    (hd : Fintype.card I ≤ 25) (u : I) {v : Fin 4 → I → ℝ}
    (hm : ∀ j, v j ∈ S) (hv : ∀ j w, |v j w| ≤ exp 100)
    {a : Fin 4 → ℝ} (ha : ∀ j, v j u=exp (a j))
    {t : ℕ} (ht : 4000 ≤ t) {b : Fin 4 → ℤ} (hb : ∀ j, |(b j:ℝ)| ≤ exp t) :
    ∃ c : Idx t → ℤ, (∃ i, c i ≠ 0) ∧
      (∀ i, |(c i:ℝ)| ≤ exp (big t/1000)) ∧ Vanish b a c (startR t) (degree t) := by
  let Z := ⌈exp (big t/700)⌉₊
  let H := ⌊exp (big t/1000)⌋₊
  let V := fun (y : Constraints t) (i : Idx t) => row v b (fun j => (y.2 j).val) y.1.val i
  have h : Phase t (startR t) := ⟨ht,le_rfl⟩
  have hsize (c : Idx t → Fin (H+1)) (y : Constraints t) (w : I) :
      |∑ i, ((c i).val:ℝ)*V y i w| ≤ (Z:ℝ) := by
    apply le_trans _ (Nat.le_ceil (exp (big t/700)))
    apply sum_bound h
    intro i
    have hc : ((c i).val:ℝ) ≤ exp (big t/1000) := by
      have hh : (c i).val ≤ H := Nat.le_of_lt_succ (c i).isLt
      exact (show ((c i).val:ℝ) ≤ (H:ℝ) by exact_mod_cast hh).trans
        (Nat.floor_le (exp_pos _).le)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)]
    exact mul_le_mul hc (h.row_bound hv hb (k:=fun j => (y.2 j).val)
      (fun j => Nat.le_of_lt_succ (y.2 j).isLt) (lt_of_lt_of_le y.1.isLt (by omega)) i w)
      (abs_nonneg _) (exp_pos _).le
  have hcard : (2*Z+1)^(Fintype.card (Constraints t)*Fintype.card I) <
      (H+1)^Fintype.card (Idx t) := by
    rw [cardinal]
    apply card_exp (big t) _ _ h.mmin
    · have := h.tpos
      unfold total width;positivity
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    apply le_trans _ (slots ht)
    have hh := Nat.mul_le_mul_left (startR t*(degree t+1)^3) hd
    linarith only [hh]
  obtain ⟨c,hc,hbnd,hzero⟩ := box_exists V hs ⟨u⟩
    (fun _ _ => row_mem hm _ _ _ _) H Z hcard hsize
  refine ⟨c,hc,?_,?_⟩
  · intro i
    have hh : |(c i:ℝ)| ≤ (H:ℝ) := by exact_mod_cast hbnd i
    exact hh.trans (Nat.floor_le (exp_pos _).le)
  intro j hj k hk
  rw [← chosen_apply ha,evaluate_apply]
  exact hzero (⟨⟨j,hj⟩,fun z => ⟨k z,Nat.lt_succ_of_le (hk z)⟩⟩) u

end Many



namespace Many
variable {t r : ℕ} {I : Type}

lemma Phase.nat_size {t r : ℕ} : ((r*loss t:ℕ):ℝ)=size t r := by
  rw [Nat.cast_mul];rfl

lemma Phase.mass_exp (h : Phase t r) (hr : r ≤ total t) :
    size t r ≤ exp ((t:ℝ)/2) := by
  have h1 : (r:ℝ) ≤ exp ((t:ℝ)/4) :=
    (show (r:ℝ) ≤ total t by exact_mod_cast hr).trans (total_size h.ht)
  have h2 : (loss t:ℝ) ≤ exp ((t:ℝ)/4) := by
    unfold loss
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have ht : (4000:ℝ) ≤ t := by exact_mod_cast h.ht
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) exp_three 8
    rw [← Real.exp_nat_mul] at hh
    apply (mul_le_mul hh (width_size h.ht) (by positivity) (exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith only [ht]
  apply (mul_le_mul h1 h2 (by positivity) (exp_pos _).le).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

lemma Phase.amp_bound (h : Phase t r) (hr : r ≤ total t) :
    (Amp (2*r) (r*loss t))^(r*loss t) ≤ exp (6*(size t r)^2*t) := by
  have ht : (4000:ℝ) ≤ t := by exact_mod_cast h.ht
  have hm := h.mmin
  let M := size t r
  have he : 2*M ≤ exp t := by
    have h1 : 2 ≤ exp ((t:ℝ)/2) := le_trans (by linarith only [ht]) (Real.add_one_le_exp _)
    apply (mul_le_mul h1 (h.mass_exp hr) h.mpos.le (exp_pos _).le).trans_eq
    rw [← Real.exp_add,show (t:ℝ)/2+t/2=t by ring]
  have hd : 2*(r:ℝ) ≤ exp t := by
    have hs : (1:ℝ) ≤ loss t := by exact_mod_cast h.spos
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Nat.cast_nonneg r : (0:ℝ) ≤ _) hs) (by norm_num : (0:ℝ) ≤ 2)).trans he
  have hu : 1+((r*loss t:ℕ):ℝ) ≤ exp t := by
    rw [Phase.nat_size]
    unfold M at he
    linarith
  have hmt : 2 ≤ M*(t:ℝ) := by
    exact le_trans (by norm_num : (2:ℝ) ≤ 10^6*4000)
      (mul_le_mul hm ht (Nat.cast_nonneg _) (by positivity))
  have hA : Amp (2*r) (r*loss t) ≤ exp (6*M*t) := by
    unfold Amp
    calc
      _ ≤ 1+2*exp (t:ℝ)^(r*loss t)*exp (t:ℝ)^(r*loss t) := by gcongr
      _ = 1+2*exp (2*M*t) := by
        rw [mul_assoc,← Real.exp_nat_mul,← Real.exp_add,Phase.nat_size]
        unfold M;ring_nf
      _ ≤ exp (6*M*t) := by
        have h₁ : 3 ≤ exp (4*M*t) := le_trans (by linarith only [hmt]) (Real.add_one_le_exp _)
        have h₂ : 1 ≤ exp (2*M*t) := Real.one_le_exp_iff.mpr (by linarith only [hmt])
        have hh := mul_le_mul_of_nonneg_right h₁ (exp_pos (2*M*t)).le
        rw [← Real.exp_add,show 4*M*t+2*M*t=6*M*t by ring] at hh
        linarith only [h₂,hh]
  have hA0 : 0 ≤ Amp (2*r) (r*loss t) := by unfold Amp;positivity
  apply (pow_le_pow_left₀ hA0 hA (r*loss t)).trans_eq
  rw [← Real.exp_nat_mul,Phase.nat_size]
  unfold M
  congr 1
  ring

lemma Phase.reserve (h : Phase t r) (hr : r ≤ total t)
    {L : ℝ} (hl : 10^356*(t:ℝ)^51 ≤ L) :
    100*size t r + 100*(size t r)^2*t ≤ L := by
  have hs := scale_slack hr hl
  change 10^20*(size t r)^2*t ≤ L at hs
  have ht : (1:ℝ) ≤ t := by exact_mod_cast h.tpos
  have hh := mul_le_mul (show size t r ≤ (size t r)^2 by nlinarith only [h.mmin])
    ht zero_le_one (sq_nonneg _)
  linarith only [hh,hs,h.mpos]

end Many



namespace Many
open scoped Classical
variable {t r : ℕ} {a : Fin 4 → ℝ} {b : Fin 4 → ℤ} {k : Orders} {c : Idx t → ℤ}

lemma scaled_sum (h : Phase t r) {Y : ℝ} (hy : 0 ≤ Y) (f : Idx t → ℝ)
    (hh : ∀ i, |f i| ≤ exp (big t/1000) *
      (exp (size t r/10000)*exp (size t r/10000)) * Y) :
    |∑ i, f i| ≤ exp (size t r/700)*Y := by
  have he := sum_size Finset.univ f _ (fun i _ => hh i)
  rw [Finset.card_univ,cardinal,← mul_assoc] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ hy
  apply (mul_le_mul_of_nonneg_right h.small_total (by positivity)).trans
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [h.start,h.mpos]

lemma freq_abs (h : Phase t r) (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (i : Idx t) : |freq r b a i| ≤ size t r/100000 := by
  rw [freq,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*r)]
  apply (mul_le_mul_of_nonneg_left (hp i) (by positivity : (0:ℝ)≤2*r)).trans
  linarith only [h.freq_size]

lemma in_range (h : Phase t r) (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (i : Idx t) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    freq r b a i*x ≤ size t r/10000 := by
  apply (le_abs_self _).trans
  rw [abs_mul,abs_of_nonneg hx.1]
  apply (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans
  linarith only [freq_abs h hp i,h.mpos]

lemma coeff_abs (h : Phase t r) (hb : ∀ j, |(b j:ℝ)| ≤ exp t)
    (hk : ∀ j, k j ≤ degree t) (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000)) (i : Idx t) :
    |coeff c b k i| ≤ exp (big t/1000)*exp (size t r/10000) := by
  rw [coeff,abs_mul]
  exact mul_le_mul (hc i) (h.small_moment hb hk i) (abs_nonneg _) (exp_pos _).le

lemma jet_high (h : Phase t r) (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hk : ∀ j, k j ≤ degree t)
    (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000)) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |funJet r b a c k (r*loss t) x| ≤ exp (-7*size t r)*(r*loss t).factorial := by
  let M := size t r
  have hh : exp 9 ≤ 100000 := by
    have h₀ := pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le 9
    rw [← Real.exp_nat_mul] at h₀
    norm_num at h₀
    linarith only [h₀]
  have hm := h.mpos
  have hfac (i : Idx t) :
      |freq r b a i|^(r*loss t) ≤ exp (-8*M)*(r*loss t).factorial := by
    have ht : |freq r b a i| * exp 9 ≤ ((r*loss t:ℕ):ℝ) := by
      rw [Phase.nat_size]
      exact (mul_le_mul (freq_abs h hp i) hh (exp_pos _).le (by positivity)).trans_eq
        (by ring)
    simpa only [Phase.nat_size,M] using factorial_bound (abs_nonneg _) ht
  rw [funJet_eval]
  apply le_trans (b:=exp (M/700)*(exp (-8*M)*(r*loss t).factorial))
  · apply scaled_sum h (by positivity)
    intro i
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (exp_pos _)]
    apply le_trans (mul_le_mul (mul_le_mul (coeff_abs h hb hk hc i) (hfac i)
      (by positivity) (by positivity)) (Real.exp_le_exp.mpr (in_range h hp i hx))
      (exp_pos _).le (by positivity))
    exact le_of_eq (by ring)
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  unfold M
  linarith only [hm]

end Many



namespace Many
open scoped Classical

variable {t r : ℕ} {a : Fin 4 → ℝ} {b : Fin 4 → ℤ} {L : ℝ}

lemma Phase.tiny (h : Phase t r) (hr : r ≤ total t) (hl : 10^356*(t:ℝ)^51 ≤ L) :
    100*size t r ≤ L := by
  have hh := h.reserve hr hl
  exact le_trans (le_add_of_nonneg_right (by positivity)) hh

lemma error_point (h : Phase t r) (ha : ∀ j, |a j| ≤ 100) (hn : b 3 ≠ 0)
    (he : |form b a| ≤ exp (-L))
    (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    {j : ℕ} (hj : j < 2*r) (i : Idx t) :
    |exp (freq r b a i*((j:ℝ)/(2*r)))-exp (logFreq a i*j)| ≤
      exp (size t r/10000)*(exp (size t r/10000)*exp (-L)) := by
  let x := (j:ℝ)/(2*(r:ℝ))
  have hR := h.rpos
  have hx : x ∈ Icc (0:ℝ) 1 := by
    unfold x
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hj.le
  have h₀ : (j:ℝ)*width t ≤ 2*(r:ℝ)*width t :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (Nat.cast_nonneg _)
  have h₁ : logFreq a i*j ≤ size t r/10000 := by
    have hh := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (logFreq_bound ha i))
      (Nat.cast_nonneg j : (0:ℝ) ≤ _)
    linarith only [hh,h₀,h.freq_size,h.mpos,
      mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) (Nat.cast_nonneg (width t) : (0:ℝ) ≤ _)]
  apply (exp_distance (in_range h hp i hx) h₁).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hz : freq r b a i*((j:ℝ)/(2*r))-logFreq a i*j=
      (projection b a i-logFreq a i)*(j:ℝ) := by
    unfold freq
    field_simp
  rw [hz,abs_mul,abs_sub_comm,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)]
  apply (mul_le_mul_of_nonneg_right (pivot_approx hn he i) (Nat.cast_nonneg j : (0:ℝ) ≤ _)).trans
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith only [h₀,h.freq_size,h.mpos,Real.add_one_le_exp (size t r/10000),
    mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) (Nat.cast_nonneg (width t) : (0:ℝ) ≤ _)]

end Many


namespace Many
open scoped Classical
variable {t r : ℕ} {a : Fin 4 → ℝ} {b : Fin 4 → ℤ} {L : ℝ} {c : Idx t → ℤ}

lemma freq_power (h : Phase t r) (hr : r ≤ total t)
    (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (n : ℕ) (hn : n < loss t) (i : Idx t) :
    |freq r b a i|^n ≤ exp (size t r/10000) := by
  have h1 := (freq_abs h hp i).trans
    (show size t r/100000 ≤ exp ((t:ℝ)/2) from
      (show size t r/100000 ≤ size t r by linarith only [h.mpos]).trans (h.mass_exp hr))
  apply (pow_le_pow_left₀ (abs_nonneg _) h1 n).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hd : n ≤ degree t := hn.le.trans (Nat.le_mul_of_pos_left _ h.tpos)
  have h2 := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ degree t by exact_mod_cast hd)
    (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  linarith only [h.k,h2,h.mpos]

lemma jet_small (h : Phase t r) (hr : r ≤ total t)
    (hl : 10^356*(t:ℝ)^51 ≤ L) (ha : ∀ j, |a j| ≤ 100)
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hpiv : b 3≠0)
    (he : |form b a| ≤ exp (-L))
    (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000))
    {d : ℕ} (hd : d+loss t ≤ degree t) (hv : Vanish b a c r (d+loss t))
    {k : Orders} (hk : ∀ j, k j ≤ d)
    (j : ℕ) (hj : j < r) (n : ℕ) (hn : n < loss t) :
    |funJet r b a c k n ((j:ℝ)/(2*r))| ≤ exp (-L/2) := by
  have hz := derivative_zero r b a c (z:=fun i => exp (logFreq a i*j))
    (d:=d+loss t) (hv j hj) n k (fun v => Nat.add_le_add (hk v) hn.le)
  let M := size t r
  rw [funJet_eval]
  rw [← sub_zero (∑ i, coeff c b k i * freq r b a i ^ n *
    exp (freq r b a i * ((j:ℝ)/(2*r)))),← hz,← Finset.sum_sub_distrib]
  apply le_trans (b:=exp (M/700)*(exp (M/10000)*(exp (M/10000)*exp (-L))))
  · apply scaled_sum h (by positivity)
    intro i
    rw [← mul_sub,abs_mul,abs_mul,abs_pow]
    have h₁ := coeff_abs h hb (fun l => (hk l).trans (by omega : d ≤ degree t)) hc i
    have h₂ := freq_power h hr hp n hn i
    have h₃ := error_point h ha hpiv he hp (show j < 2*r by omega) i
    apply le_trans (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
      h₃ (abs_nonneg _) (by positivity))
    unfold M
    exact le_of_eq (by ring)
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold M
  linarith only [h.tiny hr hl,h.mpos]

lemma jet_next (h : Phase t r) (hr : r ≤ total t)
    (hl : 10^356*(t:ℝ)^51 ≤ L) (ha : ∀ j, |a j| ≤ 100)
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hpiv : b 3≠0)
    (he : |form b a| ≤ exp (-L))
    (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000))
    {d : ℕ} (hd : d+loss t ≤ degree t) (hv : Vanish b a c r (d+loss t))
    {k : Orders} (hk : ∀ j, k j ≤ d) {j : ℕ} (hj : j < 2*r) :
    |funJet r b a c k 0 ((j:ℝ)/(2*r))| ≤ 2*exp (-7*size t r) := by
  have hz : ∀ l, k l ≤ degree t := fun l => (hk l).trans (by omega)
  have hh := on_grid h.rpos (funJet_smooth _ _ _ _ _) (exp_pos _).le
    (jet_small h hr hl ha hb hpiv he hp hc hd hv hk) (jet_high h hp hb hz hc) j hj
  apply hh.trans
  rw [two_mul (exp (-7*size t r))]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_right (h.amp_bound hr) (exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  have h₁ : 0 ≤ size t r ^ 2 * t := by positivity
  linarith only [h.reserve hr hl,h.mpos,h₁]

end Many


namespace Many
open scoped Classical

variable {I : Type} [Fintype I] {S : Subring (I → ℝ)} {v : Fin 4 → I → ℝ}
variable {t r : ℕ} {a : Fin 4 → ℝ} {b : Fin 4 → ℤ} {L : ℝ} {c : Idx t → ℤ}

lemma compare_sum (h : Phase t r) (hr : r ≤ total t)
    (hl : 10^356*(t:ℝ)^51 ≤ L) (ha : ∀ j, |a j| ≤ 100)
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hpiv : b 3≠0)
    (he : |form b a| ≤ exp (-L))
    (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000))
    {k : Orders} (hk : ∀ j, k j ≤ degree t) {j : ℕ} (hj : j < 2*r) :
    |funJet r b a c k 0 ((j:ℝ)/(2*r)) -
      ∑ i, coeff c b k i*exp (logFreq a i*j)| ≤ exp (-7*size t r) := by
  rw [funJet_eval,← Finset.sum_sub_distrib]
  let M := size t r
  apply le_trans (b:=exp (M/700)*(exp (M/10000)*exp (-L)))
  · apply scaled_sum h (by positivity)
    intro i
    rw [pow_zero,mul_one,← mul_sub,abs_mul]
    apply le_trans (mul_le_mul (coeff_abs h hb hk hc i) (error_point h ha hpiv he hp hj i)
      (abs_nonneg _) (by positivity))
    unfold M
    exact le_of_eq (by ring)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold M
  linarith only [h.tiny hr hl,h.mpos]

lemma one_step (hs : DiscreteNorm S) (hdim : Fintype.card I ≤ 25) (u : I)
    (hm : ∀ i, v i ∈ S) (hv : ∀ i w, |v i w| ≤ exp 100)
    (hu : ∀ i, v i u=exp (a i))
    (h : Phase t r) (hr : r ≤ total t)
    (hl : 10^356*(t:ℝ)^51 ≤ L) (ha : ∀ j, |a j| ≤ 100)
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hpiv : b 3≠0)
    (he : |form b a| ≤ exp (-L))
    (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000))
    {d : ℕ} (hd : d+loss t ≤ degree t) (hz : Vanish b a c r (d+loss t)) :
    Vanish b a c (2*r) d := by
  have hL : 0 ≤ L := le_trans (by positivity) hl
  have hp (i : Idx t) := projection_bound hpiv he hL ha i
  intro j hj k hk
  have hk' : ∀ l, k l ≤ degree t := fun l => (hk l).trans (by omega)
  have h₁ := jet_next h hr hl ha hb hpiv he hp hc hd hz hk hj
  have h₂ := compare_sum h hr hl ha hb hpiv he hp hc hk' hj
  let M := size t r
  have heval : |evaluate v b k j c u| ≤ 3*exp (-7*M) := by
    rw [chosen_apply hu]
    have hh := abs_sub (funJet r b a c k 0 ((j:ℝ)/(2*r)))
      (funJet r b a c k 0 ((j:ℝ)/(2*r)) - ∑ i, coeff c b k i*exp (logFreq a i*j))
    rw [sub_sub_cancel] at hh
    unfold M
    linarith only [hh,h₁,h₂]
  have hm0 : 0 < M := h.mpos
  have hpos : 1 ≤ exp (M/700) := Real.one_le_exp_iff.mpr (by positivity)
  have hh : |evaluate v b k j c u| * exp (M/700)^(Fintype.card I)<1 := by
    apply lt_of_le_of_lt (mul_le_mul heval (pow_le_pow_right₀ hpos hdim)
      (by positivity) (by positivity))
    have h3 : (3:ℝ) ≤ exp M := le_trans (by
      unfold M
      linarith only [h.mmin]) (Real.add_one_le_exp _)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h3 (exp_pos _).le) (by positivity))
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_lt_one_iff]
    push_cast
    linarith only [hm0]
  have eq := force_zero hs (evaluate_mem hm b k j c) u hpos (evaluate_bound h hv hb hk' hj hc) hh
  rw [← chosen_apply hu,eq]
  rfl

end Many


namespace Many
open scoped Classical

lemma reorder (e : Equiv.Perm (Fin 4)) (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) :
    form (b ∘ e) (a ∘ e)=form b a := Equiv.sum_comp e (fun j => (b j:ℝ)*a j)

lemma Free.perm {a : Fin 4 → ℝ} (ha : Free a) (e : Equiv.Perm (Fin 4)) : Free (a ∘ e) := by
  intro b h j
  have h₁ := (reorder e.symm b (a ∘ e)).trans h
  have h₂ : form (b ∘ e.symm) a=0 := by simpa [Function.comp_def] using h₁
  simpa using ha _ h₂ (e j)

variable {I : Type} [Fintype I] {S : Subring (I → ℝ)} {u : I}

def Allowed (S : Subring (I → ℝ)) (u : I) (a : ℝ) : Prop :=
  ∃ v ∈ S, (∀ w, |v w| ≤ exp 100) ∧ v u=exp a

theorem four_logs (hs : DiscreteNorm S) (hdim : Fintype.card I ≤ 25)
    {a : Fin 4 → ℝ} (hf : Free a) (ha : ∀ j, |a j| ≤ 100)
    (hm : ∀ j, Allowed S u (a j)) {L : ℝ} (hl : 10^560 ≤ L)
    (b : Fin 4 → ℤ) (hb : ∀ j, |(b j:ℝ)| ≤ 10^40*L) (h : form b a ≠ 0) :
    exp (-L) < |form b a| := by
  obtain ⟨j,hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra! hh
    exact h (by simp [form,hh])
  by_contra! hsmall
  obtain ⟨t,ht,hB,hL⟩ := scale_choice hl
  let e : Equiv.Perm (Fin 4) := Equiv.swap 3 j
  have hpiv : (b ∘ e) 3 ≠ 0 := by simpa [e] using hj
  have he : |form (b ∘ e) (a ∘ e)| ≤ exp (-L) := by rw [reorder];exact hsmall
  have hA (k) : |(a ∘ e) k| ≤ 100 := ha (e k)
  have hZ (k) : |((b ∘ e) k:ℝ)| ≤ exp t := (hb (e k)).trans hB
  have hv (k : Fin 4) := hm (e k)
  unfold Allowed at hv
  choose v hmem hnorm hval using hv
  obtain ⟨c,hc,hsize,hzero⟩ :=
    initial hs hdim u hmem hnorm (a:=a ∘ e) hval ht hZ
  exact double_grid ht (hf.perm e) hc hzero (fun r d h₁ h₂ h₃ h₄ =>
    one_step hs hdim u hmem hnorm hval h₁ h₂ hL hA hZ hpiv he hsize h₃ h₄)

end Many


/-! ## The quintic field -/
namespace Fifth
open Polynomial

def poly : ℤ[X] := X^5+C (-1275)*X^4+C (-3830)*X^3+C 322570*X^2+C 406405*X+C (-4047615)
def P := poly.map (Int.castRingHom ℚ)

lemma poly_monic : poly.Monic := by unfold poly;monicity <;> decide
lemma poly_deg : poly.natDegree=5 := by unfold poly;compute_degree!

lemma poly_irred : Irreducible poly := by
  have hd : poly.degree=(5:ℕ) := by rw [degree_eq_natDegree poly_monic.ne_zero,poly_deg]
  have hp : (Ideal.span {(5:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (5:ℤ)≠0)).mpr (by norm_num)
  apply Polynomial.irreducible_of_eisenstein_criterion hp _ _ _ _ poly_monic.isPrimitive
  · rw [poly_monic.leadingCoeff,Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [hd,Nat.cast_lt] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  · rw [hd];norm_num
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  norm_num [poly,coeff_add,coeff_C_mul,coeff_X_pow]

lemma p_irred : Irreducible P :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast poly_monic.isPrimitive).mp poly_irred

instance pFact : Fact (Irreducible P) := ⟨p_irred⟩

abbrev K := AdjoinRoot P

lemma rank : Module.finrank ℚ K=5 := by
  rw [(AdjoinRoot.powerBasis p_irred.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  exact (poly_monic.natDegree_map _).trans poly_deg

instance finiteQ : FiniteDimensional ℚ K :=
  FiniteDimensional.of_finrank_pos (by rw [rank];decide)

def f {A : Type} [Field A] (x : A) :=
  x^5-1275*x^4-3830*x^3+322570*x^2+406405*x-4047615

lemma eval_P {A : Type} [Field A] (i : ℚ →+* A) (x : A) : P.eval₂ i x=f x := by
  rw [P,Polynomial.eval₂_map]
  unfold poly f
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
  simp only [map_neg,map_ofNat]
  ring

def theta := AdjoinRoot.root P

lemma theta_root : f theta=0 := by
  have h := AdjoinRoot.eval₂_root P
  change P.eval₂ (AdjoinRoot.of P) theta=0 at h
  rwa [eval_P] at h

def evalAt {A : Type} [Field A] [CharZero A] (x : A) (h : f x=0) : K →ₐ[ℚ] A :=
  (AdjoinRoot.lift (algebraMap ℚ A) x (show P.eval₂ (algebraMap ℚ A) x=0 by
    rw [eval_P];exact h)).toRatAlgHom

lemma eval_theta {A : Type} [Field A] [CharZero A] (x : A) (h : f x=0) :
    evalAt x h theta=x := by
  unfold evalAt theta
  exact AdjoinRoot.lift_root (show P.eval₂ (algebraMap ℚ A) x=0 by rw [eval_P];exact h)

lemma common (σ τ : K →ₐ[ℚ] ℝ) (hn : σ ≠ τ) (z : K) (he : σ z=τ z)
    (φ ψ : K →ₐ[ℚ] ℝ) : φ z=ψ z := by
  have hs := (Subalgebra.isSimpleOrder_of_finrank_prime ℚ K (by rw [rank];decide)).eq_bot_or_eq_top (AlgHom.equalizer σ τ)
  have hb : AlgHom.equalizer σ τ=⊥ :=
    hs.resolve_right (fun h => hn (AlgHom.equalizer_eq_top.mp h))
  have hsub : AlgHom.equalizer σ τ ≤ AlgHom.equalizer φ ψ := by rw [hb];exact bot_le
  exact hsub (show z ∈ AlgHom.equalizer σ τ from he)

end Fifth


namespace Fifth
open Polynomial
section IntegerUnits
variable {A : Type} [Field A] [CharZero A]

def UnitInt (x : A) : Prop := IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ ∧ x≠0

omit [CharZero A] in
lemma monic_five (x : A) (a b c d e : ℤ)
    (h : x^5+a*x^4+b*x^3+c*x^2+d*x+e=0) : IsIntegral ℤ x := by
  refine ⟨X^5+C a*X^4+C b*X^3+C c*X^2+C d*X+C e,by monicity <;> decide,?_⟩
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
  simpa using h

lemma by_monic (x : A) (a b c d e : ℤ) (he : e=1 ∨ e= -1)
    (h : x^5+a*x^4+b*x^3+c*x^2+d*x+e=0) : UnitInt x := by
  have hn : x≠0 := by
    rintro rfl
    rcases he with rfl|rfl <;> norm_num at h
  refine ⟨monic_five x a b c d e h,monic_five x⁻¹ (e*d) (e*c) (e*b) (e*a) e ?_,hn⟩
  rcases he with rfl|rfl
  · push_cast at h ⊢
    field_simp
    linear_combination h
  push_cast at h ⊢
  field_simp
  linear_combination -h

def binary (u v : ℤ) :=
  u^5-1275*u^4*v-3830*u^3*v^2+322570*u^2*v^3+406405*u*v^4-4047615*v^5

lemma beta_unit (x : A) (hx : f x=0) (u v : ℤ) (h : binary u v=1) :
    UnitInt ((u:A)-v*x) := by
  have hh : (u:A)^5-1275*(u:A)^4*v-3830*(u:A)^3*(v:A)^2+
      322570*(u:A)^2*(v:A)^3+406405*(u:A)*(v:A)^4-4047615*(v:A)^5=1 := by
    unfold binary at h
    exact_mod_cast h
  apply by_monic _ (1275*v-5*u)
    (10*u^2-5100*u*v-3830*v^2)
    (-10*u^3+7650*u^2*v+11490*u*v^2-322570*v^3)
    (5*u^4-5100*u^3*v-11490*u^2*v^2+645140*u*v^3+406405*v^4)
    (-1) (.inr rfl)
  push_cast
  unfold f at hx
  linear_combination hh-(v:A)^5*hx

end IntegerUnits

end Fifth


namespace Fifth
section
variable {A : Type} [Field A] [CharZero A]

lemma scaled_unit (v z d : A) (a b c g e : ℤ) (he : e=1 ∨ e= -1)
    (hd : d ≠ 0) (hv : d*v=z)
    (h : z^5+a*z^4*d+b*z^3*d^2+c*z^2*d^3+g*z*d^4+e*d^5=0) : UnitInt v := by
  apply by_monic v a b c g e he
  rw [← hv] at h
  apply mul_left_cancel₀ (pow_ne_zero 5 hd)
  linear_combination h

def W0 {A : Type} [Field A] (x : A) := (809143809406-80609694800*x-64546865615*x^2+715127120*x^3+255440210*x^4)/261121

set_option maxHeartbeats 4800000 in
lemma unit0 (x : A) (hx : f x=0) : UnitInt (W0 x) := by
  apply scaled_unit _ (809143809406-80609694800*x-64546865615*x^2+715127120*x^3+255440210*x^4) 261121 (-2613254910720005) 8235783200010 (-6498240010) 160005 (-1) (by decide)
    (by norm_num) (by rw [W0,mul_div_cancel₀ _ (by norm_num : (261121:A) ≠ 0)])
  push_cast
  unfold f at hx
  linear_combination (72264872524892534636797291270553394810280675837581180861578125-21541272776339946002906684502738516957939565506621205806140625*x-15159307027942787812308181810470512646735402764312822216625000*x^2+3554084903612351562188085384525342988961584939878421316000000*x^3+1240985649489119663612464978421982051976239165820069995953125*x^4-178771654871907178220225616463607064783920472612154523290625*x^5-43849008971251470272335279469792233376880416494313308031250*x^6+2376883746025440566537091562187346288778698644989806656250*x^7+433428287538430788729640463260695349332706452953140375000*x^8-11413864615073719655861776348697615901230846304836875000*x^9-1679027155253223282038776007223215628917116627073050000*x^10+17781590303129073115724564799329024371996389587250000*x^11+2287535489183932149461360049858123848052066326250000*x^12+1790222834504211880025609301365381871454238750000*x^13+1401840279828108800014598743414642110113500000*x^14+1087542688122989239163605491207740410100000*x^15)*hx

def W1 {A : Type} [Field A] (x : A) := (-1254309313-286539370*x+6540176*x^2+1179578*x^3-927*x^4)/8355872

set_option maxHeartbeats 4800000 in
lemma unit1 (x : A) (hx : f x=0) : UnitInt (W1 x) := by
  apply scaled_unit _ (-1254309313-286539370*x+6540176*x^2+1179578*x^3-927*x^4) 8355872 285 10240 44610 (-2185) (-1) (by decide)
    (by norm_num) (by rw [W1,mul_div_cancel₀ _ (by norm_num : (8355872:A) ≠ 0)])
  push_cast
  unfold f at hx
  linear_combination (-350809611611614429906500637034581783585-255562642847197045581593127529513432045*x-50246929522339827263506358145727301805*x^2+2056893043908158213596868238165223295*x^3+1254587807923697430573661841471989395*x^4+21112984813371224828271682969050631*x^5-10314926581092820074089116574713785*x^6-306480673532444329341515939016365*x^7+36055407200254516936545900501805*x^8+1243084829822561296096074613225*x^9-47649906469245372761438526487*x^10-1683738614856449308110481395*x^11+5550192572321053342492065*x^12-6622201211738336187075*x^13+3482487047794997565*x^14-684539748133407*x^15)*hx

def W2 {A : Type} [Field A] (x : A) := (274621-574038*x-207328*x^2+16774*x^3-13*x^4)/114464

set_option maxHeartbeats 4800000 in
lemma unit2 (x : A) (hx : f x=0) : UnitInt (W2 x) := by
  apply scaled_unit _ (274621-574038*x-207328*x^2+16774*x^3-13*x^4) 114464 1095 49440 564040 (-2135) 1 (by decide)
    (by norm_num) (by rw [W2,mul_div_cancel₀ _ (by norm_num : (114464:A) ≠ 0)])
  push_cast
  unfold f at hx
  linear_combination (-19227194016649579872862803+86169317575379592627852305*x-78006440726361734001078895*x^2-51255474073520257011839795*x^3+16553806746579361110682425*x^4+6349306785638340528401117*x^5-900366361627717358786755*x^6-100591866785028032438055*x^7+24984699497049163402455*x^8-1892060667590633662045*x^9+70443103679706342179*x^10-1199013588798268425*x^11+3339745587813635*x^12-3762098255825*x^13+1922012495*x^14-371293*x^15)*hx

def W3 {A : Type} [Field A] (x : A) := (-99200011-863815*x+9158489*x^2+567843*x^3-450*x^4)/4177936

set_option maxHeartbeats 4800000 in
lemma unit3 (x : A) (hx : f x=0) : UnitInt (W3 x) := by
  apply scaled_unit _ (-99200011-863815*x+9158489*x^2+567843*x^3-450*x^4) 4177936 (-855) (-26220) 213930 (-15555) 1 (by decide)
    (by norm_num) (by rw [W3,mul_div_cancel₀ _ (by norm_num : (4177936:A) ≠ 0)])
  push_cast
  unfold f at hx
  linear_combination (-60590646634490588476623265932261515-6548669325814478659773479739641980*x-543403099297445535307658542804215*x^2-482488288737077347970915364922010*x^3+1338409402200277100378739203591890*x^4+331951727016014384621313376845104*x^5-47439013930568463343967182412070*x^6-19194824644127368348762715768460*x^7-2155541095149904571409870344415*x^8-119108892861586167831796708980*x^9-3393231103600438695952328307*x^10-37821493358020086862502250*x^11+140348251888411784175000*x^12-173576281226276250000*x^13+92898224156250000*x^14-18452812500000*x^15)*hx

def W {A : Type} [Field A] (x : A) : Fin 4 → A := ![W0 x,W1 x,W2 x,W3 x]

lemma all_units (x : A) (hx : f x=0) (j : Fin 4) : UnitInt (W x j) := by
  fin_cases j
  · exact unit0 x hx
  · exact unit1 x hx
  · exact unit2 x hx
  exact unit3 x hx

lemma norm_shift (x : A) (hx : f x=0) : 128*511^5*W0 x=(x^2+x+128)^5 := by
  unfold f at hx
  apply mul_left_cancel₀ (by norm_num : (261121:A) ≠ 0)
  rw [mul_left_comm, W0, mul_div_cancel₀ _ (by norm_num : (261121:A)≠0)]
  linear_combination (-891540320917634793216-697715298964839680*x-546028660822400*x^2-427319294080*x^3-334234880*x^4-261121*x^5)*hx

omit [CharZero A] in
lemma map_W {B : Type} [Field B] (σ : A →+* B) (x : A) (j : Fin 4) :
    σ (W x j)=W (σ x) j := by
  fin_cases j <;> simp [W,W0,W1,W2,W3,map_ofNat]

end
end Fifth

/-! ## Simultaneous approximation in at most four coordinates -/

section Approximation
variable {ι : Type} [Fintype ι]

lemma simultaneous (d : Fintype.card ι ≤ 4) (t : ι → ℝ) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 10^20 ∧ ∃ c : ι → ℤ,
      ∀ i, |(h:ℝ)*t i-c i| ≤ 1/100000 := by
  classical
  let X := fun (a : Fin (10^20+1)) i => (a.val:ℝ)*t i
  let Y := fun a i => 100000*Int.fract (X a i)
  have ht (a i) : 0 ≤ Y a i ∧ Y a i < 100000 :=
    ⟨mul_nonneg (by norm_num) (Int.fract_nonneg _),by
      unfold Y
      linarith only [Int.fract_lt_one (X a i)]⟩
  let box := fun a i => (⟨⌊Y a i⌋₊,by
    apply (Nat.floor_lt (ht a i).1).mpr
    simpa using (ht a i).2⟩ : Fin 100000)
  have hcard : Fintype.card (ι → Fin 100000) < Fintype.card (Fin (10^20+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) d) (by decide)
  have h : ∃ a b, b < a ∧ box a=box b := by
    obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
    rcases hne.lt_or_gt with h|h
    · exact ⟨b,a,h,he.symm⟩
    exact ⟨a,b,h,he⟩
  obtain ⟨a,b,hlt,he⟩ := h
  refine ⟨a.val-b.val,by omega,by omega,fun i => ⌊X a i⌋-⌊X b i⌋,?_⟩
  intro i
  have he' : ⌊Y a i⌋₊=⌊Y b i⌋₊ := congrArg Fin.val (congrFun he i)
  have h₁ := Nat.floor_le (ht a i).1
  have h₂ := Nat.lt_floor_add_one (Y a i)
  rw [he'] at h₁ h₂
  have h₃ := Nat.floor_le (ht b i).1
  have h₄ := Nat.lt_floor_add_one (Y b i)
  have hh : |Y a i-Y b i| ≤ 1 := abs_le.mpr ⟨by linarith only [h₁,h₄],
    by linarith only [h₂,h₃]⟩
  rw [Nat.cast_sub (show b.val ≤ a.val by omega),Int.cast_sub]
  unfold Y at hh
  rw [abs_le] at hh ⊢
  have ha := Int.floor_add_fract (X a i)
  have hb := Int.floor_add_fract (X b i)
  change (⌊X a i⌋:ℝ)+Int.fract (X a i)=(a.val:ℝ)*t i at ha
  change (⌊X b i⌋:ℝ)+Int.fract (X b i)=(b.val:ℝ)*t i at hb
  constructor <;> linarith only [ha,hb,hh.1,hh.2]

def IntegralTrace (S : Subring (ι → ℝ)) : Prop :=
  ∀ a ∈ S, ∃ n : ℤ, ∑ i, a i=(n:ℝ)

def UnitAt (S : Subring (ι → ℝ)) (a : ι → ℝ) : Prop :=
  a ∈ S ∧ a⁻¹ ∈ S ∧ ∀ i, a i ≠ 0

lemma close_one {x : ℝ} (hx : x ≠ 0) (h : |log x| ≤ 1/100) :
    (x^2-1)^2 ≤ 1/16 := by
  have ht : |2*log x| ≤ 2/100 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hh := Real.abs_exp_sub_one_le (ht.trans (by norm_num))
  have hr : exp (2*log x)=x^2 := by
    rw [show 2*log x=log (x^2) by rw [Real.log_pow];norm_num,exp_log (sq_pos_of_ne_zero hx)]
  rw [hr] at hh
  have hd : |x^2-1| ≤ 1/4 := by linarith only [ht,hh]
  have he := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at he
  linarith only [he]

lemma rigid {S : Subring (ι → ℝ)} (d : Fintype.card ι ≤ 5)
    (hs : IntegralTrace S) (v : ι → ℝ) (hv : v ∈ S)
    (hp : ∀ i, v i ≠ 0) (hh : ∀ i, |log (v i)| ≤ 1/100) :
    ∀ i, log (v i)=0 := by
  obtain ⟨n,hn⟩ := hs _ (S.pow_mem (S.sub_mem (S.pow_mem hv 2) S.one_mem) 2)
  simp only [Pi.sub_apply,Pi.pow_apply,Pi.one_apply] at hn
  have hsum : ∑ i, (v i^2-1)^2 ≤ ∑ _i : ι, (1:ℝ)/16 :=
    Finset.sum_le_sum fun i _ => close_one (hp i) (hh i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hn] at hsum
  have hcard : (Fintype.card ι:ℝ) ≤ 5 := by exact_mod_cast d
  have hn' : (n:ℝ)<1 := (hsum.trans (mul_le_mul_of_nonneg_right hcard (by norm_num))).trans_lt (by norm_num)
  have hn0 : (n:ℝ) ≤ 0 := by
    have : n < 1 := by exact_mod_cast hn'
    exact_mod_cast (show n ≤ 0 by omega)
  intro i
  have hl : (v i^2-1)^2 ≤ ∑ j, (v j^2-1)^2 := Finset.single_le_sum
    (f:=fun j => (v j^2-1)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hn] at hl
  have he : v i^2=1 := by nlinarith only [hl,hn0]
  have ht := Real.log_pow (v i) 2
  rw [he,Real.log_one] at ht
  norm_num only [Nat.cast_ofNat] at ht
  linarith only [ht]


variable {κ : Type} [Fintype κ]

omit [Fintype ι] in
lemma UnitAt.power {S : Subring (ι → ℝ)} {a : ι → ℝ} (h : UnitAt S a)
    (z : ℤ) : (fun i => a i^z) ∈ S := by
  cases z with
  | ofNat n =>
    exact S.pow_mem h.1 n
  | negSucc n =>
    convert! S.pow_mem h.2.1 (n+1) using 1
    ext i
    simp [zpow_negSucc,inv_pow]

lemma force_relation {S : Subring (ι → ℝ)} (hs : IntegralTrace S)
    (d : Fintype.card ι ≤ 5) (r : Fintype.card κ ≤ 4)
    (b : ι → ℝ) (w : κ → ι → ℝ) (hb : UnitAt S b) (hw : ∀ j, UnitAt S (w j))
    (hw' : ∀ j i, |log (w j i)| ≤ 50)
    (t : κ → ℝ) (ht : ∀ i, log (b i)=∑ j, t j*log (w j i)) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 10^20 ∧ ∃ c : κ → ℤ,
      (∀ j, |(c j:ℝ)| ≤ 10^20*|t j|+1) ∧
      ∀ i, (h:ℝ)*log (b i)=∑ j, (c j:ℝ)*log (w j i) := by
  obtain ⟨h,hp,hh,c,hc⟩ := simultaneous r t
  let q : ι → ℝ := ∏ j, fun i => w j i^(-c j)
  let v := b^h*q
  have hv : v ∈ S := S.mul_mem (S.pow_mem hb.1 h)
    (S.prod_mem (fun j _ => (hw j).power (-c j)))
  have hq (i : ι) : q i≠0 := by
    simp only [q,Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ ((hw j).2.2 i)
  have hn (i : ι) : v i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hb.2.2 i)) (hq i)
  have he (i : ι) : log (v i)=(h:ℝ)*log (b i)-∑ j, (c j:ℝ)*log (w j i) := by
    change log ((b i)^h*q i)=_
    rw [Real.log_mul (pow_ne_zero _ (hb.2.2 i)) (hq i),Real.log_pow]
    simp only [q,Finset.prod_apply]
    rw [Real.log_prod (fun j _ => zpow_ne_zero _ ((hw j).2.2 i))]
    simp only [Real.log_zpow,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  have hl (i : ι) : |log (v i)| ≤ 1/100 := by
    rw [he,ht,Finset.mul_sum,← Finset.sum_sub_distrib]
    have hs (j : κ) (_ : j ∈ Finset.univ) :
        |(h:ℝ)*(t j*log (w j i))-(c j:ℝ)*log (w j i)| ≤ 1/100000*50 := by
      rw [← mul_assoc,← sub_mul,abs_mul]
      exact mul_le_mul (hc j) (hw' j i) (abs_nonneg _) (by norm_num)
    apply le_trans (sum_size _ _ _ hs)
    rw [Finset.card_univ]
    have hcard : (Fintype.card κ:ℝ) ≤ 4 := by exact_mod_cast r
    exact (mul_le_mul_of_nonneg_right hcard (by norm_num : (0:ℝ) ≤ 1/100000*50)).trans (by norm_num)
  have hh' := rigid d hs v hv hn hl
  refine ⟨h,hp,hh,c,?_,fun i => sub_eq_zero.mp ((he i).symm.trans (hh' i))⟩
  intro j
  have he' := (abs_sub_abs_le_abs_sub ((c j:ℝ)) ((h:ℝ)*t j))
  rw [abs_sub_comm (c j:ℝ) ((h:ℝ)*t j),abs_mul,abs_of_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h)] at he'
  have hh₁ := mul_le_mul_of_nonneg_right (by exact_mod_cast hh : (h:ℝ) ≤ 10^20) (abs_nonneg (t j))
  linarith only [hc j,he',hh₁]

end Approximation

/-! ## Specialization to algebraic integers

Only elements all of whose images are real are needed. The norm
argument itself is in the full complex embedding set.
-/
section NumberFields

variable (K : Type) [Field K] [CharZero K]

abbrev Emb (K : Type) [Field K] [CharZero K] := K →ₐ[ℚ] ℂ

def images : Subring (Emb K → ℝ) where
  carrier := {v | ∃ x : K, IsIntegral ℤ x ∧ ∀ σ : Emb K, σ x=(v σ:ℂ)}
  zero_mem' := ⟨0,isIntegral_zero,by simp⟩
  one_mem' := ⟨1,isIntegral_one,by simp⟩
  add_mem' := by
    rintro a b ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x+y,hx.add hy,fun σ => by simp [he,hf]⟩
  mul_mem' := by
    rintro a b ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x*y,hx.mul hy,fun σ => by simp [he,hf]⟩
  neg_mem' := by
    rintro a ⟨x,hx,he⟩
    exact ⟨-x,hx.neg,fun σ => by simp [he]⟩

variable [FiniteDimensional ℚ K]
open scoped Classical

lemma images_discrete : DiscreteNorm (images K) := by
  rintro a ⟨x,hx,he⟩ ha
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply ha
    ext σ
    simpa using (he σ).symm
  have hint : IsIntegral ℤ (Algebra.norm ℚ x) := Algebra.isIntegral_norm ℚ hx
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact Algebra.norm_ne_zero_iff.mpr hx0 hz.symm
  have hprod : (z:ℂ) = ∏ σ : Emb K, (a σ:ℂ) := by
    have hh := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    rw [← hz,← IsScalarTower.algebraMap_apply] at hh
    simpa [he] using hh
  have hn := congrArg (fun u : ℂ => ‖u‖) hprod
  simp only [Complex.norm_intCast,norm_prod,Complex.norm_real,Real.norm_eq_abs] at hn
  have h : (1:ℤ) ≤ |z| := by have := abs_pos.mpr hz0;omega
  rw [← hn]
  exact_mod_cast h

end NumberFields


namespace Fifth
open scoped Classical

abbrev Vec := Fin 5 → ℝ
structure Frame (r : Vec) : Prop where
  root : ∀ i, f (r i)=0
  inj : Function.Injective r

variable {r : Vec}

def realEmb (h : Frame r) (i : Fin 5) : K →ₐ[ℚ] ℝ := evalAt (r i) (h.root i)
def mapEmb (h : Frame r) (i : Fin 5) : Emb K :=
  Complex.ofRealHom.toRatAlgHom.comp (realEmb h i)

lemma project (h : Frame r) (i : Fin 5) : realEmb h i theta=r i := eval_theta _ _

lemma complexValue (h : Frame r) (i : Fin 5) (x : K) :
    mapEmb h i x=(realEmb h i x:ℂ) := rfl

lemma real_inj (h : Frame r) : Function.Injective (realEmb h) := by
  intro i j he
  apply h.inj
  rw [← project h i,← project h j,he]

lemma all_maps (h : Frame r) : Function.Bijective (mapEmb h) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,?_⟩
  · intro i j he
    have hh : mapEmb h i theta=mapEmb h j theta := by rw [he]
    rw [complexValue,complexValue,project,project] at hh
    exact h.inj (Complex.ofReal_injective hh)
  rw [Fintype.card_fin,AlgHom.card,rank]

def asOrder (h : Frame r) : Subring Vec where
  carrier := {v | ∃ x : K, IsIntegral ℤ x ∧ ∀ i, realEmb h i x=v i}
  zero_mem' := ⟨0,isIntegral_zero,by simp⟩
  one_mem' := ⟨1,isIntegral_one,by simp⟩
  add_mem' := by
    rintro u v ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x+y,hx.add hy,fun i => by simp [he,hf]⟩
  mul_mem' := by
    rintro u v ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x*y,hx.mul hy,fun i => by simp [he,hf]⟩
  neg_mem' := by
    rintro u ⟨x,hx,he⟩
    exact ⟨-x,hx.neg,fun i => by simp [he]⟩

lemma trace_ok (h : Frame r) : IntegralTrace (asOrder h) := by
  rintro v ⟨x,hx,he⟩
  have hi : IsIntegral ℤ (Algebra.trace ℚ K x) := Algebra.isIntegral_trace hx
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  let e := Equiv.ofBijective (mapEmb h) (all_maps h)
  have hs : ∑ i, mapEmb h i x=algebraMap ℚ ℂ (Algebra.trace ℚ K x) := by
    rw [trace_eq_sum_embeddings ℂ]
    exact e.sum_comp (fun σ : Emb K => σ x)
  rw [← hw,← IsScalarTower.algebraMap_apply] at hs
  refine ⟨w,Complex.ofReal_injective ?_⟩
  simpa [complexValue,he] using hs

lemma unit_at (h : Frame r) (z : K) (hz : UnitInt z) {u : Vec}
    (he : ∀ i, realEmb h i z=u i) : UnitAt (asOrder h) u := by
  refine ⟨⟨z,hz.1,he⟩,⟨z⁻¹,hz.2.1,fun i => ?_⟩,fun i => ?_⟩
  · simp [he]
  rw [← he]
  intro h0
  exact hz.2.2 ((realEmb h i).injective (h0.trans (map_zero _).symm))

lemma prod_formula (h : Frame r) (z : K) :
    ((∏ i, realEmb h i z:ℝ):ℂ)=algebraMap ℚ ℂ (Algebra.norm ℚ z) := by
  let e := Equiv.ofBijective (mapEmb h) (all_maps h)
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ]
  rw [Complex.ofReal_prod]
  change ∏ i, mapEmb h i z=_
  exact e.prod_comp (fun σ : Emb K => σ z)

end Fifth


namespace Fifth
open scoped Classical
variable {r : Vec}

lemma norm_unit (z : K) (hz : UnitInt z) :
    ∃ n : ℤ, |n|=1 ∧ algebraMap ℤ ℚ n=Algebra.norm ℚ z := by
  have ha : IsIntegral ℤ (Algebra.norm ℚ z) := Algebra.isIntegral_norm ℚ hz.1
  have hb : IsIntegral ℤ (Algebra.norm ℚ z⁻¹) := Algebra.isIntegral_norm ℚ hz.2.1
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hb
  have he : n*m=1 := by
    apply FaithfulSMul.algebraMap_injective ℤ ℚ
    rw [map_mul,map_one,hn,hm,← map_mul,mul_inv_cancel₀ hz.2.2,map_one]
  exact ⟨n,Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one ⟨m,he.symm⟩),hn⟩

lemma volume (h : Frame r) (z : K) (hz : UnitInt z) :
    ∏ i, |realEmb h i z|=1 := by
  obtain ⟨n,hn,he⟩ := norm_unit z hz
  have hp := prod_formula h z
  rw [← he,← IsScalarTower.algebraMap_apply] at hp
  have hh : ∏ i, realEmb h i z=(n:ℝ) := Complex.ofReal_injective (by simpa using hp)
  rw [← Finset.abs_prod,hh]
  exact_mod_cast hn

lemma log_zero (h : Frame r) (z : K) (hz : UnitInt z) :
    ∑ i, log (realEmb h i z)=0 := by
  have hp : ∀ i, realEmb h i z≠0 :=
    (unit_at h z hz (u:=fun i => realEmb h i z) (fun _ => rfl)).2.2
  have ht := congrArg Real.log (volume h z hz)
  rw [Real.log_prod (fun i _ => abs_ne_zero.mpr (hp i)),Real.log_one] at ht
  simpa only [Real.log_abs] using ht

def beta (r : Vec) (u v : ℤ) : Vec := fun i => (u:ℝ)-v*r i
def units (r : Vec) (j : Fin 4) : Vec := fun i => W (r i) j

lemma beta_image (h : Frame r) (u v : ℤ) (i : Fin 5) :
    realEmb h i ((u:K)-v*theta)=beta r u v i := by
  simp [beta,project]

lemma unit_image (h : Frame r) (j : Fin 4) (i : Fin 5) :
    realEmb h i (W theta j)=units r j i := by
  have hh := map_W (realEmb h i).toRingHom theta j
  change realEmb h i (W theta j)=W (realEmb h i theta) j at hh
  rw [project] at hh
  exact hh

lemma log_sum (h : Frame r) (j : Fin 4) : ∑ i, log (units r j i)=0 := by
  simpa only [unit_image] using log_zero h _ (all_units theta theta_root j)

end Fifth


namespace Fifth
open scoped Classical

def logs (r : Vec) (i : Fin 5) (j : Fin 4) := log (W (r i) j)
def ratlog (r : Vec) (i j : Fin 5) (k : Fin 4) := logs r i k-logs r j k
def combine (r : Vec) (t : Fin 4 → ℝ) (i : Fin 5) := ∑ j, t j*logs r i j
def Independent (r : Vec) := ∀ t, (∀ i, combine r t i=0) → ∀ j, t j=0

variable {r : Vec}

lemma combine_centre (h : Frame r) (t : Fin 4 → ℝ) :
    ∑ i, combine r t i=0 := by
  unfold combine
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.mul_sum]
  have hh : ∑ i, logs r i j=0 := log_sum h j
  rw [hh,mul_zero]

lemma free (h : Frame r) (hs : Independent r) (y z : Fin 5) (hne : y≠z) :
    Many.Free (ratlog r y z) := by
  intro b hb
  let α : K := ∏ j, (W theta j)^(b j)
  let t : Fin 4 → ℝ := fun j => b j
  have hh (i : Fin 5) : realEmb h i α=∏ j, (units r j i)^(b j) := by
    simp only [α,map_prod,map_zpow₀,unit_image]
  have hn (i : Fin 5) (j : Fin 4) : units r j i≠0 :=
    (all_units (r i) (h.root i) j).2.2
  have hα (i : Fin 5) : realEmb h i α≠0 := by
    rw [hh]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hn i j)
  have hl (i : Fin 5) : log (realEmb h i α)=combine r t i := by
    rw [hh,Real.log_prod (fun j _ => zpow_ne_zero _ (hn i j))]
    simp only [Real.log_zpow,combine,t,logs,units]
  have he : log (realEmb h y α)=log (realEmb h z α) := by
    rw [hl,hl]
    simp only [Many.form,ratlog,mul_sub,Finset.sum_sub_distrib] at hb
    exact sub_eq_zero.mp hb
  have he' : realEmb h y (α^2)=realEmb h z (α^2) := by
    have hx : |realEmb h y α|=|realEmb h z α| := by
      rw [← Real.exp_log (abs_pos.mpr (hα y)),← Real.exp_log (abs_pos.mpr (hα z)),
        Real.log_abs,Real.log_abs,he]
    rw [map_pow,map_pow,← sq_abs,hx,sq_abs]
  have heq (i : Fin 5) : combine r t i=combine r t y := by
    have h₀ := common _ _ ((real_inj h).ne hne) _ he' (realEmb h i) (realEmb h y)
    rw [map_pow,map_pow] at h₀
    have hu := congrArg Real.log h₀
    rw [Real.log_pow,Real.log_pow,hl,hl] at hu
    norm_num at hu
    linarith only [hu]
  have hc := combine_centre h t
  have hsum : ∑ i, combine r t i=∑ _i : Fin 5, combine r t y :=
    Finset.sum_congr rfl (fun i _ => heq i)
  rw [hsum] at hc
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  have hzero : combine r t y=0 := (mul_eq_zero.mp hc).resolve_left (by norm_num)
  intro j
  exact_mod_cast (show (b j:ℝ)=0 from hs t (fun i => (heq i).trans hzero) j)

end Fifth


/-! ## Working in the field generated by two real roots -/

section Pair
open IntermediateField
open scoped Classical

abbrev PairField (x y : ℝ) := IntermediateField.adjoin ℚ ({x,y} : Set ℝ)

def chosen (x y : ℝ) : Emb (PairField x y) :=
  Complex.ofRealHom.toRatAlgHom.comp (PairField x y).val

lemma chosen_val (x y : ℝ) (z : PairField x y) : chosen x y z = ((z:ℝ):ℂ) := rfl

lemma pair_card (x y : ℝ) [FiniteDimensional ℚ (PairField x y)]
    (s : Finset ℂ) (hs : s.card ≤ 5)
    (h₁ : ∀ τ : Emb (PairField x y), τ (AdjoinPair.gen₁ ℚ x y) ∈ s)
    (h₂ : ∀ τ : Emb (PairField x y), τ (AdjoinPair.gen₂ ℚ x y) ∈ s) :
    Fintype.card (Emb (PairField x y)) ≤ 25 := by
  let f : Emb (PairField x y) → s × s := fun τ =>
    (⟨_,h₁ τ⟩,⟨_,h₂ τ⟩)
  have hf : Function.Injective f := by
    intro σ τ he
    have ha : σ (AdjoinPair.gen₁ ℚ x y)=τ (AdjoinPair.gen₁ ℚ x y) :=
      congrArg (fun t : s × s => t.1.val) he
    have hb : σ (AdjoinPair.gen₂ ℚ x y)=τ (AdjoinPair.gen₂ ℚ x y) :=
      congrArg (fun t : s × s => t.2.val) he
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h|h
    · subst z
      exact ha
    have h' := Set.mem_singleton_iff.mp h
    subst z
    exact hb
  refine (Fintype.card_le_of_injective f hf).trans ?_
  rw [Fintype.card_prod,Fintype.card_coe]
  nlinarith


variable (K : Type) [Field K] [CharZero K]

lemma image_ratio (x y : K) (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y⁻¹)
    (A B : Emb K → ℝ) (ha : ∀ σ, σ x=(A σ:ℂ)) (hb : ∀ σ, σ y=(B σ:ℂ))
    (hA : ∀ σ, |A σ| ≤ exp 50) (hB : ∀ σ, exp (-50) ≤ |B σ|)
    (s : Emb K) (ha0 : A s ≠ 0) :
    ∃ a ∈ images K, (∀ i, |a i| ≤ exp 100) ∧
      a s=exp (log |A s|-log |B s|) := by
  let v := fun i => A i/B i
  have hv : v ∈ images K := by
    refine ⟨x*y⁻¹,hx.mul hy,fun i => ?_⟩
    simp [ha,hb,v,div_eq_mul_inv]
  have hu (i : Emb K) : |v i| ≤ exp 100 := by
    rw [show v i=A i/B i from rfl,abs_div]
    have hp := (exp_pos _).trans_le (hB i)
    rw [div_le_iff₀ hp]
    exact (hA i).trans (le_trans
      (show exp 50 ≤ exp 100*exp (-50) by rw [← exp_add];norm_num)
      (mul_le_mul_of_nonneg_left (hB i) (exp_pos _).le))
  have he : exp (log |A s|-log |B s|)=|v s| := by
    rw [exp_sub,exp_log (abs_pos.mpr ha0),exp_log ((exp_pos _).trans_le (hB s))]
    exact (abs_div _ _).symm
  rcases abs_choice (v s) with hl|hl
  · exact ⟨v,hv,hu,(he.trans hl).symm⟩
  refine ⟨-v,(images K).neg_mem hv,?_,(he.trans hl).symm⟩
  intro i
  simpa using hu i

end Pair


namespace Fifth
open scoped Classical
open IntermediateField

variable {r : Vec}

lemma ratio_bound {x : ℝ} (hx : x≠0) (h : |log x| ≤ 50) :
    exp (-50) ≤ |x| ∧ |x| ≤ exp 50 := by
  rw [← Real.log_abs] at h
  exact ⟨(Real.le_log_iff_exp_le (abs_pos.mpr hx)).mp (abs_le.mp h).1,
    (Real.log_le_iff_le_exp (abs_pos.mpr hx)).mp (abs_le.mp h).2⟩

lemma all_images (h : Frame r) {A : Type} [Field A] [CharZero A] (x : A) (hx : f x=0)
    (σ : Emb A) : ∃ i, σ x=(r i:ℂ) := by
  obtain ⟨i,hi⟩ := (all_maps h).surjective (σ.comp (evalAt x hx))
  have he : mapEmb h i theta=σ (evalAt x hx theta) := by rw [hi];rfl
  rw [complexValue,project,eval_theta] at he
  exact ⟨i,he.symm⟩

lemma pair_image (h : Frame r) (hb : ∀ i j, |logs r i j| ≤ 50)
    {A : Type} [Field A] [CharZero A] (x : A) (hx : f x=0)
    (j : Fin 4) (σ : Emb A) :
    σ (W x j)=Complex.ofReal (W (σ x).re j) ∧ exp (-50) ≤ |W (σ x).re j| ∧
      |W (σ x).re j| ≤ exp 50 := by
  obtain ⟨i,hi⟩ := all_images h x hx σ
  have hh := map_W σ.toRingHom x j
  change σ (W x j)=W (σ x) j at hh
  rw [hh,hi,Complex.ofReal_re]
  refine ⟨?_,ratio_bound (all_units (r i) (h.root i) j).2.2 (hb i j)⟩
  exact (map_W Complex.ofRealHom (r i) j).symm

set_option maxHeartbeats 1200000 in
lemma separated (h : Frame r) (hb : ∀ i j, |logs r i j| ≤ 50)
    (hs : Independent r) (y z : Fin 5) (hyz : y≠z) {L : ℝ} (hl : 10^560 ≤ L)
    (b : Fin 4 → ℤ) (hc : ∀ j, |(b j:ℝ)| ≤ 10^40*L)
    (hn : Many.form b (ratlog r y z)≠0) : exp (-L) < |Many.form b (ratlog r y z)| := by
  let A := PairField (r y) (r z)
  have hi (i : Fin 5) : IsIntegral ℚ (r i) := by
    rw [← project h i]
    exact (IsIntegral.of_finite ℚ theta).map (realEmb h i)
  let : FiniteDimensional ℚ (PairField (r y) (r z)) :=
    IntermediateField.finiteDimensional_adjoin_pair (hi y) (hi z)
  let X : A := AdjoinPair.gen₁ ℚ (r y) (r z)
  let Y : A := AdjoinPair.gen₂ ℚ (r y) (r z)
  let s := chosen (r y) (r z)
  have hx : s X=(r y:ℂ) := rfl
  have hy : s Y=(r z:ℂ) := rfl
  have root (x : A) (i : Fin 5) (hv : s x=(r i:ℂ)) : f x=0 := by
    apply s.injective
    unfold f
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero]
    change f (s x)=0
    rw [hv]
    have hd := h.root i
    unfold f at hd ⊢
    exact_mod_cast hd
  have hX := root X y hx
  have hY := root Y z hy
  let p : Finset ℂ := Finset.univ.image fun i => (r i:ℂ)
  have hp : p.card ≤ 5 := Finset.card_image_le.trans_eq (by simp)
  have hm (x : A) (hu : f x=0) (σ : Emb A) : σ x ∈ p := by
    obtain ⟨i,he⟩ := all_images h x hu σ
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,he.symm⟩
  have hd := pair_card (r y) (r z) p hp (hm X hX) (hm Y hY)
  have hh (j : Fin 4) : Many.Allowed (images A) s (ratlog r y z j) := by
    have h₁ := pair_image h hb X hX j
    have h₂ := pair_image h hb Y hY j
    have hx0 := abs_pos.mp ((exp_pos _).trans_le (h₁ s).2.1)
    have hu := image_ratio A (W X j) (W Y j) (all_units X hX j).1 (all_units Y hY j).2.1
      (fun σ => W (σ X).re j) (fun σ => W (σ Y).re j)
      (fun σ => (h₁ σ).1) (fun σ => (h₂ σ).1)
      (fun σ => (h₁ σ).2.2) (fun σ => (h₂ σ).2.1) s hx0
    simp only [hx,hy,Complex.ofReal_re,Real.log_abs] at hu
    exact hu
  have hu (j) : |ratlog r y z j| ≤ 100 :=
    (abs_sub _ _).trans ((add_le_add (hb y j) (hb z j)).trans_eq (by norm_num))
  exact Many.four_logs (images_discrete A) hd (free h hs y z hyz) hu hh hl b hc hn

end Fifth


namespace Fifth

def M (x : ℝ) := x^2+x+128
def G (x : ℝ) := 5*x^4+10*x^3-1270*x^2-1275*x+16001
def chord (x y : ℝ) := 511*(x-y)^2/(M x*M y)
def Near (x y : ℝ) := 2*(511*(x-y)^2)<5*M x*M y

lemma M_pos (x : ℝ) : 0 < M x := by
  unfold M
  nlinarith [sq_nonneg (2*x+1)]

set_option maxHeartbeats 1400000 in
lemma chord_poly {x y : ℝ} (hx : f x=0) (hy : f y=0) (hn : x≠y) :
    chord x y^2-5*chord x y+5=0 := by
  have he : (x-y)*((511*(x-y)^2)^2-5*(511*(x-y)^2)*(M x*M y)+5*(M x*M y)^2)=0 := by
    unfold f at hx hy
    unfold M
    linear_combination (norm := (unfold G;ring1)) G y*hx-G x*hy
  have ht := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)
  have hM := mul_pos (M_pos x) (M_pos y)
  have clear (a b : ℝ) (hb : 0<b) (hh : a^2-5*a*b+5*b^2=0) :
      (a/b)^2-5*(a/b)+5=0 := by
    field_simp
    linear_combination hh
  exact clear _ _ hM ht

lemma short_chord {x y : ℝ} (h : Near x y) : chord x y < 5/2 := by
  unfold chord
  rw [div_lt_iff₀ (mul_pos (M_pos x) (M_pos y))]
  unfold Near at h
  linarith only [h]

lemma cross_log {x y z : ℝ} (hx : f x=0) (hy : f y=0) (hz : f z=0)
    (hxy : x≠y) (hxz : x≠z) (ha : Near x y) (hb : Near x z) :
    log (W0 y)-log (W0 z)=10*(log (x-y)-log (x-z)) := by
  have he : chord x y=chord x z := by
    apply mul_left_cancel₀ (show chord x y+chord x z-5 ≠ 0 by
      linarith only [short_chord ha,short_chord hb])
    linear_combination chord_poly hx hy hxy-chord_poly hx hz hxz
  unfold chord at he
  have hm := (div_eq_div_iff (mul_pos (M_pos x) (M_pos y)).ne'
    (mul_pos (M_pos x) (M_pos z)).ne').mp he
  have h₀ : (x-y)^2*M z=(x-z)^2*M y := by
    apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<511) (M_pos x)).ne'
    linear_combination hm
  have hh := congrArg Real.log h₀
  rw [Real.log_mul (pow_ne_zero _ (sub_ne_zero.mpr hxy)) (M_pos z).ne',
    Real.log_mul (pow_ne_zero _ (sub_ne_zero.mpr hxz)) (M_pos y).ne',
    Real.log_pow,Real.log_pow] at hh
  have hw (t : ℝ) (ht : f t=0) :
      log (128*511^5)+log (W0 t)=5*log (M t) := by
    have hn := (unit0 t ht).2.2
    rw [← Real.log_mul (by norm_num) hn,norm_shift t ht,Real.log_pow]
    simp only [M,Nat.cast_ofNat]
  push_cast at hh
  linarith only [hh,hw y hy,hw z hz]

end Fifth

/-! ## Certified fixed-point intervals with integer endpoints -/
namespace Boxes

def scale : ℤ := (10^235)^4

lemma scale_pos : 0 < (scale:ℝ) := by
  have h : 0 < scale := by unfold scale;positivity
  exact_mod_cast h

structure Box where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

def Holds (p : Box) (x : ℝ) : Prop :=
  (p.lo:ℝ) ≤ scale*x ∧ (scale:ℝ)*x ≤ p.hi

def cint (a : ℤ) : Box := ⟨a*scale,a*scale⟩
def plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def minus (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def opp (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def quot (a : Box) (n : ℤ) : Box := ⟨a.lo/n,-((-a.hi)/n)⟩
def magnitude (a : Box) : Box := if 0 ≤ a.lo then a else opp a

def bounds (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def times (a b : Box) := quot (bounds a b) scale

lemma rounded (a b : ℤ) (hb : 0 < b) :
    ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b < ((a/b:ℤ):ℝ)+1 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hp).mpr
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  apply (div_lt_iff₀ hp).mpr
  have h : a < (a/b+1)*b := by
    rw [add_mul,one_mul]
    have he := Int.emod_add_ediv_mul a b
    have hm := Int.emod_lt_of_pos a hb
    omega
  exact_mod_cast h

lemma divide_box {a : Box} {x : ℝ} (h : (a.lo:ℝ) ≤ x ∧ x ≤ a.hi) {b : ℤ} (hb : 0 < b) :
    ((quot a b).lo:ℝ) ≤ x/b ∧ x/b ≤ (quot a b).hi := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  refine ⟨(rounded a.lo b hb).1.trans (div_le_div_of_nonneg_right h.1 hb'.le),?_⟩
  apply (div_le_div_of_nonneg_right h.2 hb'.le).trans
  have hh := (rounded (-a.hi) b hb).1
  rw [Int.cast_neg,neg_div] at hh
  exact (le_neg.mpr hh : (a.hi:ℝ)/b ≤ -(((-a.hi/b:ℤ)):ℝ)).trans_eq (by simp [quot])

lemma const_ok (n : ℤ) : Holds (cint n) (n:ℝ) := by
  simp [Holds,cint,mul_comm]

lemma add {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (plus a b) (x+y) := by
  unfold Holds plus
  simp only [Int.cast_add,mul_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

lemma sub {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (minus a b) (x-y) := by
  unfold Holds minus
  simp only [Int.cast_sub,mul_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

lemma neg {a : Box} {x : ℝ} (ha : Holds a x) : Holds (opp a) (-x) := by
  simp only [Holds,opp,Int.cast_neg,mul_neg,neg_le_neg_iff]
  exact ⟨ha.2,ha.1⟩

lemma abs_box {a : Box} {x : ℝ} (ha : Holds a x) (hs : 0 ≤ a.lo ∨ a.hi ≤ 0) :
    Holds (magnitude a) |x| := by
  unfold magnitude
  split_ifs with h
  · have hp := (by exact_mod_cast h : (0:ℝ) ≤ a.lo).trans ha.1
    rwa [abs_of_nonneg (nonneg_of_mul_nonneg_right hp scale_pos)]
  have h' : a.hi ≤ 0 := hs.resolve_left h
  have hp := ha.2.trans (by exact_mod_cast h' : (a.hi:ℝ) ≤ 0)
  rw [abs_of_nonpos (nonpos_of_mul_nonpos_right hp scale_pos)]
  exact neg ha

lemma div {a : Box} {x : ℝ} (ha : Holds a x) {n : ℤ} (hn : 0 < n) :
    Holds (quot a n) (x/n) := by
  unfold Holds
  rw [← mul_div_assoc]
  exact divide_box ha hn

lemma corners {l u a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d)
    (hl : l ≤ a*c ∧ l ≤ a*d ∧ l ≤ b*c ∧ l ≤ b*d)
    (hu : a*c ≤ u ∧ a*d ≤ u ∧ b*c ≤ u ∧ b*d ≤ u) :
    l ≤ x*y ∧ x*y ≤ u := by
  have line (v : ℝ) (h₁ : l ≤ v*c) (h₂ : l ≤ v*d) (h₃ : v*c ≤ u) (h₄ : v*d ≤ u) :
      l ≤ v*y ∧ v*y ≤ u := by
    rcases le_total 0 v with h|h
    · exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hc h),(mul_le_mul_of_nonneg_left hd h).trans h₄⟩
    exact ⟨h₂.trans (mul_le_mul_of_nonpos_left hd h),(mul_le_mul_of_nonpos_left hc h).trans h₃⟩
  have h₁ := line a hl.1 hl.2.1 hu.1 hu.2.1
  have h₂ := line b hl.2.2.1 hl.2.2.2 hu.2.2.1 hu.2.2.2
  rcases le_total 0 y with h|h
  · exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_right ha h),
      (mul_le_mul_of_nonneg_right hb h).trans h₂.2⟩
  exact ⟨h₂.1.trans (mul_le_mul_of_nonpos_right hb h),
    (mul_le_mul_of_nonpos_right ha h).trans h₁.2⟩

lemma mul {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (times a b) (x*y) := by
  have h : ((bounds a b).lo:ℝ) ≤ scale*x*(scale*y) ∧
      (scale:ℝ)*x*(scale*y) ≤ (bounds a b).hi := by
    apply corners ha.1 ha.2 hb.1 hb.2
    · norm_cast
      simp [bounds]
    norm_cast
    simp [bounds]
  have hd := divide_box h (by exact_mod_cast scale_pos : 0 < scale)
  rw [show (scale:ℝ)*x*(scale*y)/scale = scale*(x*y) by
    have := scale_pos
    field_simp] at hd
  exact hd


/-! ## The odd logarithm series with downward rounding -/

def series (A B : ℤ) : ℕ → ℤ × ℤ
  | 0 => (scale*A/B,0)
  | k+1 => let x := series A B k
           (x.1*A^2/B^2,x.2+x.1/(2*(k:ℤ)+1))

def partialSum (x : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, x^(2*i+1)/(2*(i:ℝ)+1)

lemma series_ok {A B : ℤ} (hb : 0 < B) (x : ℝ) (he : x=(A:ℝ)/B)
    (hx : 0 ≤ x) (hx' : x ≤ 1/3) (n : ℕ) :
    let p := series A B n
    (p.1:ℝ) ≤ scale*x^(2*n+1) ∧ scale*x^(2*n+1) ≤ (p.1:ℝ)+2 ∧
    (p.2:ℝ) ≤ scale*partialSum x n ∧ scale*partialSum x n ≤ (p.2:ℝ)+3*n := by
  have hx2 : x^2 ≤ 1/9 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x+1/3) (by linarith : x-1/3 ≤ 0)]
  induction n with
  | zero =>
    have h := rounded (scale*A) B hb
    rw [Int.cast_mul,mul_div_assoc,← he] at h
    simp only [series,partialSum,Finset.range_zero,Finset.sum_empty,Int.cast_zero,
      Nat.cast_zero,mul_zero,zero_add,pow_one,le_refl,and_true]
    exact ⟨h.1,by linarith only [h.2]⟩
  | succ n ih =>
    let a := (series A B n).1
    let b := (series A B n).2
    have h₁ := rounded (a*A^2) (B^2) (by positivity)
    rw [Int.cast_mul,Int.cast_pow,Int.cast_pow,mul_div_assoc,← div_pow,← he] at h₁
    have h₂ := rounded a (2*(n:ℤ)+1) (by omega)
    rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] at h₂
    have h₃ : (a:ℝ)*x^2 ≤ scale*x^(2*n+1)*x^2 :=
      mul_le_mul_of_nonneg_right ih.1 (sq_nonneg x)
    have h₄ : (scale:ℝ)*x^(2*n+1)*x^2 ≤ ((a:ℝ)+2)*x^2 :=
      mul_le_mul_of_nonneg_right ih.2.1 (sq_nonneg x)
    have hd : 0 < 2*(n:ℝ)+1 := by positivity
    have h₅ := div_le_div_of_nonneg_right ih.1 hd.le
    have h₆ := div_le_div_of_nonneg_right ih.2.1 hd.le
    rw [add_div] at h₆
    have h₇ : (2:ℝ)/(2*n+1) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have hs : partialSum x (n+1) = partialSum x n + x^(2*n+1)/(2*(n:ℝ)+1) :=
      Finset.sum_range_succ _ _
    have hh : series A B (n+1)=(a*A^2/B^2,b+a/(2*(n:ℤ)+1)) := by rw [series]
    dsimp only
    rw [hh,show 2*(n+1)+1=2*n+1+2 by omega,pow_add,← mul_assoc,hs,mul_add,← mul_div_assoc,
      Nat.cast_succ]
    simp only [Int.cast_add]
    refine ⟨h₁.1.trans h₃,?_,?_,?_⟩
    · linarith only [h₁.2,h₄,hx2]
    · exact add_le_add ih.2.2.1 (h₂.1.trans h₅)
    · have hh' : (scale:ℝ)*partialSum x n ≤ (b:ℝ)+3*n := ih.2.2.2
      linarith only [hh',h₂.2,h₆,h₇]

def nearLog (a b : ℤ) : Box :=
  let z := 2*(series (a-b) (a+b) 1000).2
  ⟨z,z+6002⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma tail {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/3) :
    (scale:ℝ)*(x^2001/(1-x^2)) ≤ 1 := by
  have h₂ : x^2 ≤ 1/9 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x+1/3) (by linarith : x-1/3 ≤ 0)]
  have h₃ : (2:ℝ)*scale ≤ 3^2001 := by
    rw [show (2001:ℕ)=200*10+1 by decide,pow_add,pow_mul]
    norm_num [scale]
  have h₄ := pow_le_pow_left₀ hx ht 2001
  rw [div_pow,one_pow] at h₄
  have hh : 2*(scale:ℝ)*x^2001 ≤ 1 := by
    apply le_trans (mul_le_mul h₃ h₄ (pow_nonneg hx _) (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) _))
    rw [mul_one_div,div_self (pow_ne_zero 2001 (by norm_num : (3:ℝ) ≠ 0))]
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-x^2)]
  linarith only [hh,h₂]

set_option maxHeartbeats 1000000 in
lemma near_ok (a b : ℤ) (hb : 0 < b) (ha : b ≤ a) (hu : a ≤ 2*b) :
    Holds (nearLog a b) (log ((a:ℝ)/b)) := by
  let x := ((a-b:ℤ):ℝ)/((a+b:ℤ):ℝ)
  have ha' : (b:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hu' : (a:ℝ) ≤ 2*b := by exact_mod_cast hu
  have hpos : 0 < (a:ℝ)+b := by linarith
  have he : x=((a:ℝ)-b)/(a+b) := by simp [x]
  have hx : 0 ≤ x := by rw [he];exact div_nonneg (sub_nonneg.mpr ha') hpos.le
  have ht : x ≤ 1/3 := by rw [he,div_le_iff₀ hpos];linarith
  have ratio : (1+x)/(1-x)=(a:ℝ)/b := by
    rw [he]
    have hne : 1-((a:ℝ)-b)/(a+b) ≠ 0 := by rw [← he];linarith
    apply (div_eq_div_iff hne hb'.ne').mpr
    field_simp
    ring
  have h := series_ok (A:=a-b) (B:=a+b) (by omega) x rfl hx ht 1000
  have h₁ := Real.sum_range_le_log_div hx (show x<1 by linarith) 1000
  have h₂ := Real.log_div_le_sum_range_add hx (show x<1 by linarith) 1000
  rw [ratio] at h₁ h₂
  change partialSum x 1000 ≤ _ at h₁
  change _ ≤ partialSum x 1000 + x^2001/(1-x^2) at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ scale_pos.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ scale_pos.le
  simp only [nearLog,Holds,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  have hs := h.2.2.2
  norm_num only [Nat.cast_ofNat] at hs
  constructor
  · linarith only [h.2.2.1,h₃]
  · linarith only [hs,h₄,tail hx ht]


/-! ## Integer power-of-two range reduction -/

def ready (a : Box) (p q : ℕ) : Bool :=
  decide (0 < a.lo ∧ a.lo ≤ a.hi ∧
    scale*2^p ≤ a.lo*2^q ∧ a.hi*2^q ≤ 2*(scale*2^p))

def logBox (a : Box) (p q : ℕ) : Box :=
  let l := nearLog (a.lo*2^q) (scale*2^p)
  let u := nearLog (a.hi*2^q) (scale*2^p)
  plus ⟨l.lo,u.hi⟩ (times (cint ((p:ℤ)-q)) (nearLog 2 1))

lemma log_two : Holds (nearLog 2 1) (log 2) := by
  simpa only [Int.cast_ofNat,Int.cast_one,div_one] using near_ok 2 1 (by decide) (by decide) (by decide)

lemma log_ok {a : Box} {x : ℝ} {p q : ℕ} (h : Holds a x) (hc : ready a p q=true) :
    0 < x ∧ Holds (logBox a p q) (log x) := by
  simp only [ready,decide_eq_true_eq] at hc
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hc
  have hscale := scale_pos
  have hs : 0 < scale := by exact_mod_cast hscale
  have hx : 0 < x := pos_of_mul_pos_right
    ((by exact_mod_cast h₀ : (0:ℝ) < a.lo).trans_le h.1) hscale.le
  have h₄ := mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℤ) ≤ 2^q)
  have hp : 0 < scale*2^p := by positivity
  have hl := near_ok _ _ hp h₂ (h₄.trans h₃)
  have hu := near_ok _ _ hp (h₂.trans h₄) h₃
  let y := x*2^q/2^p
  have hlow : (((a.lo*2^q:ℤ):ℝ)/((scale*2^p:ℤ):ℝ)) ≤ y := by
    unfold y
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert! mul_le_mul_of_nonneg_right h.1 (by positivity : (0:ℝ) ≤ 2^q*2^p) using 1 <;> ring
  have hhigh : y ≤ (((a.hi*2^q:ℤ):ℝ)/((scale*2^p:ℤ):ℝ)) := by
    unfold y
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert! mul_le_mul_of_nonneg_right h.2 (by positivity : (0:ℝ) ≤ 2^q*2^p) using 1 <;> ring
  have hp' : 0 < (((a.lo*2^q:ℤ):ℝ)/((scale*2^p:ℤ):ℝ)) := by positivity
  have hn : Holds ⟨(nearLog (a.lo*2^q) (scale*2^p)).lo,
      (nearLog (a.hi*2^q) (scale*2^p)).hi⟩ (log y) :=
    ⟨hl.1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hp' hlow) hscale.le),
     (mul_le_mul_of_nonneg_left (Real.log_le_log (hp'.trans_le hlow) hhigh) hscale.le).trans hu.2⟩
  have hs' : log x=log y+(((p:ℤ)-q:ℤ):ℝ)*log 2 := by
    unfold y
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
    push_cast
    ring
  refine ⟨hx,?_⟩
  rw [hs']
  exact add hn (mul (const_ok _) log_two)

lemma interval {a : Box} {x : ℝ} {l u : ℤ} (h : Holds a x)
    (hl : l*scale ≤ a.lo) (hu : a.hi ≤ u*scale) : (l:ℝ) ≤ x ∧ x ≤ (u:ℝ) := by
  have ht : (l:ℝ)*scale ≤ a.lo := by exact_mod_cast hl
  have hb : (a.hi:ℝ) ≤ (u:ℝ)*scale := by exact_mod_cast hu
  constructor
  · apply le_of_mul_le_mul_left _ scale_pos
    rw [mul_comm _ (l:ℝ)]
    exact ht.trans h.1
  apply le_of_mul_le_mul_left _ scale_pos
  rw [mul_comm _ (u:ℝ)]
  exact h.2.trans hb


def logAbs (a : Box) (e : ℕ × ℕ) := logBox (magnitude a) e.1 e.2
def valid (a : Box) (e : ℕ × ℕ) : Bool :=
  decide (0 ≤ a.lo ∨ a.hi ≤ 0) && ready (magnitude a) e.1 e.2 &&
  decide (-50*scale ≤ (logAbs a e).lo ∧ (logAbs a e).hi ≤ 50*scale)

lemma valid_ok {a : Box} {x : ℝ} {e : ℕ × ℕ} (h : Holds a x) (hv : valid a e=true) :
    Holds (logAbs a e) (log |x|) ∧
    -50 ≤ log |x| ∧ log |x| ≤ 50 ∧ exp (-50) ≤ |x| ∧ |x| ≤ exp 50 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hv
  obtain ⟨ha,hb,hc,hd⟩ := hv
  obtain ⟨hp,ht⟩ := log_ok (abs_box h ha) hb
  have hl : (-50:ℝ) ≤ log |x| ∧ log |x| ≤ 50 := by
    simpa only [Int.cast_ofNat,Int.cast_neg] using interval ht hc hd
  exact ⟨ht,hl.1,hl.2,(le_log_iff_exp_le hp).mp hl.1,(log_le_iff_le_exp hp).mp hl.2⟩


end Boxes


/-! ## A numerical certificate of rank and a coefficient bound -/
namespace Fifth
open scoped Classical

abbrev Four := Fin 4 → ℝ
def RankData (r : Vec) : Prop :=
  ∃ B : Fin 4 → Fin 4 → ℤ, (∀ i j, |B i j| ≤ 100000) ∧
    ∀ i j, |(∑ k : Fin 4, (B i k:ℝ)*logs r k.castSucc j)-
      (if i=j then (100000:ℝ) else 0)| ≤ 1000

variable {r : Vec}

lemma rank_bound (hr : RankData r) (t : Four) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ i : Fin 4, |combine r t i.castSucc| ≤ C) : ∀ j, |t j| ≤ 5*C := by
  obtain ⟨B,hb,ha⟩ := hr
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |t i|) Finset.univ_nonempty
  let X := ∑ k : Fin 4, (B i k:ℝ)*combine r t k.castSucc
  have hu : |X| ≤ 4*(100000*C) := by
    have hh := sum_size Finset.univ (fun k : Fin 4 => (B i k:ℝ)*combine r t k.castSucc)
      (100000*C) (fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (by exact_mod_cast hb i k) (he k) (abs_nonneg _) (by norm_num))
    simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using hh
  let v := fun j => (∑ k : Fin 4, (B i k:ℝ)*logs r k.castSucc j)-
      (if i=j then (100000:ℝ) else 0)
  have hsum : ∑ j, v j*t j=X-100000*t i := by
    unfold v X combine
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,
      ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hl : |X-100000*t i| ≤ 4*(1000*|t i|) := by
    have hh := sum_size Finset.univ (fun j => v j*t j)
      (1000*|t i|) (fun j hj => by
        rw [abs_mul]
        exact mul_le_mul (ha i j) (hmax j hj) (abs_nonneg _) (by norm_num))
    rw [hsum,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at hh
    exact hh
  have hh := abs_sub X (X-100000*t i)
  rw [sub_sub_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<100000)] at hh
  intro j
  exact (hmax j (Finset.mem_univ j)).trans (by linarith only [hu,hl,hh,hc])

lemma independent (hr : RankData r) : Independent r := by
  intro t ht j
  have h := rank_bound hr t (C:=0) le_rfl (by intro i;rw [ht,abs_zero]) j
  simpa using h

def coordinates (r : Vec) : Four →ₗ[ℝ] Four where
  toFun t i := combine r t i.castSucc
  map_add' := by
    intro t u
    ext i
    simp only [Pi.add_apply,combine,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c t
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,combine,mul_assoc,Finset.mul_sum,RingHom.id_apply]

lemma represent (h : Frame r) (hr : RankData r) (x : Vec) (hx : ∑ i, x i=0)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ i, |x i| ≤ C) :
    ∃ t : Four, (∀ i, |t i| ≤ 5*C) ∧ ∀ i, x i=combine r t i := by
  have hi : Function.Injective (coordinates r) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    have h₁ := rank_bound hr t (C:=0) le_rfl (by
      intro i
      change |coordinates r t i| ≤ 0
      simp [ht])
    ext i
    simpa using h₁ i
  obtain ⟨t,ht⟩ := (LinearMap.injective_iff_surjective.mp hi) (fun i => x i.castSucc)
  have he (i : Fin 4) : combine r t i.castSucc=x i.castSucc := congrFun ht i
  refine ⟨t,rank_bound hr t hc (by intro i;rw [he];exact hb _),?_⟩
  have hz := combine_centre h t
  rw [Fin.sum_univ_castSucc] at hx hz
  simp only [he] at hz
  intro i
  refine Fin.lastCases ?_ (fun j => (he j).symm) i
  linarith only [hx,hz]

end Fifth



namespace Fifth
open scoped Classical
variable {r : Vec}

lemma relation (h : Frame r) (hr : RankData r) (hu : ∀ i j, |logs r i j| ≤ 50)
    (u v : ℤ) (he : binary u v=1) (L : ℝ) (hl : 1 ≤ L)
    (hb : ∀ i, |log (beta r u v i)| ≤ 10*L) :
    ∃ k : ℕ, 0<k ∧ k ≤ 10^20 ∧ ∃ m : Fin 4 → ℤ,
      (∀ j, |(m j:ℝ)| ≤ 10^24*L) ∧
      ∀ i, (k:ℝ)*log (beta r u v i)=∑ j, (m j:ℝ)*logs r i j := by
  have hi := beta_unit theta theta_root u v he
  have hz : ∑ i, log (beta r u v i)=0 := by
    simpa only [beta_image] using log_zero h _ hi
  obtain ⟨t,ht,hw⟩ := represent h hr (fun i => log (beta r u v i)) hz
    (by linarith only [hl] : 0 ≤ 10*L) hb
  have ha : UnitAt (asOrder h) (beta r u v) := unit_at h _ hi (beta_image h u v)
  have hs (j) : UnitAt (asOrder h) (units r j) :=
    unit_at h _ (all_units theta theta_root j) (unit_image h j)
  obtain ⟨k,hk,hk',m,hm,hx⟩ := force_relation (trace_ok h) (by decide) (by decide)
    (beta r u v) (units r) ha hs (fun j i => hu i j) t hw
  exact ⟨k,hk,hk',m,fun j => by linarith only [hm j,ht j,hl],hx⟩

lemma close (h : Frame r) (u v : ℤ) (he : binary u v=1) : ∃ i, |beta r u v i| ≤ 1 := by
  have hi := beta_unit theta theta_root u v he
  have hz : ∑ i, log (beta r u v i)=0 := by
    simpa only [beta_image] using log_zero h _ hi
  by_contra! hn
  have hl : 0 < ∑ i, log (beta r u v i) := by
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    rw [← Real.log_abs]
    exact Real.log_pos (hn i)
  exact hl.ne hz.symm

end Fifth


namespace Fifth
open Boxes

def B0 (x : Box) := quot (plus (plus (minus (minus (cint 809143809406)
    (times (cint 80609694800) (x)))
    (times (cint 64546865615) (times (x) x)))
    (times (cint 715127120) (times (times (x) x) x)))
    (times (cint 255440210) (times (times (times (x) x) x) x))) 261121

lemma ok0 {b : Box} {x : ℝ} (h : Holds b x) : Holds (B0 b) (W0 x) := by
  have ht := Boxes.div (Boxes.add (Boxes.add (Boxes.sub (Boxes.sub (const_ok 809143809406)
    (Boxes.mul (const_ok 80609694800) (h)))
    (Boxes.mul (const_ok 64546865615) (Boxes.mul (h) h)))
    (Boxes.mul (const_ok 715127120) (Boxes.mul (Boxes.mul (h) h) h)))
    (Boxes.mul (const_ok 255440210) (Boxes.mul (Boxes.mul (Boxes.mul (h) h) h) h))) (by decide : (0:ℤ)<261121)
  simpa only [B0,W0,show x^4=x*x*x*x by ring,show x^3=x*x*x by ring,
    sq,Int.cast_ofNat] using ht

def B1 (x : Box) := quot (minus (plus (plus (minus (cint (-1254309313))
    (times (cint 286539370) (x)))
    (times (cint 6540176) (times (x) x)))
    (times (cint 1179578) (times (times (x) x) x)))
    (times (cint 927) (times (times (times (x) x) x) x))) 8355872

lemma ok1 {b : Box} {x : ℝ} (h : Holds b x) : Holds (B1 b) (W1 x) := by
  have ht := Boxes.div (Boxes.sub (Boxes.add (Boxes.add (Boxes.sub (const_ok (-1254309313))
    (Boxes.mul (const_ok 286539370) (h)))
    (Boxes.mul (const_ok 6540176) (Boxes.mul (h) h)))
    (Boxes.mul (const_ok 1179578) (Boxes.mul (Boxes.mul (h) h) h)))
    (Boxes.mul (const_ok 927) (Boxes.mul (Boxes.mul (Boxes.mul (h) h) h) h))) (by decide : (0:ℤ)<8355872)
  simpa only [B1,W1,show x^4=x*x*x*x by ring,show x^3=x*x*x by ring,
    sq,Int.cast_ofNat,Int.cast_neg] using ht

def B2 (x : Box) := quot (minus (plus (minus (minus (cint 274621)
    (times (cint 574038) (x)))
    (times (cint 207328) (times (x) x)))
    (times (cint 16774) (times (times (x) x) x)))
    (times (cint 13) (times (times (times (x) x) x) x))) 114464

lemma ok2 {b : Box} {x : ℝ} (h : Holds b x) : Holds (B2 b) (W2 x) := by
  have ht := Boxes.div (Boxes.sub (Boxes.add (Boxes.sub (Boxes.sub (const_ok 274621)
    (Boxes.mul (const_ok 574038) (h)))
    (Boxes.mul (const_ok 207328) (Boxes.mul (h) h)))
    (Boxes.mul (const_ok 16774) (Boxes.mul (Boxes.mul (h) h) h)))
    (Boxes.mul (const_ok 13) (Boxes.mul (Boxes.mul (Boxes.mul (h) h) h) h))) (by decide : (0:ℤ)<114464)
  simpa only [B2,W2,show x^4=x*x*x*x by ring,show x^3=x*x*x by ring,
    sq,Int.cast_ofNat] using ht

def B3 (x : Box) := quot (minus (plus (plus (minus (cint (-99200011))
    (times (cint 863815) (x)))
    (times (cint 9158489) (times (x) x)))
    (times (cint 567843) (times (times (x) x) x)))
    (times (cint 450) (times (times (times (x) x) x) x))) 4177936

lemma ok3 {b : Box} {x : ℝ} (h : Holds b x) : Holds (B3 b) (W3 x) := by
  have ht := Boxes.div (Boxes.sub (Boxes.add (Boxes.add (Boxes.sub (const_ok (-99200011))
    (Boxes.mul (const_ok 863815) (h)))
    (Boxes.mul (const_ok 9158489) (Boxes.mul (h) h)))
    (Boxes.mul (const_ok 567843) (Boxes.mul (Boxes.mul (h) h) h)))
    (Boxes.mul (const_ok 450) (Boxes.mul (Boxes.mul (Boxes.mul (h) h) h) h))) (by decide : (0:ℤ)<4177936)
  simpa only [B3,W3,show x^4=x*x*x*x by ring,show x^3=x*x*x by ring,
    sq,Int.cast_ofNat,Int.cast_neg] using ht

def WI (b : Box) : Fin 4 → Box := ![B0 b,B1 b,B2 b,B3 b]

lemma WI_ok {b : Box} {x : ℝ} (h : Holds b x) (j : Fin 4) : Holds (WI b j) (W x j) := by
  fin_cases j;exact ok0 h;exact ok1 h;exact ok2 h;exact ok3 h

def num (m : ℤ) := m^5-1275*m^4*scale-3830*m^3*scale^2+
  322570*m^2*scale^3+406405*m*scale^4-4047615*scale^5

def contains (b : Box) : Bool :=
  decide (b.lo ≤ b.hi ∧
    ((num b.lo ≤ 0 ∧ 0 ≤ num b.hi) ∨ (num b.hi ≤ 0 ∧ 0 ≤ num b.lo)))

lemma locate (b : Box) (hb : contains b=true) : ∃ x : ℝ, f x=0 ∧ Holds b x := by
  simp only [contains,decide_eq_true_eq] at hb
  have hs := scale_pos
  have hm (m : ℤ) : f ((m:ℝ)/scale)=(num m:ℝ)/(scale:ℝ)^5 := by
    unfold f num
    push_cast
    field_simp
  have lo (m : ℤ) (h : num m ≤ 0) : f ((m:ℝ)/scale) ≤ 0 := by
    rw [hm]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)
  have hi (m : ℤ) (h : 0 ≤ num m) : 0 ≤ f ((m:ℝ)/scale) := by
    rw [hm]
    exact div_nonneg (by exact_mod_cast h) (by positivity)
  have hf : Continuous (f : ℝ → ℝ) := by unfold f;fun_prop
  have hh : (b.lo:ℝ)/scale ≤ (b.hi:ℝ)/scale :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb.1) hs.le
  have hI : (0:ℝ) ∈ (f : ℝ → ℝ) '' Icc ((b.lo:ℝ)/scale) ((b.hi:ℝ)/scale) := by
    rcases hb.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact intermediate_value_Icc hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
    exact intermediate_value_Icc' hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
  obtain ⟨x,⟨hl,hu⟩,hx⟩ := hI
  refine ⟨x,hx,?_⟩
  unfold Holds
  rw [mul_comm (scale:ℝ)]
  exact ⟨(div_le_iff₀ hs).mp hl,(le_div_iff₀ hs).mp hu⟩

def pad (n : ℤ) : Box := ⟨n*10^64,(n+2)*10^64⟩
def covers (u v : Box) := decide (v.lo ≤ u.lo ∧ u.hi ≤ v.hi)

lemma widen {a b : Box} {x : ℝ} (h : Holds a x) (hc : covers a b=true) : Holds b x := by
  rw [covers,decide_eq_true_eq] at hc
  exact ⟨(show (b.lo:ℝ) ≤ a.lo by exact_mod_cast hc.1).trans h.1,
    h.2.trans (by exact_mod_cast hc.2)⟩

def ok (a : Box) (s : ℕ × ℕ) (b : Box) := valid a s && covers (logAbs a s) b

lemma read_log {a b : Box} {x : ℝ} {s : ℕ × ℕ} (h : Holds a x) (hc : ok a s b=true) :
    |log x| ≤ 50 ∧ Holds b (log x) := by
  rw [ok,Bool.and_eq_true] at hc
  obtain ⟨h₁,hl,hu,_⟩ := valid_ok h hc.1
  rw [Real.log_abs] at hl hu h₁
  exact ⟨abs_le.mpr ⟨hl,hu⟩,widen h₁ hc.2⟩

def rootsI : Fin 5 → Box := ![⟨-163495947066072916648772244546984885342549735564969025378094336689476216868566133129740607897947527220017625592663596889288240604834814186083966081342489449608673055093581519252291738907494154404667667948410008862163814083584683987957430807276916699035565073765081004255184647865684437112938549516534617838832173653455895676760293263362675129204556463112176584175376557947515891580221083596276820173615775538228800845445131213996041075493323211649466378121493295023949392634304370459145573724089988640151660401814651864421173324174039917186044831132436272400961104752906005409114220058086838271882413951521176657700476480950841993389449962940456837432540808343593244614767481717669498992412700749535034865707281805052734313429076188476936212839839914771498602332348313033685649801120977186623410955722320602361317544699204212815817685031151668784762376916998471503963157392022390672586595308199113886384470804155378087474975056803791194650851,
    -163495947066072916648772244546984885342549735564969025378094336689476216868566133129740607897947527220017625592663596889288240604834814186083966081342489449608673055093581519252291738907494154404667667948410008862163814083584683987957430807276916699035565073765081004255184647865684437112938549516534617838832173653455895676760293263362675129204556463112176584175376557947515891580221083596276820173615775538228800845445131213996041075493323211649466378121493295023949392634304370459145573724089988640151660401814651864421173324174039917186044831132436272400961104752906005409114220058086838271882413951521176657700476480950841993389449962940456837432540808343593244614767481717669498992412700749535034865707281805052734313429076188476936212839839914771498602332348313033685649801120977186623410955722320602361317544699204212815817685031151668784762376916998471503963157392022390672586595308199113886384470804155378087474975056803791194650850⟩,
    ⟨-42832615495152899630358858007300649631896152246660526758127253252225395731328572707790569730930554218524602767859677567417206030948034227148222805773784304280078737449272227471072000456524641964317294312689529991741855715647009893436267218997354015880961116873727003043145126016020160036292322397745077851873255242476832899852640048762827771215825163241719214253519557672967067911064431290725719557092281128821603320006402164551397868903234705625187579504677231089704908665898350216536007153283445958036523089917180081666009294534947355710277670453505548125568668164360219522905779977061540979237846184700314967314288965655794322217216580375735626488794599053839857328804453624888748428680121158593101267277863184139055704048319745996511458917303428360896581124393287389568518581562086000932827847484727362908389339607797391741581429949442653384403981988343983843775189564765424233236876032952124555707745516833376336061973468798186079481549,
    -42832615495152899630358858007300649631896152246660526758127253252225395731328572707790569730930554218524602767859677567417206030948034227148222805773784304280078737449272227471072000456524641964317294312689529991741855715647009893436267218997354015880961116873727003043145126016020160036292322397745077851873255242476832899852640048762827771215825163241719214253519557672967067911064431290725719557092281128821603320006402164551397868903234705625187579504677231089704908665898350216536007153283445958036523089917180081666009294534947355710277670453505548125568668164360219522905779977061540979237846184700314967314288965655794322217216580375735626488794599053839857328804453624888748428680121158593101267277863184139055704048319745996511458917303428360896581124393287389568518581562086000932827847484727362908389339607797391741581429949442653384403981988343983843775189564765424233236876032952124555707745516833376336061973468798186079481548⟩,
    ⟨30622834728455726519598020095110386256917285036913026635039304798210870822997726347436801134255824173167240252995788076244830810856634313090539582164370294310908518170155941392920404791575180797638035323164539531757124071473612644838113016217719379343035871344251355489479373295852839379238302413606338671465546562557661725078589148472122795400963064003286773043726856460754105959423623193889884979960461641948600469650016056019881877530801266839100289180519758450716152867534345535604658637847333531493651479342577400257304460271126398147374746522057753384712141613961393329202632379321202965309438688977709699548845835743360402033902923817881170453376509375322067673994690001130529816687080788187071467375240661915989518488503268746304532584440445114601087699521582989611996306558366911033232838961973091213488100341604094782150814860964741484117748957311627614032389430060027531764127451869390564174771471530779989294564869599546471301037,
    30622834728455726519598020095110386256917285036913026635039304798210870822997726347436801134255824173167240252995788076244830810856634313090539582164370294310908518170155941392920404791575180797638035323164539531757124071473612644838113016217719379343035871344251355489479373295852839379238302413606338671465546562557661725078589148472122795400963064003286773043726856460754105959423623193889884979960461641948600469650016056019881877530801266839100289180519758450716152867534345535604658637847333531493651479342577400257304460271126398147374746522057753384712141613961393329202632379321202965309438688977709699548845835743360402033902923817881170453376509375322067673994690001130529816687080788187071467375240661915989518488503268746304532584440445114601087699521582989611996306558366911033232838961973091213488100341604094782150814860964741484117748957311627614032389430060027531764127451869390564174771471530779989294564869599546471301038⟩,
    ⟨147709856704609893109396937113087644068118041613660349935635712662209956744548020834184491605102192024282492249312711312339117967409004169155396029180932144785641125144280695697175853938177507552760270400733503075315169903123141589819828394399645035867573904323737445206604505698351621140048550877404769256616066314506005943093201874268245410073078338854962552995730529959797740111569120562903380585970596745669684056469963245701257622052838737041672825313213013949853235377599939865947768290970993585032397495432202015497711696320427172929867897733787534296705230126191588063521206857384997068493064411749261054659553010223443485046613732685136841066079261257661025855437904592428038602432079815131433359385152909617305800181248118882308879937995235402010083549950654436230618180677333920458966565355124944059799093907370444140096221037480101485200894191824240711650847403462296960786620738097765362128839061113251382062784988044521723154207,
    147709856704609893109396937113087644068118041613660349935635712662209956744548020834184491605102192024282492249312711312339117967409004169155396029180932144785641125144280695697175853938177507552760270400733503075315169903123141589819828394399645035867573904323737445206604505698351621140048550877404769256616066314506005943093201874268245410073078338854962552995730529959797740111569120562903380585970596745669684056469963245701257622052838737041672825313213013949853235377599939865947768290970993585032397495432202015497711696320427172929867897733787534296705230126191588063521206857384997068493064411749261054659553010223443485046613732685136841066079261257661025855437904592428038602432079815131433359385152909617305800181248118882308879937995235402010083549950654436230618180677333920458966565355124944059799093907370444140096221037480101485200894191824240711650847403462296960786620738097765362128839061113251382062784988044521723154208⟩,
    ⟨12777995871128160196650136145346087504649410561161056175565546572481280785032348958655909884889520065241092495858214775068121497857517209930986253275770971314792202149228417109633267480634266108018586656537201496246833375824634939646735756615656906299705916414970819206602245894887500136629944018623268587762623816018869060908441142289385134694946340223495646472389438729199931113420292771130209274164776998279432119639331554076826299444812917913393880843132437753713084913055068435274129153948555107481662134516957052530332166462117433701819079857330096532845112401177113243539296160798442179217317757035494520870806366600639832428526149886813174452401879636764450008414139340748999679001973661304809631306224751417658494698807644546844834259234707662615784012207269362997411553895447362356064039398889949929996419690058027065635152079082149479199847715756206587022055110123265490413272723151184082515788605788344723052179598667957909079677153,
    12777995871128160196650136145346087504649410561161056175565546572481280785032348958655909884889520065241092495858214775068121497857517209930986253275770971314792202149228417109633267480634266108018586656537201496246833375824634939646735756615656906299705916414970819206602245894887500136629944018623268587762623816018869060908441142289385134694946340223495646472389438729199931113420292771130209274164776998279432119639331554076826299444812917913393880843132437753713084913055068435274129153948555107481662134516957052530332166462117433701819079857330096532845112401177113243539296160798442179217317757035494520870806366600639832428526149886813174452401879636764450008414139340748999679001973661304809631306224751417658494698807644546844834259234707662615784012207269362997411553895447362356064039398889949929996419690058027065635152079082149479199847715756206587022055110123265490413272723151184082515788605788344723052179598667957909079677154⟩]

def shifts : Fin 5 → Fin 4 → ℕ × ℕ := ![![(0,10),
    (2,0),
    (10,0),
    (5,0)],
    ![(0,17),
    (0,12),
    (4,0),
    (2,0)],
    ![(0,17),
    (7,0),
    (4,0),
    (0,4)],
    ![(0,10),
    (5,0),
    (0,11),
    (9,0)],
    ![(51,0),
    (0,5),
    (0,9),
    (0,14)]]

def gapShifts : Fin 5 → Fin 5 → ℕ × ℕ := ![![(0,0),
    (3,0),
    (4,0),
    (4,0),
    (10,0)],
    ![(3,0),
    (0,0),
    (2,0),
    (4,0),
    (10,0)],
    ![(4,0),
    (2,0),
    (0,0),
    (3,0),
    (10,0)],
    ![(4,0),
    (4,0),
    (3,0),
    (0,0),
    (10,0)],
    ![(10,0),
    (10,0),
    (10,0),
    (10,0),
    (0,0)]]

def starts : Fin 5 → ℤ := ![-17,-5,3,14,1277]

end Fifth


namespace Fifth
open Boxes

def unitGood (B : Fin 5 → Fin 4 → Box) (i : Fin 5) : Prop :=
  ∀ j, ok (WI (rootsI i) j) (shifts i j) (B i j)=true

def gapGood (C : Fin 5 → Fin 5 → Box) (i : Fin 5) : Prop :=
  ∀ j, i ≠ j → ok (minus (rootsI i) (rootsI j)) (gapShifts i j) (C i j)=true

def rootGood (i : Fin 5) : Prop :=
  contains (rootsI i)=true ∧ starts i*scale ≤ (rootsI i).lo ∧
    (rootsI i).hi ≤ (starts i+1)*scale

lemma brackets : ∀ i j : Fin 5, i ≠ j → 3 ≤ |starts i-starts j| := by decide +kernel
lemma startBounds : ∀ i : Fin 5, -17 ≤ starts i ∧ starts i ≤ 1277 := by decide +kernel

lemma make_roots (hr : ∀ i, rootGood i) : ∃ r : Vec, Frame r ∧ (∀ i, Holds (rootsI i) (r i)) ∧
    (∀ i, |r i| ≤ 2000) ∧ ∀ i j, i ≠ j → 2 ≤ |r i-r j| := by
  choose r hf hs using fun i => locate (rootsI i) (hr i).1
  have hc (i) : (starts i:ℝ) ≤ r i ∧ r i ≤ (starts i:ℝ)+1 := by
    simpa only [Int.cast_add,Int.cast_one] using interval (hs i) (hr i).2.1 (hr i).2.2
  have ha (i j) (hne : i≠j) : 2 ≤ |r i-r j| := by
    have hb : (3:ℝ) ≤ |(starts i:ℝ)-starts j| := by exact_mod_cast brackets i j hne
    rcases le_total (starts i:ℝ) (starts j) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hb
      exact le_trans (by linarith only [hb,(hc i).2,(hc j).1]) (neg_le_abs _)
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hb
    exact le_trans (by linarith only [hb,(hc i).1,(hc j).2]) (le_abs_self _)
  refine ⟨r,⟨hf,?_⟩,hs,?_,ha⟩
  · intro i j hij
    by_contra hne
    have hh := ha i j hne
    rw [hij] at hh
    norm_num at hh
  intro i
  have hh : (-17:ℝ) ≤ starts i ∧ (starts i:ℝ) ≤ 1277 := by exact_mod_cast startBounds i
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,(hc i).1,(hc i).2]

lemma units_ok {B : Fin 5 → Fin 4 → Box} (hb : ∀ i, unitGood B i) {r : Vec}
    (hr : ∀ i, Holds (rootsI i) (r i)) (i : Fin 5) (j : Fin 4) :
    |logs r i j| ≤ 50 ∧ Holds (B i j) (logs r i j) := read_log (WI_ok (hr i) j) (hb i j)

lemma gaps_ok {C : Fin 5 → Fin 5 → Box} (hc : ∀ i, gapGood C i) {r : Vec}
    (hr : ∀ i, Holds (rootsI i) (r i)) (i j : Fin 5) (hn : i≠j) :
    Holds (C i j) (log (r i-r j)) := (read_log (Boxes.sub (hr i) (hr j)) (hc i j hn)).2

end Fifth



namespace Fifth
open Boxes

def bounded (a : Box) (n : ℤ) : Bool := decide (-n*scale ≤ a.lo ∧ a.hi ≤ n*scale)

lemma bounded_ok {a : Box} {x : ℝ} {n : ℤ} (h : Holds a x) (hc : bounded a n=true) :
    |x| ≤ (n:ℝ) := by
  rw [bounded,decide_eq_true_eq] at hc
  simpa only [abs_le,Int.cast_neg] using interval h hc.1 hc.2

def sum4 (u : Fin 4 → Box) := plus (plus (plus (u 0) (u 1)) (u 2)) (u 3)

lemma sum4_ok {u : Fin 4 → Box} {x : Four} (h : ∀ i, Holds (u i) (x i)) :
    Holds (sum4 u) (∑ i, x i) := by
  rw [Fin.sum_univ_four]
  exact Boxes.add (Boxes.add (Boxes.add (h 0) (h 1)) (h 2)) (h 3)

def rankOK (P : Fin 4 → Fin 4 → ℤ) (B : Fin 5 → Fin 4 → Box) (i j : Fin 4) :=
  bounded (minus (sum4 (fun k => times (cint (P i k)) (B k.castSucc j)))
    (cint (if i=j then 100000 else 0))) 1000

lemma certify_rank {P : Fin 4 → Fin 4 → ℤ} {B : Fin 5 → Fin 4 → Box} {r : Vec}
    (hp : ∀ i j, |P i j| ≤ 100000) (he : ∀ i j, rankOK P B i j=true)
    (h : ∀ i j, Holds (B i j) (logs r i j)) : RankData r := by
  refine ⟨P,hp,fun i j => ?_⟩
  have hh := bounded_ok (Boxes.sub (sum4_ok
    (u:=fun k => times (cint (P i k)) (B k.castSucc j))
    (x:=fun k => (P i k:ℝ)*logs r k.castSucc j)
    (fun k => Boxes.mul (const_ok _) (h _ _)))
    (const_ok (if i=j then 100000 else 0))) (he i j)
  simpa only [apply_ite (Int.cast : ℤ → ℝ),Int.cast_ofNat,Int.cast_zero] using hh

def normI (b : Box) := plus (plus (times b b) b) (cint 128)

def nearOK (i j : Fin 5) :=
  let x := rootsI i
  let y := rootsI j
  let u := minus x y
  decide ((times (cint 2) (times (cint 511) (times u u))).hi <
    (times (times (cint 5) (normI x)) (normI y)).lo)

lemma certify_near {r : Vec} (h : ∀ i, Holds (rootsI i) (r i))
    {i j : Fin 5} (hc : nearOK i j=true) : Near (r i) (r j) := by
  have hm (k : Fin 5) : Holds (normI (rootsI k)) (M (r k)) := by
    simpa only [M,normI,sq,Int.cast_ofNat] using
      Boxes.add (Boxes.add (Boxes.mul (h k) (h k)) (h k)) (const_ok 128)
  have hh := Boxes.sub (h i) (h j)
  have hl := (Boxes.mul (const_ok 2) (Boxes.mul (const_ok 511) (Boxes.mul hh hh))).2
  have hu := (Boxes.mul (Boxes.mul (const_ok 5) (hm i)) (hm j)).1
  simp only [nearOK,decide_eq_true_eq] at hc
  unfold Near
  apply lt_of_mul_lt_mul_left _ scale_pos.le
  rw [sq]
  simp only [Int.cast_ofNat] at hl hu
  exact hl.trans_lt ((Int.cast_lt.mpr hc).trans_le hu)

end Fifth

namespace Fifth
open Boxes

def unitBoxes : Fin 5 → Fin 4 → Box := ![![pad (-6346729508577535013894213644069418610986500409278331357359784870146949359359028085786006982276367532431571028244864186199524072421090944457907739721821965117632999857686268681403769917269495005279257431375304108889457665651692246930638472726191855867551244251220892897608429912661857283990126104020947009667703279767377548545194435571112738063140901729954553067093430246037147221522348409321022492136599019319759273765088193297396540747108525629825500300761778054047939759586259049255282808962505771694209807034275022354265162682169363707275266725447428225723864418919399444664139864666395861684055544306361163211976619817125066540948311407841569587844293045911138328680463182960668923893702089408933317447818182603772991442789329435350299939248969784521633876689352712546164018993564304642450771914515065476505971276647951303774147649518794231005740700875549044996869807546254),
    pad 1631713307621234034692774965260987184259351666918896474474635019986617485883448876384646375276288277416699522532163876568635806783343325411754240924978050153536342414086732177618782851216887160843621083640178213821533355277446032640497363634440843285779830361225147627269453212417465037897668775870950979303346439557411813381588129063025543617782443302447893987160180786543572270878365979912986574080092268355153614911000285734706432834336637535388970181872557994168758838255611539024256952482166116790336767342826479043592298475440975324506314922505428710022507735640768495859179814468204690112314981647972676646454577696060240720200363214566799884231860249872754782309179797763514402401560057899638755455489455149648435466578419272999292637901915967211984158747782047056398911685291899011908197441522873741457495862687887519557218825846039962214524231450462982423179004908154,
    pad 6954976162951437842719669882005490460948037930281750480179541609252622972514219999234583854040712960061329948329397807130804346945126384778856501150414609683024950709264529732291303325085353293029910961783101230170295213443498216592118449742202741313083930950152528044044696893356287062618753006107600867334052233107239032126434325551040956174873725801003221383482769079502737509420845435138445361186746796531208798621936681432184891199308305004371946300717635440724109324146934460767889723491224374544517147777007428280998562284300211970202124792646124164324720939089830600996430624583294528171715434404494138084948931419567499569349080526939944615761609953411431812249144427407679522528420426080968083615024739800304918172440174508191983623503998059604744755658071364448267016086389087780428800676123500961782113505773906002187712856998970829493292290903214237709330826639324,
    pad 3586020518732577184384241137198531830093899139891506153171978065533395683700004507233130300600384240350045953441041951019416872378180551210737322018564239465009231807591993176879263494584626345511142747830750159385913316734276361129794176763109296208319133968927246140491234411713450018425709311792144154723473313900727922615769821050444496819057485082950183899719836044521530605711689508172754491053133371751040525098395393773311674522802924375717284512663967674163693517723810745672741274336081778264644421197917380442660006969636226525334350289439182985359796320983170279516362204423203226194766598208244052671210721036009045391128013217504178956251603348774647917561863925618900549431338473713461516947846252478373604584071054841595856389179121524257451232200494891219331018681098185345319840239872432291637863896181560739544568488475670444534063175456196025337955720494127],
    ![pad (-11252522717401191711963204488713361463628376968011735108275886778697722629080575221485025083323849067148988662375875514883918924304492233589677857568666608256818224526867865143149485277728414265681263783785127241942073853653060657102825877908450318216035072493206672784519807959573265656604673507304336324541503254872972905809639342767176500443272705664390164166293715433354408549762168746670830507965393786248544635050016477696597778438118046619252512658349075075738712320577475929693226642255219835917520253079329111780557384727436940952028082457377744908087505036898727305627366112516558531289525499940814254383024040912702862093492803330693922903559755319519922507728676848722406588082250483687705881839095241865220376107214767134159126867635471169986532594947778454469212142552577945406383919877668295936526887907966992762748101848525064762678173023235543536166557067058425),
    pad (-7698585777297219446428399170660671952853967964406403915830601125569386873822088544427487913016456698471676992139690764115009653634067677636714521710240206582494901604267453828724443615034637066575860985477709449735546144691442965225784865347398690523785466518667429081885513699539821405498997319489838564602097161138777589956822891005913459791843238054923785856165919702049405768102591252630405829007540008206679472405884223146758998152880154673001403266774738770287736614640996160616689360915688005433203648515317659087846527743900715241652267321460451152074907981176372356389038191783011419888881967763364860248910460740583450964710530585086201458623694602032557400391477984331493211191234056045853884178880960594101827698036925492039758853578851841296211221358076722523401400776496815726994064995879999621858542885012657177116808650971151708666576723923679003563821302337426),
    pad 3039977600078689868176085571752186152255192902716212340023607512899756249340637672262567834639932795206052502750969953387527711566816025729650253312884894593542747645102230614346712443142005738176690610771127578491613621267726869673009628867039883840845311755574998897052270007482929776482438650987840023543371210149155559176919172462260831913399569569039315523707764394435843907838080162178897460707541396865631306650160068849336038759518156066933397594510796049103756383537664155728174215384378872410892843186530622466050131062600767522581468732414424293166656524700781526111678213271843653131923849049739212735371575665241890269169396317859726521388940037367185998781415311647019403170698648262123195549914977833602146101487618233733152355308065125599762217250749486728776802792452989805280878589027460547651384126264518122722681582232094460941327789334138891089354278111384,
    pad 1893447894612953092513560053063411125993288253875505077942761161911982540989067410174550748240359268858280077763158059886590797287104075170114255105869834269764943038046679710540804111219016102415851384837275601672179180371069676126323564353688014788333063498601277434701567736851346971283866454232923202822593274394386900406397878979107176465362781738263609277225208040020377218223653522643388334381170297586212857108429801309618570739343458078607408896117996663182591468912958499775080654080212122551037398163248616865500724580960162825721466506609764520742908767666333661672125356065980977132452132201900423889708063901108748073163397326866533260555888705419990797378421045419789269826385392773669829076939742345327593628578902102927468283205493452905966367867235015200168441847636345073070706572354090288893634817580111124211106162276140855007180303604333000386061825686867],
    ![pad (-11309981316709467692218359627411085989739460138015553575496746692874871180400385314776457722492749457415647336290447373928074019269516120527326271451730183098494594617706971860959243744521704200380028947611937080705458238821879035438715781681412165196175706345934412377812032006754556630599816588144080176006329498298111388432222884033705395489950204660256126948221002430200975784714156442232435790562483776754202348219705319468542624318516463227153779099420308806193042917624542173930969911795880691426205561297341276548941070226988673930867619545102698720460084456431587641339942106529741826388703394968818768919722684209282187588055043174943783170635287788022047529501276729084794441433481186095423891450654491451204000323150544452556402345482346514158805566370163706716422586501889069726312544728362438917116846101861323570539052594370025300450560701115517340553924714734437),
    pad 5496097482059996317377827622241867968573586132530932041035942010142740743199385735849597359306725051918995425647411987822988263951640671586200548029472850745212459745717818898745937299631376013024733385794152094667156963071136195454242869929939300739601687428982921429261180375322706537250979278281753556485427269982591776926449997939893345440766919054829578037986114313164213352484408171844795386671186570691044463646875289690938940502417025166978044614031074627864352599753646346148101353160870821283069660630555683352002170292596007447817319533362477565497731385235724032830217074446612505216398797355161581323020245886404634778413814169432636373106944059470781083606562134401181484200602261986402150821697370550091256844155989127174148640079468733183686674035296320342350299826014301200630541882989077150620233981919362378765658917563565933822563084463211289970024464263111,
    pad 3248258344704126938710454016877240182947140282270980743097992105384705388807710028223733192868434055627938523519823428207800345776324292285010074598258802378281446084976745071891641137159045647505433380869587749799103231665278777728316766600350722833429756703460454940962239684633950720387963631242314762832478046317576419536106171548667135100021228703436954491861804458113047252137336403731036357238434522556996888525889253815219219992452459363857871711000468526110542970575239458257766481926266316035529680352378132619728100688960518112493601168100170432746132099301712868036487755284056434387455048753793696690091630913194639251699079530100209082913807295170917502496012790330379453991441774402622057419687857174766823996308961570975732011025937898763073868761588174739617919960123640167709933017187108440234102147925556804462185808179660862372691997488113308556735595543334,
    pad (-2613097024975117334983273672007138600846938325547355252566697408107437224877417292516243217278822597502506682518701968221971449757065692762343797670745481387622665962671492933887979240785014986764708480052522638797923809378601120822031165836247735645277765005054949230901636357345759570749853712663117765394589473762809642535671900025275202723114211058588139170561003403348424272824396902840942381306678929155297357184830916518633918638002091066391797798650707596297514544107321663016364864524365886373695131055821859958752058926540111742667410105118606604410106749092454068209503729711828285558401439219139086003584083493013704065603607906764365016032301967633094840392652711276240289669429312248185305370515223656363556437849839694485231402265702941593160420421984609070525472439394147404421669554376806419706774994780698970630009524974942309730759086321042810951464792774599)],
    ![pad (-6590139388813369681002233703605596058222880097989120450635724695695195725198795694968114272958754250304986120146512849329299500892635417634401949058300085457930757877138717411236346693717240543043251957000046535824711707206772806950720279098010400341256039559735165504420258592574815851538833307859653395712408697706734951091064583717791196600026948920227051939503287730094603291310762938551443969388540896796278615114598039191787469430729298153906627025023483704141746213802485743418620909101639771790827880642961479772296494991594671562541961996952972829523657835391072760988181013269412675812580545679047394369394283014450548258704063524901558693119070650726381855504671420624157968144019300208565322206379202918174873768791815651483782755571652135204232663829329556387757960031258961431248006162524132370575946153663026750313043806168104054590528870032857807263420326933967),
    pad 3588974322688258038553473814065077018367711198034441070780249345414495514577619316776077581379546551634046074267901471535965181082032419091869293105925969781410528582628284996452766408589860473502309194383647248730863142707610974144886649341765839930067040422387518726076399126880676493524211539353169061112294026720443530854122626428301966531611104856729762609177140848951355081246090365631836071352537483692329082673810199408669597132776621849745675785327708045103045859032721407488782694750689014657664846618081183101014651256309967223898185391104121395055850066735619426606940262221954258965234353232688108163591302076050193810803088301575234582238373990394410545876930896124740047905391803844593118389882388581448581659025021864220779262220425227822993548759897904058747206259630341277545284979072743746311721045280148110626690356285310445659063879447967961895392167663683,
    pad (-7509943316051061116458185444715189975015866479403489532315203202421245984911746144201823673666211095049554516450133362576147633331266119278416846569204742811954907809905034184463368747293831866815564262552041691276687337809007995674491764814590827432897029716920981062404764147217390136336967294097418391954969364810765699029383100472240518478174575331118557523083211150579447475798123879488618258322614351859016033521045528704688829544581862299771578792982119973301097789047834817433330280424177271815078156583390612635345813095784246101188280398075678825491213114868462204299514756191914744972044649601638092190733199782279428722533162908906933811899749164165110094121331321367076577260728171495988262486395967178099613970117475140180386535700160520366017941012955875395744606073366350880963541485578939212303400370766331304052875333738898658703984267890440288904551175760268),
    pad 6784880691408049145257322712245963658387709110092585172281399774861538318076229085250924698892989455430289122195113207940737277369309420750044830586158305671066407556712486673667454198388984579813702311799276136207331448934320581729268420043559435814275043245490918379522229275606252882443947869858811482504543519985514847201593664822658383230362990707657208472498684322096173651078427775261158862321028764273123664112968667264267001814728137374066070585194283968562469983402939124893326269854112287614278013797882086393608607380549641329885727584024801542818780240133640058435774008017084022689415300901830742297309975960456430606542002179476111103592663651524638118020711528746053715077432368273114189479735742615791848771750677511971579981368190150515174668909385082377180015614178245522435262785905990889059857803149123161225620420580521550282946568247179963270576774380454],
    ![pad 35499372931501564099078011463799462122577217613294740491768143037414738894038784317015604061051720307301193147057699924340816516887734716209313817800518841930876576879399823096748845633236854014383802119772414967361701465333404746422900411414064739621018062650097143564360528471564495422733449507329016905927944730645196793878121246089785830596390760974827896121111435839687134847309436536775732760053017479118784872149408029654324412934472333630138419083554645640121441211590762896298100272115246070828763502053906890456060112628189650152712930724880844683795111747640787152619629096982108895174864984895041580884117627953560664481200221438380834355158406804179490221415088181392027921553453059400628412943947118838372241641946456673549611907938439603871204701836624430119556708079290281206395242683069932700725651440139294387374345898581988348725003295259467728980771916273080,
    pad (-3018199335072268944195677230907260218346681033077865670460225249974466869838365384582833402946103182498064030307786571812579598182948738453109560350136664097664429138165382244093042944403486580794802678340268107484007316364750237013842017558747293431663091693928158700721519015081026663173862274016035032298970575121669531205337862425307395798317229159083448778157516246609734936506273264759212203096276314531847688825801551687555972316650129879111287314456601896848420682400983132044451639478037947297867626076145686408762592280446234754569552525511576518501181206435739598907298959353760034405066164472457505884155664917931618344706735100488469380953483697705389011401194843957942723316320067684780140488188253687086446271722504772354461686622958086922453160184899548934095016994439725763089959307704695016530908004874740831832759448723764633029574471437963230724774334497524),
    pad (-5733268791683193533148024025919726821134504635865454030985938025115838625750821555519061207882868715845766458150057826149984770957000583515099982492353563842894236629438471234066288158092572811896470690871774867184324728567495868318953080395002520554461969692267000819654442438255777423152187994240337261754932124763205311810076569089728404710119948742360933875969126781472181193598138121559760920810108364094820960276940475392051320406697058135391636813246780042637310889212003257320500140377692291175861514732525570731430980940077251504088914295085040064746296448223862790845081836947279870719049682606388955319678938215724600367684393465992946408164608121784425219405241208018001802429832677249725074098231607630574274300119279172720481454137840563601562900657453150520917132765599366872456070796759130737364199409197649625319704913671827494103327809835026148450869524533777),
    pad (-9651252079778462087171850230500768013627958178312241150829441594199479317887883710142362530454910367136108470880611250624773497277528354368552610039846898018217916439679666627199542563407612040975987964414779258467500136661065498163354995324109011165649475707964492723813395066825290301403669923220761074656020634517820027688089464826934853791669046470282862478882725003289657202189373903236359306448653504455079689134962945828563328438872428761998966195325540709611240425932386707324783333746040302056264702103226223743017280004605918938274134274955142444511378579690689931414757838794439940458232592092836132854644677404560520005229804817082458304367853738086181992568343788508503244665726922512060230134006513783129490546550794762009673251487102186085431848555130379726154003703518628536404140043755707049884581522130096054351285546357390540093430960986666178043129527786852)]]

def inverseRows : Fin 4 → Fin 4 → ℤ := ![![2027,
    -3969,
    -4942,
    -1867],
    ![3575,
    -7927,
    4649,
    2113],
    ![9772,
    -1233,
    -1183,
    -5276],
    ![10894,
    -1027,
    -8569,
    5967]]

def gap01 := pad 2490419190866626347598424333798393036428939408976379306380582240404431604372749105604628116908262878425668319446628483765032076234153527884940423654081807095327207449952777213284594452021268285750688861715602341138138580675446350176739569411606002803257068962801646722569154344091534240448087635660543851278863617522216585878101312686820363572159362501206205308380289157087004952636875004499723998445136738336991687305496640269047632067384397668365945746424461781551475556397540096733165580186015081389882919229917468999922754808556713765279970403580084020760297607069071085462273551292619759876028647749441195606576876215986057818251556676314039879046443586945506208292500756349765970746993744454495203251725552970465671214674703922672777092714480455597367767048514643521907064696660518309690270787331783288099762723680177936618755199296288530302421934300246613592230902559379
def gap02 := pad 2965885155995402197070667733352989006953015426361657979319514417826880616848989870687494282114096314396234292013464954271889135061377876813928641507639859365341987448080703691727442542811126567524091538351718436265361868955509058095455924468498583390775570479602869698206119495674426383012252635782929444120890973336528535468492287226818590309205420874212397509213656990515595456656607641442072363403064339543092111309595724267619332210079715867974303677771458971740178197170839867181634405849845796289950778933151157308517908237255244839335050271580005343227216082795565371543336948458889384582242618225498161751737704410325301169259872297464566399268578419128964202328803713239078389251188421190271672065988718033350184711031230293983141265332644740943159303341352111352261832975942536207047319076150036507844280428166509943406311099922944401623236418129972587303184649702091
def gap03 := pad 3437869348785011998192280325733538000104673430364301291805616617544848162369148832668328627067495835107300413627858406731766586899065947103221073746982869129398371122137529136699732247891572933257769237412907490753436522117019680944255474726838759876267537158222794385545296837092400460918350963811372122150283053395666179202608117258410010198197746448215305010085428460526232705996946991810171545520458627538884484620106452295294847698858432375299018885211141481945307867553045510232869306119269888253488546998589136986182365760794645076167616026394977932320858744899616859578513057784922299639854903154475299206770544529808465102194970262468788847020200132858530769728464244085142036580134609778957528990416246886653097366467103174090403224323714178838616593595435526385128295623005547036553772932733867162498370422986339625428911978743136526209239601238238540632235088482138
def gap04 := pad 7165608755756901928702545929049675395049498867107026866384985222015677756684685059454691031345819815870686500389986027687505620353376222864839591191000352114096687590579546037274427543117795113757195452071356562068516112574092890529312198343857508586962382477132028357457187987205310348381899937123879174325808416074033555846877371572516596676125709165128011337120804284391159292344035532844380325246977864873724638025439091004139851204643435693305038920614833853137490909614363979332298271623061672064511294743241069223584504544119372875754071721805942979948559285523022531286973072242486502522467696233026779133291043102612410475720859153221515604918259799315447481206877259361209421710564098763328632730029789040824932989590826303443650970271871532983141496726954931980783949759847340970968187043405606151825016658490806651630999974006993841442739566149747740106963800892529
def gap12 := pad 1994094010053433079766009735464226298553643436102657084566886058131639422268613382705583042886624685927260688642070164992177081549311010277998570481090985297241047973950706895329047069296047366240611710091939043956538523358427671325931838516083971870394622753330294774548794134682264305787118587248230534645000995669143201889398467840561097829478432208176047920267531938670622096317694201208582668602548262593547379860034927651933023710243603908633117866558608706336965240593711784265596869902677589416683343803610843580455164054074782742920735121614556971286675603317852265794693327106285163405563862683195435035802269776770345713540883499603818520767344112734415288210419401737353418993015834785846145851441922085722570326638582420952166852091142782633650598080433544104881207945828041801304093505947045944038675241158840709942264704811165423357939934276249784036525411840560
def gap13 := pad 2947290027902646328385381241269143714840485774490960916714006426689770835396994119098426816962747681635558650214757273863327101710725818190044061962298404815479848655219369490525160711845681007217568602171925177448174903316882839927036734208612913641419154334024216396854159032401259623656896223483033190662903055885106643476163626538803633960184566054771743900165399941794506573172964958075190743937579150846005948491613623855374723929757480276356317649452411779776230611453923822189074922789998481831157502394083728043553143556267887351692334453201946264084494683101684073482190432999906032679307907591029990089665802420250685546940521070183553515448653905497652351823642877508968270161279770351080272551288540960508358900024559404209520531485064040292126721769592952192823483267104182960160458136418544116496278759854435479531516558842509473041996369002239091515266362530921
def gap14 := pad 7156241259934139706393405758009649532920495545619347010954393200000764297320752120296798650363795137396176576935178551230338703488762831574415638648180297554360582130873223541323679944541090462960274009849171327766816220570900595264398803259820427637646564555007447303732237738815190751084124505001900220826938398720299817973082209519561336679826337044277238706226872298772680387034984905607908416881734988437512297218014230739985912166277643454760822260310224714202549353993248686160747040911687066093116640663770565066388804318246319523217823725385328015416371641404870064842971444025058189778052460648438887615016993517051806820930949566511792820276401650988239559515618837710586859131027006311999646066321173136163070441098386636712859997836073214199670458336188350843554950078159107223924783020977950623626438519234667593300255529317518713373549585531471645139685586851626
def gap23 := pad 2460332342912215282862106813975002839094193123104918550330902266431892112656791335357274123923134167611660942865006431547639023890496691873526161332127637577129794638923621668520360927697164738504412892770447114568274738003056456341142398397127963657872526046677445502558749071382109286293702607192698827527910451385766997361255943745499628213803007882592359142946574708996602622162834782020521322460233551538773981853576771502414054610982478755167706429891167843496661851271210802893057443218035595829352581047247606781281253027659009681869347167657034179143060323468617720258611837030999748953258358109372121037165245566595577097019757480183054941811412579613769353432819944547178280986838953133760201814713525980427120560480877569219701263297524686111880591192278433913026626197959940198817684877461462300633769416589237311185770509046861494166704349596518356926839085853006
def gap24 := pad 7150495400003312108367890244139877080309387228618965164232307208583049442188771110967655386446905098369510709543721365325923193992260442880650797259873940070192945121789312869542704097861761469490397493466490343890477782054018757430809812882524242939632501169734673344403015334097061653684610196917925835680455774377785969710823855392908447175158587144690642428034143599088023663539786136051747888622025989386946525901045346562791427578237801793970695616203101341157116294288542061736972713957620980542248109841969348589550435768291146225333870016612832634179113699451584031271713844623739860268134671145638436161347129187393874271474725582086806793568848404138027057338358849674348073795903936071227845105165248177564708019504808904873132450051385679782443161193949825618833905683227994791931920535908536325567442699845234512521160454733022659596310817743474264700948822084025
def gap34 := pad 7141267767733318461991743923096057650325860898235947957057391239460853120100708298536480302277581144083344991199821161374528077506221775547190170257352540080066911788634301164291169865473020559980795999508882319374990708418584834527304017706675654139591902946280601096776005119214014491627029216740008535721337874280097815592290356757848750822437104446100761449879818535985413685365194079921338177521783677126072703890488106414700758336281358440896926248188663288128110264192741309915964461609148272054849487382372423481781371313176842090227402194655388519568579943875855199654568957382184821109615196095758156017549276782879862303945283941515516694390782038833923128524456435594860517285532377683365432254173687009384744756990577681830302688639603297914881618012957247596624555656077875292088463618604699462418019170789299106977110358342062859084260749234016863880308748953758

def distBoxes : Fin 5 → Fin 5 → Box := ![![cint 0,
    gap01,
    gap02,
    gap03,
    gap04],
    ![gap01,
    cint 0,
    gap12,
    gap13,
    gap14],
    ![gap02,
    gap12,
    cint 0,
    gap23,
    gap24],
    ![gap03,
    gap13,
    gap23,
    cint 0,
    gap34],
    ![gap04,
    gap14,
    gap24,
    gap34,
    cint 0]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
lemma root_check : ∀ i, rootGood i := by unfold rootGood;decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
lemma rank_check : (∀ i j, |inverseRows i j| ≤ 100000) ∧
    (∀ i j, rankOK inverseRows unitBoxes i j=true) := by decide +kernel

end Fifth


/-! ## Exclusion by five linear combinations and descent modulo two -/
namespace Fifth
open Boxes

abbrev Row := Fin 5 → ℤ
abbrev Mat := Fin 5 → Row
abbrev Weights := Fin 5 → Fin 3 → ℤ
abbrev SmallForms := Fin 3 → Fin 5 → ℝ

def pivot (i j : Fin 5) : ℤ := if i=j then 1 else 0

lemma descend (A : Mat) (hA : ∀ i j, 2 ∣ A i j-pivot i j)
    (z : Row) (hz : ∀ i, ∑ j, A i j*z j=0) : z 4=0 := by
  by_contra hn
  have h (i : Fin 5) : 2 ∣ z i := by
    have ht : (2:ℤ) ∣ ∑ j, (A i j-pivot i j)*z j :=
      Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (hA i j) _)
    simpa [pivot,sub_mul,ite_mul,Finset.sum_sub_distrib,hz] using ht
  choose y hy using h
  have hh (i : Fin 5) : ∑ j, A i j*y j=0 := by
    apply mul_left_cancel₀ (by norm_num : (2:ℤ)≠0)
    rw [mul_zero,← hz i,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hy j,mul_left_comm]
  have h₀ := descend A hA y hh
  exact hn (by rw [hy 4,h₀,mul_zero])
termination_by (z 4).natAbs
decreasing_by have := hy 4;omega

def denom : ℤ := 10^630
def tolerance : ℤ := 10^900
def budget (j : Fin 5) : ℤ := if j=4 then 10^20 else 10^600
def margin (j : Fin 5) : ℤ := if j=4 then 10^594 else 10^22

def Certified (F : SmallForms) : Prop :=
  ∃ (P : Weights) (A : Mat), (∀ i j, 2 ∣ A i j-pivot i j) ∧
    (∀ i k, |P i k| ≤ tolerance) ∧ ∀ i j,
      |(∑ k, (P i k:ℝ)*F k j)-(denom:ℝ)*A i j| ≤ margin j

lemma small_row {F : SmallForms} (hc : Certified F) (z : Row)
    (hb : ∀ j, |(z j:ℝ)| ≤ budget j)
    (hs : ∀ k, |∑ j, F k j*(z j:ℝ)| * tolerance ≤ 1) : z 4=0 := by
  obtain ⟨P,A,hA,hp,he⟩ := hc
  have hd : 10 < (denom:ℝ) := by exact_mod_cast (by decide +kernel : (10:ℤ)<denom)
  have hm : ∀ j, 100*(margin j*budget j) ≤ denom := by decide +kernel
  have hm0 : ∀ j, 0 ≤ margin j := by decide +kernel
  apply descend A hA
  intro i
  let e := fun j => (∑ k, (P i k:ℝ)*F k j)-(denom:ℝ)*A i j
  let w := fun k => ∑ j, F k j*(z j:ℝ)
  have h₁ : |∑ j, e j*(z j:ℝ)| ≤ 5*((denom:ℝ)/100) := by
    have hh := sum_size Finset.univ (fun j => e j*(z j:ℝ)) ((denom:ℝ)/100)
      (fun j _ => by
        rw [abs_mul]
        apply (mul_le_mul (he i j) (hb j) (abs_nonneg _) (by exact_mod_cast hm0 j)).trans
        have hm' : (100:ℝ)*(margin j* (budget j:ℝ)) ≤ denom := by exact_mod_cast hm j
        linarith only [hm'])
    simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using hh
  have h₂ : |∑ k, (P i k:ℝ)*w k| ≤ 3 := by
    have hh := sum_size Finset.univ (fun k => (P i k:ℝ)*w k) 1 (fun k _ => by
      rw [abs_mul,mul_comm]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hp i k : |(P i k:ℝ)| ≤ tolerance)
        (abs_nonneg _)).trans (hs k))
    simpa using hh
  have h₃ : ∑ j, e j*(z j:ℝ)=(∑ k, (P i k:ℝ)*w k)-
      (denom:ℝ)*(∑ j, (A i j:ℝ)*(z j:ℝ)) := by
    simp only [e,w,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  by_contra hn
  have h₄ : (1:ℤ) ≤ |∑ j, A i j*z j| := by have := abs_pos.mpr hn;omega
  have h₅ : (1:ℝ) ≤ |∑ j, (A i j:ℝ)*(z j:ℝ)| := by exact_mod_cast h₄
  have h₆ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ (denom:ℝ) by linarith only [hd])
  have h₇ := abs_sub (∑ k, (P i k:ℝ)*w k) (∑ j, e j*(z j:ℝ))
  rw [h₃,sub_sub_cancel,abs_mul,abs_of_pos (by linarith only [hd] : 0<(denom:ℝ))] at h₇
  rw [h₃] at h₁
  linarith only [h₁,h₂,h₆,h₇,hd]

end Fifth


namespace Fifth
open Boxes

def dotI (p : Fin 3 → ℤ) (q : Fin 3 → Box) : Box :=
  plus (plus (times (cint (p 0)) (q 0)) (times (cint (p 1)) (q 1)))
    (times (cint (p 2)) (q 2))

lemma dot_ok (p : Fin 3 → ℤ) {q : Fin 3 → Box} {x : Fin 3 → ℝ} (h : ∀ j, Holds (q j) (x j)) :
    Holds (dotI p q) (∑ j, (p j:ℝ)*x j) := by
  rw [Fin.sum_univ_three]
  exact Boxes.add (Boxes.add (Boxes.mul (const_ok (p 0)) (h 0))
    (Boxes.mul (const_ok (p 1)) (h 1))) (Boxes.mul (const_ok (p 2)) (h 2))

def nearest (b : Box) := (b.lo+scale*denom/2)/(scale*denom)

abbrev SystemI := Fin 3 → Fin 5 → Box

def dotOK (P : Weights) (E : SystemI) (i j : Fin 5) :=
  let b := dotI (P i) (fun k => E k j)
  let n := nearest b
  decide ((2:ℤ) ∣ n-pivot i j) && bounded (minus b (cint (denom*n))) (margin j)

def checkRows (P : Weights) (E : SystemI) : Prop :=
  (∀ i k, |P i k| ≤ tolerance) ∧ ∀ i j, dotOK P E i j=true

lemma rows_ok {P : Weights} {E : SystemI} (hc : checkRows P E)
    {F : SmallForms} (he : ∀ i j, Holds (E i j) (F i j)) : Certified F := by
  let A := fun i j => nearest (dotI (P i) (fun k => E k j))
  have h (i j) := hc.2 i j
  simp only [dotOK,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨P,A,fun i j => (h i j).1,hc.1,fun i j => ?_⟩
  have hd := dot_ok (P i) (q:=fun k => E k j) (x:=fun k => F k j) (fun k => he k j)
  have hh := bounded_ok (Boxes.sub hd (const_ok (denom*A i j))) (h i j).2
  rw [Int.cast_mul] at hh
  exact hh

def five {α : Type} (s : Fin 4 → α) (x : α) : Fin 5 → α := Fin.lastCases x s

lemma five_first {α : Type} (s : Fin 4 → α) (x : α) (j : Fin 4) :
    five s x j.castSucc=s j := by simp [five]

lemma five_last {α : Type} (s : Fin 4 → α) (x : α) : five s x (Fin.last 4)=x :=
  by simp only [five,Fin.lastCases_last]

def gapLog (r : Vec) (i j : Fin 5) := log (r i-r j)

def system (r : Vec) (x z : Fin 5) (q : Fin 3 → Fin 5) : SmallForms :=
  fun k => five (ratlog r (q k) z) (gapLog r x z-gapLog r x (q k))

def systemI (x z : Fin 5) (q : Fin 3 → Fin 5) : SystemI := fun k =>
  five (fun j => minus (unitBoxes (q k) j) (unitBoxes z j))
    (minus (distBoxes x z) (distBoxes x (q k)))

lemma system_ok {r : Vec} (hu : ∀ i j, Holds (unitBoxes i j) (logs r i j))
    (hg : ∀ i j, i ≠ j → Holds (distBoxes i j) (gapLog r i j))
    (x z : Fin 5) (q : Fin 3 → Fin 5) (hz : x≠z) (hq : ∀ k, x≠q k)
    (i j) : Holds (systemI x z q i j) (system r x z q i j) := by
  unfold systemI system
  refine Fin.lastCases ?_ (fun u => ?_) j
  · rw [five_last,five_last]
    exact Boxes.sub (hg x z hz) (hg x _ (hq i))
  rw [five_first,five_first]
  exact Boxes.sub (hu _ _) (hu _ _)

end Fifth


namespace Fifth
open Boxes

structure Roots (r : Vec) : Prop extends Frame r where
  small : ∀ i, |r i| ≤ 2000
  apart : ∀ i j, i≠j → 2 ≤ |r i-r j|
  bounds : ∀ i j, |logs r i j| ≤ 50
  full : RankData r
  cert : ∀ x, ∃ (z : Fin 5) (q : Fin 3 → Fin 5),
    x≠z ∧ (∀ j, x≠q j) ∧ q 0≠z ∧ Near (r x) (r (q 0)) ∧ Near (r x) (r z) ∧
      Certified (system r x z q)

end Fifth

/-! ## Logarithmic comparison at an isolated conjugate -/

lemma denom_large {Q : ℝ} (hQ : 10^500 < Q) : 1000 ≤ Q :=
  (show (1000:ℝ) ≤ 10^3 by norm_num).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 3 ≤ 500)).trans hQ.le)

lemma log_large_denom {Q : ℝ} (hQ : 10^500 < Q) : 1 ≤ log Q := by
  have h := denom_large hQ
  exact (Real.le_log_iff_exp_le (by linarith only [h])).mpr (by linarith only [exp_one_lt_three,h])

lemma tiny_log {v δ s : ℝ} (hv : 1000 ≤ |v|) (hs : 1 ≤ |s|) (hd : |δ| * |v|^2 ≤ 8) :
    0 < 1+δ/(v*s) ∧ |log (1+δ/(v*s))| * |v|^3 ≤ 16 := by
  let t := δ/(v*s)
  have hv0 : 0 < |v| := by linarith only [hv]
  have hs0 : 0 < |s| := by linarith only [hs]
  have ht : |t| * |v|^3 ≤ 8 := by
    unfold t
    rw [abs_div,abs_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right hd hv0.le
    have h₂ := mul_le_mul_of_nonneg_left hs hv0.le
    linarith only [h₁,h₂]
  have hhalf : |t| ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hv 3) (abs_nonneg t)
    linarith only [h,ht]
  have h₁ := Real.abs_log_sub_add_sum_range_le
    (show |-t|<1 by rw [abs_neg];linarith only [hhalf]) 0
  simp only [Finset.range_zero,Finset.sum_empty,zero_add,sub_neg_eq_add,abs_neg,pow_one] at h₁
  have h₂ : |log (1+t)| ≤ 2*|t| := by
    apply h₁.trans
    rw [div_le_iff₀ (by linarith only [hhalf] : 0 < 1-|t|)]
    nlinarith only [mul_le_mul_of_nonneg_left hhalf (abs_nonneg t)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show (0:ℝ) ≤ |v|^3 by positivity)
  change 0 < 1+t ∧ |log (1+t)| * |v|^3 ≤ 16
  exact ⟨by linarith only [neg_le_abs t,hhalf],by linarith only [h₃,ht]⟩

lemma compare_log {u v x y z : ℝ} (hv : 1000 ≤ |v|)
    (hy : 1 ≤ |x-y|) (hz : 1 ≤ |x-z|) (hne : y≠z)
    (hδ : u-v*x ≠ 0) (he : |u-v*x| * |v|^2 ≤ 8) :
    let L := log (u-v*y)-log (u-v*z)-(log (x-y)-log (x-z))
    L ≠ 0 ∧ |L| * |v|^3 ≤ 32 := by
  let d := u-v*x
  let t (a : ℝ) := 1+d/(v*(x-a))
  have hv0 := abs_pos.mp (show 0 < |v| by linarith only [hv])
  have hy0 := abs_pos.mp (show 0 < |x-y| by linarith only [hy])
  have hz0 := abs_pos.mp (show 0 < |x-z| by linarith only [hz])
  have h₁ := tiny_log hv hy he
  have h₂ := tiny_log hv hz he
  have ht (a : ℝ) (ha : 0 < t a) (hd : x-a ≠ 0) :
      log (u-v*a)=log v+log (x-a)+log (t a) := by
    have h : u-v*a=v*(x-a)*t a := by
      unfold t d
      rw [mul_add,mul_div_cancel₀ _ (mul_ne_zero hv0 hd)]
      ring
    rw [h,Real.log_mul (mul_ne_zero hv0 hd) ha.ne',Real.log_mul hv0 hd]
  dsimp only
  rw [ht y h₁.1 hy0,ht z h₂.1 hz0,show log v+log (x-y)+log (t y)-
    (log v+log (x-z)+log (t z))-(log (x-y)-log (x-z))=log (t y)-log (t z) by ring]
  constructor
  · intro h
    have hh : t y=t z := Real.log_injOn_pos h₁.1 h₂.1 (sub_eq_zero.mp h)
    have heq : d/(v*(x-y))=d/(v*(x-z)) := add_left_cancel hh
    have he' := (div_eq_div_iff (mul_ne_zero hv0 hy0) (mul_ne_zero hv0 hz0)).mp heq
    have hg := mul_left_cancel₀ hv0 (mul_left_cancel₀ hδ he')
    exact hne (by linarith only [hg])
  have hh := mul_le_mul_of_nonneg_right (abs_sub (log (t y)) (log (t z)))
    (show (0:ℝ) ≤ |v|^3 by positivity)
  rw [add_mul] at hh
  exact hh.trans ((add_le_add h₁.2 h₂.2).trans_eq (by norm_num))




namespace Fifth
lemma small_gap {u v a b : ℝ} (hv : 1000 ≤ |v|)
    (ha : |u-v*a| ≤ 1) (hb : 2 ≤ |a-b|) : |v| ≤ |u-v*b| := by
  have h := abs_sub (u-v*b) (u-v*a)
  rw [show u-v*b-(u-v*a)=v*(a-b) by ring,abs_mul] at h
  have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg v)
  linarith only [h,hh,ha,hv]

lemma beta_upper {u v a b : ℝ} (hv : 100000 ≤ |v|)
    (ha : |u-v*a| ≤ 1) (hla : |a| ≤ 2000) (hlb : |b| ≤ 2000) :
    |u-v*b| ≤ |v|^2 := by
  have h := abs_add_le (u-v*a) (v*(a-b))
  rw [show u-v*a+v*(a-b)=u-v*b by ring,abs_mul] at h
  have ht := (abs_sub a b).trans (add_le_add hla hlb)
  have hh := mul_le_mul_of_nonneg_left ht (abs_nonneg v)
  nlinarith only [ha,h,hh,hv,sq_nonneg (|v|-100000)]



variable {r : Vec}

lemma wide_denom {Q : ℝ} (hq : 10^640 < Q) : 100000 ≤ Q ∧ 1 ≤ log Q := by
  have h₁ : (10:ℝ)^500 < Q :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) (by decide : 500 ≤ 640)).trans_lt hq
  exact ⟨(show (100000:ℝ) ≤ 10^5 by norm_num).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) (by decide : 5 ≤ 500)).trans h₁.le),
    log_large_denom h₁⟩

lemma log_size (h : Roots r) (u v : ℤ) (he : binary u v=1)
    (hq : 10^640 < |(v:ℝ)|) (x : Fin 5) (hx : |beta r u v x| ≤ 1) :
    ∀ i, |log (beta r u v i)| ≤ 10*log |(v:ℝ)| := by
  obtain ⟨hv,hl⟩ := wide_denom hq
  have hu := beta_unit theta theta_root u v he
  have hh := unit_at h.toFrame _ hu (beta_image h.toFrame u v)
  have ht : ∑ i, log (beta r u v i)=0 := by
    simpa only [beta_image] using log_zero h.toFrame _ hu
  have hi (i : Fin 5) : log (beta r u v i) ≤ 2*log |(v:ℝ)| := by
    have hb : |beta r u v i| ≤ |(v:ℝ)|^2 :=
      beta_upper (u:=u) (v:=v) hv hx (h.small x) (h.small i)
    have hz := Real.log_le_log (abs_pos.mpr (hh.2.2 i)) hb
    rw [Real.log_abs,Real.log_pow,Nat.cast_ofNat] at hz
    exact hz
  intro i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at ht
  have hs := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5)).erase i)
    (fun j _ => hi j)
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [show (5:ℕ)-1=4 by decide,Nat.cast_ofNat] at hs
  exact abs_le.mpr ⟨by linarith only [hs,ht,hl],by linarith only [hi i,hl]⟩

lemma isolated (h : Roots r) (u v : ℤ) (he : binary u v=1)
    (hq : 10^640 < |(v:ℝ)|) (x : Fin 5) (hx : |beta r u v x| ≤ 1) :
    beta r u v x ≠ 0 ∧ |beta r u v x| * |(v:ℝ)|^2 ≤ 8 := by
  have hu := beta_unit theta theta_root u v he
  have hh := unit_at h.toFrame _ hu (beta_image h.toFrame u v)
  have hp : ∏ i, |beta r u v i|=1 := by
    simpa only [beta_image] using volume h.toFrame _ hu
  have hq0 : 1000 ≤ |(v:ℝ)| := (by norm_num : (1000:ℝ) ≤ 100000).trans (wide_denom hq).1
  refine ⟨hh.2.2 x,?_⟩
  have hd (j) (hj : j ∈ (Finset.univ : Finset (Fin 5)).erase x) :
      |(v:ℝ)| ≤ |beta r u v j| :=
    small_gap (u:=u) (v:=v) hq0 hx (h.apart x j (Finset.mem_erase.mp hj).1.symm)
  have hb := Finset.prod_le_prod (fun _ _ => abs_nonneg _) hd
  rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ,Fintype.card_fin] at hb
  have hs := (pow_le_pow_right₀ (show 1 ≤ |(v:ℝ)| by linarith only [hq0])
    (by decide : 2 ≤ 5-1)).trans hb
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)] at hp
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (hp.le.trans (by norm_num))

end Fifth

namespace Fifth
open Boxes

def other : Fin 5 → Fin 5 := ![1,
    2,
    3,
    4,
    0]
def group : Fin 5 → Fin 3 → Fin 5 := ![![4,
    2,
    3],
    ![0,
    3,
    4],
    ![1,
    4,
    0],
    ![2,
    0,
    1],
    ![3,
    1,
    2]]

def P0 : Weights := ![![-259783971257177146791447984069747924418516244628984534632035383425922125119002581908366554590227668775747980535743106928101854380748562488805806469589348338647125663815089287677675294750779168248373511943796348156008439825672564558614431075849466323043216112657308761595613464618336054054665244874856688066228247090120926682165450641773623515179255728050134760766982440741445579597311951796614770459765714245128726935479478173658008155964815601019931389006420368502791096727116922609523236258921035757596548266194829329384287799989951738716139314597155651958931227244827999293823023238203157013021069607610282063001687353486052674244657239186843566134371493289364467959663954514057073896147998326739250528430008382951940345962323645190460873928201528893014040149894113137970394159178895558301184823210077080621012873637074781774562516248369490728065,
    -165566554446969505937746756012101318529993614944608578475475217706877738890557288875744528821633024479304932668455012487645779028321168091553984623912773138976839196457982362844142450313181454829513190859675079285390510285670610885299908309372503069026002646669131462216237755208160848579300326511500665552777316218008623999709923030100752220185009246870845353886452940369928276904765619877190024910581107508227577009115436289195165063059946956632941985640367758066789024756739507399893444920181927010684685930006151790407503485495547041895953861655473562592312652480770264552583995917050836184683053840712474243235243688635181387074201689102271387037311913746649708973283314005373164179342121780211006189296449898811030777956544479020307595294028295611968140667970909284883542689029987321362084937043996850744736019657977659309493801066546171925534,
    -1610244957741333143396774646160630594331828802485042138086588700177173173424920709423613863907857167962494058864904201841464067704526571593986813283926536848411818742007035535819882752461891767542664579507249078721394812620472176474465923062982019711013584355038300068894797978718251013721192431106239365804391266429948304136560691464124587760198553061073681629879434847942394851834668878239821048015104328631921145808776547526625128659297499874180511112690208043641581488259910020479507319074465882026610676869257855390198781668638486901071241859603828230396617431328347577694084585048210012999497679745688121565929330914747631581527408824123302396619708719878819379284833275194041593249654220948858110756663291204794544327548328728540017488001181604878136072079207207746439780028857156232792192238169113884491235985993618346769785685740293473723],
    ![-203125856352533560159414408439901379792572312620022034384344581597544109812794543183601349683161029957071653686837803394354460325557468056141469991152805385824059263747720188456469134474496176156583037297832760722745680968781548132140530446254971330421172687875760033447840605307634590464954284787086950985914930371826353184832137197690420128987453199683167091353716250336931083352131199364361588359013656106460912750741663258840317799013021235827866623909381320866565604694600560685038566745615888798400229329306477080395158325012752494858714365020837391130294277656417390638816885598734952060339331859653245166233468811861939945388252130057866150256823775308931015959302355838703479198222370814840175295216246496056732324725569875513583040995717469301838135195090773031659835369607253143645421931895878101696082060154912383265528912492329081676382,
    -1458594832465506177348600319023440627234780369777762224167184025617846103688770044738365869281155333532163181486404944113718104793475910610502446885487748693019334596211844271626130779139591758396286665771811378539314789662760548611060055361401340566650622927104237215999622740517719950968128775699920608443111167657086355391261064205098173037524783638088069634142644498289527036100902799610266278821894708720281549520669872336489484651229133200681967087093880038466820392592928022229773391312360374456869896955214820780246771360107857121089854203383299947874323095938573129277107901427111285032516021391580964318209971904043496059783200936168696600930294278944775043769649864413737570271172316103564394534337616303949168311601746730387903872722460932144922458885477475197110863076298447610708770923225797054883660590526388172755342439675581359119500,
    901725145422874655490953549560313787062322272817659335310432549425065811874542257181707181411190717699156180906159550623976793901460379981763959587540452562769448072993080465959858776054183035954637653553384925401657123794524909284258359354197058728971478722036929980670239997921324113672932815214213698831814332322595392272295796406084443658590312294806751418005299548281221217576180261979813579189266996775774865352081925540641481100747069845195163691200744727567683537878284112799757468366185198815918723481607887501592036649807299646816550432065087718885667296596171900516793091210625120476912002242730388030068798521999666400164866218500492395137182781600003472544025191702584042084878500893793334885668329610870309570952514531806621819109463448981537904256305368229917497683813308221316145211379134249757142989227976830644923486987109438733346],
    ![-169734326802719358823044520703495330778124771901080186197297643546554114920073540593663663703433474202520577229840900810624562669356693040414273589226365108433010199007404396530176748147862663717366462762628789408251781335674794786235486459814224136957750326547941494348520955989304910771603897763545049002515372246498577235880368842846487403025846923928937558978392319548076482819887941264654174747106083033043095464829924609298499809051205207684977245483126277946709710681308638883941302906946987884075951934120718930246052103321107719810832451931705651045797765794336109384192668276045681672054447674997015427416343922576174725155035113845183941913537085375926592730513019531526392309526085481607494442660318493204980975049522971498821059082815415753966573603870810664984240944542100099374717847138380577850201155195688870274066929979556470057797,
    -1569660064754226093558027717018984696290566861830829844694021129351321393845298012033729259926454230970801959500062652764308146091709253893454574595640894840563310622948981320472463937300622360363863508515902065992669009109465780905555023002094388828044541795494212007404612242631351473777488939648267614998374279523758076864119903858861316769165343413896074446670591871843175348808538128428378062222463270326538810780795002591349978336971721231136124602279586392747377479072105806793222945705894598845337985444482778225304065491535238891701773870924740857471571058733512525482736079850667879066541744673967337403171204969050600366151030053694246569703123566490296624575298523604112540299533212460942197691991731733298164395016476381839913108715193274188689646232811083903312697034466953343612653644203844437995059209710615064134515471637119706626846,
    114514329917651651714744041054665079486356102097156742028986117461817729387606093394355010937614694210141570547342784422229611089015350306078274326412621463274947657289550330051809352531979709403221414158668927295987747526816685805819408916730546974185685406832874952887011827103519071741427631069009409332657747524620620283993249633310667637720252806819329921438659966152713107073918175869029507984729635226789722828311841537816286243293593820858008845254205297518293075556572950056949736046002130476055510599648933450743343937828216976460434127523808410766978137015226674327716811778091738558960051550709128507639954023774407503328499624316687698120240901669003679632418603954944653507592725155275187488442260803139731144870875493199540416263405571240602683949600425184407964005318735370211227817856536723700186685417676595501151215057997277377020],
    ![-223091217403527034642816422729560707263821409593980764794473422396967992434729119260407689834110124631718050146023286643660125708200875351770472625338157870834500242066435361700522436498225521345446549470436331137896991393387031954139987724621046774469566983648253570312256249508162388207182482631071817850960586750744404801289697599919774194575036007895354814396078479850694897578219038148502856268454452950528168582247085156764089451771352982669413142225409692175126710613264338512359781472647427587901558152653105747691989491124321216596557433150837969358240683264460652571112481133404262861364607998356649644556028507241857984577296240304310454304045661783753360870154228381715899700933862851144944378977557499681193159725190861826516809131944465014624345728417828416409757193523199225950463847226661102793591767979336151206204522683453830857547,
    -1507196222779730119842270147330912116751969132657672829609964732239567235404215881578416933287056235049593456820757742709821347669033788514159463645949375896706964352425456593312876451727003395385706112180838549890944501041164027162583473668350074149906435083071885228933051949375611269373759650298759978841045873178838481808010775957989666480113980822734409406526463023305747389606001708138377786649228486599096178062782152280252352397819216125722178073781398619953532031051649441283321222776272245557594188417354990323282172193490979475561106396949467794812427140131116411723951413576288781785966302276690803692768608835375860421692606570106548780609853202550395307418213714111203613770468733451217776726364953464985298300094246772988508396868078605461591564437646865906352121659728451749082896215135287237933084678869761901654167392979671425148870,
    997728030344979598876950551719966610557303614333696990260522296616682866825927275256089899025475249783877026262943813457003457394645889525004850535245688523256786309152813774688213253937737154110457730054690354153838618088339371563395092845490140255768200200024637579505694135064814269744850316458896815580792158141520971585422241937011427797844490206338236235559357788220464138612511054045020381264453359067923336291487334011426561103032215964219247486154995205914161431392922016787515234909622827968468361633504961264374667129107254002435111866137646052501350784306352229629418307934294699254996686768064330085358371900962834123977985036161888716028037492131787815426628434878015264770946637901500693215944879703066503456929190957934278057469310406432300126623908013689019517599836307347843266221671193125181482959452123072759173712438626844009768],
    ![-155382727291410312792817613776763267728516299348043771725812228846509899589805122761990389203087212135398994691651354691996709947895472411908585595025223448655049290450511891198783174675523527245793773809462538758479128047748547941674226406233616286986790187540259884572501208384541864092596935946405118266584818147485285182021009268640386755086582943133830376483443869870181305005280630753800632820895321897943139079025887814463245211802784914058662924255841406184295565682980827067012378805449104419058968963325777140579098794260898060950713049698069994281891543896253946243471241638027264114190030388053452251060304415845369756642114055275252415501385995055420249771023869978297713413511312316767268281242318782040426488408715559586242567799751090149604475848341279350542255394917830796874238366941208194723939669497581965832089111838884714034560,
    -70481213012919918485548743966407205126352158227636701351931672633187271557341410672189056234715533936225161144541739137248120128343037294468258478803535030489819369110358020802365072905909236661230458371604300551227551994884382687515522241027143848738256122397449685629927692308351583064213322260431344933298839849939145398618345423669793422726142793671570713939907116885908208777544242287840628649652982755099344049179900968424474155934764439652919312041734850618887754110674279724599935217916332311261209005760681234613599319080739940977960192717894383452511130974442143448999567159530309255132110715844297294336598148487120796059517516199199647295419923509619838990196746829196420364649063683298361597348096057452404433722284102492174945101667487442317217943879859613726328168225159969767468064574223777839631477083125066784641859460408991666656,
    401529431654029294050330770685215332296440518396498898554914309071258250128369992573519469582259278569653562367369263679735272263252064259892192977557339103445271912697284530846768582026334438410127671032883481281492222904052616557872990382388459734100435173588997394861332418575051999277762992549274751562208669275309558279466681588190524937345667272676813336357620003023897491342645625289850740500579877499063668821914121911113985752333920341101913018428370521534530747601755786259649562297649786054697829094657960108237284271297554730213051652357340146577741212837307292914374979081861171664989076144890127885895419314243123736997093926827664293144577281813578677995380225306297290398692104802850854932527769281884904798372947825319108273705749585206395266833058107462906864191590627170613550766367562409430425675583968034966739190198750988155879]]

def P1 : Weights := ![![2757493291190140161252722609530200087386038426095760269926715990621917758483124229161845094009882877796378795468777177312933139087859339178525863322081507670873477649082326925148337373268292335661904928300414974979576169167896620203238558290210215820252954385998368039978338548506485396263042691126123311996962573466735065209778310767711138400509850039091837641663282222659754493115991103337739017788924234006698437265753440545868800023432589781884143596369322282413277244567459423125498754060844011467590016665442322607000365927900969695366107645599818226236841379426794360330513669571227677646282022796954131802450329779021169605977728554506525877230520355487580704357281141204829209074950970122617509601607966571216034930375144731389480854617540750202214767559787893870403197637524049958610404650311848388574846629742750924284027068615746357471782,
    502269954300992119422041742189530164669805276416839883532639722156866872423525627077024488838602418607840409635316702904090115626279488383725350332471838871907494491755153231673552163952869437810985105305674577951904874488184271430659290410489858891543967402827742118378062846607913461036208836930751801568877484920387604503198171583613538873845181900622178759362365144776377405853778800418700973841847897028527797020525379427784031144695729435954667891285975328162396688788247100223430679609524862937906156891228344412275718007687076156981630690397205288542852056088851887940224142286311657559808929218011217422106684352439745598477766680874980378187464384083321199949969326675015736791245414201941794071727990850345196543480622968686488437093509594697449631293368685449699277374935121380722485284314013950406498223751337675775185607180877565611182,
    -155566290905445655911394054546134900763249480487055872727618149961924159760668531650627732820180862927610490271428316391101939007352496251194238297358535336968212115606874326473827967059250726365857720467268798644901254706838365705686120062675083088772487789662900214714400787372783650789363948551028471081191437198913720427283136345067242445538741205780021379786566337941127133273741849534729743335776882951433241771805819252900280360018569106943977817365432659003516184608826087219948646847378960731133292227789190308523214721767987033684626137767699878037933038760028951039889405152605530524728717183529339636832739780446496395709008394234001893868866311969789807955319120943290863223097930846963858483630544332069169141881013874173146111673289998707336152191186736702009791697806462980305294631005063208349555504114784307993151390419675889252897],
    ![2126393894311847592569866028040610365196910430878553376693508813216432349273109492392716920305709087205822213457117921094996146069743648089736422765714039272259354175947671888011114432561658150604585890034489086609148389511370706577076405138484442126660357903988071794529290290335464818380442670082321698322757507016954718640999833851937422004073350803444678874419432285439486000390427418753407793347971021641902688375891474048508895951745475924146107188288201252283539182678029995173637518400416487787429890084615228753054868852233234076019037513008758511113419217814285625515167631924036857187665596127682900720448729343903323316220336055073001060519445463789715873362203630634617042642244146390772201941450717385973727014102460920008099283000273370490872340375603320110260500318067169573281111263877769605184093788822949908951582897265671847808714,
    509414788157271853525574133259663696231216553009085478404422017567888594493846276056506366481337983231530578632982677449455677818167458695114087630952860154404563884584118241208400874238880370521087420514055737481876636961367330239272230245941007918859397324435853116937639782802765452711275375860917355217287609929796519014214050266986257147491483044707617180460694564974895638368198769028124232387934571320630835370590345965868409380104473890076168230579083105184836805751290924548568683244524514882367126964676293341706521624971572850417900354633099699443078647766117976782492126535160660550701674569955422022635968436344255111916783720281088085483803392903945618987536238688087912690641627632298567024151599193261801874687757446875630035665257358069706280453575379943630320061602922628929286076959042392422096639038791598169005307442919118434577,
    -105138416380577420950422813515439043022562806106428072283822459612484085472995900836142630180992065862425765995238866632647013879630620801270947462857080169975260637238303400900175328328176948708843021609321280650800406000148308386563821999947434807438573459167277163590517378961209700458986986360535278193033290206871875457299373257753993363462198254459902044453053949408514177294691688484271995028589262954544407887193838271528367679490674767317137103149401148298259853587977060347940383948335388578157255976813926613091199985417424371892290210996090764229099552290561404892851957039832626863535511824363453064521916780533661968442241884137895550436097952185637598858995650657175355357653646933100100922352102045790390269681758069352100719483507306173108806663823338813774036904240719784704496703879251143176331726681660635873678446967926070785497],
    ![146211719577893244264954304671337008251594681572215489041428823004166980151782848831291558487483720831634239995615747036273089424118915103682860612559183424229767883793361471475635673806616132949913287040703535083284625700842591668119267970280466913987076383079976815530657622165780347178104387275630026416378219839295633403347223220475716020515988466368551896468610850059555962566922285633700212398527088311116145996730597391031813788790373177580783762140840541663134768580906739652944844497143178362088159813659948748105408442156839841229087245733806183526742068308114292679671834623966377848779267066063602047220640835310360197725990130055560413082172591280395966472132074034739814448040425866900025560434068307633720881671859877067474105817537331437744604037281938074076017375162393283776206198579521147264512908567013373422951862007670274975344,
    -445186310854529232128882545064613129981619546157354887639057180303506710476736710448032484573249023150389162302414696308361273850987033964888782747896730163967489979769793676530501389269736852063696594310006232434866505497372969034631871789015342997030399873527899478153638076582888814137381783539824920102791601143751552614159465861418866628153080807302095181075953270456252346000189342761315809312754962665441745922795328240189777137384551548920266830835780429766814632924952986600046854951580203508937589773064849022326285272574021942887263180082641900227114101206408707257860957291920255909228124583234697745628494988588845420353947738096409225466453810085820554741906217388234597855667457867390289033057698950266745358733985425388631409670387340924623431762536201291665220519812433076713209682932526145174731924570006845859183633937906865174733,
    139997467718046008181494521042441943316275829269401972454643570526824677063626871832540635603672418096154805403793994989121156637937743615421000995709596566797275064791282175252136146200509591108393290145951721229127144105876926196391934230694995944799394073391107470973983231205007188627434064102546600793029428960659432712233490876360246791503636032210465322845109201262368498601946907640740822161076929171788863901929689248959622574787238357847482117917739489188660232619486094609220312766524748793497007582480642229366875590874364859627790079460620963478300302027535400808703551014468983999613136438265255938309879502801921921408923576969648254079351434391547626754459701496003653195499139864007984461348957182809997336360826852946358110893596935107008413080264910766914962521759900905346513494821477326365525431874425053705864236581742709898009],
    ![3468225827696223310426077859096599011368361771751346279873194251088483005607900569582095638917967684915363327073088202650827584184333179597292883340864389752452022664359533850116210311460156994843273036815298146423202268332568765409713951136783329720258272165863940832066099160043942521344688422365936620660658396771136817471471548609231079539016228160951367504119140135631476193603637632696696511449263384158582210415307176642848563358007845997296584233305214275604904208414838243994305568053016236417497902413265705295919139017446579627156610562159675859046109532453862749523378597438542577019081498247590726244244515726040610534287618550344734250931387372184811368111191390139630423415222990719842109291222224153859279440723394596993709378091178553851288961723486670890420729456277102603294008785364838087591525919702401439561668909864002442794340,
    1473889141911309561878030229497074304846220882980408416641868322103848804346494842530821002657046326874672541311516500157037327900031966951110206511383713457793106433403287032099852032902648791757771768022214507860759587009899908446620160725470485402535922736602652330955870986776762927183466169377129821421797712543287761815473974996216831510515257394933815258484518256972488783794030447556309067237235359896456835842401855432687397803112258418677702504993122374234151362939673224851746107427666864664353369559595891757227605699356574105433341169739522094469187250512529745906638323124932105498036518668725755913697807271421963480913700110171055908713967363064116033131040733338946612517762443512384233013387548001375872388292535561159720208968213712681573316168988572556445117024041484144405011944860561614225418782513681566624824095633375478488542,
    -288062955066660961580947144162810252965629737699705552381693959232719336933468532476542748008387853239553986129586525935681111022807597374179059884097800947637672882840487634035750911410269617316722675927381864094397245707827506433783727576137724592193677031201036494482009780741148758993550689514262097373895240633670420160614177567798218153704376416976183160459557040845998023145306349327166205195190908416169916752336094731161959138957096544434035411791945221222223088617005621336241672025654161676049270173667956457484313137700248527040012522820348917030797084202815706022443513013846382189768677455801453745900467466725353428718510417398858221077823649785668331798252569429911756604969491101132603805047355641398124393313983717833384752578515994513448701835865706778340435311169170047239079668405986854687696854672447751821192715477406777706399],
    ![1519155530909027213429711042581866375383929697240565585694788270437273411422496015381114463223767920567103674805428792389805649972953671540298555681220706551244807251418782731014444788743236005684815723512369799898522246147651286867116298894369901569991249538737939859718199955446431956995700454770945742823284256729406001198758032315754431102922704904866916795276619020787581419289359834960326257523354977579432775829803369634636910957125054234381305558914982728524182346930041957847624850931671724717132804706907365853048964870783715498097354500636958272492338839041771226642708637557586214530717140411138466915705367113753506445718971986083775360557605922943208051903438150299647815998388640467937418378980805363627141010749237252237647689472739869140596054475882142350711079369614692061628293914222893495533572614154752215336797709580043014461818,
    -166157356253774185494494582913563035913101556258433824914917414550358299278997658595268970818928331593970850871545356498059621223979258887108766690907464820484959388665459326618865675536695832358174857055915865572230226429400450813626278206668223884653888735377017063014624460420995031795586844190076146174581124314358455360129027518158367583341557620296885833944667793468732231524000403081658738115632682128124627507647627120430195132128464397136892918789126988972329075861154419161852667649201860980099626612312504410887647623882766167563445450575510943955841045888962574259679659288126786796130141397694073133731280311576918598632996425916136357831460284435082898536213836822763176020377485593500413377397534706061586603315241186477222465050146614219847734170853440055189737595177182274791433768270360344472416339968799815066032991488343896981846,
    57034766929857910043004109518830795114750931467720646508480304645926451545630804990623351664111369113251286472161879551367602322277513183358237191220191793126278536228733470959182375441030602266609561663820176897457082261333515145271158476512726467266353295769141520495968600836325623254101709463053150145241181728832971677964514656345886957885469664838765988783893467817594171540423265381981167478476629883827300401983270271820831302444871565848107823095193690951981167973553269011566323778865289707252272829945967909320780895263402837242199072686580304622579661783015273106670470748786128836700898815007050908177744513641446955815753795436229373360642853452300909908965456971266133777952703702567795405041887750100715072567692882625859143384934618282357211026734623161290110203358355261532273563787490082783676407841212045190771036655367491252816]]

def P2 : Weights := ![![-234125678903421017847960844492121936377102249876543396854240747710234747122770275723876015074870556889114411615579830293151694280596522928612306075461709045533083981534758070763922458870063135327611789032513147373688370018511909416472676431041915389015158119905658162876874601049895109579401720199769979524925613660595670840587081197776496519864729454472170538941679516135840977739743781354642495813873261272127813559758657469664231379956753722632054622031504608881818305213672853124007284907666036625129703053835041179365435124892621247555777715240797453821045119275960919904308639104654414823712834876619135956892173566932038727842278036904263725280153073000727676379912613505753834040790385035110668738024418702551010028981780626761561893053582323890670106599528178678023183123028677667862624181540245804425113703776454374249577044850729609984806,
    356658000110266799742162583177848695780299977905468190827246027321084058499426720417387097928647577603443158512459443486659967092135442193191217062640457791938454652313808781892390302272625038023219857417445748529903001080282157939810855701355314210981950691038811305590272362628151060761630805257544505107820965077374624257748145499905822484785491181252056209528810393107453015070549041018310922052080348717110063855522955182333450640242749457395565371374294469716722211885288026710195747263612577229169377107904772372948516771056845325232397637135596417398521490336367444194354144853624349996762722037913377294125359662253823721632729825265939139921818781512953501853274026765691253133346783304834462527622420492724695530766011187814136237644334770606290398092276623460096692713013401716614828950230174876927662664174392466850883009005187849075356,
    5406375741804044558011019475147077522955142203660912388277197180425069533098342810925407640191504607923882316470988566633352288082612380012312678185269378903945780535434933288484517265275926516230487468183964049414206121577914527533759226946401070398121879577087898204817597845367839973383318166370215970757875345678774192796883077366981033132008205384181133922609838934527621787319475876959393321041284415561831999330176808233983793668638827410425029719797686628823789553846537822271604328677331754358480440829447830525490468597966519779204101037704329626835803199258998114055545857218580913325997602335236876215570123722685965818278122136358111698069365755111107850236059651723398111155447257840944511151625757607410359164736050208027103546886219259949671096095362292826206786532703665257767528379885895242005433150289556033770571084842977096452],
    ![-980873093746185001808425678323294554781403838974120864221653645684549338101974939256062351146489336069330800845998826905737515967988161627186032353895661025949613454789468565920429881722237595027845137592511766170990958565062636506512222273998161592626029384099411074477441382494746123008008991640326842533423056396881152596549433160505075592208240698371574495549801360955183153699063455965412689019435758168028927089376807567496049021279761935317832830865570668202524961268825320586540931025506596176685366500000165573845805304007101469005040278575893383979416806341407013312154831231156414355233011519959603620916757828784220325936549498142465917339287677063505975199709753944751668172598971220098570724728162487789854941322865724366518553572982787543709333563354113712897052248443098104833062134681744962252736852723068728992247427073933040143025,
    182430278825635142313248578552034096812581165881895048890192397152723686430581705676224932818617904618985090120539773495412070264908502387907931462392959801299826613560534256490079098074698778608025086667512057561581984306826284821072632642385463180029875284505730350978644418180162052907529506848345363231664205400913504832792222880758673147309788323975710001016434652391322953681929077736661790949430575483544204625315525003014902062816494503090575378546984440240833244755882578668889549050350561108457473850297360421676632842265208224323361653650063869055899649320684309211037577740180579516353566915166089671211322099752510383347326111961542116773205924290670192777198027565011079971073136846648493447654597229782305562251835860640016636525971867099529941844301359560307262763787595288318519622090724858440510208358345975895940302782234738660550,
    526990841697693411159216235597903769015390254852918373743786718244344795767698610413585776630147250495242095923206574333879760459183367528660865329331957589487008735325021569479538301015437290559628280415416882967743940960334831051177836215541517879703909171815759617322386393651794778841347215132546371640646273436204900345982290992632327161848194257275007455040751483670646986707310075769081257897489219854462937722474477033706678825972892349815895985983920888757733870280384377337920632849649667608852567405487430257819237776619679954878735375323758264067630231334507127689133851650694634679406861335531415034069087955477063660470478013198997331704286895660891592981036689742432606461401380087587795433836561526697321291050687140248610139381283372448195499623475426421697972194787403129080374944772754470297661078808220878491580297343232460967469],
    ![-384544670659199049538607578443489040936251345151329273878480613078799823205249682695106141567056917220820769837695832378101320935541824795385865749501744999729792199974069636647777285256648632434023278877433401527188127227099708290336583857121435798844182599752113156913304663955048477270433218552873454964610548013654116017451791183707565009432095407612452691826124938029317115904934111298258999854660466967000754205813781741551729407987007343291707910462445886797915277782844060145035387981762914919551181151243453921004012446391812523084174242208459916203819218791477365989434546896590137329313030904594661545507508898334563514531902249681011661049396139623424753693776477382415067798576710748677721158713393510233438181118702604938614813871993775336114709402119917758755929566525247411993753513641278015851966306408770195473412597580132774290562,
    33199201752977782352162387109901938611760359166963915478970747212761674292104459228439540525757034420936331953948102675767423227343733586332037007313696764866089984153925337836395607456172106374116848864910708645199453543063986896120594544731096439272929502757208947425190046057110458448469179143834868243737128408830052927778444878350250740507831365925353262026822235158955776948592053106843370200683771771281334841507119034894328614237630429758134684343899482707853271598290908850004789246421846920248862338708460507132500098379120804251679272372493890952656221216415852687449665877294230021893299420455960029631467376136855318216542549210609227401141597104662767472825018681032310885996904998230681014155896178894128758783686528080520594939337049367396466914618468124289125918356457511671741749161727777670507617208827464065772959074953292805130,
    329847113225416171552030335366130621784450903991517144689297166576678616084560374190855842218815326111490296050278360584917298786997002524380266825215579683497708395061735588732179869618203681435436670241411419731366169969719214740564306574248377073571907861411491114040505012530796142073676895032235510833948054696440294544988946985164228088708722279224606422056912500381172826352848144376555352162316323392615540200441092671660147973781188799349715428209665487744913097648111446522568873369940387977623151908203461393573423848090394995157094373653066750053595328401127719622803856785952894573637430390962929461093908098589255400415328114300358358833785796543510780290856327904267241151779209034809437841906016858756741411207126045470241188469449861009462911729259225027382953967142136024218044860550962942196039998093336136115126831217628912844086],
    ![10896733707729100940209905235405224468429836067310089602112386198138749829922927764890376719403699894629823037762176216598039409989213047948122296497405475105177893572384023017439332705739565325934162065956431470130332802091129382439015598002209859455032743798063907853614908539485432652086396238522663798820469423363067416857864681055337776473060335761496846918711962952738149561366581586432566049249667502184336761138606959577346665021885693601355074091929164193615687889855219580123039892837596521359719172549899070744306525380083456891916695837234460848331079544998669140345124851481721598028529420672134593154962704895430156305674226763920778609506983126248551503691922157244010772142560325024835895774399687730044366147824858598151833759824319578588630652740602686698076520747103929736718029408945433273495782990307058659146302134983620003956,
    123171942874585030282094877007497687471326406579599726755546240623869809362833103641509325955479236273965178035708546951349808508222988856279765200880632278739838495200179642457485870547245343756773701718082141910346454994350315590470796313344244942914458226045803575382620281796892103647881598263330829839335491317822907487679827867198358528159423817808652115632597048236439294391497713477728232536882441845042617825979984218798124595000466484923519049244719406692945883745644774248937050867737717035140678460827154984871278307131874356920007703510321703301721511960066818418916492644573410451063991455494895083306626485247618428657703845586645713722938231055671441339037833176915791676241016946203507360646463171081577799520303275890453156010394660505714795658941944934217132524186824396992106092160908541644284135593680023146583920001584253621252,
    -1127961544035633505766627450253508852865761201607430001011287262014641077133473983336624348464289607750111300607744403261694181994074646690169897868131361335063397550994598820677878128290652021711522514039890034252963814485535139206782113191925763529167099635648591607885111917926103199451705739991926842350208578367740580541513698458485417959810824393527882352148462194145190376473120574692326756444005658631563120514087375985215793552164945931320102733048954900813172853701731805270746913507435076192769376447270859028852934223095180402524960620494042654442571908969112992273200952595880882997967949963324234341658465141111882541800580199543884303894417813914010631989956871203830096176058133847311944021602270383365410452346108583044487431935416827420011145194578183834207898698285736722800437601237440107763056334887698579802020767706373172470260],
    ![1102074842987739896213959870592347454150999877718300222114228885545183432534284413392202627407948387213023882332784309511526400782222582621770718261390174083861840165405647538794363622516203676559805051039827060345161993818277090720976662419392669058814045283865642967173697250186342846855259446052675496460097882160960354571895268349966878502971091955766110585440832024647524586209260491215170747769220276674592252269293963421534898363930549532290106912105088526353459854599266763597675509324944657400937911906270645235386454703384075828202551811186197313823087425229719790690220295448878308584377664806344473969283502578928372813607557292344536146003076579348009492370416247487373804610802264411073064208407813129777463841230369667092348265583692026415099933034951277232331853761927442954023178777042738634745265889482263420990948227797017877242623,
    256598019207735070098340813097800594222224682989108381393918492171070700148503100061078148159146709832928625768169973727720514182460528143703188237728685135036436087897641475446461071052334907295709060744348128099356622939217631970837078121528171206284866270882462300061960555586767603186584253259347746569553877625946526453947527430856633505639831247211109344919992748803646522829178296671745610070895749211012081263169792289169660825510994525908568516426740795103573080017889838969089348149073371784655402543990159432827870109332617851366064294746626940072654631594426863611506699967899028294971742152833781321240169491115120455449753683429324786899046583575263281558773611105719802830187269050912282479543624818648621729540745443318204575023021009910947920203041945805639381439214669436144825871191455179413142443835440009477101576847331915112126,
    -1738063489902158703944970438112006428979874799303861541064811590204010329514434272793169579903484623589842364323197498757917955930809929957667567696468244160995813528861595262048851226862101455166282675332014056612657321515864830128748839085264864854538911099604968387010332401815068313014794519287723983035121957220876893120432982190158426173660593588034122859280323323553816737480067954351431976829273623140759499282591563392410630641063694700438620023136443755659499841160154225429878015796816367107702423265040931186005200825471885536290436226790235609588470821723982556545980146712792656920550328932960360202491931836938158358968956231380450076522904384145361816677293871575739825873564111945709389814414969093259220325187258543134726012074393276992877425357035609442089173814775594816583278449040028411499453564948600647366635880721264455078487]]

def P3 : Weights := ![![-1424645816406154177795152316084647250209055169618381154698717060952202919051266255610361415753328299212025593079912026713490660738147560487662447431651702723503986922345442831475147701930129072619504365377231879445866551615955156427514465909021481788171091949572050396708225355822437451479698916173216789947169230723440087647802568605554869154929338346449869564530604992737498608269624347369489680506614926764698890058194717554448012683790459179204367652227701587469653095172468865257052711920729639212055931342888086752737192838279732232640580634661477698122404219162490917156280401042630217018723471970782212034953305049235649890075425077409282270100454250414760622015560404933432680729869530130349619149056105882960978983862324121035820884336556741098380635056159616226869314150137036747517681161111557903798075316969117634759280994596827983120660,
    2941063077764555142621124478893132941253624523936510186012138044966699406410447358621313550342508653223149390767068601028537788650903609471009709068617035470631443486574705194544618877748854343743286670647103593948154677151809337378858353866766404038535611884982744168655007365474519845138167644988340874580521302735615467220696901032039340640156911487241634416929498254145895712764700954661882614218778983124030969291886330639777127697800037847239886008686788144207615131383780718441678232588174039087871092897646764563186147481870393362981011823176532921708185319145335021423391286743120508263979700544116096585459316548334743976578773688841981568022702418369444243137840395864168473642262135131629758910603103179385577959526215194616532155809891916338665163044029010986137681193935391224032727593301144676259346788682621112149493673245952212748146,
    -1025999983706681398858134903229097667235112692417580225691351335942200003522976195853918384984818923735398282748426123479168735164249803192562678234882510879561362461946372933155108329118353670371983452174454659443590157236899393204643240092326105557293286642305339812230310430974723919526380889280981998629706824205297216387306310151352657212973864074163906552453029743850294441059019727281470984501676345497973832758155602226921331667742308519257589171993889551675359456690657236676343997552030729949136972902709307305122487850678297308209185581725740007663853189107724389876315986706894192777143676290663349394625606347508670064009772335928883483133665427561159735594046892648830238087394255181387661878517103909312144216956292697342399716512489558227953358221058849440444528692967476334568200214906445050379412283121648789497496662325997226323611],
    ![-259233292896922988731797413698338272400052860086109911482437490361064907394453771001154122619289435415792895426562830996709065469394876635432755926377923840108722872981648702698585642127510700803831502478806579193100144854272940780697044187808251598778947664563896305427487018048352546985969021136567022494102083633614393892702397881014474554083271902879557213752509698459500746132995502272303160598882699219252786877677162004946543361622428811729092650849268696485021757523181922534197370597618695663082902758442674298529532455939369008390051908735167264401803634359604407320126582451549687749507096560735683140995337762006183834227448779983598522260400370337577034787627928217652915094668803171953743608594259074658929052611847106861282562285531642230231148585714948707228662286448244583010820916072566071731035934899296124566068016257251932384901,
    1433875950775622768313813943983711526452929489878115003083968906826203268666770730455406261528366718361489671479283560016680248215812732293112336305743617235555523734861681338672407306247887994967553235983481306753088534363736373789212798272998095356557824487374116504783065526923529991535242159869017980793246215150801896446476586066556033449835846470615354872815487745002390546725185650459608191602578357949492927303428839580525307430682332556874626711008669281604087955556646430022625833296023835072311385288179732163371568463511197191198557633144905938495299988603207126234030631017764321368991579751378977555169760423556052732710289068363065586779560656562800813721635006449976722647368695465268966398324341355809986937802188734675031457388264147270725478985158713306553278437554460170439203486474267297585794732395339433923422676388814067040219,
    -999815943837813046816579140573651342147317004634134854270302718662653630599807373370207654414350042894054022952352564668731773733741236223503328221507512965255679759345786168388790676318150452291569959734164531484121416376468370857420395583734455972900291656761431729370260769663834476350287823827813433172989154193821159822877663665833178205492559098990371714436187991330438061563643877999987441670809747635228314219302929238659325609560370259416228222823446206362823578211121537411812953434129182796171326911706549505678594264927196185154348655212465048343949808961570285865107668821979947894593056435209009268302354769356850863934297609613318342987711900210449716719485797055040499708401384711734929795846128683838132382162333531052587518421318557409544003743940461532053909122866199678995860573266089199146605224149768651249325765728986401566830],
    ![-668450207803318069542148919534422150733965214364845018310256748458376912005890592198759344581385050846196270643035161073961644497692809079215162469674912559022985936640558227737405990794527363914744009310172070886630166803118957478097884183365512129022051710907779666617030012878354610822885119957612701882635776136572096381131658791317121224776193492875945990821001687780538171108058665346206957749617336161919828010054225745973482597408577493995710056569450154931398954143209072161358485582452689839018209868944010504391361086795320018590741976034431414741731267759397764078835034348336682456300690259137895964936852610552688652449995623418692762303568929989639537623066953552461324348793389723998935006545824065615796183372495888286649022749492806902850027605780821059563866094067120776708206930851427684089057180059939579446951910555062490811843,
    1348019405600297299058237813967781968775781270095740603872916593840957363176465809965791327446415010094696937555312974213109780105663104475867150528413610151548682525039790487908973132589384249365036342460870755524715318804618575780522356805922405730398635681205942306189068516707988852211689339398134116952382891135861545283746712096341826491777575744666481720959044745723979548764898557862470472669421059333080726400799109427066764243069651894790651146153354634706274886519593422060000963241614548568359155885497206981254755894283991588749249220350608266034557049274511704880576750583839202017066562763161858293085002104423849196886717557556666655798375817858034572296699428540000485381278914767091922731869118240116161521180936482590047467469695510646924657046075096827761884065582141973699263332322822227605849759594866017620215431318787377815096,
    -511021355048160266265995817308930505284582826073653706048276822167484590922880025174069071234325002760777028140243225310735252714247726376126037606468488824819645862044226865507170504153706071521726908388226758478837531916806900507230712426203339605930423327657783928281513815135193696601433948529102027368591435385095439202356362922624617790777427923123709757075209330071404101682502803154272534715810423338127121221103778069404922934694990923230514804455109204366046143489649724098778443978531874193722682531192832154521086031716076679590674515084042846943152825120213309075210359314814586588799604698808591496523089572275899371534011756881236027831753318209761583395560971508158497943430577387771512185954081161611802344951725351654927030625418824567081560060674280570329966904998395266338319632477707070765958880823268929287057441551047849782022],
    ![-549208818911234674352186061119047172005453493169781410077814886276324039485409492068368452607524058023892825055896300925447350493159646655810995504237160773509088043818682401613357493595518016787725812535507153313820515693449655611588989794291726872711300992877573059665369311604080503067107367847125407160208885096347102299434614154064860118291930171718215517691865548738717788851552587565135255504010147117645603635083345007365462201188153445134098041904444145743027586542365859072346231113460033960725139441055960867764110559714673115232862425472016633201429491722455537892590319383323065699743847059964209483416265824078388812266364869609232952661005876352710949478936637617864264575131252279878936451989376801814655990520501614019499942245003406927196501411591361050594022262375686386821323456236874418808340340388215387361151279522210648792995,
    968854242522729553337967401913519928178659149123133105069955527826655284347334718848629681852371348995192801951907452180553798042959333605654819049146242694326915940195722283685586796429855667499969039879787181937245072613402119632321829438196384994906416243791180038764330797883787256676091243962201192701272358512182737670782934947762190004710306854177724991281300249516869695378896989803523264037036187350367013894564075008809740114586349925291051420082240372451784698684743141360833576022639551751952519272906857626990008957960184512286028796840455046887742647020216669536544299998859048295908606701460511094840752527303457206833500941040113303763959942092862529304856945017369158987250658271805407894718154048779077918614697740620837763354503463077327421900866399895334512741347228205881820402947727858477519694812957908932058582459695191485941,
    -529237669206425829011656750794424220136527842609679187736609891000748338192215733784571520013308719156498322392901226726196149007030812368386962471582803005768618090641657785728142300703223880055929852054273502417393856161246641976794346520316333073177264360678926694418115285720344116913908063894186813577421080059621379476381810445965660198332149073973272544706202806725744411884415447277079862745651798340091361526111403297352355512387440030880933579757818359129959676609279285715391114367627933040780038640339922706845299150813912107211210203911473903485231592718896662113754435574623537300726297449521841286195771435598300615927404345885382066597927686117613847451853977806137689323799342056111361665065950419079874167911678272944732758944333891280684937225158030237083972286082521232773822506035345946456599956353918553027964082046923387192020],
    ![-973054416417693176683777424492641464649728756388017029808979873806811702021060710523722402460922685195463992957737932938769212240982199901296902067050519215704330263218234944806779553444312318155938386922066134149832938794934008357009432006440110510510955214233395348881247455397781680218168021575010765118831932173854250650622664074867147580469777308982906342391727112432829806871403678230814544120003957539696128075160545952657688379010829037741558064159148124072276899138804330084726285121761830535847104905377548076590644249363689819640917861209763197656200499642776721795638784183743848154099095234280221781374370427058065727213605996571955661936393511078337777546238986754483956014954894119069194563991628692387506048593364145783714392054663824818956900536598533322536981050657317159392715489283693437230799950115519743775337257389319282009344,
    622489606358684329673939450178596536285962084535139252637409832310399711666358490167602329106629996276145862389310492909637285080102831286138330810542268267142109204712948494583205836301786586272967820560375324219784292613833271157176842694995638132259853676127137184644468166288590630057367783738516440785901608840001078259269113067378134268746557909479618455056517979018773762498658674325192697496684774240783510274826289270833385121672062343682738534291609400551655532004222085817761984918040385675211204076126779239185882709529854704571366272629318597136442083582684152218225907658230666946147875090821403032790137416956316707857684490981454010564141108916024292640366123650610782995313511307175075636375992069025436083546113666800993036490967569320574688057422560628535318600628006463943635379968411625843793445435535973746135022478063042287650,
    522848899836939768773972605800908839080615755460884812651300262156989800148490860284312377988844967995517377773226016972627806328143823132911723367168768007124147128185003411501972010993961816826337452618068444784206019202738815598266383804390673694909236184317980017563267928523144877095809160386878873985466039371747339362154592601729710768216446586856760863654133960212426959821893038669937000326830213114747126205239545673129010285270110315774078838409862066788557780884732051526227948580030481345489974578450573066959515855617637203718952458107129649050511613368405898633327192158194918596002214620608920230231688045752976888000328216957497343425648400096245299890617867396644618096546096814428895124586660609466731747468381853243862208316156421760548200590528331432328079038848566101519250821337504164333358068167941184143374268860261380587820]]

def P4 : Weights := ![![1298953125802232478710173909559672042830634174301484652249450103604669187589141228096382399516779378649326869118529504001979136978203078721720154561269656738611119503831894877475077834190116130374893588784285075332326922122223635521157020716461803532428956505471910816885524741407161511860160448235470708103082431623152869207034451889939945471064765371452563413730383627839168645161344479491781062773521717096190489150399211370656527436942810738289625732606971429813884313134690601485120312015339249496338918550257636355011678011086876465737853655051278034158105493026514503010950588671685795995344974301148168728942061667387347568780079475855635529155237858945250314974834991023824622678546201419660273885470009347401888877671203458017878672497243362678613125173300875362342108129761629965841305134385495358434998331410854400006552902583974865931657,
    -1418766478222920138845110782041388957843079354933014856998173038299814435825273442796521959540840614652823063036964853540972936050523377618788463091174586318591540246470980814982600989323435928912390600756803344822511857495711133177667059865623216214640765735672858386915583162480732208861517650363537290993408862039785977681273926250153293351735824584264419958966855020288478719171198457656072844142087651164388743826390532674293766682456322731515392207366417472419175682977762781282882519074306615271944495876851890864702859773685569238585191087532699424929799531648710829260705006837524687604229119871939353720336368421173973724737602685402919706750722561998277363011517458126363391694508231943346797187641826300347677213455220193388889810740231819297675055259983364162129421827992273535895065747741897667352353569784792823006816909262419551606325,
    392953659337913757037408129273992148667090259056646587696125875889695736876310240058573351532091992227097875124843557178607222487160043115905266841628762901695140559270026410046569300399309534560886818942440620526290857296973938574354821598934647939562507980861427197657854338983392374951179930682779372513663105663183573961330090863210754139319437346378173906949283584217447917821491882784020493092362421152446361488706179081285385995333922293942446142276120361929268168474404438766666104745129411688241511218308647515906285378762005065702337464662560594596460798666608151807008335428761352039611896749897172617155980441331448307920265292988685252724373301712129271723275946505748736653658764968318322908435217153244056161956306145568722202836126261020663879214711504110731890853621415518166101467490939274375979846637432320184664184978362154650652],
    ![44874658504582263840077300336634101748567527842212708980585377528328721790703258905553574324454949464364495771148673489403551474468695170198245534681820482655236301218261560048242882463286738024910552540041274414544277867478503486186057145226681633476022958551784549261055280185379800487139930975716545934411488146322336192072340114868870510152473007907885421710510820239223896757914145518625040065899628604640110874271545377423787464512172385544908293078398235142324038712614266615796115903694346005522144816384858616394304826661184187103945494476257445321108304062586624093519748856222230568755955899824488307007986062844770306602199800982386686808581327141436252601912454583472945689301616727667023828842096361931841725243535205613008494465802128613484340224512462783737551844691319472514848859873381399106071920579844895467194844121424304133704,
    -1460042709706360445857310275459693757615040671184664166173968894535569176057698991264642691934810557953807324444473870567810492402137500949655505637390269571436775739746087694175242918303294540703067722137972438468535504569917367826848660119912464254461158864271392162538554181029851765748560565568369779117394058502560106890464148409071380277927590906682439943270408724332165689994047253064329041427419143123340159182129688895969080441651825406620453197430957023910533752633213746885724276466617865626136985317646058355149684316793987367316717737963243520150285541995645376823626344655778168579669391843171013741696632640555379202539784724078426635073226532711426202761184733200269601384636589079238351982382579493928206950956837930378093904824435109188377972760192090927888093992257985861746147240847624951721213393609187998812393734469209935632652,
    1076373232926407172068495603197167418289368835500693697536640611033023721952326965774253790476696950157954856377906525030630414771604661084949009432613077690270071232113059691586724111223092175894684846013764922110350844886971361063339657775164758259996373332825634511744207702196192090899916282709810414367547034676557154985559396629582392499042286181019786382276030761045379186095817253387978824815846233295707460819793673203228336042640713015164502646549758086593791798245888255979521049392677628037356563292652768056499287191263577407934152830751738459662063407667734867032269716624065205801963025643099983577469077396900407686119880033927560088898995068515077904228225103321648509244924293445182053625439377103045742399251920132736369894131355181143311853730785477051829487948070932785153689294543640160659555478827504151634800836395018414930387],
    ![1040765548004927544438866064728080638303593533409235659628351406703158701037098900295079571919607176900336191596946583559911287603594255183405828843971629611709536052333301445893494367001100559004025304701347066694555671080177250354602552569388256916952579286854936606814939786740969268290218192504890968835344983931661582342757214463946278909067925593217277194011235448888824641458289505211830905518145157991017066041006213098949605081845741655342045437373583234268172092390610628901799970265196706635085503633159442282961660446981594619858531356951172986571232064966748069301670284081029055010751500529740758569740837677622765030351594659034051366915483225418641026679854556872549280457823010328855084893485110117625971920843298164161926925454950961652761399263723631969080254062503145154505092369159754925511680244044590908835188713270824262035089,
    -617087185635919198531528261348495687998174674031725573791681684742439213106004813179766898690240186076196274944714999488296041276173069207229578784325602685135542698147066837060721782009647504562131480209055384732455820463046199333211716579920529622520668924646106011772164547526960808988721153644677521442254852569304607324495827249311865740142323239954915257148310208172632746487601421817339578706138886783842776916447456621759013730840982019151332972631272548904837654475593399083354200843397395888066767552229063340163716156182566079340262193196789818653001232557601560604884086632969912580367964988674141660579889201618565144520944937904080285301990662367977768783342714571992727966209411361127672529607279714899766977693185189576429600274409446123808996845023367198777829662646959368790914922066078235725851185056361255927824169243419152024256,
    -1002435968260047783670014495937435786104174284791780160032923434958279308056894291149693181285479421129077960045332442762171668500937416983236062017380805193614054545166930255212714450130387420294889197570369344345471416823962534848099559394455981298503228690503698340437628294934884086601648034598677482348342624559636680842517220056162723167342318963152337869190189228595510170420421182753836786793450086520039809649143020069902477048261613798259777336314013102997427981972160725934255806481312309344449144429610880361904791907429024306387163972098537965547454502223704126271940052762143676110554922865832752482933580146362883974322733524565276757114869522125190327718216340975858982431861162639826402279085904818250162152273626616833744694488945385428963033736076552633716777299988897404021701633072222813857015381257424935535502555104111918399751],
    ![731229364973717544889176266572388232713428502323115840969816601337116426324336076169432137899482616797962542493014011376720744912541598097278146999761848599024586823623781573074214995614824230964795745017333144835432895601669573074485560497284801729580704341079912820285791663191090048016447471567480715727286020231707661895333802263978668909275944760283669555587943802016864744906204120339824083830676834498068590597650623587510634417189490981550061699530048939339705934488576652206598739423859786702761910551264902174935953999064360330907905903907901379821971792809721377084074609902676412973055067125763869535258547597418300226623662622957768214202945470675701879039114838213027949401279186630152262957850558297158357802056684113624229680155421477596171645174318943986054779395588183109026625125505160147925123936209145887072150521294523832672598,
    -284307391244582941909656354691163897241389353131141761654120257192050086223625620877132983110106469137690277666571878377673619991657348671372197383277362641141305660918249661014105513567883572113645015666966868941857701437601176628426171749815206657010248547643469933391167662721698862488136996154799588116861538808537628954668219821326856273419057808024740966086371264392990932014323844196105111935819362233901631570348368249921389493028317094886880054960637872743528989644262937291858137534860883966245961704458099340463944919480224803124872778744148659554049324306655763342837587379505136387840199048811453273438587246182873899959527237084468396646296607816131644561190834737340424064670770394078853004076274445108716581708228496687214727615257391157317901871852345726680961698154798695570447117138274031619214442079757207794273014638312791751717,
    -788356391180394405679987586674368798869044200204372118796397224199373140224620649380623858601722585801199375549990655310908017543647779154902287914745778731689739545633319556308764605375757448258143789353180662252938836527297356133293667872760445015661597446728012110097560860445495698604405658991738099877465778476223732421286127680955598929391469393695068860614646039000562443938132702460748253718665958763481029243165573751846588816401109552480129213290755025467139500736504232044207962070037361688165647416485508816434427737136378966539838727710074378139575448142754777149112455168309370982088335367806939709669263105158084220022039587476265064367930255335217062392994899372526716083848773374758001958158156075181745978245838395066306409922593841593577252602035663404123053969405272323199652329904840453835277518142527194764869384297575051276250],
    ![-219377565971834749057140071062391877619597119614314266102966739536980566359297207427899664717856796390798323184284315904682823067860104418140005414421071447439745602435693451298781923564898490784473655281169349886360150896879357904443019343744355354086940814534880199647611942253258610908024652420962358382782087099018161008040564699202168136277035916372936620641763340080647994221986053174365899958241734609654424419524626754395761436417285866774406809946074137606549365671047842051785481432883001198999711060016221239976493772404107868985556511458925933457368087109213197996739422062530988882676552724513935841930444717338999055173920278402572327532502726644317983250610915981299134547662183908166359930660424917346226901850217757961181832901489210761065336857849674475561767895613907720390892145958505498625727908394203014451421411388859684565824,
    -1136251493108061419623005513965149998185365703477427932810038285046478379352919905598914209432808314280311706693286876232577603046321457718568520359898598013815042022055148817600327427403112773935205532851251566972168094541998949856118049844400459324541579402970944776859710986905347497032342458885439624722343070513032962723040273841252481006349620116021718696093816494135421119716911305423388120941039384468043449755717540326050603141122361319899406511802714557427136357224371862185350327950997039655909897612625254980242369626353848179247762869558591685161265909576016554565927474923701212827572599801371334899967106309907844035971244736969113876789406429920731142316075573977000432560340334563911207917054540406299627784365059129999358451962787699955330008438761770391815111169187382674650470984194970737715240975845547205211046415578500013908599,
    1915110728567059871600202598909997082798122090611171825350858361545091236500126855734085142285065661886817199293622141854403761720351935552997051967693918301651548553032628283313291189786222927705119466327658504159854906972048487305259022017289468338931174531705472457340040640011216846860721377153948507408023214595742278577349240181066677588866274254700203229393181142950420939518143476209431963638229027192023695379124272866656483523912565468272835105319229740959674685266068742225553945642839960498746888020394333293037673825036358173059141723146428042004413971790797672397964569004357150488407655837684461214642743709741658683766356779486060069890984401791845207517456240452802601050746133763573984161788211029354389404767953587963126874038437757613477560565354777405910294046017252630613425812451291752341218914315787851228634469792841454612333]]

def reduction : Fin 5 → Weights := ![P0,P1,P2,P3,P4]

set_option maxRecDepth 45000 in
set_option maxHeartbeats 14000000 in
lemma labels : ∀ x, x≠other x ∧ (∀ k, x≠group x k) ∧ group x 0≠other x ∧
    nearOK x (group x 0)=true ∧ nearOK x (other x)=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
lemma reduce0 : checkRows P0 (systemI 0 (other 0) (group 0)) := by
  unfold checkRows
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
lemma reduce1 : checkRows P1 (systemI 1 (other 1) (group 1)) := by
  unfold checkRows
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
lemma reduce2 : checkRows P2 (systemI 2 (other 2) (group 2)) := by
  unfold checkRows
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
lemma reduce3 : checkRows P3 (systemI 3 (other 3) (group 3)) := by
  unfold checkRows
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
lemma reduce4 : checkRows P4 (systemI 4 (other 4) (group 4)) := by
  unfold checkRows
  decide +kernel

lemma checked_rows (i) : checkRows (reduction i) (systemI i (other i) (group i)) := by
  fin_cases i
  · exact reduce0
  · exact reduce1
  · exact reduce2
  · exact reduce3
  exact reduce4

end Fifth


namespace Fifth
open scoped Classical

def err (r : Vec) (u v : ℤ) (x y z : Fin 5) :=
  log (beta r u v y)-log (beta r u v z)-(gapLog r x y-gapLog r x z)

def Linear (r : Vec) (u v : ℤ) (k : ℕ) (m : Fin 4 → ℤ) :=
  ∀ i, (k:ℝ)*log (beta r u v i)=∑ j, (m j:ℝ)*logs r i j

variable {r : Vec} {u v : ℤ} {k : ℕ} {m : Fin 4 → ℤ} {x y z : Fin 5}

lemma error_bound (h : Roots r) (hf : binary u v=1) (hq : 10^640 < |(v:ℝ)|)
    (hx : |beta r u v x| ≤ 1) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    err r u v x y z ≠ 0 ∧ |err r u v x y z| * |(v:ℝ)|^3 ≤ 32 := by
  obtain ⟨h₀,h₁⟩ := isolated h u v hf hq x hx
  have hl : 1000 ≤ |(v:ℝ)| := (by norm_num : (1000:ℝ) ≤ 100000).trans (wide_denom hq).1
  have hu : (1:ℝ) ≤ 2 := by norm_num
  exact compare_log (u:=(u:ℝ)) (v:=(v:ℝ)) hl (hu.trans (h.apart _ _ hxy))
    (hu.trans (h.apart _ _ hxz)) (h.inj.ne hyz) h₀ h₁

lemma on_pair (he : Linear r u v k m) (y z : Fin 5) :
    Many.form m (ratlog r y z)=(k:ℝ)*(log (beta r u v y)-log (beta r u v z)) := by
  rw [mul_sub,he,he]
  simp only [Many.form,ratlog,mul_sub,Finset.sum_sub_distrib]

def adjust (k : ℕ) (m : Fin 4 → ℤ) (j : Fin 4) := 10*m j-if j=0 then (k:ℤ) else 0

lemma identity (h : Roots r) (he : Linear r u v k m)
    (hxy : x≠y) (hxz : x≠z) (ha : Near (r x) (r y)) (hb : Near (r x) (r z)) :
    Many.form (adjust k m) (ratlog r y z)=10*k*err r u v x y z := by
  have hh : ratlog r y z 0=10*(gapLog r x y-gapLog r x z) :=
    cross_log (h.root x) (h.root y) (h.root z) (h.inj.ne hxy) (h.inj.ne hxz) ha hb
  have had : Many.form (adjust k m) (ratlog r y z)=
      10*Many.form m (ratlog r y z)-(k:ℝ)*ratlog r y z 0 := by
    simp only [Many.form,adjust,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      apply_ite (Int.cast : ℤ → ℝ),Int.cast_zero,Int.cast_natCast,sub_mul,ite_mul,
      zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      mul_assoc,← Finset.mul_sum]
  rw [had,on_pair he,hh]
  unfold err
  ring

lemma coeff_bound {L : ℝ} (hl : 1 ≤ L) (hk : k ≤ 10^20)
    (hm : ∀ j, |(m j:ℝ)| ≤ 10^24*L) :
    ∀ j, |(adjust k m j:ℝ)| ≤ 10^40*L := by
  intro j
  have h₁ : (k:ℝ) ≤ 10^20 := by exact_mod_cast hk
  unfold adjust
  rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10)]
  split <;> simp only [Int.cast_natCast,Int.cast_zero,abs_zero,
    abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)] <;> linarith only [h₁,hl,hm j]

lemma log_ceiling (h : Roots r) (he : Linear r u v k m)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (ha : Near (r x) (r y)) (hb : Near (r x) (r z))
    (hQ : 10^640 < |(v:ℝ)|) (hk : 0<k) (hk' : k ≤ 10^20)
    (hm : ∀ j, |(m j:ℝ)| ≤ 10^24*log |(v:ℝ)|)
    (hne : err r u v x y z≠0) (hsmall : |err r u v x y z| * |(v:ℝ)|^3 ≤ 32) :
    log |(v:ℝ)| < 10^560 := by
  let Q := |(v:ℝ)|
  let E := Many.form (adjust k m) (ratlog r y z)
  have hq : 10^20 ≤ Q :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) (by decide : 20 ≤ 640)).trans hQ.le
  have hq0 : 0 < Q := by linarith only [hq]
  have hE : E=10*k*err r u v x y z := identity h he hxy hxz ha hb
  have hEn : E≠0 := hE.symm ▸ mul_ne_zero (by positivity) hne
  have hh : |E| * Q^3 ≤ 10^25 := by
    rw [hE,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 10*k),mul_assoc]
    have h₀ : 10*(k:ℝ) ≤ 10*10^20 := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk') (by norm_num)
    exact (mul_le_mul h₀ hsmall (by positivity) (by positivity)).trans (by norm_num)
  by_contra! hl
  have ht : exp (-log Q) < |E| := separated h.toFrame h.bounds (independent h.full)
    y z hyz hl (adjust k m) (coeff_bound (wide_denom hQ).2 hk' hm) hEn
  rw [Real.exp_neg,Real.exp_log hq0] at ht
  have hu := (mul_lt_mul_of_pos_right ht (show 0<Q^3 by positivity)).trans_le hh
  rw [show Q⁻¹*Q^3=Q^2 by field_simp] at hu
  nlinarith only [hu,hq,sq_nonneg (Q-10^20)]

end Fifth


namespace Fifth
open scoped Classical
variable {r : Vec} {u v : ℤ} {k : ℕ} {m : Fin 4 → ℤ} {x y z : Fin 5}

def packed (m : Fin 4 → ℤ) (k : ℕ) : Row := five m (k:ℤ)

lemma packed_bound {L : ℝ} (hl : L < 10^560) (hk : k ≤ 10^20)
    (hm : ∀ j, |(m j:ℝ)| ≤ 10^24*L) : ∀ j, |(packed m k j:ℝ)| ≤ budget j := by
  intro j
  unfold packed
  refine Fin.lastCases ?_ (fun l => ?_) j
  · rw [five_last]
    change |((k:ℤ):ℝ)| ≤ ((10^20:ℤ):ℝ)
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hk
  rw [five_first]
  have hn : l.castSucc ≠ (4:Fin 5) := Fin.castSucc_ne_last l
  rw [budget,if_neg hn,Int.cast_pow,Int.cast_ofNat]
  apply (hm l).trans
  apply (mul_le_mul_of_nonneg_left hl.le (by positivity : (0:ℝ) ≤ 10^24)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

lemma to_row (he : Linear r u v k m) (x z : Fin 5) (q : Fin 3 → Fin 5) (i : Fin 3) :
    (∑ j, system r x z q i j*(packed m k j:ℝ))=(k:ℝ)*err r u v x (q i) z := by
  rw [Fin.sum_univ_castSucc]
  simp only [system,packed,five_first,five_last,Int.cast_natCast]
  have hh : (∑ j, ratlog r (q i) z j*(m j:ℝ))=Many.form m (ratlog r (q i) z) := by
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [hh,on_pair he]
  unfold err
  ring

lemma squeeze {Q E : ℝ} (hq : 10^640 < Q) (hk : k ≤ 10^20) (he : |E| * Q^3 ≤ 32) :
    |(k:ℝ)*E| * tolerance ≤ 1 := by
  have hq0 : 0 < Q := lt_trans (by positivity) hq
  have ha : |(k:ℝ)*E| * Q^3 ≤ 10^23 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
    exact (mul_le_mul (show (k:ℝ) ≤ 10^20 by exact_mod_cast hk) he
      (by positivity) (by positivity)).trans (by norm_num)
  have hh : 10^23*(tolerance:ℝ) ≤ Q^3 := by
    rw [tolerance,Int.cast_pow,Int.cast_ofNat,← pow_add]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hq.le 3)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  apply le_of_mul_le_mul_right _ (show 0 < Q^3 by positivity)
  rw [one_mul,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ha (by unfold tolerance;positivity : (0:ℝ) ≤ tolerance)).trans hh

set_option maxHeartbeats 1000000 in
theorem large (h : Roots r) (u v : ℤ) (he : binary u v=1) (hv : 10^640 < |v|) : False := by
  have hq : 10^640 < |(v:ℝ)| := by
    have hh : ((10^640:ℤ):ℝ)<((|v|:ℤ):ℝ) := Int.cast_lt.mpr hv
    rwa [Int.cast_pow,Int.cast_ofNat,Int.cast_abs] at hh
  obtain ⟨x,hx⟩ := close h.toFrame u v he
  have hl := log_size h u v he hq x hx
  obtain ⟨k,hk,hk',m,hm,hu⟩ := relation h.toFrame h.full h.bounds u v he _ (wide_denom hq).2 hl
  have ht : Linear r u v k m := hu
  obtain ⟨z,q,hz,hq',hyz,h₁,h₂,hc⟩ := h.cert x
  have h₃ := error_bound h he hq hx (hq' 0) hz hyz
  have h₄ := log_ceiling h ht (hq' 0) hz hyz h₁ h₂ hq hk hk' hm h₃.1 h₃.2
  have hp (i : Fin 3) : |∑ j, system r x z q i j*(packed m k j:ℝ)| * tolerance ≤ 1 := by
    rw [to_row ht]
    apply squeeze hq hk'
    by_cases hn : q i=z
    · simp [err,hn]
    exact (error_bound h he hq hx (hq' i) hz hn).2
  have hc0 := small_row hc _ (packed_bound h₄ hk' hm) hp
  change packed m k (Fin.last 4)=0 at hc0
  rw [packed,five_last] at hc0
  omega

end Fifth

namespace Fifth
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma logs0 : unitGood unitBoxes 0 := by unfold unitGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma distances0 : gapGood distBoxes 0 := by unfold gapGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma logs1 : unitGood unitBoxes 1 := by unfold unitGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma distances1 : gapGood distBoxes 1 := by unfold gapGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma logs2 : unitGood unitBoxes 2 := by unfold unitGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma distances2 : gapGood distBoxes 2 := by unfold gapGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma logs3 : unitGood unitBoxes 3 := by unfold unitGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma distances3 : gapGood distBoxes 3 := by unfold gapGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma logs4 : unitGood unitBoxes 4 := by unfold unitGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma distances4 : gapGood distBoxes 4 := by unfold gapGood;decide +kernel

end Fifth


namespace Fifth
open Boxes

lemma roots_exist : ∃ r, Roots r := by
  have hu (i : Fin 5) : unitGood unitBoxes i := by
    fin_cases i;exact logs0;exact logs1;exact logs2;exact logs3;exact logs4
  have hg (i : Fin 5) : gapGood distBoxes i := by
    fin_cases i
    · exact distances0
    · exact distances1
    · exact distances2
    · exact distances3
    exact distances4
  obtain ⟨r,hr,hb,hs,hd⟩ := make_roots root_check
  have ht := units_ok hu hb
  have hh : ∀ i j, Holds (unitBoxes i j) (logs r i j) := fun i j => (ht i j).2
  refine ⟨r,hr,hs,hd,fun i j => (ht i j).1,certify_rank rank_check.1 rank_check.2 hh,?_⟩
  intro x
  obtain ⟨hz,hq,h₀,h₁,h₂⟩ := labels x
  exact ⟨other x,group x,hz,hq,h₀,certify_near hb h₁,certify_near hb h₂,
    rows_ok (checked_rows x) (system_ok hh (gaps_ok hg hb) x (other x) (group x) hz hq)⟩

end Fifth



/-! ## Finite-denominator certificates for quintic forms -/

namespace QuinticCones
open Fifth

def form (a b c d e f x y : ℤ) :=
  a*x^5+b*x^4*y+c*x^3*y^2+d*x^2*y^3+e*x*y^4+f*y^5

def clear (a b c d e f : ℤ) : Bool :=
  decide ((2 ≤ a ∧ 10 ≤ b ∧ 20 ≤ c ∧ 20 ≤ d ∧ 10 ≤ e ∧ 2 ≤ f) ∨
          (a ≤  -2 ∧ b ≤  -10 ∧ c ≤  -20 ∧ d ≤  -20 ∧ e ≤  -10 ∧ f ≤  -2))

lemma large {a b c d e f x y : ℤ} (ha : 2 ≤ a) (hb : 10 ≤ b)
    (hc : 20 ≤ c) (hd : 20 ≤ d) (he : 10 ≤ e) (hf : 2 ≤ f) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*(x+y)^5 ≤ form a b c d e f x y := by
  have h₁ := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ x^5)
  have h₂ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x^4*y)
  have h₃ := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ x^3*y^2)
  have h₄ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ x^2*y^3)
  have h₅ := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ x*y^4)
  have h₆ := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ y^5)
  unfold form
  linear_combination h₁+h₂+h₃+h₄+h₅+h₆

lemma clear_sound {a b c d e f x y : ℤ} (h : clear a b c d e f = true)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 2*(x+y)^5 ≤ |form a b c d e f x y| := by
  simp only [clear,decide_eq_true_eq] at h
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩|⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  · exact (large h₁ h₂ h₃ h₄ h₅ h₆ hx hy).trans (le_abs_self _)
  have hh := large (a:= -a) (b:= -b) (c:= -c) (d:= -d) (e:= -e) (f:= -f)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hx hy
  rw [show form (-a) (-b) (-c) (-d) (-e) (-f) x y = -form a b c d e f x y by unfold form;ring] at hh
  exact hh.trans (neg_le_abs _)

lemma cut {a b c d e f k x y : ℤ}
    (hok : clear (form a b c d e f k 1) (b*k^4+2*c*k^3+3*d*k^2+4*e*k+5*f)
      (c*k^3+3*d*k^2+6*e*k+10*f) (d*k^2+4*e*k+10*f) (e*k+5*f) f = true)
    (hx : 0 < x) (hy : 0 < y) (he : |form a b c d e f x y| = 1) : k*y < x := by
  by_contra! h
  have hk : 0 < k := pos_of_mul_pos_left (hx.trans_le h) hy.le
  have h₁ := clear_sound hok hx.le (sub_nonneg.mpr h)
  have hid : form (form a b c d e f k 1) (b*k^4+2*c*k^3+3*d*k^2+4*e*k+5*f)
      (c*k^3+3*d*k^2+6*e*k+10*f) (d*k^2+4*e*k+10*f) (e*k+5*f) f x (k*y-x) =
      k^5*form a b c d e f x y := by unfold form;ring
  rw [hid,abs_mul,he,mul_one,abs_of_pos (by positivity : 0 < k^5),
      show x+(k*y-x)=k*y by ring,mul_pow] at h₁
  have h₂ := one_le_pow₀ (by omega : 1 ≤ y) (n:=5)
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ k^5),
    show 0 < k^5 by positivity]

def check (N : ℤ) : List ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | [],_,_,_,_,_,_,r,s => decide (N < r+s)
  | k::ks,a,b,c,d,e,f,r,s =>
    let q := (k:ℤ)
    let A := form a b c d e f q 1
    clear A (b*q^4+2*c*q^3+3*d*q^2+4*e*q+5*f) (c*q^3+3*d*q^2+6*e*q+10*f)
      (d*q^2+4*e*q+10*f) (e*q+5*f) f &&
      check N ks A (5*a*q^4+4*b*q^3+3*c*q^2+2*d*q+e)
        (10*a*q^3+6*b*q^2+3*c*q+d) (10*a*q^2+4*b*q+c) (5*a*q+b) a (r*q+s) r

lemma check_sound {N a b c d e f r s x y : ℤ} {ks : List ℕ}
    (h : check N ks a b c d e f r s = true) (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hy : 0 < y) (he : |form a b c d e f x y| = 1) :
    N < r*x+s*y := by
  induction ks generalizing a b c d e f r s x y with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    have h₁ := mul_le_mul_of_nonneg_left (by omega : 1 ≤ x) hr.le
    have h₂ := mul_le_mul_of_nonneg_left (by omega : 1 ≤ y) hs.le
    linarith only [h,h₁,h₂]
  | cons k ks ih =>
    simp only [check,Bool.and_eq_true] at h
    have hz := sub_pos.mpr (cut h.1 hx hy he)
    have h₁ := ih h.2 (by positivity) hr hy hz (by
      rw [show form (form a b c d e f k 1) (5*a*(k:ℤ)^4+4*b*(k:ℤ)^3+3*c*(k:ℤ)^2+2*d*k+e)
        (10*a*(k:ℤ)^3+6*b*(k:ℤ)^2+3*c*k+d) (10*a*(k:ℤ)^2+4*b*k+c)
        (5*a*k+b) a y (x-(k:ℤ)*y) = form a b c d e f x y by unfold form;ring]
      exact he)
    linarith only [h₁]



def band (i : ℤ) : Bool :=
  let a := binary i 1
  let b := 5*i^4-5100*i^3-11490*i^2+645140*i+406405
  let c := 10*i^3-7650*i^2-11490*i+322570
  let d := 10*i^2-5100*i-3830
  let e := 5*i-1275
  clear a (5*a+b) (10*a+4*b+c) (10*a+6*b+3*c+d)
    (5*a+4*b+3*c+2*d+e) (binary (i+1) 1)

set_option maxHeartbeats 2000000 in
lemma band_ok (i x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : band i=true) :
    2*(x+y)^5 ≤ |binary (i*(x+y)+y) (x+y)| := by
  let a := binary i 1
  let b := 5*i^4-5100*i^3-11490*i^2+645140*i+406405
  let c := 10*i^3-7650*i^2-11490*i+322570
  let d := 10*i^2-5100*i-3830
  let e := 5*i-1275
  have he : binary (i*(x+y)+y) (x+y)=
      form a (5*a+b) (10*a+4*b+c) (10*a+6*b+3*c+d)
        (5*a+4*b+3*c+2*d+e) (binary (i+1) 1) x y := by
    unfold a b c d e binary form
    ring
  rw [he]
  exact clear_sound h hx hy

set_option maxRecDepth 10000 in
set_option maxHeartbeats 18000000 in
lemma bands : ∀ j : Fin 14, ∀ k : Fin 100, let i := 100*(j.val:ℤ)+k.val-100
    i = -17 ∨ i = -5 ∨ i = 3 ∨ i = 14 ∨ i = 1277 ∨ band i=true := by decide +kernel

lemma between (u v : ℤ) (hv : 0<v) (he : |binary u v|=1) :
    -100*v ≤ u ∧ u < 1300*v := by
  have hv5 := one_le_pow₀ (show 1 ≤ v by omega) (n:=5)
  obtain ⟨hl,hu⟩ := abs_le.mp he.le
  constructor
  · by_contra! h
    let x := -100*v-u
    have hx : 0<x := by unfold x;omega
    have hi : binary u v= -(x^5+1775*x^4*v+606170*x^3*v^2+
        85028430*x^2*v^3+5420992405*x*v^4+130488988115*v^5) := by
      unfold x binary;ring
    have hp : 0 ≤ x^5+1775*x^4*v+606170*x^3*v^2+
        85028430*x^2*v^3+5420992405*x*v^4 := by positivity
    linarith only [hv5,hi,hp,hl]
  by_contra! h
  let x := u-1300*v
  have hx : 0 ≤ x := by unfold x;omega
  have hi : binary u v=x^5+5225*x^4*v+10266170*x^3*v^2+
      9026885570*x^2*v^3+3057220988405*x*v^4+63533657578885*v^5 := by
    unfold x binary;ring
  have hp : 0 ≤ x^5+5225*x^4*v+10266170*x^3*v^2+
      9026885570*x^2*v^3+3057220988405*x*v^4 := by positivity
  linarith only [hv5,hi,hp,hu]

lemma chart (u v : ℤ) (hv : 0 < v) (he : |binary u v|=1) :
    ∃ i x y : ℤ, 0 < x ∧ 0 ≤ y ∧ v=x+y ∧ u=i*(x+y)+y ∧
      (i= -17 ∨ i= -5 ∨ i=3 ∨ i=14 ∨ i=1277) := by
  let i := u/v
  let y := u%v
  let x := v-y
  have hy : 0 ≤ y := Int.emod_nonneg _ hv.ne'
  have hx : 0 < x := sub_pos.mpr (Int.emod_lt_of_pos _ hv)
  have hv' : v=x+y := by unfold x;ring
  have hu : u=i*v+y := by
    unfold i y
    rw [mul_comm,add_comm,Int.emod_add_mul_ediv]
  have h := between u v hv he
  have h1 : -100 ≤ i := by
    by_contra! ht
    have hmul := mul_le_mul_of_nonneg_right (show i ≤ -101 by omega) hv.le
    omega
  have h2 : i < 1300 := by
    by_contra! ht
    have hmul := mul_le_mul_of_nonneg_right ht hv.le
    omega
  have h3 := bands ⟨((i+100)/100).toNat,by omega⟩ ⟨((i+100)%100).toNat,by omega⟩
  dsimp only at h3
  rw [show 100*((((i+100)/100).toNat:ℕ):ℤ)+((((i+100)%100).toNat:ℕ):ℤ)-100=i by omega] at h3
  refine ⟨i,x,y,hx,hy,hv',by rwa [← hv'],?_⟩
  rcases h3 with h3|h3|h3|h3|h3|h3
  · exact .inl h3
  · exact .inr (.inl h3)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr (.inl h3)))
  · exact .inr (.inr (.inr (.inr h3)))
  have hh := band_ok i x y hx.le hy h3
  rw [← hv',← hu,he] at hh
  have := one_le_pow₀ (show 1 ≤ v by omega) (n:=5)
  omega


def path0 : List ℕ := [
  0,1,1,6,6,54,2,3,3,1,2,3,137,2,3,4,3,1,11,1,6,1,1,1,12,3,1,5,1,7,116,2,2,4,1,
  2,15,4,2,2,1,7,1,1,1,1,1,4,1,1,2,1,1,5,3,1,1,3,1,3,3,3,1,6,2,1,1,1,6,1,
  1,1,4,1,1,2,4,2,1,18,2,11,16,18,1,1,8,1,28,2,1,1,2,8,1,6,2,1,1,1,2,6,1,31,1,
  4,2,5,2,3,3,2,2,9,15,5,2,1,11,2,4,14,12,2,2,1,2,11,1,1,1,1,1,1,1,1,3,1,33,1,
  8,1,1,1,1,2,1,3,3,1,2,1,14,1,1,55,1,1,198,1,1,6,2,2,9,27,16,1,1,6,4,7,2,19,1,
  7,2,2,1,1,6,1,1,1,2,2,78,1,4,2,1,10,2,4,5,2,1,1,521,14,4,1,1,1,10,1,12,3,37,4,
  1,1,1,8,3,1,5,2,16262,1,4,10,12,2,2,1,20,1,1,6,1,1,1,13,1,19,1,5,1,1,1,1,21,18,1,
  1,1,4,1,14,17,11,1,6,6,1,3,1,1,316,1,5,10,1,1,1,2,1,1,1608,2,3,1,2,1,28,3,25,2,15,
  1,5,6,1,1,11,2,4,3,1,41,3,1,4,1,6,2,1,11,1,1,2,1,1,1,38,3,7,1,9,29,1,1,5,1,
  2,1,1,50,2,5,3,1,3,2,3,21,2,1,6,1,1,2,7,1,14,1,4,1,2,10,1,3,6,1,9,7,4,6,1,
  1,7,1,6,1,8,1,1,2,2,2,1,35,1,2,2,5,3,1,1,4,1,1,1,1,10,1,1,2,3,1,7,1,1,39,
  1,1,8,2,19,9,6,1,4,1,2,9,1,2,1,4,2,1,5,6,1,2,1,1,3,2,2,35,522,3,2,1,5,1,1,
  5,7,3,2,2,3,2,69,1,24,2,2,1,4,2,2,12,2,1,4,1,7,2,1,1,10,1,2,1,22,1,1,1,2,9,
  4,1,52,3,1,1,2,1,1,3,1,8,25,1,1,3,15,1,1,3,1,1,8,1,10,2,34,4,1,3,2,1,12,2,1,
  1,3,4,2,104,1,6,1,8,2,2,1,18,11,1,22,4,2,1,1,7,2,2,19,2,3,6,1,1,1,3,4,3,2,2,
  3,167,1,18,4,7,1,2,3,1,4,20,1,5,1,13,1,2,2,7,1,1,1513,1,1,2,2,3,8,8,2,1,65,1,1,
  1,2,7,1,2,1,1,38,1,7,7,1,82,1,2,1,3,1,2,1,12,1,13,1,3,4,5,2,7,2,1,17,14,1,1,
  1,1,9,1,4,1,1,4,1,1,3,1,1,1,13,2,13,1,39,1,1,3,1,1,30,1,5,2,2,1,1,2,4,7,2,
  1,4,6,21,3,1,2,1,19,2,1,1,2,7,3,1,3,11,1,51,2,2,2,1,10,1,13,3,50,4,2,3,1,2,1,
  2,7,2,1,1,2,2,2,4,1,3,1,1,3,11,67,3,1,3,3,1,1,1,3,2,2,17,8,2,2,15,1,1,11,1,
  1,3,1,1825,5,1,6,2,7,1,74,18,2,122,7,1,22,1,7,1,3,1,3,2,2,6,3,1,22,2,1,2,1,48,1,
  1,11,16,2,1,2,3,1,1,15,1,1,1,3,3,1,1,1,7,12,1,3,1,2,1,13,1,4,1,16,1,1,1,1,4,
  1,1,1,9,3,1,1,2,1,2,2,2,2,4,6,4,1,22,4,1,1,1,8,67,1,7,1,2,1,4,6,1,28,10,1,
  1,1,6,1,2,3,3,2,3,1,18,1,1,4,1,7,1,1,3,1,14,2,64,1,1,2,2,1,2,1,6,2,1,43,1,
  1,1,3,1,6,1,4,5,8,2,1,1,3,96,1,55,16,2,3,1,1,2,26,1,3,3,1,8,1,6,1,1,44,1,1,
  26,5,2,4,1,10,4,1,2,1,3,1,2,1,2,1,1,1,1,18,11,1,1,2,1,6,1,1,17,1,3,5,1,24,3,
  6,2,38,1,2,1,4,1,11,1,2,4,1,155,5,8,3,1,1,4,15,1,1,1,2,2,3,2,1,1,1,1,3,1,2,
  11,23,3,1,1,3,2,1,1,219,1,1,1,1,2,1,1,1,2,8,1,47,7,1,4,2,2,2,4,12,1,1,1,1,37,
  11,5,2,2,2,9,2,5,1,9,3,3,1,1,1,1,1,1,13,1,2,2,1,7,1,1,1,1,4,38,1,12,11,1,5,
  3,13,1,1,230,1,1,1,3,2,1,3,1,7,24,1,1,6,1,4,2,1,1,30,5,1,9,1,3,2,2,36,1,1,1,
  2,1,2,19,1,4,2,3,33,1,7,1,1,1,5,1,2,2,2,1,12,7,4,1,1,4,7,4,23,2,2,1,1,44,4,
  1,1,2,1,1,1,1,4,1,6,2,1,491,1,12,3,2,7,1,49,143,3,3,1,1,11,1,1,2,2,1,19,1,2,2,
  2,48,1,2,5,11,69,1,35,4,1,29,1,3,11,1,7,3,2,8,2,4,1,6,519,1,1,4,1,11,8,67,3,1,2,
  10,2,6,1,1,38,3,2,2,2,1,1,2,3,2,5,2,11,16,2,8,6,3,4,4,4,1,1,1,104,7,6,1,1,32,
  56,3,2,1,6,6,1,1,10,1,4,3,6,2,12]

set_option maxRecDepth 52000 in
set_option maxHeartbeats 24000000 in
lemma path0_ok : check (10^640) path0 (-6826112) (-22538240) (-23633920) (-3847680) 7182640 3108529 1 1 = true := by decide +kernel

def path1 : List ℕ := [
  0,2,1,1,7,1,2,1,72,21,1,1,3,1,1,3,15,4,1,1,1,2,5,1,2,2,1,2,24,1,1,8,1,2,3,
  31,1,1,2,1,4,2,2,3,2,7,7,17,4,1,12,1,5,4,2,1,8,15,1,6,15,1,1,1,4,2,1,7,1,1,
  13,1,4,2,2,2,1,2,2,48,2,16,1,2,1,5,1,4,1,1,26,1,3,1,2,3,2,2,12,1,2,1,2,2,3,
  7,2,1,1,1,2,3,1,2,1,1,1,7,1,14,2,1,1,25,1,6,1,1,1,3,2,1,1,1,1,2,1,1,1,2,
  4,4,1,3,1,4,4,17,2,2,3,1,3,2,4,25,1,1,1,1,2,1,15,1,4,1,6,3,5,12,1,14,1,1,53,
  1,1,1,107,5,1,3,1,6,1,2,1,2,1,16,593,2,1,3,1,92,1,20,13,1,2,1,1,7,1,1,1,1,17,60,
  6,1,1,6,1,1,7,2,1,1,2,1,12,1,2,1,2,1,14,4,1,1,2,1,2,1,1,53,1,1,1,3,1,2,1,
  1,3,2,1,4,2,3,1,5,2,6,1,141,3,3,2,6,2,1,2,1,1,3,7,1,5,3,3,1,1,7,1,3,2,4,
  15,1,2,6,3,1,3,40,10,1,2,4,146,1,10,1,9,1,3,1,1,2,3,1,3,1,2,2,5,3,4,2,2,1,1,
  36,1,9,2,1,4,3,1,87,1,10,1,2,3,29,1,29,3,1,4,41,1,1,3,9,22,1,5,1,169,1,16,1,8,1,
  39,1,20,1,7,1,5,1,13,1,1,7,1,10,1,1,6,1,1,3,1,11,1,3,9,5,9,9,3,4,1,2,2,9,1,
  31,3,1,2,2,1,3,1,3,2,1,2,157,1,11,1,3,20,1,2,1,1,7,2,2,1,10,1,1,1,2,1,1,18,9,
  4,1,1,1,6,1,1,1,8,2,2,8,2,3,1,1,2,1,3,2,4,2,1,13,2,1,24,4,1,1,21,1,3,2,129,
  1,4,1,3,1,1,59,3,1,1,2,1,5,1,2,2,7,1,1,1,5,1,4,1,1,1,2,10,1,4,9,9,1,1,7,
  2,1,1,17,1,15,40,15,1,1,1,1,21,1,1,8,1,4,5,3,1,1,1,8,1,3,7,1,2,4,3,3,4,1,2,
  1,2,6,1,1,1,2,11,9,1,34,4,7,23,2,3,11,11,5,2,4,6,1,3,1,8,2,13,1,2,1,2,15,2,2,
  1,1,5,1,1,1,1,2,1,3,10,2,2,1,3,1,5,2,2,1,26,1,8,9,10,11,29,6,6,1,1,3,2,2,4,
  1,6,1,1,12,1,1,28,5,3,1,6,2,1,5,2,34,1,2,2,1,1,54,2,1,1,5,1,13,3,3,2,20,2,1,
  1,1,8,23,6,6,1,1,2,1,1,1,2,13,1,1,4,1,23,1,10,2,1,4,39,9,2,1,14,1,2,1,19,3,1,
  1,1,1,6,1,1,3,3,2,1,1,9,1,18,1,2,2,1,1,1,1,2,5,2,7,1,1,33,1,6,1,8,2,17344,3,
  2,2,25,2,3,7,1,11,1,1,1,8,1,1,8,11,1,13,1,1,16,16,2,1,3,2,1,1,1,1,1,3,1,1,1,
  10,3,2,2,6,3,1,3,8,1,39,5,2,3,4,1,1,1,1,1,20,6,1,1,6,5,1,104,19,4,1,3,1,2,1,
  40,3,1,1,1,8,1,1,1,1,2,1,9,2,211,1,4,1,1,10,2,1,1,10,8,111,1,3,2,4,1,9,1,2,3,
  2,2,3,1,9,7,1,2,1,5,3,2,1,1,2,1,1,4,1,1,8,1,2,1,7,1,1,5,2,2,5,1,1,4,1,
  1,3,1,2,5,1,4,2,1,9,1,1,7,3,1,7,1,91,2,1,1,1,1,11,1,3,3,1,1,11,1,1,1,3,1,
  1,1,14,17,1,8,1,1,2,12,6,1,4,2,2,5,1,3,7,2,4,1,16,4,8,1,2,2,1,8,1,4,5,2,1,
  1,534,2,1,3,3,12,1,1,1,1,8,2,2,2,1,1,1,2,1,1,52,1,6,7,2,3,3,1,1,1,1,1,14,1,
  2,1,1,1,1,1,2,1,5,1,2,1,13,1,21,1,7,3,1,17,5,116,1,2,1,1,2,1,2,1,9,4,1,6,4,
  1,1,38,1,2,11,4,3,1,2,2,1,3,1,1,4,1,1,2,5,1,1,4,4,1,2,2,3,2,2,11,4,1,3,1,
  5,2,3,1,6,47,1,17,2,1,2,1,9,3,7,2,1,1,9,2,14,2,3,4,7,1,2,22,1,269,1,160,1,6,1,
  2,1,149,1,2,1,2,5,1,2,2,1,1,4,2,1,4,12,2,1,2,1,1,5,4,1,11,3,1,1,8,1,1,6,3,
  2,1,4,2,1,11,11,4,1,6,9,2,1,2,7,31,2,4,3,3,2,1,6,1,4,4,5,1,26,1,11,3,4,4,1,
  5,4,3,2,1,1,1,13,1,1,3,29,1,7,16,4,127,5,1,10,3,29,1,2,6,3,2,8,1,8,2,1,3,47,1,
  23,1,1,2,4,1,1,2,1,1,3,6,2,1,1,1,1,2,3,9,1,1,1,1,1,1,3,12,26,1,1,8,2,1,1,
  1,1,4,1,13,2,1,9,3,4,1,2,2,2,7,1,1,11,1,1,8,2,2,2,1,4,2,1,2,2,4,3,6,5,1,
  1,105,1,12,1,26,1,1,6,1,9,2,4,30,1,11,2,1,13,1,15,1,45,1,2,6,1,4,1,1,2,19,10,2,1,
  1,2,1,1,596,2,5,1,1,1,31]

set_option maxRecDepth 52000 in
set_option maxHeartbeats 24000000 in
lemma path1_ok : check (10^640) path1 1663360 5850880 6957440 2422560 (-941780) (-594419) 1 1 = true := by decide +kernel

def path2 : List ℕ := [
  15,17,1,44,2,1,1,1,6,1,3,1,6,1,1,4,1,12,1,5,4,5,11,3,1,1,5,4,1,3,1,2,23,1,41,
  1,21,1,3,1,2,4,1,16,6,1,2,2,1,1,231,5,1,3,3,1,1,2,1,44,4,4,1,3,2,2,3,3,7,4,
  1,2,3,1,2,5,3,1,1,2,1,6,12,1,1,2,1,1,2,8,17,2,1,1,2,2,2,1,22,9,2,3,5,1,30,
  2,1,4,1,1,2,1,6,1,3,1,1,1,7,1,21,1,4,1,2,5,1,2,2,3,1,3,4,2,1,4,6,4,1,1,
  22,2,2,4,2,1,1,1,1,5,2,7,2,5,5,3,1,1,3,21,1,1,1,2,4,1,3,4,1,1,2,4,1,1,1,
  1,1,2,81,1,2,1,1,188,2,10,3,1,92,2,1,5,1,2,3,2,2,1,1,1,1,1,1,3,2,2,3,130,1,2,
  5,1,3,5,2,1,1,1,16,1,2,3,1,1,6,1,2,3,7,2,1,2,1,9,3,15,2,3,1,1,2,2,2,1,1,
  5,1,1,2,1,3,1,6,1,49,3,3,1,3,5,4,5,1,3,4,15,1,1,1,2,1,3,121,1,1,1,1,8,1,1,
  1,3,1,1,1,1,1,3,1,1,1,2,1,7,7,2,1,8,7,1,9,1,6,5,2,5,1,2,108,2,11,4,2,1,4,
  2,12,10,1,1,5,1,5,1,1,1,5,4,1,6,2,1,137,1,2,8,1,24,1,1,1,1,25,1,1,1,63,3,1,1,
  1,2,1,2,1,1,2,1,6,1,1,3,3,1,2,6,1,3,15,1,2,1,10,1,1,1,2,7,1,1,1,1,2,1,2,
  2,1,1,26,1,3,1,5,2,2,1,75,1,2,8,2,1,1,2,1,15,1,1,9,1,1,2,5,34,1,6,1,2,1,3,
  1,2,2,1,4,2,19,4,1,6,4,2,2,2,1,6,7,1,1,3,8,1,2,1,7,1,2,2,4,1,1,5,2,1,14,
  1,3,2,8,1,1,50,1,1,1,1,3,1,1,3,1,2,7,5,2,1,2,4,12,2,1,1,1,2,3,1,10,2,1,1,
  3,63,1,4,1,8,2,2,137,1,1,2,7,1,1,1,7,7,1,1,5,3,11,1,1,3,2,1,3,7,2,12,1,1,1,
  1,2,1,1,1,3,2,19,28729,1,1,3,1,33,1,5,4,2,1,3,2,5,2,1,63,1,8,1,1,2,14,3,3,1,19,
  1,1,2,11,1,2,1,2,1,2,1,6,1,1,21,4,1,3,1,5,1,1,2,1,6,4,1,12,3,1,3,1,2,1,1,
  2,1,1,14,6,1,1,8,1,1,3,8,3,10,1,1,3,1,1,13,1,12,1,1,1,13,6,15,1,140,1,2,22,1,11,
  10,4,1,6,5,6,1,4,1,2,1,2,1,5,3,1,80,1,1,1,2,1,1,2,1,1,1,3,3,11,2,4,1,2,1,
  1,23,1,5,1,1,3,26,1,2,1,1,1,1,2,3,2,2,1,7,1,1,1,1,4,45,4,2,6,1,1,1,1,8,1,
  1,1,6,8,17,3,4,1,2,32,1,5,1,1,2,1,1,3,1,3,2,1,7,1,6,36,3,8,1,1,2,3,4,8,3,
  1,1,7,4,1,1,1,1,1,8,7,52,1,2,6,4,76,1,112,1,8,1,1,1,1,26,23,34,1,1,3,7,3,4,1,
  1,1,23,4,1,291,1,5,6,10,11,1,1,1,3,1,2,1,21,1,9,1,1,1,1,5,2,2,2,4,1,2,3,3,2,
  1,3,2,1,3,3,10,2,2,16,1,1,1,6,1,23,1,1,2,3,2,1,4,9,2,1,1,1,12,1,7,1,1,2,2,
  10,1,4,8,6,8,1,1,1,3,1,1,1,3,1,1,3,1,5,4,1,2,8,1366,1,2,5,2,1,4,3,21,6,8,1,
  2,1,2,2,1,3,1,13,2,2,4,1,2,1,2,1,215,2,1,2,1,5,1,6,1,47,2,1,2,11,1,1,32,2,4,
  14,1,1,2,1,3,1,1,1,6,1,16,4,21,2,15,1,21,5,1,9,2,3,3,3,1,1,42,1,31,3,1,1,4,2,
  17,1,3,2,1,17,19,2,2,1,1,2,1,3,1,3,74,1,1,3,4,1,1,3,30,3,1,1,2,1,1,14,1,4,2,
  1,5,2,1,17,1,16,1,62,1,5,1,25,3,4,1,1,1,2,1,64,1,2,1,1,470,1,4,1,7,1,1,1,3,2,
  1,1,1,2,1,3,3,2,2,6,2,1,1,1,15,42,1,1,2,1,1,1,8,2,11,1,4,1,1,1,1,1,6,21,1,
  2,4,1,2,1,3,1,2,4,3,2,1,1,3,1,4,1,2,4,4,1,1,1,428,11,1,10,1,4,6,2,2,5,9,1,
  1,1,3,1,2,2,2,10,2,1,1,2,21,2,4,1,2,6,2,12,1,15,1,4,16,1,2,3,9,2,1,2,12,290,15,
  1,5,1,33,3,3,1,3,63,1,2,1,2,1,81,1,4,11,1,14,12,1,4,3,1,1,14,1,12,9,17,1,1,1,2,
  5,1,1,1,46,5,1,6,91,6,4,1,256,5,1,12,7,2,1,1,2,1,8,1,3,6,1,162,1,2,3,1,4,3,1,
  1,1,1,1,2,4,1,8,1,2,1,12,2,3,3,1,2,1,7,2,5,1,1,3,1,1,2,5,1,38,6,1,7,1,6,
  19,7,1,1,1,1,10,2,4,2,1,36,41,1,4,1,10,2,2,3,5,1,4,1,1,4,7,15,25,2,2,1,94,1,1,
  1,6,2,1,6,1,6,1,1,5,1,1,2,2,32,1,43,3,3,4,1,22,1,19]

set_option maxRecDepth 52000 in
set_option maxHeartbeats 24000000 in
lemma path2_ok : check (10^640) path2 (-131712) 1442560 7306880 11929120 8365140 2168629 1 1 = true := by decide +kernel

def path3 : List ℕ := [
  0,3,2,1,2,1,2,8,2,1,39,2,1,4,1,13,1,11,1,1,5,2,1,8,22,1,2,11,1,1,2,1,2,14,2,
  62,4,1,1,1,13,1,3,4,1,8,10,1,1,1,1,4,15,6,191,1,2,3,3,3,1,6,1,2,3,1,5,1,5,5,
  1,1,2,1,1,1,8,1,15,2,6,1,1,3,9,4,1,1,1,5,6,2,1,2,105,1,6,1,1,6,5,2,4,2,7,
  2,2,2,5,3,1,1,3,7,5,1,1,2,36,10,3,8,1,1,2,4,3,18,2,1,2,2,2,2,9,1,1,1,1,29,
  1,1,17,2,1,2,1,26,3,4,1,10,6,1,1,2,2,1,2,1,1,2,11,1,3,1,3,1,10,2,1,2,1,1,1,
  2,3,1,5,1,34,1,23,3,1,1,1,2,1,1,2,15,4,16,4,13,1,1,2,1,3,23,2,1,1,2,3,7,1,5,
  2,1,5,1,4,7,1,2,1,1,1,2,2,19,22,1,2,6,8,1,8,5,1,1,1,2,1,1,1,1,2,1,2,1,1,
  6,1,2,2,34,1,26,1,25,10,5,1,1,2,10,2,1,1,11,2,3,5,4,3,5,1,12,1,123,1,14,2,1,1,2,
  2,52,2,11,2,1,4,3,4,1,2,1,1,6,2,3,1,3,1,8,1,1,101,1,2,1,1,2,1,1,1,1,2,1,1,
  1,21,1,2,1,1,1,4,3,53,1,1,1,36,2,1,22,3,1,1,2,1,4,1,2,1,1,1,2,2,2,18,2,2,8,
  1,3,1,73,1,1,1,3,6,1,3,1,1,2,2,2,1,214,4,1,2,3,5,2,3,1,7,1,1,3,1,1,1,6,1,
  1,4,6,1,23,3,7,1,2,2,1,6,3,3,3,1,2,1,1,2,1,1,46,11,2,23,2,4,2,7,3,1,1,13,1,
  1,1,5,1,1,27,1,3,1,17,541,1,1,1,1,2,4,2,9,1,3,1,32,1,15,1,22,1,6,3,14,1,2,10,1,
  3,2,1,2,151,1,1,2,3,17,1,2,4,2,11,1,30,6,1,11,2,3,2,8,2,1,2,3,3,3,1,8,9,1,3,
  3,3,5,2,1,8,1,1,191,1,1,10,1,3,13,2,5,1,2,11,7,1,1,5,1,2,3,2,1,4,5,31,8,1,18,
  1,2,6,1,156,1,1,1,1,3,1,1,1,1,12,1,10,1,11,2,1,49,1,1,2,1,20,3,1,1,2,5,3,1,4,
  3,2,3,1,1,1,1,11,2,8,3,1,1,3,1,1,1,4,1,2,3,2,2,8,15,3,2,1,1,5,2,1,15,1,1,
  13,8,1,2,2,31,2,4,16,3,19,438,2,2,10,16,40,3,1,1,4,1,6,1,3,1,4,2,44,1,1,5,1,1,2,
  1,12,5,1,1,6,1,2,1,3,7,3,1,1,21,1,8,1,8,1,1,1,2,1,1,1,7,1,5,1,1,1,1,7,1,
  6,3,9,4,3,11,1,1,4,2,21,9,1,18,1,2,1,1,5,16,1,1,2,9,1,12,1,1,1,2,7,1,348,1,1,
  1,2,106,13,14,1,6,9,2,14,10,1,11,2,3,6,3,5,7,1,2,1,8,1,9,1,30,1,3,4,1,189,1,2,1,
  2,1,6,2,1,1,1,1,1,2,5,1,1,1,1,27,12,1,6,1,1,4,1,1,1,1,1,1,2,1,2,2,1,8,1,
  1,5,1,1,6,4,3,1,22,105,1,2,3,2,2,1,7,1,22,1,211,1,1,4,3,108,1,40,1,29,1,1,3,1,6,
  2,1,3,3,1,1,1,4,3,5,2,4,1,1,1,1,2,2,51,1,1,1,7,1,6,1,1,1,1,128,3,4,1,3,1,
  4,1,1,1,2,1,3,1,1,6,2,1,1,2,1,3,1,119,1,78,1,25,1,75,4,18,1,3,1,9,4,1,3,2,9,
  1,2,1,4,7,3,2,1,1,2,1,1208,2,15,1,332,4,1,9,7,2,3,1,2,1,1,1,9,1,4,1,3,1,1,2,
  122,1,3,3,1,5,61,1,2,5,2,4,2,1,6,16,2,3,14,1,1,8,1,4,4,2,3,1,1,1,2,29,1,2,2,
  1,1,4,3,4,1,1,1,4,7,1,3,1,1,156,1,6,5,8,1,1,1,14,5,1,14,5,54,10,1,4,1,1,132,10,
  5,5,3,2,3,3,5,1,1,5,49,1,4,4,3,1,1,2,2,6,1,2,11,1,2,2,1,1,13,1,5,18,2,10,3,
  21,1,6,1,4,1,4,3,1,2,1,1,4,1,7,3,1,1,1,9,1,1,21,4,5,2,1,1,25,1,3,6,4,8,23,
  2,1,9,1,5,4,1,3,1,30,1,2,3,1,6,5,1,3,3,1,2,5,7,2,1,3,1,3,1,5,5,1,14,3,1,
  4,1,1,101,1,2,1,1,2,1,10,1,11,1,1,1,1,2,2,2,10,16,1,1,5,3,3,106,4,2,4,5,19,1,2,
  1,4,1,2,1,39,4,14,2,1,4,1,3,2,1,15,1,1,2,3,6,2,3,4,1,1,4,1,9,3,1,11,1,1,13,
  2,1,1,1,1,2,1,1,1,1,7,9,1,7,1,2,3,3,1,6,1,2,1,1,1,5,1,4,1,8,4,13,2,1,2,
  1,1,5,1,2,38,1,2,1,1,1,2,1,5,1,2,1,1,1,1,9,2,1,1,1,1,4,1,13,3,1,4,1,9,3,
  33,1,47,1,1,1,4,4,5,1,2,3,9,1,5,1,13,2,3,3,6,6,3,2,2,1,2,1,1,2,8,1,6,14,2,
  6,5,3]

set_option maxRecDepth 52000 in
set_option maxHeartbeats 24000000 in
lemma path3_ok : check (10^640) path3 5913679 22952400 31362560 15436800 (-974080) (-2087040) 1 1 = true := by decide +kernel

def path4 : List ℕ := [
  0,3,1,96,12,1,2,3,2,3,6,20,1,22,1,1,1,6,3,3,1,1,4,2,70,6,1,1,6,3,5,1,25,1,1,
  14,6,1,1,1,1,5,42,2,1,3,5,6,3,1,5,5,1,2,3,1,2,1,2,2,2,2,1,2,3,2,3,1,1,1,
  1,7,1,3,3,2,1,1,2,4,35,1,8,1,1,1,17,15,6,2,88,3,25,1,8,1,9,1,2,11,1,1,3,1,3,
  1,1,7,1,11,3,1,1,9,9,1,13,8,1,40,2,2,1,2,1,8,1,4,2,1,1,5,4,6,2,1,1,1,1,1,
  17,4,8,27,1,1,2,1,5,4,6,3,2,105,1,1,1,6,1,1,1,788,4,8,1,3,3,1,1,7,2,20,18,42,3,
  10,8,3,1,2,3,2,1,7,4,1,1,1,2,1,1,2,2,1,1,2,2,4,61,6,1,1,1,9,1,6,1,1,1,3,
  1,125,3,2,2,10,6,1,3,10,3,1,1,3,8,6,12,3,1,1,1,9,1,1,2,1,2,3,2,3,8,6,9,1,3,
  1,2,9,3,64,3,1,1,1,5,2,14,1,1,1,3,1,2,1,13,1,17,1,3,1,3,3,1,3,20,1,1,2,29,1,
  2,6,1,3,1,14,1,4,1,1,1,6,4,114,1,5,2,1,8,5,4,1,1,4,1,1,2,14,2,9,1,7,9,2,1,
  4,1,36,2,20,20,1,2,21,1,84,2,2,1,1,1,2,23,1,14,1,1,5,1,80,3,1,37,1,6,2,1,1,7,28,
  1,5,5,1,10,12,6,5,10,2,2,2,3,3,3,1,1,1,1,1,2,116,135,1,1,1,5,2,1,1,1,4,1,14,8,
  1,3,4,1,1,1,6,1,2,3,1,4,2,2,2,1,2,1,5,1,10,2,1,1,1,2,3,11403,1,401,163,3,2,3,1,
  4,7,1,4,8,1,1,15,1,2,7,6,2,1,2,3,131,1,9,1,5,1,1,20,1,1,5,2,1,1,2,1,1,1,2,
  1,6,14,1,1,5,2,3,3,2,1,17,3,1,7,8,8,1,3,1,1,3,32,11,1,3,16,30,1,1,5,2,1,2,2,
  1,4,1,8,2,1,2,2,2,1,1,1,3,5,2,1,21,2,6,5,6,1,1,18,1,8,1,6,3,1,5,2,1,5,7,
  6,17,3,1,1,1,5,2,1,9,4,1,3,1,4,7,1,5,1,35,1,2,1,3,2,28,1,2,1,1,4,1,5,2,1,
  1,80,10,1,4,1,2,2,1,8,2,3,5,1,3,1,1,13,103,1,86,1,4,18,1,1,7,1,1,3,3,2,1,1,8,
  1,1,2,1,7,1,18,1,1,1,1,1,2,1,5,1,1,1,1,7,1,2,4,1,1,2,5,1,4,1,2,3,1,4,4,
  2,3,2,1,2,2,1,1,5,6,3,5,1,18,1,5,5,8,1,9,16,5,1,1,6,3,1,4,2,2,1,16,1,2,6,
  1,434,1,2,1,14,8,2,1,2,3,27,1,2,4,1,4,1,2,3,10,1,1,1,1,1,5,1,1,1,1,1,1,9,1,
  29,11,1,4,1,1,1,1,2,5,2,3,1,6,2,53,4,25,42,1,1,1,1,6,2,3,4,2,8,1,6,2,2,1,10,
  1,15,3,2,3,2,4,9,3,7,1,1,8,4,1,13,1,1,1,2,1,1,15,1,37,9,2,1,1,1,1,80,5,8,1,
  13,3,1,2,7,3,2,2,1,2,42,1,1,2,1,2,8,1,49,1,1,1,2,2,2,13,1,1,15,1,5,1,1,2,4,
  2,6,7,1,1,4,4,1,19,1,6,2,2,2,15,1,3,7,5,4,1,1,2,1,1,4,1,254,1,1,1,4,1,3,1,
  1,1,2,1,2,5,1,1,3,5,1,1,1,2,1,11,1,3,1,1,1,7,18,1,8,1,1,3,1,110,1,1,2,10,1,
  3,1,2,1,1,2,7,1,8,1,37,2,1,1,1,5,3,20,1,1,1,1,7,1,3,1,1,2,1,1,7,1,3,7,1,
  1,2,10,2,1,46,9,1,32,1,4,118,2,2,2,2,1,1,1,6,1,4,3,4,4,1,3,3,9,1,10,8,1,1,8,
  2,1,2,3,1,3,16,4,4,152,3,2,11,6,1,23,3,17,1,1,1,12,10,6,1,1,1,32,19,1,7,2,4,2,1,
  8,1,5,4,2,6,3,2,18,7,13,1,1,1,4,1,30,1,1,3,1,1,3,3,5,1,1,6,5,2,1,4,27,1,1,
  26,1,1,6,11,3,1,2,1,4,1,3,1,5,1,2,5,6,2,69,3,10,2,1,1,6,52,4,5,1,1,2,1,1,5,
  4,1,1,10,3,3,1,3,1,2,2,2,1,3,9,26,1,1,6,1,1,1,2,1,1,1,1,72,1,2,2,5,1,5,3,
  1,3,6,2,35,1,258,1,10,3,6,1,5,40,8,17,17,2,1,3,1,2,16,1,4,2,6,3,13,10,1,350,1,2,29,
  1,4,1,31,1,31,2,1,8,1,7,1,27,1,2,5,3,1,3,12,6,1,6,3,1,1,1,2,119,1,11,1,1,8,2,
  1,11,3,1,16,1,4,1,6,1,1,2,5,1,1,1,1,11,2,1,3,2,1,1,1,1,9,1,1,1,2,1,99,38,1,
  9,4,3,1,1,2,1,1,6,1,1,4,63,1,8,1,1,1,10,1,2,4,13,2,4,1,1,3,1,13,1,11,1,2,1,
  4,3,1,1,4]

set_option maxRecDepth 52000 in
set_option maxHeartbeats 24000000 in
lemma path4_ok : check (10^640) path4 (-2130655445408) (-7995253454160) (-10666124380240) (-5333397079080) 3842398070 535713105663 1 1 = true := by decide +kernel



lemma start {a b c d e f x y : ℤ} {ks : List ℕ}
    (h : check (10^640) ks a b c d e f 1 1=true) (ha : 2 ≤ |a|)
    (hx : 0 < x) (hy : 0 ≤ y) (he : |form a b c d e f x y|=1) : 10^640 < x+y := by
  by_cases h0 : y=0
  · subst y
    simp [form] at he
    have hh := mul_le_mul ha (one_le_pow₀ (show 1 ≤ x by omega) (n:=5))
      (by decide : (0:ℤ) ≤ 1) (abs_nonneg _)
    rw [← abs_of_pos hx,he] at hh
    omega
  have := check_sound h (by decide) (by decide) hx (by omega : 0 < y) he
  rwa [one_mul,one_mul] at this

set_option maxHeartbeats 1100000 in
theorem positive_denominator (u v : ℤ) (hv : 0<v) (he : |binary u v|=1) :
    10^640 < v := by
  obtain ⟨i,x,y,hx,hy,hv',hu,hi⟩ := chart u v hv he
  rw [hv']
  rw [hv',hu] at he
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · apply start path0_ok (by decide) hx hy
    refine Eq.trans (congrArg abs ?_) he
    unfold form binary
    ring
  · apply start path1_ok (by decide) hx hy
    refine Eq.trans (congrArg abs ?_) he
    unfold form binary
    ring
  · apply start path2_ok (by decide) hx hy
    refine Eq.trans (congrArg abs ?_) he
    unfold form binary
    ring
  · apply start path3_ok (by decide) hx hy
    refine Eq.trans (congrArg abs ?_) he
    unfold form binary
    ring
  apply start path4_ok (by decide) hx hy
  refine Eq.trans (congrArg abs ?_) he
  unfold form binary
  ring

theorem denominator (u v : ℤ) (he : binary u v=1) (hv : |v| ≤ 10^640) : v=0 := by
  rcases lt_trichotomy 0 v with h|h|h
  · rw [abs_of_pos h] at hv
    exact (hv.not_gt (positive_denominator u v h (by rw [he,abs_one]))).elim
  · exact h.symm
  rw [abs_of_neg h] at hv
  have hn : binary (-u) (-v)= -(binary u v) := by unfold binary;ring
  exact (hv.not_gt (positive_denominator (-u) (-v) (by omega) (by rw [hn,abs_neg,he,abs_one]))).elim

end QuinticCones


namespace Fifth

/-- Exact solution of the integral quintic. -/
theorem complete (u v : ℤ) : binary u v=1 ↔ u=1 ∧ v=0 := by
  constructor
  · intro h
    have hv : v=0 := by
      rcases le_or_gt |v| (10^640) with hs|hl
      · exact QuinticCones.denominator u v h hs
      obtain ⟨r,hr⟩ := roots_exist
      exact (large hr u v h hl).elim
    subst v
    have hu : u^5=1 := by simpa [binary] using h
    exact ⟨(show Odd (5:ℕ) by decide).pow_injective (by simpa using hu),rfl⟩
  rintro ⟨rfl,rfl⟩
  decide

end Fifth


end TwoLogs
end

theorem omaChildProof1 : OMA.R_arxiv_1801_04770_R2_H1_R2_H3_R1.H2 := by
  intro x y h
  exact ((TwoLogs.Fifth.complete x y).mp h).2

end OmaArxiv180104770Part1

end

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H1_R2.H3 :=
  OMA.R_arxiv_1801_04770_R2_H1_R2_H3_R1.main OmaArxiv180104770Part0.omaChildProof0 OmaArxiv180104770Part1.omaChildProof1
