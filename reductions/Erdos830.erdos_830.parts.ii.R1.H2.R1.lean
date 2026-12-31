import OMAReductions.R_Erdos830_erdos_830_parts_ii_R1
import Mathlib

/-!
# A one-sided sieve for the matching step of Erdős 830(ii)

We discard all candidates with a large prime in the first coordinate.
For fixed cofactor and second coordinate the divisor sum recovers that
prime uniquely. We then test the additive identity one bit at a time.
Averaged relative losses suffice, without any uniform bound per bit.

The fiber construction is from the parent reduction (PR 41450).
The exponent in H1 is motivated by @Ho2ru's desk note 1025781.
-/

open scoped ArithmeticFunction.sigma Classical
open Finset Filter

namespace OMA.R_Erdos830_erdos_830_parts_ii_R1_H2_R1

/-- Only a fixed exponent of fiber growth is needed here. -/
def H1 : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ (s : ℕ) (F : Finset ℕ), 504*s ≤ ⌊x⌋₊ ∧
    (∀ n ∈ F, 0 < n ∧ n ≤ s ∧ 9*s < 10*n ∧
      n.Coprime 220 ∧ n.Coprime 284 ∧ σ 1 n = s) ∧
    2*x^((4:ℝ)/3) ≤ (F.card : ℝ) * F.card

/-- An averaged bound on the ratios of consecutive congruence counts.
A fair split at each bit would make every summand vanish. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℝ in atTop,
    let box := Icc 1 ⌊x⌋₊ ×ˢ Icc 1 ⌊x⌋₊
    let C := box.filter fun (a,b) =>
      σ 1 a = σ 1 b ∧ 2*a < σ 1 a ∧ σ 1 a < 2*b ∧ σ 1 a ≤ 2*⌊x⌋₊
    let large := fun r : ℕ × ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ r.1 ∧ x^((2:ℝ)/3) < (p:ℝ)
    let S := C.filter (fun r => ¬ large r)
    let P := fun j : ℕ => ((S.filter fun r =>
      σ 1 r.1 ≡ r.1 + r.2 [MOD 2^j]).card : ℝ)
    let L := Nat.log 2 (2*⌊x⌋₊) + 1
    (∑ j ∈ range L, (P j / (2*P (j+1)) - 1)) ≤ η * Real.log x

/-- Even before imposing the additive identity, one large prime can
be removed. The entire first entry is recovered from its cofactor
and the opposite endpoint. -/
theorem large_bound (x : ℝ) (hx : 1 ≤ x) (B : Finset (ℕ × ℕ))
    (box : ∀ r ∈ B, r ∈ Icc 1 ⌊x⌋₊ ×ˢ Icc 1 ⌊x⌋₊)
    (eq : ∀ r ∈ B, σ 1 r.1 = σ 1 r.2)
    (big : ∀ r ∈ B, ∃ p : ℕ, p.Prime ∧ p ∣ r.1 ∧ x^((2:ℝ)/3) < (p:ℝ)) :
    (B.card : ℝ) ≤ x^((4:ℝ)/3) := by
  let k := ⌊x^((1:ℝ)/3)⌋₊
  let D := Icc 1 k ×ˢ Icc 1 ⌊x⌋₊
  let f := fun r : ℕ × ℕ => (r.1 * (σ 1 r.2 / σ 1 r.1 - 1), r.2)
  have xp : 0 < x := by linarith
  have sub : B ⊆ D.image f := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp (box _ h)
    obtain ⟨lo,hi⟩ := mem_Icc.mp ha
    obtain ⟨p,hp,hd,lg⟩ := big _ h
    have he : σ 1 a = σ 1 b := eq _ h
    change 1 ≤ a at lo
    change a ≤ ⌊x⌋₊ at hi
    change p ∣ a at hd
    obtain ⟨d,rfl⟩ := hd
    have hd : 0 < d := Nat.pos_of_mul_pos_left lo
    have up : (p:ℝ)*d ≤ x := by
      exact_mod_cast ((Nat.cast_le (α := ℝ)).mpr hi).trans (Nat.floor_le xp.le)
    have small : (d:ℝ) < x^((1:ℝ)/3) := by
      by_contra! hn
      have hlt := mul_lt_mul_of_pos_right lg (Nat.cast_pos.mpr hd : (0:ℝ) < d)
      have z := (mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg xp.le ((2:ℝ)/3))).trans_lt hlt
      rw [← Real.rpow_add xp, show (2:ℝ)/3+1/3=1 by norm_num, Real.rpow_one] at z
      exact z.not_ge up
    have lt : d < p := by
      exact_mod_cast small.trans
        ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/3 ≤ 2/3)).trans_lt lg)
    have cop := hp.coprime_iff_not_dvd.mpr (fun u => lt.not_ge (Nat.le_of_dvd hd u))
    have sp : σ 1 p = p+1 := by
      simpa [sum_range_succ,add_comm] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hp)
    refine mem_image.mpr ⟨(d,b),mem_product.mpr
      ⟨mem_Icc.mpr ⟨hd,Nat.le_floor small.le⟩,hb⟩,?_⟩
    dsimp only [f]
    rw [← he, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop,
      sp, Nat.mul_div_cancel _ (ArithmeticFunction.sigma_pos_iff.mpr hd),
      Nat.add_sub_cancel,mul_comm d]
  have size : B.card ≤ k * ⌊x⌋₊ := by
    simpa [D,card_product] using (card_le_card sub).trans card_image_le
  calc
    _ ≤ (k:ℝ) * ⌊x⌋₊ := by exact_mod_cast size
    _ ≤ x^((1:ℝ)/3)*x := mul_le_mul (Nat.floor_le (Real.rpow_nonneg xp.le _))
      (Nat.floor_le xp.le) (by positivity) (by positivity)
    _ = _ := by rw [show (4:ℝ)/3=1/3+1 by norm_num,Real.rpow_add xp,Real.rpow_one]

/-- The total loss after L binary tests is bounded by the exponential
of the sum of the signed relative losses. -/
theorem dyadic_loss (P : ℕ → ℝ) (pos : ∀ j, 0 < P j) (L : ℕ) :
    P 0 ≤ 2^L * Real.exp (∑ j ∈ range L, (P j / (2*P (j+1)) - 1)) * P L := by
  induction L with
  | zero => simp
  | succ L ih =>
    let t := P L / (2 * P (L+1)) - 1
    have step : P L ≤ Real.exp t * (2*P (L+1)) := by
      apply (div_le_iff₀ (by have := pos (L+1); positivity : 0 < 2 * P (L+1))).mp
      simpa only [t,sub_add_cancel] using Real.add_one_le_exp t
    rw [sum_range_succ, Real.exp_add, pow_succ]
    refine ih.trans ((mul_le_mul_of_nonneg_left step (by positivity)).trans ?_)
    unfold t
    exact le_of_eq (by ring)

/-- Once the modulus exceeds the box sum, the test is exact. -/
theorem exact_bit {N L a b : ℕ} (big : 2*N < 2^L) (ha : a ≤ N) (hb : b ≤ N)
    (eq : σ 1 a = σ 1 b) (lo : 2*a < σ 1 a) (hi : σ 1 a < 2*b) :
    σ 1 a ≡ a + b [MOD 2^L] ↔ a ≤ b ∧ IsAmicable a b := by
  constructor
  · intro h
    have value := h.eq_of_lt_of_lt (by omega) (by omega)
    exact ⟨by omega,value,eq.symm.trans value,by omega⟩
  · rintro ⟨_,h⟩
    rw [h.left]

theorem main : H1 → H2 → OMA.R_Erdos830_erdos_830_parts_ii_R1.H2 := by
  intro supply bias ε hε
  have half : 0 < ε/2 := by positivity
  have margin := (tendsto_rpow_atTop half).eventually_ge_atTop 8
  have cutoff := (tendsto_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).eventually_ge_atTop 220
  filter_upwards [supply,bias (ε/2) half,margin,cutoff,eventually_ge_atTop (284:ℝ)]
    with x hf hsum spread h220 hx
  let box := Icc 1 ⌊x⌋₊ ×ˢ Icc 1 ⌊x⌋₊
  let C := box.filter fun (a,b) =>
    σ 1 a = σ 1 b ∧ 2*a < σ 1 a ∧ σ 1 a < 2*b ∧ σ 1 a ≤ 2*⌊x⌋₊
  let large := fun r : ℕ × ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ r.1 ∧ x^((2:ℝ)/3) < (p:ℝ)
  let S := C.filter (fun r => ¬ large r)
  let P := fun j : ℕ => ((S.filter fun r =>
    σ 1 r.1 ≡ r.1 + r.2 [MOD 2^j]).card : ℝ)
  let L := Nat.log 2 (2*⌊x⌋₊) + 1
  let R := box.filter fun (a,b) =>
    a ≤ b ∧ IsAmicable a b ∧ ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p∣a ∧ q∣b ∧
      x^((2:ℝ)/3)<(p:ℝ) ∧ x^((2:ℝ)/3)<(q:ℝ))
  change (C.card : ℝ) ≤ x^(1+ε) * (R.card : ℝ)
  change (∑ j ∈ range L, (P j / (2*P (j+1)) - 1)) ≤ ε/2 * Real.log x at hsum
  change 8 ≤ x^(ε/2) at spread
  change 220 ≤ x^((2:ℝ)/3) at h220
  have xp : 0 < x := by linarith
  have fl : 284 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have pp (j : ℕ) : 0 < P j := by
    apply Nat.cast_pos.mpr
    refine card_pos.mpr ⟨(220,284),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by decide,by dsimp; omega⟩,
        mem_Icc.mpr ⟨by decide,fl⟩⟩,?_⟩,?_⟩,?_⟩⟩
    · change 504 = 504 ∧ 2*220 < 504 ∧ 504 < 2*284 ∧ 504 ≤ 2*⌊x⌋₊
      omega
    · rintro ⟨p,_,dvd,gt⟩
      have hp : p ≤ 220 := Nat.le_of_dvd (by decide) dvd
      exact gt.not_ge ((Nat.cast_le.mpr hp).trans (by push_cast; exact h220))
    · exact Nat.ModEq.refl 504
  have start : (C.card : ℝ) ≤ 2 * P 0 := by
    have init : P 0 = S.card := by simp [P,Nat.modEq_one]
    rw [init]
    obtain ⟨s,F,cap,fib,lower⟩ := hf
    have hF : F.card * F.card ≤ C.card :=
      OMA.R_Erdos830_erdos_830_parts_ii_R1.candidate_count_of_fiber x s F cap fib
    have total : 2*x^((4:ℝ)/3) ≤ C.card := lower.trans (by exact_mod_cast hF)
    have bad := large_bound x (by linarith) (C.filter large)
      (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1)
      (fun r h => by
        rcases r with ⟨a,b⟩
        exact (mem_filter.mp (mem_filter.mp h).1).2.1)
      (fun _ h => (mem_filter.mp h).2)
    have split : ((C.filter large).card : ℝ) + S.card = C.card := by
      exact_mod_cast (card_filter_add_card_filter_not (s:=C) large)
    linarith only [total,bad,split]
  have finish : P L ≤ R.card := by
    apply Nat.cast_le.mpr
    apply card_le_card
    rintro ⟨a,b⟩ h
    obtain ⟨hS,test⟩ := mem_filter.mp h
    obtain ⟨hc,small⟩ := mem_filter.mp hS
    obtain ⟨inbox,eq,lo,hi,_⟩ := mem_filter.mp hc
    obtain ⟨ha,hb⟩ := mem_product.mp inbox
    have hit := (exact_bit (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*⌊x⌋₊))
      (mem_Icc.mp ha).2 (mem_Icc.mp hb).2 eq lo hi).mp test
    refine mem_filter.mpr ⟨inbox,hit.1,hit.2,?_⟩
    rintro ⟨p,q,hp,_,ha,_,gt,_⟩
    exact small ⟨p,hp,ha,gt⟩
  have modulus : (2:ℝ)^L ≤ 4*x := by
    have bound : 2^L ≤ 4*⌊x⌋₊ := by
      have h := Nat.pow_log_le_self 2 (show 2*⌊x⌋₊ ≠ 0 by omega)
      unfold L
      rw [pow_succ]
      omega
    exact (show (2:ℝ)^L ≤ 4*⌊x⌋₊ by exact_mod_cast bound).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le xp.le) (by norm_num))
  have factor := Real.exp_le_exp.mpr hsum
  rw [mul_comm (ε/2), ← Real.rpow_def_of_pos xp] at factor
  calc
    _ ≤ 2 * (2^L * Real.exp (∑ j ∈ range L, (P j / (2*P (j+1)) - 1)) * P L) :=
      start.trans (mul_le_mul_of_nonneg_left (dyadic_loss P pp L) (by norm_num))
    _ ≤ 2 * (4*x * x^(ε/2) * R.card) := by have := pp L; gcongr
    _ = 8 * (x * x^(ε/2) * R.card) := by ring
    _ ≤ x^(ε/2) * (x * x^(ε/2) * R.card) := by gcongr
    _ = _ := by
      rw [show 1+ε = 1+(ε/2+ε/2) by ring,Real.rpow_add xp,Real.rpow_one,Real.rpow_add xp]
      ring

end OMA.R_Erdos830_erdos_830_parts_ii_R1_H2_R1
