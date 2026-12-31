import OMAStatements.S_mo_478578
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Proof of `main`

We prove `restrictedSum p a b c % 2 = parityFormula p a b c % 2` for every odd prime `p`
and integers `a, b, c`:
1. If `p ∣ a ∧ p ∣ b ∧ p ∣ c`, both sides vanish.
2. Otherwise, we split the unrestricted sum over `1 ≤ j < k < p` into `restrictedSum` plus
   the excluded sum over pairs with `p ∣ form a b c j k`.
3. In `ZMod 2`, the unrestricted sum simplifies by induction on `m = p / 2` to
   `a * m^2 + b * (m.choose 2)`.
4. Partitioning the excluded pairs by `r ≡ j * k⁻¹ (mod p)` (`r ∈ slopes p a b c`) and
   further by parities `(j % 2, k % 2) = (e, f)` puts each non-trivial parity bucket in
   explicit bijection with the integer interval counted by `parityCount p r e f`.
-/

namespace Proof478578

open Finset
open OMA.S_mo_478578
open OMA.S_mo_478578 renaming form → Qf, restrictedSum → rsQ, parityCount → pcQ, parityFormula → pfQ, slopes → slQ
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → izQ
open _root_.Finset renaming sum_congr → sC, mem_filter → mF, mem_Ico → mI, sum_Ico_succ_top → topI, sum_filter → sF, sum_add_distrib → sA
open _root_.Int renaming toNat_of_nonneg → tN, ediv_lt_iff_lt_mul → edL, le_ediv_iff_mul_le → edR


lemma zmod2_sq : ∀ x : ZMod 2, x^2 = x := by decide

lemma zTwo : (2 : ZMod 2) = 0 := rfl

lemma pairS (m : ℕ) (f : ℕ → ZMod 2) :
    ∑ k ∈ Ico 1 (2*(m+1)+1), f k =
    (∑ k ∈ Ico 1 (2*m+1), f k) + (f (2*m+1) + f (2*m+2)) := by
  rw [show 2*(m+1)+1=2*m+2+1 by omega,
    topI (by omega : 1 ≤ 2*m+2),topI (by omega : 1 ≤ 2*m+1),add_assoc]

lemma sumJ (m : ℕ) :
    (∑ j ∈ Ico 1 (2 * m + 1), (j : ZMod 2)) = (m : ZMod 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pairS m, ih]
    push_cast
    simp [zTwo]

lemma joint (a b c : ZMod 2) (m : ℕ) :
    ∑ k ∈ Ico 1 (2*m+1), ∑ j ∈ Ico 1 k, (a*j+b*j*k+c*k) =
    a*m^2 + b*(m.choose 2 : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pairS m,ih]
    have h : (∑ j ∈ Ico 1 (2*m+2), (j : ZMod 2)) = (m : ZMod 2)+1 := by
      rw [topI (by omega : 1 ≤ 2*m+1),sumJ]
      push_cast
      simp [zTwo]
    have h1 : ((2*m+1 : ℕ) : ZMod 2) = 1 := by push_cast; simp [zTwo]
    have h2 : ((2*m+2 : ℕ) : ZMod 2) = 0 := by push_cast; simp [zTwo]
    simp only [h1,h2,mul_zero,mul_one,add_zero,sA,← mul_sum,sumJ,h,sum_const,
      nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel,Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    simp only [zTwo,zero_mul,add_zero]
    ring

lemma sumU {p : ℕ} (hp_odd : Odd p) (a b c : ℤ) :
    ((∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k, Qf a b c j k : ℤ) : ZMod 2) =
      ((a * ((p / 2 : ℕ) : ℤ) ^ 2 + b * (((p / 2).choose 2 : ℕ) : ℤ) : ℤ) : ZMod 2) := by
  have hp_eq : 2 * (p / 2) + 1 = p := by
    have hmod := Nat.odd_iff.mp hp_odd
    omega
  conv_lhs => rw [← hp_eq]
  set m := p / 2
  push_cast
  simp only [Qf]
  push_cast
  conv_lhs => simp only [zmod2_sq]
  exact joint _ _ _ m

lemma sizeI (L U d : ℤ) (hd : 0 < d) (hLU : L ≤ U) :
    ((Finset.range (U / d - L / d).toNat).card : ℤ) = U / d - L / d := by
  have hdiv : L / d ≤ U / d := Int.ediv_le_ediv hd hLU
  rw [Finset.card_range, tN (sub_nonneg.mpr hdiv)]

lemma memD (L U d : ℤ) (n : ℕ) (hd : 0 < d) :
    n ∈ Finset.range (U / d - L / d).toNat ↔
      L < d * (L / d + 1 + (n : ℤ)) ∧ d * (L / d + 1 + (n : ℤ)) ≤ U := by
  rw [Finset.mem_range, Int.lt_toNat]
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · rw [mul_comm d _, ← edL hd]
      omega
    · rw [mul_comm d _, ← edR hd]
      omega
  · rintro ⟨_, h2⟩
    rw [mul_comm d _, ← edR hd] at h2
    omega

def uppP (p : ℕ) : Finset (ℕ × ℕ) :=
  (Ico 1 p ×ˢ Ico 1 p).filter (λ x ↦ x.2 < x.1)

lemma memP {p k j : ℕ} :
    (k, j) ∈ uppP p ↔ 1 ≤ j ∧ j < k ∧ k < p := by
  simp only [uppP, mF, mem_product, mI]
  omega

lemma sumP {M : Type*} [AddCommMonoid M] (p : ℕ) (f : ℕ → ℕ → M) :
    (∑ x ∈ uppP p, f x.1 x.2) = ∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k, f k j := by
  rw [uppP, sF, sum_product]
  refine sC rfl λ k hk ↦ ?_
  rw [← sF]
  congr 1
  ext j
  rw [mI] at hk
  simp only [mF, mI]
  omega

lemma sizeB {p r e f : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (he : e < 2) (hf : f < 2) :
    (((uppP p).filter
      (λ x : ℕ × ℕ => (p : ℤ) ∣ (x.2 : ℤ) - (r : ℤ) * (x.1 : ℤ) ∧
        x.2 % 2 = e ∧ x.1 % 2 = f)).card : ℤ) =
      pcQ p r e f := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hd_pos : (0 : ℤ) < 2 * (p : ℤ) := by omega
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hp_eq : 2 * (p / 2) + 1 = p := by omega
  let S := ((uppP p).filter
    (λ x : ℕ × ℕ => (p : ℤ) ∣ (x.2 : ℤ) - (r : ℤ) * (x.1 : ℤ) ∧
      x.2 % 2 = e ∧ x.1 % 2 = f))
  have hS_eq : (S.card : ℤ) = ∑ k ∈ (Ico 1 p).filter (λ k ↦ k % 2 = f),
      (((Ico 1 k).filter (λ j ↦ j % 2 = e ∧ (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * (k : ℤ))).card : ℤ) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    simp only [S, sF, Nat.cast_one]
    rw [sumP p (λ k j ↦
      if (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * (k : ℤ) ∧ j % 2 = e ∧ k % 2 = f then (1 : ℤ) else 0)]
    refine sC rfl λ k _ ↦ ?_
    by_cases hkf : k % 2 = f
    · simp only [hkf, ↓reduceIte, and_true, card_eq_sum_ones, Nat.cast_sum, sF,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine sC rfl λ j _ ↦ ?_
      simp [and_comm]
    · simp [hkf]
  rw [hS_eq]
  have h_reidx : (∑ k ∈ (Ico 1 p).filter (λ k ↦ k % 2 = f),
      (((Ico 1 k).filter (λ j ↦ j % 2 = e ∧ (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * (k : ℤ))).card : ℤ)) =
      ∑ i ∈ range (p / 2),
        (((Ico 1 (2 * i + (2 - f))).filter
          (λ j ↦ j % 2 = e ∧ (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * ((2 * i + (2 - f) : ℕ) : ℤ))).card : ℤ) := by
    symm
    refine sum_nbij' (λ i ↦ 2 * i + (2 - f)) (λ k ↦ (k - (2 - f)) / 2) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range] at hi
      rw [mF, mI]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [mF, mI] at hk
      rw [mem_range]
      omega
    · intro i _; omega
    · intro k hk
      rw [mF, mI] at hk
      omega
    · intro i _; rfl
  rw [h_reidx]
  simp only [pcQ, floorSum]
  rw [← sum_sub_distrib]
  refine sC rfl λ i _ ↦ ?_
  let k : ℕ := 2 * i + (2 - f)
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  let offset : ℤ := (p : ℤ) * ((e : ℤ) - (r : ℤ) * (f : ℤ))
  let j₀ : ℤ := (r : ℤ) * (k : ℤ) + offset
  let L : ℤ := j₀ - (k : ℤ)
  let U : ℤ := j₀ - 1
  have hLU : L ≤ U := by dsimp [L, U]; omega
  have hL_eq : L = 2 * ((r : ℤ) - 1) * (i : ℤ) +
      (((r : ℤ) - 1) * (2 - (f : ℤ)) + (p : ℤ) * ((e : ℤ) - (r : ℤ) * (f : ℤ))) := by
    dsimp [L, j₀, k, offset]
    have hf_cast : ((2 - f : ℕ) : ℤ) = 2 - (f : ℤ) := by omega
    rw [hf_cast]
    ring
  have hU_eq : U = 2 * (r : ℤ) * (i : ℤ) +
      ((r : ℤ) * (2 - (f : ℤ)) + (p : ℤ) * ((e : ℤ) - (r : ℤ) * (f : ℤ)) - 1) := by
    dsimp [U, j₀, k, offset]
    have hf_cast : ((2 - f : ℕ) : ℤ) = 2 - (f : ℤ) := by omega
    rw [hf_cast]
    ring
  rw [← hU_eq, ← hL_eq, ← sizeI L U (2 * (p : ℤ)) hd_pos hLU]
  congr 1
  let tOf : ℕ → ℤ := λ n ↦ L / (2 * (p : ℤ)) + 1 + (n : ℤ)
  have bounds (n : ℕ) (hn : n ∈ Finset.range
      (U / (2 * (p : ℤ)) - L / (2 * (p : ℤ))).toNat) :
      1 ≤ j₀ - 2 * (p : ℤ) * tOf n ∧ j₀ - 2 * (p : ℤ) * tOf n < (k : ℤ) := by
    rw [memD L U (2 * (p : ℤ)) n hd_pos] at hn
    change L < 2 * (p : ℤ) * tOf n ∧ 2 * (p : ℤ) * tOf n ≤ U at hn
    dsimp only [U, L] at hn
    omega
  symm
  refine card_nbij (λ n ↦ (j₀ - 2 * (p : ℤ) * tOf n).toNat) ?_ ?_ ?_
  · intro n hn
    obtain ⟨ht1, htk⟩ := bounds n hn
    rw [mem_coe, mF, mI]
    dsimp only
    have hval : ((j₀ - 2 * (p : ℤ) * tOf n).toNat : ℤ) = j₀ - 2 * (p : ℤ) * tOf n :=
      tN (by omega)
    refine ⟨⟨by omega, by dsimp [k] at htk; omega⟩, ?_, ?_⟩
    · have hk_mod2 : (k : ℤ) % 2 = (f : ℤ) := by dsimp [k]; omega
      have hp_mod2' : (p : ℤ) % 2 = 1 := by omega
      obtain ⟨u, hu⟩ : ∃ u : ℤ, (k : ℤ) - (f : ℤ) = 2 * u := ⟨((k : ℤ) - (f : ℤ)) / 2, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v : ℤ, (p : ℤ) - 1 = 2 * v := ⟨((p : ℤ) - 1) / 2, by omega⟩
      have hdiff_even : j₀ - 2 * (p : ℤ) * tOf n =
          (e : ℤ) + 2 * ((r : ℤ) * u + v * ((e : ℤ) - (r : ℤ) * (f : ℤ)) - (p : ℤ) * tOf n) := by
        have hk' : (k : ℤ) = (f : ℤ) + 2 * u := by omega
        have hp' : (p : ℤ) = 1 + 2 * v := by omega
        dsimp [j₀, offset]
        rw [hk', hp']
        ring
      have hmod' : (((j₀ - 2 * (p : ℤ) * tOf n).toNat : ℤ) % 2) = (e : ℤ) := by
        rw [hval, hdiff_even]
        omega
      exact_mod_cast hmod'
    · refine ⟨(e : ℤ) - (r : ℤ) * (f : ℤ) - 2 * tOf n, ?_⟩
      rw [hval]
      dsimp [j₀, offset, k]
      have hf_cast : ((2 - f : ℕ) : ℤ) = 2 - (f : ℤ) := by omega
      rw [hf_cast]
      ring
  · intro x hx y hy eq
    have h := congrArg Int.ofNat eq
    change ((j₀ - 2 * (p : ℤ) * tOf x).toNat : ℤ) =
      ((j₀ - 2 * (p : ℤ) * tOf y).toNat : ℤ) at h
    rw [tN (le_trans (by decide) (bounds x hx).1),
      tN (le_trans (by decide) (bounds y hy).1)] at h
    have ht : tOf x = tOf y := mul_left_cancel₀ hd_pos.ne' (sub_right_inj.mp h)
    dsimp [tOf] at ht
    omega
  · intro j hj
    rw [mem_coe, mF, mI] at hj
    rcases hj with ⟨⟨hj1, hjk⟩, hje, q, hq⟩
    have hk_mod2 : (k : ℤ) % 2 = (f : ℤ) := by dsimp [k]; omega
    have hj_mod2 : (j : ℤ) % 2 = (e : ℤ) := by omega
    have hp_mod2' : (p : ℤ) % 2 = 1 := by omega
    have h_even : 2 ∣ ((e : ℤ) - (r : ℤ) * (f : ℤ) - q) := by
      obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℤ, (j : ℤ) - (e : ℤ) = 2 * u₁ := ⟨((j : ℤ) - (e : ℤ)) / 2, by omega⟩
      obtain ⟨u₂, hu₂⟩ : ∃ u₂ : ℤ, (k : ℤ) - (f : ℤ) = 2 * u₂ := ⟨((k : ℤ) - (f : ℤ)) / 2, by omega⟩
      obtain ⟨u₃, hu₃⟩ : ∃ u₃ : ℤ, (p : ℤ) - 1 = 2 * u₃ := ⟨((p : ℤ) - 1) / 2, by omega⟩
      refine ⟨-u₁ + (r : ℤ) * u₂ + u₃ * q, ?_⟩
      calc
        (e : ℤ) - (r : ℤ) * (f : ℤ) - q
          = ((j : ℤ) - (r : ℤ) * (k : ℤ)) - q - ((j : ℤ) - (e : ℤ)) +
              (r : ℤ) * ((k : ℤ) - (f : ℤ)) := by ring
        _ = ((p : ℤ) - 1) * q - ((j : ℤ) - (e : ℤ)) + (r : ℤ) * ((k : ℤ) - (f : ℤ)) := by
              rw [hq]; ring
        _ = 2 * (-u₁ + (r : ℤ) * u₂ + u₃ * q) := by rw [hu₁, hu₂, hu₃]; ring
    let t : ℤ := ((e : ℤ) - (r : ℤ) * (f : ℤ) - q) / 2
    have h2t : 2 * t = (e : ℤ) - (r : ℤ) * (f : ℤ) - q := Int.mul_ediv_cancel' h_even
    have h2pt : 2 * (p : ℤ) * t = offset - (p : ℤ) * q := by
      calc
        2 * (p : ℤ) * t = (p : ℤ) * (2 * t) := by ring
        _ = (p : ℤ) * ((e : ℤ) - (r : ℤ) * (f : ℤ) - q) := by rw [h2t]
        _ = offset - (p : ℤ) * q := by dsimp [offset]; ring
    have hj_int : (j : ℤ) = (r : ℤ) * (k : ℤ) + (p : ℤ) * q := by
      change (j : ℤ) - (r : ℤ) * (k : ℤ) = (p : ℤ) * q at hq
      omega
    have hjk' : (j : ℤ) < (k : ℤ) := by dsimp [k]; omega
    have hL_lt : L < 2 * (p : ℤ) * t := by dsimp [L, j₀]; rw [h2pt]; omega
    have hU_le : 2 * (p : ℤ) * t ≤ U := by dsimp [U, j₀]; rw [h2pt]; omega
    have hL_div : L / (2 * (p : ℤ)) < t := by
      rw [edL hd_pos, mul_comm t _]
      exact hL_lt
    have ht_nonneg : 0 ≤ t - L / (2 * (p : ℤ)) - 1 := by omega
    have hn_eq : tOf ((t - L / (2 * (p : ℤ)) - 1).toNat) = t := by
      dsimp [tOf]
      rw [tN ht_nonneg]
      ring
    refine ⟨(t - L / (2 * (p : ℤ)) - 1).toNat, ?_, ?_⟩
    · rw [mem_coe, memD L U (2 * (p : ℤ)) _ hd_pos]
      change L < 2 * (p : ℤ) * tOf _ ∧ 2 * (p : ℤ) * tOf _ ≤ U
      rw [hn_eq]
      exact ⟨hL_lt, hU_le⟩
    · dsimp only
      rw [hn_eq, h2pt]
      have heq : j₀ - (offset - (p : ℤ) * q) = (j : ℤ) := by dsimp [j₀]; omega
      rw [heq, Int.toNat_natCast]

lemma sumF {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (a b c : ℤ) (r : ℕ) :
    ((∑ x ∈ (uppP p).filter
        (λ x : ℕ × ℕ => (p : ℤ) ∣ (x.2 : ℤ) - (r : ℤ) * (x.1 : ℤ)),
        Qf a b c x.2 x.1 : ℤ) : ZMod 2) =
      ((a * pcQ p r 1 0 +
        c * pcQ p r 0 1 +
        (a + b + c) * pcQ p r 1 1 : ℤ) : ZMod 2) := by
  let B := (uppP p).filter
    (λ x : ℕ × ℕ => (p : ℤ) ∣ (x.2 : ℤ) - (r : ℤ) * (x.1 : ℤ))
  have hc (e f : ℕ) (he : e < 2 := by decide) (hf : f < 2 := by decide) :
      pcQ p r e f = ∑ x ∈ B, if x.2 % 2 = e ∧ x.1 % 2 = f then (1 : ℤ) else 0 := by
    rw [← sF]
    simpa [B, filter_filter, and_assoc] using
      (sizeB (r := r) hp hp_odd he hf).symm
  erw [hc 1 0, hc 0 1, hc 1 1]
  simp only [Finset.mul_sum, ← sA, Int.cast_sum]
  refine sC rfl λ x _ ↦ ?_
  have hh (n e : ℕ) (h : n % 2 = e) : (n : ZMod 2) = (e : ZMod 2) :=
    (ZMod.natCast_eq_natCast_iff' n e 2).mpr (by omega)
  unfold Qf
  push_cast
  rcases Nat.mod_two_eq_zero_or_one x.1 with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one x.2 with g | g <;>
    norm_num [h, g, hh _ _ h, hh _ _ g]

lemma sumE {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (a b c : ℤ) :
    ((∑ k ∈ Ico 1 p, ∑ j ∈ (Ico 1 k).filter (λ j : ℕ => (p : ℤ) ∣ Qf a b c j k),
        Qf a b c j k : ℤ) : ZMod 2) =
      ((∑ r ∈ slQ p a b c,
        (a * pcQ p r 1 0 +
         c * pcQ p r 0 1 +
         (a + b + c) * pcQ p r 1 1) : ℤ) : ZMod 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let P := (uppP p).filter
    (λ x : ℕ × ℕ => (p : ℤ) ∣ Qf a b c x.2 x.1)
  have hP_sum : (∑ k ∈ Ico 1 p, ∑ j ∈ (Ico 1 k).filter (λ j : ℕ => (p : ℤ) ∣ Qf a b c j k),
      Qf a b c j k) = ∑ x ∈ P, Qf a b c x.2 x.1 := by
    symm
    simp only [P, sF]
    rw [sumP p (λ k j ↦ if (p : ℤ) ∣ Qf a b c j k then Qf a b c j k else 0)]
  rw [hP_sum]
  let rOf : ℕ × ℕ → ℕ := λ x ↦ ((x.2 : ZMod p) * (x.1 : ZMod p)⁻¹).val
  letI : Fact p.Prime := ⟨hp⟩
  have nz (x) (hx : x ∈ uppP p) : (x.1 : ZMod p) ≠ 0 := by
    have hx' := memP.1 hx
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hx'.2.2
  have slope (x) (hx : x ∈ uppP p) (r : ℕ) (hr : r < p) :
      rOf x = r ↔ (p : ℤ) ∣ (x.2 : ℤ) - (r : ℤ) * x.1 := by
    rw [← izQ]
    push_cast
    rw [sub_eq_zero]
    constructor
    · rintro rfl
      simp only [rOf, ZMod.natCast_zmod_val,mul_assoc,inv_mul_cancel₀ (nz x hx),mul_one]
    · intro e
      dsimp [rOf]
      rw [e,mul_assoc,mul_inv_cancel₀ (nz x hx),mul_one,ZMod.val_natCast_of_lt hr]
  have formEq (x) (hx : x ∈ uppP p) :
      (p : ℤ) ∣ Qf a b c x.2 x.1 ↔ (p : ℤ) ∣ Qf a b c (rOf x) 1 := by
    have e : (x.2 : ZMod p) = (rOf x : ZMod p)*x.1 := by
      simp only [rOf,ZMod.natCast_zmod_val,mul_assoc,inv_mul_cancel₀ (nz x hx),mul_one]
    have h : (Qf a b c x.2 x.1 : ZMod p) = (x.1 : ZMod p)^2 * (Qf a b c (rOf x) 1 : ZMod p) := by
      simp only [Qf]
      push_cast
      rw [e]
      ring
    rw [← izQ,← izQ,h]
    simp [nz x hx]
  have h_maps : ∀ x ∈ P, rOf x ∈ slQ p a b c := by
    intro x hx
    obtain ⟨hx,hd⟩ := mF.1 hx
    exact mF.2 ⟨mem_range.2 (ZMod.val_lt _),(formEq x hx).1 hd⟩
  have h_fib := Finset.sum_fiberwise_of_maps_to h_maps (λ x ↦ Qf a b c x.2 x.1)
  rw [← h_fib]
  push_cast
  refine sC rfl λ r hr ↦ ?_
  have hfib_eq : P.filter (λ x ↦ rOf x = r) =
      (uppP p).filter
        (λ x : ℕ × ℕ => (p : ℤ) ∣ (x.2 : ℤ) - (r : ℤ) * (x.1 : ℤ)) := by
    rw [slQ, mF, mem_range] at hr
    rcases hr with ⟨hrp, hr_dvd⟩
    ext x
    simp only [P, mF]
    constructor
    · rintro ⟨⟨hx,_⟩,he⟩
      exact ⟨hx,(slope x hx r hrp).1 he⟩
    · rintro ⟨hx,hd⟩
      have he := (slope x hx r hrp).2 hd
      subst r
      exact ⟨⟨hx,(formEq x hx).2 hr_dvd⟩,rfl⟩
  rw [hfib_eq]
  have hf := sumF hp hp_odd a b c r
  push_cast at hf
  exact hf

lemma main_proof :
    ∀ (p : ℕ) (a b c : ℤ), p.Prime → Odd p →
      rsQ p a b c % 2 =
        pfQ p a b c % 2 := by
  intro p a b c hp hp_odd
  by_cases h_all : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c
  · have h_rhs : pfQ p a b c = 0 := by
      simp [pfQ, h_all]
    have h_lhs : rsQ p a b c = 0 := by
      dsimp [rsQ]
      refine sum_eq_zero λ k _ ↦ sum_eq_zero λ j hj ↦ ?_
      rw [mF] at hj
      exfalso
      apply hj.2
      dsimp [Qf]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left h_all.1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h_all.2.1 _) _))
        (dvd_mul_of_dvd_left h_all.2.2 _)
    rw [h_lhs, h_rhs]
  · change rsQ p a b c ≡ pfQ p a b c [ZMOD (2 : ℕ)]
    rw [← ZMod.intCast_eq_intCast_iff]
    have hsplit : (∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k, Qf a b c j k) =
        rsQ p a b c +
        ∑ k ∈ Ico 1 p, ∑ j ∈ (Ico 1 k).filter (λ j : ℕ => (p : ℤ) ∣ Qf a b c j k),
          Qf a b c j k := by
      dsimp [rsQ]
      rw [← sA]
      refine sC rfl λ k _ ↦ ?_
      rw [add_comm]
      exact (sum_filter_add_sum_filter_not (Ico 1 k)
        (λ j : ℕ => (p : ℤ) ∣ Qf a b c j k)
        (λ j : ℕ => Qf a b c j k)).symm
    have h_unr := sumU hp_odd a b c
    have h_exc := sumE hp hp_odd a b c
    have h_pf : pfQ p a b c =
        a * ((p / 2 : ℕ) : ℤ) ^ 2 + b * (((p / 2).choose 2 : ℕ) : ℤ) -
          (∑ r ∈ slQ p a b c,
            (a * pcQ p r 1 0 +
             c * pcQ p r 0 1 +
             (a + b + c) * pcQ p r 1 1)) := by
      simp [pfQ, h_all]
    rw [h_pf]
    have hsplit_cast : ((rsQ p a b c : ℤ) : ZMod 2) =
        ((∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k, Qf a b c j k : ℤ) : ZMod 2) -
        ((∑ k ∈ Ico 1 p, ∑ j ∈ (Ico 1 k).filter (λ j : ℕ => (p : ℤ) ∣ Qf a b c j k),
          Qf a b c j k : ℤ) : ZMod 2) := by
      have := congrArg (Int.cast (R := ZMod 2)) hsplit
      push_cast at this ⊢
      exact eq_sub_of_add_eq this.symm
    rw [hsplit_cast, h_unr, h_exc]
    push_cast
    rfl

end Proof478578

theorem OMA.solution : type_of% @OMA.S_mo_478578.main :=
  Proof478578.main_proof
