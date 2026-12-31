import OMAReductions.R_arxiv_1801_04770_R2_H1_R2_H1_R1
import Mathlib

/-!
# A sextic and a height bound, separated from the trace witness
Source: https://github.com/lefttosolve2/open-math-agents/pull/403538
Source: https://arxiv.org/abs/1801.04770, Conjecture 32
Credit: @Antimony67

The prime thirteen is isolated as a sixth-degree polynomial. Its
variable may be any positive multiple of twenty-five. This allows
a descent in the real cyclotomic field of conductor thirteen.

For all larger primes needed here, the square class estimate now has
the much weaker constant 2^720 and starts at 3^19. The trace identity
forces g^(6p-50) below 2^720. A finite list of recurrence tests
then suffices, including the boundary p=19. The conclusion supplies
the local prime and the exceptional multiplicity, using the reverse
implication of the parent reduction.

The second hypothesis is a separate problem about a single integer.
Its analytic motivation is the quadratic spectral method of OpenAI
and the relative flat inequality formalized by Xiru An at
https://github.com/dawncx0825/JSP-000300-Lean . Neither is assumed
as an imported result by this reduction.
-/

namespace OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1_H4_R1
open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2 OMA.R_arxiv_1801_04770_R2_H1_R2
open OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1

def H1 : Prop :=
  ∀ z : ℤ, ∀ t : ℕ, 0 < z → ¬13 ∣ t → (25:ℤ) ∣ z →
    (t:ℤ)^5 ≠ z^6-z^5-5*z^4+4*z^3+6*z^2-3*z-1

def H2 : Prop :=
  ∀ a d : ℕ, 3^19≤a → 0<d →
      (∃ w : ℤ, (d:ℤ)*((a:ℤ)^10-2)=w^2) → a^6≤2^720*d^5

lemma explicit13 (z : ℤ) (F : ℕ → ℕ)
    (hz : F 0=1) (ho : (F 1:ℤ)=z-1)
    (hr : ∀ i, (F (i+2):ℤ)=z*F (i+1)-F i) :
    (F 6:ℤ)=z^6-z^5-5*z^4+4*z^3+6*z^2-3*z-1 := by
  have h₂ := hr 0
  have h₃ := hr 1
  have h₄ := hr 2
  have h₅ := hr 3
  have h₆ := hr 4
  norm_num only [Nat.reduceAdd] at h₂ h₃ h₄ h₅ h₆
  rw [h₆,h₅,h₄,h₃,h₂,ho,hz,Nat.cast_one]
  ring

lemma case13 {g t : ℕ} (hg : 3≤g)
    (he : (T ℤ 13).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10) :
    let z := 2*((g:ℤ)^10-1)
    (t:ℤ)^5=z^6-z^5-5*z^4+4*z^3+6*z^2-3*z-1 := by
  have h := fifth_value hg (by decide : 13=2*6+1) (t:=t) (by simpa only [Nat.cast_ofNat] using he)
  obtain ⟨F,hf,hF⟩ := h
  have hx : 3≤g^10 := (show 3≤3^10 by decide).trans (Nat.pow_le_pow_left hg 10)
  have h₁ := (half_polys hx F hf).1
  have hr := trace_rec hx F hf
  push_cast at h₁ hr
  have hh := explicit13 (2*((g:ℤ)^10-1)) F (half_zero hx F hf) (by linarith only [h₁]) hr
  rw [hF,Nat.cast_pow] at hh
  exact hh


theorem exclude_thirteen (h₁ : H1) {g t : ℕ} (hg : 3≤g) (hf : ¬13 ∣ t) :
    (T ℤ 13).eval ((g:ℤ)^10-1)+1≠((g*t:ℕ):ℤ)^10 := by
  intro he
  have he' : (T ℤ ((13:ℕ):ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10 := he
  have hz : (25:ℤ) ∣ (g:ℤ)^10-1 := by
    rcases tenth_mod g with h|h|h
    · have hd : (5:ℤ) ∣ (g:ℤ)^10 := by omega
      have hv : 5 ∣ g^10 := by exact_mod_cast hd
      have := five_seed hg (by decide : Nat.Prime 13) (by decide) (by decide) (by decide)
        (Nat.prime_five.dvd_of_dvd_pow hv) he'
      omega
    · omega
    have := near_minus (by decide : Nat.Prime 13) (by decide) (by decide) (by decide) h he'
    omega
  have hb : 3^10≤(g:ℤ)^10 := by exact_mod_cast Nat.pow_le_pow_left hg 10
  exact h₁ (2*((g:ℤ)^10-1)) t (by omega) hf (dvd_mul_of_dvd_right hz _) (case13 hg he)

lemma from_height {g p t : ℕ} (hg : 3≤g) (hp : 19≤p) (ho : Odd p)
    (ht : g^(p-1)<t)
    (he : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10)
    (gap : H2) :
    g^(6*p-50)<2^720 := by
  have hgt : g^p<g*t := by
    apply lt_of_eq_of_lt _ (Nat.mul_lt_mul_of_pos_left ht (by omega : 0<g))
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤p)]
  have hs : 3^19 ≤ g*t := (Nat.pow_le_pow_left hg 19).trans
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
  have ha : g^(6*p)<2^720*g^50 := calc
    _ = (g^p)^6 := by rw [← pow_mul,Nat.mul_comm p 6]
    _ < (g*t)^6 := Nat.pow_lt_pow_left hgt (by decide)
    _ ≤ 2^720*d^5 := hgap
    _ ≤ 2^720*(g^10)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 5)
    _ = 2^720*g^50 := by rw [← pow_mul]
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (g^50))
  rw [← pow_add,Nat.sub_add_cancel (by omega : 50≤6*p)]
  exact ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12500000 in
lemma second_box {g p t : ℕ} (hg : 3≤g) (hp : 19≤p) (hpr : p.Prime)
    (hsmall : g^(6*p-50)<2^720)
    (he : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=((g*t:ℕ):ℤ)^10) : False := by
  have cut (r b : ℕ) (hr : r≤6*p-50) (hb : 2^720≤b^r) : g<b := by
    by_contra! h
    exact (not_le_of_gt hsmall) (hb.trans ((Nat.pow_le_pow_left h r).trans
      (Nat.pow_le_pow_right (by omega : 0<g) hr)))
  have hlim : p<85 := by
    by_contra! h
    exact (not_lt_of_ge hg) (cut 460 3 (by omega) (by decide))
  have box : ∀ j : Fin 85, 19≤j.val → j.val.Prime →
      j.val=19 ∨ j.val=23 ∨ j.val=29 ∨ j.val=31 ∨ j.val=37 ∨ j.val=41 ∨ j.val=43 ∨ j.val=47 ∨ j.val=53 ∨ j.val=59 ∨ j.val=61 ∨ j.val=67 ∨ j.val=71 ∨ j.val=73 ∨ j.val=79 ∨ j.val=83 := by decide +kernel
  rcases box ⟨p,hlim⟩ hp hpr with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sieve_finite hg (by decide : 19=2*9+1) he
      (cut 64 2560 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 23=2*11+1) he
      (cut 88 300 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 29=2*14+1) he
      (cut 124 60 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 31=2*15+1) he
      (cut 136 40 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 37=2*18+1) he
      (cut 172 19 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 41=2*20+1) he
      (cut 196 13 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 43=2*21+1) he
      (cut 208 12 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 47=2*23+1) he
      (cut 232 9 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 53=2*26+1) he
      (cut 268 7 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 59=2*29+1) he
      (cut 304 6 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 61=2*30+1) he
      (cut 316 5 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 67=2*33+1) he
      (cut 352 5 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 71=2*35+1) he
      (cut 376 4 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 73=2*36+1) he
      (cut 388 4 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 79=2*39+1) he
      (cut 424 4 (by decide) (by decide)) (by decide +kernel)
  · exact sieve_finite hg (by decide : 83=2*41+1) he
      (cut 448 4 (by decide) (by decide)) (by decide +kernel)

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1.H4 := by
  intro h₁ h₂
  apply OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1.witness_from_exclusion
  intro g p t hg hp ho hl hn hd ht hf he
  by_cases h13 : p=13
  · subst p
    have hnt : ¬13 ∣ t := fun h => (lt_irrefl 13) (hf 13 hp h).1
    exact exclude_thirteen h₁ hg hnt (by simpa only [Nat.cast_ofNat] using he)
  have h₀ : 19≤p := by
    by_contra! hb
    have h : p=13 :=
      (by decide +kernel : ∀ j : Fin 19, 13≤j.val → j.val.Prime → j.val≠17 → j.val=13)
        ⟨p,hb⟩ hl hp hn
    exact h13 h
  exact second_box hg h₀ hp (from_height hg h₀ ho ht he h₂) he

end OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1_H4_R1
