import OMAReductions.R_oeis_a164901_R1

-- Reduction oeis-a164901.R1.H2.R2 of step oeis-a164901.R1.H2
-- Credit: @GearoidDC

namespace OMA.R_oeis_a164901_R1_H2_R2

open OMA.S_oeis_a164901
open OMA.R_oeis_a164901_R1 (ge_self lt_of_idx_lt le_of_idx_le cop a_three a_four
  not_three_dvd absent_prime)
open scoped Classical ComplexConjugate

/- The crossing argument and composite-square criterion are adapted from
   @MBimrose, proofs/oeis-a164901.R1.H1.lean (PR #248842, shortened by
   @cenyejinxi in PR #389759), using the
   structural results of @perturbedmuffin in R1. The forced classes 7 and
   14 modulo 15 come from @Zihanbubu's proposed reduction (PR #327215).
   Here the large-prime step uses a smoothed second moment over odd
   characters. No bound on a particular character is required. -/

/-- A finite certificate of pairs drawn from known terms. -/
def H1 : Prop :=
  let good := fun x : ℕ =>
    x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 7 ∨ x = 13 ∨ (x.Prime ∧ (x % 15 = 7 ∨ x % 15 = 14))
  ∀ p : ℕ, p.Prime → 7 ≤ p → p < 102400 → (p^2+4).Prime → (p%5 = 2 ∨ p%5 = 3) →
    ∃ x y : ℕ, good x ∧ good y ∧ x < y ∧ y < p^2 ∧ p ∣ x+y

/-- At the square scale, the total odd energy is smaller than the contribution
of the principal character. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 102400 ≤ p → (p^2+4).Prime → (p%5 = 2 ∨ p%5 = 3) →
  let S := (Finset.range (p^2)).filter fun x =>
    x.Prime ∧ (x%15 = 7 ∨ x%15 = 14) ∧ ¬ p ∣ x
  let f := fun x : ℕ =>
    let y := (x : ℝ) / (p : ℝ)^2
    ((Real.log x * y * (1-y) : ℝ) : ℂ)
  let B := fun χ : DirichletCharacter ℂ p => ∑ x ∈ S, f x * χ (x : ZMod p)
  (∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ p => χ.Odd), ‖B χ‖^2) < ‖B 1‖^2

theorem one_le_of_isTerm {a : ℕ → ℕ} (ha : IsA164901 a) {x : ℕ} (hx : IsTerm a x) : 1 ≤ x := by
  obtain ⟨n, hn, rfl⟩ := hx
  exact le_trans hn (ge_self ha n hn)

theorem cop_of_terms_lt {a : ℕ → ℕ} (ha : IsA164901 a) {t x y : ℕ}
    (ht : IsTerm a t) (hx : IsTerm a x) (hy : IsTerm a y)
    (hxy : x < y) (hyt : y < t) : Nat.Coprime t (x + y) := by
  have hx1 : 1 ≤ x := one_le_of_isTerm ha hx
  have ht2 : 2 < t := by omega
  obtain ⟨i, hi1, hix⟩ := hx
  obtain ⟨j, hj1, hjy⟩ := hy
  obtain ⟨N, hN1, hNt⟩ := ht
  have hij : i < j := by
    by_contra h
    rcases Nat.lt_or_ge j i with h' | h'
    · have hlt := lt_of_idx_lt ha hj1 h'
      omega
    · have heq : j = i := by omega
      subst heq
      omega
  have hjN : j < N := by
    by_contra h
    have hNj : N ≤ j := by omega
    have hle := le_of_idx_le ha hN1 hNj
    omega
  have hN3 : 3 ≤ N := by
    by_contra h
    have hN : N = 1 ∨ N = 2 := by omega
    rcases hN with rfl | rfl
    · rw [ha.1] at hNt
      omega
    · rw [ha.2.1] at hNt
      omega
  rw [← hNt, ← hix, ← hjy]
  exact cop ha hN3 hi1 hij hjN

theorem composite_square {a : ℕ → ℕ} (ha : IsA164901 a) {t : ℕ}
    (ht : IsTerm a t) (ht1 : t ≠ 1) (htnp : ¬ t.Prime) :
    ∃ p : ℕ, p.Prime ∧ t = p^2 := by
  obtain ⟨N, hN, rfl⟩ := ht
  have aux : ∀ N m, 1 ≤ N → m < a N → 1 < m → (∀ q, q.Prime → q ∣ m → q ∣ a N) →
      ∃ n, 1 ≤ n ∧ n < N ∧ a n = m := by
    intro N m hN hmt hm1 hdiv
    by_contra hnot
    have key : ∀ n, 1 ≤ n → n ≤ N → a n ≤ m := fun n => n.strong_induction_on fun n ih hn hnN => by
      rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
      · exact ha.1.trans_le hm1.le
      · exact ha.2.1.trans_le hm1
      refine (ha.2.2 n h3).2 ⟨(ih (n - 1) (by omega) (by omega) (by omega)).lt_of_ne
        fun h => hnot ⟨n - 1, by omega, by omega, h⟩,
        fun i j hi hij hj => Nat.coprime_of_dvd fun q hq hqm hqs => hq.not_dvd_one ?_⟩
      rw [← (cop ha (show 3 ≤ N by omega) hi hij (by omega)).gcd_eq_one]
      exact Nat.dvd_gcd (hdiv q hq hqm) hqs
    exact (key N hN le_rfl).not_gt hmt
  have hp := Nat.minFac_prime ht1
  have hpt := Nat.minFac_dvd (a N)
  have hsq := Nat.minFac_sq_le_self (hN.trans (ge_self ha N hN)) htnp
  generalize (a N).minFac = p at hp hpt hsq
  rcases hsq.lt_or_eq with h | h
  · obtain ⟨j, hj, hjN, hjp⟩ := aux N _ hN h (one_lt_pow₀ hp.one_lt two_ne_zero)
      fun q hq h => (hq.dvd_of_dvd_pow h).trans hpt
    obtain ⟨i, hi, hij, hip⟩ := aux j p hj (by nlinarith [hp.one_lt]) hp.one_lt
      fun q _ h => hjp ▸ dvd_pow h two_ne_zero
    have := Nat.Coprime.coprime_dvd_left hpt (cop ha (by omega) hi hij hjN)
    simp [hip, hjp, hp.ne_one] at this
  · exact ⟨p,hp,h.symm⟩

theorem exclude {a : ℕ → ℕ} (ha : IsA164901 a) {x y t p : ℕ}
    (hx : IsTerm a x) (hy : IsTerm a y) (ht : IsTerm a t)
    (lt : x < y) (lt' : y < t) (hp : p.Prime) (d : p ∣ t) (e : p ∣ x+y) : False := by
  have copr := cop_of_terms_lt ha ht hx hy lt lt'
  have h := Nat.dvd_gcd d e
  rw [copr.gcd_eq_one] at h
  exact hp.not_dvd_one h

theorem clean_term {a : ℕ → ℕ} (ha : IsA164901 a) {x : ℕ} (hx : IsTerm a x) :
    ¬ 3 ∣ x ∧ ¬ 5 ∣ x := by
  have h3 : ¬ 3 ∣ x := by
    obtain ⟨i, hi, rfl⟩ := hx
    exact not_three_dvd ha i hi
  refine ⟨h3, fun hd => ?_⟩
  have pos := one_le_of_isTerm ha hx
  exact exclude ha (x:=1) (y:=4) ⟨1,by decide,ha.1⟩ ⟨3,by decide,a_three ha⟩ hx
    (by decide) (by omega) (by decide : Nat.Prime 5) hd (by decide)

theorem forced_term {a : ℕ → ℕ} (ha : IsA164901 a) {x : ℕ} (h : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 7 ∨ x = 13 ∨ (x.Prime ∧ (x % 15 = 7 ∨ x % 15 = 14))) : IsTerm a x := by
  have h7 : IsTerm a 7 := ⟨4, by decide, a_four ha⟩
  have h4 : IsTerm a 4 := ⟨3, by decide, a_three ha⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | ⟨pr,hmod⟩
  · exact ⟨1,by decide,ha.1⟩
  · exact ⟨2,by decide,ha.2.1⟩
  · exact h4
  · exact h7
  · by_contra hn
    rcases absent_prime ha 13 (by decide) (by decide) hn with ht | ht
    · exact exclude ha h4 h7 ht (by decide) (by decide) (by decide : Nat.Prime 11)
        (by decide) (by decide)
    · exact (clean_term ha ht).1 (by decide)
  · by_cases eq : x = 7
    · exact eq.symm ▸ h7
    by_contra hn
    rcases absent_prime ha x pr (by omega) hn with ht | ht <;>
      have h := clean_term ha ht <;> omega

theorem mod5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (h : (p^2 + 4).Prime) :
    p%5 = 2 ∨ p%5 = 3 := by
  have hn : ¬5 ∣ p :=
    fun d => (by omega : 5 ≠ p) ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp d)
  by_contra hb
  have r : p%5 = 1 ∨ p%5 = 4 := by omega
  have d : 5 ∣ p^2 + 4 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    rcases r with r|r <;> rw [r]
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide) h).mp d
  nlinarith

/-- In the absence of opposite residues the signed moment vanishes by
orthogonality. Its non-odd part includes the entire principal term. -/
theorem spectral {p : ℕ} [Fact p.Prime] (S : Finset ℕ) (f : ℕ → ℂ)
    (hu' : ∀ x ∈ S, ¬p ∣ x)
    (hne : ∀ x ∈ S, ∀ y ∈ S, (x : ZMod p) ≠ -(y : ZMod p)) :
  let B := fun χ : DirichletCharacter ℂ p => ∑ x ∈ S, f x * χ (x : ZMod p)
  ¬ (∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ p => χ.Odd), ‖B χ‖^2) < ‖B 1‖^2 := by
  intro B hB
  have hc : ∑ χ : DirichletCharacter ℂ p, χ (-1) * (conj (B χ) * B χ) = 0 := by
    unfold B
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hu : IsUnit (x : ZMod p) :=
      isUnit_iff_ne_zero.mpr (mt (ZMod.natCast_eq_zero_iff x p).mp (hu' x hx))
    have he := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (-(y : ZMod p))
    rw [if_neg (hne x hx y hy)] at he
    rw [← mul_zero (conj (f x) * f y), ← he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have hstar : conj (χ x) = χ ((x : ZMod p)⁻¹) :=
      (MulChar.star_apply' χ _).trans (MulChar.inv_apply' χ _)
    rw [hstar, show -(y : ZMod p) = (-1) * y by ring, map_mul]
    ring
  let E := Finset.univ.filter fun χ : DirichletCharacter ℂ p => ¬χ.Odd
  have heq : (∑ χ ∈ E, ‖B χ‖^2) =
      ∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ p => χ.Odd), ‖B χ‖^2 := by
    apply sub_eq_zero.mp
    have z : ∑ χ : DirichletCharacter ℂ p, (χ (-1)).re * ‖B χ‖^2 = 0 := by
      simpa [Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re] using congrArg Complex.re hc
    unfold E
    rw [← z, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    by_cases ho : χ.Odd
    · simp [ho, show χ (-1) = -1 from ho]
    · have he : χ (-1) = 1 := χ.even_or_odd.resolve_right ho
      simp [ho, he]
  have h1 : (1 : DirichletCharacter ℂ p) ∈ E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro ho
    have ee : (1 : DirichletCharacter ℂ p) (-1) = 1 := MulChar.one_apply (isUnit_one.neg)
    have eo : (1 : DirichletCharacter ℂ p) (-1) = -1 := ho
    rw [ee] at eo
    norm_num at eo
  rw [← heq] at hB
  exact hB.not_ge (Finset.single_le_sum (f := fun χ => ‖B χ‖^2)
    (fun χ _ => sq_nonneg _) h1)

theorem main : H1 → H2 → OMA.R_oeis_a164901_R1.H2 := by
  intro hsml hbig a ha t ht ht1 hq
  by_contra hn
  obtain ⟨p,hp,rfl⟩ := composite_square ha ht ht1 hn
  have h7 : 7 ≤ p := by
    have hc := clean_term ha ht
    have h3 : ¬ 3 ∣ p := fun d => hc.1 (dvd_pow d two_ne_zero)
    have h5 : ¬ 5 ∣ p := fun d => hc.2 (dvd_pow d two_ne_zero)
    have pp := hp.two_le
    have h2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Nat.Prime (2^2+4)) hq
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    omega
  have hm := mod5 p hp h7 hq
  have h : ¬ (∃ x y : ℕ, (x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 7 ∨ x = 13 ∨ (x.Prime ∧ (x % 15 = 7 ∨ x % 15 = 14))) ∧
      (y = 1 ∨ y = 2 ∨ y = 4 ∨ y = 7 ∨ y = 13 ∨ (y.Prime ∧ (y % 15 = 7 ∨ y % 15 = 14))) ∧
      x < y ∧ y < p^2 ∧ p ∣ x+y) := by
    rintro ⟨x,y,hx,hy,hxy,hy2,hd⟩
    exact exclude ha (forced_term ha hx) (forced_term ha hy) ht hxy hy2 hp
      (by rw [pow_two]; exact dvd_mul_right p p) hd
  rcases lt_or_ge p 102400 with hl|hl
  · exact h (hsml p hp h7 hl hq hm)
  let _ : Fact p.Prime := ⟨hp⟩
  let S := (Finset.range (p^2)).filter fun x =>
    x.Prime ∧ (x%15 = 7 ∨ x%15 = 14) ∧ ¬ p ∣ x
  let f := fun x : ℕ =>
    let y := (x : ℝ) / (p : ℝ)^2
    ((Real.log x * y * (1-y) : ℝ) : ℂ)
  have hs (x : ℕ) (hx : x ∈ S) : (x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 7 ∨ x = 13 ∨ (x.Prime ∧ (x % 15 = 7 ∨ x % 15 = 14))) ∧
      x < p^2 ∧ ¬ p ∣ x := by
    obtain ⟨hxp,hpr,hr',hd⟩ := Finset.mem_filter.mp hx
    exact ⟨.inr (.inr (.inr (.inr (.inr ⟨hpr,hr'⟩)))), Finset.mem_range.mp hxp, hd⟩
  refine spectral S f (fun x hx => (hs x hx).2.2) ?_ (hbig p hl hq hm)
  intro x hx y hy e
  have hd : p ∣ x+y := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, e, neg_add_cancel]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact h ⟨x,y,(hs x hx).1,(hs y hy).1,hlt,(hs y hy).2.1,hd⟩
  · rw [← two_mul] at hd
    exact (hs x hx).2.2 (((Fact.out : p.Prime).dvd_mul.mp hd).resolve_left
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  · exact h ⟨y,x,(hs y hy).1,(hs x hx).1,hgt,(hs x hx).2.1,by rwa [add_comm]⟩

end OMA.R_oeis_a164901_R1_H2_R2
