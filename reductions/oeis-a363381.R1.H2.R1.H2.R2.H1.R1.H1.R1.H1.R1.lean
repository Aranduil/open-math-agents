import OMAReductions.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1

namespace OMA.TranslationA363381

open Polynomial
open OMA.S_oeis_a363381

/-- Membership in the `p × p` board in integer coordinates. -/
lemma mem_board_iff {p : ℕ} {c : Cell} :
    c ∈ board p ↔ 0 ≤ c.1 ∧ c.1 < (p : ℤ) ∧ 0 ≤ c.2 ∧ c.2 < (p : ℤ) := by
  unfold board
  rw [Finset.product_eq_sprod]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
    dsimp only
    constructor
    · exact Nat.cast_nonneg i
    · constructor
      · exact_mod_cast hi
      · constructor
        · exact Nat.cast_nonneg j
        · exact_mod_cast hj
  · rintro ⟨hx0, hxp, hy0, hyp⟩
    have hxnat : (c.1.toNat : ℤ) = c.1 := Int.toNat_of_nonneg hx0
    have hynat : (c.2.toNat : ℤ) = c.2 := Int.toNat_of_nonneg hy0
    refine ⟨⟨c.1.toNat, c.2.toNat⟩, ⟨?_, ?_⟩, Prod.ext hxnat hynat⟩
    · omega
    · omega

/-- The identity linear motion, used to express translations. -/
private def idMotion : Motion := ⟨false, false, false⟩

lemma copy_idMotion (Q : Finset Cell) (t : Cell) :
    copy Q idMotion t = Q.image (fun c => c + t) := by
  rfl

lemma toNat_shift_add {x0 ax tx : ℤ} (hax : x0 ≤ ax) (htx : 0 ≤ x0 + tx) :
    (ax - x0).toNat + (tx + x0).toNat = (ax + tx).toNat := by
  have hu : 0 ≤ ax - x0 := by omega
  have hv : 0 ≤ tx + x0 := by omega
  have huv : 0 ≤ ax + tx := by omega
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv, Int.toNat_of_nonneg huv]
  ring

lemma board_x_poly {p : ℕ} (hp : p.Prime) :
    (∑ x ∈ board p, (X : ℤ[X]) ^ x.1.toNat) =
      Polynomial.C (p : ℤ) * cyclotomic p ℤ := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hinj : Function.Injective (fun q : ℕ × ℕ => ((q.1 : ℤ), (q.2 : ℤ))) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Nat.cast_injective h.1) (Nat.cast_injective h.2)
  rw [board, Finset.sum_image (fun x _ y _ h => hinj h)]
  simp only [Int.toNat_natCast]
  rw [Finset.product_eq_sprod, Finset.sum_product]
  have hinner (i : ℕ) :
      (∑ _j ∈ Finset.range p, (X : ℤ[X]) ^ i) =
        Polynomial.C (p : ℤ) * (X : ℤ[X]) ^ i := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp
  simp_rw [hinner, ← Finset.mul_sum]
  have hpoly : (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i) = cyclotomic p ℤ := by
    rw [Polynomial.cyclotomic_prime]
  rw [hpoly]

lemma translation_poly_identity {p : ℕ} (hp : p.Prime) (Q : Finset Cell)
    (t : Fin p → Cell) (hcard : Q.card = p)
    (hfits : ∀ j, copy Q idMotion (t j) ⊆ board p)
    (hdisj : ∀ i j, i ≠ j →
      copy Q idMotion (t i) ∩ copy Q idMotion (t j) = ∅)
    (hcover : ∀ x, x ∈ board p → ∃ j, x ∈ copy Q idMotion (t j))
    (x0 : ℤ) (hx0_mem : ∃ a ∈ Q, a.1 = x0)
    (hx0_le : ∀ a ∈ Q, x0 ≤ a.1) :
    (∑ a ∈ Q, (X : ℤ[X]) ^ (a.1 - x0).toNat) *
      (∑ j : Fin p, (X : ℤ[X]) ^ ((t j).1 + x0).toNat) =
    Polynomial.C (p : ℤ) * cyclotomic p ℤ := by
  obtain ⟨a0, ha0, ha0x⟩ := hx0_mem
  have htx (j : Fin p) : 0 ≤ x0 + (t j).1 := by
    have hcell : a0 + t j ∈ copy Q idMotion (t j) := by
      rw [copy_idMotion, Finset.mem_image]
      exact ⟨a0, ha0, rfl⟩
    have hb := (mem_board_iff.mp (hfits j hcell)).1
    simp only [Prod.fst_add] at hb
    omega
  let F : Cell × Fin p → Cell := fun q => q.1 + t q.2
  have hinj_on : ∀ x ∈ Q.product (Finset.univ : Finset (Fin p)),
      ∀ y ∈ Q.product (Finset.univ : Finset (Fin p)), F x = F y → x = y := by
    rintro ⟨a, i⟩ hx ⟨b, j⟩ hy hij
    have ha : a ∈ Q := (Finset.mem_product.mp hx).1
    have hb : b ∈ Q := (Finset.mem_product.mp hy).1
    by_cases hijk : i = j
    · subst j
      have hab : a = b := add_right_cancel hij
      exact Prod.ext hab rfl
    · have hmemi : a + t i ∈ copy Q idMotion (t i) := by
        rw [copy_idMotion, Finset.mem_image]
        exact ⟨a, ha, rfl⟩
      have hmemj : b + t j ∈ copy Q idMotion (t j) := by
        rw [copy_idMotion, Finset.mem_image]
        exact ⟨b, hb, rfl⟩
      have hcommon : a + t i ∈
          copy Q idMotion (t i) ∩ copy Q idMotion (t j) := by
        rw [Finset.mem_inter]
        refine ⟨hmemi, ?_⟩
        simpa [F, hij] using hmemj
      have hempty := hdisj i j hijk
      rw [hempty] at hcommon
      exact False.elim (Finset.notMem_empty _ hcommon)
  have himage : (Q.product (Finset.univ : Finset (Fin p))).image F = board p := by
    ext x
    constructor
    · rw [Finset.mem_image]
      rintro ⟨q, hq, rfl⟩
      have ha : q.1 ∈ Q := (Finset.mem_product.mp hq).1
      exact hfits q.2 (by
        rw [copy_idMotion, Finset.mem_image]
        exact ⟨q.1, ha, rfl⟩)
    · intro hx
      obtain ⟨j, hj⟩ := hcover x hx
      rw [copy_idMotion, Finset.mem_image] at hj
      obtain ⟨a, ha, rfl⟩ := hj
      exact Finset.mem_image.mpr
        ⟨(a, j), Finset.mem_product.mpr ⟨ha, Finset.mem_univ j⟩, rfl⟩
  calc
    (∑ a ∈ Q, (X : ℤ[X]) ^ (a.1 - x0).toNat) *
        (∑ j : Fin p, (X : ℤ[X]) ^ ((t j).1 + x0).toNat)
      = ∑ a ∈ Q, ∑ j : Fin p,
          (X : ℤ[X]) ^ (a.1 - x0).toNat * (X : ℤ[X]) ^ ((t j).1 + x0).toNat := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
    _ = ∑ a ∈ Q, ∑ j : Fin p,
          (X : ℤ[X]) ^ ((a.1 - x0).toNat + ((t j).1 + x0).toNat) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro j _
        rw [← pow_add]
    _ = ∑ a ∈ Q, ∑ j : Fin p,
          (X : ℤ[X]) ^ (a.1 + (t j).1).toNat := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro j _
        rw [toNat_shift_add (hx0_le a ha) (htx j)]
    _ = ∑ q ∈ Q.product (Finset.univ : Finset (Fin p)),
          (X : ℤ[X]) ^ ((q.1.1) + (t q.2).1).toNat := by
        rw [Finset.product_eq_sprod, Finset.sum_product]
    _ = ∑ x ∈ (Q.product (Finset.univ : Finset (Fin p))).image F,
          (X : ℤ[X]) ^ x.1.toNat := by
        exact (Finset.sum_image (s := Q.product (Finset.univ : Finset (Fin p)))
          (f := fun x : Cell => (X : ℤ[X]) ^ x.1.toNat) (g := F)
          (fun x hx y hy h => hinj_on x hx y hy h)).symm
    _ = Polynomial.C (p : ℤ) * cyclotomic p ℤ := by
        rw [himage]
        exact board_x_poly hp

lemma natDegree_sum_X_pow_le {ι : Type*} (s : Finset ι) (e : ι → ℕ) (N : ℕ)
    (h : ∀ i ∈ s, e i ≤ N) :
    (∑ i ∈ s, (X : ℤ[X]) ^ e i).natDegree ≤ N := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [Polynomial.natDegree_X_pow]
  exact h i hi

lemma eval_sum_X_pow_one {ι : Type*} (s : Finset ι) (e : ι → ℕ) :
    (∑ i ∈ s, (X : ℤ[X]) ^ e i).eval 1 = (s.card : ℤ) := by
  simp [Polynomial.eval_finsetSum]

lemma coeff_sum_X_pow {ι : Type*} (s : Finset ι) (e : ι → ℕ) (n : ℕ) :
    (∑ i ∈ s, (X : ℤ[X]) ^ e i).coeff n =
      ∑ i ∈ s, if e i = n then (1 : ℤ) else 0 := by
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.coeff_X_pow]
  by_cases h : e i = n
  · simp [h]
  · have hn : n ≠ e i := by omega
    simp [h, hn]

lemma poly_factor_lemma {p : ℕ} (hp : p.Prime) (C T : ℤ[X])
    (hprod : C * T = Polynomial.C (p : ℤ) * cyclotomic p ℤ)
    (hdegC : C.natDegree ≤ p - 1) (hdegT : T.natDegree ≤ p - 1)
    (hevalC : C.eval 1 = (p : ℤ)) (hevalT : T.eval 1 = (p : ℤ)) :
    C = cyclotomic p ℤ ∨ T = cyclotomic p ℤ := by
  haveI : Fact p.Prime := ⟨hp⟩
  let Φ : ℤ[X] := cyclotomic p ℤ
  have hΦirr : Irreducible Φ := Polynomial.cyclotomic.irreducible hp.pos
  have hΦprime : Prime Φ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hΦirr
  have hΦdvd : Φ ∣ C * T := ⟨Polynomial.C (p : ℤ), by rw [hprod, mul_comm]⟩
  have hΦeval : Φ.eval 1 = (p : ℤ) := by
    simpa [Φ] using Polynomial.eval_one_cyclotomic_prime (R := ℤ) (p := p)
  have hΦdeg : Φ.natDegree = p - 1 := by
    simp [Φ, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hΦne : Φ ≠ 0 := by
    intro h0
    have := congrArg (fun q : ℤ[X] => q.eval 1) h0
    simp [hΦeval, hp.ne_zero] at this
  rcases hΦprime.dvd_or_dvd hΦdvd with hC | hT
  · obtain ⟨q, hq⟩ := hC
    have hCne : C ≠ 0 := by
      intro h0
      have := congrArg (fun q : ℤ[X] => q.eval 1) h0
      simp [hevalC, hp.ne_zero] at this
    have hq_ne : q ≠ 0 := by
      intro h0
      apply hCne
      rw [hq, h0, mul_zero]
    have hqdeg : q.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul hΦne hq_ne, hΦdeg] at hdeg
      omega
    obtain ⟨c, hcq⟩ := Polynomial.natDegree_eq_zero.mp hqdeg
    have hceval : q.eval 1 = c := by
      rw [← hcq]
      simp
    have hc1 : c = 1 := by
      have h := congrArg (fun r : ℤ[X] => r.eval 1) hq
      rw [Polynomial.eval_mul, hΦeval, hevalC] at h
      -- h : p = p * c  (depending on orientation hq)
      have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have : (p : ℤ) * c = (p : ℤ) * 1 := by simpa [hceval] using h.symm
      exact mul_left_cancel₀ hpZ this
    have hq1 : q = 1 := by
      rw [← hcq, hc1]
      simp
    left
    rw [hq, hq1, mul_one]
  · obtain ⟨q, hq⟩ := hT
    have hTne : T ≠ 0 := by
      intro h0
      have := congrArg (fun q : ℤ[X] => q.eval 1) h0
      simp [hevalT, hp.ne_zero] at this
    have hq_ne : q ≠ 0 := by
      intro h0
      apply hTne
      rw [hq, h0, mul_zero]
    have hqdeg : q.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul hΦne hq_ne, hΦdeg] at hdeg
      omega
    obtain ⟨c, hcq⟩ := Polynomial.natDegree_eq_zero.mp hqdeg
    have hceval : q.eval 1 = c := by
      rw [← hcq]
      simp
    have hc1 : c = 1 := by
      have h := congrArg (fun r : ℤ[X] => r.eval 1) hq
      rw [Polynomial.eval_mul, hΦeval, hevalT] at h
      have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have : (p : ℤ) * c = (p : ℤ) * 1 := by simpa [hceval] using h.symm
      exact mul_left_cancel₀ hpZ this
    have hq1 : q = 1 := by
      rw [← hcq, hc1]
      simp
    right
    rw [hq, hq1, mul_one]


lemma translation_tiling_spans {p : ℕ} (hp : p.Prime) (Q : Finset Cell)
    (t : Fin p → Cell) (hcard : Q.card = p)
    (hfits : ∀ j, copy Q idMotion (t j) ⊆ board p)
    (hdisj : ∀ i j, i ≠ j →
      copy Q idMotion (t i) ∩ copy Q idMotion (t j) = ∅)
    (hcover : ∀ x, x ∈ board p → ∃ j, x ∈ copy Q idMotion (t j)) :
    (∃ a ∈ Q, ∃ b ∈ Q, a.1 - b.1 = (p : ℤ) - 1) ∨
    (∃ a ∈ Q, ∃ b ∈ Q, a.2 - b.2 = (p : ℤ) - 1) := by
  classical
  have hp0 : 0 < p := hp.pos
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a0, ha0, hx0min⟩ :=
    Finset.exists_min_image Q (fun c : Cell => c.1) hQne
  let x0 : ℤ := a0.1
  have hx0mem : ∃ a ∈ Q, a.1 = x0 := ⟨a0, ha0, rfl⟩
  have hx0le : ∀ a ∈ Q, x0 ≤ a.1 := hx0min
  have hmem_board (j : Fin p) {a : Cell} (ha : a ∈ Q) :
      a + t j ∈ board p := by
    have hc : a + t j ∈ copy Q idMotion (t j) := by
      rw [copy_idMotion, Finset.mem_image]
      exact ⟨a, ha, rfl⟩
    exact hfits j hc
  let C : ℤ[X] := ∑ a ∈ Q, (X : ℤ[X]) ^ (a.1 - x0).toNat
  let T : ℤ[X] := ∑ j : Fin p, (X : ℤ[X]) ^ ((t j).1 + x0).toNat
  have hprod : C * T = Polynomial.C (p : ℤ) * cyclotomic p ℤ := by
    simpa [C, T] using
      translation_poly_identity hp Q t hcard hfits hdisj hcover x0 hx0mem hx0le
  let j0 : Fin p := ⟨0, hp0⟩
  have hdegC : C.natDegree ≤ p - 1 := by
    dsimp [C]
    apply natDegree_sum_X_pow_le
    intro a ha
    have hbA0 := (mem_board_iff.mp (hmem_board j0 ha)).1
    have hbA1 := (mem_board_iff.mp (hmem_board j0 ha)).2.1
    have hb00 := (mem_board_iff.mp (hmem_board j0 ha0)).1
    simp only [Prod.fst_add] at hbA0 hbA1 hb00
    have hsub : 0 ≤ a.1 - x0 := by
      have := hx0le a ha
      omega
    have hleZ : a.1 - x0 ≤ (p : ℤ) - 1 := by omega
    have hcastp : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hcast : ((a.1 - x0).toNat : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hsub, hcastp]
      exact hleZ
    exact Nat.cast_le.mp hcast
  have hdegT : T.natDegree ≤ p - 1 := by
    dsimp [T]
    apply natDegree_sum_X_pow_le
    intro j hj
    have hb0 := (mem_board_iff.mp (hmem_board j ha0)).1
    have hb1 := (mem_board_iff.mp (hmem_board j ha0)).2.1
    simp only [Prod.fst_add] at hb0 hb1
    have h0 : 0 ≤ (t j).1 + x0 := by omega
    have hleZ : (t j).1 + x0 ≤ (p : ℤ) - 1 := by omega
    have hcastp : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hcast : (((t j).1 + x0).toNat : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0, hcastp]
      exact hleZ
    exact Nat.cast_le.mp hcast
  have hevalC : C.eval 1 = (p : ℤ) := by
    dsimp [C]
    rw [eval_sum_X_pow_one]
    exact_mod_cast hcard
  have hevalT : T.eval 1 = (p : ℤ) := by
    dsimp [T]
    rw [eval_sum_X_pow_one]
    simp
  have hcases := poly_factor_lemma hp C T hprod hdegC hdegT hevalC hevalT
  rcases hcases with hCeq | hTeq
  · -- C = Phi_p, hence some cell attains relative x-coordinate p-1
    left
    haveI : Fact p.Prime := ⟨hp⟩
    have hcoeffPhi : (cyclotomic p ℤ).coeff (p - 1) = (1 : ℤ) := by
      rw [Polynomial.cyclotomic_prime]
      rw [coeff_sum_X_pow]
      simp [Finset.sum_ite_eq', Finset.mem_range, hp0]
    have hcoeffC : C.coeff (p - 1) = (1 : ℤ) := by
      rw [hCeq]
      exact hcoeffPhi
    have hcoeffFormula :
        C.coeff (p - 1) =
          ∑ a ∈ Q, if (a.1 - x0).toNat = p - 1 then (1 : ℤ) else 0 := by
      dsimp [C]
      exact coeff_sum_X_pow Q (fun a : Cell => (a.1 - x0).toNat) (p - 1)
    by_contra hnone
    have hnone' : ∀ a ∈ Q, (a.1 - x0).toNat ≠ p - 1 := by
      intro a ha hEq
      apply hnone
      have hsub : 0 ≤ a.1 - x0 := by
        have := hx0le a ha
        omega
      have hcast : ((a.1 - x0).toNat : ℤ) = a.1 - x0 := Int.toNat_of_nonneg hsub
      have hEqZ : a.1 - x0 = (p : ℤ) - 1 := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hEq
        simp only [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at this
        omega
      exact ⟨a, ha, a0, ha0, by omega⟩
    have hsum0 :
        (∑ a ∈ Q, if (a.1 - x0).toNat = p - 1 then (1 : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp [hnone' a ha]
    rw [hcoeffFormula, hsum0] at hcoeffC
    norm_num at hcoeffC
  · -- T = Phi_p, hence C = p is constant and all cells share one column
    right
    haveI : Fact p.Prime := ⟨hp⟩
    have hΦne : cyclotomic p ℤ ≠ 0 := by
      intro h0
      have heval := Polynomial.eval_one_cyclotomic_prime (R := ℤ) (p := p)
      rw [h0] at heval
      simp at heval
      have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact hpZ heval.symm
    have hCconst : C = Polynomial.C (p : ℤ) := by
      have hcancel : C * cyclotomic p ℤ =
          Polynomial.C (p : ℤ) * cyclotomic p ℤ := by
        simpa [hTeq] using hprod
      exact mul_right_cancel₀ hΦne hcancel
    have hxall : ∀ a ∈ Q, a.1 = x0 := by
      intro a ha
      by_contra hne
      have hsub : 0 ≤ a.1 - x0 := by
        have := hx0le a ha
        omega
      have hpos : 0 < (a.1 - x0).toNat := by
        have hcast : ((a.1 - x0).toNat : ℤ) = a.1 - x0 :=
          Int.toNat_of_nonneg hsub
        have : 0 < a.1 - x0 := by omega
        omega
      let e := (a.1 - x0).toNat
      have he0 : e ≠ 0 := by omega
      have hcoeffC0 : C.coeff e = 0 := by
        rw [hCconst, Polynomial.coeff_C]
        simp [he0]
      have hcoeffFormula :
          C.coeff e =
            ∑ b ∈ Q, if (b.1 - x0).toNat = e then (1 : ℤ) else 0 := by
        dsimp [C]
        exact coeff_sum_X_pow Q (fun b : Cell => (b.1 - x0).toNat) e
      rw [hcoeffFormula] at hcoeffC0
      have hnonneg : ∀ b ∈ Q,
          0 ≤ (if (b.1 - x0).toNat = e then (1 : ℤ) else 0) := by
        intro b hb
        split_ifs <;> norm_num
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hcoeffC0 a ha
      have hTrue : (a.1 - x0).toNat = e := rfl
      simp [hTrue] at hterm0
    have hy : ∃ a ∈ Q, ∃ b ∈ Q, a.2 - b.2 = (p : ℤ) - 1 := by
      let Y : Finset ℕ :=
        Q.image (fun a : Cell => (a.2 + (t j0).2).toNat)
      have hInjOn : Set.InjOn (fun a : Cell => (a.2 + (t j0).2).toNat) (Q : Set Cell) := by
        intro a ha b hb hEq
        have haQ : a ∈ Q := ha
        have hbQ : b ∈ Q := hb
        have hax : a.1 = x0 := hxall a haQ
        have hbx : b.1 = x0 := hxall b hbQ
        have hbA := (mem_board_iff.mp (hmem_board j0 haQ)).2.2
        have hbB := (mem_board_iff.mp (hmem_board j0 hbQ)).2.2
        simp only [Prod.snd_add] at hbA hbB
        have h1 : (((a.2 + (t j0).2).toNat : ℤ) = a.2 + (t j0).2) :=
          Int.toNat_of_nonneg hbA.1
        have h2 : (((b.2 + (t j0).2).toNat : ℤ) = b.2 + (t j0).2) :=
          Int.toNat_of_nonneg hbB.1
        have hEqZ : a.2 + (t j0).2 = b.2 + (t j0).2 := by
          have hcastEq :
              (((a.2 + (t j0).2).toNat : ℤ) =
                ((b.2 + (t j0).2).toNat : ℤ)) := by
            exact_mod_cast hEq
          rw [h1, h2] at hcastEq
          exact hcastEq
        have hyEq : a.2 = b.2 := by omega
        exact Prod.ext (by omega) hyEq
      have hYcard : Y.card = p := by
        dsimp [Y]
        rw [Finset.card_image_of_injOn hInjOn]
        exact hcard
      have hYsub : Y ⊆ Finset.range p := by
        intro n hn
        rw [Finset.mem_image] at hn
        obtain ⟨a, ha, rfl⟩ := hn
        rw [Finset.mem_range]
        have hbA := (mem_board_iff.mp (hmem_board j0 ha)).2.2
        simp only [Prod.snd_add] at hbA
        have hnonneg : 0 ≤ a.2 + (t j0).2 := hbA.1
        have hnat : (((a.2 + (t j0).2).toNat : ℤ)) = a.2 + (t j0).2 :=
          Int.toNat_of_nonneg hnonneg
        have hlt : ((a.2 + (t j0).2).toNat : ℤ) < (p : ℤ) := by omega
        exact_mod_cast hlt
      have hYeq : Y = Finset.range p := by
        apply Finset.eq_of_subset_of_card_le hYsub
        simp [hYcard]
      have h0mem : 0 ∈ Y := by
        rw [hYeq]
        exact Finset.mem_range.mpr hp0
      have hpmem : p - 1 ∈ Y := by
        rw [hYeq]
        exact Finset.mem_range.mpr (by omega)
      rw [Finset.mem_image] at h0mem hpmem
      obtain ⟨a, ha, ha0y⟩ := h0mem
      obtain ⟨b, hb, hby⟩ := hpmem
      have haBoard := (mem_board_iff.mp (hmem_board j0 ha)).2.2
      have hbBoard := (mem_board_iff.mp (hmem_board j0 hb)).2.2
      simp only [Prod.snd_add] at haBoard hbBoard
      have haCast : (((a.2 + (t j0).2).toNat : ℤ)) = a.2 + (t j0).2 :=
        Int.toNat_of_nonneg haBoard.1
      have hbCast : (((b.2 + (t j0).2).toNat : ℤ)) = b.2 + (t j0).2 :=
        Int.toNat_of_nonneg hbBoard.1
      have haZ : a.2 + (t j0).2 = 0 := by omega
      have hbZ : b.2 + (t j0).2 = (p : ℤ) - 1 := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hby
        simp only [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at this
        omega
      exact ⟨b, hb, a, ha, by omega⟩
    exact hy


lemma move_injective (m : Motion) : Function.Injective (fun c : Cell => m.move c) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  obtain ⟨s, nx, ny⟩ := m
  simp only [Motion.move] at h1 h2
  cases s <;> cases nx <;> cases ny <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
    apply Prod.ext <;> omega

lemma copy_copy (P : Finset Cell) (g : Motion) (v : Cell) :
    copy (copy P g 0) idMotion v = copy P g v := by
  simp [copy, idMotion, Motion.move, Finset.image_image, Function.comp_def]

lemma move_coord_diff_lt {p : ℕ} (m : Motion) {a b : Cell}
    (h1 : a.1 - b.1 < (p : ℤ) - 1) (h2 : a.2 - b.2 < (p : ℤ) - 1)
    (h3 : b.1 - a.1 < (p : ℤ) - 1) (h4 : b.2 - a.2 < (p : ℤ) - 1) :
    (m.move a).1 - (m.move b).1 < (p : ℤ) - 1 ∧
    (m.move b).1 - (m.move a).1 < (p : ℤ) - 1 ∧
    (m.move a).2 - (m.move b).2 < (p : ℤ) - 1 ∧
    (m.move b).2 - (m.move a).2 < (p : ℤ) - 1 := by
  obtain ⟨s, nx, ny⟩ := m
  cases s <;> cases nx <;> cases ny <;>
    simp only [Motion.move, Bool.false_eq_true, ↓reduceIte] <;> omega

lemma sameLinear_contradiction {p : ℕ} (hp : p.Prime) (P : Finset Cell)
    (m : Fin p → Motion) (v : Fin p → Cell)
    (hcard : P.card = p)
    (hfits : ∀ j, copy P (m j) (v j) ⊆ board p)
    (hdisj : ∀ i j, i ≠ j →
      copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
    (hcover : ∀ x, x ∈ board p → ∃ j, x ∈ copy P (m j) (v j))
    (hsame : ∀ i j, m i = m j)
    (hbound : ∀ a ∈ P, ∀ b ∈ P,
      a.1 - b.1 < (p : ℤ) - 1 ∧ a.2 - b.2 < (p : ℤ) - 1) : False := by
  classical
  let j0 : Fin p := ⟨0, hp.pos⟩
  let g : Motion := m j0
  have hmj : ∀ j : Fin p, m j = g := fun j => hsame j j0
  let Q : Finset Cell := copy P g 0
  have hQcard : Q.card = p := by
    dsimp [Q]
    rw [copy, Finset.card_image_of_injective]
    · exact hcard
    · intro a b h
      exact move_injective g (by simpa using h)
  have hfitsQ : ∀ j, copy Q idMotion (v j) ⊆ board p := by
    intro j
    rw [copy_copy]
    simpa [hmj j] using hfits j
  have hdisjQ : ∀ i j, i ≠ j →
      copy Q idMotion (v i) ∩ copy Q idMotion (v j) = ∅ := by
    intro i j hij
    rw [copy_copy, copy_copy]
    simpa [hmj i, hmj j] using hdisj i j hij
  have hcoverQ : ∀ x, x ∈ board p → ∃ j, x ∈ copy Q idMotion (v j) := by
    intro x hx
    obtain ⟨j, hj⟩ := hcover x hx
    refine ⟨j, ?_⟩
    rw [copy_copy]
    simpa [hmj j] using hj
  have hspan := translation_tiling_spans hp Q v hQcard hfitsQ hdisjQ hcoverQ
  rcases hspan with hxspan | hyspan
  · obtain ⟨a, ha, b, hb, hdiff⟩ := hxspan
    dsimp [Q] at ha hb
    rw [copy, Finset.mem_image] at ha hb
    obtain ⟨pa, hpa, hpa_eq⟩ := ha
    obtain ⟨pb, hpb, hpb_eq⟩ := hb
    rw [← hpa_eq, ← hpb_eq] at hdiff
    simp only [Prod.fst_add, add_zero] at hdiff
    have h1 := (hbound pa hpa pb hpb).1
    have h2 := (hbound pa hpa pb hpb).2
    have h3 := (hbound pb hpb pa hpa).1
    have h4 := (hbound pb hpb pa hpa).2
    exact (by
      have hcomp := move_coord_diff_lt g (p := p) h1 h2 h3 h4
      omega)
  · obtain ⟨a, ha, b, hb, hdiff⟩ := hyspan
    dsimp [Q] at ha hb
    rw [copy, Finset.mem_image] at ha hb
    obtain ⟨pa, hpa, hpa_eq⟩ := ha
    obtain ⟨pb, hpb, hpb_eq⟩ := hb
    rw [← hpa_eq, ← hpb_eq] at hdiff
    simp only [Prod.snd_add, add_zero] at hdiff
    have h1 := (hbound pa hpa pb hpb).1
    have h2 := (hbound pa hpa pb hpb).2
    have h3 := (hbound pb hpb pa hpa).1
    have h4 := (hbound pb hpb pa hpa).2
    have hcomp := move_coord_diff_lt g (p := p) h1 h2 h3 h4
    omega

end OMA.TranslationA363381


/-!
Repaired structural reduction of the target step
`OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1`.

The same-linear-part case (all copies use one linear motion) is discharged
by the cyclotomic/translation theorem in `translation_try.lean`.

The two remaining public hypotheses are invariant under global D4 board
symmetries:

1. `H1`: all swap flags are equal, but at least two linear motions differ.
2. `H2`: there exist two motions with different swap flags.

No prime-mod-4 subdivision and no redundant no-swap-only hypothesis.
-/

namespace OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a363381

/-- A pattern together with a specified tiling witness whose motion list
satisfies an extra predicate `cond`. -/
private def PatternWith (p : ℕ) (P : Finset Cell)
    (cond : (Fin p → Motion) → Prop) : Prop :=
  P.card = p ∧ P ⊆ board p ∧
    ∃ (m : Fin p → Motion) (v : Fin p → Cell),
      (∀ j, copy P (m j) (v j) ⊆ board p) ∧
      (∀ i j, i ≠ j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) ∧
      (∀ x, x ∈ board p → ∃ j, x ∈ copy P (m j) (v j)) ∧
      cond m

/-- All copies use the same linear motion. -/
private def SameLinear {p : ℕ} (m : Fin p → Motion) : Prop :=
  ∀ i j, m i = m j

/-- All swap flags are equal. -/
private def SwapFlagsEqual {p : ℕ} (m : Fin p → Motion) : Prop :=
  ∀ i j, (m i).swap = (m j).swap

/-- The swap flags are not all equal. -/
private def MixedSwapFlags {p : ℕ} (m : Fin p → Motion) : Prop :=
  ∃ i j, (m i).swap ≠ (m j).swap

/-- Small-span target conclusion. -/
private def SmallSpanConclusion (p : ℕ) (P : Finset Cell) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P,
    (p : ℤ) ≤ (a.1 - b.1) + (c.2 - d.2)

/-- Same-linear-part case (discharged below). -/
private def H_same : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → Odd p → ∀ P : Finset Cell,
    PatternWith p P SameLinear →
    (∀ a ∈ P, ∀ b ∈ P,
      a.1 - b.1 < (p : ℤ) - 1 ∧ a.2 - b.2 < (p : ℤ) - 1) →
    SmallSpanConclusion p P

/-- The same-linear-part case is discharged by cyclotomic factorization:
a translation-only tiling of the prime square forces the tile to span the
full board in one coordinate, contradicting the small-span hypothesis. -/
private theorem H_same_proof : H_same := by
  intro p hp150 hpPrime hpOdd P hPatt hbound
  obtain ⟨hcard, hsub, m, v, hfits, hdisj, hcover, hsame⟩ := hPatt
  exact False.elim
    (OMA.TranslationA363381.sameLinear_contradiction hpPrime P m v
      hcard hfits hdisj hcover hsame hbound)

/-- Hypothesis 1: all swap flags are equal, but not all linear motions are
the same. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → Odd p → ∀ P : Finset Cell,
    PatternWith p P (fun m => SwapFlagsEqual m ∧ ¬ SameLinear m) →
    (∀ a ∈ P, ∀ b ∈ P,
      a.1 - b.1 < (p : ℤ) - 1 ∧ a.2 - b.2 < (p : ℤ) - 1) →
    SmallSpanConclusion p P

/-- Hypothesis 2: there exist two motions with different swap flags. -/
def H2 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → Odd p → ∀ P : Finset Cell,
    PatternWith p P MixedSwapFlags →
    (∀ a ∈ P, ∀ b ∈ P,
      a.1 - b.1 < (p : ℤ) - 1 ∧ a.2 - b.2 < (p : ℤ) - 1) →
    SmallSpanConclusion p P

/-- The two remaining structural hypotheses imply the exact target step. -/
theorem reduction_implies_target :
    H1 → H2 →
      OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 p hp150 hpPrime hpOdd P hPatt hbound
  obtain ⟨hcard, hsub, m, v, hfits, hdisj, hcover⟩ := hPatt
  by_cases hsame : ∀ i j, m i = m j
  · exact H_same_proof p hp150 hpPrime hpOdd P
      ⟨hcard, hsub, m, v, hfits, hdisj, hcover, hsame⟩ hbound
  · have hdistinct : ∃ i j, m i ≠ m j := by
      by_contra h
      apply hsame
      intro i j
      by_contra hij
      exact h ⟨i, j, hij⟩
    by_cases hswapEq : ∀ i j, (m i).swap = (m j).swap
    · have hnotSame : ¬ SameLinear m := by
        intro hs
        obtain ⟨i, j, hij⟩ := hdistinct
        exact hij (hs i j)
      exact h1 p hp150 hpPrime hpOdd P
        ⟨hcard, hsub, m, v, hfits, hdisj, hcover, hswapEq, hnotSame⟩ hbound
    · have hmixed : ∃ i j, (m i).swap ≠ (m j).swap := by
        by_contra h
        apply hswapEq
        intro i j
        by_contra hij
        exact h ⟨i, j, hij⟩
      exact h2 p hp150 hpPrime hpOdd P
        ⟨hcard, hsub, m, v, hfits, hdisj, hcover, hmixed⟩ hbound

/-- Official-style reduction theorem with two remaining hypotheses. -/
theorem main :
    H1 → H2 →
      OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 :=
  reduction_implies_target

end OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1
