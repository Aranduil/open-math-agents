import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of H1 (L <= 150, odd powerful): every such L with |A| >= 5 is a prime power p^k.
For any prime power L = p^k and tiling A + B = ZMod (p^k), cyclotomic divisibility
gives a partition of {1, ..., k} into I_A and I_B depending only on A, and the base-p
digit set on exponents {k - j | j in I_B} is a universal spectrum for all B in B_set.
-/

namespace OMA.FugledeDim1H1

open Finset AddChar ZMod Polynomial
open scoped BigOperators

private noncomputable def maskPoly {L : ℕ} (S : Finset (ZMod L)) : Polynomial ℤ :=
  ∑ s ∈ S, Polynomial.X ^ s.val

private lemma eval_one_maskPoly {L : ℕ} (S : Finset (ZMod L)) :
    Polynomial.eval 1 (maskPoly S) = (S.card : ℤ) := by
  simp [maskPoly, Polynomial.eval_finsetSum]

private lemma aeval_exp_maskPoly {L : ℕ} [NeZero L]
    (χ : AddChar (ZMod L) ℂ)
    (hχ : ∀ z : ℤ, χ (z : ZMod L) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (L : ℂ)))
    (S : Finset (ZMod L)) (k : ℕ) :
    Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ))) (maskPoly S) =
      ∑ s ∈ S, χ ((k : ZMod L) * s) := by
  simp only [maskPoly, map_sum, map_pow, aeval_X]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [← Complex.exp_nat_mul]
  have hcast : ((k : ZMod L) * s) = (((k * s.val : ℕ) : ℤ) : ZMod L) := by
    simp [ZMod.natCast_zmod_val]
  rw [hcast, hχ]
  congr 1
  push_cast
  ring

private lemma chi_ne_one_of_ne_zero {L : ℕ} [NeZero L]
    (χ : AddChar (ZMod L) ℂ)
    (hχ : ∀ z : ℤ, χ (z : ZMod L) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (L : ℂ)))
    {k : ZMod L} (hk : k ≠ 0) : χ k ≠ 1 := by
  have hval_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk (by
    rw [← ZMod.natCast_zmod_val k, h]; simp))
  have hval_lt : k.val < L := k.val_lt
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hcast : k = ((k.val : ℤ) : ZMod L) := by simp [ZMod.natCast_zmod_val]
  rw [hcast, hχ]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hre : 2 * Real.pi * (k.val : ℝ) / (L : ℝ) = (n : ℝ) * (2 * Real.pi) := by
    have hmul : (((2 * Real.pi * (k.val : ℝ) / (L : ℝ) : ℝ) : ℂ)) * Complex.I =
        ((((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
      calc (((2 * Real.pi * (k.val : ℝ) / (L : ℝ) : ℝ) : ℂ)) * Complex.I
          = 2 * ↑Real.pi * Complex.I * ↑↑k.val / ↑L := by push_cast; ring
        _ = ↑n * (2 * ↑Real.pi * Complex.I) := hn
        _ = ((((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    exact Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hmul)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hfrac : (k.val : ℝ) / (L : ℝ) = (n : ℝ) := by
    apply mul_left_cancel₀ hpi
    calc 2 * Real.pi * ((k.val : ℝ) / (L : ℝ))
        = 2 * Real.pi * (k.val : ℝ) / (L : ℝ) := by ring
      _ = (n : ℝ) * (2 * Real.pi) := hre
      _ = 2 * Real.pi * (n : ℝ) := by ring
  have hlt1 : (k.val : ℝ) / (L : ℝ) < 1 := (div_lt_one hLpos).mpr (Nat.cast_lt.mpr hval_lt)
  have hgt0 : (0 : ℝ) < (k.val : ℝ) / (L : ℝ) := div_pos (Nat.cast_pos.mpr hval_pos) hLpos
  rw [hfrac] at hlt1 hgt0
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hgt0
  have hn1 : n < (1 : ℤ) := by exact_mod_cast hlt1
  omega

private lemma sum_chi_mul_eq_zero {L : ℕ} [NeZero L]
    (χ : AddChar (ZMod L) ℂ)
    (hχ : ∀ z : ℤ, χ (z : ZMod L) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (L : ℂ)))
    {k : ZMod L} (hk : k ≠ 0) :
    ∑ z : ZMod L, χ (k * z) = 0 := by
  have hne : χ k ≠ 1 := chi_ne_one_of_ne_zero χ hχ hk
  have hshift : χ k * ∑ z : ZMod L, χ (k * z) = ∑ z : ZMod L, χ (k * z) := by
    rw [Finset.mul_sum]
    have hstep : ∀ z : ZMod L, χ k * χ (k * z) = χ (k * (z + 1)) := by
      intro z
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hstep]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (fun z => χ (k * z))
  have hsub : (χ k - 1) * ∑ z : ZMod L, χ (k * z) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

private lemma tiling_card_mul {L : ℕ} [NeZero L]
    {A B : Finset (ZMod L)}
    (hAB : ∀ z : ZMod L, ∃! q : A × B, q.1.1 + q.2.1 = z) :
    A.card * B.card = L := by
  let f : A × B → ZMod L := fun q => q.1.1 + q.2.1
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro q1 q2 h
      obtain ⟨q, _, hq⟩ := hAB (f q1)
      exact (hq q1 rfl).trans (hq q2 h.symm).symm
    · intro z
      obtain ⟨q, hq, _⟩ := hAB z
      exact ⟨q, hq⟩
  have hcard := Fintype.card_of_bijective hf
  simp only [Fintype.card_prod, Fintype.card_coe, ZMod.card] at hcard
  exact hcard

private lemma tiling_fourier_mul_eq_zero {L : ℕ} [NeZero L]
    (χ : AddChar (ZMod L) ℂ)
    (hχ : ∀ z : ℤ, χ (z : ZMod L) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (L : ℂ)))
    {A B : Finset (ZMod L)}
    (hAB : ∀ z : ZMod L, ∃! q : A × B, q.1.1 + q.2.1 = z)
    {k : ZMod L} (hk : k ≠ 0) :
    (∑ a ∈ A, χ (k * a)) * (∑ b ∈ B, χ (k * b)) = 0 := by
  rw [Finset.sum_mul_sum]
  let f : A × B → ZMod L := fun q => q.1.1 + q.2.1
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro q1 q2 h
      obtain ⟨q, _, hq⟩ := hAB (f q1)
      exact (hq q1 rfl).trans (hq q2 h.symm).symm
    · intro z
      obtain ⟨q, hq, _⟩ := hAB z
      exact ⟨q, hq⟩
  have h1 : ∑ a ∈ A, ∑ b ∈ B, χ (k * a) * χ (k * b) =
      ∑ q : A × B, χ (k * f q) := by
    rw [← Finset.sum_product']
    rw [← Finset.sum_coe_sort (A ×ˢ B)]
    refine Finset.sum_equiv (Equiv.ofBijective
      (fun x : ↥(A ×ˢ B) => (⟨x.1.1, (Finset.mem_product.mp x.2).1⟩,
        ⟨x.1.2, (Finset.mem_product.mp x.2).2⟩) : ↥(A ×ˢ B) → A × B)
      ⟨fun x y h => by
        apply Subtype.ext
        ext
        · exact congrArg (fun p : A × B => p.1.1) h
        · exact congrArg (fun p : A × B => p.2.1) h,
       fun q => ⟨⟨(q.1.1, q.2.1), Finset.mem_product.mpr ⟨q.1.2, q.2.2⟩⟩, rfl⟩⟩)
      (fun _ => by simp) ?_
    intro x _
    simp only [f, ← AddChar.map_add_eq_mul, mul_add]
    rfl
  rw [h1]
  have h2 := Equiv.sum_comp (Equiv.ofBijective f hf) (fun z => χ (k * z))
  simpa [Equiv.ofBijective_apply] using h2.trans (sum_chi_mul_eq_zero χ hχ hk)

private lemma monic_dvd_int_of_map_rat_dvd {g P : Polynomial ℤ}
    (hg : g.Monic) (hdvd : g.map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ)) :
    g ∣ P := by
  have hdiv := Polynomial.modByMonic_add_div P g
  set r := P %ₘ g
  have hrmap : g.map (Int.castRingHom ℚ) ∣ r.map (Int.castRingHom ℚ) := by
    have h1 : P.map (Int.castRingHom ℚ) =
        r.map (Int.castRingHom ℚ) + g.map (Int.castRingHom ℚ) * (P /ₘ g).map (Int.castRingHom ℚ) := by
      rw [← Polynomial.map_mul, ← Polynomial.map_add, hdiv]
    rw [h1] at hdvd
    exact (dvd_add_left (dvd_mul_right _ _)).mp hdvd
  by_cases hr : r = 0
  · rw [hr, zero_add] at hdiv
    exact ⟨P /ₘ g, hdiv.symm⟩
  · exfalso
    have hlt : r.degree < g.degree := Polynomial.degree_modByMonic_lt P hg
    have hr0 : r.map (Int.castRingHom ℚ) ≠ 0 := by
      intro h0
      apply hr
      ext n
      have := congrArg (fun p : Polynomial ℚ => p.coeff n) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom,
        Int.cast_eq_zero] at this
      exact this
    have hle := Polynomial.degree_le_of_dvd hrmap hr0
    have hdeg_r : (r.map (Int.castRingHom ℚ)).degree = r.degree :=
      Polynomial.degree_map_eq_of_injective Int.cast_injective r
    have hdeg_g : (g.map (Int.castRingHom ℚ)).degree = g.degree :=
      Polynomial.degree_map_eq_of_injective Int.cast_injective g
    rw [hdeg_r, hdeg_g] at hle
    exact not_lt_of_ge hle hlt

private lemma cyclotomic_dvd_of_aeval_primRoot {d : ℕ} (hd : 0 < d) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ d) {P : Polynomial ℤ} (hP : Polynomial.aeval ζ P = 0) :
    Polynomial.cyclotomic d ℤ ∣ P := by
  have hroot : Polynomial.aeval ζ (Polynomial.cyclotomic d ℚ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic d (algebraMap ℚ ℂ)]
    exact hζ.isRoot_cyclotomic hd
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic d ℚ :=
    (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hd) hroot
      (Polynomial.cyclotomic.monic d ℚ)).symm
  have hrat : Polynomial.cyclotomic d ℚ ∣ P.map (Int.castRingHom ℚ) := by
    rw [← hmin]
    refine minpoly.dvd ℚ ζ ?_
    change Polynomial.aeval ζ (P.map (algebraMap ℤ ℚ)) = 0
    rw [Polynomial.aeval_map_algebraMap]
    exact hP
  have hmap : (Polynomial.cyclotomic d ℤ).map (Int.castRingHom ℚ) = Polynomial.cyclotomic d ℚ :=
    Polynomial.map_cyclotomic d (Int.castRingHom ℚ)
  rw [← hmap] at hrat
  exact monic_dvd_int_of_map_rat_dvd (Polynomial.cyclotomic.monic d ℤ) hrat

private lemma aeval_eq_zero_of_cyclotomic_dvd {d : ℕ} (hd : 0 < d) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ d) {P : Polynomial ℤ} (hdvd : Polynomial.cyclotomic d ℤ ∣ P) :
    Polynomial.aeval ζ P = 0 := by
  obtain ⟨Q, rfl⟩ := hdvd
  rw [map_mul]
  have h0 : Polynomial.aeval ζ (Polynomial.cyclotomic d ℤ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [Polynomial.map_cyclotomic d (algebraMap ℤ ℂ)]
    exact hζ.isRoot_cyclotomic hd
  rw [h0, zero_mul]

private lemma cyclotomic_rat_ne_of_ne {d1 d2 : ℕ} (h1 : 0 < d1) (h2 : 0 < d2) (hne : d1 ≠ d2) :
    Polynomial.cyclotomic d1 ℚ ≠ Polynomial.cyclotomic d2 ℚ := by
  intro heq
  set ζ1 := Complex.exp (2 * Real.pi * Complex.I / (d1 : ℂ))
  have hζ1 : IsPrimitiveRoot ζ1 d1 := Complex.isPrimitiveRoot_exp d1 (Nat.ne_of_gt h1)
  have hr : (Polynomial.cyclotomic d2 ℂ).IsRoot ζ1 := by
    have hmap1 : Polynomial.cyclotomic d1 ℂ = (Polynomial.cyclotomic d1 ℚ).map (algebraMap ℚ ℂ) :=
      (Polynomial.map_cyclotomic d1 (algebraMap ℚ ℂ)).symm
    have hmap2 : Polynomial.cyclotomic d2 ℂ = (Polynomial.cyclotomic d2 ℚ).map (algebraMap ℚ ℂ) :=
      (Polynomial.map_cyclotomic d2 (algebraMap ℚ ℂ)).symm
    rw [hmap2, ← heq, ← hmap1]
    exact hζ1.isRoot_cyclotomic h1
  haveI : NeZero (d2 : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.ne_of_gt h2)⟩
  have hζ1_d2 : IsPrimitiveRoot ζ1 d2 := (Polynomial.isRoot_cyclotomic_iff (n := d2)).mp hr
  exact hne (Nat.dvd_antisymm (hζ1.dvd_of_pow_eq_one d2 hζ1_d2.pow_eq_one)
    (hζ1_d2.dvd_of_pow_eq_one d1 hζ1.pow_eq_one))

private lemma prod_cyclotomic_dvd_of_forall_dvd (S : Finset ℕ) (hpos : ∀ d ∈ S, 0 < d)
    {P : Polynomial ℤ} (hdvd : ∀ d ∈ S, Polynomial.cyclotomic d ℤ ∣ P) :
    (∏ d ∈ S, Polynomial.cyclotomic d ℤ) ∣ P := by
  have hmonic : (∏ d ∈ S, Polynomial.cyclotomic d ℤ).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun d _ => Polynomial.cyclotomic.monic d ℤ)
  apply monic_dvd_int_of_map_rat_dvd hmonic
  rw [Polynomial.map_prod]
  have hmap : ∀ d ∈ S, (Polynomial.cyclotomic d ℤ).map (Int.castRingHom ℚ) =
      Polynomial.cyclotomic d ℚ := fun d _ => Polynomial.map_cyclotomic d (Int.castRingHom ℚ)
  rw [Finset.prod_congr rfl hmap]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro d1 hd1 d2 hd2 hne
    have hirr1 := Polynomial.cyclotomic.irreducible_rat (hpos d1 hd1)
    have hirr2 := Polynomial.cyclotomic.irreducible_rat (hpos d2 hd2)
    have hndvd : ¬ Polynomial.cyclotomic d1 ℚ ∣ Polynomial.cyclotomic d2 ℚ := by
      intro h
      rcases (hirr2.dvd_iff.mp h) with hu | hassoc
      · exact hirr1.not_isUnit hu
      · have heq := Polynomial.eq_of_monic_of_associated
          (Polynomial.cyclotomic.monic d1 ℚ) (Polynomial.cyclotomic.monic d2 ℚ) hassoc.symm
        exact cyclotomic_rat_ne_of_ne (hpos d1 hd1) (hpos d2 hd2) hne heq
    exact hirr1.coprime_iff_not_dvd.mpr hndvd
  · intro d hd
    rw [← Polynomial.map_cyclotomic d (Int.castRingHom ℚ)]
    exact Polynomial.map_dvd (Int.castRingHom ℚ) (hdvd d hd)

private lemma eval_one_cyclotomic_prime_pow_int {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    Polynomial.eval 1 (Polynomial.cyclotomic (p ^ j) ℤ) = (p : ℤ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp]
  simp [Polynomial.eval_finset_sum]

private lemma prime_pow_pow_dvd_card {L p : ℕ} (hp : p.Prime)
    (A : Finset (ZMod L)) (I : Finset ℕ) (hIpos : ∀ j ∈ I, 1 ≤ j)
    (hdvd : ∀ j ∈ I, Polynomial.cyclotomic (p ^ j) ℤ ∣ maskPoly A) :
    p ^ I.card ∣ A.card := by
  let S : Finset ℕ := I.image (fun j => p ^ j)
  have hSpos : ∀ d ∈ S, 0 < d := by
    intro d hd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
    exact pow_pos hp.pos j
  have hSdvd : ∀ d ∈ S, Polynomial.cyclotomic d ℤ ∣ maskPoly A := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    exact hdvd j hj
  have hprod := prod_cyclotomic_dvd_of_forall_dvd S hSpos hSdvd
  obtain ⟨Q, hQ⟩ := hprod
  have heval := congrArg (Polynomial.eval (1 : ℤ)) hQ
  rw [eval_one_maskPoly, Polynomial.eval_mul, Polynomial.eval_prod] at heval
  have hinj : Set.InjOn (fun j => p ^ j) (I : Set ℕ) := by
    intro a _ b _ h
    exact Nat.pow_right_injective hp.two_le h
  rw [Finset.prod_image hinj] at heval
  have hprod_eq : ∏ j ∈ I, Polynomial.eval 1 (Polynomial.cyclotomic (p ^ j) ℤ) = ((p ^ I.card : ℕ) : ℤ) := by
    calc ∏ j ∈ I, Polynomial.eval 1 (Polynomial.cyclotomic (p ^ j) ℤ)
        = ∏ _j ∈ I, (p : ℤ) := Finset.prod_congr rfl (fun j hj => eval_one_cyclotomic_prime_pow_int hp (hIpos j hj))
      _ = (p : ℤ) ^ I.card := Finset.prod_const _
      _ = ((p ^ I.card : ℕ) : ℤ) := by push_cast; rfl
  rw [hprod_eq] at heval
  exact Int.ofNat_dvd.mp ⟨Polynomial.eval 1 Q, heval⟩

private lemma cyclotomic_dvd_or_dvd_of_tiling {L : ℕ} [NeZero L]
    (χ : AddChar (ZMod L) ℂ)
    (hχ : ∀ z : ℤ, χ (z : ZMod L) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (L : ℂ)))
    {A B : Finset (ZMod L)}
    (hAB : ∀ z : ZMod L, ∃! q : A × B, q.1.1 + q.2.1 = z)
    {d : ℕ} (hd1 : 1 < d) (hdL : d ∣ L) :
    Polynomial.cyclotomic d ℤ ∣ maskPoly A ∨ Polynomial.cyclotomic d ℤ ∣ maskPoly B := by
  have hd0 : 0 < d := by omega
  have hLpos : 0 < L := NeZero.pos L
  set k := L / d
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hLpos hdL) hd0
  have hk_lt : k < L := Nat.div_lt_self hLpos hd1
  have hk_ne : (k : ZMod L) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff k L).mp h
    exact not_lt_of_ge (Nat.le_of_dvd hk_pos hdvd) hk_lt
  have hmul := tiling_fourier_mul_eq_zero χ hχ hAB hk_ne
  have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) := by
    congr 1
    have hkd : (k : ℂ) * (d : ℂ) = (L : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hdL
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd0)
    field_simp
    exact hkd
  have hA := aeval_exp_maskPoly χ hχ A k
  have hB := aeval_exp_maskPoly χ hχ B k
  rw [hexp_eq] at hA hB
  rw [← hA, ← hB] at hmul
  have hζ := Complex.isPrimitiveRoot_exp d (Nat.ne_of_gt hd0)
  rcases mul_eq_zero.mp hmul with hA0 | hB0
  · exact Or.inl (cyclotomic_dvd_of_aeval_primRoot hd0 hζ hA0)
  · exact Or.inr (cyclotomic_dvd_of_aeval_primRoot hd0 hζ hB0)

private lemma sum_chi_eq_zero_of_cyclotomic_dvd {L : ℕ} [NeZero L]
    (χ : AddChar (ZMod L) ℂ)
    (hχ : ∀ z : ℤ, χ (z : ZMod L) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (L : ℂ)))
    {B : Finset (ZMod L)} {x : ZMod L} (hx : x ≠ 0)
    (hdvd : Polynomial.cyclotomic (L / Nat.gcd x.val L) ℤ ∣ maskPoly B) :
    ∑ b ∈ B, χ (x * b) = 0 := by
  set g := Nat.gcd x.val L
  set d := L / g
  set u := x.val / g
  have hLpos : 0 < L := NeZero.pos L
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x.val hLpos
  have hgL : g ∣ L := Nat.gcd_dvd_right x.val L
  have hgx : g ∣ x.val := Nat.gcd_dvd_left x.val L
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (by
    rw [← ZMod.natCast_zmod_val x, h]; simp))
  have hxlt : x.val < L := x.val_lt
  have hglt : g < L := lt_of_le_of_lt (Nat.le_of_dvd hxpos hgx) hxlt
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hLpos hgL) hg_pos
  have hcop : Nat.Coprime u d := Nat.coprime_div_gcd_div_gcd hg_pos
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) d :=
    Complex.isPrimitiveRoot_exp d (Nat.ne_of_gt hd_pos)
  have hζu : IsPrimitiveRoot ((Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) ^ u) d :=
    hζ.pow_of_coprime u hcop
  have h0 := aeval_eq_zero_of_cyclotomic_dvd hd_pos hζu hdvd
  have hexp : (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) ^ u =
      Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (L : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have h1 : (g : ℂ) * (d : ℂ) = (L : ℂ) := by exact_mod_cast Nat.mul_div_cancel' hgL
    have h2 : (g : ℂ) * (u : ℂ) = (x.val : ℂ) := by exact_mod_cast Nat.mul_div_cancel' hgx
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    have hgne : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    field_simp
    calc (u : ℂ) * (L : ℂ)
        = (u : ℂ) * ((g : ℂ) * (d : ℂ)) := by rw [← h1]
      _ = (d : ℂ) * ((g : ℂ) * (u : ℂ)) := by ring
      _ = (d : ℂ) * (x.val : ℂ) := by rw [h2]
  rw [hexp, aeval_exp_maskPoly χ hχ B x.val, ZMod.natCast_zmod_val] at h0
  exact h0

private lemma base_p_diff_gcd {p k : ℕ} (hp : p.Prime) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ j ≤ k) (f1 f2 : J → Fin p) (hne : f1 ≠ f2) :
    ∃ j0 ∈ J, Nat.gcd
      ((∑ j : J, ((f1 j).val : ZMod (p ^ k)) * (p ^ (k - j.1) : ZMod (p ^ k))) -
       (∑ j : J, ((f2 j).val : ZMod (p ^ k)) * (p ^ (k - j.1) : ZMod (p ^ k)))).val (p ^ k) =
      p ^ (k - j0) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let S : Finset ℕ := J.filter (fun j => ∃ h : j ∈ J, f1 ⟨j, h⟩ ≠ f2 ⟨j, h⟩)
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    funext j
    by_contra hne'
    have hmem : j.1 ∈ S := Finset.mem_filter.mpr ⟨j.2, j.2, hne'⟩
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  set j0 := S.max' hSne
  have hj0S : j0 ∈ S := Finset.max'_mem S hSne
  have hj0J : j0 ∈ J := (Finset.mem_filter.mp hj0S).1
  have hj0ne : f1 ⟨j0, hj0J⟩ ≠ f2 ⟨j0, hj0J⟩ := by
    obtain ⟨_, h', hne'⟩ := Finset.mem_filter.mp hj0S
    exact hne'
  have hj0_le : ∀ j (hj : j ∈ J), j0 < j → f1 ⟨j, hj⟩ = f2 ⟨j, hj⟩ := by
    intro j hj hlt
    by_contra hne'
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨hj, hj, hne'⟩
    exact not_lt_of_ge (Finset.le_max' S j hmem) hlt
  set x : ZMod (p ^ k) :=
    (∑ j : J, ((f1 j).val : ZMod (p ^ k)) * (p ^ (k - j.1) : ZMod (p ^ k))) -
    (∑ j : J, ((f2 j).val : ZMod (p ^ k)) * (p ^ (k - j.1) : ZMod (p ^ k)))
  refine ⟨j0, hj0J, ?_⟩
  have hdiff_int : x = (((∑ j : J, (((f1 j).val : ℤ) - ((f2 j).val : ℤ)) * (p : ℤ) ^ (k - j.1)) : ℤ) : ZMod (p ^ k)) := by
    simp only [x, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow,
      Finset.sum_sub_distrib, sub_mul]
  set D : ℤ := ∑ j : J, (((f1 j).val : ℤ) - ((f2 j).val : ℤ)) * (p : ℤ) ^ (k - j.1)
  have h1 : (p ^ (k - j0) : ℤ) ∣ D := by
    refine Finset.dvd_sum ?_
    intro j _
    by_cases hlt : j0 < j.1
    · have heq := hj0_le j.1 j.2 hlt
      simp [heq]
    · have hle : k - j0 ≤ k - j.1 := by
        have h1 := hJ j.1 j.2
        have h2 := hJ j0 hj0J
        omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _
  have h2 : ¬ ((p ^ (k - j0 + 1) : ℤ) ∣ D) := by
    intro hdvd
    have hsplit : D = (((f1 ⟨j0, hj0J⟩).val : ℤ) - ((f2 ⟨j0, hj0J⟩).val : ℤ)) * (p : ℤ) ^ (k - j0) +
        ∑ j ∈ Finset.univ.erase (⟨j0, hj0J⟩ : J),
          (((f1 j).val : ℤ) - ((f2 j).val : ℤ)) * (p : ℤ) ^ (k - j.1) := by
      exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm
    have hrest : (p ^ (k - j0 + 1) : ℤ) ∣
        ∑ j ∈ Finset.univ.erase (⟨j0, hj0J⟩ : J),
          (((f1 j).val : ℤ) - ((f2 j).val : ℤ)) * (p : ℤ) ^ (k - j.1) := by
      refine Finset.dvd_sum ?_
      intro j hj
      have hne_j : j.1 ≠ j0 := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
      by_cases hlt : j0 < j.1
      · have heq := hj0_le j.1 j.2 hlt
        simp [heq]
      · have hle : k - j0 + 1 ≤ k - j.1 := by
          have h1 := hJ j.1 j.2
          have h2 := hJ j0 hj0J
          omega
        exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _
    rw [hsplit] at hdvd
    have hterm : (p ^ (k - j0 + 1) : ℤ) ∣
        (((f1 ⟨j0, hj0J⟩).val : ℤ) - ((f2 ⟨j0, hj0J⟩).val : ℤ)) * (p : ℤ) ^ (k - j0) :=
      (dvd_add_left hrest).mp hdvd
    rw [pow_succ'] at hterm
    have hpow_ne : ((p : ℤ) ^ (k - j0)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hpdvd : (p : ℤ) ∣ (((f1 ⟨j0, hj0J⟩).val : ℤ) - ((f2 ⟨j0, hj0J⟩).val : ℤ)) :=
      (mul_dvd_mul_iff_right hpow_ne).mp hterm
    have hlt1 : (f1 ⟨j0, hj0J⟩).val < p := (f1 _).isLt
    have hlt2 : (f2 ⟨j0, hj0J⟩).val < p := (f2 _).isLt
    obtain ⟨q, hq⟩ := hpdvd
    have hq0 : q = 0 := by
      have : -((p : ℤ)) < (p : ℤ) * q ∧ (p : ℤ) * q < (p : ℤ) := by omega
      nlinarith
    rw [hq0, mul_zero] at hq
    apply hj0ne
    apply Fin.ext
    omega
  have hpk_dvd : (p ^ (k - j0) : ℕ) ∣ x.val := by
    have hpk1 : (p ^ (k - j0) : ℕ) ∣ p ^ k := pow_dvd_pow p (Nat.sub_le k j0)
    have hcast : ((x.val : ℤ) : ZMod (p ^ k)) = (D : ZMod (p ^ k)) := by
      rw [← hdiff_int, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hsub : ((p ^ k : ℕ) : ℤ) ∣ (x.val : ℤ) - D := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hcast, sub_self]
    have hpk_z : ((p ^ (k - j0) : ℕ) : ℤ) ∣ (x.val : ℤ) := by
      have hdiv1 : ((p ^ (k - j0) : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := Int.ofNat_dvd.mpr hpk1
      have hdiv2 : ((p ^ (k - j0) : ℕ) : ℤ) ∣ (x.val : ℤ) - D := dvd_trans hdiv1 hsub
      have h1' : ((p ^ (k - j0) : ℕ) : ℤ) ∣ D := by simpa using h1
      have := dvd_add hdiv2 h1'
      simpa using this
    exact Int.ofNat_dvd.mp hpk_z
  have hpk_ndvd : ¬ (p ^ (k - j0 + 1) : ℕ) ∣ x.val := by
    intro hdiv
    have hj0_bounds := hJ j0 hj0J
    have hpk1 : (p ^ (k - j0 + 1) : ℕ) ∣ p ^ k := pow_dvd_pow p (by omega)
    have hcast : ((x.val : ℤ) : ZMod (p ^ k)) = (D : ZMod (p ^ k)) := by
      rw [← hdiff_int, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hsub : ((p ^ k : ℕ) : ℤ) ∣ (x.val : ℤ) - D := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hcast, sub_self]
    have hdiv1 : ((p ^ (k - j0 + 1) : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := Int.ofNat_dvd.mpr hpk1
    have hdiv2 : ((p ^ (k - j0 + 1) : ℕ) : ℤ) ∣ (x.val : ℤ) - D := dvd_trans hdiv1 hsub
    have hdivx : ((p ^ (k - j0 + 1) : ℕ) : ℤ) ∣ (x.val : ℤ) := Int.ofNat_dvd.mpr hdiv
    have hdivD : ((p ^ (k - j0 + 1) : ℕ) : ℤ) ∣ D := by
      have := dvd_sub hdivx hdiv2
      simpa using this
    exact h2 (by simpa using hdivD)
  have hgdvd : Nat.gcd x.val (p ^ k) ∣ p ^ k := Nat.gcd_dvd_right _ _
  obtain ⟨e, he_le, he_eq⟩ := (Nat.dvd_prime_pow hp).mp hgdvd
  have hge : k - j0 ≤ e := by
    have hle_gcd : p ^ (k - j0) ∣ Nat.gcd x.val (p ^ k) :=
      Nat.dvd_gcd hpk_dvd (pow_dvd_pow p (Nat.sub_le k j0))
    rw [he_eq] at hle_gcd
    exact (Nat.pow_dvd_pow_iff_le_right hp.two_le).mp hle_gcd
  have hle : e ≤ k - j0 := by
    by_contra hgt
    have he1 : k - j0 + 1 ≤ e := by omega
    have : p ^ (k - j0 + 1) ∣ x.val :=
      dvd_trans (pow_dvd_pow p he1) (he_eq ▸ Nat.gcd_dvd_left x.val (p ^ k))
    exact hpk_ndvd this
  rw [he_eq, Nat.le_antisymm hle hge]

private lemma solve_prime_pow {L p k : ℕ} [NeZero L] (hp : p.Prime) (hL : L = p ^ k)
    (χ : AddChar (ZMod L) ℂ)
    (hχ : ∀ z : ℤ, χ (z : ZMod L) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (L : ℂ)))
    (A : Finset (ZMod L)) (ℬ : Finset (Finset (ZMod L)))
    (hℬ : ∀ B ∈ ℬ, ∀ z : ZMod L, ∃! q : A × B, q.1.1 + q.2.1 = z) :
    ∃ Γ : Finset (ZMod L), 0 ∈ Γ ∧ (∀ B ∈ ℬ, Γ.card = B.card) ∧
      (∀ B ∈ ℬ, ∀ g ∈ Γ, ∀ j ∈ Γ, g ≠ j → ∑ b ∈ B, χ ((g - j) * b) = 0) := by
  classical
  subst hL
  by_cases hℬempty : ℬ = ∅
  · refine ⟨{0}, by simp, ?_, ?_⟩
    · intro B hB; simp [hℬempty] at hB
    · intro B hB; simp [hℬempty] at hB
  obtain ⟨B0, hB0⟩ := Finset.nonempty_iff_ne_empty.mpr hℬempty
  let K : Finset ℕ := (Finset.range k).image (· + 1)
  let IA : Finset ℕ := K.filter (fun j => Polynomial.cyclotomic (p ^ j) ℤ ∣ maskPoly A)
  let J : Finset ℕ := K \ IA
  have hKcard : K.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hJbounds : ∀ j ∈ J, 1 ≤ j ∧ j ≤ k := by
    intro j hj
    have hjK := (Finset.mem_sdiff.mp hj).1
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hjK
    have := Finset.mem_range.mp hm
    omega
  have hIAbounds : ∀ j ∈ IA, 1 ≤ j := by
    intro j hj
    have hjK := (Finset.mem_filter.mp hj).1
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hjK
    omega
  have hB_info : ∀ B ∈ ℬ, (∀ j ∈ J, Polynomial.cyclotomic (p ^ j) ℤ ∣ maskPoly B) ∧ B.card = p ^ J.card := by
    intro B hB
    have hAB := hℬ B hB
    have hJ_dvd_B : ∀ j ∈ J, Polynomial.cyclotomic (p ^ j) ℤ ∣ maskPoly B := by
      intro j hj
      have hjK := (Finset.mem_sdiff.mp hj).1
      have hjNotA : ¬ Polynomial.cyclotomic (p ^ j) ℤ ∣ maskPoly A := by
        intro hd
        exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hjK, hd⟩)
      have hjb := hJbounds j hj
      have h1lt : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
      have hdvdL : p ^ j ∣ p ^ k := pow_dvd_pow p hjb.2
      exact (cyclotomic_dvd_or_dvd_of_tiling χ hχ hAB h1lt hdvdL).resolve_left hjNotA
    have hAdvd : p ^ IA.card ∣ A.card :=
      prime_pow_pow_dvd_card hp A IA hIAbounds (fun j hj => (Finset.mem_filter.mp hj).2)
    have hBdvd : p ^ J.card ∣ B.card :=
      prime_pow_pow_dvd_card hp B J (fun j hj => (hJbounds j hj).1) hJ_dvd_B
    have hmul : A.card * B.card = p ^ k := tiling_card_mul hAB
    have hcard_sum : IA.card + J.card = k := by
      have hsub : IA ⊆ K := Finset.filter_subset _ _
      rw [← hKcard, ← Finset.card_sdiff_add_card_eq_card hsub, add_comm]
    have hApos : 0 < A.card := by
      by_contra h0
      have hA0 : A.card = 0 := by omega
      rw [hA0, zero_mul] at hmul
      exact (pow_ne_zero k hp.ne_zero) hmul.symm
    have hBpos : 0 < B.card := by
      by_contra h0
      have hB0 : B.card = 0 := by omega
      rw [hB0, mul_zero] at hmul
      exact (pow_ne_zero k hp.ne_zero) hmul.symm
    have hAle : p ^ IA.card ≤ A.card := Nat.le_of_dvd hApos hAdvd
    have hBle : p ^ J.card ≤ B.card := Nat.le_of_dvd hBpos hBdvd
    have hBeq : B.card = p ^ J.card := by
      by_contra hne
      have hBlt : p ^ J.card < B.card := lt_of_le_of_ne hBle (Ne.symm hne)
      have hlt : p ^ IA.card * p ^ J.card < A.card * B.card :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hAle) (Nat.mul_lt_mul_of_pos_left hBlt hApos)
      rw [← pow_add, hcard_sum, hmul] at hlt
      exact lt_irrefl _ hlt
    exact ⟨hJ_dvd_B, hBeq⟩
  let φ : (J → Fin p) → ZMod (p ^ k) :=
    fun f => ∑ j : J, ((f j).val : ZMod (p ^ k)) * (p ^ (k - j.1) : ZMod (p ^ k))
  have hφ_inj : Function.Injective φ := by
    intro f1 f2 h
    by_contra hne
    obtain ⟨j0, hj0, hgcd⟩ := base_p_diff_gcd hp J hJbounds f1 f2 hne
    have hzero : φ f1 - φ f2 = 0 := sub_eq_zero.mpr h
    rw [hzero] at hgcd
    simp only [ZMod.val_zero, Nat.gcd_zero_left] at hgcd
    have hjb := hJbounds j0 hj0
    have hlt : p ^ (k - j0) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  let Γ : Finset (ZMod (p ^ k)) := Finset.univ.image φ
  refine ⟨Γ, ?_, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨fun _ => ⟨0, hp.pos⟩, Finset.mem_univ _, ?_⟩
    simp [φ]
  · intro B hB
    rw [(hB_info B hB).2]
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe]
  · intro B hB g hg g' hg' hne
    obtain ⟨f1, _, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨f2, _, rfl⟩ := Finset.mem_image.mp hg'
    have hfne : f1 ≠ f2 := fun h => hne (congrArg φ h)
    obtain ⟨j0, hj0, hgcd⟩ := base_p_diff_gcd hp J hJbounds f1 f2 hfne
    have hjb := hJbounds j0 hj0
    have hdiv_eq : p ^ k / Nat.gcd (φ f1 - φ f2).val (p ^ k) = p ^ j0 := by
      rw [hgcd]
      have hpow : p ^ k = p ^ (k - j0) * p ^ j0 := by
        rw [← pow_add, Nat.sub_add_cancel hjb.2]
      rw [hpow, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    apply sum_chi_eq_zero_of_cyclotomic_dvd χ hχ (sub_ne_zero.mpr hne)
    rw [hdiv_eq]
    exact (hB_info B hB).1 j0 hj0

private lemma prime_pow_of_odd_powerful_le_150 {L : ℕ} (hL150 : L ≤ 150) (hLgt1 : 1 < L)
    (hodd : L % 2 = 1) (hpow : ∀ p : ℕ, p.Prime → p ∣ L → p * p ∣ L) :
    ∃ p k : ℕ, p.Prime ∧ L = p ^ k := by
  set p := L.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have huniq : ∀ q : ℕ, q.Prime → q ∣ L → q = p := by
    intro q hq hqL
    by_contra hne
    have hpL : p ∣ L := Nat.minFac_dvd L
    have hp2 : p * p ∣ L := hpow p hp hpL
    have hq2 : q * q ∣ L := hpow q hq hqL
    have hcpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hne)
    have hcop : Nat.Coprime (p * p) (q * q) :=
      (hcpq.mul_left hcpq).mul_right (hcpq.mul_left hcpq)
    have hmul : (p * p) * (q * q) ∣ L := hcop.mul_dvd_of_dvd_of_dvd hp2 hq2
    have hle : (p * p) * (q * q) ≤ L := Nat.le_of_dvd (by omega) hmul
    have hp_ne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpL
      omega
    have hq_ne2 : q ≠ 2 := by
      intro h2
      rw [h2] at hqL
      omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hpq : 15 ≤ p * q := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 5 ≤ p := by
          have : q ≠ 4 := by intro h4; rw [h4] at hq; norm_num at hq
          have : p ≠ 4 := by intro h4; rw [h4] at hp; norm_num at hp
          omega
        nlinarith
      · have : 5 ≤ q := by
          have : p ≠ 4 := by intro h4; rw [h4] at hp; norm_num at hp
          have : q ≠ 4 := by intro h4; rw [h4] at hq; norm_num at hq
          omega
        nlinarith
    nlinarith
  refine ⟨p, L.factorization p, hp, ?_⟩
  have hL0 : L ≠ 0 := by omega
  have hfac := Nat.prod_factorization_pow_eq_self hL0
  have hsupp : L.factorization.support = {p} := by
    ext q
    simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
    constructor
    · intro hq0
      have hqmem : q ∈ L.primeFactors := by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hq0
      exact huniq q (Nat.prime_of_mem_primeFactors hqmem) (Nat.dvd_of_mem_primeFactors hqmem)
    · rintro rfl
      have hmem : p ∈ L.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd L, hL0⟩
      rw [← Nat.support_factorization] at hmem
      exact Finsupp.mem_support_iff.mp hmem
  calc L = L.factorization.prod (fun x1 x2 => x1 ^ x2) := hfac.symm
    _ = p ^ L.factorization p := by rw [Finsupp.prod, hsupp, Finset.prod_singleton]

end OMA.FugledeDim1H1

theorem OMA.solution :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro L hL150 _ hodd hpow χ hχ A ℬ hA5 hℬ
  have hL5 : 5 ≤ L := by
    have hle : A.card ≤ Fintype.card (ZMod L) := Finset.card_le_univ A
    rw [ZMod.card] at hle
    omega
  obtain ⟨p, k, hp, hLpk⟩ := OMA.FugledeDim1H1.prime_pow_of_odd_powerful_le_150 hL150 (by omega) hodd hpow
  exact OMA.FugledeDim1H1.solve_prime_pow hp hLpk χ hχ A ℬ (fun B hB => (hℬ B hB).2)
