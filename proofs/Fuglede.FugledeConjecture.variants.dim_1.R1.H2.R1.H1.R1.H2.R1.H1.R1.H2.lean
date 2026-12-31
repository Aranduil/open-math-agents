import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of H2 (150 < L <= 300, odd powerful): every such L is either a prime power p^k
(169, 243, 289) or L = 225 = 3^2 * 5^2. Prime powers are handled by the general prime-power
Coven-Meyerowitz spectrum construction; L = 225 is handled by (T1) and (T2) for 3^2 * 5^2,
using the explicit factorization of cyclotomic (3^j * 5^m) and 5X + 3Y in {5, 15}.
-/

namespace OMA.FugledeDim1H2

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
    obtain ⟨_, _, hne'⟩ := Finset.mem_filter.mp hj0S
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

/-! ### Case L = 225 = 3^2 * 5^2 -/

private noncomputable def phi15 : Polynomial ℤ :=
  1 - X + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8

private lemma phi15_mul_eq :
    phi15 * (X ^ 2 + X + 1) * (X ^ 5 - 1) = X ^ 15 - 1 := by
  unfold phi15
  ring

private lemma phi15_comp_monic (step : ℕ) (hstep : 0 < step) :
    (phi15.comp (X ^ step)).Monic := by
  have h1 : phi15.Monic := by
    unfold phi15
    monicity!
  have h2 : (X ^ step : Polynomial ℤ).Monic := Polynomial.monic_X_pow step
  exact h1.comp h2 (by rw [Polynomial.natDegree_X_pow]; omega)

private lemma phi15_comp_natDegree (step : ℕ) :
    (phi15.comp (X ^ step)).natDegree = 8 * step := by
  have hdeg : phi15.natDegree = 8 := by
    unfold phi15
    compute_degree!
  rw [Polynomial.natDegree_comp, hdeg, Polynomial.natDegree_X_pow]

private lemma cyclotomic_eq_phi15_comp {j m : ℕ} (hj : j = 1 ∨ j = 2) (hm : m = 1 ∨ m = 2) :
    Polynomial.cyclotomic (3 ^ j * 5 ^ m) ℤ = phi15.comp (X ^ (3 ^ (j - 1) * 5 ^ (m - 1))) := by
  set M := 3 ^ j * 5 ^ m
  set step := 3 ^ (j - 1) * 5 ^ (m - 1)
  have hMpos : 0 < M := by positivity
  have hstep_pos : 0 < step := by positivity
  have hM15 : M = 15 * step := by
    rcases hj with rfl | rfl <;> rcases hm with rfl | rfl <;> norm_num [M, step]
  have htot : Nat.totient M = 8 * step := by
    have hcop : Nat.Coprime (3 ^ j) (5 ^ m) := (by decide : Nat.Coprime 3 5).pow j m
    rw [show M = 3 ^ j * 5 ^ m from rfl, Nat.totient_mul hcop,
      Nat.totient_prime_pow (by decide : Nat.Prime 3) (by rcases hj with rfl | rfl <;> omega),
      Nat.totient_prime_pow (by decide : Nat.Prime 5) (by rcases hm with rfl | rfl <;> omega)]
    dsimp [step]
    ring
  have hζM : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) M :=
    Complex.isPrimitiveRoot_exp M (Nat.ne_of_gt hMpos)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hζ15 : IsPrimitiveRoot (ζ ^ step) 15 := by
    have h1 := hζM.pow_of_dvd (Nat.ne_of_gt hstep_pos) (show step ∣ M by rw [hM15]; exact dvd_mul_left _ _)
    have hdiv : M / step = 15 := by rw [hM15, Nat.mul_div_cancel _ hstep_pos]
    rwa [hdiv] at h1
  have hroot : Polynomial.aeval ζ (phi15.comp (X ^ step)) = 0 := by
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    have hmul := congrArg (Polynomial.aeval (ζ ^ step)) phi15_mul_eq
    simp only [map_mul, map_sub, map_add, map_pow, map_one, Polynomial.aeval_X] at hmul
    rw [hζ15.pow_eq_one, sub_self] at hmul
    have hne5 : (ζ ^ step) ^ 5 - 1 ≠ 0 := by
      intro h
      have h5 : (ζ ^ step) ^ 5 = 1 := sub_eq_zero.mp h
      have hdvd := hζ15.dvd_of_pow_eq_one 5 h5
      norm_num at hdvd
    have hne3 : (ζ ^ step) ^ 2 + (ζ ^ step) + 1 ≠ 0 := by
      intro h
      have h3 : (ζ ^ step) ^ 3 = 1 := by
        have : (ζ ^ step) ^ 3 - 1 = ((ζ ^ step) ^ 2 + (ζ ^ step) + 1) * ((ζ ^ step) - 1) := by ring
        rw [h, zero_mul] at this
        exact sub_eq_zero.mp this
      have hdvd := hζ15.dvd_of_pow_eq_one 3 h3
      norm_num at hdvd
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne5)).resolve_right hne3
  have hdvd : Polynomial.cyclotomic M ℤ ∣ phi15.comp (X ^ step) :=
    cyclotomic_dvd_of_aeval_primRoot hMpos hζM hroot
  obtain ⟨Q, hQ⟩ := hdvd
  have hmonic1 : (Polynomial.cyclotomic M ℤ).Monic := Polynomial.cyclotomic.monic M ℤ
  have hmonic2 : (phi15.comp (X ^ step)).Monic := phi15_comp_monic step hstep_pos
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hmonic2.ne_zero hQ
  have hdegQ : Q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hQ
    rw [phi15_comp_natDegree, Polynomial.natDegree_mul hmonic1.ne_zero hQne,
      Polynomial.natDegree_cyclotomic, htot] at hdeg
    omega
  have hQlc : Q.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [hmonic2.leadingCoeff, Polynomial.leadingCoeff_mul, hmonic1.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ1 : Q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdegQ]
    have : Q.coeff 0 = 1 := by
      rw [← hdegQ]
      exact hQlc
    rw [this, map_one]
  rw [hQ, hQ1, mul_one]

private lemma phi15_comp_expand (step : ℕ) :
    phi15.comp (X ^ step) =
      1 - X ^ step + X ^ (3 * step) - X ^ (4 * step) + X ^ (5 * step) - X ^ (7 * step) + X ^ (8 * step) := by
  unfold phi15
  simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp,
    Polynomial.pow_comp, ← pow_mul]
  ring

private lemma coeff_mul_phi15_comp (Q : Polynomial ℤ) (step r t : ℕ) (hr : r < step) :
    (Q * phi15.comp (X ^ step)).coeff (r + step * t) =
      Q.coeff (r + step * t)
      - (if 1 ≤ t then Q.coeff (r + step * (t - 1)) else 0)
      + (if 3 ≤ t then Q.coeff (r + step * (t - 3)) else 0)
      - (if 4 ≤ t then Q.coeff (r + step * (t - 4)) else 0)
      + (if 5 ≤ t then Q.coeff (r + step * (t - 5)) else 0)
      - (if 7 ≤ t then Q.coeff (r + step * (t - 7)) else 0)
      + (if 8 ≤ t then Q.coeff (r + step * (t - 8)) else 0) := by
  rw [phi15_comp_expand]
  simp only [mul_add, mul_sub, mul_one, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_mul_X_pow']
  have hterm : ∀ k : ℕ, (if k * step ≤ r + step * t then Q.coeff (r + step * t - k * step) else 0) =
      if k ≤ t then Q.coeff (r + step * (t - k)) else 0 := by
    intro k
    by_cases hk : k ≤ t
    · rw [if_pos hk, if_pos (by nlinarith)]
      congr 1
      have hle : k * step ≤ step * t := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left step hk
      rw [Nat.add_sub_assoc hle, Nat.mul_comm k step, ← Nat.mul_sub_left_distrib]
    · rw [if_neg hk, if_neg (by nlinarith)]
  have h1 : (if step ≤ r + step * t then Q.coeff (r + step * t - step) else 0) =
      if 1 ≤ t then Q.coeff (r + step * (t - 1)) else 0 := by
    simpa using hterm 1
  rw [h1, hterm 3, hterm 4, hterm 5, hterm 7, hterm 8]

private lemma phi15_rect_eq (q : ℕ → ℤ) (hq : ∀ t, 7 ≤ t → q t = 0) :
    let val : ℕ → ℤ := fun t =>
      q t - (if 1 ≤ t then q (t - 1) else 0)
      + (if 3 ≤ t then q (t - 3) else 0)
      - (if 4 ≤ t then q (t - 4) else 0)
      + (if 5 ≤ t then q (t - 5) else 0)
      - (if 7 ≤ t then q (t - 7) else 0)
      + (if 8 ≤ t then q (t - 8) else 0)
    ∀ u : Fin 3, ∀ v : Fin 5,
      val ((5 * u.val + 3 * v.val) % 15) =
        val ((5 * u.val) % 15) + val ((3 * v.val) % 15) - val 0 := by
  intro val u v
  have hq7 := hq 7 (by omega)
  have hq8 := hq 8 (by omega)
  have hq9 := hq 9 (by omega)
  have hq10 := hq 10 (by omega)
  have hq11 := hq 11 (by omega)
  have hq12 := hq 12 (by omega)
  have hq13 := hq 13 (by omega)
  have hq14 := hq 14 (by omega)
  fin_cases u <;> fin_cases v <;>
    simp only [val, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.val_mk] <;>
    norm_num <;>
    simp only [hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14] <;>
    ring

private lemma t2_225 {A : Finset (ZMod 225)} (hAcard : A.card = 5 ∨ A.card = 15)
    {j m : ℕ} (hj : j = 1 ∨ j = 2) (hm : m = 1 ∨ m = 2)
    (hdvd : Polynomial.cyclotomic (3 ^ j * 5 ^ m) ℤ ∣ maskPoly A) :
    Polynomial.cyclotomic (3 ^ j) ℤ ∣ maskPoly A ∨ Polynomial.cyclotomic (5 ^ m) ℤ ∣ maskPoly A := by
  classical
  set M := 3 ^ j * 5 ^ m
  set step := 3 ^ (j - 1) * 5 ^ (m - 1)
  have hMpos : 0 < M := by positivity
  have hstep_pos : 0 < step := by positivity
  have hM15 : M = 15 * step := by
    rcases hj with rfl | rfl <;> rcases hm with rfl | rfl <;> norm_num [M, step]
  let c : ℕ → ℕ := fun n => (A.filter (fun a => a.val % M = n)).card
  let Pred : Polynomial ℤ := ∑ n ∈ Finset.range M, (c n : ℤ) • Polynomial.X ^ n
  have haeval_eq : ∀ ζ : ℂ, ζ ^ M = 1 → Polynomial.aeval ζ Pred = Polynomial.aeval ζ (maskPoly A) := by
    intro ζ hζM
    simp only [Pred, maskPoly, map_sum, zsmul_eq_mul, map_mul, map_natCast, map_pow,
      Polynomial.aeval_X, Int.cast_natCast]
    have hpow_mod : ∀ a : ZMod 225, ζ ^ a.val = ζ ^ (a.val % M) := by
      intro a
      conv_lhs => rw [← Nat.div_add_mod a.val M, pow_add, pow_mul, hζM, one_pow, one_mul]
    calc ∑ n ∈ Finset.range M, (c n : ℂ) * ζ ^ n
        = ∑ n ∈ Finset.range M, ∑ _a ∈ A.filter (fun a => a.val % M = n), ζ ^ n := by
            refine Finset.sum_congr rfl ?_
            intro n _
            simp [c]
      _ = ∑ n ∈ Finset.range M, ∑ a ∈ A.filter (fun a => a.val % M = n), ζ ^ a.val := by
            refine Finset.sum_congr rfl ?_
            intro n _
            refine Finset.sum_congr rfl ?_
            intro a ha
            rw [hpow_mod a, (Finset.mem_filter.mp ha).2]
      _ = ∑ a ∈ A, ζ ^ a.val := by
            exact Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_range.mpr (Nat.mod_lt _ hMpos)) _
  have hζM : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) M :=
    Complex.isPrimitiveRoot_exp M (Nat.ne_of_gt hMpos)
  have hPred_root : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) Pred = 0 := by
    rw [haeval_eq _ hζM.pow_eq_one]
    exact aeval_eq_zero_of_cyclotomic_dvd hMpos hζM hdvd
  have hPred_dvd : Polynomial.cyclotomic M ℤ ∣ Pred :=
    cyclotomic_dvd_of_aeval_primRoot hMpos hζM hPred_root
  rw [cyclotomic_eq_phi15_comp hj hm] at hPred_dvd
  obtain ⟨Q, hQ⟩ := hPred_dvd
  have hPred_coeff : ∀ n, n < M → Pred.coeff n = (c n : ℤ) := by
    intro n hn
    simp only [Pred, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_X_pow,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range M) n]
    simp [Finset.mem_range.mpr hn]
  have hPred_deg : Pred.natDegree < M := by
    have hle : Pred.natDegree ≤ M - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [Pred, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_X_pow,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      apply Finset.sum_eq_zero
      intro n hn
      have hnM : n < M := Finset.mem_range.mp hn
      rw [if_neg (by omega)]
    omega
  have hQ_zero : ∀ k, 7 * step ≤ k → Q.coeff k = 0 := by
    intro k hk
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg := congrArg Polynomial.natDegree hQ
      change Pred.natDegree = (phi15.comp (X ^ step) * Q).natDegree at hdeg
      rw [Polynomial.natDegree_mul (phi15_comp_monic step hstep_pos).ne_zero hQ0,
        phi15_comp_natDegree] at hdeg
      omega
  have hQ_comm : Pred = Q * phi15.comp (X ^ step) := by rw [hQ, mul_comm]
  let a : ℕ → Fin 3 → Fin 5 → ℤ := fun r u v =>
    (c (r + step * ((5 * u.val + 3 * v.val) % 15)) : ℤ)
  have ha_rect : ∀ r < step, ∀ u : Fin 3, ∀ v : Fin 5,
      a r u v = a r u 0 + a r 0 v - a r 0 0 := by
    intro r hr u v
    have hcoeff_eq : ∀ t < 15, (c (r + step * t) : ℤ) =
        Q.coeff (r + step * t)
        - (if 1 ≤ t then Q.coeff (r + step * (t - 1)) else 0)
        + (if 3 ≤ t then Q.coeff (r + step * (t - 3)) else 0)
        - (if 4 ≤ t then Q.coeff (r + step * (t - 4)) else 0)
        + (if 5 ≤ t then Q.coeff (r + step * (t - 5)) else 0)
        - (if 7 ≤ t then Q.coeff (r + step * (t - 7)) else 0)
        + (if 8 ≤ t then Q.coeff (r + step * (t - 8)) else 0) := by
      intro t ht
      rw [← hPred_coeff (r + step * t) (by nlinarith), hQ_comm]
      exact coeff_mul_phi15_comp Q step r t hr
    have hrect := phi15_rect_eq (fun t => Q.coeff (r + step * t))
      (fun t ht => hQ_zero (r + step * t) (by nlinarith)) u v
    have h1 := hcoeff_eq ((5 * u.val + 3 * v.val) % 15) (Nat.mod_lt _ (by omega))
    have h2 := hcoeff_eq ((5 * u.val) % 15) (Nat.mod_lt _ (by omega))
    have h3 := hcoeff_eq ((3 * v.val) % 15) (Nat.mod_lt _ (by omega))
    have h4 := hcoeff_eq 0 (by omega)
    dsimp only [a]
    simp only [Fin.val_zero, mul_zero, add_zero, zero_add, Nat.zero_mod] at *
    linarith
  have hex_decomp : ∀ r < step, ∃ (α : Fin 3 → ℤ) (β : Fin 5 → ℤ),
      (∀ u, 0 ≤ α u) ∧ (∀ v, 0 ≤ β v) ∧ (∀ u v, a r u v = α u + β v) := by
    intro r hr
    obtain ⟨u0, _, hu0⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3)) (fun u => a r u 0)
      Finset.univ_nonempty
    refine ⟨fun u => a r u 0 - a r u0 0, fun v => a r u0 v, ?_, ?_, ?_⟩
    · intro u; dsimp only; have := hu0 u (Finset.mem_univ u); omega
    · intro v; exact Nat.cast_nonneg _
    · intro u v
      have h1 := ha_rect r hr u v
      have h2 := ha_rect r hr u0 v
      linarith
  choose! α β hα_nn hβ_nn hαβ using hex_decomp
  have hbij : Function.Bijective (fun p : Fin 3 × Fin 5 => (⟨(5 * p.1.val + 3 * p.2.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
    have hinj : ∀ p1 p2 : Fin 3 × Fin 5,
        (5 * p1.1.val + 3 * p1.2.val) % 15 = (5 * p2.1.val + 3 * p2.2.val) % 15 → p1 = p2 := by decide
    intro p1 p2 h
    exact hinj p1 p2 (congrArg Fin.val h)
  let e15 : Fin 3 × Fin 5 ≃ Fin 15 := Equiv.ofBijective _ hbij
  have hcard_sum : (A.card : ℤ) =
      ∑ r ∈ Finset.range step, ∑ u : Fin 3, ∑ v : Fin 5, a r u v := by
    have h1 : (A.card : ℤ) = ∑ n ∈ Finset.range M, (c n : ℤ) := by
      have hnat : A.card = ∑ n ∈ Finset.range M, c n := by
        simpa [c] using (Finset.card_eq_sum_card_fiberwise
          (f := fun a : ZMod 225 => a.val % M)
          (s := A) (t := Finset.range M)
          (fun a _ => Finset.mem_range.mpr (Nat.mod_lt _ hMpos)))
      exact_mod_cast hnat
    rw [h1]
    have h2 : ∑ n ∈ Finset.range M, (c n : ℤ) =
        ∑ r ∈ Finset.range step, ∑ t : Fin 15, (c (r + step * t.val) : ℤ) := by
      let f : Fin step × Fin 15 → Fin M := fun p => ⟨p.1.val + step * p.2.val, by
        have := p.1.isLt; have := p.2.isLt; nlinarith⟩
      have hf : Function.Bijective f := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [hM15, mul_comm]⟩
        intro p1 p2 h
        have hv : p1.1.val + step * p1.2.val = p2.1.val + step * p2.2.val := congrArg Fin.val h
        have h1lt := p1.1.isLt
        have h2lt := p2.1.isLt
        have hq : p1.2.val = p2.2.val := by
          have := congrArg (· / step) hv
          rw [Nat.add_mul_div_left _ _ hstep_pos, Nat.add_mul_div_left _ _ hstep_pos,
            Nat.div_eq_of_lt h1lt, Nat.div_eq_of_lt h2lt, zero_add, zero_add] at this
          exact this
        have hr : p1.1.val = p2.1.val := by nlinarith
        exact Prod.ext (Fin.ext hr) (Fin.ext hq)
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      rw [← Fintype.sum_prod_type']
      exact (Equiv.sum_comp (Equiv.ofBijective f hf) (fun n : Fin M => (c n.val : ℤ))).symm
    rw [h2]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp e15 (fun t : Fin 15 => (c (r + step * t.val) : ℤ))).symm
  set X : ℤ := ∑ r ∈ Finset.range step, ∑ u : Fin 3, α r u
  set Y : ℤ := ∑ r ∈ Finset.range step, ∑ v : Fin 5, β r v
  have hXnn : 0 ≤ X := Finset.sum_nonneg (fun r hr => Finset.sum_nonneg (fun u _ => hα_nn r (Finset.mem_range.mp hr) u))
  have hYnn : 0 ≤ Y := Finset.sum_nonneg (fun r hr => Finset.sum_nonneg (fun v _ => hβ_nn r (Finset.mem_range.mp hr) v))
  have hlin : (A.card : ℤ) = 5 * X + 3 * Y := by
    rw [hcard_sum]
    have hstep_eq : ∀ r ∈ Finset.range step,
        ∑ u : Fin 3, ∑ v : Fin 5, a r u v = 5 * (∑ u : Fin 3, α r u) + 3 * (∑ v : Fin 5, β r v) := by
      intro r hr
      have hrlt := Finset.mem_range.mp hr
      calc ∑ u : Fin 3, ∑ v : Fin 5, a r u v
          = ∑ u : Fin 3, ∑ v : Fin 5, (α r u + β r v) :=
              Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hαβ r hrlt u v))
        _ = ∑ u : Fin 3, (5 * α r u + ∑ v : Fin 5, β r v) := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              simp
        _ = 5 * (∑ u : Fin 3, α r u) + 3 * (∑ v : Fin 5, β r v) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              simp
    rw [Finset.sum_congr rfl hstep_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hXY : X = 0 ∨ Y = 0 := by
    rcases hAcard with h5 | h15 <;> omega
  have hPred_sum_uv : ∀ ζ : ℂ, ζ ^ M = 1 →
      Polynomial.aeval ζ Pred =
        ∑ r ∈ Finset.range step, ∑ u : Fin 3, ∑ v : Fin 5,
          (a r u v : ℂ) * ζ ^ (r + step * (5 * u.val + 3 * v.val)) := by
    intro ζ hζM1
    have h1 : Polynomial.aeval ζ Pred = ∑ n ∈ Finset.range M, (c n : ℂ) * ζ ^ n := by
      simp [Pred, map_sum, zsmul_eq_mul]
    rw [h1]
    have h2 : ∑ n ∈ Finset.range M, (c n : ℂ) * ζ ^ n =
        ∑ r ∈ Finset.range step, ∑ t : Fin 15, (c (r + step * t.val) : ℂ) * ζ ^ (r + step * t.val) := by
      let f : Fin step × Fin 15 → Fin M := fun p => ⟨p.1.val + step * p.2.val, by
        have := p.1.isLt; have := p.2.isLt; nlinarith⟩
      have hf : Function.Bijective f := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [hM15, mul_comm]⟩
        intro p1 p2 h
        have hv : p1.1.val + step * p1.2.val = p2.1.val + step * p2.2.val := congrArg Fin.val h
        have h1lt := p1.1.isLt
        have h2lt := p2.1.isLt
        have hq : p1.2.val = p2.2.val := by
          have := congrArg (· / step) hv
          rw [Nat.add_mul_div_left _ _ hstep_pos, Nat.add_mul_div_left _ _ hstep_pos,
            Nat.div_eq_of_lt h1lt, Nat.div_eq_of_lt h2lt, zero_add, zero_add] at this
          exact this
        have hr : p1.1.val = p2.1.val := by nlinarith
        exact Prod.ext (Fin.ext hr) (Fin.ext hq)
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, ← Fintype.sum_prod_type']
      exact (Equiv.sum_comp (Equiv.ofBijective f hf) (fun n : Fin M => (c n.val : ℂ) * ζ ^ n.val)).symm
    rw [h2]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp e15 (fun t : Fin 15 => (c (r + step * t.val) : ℂ) * ζ ^ (r + step * t.val))]
    refine Finset.sum_congr rfl ?_
    intro p _
    dsimp only [e15, Equiv.ofBijective_apply, a]
    congr 1
    show ζ ^ (r + step * ((5 * p.1.val + 3 * p.2.val) % 15)) =
      ζ ^ (r + step * (5 * p.1.val + 3 * p.2.val))
    have hmod : step * (5 * p.1.val + 3 * p.2.val) =
        M * ((5 * p.1.val + 3 * p.2.val) / 15) + step * ((5 * p.1.val + 3 * p.2.val) % 15) := by
      have hdiv := Nat.div_add_mod (5 * p.1.val + 3 * p.2.val) 15
      calc step * (5 * p.1.val + 3 * p.2.val)
          = step * (15 * ((5 * p.1.val + 3 * p.2.val) / 15) + (5 * p.1.val + 3 * p.2.val) % 15) := by rw [hdiv]
        _ = (15 * step) * ((5 * p.1.val + 3 * p.2.val) / 15) + step * ((5 * p.1.val + 3 * p.2.val) % 15) := by ring
        _ = M * ((5 * p.1.val + 3 * p.2.val) / 15) + step * ((5 * p.1.val + 3 * p.2.val) % 15) := by rw [hM15]
    conv_rhs => rw [hmod, ← add_assoc, add_comm r (M * _), add_assoc, pow_add, pow_mul, hζM1, one_pow, one_mul]
  rcases hXY with hX0 | hY0
  · left
    have hα0 : ∀ r ∈ Finset.range step, ∀ u : Fin 3, α r u = 0 := by
      have h1 : ∀ r ∈ Finset.range step, ∑ u : Fin 3, α r u = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun r hr =>
          Finset.sum_nonneg (fun u _ => hα_nn r (Finset.mem_range.mp hr) u))).mp hX0
      intro r hr u
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => hα_nn r (Finset.mem_range.mp hr) u')).mp (h1 r hr) u (Finset.mem_univ u)
    have h3pos : 0 < 3 ^ j := by positivity
    set ζ3 := Complex.exp (2 * Real.pi * Complex.I / ((3 ^ j : ℕ) : ℂ))
    have hζ3 : IsPrimitiveRoot ζ3 (3 ^ j) := Complex.isPrimitiveRoot_exp (3 ^ j) (Nat.ne_of_gt h3pos)
    have hζ3M : ζ3 ^ M = 1 := by
      change ζ3 ^ (3 ^ j * 5 ^ m) = 1
      rw [pow_mul, hζ3.pow_eq_one, one_pow]
    apply cyclotomic_dvd_of_aeval_primRoot h3pos hζ3
    rw [← haeval_eq ζ3 hζ3M, hPred_sum_uv ζ3 hζ3M]
    apply Finset.sum_eq_zero
    intro r hr
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro v _
    have hfact : ∑ u : Fin 3, (a r u v : ℂ) * ζ3 ^ (r + step * (5 * u.val + 3 * v.val)) =
        ((β r v : ℂ) * ζ3 ^ (r + step * (3 * v.val))) * ∑ u : Fin 3, (ζ3 ^ (step * 5)) ^ u.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro u _
      rw [hαβ r (Finset.mem_range.mp hr) u v, hα0 r hr u, zero_add]
      have hexp : r + step * (5 * u.val + 3 * v.val) = (r + step * (3 * v.val)) + (step * 5) * u.val := by ring
      rw [hexp, pow_add, pow_mul]
      ring
    rw [hfact]
    have hgeom : ∑ u : Fin 3, (ζ3 ^ (step * 5)) ^ u.val = 0 := by
      set ω := ζ3 ^ (step * 5)
      have hω3 : ω ^ 3 = 1 := by
        dsimp [ω]
        rw [← pow_mul]
        have hd : 3 ^ j ∣ step * 5 * 3 := by
          rcases hj with rfl | rfl <;> rcases hm with rfl | rfl <;> norm_num [step]
        obtain ⟨t, ht⟩ := hd
        rw [ht, pow_mul, hζ3.pow_eq_one, one_pow]
      have hωne : ω ≠ 1 := by
        intro h1
        have hd := hζ3.dvd_of_pow_eq_one (step * 5) h1
        rcases hj with rfl | rfl <;> rcases hm with rfl | rfl <;> norm_num [step] at hd
      have hmul : (ω - 1) * ∑ u : Fin 3, ω ^ u.val = 0 := by
        rw [Fin.sum_univ_three]
        calc (ω - 1) * (ω ^ 0 + ω ^ 1 + ω ^ 2) = ω ^ 3 - 1 := by ring
          _ = 0 := by rw [hω3, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hωne)
    rw [hgeom, mul_zero]
  · right
    have hβ0 : ∀ r ∈ Finset.range step, ∀ v : Fin 5, β r v = 0 := by
      have h1 : ∀ r ∈ Finset.range step, ∑ v : Fin 5, β r v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun r hr =>
          Finset.sum_nonneg (fun v _ => hβ_nn r (Finset.mem_range.mp hr) v))).mp hY0
      intro r hr v
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun v' _ => hβ_nn r (Finset.mem_range.mp hr) v')).mp (h1 r hr) v (Finset.mem_univ v)
    have h5pos : 0 < 5 ^ m := by positivity
    set ζ5 := Complex.exp (2 * Real.pi * Complex.I / ((5 ^ m : ℕ) : ℂ))
    have hζ5 : IsPrimitiveRoot ζ5 (5 ^ m) := Complex.isPrimitiveRoot_exp (5 ^ m) (Nat.ne_of_gt h5pos)
    have hζ5M : ζ5 ^ M = 1 := by
      change ζ5 ^ (3 ^ j * 5 ^ m) = 1
      rw [mul_comm, pow_mul, hζ5.pow_eq_one, one_pow]
    apply cyclotomic_dvd_of_aeval_primRoot h5pos hζ5
    rw [← haeval_eq ζ5 hζ5M, hPred_sum_uv ζ5 hζ5M]
    apply Finset.sum_eq_zero
    intro r hr
    apply Finset.sum_eq_zero
    intro u _
    have hfact : ∑ v : Fin 5, (a r u v : ℂ) * ζ5 ^ (r + step * (5 * u.val + 3 * v.val)) =
        ((α r u : ℂ) * ζ5 ^ (r + step * (5 * u.val))) * ∑ v : Fin 5, (ζ5 ^ (step * 3)) ^ v.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro v _
      rw [hαβ r (Finset.mem_range.mp hr) u v, hβ0 r hr v, add_zero]
      have hexp : r + step * (5 * u.val + 3 * v.val) = (r + step * (5 * u.val)) + (step * 3) * v.val := by ring
      rw [hexp, pow_add, pow_mul]
      ring
    rw [hfact]
    have hgeom : ∑ v : Fin 5, (ζ5 ^ (step * 3)) ^ v.val = 0 := by
      set ω := ζ5 ^ (step * 3)
      have hω5 : ω ^ 5 = 1 := by
        dsimp [ω]
        rw [← pow_mul]
        have hd : 5 ^ m ∣ step * 3 * 5 := by
          rcases hj with rfl | rfl <;> rcases hm with rfl | rfl <;> norm_num [step]
        obtain ⟨t, ht⟩ := hd
        rw [ht, pow_mul, hζ5.pow_eq_one, one_pow]
      have hωne : ω ≠ 1 := by
        intro h1
        have hd := hζ5.dvd_of_pow_eq_one (step * 3) h1
        rcases hj with rfl | rfl <;> rcases hm with rfl | rfl <;> norm_num [step] at hd
      have hmul : (ω - 1) * ∑ v : Fin 5, ω ^ v.val = 0 := by
        rw [Fin.sum_univ_five]
        calc (ω - 1) * (ω ^ 0 + ω ^ 1 + ω ^ 2 + ω ^ 3 + ω ^ 4) = ω ^ 5 - 1 := by ring
          _ = 0 := by rw [hω5, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hωne)
    rw [hgeom, mul_zero]

private lemma p_part_of_sum {p : ℕ} (hp : p.Prime) (J : Finset ℕ) (hJ : ∀ j ∈ J, j = 1 ∨ j = 2)
    (f1 f2 : J → Fin p) (hne : f1 ≠ f2) (q2 : ℕ) (hcop : Nat.Coprime p q2) :
    ∃ j0 ∈ J,
      (p ^ (2 - j0) : ℤ) ∣ (∑ j : J, (((f1 j).val : ℤ) - ((f2 j).val : ℤ)) * (q2 : ℤ) * (p : ℤ) ^ (2 - j.1)) ∧
      ¬ ((p ^ (2 - j0 + 1) : ℤ) ∣ (∑ j : J, (((f1 j).val : ℤ) - ((f2 j).val : ℤ)) * (q2 : ℤ) * (p : ℤ) ^ (2 - j.1))) := by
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
    obtain ⟨_, _, hne'⟩ := Finset.mem_filter.mp hj0S
    exact hne'
  have hj0_le : ∀ j (hj : j ∈ J), j0 < j → f1 ⟨j, hj⟩ = f2 ⟨j, hj⟩ := by
    intro j hj hlt
    by_contra hne'
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨hj, hj, hne'⟩
    exact not_lt_of_ge (Finset.le_max' S j hmem) hlt
  refine ⟨j0, hj0J, ?_, ?_⟩
  · refine Finset.dvd_sum ?_
    intro j _
    by_cases hlt : j0 < j.1
    · have heq := hj0_le j.1 j.2 hlt
      simp [heq]
    · have hle : 2 - j0 ≤ 2 - j.1 := by
        have := hJ j.1 j.2; have := hJ j0 hj0J; omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _
  · intro hdvd
    have hsplit : (∑ j : J, (((f1 j).val : ℤ) - ((f2 j).val : ℤ)) * (q2 : ℤ) * (p : ℤ) ^ (2 - j.1)) =
        (((f1 ⟨j0, hj0J⟩).val : ℤ) - ((f2 ⟨j0, hj0J⟩).val : ℤ)) * (q2 : ℤ) * (p : ℤ) ^ (2 - j0) +
        ∑ j ∈ Finset.univ.erase (⟨j0, hj0J⟩ : J),
          (((f1 j).val : ℤ) - ((f2 j).val : ℤ)) * (q2 : ℤ) * (p : ℤ) ^ (2 - j.1) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm
    have hrest : (p ^ (2 - j0 + 1) : ℤ) ∣
        ∑ j ∈ Finset.univ.erase (⟨j0, hj0J⟩ : J),
          (((f1 j).val : ℤ) - ((f2 j).val : ℤ)) * (q2 : ℤ) * (p : ℤ) ^ (2 - j.1) := by
      refine Finset.dvd_sum ?_
      intro j hj
      have hne_j : j.1 ≠ j0 := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
      by_cases hlt : j0 < j.1
      · have heq := hj0_le j.1 j.2 hlt
        simp [heq]
      · have hle : 2 - j0 + 1 ≤ 2 - j.1 := by
          have := hJ j.1 j.2; have := hJ j0 hj0J; omega
        exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _
    rw [hsplit] at hdvd
    have hterm : (p ^ (2 - j0 + 1) : ℤ) ∣
        (((f1 ⟨j0, hj0J⟩).val : ℤ) - ((f2 ⟨j0, hj0J⟩).val : ℤ)) * (q2 : ℤ) * (p : ℤ) ^ (2 - j0) :=
      (dvd_add_left hrest).mp hdvd
    rw [pow_succ'] at hterm
    have hpow_ne : ((p : ℤ) ^ (2 - j0)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hpdvd : (p : ℤ) ∣ (((f1 ⟨j0, hj0J⟩).val : ℤ) - ((f2 ⟨j0, hj0J⟩).val : ℤ)) * (q2 : ℤ) :=
      (mul_dvd_mul_iff_right hpow_ne).mp hterm
    have hcop_z : IsCoprime (p : ℤ) (q2 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hpdvd' : (p : ℤ) ∣ (((f1 ⟨j0, hj0J⟩).val : ℤ) - ((f2 ⟨j0, hj0J⟩).val : ℤ)) :=
      (hcop_z.dvd_of_dvd_mul_right hpdvd)
    have hlt1 : (f1 ⟨j0, hj0J⟩).val < p := (f1 _).isLt
    have hlt2 : (f2 ⟨j0, hj0J⟩).val < p := (f2 _).isLt
    obtain ⟨q, hq⟩ := hpdvd'
    have hq0 : q = 0 := by
      have : -((p : ℤ)) < (p : ℤ) * q ∧ (p : ℤ) * q < (p : ℤ) := by omega
      nlinarith
    rw [hq0, mul_zero] at hq
    apply hj0ne
    apply Fin.ext
    omega

private lemma solve_225
    (χ : AddChar (ZMod 225) ℂ)
    (hχ : ∀ z : ℤ, χ (z : ZMod 225) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (225 : ℂ)))
    (A : Finset (ZMod 225)) (ℬ : Finset (Finset (ZMod 225))) (hA5 : 5 ≤ A.card)
    (hℬ : ∀ B ∈ ℬ, 5 ≤ B.card ∧ ∀ z : ZMod 225, ∃! q : A × B, q.1.1 + q.2.1 = z) :
    ∃ Γ : Finset (ZMod 225), 0 ∈ Γ ∧ (∀ B ∈ ℬ, Γ.card = B.card) ∧
      (∀ B ∈ ℬ, ∀ g ∈ Γ, ∀ j ∈ Γ, g ≠ j → ∑ b ∈ B, χ ((g - j) * b) = 0) := by
  classical
  by_cases hℬempty : ℬ = ∅
  · refine ⟨{0}, by simp, ?_, ?_⟩
    · intro B hB; simp [hℬempty] at hB
    · intro B hB; simp [hℬempty] at hB
  obtain ⟨B0, hB0⟩ := Finset.nonempty_iff_ne_empty.mpr hℬempty
  let K2 : Finset ℕ := {1, 2}
  let I3 : Finset ℕ := K2.filter (fun j => Polynomial.cyclotomic (3 ^ j) ℤ ∣ maskPoly A)
  let J3 : Finset ℕ := K2 \ I3
  let I5 : Finset ℕ := K2.filter (fun m => Polynomial.cyclotomic (5 ^ m) ℤ ∣ maskPoly A)
  let J5 : Finset ℕ := K2 \ I5
  have hI3_pos : ∀ j ∈ I3, 1 ≤ j := by
    intro j hj; have := (Finset.mem_filter.mp hj).1; simp [K2] at this; omega
  have hJ3_mem : ∀ j ∈ J3, j = 1 ∨ j = 2 := by
    intro j hj; have := (Finset.mem_sdiff.mp hj).1; simpa [K2] using this
  have hI5_pos : ∀ m ∈ I5, 1 ≤ m := by
    intro m hm; have := (Finset.mem_filter.mp hm).1; simp [K2] at this; omega
  have hJ5_mem : ∀ m ∈ J5, m = 1 ∨ m = 2 := by
    intro m hm; have := (Finset.mem_sdiff.mp hm).1; simpa [K2] using this
  have hI3J3 : I3.card + J3.card = 2 := by
    have hsub : I3 ⊆ K2 := Finset.filter_subset _ _
    have hK2 : K2.card = 2 := by decide
    rw [← hK2, ← Finset.card_sdiff_add_card_eq_card hsub, add_comm]
  have hI5J5 : I5.card + J5.card = 2 := by
    have hsub : I5 ⊆ K2 := Finset.filter_subset _ _
    have hK2 : K2.card = 2 := by decide
    rw [← hK2, ← Finset.card_sdiff_add_card_eq_card hsub, add_comm]
  have hA3 : 3 ^ I3.card ∣ A.card :=
    prime_pow_pow_dvd_card (by decide : Nat.Prime 3) A I3 hI3_pos (fun j hj => (Finset.mem_filter.mp hj).2)
  have hA5d : 5 ^ I5.card ∣ A.card :=
    prime_pow_pow_dvd_card (by decide : Nat.Prime 5) A I5 hI5_pos (fun m hm => (Finset.mem_filter.mp hm).2)
  have hA_mul_dvd : 3 ^ I3.card * 5 ^ I5.card ∣ A.card :=
    ((by decide : Nat.Coprime 3 5).pow I3.card I5.card).mul_dvd_of_dvd_of_dvd hA3 hA5d
  have hB_info : ∀ B ∈ ℬ,
      (∀ j ∈ J3, Polynomial.cyclotomic (3 ^ j) ℤ ∣ maskPoly B) ∧
      (∀ m ∈ J5, Polynomial.cyclotomic (5 ^ m) ℤ ∣ maskPoly B) ∧
      A.card = 3 ^ I3.card * 5 ^ I5.card ∧
      B.card = 3 ^ J3.card * 5 ^ J5.card := by
    intro B hB
    have hAB := (hℬ B hB).2
    have hJ3_dvd : ∀ j ∈ J3, Polynomial.cyclotomic (3 ^ j) ℤ ∣ maskPoly B := by
      intro j hj
      have hjNotA : ¬ Polynomial.cyclotomic (3 ^ j) ℤ ∣ maskPoly A := by
        intro hd
        exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hd⟩)
      have h1lt : 1 < 3 ^ j := by rcases hJ3_mem j hj with rfl | rfl <;> decide
      have hdvd225 : 3 ^ j ∣ 225 := by rcases hJ3_mem j hj with rfl | rfl <;> decide
      exact (cyclotomic_dvd_or_dvd_of_tiling χ hχ hAB h1lt hdvd225).resolve_left hjNotA
    have hJ5_dvd : ∀ m ∈ J5, Polynomial.cyclotomic (5 ^ m) ℤ ∣ maskPoly B := by
      intro m hm
      have hmNotA : ¬ Polynomial.cyclotomic (5 ^ m) ℤ ∣ maskPoly A := by
        intro hd
        exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm).1, hd⟩)
      have h1lt : 1 < 5 ^ m := by rcases hJ5_mem m hm with rfl | rfl <;> decide
      have hdvd225 : 5 ^ m ∣ 225 := by rcases hJ5_mem m hm with rfl | rfl <;> decide
      exact (cyclotomic_dvd_or_dvd_of_tiling χ hχ hAB h1lt hdvd225).resolve_left hmNotA
    have hB3 : 3 ^ J3.card ∣ B.card :=
      prime_pow_pow_dvd_card (by decide : Nat.Prime 3) B J3 (fun j hj => by rcases hJ3_mem j hj with rfl | rfl <;> omega) hJ3_dvd
    have hB5 : 5 ^ J5.card ∣ B.card :=
      prime_pow_pow_dvd_card (by decide : Nat.Prime 5) B J5 (fun m hm => by rcases hJ5_mem m hm with rfl | rfl <;> omega) hJ5_dvd
    have hB_mul_dvd : 3 ^ J3.card * 5 ^ J5.card ∣ B.card :=
      ((by decide : Nat.Coprime 3 5).pow J3.card J5.card).mul_dvd_of_dvd_of_dvd hB3 hB5
    have hmul : A.card * B.card = 225 := tiling_card_mul hAB
    have hprod225 : (3 ^ I3.card * 5 ^ I5.card) * (3 ^ J3.card * 5 ^ J5.card) = 225 := by
      calc (3 ^ I3.card * 5 ^ I5.card) * (3 ^ J3.card * 5 ^ J5.card)
          = 3 ^ (I3.card + J3.card) * 5 ^ (I5.card + J5.card) := by rw [pow_add, pow_add]; ring
        _ = 3 ^ 2 * 5 ^ 2 := by rw [hI3J3, hI5J5]
        _ = 225 := by norm_num
    have hApos : 0 < A.card := by omega
    have hBpos : 0 < B.card := by have := (hℬ B hB).1; omega
    have hAle : 3 ^ I3.card * 5 ^ I5.card ≤ A.card := Nat.le_of_dvd hApos hA_mul_dvd
    have hBle : 3 ^ J3.card * 5 ^ J5.card ≤ B.card := Nat.le_of_dvd hBpos hB_mul_dvd
    have hAeq : A.card = 3 ^ I3.card * 5 ^ I5.card := by
      by_contra hne
      have hAlt : 3 ^ I3.card * 5 ^ I5.card < A.card := lt_of_le_of_ne hAle (Ne.symm hne)
      have hlt : (3 ^ I3.card * 5 ^ I5.card) * (3 ^ J3.card * 5 ^ J5.card) < A.card * B.card :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hAlt (by positivity)) (Nat.mul_le_mul_left _ hBle)
      omega
    have hBeq : B.card = 3 ^ J3.card * 5 ^ J5.card := by
      by_contra hne
      have hBlt : 3 ^ J3.card * 5 ^ J5.card < B.card := lt_of_le_of_ne hBle (Ne.symm hne)
      have hlt : (3 ^ I3.card * 5 ^ I5.card) * (3 ^ J3.card * 5 ^ J5.card) < A.card * B.card :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hAle) (Nat.mul_lt_mul_of_pos_left hBlt hApos)
      omega
    exact ⟨hJ3_dvd, hJ5_dvd, hAeq, hBeq⟩
  have hAcard_eq : A.card = 3 ^ I3.card * 5 ^ I5.card := (hB_info B0 hB0).2.2.1
  let φ : (J3 → Fin 3) × (J5 → Fin 5) → ZMod 225 := fun p =>
    (∑ j : J3, ((p.1 j).val : ZMod 225) * (25 : ZMod 225) * (3 ^ (2 - j.1) : ZMod 225)) +
    (∑ m : J5, ((p.2 m).val : ZMod 225) * (9 : ZMod 225) * (5 ^ (2 - m.1) : ZMod 225))
  have hdiff_gcd : ∀ p1 p2 : (J3 → Fin 3) × (J5 → Fin 5), p1 ≠ p2 →
      (∃ j0 ∈ J3, 225 / Nat.gcd (φ p1 - φ p2).val 225 = 3 ^ j0) ∨
      (∃ m0 ∈ J5, 225 / Nat.gcd (φ p1 - φ p2).val 225 = 5 ^ m0) ∨
      (∃ j0 ∈ J3, ∃ m0 ∈ J5, 225 / Nat.gcd (φ p1 - φ p2).val 225 = 3 ^ j0 * 5 ^ m0) := by
    intro p1 p2 hne
    set x := φ p1 - φ p2
    set D3 : ℤ := ∑ j : J3, (((p1.1 j).val : ℤ) - ((p2.1 j).val : ℤ)) * (25 : ℤ) * (3 : ℤ) ^ (2 - j.1)
    set D5 : ℤ := ∑ m : J5, (((p1.2 m).val : ℤ) - ((p2.2 m).val : ℤ)) * (9 : ℤ) * (5 : ℤ) ^ (2 - m.1)
    have hx_int : x = ((D3 + D5 : ℤ) : ZMod 225) := by
      simp only [x, φ, D3, D5, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_sub,
        Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Finset.sum_sub_distrib, sub_mul]
      ring
    have hD3_25 : (25 : ℤ) ∣ D3 := by
      refine Finset.dvd_sum ?_
      intro j _
      exact ⟨(((p1.1 j).val : ℤ) - ((p2.1 j).val : ℤ)) * (3 : ℤ) ^ (2 - j.1), by ring⟩
    have hD5_9 : (9 : ℤ) ∣ D5 := by
      refine Finset.dvd_sum ?_
      intro m _
      exact ⟨(((p1.2 m).val : ℤ) - ((p2.2 m).val : ℤ)) * (5 : ℤ) ^ (2 - m.1), by ring⟩
    have hx_sub : (225 : ℤ) ∣ (x.val : ℤ) - (D3 + D5) := by
      change ((225 : ℕ) : ℤ) ∣ (x.val : ℤ) - (D3 + D5)
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val, ← hx_int, sub_self]
    have hgcd_split : Nat.gcd x.val 225 = Nat.gcd x.val 9 * Nat.gcd x.val 25 := by
      set g := Nat.gcd x.val 225
      set a := Nat.gcd x.val 9
      set b := Nat.gcd x.val 25
      have hcop925 : Nat.Coprime 9 25 := by decide
      have hab : Nat.Coprime a b :=
        (hcop925.coprime_dvd_left (Nat.gcd_dvd_right x.val 9)).coprime_dvd_right (Nat.gcd_dvd_right x.val 25)
      apply Nat.dvd_antisymm
      · set g9 := Nat.gcd g 9
        have hg9_pos : 0 < g9 := Nat.gcd_pos_of_pos_right g (by omega)
        have hgdvd_x : g ∣ x.val := Nat.gcd_dvd_left x.val 225
        have hgdvd_225 : g ∣ 9 * 25 := Nat.gcd_dvd_right x.val 225
        have hq_cop : Nat.Coprime (g / g9) (9 / g9) := Nat.coprime_div_gcd_div_gcd hg9_pos
        have hq_dvd_prod : (g / g9) ∣ (9 / g9) * 25 := by
          obtain ⟨t, ht⟩ := hgdvd_225
          refine ⟨t, ?_⟩
          have h1 : g9 * (g / g9) = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left g 9)
          have h2 : g9 * (9 / g9) = 9 := Nat.mul_div_cancel' (Nat.gcd_dvd_right g 9)
          have h3 : g9 * ((9 / g9) * 25) = g9 * ((g / g9) * t) := by
            calc g9 * ((9 / g9) * 25) = (g9 * (9 / g9)) * 25 := by ring
              _ = 9 * 25 := by rw [h2]
              _ = g * t := ht
              _ = (g9 * (g / g9)) * t := by rw [h1]
              _ = g9 * ((g / g9) * t) := by ring
          exact Nat.eq_of_mul_eq_mul_left hg9_pos h3
        have hq_dvd_25 : g / g9 ∣ 25 := hq_cop.dvd_of_dvd_mul_left hq_dvd_prod
        have hq_dvd_x : g / g9 ∣ x.val := dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g 9)) hgdvd_x
        have hq_dvd_b : g / g9 ∣ b := Nat.dvd_gcd hq_dvd_x hq_dvd_25
        have hg9_dvd_a : g9 ∣ a := Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left g 9) hgdvd_x) (Nat.gcd_dvd_right g 9)
        rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left g 9)]
        exact mul_dvd_mul hg9_dvd_a hq_dvd_b
      · exact Nat.dvd_gcd (hab.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          (mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have h3_part : (p1.1 = p2.1 → Nat.gcd x.val 9 = 9) ∧
        (p1.1 ≠ p2.1 → ∃ j0 ∈ J3, Nat.gcd x.val 9 = 3 ^ (2 - j0)) := by
      constructor
      · intro heq
        have hD30 : D3 = 0 := by simp [D3, heq]
        have h9x : (9 : ℤ) ∣ (x.val : ℤ) := by
          have h1 : (9 : ℤ) ∣ (x.val : ℤ) - (D3 + D5) := dvd_trans (by decide : (9 : ℤ) ∣ 225) hx_sub
          have h2 : (9 : ℤ) ∣ D3 + D5 := by rw [hD30, zero_add]; exact hD5_9
          simpa using dvd_add h1 h2
        exact Nat.gcd_eq_right (Int.ofNat_dvd.mp h9x)
      · intro hne3
        obtain ⟨j0, hj0, hd1, hnd2⟩ := p_part_of_sum (by decide : Nat.Prime 3) J3 hJ3_mem p1.1 p2.1 hne3 25 (by decide)
        refine ⟨j0, hj0, ?_⟩
        have h3_dvd : (3 ^ (2 - j0) : ℕ) ∣ x.val := by
          have hpow9 : (3 ^ (2 - j0) : ℤ) ∣ 9 := by rcases hJ3_mem j0 hj0 with rfl | rfl <;> decide
          have h1 : (3 ^ (2 - j0) : ℤ) ∣ (x.val : ℤ) - (D3 + D5) := dvd_trans hpow9 (dvd_trans (by decide : (9 : ℤ) ∣ 225) hx_sub)
          have h2 : (3 ^ (2 - j0) : ℤ) ∣ D3 + D5 := dvd_add hd1 (dvd_trans hpow9 hD5_9)
          have h3 : ((3 ^ (2 - j0) : ℕ) : ℤ) ∣ (x.val : ℤ) := by simpa using dvd_add h1 h2
          exact Int.ofNat_dvd.mp h3
        have h3_ndvd : ¬ (3 ^ (2 - j0 + 1) : ℕ) ∣ x.val := by
          intro hdiv
          have hpow9 : (3 ^ (2 - j0 + 1) : ℤ) ∣ 9 := by rcases hJ3_mem j0 hj0 with rfl | rfl <;> decide
          have h1 : (3 ^ (2 - j0 + 1) : ℤ) ∣ (x.val : ℤ) - (D3 + D5) := dvd_trans hpow9 (dvd_trans (by decide : (9 : ℤ) ∣ 225) hx_sub)
          have h2 : (3 ^ (2 - j0 + 1) : ℤ) ∣ (x.val : ℤ) := by simpa using Int.ofNat_dvd.mpr hdiv
          have h3 : (3 ^ (2 - j0 + 1) : ℤ) ∣ D3 + D5 := by simpa using dvd_sub h2 h1
          have h4 : (3 ^ (2 - j0 + 1) : ℤ) ∣ D3 := by simpa using dvd_sub h3 (dvd_trans hpow9 hD5_9)
          exact hnd2 h4
        have hgdvd : Nat.gcd x.val 9 ∣ 3 ^ 2 := Nat.gcd_dvd_right x.val 9
        obtain ⟨e, he_le, he_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hgdvd
        have hge : 2 - j0 ≤ e := by
          have : 3 ^ (2 - j0) ∣ Nat.gcd x.val 9 := Nat.dvd_gcd h3_dvd (by rcases hJ3_mem j0 hj0 with rfl | rfl <;> decide)
          rw [he_eq] at this
          exact (Nat.pow_dvd_pow_iff_le_right (by omega)).mp this
        have hle : e ≤ 2 - j0 := by
          by_contra hgt
          have : 3 ^ (2 - j0 + 1) ∣ x.val :=
            dvd_trans (pow_dvd_pow 3 (by omega)) (he_eq ▸ Nat.gcd_dvd_left x.val 9)
          exact h3_ndvd this
        rw [he_eq, Nat.le_antisymm hle hge]
    have h5_part : (p1.2 = p2.2 → Nat.gcd x.val 25 = 25) ∧
        (p1.2 ≠ p2.2 → ∃ m0 ∈ J5, Nat.gcd x.val 25 = 5 ^ (2 - m0)) := by
      constructor
      · intro heq
        have hD50 : D5 = 0 := by simp [D5, heq]
        have h25x : (25 : ℤ) ∣ (x.val : ℤ) := by
          have h1 : (25 : ℤ) ∣ (x.val : ℤ) - (D3 + D5) := dvd_trans (by decide : (25 : ℤ) ∣ 225) hx_sub
          have h2 : (25 : ℤ) ∣ D3 + D5 := by rw [hD50, add_zero]; exact hD3_25
          simpa using dvd_add h1 h2
        exact Nat.gcd_eq_right (Int.ofNat_dvd.mp h25x)
      · intro hne5
        obtain ⟨m0, hm0, hd1, hnd2⟩ := p_part_of_sum (by decide : Nat.Prime 5) J5 hJ5_mem p1.2 p2.2 hne5 9 (by decide)
        refine ⟨m0, hm0, ?_⟩
        have h5_dvd : (5 ^ (2 - m0) : ℕ) ∣ x.val := by
          have hpow25 : (5 ^ (2 - m0) : ℤ) ∣ 25 := by rcases hJ5_mem m0 hm0 with rfl | rfl <;> decide
          have h1 : (5 ^ (2 - m0) : ℤ) ∣ (x.val : ℤ) - (D3 + D5) := dvd_trans hpow25 (dvd_trans (by decide : (25 : ℤ) ∣ 225) hx_sub)
          have h2 : (5 ^ (2 - m0) : ℤ) ∣ D3 + D5 := dvd_add (dvd_trans hpow25 hD3_25) hd1
          have h3 : ((5 ^ (2 - m0) : ℕ) : ℤ) ∣ (x.val : ℤ) := by simpa using dvd_add h1 h2
          exact Int.ofNat_dvd.mp h3
        have h5_ndvd : ¬ (5 ^ (2 - m0 + 1) : ℕ) ∣ x.val := by
          intro hdiv
          have hpow25 : (5 ^ (2 - m0 + 1) : ℤ) ∣ 25 := by rcases hJ5_mem m0 hm0 with rfl | rfl <;> decide
          have h1 : (5 ^ (2 - m0 + 1) : ℤ) ∣ (x.val : ℤ) - (D3 + D5) := dvd_trans hpow25 (dvd_trans (by decide : (25 : ℤ) ∣ 225) hx_sub)
          have h2 : (5 ^ (2 - m0 + 1) : ℤ) ∣ (x.val : ℤ) := by simpa using Int.ofNat_dvd.mpr hdiv
          have h3 : (5 ^ (2 - m0 + 1) : ℤ) ∣ D3 + D5 := by simpa using dvd_sub h2 h1
          have h4 : (5 ^ (2 - m0 + 1) : ℤ) ∣ D5 := by simpa using dvd_sub h3 (dvd_trans hpow25 hD3_25)
          exact hnd2 h4
        have hgdvd : Nat.gcd x.val 25 ∣ 5 ^ 2 := Nat.gcd_dvd_right x.val 25
        obtain ⟨e, he_le, he_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hgdvd
        have hge : 2 - m0 ≤ e := by
          have : 5 ^ (2 - m0) ∣ Nat.gcd x.val 25 := Nat.dvd_gcd h5_dvd (by rcases hJ5_mem m0 hm0 with rfl | rfl <;> decide)
          rw [he_eq] at this
          exact (Nat.pow_dvd_pow_iff_le_right (by omega)).mp this
        have hle : e ≤ 2 - m0 := by
          by_contra hgt
          have : 5 ^ (2 - m0 + 1) ∣ x.val :=
            dvd_trans (pow_dvd_pow 5 (by omega)) (he_eq ▸ Nat.gcd_dvd_left x.val 25)
          exact h5_ndvd this
        rw [he_eq, Nat.le_antisymm hle hge]
    by_cases h1 : p1.1 = p2.1
    · have h2 : p1.2 ≠ p2.2 := fun h => hne (Prod.ext h1 h)
      obtain ⟨m0, hm0, hg5⟩ := h5_part.2 h2
      have hg3 := h3_part.1 h1
      right; left
      refine ⟨m0, hm0, ?_⟩
      rw [hgcd_split, hg3, hg5]
      rcases hJ5_mem m0 hm0 with rfl | rfl <;> decide
    · by_cases h2 : p1.2 = p2.2
      · obtain ⟨j0, hj0, hg3⟩ := h3_part.2 h1
        have hg5 := h5_part.1 h2
        left
        refine ⟨j0, hj0, ?_⟩
        rw [hgcd_split, hg3, hg5]
        rcases hJ3_mem j0 hj0 with rfl | rfl <;> decide
      · obtain ⟨j0, hj0, hg3⟩ := h3_part.2 h1
        obtain ⟨m0, hm0, hg5⟩ := h5_part.2 h2
        right; right
        refine ⟨j0, hj0, m0, hm0, ?_⟩
        rw [hgcd_split, hg3, hg5]
        rcases hJ3_mem j0 hj0 with rfl | rfl <;> rcases hJ5_mem m0 hm0 with rfl | rfl <;> decide
  have hφ_inj : Function.Injective φ := by
    intro p1 p2 h
    by_contra hne
    have hzero : φ p1 - φ p2 = 0 := sub_eq_zero.mpr h
    rcases hdiff_gcd p1 p2 hne with ⟨j0, hj0, hdiv⟩ | ⟨m0, hm0, hdiv⟩ | ⟨j0, hj0, m0, hm0, hdiv⟩
    · rw [hzero, ZMod.val_zero, Nat.gcd_zero_left] at hdiv
      rcases hJ3_mem j0 hj0 with rfl | rfl <;> norm_num at hdiv
    · rw [hzero, ZMod.val_zero, Nat.gcd_zero_left] at hdiv
      rcases hJ5_mem m0 hm0 with rfl | rfl <;> norm_num at hdiv
    · rw [hzero, ZMod.val_zero, Nat.gcd_zero_left] at hdiv
      rcases hJ3_mem j0 hj0 with rfl | rfl <;> rcases hJ5_mem m0 hm0 with rfl | rfl <;> norm_num at hdiv
  let Γ : Finset (ZMod 225) := Finset.univ.image φ
  refine ⟨Γ, ?_, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨(fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩), Finset.mem_univ _, ?_⟩
    simp [φ]
  · intro B hB
    rw [(hB_info B hB).2.2.2]
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_coe]
  · intro B hB g hg g' hg' hne
    obtain ⟨p1, _, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨p2, _, rfl⟩ := Finset.mem_image.mp hg'
    have hpne : p1 ≠ p2 := fun h => hne (congrArg φ h)
    apply sum_chi_eq_zero_of_cyclotomic_dvd χ hχ (sub_ne_zero.mpr hne)
    rcases hdiff_gcd p1 p2 hpne with ⟨j0, hj0, hdiv⟩ | ⟨m0, hm0, hdiv⟩ | ⟨j0, hj0, m0, hm0, hdiv⟩
    · rw [hdiv]; exact (hB_info B hB).1 j0 hj0
    · rw [hdiv]; exact (hB_info B hB).2.1 m0 hm0
    · rw [hdiv]
      have hJ3pos : 1 ≤ J3.card := Finset.card_pos.mpr ⟨j0, hj0⟩
      have hJ5pos : 1 ≤ J5.card := Finset.card_pos.mpr ⟨m0, hm0⟩
      have hI3le : I3.card ≤ 1 := by omega
      have hI5le : I5.card ≤ 1 := by omega
      have hA5or15 : A.card = 5 ∨ A.card = 15 := by
        rcases (show I3.card = 0 ∨ I3.card = 1 by omega) with hI3 | hI3 <;>
        rcases (show I5.card = 0 ∨ I5.card = 1 by omega) with hI5 | hI5 <;>
        · rw [hI3, hI5] at hAcard_eq
          norm_num at hAcard_eq
          omega
      have hNotA : ¬ Polynomial.cyclotomic (3 ^ j0 * 5 ^ m0) ℤ ∣ maskPoly A := by
        intro hdA
        rcases t2_225 hA5or15 (hJ3_mem j0 hj0) (hJ5_mem m0 hm0) hdA with h3A | h5A
        · exact (Finset.mem_sdiff.mp hj0).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj0).1, h3A⟩)
        · exact (Finset.mem_sdiff.mp hm0).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm0).1, h5A⟩)
      have h1lt : 1 < 3 ^ j0 * 5 ^ m0 := by
        rcases hJ3_mem j0 hj0 with rfl | rfl <;> rcases hJ5_mem m0 hm0 with rfl | rfl <;> decide
      have hdvd225 : 3 ^ j0 * 5 ^ m0 ∣ 225 := by
        rcases hJ3_mem j0 hj0 with rfl | rfl <;> rcases hJ5_mem m0 hm0 with rfl | rfl <;> decide
      exact (cyclotomic_dvd_or_dvd_of_tiling χ hχ (hℬ B hB).2 h1lt hdvd225).resolve_left hNotA

private lemma prime_pow_or_225 {L : ℕ} (hL150 : 150 < L) (hL300 : L ≤ 300)
    (hodd : L % 2 = 1) (hpow : ∀ p : ℕ, p.Prime → p ∣ L → p * p ∣ L) :
    (∃ p k : ℕ, p.Prime ∧ L = p ^ k) ∨ L = 225 := by
  set p := L.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  by_cases huniq : ∀ q : ℕ, q.Prime → q ∣ L → q = p
  · left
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
  · right
    push Not at huniq
    obtain ⟨q, hq, hqL, hne⟩ := huniq
    have hpL : p ∣ L := Nat.minFac_dvd L
    have hp2 : p * p ∣ L := hpow p hp hpL
    have hq2 : q * q ∣ L := hpow q hq hqL
    have hcpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hne)
    have hcop : Nat.Coprime (p * p) (q * q) := (hcpq.mul_left hcpq).mul_right (hcpq.mul_left hcpq)
    have hmul : (p * p) * (q * q) ∣ L := hcop.mul_dvd_of_dvd_of_dvd hp2 hq2
    have hle : (p * p) * (q * q) ≤ L := Nat.le_of_dvd (by omega) hmul
    have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqL
    have hp_lt_q : p < q := lt_of_le_of_ne hp_le_q (Ne.symm hne)
    have hp_ne2 : p ≠ 2 := by intro h2; rw [h2] at hpL; omega
    have hq_ne2 : q ≠ 2 := by intro h2; rw [h2] at hqL; omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hp_eq3 : p = 3 := by
      by_contra hpne3
      have hp5 : 5 ≤ p := by
        have : p ≠ 4 := by intro h4; rw [h4] at hp; norm_num at hp
        omega
      have hq7 : 7 ≤ q := by
        have : q ≠ 6 := by intro h6; rw [h6] at hq; norm_num at hq
        omega
      have h1 : 25 ≤ p * p := by nlinarith
      have h2 : 49 ≤ q * q := by nlinarith
      have h3 : 25 * 49 ≤ (p * p) * (q * q) := Nat.mul_le_mul h1 h2
      omega
    have hq_eq5 : q = 5 := by
      by_contra hqne5
      have hq5 : 5 ≤ q := by
        have : q ≠ 4 := by intro h4; rw [h4] at hq; norm_num at hq
        omega
      have hq7 : 7 ≤ q := by
        have : q ≠ 6 := by intro h6; rw [h6] at hq; norm_num at hq
        omega
      rw [hp_eq3] at hle
      nlinarith
    rw [hp_eq3, hq_eq5] at hmul
    norm_num at hmul
    obtain ⟨k, hk⟩ := hmul
    omega

end OMA.FugledeDim1H2

theorem OMA.solution :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro L hL150 hL300 _ hodd hpow χ hχ A ℬ hA5 hℬ
  rcases OMA.FugledeDim1H2.prime_pow_or_225 hL150 hL300 hodd hpow with ⟨p, k, hp, hLpk⟩ | rfl
  · exact OMA.FugledeDim1H2.solve_prime_pow hp hLpk χ hχ A ℬ (fun B hB => (hℬ B hB).2)
  · exact OMA.FugledeDim1H2.solve_225 χ hχ A ℬ hA5 hℬ
