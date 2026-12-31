import OMAReductions.R_arxiv_1804_09847_R1_H2_R1

/-!
# Proof of `arxiv-1804.09847.R1.H2.R1.H3`: Quadratic reciprocity in `𝔽_q[T]` for `q ≡ 1 (mod 4)`

Credit: @Matrikzin.

For a finite field `K` with `q = Fintype.card K ≡ 1 (mod 4)`, we prove that for all monic
`A, B : K[X]`, `chi A B = qchar K (B.resultant A)` where `qchar K c` is the quadratic character
of `K` (`0`, `1`, or `-1`).  For a monic irreducible `P` of degree `d`, working in the finite
field `L = AdjoinRoot P` of size `q ^ d`, the Frobenius conjugates of `α = AdjoinRoot.root P`
are the `d` distinct roots of `P`, so `Polynomial.resultant_eq_prod_eval` gives
`algebraMap K L (P.resultant A) = (AdjoinRoot.mk P A) ^ (∑ i < d, q ^ i)`.  Raising to the
`(q - 1) / 2` power and applying Euler's criterion (`FiniteField.isSquare_iff`) on `K` and `L`
yields `residueSymbol A P = qchar K (P.resultant A)`.  Multiplicativity of `Polynomial.resultant`
in the first argument then gives `chi A B = qchar K (B.resultant A)`, and `Polynomial.resultant_comm`
with `qchar K (-1) = 1` (since `q ≡ 1 (mod 4)`) concludes `chi A B = chi B A`.
-/

namespace OMA.P_arxiv_1804_09847_R1_H2_R1_H3

open Polynomial OMA.S_arxiv_1804_09847
open scoped Classical

/-- Quadratic character on a field `K`. -/
noncomputable def qchar (K : Type) [Field K] (c : K) : ℤ :=
  if c = 0 then 0 else if IsSquare c then 1 else -1

private lemma ringChar_ne_two_of_card_mod_two {F : Type*} [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) : ringChar F ≠ 2 := by
  intro h2
  have hdiv : ringChar F ∣ Fintype.card F := by
    haveI : CharP F 2 := h2 ▸ ringChar.charP F
    rcases FiniteField.card F 2 with ⟨n, hn⟩
    rw [h2, hn.2]
    exact dvd_pow_self 2 n.ne_zero
  rw [h2] at hdiv
  omega

private lemma pow_card_div_two_eq_one_or_neg_one {F : Type*} [Field F] [Fintype F]
    (h2 : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) :
    a ^ (Fintype.card F / 2) = 1 ∨ a ^ (Fintype.card F / 2) = -1 := by
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two h2
  have hmul : 2 * (Fintype.card F / 2) = Fintype.card F - 1 := by omega
  have hsq : (a ^ (Fintype.card F / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hmul]
    exact FiniteField.pow_card_sub_one_eq_one a ha
  exact sq_eq_one_iff.mp hsq

private lemma qchar_mul {K : Type} [Field K] [Fintype K]
    (h2 : ringChar K ≠ 2) (a b : K) : qchar K (a * b) = qchar K a * qchar K b := by
  by_cases ha : a = 0
  · simp [qchar, ha]
  by_cases hb : b = 0
  · simp [qchar, hb]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hne : (-1 : K) ≠ 1 := by
    intro h
    have h20 : (2 : K) = 0 := by
      rw [← one_add_one_eq_two]
      calc (1 : K) + 1 = 1 + (-1) := by rw [h]
        _ = 0 := add_neg_cancel 1
    have hdiv : ringChar K ∣ 2 :=
      (CharP.cast_eq_zero_iff K (ringChar K) 2).mp (by simpa using h20)
    have hp : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
    exact h2 (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left hp.ne_one)
  unfold qchar
  simp only [ha, hb, hab, ite_false]
  rw [FiniteField.isSquare_iff h2 ha, FiniteField.isSquare_iff h2 hb,
      FiniteField.isSquare_iff h2 hab, mul_pow]
  rcases pow_card_div_two_eq_one_or_neg_one h2 ha with ha' | ha' <;>
  rcases pow_card_div_two_eq_one_or_neg_one h2 hb with hb' | hb' <;>
  simp [ha', hb', hne]

private lemma qchar_one (K : Type) [Field K] : qchar K 1 = 1 := by
  simp [qchar, IsSquare.one]

private lemma qchar_neg_one {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) : qchar K (-1) = 1 := by
  have h2 : ringChar K ≠ 2 := ringChar_ne_two_of_card_mod_two (by omega)
  have hne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  unfold qchar
  simp only [hne, ite_false]
  rw [FiniteField.isSquare_iff h2 hne]
  have heven : Even (Fintype.card K / 2) := by
    refine ⟨Fintype.card K / 4, ?_⟩
    omega
  rw [heven.neg_one_pow]
  simp

private lemma qchar_pow {K : Type} [Field K] [Fintype K]
    (h2 : ringChar K ≠ 2) (a : K) (n : ℕ) : qchar K (a ^ n) = (qchar K a) ^ n := by
  induction n with
  | zero => simp [qchar_one]
  | succ k ih => rw [pow_succ, pow_succ, qchar_mul h2, ih]

private lemma qchar_multiset_prod {K : Type} [Field K] [Fintype K]
    (h2 : ringChar K ≠ 2) (s : Multiset K) :
    qchar K s.prod = (s.map (qchar K)).prod := by
  induction s using Multiset.induction with
  | empty => simp [qchar_one]
  | cons a t ih => simp [qchar_mul h2, ih]

private lemma monic_multiset_prod {K : Type} [Field K] (s : Multiset K[X])
    (hs : ∀ P ∈ s, P.Monic) : s.prod.Monic := by
  induction s using Multiset.induction with
  | empty => exact monic_one
  | cons Q r ihr =>
    rw [Multiset.prod_cons]
    exact (hs Q (Multiset.mem_cons_self Q r)).mul
      (ihr (fun R hR => hs R (Multiset.mem_cons_of_mem hR)))

private lemma resultant_multiset_prod_left {K : Type} [Field K]
    (s : Multiset K[X]) (A : K[X]) (hs : ∀ P ∈ s, P.Monic) :
    s.prod.resultant A = (s.map (fun P => P.resultant A)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons P t ih =>
    have hP : P.Monic := hs P (Multiset.mem_cons_self P t)
    have ht : ∀ Q ∈ t, Q.Monic := fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ)
    have ht_monic : t.prod.Monic := monic_multiset_prod t ht
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    have hdeg : (P * t.prod).natDegree = P.natDegree + t.prod.natDegree :=
      hP.natDegree_mul ht_monic
    have hres := Polynomial.resultant_mul_left P t.prod A A.natDegree le_rfl
    rw [← hdeg] at hres
    rw [hres, ih ht]

private lemma pow_mod_two_of_mod_two (q d : ℕ) (hq : q % 2 = 1) : q ^ d % 2 = 1 := by
  induction d with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hq]

private lemma sum_geom_mul_div_two (q d : ℕ) (hq : q % 2 = 1) :
    (∑ i ∈ Finset.range d, q ^ i) * (q / 2) = q ^ d / 2 := by
  have h1 : 1 ≤ q := by omega
  have hgeom : (∑ i ∈ Finset.range d, q ^ i) * (q - 1) = q ^ d - 1 := by
    have := geom_sum_mul_add (q - 1) d
    rw [Nat.sub_add_cancel h1] at this
    omega
  have hq2 : q - 1 = 2 * (q / 2) := by omega
  have hqodd : q ^ d % 2 = 1 := pow_mod_two_of_mod_two q d hq
  rw [hq2, mul_left_comm] at hgeom
  omega

private lemma monic_normalize_eq_self {K : Type} [Field K] {f : K[X]} (hf : f.Monic) :
    normalize f = f := hf.normalize_eq_self

private lemma residueSymbol_eq_qchar_resultant {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) (A P : K[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    residueSymbol A P = qchar K (P.resultant A) := by
  have h2K : ringChar K ≠ 2 := ringChar_ne_two_of_card_mod_two (by omega)
  letI : Fact (Irreducible P) := ⟨hPi⟩
  let L := AdjoinRoot P
  let pb : PowerBasis K L := AdjoinRoot.powerBasis hPm.ne_zero
  haveI : Module.Finite K L := pb.finite
  haveI : Finite L := Module.finite_of_finite K
  letI : Fintype L := Fintype.ofFinite L
  have hdim : Module.finrank K L = P.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  have hcardL : Fintype.card L = Fintype.card K ^ P.natDegree := by
    rw [Module.card_eq_pow_finrank (K := K) (V := L), hdim]
  have hcardL_odd : Fintype.card L % 2 = 1 := by
    rw [hcardL]
    exact pow_mod_two_of_mod_two (Fintype.card K) P.natDegree (by omega)
  have h2L : ringChar L ≠ 2 := ringChar_ne_two_of_card_mod_two hcardL_odd
  let α : L := AdjoinRoot.root P
  let x : L := AdjoinRoot.mk P A
  let q : ℕ := Fintype.card K
  let d : ℕ := P.natDegree
  -- Frobenius automorphisms give d distinct roots of P in L
  let frob : L ≃ₐ[K] L := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  let rt : Fin d → L := fun i => (frob ^ i.1) α
  have hrt_eval : ∀ i : Fin d, (P.map (algebraMap K L)).eval (rt i) = 0 := by
    intro i
    rw [Polynomial.eval_map_algebraMap]
    change aeval ((frob ^ i.1) α) P = 0
    rw [aeval_algHom_apply]
    have hα : aeval α P = 0 := by
      dsimp only [α]
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp [hα]
  have hrt_inj : Function.Injective rt := by
    intro i j hij
    have hbij := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L
    have heq_alg : (frob ^ i.1) = (frob ^ j.1) := by
      ext y
      have hcomp : ((frob ^ i.1).toAlgHom : L →ₐ[K] L) = (frob ^ j.1).toAlgHom := by
        apply AdjoinRoot.algHom_ext
        exact hij
      exact AlgHom.congr_fun hcomp y
    have hinj : (⟨i.1, by omega⟩ : Fin (Module.finrank K L)) = ⟨j.1, by omega⟩ :=
      hbij.1 heq_alg
    exact Fin.ext (by simpa using congrArg Fin.val hinj)
  let S : Finset L := Finset.univ.image rt
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injective _ hrt_inj, Finset.card_univ, Fintype.card_fin]
  have hPmap_ne : P.map (algebraMap K L) ≠ 0 := (hPm.map (algebraMap K L)).ne_zero
  have hS_sub : S.val ≤ (P.map (algebraMap K L)).roots := by
    rw [Multiset.le_iff_count]
    intro r
    by_cases hr : r ∈ S
    · have hcntS : S.val.count r = 1 := Multiset.count_eq_one_of_mem S.nodup hr
      rw [hcntS]
      rcases Finset.mem_image.mp hr with ⟨i, -, rfl⟩
      have hmem : rt i ∈ (P.map (algebraMap K L)).roots :=
        (mem_roots hPmap_ne).mpr (by simpa [IsRoot.def] using hrt_eval i)
      exact Multiset.count_pos.mpr hmem
    · have hcntS : S.val.count r = 0 := Multiset.count_eq_zero.mpr hr
      rw [hcntS]
      exact Nat.zero_le _
  have hroots_card_le : (P.map (algebraMap K L)).roots.card ≤ d := by
    calc (P.map (algebraMap K L)).roots.card
        ≤ (P.map (algebraMap K L)).natDegree := Polynomial.card_roots' _
      _ = d := Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective P
  have hroots_eq : (P.map (algebraMap K L)).roots = S.val := by
    apply (Multiset.eq_of_le_of_card_le hS_sub _).symm
    simpa [hScard] using hroots_card_le
  have hsplits : (P.map (algebraMap K L)).Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots_eq, Finset.card_val, hScard,
        Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective P]
  -- Evaluate resultant via roots of P
  have hres_eq : algebraMap K L (P.resultant A) = x ^ ∑ i ∈ Finset.range d, q ^ i := by
    have hmap := Polynomial.resultant_map_map P A P.natDegree A.natDegree (algebraMap K L)
    have hdegP : (P.map (algebraMap K L)).natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective P
    have hdegA : (A.map (algebraMap K L)).natDegree = A.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective A
    rw [← hmap, ← hdegP, ← hdegA]
    rw [Polynomial.resultant_eq_prod_eval _ _ _ le_rfl hsplits]
    rw [(hPm.map (algebraMap K L)).leadingCoeff, one_pow, one_mul, hroots_eq]
    change (∏ r ∈ S, (A.map (algebraMap K L)).eval r) = _
    rw [Finset.prod_image (fun a _ b _ h => hrt_inj h)]
    have hterm : ∀ i : Fin d, (A.map (algebraMap K L)).eval (rt i) = x ^ (q ^ i.1) := by
      intro i
      rw [Polynomial.eval_map_algebraMap]
      change aeval ((frob ^ i.1) α) A = x ^ (q ^ i.1)
      rw [aeval_algHom_apply]
      have hx : aeval α A = x := AdjoinRoot.aeval_eq A
      rw [hx]
      have hpow := congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate K L i.1) x
      simpa [frob, AlgEquiv.coe_pow] using hpow
    simp_rw [hterm]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => q ^ i) d]
  -- Now compare residueSymbol A P and qchar K (P.resultant A)
  have hzero_iff : P ∣ A ↔ P.resultant A = 0 := by
    have h1 : P ∣ A ↔ x = 0 := (AdjoinRoot.mk_eq_zero).symm
    have h2 : P.resultant A = 0 ↔ algebraMap K L (P.resultant A) = 0 :=
      (map_eq_zero_iff (algebraMap K L) (algebraMap K L).injective).symm
    rw [h1, h2, hres_eq]
    have hsum_ne : (∑ i ∈ Finset.range d, q ^ i) ≠ 0 := by
      have hdpos : 0 < d := hPi.natDegree_pos
      have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr hdpos
      have hge : 1 ≤ ∑ i ∈ Finset.range d, q ^ i := by
        calc 1 = q ^ 0 := by simp
          _ ≤ ∑ i ∈ Finset.range d, q ^ i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
      omega
    exact (pow_eq_zero_iff hsum_ne).symm
  unfold residueSymbol qchar
  by_cases hdvd : P ∣ A
  · rw [if_pos hdvd, if_pos (hzero_iff.mp hdvd)]
  · have hres_ne : P.resultant A ≠ 0 := fun h => hdvd (hzero_iff.mpr h)
    have hx_ne : x ≠ 0 := fun h => hdvd (AdjoinRoot.mk_eq_zero.mp h)
    rw [if_neg hdvd, if_neg hres_ne]
    have hsq_iff : (∃ g : K[X], P ∣ g ^ 2 - A) ↔ IsSquare (P.resultant A) := by
      have hsqL : (∃ g : K[X], P ∣ g ^ 2 - A) ↔ IsSquare x := by
        constructor
        · rintro ⟨g, hg⟩
          refine ⟨AdjoinRoot.mk P g, ?_⟩
          have h0 : AdjoinRoot.mk P (g ^ 2 - A) = 0 := AdjoinRoot.mk_eq_zero.mpr hg
          rw [map_sub, map_pow, sub_eq_zero] at h0
          dsimp only [x]
          rw [← h0, pow_two]
        · rintro ⟨y, hy⟩
          obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
          refine ⟨g, AdjoinRoot.mk_eq_zero.mp ?_⟩
          rw [map_sub, map_pow, pow_two]
          exact sub_eq_zero.mpr hy.symm
      rw [hsqL, FiniteField.isSquare_iff h2L hx_ne, FiniteField.isSquare_iff h2K hres_ne]
      have hpow_eq : algebraMap K L ((P.resultant A) ^ (q / 2)) = x ^ (Fintype.card L / 2) := by
        rw [map_pow, hres_eq, ← pow_mul, sum_geom_mul_div_two q d (by omega), hcardL]
      constructor
      · intro hL
        apply (algebraMap K L).injective
        rw [hpow_eq, map_one]
        exact hL
      · intro hK
        rw [← hpow_eq, hK, map_one]
    by_cases hs : ∃ g : K[X], P ∣ g ^ 2 - A
    · rw [if_pos hs, if_pos (hsq_iff.mp hs)]
    · rw [if_neg hs, if_neg (fun h => hs (hsq_iff.mpr h))]

private lemma chi_eq_qchar_resultant {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) (A B : K[X]) (hBm : B.Monic) :
    chi A B = qchar K (B.resultant A) := by
  have h2K : ringChar K ≠ 2 := ringChar_ne_two_of_card_mod_two (by omega)
  let s := UniqueFactorizationMonoid.normalizedFactors B
  have hBne : B ≠ 0 := hBm.ne_zero
  have hs_irr : ∀ P ∈ s, Irreducible P :=
    fun P hP => UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
  have hs_monic : ∀ P ∈ s, P.Monic := by
    intro P hP
    have hnorm : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hP
    have hPne : P ≠ 0 := (hs_irr P hP).ne_zero
    have hmon : (normalize P).Monic := Polynomial.monic_normalize hPne
    rwa [hnorm] at hmon
  have hs_prod : s.prod = B := by
    have hassoc : Associated s.prod B := UniqueFactorizationMonoid.prod_normalizedFactors hBne
    have hnormB : normalize B = B := monic_normalize_eq_self hBm
    have hnormS : normalize s.prod = s.prod := monic_normalize_eq_self (monic_multiset_prod s hs_monic)
    rw [← hnormS, ← hnormB]
    exact normalize_eq_normalize_iff.mpr ⟨hassoc.dvd, hassoc.symm.dvd⟩
  unfold chi
  calc (s.map (residueSymbol A)).prod
      = (s.map (fun P => qchar K (P.resultant A))).prod := by
          congr 1
          refine Multiset.map_congr rfl fun P hP => ?_
          exact residueSymbol_eq_qchar_resultant hq A P (hs_monic P hP) (hs_irr P hP)
    _ = ((s.map (fun P => P.resultant A)).map (qchar K)).prod := by
          rw [Multiset.map_map]; rfl
    _ = qchar K (s.map (fun P => P.resultant A)).prod := (qchar_multiset_prod h2K _).symm
    _ = qchar K (s.prod.resultant A) := by rw [resultant_multiset_prod_left s A hs_monic]
    _ = qchar K (B.resultant A) := by rw [hs_prod]

end OMA.P_arxiv_1804_09847_R1_H2_R1_H3

theorem OMA.solution : OMA.R_arxiv_1804_09847_R1_H2_R1.H3 := by
  intro K _ _ hq A B hAm hBm
  have h2K : ringChar K ≠ 2 :=
    OMA.P_arxiv_1804_09847_R1_H2_R1_H3.ringChar_ne_two_of_card_mod_two (by omega)
  rw [OMA.P_arxiv_1804_09847_R1_H2_R1_H3.chi_eq_qchar_resultant hq A B hBm,
      OMA.P_arxiv_1804_09847_R1_H2_R1_H3.chi_eq_qchar_resultant hq B A hAm,
      Polynomial.resultant_comm B A B.natDegree A.natDegree,
      OMA.P_arxiv_1804_09847_R1_H2_R1_H3.qchar_mul h2K,
      OMA.P_arxiv_1804_09847_R1_H2_R1_H3.qchar_pow h2K,
      OMA.P_arxiv_1804_09847_R1_H2_R1_H3.qchar_neg_one hq, one_pow, one_mul]
