import OMAReductions.R_arxiv_1804_09847_R1_H2_R1
import Mathlib

-- Reference: google-deepmind/formal-papers-2018 (arxiv/1804.09847, OmegaPrimes & OmegaResults)
-- Credit: @Oceanswave

namespace LumleyOmegaH2

open OMA.S_arxiv_1804_09847 Polynomial Filter
open scoped BigOperators Topology Classical

section BasicCard

variable {K : Type} [Field K] [Fintype K]

private lemma two_le_card (K : Type) [Field K] [Fintype K] : 2 ≤ Fintype.card K :=
  Fintype.one_lt_card

private lemma two_le_card_real (K : Type) [Field K] [Fintype K] :
    (2 : ℝ) ≤ (Fintype.card K : ℝ) :=
  Nat.ofNat_le_cast.mpr (two_le_card K)

private lemma five_le_card (hq : Fintype.card K % 4 = 1) : 5 ≤ Fintype.card K := by
  have h2 := two_le_card K
  omega

omit [Field K] in
private lemma odd_card (hq : Fintype.card K % 4 = 1) : Odd (Fintype.card K) := by
  refine ⟨Fintype.card K / 2, ?_⟩
  omega

private lemma ringChar_ne_two_of_odd {E : Type*} [Field E] [Fintype E]
    (hodd : Odd (Fintype.card E)) : ringChar E ≠ 2 := by
  intro h2
  have hchar : CharP E 2 := h2 ▸ ringChar.charP E
  have h12 : (2 : E) = 0 := by simpa using CharP.cast_eq_zero E 2
  have hord : addOrderOf (1 : E) = 2 := by
    rw [addOrderOf_eq_iff (by norm_num)]
    refine ⟨by simpa [two_nsmul] using h12, fun m hm0 hm2 => ?_⟩
    interval_cases m
    simp
  have hdvd : 2 ∣ Fintype.card E := hord ▸ addOrderOf_dvd_card (x := (1 : E))
  obtain ⟨k, hk⟩ := hodd
  omega

private lemma two_ne_zero_of_mod_four (hq : Fintype.card K % 4 = 1) : (2 : K) ≠ 0 := by
  have hne := ringChar_ne_two_of_odd (E := K) (odd_card hq)
  intro h2
  have hchar : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
  exact hne (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by simpa using h2))

private lemma log_card_gt_one (hq : Fintype.card K % 4 = 1) :
    1 < Real.log (Fintype.card K : ℝ) := by
  have hq5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := Nat.ofNat_le_cast.mpr (five_le_card hq)
  simpa using Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by linarith))

private lemma zetaA2_eq_div (K : Type) [Field K] [Fintype K] :
    zetaA2 K = (Fintype.card K : ℝ) / ((Fintype.card K : ℝ) - 1) := by
  have hq : (1 : ℝ) < (Fintype.card K : ℝ) := by linarith [two_le_card_real K]
  have hq0 : (Fintype.card K : ℝ) ≠ 0 := by linarith
  have hq1 : (Fintype.card K : ℝ) - 1 ≠ 0 := by linarith
  rw [zetaA2]
  field_simp [hq0, hq1]

private lemma one_lt_zetaA2 (K : Type) [Field K] [Fintype K] : 1 < zetaA2 K := by
  have hq : (1 : ℝ) < (Fintype.card K : ℝ) := by linarith [two_le_card_real K]
  rw [zetaA2_eq_div, one_lt_div (by linarith)]
  linarith

private lemma zetaA2_le_two (K : Type) [Field K] [Fintype K] : zetaA2 K ≤ 2 := by
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := two_le_card_real K
  rw [zetaA2_eq_div, div_le_iff₀ (by linarith)]
  linarith

end BasicCard

section MonicAndPrimes

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
private lemma sum_fin_C_mul_X_pow_coeff {m : ℕ} (c : Fin m → K) (j : ℕ) :
    (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).coeff j =
      if h : j < m then c ⟨j, h⟩ else 0 := by
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hi
      have hne : j ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : j ≠ (i : ℕ) := fun h => hj (h ▸ i.2)
    simp [hne]

omit [Fintype K] in
private lemma sum_fin_C_mul_X_pow_degree_lt {m : ℕ} (c : Fin m → K) :
    (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).degree < (m : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i _ => ?_
  refine (degree_C_mul_X_pow_le (i : ℕ) (c i)).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr i.2

private lemma mem_monicOfDegree {m : ℕ} {f : K[X]} :
    f ∈ monicOfDegree K m ↔ f.Monic ∧ f.natDegree = m := by
  unfold monicOfDegree
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    have hlt : (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).degree < (X ^ m : K[X]).degree := by
      rw [degree_X_pow]
      exact sum_fin_C_mul_X_pow_degree_lt c
    refine ⟨(monic_X_pow m).add_of_left hlt, ?_⟩
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  · rintro ⟨hfm, hfd⟩
    refine ⟨fun i => f.coeff (i : ℕ), Finset.mem_univ _, ?_⟩
    ext j
    rw [coeff_add, coeff_X_pow, sum_fin_C_mul_X_pow_coeff]
    rcases lt_trichotomy j m with hlt | rfl | hgt
    · simp [hlt.ne, hlt]
    · simp [← hfd, hfm.coeff_natDegree]
    · simp [hgt.ne', not_lt.mpr hgt.le, coeff_eq_zero_of_natDegree_lt (hfd.symm ▸ hgt)]

private lemma card_monicOfDegree (K : Type) [Field K] [Fintype K] (m : ℕ) :
    (monicOfDegree K m).card = Fintype.card K ^ m := by
  unfold monicOfDegree
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_pi]
  · intro c₁ c₂ h
    ext i
    have hcoeff := congrArg (fun p : K[X] => p.coeff (i : ℕ)) h
    simp only [coeff_add, coeff_X_pow, sum_fin_C_mul_X_pow_coeff, i.2, ↓reduceDIte,
      i.2.ne, ↓reduceIte, zero_add] at hcoeff
    exact hcoeff

private noncomputable def irredOfDegree (K : Type) [Field K] [Fintype K] (d : ℕ) : Finset K[X] :=
  (monicOfDegree K d).filter Irreducible

private noncomputable def piPoly (K : Type) [Field K] [Fintype K] (d : ℕ) : ℕ :=
  (irredOfDegree K d).card

private noncomputable def PiPoly (K : Type) [Field K] [Fintype K] (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 m, piPoly K d

private noncomputable def irredsUpTo (K : Type) [Field K] [Fintype K] (m : ℕ) : Finset K[X] :=
  (Finset.Icc 1 m).biUnion (irredOfDegree K)

private lemma mem_irredOfDegree {d : ℕ} {P : K[X]} :
    P ∈ irredOfDegree K d ↔ P.Monic ∧ Irreducible P ∧ P.natDegree = d := by
  rw [irredOfDegree, Finset.mem_filter, mem_monicOfDegree]
  tauto

private lemma mem_irredsUpTo {m : ℕ} {P : K[X]} :
    P ∈ irredsUpTo K m ↔ P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ m := by
  rw [irredsUpTo, Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hd, hPd⟩
    obtain ⟨hPm, hPi, rfl⟩ := mem_irredOfDegree.mp hPd
    exact ⟨hPm, hPi, (Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2⟩
  · rintro ⟨hPm, hPi, h1, hm⟩
    exact ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h1, hm⟩, mem_irredOfDegree.mpr ⟨hPm, hPi, rfl⟩⟩

private lemma pairwiseDisjoint_irredOfDegree (K : Type) [Field K] [Fintype K] :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (irredOfDegree K) := by
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro f hf₁ hf₂
  exact hne ((mem_irredOfDegree.mp hf₁).2.2.symm.trans (mem_irredOfDegree.mp hf₂).2.2)

private lemma card_irredsUpTo (K : Type) [Field K] [Fintype K] (m : ℕ) :
    (irredsUpTo K m).card = PiPoly K m := by
  rw [irredsUpTo, Finset.card_biUnion fun _ _ _ _ hne =>
    pairwiseDisjoint_irredOfDegree K trivial trivial hne, PiPoly]
  rfl

private lemma piPoly_one (K : Type) [Field K] [Fintype K] : piPoly K 1 = Fintype.card K := by
  rw [piPoly, ← Fintype.card_coe]
  let f : K → {g : K[X] // g ∈ irredOfDegree K 1} := fun a =>
    ⟨X - C a, mem_irredOfDegree.mpr ⟨monic_X_sub_C a, irreducible_X_sub_C a, natDegree_X_sub_C a⟩⟩
  refine (Fintype.card_congr (Equiv.ofBijective f ⟨fun a b hab => ?_, fun g => ?_⟩)).symm
  · simpa [f] using congrArg (fun p : K[X] => p.coeff 0) (congrArg Subtype.val hab)
  · obtain ⟨hmon, -, hdeg⟩ := mem_irredOfDegree.mp g.2
    refine ⟨-g.1.coeff 0, Subtype.ext ?_⟩
    simpa [f, C_neg, sub_neg_eq_add] using (hmon.eq_X_add_C hdeg).symm

omit [Fintype K] in
private lemma monic_of_mem_normalizedFactors {f g : K[X]}
    (hg : g ∈ UniqueFactorizationMonoid.normalizedFactors f) : g.Monic := by
  have hg0 : g ≠ 0 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hg
  have hnorm : normalize g = g := UniqueFactorizationMonoid.normalize_normalized_factor g hg
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have h1 : g.leadingCoeff = 1 := by
    rw [← hnorm, leadingCoeff_normalize, normalize_eq_one.mpr (isUnit_iff_ne_zero.mpr hlc)]
  exact h1

private lemma separable_X_pow_card_pow_sub_X (K : Type) [Field K] [Fintype K]
    {m : ℕ} (hm : 1 ≤ m) :
    (X ^ (Fintype.card K ^ m) - X : K[X]).Separable := by
  obtain ⟨p, _, k, _, hcard⟩ := FiniteField.card' K
  have hcast : ((Fintype.card K ^ m : ℕ) : K) = 0 := by
    rw [hcard, ← pow_mul, Nat.cast_pow, CharP.cast_eq_zero K p,
      zero_pow (Nat.mul_ne_zero k.pos.ne' (by omega))]
  have hderiv : derivative (X ^ (Fintype.card K ^ m) - X : K[X]) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X, hcast, map_zero, zero_mul, zero_sub]
  exact ⟨0, -1, by rw [hderiv]; ring⟩

private lemma sum_divisors_mul_piPoly (K : Type) [Field K] [Fintype K] {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ m.divisors, k * piPoly K k = Fintype.card K ^ m := by
  have hqm : 1 < Fintype.card K ^ m := Nat.one_lt_pow (by omega) (two_le_card K)
  let f : K[X] := X ^ (Fintype.card K ^ m) - X
  have hf_monic : f.Monic := (monic_X_pow (Fintype.card K ^ m)).sub_of_left
    (by rw [degree_X, degree_X_pow]; exact_mod_cast hqm)
  have hf_deg : f.natDegree = Fintype.card K ^ m := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hqm), natDegree_X_pow]
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors f).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf_ne).mp
      (separable_X_pow_card_pow_sub_X K hm).squarefree
  let S : Finset K[X] := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  have hmem_monic : ∀ g ∈ S, g.Monic := fun g hg =>
    monic_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hg)
  have hprod_eq : ∏ g ∈ S, g = f := by
    refine eq_of_monic_of_associated (monic_prod_of_monic S _ hmem_monic) hf_monic ?_
    change Associated (S.val.map fun g => g).prod f
    rw [Multiset.map_id', show S.val = UniqueFactorizationMonoid.normalizedFactors f from
      hnodup.dedup]
    exact UniqueFactorizationMonoid.prod_normalizedFactors hf_ne
  have hS_eq : S = m.divisors.biUnion (irredOfDegree K) := by
    ext g
    simp only [S, Multiset.mem_toFinset, Finset.mem_biUnion, Nat.mem_divisors, mem_irredOfDegree]
    constructor
    · intro hg
      have hgi := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
      have hdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg
      have hdvd' : g ∣ X ^ (Nat.card K) ^ m - X := by
        rwa [Nat.card_eq_fintype_card]
      exact ⟨g.natDegree, ⟨hgi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hdvd', by omega⟩,
        monic_of_mem_normalizedFactors hg, hgi, rfl⟩
    · rintro ⟨k, ⟨hk, _⟩, hgm, hgi, rfl⟩
      rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hf_ne]
      have hdvd' : g ∣ X ^ (Nat.card K) ^ m - X :=
        hgi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hk
      rw [Nat.card_eq_fintype_card] at hdvd'
      exact ⟨hgi, hgm.normalize_eq_self, hdvd'⟩
  rw [← hf_deg, ← hprod_eq, natDegree_prod_of_monic S _ hmem_monic, hS_eq,
    Finset.sum_biUnion fun k₁ _ k₂ _ hne =>
      pairwiseDisjoint_irredOfDegree K trivial trivial hne]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun g hg => (mem_irredOfDegree.mp hg).2.2,
    Finset.sum_const, smul_eq_mul, mul_comm, piPoly]

private lemma nat_mul_piPoly_le (K : Type) [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n) :
    n * piPoly K n ≤ Fintype.card K ^ n := by
  rw [← sum_divisors_mul_piPoly K hn]
  exact Finset.single_le_sum (f := fun k => k * piPoly K k) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)

private lemma piPoly_le_pow_div (K : Type) [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n) :
    (piPoly K n : ℝ) ≤ (Fintype.card K : ℝ) ^ n / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [le_div_iff₀ hn_pos, mul_comm]
  exact_mod_cast nat_mul_piPoly_le K hn

private lemma sum_Icc_pow_mul_sub_one_le {q : ℝ} (hq : 1 < q) (m : ℕ) :
    (∑ d ∈ Finset.Icc 1 m, q ^ d) * (q - 1) ≤ q * q ^ m := by
  induction m with
  | zero => simp; linarith
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_mul, pow_succ]
    linarith

private lemma sum_Icc_pow_le_zetaA2 (K : Type) [Field K] [Fintype K] (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, (Fintype.card K : ℝ) ^ d ≤
      zetaA2 K * (Fintype.card K : ℝ) ^ m := by
  have hq : (1 : ℝ) < (Fintype.card K : ℝ) := by linarith [two_le_card_real K]
  rw [zetaA2_eq_div, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hq)]
  exact sum_Icc_pow_mul_sub_one_le hq m

private lemma abs_piPoly_sub_pow_div_le (K : Type) [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n) :
    |(piPoly K n : ℝ) - (Fintype.card K : ℝ) ^ n / (n : ℝ)| ≤
      2 * (Fintype.card K : ℝ) ^ ((n : ℝ) / 2) / (n : ℝ) := by
  have hq : (1 : ℝ) < (Fintype.card K : ℝ) := by linarith [two_le_card_real K]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsplit : n * piPoly K n + ∑ d ∈ n.properDivisors, d * piPoly K d = Fintype.card K ^ n := by
    rw [← sum_divisors_mul_piPoly K hn,
      ← Nat.insert_self_properDivisors (by omega : n ≠ 0),
      Finset.sum_insert Nat.self_notMem_properDivisors]
  have hproper_le : ∑ d ∈ n.properDivisors, d * piPoly K d ≤
      ∑ d ∈ Finset.Icc 1 (n / 2), Fintype.card K ^ d := by
    calc ∑ d ∈ n.properDivisors, d * piPoly K d
        ≤ ∑ d ∈ n.properDivisors, Fintype.card K ^ d := Finset.sum_le_sum fun d hd =>
          nat_mul_piPoly_le K (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 (by omega))
      _ ≤ ∑ d ∈ Finset.Icc 1 (n / 2), Fintype.card K ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
            obtain ⟨⟨k, hk⟩, hlt⟩ := Nat.mem_properDivisors.mp hd
            have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ (by omega)
            have hk2 : 2 ≤ k := by rcases k with _ | _ | k <;> omega
            have h2d : 2 * d ≤ n := by nlinarith
            exact Finset.mem_Icc.mpr ⟨hd_pos, by omega⟩) (fun _ _ _ => Nat.zero_le _)
  have hgeom : ∑ d ∈ Finset.Icc 1 (n / 2), (Fintype.card K : ℝ) ^ d ≤
      2 * (Fintype.card K : ℝ) ^ (n / 2) :=
    (sum_Icc_pow_le_zetaA2 K (n / 2)).trans
      (mul_le_mul_of_nonneg_right (zetaA2_le_two K) (by positivity))
  have hsplit_r : (n : ℝ) * (piPoly K n : ℝ) +
      (∑ d ∈ n.properDivisors, ((d * piPoly K d : ℕ) : ℝ)) = (Fintype.card K : ℝ) ^ n := by
    exact_mod_cast hsplit
  have hprop_r : (∑ d ∈ n.properDivisors, ((d * piPoly K d : ℕ) : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 (n / 2), (Fintype.card K : ℝ) ^ d := by exact_mod_cast hproper_le
  have hler : (n : ℝ) * (piPoly K n : ℝ) ≤ (Fintype.card K : ℝ) ^ n := by
    exact_mod_cast nat_mul_piPoly_le K hn
  have habs_eq : |(piPoly K n : ℝ) - (Fintype.card K : ℝ) ^ n / (n : ℝ)| =
      ((Fintype.card K : ℝ) ^ n - (n : ℝ) * (piPoly K n : ℝ)) / (n : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, le_div_iff₀ hn_pos]; linarith)]
    field_simp [hn_pos.ne']
  have hpow_le : (Fintype.card K : ℝ) ^ (n / 2) ≤ (Fintype.card K : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    have h2 : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
  rw [habs_eq]
  exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

private lemma two_mul_le_five_pow (r : ℕ) (hr : 1 ≤ r) : 2 * r ≤ 5 ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have := ih hk1
      rw [pow_succ]
      omega

private lemma PiPoly_le_three_mul_main (hq : Fintype.card K % 4 = 1) {m : ℕ} (hm : 1 ≤ m) :
    (PiPoly K m : ℝ) ≤ 3 * (zetaA2 K * (Fintype.card K : ℝ) ^ m / (m : ℝ)) := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq5 : (5 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (five_le_card hq)
  have hq0 : 0 < q := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hζ_pos : 0 < zetaA2 K := zero_lt_one.trans (one_lt_zetaA2 K)
  set K0 : ℕ := m / 2
  have hdisj : Disjoint (Finset.Icc 1 K0) (Finset.Icc (K0 + 1) m) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hunion : Finset.Icc 1 m = Finset.Icc 1 K0 ∪ Finset.Icc (K0 + 1) m := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hlow : ∑ d ∈ Finset.Icc 1 K0, (piPoly K d : ℝ) ≤ zetaA2 K * q ^ K0 := by
    calc ∑ d ∈ Finset.Icc 1 K0, (piPoly K d : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 K0, q ^ d / (d : ℝ) :=
          Finset.sum_le_sum fun d hd => piPoly_le_pow_div K (Finset.mem_Icc.mp hd).1
      _ ≤ ∑ d ∈ Finset.Icc 1 K0, q ^ d :=
          Finset.sum_le_sum fun d hd =>
            div_le_self (by positivity) (by exact_mod_cast (Finset.mem_Icc.mp hd).1)
      _ ≤ zetaA2 K * q ^ K0 := sum_Icc_pow_le_zetaA2 K K0
  have hlow_main : q ^ K0 ≤ q ^ m / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have hr1 : 1 ≤ m - K0 := by omega
    have hm_le_2r : m ≤ 2 * (m - K0) := by omega
    have hm_le_q : (m : ℝ) ≤ q ^ (m - K0) := by
      have hnat : m ≤ Fintype.card K ^ (m - K0) :=
        hm_le_2r.trans ((two_mul_le_five_pow (m - K0) hr1).trans
          (Nat.pow_le_pow_left (five_le_card hq) _))
      dsimp only [q]
      exact_mod_cast hnat
    calc q ^ K0 * (m : ℝ) ≤ q ^ K0 * q ^ (m - K0) :=
          mul_le_mul_of_nonneg_left hm_le_q (by positivity)
      _ = q ^ m := by rw [← pow_add, show K0 + (m - K0) = m by omega]
  have hhi : ∑ d ∈ Finset.Icc (K0 + 1) m, (piPoly K d : ℝ) ≤
      2 * (zetaA2 K * q ^ m / (m : ℝ)) := by
    calc ∑ d ∈ Finset.Icc (K0 + 1) m, (piPoly K d : ℝ)
        ≤ ∑ d ∈ Finset.Icc (K0 + 1) m, q ^ d / (d : ℝ) :=
          Finset.sum_le_sum fun d hd => piPoly_le_pow_div K (by
            have := (Finset.mem_Icc.mp hd).1; omega)
      _ ≤ ∑ d ∈ Finset.Icc (K0 + 1) m, (2 / (m : ℝ)) * q ^ d :=
          Finset.sum_le_sum fun d hd => by
            have hd1 := (Finset.mem_Icc.mp hd).1
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have hm_le_2d : (m : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * d)
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hd_pos hm_pos]
            nlinarith [pow_nonneg hq0.le d]
      _ = (2 / (m : ℝ)) * ∑ d ∈ Finset.Icc (K0 + 1) m, q ^ d := by rw [← Finset.mul_sum]
      _ ≤ (2 / (m : ℝ)) * ∑ d ∈ Finset.Icc 1 m, q ^ d :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun d hd => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hd).1; omega,
              (Finset.mem_Icc.mp hd).2⟩) (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ (2 / (m : ℝ)) * (zetaA2 K * q ^ m) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_le_zetaA2 K m) (by positivity)
      _ = 2 * (zetaA2 K * q ^ m / (m : ℝ)) := by ring
  rw [PiPoly, Nat.cast_sum, hunion, Finset.sum_union hdisj]
  have h1 : zetaA2 K * q ^ K0 ≤ zetaA2 K * q ^ m / (m : ℝ) := by
    calc zetaA2 K * q ^ K0 ≤ zetaA2 K * (q ^ m / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hlow_main hζ_pos.le
      _ = zetaA2 K * q ^ m / (m : ℝ) := by ring
  linarith

end MonicAndPrimes

section CharacterAndWeil

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
private lemma chi_one (D : K[X]) : chi D (1 : K[X]) = 1 := by
  simp [chi]

omit [Fintype K] in
private lemma chi_mul (D : K[X]) {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    chi D (f * g) = chi D f * chi D g := by
  rw [chi, UniqueFactorizationMonoid.normalizedFactors_mul hf hg,
    Multiset.map_add, Multiset.prod_add]
  rfl

omit [Fintype K] in
private lemma chi_prod (D : K[X]) (S : Finset K[X]) (hS : ∀ P ∈ S, P ≠ 0) :
    chi D (∏ P ∈ S, P) = ∏ P ∈ S, chi D P := by
  induction S using Finset.induction_on with
  | empty => simp [chi_one]
  | @insert P s hPs ih =>
    have hP0 : P ≠ 0 := hS P (Finset.mem_insert_self P s)
    have hs0 : ∀ Q ∈ s, Q ≠ 0 := fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hPs, Finset.prod_insert hPs,
      chi_mul D hP0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

omit [Fintype K] in
private lemma chi_of_monic_irred (D : K[X]) {P : K[X]} (hPm : P.Monic) (hPi : Irreducible P) :
    chi D P = residueSymbol D P := by
  rw [chi, UniqueFactorizationMonoid.normalizedFactors_irreducible hPi, hPm.normalize_eq_self]
  simp

omit [Fintype K] in
private lemma abs_residueSymbol_le_one (D P : K[X]) : |(residueSymbol D P : ℝ)| ≤ 1 := by
  unfold residueSymbol
  split_ifs <;> norm_num

omit [Fintype K] in
private lemma abs_chi_le_one (D f : K[X]) : |(chi D f : ℝ)| ≤ 1 := by
  unfold chi
  rw [Int.cast_multiset_prod, Multiset.map_map]
  induction (UniqueFactorizationMonoid.normalizedFactors f) using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Function.comp_apply, abs_mul]
    calc |(residueSymbol D a : ℝ)| * |(Multiset.map (fun x => (residueSymbol D x : ℝ)) s).prod|
        ≤ 1 * 1 := mul_le_mul (abs_residueSymbol_le_one D a) ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

omit [Fintype K] in
private lemma chi_irred_pm_one {Q P : K[X]} (hQm : Q.Monic) (hQi : Irreducible Q)
    (hPm : P.Monic) (hPi : Irreducible P) (hne : P ≠ Q) :
    chi Q P = 1 ∨ chi Q P = -1 := by
  rw [chi_of_monic_irred Q hPm hPi, residueSymbol]
  have hndvd : ¬ P ∣ Q := fun hdvd =>
    hne (eq_of_monic_of_associated hPm hQm (hPi.associated_of_dvd hQi hdvd))
  rw [if_neg hndvd]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

omit [Fintype K] in
private lemma chi_sq (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A)
    {Q M : K[X]} (hQm : Q.Monic) (hQi : Irreducible Q) (hMm : M.Monic) :
    chi Q (M ^ 2) = if ¬ Q ∣ M then 1 else 0 := by
  rw [hRecip Q (M ^ 2) hQm (hMm.pow 2), chi_of_monic_irred (M ^ 2) hQm hQi, residueSymbol]
  have hdvd_iff : Q ∣ M ^ 2 ↔ Q ∣ M :=
    ⟨fun h => hQi.prime.dvd_of_dvd_pow h, fun h => dvd_pow h (by norm_num)⟩
  by_cases hQM : Q ∣ M
  · rw [if_pos (hdvd_iff.mpr hQM), if_neg (not_not.mpr hQM)]
  · rw [if_neg (mt hdvd_iff.mp hQM), if_pos ⟨M, by simp⟩, if_pos hQM]

omit [Fintype K] in
private lemma residueSymbol_congr {Q f₁ f₂ : K[X]} (hdvd : Q ∣ f₁ - f₂) :
    residueSymbol f₁ Q = residueSymbol f₂ Q := by
  unfold residueSymbol
  have hd : Q ∣ f₁ ↔ Q ∣ f₂ := by
    constructor
    · intro h1
      have := dvd_sub h1 hdvd
      simpa using this
    · intro h2
      have := dvd_add h2 hdvd
      simpa using this
  have hsq : (∃ g : K[X], Q ∣ g ^ 2 - f₁) ↔ (∃ g : K[X], Q ∣ g ^ 2 - f₂) := by
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      have := dvd_add hg hdvd
      simpa [sub_add_sub_cancel] using this
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      have := dvd_sub hg hdvd
      simpa [sub_eq_add_neg, add_assoc] using this
  simp only [hd, hsq]

private noncomputable def polysOfDegreeLt (K : Type) [Field K] [Fintype K] (N : ℕ) : Finset K[X] :=
  Finset.univ.image fun c : Fin N → K => ∑ i : Fin N, C (c i) * X ^ (i : ℕ)

private lemma mem_polysOfDegreeLt {N : ℕ} {r : K[X]} :
    r ∈ polysOfDegreeLt K N ↔ r.degree < (N : WithBot ℕ) := by
  unfold polysOfDegreeLt
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    exact sum_fin_C_mul_X_pow_degree_lt c
  · intro hdeg
    refine ⟨fun i => r.coeff (i : ℕ), Finset.mem_univ _, ?_⟩
    ext j
    rw [sum_fin_C_mul_X_pow_coeff]
    split_ifs with hj
    · rfl
    · refine (coeff_eq_zero_of_degree_lt ?_).symm
      exact hdeg.trans_le (by exact_mod_cast le_of_not_gt hj)

private lemma sum_polysOfDegreeLt_residueSymbol_eq_zero (hq : Fintype.card K % 4 = 1)
    {Q : K[X]} (hQm : Q.Monic) (hQi : Irreducible Q) :
    ∑ r ∈ polysOfDegreeLt K Q.natDegree, residueSymbol r Q = 0 := by
  let _ : Fact (Irreducible Q) := ⟨hQi⟩
  let E := AdjoinRoot Q
  let pb := AdjoinRoot.powerBasis hQm.ne_zero
  let _ : Fintype E := Fintype.ofEquiv (Fin pb.dim → K) pb.basis.equivFun.toEquiv.symm
  have hcardE : Fintype.card E = Fintype.card K ^ Q.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_pi]
    simp [pb, AdjoinRoot.powerBasis_dim]
  have hoddE : Odd (Fintype.card E) := by
    rw [hcardE]
    exact (odd_card hq).pow
  have hcharE : ringChar E ≠ 2 := ringChar_ne_two_of_odd hoddE
  let φ : K[X] → E := AdjoinRoot.mk Q
  have hbij : ∑ r ∈ polysOfDegreeLt K Q.natDegree, residueSymbol r Q =
      ∑ a : E, quadraticChar E a := by
    refine Finset.sum_bij (fun r _ => φ r) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro r₁ hr₁ r₂ hr₂ heq
      have hdvd : Q ∣ r₁ - r₂ := AdjoinRoot.mk_eq_mk.mp heq
      by_contra hne
      have hsub_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
      have hdeg_le : Q.degree ≤ (r₁ - r₂).degree := degree_le_of_dvd hdvd hsub_ne
      have hdeg_lt : (r₁ - r₂).degree < Q.degree := by
        rw [degree_eq_natDegree hQm.ne_zero]
        exact (degree_sub_le r₁ r₂).trans_lt (max_lt (mem_polysOfDegreeLt.mp hr₁)
          (mem_polysOfDegreeLt.mp hr₂))
      exact not_lt_of_ge hdeg_le hdeg_lt
    · intro a _
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
      refine ⟨p %ₘ Q, mem_polysOfDegreeLt.mpr ?_, ?_⟩
      · rw [← degree_eq_natDegree hQm.ne_zero]
        exact degree_modByMonic_lt p hQm
      · dsimp only [φ]
        symm
        rw [AdjoinRoot.mk_eq_mk]
        refine ⟨p /ₘ Q, ?_⟩
        have hdiv := modByMonic_add_div p Q
        linear_combination -hdiv
    · intro r _
      change residueSymbol r Q = quadraticCharFun E (AdjoinRoot.mk Q r)
      unfold residueSymbol quadraticCharFun
      have hz : Q ∣ r ↔ AdjoinRoot.mk Q r = 0 := AdjoinRoot.mk_eq_zero.symm
      have hsq : (∃ g : K[X], Q ∣ g ^ 2 - r) ↔ IsSquare (AdjoinRoot.mk Q r) := by
        constructor
        · rintro ⟨g, hg⟩
          refine ⟨AdjoinRoot.mk Q g, ?_⟩
          have heq : AdjoinRoot.mk Q (g ^ 2) = AdjoinRoot.mk Q r := AdjoinRoot.mk_eq_mk.mpr hg
          rw [map_pow, sq] at heq
          exact heq.symm
        · rintro ⟨a, ha⟩
          obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
          refine ⟨g, AdjoinRoot.mk_eq_mk.mp ?_⟩
          rw [map_pow, sq, ha]
      simp only [hz, hsq]
  rw [hbij]
  exact quadraticChar_sum_zero hcharE

private lemma sum_monicOfDegree_chi_eq_zero (hq : Fintype.card K % 4 = 1)
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A)
    {Q : K[X]} (hQm : Q.Monic) (hQi : Irreducible Q) {k : ℕ} (hk : Q.natDegree ≤ k) :
    ∑ f ∈ monicOfDegree K k, (chi Q f : ℝ) = 0 := by
  have hQdeg_eq : Q.degree = Q.natDegree := degree_eq_natDegree hQm.ne_zero
  have hsum_int : ∑ f ∈ monicOfDegree K k, chi Q f = 0 := by
    let P := monicOfDegree K (k - Q.natDegree) ×ˢ polysOfDegreeLt K Q.natDegree
    have hbij : ∑ f ∈ monicOfDegree K k, chi Q f =
        ∑ p ∈ P, residueSymbol p.2 Q := by
      refine (Finset.sum_bij (fun p _ => Q * p.1 + p.2) ?_ ?_ ?_ ?_).symm
      · intro p hp
        obtain ⟨hg, hr⟩ := Finset.mem_product.mp hp
        obtain ⟨hgm, hgd⟩ := mem_monicOfDegree.mp hg
        have hrdeg : p.2.degree < Q.natDegree := mem_polysOfDegreeLt.mp hr
        have hQgm : (Q * p.1).Monic := hQm.mul hgm
        have hQgd : (Q * p.1).natDegree = k := by
          rw [hQm.natDegree_mul hgm, hgd]; omega
        have hlt : p.2.degree < (Q * p.1).degree := by
          rw [degree_eq_natDegree hQgm.ne_zero, hQgd]
          exact hrdeg.trans_le (by exact_mod_cast hk)
        exact mem_monicOfDegree.mpr ⟨hQgm.add_of_left hlt, by
          rw [natDegree_add_eq_left_of_degree_lt hlt, hQgd]⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨_, hr₁⟩ := Finset.mem_product.mp hp₁
        obtain ⟨_, hr₂⟩ := Finset.mem_product.mp hp₂
        have hlt₁ : p₁.2.degree < Q.degree := hQdeg_eq ▸ mem_polysOfDegreeLt.mp hr₁
        have hlt₂ : p₂.2.degree < Q.degree := hQdeg_eq ▸ mem_polysOfDegreeLt.mp hr₂
        have huniq₁ := div_modByMonic_unique p₁.1 p₁.2 hQm ⟨add_comm _ _, hlt₁⟩
        have huniq₂ := div_modByMonic_unique p₂.1 p₂.2 hQm ⟨by rw [add_comm, ← heq], hlt₂⟩
        exact Prod.ext (huniq₁.1.symm.trans huniq₂.1) (huniq₁.2.symm.trans huniq₂.2)
      · intro f hf
        obtain ⟨hfm, hfd⟩ := mem_monicOfDegree.mp hf
        have hr_lt : (f %ₘ Q).degree < Q.degree := degree_modByMonic_lt f hQm
        have hdiv_eq : f %ₘ Q + Q * (f /ₘ Q) = f := modByMonic_add_div f Q
        have hQg_eq : Q * (f /ₘ Q) = f - f %ₘ Q := eq_sub_of_add_eq' hdiv_eq
        have hr_lt_f : (f %ₘ Q).degree < f.degree := by
          rw [degree_eq_natDegree hfm.ne_zero, hfd]
          exact (hQdeg_eq ▸ hr_lt).trans_le (by exact_mod_cast hk)
        have hQg_monic : (Q * (f /ₘ Q)).Monic := by
          rw [hQg_eq]; exact hfm.sub_of_left hr_lt_f
        have hgm : (f /ₘ Q).Monic := by
          have hlc := hQg_monic.leadingCoeff
          rwa [leadingCoeff_mul, hQm.leadingCoeff, one_mul] at hlc
        have hQg_deg : (Q * (f /ₘ Q)).natDegree = k := by
          rw [hQg_eq, sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by rwa [degree_neg]), hfd]
        have hgd : (f /ₘ Q).natDegree = k - Q.natDegree := by
          rw [hQm.natDegree_mul hgm] at hQg_deg; omega
        refine ⟨(f /ₘ Q, f %ₘ Q), Finset.mem_product.mpr
          ⟨mem_monicOfDegree.mpr ⟨hgm, hgd⟩, mem_polysOfDegreeLt.mpr (hQdeg_eq ▸ hr_lt)⟩, ?_⟩
        rw [add_comm, hdiv_eq]
      · intro p hp
        obtain ⟨hg, hr⟩ := Finset.mem_product.mp hp
        obtain ⟨hgm, hgd⟩ := mem_monicOfDegree.mp hg
        have hrdeg : p.2.degree < Q.natDegree := mem_polysOfDegreeLt.mp hr
        have hQgm : (Q * p.1).Monic := hQm.mul hgm
        have hQgd : (Q * p.1).natDegree = k := by
          rw [hQm.natDegree_mul hgm, hgd]; omega
        have hlt : p.2.degree < (Q * p.1).degree := by
          rw [degree_eq_natDegree hQgm.ne_zero, hQgd]
          exact hrdeg.trans_le (by exact_mod_cast hk)
        have hfm : (Q * p.1 + p.2).Monic := hQgm.add_of_left hlt
        rw [hRecip Q (Q * p.1 + p.2) hQm hfm, chi_of_monic_irred _ hQm hQi]
        exact (residueSymbol_congr ⟨p.1, by ring⟩).symm
    rw [hbij, Finset.sum_product]
    refine Finset.sum_eq_zero fun g _ => ?_
    exact sum_polysOfDegreeLt_residueSymbol_eq_zero hq hQm hQi
  exact_mod_cast hsum_int

private noncomputable def monicPolysUpTo (K : Type) [Field K] [Fintype K] (A : ℕ) : Finset K[X] :=
  (Finset.range (A + 1)).biUnion (monicOfDegree K)

private lemma mem_monicPolysUpTo {A : ℕ} {F : K[X]} :
    F ∈ monicPolysUpTo K A ↔ F.Monic ∧ F.natDegree ≤ A := by
  rw [monicPolysUpTo, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hFk⟩
    obtain ⟨hFm, rfl⟩ := mem_monicOfDegree.mp hFk
    exact ⟨hFm, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩
  · rintro ⟨hFm, hFA⟩
    exact ⟨F.natDegree, Finset.mem_range.mpr (by omega), mem_monicOfDegree.mpr ⟨hFm, rfl⟩⟩

private lemma pairwiseDisjoint_monicOfDegree (K : Type) [Field K] [Fintype K] :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (monicOfDegree K) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro F h₁ h₂
  exact hne ((mem_monicOfDegree.mp h₁).2.symm.trans (mem_monicOfDegree.mp h₂).2)

private lemma L1_eq_sum_monicPolysUpTo (hq : Fintype.card K % 4 = 1)
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A)
    {N A : ℕ} (hNA : N ≤ A) {Q : K[X]} (hQ : Q ∈ irredOfDegree K N) :
    L1 Q = ∑ F ∈ monicPolysUpTo K A, (chi Q F : ℝ) / (Fintype.card K : ℝ) ^ F.natDegree := by
  obtain ⟨hQm, hQi, hQd⟩ := mem_irredOfDegree.mp hQ
  rw [L1, monicPolysUpTo, Finset.sum_biUnion fun k₁ _ k₂ _ hne =>
    pairwiseDisjoint_monicOfDegree K trivial trivial hne]
  have hcongr : ∀ k ∈ Finset.range (A + 1),
      ∑ F ∈ monicOfDegree K k, (chi Q F : ℝ) / (Fintype.card K : ℝ) ^ F.natDegree =
        ∑ F ∈ monicOfDegree K k, (chi Q F : ℝ) / (Fintype.card K : ℝ) ^ k := fun k _ =>
    Finset.sum_congr rfl fun F hF => by rw [(mem_monicOfDegree.mp hF).2]
  rw [Finset.sum_congr rfl hcongr]
  have hsub : Finset.range Q.natDegree ⊆ Finset.range (A + 1) :=
    Finset.range_mono (by omega)
  refine Finset.sum_subset hsub fun k hk hkn => ?_
  rw [Finset.mem_range] at hk hkn
  rw [← Finset.sum_div, sum_monicOfDegree_chi_eq_zero hq hRecip hQm hQi (by omega), zero_div]

private lemma abs_sum_irredOfDegree_chi_le
    {A : ℝ}
    (hWeil : ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k)
    {D : K[X]} (hDm : D.Monic) (hDs : Squarefree D) (hDpos : 0 < D.natDegree)
    {N : ℕ} (hN : 1 ≤ N) :
    |∑ P ∈ irredOfDegree K N, (chi D P : ℝ)| ≤
      (max A 0 + 2) * (D.natDegree : ℝ) * ((Fintype.card K : ℝ) ^ ((N : ℝ) / 2) / (N : ℝ)) := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq0 : 0 < q := by linarith [two_le_card_real K]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrt_pow : Real.sqrt q ^ N = q ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    congr 1; ring
  have hw := hWeil D hDm hDs hDpos N (by omega)
  rw [hsqrt_pow] at hw
  have hsplit : ∑ d ∈ N.divisors, ∑ P ∈ irredOfDegree K d, (d : ℝ) * (chi D P : ℝ) ^ (N / d) =
      (N : ℝ) * (∑ P ∈ irredOfDegree K N, (chi D P : ℝ)) +
        ∑ d ∈ N.properDivisors, ∑ P ∈ irredOfDegree K d, (d : ℝ) * (chi D P : ℝ) ^ (N / d) := by
    rw [← Nat.insert_self_properDivisors (by omega : N ≠ 0),
      Finset.sum_insert Nat.self_notMem_properDivisors, Nat.div_self (by omega)]
    simp_rw [pow_one, ← Finset.mul_sum]
  have hprop_bd : |∑ d ∈ N.properDivisors, ∑ P ∈ irredOfDegree K d,
        (d : ℝ) * (chi D P : ℝ) ^ (N / d)| ≤
      2 * (D.natDegree : ℝ) * q ^ ((N : ℝ) / 2) := by
    have h1 : |∑ d ∈ N.properDivisors, ∑ P ∈ irredOfDegree K d,
          (d : ℝ) * (chi D P : ℝ) ^ (N / d)| ≤
        ∑ d ∈ N.properDivisors, ((d * piPoly K d : ℕ) : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ P ∈ irredOfDegree K d, |(d : ℝ) * (chi D P : ℝ) ^ (N / d)|
          ≤ ∑ _P ∈ irredOfDegree K d, (d : ℝ) := Finset.sum_le_sum fun P _ => by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_pow]
            exact mul_le_of_le_one_right (Nat.cast_nonneg d)
              (pow_le_one₀ (abs_nonneg _) (abs_chi_le_one D P))
        _ = ((d * piPoly K d : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_comm, piPoly]
    have h2 : ∑ d ∈ N.properDivisors, d * piPoly K d ≤
        ∑ d ∈ Finset.Icc 1 (N / 2), Fintype.card K ^ d := by
      calc ∑ d ∈ N.properDivisors, d * piPoly K d
          ≤ ∑ d ∈ N.properDivisors, Fintype.card K ^ d := Finset.sum_le_sum fun d hd =>
            nat_mul_piPoly_le K (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 (by omega))
        _ ≤ ∑ d ∈ Finset.Icc 1 (N / 2), Fintype.card K ^ d :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
              obtain ⟨⟨k, hk⟩, hlt⟩ := Nat.mem_properDivisors.mp hd
              have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ (by omega)
              have hk2 : 2 ≤ k := by rcases k with _ | _ | k <;> omega
              have h2d : 2 * d ≤ N := by nlinarith
              exact Finset.mem_Icc.mpr ⟨hd_pos, by omega⟩) (fun _ _ _ => Nat.zero_le _)
    have h2r : ∑ d ∈ N.properDivisors, ((d * piPoly K d : ℕ) : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 (N / 2), q ^ d := by dsimp only [q]; exact_mod_cast h2
    have hpow : q ^ (N / 2) ≤ q ^ ((N : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      have h2N : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 2
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [two_le_card_real K]) (by linarith)
    have hD1 : (1 : ℝ) ≤ (D.natDegree : ℝ) := by exact_mod_cast hDpos
    calc |∑ d ∈ N.properDivisors, ∑ P ∈ irredOfDegree K d, (d : ℝ) * (chi D P : ℝ) ^ (N / d)|
        ≤ ∑ d ∈ Finset.Icc 1 (N / 2), q ^ d := h1.trans h2r
      _ ≤ zetaA2 K * q ^ (N / 2) := sum_Icc_pow_le_zetaA2 K (N / 2)
      _ ≤ 2 * q ^ ((N : ℝ) / 2) :=
          mul_le_mul (zetaA2_le_two K) hpow (by positivity) (by norm_num)
      _ ≤ 2 * (D.natDegree : ℝ) * q ^ ((N : ℝ) / 2) := by
          nlinarith [Real.rpow_pos_of_pos hq0 ((N : ℝ) / 2)]
  have hmain_eq : (N : ℝ) * ∑ P ∈ irredOfDegree K N, (chi D P : ℝ) =
      (∑ d ∈ N.divisors, ∑ P ∈ irredOfDegree K d, (d : ℝ) * (chi D P : ℝ) ^ (N / d)) -
        ∑ d ∈ N.properDivisors, ∑ P ∈ irredOfDegree K d, (d : ℝ) * (chi D P : ℝ) ^ (N / d) := by
    linarith [hsplit]
  have hN_abs : (N : ℝ) * |∑ P ∈ irredOfDegree K N, (chi D P : ℝ)| ≤
      (max A 0 + 2) * (D.natDegree : ℝ) * q ^ ((N : ℝ) / 2) := by
    conv_lhs => rw [← abs_of_pos hN_pos, ← abs_mul, hmain_eq]
    have hAle : A * (D.natDegree : ℝ) * q ^ ((N : ℝ) / 2) ≤
        max A 0 * (D.natDegree : ℝ) * q ^ ((N : ℝ) / 2) := by
      gcongr; exact le_max_left A 0
    have htri := abs_sub
      (∑ d ∈ N.divisors, ∑ P ∈ irredOfDegree K d, (d : ℝ) * (chi D P : ℝ) ^ (N / d))
      (∑ d ∈ N.properDivisors, ∑ P ∈ irredOfDegree K d, (d : ℝ) * (chi D P : ℝ) ^ (N / d))
    change |∑ d ∈ N.divisors, ∑ P ∈ irredOfDegree K d, (d : ℝ) * (chi D P : ℝ) ^ (N / d)| ≤ _ at hw
    linarith
  rw [mul_div_assoc', le_div_iff₀ hN_pos]
  linarith

end CharacterAndWeil

section FactorizationAndInnerSums

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
private lemma isCoprime_irred_prod_of_notMem {P : K[X]} {S : Finset K[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hS : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q) (hPS : P ∉ S) :
    IsCoprime P (∏ Q ∈ S, Q) :=
  hPi.coprime_iff_not_dvd.mpr fun hdvd => by
    obtain ⟨Q, hQS, hPQ⟩ := (Prime.dvd_finsetProd_iff hPi.prime id).mp hdvd
    exact hPS (eq_of_monic_of_associated hPm (hS Q hQS).1
      (hPi.associated_of_dvd (hS Q hQS).2 hPQ) ▸ hQS)

omit [Fintype K] in
private lemma squarefree_prod_of_monic_irred (S : Finset K[X])
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) : Squarefree (∏ P ∈ S, P) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih =>
    obtain ⟨hPm, hPi⟩ := hS P (Finset.mem_insert_self P s)
    have hs : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q := fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hPs]
    exact squarefree_mul_iff.mpr
      ⟨(isCoprime_irred_prod_of_notMem hPm hPi hs hPs).isRelPrime, hPi.squarefree, ih hs⟩

omit [Fintype K] in
private lemma prod_irred_dvd_of_dvd_sq {T : Finset K[X]}
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) {g : K[X]} (hdvd : (∏ P ∈ T, P) ∣ g ^ 2) :
    (∏ P ∈ T, P) ∣ g := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih =>
    rw [Finset.prod_insert hPs] at hdvd ⊢
    obtain ⟨hPm, hPi⟩ := hT P (Finset.mem_insert_self P s)
    have hs : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q := fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
    exact (isCoprime_irred_prod_of_notMem hPm hPi hs hPs).mul_dvd
      (hPi.prime.dvd_of_dvd_pow ((dvd_mul_right P _).trans hdvd))
      (ih hs ((dvd_mul_left _ P).trans hdvd))

private lemma monic_sq_unique (hq : Fintype.card K % 4 = 1) {h₁ h₂ : K[X]}
    (hm₁ : h₁.Monic) (hm₂ : h₂.Monic) (heq : h₁ ^ 2 = h₂ ^ 2) : h₁ = h₂ := by
  have h0 : (h₁ - h₂) * (h₁ + h₂) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp h0 with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hneg : h₁ = -h₂ := eq_neg_of_add_eq_zero_left hadd
    have hlc : h₁.leadingCoeff = -h₂.leadingCoeff := by rw [hneg, leadingCoeff_neg]
    rw [hm₁.leadingCoeff, hm₂.leadingCoeff] at hlc
    have h2 : (2 : K) = 0 := by linear_combination hlc
    exact two_ne_zero_of_mod_four hq h2

omit [Fintype K] in
private lemma isSquare_mul_prod_iff {T : Finset K[X]}
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) {F : K[X]} (hFm : F.Monic) :
    IsSquare (F * ∏ P ∈ T, P) ↔ ∃ h : K[X], h.Monic ∧ F = (∏ P ∈ T, P) * h ^ 2 := by
  set f := ∏ P ∈ T, P
  have hfm : f.Monic := monic_prod_of_monic T _ fun P hP => (hT P hP).1
  constructor
  · rintro ⟨g, hg⟩
    have hg2 : g ^ 2 = F * f := by rw [sq, ← hg]
    have hg_ne : g ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by norm_num)] at hg2
      exact (hFm.mul hfm).ne_zero hg2.symm
    have hlc_sq : g.leadingCoeff ^ 2 = 1 := by
      rw [← leadingCoeff_pow, hg2, (hFm.mul hfm).leadingCoeff]
    let g₀ : K[X] := C g.leadingCoeff⁻¹ * g
    have hg₀m : g₀.Monic := by
      dsimp only [g₀, Monic]
      rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg_ne)]
    have hg₀2 : g₀ ^ 2 = F * f := by
      dsimp only [g₀]
      rw [mul_pow, ← C_pow, inv_pow, hlc_sq, inv_one, map_one, one_mul, hg2]
    have hfdvd : f ∣ g₀ :=
      prod_irred_dvd_of_dvd_sq hT (by rw [hg₀2]; exact dvd_mul_left f F)
    obtain ⟨h, hh⟩ := hfdvd
    have hhm : h.Monic := by
      have hlc := hg₀m.leadingCoeff
      rwa [hh, leadingCoeff_mul, hfm.leadingCoeff, one_mul] at hlc
    refine ⟨h, hhm, mul_left_cancel₀ hfm.ne_zero ?_⟩
    rw [mul_comm f F, ← hg₀2, hh]
    ring
  · rintro ⟨h, _, rfl⟩
    exact ⟨f * h, by ring⟩

omit [Fintype K] in
private lemma exists_monic_sq_mul_squarefree :
    ∀ (d : ℕ) (G : K[X]), G.Monic → G.natDegree = d →
      ∃ h g₀ : K[X], h.Monic ∧ g₀.Monic ∧ Squarefree g₀ ∧ h ^ 2 * g₀ = G := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro G hGm hGd
    by_cases hsq : Squarefree G
    · exact ⟨1, G, monic_one, hGm, hsq, by simp⟩
    · rw [Squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hp_dvd, hp_nu⟩ := hsq
      have hp0 : p ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hp_dvd
        exact hGm.ne_zero (zero_dvd_iff.mp hp_dvd)
      let p₁ : K[X] := C p.leadingCoeff⁻¹ * p
      have hp₁m : p₁.Monic := by
        dsimp only [p₁, Monic]
        rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp0)]
      have hp₁_deg : 0 < p₁.natDegree := by
        have hp_pos : 0 < p.natDegree := by
          by_contra h0
          push Not at h0
          have heq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
          apply hp_nu
          rw [heq]
          exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hp0 (by rw [heq, hc, map_zero]))
        dsimp only [p₁]
        rwa [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hp0))]
      have hp₁_dvd : p₁ ^ 2 ∣ G := by
        obtain ⟨r, hr⟩ := hp_dvd
        refine ⟨C (p.leadingCoeff ^ 2) * r, ?_⟩
        dsimp only [p₁]
        have hinv : C (p.leadingCoeff⁻¹) ^ 2 * C (p.leadingCoeff ^ 2) = 1 := by
          rw [← C_pow, ← C_mul, inv_pow, inv_mul_cancel₀
            (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hp0)), map_one]
        calc G = p * p * r := hr
          _ = (C p.leadingCoeff⁻¹ ^ 2 * C (p.leadingCoeff ^ 2)) * (p * p * r) := by
              rw [hinv, one_mul]
          _ = (C p.leadingCoeff⁻¹ * p) ^ 2 * (C (p.leadingCoeff ^ 2) * r) := by ring
      obtain ⟨G', hG'⟩ := hp₁_dvd
      have hG'm : G'.Monic := by
        have hlc := hGm.leadingCoeff
        rw [hG', leadingCoeff_mul, (hp₁m.pow 2).leadingCoeff, one_mul] at hlc
        exact hlc
      have hG'deg : G'.natDegree < d := by
        rw [← hGd, hG', (hp₁m.pow 2).natDegree_mul hG'm, hp₁m.natDegree_pow]
        omega
      obtain ⟨h', g₀, hh'm, hg₀m, hg₀s, hdecomp⟩ := ih G'.natDegree hG'deg G' hG'm rfl
      refine ⟨p₁ * h', g₀, hp₁m.mul hh'm, hg₀m, hg₀s, ?_⟩
      calc (p₁ * h') ^ 2 * g₀ = p₁ ^ 2 * (h' ^ 2 * g₀) := by ring
        _ = p₁ ^ 2 * G' := by rw [hdecomp]
        _ = G := hG'.symm

private lemma card_irred_filter_dvd_le_natDegree {N : ℕ} (hN1 : 1 ≤ N) {M : K[X]} (hMm : M.Monic) :
    ((irredOfDegree K N).filter (· ∣ M)).card ≤ M.natDegree := by
  let B := (irredOfDegree K N).filter (· ∣ M)
  have hBm : ∀ Q ∈ B, Q.Monic ∧ Irreducible Q := fun Q hQ => by
    obtain ⟨hQm, hQi, _⟩ := mem_irredOfDegree.mp (Finset.mem_filter.mp hQ).1
    exact ⟨hQm, hQi⟩
  have hprod_dvd : (∏ Q ∈ B, Q) ∣ M := by
    have : ∀ S : Finset K[X], (∀ Q ∈ S, Q.Monic ∧ Irreducible Q ∧ Q ∣ M) →
        (∏ Q ∈ S, Q) ∣ M := fun S => by
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert Q s hQs ih =>
        intro hS
        obtain ⟨hQm, hQi, hQM⟩ := hS Q (Finset.mem_insert_self Q s)
        have hs : ∀ P ∈ s, P.Monic ∧ Irreducible P ∧ P ∣ M :=
          fun P hP => hS P (Finset.mem_insert_of_mem hP)
        rw [Finset.prod_insert hQs]
        exact (isCoprime_irred_prod_of_notMem hQm hQi
          (fun P hP => ⟨(hs P hP).1, (hs P hP).2.1⟩) hQs).mul_dvd hQM (ih hs)
    exact this B fun Q hQ => by
      obtain ⟨hQN, hQM⟩ := Finset.mem_filter.mp hQ
      obtain ⟨hQm, hQi, _⟩ := mem_irredOfDegree.mp hQN
      exact ⟨hQm, hQi, hQM⟩
  have hdeg := natDegree_le_of_dvd hprod_dvd hMm.ne_zero
  rw [natDegree_prod_of_monic B _ fun Q hQ => (hBm Q hQ).1,
    Finset.sum_congr rfl fun Q hQ => (mem_irredOfDegree.mp (Finset.mem_filter.mp hQ).1).2.2,
    Finset.sum_const, smul_eq_mul] at hdeg
  exact (mul_one B.card).symm.trans_le ((Nat.mul_le_mul_left _ hN1).trans hdeg)

private lemma innerSum_isSquare_sub_le
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A)
    {N : ℕ} (hN1 : 1 ≤ N) {M : K[X]} (hMm : M.Monic) :
    |(∑ Q ∈ irredOfDegree K N, (chi Q (M ^ 2) : ℝ)) - (piPoly K N : ℝ)| ≤ (M.natDegree : ℝ) := by
  have hterm : ∀ Q ∈ irredOfDegree K N,
      (chi Q (M ^ 2) : ℝ) = if ¬ Q ∣ M then (1 : ℝ) else 0 := fun Q hQ => by
    obtain ⟨hQm, hQi, _⟩ := mem_irredOfDegree.mp hQ
    rw [chi_sq hRecip hQm hQi hMm]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  have hsplit : (irredOfDegree K N).card =
      ((irredOfDegree K N).filter (fun Q => ¬ Q ∣ M)).card +
        ((irredOfDegree K N).filter (· ∣ M)).card := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun Q => ¬ Q ∣ M)]
    congr 2; ext Q; simp
  have hdiff : (((irredOfDegree K N).filter (fun Q => ¬ Q ∣ M)).card : ℝ) - (piPoly K N : ℝ) =
      -(((irredOfDegree K N).filter (· ∣ M)).card : ℝ) := by
    rw [piPoly, hsplit, Nat.cast_add]; ring
  rw [hdiff, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (card_irred_filter_dvd_le_natDegree hN1 hMm)

private lemma innerSum_not_isSquare_le
    {A : ℝ}
    (hWeil : ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k)
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A)
    {N : ℕ} (hN1 : 1 ≤ N) {G : K[X]} (hGm : G.Monic) (hnsq : ¬ IsSquare G) :
    |∑ Q ∈ irredOfDegree K N, (chi Q G : ℝ)| ≤
      (max A 0 + 2) * (G.natDegree : ℝ) * (Fintype.card K : ℝ) ^ ((N : ℝ) / 2) := by
  set q : ℝ := (Fintype.card K : ℝ)
  set A₀ : ℝ := max A 0 + 2
  have hA₀2 : 2 ≤ A₀ := by dsimp only [A₀]; linarith [le_max_right A 0]
  have hq1 : (1 : ℝ) ≤ q := by linarith [two_le_card_real K]
  obtain ⟨h, g₀, hhm, hg₀m, hg₀s, hdecomp⟩ := exists_monic_sq_mul_squarefree G.natDegree G hGm rfl
  have hdegG : G.natDegree = 2 * h.natDegree + g₀.natDegree := by
    rw [← hdecomp, (hhm.pow 2).natDegree_mul hg₀m, hhm.natDegree_pow]
  have hg₀_pos : 0 < g₀.natDegree := by
    by_contra h0
    push Not at h0
    have hg₀1 : g₀ = 1 := eq_one_of_monic_natDegree_zero hg₀m (Nat.eq_zero_of_le_zero h0)
    rw [hg₀1, mul_one] at hdecomp
    exact hnsq ⟨h, by rw [← hdecomp, sq]⟩
  have hdiff_le : |(∑ Q ∈ irredOfDegree K N, (chi Q G : ℝ)) -
        (∑ Q ∈ irredOfDegree K N, (chi g₀ Q : ℝ))| ≤ (h.natDegree : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ Q ∈ irredOfDegree K N,
        |(chi Q G : ℝ) - (chi g₀ Q : ℝ)| ≤ if Q ∣ h then (1 : ℝ) else 0 := fun Q hQ => by
      obtain ⟨hQm, hQi, _⟩ := mem_irredOfDegree.mp hQ
      rw [← hdecomp, chi_mul Q (hhm.pow 2).ne_zero hg₀m.ne_zero,
        chi_sq hRecip hQm hQi hhm, hRecip Q g₀ hQm hg₀m]
      by_cases hQh : Q ∣ h
      · rw [if_pos hQh, if_neg (not_not.mpr hQh)]
        simp only [zero_mul, Int.cast_zero, zero_sub, abs_neg]
        exact abs_chi_le_one g₀ Q
      · rw [if_neg hQh, if_pos hQh]
        simp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_boole]
    exact Nat.cast_le.mpr (card_irred_filter_dvd_le_natDegree hN1 hhm)
  have hg₀_bd : |∑ Q ∈ irredOfDegree K N, (chi g₀ Q : ℝ)| ≤
      A₀ * (g₀.natDegree : ℝ) * q ^ ((N : ℝ) / 2) := by
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    exact (abs_sum_irredOfDegree_chi_le hWeil hg₀m hg₀s hg₀_pos hN1).trans
      (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hN1_r) (by positivity))
  have hqN_ge1 : 1 ≤ q ^ ((N : ℝ) / 2) := Real.one_le_rpow hq1 (by positivity)
  have hdeg_ineq : (h.natDegree : ℝ) + A₀ * (g₀.natDegree : ℝ) * q ^ ((N : ℝ) / 2) ≤
      A₀ * (G.natDegree : ℝ) * q ^ ((N : ℝ) / 2) := by
    have hh_le : (h.natDegree : ℝ) ≤ 2 * A₀ * (h.natDegree : ℝ) * q ^ ((N : ℝ) / 2) := by
      have h1 : (1 : ℝ) ≤ 2 * A₀ * q ^ ((N : ℝ) / 2) := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) h.natDegree]
    rw [hdegG]; push_cast; linarith
  have htri : |∑ Q ∈ irredOfDegree K N, (chi Q G : ℝ)| ≤
      |(∑ Q ∈ irredOfDegree K N, (chi Q G : ℝ)) - (∑ Q ∈ irredOfDegree K N, (chi g₀ Q : ℝ))| +
        |∑ Q ∈ irredOfDegree K N, (chi g₀ Q : ℝ)| := by
    have := abs_add_le ((∑ Q ∈ irredOfDegree K N, (chi Q G : ℝ)) -
      (∑ Q ∈ irredOfDegree K N, (chi g₀ Q : ℝ))) (∑ Q ∈ irredOfDegree K N, (chi g₀ Q : ℝ))
    simpa using this
  exact htri.trans ((add_le_add hdiff_le hg₀_bd).trans hdeg_ineq)

end FactorizationAndInnerSums

section OmegaPrimesAndMoment

variable {K : Type} [Field K] [Fintype K]

private noncomputable def prescribedSignIrreds (K : Type) [Field K] [Fintype K]
    (N m : ℕ) (δ : K[X] → ℤ) : Finset K[X] :=
  (irredOfDegree K N).filter fun Q =>
    ∀ P ∈ irredsUpTo K m, chi Q P = δ P

private lemma mem_prescribedSignIrreds {N m : ℕ} {δ : K[X] → ℤ} {Q : K[X]} :
    Q ∈ prescribedSignIrreds K N m δ ↔
      Q ∈ irredOfDegree K N ∧ ∀ P ∈ irredsUpTo K m, chi Q P = δ P := by
  simp [prescribedSignIrreds]

private lemma natDegree_prod_irredsUpTo (K : Type) [Field K] [Fintype K] (m : ℕ) :
    (∏ P ∈ irredsUpTo K m, P).natDegree = ∑ j ∈ Finset.Icc 1 m, j * piPoly K j := by
  rw [natDegree_prod_of_monic _ _ fun P hP => (mem_irredsUpTo.mp hP).1,
    irredsUpTo, Finset.sum_biUnion fun d₁ _ d₂ _ hne =>
      pairwiseDisjoint_irredOfDegree K trivial trivial hne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun P hP => (mem_irredOfDegree.mp hP).2.2,
    Finset.sum_const, smul_eq_mul, mul_comm, piPoly]

private lemma natDegree_prod_irredsUpTo_le_two_mul (K : Type) [Field K] [Fintype K] (m : ℕ) :
    ((∏ P ∈ irredsUpTo K m, P).natDegree : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ m := by
  have hsum_nat : (∏ P ∈ irredsUpTo K m, P).natDegree ≤
      ∑ j ∈ Finset.Icc 1 m, Fintype.card K ^ j := by
    rw [natDegree_prod_irredsUpTo]
    exact Finset.sum_le_sum fun j hj => nat_mul_piPoly_le K (Finset.mem_Icc.mp hj).1
  have hsum_r : ((∏ P ∈ irredsUpTo K m, P).natDegree : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 m, (Fintype.card K : ℝ) ^ j := by exact_mod_cast hsum_nat
  exact hsum_r.trans ((sum_Icc_pow_le_zetaA2 K m).trans
    (mul_le_mul_of_nonneg_right (zetaA2_le_two K) (by positivity)))

private lemma card_le_natDegree_prod_irredsUpTo {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card K ≤ (∏ P ∈ irredsUpTo K m, P).natDegree := by
  rw [natDegree_prod_irredsUpTo, ← piPoly_one K, ← one_mul (piPoly K 1)]
  exact Finset.single_le_sum (f := fun j => j * piPoly K j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)

private lemma abs_prod_δ_eq_one {m : ℕ} {δ : K[X] → ℤ}
    (hδ : ∀ P ∈ irredsUpTo K m, δ P = 1 ∨ δ P = -1)
    {T : Finset K[X]} (hT : T ∈ (irredsUpTo K m).powerset) :
    |(∏ P ∈ T, (δ P : ℝ))| = 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun P hP => ?_
  rcases hδ P (Finset.mem_powerset.mp hT hP) with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num

private lemma keyOmega_indicator {N m : ℕ} (hmN : m < N) {δ : K[X] → ℤ}
    (hδ : ∀ P ∈ irredsUpTo K m, δ P = 1 ∨ δ P = -1)
    {Q : K[X]} (hQ : Q ∈ irredOfDegree K N) :
    (∑ T ∈ (irredsUpTo K m).powerset,
        (∏ P ∈ T, (δ P : ℝ)) * (chi Q (∏ P ∈ T, P) : ℝ) =
      ∏ P ∈ irredsUpTo K m, (1 + (δ P : ℝ) * (chi Q P : ℝ))) ∧
    (∏ P ∈ irredsUpTo K m, (1 + (δ P : ℝ) * (chi Q P : ℝ)) =
      if Q ∈ prescribedSignIrreds K N m δ then (2 : ℝ) ^ PiPoly K m else 0) := by
  let S := irredsUpTo K m
  refine ⟨?_, ?_⟩
  · rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT0 : ∀ P ∈ T, P ≠ 0 := fun P hP =>
      (mem_irredsUpTo.mp (Finset.mem_powerset.mp hT hP)).1.ne_zero
    rw [Finset.prod_mul_distrib, chi_prod Q T hT0, Int.cast_prod]
  · obtain ⟨hQm, hQi, hQdeg⟩ := mem_irredOfDegree.mp hQ
    have hval_pm : ∀ P ∈ S, chi Q P = 1 ∨ chi Q P = -1 := fun P hP => by
      obtain ⟨hPm, hPi, _, hPm_le⟩ := mem_irredsUpTo.mp hP
      have hne : P ≠ Q := fun heq => by rw [heq, hQdeg] at hPm_le; omega
      exact chi_irred_pm_one hQm hQi hPm hPi hne
    by_cases hmem : Q ∈ prescribedSignIrreds K N m δ
    · rw [if_pos hmem]
      have hall := (mem_prescribedSignIrreds.mp hmem).2
      have htwo : ∀ P ∈ S, 1 + (δ P : ℝ) * (chi Q P : ℝ) = 2 := fun P hP => by
        rw [hall P hP]
        rcases hδ P hP with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
      rw [Finset.prod_congr rfl htwo, Finset.prod_const, card_irredsUpTo]
    · rw [if_neg hmem]
      have hnot : ¬ ∀ P ∈ S, chi Q P = δ P := fun hall =>
        hmem (mem_prescribedSignIrreds.mpr ⟨hQ, hall⟩)
      push Not at hnot
      obtain ⟨P, hPS, hPne⟩ := hnot
      refine Finset.prod_eq_zero hPS ?_
      rcases hδ P hPS with h1 | hm1 <;> rcases hval_pm P hPS with hv1 | hvm1
      · exact absurd (hv1.trans h1.symm) hPne
      · rw [h1, hvm1]; norm_num
      · rw [hm1, hv1]; norm_num
      · exact absurd (hvm1.trans hm1.symm) hPne

private lemma card_prescribedSignIrreds_sub_piPoly_le
    {A : ℝ}
    (hWeil : ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k)
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A)
    {N m : ℕ} (hmN : m < N) {δ : K[X] → ℤ}
    (hδ : ∀ P ∈ irredsUpTo K m, δ P = 1 ∨ δ P = -1) :
    |((prescribedSignIrreds K N m δ).card : ℝ) -
        (piPoly K N : ℝ) / (2 : ℝ) ^ PiPoly K m| ≤
      2 * (max A 0 + 2) * (Fintype.card K : ℝ) ^ ((N : ℝ) / 2 + (m : ℝ)) := by
  set q : ℝ := (Fintype.card K : ℝ)
  set A₀ : ℝ := max A 0 + 2
  have hq0 : 0 < q := by linarith [two_le_card_real K]
  have hN1 : 1 ≤ N := by omega
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  let Pset := (irredsUpTo K m).powerset
  have h_empty_mem : (∅ : Finset K[X]) ∈ Pset := Finset.empty_mem_powerset _
  have hsum_ind : ((prescribedSignIrreds K N m δ).card : ℝ) * (2 : ℝ) ^ PiPoly K m =
      (piPoly K N : ℝ) +
        ∑ T ∈ Pset.erase ∅, (∏ P ∈ T, (δ P : ℝ)) *
          ∑ Q ∈ irredOfDegree K N, (chi Q (∏ P ∈ T, P) : ℝ) := by
    have hQ_eq : ∀ Q ∈ irredOfDegree K N,
        (if Q ∈ prescribedSignIrreds K N m δ then (2 : ℝ) ^ PiPoly K m else 0) =
          ∑ T ∈ Pset, (∏ P ∈ T, (δ P : ℝ)) * (chi Q (∏ P ∈ T, P) : ℝ) :=
      fun Q hQ => ((keyOmega_indicator hmN hδ hQ).1.trans (keyOmega_indicator hmN hδ hQ).2).symm
    have hfilt : (irredOfDegree K N).filter (· ∈ prescribedSignIrreds K N m δ) =
        prescribedSignIrreds K N m δ := by
      ext Q; simp [mem_prescribedSignIrreds]
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← hfilt, Finset.sum_filter,
      Finset.sum_congr rfl hQ_eq, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ h_empty_mem]
    simp [chi_one, piPoly]
  have hterm_bd : ∀ T ∈ Pset.erase ∅,
      |(∏ P ∈ T, (δ P : ℝ)) * ∑ Q ∈ irredOfDegree K N, (chi Q (∏ P ∈ T, P) : ℝ)| ≤
        2 * A₀ * q ^ ((N : ℝ) / 2 + (m : ℝ)) := fun T hT => by
    obtain ⟨hT_ne, hT_mem⟩ := Finset.mem_erase.mp hT
    have hTsub : T ⊆ irredsUpTo K m := Finset.mem_powerset.mp hT_mem
    have hT_props : ∀ P ∈ T, P.Monic ∧ Irreducible P := fun P hP =>
      ⟨(mem_irredsUpTo.mp (hTsub hP)).1, (mem_irredsUpTo.mp (hTsub hP)).2.1⟩
    set f := ∏ P ∈ T, P
    have hfm : f.Monic := monic_prod_of_monic T _ fun P hP => (hT_props P hP).1
    have hfs : Squarefree f := squarefree_prod_of_monic_irred T hT_props
    obtain ⟨P₀, hP₀T⟩ := Finset.nonempty_iff_ne_empty.mpr hT_ne
    have hf_pos : 0 < f.natDegree := by
      rw [natDegree_prod_of_monic T _ fun P hP => (hT_props P hP).1]
      have hP₀_pos : 0 < P₀.natDegree := (hT_props P₀ hP₀T).2.natDegree_pos
      exact lt_of_lt_of_le hP₀_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hP₀T)
    have hf_deg_le : (f.natDegree : ℝ) ≤ 2 * q ^ m := by
      have hdvd : f ∣ ∏ P ∈ irredsUpTo K m, P :=
        ⟨∏ P ∈ irredsUpTo K m \ T, P, by rw [← Finset.prod_sdiff hTsub, mul_comm]⟩
      have hPm : (∏ P ∈ irredsUpTo K m, P).Monic :=
        monic_prod_of_monic _ _ fun P hP => (mem_irredsUpTo.mp hP).1
      exact (Nat.cast_le.mpr (natDegree_le_of_dvd hdvd hPm.ne_zero)).trans
        (natDegree_prod_irredsUpTo_le_two_mul K m)
    have hcomm : ∑ Q ∈ irredOfDegree K N, (chi Q f : ℝ) =
        ∑ Q ∈ irredOfDegree K N, (chi f Q : ℝ) :=
      Finset.sum_congr rfl fun Q hQ => by
        rw [hRecip Q f (mem_irredOfDegree.mp hQ).1 hfm]
    rw [abs_mul, abs_prod_δ_eq_one hδ hT_mem, one_mul, hcomm]
    calc |∑ Q ∈ irredOfDegree K N, (chi f Q : ℝ)|
        ≤ A₀ * (f.natDegree : ℝ) * (q ^ ((N : ℝ) / 2) / (N : ℝ)) :=
          abs_sum_irredOfDegree_chi_le hWeil hfm hfs hf_pos hN1
      _ ≤ A₀ * (2 * q ^ m) * (q ^ ((N : ℝ) / 2) / 1) := by
          have hA₀_nn : 0 ≤ A₀ := by dsimp only [A₀]; linarith [le_max_right A 0]
          gcongr
      _ = 2 * A₀ * q ^ ((N : ℝ) / 2 + (m : ℝ)) := by
          rw [div_one, Real.rpow_add hq0, Real.rpow_natCast]; ring
  have herr_bd : |((prescribedSignIrreds K N m δ).card : ℝ) * (2 : ℝ) ^ PiPoly K m -
        (piPoly K N : ℝ)| ≤
      (2 : ℝ) ^ PiPoly K m * (2 * A₀ * q ^ ((N : ℝ) / 2 + (m : ℝ))) := by
    rw [hsum_ind, add_sub_cancel_left]
    have hcard_le : ((Pset.erase ∅).card : ℝ) ≤ (2 : ℝ) ^ PiPoly K m := by
      have h1 : (Pset.erase ∅).card ≤ Pset.card := Finset.card_erase_le
      have h2 : Pset.card = 2 ^ PiPoly K m := by
        rw [Finset.card_powerset, card_irredsUpTo]
      rw [h2] at h1
      exact_mod_cast h1
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_bd).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hA₀_nn : 0 ≤ A₀ := by dsimp only [A₀]; linarith [le_max_right A 0]
    gcongr
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ PiPoly K m := by positivity
  have hreal_id : ((prescribedSignIrreds K N m δ).card : ℝ) * (2 : ℝ) ^ PiPoly K m -
        (piPoly K N : ℝ) =
      (((prescribedSignIrreds K N m δ).card : ℝ) -
        (piPoly K N : ℝ) / (2 : ℝ) ^ PiPoly K m) * (2 : ℝ) ^ PiPoly K m := by
    field_simp [h2pos.ne']
  rw [hreal_id, abs_mul, abs_of_pos h2pos] at herr_bd
  nlinarith

private lemma sum_monicPolysUpTo_inv_pow (K : Type) [Field K] [Fintype K] (A : ℕ) :
    ∑ F ∈ monicPolysUpTo K A, (1 : ℝ) / (Fintype.card K : ℝ) ^ F.natDegree = (A : ℝ) + 1 := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq0 : q ≠ 0 := by linarith [two_le_card_real K]
  rw [monicPolysUpTo, Finset.sum_biUnion fun k₁ _ k₂ _ hne =>
    pairwiseDisjoint_monicOfDegree K trivial trivial hne]
  have hslice : ∀ k ∈ Finset.range (A + 1),
      ∑ F ∈ monicOfDegree K k, (1 : ℝ) / q ^ F.natDegree = 1 := fun k _ => by
    have hterm : ∀ F ∈ monicOfDegree K k, (1 : ℝ) / q ^ F.natDegree = 1 / q ^ k :=
      fun F hF => by rw [(mem_monicOfDegree.mp hF).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_monicOfDegree, nsmul_eq_mul,
      Nat.cast_pow, mul_one_div_cancel (pow_ne_zero k hq0)]
  rw [Finset.sum_congr rfl hslice, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast; ring

private lemma sum_monicPolysUpTo_inv_pow_sq_eq (K : Type) [Field K] [Fintype K] (M : ℕ) :
    ∑ h ∈ monicPolysUpTo K M, (1 : ℝ) / ((Fintype.card K : ℝ) ^ h.natDegree) ^ 2 =
      ∑ k ∈ Finset.range (M + 1), ((Fintype.card K : ℝ)⁻¹) ^ k := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq0 : 0 < q := by linarith [two_le_card_real K]
  rw [monicPolysUpTo, Finset.sum_biUnion fun k₁ _ k₂ _ hne =>
    pairwiseDisjoint_monicOfDegree K trivial trivial hne]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hterm : ∀ h ∈ monicOfDegree K k, (1 : ℝ) / (q ^ h.natDegree) ^ 2 = 1 / (q ^ k) ^ 2 :=
    fun h hh => by rw [(mem_monicOfDegree.mp hh).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_monicOfDegree, nsmul_eq_mul,
    Nat.cast_pow, sq, mul_one_div, div_mul_cancel_left₀ (pow_ne_zero k hq0.ne'), inv_pow]

private lemma sum_monicPolysUpTo_inv_pow_sq_sub (K : Type) [Field K] [Fintype K] (M : ℕ) :
    |(∑ h ∈ monicPolysUpTo K M, (1 : ℝ) / ((Fintype.card K : ℝ) ^ h.natDegree) ^ 2) - zetaA2 K| ≤
      2 * ((Fintype.card K : ℝ)⁻¹) ^ (M + 1) := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_real K
  have h1q : 1 - q⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ (by linarith : 1 < q)]
  have hgeom_id : zetaA2 K - ∑ k ∈ Finset.range (M + 1), (q⁻¹) ^ k =
      zetaA2 K * (q⁻¹) ^ (M + 1) := by
    have hmul : (1 - q⁻¹) * ∑ k ∈ Finset.range (M + 1), (q⁻¹) ^ k = 1 - (q⁻¹) ^ (M + 1) := by
      simpa [mul_comm] using geom_sum_mul_neg (q⁻¹) (M + 1)
    rw [zetaA2]
    calc (1 - q⁻¹)⁻¹ - ∑ k ∈ Finset.range (M + 1), (q⁻¹) ^ k
        = (1 - q⁻¹)⁻¹ * (1 - (1 - q⁻¹) * ∑ k ∈ Finset.range (M + 1), (q⁻¹) ^ k) := by
            rw [mul_sub, mul_one, inv_mul_cancel_left₀ h1q]
      _ = (1 - q⁻¹)⁻¹ * (q⁻¹) ^ (M + 1) := by rw [hmul]; ring
  rw [sum_monicPolysUpTo_inv_pow_sq_eq, abs_sub_comm, hgeom_id,
    abs_of_nonneg (mul_nonneg (zero_le_one.trans (one_lt_zetaA2 K).le) (by positivity))]
  exact mul_le_mul_of_nonneg_right (zetaA2_le_two K) (by positivity)

private lemma omega_sum_swap_eq (hq : Fintype.card K % 4 = 1)
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A)
    {N m A : ℕ} (hmN : m < N) (hNA : N ≤ A) {δ : K[X] → ℤ}
    (hδ : ∀ P ∈ irredsUpTo K m, δ P = 1 ∨ δ P = -1) :
    ∑ Q ∈ prescribedSignIrreds K N m δ, L1 Q =
      ((2 : ℝ) ^ PiPoly K m)⁻¹ *
        ∑ T ∈ (irredsUpTo K m).powerset, (∏ P ∈ T, (δ P : ℝ)) *
          ∑ F ∈ monicPolysUpTo K A, ((1 : ℝ) / (Fintype.card K : ℝ) ^ F.natDegree) *
            ∑ Q ∈ irredOfDegree K N, (chi Q (F * ∏ P ∈ T, P) : ℝ) := by
  have h2ne : ((2 : ℝ) ^ PiPoly K m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hQ_term : ∀ Q ∈ irredOfDegree K N,
      (if Q ∈ prescribedSignIrreds K N m δ then L1 Q else 0) = ((2 : ℝ) ^ PiPoly K m)⁻¹ *
        ((∑ T ∈ (irredsUpTo K m).powerset,
            (∏ P ∈ T, (δ P : ℝ)) * (chi Q (∏ P ∈ T, P) : ℝ)) *
          ∑ F ∈ monicPolysUpTo K A, (chi Q F : ℝ) / (Fintype.card K : ℝ) ^ F.natDegree) :=
    fun Q hQ => by
      obtain ⟨h1, h2⟩ := keyOmega_indicator hmN hδ hQ
      rw [h1.trans h2, ← L1_eq_sum_monicPolysUpTo hq hRecip hNA hQ]
      split_ifs <;> [rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]; rw [zero_mul, mul_zero]]
  have hfilt : (irredOfDegree K N).filter (· ∈ prescribedSignIrreds K N m δ) =
      prescribedSignIrreds K N m δ := by
    ext Q; simp [mem_prescribedSignIrreds]
  rw [← hfilt, Finset.sum_filter, Finset.sum_congr rfl hQ_term, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT_ne0 : (∏ P ∈ T, P) ≠ 0 :=
    (monic_prod_of_monic T _ fun P hP => (mem_irredsUpTo.mp (Finset.mem_powerset.mp hT hP)).1).ne_zero
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F hF => Finset.sum_congr rfl fun Q _ => ?_
  have hF_ne0 : F ≠ 0 := (mem_monicPolysUpTo.mp hF).1.ne_zero
  rw [chi_mul Q hF_ne0 hT_ne0, Int.cast_mul]
  ring

private lemma omega_ideal_sum_eq (hq : Fintype.card K % 4 = 1) {N m A : ℕ}
    (hA : ∀ T ∈ (irredsUpTo K m).powerset, (∏ P ∈ T, P).natDegree ≤ A) (δ : K[X] → ℤ) :
    ((2 : ℝ) ^ PiPoly K m)⁻¹ *
        ∑ T ∈ (irredsUpTo K m).powerset, (∏ P ∈ T, (δ P : ℝ)) *
          ∑ F ∈ monicPolysUpTo K A, ((1 : ℝ) / (Fintype.card K : ℝ) ^ F.natDegree) *
            (if IsSquare (F * ∏ P ∈ T, P) then (piPoly K N : ℝ) else 0) =
      ((piPoly K N : ℝ) / (2 : ℝ) ^ PiPoly K m) *
        ∑ T ∈ (irredsUpTo K m).powerset,
          ((∏ P ∈ T, (δ P : ℝ)) / (Fintype.card K : ℝ) ^ (∏ P ∈ T, P).natDegree) *
            ∑ h ∈ monicPolysUpTo K ((A - (∏ P ∈ T, P).natDegree) / 2),
              (1 : ℝ) / ((Fintype.card K : ℝ) ^ h.natDegree) ^ 2 := by
  have hbij_T : ∀ T ∈ (irredsUpTo K m).powerset,
      ∑ F ∈ monicPolysUpTo K A, ((1 : ℝ) / (Fintype.card K : ℝ) ^ F.natDegree) *
          (if IsSquare (F * ∏ P ∈ T, P) then (piPoly K N : ℝ) else 0) =
        (piPoly K N : ℝ) * ((1 / (Fintype.card K : ℝ) ^ (∏ P ∈ T, P).natDegree) *
          ∑ h ∈ monicPolysUpTo K ((A - (∏ P ∈ T, P).natDegree) / 2),
            (1 : ℝ) / ((Fintype.card K : ℝ) ^ h.natDegree) ^ 2) := fun T hT => by
    have hT_props : ∀ P ∈ T, P.Monic ∧ Irreducible P := fun P hP =>
      ⟨(mem_irredsUpTo.mp (Finset.mem_powerset.mp hT hP)).1,
        (mem_irredsUpTo.mp (Finset.mem_powerset.mp hT hP)).2.1⟩
    set f := ∏ P ∈ T, P
    have hfm : f.Monic := monic_prod_of_monic T _ fun P hP => (hT_props P hP).1
    have hf_leA : f.natDegree ≤ A := hA T hT
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
    rw [← mul_assoc, Finset.mul_sum]
    refine (Finset.sum_bij (fun h _ => f * h ^ 2) ?_ ?_ ?_ ?_).symm
    · intro h hh
      obtain ⟨hhm, hhdeg⟩ := mem_monicPolysUpTo.mp hh
      exact Finset.mem_filter.mpr ⟨mem_monicPolysUpTo.mpr ⟨hfm.mul (hhm.pow 2), by
        rw [hfm.natDegree_mul (hhm.pow 2), hhm.natDegree_pow]; omega⟩, ⟨f * h, by ring⟩⟩
    · intro h₁ hh₁ h₂ hh₂ heq
      exact monic_sq_unique hq (mem_monicPolysUpTo.mp hh₁).1 (mem_monicPolysUpTo.mp hh₂).1
        (mul_left_cancel₀ hfm.ne_zero heq)
    · intro F hF
      obtain ⟨hF_mem, hsq⟩ := Finset.mem_filter.mp hF
      obtain ⟨hFm, hFA⟩ := mem_monicPolysUpTo.mp hF_mem
      obtain ⟨h, hhm, rfl⟩ := (isSquare_mul_prod_iff hT_props hFm).mp hsq
      rw [hfm.natDegree_mul (hhm.pow 2), hhm.natDegree_pow] at hFA
      exact ⟨h, mem_monicPolysUpTo.mpr ⟨hhm, by omega⟩, rfl⟩
    · intro h hh
      obtain ⟨hhm, _⟩ := mem_monicPolysUpTo.mp hh
      rw [hfm.natDegree_mul (hhm.pow 2), hhm.natDegree_pow, pow_add, pow_mul']
      ring
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [hbij_T T hT]
  ring

private lemma omega_sum_L1 (hq : Fintype.card K % 4 = 1)
    {A : ℝ}
    (hWeil : ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k)
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A)
    {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) {δ : K[X] → ℤ}
    (hδ : ∀ P ∈ irredsUpTo K m, δ P = 1 ∨ δ P = -1) :
    |(∑ Q ∈ prescribedSignIrreds K N m δ, L1 Q) -
        zetaA2 K * ((piPoly K N : ℝ) / (2 : ℝ) ^ PiPoly K m) *
          ∏ P ∈ irredsUpTo K m, (1 + (δ P : ℝ) / (Fintype.card K : ℝ) ^ P.natDegree)| ≤
      65 * (max A 0 + 2) * (N : ℝ) ^ 2 * (Fintype.card K : ℝ) ^ ((N : ℝ) / 2 + 2 * (m : ℝ)) := by
  set q : ℝ := (Fintype.card K : ℝ)
  set A₀ : ℝ := max A 0 + 2
  have hA₀2 : 2 ≤ A₀ := by dsimp only [A₀]; linarith [le_max_right A 0]
  have hq0 : 0 < q := by linarith [two_le_card_real K]
  have hN1 : 1 ≤ N := by omega
  let degP := (∏ P ∈ irredsUpTo K m, P).natDegree
  have hdegP_ge5 : 5 ≤ degP :=
    (five_le_card hq).trans (card_le_natDegree_prod_irredsUpTo hm1)
  let Acut : ℕ := 2 * N * degP
  have hNA : N ≤ Acut := by dsimp only [Acut]; nlinarith
  have hA1 : 1 ≤ Acut := by omega
  let Pset := (irredsUpTo K m).powerset
  let Fset := monicPolysUpTo K Acut
  let inner (G : K[X]) : ℝ := ∑ Q ∈ irredOfDegree K N, (chi Q G : ℝ)
  let ideal (G : K[X]) : ℝ := if IsSquare G then (piPoly K N : ℝ) else 0
  have hPm_all : (∏ P ∈ irredsUpTo K m, P).Monic :=
    monic_prod_of_monic _ _ fun P hP => (mem_irredsUpTo.mp hP).1
  have hT_deg_le_degP : ∀ T ∈ Pset, (∏ P ∈ T, P).natDegree ≤ degP := fun T hT => by
    have hTsub : T ⊆ irredsUpTo K m := Finset.mem_powerset.mp hT
    have hdvd : (∏ P ∈ T, P) ∣ ∏ P ∈ irredsUpTo K m, P :=
      ⟨∏ P ∈ irredsUpTo K m \ T, P, by rw [← Finset.prod_sdiff hTsub, mul_comm]⟩
    exact natDegree_le_of_dvd hdvd hPm_all.ne_zero
  have hf_leA_all : ∀ T ∈ Pset, (∏ P ∈ T, P).natDegree ≤ Acut := fun T hT =>
    (hT_deg_le_degP T hT).trans (by dsimp only [Acut]; nlinarith)
  have hpt_bd : ∀ T ∈ Pset, ∀ F ∈ Fset,
      |inner (F * ∏ P ∈ T, P) - ideal (F * ∏ P ∈ T, P)| ≤
        2 * A₀ * (Acut : ℝ) * q ^ ((N : ℝ) / 2) := fun T hT F hF => by
    have hT_props : ∀ P ∈ T, P.Monic ∧ Irreducible P := fun P hP =>
      ⟨(mem_irredsUpTo.mp (Finset.mem_powerset.mp hT hP)).1,
        (mem_irredsUpTo.mp (Finset.mem_powerset.mp hT hP)).2.1⟩
    set f := ∏ P ∈ T, P
    have hfm : f.Monic := monic_prod_of_monic T _ fun P hP => (hT_props P hP).1
    obtain ⟨hFm, hFA⟩ := mem_monicPolysUpTo.mp hF
    have hqN_ge1 : 1 ≤ q ^ ((N : ℝ) / 2) :=
      Real.one_le_rpow (by linarith [two_le_card_real K]) (by positivity)
    dsimp only [ideal]
    by_cases hsq : IsSquare (F * f)
    · rw [if_pos hsq]
      obtain ⟨h, hhm, rfl⟩ := (isSquare_mul_prod_iff hT_props hFm).mp hsq
      have hdeg_fh : (f * h).natDegree ≤ Acut := by
        rw [hfm.natDegree_mul hhm]
        rw [hfm.natDegree_mul (hhm.pow 2), hhm.natDegree_pow] at hFA
        omega
      have heq_sq : f * h ^ 2 * f = (f * h) ^ 2 := by ring
      dsimp only [inner]; rw [heq_sq]
      have hAr_nn : (0 : ℝ) ≤ (Acut : ℝ) := Nat.cast_nonneg Acut
      have h1 : (Acut : ℝ) ≤ 2 * A₀ * (Acut : ℝ) * q ^ ((N : ℝ) / 2) := by
        have hcoef : (1 : ℝ) ≤ 2 * A₀ * q ^ ((N : ℝ) / 2) := by nlinarith
        nlinarith
      exact (innerSum_isSquare_sub_le hRecip hN1 (hfm.mul hhm)).trans
        ((Nat.cast_le.mpr hdeg_fh).trans h1)
    · rw [if_neg hsq, sub_zero]
      have hdeg_Ff : (F * f).natDegree ≤ 2 * Acut := by
        rw [hFm.natDegree_mul hfm]
        have hfA : f.natDegree ≤ Acut := hf_leA_all T hT
        omega
      have hcast : ((F * f).natDegree : ℝ) ≤ 2 * (Acut : ℝ) := by exact_mod_cast hdeg_Ff
      have hnsq_bd : |inner (F * f)| ≤ A₀ * ((F * f).natDegree : ℝ) * q ^ ((N : ℝ) / 2) :=
        innerSum_not_isSquare_le hWeil hRecip hN1 (hFm.mul hfm) hsq
      exact hnsq_bd.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcast (by linarith)) (by positivity)).trans_eq (by ring))
  let truncMain : ℝ := ((piPoly K N : ℝ) / (2 : ℝ) ^ PiPoly K m) *
    ∑ T ∈ Pset, ((∏ P ∈ T, (δ P : ℝ)) / q ^ (∏ P ∈ T, P).natDegree) *
      ∑ h ∈ monicPolysUpTo K ((Acut - (∏ P ∈ T, P).natDegree) / 2), (1 : ℝ) / (q ^ h.natDegree) ^ 2
  have hP_card : (Pset.card : ℝ) = (2 : ℝ) ^ PiPoly K m := by
    have : Pset.card = 2 ^ PiPoly K m := by rw [Finset.card_powerset, card_irredsUpTo]
    exact_mod_cast this
  have herr1 : |(∑ Q ∈ prescribedSignIrreds K N m δ, L1 Q) - truncMain| ≤
      64 * A₀ * (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (m : ℝ)) := by
    dsimp only [truncMain, Pset]
    rw [omega_sum_swap_eq hq hRecip hmN hNA hδ, ← omega_ideal_sum_eq hq hf_leA_all δ,
      ← mul_sub, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ PiPoly K m),
      ← Finset.sum_sub_distrib]
    have hA_le : (Acut : ℝ) ≤ 4 * (N : ℝ) * q ^ m := by
      have hdeg_le := natDegree_prod_irredsUpTo_le_two_mul K m
      dsimp only [Acut, degP]; push_cast; nlinarith
    have hA1_le : (Acut : ℝ) + 1 ≤ 2 * (Acut : ℝ) := by
      have : (1 : ℝ) ≤ (Acut : ℝ) := by exact_mod_cast hA1
      linarith
    have hT_bd : ∀ T ∈ Pset,
        |(∏ P ∈ T, (δ P : ℝ)) * ∑ F ∈ Fset, ((1 : ℝ) / q ^ F.natDegree) * inner (F * ∏ P ∈ T, P) -
          (∏ P ∈ T, (δ P : ℝ)) * ∑ F ∈ Fset, ((1 : ℝ) / q ^ F.natDegree) * ideal (F * ∏ P ∈ T, P)| ≤
          4 * A₀ * (Acut : ℝ) ^ 2 * q ^ ((N : ℝ) / 2) := fun T hT => by
      rw [← mul_sub, abs_mul, abs_prod_δ_eq_one hδ hT, one_mul, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun F =>
        ((1 : ℝ) / q ^ F.natDegree) * (2 * A₀ * (Acut : ℝ) * q ^ ((N : ℝ) / 2))) fun F hF => ?_).trans ?_)
      · rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / q ^ F.natDegree)]
        exact mul_le_mul_of_nonneg_left (hpt_bd T hT F hF) (by positivity)
      · rw [← Finset.sum_mul, sum_monicPolysUpTo_inv_pow]
        exact (mul_le_mul_of_nonneg_right hA1_le (by positivity)).trans_eq (by ring)
    have hsum_T : |∑ T ∈ Pset,
          ((∏ P ∈ T, (δ P : ℝ)) * ∑ F ∈ Fset, ((1 : ℝ) / q ^ F.natDegree) * inner (F * ∏ P ∈ T, P) -
            (∏ P ∈ T, (δ P : ℝ)) * ∑ F ∈ Fset, ((1 : ℝ) / q ^ F.natDegree) * ideal (F * ∏ P ∈ T, P))| ≤
        (2 : ℝ) ^ PiPoly K m * (4 * A₀ * (Acut : ℝ) ^ 2 * q ^ ((N : ℝ) / 2)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum hT_bd).trans_eq <| by
        rw [Finset.sum_const, nsmul_eq_mul, hP_card]
    calc ((2 : ℝ) ^ PiPoly K m)⁻¹ * |∑ T ∈ Pset, _|
        ≤ 4 * A₀ * (Acut : ℝ) ^ 2 * q ^ ((N : ℝ) / 2) :=
          (mul_le_mul_of_nonneg_left hsum_T (by positivity)).trans_eq
            (inv_mul_cancel_left₀ (by positivity) _)
      _ ≤ 4 * A₀ * (4 * (N : ℝ) * q ^ m) ^ 2 * q ^ ((N : ℝ) / 2) := by gcongr
      _ = 64 * A₀ * (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (m : ℝ)) := by
          rw [Real.rpow_add hq0, show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, pow_mul']; ring
  let fullMain : ℝ := zetaA2 K * ((piPoly K N : ℝ) / (2 : ℝ) ^ PiPoly K m) *
    ∏ P ∈ irredsUpTo K m, (1 + (δ P : ℝ) / q ^ P.natDegree)
  have herr2 : |truncMain - fullMain| ≤
      2 * (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (m : ℝ)) := by
    have hprod_sum : ∑ T ∈ Pset, (∏ P ∈ T, (δ P : ℝ)) / q ^ (∏ P ∈ T, P).natDegree =
        ∏ P ∈ irredsUpTo K m, (1 + (δ P : ℝ) / q ^ P.natDegree) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.prod_div_distrib, natDegree_prod_of_monic T _ fun P hP =>
        (mem_irredsUpTo.mp (Finset.mem_powerset.mp hT hP)).1, Finset.prod_pow_eq_pow_sum]
    have hfull_eq : fullMain = ((piPoly K N : ℝ) / (2 : ℝ) ^ PiPoly K m) *
        ∑ T ∈ Pset, ((∏ P ∈ T, (δ P : ℝ)) / q ^ (∏ P ∈ T, P).natDegree) * zetaA2 K := by
      dsimp only [fullMain]
      rw [← hprod_sum, ← Finset.sum_mul]; ring
    rw [hfull_eq]; dsimp only [truncMain]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (piPoly K N : ℝ) / (2 : ℝ) ^ PiPoly K m)]
    have htail_T : ∀ T ∈ Pset,
        |((∏ P ∈ T, (δ P : ℝ)) / q ^ (∏ P ∈ T, P).natDegree) *
            ∑ h ∈ monicPolysUpTo K ((Acut - (∏ P ∈ T, P).natDegree) / 2),
              (1 : ℝ) / (q ^ h.natDegree) ^ 2 -
          ((∏ P ∈ T, (δ P : ℝ)) / q ^ (∏ P ∈ T, P).natDegree) * zetaA2 K| ≤
          2 * (q⁻¹) ^ N := fun T hT => by
      have hf_deg : (∏ P ∈ T, P).natDegree ≤ degP := hT_deg_le_degP T hT
      have h2N : 2 * N + degP ≤ 2 * N * degP := by nlinarith
      have hNH : N ≤ (Acut - (∏ P ∈ T, P).natDegree) / 2 + 1 := by dsimp only [Acut]; omega
      have hq_pow_ge1 : (1 : ℝ) ≤ q ^ (∏ P ∈ T, P).natDegree :=
        one_le_pow₀ (by linarith [two_le_card_real K])
      rw [← mul_sub, abs_mul, abs_div, abs_prod_δ_eq_one hδ hT,
        abs_of_pos (by positivity : (0 : ℝ) < q ^ (∏ P ∈ T, P).natDegree)]
      have h1div : (1 : ℝ) / q ^ (∏ P ∈ T, P).natDegree ≤ 1 :=
        div_le_one_of_le₀ hq_pow_ge1 (by positivity)
      have hpow_le : (q⁻¹) ^ ((Acut - (∏ P ∈ T, P).natDegree) / 2 + 1) ≤ (q⁻¹) ^ N :=
        pow_le_pow_of_le_one (by positivity)
          (inv_le_one_of_one_le₀ (by linarith [two_le_card_real K])) hNH
      exact (mul_le_mul h1div (sum_monicPolysUpTo_inv_pow_sq_sub K _) (abs_nonneg _)
        zero_le_one).trans (by rw [one_mul]; gcongr)
    have hsum_tail : |∑ T ∈ Pset, _| ≤ (2 : ℝ) ^ PiPoly K m * (2 * (q⁻¹) ^ N) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum htail_T).trans_eq <| by
        rw [Finset.sum_const, nsmul_eq_mul, hP_card]
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hpi_le : (piPoly K N : ℝ) ≤ q ^ N :=
      (piPoly_le_pow_div K hN1).trans (div_le_self (by positivity) hN1_r)
    have hN2_ge1 : 1 ≤ (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (m : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1_r)
        (Real.one_le_rpow (by linarith [two_le_card_real K]) (by positivity))
    calc ((piPoly K N : ℝ) / (2 : ℝ) ^ PiPoly K m) * |∑ T ∈ Pset, _|
        ≤ (q ^ N / (2 : ℝ) ^ PiPoly K m) * ((2 : ℝ) ^ PiPoly K m * (2 * (q⁻¹) ^ N)) := by gcongr
      _ = 2 := by
          rw [← mul_assoc (q ^ N / (2 : ℝ) ^ PiPoly K m), div_mul_cancel₀ _ (by positivity),
            ← mul_assoc, mul_comm (q ^ N) 2, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0.ne',
            one_pow, mul_one]
      _ ≤ 2 * (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (m : ℝ)) := by linarith
  have htri : |(∑ Q ∈ prescribedSignIrreds K N m δ, L1 Q) - fullMain| ≤
      |(∑ Q ∈ prescribedSignIrreds K N m δ, L1 Q) - truncMain| + |truncMain - fullMain| :=
    abs_sub_le _ truncMain _
  have h2_le_A₀ : 2 * (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (m : ℝ)) ≤
      A₀ * (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (m : ℝ)) := by gcongr
  linarith

end OmegaPrimesAndMoment

section EulerMertensAndMain

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
private lemma normalizedFactors_finset_prod_pow {S : Finset K[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (e : S → ℕ) :
    UniqueFactorizationMonoid.normalizedFactors (∏ P : S, P.1 ^ e P) =
      ∑ P : S, e P • ({P.1} : Multiset K[X]) := by
  have hprod : ∀ (U : Finset S),
      UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ U, P.1 ^ e P) =
        ∑ P ∈ U, e P • ({P.1} : Multiset K[X]) := fun U => by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert P s hPs ih =>
      have hP0 : P.1 ^ e P ≠ 0 := pow_ne_zero _ (hS P.1 P.2).1.ne_zero
      have hs0 : (∏ Q ∈ s, Q.1 ^ e Q) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun Q _ => pow_ne_zero _ (hS Q.1 Q.2).1.ne_zero
      rw [Finset.prod_insert hPs, Finset.sum_insert hPs,
        UniqueFactorizationMonoid.normalizedFactors_mul hP0 hs0, ih,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible (hS P.1 P.2).2,
        (hS P.1 P.2).1.normalize_eq_self]
  exact hprod Finset.univ

private lemma one_le_zetaA2_mul_prod_one_sub_inv_sq (K : Type) [Field K] [Fintype K] (m : ℕ) :
    1 ≤ zetaA2 K * ∏ P ∈ irredsUpTo K m, (1 - ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹ ^ 2) := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_real K
  have hq0 : 0 < q := by linarith
  let S := irredsUpTo K m
  have hS : ∀ P ∈ S, P.Monic ∧ Irreducible P := fun P hP =>
    ⟨(mem_irredsUpTo.mp hP).1, (mem_irredsUpTo.mp hP).2.1⟩
  have hx_lt1 : ∀ P ∈ S, ((q ^ P.natDegree)⁻¹ ^ 2) < 1 := fun P hP => by
    have hdeg1 : 1 ≤ P.natDegree := (mem_irredsUpTo.mp hP).2.2.1
    have hqp : (2 : ℝ) ≤ q ^ P.natDegree :=
      (pow_one (2 : ℝ)).symm.le.trans ((pow_le_pow_right₀ (by norm_num) hdeg1).trans
        (pow_le_pow_left₀ (by norm_num) hq2 P.natDegree))
    have hinv : (q ^ P.natDegree)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ q ^ P.natDegree)]
  let F : ℕ → ℝ := fun R =>
    ∏ P ∈ S, ∑ r ∈ Finset.range (R + 1), (((q ^ P.natDegree)⁻¹ ^ 2) ^ r)
  have hlim : Tendsto F atTop (𝓝 (∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹ ^ 2)⁻¹)) := by
    refine tendsto_finsetProd S fun P hP => ?_
    set x := (q ^ P.natDegree)⁻¹ ^ 2
    have hx_nn : 0 ≤ x := sq_nonneg _
    have hx1 : x < 1 := hx_lt1 P hP
    have h1x : 1 - x ≠ 0 := by linarith
    have heq : (fun R : ℕ => ∑ r ∈ Finset.range (R + 1), x ^ r) =
        fun R : ℕ => (1 - x ^ (R + 1)) / (1 - x) := by
      ext R
      rw [geom_sum_eq hx1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    rw [heq, show (1 - x)⁻¹ = (1 - 0) / (1 - x) by ring]
    refine Filter.Tendsto.div_const ?_ (1 - x)
    refine tendsto_const_nhds.sub ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hx_nn hx1).comp (tendsto_add_atTop_nat 1)
  have hle_zeta : ∀ R : ℕ, F R ≤ zetaA2 K := fun R => by
    let M : ℕ := R * ∑ P ∈ S, P.natDegree
    let g : (S → Fin (R + 1)) → K[X] := fun e => ∏ P : S, P.1 ^ (e P : ℕ)
    have hg_mem : ∀ e : S → Fin (R + 1), g e ∈ monicPolysUpTo K M := fun e => by
      have hm_e : (g e).Monic :=
        monic_prod_of_monic _ _ fun P _ => (hS P.1 P.2).1.pow _
      have hd_e : (g e).natDegree = ∑ P : S, (e P : ℕ) * P.1.natDegree := by
        rw [natDegree_prod_of_monic _ _ fun P _ => (hS P.1 P.2).1.pow _]
        refine Finset.sum_congr rfl fun P _ => (hS P.1 P.2).1.natDegree_pow _
      refine mem_monicPolysUpTo.mpr ⟨hm_e, ?_⟩
      rw [hd_e]
      calc ∑ P : S, (e P : ℕ) * P.1.natDegree
          ≤ ∑ P : S, R * P.1.natDegree := Finset.sum_le_sum fun P _ =>
            Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (e P).2)
        _ = R * ∑ P : S, P.1.natDegree := (Finset.mul_sum _ _ _).symm
        _ = M := by dsimp only [M]; rw [Finset.sum_coe_sort]
    have hg_inj : Function.Injective g := fun e₁ e₂ heq => by
      funext P₀
      have hnf := congrArg UniqueFactorizationMonoid.normalizedFactors heq
      rw [normalizedFactors_finset_prod_pow hS (fun P => (e₁ P : ℕ)),
        normalizedFactors_finset_prod_pow hS (fun P => (e₂ P : ℕ))] at hnf
      have hcnt := congrArg (Multiset.count P₀.1) hnf
      simp only [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton] at hcnt
      have heval : ∀ e : S → Fin (R + 1),
          (∑ P : S, (e P : ℕ) * if P₀.1 = P.1 then 1 else 0) = (e P₀ : ℕ) := fun e => by
        rw [Finset.sum_eq_single P₀]
        · simp
        · intro P _ hne
          have hval : P₀.1 ≠ P.1 := fun h => hne (Subtype.ext h.symm)
          simp [hval]
        · intro h; exact absurd (Finset.mem_univ P₀) h
      rw [heval e₁, heval e₂] at hcnt
      exact Fin.ext hcnt
    have hF_expand : F R = ∑ e : S → Fin (R + 1), (1 : ℝ) / (q ^ (g e).natDegree) ^ 2 := by
      have h1 : F R = ∏ P : S, ∑ r : Fin (R + 1), (((q ^ P.1.natDegree)⁻¹ ^ 2) ^ (r : ℕ)) := by
        dsimp only [F]
        rw [← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl fun P _ => (Fin.sum_univ_eq_sum_range _ (R + 1)).symm
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hd_e : (g e).natDegree = ∑ P : S, (e P : ℕ) * P.1.natDegree := by
        rw [natDegree_prod_of_monic _ _ fun P _ => (hS P.1 P.2).1.pow _]
        refine Finset.sum_congr rfl fun P _ => (hS P.1 P.2).1.natDegree_pow _
      rw [hd_e, one_div, ← inv_pow, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib,
        ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun P _ => ?_
      rw [← pow_mul, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
      congr 2; ring
    have hsum_le : ∑ e : S → Fin (R + 1), (1 : ℝ) / (q ^ (g e).natDegree) ^ 2 ≤
        ∑ f ∈ monicPolysUpTo K M, (1 : ℝ) / (q ^ f.natDegree) ^ 2 := by
      rw [← Finset.sum_image (f := fun f : K[X] => (1 : ℝ) / (q ^ f.natDegree) ^ 2)
        (g := g) (fun e₁ _ e₂ _ h => hg_inj h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) (fun _ _ _ => by positivity)
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hf
      exact hg_mem e
    have hgeom_le : ∑ f ∈ monicPolysUpTo K M, (1 : ℝ) / (q ^ f.natDegree) ^ 2 ≤ zetaA2 K := by
      rw [sum_monicPolysUpTo_inv_pow_sq_eq, zetaA2]
      have h1q : 0 < 1 - q⁻¹ := by linarith [inv_lt_one_of_one_lt₀ (by linarith : 1 < q)]
      have hmul : (1 - q⁻¹) * ∑ k ∈ Finset.range (M + 1), (q⁻¹) ^ k = 1 - (q⁻¹) ^ (M + 1) := by
        simpa [mul_comm] using geom_sum_mul_neg (q⁻¹) (M + 1)
      have hpow_nn : 0 ≤ (q⁻¹) ^ (M + 1) := by positivity
      change ∑ k ∈ Finset.range (M + 1), (q⁻¹) ^ k ≤ (1 - q⁻¹)⁻¹
      calc ∑ k ∈ Finset.range (M + 1), (q⁻¹) ^ k
          = (1 - (q⁻¹) ^ (M + 1)) / (1 - q⁻¹) := by
              rw [eq_div_iff h1q.ne', mul_comm, hmul]
        _ ≤ 1 / (1 - q⁻¹) := div_le_div_of_nonneg_right (by linarith) h1q.le
        _ = (1 - q⁻¹)⁻¹ := one_div _
    exact hF_expand.le.trans (hsum_le.trans hgeom_le)
  have hprod_le : (∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹ ^ 2)⁻¹) ≤ zetaA2 K :=
    le_of_tendsto hlim (eventually_atTop.mpr ⟨0, fun R _ => hle_zeta R⟩)
  have hprod_pos : 0 < ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹ ^ 2) :=
    Finset.prod_pos fun P hP => sub_pos.mpr (hx_lt1 P hP)
  rwa [Finset.prod_inv_distrib, inv_le_iff_one_le_mul₀ hprod_pos] at hprod_le

private lemma mertens_plus_minus_bounds {B : ℝ}
    (hMertens : ∀ M : ℕ, 0 < M →
      |(∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
          -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) - Real.log M -
          Real.eulerMascheroniConstant| ≤ B / M)
    {m : ℕ} (hm1 : 1 ≤ m) (hmB : 2 * max B 0 + 2 ≤ (m : ℝ)) :
    let S := irredsUpTo K m
    let B₀ := max B 0
    Real.exp Real.eulerMascheroniConstant * (m : ℝ) - Real.exp Real.eulerMascheroniConstant * B₀ ≤
        zetaA2 K * ∏ P ∈ S, (1 + ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹) ∧
      zetaA2 K * ∏ P ∈ S, (1 + ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹) ≤ 18 * (m : ℝ) ∧
      zetaA2 K * ∏ P ∈ S, (1 - ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹) ≤
        zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) * ((m : ℝ) - B₀)⁻¹ := by
  intro S B₀
  set q : ℝ := (Fintype.card K : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_real K
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsum_eq : -∑ P ∈ S, Real.log (1 - (q ^ P.natDegree)⁻¹) =
      ∑ d ∈ Finset.Icc 1 m, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
        -Real.log (1 - (q ^ d)⁻¹) := by
    rw [← Finset.sum_neg_distrib]
    dsimp only [S, irredsUpTo]
    rw [Finset.sum_biUnion fun d₁ _ d₂ _ hne =>
      pairwiseDisjoint_irredOfDegree K trivial trivial hne]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_congr rfl fun P hP => by rw [(mem_irredOfDegree.mp hP).2.2],
      Finset.sum_const, nsmul_eq_mul, irredOfDegree]
  have hmert := hMertens m (by omega)
  rw [← hsum_eq] at hmert
  have hB_le_B₀ : B / (m : ℝ) ≤ B₀ / (m : ℝ) :=
    div_le_div_of_nonneg_right (le_max_left B 0) hm_pos.le
  have hB₀_half : B₀ / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
  have hsum_lo : Real.log (m : ℝ) + Real.eulerMascheroniConstant - B₀ / (m : ℝ) ≤
      -∑ P ∈ S, Real.log (1 - (q ^ P.natDegree)⁻¹) := by
    linarith [(abs_sub_le_iff.mp hmert).2]
  have hsum_hi : -∑ P ∈ S, Real.log (1 - (q ^ P.natDegree)⁻¹) ≤
      Real.log (m : ℝ) + Real.eulerMascheroniConstant + 1 := by
    linarith [(abs_sub_le_iff.mp hmert).1]
  have hP_pos : ∀ P ∈ S, 0 < 1 - (q ^ P.natDegree)⁻¹ := fun P hP => by
    have hdeg1 : 1 ≤ P.natDegree := (mem_irredsUpTo.mp hP).2.2.1
    have hqp : (2 : ℝ) ≤ q ^ P.natDegree :=
      (pow_one (2 : ℝ)).symm.le.trans ((pow_le_pow_right₀ (by norm_num) hdeg1).trans
        (pow_le_pow_left₀ (by norm_num) hq2 P.natDegree))
    have hinv : (q ^ P.natDegree)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  have hP_sq_nn : ∀ P ∈ S, 0 ≤ 1 - (q ^ P.natDegree)⁻¹ ^ 2 := fun P hP => by
    have h1 := hP_pos P hP
    have h2 : 0 ≤ 1 + (q ^ P.natDegree)⁻¹ := by positivity
    nlinarith
  have hprod_inv_eq : ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹)⁻¹ =
      Real.exp (-∑ P ∈ S, Real.log (1 - (q ^ P.natDegree)⁻¹)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun P hP => by rw [Real.exp_neg, Real.exp_log (hP_pos P hP)]
  have hprod_minus_eq : ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹) =
      Real.exp (∑ P ∈ S, Real.log (1 - (q ^ P.natDegree)⁻¹)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun P hP => (Real.exp_log (hP_pos P hP)).symm
  have hplus_split : ∏ P ∈ S, (1 + (q ^ P.natDegree)⁻¹) =
      (∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹ ^ 2)) * ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P hP => ?_
    have hsq : 1 - (q ^ P.natDegree)⁻¹ ^ 2 =
        (1 + (q ^ P.natDegree)⁻¹) * (1 - (q ^ P.natDegree)⁻¹) := by ring
    rw [hsq, mul_inv_cancel_right₀ (hP_pos P hP).ne']
  have hζ_pos : 0 < zetaA2 K := zero_lt_one.trans (one_lt_zetaA2 K)
  refine ⟨?_, ?_, ?_⟩
  · have hexp_neg : 1 - B₀ / (m : ℝ) ≤ Real.exp (-(B₀ / (m : ℝ))) := by
      linarith [Real.add_one_le_exp (-(B₀ / (m : ℝ)))]
    have hexp_lo : Real.exp Real.eulerMascheroniConstant * (m : ℝ) -
          Real.exp Real.eulerMascheroniConstant * B₀ ≤
        ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹)⁻¹ := by
      rw [hprod_inv_eq]
      calc Real.exp Real.eulerMascheroniConstant * (m : ℝ) -
              Real.exp Real.eulerMascheroniConstant * B₀
          = Real.exp Real.eulerMascheroniConstant * (m : ℝ) * (1 - B₀ / (m : ℝ)) := by
              field_simp [hm_pos.ne']
        _ ≤ Real.exp Real.eulerMascheroniConstant * (m : ℝ) * Real.exp (-(B₀ / (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_neg (by positivity)
        _ = Real.exp (Real.log (m : ℝ) + Real.eulerMascheroniConstant - B₀ / (m : ℝ)) := by
              rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hm_pos]; ring
        _ ≤ Real.exp (-∑ P ∈ S, Real.log (1 - (q ^ P.natDegree)⁻¹)) :=
              Real.exp_le_exp.mpr hsum_lo
    rw [hplus_split, ← mul_assoc]
    have hprod_nn : 0 ≤ ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹)⁻¹ := by
      rw [hprod_inv_eq]; positivity
    have h1le := one_le_zetaA2_mul_prod_one_sub_inv_sq K m
    calc Real.exp Real.eulerMascheroniConstant * (m : ℝ) -
            Real.exp Real.eulerMascheroniConstant * B₀
        ≤ 1 * ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹)⁻¹ := by rw [one_mul]; exact hexp_lo
      _ ≤ (zetaA2 K * ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹ ^ 2)) *
            ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹)⁻¹ :=
          mul_le_mul_of_nonneg_right h1le hprod_nn
  · have hsq_le1 : ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹ ^ 2) ≤ 1 :=
      (Finset.prod_le_prod hP_sq_nn fun P _ => sub_le_self 1 (sq_nonneg _)).trans_eq
        Finset.prod_const_one
    have hexp_hi : ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹)⁻¹ ≤ 9 * (m : ℝ) := by
      have hγ_lt : Real.eulerMascheroniConstant < 1 :=
        Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
      have he2_lt : Real.exp 2 < 9 := by
        have he1_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact (pow_lt_pow_left₀ he1_lt (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
      rw [hprod_inv_eq]
      calc Real.exp (-∑ P ∈ S, Real.log (1 - (q ^ P.natDegree)⁻¹))
          ≤ Real.exp (Real.log (m : ℝ) + 2) := Real.exp_le_exp.mpr (by linarith)
        _ = (m : ℝ) * Real.exp 2 := by rw [Real.exp_add, Real.exp_log hm_pos]
        _ ≤ 9 * (m : ℝ) := by linarith [mul_le_mul_of_nonneg_left he2_lt.le hm_pos.le]
    rw [hplus_split]
    calc zetaA2 K *
            ((∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹ ^ 2)) * ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹)⁻¹)
        ≤ 2 * (1 * (9 * (m : ℝ))) :=
          mul_le_mul (zetaA2_le_two K)
            (mul_le_mul hsq_le1 hexp_hi (by rw [hprod_inv_eq]; positivity) zero_le_one)
            (mul_nonneg (Finset.prod_nonneg hP_sq_nn) (by rw [hprod_inv_eq]; positivity))
            (by norm_num)
      _ = 18 * (m : ℝ) := by ring
  · have hexp_pos : Real.exp (B₀ / (m : ℝ)) ≤ (1 - B₀ / (m : ℝ))⁻¹ := by
      have h1 : 1 - B₀ / (m : ℝ) ≤ Real.exp (-(B₀ / (m : ℝ))) := by
        linarith [Real.add_one_le_exp (-(B₀ / (m : ℝ)))]
      rw [← inv_inv (Real.exp (B₀ / (m : ℝ))), ← Real.exp_neg]
      exact inv_anti₀ (by linarith) h1
    have hminus_hi : ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹) ≤
        Real.exp (-Real.eulerMascheroniConstant) * ((m : ℝ) - B₀)⁻¹ := by
      rw [hprod_minus_eq]
      calc Real.exp (∑ P ∈ S, Real.log (1 - (q ^ P.natDegree)⁻¹))
          ≤ Real.exp (-Real.eulerMascheroniConstant - Real.log (m : ℝ) + B₀ / (m : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-Real.eulerMascheroniConstant) * ((m : ℝ)⁻¹ * Real.exp (B₀ / (m : ℝ))) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log (m : ℝ)),
              Real.exp_log hm_pos]; ring
        _ ≤ Real.exp (-Real.eulerMascheroniConstant) * ((m : ℝ)⁻¹ * (1 - B₀ / (m : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_pos (by positivity))
              (Real.exp_pos _).le
        _ = Real.exp (-Real.eulerMascheroniConstant) * ((m : ℝ) - B₀)⁻¹ := by
            rw [← mul_inv, mul_sub, mul_one, mul_div_cancel₀ _ hm_pos.ne']
    exact (mul_le_mul_of_nonneg_left hminus_hi hζ_pos.le).trans_eq (mul_assoc _ _ _).symm

private lemma exists_mem_ge_and_le_of_nonempty {α : Type*} {T : Finset α} (hT : T.Nonempty)
    (f : α → ℝ) :
    (∃ x ∈ T, (∑ y ∈ T, f y) / (T.card : ℝ) ≤ f x) ∧
      (∃ x ∈ T, f x ≤ (∑ y ∈ T, f y) / (T.card : ℝ)) := by
  have hc : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hs := Finset.sum_lt_sum_of_nonempty hT fun x hx => hlt x hx
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne'] at hs
    exact lt_irrefl _ hs
  · by_contra hgt
    push Not at hgt
    have hs := Finset.sum_lt_sum_of_nonempty hT fun x hx => hgt x hx
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne'] at hs
    exact lt_irrefl _ hs

private lemma prescribedSign_avg_approx (hq : Fintype.card K % 4 = 1)
    {A : ℝ}
    (hWeil : ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k)
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A)
    {N m : ℕ} (hm4 : 40000 ≤ m) (hm_le : (m : ℝ) ≤ (N : ℝ) / 80)
    (hN_pow : (N : ℝ) ≤ (Fintype.card K : ℝ) ^ ((N : ℝ) / 160))
    (h2Pi : (2 : ℝ) ^ PiPoly K m ≤ (Fintype.card K : ℝ) ^ ((N : ℝ) / 5))
    (hA₀_gap : 8 * (max A 0 + 2) ≤ (Fintype.card K : ℝ) ^ ((1 / 8 : ℝ) * (N : ℝ)))
    {δ : K[X] → ℤ} (hδ : ∀ P ∈ irredsUpTo K m, δ P = 1 ∨ δ P = -1) :
    let S := irredsUpTo K m
    let T := prescribedSignIrreds K N m δ
    let main := zetaA2 K * ∏ P ∈ S, (1 + (δ P : ℝ) / (Fintype.card K : ℝ) ^ P.natDegree)
    T.Nonempty ∧
      |(∑ Q ∈ T, L1 Q) / (T.card : ℝ) - main| ≤
        (Fintype.card K : ℝ) ^ (-(1 / 8 : ℝ) * (N : ℝ)) *
          (260 * (max A 0 + 2) + 8 * (max A 0 + 2) * main) := by
  intro S T main
  set q : ℝ := (Fintype.card K : ℝ)
  set A₀ : ℝ := max A 0 + 2
  have hA₀2 : 2 ≤ A₀ := by dsimp only [A₀]; linarith [le_max_right A 0]
  have hq5 : (5 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (five_le_card hq)
  have hq0 : 0 < q := by linarith
  have hmr : (40000 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm4
  have hNr : (3200000 : ℝ) ≤ (N : ℝ) := by linarith
  have hm1 : 1 ≤ m := by omega
  have hmN : m < N := by
    have : (m : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  have hN1 : 1 ≤ N := by omega
  set M_pi : ℝ := (piPoly K N : ℝ) / (2 : ℝ) ^ PiPoly K m
  have hpi_lo : (1 / 2 : ℝ) * (q ^ N / (N : ℝ)) ≤ (piPoly K N : ℝ) := by
    have hpnt := (abs_sub_le_iff.mp (abs_piPoly_sub_pow_div_le K hN1)).2
    have hq_half : 4 * q ^ ((N : ℝ) / 2) ≤ q ^ N := by
      have h4 : (4 : ℝ) ≤ q ^ ((N : ℝ) / 2) := by
        calc (4 : ℝ) ≤ 5 ^ (1 : ℝ) := by norm_num
          _ ≤ q ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hq5 zero_le_one
          _ ≤ q ^ ((N : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc 4 * q ^ ((N : ℝ) / 2)
          ≤ q ^ ((N : ℝ) / 2) * q ^ ((N : ℝ) / 2) := by gcongr
        _ = q ^ N := by rw [← Real.rpow_add hq0, add_halves, Real.rpow_natCast]
    have hdiv_le : 2 * q ^ ((N : ℝ) / 2) / (N : ℝ) ≤ (1 / 2 : ℝ) * (q ^ N / (N : ℝ)) := by
      rw [show (1 / 2 : ℝ) * (q ^ N / (N : ℝ)) = ((1 / 2 : ℝ) * q ^ N) / (N : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hMpi_lo : (1 / 2 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ)) ≤ M_pi := by
    have hden_le : (2 : ℝ) ^ PiPoly K m * (N : ℝ) ≤ q ^ ((1 / 4 : ℝ) * (N : ℝ)) := by
      calc (2 : ℝ) ^ PiPoly K m * (N : ℝ)
          ≤ q ^ ((N : ℝ) / 5) * q ^ ((N : ℝ) / 160) :=
            mul_le_mul h2Pi hN_pow (by positivity) (by positivity)
        _ = q ^ ((N : ℝ) / 5 + (N : ℝ) / 160) := (Real.rpow_add hq0 _ _).symm
        _ ≤ q ^ ((1 / 4 : ℝ) * (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hquot : q ^ ((3 / 4 : ℝ) * (N : ℝ)) ≤ q ^ N / ((2 : ℝ) ^ PiPoly K m * (N : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc q ^ ((3 / 4 : ℝ) * (N : ℝ)) * ((2 : ℝ) ^ PiPoly K m * (N : ℝ))
          ≤ q ^ ((3 / 4 : ℝ) * (N : ℝ)) * q ^ ((1 / 4 : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = q ^ N := by
            rw [← Real.rpow_add hq0,
              show (3 / 4 : ℝ) * (N : ℝ) + (1 / 4 : ℝ) * (N : ℝ) = (N : ℝ) by ring,
              Real.rpow_natCast]
    have h2ne : ((2 : ℝ) ^ PiPoly K m) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hNe : (N : ℝ) ≠ 0 := by positivity
    dsimp only [M_pi]
    calc (1 / 2 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ))
        ≤ (1 / 2 : ℝ) * (q ^ N / ((2 : ℝ) ^ PiPoly K m * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hquot (by norm_num)
      _ = ((1 / 2 : ℝ) * (q ^ N / (N : ℝ))) / (2 : ℝ) ^ PiPoly K m := by
          field_simp [h2ne, hNe]
      _ ≤ (piPoly K N : ℝ) / (2 : ℝ) ^ PiPoly K m :=
          div_le_div_of_nonneg_right hpi_lo (by positivity)
  have hcard_diff : |(T.card : ℝ) - M_pi| ≤ 2 * A₀ * q ^ ((N : ℝ) / 2 + (m : ℝ)) :=
    card_prescribedSignIrreds_sub_piPoly_le hWeil hRecip hmN hδ
  have hexp_card : q ^ ((N : ℝ) / 2 + (m : ℝ)) ≤ q ^ ((5 / 8 : ℝ) * (N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hcard_err : |(T.card : ℝ) - M_pi| ≤ 2 * A₀ * q ^ ((5 / 8 : ℝ) * (N : ℝ)) :=
    hcard_diff.trans (mul_le_mul_of_nonneg_left hexp_card (by positivity))
  have hT_lo : (1 / 4 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ)) ≤ (T.card : ℝ) := by
    have hsub := (abs_sub_le_iff.mp hcard_err).2
    have h2A_le : 2 * A₀ * q ^ ((5 / 8 : ℝ) * (N : ℝ)) ≤
        (1 / 4 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ)) := by
      have hsplit_q : q ^ ((3 / 4 : ℝ) * (N : ℝ)) =
          q ^ ((1 / 8 : ℝ) * (N : ℝ)) * q ^ ((5 / 8 : ℝ) * (N : ℝ)) := by
        rw [← Real.rpow_add hq0]; congr 1; ring
      rw [hsplit_q]
      nlinarith [Real.rpow_pos_of_pos hq0 ((5 / 8 : ℝ) * (N : ℝ))]
    linarith
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (by positivity) hT_lo
  have hT_ne : T.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hT_pos)
  have homega : |(∑ Q ∈ T, L1 Q) - M_pi * main| ≤
      65 * A₀ * (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (m : ℝ)) := by
    have h0 := omega_sum_L1 hq hWeil hRecip hm1 hmN hδ
    have hring : zetaA2 K * ((piPoly K N : ℝ) / (2 : ℝ) ^ PiPoly K m) *
          ∏ P ∈ S, (1 + (δ P : ℝ) / q ^ P.natDegree) = M_pi * main := by
      dsimp only [M_pi, main, q]; ring
    rwa [hring] at h0
  have homega_58 : |(∑ Q ∈ T, L1 Q) - M_pi * main| ≤
      65 * A₀ * q ^ ((5 / 8 : ℝ) * (N : ℝ)) := by
    have hN2_pow : (N : ℝ) ^ 2 ≤ q ^ ((N : ℝ) / 80) := by
      calc (N : ℝ) ^ 2 ≤ (q ^ ((N : ℝ) / 160)) ^ 2 := pow_le_pow_left₀ (by positivity) hN_pow 2
        _ = q ^ ((N : ℝ) / 80) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq0.le]; congr 1; ring
    have hq_exp : q ^ ((N : ℝ) / 2 + 2 * (m : ℝ)) ≤
        q ^ ((N : ℝ) / 2 + 2 * ((N : ℝ) / 80)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    refine homega.trans ?_
    calc 65 * A₀ * (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (m : ℝ))
        ≤ 65 * A₀ * q ^ ((N : ℝ) / 80) * q ^ ((N : ℝ) / 2 + 2 * ((N : ℝ) / 80)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN2_pow (by positivity)) hq_exp
            (by positivity) (by positivity)
      _ = 65 * A₀ * q ^ ((N : ℝ) / 80 + ((N : ℝ) / 2 + 2 * ((N : ℝ) / 80))) := by
          rw [mul_assoc, ← Real.rpow_add hq0]
      _ ≤ 65 * A₀ * q ^ ((5 / 8 : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
  have hmain_nn : 0 ≤ main := by
    dsimp only [main]
    refine mul_nonneg (zero_le_one.trans (one_lt_zetaA2 K).le)
      (Finset.prod_nonneg fun P hP => ?_)
    have hdeg1 : 1 ≤ P.natDegree := (mem_irredsUpTo.mp hP).2.2.1
    have hqp : (2 : ℝ) ≤ q ^ P.natDegree :=
      (pow_one (2 : ℝ)).symm.le.trans ((pow_le_pow_right₀ (by norm_num) hdeg1).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith) P.natDegree))
    rcases hδ P hP with h1 | hm1
    · rw [h1]; positivity
    · rw [hm1]; push_cast
      have hinv : (q ^ P.natDegree)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      rw [show (1 : ℝ) + (-1 : ℝ) / q ^ P.natDegree = 1 - (q ^ P.natDegree)⁻¹ by ring]
      linarith
  have hratio : q ^ ((5 / 8 : ℝ) * (N : ℝ)) / ((1 / 4 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ))) =
      4 * q ^ (-(1 / 8 : ℝ) * (N : ℝ)) := by
    rw [div_mul_eq_div_div_swap, ← Real.rpow_sub hq0,
      show (5 / 8 : ℝ) * (N : ℝ) - (3 / 4 : ℝ) * (N : ℝ) = -(1 / 8 : ℝ) * (N : ℝ) by ring]
    ring
  refine ⟨hT_ne, ?_⟩
  have hdecomp_avg : (∑ Q ∈ T, L1 Q) / (T.card : ℝ) - main =
      ((∑ Q ∈ T, L1 Q) - M_pi * main) / (T.card : ℝ) +
        ((M_pi - (T.card : ℝ)) * main) / (T.card : ℝ) := by
    field_simp [hT_pos.ne']; ring
  rw [hdecomp_avg]
  calc |((∑ Q ∈ T, L1 Q) - M_pi * main) / (T.card : ℝ) +
          ((M_pi - (T.card : ℝ)) * main) / (T.card : ℝ)|
      ≤ (|(∑ Q ∈ T, L1 Q) - M_pi * main| + |M_pi - (T.card : ℝ)| * main) / (T.card : ℝ) := by
        rw [← add_div, abs_div, abs_of_pos hT_pos]
        refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hT_pos.le
        rw [abs_mul, abs_of_nonneg hmain_nn]
    _ ≤ (65 * A₀ * q ^ ((5 / 8 : ℝ) * (N : ℝ)) +
          2 * A₀ * q ^ ((5 / 8 : ℝ) * (N : ℝ)) * main) /
          ((1 / 4 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ))) := by
        rw [abs_sub_comm] at hcard_err; gcongr
    _ = (65 * A₀ + 2 * A₀ * main) *
          (q ^ ((5 / 8 : ℝ) * (N : ℝ)) / ((1 / 4 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ)))) := by ring
    _ = q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (260 * A₀ + 8 * A₀ * main) := by rw [hratio]; ring

private lemma rpow_logb_eq {x : ℝ} (hx : 0 < x) :
    (Fintype.card K : ℝ) ^ Real.logb (Fintype.card K) x = x := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_real K
  have hlq : Real.log q ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.logb, Real.rpow_def_of_pos (by linarith : 0 < q), mul_div_cancel₀ _ hlq, Real.exp_log hx]

private lemma logb_le_four_rpow_quarter (hq : Fintype.card K % 4 = 1) {x : ℝ} (hx : 1 ≤ x) :
    Real.logb (Fintype.card K) x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hlq1 : 1 < Real.log (Fintype.card K : ℝ) := log_card_gt_one hq
  have hx0 : 0 < x := by linarith
  set u : ℝ := x ^ (1 / 4 : ℝ)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hx0 _
  have hlu : Real.log u ≤ u := by
    have h := Real.add_one_le_exp (Real.log u); rw [Real.exp_log hu0] at h; linarith
  have hlogx : Real.log x = 4 * Real.log u := by
    dsimp only [u]; rw [Real.log_rpow hx0]; ring
  calc Real.logb (Fintype.card K) x = Real.log x / Real.log (Fintype.card K : ℝ) := rfl
    _ ≤ Real.log x / 1 := div_le_div_of_nonneg_left (Real.log_nonneg hx) zero_lt_one hlq1.le
    _ = 4 * Real.log u := by rw [div_one, hlogx]
    _ ≤ 4 * u := by linarith

private lemma omega_exists_small_Q2 (hq : Fintype.card K % 4 = 1)
    {A B : ℝ}
    (hWeil : ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k)
    (hMertens : ∀ M : ℕ, 0 < M →
      |(∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
          -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) - Real.log M -
          Real.eulerMascheroniConstant| ≤ B / M)
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A)
    {N m : ℕ} (hm4 : 40000 ≤ m) (hmB : 2 * max B 0 + 2 ≤ (m : ℝ))
    (hm_le : (m : ℝ) ≤ (N : ℝ) / 80)
    (hN_pow : (N : ℝ) ≤ (Fintype.card K : ℝ) ^ ((N : ℝ) / 160))
    (h2Pi : (2 : ℝ) ^ PiPoly K m ≤ (Fintype.card K : ℝ) ^ ((N : ℝ) / 5))
    (hA₀_gap : 8 * (max A 0 + 2) ≤ (Fintype.card K : ℝ) ^ ((1 / 8 : ℝ) * (N : ℝ)))
    (hm_L_lo : logPlusLogLog K N - 6 ≤ (m : ℝ))
    (hL_pos : 0 < logPlusLogLog K N - (7 + max B 0))
    (hdecay : (Fintype.card K : ℝ) ^ (-(1 / 8 : ℝ) * (N : ℝ)) *
        ((max A 0 + 2) * (m : ℝ) ^ 2) ≤ 1 / 10000) :
    ∃ D : K[X], IsInH N D ∧
      L1 D ≤ zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) *
        (logPlusLogLog K N - (7 + max B 0))⁻¹ := by
  set q : ℝ := (Fintype.card K : ℝ)
  set A₀ : ℝ := max A 0 + 2
  set B₀ : ℝ := max B 0
  have hζ1 : 1 < zetaA2 K := one_lt_zetaA2 K
  have hζ2 : zetaA2 K ≤ 2 := zetaA2_le_two K
  have hA₀_nn : 0 ≤ A₀ := by dsimp only [A₀]; linarith [le_max_right A 0]
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  obtain ⟨_, _, hmert_minus⟩ := mertens_plus_minus_bounds hMertens (by omega : 1 ≤ m) hmB
  obtain ⟨hT_ne, havg⟩ := prescribedSign_avg_approx hq hWeil hRecip hm4 hm_le hN_pow h2Pi hA₀_gap
    (δ := fun _ => -1) (fun _ _ => Or.inr rfl)
  obtain ⟨Q₂, hQ₂_T, hQ₂_le⟩ := (exists_mem_ge_and_le_of_nonempty hT_ne L1).2
  obtain ⟨hQ₂m, hQ₂i, hQ₂d⟩ := mem_irredOfDegree.mp (mem_prescribedSignIrreds.mp hQ₂_T).1
  refine ⟨Q₂, ⟨hQ₂m, hQ₂i.squarefree, hQ₂d⟩, ?_⟩
  let S := irredsUpTo K m
  have hm2_eq : (zetaA2 K * ∏ P ∈ S, (1 + ((-1 : ℤ) : ℝ) / q ^ P.natDegree)) =
      zetaA2 K * ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹) := by
    congr 1; refine Finset.prod_congr rfl fun P _ => ?_; push_cast; ring
  rw [hm2_eq] at havg
  have hmr4 : (40000 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm4
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hmB_ge2 : (2 : ℝ) ≤ (m : ℝ) - B₀ := by linarith
  have hm2_le2 : zetaA2 K * ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹) ≤ 2 := by
    have h1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    have hinv1 : ((m : ℝ) - B₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc zetaA2 K * ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹)
        ≤ zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) * ((m : ℝ) - B₀)⁻¹ := hmert_minus
      _ ≤ 2 * 1 * 1 := by
          have h12 : zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) ≤ 2 * 1 :=
            mul_le_mul hζ2 h1 (Real.exp_pos _).le (by norm_num)
          exact mul_le_mul h12 hinv1 (by positivity) (by norm_num)
      _ = 2 := by norm_num
  have hζeg_lo : (1 / 3 : ℝ) ≤ zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) := by
    have hγ1 : Real.eulerMascheroniConstant < 1 :=
      Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
    have h1 : Real.exp (-1 : ℝ) ≤ Real.exp (-Real.eulerMascheroniConstant) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1), one_div, inv_inv]
      exact (Real.exp_one_lt_d9.trans (by norm_num)).le
    calc (1 / 3 : ℝ) = 1 * (1 / 3) := by ring
      _ ≤ zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) :=
          mul_le_mul hζ1.le (h2.trans h1) (by norm_num) (by linarith)
  have herr2_le : q ^ (-(1 / 8 : ℝ) * (N : ℝ)) *
      (260 * A₀ + 8 * A₀ * (zetaA2 K * ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹))) ≤
      zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) / (m : ℝ) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hmr_pos)]
    have hq_nn : 0 ≤ q ^ (-(1 / 8 : ℝ) * (N : ℝ)) :=
      Real.rpow_nonneg (by linarith [two_le_card_real K]) _
    calc q ^ (-(1 / 8 : ℝ) * (N : ℝ)) *
            (260 * A₀ + 8 * A₀ * (zetaA2 K * ∏ P ∈ S, (1 - (q ^ P.natDegree)⁻¹))) * (m : ℝ) ^ 2
        ≤ q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (260 * A₀ + 8 * A₀ * 2) * (m : ℝ) ^ 2 := by gcongr
      _ = 276 * (q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (A₀ * (m : ℝ) ^ 2)) := by ring
      _ ≤ 276 * (1 / 10000) := mul_le_mul_of_nonneg_left hdecay (by norm_num)
      _ ≤ zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) := by linarith
  have havg2_hi : (∑ Q ∈ prescribedSignIrreds K N m (fun _ => -1), L1 Q) /
        ((prescribedSignIrreds K N m (fun _ => -1)).card : ℝ) ≤
      zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) *
        (((m : ℝ) - B₀)⁻¹ + 1 / (m : ℝ) ^ 2) := by
    have h1 := (abs_sub_le_iff.mp havg).1
    calc (∑ Q ∈ prescribedSignIrreds K N m (fun _ => -1), L1 Q) /
            ((prescribedSignIrreds K N m (fun _ => -1)).card : ℝ)
        ≤ zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) * ((m : ℝ) - B₀)⁻¹ +
            zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) / (m : ℝ) ^ 2 := by linarith
      _ = zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) *
            (((m : ℝ) - B₀)⁻¹ + 1 / (m : ℝ) ^ 2) := by ring
  have hinv_step : ((m : ℝ) - B₀)⁻¹ + 1 / (m : ℝ) ^ 2 ≤
      (logPlusLogLog K N - (7 + B₀))⁻¹ := by
    set u : ℝ := (m : ℝ) - B₀
    have hu2 : (2 : ℝ) ≤ u := hmB_ge2
    have hu_le_m : u ≤ (m : ℝ) := by dsimp only [u]; linarith
    have h1m2 : 1 / (m : ℝ) ^ 2 ≤ 1 / u ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos (by linarith))
        (pow_le_pow_left₀ (by linarith) hu_le_m 2)
    have hu1_inv : u⁻¹ + 1 / u ^ 2 ≤ (u - 1)⁻¹ := by
      rw [← one_div (u - 1), le_div_iff₀ (by linarith)]
      have hcomb : (u⁻¹ + 1 / u ^ 2) * (u - 1) = (u ^ 2 - 1) / u ^ 2 := by
        field_simp [(by linarith : u ≠ 0)]; ring
      rw [hcomb, div_le_one (sq_pos_of_pos (by linarith))]; linarith
    have hle_u1 : logPlusLogLog K N - (7 + B₀) ≤ u - 1 := by dsimp only [u]; linarith
    exact (add_le_add le_rfl h1m2).trans (hu1_inv.trans (inv_anti₀ hL_pos hle_u1))
  refine hQ₂_le.trans (havg2_hi.trans ?_)
  exact mul_le_mul_of_nonneg_left hinv_step (by positivity)

private theorem omega_second_result (hq : Fintype.card K % 4 = 1)
    {A : ℝ}
    (hWeil : ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k)
    {B : ℝ}
    (hMertens : ∀ M : ℕ, 0 < M →
      |(∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
          -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) - Real.log M -
          Real.eulerMascheroniConstant| ≤ B / M)
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ D : K[X], IsInH n D ∧
      L1 D ≤ zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) * (logPlusLogLog K n - C)⁻¹ := by
  set q : ℝ := (Fintype.card K : ℝ)
  set A₀ : ℝ := max A 0 + 2
  set B₀ : ℝ := max B 0
  have hA₀2 : 2 ≤ A₀ := by dsimp only [A₀]; linarith [le_max_right A 0]
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  have hq5 : (5 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (five_le_card hq)
  have hq0 : 0 < q := by linarith
  have hlq1 : 1 < Real.log q := log_card_gt_one hq
  have hζ1 : 1 < zetaA2 K := one_lt_zetaA2 K
  have hζ2 : zetaA2 K ≤ 2 := zetaA2_le_two K
  let K₀ : ℕ := max 40000 (max (30 * Fintype.card K)
    (max (2 * Nat.ceil B₀ + 100) (8 * Nat.ceil A₀ + 100)))
  refine ⟨7 + B₀, Fintype.card K ^ K₀, fun N hN => ?_⟩
  have hK40 : 40000 ≤ K₀ := le_max_left _ _
  have hK30q : 30 * Fintype.card K ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hKB : 2 * Nat.ceil B₀ + 100 ≤ K₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hKA : 8 * Nat.ceil A₀ + 100 ≤ K₀ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hqK_le : q ^ K₀ ≤ (N : ℝ) := by dsimp only [q]; exact_mod_cast hN
  have hN_ge_5pow : (5 : ℝ) ^ 16 ≤ (N : ℝ) := by
    calc (5 : ℝ) ^ 16 ≤ q ^ 16 := pow_le_pow_left₀ (by norm_num) hq5 16
      _ ≤ q ^ K₀ := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ (N : ℝ) := hqK_le
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := le_trans (by norm_num) hN_ge_5pow
  have hlogq_mono : ∀ {x y : ℝ}, 0 < x → x ≤ y → Real.logb q x ≤ Real.logb q y :=
    fun hx hxy => div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (by linarith)
  have hlogq_pow : ∀ k : ℕ, Real.logb q (q ^ k) = (k : ℝ) := fun k => by
    rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (by linarith)]
  have hlogQN_lo : (K₀ : ℝ) ≤ Real.logb q (N : ℝ) := by
    rw [← hlogq_pow K₀]; exact hlogq_mono (by positivity) hqK_le
  have hlogQN_40 : (40000 : ℝ) ≤ Real.logb q (N : ℝ) := (Nat.ofNat_le_cast.mpr hK40).trans hlogQN_lo
  have hlogQN_30q : 30 * q ≤ Real.logb q (N : ℝ) := by
    have : (30 : ℝ) * q = ((30 * Fintype.card K : ℕ) : ℝ) := by push_cast; rfl
    exact (this ▸ Nat.cast_le.mpr hK30q).trans hlogQN_lo
  have hlogQN_B : 2 * B₀ + 100 ≤ Real.logb q (N : ℝ) := by
    have h1 : 2 * B₀ + 100 ≤ ((2 * Nat.ceil B₀ + 100 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil B₀]
    exact h1.trans ((Nat.cast_le.mpr hKB).trans hlogQN_lo)
  have hlogQN_A : 8 * A₀ + 100 ≤ Real.logb q (N : ℝ) := by
    have h1 : 8 * A₀ + 100 ≤ ((8 * Nat.ceil A₀ + 100 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil A₀]
    exact h1.trans ((Nat.cast_le.mpr hKA).trans hlogQN_lo)
  have hlogQN_160 : Real.logb q (N : ℝ) ≤ (N : ℝ) / 160 := by
    have h34 : (640 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h5_34 : ((5 : ℝ) ^ 16) ^ (3 / 4 : ℝ) = (5 : ℝ) ^ 12 := by
        rw [← Real.rpow_natCast 5 16, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast 5 12]; congr 1; norm_num
      exact (by norm_num : (640 : ℝ) ≤ 5 ^ 12).trans
        (h5_34 ▸ Real.rpow_le_rpow (by positivity) hN_ge_5pow (by norm_num))
    have hqtr : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) / 640 := by
      rw [le_div_iff₀ (by norm_num)]
      calc (N : ℝ) ^ (1 / 4 : ℝ) * 640
          ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left h34 (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
    calc Real.logb q (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := logb_le_four_rpow_quarter hq hN1_r
      _ ≤ 4 * ((N : ℝ) / 640) := by gcongr
      _ = (N : ℝ) / 160 := by ring
  have hN_pow : (N : ℝ) ≤ q ^ ((N : ℝ) / 160) := by
    conv_lhs => rw [← rpow_logb_eq (K := K) (by linarith : (0 : ℝ) < N)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hlogQN_160
  set X_N : ℝ := (N : ℝ) * Real.logb q (N : ℝ) / (15 * zetaA2 K)
  have hXN_lo : q * (N : ℝ) ≤ X_N := by
    dsimp only [X_N]; rw [le_div_iff₀ (by linarith)]
    calc q * (N : ℝ) * (15 * zetaA2 K) ≤ q * (N : ℝ) * (15 * 2) := by gcongr
      _ = (N : ℝ) * (30 * q) := by ring
      _ ≤ (N : ℝ) * Real.logb q (N : ℝ) := mul_le_mul_of_nonneg_left hlogQN_30q (by positivity)
  have hXN_hi : X_N ≤ (N : ℝ) ^ 2 := by
    dsimp only [X_N]; rw [div_le_iff₀ (by linarith)]
    have h1 : Real.logb q (N : ℝ) ≤ (N : ℝ) := by linarith
    have h2 : (N : ℝ) * Real.logb q (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (N : ℝ) ^ 2 * 1 ≤ (N : ℝ) ^ 2 * (15 * zetaA2 K) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith
  have hlogXN_lo : 1 + Real.logb q (N : ℝ) ≤ Real.logb q X_N := by
    have h1 : Real.logb q (q * (N : ℝ)) = 1 + Real.logb q (N : ℝ) := by
      rw [Real.logb, Real.logb, Real.log_mul hq0.ne' (by linarith), add_div, div_self (by linarith)]
    exact h1 ▸ hlogq_mono (by positivity) hXN_lo
  set m : ℕ := Nat.floor (Real.logb q X_N)
  have hm_gt_logN : Real.logb q (N : ℝ) < (m : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.logb q X_N)]
  have hm4 : 40000 ≤ m := by
    have hlt : (40000 : ℝ) < (m : ℝ) := hlogQN_40.trans_lt hm_gt_logN
    exact_mod_cast hlt.le
  have hm_le_logXN : (m : ℝ) ≤ Real.logb q X_N := Nat.floor_le (by linarith)
  have hm_le : (m : ℝ) ≤ (N : ℝ) / 80 := by
    have hlogN2 : Real.logb q ((N : ℝ) ^ 2) = 2 * Real.logb q (N : ℝ) := by
      rw [Real.logb, Real.logb, Real.log_pow]; push_cast; ring
    calc (m : ℝ) ≤ Real.logb q X_N := hm_le_logXN
      _ ≤ Real.logb q ((N : ℝ) ^ 2) := hlogq_mono (by positivity) hXN_hi
      _ = 2 * Real.logb q (N : ℝ) := hlogN2
      _ ≤ 2 * ((N : ℝ) / 160) := by gcongr
      _ = (N : ℝ) / 80 := by ring
  have h2Pi : (2 : ℝ) ^ PiPoly K m ≤ q ^ ((N : ℝ) / 5) := by
    have hqm_le : q ^ m ≤ X_N := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hm_le_logXN).trans_eq
        (rpow_logb_eq (by positivity))
    have hmain_m : zetaA2 K * q ^ m / (m : ℝ) ≤ (N : ℝ) / 15 := by
      calc zetaA2 K * q ^ m / (m : ℝ)
          ≤ zetaA2 K * X_N / Real.logb q (N : ℝ) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hqm_le (by linarith))
              (by linarith) hm_gt_logN.le
        _ = (N : ℝ) / 15 := by
            dsimp only [X_N]
            have h1 : (0 : ℝ) < zetaA2 K := by linarith
            have h2 : (0 : ℝ) < Real.logb q (N : ℝ) := by linarith
            field_simp [h1.ne', h2.ne']
    have hPi_le : (PiPoly K m : ℝ) ≤ (N : ℝ) / 5 := by
      linarith [PiPoly_le_three_mul_main hq (by omega : 1 ≤ m)]
    calc (2 : ℝ) ^ PiPoly K m
        ≤ q ^ PiPoly K m := pow_le_pow_left₀ (by norm_num) (by linarith) _
      _ = q ^ (PiPoly K m : ℝ) := (Real.rpow_natCast q _).symm
      _ ≤ q ^ ((N : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le (by linarith) hPi_le
  have hA₀_gap : 8 * A₀ ≤ q ^ ((1 / 8 : ℝ) * (N : ℝ)) := by
    have h1 : 8 * A₀ ≤ (N : ℝ) := by linarith
    exact h1.trans (hN_pow.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
  have hdecay : q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (A₀ * (m : ℝ) ^ 2) ≤ 1 / 10000 := by
    have hAm2_pow : A₀ * (m : ℝ) ^ 2 ≤ q ^ ((1 / 16 : ℝ) * (N : ℝ)) := by
      have hA_le_N : A₀ ≤ (N : ℝ) := by linarith
      have hm_le_N : (m : ℝ) ≤ (N : ℝ) := by linarith
      calc A₀ * (m : ℝ) ^ 2 ≤ (N : ℝ) * (N : ℝ) ^ 2 := by gcongr
        _ = (N : ℝ) ^ 3 := by ring
        _ ≤ (q ^ ((N : ℝ) / 160)) ^ 3 := pow_le_pow_left₀ (by positivity) hN_pow 3
        _ = q ^ ((3 / 160 : ℝ) * (N : ℝ)) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hq0.le]; congr 1; ring
        _ ≤ q ^ ((1 / 16 : ℝ) * (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hq_10000 : (10000 : ℝ) ≤ q ^ ((1 / 16 : ℝ) * (N : ℝ)) := by
      calc (10000 : ℝ) ≤ 5 ^ (6 : ℝ) := by norm_num
        _ ≤ q ^ (6 : ℝ) := Real.rpow_le_rpow (by norm_num) hq5 (by norm_num)
        _ ≤ q ^ ((1 / 16 : ℝ) * (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (A₀ * (m : ℝ) ^ 2)
        ≤ q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * q ^ ((1 / 16 : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hAm2_pow (by positivity)
      _ = (q ^ ((1 / 16 : ℝ) * (N : ℝ)))⁻¹ := by
          rw [← Real.rpow_add hq0, ← Real.rpow_neg hq0.le]; congr 1; ring
      _ ≤ (10000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq_10000
      _ = 1 / 10000 := by norm_num
  have hm_L_lo : logPlusLogLog K N - 6 ≤ (m : ℝ) := by
    have hlog15ζ : Real.logb q (15 * zetaA2 K) ≤ 5 := by
      have h30 : 15 * zetaA2 K ≤ Real.exp 5 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he5 : (32 : ℝ) ≤ Real.exp 5 := by
          rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          calc (32 : ℝ) = 2 ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
        linarith
      have hlog_le : Real.log (15 * zetaA2 K) ≤ 5 := by
        simpa using Real.log_le_log (by linarith) h30
      calc Real.logb q (15 * zetaA2 K)
          = Real.log (15 * zetaA2 K) / Real.log q := rfl
        _ ≤ Real.log (15 * zetaA2 K) / 1 :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) zero_lt_one hlq1.le
        _ ≤ 5 := by linarith
    have hlogXN_id : Real.logb q X_N = logPlusLogLog K N - Real.logb q (15 * zetaA2 K) := by
      dsimp only [X_N, logPlusLogLog]
      rw [Real.logb, Real.log_div (by positivity) (by linarith),
        Real.log_mul (by linarith) (by linarith), sub_div, add_div]
      rfl
    linarith [Nat.lt_floor_add_one (Real.logb q X_N)]
  have hL_pos : 0 < logPlusLogLog K N - (7 + B₀) := by
    dsimp only [logPlusLogLog]
    have hlog2_nn : 0 ≤ Real.logb q (Real.logb q (N : ℝ)) :=
      div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    linarith
  exact omega_exists_small_Q2 hq hWeil hMertens hRecip hm4 (by linarith) hm_le hN_pow h2Pi
    hA₀_gap hm_L_lo hL_pos hdecay

end EulerMertensAndMain

end LumleyOmegaH2

theorem OMA.solution : OMA.R_arxiv_1804_09847_R1_H2_R1.H4 := by
  intro K _ _ hq ⟨A, hWeil⟩ ⟨B, hMertens⟩ hRecip
  exact LumleyOmegaH2.omega_second_result hq hWeil hMertens hRecip
