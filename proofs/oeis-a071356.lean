import OMAStatements.S_oeis_a071356

/-!
Split an avoiding sequence at the last occurrence of its maximum. Its
nondecreasing prefix is counted by the ballot triangle and its decreasing
suffix by a binomial coefficient. Summing over the peak gives a substitution
in the Catalan series.
-/

namespace OMA.S_oeis_a071356_Proof

open Finset OMA.S_oeis_a071356

private def ballot : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | p + 1, k => if k ≤ p + 1 then ∑ j ∈ range (k + 1), ballot p j else 0

private lemma ballot_eq_zero_of_gt {p k : ℕ} (h : p < k) : ballot p k = 0 := by
  cases p <;> cases k <;> simp_all [ballot]

private lemma ballot_zero (p : ℕ) : ballot p 0 = 1 := by
  induction p <;> simp_all [ballot]

private lemma ballot_succ_eq (p k : ℕ) (hk : k + 1 ≤ p + 1) :
    ballot (p + 1) (k + 1) = ballot (p + 1) k + ballot p (k + 1) := by
  simp only [ballot, if_pos hk, if_pos (by omega : k ≤ p + 1), sum_range_succ]

-- Using the complementary indices avoids an exceptional formula at k = 0.
private lemma ballot_choose (p k : ℕ) (hk : k ≤ p + 1) :
    ballot p k + (p + k).choose (p + 1) = (p + k).choose p := by
  induction p generalizing k with
  | zero =>
    interval_cases k <;> decide
  | succ p ih =>
    induction k with
    | zero => simp [ballot_zero]
    | succ k ihk =>
      by_cases h : k + 1 ≤ p + 1
      · have h₁ := ih (k+1) h
        have h₂ := ihk (by omega)
        rw [ballot_succ_eq p k h, show p + 1 + (k + 1) = (p + 1 + k).succ by omega,
          Nat.choose_succ_succ, Nat.choose_succ_succ]
        rw [show p + (k + 1) = p + 1 + k by omega] at h₁
        simp only [Nat.succ_eq_add_one]
        omega
      · rw [ballot_eq_zero_of_gt (by omega), zero_add]
        exact Nat.choose_symm_of_eq_add (by omega)

private lemma ballot_diag_eq_catalan (n : ℕ) : ballot n n = catalan n := by
  have a := ballot_choose n n (by omega)
  have b := Nat.choose_succ_right_eq (n+n) n
  have c := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul] at c
  rw [Nat.add_sub_cancel] at b
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n+1)
  nlinarith

private lemma ncard_biUnion_finset {α β : Type*} (s : Finset α) (f : α → Set β)
    (hdisj : Set.PairwiseDisjoint (s : Set α) f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ (s : Set α), f a).ncard = ∑ a ∈ s, (f a).ncard := by
  rw [s.finite_toSet.ncard_biUnion hfin hdisj, finsum_mem_coe_finset]

private def MonoPref (p k : ℕ) : Set (Fin (p + 1) → ℕ) :=
  {f | (∀ i, f i ≤ i.val) ∧ Monotone f ∧ f (Fin.last p) = k}

private lemma monoPref_finite (p k : ℕ) : (MonoPref p k).Finite :=
  (Set.Finite.pi fun i : Fin (p+1) => Set.finite_Iic i.val).subset fun _ hf i _ => hf.1 i

private lemma monoPref_ncard (p k : ℕ) : (MonoPref p k).ncard = ballot p k := by
  induction p generalizing k with
  | zero =>
    cases k with
    | zero =>
      have h : MonoPref 0 0 = {fun _ => 0} := by
        ext f
        exact ⟨fun hf => funext fun i => Nat.eq_zero_of_le_zero (by simpa using hf.1 i),
          by rintro rfl; exact ⟨fun _ => Nat.zero_le _, monotone_const, rfl⟩⟩
      rw [h, Set.ncard_singleton, ballot]
    | succ k =>
      have h : MonoPref 0 (k+1) = ∅ := Set.eq_empty_of_forall_notMem fun f hf => by
        exact Nat.not_succ_le_zero k (hf.2.2.ge.trans (hf.1 (Fin.last 0)))
      simp [h, ballot]
  | succ p ih =>
    rw [ballot]
    split_ifs with hk
    · have disj : Set.PairwiseDisjoint (range (k+1) : Set ℕ) (MonoPref p) := by
        intro a _ b _ h
        exact Set.disjoint_left.mpr fun _ ha hb => h (ha.2.2.symm.trans hb.2.2)
      simp_rw [← ih]
      rw [← ncard_biUnion_finset _ _ disj (fun j _ => monoPref_finite p j)]
      refine Set.ncard_congr (fun f _ i => f i.castSucc) ?_ ?_ ?_
      · intro f hf
        refine Set.mem_iUnion₂.mpr ⟨f (Fin.last p).castSucc, ?_,
          fun i => hf.1 i.castSucc, fun i j hij => hf.2.1 (Fin.castSucc_le_castSucc_iff.mpr hij), rfl⟩
        exact mem_range.mpr (Nat.lt_succ_of_le ((hf.2.1 (Fin.le_last _)).trans_eq hf.2.2))
      · intro f g hf hg e
        funext i
        cases i using Fin.lastCases with
        | last => exact hf.2.2.trans hg.2.2.symm
        | cast i => exact congrFun e i
      · intro g hg
        obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp hg
        have hjk := Nat.le_of_lt_succ (mem_range.mp hj)
        refine ⟨Fin.snoc g k, ⟨?_, ?_, Fin.snoc_last _ _⟩, funext fun i => Fin.snoc_castSucc _ _ i⟩
        · intro i
          cases i using Fin.lastCases with
          | last => simpa using hk
          | cast i => simpa using h.1 i
        · intro i j hij
          cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
            simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_le_castSucc_iff] at hij ⊢
          · exact le_rfl
          · exact False.elim ((Fin.castSucc_lt_last _).not_ge hij)
          · exact (h.2.1 (Fin.le_last _)).trans (h.2.2.le.trans hjk)
          · exact h.2.1 hij
    · have h : MonoPref (p+1) k = ∅ := Set.eq_empty_of_forall_notMem fun f hf =>
        hk (hf.2.2 ▸ hf.1 (Fin.last _))
      simp [h]

private def ValidSeq (n : ℕ) : Set (Fin (n+1) → ℕ) :=
  {e | (∀ i, e i ≤ i.val) ∧ ∀ i j k, i < j → j < k → ¬ (e i > e j ∧ e j ≤ e k)}

private def UnimodalAt (n p k : ℕ) : Set (Fin (n+1) → ℕ) :=
  {e | p ≤ n ∧ k ≤ p ∧ (∀ i, e i ≤ i.val) ∧
    (∀ i j, i ≤ j → j.val ≤ p → e i ≤ e j) ∧
    (∀ i j, p ≤ i.val → i < j → e j < e i) ∧
    ∀ hp : p < n + 1, e ⟨p, hp⟩ = k}

private lemma unimodal_sub_valid (n p k : ℕ) : UnimodalAt n p k ⊆ ValidSeq n := by
  rintro e ⟨_, _, hle, up, down, _⟩
  refine ⟨hle, fun i j r hij hjr ⟨h, g⟩ => ?_⟩
  rcases le_total j.val p with hj | hj
  · exact h.not_ge (up i j hij.le hj)
  · exact (down j r hj hjr).not_ge g

private lemma unimodal_finite (n p k : ℕ) : (UnimodalAt n p k).Finite :=
  (Set.Finite.pi fun i : Fin (n+1) => Set.finite_Iic i.val).subset fun _ he i _ => he.2.2.1 i

private lemma valid_eq_biUnion_unimodal (n : ℕ) :
    ValidSeq n = ⋃ p ∈ (range (n+1) : Set ℕ), ⋃ k ∈ (range (p+1) : Set ℕ), UnimodalAt n p k := by
  ext e
  simp only [Set.mem_iUnion, Finset.mem_coe, mem_range]
  constructor
  · intro he
    obtain ⟨q, _, hq⟩ := exists_max_image univ e univ_nonempty
    obtain ⟨p, hp, last⟩ := exists_max_image (univ.filter fun i => e i = e q) id
      ⟨q, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have top := (mem_filter.mp hp).2
    have h (i) : e i ≤ e p := (hq i (mem_univ _)).trans_eq top.symm
    have lt (i) (hi : p < i) : e i < e p := (h i).lt_of_ne fun eq =>
      hi.not_ge (last i (mem_filter.mpr ⟨mem_univ _, eq.trans top⟩))
    refine ⟨p.val, p.isLt, e p, Nat.lt_succ_of_le (he.1 p), Nat.le_of_lt_succ p.isLt, he.1 p,
      he.1, ?_, ?_, fun _ => rfl⟩
    · intro i j hij hj
      rcases hij.eq_or_lt with rfl | hij
      · exact le_rfl
      rcases (show j ≤ p from hj).eq_or_lt with rfl | hj
      · exact h i
      exact le_of_not_gt fun hg => he.2 i j p hij hj ⟨hg, h j⟩
    · intro i j hi hij
      rcases (show p ≤ i from hi).eq_or_lt with rfl | hi
      · exact lt j hij
      exact lt_of_not_ge fun hg => he.2 p i j hi hij ⟨lt i hi, hg⟩
  · rintro ⟨p, _, k, _, hu⟩
    exact unimodal_sub_valid n p k hu

private lemma unimodal_disjoint_p (n : ℕ) :
    Set.PairwiseDisjoint (range (n+1) : Set ℕ)
      (fun p => ⋃ k ∈ (range (p+1) : Set ℕ), UnimodalAt n p k) := by
  intro p hp q hq h
  refine Set.disjoint_left.mpr fun e he he' => ?_
  obtain ⟨_, _, _, _, _, up, down, _⟩ := Set.mem_iUnion₂.mp he
  obtain ⟨_, _, _, _, _, up', down', _⟩ := Set.mem_iUnion₂.mp he'
  let i : Fin (n+1) := ⟨p, mem_range.mp hp⟩
  let j : Fin (n+1) := ⟨q, mem_range.mp hq⟩
  rcases lt_or_gt_of_ne h with hl | hl
  · exact (down i j le_rfl hl).not_ge (up' i j hl.le le_rfl)
  · exact (down' j i le_rfl hl).not_ge (up j i hl.le le_rfl)

private lemma unimodal_disjoint_k (n p : ℕ) (hpn : p ≤ n) :
    Set.PairwiseDisjoint (range (p+1) : Set ℕ) (UnimodalAt n p) := by
  intro a _ b _ h
  exact Set.disjoint_left.mpr fun _ ha hb =>
    h ((ha.2.2.2.2.2 (by omega)).symm.trans (hb.2.2.2.2.2 (by omega)))

private def StrictDec (m k : ℕ) : Set (Fin m → ℕ) :=
  {g | (∀ i, g i < k) ∧ StrictAnti g}

private lemma strictDec_ncard (m k : ℕ) : (StrictDec m k).ncard = Nat.choose k m := by
  have h : ((range k).powersetCard m).card = Nat.choose k m := by simp
  rw [← h, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun g _ => univ.image g) ?_ ?_ ?_
  · intro g hg
    refine mem_powersetCard.mpr ⟨?_, by rw [card_image_of_injective _ hg.2.injective]; simp⟩
    exact image_subset_iff.mpr fun i _ => mem_range.mpr (hg.1 i)
  · intro f g hf hg e
    apply (hf.2.range_inj hg.2).mp
    simpa using congrArg (fun s : Finset ℕ => (s : Set ℕ)) e
  · intro s hs
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    refine ⟨s.orderEmbOfFin hcard ∘ Fin.rev, ⟨fun i => mem_range.mp
      (hsub (s.orderEmbOfFin_mem hcard i.rev)), fun i j hij =>
        (s.orderEmbOfFin hcard).strictMono (Fin.rev_lt_rev.mpr hij)⟩, ?_⟩
    rw [← image_image, Finset.image_univ_of_surjective Fin.rev_surjective, image_orderEmbOfFin_univ]

private lemma unimodal_ncard (n p k : ℕ) (hpn : p ≤ n) (hkp : k ≤ p) :
    (UnimodalAt n p k).ncard = ballot p k * Nat.choose k (n - p) := by
  let split : (Fin (n + 1) → ℕ) → (Fin (p + 1) → ℕ) × (Fin (n - p) → ℕ) := fun e =>
    (fun i => e ⟨i.val, by omega⟩, fun j => e ⟨p + 1 + j.val, by omega⟩)
  have hbij : Set.BijOn split (UnimodalAt n p k) (MonoPref p k ×ˢ StrictDec (n - p) k) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e ⟨_, _, hle, hinc, hdec, hpk⟩
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro i; exact hle ⟨i.val, by omega⟩
      · intro a b hab
        exact hinc ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (Fin.mk_le_mk.mpr hab) (by dsimp; omega)
      · exact hpk (by omega)
      · intro j
        have hlt := hdec ⟨p, by omega⟩ ⟨p + 1 + j.val, by omega⟩ (le_refl p) (Fin.mk_lt_mk.mpr (by omega))
        rw [hpk (by omega)] at hlt
        exact hlt
      · intro a b hab
        exact hdec ⟨p + 1 + a.val, by omega⟩ ⟨p + 1 + b.val, by omega⟩ (by dsimp; omega)
          (Fin.mk_lt_mk.mpr (by omega))
    · intro e₁ _ e₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext i
      by_cases hip : i.val ≤ p
      · have := congrFun h1 ⟨i.val, by omega⟩
        simpa [split] using this
      · have := congrFun h2 ⟨i.val - p - 1, by omega⟩
        have hidx : (⟨p + 1 + (i.val - p - 1), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
        simpa [split, hidx] using this
    · rintro ⟨f, g⟩ ⟨hf, hg⟩
      let e : Fin (n + 1) → ℕ := fun i =>
        if h : i.val ≤ p then f ⟨i.val, by omega⟩ else g ⟨i.val - p - 1, by omega⟩
      refine ⟨e, ⟨hpn, hkp, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro i
        by_cases h : i.val ≤ p
        · simp only [e, dif_pos h]; exact hf.1 ⟨i.val, by omega⟩
        · simp only [e, dif_neg h]
          have hlt : g ⟨i.val - p - 1, by omega⟩ < k := hg.1 ⟨i.val - p - 1, by omega⟩
          have hgt : p < i.val := by omega
          omega
      · intro i j hij hjp
        have hip : i.val ≤ p := by omega
        simp only [e, dif_pos hip, dif_pos hjp]
        exact hf.2.1 (Fin.mk_le_mk.mpr hij)
      · intro i j hpi hij
        have hjp : ¬ j.val ≤ p := by omega
        by_cases hip : i.val ≤ p
        · have hieq : i.val = p := by omega
          simp only [e, dif_pos hip, dif_neg hjp]
          have hf1 : (⟨i.val, by omega⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext hieq
          have hf2 : f ⟨p, Nat.lt_succ_self p⟩ = k := hf.2.2
          rw [hf1, hf2]
          exact hg.1 ⟨j.val - p - 1, by omega⟩
        · simp only [e, dif_neg hip, dif_neg hjp]
          exact hg.2 (Fin.mk_lt_mk.mpr (by omega))
      · intro hp
        simp only [e, dif_pos (le_refl p)]
        exact hf.2.2
      · ext i
        · simp only [split, e, dif_pos (Nat.le_of_lt_succ i.isLt)]
        · simp only [split, e]
          have hnot : ¬ p + 1 + i.val ≤ p := by omega
          rw [dif_neg hnot]
          congr 1
          exact Fin.ext (by dsimp; omega)
  rw [← monoPref_ncard p k, ← strictDec_ncard (n - p) k, ← Set.ncard_prod]
  exact Set.ncard_congr (fun e _ => split e) (fun e he => hbij.1 he)
    (fun e₁ e₂ he₁ he₂ heq => hbij.2.1 he₁ he₂ heq)
    (fun fg hfg => by obtain ⟨e, he, rfl⟩ := hbij.2.2 hfg; exact ⟨e, he, rfl⟩)

private lemma invSeqCount_eq_sum (n : ℕ) :
    OMA.S_oeis_a071356.invSeqCount n =
      ∑ p ∈ range (n + 1), ∑ k ∈ range (p + 1), ballot p k * Nat.choose k (n - p) := by
  change (ValidSeq n).ncard = _
  rw [valid_eq_biUnion_unimodal n]
  have hfin_p : ∀ p ∈ range (n + 1),
      (⋃ k ∈ (range (p + 1) : Set ℕ), UnimodalAt n p k).Finite := by
    intro p _
    exact (Finset.finite_toSet _).biUnion fun k _ => unimodal_finite n p k
  rw [ncard_biUnion_finset _ _ (unimodal_disjoint_p n) hfin_p]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpn : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
  have hfin_k : ∀ k ∈ range (p + 1), (UnimodalAt n p k).Finite :=
    fun k _ => unimodal_finite n p k
  rw [ncard_biUnion_finset _ _ (unimodal_disjoint_k n p hpn) hfin_k]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkp : k ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hk)
  exact unimodal_ncard n p k hpn hkp

open PowerSeries

-- R p is the p-th row of the ballot triangle evaluated at 1+X.
private noncomputable def v (p k : ℕ) : ℚ⟦X⟧ := C (ballot p k : ℚ) * (1+X)^k

private noncomputable def R (p : ℕ) := ∑ k ∈ range (p+1), v p k

private noncomputable def prev : ℕ → ℚ⟦X⟧
  | 0 => 1
  | p+1 => R p

private lemma row (p : ℕ) : X * R p + prev p = C (catalan p : ℚ) * (1+X)^(p+1) := by
  cases p with
  | zero => simp [R, v, prev, ballot, add_comm]
  | succ p =>
    have aux : R (p+1) = R p + (1+X) * ∑ k ∈ range (p+1), v (p+1) k := by
      have h : R p = ∑ k ∈ range (p+2), v p k := by
        rw [sum_range_succ]
        simp [R, v, ballot_eq_zero_of_gt (Nat.lt_succ_self p)]
      rw [h, R, sum_range_succ', sum_range_succ' (v p), mul_sum, add_right_comm,
        ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        rw [v, ballot_succ_eq p k (mem_range.mp hk)]
        simp only [v, Nat.cast_add, map_add, pow_succ]
        ring
    have tail : R (p+1) = (∑ k ∈ range (p+1), v (p+1) k) +
        C (catalan (p+1) : ℚ) * (1+X)^(p+1) := by
      rw [R, sum_range_succ]
      simp only [v, ballot_diag_eq_catalan]
    rw [prev, pow_succ (1+X) (p+1)]
    linear_combination (1+X)*tail - aux

private lemma coeff_A (n : ℕ) : coeff n A = ∑ p ∈ range (n+1), coeff n (X^p * R p) := by
  rw [A, coeff_mk, invSeqCount_eq_sum]
  push_cast
  refine sum_congr rfl fun p hp => ?_
  rw [coeff_X_pow_mul', if_pos (Nat.le_of_lt_succ (mem_range.mp hp)), R, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [v, coeff_C_mul, ← binomialSeries_nat (R := ℚ), binomialSeries_coeff, Ring.choose_natCast]
  simp

-- The series T = X + X² + 2X³ + … has T = X + T².
private noncomputable def T : ℚ⟦X⟧ := X * PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

private lemma quad : T = X + T^2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_one, map_pow, map_X] at h
  unfold T
  linear_combination -X*h

private lemma hs : HasSubst (X * (1+X) : ℚ⟦X⟧) :=
  HasSubst.of_constantCoeff_zero' (by simp)

private lemma expand (n : ℕ) :
    coeff (n+1) (T.subst (X * (1+X) : ℚ⟦X⟧)) =
      ∑ p ∈ range (n+1), coeff n (X^p * (X * R p + prev p)) := by
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := range (n+2))]
  · rw [sum_range_succ']
    simp only [T, coeff_zero_X_mul, zero_smul, add_zero, coeff_succ_X_mul, coeff_map, catalanSeries_coeff, Nat.coe_castRingHom]
    refine sum_congr rfl fun p hp => ?_
    rw [row, mul_pow, pow_succ' (X : ℚ⟦X⟧), mul_assoc, coeff_succ_X_mul,
      mul_left_comm (X^p) (C _), coeff_C_mul, smul_eq_mul]
  · intro i hi
    by_contra h
    have h' : ¬ i ≤ n+1 := by simpa [Nat.lt_succ_iff] using h
    exact hi (by simp [mul_pow, coeff_X_pow_mul', h'])

private lemma specialize_T : T.subst (X * (1+X) : ℚ⟦X⟧) = X * (1 + 2*X*A) := by
  ext n
  cases n with
  | zero => simp [T, subst_mul hs, subst_X hs]
  | succ n =>
    rw [expand, coeff_succ_X_mul]
    cases n with
    | zero => simp [prev]
    | succ n =>
      simp only [mul_add, map_add, sum_add_distrib]
      have lead (p) : coeff (n+1) (X^p * (X * R p)) = coeff n (X^p * R p) := by
        rw [mul_left_comm, coeff_succ_X_mul]
      simp_rw [lead]
      rw [sum_range_succ, sum_range_succ' (fun p => coeff (n+1) (X^p * prev p)),
        coeff_X_pow_mul' (R (n+1)), if_neg (by omega)]
      simp [prev, pow_succ' (X : ℚ⟦X⟧), mul_assoc, coeff_one,
        ← map_ofNat (C (R := ℚ)), coeff_A, two_mul]

end OMA.S_oeis_a071356_Proof

open PowerSeries OMA.S_oeis_a071356_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a071356.main := by
  have h := congrArg (subst (X * (1+X) : ℚ⟦X⟧)) quad
  rw [subst_add hs, subst_X hs, subst_pow hs, specialize_T] at h
  apply mul_left_cancel₀ (show (2 * X^2 : ℚ⟦X⟧) ≠ 0 from
    mul_ne_zero (by intro e; simpa [map_ofNat] using congrArg constantCoeff e) (pow_ne_zero _ X_ne_zero))
  linear_combination -h
