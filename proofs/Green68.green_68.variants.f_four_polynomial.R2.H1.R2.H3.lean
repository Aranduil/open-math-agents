import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H1_R2

-- Step Green68.green_68.variants.f_four_polynomial.R2.H1.R2.H3: hypothesis H3 of reduction Green68.green_68.variants.f_four_polynomial.R2.H1.R2
-- Credit: @PythonProgrammer77
-- Independent slicewise uniform sampling without replacement + hypergeometric Chernoff bound.

open Finset MvPolynomial
open scoped BigOperators Classical

namespace Green68H3Proof

private lemma choose_mul_pow_le {r N j : ℕ} (hr : r ≤ N) :
    r.choose j * N ^ j ≤ N.choose j * r ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hlt : r < j + 1
    · rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
      exact Nat.zero_le _
    · push Not at hlt
      have h1 : (j + 1) * (r.choose (j + 1) * N ^ (j + 1)) =
          (r - j) * N * (r.choose j * N ^ j) := by
        have hc := Nat.choose_succ_right_eq r j
        calc
          (j + 1) * (r.choose (j + 1) * N ^ (j + 1))
              = (r.choose (j + 1) * (j + 1)) * (N * N ^ j) := by rw [pow_succ']; ring
          _ = (r.choose j * (r - j)) * (N * N ^ j) := by rw [hc]
          _ = (r - j) * N * (r.choose j * N ^ j) := by ring
      have h2 : (j + 1) * (N.choose (j + 1) * r ^ (j + 1)) =
          (N - j) * r * (N.choose j * r ^ j) := by
        have hc := Nat.choose_succ_right_eq N j
        calc
          (j + 1) * (N.choose (j + 1) * r ^ (j + 1))
              = (N.choose (j + 1) * (j + 1)) * (r * r ^ j) := by rw [pow_succ']; ring
          _ = (N.choose j * (N - j)) * (r * r ^ j) := by rw [hc]
          _ = (N - j) * r * (N.choose j * r ^ j) := by ring
      have hcoeff : (r - j) * N ≤ (N - j) * r := by
        have hle1 : j ≤ r := by omega
        have hle2 : j ≤ N := by omega
        zify [hle1, hle2]
        have hr' : (r : ℤ) ≤ (N : ℤ) := by exact_mod_cast hr
        nlinarith
      have hmul : (j + 1) * (r.choose (j + 1) * N ^ (j + 1)) ≤
          (j + 1) * (N.choose (j + 1) * r ^ (j + 1)) := by
        rw [h1, h2]
        exact Nat.mul_le_mul hcoeff ih
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)

private lemma sum_choose_inter_powersetCard {α : Type*} [DecidableEq α]
    (U Z : Finset α) (hZU : Z ⊆ U) (l j : ℕ) (hjl : j ≤ l) :
    ∑ A ∈ U.powersetCard l, (A ∩ Z).card.choose j =
      Z.card.choose j * (U.card - j).choose (l - j) := by
  classical
  calc
    ∑ A ∈ U.powersetCard l, (A ∩ Z).card.choose j
        = ∑ A ∈ U.powersetCard l, ((A ∩ Z).powersetCard j).card := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.card_powersetCard]
    _ = ∑ A ∈ U.powersetCard l, ∑ S ∈ Z.powersetCard j, if S ⊆ A then 1 else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_boole]
          congr 1
          ext S
          simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_inter_iff]
          tauto
    _ = ∑ S ∈ Z.powersetCard j, ∑ A ∈ U.powersetCard l, if S ⊆ A then 1 else 0 := Finset.sum_comm
    _ = ∑ S ∈ Z.powersetCard j, (U.card - j).choose (l - j) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          obtain ⟨hSZ, hScard⟩ := Finset.mem_powersetCard.mp hS
          have hSU : S ⊆ U := hSZ.trans hZU
          rw [Finset.sum_boole, Nat.cast_id]
          have hcard : ((U.powersetCard l).filter (fun A => S ⊆ A)).card =
              ((U \ S).powersetCard (l - j)).card := by
            refine Finset.card_bij (fun A _ => A \ S) ?_ ?_ ?_
            · intro A hA
              obtain ⟨hAp, hSA⟩ := Finset.mem_filter.mp hA
              obtain ⟨hAU, hAl⟩ := Finset.mem_powersetCard.mp hAp
              refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hAU Subset.rfl, ?_⟩
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSA, hAl, hScard]
            · intro A₁ hA₁ A₂ hA₂ heq
              have hSA₁ := (Finset.mem_filter.mp hA₁).2
              have hSA₂ := (Finset.mem_filter.mp hA₂).2
              rw [← Finset.sdiff_union_of_subset hSA₁, ← Finset.sdiff_union_of_subset hSA₂, heq]
            · intro B hB
              obtain ⟨hBU, hBl⟩ := Finset.mem_powersetCard.mp hB
              have hdisj : Disjoint B S :=
                Disjoint.mono_left hBU disjoint_sdiff_self_left
              refine ⟨B ∪ S, ?_, Finset.union_sdiff_cancel_right hdisj⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
                Finset.subset_union_right⟩
              · exact Finset.union_subset (hBU.trans Finset.sdiff_subset) hSU
              · rw [Finset.card_union_of_disjoint hdisj, hBl, hScard]
                omega
          rw [hcard, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hSU, hScard]
    _ = Z.card.choose j * (U.card - j).choose (l - j) := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

private lemma hypergeom_mgf_le {α : Type*} [DecidableEq α]
    (U Z : Finset α) (hZU : Z ⊆ U) (l : ℕ) (_hl : l ≤ U.card) (hUpos : 0 < U.card) :
    ∑ A ∈ U.powersetCard l, Real.exp ((A ∩ Z).card : ℝ) ≤
      (U.card.choose l : ℝ) *
        Real.exp ((l : ℝ) * (Z.card : ℝ) / (U.card : ℝ) * (Real.exp 1 - 1)) := by
  classical
  set N := U.card
  set r := Z.card
  set z : ℝ := Real.exp 1 - 1
  have hz : 0 ≤ z := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
  have h1z : 1 + z = Real.exp 1 := by ring
  have hrN : r ≤ N := Finset.card_le_card hZU
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hUpos
  have hexp_expand : ∀ A ∈ U.powersetCard l,
      Real.exp ((A ∩ Z).card : ℝ) =
        ∑ j ∈ range (l + 1), ((A ∩ Z).card.choose j : ℝ) * z ^ j := by
    intro A hA
    have hm : (A ∩ Z).card ≤ l := by
      have hAl := (Finset.mem_powersetCard.mp hA).2
      exact (Finset.card_le_card Finset.inter_subset_left).trans_eq hAl
    rw [show ((A ∩ Z).card : ℝ) = ((A ∩ Z).card : ℕ) * (1 : ℝ) by ring,
      Real.exp_nat_mul, ← h1z, add_comm, add_pow]
    have hsub : range ((A ∩ Z).card + 1) ⊆ range (l + 1) :=
      Finset.range_mono (Nat.succ_le_succ hm)
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    · intro j hj hnot
      have hgt : (A ∩ Z).card < j := by
        simp only [Finset.mem_range] at hj hnot
        omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  calc
    ∑ A ∈ U.powersetCard l, Real.exp ((A ∩ Z).card : ℝ)
        = ∑ A ∈ U.powersetCard l, ∑ j ∈ range (l + 1),
            ((A ∩ Z).card.choose j : ℝ) * z ^ j := Finset.sum_congr rfl hexp_expand
    _ = ∑ j ∈ range (l + 1), (∑ A ∈ U.powersetCard l, ((A ∩ Z).card.choose j : ℝ)) * z ^ j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ = ∑ j ∈ range (l + 1),
          ((r.choose j * (N - j).choose (l - j) : ℕ) : ℝ) * z ^ j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsum := sum_choose_inter_powersetCard U Z hZU l j hjl
          congr 1
          exact_mod_cast hsum
    _ ≤ ∑ j ∈ range (l + 1),
          (N.choose l : ℝ) * ((l.choose j : ℝ) * ((r : ℝ) / (N : ℝ) * z) ^ j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hmul : N.choose l * l.choose j = N.choose j * (N - j).choose (l - j) :=
            Nat.choose_mul (n := N) hjl
          have hineq_nat : r.choose j * (N - j).choose (l - j) * N ^ j ≤
              N.choose l * l.choose j * r ^ j := by
            calc
              r.choose j * (N - j).choose (l - j) * N ^ j
                  = (r.choose j * N ^ j) * (N - j).choose (l - j) := by ring
              _ ≤ (N.choose j * r ^ j) * (N - j).choose (l - j) :=
                  Nat.mul_le_mul_right _ (choose_mul_pow_le hrN)
              _ = (N.choose j * (N - j).choose (l - j)) * r ^ j := by ring
              _ = N.choose l * l.choose j * r ^ j := by rw [← hmul]
          have hineq_real : ((r.choose j * (N - j).choose (l - j) : ℕ) : ℝ) * (N : ℝ) ^ j ≤
              (N.choose l : ℝ) * (l.choose j : ℝ) * (r : ℝ) ^ j := by
            exact_mod_cast hineq_nat
          have hpowpos : (0 : ℝ) < (N : ℝ) ^ j := pow_pos hNpos j
          have hdiv : ((r.choose j * (N - j).choose (l - j) : ℕ) : ℝ) ≤
              (N.choose l : ℝ) * (l.choose j : ℝ) * ((r : ℝ) / (N : ℝ)) ^ j := by
            rw [div_pow, ← mul_div_assoc, le_div_iff₀ hpowpos]
            exact hineq_real
          calc
            ((r.choose j * (N - j).choose (l - j) : ℕ) : ℝ) * z ^ j
                ≤ ((N.choose l : ℝ) * (l.choose j : ℝ) * ((r : ℝ) / (N : ℝ)) ^ j) * z ^ j :=
                  mul_le_mul_of_nonneg_right hdiv (pow_nonneg hz j)
            _ = (N.choose l : ℝ) * ((l.choose j : ℝ) * ((r : ℝ) / (N : ℝ) * z) ^ j) := by
                  rw [mul_pow]; ring
    _ = (N.choose l : ℝ) * (1 + (r : ℝ) / (N : ℝ) * z) ^ l := by
          rw [← Finset.mul_sum, show (1 + (r : ℝ) / (N : ℝ) * z) ^ l =
              ((r : ℝ) / (N : ℝ) * z + 1) ^ l by ring, add_pow]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    _ ≤ (N.choose l : ℝ) * (Real.exp ((r : ℝ) / (N : ℝ) * z)) ^ l := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine pow_le_pow_left₀ (by positivity) ?_ l
          rw [add_comm]
          exact Real.add_one_le_exp _
    _ = (N.choose l : ℝ) * Real.exp ((l : ℝ) * (r : ℝ) / (N : ℝ) * z) := by
          rw [← Real.exp_nat_mul]
          congr 2
          ring

private lemma meetsLines_subset {d p : ℕ} [Fact p.Prime] {k : ℕ}
    {A B : Finset (Fin d → ZMod p)} (hAB : A ⊆ B) (hcap : Green68.MeetsLinesInAtMost k B) :
    Green68.MeetsLinesInAtMost k A :=
  fun s hs hcard => hcap s (hs.trans hAB) hcard

private lemma slice_fiber_card_le_two {p : ℕ} [Fact p.Prime]
    {B : Finset (Fin 3 → ZMod p)} (hcap : Green68.MeetsLinesInAtMost 2 B)
    (t y : ZMod p) :
    ((B.filter fun x => x 0 = t).filter fun x => x 1 = y).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  have hsB : s ⊆ B := hs.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  apply hcap s hsB hscard
  rw [collinear_iff_of_mem (show ∃ v, v ∈ (s : Set (Fin 3 → ZMod p)) by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact ⟨v, hv⟩).choose_spec]
  set v0 := (show ∃ v, v ∈ (s : Set (Fin 3 → ZMod p)) by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact ⟨v, hv⟩).choose
  have hv0 : v0 ∈ s := (show ∃ v, v ∈ (s : Set (Fin 3 → ZMod p)) by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact ⟨v, hv⟩).choose_spec
  refine ⟨Pi.single (2 : Fin 3) (1 : ZMod p), fun x hx => ?_⟩
  have hx' := Finset.mem_filter.mp (hs hx)
  have hx0 := (Finset.mem_filter.mp hx'.1).2
  have hx1 := hx'.2
  have hv0' := Finset.mem_filter.mp (hs hv0)
  have hv00 := (Finset.mem_filter.mp hv0'.1).2
  have hv01 := hv0'.2
  refine ⟨x 2 - v0 2, ?_⟩
  funext i
  fin_cases i
  · simp [hv00, hx0]
  · simp [hv01, hx1]
  · simp

private lemma exists_inj_slice_subset {p : ℕ} [Fact p.Prime]
    {B : Finset (Fin 3 → ZMod p)} (hcap : Green68.MeetsLinesInAtMost 2 B)
    (t : ZMod p) (k : ℕ) (hk : (B.filter fun x => x 0 = t).card = k) :
    ∃ U : Finset (Fin 3 → ZMod p), U ⊆ B.filter (fun x => x 0 = t) ∧
      U.card = (k + 1) / 2 ∧ Set.InjOn (fun x : Fin 3 → ZMod p => x 1) (U : Set _) := by
  classical
  set S := B.filter fun x => x 0 = t
  set Y := S.image (fun x => x 1)
  have hYcard : k ≤ 2 * Y.card := by
    calc
      k = S.card := hk.symm
      _ = ∑ y ∈ Y, (S.filter fun x => x 1 = y).card :=
            Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
      _ ≤ ∑ _y ∈ Y, 2 := Finset.sum_le_sum fun y _ => slice_fiber_card_le_two hcap t y
      _ = 2 * Y.card := by simp [mul_comm]
  have hchoose : ∀ y ∈ Y, ∃ x ∈ S, x 1 = y := fun y hy => Finset.mem_image.mp hy
  let pick : ZMod p → Fin 3 → ZMod p := fun y =>
    if h : y ∈ Y then (hchoose y h).choose else 0
  have hpick : ∀ y (h : y ∈ Y), pick y ∈ S ∧ (pick y) 1 = y := fun y h => by
    simpa [pick, h] using (hchoose y h).choose_spec
  set U0 := Y.image pick
  have hU0_sub : U0 ⊆ S := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (hpick y hy).1
  have hU0_inj : Set.InjOn (fun x : Fin 3 → ZMod p => x 1) (U0 : Set _) := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hx₂
    have hy : y₁ = y₂ := by
      rw [← (hpick y₁ hy₁).2, ← (hpick y₂ hy₂).2]
      exact heq
    rw [hy]
  have hU0_card : U0.card = Y.card := by
    refine Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ heq => ?_
    have h1 := (hpick y₁ hy₁).2
    have h2 := (hpick y₂ hy₂).2
    rw [heq] at h1
    exact h1.symm.trans h2
  have hle : (k + 1) / 2 ≤ U0.card := by omega
  obtain ⟨U, hUU0, hUcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨U, hUU0.trans hU0_sub, hUcard, hU0_inj.mono hUU0⟩

private lemma exists_poly_cover (p : ℕ) [Fact p.Prime] :
    ∃ P : Finset (MvPolynomial (Fin 3) (ZMod p)),
      P.card ≤ p ^ 64 ∧
      ∀ F : MvPolynomial (Fin 3) (ZMod p), F.totalDegree ≤ 3 → F ∈ P := by
  classical
  let toDeg : (Fin 3 → Fin 4) → (Fin 3 →₀ ℕ) :=
    fun e => Finsupp.equivFunOnFinite.symm (fun i => (e i).val)
  have htoDeg_apply : ∀ (e : Fin 3 → Fin 4) (i : Fin 3), toDeg e i = (e i).val :=
    fun _ _ => rfl
  have htoDeg_inj : Function.Injective toDeg := by
    intro e₁ e₂ h
    funext i
    have hi : (e₁ i).val = (e₂ i).val := by
      rw [← htoDeg_apply e₁ i, ← htoDeg_apply e₂ i, h]
    exact Fin.ext hi
  let mkPoly : ((Fin 3 → Fin 4) → ZMod p) → MvPolynomial (Fin 3) (ZMod p) :=
    fun c => ∑ e : Fin 3 → Fin 4, MvPolynomial.monomial (toDeg e) (c e)
  refine ⟨Finset.univ.image mkPoly, ?_, ?_⟩
  · calc
      (Finset.univ.image mkPoly).card ≤ (Finset.univ : Finset ((Fin 3 → Fin 4) → ZMod p)).card :=
        Finset.card_image_le
      _ = Fintype.card ((Fin 3 → Fin 4) → ZMod p) := Finset.card_univ
      _ = (Fintype.card (ZMod p)) ^ (Fintype.card (Fin 3 → Fin 4)) := Fintype.card_fun
      _ = p ^ 64 := by simp [ZMod.card]
  · intro F hdeg
    refine Finset.mem_image.mpr ⟨fun e => F.coeff (toDeg e), Finset.mem_univ _, ?_⟩
    ext d
    simp only [mkPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : ∀ i : Fin 3, d i < 4
    · let e0 : Fin 3 → Fin 4 := fun i => ⟨d i, hd i⟩
      have he0 : toDeg e0 = d := by
        ext i
        exact htoDeg_apply e0 i
      rw [Finset.sum_eq_single e0]
      · simp [he0]
      · intro e _ hne
        rw [if_neg]
        intro h
        exact hne (htoDeg_inj (h.trans he0.symm))
      · intro h
        exact (h (Finset.mem_univ e0)).elim
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have hzero : F.coeff d = 0 := by
        by_contra hnz
        have hmem : d ∈ F.support := MvPolynomial.mem_support_iff.mpr hnz
        have hsum : d.sum (fun _ n => n) ≤ F.totalDegree :=
          Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ n => n) hmem
        have hdi : d i ≤ d.sum (fun _ n => n) :=
          Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (by omega))
        omega
      rw [hzero]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [if_neg]
      intro h
      have hi' : (e i).val = d i := by
        rw [← htoDeg_apply e i, h]
      have hlt := (e i).2
      omega

private lemma chernoff_exponent_le
    {p k k' l K_in K_out Gc Zc : ℕ} {μ : ℝ}
    (hpG : p ≤ 2 * Gc) (hl2 : 2 ≤ l) (hk_pos : 0 < k) (hk'_pos : 0 < k')
    (hk2k' : k ≤ 2 * k') (hKout_pos : 1 ≤ K_out)
    (hKratio : 12 ^ 4 * 16 * K_in * l ≤ K_out * k)
    (hZ4_nat : Zc ^ 4 ≤ K_in * p * (Gc * k) ^ 3)
    (hμ_nonneg : 0 ≤ μ)
    (hμ_le_raw : μ ≤ ((l : ℝ) / (k' : ℝ)) * (Zc : ℝ)) :
    let M : ℝ := Real.sqrt (Real.sqrt ((K_out * p * (Gc * l) ^ 3 : ℕ) : ℝ))
    0 ≤ M ∧ M ^ 4 = ((K_out * p * (Gc * l) ^ 3 : ℕ) : ℝ) ∧
      μ * (Real.exp 1 - 1) - M ≤ -(p : ℝ) / 2 := by
  intro M
  have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
  have hM4 : M ^ 4 = ((K_out * p * (Gc * l) ^ 3 : ℕ) : ℝ) := by
    have hsq1 : (Real.sqrt ((K_out * p * (Gc * l) ^ 3 : ℕ) : ℝ)) ^ 2 =
        ((K_out * p * (Gc * l) ^ 3 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hsq2 : M ^ 2 = Real.sqrt ((K_out * p * (Gc * l) ^ 3 : ℕ) : ℝ) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc
      M ^ 4 = (M ^ 2) ^ 2 := by ring
      _ = (Real.sqrt ((K_out * p * (Gc * l) ^ 3 : ℕ) : ℝ)) ^ 2 := by rw [hsq2]
      _ = _ := hsq1
  have hpM : (p : ℝ) ≤ M := by
    have hpGl : p ≤ Gc * l := by
      calc
        p ≤ 2 * Gc := hpG
        _ = Gc * 2 := Nat.mul_comm 2 Gc
        _ ≤ Gc * l := Nat.mul_le_mul_left Gc hl2
    have hp4_nat : p ^ 4 ≤ K_out * p * (Gc * l) ^ 3 := by
      calc
        p ^ 4 = 1 * p * p ^ 3 := by ring
        _ ≤ K_out * p * (Gc * l) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right p hKout_pos) (Nat.pow_le_pow_left hpGl 3)
    have hp4_real : (p : ℝ) ^ 4 ≤ M ^ 4 := by
      rw [hM4]
      exact_mod_cast hp4_nat
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hM_nonneg hp4_real
  have h12μM : 12 * μ ≤ M := by
    have hk_posR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hk'_posR : (0 : ℝ) < k' := Nat.cast_pos.mpr hk'_pos
    have hk2k'R : (k : ℝ) ≤ 2 * (k' : ℝ) := by exact_mod_cast hk2k'
    have hratio_l : (l : ℝ) / (k' : ℝ) ≤ 2 * (l : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ hk'_posR hk_posR]
      nlinarith [Nat.cast_nonneg (α := ℝ) l]
    have hμ_le : μ ≤ (2 * (l : ℝ) / (k : ℝ)) * (Zc : ℝ) :=
      hμ_le_raw.trans (mul_le_mul_of_nonneg_right hratio_l (Nat.cast_nonneg _))
    have hZ4 : (Zc : ℝ) ^ 4 ≤ (K_in : ℝ) * (p : ℝ) * ((Gc : ℝ) * (k : ℝ)) ^ 3 := by
      exact_mod_cast hZ4_nat
    have hKratioR : (24 : ℝ) ^ 4 * (K_in : ℝ) * (l : ℝ) ≤ (K_out : ℝ) * (k : ℝ) := by
      have h24 : (24 : ℕ) ^ 4 = 12 ^ 4 * 16 := by norm_num
      have hnat : 24 ^ 4 * K_in * l ≤ K_out * k := by
        rw [h24]
        exact hKratio
      exact_mod_cast hnat
    have h12μ4 : (12 * μ) ^ 4 ≤ M ^ 4 := by
      calc
        (12 * μ) ^ 4 ≤ (12 * ((2 * (l : ℝ) / (k : ℝ)) * (Zc : ℝ))) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hμ_le]) 4
        _ = ((24 : ℝ) ^ 4 * (l : ℝ) ^ 4 / (k : ℝ) ^ 4) * (Zc : ℝ) ^ 4 := by ring
        _ ≤ ((24 : ℝ) ^ 4 * (l : ℝ) ^ 4 / (k : ℝ) ^ 4) *
              ((K_in : ℝ) * (p : ℝ) * ((Gc : ℝ) * (k : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left hZ4 (by positivity)
        _ = ((24 : ℝ) ^ 4 * (K_in : ℝ) * (l : ℝ) / (k : ℝ)) *
              (p : ℝ) * ((Gc : ℝ) * (l : ℝ)) ^ 3 := by
          field_simp [hk_posR.ne']
        _ ≤ (K_out : ℝ) * (p : ℝ) * ((Gc : ℝ) * (l : ℝ)) ^ 3 := by
          have hdiv : (24 : ℝ) ^ 4 * (K_in : ℝ) * (l : ℝ) / (k : ℝ) ≤ (K_out : ℝ) :=
            (div_le_iff₀ hk_posR).mpr hKratioR
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (by positivity))
            (by positivity)
        _ = M ^ 4 := by rw [hM4]; simp only [Nat.cast_mul, Nat.cast_pow]
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hM_nonneg h12μ4
  have hz_le_two : Real.exp 1 - 1 ≤ 2 := by
    have he := Real.exp_one_lt_d9
    linarith only [he]
  have hμz : μ * (Real.exp 1 - 1) ≤ μ * 2 := mul_le_mul_of_nonneg_left hz_le_two hμ_nonneg
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  exact ⟨hM_nonneg, hM4, by linarith only [hμz, h12μM, hpM, hp0]⟩

private lemma exists_sampled_subcap
    (p : ℕ) [Fact p.Prime] (B : Finset (Fin 3 → ZMod p)) (k l K_in K_out : ℕ)
    (hcap : Green68.MeetsLinesInAtMost 2 B)
    (hu : ∀ t, (B.filter fun x => x 0 = t).card = k ∨ (B.filter fun x => x 0 = t).card = 0)
    (hd : 2 * (univ.filter fun t : ZMod p => (B.filter fun x => x 0 = t).card ≠ k).card ≤ p)
    (hl2 : 2 ≤ l) (h2l : 2 * l ≤ k + 1) (hl4 : 4 * l ^ 2 ≤ p)
    (hKout_pos : 1 ≤ K_out)
    (hKratio : 12 ^ 4 * 16 * K_in * l ≤ K_out * k)
    (hC : ∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 → F.totalDegree ≤ 3 →
      (B.filter fun x => eval x F = 0).card ^ 4 ≤ K_in * p * B.card ^ 3)
    (htail : (p : ℝ) ^ 64 * Real.exp (-(p : ℝ) / 2) < 1) :
    ∃ T : Finset (Fin 3 → ZMod p), T ⊆ B ∧ Green68.MeetsLinesInAtMost 2 T ∧
      (∀ t, (T.filter fun x => x 0 = t).card = l ∨ (T.filter fun x => x 0 = t).card = 0) ∧
      2 * (univ.filter fun t : ZMod p => (T.filter fun x => x 0 = t).card ≠ l).card ≤ p ∧
      4 * l ^ 2 ≤ p ∧
      (∀ t, Set.InjOn (fun x : Fin 3 → ZMod p => x 1) ((T.filter fun x => x 0 = t) : Set _)) ∧
      (∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 → F.totalDegree ≤ 3 →
        (T.filter fun x => eval x F = 0).card ^ 4 ≤ K_out * p * T.card ^ 3) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hk_pos : 0 < k := by omega
  set k' := (k + 1) / 2
  have hk'_pos : 0 < k' := by omega
  have hlk' : l ≤ k' := by omega
  set G := univ.filter fun t : ZMod p => (B.filter fun x => x 0 = t).card = k
  have hmass := OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H1_R2.uniform_mass p B k hu hd
  have hpG : p ≤ 2 * G.card := hmass.1
  have hBcard : B.card = G.card * k := hmass.2
  have hchoose_pos : 0 < k'.choose l := Nat.choose_pos hlk'
  let U : (t : G) → Finset (Fin 3 → ZMod p) := fun t =>
    (exists_inj_slice_subset hcap t.1 k (mem_filter.mp t.2).2).choose
  have hU_spec : ∀ t : G, U t ⊆ B.filter (fun x => x 0 = t.1) ∧
      (U t).card = k' ∧ Set.InjOn (fun x : Fin 3 → ZMod p => x 1) (U t : Set _) := fun t =>
    (exists_inj_slice_subset hcap t.1 k (mem_filter.mp t.2).2).choose_spec
  let Slice (t : G) := { A : Finset (Fin 3 → ZMod p) // A ∈ (U t).powersetCard l }
  let Ω := (t : G) → Slice t
  let Tof : Ω → Finset (Fin 3 → ZMod p) := fun ω =>
    Finset.univ.biUnion fun t : G => (ω t).1
  have hTof_sub : ∀ ω, Tof ω ⊆ B := by
    intro ω x hx
    obtain ⟨t, _, hxt⟩ := Finset.mem_biUnion.mp hx
    have hxU : x ∈ U t := (Finset.mem_powersetCard.mp (ω t).2).1 hxt
    exact (Finset.mem_filter.mp ((hU_spec t).1 hxU)).1
  have hTof_slice : ∀ ω (t : ZMod p),
      (Tof ω).filter (fun x => x 0 = t) = if h : t ∈ G then (ω ⟨t, h⟩).1 else ∅ := by
    intro ω t
    ext x
    simp only [Finset.mem_filter, Tof, Finset.mem_biUnion, Finset.mem_univ, true_and]
    split_ifs with ht
    · constructor
      · rintro ⟨⟨s, hxs⟩, hx0⟩
        have hs0 : x 0 = s.1 :=
          (Finset.mem_filter.mp ((hU_spec s).1 ((Finset.mem_powersetCard.mp (ω s).2).1 hxs))).2
        have hst : s = ⟨t, ht⟩ := Subtype.ext (hs0.symm.trans hx0)
        subst hst
        exact hxs
      · intro hxt
        have ht0 : x 0 = t :=
          (Finset.mem_filter.mp ((hU_spec ⟨t, ht⟩).1
            ((Finset.mem_powersetCard.mp (ω ⟨t, ht⟩).2).1 hxt))).2
        exact ⟨⟨⟨t, ht⟩, hxt⟩, ht0⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro ⟨s, hxs⟩ hx0
      have hs0 : x 0 = s.1 :=
        (Finset.mem_filter.mp ((hU_spec s).1 ((Finset.mem_powersetCard.mp (ω s).2).1 hxs))).2
      exact ht (hx0 ▸ hs0 ▸ s.2)
  have hTof_card : ∀ ω, (Tof ω).card = G.card * l := by
    intro ω
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := univ) (fun _ _ => mem_univ _)]
    have hterm : ∀ t : ZMod p, ((Tof ω).filter fun x => x 0 = t).card = if t ∈ G then l else 0 := by
      intro t
      rw [hTof_slice]
      split_ifs with ht
      · exact (Finset.mem_powersetCard.mp (ω ⟨t, ht⟩).2).2
      · simp
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    simp [G]
  have hΩ_card : (Fintype.card Ω : ℝ) = ∏ _t : G, (k'.choose l : ℝ) := by
    have hnat : Fintype.card Ω = ∏ t : G, Fintype.card (Slice t) := Fintype.card_pi
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Fintype.card_coe, Finset.card_powersetCard, (hU_spec t).2.1]
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := by
    rw [hΩ_card]
    exact Finset.prod_pos fun _ _ => by exact_mod_cast hchoose_pos
  obtain ⟨P, hPcard, hPmem⟩ := exists_poly_cover p
  let Pnz := P.filter fun F => F ≠ 0 ∧ F.totalDegree ≤ 3
  have hPnz_card : Pnz.card ≤ p ^ 64 := (Finset.card_filter_le _ _).trans hPcard
  let Bad (F : MvPolynomial (Fin 3) (ZMod p)) : Finset Ω :=
    univ.filter fun ω => K_out * p * (G.card * l) ^ 3 < ((Tof ω).filter fun x => eval x F = 0).card ^ 4
  have hBad_bound : ∀ F ∈ Pnz, ((Bad F).card : ℝ) ≤ (Fintype.card Ω : ℝ) * Real.exp (-(p : ℝ) / 2) := by
    intro F hF
    obtain ⟨_, hFne, hFdeg⟩ := Finset.mem_filter.mp hF
    let Z : Finset (Fin 3 → ZMod p) := B.filter fun x => eval x F = 0
    let Zt (t : G) : Finset (Fin 3 → ZMod p) := (U t).filter fun x => eval x F = 0
    have hZt_sub : ∀ t : G, Zt t ⊆ U t := fun t => Finset.filter_subset _ _
    have hTof_Z : ∀ ω : Ω,
        ((Tof ω).filter fun x => eval x F = 0).card =
          ∑ t : G, ((ω t).1 ∩ Zt t).card := by
      intro ω
      have heq : ((Tof ω).filter fun x => eval x F = 0) =
          Finset.univ.biUnion fun t : G => (ω t).1 ∩ Zt t := by
        ext x
        simp only [Finset.mem_filter, Tof, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_inter, Zt]
        constructor
        · rintro ⟨⟨t, hxt⟩, hev⟩
          exact ⟨t, hxt, (Finset.mem_powersetCard.mp (ω t).2).1 hxt, hev⟩
        · rintro ⟨t, hxt, _, hev⟩
          exact ⟨⟨t, hxt⟩, hev⟩
      rw [heq, Finset.card_biUnion]
      intro t₁ _ t₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
      have h1 := (Finset.mem_filter.mp ((hU_spec t₁).1 (Finset.mem_filter.mp (Finset.mem_inter.mp hx₁).2).1)).2
      have h2 := (Finset.mem_filter.mp ((hU_spec t₂).1 (Finset.mem_filter.mp (Finset.mem_inter.mp hx₂).2).1)).2
      exact Subtype.ext (h1.symm.trans h2)
    have hZt_sum_le : ∑ t : G, (Zt t).card ≤ Z.card := by
      have hsub : (Finset.univ.biUnion fun t : G => Zt t) ⊆ Z := by
        intro x hx
        obtain ⟨t, _, hxt⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hxU, hev⟩ := Finset.mem_filter.mp hxt
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ((hU_spec t).1 hxU)).1, hev⟩
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset G) Zt := by
        intro t₁ _ t₂ _ hne
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
        have h1 := (Finset.mem_filter.mp ((hU_spec t₁).1 (Finset.mem_filter.mp hx₁).1)).2
        have h2 := (Finset.mem_filter.mp ((hU_spec t₂).1 (Finset.mem_filter.mp hx₂).1)).2
        exact Subtype.ext (h1.symm.trans h2)
      calc
        ∑ t : G, (Zt t).card = (Finset.univ.biUnion Zt).card := (Finset.card_biUnion hdisj).symm
        _ ≤ Z.card := Finset.card_le_card hsub
    set z : ℝ := Real.exp 1 - 1
    set μ : ℝ := ((l : ℝ) / (k' : ℝ)) * (∑ t : G, ((Zt t).card : ℝ))
    have hMGF : ∑ ω : Ω, Real.exp (((Tof ω).filter fun x => eval x F = 0).card : ℝ) ≤
        (Fintype.card Ω : ℝ) * Real.exp (μ * z) := by
      calc
        ∑ ω : Ω, Real.exp (((Tof ω).filter fun x => eval x F = 0).card : ℝ)
            = ∑ ω : Ω, ∏ t : G, Real.exp (((ω t).1 ∩ Zt t).card : ℝ) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [hTof_Z ω, Nat.cast_sum, Real.exp_sum]
        _ = ∏ t : G, ∑ A : Slice t, Real.exp ((A.1 ∩ Zt t).card : ℝ) :=
              (Fintype.prod_sum (fun (t : G) (A : Slice t) =>
                Real.exp ((A.1 ∩ Zt t).card : ℝ))).symm
        _ = ∏ t : G, ∑ A ∈ (U t).powersetCard l, Real.exp ((A ∩ Zt t).card : ℝ) := by
              refine Finset.prod_congr rfl fun t _ => ?_
              exact Finset.sum_coe_sort ((U t).powersetCard l)
                (fun A => Real.exp ((A ∩ Zt t).card : ℝ))
        _ ≤ ∏ t : G, ((k'.choose l : ℝ) *
              Real.exp ((l : ℝ) * ((Zt t).card : ℝ) / (k' : ℝ) * z)) := by
              refine Finset.prod_le_prod (fun t _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_
              intro t _
              have hcard_t : (U t).card = k' := (hU_spec t).2.1
              have hbound := hypergeom_mgf_le (U t) (Zt t) (hZt_sub t) l
                (by rw [hcard_t]; exact hlk') (by rw [hcard_t]; exact hk'_pos)
              simpa only [hcard_t, z] using hbound
        _ = (∏ _t : G, (k'.choose l : ℝ)) *
              (∏ t : G, Real.exp ((l : ℝ) * ((Zt t).card : ℝ) / (k' : ℝ) * z)) :=
              Finset.prod_mul_distrib
        _ = (Fintype.card Ω : ℝ) * Real.exp (μ * z) := by
              rw [← hΩ_card, ← Real.exp_sum]
              congr 2
              simp only [μ]
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun t _ => by ring
    set M : ℝ := Real.sqrt (Real.sqrt ((K_out * p * (G.card * l) ^ 3 : ℕ) : ℝ))
    have hμ_nonneg : 0 ≤ μ :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have hZtR : (∑ t : G, ((Zt t).card : ℝ)) ≤ (Z.card : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hZt_sum_le
      rwa [Nat.cast_sum] at h
    have hμ_le_raw : μ ≤ ((l : ℝ) / (k' : ℝ)) * (Z.card : ℝ) :=
      mul_le_mul_of_nonneg_left hZtR (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hZ4_nat : Z.card ^ 4 ≤ K_in * p * (G.card * k) ^ 3 := by
      have h := hC F hFne hFdeg
      rwa [hBcard] at h
    obtain ⟨_, hM4, hexp_le⟩ := chernoff_exponent_le
      hpG hl2 hk_pos hk'_pos (by omega : k ≤ 2 * k') hKout_pos hKratio hZ4_nat
      hμ_nonneg hμ_le_raw
    have hmarkov : ((Bad F).card : ℝ) * Real.exp M ≤ (Fintype.card Ω : ℝ) * Real.exp (μ * z) := by
      calc
        ((Bad F).card : ℝ) * Real.exp M
            = ∑ _ω ∈ Bad F, Real.exp M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ Bad F, Real.exp (((Tof ω).filter fun x => eval x F = 0).card : ℝ) := by
              refine Finset.sum_le_sum fun ω hω => Real.exp_le_exp.mpr ?_
              have hlt_nat := (Finset.mem_filter.mp hω).2
              have hlt_real : M ^ 4 ≤ (((Tof ω).filter fun x => eval x F = 0).card : ℝ) ^ 4 := by
                rw [hM4]
                have hle := Nat.cast_le (α := ℝ).mpr hlt_nat.le
                simpa only [Nat.cast_pow] using hle
              exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Nat.cast_nonneg _) hlt_real
        _ ≤ ∑ ω : Ω, Real.exp (((Tof ω).filter fun x => eval x F = 0).card : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
        _ ≤ (Fintype.card Ω : ℝ) * Real.exp (μ * z) := hMGF
    calc
      ((Bad F).card : ℝ)
          = ((Bad F).card : ℝ) * Real.exp M * Real.exp (-M) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ ((Fintype.card Ω : ℝ) * Real.exp (μ * z)) * Real.exp (-M) :=
            mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos _).le
      _ = (Fintype.card Ω : ℝ) * Real.exp (μ * z - M) := by
            rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ (Fintype.card Ω : ℝ) * Real.exp (-(p : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hΩ_pos.le
  let AllBad : Finset Ω := Pnz.biUnion Bad
  have hAllBad_lt : (AllBad.card : ℝ) < Fintype.card Ω := by
    have hbiUnion_nat : AllBad.card ≤ ∑ F ∈ Pnz, (Bad F).card := Finset.card_biUnion_le
    have hbiUnion_real : (AllBad.card : ℝ) ≤ ∑ F ∈ Pnz, ((Bad F).card : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hbiUnion_nat
      rwa [Nat.cast_sum] at h
    calc
      (AllBad.card : ℝ)
          ≤ ∑ F ∈ Pnz, ((Bad F).card : ℝ) := hbiUnion_real
      _ ≤ ∑ _F ∈ Pnz, (Fintype.card Ω : ℝ) * Real.exp (-(p : ℝ) / 2) :=
            Finset.sum_le_sum fun F hF => hBad_bound F hF
      _ = (Pnz.card : ℝ) * ((Fintype.card Ω : ℝ) * Real.exp (-(p : ℝ) / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((p : ℝ) ^ 64) * ((Fintype.card Ω : ℝ) * Real.exp (-(p : ℝ) / 2)) := by
            have hPnzR : (Pnz.card : ℝ) ≤ (p : ℝ) ^ 64 := by
              have h := Nat.cast_le (α := ℝ).mpr hPnz_card
              simpa only [Nat.cast_pow] using h
            exact mul_le_mul_of_nonneg_right hPnzR
              (mul_nonneg hΩ_pos.le (Real.exp_pos _).le)
      _ = (Fintype.card Ω : ℝ) * ((p : ℝ) ^ 64 * Real.exp (-(p : ℝ) / 2)) := by ring
      _ < (Fintype.card Ω : ℝ) * 1 := mul_lt_mul_of_pos_left htail hΩ_pos
      _ = Fintype.card Ω := mul_one _
  have hAllBad_lt_nat : AllBad.card < (Finset.univ : Finset Ω).card := by
    rw [Finset.card_univ]
    exact Nat.cast_lt (α := ℝ).mp hAllBad_lt
  have hgood_nonempty : (Finset.univ \ AllBad).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ AllBad)]
    omega
  obtain ⟨ω, hω_mem⟩ := hgood_nonempty
  have hω_not_bad : ω ∉ AllBad := (Finset.mem_sdiff.mp hω_mem).2
  refine ⟨Tof ω, hTof_sub ω, meetsLines_subset (hTof_sub ω) hcap, ?_, ?_, hl4, ?_, ?_⟩
  · intro t
    rw [hTof_slice ω t]
    split_ifs with ht
    · left
      exact (Finset.mem_powersetCard.mp (ω ⟨t, ht⟩).2).2
    · right
      simp
  · have hfeq : (univ.filter fun t : ZMod p => ((Tof ω).filter fun x => x 0 = t).card ≠ l) =
        (univ.filter fun t : ZMod p => (B.filter fun x => x 0 = t).card ≠ k) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hTof_slice ω t]
      split_ifs with ht
      · have hTl : ((ω ⟨t, ht⟩).1).card = l := (Finset.mem_powersetCard.mp (ω ⟨t, ht⟩).2).2
        have hBk : (B.filter fun x => x 0 = t).card = k := (Finset.mem_filter.mp ht).2
        simp [hTl, hBk]
      · have hBne : (B.filter fun x => x 0 = t).card ≠ k := by
          intro heq
          exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq⟩)
        have hlne : (0 : ℕ) ≠ l := by omega
        simp [hBne, hlne]
    rw [hfeq]
    exact hd
  · intro t
    rw [hTof_slice ω t]
    split_ifs with ht
    · exact ((hU_spec ⟨t, ht⟩).2.2).mono (Finset.mem_powersetCard.mp (ω ⟨t, ht⟩).2).1
    · simp
  · intro F hFne hFdeg
    have hFPnz : F ∈ Pnz := Finset.mem_filter.mpr ⟨hPmem F hFdeg, hFne, hFdeg⟩
    have hnot : ω ∉ Bad F := fun hbad =>
      hω_not_bad (Finset.mem_biUnion.mpr ⟨F, hFPnz, hbad⟩)
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    rwa [hTof_card ω]

end Green68H3Proof

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H1_R2.H3 := by
  intro p hp B k K hk64 hklarge hcap hu hd hk hC htail
  dsimp only
  set l := k.sqrt / 4
  have hsqrt8 : 8 ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
  have hl2 : 2 ≤ l := by dsimp [l]; omega
  have hsqrt_le_self : k.sqrt ≤ k := Nat.sqrt_le_self k
  have h2l : 2 * l ≤ k + 1 := by dsimp [l]; omega
  have h4l_le : 4 * l ≤ k.sqrt := by dsimp [l]; omega
  have hsq_k : k.sqrt * k.sqrt ≤ k := Nat.sqrt_le k
  have hl4 : 4 * l ^ 2 ≤ p := by
    have hsq : (4 * l) ^ 2 ≤ k.sqrt * k.sqrt := by
      have := Nat.mul_le_mul h4l_le h4l_le
      simpa [sq] using this
    nlinarith
  have hKout_pos : 1 ≤ 1 := le_rfl
  have hKratio : 12 ^ 4 * 16 * K * l ≤ 1 * k := by
    have h24 : (12 : ℕ) ^ 4 * 16 = 24 ^ 4 := by norm_num
    rw [h24]
    have hKsqrt : 24 ^ 4 * K ≤ k.sqrt :=
      Nat.le_sqrt.mpr (by simpa [sq] using hklarge)
    have hl_sqrt : l ≤ k.sqrt := by dsimp [l]; omega
    have hmul : (24 ^ 4 * K) * l ≤ k.sqrt * k.sqrt := Nat.mul_le_mul hKsqrt hl_sqrt
    nlinarith
  obtain ⟨T, hT1, hT2, hT3, hT4, hT5, hT6, hT7⟩ :=
    Green68H3Proof.exists_sampled_subcap p B k l K 1
      hcap hu hd hl2 h2l hl4 hKout_pos hKratio hC htail
  refine ⟨T, hT1, hT2, hT3, hT4, hT5, hT6, ?_⟩
  intro F hFne hFdeg
  simpa only [one_mul] using hT7 F hFne hFdeg
