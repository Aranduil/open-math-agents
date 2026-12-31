import OMAStatements.S_mo_92437

-- Reduction mo-92437.R1 of On the class number II
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_92437_R1

open OMA.S_mo_92437
open Finset ZMod Filter Topology
open scoped Classical ComplexConjugate

-- Encode h ∈ [1,n] as h - 1 modulo n. For d = p or 3p with d ≡ 7 mod 8,
-- the discriminant -d is fundamental and the quadratic character takes 2 to 1.
-- The first hypothesis is the needed consequence of the quadratic class number
-- formula (D. A. Marcus, Number Fields, 2nd ed., Theorem 47 and Ch. 7 Ex. 21).
-- The two distribution estimates below concern only finite Jacobi sums.
--
-- The quadratic excess formula for the selected negative fundamental discriminants.
-- Only values above one are needed here.
def H1 : Prop :=
  ∀ d : ℕ, d % 8 = 7 → (Nat.Prime d ∨ ∃ p : ℕ, Nat.Prime p ∧ d = 3 * p) →
    let h := (∑ a ∈ Icc 1 (d / 2), jacobiSym (a : ℤ) d).natAbs
    1 < h → IsQuadraticClassNumber h

-- Coarse first moments in cyclic arithmetic progressions.
-- Both the step q and the relative length α are fixed before the limit.
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
  ∀ q : ℕ, 0 < q → ∀ α : ℝ, 0 < α → ∀ᶠ N : ℕ in atTop,
    let n := N + 1
    let w := fun d : ℕ => (∑ a ∈ Icc 1 (d / 2), jacobiSym (a : ℤ) d).natAbs
    let A := (Icc 1 (9 * n ^ 2)).filter fun d =>
      d % 8 = 7 ∧ (Nat.Prime d ∨ ∃ p : ℕ, Nat.Prime p ∧ d = 3 * p) ∧
        1 ≤ w d ∧ w d ≤ n
    let f := fun d => ((w d - 1 : ℕ) : ZMod n)
    let T := Finset.range (⌊α * n⌋₊ + 1)
    ((univ.filter fun x : ZMod n =>
      (∑ t ∈ T, (n : ℝ) * ((A.filter fun d => f d = x + (t : ZMod n) * q).card : ℝ)) <
      T.card * (c * ((A.card : ℝ) + 1))).card : ℝ) ≤ ε * n

-- Mean-square cancellation outside boundedly many frequencies near rationals
-- with a common fixed denominator. A small exceptional set may be discarded.
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ q : ℕ, 0 < q ∧ ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
    let n := N + 1
    let w := fun d : ℕ => (∑ a ∈ Icc 1 (d / 2), jacobiSym (a : ℤ) d).natAbs
    let A := (Icc 1 (9 * n ^ 2)).filter fun d =>
      d % 8 = 7 ∧ (Nat.Prime d ∨ ∃ p : ℕ, Nat.Prime p ∧ d = 3 * p) ∧
        1 ≤ w d ∧ w d ≤ n
    let f := fun d => ((w d - 1 : ℕ) : ZMod n)
    ∃ C : Finset ℕ, C ⊆ A ∧ (A.card : ℝ) - C.card ≤ η * ((A.card : ℝ) + 1) ∧
    ∃ S : Finset (ZMod n), (S.card : ℝ) ≤ B ∧
      (∀ k ∈ S, (n : ℝ) * ‖stdAddChar ((q : ZMod n) * k) - 1‖ ≤ B) ∧
      ∑ k ∈ Sᶜ, ‖∑ d ∈ C, stdAddChar (-(f d * k))‖ ^ 2 ≤ η * ((C.card : ℝ) + 1) ^ 2

lemma qcn_one : IsQuadraticClassNumber 1 := by
  let : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  refine ⟨CyclotomicField 3 ℚ, inferInstance, inferInstance, ?_, ?_⟩
  · rw [IsCyclotomicExtension.Rat.finrank 3]
    decide
  · exact NumberField.classNumber_eq_one_iff.mpr (IsCyclotomicExtension.Rat.three_pid _)

lemma rho_eq (x : ℝ) (hx : 0 ≤ x) :
    ρ x = ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ IsQuadraticClassNumber n)).card := by
  classical
  unfold ρ
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
    Nat.le_floor_iff hx, and_assoc]

variable {n : ℕ} [NeZero n]

lemma char_norm (x : ZMod n) : ‖stdAddChar x‖ = 1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _

lemma char_conj (x : ZMod n) : conj (stdAddChar x) = stdAddChar (-x) := by
  rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

-- Parseval with the unnormalized transform, obtained from Fourier inversion.
lemma energy_id (r : ZMod n → ℂ) :
    ∑ k, ‖dft r k‖ ^ 2 = (n : ℝ) * ∑ x, ‖r x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self]
  calc
    _ = ∑ x, conj (r x) * dft (dft r) (-x) := by
      conv_lhs => enter [2, k, 1, 2]; rw [dft_apply]
      simp only [map_sum, smul_eq_mul, map_mul, char_conj, neg_neg, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [dft_apply, Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [smul_eq_mul, mul_neg, neg_neg]
      rw [mul_comm x k]
      ring
    _ = _ := by
      rw [dft_dft, Finset.mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [neg_neg, smul_eq_mul]
      ring

lemma dft_delta (r : ZMod n → ℂ) (a k : ZMod n) :
    dft (fun x => r (x + a) - r x) k =
      (stdAddChar (a * k) - 1) * dft r k := by
  have h : dft (fun x => r (x+a)) k = stdAddChar (a*k) * dft r k := by
    rw [dft_apply, dft_apply, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, smul_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  change dft ((fun x => r (x + a)) - r) k = _
  rw [map_sub, Pi.sub_apply, h, sub_mul, one_mul]

lemma char_step (a : ZMod n) (t : ℕ) :
    ‖stdAddChar ((t : ZMod n) * a) - 1‖ ≤ (t : ℝ) * ‖stdAddChar a - 1‖ := by
  induction t with
  | zero => simp [AddChar.map_zero_eq_one]
  | succ t ih =>
    rw [Nat.cast_succ, add_mul, one_mul, AddChar.map_add_eq_mul, Nat.cast_succ, add_mul, one_mul]
    calc
      _ = ‖(stdAddChar ((t : ZMod n) * a) - 1) * stdAddChar a + (stdAddChar a - 1)‖ := by
        congr 1
        ring
      _ ≤ _ := by
        apply (norm_add_le _ _).trans
        rw [norm_mul, char_norm, mul_one]
        exact add_le_add_left ih _

lemma dft_fiber (A : Finset ℕ) (f : ℕ → ZMod n) (k : ZMod n) :
    dft (fun x => ((A.filter fun d => f d = x).card : ℂ)) k =
      ∑ d ∈ A, stdAddChar (-(f d * k)) := by
  rw [dft_apply, ← Finset.sum_fiberwise A f]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∑ d ∈ A with f d = x, stdAddChar (-(f d * k)) =
      ∑ _d ∈ A with f _d = x, stdAddChar (-(x * k)) := by
    refine sum_congr rfl fun d hd => ?_
    rw [(mem_filter.mp hd).2]
  rw [h, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, mul_comm]

-- On S a translation by tq has phase error at most αB. On the complement
-- the trivial phase bound of two costs four times the residual energy.
lemma shift_bound (r : ZMod n → ℂ) (q : ZMod n) (S : Finset (ZMod n))
    (P B η α : ℝ) (hB : 0 ≤ B) (ha : 0 ≤ α)
    (hcard : (S.card : ℝ) ≤ B) (hsize : ∀ k, ‖dft r k‖ ≤ P)
    (hmajor : ∀ k ∈ S, (n : ℝ) * ‖stdAddChar (q * k) - 1‖ ≤ B)
    (htail : ∑ k ∈ Sᶜ, ‖dft r k‖ ^ 2 ≤ η * P ^ 2)
    (t : ℕ) (ht : (t : ℝ) ≤ α * n) :
    (n : ℝ) * ∑ x, ‖r (x + (t : ZMod n) * q) - r x‖ ^ 2 ≤
      (B * (α * B) ^ 2 + 4 * η) * P ^ 2 := by
  rw [← energy_id (fun x => r (x + (t : ZMod n) * q) - r x)]
  let F := fun k => ‖(stdAddChar ((t : ZMod n) * q * k) - 1) * dft r k‖ ^ 2
  simp only [dft_delta]
  change ∑ k, F k ≤ _
  rw [← Finset.sum_add_sum_compl S]
  have hm : ∑ k ∈ S, F k ≤ B * (α * B * P) ^ 2 := by
    calc
      _ ≤ ∑ _k ∈ S, (α * B * P) ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h : ‖stdAddChar ((t : ZMod n) * q * k) - 1‖ ≤ α * B := by
          rw [mul_assoc]
          refine (char_step (q * k) t).trans ?_
          calc
            _ ≤ α * n * ‖stdAddChar (q * k) - 1‖ := by gcongr
            _ ≤ _ := by rw [mul_assoc]; gcongr; exact hmajor k hk
        unfold F
        rw [norm_mul]
        gcongr
        exact hsize k
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
  have he : ∑ k ∈ Sᶜ, F k ≤ 4 * (η * P ^ 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 4))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h : ‖stdAddChar ((t : ZMod n) * q * k) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [char_norm, norm_one]
      norm_num
    unfold F
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (stdAddChar ((t : ZMod n) * q * k) - 1)]) (sq_nonneg _)
  exact (add_le_add hm he).trans_eq (by ring)

-- A zero with an adequate window sum forces a large squared difference
-- along the shifts, by Cauchy-Schwarz. Sum this cost over all such zeros.
lemma count_zeros (r : ZMod n → ℂ) (T : Finset ℕ) (a : ℕ → ZMod n)
    (P c ε : ℝ) (hp : 0 < P) (hc : 0 < c) (hT : 0 < T.card)
    (hbad : ((univ.filter fun x : ZMod n =>
      (∑ t ∈ T, (n : ℝ) * ‖r (x + a t)‖) < T.card * (c * P)).card : ℝ) ≤ ε * n)
    (hdiff : ∀ t ∈ T, (n : ℝ) * ∑ x, ‖r (x + a t) - r x‖ ^ 2 ≤ ε * c ^ 2 * P ^ 2) :
    ((univ.filter fun x => r x = 0).card : ℝ) ≤ 2 * ε * n := by
  let L := fun x => ∑ t ∈ T, (n : ℝ) * ‖r (x + a t)‖
  let U := univ.filter fun x => r x = 0 ∧ T.card * (c * P) ≤ L x
  let V := univ.filter fun x => L x < T.card * (c * P)
  have hTp : (0 : ℝ) < T.card := by exact_mod_cast hT
  have hrow (x) (hx : x ∈ U) :
      (T.card : ℝ) * (c * P) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ t ∈ T, ‖r (x + a t) - r x‖ ^ 2 := by
    obtain ⟨hx0, hx1⟩ := (mem_filter.mp hx).2
    have hs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (n : ℝ))
      (fun t => ‖r (x + a t)‖)
    rw [sum_const, nsmul_eq_mul] at hs
    simp only [hx0, sub_zero]
    apply le_of_mul_le_mul_left _ hTp
    calc
      _ = (T.card * (c * P)) ^ 2 := by ring
      _ ≤ L x ^ 2 := by gcongr
      _ ≤ _ := hs.trans_eq (by ring)
  have hU : (U.card : ℝ) ≤ ε * n := by
    apply le_of_mul_le_mul_right _ (show 0 < (T.card : ℝ) * (c * P) ^ 2 by positivity)
    calc
      _ = ∑ _x ∈ U, (T.card : ℝ) * (c * P) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ U, (n : ℝ) ^ 2 * ∑ t ∈ T, ‖r (x + a t) - r x‖ ^ 2 :=
          Finset.sum_le_sum hrow
      _ ≤ ∑ x, (n : ℝ) ^ 2 * ∑ t ∈ T, ‖r (x + a t) - r x‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ = (n : ℝ) * ∑ t ∈ T, (n : ℝ) * ∑ x, ‖r (x + a t) - r x‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum, sq, mul_assoc]
      _ ≤ (n : ℝ) * ∑ _t ∈ T, ε * c ^ 2 * P ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdiff) (by positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hall : (univ.filter fun x => r x = 0) ⊆ U ∪ V := by
    intro x hx
    rw [mem_union]
    rcases le_or_gt (T.card * (c * P)) (L x) with h | h
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2, h⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hb : (V.card : ℝ) ≤ ε * n := hbad
  have hh := (card_le_card hall).trans (card_union_le U V)
  calc
    _ ≤ (U.card : ℝ) + V.card := by exact_mod_cast hh
    _ ≤ _ := by linarith

lemma small_width (B δ : ℝ) (hδ : 0 < δ) :
    ∃ α : ℝ, 0 < α ∧ B * (α * B) ^ 2 ≤ δ := by
  have h : Continuous (fun a : ℝ => B * (a * B) ^ 2) := by fun_prop
  have hh : ∀ᶠ a in 𝓝[>] (0 : ℝ), B * (a * B) ^ 2 < δ :=
    ((h.continuousWithinAt : ContinuousWithinAt (fun a : ℝ => B * (a * B) ^ 2) (Set.Ioi 0) 0).tendsto.eventually
      (gt_mem_nhds (by simpa using hδ)))
  have hm : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, ha'⟩ := (hm.and hh).exists
  exact ⟨a, ha, ha'.le⟩

-- Apply the energy inequality to the multiplicities of f on A.
lemma holes (A : Finset ℕ) (f : ℕ → ZMod n)
    (q : ℕ) (S : Finset (ZMod n)) (B c ε α : ℝ)
    (hB : 0 ≤ B) (hc : 0 < c) (ha : 0 < α)
    (hα : B * (α * B) ^ 2 ≤ ε * c ^ 2 / 2)
    (hcard : (S.card : ℝ) ≤ B)
    (hmajor : ∀ k ∈ S, (n : ℝ) * ‖stdAddChar ((q : ZMod n) * k) - 1‖ ≤ B)
    (htail : ∑ k ∈ Sᶜ, ‖∑ d ∈ A, stdAddChar (-(f d * k))‖ ^ 2 ≤
      (ε * c ^ 2 / 8) * ((A.card : ℝ) + 1) ^ 2)
    (hbad : let T := Finset.range (⌊α * n⌋₊ + 1)
            ((univ.filter fun x : ZMod n =>
              (∑ t ∈ T, (n : ℝ) *
                ((A.filter fun d => f d = x + (t : ZMod n) * q).card : ℝ)) <
              T.card * (c * ((A.card : ℝ) + 1))).card : ℝ) ≤ ε * n) :
    ((univ.filter fun x => ∀ d ∈ A, f d ≠ x).card : ℝ) ≤ 2 * ε * n := by
  let T := Finset.range (⌊α * n⌋₊ + 1)
  let r := fun x => ((A.filter fun d => f d = x).card : ℂ)
  let P := (A.card : ℝ) + 1
  have hr (k) : dft r k = ∑ d ∈ A, stdAddChar (-(f d * k)) := dft_fiber A f k
  have hsize (k) : ‖dft r k‖ ≤ P := by
    rw [hr]
    apply (norm_sum_le _ _).trans
    simp [P]
  have ht : ∑ k ∈ Sᶜ, ‖dft r k‖ ^ 2 ≤ ε * c ^ 2 / 8 * P ^ 2 := by
    simp_rw [hr]
    exact htail
  have hsub : (univ.filter fun x => ∀ d ∈ A, f d ≠ x) ⊆ univ.filter fun x => r x = 0 := by
    intro x hx
    have he : (A.filter fun d => f d = x) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, by simp [r, he]⟩
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  apply count_zeros r T (fun t => (t : ZMod n) * q) P c ε
    (by unfold P; positivity) hc (by simp [T])
  · simpa only [r, Complex.norm_natCast, T, P] using hbad
  · intro t htt
    have hh : (t : ℝ) ≤ α * n := by
      have htt := Finset.mem_range.mp htt
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ htt)).trans (Nat.floor_le (by positivity))
    have hd := shift_bound r q S P B (ε * c ^ 2 / 8) α hB ha.le hcard hsize hmajor ht t hh
    apply hd.trans
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

lemma rho_bound (x : ℝ) (hx : 0 ≤ x) (hn : ⌊x⌋₊ ≤ n)
    (A : Finset ℕ) (w : ℕ → ℕ)
    (hw : ∀ d ∈ A, 1 ≤ w d ∧ w d ≤ n ∧ IsQuadraticClassNumber (w d)) :
    ρ x ≤ (univ.filter fun y : ZMod n => ∀ d ∈ A, ((w d - 1 : ℕ) : ZMod n) ≠ y).card := by
  rw [rho_eq x hx]
  apply Finset.card_le_card_of_injOn (fun m => ((m - 1 : ℕ) : ZMod n))
  · intro m hm
    obtain ⟨hmem, hmiss⟩ := mem_filter.mp hm
    obtain ⟨hm1, hm2⟩ := mem_Icc.mp hmem
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro d hd he
    obtain ⟨hd1, hd2, hq⟩ := hw d hd
    have h := congrArg ZMod.val he
    simp only [ZMod.val_natCast_of_lt (show w d - 1 < n by omega),
      ZMod.val_natCast_of_lt (show m - 1 < n by omega)] at h
    exact hmiss ((show w d = m by omega) ▸ hq)
  · intro a ha b hb e
    obtain ⟨ha1, ha2⟩ := mem_Icc.mp (mem_filter.mp ha).1
    obtain ⟨hb1, hb2⟩ := mem_Icc.mp (mem_filter.mp hb).1
    have h := congrArg ZMod.val e
    simp only [ZMod.val_natCast_of_lt (show a - 1 < n by omega),
      ZMod.val_natCast_of_lt (show b - 1 < n by omega)] at h
    omega

-- Summing over all starting positions counts each deleted contribution once
-- per shift, including when a progression wraps around the cyclic group.
lemma trim_windows (A C : Finset ℕ) (hCA : C ⊆ A) (f : ℕ → ZMod n)
    (T : Finset ℕ) (hT : 0 < T.card) (a : ℕ → ZMod n)
    (c ε : ℝ) (hc : 0 < c)
    (hloss : ((A.card : ℝ) - C.card) ≤ (ε * c / 4) * ((A.card : ℝ) + 1))
    (hbad : ((univ.filter fun x : ZMod n =>
      (∑ t ∈ T, (n : ℝ) * ((A.filter fun d => f d = x + a t).card : ℝ)) <
      T.card * (c * ((A.card : ℝ) + 1))).card : ℝ) ≤ ε / 2 * n) :
    ((univ.filter fun x : ZMod n =>
      (∑ t ∈ T, (n : ℝ) * ((C.filter fun d => f d = x + a t).card : ℝ)) <
      T.card * (c / 2 * ((C.card : ℝ) + 1))).card : ℝ) ≤ ε * n := by
  let W := fun (D : Finset ℕ) x =>
    ∑ t ∈ T, (n : ℝ) * ((D.filter fun d => f d = x + a t).card : ℝ)
  have total (D : Finset ℕ) : ∑ x, W D x = (T.card : ℝ) * (n * (D.card : ℝ)) := by
    unfold W
    rw [Finset.sum_comm]
    have hv (t : ℕ) :
        ∑ x, ((D.filter fun d => f d = x + a t).card : ℝ) = D.card := by
      calc
        _ = ∑ y, ((D.filter fun d => f d = y).card : ℝ) :=
          Fintype.sum_equiv (Equiv.addRight (a t)) _ _ fun x => rfl
        _ = _ := by
          exact_mod_cast (by simpa using
            Finset.sum_card_fiberwise_eq_card_filter D univ f :
              ∑ y, (D.filter fun d => f d = y).card = D.card)
    simp_rw [← Finset.mul_sum, hv]
    rw [sum_const, nsmul_eq_mul]
    ring
  have mono (x) : W C x ≤ W A x := by
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hCA))
  let L := (T.card : ℝ) * (c / 2 * ((A.card : ℝ) + 1))
  have hL : 0 < L := by unfold L; positivity
  let E := univ.filter fun x => L ≤ W A x - W C x
  have hE : (E.card : ℝ) ≤ ε / 2 * n := by
    apply le_of_mul_le_mul_right _ hL
    calc
      _ = ∑ _x ∈ E, L := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ E, (W A x - W C x) :=
        sum_le_sum fun _ hx => (mem_filter.mp hx).2
      _ ≤ ∑ x, (W A x - W C x) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun x _ _ => sub_nonneg.mpr (mono x))
      _ = T.card * (n : ℝ) * ((A.card : ℝ) - C.card) := by
        rw [sum_sub_distrib, total, total]
        ring
      _ ≤ T.card * (n : ℝ) * (ε * c / 4 * ((A.card : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hloss (by positivity)
      _ = _ := by unfold L; ring
  let V := univ.filter fun x => W A x < T.card * (c * ((A.card : ℝ) + 1))
  let U := univ.filter fun x => W C x < T.card * (c / 2 * ((C.card : ℝ) + 1))
  have sub : U ⊆ V ∪ E := by
    intro x hx
    have h := (mem_filter.mp hx).2
    rw [mem_union]
    by_cases hv : W A x < T.card * (c * ((A.card : ℝ) + 1))
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hv⟩)
    have hcap : W C x < L := by
      refine lt_of_lt_of_le h ?_
      unfold L
      gcongr
    right
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    unfold L at hcap ⊢
    linarith
  have hV : (V.card : ℝ) ≤ ε / 2 * n := hbad
  have hcard : (U.card : ℝ) ≤ (V.card : ℝ) + E.card := by
    exact_mod_cast (card_le_card sub).trans (card_union_le V E)
  change (U.card : ℝ) ≤ _
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_92437.main := by
  intro h1 h2 h3
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := δ / 8
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨c, hc, lower⟩ := h2 (ε / 2) (by positivity)
  let η := min (ε * c / 4) (ε * (c / 2) ^ 2 / 8)
  obtain ⟨q, hq, B, hB, minor⟩ := h3 η (by unfold η; positivity)
  obtain ⟨α, ha, hα⟩ := small_width B (ε * (c / 2) ^ 2 / 2) (by positivity)
  have hf : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ), hf.eventually (lower q hq α ha),
    hf.eventually minor] with x hx hlow hminor
  let n := ⌊x⌋₊ + 1
  let w := fun d : ℕ => (∑ a ∈ Icc 1 (d / 2), jacobiSym (a : ℤ) d).natAbs
  let A := (Icc 1 (9 * n ^ 2)).filter fun d =>
    d % 8 = 7 ∧ (Nat.Prime d ∨ ∃ p : ℕ, Nat.Prime p ∧ d = 3 * p) ∧
      1 ≤ w d ∧ w d ≤ n
  let f := fun d => ((w d - 1 : ℕ) : ZMod n)
  obtain ⟨C, hCA, hloss, S, hS, hm, ht⟩ := hminor
  have hsmall : (A.card : ℝ) - C.card ≤ ε * c / 4 * ((A.card : ℝ) + 1) :=
    hloss.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hrest : ∑ k ∈ Sᶜ, ‖∑ d ∈ C, stdAddChar (-(f d * k))‖ ^ 2 ≤
      ε * (c / 2) ^ 2 / 8 * ((C.card : ℝ) + 1) ^ 2 :=
    ht.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hwindows := trim_windows A C hCA f (range (⌊α * n⌋₊ + 1)) (by simp)
    (fun t => (t : ZMod n) * q) c ε hc hsmall hlow
  have hz := holes C f q S B (c / 2) ε α hB.le (by positivity) ha hα hS hm hrest hwindows
  have hw (d) (hd : d ∈ C) : 1 ≤ w d ∧ w d ≤ n ∧ IsQuadraticClassNumber (w d) := by
    have hdA : d ∈ A := hCA hd
    obtain ⟨hd7, hdp, hpos, hle⟩ := (mem_filter.mp hdA).2
    refine ⟨hpos, hle, ?_⟩
    rcases hpos.eq_or_lt with e | h
    · rw [← e]
      exact qcn_one
    · exact h1 d hd7 hdp h
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hr : (ρ x : ℝ) ≤ 2 * ε * n :=
    (Nat.cast_le.mpr (rho_bound x hx0.le (Nat.le_succ _) C w hw)).trans hz
  have hn : (n : ℝ) ≤ 2 * x := by
    unfold n
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hx0.le]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hx0]
  calc
    _ ≤ 2 * ε * n := hr
    _ ≤ 2 * ε * (2 * x) := by gcongr
    _ < δ * x := by unfold ε; nlinarith [mul_pos hδ hx0]

end OMA.R_mo_92437_R1
