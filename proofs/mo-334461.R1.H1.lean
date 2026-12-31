import OMAReductions.R_mo_334461_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_334461 (FinGrpFun InSigma IsTGroup conv quotVal)

namespace OrderTwoConvolution

open DihedralGroup

private abbrev D := DihedralGroup 3

private def R : Subgroup D := Subgroup.zpowers (r 1)

private theorem card_R : Nat.card R = 3 := by
  rw [R, Nat.card_zpowers, orderOf_r_one]

private theorem card_D : Nat.card D = 6 := DihedralGroup.nat_card

private theorem card_quot_R : Nat.card (D ⧸ R) = 2 := by
  have h := R.card_eq_card_quotient_mul_card_subgroup
  rw [card_D, card_R] at h
  omega

private instance normalR : R.Normal := R.normal_of_index_eq_two card_quot_R

private theorem all_rotations {H : Subgroup D} (h : r 1 ∈ H) (i : ZMod 3) :
    r i ∈ H := by
  have hp := H.pow_mem h i.val
  simpa only [r_pow, one_mul, ZMod.natCast_zmod_val] using hp

private theorem reflection_forces_top {H : Subgroup D} (hn : H.Normal)
    {i : ZMod 3} (hi : sr i ∈ H) : H = ⊤ := by
  have hc := H.mul_mem hi (hn.conj_mem (sr i) hi (r 1))
  have harg : i - 1 + -1 - i = (1 : ZMod 3) := by
    calc
      i - 1 + -1 - i = -(1 : ZMod 3) - 1 := by ring
      _ = 1 := by decide
  have hr : r 1 ∈ H := by
    simpa only [inv_r, r_mul_sr, sr_mul_r, sr_mul_sr, harg] using hc
  apply top_unique
  intro x _
  cases x with
  | r j => exact all_rotations hr j
  | sr j =>
    have h := H.mul_mem hi (all_rotations hr (j - i))
    rwa [sr_mul_r, add_sub_cancel] at h

private theorem le_R_cases {H : Subgroup D} (h : H ≤ R) : H = ⊥ ∨ H = R := by
  have hd := Subgroup.card_dvd_of_le h
  rw [card_R] at hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with hc | hc
  · exact Or.inl (H.eq_bot_of_card_eq hc)
  · exact Or.inr (Subgroup.eq_of_le_of_card_ge h (by rw [card_R, hc]))

private theorem normal_cases {H : Subgroup D} (hn : H.Normal) :
    H = ⊥ ∨ H = R ∨ H = ⊤ := by
  by_cases h : ∃ i : ZMod 3, sr i ∈ H
  · obtain ⟨i, hi⟩ := h
    exact Or.inr (Or.inr (reflection_forces_top hn hi))
  · have hle : H ≤ R := by
      intro x hx
      cases x with
      | r i => exact all_rotations (Subgroup.mem_zpowers _) i
      | sr i => exact (h ⟨i, hx⟩).elim
    rcases le_R_cases hle with hb | hr
    · exact Or.inl hb
    · exact Or.inr (Or.inl hr)

private theorem isT_D : IsTGroup D := by
  intro H hH
  rcases hH.lt_normal with rfl | ⟨K, hk, hle, hlt⟩
  · infer_instance
  · rcases normal_cases hk with rfl | rfl | rfl
    · have he : H = ⊥ := le_bot_iff.mp hle
      subst H
      infer_instance
    · rcases le_R_cases hle with rfl | rfl <;> infer_instance
    · exact (lt_irrefl _ hlt).elim

private noncomputable def test : FinGrpFun := fun K _ _ =>
  if Nat.card K = 1 ∨ Nat.card K = 3 then 1 else 0

private theorem test_inSigma : InSigma test := by
  constructor
  · intro K L _ _ _ _ h
    obtain ⟨e⟩ := h
    simp only [test, Nat.card_congr e.toEquiv]
  · intro K _ _ h
    have hcard := Nat.card_eq_one_iff_unique.mpr ⟨h, inferInstance⟩
    simp only [test, hcard, true_or, if_true]

private abbrev NormalD := {H : Subgroup D // H.Normal}

private def middle : NormalD := ⟨R, normalR⟩
private def bottom : NormalD := ⟨⊥, inferInstance⟩
private def whole : NormalD := ⟨⊤, inferInstance⟩

private theorem convolution_middle (f : FinGrpFun) (hf : InSigma f)
    (hc : conv f test D = conv test f D) : f (D ⧸ R) = 0 := by
  classical
  let _ : Fintype NormalD := Fintype.ofFinite _
  let a : NormalD → ℤ := fun H => f H.1 * quotVal test D H
  let b : NormalD → ℤ := fun H => test H.1 * quotVal f D H
  change (∑ᶠ H, a H) = ∑ᶠ H, b H at hc
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at hc
  have hclasses : (Finset.univ : Finset NormalD) = {bottom, middle, whole} := by
    ext H
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases normal_cases H.2 with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have hbm : bottom ≠ middle := by
    intro h
    have h' := congrArg (fun H : NormalD => Nat.card H.1) h
    change Nat.card (⊥ : Subgroup D) = Nat.card R at h'
    rw [Subgroup.card_bot, card_R] at h'
    contradiction
  have hbw : bottom ≠ whole := by
    intro h
    have h' := congrArg (fun H : NormalD => Nat.card H.1) h
    change Nat.card (⊥ : Subgroup D) = Nat.card (⊤ : Subgroup D) at h'
    rw [Subgroup.card_bot, Subgroup.card_top, card_D] at h'
    contradiction
  have hmw : middle ≠ whole := by
    intro h
    have h' := congrArg (fun H : NormalD => Nat.card H.1) h
    change Nat.card R = Nat.card (⊤ : Subgroup D) at h'
    rw [card_R, Subgroup.card_top, card_D] at h'
    contradiction
  have hexpand (u : NormalD → ℤ) : ∑ H, u H = u bottom + (u middle + u whole) := by
    rw [hclasses, Finset.sum_insert (by simp [hbm, hbw]),
      Finset.sum_insert (by simp [hmw]), Finset.sum_singleton]
  rw [hexpand a, hexpand b] at hc
  -- The trivial and full subgroups exchange their contributions.
  have hb : a bottom = b whole := by
    have hfb := hf.2 (⊥ : Subgroup D) inferInstance
    have hgq := test_inSigma.1 _ _ ⟨QuotientGroup.quotientBot (G := D)⟩
    have hfq := hf.2 (D ⧸ (⊤ : Subgroup D)) QuotientGroup.subsingleton_quotient_top
    have hgt := test_inSigma.1 _ _ ⟨Subgroup.topEquiv (G := D)⟩
    simp only [a, b, bottom, whole, quotVal, hfb, hgq, hfq, hgt, one_mul, mul_one]
  have ht : a whole = b bottom := by
    have hgb := test_inSigma.2 (⊥ : Subgroup D) inferInstance
    have hfq := hf.1 _ _ ⟨QuotientGroup.quotientBot (G := D)⟩
    have hgq := test_inSigma.2 (D ⧸ (⊤ : Subgroup D)) QuotientGroup.subsingleton_quotient_top
    have hft := hf.1 _ _ ⟨Subgroup.topEquiv (G := D)⟩
    simp only [a, b, bottom, whole, quotVal, hgb, hfq, hgq, hft, one_mul, mul_one]
  have hm : a middle = b middle := by omega
  have hzero : test (D ⧸ R) = 0 := by
    norm_num only [test, card_quot_R, false_or, if_false]
  have hone : test R = 1 := by
    norm_num only [test, card_R, false_or, if_true]
  simpa only [a, b, middle, quotVal, hzero, hone, mul_zero, one_mul, eq_comm] using hm

end OrderTwoConvolution

open OrderTwoConvolution in
theorem OMA.solution : OMA.R_mo_334461_R1.H1 := by
  intro f hf hc G _ _ hG
  have hz := convolution_middle f hf (hc test test_inSigma D isT_D)
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact (hf.1 G (D ⧸ R) ⟨mulEquivOfPrimeCardEq hG card_quot_R⟩).trans hz
