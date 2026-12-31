import OMAStatements.S_mo_438471_c2

noncomputable section
open Matrix OMA.S_mo_438471_c2
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace OMA.P_mo_438471_c2

variable {n : ℕ} (x y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)

def frm := x * J (Fin n) ℝ * star x
abbrev u := (frm x * star (frm x)) ^ (-(1 / 4) : ℝ)
def r := u x * x
def k := (r x * star (r x)) ^ (-(1 / 2) : ℝ) * r x

lemma frm_mul : frm (x * y) = x * frm y * star x := by simp [frm, mul_assoc]

lemma J_star : star (J (Fin n) ℝ) = -J (Fin n) ℝ := J_transpose _ _

lemma J_mem : J (Fin n) ℝ ∈ orthogonalGroup (Fin n ⊕ Fin n) ℝ :=
  mem_unitaryGroup_iff.2 (by rw [J_star, mul_neg, J_squared, neg_neg])

lemma frm_skew : star (frm x) = -frm x := by simp [frm, J_star, mul_assoc]

variable {x}

lemma star_pow (y : ℝ) : star (x ^ y) = x ^ y := CFC.rpow_nonneg.star_eq

lemma frm_mem (h : x ∈ orthogonalGroup (Fin n ⊕ Fin n) ℝ) : frm x ∈ orthogonalGroup _ ℝ :=
  mul_mem (mul_mem h J_mem) (Unitary.star_mem h)

lemma sp (h : IsUnit x) : IsStrictlyPositive (x * star x) :=
  (h.mul h.star).isStrictlyPositive (mul_star_self_nonneg x)

lemma conj_rpow {a : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (ha : IsStrictlyPositive a) :
    a ^ (-(1 / 2) : ℝ) * a * a ^ (-(1 / 2) : ℝ) = 1 := by
  nth_rw 2 [← CFC.rpow_one a ha.nonneg]
  rw [← CFC.rpow_add ha.isUnit, ← CFC.rpow_add ha.isUnit]
  norm_num [CFC.rpow_zero a ha.nonneg]

lemma polar {S T K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S * T = 1)
    (hK : K ∈ orthogonalGroup (Fin n ⊕ Fin n) ℝ) (h : S * K * S ∈ orthogonalGroup (Fin n ⊕ Fin n) ℝ) :
    S * K * S = K := by
  have hTS := mul_eq_one_comm.1 hST
  have e1 : S * (star K * S * S * K * S) = 1 := by
    simpa only [star_mul, hS.star_eq, mul_assoc] using h.1
  have e : star K * S * K = T := by
    refine (CFC.mul_self_eq_mul_self_iff _ _ (star_left_conjugate_nonneg hS K) hT).1 ?_
    calc _ = star K * S * (K * star K) * S * K := by simp only [mul_assoc]
      _ = star K * S * S * K * S * T := by rw [hK.2, mul_one, mul_assoc _ S T, hST, mul_one]
      _ = _ := by rw [← left_inv_eq_right_inv hTS e1]
  calc S * K * S = K * (star K * S * K) * S := by simp only [← mul_assoc, hK.2, one_mul]
    _ = K := by rw [e, mul_assoc, hTS, mul_one]

section
variable (h : IsUnit x)
include h

lemma frm_unit : IsUnit (frm x) := (h.mul (Unitary.toUnits ⟨_, J_mem⟩).isUnit).mul h.star

lemma u_pos : IsStrictlyPositive (u x) := (sp (frm_unit h)).rpow _ _

lemma r_unit : IsUnit (r x) := (u_pos h).isUnit.mul h

lemma k_orth : k x ∈ orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
  refine mem_unitaryGroup_iff.2 ?_
  simpa [k, mul_assoc, star_pow] using conj_rpow (sp (r_unit h))

lemma r_orth : frm (r x) ∈ orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
  have hA := sp (frm_unit h)
  have hc : Commute (u x) (frm x) := by
    refine Commute.cfc_nnreal ?_ _
    rw [frm_skew]
    exact (Commute.refl _).mul_left (Commute.refl _).neg_left
  have e : frm (r x) = (frm x * star (frm x)) ^ (-(1 / 2) : ℝ) * frm x := by
    rw [r, frm_mul, star_pow, mul_assoc, ← hc.eq, ← mul_assoc, ← CFC.rpow_add hA.isUnit]
    norm_num
  refine mem_unitaryGroup_iff.2 ?_
  simpa [e, mul_assoc, star_pow] using conj_rpow hA

lemma k_frm : frm (k x) = frm (r x) := by
  have hB := sp (r_unit h)
  have e' : (r x * star (r x)) ^ (1 / 2 : ℝ) * k x = r x := by
    rw [k, ← mul_assoc, CFC.rpow_mul_rpow_neg _ hB, one_mul]
  have e : (r x * star (r x)) ^ (1 / 2 : ℝ) * frm (k x) * (r x * star (r x)) ^ (1 / 2 : ℝ) = frm (r x) := by
    conv_rhs => rw [← e', frm_mul, star_pow]
  exact (polar CFC.rpow_nonneg CFC.rpow_nonneg (CFC.rpow_mul_rpow_neg _ hB) (frm_mem (k_orth h))
    (e ▸ r_orth h)).symm.trans e

lemma L_unit (t : unitInterval) : IsUnit ((t : ℝ) • 1 + (1 - t : ℝ) • u x) := by
  rcases t.2.1.eq_or_lt with ht | ht
  · simp [← ht, (u_pos h).isUnit]
  · exact ((PosDef.one.smul ht).add_posSemidef ((u_pos h).posDef.posSemidef.smul (sub_nonneg.2 t.2.2))).isUnit

end

lemma mem_Sp {g : GL (Fin n ⊕ Fin n) ℝ} : g ∈ symplecticSubgroup n ↔ frm g.1 = J (Fin n) ℝ := by
  rw [Submonoid.mem_units_iff, SymplecticGroup.mem_iff, SymplecticGroup.mem_iff]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have e := frm_mul (g⁻¹).1 g.1
  rw [g.inv_mul, show frm g.1 = J (Fin n) ℝ from h] at e
  exact e.symm.trans (by simp [frm])

lemma mem_U {q : orthogonalGroup (Fin n ⊕ Fin n) ℝ} :
    q ∈ unitarySubgroup n ↔ Unitary.toUnits q ∈ symplecticSubgroup n := by
  rw [mem_Sp]
  change _ ↔ frm q.1 = J (Fin n) ℝ
  constructor
  · rintro ⟨v, -, hv⟩
    rw [frm, hv, show realify v * J (Fin n) ℝ = J (Fin n) ℝ * realify v by
      simp [realify, Matrix.J, fromBlocks_multiply], ← hv, mul_assoc, q.2.2, mul_one]
  · intro h
    have e : q.1 * J (Fin n) ℝ = J (Fin n) ℝ * q.1 := by
      conv_rhs => rw [← h, frm, mul_assoc, q.2.1, mul_one]
    rw [← fromBlocks_toBlocks q.1] at e
    simp [J, fromBlocks_multiply] at e
    have hv : q.1 = realify (of fun i j => ⟨q.1 (.inl i) (.inl j), q.1 (.inr i) (.inl j)⟩) := by
      conv_lhs => rw [← fromBlocks_toBlocks q.1, e.1, e.2.2.1]
      rfl
    refine ⟨_, mem_unitaryGroup_iff.2 ?_, hv⟩
    have hq := q.2.2
    rw [hv] at hq
    ext i j
    apply Complex.ext
    · simpa [realify, mul_apply, one_apply, apply_ite Complex.re, Finset.sum_add_distrib, add_comm] using congrFun₂ hq (.inl i) (.inl j)
    · simpa [realify, mul_apply, one_apply, apply_ite Complex.im, Finset.sum_add_distrib, add_comm] using congrFun₂ hq (.inr i) (.inl j)

lemma mk_eq {a b : GL (Fin n ⊕ Fin n) ℝ} :
    (a : GL _ ℝ ⧸ symplecticSubgroup n) = b ↔ frm a.1 = frm b.1 := by
  rw [QuotientGroup.eq, mem_Sp, show J (Fin n) ℝ = frm ((a⁻¹).1 * a.1) by simp [frm], Units.val_mul, frm_mul,
    frm_mul, (a⁻¹).isUnit.star.mul_left_inj, (a⁻¹).isUnit.mul_right_inj, eq_comm]

lemma mk_eq' {a b : orthogonalGroup (Fin n ⊕ Fin n) ℝ} :
    (a : _ ⧸ unitarySubgroup n) = b ↔ frm a.1 = frm b.1 := by
  rw [QuotientGroup.eq, mem_U, map_mul, map_inv, ← QuotientGroup.eq]
  exact mk_eq

lemma pw_cont {X : Type*} [TopologicalSpace X] {f : X → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hf : Continuous f) (h : ∀ a, IsUnit (f a)) (e : ℝ) : Continuous fun a => (f a * star (f a)) ^ e :=
  (CFC.continuousOn_rpow e).comp_continuous (hf.mul hf.star) fun a => sp (h a)

lemma u_cont : Continuous fun g : GL (Fin n ⊕ Fin n) ℝ => u g.1 :=
  pw_cont ((Units.continuous_val.mul continuous_const).mul Units.continuous_val.star) (fun g => frm_unit g.isUnit) _

lemma r_cont : Continuous fun g : GL (Fin n ⊕ Fin n) ℝ => r g.1 := u_cont.mul Units.continuous_val

def iota : C(orthogonalGroup (Fin n ⊕ Fin n) ℝ ⧸ unitarySubgroup n,
    GL (Fin n ⊕ Fin n) ℝ ⧸ symplecticSubgroup n) :=
  ⟨Quotient.lift (fun q => (Unitary.toUnits q : GL _ ℝ ⧸ symplecticSubgroup n))
      fun _ _ h => mk_eq.2 (mk_eq'.1 (Quotient.sound h)),
    (continuous_quotient_mk'.comp
      (Units.isOpenEmbedding_val.isInducing.continuous_iff.2 continuous_subtype_val)).quotient_lift _⟩

def Phi : C(GL (Fin n ⊕ Fin n) ℝ ⧸ symplecticSubgroup n,
    orthogonalGroup (Fin n ⊕ Fin n) ℝ ⧸ unitarySubgroup n) :=
  ⟨Quotient.lift (fun g => ((⟨k g.1, k_orth g.isUnit⟩ : orthogonalGroup _ ℝ) : _ ⧸ unitarySubgroup n))
      fun a b h => mk_eq'.2 <| by
        change frm (k a.1) = frm (k b.1)
        simp only [k_frm a.isUnit, k_frm b.isUnit, r, frm_mul, u, mk_eq.1 (Quotient.sound h)],
    (continuous_quotient_mk'.comp
      (((pw_cont r_cont (fun g => r_unit g.isUnit) _).mul r_cont).subtype_mk _)).quotient_lift _⟩

def H (t : unitInterval) : GL (Fin n ⊕ Fin n) ℝ ⧸ symplecticSubgroup n →
    GL (Fin n ⊕ Fin n) ℝ ⧸ symplecticSubgroup n :=
  Quotient.lift (fun g => (((L_unit g.isUnit t).unit * g : GL _ ℝ) : _ ⧸ symplecticSubgroup n))
    fun a b h => mk_eq.2 <| by
      simp only [Units.val_mul, IsUnit.unit_spec, frm_mul, u, mk_eq.1 (Quotient.sound h)]

lemma H_cont : Continuous fun p : unitInterval × (GL (Fin n ⊕ Fin n) ℝ ⧸ symplecticSubgroup n) =>
    H p.1 p.2 := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_right (continuous_quotient_mk'.comp <| .mul
    (Units.isOpenEmbedding_val.isInducing.continuous_iff.2 ?_) continuous_snd)
  exact ((continuous_subtype_val.comp continuous_fst).smul continuous_const).add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (u_cont.comp continuous_snd))

end OMA.P_mo_438471_c2

open OMA.P_mo_438471_c2

theorem OMA.solution : type_of% @OMA.S_mo_438471_c2.main := by
  intro n
  refine ⟨⟨iota, Phi, ?_, ⟨⟨⟨_, H_cont⟩, fun x => ?_, fun x => ?_⟩⟩⟩, fun _ => rfl⟩
  · suffices ∀ x, Phi (iota x) = x from (ContinuousMap.ext this : Phi.comp (iota (n := n)) = .id _) ▸ .refl _
    intro x
    induction x using QuotientGroup.induction_on with | _ q => ?_
    refine mk_eq'.2 ?_
    change frm (k q.1) = frm q.1
    rw [k_frm Unitary.isUnit_coe, r, u, mem_unitaryGroup_iff.1 (frm_mem q.2), CFC.one_rpow, one_mul]
  · induction x using QuotientGroup.induction_on with | _ g => ?_
    refine mk_eq.2 ?_
    change _ = frm (k g.1)
    simp [k_frm g.isUnit, r]
  · induction x using QuotientGroup.induction_on with | _ g => ?_
    refine mk_eq.2 ?_
    simp

end
