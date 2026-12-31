import OMAReductions.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1
/- 
源自 anthropics/formal-math 的 vp-vnp 目录，版本 6bb031d7ecd6f25331359cd20e5d4333f389da9b。
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
保留精确 Hamilton 圈下界所需部分，将实例标记改写为实例声明，展开局部矩阵化简，
对给定的域直接应用两种情形的估计，再与任意给定次数比较。
-/

-- Nc.Tower.Ring
section
namespace Nc.Tower
open Polynomial
def R (m : ℕ) : Type := (ZMod 2)[X] ⧸ Ideal.span {(X : (ZMod 2)[X]) ^ m}
noncomputable instance (m : ℕ) : CommRing (R m) :=
  inferInstanceAs (CommRing ((ZMod 2)[X] ⧸ Ideal.span {(X : (ZMod 2)[X]) ^ m}))
instance (m : ℕ) : Finite (R m) := by
  have : Module.Finite (ZMod 2) ((ZMod 2)[X] ⧸ Ideal.span {(X : (ZMod 2)[X]) ^ m}) :=
    (monic_X_pow m).finite_quotient
  exact Module.finite_of_finite (M := (ZMod 2)[X] ⧸ Ideal.span {(X : (ZMod 2)[X]) ^ m}) (ZMod 2)
noncomputable instance (m : ℕ) : Fintype (R m) := Fintype.ofFinite _
noncomputable instance (m : ℕ) : DecidableEq (R m) := Classical.decEq _
noncomputable def mkR (m : ℕ) : (ZMod 2)[X] →+* R m := Ideal.Quotient.mk (Ideal.span {(X : (ZMod 2)[X]) ^ m})
theorem mkR_surjective (m : ℕ) : Function.Surjective (mkR m) := Ideal.Quotient.mk_surjective
theorem mkR_eq_zero {m : ℕ} {p : (ZMod 2)[X]} : mkR m p = 0 ↔ X ^ m ∣ p := by
  rw [← Ideal.mem_span_singleton]
  exact Ideal.Quotient.eq_zero_iff_mem
noncomputable def liftR {m : ℕ} {S : Type*} [CommRing S] (f : (ZMod 2)[X] →+* S) (hf : f (X ^ m) = 0) : R m →+* S :=
  Ideal.Quotient.lift (Ideal.span {(X : (ZMod 2)[X]) ^ m}) f (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    rw [map_mul, hf, zero_mul])
theorem liftR_mk {m : ℕ} {S : Type*} [CommRing S] (f : (ZMod 2)[X] →+* S) (hf : f (X ^ m) = 0) (p : (ZMod 2)[X]) :
    liftR f hf (mkR m p) = f p := Ideal.Quotient.lift_mk _ _ _
noncomputable def cst (m : ℕ) : ZMod 2 →+* R m := (mkR m).comp C
theorem cst_apply (m : ℕ) (a : ZMod 2) : cst m a = mkR m (C a) := rfl
noncomputable def s (m : ℕ) : R m := mkR m X
theorem s_pow (m n : ℕ) : s m ^ n = mkR m (X ^ n) := by rw [s, map_pow]
theorem s_pow_self (m : ℕ) : s m ^ m = 0 := by rw [s_pow, mkR_eq_zero]
theorem s_pow_ge {m n : ℕ} (h : m ≤ n) : s m ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, s_pow_self, zero_mul]
theorem s_pow_ne {m n : ℕ} (h : n < m) : s m ^ n ≠ 0 := by
  rw [s_pow, Ne, mkR_eq_zero]
  intro hd
  have := Polynomial.degree_le_of_dvd hd (pow_ne_zero _ X_ne_zero)
  rw [degree_X_pow, degree_X_pow] at this
  have : m ≤ n := by exact_mod_cast this
  omega
theorem two_eq_zero (m : ℕ) : (2 : R m) = 0 := by
  have h : cst m 2 = 2 := map_ofNat _ 2
  rw [← h, show (2 : ZMod 2) = 0 from rfl, map_zero]
theorem add_self (m : ℕ) (x : R m) : x + x = 0 := by rw [← two_mul, two_eq_zero, zero_mul]
noncomputable def red (m : ℕ) : R (m + 1) →+* R m :=
  liftR (mkR m) (by rw [mkR_eq_zero]; exact pow_dvd_pow X (Nat.le_succ m))
theorem red_mk (m : ℕ) (p : (ZMod 2)[X]) : red m (mkR (m + 1) p) = mkR m p := liftR_mk _ _ p
theorem red_s (m : ℕ) : red m (s (m + 1)) = s m := red_mk m X
theorem red_surjective (m : ℕ) : Function.Surjective (red m) := by
  intro x
  obtain ⟨p, rfl⟩ := mkR_surjective m x
  exact ⟨mkR (m + 1) p, red_mk m p⟩
theorem exists_of_red_eq_zero {m : ℕ} {x : R (m + 1)} (h : red m x = 0) :
    ∃ c : ZMod 2, x = cst (m + 1) c * s (m + 1) ^ m := by
  obtain ⟨p, rfl⟩ := mkR_surjective _ x
  rw [red_mk, mkR_eq_zero] at h
  obtain ⟨q, rfl⟩ := h
  refine ⟨q.coeff 0, ?_⟩
  have h1 : q = C (q.coeff 0) + X * q.divX := by
    rw [add_comm, mul_comm, divX_mul_X_add]
  have h2 : mkR (m + 1) (X ^ (m + 1)) = 0 := mkR_eq_zero.2 dvd_rfl
  rw [s_pow, cst_apply]
  conv_lhs => rw [h1, mul_add, ← mul_assoc, ← pow_succ, map_add, map_mul, map_mul _ (X ^ (m + 1)), h2, zero_mul,
    add_zero, mul_comm]
noncomputable def ev (m : ℕ) : R (m + 1) →+* ZMod 2 := liftR (Polynomial.evalRingHom 0) (by simp)
theorem ev_mk (m : ℕ) (p : (ZMod 2)[X]) : ev m (mkR (m + 1) p) = p.eval 0 := liftR_mk _ _ p
theorem ev_s (m : ℕ) : ev m (s (m + 1)) = 0 := by rw [s, ev_mk, eval_X]
theorem ev_cst (m : ℕ) (a : ZMod 2) : ev m (cst (m + 1) a) = a := by rw [cst_apply, ev_mk, eval_C]
theorem eq_cst_ev (x : R 1) : x = cst 1 (ev 0 x) := by
  obtain ⟨p, rfl⟩ := mkR_surjective _ x
  have h1 : p = C (p.coeff 0) + X * p.divX := by
    rw [add_comm, mul_comm, divX_mul_X_add]
  have h2 : mkR 1 X = 0 := by rw [mkR_eq_zero, pow_one]
  have h3 : ev 0 (mkR 1 p) = p.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact ev_mk 0 p
  rw [h3, cst_apply]
  conv_lhs => rw [h1, map_add, map_mul, h2, zero_mul, add_zero]
noncomputable def t (m : ℕ) : R m := 1 + s m
theorem isUnit_t (m : ℕ) : IsUnit (t m) := by
  have h : IsNilpotent (s m) := ⟨m, s_pow_self m⟩
  exact h.isUnit_one_add
theorem red_t (m : ℕ) : red m (t (m + 1)) = t m := by rw [t, map_add, map_one, red_s]; rfl
theorem ev_t (m : ℕ) : ev m (t (m + 1)) = 1 := by rw [t, map_add, map_one, ev_s, add_zero]
theorem s_eq (m : ℕ) : s m = 1 + t m := by
  rw [t, ← add_assoc, add_self, zero_add]
end Nc.Tower
end

-- Nc.Tower.UT
section
namespace Nc.Tower
open Matrix Finset
abbrev SL2 (h : ℕ) : Type := Matrix.SpecialLinearGroup (Fin h) (ZMod 2)
theorem sl_pow_mem {G : Type*} [Group G] [Finite G] (S : Submonoid G) {a : G} (ha : a ∈ S) : a⁻¹ ∈ S := by
  have h : a⁻¹ = a ^ (orderOf a - 1) := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
  rw [h]
  exact S.pow_mem ha _
def U (h : ℕ) : Subgroup (SL2 h) where
  carrier := {A | ∀ i j, (j < i → A.1 i j = 0) ∧ A.1 i i = 1}
  one_mem' := fun i j => ⟨fun hij => Matrix.one_apply_ne hij.ne', Matrix.one_apply_eq i⟩
  mul_mem' := by
    intro A B hA hB i j
    have h1 : ∀ i j k, j < i → A.1 i k * B.1 k j = 0 := by
      intro i j k hij
      rcases lt_or_ge k i with hk | hk
      · rw [(hA i k).1 hk, zero_mul]
      · rw [(hB k j).1 (lt_of_lt_of_le hij hk), mul_zero]
    refine ⟨fun hij => ?_, ?_⟩
    · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => h1 i j k hij
    · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [(hA i i).2, (hB i i).2, one_mul]
      · intro k _ hk
        rcases lt_or_gt_of_ne hk with h | h
        · rw [(hA i k).1 h, zero_mul]
        · rw [(hB k i).1 h, mul_zero]
      · simp
  inv_mem' := by
    intro A hA
    let S : Submonoid (SL2 h) :=
      { carrier := {A | ∀ i j, (j < i → A.1 i j = 0) ∧ A.1 i i = 1}
        one_mem' := fun i j => ⟨fun hij => Matrix.one_apply_ne hij.ne', Matrix.one_apply_eq i⟩
        mul_mem' := by
          intro A B hA hB i j
          have h1 : ∀ i j k, j < i → A.1 i k * B.1 k j = 0 := by
            intro i j k hij
            rcases lt_or_ge k i with hk | hk
            · rw [(hA i k).1 hk, zero_mul]
            · rw [(hB k j).1 (lt_of_lt_of_le hij hk), mul_zero]
          refine ⟨fun hij => ?_, ?_⟩
          · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
            exact Finset.sum_eq_zero fun k _ => h1 i j k hij
          · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Finset.sum_eq_single i]
            · rw [(hA i i).2, (hB i i).2, one_mul]
            · intro k _ hk
              rcases lt_or_gt_of_ne hk with h | h
              · rw [(hA i k).1 h, zero_mul]
              · rw [(hB k i).1 h, mul_zero]
            · simp }
    exact sl_pow_mem S hA
def lo {h : ℕ} (j : Fin (h - 1)) : Fin h := ⟨j.1, by omega⟩
def hi {h : ℕ} (j : Fin (h - 1)) : Fin h := ⟨j.1 + 1, by omega⟩
theorem lo_lt_hi {h : ℕ} (j : Fin (h - 1)) : lo j < hi j := by
  rw [Fin.lt_def]; simp [lo, hi]
theorem lo_ne_hi {h : ℕ} (j : Fin (h - 1)) : lo j ≠ hi j := (lo_lt_hi j).ne
def x (h : ℕ) (j : Fin (h - 1)) : U h :=
  ⟨⟨Matrix.transvection (lo j) (hi j) 1, Matrix.det_transvection_of_ne _ _ (lo_ne_hi j) 1⟩, by
    intro a b
    refine ⟨fun hab => ?_, ?_⟩
    · simp only [Matrix.transvection, Matrix.add_apply]
      rw [Matrix.one_apply_ne hab.ne', Matrix.single_apply_of_ne, add_zero]
      rintro ⟨rfl, rfl⟩
      exact absurd hab (lo_lt_hi j).not_gt
    · simp only [Matrix.transvection, Matrix.add_apply]
      rw [Matrix.one_apply_eq, Matrix.single_apply_of_ne, add_zero]
      rintro ⟨h1, h2⟩
      exact lo_ne_hi j (h1.trans h2.symm)⟩
theorem x_val (h : ℕ) (j : Fin (h - 1)) :
    ((x h j : SL2 h) : Matrix (Fin h) (Fin h) (ZMod 2)) = 1 + Matrix.single (lo j) (hi j) 1 := rfl
noncomputable def equivU (h : ℕ) : U h ≃ ({p : Fin h × Fin h // p.1 < p.2} → ZMod 2) where
  toFun A p := A.1.1 p.1.1 p.1.2
  invFun f := ⟨⟨Matrix.of fun i j => if hij : i < j then f ⟨(i, j), hij⟩ else if i = j then 1 else 0, by
      rw [Matrix.det_of_isUpperTriangular]
      · simp
      · intro i j hij
        have hij' : j < i := hij
        simp [not_lt_of_gt hij', hij'.ne']⟩, by
    intro i j
    refine ⟨fun hij => ?_, ?_⟩
    · simp [not_lt_of_gt hij, hij.ne']
    · simp⟩
  left_inv A := by
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · rfl
    · rw [h2]; exact ((A.2 j j).2).symm
    · exact ((A.2 i j).1 (lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2))).symm
  right_inv f := by
    funext p
    obtain ⟨⟨i, j⟩, hij⟩ := p
    have hij' : i < j := hij
    simp [hij']
noncomputable instance (h : ℕ) : Fintype (U h) := Fintype.ofFinite _
theorem card_pairs (h : ℕ) : Fintype.card {p : Fin h × Fin h // p.1 < p.2} = h * (h - 1) / 2 := by
  rw [Fintype.card_subtype, ← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
  have h1 : ∀ i : Fin h, (∑ j : Fin h, if i < j then 1 else 0) = h - 1 - i.1 := by
    intro i
    rw [← Finset.card_filter]
    have := Fin.card_Ioi i
    rw [← this]
    congr 1
    ext j
    simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range (fun i => h - 1 - i),
    Finset.sum_range_reflect (fun i => i) h, Finset.sum_range_id]
theorem card_U (h : ℕ) : Fintype.card (U h) = 2 ^ (h * (h - 1) / 2) := by
  rw [Fintype.card_congr (equivU h), Fintype.card_fun, ZMod.card, card_pairs]
end Nc.Tower
end

-- Nc.Tower.Grp
section
namespace Nc.Tower
open Matrix Finset
variable (h n : ℕ) [NeZero h]
abbrev G : Type := Matrix.SpecialLinearGroup (Fin h) (R (n + 1))
noncomputable def tu : (R (n + 1))ˣ := (isUnit_t (n + 1)).unit
theorem tu_val : ((tu n : (R (n + 1))ˣ) : R (n + 1)) = t (n + 1) := rfl
variable {h n}
noncomputable def wt (i a : Fin h) : (R (n + 1))ˣ := if a < i then (tu n)⁻¹ else 1
noncomputable def shMat (i : Fin h) (A : Matrix (Fin h) (Fin h) (ZMod 2)) : Matrix (Fin h) (Fin h) (R (n + 1)) :=
  diagonal (fun a => ((wt i a : (R (n + 1))ˣ) : R (n + 1))) *
    ((A.map (cst (n + 1))).submatrix (Equiv.subRight i) (Equiv.subRight i) *
      diagonal (fun a => (((wt i a)⁻¹ : (R (n + 1))ˣ) : R (n + 1))))
theorem shMat_apply (i : Fin h) (A : Matrix (Fin h) (Fin h) (ZMod 2)) (a b : Fin h) :
    (shMat i A : Matrix (Fin h) (Fin h) (R (n + 1))) a b =
      (wt i a : (R (n + 1))ˣ) * (cst (n + 1) (A (a - i) (b - i)) * ((wt i b)⁻¹ : (R (n + 1))ˣ)) := by
  rw [shMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rfl
theorem shMat_one (i : Fin h) : (shMat i 1 : Matrix (Fin h) (Fin h) (R (n + 1))) = 1 := by
  ext a b
  rw [shMat_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · have : a - i ≠ b - i := fun e => hab (sub_left_injective e)
    rw [Matrix.one_apply_ne this, Matrix.one_apply_ne hab]
    simp
theorem shMat_mul (i : Fin h) (A B : Matrix (Fin h) (Fin h) (ZMod 2)) :
    (shMat i (A * B) : Matrix (Fin h) (Fin h) (R (n + 1))) = shMat i A * shMat i B := by
  ext a b
  rw [shMat_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [shMat_apply]
  rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight i) _ _ fun c => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, map_mul]
  have := Units.inv_mul (wt i (c + i) : (R (n + 1))ˣ)
  linear_combination (-(wt i a : (R (n + 1))ˣ) * cst (n + 1) (A (a - i) c) *
    cst (n + 1) (B c (b - i)) * ((wt i b)⁻¹ : (R (n + 1))ˣ) : R (n + 1)) * this
theorem det_shMat (i : Fin h) (A : Matrix (Fin h) (Fin h) (ZMod 2)) :
    (shMat i A : Matrix (Fin h) (Fin h) (R (n + 1))).det = cst (n + 1) A.det := by
  rw [shMat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Matrix.det_submatrix_equiv_self, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have : (∏ a, ((wt i a : (R (n + 1))ˣ) : R (n + 1))) * ∏ a, (((wt i a)⁻¹ : (R (n + 1))ˣ) : R (n + 1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => Units.mul_inv _
  linear_combination (cst (n + 1) A.det) * this
noncomputable def th0 (i : Fin h) : SL2 h →* G h n where
  toFun A := ⟨shMat i A.1, by rw [det_shMat, A.2, map_one]⟩
  map_one' := Subtype.ext (shMat_one i)
  map_mul' A B := Subtype.ext (shMat_mul i A.1 B.1)
theorem th0_val (i : Fin h) (A : SL2 h) : (th0 i A : G h n).1 = shMat i A.1 := rfl
noncomputable def evG : G h n →* SL2 h := Matrix.SpecialLinearGroup.map (ev n)
theorem evG_apply (g : G h n) (a b : Fin h) : (evG g).1 a b = ev n (g.1 a b) := rfl
theorem ev_wt (i a : Fin h) : ev n ((wt i a : (R (n + 1))ˣ) : R (n + 1)) = 1 := by
  rw [wt]
  split_ifs
  · have h1 : ev n ((tu n : (R (n + 1))ˣ) : R (n + 1)) = 1 := ev_t n
    have h2 := congrArg (ev n) (Units.mul_inv (tu n))
    rw [map_mul, h1, one_mul, map_one] at h2
    exact h2
  · simp
theorem ev_wt_inv (i a : Fin h) : ev n (((wt i a)⁻¹ : (R (n + 1))ˣ) : R (n + 1)) = 1 := by
  have h2 := congrArg (ev n) (Units.mul_inv (wt i a : (R (n + 1))ˣ))
  rw [map_mul, ev_wt, one_mul, map_one] at h2
  exact h2
theorem evG_th0 (i : Fin h) (A : SL2 h) (a b : Fin h) : (evG (th0 i A : G h n)).1 a b = A.1 (a - i) (b - i) := by
  rw [evG_apply, th0_val, shMat_apply, map_mul, map_mul, ev_wt, ev_wt_inv, ev_cst, one_mul, mul_one]
theorem evG_th0_injective (i : Fin h) : Function.Injective fun A : SL2 h => evG (th0 i A : G h n) := by
  intro A B e
  refine Subtype.ext ?_
  ext a b
  have := congrFun (congrFun (congrArg Subtype.val e) (a + i)) (b + i)
  simp only at this
  rw [evG_th0, evG_th0, add_sub_cancel_right, add_sub_cancel_right] at this
  exact this
noncomputable def th (i : Fin h) : U h →* G h n := (th0 i).comp (U h).subtype
theorem th_injective (i : Fin h) : Function.Injective (th i : U h →* G h n) := by
  intro A B e
  exact Subtype.ext (evG_th0_injective (n := n) i (congrArg evG e))
theorem evG_th_eq_one {i : Fin h} {u : U h} (e : evG (th i u : G h n) = 1) : u = 1 := by
  refine Subtype.ext (evG_th0_injective (n := n) i ?_)
  simp only
  have h1 : (th i u : G h n) = th0 i u.1 := rfl
  rw [← h1, e]
  simp
variable (n) in
noncomputable def tt (k : Fin h) : R (n + 1) := if k = 0 then t (n + 1) else 1
theorem sub_one_ne (h2 : 2 ≤ h) (k : Fin h) : k - 1 ≠ k := by
  intro e
  have : (1 : Fin h) = 0 := by
    have := congrArg (fun x => k - x) e
    simpa using this
  have := congrArg Fin.val this
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega
noncomputable def gen (h2 : 2 ≤ h) (k : Fin h) : G h n :=
  ⟨transvection (k - 1) k (tt n k), det_transvection_of_ne _ _ (sub_one_ne h2 k) _⟩
theorem gen_val (h2 : 2 ≤ h) (k : Fin h) : (gen h2 k : G h n).1 = transvection (k - 1) k (tt n k) := rfl
theorem gen_mul_self (h2 : 2 ≤ h) (k : Fin h) : (gen h2 k : G h n) * gen h2 k = 1 := by
  refine Subtype.ext ((transvection_mul_transvection_same _ _ (sub_one_ne h2 k) (tt n k) (tt n k)).trans ?_)
  rw [add_self, transvection_zero]
  rfl
def sh (i : Fin h) (l : Fin (h - 1)) : Fin h := hi l + i
theorem sh_sub_one (h2 : 2 ≤ h) (i : Fin h) (l : Fin (h - 1)) : sh i l - 1 = lo l + i := by
  have : (hi l : Fin h) = lo l + 1 := by
    refine Fin.ext ?_
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < h by omega)]
    have := l.2
    simp only [lo, hi]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [sh, this]
  abel
theorem sh_ne (i : Fin h) (l : Fin (h - 1)) : sh i l ≠ i := by
  intro e
  have h1 : (hi l : Fin h) = 0 := by simpa [sh] using e
  have := congrArg Fin.val h1
  simp [hi] at this
theorem sh_injective (i : Fin h) : Function.Injective (sh i) := by
  intro l l' e
  have h1 : (hi l : Fin h) = hi l' := by simpa [sh] using e
  have := congrArg Fin.val h1
  simp only [hi] at this
  exact Fin.ext (by omega)
theorem exists_sh {i k : Fin h} (hk : k ≠ i) : ∃ l, sh i l = k := by
  have h1 : (k - i).1 ≠ 0 := by
    intro e
    exact hk (sub_eq_zero.1 (Fin.ext e))
  have h3 := (k - i).2
  refine ⟨⟨(k - i).1 - 1, by omega⟩, ?_⟩
  have : (hi ⟨(k - i).1 - 1, by omega⟩ : Fin h) = k - i := by
    refine Fin.ext ?_
    simp only [hi]
    omega
  rw [sh, this, sub_add_cancel]
theorem wt_sub_one (h2 : 2 ≤ h) {i k : Fin h} (hk : k ≠ i) :
    ((wt i (k - 1) : (R (n + 1))ˣ) : R (n + 1)) * ((wt i k)⁻¹ : (R (n + 1))ˣ) = tt n k := by
  by_cases h0 : k = 0
  · subst h0
    have hi0 : (0 : Fin h) < i := Fin.pos_iff_ne_zero.2 hk.symm
    have hl : ¬ ((0 : Fin h) - 1 < i) := by
      intro hlt
      have h1 : ((0 : Fin h) - 1).1 = h - 1 := by
        rw [zero_sub, Fin.val_neg']
        rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < h by omega), Nat.mod_eq_of_lt (by omega)]
      have h2' := Fin.lt_def.1 hlt
      have := i.2
      omega
    rw [wt, wt, if_neg hl, if_pos hi0, tt, if_pos rfl, inv_inv, Units.val_one, one_mul, tu_val]
  · have h1 : (k - 1).1 = k.1 - 1 := by
      have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun e => h0 (Fin.ext e)
      have h3 : (1 : Fin h) ≤ k := by
        rw [Fin.le_def, Fin.val_one', Nat.mod_eq_of_lt (show 1 < h by omega)]
        exact hk0
      rw [Fin.sub_val_of_le h3, Fin.val_one', Nat.mod_eq_of_lt (show 1 < h by omega)]
    have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun e => h0 (Fin.ext e)
    have hki : k.1 ≠ i.1 := fun e => hk (Fin.ext e)
    have h2' : k - 1 < i ↔ k < i := by
      rw [Fin.lt_def, Fin.lt_def, h1]
      omega
    rw [wt, wt, tt, if_neg h0]
    by_cases hlt : k < i
    · rw [if_pos (h2'.2 hlt), if_pos hlt]
      exact Units.mul_inv _
    · rw [if_neg (fun e => hlt (h2'.1 e)), if_neg hlt]
      simp
theorem th_x (h2 : 2 ≤ h) (i : Fin h) (l : Fin (h - 1)) : (th i (x h l) : G h n) = gen h2 (sh i l) := by
  refine Subtype.ext ?_
  have e1 : (th i (x h l) : G h n).1 = shMat i (1 + Matrix.single (lo l) (hi l) 1) := rfl
  rw [e1, gen_val, transvection, sh_sub_one h2]
  ext a b
  rw [shMat_apply, Matrix.add_apply, Matrix.add_apply]
  by_cases hab : a = b
  · subst hab
    have h1 : ¬ (lo l = a - i ∧ hi l = a - i) := fun e => lo_ne_hi l (e.1.trans e.2.symm)
    have h3 : ¬ (lo l + i = a ∧ sh i l = a) := by
      rintro ⟨e1, e2⟩
      have : lo l + i = hi l + i := e1.trans e2.symm
      exact lo_ne_hi l (add_right_cancel this)
    rw [Matrix.single_apply, Matrix.single_apply, if_neg h1, if_neg h3]
    simp
  · have h4 : a - i ≠ b - i := fun e => hab (sub_left_injective e)
    rw [Matrix.one_apply_ne h4, Matrix.one_apply_ne hab, zero_add, zero_add]
    by_cases h1 : lo l = a - i ∧ hi l = b - i
    · have ha : lo l + i = a := by rw [h1.1, sub_add_cancel]
      have hb : sh i l = b := by rw [sh, h1.2, sub_add_cancel]
      rw [h1.1, h1.2, Matrix.single_apply_same, map_one, one_mul, sub_add_cancel, hb, Matrix.single_apply_same]
      have := wt_sub_one (n := n) h2 (sh_ne i l)
      rw [sh_sub_one h2, ha, hb] at this
      exact this
    · have h3 : ¬ (lo l + i = a ∧ sh i l = b) := by
        rintro ⟨e1, e2⟩
        exact h1 ⟨by rw [← e1, add_sub_cancel_right], by rw [← e2, sh, add_sub_cancel_right]⟩
      rw [Matrix.single_apply, Matrix.single_apply, if_neg h1, if_neg h3]
      simp
end Nc.Tower
end

-- Nc.Tower.Layer
section
namespace Nc.Tower
open Matrix Finset
variable {h n : ℕ} [NeZero h]
noncomputable def redG : G h (n + 1) →* G h n := Matrix.SpecialLinearGroup.map (red (n + 1))
theorem redG_apply (g : G h (n + 1)) (a b : Fin h) : (redG g).1 a b = red (n + 1) (g.1 a b) := rfl
theorem s_sq (n : ℕ) : (s (n + 2) ^ (n + 1)) ^ 2 = 0 := by
  rw [← pow_mul]
  exact s_pow_ge (by omega)
noncomputable def layMat (n : ℕ) (A : Matrix (Fin h) (Fin h) (ZMod 2)) : Matrix (Fin h) (Fin h) (R (n + 2)) :=
  1 + s (n + 2) ^ (n + 1) • A.map (cst (n + 2))
theorem det_layMat (A : Matrix (Fin h) (Fin h) (ZMod 2)) :
    (layMat n A).det = 1 + cst (n + 2) A.trace * s (n + 2) ^ (n + 1) := by
  rw [layMat, Matrix.det_one_add_smul, s_sq, mul_zero, add_zero]
  congr 2
  simp [Matrix.trace, map_sum]
theorem layMat_mul (A B : Matrix (Fin h) (Fin h) (ZMod 2)) : layMat n A * layMat n B = layMat n (A + B) := by
  have h1 : s (n + 2) ^ (n + 1) * s (n + 2) ^ (n + 1) = 0 := by rw [← sq, s_sq]
  rw [layMat, layMat, layMat, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm, h1,
    zero_smul, add_zero, Matrix.map_add _ (map_add _), smul_add]
  abel
noncomputable def lay (A : Matrix (Fin h) (Fin h) (ZMod 2)) (hA : A.trace = 0) : G h (n + 1) :=
  ⟨layMat n A, by rw [det_layMat, hA, map_zero, zero_mul, add_zero]⟩
theorem lay_val (A : Matrix (Fin h) (Fin h) (ZMod 2)) (hA : A.trace = 0) : (lay (n := n) A hA).1 = layMat n A := rfl
theorem lay_mul (A B : Matrix (Fin h) (Fin h) (ZMod 2)) (hA : A.trace = 0) (hB : B.trace = 0) :
    lay (n := n) A hA * lay B hB = lay (A + B) (by rw [trace_add, hA, hB, add_zero]) :=
  Subtype.ext (layMat_mul A B)
theorem layMat_injective : Function.Injective (layMat (h := h) n) := by
  intro A B e
  ext a b
  have h1 := congrFun (congrFun e a) b
  simp only [layMat, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h1
  have h2 := add_left_cancel h1
  have key : ∀ x : ZMod 2, s (n + 2) ^ (n + 1) * cst (n + 2) x = 0 → x = 0 := by
    intro x hx
    fin_cases x
    · rfl
    · exfalso
      have : cst (n + 2) 1 = 1 := map_one _
      change s (n + 2) ^ (n + 1) * cst (n + 2) 1 = 0 at hx
      rw [this, mul_one] at hx
      exact s_pow_ne (by omega) hx
  have h3 := key (A a b - B a b) (by rw [map_sub, mul_sub, h2, sub_self])
  exact sub_eq_zero.1 h3
theorem red_s_pow (n : ℕ) : red (n + 1) (s (n + 2) ^ (n + 1)) = 0 := by
  rw [map_pow, red_s]
  exact s_pow_self _
theorem redG_lay (A : Matrix (Fin h) (Fin h) (ZMod 2)) (hA : A.trace = 0) : redG (lay (n := n) A hA) = 1 := by
  refine Subtype.ext ?_
  ext a b
  rw [redG_apply, lay_val, layMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, red_s_pow,
    zero_mul, add_zero]
  by_cases hab : a = b
  · subst hab
    simp
  · rw [Matrix.one_apply_ne hab, map_zero]
    exact (Matrix.one_apply_ne hab).symm
theorem exists_lay {g : G h (n + 1)} (hg : redG g = 1) : ∃ A hA, g = lay A hA := by
  have h1 : ∀ a b, ∃ c : ZMod 2, g.1 a b = (1 : Matrix (Fin h) (Fin h) (R (n + 2))) a b +
      s (n + 2) ^ (n + 1) * cst (n + 2) c := by
    intro a b
    have h2 : red (n + 1) (g.1 a b - (1 : Matrix (Fin h) (Fin h) (R (n + 2))) a b) = 0 := by
      rw [map_sub, ← redG_apply, hg]
      by_cases hab : a = b
      · subst hab
        simp
      · rw [Matrix.one_apply_ne hab, map_zero, sub_zero]
        exact Matrix.one_apply_ne hab
    obtain ⟨c, hc⟩ := exists_of_red_eq_zero h2
    refine ⟨c, ?_⟩
    rw [mul_comm, ← hc]
    abel
  choose A hA using h1
  have e : g.1 = layMat n (Matrix.of A) := by
    ext a b
    rw [hA, layMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  have htr : (Matrix.of A).trace = 0 := by
    have h2 := g.2
    rw [e, det_layMat] at h2
    have h3 : cst (n + 2) (Matrix.of A).trace * s (n + 2) ^ (n + 1) = 0 := by
      have := congrArg (fun x => x - 1) h2
      simpa using this
    by_contra hne
    have h4 : (Matrix.of A).trace = 1 := by
      generalize (Matrix.of A).trace = x at hne
      fin_cases x
      · exact absurd rfl hne
      · rfl
    rw [h4, map_one, one_mul] at h3
    exact s_pow_ne (by omega) h3
  exact ⟨Matrix.of A, htr, Subtype.ext e⟩
theorem redG_surjective : Function.Surjective (redG : G h (n + 1) →* G h n) := by
  intro g
  choose f hf using red_surjective (n + 1)
  let A : Matrix (Fin h) (Fin h) (R (n + 2)) := g.1.map f
  have hA : A.map (red (n + 1)) = g.1 := by
    ext a b
    simp [A, hf]
  have hd : red (n + 1) A.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, g.2]
  have hdd : A.det * A.det = 1 := by
    obtain ⟨c, hc⟩ := exists_of_red_eq_zero (m := n + 1) (x := A.det - 1) (by rw [map_sub, hd, map_one, sub_self])
    have h1 : A.det = 1 + cst (n + 2) c * s (n + 2) ^ (n + 1) := by rw [← hc]; ring
    have h2 := s_sq n
    have h3 := two_eq_zero (n + 2)
    rw [h1]
    linear_combination (cst (n + 2) c) ^ 2 * h2 +
      (cst (n + 2) c * s (n + 2) ^ (n + 1)) * h3
  let i0 : Fin h := 0
  let B : Matrix (Fin h) (Fin h) (R (n + 2)) := A.updateRow i0 (A.det • A i0)
  have hB : B.det = 1 := by
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hdd]
  refine ⟨(⟨B, hB⟩ : G h (n + 1)), Subtype.ext ?_⟩
  ext a b
  refine (redG_apply (⟨B, hB⟩ : G h (n + 1)) a b).trans ?_
  have h4 : red (n + 1) (A a b) = g.1 a b := congrFun (congrFun hA a) b
  by_cases ha : a = i0
  · subst ha
    simp only [B, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, map_mul, hd, one_mul, h4]
  · simp only [B, Matrix.updateRow_ne ha, h4]
def tr0 (h : ℕ) : AddSubgroup (Matrix (Fin h) (Fin h) (ZMod 2)) := (Matrix.traceAddMonoidHom (Fin h) (ZMod 2)).ker
theorem card_tr0 : Nat.card (tr0 h) = 2 ^ (h ^ 2 - 1) := by
  have h1 := AddSubgroup.card_mul_index (tr0 h)
  have h2 : (tr0 h).index = 2 := by
    rw [tr0, AddSubgroup.index_ker]
    have : (Matrix.traceAddMonoidHom (Fin h) (ZMod 2)).range = ⊤ := by
      rw [AddMonoidHom.range_eq_top]
      intro c
      refine ⟨Matrix.single 0 0 c, ?_⟩
      simp
    rw [this, AddSubgroup.card_top, Nat.card_zmod]
  have h3 : Nat.card (Matrix (Fin h) (Fin h) (ZMod 2)) = 2 ^ (h ^ 2) := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card (Fin h → Fin h → ZMod 2) = _
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul, sq]
  rw [h2, h3] at h1
  have hpos : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ (NeZero.pos h)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpos
  rw [hk, pow_add, pow_one] at h1
  rw [hk, Nat.add_sub_cancel_left]
  omega
theorem card_ker_redG : Nat.card (redG : G h (n + 1) →* G h n).ker = 2 ^ (h ^ 2 - 1) := by
  rw [← card_tr0]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun A : tr0 h => ⟨lay A.1 A.2, redG_lay A.1 A.2⟩) ⟨?_, ?_⟩)
  · intro A B e
    have := congrArg (fun g : (redG : G h (n + 1) →* G h n).ker => g.1.1) e
    exact Subtype.ext (layMat_injective this)
  · rintro ⟨g, hg⟩
    obtain ⟨A, hA, rfl⟩ := exists_lay hg
    exact ⟨⟨A, hA⟩, rfl⟩
theorem card_G_succ : Nat.card (G h (n + 1)) = Nat.card (G h n) * 2 ^ (h ^ 2 - 1) := by
  have h1 := Subgroup.card_mul_index (redG : G h (n + 1) →* G h n).ker
  rw [card_ker_redG, Subgroup.index_ker, MonoidHom.range_eq_top.2 redG_surjective, Subgroup.card_top] at h1
  rw [← h1, mul_comm]
theorem evG_bijective_zero : Function.Bijective (evG : G h 0 →* SL2 h) := by
  constructor
  · intro g g' e
    refine Subtype.ext ?_
    ext a b
    rw [eq_cst_ev (g.1 a b), eq_cst_ev (g'.1 a b)]
    congr 1
    exact congrFun (congrFun (congrArg Subtype.val e) a) b
  · intro A
    refine ⟨th0 0 A, Subtype.ext ?_⟩
    ext a b
    rw [evG_th0, sub_zero, sub_zero]
theorem evG_surjective : Function.Surjective (evG : G h n →* SL2 h) := by
  intro A
  refine ⟨th0 0 A, Subtype.ext ?_⟩
  ext a b
  rw [evG_th0, sub_zero, sub_zero]
theorem card_G (h n : ℕ) [NeZero h] : Nat.card (G h n) = Nat.card (SL2 h) * 2 ^ ((h ^ 2 - 1) * n) := by
  induction n with
  | zero =>
    rw [mul_zero, pow_zero, mul_one]
    exact Nat.card_congr (Equiv.ofBijective _ evG_bijective_zero)
  | succ n ih => rw [card_G_succ, ih, mul_assoc, ← pow_add, mul_add, mul_one]
theorem card_ker_evG : Nat.card (evG : G h n →* SL2 h).ker = 2 ^ ((h ^ 2 - 1) * n) := by
  have h1 := Subgroup.card_mul_index (evG : G h n →* SL2 h).ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 evG_surjective, Subgroup.card_top, card_G, mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
end Nc.Tower
end

-- Nc.Tower.Chain
section
namespace Nc.Tower
variable {h n : ℕ} [NeZero h]
noncomputable def Ker (h n : ℕ) [NeZero h] : Subgroup (G h n) := (evG : G h n →* SL2 h).ker
theorem mem_Ker {g : G h n} : g ∈ Ker h n ↔ evG g = 1 := Iff.rfl
theorem _root_.Paper.prop_tower_kernel (h n : ℕ) [NeZero h] :
    IsPGroup 2 (Ker h n) ∧ Nat.card (Ker h n) = 2 ^ ((h ^ 2 - 1) * n) :=
  ⟨IsPGroup.of_card card_ker_evG, card_ker_evG⟩
def ee (h : ℕ) : ℕ := h * (h - 1) / 2
def JJ (h n : ℕ) : ℕ := (h ^ 2 - 1) * n / ee h
theorem exists_chain (h n : ℕ) [NeZero h] : ∃ Γ : ℕ → Subgroup (G h n), Γ 0 = ⊥ ∧ (∀ j, Γ j ≤ Γ (j + 1)) ∧
    (∀ j, Γ j ≤ Ker h n) ∧ ∀ j ≤ JJ h n, Nat.card (Γ j) = (2 ^ ee h) ^ j := by
  classical
  have step : ∀ j, ∀ H : Subgroup (Ker h n), Nat.card H = 2 ^ (ee h * j) → j < JJ h n →
      ∃ H' : Subgroup (Ker h n), Nat.card H' = 2 ^ (ee h * (j + 1)) ∧ H ≤ H' := by
    intro j H hH hj
    refine Sylow.exists_subgroup_card_pow_prime_le 2 ?_ H hH (Nat.mul_le_mul_left _ (Nat.le_succ j))
    rw [(Paper.prop_tower_kernel h n).2]
    refine pow_dvd_pow 2 ?_
    calc ee h * (j + 1) ≤ ee h * JJ h n := Nat.mul_le_mul_left _ hj
      _ ≤ _ := Nat.mul_div_le _ _
  have h0 : Nat.card (⊥ : Subgroup (Ker h n)) = 2 ^ (ee h * min 0 (JJ h n)) := by simp
  have step' : ∀ j, ∀ H : {H : Subgroup (Ker h n) // Nat.card H = 2 ^ (ee h * min j (JJ h n))},
      ∃ H' : {H : Subgroup (Ker h n) // Nat.card H = 2 ^ (ee h * min (j + 1) (JJ h n))}, H.1 ≤ H'.1 := by
    intro j H
    by_cases hj : j < JJ h n
    · obtain ⟨H', h1, h2⟩ := step j H.1 (by rw [H.2, min_eq_left hj.le]) hj
      exact ⟨⟨H', by rw [h1, min_eq_left (Nat.succ_le_of_lt hj)]⟩, h2⟩
    · refine ⟨⟨H.1, ?_⟩, le_rfl⟩
      rw [H.2, min_eq_right (not_lt.1 hj), min_eq_right ((not_lt.1 hj).trans (Nat.le_succ j))]
  choose nxt hnxt using step'
  let f : (j : ℕ) → {H : Subgroup (Ker h n) // Nat.card H = 2 ^ (ee h * min j (JJ h n))} := fun j =>
    Nat.rec ⟨⊥, h0⟩ nxt j
  have hf : ∀ j, (f j).1 ≤ (f (j + 1)).1 := fun j => hnxt j (f j)
  refine ⟨fun j => (f j).1.map (Ker h n).subtype, ?_, ?_, ?_, ?_⟩
  · exact Subgroup.map_bot _
  · exact fun j => Subgroup.map_mono (hf j)
  · intro j g hg
    obtain ⟨k, -, rfl⟩ := hg
    exact k.2
  · intro j hj
    rw [Nat.card_congr ((f j).1.equivMapOfInjective _ (Subgroup.subtype_injective _)).toEquiv.symm, (f j).2,
      min_eq_left hj, pow_mul]
end Nc.Tower
end

-- Nc.Tower.Coord
section
namespace Nc.Tower
theorem exists_coord {P Q : Type*} [Group P] [Group Q] (φ : P →* Q) (hφ : Function.Injective φ) :
    ∃ co : Q → P, ∀ p q, co (φ p * q) = p * co q := by
  let r : Setoid Q :=
    { r := fun q q' => ∃ p, q' = φ p * q
      iseqv := ⟨fun q => ⟨1, by simp⟩, fun {q q'} ⟨p, hp⟩ => ⟨p⁻¹, by rw [hp, map_inv, inv_mul_cancel_left]⟩,
        fun {q q' q''} ⟨p, hp⟩ ⟨p', hp'⟩ => ⟨p' * p, by rw [hp', hp, map_mul, mul_assoc]⟩⟩ }
  have h1 : ∀ q : Q, ∃ p, q = φ p * (Quotient.mk r q).out := fun q => Quotient.exact (Quotient.out_eq (Quotient.mk r q))
  choose co hco using h1
  refine ⟨co, fun p q => ?_⟩
  apply hφ
  have h2 : Quotient.mk r (φ p * q) = Quotient.mk r q := (Quotient.sound (s := r) ⟨p, rfl⟩ : Quotient.mk r q = _).symm
  have h3 := hco (φ p * q)
  rw [h2] at h3
  have h4 := hco q
  have h5 : φ (co (φ p * q)) * (Quotient.mk r q).out = φ p * (φ (co q) * (Quotient.mk r q).out) := by
    rw [← h3, ← h4]
  rw [← mul_assoc] at h5
  rw [map_mul]
  exact mul_right_cancel h5
theorem exists_first {Q : Type*} [Finite Q] (i : Q → Q) (hi : ∀ q, i (i q) = q) (hne : ∀ q, i q ≠ q) :
    ∃ F : Q → Prop, ∀ q, F (i q) ↔ ¬ F q := by
  obtain ⟨N, ⟨φ⟩⟩ := Finite.exists_equiv_fin Q
  refine ⟨fun q => φ q < φ (i q), fun q => ?_⟩
  simp only [hi, not_lt]
  constructor
  · exact fun h => h.le
  · exact fun h => lt_of_le_of_ne h fun e => hne q (φ.injective e)
variable {h n : ℕ} [NeZero h]
noncomputable def thQ (i : Fin h) : U h →* SL2 h := (evG : G h 0 →* SL2 h).comp (th i)
theorem evG_th (i : Fin h) (u : U h) : evG (th i u : G h n) = thQ i u := by
  refine Subtype.ext ?_
  ext a b
  rw [thQ]
  change (evG (th0 i u.1 : G h n)).1 a b = (evG (th0 i u.1 : G h 0)).1 a b
  rw [evG_th0, evG_th0]
theorem thQ_injective (i : Fin h) : Function.Injective (thQ i : U h →* SL2 h) := by
  intro u v e
  exact Subtype.ext (evG_th0_injective (n := 0) i e)
noncomputable def coQ (i : Fin h) : SL2 h → U h := (exists_coord (thQ i) (thQ_injective i)).choose
theorem coQ_mul (i : Fin h) (u : U h) (q : SL2 h) : coQ i (thQ i u * q) = u * coQ i q :=
  (exists_coord (thQ i) (thQ_injective i)).choose_spec u q
theorem x_ne_one (l : Fin (h - 1)) : x h l ≠ 1 := by
  intro e
  have h1 := congrFun (congrFun (congrArg (fun u : U h => u.1.1) e) (lo l)) (hi l)
  simp only [x_val] at h1
  rw [Matrix.add_apply, Matrix.single_apply_same] at h1
  have h2 : ((1 : U h).1.1 : Matrix (Fin h) (Fin h) (ZMod 2)) (lo l) (hi l) = 0 :=
    Matrix.one_apply_ne (lo_ne_hi l)
  rw [h2, Matrix.one_apply_ne (lo_ne_hi l)] at h1
  exact absurd h1 (by decide)
theorem x_mul_self (l : Fin (h - 1)) : x h l * x h l = 1 := by
  refine Subtype.ext (Subtype.ext ?_)
  refine (Matrix.transvection_mul_transvection_same _ _ (lo_ne_hi l) (1 : ZMod 2) 1).trans ?_
  rw [show (1 : ZMod 2) + 1 = 0 from rfl, Matrix.transvection_zero]
  rfl
theorem exists_other (h2 : 2 ≤ h) (k : Fin h) : ∃ i : Fin h, k ≠ i := by
  by_contra hc
  push Not at hc
  have h1 := hc (k - 1)
  exact sub_one_ne h2 k h1.symm
theorem gen_ne (h2 : 2 ≤ h) (k : Fin h) : evG (gen h2 k : G h n) ≠ 1 := by
  obtain ⟨i, hi⟩ := exists_other h2 k
  obtain ⟨l, rfl⟩ := exists_sh hi
  rw [← th_x h2 i l]
  intro e
  exact x_ne_one l (evG_th_eq_one e)
theorem exists_firstQ (h2 : 2 ≤ h) (k : Fin h) :
    ∃ F : SL2 h → Prop, ∀ q, F (evG (gen h2 k : G h 0) * q) ↔ ¬ F q := by
  refine exists_first _ (fun q => ?_) fun q e => ?_
  · rw [← mul_assoc, ← map_mul, gen_mul_self, map_one, one_mul]
  · exact gen_ne (n := 0) h2 k (by simpa using e)
def FQ (h2 : 2 ≤ h) (k : Fin h) : SL2 h → Prop := (exists_firstQ h2 k).choose
theorem evG_gen (h2 : 2 ≤ h) (k : Fin h) : evG (gen h2 k : G h n) = evG (gen h2 k : G h 0) := by
  obtain ⟨i, hi⟩ := exists_other h2 k
  obtain ⟨l, rfl⟩ := exists_sh hi
  rw [← th_x h2 i l, ← th_x h2 i l, evG_th, evG_th]
theorem FQ_iff (h2 : 2 ≤ h) (k : Fin h) (q : SL2 h) : FQ h2 k (evG (gen h2 k : G h n) * q) ↔ ¬ FQ h2 k q := by
  rw [evG_gen]
  exact (exists_firstQ h2 k).choose_spec q
theorem exists_firstU (l : Fin (h - 1)) : ∃ F : U h → Prop, ∀ u, F (x h l * u) ↔ ¬ F u := by
  refine exists_first _ (fun u => ?_) fun u e => ?_
  · rw [← mul_assoc, x_mul_self, one_mul]
  · exact x_ne_one l (by simpa using e)
def FU (l : Fin (h - 1)) : U h → Prop := (exists_firstU l).choose
theorem FU_iff (l : Fin (h - 1)) (u : U h) : FU l (x h l * u) ↔ ¬ FU l u := (exists_firstU l).choose_spec u
end Nc.Tower
end

-- Nc.Tow.Defs
section
namespace Nc.Tow
open Finset
structure Tower (h b D J r : ℕ) where
  X : ℕ → Type
  Ed : ℕ → Type
  V : ℕ → Fin h → Type
  Fl : Type
  Nr : Type
  [fX : ∀ j, Fintype (X j)]
  [dX : ∀ j, DecidableEq (X j)]
  [fE : ∀ j, Fintype (Ed j)]
  [dE : ∀ j, DecidableEq (Ed j)]
  [fV : ∀ j i, Fintype (V j i)]
  [dV : ∀ j i, DecidableEq (V j i)]
  [fF : Fintype Fl]
  [dF : DecidableEq Fl]
  [fN : Fintype Nr]
  [dN' : DecidableEq Nr]
  e0 : ∀ {j}, Ed j → X j
  e1 : ∀ {j}, Ed j → X j
  e_ne : ∀ {j} (e : Ed j), e0 e ≠ e1 e
  ty : ∀ {j}, Ed j → Fin h
  card_ed : ∀ j ≤ J, ∀ i, 2 * (univ.filter fun e : Ed j => ty e = i).card = r * Fintype.card (X j)
  deg : ∀ j ≤ J, ∀ (c : X j) i, (univ.filter fun e : Ed j => ty e = i ∧ (e0 e = c ∨ e1 e = c)).card ≤ r
  vx : ∀ {j} i, X j → V j i
  co : ∀ {j} (i : Fin h), X j → Fl
  vx_co : ∀ {j}, j ≤ J → ∀ i, Function.Bijective fun c : X j => (vx i c, co i c)
  card_fl : Fintype.card Fl = b
  cN : Nr → Fl
  dN : Nr → Fl
  n_ne : ∀ ν, cN ν ≠ dN ν
  nr : ∀ {j}, j ≤ J → ∀ i, {e : Ed j // ty e ≠ i} ≃ V j i × Nr
  nr_vx0 : ∀ {j} (hj : j ≤ J) i (e : {e : Ed j // ty e ≠ i}), vx i (e0 e.1) = (nr hj i e).1
  nr_vx1 : ∀ {j} (hj : j ≤ J) i (e : {e : Ed j // ty e ≠ i}), vx i (e1 e.1) = (nr hj i e).1
  nr_co : ∀ {j} (hj : j ≤ J) i (e : {e : Ed j // ty e ≠ i}),
    s(co i (e0 e.1), co i (e1 e.1)) = s(cN (nr hj i e).2, dN (nr hj i e).2)
  π : ∀ {j}, X j → X (j + 1)
  πE : ∀ {j}, Ed j → Ed (j + 1)
  πV : ∀ {j} {i}, V j i → V (j + 1) i
  π_ends : ∀ {j}, j < J → ∀ e : Ed j, s(e0 (πE e), e1 (πE e)) = s(π (e0 e), π (e1 e))
  π_ty : ∀ {j}, j < J → ∀ e : Ed j, ty (πE e) = ty e
  card_X : ∀ j < J, Fintype.card (X j) = D * Fintype.card (X (j + 1))
  fibre : ∀ {j}, j < J → ∀ ē : Ed (j + 1), (univ.filter fun e : Ed j => πE e = ē).card ≤ D
  π_vx : ∀ {j}, j < J → ∀ i (c : X j), vx i (π c) = πV (vx i c)
  π_co : ∀ {j}, j < J → ∀ i (c : X j), co i (π c) = co i c
  host : ∀ {j} i, V j i → X (j + 1)
  host_inj : ∀ {j}, j < J → ∀ i, Function.Injective (host i : V j i → X (j + 1))
  host_vx : ∀ {j}, j < J → ∀ i (v : V j i), vx i (host i v) = πV v
instance Tower.inst_fX {h b D J r : ℕ} (t : Tower h b D J r) : ∀ i, Fintype (t.X i) := t.fX
instance Tower.inst_dX {h b D J r : ℕ} (t : Tower h b D J r) : ∀ i, DecidableEq (t.X i) := t.dX
instance Tower.inst_fE {h b D J r : ℕ} (t : Tower h b D J r) : ∀ i, Fintype (t.Ed i) := t.fE
instance Tower.inst_dE {h b D J r : ℕ} (t : Tower h b D J r) : ∀ i, DecidableEq (t.Ed i) := t.dE
instance Tower.inst_fV {h b D J r : ℕ} (t : Tower h b D J r) : ∀ i j, Fintype (t.V i j) := t.fV
instance Tower.inst_dV {h b D J r : ℕ} (t : Tower h b D J r) : ∀ i j, DecidableEq (t.V i j) := t.dV
instance Tower.inst_fF {h b D J r : ℕ} (t : Tower h b D J r) : Fintype t.Fl := t.fF
instance Tower.inst_dF {h b D J r : ℕ} (t : Tower h b D J r) : DecidableEq t.Fl := t.dF
instance Tower.inst_fN {h b D J r : ℕ} (t : Tower h b D J r) : Fintype t.Nr := t.fN
instance Tower.inst_dN' {h b D J r : ℕ} (t : Tower h b D J r) : DecidableEq t.Nr := t.dN'
namespace Tower
variable {h b D J r : ℕ} (T : Tower h b D J r)
def step {j : ℕ} (e : T.Ed j) (c : T.X j) : T.X j := if T.e0 e = c then T.e1 e else T.e0 e
def Walk {j : ℕ} : T.X j → List (T.Ed j) → T.X j → Prop
  | c, [], c' => c = c'
  | c, e :: l, c' => (T.e0 e = c ∨ T.e1 e = c) ∧ Walk (T.step e c) l c'
end Tower
structure Routes {h b D J r : ℕ} (T : Tower h b D J r) (m Uu : ℕ) where
  rt : T.X 0 → T.X 0 → List (T.Ed 0)
  walk : ∀ c c', T.Walk c (rt c c') c'
  len : ∀ c c', (rt c c').length ≤ m
  use : ∀ e : T.Ed 0, ∑ c, ∑ c', (rt c c').count e ≤ Uu
end Nc.Tow
end

-- Nc.Tower.Inst
section
namespace Nc.Tower
open Finset
variable (h n : ℕ) [NeZero h]
noncomputable def Gam : ℕ → Subgroup (G h n) := (exists_chain h n).choose
theorem Gam_zero : Gam h n 0 = ⊥ := (exists_chain h n).choose_spec.1
theorem Gam_le (j : ℕ) : Gam h n j ≤ Gam h n (j + 1) := (exists_chain h n).choose_spec.2.1 j
theorem Gam_ker (j : ℕ) : Gam h n j ≤ Ker h n := (exists_chain h n).choose_spec.2.2.1 j
theorem card_Gam {j : ℕ} (hj : j ≤ JJ h n) : Nat.card (Gam h n j) = (2 ^ ee h) ^ j :=
  (exists_chain h n).choose_spec.2.2.2 j hj
abbrev XX (j : ℕ) : Type := G h n ⧸ Gam h n j
noncomputable instance instFintypeXX (j : ℕ) : Fintype (XX h n j) := Fintype.ofFinite _
noncomputable instance instDecXX (j : ℕ) : DecidableEq (XX h n j) := Classical.decEq _
variable {h n}
noncomputable def evX {j : ℕ} : XX h n j → SL2 h :=
  Quotient.lift (fun g => evG g) (by
    intro a b hab
    have h1 : a⁻¹ * b ∈ Gam h n j := QuotientGroup.leftRel_apply.1 hab
    have h2 := mem_Ker.1 (Gam_ker h n j h1)
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2)
theorem evX_mk {j : ℕ} (g : G h n) : evX (QuotientGroup.mk g : XX h n j) = evG g := rfl
theorem evX_smul {j : ℕ} (g : G h n) (c : XX h n j) : evX (g • c) = evG g * evX c := by
  induction c using QuotientGroup.induction_on with
  | H a =>
    change evX (QuotientGroup.mk (g * a) : XX h n j) = _
    rw [evX_mk, map_mul]
    rfl
noncomputable def pr {j : ℕ} : XX h n j → XX h n (j + 1) := Subgroup.quotientMapOfLE (Gam_le h n j)
theorem _root_.Paper.prop_tower_equivariant {j : ℕ} (g : G h n) (c : XX h n j) : pr (g • c) = g • pr c := by
  induction c using QuotientGroup.induction_on with
  | H a => rfl
theorem evX_pr {j : ℕ} (c : XX h n j) : evX (pr c) = evX c := by
  induction c using QuotientGroup.induction_on with
  | H a => rfl
noncomputable def cor {j : ℕ} (i : Fin h) (c : XX h n j) : U h := coQ i (evX c)
theorem cor_th {j : ℕ} (i : Fin h) (u : U h) (c : XX h n j) : cor i ((th i u : G h n) • c) = u * cor i c := by
  rw [cor, cor, evX_smul, evG_th, coQ_mul]
theorem cor_pr {j : ℕ} (i : Fin h) (c : XX h n j) : cor i (pr c) = cor i c := by rw [cor, cor, evX_pr]
variable (h n) in
abbrev VV (j : ℕ) (i : Fin h) : Type := {c : XX h n j // cor i c = 1}
noncomputable instance instFintypeVV (j : ℕ) (i : Fin h) : Fintype (VV h n j i) := Fintype.ofFinite _
noncomputable instance instDecVV (j : ℕ) (i : Fin h) : DecidableEq (VV h n j i) := Classical.decEq _
noncomputable def vert {j : ℕ} (i : Fin h) (c : XX h n j) : VV h n j i :=
  ⟨(th i (cor i c)⁻¹ : G h n) • c, by rw [cor_th, inv_mul_cancel]⟩
theorem vert_val {j : ℕ} (i : Fin h) (c : XX h n j) : (vert i c).1 = (th i (cor i c)⁻¹ : G h n) • c := rfl
theorem th_vert {j : ℕ} (i : Fin h) (c : XX h n j) : (th i (cor i c) : G h n) • (vert i c).1 = c := by
  rw [vert_val, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
theorem vert_th {j : ℕ} (i : Fin h) (u : U h) (c : XX h n j) : vert i ((th i u : G h n) • c) = vert i c := by
  refine Subtype.ext ?_
  rw [vert_val, vert_val, cor_th, ← mul_smul, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
theorem vert_of {j : ℕ} (i : Fin h) (v : VV h n j i) : vert i v.1 = v := by
  refine Subtype.ext ?_
  rw [vert_val, v.2, inv_one, map_one, one_smul]
theorem vert_cor_bijective (j : ℕ) (i : Fin h) : Function.Bijective fun c : XX h n j => (vert i c, cor i c) := by
  constructor
  · intro c c' e
    simp only [Prod.mk.injEq] at e
    rw [← th_vert i c, ← th_vert i c', e.1, e.2]
  · rintro ⟨v, u⟩
    refine ⟨(th i u : G h n) • v.1, ?_⟩
    simp only
    rw [vert_th, vert_of, cor_th, v.2, mul_one]
variable (h n) in
abbrev EE (h2 : 2 ≤ h) (j : ℕ) : Type := {p : Fin h × XX h n j // FQ h2 p.1 (evX p.2)}
noncomputable instance instFintypeEE (h2 : 2 ≤ h) (j : ℕ) : Fintype (EE h n h2 j) := Fintype.ofFinite _
noncomputable instance instDecEE (h2 : 2 ≤ h) (j : ℕ) : DecidableEq (EE h n h2 j) := Classical.decEq _
theorem FQ_gen {j : ℕ} (h2 : 2 ≤ h) (k : Fin h) (c : XX h n j) :
    FQ h2 k (evX ((gen h2 k : G h n) • c)) ↔ ¬ FQ h2 k (evX c) := by rw [evX_smul, FQ_iff]
theorem gen_gen {j : ℕ} (h2 : 2 ≤ h) (k : Fin h) (c : XX h n j) :
    (gen h2 k : G h n) • (gen h2 k : G h n) • c = c := by rw [← mul_smul, gen_mul_self, one_smul]
theorem _root_.Paper.prop_tower_free {j : ℕ} (i : Fin h) (u : U h) (c : XX h n j) (e : (th i u : G h n) • c = c) :
    u = 1 := by
  have h1 := congrArg (cor i) e
  rwa [cor_th, mul_eq_right] at h1
theorem _root_.Paper.prop_tower_cosets {j : ℕ} (h2 : 2 ≤ h) (i : Fin h) (c : XX h n j) (u : U h) :
    (th i u : G h n) • c ≠ (gen h2 i : G h n) • c := by
  intro e
  have h1 := congrArg evX e
  rw [evX_smul, evX_smul, mul_left_inj] at h1
  have hi : (i - 1 : Fin h) ≠ i := sub_one_ne h2 i
  have h2' := congrArg (fun M : SL2 h => M.1 (i - 1) i) h1
  simp only [th, MonoidHom.comp_apply, evG_th0] at h2'
  rw [evG_apply, gen_val] at h2'
  simp [Matrix.transvection, Matrix.one_apply_ne hi, tt] at h2'
  rw [(u.2 _ _).1 (Fin.pos_iff_ne_zero.2 fun h0 => hi (by rw [neg_eq_zero.1 h0, sub_zero]))] at h2'
  split_ifs at h2' <;> simp [ev_t] at h2'
theorem gen_smul_ne {j : ℕ} (h2 : 2 ≤ h) (k : Fin h) (c : XX h n j) : (gen h2 k : G h n) • c ≠ c := fun e =>
  Paper.prop_tower_cosets h2 k c 1 (by rw [map_one, one_smul, e])
noncomputable def edge {j : ℕ} (h2 : 2 ≤ h) (k : Fin h) (c : XX h n j) : EE h n h2 j :=
  open Classical in
  if hc : FQ h2 k (evX c) then ⟨(k, c), hc⟩ else ⟨(k, (gen h2 k : G h n) • c), (FQ_gen h2 k c).2 hc⟩
theorem edge_type {j : ℕ} (h2 : 2 ≤ h) (k : Fin h) (c : XX h n j) : (edge h2 k c).1.1 = k := by
  unfold edge
  split_ifs <;> rfl
theorem edge_end {j : ℕ} (h2 : 2 ≤ h) (k : Fin h) (c : XX h n j) :
    (edge h2 k c).1.2 = c ∨ (edge h2 k c).1.2 = (gen h2 k : G h n) • c := by
  unfold edge
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem edge_self {j : ℕ} (h2 : 2 ≤ h) (e : EE h n h2 j) : edge h2 e.1.1 e.1.2 = e := by
  unfold edge
  rw [dif_pos e.2]
theorem edge_gen {j : ℕ} (h2 : 2 ≤ h) (k : Fin h) (c : XX h n j) : edge h2 k ((gen h2 k : G h n) • c) = edge h2 k c := by
  unfold edge
  by_cases hc : FQ h2 k (evX c)
  · rw [dif_pos hc, dif_neg (fun e => (FQ_gen h2 k c).1 e hc)]
    exact Subtype.ext (Prod.ext rfl (gen_gen h2 k c))
  · rw [dif_neg hc, dif_pos ((FQ_gen h2 k c).2 hc)]
theorem card_edges (h2 : 2 ≤ h) (j : ℕ) (i : Fin h) :
    2 * (univ.filter fun e : EE h n h2 j => e.1.1 = i).card = 1 * Fintype.card (XX h n j) := by
  classical
  have h1 : (univ.filter fun e : EE h n h2 j => e.1.1 = i).card =
      (univ.filter fun c : XX h n j => FQ h2 i (evX c)).card := by
    refine Finset.card_bij' (fun e _ => e.1.2) (fun c _ => edge h2 i c) ?_ ?_ ?_ ?_
    · intro e he
      rw [mem_filter] at he ⊢
      exact ⟨mem_univ _, he.2 ▸ e.2⟩
    · intro c _
      rw [mem_filter]
      exact ⟨mem_univ _, edge_type h2 i c⟩
    · intro e he
      rw [mem_filter] at he
      rw [← he.2]
      exact edge_self h2 e
    · intro c hc
      rw [mem_filter] at hc
      unfold edge
      rw [dif_pos hc.2]
  have h3 : (univ.filter fun c : XX h n j => FQ h2 i (evX c)).card =
      (univ.filter fun c : XX h n j => ¬ FQ h2 i (evX c)).card := by
    refine Finset.card_bij' (fun c _ => (gen h2 i : G h n) • c) (fun c _ => (gen h2 i : G h n) • c) ?_ ?_ ?_ ?_
    · intro c hc
      rw [mem_filter] at hc ⊢
      exact ⟨mem_univ _, fun e => (FQ_gen h2 i c).1 e hc.2⟩
    · intro c hc
      rw [mem_filter] at hc ⊢
      exact ⟨mem_univ _, (FQ_gen h2 i c).2 hc.2⟩
    · intro c _; exact gen_gen h2 i c
    · intro c _; exact gen_gen h2 i c
  have h4 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (XX h n j))) (fun c => FQ h2 i (evX c))
  rw [Finset.card_univ] at h4
  rw [h1, one_mul]
  omega
theorem deg_edges (h2 : 2 ≤ h) (j : ℕ) (c : XX h n j) (i : Fin h) :
    (univ.filter fun e : EE h n h2 j => e.1.1 = i ∧ (e.1.2 = c ∨ (gen h2 e.1.1 : G h n) • e.1.2 = c)).card ≤ 1 := by
  rw [Finset.card_le_one]
  have key : ∀ e ∈ univ.filter fun e : EE h n h2 j => e.1.1 = i ∧ (e.1.2 = c ∨ (gen h2 e.1.1 : G h n) • e.1.2 = c),
      e = edge h2 i c := by
    intro e he
    rw [mem_filter] at he
    obtain ⟨-, h1, h3 | h3⟩ := he
    · rw [← h1, ← h3, edge_self]
    · rw [← h1, ← h3, edge_gen, edge_self]
  intro e he e' he'
  rw [key e he, key e' he']
abbrev NN (h : ℕ) [NeZero h] : Type := {p : Fin (h - 1) × U h // FU p.1 p.2}
noncomputable instance instFintypeNN : Fintype (NN h) := Fintype.ofFinite _
noncomputable instance instDecNN : DecidableEq (NN h) := Classical.decEq _
noncomputable instance instDecU : DecidableEq (U h) := Classical.decEq _
noncomputable def npair (l : Fin (h - 1)) (u : U h) : NN h :=
  open Classical in if hu : FU l u then ⟨(l, u), hu⟩ else ⟨(l, x h l * u), (FU_iff l u).2 hu⟩
theorem npair_type (l : Fin (h - 1)) (u : U h) : (npair l u).1.1 = l := by
  unfold npair
  split_ifs <;> rfl
theorem npair_sym (l : Fin (h - 1)) (u : U h) :
    s(u, x h l * u) = s((npair l u).1.2, x h (npair l u).1.1 * (npair l u).1.2) := by
  unfold npair
  split_ifs
  · rfl
  · simp only
    rw [← mul_assoc, x_mul_self, one_mul, Sym2.eq_swap]
theorem npair_eq {l : Fin (h - 1)} {u u' : U h} (e : npair l u = npair l u') : u = u' ∨ u = x h l * u' := by
  unfold npair at e
  split_ifs at e with h1 h3 h3
  · exact Or.inl (congrArg (fun p => p.1.2) e)
  · exact Or.inr (congrArg (fun p => p.1.2) e)
  · right
    have h4 : x h l * u = u' := congrArg (fun p => p.1.2) e
    rw [← h4, ← mul_assoc, x_mul_self, one_mul]
  · left
    have h4 : x h l * u = x h l * u' := congrArg (fun p => p.1.2) e
    exact mul_left_cancel h4
theorem npair_self (ν : NN h) : npair ν.1.1 ν.1.2 = ν := by
  unfold npair
  rw [dif_pos ν.2]
theorem npair_x (l : Fin (h - 1)) (u : U h) : npair l (x h l * u) = npair l u := by
  unfold npair
  by_cases hu : FU l u
  · rw [dif_pos hu, dif_neg (fun e => (FU_iff l u).1 e hu)]
    refine Subtype.ext (Prod.ext rfl ?_)
    simp only
    rw [← mul_assoc, x_mul_self, one_mul]
  · rw [dif_neg hu, dif_pos ((FU_iff l u).2 hu)]
noncomputable def idx (i k : Fin h) (hk : k ≠ i) : Fin (h - 1) := (exists_sh hk).choose
theorem sh_idx (i k : Fin h) (hk : k ≠ i) : sh i (idx i k hk) = k := (exists_sh hk).choose_spec
theorem idx_sh (i : Fin h) (l : Fin (h - 1)) : idx i (sh i l) (sh_ne i l) = l :=
  sh_injective i (sh_idx i _ _)
theorem gen_idx (h2 : 2 ≤ h) (i k : Fin h) (hk : k ≠ i) : (gen h2 k : G h n) = th i (x h (idx i k hk)) := by
  rw [th_x h2, sh_idx]
noncomputable def nearFun (h2 : 2 ≤ h) (j : ℕ) (i : Fin h) (e : {e : EE h n h2 j // e.1.1 ≠ i}) : VV h n j i × NN h :=
  (vert i e.1.1.2, npair (idx i e.1.1.1 e.2) (cor i e.1.1.2))
theorem nearFun_bijective (h2 : 2 ≤ h) (j : ℕ) (i : Fin h) : Function.Bijective (nearFun (n := n) h2 j i) := by
  constructor
  · rintro ⟨⟨⟨k, c⟩, hc⟩, hk⟩ ⟨⟨⟨k', c'⟩, hc'⟩, hk'⟩ e
    simp only [nearFun, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have hl : idx i k hk = idx i k' hk' := by
      have h6 : (npair (idx i k hk) (cor i c)).1.1 = (npair (idx i k' hk') (cor i c')).1.1 :=
        congrArg (fun p : NN h => p.1.1) e2
      rw [npair_type, npair_type] at h6
      exact h6
    have hkk : k = k' := by rw [← sh_idx i k hk, hl, sh_idx]
    subst hkk
    have hcc : c = c' := by
      rcases npair_eq e2 with e3 | e3
      · exact (vert_cor_bijective j i).1 (Prod.ext e1 e3)
      · exfalso
        have h3 : c = (gen h2 k : G h n) • c' := by
          refine (vert_cor_bijective j i).1 (Prod.ext ?_ ?_)
          · simp only
            rw [gen_idx h2 i k hk, vert_th, e1]
          · simp only
            rw [gen_idx h2 i k hk, cor_th, e3]
        have h4 : FQ h2 k (evX c) := hc
        rw [h3] at h4
        exact (FQ_gen h2 k c').1 h4 hc'
    subst hcc
    rfl
  · rintro ⟨v, ν⟩
    let l := ν.1.1
    let c : XX h n j := (th i ν.1.2 : G h n) • v.1
    have hk : sh i l ≠ i := sh_ne i l
    refine ⟨⟨edge h2 (sh i l) c, by rw [edge_type]; exact hk⟩, ?_⟩
    have h5 : ∀ (k : Fin h) (hk' : k ≠ i), k = sh i l → idx i k hk' = l := by
      rintro k hk' rfl
      exact idx_sh i l
    have hg : (gen h2 (sh i l) : G h n) = th i (x h l) := (th_x h2 i l).symm
    refine Prod.ext ?_ ?_
    · change vert i (edge h2 (sh i l) c).1.2 = v
      rcases edge_end h2 (sh i l) c with e | e
      · rw [e, vert_th, vert_of]
      · rw [e, hg, vert_th, vert_th, vert_of]
    · change npair (idx i (edge h2 (sh i l) c).1.1 _) (cor i (edge h2 (sh i l) c).1.2) = ν
      rw [h5 _ _ (edge_type h2 (sh i l) c)]
      rcases edge_end h2 (sh i l) c with e | e
      · rw [e, cor_th, v.2, mul_one]
        exact npair_self ν
      · rw [e, hg, cor_th, npair_x, cor_th, v.2, mul_one]
        exact npair_self ν
noncomputable def prE {j : ℕ} (h2 : 2 ≤ h) (e : EE h n h2 j) : EE h n h2 (j + 1) :=
  ⟨(e.1.1, pr e.1.2), by rw [evX_pr]; exact e.2⟩
noncomputable def prV {j : ℕ} {i : Fin h} (v : VV h n j i) : VV h n (j + 1) i := ⟨pr v.1, by rw [cor_pr, v.2]⟩
theorem vert_pr {j : ℕ} (i : Fin h) (c : XX h n j) : vert i (pr c) = prV (vert i c) := by
  refine Subtype.ext ?_
  rw [vert_val, cor_pr, ← Paper.prop_tower_equivariant]
  rfl
theorem card_XX {j : ℕ} (hj : j ≤ JJ h n) : Fintype.card (XX h n j) * (2 ^ ee h) ^ j = Nat.card (G h n) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Gam h n j), card_Gam h n hj, Nat.card_eq_fintype_card]
theorem card_XX_succ {j : ℕ} (hj : j < JJ h n) :
    Fintype.card (XX h n j) = 2 ^ ee h * Fintype.card (XX h n (j + 1)) := by
  have h1 := card_XX (h := h) (n := n) hj.le
  have h3 := card_XX (h := h) (n := n) (Nat.succ_le_of_lt hj)
  have hp : 0 < (2 ^ ee h) ^ j := Nat.pow_pos (Nat.pow_pos (by omega))
  refine Nat.eq_of_mul_eq_mul_right hp ?_
  rw [h1, ← h3, Nat.succ_eq_add_one, pow_succ]
  ring
theorem _root_.Paper.prop_tower_fibre {j : ℕ} (hj : j < JJ h n) (d : XX h n (j + 1)) :
    (univ.filter fun c : XX h n j => pr c = d).card = 2 ^ ee h := by
  classical
  have h1 : ∀ (g : G h n) (d : XX h n (j + 1)), (univ.filter fun c : XX h n j => pr c = d).card =
      (univ.filter fun c : XX h n j => pr c = g • d).card := by
    intro g d
    refine Finset.card_bij' (fun c _ => g • c) (fun c _ => g⁻¹ • c) ?_ ?_ ?_ ?_
    · intro c hc
      rw [mem_filter] at hc ⊢
      exact ⟨mem_univ _, by rw [Paper.prop_tower_equivariant, hc.2]⟩
    · intro c hc
      rw [mem_filter] at hc ⊢
      exact ⟨mem_univ _, by rw [Paper.prop_tower_equivariant, hc.2, inv_smul_smul]⟩
    · intro c _; exact inv_smul_smul g c
    · intro c _; exact smul_inv_smul g c
  have h3 : ∀ d' : XX h n (j + 1), (univ.filter fun c : XX h n j => pr c = d').card =
      (univ.filter fun c : XX h n j => pr c = d).card := by
    intro d'
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (G h n) d' d
    exact h1 g d'
  have h4 : Fintype.card (XX h n j) = ∑ d' : XX h n (j + 1), (univ.filter fun c : XX h n j => pr c = d').card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun c _ => mem_univ _
  rw [Finset.sum_congr rfl fun d' _ => h3 d', Finset.sum_const, Finset.card_univ, smul_eq_mul, card_XX_succ hj,
    mul_comm] at h4
  exact (Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.2 ⟨d⟩) h4).symm
theorem fibre_edges {j : ℕ} (h2 : 2 ≤ h) (hj : j < JJ h n) (d : EE h n h2 (j + 1)) :
    (univ.filter fun e : EE h n h2 j => prE h2 e = d).card ≤ 2 ^ ee h := by
  rw [← Paper.prop_tower_fibre hj d.1.2]
  refine Finset.card_le_card_of_injOn (fun e => e.1.2) ?_ ?_
  · intro e he
    rw [Finset.mem_coe, mem_filter] at he ⊢
    exact ⟨mem_univ _, congrArg (fun p : EE h n h2 (j + 1) => p.1.2) he.2⟩
  · intro e he e' he' hee
    rw [Finset.mem_coe, mem_filter] at he he'
    have h1 : e.1.1 = e'.1.1 := by
      have a1 := congrArg (fun p : EE h n h2 (j + 1) => p.1.1) he.2
      have a2 := congrArg (fun p : EE h n h2 (j + 1) => p.1.1) he'.2
      exact a1.trans a2.symm
    exact Subtype.ext (Prod.ext h1 hee)
theorem _root_.Paper.prop_tower_cosets_over {j : ℕ} {i : Fin h} (hj : j < JJ h n) (v : VV h n (j + 1) i) :
    (univ.filter fun w : VV h n j i => prV w = v).card = 2 ^ ee h := by
  rw [← Paper.prop_tower_fibre hj v.1]
  refine Finset.card_bij (fun w _ => w.1) (fun w hw => mem_filter.2 ⟨mem_univ _, congrArg Subtype.val (mem_filter.1 hw).2⟩)
    (fun w _ w' _ e => Subtype.ext e) (fun c hc => ⟨⟨c, ?_⟩, mem_filter.2 ⟨mem_univ _, Subtype.ext (mem_filter.1 hc).2⟩, rfl⟩)
  rw [← cor_pr, (mem_filter.1 hc).2]
  exact v.2
theorem _root_.Paper.prop_tower_representatives {j : ℕ} (i : Fin h) (c : XX h n j) :
    ∃! v : VV h n j i, ∃ u : U h, (th i u : G h n) • v.1 = c := by
  refine ⟨vert i c, ⟨cor i c, th_vert i c⟩, ?_⟩
  rintro v ⟨u, rfl⟩
  rw [vert_th, vert_of]
theorem exists_host (j : ℕ) (i : Fin h) : ∃ f : VV h n j i → XX h n (j + 1), j < JJ h n →
    Function.Injective f ∧ ∀ v, vert i (f v) = prV v := by
  classical
  by_cases hj : j < JJ h n
  · have h1 : ∀ d : VV h n (j + 1) i, Nonempty ({v : VV h n j i // prV v = d} ↪ U h) := by
      intro d
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [card_U, ← ee, ← Paper.prop_tower_cosets_over hj d, Fintype.card_subtype]
    let φ : ∀ d : VV h n (j + 1) i, {v : VV h n j i // prV v = d} ↪ U h := fun d => (h1 d).some
    have hφ : ∀ (v : VV h n j i) (d : VV h n (j + 1) i) (hv : prV v = d), φ (prV v) ⟨v, rfl⟩ = φ d ⟨v, hv⟩ := by
      rintro v _ rfl
      rfl
    refine ⟨fun v => (th i (φ (prV v) ⟨v, rfl⟩) : G h n) • (prV v).1, fun _ => ⟨?_, fun v => ?_⟩⟩
    · intro v v' e
      simp only at e
      have e1 : prV v = prV v' := by
        have := congrArg (vert i) e
        rwa [vert_th, vert_th, vert_of, vert_of] at this
      have e2 : φ (prV v) ⟨v, rfl⟩ = φ (prV v') ⟨v', rfl⟩ := by
        have := congrArg (cor i) e
        rwa [cor_th, cor_th, (prV v).2, (prV v').2, mul_one, mul_one] at this
      rw [hφ v (prV v') e1] at e2
      exact congrArg Subtype.val ((φ (prV v')).injective e2)
    · rw [vert_th, vert_of]
  · exact ⟨fun v => pr v.1, fun hj' => absurd hj' hj⟩
end Nc.Tower
end

-- Nc.Tower.Words
section
namespace Nc.Tower
open Matrix Finset
def last (h : ℕ) [NeZero h] : Fin h := ⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.one_pos⟩
variable {h n : ℕ} [NeZero h] (h2 : 2 ≤ h)
def WL (g : G h n) (N : ℕ) : Prop := ∃ l : List (Fin h), l.length ≤ N ∧ (l.map (gen h2)).prod = g
variable {h2}
theorem WL.mono {g : G h n} {N M : ℕ} (hg : WL h2 g N) (hM : N ≤ M) : WL h2 g M := by
  obtain ⟨l, h1, h3⟩ := hg
  exact ⟨l, h1.trans hM, h3⟩
theorem WL.one : WL h2 (1 : G h n) 0 := ⟨[], le_rfl, rfl⟩
theorem WL.gen (k : Fin h) : WL h2 (gen h2 k : G h n) 1 := ⟨[k], le_rfl, by simp⟩
theorem WL.mul {g g' : G h n} {N M : ℕ} (hg : WL h2 g N) (hg' : WL h2 g' M) : WL h2 (g * g') (N + M) := by
  obtain ⟨l, h1, rfl⟩ := hg
  obtain ⟨l', h3, rfl⟩ := hg'
  exact ⟨l ++ l', by simp; omega, by simp⟩
noncomputable def El (i j : Fin h) (hij : i ≠ j) (y : R (n + 1)) : G h n :=
  ⟨transvection i j y, det_transvection_of_ne _ _ hij y⟩
theorem El_val (i j : Fin h) (hij : i ≠ j) (y : R (n + 1)) : (El i j hij y).1 = transvection i j y := rfl
theorem El_add (i j : Fin h) (hij : i ≠ j) (y y' : R (n + 1)) :
    El i j hij y * El i j hij y' = El i j hij (y + y') :=
  Subtype.ext (transvection_mul_transvection_same _ _ hij y y')
theorem two_nsmul_mat (M : Matrix (Fin h) (Fin h) (R (n + 1))) : M + M = 0 := by
  ext a b
  exact add_self _ _
theorem El_comm (i j k : Fin h) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (y y' : R (n + 1)) :
    El i k hik y * El k j hkj y' * (El i k hik y * El k j hkj y') = El i j hij (y * y') := by
  refine Subtype.ext ?_
  simp only [Matrix.SpecialLinearGroup.coe_mul, El_val, transvection]
  set a := Matrix.single i k y with ha
  set b := Matrix.single k j y' with hb
  have haa : a * a = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hik.symm _
  have hbb : b * b = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hkj.symm _
  have hba : b * a = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _
  have hab : a * b = Matrix.single i j (y * y') := Matrix.single_mul_single_same _ _ _ _ _
  rw [← hab]
  have e1 : (1 + a) * (1 + b) * ((1 + a) * (1 + b)) = 1 + a * b + ((a + b + a * b) + (a + b + a * b)) +
      (a * a + a * a * b + b * a + b * b + b * a * b + a * (b * a) + a * (b * b) + a * (b * a) * b) := by
    noncomm_ring
  rw [e1, two_nsmul_mat, haa, hba, hbb]
  simp
theorem WL.comm {i j k : Fin h} {hik : i ≠ k} {hkj : k ≠ j} (hij : i ≠ j) {y y' : R (n + 1)} {N M : ℕ}
    (h1 : WL h2 (El i k hik y) N) (h3 : WL h2 (El k j hkj y') M) : WL h2 (El i j hij (y * y')) (2 * (N + M)) := by
  rw [← El_comm i j k hik hkj hij]
  exact ((h1.mul h3).mul (h1.mul h3)).mono (by omega)
theorem gen_eq_El (k : Fin h) : (gen h2 k : G h n) = El (k - 1) k (sub_one_ne h2 k) (tt n k) := rfl
theorem WL.upper (d : ℕ) (i j : Fin h) (hij : i ≠ j) (hd : i.1 + (d + 1) = j.1) :
    WL h2 (El i j hij 1 : G h n) (4 ^ d) := by
  induction d generalizing j with
  | zero =>
    have hj : j ≠ 0 := by
      intro e
      rw [e] at hd
      simp at hd
    have h1 : j - 1 = i := by
      refine Fin.ext ?_
      have h3 : (1 : Fin h) ≤ j := by
        rw [Fin.le_def, Fin.val_one', Nat.mod_eq_of_lt (show 1 < h by omega)]
        omega
      rw [Fin.sub_val_of_le h3, Fin.val_one', Nat.mod_eq_of_lt (show 1 < h by omega)]
      omega
    have h3 := WL.gen (n := n) (h2 := h2) j
    rw [gen_eq_El, tt, if_neg hj] at h3
    subst h1
    exact h3
  | succ d ih =>
    let k : Fin h := ⟨j.1 - 1, by omega⟩
    have hk : k.1 = j.1 - 1 := rfl
    have hik : i ≠ k := by
      intro e
      have := congrArg Fin.val e
      omega
    have hkj : k ≠ j := by
      intro e
      have := congrArg Fin.val e
      omega
    have h1 := ih k hik (by omega)
    have h3 : WL h2 (El k j hkj 1 : G h n) 1 := by
      have hj : j ≠ 0 := by
        intro e
        rw [e] at hd
        simp at hd
      have h4 : j - 1 = k := by
        refine Fin.ext ?_
        have h5 : (1 : Fin h) ≤ j := by
          rw [Fin.le_def, Fin.val_one', Nat.mod_eq_of_lt (show 1 < h by omega)]
          omega
        rw [Fin.sub_val_of_le h5, Fin.val_one', Nat.mod_eq_of_lt (show 1 < h by omega)]
      have h6 := WL.gen (n := n) (h2 := h2) j
      rw [gen_eq_El, tt, if_neg hj] at h6
      have h7 : (El (j - 1) j (sub_one_ne h2 j) 1 : G h n) = El k j hkj 1 := by
        refine Subtype.ext ?_
        rw [El_val, El_val, h4]
      rwa [h7] at h6
    have h4 := h1.comm hij h3
    rw [one_mul] at h4
    refine h4.mono ?_
    have : 1 ≤ 4 ^ d := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    omega
theorem WL.upper' (i j : Fin h) (hij : i < j) : WL h2 (El i j hij.ne 1 : G h n) (4 ^ h) := by
  have hlt := Fin.lt_def.1 hij
  refine (WL.upper (j.1 - i.1 - 1) i j hij.ne (by omega)).mono (Nat.pow_le_pow_right (by omega) ?_)
  have := j.2
  omega
theorem zero_sub_one (h2 : 2 ≤ h) : (0 : Fin h) - 1 = last h := by
  refine Fin.ext ?_
  rw [zero_sub, Fin.val_neg', Fin.val_one', Nat.mod_eq_of_lt (show 1 < h by omega), Nat.mod_eq_of_lt (by omega)]
  rfl
theorem lt_last {i : Fin h} (hi : i ≠ last h) : i < last h := by
  rw [Fin.lt_def]
  have h1 := i.2
  have h3 : i.1 ≠ h - 1 := fun e => hi (Fin.ext e)
  simp only [last]
  omega
theorem zero_ne_last (h2 : 2 ≤ h) : last h ≠ 0 := by
  intro e
  have := congrArg Fin.val e
  simp [last] at this
  omega
theorem exists_third (h3 : 3 ≤ h) (i j : Fin h) : ∃ k, i ≠ k ∧ k ≠ j := by
  by_contra hc
  push Not at hc
  have h1 : (univ : Finset (Fin h)) ⊆ {i, j} := by
    intro k _
    by_cases e : i = k
    · simp [e]
    · simp [hc k e]
  have h4 := Finset.card_le_card h1
  rw [Finset.card_univ, Fintype.card_fin] at h4
  have h5 : ({i, j} : Finset (Fin h)).card ≤ 2 := Finset.card_le_two
  omega
theorem WL.el_t (h3 : 3 ≤ h) (i j : Fin h) (hij : i ≠ j) :
    WL h2 (El i j hij (t (n + 1)) : G h n) (4 ^ (h + 3)) := by
  have hp : 1 ≤ 4 ^ h := Nat.one_le_pow _ _ (by omega)
  have e1 : 4 ^ (h + 1) = 4 * 4 ^ h := by ring
  have e2 : 4 ^ (h + 2) = 16 * 4 ^ h := by ring
  have e3 : 4 ^ (h + 3) = 64 * 4 ^ h := by ring
  have hL0 := zero_ne_last (h := h) h2
  have c1 : WL h2 (El (last h) 0 hL0 (t (n + 1)) : G h n) 1 := by
    have h6 := WL.gen (n := n) (h2 := h2) 0
    rw [gen_eq_El, tt, if_pos rfl] at h6
    have h7 : (El (0 - 1) 0 (sub_one_ne h2 0) (t (n + 1)) : G h n) = El (last h) 0 hL0 (t (n + 1)) := by
      refine Subtype.ext ?_
      rw [El_val, El_val, zero_sub_one h2]
    rwa [h7] at h6
  have c2 : ∀ j (hj : last h ≠ j), WL h2 (El (last h) j hj (t (n + 1)) : G h n) (4 ^ (h + 1)) := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0
      exact c1.mono (by omega)
    · have h4 := c1.comm hj (WL.upper' (n := n) (h2 := h2) 0 j (Fin.pos_iff_ne_zero.2 h0))
      rw [mul_one] at h4
      exact h4.mono (by omega)
  have c3 : ∀ i j (hij : i ≠ j), i ≠ last h → j ≠ last h → WL h2 (El i j hij (t (n + 1)) : G h n) (4 ^ (h + 2)) := by
    intro i j hij hi hj
    have h4 := (WL.upper' (n := n) (h2 := h2) i (last h) (lt_last hi)).comm hij (c2 j hj.symm)
    rw [one_mul] at h4
    exact h4.mono (by omega)
  by_cases hi : i = last h
  · subst hi
    exact (c2 j hij).mono (by omega)
  · by_cases hj : j = last h
    · subst hj
      obtain ⟨k, hk1, hk2⟩ := exists_third h3 i (last h)
      have h4 := (c3 i k hk1 hi hk2).comm hij (WL.upper' (n := n) (h2 := h2) k (last h) (lt_last hk2))
      rw [mul_one] at h4
      exact h4.mono (by omega)
    · exact (c3 i j hij hi hj).mono (by omega)
theorem WL.el_pow (h3 : 3 ≤ h) {y : R (n + 1)} {B : ℕ} (hy : ∀ i j (hij : i ≠ j), WL h2 (El i j hij y : G h n) B)
    (m : ℕ) (hm : 1 ≤ m) (i j : Fin h) (hij : i ≠ j) : WL h2 (El i j hij (y ^ m) : G h n) (B * m ^ 3) := by
  induction m using Nat.strong_induction_on generalizing i j with
  | _ m ih =>
    rcases Nat.eq_or_lt_of_le hm with h1 | h1
    · subst h1
      simpa using hy i j hij
    · obtain ⟨k, hk1, hk2⟩ := exists_third h3 i j
      have hab : m / 2 + (m - m / 2) = m := by omega
      have p1 := ih (m / 2) (by omega) (by omega) i k hk1
      have p2 := ih (m - m / 2) (by omega) (by omega) k j hk2
      have p3 := p1.comm hij p2
      rw [← pow_add, hab] at p3
      refine p3.mono ?_
      generalize ha : m / 2 = a at *
      generalize hb : m - a = b at *
      have hab2 : b = a ∨ b = a + 1 := by omega
      rw [← hab]
      have : 2 * (a ^ 3 + b ^ 3) ≤ (a + b) ^ 3 := by
        have ha1 : 1 ≤ a := by omega
        rcases hab2 with rfl | rfl
        · ring_nf; omega
        · nlinarith [Nat.pow_le_pow_left ha1 2, Nat.pow_le_pow_left ha1 3]
      calc 2 * (B * a ^ 3 + B * b ^ 3) = B * (2 * (a ^ 3 + b ^ 3)) := by ring
        _ ≤ B * (a + b) ^ 3 := Nat.mul_le_mul_left _ this
theorem one_add_pow_two_pow (m : ℕ) (y : R m) (e : ℕ) : (1 + y) ^ 2 ^ e = 1 + y ^ 2 ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih, pow_mul]
    have h2 := two_eq_zero m
    linear_combination (y ^ 2 ^ e) * h2
theorem WL.el_one (h3 : 3 ≤ h) (i j : Fin h) (hij : i ≠ j) :
    WL h2 (El i j hij 1 : G h n) (4 ^ (h + 3) * (2 * (n + 1)) ^ 3) := by
  obtain ⟨e, he1, he2⟩ : ∃ e, n + 1 ≤ 2 ^ e ∧ 2 ^ e ≤ 2 * (n + 1) := by
    refine ⟨Nat.clog 2 (n + 1), Nat.le_pow_clog (by omega) _, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have := Nat.pow_pred_clog_lt_self (b := 2) (by omega) (show 1 < n + 1 by omega)
      have hc : 0 < Nat.clog 2 (n + 1) := Nat.clog_pos (by omega) (by omega)
      obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_lt hc
      rw [hc'] at this ⊢
      simp only [zero_add, Nat.pred_succ] at this ⊢
      rw [pow_succ]
      omega
  have h1 : t (n + 1) ^ 2 ^ e = 1 := by
    rw [t, one_add_pow_two_pow, s_pow_ge he1, add_zero]
  have h4 := WL.el_pow (n := n) (h2 := h2) h3 (fun i j hij => WL.el_t h3 i j hij) (2 ^ e)
    (Nat.one_le_pow _ _ (by omega)) i j hij
  rw [h1] at h4
  exact h4.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he2 3))
theorem WL.el_s (h3 : 3 ≤ h) (i j : Fin h) (hij : i ≠ j) :
    WL h2 (El i j hij (s (n + 1)) : G h n) (4 ^ (h + 3) * (9 * (n + 1) ^ 3)) := by
  have h1 := (WL.el_one (n := n) (h2 := h2) h3 i j hij).mul (WL.el_t h3 i j hij)
  rw [El_add, ← s_eq] at h1
  refine h1.mono ?_
  have : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  calc 4 ^ (h + 3) * (2 * (n + 1)) ^ 3 + 4 ^ (h + 3) = 4 ^ (h + 3) * (8 * (n + 1) ^ 3 + 1) := by ring
    _ ≤ 4 ^ (h + 3) * (9 * (n + 1) ^ 3) := Nat.mul_le_mul_left _ (by omega)
end Nc.Tower
end

-- Nc.Tower.Diam
section
namespace Nc.Tower
open Matrix Finset
variable {h n : ℕ} [NeZero h] {h2 : 2 ≤ h}
def PL (h2 : 2 ≤ h) (n : ℕ) (A : Matrix (Fin h) (Fin h) (ZMod 2)) (N : ℕ) : Prop :=
  ∃ hA : A.trace = 0, WL h2 (lay (n := n) A hA) N
theorem lay_zero : lay (h := h) (n := n) 0 (trace_zero _ _) = 1 := by
  refine Subtype.ext ?_
  rw [lay_val, layMat]
  ext a b
  simp
theorem PL.zero (N : ℕ) : PL h2 n 0 N := ⟨trace_zero _ _, by rw [lay_zero]; exact WL.one.mono (Nat.zero_le _)⟩
theorem PL.add {A B : Matrix (Fin h) (Fin h) (ZMod 2)} {N M : ℕ} (hA : PL h2 n A N) (hB : PL h2 n B M) :
    PL h2 n (A + B) (N + M) := by
  obtain ⟨a1, a2⟩ := hA
  obtain ⟨b1, b2⟩ := hB
  exact ⟨by rw [trace_add, a1, b1, add_zero], by rw [← lay_mul A B a1 b1]; exact a2.mul b2⟩
theorem PL.sum {ι : Type*} (S : Finset ι) (M : ι → Matrix (Fin h) (Fin h) (ZMod 2)) (N : ℕ)
    (hM : ∀ p ∈ S, PL h2 n (M p) N) : PL h2 n (∑ p ∈ S, M p) (S.card * N) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using PL.zero (h2 := h2) (n := n) 0
  | insert p S hp ih =>
    rw [Finset.sum_insert hp, Finset.card_insert_of_notMem hp]
    have h1 := (hM p (mem_insert_self _ _)).add (ih fun q hq => hM q (mem_insert_of_mem hq))
    rwa [show (S.card + 1) * N = N + S.card * N by ring]
def bQ (h n : ℕ) : ℕ := 4 ^ (h + 3) * (9 * (n + 2) ^ 3) * (n + 1) ^ 3
theorem WL.el_layer (h3 : 3 ≤ h) (i j : Fin h) (hij : i ≠ j) :
    WL h2 (El i j hij (s (n + 2) ^ (n + 1)) : G h (n + 1)) (bQ h n) :=
  WL.el_pow h3 (fun i j hij => WL.el_s h3 i j hij) (n + 1) (by omega) i j hij
theorem lay_single (i j : Fin h) (hij : i ≠ j) (htr : (Matrix.single i j (1 : ZMod 2)).trace = 0) :
    lay (n := n) (Matrix.single i j 1) htr = El i j hij (s (n + 2) ^ (n + 1)) := by
  refine Subtype.ext ?_
  rw [lay_val, layMat, El_val, transvection]
  congr 1
  ext a b
  rw [Matrix.smul_apply, Matrix.map_apply, Matrix.single_apply, Matrix.single_apply, smul_eq_mul]
  split_ifs
  · rw [map_one, mul_one]
  · rw [map_zero, mul_zero]
theorem trace_single_ne (i j : Fin h) (hij : i ≠ j) : (Matrix.single i j (1 : ZMod 2)).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.single_apply, if_neg]
  rintro ⟨rfl, rfl⟩
  exact hij rfl
theorem PL.single (h3 : 3 ≤ h) (i j : Fin h) (hij : i ≠ j) : PL h2 n (Matrix.single i j 1) (bQ h n) :=
  ⟨trace_single_ne i j hij, by rw [lay_single i j hij]; exact WL.el_layer h3 i j hij⟩
theorem trace_diag (i : Fin h) : (Matrix.single i i (1 : ZMod 2) + Matrix.single 0 0 1).trace = 0 := by
  rw [trace_add, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same]
  rfl
theorem lay_diag (i : Fin h) (hi : i ≠ 0) :
    lay (n := n) (Matrix.single i i 1 + Matrix.single 0 0 1) (trace_diag i) =
      El 0 i hi.symm (s (n + 2) ^ (n + 1)) * El i 0 hi 1 *
        (El 0 i hi.symm (s (n + 2) ^ (n + 1)) * El i 0 hi 1) * El i 0 hi (s (n + 2) ^ (n + 1)) := by
  refine Subtype.ext ?_
  have hs : s (n + 2) ^ (n + 1) * s (n + 2) ^ (n + 1) = 0 := by rw [← sq, s_sq]
  set σ := s (n + 2) ^ (n + 1) with hσ
  simp only [Matrix.SpecialLinearGroup.coe_mul, El_val, transvection]
  have hl : layMat n (Matrix.single i i 1 + Matrix.single 0 0 1) =
      1 + (Matrix.single i i σ + Matrix.single 0 0 σ) := by
    rw [layMat, ← hσ]
    congr 1
    ext a b
    rw [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, Matrix.single_apply,
      Matrix.single_apply, Matrix.single_apply, Matrix.single_apply, smul_eq_mul, map_add, mul_add]
    congr 1
    · split_ifs
      · rw [map_one, mul_one]
      · rw [map_zero, mul_zero]
    · split_ifs
      · rw [map_one, mul_one]
      · rw [map_zero, mul_zero]
  rw [lay_val, hl]
  set a := Matrix.single (0 : Fin h) i σ with ha
  set b := Matrix.single i (0 : Fin h) (1 : R (n + 2)) with hb
  set c := Matrix.single i (0 : Fin h) σ with hc
  have haa : a * a = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hi _
  have hbb : b * b = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hi.symm _
  have hab : a * b = Matrix.single 0 0 σ := by rw [ha, hb, Matrix.single_mul_single_same, mul_one]
  have hba : b * a = Matrix.single i i σ := by rw [ha, hb, Matrix.single_mul_single_same, one_mul]
  have hbab : b * a * b = c := by rw [hba, hb, hc, Matrix.single_mul_single_same, mul_one]
  have haba : a * b * a = 0 := by rw [hab, ha, Matrix.single_mul_single_same, hs, Matrix.single_zero]
  have hac : a * c = 0 := by rw [ha, hc, Matrix.single_mul_single_same, hs, Matrix.single_zero]
  have hbc : b * c = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hi.symm _
  have hcc : c * c = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hi.symm _
  rw [← hab, ← hba]
  have e2 : (1 + a) * (1 + b) * ((1 + a) * (1 + b)) = 1 + (b * a + c + a * b) := by
    have e3 : (1 + a) * (1 + b) * ((1 + a) * (1 + b)) = 1 + ((a + b + a * b) + (a + b + a * b)) + (b * a + b * a * b +
      a * b) + (a * a + a * a * b + b * b + a * b * a + a * b * a * b + a * (b * b)) := by
      noncomm_ring
    rw [e3, two_nsmul_mat, haa, hbb, haba, hbab]
    simp
  have e4 : (1 + (b * a + c + a * b)) * (1 + c) = 1 + (b * a + a * b) + (c + c) +
      (b * (a * c) + c * c + a * (b * c)) := by noncomm_ring
  rw [e2, e4, two_nsmul_mat, hac, hcc, hbc]
  simp
theorem PL.diag (h3 : 3 ≤ h) (i : Fin h) : PL h2 n (Matrix.single i i 1 + Matrix.single 0 0 1) (5 * bQ h n) := by
  by_cases hi : i = 0
  · subst hi
    have : (Matrix.single 0 0 1 + Matrix.single 0 0 1 : Matrix (Fin h) (Fin h) (ZMod 2)) = 0 := by
      rw [← Matrix.single_add]
      exact Matrix.single_zero _ _
    rw [this]
    exact PL.zero _
  · refine ⟨trace_diag i, ?_⟩
    rw [lay_diag i hi]
    have p1 := WL.el_layer (n := n) (h2 := h2) h3 0 i (Ne.symm hi)
    have p2 := WL.el_one (n := n + 1) (h2 := h2) h3 i 0 hi
    have p3 := WL.el_layer (n := n) (h2 := h2) h3 i 0 hi
    refine (((p1.mul p2).mul (p1.mul p2)).mul p3).mono ?_
    have h4 : 4 ^ (h + 3) * (2 * (n + 1 + 1)) ^ 3 ≤ bQ h n := by
      unfold bQ
      have : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      calc 4 ^ (h + 3) * (2 * (n + 1 + 1)) ^ 3 = 4 ^ (h + 3) * (8 * (n + 2) ^ 3) * 1 := by ring
        _ ≤ 4 ^ (h + 3) * (9 * (n + 2) ^ 3) * (n + 1) ^ 3 := by gcongr; omega
    omega
theorem sum_layer (A : Matrix (Fin h) (Fin h) (ZMod 2)) (hA : A.trace = 0) :
    ∑ p : Fin h × Fin h, A p.1 p.2 • (if p.1 = p.2 then Matrix.single p.1 p.1 1 + Matrix.single 0 0 1
      else Matrix.single p.1 p.2 1 : Matrix (Fin h) (Fin h) (ZMod 2)) = A := by
  ext a b
  rw [Matrix.sum_apply]
  have h1 : ∀ p : Fin h × Fin h, (A p.1 p.2 • (if p.1 = p.2 then Matrix.single p.1 p.1 1 + Matrix.single 0 0 1
      else Matrix.single p.1 p.2 1 : Matrix (Fin h) (Fin h) (ZMod 2))) a b =
      (if p = (a, b) then A p.1 p.2 else 0) + (if p.1 = p.2 then (if 0 = a ∧ 0 = b then A p.1 p.2 else 0) else 0) := by
    rintro ⟨i, j⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply, mul_add]
      congr 1
      · split_ifs <;> simp
      · split_ifs <;> simp
    · rw [if_neg hij, if_neg hij, Matrix.single_apply, add_zero]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, Finset.sum_ite_eq' univ (a, b), if_pos (mem_univ _)]
  have h3 : (∑ p : Fin h × Fin h, if p.1 = p.2 then (if 0 = a ∧ 0 = b then A p.1 p.2 else 0) else 0) = 0 := by
    rw [Fintype.sum_prod_type]
    by_cases hab : 0 = a ∧ 0 = b
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [and_self, if_true, Finset.sum_ite_eq, mem_univ]
      exact hA
    · simp [hab]
  rw [h3, add_zero]
theorem PL.all (h3 : 3 ≤ h) (A : Matrix (Fin h) (Fin h) (ZMod 2)) (hA : A.trace = 0) :
    PL h2 n A (h * h * (5 * bQ h n)) := by
  have h4 := PL.sum (h2 := h2) (n := n) (univ : Finset (Fin h × Fin h)) (fun p => A p.1 p.2 •
    (if p.1 = p.2 then Matrix.single p.1 p.1 1 + Matrix.single 0 0 1 else Matrix.single p.1 p.2 1)) (5 * bQ h n) (by
    rintro ⟨i, j⟩ -
    simp only
    have key : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases key (A i j) with h0 | h1
    · rw [h0, zero_smul]
      exact PL.zero _
    · rw [h1, one_smul]
      split_ifs with hij
      · exact PL.diag h3 i
      · obtain ⟨a1, a2⟩ := PL.single (h2 := h2) (n := n) h3 i j hij
        exact ⟨a1, a2.mono (by omega)⟩)
  rw [sum_layer A hA] at h4
  simpa using h4
theorem red_tt (k : Fin h) : red (n + 1) (tt (n + 1) k) = tt n k := by
  rw [tt, tt]
  split_ifs
  · exact red_t _
  · exact map_one _
theorem redG_gen (k : Fin h) : redG (gen h2 k : G h (n + 1)) = gen h2 k := by
  refine Subtype.ext ?_
  ext a b
  rw [redG_apply, gen_val, gen_val, transvection, transvection, Matrix.add_apply, Matrix.add_apply, map_add,
    Matrix.single_apply, Matrix.single_apply]
  congr 1
  · by_cases hab : a = b
    · subst hab; simp
    · rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne hab, map_zero]
  · split_ifs
    · exact red_tt k
    · exact map_zero _
theorem WL.lift (h3 : 3 ≤ h) {N : ℕ} (hN : ∀ g : G h n, WL h2 g N) (g : G h (n + 1)) :
    WL h2 g (N + h * h * (5 * bQ h n)) := by
  obtain ⟨l, h1, h4⟩ := hN (redG g)
  have h5 : redG ((l.map (Nc.Tower.gen h2)).prod : G h (n + 1)) = redG g := by
    rw [map_list_prod, List.map_map, ← h4]
    congr 1
    exact List.map_congr_left fun k _ => redG_gen k
  have h6 : redG (((l.map (Nc.Tower.gen h2)).prod : G h (n + 1))⁻¹ * g) = 1 := by
    rw [map_mul, map_inv, h5, inv_mul_cancel]
  obtain ⟨A, hA, h7⟩ := exists_lay h6
  obtain ⟨hA', h8⟩ := PL.all (h2 := h2) (n := n) h3 A hA
  have h9 : g = (l.map (Nc.Tower.gen h2)).prod * lay A hA := by rw [← h7, mul_inv_cancel_left]
  rw [h9]
  exact (show WL h2 ((l.map (Nc.Tower.gen h2)).prod : G h (n + 1)) N from ⟨l, h1, rfl⟩).mul h8
end Nc.Tower
end

-- Nc.Tower.Base
section
namespace Nc.Tower
open Matrix Finset
variable {h n : ℕ} [NeZero h] {h2 : 2 ≤ h}
def tSL (τ : TransvectionStruct (Fin h) (ZMod 2)) : SL2 h := ⟨τ.toMatrix, τ.det⟩
theorem tSL_prod (l : List (TransvectionStruct (Fin h) (ZMod 2))) :
    ((l.map tSL).prod : SL2 h).1 = (l.map TransvectionStruct.toMatrix).prod := by
  induction l with
  | nil => rfl
  | cons τ l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    rfl
theorem exists_transvections (A : SL2 h) : ∃ l : List (TransvectionStruct (Fin h) (ZMod 2)), A = (l.map tSL).prod := by
  obtain ⟨L, L', D, hD⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A.1
  have h1 : ∏ i, D i = 1 := by
    have h3 := A.2
    rw [hD, det_mul, det_mul, TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod,
      det_diagonal, one_mul, mul_one] at h3
    exact h3
  have h3 : ∀ i, D i = 1 := by
    intro i
    have h4 : D i ≠ 0 := by
      intro h0
      rw [Finset.prod_eq_zero (mem_univ i) h0] at h1
      exact absurd h1 (by decide)
    have key : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
    exact key _ h4
  have h5 : diagonal D = 1 := by
    have : D = fun _ => 1 := funext h3
    rw [this, diagonal_one]
  rw [h5, mul_one] at hD
  refine ⟨L ++ L', Subtype.ext ?_⟩
  rw [tSL_prod, List.map_append, List.prod_append]
  exact hD
theorem th0_tSL (τ : TransvectionStruct (Fin h) (ZMod 2)) : (th0 0 (tSL τ) : G h n) = El τ.i τ.j τ.hij (cst (n + 1) τ.c) := by
  refine Subtype.ext ?_
  ext a b
  have hw : ∀ a : Fin h, (wt 0 a : (R (n + 1))ˣ) = 1 := fun a => if_neg (Fin.not_lt_zero a)
  rw [th0_val, shMat_apply, hw, hw, sub_zero, sub_zero, El_val]
  have e : (tSL τ).1 = transvection τ.i τ.j τ.c := rfl
  rw [e, transvection, transvection, Matrix.add_apply, Matrix.add_apply, map_add, Matrix.single_apply,
    Matrix.single_apply]
  simp only [Units.val_one, inv_one, one_mul, mul_one]
  congr 1
  · by_cases hab : a = b
    · subst hab; simp
    · rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne hab, map_zero]
  · split_ifs
    · rfl
    · exact map_zero _
theorem WL.tSL (h3 : 3 ≤ h) (τ : TransvectionStruct (Fin h) (ZMod 2)) : ∃ N, WL h2 (th0 0 (tSL τ) : G h n) N := by
  rw [th0_tSL]
  have key : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases key τ.c with h0 | h1
  · refine ⟨0, ?_⟩
    have : (El τ.i τ.j τ.hij (cst (n + 1) τ.c) : G h n) = 1 := by
      refine Subtype.ext ?_
      rw [El_val, h0, map_zero, transvection_zero]
      rfl
    rw [this]
    exact WL.one
  · refine ⟨4 ^ (h + 3) * (2 * (n + 1)) ^ 3, ?_⟩
    rw [h1, map_one]
    exact WL.el_one h3 τ.i τ.j τ.hij
theorem WL.const (h3 : 3 ≤ h) (A : SL2 h) : ∃ N, WL h2 (th0 0 A : G h n) N := by
  obtain ⟨l, rfl⟩ := exists_transvections A
  induction l with
  | nil => exact ⟨0, by simpa using WL.one⟩
  | cons τ l ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := WL.tSL (n := n) (h2 := h2) h3 τ
    refine ⟨M + N, ?_⟩
    rw [List.map_cons, List.prod_cons, map_mul]
    exact hM.mul hN
theorem exists_base (h2 : 2 ≤ h) (h3 : 3 ≤ h) : ∃ C, ∀ g : G h 0, WL h2 g C := by
  have h1 : ∀ g : G h 0, ∃ N, WL h2 g N := by
    intro g
    obtain ⟨N, hN⟩ := WL.const (n := 0) (h2 := h2) h3 (evG g)
    refine ⟨N, ?_⟩
    have : g = th0 0 (evG g) := by
      apply evG_bijective_zero.1
      refine Subtype.ext ?_
      ext a b
      rw [evG_th0, sub_zero, sub_zero]
    rw [this]
    exact hN
  choose N hN using h1
  exact ⟨univ.sup N, fun g => (hN g).mono (Finset.le_sup (mem_univ g))⟩
theorem exists_diam (h : ℕ) [NeZero h] (h2 : 2 ≤ h) (h3 : 3 ≤ h) :
    ∃ C, ∀ (n : ℕ) (g : G h n), WL h2 g (C * (n + 1) ^ 7) := by
  obtain ⟨C, hC⟩ := exists_base h2 h3
  let B := h * h * (5 * (4 ^ (h + 3) * 9 * 8))
  refine ⟨C + B, fun n => ?_⟩
  induction n with
  | zero => intro g; exact (hC g).mono (by simp)
  | succ n ih =>
    intro g
    refine (WL.lift h3 ih g).mono ?_
    have h4 : h * h * (5 * bQ h n) ≤ B * (n + 1) ^ 6 := by
      have h5 : (n + 2) ^ 3 ≤ 8 * (n + 1) ^ 3 := by
        calc (n + 2) ^ 3 ≤ (2 * (n + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = 8 * (n + 1) ^ 3 := by ring
      have h6 : bQ h n ≤ 4 ^ (h + 3) * 9 * 8 * (n + 1) ^ 6 := by
        unfold bQ
        calc 4 ^ (h + 3) * (9 * (n + 2) ^ 3) * (n + 1) ^ 3 ≤ 4 ^ (h + 3) * (9 * (8 * (n + 1) ^ 3)) * (n + 1) ^ 3 := by
              gcongr
          _ = _ := by ring
      calc h * h * (5 * bQ h n) ≤ h * h * (5 * (4 ^ (h + 3) * 9 * 8 * (n + 1) ^ 6)) := by gcongr
        _ = B * (n + 1) ^ 6 := by simp only [B]; ring
    have h7 : (n + 1) ^ 7 + (n + 1) ^ 6 ≤ (n + 1 + 1) ^ 7 := by
      have h8 : (n + 1) ^ 6 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      calc (n + 1) ^ 7 + (n + 1) ^ 6 = (n + 1) ^ 6 * (n + 2) := by ring
        _ ≤ (n + 2) ^ 6 * (n + 2) := Nat.mul_le_mul_right _ h8
        _ = (n + 1 + 1) ^ 7 := by ring
    calc (C + B) * (n + 1) ^ 7 + h * h * (5 * bQ h n) ≤ (C + B) * (n + 1) ^ 7 + B * (n + 1) ^ 6 :=
          Nat.add_le_add_left h4 _
      _ ≤ (C + B) * (n + 1) ^ 7 + (C + B) * (n + 1) ^ 6 := by
          refine Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ = (C + B) * ((n + 1) ^ 7 + (n + 1) ^ 6) := by ring
      _ ≤ (C + B) * (n + 1 + 1) ^ 7 := Nat.mul_le_mul_left _ h7
end Nc.Tower
end

-- Nc.Tower.Tower
section
namespace Nc.Tower
open Finset
noncomputable local instance (priority := high) {a b : ℕ} [NeZero a] {ha : 2 ≤ a} {i : ℕ} :
    BEq (EE a b ha i) := instBEqOfDecidableEq
variable (h n : ℕ) [NeZero h]
noncomputable def tower (h2 : 2 ≤ h) : Nc.Tow.Tower h (2 ^ ee h) (2 ^ ee h) (JJ h n) 1 where
  X := XX h n
  Ed := EE h n h2
  V := VV h n
  Fl := U h
  Nr := NN h
  fX := instFintypeXX h n
  dX := instDecXX h n
  fE := instFintypeEE h2
  dE := instDecEE h2
  fV := instFintypeVV
  dV := instDecVV
  fF := inferInstance
  dF := inferInstance
  fN := inferInstance
  dN' := inferInstance
  e0 := fun e => e.1.2
  e1 := fun e => (gen h2 e.1.1 : G h n) • e.1.2
  e_ne := fun e => (gen_smul_ne h2 _ _).symm
  ty := fun e => e.1.1
  card_ed := fun j _ i => card_edges h2 j i
  deg := fun j _ c i => deg_edges h2 j c i
  vx := vert
  co := cor
  vx_co := fun _ i => vert_cor_bijective _ i
  card_fl := card_U h
  cN := fun ν => ν.1.2
  dN := fun ν => x h ν.1.1 * ν.1.2
  n_ne := fun ν e => x_ne_one ν.1.1 (by simpa using e.symm)
  nr := fun _ i => Equiv.ofBijective _ (nearFun_bijective h2 _ i)
  nr_vx0 := fun _ i e => rfl
  nr_vx1 := fun _ i e => by
    change vert i ((gen h2 e.1.1.1 : G h n) • e.1.1.2) = vert i e.1.1.2
    rw [gen_idx h2 i _ e.2, vert_th]
  nr_co := fun _ i e => by
    change s(cor i e.1.1.2, cor i ((gen h2 e.1.1.1 : G h n) • e.1.1.2)) =
      s((npair (idx i e.1.1.1 e.2) (cor i e.1.1.2)).1.2,
        x h (npair (idx i e.1.1.1 e.2) (cor i e.1.1.2)).1.1 * (npair (idx i e.1.1.1 e.2) (cor i e.1.1.2)).1.2)
    rw [gen_idx h2 i _ e.2, cor_th]
    exact npair_sym _ _
  π := pr
  πE := prE h2
  πV := prV
  π_ends := fun _ e => by
    change s(pr e.1.2, (gen h2 e.1.1 : G h n) • pr e.1.2) = s(pr e.1.2, pr ((gen h2 e.1.1 : G h n) • e.1.2))
    rw [Paper.prop_tower_equivariant]
  π_ty := fun _ _ => rfl
  card_X := fun _ hj => card_XX_succ hj
  fibre := fun hj d => fibre_edges h2 hj d
  π_vx := fun _ i c => vert_pr i c
  π_co := fun _ i c => cor_pr i c
  host := fun {j} i => (exists_host (n := n) j i).choose
  host_inj := fun {j} hj i => ((exists_host (n := n) j i).choose_spec hj).1
  host_vx := fun {j} hj i v => ((exists_host (n := n) j i).choose_spec hj).2 v
variable {h n}
noncomputable def path (h2 : 2 ≤ h) {j : ℕ} : List (Fin h) → XX h n j → List (EE h n h2 j)
  | [], _ => []
  | k :: l, c => edge h2 k c :: path h2 l ((gen h2 k : G h n) • c)
theorem length_path (h2 : 2 ≤ h) {j : ℕ} (l : List (Fin h)) (c : XX h n j) : (path h2 l c).length = l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons k l ih => rw [path, List.length_cons, ih, List.length_cons]
theorem step_edge (h2 : 2 ≤ h) {j : ℕ} (k : Fin h) (c : XX h n j) :
    (tower h n h2).step (edge h2 k c) c = (gen h2 k : G h n) • c := by
  have hu : (tower h n h2).step (edge h2 k c) c = if (edge h2 k c).1.2 = c then
      (gen h2 (edge h2 k c).1.1 : G h n) • (edge h2 k c).1.2 else (edge h2 k c).1.2 := rfl
  rw [hu, edge_type]
  rcases edge_end h2 k c with e | e
  · rw [if_pos e, e]
  · rw [if_neg, e]
    rw [e]
    exact gen_smul_ne h2 k c
theorem walk_path (h2 : 2 ≤ h) {j : ℕ} (l : List (Fin h)) (c : XX h n j) :
    (tower h n h2).Walk c (path h2 l c) (((l.reverse.map (gen h2)).prod : G h n) • c : XX h n j) := by
  induction l generalizing c with
  | nil =>
    change c = ((([] : List (Fin h)).reverse.map (gen h2)).prod : G h n) • c
    simp
  | cons k l ih =>
    refine ⟨?_, ?_⟩
    · rcases edge_end h2 k c with e | e
      · exact Or.inl e
      · right
        change (gen h2 (edge h2 k c).1.1 : G h n) • (edge h2 k c).1.2 = c
        rw [edge_type, e, gen_gen]
    · rw [step_edge]
      have h3 := ih ((gen h2 k : G h n) • c)
      rw [← mul_smul] at h3
      simpa using h3
theorem count_path (h2 : 2 ≤ h) {j : ℕ} (l : List (Fin h)) (e : EE h n h2 j) :
    ∑ c : XX h n j, (path h2 l c).count e ≤ 2 * l.length := by
  induction l with
  | nil => simp [path]
  | cons k l ih =>
    have h1 : ∀ c : XX h n j, (path h2 (k :: l) c).count e =
        (path h2 l ((gen h2 k : G h n) • c)).count e + if edge h2 k c = e then 1 else 0 := by
      intro c
      rw [path, List.count_cons]
      simp only [beq_iff_eq]
    rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_add_distrib]
    have h3 : ∑ c : XX h n j, (path h2 l ((gen h2 k : G h n) • c)).count e = ∑ c : XX h n j, (path h2 l c).count e :=
      Equiv.sum_comp (MulAction.toPerm (gen h2 k : G h n)) fun c => (path h2 l c).count e
    have h4 : (∑ c : XX h n j, if edge h2 k c = e then 1 else 0) ≤ 2 := by
      rw [← Finset.card_filter]
      have h5 : (univ.filter fun c : XX h n j => edge h2 k c = e) ⊆ {e.1.2, (gen h2 k : G h n) • e.1.2} := by
        intro c hc
        rw [mem_filter] at hc
        rw [mem_insert, mem_singleton]
        rcases edge_end h2 k c with e1 | e1
        · left
          rw [← hc.2, e1]
        · right
          rw [← hc.2, e1, gen_gen]
      exact (Finset.card_le_card h5).trans Finset.card_le_two
    rw [h3, List.length_cons]
    omega
theorem smul_bijective (c : XX h n 0) : Function.Bijective fun g : G h n => g • c := by
  constructor
  · intro g g' e
    induction c using QuotientGroup.induction_on with
    | H a =>
      have e1 : (QuotientGroup.mk (g * a) : XX h n 0) = QuotientGroup.mk (g' * a) := e
      have e2 := QuotientGroup.eq.1 e1
      rw [Gam_zero, Subgroup.mem_bot] at e2
      have e3 : g * a = g' * a := inv_mul_eq_one.1 e2
      exact mul_right_cancel e3
  · intro d
    exact MulAction.exists_smul_eq (G h n) c d
noncomputable def rte (h2 : 2 ≤ h) (w : G h n → List (Fin h)) (c c' : XX h n 0) : List (EE h n h2 0) :=
  path h2 (w ((Equiv.ofBijective _ (smul_bijective c)).symm c')).reverse c
theorem rte_walk (h2 : 2 ≤ h) (w : G h n → List (Fin h)) (hw : ∀ g, ((w g).map (gen h2)).prod = g) (c c' : XX h n 0) :
    (tower h n h2).Walk c (rte h2 w c c') c' := by
  have h1 := walk_path h2 (w ((Equiv.ofBijective _ (smul_bijective c)).symm c')).reverse c
  rw [List.reverse_reverse, hw] at h1
  have h3 : ((Equiv.ofBijective _ (smul_bijective c)).symm c' : G h n) • c = c' :=
    (Equiv.ofBijective _ (smul_bijective c)).apply_symm_apply c'
  rw [h3] at h1
  exact h1
theorem rte_length (h2 : 2 ≤ h) (w : G h n → List (Fin h)) {m : ℕ} (hw : ∀ g, (w g).length ≤ m) (c c' : XX h n 0) :
    (rte h2 w c c').length ≤ m := by
  rw [rte, length_path, List.length_reverse]
  exact hw _
theorem rte_use (h2 : 2 ≤ h) (w : G h n → List (Fin h)) {m : ℕ} (hw : ∀ g, (w g).length ≤ m) (e : EE h n h2 0) :
    ∑ c, ∑ c', (rte h2 w c c').count e ≤ 2 * (Fintype.card (XX h n 0) * m) := by
  classical
  have h1 : ∀ c : XX h n 0, ∑ c' : XX h n 0, (rte h2 w c c').count e =
      ∑ g : G h n, (path h2 (w g).reverse c).count e := fun c =>
    Equiv.sum_comp (Equiv.ofBijective _ (smul_bijective c)).symm fun g => (path h2 (w g).reverse c).count e
  rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm]
  calc ∑ g : G h n, ∑ c : XX h n 0, (path h2 (w g).reverse c).count e ≤ ∑ _g : G h n, 2 * m := by
        refine Finset.sum_le_sum fun g _ => (count_path h2 _ e).trans ?_
        rw [List.length_reverse]
        exact Nat.mul_le_mul_left _ (hw g)
    _ = 2 * (Fintype.card (XX h n 0) * m) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Fintype.card_congr (Equiv.ofBijective _ (smul_bijective (QuotientGroup.mk 1 : XX h n 0)))]
        ring
theorem exists_routes (h2 : 2 ≤ h) {m : ℕ} (hm : ∀ g : G h n, WL h2 g m) :
    Nonempty (Nc.Tow.Routes (tower h n h2) m (2 * (Fintype.card (XX h n 0) * m))) := by
  choose w hw1 hw2 using hm
  exact ⟨{ rt := rte h2 w
           walk := rte_walk h2 w hw2
           len := rte_length h2 w hw1
           use := rte_use h2 w hw1 }⟩
theorem sum_NN {M : Type*} [AddCommMonoid M] (f : Fin (h - 1) → U h → M) (hf : ∀ l u, f l (x h l * u) = f l u) :
    ∑ l, ∑ u, f l u = ∑ ν : NN h, f ν.1.1 ν.1.2 + ∑ ν : NN h, f ν.1.1 ν.1.2 := by
  classical
  rw [← Fintype.sum_prod_type (fun p : Fin (h - 1) × U h => f p.1 p.2),
    ← Finset.sum_filter_add_sum_filter_not univ (fun p : Fin (h - 1) × U h => FU p.1 p.2)]
  have h1 : ∑ p ∈ univ.filter (fun p : Fin (h - 1) × U h => FU p.1 p.2), f p.1 p.2 = ∑ ν : NN h, f ν.1.1 ν.1.2 := by
    refine Finset.sum_bij' (fun p hp => (⟨p, (mem_filter.1 hp).2⟩ : NN h)) (fun ν _ => ν.1) ?_ ?_ ?_ ?_ ?_
    · intro p _; exact mem_univ _
    · intro ν _; exact mem_filter.2 ⟨mem_univ _, ν.2⟩
    · intro p _; rfl
    · intro ν _; rfl
    · intro p _; rfl
  have h3 : ∑ p ∈ univ.filter (fun p : Fin (h - 1) × U h => ¬ FU p.1 p.2), f p.1 p.2 =
      ∑ p ∈ univ.filter (fun p : Fin (h - 1) × U h => FU p.1 p.2), f p.1 p.2 := by
    refine Finset.sum_bij' (fun p _ => (p.1, x h p.1 * p.2)) (fun p _ => (p.1, x h p.1 * p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_filter] at hp ⊢
      exact ⟨mem_univ _, (FU_iff _ _).2 hp.2⟩
    · intro p hp
      rw [mem_filter] at hp ⊢
      exact ⟨mem_univ _, fun e => (FU_iff _ _).1 e hp.2⟩
    · intro p _
      refine Prod.ext rfl ?_
      change x h p.1 * (x h p.1 * p.2) = p.2
      rw [← mul_assoc, x_mul_self, one_mul]
    · intro p _
      refine Prod.ext rfl ?_
      change x h p.1 * (x h p.1 * p.2) = p.2
      rw [← mul_assoc, x_mul_self, one_mul]
    · intro p _
      exact (hf _ _).symm
  rw [h3, h1]
section Numbers
variable (h n)
theorem card_XJ (h2 : 2 ≤ h) :
    Fintype.card ((tower h n h2).X (JJ h n)) < Nat.card (SL2 h) * 2 ^ ee h := by
  have h1 := card_XX (h := h) (n := n) (j := JJ h n) le_rfl
  rw [card_G] at h1
  have he : 0 < ee h := by
    unfold ee
    have : 2 ≤ h * (h - 1) := by
      calc 2 = 2 * 1 := rfl
        _ ≤ h * (h - 1) := Nat.mul_le_mul h2 (by omega)
    omega
  have h3 : (h ^ 2 - 1) * n < ee h * (JJ h n + 1) := by
    have := Nat.lt_mul_div_succ ((h ^ 2 - 1) * n) he
    unfold JJ
    omega
  have h4 : 2 ^ ((h ^ 2 - 1) * n) < (2 ^ ee h) ^ (JJ h n) * 2 ^ ee h := by
    rw [← pow_succ, ← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) h3
  have hp : 0 < (2 ^ ee h) ^ JJ h n := Nat.pow_pos (Nat.pow_pos (by omega))
  refine Nat.lt_of_mul_lt_mul_right (a := (2 ^ ee h) ^ JJ h n) ?_
  have h5 : Fintype.card ((tower h n h2).X (JJ h n)) * (2 ^ ee h) ^ JJ h n = Nat.card (SL2 h) * 2 ^ ((h ^ 2 - 1) * n) := h1
  rw [h5, mul_assoc, mul_comm (2 ^ ee h)]
  exact Nat.mul_lt_mul_of_pos_left h4 Nat.card_pos
end Numbers
end Nc.Tower
end

-- Nc.Flag.Len
section
open Finset Matrix
namespace Nc.Flag
structure Len (G : Type*) [Group G] where
  val : G → ℝ
  one' : val 1 = 0
  inv' : ∀ g, val g⁻¹ = val g
  mul' : ∀ g h, val (g * h) ≤ val g + val h
namespace Len
variable {G : Type*} [Group G] (l : Len G)
theorem nonneg (g : G) : 0 ≤ l.val g := by
  have h := l.mul' g g⁻¹
  rw [mul_inv_cancel, l.one', l.inv'] at h
  linarith
theorem conj (g h : G) : l.val (g * h * g⁻¹) ≤ 2 * l.val g + l.val h := by
  have h1 := l.mul' (g * h) g⁻¹
  have h2 := l.mul' g h
  rw [l.inv'] at h1
  linarith
end Len
theorem sqrt_sum_le {α : Type*} (s : Finset α) (a b c : α → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (h : ∀ i, c i ≤ a i + b i) :
    √(∑ i ∈ s, c i ^ 2) ≤ √(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, b i ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hcs : ∑ i ∈ s, a i * b i ≤ √(∑ i ∈ s, a i ^ 2) * √(∑ i ∈ s, b i ^ 2) := by
    rw [← Real.sqrt_mul hA]
    apply Real.le_sqrt_of_sq_le
    exact sum_mul_sq_le_sq_mul_sq s a b
  calc ∑ i ∈ s, c i ^ 2 ≤ ∑ i ∈ s, (a i + b i) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (hc i) (h i) 2
    _ = ∑ i ∈ s, a i ^ 2 + 2 * ∑ i ∈ s, a i * b i + ∑ i ∈ s, b i ^ 2 := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
        linarith
abbrev F2 := ZMod 2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev GLM (ι : Type*) [Fintype ι] [DecidableEq ι] := (Matrix ι ι F2)ˣ
noncomputable instance : Fintype (GLM ι) := Fintype.ofFinite _
noncomputable def DM (f : Matrix ι ι F2 → ℝ) (M : Matrix ι ι F2) : ℝ :=
  ∑ p : GLM ι, ∑ q : GLM ι, f ((p : Matrix ι ι F2) * M * (q : Matrix ι ι F2)) ^ 2
theorem DM_mul (f : Matrix ι ι F2 → ℝ) (a b : GLM ι) (M : Matrix ι ι F2) :
    DM f ((a : Matrix ι ι F2) * M * (b : Matrix ι ι F2)) = DM f M := by
  unfold DM
  rw [← Equiv.sum_comp (Equiv.mulRight a)
    (fun p : GLM ι => ∑ q : GLM ι, f ((p : Matrix ι ι F2) * M * (q : Matrix ι ι F2)) ^ 2)]
  refine sum_congr rfl fun p _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft b)
    (fun q : GLM ι => f (((Equiv.mulRight a p : GLM ι) : Matrix ι ι F2) * M *
      (q : Matrix ι ι F2)) ^ 2)]
  refine sum_congr rfl fun q _ => ?_
  simp only [Equiv.coe_mulRight, Equiv.coe_mulLeft, Units.val_mul, Matrix.mul_assoc]
def dg (S : Finset ι) : Matrix ι ι F2 := Matrix.diagonal fun i => if i ∈ S then 1 else 0
theorem dg_empty : dg (∅ : Finset ι) = 0 := by
  simp [dg]
theorem dg_union {S T : Finset ι} (h : Disjoint S T) : dg (S ∪ T) = dg S + dg T := by
  unfold dg
  rw [Matrix.diagonal_add]
  congr 1
  funext i
  by_cases hS : i ∈ S
  · have hT : i ∉ T := Finset.disjoint_left.1 h hS
    simp [hS, hT]
  · simp [hS]
def permU (σ : Equiv.Perm ι) : GLM ι where
  val := (1 : Matrix ι ι F2).submatrix σ id
  inv := (1 : Matrix ι ι F2).submatrix id σ
  val_inv := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff]
  inv_val := by
    rw [Matrix.submatrix_mul_equiv (1 : Matrix ι ι F2) (1 : Matrix ι ι F2) id σ id]
    simp
theorem permU_conj (σ : Equiv.Perm ι) (M : Matrix ι ι F2) :
    (permU σ : Matrix ι ι F2) * M * ((permU σ)⁻¹ : GLM ι) = M.submatrix σ σ := by
  ext i j
  simp [permU, Matrix.mul_apply, Matrix.one_apply]
theorem DM_dg_congr (f : Matrix ι ι F2 → ℝ) {S T : Finset ι} (h : S.card = T.card) :
    DM f (dg S) = DM f (dg T) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm ι, ∀ i, σ i ∈ S ↔ i ∈ T := by
    have e : {i // i ∈ T} ≃ {i // i ∈ S} := Fintype.equivOfCardEq (by simp [h])
    refine ⟨e.extendSubtype, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · by_contra hT
      exact e.extendSubtype_not_mem i hT hi
    · exact e.extendSubtype_mem i hi
  rw [← DM_mul f (permU σ) ((permU σ)⁻¹) (dg S), permU_conj]
  congr 1
  ext i j
  simp only [dg, Matrix.submatrix_apply, Matrix.diagonal_apply, σ.injective.eq_iff, hσ]
theorem DM_dg_le (f : Matrix ι ι F2 → ℝ) (hf : ∀ M, 0 ≤ f M)
    (hadd : ∀ M N, f (M + N) ≤ f M + f N) {S T : Finset ι} (h : Disjoint S T) :
    √(DM f (dg (S ∪ T))) ≤ √(DM f (dg S)) + √(DM f (dg T)) := by
  unfold DM
  simp only [← Fintype.sum_prod_type']
  refine sqrt_sum_le univ _ _ _ (fun _ => hf _) (fun _ => hf _) (fun _ => hf _) fun x => ?_
  rw [dg_union h, Matrix.mul_add, Matrix.add_mul]
  exact hadd _ _
end Nc.Flag
end

-- Nc.Flag.Blow
section
open Finset Matrix
namespace Nc.Flag
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
def inc (e : μ × κ ↪ ι) : Matrix ι (μ × κ) F2 := fun i x => if i = e x then 1 else 0
theorem inc_t_mul (e : μ × κ ↪ ι) : (inc e)ᵀ * inc e = 1 := by
  ext x y
  simp [Matrix.mul_apply, inc, Matrix.one_apply, eq_comm]
theorem inc_mul_diag (e : μ × κ ↪ ι) (T : Finset (μ × κ)) :
    inc e * dg T * (inc e)ᵀ = dg (T.map e) := by
  ext i j
  simp only [Matrix.mul_apply, inc, dg, Matrix.transpose_apply, Matrix.diagonal_apply,
    Finset.mem_map]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  by_cases hi : ∃ x, e x = i
  · obtain ⟨x, rfl⟩ := hi
    by_cases hj : ∃ y, e y = j
    · obtain ⟨y, rfl⟩ := hj
      by_cases hxy : x = y
      · subst hxy
        simp [e.injective.eq_iff]
      · simp [e.injective.eq_iff, hxy]
    · have : ∀ y, j ≠ e y := fun y h => hj ⟨y, h.symm⟩
      have h2 : e x ≠ j := fun h => hj ⟨x, h⟩
      simp [this, h2]
  · have h1 : ∀ y, i ≠ e y := fun y h => hi ⟨y, h.symm⟩
    have h2 : ∀ y, e y ≠ i := fun y h => hi ⟨y, h⟩
    simp only [h1, if_false, sum_const_zero, ite_self]
    split_ifs with h3 h4
    · obtain ⟨a, -, ha⟩ := h4
      exact absurd ha (h2 a)
    · rfl
    · rfl
def blow (e : μ × κ ↪ ι) (N : Matrix μ μ F2) : Matrix ι ι F2 :=
  inc e * (Matrix.kroneckerMap (· * ·) N (1 : Matrix κ κ F2)) * (inc e)ᵀ
theorem blow_add (e : μ × κ ↪ ι) (M N : Matrix μ μ F2) :
    blow e (M + N) = blow e M + blow e N := by
  unfold blow
  rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
theorem blow_mul (e : μ × κ ↪ ι) (M N : Matrix μ μ F2) :
    blow e (M * N) = blow e M * blow e N := by
  unfold blow
  have h : Matrix.kroneckerMap (· * ·) (M * N) (1 : Matrix κ κ F2) =
      Matrix.kroneckerMap (· * ·) M (1 : Matrix κ κ F2) *
        Matrix.kroneckerMap (· * ·) N (1 : Matrix κ κ F2) := by
    have := Matrix.mul_kronecker_mul M N (1 : Matrix κ κ F2) (1 : Matrix κ κ F2)
    rw [Matrix.mul_one] at this
    exact this
  rw [h]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((inc e)ᵀ) (inc e), inc_t_mul, Matrix.one_mul]
theorem blow_dg (e : μ × κ ↪ ι) (T : Finset μ) :
    blow e (dg T) = dg ((T ×ˢ (univ : Finset κ)).map e) := by
  unfold blow
  rw [← inc_mul_diag]
  congr 2
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.kroneckerMap_apply, dg, Matrix.diagonal_apply, Matrix.one_apply,
    Finset.mem_product, Finset.mem_univ, and_true, Prod.mk.injEq]
  by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [h1, h2]
def blowC (e : μ × κ ↪ ι) : Matrix ι ι F2 := 1 - blow e 1
theorem blow_mul_blowC (e : μ × κ ↪ ι) (M : Matrix μ μ F2) : blow e M * blowC e = 0 := by
  rw [blowC, Matrix.mul_sub, ← blow_mul, Matrix.mul_one, Matrix.mul_one, sub_self]
theorem blowC_mul_blow (e : μ × κ ↪ ι) (M : Matrix μ μ F2) : blowC e * blow e M = 0 := by
  rw [blowC, Matrix.sub_mul, ← blow_mul, Matrix.one_mul, Matrix.one_mul, sub_self]
theorem blowC_sq (e : μ × κ ↪ ι) : blowC e * blowC e = blowC e := by
  conv_lhs => rw [blowC, Matrix.sub_mul, ← blowC, blow_mul_blowC, Matrix.one_mul, sub_zero]
theorem blow_unit_aux (e : μ × κ ↪ ι) {M N : Matrix μ μ F2} (h : M * N = 1) :
    (blow e M + blowC e) * (blow e N + blowC e) = 1 := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← blow_mul, h, blow_mul_blowC,
    blowC_mul_blow, blowC_sq, add_zero, zero_add, blowC]
  abel
def blowU (e : μ × κ ↪ ι) (p : GLM μ) : GLM ι where
  val := blow e p + blowC e
  inv := blow e (p⁻¹ : GLM μ) + blowC e
  val_inv := blow_unit_aux e (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  inv_val := blow_unit_aux e (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
theorem blowU_mul (e : μ × κ ↪ ι) (p q : GLM μ) (M : Matrix μ μ F2) :
    (blowU e p : Matrix ι ι F2) * blow e M * (blowU e q : Matrix ι ι F2) =
      blow e ((p : Matrix μ μ F2) * M * (q : Matrix μ μ F2)) := by
  show (blow e p + blowC e) * blow e M * (blow e q + blowC e) = _
  rw [Matrix.add_mul, blowC_mul_blow, add_zero, Matrix.mul_add, ← blow_mul, blow_mul_blowC,
    add_zero, ← blow_mul]
def Contr {G : Type*} [Group G] (l : Len G) (μ : ℕ) (s : ℝ) : Prop :=
  ∀ τ : Matrix (Fin μ) (Fin μ) F2 → G, (∀ M N, τ (M + N) = τ M * τ N) →
    ∀ i, DM (fun M => l.val (τ M)) (dg univ) ≤ s ^ 2 * DM (fun M => l.val (τ M)) (dg {i})
theorem DM_blow (e : μ × κ ↪ ι) (f : Matrix ι ι F2 → ℝ) (M : Matrix μ μ F2) :
    ∑ p : GLM ι, ∑ q : GLM ι,
      DM (fun N => f ((p : Matrix ι ι F2) * blow e N * (q : Matrix ι ι F2))) M =
      (Fintype.card (GLM μ) : ℝ) ^ 2 * DM f (blow e M) := by
  have h : ∀ a b : GLM μ, ∑ p : GLM ι, ∑ q : GLM ι,
      f ((p : Matrix ι ι F2) * blow e ((a : Matrix μ μ F2) * M * (b : Matrix μ μ F2)) *
        (q : Matrix ι ι F2)) ^ 2 = DM f (blow e M) := by
    intro a b
    rw [← blowU_mul, ← DM_mul f (blowU e a) (blowU e b) (blow e M)]
    rfl
  simp only [DM] at h ⊢
  calc _ = ∑ p : GLM ι, ∑ a : GLM μ, ∑ q : GLM ι, ∑ b : GLM μ,
      f ((p : Matrix ι ι F2) * blow e ((a : Matrix μ μ F2) * M * (b : Matrix μ μ F2)) *
        (q : Matrix ι ι F2)) ^ 2 := sum_congr rfl fun p _ => sum_comm
    _ = ∑ a : GLM μ, ∑ p : GLM ι, ∑ q : GLM ι, ∑ b : GLM μ,
      f ((p : Matrix ι ι F2) * blow e ((a : Matrix μ μ F2) * M * (b : Matrix μ μ F2)) *
        (q : Matrix ι ι F2)) ^ 2 := sum_comm
    _ = ∑ a : GLM μ, ∑ p : GLM ι, ∑ b : GLM μ, ∑ q : GLM ι,
      f ((p : Matrix ι ι F2) * blow e ((a : Matrix μ μ F2) * M * (b : Matrix μ μ F2)) *
        (q : Matrix ι ι F2)) ^ 2 :=
        sum_congr rfl fun a _ => sum_congr rfl fun p _ => sum_comm
    _ = ∑ a : GLM μ, ∑ b : GLM μ, ∑ p : GLM ι, ∑ q : GLM ι,
      f ((p : Matrix ι ι F2) * blow e ((a : Matrix μ μ F2) * M * (b : Matrix μ μ F2)) *
        (q : Matrix ι ι F2)) ^ 2 := sum_congr rfl fun a _ => sum_comm
    _ = _ := by
      rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => h a b]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      ring
variable {G : Type*} [Group G]
theorem DM_digit (l : Len G) {m : ℕ} {s : ℝ} (hC : Contr l m s)
    (τ : Matrix ι ι F2 → G) (hτ : ∀ M N, τ (M + N) = τ M * τ N) (e : Fin m × κ ↪ ι) (i : Fin m) :
    DM (fun M => l.val (τ M)) (dg ((univ : Finset (Fin m × κ)).map e)) ≤
      s ^ 2 * DM (fun M => l.val (τ M)) (dg ((({i} : Finset (Fin m)) ×ˢ univ).map e)) := by
  have h0 : (0 : ℝ) < (Fintype.card (GLM (Fin m)) : ℝ) ^ 2 := by
    have : 0 < Fintype.card (GLM (Fin m)) := Fintype.card_pos
    positivity
  refine le_of_mul_le_mul_left ?_ h0
  rw [mul_left_comm, ← univ_product_univ, ← blow_dg, ← blow_dg, ← DM_blow, ← DM_blow, mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun q _ => ?_
  exact hC (fun N => τ ((p : Matrix ι ι F2) * blow e N * (q : Matrix ι ι F2)))
    (fun M N => by rw [blow_add, Matrix.mul_add, Matrix.add_mul, hτ]) i
end Nc.Flag
end

-- Nc.Flag.Rank
section
open Finset Matrix
namespace Nc.Flag
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
noncomputable def grow (m : ℕ) (s : ℝ) (r : ℕ) : ℝ :=
  m * (Nat.log m r + 1) * s ^ Nat.log m r
theorem grow_nonneg (m : ℕ) {s : ℝ} (hs : 1 ≤ s) (r : ℕ) : 0 ≤ grow m s r := by
  unfold grow
  positivity
theorem grow_mono (m : ℕ) {s : ℝ} (hs : 1 ≤ s) {r r' : ℕ} (h : r ≤ r') :
    grow m s r ≤ grow m s r' := by
  unfold grow
  have hl : Nat.log m r ≤ Nat.log m r' := Nat.log_mono_right h
  have hl' : (Nat.log m r : ℝ) ≤ Nat.log m r' := by exact_mod_cast hl
  have hp : s ^ Nat.log m r ≤ s ^ Nat.log m r' := pow_le_pow_right₀ hs hl
  have : 0 ≤ s ^ Nat.log m r := by positivity
  gcongr
structure Good (f : Matrix ι ι F2 → ℝ) (m : ℕ) (s : ℝ) : Prop where
  nonneg : ∀ M, 0 ≤ f M
  zero : f 0 = 0
  add : ∀ M N, f (M + N) ≤ f M + f N
  digit : ∀ (q : ℕ) (e : Fin m × Fin q ↪ ι) (i : Fin m),
    DM f (dg ((univ : Finset (Fin m × Fin q)).map e)) ≤
      s ^ 2 * DM f (dg ((({i} : Finset (Fin m)) ×ˢ univ).map e))
theorem good_of_contr (l : Len G) {m : ℕ} {s : ℝ} (hC : Contr l m s)
    (τ : Matrix ι ι F2 → G) (hτ : ∀ M N, τ (M + N) = τ M * τ N) :
    Good (fun M => l.val (τ M)) m s where
  nonneg _ := l.nonneg _
  zero := by
    have h := hτ 0 0
    rw [add_zero] at h
    have : τ 0 = 1 := by simpa using h
    simp only [this, l.one']
  add M N := by
    simp only [hτ]
    exact l.mul' _ _
  digit _ e i := DM_digit l hC τ hτ e i
variable {f : Matrix ι ι F2 → ℝ} {m : ℕ} {s : ℝ}
theorem Good.dg_zero (h : Good f m s) : DM f (dg (∅ : Finset ι)) = 0 := by
  simp [DM, dg_empty, h.zero]
end Nc.Flag
end

-- Nc.Flag.Uni
section
open Finset Matrix
namespace Nc.Flag
open Nc.Tower (U SL2 lo hi x)
abbrev mat {h : ℕ} (A : U h) : Matrix (Fin h) (Fin h) F2 := A.1.1
theorem mat_inj {h : ℕ} {A B : U h} (hAB : mat A = mat B) : A = B := Subtype.ext (Subtype.ext hAB)
theorem mat_mul {h : ℕ} (A B : U h) : mat (A * B) = mat A * mat B := rfl
theorem mat_one {h : ℕ} : mat (1 : U h) = 1 := rfl
theorem mat_x {h : ℕ} (j : Fin (h - 1)) : mat (x h j) = 1 + Matrix.single (lo j) (hi j) 1 := rfl
theorem mat_lt {h : ℕ} (A : U h) {i j : Fin h} (hij : j < i) : mat A i j = 0 := (A.2 i j).1 hij
theorem mat_diag {h : ℕ} (A : U h) (i : Fin h) : mat A i i = 1 := (A.2 i i).2
def mk {h : ℕ} (M : Matrix (Fin h) (Fin h) F2) (h0 : ∀ i j, j < i → M i j = 0)
    (h1 : ∀ i, M i i = 1) : U h :=
  ⟨⟨M, by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [h1]
    · intro i j hij
      exact h0 i j hij⟩, fun i j => ⟨h0 i j, h1 i⟩⟩
theorem mat_mk {h : ℕ} (M : Matrix (Fin h) (Fin h) F2) (h0 : ∀ i j, j < i → M i j = 0)
    (h1 : ∀ i, M i i = 1) : mat (mk M h0 h1) = M := rfl
section Win
variable {p n h : ℕ} (hp : p + n ≤ h)
def we (i : Fin n) : Fin h := ⟨p + i.1, by omega⟩
theorem we_inj {i j : Fin n} : we hp i = we hp j ↔ i = j := by
  simp only [we, Fin.ext_iff]
  omega
theorem we_lt {i j : Fin n} : we hp i < we hp j ↔ i < j := by
  simp only [we, Fin.lt_def]
  omega
def wi : Matrix (Fin h) (Fin n) F2 := Matrix.of fun i a => if i = we hp a then 1 else 0
theorem wi_t_mul : (wi hp)ᵀ * wi hp = 1 := by
  ext a b
  simp [Matrix.mul_apply, wi, Matrix.one_apply, we_inj, eq_comm]
theorem wi_mul_apply (A : Matrix (Fin n) (Fin n) F2) (i j : Fin h) :
    (wi hp * A * (wi hp)ᵀ) i j =
      ∑ b, ∑ a, if i = we hp a ∧ j = we hp b then A a b else 0 := by
  simp only [Matrix.mul_apply, wi, Matrix.of_apply, Matrix.transpose_apply, sum_mul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  by_cases h1 : i = we hp a <;> by_cases h2 : j = we hp b <;> simp [h1, h2]
theorem wi_mul_we (A : Matrix (Fin n) (Fin n) F2) (a b : Fin n) :
    (wi hp * A * (wi hp)ᵀ) (we hp a) (we hp b) = A a b := by
  rw [wi_mul_apply, sum_eq_single b, sum_eq_single a]
  · simp
  · intro c _ hc
    simp [we_inj, hc.symm]
  · simp
  · intro c _ hc
    simp [we_inj, hc.symm]
  · simp
theorem wi_mul_not (A : Matrix (Fin n) (Fin n) F2) {i : Fin h} (hi : ∀ a, i ≠ we hp a)
    (j : Fin h) : (wi hp * A * (wi hp)ᵀ) i j = 0 := by
  rw [wi_mul_apply]
  simp [hi]
theorem wi_mul_not' (A : Matrix (Fin n) (Fin n) F2) {j : Fin h} (hj : ∀ a, j ≠ we hp a)
    (i : Fin h) : (wi hp * A * (wi hp)ᵀ) i j = 0 := by
  rw [wi_mul_apply]
  simp [hj]
def wm (A : Matrix (Fin n) (Fin n) F2) : Matrix (Fin h) (Fin h) F2 :=
  wi hp * A * (wi hp)ᵀ + (1 - wi hp * (1 : Matrix (Fin n) (Fin n) F2) * (wi hp)ᵀ)
theorem wm_one : wm hp 1 = 1 := by
  simp [wm]
theorem wm_mul (A B : Matrix (Fin n) (Fin n) F2) : wm hp (A * B) = wm hp A * wm hp B := by
  have hmul : ∀ C D : Matrix (Fin n) (Fin n) F2,
      (wi hp * C * (wi hp)ᵀ) * (wi hp * D * (wi hp)ᵀ) = wi hp * (C * D) * (wi hp)ᵀ := by
    intro C D
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((wi hp)ᵀ) (wi hp), wi_t_mul, Matrix.one_mul]
  unfold wm
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, hmul]
  simp only [Matrix.mul_one, Matrix.one_mul]
  abel
def win : U n →* U h where
  toFun A := mk (wm hp (mat A))
    (by
      intro i j hij
      unfold wm
      rw [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_ne hij.ne']
      by_cases h1 : ∃ a, i = we hp a
      · obtain ⟨a, rfl⟩ := h1
        by_cases h2 : ∃ b, j = we hp b
        · obtain ⟨b, rfl⟩ := h2
          have hba : b < a := (we_lt hp).1 hij
          rw [wi_mul_we, wi_mul_we, mat_lt A hba, Matrix.one_apply_ne hba.ne']
          simp
        · push_neg at h2
          rw [wi_mul_not' hp _ h2, wi_mul_not' hp _ h2]
          simp
      · push_neg at h1
        rw [wi_mul_not hp _ h1, wi_mul_not hp _ h1]
        simp)
    (by
      intro i
      unfold wm
      rw [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq]
      by_cases h1 : ∃ a, i = we hp a
      · obtain ⟨a, rfl⟩ := h1
        rw [wi_mul_we, wi_mul_we, mat_diag, Matrix.one_apply_eq]
        simp
      · push_neg at h1
        rw [wi_mul_not hp _ h1, wi_mul_not hp _ h1]
        simp)
  map_one' := mat_inj (by rw [mat_mk, mat_one, wm_one, mat_one])
  map_mul' A B := mat_inj (by rw [mat_mk, mat_mul, wm_mul]; rfl)
theorem mat_win (A : U n) : mat (win hp A) = wm hp (mat A) := rfl
def wt (j : Fin (n - 1)) : Fin (h - 1) := ⟨p + j.1, by omega⟩
theorem win_x (j : Fin (n - 1)) : win hp (x n j) = x h (wt hp j) := by
  apply mat_inj
  rw [mat_win, mat_x, mat_x, wm, Matrix.mul_add, Matrix.add_mul]
  have : wi hp * Matrix.single (lo j) (hi j) (1 : F2) * (wi hp)ᵀ =
      Matrix.single (lo (wt hp j)) (hi (wt hp j)) (1 : F2) := by
    ext a b
    rw [wi_mul_apply, Matrix.single_apply, sum_eq_single (hi j), sum_eq_single (lo j)]
    · have h1 : we hp (lo j) = lo (wt hp j) := rfl
      have h2 : we hp (hi j) = hi (wt hp j) := rfl
      rw [h1, h2, Matrix.single_apply_same]
      simp only [eq_comm]
    · intro c _ hc
      rw [Matrix.single_apply_of_ne]
      · simp
      · exact fun h => hc h.1.symm
    · simp
    · intro c _ hc
      refine sum_eq_zero fun d _ => ?_
      rw [Matrix.single_apply_of_ne]
      · simp
      · exact fun h => hc h.2.symm
    · simp
  rw [this]
  abel
end Win
section Blocks
variable {a b : ℕ}
theorem hl : 0 + a ≤ a + b := by omega
theorem hr : a + b ≤ a + b := le_rfl
theorem wi_lr : (wi (hl (a := a) (b := b)))ᵀ * wi (hr (a := a) (b := b)) = 0 := by
  ext i j
  simp only [Matrix.mul_apply, wi, Matrix.of_apply, Matrix.transpose_apply, Matrix.zero_apply]
  refine sum_eq_zero fun k _ => ?_
  by_cases h1 : k = we (hl (a := a) (b := b)) i
  · have h2 : k ≠ we (hr (a := a) (b := b)) j := by
      rw [h1]
      simp only [we, ne_eq, Fin.ext_iff]
      omega
    simp [h2]
  · simp [h1]
theorem wi_rl : (wi (hr (a := a) (b := b)))ᵀ * wi (hl (a := a) (b := b)) = 0 := by
  rw [← Matrix.transpose_transpose (wi (hl (a := a) (b := b))), ← Matrix.transpose_mul, wi_lr,
    Matrix.transpose_zero]
theorem wi_add : wi (hl (a := a) (b := b)) * (wi (hl (a := a) (b := b)))ᵀ +
    wi (hr (a := a) (b := b)) * (wi (hr (a := a) (b := b)))ᵀ = 1 := by
  ext i j
  have h1 := wi_mul_apply (hl (a := a) (b := b)) 1 i j
  have h2 := wi_mul_apply (hr (a := a) (b := b)) 1 i j
  rw [Matrix.mul_one] at h1 h2
  rw [Matrix.add_apply, h1, h2]
  clear h1 h2
  by_cases hi : i.1 < a
  · obtain ⟨k, rfl⟩ : ∃ k, i = we (hl (a := a) (b := b)) k := ⟨⟨i.1, hi⟩, by simp [we]⟩
    have h3 : ∀ c, we (hl (a := a) (b := b)) k ≠ we (hr (a := a) (b := b)) c := by
      intro c
      simp only [we, ne_eq, Fin.ext_iff]
      omega
    simp only [h3, false_and, if_false, sum_const_zero, add_zero, we_inj, Matrix.one_apply]
    rw [sum_congr rfl fun b _ => sum_eq_single k (by
      intro c _ hc
      simp [hc.symm]) (by simp)]
    simp only [true_and]
    by_cases hj : ∃ l, j = we (hl (a := a) (b := b)) l
    · obtain ⟨l, rfl⟩ := hj
      rw [sum_eq_single l]
      · simp [we_inj]
      · intro c _ hc
        simp [we_inj, hc.symm]
      · simp
    · push_neg at hj
      simp [hj, (hj k).symm]
  · obtain ⟨k, rfl⟩ : ∃ k, i = we (hr (a := a) (b := b)) k :=
      ⟨⟨i.1 - a, by omega⟩, by simp only [we, Fin.ext_iff]; omega⟩
    have h3 : ∀ c, we (hr (a := a) (b := b)) k ≠ we (hl (a := a) (b := b)) c := by
      intro c
      simp only [we, ne_eq, Fin.ext_iff]
      omega
    simp only [h3, false_and, if_false, sum_const_zero, zero_add, we_inj, Matrix.one_apply]
    rw [sum_congr rfl fun b _ => sum_eq_single k (by
      intro c _ hc
      simp [hc.symm]) (by simp)]
    simp only [true_and]
    by_cases hj : ∃ l, j = we (hr (a := a) (b := b)) l
    · obtain ⟨l, rfl⟩ := hj
      rw [sum_eq_single l]
      · simp [we_inj]
      · intro c _ hc
        simp [we_inj, hc.symm]
      · simp
    · push_neg at hj
      simp [hj, (hj k).symm]
end Blocks
end Nc.Flag
end

-- Nc.Flag.Words
section
open Finset Matrix
namespace Nc.Flag
open Nc.Tower (U SL2 lo hi x)
variable {n : ℕ}
noncomputable def Len.S (l : Len (U n)) : ℝ := ∑ j : Fin (n - 1), l.val (x n j)
theorem Len.S_nonneg (l : Len (U n)) : 0 ≤ l.S := sum_nonneg fun _ _ => l.nonneg _
theorem Len.x_le_S (l : Len (U n)) (j : Fin (n - 1)) : l.val (x n j) ≤ l.S :=
  single_le_sum (f := fun j => l.val (x n j)) (fun _ _ => l.nonneg _) (mem_univ j)
theorem x_mul_apply (j : Fin (n - 1)) (A : U n) (i k : Fin n) :
    mat (x n j * A) i k = mat A i k + if i = lo j then mat A (hi j) k else 0 := by
  rw [mat_mul, mat_x, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  by_cases h : i = lo j
  · subst h
    simp
  · rw [if_neg h]
    simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm h]
theorem mul_x_apply (j : Fin (n - 1)) (A : U n) (i k : Fin n) :
    mat (A * x n j) i k = mat A i k + if k = hi j then mat A i (lo j) else 0 := by
  rw [mat_mul, mat_x, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  congr 1
  by_cases h : k = hi j
  · subst h
    simp
  · rw [if_neg h]
    simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm h]
theorem f2_add_self (a : F2) : a + a = 0 := CharTwo.add_self_eq_zero a
theorem lo_ne_hi' (j : Fin (n - 1)) : hi j ≠ lo j := (Nc.Tower.lo_ne_hi j).symm
theorem x_mul_x (j : Fin (n - 1)) : x n j * x n j = 1 := by
  apply mat_inj
  ext i k
  rw [x_mul_apply, mat_x, mat_one]
  by_cases h : i = lo j
  · subst h
    simp only [Matrix.add_apply, if_true, Matrix.single_apply]
    by_cases h2 : hi j = k
    · subst h2
      simp [lo_ne_hi', f2_add_self, (lo_ne_hi' j).symm]
    · simp [h2, (lo_ne_hi' j).symm, Matrix.one_apply]
  · simp [h, Matrix.single_apply, Ne.symm h]
noncomputable def Len.T (l : Len (U n)) (p : ℕ) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin (n - 1) => p ≤ j.1), l.val (x n j)
theorem Len.T_zero (l : Len (U n)) : l.T 0 = l.S := by
  simp [Len.T, Len.S]
theorem Len.T_succ (l : Len (U n)) (j : Fin (n - 1)) : l.T j.1 = l.T (j.1 + 1) + l.val (x n j) := by
  unfold Len.T
  have : univ.filter (fun i : Fin (n - 1) => j.1 ≤ i.1) =
      insert j (univ.filter fun i : Fin (n - 1) => j.1 + 1 ≤ i.1) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [this, sum_insert (by simp), add_comm]
theorem exists_col_aux (l : Len (U n)) (a : Fin n) (k : ℕ) : ∀ p : ℕ, p + k = a.1 →
    ∀ u : Fin n → F2, u a = 1 → (∀ i, a < i → u i = 0) → (∀ i : Fin n, i.1 < p → u i = 0) →
    ∃ c d : U n, (∀ i j : Fin n, (i.1 < p ∨ a ≤ i) → mat c i j = (1 : Matrix _ _ F2) i j) ∧
      (∀ i j : Fin n, (i.1 < p ∨ a ≤ i) → mat d i j = (1 : Matrix _ _ F2) i j) ∧
      (∀ i : Fin n, mat d i a = if p ≤ i.1 ∧ i ≤ a then 1 else 0) ∧
      (∀ i, mat (c * d) i a = u i) ∧ l.val c ≤ l.T p ∧ l.val d ≤ l.T p := by
  induction k with
  | zero =>
    intro p hp u hua hu1 hu2
    have hT : 0 ≤ l.T p := sum_nonneg fun _ _ => l.nonneg _
    refine ⟨1, 1, fun _ _ _ => rfl, fun _ _ _ => rfl, fun i => ?_, fun i => ?_, ?_, ?_⟩
    · rw [mat_one, Matrix.one_apply]
      by_cases h : i = a
      · subst h
        simp; omega
      · rw [if_neg h, if_neg]
        rintro ⟨h1, h2⟩
        exact h (le_antisymm h2 (Fin.le_def.2 (by omega)))
    · rw [mul_one, mat_one, Matrix.one_apply]
      rcases lt_trichotomy i a with h | h | h
      · rw [if_neg h.ne, hu2 i (by rw [Fin.lt_def] at h; omega)]
      · subst h
        rw [if_pos rfl, hua]
      · rw [if_neg h.ne', hu1 i h]
    · rw [l.one']; exact hT
    · rw [l.one']; exact hT
  | succ k ih =>
    intro p hp u hua hu1 hu2
    have hpa : p < a.1 := by omega
    have hpn : p < n - 1 := by have := a.2; omega
    set j : Fin (n - 1) := ⟨p, hpn⟩ with hj
    have hlo : (lo j).1 = p := rfl
    have hhi : (hi j).1 = p + 1 := rfl
    have hloa : lo j ≠ a := by
      intro h
      rw [← h, hlo] at hpa
      omega
    obtain ⟨c, d, hc, hd, hda, hcd, hlc, hld⟩ := ih (p + 1) (by omega)
      (Function.update u (lo j) 0) (by rw [Function.update_of_ne hloa.symm, hua])
      (fun i hi => by
        rw [Function.update_of_ne, hu1 i hi]
        rintro rfl
        rw [Fin.lt_def, hlo] at hi
        omega)
      (fun i hi => by
        by_cases h : i = lo j
        · rw [h, Function.update_self]
        · rw [Function.update_of_ne h]
          apply hu2
          have : i.1 ≠ p := fun h2 => h (Fin.ext h2)
          omega)
    have hT : l.T p = l.T (p + 1) + l.val (x n j) := l.T_succ j
    have hx0 := l.nonneg (x n j)
    have hclo : ∀ i, mat c i (lo j) = (1 : Matrix _ _ F2) i (lo j) := by
      intro i
      by_cases hi : i.1 < p + 1
      · exact hc i _ (Or.inl hi)
      · have h1 : lo j < i := by rw [Fin.lt_def, hlo]; omega
        rw [mat_lt c h1, Matrix.one_apply_ne h1.ne']
    have hrow : ∀ i : Fin n, (i.1 < p ∨ a ≤ i) → i ≠ lo j := by
      rintro i hi rfl
      rw [Fin.le_def, hlo] at hi
      omega
    have hrow' : ∀ i : Fin n, (i.1 < p ∨ a ≤ i) → (i.1 < p + 1 ∨ a ≤ i) := by
      rintro i (h | h)
      · left; omega
      · right; exact h
    have hd' : ∀ i k : Fin n, (i.1 < p ∨ a ≤ i) → mat (x n j * d) i k = (1 : Matrix _ _ F2) i k := by
      intro i k hi
      rw [x_mul_apply, if_neg (hrow i hi), add_zero, hd i k (hrow' i hi)]
    have hda' : ∀ i : Fin n, mat (x n j * d) i a = if p ≤ i.1 ∧ i ≤ a then 1 else 0 := by
      intro i
      rw [x_mul_apply, hda, hda]
      by_cases h : i = lo j
      · subst h
        rw [if_neg (by rw [hlo]; omega), if_pos rfl, if_pos, if_pos, zero_add]
        · exact ⟨hlo.ge, Fin.le_def.2 (by omega)⟩
        · exact ⟨hhi.ge, Fin.le_def.2 (by omega)⟩
      · rw [if_neg h, add_zero]
        have : i.1 ≠ p := fun h2 => h (Fin.ext h2)
        congr 1
        apply propext
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    have hld' : l.val (x n j * d) ≤ l.T p := by
      have := l.mul' (x n j) d
      linarith
    by_cases hu : u (lo j) = 0
    · refine ⟨c * x n j, x n j * d, fun i k hi => ?_, hd', hda', fun i => ?_, ?_, hld'⟩
      · rw [mul_x_apply, hclo, Matrix.one_apply_ne (hrow i hi), ite_self, add_zero,
          hc i k (hrow' i hi)]
      · rw [mul_assoc, ← mul_assoc (x n j), x_mul_x, one_mul, hcd]
        by_cases h : i = lo j
        · rw [h, Function.update_self, hu]
        · rw [Function.update_of_ne h]
      · have := l.mul' c (x n j)
        linarith
    · have hu' : u (lo j) = 1 := by
        have : ∀ a : F2, a ≠ 0 → a = 1 := by decide
        exact this _ hu
      refine ⟨c, x n j * d, fun i k hi => hc i k (hrow' i hi), hd', hda', fun i => ?_, ?_, hld'⟩
      · have e : mat (c * (x n j * d)) i a = mat (c * d) i a + mat c i (lo j) * mat d (hi j) a := by
          rw [mat_mul c (x n j * d), mat_mul c d, Matrix.mul_apply, Matrix.mul_apply]
          simp only [x_mul_apply, mul_add, sum_add_distrib]
          simp
        rw [e, hcd, hclo, hda, if_pos ⟨hhi.ge, Fin.le_def.2 (by omega)⟩, mul_one]
        by_cases h : i = lo j
        · rw [h, Function.update_self, hu', Matrix.one_apply_eq, zero_add]
        · rw [Function.update_of_ne h, Matrix.one_apply_ne h, add_zero]
      · linarith
theorem exists_col (l : Len (U n)) (a : Fin n) (u : Fin n → F2) (hua : u a = 1)
    (hu : ∀ i, a < i → u i = 0) :
    ∃ g : U n, (∀ i j : Fin n, a ≤ i → mat g i j = (1 : Matrix _ _ F2) i j) ∧
      (∀ i, mat g i a = u i) ∧ l.val g ≤ 2 * l.S := by
  obtain ⟨c, d, hc, hd, -, hcd, hlc, hld⟩ := exists_col_aux l a a.1 0 (by omega) u hua hu
    (fun i hi => absurd hi (by omega))
  refine ⟨c * d, fun i j hi => ?_, hcd, ?_⟩
  · rw [mat_mul, Matrix.mul_apply]
    simp only [hc i _ (Or.inr hi)]
    rw [← hd i j (Or.inr hi), ← Matrix.mul_apply, Matrix.one_mul]
  · rw [Len.T_zero] at hlc hld
    have := l.mul' c d
    linarith
def refl (A : U n) : U n :=
  mk (Matrix.of fun i j => mat A (Fin.rev j) (Fin.rev i))
    (fun i j hij => mat_lt A (Fin.rev_lt_rev.2 hij)) (fun i => mat_diag A _)
theorem refl_apply (A : U n) (i j : Fin n) : mat (refl A) i j = mat A (Fin.rev j) (Fin.rev i) := rfl
theorem refl_mul (A B : U n) : refl (A * B) = refl B * refl A := by
  apply mat_inj
  ext i j
  rw [refl_apply, mat_mul, mat_mul, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun k _ => ?_
  rw [refl_apply, refl_apply, mul_comm]
  rfl
theorem refl_one : refl (1 : U n) = 1 := by
  apply mat_inj
  ext i j
  rw [refl_apply, mat_one, Matrix.one_apply, Matrix.one_apply]
  simp [Fin.rev_inj, eq_comm]
theorem refl_inv (A : U n) : refl A⁻¹ = (refl A)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← refl_mul, mul_inv_cancel, refl_one]
theorem refl_x (j : Fin (n - 1)) : refl (x n j) = x n (Fin.rev j) := by
  apply mat_inj
  ext i k
  rw [refl_apply, mat_x, mat_x, Matrix.add_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.one_apply, Matrix.single_apply, Matrix.single_apply]
  have h1 : lo j = Fin.rev k ↔ hi (Fin.rev j) = k := by
    simp only [lo, hi, Fin.ext_iff, Fin.val_rev]
    have := j.2; have := k.2
    omega
  have h2 : hi j = Fin.rev i ↔ lo (Fin.rev j) = i := by
    simp only [lo, hi, Fin.ext_iff, Fin.val_rev]
    have := j.2; have := i.2
    omega
  simp only [Fin.rev_inj, h1, h2, eq_comm (a := k), and_comm]
def Len.refl (l : Len (U n)) : Len (U n) where
  val A := l.val (Nc.Flag.refl A)
  one' := by rw [refl_one, l.one']
  inv' g := by rw [refl_inv, l.inv']
  mul' g h := by
    rw [refl_mul, add_comm]
    exact l.mul' _ _
theorem Len.refl_S (l : Len (U n)) : l.refl.S = l.S := by
  unfold Len.S
  rw [← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun j _ => ?_
  show l.val (Nc.Flag.refl _) = _
  rw [refl_x]
  simp
theorem exists_row (l : Len (U n)) (b : Fin n) (φ : Fin n → F2) (hb : φ b = 1)
    (hφ : ∀ i, i < b → φ i = 0) :
    ∃ g : U n, (∀ i j : Fin n, j ≤ b → mat g i j = (1 : Matrix _ _ F2) i j) ∧
      (∀ j, mat g b j = φ j) ∧ l.val g ≤ 2 * l.S := by
  obtain ⟨g, h1, h2, h3⟩ := exists_col l.refl (Fin.rev b) (fun i => φ (Fin.rev i))
    (by simpa using hb) (fun i hi => hφ _ (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact hi))
  refine ⟨refl g, fun i j hj => ?_, fun j => ?_, ?_⟩
  · rw [refl_apply, h1 _ _ (Fin.rev_le_rev.2 hj), Matrix.one_apply, Matrix.one_apply]
    simp [Fin.rev_inj, eq_comm]
  · rw [refl_apply, h2]
    simp
  · rw [Len.refl_S] at h3
    exact h3
theorem lead_le (l : Len (U n)) (j : Fin (n - 1)) (u φ : Fin n → F2) (hu1 : u (lo j) = 1)
    (hu : ∀ i, lo j < i → u i = 0) (hφ1 : φ (hi j) = 1) (hφ : ∀ i, i < hi j → φ i = 0)
    (A : U n) (hA : mat A = 1 + Matrix.vecMulVec u φ) : l.val A ≤ 9 * l.S := by
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_col l (lo j) u hu1 hu
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_row l (hi j) φ hφ1 hφ
  set Y : U n := k⁻¹ * x n j * k with hY
  have hlt := Nc.Tower.lo_lt_hi j
  have hkY : mat (k * Y) = mat k * (1 + Matrix.vecMulVec (Pi.single (lo j) 1) φ) := by
    have : k * Y = x n j * k := by rw [hY]; group
    rw [this]
    ext i m
    rw [x_mul_apply, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, hk2, Matrix.mul_apply]
    congr 1
    simp only [Matrix.vecMulVec_apply]
    rw [sum_eq_single (lo j)]
    · rw [hk1 _ _ hlt.le, Matrix.one_apply, Pi.single_eq_same, one_mul]
      split_ifs <;> simp
    · intro c _ hc
      rw [Pi.single_eq_of_ne hc]
      simp
    · simp
  have hYm : mat Y = 1 + Matrix.vecMulVec (Pi.single (lo j) 1) φ := by
    have h1 : mat k⁻¹ * mat k = 1 := by rw [← mat_mul, inv_mul_cancel, mat_one]
    rw [mat_mul] at hkY
    calc mat Y = mat k⁻¹ * mat k * mat Y := by rw [h1, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hkY, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hAg : A * g = g * Y := by
    apply mat_inj
    rw [mat_mul, mat_mul, hA, hYm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    congr 1
    ext i m
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.vecMulVec_apply]
    have h1 : ∀ c, u i * φ c * mat g c m = u i * φ c * (1 : Matrix (Fin n) (Fin n) F2) c m := by
      intro c
      by_cases hc : c < hi j
      · rw [hφ c hc]; simp
      · rw [hg1 c m (hlt.le.trans (not_lt.1 hc))]
    rw [sum_congr rfl fun c _ => h1 c, sum_eq_single m, sum_eq_single (lo j)]
    · rw [hg2, Pi.single_eq_same, Matrix.one_apply_eq]
      ring
    · intro c _ hc
      rw [Pi.single_eq_of_ne hc]
      simp
    · simp
    · intro c _ hc
      rw [Matrix.one_apply_ne hc, mul_zero]
    · simp
  have hA2 : A = g * Y * g⁻¹ := by rw [← hAg]; group
  have h1 := l.conj g Y
  rw [← hA2] at h1
  have h2 := l.conj k⁻¹ (x n j)
  rw [inv_inv, ← hY, l.inv'] at h2
  have h3 := l.x_le_S j
  linarith
end Nc.Flag
end

-- Nc.Tape.Rep
section
namespace Nc
open Finset Matrix
variable {F : Type*} [CommRing F] {Ω : Type*}
abbrev Series (F Ω : Type*) := List Ω → F
namespace Series
def mul (f g : Series F Ω) : Series F Ω := fun o =>
  ∑ k ∈ range (o.length + 1), f (o.take k) * g (o.drop k)
def one : Series F Ω := fun o => if o = [] then 1 else 0
def kstar (f : Series F Ω) : Series F Ω
  | [] => 1
  | a :: o => ∑ k ∈ range (o.length + 1), f (a :: o.take k) * kstar f (o.drop k)
  termination_by o => o.length
  decreasing_by simp
theorem kstar_nil (f : Series F Ω) : kstar f [] = 1 := by rw [kstar]
theorem kstar_cons (f : Series F Ω) (a : Ω) (o : List Ω) : kstar f (a :: o) =
    ∑ k ∈ range (o.length + 1), f (a :: o.take k) * kstar f (o.drop k) := by rw [kstar]
end Series
theorem elim_dot {α β : Type*} [Fintype α] [Fintype β] (a c : α → F) (b d : β → F) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by simp [dotProduct]
structure Rep (F Ω Q : Type*) where
  lam : Q → F
  mu : Ω → Matrix Q Q F
  gam : Q → F
namespace Rep
variable {Q Q₁ Q₂ : Type*} [Fintype Q] [Fintype Q₁] [Fintype Q₂]
def tail (r : Rep F Ω Q) : List Ω → Q → F
  | [] => r.gam
  | a :: o => r.mu a *ᵥ tail r o
def series (r : Rep F Ω Q) : Series F Ω := fun o => r.lam ⬝ᵥ r.tail o
def add (r₁ : Rep F Ω Q₁) (r₂ : Rep F Ω Q₂) : Rep F Ω (Q₁ ⊕ Q₂) where
  lam := Sum.elim r₁.lam r₂.lam
  mu a := Matrix.fromBlocks (r₁.mu a) 0 0 (r₂.mu a)
  gam := Sum.elim r₁.gam r₂.gam
theorem add_tail (r₁ : Rep F Ω Q₁) (r₂ : Rep F Ω Q₂) (o : List Ω) :
    (r₁.add r₂).tail o = Sum.elim (r₁.tail o) (r₂.tail o) := by
  induction o with
  | nil => rfl
  | cons a o ih =>
    simp only [tail, ih]
    simp [add, Matrix.fromBlocks_mulVec]
theorem add_series (r₁ : Rep F Ω Q₁) (r₂ : Rep F Ω Q₂) (o : List Ω) :
    (r₁.add r₂).series o = r₁.series o + r₂.series o := by
  rw [series, add_tail]
  simp [series, add]
def mul (r₁ : Rep F Ω Q₁) (r₂ : Rep F Ω Q₂) : Rep F Ω (Q₁ ⊕ Q₂) where
  lam := Sum.elim r₁.lam ((r₁.lam ⬝ᵥ r₁.gam) • r₂.lam)
  mu a := Matrix.fromBlocks (r₁.mu a) (Matrix.vecMulVec (r₁.mu a *ᵥ r₁.gam) r₂.lam) 0 (r₂.mu a)
  gam := Sum.elim 0 r₂.gam
theorem mul_tail (r₁ : Rep F Ω Q₁) (r₂ : Rep F Ω Q₂) (o : List Ω) :
    (r₁.mul r₂).tail o = Sum.elim
      (∑ k ∈ range o.length, (r₂.series (o.drop (k + 1))) • r₁.tail (o.take (k + 1))) (r₂.tail o) := by
  induction o with
  | nil => simp [tail, mul]
  | cons a o ih =>
    rw [tail, ih]
    simp only [mul, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
    congr 1
    rw [List.length_cons, Finset.sum_range_succ']
    congr 1
    · rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [tail, Matrix.mulVec_smul]
    · ext i
      simp [tail, series, Matrix.vecMulVec_mulVec, mul_comm]
theorem mul_series (r₁ : Rep F Ω Q₁) (r₂ : Rep F Ω Q₂) (o : List Ω) :
    (r₁.mul r₂).series o = Series.mul r₁.series r₂.series o := by
  rw [series, mul_tail, Series.mul, Finset.sum_range_succ']
  have e : (r₁.mul r₂).lam = Sum.elim r₁.lam ((r₁.lam ⬝ᵥ r₁.gam) • r₂.lam) := rfl
  rw [e, elim_dot, dotProduct_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [series, mul_comm]
  · simp [series, tail]
def star (r : Rep F Ω Q) : Rep F Ω (Unit ⊕ Q) where
  lam := Sum.elim 1 0
  mu a := Matrix.fromBlocks
    (Matrix.of fun _ _ => r.lam ⬝ᵥ (r.mu a *ᵥ r.gam)) (Matrix.of fun _ q => (r.lam ᵥ* r.mu a) q)
    (Matrix.of fun q _ => (r.mu a *ᵥ r.gam) q) (r.mu a)
  gam := Sum.elim 1 0
theorem star_tail (r : Rep F Ω Q) (o : List Ω) :
    r.star.tail o = Sum.elim (fun _ => Series.kstar r.series o)
      (∑ k ∈ range o.length, (Series.kstar r.series (o.drop (k + 1))) • r.tail (o.take (k + 1))) := by
  induction o with
  | nil => ext q; rcases q with q | q <;> simp [tail, star, Series.kstar_nil]
  | cons a o ih =>
    rw [tail, ih]
    have h2 : ∑ k ∈ range (a :: o).length, (Series.kstar r.series ((a :: o).drop (k + 1))) •
        r.tail ((a :: o).take (k + 1)) = r.mu a *ᵥ (∑ k ∈ range o.length,
          (Series.kstar r.series (o.drop (k + 1))) • r.tail (o.take (k + 1))) +
          (Series.kstar r.series o) • (r.mu a *ᵥ r.gam) := by
      rw [List.length_cons, Finset.sum_range_succ']
      congr 1
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [tail, Matrix.mulVec_smul]
    simp only [star, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1
    · ext _
      rw [Series.kstar_cons, Finset.sum_range_succ']
      simp only [Pi.add_apply]
      rw [add_comm]
      congr 1
      · have : ∀ v : Q → F, ((Matrix.of fun (_ : Unit) q => (r.lam ᵥ* r.mu a) q) *ᵥ v) () =
            r.lam ⬝ᵥ (r.mu a *ᵥ v) := by
          intro v
          rw [Matrix.dotProduct_mulVec]
          simp [Matrix.mulVec, dotProduct]
        rw [this, Matrix.mulVec_sum, dotProduct_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [series, tail, Matrix.mulVec_smul, mul_comm]
      · simp [series, tail, Matrix.mulVec, dotProduct]
    · rw [h2, add_comm]
      congr 1
      ext q
      simp [Matrix.mulVec, dotProduct, mul_comm]
theorem star_series (r : Rep F Ω Q) (o : List Ω) : r.star.series o = Series.kstar r.series o := by
  rw [series, star_tail]
  have e : r.star.lam = Sum.elim (1 : Unit → F) (0 : Q → F) := rfl
  rw [e, elim_dot]
  simp [dotProduct]
end Rep
end Nc
end

-- Nc.Tape.Rat
section
namespace Nc
open Finset Matrix
variable {F : Type*} [CommRing F] {Ω : Type*}
def RatLe (n : ℕ) (f : Series F Ω) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (r : Rep F Ω Q), Fintype.card Q ≤ n ∧ r.series = f
namespace RatLe
theorem mono {n m : ℕ} {f : Series F Ω} (h : RatLe n f) (hm : n ≤ m) : RatLe m f := by
  obtain ⟨Q, _, r, h1, h2⟩ := h
  exact ⟨Q, _, r, h1.trans hm, h2⟩
theorem zero : RatLe 0 (0 : Series F Ω) :=
  ⟨Empty, inferInstance, ⟨0, 0, 0⟩, by simp, by ext o; simp [Rep.series]⟩
theorem add {n m : ℕ} {f g : Series F Ω} (hf : RatLe n f) (hg : RatLe m g) : RatLe (n + m) (f + g) := by
  obtain ⟨Q₁, _, r₁, h1, rfl⟩ := hf
  obtain ⟨Q₂, _, r₂, h2, rfl⟩ := hg
  refine ⟨Q₁ ⊕ Q₂, inferInstance, r₁.add r₂, by simp; omega, ?_⟩
  ext o
  exact Rep.add_series r₁ r₂ o
theorem mul {n m : ℕ} {f g : Series F Ω} (hf : RatLe n f) (hg : RatLe m g) :
    RatLe (n + m) (Series.mul f g) := by
  obtain ⟨Q₁, _, r₁, h1, rfl⟩ := hf
  obtain ⟨Q₂, _, r₂, h2, rfl⟩ := hg
  refine ⟨Q₁ ⊕ Q₂, inferInstance, r₁.mul r₂, by simp; omega, ?_⟩
  ext o
  exact Rep.mul_series r₁ r₂ o
theorem kstar {n : ℕ} {f : Series F Ω} (hf : RatLe n f) : RatLe (n + 1) (Series.kstar f) := by
  obtain ⟨Q₁, _, r₁, h1, rfl⟩ := hf
  refine ⟨Unit ⊕ Q₁, inferInstance, r₁.star, by simp; omega, ?_⟩
  ext o
  exact Rep.star_series r₁ o
theorem smul {n : ℕ} {f : Series F Ω} (c : F) (hf : RatLe n f) : RatLe n (c • f) := by
  obtain ⟨Q, _, r, h1, rfl⟩ := hf
  refine ⟨Q, _, ⟨c • r.lam, r.mu, r.gam⟩, h1, ?_⟩
  ext o
  have : ∀ o, (⟨c • r.lam, r.mu, r.gam⟩ : Rep F Ω Q).tail o = r.tail o := by
    intro o
    induction o with
    | nil => rfl
    | cons a o ih => simp [Rep.tail, ih]
  simp [Rep.series, this]
theorem one : RatLe 1 (Series.one : Series F Ω) := by
  refine ⟨Unit, inferInstance, ⟨1, 0, 1⟩, by simp, ?_⟩
  ext o
  cases o with
  | nil => simp [Rep.series, Rep.tail, Series.one, dotProduct]
  | cons a o => simp [Rep.series, Rep.tail, Series.one]
theorem sum {ι : Type*} (s : Finset ι) (n : ι → ℕ) (f : ι → Series F Ω) (h : ∀ i ∈ s, RatLe (n i) (f i)) :
    RatLe (∑ i ∈ s, n i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end RatLe
def Series.letter [DecidableEq Ω] (a : Ω) : Series F Ω := fun o => if o = [a] then 1 else 0
theorem RatLe.letter [DecidableEq Ω] (a : Ω) : RatLe 2 (Series.letter a : Series F Ω) := by
  refine ⟨Bool, inferInstance, ⟨fun q => if q then 0 else 1,
    fun b => Matrix.of fun q q' => if b = a ∧ q = false ∧ q' = true then 1 else 0,
    fun q => if q then 1 else 0⟩, by simp, ?_⟩
  ext o
  match o with
  | [] => simp [Rep.series, Rep.tail, Series.letter, dotProduct]
  | [b] =>
    by_cases h : b = a <;> simp [Rep.series, Rep.tail, Series.letter, dotProduct, Matrix.mulVec, h]
  | b :: c :: o =>
    simp [Rep.series, Rep.tail, Series.letter, dotProduct, Matrix.mulVec]
theorem RatLe.normal {n : ℕ} {f : Series F Ω} (hf : RatLe n f) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (mu : Ω → Matrix Q Q F) (i e : Q),
      Fintype.card Q ≤ n + 2 ∧ ∀ o : List Ω, o ≠ [] → (o.map mu).prod i e = f o := by
  classical
  obtain ⟨Q, _, r, h1, rfl⟩ := hf
  let mu : Ω → Matrix (Option (Option Q)) (Option (Option Q)) F := fun a => Matrix.of fun q q' =>
    match q, q' with
    | none, none => 0
    | none, some none => r.lam ⬝ᵥ (r.mu a *ᵥ r.gam)
    | none, some (some q') => (r.lam ᵥ* r.mu a) q'
    | some none, _ => 0
    | some (some _), none => 0
    | some (some q), some none => (r.mu a *ᵥ r.gam) q
    | some (some q), some (some q') => r.mu a q q'
  refine ⟨Option (Option Q), inferInstance, inferInstance, mu, none, some none, by simp; omega, ?_⟩
  have key : ∀ o : List Ω, ∀ q, o ≠ [] → (o.map mu).prod (some (some q)) (some none) = r.tail o q := by
    intro o
    induction o with
    | nil => simp
    | cons a o ih =>
      intro q _
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fintype.sum_option, Fintype.sum_option]
      by_cases ho : o = []
      · subst ho
        simp [mu, Rep.tail, Matrix.one_apply]
      · have h0 : (o.map mu).prod (some none) (some none) = 0 := by
          obtain ⟨b, o', rfl⟩ := List.exists_cons_of_ne_nil ho
          rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
          simp [mu]
        simp only [mu, Matrix.of_apply, zero_mul, zero_add] at *
        rw [h0, mul_zero, zero_add, Rep.tail, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun q' _ => by rw [ih q' ho]
  intro o ho
  obtain ⟨a, o, rfl⟩ := List.exists_cons_of_ne_nil ho
  rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fintype.sum_option, Fintype.sum_option]
  by_cases ho : o = []
  · subst ho
    simp [mu, Rep.series, Rep.tail, Matrix.one_apply]
  · have h0 : (o.map mu).prod (some none) (some none) = 0 := by
      obtain ⟨b, o', rfl⟩ := List.exists_cons_of_ne_nil ho
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
      simp [mu]
    rw [Finset.sum_congr rfl fun q' _ => by rw [key o q' ho]]
    simp only [mu, Matrix.of_apply, zero_mul, zero_add] at *
    rw [h0, mul_zero, zero_add, Rep.series, Rep.tail, Matrix.dotProduct_mulVec]
    rfl
end Nc
end

-- Nc.Tape.Hat
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {Z Γ : Type*} [Fintype Z] [DecidableEq Z] [Fintype Γ] [DecidableEq Γ]
def proj (o : List (Z × Γ)) : Z → List Γ := fun z => (o.filter fun a => a.1 = z).map Prod.snd
@[simp] theorem proj_nil : proj ([] : List (Z × Γ)) = fun _ => [] := rfl
theorem proj_append (o₁ o₂ : List (Z × Γ)) (z : Z) : proj (o₁ ++ o₂) z = proj o₁ z ++ proj o₂ z := by
  simp [proj]
theorem proj_cons (a : Z × Γ) (o : List (Z × Γ)) (z : Z) :
    proj (a :: o) z = if a.1 = z then a.2 :: proj o z else proj o z := by
  by_cases h : a.1 = z <;> simp [proj, h]
theorem sum_length_proj (o : List (Z × Γ)) : ∑ z, (proj o z).length = o.length := by
  induction o with
  | nil => simp
  | cons a o ih =>
    have : ∀ z, (proj (a :: o) z).length = (proj o z).length + if a.1 = z then 1 else 0 := by
      intro z
      rw [proj_cons]
      by_cases h : a.1 = z <;> simp [h]
    simp only [this, Finset.sum_add_distrib, ih]
    simp
noncomputable def fib (v : Z → List Γ) : Finset (List (Z × Γ)) :=
  (show {o : List (Z × Γ) | proj o = v}.Finite from
    (List.finite_length_eq (Z × Γ) (∑ z, (v z).length)).subset (by
      rintro o rfl
      exact (sum_length_proj o).symm)).toFinset
theorem mem_fib {v : Z → List Γ} {o : List (Z × Γ)} : o ∈ fib v ↔ proj o = v := by
  simp [fib]
noncomputable def hat (f : Series F (Z × Γ)) (v : Z → List Γ) : F := ∑ o ∈ fib v, f o
def anti (v : Z → List Γ) : Finset ((Z → List Γ) × (Z → List Γ)) :=
  (Fintype.piFinset fun z => range ((v z).length + 1)).image fun k =>
    (fun z => (v z).take (k z), fun z => (v z).drop (k z))
theorem mem_anti {v : Z → List Γ} {p : (Z → List Γ) × (Z → List Γ)} :
    p ∈ anti v ↔ ∀ z, p.1 z ++ p.2 z = v z := by
  simp only [anti, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨k, -, rfl⟩ z
    simp
  · intro h
    refine ⟨fun z => (p.1 z).length, fun z => ?_, ?_⟩
    · rw [← h z]; simp
    · ext1
      · funext z; simp only; rw [← h z]; simp
      · funext z; simp only; rw [← h z]; simp
theorem hat_add (f g : Series F (Z × Γ)) (v : Z → List Γ) : hat (f + g) v = hat f v + hat g v := by
  simp [hat, Finset.sum_add_distrib]
theorem hat_smul (c : F) (f : Series F (Z × Γ)) (v : Z → List Γ) : hat (c • f) v = c * hat f v := by
  simp [hat, Finset.mul_sum]
theorem hat_sum {ι : Type*} (s : Finset ι) (f : ι → Series F (Z × Γ)) (v : Z → List Γ) :
    hat (∑ i ∈ s, f i) v = ∑ i ∈ s, hat (f i) v := by
  simp only [hat, Finset.sum_apply]
  rw [Finset.sum_comm]
theorem hat_one (v : Z → List Γ) :
    hat (Series.one : Series F (Z × Γ)) v = if v = fun _ => [] then 1 else 0 := by
  simp only [hat, Series.one, Finset.sum_ite_eq', mem_fib, proj_nil]
  by_cases h : v = fun _ => []
  · simp [h]
  · simp [h, Ne.symm h]
theorem hat_mul (f g : Series F (Z × Γ)) (v : Z → List Γ) :
    hat (Series.mul f g) v = ∑ p ∈ anti v, hat f p.1 * hat g p.2 := by
  simp only [hat, Series.mul, Finset.sum_mul_sum, Finset.sum_sigma']
  refine Finset.sum_bij'
    (i := fun x _ => ⟨⟨proj (x.1.take x.2), proj (x.1.drop x.2)⟩, x.1.take x.2, x.1.drop x.2⟩)
    (j := fun y _ => ⟨y.2.1 ++ y.2.2, y.2.1.length⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨o, k⟩ h
    simp only [Finset.mem_sigma, mem_fib, Finset.mem_range] at h
    simp only [Finset.mem_sigma, mem_anti, mem_fib, and_true]
    intro z
    rw [← proj_append, List.take_append_drop, h.1]
  · rintro ⟨⟨v₁, v₂⟩, a, b⟩ h
    simp only [Finset.mem_sigma, mem_anti, mem_fib] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Finset.mem_sigma, mem_fib, Finset.mem_range, List.length_append]
    refine ⟨?_, by omega⟩
    funext z
    rw [proj_append, h2, h3]
    exact h1 z
  · rintro ⟨o, k⟩ h
    simp only [Finset.mem_sigma, mem_fib, Finset.mem_range] at h
    simp only [List.take_append_drop, List.length_take, Sigma.mk.injEq, heq_eq_eq, true_and]
    omega
  · rintro ⟨⟨v₁, v₂⟩, a, b⟩ h
    simp only [Finset.mem_sigma, mem_anti, mem_fib] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp [h2, h3]
  · rintro ⟨o, k⟩ h
    rfl
def Series.ne (f : Series F (Z × Γ)) : Series F (Z × Γ) := fun o => if o = [] then 0 else f o
theorem kstar_eq (f : Series F (Z × Γ)) :
    Series.kstar f = Series.one + Series.mul (Series.ne f) (Series.kstar f) := by
  funext o
  cases o with
  | nil => simp [Series.kstar_nil, Series.one, Series.mul, Series.ne]
  | cons a o =>
    rw [Series.kstar_cons, Pi.add_apply, Series.mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp [Series.one, Series.ne]
theorem hat_ne (f : Series F (Z × Γ)) (v : Z → List Γ) :
    hat (Series.ne f) v = if v = fun _ => [] then 0 else hat f v := by
  by_cases h : v = fun _ => []
  · rw [if_pos h, hat]
    refine Finset.sum_eq_zero fun o ho => ?_
    rw [mem_fib, h] at ho
    have : o = [] := by
      have := sum_length_proj o
      rw [ho] at this
      simpa using this.symm
    simp [Series.ne, this]
  · rw [if_neg h, hat, hat]
    refine Finset.sum_congr rfl fun o ho => ?_
    rw [mem_fib] at ho
    have : o ≠ [] := by rintro rfl; exact h (by rw [← ho]; rfl)
    simp [Series.ne, this]
theorem hat_kstar (f : Series F (Z × Γ)) (v : Z → List Γ) :
    hat (Series.kstar f) v = (if v = fun _ => [] then 1 else 0) +
      ∑ p ∈ (anti v).filter (fun p => p.1 ≠ fun _ => []), hat f p.1 * hat (Series.kstar f) p.2 := by
  conv_lhs => rw [kstar_eq]
  rw [hat_add, hat_one, hat_mul, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hat_ne]
  by_cases h : p.1 = fun _ => [] <;> simp [h]
end Nc
end

-- Nc.Tape.Loop
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {Z Γ : Type*} [Fintype Z] [DecidableEq Z] [Fintype Γ] [DecidableEq Γ]
def Series.word {Ω : Type*} [DecidableEq Ω] (w : List Ω) : Series F Ω := fun o => if o = w then 1 else 0
theorem RatLe.word {Ω : Type*} [DecidableEq Ω] (w : List Ω) :
    RatLe (2 * w.length + 1) (Series.word w : Series F Ω) := by
  induction w with
  | nil => exact RatLe.one
  | cons a w ih =>
    have h := (RatLe.letter (F := F) a).mul ih
    have e : Series.mul (Series.letter a) (Series.word w) = (Series.word (a :: w) : Series F Ω) := by
      funext o
      cases o with
      | nil => simp [Series.mul, Series.letter, Series.word]
      | cons b o =>
        rw [Series.mul, List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
        have : ∀ k, Series.letter (F := F) a ((b :: o).take (k + 1 + 1)) *
            Series.word w ((b :: o).drop (k + 1 + 1)) = if k + 1 ≤ o.length then 0 else
            Series.letter (F := F) a ((b :: o).take (k + 1 + 1)) *
            Series.word w ((b :: o).drop (k + 1 + 1)) := by
          intro k
          split_ifs with hk
          · obtain ⟨c, o, rfl⟩ : ∃ c o', o = c :: o' := by
              cases o with
              | nil => simp at hk
              | cons c o => exact ⟨c, o, rfl⟩
            simp [Series.letter]
          · rfl
        rw [Finset.sum_congr rfl fun k _ => this k]
        rw [Finset.sum_congr rfl (g := fun _ => (0 : F)) (fun k hk => by
          rw [if_pos (by have := Finset.mem_range.1 hk; omega)])]
        simp only [Finset.sum_const_zero, zero_add]
        by_cases hb : b = a
        · subst hb
          by_cases ho : o = w <;> simp [Series.letter, Series.word, ho]
        · simp [Series.letter, Series.word, hb]
    rw [e] at h
    exact h.mono (by simp; omega)
theorem hat_word (w : List (Z × Γ)) (v : Z → List Γ) :
    hat (Series.word w : Series F (Z × Γ)) v = if v = proj w then 1 else 0 := by
  simp only [hat, Series.word, Finset.sum_ite_eq', mem_fib]
  by_cases h : v = proj w
  · simp [h]
  · simp [h, Ne.symm h]
section Loop
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
def Series.body (wd : κ → List (Z × Γ)) (c : κ → F) : Series F (Z × Γ) :=
  ∑ k, c k • Series.word (wd k)
theorem RatLe.body (wd : κ → List (Z × Γ)) (c : κ → F) :
    RatLe (∑ k, (2 * (wd k).length + 1)) (Series.body wd c) :=
  RatLe.sum _ _ _ fun k _ => (RatLe.word (wd k)).smul (c k)
theorem hat_body (wd : κ → List (Z × Γ)) (c : κ → F) (v : Z → List Γ) :
    hat (Series.body wd c) v = ∑ k, if v = proj (wd k) then c k else 0 := by
  rw [Series.body, hat_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hat_smul, hat_word]
  simp
end Loop
section Phases
end Phases
end Nc
end

-- Nc.Tape.Task
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
inductive Ch (S J : Type*) where
  | tp (s : S) (b : Bool)
  | inp (j : J)
  deriving DecidableEq, Fintype
def tup (W : S → List Γ) (u : J → List Γ) : Ch S J → List Γ
  | .tp s _ => W s
  | .inp j => u j
noncomputable def contents (S Γ : Type*) [Fintype S] [DecidableEq S] [Fintype Γ] (t : ℕ) :
    Finset (S → List Γ) :=
  open Classical in
  (Fintype.piFinset fun _ => (List.finite_length_le Γ t).toFinset).filter fun W => ∑ s, (W s).length ≤ t
theorem mem_contents {t : ℕ} {W : S → List Γ} : W ∈ contents S Γ t ↔ ∑ s, (W s).length ≤ t := by
  classical
  simp only [contents, Finset.mem_filter, Fintype.mem_piFinset, Set.Finite.mem_toFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun s => ?_, h⟩
    exact (Finset.single_le_sum (f := fun s => (W s).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)).trans h
noncomputable def val (t : ℕ) (P : Series F (Ch S J × Γ)) (u : J → List Γ) : F :=
  ∑ W ∈ contents S Γ t, hat P (tup W u)
def Bdd (t : ℕ) (P : Series F (Ch S J × Γ)) (u : J → List Γ) : Prop :=
  ∀ W, hat P (tup W u) ≠ 0 → ∑ s, (W s).length ≤ t
theorem val_eq_of_bdd {t t' : ℕ} {P : Series F (Ch S J × Γ)} {u : J → List Γ} (h : Bdd t P u)
    (ht : t ≤ t') : val t' P u = val t P u := by
  classical
  symm
  apply Finset.sum_subset
  · intro W hW
    rw [mem_contents] at hW ⊢
    exact hW.trans ht
  · intro W _ hW
    by_contra hne
    exact hW (mem_contents.2 (h W hne))
end Nc
end

-- Nc.Tape.Run
section
namespace Nc
variable {F : Type*} [CommRing F] {Γ S J Q : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype J] [DecidableEq J] [Fintype Q] [DecidableEq Q]
abbrev Letter (S J Γ : Type*) := Option (Ch S J × Γ)
def emit (o : List (Letter S J Γ)) : Ch S J → List Γ := proj o.reduceOption
def Matched (o : List (Letter S J Γ)) (u : J → List Γ) : Prop :=
  (∀ s, emit o (.tp s false) = emit o (.tp s true)) ∧ ∀ j, emit o (.inp j) = u j
instance (o : List (Letter S J Γ)) (u : J → List Γ) : Decidable (Matched o u) := by
  unfold Matched; infer_instance
def runVal (mu : Letter S J Γ → Matrix Q Q F) (i e : Q) (t : ℕ) (u : J → List Γ) : F :=
  ∑ o : Fin t → Letter S J Γ, if Matched (List.ofFn o) u then ((List.ofFn o).map mu).prod i e else 0
end Nc
end

-- Nc.Tape.Refine
section
namespace Nc
variable {Γ : Type*} {K : ℕ}
def cat (A : Fin K → List Γ) : List Γ := (List.ofFn A).flatten
theorem cat_succ (A : Fin (K + 1) → List Γ) : cat A = A 0 ++ cat fun i => A i.succ := by
  simp [cat, List.ofFn_succ]
theorem cat_eq_nil {A : Fin K → List Γ} : cat A = [] ↔ ∀ i, A i = [] := by
  induction K with
  | zero => simp [cat]
  | succ K ih =>
    rw [cat_succ, List.append_eq_nil_iff, ih, Fin.forall_fin_succ]
theorem cat_eq_cons {A : Fin K → List Γ} {a : Γ} {W : List Γ} (h : cat A = a :: W) :
    ∃ i l, (∀ j < i, A j = []) ∧ A i = a :: l ∧ cat (Function.update A i l) = W := by
  induction K with
  | zero => simp [cat] at h
  | succ K ih =>
    rw [cat_succ] at h
    rcases hA : A 0 with _ | ⟨b, l⟩
    · rw [hA, List.nil_append] at h
      obtain ⟨i, l, h1, h2, h3⟩ := ih h
      refine ⟨i.succ, l, ?_, h2, ?_⟩
      · intro j hj
        refine Fin.cases (fun _ => hA) (fun j hj => h1 j (by simpa using hj)) j hj
      · rw [cat_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm, hA, List.nil_append, ← h3]
        congr 1
        funext j
        by_cases e : j = i
        · subst e; simp
        · rw [Function.update_of_ne e, Function.update_of_ne (fun h => e (Fin.succ_injective _ h))]
    · rw [hA, List.cons_append, List.cons.injEq] at h
      refine ⟨0, l, fun j hj => absurd hj (Fin.not_lt_zero j), by rw [hA, h.1], ?_⟩
      rw [cat_succ, Function.update_self, ← h.2]
      congr 2
theorem cat_of_cons {A : Fin K → List Γ} {a : Γ} {i : Fin K} {l : List Γ} (h1 : ∀ j < i, A j = [])
    (h2 : A i = a :: l) : cat A = a :: cat (Function.update A i l) := by
  induction K with
  | zero => exact i.elim0
  | succ K ih =>
    rw [cat_succ, cat_succ]
    by_cases e : i = 0
    · subst e
      rw [h2, Function.update_self, List.cons_append]
      congr 3
    · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 e
      rw [Function.update_of_ne (Ne.symm e), h1 0 (Fin.succ_pos i'), List.nil_append, List.nil_append]
      rw [ih (A := fun j => A j.succ) (i := i') (fun j hj => h1 _ (by simpa using hj)) h2]
      congr 2
      funext j
      by_cases e' : j = i'
      · subst e'; simp
      · rw [Function.update_of_ne e', Function.update_of_ne (fun h => e' (Fin.succ_injective _ h))]
def Stair (X : Fin K → Fin K → List Γ) : Prop :=
  ∀ a a' b b', X a b ≠ [] → X a' b' ≠ [] → a < a' → b ≤ b'
structure IsRef (A B : Fin K → List Γ) (X : Fin K → Fin K → List Γ) : Prop where
  stair : Stair X
  row : ∀ a, cat (X a) = A a
  col : ∀ b, cat (fun a => X a b) = B b
def upd (X : Fin K → Fin K → List Γ) (a b : Fin K) (l : List Γ) : Fin K → Fin K → List Γ :=
  fun a' b' => if a' = a ∧ b' = b then l else X a' b'
theorem upd_row (X : Fin K → Fin K → List Γ) (a b : Fin K) (l : List Γ) :
    upd X a b l a = Function.update (X a) b l := by
  funext b'
  by_cases e : b' = b
  · subst e; simp [upd]
  · simp [upd, e]
theorem upd_row_ne (X : Fin K → Fin K → List Γ) (a b : Fin K) (l : List Γ) {a' : Fin K} (h : a' ≠ a) :
    upd X a b l a' = X a' := by
  funext b'; simp [upd, h]
theorem upd_col (X : Fin K → Fin K → List Γ) (a b : Fin K) (l : List Γ) :
    (fun a' => upd X a b l a' b) = Function.update (fun a' => X a' b) a l := by
  funext a'
  by_cases e : a' = a
  · subst e; simp [upd]
  · simp [upd, e]
theorem upd_col_ne (X : Fin K → Fin K → List Γ) (a b : Fin K) (l : List Γ) {b' : Fin K} (h : b' ≠ b) :
    (fun a' => upd X a b l a' b') = fun a' => X a' b' := by
  funext a'; simp [upd, h]
theorem IsRef.first {A B : Fin K → List Γ} {X : Fin K → Fin K → List Γ} (h : IsRef A B X) {a : Fin K}
    {c : Γ} {l : List Γ} (h1 : ∀ j < a, A j = []) (h2 : A a = c :: l) :
    ∃ b x m, X a b = c :: x ∧ (∀ j < b, B j = []) ∧ B b = c :: m ∧
      IsRef (Function.update A a l) (Function.update B b m) (upd X a b x) := by
  obtain ⟨b, x, hx1, hx2, hx3⟩ := cat_eq_cons ((h.row a).trans h2)
  have hrow : ∀ j < a, ∀ b', X j b' = [] := fun j hj b' => cat_eq_nil.1 ((h.row j).trans (h1 j hj)) b'
  have hcol : ∀ j < b, ∀ a', X a' j = [] := by
    intro j hj a'
    rcases lt_trichotomy a' a with h' | h' | h'
    · exact hrow a' h' j
    · subst h'; exact hx1 j hj
    · by_contra hne
      exact absurd (h.stair a a' b j (by simp [hx2]) hne h') (not_le.2 hj)
  have hB := cat_of_cons (A := fun a' => X a' b) (i := a) (l := x) (fun j hj => hrow j hj b) hx2
  rw [h.col b] at hB
  refine ⟨b, x, _, hx2, fun j hj => ?_, hB, ?_, ?_, ?_⟩
  · rw [← h.col j]; exact cat_eq_nil.2 fun a' => hcol j hj a'
  · intro a₁ a₂ b₁ b₂ n1 n2 hlt
    have key : ∀ a' b', upd X a b x a' b' ≠ [] → X a' b' ≠ [] := by
      intro a' b' hn
      by_cases e : a' = a ∧ b' = b
      · obtain ⟨rfl, rfl⟩ := e; simp [hx2]
      · simpa [upd, e] using hn
    exact h.stair _ _ _ _ (key _ _ n1) (key _ _ n2) hlt
  · intro a'
    by_cases e : a' = a
    · subst e; rw [upd_row, Function.update_self, hx3]
    · rw [upd_row_ne _ _ _ _ e, Function.update_of_ne e, h.row]
  · intro b'
    by_cases e : b' = b
    · subst e; rw [upd_col, Function.update_self]
    · rw [upd_col_ne _ _ _ _ e, Function.update_of_ne e, h.col]
theorem IsRef.cat_eq {A B : Fin K → List Γ} {X : Fin K → Fin K → List Γ} (h : IsRef A B X) :
    cat A = cat B := by
  generalize hW : cat A = W
  induction W generalizing A B X with
  | nil =>
    symm
    rw [cat_eq_nil] at hW ⊢
    intro b
    rw [← h.col b, cat_eq_nil]
    intro a
    exact cat_eq_nil.1 ((h.row a).trans (hW a)) b
  | cons c W ih =>
    obtain ⟨a, l, h1, h2, h3⟩ := cat_eq_cons hW
    obtain ⟨b, x, m, -, hb, hB, href⟩ := h.first h1 h2
    rw [cat_of_cons hb hB, ← ih href h3]
theorem IsRef.unique {A B : Fin K → List Γ} {X Y : Fin K → Fin K → List Γ} (h : IsRef A B X)
    (h' : IsRef A B Y) : X = Y := by
  generalize hW : cat A = W
  induction W generalizing A B X Y with
  | nil =>
    rw [cat_eq_nil] at hW
    funext a b
    rw [cat_eq_nil.1 ((h.row a).trans (hW a)) b, cat_eq_nil.1 ((h'.row a).trans (hW a)) b]
  | cons c W ih =>
    obtain ⟨a, l, h1, h2, h3⟩ := cat_eq_cons hW
    obtain ⟨b, x, m, hx, hb, hB, href⟩ := h.first h1 h2
    obtain ⟨b', y, m', hy, hb', hB', href'⟩ := h'.first h1 h2
    have eb : b = b' := by
      rcases lt_trichotomy b b' with e | e | e
      · rw [hb' b e] at hB; simp at hB
      · exact e
      · rw [hb b' e] at hB'; simp at hB'
    subst eb
    rw [hB] at hB'
    obtain rfl : m = m' := by simpa using hB'
    have := ih href href' h3
    funext a' b'
    by_cases e : a' = a ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := e
      have h4 := congrFun (congrFun this a') b'
      simp only [upd, and_self, if_true] at h4
      rw [hx, hy, h4]
    · have h4 := congrFun (congrFun this a') b'
      simpa [upd, e] using h4
theorem IsRef.exists {A B : Fin K → List Γ} (h : cat A = cat B) : ∃ X, IsRef A B X := by
  generalize hW : cat A = W
  induction W generalizing A B with
  | nil =>
    have hB : cat B = [] := h ▸ hW
    rw [cat_eq_nil] at hW hB
    refine ⟨fun _ _ => [], fun _ _ _ _ h => absurd rfl h, fun a => ?_, fun b => ?_⟩
    · rw [hW, cat_eq_nil]; exact fun _ => rfl
    · rw [hB, cat_eq_nil]; exact fun _ => rfl
  | cons c W ih =>
    obtain ⟨a, l, h1, h2, h3⟩ := cat_eq_cons hW
    obtain ⟨b, m, g1, g2, g3⟩ := cat_eq_cons (h ▸ hW)
    obtain ⟨X, hX⟩ := ih (h3.trans g3.symm) h3
    have hrow : ∀ j < a, ∀ b', X j b' = [] := fun j hj b' =>
      cat_eq_nil.1 ((hX.row j).trans (by rw [Function.update_of_ne hj.ne, h1 j hj])) b'
    have hcol : ∀ j < b, ∀ a', X a' j = [] := fun j hj a' =>
      cat_eq_nil.1 ((hX.col j).trans (by rw [Function.update_of_ne hj.ne, g1 j hj])) a'
    refine ⟨upd X a b (c :: X a b), ?_, ?_, ?_⟩
    · have key : ∀ a' b', upd X a b (c :: X a b) a' b' ≠ [] → (a' = a ∧ b' = b) ∨ X a' b' ≠ [] := by
        intro a' b' hn
        by_cases e : a' = a ∧ b' = b
        · exact Or.inl e
        · exact Or.inr (by simpa [upd, e] using hn)
      have key2 : ∀ a' b', upd X a b (c :: X a b) a' b' ≠ [] → a ≤ a' ∧ b ≤ b' := by
        intro a' b' hn
        rcases key a' b' hn with ⟨rfl, rfl⟩ | hne
        · exact ⟨le_rfl, le_rfl⟩
        · exact ⟨not_lt.1 fun h => hne (hrow _ h _), not_lt.1 fun h => hne (hcol _ h _)⟩
      intro a₁ a₂ b₁ b₂ n1 n2 hlt
      rcases key a₁ b₁ n1 with ⟨rfl, rfl⟩ | m1
      · exact (key2 _ _ n2).2
      · rcases key a₂ b₂ n2 with ⟨rfl, rfl⟩ | m2
        · exact absurd (key2 _ _ n1).1 (not_le.2 hlt)
        · exact hX.stair _ _ _ _ m1 m2 hlt
    · intro a'
      by_cases e : a' = a
      · subst e
        rw [upd_row, cat_of_cons (a := c) (i := b) (l := X a' b), Function.update_idem,
          Function.update_eq_self, hX.row, Function.update_self, h2]
        · intro j hj; rw [Function.update_of_ne hj.ne]; exact hcol j hj a'
        · simp
      · rw [upd_row_ne _ _ _ _ e, hX.row, Function.update_of_ne e]
    · intro b'
      by_cases e : b' = b
      · subst e
        rw [upd_col, cat_of_cons (i := a) (l := X a b') (a := c), Function.update_idem]
        · rw [Function.update_eq_self (f := fun a' => X a' b') a, hX.col, Function.update_self, g2]
        · intro j hj; rw [Function.update_of_ne hj.ne]; exact hrow j hj b'
        · simp
      · rw [upd_col_ne _ _ _ _ e, hX.col, Function.update_of_ne e]
end Nc
end

-- Nc.Cut.Blocks
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {Γ S J Q : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype J] [DecidableEq J] [Fintype Q] [DecidableEq Q]
theorem prod_path {K : ℕ} (M : Fin K → Matrix Q Q F) (a b : Q) :
    (List.ofFn M).prod a b = ∑ q : Fin (K + 1) → Q,
      if q 0 = a ∧ q (Fin.last K) = b then ∏ k, M k (q k.castSucc) (q k.succ) else 0 := by
  induction K generalizing a with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
    rw [Matrix.one_apply]
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, Finset.sum_eq_single fun _ => a]
      · simp
      · intro q _ hne
        rw [if_neg]
        rintro ⟨h0, -⟩
        apply hne
        funext k
        have : k = 0 := Fin.ext (by omega)
        rw [this, h0]
      · simp
    · rw [if_neg h, Finset.sum_eq_zero]
      intro q _
      rw [if_neg]
      rintro ⟨h0, h1⟩
      apply h
      rw [← h0, ← h1]
      congr 1
  | succ K ih =>
    have hR : (∑ q : Fin (K + 1 + 1) → Q, if q 0 = a ∧ q (Fin.last (K + 1)) = b then
        ∏ k, M k (q k.castSucc) (q k.succ) else 0) = ∑ q : Fin (K + 1) → Q,
        if q (Fin.last K) = b then M 0 a (q 0) * ∏ k : Fin K, M k.succ (q k.castSucc) (q k.succ) else 0 := by
      rw [← (Fin.consEquiv fun _ : Fin (K + 2) => Q).sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun q _ => ?_
        have e1 : (Fin.consEquiv fun _ : Fin (K + 2) => Q) (a, q) = (Fin.cons a q : Fin (K + 2) → Q) := rfl
        simp only [e1]
        have e2 : (Fin.cons a q : Fin (K + 2) → Q) (Fin.last (K + 1)) = q (Fin.last K) := by
          rw [← Fin.succ_last, Fin.cons_succ]
        have e3 : (Fin.cons a q : Fin (K + 2) → Q) 0 = a := rfl
        rw [e2, e3]
        simp only [true_and]
        split_ifs
        · rw [Fin.prod_univ_succ]
          rfl
        · rfl
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun q _ => if_neg ?_
        rintro ⟨h0, -⟩
        exact ha' h0
      · simp
    rw [hR, List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (q 0)]
    · by_cases h : q (Fin.last K) = b <;> simp [h]
    · intro c _ hc
      rw [if_neg (fun hh => hc hh.1.symm), mul_zero]
    · simp
theorem emit_append (o₁ o₂ : List (Letter S J Γ)) (z : Ch S J) : emit (o₁ ++ o₂) z = emit o₁ z ++ emit o₂ z := by
  simp [emit, List.reduceOption_append, proj_append]
theorem emit_flatten {K : ℕ} (o : Fin K → List (Letter S J Γ)) (z : Ch S J) :
    emit (List.ofFn o).flatten z = cat fun k => emit (o k) z := by
  induction K with
  | zero => simp [emit, cat]
  | succ K ih => rw [List.ofFn_succ, List.flatten_cons, emit_append, ih, cat_succ]
theorem length_emit_le (o : List (Letter S J Γ)) (z : Ch S J) : (emit o z).length ≤ o.length := by
  have h1 := sum_length_proj o.reduceOption
  have h2 := List.reduceOption_length_le o
  exact (Finset.single_le_sum (f := fun z => (proj o.reduceOption z).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ z)).trans (h1.le.trans h2)
noncomputable def blockW (mu : Letter S J Γ → Matrix Q Q F) (T : ℕ) (q q' : Q) (v : Ch S J → List Γ) : F :=
  ∑ o : Fin T → Letter S J Γ, if emit (List.ofFn o) = v then ((List.ofFn o).map mu).prod q q' else 0
noncomputable def wordsLe (Γ : Type*) [Fintype Γ] (T : ℕ) : Finset (List Γ) :=
  (List.finite_length_le Γ T).toFinset
theorem mem_wordsLe {T : ℕ} {w : List Γ} : w ∈ wordsLe Γ T ↔ w.length ≤ T := by simp [wordsLe]
theorem blockW_ne_zero {mu : Letter S J Γ → Matrix Q Q F} {T : ℕ} {q q' : Q} {v : Ch S J → List Γ}
    (h : blockW mu T q q' v ≠ 0) (z : Ch S J) : v z ∈ wordsLe Γ T := by
  obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at ho with he
  · rw [mem_wordsLe, ← he]
    simpa using length_emit_le (List.ofFn o) z
  · exact absurd rfl ho
theorem runVal_blocks (mu : Letter S J Γ → Matrix Q Q F) (i e : Q) (K T : ℕ) (u : J → List Γ) :
    runVal mu i e (K * T) u = ∑ q : Fin (K + 1) → Q, if q 0 = i ∧ q (Fin.last K) = e then
      ∑ v ∈ Fintype.piFinset fun _ : Fin K => Fintype.piFinset fun _ : Ch S J => wordsLe Γ T,
        if (∀ s, cat (fun k => v k (.tp s false)) = cat fun k => v k (.tp s true)) ∧
          ∀ j, cat (fun k => v k (.inp j)) = u j then
          ∏ k, blockW mu T (q k.castSucc) (q k.succ) (v k) else 0
      else 0 := by
  classical
  have h1 : runVal mu i e (K * T) u = ∑ o : Fin K → Fin T → Letter S J Γ,
      if (∀ s, cat (fun k => emit (List.ofFn (o k)) (.tp s false)) =
          cat fun k => emit (List.ofFn (o k)) (.tp s true)) ∧
        ∀ j, cat (fun k => emit (List.ofFn (o k)) (.inp j)) = u j then
      ((List.ofFn fun k => ((List.ofFn (o k)).map mu).prod)).prod i e else 0 := by
    rw [runVal]
    let eq : (Fin K → Fin T → Letter S J Γ) ≃ (Fin (K * T) → Letter S J Γ) :=
      (Equiv.curry (Fin K) (Fin T) (Letter S J Γ)).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl _))
    rw [← eq.sum_comp]
    refine Finset.sum_congr rfl fun o _ => ?_
    have e1 : List.ofFn (eq o) = (List.ofFn fun k => List.ofFn (o k)).flatten := by
      rw [List.ofFn_mul]
      congr 1
      congr 1
      funext k
      congr 1
      funext l
      have : finProdFinEquiv.symm ⟨k.1 * T + l.1, by
          calc k.1 * T + l.1 < (k.1 + 1) * T := by nlinarith [l.2]
            _ ≤ K * T := Nat.mul_le_mul_right _ k.2⟩ = (k, l) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
      simp only [eq, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id,
        Equiv.curry_symm_apply, Function.uncurry, this]
    rw [e1]
    simp only [Matched, emit_flatten]
    congr 1
    rw [List.map_flatten, List.prod_flatten]
    congr 2
    simp [List.map_ofFn, Function.comp_def]
  rw [h1]
  simp only [prod_path]
  have h2 : ∀ (o : Fin K → Fin T → Letter S J Γ) (c : Prop) [Decidable c],
      (if c then ∑ q : Fin (K + 1) → Q, (if q 0 = i ∧ q (Fin.last K) = e then
        ∏ k, ((List.ofFn (o k)).map mu).prod (q k.castSucc) (q k.succ) else 0) else 0) =
      ∑ q : Fin (K + 1) → Q, if q 0 = i ∧ q (Fin.last K) = e then
        (if c then ∏ k, ((List.ofFn (o k)).map mu).prod (q k.castSucc) (q k.succ) else 0) else 0 := by
    intro o c _
    by_cases hc : c
    · simp only [if_pos hc]
    · simp [hc]
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q 0 = i ∧ q (Fin.last K) = e
  swap
  · simp [hq]
  simp only [if_pos hq]
  have h3 : ∀ o : Fin K → Fin T → Letter S J Γ, (fun k => emit (List.ofFn (o k))) ∈
      Fintype.piFinset fun _ : Fin K => Fintype.piFinset fun _ : Ch S J => wordsLe Γ T := by
    intro o
    simp only [Fintype.mem_piFinset, mem_wordsLe]
    intro k z
    simpa using length_emit_le (List.ofFn (o k)) z
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun o : Fin K → Fin T → Letter S J Γ =>
    fun k => emit (List.ofFn (o k))) (fun o _ => h3 o)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_filter]
  by_cases hv : (∀ s, cat (fun k => v k (.tp s false)) = cat fun k => v k (.tp s true)) ∧
      ∀ j, cat (fun k => v k (.inp j)) = u j
  · rw [if_pos hv]
    simp only [blockW]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases ho : (fun k => emit (List.ofFn (o k))) = v
    · have ho' : ∀ k, emit (List.ofFn (o k)) = v k := fun k => congrFun ho k
      rw [if_pos ho, if_pos (by simpa only [ho'] using hv)]
      exact Finset.prod_congr rfl fun k _ => by rw [if_pos (ho' k)]
    · rw [if_neg ho]
      symm
      have : ∃ k, emit (List.ofFn (o k)) ≠ v k := by
        by_contra hc
        push Not at hc
        exact ho (funext hc)
      obtain ⟨k, hk⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  · rw [if_neg hv, Finset.sum_eq_zero]
    intro o _
    split_ifs with ho hc
    · exfalso
      have ho' : ∀ k, emit (List.ofFn (o k)) = v k := fun k => congrFun ho k
      simp only [ho'] at hc
      exact hv hc
    · rfl
    · rfl
end Nc
end

-- Nc.Cut.Units
section
namespace Nc
variable (ub : ℕ)
abbrev UW := Option (Fin ub → Bool)
def ucount (L : List Bool) : ℕ := L.length / ub + 1
def uword (L : List Bool) (k : ℕ) : Fin ub → Bool := fun b => (L ++ [true]).getD (k * ub + b) false
def unitsOf (L : List Bool) (k : ℕ) : UW ub := if k < ucount ub L then some (uword ub L k) else none
variable {ub}
theorem unitsOf_inj (hub : 0 < ub) {L L' : List Bool} (h : ∀ k, unitsOf ub L k = unitsOf ub L' k) : L = L' := by
  have hc : ucount ub L = ucount ub L' := by
    rcases lt_trichotomy (ucount ub L) (ucount ub L') with hlt | heq | hlt
    · have := h (ucount ub L)
      simp [unitsOf, hlt] at this
    · exact heq
    · have := h (ucount ub L')
      simp [unitsOf, hlt] at this
  have hp : ∀ i, i < ucount ub L * ub → (L ++ [true]).getD i false = (L' ++ [true]).getD i false := by
    intro i hi
    have hk : i / ub < ucount ub L := (Nat.div_lt_iff_lt_mul hub).2 hi
    have := h (i / ub)
    simp only [unitsOf, if_pos hk, if_pos (hc ▸ hk), Option.some.injEq] at this
    have h2 := congrFun this ⟨i % ub, Nat.mod_lt _ hub⟩
    simp only [uword, Nat.div_add_mod'] at h2
    exact h2
  have hl : ∀ L : List Bool, L.length < ucount ub L * ub := by
    intro L
    have := Nat.div_add_mod L.length ub
    have h3 := Nat.mod_lt L.length hub
    simp only [ucount, add_mul, one_mul]
    rw [mul_comm] at this
    omega
  have hlen : L.length = L'.length := by
    rcases lt_trichotomy L.length L'.length with hlt | heq | hlt
    · exfalso
      have := hp L'.length (hc ▸ hl L')
      rw [List.getD_eq_default _ _ (by simp; omega)] at this
      simp at this
    · exact heq
    · exfalso
      have := hp L.length (hl L)
      rw [List.getD_eq_default (L' ++ [true]) _ (by simp; omega)] at this
      simp at this
  apply List.ext_getElem hlen
  intro i h1 h2
  have := hp i (h1.trans (hl L))
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)] at this
  rwa [List.getElem_append_left h1, List.getElem_append_left h2] at this
theorem unitsOf_eq_none {L : List Bool} {k : ℕ} : unitsOf ub L k = none ↔ ucount ub L ≤ k := by
  simp [unitsOf]
section Segments
variable {Γ : Type*} {c : ℕ}
def bitsOf (cb : Γ → Fin c → Bool) (X : List Γ) : List Bool := X.flatMap fun a => List.ofFn (cb a)
theorem length_bitsOf (cb : Γ → Fin c → Bool) (X : List Γ) : (bitsOf cb X).length = X.length * c := by
  induction X with
  | nil => simp [bitsOf]
  | cons a X ih =>
    simp only [bitsOf, List.flatMap_cons, List.length_append, List.length_ofFn, List.length_cons] at *
    rw [ih]; ring
theorem bitsOf_inj {cb : Γ → Fin c → Bool} (hcb : Function.Injective cb) (hc : 0 < c) {X X' : List Γ}
    (h : bitsOf cb X = bitsOf cb X') : X = X' := by
  induction X generalizing X' with
  | nil =>
    cases X' with
    | nil => rfl
    | cons a X' =>
      have := congrArg List.length h
      rw [length_bitsOf, length_bitsOf] at this
      simp only [List.length_nil, List.length_cons, zero_mul] at this
      have : 0 < (X'.length + 1) * c := Nat.mul_pos (by omega) hc
      omega
  | cons a X ih =>
    cases X' with
    | nil =>
      have := congrArg List.length h
      rw [length_bitsOf, length_bitsOf] at this
      simp only [List.length_nil, List.length_cons, zero_mul] at this
      have : 0 < (X.length + 1) * c := Nat.mul_pos (by omega) hc
      omega
    | cons a' X' =>
      simp only [bitsOf, List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
      have e1 : a = a' := hcb (List.ofFn_injective h1)
      rw [e1, ih h2]
end Segments
end Nc
end

-- Nc.Cut.Play
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {A U W O : Type*} [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U]
  [Fintype W] [DecidableEq W] [Fintype O]
def Holds (h0 h1 : U → A) (a : A) (id : U) : Prop := a = h0 id ∨ a = h1 id
instance (h0 h1 : U → A) (a : A) (id : U) : Decidable (Holds h0 h1 a id) := by
  unfold Holds; infer_instance
def Contents (h0 h1 : U → A) (e : W) (Seen : Finset U) : Finset (A → U → W) :=
  univ.filter fun y => ∀ a id, ¬ (id ∈ Seen ∧ Holds h0 h1 a id) → y a id = e
def Agree (h0 h1 : U → A) (Cur : Finset U) (y : A → U → W) : Prop :=
  ∀ id ∈ Cur, y (h0 id) id = y (h1 id) id
instance (h0 h1 : U → A) (Cur : Finset U) (y : A → U → W) : Decidable (Agree h0 h1 Cur y) := by
  unfold Agree; infer_instance
def posVal (h0 h1 : U → A) (e : W) (Seen Cur : Finset U) (E : (A → U → W) → F) : F :=
  ∑ y ∈ Contents h0 h1 e Seen, if Agree h0 h1 Cur y then E y else 0
def ext (h0 h1 : U → A) (New : Finset U) (y : A → U → W) (z : U → W) : A → U → W := fun a id =>
  if id ∈ New ∧ Holds h0 h1 a id then z id else y a id
def Common (e : W) (New : Finset U) : Finset (U → W) := univ.filter fun z => ∀ id, id ∉ New → z id = e
theorem ext_self {h0 h1 : U → A} {New : Finset U} {y : A → U → W} {z : U → W} {a : A} {id : U}
    (h : id ∈ New) (ha : Holds h0 h1 a id) : ext h0 h1 New y z a id = z id := by simp [ext, h, ha]
theorem ext_of_not {h0 h1 : U → A} {New : Finset U} {y : A → U → W} {z : U → W} {a : A} {id : U}
    (h : id ∉ New) : ext h0 h1 New y z a id = y a id := by simp [ext, h]
theorem sum_contents_union (h0 h1 : U → A) (e : W) (Seen New : Finset U) (hd : Disjoint Seen New)
    (f : (A → U → W) → F) :
    (∑ y ∈ Contents h0 h1 e (Seen ∪ New), if Agree h0 h1 New y then f y else 0) =
      ∑ y ∈ Contents h0 h1 e Seen, ∑ z ∈ Common e New, f (ext h0 h1 New y z) := by
  rw [← Finset.sum_filter, ← Finset.sum_product']
  refine Finset.sum_bij'
    (i := fun y _ => (fun a id => if id ∈ New then e else y a id, fun id => if id ∈ New then y (h0 id) id else e))
    (j := fun p _ => ext h0 h1 New p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Contents, Common, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_union] at hy ⊢
    refine ⟨fun a id hn => ?_, fun id hn => by simp [hn]⟩
    by_cases h : id ∈ New
    · simp [h]
    · simp only [h, if_false]
      apply hy.1
      rintro ⟨h1 | h1, h2⟩
      · exact hn ⟨h1, h2⟩
      · exact h h1
  · rintro ⟨y, z⟩ hp
    simp only [Contents, Common, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_union] at hp ⊢
    refine ⟨fun a id hn => ?_, fun id hid => ?_⟩
    · have h1 : ¬ (id ∈ New ∧ Holds h0 h1 a id) := fun h => hn ⟨Or.inr h.1, h.2⟩
      simp only [ext, h1, if_false]
      exact hp.1 a id fun h => hn ⟨Or.inl h.1, h.2⟩
    · rw [ext_self hid (Or.inl rfl), ext_self hid (Or.inr rfl)]
  · intro y hy
    simp only [Contents, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy
    funext a id
    by_cases h : id ∈ New
    · by_cases ha : Holds h0 h1 a id
      · rw [ext_self h ha]
        simp only [h, if_true]
        rcases ha with rfl | rfl
        · rfl
        · exact hy.2 id h
      · simp only [ext, h, ha, and_false, if_false, if_true]
        exact (hy.1 a id fun hh => ha hh.2).symm
    · simp [ext, h]
  · rintro ⟨y, z⟩ hp
    simp only [Contents, Common, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    ext1
    · funext a id
      by_cases h : id ∈ New
      · simp only [h, if_true]
        exact (hp.1 a id fun hh => Finset.disjoint_left.1 hd hh.1 h).symm
      · simp [ext, h]
    · funext id
      by_cases h : id ∈ New
      · simp only [h, if_true]
        exact ext_self h (Or.inl rfl)
      · simp only [h, if_false]
        exact (hp.2 id h).symm
  · intro y hy
    simp only [Contents, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy
    congr 1
    funext a id
    by_cases h : id ∈ New
    · by_cases ha : Holds h0 h1 a id
      · rw [ext_self h ha]
        simp only [h, if_true]
        rcases ha with rfl | rfl
        · rfl
        · exact (hy.2 id h).symm
      · simp only [ext, h, ha, and_false, if_false, if_true]
        exact hy.1 a id fun hh => ha hh.2
    · simp [ext, h]
end Nc
end

-- Nc.LowDegree
section
namespace Nc
open Finset
section Circuits
variable {F : Type*} [CommSemiring F] {σ : Type*}
def IsStep (l : ℕ → MvPolynomial σ F) (k : ℕ) : Prop :=
  (∃ i : σ, l k = MvPolynomial.X i) ∨ (∃ a : F, l k = MvPolynomial.C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)
def Computes (p : MvPolynomial σ F) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial σ F, (∀ k < s, IsStep l k) ∧ ∃ k < s, l k = p
end Circuits
variable {F : Type*} [Field F] {σ : Type*} {s : ℕ}
section Proof
noncomputable def line (u : σ → F) : MvPolynomial σ F →ₐ[F] Polynomial F :=
  MvPolynomial.aeval fun l => Polynomial.C (u l) * Polynomial.X
theorem eval_one_line (u : σ → F) (p : MvPolynomial σ F) :
    (line u p).eval 1 = MvPolynomial.eval u p := by
  have : ((Polynomial.evalRingHom (1 : F)).comp (line u).toRingHom) =
      (MvPolynomial.eval u : MvPolynomial σ F →+* F) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [line]
    · intro i; simp [line]
  exact DFunLike.congr_fun this p
end Proof
end Nc
end

-- Nc.Cut.Defs
section
namespace Nc.Cut
open Finset
variable {F : Type} [CommRing F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q] {A K U0 E U1 : ℕ}
section Start
variable (mu : Letter S Unit Γ → Matrix Q Q F) (T ub : ℕ) {c : ℕ} (cb : Option Γ → Fin c → Bool)
noncomputable def joinSeg (X : Option S → List Γ) : List (Option Γ) :=
  (univ : Finset (Option S)).toList.flatMap fun s => (X s).map some ++ [none]
noncomputable def strOf (X : Option S → List Γ) : List Bool := bitsOf cb (joinSeg X)
def vec (R C : Option S → Fin A → List Γ) : Ch S Unit → List Γ
  | .tp s b => if b then cat (C (some s)) else cat (R (some s))
  | .inp _ => cat (C none)
open Classical in
noncomputable def partyW (q : Fin (K + 1) → Q) (x : Fin K → List Γ) (p : Fin (K + K))
    (R C : Option S → Fin (K + K) → List Γ) : F :=
  Fin.addCases (motive := fun _ => F)
    (fun κ => if ∀ b, R none b = [] then blockW mu T (q κ.castSucc) (q κ.succ) (vec R C) else 0)
    (fun κ => if (∀ s b, R (some s) b = []) ∧ (∀ s b, C s b = []) ∧ cat (R none) = x κ then 1 else 0) p
abbrev RowData (A : ℕ) := Bool × Fin A × Fin A
def RowOk (d : RowData A) (X : Fin A → List Γ) : Prop :=
  if d.1 then ∀ b, X b = [] else X d.2.1 ≠ [] ∧ X d.2.2 ≠ [] ∧ ∀ b, X b ≠ [] → d.2.1 ≤ b ∧ b ≤ d.2.2
def prevHi (ρ : Fin A → RowData A) (p : Fin A) : ℕ :=
  if h : p.1 = 0 then 0 else (ρ ⟨p.1 - 1, by omega⟩).2.2.1
def ValidRows (ρ : Option S → Fin A → RowData A) : Prop :=
  ∀ s p, if (ρ s p).1 then (ρ s p).2.1.1 = prevHi (ρ s) p ∧ (ρ s p).2.2.1 = prevHi (ρ s) p
    else prevHi (ρ s) p ≤ (ρ s p).2.1.1 ∧ (ρ s p).2.1 ≤ (ρ s p).2.2
def parts (ℓ : ℕ) (u : List Γ) (κ : Fin K) : List Γ := (u.drop (κ.1 * ℓ)).take ℓ
end Start
section Moves
variable {I : Type} {lam : ℕ} (lab : I → Fin lam → Bool)
def sideString {B : ℕ} (len : I → ℕ) (i : Fin B → I) (g : ∀ k, Fin (len (i k)) → Bool) : List Bool :=
  (List.ofFn fun k => List.ofFn (lab (i k)) ++ List.ofFn (g k)).flatten
end Moves
end Nc.Cut
end

-- Nc.Cut.Rows
section
namespace Nc.Cut
open Finset
section Rows
variable {Γ : Type} {A : ℕ}
def ValidRow (ρ : Fin A → RowData A) (p : Fin A) : Prop :=
  if (ρ p).1 then (ρ p).2.1.1 = prevHi ρ p ∧ (ρ p).2.2.1 = prevHi ρ p
  else prevHi ρ p ≤ (ρ p).2.1.1 ∧ (ρ p).2.1 ≤ (ρ p).2.2
theorem ValidRow.prev_le {ρ : Fin A → RowData A} {p : Fin A} (h : ValidRow ρ p) : prevHi ρ p ≤ (ρ p).2.2.1 := by
  unfold ValidRow at h
  split_ifs at h with hc
  · exact h.2.ge
  · exact h.1.trans h.2
theorem hi_le_prevHi {ρ : Fin A → RowData A} (h : ∀ p, ValidRow ρ p) {p p' : Fin A} (hp : p < p') :
    (ρ p).2.2.1 ≤ prevHi ρ p' := by
  obtain ⟨p', hp'⟩ := p'
  have hlt : p.1 < p' := hp
  clear hp
  induction p' with
  | zero => omega
  | succ q ih =>
    have e : prevHi ρ ⟨q + 1, hp'⟩ = (ρ ⟨q, Nat.lt_of_succ_lt hp'⟩).2.2.1 := by
      rw [prevHi, dif_neg (Nat.succ_ne_zero q)]
      rfl
    rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h1 | h1
    · exact (ih (Nat.lt_of_succ_lt hp') h1).trans (h _).prev_le
    · have : p = ⟨q, Nat.lt_of_succ_lt hp'⟩ := Fin.ext h1
      rw [this]
theorem RowOk.flag {d : RowData A} {X : Fin A → List Γ} (h : RowOk d X) {b : Fin A} (hb : X b ≠ []) :
    d.1 = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  rw [RowOk, if_pos hc] at h
  exact hb (h b)
theorem stair_of_rows {ρ : Fin A → RowData A} (h : ∀ p, ValidRow ρ p) {X : Fin A → Fin A → List Γ}
    (hX : ∀ p, RowOk (ρ p) (X p)) : Stair X := by
  intro a a' b b' hb hb' hlt
  have f := (hX a).flag hb
  have f' := (hX a').flag hb'
  have r := hX a
  have r' := hX a'
  have v' := h a'
  rw [RowOk, if_neg (by simp [f])] at r
  rw [RowOk, if_neg (by simp [f'])] at r'
  rw [ValidRow, if_neg (by simp [f'])] at v'
  have h1 := (r.2.2 b hb).2
  have h2 := hi_le_prevHi h hlt
  have h3 := (r'.2.2 b' hb').1
  rw [Fin.le_def] at *
  omega
noncomputable def hiBefore (X : Fin A → Fin A → List Γ) (q : ℕ) : ℕ :=
  open Classical in (univ.filter fun z : Fin A × Fin A => z.1.1 < q ∧ X z.1 z.2 ≠ []).sup fun z => z.2.1
theorem le_hiBefore {X : Fin A → Fin A → List Γ} {q : ℕ} {p b : Fin A} (hp : p.1 < q) (hb : X p b ≠ []) :
    b.1 ≤ hiBefore X q := by
  classical
  exact Finset.le_sup (f := fun z : Fin A × Fin A => z.2.1) (b := (p, b))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp, hb⟩)
theorem hiBefore_le {X : Fin A → Fin A → List Γ} {q c : ℕ} (h : ∀ p b : Fin A, p.1 < q → X p b ≠ [] → b.1 ≤ c) :
    hiBefore X q ≤ c := by
  classical
  refine Finset.sup_le fun z hz => ?_
  have := (Finset.mem_filter.1 hz).2
  exact h _ _ this.1 this.2
theorem exists_rows {X : Fin A → Fin A → List Γ} (hX : Stair X) :
    ∃ ρ : Fin A → RowData A, (∀ p, ValidRow ρ p) ∧ ∀ p, RowOk (ρ p) (X p) := by
  classical
  have hlt : ∀ (p : Fin A) q, hiBefore X q < A := by
    intro p q
    have : hiBefore X q ≤ A - 1 := hiBefore_le fun p b _ _ => by omega
    have := p.2
    omega
  have hrow : ∀ p : Fin A, ∃ d : RowData A, RowOk d (X p) ∧ d.2.2.1 = hiBefore X (p.1 + 1) ∧
      (if d.1 then d.2.1.1 = hiBefore X p.1 ∧ d.2.2.1 = hiBefore X p.1
        else hiBefore X p.1 ≤ d.2.1.1 ∧ d.2.1 ≤ d.2.2) := by
    intro p
    by_cases he : ∀ b, X p b = []
    · refine ⟨(true, ⟨hiBefore X p.1, hlt p _⟩, ⟨hiBefore X p.1, hlt p _⟩), ?_, ?_, ?_⟩
      · simpa [RowOk] using he
      · apply le_antisymm
        · exact hiBefore_le fun p' b hp' hb => le_hiBefore (Nat.lt_succ_of_lt hp') hb
        · refine hiBefore_le fun p' b hp' hb => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 hp' with h1 | h1
          · exact le_hiBefore h1 hb
          · have : p' = p := Fin.ext h1
            subst this
            exact absurd (he b) hb
      · simp
    · push Not at he
      obtain ⟨b0, hb0⟩ := he
      have hne : (univ.filter fun b => X p b ≠ []).Nonempty := ⟨b0, by simpa using hb0⟩
      have hmin := Finset.min'_mem _ hne
      have hmax := Finset.max'_mem _ hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmin hmax
      refine ⟨(false, Finset.min' _ hne, Finset.max' _ hne), ?_, ?_, ?_⟩
      · simp only [RowOk, Bool.false_eq_true, if_false]
        refine ⟨hmin, hmax, fun b hb => ⟨Finset.min'_le _ _ (by simpa using hb), Finset.le_max' _ _ (by simpa using hb)⟩⟩
      · apply le_antisymm
        · exact le_hiBefore (Nat.lt_succ_self _) hmax
        · refine hiBefore_le fun p' b hp' hb => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 hp' with h1 | h1
          · exact hX p' p b _ hb hmax h1
          · have : p' = p := Fin.ext h1
            subst this
            have hm : b ∈ univ.filter fun b => X p' b ≠ [] := by simpa using hb
            exact Finset.le_max' _ _ hm
      · simp only [Bool.false_eq_true, if_false]
        exact ⟨hiBefore_le fun p' b hp' hb => hX p' p b _ hb hmin hp', Finset.min'_le _ _ (by simpa using hmax)⟩
  choose ρ h1 h2 h3 using hrow
  have hprev : ∀ p, prevHi ρ p = hiBefore X p.1 := by
    intro p
    rw [prevHi]
    split_ifs with h
    · rw [h]
      symm
      apply Nat.le_zero.1
      exact hiBefore_le fun p' b hp' _ => by omega
    · rw [h2]
      congr 1
      show p.1 - 1 + 1 = p.1
      omega
  refine ⟨ρ, fun p => ?_, h1⟩
  rw [ValidRow, hprev]
  exact h3 p
theorem rows_unique {X : Fin A → Fin A → List Γ} {ρ ρ' : Fin A → RowData A} (h : ∀ p, ValidRow ρ p)
    (h' : ∀ p, ValidRow ρ' p) (hX : ∀ p, RowOk (ρ p) (X p)) (hX' : ∀ p, RowOk (ρ' p) (X p)) : ρ = ρ' := by
  have key : ∀ (q : ℕ) (hq : q < A), ρ ⟨q, hq⟩ = ρ' ⟨q, hq⟩ := by
    intro q
    induction q with
    | zero =>
      intro hq
      exact row_eq h h' hX hX' rfl
    | succ q ih =>
      intro hq
      apply row_eq h h' hX hX'
      rw [prevHi, prevHi, dif_neg (Nat.succ_ne_zero q), dif_neg (Nat.succ_ne_zero q)]
      have := ih (Nat.lt_of_succ_lt hq)
      show (ρ ⟨q, _⟩).2.2.1 = (ρ' ⟨q, _⟩).2.2.1
      rw [this]
  exact funext fun p => key p.1 p.2
where
  row_eq {X : Fin A → Fin A → List Γ} {ρ ρ' : Fin A → RowData A} (h : ∀ p, ValidRow ρ p)
      (h' : ∀ p, ValidRow ρ' p) (hX : ∀ p, RowOk (ρ p) (X p)) (hX' : ∀ p, RowOk (ρ' p) (X p)) {p : Fin A}
      (hp : prevHi ρ p = prevHi ρ' p) : ρ p = ρ' p := by
    have v := h p
    have v' := h' p
    have r := hX p
    have r' := hX' p
    rw [ValidRow] at v v'
    by_cases he : ∀ b, X p b = []
    · have f : (ρ p).1 = true := by
        by_contra hc
        rw [RowOk, if_neg hc] at r
        exact r.1 (he _)
      have f' : (ρ' p).1 = true := by
        by_contra hc
        rw [RowOk, if_neg hc] at r'
        exact r'.1 (he _)
      rw [if_pos f] at v
      rw [if_pos f'] at v'
      refine Prod.ext (f.trans f'.symm) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · rw [v.1, v'.1, hp]
      · rw [v.2, v'.2, hp]
    · push Not at he
      obtain ⟨b, hb⟩ := he
      have f := r.flag hb
      have f' := r'.flag hb
      rw [RowOk, if_neg (by simp [f])] at r
      rw [RowOk, if_neg (by simp [f'])] at r'
      refine Prod.ext (f.trans f'.symm) (Prod.ext ?_ ?_)
      · exact le_antisymm (r.2.2 _ r'.1).1 (r'.2.2 _ r.1).1
      · exact le_antisymm (r'.2.2 _ r.2.1).2 (r.2.2 _ r'.2.1).2
end Rows
section Strings
variable {Γ S : Type} [Fintype S] [DecidableEq S]
theorem flatMap_sep_inj {σ : Type} (l : List σ) {X X' : σ → List Γ}
    (h : (l.flatMap fun s => (X s).map some ++ [none]) = l.flatMap fun s => (X' s).map some ++ [none]) :
    ∀ s ∈ l, X s = X' s := by
  have sep : ∀ (w w' : List Γ) (r r' : List (Option Γ)), w.map some ++ (none :: r) = w'.map some ++ (none :: r') →
      w = w' ∧ r = r' := by
    intro w
    induction w with
    | nil =>
      intro w' r r' h
      cases w' with
      | nil => simpa using h
      | cons a w' => simp at h
    | cons a w ih =>
      intro w' r r' h
      cases w' with
      | nil => simp at h
      | cons a' w' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
        obtain ⟨e1, e2⟩ := ih w' r r' h.2
        exact ⟨by rw [h.1, e1], e2⟩
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at h
    obtain ⟨e1, e2⟩ := sep _ _ _ _ h
    intro s' hs'
    rcases List.mem_cons.1 hs' with rfl | hs'
    · exact e1
    · exact ih e2 s' hs'
theorem joinSeg_inj {X X' : Option S → List Γ} (h : joinSeg X = joinSeg X') : X = X' :=
  funext fun s => flatMap_sep_inj _ h s (Finset.mem_toList.2 (Finset.mem_univ s))
theorem length_joinSeg (X : Option S → List Γ) :
    (joinSeg X).length = ∑ s, (X s).length + (Fintype.card S + 1) := by
  have : ∀ l : List (Option S), (l.flatMap fun s => (X s).map some ++ [none]).length =
      (l.map fun s => (X s).length).sum + l.length := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_nil,
        List.map_cons, List.sum_cons, List.length_cons]
      omega
  rw [joinSeg, this, Finset.length_toList, Finset.card_univ, Fintype.card_option]
  congr 1
  exact Finset.sum_map_toList _ _
variable {c : ℕ} {cb : Option Γ → Fin c → Bool}
theorem strOf_inj (hcb : Function.Injective cb) (hc : 0 < c) {X X' : Option S → List Γ}
    (h : strOf cb X = strOf cb X') : X = X' :=
  joinSeg_inj (bitsOf_inj hcb hc h)
theorem length_strOf (X : Option S → List Γ) :
    (strOf cb X).length = (∑ s, (X s).length + (Fintype.card S + 1)) * c := by
  rw [strOf, length_bitsOf, length_joinSeg]
end Strings
end Nc.Cut
end

-- Nc.Cut.StartA
section
namespace Nc.Cut
open Finset
section Cat
variable {Γ : Type}
theorem cat_add {K K' : ℕ} (X : Fin (K + K') → List Γ) :
    cat X = (cat fun κ : Fin K => X (Fin.castAdd K' κ)) ++ cat fun κ : Fin K' => X (Fin.natAdd K κ) := by
  simp only [cat]
  rw [List.ofFn_add, List.flatten_append]
  rfl
theorem length_le_cat {K : ℕ} (X : Fin K → List Γ) (b : Fin K) : (X b).length ≤ (cat X).length := by
  rw [cat, List.length_flatten]
  refine List.single_le_sum (fun _ _ => Nat.zero_le _) _ ?_
  rw [List.mem_map]
  exact ⟨X b, List.mem_ofFn.2 ⟨b, rfl⟩, rfl⟩
theorem cat_nil_of {K : ℕ} {X : Fin K → List Γ} (h : ∀ b, X b = []) : cat X = [] := cat_eq_nil.2 h
theorem cat_parts {K : ℕ} (ℓ : ℕ) (u : List Γ) : cat (parts ℓ u : Fin K → List Γ) = u.take (K * ℓ) := by
  induction K generalizing u with
  | zero => simp [cat]
  | succ K ih =>
    rw [cat_succ]
    have e1 : (fun i : Fin K => (parts ℓ u : Fin (K + 1) → List Γ) i.succ) = parts ℓ (u.drop ℓ) := by
      funext i
      simp only [parts, Fin.val_succ, List.drop_drop]
      congr 2
      ring
    rw [e1, ih]
    simp only [parts, Fin.val_zero, Nat.zero_mul, List.drop_zero]
    rw [← List.take_add]
    congr 1
    ring
theorem length_parts_le {K : ℕ} (ℓ : ℕ) (u : List Γ) (κ : Fin K) : (parts ℓ u κ).length ≤ ℓ := by
  simp [parts]
end Cat
variable {F : Type} [CommRing F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q] {K : ℕ} (mu : Letter S Unit Γ → Matrix Q Q F) (T : ℕ)
theorem blockW_sum_le {J : Type} [Fintype J] [DecidableEq J] {mu : Letter S J Γ → Matrix Q Q F} {T : ℕ} {q q' : Q}
    {v : Ch S J → List Γ} (h : blockW mu T q q' v ≠ 0) : ∑ z, (v z).length ≤ T := by
  obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at ho with he
  · have h1 := sum_length_proj (List.ofFn o).reduceOption
    have h2 := List.reduceOption_length_le (List.ofFn o)
    rw [← he]
    calc ∑ z, (emit (List.ofFn o) z).length = (List.ofFn o).reduceOption.length := h1
      _ ≤ T := by simpa using h2
  · exact absurd rfl ho
section Party
variable {T} {q : Fin (K + 1) → Q} {x : Fin K → List Γ} {R C : Option S → Fin (K + K) → List Γ}
open Classical in
theorem partyW_block (κ : Fin K) : partyW mu T q x (Fin.castAdd K κ) R C =
    if ∀ b, R none b = [] then blockW mu T (q κ.castSucc) (q κ.succ) (vec R C) else 0 := by
  rw [partyW, Fin.addCases_left]
open Classical in
theorem partyW_input (κ : Fin K) : partyW mu T q x (Fin.natAdd K κ) R C =
    if (∀ s b, R (some s) b = []) ∧ (∀ s b, C s b = []) ∧ cat (R none) = x κ then 1 else 0 := by
  rw [partyW, Fin.addCases_right]
variable {mu}
theorem partyW_sum_le (hx : ∀ κ, (x κ).length ≤ T) {p : Fin (K + K)} (h : partyW mu T q x p R C ≠ 0) :
    ∑ s, (cat (R s)).length ≤ T := by
  classical
  refine Fin.addCases (motive := fun p => partyW mu T q x p R C ≠ 0 → ∑ s, (cat (R s)).length ≤ T) ?_ ?_ p h
  · intro κ h
    rw [partyW_block] at h
    split_ifs at h with hc
    swap
    · exact absurd rfl h
    refine le_trans ?_ (blockW_sum_le h)
    rw [Fintype.sum_option, cat_nil_of hc, List.length_nil, zero_add]
    have : ∑ s, (cat (R (some s))).length = ∑ s : S, ((vec R C (.tp s false)).length) := by
      simp [vec]
    rw [this]
    rw [← Finset.sum_image (f := fun z : Ch S Unit => (vec R C z).length) (s := univ) (g := fun s : S => .tp s false)]
    · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · intro s _ s' _ e
      simpa using e
  · intro κ h
    rw [partyW_input] at h
    split_ifs at h with hc
    swap
    · exact absurd rfl h
    rw [Fintype.sum_option, hc.2.2]
    have : ∑ s, (cat (R (some s))).length = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [cat_nil_of (hc.1 s), List.length_nil]
    rw [this]
    exact hx κ
end Party
noncomputable def segW (q : Fin (K + 1) → Q) (x : Fin K → List Γ)
    (X : Option S → Fin (K + K) → Fin (K + K) → List Γ) : F :=
  ∏ p, partyW mu T q x p (fun s b => X s p b) (fun s b => X s b p)
noncomputable def segs (Γ S : Type) [Fintype Γ] [Fintype S] [DecidableEq S] (K T : ℕ) :
    Finset (Option S → Fin (K + K) → Fin (K + K) → List Γ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Fintype.piFinset fun _ => wordsLe Γ T
theorem mem_segs {K T : ℕ} {X : Option S → Fin (K + K) → Fin (K + K) → List Γ} :
    X ∈ segs Γ S K T ↔ ∀ s a b, (X s a b).length ≤ T := by
  simp [segs, mem_wordsLe]
variable {mu T}
theorem segW_ne_zero {q : Fin (K + 1) → Q} {x : Fin K → List Γ}
    {X : Option S → Fin (K + K) → Fin (K + K) → List Γ} (h : segW mu T q x X ≠ 0) :
    (∀ κ b, X none (Fin.castAdd K κ) b = []) ∧
    (∀ s κ b, X (some s) (Fin.natAdd K κ) b = []) ∧ (∀ s κ b, X s b (Fin.natAdd K κ) = []) ∧
    (∀ κ, cat (X none (Fin.natAdd K κ)) = x κ) ∧
    segW mu T q x X = ∏ κ : Fin K, blockW mu T (q κ.castSucc) (q κ.succ)
      (vec (fun s b => X s (Fin.castAdd K κ) b) fun s b => X s b (Fin.castAdd K κ)) := by
  classical
  have h0 : ∀ p, partyW mu T q x p (fun s b => X s p b) (fun s b => X s b p) ≠ 0 := fun p hp =>
    h (Finset.prod_eq_zero (Finset.mem_univ p) hp)
  have h1 : ∀ κ b, X none (Fin.castAdd K κ) b = [] := by
    intro κ
    have := h0 (Fin.castAdd K κ)
    rw [partyW_block] at this
    by_contra hc
    rw [if_neg hc] at this
    exact this rfl
  have h2 : ∀ κ, (∀ s b, X (some s) (Fin.natAdd K κ) b = []) ∧ (∀ s b, X s b (Fin.natAdd K κ) = []) ∧
      cat (X none (Fin.natAdd K κ)) = x κ := by
    intro κ
    have := h0 (Fin.natAdd K κ)
    rw [partyW_input] at this
    by_contra hc
    rw [if_neg hc] at this
    exact this rfl
  refine ⟨h1, fun s κ => (h2 κ).1 s, fun s κ => (h2 κ).2.1 s, fun κ => (h2 κ).2.2, ?_⟩
  rw [segW, Fin.prod_univ_add]
  have e1 : (∏ κ : Fin K, partyW mu T q x (Fin.natAdd K κ) (fun s b => X s (Fin.natAdd K κ) b)
      fun s b => X s b (Fin.natAdd K κ)) = 1 := by
    refine Finset.prod_eq_one fun κ _ => ?_
    rw [partyW_input, if_pos (h2 κ)]
  rw [e1, mul_one]
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [partyW_block, if_pos (h1 κ)]
open Classical in
theorem sum_segs (q : Fin (K + 1) → Q) {x : Fin K → List Γ} (hx : ∀ κ, (x κ).length ≤ T) (u : Unit → List Γ)
    (hu : cat x = u ()) :
    (∑ v ∈ Fintype.piFinset fun _ : Fin K => Fintype.piFinset fun _ : Ch S Unit => wordsLe Γ T,
      if (∀ s, cat (fun k => v k (.tp s false)) = cat fun k => v k (.tp s true)) ∧
        ∀ j, cat (fun k => v k (.inp j)) = u j then
      ∏ k, blockW mu T (q k.castSucc) (q k.succ) (v k) else 0) =
    ∑ X ∈ segs Γ S K T, if ∀ s, Stair (X s) then segW mu T q x X else 0 := by
  symm
  refine Finset.sum_bij_ne_zero (fun X _ _ => fun κ =>
    vec (fun s b => X s (Fin.castAdd K κ) b) fun s b => X s b (Fin.castAdd K κ)) ?_ ?_ ?_ ?_
  · intro X _ hne
    have hst : ∀ s, Stair (X s) := by
      by_contra hc
      rw [if_neg hc] at hne
      exact hne rfl
    rw [if_pos hst] at hne
    obtain ⟨-, -, -, -, e⟩ := segW_ne_zero hne
    rw [e] at hne
    rw [Fintype.mem_piFinset]
    intro κ
    rw [Fintype.mem_piFinset]
    exact blockW_ne_zero fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ κ) h0)
  · intro X _ hX X' _ hX' heq
    have hst : ∀ s, Stair (X s) := by
      by_contra hc
      rw [if_neg hc] at hX
      exact hX rfl
    have hst' : ∀ s, Stair (X' s) := by
      by_contra hc
      rw [if_neg hc] at hX'
      exact hX' rfl
    rw [if_pos hst] at hX
    rw [if_pos hst'] at hX'
    obtain ⟨a1, a2, a3, a4, -⟩ := segW_ne_zero hX
    obtain ⟨b1, b2, b3, b4, -⟩ := segW_ne_zero hX'
    funext s
    have hrow : ∀ p, cat (X s p) = cat (X' s p) := by
      intro p
      refine Fin.addCases (fun κ => ?_) (fun κ => ?_) p
      · cases s with
        | none => rw [cat_nil_of (a1 κ), cat_nil_of (b1 κ)]
        | some s => exact congrFun (congrFun heq κ) (.tp s false)
      · cases s with
        | none => rw [a4, b4]
        | some s => rw [cat_nil_of (a2 s κ), cat_nil_of (b2 s κ)]
    have hcol : ∀ p, cat (fun a => X s a p) = cat fun a => X' s a p := by
      intro p
      refine Fin.addCases (fun κ => ?_) (fun κ => ?_) p
      · cases s with
        | none => exact congrFun (congrFun heq κ) (.inp ())
        | some s => exact congrFun (congrFun heq κ) (.tp s true)
      · rw [cat_nil_of (a3 s κ), cat_nil_of (b3 s κ)]
    have r1 : IsRef (fun p => cat (X s p)) (fun p => cat fun a => X s a p) (X s) :=
      ⟨hst s, fun _ => rfl, fun _ => rfl⟩
    have r2 : IsRef (fun p => cat (X s p)) (fun p => cat fun a => X s a p) (X' s) :=
      ⟨hst' s, fun p => (hrow p).symm, fun p => (hcol p).symm⟩
    exact r1.unique r2
  · intro v hv hne
    have hm : (∀ s, cat (fun k => v k (.tp s false)) = cat fun k => v k (.tp s true)) ∧
        ∀ j, cat (fun k => v k (.inp j)) = u j := by
      by_contra hc
      rw [if_neg hc] at hne
      exact hne rfl
    rw [if_pos hm] at hne
    have hvT : ∀ κ z, (v κ z).length ≤ T := by
      intro κ z
      have := Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hv κ) z
      exact mem_wordsLe.1 this
    let W : Option S → Fin (K + K) → List Γ := fun s => match s with
      | none => Fin.addCases (motive := fun _ => List Γ) (fun _ => []) x
      | some s => Fin.addCases (motive := fun _ => List Γ) (fun κ => v κ (.tp s false)) fun _ => []
    let Rd : Option S → Fin (K + K) → List Γ := fun s => match s with
      | none => Fin.addCases (motive := fun _ => List Γ) (fun κ => v κ (.inp ())) fun _ => []
      | some s => Fin.addCases (motive := fun _ => List Γ) (fun κ => v κ (.tp s true)) fun _ => []
    have hW1 : ∀ κ, W none (Fin.castAdd K κ) = [] := fun κ => by simp only [W, Fin.addCases_left]
    have hW2 : ∀ κ, W none (Fin.natAdd K κ) = x κ := fun κ => by simp only [W, Fin.addCases_right]
    have hW3 : ∀ s κ, W (some s) (Fin.castAdd K κ) = v κ (.tp s false) := fun s κ => by
      simp only [W, Fin.addCases_left]
    have hW4 : ∀ s κ, W (some s) (Fin.natAdd K κ) = [] := fun s κ => by simp only [W, Fin.addCases_right]
    have hR1 : ∀ κ, Rd none (Fin.castAdd K κ) = v κ (.inp ()) := fun κ => by simp only [Rd, Fin.addCases_left]
    have hR2 : ∀ s κ, Rd s (Fin.natAdd K κ) = [] := by
      intro s κ
      cases s <;> simp only [Rd, Fin.addCases_right]
    have hR3 : ∀ s κ, Rd (some s) (Fin.castAdd K κ) = v κ (.tp s true) := fun s κ => by
      simp only [Rd, Fin.addCases_left]
    have hcat : ∀ s, cat (W s) = cat (Rd s) := by
      intro s
      rw [cat_add, cat_add]
      cases s with
      | none =>
        simp only [hW1, hW2, hR1, hR2]
        rw [cat_nil_of fun _ => rfl, hm.2 (), ← hu]
        simp
      | some s =>
        simp only [hW3, hW4, hR3, hR2]
        rw [hm.1 s]
    choose X hX using fun s => IsRef.exists (hcat s)
    have row : ∀ s p, cat (X s p) = W s p := fun s p => (hX s).row p
    have col : ∀ s p, cat (fun a => X s a p) = Rd s p := fun s p => (hX s).col p
    have c1 : ∀ κ b, X none (Fin.castAdd K κ) b = [] := fun κ => cat_eq_nil.1 ((row _ _).trans (hW1 κ))
    have c2 : ∀ s κ b, X (some s) (Fin.natAdd K κ) b = [] := fun s κ => cat_eq_nil.1 ((row _ _).trans (hW4 s κ))
    have c3 : ∀ s κ b, X s b (Fin.natAdd K κ) = [] := fun s κ => cat_eq_nil.1 ((col _ _).trans (hR2 s κ))
    have c4 : ∀ κ, cat (X none (Fin.natAdd K κ)) = x κ := fun κ => (row _ _).trans (hW2 κ)
    have hvec : ∀ κ, vec (fun s b => X s (Fin.castAdd K κ) b) (fun s b => X s b (Fin.castAdd K κ)) = v κ := by
      intro κ
      funext z
      cases z with
      | tp s b =>
        cases b with
        | false => exact (row (some s) _).trans (hW3 s κ)
        | true => exact (col (some s) _).trans (hR3 s κ)
      | inp j => exact (col none _).trans (hR1 κ)
    have hWX : segW mu T q x X = ∏ k, blockW mu T (q k.castSucc) (q k.succ) (v k) := by
      rw [segW, Fin.prod_univ_add]
      have e1 : (∏ κ : Fin K, partyW mu T q x (Fin.natAdd K κ) (fun s b => X s (Fin.natAdd K κ) b)
          fun s b => X s b (Fin.natAdd K κ)) = 1 := by
        refine Finset.prod_eq_one fun κ _ => ?_
        rw [partyW_input, if_pos ⟨fun s => c2 s κ, fun s => c3 s κ, c4 κ⟩]
      rw [e1, mul_one]
      refine Finset.prod_congr rfl fun κ _ => ?_
      rw [partyW_block, if_pos (c1 κ), hvec]
    refine ⟨X, ?_, ?_, ?_⟩
    · rw [mem_segs]
      intro s a b
      refine (length_le_cat (X s a) b).trans ?_
      rw [row]
      refine Fin.addCases (fun κ => ?_) (fun κ => ?_) a
      · cases s with
        | none => rw [hW1]; exact Nat.zero_le _
        | some s => rw [hW3]; exact hvT _ _
      · cases s with
        | none => rw [hW2]; exact hx κ
        | some s => rw [hW4]; exact Nat.zero_le _
    · rw [if_pos fun s => (hX s).stair, hWX]
      exact hne
    · funext κ
      exact hvec κ
  · intro X _ hne
    have hst : ∀ s, Stair (X s) := by
      by_contra hc
      rw [if_neg hc] at hne
      exact hne rfl
    rw [if_pos hst] at hne ⊢
    obtain ⟨a1, a2, a3, a4, e⟩ := segW_ne_zero hne
    rw [if_pos, e]
    have hcat : ∀ s, cat (fun p => cat (X s p)) = cat fun p => cat fun a => X s a p := fun s =>
      IsRef.cat_eq ⟨hst s, fun _ => rfl, fun _ => rfl⟩
    constructor
    · intro s
      have := hcat (some s)
      rw [cat_add, cat_add] at this
      simp only [fun κ => cat_nil_of (a2 s κ), fun κ => cat_nil_of (a3 (some s) κ)] at this
      exact List.append_cancel_right this
    · intro j
      have := hcat none
      rw [cat_add, cat_add] at this
      simp only [fun κ => cat_nil_of (a1 κ), fun κ => cat_nil_of (a3 none κ), a4] at this
      rw [cat_nil_of (K := K) (X := fun _ => ([] : List Γ)) fun _ => rfl, List.nil_append, List.append_nil] at this
      rw [hu] at this
      exact this.symm
end Nc.Cut
end

-- Nc.Cut.Codes
section
namespace Nc.Cut
open Finset
section Codes
variable {F : Type*} [CommRing F] {I : Type*} [Fintype I] {A B : I → Type*}
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] {Zg Zh : Type*} [Fintype Zg] [DecidableEq Zg] [Fintype Zh]
  [DecidableEq Zh] (ca : (i : I) → A i → Zg) (cb : (i : I) → B i → Zh)
variable {ca cb} (hca : Function.Injective fun p : Σ i, A i => ca p.1 p.2)
  (hcb : Function.Injective fun p : Σ i, B i => cb p.1 p.2)
include hca hcb
end Codes
section Strings
variable {I : Type} {lam : ℕ} (lab : I → Fin lam → Bool)
theorem sideString_succ {B : ℕ} (len : I → ℕ) (i : Fin (B + 1) → I) (g : ∀ k, Fin (len (i k)) → Bool) :
    sideString lab len i g = List.ofFn (lab (i 0)) ++ (List.ofFn (g 0) ++
      sideString lab len (fun k => i k.succ) fun k => g k.succ) := by
  simp [sideString, List.ofFn_succ]
theorem length_sideString {B : ℕ} (len : I → ℕ) (i : Fin B → I) (g : ∀ k, Fin (len (i k)) → Bool) :
    (sideString lab len i g).length = ∑ k, (lam + len (i k)) := by
  induction B with
  | zero => simp [sideString]
  | succ B ih =>
    rw [sideString_succ, List.length_append, List.length_append, ih, Fin.sum_univ_succ]
    simp [add_assoc]
variable {lab}
theorem sideString_inj (hlab : Function.Injective lab) {B : ℕ} (len : I → ℕ) {i i' : Fin B → I}
    {g : ∀ k, Fin (len (i k)) → Bool} {g' : ∀ k, Fin (len (i' k)) → Bool}
    (h : sideString lab len i g = sideString lab len i' g') : ∀ k, i k = i' k ∧ HEq (g k) (g' k) := by
  induction B with
  | zero => exact fun k => k.elim0
  | succ B ih =>
    rw [sideString_succ, sideString_succ] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    have e0 : i 0 = i' 0 := hlab (List.ofFn_injective h1)
    obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp [e0])
    have key : ∀ (a a' : I) (_ : a = a') (f : Fin (len a) → Bool) (f' : Fin (len a') → Bool),
        List.ofFn f = List.ofFn f' → HEq f f' := by
      rintro a _ rfl f f' hf
      exact heq_of_eq (List.ofFn_injective hf)
    intro k
    refine Fin.cases ⟨e0, key _ _ e0 _ _ h3⟩ (fun k => ih h4 k) k
theorem sideString_injective (hlab : Function.Injective lab) {B : ℕ} (len : I → ℕ) :
    Function.Injective fun p : Σ i : Fin B → I, ∀ k, Fin (len (i k)) → Bool =>
      sideString lab len p.1 p.2 := by
  rintro ⟨i, g⟩ ⟨i', g'⟩ h
  have h := sideString_inj hlab len h
  have e : i = i' := funext fun k => (h k).1
  subst e
  have : g = g' := funext fun k => eq_of_heq (h k).2
  rw [this]
theorem ucount_sideString_le {m B U ub : ℕ} {len : I → ℕ} (hlen : ∀ i, len i ≤ m) (hB : B * (m + lam) / ub + 1 ≤ U)
    (i : Fin B → I) (g : ∀ k, Fin (len (i k)) → Bool) : ucount ub (sideString lab len i g) ≤ U := by
  refine le_trans ?_ hB
  rw [ucount, length_sideString]
  refine Nat.add_le_add_right (Nat.div_le_div_right ?_) _
  calc ∑ k, (lam + len (i k)) ≤ ∑ _k : Fin B, (m + lam) :=
        Finset.sum_le_sum fun k _ => by have := hlen (i k); omega
    _ = B * (m + lam) := by simp
def codeWord (lab : I → Fin lam → Bool) (len : I → ℕ) (ub U : ℕ) {B : ℕ} (i : Fin B → I)
    (g : ∀ k, Fin (len (i k)) → Bool) : Fin U → UW ub := fun k => unitsOf ub (sideString lab len i g) k
theorem codeWord_injective (hlab : Function.Injective lab) {m B U ub : ℕ} (hub : 0 < ub) {len : I → ℕ}
    (hlen : ∀ i, len i ≤ m) (hB : B * (m + lam) / ub + 1 ≤ U) :
    Function.Injective fun p : Σ i : Fin B → I, ∀ k, Fin (len (i k)) → Bool =>
      codeWord lab len ub U p.1 p.2 := by
  intro p p' h
  apply sideString_injective hlab len
  apply unitsOf_inj hub
  intro k
  by_cases hk : k < U
  · exact congrFun h ⟨k, hk⟩
  · rw [unitsOf_eq_none.2, unitsOf_eq_none.2]
    · exact (ucount_sideString_le hlen hB _ _).trans (not_lt.1 hk)
    · exact (ucount_sideString_le hlen hB _ _).trans (not_lt.1 hk)
end Strings
end Nc.Cut
end

-- Nc.Cut.Groups
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {A U W G : Type*} [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U]
  [Fintype W] [DecidableEq W] [Fintype G] [DecidableEq G]
def cutUnits (h0 h1 : U → A) (grp : A → G) (Cur : Finset U) : Finset U :=
  Cur.filter fun id => grp (h0 id) ≠ grp (h1 id)
def GContents (h0 h1 : U → A) (e : W) (Seen : Finset U) (grp : A → G) (g : G) : Finset (A → U → W) :=
  univ.filter fun y => ∀ a id, ¬ (grp a = g ∧ id ∈ Seen ∧ Holds h0 h1 a id) → y a id = e
structure GAgree (h0 h1 : U → A) (grp : A → G) (g : G) (Cur : Finset U) (b : U → W) (y : A → U → W) : Prop where
  both : ∀ id ∈ Cur, grp (h0 id) = g → grp (h1 id) = g → y (h0 id) id = y (h1 id) id
  fst : ∀ id ∈ Cur, grp (h0 id) = g → grp (h1 id) ≠ g → y (h0 id) id = b id
  snd : ∀ id ∈ Cur, grp (h0 id) ≠ g → grp (h1 id) = g → y (h1 id) id = b id
theorem mem_contents_iff {h0 h1 : U → A} {e : W} {Seen : Finset U} {y : A → U → W} :
    y ∈ Contents h0 h1 e Seen ↔ ∀ a id, ¬ (id ∈ Seen ∧ Holds h0 h1 a id) → y a id = e := by
  simp [Contents]
theorem mem_common_iff {e : W} {New : Finset U} {z : U → W} :
    z ∈ Common e New ↔ ∀ id, id ∉ New → z id = e := by simp [Common]
theorem mem_gcontents_iff {h0 h1 : U → A} {e : W} {Seen : Finset U} {grp : A → G} {g : G} {y : A → U → W} :
    y ∈ GContents h0 h1 e Seen grp g ↔
      ∀ a id, ¬ (grp a = g ∧ id ∈ Seen ∧ Holds h0 h1 a id) → y a id = e := by
  simp [GContents]
open Classical in
noncomputable def groupVal (h0 h1 : U → A) (e : W) (Seen Cur : Finset U) (grp : A → G) (φ : A → (U → W) → F)
    (g : G) (b : U → W) : F :=
  ∑ y ∈ GContents h0 h1 e Seen grp g, if GAgree h0 h1 grp g Cur b y then
    ∏ a ∈ univ.filter (fun a => grp a = g), φ a (y a) else 0
theorem posVal_groups (h0 h1 : U → A) (e : W) (Seen Cur : Finset U) (grp : A → G) (φ : A → (U → W) → F) :
    posVal h0 h1 e Seen Cur (fun y => ∏ a, φ a (y a)) =
      ∑ b ∈ Common e (cutUnits h0 h1 grp Cur), ∏ g, groupVal h0 h1 e Seen Cur grp φ g b := by
  classical
  have hR : ∀ b, (∏ g, groupVal h0 h1 e Seen Cur grp φ g b) =
      ∑ p ∈ Fintype.piFinset fun g => GContents h0 h1 e Seen grp g,
        if ∀ g, GAgree h0 h1 grp g Cur b (p g) then ∏ a, φ a (p (grp a) a) else 0 := by
    intro b
    simp only [groupVal]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_ite_zero]
    simp only [Finset.mem_univ, true_imp_iff]
    congr 1
    rw [← Finset.prod_fiberwise univ grp]
    refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]
  simp only [hR]
  rw [← Finset.sum_product', ← Finset.sum_filter, posVal, ← Finset.sum_filter]
  refine Finset.sum_bij'
    (i := fun y _ => (fun id => if id ∈ cutUnits h0 h1 grp Cur then y (h0 id) id else e,
      fun g a id => if grp a = g then y a id else e))
    (j := fun q _ => fun a id => q.2 (grp a) a id) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, mem_contents_iff, mem_common_iff,
      mem_gcontents_iff] at hy ⊢
    refine ⟨⟨fun id hid => by simp [hid], fun g a id hn => ?_⟩, fun g => ⟨?_, ?_, ?_⟩⟩
    · by_cases h : grp a = g
      · simp only [h, if_true]
        exact hy.1 a id fun hh => hn ⟨h, hh⟩
      · simp [h]
    · intro id hid g1 g2
      simp [g1, g2, hy.2 id hid]
    · intro id hid g1 g2
      have : id ∈ cutUnits h0 h1 grp Cur := by
        simp only [cutUnits, Finset.mem_filter]
        exact ⟨hid, fun hh => g2 (hh ▸ g1)⟩
      simp [g1, this]
    · intro id hid g1 g2
      have : id ∈ cutUnits h0 h1 grp Cur := by
        simp only [cutUnits, Finset.mem_filter]
        exact ⟨hid, fun hh => g1 (hh ▸ g2)⟩
      simp [g2, this, hy.2 id hid]
  · rintro ⟨b, p⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, mem_contents_iff, mem_common_iff,
      mem_gcontents_iff] at hq ⊢
    refine ⟨fun a id hn => hq.1.2 _ _ _ fun hh => hn hh.2, fun id hid => ?_⟩
    show p (grp (h0 id)) (h0 id) id = p (grp (h1 id)) (h1 id) id
    by_cases h : grp (h0 id) = grp (h1 id)
    · rw [h]
      exact (hq.2 (grp (h1 id))).both id hid h rfl
    · rw [(hq.2 _).fst id hid rfl (Ne.symm h), (hq.2 _).snd id hid h rfl]
  · intro y hy
    funext a id
    simp
  · rintro ⟨b, p⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, mem_common_iff,
      mem_gcontents_iff] at hq ⊢
    ext1
    · funext id
      by_cases h : id ∈ cutUnits h0 h1 grp Cur
      · simp only [h, if_true]
        simp only [cutUnits, Finset.mem_filter] at h
        exact (hq.2 _).fst id h.1 rfl (Ne.symm h.2)
      · simp only [h, if_false]
        exact (hq.1.1 id h).symm
    · funext g a id
      by_cases h : grp a = g
      · subst h; simp
      · simp only [h, if_false]
        exact (hq.1.2 g a id fun hh => h hh.1).symm
  · intro y hy
    refine Finset.prod_congr rfl fun a _ => ?_
    simp
theorem posVal_move' {O : Type*} [Fintype O] (h0 h1 : U → A) (e : W) (Seen Cur Out : Finset U) (hOut : Out ⊆ Cur)
    (hCur : Cur ⊆ Seen) (New : O → Finset U) (hNew : ∀ o, Disjoint Seen (New o)) (E : (A → U → W) → F)
    (hE : ∀ o y z, E (ext h0 h1 (New o) y z) = E y) (C : O → (A → U → W) → F)
    (hC : ∀ y ∈ Contents h0 h1 e Seen, E y ≠ 0 → (if Agree h0 h1 Out y then (1 : F) else 0) =
      ∑ o, ∑ z ∈ Common e (New o), C o (ext h0 h1 (New o) y z)) :
    posVal h0 h1 e Seen Cur E =
      ∑ o, posVal h0 h1 e (Seen ∪ New o) ((Cur \ Out) ∪ New o) fun y => E y * C o y := by
  classical
  have h1' : ∀ o, posVal h0 h1 e (Seen ∪ New o) ((Cur \ Out) ∪ New o) (fun y => E y * C o y) =
      ∑ y ∈ Contents h0 h1 e Seen, if Agree h0 h1 (Cur \ Out) y then
        E y * ∑ z ∈ Common e (New o), C o (ext h0 h1 (New o) y z) else 0 := by
    intro o
    have e1 : ∀ y : A → U → W, (if Agree h0 h1 ((Cur \ Out) ∪ New o) y then E y * C o y else 0) =
        if Agree h0 h1 (New o) y then (if Agree h0 h1 (Cur \ Out) y then E y * C o y else 0) else 0 := by
      intro y
      have : Agree h0 h1 ((Cur \ Out) ∪ New o) y ↔ Agree h0 h1 (New o) y ∧ Agree h0 h1 (Cur \ Out) y := by
        simp only [Agree, Finset.mem_union]
        constructor
        · exact fun h => ⟨fun id hid => h id (Or.inr hid), fun id hid => h id (Or.inl hid)⟩
        · rintro ⟨ha, hb⟩ id (hid | hid)
          · exact hb id hid
          · exact ha id hid
      by_cases ha : Agree h0 h1 (New o) y <;> by_cases hb : Agree h0 h1 (Cur \ Out) y <;>
        simp [this, ha, hb]
    rw [posVal, Finset.sum_congr rfl fun y _ => e1 y, sum_contents_union h0 h1 e Seen (New o) (hNew o)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hne : ∀ id, id ∈ Seen → id ∉ New o := fun id h => Finset.disjoint_left.1 (hNew o) h
    have e2 : ∀ z, Agree h0 h1 (Cur \ Out) (ext h0 h1 (New o) y z) ↔ Agree h0 h1 (Cur \ Out) y := by
      intro z
      simp only [Agree]
      refine forall₂_congr fun id hid => ?_
      have := hne id (hCur (Finset.mem_sdiff.1 hid).1)
      rw [ext_of_not this, ext_of_not this]
    have e3 : ∀ z, E (ext h0 h1 (New o) y z) = E y := fun z => hE o y z
    simp only [e2, e3]
    split_ifs
    · rw [Finset.mul_sum]
    · simp
  simp only [h1']
  rw [Finset.sum_comm, posVal]
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases hE0 : E y = 0
  · simp [hE0]
  by_cases hb : Agree h0 h1 (Cur \ Out) y
  · simp only [hb, if_true]
    rw [← Finset.mul_sum, ← hC y hy hE0]
    have : Agree h0 h1 Cur y ↔ Agree h0 h1 Out y := by
      constructor
      · exact fun h id hid => h id (hOut hid)
      · intro h id hid
        by_cases ho : id ∈ Out
        · exact h id ho
        · exact hb id (Finset.mem_sdiff.2 ⟨hid, ho⟩)
    by_cases ho : Agree h0 h1 Out y <;> simp [this, ho]
  · have : ¬ Agree h0 h1 Cur y := fun h => hb fun id hid => h id (Finset.mem_sdiff.1 hid).1
    simp [hb, this]
end Nc
end

-- Nc.Cut.StartB
section
namespace Nc.Cut
open Finset
theorem ite_sum {ι M : Type*} [AddCommMonoid M] (c : Prop) [Decidable c] (s : Finset ι) (f : ι → M) :
    (if c then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, if c then f i else 0 := by
  split_ifs <;> simp
theorem ite_ite_zero {M : Type*} [Zero M] (c d : Prop) [Decidable c] [Decidable d] (a : M) :
    (if c then (if d then a else 0) else 0) = if c ∧ d then a else 0 := by
  by_cases hc : c <;> simp [hc]
variable {F : Type} [CommRing F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q] {K U0 E U1 : ℕ} {mu : Letter S Unit Γ → Matrix Q Q F} {T : ℕ} {ub : ℕ} {c : ℕ}
  {cb : Option Γ → Fin c → Bool}
end Nc.Cut
end

-- Nc.Plus.UnitBits
section
namespace Nc
def uwBits {ub : ℕ} : UW ub → List Bool
  | none => []
  | some w => List.ofFn w
end Nc
end

-- Nc.G.Defs
section
namespace Nc.G
open Finset
structure Law (F : Type) [CommRing F] where
  Ro : Type
  Sl : Type
  Cn : Type
  I : Type
  [fRo : Fintype Ro]
  [dRo : DecidableEq Ro]
  [fSl : Fintype Sl]
  [dSl : DecidableEq Sl]
  [fCn : Fintype Cn]
  [dCn : DecidableEq Cn]
  [fI : Fintype I]
  [dI : DecidableEq I]
  a : Sl → Ro
  b : Sl → Ro
  ab : ∀ e, a e ≠ b e
  c : Cn → Ro
  d : Cn → Ro
  cd : ∀ ν, c ν ≠ d ν
  lam : ℕ
  lab : I → Fin lam → Bool
  lab_inj : Function.Injective lab
  len : I → Cn → ℕ
  tab : (p : Ro) → (i : I) → ({e // a e = p ∨ b e = p} → Bool) →
    ((ν : {ν // c ν = p ∨ d ν = p}) → Fin (len i ν) → Bool) → F
  law : ∀ X : Ro → Sl → Bool, (if ∀ e, X (a e) e = X (b e) e then (1 : F) else 0) =
    ∑ i, ∑ g : ∀ ν, Fin (len i ν) → Bool, ∏ p, tab p i (fun e => X p e) (fun ν => g ν)
  conn : ∀ ι : Ro → I, (∀ ν, ι (c ν) = ι (d ν)) → ∀ p q, ι p = ι q
instance Law.inst_fRo {A : Type} [CommRing A] (t : Law A) : Fintype t.Ro := t.fRo
instance Law.inst_dRo {A : Type} [CommRing A] (t : Law A) : DecidableEq t.Ro := t.dRo
instance Law.inst_fSl {A : Type} [CommRing A] (t : Law A) : Fintype t.Sl := t.fSl
instance Law.inst_dSl {A : Type} [CommRing A] (t : Law A) : DecidableEq t.Sl := t.dSl
instance Law.inst_fCn {A : Type} [CommRing A] (t : Law A) : Fintype t.Cn := t.fCn
instance Law.inst_dCn {A : Type} [CommRing A] (t : Law A) : DecidableEq t.Cn := t.dCn
instance Law.inst_fI {A : Type} [CommRing A] (t : Law A) : Fintype t.I := t.fI
instance Law.inst_dI {A : Type} [CommRing A] (t : Law A) : DecidableEq t.I := t.dI
namespace Law
variable {F : Type} [CommRing F] (L : Law F)
abbrev SlAt (p : L.Ro) := {e : L.Sl // L.a e = p ∨ L.b e = p}
abbrev CnAt (p : L.Ro) := {ν : L.Cn // L.c ν = p ∨ L.d ν = p}
def slEnd (e : L.Sl) (d : Bool) : L.Ro := if d then L.b e else L.a e
def cnEnd (ν : L.Cn) (d : Bool) : L.Ro := if d then L.d ν else L.c ν
end Law
structure Sys (F : Type) [CommRing F] (A E : ℕ) where
  kind : Fin E → Law F
  part : ∀ x, (kind x).Ro → Fin A
  inj : ∀ x, Function.Injective (part x)
namespace Sys
variable {F : Type} [CommRing F] {A E : ℕ} (M : Sys F A E)
abbrev R := Σ x, (M.kind x).Ro
abbrev Z := Σ x, (M.kind x).Sl
abbrev N := Σ x, (M.kind x).Cn
def rp (r : M.R) : Fin A := M.part r.1 r.2
def zr (z : M.Z) (d : Bool) : M.R := ⟨z.1, (M.kind z.1).slEnd z.2 d⟩
def nr (ν : M.N) (d : Bool) : M.R := ⟨ν.1, (M.kind ν.1).cnEnd ν.2 d⟩
def zp (z : M.Z) (d : Bool) : Fin A := M.rp (M.zr z d)
def np (ν : M.N) (d : Bool) : Fin A := M.rp (M.nr ν d)
end Sys
inductive Uid (A U0 : ℕ) (N : Type) (U1 : ℕ) where
  | init (a b : Fin A) (k : Fin U0)
  | new (ν : N) (k : Fin U1)
  deriving DecidableEq, Fintype
variable {F : Type} [CommRing F] {A A' E U0 U1 : ℕ} {N : Type} [Fintype N] [DecidableEq N]
def cparty (np : N → Bool → Fin (A + A')) : Uid A U0 N U1 → Bool → Fin (A + A')
  | .init a b _, d => Fin.castAdd A' (if d then b else a)
  | .new ν _, d => np ν d
def hold0 (np : N → Bool → Fin (A + A')) (id : Uid A U0 N U1) : Fin (A + A') := cparty np id false
def hold1 (np : N → Bool → Fin (A + A')) (id : Uid A U0 N U1) : Fin (A + A') := cparty np id true
noncomputable def allIds (A U0 : ℕ) (N : Type) [Fintype N] [DecidableEq N] (U1 : ℕ) : List (Uid A U0 N U1) :=
  (univ : Finset (Uid A U0 N U1)).toList
def unum : Uid A U0 N U1 → ℕ
  | .init _ _ k => k
  | .new _ k => k
def ucnt (n : Fin A → Fin A → Fin (U0 + 1)) (o : N → Fin U1) : Uid A U0 N U1 → ℕ
  | .init a b _ => n a b
  | .new ν _ => (o ν).1 + 1
def seen0 (n : Fin A → Fin A → Fin (U0 + 1)) : Finset (Uid A U0 N U1) :=
  univ.filter fun id => (match id with
    | .init a b k => decide (k.1 < (n a b).1)
    | .new _ _ => false) = true
section Moves
variable (M : Sys F (A + A') E) {ub : ℕ}
def newUnits (x : Fin E) (o : M.N → Fin U1) : Finset (Uid A U0 M.N U1) :=
  univ.filter fun id => (match id with
    | .init _ _ _ => false
    | .new ν k => decide (ν.1 = x ∧ k ≤ o ν)) = true
def slotBits (t : ℕ) (ids : List (Uid A U0 N U1)) (y : Uid A U0 N U1 → UW ub) : List Bool :=
  (ids.flatMap fun id => uwBits (y id)) ++ List.replicate ((t - ids.length) * ub) false
def chString {I : Type} {lam B : ℕ} (lb : I → Fin lam → Bool) (len : I → ℕ) (i : Fin B → I)
    (g : ∀ k, Fin (len (i k)) → Bool) : List Bool :=
  (List.ofFn fun k => List.ofFn (lb (i k)) ++ List.ofFn (g k)).flatten
def ChOk (ν : N) (J : ℕ) (str : List Bool) (y : Uid A U0 N U1 → UW ub) : Prop :=
  ucount ub str = J + 1 ∧ ∀ k : Fin U1, y (.new ν k) = unitsOf ub str k
open Classical in
noncomputable def role (x : Fin E) (p : (M.kind x).Ro) (t : ℕ)
    (ids : (M.kind x).SlAt p → List (Uid A U0 M.N U1)) (o : M.N → Fin U1)
    (y : Uid A U0 M.N U1 → UW ub) : F :=
  if ∀ e, ∀ id ∈ ids e, y id ≠ none then
    ∑ i : Fin (t * ub) → (M.kind x).I,
      ∑ g : ∀ k, ∀ ν : (M.kind x).CnAt p, Fin ((M.kind x).len (i k) ν) → Bool,
        if ∀ ν : (M.kind x).CnAt p, ChOk ⟨x, ν.1⟩ (o ⟨x, ν.1⟩).1
          (chString (M.kind x).lab (fun j => (M.kind x).len j ν) i fun k => g k ν) y
        then ∏ k : Fin (t * ub), (M.kind x).tab p (i k) (fun e => (slotBits t (ids e) y).getD k false) (g k) else 0
  else 0
end Moves
section Plans
variable (M : Sys F (A + A') E)
structure Plan (M : Sys F (A + A') E) (U0 U1 : ℕ) where
  cons : (Fin A → Fin A → Fin (U0 + 1)) → (M.N → Fin U1) → M.Z → Finset (Uid A U0 M.N U1)
  num : (Fin A → Fin A → Fin (U0 + 1)) → (M.N → Fin U1) → Fin E → ℕ
  good : (Fin A → Fin A → Fin (U0 + 1)) → (M.N → Fin U1) → Fin E → Prop
namespace Plan
variable {M} (P : Plan M U0 U1) (n : Fin A → Fin A → Fin (U0 + 1)) (o : M.N → Fin U1)
def seenAt (n : Fin A → Fin A → Fin (U0 + 1)) (o : M.N → Fin U1) (x : ℕ) : Finset (Uid A U0 M.N U1) :=
  seen0 n ∪ (univ.filter fun x' : Fin E => x'.1 < x).biUnion fun x' => newUnits M x' o
def used (x : ℕ) : Finset (Uid A U0 M.N U1) :=
  (univ.filter fun z : M.Z => z.1.1 < x).biUnion fun z => P.cons n o z
def cur (x : ℕ) : Finset (Uid A U0 M.N U1) := seenAt n o x \ P.used n o x
def Poss (ub : ℕ) (x : Fin E) : Prop := ∃ ι : Fin (P.num n o x * ub) → (M.kind x).I, ∀ ν : (M.kind x).Cn,
  (o ⟨x, ν⟩).1 = (∑ k, ((M.kind x).lam + (M.kind x).len (ι k) ν)) / ub
structure Ok (cap : ℕ) : Prop where
  causal : ∀ n o o' z, (∀ ν : M.N, ν.1 < z.1 → o ν = o' ν) → P.cons n o z = P.cons n o' z
  causal' : ∀ n o o' x, (∀ ν : M.N, ν.1 < x → o ν = o' ν) → P.num n o x = P.num n o' x
  causal'' : ∀ n o o' x, (∀ ν : M.N, ν.1 ≤ x → o ν = o' ν) → (P.good n o x ↔ P.good n o' x)
  sub : ∀ n o z, P.cons n o z ⊆ P.cur n o z.1
  hold : ∀ n o z, ∀ id ∈ P.cons n o z,
    (hold0 M.np id = M.zp z false ∧ hold1 M.np id = M.zp z true) ∨
    (hold1 M.np id = M.zp z false ∧ hold0 M.np id = M.zp z true)
  disj : ∀ n o (x : Fin E) e e', e ≠ e' → Disjoint (P.cons n o ⟨x, e⟩) (P.cons n o ⟨x, e'⟩)
  card : ∀ n o z, (P.cons n o z).card ≤ P.num n o z.1
  cap : ∀ n o x, P.num n o x ≤ cap
noncomputable def ids (z : M.Z) : List (Uid A U0 M.N U1) :=
  (allIds A U0 M.N U1).filter fun id => id ∈ P.cons n o z
end Plan
variable {M} {ub : ℕ}
noncomputable def roleAt (P : Plan M U0 U1) (n : Fin A → Fin A → Fin (U0 + 1)) (o : M.N → Fin U1) (r : M.R)
    (y : Uid A U0 M.N U1 → UW ub) : F :=
  role M r.1 r.2 (P.num n o r.1) (fun e => P.ids n o ⟨r.1, e.1⟩) o y
noncomputable def partyTab (P : Plan M U0 U1) (n : Fin A → Fin A → Fin (U0 + 1)) (o : M.N → Fin U1)
    (init : (Uid A U0 M.N U1 → UW ub) → F) (a : Fin (A + A')) (y : Uid A U0 M.N U1 → UW ub) : F :=
  init y * ∏ r : M.R, if M.rp r = a then roleAt P n o r y else 1
end Plans
section Start
variable {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
  {K c ub : ℕ} (mu : Letter S Unit Γ → Matrix Q Q F) (T : ℕ) (cb : Option Γ → Fin c → Bool)
open Classical in
noncomputable def tabInit (q : Fin (K + 1) → Q) (x : Fin K → List Γ) (ρ : Option S → Cut.RowData (K + K))
    (n : Fin (K + K) → Fin (K + K) → ℕ) (p : Fin (K + K)) (y : Uid (K + K) U0 N U1 → UW ub) : F :=
  ∑ R ∈ Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin (K + K) => wordsLe Γ T,
    ∑ C ∈ Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin (K + K) => wordsLe Γ T,
      if (∀ s, Cut.RowOk (ρ s) (R s)) ∧ (∀ b, ucount ub (Cut.strOf cb fun s => R s b) = n p b ∧
          ∀ k : Fin U0, y (.init p b k) = unitsOf ub (Cut.strOf cb fun s => R s b) k) ∧
        (∀ b, ucount ub (Cut.strOf cb fun s => C s b) = n b p ∧
          ∀ k : Fin U0, y (.init b p k) = unitsOf ub (Cut.strOf cb fun s => C s b) k)
      then Cut.partyW mu T q x p R C else 0
noncomputable def tabFinal {M : Sys F (K + K + A') E}
    (P : Plan M U0 U1) (q : Fin (K + 1) → Q) (x : Fin K → List Γ)
    (ρ : Option S → Fin (K + K) → Cut.RowData (K + K)) (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1))
    (o : M.N → Fin U1) (p : Fin (K + K + A')) : (Uid (K + K) U0 M.N U1 → UW ub) → F :=
  Fin.addCases (motive := fun _ => (Uid (K + K) U0 M.N U1 → UW ub) → F)
    (fun p => partyTab P n o (tabInit mu T cb q x (fun s => ρ s p) (fun a b => (n a b).1) p) (Fin.castAdd A' p))
    (fun e => partyTab P n o (fun _ => 1) (Fin.natAdd (K + K) e)) p
noncomputable def grpVal {G : Type} [DecidableEq G] {M : Sys F (K + K + A') E}
    (P : Plan M U0 U1) (q : Fin (K + 1) → Q) (x : Fin K → List Γ)
    (ρ : Option S → Fin (K + K) → Cut.RowData (K + K)) (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1))
    (o : M.N → Fin U1) (grp : Fin (K + K + A') → G) (g : G) (b : Uid (K + K) U0 M.N U1 → UW ub) : F :=
  groupVal (hold0 M.np) (hold1 M.np) none (Plan.seenAt n o E) (P.cur n o E) grp
    (tabFinal mu T cb P q x ρ n o) g b
end Start
end Nc.G
end

-- Nc.Tow.Load
section
namespace Nc.Tow
open Finset
variable {h b D J r : ℕ} (T : Tower h b D J r)
namespace Tower
def be {j : ℕ} (i : Fin h) (n : T.Ed j → ℕ) (c : T.X j) : ℕ :=
  ∑ e, if T.ty e = i ∧ (T.e0 e = c ∨ T.e1 e = c) then n e else 0
def nEnd {j : ℕ} (i : Fin h) (n : T.Ed j → ℕ) (ω : T.V (j + 1) i) (q : Sym2 T.Fl) : ℕ :=
  ∑ c : T.X j, if T.πV (T.vx i c) = ω ∧ s(T.co i (T.host i (T.vx i c)), T.co i c) = q then T.be i n c else 0
noncomputable def NN2 (n : Sym2 T.Fl → ℕ) : ℝ :=
  ((b : ℝ) * (b - 1) / 2) * ∑ q : Sym2 T.Fl, if q.IsDiag then 0 else (n q : ℝ) ^ 2
noncomputable def kap {j : ℕ} (n : T.Ed j → ℕ) : ℝ :=
  √((r : ℝ) * Fintype.card (T.X j) / 2 * ∑ e, (n e : ℝ) ^ 2)
variable {T}
theorem kap_nonneg {j : ℕ} (n : T.Ed j → ℕ) : 0 ≤ T.kap n := Real.sqrt_nonneg _
theorem kap_sq {j : ℕ} (n : T.Ed j → ℕ) :
    T.kap n ^ 2 = (r : ℝ) * Fintype.card (T.X j) / 2 * ∑ e, (n e : ℝ) ^ 2 :=
  Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => sq_nonneg _))
theorem card_V {j : ℕ} (hj : j ≤ J) (i : Fin h) : Fintype.card (T.V j i) * b = Fintype.card (T.X j) := by
  rw [Fintype.card_of_bijective (T.vx_co hj i), Fintype.card_prod, T.card_fl]
theorem sq_sum_le {κ : Type*} (s : Finset κ) (f : κ → ℝ) {k : ℕ} (hk : s.card ≤ k) :
    (∑ x ∈ s, f x) ^ 2 ≤ k * ∑ x ∈ s, f x ^ 2 := by
  refine (sq_sum_le_card_mul_sum_sq (s := s) (f := f)).trans ?_
  refine mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (Finset.sum_nonneg fun x _ => sq_nonneg _)
section Stage
variable {j : ℕ} {i : Fin h} {n : T.Ed j → ℕ}
theorem mid_le (hj : j < J) {n' : T.Ed (j + 1) → ℕ}
    (hmid : ∀ e', T.ty e' = i → n' e' ≤ ∑ e ∈ univ.filter (fun e => T.πE e = e'), n e) :
    ∑ e' ∈ univ.filter (fun e' => T.ty e' = i), (n' e' : ℝ) ^ 2 ≤
      D * ∑ e ∈ univ.filter (fun e => T.ty e = i), (n e : ℝ) ^ 2 := by
  have h1 : ∀ e' ∈ univ.filter (fun e' : T.Ed (j + 1) => T.ty e' = i), (n' e' : ℝ) ^ 2 ≤
      D * ∑ e ∈ univ.filter (fun e => T.πE e = e'), (n e : ℝ) ^ 2 := by
    intro e' he'
    have h2 := hmid e' (mem_filter.1 he').2
    have h3 : (n' e' : ℝ) ≤ ∑ e ∈ univ.filter (fun e => T.πE e = e'), (n e : ℝ) := by exact_mod_cast h2
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2).trans ?_
    exact sq_sum_le _ _ (T.fibre hj e')
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg _)
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun e : T.Ed j => T.ty e = i)
    (t := univ.filter fun e' : T.Ed (j + 1) => T.ty e' = i) (g := T.πE) (f := fun e => (n e : ℝ) ^ 2)]
  · refine Finset.sum_congr rfl fun e' he' => Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hh
      refine ⟨?_, hh⟩
      rw [← T.π_ty hj e, hh]
      exact (mem_filter.1 he').2
    · exact fun hh => hh.2
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    rw [T.π_ty hj e, he]
theorem sum_be_sq (hj : j ≤ J) : ∑ c, (T.be i n c : ℝ) ^ 2 ≤
    2 * r * ∑ e ∈ univ.filter (fun e => T.ty e = i), (n e : ℝ) ^ 2 := by
  have h1 : ∀ c, (T.be i n c : ℝ) ^ 2 ≤
      r * ∑ e, if T.ty e = i ∧ (T.e0 e = c ∨ T.e1 e = c) then (n e : ℝ) ^ 2 else 0 := by
    intro c
    have e1 : (T.be i n c : ℝ) = ∑ e ∈ univ.filter (fun e => T.ty e = i ∧ (T.e0 e = c ∨ T.e1 e = c)), (n e : ℝ) := by
      unfold be
      rw [Finset.sum_filter]
      push_cast
      rfl
    rw [e1, ← Finset.sum_filter]
    exact sq_sum_le _ _ (T.deg j hj c i)
  refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ e : T.Ed j, (∑ c, if T.ty e = i ∧ (T.e0 e = c ∨ T.e1 e = c) then (n e : ℝ) ^ 2 else 0) =
      if T.ty e = i then 2 * (n e : ℝ) ^ 2 else 0 := by
    intro e
    by_cases ht : T.ty e = i
    · rw [if_pos ht]
      have h3 : ∀ c, (if T.ty e = i ∧ (T.e0 e = c ∨ T.e1 e = c) then (n e : ℝ) ^ 2 else 0) =
          (if T.e0 e = c then (n e : ℝ) ^ 2 else 0) + if T.e1 e = c then (n e : ℝ) ^ 2 else 0 := by
        intro c
        have hne := T.e_ne e
        by_cases h0 : T.e0 e = c
        · have h1 : ¬ T.e1 e = c := fun hh => hne (h0.trans hh.symm)
          simp [ht, h0, h1]
        · by_cases h1 : T.e1 e = c <;> simp [ht, h0, h1]
      rw [Finset.sum_congr rfl fun c _ => h3 c, Finset.sum_add_distrib]
      simp
      ring
    · rw [if_neg ht]
      exact Finset.sum_eq_zero fun c _ => if_neg fun hh => ht hh.1
  rw [Finset.sum_congr rfl fun e _ => h2 e, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
  split_ifs <;> ring
theorem card_two (hj : j < J) (ω : T.V (j + 1) i) (q : Sym2 T.Fl) :
    (univ.filter fun c : T.X j => T.πV (T.vx i c) = ω ∧
      s(T.co i (T.host i (T.vx i c)), T.co i c) = q).card ≤ 2 := by
  induction q using Sym2.inductionOn with
  | _ f f' =>
    have h1 : (univ.filter fun c : T.X j => T.πV (T.vx i c) = ω ∧
        s(T.co i (T.host i (T.vx i c)), T.co i c) = s(f, f')).card ≤ ({(f, f'), (f', f)} : Finset (T.Fl × T.Fl)).card := by
      refine card_le_card_of_injOn (fun c => (T.co i (T.host i (T.vx i c)), T.co i c)) ?_ ?_
      · intro c hc
        have := (mem_filter.1 (mem_coe.1 hc)).2.2
        rw [Sym2.eq_iff] at this
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
        exact this
      · intro c hc c' hc' heq
        simp only [Prod.mk.injEq] at heq
        have hv := (mem_filter.1 (mem_coe.1 hc)).2.1
        have hv' := (mem_filter.1 (mem_coe.1 hc')).2.1
        have hh : T.host i (T.vx i c) = T.host i (T.vx i c') := by
          apply (T.vx_co (Nat.succ_le_of_lt hj) i).1
          simp only [Prod.mk.injEq]
          refine ⟨?_, heq.1⟩
          rw [T.host_vx hj, T.host_vx hj, hv, hv']
        have hvx := T.host_inj hj i hh
        apply (T.vx_co hj.le i).1
        simp only [Prod.mk.injEq]
        exact ⟨hvx, heq.2⟩
    exact h1.trans card_le_two
theorem sum_end_sq (hj : j < J) :
    ∑ ω, ∑ q : Sym2 T.Fl, (T.nEnd i n ω q : ℝ) ^ 2 ≤ 2 * ∑ c, (T.be i n c : ℝ) ^ 2 := by
  have h1 : ∀ ω q, (T.nEnd i n ω q : ℝ) ^ 2 ≤ 2 * ∑ c : T.X j, if T.πV (T.vx i c) = ω ∧
      s(T.co i (T.host i (T.vx i c)), T.co i c) = q then (T.be i n c : ℝ) ^ 2 else 0 := by
    intro ω q
    have e1 : (T.nEnd i n ω q : ℝ) = ∑ c ∈ univ.filter (fun c : T.X j => T.πV (T.vx i c) = ω ∧
        s(T.co i (T.host i (T.vx i c)), T.co i c) = q), (T.be i n c : ℝ) := by
      unfold nEnd
      rw [Finset.sum_filter]
      push_cast
      rfl
    rw [e1, ← Finset.sum_filter]
    have := sq_sum_le _ (fun c => (T.be i n c : ℝ)) (card_two (T := T) hj ω q)
    exact_mod_cast this
  refine (Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun q _ => h1 ω q).trans ?_
  simp only [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num)
  have e2 : ∀ ω, (∑ q : Sym2 T.Fl, ∑ c : T.X j, if T.πV (T.vx i c) = ω ∧
      s(T.co i (T.host i (T.vx i c)), T.co i c) = q then (T.be i n c : ℝ) ^ 2 else 0) =
      ∑ c : T.X j, if T.πV (T.vx i c) = ω then (T.be i n c : ℝ) ^ 2 else 0 := by
    intro ω
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hω : T.πV (T.vx i c) = ω
    · simp [hω]
    · simp [hω]
  rw [Finset.sum_congr rfl fun ω _ => e2 ω, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp
end Stage
theorem minkowski {κ : Type*} [Fintype κ] (f : κ → ℝ) (hf : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 ≤ a) :
    √(∑ x, (f x + a) ^ 2) ≤ √(∑ x, f x ^ 2) + √(Fintype.card κ) * a := by
  have h1 : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hc : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hcs : ∑ x, f x ≤ √(Fintype.card κ) * √(∑ x, f x ^ 2) := by
    rw [← Real.sqrt_mul hc]
    apply Real.le_sqrt_of_sq_le
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset κ)) (f := f)
    rwa [card_univ] at this
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have e1 : ∑ x, (f x + a) ^ 2 = ∑ x, f x ^ 2 + 2 * a * ∑ x, f x + Fintype.card κ * a ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_const, card_univ, nsmul_eq_mul]
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : (√(∑ x, f x ^ 2) + √(Fintype.card κ) * a) ^ 2 =
      ∑ x, f x ^ 2 + 2 * a * (√(Fintype.card κ) * √(∑ x, f x ^ 2)) + Fintype.card κ * a ^ 2 := by
    rw [add_sq, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt hc]
    ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hcs (by linarith : 0 ≤ 2 * a)
  linarith
theorem alg {C N y k : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (hy : 0 ≤ y) (hk : k ^ 2 ≤ N ^ 2 + C * (√8 * N + y) ^ 2) :
    k ≤ √(1 + 8 * C) * N + √C * y := by
  have hS0 : 0 ≤ √(1 + 8 * C) := Real.sqrt_nonneg _
  have hS2 : √(1 + 8 * C) ^ 2 = 1 + 8 * C := Real.sq_sqrt (by linarith)
  have hc0 : 0 ≤ √C := Real.sqrt_nonneg _
  have hc2 : √C ^ 2 = C := Real.sq_sqrt hC
  have h82 : (√8 : ℝ) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hcross : √C * √8 ≤ √(1 + 8 * C) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, hc2, h82]
    linarith
  generalize √(1 + 8 * C) = S at *
  generalize hs : √C = s at *
  generalize (√8 : ℝ) = e at *
  have h0 : 0 ≤ S * N + s * y := by positivity
  refine (abs_le_of_sq_le_sq' ?_ h0).2
  refine hk.trans ?_
  have e1 : C * (e * N + y) ^ 2 = 8 * C * N ^ 2 + 2 * (s * (s * e) * (N * y)) + C * y ^ 2 := by
    have : C * (e * N + y) ^ 2 = e ^ 2 * C * N ^ 2 + 2 * (C * e * (N * y)) + C * y ^ 2 := by ring
    rw [this, h82, ← hc2]
    ring
  have e2 : (S * N + s * y) ^ 2 = (1 + 8 * C) * N ^ 2 + 2 * (s * S * (N * y)) + C * y ^ 2 := by
    have : (S * N + s * y) ^ 2 = S ^ 2 * N ^ 2 + 2 * (s * S * (N * y)) + s ^ 2 * y ^ 2 := by ring
    rw [this, hS2, hc2]
  have h1 : s * (s * e) ≤ s * S := mul_le_mul_of_nonneg_left hcross hc0
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hN hy)
  rw [e1, e2]
  linarith
theorem NN2_nonneg (hb : 0 < b) (m : Sym2 T.Fl → ℕ) : 0 ≤ T.NN2 m := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  unfold NN2
  refine mul_nonneg ?_ (Finset.sum_nonneg fun q _ => ?_)
  · have : (0 : ℝ) ≤ b - 1 := by linarith
    positivity
  · split_ifs
    · exact le_rfl
    · exact sq_nonneg _
theorem end_norm {j : ℕ} (hj : j < J) (hb : 0 < b) (hbD : b ≤ 2 * D) {i : Fin h} {n : T.Ed j → ℕ} :
    (Fintype.card (T.X (j + 1)) : ℝ) / b * ∑ ω, √(T.NN2 (T.nEnd i n ω)) ^ 2 ≤
      8 * ((r : ℝ) * Fintype.card (T.X j) / 2 * ∑ e ∈ univ.filter (fun e => T.ty e = i), (n e : ℝ) ^ 2) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hDb : (b : ℝ) ≤ 2 * D := by exact_mod_cast hbD
  have hcX : (Fintype.card (T.X j) : ℝ) = D * Fintype.card (T.X (j + 1)) := by exact_mod_cast T.card_X j hj
  rw [hcX]
  have h6 := sum_end_sq (T := T) (n := n) (i := i) hj
  have h7 := sum_be_sq (T := T) (n := n) (i := i) hj.le
  set Pn : ℝ := ∑ e ∈ univ.filter (fun e => T.ty e = i), (n e : ℝ) ^ 2 with hP
  have hP0 : 0 ≤ Pn := Finset.sum_nonneg fun e _ => sq_nonneg _
  set x : ℝ := (Fintype.card (T.X (j + 1)) : ℝ) with hx
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have h1 : ∀ ω, √(T.NN2 (T.nEnd i n ω)) ^ 2 ≤ (b : ℝ) ^ 2 / 2 * ∑ q : Sym2 T.Fl, (T.nEnd i n ω q : ℝ) ^ 2 := by
    intro ω
    rw [Real.sq_sqrt (NN2_nonneg hb _)]
    unfold NN2
    have h2 : (∑ q : Sym2 T.Fl, if q.IsDiag then (0 : ℝ) else (T.nEnd i n ω q : ℝ) ^ 2) ≤
        ∑ q : Sym2 T.Fl, (T.nEnd i n ω q : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun q _ => ?_
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    have h3 : (0 : ℝ) ≤ ∑ q : Sym2 T.Fl, (T.nEnd i n ω q : ℝ) ^ 2 := Finset.sum_nonneg fun q _ => sq_nonneg _
    have h4 : (b : ℝ) * (b - 1) / 2 ≤ (b : ℝ) ^ 2 / 2 := by nlinarith
    have h5 : (0 : ℝ) ≤ (b : ℝ) * (b - 1) / 2 := by
      have : (0 : ℝ) ≤ b - 1 := by linarith
      positivity
    calc _ ≤ (b : ℝ) * (b - 1) / 2 * ∑ q : Sym2 T.Fl, (T.nEnd i n ω q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 h5
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 h3
  have hrP : (0 : ℝ) ≤ r * x * Pn := by positivity
  calc x / b * ∑ ω, √(T.NN2 (T.nEnd i n ω)) ^ 2 ≤
      x / b * ∑ ω, (b : ℝ) ^ 2 / 2 * ∑ q : Sym2 T.Fl, (T.nEnd i n ω q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h1 ω) (by positivity)
    _ = x * b / 2 * ∑ ω, ∑ q : Sym2 T.Fl, (T.nEnd i n ω q : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
        field_simp
    _ ≤ x * b / 2 * (2 * (2 * r * Pn)) :=
        mul_le_mul_of_nonneg_left (h6.trans (by linarith)) (by positivity)
    _ = 2 * (r * x * Pn) * b := by ring
    _ ≤ 2 * (r * x * Pn) * (2 * D) := mul_le_mul_of_nonneg_left hDb (by positivity)
    _ = _ := by ring
theorem other_le {j : ℕ} (hj : j < J) (hr : 0 < r) (hb : 0 < b) (hbD : b ≤ 2 * D) {i : Fin h}
    {n : T.Ed j → ℕ} {n' : T.Ed (j + 1) → ℕ} {C₁ a₁ N : ℝ} (hC : 0 ≤ C₁) (ha : 0 ≤ a₁) (hN0 : 0 ≤ N)
    (hN2 : N ^ 2 = (r : ℝ) * Fintype.card (T.X j) / 2 * ∑ e ∈ univ.filter (fun e => T.ty e = i), (n e : ℝ) ^ 2)
    (t : T.V (j + 1) i → ℕ)
    (hal : ∀ ω, (r : ℝ) * b / 2 * ∑ ν, (n' ((T.nr (Nat.succ_le_of_lt hj) i).symm (ω, ν)).1 : ℝ) ^ 2 ≤
      C₁ * a₁ ^ 2 * (t ω : ℝ) ^ 2)
    (ht : ∀ ω, a₁ * t ω ≤ √(T.NN2 (T.nEnd i n ω)) + a₁) :
    (r : ℝ) * Fintype.card (T.X (j + 1)) / 2 * ∑ e' ∈ univ.filter (fun e' => ¬ T.ty e' = i), (n' e' : ℝ) ^ 2 ≤
      C₁ * (√8 * N + a₁ * (Fintype.card (T.X (j + 1)) / b)) ^ 2 := by
  have hj' := Nat.succ_le_of_lt hj
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hfsq := end_norm (T := T) (n := n) (i := i) hj hb hbD
  rw [← hN2] at hfsq
  set x : ℝ := (Fintype.card (T.X (j + 1)) : ℝ) with hx
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hcV : (Fintype.card (T.V (j + 1) i) : ℝ) = x / b := by
    rw [hx, eq_div_iff hbR.ne']; exact_mod_cast card_V hj' i
  have hxb : 0 ≤ x / b := by positivity
  set f : T.V (j + 1) i → ℝ := fun ω => √(T.NN2 (T.nEnd i n ω)) with hf
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => Real.sqrt_nonneg _
  have e1 : ∑ e' ∈ univ.filter (fun e' : T.Ed (j + 1) => ¬ T.ty e' = i), (n' e' : ℝ) ^ 2 =
      ∑ ω, ∑ ν, (n' ((T.nr hj' i).symm (ω, ν)).1 : ℝ) ^ 2 := by
    rw [← Fintype.sum_prod_type' (f := fun ω ν => (n' ((T.nr hj' i).symm (ω, ν)).1 : ℝ) ^ 2)]
    rw [← Equiv.sum_comp (T.nr hj' i) (fun p => (n' ((T.nr hj' i).symm p).1 : ℝ) ^ 2)]
    simp only [Equiv.symm_apply_apply]
    exact (Finset.sum_subtype (univ.filter fun e' : T.Ed (j + 1) => ¬ T.ty e' = i) (p := fun e' => T.ty e' ≠ i)
      (by simp) fun e' => (n' e' : ℝ) ^ 2)
  rw [e1]
  have h1 : ∀ ω, (r : ℝ) * b / 2 * ∑ ν, (n' ((T.nr hj' i).symm (ω, ν)).1 : ℝ) ^ 2 ≤ C₁ * (f ω + a₁) ^ 2 := by
    intro ω
    refine (hal ω).trans ?_
    have h2 : (a₁ * (t ω : ℝ)) ^ 2 ≤ (f ω + a₁) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg ha (Nat.cast_nonneg _)) (ht ω) 2
    calc C₁ * a₁ ^ 2 * (t ω : ℝ) ^ 2 = C₁ * (a₁ * (t ω : ℝ)) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hC
  have h3 : (r : ℝ) * x / 2 * ∑ ω, ∑ ν, (n' ((T.nr hj' i).symm (ω, ν)).1 : ℝ) ^ 2 =
      x / b * ∑ ω, (r : ℝ) * b / 2 * ∑ ν, (n' ((T.nr hj' i).symm (ω, ν)).1 : ℝ) ^ 2 := by
    rw [← Finset.mul_sum]
    field_simp
  rw [h3]
  have h4 : x / b * ∑ ω, (r : ℝ) * b / 2 * ∑ ν, (n' ((T.nr hj' i).symm (ω, ν)).1 : ℝ) ^ 2 ≤
      C₁ * (x / b * ∑ ω, (f ω + a₁) ^ 2) := by
    calc _ ≤ x / b * ∑ ω, C₁ * (f ω + a₁) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h1 ω) hxb
      _ = _ := by rw [← Finset.mul_sum]; ring
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hs0 : 0 ≤ ∑ ω, (f ω + a₁) ^ 2 := Finset.sum_nonneg fun ω _ => sq_nonneg _
  have h5 : √(x / b * ∑ ω, (f ω + a₁) ^ 2) ≤ √8 * N + a₁ * (x / b) := by
    rw [Real.sqrt_mul hxb]
    have h6 := minkowski f hf0 ha
    rw [hcV] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg (x / b))
    refine h7.trans ?_
    rw [mul_add, ← Real.sqrt_mul hxb, ← mul_assoc, Real.mul_self_sqrt hxb]
    have h8 : √(x / b * ∑ ω, f ω ^ 2) ≤ √8 * N := by
      rw [← Real.sqrt_sq hN0, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hfsq
    linarith
  calc x / b * ∑ ω, (f ω + a₁) ^ 2 = √(x / b * ∑ ω, (f ω + a₁) ^ 2) ^ 2 :=
        (Real.sq_sqrt (mul_nonneg hxb hs0)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
theorem load_step {j : ℕ} (hj : j < J) (hr : 0 < r) (hb : 0 < b) (hbD : b ≤ 2 * D) {i : Fin h}
    {n : T.Ed j → ℕ} {n' : T.Ed (j + 1) → ℕ} {C₁ a₁ ρ : ℝ} (hC : 0 ≤ C₁) (ha : 0 ≤ a₁) (hρ : 0 ≤ ρ)
    (hρ1 : 1 + 8 * C₁ ≤ ρ ^ 2 * h)
    (hi : (h : ℝ) * ∑ e ∈ univ.filter (fun e => T.ty e = i), (n e : ℝ) ^ 2 ≤ ∑ e, (n e : ℝ) ^ 2)
    (hmid : ∀ e', T.ty e' = i → n' e' ≤ ∑ e ∈ univ.filter (fun e => T.πE e = e'), n e)
    (t : T.V (j + 1) i → ℕ)
    (hal : ∀ ω, (r : ℝ) * b / 2 * ∑ ν, (n' ((T.nr (Nat.succ_le_of_lt hj) i).symm (ω, ν)).1 : ℝ) ^ 2 ≤
      C₁ * a₁ ^ 2 * (t ω : ℝ) ^ 2)
    (ht : ∀ ω, a₁ * t ω ≤ √(T.NN2 (T.nEnd i n ω)) + a₁) :
    T.kap n' ≤ ρ * T.kap n + √C₁ * a₁ / b * Fintype.card (T.X (j + 1)) := by
  have hcX : (Fintype.card (T.X j) : ℝ) = D * Fintype.card (T.X (j + 1)) := by exact_mod_cast T.card_X j hj
  have hP0 : 0 ≤ ∑ e ∈ univ.filter (fun e => T.ty e = i), (n e : ℝ) ^ 2 := Finset.sum_nonneg fun e _ => sq_nonneg _
  have hA : (0 : ℝ) ≤ (r : ℝ) * Fintype.card (T.X j) / 2 := by positivity
  have hN0 := Real.sqrt_nonneg ((r : ℝ) * Fintype.card (T.X j) / 2 *
    ∑ e ∈ univ.filter (fun e => T.ty e = i), (n e : ℝ) ^ 2)
  have hN2 := Real.sq_sqrt (mul_nonneg hA hP0)
  set N : ℝ := √((r : ℝ) * Fintype.card (T.X j) / 2 * ∑ e ∈ univ.filter (fun e => T.ty e = i), (n e : ℝ) ^ 2) with hN
  have hother := other_le hj hr hb hbD hC ha hN0 hN2 t hal ht
  have hm' : (r : ℝ) * Fintype.card (T.X (j + 1)) / 2 *
      ∑ e' ∈ univ.filter (fun e' => T.ty e' = i), (n' e' : ℝ) ^ 2 ≤ N ^ 2 := by
    rw [hN2, hcX]
    have := mul_le_mul_of_nonneg_left (mid_le hj hmid)
      (by positivity : 0 ≤ (r : ℝ) * Fintype.card (T.X (j + 1)) / 2)
    refine this.trans (le_of_eq ?_)
    ring
  have hsum : ∑ e', (n' e' : ℝ) ^ 2 = ∑ e' ∈ univ.filter (fun e' => T.ty e' = i), (n' e' : ℝ) ^ 2 +
      ∑ e' ∈ univ.filter (fun e' => ¬ T.ty e' = i), (n' e' : ℝ) ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hk2 : T.kap n' ^ 2 ≤ N ^ 2 + C₁ * (√8 * N + a₁ * (Fintype.card (T.X (j + 1)) / b)) ^ 2 := by
    rw [kap_sq, hsum, mul_add]
    exact add_le_add hm' hother
  have hkap := alg hC hN0 (by positivity) hk2
  have hSN : √(1 + 8 * C₁) * N ≤ ρ * T.kap n := by
    have h0 : 0 ≤ ρ * T.kap n := mul_nonneg hρ (kap_nonneg n)
    refine (abs_le_of_sq_le_sq' ?_ h0).2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + 8 * C₁), hN2, kap_sq]
    calc (1 + 8 * C₁) * ((r : ℝ) * Fintype.card (T.X j) / 2 * ∑ e ∈ univ.filter (fun e => T.ty e = i), (n e : ℝ) ^ 2)
        ≤ (ρ ^ 2 * h) * ((r : ℝ) * Fintype.card (T.X j) / 2 *
          ∑ e ∈ univ.filter (fun e => T.ty e = i), (n e : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hρ1 (mul_nonneg hA hP0)
      _ = ρ ^ 2 * ((r : ℝ) * Fintype.card (T.X j) / 2) *
          (h * ∑ e ∈ univ.filter (fun e => T.ty e = i), (n e : ℝ) ^ 2) := by ring
      _ ≤ ρ ^ 2 * ((r : ℝ) * Fintype.card (T.X j) / 2) * ∑ e, (n e : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hi (mul_nonneg (sq_nonneg _) hA)
      _ = _ := by ring
  have e3 : √C₁ * (a₁ * (Fintype.card (T.X (j + 1)) / b)) = √C₁ * a₁ / b * Fintype.card (T.X (j + 1)) := by ring
  linarith
end Tower
end Nc.Tow
end

-- Nc.Tow.Relay
section
namespace Nc.Tow
open Finset Nc.G
section Relay
variable (F : Type) [CommRing F]
def relTab (p : Fin 3) (X : {e : Unit // (0 : Fin 3) = p ∨ (2 : Fin 3) = p} → Bool)
    (g : ∀ ν : {ν : Bool // (if ν then (1 : Fin 3) else 0) = p ∨ (if ν then (2 : Fin 3) else 1) = p},
      Fin 1 → Bool) : F :=
  if h0 : p = 0 then if X ⟨(), Or.inl h0.symm⟩ = g ⟨false, by simp [h0]⟩ 0 then 1 else 0
  else if h1 : p = 1 then if g ⟨false, by simp [h1]⟩ 0 = g ⟨true, by simp [h1]⟩ 0 then 1 else 0
  else if h2 : p = 2 then if g ⟨true, by simp [h2]⟩ 0 = X ⟨(), Or.inr h2.symm⟩ then 1 else 0
  else 1
def relay : Law F where
  Ro := Fin 3
  Sl := Unit
  Cn := Bool
  I := Unit
  a _ := 0
  b _ := 2
  ab _ := by decide
  c ν := if ν then 1 else 0
  d ν := if ν then 2 else 1
  cd ν := by cases ν <;> decide
  lam := 0
  lab _ i := i.elim0
  lab_inj _ _ _ := rfl
  len _ _ := 1
  tab p _ X g := relTab F p X g
  law X := by
    classical
    rw [Fintype.sum_unique]
    have e : (fun g : ∀ _ : Bool, Fin 1 → Bool => ∏ p : Fin 3, relTab F p (fun e => X p e) fun ν => g ν) =
        fun g => if g false 0 = X 0 () ∧ g true 0 = X 0 () ∧ X 0 () = X 2 () then 1 else 0 := by
      funext g
      rw [Fin.prod_univ_three]
      simp only [relTab, Fin.isValue, dite_true, if_true, one_ne_zero, dite_false, reduceDIte]
      have h20 : ¬ (2 : Fin 3) = 0 := by decide
      have h21 : ¬ (2 : Fin 3) = 1 := by decide
      simp only [h20, h21, dite_false]
      have key : ∀ x y u v : Bool, ((if x = u then (1 : F) else 0) * (if u = v then 1 else 0) *
          if v = y then 1 else 0) = if u = x ∧ v = x ∧ x = y then 1 else 0 := by
        intro x y u v
        cases x <;> cases y <;> cases u <;> cases v <;> simp
      exact key _ _ _ _
    rw [show (∑ g : ∀ _ : Bool, Fin 1 → Bool, ∏ p : Fin 3, relTab F p (fun e => X p e) fun ν => g ν) =
      ∑ g : ∀ _ : Bool, Fin 1 → Bool, if g false 0 = X 0 () ∧ g true 0 = X 0 () ∧ X 0 () = X 2 () then (1 : F) else 0 from
        congrArg (fun f => ∑ g, f g) e]
    by_cases h : X 0 () = X 2 ()
    · rw [if_pos fun _ => h, Finset.sum_eq_single fun _ _ => X 0 ()]
      · simp [h]
      · intro g _ hg
        rw [if_neg]
        rintro ⟨h1, h2, -⟩
        apply hg
        funext ν k
        have hk : k = 0 := Subsingleton.elim _ _
        subst hk
        cases ν
        · exact h1
        · exact h2
      · intro hn; exact absurd (mem_univ _) hn
    · rw [if_neg fun hh => h (hh ()), Finset.sum_eq_zero]
      intro g _
      rw [if_neg fun hh => h hh.2.2]
  conn _ _ _ _ := rfl
end Relay
structure FlagLaws (F : Type) [CommRing F] {h b D J r : ℕ} (T : Tower h b D J r) where
  Di : Type
  [fD : Fintype Di]
  [dD : DecidableEq Di]
  L : Di → Law F
  ro : ∀ d, (L d).Ro ≃ T.Fl
  cn : ∀ d, (L d).Cn ≃ T.Nr
  ends : ∀ d ν, s(ro d ((L d).c ν), ro d ((L d).d ν)) = s(T.cN (cn d ν), T.dN (cn d ν))
  lam_pos : ∀ d, 1 ≤ (L d).lam
  nonempty : ∀ d, Nonempty (L d).I
  a₁ : ℕ
  a₁_pos : 0 < a₁
  C₁ : ℝ
  C₁_nonneg : 0 ≤ C₁
  G₁ : ℕ
  G₁_le : (G₁ : ℝ) ≤ 2 * C₁ * (a₁ : ℝ) ^ 2
  L1 : ∀ (n : Sym2 T.Fl → ℕ) (t : ℕ), √(T.NN2 n) ≤ (a₁ : ℝ) * t → ∃ d, ∀ q : Sym2 T.Fl, ¬ q.IsDiag →
    n q ≤ (univ.filter fun e : (L d).Sl => s(ro d ((L d).a e), ro d ((L d).b e)) = q).card * t
  L2 : ∀ d i, r * b * ∑ ν, ((L d).lam + (L d).len i ν) ^ 2 ≤ G₁
instance FlagLaws.inst_fD {A : Type} [CommRing A] {h b D J r : ℕ} {T : Tower h b D J r} (t : FlagLaws A T) : Fintype t.Di := t.fD
instance FlagLaws.inst_dD {A : Type} [CommRing A] {h b D J r : ℕ} {T : Tower h b D J r} (t : FlagLaws A T) : DecidableEq t.Di := t.dD
theorem exists_mono_equiv {κ : Type} [Fintype κ] (time : κ → ℕ) :
    ∃ e : Fin (Fintype.card κ) ≃ κ, ∀ x y, time x < time y → e.symm x < e.symm y := by
  classical
  let e0 := (Fintype.equivFin κ).symm
  let σ := Tuple.sort (time ∘ e0)
  refine ⟨σ.trans e0, fun x y hxy => ?_⟩
  have hm : Monotone ((time ∘ e0) ∘ σ) := Tuple.monotone_sort _
  by_contra hn
  have h1 := hm (not_lt.1 hn)
  simp only [Function.comp_apply] at h1
  have h2 : ∀ z, e0 (σ ((σ.trans e0).symm z)) = z := fun z => (σ.trans e0).apply_symm_apply z
  rw [h2, h2] at h1
  omega
end Nc.Tow
end

-- Ov.Core.Tensor
section
namespace Ov
open Finset
structure Ten (K : Type) (I : Type) where
  ι : I → Type
  [fin : ∀ p, Fintype (ι p)]
  [dec : ∀ p, DecidableEq (ι p)]
  val : (∀ p, ι p) → K
instance Ten.inst_fin {A B : Type} (t : Ten A B) : ∀ i, Fintype (t.ι i) := t.fin
instance Ten.inst_dec {A B : Type} (t : Ten A B) : ∀ i, DecidableEq (t.ι i) := t.dec
namespace Ten
variable {K : Type} [Field K] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
abbrev Loc (s t : Ten K I) : Type := ∀ p, s.ι p → t.ι p → K
def app {s t : Ten K I} (L : Loc s t) (x : ∀ p, s.ι p) : K :=
  ∑ y : ∀ p, t.ι p, (∏ p, L p (x p) (y p)) * t.val y
def Restr (s t : Ten K I) : Prop := ∃ L : Loc s t, ∀ x, s.val x = app L x
def SumRestr {κ : Type} [Fintype κ] (s : Ten K I) (b : κ → Ten K I) : Prop :=
  ∃ L : ∀ k, Loc s (b k), ∀ x, s.val x = ∑ k, app (L k) x
def Equi (s t : Ten K I) : Prop := Restr s t ∧ Restr t s
def one : Ten K I where
  ι := fun _ => Unit
  val := fun _ => 1
instance : One (Ten K I) := ⟨one⟩
def mul (s t : Ten K I) : Ten K I where
  ι := fun p => s.ι p × t.ι p
  val := fun x => s.val (fun p => (x p).1) * t.val (fun p => (x p).2)
instance : Mul (Ten K I) := ⟨mul⟩
def kpow (t : Ten K I) (k : ℕ) : Ten K I where
  ι := fun p => Fin k → t.ι p
  val := fun x => ∏ i, t.val (fun p => x p i)
def prod {κ : Type} [Fintype κ] [DecidableEq κ] (b : κ → Ten K I) : Ten K I where
  ι := fun p => ∀ k, (b k).ι p
  val := fun x => ∏ k, (b k).val (fun p => x p k)
def push (π : J → I) (t : Ten K J) : Ten K I where
  ι := fun q => ∀ j : {j : J // π j = q}, t.ι j.1
  val := fun x => t.val (fun j => x (π j) ⟨j, rfl⟩)
def unit (K : Type) [Field K] (J : Type) [Fintype J] [DecidableEq J] (r : ℕ) : Ten K J where
  ι := fun _ => Fin r
  val := fun x => if ∀ i j, x i = x j then 1 else 0
def wire (K : Type) [Field K] {I : Type} [Fintype I] [DecidableEq I] (n : ℕ) (p q : I) : Ten K I :=
  push ![p, q] (unit K (Fin 2) n)
def RankLE (t : Ten K I) (r : ℕ) : Prop := Restr t (unit K I r)
end Ten
structure Spec (K : Type) [Field K] (I : Type) [Fintype I] [DecidableEq I] where
  F : Ten K I → ℝ
  nonneg : ∀ t, 0 ≤ F t
  one : F 1 = 1
  mul : ∀ s t, F (s * t) = F s * F t
  le_sum : ∀ {κ : Type} [Fintype κ] (s : Ten K I) (b : κ → Ten K I), Ten.SumRestr s b → F s ≤ ∑ k, F (b k)
namespace Spec
variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I]
noncomputable def e (F : Spec K I) (p q : I) : ℝ := Real.logb 2 (F.F (Ten.wire K 2 p q))
end Spec
end Ov
end

-- Ov.Core.Basic
section
namespace Ov
open Finset
namespace Ten
variable {K : Type} [Field K] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
@[simp] theorem one_val (x : ∀ p, (1 : Ten K I).ι p) : (1 : Ten K I).val x = 1 := rfl
theorem mul_val (s t : Ten K I) (x : ∀ p, (s * t).ι p) :
    (s * t).val x = s.val (fun p => (x p).1) * t.val (fun p => (x p).2) := rfl
theorem prod_val {κ : Type} [Fintype κ] [DecidableEq κ] (b : κ → Ten K I)
    (x : ∀ p, (prod b).ι p) : (prod b).val x = ∏ k, (b k).val (fun p => x p k) := rfl
theorem push_val (π : J → I) (t : Ten K J) (x : ∀ q, (push π t).ι q) :
    (push π t).val x = t.val (fun j => x (π j) ⟨j, rfl⟩) := rfl
theorem unit_val (r : ℕ) (x : J → Fin r) :
    (unit K J r).val x = if ∀ i j, x i = x j then 1 else 0 := rfl
theorem kpow_eq_prod (t : Ten K I) (k : ℕ) : kpow t k = prod (fun _ : Fin k => t) := rfl
def withVal (t : Ten K I) (v : (∀ p, t.ι p) → K) : Ten K I where
  ι := t.ι
  val := v
@[simp] theorem withVal_val (t : Ten K I) (v : (∀ p, t.ι p) → K) : (t.withVal v).val = v := rfl
def appG {α β : I → Type} [∀ p, Fintype (β p)] (L : ∀ p, α p → β p → K)
    (f : (∀ p, β p) → K) (x : ∀ p, α p) : K :=
  ∑ y, (∏ p, L p (x p) (y p)) * f y
theorem app_eq_appG {s t : Ten K I} (L : Loc s t) (x : ∀ p, s.ι p) : app L x = appG L t.val x := rfl
theorem appG_comp {α β γ : I → Type} [∀ p, Fintype (β p)] [∀ p, Fintype (γ p)]
    (L : ∀ p, α p → β p → K) (M : ∀ p, β p → γ p → K) (f : (∀ p, γ p) → K) (x : ∀ p, α p) :
    appG L (appG M f) x = appG (fun p a c => ∑ b, L p a b * M p b c) f x := by
  simp only [appG, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]
theorem appG_sum {α β : I → Type} [∀ p, Fintype (β p)] {κ : Type} [Fintype κ]
    (L : ∀ p, α p → β p → K) (f : κ → (∀ p, β p) → K) (x : ∀ p, α p) :
    appG L (fun y => ∑ k, f k y) x = ∑ k, appG L (f k) x := by
  simp only [appG, Finset.mul_sum]
  rw [Finset.sum_comm]
theorem appG_mul {α β α' β' : I → Type} [∀ p, Fintype (β p)] [∀ p, Fintype (β' p)]
    (L : ∀ p, α p → β p → K) (L' : ∀ p, α' p → β' p → K)
    (f : (∀ p, β p) → K) (g : (∀ p, β' p) → K) (x : ∀ p, α p × α' p) :
    appG (β := fun p => β p × β' p) (fun p a b => L p a.1 b.1 * L' p a.2 b.2)
      (fun y => f (fun p => (y p).1) * g (fun p => (y p).2)) x =
    appG L f (fun p => (x p).1) * appG L' g (fun p => (x p).2) := by
  simp only [appG]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun y => (fun p => (y p).1, fun p => (y p).2), fun z p => (z.1 p, z.2 p),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun y => ?_
  simp only [Equiv.coe_fn_mk, Finset.prod_mul_distrib]
  ring
theorem appG_prod {κ : Type} [Fintype κ] [DecidableEq κ] {α β : κ → I → Type}
    [∀ k p, Fintype (β k p)] (L : ∀ k p, α k p → β k p → K) (f : ∀ k, (∀ p, β k p) → K)
    (x : ∀ p k, α k p) :
    appG (β := fun p => ∀ k, β k p) (fun p a b => ∏ k, L k p (a k) (b k))
      (fun y => ∏ k, f k (fun p => y p k)) x =
    ∏ k, appG (L k) (f k) (fun p => x p k) := by
  simp only [appG]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun y => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  rfl
def pushEquiv (π : J → I) (β : J → Type) :
    (∀ q, ∀ j : {j : J // π j = q}, β j.1) ≃ (∀ j, β j) where
  toFun y j := y (π j) ⟨j, rfl⟩
  invFun z _ j := z j.1
  left_inv y := by
    funext q j
    obtain ⟨j, rfl⟩ := j
    rfl
  right_inv _ := rfl
theorem appG_push (π : J → I) {α β : J → Type} [∀ j, Fintype (β j)]
    (L : ∀ j, α j → β j → K) (f : (∀ j, β j) → K) (x : ∀ q, ∀ j : {j : J // π j = q}, α j.1) :
    appG (β := fun q => ∀ j : {j : J // π j = q}, β j.1)
      (fun q a b => ∏ j : {j : J // π j = q}, L j.1 (a j) (b j))
      (fun y => f (fun j => y (π j) ⟨j, rfl⟩)) x =
    appG L f (fun j => x (π j) ⟨j, rfl⟩) := by
  simp only [appG]
  refine Fintype.sum_equiv (pushEquiv π β) _ _ fun y => ?_
  congr 1
  rw [← Fintype.prod_fiberwise π]
  refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨j, rfl⟩ := j
  rfl
theorem appG_map {α β : I → Type} [∀ p, Fintype (β p)] [∀ p, DecidableEq (β p)]
    (w : ∀ p, α p → K) (g : ∀ p, α p → β p) (f : (∀ p, β p) → K) (x : ∀ p, α p) :
    appG (fun p a b => if b = g p a then w p a else 0) f x =
      (∏ p, w p (x p)) * f (fun p => g p (x p)) := by
  unfold appG
  rw [Finset.sum_eq_single (fun p => g p (x p))]
  · simp
  · intro y _ hy
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hy
    rw [Finset.prod_eq_zero (Finset.mem_univ p), zero_mul]
    exact if_neg hp
  · intro h
    exact absurd (Finset.mem_univ _) h
theorem Restr.refl (t : Ten K I) : Restr t t :=
  ⟨fun _ a b => if b = a then 1 else 0, fun x => by
    rw [app_eq_appG]
    exact ((appG_map (fun p _ => (1 : K)) (fun p a => a) t.val x).trans (by simp)).symm⟩
theorem Restr.trans {s t u : Ten K I} (h : Restr s t) (h' : Restr t u) : Restr s u := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨M, hM⟩ := h'
  refine ⟨fun p a c => ∑ b, L p a b * M p b c, fun x => ?_⟩
  rw [hL, app_eq_appG, app_eq_appG, ← appG_comp]
  congr 1
  funext y
  exact hM y
theorem Restr.mul {s t s' t' : Ten K I} (h : Restr s s') (h' : Restr t t') :
    Restr (s * t) (s' * t') := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨M, hM⟩ := h'
  refine ⟨fun p a b => L p a.1 b.1 * M p a.2 b.2, fun x => ?_⟩
  rw [mul_val, hL, hM]
  exact (appG_mul L M s'.val t'.val x).symm
theorem Restr.prod {κ : Type} [Fintype κ] [DecidableEq κ] {a b : κ → Ten K I}
    (h : ∀ k, Restr (a k) (b k)) : Restr (Ten.prod a) (Ten.prod b) := by
  choose L hL using h
  refine ⟨fun p x y => ∏ k, L k p (x k) (y k), fun x => ?_⟩
  rw [prod_val]
  exact (Finset.prod_congr rfl fun k _ => hL k _).trans
    (appG_prod (α := fun k p => (a k).ι p) (β := fun k p => (b k).ι p) L
      (fun k => (b k).val) x).symm
theorem Restr.push (π : J → I) {s t : Ten K J} (h : Restr s t) :
    Restr (push π s) (push π t) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨fun q a b => ∏ j : {j : J // π j = q}, L j.1 (a j) (b j), fun x => ?_⟩
  rw [push_val, hL]
  exact (appG_push π L t.val x).symm
theorem Restr.of_map {s t : Ten K I} (w : ∀ p, s.ι p → K) (g : ∀ p, s.ι p → t.ι p)
    (h : ∀ x, s.val x = (∏ p, w p (x p)) * t.val (fun p => g p (x p))) : Restr s t :=
  ⟨fun p a b => if b = g p a then w p a else 0, fun x => by
    rw [h, app_eq_appG]; exact (appG_map w g t.val x).symm⟩
theorem Restr.of_map' {s t : Ten K I} (g : ∀ p, s.ι p → t.ι p)
    (h : ∀ x, s.val x = t.val (fun p => g p (x p))) : Restr s t :=
  Restr.of_map (fun _ _ => 1) g (by simpa using h)
theorem Restr.one_le [Nonempty I] {t : Ten K I} {y : ∀ p, t.ι p} (h : t.val y ≠ 0) :
    Restr 1 t := by
  classical
  let p₀ : I := Classical.arbitrary I
  refine Restr.of_map (fun p _ => if p = p₀ then (t.val y)⁻¹ else 1) (fun p _ => y p) fun x => ?_
  rw [Finset.prod_ite_eq' Finset.univ p₀]
  simp [h]
section Sum
variable {κ κ' : Type} [Fintype κ] [Fintype κ']
theorem sumRestr_iff {s : Ten K I} {b : κ → Ten K I} :
    SumRestr s b ↔ ∃ v : κ → (∀ p, s.ι p) → K,
      (∀ x, s.val x = ∑ k, v k x) ∧ ∀ k, Restr (s.withVal (v k)) (b k) := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨fun k x => appG (L k) (b k).val x, hL, fun k => ⟨L k, fun x => rfl⟩⟩
  · rintro ⟨v, hv, h⟩
    choose L hL using h
    exact ⟨L, fun x => (hv x).trans (Finset.sum_congr rfl fun k _ => hL k x)⟩
theorem SumRestr.of_withVal (s : Ten K I) (v : κ → (∀ p, s.ι p) → K)
    (h : ∀ x, s.val x = ∑ k, v k x) : SumRestr s (fun k => s.withVal (v k)) :=
  sumRestr_iff.2 ⟨v, h, fun _ => Restr.refl _⟩
theorem Restr.sumRestr {s t : Ten K I} (h : Restr s t) : SumRestr s (fun _ : Unit => t) := by
  obtain ⟨L, hL⟩ := h
  exact ⟨fun _ => L, fun x => by simpa using hL x⟩
theorem SumRestr.of_zero [IsEmpty κ] {s : Ten K I} (h : ∀ x, s.val x = 0) (b : κ → Ten K I) :
    SumRestr s b :=
  ⟨fun k => isEmptyElim k, fun x => by simp [h]⟩
theorem SumRestr.bind {μ : κ → Type} [∀ k, Fintype (μ k)] {s : Ten K I} {b : κ → Ten K I}
    {c : ∀ k, μ k → Ten K I} (h : SumRestr s b) (h' : ∀ k, SumRestr (b k) (c k)) :
    SumRestr s (fun x : Σ k, μ k => c x.1 x.2) := by
  obtain ⟨L, hL⟩ := h
  choose M hM using h'
  refine ⟨fun x p a d => ∑ b, L x.1 p a b * M x.1 x.2 p b d, fun x => ?_⟩
  rw [hL, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (b k).val = fun y => ∑ m, appG (M k m) (c k m).val y := funext fun y => hM k y
  rw [app_eq_appG, e, appG_sum]
  exact Finset.sum_congr rfl fun m _ => appG_comp _ _ _ _
theorem Restr.trans_sum {s t : Ten K I} {b : κ → Ten K I} (h : Restr s t) (h' : SumRestr t b) :
    SumRestr s b := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨M, hM⟩ := h'
  refine ⟨fun k p a d => ∑ b, L p a b * M k p b d, fun x => ?_⟩
  have e : t.val = fun y => ∑ k, appG (M k) (b k).val y := funext fun y => hM y
  rw [hL, app_eq_appG, e, appG_sum]
  exact Finset.sum_congr rfl fun m _ => appG_comp _ _ _ _
theorem SumRestr.mono {s : Ten K I} {b c : κ → Ten K I} (h : SumRestr s b)
    (h' : ∀ k, Restr (b k) (c k)) : SumRestr s c := by
  obtain ⟨v, hv, h⟩ := sumRestr_iff.1 h
  exact sumRestr_iff.2 ⟨v, hv, fun k => (h k).trans (h' k)⟩
theorem SumRestr.reindex {s : Ten K I} {b : κ → Ten K I} (h : SumRestr s b) (e : κ' ≃ κ) :
    SumRestr s (fun k => b (e k)) := by
  obtain ⟨L, hL⟩ := h
  exact ⟨fun k => L (e k), fun x => (hL x).trans (Fintype.sum_equiv e _ _ fun _ => rfl).symm⟩
theorem SumRestr.mul {s t : Ten K I} {b : κ → Ten K I} {c : κ' → Ten K I} (h : SumRestr s b)
    (h' : SumRestr t c) : SumRestr (s * t) (fun k : κ × κ' => b k.1 * c k.2) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨M, hM⟩ := h'
  refine ⟨fun k p x y => L k.1 p x.1 y.1 * M k.2 p x.2 y.2, fun x => ?_⟩
  rw [mul_val, hL, hM, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun k _ => (appG_mul (L k.1) (M k.2) (b k.1).val (c k.2).val x).symm
theorem SumRestr.push (π : J → I) {s : Ten K J} {b : κ → Ten K J} (h : SumRestr s b) :
    SumRestr (push π s) (fun k => Ten.push π (b k)) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨fun k q x y => ∏ j : {j : J // π j = q}, L k j.1 (x j) (y j), fun x => ?_⟩
  rw [push_val, hL]
  exact Finset.sum_congr rfl fun k _ => (appG_push π (L k) (b k).val x).symm
end Sum
end Ten
end Ov
end

-- Ov.Core.Equi
section
namespace Ov
open Finset
namespace Ten
variable {K : Type} [Field K] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
theorem Equi.refl (t : Ten K I) : Equi t t := ⟨Restr.refl t, Restr.refl t⟩
theorem Equi.symm {s t : Ten K I} (h : Equi s t) : Equi t s := ⟨h.2, h.1⟩
theorem Equi.trans {s t u : Ten K I} (h : Equi s t) (h' : Equi t u) : Equi s u :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩
theorem Equi.mul {s t s' t' : Ten K I} (h : Equi s s') (h' : Equi t t') :
    Equi (s * t) (s' * t') := ⟨h.1.mul h'.1, h.2.mul h'.2⟩
theorem Equi.push (π : J → I) {s t : Ten K J} (h : Equi s t) :
    Equi (push π s) (push π t) := ⟨h.1.push π, h.2.push π⟩
theorem Equi.of_equiv {s t : Ten K I} (e : ∀ p, s.ι p ≃ t.ι p)
    (h : ∀ x, s.val x = t.val (fun p => e p (x p))) : Equi s t :=
  ⟨Restr.of_map' (fun p => e p) h, Restr.of_map' (fun p => (e p).symm) fun y => by
    rw [h]; simp⟩
theorem Equi.mul_comm (s t : Ten K I) : Equi (s * t) (t * s) :=
  Equi.of_equiv (fun _ => Equiv.prodComm _ _) fun _ => _root_.mul_comm _ _
theorem Equi.mul_assoc (s t u : Ten K I) : Equi (s * t * u) (s * (t * u)) :=
  Equi.of_equiv (fun _ => Equiv.prodAssoc _ _ _) fun _ => _root_.mul_assoc _ _ _
theorem Equi.one_mul (t : Ten K I) : Equi (1 * t) t :=
  Equi.of_equiv (fun p => Equiv.punitProd (t.ι p)) fun _ => _root_.one_mul _
theorem Equi.mul_one (t : Ten K I) : Equi (t * 1) t :=
  Equi.of_equiv (fun p => Equiv.prodPUnit (t.ι p)) fun _ => _root_.mul_one _
section Prod
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
theorem Equi.prod_reindex (b : κ → Ten K I) (e : κ' ≃ κ) :
    Equi (Ten.prod b) (Ten.prod fun k => b (e k)) :=
  Equi.symm <| Equi.of_equiv (fun p => Equiv.piCongrLeft (fun k => (b k).ι p) e) fun x => by
    rw [prod_val, prod_val]
    refine Fintype.prod_equiv e _ _ fun k => ?_
    congr 1
    funext p
    exact (Equiv.piCongrLeft_apply_apply (fun k => (b k).ι p) e (x p) k).symm
theorem Equi.prod_empty [IsEmpty κ] (b : κ → Ten K I) : Equi (Ten.prod b) 1 :=
  Equi.of_equiv (fun p => show (∀ k, (b k).ι p) ≃ Unit from Equiv.equivPUnit _)
    fun x => by rw [prod_val]; simp
theorem Equi.prod_unique [Unique κ] (b : κ → Ten K I) : Equi (Ten.prod b) (b default) :=
  Equi.of_equiv (fun p => show (∀ k, (b k).ι p) ≃ (b default).ι p from Equiv.piUnique _)
    fun x => by rw [prod_val]; simp; rfl
theorem Equi.prod_sum (b : κ ⊕ κ' → Ten K I) :
    Equi (Ten.prod b) (Ten.prod (fun k => b (Sum.inl k)) * Ten.prod (fun k => b (Sum.inr k))) :=
  Equi.of_equiv (fun p => Equiv.sumPiEquivProdPi fun k => (b k).ι p)
    fun x => by rw [prod_val, Fintype.prod_sum_type]; rfl
end Prod
theorem Equi.prod_fin_succ {n : ℕ} (b : Fin (n + 1) → Ten K I) :
    Equi (Ten.prod b) (b 0 * Ten.prod fun k : Fin n => b k.succ) :=
  Equi.of_equiv (fun p => (Fin.consEquiv fun k => (b k).ι p).symm)
    fun x => by rw [prod_val, Fin.prod_univ_succ]; rfl
theorem Equi.prod_fin_two (b : Fin 2 → Ten K I) : Equi (Ten.prod b) (b 0 * b 1) :=
  (Equi.prod_fin_succ b).trans ((Equi.refl _).mul (Equi.prod_unique _))
theorem Equi.kpow_zero (t : Ten K I) : Equi (Ten.kpow t 0) 1 :=
  Equi.prod_empty (fun _ : Fin 0 => t)
theorem Equi.kpow_succ (t : Ten K I) (k : ℕ) : Equi (Ten.kpow t (k + 1)) (t * Ten.kpow t k) :=
  Equi.prod_fin_succ (fun _ : Fin (k + 1) => t)
section Push
variable {L : Type} [Fintype L] [DecidableEq L]
theorem Equi.push_id (t : Ten K I) : Equi (Ten.push id t) t :=
  Equi.of_equiv
    (fun q => ⟨fun y => y ⟨q, rfl⟩, fun a j => (show q = j.1 from j.2.symm) ▸ a, fun y => by
        funext j; obtain ⟨j, hj⟩ := j; cases hj; rfl, fun a => rfl⟩)
    fun x => rfl
theorem Equi.push_push (π : J → I) (ρ : L → J) (t : Ten K L) :
    Equi (Ten.push π (Ten.push ρ t)) (Ten.push (π ∘ ρ) t) :=
  Equi.of_equiv
    (fun q => ⟨fun y i => y ⟨ρ i.1, i.2⟩ ⟨i.1, rfl⟩, fun z j i => z ⟨i.1, by
        rw [Function.comp, i.2]; exact j.2⟩, fun y => by
        funext j i
        obtain ⟨j, hj⟩ := j
        obtain ⟨i, hi⟩ := i
        cases hj
        cases hi
        rfl, fun _ => rfl⟩)
    fun _ => rfl
theorem Equi.push_mul (π : J → I) (s t : Ten K J) :
    Equi (Ten.push π (s * t)) (Ten.push π s * Ten.push π t) :=
  Equi.of_equiv
    (fun _ => ⟨fun y => (fun j => (y j).1, fun j => (y j).2), fun z j => (z.1 j, z.2 j),
      fun _ => rfl, fun _ => rfl⟩)
    fun _ => rfl
theorem Equi.push_one (π : J → I) : Equi (Ten.push π (1 : Ten K J)) 1 :=
  Equi.of_equiv
    (fun q => show (({j : J // π j = q}) → Unit) ≃ Unit from Equiv.equivPUnit _) fun _ => rfl
theorem Equi.push_prod {κ : Type} [Fintype κ] [DecidableEq κ] (π : J → I) (b : κ → Ten K J) :
    Equi (Ten.push π (Ten.prod b)) (Ten.prod fun k => Ten.push π (b k)) :=
  Equi.of_equiv (fun _ => Equiv.piComm _) fun _ => rfl
theorem Equi.push_kpow (π : J → I) (t : Ten K J) (k : ℕ) :
    Equi (Ten.push π (Ten.kpow t k)) (Ten.kpow (Ten.push π t) k) :=
  Equi.push_prod π (fun _ : Fin k => t)
end Push
end Ten
end Ov
end

-- Ov.Core.Spec
section
namespace Ov
open Finset
namespace Ten
variable {K : Type} [Field K] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
theorem rankLE_iff [Nonempty I] {t : Ten K I} {r : ℕ} :
    RankLE t r ↔ ∃ u : Fin r → ∀ p, t.ι p → K, ∀ x, t.val x = ∑ s, ∏ p, u s p (x p) := by
  have key : ∀ (L : ∀ p, t.ι p → Fin r → K) (x : ∀ p, t.ι p),
      (∑ y : I → Fin r, (∏ p, L p (x p) (y p)) * (if ∀ i j, y i = y j then 1 else 0)) =
        ∑ s, ∏ p, L p (x p) s := by
    intro L x
    let p₀ : I := Classical.arbitrary I
    symm
    refine Finset.sum_of_injOn (fun s _ => s) (fun a _ b _ h => congr_fun h p₀) (fun _ _ => by simp)
      (fun y _ hy => ?_) (fun s _ => by simp)
    rw [if_neg, mul_zero]
    intro h
    exact hy ⟨y p₀, by simp, funext fun p => h p₀ p⟩
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨fun s p a => L p a s, fun x => (hL x).trans (key L x)⟩
  · rintro ⟨u, hu⟩
    exact ⟨fun p a s => u s p a, fun x => (hu x).trans (key (fun p a s => u s p a) x).symm⟩
theorem RankLE.sumRestr [Nonempty I] {t : Ten K I} {r : ℕ} (h : RankLE t r) :
    SumRestr t (fun _ : Fin r => (1 : Ten K I)) := by
  obtain ⟨u, hu⟩ := rankLE_iff.1 h
  refine sumRestr_iff.2 ⟨fun s x => ∏ p, u s p (x p), hu, fun s => ?_⟩
  exact Restr.of_map (fun p a => u s p a) (fun _ _ => ()) fun x => (mul_one _).symm
theorem rankLE_card [Nonempty I] (t : Ten K I) : RankLE t (Fintype.card (∀ p, t.ι p)) := by
  classical
  let p₀ : I := Classical.arbitrary I
  let e := (Fintype.equivFin (∀ p, t.ι p)).symm
  refine rankLE_iff.2 ⟨fun s p a => if a = e s p then (if p = p₀ then t.val (e s) else 1) else 0,
    fun x => ?_⟩
  rw [Finset.sum_eq_single (e.symm x)]
  · simp
  · intro s _ hs
    have : x ≠ e s := fun h => hs (by rw [h]; simp)
    obtain ⟨p, hp⟩ := Function.ne_iff.1 this
    exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)
  · simp
end Ten
namespace Spec
open Ten
variable {K : Type} [Field K] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (F : Spec K I)
theorem mono {s t : Ten K I} (h : Restr s t) : F.F s ≤ F.F t := by
  simpa using F.le_sum s _ h.sumRestr
theorem congr {s t : Ten K I} (h : Equi s t) : F.F s = F.F t :=
  le_antisymm (F.mono h.1) (F.mono h.2)
theorem prod_fin {n : ℕ} (b : Fin n → Ten K I) : F.F (Ten.prod b) = ∏ k, F.F (b k) := by
  induction n with
  | zero => rw [F.congr (Equi.prod_empty b), F.one]; simp
  | succ n ih => rw [F.congr (Equi.prod_fin_succ b), F.mul, ih, Fin.prod_univ_succ]
theorem prod {κ : Type} [Fintype κ] [DecidableEq κ] (b : κ → Ten K I) :
    F.F (Ten.prod b) = ∏ k, F.F (b k) := by
  rw [F.congr (Equi.prod_reindex b (Fintype.equivFin κ).symm), F.prod_fin]
  exact Fintype.prod_equiv (Fintype.equivFin κ).symm _ _ fun _ => rfl
theorem kpow (t : Ten K I) (k : ℕ) : F.F (Ten.kpow t k) = F.F t ^ k := by
  rw [kpow_eq_prod, F.prod]; simp
theorem zero {t : Ten K I} (h : ∀ x, t.val x = 0) : F.F t = 0 := by
  refine le_antisymm ?_ (F.nonneg t)
  simpa using F.le_sum t (fun k : Empty => k.elim) (SumRestr.of_zero h _)
theorem one_le [Nonempty I] {t : Ten K I} {y : ∀ p, t.ι p} (h : t.val y ≠ 0) : 1 ≤ F.F t := by
  rw [← F.one]
  exact F.mono (Restr.one_le h)
theorem le_rank [Nonempty I] {t : Ten K I} {r : ℕ} (h : RankLE t r) : F.F t ≤ r := by
  simpa [F.one] using F.le_sum t _ h.sumRestr
theorem le_card [Nonempty I] (t : Ten K I) : F.F t ≤ Fintype.card (∀ p, t.ι p) :=
  F.le_rank (rankLE_card t)
theorem le_sum_val {κ : Type} [Fintype κ] (s : Ten K I) (v : κ → (∀ p, s.ι p) → K)
    (h : ∀ x, s.val x = ∑ k, v k x) : F.F s ≤ ∑ k, F.F (s.withVal (v k)) :=
  F.le_sum s _ (SumRestr.of_withVal s v h)
theorem le_mul {s t u : Ten K I} (h : Restr s (t * u)) : F.F s ≤ F.F t * F.F u := by
  rw [← F.mul]; exact F.mono h
theorem le_prod {κ : Type} [Fintype κ] [DecidableEq κ] {s : Ten K I} {b : κ → Ten K I}
    (h : Restr s (Ten.prod b)) : F.F s ≤ ∏ k, F.F (b k) := by
  rw [← F.prod]; exact F.mono h
def pull (F : Spec K I) (π : J → I) : Spec K J where
  F t := F.F (Ten.push π t)
  nonneg _ := F.nonneg _
  one := by rw [F.congr (Equi.push_one π), F.one]
  mul s t := by rw [F.congr (Equi.push_mul π s t), F.mul]
  le_sum s b h := F.le_sum _ _ (h.push π)
@[simp] theorem pull_F (π : J → I) (t : Ten K J) : (F.pull π).F t = F.F (Ten.push π t) := rfl
end Spec
end Ov
end

-- Ov.Core.Network
section
namespace Ov
open Finset
namespace Ten
variable {K : Type} [Field K] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {V : Type} [Fintype V] [DecidableEq V]
theorem Restr.of_contract {L : Type} [Fintype L] [DecidableEq L] (π : J → I) (ξ : V → I)
    (ρ : L → V) (s : Ten K J) (t : Ten K L) (T : V → (∀ j, s.ι j) → (∀ l, t.ι l) → K)
    (hT : ∀ v x x' y y', (∀ j, π j = ξ v → x j = x' j) → (∀ l, ρ l = v → y l = y' l) →
      T v x y = T v x' y')
    (h : ∀ x, s.val x = ∑ y, (∏ v, T v x y) * t.val y) :
    Restr (Ten.push π s) (Ten.push (fun l => ξ (ρ l)) t) := by
  classical
  rcases isEmpty_or_nonempty (∀ j, s.ι j) with hs | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => (hs.false fun j => x (π j) ⟨j, rfl⟩).elim⟩
  rcases isEmpty_or_nonempty (∀ l, t.ι l) with ht | ⟨⟨y₀⟩⟩
  · refine ⟨fun _ _ _ => 0, fun x => ?_⟩
    rw [push_val, h, Finset.univ_eq_empty, Finset.sum_empty]
    have : IsEmpty (∀ q, (Ten.push (fun l => ξ (ρ l)) t).ι q) :=
      ⟨fun y => ht.false fun l => y (ξ (ρ l)) ⟨l, rfl⟩⟩
    rw [app, Finset.univ_eq_empty, Finset.sum_empty]
  let ex : ∀ q, (∀ j : {j : J // π j = q}, s.ι j.1) → ∀ j, s.ι j :=
    fun q a j => if hj : π j = q then a ⟨j, hj⟩ else x₀ j
  let ey : ∀ q, (∀ l : {l : L // ξ (ρ l) = q}, t.ι l.1) → ∀ l, t.ι l :=
    fun q b l => if hl : ξ (ρ l) = q then b ⟨l, hl⟩ else y₀ l
  refine ⟨fun q a b => ∏ v : {v : V // ξ v = q}, T v.1 (ex q a) (ey q b), fun x => ?_⟩
  rw [push_val, h, app_eq_appG, appG]
  symm
  refine Fintype.sum_equiv (pushEquiv (fun l => ξ (ρ l)) t.ι) _ _ fun y => ?_
  congr 1
  rw [← Fintype.prod_fiberwise ξ]
  refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨v, rfl⟩ := v
  refine hT v _ _ _ _ (fun j hj => ?_) (fun l hl => ?_)
  · have : ex (ξ v) (x (ξ v)) j = x (ξ v) ⟨j, hj⟩ := dif_pos hj
    rw [this]
    clear this
    revert hj
    generalize ξ v = q
    rintro rfl
    rfl
  · subst hl
    exact dif_pos rfl
section Outer
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : κ → Type} [∀ k, Fintype (M k)]
  [∀ k, DecidableEq (M k)]
def outer (t : ∀ k, Ten K (M k)) : Ten K (Σ k, M k) where
  ι l := (t l.1).ι l.2
  val y := ∏ k, (t k).val fun m => y ⟨k, m⟩
theorem outer_val (t : ∀ k, Ten K (M k)) (y : ∀ l, (outer t).ι l) :
    (outer t).val y = ∏ k, (t k).val fun m => y ⟨k, m⟩ := rfl
theorem Equi.push_outer (π : (Σ k, M k) → I) (t : ∀ k, Ten K (M k)) :
    Equi (Ten.push π (outer t)) (Ten.prod fun k => Ten.push (fun m => π ⟨k, m⟩) (t k)) :=
  Equi.of_equiv
    (fun _ => ⟨fun y k j => y ⟨⟨k, j.1⟩, j.2⟩, fun z l => z l.1.1 ⟨l.1.2, l.2⟩,
      fun _ => rfl, fun _ => rfl⟩)
    fun _ => rfl
end Outer
section Two
variable {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
def outer₂ (s : Ten K L) (t : Ten K L') : Ten K (L ⊕ L') where
  ι l := Sum.elim s.ι t.ι l
  fin l := match l with
    | Sum.inl l => s.fin l
    | Sum.inr l => t.fin l
  dec l := match l with
    | Sum.inl l => s.dec l
    | Sum.inr l => t.dec l
  val y := s.val (fun l => y (Sum.inl l)) * t.val (fun l => y (Sum.inr l))
theorem Equi.push_outer₂ (π : L ⊕ L' → I) (s : Ten K L) (t : Ten K L') :
    Equi (Ten.push π (outer₂ s t))
      (Ten.push (fun l => π (Sum.inl l)) s * Ten.push (fun l => π (Sum.inr l)) t) :=
  Equi.of_equiv
    (fun q => ⟨fun y => (fun l => y ⟨Sum.inl l.1, l.2⟩, fun l => y ⟨Sum.inr l.1, l.2⟩),
      fun z l => match l with
        | ⟨Sum.inl l, h⟩ => z.1 ⟨l, h⟩
        | ⟨Sum.inr l, h⟩ => z.2 ⟨l, h⟩,
      fun y => by funext l; obtain ⟨l | l, h⟩ := l <;> rfl, fun z => rfl⟩)
    fun _ => rfl
end Two
theorem sum_unit_two {E : Type} [Fintype E] [DecidableEq E] (n : E → ℕ)
    (g : (∀ e, Fin 2 → Fin (n e)) → K) :
    ∑ z : ∀ e, Fin 2 → Fin (n e), g z * ∏ e, (unit K (Fin 2) (n e)).val (z e) =
      ∑ l : ∀ e, Fin (n e), g fun e _ => l e := by
  symm
  refine Finset.sum_of_injOn (fun l e _ => l e) (fun l _ l' _ h => ?_) (fun _ _ => by simp)
    (fun z _ hz => ?_) (fun l _ => ?_)
  · funext e
    exact congr_fun (congr_fun h e) 0
  · have : ∃ e, ¬ ∀ i j, z e i = z e j := by
      by_contra hcon
      push Not at hcon
      exact hz ⟨fun e => z e 0, by simp, funext fun e => funext fun i => hcon e 0 i⟩
    obtain ⟨e, he⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ e), mul_zero]
    exact if_neg he
  · rw [Finset.prod_eq_one, mul_one]
    intro e _
    exact if_pos fun _ _ => rfl
theorem Restr.of_network {E κ : Type} [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ]
    {M : κ → Type} [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    (π : J → I) (ξ : V → I) (s : Ten K J) (Λ : E → Type) [∀ e, Fintype (Λ e)] (a b : E → V)
    (t : ∀ k, Ten K (M k)) (ρ : ∀ k, M k → V)
    (T : V → (∀ j, s.ι j) → (∀ e, Λ e) → (∀ k m, (t k).ι m) → K)
    (hT : ∀ v x x' l l' y y', (∀ j, π j = ξ v → x j = x' j) →
      (∀ e, a e = v ∨ b e = v → l e = l' e) → (∀ k m, ρ k m = v → y k m = y' k m) →
      T v x l y = T v x' l' y')
    (h : ∀ x, s.val x = ∑ l : ∀ e, Λ e, ∑ y : ∀ k m, (t k).ι m,
      (∏ v, T v x l y) * ∏ k, (t k).val (y k)) :
    Restr (Ten.push π s)
      (Ten.prod (fun e => wire K (Fintype.card (Λ e)) (ξ (a e)) (ξ (b e))) *
        Ten.prod (fun k => Ten.push (fun m => ξ (ρ k m)) (t k))) := by
  classical
  let n : E → ℕ := fun e => Fintype.card (Λ e)
  let eq : ∀ e, Fin (n e) ≃ Λ e := fun e => (Fintype.equivFin (Λ e)).symm
  let U : Ten K (Σ _ : E, Fin 2) := outer fun e => unit K (Fin 2) (n e)
  let ρ' : (Σ _ : E, Fin 2) ⊕ (Σ k, M k) → V :=
    Sum.elim (fun l => ![a l.1, b l.1] l.2) (fun l => ρ l.1 l.2)
  let T' : V → (∀ j, s.ι j) → (∀ l, (outer₂ U (outer t)).ι l) → K := fun v x y =>
    T v x (fun e => eq e (if a e = v then y (Sum.inl ⟨e, 0⟩) else y (Sum.inl ⟨e, 1⟩)))
      (fun k m => y (Sum.inr ⟨k, m⟩))
  have key : Restr (Ten.push π s) (Ten.push (fun l => ξ (ρ' l)) (outer₂ U (outer t))) := by
    refine Restr.of_contract π ξ ρ' s (outer₂ U (outer t)) T' (fun v x x' y y' hx hy => ?_)
      fun x => ?_
    · refine hT v _ _ _ _ _ _ hx (fun e he => ?_) fun k m hm => hy (Sum.inr ⟨k, m⟩) hm
      by_cases ha : a e = v
      · simp only [ha]
        exact congr_arg (eq e) (hy (Sum.inl ⟨e, 0⟩) ha)
      · simp only [ha]
        exact congr_arg (eq e) (hy (Sum.inl ⟨e, 1⟩) (he.resolve_left ha))
    · rw [h]
      let Φ : (∀ l, (outer₂ U (outer t)).ι l) ≃
          (∀ e, Fin 2 → Fin (n e)) × (∀ k m, (t k).ι m) :=
        ⟨fun y => (fun e i => y (Sum.inl ⟨e, i⟩), fun k m => y (Sum.inr ⟨k, m⟩)),
          fun z l => match l with
            | Sum.inl l => z.1 l.1 l.2
            | Sum.inr l => z.2 l.1 l.2,
          fun y => by funext l; rcases l with l | l <;> rfl, fun z => rfl⟩
      let g : (∀ e, Fin 2 → Fin (n e)) → (∀ k m, (t k).ι m) → K := fun z y =>
        (∏ v, T v x (fun e => eq e (if a e = v then z e 0 else z e 1)) y) *
          ∏ k, (t k).val (y k)
      have e1 : ∑ y, (∏ v, T' v x y) * (outer₂ U (outer t)).val y =
          ∑ z : (∀ e, Fin 2 → Fin (n e)) × (∀ k m, (t k).ι m),
            g z.1 z.2 * ∏ e, (unit K (Fin 2) (n e)).val (z.1 e) := by
        refine Fintype.sum_equiv Φ _ _ fun y => ?_
        show (∏ v, T' v x y) * ((∏ e, (unit K (Fin 2) (n e)).val ((Φ y).1 e)) *
          ∏ k, (t k).val ((Φ y).2 k)) = (∏ v, T' v x y) * (∏ k, (t k).val ((Φ y).2 k)) *
            ∏ e, (unit K (Fin 2) (n e)).val ((Φ y).1 e)
        ring
      have e2 : ∀ y : ∀ k m, (t k).ι m,
          ∑ z : ∀ e, Fin 2 → Fin (n e), g z y * ∏ e, (unit K (Fin 2) (n e)).val (z e) =
            ∑ l : ∀ e, Λ e, (∏ v, T v x l y) * ∏ k, (t k).val (y k) := by
        intro y
        rw [sum_unit_two n fun z => g z y]
        refine Fintype.sum_equiv (Equiv.piCongrRight eq) _ _ fun l => ?_
        simp only [g, ite_self]
        rfl
      rw [e1, Fintype.sum_prod_type_right, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (e2 y).symm
  refine key.trans ((Equi.push_outer₂ _ U (outer t)).1.trans (Restr.mul ?_ ?_))
  · refine (Equi.push_outer (fun l : Σ _ : E, Fin 2 => ξ (ρ' (Sum.inl l))) _).1.trans
      (Restr.prod fun e => ?_)
    have : (fun m => ξ (ρ' (Sum.inl ⟨e, m⟩))) = ![ξ (a e), ξ (b e)] := by
      funext m
      fin_cases m <;> rfl
    rw [this]
    exact Restr.refl _
  · exact (Equi.push_outer (fun l : Σ k, M k => ξ (ρ' (Sum.inr l))) t).1
theorem Restr.of_edges {E : Type} [Fintype E] [DecidableEq E]
    (π : J → I) (ξ : V → I) (s : Ten K J) (Λ : E → Type) [∀ e, Fintype (Λ e)] (a b : E → V)
    (T : V → (∀ j, s.ι j) → (∀ e, Λ e) → K)
    (hT : ∀ v x x' l l', (∀ j, π j = ξ v → x j = x' j) →
      (∀ e, a e = v ∨ b e = v → l e = l' e) → T v x l = T v x' l')
    (h : ∀ x, s.val x = ∑ l : ∀ e, Λ e, ∏ v, T v x l) :
    Restr (Ten.push π s) (Ten.prod fun e => wire K (Fintype.card (Λ e)) (ξ (a e)) (ξ (b e))) := by
  have := Restr.of_network (κ := Empty) (M := fun _ => Empty) π ξ s Λ a b
    (fun k => k.elim) (fun k => k.elim) (fun v x l _ => T v x l)
    (fun v x x' l l' _ _ hx hl _ => hT v x x' l l' hx hl)
    (fun x => by rw [h]; refine Finset.sum_congr rfl fun l _ => ?_
                 rw [Fintype.sum_unique]; simp)
  exact this.trans (((Equi.refl _).mul (Equi.prod_empty _)).trans (Equi.mul_one _)).1
end Ten
end Ov
end

-- Ov.Core.Unit
section
namespace Ov
open Finset
theorem eq_rpow_of_mul_mono (f : ℕ → ℝ) (h1 : ∀ n, 1 ≤ n → 1 ≤ f n)
    (hmul : ∀ m n, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n)
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → f m ≤ f n) (n : ℕ) (hn : 1 ≤ n) :
    f n = (n : ℝ) ^ Real.logb 2 (f 2) := by
  have hone : f 1 = 1 := by
    have := hmul 1 1 le_rfl le_rfl
    have h0 := h1 1 le_rfl
    nlinarith
  have hpow : ∀ m, 1 ≤ m → ∀ k, f (m ^ k) = f m ^ k := by
    intro m hm k
    induction k with
    | zero => simpa using hone
    | succ k ih => rw [pow_succ, hmul _ _ (Nat.one_le_pow _ _ hm) hm, ih, pow_succ]
  have hfpos : ∀ m, 1 ≤ m → 0 < f m := fun m hm => lt_of_lt_of_le one_pos (h1 m hm)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set a := Real.log (f 2) with ha
  have ha0 : 0 ≤ a := Real.log_nonneg (h1 2 (by norm_num))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set x := Real.log (f n) * Real.log 2 - a * Real.log n with hx
  have key : ∀ k : ℕ, |(k : ℝ) * x| ≤ a * Real.log 2 := by
    intro k
    set m := Nat.log 2 (n ^ k)
    have hnk : n ^ k ≠ 0 := pow_ne_zero _ (by omega)
    have hm1 : 2 ^ m ≤ n ^ k := Nat.pow_log_le_self 2 hnk
    have hm2 : n ^ k ≤ 2 ^ (m + 1) := (Nat.lt_pow_succ_log_self (by norm_num) _).le
    have f1 : f 2 ^ m ≤ f n ^ k := by
      rw [← hpow 2 (by norm_num), ← hpow n hn]
      exact hmono _ _ (Nat.one_le_two_pow) hm1
    have f2 : f n ^ k ≤ f 2 ^ (m + 1) := by
      rw [← hpow 2 (by norm_num), ← hpow n hn]
      exact hmono _ _ (Nat.one_le_pow _ _ hn) hm2
    have g1 : (m : ℝ) * a ≤ k * Real.log (f n) := by
      have := Real.log_le_log (pow_pos (hfpos 2 (by norm_num)) m) f1
      rwa [Real.log_pow, Real.log_pow] at this
    have g2 : (k : ℝ) * Real.log (f n) ≤ (m + 1) * a := by
      have := Real.log_le_log (pow_pos (hfpos n hn) k) f2
      rw [Real.log_pow, Real.log_pow] at this
      exact_mod_cast this
    have g3 : (m : ℝ) * Real.log 2 ≤ k * Real.log n := by
      have : ((2 : ℝ) ^ m) ≤ (n : ℝ) ^ k := by exact_mod_cast hm1
      have := Real.log_le_log (by positivity) this
      rwa [Real.log_pow, Real.log_pow] at this
    have g4 : (k : ℝ) * Real.log n ≤ (m + 1) * Real.log 2 := by
      have : ((n : ℝ) ^ k) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hm2
      have := Real.log_le_log (by positivity) this
      rw [Real.log_pow, Real.log_pow] at this
      exact_mod_cast this
    rw [abs_le]
    constructor
    · have e1 := mul_le_mul_of_nonneg_right g1 hl2.le
      have e2 := mul_le_mul_of_nonneg_left g4 ha0
      rw [hx]
      nlinarith
    · have e1 := mul_le_mul_of_nonneg_right g2 hl2.le
      have e2 := mul_le_mul_of_nonneg_left g3 ha0
      rw [hx]
      nlinarith
  have hx0 : x = 0 := by
    by_contra hne
    have hxp : 0 < |x| := abs_pos.2 hne
    obtain ⟨k, hk⟩ := exists_nat_gt (a * Real.log 2 / |x|)
    have := key k
    rw [abs_mul, Nat.abs_cast] at this
    rw [div_lt_iff₀ hxp] at hk
    linarith
  have hfin : Real.log (f n) = Real.logb 2 (f 2) * Real.log n := by
    rw [Real.logb, div_mul_eq_mul_div, eq_div_iff hl2.ne']
    linarith
  rw [Real.rpow_def_of_pos hnpos, mul_comm, ← hfin, Real.exp_log (hfpos n hn)]
namespace Ten
variable {K : Type} [Field K] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
theorem unit_val_of {r : ℕ} {x : J → Fin r} (h : ∀ i j, x i = x j) : (unit K J r).val x = 1 :=
  if_pos h
theorem unit_val_not {r : ℕ} {x : J → Fin r} (h : ¬ ∀ i j, x i = x j) :
    (unit K J r).val x = 0 :=
  if_neg h
theorem unit_val_congr {L : Type} [Fintype L] [DecidableEq L] {r r' : ℕ} {x : J → Fin r}
    {y : L → Fin r'} (h : (∀ i j, x i = x j) ↔ ∀ i j, y i = y j) :
    (unit K J r).val x = (unit K L r').val y := by
  by_cases hx : ∀ i j, x i = x j
  · rw [unit_val_of hx, unit_val_of (h.1 hx)]
  · rw [unit_val_not hx, unit_val_not fun hy => hx (h.2 hy)]
theorem Restr.unit_mono {m n : ℕ} (h : m ≤ n) : Restr (unit K J m) (unit K J n) :=
  Restr.of_map' (fun _ => Fin.castLE h) fun x =>
    unit_val_congr (x := x) (y := fun p => Fin.castLE h (x p))
      ⟨fun hx i j => congr_arg _ (hx i j), fun hx i j => Fin.castLE_injective h (hx i j)⟩
theorem Equi.unit_mul (m n : ℕ) : Equi (unit K J (m * n)) (unit K J m * unit K J n) :=
  Equi.symm <| Equi.of_equiv (fun _ => finProdFinEquiv) fun x => by
    change J → Fin m × Fin n at x
    show (unit K J m).val (fun p => (x p).1) * (unit K J n).val (fun p => (x p).2) =
      (unit K J (m * n)).val fun p => finProdFinEquiv (x p)
    by_cases h1 : ∀ i j, (x i).1 = (x j).1
    · by_cases h2 : ∀ i j, (x i).2 = (x j).2
      · rw [unit_val_of h1, unit_val_of h2, unit_val_of, _root_.mul_one]
        exact fun i j => congr_arg _ (Prod.ext (h1 i j) (h2 i j))
      · have hn : ¬ ∀ i j, finProdFinEquiv (x i) = finProdFinEquiv (x j) := fun h =>
          h2 fun i j => (Prod.ext_iff.1 (finProdFinEquiv.injective (h i j))).2
        rw [unit_val_not hn, unit_val_not h2, mul_zero]
    · have hn : ¬ ∀ i j, finProdFinEquiv (x i) = finProdFinEquiv (x j) := fun h =>
        h1 fun i j => (Prod.ext_iff.1 (finProdFinEquiv.injective (h i j))).1
      rw [unit_val_not hn, unit_val_not h1, zero_mul]
theorem Equi.unit_one : Equi (unit K J 1) 1 :=
  Equi.of_equiv (fun _ => show Fin 1 ≃ Unit from Equiv.ofUnique _ _) fun x => by
    exact unit_val_of fun i j => Subsingleton.elim (α := Fin 1) _ _
theorem Equi.push_unit {L : Type} [Fintype L] [DecidableEq L] (ρ : L → J) (hρ : ρ.Surjective)
    (n : ℕ) : Equi (Ten.push ρ (unit K L n)) (unit K J n) := by
  classical
  constructor
  · let w : ∀ q, ({l : L // ρ l = q} → Fin n) → K := fun q a =>
      if ∀ l l', a l = a l' then 1 else 0
    refine Restr.of_map w (fun q a => a ⟨(hρ q).choose, (hρ q).choose_spec⟩) fun x => ?_
    change ∀ q, {l : L // ρ l = q} → Fin n at x
    show (unit K L n).val (fun l => x (ρ l) ⟨l, rfl⟩) =
      (∏ q, w q (x q)) *
        (unit K J n).val fun q => x q ⟨(hρ q).choose, (hρ q).choose_spec⟩
    have cast : ∀ l q (h' : ρ l = q), x (ρ l) ⟨l, rfl⟩ = x q ⟨l, h'⟩ := by rintro l _ rfl; rfl
    by_cases h : ∀ l l', x (ρ l) ⟨l, rfl⟩ = x (ρ l') ⟨l', rfl⟩
    · rw [unit_val_of h, unit_val_of, Finset.prod_eq_one, _root_.mul_one]
      · rintro q -
        refine if_pos (show ∀ l l', x q l = x q l' from fun l l' => ?_)
        rw [← cast l.1 q l.2, ← cast l'.1 q l'.2]
        exact h _ _
      · intro q q'
        rw [← cast _ _ (hρ q).choose_spec, ← cast _ _ (hρ q').choose_spec]
        exact h _ _
    · rw [unit_val_not h]
      by_cases h1 : ∀ q l l', x q l = x q l'
      · rw [unit_val_not, mul_zero]
        intro h2
        refine h fun i j => ?_
        rw [h1 (ρ i) ⟨i, rfl⟩ ⟨_, (hρ (ρ i)).choose_spec⟩,
          h1 (ρ j) ⟨j, rfl⟩ ⟨_, (hρ (ρ j)).choose_spec⟩]
        exact h2 _ _
      · push Not at h1
        obtain ⟨q, l, l', hq⟩ := h1
        rw [Finset.prod_eq_zero (Finset.mem_univ q), zero_mul]
        exact if_neg (show ¬ ∀ l l', x q l = x q l' from fun h => hq (h l l'))
  · refine Restr.of_map' (fun q a _ => a) fun x => ?_
    refine unit_val_congr (x := x) (y := fun l => x (ρ l)) ⟨fun h i j => h _ _, fun h i j => ?_⟩
    obtain ⟨i, rfl⟩ := hρ i
    obtain ⟨j, rfl⟩ := hρ j
    exact h i j
theorem Equi.push_unit_congr {L : Type} [Fintype L] [DecidableEq L] (π : J → I) (π' : L → I)
    (h : Set.range π = Set.range π') (n : ℕ) :
    Equi (Ten.push π (unit K J n)) (Ten.push π' (unit K L n)) := by
  classical
  have key : ∀ {L : Type} [Fintype L] [DecidableEq L] (π' : L → I) (S : Finset I)
      (_ : Set.range π' = S),
      Equi (Ten.push π' (unit K L n)) (Ten.push (fun q : S => (q : I)) (unit K S n)) := by
    intro L _ _ π' S hS
    let ρ : L → S := fun l => ⟨π' l, by
      have : π' l ∈ (S : Set I) := hS ▸ Set.mem_range_self l
      exact this⟩
    have hρ : ρ.Surjective := by
      rintro ⟨q, hq⟩
      have : q ∈ Set.range π' := hS ▸ (show q ∈ (S : Set I) from hq)
      obtain ⟨l, hl⟩ := this
      exact ⟨l, Subtype.ext hl⟩
    exact ((Equi.push_push (fun q : S => (q : I)) ρ (unit K L n)).symm.trans
      ((Equi.push_unit ρ hρ n).push _))
  exact (key π (Set.toFinset (Set.range π)) (by simp)).trans
    (key π' (Set.toFinset (Set.range π)) (by simp [h])).symm
theorem Restr.push_const (q : I) (t : Ten K J) : Restr (Ten.push (fun _ => q) t) 1 := by
  classical
  refine Restr.of_map (fun p a => if h : q = p then t.val fun j => a ⟨j, h⟩ else 1)
    (fun _ _ => ()) fun x => ?_
  have key : ∀ f : ∀ p, ∀ j : {j : J // q = p}, t.ι j.1, t.val (fun j => f q ⟨j, rfl⟩) =
      ∏ p, if h : q = p then t.val fun j => f p ⟨j, h⟩ else 1 := by
    intro f
    rw [Finset.prod_eq_single q]
    · simp
    · intro p _ hp
      rw [dif_neg fun h => hp h.symm]
    · simp
  exact (key x).trans (_root_.mul_one _).symm
theorem Equi.wire_comm (n : ℕ) (p q : I) : Equi (wire K n p q) (wire K n q p) :=
  Equi.push_unit_congr _ _ (by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_cons]
    simp [Set.pair_comm]) n
theorem Restr.wire_self (n : ℕ) (p : I) : Restr (wire K n p p) 1 := by
  have : (![p, p] : Fin 2 → I) = fun _ => p := by
    funext i; fin_cases i <;> rfl
  rw [wire, this]
  exact Restr.push_const p _
theorem Equi.wire_mul (m n : ℕ) (p q : I) :
    Equi (wire K (m * n) p q) (wire K m p q * wire K n p q) :=
  ((Equi.unit_mul m n).push _).trans (Equi.push_mul _ _ _)
theorem Equi.wire_one (p q : I) : Equi (wire K 1 p q) 1 :=
  (Equi.unit_one.push _).trans (Equi.push_one _)
private def tr {n : ℕ} (v : Fin 3) (x l : Fin 2 → Fin n) : K :=
  if v = 0 then (if x 0 = l 0 then 1 else 0) else
    if v = 1 then (if l 0 = l 1 then 1 else 0) else (if x 1 = l 1 then 1 else 0)
private theorem tr_sum {n : ℕ} (x : Fin 2 → Fin n) :
    (unit K (Fin 2) n).val x = ∑ l : Fin 2 → Fin n, ∏ v, tr (K := K) v x l := by
  rw [Finset.sum_eq_single (fun _ => x 0)]
  · rcases eq_or_ne (x 0) (x 1) with h | h
    · rw [unit_val_of (by simp [Fin.forall_fin_two, h])]
      simp [tr, h]
    · rw [unit_val_not (by simp [Fin.forall_fin_two, h])]
      simp [Fin.prod_univ_succ, tr, h.symm]
  · intro l _ hl
    by_cases h0 : x 0 = l 0
    · by_cases h1 : l 0 = l 1
      · refine absurd (funext fun i => ?_) hl
        fin_cases i
        · exact h0.symm
        · exact (h0.trans h1).symm
      · simp [Fin.prod_univ_succ, tr, h1]
    · simp [Fin.prod_univ_succ, tr, h0]
  · simp
theorem Restr.wire_trans (n : ℕ) (p q r : I) :
    Restr (wire K n p q) (wire K n p r * wire K n r q) := by
  classical
  have h := Restr.of_edges (V := Fin 3) (E := Fin 2) (J := Fin 2) (K := K) ![p, q] ![p, r, q]
    (unit K (Fin 2) n) (fun _ => Fin n) ![0, 1] ![1, 2] tr
    (by
      intro v x x' l l' hx hl
      change Fin 2 → Fin n at x x'
      fin_cases v
      · have h0 : x 0 = x' 0 := hx 0 rfl
        have h1 := hl 0 (Or.inl rfl)
        simp [tr, h0, h1]
      · have h0 := hl 0 (Or.inr rfl)
        have h1 := hl 1 (Or.inl rfl)
        simp [tr, h0, h1]
      · have h0 : x 1 = x' 1 := hx 1 rfl
        have h1 := hl 1 (Or.inr rfl)
        simp [tr, h0, h1]) tr_sum
  refine h.trans ((Equi.prod_fin_two _).1.trans ?_)
  simp only [Fintype.card_fin]
  exact Restr.refl _
theorem Restr.move (π π' : J → I) (t : Ten K J) :
    Restr (Ten.push π t)
      (Ten.prod (fun j => wire K (Fintype.card (t.ι j)) (π j) (π' j)) * Ten.push π' t) := by
  classical
  have h := Restr.of_network (V := J ⊕ J) (E := J) (κ := Unit) (M := fun _ => J) π
    (Sum.elim π π') t t.ι Sum.inl Sum.inr (fun _ => t) (fun _ j => Sum.inr j)
    (fun v x l y => match v with
      | Sum.inl j => if x j = l j then 1 else 0
      | Sum.inr j => if l j = y () j then 1 else 0)
    (by
      intro v x x' l l' y y' hx hl hy
      rcases v with j | j
      · simp only [hx j rfl, hl j (Or.inl rfl)]
      · simp only [hl j (Or.inr rfl), hy () j rfl])
    (by
      intro x
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single (fun _ => x)]
        · simp
        · intro y _ hy
          have : ∃ j, ¬ x j = y () j := by
            by_contra hcon
            push Not at hcon
            exact hy (funext fun _ => funext fun j => (hcon j).symm)
          obtain ⟨j, hj⟩ := this
          rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inr j)) (if_neg hj), zero_mul]
        · simp
      · intro l _ hl
        have : ∃ j, ¬ x j = l j := by
          by_contra hcon
          push Not at hcon
          exact hl (funext fun j => (hcon j).symm)
        obtain ⟨j, hj⟩ := this
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inl j)) (if_neg hj), zero_mul]
      · simp)
  refine h.trans (Restr.mul (Restr.refl _) ?_)
  exact (Equi.prod_unique _).1
end Ten
namespace Spec
open Ten
variable {K : Type} [Field K] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (F : Spec K I)
theorem one_le_unit [Nonempty I] (π : J → I) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ F.F (Ten.push π (unit K J n)) := by
  refine F.one_le (y := fun _ _ => ⟨0, hn⟩) ?_
  show ite _ _ _ ≠ (0 : K)
  simp
theorem unit_le [Nonempty J] (π : J → I) (n : ℕ) : F.F (Ten.push π (unit K J n)) ≤ n := by
  have h : SumRestr (unit K J n) (fun _ : Fin n => (1 : Ten K J)) :=
    RankLE.sumRestr (Restr.refl (unit K J n))
  have := F.le_sum _ _ (h.push π)
  simpa [F.congr (Equi.push_one π), F.one] using this
end Spec
end Ov
end

-- Nc.PermCoeff
section
namespace Nc
open Finset MvPolynomial
variable {R : Type*} [CommRing R]
noncomputable def ones (C : Type*) [Fintype C] : C →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
@[simp] theorem ones_apply {C : Type*} [Fintype C] (c : C) : ones C c = 1 := rfl
section Bij
variable {C I : Type*} [Fintype C] [Fintype I]
theorem sum_single_eq_ones [DecidableEq C] (f : I → C) :
    (∑ i, Finsupp.single (f i) 1 = ones C) ↔ Function.Bijective f := by
  classical
  have hap : ∀ c, (∑ i, Finsupp.single (f i) 1 : C →₀ ℕ) c = #{i | f i = c} := by
    intro c
    rw [Finsupp.finsetSum_apply, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]
  rw [Function.bijective_iff_existsUnique]
  constructor
  · intro h c
    have := hap c
    rw [h, ones_apply] at this
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 this.symm
    refine ⟨i, ?_, fun j hj => ?_⟩
    · have : i ∈ ({i | f i = c} : Finset I) := by rw [hi]; simp
      simpa using this
    · have : j ∈ ({i | f i = c} : Finset I) := by simpa using hj
      rw [hi] at this
      simpa using this
  · intro h
    ext c
    rw [hap, ones_apply, Finset.card_eq_one]
    obtain ⟨i, hi, hu⟩ := h c
    refine ⟨i, ?_⟩
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hu j, fun e => e ▸ hi⟩
variable {N J κ : Type*} [Fintype N] [Fintype J] [Fintype κ] [DecidableEq N]
open scoped Classical in
theorem coeff_ones_prod (w : N → κ → R) (g : N → κ → J → C) :
    coeff (ones C) (∏ i, ∑ a, MvPolynomial.C (w i a) * ∏ j, (X (g i a j) : MvPolynomial C R)) =
      ∑ f : N → κ, if Function.Bijective (fun p : N × J => g p.1 (f p.1) p.2) then ∏ i, w i (f i)
        else 0 := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, coeff_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← Fintype.prod_prod_type'
    (f := fun i j => (X (g i (f i) j) : MvPolynomial C R))]
  have : (∏ p : N × J, (X (g p.1 (f p.1) p.2) : MvPolynomial C R)) =
      monomial (∑ p : N × J, Finsupp.single (g p.1 (f p.1) p.2) 1) 1 := by
    rw [monomial_sum_one]
    rfl
  rw [this, coeff_monomial]
  simp only [sum_single_eq_ones (fun p : N × J => g p.1 (f p.1) p.2)]
  split_ifs <;> simp
open scoped Classical in
theorem sum_perm_eq [DecidableEq C] (w : C → C → R) :
    ∑ σ : Equiv.Perm C, ∏ i, w i (σ i) =
      ∑ f : C → C, if Function.Bijective f then ∏ i, w i (f i) else 0 := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (i := fun f hf => Equiv.ofBijective f (Finset.mem_filter.1 hf).2)
    (j := fun σ _ => (σ : C → C)) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro σ _
    simp only [mem_filter, mem_univ, true_and]
    exact σ.bijective
  · intros; rfl
  · intros; ext; rfl
  · intros; rfl
theorem permanent_eq_coeff [DecidableEq C] (M : Matrix C C R) :
    M.permanent = coeff (ones C) (∏ i, ∑ j, MvPolynomial.C (M i j) * (X j : MvPolynomial C R)) := by
  classical
  have h := coeff_ones_prod (N := C) (J := Unit) (κ := C) (C := C) (fun i j => M i j) (fun _ a _ => a)
  have h2 : M.permanent = ∑ σ : Equiv.Perm C, ∏ i, M i (σ i) := by
    rw [← Matrix.permanent_transpose]
    rfl
  simp only [Finset.univ_unique, Finset.prod_singleton] at h
  rw [h, h2]
  refine (sum_perm_eq (fun i j => M i j)).trans (Finset.sum_congr rfl fun f _ => ?_)
  have hiff : Function.Bijective f ↔ Function.Bijective fun p : C × Unit => f p.1 :=
    ⟨fun hb => hb.comp (Equiv.prodPUnit C).bijective, fun hb => hb.comp (Equiv.prodPUnit C).symm.bijective⟩
  by_cases hb : Function.Bijective f
  · rw [if_pos hb, if_pos (hiff.1 hb)]
  · rw [if_neg hb, if_neg (fun h' => hb (hiff.2 h'))]
end Bij
section Squares
variable {C : Type*} [Fintype C]
variable (C R) in
noncomputable def sqIdeal : Ideal (MvPolynomial C R) := Ideal.span (Set.range fun c => X c * X c)
theorem coeff_ones_of_mem {p : MvPolynomial C R} (h : p ∈ sqIdeal R C) : coeff (ones C) p = 0 := by
  classical
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← mul_assoc, coeff_mul_X', coeff_mul_X']
  simp [Finsupp.mem_support_iff]
theorem coeff_ones_congr {p q : MvPolynomial C R}
    (h : Ideal.Quotient.mk (sqIdeal R C) p = Ideal.Quotient.mk (sqIdeal R C) q) :
    coeff (ones C) p = coeff (ones C) q := by
  have := coeff_ones_of_mem (Ideal.Quotient.eq.1 h)
  rwa [coeff_sub, sub_eq_zero] at this
omit [Fintype C] in
theorem mk_X_sq (c : C) : Ideal.Quotient.mk (sqIdeal R C) (X c) ^ 2 = 0 := by
  rw [sq, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨c, rfl⟩)
omit [Fintype C] in
theorem mk_gadget (h : R) (hh : h * 2 = 1) (p q r s : C) :
    Ideal.Quotient.mk (sqIdeal R C)
      ((MvPolynomial.C h * X p + MvPolynomial.C h * X q + MvPolynomial.C h * X r - MvPolynomial.C h * X s) *
        (X p + X q - X r + X s)) = Ideal.Quotient.mk (sqIdeal R C) (X p * X q + X r * X s) := by
  simp only [map_mul, map_add, map_sub]
  have h1 := mk_X_sq (R := R) p
  have h2 := mk_X_sq (R := R) q
  have h3 := mk_X_sq (R := R) r
  have h4 := mk_X_sq (R := R) s
  have h5 : Ideal.Quotient.mk (sqIdeal R C) (MvPolynomial.C h) * 2 = 1 := by
    rw [← map_ofNat (Ideal.Quotient.mk (sqIdeal R C)) 2, ← map_mul, ← map_ofNat MvPolynomial.C 2,
      ← map_mul, hh, map_one, map_one]
  generalize Ideal.Quotient.mk (sqIdeal R C) (X p) = p at *
  generalize Ideal.Quotient.mk (sqIdeal R C) (X q) = q at *
  generalize Ideal.Quotient.mk (sqIdeal R C) (X r) = r at *
  generalize Ideal.Quotient.mk (sqIdeal R C) (X s) = s at *
  generalize Ideal.Quotient.mk (sqIdeal R C) (MvPolynomial.C h) = e at *
  linear_combination e * h1 + e * h2 - e * h3 - e * h4 + (p * q + r * s) * h5
end Squares
end Nc
end

-- Nc.PermGrid
section
namespace Nc
open Finset MvPolynomial
variable {R : Type*} [CommRing R]
variable {N : Type*} [Fintype N] [DecidableEq N]
def pick (σ : Equiv.Perm N) (s : N → Bool) (n : N) : N := if s n then n else σ n
omit [Fintype N] [DecidableEq N] in
theorem pick_injective {σ : Equiv.Perm N} {s : N → Bool} (h : ∀ n, s (σ n) = s n) :
    Function.Injective (pick σ s) := by
  intro n m e
  unfold pick at e
  rcases hn : s n <;> rcases hm : s m <;> simp only [hn, hm, if_true, if_false, Bool.false_eq_true] at e
  · exact σ.injective e
  · have := h n
    rw [e, hn, hm] at this
    cases this
  · have := h m
    rw [← e, hn, hm] at this
    cases this
  · exact e
omit [DecidableEq N] in
theorem inv_of_pick_injective {σ : Equiv.Perm N} {s : N → Bool} (h : Function.Injective (pick σ s)) (n : N) :
    s (σ n) = s n := by
  rcases hn : s n <;> rcases hm : s (σ n)
  · rfl
  · have : pick σ s n = pick σ s (σ n) := by simp [pick, hn, hm]
    have := h this
    rw [← this, hn] at hm
    cases hm
  · obtain ⟨m, hm'⟩ := (Finite.injective_iff_surjective.1 h) (σ n)
    unfold pick at hm'
    rcases hs : s m <;> simp only [hs, if_true, if_false, Bool.false_eq_true] at hm'
    · have := σ.injective hm'
      rw [this, hn] at hs
      cases hs
    · rw [hm', hm] at hs
      cases hs
  · rfl
def slot (σ ρ : Equiv.Perm N) (n : N) (a : Bool × Bool × Bool) : Option Bool → N × Option Bool
  | none => (if a.1 then n else σ n, none)
  | some true => (n, some a.1)
  | some false => (if a.2.1 then n else ρ n, some !a.2.2)
omit [DecidableEq N] in
theorem slot_bijective (σ ρ : Equiv.Perm N) (s r q : N → Bool) :
    Function.Bijective (fun p : N × Option Bool => slot σ ρ p.1 (s p.1, r p.1, q p.1) p.2) ↔
      (∀ n, s (σ n) = s n) ∧ (∀ n, r (ρ n) = r n) ∧ ∀ n, s (pick ρ r n) = q n := by
  constructor
  · rintro ⟨h, -⟩
    have h3 : ∀ n, s (pick ρ r n) = q n := by
      intro n
      by_contra hne
      have : ((n, some false) : N × Option Bool) = (pick ρ r n, some true) := by
        apply h
        simp only [slot, pick] at hne ⊢
        congr 2
        revert hne
        generalize s _ = x
        generalize q n = y
        revert x y
        decide
      simp at this
    refine ⟨fun n => inv_of_pick_injective (fun n m e => ?_) n,
      fun n => inv_of_pick_injective (fun n m e => ?_) n, h3⟩
    · have : ((n, none) : N × Option Bool) = (m, none) := h (by
        simp only [slot]
        exact congrArg (fun x => (x, none)) e)
      exact (Prod.mk.inj this).1
    · have : ((n, some false) : N × Option Bool) = (m, some false) := h (by
        simp only [slot]
        rw [← h3 n, ← h3 m, e]
        exact congrArg (fun x => (x, some !s (pick ρ r m))) e)
      exact (Prod.mk.inj this).1
  · intro ⟨h1, h2, h3⟩
    rw [← Finite.injective_iff_bijective]
    have i1 := pick_injective h1
    have i2 := pick_injective h2
    rintro ⟨n, _ | _ | _⟩ ⟨m, _ | _ | _⟩ e <;> simp only [slot, Prod.mk.injEq, reduceCtorEq, and_false,
      Option.some.injEq] at e
    · rw [i1 e.1]
    · rw [i2 e.1]
    · obtain ⟨e1, e2⟩ := e
      have := h3 n
      unfold pick at this
      rw [e1] at this
      rw [this] at e2
      exact absurd e2 (by cases q n <;> decide)
    · obtain ⟨e1, e2⟩ := e
      have := h3 m
      unfold pick at this
      rw [← e1] at this
      rw [this] at e2
      exact absurd e2 (by cases q m <;> decide)
    · rw [e.1]
def ind (c₀ : N × Option Bool) (a : R) (c : N × Option Bool) : R := if c = c₀ then a else 0
def gridMatrix (h : R) (σ ρ : Equiv.Perm N) (W : N → Bool → Bool → R) :
    Matrix (N × Option Bool) (N × Option Bool) R
  | (n, none), c => ind (n, none) h c + ind (n, some true) h c + ind (σ n, none) h c - ind (n, some false) h c
  | (n, some true), c =>
    ind (n, none) 1 c + ind (n, some true) 1 c - ind (σ n, none) 1 c + ind (n, some false) 1 c
  | (n, some false), c =>
    ind (n, some false) (W n true true) c + ind (n, some true) (W n false true) c +
      ind (ρ n, some false) (W (ρ n) true false) c + ind (ρ n, some true) (W (ρ n) false false) c
theorem sum_ind (c₀ : N × Option Bool) (a : R) :
    ∑ c, MvPolynomial.C (ind c₀ a c) * (X c : MvPolynomial (N × Option Bool) R) =
      MvPolynomial.C a * X c₀ := by
  simp [ind, apply_ite MvPolynomial.C, ite_mul]
def wt (ρ : Equiv.Perm N) (W : N → Bool → Bool → R) (n : N) (a : Bool × Bool × Bool) : R :=
  if a.2.1 then W n a.2.2 true else W (ρ n) a.2.2 false
theorem sum_row_none (h : R) (σ ρ : Equiv.Perm N) (W : N → Bool → Bool → R) (n : N) :
    ∑ c, MvPolynomial.C (gridMatrix h σ ρ W (n, none) c) * (X c : MvPolynomial (N × Option Bool) R) =
      MvPolynomial.C h * X (n, none) + MvPolynomial.C h * X (n, some true) +
        MvPolynomial.C h * X (σ n, none) - MvPolynomial.C h * X (n, some false) := by
  simp only [gridMatrix, map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_ind]
theorem sum_row_true (h : R) (σ ρ : Equiv.Perm N) (W : N → Bool → Bool → R) (n : N) :
    ∑ c, MvPolynomial.C (gridMatrix h σ ρ W (n, some true) c) * (X c : MvPolynomial (N × Option Bool) R) =
      X (n, none) + X (n, some true) - X (σ n, none) + X (n, some false) := by
  simp only [gridMatrix, map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_ind, map_one, one_mul]
theorem sum_row_false (h : R) (σ ρ : Equiv.Perm N) (W : N → Bool → Bool → R) (n : N) :
    ∑ c, MvPolynomial.C (gridMatrix h σ ρ W (n, some false) c) * (X c : MvPolynomial (N × Option Bool) R) =
      MvPolynomial.C (W n true true) * X (n, some false) + MvPolynomial.C (W n false true) * X (n, some true) +
        MvPolynomial.C (W (ρ n) true false) * X (ρ n, some false) +
        MvPolynomial.C (W (ρ n) false false) * X (ρ n, some true) := by
  simp only [gridMatrix, map_add, add_mul, Finset.sum_add_distrib, sum_ind]
theorem gridMatrix_permanent_aux (h : R) (hh : h * 2 = 1) (σ ρ : Equiv.Perm N) (W : N → Bool → Bool → R) :
    (gridMatrix h σ ρ W).permanent = coeff (ones (N × Option Bool))
      (∏ n, ∑ a, MvPolynomial.C (wt ρ W n a) * ∏ j, (X (slot σ ρ n a j) : MvPolynomial (N × Option Bool) R)) := by
  rw [permanent_eq_coeff]
  apply coeff_ones_congr
  rw [Fintype.prod_prod_type, map_prod, map_prod]
  refine Finset.prod_congr rfl fun n _ => ?_
  simp only [Fintype.prod_option, Fintype.prod_bool]
  rw [sum_row_none, sum_row_true, sum_row_false, ← mul_assoc, map_mul, mk_gadget h hh, ← map_mul]
  congr 1
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, slot, wt, if_true, if_false, Bool.false_eq_true,
    Bool.not_true, Bool.not_false]
  ring
open scoped Classical in
theorem gridMatrix_permanent (h : R) (hh : h * 2 = 1) (σ ρ : Equiv.Perm N) (W : N → Bool → Bool → R) :
    (gridMatrix h σ ρ W).permanent = ∑ s : N → Bool, ∑ r : N → Bool,
      if (∀ n, s (σ n) = s n) ∧ (∀ n, r (ρ n) = r n) then ∏ n, W n (s n) (r n) else 0 := by
  classical
  rw [gridMatrix_permanent_aux h hh, coeff_ones_prod]
  rw [← (Equiv.arrowProdEquivProdArrow N (fun _ => Bool) (fun _ => Bool × Bool)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← (Equiv.arrowProdEquivProdArrow N (fun _ => Bool) (fun _ => Bool)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (fun n => s (pick ρ r n))]
  · have key := slot_bijective σ ρ s r (fun n => s (pick ρ r n))
    simp only [implies_true, and_true] at key
    by_cases hc : (∀ n, s (σ n) = s n) ∧ (∀ n, r (ρ n) = r n)
    · rw [if_pos hc]
      refine (if_pos (key.2 hc)).trans ?_
      have e1 : ∀ n, wt ρ W n (s n, r n, s (pick ρ r n)) =
          (if r n then W n (s n) (r n) else 1) *
            (if r (ρ n) then 1 else W (ρ n) (s (ρ n)) (r (ρ n))) := by
        intro n
        rw [hc.2 n]
        rcases hr : r n <;> simp [wt, pick, hr]
      refine (Finset.prod_congr rfl fun n _ => e1 n).trans ?_
      rw [Finset.prod_mul_distrib, Equiv.prod_comp ρ (fun n => if r n then 1 else W n (s n) (r n)),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ => ?_
      split_ifs <;> simp
    · rw [if_neg hc]
      exact if_neg fun hb => hc (key.1 hb)
  · intro q _ hq
    apply if_neg
    intro hb
    apply hq
    have := (slot_bijective σ ρ s r q).1 hb
    funext n
    exact (this.2.2 n).symm
  · intro hc
    exact absurd (mem_univ _) hc
end Nc
end

-- Nc.PermSum
section
namespace Nc
open Finset MvPolynomial
section Fibres
variable {N V : Type*} [Fintype N] [DecidableEq N]
theorem exists_perm_fibres (v : N → V) : ∃ σ : Equiv.Perm N, (∀ n, v (σ n) = v n) ∧
    ∀ s : N → Bool, (∀ n, s (σ n) = s n) → ∀ n m, v n = v m → s n = s m := by
  classical
  have h : ∀ y, ∃ f : Equiv.Perm {n // v n = y}, f.IsCycleOn ((univ : Finset {n // v n = y}) : Set _) :=
    fun y => (Finset.exists_cycleOn univ).imp fun f hf => hf.1
  choose f hf using h
  let e := Equiv.sigmaFiberEquiv v
  let σ : Equiv.Perm N := (e.symm.trans (Equiv.sigmaCongrRight f)).trans e
  have hσ : ∀ n, σ n = (f (v n) ⟨n, rfl⟩).1 := fun n => rfl
  refine ⟨σ, fun n => ?_, fun s hs n m e => ?_⟩
  · rw [hσ]
    exact (f (v n) ⟨n, rfl⟩).2
  · have h1 : ∀ y, ∀ x : {n // v n = y}, s (f y x).1 = s x.1 := by
      rintro y ⟨x, rfl⟩
      rw [← hσ]
      exact hs x
    obtain ⟨i, -, hi⟩ := (hf (v m)).exists_pow_eq (mem_univ ⟨n, e⟩) (mem_univ ⟨m, rfl⟩)
    have h2 : ∀ i : ℕ, s ((f (v m) ^ i) ⟨n, e⟩).1 = s n := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, h1, ih]
    rw [← h2 i, hi]
variable {R : Type*} [CommRing R]
open scoped Classical in
theorem sum_invariant [Fintype V] [DecidableEq V] {v : N → V} (hv : Function.Surjective v) {σ : Equiv.Perm N}
    (h1 : ∀ n, v (σ n) = v n)
    (h2 : ∀ s : N → Bool, (∀ n, s (σ n) = s n) → ∀ n m, v n = v m → s n = s m) (Φ : (N → Bool) → R) :
    ∑ s : N → Bool, (if ∀ n, s (σ n) = s n then Φ s else 0) = ∑ x : V → Bool, Φ fun n => x (v n) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x _ n => x (v n)) ?_ ?_ ?_ ?_
  · intro x _
    simp [h1]
  · intro x _ y _ e
    exact hv.injective_comp_right e
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    refine ⟨fun y => s (Function.surjInv hv y), mem_univ _, ?_⟩
    funext n
    exact h2 s hs _ _ (Function.surjInv_eq hv _)
  · intros
    rfl
theorem exists_grid {K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] (v : N → V) (w : N → K)
    (hv : Function.Surjective v) (hw : Function.Surjective w) :
    ∃ σ ρ : Equiv.Perm N, (∀ n, w (ρ n) = w n) ∧ ∀ (h : R) (_ : h * 2 = 1) (W : N → Bool → Bool → R),
      (gridMatrix h σ ρ W).permanent =
        ∑ x : V → Bool, ∑ r : K → Bool, ∏ n, W n (x (v n)) (r (w n)) := by
  classical
  obtain ⟨σ, s1, s2⟩ := exists_perm_fibres v
  obtain ⟨ρ, r1, r2⟩ := exists_perm_fibres w
  refine ⟨σ, ρ, r1, fun h hh W => ?_⟩
  rw [gridMatrix_permanent h hh]
  refine Eq.trans ?_ (sum_invariant hv s1 s2 fun s => ∑ r : K → Bool, ∏ n, W n (s n) (r (w n)))
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : ∀ n, s (σ n) = s n
  · rw [if_pos hs]
    refine Eq.trans ?_ (sum_invariant hw r1 r2 fun r => ∏ n, W n (s n) (r n))
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [hs]
  · rw [if_neg hs]
    exact Finset.sum_eq_zero fun r _ => if_neg fun hc => hs hc.1
end Fibres
end Nc
end

-- Nc.PermPad
section
namespace Nc
open Finset
variable {R : Type*} [CommSemiring R]
variable {C D E : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
theorem permanent_submatrix_equiv (e : D ≃ C) (M : Matrix C C R) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Matrix.submatrix_apply, Equiv.permCongr_apply]
theorem permanent_pad (M : Matrix C C R) :
    (Matrix.fromBlocks M 0 0 (1 : Matrix E E R)).permanent = M.permanent := by
  unfold Matrix.permanent
  symm
  refine Finset.sum_of_injOn (fun τ => Equiv.Perm.sumCongr τ 1) ?_ ?_ ?_ ?_
  · intro τ _ τ' _ e
    have := Equiv.Perm.sumCongrHom_injective (α := C) (β := E) (a₁ := (τ, 1)) (a₂ := (τ', 1)) e
    exact (Prod.mk.inj this).1
  · intro τ _
    simp
  · intro σ _ hσ
    by_contra hne
    apply hσ
    have hfix : ∀ k : E, σ (Sum.inr k) = Sum.inr k := by
      intro k
      by_contra hk
      apply hne
      refine Finset.prod_eq_zero (mem_univ (Sum.inr k)) ?_
      rcases hs : σ (Sum.inr k) with c | e
      · rw [Matrix.fromBlocks_apply₁₂]
        rfl
      · rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_ne]
        rintro rfl
        exact hk hs
    have hmaps : Set.MapsTo σ (Set.range (Sum.inl : C → C ⊕ E)) (Set.range Sum.inl) := by
      rintro _ ⟨c, rfl⟩
      rcases hs : σ (Sum.inl c) with c' | e
      · exact ⟨c', rfl⟩
      · have := σ.injective (hs.trans (hfix e).symm)
        cases this
    obtain ⟨⟨τ, κ⟩, rfl⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
    have : κ = 1 := by
      ext k
      have := hfix k
      simpa using this
    subst this
    exact ⟨τ, by simp, rfl⟩
  · intro τ _
    rw [Fintype.prod_sum_type]
    simp
theorem exists_permanent_fin (M : Matrix C C R) {S : ℕ} (hS : Fintype.card C ≤ S) :
    ∃ M' : Matrix (Fin S) (Fin S) R, M'.permanent = M.permanent ∧
      ∀ i j, (M' i j = 0 ∨ M' i j = 1) ∨ ∃ c d, M' i j = M c d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hS
  let e : Fin (Fintype.card C + k) ≃ C ⊕ Fin k :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Fintype.equivFin C).symm (Equiv.refl _))
  refine ⟨(Matrix.fromBlocks M 0 0 (1 : Matrix (Fin k) (Fin k) R)).submatrix e e, ?_, fun i j => ?_⟩
  · rw [permanent_submatrix_equiv, permanent_pad]
  · rw [Matrix.submatrix_apply]
    rcases e i with c | a <;> rcases e j with d | b
    · exact Or.inr ⟨c, d, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inl rfl)
    · rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
end Nc
end

-- Nc.PermValiant
section
namespace Nc
open Finset MvPolynomial
variable {F : Type*} [Field F]
variable {ι α θ : Type*} [Fintype ι] [Fintype α] [Fintype θ] [DecidableEq ι] [DecidableEq α] [DecidableEq θ]
def IsAffine (p : MvPolynomial ι F) : Prop := (∃ b, p = C b) ∨ ∃ i a b, p = C a * X i + C b
section Proof
noncomputable def affIn (o : Option ι) : Submodule F (MvPolynomial ι F) :=
  match o with
  | none => Submodule.span F {1}
  | some i => Submodule.span F {X i, 1}
omit [Fintype ι] [DecidableEq ι] in
theorem one_mem_affIn (o : Option ι) : (1 : MvPolynomial ι F) ∈ affIn (F := F) o := by
  cases o
  · exact Submodule.subset_span rfl
  · exact Submodule.subset_span (by simp)
omit [Fintype ι] [DecidableEq ι] in
theorem C_mem_affIn (o : Option ι) (b : F) : (C b : MvPolynomial ι F) ∈ affIn (F := F) o := by
  have := (affIn (F := F) o).smul_mem b (one_mem_affIn o)
  rwa [MvPolynomial.smul_eq_C_mul, mul_one] at this
omit [Fintype ι] [DecidableEq ι] in
theorem isAffine_of_mem {o : Option ι} {p : MvPolynomial ι F} (h : p ∈ affIn (F := F) o) : IsAffine p := by
  cases o with
  | none =>
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact Or.inl ⟨b, by rw [MvPolynomial.smul_eq_C_mul, mul_one]⟩
  | some i =>
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 h
    exact Or.inr ⟨i, a, b, by rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, mul_one]⟩
end Proof
section Circuits
noncomputable def genPerm (F : Type*) [Field F] (S : ℕ) : MvPolynomial (Fin S × Fin S) F :=
  (Matrix.of fun i j => X (i, j) : Matrix (Fin S) (Fin S) (MvPolynomial (Fin S × Fin S) F)).permanent
omit [Fintype ι] [DecidableEq ι] in
theorem aeval_genPerm {S : ℕ} (M : Matrix (Fin S) (Fin S) (MvPolynomial ι F)) :
    aeval (fun p : Fin S × Fin S => M p.1 p.2) (genPerm F S) = M.permanent := by
  simp [genPerm, Matrix.permanent, map_sum, map_prod]
omit [Fintype ι] [DecidableEq ι] in
theorem Computes.aeval {κ : Type*} {p : MvPolynomial κ F} {s : ℕ} (h : Computes p s)
    (E : κ → MvPolynomial ι F) (hE : ∀ k, IsAffine (E k)) : Computes (MvPolynomial.aeval E p) (5 * s) := by
  obtain ⟨l, hl, k, hk, rfl⟩ := h
  have hblock : ∀ n, n < s → ∃ b : ℕ → MvPolynomial ι F, b 4 = MvPolynomial.aeval E (l n) ∧
      ∀ m : ℕ → MvPolynomial ι F, (∀ i < n, m (5 * i + 4) = MvPolynomial.aeval E (l i)) →
        (∀ t < 5, m (5 * n + t) = b t) → ∀ t < 5, IsStep m (5 * n + t) := by
    intro n hn
    have hconst : ∀ a : F, ∃ b : ℕ → MvPolynomial ι F, b 4 = C a ∧
      ∀ m : ℕ → MvPolynomial ι F, (∀ i < n, m (5 * i + 4) = MvPolynomial.aeval E (l i)) →
        (∀ t < 5, m (5 * n + t) = b t) → ∀ t < 5, IsStep m (5 * n + t) := fun a =>
      ⟨fun _ => C a, rfl, fun m _ hb t ht => Or.inr (Or.inl ⟨a, hb t ht⟩)⟩
    rcases hl n hn with ⟨x, hx⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
    · rw [hx, aeval_X]
      rcases hE x with ⟨b, hb⟩ | ⟨i, a, b, hab⟩
      · rw [hb]
        exact hconst b
      · rw [hab]
        refine ⟨fun t => if t = 0 then C a else if t = 1 then X i else if t = 2 then C a * X i else
          if t = 3 then C b else C a * X i + C b, rfl, fun m _ hm t ht => ?_⟩
        have h0 := hm 0 (by omega)
        have h1 := hm 1 (by omega)
        have h2 := hm 2 (by omega)
        have h3 := hm 3 (by omega)
        have h4 := hm 4 (by omega)
        simp only [if_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, one_ne_zero,
          Nat.reduceEqDiff] at h0 h1 h2 h3 h4
        interval_cases t
        · exact Or.inr (Or.inl ⟨a, h0⟩)
        · exact Or.inl ⟨i, h1⟩
        · exact Or.inr (Or.inr (Or.inr ⟨5 * n + 0, by omega, 5 * n + 1, by omega, by rw [h0, h1, h2]⟩))
        · exact Or.inr (Or.inl ⟨b, h3⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨5 * n + 2, by omega, 5 * n + 3, by omega, by rw [h2, h3, h4]⟩))
    · rw [ha, algHom_C]
      exact hconst a
    · refine ⟨fun t => if t = 4 then MvPolynomial.aeval E (l n) else 0, rfl, fun m hprev hm t ht => ?_⟩
      by_cases h4 : t = 4
      · subst h4
        refine Or.inr (Or.inr (Or.inl ⟨5 * i + 4, by omega, 5 * j + 4, by omega, ?_⟩))
        have h4 : m (5 * n + 4) = MvPolynomial.aeval E (l n) := hm 4 (by omega)
        rw [h4, hprev i hi, hprev j hj, e, map_add]
      · exact Or.inr (Or.inl ⟨0, (hm t ht).trans ((if_neg h4).trans (map_zero C).symm)⟩)
    · refine ⟨fun t => if t = 4 then MvPolynomial.aeval E (l n) else 0, rfl, fun m hprev hm t ht => ?_⟩
      by_cases h4 : t = 4
      · subst h4
        refine Or.inr (Or.inr (Or.inr ⟨5 * i + 4, by omega, 5 * j + 4, by omega, ?_⟩))
        have h4 : m (5 * n + 4) = MvPolynomial.aeval E (l n) := hm 4 (by omega)
        rw [h4, hprev i hi, hprev j hj, e, map_mul]
      · exact Or.inr (Or.inl ⟨0, (hm t ht).trans ((if_neg h4).trans (map_zero C).symm)⟩)
  choose! b hb4 hb using hblock
  refine ⟨fun q => b (q / 5) (q % 5), fun q hq => ?_, 5 * k + 4, by omega, ?_⟩
  · have hlt : q % 5 < 5 := Nat.mod_lt _ (by omega)
    have := hb (q / 5) (by omega) (fun q => b (q / 5) (q % 5)) (fun i hi => ?_) (fun t ht => ?_) (q % 5) hlt
    · rwa [Nat.div_add_mod] at this
    · have e1 : (5 * i + 4) / 5 = i := by omega
      have e2 : (5 * i + 4) % 5 = 4 := by omega
      simp only [e1, e2]
      exact hb4 i (by omega)
    · have e1 : (5 * (q / 5) + t) / 5 = q / 5 := by omega
      have e2 : (5 * (q / 5) + t) % 5 = t := by omega
      simp only [e1, e2]
  · have e1 : (5 * k + 4) / 5 = k := by omega
    have e2 : (5 * k + 4) % 5 = 4 := by omega
    simp only [e1, e2]
    exact hb4 k hk
end Circuits
end Nc
end

-- Nc.Rate.Defs
section
namespace Nc
open Finset MvPolynomial
section Approx
variable {F X : Type*} [Field F]
def Approximates (f : MvPolynomial X F) (s : ℕ) : Prop :=
  ∃ p : MvPolynomial X (LaurentSeries F), Computes p s ∧
    ∀ (d : X →₀ ℕ) (i : ℤ), i ≤ 0 → (coeff d p).coeff i = if i = 0 then coeff d f else 0
end Approx
noncomputable def genHC (F : Type*) [CommSemiring F] (m : ℕ) : MvPolynomial (Fin m × Fin m) F :=
  open Classical in ∑ σ : Equiv.Perm (Fin m) with σ.IsCycleOn Set.univ, ∏ i, X (i, σ i)
def GridComplete (F : Type) [Field F] (G : ∀ S : ℕ, MvPolynomial (Fin S × Fin S) F) (κ : ℕ) : Prop :=
  ∀ {ι N V W' : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] [Fintype W'] [DecidableEq W']
    (v : N → V) (w : N → W'), Function.Surjective v → Function.Surjective w →
    ∀ (W : N → Bool → Bool → MvPolynomial ι F) (o : W' → Option ι),
    (∀ n x r, W n x r ∈ affIn (F := F) (o (w n))) → ∀ S : ℕ, κ * Fintype.card N ≤ S →
    ∃ M : Fin S × Fin S → MvPolynomial ι F, (∀ q, IsAffine (M q)) ∧
      aeval M (G S) = ∑ x : V → Bool, ∑ r : W' → Bool, ∏ n, W n (x (v n)) (r (w n))
end Nc
namespace Nc.Price
open Ov Finset
variable {K : Type} [Field K] {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
noncomputable def hexp (F : Spec K I) (π : A → I) : ℝ :=
  Real.logb 2 (F.F (Ten.push π (Ten.unit K A 2)))
def BSum {κ : Type} [Fintype κ] (D : ℕ) (t : Ten K I) (b : κ → Ten K I) : Prop :=
  ∃ L : ∀ k p, t.ι p → (b k).ι p → Polynomial K, ∀ x, ∀ i ≤ D,
    (∑ k, ∑ y : ∀ p, (b k).ι p, (∏ p, L k p (x p) (y p)) * Polynomial.C ((b k).val y)).coeff i =
      if i = D then t.val x else 0
end Nc.Price
end

-- Paper.Tensors
section
namespace Paper
open Ov Ov.Ten Nc.Price Finset
variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I]
section Tensors
variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
theorem tensor_mul_laws (s t u : Ten K I) :
    Equi (s * t) (t * s) ∧ Equi (s * t * u) (s * (t * u)) ∧ Equi (1 * t) t ∧ Equi (t * 1) t :=
  ⟨Equi.mul_comm s t, Equi.mul_assoc s t u, Equi.one_mul t, Equi.mul_one t⟩
theorem tensor_one_restr [Nonempty I] {t : Ten K I} (ht : ∃ x, t.val x ≠ 0) : Restr 1 t :=
  Restr.one_le ht.choose_spec
theorem tensor_covered_by_ones [Nonempty I] (t : Ten K I) : ∃ r : ℕ, SumRestr t fun _ : Fin r => (1 : Ten K I) :=
  ⟨_, (rankLE_card t).sumRestr⟩
theorem tensor_push_mul (π : J → I) (s t : Ten K J) : Equi (Ten.push π (s * t)) (Ten.push π s * Ten.push π t) :=
  Equi.push_mul π s t
theorem tensor_push_comp (π : J → I) (ρ : L → J) (t : Ten K L) :
    Equi (Ten.push π (Ten.push ρ t)) (Ten.push (π ∘ ρ) t) :=
  Equi.push_push π ρ t
theorem tensor_push_id (t : Ten K I) : Equi (Ten.push id t) t := Equi.push_id t
theorem tensor_push_one (π : J → I) : Equi (Ten.push π (1 : Ten K J)) 1 := Equi.push_one π
theorem tensor_push_cover (π : J → I) :
    (∀ {κ : Type} [Fintype κ] {s : Ten K J} {b : κ → Ten K J}, SumRestr s b →
      SumRestr (Ten.push π s) fun k => Ten.push π (b k)) ∧
    ∀ {s t : Ten K J}, Restr s t → Restr (Ten.push π s) (Ten.push π t) :=
  ⟨fun h => h.push π, fun h => h.push π⟩
end Tensors
theorem def_spectral (φ : Ten K I → ℝ) :
    (∃ F : Spec K I, F.F = φ) ↔ (∀ t, 0 ≤ φ t) ∧ φ 1 = 1 ∧ (∀ s t, φ (s * t) = φ s * φ t) ∧
      ∀ (r : ℕ) (s : Ten K I) (t : Fin r → Ten K I), SumRestr s t → φ s ≤ ∑ j, φ (t j) := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F.nonneg, F.one, F.mul, fun r s t h => F.le_sum s t h⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨⟨φ, h0, h1, h2, fun {κ} _ s b h => ?_⟩, rfl⟩
    classical
    refine (h3 _ s (b ∘ (Fintype.equivFin κ).symm) (h.reindex (Fintype.equivFin κ).symm)).trans (le_of_eq ?_)
    exact Fintype.sum_equiv (Fintype.equivFin κ).symm _ _ fun _ => rfl
theorem def_spectral_values [Nonempty I] (φ : Spec K I) (t : Ten K I) :
    ((∃ x, t.val x ≠ 0) → 1 ≤ φ.F t) ∧ ((∀ x, t.val x = 0) → φ.F t = 0) :=
  ⟨fun ⟨_, hx⟩ => φ.one_le hx, φ.zero⟩
theorem def_spectral_congr (φ : Spec K I) {s t : Ten K I} :
    (Restr s t → φ.F s ≤ φ.F t) ∧ (Equi s t → φ.F s = φ.F t) :=
  ⟨φ.mono, φ.congr⟩
open Classical in
noncomputable def trivialPoint (K : Type) [Field K] (I : Type) [Fintype I] [DecidableEq I] : Spec K I where
  F t := if ∃ x, t.val x ≠ 0 then 1 else 0
  nonneg t := by split_ifs <;> norm_num
  one := if_pos ⟨fun _ => (), one_ne_zero⟩
  mul s t := by
    by_cases hs : ∃ x, s.val x ≠ 0
    · by_cases ht : ∃ x, t.val x ≠ 0
      · rw [if_pos hs, if_pos ht, if_pos, mul_one]
        obtain ⟨x, hx⟩ := hs
        obtain ⟨y, hy⟩ := ht
        exact ⟨fun p => (x p, y p), mul_ne_zero hx hy⟩
      · rw [if_neg ht, mul_zero, if_neg]
        rintro ⟨x, hx⟩
        exact ht ⟨fun p => (x p).2, right_ne_zero_of_mul hx⟩
    · rw [if_neg hs, zero_mul, if_neg]
      rintro ⟨x, hx⟩
      exact hs ⟨fun p => (x p).1, left_ne_zero_of_mul hx⟩
  le_sum {κ} _ s b h := by
    by_cases hs : ∃ x, s.val x ≠ 0
    · rw [if_pos hs]
      obtain ⟨x, hx⟩ := hs
      obtain ⟨L, hL⟩ := h
      rw [hL] at hx
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      have h1 : ∃ x, (b k).val x ≠ 0 := ⟨y, right_ne_zero_of_mul hy⟩
      calc (1 : ℝ) = if ∃ x, (b k).val x ≠ 0 then 1 else 0 := (if_pos h1).symm
        _ ≤ _ := Finset.single_le_sum
          (f := fun k => if ∃ x, (b k).val x ≠ 0 then (1 : ℝ) else 0)
          (fun k _ => by split_ifs <;> norm_num) (Finset.mem_univ k)
    · rw [if_neg hs]
      exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
noncomputable def powerPoint (φ : Spec K I) (s : ℝ) (h0 : 0 < s) (h1 : s ≤ 1) : Spec K I where
  F t := φ.F t ^ s
  nonneg t := Real.rpow_nonneg (φ.nonneg t) s
  one := by rw [φ.one, Real.one_rpow]
  mul a b := by rw [φ.mul, Real.mul_rpow (φ.nonneg a) (φ.nonneg b)]
  le_sum {κ} _ a b h := by
    classical
    refine (Real.rpow_le_rpow (φ.nonneg a) (φ.le_sum a b h) h0.le).trans ?_
    have key : ∀ S : Finset κ, (∑ k ∈ S, φ.F (b k)) ^ s ≤ ∑ k ∈ S, φ.F (b k) ^ s := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [Real.zero_rpow h0.ne']
      | insert k S hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        exact (Real.rpow_add_le_add_rpow (φ.nonneg _) (Finset.sum_nonneg fun _ _ => φ.nonneg _) h0.le h1).trans
          (by gcongr)
    exact key Finset.univ
theorem lem_exponents_power [Nonempty I] (φ : Spec K I) {A : Type} [Fintype A] [DecidableEq A] (π : A → I) :
    0 ≤ hexp φ π ∧ ∀ q : ℕ, 1 ≤ q → φ.F (Ten.push π (Ten.unit K A q)) = (q : ℝ) ^ hexp φ π :=
  ⟨Real.logb_nonneg (by norm_num) (φ.one_le_unit π (by norm_num)), fun _ hq =>
    eq_rpow_of_mul_mono (fun n => φ.F (Ten.push π (Ten.unit K A n))) (fun _ h => φ.one_le_unit π h)
      (fun m n _ _ => by
        rw [(def_spectral_congr φ).2 ((Equi.unit_mul m n).push π), (def_spectral_congr φ).2 (tensor_push_mul _ _ _), φ.mul])
      (fun _ _ _ h => (def_spectral_congr φ).1 ((Restr.unit_mono h).push π)) _ hq⟩
theorem lem_exponents_wire (φ : Spec K I) (u v : I) {q : ℕ} (hq : 1 ≤ q) :
    φ.F (Ten.wire K q u v) = (q : ℝ) ^ φ.e u v :=
  have : Nonempty I := ⟨u⟩
  (lem_exponents_power φ ![u, v]).2 q hq
theorem lem_exponents_wire_two (φ : Spec K I) (u v : I) : φ.F (Ten.wire K 2 u v) = 2 ^ φ.e u v := by
  have := lem_exponents_wire φ u v (q := 2) (by norm_num)
  exact_mod_cast this
theorem lem_exponents_unit_interval (φ : Spec K I) (u v : I) : 0 ≤ φ.e u v ∧ φ.e u v ≤ 1 := by
  have : Nonempty I := ⟨u⟩
  refine ⟨(lem_exponents_power φ ![u, v]).1, ?_⟩
  have h : φ.F (Ten.wire K 2 u v) ≤ (2 : ℕ) := φ.unit_le ![u, v] 2
  rw [lem_exponents_wire_two] at h
  have h2 : (2 : ℝ) ^ φ.e u v ≤ 2 ^ (1 : ℝ) := by simpa using h
  exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 h2
theorem lem_exponents_self (φ : Spec K I) (u : I) : φ.e u u = 0 := by
  have : Nonempty I := ⟨u⟩
  have h : φ.F (Ten.wire K 2 u u) = 1 := by
    refine le_antisymm ?_ (φ.one_le_unit ![u, u] (by norm_num))
    rw [← φ.one]
    exact (def_spectral_congr φ).1 (Restr.wire_self 2 u)
  rw [Spec.e, h, Real.logb_one]
theorem lem_exponents_symm (φ : Spec K I) (u v : I) : φ.e u v = φ.e v u := by
  rw [Spec.e, Spec.e, (def_spectral_congr φ).2 (Equi.wire_comm 2 u v)]
theorem lem_exponents_contract (q : ℕ) (u v w : I) :
    Restr (Ten.wire K q u w) (Ten.wire K q u v * Ten.wire K q v w) :=
  Restr.wire_trans q u w v
theorem lem_exponents_triangle (φ : Spec K I) (u v w : I) : φ.e u w ≤ φ.e u v + φ.e v w := by
  have h := φ.le_mul (lem_exponents_contract (K := K) 2 u v w)
  rw [lem_exponents_wire_two, lem_exponents_wire_two, lem_exponents_wire_two, ← Real.rpow_add (by norm_num)] at h
  exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 h
theorem lem_exponents_tree {A E : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype E] [DecidableEq E] (q : ℕ)
    (π : A → I) (a b : E → A) (hconn : ∀ f : A → Fin q, (∀ e, f (a e) = f (b e)) → ∀ p p', f p = f p') :
    Restr (Ten.push π (Ten.unit K A q)) (Ten.prod fun e => Ten.wire K q (π (a e)) (π (b e))) := by
  classical
  have key := Restr.of_edges π (ξ := fun o : Option A => o.elim (π (Classical.arbitrary A)) π) (Ten.unit K A q)
    (fun _ : E => Fin q) (fun e => some (a e)) (fun e => some (b e))
    (fun o x l => o.elim 1 fun p => ∏ e, if a e = p ∨ b e = p then (if l e = x p then (1 : K) else 0) else 1)
    (by
      rintro (_ | p) x x' l l' hx hl
      · rfl
      · refine Finset.prod_congr rfl fun e _ => ?_
        by_cases he : a e = p ∨ b e = p
        · have h2 : l e = l' e := hl e (he.imp (congrArg some) (congrArg some))
          have h3 : x p = x' p := hx p rfl
          rw [if_pos he, if_pos he, h2, h3]
        · rw [if_neg he, if_neg he])
    (by
      intro x
      refine Eq.trans ?_ (Fintype.sum_eq_single (fun e => (x (a e) : Fin q)) ?_).symm
      · rw [Fintype.prod_option]
        show _ = 1 * _
        rw [one_mul]
        by_cases h : ∀ i j, x i = x j
        · rw [Ten.unit_val_of h]
          refine (Finset.prod_eq_one fun p _ => Finset.prod_eq_one fun e _ => ?_).symm
          exact (ite_eq_right_iff.2 fun _ => if_pos (h (a e) p))
        · rw [Ten.unit_val_not h]
          obtain ⟨e, he⟩ : ∃ e, x (a e) ≠ x (b e) := by
            by_contra hne
            push Not at hne
            exact h (hconn x hne)
          refine (Finset.prod_eq_zero (Finset.mem_univ (b e)) (Finset.prod_eq_zero (Finset.mem_univ e) ?_)).symm
          exact (if_pos (Or.inr rfl)).trans (if_neg he)
      · intro l hl
        obtain ⟨e, he⟩ := Function.ne_iff.1 hl
        refine Finset.prod_eq_zero (Finset.mem_univ (some (a e))) (Finset.prod_eq_zero (Finset.mem_univ e) ?_)
        exact (if_pos (Or.inl rfl)).trans (if_neg he))
  simpa only [Fintype.card_fin, Option.elim_some] using key
theorem lem_exponents_tree_le [Nonempty I] (φ : Spec K I) {A E : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype E] [DecidableEq E] (π : A → I) (a b : E → A)
    (hconn : ∀ f : A → Fin 2, (∀ e, f (a e) = f (b e)) → ∀ p p', f p = f p') :
    hexp φ π ≤ ∑ e, φ.e (π (a e)) (π (b e)) := by
  rw [hexp, Real.logb_le_iff_le_rpow (by norm_num) (zero_lt_one.trans_le (φ.one_le_unit π (by norm_num)))]
  refine (φ.le_prod (lem_exponents_tree 2 π a b hconn)).trans (le_of_eq ?_)
  rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Finset.prod_congr rfl fun e _ => lem_exponents_wire_two φ _ _
theorem lem_exponents [Nonempty I] (φ : Spec K I) :
    ∃ g : Finset I → ℝ,
      (∀ P : Finset I, P.Nonempty → 0 ≤ g P ∧
        ∀ q : ℕ, 1 ≤ q → φ.F (Ten.push (Subtype.val : P → I) (Ten.unit K P q)) = (q : ℝ) ^ g P) ∧
      (∀ u v, u ≠ v → φ.e u v = g {u, v}) ∧ (∀ u, φ.e u u = 0) ∧
      (∀ u v, φ.e u v = φ.e v u) ∧ (∀ u v w, φ.e u w ≤ φ.e u v + φ.e v w) ∧ (∀ u v, φ.e u v ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (P : Finset I) (G : SimpleGraph P) [DecidableRel G.Adj], G.IsTree →
        g P ≤ ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => φ.e u v, fun _ _ => lem_exponents_symm φ _ _⟩ (e.map Subtype.val) := by
  classical
  refine ⟨fun P => hexp φ (Subtype.val : P → I), fun P _ =>
    ⟨(lem_exponents_power φ _).1, (lem_exponents_power φ _).2⟩,
    fun u v _ => ?_, lem_exponents_self φ, lem_exponents_symm φ, lem_exponents_triangle φ,
    lem_exponents_unit_interval φ, ?_⟩
  · show hexp φ ![u, v] = hexp φ (Subtype.val : ({u, v} : Finset I) → I)
    have h : Set.range ![u, v] = Set.range (Subtype.val : ({u, v} : Finset I) → I) := by
      simp only [Matrix.range_cons, Matrix.range_empty, Subtype.range_coe_subtype]
      ext x
      simp [or_comm]
    rw [hexp, hexp, (def_spectral_congr φ).2 (Ten.Equi.push_unit_congr _ _ h 2)]
  · intro P G _ hT
    have : Nonempty P := hT.connected.nonempty
    refine (lem_exponents_tree_le φ (Subtype.val : P → I) (E := G.edgeFinset)
      (fun e => e.1.out.1) (fun e => e.1.out.2) fun f hf p q => ?_).trans (le_of_eq ?_)
    · obtain ⟨w⟩ := hT.connected.preconnected p q
      induction w with
      | nil => rfl
      | @cons u v _ hadj _ ih =>
        refine Eq.trans ?_ ih
        have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 hadj
        have h1 : f (s(u, v) : Sym2 P).out.1 = f (s(u, v) : Sym2 P).out.2 := hf ⟨_, hmem⟩
        have h2 : (s((s(u, v) : Sym2 P).out.1, (s(u, v) : Sym2 P).out.2) : Sym2 P) = s(u, v) := Quot.out_eq _
        rcases Sym2.eq_iff.1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at h1
        exacts [h1, h1.symm]
    · rw [← Finset.sum_coe_sort G.edgeFinset]
      refine Finset.sum_congr rfl fun e _ => ?_
      conv_rhs => rw [← Quot.out_eq e.1]
      rfl
end Paper
end

-- Ov.Core.Wire
section
namespace Ov
open Finset
namespace Spec
open Ten
variable {K : Type} [Field K] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (F : Spec K I)
theorem unit_eq [Nonempty I] (π : J → I) {n : ℕ} (hn : 1 ≤ n) :
    F.F (Ten.push π (unit K J n)) = (n : ℝ) ^ Real.logb 2 (F.F (Ten.push π (unit K J 2))) :=
  (Paper.lem_exponents_power F π).2 n hn
theorem wire_eq (p q : I) {n : ℕ} (hn : 1 ≤ n) : F.F (wire K n p q) = (n : ℝ) ^ F.e p q :=
  Paper.lem_exponents_wire F p q hn
theorem wire_two (p q : I) : F.F (wire K 2 p q) = 2 ^ F.e p q := Paper.lem_exponents_wire_two F p q
theorem wire_le (p q : I) (n : ℕ) : F.F (wire K n p q) ≤ (n : ℝ) ^ F.e p q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : F.F (wire K 0 p q) ≤ (0 : ℕ) := F.unit_le ![p, q] 0
    exact this.trans (by exact_mod_cast Real.rpow_nonneg le_rfl _)
  · exact (F.wire_eq p q hn).le
theorem e_nonneg (p q : I) : 0 ≤ F.e p q := (Paper.lem_exponents_unit_interval F p q).1
theorem e_le_one (p q : I) : F.e p q ≤ 1 := (Paper.lem_exponents_unit_interval F p q).2
theorem e_self (p : I) : F.e p p = 0 := Paper.lem_exponents_self F p
theorem e_comm (p q : I) : F.e p q = F.e q p := Paper.lem_exponents_symm F p q
theorem push_const_le (q : I) (t : Ten K J) : F.F (Ten.push (fun _ => q) t) ≤ 1 := by
  rw [← F.one]
  exact F.mono (Restr.push_const q t)
theorem push_le_move (π π' : J → I) (t : Ten K J) :
    F.F (Ten.push π t) ≤
      (∏ j, (Fintype.card (t.ι j) : ℝ) ^ F.e (π j) (π' j)) * F.F (Ten.push π' t) := by
  refine (F.le_mul (Restr.move π π' t)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (F.nonneg _)
  rw [F.prod]
  exact Finset.prod_le_prod (fun _ _ => F.nonneg _) fun j _ => F.wire_le _ _ _
theorem pull_e (π : J → I) (p q : J) : (F.pull π).e p q = F.e (π p) (π q) := by
  rw [e, e, pull_F]
  congr 1
  refine F.congr ((Equi.push_push π ![p, q] (unit K (Fin 2) 2)).trans ?_)
  have : π ∘ ![p, q] = ![π p, π q] := by funext i; fin_cases i <;> rfl
  rw [this]
  exact Equi.refl _
end Spec
end Ov
end

-- Nc.Price.Basic
section
namespace Nc.Price
open Ov Finset
section Finite
variable (K : Type) [Field K]
def specCone (V : Type) [Fintype V] [DecidableEq V] : Set (V → V → ℝ) :=
  {d | ∃ (F : Spec K V) (c : ℝ), 0 ≤ c ∧ d = fun u v => c * F.e u v}
def Prices (V : Type) [Fintype V] [DecidableEq V] : Set (V → V → ℝ) := closure (specCone K V)
variable {K} {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
theorem specCone_comp (f : U → V) {d : V → V → ℝ} (h : d ∈ specCone K V) :
    (fun a b => d (f a) (f b)) ∈ specCone K U := by
  obtain ⟨F, c, hc, rfl⟩ := h
  exact ⟨F.pull f, c, hc, by funext a b; rw [F.pull_e]⟩
theorem continuous_comp {X Y : Type*} (f : X → Y) :
    Continuous fun (d : Y → Y → ℝ) (a b : X) => d (f a) (f b) := by
  fun_prop
theorem prices_comp (f : U → V) {d : V → V → ℝ} (h : d ∈ Prices K V) :
    (fun a b => d (f a) (f b)) ∈ Prices K U :=
  map_mem_closure (continuous_comp f) h fun _ hd => specCone_comp f hd
theorem specCone_smul {d : V → V → ℝ} (h : d ∈ specCone K V) {c : ℝ} (hc : 0 ≤ c) :
    (fun a b => c * d a b) ∈ specCone K V := by
  obtain ⟨F, c', hc', rfl⟩ := h
  exact ⟨F, c * c', mul_nonneg hc hc', by funext a b; ring⟩
theorem prices_smul {d : V → V → ℝ} (h : d ∈ Prices K V) {c : ℝ} (hc : 0 ≤ c) :
    (fun a b => c * d a b) ∈ Prices K V :=
  map_mem_closure (f := fun (d : V → V → ℝ) a b => c * d a b) (by fun_prop) h
    fun _ hd => specCone_smul hd hc
theorem prices_induction {d : V → V → ℝ} (h : d ∈ Prices K V) {S : Set (V → V → ℝ)}
    (hS : IsClosed S) (hF : ∀ (F : Spec K V) (c : ℝ), 0 ≤ c → (fun u v => c * F.e u v) ∈ S) :
    d ∈ S := by
  refine closure_minimal ?_ hS h
  rintro _ ⟨F, c, hc, rfl⟩
  exact hF F c hc
end Finite
section General
variable (K : Type) [Field K]
def IsPrice {Y : Type*} (w : Y → Y → ℝ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → Y), (fun i j => w (f i) (f j)) ∈ Prices K (Fin n)
variable {K}
theorem IsPrice.mem {Y : Type*} {w : Y → Y → ℝ} (h : IsPrice K w) {V : Type} [Fintype V]
    [DecidableEq V] (g : V → Y) : (fun a b => w (g a) (g b)) ∈ Prices K V := by
  have h1 := prices_comp (Fintype.equivFin V) (h _ fun i => g ((Fintype.equivFin V).symm i))
  simpa using h1
theorem isPrice_of_mem {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ}
    (h : d ∈ Prices K V) : IsPrice K d := fun _ f => prices_comp f h
theorem isPrice_spec {V : Type} [Fintype V] [DecidableEq V] (F : Spec K V) :
    IsPrice K F.e :=
  isPrice_of_mem (subset_closure ⟨F, 1, zero_le_one, by simp⟩)
theorem isPrice_of_finset {Y : Type*} {w : Y → Y → ℝ}
    (h : ∀ S : Finset Y, IsPrice K fun a b : S => w a b) : IsPrice K w := by
  classical
  intro n f
  exact h (Finset.univ.image f) n fun i => ⟨f i, by simp⟩
variable {Y : Type*} {w : Y → Y → ℝ}
theorem IsPrice.exists_spec (h : IsPrice K w) {V : Type} [Fintype V] [DecidableEq V] (g : V → Y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Spec K V) (c : ℝ), 0 ≤ c ∧ ∀ a b, |w (g a) (g b) - c * F.e a b| < δ := by
  obtain ⟨d, ⟨F, c, hc, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (h.mem g) δ hδ
  refine ⟨F, c, hc, fun a b => ?_⟩
  have := (dist_pi_lt_iff hδ).1 ((dist_pi_lt_iff hδ).1 hd a) b
  rwa [Real.dist_eq] at this
theorem isPrice_zero : IsPrice K fun _ _ : Y => 0 := fun n _ =>
  subset_closure ⟨Paper.trivialPoint K (Fin n), 0, le_rfl, by simp⟩
end General
section Unit
open Ov.Ten
variable {K : Type} [Field K]
theorem unit_two_val {n : ℕ} (y : Fin 2 → Fin n) :
    (unit K (Fin 2) n).val y = if y 0 = y 1 then 1 else 0 := by
  rw [unit_val]
  simp [Fin.forall_fin_two, eq_comm]
theorem unit_two_val' {n : ℕ} {β : Type} [DecidableEq β] (ε : Fin n ≃ β) (y : Fin 2 → Fin n) :
    (unit K (Fin 2) n).val y = if ε (y 0) = ε (y 1) then 1 else 0 := by
  rw [unit_two_val]
  simp only [ε.injective.eq_iff]
end Unit
end Nc.Price
end

-- Ov.Duality.Abstract
section
namespace Ov.Duality
variable {M : Type*} [CommMonoid M]
structure Cover (M : Type*) [CommMonoid M] where
  cov : ∀ {κ : Type} [Fintype κ], M → (κ → M) → Prop
  refl : ∀ t, cov t (fun _ : Unit => t)
  bind : ∀ {κ : Type} [Fintype κ] {μ : κ → Type} [∀ k, Fintype (μ k)] {t : M} {b : κ → M}
    {c : ∀ k, μ k → M}, cov t b → (∀ k, cov (b k) (c k)) → cov t (fun x : Σ k, μ k => c x.1 x.2)
  mul : ∀ {κ : Type} [Fintype κ] {t : M} {b : κ → M} (s : M), cov t b →
    cov (t * s) (fun k => b k * s)
structure IsPre (D : Cover M) (p : M → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ p t
  one : p 1 = 1
  mul_le : ∀ s t, p (s * t) ≤ p s * p t
  le_sum : ∀ {κ : Type} [Fintype κ] (t : M) (b : κ → M), D.cov t b → p t ≤ ∑ k, p (b k)
def Keeps (p : M → ℝ) (x y : M) (c : ℝ) : Prop := ∀ t, p (t * x) ≤ c * p (t * y)
variable {D : Cover M} {p : M → ℝ}
omit [CommMonoid M] in
theorem le_iInf_add {ι : Type*} [Nonempty ι] {P : ι → M → ℝ} (dir : Directed (· ≥ ·) P)
    {q : M → ℝ} (hq : ∀ t, q t = ⨅ i, P i t) {ε : ℝ} (hε : 0 < ε) (b : Finset M) :
    ∃ i, ∀ t ∈ b, P i t ≤ q t + ε := by
  classical
  induction b using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, by simp⟩
  | insert a b _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := exists_lt_of_ciInf_lt (show ⨅ i, P i a < q a + ε by rw [← hq]; linarith)
    obtain ⟨k, hki, hkj⟩ := dir i j
    refine ⟨k, fun t ht => ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact (hkj t).trans hj.le
    · exact (hki t).trans (hi t ht)
theorem isPre_iInf {ι : Type*} [Nonempty ι] {P : ι → M → ℝ} (dir : Directed (· ≥ ·) P)
    (nonneg : ∀ i t, 0 ≤ P i t) (one : ∀ i, P i 1 = 1)
    (mul_le : ∀ i s t, ∃ j, P j (s * t) ≤ P i s * P i t)
    (le_sum : ∀ i, ∀ {κ : Type} [Fintype κ] (t : M) (b : κ → M), D.cov t b →
      P i t ≤ ∑ k, P i (b k)) :
    IsPre D (fun t => ⨅ i, P i t) := by
  classical
  have bdd : ∀ t, BddBelow (Set.range fun i => P i t) := fun t =>
    ⟨0, by rintro _ ⟨i, rfl⟩; exact nonneg i t⟩
  have hle : ∀ i t, ⨅ j, P j t ≤ P i t := fun i t => ciInf_le (bdd t) i
  have h0 : ∀ t, 0 ≤ ⨅ i, P i t := fun t => le_ciInf fun i => nonneg i t
  refine ⟨h0, ?_, ?_, ?_⟩
  · simp [one]
  · intro s t
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set A := ⨅ i, P i s with hA
    set B := ⨅ i, P i t with hB
    have hA0 : 0 ≤ A := h0 s
    have hB0 : 0 ≤ B := h0 t
    obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (A + B + 1) ≤ δ := by
      refine ⟨min 1 (δ / (A + B + 1)), by positivity, min_le_left _ _, ?_⟩
      calc min 1 (δ / (A + B + 1)) * (A + B + 1) ≤ δ / (A + B + 1) * (A + B + 1) := by
            gcongr; exact min_le_right _ _
        _ = δ := by field_simp
    obtain ⟨i, hi⟩ := le_iInf_add dir (q := fun t => ⨅ i, P i t) (fun _ => rfl) hε {s, t}
    have h1 := hi s (by simp)
    have h2 := hi t (by simp)
    obtain ⟨j, hj⟩ := mul_le i s t
    have h3 : P i s * P i t ≤ (A + ε) * (B + ε) :=
      mul_le_mul h1 h2 (nonneg _ _) (by positivity)
    have h4 := hle j (s * t)
    nlinarith
  · intro κ _ t b hb
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set ε := δ / (Fintype.card κ + 1) with hεd
    have hε : 0 < ε := by positivity
    obtain ⟨i, hi⟩ := le_iInf_add dir (q := fun t => ⨅ i, P i t) (fun _ => rfl) hε
      (Finset.univ.image b)
    have h1 : ∑ k, P i (b k) ≤ ∑ k, ((⨅ i, P i (b k)) + ε) :=
      Finset.sum_le_sum fun k _ => hi _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card κ : ℝ) * ε ≤ δ := by
      rw [hεd, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have h3 := (hle i t).trans (le_sum i t b hb)
    linarith
theorem keeps_iInf {ι : Type*} [Nonempty ι] {P : ι → M → ℝ} (nonneg : ∀ i t, 0 ≤ P i t)
    {x y : M} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, Keeps (P i) x y c) :
    Keeps (fun t => ⨅ i, P i t) x y c := by
  intro t
  rw [Real.mul_iInf_of_nonneg hc]
  refine le_ciInf fun i => (ciInf_le ⟨0, ?_⟩ i).trans (h i t)
  rintro _ ⟨i, rfl⟩
  exact nonneg i _
namespace IsPre
theorem pow_le (h : IsPre D p) (t : M) (n : ℕ) : p (t ^ n) ≤ p t ^ n := by
  induction n with
  | zero => simp [h.one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (h.mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (h.nonneg _))
def rad (p : M → ℝ) (t : M) : Set ℝ := {a | 0 < a ∧ ∃ C : ℝ, ∀ m : ℕ, p (t ^ m) ≤ C * a ^ m}
theorem rad_const_pos (h : IsPre D p) {t : M} {a C : ℝ} (hC : ∀ m : ℕ, p (t ^ m) ≤ C * a ^ m) :
    1 ≤ C := by simpa [h.one] using hC 0
theorem rad_mono (h : IsPre D p) {t : M} {a b : ℝ} (ha : a ∈ rad p t) (hab : a ≤ b) :
    b ∈ rad p t := by
  obtain ⟨ha0, C, hC⟩ := ha
  have hC1 := h.rad_const_pos hC
  refine ⟨ha0.trans_le hab, C, fun m => (hC m).trans ?_⟩
  gcongr
theorem rad_bdd (p : M → ℝ) (t : M) : BddBelow (rad p t) := ⟨0, fun _ ha => ha.1.le⟩
theorem mem_rad (h : IsPre D p) (t : M) {δ : ℝ} (hδ : 0 < δ) : p t + δ ∈ rad p t :=
  ⟨by linarith [h.nonneg t], 1, fun m => by
    rw [one_mul]
    exact (h.pow_le t m).trans (pow_le_pow_left₀ (h.nonneg t) (by linarith) m)⟩
theorem mem_rad_of_lt (h : IsPre D p) {t : M} {a : ℝ} (ha : sInf (rad p t) < a) :
    a ∈ rad p t := by
  obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt ⟨_, h.mem_rad t one_pos⟩ ha
  exact h.rad_mono hb hba.le
theorem prod_bound (h : IsPre D p) (S : Finset M) (a C : M → ℝ)
    (ha : ∀ y, 0 < a y) (hC : ∀ y, ∀ m : ℕ, p (y ^ m) ≤ C y * a y ^ m) (e : M → ℕ) :
    p (∏ y ∈ S, y ^ e y) ≤ (∏ y ∈ S, C y) * ∏ y ∈ S, a y ^ e y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [h.one]
  | insert y S hy ih =>
    rw [Finset.prod_insert hy, Finset.prod_insert hy, Finset.prod_insert hy]
    have h1 := mul_le_mul (hC y (e y)) ih (h.nonneg _)
      (mul_nonneg (zero_le_one.trans (h.rad_const_pos (hC y))) (pow_nonneg (ha y).le _))
    calc _ ≤ _ := (h.mul_le _ _).trans h1
      _ = _ := by ring
end IsPre
end Ov.Duality
end

-- Ov.Duality.Cert
section
namespace Ov.Duality
open Finset
variable {M : Type*} [CommMonoid M] {D : Cover M}
theorem le_sInf_mul_sInf {S T : Set ℝ} (hS : S.Nonempty) (hT : T.Nonempty)
    (hS0 : ∀ a ∈ S, 0 ≤ a) (hT0 : ∀ b ∈ T, 0 ≤ b) {x : ℝ} (h : ∀ a ∈ S, ∀ b ∈ T, x ≤ a * b) :
    x ≤ sInf S * sInf T := by
  have key : ∀ {S : Set ℝ} (_ : S.Nonempty) {b : ℝ} (_ : 0 ≤ b), (∀ a ∈ S, x ≤ a * b) →
      x ≤ sInf S * b := by
    intro S hS b hb h
    rcases hb.eq_or_lt with rfl | hb
    · obtain ⟨a, ha⟩ := hS
      simpa using h a ha
    · rw [← div_le_iff₀ hb]
      exact le_csInf hS fun a ha => (div_le_iff₀ hb).2 (h a ha)
  rw [mul_comm]
  refine key hT (Real.sInf_nonneg hS0) fun b hb => ?_
  rw [mul_comm]
  exact key hS (hT0 b hb) fun a ha => h a ha b hb
theorem isPre_sInf {S : M → Set ℝ} (hne : ∀ t, (S t).Nonempty) (h0 : ∀ t, ∀ w ∈ S t, 0 ≤ w)
    (h1 : (1 : ℝ) ∈ S 1) (h1' : ∀ w ∈ S 1, 1 ≤ w)
    (hmul : ∀ s t, ∀ a ∈ S s, ∀ b ∈ S t, a * b ∈ S (s * t))
    (hsum : ∀ {κ : Type} [Fintype κ] (t : M) (b : κ → M), D.cov t b → ∀ w : κ → ℝ,
      (∀ k, w k ∈ S (b k)) → ∃ w' ∈ S t, w' ≤ ∑ k, w k) :
    IsPre D (fun t => sInf (S t)) := by
  have bdd : ∀ t, BddBelow (S t) := fun t => ⟨0, fun _ hw => h0 t _ hw⟩
  refine ⟨fun t => Real.sInf_nonneg (h0 t), ?_, ?_, ?_⟩
  · exact le_antisymm (csInf_le (bdd 1) h1) (le_csInf (hne 1) h1')
  · intro s t
    exact le_sInf_mul_sInf (hne s) (hne t) (h0 s) (h0 t) fun a ha b hb =>
      csInf_le (bdd _) (hmul s t a ha b hb)
  · intro κ _ t b hb
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set ε := δ / (Fintype.card κ + 1) with hεd
    have hε : 0 < ε := by positivity
    have hex : ∀ k, ∃ w ∈ S (b k), w < sInf (S (b k)) + ε := fun k =>
      exists_lt_of_csInf_lt (hne _) (by linarith)
    choose w hw hw' using hex
    obtain ⟨w', hw'S, hle⟩ := hsum t b hb w hw
    have h2 : ∑ k, w k ≤ ∑ k, (sInf (S (b k)) + ε) := Finset.sum_le_sum fun k _ => (hw' k).le
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    have h3 : (Fintype.card κ : ℝ) * ε ≤ δ := by
      rw [hεd, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have h4 := csInf_le (bdd t) hw'S
    linarith
theorem keeps_sInf {S : M → Set ℝ} (hne : ∀ t, (S t).Nonempty) (h0 : ∀ t, ∀ w ∈ S t, 0 ≤ w)
    {x y : M} {c : ℝ} (hc : 0 < c) (h : ∀ t, ∀ w ∈ S (t * y), c * w ∈ S (t * x)) :
    Keeps (fun t => sInf (S t)) x y c := by
  intro t
  have h2 : sInf (S (t * x)) / c ≤ sInf (S (t * y)) := by
    refine le_csInf (hne _) fun a ha => ?_
    rw [div_le_iff₀ hc]
    exact (csInf_le ⟨0, fun _ hw => h0 _ _ hw⟩ (h t a ha)).trans (mul_comm _ _).le
  rw [div_le_iff₀ hc] at h2
  exact h2.trans (mul_comm _ _).le
theorem Cover.mul_mul (D : Cover M) {κ κ' : Type} [Fintype κ] [Fintype κ'] {s t : M} {b : κ → M}
    {c : κ' → M} (h : D.cov s b) (h' : D.cov t c) :
    D.cov (s * t) (fun x : Σ _ : κ, κ' => b x.1 * c x.2) := by
  refine D.bind (b := fun k => b k * t) (c := fun k j => b k * c j) (D.mul t h) fun k => ?_
  have := D.mul (b k) h'
  simpa only [mul_comm _ (b k)] using this
end Ov.Duality
end

-- Ov.Duality.PreSpec
section
namespace Ov
structure PreSpec (K : Type) [Field K] (I : Type) [Fintype I] [DecidableEq I] where
  p : Ten K I → ℝ
  nonneg : ∀ t, 0 ≤ p t
  one : p 1 = 1
  mul_le : ∀ s t, p (s * t) ≤ p s * p t
  le_sum : ∀ {κ : Type} [Fintype κ] (s : Ten K I) (b : κ → Ten K I), Ten.SumRestr s b →
    p s ≤ ∑ k, p (b k)
namespace PreSpec
variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I]
theorem mono (P : PreSpec K I) {s t : Ten K I} (h : Ten.Restr s t) : P.p s ≤ P.p t := by
  obtain ⟨L, hL⟩ := h
  have h1 : Ten.SumRestr s (fun _ : Unit => t) := ⟨fun _ => L, fun x => by simpa using hL x⟩
  simpa using P.le_sum s _ h1
end PreSpec
end Ov
end

-- Ov.Duality.Minimal
section
namespace Ov
open Finset Duality
variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I]
namespace Duality
def tenSetoid (K : Type) [Field K] (I : Type) [Fintype I] [DecidableEq I] : Setoid (Ten K I) where
  r := Ten.Equi
  iseqv := ⟨Ten.Equi.refl, Ten.Equi.symm, Ten.Equi.trans⟩
def Cls (K : Type) [Field K] (I : Type) [Fintype I] [DecidableEq I] : Type 1 :=
  Quotient (tenSetoid K I)
def cls (t : Ten K I) : Cls K I := Quotient.mk (tenSetoid K I) t
theorem cls_eq {s t : Ten K I} : cls s = cls t ↔ Ten.Equi s t :=
  ⟨fun h => Quotient.exact (s := tenSetoid K I) h, fun h => Quotient.sound (s := tenSetoid K I) h⟩
noncomputable def rep (m : Cls K I) : Ten K I := Quotient.out (s := tenSetoid K I) m
@[simp] theorem cls_rep (m : Cls K I) : cls (rep m) = m := Quotient.out_eq _
theorem rep_cls (t : Ten K I) : Ten.Equi (rep (cls t)) t := cls_eq.1 (cls_rep _)
noncomputable instance : CommMonoid (Cls K I) where
  one := cls 1
  mul x y := cls (rep x * rep y)
  mul_assoc x y z := by
    refine cls_eq.2 ?_
    exact (((rep_cls _).mul (Ten.Equi.refl _)).trans (Ten.Equi.mul_assoc _ _ _)).trans
      ((Ten.Equi.refl _).mul (rep_cls _).symm)
  one_mul x := by
    conv_rhs => rw [← cls_rep x]
    exact cls_eq.2 (((rep_cls _).mul (Ten.Equi.refl _)).trans (Ten.Equi.one_mul _))
  mul_one x := by
    conv_rhs => rw [← cls_rep x]
    exact cls_eq.2 (((Ten.Equi.refl _).mul (rep_cls _)).trans (Ten.Equi.mul_one _))
  mul_comm x y := cls_eq.2 (Ten.Equi.mul_comm _ _)
theorem cls_one : cls (1 : Ten K I) = 1 := rfl
theorem cls_mul (s t : Ten K I) : cls (s * t) = cls s * cls t :=
  cls_eq.2 ((rep_cls s).symm.mul (rep_cls t).symm)
theorem cls_kpow (t : Ten K I) (n : ℕ) : cls (Ten.kpow t n) = cls t ^ n := by
  induction n with
  | zero => rw [pow_zero, ← cls_one]; exact cls_eq.2 (Ten.Equi.kpow_zero t)
  | succ n ih => rw [pow_succ', ← ih, ← cls_mul]; exact cls_eq.2 (Ten.Equi.kpow_succ t n)
noncomputable def tenCover (K : Type) [Field K] (I : Type) [Fintype I] [DecidableEq I] :
    Cover (Cls K I) where
  cov t b := Ten.SumRestr (rep t) (fun k => rep (b k))
  refl t := (Ten.Restr.refl _).sumRestr
  bind h h' := h.bind h'
  mul {κ _ t b} s h := by
    have h1 : Ten.SumRestr (rep t * rep s) (fun k => rep (b k) * rep s) := by
      have h2 := (h.mul (Ten.Restr.refl (rep s)).sumRestr).reindex (Equiv.prodPUnit κ).symm
      exact h2
    exact ((rep_cls _).1.trans_sum h1).mono fun k => (rep_cls _).2
theorem tenCover_cov {κ : Type} [Fintype κ] {t : Ten K I} {b : κ → Ten K I} :
    (tenCover K I).cov (cls t) (fun k => cls (b k)) ↔ Ten.SumRestr t b :=
  ⟨fun h => ((rep_cls t).2.trans_sum h).mono fun k => (rep_cls (b k)).1,
    fun h => ((rep_cls t).1.trans_sum h).mono fun k => (rep_cls (b k)).2⟩
theorem _root_.Ov.PreSpec.congr (P : PreSpec K I) {s t : Ten K I} (h : Ten.Equi s t) :
    P.p s = P.p t := le_antisymm (P.mono h.1) (P.mono h.2)
noncomputable def onCls (P : PreSpec K I) (m : Cls K I) : ℝ := P.p (rep m)
@[simp] theorem onCls_cls (P : PreSpec K I) (t : Ten K I) : onCls P (cls t) = P.p t :=
  P.congr (rep_cls t)
theorem isPre_onCls (P : PreSpec K I) : IsPre (tenCover K I) (onCls P) where
  nonneg _ := P.nonneg _
  one := by rw [← cls_one, onCls_cls, P.one]
  mul_le s t := by
    rw [← cls_rep s, ← cls_rep t, ← cls_mul, onCls_cls, onCls_cls, onCls_cls]
    exact P.mul_le _ _
  le_sum t b h := P.le_sum _ _ h
def ofCls {q : Cls K I → ℝ} (h : IsPre (tenCover K I) q) : PreSpec K I where
  p t := q (cls t)
  nonneg _ := h.nonneg _
  one := h.one
  mul_le s t := by rw [cls_mul]; exact h.mul_le _ _
  le_sum s b hb := h.le_sum _ _ (tenCover_cov.2 hb)
theorem keeps_onCls {P : PreSpec K I} {x y : Ten K I} {c : ℝ} (h : ∀ t, P.p (t * x) ≤ c * P.p (t * y)) :
    Duality.Keeps (onCls P) (cls x) (cls y) c := by
  intro m
  rw [← cls_rep m, ← cls_mul, ← cls_mul, onCls_cls, onCls_cls]
  exact h _
end Duality
end Ov
end

-- Nc.Price.Cover
section
namespace Nc.Price
open Ov Ov.Duality Finset
variable {M : Type*} [CommMonoid M] {D : Cover M} {B : Type} [Fintype B]
def mon (A : B → M) (v : B → ℕ) : M := ∏ β, A β ^ v β
theorem mon_zero (A : B → M) : mon A (fun _ => 0) = 1 := by simp [mon]
theorem mon_add (A : B → M) (v w : B → ℕ) : mon A (fun β => v β + w β) = mon A v * mon A w := by
  simp [mon, pow_add, Finset.prod_mul_distrib]
theorem mon_single [DecidableEq B] (A : B → M) (β : B) (n : ℕ) :
    mon A (fun γ => if γ = β then n else 0) = A β ^ n := by
  rw [mon, Finset.prod_eq_single β]
  · simp
  · intro γ _ h
    simp [h]
  · simp
def Cert (D : Cover M) (C : M) (A : B → M) (η : ℝ) (t : M) (k : ℕ) (W : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (u : κ → ℕ) (v : κ → B → ℕ), (∀ j, u j + ∑ β, v j β = k) ∧
    D.cov (t * C ^ k) (fun j => C ^ u j * mon A (v j)) ∧ ∑ j, η ^ (∑ β, v j β) ≤ W
namespace Cert
variable {C : M} {A : B → M} {η : ℝ} {s t : M} {k l : ℕ} {W V : ℝ}
theorem nonneg (hη : 0 < η) (h : Cert D C A η t k W) : 0 ≤ W := by
  obtain ⟨κ, _, u, v, -, -, hW⟩ := h
  exact (Finset.sum_nonneg fun j _ => by positivity).trans hW
theorem one (k : ℕ) : Cert D C A η 1 k 1 :=
  ⟨Unit, inferInstance, fun _ => k, fun _ _ => 0, by simp,
    by simpa [mon_zero] using D.refl (C ^ k), by simp⟩
theorem mul (hη : 0 < η) (h : Cert D C A η s k W) (h' : Cert D C A η t l V) :
    Cert D C A η (s * t) (k + l) (W * V) := by
  have hW0 := h.nonneg hη
  obtain ⟨κ, _, u, v, hu, hc, hW⟩ := h
  obtain ⟨κ', _, u', v', hu', hc', hW'⟩ := h'
  refine ⟨Σ _ : κ, κ', inferInstance, fun x => u x.1 + u' x.2, fun x β => v x.1 β + v' x.2 β,
    fun x => ?_, ?_, ?_⟩
  · have h1 := hu x.1
    have h2 := hu' x.2
    rw [Finset.sum_add_distrib]
    dsimp only
    omega
  · have h1 := D.mul_mul hc hc'
    have e1 : s * t * C ^ (k + l) = s * C ^ k * (t * C ^ l) := by
      rw [pow_add]; exact mul_mul_mul_comm _ _ _ _
    rw [e1]
    convert h1 using 2 with x
    rw [mon_add, pow_add]
    exact mul_mul_mul_comm _ _ _ _
  · rw [Fintype.sum_sigma]
    calc ∑ j, ∑ j', η ^ (∑ β, (v j β + v' j' β)) =
        (∑ j, η ^ (∑ β, v j β)) * ∑ j', η ^ (∑ β, v' j' β) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
          rw [← pow_add, Finset.sum_add_distrib]
      _ ≤ W * V := mul_le_mul hW hW' (Finset.sum_nonneg fun j _ => by positivity) hW0
theorem raise (hη : 0 < η) (h : Cert D C A η t k W) (hkl : k ≤ l) : Cert D C A η t l W := by
  have h1 := h.mul hη (one (D := D) (C := C) (A := A) (η := η) (l - k))
  rwa [mul_one, mul_one, Nat.add_sub_cancel' hkl] at h1
theorem cover {κ : Type} [Fintype κ] {b : κ → M} {W : κ → ℝ} (h : D.cov t b)
    (hb : ∀ j, Cert D C A η (b j) k (W j)) : Cert D C A η t k (∑ j, W j) := by
  choose μ i u v hu hc hW using hb
  refine ⟨Σ j, μ j, inferInstance, fun x => u x.1 x.2, fun x => v x.1 x.2,
    fun x => hu _ _, D.bind (b := fun j => b j * C ^ k) (D.mul _ h) hc, ?_⟩
  rw [Fintype.sum_sigma]
  exact Finset.sum_le_sum fun j _ => hW j
theorem mul_gen (hη : 0 < η) (β : B) (h : Cert D C A η (t * C) k W) :
    Cert D C A η (t * A β) (k + 1) (η * W) := by
  classical
  obtain ⟨κ, _, u, v, hu, hc, hW⟩ := h
  have hs : ∀ j, ∑ γ, (v j γ + if γ = β then 1 else 0) = ∑ γ, v j γ + 1 := fun j => by
    rw [Finset.sum_add_distrib]; simp
  refine ⟨κ, inferInstance, u, fun j γ => v j γ + if γ = β then 1 else 0,
    fun j => by have := hu j; rw [hs]; omega, ?_, ?_⟩
  · have h1 := D.mul (A β) hc
    have e1 : t * A β * C ^ (k + 1) = t * C * C ^ k * A β := by rw [pow_succ]; ac_rfl
    rw [e1]
    convert h1 using 2 with j
    rw [mon_add, mon_single, pow_one, mul_assoc]
  · calc ∑ j, η ^ (∑ γ, (v j γ + if γ = β then 1 else 0)) = η * ∑ j, η ^ (∑ γ, v j γ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [hs, ← pow_succ']
      _ ≤ η * W := by gcongr
end Cert
section Tensors
variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I]
theorem cls_prod {κ : Type} [Fintype κ] [DecidableEq κ] (b : κ → Ten K I) :
    cls (Ten.prod b) = ∏ k, cls (b k) := by
  have key : ∀ {n : ℕ} (b : Fin n → Ten K I), cls (Ten.prod b) = ∏ k, cls (b k) := by
    intro n
    induction n with
    | zero => intro b; rw [Fin.prod_univ_zero, ← cls_one]; exact cls_eq.2 (Ten.Equi.prod_empty b)
    | succ n ih =>
      intro b
      rw [Fin.prod_univ_succ, ← ih, ← cls_mul]
      exact cls_eq.2 (Ten.Equi.prod_fin_succ b)
  rw [cls_eq.2 (Ten.Equi.prod_reindex b (Fintype.equivFin κ).symm), key]
  exact Fintype.prod_equiv (Fintype.equivFin κ).symm _ _ fun _ => rfl
theorem cls_mon [DecidableEq B] (A : B → Ten K I) (v : B → ℕ) :
    mon (fun β => cls (A β)) v = cls (Ten.prod fun β => Ten.kpow (A β) (v β)) := by
  rw [cls_prod]
  exact Finset.prod_congr rfl fun β _ => (cls_kpow _ _).symm
end Tensors
end Nc.Price
end

-- Paper.Gauges
section
namespace Paper
open Ov Ov.Ten Ov.Duality Ov.Duality.IsPre Nc.Price Finset
variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I]
theorem def_gauge (p : Ten K I → ℝ) :
    (∃ P : PreSpec K I, P.p = p) ↔ (∀ t, 0 ≤ p t) ∧ p 1 = 1 ∧ (∀ s t, p (s * t) ≤ p s * p t) ∧
      ∀ (r : ℕ) (s : Ten K I) (t : Fin r → Ten K I), SumRestr s t → p s ≤ ∑ j, p (t j) := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P.nonneg, P.one, P.mul_le, fun r s t h => P.le_sum s t h⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨⟨p, h0, h1, h2, fun {κ} _ s b h => ?_⟩, rfl⟩
    classical
    refine (h3 _ s (b ∘ (Fintype.equivFin κ).symm) (h.reindex (Fintype.equivFin κ).symm)).trans (le_of_eq ?_)
    exact Fintype.sum_equiv (Fintype.equivFin κ).symm _ _ fun _ => rfl
section Monoid
variable {M : Type*} [CommMonoid M] {D : Cover M} {p : M → ℝ}
theorem prop_gauge_chain {ι : Type*} [Nonempty ι] {P : ι → M → ℝ} (dir : Directed (· ≥ ·) P)
    (hP : ∀ i, IsPre D (P i)) :
    IsPre D (fun t => ⨅ i, P i t) ∧ (∀ i t, ⨅ j, P j t ≤ P i t) ∧
      ∀ x y c, 0 ≤ c → (∀ i, Keeps (P i) x y c) → Keeps (fun t => ⨅ i, P i t) x y c :=
  ⟨isPre_iInf dir (fun i => (hP i).nonneg) (fun i => (hP i).one) (fun i s t => ⟨i, (hP i).mul_le s t⟩)
      (fun i _ _ t b hb => (hP i).le_sum t b hb),
    fun i t => ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact (hP j).nonneg t⟩ i,
    fun _ _ _ hc h => keeps_iInf (fun i => (hP i).nonneg) hc h⟩
theorem prop_gauge_minimal {p₀ : M → ℝ} (h₀ : IsPre D p₀) :
    ∃ p : M → ℝ, IsPre D p ∧ (∀ t, p t ≤ p₀ t) ∧ (∀ x y c, 0 ≤ c → Keeps p₀ x y c → Keeps p x y c) ∧
      ∀ q : M → ℝ, IsPre D q → (∀ x y c, 0 ≤ c → Keeps p₀ x y c → Keeps q x y c) → (∀ t, q t ≤ p t) →
        ∀ t, q t = p t := by
  set Q : Set (M → ℝ)ᵒᵈ := {q | IsPre D (OrderDual.ofDual q) ∧
    ∀ x y c, 0 ≤ c → Keeps p₀ x y c → Keeps (OrderDual.ofDual q) x y c} with hQ
  obtain ⟨m, hm0, hmax⟩ := zorn_le_nonempty₀ Q (by
    intro c hcQ hchain y hy
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨h1, h2, h3⟩ := prop_gauge_chain (D := D) (P := fun i : c => OrderDual.ofDual i.1) (by
      intro i j
      rcases hchain.total i.2 j.2 with hij | hij
      · exact ⟨j, hij, le_refl _⟩
      · exact ⟨i, le_refl _, hij⟩) fun i => (hcQ i.2).1
    exact ⟨OrderDual.toDual (fun t => ⨅ i : c, (OrderDual.ofDual i.1) t),
      ⟨h1, fun x y c hc hk => h3 x y c hc fun i => (hcQ i.2).2 x y c hc hk⟩, fun z hz t => h2 ⟨z, hz⟩ t⟩)
    (OrderDual.toDual p₀) ⟨h₀, fun _ _ _ _ hk => hk⟩
  refine ⟨OrderDual.ofDual m, hmax.1.1, hm0, hmax.1.2, fun q h1 h2 h3 t => ?_⟩
  have h4 : OrderDual.ofDual m ≤ q := hmax.2 (y := OrderDual.toDual q) ⟨h1, h2⟩ h3
  exact le_antisymm (h3 t) (h4 t)
theorem prop_gauge_radius_cover (h : IsPre D p) {κ : Type} [Fintype κ] (t : M) (b : κ → M) (hb : D.cov t b) :
    sInf (rad p t) ≤ ∑ k, sInf (rad p (b k)) := by
  classical
  have h0 : ∀ t, 0 ≤ sInf (rad p t) := fun t => Real.sInf_nonneg fun _ ha => ha.1.le
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (Fintype.card κ + 1) with hεd
  have hε : 0 < ε := by positivity
  set a : M → ℝ := fun y => sInf (rad p y) + ε with ha
  have ha0 : ∀ y, 0 < a y := fun y => by have := h0 y; simp only [ha]; linarith
  have hmem : ∀ y, ∃ C : ℝ, ∀ m : ℕ, p (y ^ m) ≤ C * a y ^ m := fun y =>
    (h.mem_rad_of_lt (show sInf (rad p y) < a y by simp only [ha]; linarith)).2
  choose C hC using hmem
  set S := Finset.univ.image b with hS
  set A := ∑ k, a (b k) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => (ha0 _).le
  have key : ∀ n : ℕ, ∀ e : M → ℕ, p ((∏ y ∈ S, y ^ e y) * t ^ n) ≤
      (∏ y ∈ S, C y) * (∏ y ∈ S, a y ^ e y) * A ^ n := by
    intro n
    induction n with
    | zero => intro e; simpa using h.prod_bound S a C ha0 hC e
    | succ n ih =>
      intro e
      have h1 := h.le_sum _ _ (D.mul ((∏ y ∈ S, y ^ e y) * t ^ n) hb)
      have h2 : t * ((∏ y ∈ S, y ^ e y) * t ^ n) = (∏ y ∈ S, y ^ e y) * t ^ (n + 1) := by
        rw [pow_succ', mul_left_comm]
      rw [h2] at h1
      refine h1.trans ?_
      have h3 : ∀ k, p (b k * ((∏ y ∈ S, y ^ e y) * t ^ n)) ≤
          (∏ y ∈ S, C y) * (∏ y ∈ S, a y ^ e y) * A ^ n * a (b k) := by
        intro k
        set y := b k with hy
        have hyS : y ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h4 := ih (fun z => if z = y then e z + 1 else e z)
        have e1 : ∏ z ∈ S, z ^ (if z = y then e z + 1 else e z) =
            y * ∏ z ∈ S, z ^ e z := by
          rw [← Finset.mul_prod_erase S _ hyS, ← Finset.mul_prod_erase S (fun z => z ^ e z) hyS]
          rw [if_pos rfl, pow_succ', mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun z hz => ?_
          rw [if_neg (Finset.ne_of_mem_erase hz)]
        have e2 : ∏ z ∈ S, a z ^ (if z = y then e z + 1 else e z) =
            a y * ∏ z ∈ S, a z ^ e z := by
          rw [← Finset.mul_prod_erase S _ hyS,
            ← Finset.mul_prod_erase S (fun z => a z ^ e z) hyS]
          rw [if_pos rfl, pow_succ', mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun z hz => ?_
          rw [if_neg (Finset.ne_of_mem_erase hz)]
        rw [e1, e2] at h4
        rw [← mul_assoc]
        refine h4.trans (le_of_eq ?_)
        ring
      refine (Finset.sum_le_sum fun k _ => h3 k).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, ← hA]
      ring
  have h5 : sInf (rad p t) ≤ A + ε := by
    refine csInf_le (rad_bdd p t) ⟨by linarith, ∏ y ∈ S, C y, fun m => ?_⟩
    have h6 := key m (fun _ => 0)
    simp only [pow_zero, Finset.prod_const_one, one_mul, mul_one] at h6
    refine h6.trans ?_
    have : (0 : ℝ) ≤ ∏ y ∈ S, C y :=
      Finset.prod_nonneg fun y _ => zero_le_one.trans (h.rad_const_pos (hC y))
    gcongr
    linarith
  have h7 : A = ∑ k, sInf (rad p (b k)) + Fintype.card κ * ε := by
    rw [hA, ha, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h8 : ((Fintype.card κ : ℝ) + 1) * ε = δ := by rw [hεd]; field_simp
  linarith
theorem prop_gauge_radius (h : IsPre D p) : IsPre D (fun t => sInf (rad p t)) := by
  classical
  have h0 : ∀ t, 0 ≤ sInf (rad p t) := fun t => Real.sInf_nonneg fun _ ha => ha.1.le
  refine ⟨h0, le_antisymm ?_ ?_, ?_, fun t b hb => prop_gauge_radius_cover h t b hb⟩
  · refine le_of_forall_pos_le_add fun δ hδ => csInf_le (rad_bdd p 1) ?_
    simpa [h.one] using h.mem_rad 1 hδ
  · refine le_csInf ⟨_, h.mem_rad 1 one_pos⟩ ?_
    rintro a ⟨ha, C, hC⟩
    by_contra hlt
    rw [not_le] at hlt
    have hC1 := h.rad_const_pos hC
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / C by positivity) hlt
    have := hC m
    rw [one_pow, h.one] at this
    rw [lt_div_iff₀ (by positivity)] at hm
    linarith
  · intro s t
    have key : ∀ a ∈ rad p s, ∀ b ∈ rad p t, sInf (rad p (s * t)) ≤ a * b := by
      rintro a ⟨ha, C, hC⟩ b ⟨hb, C', hC'⟩
      refine csInf_le (rad_bdd p _) ⟨by positivity, C * C', fun m => ?_⟩
      rw [mul_pow, mul_pow]
      have h1 := h.rad_const_pos hC
      calc p (s ^ m * t ^ m) ≤ p (s ^ m) * p (t ^ m) := h.mul_le _ _
        _ ≤ (C * a ^ m) * (C' * b ^ m) :=
          mul_le_mul (hC m) (hC' m) (h.nonneg _) (by positivity)
        _ = _ := by ring
    have hs := h0 s
    have ht := h0 t
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set A := sInf (rad p s) with hA
    set B := sInf (rad p t) with hB
    obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (A + B + 1) ≤ δ := by
      refine ⟨min 1 (δ / (A + B + 1)), by positivity, min_le_left _ _, ?_⟩
      calc min 1 (δ / (A + B + 1)) * (A + B + 1) ≤ δ / (A + B + 1) * (A + B + 1) := by
            gcongr; exact min_le_right _ _
        _ = δ := by field_simp
    have := key (A + ε) (h.mem_rad_of_lt (by linarith)) (B + ε) (h.mem_rad_of_lt (by linarith))
    nlinarith
theorem prop_gauge_radius_le (h : IsPre D p) (t : M) : sInf (rad p t) ≤ p t :=
  le_of_forall_pos_le_add fun _ hδ => csInf_le (rad_bdd p t) (h.mem_rad t hδ)
theorem prop_gauge_radius_keeps (h : IsPre D p) {x y : M} {c : ℝ} (hc : 0 ≤ c) (hk : Keeps p x y c) :
    Keeps (fun t => sInf (rad p t)) x y c := by
  intro t
  have h1 : ∀ (m : ℕ) (s : M), p (s * x ^ m) ≤ c ^ m * p (s * y ^ m) := by
    intro m
    induction m with
    | zero => intro s; simp
    | succ m ih =>
      intro s
      calc p (s * x ^ (m + 1)) = p (s * x * x ^ m) := by rw [pow_succ', mul_assoc]
        _ ≤ c ^ m * p (s * x * y ^ m) := ih _
        _ = c ^ m * p (s * y ^ m * x) := by rw [mul_right_comm]
        _ ≤ c ^ m * (c * p (s * y ^ m * y)) := by gcongr; exact hk _
        _ = c ^ (m + 1) * p (s * y ^ (m + 1)) := by
          rw [mul_assoc s, ← pow_succ, pow_succ c m, mul_assoc]
  have h2 : ∀ a ∈ rad p (t * y), sInf (rad p (t * x)) ≤ c * a := by
    rintro a ⟨ha, C, hC⟩
    have hC1 := h.rad_const_pos hC
    refine le_of_forall_pos_le_add fun δ hδ => csInf_le (rad_bdd p _) ⟨by positivity, C, fun m => ?_⟩
    calc p ((t * x) ^ m) = p (t ^ m * x ^ m) := by rw [mul_pow]
      _ ≤ c ^ m * p (t ^ m * y ^ m) := h1 m _
      _ ≤ c ^ m * (C * a ^ m) := by rw [← mul_pow]; gcongr; exact hC m
      _ = C * (c * a) ^ m := by ring
      _ ≤ C * (c * a + δ) ^ m := by gcongr; linarith
  rcases hc.eq_or_lt with rfl | hc
  · simpa using h2 _ (h.mem_rad _ one_pos)
  · have h3 : sInf (rad p (t * x)) / c ≤ sInf (rad p (t * y)) := by
      refine le_csInf ⟨_, h.mem_rad _ one_pos⟩ fun a ha => ?_
      rw [div_le_iff₀ hc]
      exact (h2 a ha).trans (mul_comm _ _).le
    rw [div_le_iff₀ hc] at h3
    exact h3.trans (mul_comm _ _).le
theorem prop_gauge_radius_root (h : IsPre D p) {t : M} {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ∈ rad p (t ^ n)) :
    a ^ ((n : ℝ)⁻¹) ∈ rad p t := by
  obtain ⟨ha, C, hC⟩ := ha
  have hC1 := h.rad_const_pos hC
  set b := a ^ ((n : ℝ)⁻¹) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos ha _
  have hbn : b ^ n = a := Real.rpow_inv_natCast_pow ha.le (by omega)
  set E := max 1 (p t / b) with hE
  have hE1 : 1 ≤ E := le_max_left _ _
  refine ⟨hb0, C * E ^ n, fun m => ?_⟩
  have h1 : t ^ m = (t ^ n) ^ (m / n) * t ^ (m % n) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h2 : b ^ m = a ^ (m / n) * b ^ (m % n) := by
    rw [← hbn, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have h3 : p t ≤ E * b := by
    rw [← div_le_iff₀ hb0]; exact le_max_right _ _
  have h4 : p (t ^ (m % n)) ≤ E ^ n * b ^ (m % n) := by
    calc p (t ^ (m % n)) ≤ p t ^ (m % n) := h.pow_le _ _
      _ ≤ (E * b) ^ (m % n) := pow_le_pow_left₀ (h.nonneg t) h3 _
      _ = E ^ (m % n) * b ^ (m % n) := mul_pow _ _ _
      _ ≤ E ^ n * b ^ (m % n) := by
        gcongr
        exact (Nat.mod_lt _ hn).le
  rw [h1, h2]
  calc _ ≤ p ((t ^ n) ^ (m / n)) * p (t ^ (m % n)) := h.mul_le _ _
    _ ≤ (C * a ^ (m / n)) * (E ^ n * b ^ (m % n)) :=
      mul_le_mul (hC _) h4 (h.nonneg _) (by positivity)
    _ = _ := by ring
theorem prop_gauge_radius_eq (h : IsPre D p) (t : M) :
    sInf (rad p t) = ⨅ n : ℕ, p (t ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
  have hbdd : BddBelow (Set.range fun n : ℕ => p (t ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Real.rpow_nonneg (h.nonneg _) _⟩
  refine le_antisymm (le_ciInf fun n => ?_) (le_csInf ⟨_, h.mem_rad t one_pos⟩ ?_)
  · 
    have h1 : ∀ δ : ℝ, 0 < δ → sInf (rad p t) ≤ (p (t ^ (n + 1)) + δ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := fun δ hδ =>
      csInf_le (rad_bdd p t) (prop_gauge_radius_root h n.succ_pos (h.mem_rad _ hδ))
    have h2 : Filter.Tendsto (fun δ : ℝ => (p (t ^ (n + 1)) + δ) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (p (t ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹))) := by
      have h3 : Continuous fun δ : ℝ => (p (t ^ (n + 1)) + δ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) :=
        (Real.continuous_rpow_const (by positivity)).comp (continuous_const.add continuous_id)
      have h4 := h3.tendsto 0
      rw [add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h2 (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => h1 δ hδ)
  · 
    rintro a ⟨ha, C, hC⟩
    have hC1 := h.rad_const_pos hC
    have h1 : ∀ n : ℕ, ⨅ n : ℕ, p (t ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) ≤ C ^ (((n + 1 : ℕ) : ℝ)⁻¹) * a := by
      intro n
      refine (ciInf_le hbdd n).trans ?_
      calc p (t ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) ≤ (C * a ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) :=
            Real.rpow_le_rpow (h.nonneg _) (hC _) (by positivity)
        _ = C ^ (((n + 1 : ℕ) : ℝ)⁻¹) * a := by
          rw [Real.mul_rpow (by linarith) (by positivity), Real.pow_rpow_inv_natCast ha.le n.succ_ne_zero]
    have h2 : Filter.Tendsto (fun n : ℕ => C ^ (((n + 1 : ℕ) : ℝ)⁻¹) * a) Filter.atTop (nhds (C ^ (0 : ℝ) * a)) := by
      refine Filter.Tendsto.mul_const a ?_
      refine ((Real.continuous_const_rpow (by linarith : C ≠ 0)).tendsto 0).comp ?_
      exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    rw [Real.rpow_zero, one_mul] at h2
    exact ge_of_tendsto' h2 h1
theorem prop_gauge_radius_pow (h : IsPre D p) (hr : ∀ t, sInf (rad p t) = p t) (t : M) (n : ℕ) :
    p (t ^ n) = p t ^ n := by
  refine le_antisymm (h.pow_le t n) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h.one]
  rw [← hr (t ^ n)]
  refine le_csInf ⟨_, h.mem_rad _ one_pos⟩ fun a ha => ?_
  have h5 : p t ≤ a ^ ((n : ℝ)⁻¹) := by
    rw [← hr t]
    exact csInf_le (rad_bdd p t) (prop_gauge_radius_root h hn ha)
  calc p t ^ n ≤ (a ^ ((n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ (h.nonneg t) h5 n
    _ = a := Real.rpow_inv_natCast_pow ha.1.le (by omega)
theorem prop_gauge_localize (h : IsPre D p) {f : M} (hf : 0 < p f) (hpow : ∀ n, p (f ^ n) = p f ^ n) :
    ∃ q : M → ℝ, IsPre D q ∧ (∀ t, q t ≤ p t) ∧ Keeps q 1 f (p f)⁻¹ ∧
      ∀ x y c, 0 ≤ c → Keeps p x y c → Keeps q x y c := by
  set P : ℕ → M → ℝ := fun n t => p (t * f ^ n) / p f ^ n with hP
  have anti : Antitone P := by
    refine antitone_nat_of_succ_le fun n t => ?_
    simp only [hP]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc p (t * f ^ (n + 1)) * p f ^ n ≤ (p (t * f ^ n) * p f) * p f ^ n := by
          gcongr
          rw [pow_succ, ← mul_assoc]
          exact h.mul_le _ _
      _ = p (t * f ^ n) * p f ^ (n + 1) := by ring
  have nonneg : ∀ n t, 0 ≤ P n t := fun n t => div_nonneg (h.nonneg _) (by positivity)
  have hle : ∀ n t, ⨅ j, P j t ≤ P n t := fun n t =>
    ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact nonneg i t⟩ n
  refine ⟨fun t => ⨅ n, P n t, isPre_iInf anti.directed_ge nonneg ?_ ?_ ?_, ?_, ?_, ?_⟩
  · intro n
    simp only [hP, one_mul, hpow]
    exact div_self (by positivity)
  · intro n s t
    refine ⟨n + n, ?_⟩
    simp only [hP]
    rw [div_mul_div_comm, ← pow_add]
    gcongr
    have : s * t * f ^ (n + n) = (s * f ^ n) * (t * f ^ n) := by
      rw [pow_add]; exact mul_mul_mul_comm _ _ _ _
    rw [this]
    exact h.mul_le _ _
  · intro n κ _ t b hb
    have h1 := h.le_sum _ _ (D.mul (f ^ n) hb)
    simp only [hP]
    rw [← Finset.sum_div]
    gcongr
  · intro t
    simpa [hP] using hle 0 t
  · intro t
    rw [mul_one, Real.mul_iInf_of_nonneg (by positivity)]
    refine le_ciInf fun n => (hle (n + 1) t).trans (le_of_eq ?_)
    simp only [hP]
    rw [pow_succ' f n, ← mul_assoc, pow_succ]
    field_simp
  · intro x y c hc hk
    refine keeps_iInf nonneg hc fun n t => ?_
    simp only [hP]
    rw [mul_div_assoc']
    gcongr
    have := hk (t * f ^ n)
    rwa [mul_right_comm, mul_right_comm t y]
theorem prop_gauge_monoid {p₀ : M → ℝ} (h₀ : IsPre D p₀) :
    ∃ F : M → ℝ, IsPre D F ∧ (∀ s t, F (s * t) = F s * F t) ∧ (∀ t, F t ≤ p₀ t) ∧
      ∀ x y c, 0 ≤ c → Keeps p₀ x y c → Keeps F x y c := by
  obtain ⟨p, hp, hle, hkeep, hmin⟩ := prop_gauge_minimal h₀
  have hrad : ∀ t, sInf (rad p t) = p t :=
    hmin _ (prop_gauge_radius hp) (fun x y c hc hk => prop_gauge_radius_keeps hp hc (hkeep x y c hc hk))
      (prop_gauge_radius_le hp)
  refine ⟨p, hp, fun s f => le_antisymm (hp.mul_le s f) ?_, hle, hkeep⟩
  rcases (hp.nonneg f).eq_or_lt with hf | hf
  · 
    rw [← hf, mul_zero]
    exact hp.nonneg _
  · 
    obtain ⟨q, hq, hqle, hqk, hqkeep⟩ := prop_gauge_localize hp hf (prop_gauge_radius_pow hp hrad f)
    have hqp := hmin q hq (fun x y c hc hk => hqkeep x y c hc (hkeep x y c hc hk)) hqle
    have h1 := hqk s
    rw [hqp, hqp, mul_one, inv_mul_eq_div, le_div_iff₀ hf] at h1
    exact h1
end Monoid
theorem prop_gauge (p : PreSpec K I) :
    ∃ φ : Spec K I, (∀ t, φ.F t ≤ p.p t) ∧
      ∀ (x y : Ten K I) (c : ℝ), 0 ≤ c → (∀ t, p.p (t * x) ≤ c * p.p (t * y)) →
        ∀ t, φ.F (t * x) ≤ c * φ.F (t * y) := by
  obtain ⟨F, hF, hmul, hle, hk⟩ := prop_gauge_monoid (isPre_onCls p)
  refine ⟨⟨fun t => F (cls t), fun _ => hF.nonneg _, hF.one, fun s t => by rw [cls_mul, hmul],
    fun s b hb => hF.le_sum _ _ (tenCover_cov.2 hb)⟩, fun t => ?_, fun x y c hc h t => ?_⟩
  · exact (hle (cls t)).trans (onCls_cls p t).le
  · have h1 := hk (cls x) (cls y) c hc (keeps_onCls h) (cls t)
    rwa [← cls_mul, ← cls_mul] at h1
section Certificates
variable {M : Type*} [CommMonoid M] {D : Cover M} {B : Type} [Fintype B]
theorem thm_duality_gauge {C : M} {A : B → M} {η : ℝ} (hη : 0 < η)
    (hone : ∀ t : M, ∃ r : ℕ, D.cov t (fun _ : Fin r => (1 : M)))
    (h : ∀ k W, Cert D C A η 1 k W → 1 ≤ W) :
    IsPre D (fun t => sInf {W | ∃ k, Cert D C A η t k W}) ∧
      ∀ β, Keeps (fun t => sInf {W | ∃ k, Cert D C A η t k W}) (A β) C η := by
  set S : M → Set ℝ := fun t => {W | ∃ k, Cert D C A η t k W} with hS
  have hne : ∀ t, (S t).Nonempty := by
    intro t
    obtain ⟨r, hr⟩ := hone t
    exact ⟨_, 0, Cert.cover hr fun _ => Cert.one 0⟩
  have h0 : ∀ t, ∀ w ∈ S t, 0 ≤ w := fun t w ⟨k, hk⟩ => hk.nonneg hη
  refine ⟨isPre_sInf hne h0 ⟨0, Cert.one 0⟩ (fun w ⟨k, hk⟩ => h k w hk)
    (fun s t a ⟨k, hk⟩ b ⟨l, hl⟩ => ⟨k + l, hk.mul hη hl⟩) ?_, fun β => ?_⟩
  · intro κ _ t b hb w hw
    choose k hk using hw
    exact ⟨_, ⟨∑ j, k j, Cert.cover hb fun j => (hk j).raise hη
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩, le_rfl⟩
  · exact keeps_sInf hne h0 hη fun t w ⟨k, hk⟩ => ⟨k + 1, hk.mul_gen hη β⟩
theorem thm_duality_exchange {C : M} {A : B → M} {η : ℝ} (hη : 0 < η) {k₀ : ℕ} {W : ℝ}
    (h : Cert D C A η 1 k₀ W) (hW1 : W < 1) :
    ∃ (κ : Type) (_ : Fintype κ) (u : κ → ℕ) (v : κ → B → ℕ), (∀ j, u j + ∑ β, v j β = k₀ + 1) ∧
      (∀ j, u j < k₀ + 1) ∧ D.cov (C ^ (k₀ + 1)) (fun j => C ^ u j * mon A (v j)) ∧
      ∑ j, η ^ (∑ β, v j β) ≤ 1 := by
  obtain ⟨κ, _, u, v, hu, hc, hW⟩ := h.raise hη (Nat.le_succ k₀)
  rw [one_mul] at hc
  have hlt : ∑ j, η ^ (∑ β, v j β) < 1 := hW.trans_lt hW1
  refine ⟨κ, inferInstance, u, v, hu, fun j => ?_, hc, hlt.le⟩
  by_contra hge
  have h1 := hu j
  have h2 : ∑ β, v j β = 0 := by omega
  have h3 := Finset.single_le_sum (f := fun j => η ^ (∑ β, v j β))
    (fun j _ => by positivity) (Finset.mem_univ j)
  simp only [h2, pow_zero] at h3
  linarith
theorem thm_duality_replace {C : M} {A : B → M} {η : ℝ} (hη : 0 < η) {k : ℕ} {κ : Type} [Fintype κ] {u : κ → ℕ}
    {v : κ → B → ℕ} (hu : ∀ j, u j + ∑ β, v j β = k) (huk : ∀ j, u j < k)
    (hc : D.cov (C ^ k) (fun j => C ^ u j * mon A (v j))) (hw : ∑ j, η ^ (∑ β, v j β) ≤ 1) (N : ℕ) :
    ∃ (κ' : Type) (_ : Fintype κ') (u' : κ' → ℕ) (v' : κ' → B → ℕ),
      (∀ j, u' j < k) ∧ (∀ j, u' j + ∑ β, v' j β = N) ∧
      D.cov (C ^ N) (fun j => C ^ u' j * mon A (v' j)) ∧ ∑ j, η ^ (∑ β, v' j β) ≤ 1 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases lt_or_ge N k with hN | hN
    · exact ⟨Unit, inferInstance, fun _ => N, fun _ _ => 0, fun _ => by simpa using hN,
        by simp, by simpa [mon_zero] using D.refl (C ^ N), by simp⟩
    · have hN' : ∀ j, N - k + u j < N := fun j => by have := huk j; omega
      choose μ i u' v' hu' hs' hc' hw' using fun j => ih _ (hN' j)
      refine ⟨Σ j, μ j, inferInstance, fun x => u' x.1 x.2, fun x β => v x.1 β + v' x.1 x.2 β,
        fun x => hu' _ _, fun x => ?_, ?_, ?_⟩
      · have h1 := hs' x.1 x.2
        have h2 := hu x.1
        rw [Finset.sum_add_distrib]
        dsimp only
        omega
      · have h1 : D.cov (C ^ N) (fun j => C ^ (N - k + u j) * mon A (v j)) := by
          have h2 := D.mul (C ^ (N - k)) hc
          rw [← pow_add, Nat.add_sub_cancel' hN] at h2
          convert h2 using 2 with j
          rw [pow_add]
          ac_rfl
        refine D.bind (c := fun j (x : μ j) =>
          C ^ u' j x * mon A (fun β => v j β + v' j x β)) h1 fun j => ?_
        have h2 := D.mul (mon A (v j)) (hc' j)
        convert h2 using 2 with x
        rw [mon_add]
        ac_rfl
      · rw [Fintype.sum_sigma]
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) hw
        calc ∑ x, η ^ (∑ β, (v j β + v' j x β)) =
            η ^ (∑ β, v j β) * ∑ x, η ^ (∑ β, v' j x β) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by rw [← pow_add, Finset.sum_add_distrib]
          _ ≤ η ^ (∑ β, v j β) * 1 := by gcongr; exact hw' j
          _ = _ := mul_one _
omit [Fintype B] in
theorem thm_duality_copies {C a : M} {c : ℕ} (hc : D.cov C (fun _ : Fin c => a)) (n : ℕ) :
    ∃ (μ : Type) (_ : Fintype μ), Fintype.card μ = c ^ n ∧ D.cov (C ^ n) (fun _ : μ => a ^ n) := by
  induction n with
  | zero => exact ⟨Unit, inferInstance, by simp, by simpa using D.refl (1 : M)⟩
  | succ n ih =>
    obtain ⟨μ, _, hμ, hcov⟩ := ih
    refine ⟨Σ _ : μ, Fin c, inferInstance, ?_, ?_⟩
    · rw [Fintype.card_sigma]
      simp [hμ, pow_succ]
    · have := D.mul_mul hcov hc
      simpa only [pow_succ] using this
theorem thm_duality_cover {C : M} {A : B → M} {η : ℝ} (hη : 0 < η) (hη1 : η < 1) {β₀ : B} {c : ℕ}
    (hcA : D.cov C (fun _ : Fin c => A β₀)) {k₀ : ℕ} {W : ℝ} (h : Cert D C A η 1 k₀ W) (hW1 : W < 1) (N : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (v : κ → B → ℕ),
      (Fintype.card κ : ℝ) ≤ ((c : ℝ) + 1) ^ (k₀ + 1) * (η⁻¹) ^ N ∧ (∀ j, ∑ β, v j β = N) ∧
      D.cov (C ^ N) (fun j => mon A (v j)) := by
  classical
  obtain ⟨κ, _, u, v, hu, huk, hc, hw⟩ := thm_duality_exchange hη h hW1
  obtain ⟨κ', _, u', v', hu', hs', hc', hw'⟩ := thm_duality_replace hη hu huk hc hw N
  choose μ i hμ hcov using fun j : κ' => thm_duality_copies hcA (u' j)
  set E : ℝ := ((c : ℝ) + 1) ^ (k₀ + 1) with hE
  refine ⟨Σ j, μ j, inferInstance, fun x β => v' x.1 β + if β = β₀ then u' x.1 else 0,
    ?_, fun x => ?_, ?_⟩
  · rw [Fintype.card_sigma]
    push_cast
    have h1 : ∀ j, (Fintype.card (μ j) : ℝ) ≤ E := fun j => by
      rw [hμ j]
      push_cast
      calc (c : ℝ) ^ u' j ≤ ((c : ℝ) + 1) ^ u' j := by gcongr; linarith
        _ ≤ E := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) c]) (hu' j).le
    have h2 : (Fintype.card κ' : ℝ) * η ^ N ≤ 1 := by
      refine le_trans ?_ hw'
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j _ => pow_le_pow_of_le_one hη.le hη1.le ?_
      have := hs' j
      omega
    calc ∑ j, (Fintype.card (μ j) : ℝ) ≤ ∑ _j : κ', E := Finset.sum_le_sum fun j _ => h1 j
      _ = Fintype.card κ' * E := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card κ' * η ^ N) * (E * (η⁻¹) ^ N) := by
        rw [inv_pow]
        field_simp
      _ ≤ 1 * (E * (η⁻¹) ^ N) := by gcongr
      _ = _ := one_mul _
  · have := hs' x.1
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    omega
  · refine D.bind (b := fun j => C ^ u' j * mon A (v' j))
      (c := fun j (_ : μ j) => mon A (fun β => v' j β + if β = β₀ then u' j else 0)) hc' fun j => ?_
    have h1 := D.mul (mon A (v' j)) (hcov j)
    convert h1 using 2 with x
    rw [mon_add, mon_single]
    exact mul_comm _ _
end Certificates
theorem thm_duality [Nonempty I] {B : Type} [Fintype B] [DecidableEq B] {C : Ten K I} {A : B → Ten K I}
    (hC : ∃ x, C.val x ≠ 0) (hA : ∃ β x, (A β).val x ≠ 0) (h : ∀ φ : Spec K I, ∃ β, φ.F C ≤ φ.F (A β)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ (m : ℕ) (v : Fin m → B → ℕ), (m : ℝ) ≤ 2 ^ (ε * N) ∧
      (∀ i, ∑ β, v i β = N) ∧
      SumRestr (Ten.kpow C N) fun i => Ten.prod fun β => Ten.kpow (A β) (v i β) := by
  have hη : (0 : ℝ) < 2 ^ (-(ε / 2)) := by positivity
  have hη1 : (2 : ℝ) ^ (-(ε / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hinv : ((2 : ℝ) ^ (-(ε / 2)))⁻¹ = 2 ^ (ε / 2) := by rw [← Real.rpow_neg (by norm_num), neg_neg]
  have hsq : ∀ N : ℕ, ((2 : ℝ) ^ (ε / 2)) ^ N * ((2 : ℝ) ^ (ε / 2)) ^ N = 2 ^ (ε * N) := by
    intro N
    rw [← mul_pow, ← Real.rpow_add (by norm_num), add_halves, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hcov : ∀ (t : Ten K I) {s : Ten K I}, Restr 1 s →
      ∃ r : ℕ, (tenCover K I).cov (cls t) (fun _ : Fin r => cls s) := fun t s hs => by
    obtain ⟨r, hr⟩ := tensor_covered_by_ones t
    exact ⟨r, tenCover_cov.2 (hr.mono fun _ => hs)⟩
  have hone : ∀ t : Cls K I, ∃ r : ℕ, (tenCover K I).cov t (fun _ : Fin r => (1 : Cls K I)) := by
    intro t
    obtain ⟨r, hr⟩ := hcov (rep t) (Restr.refl 1)
    rw [cls_rep] at hr
    exact ⟨r, hr⟩
  obtain ⟨β₀, hβ₀⟩ := hA
  by_cases hcert : ∃ k W, Cert (tenCover K I) (cls C) (fun β => cls (A β)) (2 ^ (-(ε / 2))) 1 k W ∧ W < 1
  · 
    obtain ⟨k, W, hc, hW⟩ := hcert
    obtain ⟨c, hcA⟩ := hcov C (tensor_one_restr hβ₀)
    have hbase : (1 : ℝ) < 2 ^ (ε / 2) := Real.one_lt_rpow one_lt_two (by linarith)
    obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (((c : ℝ) + 1) ^ (k + 1)) hbase
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨κ, _, v, hcard, hv, hc⟩ := thm_duality_cover hη hη1 (β₀ := β₀) hcA hc hW N
    let e := Fintype.equivFin κ
    refine ⟨Fintype.card κ, fun i => v (e.symm i), ?_, fun i => hv _, ?_⟩
    · rw [hinv] at hcard
      refine hcard.trans (le_trans ?_ (hsq N).le)
      gcongr
      exact hN₀.le.trans (pow_le_pow_right₀ hbase.le hN)
    simp only [cls_mon, ← cls_kpow] at hc
    exact (tenCover_cov.1 hc).reindex e.symm
  · 
    exfalso
    push Not at hcert
    obtain ⟨hp, hA⟩ := thm_duality_gauge (D := tenCover K I) (C := cls C) (A := fun β => cls (A β)) hη hone hcert
    obtain ⟨φ, -, hk⟩ := prop_gauge (ofCls hp)
    obtain ⟨β, hβ⟩ := h φ
    have h2 := hk (A β) C _ hη.le (fun t => by
      have h5 := hA β (cls t)
      rw [← cls_mul, ← cls_mul] at h5
      exact h5) 1
    rw [(def_spectral_congr φ).2 (Equi.one_mul _), (def_spectral_congr φ).2 (Equi.one_mul _)] at h2
    have h3 : 1 ≤ φ.F C := (def_spectral_values φ C).1 hC
    nlinarith
end Paper
end

-- Paper.Extension
section
namespace Paper
open Ov Ov.Ten Ov.Duality Nc.Price Finset
variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I]
variable {I' : Type} [Fintype I'] [DecidableEq I'] {L : Type} [Fintype L]
noncomputable def extendProduct (π : L → I' → I) (θ : L → ℝ) (φ : Spec K I) (t : Ten K I') : ℝ :=
  ∏ l, φ.F (Ten.push (π l) t) ^ θ l
theorem prop_extend_product (π : L → I' → I) (θ : L → ℝ) (hθ : ∀ l, 0 ≤ θ l) (φ : Spec K I) :
    (∀ t, 0 ≤ extendProduct π θ φ t) ∧ extendProduct π θ φ 1 = 1 ∧
    (∀ s t, extendProduct π θ φ (s * t) = extendProduct π θ φ s * extendProduct π θ φ t) ∧
    ∀ {s t}, Restr s t → extendProduct π θ φ s ≤ extendProduct π θ φ t := by
  refine ⟨fun t => Finset.prod_nonneg fun l _ => Real.rpow_nonneg (φ.nonneg _) _, ?_, fun s t => ?_, fun {s t} h => ?_⟩
  · refine Finset.prod_eq_one fun l _ => ?_
    rw [(def_spectral_congr φ).2 (tensor_push_one _), φ.one, Real.one_rpow]
  · rw [extendProduct, extendProduct, extendProduct, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [(def_spectral_congr φ).2 (tensor_push_mul _ s t), φ.mul, Real.mul_rpow (φ.nonneg _) (φ.nonneg _)]
  · exact Finset.prod_le_prod (fun l _ => Real.rpow_nonneg (φ.nonneg _) _) fun l _ =>
      Real.rpow_le_rpow (φ.nonneg _) ((def_spectral_congr φ).1 ((tensor_push_cover _).2 h)) (hθ l)
theorem prop_extend_cover (ι : I → I') {A : Ten K I} {κ : Type} [Fintype κ] {b : κ → Ten K I'}
    (h : Ten.SumRestr (Ten.push ι A) b) :
    ∃ c : κ → Ten K I, Ten.SumRestr A c ∧
      ∀ k, ∀ π : I' → I, (∀ i, π (ι i) = i) → Ten.Restr (c k) (Ten.push π (b k)) := by
  obtain ⟨v, hv, hr⟩ := Ten.sumRestr_iff.1 h
  let emb : (∀ i, A.ι i) → ∀ q, (Ten.push ι A).ι q := fun x q j => x j.1
  refine ⟨fun k => A.withVal fun x => v k (emb x), Ten.SumRestr.of_withVal A _ fun x => ?_,
    fun k π hπ => ?_⟩
  · exact hv (emb x)
  · have h1 : Ten.Restr (Ten.push ι (A.withVal fun x => v k (emb x)))
        ((Ten.push ι A).withVal (v k)) := by
      refine Ten.Restr.of_map' (fun q x => x) fun x => ?_
      rw [Ten.push_val]
      change v k _ = v k _
      congr 1
      funext q j
      obtain ⟨j, rfl⟩ := j
      rfl
    have h2 := (tensor_push_cover π).2 (h1.trans (hr k))
    have h3 : π ∘ ι = id := funext hπ
    have h4 := tensor_push_comp π ι (A.withVal fun x => v k (emb x))
    rw [h3] at h4
    exact (h4.trans (tensor_push_id _)).2.trans h2
theorem prop_extend_lower (ι : I → I') (π : L → I' → I) (hπ : ∀ l i, π l (ι i) = i) (θ : L → ℝ) (hθ : ∀ l, 0 ≤ θ l)
    (hθ1 : ∑ l, θ l = 1) (φ : Spec K I) (A : Ten K I) {κ : Type} [Fintype κ] (b : κ → Ten K I')
    (hb : SumRestr (Ten.push ι A) b) : φ.F A ≤ ∑ k, extendProduct π θ φ (b k) := by
  obtain ⟨a, ha, hr⟩ := prop_extend_cover ι hb
  refine (φ.le_sum A a ha).trans (Finset.sum_le_sum fun k _ => ?_)
  rcases (φ.nonneg (a k)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact (prop_extend_product π θ hθ φ).1 _
  · calc φ.F (a k) = φ.F (a k) ^ (∑ l, θ l) := by rw [hθ1, Real.rpow_one]
      _ = ∏ l, φ.F (a k) ^ θ l := Real.rpow_sum_of_pos h0 _ _
      _ ≤ extendProduct π θ φ (b k) := Finset.prod_le_prod (fun l _ => Real.rpow_nonneg h0.le _) fun l _ =>
        Real.rpow_le_rpow h0.le ((def_spectral_congr φ).1 (hr k _ (hπ l))) (hθ l)
theorem prop_extend_upper (ι : I → I') (π : L → I' → I) (hπ : ∀ l i, π l (ι i) = i) (θ : L → ℝ)
    (hθ1 : ∑ l, θ l = 1) (φ : Spec K I) (A : Ten K I) : extendProduct π θ φ (Ten.push ι A) = φ.F A := by
  have retr : ∀ l, Equi (Ten.push (π l) (Ten.push ι A)) A := by
    intro l
    have h := tensor_push_comp (π l) ι A
    rw [show π l ∘ ι = id from funext (hπ l)] at h
    exact h.trans (tensor_push_id _)
  have h1 : extendProduct π θ φ (Ten.push ι A) = ∏ l, φ.F A ^ θ l :=
    Finset.prod_congr rfl fun l _ => by rw [(def_spectral_congr φ).2 (retr l)]
  rw [h1]
  rcases (φ.nonneg A).eq_or_lt with h0 | h0
  · obtain ⟨l, hl⟩ : ∃ l, θ l ≠ 0 := by
      by_contra hne
      push Not at hne
      simp [hne] at hθ1
    rw [← h0]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (Real.zero_rpow hl)
  · rw [← Real.rpow_sum_of_pos h0, hθ1, Real.rpow_one]
theorem prop_extend_gauge (ι : I → I') (π : L → I' → I) (hπ : ∀ l i, π l (ι i) = i) (θ : L → ℝ) (hθ : ∀ l, 0 ≤ θ l)
    (hθ1 : ∑ l, θ l = 1) (φ : Spec K I) :
    ∃ p : PreSpec K I', (∀ t, p.p t ≤ extendProduct π θ φ t) ∧ ∀ A : Ten K I, p.p (Ten.push ι A) = φ.F A := by
  classical
  obtain ⟨f0, f1, fmul, fmono⟩ := prop_extend_product π θ hθ φ
  set f : Ten K I' → ℝ := extendProduct π θ φ with hf
  have hcongr : ∀ {s t : Ten K I'}, Equi s t → f s = f t := fun h => le_antisymm (fmono h.1) (fmono h.2)
  set S : Cls K I' → Set ℝ := fun m => {W | ∃ (κ : Type) (_ : Fintype κ) (b : κ → Cls K I'),
    (tenCover K I').cov m b ∧ ∑ k, f (rep (b k)) = W} with hS
  have hne : ∀ t, (S t).Nonempty := fun t =>
    ⟨_, Unit, inferInstance, fun _ => t, (tenCover K I').refl t, rfl⟩
  have h0 : ∀ t, ∀ w ∈ S t, 0 ≤ w := by
    rintro t w ⟨κ, _, b, -, rfl⟩
    exact Finset.sum_nonneg fun k _ => f0 _
  have hlow : ∀ A : Ten K I, ∀ w ∈ S (cls (Ten.push ι A)), φ.F A ≤ w := by
    rintro A w ⟨κ, _, b, hb, rfl⟩
    exact prop_extend_lower ι π hπ θ hθ hθ1 φ A _ ((rep_cls _).2.trans_sum hb)
  have hup : ∀ t : Ten K I', f t ∈ S (cls t) := fun t =>
    ⟨Unit, inferInstance, fun _ => cls t, (tenCover K I').refl _, by
      simpa using hcongr (rep_cls t)⟩
  have hpre : IsPre (tenCover K I') (fun t => sInf (S t)) := by
    refine isPre_sInf hne h0 ?_ ?_ ?_ ?_
    · have h := hup 1
      rwa [f1, cls_one] at h
    · intro w hw
      rw [← cls_one, ← cls_eq.2 (tensor_push_one ι)] at hw
      have h := hlow 1 w hw
      rwa [φ.one] at h
    · rintro s t a ⟨κ, _, b, hb, rfl⟩ a' ⟨κ', _, b', hb', rfl⟩
      refine ⟨Σ _ : κ, κ', inferInstance, _, (tenCover K I').mul_mul hb hb', ?_⟩
      rw [Fintype.sum_sigma, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      rw [← fmul]
      exact hcongr (rep_cls _)
    · intro κ _ t b hb w hw
      choose μ i c hc hw using hw
      refine ⟨_, ⟨Σ k, μ k, inferInstance, _, (tenCover K I').bind hb hc, rfl⟩, ?_⟩
      rw [Fintype.sum_sigma]
      exact (Finset.sum_congr rfl fun k _ => hw k).le
  have Pf : ∀ t, (ofCls hpre).p t ≤ f t := fun t => csInf_le ⟨0, fun _ hw => h0 _ _ hw⟩ (hup t)
  exact ⟨ofCls hpre, Pf, fun A => le_antisymm ((Pf _).trans (prop_extend_upper ι π hπ θ hθ1 φ A).le)
    (le_csInf (hne _) (hlow A))⟩
theorem prop_extend_localize (p : PreSpec K I) (f : Ten K I) (hf : 0 < p.p f)
    (hpow : ∀ n, p.p (Ten.kpow f n) = p.p f ^ n) :
    ∃ q : PreSpec K I, (∀ t, q.p t ≤ p.p t) ∧ ∀ t, q.p (t * 1) ≤ (p.p f)⁻¹ * q.p (t * f) := by
  obtain ⟨q, hq, hle, hk, -⟩ := prop_gauge_localize (isPre_onCls p) (f := cls f) (by simpa using hf)
    (fun n => by rw [← cls_kpow, onCls_cls, onCls_cls, hpow])
  refine ⟨ofCls hq, fun t => (hle _).trans (onCls_cls p t).le, fun t => ?_⟩
  have := hk (cls t)
  rw [onCls_cls] at this
  change q (cls (t * 1)) ≤ _ * q (cls (t * f))
  rwa [cls_mul, cls_mul]
theorem prop_extend (ι : I → I') (π : L → I' → I) (hπ : ∀ l i, π l (ι i) = i) (θ : L → ℝ) (hθ : ∀ l, 0 ≤ θ l)
    (hθ1 : ∑ l, θ l = 1) (φ : Spec K I) (C : Ten K I) :
    ∃ φ' : Spec K I', (∀ t, φ'.F t ≤ ∏ l, φ.F (Ten.push (π l) t) ^ θ l) ∧ φ'.F (Ten.push ι C) = φ.F C := by
  obtain ⟨p, pf, pA⟩ := prop_extend_gauge ι π hπ θ hθ hθ1 φ
  rcases (φ.nonneg C).eq_or_lt with hC | hC
  · 
    obtain ⟨φ', hφ', -⟩ := prop_gauge p
    exact ⟨φ', fun t => (hφ' t).trans (pf t),
      le_antisymm ((hφ' _).trans (pA C).le) (by rw [← hC]; exact φ'.nonneg _)⟩
  · obtain ⟨q, hq, hqk⟩ := prop_extend_localize p (Ten.push ι C) (by rwa [pA]) (fun n => by
      rw [← p.congr (Equi.push_kpow ι C n), pA, pA, φ.kpow])
    obtain ⟨φ', hφ', hk⟩ := prop_gauge q
    refine ⟨φ', fun t => (hφ' t).trans ((hq t).trans (pf t)),
      le_antisymm ((hφ' _).trans ((hq _).trans (pA C).le)) ?_⟩
    have h1 := hk 1 (Ten.push ι C) _ (by rw [pA]; positivity) hqk 1
    rw [(def_spectral_congr φ').2 (Equi.one_mul _), (def_spectral_congr φ').2 (Equi.one_mul _), φ'.one, pA,
      inv_mul_eq_div, le_div_iff₀ hC, one_mul] at h1
    exact h1
end Paper
end

-- Paper.Prices
section
namespace Paper
open Ov Ov.Ten Nc.Price Finset Filter MeasureTheory
variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I]
theorem def_price :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (d : V → V → ℝ), IsPrice K d ↔
      ∀ δ : ℝ, 0 < δ → ∃ (φ : Spec K V) (s : ℝ), 0 ≤ s ∧ ∀ u v, |d u v - s * φ.e u v| < δ) ∧
    ∀ (Y : Type) (w : Y → Y → ℝ), IsPrice K w ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (g : V → Y), IsPrice K fun u v => w (g u) (g v) := by
  refine ⟨fun V _ _ d => ⟨fun h δ hδ => h.exists_spec id hδ, fun h => isPrice_of_mem ?_⟩,
    fun Y w => ⟨fun h V _ _ g n f => h n fun i => g (f i), fun h n f => (h (Fin n) f).mem id⟩⟩
  rw [Prices, Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨φ, s, hs, hd⟩ := h δ hδ
  refine ⟨_, ⟨φ, s, hs, rfl⟩, (dist_pi_lt_iff hδ).2 fun u => (dist_pi_lt_iff hδ).2 fun v => ?_⟩
  rw [Real.dist_eq]
  exact hd u v
section Facts
variable {Y : Type*} {w : Y → Y → ℝ}
theorem def_price_pseudometric (h : IsPrice K w) :
    (∀ a b, 0 ≤ w a b) ∧ (∀ a, w a a = 0) ∧ (∀ a b, w a b = w b a) ∧ ∀ a b c, w a c ≤ w a b + w b c := by
  refine ⟨fun a b => ?_, fun a => ?_, fun a b => ?_, fun a b c => ?_⟩
  · have h2 : (fun i j : Fin 2 => w (![a, b] i) (![a, b] j)) ∈ {d : Fin 2 → Fin 2 → ℝ | 0 ≤ d 0 1} :=
      prices_induction (h 2 ![a, b]) (isClosed_le continuous_const (by fun_prop)) fun φ c hc => by
        obtain ⟨-, -, -, -, -, -, hI, -⟩ := lem_exponents φ
        exact mul_nonneg hc (hI 0 1).1
    exact h2
  · have h2 : (fun i j : Fin 1 => w (![a] i) (![a] j)) ∈ {d : Fin 1 → Fin 1 → ℝ | d 0 0 = 0} :=
      prices_induction (h 1 ![a]) (isClosed_eq (by fun_prop) continuous_const) fun φ c hc => by
        obtain ⟨-, -, -, h0, -⟩ := lem_exponents φ
        show c * φ.e 0 0 = 0
        rw [h0, mul_zero]
    exact h2
  · have h2 : (fun i j : Fin 2 => w (![a, b] i) (![a, b] j)) ∈ {d : Fin 2 → Fin 2 → ℝ | d 0 1 = d 1 0} :=
      prices_induction (h 2 ![a, b]) (isClosed_eq (by fun_prop) (by fun_prop)) fun φ c hc => by
        obtain ⟨-, -, -, -, hs, -⟩ := lem_exponents φ
        show c * φ.e 0 1 = c * φ.e 1 0
        rw [hs]
    exact h2
  · have h2 : (fun i j : Fin 3 => w (![a, b, c] i) (![a, b, c] j)) ∈
        {d : Fin 3 → Fin 3 → ℝ | d 0 2 ≤ d 0 1 + d 1 2} :=
      prices_induction (h 3 ![a, b, c]) (isClosed_le (by fun_prop) (by fun_prop)) fun φ c hc => by
        obtain ⟨-, -, -, -, -, ht, -⟩ := lem_exponents φ
        show c * φ.e 0 2 ≤ c * φ.e 0 1 + c * φ.e 1 2
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (ht _ _ _) hc
    exact h2
theorem def_price_pullback {Z : Type*} (h : IsPrice K w) (g : Z → Y) : IsPrice K fun a b => w (g a) (g b) :=
  fun n f => h n fun i => g (f i)
theorem def_price_multiple (h : IsPrice K w) {c : ℝ} (hc : 0 ≤ c) : IsPrice K fun a b => c * w a b :=
  fun n f => prices_smul (h n f) hc
theorem def_price_closed : IsClosed {w : Y → Y → ℝ | IsPrice K w} := by
  have : {w : Y → Y → ℝ | IsPrice K w} = ⋂ (n : ℕ) (f : Fin n → Y),
      (fun (w : Y → Y → ℝ) i j => w (f i) (f j)) ⁻¹' Prices K (Fin n) := by
    ext w
    simp [IsPrice]
  rw [this]
  exact isClosed_iInter fun n => isClosed_iInter fun f =>
    isClosed_closure.preimage (continuous_comp f)
theorem def_price_limit {ι : Type*} {l : Filter ι} [l.NeBot] {d : ι → Y → Y → ℝ}
    (h : ∀ a b, Tendsto (fun i => d i a b) l (nhds (w a b))) (hd : ∀ᶠ i in l, IsPrice K (d i)) : IsPrice K w := by
  refine def_price_closed.mem_of_tendsto ?_ hd
  rw [tendsto_pi_nhds]
  intro a
  rw [tendsto_pi_nhds]
  exact h a
theorem def_price_compact (C : Y → Y → ℝ) : IsCompact {w : Y → Y → ℝ | IsPrice K w ∧ ∀ a b, w a b ≤ C a b} := by
  have h1 : IsCompact {w : Y → Y → ℝ | ∀ a, w a ∈ {v : Y → ℝ | ∀ b, v b ∈ Set.Icc 0 (C a b)}} :=
    isCompact_pi_infinite fun a => isCompact_pi_infinite fun b => isCompact_Icc
  have h2 : IsClosed {w : Y → Y → ℝ | ∀ a b, w a b ≤ C a b} := by
    have : {w : Y → Y → ℝ | ∀ a b, w a b ≤ C a b} = ⋂ (a : Y) (b : Y), {w | w a b ≤ C a b} := by
      ext w; simp
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_le (by fun_prop) continuous_const
  refine h1.of_isClosed_subset (def_price_closed.inter h2) ?_
  rintro w ⟨hw, hC⟩ a b
  exact ⟨(def_price_pseudometric hw).1 a b, hC a b⟩
end Facts
end Paper
namespace Nc.Price
variable {K : Type} [Field K] {Y : Type*} {w : Y → Y → ℝ}
theorem IsPrice.nonneg (h : IsPrice K w) (a b : Y) : 0 ≤ w a b := (Paper.def_price_pseudometric h).1 a b
theorem IsPrice.self (h : IsPrice K w) (a : Y) : w a a = 0 := (Paper.def_price_pseudometric h).2.1 a
theorem IsPrice.symm (h : IsPrice K w) (a b : Y) : w a b = w b a := (Paper.def_price_pseudometric h).2.2.1 a b
theorem IsPrice.triangle (h : IsPrice K w) (a b c : Y) : w a c ≤ w a b + w b c :=
  (Paper.def_price_pseudometric h).2.2.2 a b c
theorem IsPrice.comp {Z : Type*} (h : IsPrice K w) (g : Z → Y) : IsPrice K fun a b => w (g a) (g b) :=
  Paper.def_price_pullback h g
theorem IsPrice.smul (h : IsPrice K w) {c : ℝ} (hc : 0 ≤ c) : IsPrice K fun a b => c * w a b :=
  Paper.def_price_multiple h hc
theorem isPrice_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {d : ι → Y → Y → ℝ}
    (h : ∀ a b, Filter.Tendsto (fun i => d i a b) l (nhds (w a b))) (hd : ∀ᶠ i in l, IsPrice K (d i)) : IsPrice K w :=
  Paper.def_price_limit h hd
theorem isCompact_isPrice_le (C : Y → Y → ℝ) : IsCompact {w : Y → Y → ℝ | IsPrice K w ∧ ∀ a b, w a b ≤ C a b} :=
  Paper.def_price_compact C
end Nc.Price
namespace Paper
open Ov Ov.Ten Nc.Price Finset Filter MeasureTheory
variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I]
section Spectral
variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
theorem prop_random_spectral (F : Spec K P) {m : ℕ} (θ : Fin m → ℝ) (hθ : ∀ l, 0 ≤ θ l)
    (hθ1 : ∑ l, θ l = 1) (σ : Fin m → Q → P) :
    ∃ F' : Spec K (P ⊕ Q), (∀ p p', F'.e (Sum.inl p) (Sum.inl p') = F.e p p') ∧
      ∀ a b, F'.e a b ≤ ∑ l, θ l * F.e (Sum.elim id (σ l) a) (Sum.elim id (σ l) b) := by
  classical
  obtain ⟨F', hle, hC⟩ := prop_extend (K := K) (Sum.inl : P → P ⊕ Q)
    (fun l => Sum.elim id (σ l)) (fun l i => rfl) θ hθ hθ1 F
    (Ten.prod fun e : P × P => Ten.wire K 2 e.1 e.2)
  have hb : ∀ a b, F'.e a b ≤ ∑ l, θ l * F.e (Sum.elim id (σ l) a) (Sum.elim id (σ l) b) := by
    intro a b
    have h1 := hle (Ten.wire K 2 a b)
    have h2 : ∀ l, F.F (Ten.push (Sum.elim id (σ l)) (Ten.wire K 2 a b)) =
        2 ^ F.e (Sum.elim id (σ l) a) (Sum.elim id (σ l) b) := by
      intro l
      rw [← F.pull_F, (F.pull _).wire_two, F.pull_e]
    simp only [h2] at h1
    rw [F'.wire_two] at h1
    have h3 : ∏ l, ((2 : ℝ) ^ F.e (Sum.elim id (σ l) a) (Sum.elim id (σ l) b)) ^ θ l =
        2 ^ ∑ l, θ l * F.e (Sum.elim id (σ l) a) (Sum.elim id (σ l) b) := by
      rw [Real.rpow_sum_of_pos (by norm_num)]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← Real.rpow_mul (by norm_num), mul_comm]
    rw [h3] at h1
    exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 h1
  refine ⟨F', ?_, hb⟩
  have hle' : ∀ p p', F'.e (Sum.inl p) (Sum.inl p') ≤ F.e p p' := by
    intro p p'
    refine (hb (Sum.inl p) (Sum.inl p')).trans (le_of_eq ?_)
    simp only [Sum.elim_inl, id]
    rw [← Finset.sum_mul, hθ1, one_mul]
  have hsum : ∑ e : P × P, F'.e (Sum.inl e.1) (Sum.inl e.2) = ∑ e : P × P, F.e e.1 e.2 := by
    rw [← F'.pull_F, (F'.pull _).prod, F.prod] at hC
    simp only [Spec.wire_two, Spec.pull_e] at hC
    rw [← Real.rpow_sum_of_pos (by norm_num), ← Real.rpow_sum_of_pos (by norm_num)] at hC
    have h2 := congrArg (Real.logb 2) hC
    rwa [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)]
      at h2
  intro p p'
  have h1 := (Finset.sum_eq_sum_iff_of_le
    (fun (e : P × P) _ => hle' e.1 e.2)).1 hsum (p, p') (Finset.mem_univ _)
  exact h1
end Spectral
section Random
theorem prop_random_compact {Z : Type*} (A B : Z → Z → ℝ)
    (h : ∀ S : Finset Z, ∃ d : S → S → ℝ, IsPrice K d ∧ ∀ a b : S, A a b ≤ d a b ∧ d a b ≤ B a b) :
    ∃ w' : Z → Z → ℝ, IsPrice K w' ∧ ∀ a b, A a b ≤ w' a b ∧ w' a b ≤ B a b := by
  classical
  choose d hd hAB using h
  let D : Finset Z → Z → Z → ℝ := fun T a b => if h : a ∈ T ∧ b ∈ T then d T ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
  have hD : ∀ {S T : Finset Z} (hT : S ⊆ T) (a b : S), D T a b = d T ⟨a, hT a.2⟩ ⟨b, hT b.2⟩ :=
    fun hT a b => dif_pos ⟨hT a.2, hT b.2⟩
  let U : Ultrafilter (Finset Z) := Ultrafilter.of atTop
  have hmem : ∀ S : Finset Z, ∀ᶠ T in (U : Filter (Finset Z)), S ⊆ T := fun S =>
    Ultrafilter.of_le _ (eventually_ge_atTop S)
  have key : ∀ S : Finset Z, ∃ v : S → S → ℝ, (IsPrice K v ∧ ∀ a b : S, v a b ≤ B a b) ∧
      ∀ a b : S, Tendsto (fun T => D T a b) U (nhds (v a b)) := by
    intro S
    obtain ⟨v, hv, hlim⟩ := (def_price_compact (K := K) fun a b : S => B a b).ultrafilter_le_nhds
      (U.map fun T (a b : S) => D T a b) (by
        rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
        filter_upwards [hmem S] with T hT
        have e : (fun a b : S => D T a b) = fun a b : S => d T ⟨a, hT a.2⟩ ⟨b, hT b.2⟩ := by
          funext a b
          exact hD hT a b
        refine ⟨?_, fun a b => (hD hT a b).le.trans (hAB T _ _).2⟩
        show IsPrice K fun a b : S => D T a b
        rw [e]
        exact def_price_pullback (hd T) fun a : S => (⟨a, hT a.2⟩ : T))
    have h1 : Tendsto (fun T (a b : S) => D T a b) U (nhds v) := hlim
    exact ⟨v, hv, fun a b => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h1 a) b⟩
  choose v hv hlim using key
  have ha : ∀ a b : Z, a ∈ ({a, b} : Finset Z) := fun a b => by simp
  have hb : ∀ a b : Z, b ∈ ({a, b} : Finset Z) := fun a b => by simp
  have hfit : ∀ (S : Finset Z) (a b : S), v S a b = v {a.1, b.1} ⟨a, ha _ _⟩ ⟨b, hb _ _⟩ := fun S a b =>
    tendsto_nhds_unique (hlim S a b) (hlim {a.1, b.1} ⟨a, ha _ _⟩ ⟨b, hb _ _⟩)
  refine ⟨fun a b => v {a, b} ⟨a, ha _ _⟩ ⟨b, hb _ _⟩, isPrice_of_finset fun S => ?_, fun a b => ⟨?_, ?_⟩⟩
  · have e : (fun a b : S => v {a.1, b.1} ⟨a, ha _ _⟩ ⟨b, hb _ _⟩) = v S := by
      funext a b
      exact (hfit S a b).symm
    rw [e]
    exact (hv S).1
  · refine ge_of_tendsto (hlim {a, b} ⟨a, ha _ _⟩ ⟨b, hb _ _⟩) ?_
    filter_upwards [hmem {a, b}] with T hT
    exact ((hAB T _ _).1.trans (hD hT ⟨a, ha _ _⟩ ⟨b, hb _ _⟩).ge :)
  · exact (hv {a, b}).2 ⟨a, ha _ _⟩ ⟨b, hb _ _⟩
theorem prop_random_limit {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] {w : P → P → ℝ}
    (hw : IsPrice K w) {m : ℕ} (θ : Fin m → ℝ) (hθ : ∀ l, 0 ≤ θ l) (hθ1 : ∑ l, θ l = 1) (σ : Fin m → Q → P) :
    ∃ w' : P ⊕ Q → P ⊕ Q → ℝ, IsPrice K w' ∧ (∀ p p', w' (Sum.inl p) (Sum.inl p') = w p p') ∧
      ∀ a b, w' a b ≤ ∑ l, θ l * w (Sum.elim id (σ l) a) (Sum.elim id (σ l) b) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have hle1 : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  choose φ s hs hφ using fun n : ℕ => hw.exists_spec (id : P → P) (hpos n)
  choose φ' h1 h2 using fun n => prop_random_spectral (φ n) θ hθ hθ1 σ
  let B : P ⊕ Q → P ⊕ Q → ℝ := fun a b => ∑ l, θ l * w (Sum.elim id (σ l) a) (Sum.elim id (σ l) b)
  let d : ℕ → P ⊕ Q → P ⊕ Q → ℝ := fun n a b => s n * (φ' n).e a b
  have hd : ∀ n, IsPrice K (d n) := fun n => def_price_multiple (isPrice_spec (φ' n)) (hs n)
  have hdB : ∀ n a b, d n a b ≤ B a b + 1 / (n + 1) := by
    intro n a b
    calc s n * (φ' n).e a b
        ≤ s n * ∑ l, θ l * (φ n).e (Sum.elim id (σ l) a) (Sum.elim id (σ l) b) :=
          mul_le_mul_of_nonneg_left (h2 n a b) (hs n)
      _ = ∑ l, θ l * (s n * (φ n).e (Sum.elim id (σ l) a) (Sum.elim id (σ l) b)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ l, θ l * (w (Sum.elim id (σ l) a) (Sum.elim id (σ l) b) + 1 / (n + 1)) := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hθ l)
        have h3 := (abs_lt.1 (hφ n (Sum.elim id (σ l) a) (Sum.elim id (σ l) b))).1
        simp only [id] at h3
        linarith
      _ = B a b + 1 / (n + 1) := by
        simp only [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hθ1, one_mul]
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨w', ⟨hw', -⟩, hlim⟩ := (def_price_compact (K := K) fun a b => B a b + 1).ultrafilter_le_nhds (U.map d) (by
    rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
    exact univ_mem' fun n => ⟨hd n, fun a b => (hdB n a b).trans (by linarith [hle1 n])⟩)
  have hlim' : ∀ a b, Tendsto (fun n => d n a b) U (nhds (w' a b)) := by
    intro a b
    have h3 : Tendsto d U (nhds w') := hlim
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h3 a) b
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) U (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  refine ⟨w', hw', fun p p' => ?_, fun a b => ?_⟩
  · have h3 : Tendsto (fun n => d n (Sum.inl p) (Sum.inl p') - w p p') U (nhds 0) := by
      refine squeeze_zero_norm (fun n => ?_) hzero
      have h4 := hφ n p p'
      simp only [id] at h4
      rw [Real.norm_eq_abs, abs_sub_comm]
      show |w p p' - s n * (φ' n).e (Sum.inl p) (Sum.inl p')| ≤ _
      rw [h1]
      exact h4.le
    have h4 := tendsto_nhds_unique h3 ((hlim' (Sum.inl p) (Sum.inl p')).sub_const (w p p'))
    linarith
  · exact le_of_tendsto_of_tendsto (hlim' a b) ((hzero.const_add (B a b)).trans (by rw [add_zero]))
      (Eventually.of_forall fun n => hdB n a b)
theorem prop_random_values {Y Q Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : Q → Ω → Y)
    (hfin : ∀ κ, (Set.range (σ κ)).Finite) (hmeas : ∀ κ y, MeasurableSet (σ κ ⁻¹' {y})) (T : Finset Q) :
    ∃ (m : ℕ) (θ : Fin m → ℝ) (π : Fin m → T → Y), (∀ l, 0 ≤ θ l) ∧ ∑ l, θ l = 1 ∧
      ∀ f : (T → Y) → ℝ, ∫ ω, f (fun κ : T => σ κ ω) ∂μ = ∑ l, θ l * f (π l) := by
  classical
  have hfin' : (Set.range fun ω (κ : T) => σ κ ω).Finite := by
    refine (Set.Finite.pi' fun κ : T => hfin κ).subset ?_
    rintro _ ⟨ω, rfl⟩ κ
    exact ⟨ω, rfl⟩
  let V : Finset (T → Y) := hfin'.toFinset
  have hV : ∀ ω, (fun κ : T => σ κ ω) ∈ V := fun ω => by simp [V]
  have hmeas' : ∀ f : T → Y, MeasurableSet {ω | (fun κ : T => σ κ ω) = f} := by
    intro f
    have : {ω | (fun κ : T => σ κ ω) = f} = ⋂ κ : T, σ κ ⁻¹' {f κ} := by
      ext ω
      simp [funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun κ => hmeas _ _
  let e : Fin V.card ≃ V := V.equivFin.symm
  have hmean : ∀ f : (T → Y) → ℝ, ∫ ω, f (fun κ : T => σ κ ω) ∂μ =
      ∑ l : Fin V.card, μ.real {ω | (fun κ : T => σ κ ω) = (e l : T → Y)} * f (e l) := by
    intro f
    have h1 : ∀ ω, f (fun κ : T => σ κ ω) = ∑ g ∈ V,
        ({ω | (fun κ : T => σ κ ω) = g}).indicator (fun _ => f g) ω := by
      intro ω
      rw [Finset.sum_eq_single (fun κ : T => σ κ ω)]
      · rw [Set.indicator_of_mem]; rfl
      · intro g _ hg
        rw [Set.indicator_of_notMem]
        exact fun h => hg h.symm
      · intro h
        exact absurd (hV ω) h
    simp only [h1]
    rw [integral_finsetSum]
    · rw [← Finset.sum_coe_sort V]
      refine (Fintype.sum_equiv e _ _ fun l => ?_).symm
      rw [integral_indicator (hmeas' _), setIntegral_const, smul_eq_mul]
    · intro g _
      exact (integrable_const _).indicator (hmeas' g)
  refine ⟨V.card, fun l => μ.real {ω | (fun κ : T => σ κ ω) = (e l : T → Y)}, fun l => e l,
    fun l => measureReal_nonneg, ?_, hmean⟩
  have := hmean fun _ => 1
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
  exact this.symm
end Random
theorem prop_random {Y Q : Type} {w : Y → Y → ℝ} (hw : IsPrice K w) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (σ : Q → Ω → Y) (hfin : ∀ κ, (Set.range (σ κ)).Finite)
    (hmeas : ∀ κ y, MeasurableSet (σ κ ⁻¹' {y})) :
    ∃ w' : Y ⊕ Q → Y ⊕ Q → ℝ, IsPrice K w' ∧ (∀ y y', w' (Sum.inl y) (Sum.inl y') = w y y') ∧
      ∀ o o', w' o o' ≤
        ∫ ω, w (Sum.elim id (fun κ => σ κ ω) o) (Sum.elim id (fun κ => σ κ ω) o') ∂μ := by
  classical
  let A : Y ⊕ Q → Y ⊕ Q → ℝ := fun o o' => match o, o' with
    | Sum.inl y, Sum.inl y' => w y y'
    | _, _ => 0
  let E : Y ⊕ Q → Y ⊕ Q → ℝ := fun o o' =>
    ∫ ω, w (Sum.elim id (fun κ => σ κ ω) o) (Sum.elim id (fun κ => σ κ ω) o') ∂μ
  suffices hS : ∀ S : Finset (Y ⊕ Q), ∃ d : S → S → ℝ, IsPrice K d ∧ ∀ a b : S, A a b ≤ d a b ∧ d a b ≤ E a b by
    obtain ⟨w', hw', h⟩ := prop_random_compact A E hS
    refine ⟨w', hw', fun y y' => le_antisymm ?_ (h (Sum.inl y) (Sum.inl y')).1, fun o o' => (h o o').2⟩
    simpa [E] using (h (Sum.inl y) (Sum.inl y')).2
  intro S
  let T : Finset Q := S.preimage Sum.inr Sum.inr_injective.injOn
  obtain ⟨m, θ, π, hθ, hθ1, hmean⟩ := prop_random_values μ σ hfin hmeas T
  let R : Finset Y := S.preimage Sum.inl Sum.inl_injective.injOn ∪
    Finset.univ.biUnion fun κ : T => Finset.univ.image fun l => π l κ
  have hR : ∀ l κ, π l κ ∈ R := fun l κ => Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨κ, Finset.mem_univ κ, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩)
  obtain ⟨v, hv, hv1, hv2⟩ := prop_random_limit (def_price_pullback hw (Subtype.val : R → Y)) θ hθ hθ1
    fun l κ => (⟨π l κ, hR l κ⟩ : R)
  let g : S → R ⊕ T := fun a => match a with
    | ⟨Sum.inl y, hy⟩ => Sum.inl ⟨y, Finset.mem_union_left _ (Finset.mem_preimage.2 hy)⟩
    | ⟨Sum.inr κ, hκ⟩ => Sum.inr ⟨κ, Finset.mem_preimage.2 hκ⟩
  let place : (T → Y) → S → Y := fun f a => match a with
    | ⟨Sum.inl y, _⟩ => y
    | ⟨Sum.inr κ, hκ⟩ => f ⟨κ, Finset.mem_preimage.2 hκ⟩
  have hg : ∀ l (a : S), ((Sum.elim id (fun κ => (⟨π l κ, hR l κ⟩ : R)) (g a) : R) : Y) = place (π l) a := by
    rintro l ⟨y | κ, ha⟩ <;> rfl
  have hσ : ∀ ω (a : S), Sum.elim id (fun κ => σ κ ω) a.1 = place (fun κ : T => σ κ ω) a := by
    rintro ω ⟨y | κ, ha⟩ <;> rfl
  refine ⟨fun a b => v (g a) (g b), def_price_pullback hv g, fun a b => ⟨?_, ?_⟩⟩
  · obtain ⟨y | κ, ha⟩ := a <;> obtain ⟨y' | κ', hb⟩ := b
    · exact (hv1 ⟨y, _⟩ ⟨y', _⟩).ge
    all_goals exact hv.nonneg _ _
  · refine (hv2 (g a) (g b)).trans (le_of_eq ?_)
    show _ = ∫ ω, w (Sum.elim id (fun κ => σ κ ω) a.1) (Sum.elim id (fun κ => σ κ ω) b.1) ∂μ
    simp only [hg, hσ]
    exact (hmean fun f => w (place f a) (place f b)).symm
theorem prop_random_finite {Y Q : Type} {w : Y → Y → ℝ} (hw : IsPrice K w) {Λ : Type} [Fintype Λ] (θ : Λ → ℝ)
    (hθ : ∀ l, 0 ≤ θ l) (hθ1 : ∑ l, θ l = 1) (σ : Λ → Q → Y) :
    ∃ w' : Y ⊕ Q → Y ⊕ Q → ℝ, IsPrice K w' ∧ (∀ y y', w' (Sum.inl y) (Sum.inl y') = w y y') ∧
      ∀ o o', w' o o' ≤ ∑ l, θ l * w (Sum.elim id (σ l) o) (Sum.elim id (σ l) o') := by
  classical
  let _ : MeasurableSpace Λ := ⊤
  have : MeasurableSingletonClass Λ := ⟨fun _ => trivial⟩
  let p : PMF Λ := PMF.ofFintype (fun l => ENNReal.ofReal (θ l))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => hθ l, hθ1, ENNReal.ofReal_one])
  obtain ⟨w', h1, h2, h3⟩ := prop_random hw p.toMeasure (fun κ l => σ l κ) (fun κ => Set.toFinite _)
    fun κ y => trivial
  refine ⟨w', h1, h2, fun o o' => (h3 o o').trans (le_of_eq ?_)⟩
  rw [PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hθ l), smul_eq_mul]
theorem lem_hubs {A : Type} [Fintype A] [DecidableEq A] (π : A → I) (t : Ten K A) (S : A → Prop) [DecidablePred S]
    {r : ℕ} (α β : Fin r → (∀ a, t.ι a) → K)
    (hα : ∀ j x x', (∀ a, S a → x a = x' a) → α j x = α j x')
    (hβ : ∀ j x x', (∀ a, ¬ S a → x a = x' a) → β j x = β j x')
    (hs : ∀ x, t.val x = ∑ j, α j x * β j x) (o₁ o₂ : I) :
    Restr (Ten.push π t)
      (Ten.prod (fun a => Ten.wire K (Fintype.card (t.ι a)) (π a) (if S a then o₁ else o₂)) * Ten.wire K r o₁ o₂) := by
  classical
  let Λ : Option A → Type := fun o => match o with
    | none => Fin r
    | some a => t.ι a
  let iΛ : ∀ o, Fintype (Λ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (Fin r))
    | some a => t.fin a
  let ξ : A ⊕ Bool → I := Sum.elim π fun b => if b then o₁ else o₂
  let src : Option A → A ⊕ Bool := fun o => o.elim (Sum.inr true) Sum.inl
  let tgt : Option A → A ⊕ Bool := fun o => o.elim (Sum.inr false) fun a => Sum.inr (decide (S a))
  let tab : A ⊕ Bool → (∀ a, t.ι a) → (∀ o, Λ o) → K := fun v x l => match v with
    | Sum.inl a => if x a = l (some a) then 1 else 0
    | Sum.inr true => α (l none) fun a => l (some a)
    | Sum.inr false => β (l none) fun a => l (some a)
  have key := Restr.of_edges π ξ t Λ src tgt tab (by
    rintro (a | b) x x' l l' hx hl
    · have h1 := hx a rfl
      have h2 : l (some a) = l' (some a) := hl (some a) (Or.inl rfl)
      show (if x a = l (some a) then (1 : K) else 0) = if x' a = l' (some a) then 1 else 0
      rw [h1, h2]
    · cases b
      · have h1 : l none = l' none := hl none (Or.inr rfl)
        show β (l none) _ = β (l' none) _
        rw [h1]
        refine hβ _ _ _ fun a ha => hl (some a) (Or.inr ?_)
        show Sum.inr (decide (S a)) = _
        simp [ha]
      · have h1 : l none = l' none := hl none (Or.inl rfl)
        show α (l none) _ = α (l' none) _
        rw [h1]
        refine hα _ _ _ fun a ha => hl (some a) (Or.inr ?_)
        show Sum.inr (decide (S a)) = _
        simp [ha]) (by
    intro x
    have e1 : ∀ l : ∀ o, Λ o, ∏ v, tab v x l =
        (∏ a, if x a = l (some a) then (1 : K) else 0) *
          (α (l none) (fun a => l (some a)) * β (l none) fun a => l (some a)) := by
      intro l
      rw [Fintype.prod_sum_type]
      congr 1
      rw [Fintype.prod_bool]
    simp only [e1]
    rw [hs]
    symm
    refine (Fintype.sum_equiv (Equiv.piOptionEquivProd (β := Λ)) _
      (fun z : Λ none × (∀ a, Λ (some a)) => (∏ a, if x a = z.2 a then (1 : K) else 0) *
          (α z.1 z.2 * β z.1 z.2)) fun l => rfl).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hy
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (if_neg fun hxy => ha hxy.symm), zero_mul]
    · simp)
  refine key.trans ((Equi.prod_reindex _ (Equiv.optionEquivSumPUnit A).symm).1.trans
    ((Equi.prod_sum _).1.trans (Restr.mul (Restr.prod fun a => ?_) ((Equi.prod_unique _).1.trans ?_))))
  · show Restr (Ten.wire K (Fintype.card (t.ι a)) (π a) (if decide (S a) then o₁ else o₂)) _
    simp only [decide_eq_true_eq]
    exact Restr.refl _
  · show Restr (Ten.wire K (Fintype.card (Fin r)) o₁ o₂) _
    rw [Fintype.card_fin]
    exact Restr.refl _
theorem lem_hubs_further {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (t : Ten K (I₁ ⊕ I₂)) {r : ℕ} (α : Fin r → (∀ p, t.ι (Sum.inl p)) → K) (β : Fin r → (∀ p, t.ι (Sum.inr p)) → K)
    (hs : ∀ x, t.val x = ∑ j, α j (fun p => x (Sum.inl p)) * β j fun p => x (Sum.inr p)) :
    Restr (Ten.push (Sum.inl : I₁ ⊕ I₂ → (I₁ ⊕ I₂) ⊕ Bool) t)
      (Ten.prod (fun p : I₁ => Ten.wire K (Fintype.card (t.ι (Sum.inl p))) (Sum.inl (Sum.inl p)) (Sum.inr true)) *
        Ten.wire K r (Sum.inr true) (Sum.inr false) *
        Ten.prod fun p : I₂ => Ten.wire K (Fintype.card (t.ι (Sum.inr p))) (Sum.inl (Sum.inr p)) (Sum.inr false)) := by
  have key := lem_hubs (Sum.inl : I₁ ⊕ I₂ → (I₁ ⊕ I₂) ⊕ Bool) t (fun a => a.isLeft = true)
    (fun j x => α j fun p => x (Sum.inl p)) (fun j x => β j fun p => x (Sum.inr p))
    (fun j x x' h => congrArg (α j) (funext fun p => h (Sum.inl p) rfl))
    (fun j x x' h => congrArg (β j) (funext fun p => h (Sum.inr p) (by simp))) hs (Sum.inr true) (Sum.inr false)
  refine key.trans ((Restr.mul (Equi.prod_sum _).1 (Restr.refl _)).trans ?_)
  exact ((Equi.mul_assoc _ _ _).trans (((Equi.refl _).mul (Equi.mul_comm _ _)).trans (Equi.mul_assoc _ _ _).symm)).1
end Paper
end

-- Nc.Price.Network
section
namespace Nc.Price
open Ov Ov.Ten Finset
variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I] (F : Spec K I)
section Wires
variable {E : Type} [Fintype E] [DecidableEq E]
def wires (K : Type) [Field K] (a b : E → I) (n : E → ℕ) : Ten K I :=
  Ten.prod fun e => wire K (n e) (a e) (b e)
theorem F_wires (a b : E → I) {n : E → ℕ} (hn : ∀ e, 1 ≤ n e) :
    F.F (wires K a b n) = ∏ e, (n e : ℝ) ^ F.e (a e) (b e) := by
  rw [wires, F.prod]
  exact Finset.prod_congr rfl fun e _ => F.wire_eq _ _ (hn e)
end Wires
end Nc.Price
end

-- Nc.Price.Law
section
namespace Nc.Price
open Ov Ov.Ten Ov.Duality Finset
def WireId (R : Type) [CommRing R] {V E N ι : Type} [Fintype V] [Fintype E] [Fintype N]
    [DecidableEq N] [Fintype ι] (a b : E → V) (c d : N → V) (n : E → ℕ) (len : ι → N → ℕ)
    (tab : ∀ (i : ι) (p : V), (∀ e : {e // a e = p ∨ b e = p}, Fin (n e) → Bool) →
      (∀ ν : {ν // c ν = p ∨ d ν = p}, Fin (len i ν) → Bool) → R) : Prop :=
  ∀ X : ∀ p, ∀ e : {e // a e = p ∨ b e = p}, Fin (n e) → Bool,
    (if ∀ e, X (a e) ⟨e, Or.inl rfl⟩ = X (b e) ⟨e, Or.inr rfl⟩ then (1 : R) else 0) =
      ∑ i, ∑ g : ∀ ν, Fin (len i ν) → Bool, ∏ p, tab i p (X p) (fun ν => g ν)
section Bits
variable {K : Type} [Field K] {V : Type} [Fintype V] [DecidableEq V]
def enc (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv
variable {E N : Type} [Fintype E] [DecidableEq E] [Fintype N] [DecidableEq N]
omit [Fintype V] [DecidableEq V] in
theorem at_of_end {a b p : V} {j : Fin 2} (h : (![a, b] : Fin 2 → V) j = p) : a = p ∨ b = p := by
  fin_cases j
  · exact Or.inl h
  · exact Or.inr h
theorem exists_wireId {ι : Type} [Fintype ι] {a b : E → V} {c d : N → V} {n : E → ℕ}
    {len : ι → N → ℕ}
    (h : SumRestr (wires K a b fun e => 2 ^ n e) fun i => wires K c d fun ν => 2 ^ len i ν) :
    ∃ tab, WireId K a b c d n len tab := by
  classical
  obtain ⟨L, hL⟩ := h
  refine ⟨fun i p x g => L i p (fun e j => enc _ (x ⟨e, at_of_end j.2⟩))
    (fun ν j => enc _ (g ⟨ν, at_of_end j.2⟩)), fun X => ?_⟩
  let x : ∀ p, (wires K a b fun e => 2 ^ n e).ι p := fun p e j => enc _ (X p ⟨e, at_of_end j.2⟩)
  have h1 : (wires K a b fun e => 2 ^ n e).val x =
      if ∀ e, X (a e) ⟨e, Or.inl rfl⟩ = X (b e) ⟨e, Or.inr rfl⟩ then (1 : K) else 0 := by
    have key : ∀ e, (wire K (2 ^ n e) (a e) (b e)).val (fun p => x p e) =
        if X (a e) ⟨e, Or.inl rfl⟩ = X (b e) ⟨e, Or.inr rfl⟩ then 1 else 0 := by
      intro e
      exact (unit_two_val fun j => enc (n e) (X (![a e, b e] j) ⟨e, at_of_end rfl⟩)).trans
        (if_congr (enc (n e)).injective.eq_iff rfl rfl)
    show ∏ e, (wire K (2 ^ n e) (a e) (b e)).val (fun p => x p e) = _
    rw [Finset.prod_congr rfl fun e _ => key e, Finset.prod_ite_zero]
    simp
  rw [← h1, hL]
  refine Finset.sum_congr rfl fun i _ => ?_
  let Φ : (∀ p, (wires K c d fun ν => 2 ^ len i ν).ι p) ≃ (∀ ν, Fin 2 → Fin (2 ^ len i ν)) :=
    ⟨fun y ν j => y (![c ν, d ν] j) ν ⟨j, rfl⟩, fun z p ν j => z ν j.1,
      fun y => by
        funext p ν j
        obtain ⟨j, rfl⟩ := j
        rfl,
      fun z => rfl⟩
  have h2 : app (L i) x = ∑ z : ∀ ν, Fin 2 → Fin (2 ^ len i ν),
      (∏ p, L i p (x p) (Φ.symm z p)) * ∏ ν, (unit K (Fin 2) (2 ^ len i ν)).val (z ν) := by
    refine Fintype.sum_equiv Φ _ _ fun y => ?_
    rw [Φ.symm_apply_apply]
    rfl
  rw [h2, sum_unit_two (fun ν => 2 ^ len i ν) fun z => ∏ p, L i p (x p) (Φ.symm z p)]
  symm
  exact Fintype.sum_equiv (Equiv.piCongrRight fun ν => enc (len i ν)) _ _ fun g => rfl
noncomputable def wcls (K : Type) [Field K] (p q : V) : ℕ →* Cls K V where
  toFun n := cls (wire K n p q)
  map_one' := cls_eq.2 (Equi.wire_one p q)
  map_mul' m n := by
    rw [← cls_mul]
    exact cls_eq.2 (Equi.wire_mul m n p q)
theorem cls_wires (a b : E → V) (n : E → ℕ) :
    cls (wires K a b n) = ∏ e, wcls K (a e) (b e) (n e) := cls_prod _
theorem Equi.wires_kpow (a b : E → V) (n : E → ℕ) (q : ℕ) :
    Equi (Ten.kpow (wires K a b fun e => 2 ^ n e) q) (wires K a b fun e => 2 ^ (q * n e)) := by
  refine cls_eq.1 ?_
  rw [cls_kpow, cls_wires, cls_wires, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← map_pow, ← pow_mul, mul_comm]
theorem Equi.wires_prod {B : Type} [Fintype B] [DecidableEq B] (c d : N → V) (ℬ : B → N → ℕ)
    (v : B → ℕ) :
    Equi (Ten.prod fun β => Ten.kpow (wires K c d fun ν => 2 ^ ℬ β ν) (v β))
      (wires K c d fun ν => 2 ^ ∑ β, v β * ℬ β ν) := by
  refine cls_eq.1 ?_
  rw [cls_prod, cls_wires]
  simp only [cls_kpow, cls_wires, ← Finset.prod_pow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum, map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← map_pow, ← pow_mul, mul_comm]
theorem F_wires_two (F : Spec K V) (a b : E → V) (n : E → ℕ) :
    F.F (wires K a b fun e => 2 ^ n e) = 2 ^ ∑ e, (n e : ℝ) * F.e (a e) (b e) := by
  rw [F_wires F a b fun e => Nat.one_le_two_pow, Real.rpow_sum_of_pos (by norm_num)]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Real.rpow_mul (by norm_num)]
  norm_num
end Bits
end Nc.Price
end

-- Nc.Price.LawF
section
namespace Nc.Price
open Ov Finset
def BitId (R : Type) [CommRing R] {V S N ι : Type} [Fintype V] [Fintype S] [Fintype N]
    [DecidableEq N] [Fintype ι] (a b : S → V) (c d : N → V) (len : ι → N → ℕ)
    (tab : ∀ (p : V) (i : ι), ({e // a e = p ∨ b e = p} → Bool) →
      ((ν : {ν // c ν = p ∨ d ν = p}) → Fin (len i ν) → Bool) → R) : Prop :=
  ∀ X : V → S → Bool, (if ∀ e, X (a e) e = X (b e) e then (1 : R) else 0) =
    ∑ i, ∑ g : ∀ ν, Fin (len i ν) → Bool, ∏ p, tab p i (fun e => X p e) (fun ν => g ν)
theorem WireId.bitId {R : Type} [CommRing R] {V E N ι : Type} [Fintype V] [Fintype E] [Fintype N]
    [DecidableEq N] [Fintype ι] {a b : E → V} {c d : N → V} {n : E → ℕ} {len : ι → N → ℕ}
    {tab : ∀ (i : ι) (p : V), (∀ e : {e // a e = p ∨ b e = p}, Fin (n e) → Bool) →
      (∀ ν : {ν // c ν = p ∨ d ν = p}, Fin (len i ν) → Bool) → R}
    (h : WireId R a b c d n len tab) :
    BitId R (fun s : Σ e, Fin (n e) => a s.1) (fun s : Σ e, Fin (n e) => b s.1) c d len
      (fun p i x g => tab i p (fun e k => x ⟨⟨e.1, k⟩, e.2⟩) g) := by
  intro X
  have h1 := h fun p e k => X p ⟨e.1, k⟩
  rw [← h1]
  congr 1
  refine propext ⟨fun h e => ?_, fun h s => ?_⟩
  · funext k
    exact h ⟨e, k⟩
  · exact congr_fun (h s.1) s.2
end Nc.Price
end

-- Nc.Price.Norm
section
namespace Nc.Price
open Finset
section Norm
variable {E : Type} [Fintype E]
noncomputable def nrm (α : E → ℝ) (n : E → ℝ) : ℝ := √(∑ e, n e ^ 2 / α e)
theorem nrm_eq_norm (α : E → ℝ) (hα : ∀ e, 0 < α e) (n : E → ℝ) :
    nrm α n = ‖(WithLp.toLp 2 fun e => n e / √(α e) : EuclideanSpace ℝ E)‖ := by
  rw [EuclideanSpace.norm_eq, nrm]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (hα e).le]
theorem nrm_nonneg (α : E → ℝ) (n : E → ℝ) : 0 ≤ nrm α n := Real.sqrt_nonneg _
theorem nrm_add_le (α : E → ℝ) (hα : ∀ e, 0 < α e) (n n' : E → ℝ) :
    nrm α (fun e => n e + n' e) ≤ nrm α n + nrm α n' := by
  rw [nrm_eq_norm α hα, nrm_eq_norm α hα, nrm_eq_norm α hα]
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  congr 1
  ext e
  simp [add_div]
theorem nrm_smul (α : E → ℝ) {c : ℝ} (hc : 0 ≤ c) (n : E → ℝ) :
    nrm α (fun e => c * n e) = c * nrm α n := by
  rw [nrm, nrm]
  have : ∑ e, (c * n e) ^ 2 / α e = c ^ 2 * ∑ e, n e ^ 2 / α e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [mul_pow, mul_div_assoc]
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
theorem nrm_mono (α : E → ℝ) (hα : ∀ e, 0 < α e) {n n' : E → ℝ} (h0 : ∀ e, 0 ≤ n e)
    (h : ∀ e, n e ≤ n' e) : nrm α n ≤ nrm α n' :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun e _ =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (h0 e) (h e) 2) (hα e).le)
theorem nrm_zero (α : E → ℝ) : nrm α (fun _ => 0) = 0 := by simp [nrm]
theorem nrm_sum_le {B : Type*} (s : Finset B) (α : E → ℝ) (hα : ∀ e, 0 < α e) (n : B → E → ℝ) :
    nrm α (fun e => ∑ β ∈ s, n β e) ≤ ∑ β ∈ s, nrm α (n β) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm_zero]
  | insert β s hβ ih =>
    simp only [Finset.sum_insert hβ]
    exact (nrm_add_le α hα _ _).trans (add_le_add le_rfl ih)
theorem le_nrm (α : E → ℝ) (hα : ∀ e, 0 < α e) (n : E → ℝ) (e : E) : n e ≤ nrm α n * √(α e) := by
  have h1 : n e ^ 2 / α e ≤ ∑ e, n e ^ 2 / α e :=
    Finset.single_le_sum (f := fun e => n e ^ 2 / α e)
      (fun e _ => div_nonneg (sq_nonneg _) (hα e).le) (Finset.mem_univ e)
  rw [div_le_iff₀ (hα e)] at h1
  rw [nrm, ← Real.sqrt_mul' _ (hα e).le]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
theorem sum_mul_le_nrm (α : E → ℝ) (hα : ∀ e, 0 < α e) (n w : E → ℝ) :
    ∑ e, n e * w e ≤ nrm α n * √(∑ e, α e * w e ^ 2) := by
  rw [nrm, ← Real.sqrt_mul (Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hα e).le)]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun e => n e / √(α e))
    (fun e => √(α e) * w e)
  have e1 : ∀ e, n e / √(α e) * (√(α e) * w e) = n e * w e := fun e => by
    have := (Real.sqrt_pos.2 (hα e)).ne'
    field_simp
  have e2 : ∀ e, (n e / √(α e)) ^ 2 = n e ^ 2 / α e := fun e => by
    rw [div_pow, Real.sq_sqrt (hα e).le]
  have e3 : ∀ e, (√(α e) * w e) ^ 2 = α e * w e ^ 2 := fun e => by
    rw [mul_pow, Real.sq_sqrt (hα e).le]
  simpa only [e1, e2, e3] using h
end Norm
def Loads {N : Type} [Fintype N] (β : N → ℝ) (r : ℝ) : Type :=
  {x : N → ℕ // nrm β (fun ν => (x ν : ℝ)) ≤ r}
theorem finite_loads {N : Type} [Fintype N] (β : N → ℝ) (hβ : ∀ ν, 0 < β ν) (r : ℝ) :
    Finite (Loads β r) := by
  have : ({x : N → ℕ | nrm β (fun ν => (x ν : ℝ)) ≤ r} : Set (N → ℕ)).Finite := by
    refine (Set.Finite.pi' fun ν : N => Set.finite_Iic ⌊r * √(β ν)⌋₊).subset ?_
    intro x hx ν
    refine Nat.le_floor ((le_nrm β hβ (fun ν => (x ν : ℝ)) ν).trans ?_)
    exact mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg _)
  exact this.to_subtype
theorem exists_load {E N : Type} [Fintype E] [Fintype N] (α : E → ℝ) (hα : ∀ e, 0 < α e)
    (β : N → ℝ) (hβ : ∀ ν, 0 < β ν) (w : E → ℝ) (w' : N → ℝ) (hw' : ∀ ν, 0 ≤ w' ν)
    (h : ∑ e, α e * w e ^ 2 ≤ ∑ ν, β ν * w' ν ^ 2) (n : E → ℕ) {R η : ℝ} (hR : 0 ≤ R)
    (hη : 0 ≤ η) (hn : nrm α (fun e => (n e : ℝ)) ≤ R) (S : ℕ) (hS : nrm β (fun _ => 1) ≤ S * η * R) :
    ∃ x : N → ℕ, nrm β (fun ν => (x ν : ℝ)) ≤ (1 + η) * S * R ∧
      ∑ e, ((S * n e : ℕ) : ℝ) * w e ≤ ∑ ν, (x ν : ℝ) * w' ν := by
  set W := √(∑ ν, β ν * w' ν ^ 2) with hW
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hQ0 : 0 ≤ ∑ ν, β ν * w' ν ^ 2 :=
    Finset.sum_nonneg fun ν _ => mul_nonneg (hβ ν).le (sq_nonneg _)
  have hWsq : W ^ 2 = ∑ ν, β ν * w' ν ^ 2 := Real.sq_sqrt hQ0
  have h1 : ∑ e, ((S * n e : ℕ) : ℝ) * w e ≤ S * R * W := by
    have e1 : ∑ e, ((S * n e : ℕ) : ℝ) * w e = S * ∑ e, (n e : ℝ) * w e := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by push_cast; ring
    rw [e1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hS0
    refine (sum_mul_le_nrm α hα _ _).trans ?_
    exact mul_le_mul hn (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) hR
  rcases hW0.eq_or_lt with h0 | h0
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · simp only [Nat.cast_zero, nrm_zero]
      positivity
    · rw [← h0, mul_zero] at h1
      simpa using h1
  · refine ⟨fun ν => ⌈S * R / W * (β ν * w' ν)⌉₊, ?_, ?_⟩
    · have h2 : nrm β (fun ν => ((⌈S * R / W * (β ν * w' ν)⌉₊ : ℕ) : ℝ)) ≤
          nrm β (fun ν => S * R / W * (β ν * w' ν) + 1) := by
        refine nrm_mono β hβ (fun ν => Nat.cast_nonneg _) fun ν => ?_
        exact (Nat.ceil_lt_add_one (mul_nonneg (by positivity)
          (mul_nonneg (hβ ν).le (hw' ν)))).le
      have h3 : nrm β (fun ν => β ν * w' ν) = W := by
        rw [nrm, hW]
        congr 1
        refine Finset.sum_congr rfl fun ν _ => ?_
        have := (hβ ν).ne'
        field_simp
      refine h2.trans ((nrm_add_le β hβ _ _).trans ?_)
      rw [nrm_smul β (by positivity), h3, div_mul_cancel₀ _ h0.ne']
      linarith
    · refine h1.trans ?_
      have h4 : S * R * W = ∑ ν, S * R / W * (β ν * w' ν) * w' ν := by
        have : ∀ ν, S * R / W * (β ν * w' ν) * w' ν = S * R / W * (β ν * w' ν ^ 2) :=
          fun ν => by ring
        rw [Finset.sum_congr rfl fun ν _ => this ν, ← Finset.mul_sum, ← hWsq]
        field_simp
      rw [h4]
      exact Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_right (Nat.le_ceil _) (hw' ν)
end Nc.Price
end

-- Nc.Tow.FromPrice
section
namespace Nc.Tow
open Finset Nc.G Nc.Price
noncomputable def vN2 {Fl : Type} [Fintype Fl] [DecidableEq Fl] (b : ℕ) (n : Sym2 Fl → ℕ) : ℝ :=
  ((b : ℝ) * (b - 1) / 2) * ∑ q : Sym2 Fl, if q.IsDiag then 0 else (n q : ℝ) ^ 2
structure VLaws (F : Type) [CommRing F] {Fl Nr : Type} [Fintype Fl] [DecidableEq Fl] [Fintype Nr]
    [DecidableEq Nr] (cN dN : Nr → Fl) (r b : ℕ) where
  Di : Type
  [fD : Fintype Di]
  [dD : DecidableEq Di]
  L : Di → Law F
  ro : ∀ d, (L d).Ro ≃ Fl
  cn : ∀ d, (L d).Cn ≃ Nr
  ends : ∀ d ν, s(ro d ((L d).c ν), ro d ((L d).d ν)) = s(cN (cn d ν), dN (cn d ν))
  lam_pos : ∀ d, 1 ≤ (L d).lam
  nonempty : ∀ d, Nonempty (L d).I
  a₁ : ℕ
  a₁_pos : 0 < a₁
  C₁ : ℝ
  C₁_nonneg : 0 ≤ C₁
  G₁ : ℕ
  G₁_le : (G₁ : ℝ) ≤ 2 * C₁ * (a₁ : ℝ) ^ 2
  L1 : ∀ (n : Sym2 Fl → ℕ) (t : ℕ), √(vN2 b n) ≤ (a₁ : ℝ) * t → ∃ d, ∀ q : Sym2 Fl, ¬ q.IsDiag →
    n q ≤ (univ.filter fun e : (L d).Sl => s(ro d ((L d).a e), ro d ((L d).b e)) = q).card * t
  L2 : ∀ d i, r * b * ∑ ν, ((L d).lam + (L d).len i ν) ^ 2 ≤ G₁
instance VLaws.inst_fD {A : Type} [CommRing A] {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] {c d : V → U} {r b : ℕ} (t : VLaws A c d r b) : Fintype t.Di := t.fD
instance VLaws.inst_dD {A : Type} [CommRing A] {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] {c d : V → U} {r b : ℕ} (t : VLaws A c d r b) : DecidableEq t.Di := t.dD
def VLaws.toFlag {F : Type} [CommRing F] {Fl Nr : Type} [Fintype Fl] [DecidableEq Fl] [Fintype Nr]
    [DecidableEq Nr] {cN dN : Nr → Fl} {r b : ℕ} (VL : VLaws F cN dN r b) {h D J : ℕ}
    (T : Tower h b D J r) (φ : T.Fl ≃ Fl) (ψ : T.Nr ≃ Nr)
    (hφ : ∀ ν, s(φ (T.cN ν), φ (T.dN ν)) = s(cN (ψ ν), dN (ψ ν))) : FlagLaws F T where
  Di := VL.Di
  L := VL.L
  ro d := (VL.ro d).trans φ.symm
  cn d := (VL.cn d).trans ψ.symm
  ends d ν := by
    have h1 := hφ (ψ.symm (VL.cn d ν))
    rw [ψ.apply_symm_apply, ← VL.ends d ν] at h1
    have h2 := congrArg (Sym2.map φ.symm) h1
    simpa [Sym2.map_mk] using h2.symm
  lam_pos := VL.lam_pos
  nonempty := VL.nonempty
  a₁ := VL.a₁
  a₁_pos := VL.a₁_pos
  C₁ := VL.C₁
  C₁_nonneg := VL.C₁_nonneg
  G₁ := VL.G₁
  G₁_le := VL.G₁_le
  L1 n t ht := by
    have hN : vN2 b (fun q : Sym2 Fl => n (Sym2.map φ.symm q)) = T.NN2 n := by
      rw [vN2, Tower.NN2]
      congr 1
      let e : Sym2 Fl ≃ Sym2 T.Fl := ⟨Sym2.map φ.symm, Sym2.map φ,
        fun q => by rw [Sym2.map_map]; simp, fun q => by rw [Sym2.map_map]; simp⟩
      refine Fintype.sum_equiv e _ _ fun q => ?_
      have hd : (Sym2.map φ.symm q).IsDiag ↔ q.IsDiag :=
        Sym2.isDiag_map φ.symm.injective
      show (if q.IsDiag then 0 else _) = if (Sym2.map φ.symm q).IsDiag then 0 else _
      simp only [hd]
      rfl
    obtain ⟨d, hd⟩ := VL.L1 (fun q => n (Sym2.map φ.symm q)) t (by rw [hN]; exact ht)
    refine ⟨d, fun q hq => ?_⟩
    have h1 := hd (Sym2.map φ q) (fun h => hq ((Sym2.isDiag_map φ.injective).1 h))
    have h2 : Sym2.map φ.symm (Sym2.map φ q) = q := by
      rw [Sym2.map_map]
      simp
    rw [h2] at h1
    refine h1.trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun e he => ?_))
    rw [Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h3 := congrArg (Sym2.map φ.symm) he.2
    rw [h2] at h3
    simpa [Sym2.map_mk] using h3
  L2 := VL.L2
theorem out_mk {Fl : Type} (q : Sym2 Fl) : s(q.out.1, q.out.2) = q := Quot.out_eq q
theorem sum_off {Fl : Type} [Fintype Fl] [DecidableEq Fl] (f : Sym2 Fl → ℝ) :
    ∑ p, ∑ q, (if p = q then 0 else f s(p, q)) = 2 * ∑ q : Sym2 Fl, if q.IsDiag then 0 else f q := by
  rw [← Fintype.sum_prod_type' (f := fun p q => if p = q then (0 : ℝ) else f s(p, q)),
    ← Finset.sum_fiberwise (s := Finset.univ) (g := fun x : Fl × Fl => s(x.1, x.2)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q with
  | h a b =>
    by_cases hab : a = b
    · subst hab
      rw [if_pos (Sym2.mk_isDiag_iff.2 rfl), mul_zero]
      refine Finset.sum_eq_zero fun x hx => ?_
      have := (Finset.mem_filter.1 hx).2
      rw [Sym2.eq_iff] at this
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [if_pos (h1.trans h2.symm)]
    · rw [if_neg (fun h => hab (Sym2.mk_isDiag_iff.1 h))]
      have hf : (Finset.univ.filter fun x : Fl × Fl => s(x.1, x.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp
      rw [hf, Finset.sum_pair (fun h => hab (Prod.ext_iff.1 h).1), if_neg hab, if_neg (Ne.symm hab),
        Sym2.eq_swap (a := b)]
      ring
end Nc.Tow
end

-- Nc.Tow.FromPriceK
section
namespace Nc.Tow
open Finset Nc.G Nc.Price
section Descent
variable {K : Type} [CommRing K]
noncomputable def restrictLaw (L : Law K) (A : Subring K)
    (hA : ∀ p i x g, L.tab p i x g ∈ A) : Law A where
  Ro := L.Ro
  Sl := L.Sl
  Cn := L.Cn
  I := L.I
  a := L.a
  b := L.b
  ab := L.ab
  c := L.c
  d := L.d
  cd := L.cd
  lam := L.lam
  lab := L.lab
  lab_inj := L.lab_inj
  len := L.len
  tab p i x g := ⟨L.tab p i x g, hA p i x g⟩
  law X := by
    apply Subtype.ext
    have h := L.law X
    have e : ((if ∀ e, X (L.a e) e = X (L.b e) e then (1 : A) else 0 : A) : K) =
        if ∀ e, X (L.a e) e = X (L.b e) e then 1 else 0 := by
      split_ifs <;> rfl
    rw [e, h]
    push_cast
    rfl
  conn := L.conn
def entries (L : Law K) : Set K := {y | ∃ p i x g, L.tab p i x g = y}
theorem entries_finite (L : Law K) : (entries L).Finite := by
  classical
  have : entries L = Set.range fun s : (Σ (p : L.Ro) (i : L.I), ({e // L.a e = p ∨ L.b e = p} → Bool) ×
      ((ν : {ν // L.c ν = p ∨ L.d ν = p}) → Fin (L.len i ν) → Bool)) =>
      L.tab s.1 s.2.1 s.2.2.1 s.2.2.2 := by
    ext y
    constructor
    · rintro ⟨p, i, x, g, rfl⟩
      exact ⟨⟨p, i, x, g⟩, rfl⟩
    · rintro ⟨⟨p, i, x, g⟩, rfl⟩
      exact ⟨p, i, x, g, rfl⟩
  rw [this]
  exact Set.finite_range _
end Descent
end Nc.Tow
end

-- Paper.Lengths
section
namespace Paper
open Finset Nc.Flag Nc.Price
open Nc.Tower (U x lo hi)
theorem lem_words {n : ℕ} (l : Len (U n)) (k : ℕ) (u φ : Fin n → F2) (hu : ∀ i, u i ≠ 0 → i.1 < k)
    (hφk : ∀ j, φ j ≠ 0 → k ≤ j.1) (A : U n) (hA : mat A = 1 + Matrix.vecMulVec u φ) :
    l.val A ≤ 18 * ∑ j : Fin (n - 1), l.val (x n j) := by
  show l.val A ≤ 18 * l.S
  have hs : ∀ i j, u i ≠ 0 → φ j ≠ 0 → i < j := fun i j hi hj =>
    Fin.lt_def.2 (by have := hu i hi; have := hφk j hj; omega)
  have hS := l.S_nonneg
  have f2 : ∀ a : F2, a ≠ 0 → a = 1 := by decide
  by_cases h0 : (∃ i, u i ≠ 0) ∧ ∃ j, φ j ≠ 0
  · obtain ⟨⟨i0, hi0⟩, j0, hj0⟩ := h0
    obtain ⟨a, ha, hmax⟩ := exists_max_image (univ.filter fun i => u i ≠ 0) id
      ⟨i0, by simpa using hi0⟩
    have ha0 : u a ≠ 0 := by simpa using ha
    have ha1 : ∀ i, a < i → u i = 0 := by
      intro i hi
      by_contra h
      exact absurd (hmax i (by simpa using h)) (not_le.2 hi)
    have haj := hs a j0 ha0 hj0
    rw [Fin.lt_def] at haj
    have hj0n := j0.2
    set j : Fin (n - 1) := ⟨a.1, by omega⟩ with hj
    have hlo : lo j = a := rfl
    have hφ : ∀ i, i < hi j → φ i = 0 := by
      intro i hi
      by_contra h
      have h1 := hs a i ha0 h
      rw [Fin.lt_def] at h1 hi
      simp only [Nc.Tower.hi, hj] at hi
      omega
    by_cases hb : φ (hi j) = 0
    · have huhi : ∀ i, u i ≠ 0 → i < hi j := by
        intro i hi
        have h1 : i ≤ a := not_lt.1 fun h => hi (ha1 i h)
        exact lt_of_le_of_lt h1 (hlo ▸ Nc.Tower.lo_lt_hi j)
      have key : ∀ ψ : Fin n → F2, (∀ i, i < hi j → ψ i = 0) → ψ (hi j) = 1 →
          ∃ B : U n, mat B = 1 + Matrix.vecMulVec u ψ ∧ l.val B ≤ 9 * l.S := by
        intro ψ h1 h2
        have hz : ∀ i k, k ≤ i → u i * ψ k = 0 := by
          intro i k hki
          by_cases hi : u i = 0
          · rw [hi, zero_mul]
          · rw [h1 k (lt_of_le_of_lt hki (huhi i hi)), mul_zero]
        let B : U n := mk (1 + Matrix.vecMulVec u ψ)
          (fun i k hki => by
            rw [Matrix.add_apply, Matrix.one_apply_ne hki.ne', Matrix.vecMulVec_apply, hz i k hki.le,
              add_zero])
          (fun i => by
            rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply, hz i i le_rfl,
              add_zero])
        exact ⟨B, rfl, lead_le l j u ψ (f2 _ ha0) ha1 h2 h1 B rfl⟩
      obtain ⟨B, hB, hlB⟩ := key (Pi.single (hi j) 1) (fun i hi => Pi.single_eq_of_ne hi.ne _)
        (Pi.single_eq_same _ _)
      obtain ⟨C, hC, hlC⟩ := key (φ + Pi.single (hi j) 1)
        (fun i hi => by rw [Pi.add_apply, hφ i hi, Pi.single_eq_of_ne hi.ne, add_zero])
        (by rw [Pi.add_apply, hb, Pi.single_eq_same, zero_add])
      have hABC : A = B * C := by
        apply mat_inj
        rw [mat_mul, hA, hB, hC, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
          Matrix.vecMulVec_add]
        have : Matrix.vecMulVec u (Pi.single (hi j) (1 : F2)) *
            (Matrix.vecMulVec u φ + Matrix.vecMulVec u (Pi.single (hi j) 1)) = 0 := by
          rw [← Matrix.vecMulVec_add]
          ext i m
          rw [Matrix.mul_apply]
          refine sum_eq_zero fun c _ => ?_
          simp only [Matrix.vecMulVec_apply]
          by_cases hc : c = hi j
          · have : u c = 0 := by
              by_contra h
              exact absurd (huhi c h) (by rw [hc]; exact lt_irrefl _)
            rw [this]; simp
          · rw [Pi.single_eq_of_ne hc]; simp
        rw [this, add_zero]
        ext i m
        simp only [Matrix.add_apply, Matrix.vecMulVec_apply]
        have := f2_add_self (u i * (Pi.single (hi j) 1 : Fin n → F2) m)
        linear_combination (-1 : F2) * this
      rw [hABC]
      have := l.mul' B C
      linarith
    · have := lead_le l j u φ (f2 _ ha0) ha1 (f2 _ hb) hφ A hA
      linarith
  · have : mat A = 1 := by
      rw [hA]
      ext i k
      rw [Matrix.add_apply, Matrix.vecMulVec_apply]
      by_cases h1 : u i = 0
      · rw [h1, zero_mul, add_zero]
      · have : φ k = 0 := by
          by_contra h
          exact h0 ⟨⟨i, h1⟩, k, h⟩
        rw [this, mul_zero, add_zero]
    have hA1 : A = 1 := mat_inj (this.trans mat_one.symm)
    rw [hA1, l.one']
    linarith
end Paper
end

-- Nc.Vp.Gen
section
open Finset Matrix
namespace Nc.Flag
open Nc.Tower (U SL2 lo hi x)
variable {h : ℕ}
open Classical in
noncomputable def subLen {G : Type*} [Group G] (H : Subgroup G) : Len G where
  val g := if g ∈ H then 0 else 1
  one' := if_pos H.one_mem
  inv' g := by
    by_cases hg : g ∈ H
    · rw [if_pos hg, if_pos (H.inv_mem hg)]
    · rw [if_neg hg, if_neg fun h => hg (by simpa using H.inv_mem h)]
  mul' a b := by
    by_cases ha : a ∈ H
    · by_cases hb : b ∈ H
      · rw [if_pos ha, if_pos hb, if_pos (H.mul_mem ha hb)]
        norm_num
      · rw [if_pos ha, if_neg hb]
        split_ifs <;> norm_num
    · rw [if_neg ha]
      split_ifs <;> norm_num
def colCut (A : U h) (c : ℕ) : U h :=
  mk (Matrix.of fun i j => if j.1 < c then mat A i j else (1 : Matrix (Fin h) (Fin h) F2) i j)
    (fun i j hij => by
      simp only [Matrix.of_apply]
      split_ifs
      · exact mat_lt A hij
      · exact Matrix.one_apply_ne hij.ne')
    (fun i => by
      simp only [Matrix.of_apply]
      split_ifs
      · exact mat_diag A i
      · exact Matrix.one_apply_eq i)
theorem colCut_apply (A : U h) (c : ℕ) (i j : Fin h) :
    mat (colCut A c) i j = if j.1 < c then mat A i j else (1 : Matrix (Fin h) (Fin h) F2) i j := rfl
def colEl (A : U h) (c : Fin h) : U h :=
  mk (1 + Matrix.vecMulVec (fun i => if i < c then mat A i c else 0) (Pi.single c 1))
    (fun i j hij => by
      rw [Matrix.add_apply, Matrix.one_apply_ne hij.ne', Matrix.vecMulVec_apply, zero_add]
      by_cases hj : j = c
      · subst hj
        rw [if_neg (not_lt.2 hij.le), zero_mul]
      · rw [Pi.single_eq_of_ne hj, mul_zero])
    (fun i => by
      rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply]
      by_cases hj : i = c
      · subst hj
        rw [if_neg (lt_irrefl _), zero_mul, add_zero]
      · rw [Pi.single_eq_of_ne hj, mul_zero, add_zero])
theorem mat_colEl (A : U h) (c : Fin h) : mat (colEl A c) =
    1 + Matrix.vecMulVec (fun i => if i < c then mat A i c else 0) (Pi.single c 1) := rfl
theorem colCut_succ (A : U h) (c : Fin h) : colCut A (c.1 + 1) = colEl A c * colCut A c.1 := by
  apply mat_inj
  rw [mat_mul, mat_colEl, Matrix.add_mul, Matrix.one_mul]
  ext i j
  rw [Matrix.add_apply, colCut_apply, colCut_apply, Matrix.mul_apply]
  simp only [Matrix.vecMulVec_apply]
  rw [sum_eq_single c]
  · rw [Pi.single_eq_same, mul_one, colCut_apply]
    by_cases hj : j = c
    · subst hj
      rw [if_pos (by omega), if_neg (lt_irrefl _), if_neg (lt_irrefl _), Matrix.one_apply_eq, mul_one]
      rcases lt_trichotomy i j with hij | hij | hij
      · rw [if_pos hij, Matrix.one_apply_ne hij.ne, zero_add]
      · subst hij
        rw [if_neg (lt_irrefl _), Matrix.one_apply_eq, mat_diag, add_zero]
      · rw [if_neg (not_lt.2 hij.le), Matrix.one_apply_ne hij.ne', mat_lt A hij, add_zero]
    · have h1 : (if j.1 < c.1 then mat A c j else (1 : Matrix (Fin h) (Fin h) F2) c j) = 0 := by
        split_ifs with h2
        · exact mat_lt A (Fin.lt_def.2 h2)
        · exact Matrix.one_apply_ne (Ne.symm hj)
      rw [h1, mul_zero, add_zero]
      have h2 : j.1 ≠ c.1 := fun e => hj (Fin.ext e)
      by_cases h3 : j.1 < c.1
      · rw [if_pos (by omega), if_pos h3]
      · rw [if_neg (by omega), if_neg h3]
  · intro d _ hd
    rw [Pi.single_eq_of_ne hd, mul_zero, zero_mul]
  · exact fun hn => absurd (mem_univ _) hn
theorem mem_of_x (H : Subgroup (U h)) (hx : ∀ j, x h j ∈ H) (A : U h) : A ∈ H := by
  classical
  have hS : (subLen H).S = 0 := sum_eq_zero fun j _ => if_pos (hx j)
  have hel : ∀ c : Fin h, colEl A c ∈ H := by
    intro c
    have h1 := Paper.lem_words (subLen H) c.1 (fun i => if i < c then mat A i c else 0) (Pi.single c 1)
      (fun i hi => by
        by_contra hlt
        exact hi (if_neg fun h => hlt h))
      (fun j hj => by
        by_contra hne
        exact hj (Pi.single_eq_of_ne (fun e => hne (by rw [e])) _)) (colEl A c) (mat_colEl A c)
    rw [show ∑ j, (subLen H).val (x h j) = 0 from hS, mul_zero] at h1
    by_contra hn
    have h2 : (subLen H).val (colEl A c) = 1 := if_neg hn
    rw [h2] at h1
    norm_num at h1
  have hcut : ∀ c : ℕ, c ≤ h → colCut A c ∈ H := by
    intro c
    induction c with
    | zero =>
      intro _
      have : colCut A 0 = 1 := by
        apply mat_inj
        ext i j
        rw [colCut_apply, if_neg (Nat.not_lt_zero _), mat_one]
      rw [this]
      exact H.one_mem
    | succ c ih =>
      intro hc
      have h1 := colCut_succ A ⟨c, hc⟩
      simp only at h1
      rw [h1]
      exact H.mul_mem (hel _) (ih (by omega))
  have : colCut A h = A := by
    apply mat_inj
    ext i j
    rw [colCut_apply, if_pos j.2]
  rw [← this]
  exact hcut h le_rfl
theorem const_of_x {β : Type*} (f : U h → β) (hf : ∀ j u, f (x h j * u) = f u) (p q : U h) :
    f p = f q := by
  let H : Subgroup (U h) :=
    { carrier := {g | ∀ u, f (g * u) = f u}
      one_mem' := fun u => by rw [one_mul]
      mul_mem' := fun {a b} ha hb u => by rw [mul_assoc, ha, hb]
      inv_mem' := fun {a} ha u => by rw [← ha, mul_inv_cancel_left] }
  have h1 := mem_of_x H hf (p * q⁻¹) q
  rw [inv_mul_cancel_right] at h1
  exact h1
end Nc.Flag
end

-- Nc.Vp.Main
section
namespace Nc.Vp
open Finset Nc.Price Nc.Tow
open Nc.Tower (U x NN ee card_U sum_NN npair npair_sym x_mul_self x_ne_one)
abbrev cNear {h : ℕ} [NeZero h] (ν : NN h) : U h := ν.1.2
abbrev dNear {h : ℕ} [NeZero h] (ν : NN h) : U h := x h ν.1.1 * ν.1.2
end Nc.Vp
end
namespace Paper
open Finset Nc.Tower
def PoincareBound (K : Type) [Field K] (u : ℕ) (C₀ : ℝ) : Prop :=
  ∀ l : ℕ, 2 ≤ l → ∀ w : U (l * u) → U (l * u) → ℝ, Nc.Price.IsPrice K w →
    (∑ g, ∑ k, w k (g * k) ^ 2) / (Fintype.card (U (l * u)) : ℝ) ^ 2 ≤
      C₀ * ∑ j, (∑ k, w k (x (l * u) j * k) ^ 2) / (Fintype.card (U (l * u)) : ℝ)
end Paper

-- Paper.Laws
section
namespace Paper
open Finset Nc.Price Nc.Tow Nc.Vp Ov Ov.Ten
open Nc.Tower (U x NN ee card_U sum_NN npair npair_sym x_mul_self x_ne_one)
theorem def_law {A : Type} [CommRing A] (L : Nc.G.Law A) :
    Function.Injective L.lab ∧ (∀ e, L.a e ≠ L.b e) ∧
      ∀ X : L.Ro → L.Sl → Bool, (if ∀ e, X (L.a e) e = X (L.b e) e then (1 : A) else 0) =
        ∑ i, ∑ y : ∀ ν, Fin (L.len i ν) → Bool, ∏ p, L.tab p i (fun e => X p e) (fun ν => y ν) :=
  ⟨L.lab_inj, L.ab, L.law⟩
theorem indices_agree {h : ℕ} [NeZero h] {I : Type} (f : U h → I) (hf : ∀ ν : NN h, f (cNear ν) = f (dNear ν))
    (p q : U h) : f p = f q := by
  refine Nc.Flag.const_of_x f (fun l k => ?_) p q
  have h1 := npair_sym l k
  have h2 := hf (npair l k)
  rw [Sym2.eq_iff] at h1
  rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact (congrArg f e2).trans (h2.symm.trans (congrArg f e1.symm))
  · exact (congrArg f e2).trans (h2.trans (congrArg f e1.symm))
theorem laws_over_algebras {A : Type} [CommRing A] (L : Nc.G.Law A) (R : Type) [CommRing R] [Algebra A R]
    (X : L.Ro → L.Sl → Bool) : (if ∀ e, X (L.a e) e = X (L.b e) e then (1 : R) else 0) =
      ∑ i, ∑ y : ∀ ν, Fin (L.len i ν) → Bool,
        ∏ p, algebraMap A R (L.tab p i (fun e => X p e) (fun ν => y ν)) := by
  simpa only [apply_ite (algebraMap A R), map_one, map_zero, map_sum, map_prod] using
    congrArg (algebraMap A R) (L.law X)
theorem thm_laws_poincare {K : Type} [Field K] (hK : ∃ u : ℕ, 2 ≤ u ∧ ∃ C : ℝ, 0 ≤ C ∧ PoincareBound K u C) :
    ∃ u : ℕ, 2 ≤ u ∧ ∃ (C : ℝ) (C₀ : ℕ), 0 ≤ C ∧ PoincareBound K u C ∧ 2 * C + 1 ≤ (C₀ : ℝ) ∧
      ∀ (h : ℕ) [NeZero h], u ∣ h → 2 * u ≤ h → ∀ w : U h → U h → ℝ, IsPrice K w →
        (∑ p, ∑ q, w p q ^ 2) / ((Fintype.card (U h) : ℝ) * ((Fintype.card (U h) : ℝ) - 1)) ≤
          (C₀ : ℝ) * (2 / (Fintype.card (U h) : ℝ) * ∑ ν : NN h, w (cNear ν) (dNear ν) ^ 2) := by
  obtain ⟨u, hu, C, hC, hP⟩ := hK
  obtain ⟨C₀, hC₀⟩ := exists_nat_ge (2 * C + 1)
  refine ⟨u, hu, C, C₀, hC, hP, hC₀, fun h _ hdvd hle w hw => ?_⟩
  obtain ⟨l, rfl⟩ := dvd_iff_exists_eq_mul_left.1 hdvd
  have h1 := hP l (Nat.le_of_mul_le_mul_right hle (by omega)) w hw
  set b : ℝ := (Fintype.card (U (l * u)) : ℝ) with hb
  have hb2 : (2 : ℝ) ≤ b := by
    have : 2 ≤ Fintype.card (U (l * u)) :=
      Fintype.one_lt_card_iff.2 ⟨x (l * u) ⟨0, by omega⟩, 1, x_ne_one _⟩
    rw [hb]
    exact_mod_cast this
  have h2 : ∑ g, ∑ k, w k (g * k) ^ 2 = ∑ p, ∑ q, w p q ^ 2 := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun k _ => Equiv.sum_comp (Equiv.mulRight k) fun q => w k q ^ 2
  have h3 : ∑ j, ∑ k, w k (x (l * u) j * k) ^ 2 = 2 * ∑ ν : NN (l * u), w (cNear ν) (dNear ν) ^ 2 := by
    rw [sum_NN (fun j k => w k (x (l * u) j * k) ^ 2) (fun j k => by
      rw [← mul_assoc, x_mul_self, one_mul, hw.symm]), two_mul]
  rw [h2, ← Finset.sum_div, h3] at h1
  obtain ⟨P, hP'⟩ : ∃ P : ℝ, P = ∑ ν : NN (l * u), w (cNear ν) (dNear ν) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ p, ∑ q, w p q ^ 2 := ⟨_, rfl⟩
  rw [← hP', ← hQ] at h1 ⊢
  have hP0 : 0 ≤ P := by rw [hP']; exact sum_nonneg fun _ _ => sq_nonneg _
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < b ^ 2)] at h1
  rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have e1 : C * (2 * P / b) * b ^ 2 = C * b * (2 * P) := by field_simp
  have e2 : (C₀ : ℝ) * (2 / b * P) * (b * (b - 1)) = (C₀ : ℝ) * (b - 1) * (2 * P) := by field_simp
  rw [e1] at h1
  rw [e2]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  calc C * b ≤ (2 * C + 1) * (b - 1) := by nlinarith
    _ ≤ (C₀ : ℝ) * (b - 1) := mul_le_mul_of_nonneg_right hC₀ (by linarith)
theorem thm_laws_loads {E N : Type} [Fintype E] [Fintype N] (α : E → ℝ) (hα : ∀ e, 0 < α e) (β : N → ℝ)
    (hβ : ∀ ν, 0 < β ν) {C : ℝ} (hC : 0 < C) (w : E → ℝ) (w' : N → ℝ) (hw' : ∀ ν, 0 ≤ w' ν)
    (h : ∑ e, α e * w e ^ 2 ≤ C * ∑ ν, β ν * w' ν ^ 2) (σ : E → ℕ) {R : ℝ} (hR : 0 < R)
    (hσ : nrm α (fun e => (σ e : ℝ)) ≤ R) :
    ∃ ld : N → ℕ, nrm β (fun ν => (ld ν : ℝ)) ≤ √C * R + nrm β (fun _ => 1) ∧
      ∑ e, (σ e : ℝ) * w e ≤ ∑ ν, (ld ν : ℝ) * w' ν := by
  have hsc : 0 < √C := Real.sqrt_pos.2 hC
  have e : ∀ n : N → ℝ, nrm β n = √C * nrm (fun ν => C * β ν) n := by
    intro n
    rw [nrm, nrm, ← Real.sqrt_mul hC.le, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun ν _ => ?_
    have := (hβ ν).ne'
    field_simp
  set Z := nrm (fun ν => C * β ν) (fun _ : N => (1 : ℝ)) with hZ
  have hZ0 : 0 ≤ Z := nrm_nonneg _ _
  obtain ⟨ld, h1, h2⟩ := exists_load α hα (fun ν => C * β ν) (fun ν => mul_pos hC (hβ ν)) w w' hw'
    (h.trans (le_of_eq (by simp only [Finset.mul_sum, mul_assoc]))) σ hR.le
    (η := Z / R) (by positivity) hσ 1 (by rw [Nat.cast_one, one_mul, div_mul_cancel₀ _ hR.ne'])
  refine ⟨ld, ?_, by simpa using h2⟩
  rw [e, e, ← mul_add]
  refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq ?_)) hsc.le
  rw [Nat.cast_one, mul_one, add_mul, one_mul, div_mul_cancel₀ _ hR.ne']
theorem thm_laws_cover {K : Type} [Field K] {V E N B : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] [Fintype N] [DecidableEq N] [Fintype B] [DecidableEq B] (a b : E → V) (c d : N → V)
    (σ : E → ℕ) (ℬ : B → N → ℕ)
    (h : ∀ w : V → V → ℝ, IsPrice K w → ∃ β,
      ∑ e, (σ e : ℝ) * w (a e) (b e) ≤ ∑ ν, (ℬ β ν : ℝ) * w (c ν) (d ν)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∃ (m : ℕ) (v : Fin m → B → ℕ), (m : ℝ) ≤ 2 ^ (ε * q) ∧ (∀ i, ∑ β, v i β = q) ∧
      ∃ tab, BitId K (fun s : Σ e, Fin (q * σ e) => a s.1) (fun s : Σ e, Fin (q * σ e) => b s.1) c d
        (fun i ν => ∑ β, v i β * ℬ β ν) tab := by
  classical
  obtain ⟨β₀, -⟩ := h _ isPrice_zero
  have nz : ∀ {E : Type} [Fintype E] [DecidableEq E] (a b : E → V) (n : E → ℕ),
      ∃ y, (wires K a b fun e => 2 ^ n e).val y ≠ 0 := by
    intro E _ _ a b n
    refine ⟨fun p e j => (⟨0, Nat.two_pow_pos _⟩ : Fin (2 ^ n e)), Finset.prod_ne_zero_iff.2 fun e _ => ?_⟩
    have h : (unit K (Fin 2) (2 ^ n e)).val (fun _ => (⟨0, Nat.two_pow_pos _⟩ : Fin (2 ^ n e))) ≠ 0 := by
      rw [unit_val_of fun _ _ => rfl]
      exact one_ne_zero
    exact h
  let eB := Fintype.equivFin B
  obtain ⟨q₀, hq⟩ := thm_duality (A := fun j => wires K c d fun ν => 2 ^ ℬ (eB.symm j) ν)
    (nz a b σ) ⟨eB β₀, nz c d _⟩ (fun φ => by
      obtain ⟨β, hβ⟩ := h φ.e (isPrice_spec φ)
      refine ⟨eB β, ?_⟩
      rw [F_wires_two, F_wires_two, Equiv.symm_apply_apply]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ) hε
  refine ⟨q₀, fun q hq' => ?_⟩
  obtain ⟨m, v, hm, hv, hs⟩ := hq q hq'
  obtain ⟨tab, htab⟩ := exists_wireId
    (((Equi.wires_kpow a b σ q).2.trans_sum hs).mono fun i =>
      (Equi.wires_prod c d (fun j => ℬ (eB.symm j)) (v i)).1)
  have key : ∀ len len' : Fin m → N → ℕ, len = len' →
      (∃ tab, BitId K (fun s : Σ e, Fin (q * σ e) => a s.1) (fun s : Σ e, Fin (q * σ e) => b s.1) c d len tab) →
      ∃ tab, BitId K (fun s : Σ e, Fin (q * σ e) => a s.1) (fun s : Σ e, Fin (q * σ e) => b s.1) c d len' tab := by
    rintro _ _ rfl h
    exact h
  refine ⟨m, fun i β => v i (eB β), hm, fun i => (Equiv.sum_comp eB (v i)).trans (hv i), ?_⟩
  refine key (fun i ν => ∑ j, v i j * ℬ (eB.symm j) ν) (fun i ν => ∑ β, v i (eB β) * ℬ β ν) ?_ ⟨_, htab.bitId⟩
  funext i ν
  exact Fintype.sum_equiv eB.symm _ _ fun j => by rw [Equiv.apply_symm_apply]
theorem thm_laws_ring {K : Type} [CommRing K] {Di : Type} [Finite Di] (L : Di → Nc.G.Law K) :
    ∃ (A : Subring K) (_ : Algebra.FiniteType ℤ A), ∀ d p i y g, (L d).tab p i y g ∈ A := by
  classical
  let S : Set K := ⋃ d, entries (L d)
  have hS : S.Finite := Set.finite_iUnion fun d => entries_finite (L d)
  refine ⟨Subring.closure S, ?_, fun d p i y g => Subring.subset_closure (Set.mem_iUnion.2 ⟨d, p, i, y, g, rfl⟩)⟩
  have h2 : Algebra.FiniteType ℤ (Algebra.adjoin ℤ S) :=
    (Subalgebra.fg_iff_finiteType _).1 ⟨hS.toFinset, by simp⟩
  have hmem : ∀ y, y ∈ Algebra.adjoin ℤ S ↔ y ∈ Subring.closure S := fun y => by
    rw [Algebra.adjoin_int]
    exact Iff.rfl
  let f : Algebra.adjoin ℤ S →+* Subring.closure S :=
    { toFun := fun y => ⟨y.1, (hmem y.1).1 y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact Algebra.FiniteType.of_surjective f.toIntAlgHom fun y => ⟨⟨y.1, (hmem y.1).2 y.2⟩, rfl⟩
theorem thm_laws_over_field {K : Type} [Field K] {h : ℕ} [NeZero h] (h2 : 2 ≤ h) {C₀ : ℕ} (hC₀ : 1 ≤ C₀)
    (hP : ∀ w : U h → U h → ℝ, IsPrice K w →
      (∑ p, ∑ q, w p q ^ 2) / ((Fintype.card (U h) : ℝ) * ((Fintype.card (U h) : ℝ) - 1)) ≤
        (C₀ : ℝ) * (2 / (Fintype.card (U h) : ℝ) * ∑ ν : NN h, w (cNear ν) (dNear ν) ^ 2)) :
    ∃ (a₁ : ℕ) (Di : Type) (_ : Fintype Di) (L : Di → Nc.G.Law K)
      (ro : ∀ d, (L d).Ro ≃ U h) (cn : ∀ d, (L d).Cn ≃ NN h), 0 < a₁ ∧
      (∀ d ν, s(ro d ((L d).c ν), ro d ((L d).d ν)) = s(cNear (cn d ν), dNear (cn d ν))) ∧
      (∀ d, 1 ≤ (L d).lam ∧ Nonempty (L d).I) ∧
      (∀ (n : Sym2 (U h) → ℕ) (t : ℕ),
        √(((Fintype.card (U h) : ℝ) * ((Fintype.card (U h) : ℝ) - 1) / 2) *
            ∑ q : Sym2 (U h), if q.IsDiag then 0 else (n q : ℝ) ^ 2) ≤ a₁ * t →
        ∃ d, ∀ q : Sym2 (U h), ¬ q.IsDiag →
          n q ≤ (univ.filter fun e : (L d).Sl => s(ro d ((L d).a e), ro d ((L d).b e)) = q).card * t) ∧
      ∀ d i, √((Fintype.card (U h) : ℝ) / 2 * ∑ ν, (((L d).lam + (L d).len i ν : ℕ) : ℝ) ^ 2) ≤
        √(4 * (C₀ : ℝ)) * a₁ := by
  classical
  have hbN : 2 ≤ Fintype.card (U h) :=
    Fintype.one_lt_card_iff.2 ⟨x h ⟨0, by omega⟩, 1, x_ne_one _⟩
  set b : ℝ := (Fintype.card (U h) : ℝ) with hb
  have hb0 : 0 < b := by rw [hb]; exact_mod_cast (by omega : 0 < Fintype.card (U h))
  have hb1 : 0 < b - 1 := by
    have : (2 : ℝ) ≤ b := by rw [hb]; exact_mod_cast hbN
    linarith
  let E : Type := {q : Sym2 (U h) // ¬ q.IsDiag}
  let ea : E → U h := fun q => q.1.out.1
  let eb : E → U h := fun q => q.1.out.2
  have hE : ∀ f : Sym2 (U h) → ℝ, ∑ q : E, f q.1 = ∑ q : Sym2 (U h), if q.IsDiag then 0 else f q := by
    intro f
    rw [← Finset.sum_subtype (Finset.univ.filter fun q : Sym2 (U h) => ¬ q.IsDiag) (by simp) f, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q.IsDiag <;> simp [hq]
  let α : E → ℝ := fun _ => 2 / (b * (b - 1))
  let β : NN h → ℝ := fun _ => 2 / b
  have hα : ∀ e, 0 < α e := fun _ => by positivity
  have hβ : ∀ ν, 0 < β ν := fun _ => by positivity
  have hquad : ∀ w : U h → U h → ℝ, IsPrice K w →
      ∑ e, α e * w (ea e) (eb e) ^ 2 ≤ (C₀ : ℝ) * ∑ ν, β ν * w (cNear ν) (dNear ν) ^ 2 := by
    intro w hw
    have h6 : ∑ p, ∑ q, w p q ^ 2 =
        2 * ∑ q : Sym2 (U h), if q.IsDiag then 0 else w q.out.1 q.out.2 ^ 2 := by
      rw [← sum_off]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases hpq : p = q
      · rw [if_pos hpq, hpq, hw.self]
        norm_num
      · rw [if_neg hpq]
        have h7 := out_mk s(p, q)
        rw [Sym2.eq_iff] at h7
        rcases h7 with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
        · rw [e1, e2, hw.symm]
    simp only [α, β, ea, eb]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hE fun q => w q.out.1 q.out.2 ^ 2]
    refine le_trans (le_of_eq ?_) (hP w hw)
    rw [h6]
    ring
  set c := √(C₀ : ℝ) with hc
  have hc1 : 1 ≤ c := by
    rw [hc, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hC₀)
  set Z₁ := nrm α (fun _ : E => (1 : ℝ)) with hZ₁
  set Z₂ := nrm β (fun _ : NN h => (1 : ℝ)) with hZ₂
  have hZ₁0 : 0 ≤ Z₁ := nrm_nonneg _ _
  have hZ₂0 : 0 ≤ Z₂ := nrm_nonneg _ _
  obtain ⟨a, ha⟩ := exists_nat_ge (4 * (Z₁ + Z₂) + 1)
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have := finite_loads α hα ((a : ℝ) + Z₁)
  let _ : Fintype (Loads α ((a : ℝ) + Z₁)) := Fintype.ofFinite _
  have := finite_loads β hβ (c * ((a : ℝ) + Z₁) + Z₂)
  let _ : Fintype (Loads β (c * ((a : ℝ) + Z₁) + Z₂)) := Fintype.ofFinite _
  have hmax : ∀ t : Loads α ((a : ℝ) + Z₁), ∀ w : U h → U h → ℝ, IsPrice K w →
      ∃ ld : Loads β (c * ((a : ℝ) + Z₁) + Z₂),
        ∑ e, (t.1 e : ℝ) * w (ea e) (eb e) ≤ ∑ ν, (ld.1 ν : ℝ) * w (cNear ν) (dNear ν) := by
    intro t w hw
    obtain ⟨ld, h1, h2⟩ := thm_laws_loads α hα β hβ (C := (C₀ : ℝ)) (by exact_mod_cast hC₀)
      (fun e => w (ea e) (eb e)) (fun ν => w (cNear ν) (dNear ν)) (fun ν => hw.nonneg _ _) (hquad w hw)
      t.1 (R := (a : ℝ) + Z₁) (by linarith) t.2
    exact ⟨⟨ld, h1⟩, h2⟩
  obtain ⟨ε, hε, hεZ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * Z₂ ≤ (a : ℝ) / 4 := by
    refine ⟨(a : ℝ) / (4 * (Z₂ + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  choose q₀ hq₀ using fun t : Loads α ((a : ℝ) + Z₁) =>
    thm_laws_cover (K := K) ea eb cNear dNear t.1 (fun ld : Loads β (c * ((a : ℝ) + Z₁) + Z₂) => ld.1) (hmax t) hε
  set q := ∑ t, q₀ t + 1 with hq
  have hq1 : (1 : ℝ) ≤ q := by rw [hq]; push_cast; linarith [show (0 : ℝ) ≤ ∑ t, (q₀ t : ℝ) from by positivity]
  choose m v hm hv tab htab using fun t => hq₀ t q
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans (Nat.le_succ _))
  set lam : ℕ := ⌈ε * q⌉₊ + 1 with hlam
  have hlab : ∀ t, ∃ f : Fin (m t) → Fin lam → Bool, Function.Injective f := by
    intro t
    have h1 : (m t : ℝ) ≤ 2 ^ ((⌈ε * q⌉₊ : ℕ) : ℝ) :=
      (hm t).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
    rw [Real.rpow_natCast] at h1
    have h2 : m t ≤ 2 ^ ⌈ε * q⌉₊ := by exact_mod_cast h1
    have hcard : Fintype.card (Fin (m t)) ≤ Fintype.card (Fin lam → Bool) := by
      simpa using h2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨f, f.injective⟩
  choose lab hlab using hlab
  have hm0 : ∀ t, 0 < m t := by
    intro t
    by_contra h0
    have h1 : IsEmpty (Fin (m t)) := by
      rw [show m t = 0 by omega]
      infer_instance
    have h2 := htab t fun _ _ => false
    rw [if_pos fun _ => rfl, Finset.univ_eq_empty, Finset.sum_empty] at h2
    exact one_ne_zero h2
  let L : Loads α ((a : ℝ) + Z₁) → Nc.G.Law K := fun t =>
    { Ro := U h
      Sl := Σ e : E, Fin (q * t.1 e)
      Cn := NN h
      I := Fin (m t)
      a := fun s => ea s.1
      b := fun s => eb s.1
      ab := fun s hs => s.1.2 (by
        rw [← out_mk s.1.1]
        exact Sym2.mk_isDiag_iff.2 hs)
      c := cNear
      d := dNear
      cd := fun ν e => x_ne_one ν.1.1 (by simpa using e.symm)
      lam := lam
      lab := lab t
      lab_inj := hlab t
      len := fun i ν => ∑ ld, v t i ld * ld.1 ν
      tab := tab t
      law := htab t
      conn := fun ι hι p p' => indices_agree ι hι p p' }
  have hqa : (0 : ℝ) < (a : ℝ) * q := by positivity
  refine ⟨a * q, _, inferInstance, L, fun _ => Equiv.refl _, fun _ => Equiv.refl _, by exact_mod_cast hqa,
    fun _ _ => rfl, fun t => ⟨Nat.le_add_left _ _, ⟨⟨0, hm0 t⟩⟩⟩, ?_, ?_⟩
  · 
    intro n t ht
    have hnrm : nrm α (fun e => (n e.1 : ℝ)) =
        √((b * (b - 1) / 2) * ∑ q : Sym2 (U h), if q.IsDiag then 0 else (n q : ℝ) ^ 2) := by
      rw [nrm, hE fun q => (n q : ℝ) ^ 2 / (2 / (b * (b - 1))), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs
      · rw [mul_zero]
      · field_simp
    rw [← hnrm] at ht
    push_cast at ht
    have hcard : ∀ (d : Loads α ((a : ℝ) + Z₁)) (e : E), (univ.filter fun s : (L d).Sl =>
        s((Equiv.refl (L d).Ro) ((L d).a s), (Equiv.refl (L d).Ro) ((L d).b s)) = e.1).card = q * d.1 e := by
      intro d e
      have e1 : (univ.filter fun s : (Σ e : E, Fin (q * d.1 e)) => s(s.1.1.out.1, s.1.1.out.2) = e.1) =
          Finset.univ.map ⟨fun j : Fin (q * d.1 e) => (⟨e, j⟩ : Σ e : E, Fin (q * d.1 e)),
            fun i j hij => by simpa using hij⟩ := by
        ext ⟨e', j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, out_mk]
        constructor
        · intro he
          obtain rfl : e' = e := Subtype.ext he
          exact ⟨j, rfl⟩
        · rintro ⟨i, hi⟩
          rw [← (Sigma.mk.inj_iff.1 hi).1]
      refine Eq.trans ?_ ((congrArg Finset.card e1).trans (by simp))
      rfl
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · refine ⟨⟨fun _ => 0, by simp only [Nat.cast_zero, nrm_zero]; positivity⟩, fun p hp => ?_⟩
      have h0 := le_nrm α hα (fun e => (n e.1 : ℝ)) ⟨p, hp⟩
      rw [Nat.cast_zero, mul_zero] at ht
      have h1 : (n p : ℝ) ≤ 0 := h0.trans (mul_nonpos_of_nonpos_of_nonneg ht (Real.sqrt_nonneg _))
      have : n p = 0 := by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
      omega
    · have ht1 : (0 : ℝ) < t := by exact_mod_cast ht0
      set xx : E → ℝ := fun e => ((a : ℝ) * q * t)⁻¹ * n e.1 with hxx
      have hx0 : ∀ e, 0 ≤ xx e := fun e => by positivity
      have hx1 : nrm α xx ≤ 1 := by
        rw [hxx, nrm_smul _ (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
        exact ht
      have hσ : nrm α (fun e => ((⌈(a : ℝ) * xx e⌉₊ : ℕ) : ℝ)) ≤ (a : ℝ) + Z₁ := by
        refine (nrm_mono α hα (fun e => Nat.cast_nonneg _) fun e =>
          (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg a) (hx0 e))).le).trans ?_
        refine (nrm_add_le α hα _ _).trans (add_le_add ?_ le_rfl)
        rw [nrm_smul α (Nat.cast_nonneg a)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg a) hx1
      refine ⟨⟨_, hσ⟩, fun p hp => le_trans ?_ (Nat.mul_le_mul_right t (hcard ⟨_, hσ⟩ ⟨p, hp⟩).ge)⟩
      have h6 : (n p : ℝ) ≤ ((q * ⌈(a : ℝ) * xx ⟨p, hp⟩⌉₊ * t : ℕ) : ℝ) := by
        have e2 : (q : ℝ) * ((a : ℝ) * xx ⟨p, hp⟩) * t = n p := by
          rw [hxx]
          field_simp
        rw [← e2]
        push_cast
        gcongr
        exact Nat.le_ceil _
      exact_mod_cast h6
  · 
    intro t i
    have e0 : √(b / 2 * ∑ ν, (((L t).lam + (L t).len i ν : ℕ) : ℝ) ^ 2) =
        nrm β (fun ν => (lam : ℝ) * 1 + ∑ ld, (v t i ld : ℝ) * (ld.1 ν : ℝ)) := by
      rw [nrm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp only [L, β]
      push_cast
      field_simp
    rw [e0]
    refine (nrm_add_le β hβ _ _).trans ?_
    have h1 : nrm β (fun ν => ∑ ld, (v t i ld : ℝ) * (ld.1 ν : ℝ)) ≤ (q : ℝ) * (c * ((a : ℝ) + Z₁) + Z₂) := by
      refine (nrm_sum_le _ β hβ _).trans ?_
      calc ∑ ld, nrm β (fun ν => (v t i ld : ℝ) * ((ld : Loads β (c * ((a : ℝ) + Z₁) + Z₂)).1 ν : ℝ)) ≤
          ∑ ld, (v t i ld : ℝ) * (c * ((a : ℝ) + Z₁) + Z₂) := by
            refine Finset.sum_le_sum fun ld _ => ?_
            rw [nrm_smul β (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left ld.2 (Nat.cast_nonneg _)
        _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, hv]
    rw [nrm_smul β (Nat.cast_nonneg _)]
    refine (add_le_add le_rfl h1).trans ?_
    have h2 : (lam : ℝ) ≤ ε * q + 2 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ ε * (q : ℝ) by positivity)).le
      rw [hlam]
      push_cast
      linarith
    have h3 : √(4 * (C₀ : ℝ)) = 2 * c := by
      rw [hc, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hZ₂, h3]
    push_cast
    have hqa' : (a : ℝ) ≤ (a : ℝ) * q := le_mul_of_one_le_right (Nat.cast_nonneg a) hq1
    have h4 : (lam : ℝ) * Z₂ ≤ 3 / 4 * (c * ((a : ℝ) * q)) := by
      calc (lam : ℝ) * Z₂ ≤ (ε * q + 2) * Z₂ := mul_le_mul_of_nonneg_right h2 hZ₂0
        _ = ε * Z₂ * q + 2 * Z₂ := by ring
        _ ≤ (a : ℝ) / 4 * q + 2 * Z₂ := by gcongr
        _ ≤ 3 / 4 * ((a : ℝ) * q) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hqa.le hc1) (by norm_num)
    have h5 : c * Z₁ + Z₂ ≤ c * ((a : ℝ) / 4) := by
      calc c * Z₁ + Z₂ ≤ c * Z₁ + c * Z₂ := by gcongr; exact le_mul_of_one_le_left hZ₂0 hc1
        _ = c * (Z₁ + Z₂) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ q by positivity)]
theorem thm_laws {K : Type} [Field K] (hK : ∃ u : ℕ, 2 ≤ u ∧ ∃ C : ℝ, 0 ≤ C ∧ PoincareBound K u C) :
    ∃ u : ℕ, 2 ≤ u ∧ ∃ (C : ℝ) (C₀ : ℕ), 0 ≤ C ∧ PoincareBound K u C ∧ 2 * C + 1 ≤ (C₀ : ℝ) ∧
      (∃ h : ℕ, u ∣ h ∧ 2 * u ≤ h ∧ 3 ≤ h ∧ 1 + 8 * (4 * (C₀ : ℝ)) ≤ (h : ℝ) / 4) ∧
      ∀ (h : ℕ) [NeZero h], u ∣ h → 2 * u ≤ h → 3 ≤ h → 1 + 8 * (4 * (C₀ : ℝ)) ≤ (h : ℝ) / 4 →
        ∃ (A : Subring K) (_ : Algebra.FiniteType ℤ A) (a₁ : ℕ) (Di : Type) (_ : Fintype Di) (L : Di → Nc.G.Law A)
          (ro : ∀ d, (L d).Ro ≃ U h) (cn : ∀ d, (L d).Cn ≃ NN h), 0 < a₁ ∧
          (∀ d ν, s(ro d ((L d).c ν), ro d ((L d).d ν)) = s(cNear (cn d ν), dNear (cn d ν))) ∧
          (∀ d, 1 ≤ (L d).lam ∧ Nonempty (L d).I) ∧
          (∀ (n : Sym2 (U h) → ℕ) (t : ℕ),
            √(((Fintype.card (U h) : ℝ) * ((Fintype.card (U h) : ℝ) - 1) / 2) *
                ∑ q : Sym2 (U h), if q.IsDiag then 0 else (n q : ℝ) ^ 2) ≤ a₁ * t →
            ∃ d, ∀ q : Sym2 (U h), ¬ q.IsDiag →
              n q ≤ (univ.filter fun e : (L d).Sl => s(ro d ((L d).a e), ro d ((L d).b e)) = q).card * t) ∧
          ∀ d i, √((Fintype.card (U h) : ℝ) / 2 * ∑ ν, (((L d).lam + (L d).len i ν : ℕ) : ℝ) ^ 2) ≤
            √(4 * (C₀ : ℝ)) * a₁ := by
  obtain ⟨u, hu, C, C₀, hC, hP, hC₀, hpairs⟩ := thm_laws_poincare hK
  refine ⟨u, hu, C, C₀, hC, hP, hC₀, ?_, fun h _ hdvd h2u h3 _ => ?_⟩
  · have hl : 4 * (1 + 8 * (4 * C₀)) + 3 ≤ (4 * (1 + 8 * (4 * C₀)) + 3) * u :=
      Nat.le_mul_of_pos_right _ (by omega)
    refine ⟨(4 * (1 + 8 * (4 * C₀)) + 3) * u, dvd_mul_left _ _, Nat.mul_le_mul_right u (by omega), by omega, ?_⟩
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : (1 + 8 * (4 * C₀)) * 4 ≤ (4 * (1 + 8 * (4 * C₀)) + 3) * u)
  · have hC₀1 : 1 ≤ C₀ := by
      have : (1 : ℝ) ≤ (C₀ : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨a₁, Di, fD, L, ro, cn, ha₁, hends, hlam, ha, hb⟩ :=
      thm_laws_over_field (by omega) hC₀1 (hpairs h hdvd h2u)
    obtain ⟨A, hA, hmem⟩ := thm_laws_ring L
    exact ⟨A, hA, a₁, Di, fD, fun d => restrictLaw (L d) A (hmem d), ro, cn, ha₁, hends, hlam, ha, hb⟩
theorem exists_laws {K : Type} [Field K] (hK : ∃ u : ℕ, 2 ≤ u ∧ ∃ C : ℝ, 0 ≤ C ∧ PoincareBound K u C) :
    ∃ (h : ℕ) (_ : NeZero h), 3 ≤ h ∧ ∃ (A : Subring K) (_ : Algebra.FiniteType ℤ A)
      (VL : VLaws A (cNear (h := h)) (dNear (h := h)) 1 (2 ^ ee h)), 1 + 8 * VL.C₁ ≤ (h : ℝ) / 4 ∧
        ∃ g : ℕ, 2 * VL.C₁ * (VL.a₁ : ℝ) ^ 2 = g := by
  classical
  obtain ⟨u, -, C, C₀, -, -, -, ⟨h, hdvd, h2u, h3, hgain⟩, hlaws⟩ := thm_laws hK
  have hne : NeZero h := ⟨by omega⟩
  obtain ⟨A, hA, a₁, Di, fD, L, ro, cn, ha₁, hends, hlam, ha, hb⟩ := hlaws h hdvd h2u h3 hgain
  have hcard : Fintype.card (U h) = 2 ^ ee h := card_U h
  refine ⟨h, hne, h3, A, hA,
    { Di := Di, L := L, ro := ro, cn := cn, ends := hends
      lam_pos := fun d => (hlam d).1, nonempty := fun d => (hlam d).2
      a₁ := a₁, a₁_pos := ha₁, C₁ := 4 * (C₀ : ℝ), C₁_nonneg := by positivity
      G₁ := 8 * C₀ * a₁ ^ 2, G₁_le := le_of_eq (by push_cast; ring)
      L1 := fun n t ht => ha n t (by rw [hcard]; exact ht)
      L2 := fun d i => ?_ }, hgain, 8 * C₀ * a₁ ^ 2, by push_cast; ring⟩
  have h1 := hb d i
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), hcard] at h1
  push_cast at h1
  rw [← @Nat.cast_le ℝ]
  push_cast
  linarith
end Paper
end

namespace PriceTransfer
open Ov Nc.Price OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1
open scoped Classical

theorem sets_eq (F : Type) [Field F] : (price_sets F).choose = fun n => Prices F (Fin n) := by
  funext n
  let T := Σ a : Fin n → Type, (∀ i, Fintype (a i)) × (∀ i, DecidableEq (a i)) × ((∀ i, a i) → F)
  let pack : Ten F (Fin n) → T := fun a => ⟨a.ι, a.fin, a.dec, a.val⟩
  let unpack : T → Ten F (Fin n) := fun t => @Ten.mk F (Fin n) t.1 t.2.1 t.2.2.1 t.2.2.2
  let wire : Fin n → Fin n → T := fun u v =>
      let f := ![u, v]
      let a : Fin 2 → Type := fun _ => Fin 2
      letI fa : ∀ j, Fintype (a j) := fun _ => inferInstance
      letI da : ∀ j, DecidableEq (a j) := fun _ => inferInstance
      let uval := fun x : Fin 2 → Fin 2 => if ∀ i j, x i = x j then (1:F) else 0
      ⟨fun p => ∀ j : {j : Fin 2 // f j = p}, a j.1, fun _ => inferInstance, fun _ => inferInstance,
        fun x => uval (fun j => x (f j) ⟨j, rfl⟩)⟩

  have ew : ∀ u v, wire u v = pack (Ten.wire F 2 u v) := by
    intro u v
    dsimp only [wire, pack, Ten.wire, Ten.push, Ten.unit]
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) ?_)
    funext x
    have aux (P : Prop) (d e : Decidable P) : @ite F P d 1 0 = @ite F P e 1 0 := by
      rw [Subsingleton.elim d e]
    apply aux
  refine ((price_sets F).choose_spec n).trans ?_
  apply congrArg closure
  ext d
  constructor
  · rintro ⟨φ, c, hc, hp, hu, hm, hs, hd⟩
    refine ⟨⟨fun a => φ (pack a), fun a => hp _, hu, fun a b => hm (pack a) (pack b), ?_⟩, c, hc, hd.trans ?_⟩
    case refine_2 =>
      funext u v
      exact congrArg (fun t => c * Real.logb 2 (φ t)) (ew u v)
    intro J _ a b h
    obtain ⟨L, hL⟩ := h
    exact hs J (pack a) (fun j => pack (b j)) L hL
  · rintro ⟨φ, c, hc, hd⟩
    refine ⟨fun t => φ.F (unpack t), c, hc, fun t => φ.nonneg _, φ.one,
      fun a b => φ.mul (unpack a) (unpack b), ?_, hd.trans ?_⟩
    case refine_2 =>
      funext u v
      exact congrArg (fun t => c * Real.logb 2 (φ.F (unpack t))) (ew u v).symm
    intro J _ a b L hL
    exact φ.le_sum (unpack a) (fun j => unpack (b j)) ⟨L, hL⟩
end PriceTransfer

open Finset Nc.Tower

theorem OMA.solution : OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro F _ h
  rw [PriceTransfer.sets_eq F] at h
  obtain ⟨u, hu, C, hC, hP⟩ := h
  have bound : Paper.PoincareBound F u C := by
    intro l hl w hw
    rw [show ∑ g : U (l * u), ∑ k, w k (g * k) ^ 2 = ∑ p, ∑ q, w p q ^ 2 from by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun k _ => Equiv.sum_comp (Equiv.mulRight k) fun q => w k q ^ 2]
    let op : Fin (l*u-1) → U (l*u) → U (l*u) := fun j k => x (l*u) j * k
    exact @hP l hl (inferInstance : Fintype (U (l * u))) op
      (fun _ _ => rfl) w hw
  obtain ⟨h, hn, hh, A, hA, L, h1, h2⟩ := Paper.exists_laws (K:=F) ⟨u, hu, C, hC, bound⟩
  apply (OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1.finite_laws F).choose_spec.mpr
  let op : Fin (h-1) → U h → U h := fun j k => x h j * k
  exact ⟨h, hh, (inferInstance : Fintype (U h)), (inferInstance : DecidableEq (U h)),
    op, (fun _ _ => rfl), (fun j => exists_firstU (h:=h) j),
    A, hA, L.Di, L.fD, L.dD, fun j => (L.L j).Ro, fun j => (L.L j).Sl, fun j => (L.L j).Cn,
    fun j => (L.L j).I, fun j => (L.L j).fRo, fun j => (L.L j).dRo,
    fun j => (L.L j).fSl, fun j => (L.L j).dSl, fun j => (L.L j).fCn, fun j => (L.L j).dCn,
    fun j => (L.L j).fI, fun j => (L.L j).dI, fun j => (L.L j).a, fun j => (L.L j).b,
    fun j => (L.L j).c, fun j => (L.L j).d, fun j => (L.L j).lam, fun j => (L.L j).lab,
    fun j => (L.L j).len, fun j => (L.L j).tab, L.ro, L.cn, L.a₁, L.C₁, L.G₁,
    fun j => (L.L j).ab, fun j => (L.L j).cd, fun j => (L.L j).lab_inj,
    fun j => (L.L j).law, fun j => (L.L j).conn, L.ends, L.lam_pos, L.nonempty,
    L.a₁_pos, L.C₁_nonneg, L.G₁_le, L.L1, L.L2, h1, h2⟩
