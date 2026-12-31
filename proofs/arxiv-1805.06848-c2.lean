import OMAStatements.S_arxiv_1805_06848_c2
import Mathlib

namespace OMA.S_arxiv_1805_06848_c2

open Finset

section Cube
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The real value of a bit. -/
def bv (b : Bool) : ℝ := if b then 1 else 0

lemma bv_nonneg (b : Bool) : 0 ≤ bv b := by cases b <;> simp [bv]

lemma bv_le_one (b : Bool) : bv b ≤ 1 := by cases b <;> simp [bv]

lemma bv_sq (b : Bool) : bv b * bv b = bv b := by cases b <;> simp [bv]

/-- Override the coordinates in `J` by membership in `T`. -/
def ov (η : I → Bool) (J T : Finset I) : I → Bool :=
  fun i => if i ∈ J then decide (i ∈ T) else η i

lemma upd_eq (η : I → Bool) (j : I) (b : Bool) :
    Function.update η j b = (Equiv.funSplitAt j Bool).symm (b, (Equiv.funSplitAt j Bool η).2) := by
  funext i
  by_cases h : i = j
  · subst h; simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · simp [Equiv.funSplitAt, Equiv.piSplitAt, h, Function.update_of_ne h]

lemma sum_upd (F : (I → Bool) → ℝ) (j : I) (b : Bool) :
    ∑ η, F (Function.update η j b) =
      2 * ∑ ρ : {i // i ≠ j} → Bool, F ((Equiv.funSplitAt j Bool).symm (b, ρ)) := by
  simp_rw [upd_eq]
  rw [← Equiv.sum_comp (Equiv.funSplitAt j Bool).symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp

lemma sum_split (F : (I → Bool) → ℝ) (j : I) :
    2 * ∑ η, F η = ∑ η, (F (Function.update η j true) + F (Function.update η j false)) := by
  rw [sum_add_distrib, sum_upd, sum_upd, ← Equiv.sum_comp (Equiv.funSplitAt j Bool).symm,
    Fintype.sum_prod_type]
  simp only [Fintype.univ_bool, mem_singleton, Bool.true_eq_false, not_false_eq_true,
    sum_insert, sum_singleton]
  ring

lemma ov_empty (η : I → Bool) (T : Finset I) : ov η ∅ T = η := by
  funext i; simp [ov]

lemma ov_insert_false (η : I → Bool) (J T : Finset I) (j : I) (hj : j ∉ T) (hTJ : T ⊆ J) :
    ov η (insert j J) T = Function.update (ov η J T) j false := by
  funext i
  by_cases h : i = j
  · subst h; simp [ov, hj]
  · rw [Function.update_of_ne h]; simp [ov, h]

lemma ov_insert_true (η : I → Bool) (J T : Finset I) (j : I) (hj : j ∉ J) (hTJ : T ⊆ J) :
    ov η (insert j J) (insert j T) = Function.update (ov η J T) j true := by
  funext i
  by_cases h : i = j
  · subst h; simp [ov]
  · rw [Function.update_of_ne h]; simp [ov, h]

theorem sum_ov (F : (I → Bool) → ℝ) (J : Finset I) :
    2 ^ J.card * ∑ η, F η = ∑ η, ∑ T ∈ J.powerset, F (ov η J T) := by
  induction J using Finset.induction_on generalizing F with
  | empty => simp [ov_empty]
  | @insert j J hj ih =>
    rw [card_insert_of_notMem hj, pow_succ, mul_assoc, sum_split F j, ih]
    apply sum_congr rfl
    intro η _
    have hn : ∀ T ∈ J.powerset, j ∉ T := fun T hT h => hj (mem_powerset.mp hT h)
    have hd : Disjoint J.powerset (J.powerset.image (insert j)) := by
      apply disjoint_left.mpr
      intro u hu hu'
      obtain ⟨v, _, rfl⟩ := mem_image.mp hu'
      exact hn _ hu (mem_insert_self _ _)
    have hi : Set.InjOn (insert j) (↑J.powerset : Set (Finset I)) := by
      intro u hu v hv h
      simpa [erase_insert (hn u hu), erase_insert (hn v hv)] using congrArg (·.erase j) h
    rw [powerset_insert, sum_union hd, sum_image hi, ← sum_add_distrib]
    apply sum_congr rfl
    intro T hT
    rw [ov_insert_false η J T j (hn T hT) (mem_powerset.mp hT),
      ov_insert_true η J T j hj (mem_powerset.mp hT)]
    ring

end Cube
section Lin
variable {I : Type} [Fintype I] [DecidableEq I]

lemma sum_ov_lin (w : I → ℝ) (η : I → Bool) (J T : Finset I) (hT : T ⊆ J) :
    ∑ i, w i * bv (ov η J T i) =
      ∑ i ∈ univ.filter (· ∉ J), w i * bv (η i) + ∑ i ∈ T, w i := by
  rw [← sum_filter_add_sum_filter_not univ (· ∈ J), add_comm]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp [ov, (mem_filter.mp hi).2]
  · rw [show ∑ i ∈ univ.filter (· ∈ J), w i * bv (ov η J T i) =
        ∑ i ∈ univ.filter (· ∈ J), (if i ∈ T then w i else 0) from
        sum_congr rfl fun i hi => by
          have hiJ : i ∈ J := (mem_filter.mp hi).2
          by_cases hiT : i ∈ T <;> simp [ov, hiJ, hiT, bv]]
    rw [sum_ite_mem, inter_eq_right.mpr (fun x hx => by simp [hT hx])]

lemma level_antichain_card (w : I → ℝ) (J : Finset I) (hJ : ∀ j ∈ J, 0 < w j) (c : ℝ) :
    (J.powerset.filter fun T => ∑ i ∈ T, w i = c).card ≤ J.card.choose (J.card / 2) := by
  set B := J.powerset.filter fun T => ∑ i ∈ T, w i = c
  let B' : Finset (Finset J) := B.image fun T => T.subtype (· ∈ J)
  have hsub : ∀ T ∈ B, T ⊆ J := fun T hT => mem_powerset.mp (mem_filter.mp hT).1
  have hinj : Set.InjOn (fun T : Finset I => T.subtype (· ∈ J)) (↑B : Set (Finset I)) := by
    intro T1 h1 T2 h2 h
    have e1 := subtype_map_of_mem (p := (· ∈ J)) (fun x hx => hsub T1 h1 hx)
    have e2 := subtype_map_of_mem (p := (· ∈ J)) (fun x hx => hsub T2 h2 hx)
    simp only at h
    rw [← e1, ← e2, h]
  have hcard : B'.card = B.card := card_image_of_injOn hinj
  have hanti : IsAntichain (· ⊆ ·) (SetLike.coe B') := by
    intro X hX Y hY hne hXY
    obtain ⟨T1, h1, rfl⟩ := mem_image.mp hX
    obtain ⟨T2, h2, rfl⟩ := mem_image.mp hY
    have hT : T1 ⊆ T2 := by
      intro x hx
      have := hXY (mem_subtype.mpr (show (⟨x, hsub T1 h1 hx⟩ : J).1 ∈ T1 from hx))
      exact mem_subtype.mp this
    apply hne
    have heq : T1 = T2 := by
      by_contra hne'
      have hss : (T2 \ T1).Nonempty := by
        rw [sdiff_nonempty]
        intro h'
        exact hne' (Subset.antisymm hT h')
      have hpos : 0 < ∑ i ∈ T2 \ T1, w i :=
        sum_pos (fun i hi => hJ i (hsub T2 h2 (mem_sdiff.mp hi).1)) hss
      have e := sum_sdiff hT (f := w)
      have c1 := (mem_filter.mp h1).2
      have c2 := (mem_filter.mp h2).2
      linarith
    rw [heq]
  rw [← hcard]
  have := hanti.sperner
  simpa using this

lemma level_card (w : I → ℝ) (J : Finset I) (hJ : ∀ j ∈ J, w j ≠ 0) (c : ℝ) :
    (J.powerset.filter fun T => ∑ i ∈ T, w i = c).card ≤ J.card.choose (J.card / 2) := by
  set N := J.filter fun i => w i < 0
  have key : ∀ T ⊆ J, ∑ i ∈ T, w i = ∑ i ∈ symmDiff T N, |w i| + ∑ i ∈ N, w i := by
    intro T hT
    have hN : N ⊆ J := filter_subset _ _
    have hD : symmDiff T N ⊆ J := by
      intro x hx
      rcases mem_symmDiff.mp hx with h | h
      · exact hT h.1
      · exact hN h.1
    have e1 : ∑ i ∈ T, w i = ∑ i ∈ J, if i ∈ T then w i else 0 := by
      rw [sum_ite_mem, inter_eq_right.mpr hT]
    have e2 : ∑ i ∈ symmDiff T N, |w i| = ∑ i ∈ J, if i ∈ symmDiff T N then |w i| else 0 := by
      rw [sum_ite_mem, inter_eq_right.mpr hD]
    have e3 : ∑ i ∈ N, w i = ∑ i ∈ J, if i ∈ N then w i else 0 := by
      rw [sum_ite_mem, inter_eq_right.mpr hN]
    rw [e1, e2, e3]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases hw : w i < 0
    · have hiN : i ∈ N := mem_filter.mpr ⟨hi, hw⟩
      by_cases hiT : i ∈ T
      · simp [hiT, hiN, mem_symmDiff, abs_of_neg hw]
      · simp [hiT, hiN, mem_symmDiff, abs_of_neg hw]
    · have hiN : i ∉ N := fun h => hw (mem_filter.mp h).2
      have ha : |w i| = w i := abs_of_nonneg (not_lt.mp hw)
      by_cases hiT : i ∈ T
      · simp [hiT, hiN, mem_symmDiff, ha]
      · simp [hiT, hiN, mem_symmDiff]
  calc (J.powerset.filter fun T => ∑ i ∈ T, w i = c).card
      ≤ (J.powerset.filter fun T => ∑ i ∈ T, |w i| = c - ∑ i ∈ N, w i).card := by
        apply card_le_card_of_injOn (fun T => symmDiff T N)
        · intro T hT
          have hT' := mem_filter.mp hT
          have hTJ := mem_powerset.mp hT'.1
          refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
          · intro x hx
            rcases mem_symmDiff.mp hx with h | h
            · exact hTJ h.1
            · exact (mem_filter.mp h.1).1
          · have := key T hTJ
            linarith [hT'.2]
        · intro T1 _ T2 _ h
          simpa using congrArg (fun X => symmDiff X N) h
    _ ≤ J.card.choose (J.card / 2) :=
        level_antichain_card (fun i => |w i|) J (fun j hj => abs_pos.mpr (hJ j hj)) _

theorem linLO (w : I → ℝ) (c0 c : ℝ) (J : Finset I) (hJ : ∀ j ∈ J, w j ≠ 0) :
    2 ^ J.card * ∑ η : I → Bool, (if c0 + ∑ i, w i * bv (η i) = c then (1:ℝ) else 0) ≤
      (J.card.choose (J.card / 2) : ℝ) * 2 ^ Fintype.card I := by
  rw [sum_ov]
  calc (∑ η : I → Bool, ∑ T ∈ J.powerset,
        if c0 + ∑ i, w i * bv (ov η J T i) = c then (1:ℝ) else 0)
      ≤ ∑ _η : I → Bool, (J.card.choose (J.card / 2) : ℝ) := by
        apply sum_le_sum
        intro η _
        rw [sum_boole]
        have hfc : (J.powerset.filter fun T => c0 + ∑ i, w i * bv (ov η J T i) = c) =
            (J.powerset.filter fun T => ∑ i ∈ T, w i =
              c - c0 - ∑ i ∈ univ.filter (· ∉ J), w i * bv (η i)) := by
          apply filter_congr
          intro T hT
          rw [sum_ov_lin w η J T (mem_powerset.mp hT)]
          constructor <;> intro h <;> linarith
        rw [hfc]
        exact_mod_cast level_card w J hJ _
    _ = (J.card.choose (J.card / 2) : ℝ) * 2 ^ Fintype.card I := by
        simp [sum_const, card_univ]; ring

end Lin
section CB

lemma cb_even (m : ℕ) : ((Nat.centralBinom m : ℝ)) ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hr := Nat.succ_mul_centralBinom_succ m
    have hr' : ((m:ℝ) + 1) * (Nat.centralBinom (m+1) : ℝ) = 2 * (2 * m + 1) * Nat.centralBinom m := by
      exact_mod_cast hr
    set a : ℝ := (Nat.centralBinom m : ℝ)
    set b : ℝ := (Nat.centralBinom (m+1) : ℝ)
    have hm : (0:ℝ) < ((m:ℝ)+1) ^ 2 := by positivity
    have ha : 0 ≤ a := by positivity
    have key : ((m:ℝ)+1) ^ 2 * (b ^ 2 * (2 * ((m+1:ℕ):ℝ) + 1)) ≤
        ((m:ℝ)+1) ^ 2 * (16 * (a ^ 2 * (2 * m + 1))) := by
      have e : ((m:ℝ)+1) ^ 2 * (b ^ 2 * (2 * ((m+1:ℕ):ℝ) + 1)) =
          (((m:ℝ) + 1) * b) ^ 2 * (2 * m + 3) := by push_cast; ring
      rw [e, hr']
      nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) (by positivity : (0:ℝ) ≤ 2 * m + 1)]
    have := le_of_mul_le_mul_left key hm
    calc _ ≤ 16 * (a ^ 2 * (2 * m + 1)) := this
      _ ≤ 16 * 16 ^ m := by linarith
      _ = 16 ^ (m + 1) := by ring

lemma choose_half_sq (h : ℕ) : ((h.choose (h/2) : ℝ) / 2 ^ h) ^ 2 * (h + 1) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' h
  · have e : 2 * m / 2 = m := by omega
    rw [e, ← Nat.centralBinom_eq_two_mul_choose]
    have := cb_even m
    rw [div_pow, ← pow_mul, show (2:ℝ) ^ (2 * m * 2) = 16 ^ m by
      rw [show 2 * m * 2 = 4 * m by ring, pow_mul]; norm_num]
    have h16 : (0:ℝ) < 16 ^ m := by positivity
    rw [div_mul_eq_mul_div, div_le_one h16]
    push_cast; linarith
  · have e : (2 * m + 1) / 2 = m := by omega
    rw [e]
    have hs := Nat.add_one_mul_choose_eq (2 * m) m
    rw [Nat.choose_symm_half] at hs
    have hs' : ((2 * m : ℕ) + 1 : ℝ) * (Nat.centralBinom m : ℝ) =
        ((2 * m + 1).choose m : ℝ) * ((m:ℝ) + 1) := by
      rw [Nat.centralBinom_eq_two_mul_choose]; exact_mod_cast hs
    have := cb_even m
    set c : ℝ := (Nat.centralBinom m : ℝ)
    set d : ℝ := ((2 * m + 1).choose m : ℝ)
    rw [div_pow, ← pow_mul, show (2:ℝ) ^ ((2 * m + 1) * 2) = 4 * 16 ^ m by
      rw [show (2 * m + 1) * 2 = 4 * m + 2 by ring, pow_add, pow_mul]; norm_num; ring]
    have h16 : (0:ℝ) < 4 * 16 ^ m := by positivity
    rw [div_mul_eq_mul_div, div_le_one h16]
    have hm : (0:ℝ) < ((m:ℝ)+1) ^ 2 := by positivity
    have hc : 0 ≤ c := by positivity
    apply le_of_mul_le_mul_left _ hm
    have e2 : ((m:ℝ)+1) ^ 2 * (d ^ 2 * (((2 * m + 1 : ℕ) : ℝ) + 1)) =
        (d * ((m:ℝ) + 1)) ^ 2 * (2 * m + 2) := by push_cast; ring
    rw [e2, ← hs']
    push_cast
    nlinarith [mul_nonneg (sq_nonneg c) (by positivity : (0:ℝ) ≤ 2 * m + 1),
      mul_nonneg (mul_nonneg (sq_nonneg c) (by positivity : (0:ℝ) ≤ 2 * m + 1))
        (by positivity : (0:ℝ) ≤ (m:ℝ) + 1)]

/-- Linear Littlewood–Offord bound, eventually small. -/
lemma lo_small (δ : ℝ) (hδ : 0 < δ) : ∃ h0 : ℕ, ∀ h ≥ h0,
    (h.choose (h/2) : ℝ) / 2 ^ h ≤ δ := by
  obtain ⟨h0, hh0⟩ := exists_nat_gt (1 / δ ^ 2)
  refine ⟨h0, fun h hh => ?_⟩
  have hsq := choose_half_sq h
  have hx : 0 ≤ (h.choose (h/2) : ℝ) / 2 ^ h := by positivity
  have hh' : (1:ℝ) / δ ^ 2 < h + 1 := by
    have : (h0:ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hδ2 : 0 < δ ^ 2 := by positivity
  rw [div_lt_iff₀ hδ2] at hh'
  by_contra hc
  push Not at hc
  have : δ ^ 2 < ((h.choose (h/2) : ℝ) / 2 ^ h) ^ 2 := by
    exact pow_lt_pow_left₀ hc hδ.le (by norm_num)
  nlinarith

end CB
section Bil
variable {M : ℕ}

/-- Difference of the two copies of coordinate `s`. -/
def dd (y : Fin M ⊕ Fin M → Bool) (s : Fin M) : ℝ := bv (y (Sum.inl s)) - bv (y (Sum.inr s))

/-- Column `t` of the bilinear system. -/
def wc (P : Fin M → Fin M → ℝ) (y : Fin M ⊕ Fin M → Bool) (t : Fin M) : ℝ := ∑ s, P s t * dd y s

lemma dd_upd (y : Fin M ⊕ Fin M → Bool) (a s : Fin M) (b1 b2 : Bool) :
    dd (Function.update (Function.update y (Sum.inr a) b2) (Sum.inl a) b1) s =
      if s = a then bv b1 - bv b2 else dd y s := by
  unfold dd
  by_cases h : s = a
  · subst h; simp
  · simp [h, Function.update_of_ne]

lemma wc_upd (P : Fin M → Fin M → ℝ) (y : Fin M ⊕ Fin M → Bool) (a t : Fin M) (b1 b2 : Bool) :
    wc P (Function.update (Function.update y (Sum.inr a) b2) (Sum.inl a) b1) t =
      wc P y t + P a t * ((bv b1 - bv b2) - dd y a) := by
  unfold wc
  simp_rw [dd_upd]
  rw [← sum_erase_add _ _ (mem_univ a), ← sum_erase_add _ _ (mem_univ a)]
  have : ∑ x ∈ univ.erase a, P x t * (if x = a then bv b1 - bv b2 else dd y x) =
      ∑ x ∈ univ.erase a, P x t * dd y x :=
    sum_congr rfl fun x hx => by rw [if_neg (ne_of_mem_erase hx)]
  rw [this]; simp; ring

lemma sum_split2 (F : (Fin M ⊕ Fin M → Bool) → ℝ) (a : Fin M) :
    4 * ∑ y, F y = ∑ y, ∑ b1 : Bool, ∑ b2 : Bool,
      F (Function.update (Function.update y (Sum.inr a) b2) (Sum.inl a) b1) := by
  have h1 := sum_split F (Sum.inl a)
  have h2 := fun b1 => sum_split (fun y => F (Function.update y (Sum.inl a) b1)) (Sum.inr a)
  have e : (4:ℝ) * ∑ y, F y = 2 * (2 * ∑ y, F y) := by ring
  rw [e, h1, sum_add_distrib, mul_add, h2 true, h2 false, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  simp only [Fintype.univ_bool, mem_singleton, Bool.true_eq_false, not_false_eq_true,
    sum_insert, sum_singleton]

lemma four_terms (R Q θ : ℝ) (hQ : Q ≠ 0) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∑ b1 : Bool, ∑ b2 : Bool, (if R + Q * (bv b1 - bv b2) = 0 then (1:ℝ) else θ) ≤ 2 + 2 * θ := by
  simp only [Fintype.univ_bool, mem_singleton, Bool.true_eq_false, not_false_eq_true,
    sum_insert, sum_singleton, bv, if_true, if_false]
  norm_num
  by_cases h0 : R = 0
  · have h1 : R + Q ≠ 0 := by rw [h0]; simpa using hQ
    have h2 : R + -Q ≠ 0 := by rw [h0]; simpa using hQ
    simp [h0] at h1 h2 ⊢
    rw [if_neg hQ]; linarith
  · rw [if_neg h0]
    by_cases h1 : R + Q = 0
    · have h2 : R + -Q ≠ 0 := by
        intro h; apply hQ; linarith
      rw [if_pos h1, if_neg h2]; linarith
    · rw [if_neg h1]
      split_ifs <;> linarith

/-- Weight of the list `L` at `y`. -/
noncomputable def phiL (P : Fin M → Fin M → ℝ) (θ : ℝ) (L : List (Fin M))
    (y : Fin M ⊕ Fin M → Bool) : ℝ :=
  (L.map fun t => if wc P y t = 0 then (1:ℝ) else θ).prod

lemma phiL_nonneg (P : Fin M → Fin M → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (L : List (Fin M)) (y) :
    0 ≤ phiL P θ L y := by
  unfold phiL
  apply List.prod_nonneg
  intro x hx
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
  split_ifs <;> linarith

theorem peel (P : Fin M → Fin M → ℝ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ L : List (Fin M), L.Pairwise (fun a b => P a b = 0) → (∀ t ∈ L, P t t ≠ 0) →
      ∑ y, phiL P θ L y ≤ ((1 + θ) / 2) ^ L.length * 2 ^ (M + M) := by
  intro L
  induction L with
  | nil => intro _ _; simp [phiL]
  | cons a L ih =>
    intro hp hd
    rw [List.pairwise_cons] at hp
    have ih' := ih hp.2 (fun t ht => hd t (List.mem_cons_of_mem _ ht))
    have hinv : ∀ y b1 b2, phiL P θ L
        (Function.update (Function.update y (Sum.inr a) b2) (Sum.inl a) b1) = phiL P θ L y := by
      intro y b1 b2
      unfold phiL
      congr 1
      apply List.map_congr_left
      intro t ht
      simp [wc_upd, hp.1 t ht]
    have key : 4 * ∑ y, phiL P θ (a :: L) y ≤ (2 + 2 * θ) * ∑ y, phiL P θ L y := by
      rw [sum_split2 _ a, mul_sum]
      apply sum_le_sum
      intro y _
      have e : ∀ b1 b2, phiL P θ (a :: L)
          (Function.update (Function.update y (Sum.inr a) b2) (Sum.inl a) b1) =
          (if (wc P y a - P a a * dd y a) + P a a * (bv b1 - bv b2) = 0 then (1:ℝ) else θ) *
            phiL P θ L y := by
        intro b1 b2
        rw [← hinv y b1 b2]
        simp only [phiL, List.map_cons, List.prod_cons]
        congr 2
        rw [wc_upd]; ring_nf
      simp_rw [e, ← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (four_terms _ _ θ (hd a (List.mem_cons_self)) hθ0 hθ1) (phiL_nonneg P θ hθ0 L y)
    have := mul_le_mul_of_nonneg_left ih' (by linarith : (0:ℝ) ≤ 2 + 2 * θ)
    rw [List.length_cons, pow_succ]
    nlinarith

lemma phiL_eq (P : Fin M → Fin M → ℝ) (θ : ℝ) (L : List (Fin M)) (y) :
    phiL P θ L y = θ ^ (L.countP fun t => wc P y t ≠ 0) := by
  induction L with
  | nil => simp [phiL]
  | cons a L ih =>
    simp only [phiL, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, List.countP_cons]
    by_cases h : wc P y a = 0 <;> simp [h, pow_succ, mul_comm]

lemma greedy (P : Fin M → Fin M → ℝ) (q : ℕ) :
    ∀ F : Finset (Fin M), (∀ t ∈ F, (univ.filter fun s => P s t ≠ 0).card ≤ q) →
      ∃ L : List (Fin M), L.Nodup ∧ (∀ t ∈ L, t ∈ F) ∧
        L.Pairwise (fun a b => P b a = 0) ∧ F.card ≤ (q + 1) * L.length := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hF
    rcases F.eq_empty_or_nonempty with he | ⟨t, ht⟩
    · exact ⟨[], by simp, by simp, by simp, by simp [he]⟩
    · set F' := (F.erase t).filter fun s => P s t = 0
      have hF' : F' ⊂ F := by
        refine (ssubset_iff_of_subset (fun x hx => mem_of_mem_erase (mem_filter.mp hx).1)).mpr
          ⟨t, ht, fun h => by simp [F'] at h⟩
      obtain ⟨L, hn, hm, hp, hc⟩ := ih F' hF' (fun s hs => hF s (hF'.1 hs))
      refine ⟨t :: L, ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨fun h => by simpa [F'] using hm t h, hn⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ht
        · exact hF'.1 (hm x hx)
      · rw [List.pairwise_cons]
        exact ⟨fun b hb => (mem_filter.mp (hm b hb)).2, hp⟩
      · have hsub : F ⊆ F' ∪ insert t (univ.filter fun s => P s t ≠ 0) := by
          intro x hx
          by_cases hxt : x = t
          · simp [hxt]
          · by_cases hP : P x t = 0
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hxt, hx⟩, hP⟩)
            · exact mem_union_right _ (mem_insert_of_mem (by simp [hP]))
        have := card_le_card hsub
        have h2 := card_union_le F' (insert t (univ.filter fun s => P s t ≠ 0))
        have h3 := card_insert_le t (univ.filter fun s => P s t ≠ 0)
        have h4 := hF t ht
        simp only [List.length_cons]
        nlinarith

end Bil
section Bil2
variable {M : ℕ}

/-- The Erdős bound. -/
noncomputable def LOv (h : ℕ) : ℝ := (h.choose (h/2) : ℝ) / 2 ^ h

lemma LOv_nonneg (h : ℕ) : 0 ≤ LOv h := by unfold LOv; positivity

lemma wc_lin (P : Fin M → Fin M → ℝ) (y : Fin M ⊕ Fin M → Bool) (t : Fin M) :
    wc P y t = 0 + ∑ i : Fin M ⊕ Fin M,
      (Sum.elim (fun s => P s t) (fun s => -P s t) i) * bv (y i) := by
  unfold wc dd
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_sub, sum_sub_distrib, zero_add, neg_mul, sum_neg_distrib]
  ring

lemma col_zero (P : Fin M → Fin M → ℝ) (t : Fin M) (q : ℕ)
    (hq : q ≤ (univ.filter fun s => P s t ≠ 0).card) :
    (∑ y : Fin M ⊕ Fin M → Bool, if wc P y t = 0 then (1:ℝ) else 0) ≤ LOv (2 * q) * 2 ^ (M + M) := by
  set St := univ.filter fun s => P s t ≠ 0
  have hJ : (St.disjSum St).card = 2 * St.card := by rw [card_disjSum]; ring
  obtain ⟨J0, hJ0, hc⟩ := exists_subset_card_eq (show 2 * q ≤ (St.disjSum St).card by omega)
  have := linLO (Sum.elim (fun s => P s t) (fun s => -P s t)) 0 0 J0 (by
    intro j hj
    have := hJ0 hj
    rcases j with s | s <;> simp [mem_disjSum, St] at this ⊢ <;> exact this)
  simp_rw [← wc_lin] at this
  rw [hc] at this
  have hcard : Fintype.card (Fin M ⊕ Fin M) = M + M := by simp
  rw [hcard] at this
  unfold LOv
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

lemma dense_bad (P : Fin M → Fin M → ℝ) (h q : ℕ) (D : Finset (Fin M))
    (hD : ∀ t ∈ D, q ≤ (univ.filter fun s => P s t ≠ 0).card) (h2 : 2 * h ≤ D.card) :
    ((univ.filter fun y : Fin M ⊕ Fin M → Bool =>
      (univ.filter fun t => wc P y t ≠ 0).card < h).card : ℝ) ≤ 2 * LOv (2 * q) * 2 ^ (M + M) := by
  set bad := univ.filter fun y : Fin M ⊕ Fin M → Bool => (univ.filter fun t => wc P y t ≠ 0).card < h
  let Z : (Fin M ⊕ Fin M → Bool) → ℕ := fun y => (D.filter fun t => wc P y t = 0).card
  rcases Nat.eq_zero_or_pos D.card with hD0 | hDpos
  · have : bad = ∅ := by
      apply filter_false_of_mem; intro y _; omega
    rw [this]; simp only [card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (LOv_nonneg _)) (by positivity)
  have hZ : ∀ y ∈ bad, (D.card : ℝ) / 2 ≤ Z y := by
    intro y hy
    have h1 := (mem_filter.mp hy).2
    have h3 := card_filter_add_card_filter_not (s := D) (fun t => wc P y t = 0)
    have h4 : (D.filter fun t => ¬ wc P y t = 0).card ≤ (univ.filter fun t => wc P y t ≠ 0).card :=
      card_le_card (fun x hx => by simp at hx ⊢; exact hx.2)
    have : D.card ≤ 2 * Z y := by simp only [Z]; omega
    have : (D.card : ℝ) ≤ 2 * Z y := by exact_mod_cast this
    linarith
  have hsum : (∑ y : Fin M ⊕ Fin M → Bool, (Z y : ℝ)) ≤ D.card * (LOv (2 * q) * 2 ^ (M + M)) := by
    simp only [Z, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun t ht => col_zero P t q (hD t ht)
  have hb : (bad.card : ℝ) * ((D.card : ℝ) / 2) ≤ ∑ y : Fin M ⊕ Fin M → Bool, (Z y : ℝ) := by
    calc (bad.card : ℝ) * ((D.card : ℝ) / 2) = ∑ y ∈ bad, (D.card : ℝ) / 2 := by simp
      _ ≤ ∑ y ∈ bad, (Z y : ℝ) := sum_le_sum hZ
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have hDr : (0:ℝ) < D.card := by exact_mod_cast hDpos
  have := hb.trans hsum
  have hL := LOv_nonneg (2 * q)
  nlinarith

theorem bilin (δ : ℝ) (hδ : 0 < δ) (h : ℕ) : ∃ M0 : ℕ, ∀ M ≥ M0, ∀ P : Fin M → Fin M → ℝ,
    (∀ t, P t t ≠ 0) →
    ((univ.filter fun y : Fin M ⊕ Fin M → Bool =>
      (univ.filter fun t => wc P y t ≠ 0).card < h).card : ℝ) ≤ δ * 2 ^ (M + M) := by
  obtain ⟨h0, hh0⟩ := lo_small (δ / 2) (by linarith)
  set q := h0 + 1
  have hq : 2 * LOv (2 * q) ≤ δ := by
    have := hh0 (2 * q) (by omega); unfold LOv; linarith
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 ^ h by positivity)
    (show (3:ℝ) / 4 < 1 by norm_num)
  refine ⟨2 * h + (q + 1) * r, fun M hM P hdiag => ?_⟩
  set D := univ.filter fun t : Fin M => q ≤ (univ.filter fun s => P s t ≠ 0).card
  by_cases hDc : 2 * h ≤ D.card
  · have := dense_bad P h q D (fun t ht => (mem_filter.mp ht).2) hDc
    have h2 : (0:ℝ) < 2 ^ (M + M) := by positivity
    nlinarith
  · set F := univ.filter fun t : Fin M => ¬ q ≤ (univ.filter fun s => P s t ≠ 0).card
    have hFc : D.card + F.card = M := by
      rw [card_filter_add_card_filter_not]; simp
    obtain ⟨L, hnd, _, hp, hc⟩ := greedy P q F (fun t ht => by
      have := (mem_filter.mp ht).2; omega)
    have hlen : r ≤ L.length := by
      by_contra hcon
      push Not at hcon
      have : (q + 1) * L.length < (q + 1) * r := Nat.mul_lt_mul_of_pos_left hcon (by omega)
      omega
    set Lr := L.reverse
    have hpr : Lr.Pairwise (fun a b => P a b = 0) := List.pairwise_reverse.mpr hp
    have hpeel := peel P (1/2) (by norm_num) (by norm_num) Lr hpr (fun t _ => hdiag t)
    rw [List.length_reverse] at hpeel
    set bad := univ.filter fun y : Fin M ⊕ Fin M → Bool =>
      (univ.filter fun t => wc P y t ≠ 0).card < h
    have hlow : ∀ y ∈ bad, ((1:ℝ)/2) ^ h ≤ phiL P (1/2) Lr y := by
      intro y hy
      rw [phiL_eq]
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      have hcnt : Lr.countP (fun t => decide (wc P y t ≠ 0)) ≤
          (univ.filter fun t => wc P y t ≠ 0).card := by
        rw [List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup ((List.nodup_reverse.mpr hnd).filter _)]
        apply card_le_card
        intro x hx
        simp only [List.mem_toFinset, List.mem_filter] at hx
        simpa using hx.2
      have := (mem_filter.mp hy).2
      omega
    have h1 : (bad.card : ℝ) * ((1:ℝ)/2) ^ h ≤ ∑ y, phiL P (1/2) Lr y := by
      calc (bad.card : ℝ) * ((1:ℝ)/2) ^ h = ∑ y ∈ bad, ((1:ℝ)/2) ^ h := by simp
        _ ≤ ∑ y ∈ bad, phiL P (1/2) Lr y := sum_le_sum hlow
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun y _ _ => phiL_nonneg P _ (by norm_num) Lr y)
    have h34 : ((1:ℝ) + 1/2) / 2 = 3/4 := by norm_num
    rw [h34] at hpeel
    have hpow : ((3:ℝ)/4) ^ L.length ≤ (3/4) ^ r :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
    have h2 : (0:ℝ) < 2 ^ (M + M) := by positivity
    have h2h : (0:ℝ) < 2 ^ h := by positivity
    have hhalf : ((1:ℝ)/2) ^ h * 2 ^ h = 1 := by rw [← mul_pow]; norm_num
    rw [lt_div_iff₀ h2h] at hr
    have e1 : (bad.card : ℝ) ≤ 2 ^ h * ((3/4) ^ L.length * 2 ^ (M + M)) := by
      have := h1.trans hpeel
      calc (bad.card : ℝ) = (bad.card * ((1:ℝ)/2) ^ h) * 2 ^ h := by
            rw [mul_assoc, hhalf, mul_one]
        _ ≤ ((3/4) ^ L.length * 2 ^ (M + M)) * 2 ^ h := mul_le_mul_of_nonneg_right this h2h.le
        _ = _ := by ring
    calc (bad.card : ℝ) ≤ 2 ^ h * ((3/4) ^ L.length * 2 ^ (M + M)) := e1
      _ ≤ 2 ^ h * ((3/4) ^ r * 2 ^ (M + M)) := by gcongr
      _ = ((3/4) ^ r * 2 ^ h) * 2 ^ (M + M) := by ring
      _ ≤ δ * 2 ^ (M + M) := by nlinarith

end Bil2
section Quad
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A quadratic function of the bits. -/
def qv (c : ℝ) (b : I → ℝ) (a : I → I → ℝ) (ξ : I → Bool) : ℝ :=
  c + ∑ i, b i * bv (ξ i) + ∑ i, ∑ j, a i j * bv (ξ i) * bv (ξ j)

lemma qv_ov_diff (c : ℝ) (b : I → ℝ) (a : I → I → ℝ) (A T T' : Finset I) (hT : T ⊆ A)
    (hT' : T' ⊆ A) (η : I → Bool) :
    qv c b a (ov η A T) - qv c b a (ov η A T') =
      (qv c b a (ov (fun _ => false) A T) - qv c b a (ov (fun _ => false) A T')) +
      ∑ i, (if i ∈ A then 0 else ∑ j, (a i j + a j i) *
        ((if j ∈ T then (1:ℝ) else 0) - (if j ∈ T' then 1 else 0))) * bv (η i) := by
  set e : I → ℝ := fun i => if i ∈ A then 0 else bv (η i)
  have hz : ∀ (S : Finset I), S ⊆ A → ∀ i, bv (ov η A S i) = e i + (if i ∈ S then 1 else 0) := by
    intro S hS i
    by_cases hi : i ∈ A
    · by_cases hiS : i ∈ S <;> simp [ov, e, hi, hiS, bv]
    · have : i ∉ S := fun h => hi (hS h)
      simp [ov, e, hi, this]
  have hz0 : ∀ (S : Finset I), S ⊆ A → ∀ i,
      bv (ov (fun _ => false) A S i) = (if i ∈ S then 1 else 0) := by
    intro S hS i
    by_cases hi : i ∈ A
    · by_cases hiS : i ∈ S <;> simp [ov, hi, hiS, bv]
    · have : i ∉ S := fun h => hi (hS h)
      simp [ov, hi, this, bv]
  have key : qv c b a (ov η A T) - qv c b a (ov η A T') -
      (qv c b a (ov (fun _ => false) A T) - qv c b a (ov (fun _ => false) A T')) =
      ∑ i, ∑ j, (a i j * (e i * ((if j ∈ T then 1 else 0) - (if j ∈ T' then 1 else 0))) +
        a i j * (((if i ∈ T then 1 else 0) - (if i ∈ T' then 1 else 0)) * e j)) := by
    unfold qv
    simp only [hz T hT, hz T' hT', hz0 T hT, hz0 T' hT']
    have e1 : ∀ x y z w : ℝ, (c + x + y) - (c + z + w) = (x - z) + (y - w) := by intros; ring
    rw [e1, e1, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    have e2 : ∀ x y z w : ℝ, x + y - (z + w) = (x - z) + (y - w) := by intros; ring
    rw [e2, ← sum_sub_distrib, ← sum_sub_distrib]
    simp_rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    refine (congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => ?_)).trans (zero_add _)
    · ring
    · ring
  have key2 : ∑ i, ∑ j, (a i j * (e i * ((if j ∈ T then (1:ℝ) else 0) - (if j ∈ T' then 1 else 0))) +
        a i j * (((if i ∈ T then 1 else 0) - (if i ∈ T' then 1 else 0)) * e j)) =
      ∑ i, (if i ∈ A then 0 else ∑ j, (a i j + a j i) *
        ((if j ∈ T then (1:ℝ) else 0) - (if j ∈ T' then 1 else 0))) * bv (η i) := by
    simp_rw [sum_add_distrib]
    rw [sum_comm, ← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ A
    · simp [e, hi]
    · simp only [e, hi, if_false]
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      ring
  linarith [key, key2]

end Quad
section Quad2
variable {I : Type} [Fintype I] [DecidableEq I]

lemma sum_powerset_image {M : ℕ} (u : Fin M → I) (hu : Function.Injective u) (F : Finset I → ℝ) :
    ∑ T ∈ (univ.image u).powerset, F T =
      ∑ x : Fin M → Bool, F ((univ.filter fun s => x s = true).image u) := by
  have linv : ∀ T ∈ (univ.image u).powerset,
      (univ.filter fun s => decide (u s ∈ T) = true).image u = T := by
    intro T hT
    ext y
    constructor
    · intro hy
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
      simpa using hs
    · intro hy
      obtain ⟨s, _, rfl⟩ := mem_image.mp (mem_powerset.mp hT hy)
      exact mem_image.mpr ⟨s, by simpa using hy, rfl⟩
  apply sum_nbij' (fun T => fun s => decide (u s ∈ T))
    (fun x => (univ.filter fun s => x s = true).image u)
  · intros; exact mem_univ _
  · intro x _
    exact mem_powerset.mpr (image_subset_image (subset_univ _))
  · exact linv
  · intro x _
    funext s
    simp [hu.eq_iff]
  · intro T hT
    rw [linv T hT]

lemma w_at_v {M : ℕ} (a : I → I → ℝ) (u v : Fin M → I) (hu : Function.Injective u)
    (huv : ∀ s t, u s ≠ v t) (y : Fin M ⊕ Fin M → Bool) (t : Fin M) :
    (if v t ∈ univ.image u then 0 else ∑ j, (a (v t) j + a j (v t)) *
        ((if j ∈ (univ.filter fun s => y (Sum.inl s) = true).image u then (1:ℝ) else 0) -
          (if j ∈ (univ.filter fun s => y (Sum.inr s) = true).image u then 1 else 0))) =
      wc (fun s t => a (v t) (u s) + a (u s) (v t)) y t := by
  have hv : v t ∉ univ.image u := by
    intro h; obtain ⟨s, _, hs⟩ := mem_image.mp h; exact huv s t hs
  rw [if_neg hv]
  rw [← sum_subset (subset_univ (univ.image u)) (fun j _ hj => by
    have h1 : j ∉ (univ.filter fun s => y (Sum.inl s) = true).image u :=
      fun h => hj (image_subset_image (subset_univ _) h)
    have h2 : j ∉ (univ.filter fun s => y (Sum.inr s) = true).image u :=
      fun h => hj (image_subset_image (subset_univ _) h)
    simp [h1, h2])]
  rw [sum_image (fun x _ y _ h => hu h)]
  unfold wc dd
  apply sum_congr rfl
  intro s _
  have e1 : (u s ∈ (univ.filter fun s => y (Sum.inl s) = true).image u) ↔ y (Sum.inl s) = true := by
    simp [hu.eq_iff]
  have e2 : (u s ∈ (univ.filter fun s => y (Sum.inr s) = true).image u) ↔ y (Sum.inr s) = true := by
    simp [hu.eq_iff]
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
  cases y (Sum.inl s) <;> cases y (Sum.inr s) <;> simp [bv]

theorem quadLO (δ : ℝ) (hδ : 0 < δ) : ∃ M : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
    (c : ℝ) (b : I → ℝ) (a : I → I → ℝ) (u v : Fin M → I), Function.Injective u →
    Function.Injective v → (∀ s t, u s ≠ v t) → (∀ s, a (u s) (v s) + a (v s) (u s) ≠ 0) →
    ∀ l : ℝ, (∑ ξ : I → Bool, if qv c b a ξ = l then (1:ℝ) else 0) ≤ δ * 2 ^ Fintype.card I := by
  obtain ⟨h, hh⟩ := lo_small (δ ^ 2 / 2) (by positivity)
  obtain ⟨M, hM⟩ := bilin (δ ^ 2 / 2) (by positivity) h
  refine ⟨M, ?_⟩
  intro I _ _ c b a u v hu hv huv hdiag l
  set N := Fintype.card I
  set A := univ.image u
  have hA : A.card = M := by rw [card_image_of_injective _ hu]; simp
  set S := ∑ ξ : I → Bool, if qv c b a ξ = l then (1:ℝ) else 0
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => by split_ifs <;> norm_num
  set g : (I → Bool) → ℝ := fun η => ∑ T ∈ A.powerset, if qv c b a (ov η A T) = l then 1 else 0
  have h1 : 2 ^ M * S = ∑ η, g η := by rw [← hA, sum_ov]
  have h2 : (∑ η, g η) ^ 2 ≤ 2 ^ N * ∑ η, g η ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (I → Bool))) (f := g)
    simpa [N] using this
  set E : Finset I → Finset I → (I → Bool) → ℝ := fun T T' η =>
    if qv c b a (ov η A T) = qv c b a (ov η A T') then 1 else 0
  have h3 : ∀ η, g η ^ 2 ≤ ∑ T ∈ A.powerset, ∑ T' ∈ A.powerset, E T T' η := by
    intro η
    rw [sq, sum_mul_sum]
    apply sum_le_sum; intro T _; apply sum_le_sum; intro T' _
    simp only [E]
    by_cases e1 : qv c b a (ov η A T) = l
    · by_cases e2 : qv c b a (ov η A T') = l
      · rw [if_pos e1, if_pos e2, if_pos (e1.trans e2.symm)]; norm_num
      · rw [if_neg e2]; simp only [mul_zero]; split_ifs <;> norm_num
    · rw [if_neg e1]; simp only [zero_mul]; split_ifs <;> norm_num
  -- the inner sums over η
  set P : Fin M → Fin M → ℝ := fun s t => a (v t) (u s) + a (u s) (v t)
  have hPd : ∀ t, P t t ≠ 0 := fun t => by
    show a (v t) (u t) + a (u t) (v t) ≠ 0
    rw [add_comm]; exact hdiag t
  set Tl : (Fin M ⊕ Fin M → Bool) → Finset I := fun y =>
    (univ.filter fun s => y (Sum.inl s) = true).image u
  set Tr : (Fin M ⊕ Fin M → Bool) → Finset I := fun y =>
    (univ.filter fun s => y (Sum.inr s) = true).image u
  have hTl : ∀ y, Tl y ⊆ A := fun y => image_subset_image (subset_univ _)
  have hTr : ∀ y, Tr y ⊆ A := fun y => image_subset_image (subset_univ _)
  have hconv : ∑ T ∈ A.powerset, ∑ T' ∈ A.powerset, ∑ η, E T T' η =
      ∑ y : Fin M ⊕ Fin M → Bool, ∑ η, E (Tl y) (Tr y) η := by
    rw [sum_powerset_image u hu]
    have hin : ∀ x : Fin M → Bool, ∑ T' ∈ A.powerset,
        ∑ η, E ((univ.filter fun s => x s = true).image u) T' η =
        ∑ x' : Fin M → Bool, ∑ η, E ((univ.filter fun s => x s = true).image u)
          ((univ.filter fun s => x' s = true).image u) η :=
      fun x => sum_powerset_image u hu _
    simp_rw [hin]
    rw [← Fintype.sum_prod_type', ← (Equiv.sumArrowEquivProdArrow (Fin M) (Fin M) Bool).sum_comp]
    rfl
  have hEy : ∀ y, ∑ η, E (Tl y) (Tr y) η ≤
      (if (univ.filter fun t => wc P y t ≠ 0).card < h then 1 else LOv h) * 2 ^ N := by
    intro y
    set w : I → ℝ := fun i => if i ∈ A then 0 else ∑ j, (a i j + a j i) *
        ((if j ∈ Tl y then (1:ℝ) else 0) - (if j ∈ Tr y then 1 else 0))
    set K := qv c b a (ov (fun _ => false) A (Tl y)) - qv c b a (ov (fun _ => false) A (Tr y))
    have hE : ∀ η, E (Tl y) (Tr y) η = if K + ∑ i, w i * bv (η i) = 0 then 1 else 0 := by
      intro η
      have := qv_ov_diff c b a A (Tl y) (Tr y) (hTl y) (hTr y) η
      simp only [E]
      congr 1
      apply propext
      constructor <;> intro hh' <;> linarith
    simp_rw [hE]
    split_ifs with hc
    · rw [one_mul]
      calc (∑ η : I → Bool, if K + ∑ i, w i * bv (η i) = 0 then (1:ℝ) else 0)
          ≤ ∑ _η : I → Bool, (1:ℝ) := sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = 2 ^ N := by simp [N]
    · push Not at hc
      set J := (univ.filter fun t => wc P y t ≠ 0).image v
      have hJc : J.card = (univ.filter fun t => wc P y t ≠ 0).card :=
        card_image_of_injective _ hv
      obtain ⟨J0, hJ0, hJ0c⟩ := exists_subset_card_eq (show h ≤ J.card by omega)
      have hw : ∀ j ∈ J0, w j ≠ 0 := by
        intro j hj
        obtain ⟨t, ht, rfl⟩ := mem_image.mp (hJ0 hj)
        have := w_at_v a u v hu huv y t
        simp only [w]
        rw [this]
        exact (mem_filter.mp ht).2
      have := linLO w K 0 J0 hw
      rw [hJ0c] at this
      unfold LOv
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
  have hsumy : ∑ y : Fin M ⊕ Fin M → Bool, ∑ η, E (Tl y) (Tr y) η ≤ δ ^ 2 * 2 ^ (M + M) * 2 ^ N := by
    have hbad := hM M le_rfl P hPd
    have hLO : LOv h ≤ δ ^ 2 / 2 := hh h le_rfl
    calc ∑ y : Fin M ⊕ Fin M → Bool, ∑ η, E (Tl y) (Tr y) η
        ≤ ∑ y : Fin M ⊕ Fin M → Bool,
          (if (univ.filter fun t => wc P y t ≠ 0).card < h then 1 else LOv h) * 2 ^ N :=
          sum_le_sum fun y _ => hEy y
      _ ≤ ∑ y : Fin M ⊕ Fin M → Bool,
          ((if (univ.filter fun t => wc P y t ≠ 0).card < h then 1 else 0) + LOv h) * 2 ^ N := by
          apply sum_le_sum; intro y _
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          split_ifs <;> linarith [LOv_nonneg h]
      _ = ((univ.filter fun y : Fin M ⊕ Fin M → Bool =>
            (univ.filter fun t => wc P y t ≠ 0).card < h).card + 2 ^ (M + M) * LOv h) * 2 ^ N := by
          rw [← sum_mul, sum_add_distrib, sum_boole]
          simp
      _ ≤ (δ ^ 2 / 2 * 2 ^ (M + M) + 2 ^ (M + M) * (δ ^ 2 / 2)) * 2 ^ N := by
          gcongr
      _ = δ ^ 2 * 2 ^ (M + M) * 2 ^ N := by ring
  have hfin : (2 ^ M * S) ^ 2 ≤ 2 ^ N * (δ ^ 2 * 2 ^ (M + M) * 2 ^ N) := by
    rw [h1]
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ η, g η ^ 2 ≤ ∑ η, ∑ T ∈ A.powerset, ∑ T' ∈ A.powerset, E T T' η := sum_le_sum fun η _ => h3 η
      _ = ∑ T ∈ A.powerset, ∑ T' ∈ A.powerset, ∑ η, E T T' η := by
          rw [sum_comm]; apply sum_congr rfl; intro T _; rw [sum_comm]
      _ = _ := hconv
      _ ≤ _ := hsumy
  have e : (2:ℝ) ^ N * (δ ^ 2 * 2 ^ (M + M) * 2 ^ N) = (2 ^ M) ^ 2 * (δ * 2 ^ N) ^ 2 := by
    rw [pow_add]; ring
  rw [e, mul_pow] at hfin
  have h2M : (0:ℝ) < (2 ^ M) ^ 2 := by positivity
  have := le_of_mul_le_mul_left hfin h2M
  have hb : 0 ≤ δ * 2 ^ N := by positivity
  nlinarith

end Quad2
section Comb
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Quadratic polynomial on real vectors. -/
def qr (c : ℝ) (b : I → ℝ) (a : I → I → ℝ) (x : I → ℝ) : ℝ :=
  c + ∑ i, b i * x i + ∑ i, ∑ j, a i j * x i * x j

lemma qr_add (c : ℝ) (b : I → ℝ) (a : I → I → ℝ) (x : I → ℝ) (j : I) (d : ℝ) :
    qr c b a (fun k => x k + if k = j then d else 0) =
      qr c b a x + d * (b j + ∑ k, (a j k + a k j) * x k) + d ^ 2 * a j j := by
  unfold qr
  simp only [mul_add, add_mul, sum_add_distrib, mul_ite, mul_zero, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, if_true]
  rw [sum_comm (f := fun x1 x2 => if x1 = j then a x1 x2 * d * x x2 else 0)]
  simp only [sum_ite_eq', mem_univ, if_true]
  have h1 : ∑ y, a j y * d * x y = d * ∑ y, a j y * x y := by
    rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  have h2 : ∑ y, a y j * x y * d = d * ∑ y, a y j * x y := by
    rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  rw [h1, h2]
  ring

end Comb
section Comb2
variable {I : Type} [Fintype I] [DecidableEq I]

lemma bv_upd (z : I → Bool) (j : I) (β : Bool) :
    (fun k => bv (Function.update z j β k)) =
      fun k => bv (z k) + if k = j then bv β - bv (z j) else 0 := by
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [h, Function.update_of_ne h]

lemma qv_delta (c : ℝ) (b : I → ℝ) (a : I → I → ℝ) (z : I → Bool) (j : I) :
    qv c b a (Function.update z j true) - qv c b a (Function.update z j false) =
      b j + a j j + ∑ k, (a j k + a k j) * bv (z k) - 2 * a j j * bv (z j) := by
  have e : ∀ ξ : I → Bool, qv c b a ξ = qr c b a (fun k => bv (ξ k)) := fun _ => rfl
  rw [e, e, bv_upd, bv_upd, qr_add, qr_add]
  simp only [bv, if_true, Bool.false_eq_true, if_false]
  ring

/-- A matching in the mixed-coefficient graph. -/
def IsMatch (a : I → I → ℝ) {k : ℕ} (u v : Fin k → I) : Prop :=
  Function.Injective u ∧ Function.Injective v ∧ (∀ s t, u s ≠ v t) ∧
    ∀ s, a (u s) (v s) + a (v s) (u s) ≠ 0

lemma IsMatch.cons (a : I → I → ℝ) {k : ℕ} (u v : Fin k → I) (hm : IsMatch a u v) (i j : I)
    (hij : i ≠ j) (hi : i ∉ univ.image u ∪ univ.image v) (hj : j ∉ univ.image u ∪ univ.image v)
    (ha : a i j + a j i ≠ 0) : IsMatch a (Fin.cons i u : Fin (k+1) → I) (Fin.cons j v) := by
  obtain ⟨hu, hv, huv, hd⟩ := hm
  simp only [mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at hi hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fin.cons_injective_iff]
    exact ⟨fun ⟨s, hs⟩ => hi.1 s hs, hu⟩
  · rw [Fin.cons_injective_iff]
    exact ⟨fun ⟨s, hs⟩ => hj.2 s hs, hv⟩
  · intro s t
    refine Fin.cases ?_ (fun s => ?_) s <;> refine Fin.cases ?_ (fun t => ?_) t
    · simpa using hij
    · simp only [Fin.cons_zero, Fin.cons_succ]; exact fun h => hi.2 t h.symm
    · simp only [Fin.cons_zero, Fin.cons_succ]; exact fun h => hj.1 s h
    · simpa using huv s t
  · intro s
    refine Fin.cases ?_ (fun s => ?_) s
    · simpa using ha
    · simpa using hd s

lemma qv_lin_on (c : ℝ) (b : I → ℝ) (a : I → I → ℝ) (J : Finset I)
    (hJ : ∀ i ∈ J, ∀ k ∈ J, i ≠ k → a i k + a k i = 0) (ξ : I → Bool) :
    ∀ S ⊆ J, qv c b a (ov ξ J S) = qv c b a (ov ξ J ∅) +
      ∑ j ∈ S, (qv c b a (Function.update (ov ξ J ∅) j true) -
        qv c b a (Function.update (ov ξ J ∅) j false)) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert j S hjS ih =>
    intro hsub
    have hjJ : j ∈ J := hsub (mem_insert_self _ _)
    have hS : S ⊆ J := (subset_insert _ _).trans hsub
    have e1 : ov ξ J (insert j S) = Function.update (ov ξ J S) j true := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [ov, hjJ]
      · rw [Function.update_of_ne hk]; simp [ov, hk]
    have e2 : ov ξ J S = Function.update (ov ξ J S) j false := by
      rw [eq_comm, Function.update_eq_self_iff]; simp [ov, hjJ, hjS]
    have hd : qv c b a (Function.update (ov ξ J S) j true) -
        qv c b a (Function.update (ov ξ J S) j false) =
        qv c b a (Function.update (ov ξ J ∅) j true) -
        qv c b a (Function.update (ov ξ J ∅) j false) := by
      rw [qv_delta, qv_delta]
      have hs : ∑ k, (a j k + a k j) * bv (ov ξ J S k) = ∑ k, (a j k + a k j) * bv (ov ξ J ∅ k) := by
        apply sum_congr rfl
        intro k _
        by_cases hk : k ∈ S
        · have hkJ := hS hk
          have hne : j ≠ k := fun h => hjS (h ▸ hk)
          rw [hJ j hjJ k hkJ hne]; ring
        · simp [ov, hk]
      have hj1 : bv (ov ξ J S j) = bv (ov ξ J ∅ j) := by simp [ov, hjJ, hjS]
      rw [hs, hj1]
    rw [e1, sum_insert hjS]
    have := ih hS
    rw [← e2] at hd
    linarith

theorem combLO (δ : ℝ) (hδ : 0 < δ) : ∃ M1 : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
    (c : ℝ) (b : I → ℝ) (a : I → I → ℝ) (T0 : Finset I), M1 ≤ T0.card →
    (∀ t ∈ T0, ∀ ξ : I → Bool,
      qv c b a (Function.update ξ t true) ≠ qv c b a (Function.update ξ t false)) →
    ∀ l : ℝ, (∑ ξ : I → Bool, if qv c b a ξ = l then (1:ℝ) else 0) ≤ δ * 2 ^ Fintype.card I := by
  obtain ⟨M, hM⟩ := quadLO δ hδ
  obtain ⟨h0, hh0⟩ := lo_small δ hδ
  refine ⟨2 * M + h0, ?_⟩
  intro I _ _ c b a T0 hT0 hΔ l
  let Q : ℕ → Prop := fun k => ∃ u v : Fin k → I, IsMatch a u v
  classical
  by_cases hQ : Q M
  · obtain ⟨u, v, hu, hv, huv, hd⟩ := hQ
    exact hM c b a u v hu hv huv hd l
  have hQ0 : Q 0 := ⟨Fin.elim0, Fin.elim0, fun x => x.elim0, fun x => x.elim0,
    fun x => x.elim0, fun x => x.elim0⟩
  set k := Nat.findGreatest Q M
  have hk : Q k := Nat.findGreatest_spec (Nat.zero_le M) hQ0
  have hkM : k ≤ M := Nat.findGreatest_le M
  have hkM' : k < M := lt_of_le_of_ne hkM (fun h => hQ (h ▸ hk))
  have hk1 : ¬ Q (k + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hkM'
  obtain ⟨u, v, hm⟩ := hk
  set K := univ.image u ∪ univ.image v
  have hK : K.card ≤ 2 * M := by
    have : K.card ≤ (univ.image u).card + (univ.image v).card := card_union_le _ _
    have h1 : (univ.image u).card ≤ k := card_image_le.trans (by simp)
    have h2 : (univ.image v).card ≤ k := card_image_le.trans (by simp)
    omega
  have hcov : ∀ i j, i ≠ j → a i j + a j i ≠ 0 → i ∈ K ∨ j ∈ K := by
    intro i j hij ha
    by_contra hc
    push Not at hc
    exact hk1 ⟨_, _, IsMatch.cons a u v hm i j hij hc.1 hc.2 ha⟩
  have hJ1 : h0 ≤ (T0 \ K).card := by
    have := le_card_sdiff K T0
    omega
  obtain ⟨J, hJs, hJc⟩ := exists_subset_card_eq hJ1
  have hJT : ∀ j ∈ J, j ∈ T0 := fun j hj => (mem_sdiff.mp (hJs hj)).1
  have hJK : ∀ j ∈ J, j ∉ K := fun j hj => (mem_sdiff.mp (hJs hj)).2
  have hJ : ∀ i ∈ J, ∀ k ∈ J, i ≠ k → a i k + a k i = 0 := by
    intro i hi k hk hik
    by_contra hc
    rcases hcov i k hik hc with h | h
    · exact hJK i hi h
    · exact hJK k hk h
  have hmq1 : 2 ^ J.card * (∑ ξ : I → Bool, if qv c b a ξ = l then (1:ℝ) else 0) ≤
      (J.card.choose (J.card / 2) : ℝ) * 2 ^ Fintype.card I := by
    rw [sum_ov]
    calc (∑ ξ : I → Bool, ∑ S ∈ J.powerset, if qv c b a (ov ξ J S) = l then (1:ℝ) else 0)
        ≤ ∑ _ξ : I → Bool, (J.card.choose (J.card / 2) : ℝ) := by
          apply sum_le_sum
          intro ξ _
          rw [sum_boole]
          set w : I → ℝ := fun j => qv c b a (Function.update (ov ξ J ∅) j true) -
            qv c b a (Function.update (ov ξ J ∅) j false)
          have hfc : (J.powerset.filter fun S => qv c b a (ov ξ J S) = l) =
              (J.powerset.filter fun S => ∑ j ∈ S, w j = l - qv c b a (ov ξ J ∅)) := by
            apply filter_congr
            intro S hS
            rw [qv_lin_on c b a J hJ ξ S (mem_powerset.mp hS)]
            constructor <;> intro h <;> linarith
          rw [hfc]
          exact_mod_cast level_card w J (fun j hj => sub_ne_zero.mpr (hΔ j (hJT j hj) _)) _
      _ = (J.card.choose (J.card / 2) : ℝ) * 2 ^ Fintype.card I := by
          simp [sum_const, card_univ]; ring
  have hLO := hh0 J.card (by omega)
  rw [div_le_iff₀ (by positivity)] at hLO
  have h2 : (0:ℝ) < 2 ^ J.card := by positivity
  have hS0 : 0 ≤ ∑ ξ : I → Bool, if qv c b a ξ = l then (1:ℝ) else 0 :=
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have h2N : (0:ℝ) < 2 ^ Fintype.card I := by positivity
  nlinarith

end Comb2
section Slice
variable {V : Type} [Fintype V] [DecidableEq V]

lemma slice_fiber (k : ℕ) (W T : Finset V) (hTW : T ⊆ W) (hk : T.card ≤ k) :
    ((univ.powersetCard k).filter fun S => S ∩ W = T).card =
      (Fintype.card V - W.card).choose (k - T.card) := by
  rw [← card_univ, ← card_sdiff_of_subset (subset_univ W), ← card_powersetCard]
  apply card_nbij' (fun S => S \ W) (fun R => T ∪ R)
  · intro S hS
    simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard, subset_univ, true_and] at hS
    simp only [mem_coe, mem_powersetCard]
    refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
    have := card_sdiff_add_card_inter S W
    rw [hS.2] at this; omega
  · intro R hR
    simp only [mem_coe, mem_powersetCard] at hR
    have hRW : Disjoint R W := by
      rw [disjoint_left]; intro x hx hxW
      have := hR.1 hx; simp at this; exact this hxW
    have hd : Disjoint T R := by
      rw [disjoint_left]; intro x hxT hxR
      exact disjoint_left.mp hRW hxR (hTW hxT)
    simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard, subset_univ, true_and]
    refine ⟨by rw [card_union_of_disjoint hd]; omega, ?_⟩
    ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hx | hx, hxW⟩
      · exact hx
      · exact absurd hxW (disjoint_left.mp hRW hx)
    · intro hx; exact ⟨Or.inl hx, hTW hx⟩
  · intro S hS
    simp only [coe_filter, Set.mem_setOf_eq] at hS
    rw [← hS.2]
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · intro R hR
    simp only [mem_coe, mem_powersetCard] at hR
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hx | hx, hxW⟩
      · exact absurd (hTW hx) hxW
      · exact hx
    · intro hx
      refine ⟨Or.inr hx, fun hxW => ?_⟩
      have := hR.1 hx; simp at this; exact this hxW

lemma slice_fiber_zero (k : ℕ) (W T : Finset V) (hk : k < T.card) :
    ((univ.powersetCard k).filter fun S => S ∩ W = T).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro S hS h
  have h1 := card_le_card (show T ⊆ S from h ▸ inter_subset_left)
  rw [(mem_powersetCard.mp hS).2] at h1
  omega

end Slice

def IncreasingSteps {V : Type} [DecidableEq V] (f : Finset V → ℝ) : Prop :=
  ∀ ⦃s t : Finset V⦄, s ⊆ t → ∀ x, x ∉ t →
    f (insert x s) - f s ≤ f (insert x t) - f t

noncomputable def mass {V : Type} (p : ℝ) (s t : Finset V) : ℝ :=
  p ^ t.card * (1-p) ^ (s.card - t.card)

theorem splitMass {V : Type} [DecidableEq V] (s : Finset V) (x : V) (hx : x ∉ s)
    (p : ℝ) (g : Finset V → ℝ) :
    ∑ u ∈ (insert x s).powerset, g u * mass p (insert x s) u =
    (1-p) * (∑ u ∈ s.powerset, g u * mass p s u) +
    p * (∑ u ∈ s.powerset, g (insert x u) * mass p s u) := by
  have hn : ∀ u ∈ s.powerset, x ∉ u :=
    fun u hu h => hx (mem_powerset.mp hu h)
  have hd : Disjoint s.powerset (s.powerset.image (insert x)) := by
    apply disjoint_left.mpr
    intro u hu hu'
    obtain ⟨v, _, rfl⟩ := mem_image.mp hu'
    exact hn _ hu (mem_insert_self _ _)
  have hi : Set.InjOn (insert x) (↑s.powerset : Set (Finset V)) := by
    intro u hu v hv h
    simpa [erase_insert (hn u hu), erase_insert (hn v hv)] using congrArg (·.erase x) h
  rw [powerset_insert, sum_union hd, sum_image hi, mul_sum, mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro u hu
    have h := card_le_card (mem_powerset.mp hu)
    unfold mass
    rw [card_insert_of_notMem hx, show s.card + 1 - u.card = s.card - u.card + 1 by omega, pow_succ]
    ring
  · apply sum_congr rfl
    intro u hu
    unfold mass
    rw [card_insert_of_notMem hx, card_insert_of_notMem (hn _ hu), Nat.add_sub_add_right, pow_succ]
    ring

theorem poisson {V : Type} [DecidableEq V] (s : Finset V) (p b : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ b)
    (hbin : ∀ d : ℕ, 0 < d → (d : ℝ) * p * (1-p) ^ (d-1) ≤ b)
    (f : Finset V → ℝ) (hf : IncreasingSteps f) (hzero : f ∅ = 0)
    (l t : ℝ) (ht : 0 ≤ t) (hl : 3 ^ s.card * t < l) :
    ∑ u ∈ s.powerset.filter (fun u => |f u - l| ≤ t), mass p s u ≤ b := by
  induction s using Finset.strongInductionOn generalizing f l with
  | _ s ih =>
    have htl : t < l := lt_of_le_of_lt (le_mul_of_one_le_left ht
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))) hl
    by_cases h : ∃ x ∈ s, f {x} ≤ (l+t)/2
    · obtain ⟨x, hx, hs⟩ := h
      let r := s.erase x
      have hr : r ⊂ s := erase_ssubset hx
      have hn : x ∉ r := notMem_erase _ _
      have he : insert x r = s := insert_erase hx
      have hl' : 3 ^ r.card * t < l - f {x} := by
        rw [← he, card_insert_of_notMem hn, pow_succ] at hl
        have hm := le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := r.card))
        linarith
      let g := fun u => f (insert x u) - f {x}
      have hg : IncreasingSteps g := by
        intro u v huv y hy
        by_cases hyx : y = x
        · subst y
          simp [g]
        · have hi := hf (insert_subset_insert x huv) y (by simp [hy, hyx])
          simp only [g, insert_comm x y]
          linarith
      have h₀ := ih r hr f hf hzero l (by
        rw [← he, card_insert_of_notMem hn, pow_succ] at hl
        linarith [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) r.card) ht] : 3 ^ r.card * t < l)
      have h₁ := ih r hr g hg (by simp [g]) (l - f {x}) hl'
      rw [← he, sum_filter]
      let w := fun u => if |f u - l| ≤ t then (1 : ℝ) else 0
      have hw : ∀ u (v : ℝ), (if |f u - l| ≤ t then v else 0) = w u * v := by
        intro u v
        by_cases h' : |f u - l| ≤ t <;> simp [w, h']
      simp only [hw]
      rw [splitMass r x hn p w]
      rw [sum_filter] at h₀ h₁
      simp only [hw] at h₀
      have hh : ∑ u ∈ r.powerset, w (insert x u) * mass p r u ≤ b := by
        convert h₁ using 1
        apply sum_congr rfl
        intro u _
        rw [← hw]
        simp only [g, sub_sub_sub_cancel_right]
      calc
        _ ≤ (1-p) * b + p * b := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp'))
          (mul_le_mul_of_nonneg_left hh hp)
        _ = b := by ring
    · push Not at h
      let a := s.image fun x => ({x} : Finset V)
      have ha : s.powerset.filter (fun u => |f u - l| ≤ t) ⊆ a := by
        intro u hu
        obtain ⟨hu, hv⟩ := mem_filter.mp hu
        have hsub := mem_powerset.mp hu
        have hlim := abs_le.mp hv
        have hn : u.Nonempty := by
          by_contra he
          rw [not_nonempty_iff_eq_empty.mp he, hzero] at hlim
          linarith
        obtain ⟨x, hx⟩ := hn
        by_cases hs : u = {x}
        · exact mem_image.mpr ⟨x, hsub hx, hs.symm⟩
        · have hi : ∃ y ∈ u, y ≠ x := by
            by_contra he
            push Not at he
            exact hs (eq_singleton_iff_unique_mem.mpr ⟨hx, he⟩)
          obtain ⟨y, hy, hyx⟩ := hi
          have hm : ∀ v ⊆ s, 0 ≤ f v := by
            intro v
            induction v using Finset.induction_on with
            | empty => simp [hzero]
            | @insert z v hz ihv =>
              intro hv
              have hstep := hf (empty_subset v) z hz
              have hb' := h z (hv (mem_insert_self _ _))
              have hnon := ihv (subset_trans (subset_insert _ _) hv)
              rw [insert_empty_eq, hzero] at hstep
              linarith
          have hx' := hf (empty_subset (u.erase x)) x (notMem_erase _ _)
          have hy' := hf (empty_subset ((u.erase x).erase y)) y (notMem_erase _ _)
          rw [insert_empty_eq, hzero, insert_erase hx] at hx'
          rw [insert_empty_eq, hzero, insert_erase (mem_erase.mpr ⟨hyx, hy⟩)] at hy'
          have hnon := hm ((u.erase x).erase y)
            (subset_trans (erase_subset _ _) (subset_trans (erase_subset _ _) hsub))
          linarith [h x (hsub hx), h y (hsub hy)]
      apply le_trans (sum_le_sum_of_subset_of_nonneg ha (fun u _ _ => by
        unfold mass
        exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)))
      by_cases hs : s.Nonempty
      · rw [show a = s.image (fun x => ({x} : Finset V)) from rfl,
          sum_image (fun x _ y _ he => singleton_injective he)]
        simp only [mass, card_singleton, pow_one, sum_const, nsmul_eq_mul]
        rw [← mul_assoc]
        exact hbin _ (card_pos.mpr hs)
      · simp [a, not_nonempty_iff_eq_empty.mp hs, hb]

section Slice2
variable {V : Type} [Fintype V] [DecidableEq V]

lemma choose_ratio (n k : ℕ) (hkn : k ≤ n) : ∀ w j : ℕ, j ≤ w → w < n → j ≤ k →
    ((n - w).choose (k - j) : ℝ) * ((n:ℝ) - w) ^ w ≤
      (n.choose k : ℝ) * (k:ℝ) ^ j * ((n:ℝ) - k) ^ (w - j) := by
  intro w
  induction w with
  | zero => intro j hj _ _; have : j = 0 := by omega
            subst this; simp
  | succ w ih =>
    intro j hj hw hjk
    obtain ⟨m, hm⟩ : ∃ m, n = w + 1 + m := ⟨n - (w + 1), by omega⟩
    have e1 : n - (w + 1) = m := by omega
    have e2 : n - w = m + 1 := by omega
    have c1 : (n:ℝ) - ((w + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
    have c2 : (n:ℝ) - (w : ℝ) = m + 1 := by rw [hm]; push_cast; ring
    have hnk : (0:ℝ) ≤ (n:ℝ) - k := by
      have : (k:ℝ) ≤ n := by exact_mod_cast hkn
      linarith
    rw [e1, c1]
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      have ih0 := ih 0 (Nat.zero_le _) (by omega) (Nat.zero_le _)
      rw [e2, c2] at ih0
      simp only [Nat.sub_zero, pow_zero, mul_one] at ih0 ⊢
      have hid : ((m.choose k : ℕ) : ℝ) * ((m:ℝ) + 1) = ((m+1).choose k : ℝ) * ((m + 1 - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_mul_succ_eq m k
      have hmk : ((m + 1 - k : ℕ) : ℝ) ≤ (n:ℝ) - k := by
        rcases le_or_gt k (m + 1) with h | h
        · rw [Nat.cast_sub h]; push_cast; rw [hm]; push_cast; linarith
        · rw [Nat.sub_eq_zero_of_le h.le]; simpa using hnk
      have hm0 : (0:ℝ) ≤ m := by positivity
      calc ((m.choose k : ℕ) : ℝ) * (m:ℝ) ^ (w + 1)
          ≤ ((m.choose k : ℕ) : ℝ) * ((m:ℝ) + 1) * (m:ℝ) ^ w := by
            rw [pow_succ]
            have : (m:ℝ) ^ w * m ≤ (m:ℝ) ^ w * (m + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            nlinarith [Nat.cast_nonneg (α := ℝ) (m.choose k)]
        _ = ((m+1).choose k : ℝ) * ((m + 1 - k : ℕ) : ℝ) * (m:ℝ) ^ w := by rw [hid]
        _ ≤ ((m+1).choose k : ℝ) * ((n:ℝ) - k) * ((m:ℝ) + 1) ^ w := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hmk (by positivity))
              (pow_le_pow_left₀ hm0 (by linarith) w) (by positivity)
              (mul_nonneg (by positivity) hnk)
        _ = (((m+1).choose k : ℝ) * ((m:ℝ) + 1) ^ w) * ((n:ℝ) - k) := by ring
        _ ≤ ((n.choose k : ℝ) * ((n:ℝ) - k) ^ w) * ((n:ℝ) - k) :=
            mul_le_mul_of_nonneg_right ih0 hnk
        _ = (n.choose k : ℝ) * ((n:ℝ) - k) ^ (w + 1) := by ring
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have ih1 := ih j' (by omega) (by omega) (by omega)
      rw [e2, c2] at ih1
      have hid : ((m:ℝ) + 1) * ((m.choose (k - (j' + 1)) : ℕ) : ℝ) =
          ((m + 1).choose (k - j') : ℝ) * ((k - j' : ℕ) : ℝ) := by
        have := Nat.add_one_mul_choose_eq m (k - (j' + 1))
        rw [show k - (j' + 1) + 1 = k - j' by omega] at this
        exact_mod_cast this
      have hkj : ((k - j' : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k j'
      have hm0 : (0:ℝ) ≤ m := by positivity
      rw [show w + 1 - (j' + 1) = w - j' by omega]
      calc ((m.choose (k - (j' + 1)) : ℕ) : ℝ) * (m:ℝ) ^ (w + 1)
          ≤ ((m:ℝ) + 1) * ((m.choose (k - (j' + 1)) : ℕ) : ℝ) * (m:ℝ) ^ w := by
            rw [pow_succ]
            have : (m:ℝ) ^ w * m ≤ (m:ℝ) ^ w * (m + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            nlinarith [Nat.cast_nonneg (α := ℝ) (m.choose (k - (j' + 1)))]
        _ = ((m + 1).choose (k - j') : ℝ) * ((k - j' : ℕ) : ℝ) * (m:ℝ) ^ w := by rw [hid]
        _ ≤ ((m + 1).choose (k - j') : ℝ) * k * ((m:ℝ) + 1) ^ w := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hkj (by positivity))
              (pow_le_pow_left₀ hm0 (by linarith) w) (by positivity) (by positivity)
        _ = (((m + 1).choose (k - j') : ℝ) * ((m:ℝ) + 1) ^ w) * k := by ring
        _ ≤ ((n.choose k : ℝ) * (k:ℝ) ^ j' * ((n:ℝ) - k) ^ (w - j')) * k :=
            mul_le_mul_of_nonneg_right ih1 (by positivity)
        _ = (n.choose k : ℝ) * (k:ℝ) ^ (j' + 1) * ((n:ℝ) - k) ^ (w - j') := by ring

/-- Comparison of the slice with the product measure on a fixed set. -/
theorem slice_le_prod (k : ℕ) (W : Finset V) (hk : k ≤ Fintype.card V)
    (hW : W.card < Fintype.card V) (𝒯 : Finset (Finset V)) (h𝒯 : 𝒯 ⊆ W.powerset) :
    (((univ.powersetCard k).filter fun S => S ∩ W ∈ 𝒯).card : ℝ) *
        (((Fintype.card V : ℝ) - W.card) / Fintype.card V) ^ W.card ≤
      ((Fintype.card V).choose k : ℝ) *
        ∑ T ∈ 𝒯, mass ((k:ℝ) / Fintype.card V) W T := by
  set n := Fintype.card V
  have hn : (0:ℝ) < n := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hW
    exact_mod_cast this
  rw [card_eq_sum_card_fiberwise (s := (univ.powersetCard k).filter fun S => S ∩ W ∈ 𝒯)
    (f := fun S => S ∩ W) (t := 𝒯) (fun S hS => (mem_filter.mp (mem_coe.mp hS)).2)]
  push_cast
  rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro T hT
  have hTW : T ⊆ W := mem_powerset.mp (h𝒯 hT)
  have hfib : ((univ.powersetCard k).filter fun S => S ∩ W ∈ 𝒯).filter (fun S => S ∩ W = T) =
      (univ.powersetCard k).filter fun S => S ∩ W = T := by
    rw [filter_filter]
    apply filter_congr
    intro S _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hT, h⟩
  rw [hfib]
  have hm : 0 ≤ mass ((k:ℝ) / n) W T := by
    unfold mass
    apply mul_nonneg (pow_nonneg (by positivity) _)
    apply pow_nonneg
    rw [sub_nonneg, div_le_one hn]; exact_mod_cast hk
  rcases le_or_gt T.card k with hTk | hTk
  · rw [slice_fiber k W T hTW hTk]
    have key := choose_ratio n k hk W.card T.card (card_le_card hTW) hW hTk
    unfold mass
    have e : ((n:ℝ) - W.card) / n = ((n:ℝ) - W.card) * (1 / n) := by ring
    rw [div_pow, div_pow]
    rw [show (1:ℝ) - (k:ℝ) / n = ((n:ℝ) - k) / n by field_simp, div_pow]
    have hw : W.card = T.card + (W.card - T.card) := by have := card_le_card hTW; omega
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hpw : (n:ℝ) ^ W.card = (n:ℝ) ^ T.card * (n:ℝ) ^ (W.card - T.card) := by
      rw [← pow_add, ← hw]
    calc ((n - W.card).choose (k - T.card) : ℝ) * ((n:ℝ) - W.card) ^ W.card
        ≤ (n.choose k : ℝ) * (k:ℝ) ^ T.card * ((n:ℝ) - k) ^ (W.card - T.card) := key
      _ = _ := by
        rw [hpw]
        have eq : ∀ (C K Mm a b : ℝ), a ≠ 0 → b ≠ 0 → C * K * Mm = C * (K / a * (Mm / b)) * (a * b) := by
          intros; field_simp
        exact eq _ _ _ _ _ (by positivity) (by positivity)
  · rw [slice_fiber_zero k W T hTk]
    simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) hm

lemma ratio_ge (n w : ℕ) (hn : 0 < n) (hw : w ≤ n) : 1 - (w:ℝ) ^ 2 / n ≤ (((n:ℝ) - w) / n) ^ w := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : ((n:ℝ) - w) / n = 1 + (-(w:ℝ) / n) := by field_simp; ring
  have h2 : (-2:ℝ) ≤ -(w:ℝ) / n := by
      rw [le_div_iff₀ hn']
      have : (w:ℝ) ≤ n := by exact_mod_cast hw
      linarith
  rw [e]
  have := one_add_mul_le_pow h2 w
  calc 1 - (w:ℝ) ^ 2 / n = 1 + w * (-(w:ℝ) / n) := by ring
    _ ≤ _ := this

end Slice2
section Hyp
variable {V : Type} [Fintype V] [DecidableEq V]

lemma cnt1 (k : ℕ) (x : V) :
    (((univ.powersetCard k).filter fun S : Finset V => x ∈ S).card : ℝ) * Fintype.card V =
      ((Fintype.card V).choose k : ℝ) * k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : ((univ.powersetCard 0).filter fun S : Finset V => x ∈ S) = ∅ := by
      rw [filter_eq_empty_iff]; intro S hS hx
      rw [mem_powersetCard] at hS; rw [card_eq_zero.mp hS.2] at hx; simp at hx
    simp [this]
  · have hf : ((univ.powersetCard k).filter fun S : Finset V => x ∈ S) =
        (univ.powersetCard k).filter fun S => S ∩ {x} = {x} := by
      apply filter_congr; intro S _
      constructor
      · intro h; exact inter_singleton_of_mem h
      · intro h; have : x ∈ S ∩ {x} := by rw [h]; simp
        exact (mem_inter.mp this).1
    rw [hf, slice_fiber k {x} {x} subset_rfl (by simp; omega)]
    simp only [card_singleton]
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    have := Nat.add_one_mul_choose_eq (Fintype.card V - 1) (k - 1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] at this
    have h' : ((Fintype.card V : ℕ) : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) =
        ((Fintype.card V).choose k : ℝ) * k := by exact_mod_cast this
    linarith

lemma cnt2 (k : ℕ) (x y : V) (hxy : x ≠ y) :
    (((univ.powersetCard k).filter fun S : Finset V => x ∈ S ∧ y ∈ S).card : ℝ) *
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) =
      ((Fintype.card V).choose k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) := by
  rcases lt_or_ge k 2 with hk | hk
  · have : ((univ.powersetCard k).filter fun S : Finset V => x ∈ S ∧ y ∈ S) = ∅ := by
      rw [filter_eq_empty_iff]; intro S hS hx
      rw [mem_powersetCard] at hS
      have : ({x, y} : Finset V) ⊆ S := by
        intro z hz; simp at hz; rcases hz with rfl | rfl; exact hx.1; exact hx.2
      have := card_le_card this
      rw [card_pair hxy] at this; omega
    rw [this]
    interval_cases k <;> simp
  · have hf : ((univ.powersetCard k).filter fun S : Finset V => x ∈ S ∧ y ∈ S) =
        (univ.powersetCard k).filter fun S => S ∩ {x, y} = {x, y} := by
      apply filter_congr; intro S _
      constructor
      · intro h; ext z; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · exact fun h' => h'.2
        · rintro (rfl | rfl); exact ⟨h.1, Or.inl rfl⟩; exact ⟨h.2, Or.inr rfl⟩
      · intro h
        have h1 : x ∈ S ∩ {x, y} := by rw [h]; simp
        have h2 : y ∈ S ∩ {x, y} := by rw [h]; simp
        exact ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩
    rw [hf, slice_fiber k {x, y} {x, y} subset_rfl (by rw [card_pair hxy]; exact hk)]
    rw [card_pair hxy]
    have hn : 2 ≤ Fintype.card V := by
      have := card_le_univ ({x, y} : Finset V); rw [card_pair hxy] at this; exact this
    set n := Fintype.card V
    have i1 := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at i1
    have i2 := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at i2
    have r1 : ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ) =
        ((n - 1).choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast i1
    have r2 : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (n.choose k : ℝ) * k := by exact_mod_cast i2
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at r1
    rw [Nat.cast_sub (by omega : 1 ≤ k)] at r1
    push_cast at r1
    have e : ((n - 2).choose (k - 2) : ℝ) * ((n:ℝ) * ((n:ℝ) - 1)) =
        (n:ℝ) * (((n:ℝ) - 1) * ((n - 2).choose (k - 2) : ℝ)) := by ring
    rw [e, r1]
    calc (n:ℝ) * (((n - 1).choose (k - 1) : ℝ) * ((k:ℝ) - 1)) =
        ((n:ℝ) * ((n - 1).choose (k - 1) : ℝ)) * ((k:ℝ) - 1) := by ring
      _ = _ := by rw [r2]; ring

theorem hyp_var (k : ℕ) (hk : k ≤ Fintype.card V) (T : Finset V) :
    ∑ S ∈ univ.powersetCard k, (((S ∩ T).card : ℝ) -
      (k : ℝ) * T.card / Fintype.card V) ^ 2 ≤
      ((Fintype.card V).choose k : ℝ) * ((k : ℝ) * T.card / Fintype.card V) := by
  set n := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · have : k = 0 := by omega
    subst this; simp
  have hn : (0:ℝ) < n := by exact_mod_cast hnpos
  set t := T.card
  set p : ℝ := (k:ℝ) / n
  have hX : ∀ S : Finset V, ((S ∩ T).card : ℝ) = ∑ x ∈ T, if x ∈ S then (1:ℝ) else 0 := by
    intro S
    rw [sum_boole, inter_comm]; congr 2
  have hsum1 : ∑ S ∈ univ.powersetCard k, ((S ∩ T).card : ℝ) = t * (n.choose k : ℝ) * p := by
    simp_rw [hX]
    rw [sum_comm]
    have : ∀ x ∈ T, ∑ S ∈ univ.powersetCard k, (if x ∈ S then (1:ℝ) else 0) =
        (n.choose k : ℝ) * p := by
      intro x _
      rw [sum_boole]
      have := cnt1 k x
      simp only [p]
      field_simp
      linarith
    rw [sum_congr rfl this]; simp [t]; ring
  have hsum2 : ∑ S ∈ univ.powersetCard k, ((S ∩ T).card : ℝ) ^ 2 ≤
      t * (n.choose k : ℝ) * p + (t:ℝ) * ((t:ℝ) - 1) * ((n.choose k : ℝ) * p ^ 2) := by
    have hpair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        (((univ.powersetCard k).filter fun S : Finset V => x ∈ S ∧ y ∈ S).card : ℝ) ≤
          (n.choose k : ℝ) * p ^ 2 := by
      intro x _ y _ hxy
      have h2 := cnt2 k x y hxy
      have hn2 : 2 ≤ n := by
        have := card_le_univ ({x, y} : Finset V); rw [card_pair hxy] at this; exact this
      have hn2' : (2:ℝ) ≤ n := by exact_mod_cast hn2
      have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk
      set c := (((univ.powersetCard k).filter fun S : Finset V => x ∈ S ∧ y ∈ S).card : ℝ)
      have hC : (0:ℝ) ≤ n.choose k := by positivity
      have hk0 : (0:ℝ) ≤ k := by positivity
      have hnn : (0:ℝ) < (n:ℝ) * ((n:ℝ) - 1) := by nlinarith
      have h3 : c * (n:ℝ) ^ 2 * ((n:ℝ) * ((n:ℝ) - 1)) ≤
          (n.choose k : ℝ) * (k:ℝ) ^ 2 * ((n:ℝ) * ((n:ℝ) - 1)) := by
        have e : c * (n:ℝ) ^ 2 * ((n:ℝ) * ((n:ℝ) - 1)) =
            (n.choose k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) * (n:ℝ) ^ 2 := by
          rw [← h2]; ring
        rw [e]
        have : (k : ℝ) * ((k : ℝ) - 1) * (n:ℝ) ^ 2 ≤ (k:ℝ) ^ 2 * ((n:ℝ) * ((n:ℝ) - 1)) := by
          nlinarith [mul_nonneg hk0 hn.le]
        nlinarith
      have h4 := le_of_mul_le_mul_right h3 hnn
      simp only [p, div_pow]
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
    have hsq : ∀ S : Finset V, ((S ∩ T).card : ℝ) ^ 2 =
        ∑ x ∈ T, ∑ y ∈ T, if x ∈ S ∧ y ∈ S then (1:ℝ) else 0 := by
      intro S
      rw [hX, sq, sum_mul_sum]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
      by_cases h1 : x ∈ S <;> by_cases h2 : y ∈ S <;> simp [h1, h2]
    simp_rw [hsq]
    rw [sum_comm]
    simp_rw [fun x => sum_comm (s := univ.powersetCard k) (t := T)
      (f := fun S y => if x ∈ S ∧ y ∈ S then (1:ℝ) else 0)]
    simp_rw [sum_boole]
    calc ∑ x ∈ T, ∑ y ∈ T,
          (((univ.powersetCard k).filter fun S : Finset V => x ∈ S ∧ y ∈ S).card : ℝ)
        ≤ ∑ x ∈ T, ((n.choose k : ℝ) * p + ((t:ℝ) - 1) * ((n.choose k : ℝ) * p ^ 2)) := by
          apply sum_le_sum
          intro x hx
          rw [← add_sum_erase T _ hx]
          have hxx : (((univ.powersetCard k).filter fun S : Finset V => x ∈ S ∧ x ∈ S).card : ℝ) =
              (n.choose k : ℝ) * p := by
            simp only [and_self]
            have := cnt1 k x
            simp only [p]; field_simp; linarith
          rw [hxx]
          have hle : ∑ y ∈ T.erase x,
              (((univ.powersetCard k).filter fun S : Finset V => x ∈ S ∧ y ∈ S).card : ℝ) ≤
              ∑ y ∈ T.erase x, (n.choose k : ℝ) * p ^ 2 :=
            sum_le_sum fun y hy => hpair x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
          rw [sum_const, card_erase_of_mem hx, nsmul_eq_mul] at hle
          have : ((t - 1 : ℕ) : ℝ) = (t:ℝ) - 1 := by
            rw [Nat.cast_sub (card_pos.mpr ⟨x, hx⟩)]; simp [t]
          rw [this] at hle
          linarith
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hcard : ((univ.powersetCard k : Finset (Finset V)).card : ℝ) = n.choose k := by
    rw [card_powersetCard, card_univ]
  have expand : ∑ S ∈ univ.powersetCard k, (((S ∩ T).card : ℝ) - (k : ℝ) * t / n) ^ 2 =
      ∑ S ∈ univ.powersetCard k, ((S ∩ T).card : ℝ) ^ 2 -
        2 * (p * t) * ∑ S ∈ univ.powersetCard k, ((S ∩ T).card : ℝ) +
        (n.choose k : ℝ) * (p * t) ^ 2 := by
    have e : (k : ℝ) * t / n = p * t := by simp only [p]; ring
    rw [e]
    have h' : ∀ S : Finset V, (((S ∩ T).card : ℝ) - p * t) ^ 2 =
        ((S ∩ T).card : ℝ) ^ 2 - 2 * (p * t) * ((S ∩ T).card : ℝ) + (p * t) ^ 2 := by
      intro; ring
    simp only [h']
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard]
  rw [expand, hsum1]
  have hp0 : 0 ≤ p := by positivity
  have hC : (0:ℝ) ≤ n.choose k := by positivity
  have e2 : (k : ℝ) * t / n = p * t := by simp only [p]; ring
  rw [e2]
  nlinarith [mul_nonneg (mul_nonneg hC (sq_nonneg p)) (Nat.cast_nonneg (α := ℝ) t)]

end Hyp

section Blocks
variable {V : Type} [DecidableEq V]

lemma mass_total (p : ℝ) (W : Finset V) : ∑ T ∈ W.powerset, mass p W T = 1 := by
  unfold mass
  rw [Finset.sum_pow_mul_eq_add_pow]; simp

lemma mass_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (W T : Finset V) : 0 ≤ mass p W T := by
  unfold mass; exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

lemma sum_powerset_union (A B : Finset V) (h : Disjoint A B) (F : Finset V → ℝ) :
    ∑ T ∈ (A ∪ B).powerset, F T = ∑ X ∈ A.powerset, ∑ Y ∈ B.powerset, F (X ∪ Y) := by
  rw [← sum_product']
  apply sum_nbij' (fun T => (T ∩ A, T ∩ B)) (fun q => q.1 ∪ q.2)
  · intro T _; simp [mem_product, inter_subset_right]
  · intro q hq
    simp only [mem_coe, mem_product, mem_powerset] at hq ⊢
    exact union_subset_union hq.1 hq.2
  · intro T hT
    simp only [mem_coe, mem_powerset] at hT
    rw [← inter_union_distrib_left, inter_eq_left.mpr hT]
  · intro q hq
    simp only [mem_coe, mem_product, mem_powerset] at hq
    have h1 : q.2 ∩ A = ∅ := by
      rw [← disjoint_iff_inter_eq_empty]; exact (h.mono_right hq.2).symm
    have h2 : q.1 ∩ B = ∅ := by
      rw [← disjoint_iff_inter_eq_empty]; exact h.mono_left hq.1
    ext x <;> simp only [union_inter_distrib_right, inter_eq_left.mpr hq.1, inter_eq_left.mpr hq.2,
      h1, h2, union_empty, empty_union]
  · intro T hT
    simp only [mem_coe, mem_powerset] at hT
    dsimp only
    rw [← inter_union_distrib_left, inter_eq_left.mpr hT]

lemma mass_union (p : ℝ) (A B X Y : Finset V) (h : Disjoint A B) (hX : X ⊆ A) (hY : Y ⊆ B) :
    mass p (A ∪ B) (X ∪ Y) = mass p A X * mass p B Y := by
  unfold mass
  rw [card_union_of_disjoint h, card_union_of_disjoint (h.mono hX hY)]
  have h1 := card_le_card hX
  have h2 := card_le_card hY
  rw [show A.card + B.card - (X.card + Y.card) = (A.card - X.card) + (B.card - Y.card) by omega,
    pow_add, pow_add]
  ring

theorem sum_mass_prod {κ : Type} [DecidableEq κ] (p : ℝ) (W : κ → Finset V)
    (φ : κ → Finset V → ℝ) : ∀ ι : Finset κ, (ι : Set κ).PairwiseDisjoint W →
    ∑ T ∈ (ι.biUnion W).powerset, mass p (ι.biUnion W) T * ∏ t ∈ ι, φ t (T ∩ W t) =
      ∏ t ∈ ι, ∑ X ∈ (W t).powerset, mass p (W t) X * φ t X := by
  intro ι
  induction ι using Finset.induction_on with
  | empty => intro _; simp [mass]
  | @insert t ι ht ih =>
    intro hd
    have hd' : (ι : Set κ).PairwiseDisjoint W := hd.subset (by simp)
    have hdis : Disjoint (W t) (ι.biUnion W) := by
      rw [disjoint_biUnion_right]
      intro s hs
      exact hd (by simp) (by simp [hs]) (by rintro rfl; exact ht hs)
    rw [biUnion_insert, sum_powerset_union _ _ hdis, prod_insert ht, ← ih hd', sum_mul]
    apply sum_congr rfl
    intro X hX
    rw [mul_sum]
    apply sum_congr rfl
    intro Y hY
    have hXW := mem_powerset.mp hX
    have hYW := mem_powerset.mp hY
    rw [mass_union p _ _ X Y hdis hXW hYW, prod_insert ht]
    have e1 : (X ∪ Y) ∩ W t = X := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hXW]
      have : Y ∩ W t = ∅ := by
        rw [← disjoint_iff_inter_eq_empty]; exact (hdis.mono_right hYW).symm
      rw [this, union_empty]
    have e2 : ∀ s ∈ ι, (X ∪ Y) ∩ W s = Y ∩ W s := by
      intro s hs
      rw [union_inter_distrib_right]
      have : X ∩ W s = ∅ := by
        rw [← disjoint_iff_inter_eq_empty]
        exact (hd (by simp) (by simp [hs]) (by rintro rfl; exact ht hs)).mono_left hXW
      rw [this, empty_union]
    rw [e1, prod_congr rfl (fun s hs => congrArg (φ s) (e2 s hs))]
    ring

theorem block_chernoff {κ : Type} [DecidableEq κ] (p θ q0 : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (ι : Finset κ) (W : κ → Finset V)
    (hd : (ι : Set κ).PairwiseDisjoint W) (good : κ → Finset V → Prop)
    [∀ t X, Decidable (good t X)]
    (hq : ∀ t ∈ ι, q0 ≤ ∑ X ∈ (W t).powerset.filter (good t), mass p (W t) X) (h : ℕ) :
    ∑ T ∈ (ι.biUnion W).powerset.filter
        (fun T => (ι.filter fun t => good t (T ∩ W t)).card < h), mass p (ι.biUnion W) T ≤
      (1 / θ) ^ h * (1 - (1 - θ) * q0) ^ ι.card := by
  set φ : κ → Finset V → ℝ := fun t X => if good t X then θ else 1
  have hprod : ∀ T : Finset V, ∏ t ∈ ι, φ t (T ∩ W t) =
      θ ^ (ι.filter fun t => good t (T ∩ W t)).card := by
    intro T
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  have hφ0 : ∀ T : Finset V, 0 ≤ ∏ t ∈ ι, φ t (T ∩ W t) := fun T => by
    rw [hprod]; positivity
  have key := sum_mass_prod p W φ ι hd
  have hbound : ∀ t ∈ ι, ∑ X ∈ (W t).powerset, mass p (W t) X * φ t X ≤ 1 - (1 - θ) * q0 := by
    intro t ht
    have e : ∑ X ∈ (W t).powerset, mass p (W t) X * φ t X =
        ∑ X ∈ (W t).powerset, mass p (W t) X -
          (1 - θ) * ∑ X ∈ (W t).powerset.filter (good t), mass p (W t) X := by
      rw [sum_filter, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro X _
      simp only [φ]
      split_ifs <;> ring
    rw [mass_total] at e
    rw [e]
    have := hq t ht
    nlinarith
  have hnn : ∀ t ∈ ι, 0 ≤ ∑ X ∈ (W t).powerset, mass p (W t) X * φ t X := fun t _ =>
    sum_nonneg fun X _ => mul_nonneg (mass_nonneg p hp0 hp1 _ _) (by simp only [φ]; split_ifs <;> linarith)
  have hP : ∏ t ∈ ι, ∑ X ∈ (W t).powerset, mass p (W t) X * φ t X ≤
      (1 - (1 - θ) * q0) ^ ι.card := by
    rw [← prod_const]
    exact prod_le_prod hnn hbound
  have hlow : ∀ T ∈ (ι.biUnion W).powerset.filter
      (fun T => (ι.filter fun t => good t (T ∩ W t)).card < h),
      mass p (ι.biUnion W) T ≤ (1 / θ) ^ h * (mass p (ι.biUnion W) T * ∏ t ∈ ι, φ t (T ∩ W t)) := by
    intro T hT
    have hc := (mem_filter.mp hT).2
    rw [hprod]
    have : θ ^ h ≤ θ ^ (ι.filter fun t => good t (T ∩ W t)).card :=
      pow_le_pow_of_le_one hθ0.le hθ1 hc.le
    have hm := mass_nonneg p hp0 hp1 (ι.biUnion W) T
    have hθh : (1 / θ) ^ h * θ ^ h = 1 := by rw [← mul_pow]; field_simp; simp
    calc mass p (ι.biUnion W) T = (1 / θ) ^ h * (mass p (ι.biUnion W) T * θ ^ h) := by
          rw [mul_left_comm, hθh, mul_one]
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ T ∈ (ι.biUnion W).powerset.filter
        (fun T => (ι.filter fun t => good t (T ∩ W t)).card < h),
        (1 / θ) ^ h * (mass p (ι.biUnion W) T * ∏ t ∈ ι, φ t (T ∩ W t)) := sum_le_sum hlow
    _ ≤ ∑ T ∈ (ι.biUnion W).powerset,
        (1 / θ) ^ h * (mass p (ι.biUnion W) T * ∏ t ∈ ι, φ t (T ∩ W t)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun T _ _ =>
          mul_nonneg (by positivity) (mul_nonneg (mass_nonneg p hp0 hp1 _ _) (hφ0 T)))
    _ = (1 / θ) ^ h * ∏ t ∈ ι, ∑ X ∈ (W t).powerset, mass p (W t) X * φ t X := by
        rw [← mul_sum, key]
    _ ≤ _ := by gcongr

end Blocks
section Swap
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def enc (u z : I → V) : I × Bool → V := fun q => if q.2 then z q.1 else u q.1

noncomputable def phi (u z : I → V) (ξ : I → Bool) (v : V) : V :=
  match Function.partialInv (enc u z) v with
  | some q => if ξ q.1 then enc u z (q.1, !q.2) else v
  | none => v

lemma phi_enc (u z : I → V) (he : Function.Injective (enc u z)) (ξ : I → Bool) (q : I × Bool) :
    phi u z ξ (enc u z q) = if ξ q.1 then enc u z (q.1, !q.2) else enc u z q := by
  have h : Function.partialInv (enc u z) (enc u z q) = some q :=
    (he.isPartialInv q _).mpr rfl
  unfold phi; rw [h]

lemma phi_out (u z : I → V) (ξ : I → Bool) (v : V) (hv : ∀ q, enc u z q ≠ v) :
    phi u z ξ v = v := by
  unfold phi
  have h : Function.partialInv (enc u z) v = none := by
    unfold Function.partialInv
    rw [dif_neg]; push_neg; exact hv
  rw [h]

lemma phi_phi (u z : I → V) (he : Function.Injective (enc u z)) (ξ : I → Bool) (v : V) :
    phi u z ξ (phi u z ξ v) = v := by
  by_cases hv : ∃ q, enc u z q = v
  · obtain ⟨q, rfl⟩ := hv
    rw [phi_enc u z he]
    by_cases hξ : ξ q.1
    · rw [if_pos hξ, phi_enc u z he]; simp [hξ]
    · rw [if_neg hξ, phi_enc u z he, if_neg hξ]
  · push_neg at hv
    rw [phi_out u z ξ v hv, phi_out u z ξ v hv]

noncomputable def swp (u z : I → V) (ξ : I → Bool) (S : Finset V) : Finset V :=
  univ.filter fun v => phi u z ξ v ∈ S

lemma mem_swp (u z : I → V) (ξ : I → Bool) (S : Finset V) (v : V) :
    v ∈ swp u z ξ S ↔ phi u z ξ v ∈ S := by simp [swp]

lemma swp_swp (u z : I → V) (he : Function.Injective (enc u z)) (ξ : I → Bool) (S : Finset V) :
    swp u z ξ (swp u z ξ S) = S := by
  ext v; rw [mem_swp, mem_swp, phi_phi u z he]

lemma card_swp (u z : I → V) (he : Function.Injective (enc u z)) (ξ : I → Bool) (S : Finset V) :
    (swp u z ξ S).card = S.card := by
  have : swp u z ξ S = S.image (phi u z ξ) := by
    ext v
    rw [mem_swp, mem_image]
    constructor
    · intro h; exact ⟨_, h, phi_phi u z he ξ v⟩
    · rintro ⟨w, hw, rfl⟩; rwa [phi_phi u z he]
  rw [this, card_image_of_injective]
  intro a b h
  rw [← phi_phi u z he ξ a, h, phi_phi u z he]

lemma sum_swp (u z : I → V) (he : Function.Injective (enc u z)) (ξ : I → Bool) (k : ℕ)
    (g : Finset V → ℝ) :
    ∑ S ∈ univ.powersetCard k, g (swp u z ξ S) = ∑ S ∈ univ.powersetCard k, g S := by
  apply sum_nbij' (swp u z ξ) (swp u z ξ)
  · intro S hS
    simp only [mem_coe, mem_powersetCard] at hS ⊢
    exact ⟨subset_univ _, by rw [card_swp u z he]; exact hS.2⟩
  · intro S hS
    simp only [mem_coe, mem_powersetCard] at hS ⊢
    exact ⟨subset_univ _, by rw [card_swp u z he]; exact hS.2⟩
  · intro S _; exact swp_swp u z he ξ S
  · intro S _; exact swp_swp u z he ξ S
  · intro S _; rfl

def mem (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

def beta (u z : I → V) (S : Finset V) (t : I) : ℝ := mem S (z t) - mem S (u t)

def cf (u z : I → V) (S : Finset V) (v : V) (t : I) : ℝ :=
  if v = u t then beta u z S t else if v = z t then -beta u z S t else 0

lemma enc_inj_u (u z : I → V) (he : Function.Injective (enc u z)) : Function.Injective u := by
  intro a b h
  have := @he (a, false) (b, false) (by simpa [enc] using h)
  simpa using this

lemma enc_inj_z (u z : I → V) (he : Function.Injective (enc u z)) : Function.Injective z := by
  intro a b h
  have := @he (a, true) (b, true) (by simpa [enc] using h)
  simpa using this

lemma enc_uz (u z : I → V) (he : Function.Injective (enc u z)) (s t : I) : u s ≠ z t := by
  intro h
  have := @he (s, false) (t, true) (by simpa [enc] using h)
  simp at this

lemma mem_swp_eq (u z : I → V) (he : Function.Injective (enc u z)) (ξ : I → Bool)
    (S : Finset V) (v : V) :
    mem (swp u z ξ S) v = mem S v + ∑ t, cf u z S v t * bv (ξ t) := by
  have hu := enc_inj_u u z he
  have hz := enc_inj_z u z he
  have huz := enc_uz u z he
  unfold mem
  simp only [mem_swp]
  by_cases hv : ∃ q, enc u z q = v
  · obtain ⟨⟨t0, b⟩, rfl⟩ := hv
    rw [phi_enc u z he]
    cases b <;> simp only [enc, Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.not_true]
    · have hs : ∀ t, cf u z S (u t0) t * bv (ξ t) =
          if t = t0 then beta u z S t0 * bv (ξ t0) else 0 := by
        intro t
        unfold cf
        by_cases ht : t = t0
        · subst ht; simp
        · rw [if_neg (fun h => ht (hu h).symm), if_neg (huz t0 t), if_neg ht, zero_mul]
      rw [sum_congr rfl (fun t _ => hs t), sum_ite_eq' univ t0, if_pos (mem_univ _)]
      simp only [enc, Bool.false_eq_true, if_false, Bool.not_false, if_true, beta, mem]
      cases ξ t0 <;> simp [bv]
    · have hs : ∀ t, cf u z S (z t0) t * bv (ξ t) =
          if t = t0 then -beta u z S t0 * bv (ξ t0) else 0 := by
        intro t
        unfold cf
        by_cases ht : t = t0
        · subst ht; simp [(huz t t).symm]
        · rw [if_neg (fun h => huz t t0 h.symm), if_neg (fun h => ht (hz h).symm), if_neg ht,
            zero_mul]
      rw [sum_congr rfl (fun t _ => hs t), sum_ite_eq' univ t0, if_pos (mem_univ _)]
      simp only [enc, Bool.not_true, if_true, Bool.false_eq_true, if_false, beta, mem]
      cases ξ t0 <;> simp [bv]
  · push_neg at hv
    rw [phi_out u z ξ v hv]
    have : ∀ t, cf u z S v t = 0 := by
      intro t
      unfold cf
      rw [if_neg (fun h => hv (t, false) (by simp [enc, h])),
        if_neg (fun h => hv (t, true) (by simp [enc, h]))]
    simp [this]

def ad (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℝ := if G.Adj a b then 1 else 0

noncomputable def er (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : ℝ :=
  ∑ a, ∑ b, ad G a b * mem T a * mem T b

lemma expand (A : V → V → ℝ) (α : V → ℝ) (c : V → I → ℝ) (x : I → ℝ) :
    ∑ a, ∑ b, A a b * (α a + ∑ s, c a s * x s) * (α b + ∑ t, c b t * x t) =
      (∑ a, ∑ b, A a b * α a * α b) +
      ∑ s, (∑ a, ∑ b, A a b * (c a s * α b + α a * c b s)) * x s +
      ∑ s, ∑ t, (∑ a, ∑ b, A a b * c a s * c b t) * x s * x t := by
  have h1 : ∀ a b, A a b * (α a + ∑ s, c a s * x s) * (α b + ∑ t, c b t * x t) =
      A a b * α a * α b + ∑ s, A a b * (c a s * α b + α a * c b s) * x s +
      ∑ s, ∑ t, A a b * c a s * c b t * x s * x t := by
    intro a b
    have e1 : ∑ s, A a b * (c a s * α b + α a * c b s) * x s =
        A a b * α b * ∑ s, c a s * x s + A a b * α a * ∑ s, c b s * x s := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro s _; ring
    have e2 : ∑ s, ∑ t, A a b * c a s * c b t * x s * x t =
        A a b * (∑ s, c a s * x s) * (∑ t, c b t * x t) := by
      rw [mul_assoc, sum_mul_sum, mul_sum]
      apply sum_congr rfl; intro s _
      rw [mul_sum]
      apply sum_congr rfl; intro t _; ring
    rw [e1, e2]; ring
  have L : ∀ F : V → V → I → ℝ, ∑ a, ∑ b, ∑ s, F a b s = ∑ s, ∑ a, ∑ b, F a b s := by
    intro F
    calc ∑ a, ∑ b, ∑ s, F a b s = ∑ a, ∑ s, ∑ b, F a b s := sum_congr rfl (fun a _ => sum_comm)
      _ = _ := sum_comm
  simp only [h1, sum_add_distrib]
  congr 1
  · congr 1
    rw [L]
    apply sum_congr rfl; intro s _
    rw [sum_mul]; apply sum_congr rfl; intro a _
    rw [sum_mul]
  · rw [L]
    apply sum_congr rfl; intro s _
    rw [L]
    apply sum_congr rfl; intro t _
    rw [sum_mul, sum_mul]; apply sum_congr rfl; intro a _
    rw [sum_mul, sum_mul]

end Swap
section Swap2
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

noncomputable def Qc (G : SimpleGraph V) [DecidableRel G.Adj] (u z : I → V) (S : Finset V)
    (s t : I) : ℝ := ∑ a, ∑ b, ad G a b * cf u z S a s * cf u z S b t

theorem er_swp (G : SimpleGraph V) [DecidableRel G.Adj] (u z : I → V)
    (he : Function.Injective (enc u z)) (S : Finset V) : ∃ c0 : ℝ, ∃ b0 : I → ℝ, ∀ ξ : I → Bool,
    er G (swp u z ξ S) = qv c0 b0 (Qc G u z S) ξ := by
  refine ⟨∑ a, ∑ b, ad G a b * mem S a * mem S b,
    fun s => ∑ a, ∑ b, ad G a b * (cf u z S a s * mem S b + mem S a * cf u z S b s), fun ξ => ?_⟩
  unfold er
  simp only [mem_swp_eq u z he]
  rw [expand]
  rfl

lemma sum_cf (u z : I → V) (he : Function.Injective (enc u z)) (S : Finset V) (s : I)
    (g : V → ℝ) : ∑ a, cf u z S a s * g a = beta u z S s * (g (u s) - g (z s)) := by
  rw [Fintype.sum_eq_add (u s) (z s) (enc_uz u z he s s)]
  · unfold cf
    rw [if_pos rfl, if_neg (enc_uz u z he s s).symm, if_pos rfl]; ring
  · intro c ⟨h1, h2⟩
    unfold cf; rw [if_neg h1, if_neg h2, zero_mul]

lemma Qc_eq (G : SimpleGraph V) [DecidableRel G.Adj] (u z : I → V)
    (he : Function.Injective (enc u z)) (S : Finset V) (s t : I) :
    Qc G u z S s t = beta u z S s * beta u z S t *
      (ad G (u s) (u t) - ad G (u s) (z t) - ad G (z s) (u t) + ad G (z s) (z t)) := by
  unfold Qc
  have h1 : ∀ a, ∑ b, ad G a b * cf u z S a s * cf u z S b t =
      cf u z S a s * (beta u z S t * (ad G a (u t) - ad G a (z t))) := by
    intro a
    rw [← sum_cf u z he S t (fun b => ad G a b)]
    rw [mul_sum]; apply sum_congr rfl; intro b _; ring
  simp only [h1]
  rw [sum_cf u z he S s (fun a => beta u z S t * (ad G a (u t) - ad G a (z t)))]
  ring

lemma ad_symm (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ad G a b = ad G b a := by
  unfold ad; simp only [G.adj_comm]

lemma Qc_mixed (G : SimpleGraph V) [DecidableRel G.Adj] (u z : I → V)
    (he : Function.Injective (enc u z)) (S : Finset V) (s t : I) :
    Qc G u z S s t + Qc G u z S t s = 2 * (beta u z S s * beta u z S t *
      (ad G (u s) (u t) - ad G (u s) (z t) - ad G (z s) (u t) + ad G (z s) (z t))) := by
  rw [Qc_eq G u z he, Qc_eq G u z he, ad_symm G (u t) (u s), ad_symm G (u t) (z s),
    ad_symm G (z t) (u s), ad_symm G (z t) (z s)]
  ring

theorem swap_count (u z : I → V) (he : Function.Injective (enc u z)) (k : ℕ)
    (X : Finset V → ℝ) (l : ℝ) :
    (2:ℝ) ^ Fintype.card I * ∑ S ∈ univ.powersetCard k, (if X S = l then (1:ℝ) else 0) =
      ∑ S ∈ univ.powersetCard k, ∑ ξ : I → Bool, if X (swp u z ξ S) = l then (1:ℝ) else 0 := by
  rw [sum_comm]
  have : ∀ ξ : I → Bool, ∑ S ∈ univ.powersetCard k, (if X (swp u z ξ S) = l then (1:ℝ) else 0) =
      ∑ S ∈ univ.powersetCard k, (if X S = l then (1:ℝ) else 0) :=
    fun ξ => sum_swp u z he ξ k (fun S => if X S = l then (1:ℝ) else 0)
  rw [sum_congr rfl (fun ξ _ => this ξ), sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast; ring

theorem swap_bound (u z : I → V) (he : Function.Injective (enc u z)) (k : ℕ)
    (X : Finset V → ℝ) (l δ : ℝ) (hδ : 0 ≤ δ) (good : Finset V → Prop) [DecidablePred good]
    (hg : ∀ S ∈ univ.powersetCard k, good S →
      ∑ ξ : I → Bool, (if X (swp u z ξ S) = l then (1:ℝ) else 0) ≤ δ * 2 ^ Fintype.card I) :
    ∑ S ∈ univ.powersetCard k, (if X S = l then (1:ℝ) else 0) ≤
      δ * (Fintype.card V).choose k + ((univ.powersetCard k).filter fun S => ¬ good S).card := by
  have h2 : (0:ℝ) < 2 ^ Fintype.card I := by positivity
  have hS : ∀ S ∈ univ.powersetCard k,
      ∑ ξ : I → Bool, (if X (swp u z ξ S) = l then (1:ℝ) else 0) ≤
        2 ^ Fintype.card I * (δ + if good S then 0 else 1) := by
    intro S hS
    by_cases h : good S
    · rw [if_pos h, add_zero, mul_comm]; exact hg S hS h
    · rw [if_neg h]
      calc _ ≤ ∑ ξ : I → Bool, (1:ℝ) := sum_le_sum (fun ξ _ => by split_ifs <;> norm_num)
        _ = 2 ^ Fintype.card I := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one]
          push_cast; ring
        _ ≤ _ := by nlinarith
  have key := swap_count u z he k X l
  have hsum := sum_le_sum hS
  rw [← key, ← mul_sum, sum_add_distrib, sum_const, card_powersetCard, card_univ,
    nsmul_eq_mul] at hsum
  have hb : ∑ S ∈ univ.powersetCard k, (if good S then (0:ℝ) else 1) =
      ((univ.powersetCard k).filter fun S => ¬ good S).card := by
    rw [card_filter]; push_cast
    apply sum_congr rfl; intro S _; split_ifs <;> simp
  rw [hb] at hsum
  have := le_of_mul_le_mul_left hsum h2
  linarith

end Swap2

section Conc
variable {V : Type} [Fintype V] [DecidableEq V]

theorem cheb (k : ℕ) (hk : k ≤ Fintype.card V) (T : Finset V) (d : ℝ) (hd : 0 < d) :
    (((univ.powersetCard k).filter fun S =>
        d ≤ |((S ∩ T).card : ℝ) - (k : ℝ) * T.card / Fintype.card V|).card : ℝ) * d ^ 2 ≤
      ((Fintype.card V).choose k : ℝ) * ((k : ℝ) * T.card / Fintype.card V) := by
  refine le_trans ?_ (hyp_var k hk T)
  rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun S =>
        d ≤ |((S ∩ T).card : ℝ) - (k : ℝ) * T.card / Fintype.card V|) _)
    (fun S _ _ => sq_nonneg _))
  apply sum_le_sum
  intro S hS
  have h := (mem_filter.mp hS).2
  push_cast
  rw [one_mul, ← sq_abs (((S ∩ T).card : ℝ) - _)]
  exact pow_le_pow_left₀ hd.le h 2

theorem slice_chernoff {κ : Type} [DecidableEq κ] (k : ℕ) (hk : k ≤ Fintype.card V)
    (ι : Finset κ) (W : κ → Finset V) (hd : (ι : Set κ).PairwiseDisjoint W)
    (hU : (ι.biUnion W).card < Fintype.card V) (good : κ → Finset V → Prop)
    [∀ t X, Decidable (good t X)] (q0 : ℝ)
    (hq : ∀ t ∈ ι, q0 ≤ ∑ X ∈ (W t).powerset.filter (good t),
      mass ((k:ℝ) / Fintype.card V) (W t) X) (h : ℕ) :
    (((univ.powersetCard k).filter fun S =>
        (ι.filter fun t => good t (S ∩ W t)).card < h).card : ℝ) *
      (((Fintype.card V : ℝ) - (ι.biUnion W).card) / Fintype.card V) ^ (ι.biUnion W).card ≤
      ((Fintype.card V).choose k : ℝ) * (2 ^ h * (1 - q0 / 2) ^ ι.card) := by
  set U := ι.biUnion W
  set 𝒯 := U.powerset.filter (fun T => (ι.filter fun t => good t (T ∩ W t)).card < h)
  have hsub : ∀ S : Finset V, ∀ t ∈ ι, (S ∩ U) ∩ W t = S ∩ W t := by
    intro S t ht
    rw [inter_assoc, inter_eq_right.mpr (subset_biUnion_of_mem W ht)]
  have hfil : ((univ.powersetCard k).filter fun S =>
        (ι.filter fun t => good t (S ∩ W t)).card < h) =
      (univ.powersetCard k).filter fun S => S ∩ U ∈ 𝒯 := by
    apply filter_congr
    intro S _
    simp only [𝒯, mem_filter, mem_powerset, inter_subset_right, true_and]
    rw [filter_congr (fun t ht => show good t (S ∩ U ∩ W t) ↔ good t (S ∩ W t) by rw [hsub S t ht])]
  rw [hfil]
  have hn : (0:ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := lt_of_le_of_lt (Nat.zero_le _) hU
    exact_mod_cast this
  have hp0 : (0:ℝ) ≤ (k:ℝ) / Fintype.card V := by positivity
  have hp1 : (k:ℝ) / Fintype.card V ≤ 1 := by
    rw [div_le_one hn]; exact_mod_cast hk
  refine le_trans (slice_le_prod k U hk hU 𝒯 (filter_subset _ _)) ?_
  gcongr
  have hc := block_chernoff ((k:ℝ) / Fintype.card V) (1/2) q0 hp0 hp1 (by norm_num) (by norm_num)
    ι W hd good hq h
  refine le_trans hc (le_of_eq ?_)
  norm_num
  ring_nf

end Conc

section ErAlg
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def nb (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (T : Finset V) : ℝ :=
  ∑ b, ad G v b * mem T b

lemma mem_nonneg (T : Finset V) (v : V) : 0 ≤ mem T v := by unfold mem; split_ifs <;> norm_num

lemma mem_le_one (T : Finset V) (v : V) : mem T v ≤ 1 := by unfold mem; split_ifs <;> norm_num

lemma ad_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : 0 ≤ ad G a b := by
  unfold ad; split_ifs <;> norm_num

lemma ad_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ad G a b ≤ 1 := by
  unfold ad; split_ifs <;> norm_num

lemma nb_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (T : Finset V) :
    0 ≤ nb G v T := sum_nonneg fun b _ => mul_nonneg (ad_nonneg G v b) (mem_nonneg T b)

lemma er_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : 0 ≤ er G T :=
  sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (ad_nonneg G a b) (mem_nonneg T a)) (mem_nonneg T b)

lemma mem_split (S Z : Finset V) (v : V) : mem S v = mem (S ∩ Z) v + mem (S \ Z) v := by
  unfold mem
  by_cases h1 : v ∈ S <;> by_cases h2 : v ∈ Z <;> simp [h1, h2]

lemma nb_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (T : Finset V) :
    nb G v T = ((T.filter fun b => G.Adj v b).card : ℝ) := by
  unfold nb ad mem
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, ← sum_subset (subset_univ T)]
  · apply sum_congr rfl; intro b hb; simp [hb]
  · intro b _ hb; simp [hb]

lemma er_split (G : SimpleGraph V) [DecidableRel G.Adj] (S Z : Finset V) :
    er G S = er G (S ∩ Z) + 2 * ∑ a, mem (S ∩ Z) a * nb G a (S \ Z) + er G (S \ Z) := by
  unfold er nb
  simp only [mem_split S Z]
  have h : ∀ a b, ad G a b * (mem (S ∩ Z) a + mem (S \ Z) a) * (mem (S ∩ Z) b + mem (S \ Z) b) =
      ad G a b * mem (S ∩ Z) a * mem (S ∩ Z) b + (ad G a b * mem (S ∩ Z) a * mem (S \ Z) b +
      ad G a b * mem (S \ Z) a * mem (S ∩ Z) b) + ad G a b * mem (S \ Z) a * mem (S \ Z) b := by
    intro a b; ring
  simp only [h, sum_add_distrib]
  congr 2
  rw [two_mul]
  congr 1
  · apply sum_congr rfl; intro a _; rw [mul_sum]; apply sum_congr rfl; intro b _; ring
  · rw [sum_comm]
    apply sum_congr rfl; intro a _; rw [mul_sum]; apply sum_congr rfl; intro b _
    rw [ad_symm G b a]; ring

lemma er_insert (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (Y : Finset V) (hx : x ∉ Y) :
    er G (insert x Y) = er G Y + 2 * nb G x Y := by
  have hm : ∀ v, mem (insert x Y) v = mem Y v + if v = x then 1 else 0 := by
    intro v; unfold mem
    by_cases h : v = x
    · subst h; simp [hx]
    · simp [h]
  unfold er nb
  simp only [hm]
  have h : ∀ a b, ad G a b * (mem Y a + if a = x then 1 else 0) * (mem Y b + if b = x then 1 else 0)
      = ad G a b * mem Y a * mem Y b + ((if a = x then ad G a b * mem Y b else 0) +
        (if b = x then ad G a b * mem Y a else 0)) + (if a = x then if b = x then ad G a b else 0
        else 0) := by
    intro a b; split_ifs <;> ring
  simp only [h, sum_add_distrib]
  have hxx : ad G x x = 0 := by simp [ad]
  have e1 : ∑ a, ∑ b, (if a = x then ad G a b * mem Y b else (0:ℝ)) = ∑ b, ad G x b * mem Y b := by
    rw [Fintype.sum_eq_single x]
    · simp
    · intro a ha; simp [ha]
  have e2 : ∑ a, ∑ b, (if b = x then ad G a b * mem Y a else (0:ℝ)) = ∑ b, ad G x b * mem Y b := by
    apply sum_congr rfl; intro a _
    rw [sum_ite_eq' univ x, if_pos (mem_univ _), ad_symm]
  have e3 : ∑ a, ∑ b, (if a = x then (if b = x then ad G a b else 0) else (0:ℝ)) = 0 := by
    rw [Fintype.sum_eq_single x]
    · simp [hxx]
    · intro a ha; simp [ha]
  rw [e1, e3, e2]
  ring

lemma nb_mono (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (s t : Finset V) (h : s ⊆ t) :
    nb G v s ≤ nb G v t := by
  unfold nb
  apply sum_le_sum; intro b _
  apply mul_le_mul_of_nonneg_left _ (ad_nonneg G v b)
  unfold mem
  by_cases hb : b ∈ s
  · simp [hb, h hb]
  · simp only [hb, if_false]; split_ifs <;> norm_num

lemma er_empty (G : SimpleGraph V) [DecidableRel G.Adj] : er G ∅ = 0 := by simp [er, mem]

end ErAlg
section Cover
variable {V : Type} [Fintype V] [DecidableEq V]

lemma sum_mem_insert (s Lg : Finset V) (x : V) (hx : x ∉ s) (w : V → ℝ) :
    ∑ a, mem (insert x s ∩ Lg) a * w a = ∑ a, mem (s ∩ Lg) a * w a +
      if x ∈ Lg then w x else 0 := by
  have h : ∀ a, mem (insert x s ∩ Lg) a * w a = mem (s ∩ Lg) a * w a +
      if a = x then (if x ∈ Lg then w x else 0) else 0 := by
    intro a; unfold mem
    by_cases hax : a = x
    · subst hax; by_cases hl : a ∈ Lg <;> simp [hx, hl]
    · simp [hax]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

noncomputable def Fc (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (Lg : Finset V)
    (w : V → ℝ) (T : Finset V) : ℝ :=
  er G T + 2 * p * ∑ a, mem (T ∩ Lg) a * w a

lemma Fc_inc (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (Lg : Finset V) (w : V → ℝ) :
    IncreasingSteps (Fc G p Lg w) := by
  intro s t hst x hx
  have hxs : x ∉ s := fun h => hx (hst h)
  unfold Fc
  rw [er_insert G x s hxs, er_insert G x t hx, sum_mem_insert s Lg x hxs, sum_mem_insert t Lg x hx]
  have := nb_mono G x s t hst
  nlinarith

lemma Fc_empty (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (Lg : Finset V) (w : V → ℝ) :
    Fc G p Lg w ∅ = 0 := by
  unfold Fc; rw [er_empty]; simp [mem]

theorem cover_core (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : k ≤ Fintype.card V)
    (p : ℝ) (hp : p = (k : ℝ) / Fintype.card V) (Z Lg : Finset V) (hLZ : Lg ⊆ Z)
    (hZn : Z.card < Fintype.card V)
    (hout : ∀ a b, a ∉ Z → b ∉ Z → ¬ G.Adj a b)
    (hcross : ∀ a b, a ∈ Z → b ∉ Z → G.Adj a b → a ∈ Lg)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) (hρZ : 3 ^ Z.card * (2 * ρ) < 1)
    (b0 : ℝ) (hb0 : 0 ≤ b0) (hbin : ∀ d : ℕ, 0 < d → (d : ℝ) * p * (1 - p) ^ (d - 1) ≤ b0)
    (L : ℝ) (hL : 0 < L) :
    (((univ.powersetCard k).filter fun S => er G S = L).card : ℝ) ≤
      ((Fintype.card V).choose k : ℝ) * b0 /
          (((Fintype.card V : ℝ) - Z.card) / Fintype.card V) ^ Z.card +
        ∑ a ∈ Lg, (((univ.powersetCard k).filter fun S =>
          ρ * p * ((univ.filter (G.Adj a)) \ Z).card ≤
            abs (((S ∩ ((univ.filter (G.Adj a)) \ Z)).card : ℝ) -
              p * ((univ.filter (G.Adj a)) \ Z).card)).card : ℝ) := by
  set n := Fintype.card V
  set T : V → Finset V := fun a => (univ.filter (G.Adj a)) \ Z
  set w : V → ℝ := fun a => ((T a).card : ℝ)
  have hn : (0:ℝ) < n := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hZn
    exact_mod_cast this
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hn]; exact_mod_cast hk
  set F := Fc G p Lg w
  set t := 2 * ρ * L
  set 𝒯 := Z.powerset.filter (fun u => |F u - L| ≤ t)
  -- decomposition of er
  have hdec : ∀ S : Finset V, er G S = er G (S ∩ Z) + 2 * ∑ a, mem (S ∩ Lg) a * ((S ∩ T a).card : ℝ) := by
    intro S
    rw [er_split G S Z]
    have h0 : er G (S \ Z) = 0 := by
      unfold er
      apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _
      unfold mem ad
      by_cases ha : a ∈ S \ Z
      · by_cases hb : b ∈ S \ Z
        · rw [if_neg (hout a b (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2)]; ring
        · simp [hb]
      · simp [ha]
    rw [h0, add_zero]
    congr 2
    apply sum_congr rfl; intro a _
    rw [nb_eq_card]
    unfold mem
    by_cases ha : a ∈ S ∩ Z
    · have haL : a ∈ S ∩ Lg ↔ a ∈ Lg := by simp [(mem_inter.mp ha).1]
      by_cases hl : a ∈ Lg
      · rw [if_pos ha, if_pos (haL.mpr hl)]
        have hset : (S \ Z).filter (fun b => G.Adj a b) = S ∩ T a := by
          ext b; simp only [T, mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]; tauto
        rw [hset]
      · rw [if_pos ha, if_neg (fun h => hl (haL.mp h))]
        have : (S \ Z).filter (fun b => G.Adj a b) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro b hb hab
          exact hl (hcross a b (mem_inter.mp ha).2 (mem_sdiff.mp hb).2 hab)
        rw [this]; simp
    · rw [if_neg ha, if_neg]
      · ring
      · intro h
        exact ha (mem_inter.mpr ⟨(mem_inter.mp h).1, hLZ (mem_inter.mp h).2⟩)
  have hFS : ∀ S : Finset V, F (S ∩ Z) = er G (S ∩ Z) + 2 * p * ∑ a, mem (S ∩ Lg) a * w a := by
    intro S
    simp only [F, Fc]
    congr 3
    rw [inter_assoc, inter_eq_right.mpr hLZ]
  -- good sets land in 𝒯
  set bad : V → Finset (Finset V) := fun a => (univ.powersetCard k).filter fun S =>
    ρ * p * (T a).card ≤ |((S ∩ T a).card : ℝ) - p * (T a).card|
  have hsplit : (univ.powersetCard k).filter (fun S => er G S = L) ⊆
      ((univ.powersetCard k).filter fun S => S ∩ Z ∈ 𝒯) ∪ Lg.biUnion bad := by
    intro S hS
    obtain ⟨hSk, hSL⟩ := mem_filter.mp hS
    by_cases hg : ∃ a ∈ Lg, S ∈ bad a
    · obtain ⟨a, ha, hb⟩ := hg
      exact mem_union_right _ (mem_biUnion.mpr ⟨a, ha, hb⟩)
    · push_neg at hg
      apply mem_union_left
      refine mem_filter.mpr ⟨hSk, ?_⟩
      refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩
      have hdev : ∀ a ∈ Lg, |((S ∩ T a).card : ℝ) - p * (T a).card| ≤ ρ * p * (T a).card := by
        intro a ha
        have := hg a ha
        simp only [bad, mem_filter, not_and, not_le] at this
        exact (this hSk).le
      set E := 2 * p * ∑ a, mem (S ∩ Lg) a * w a
      have hE0 : 0 ≤ E := by
        have : 0 ≤ ∑ a, mem (S ∩ Lg) a * w a :=
          sum_nonneg fun a _ => mul_nonneg (mem_nonneg _ _) (by simp [w])
        positivity
      have hdiff : |er G S - F (S ∩ Z)| ≤ ρ * E := by
        rw [hdec S, hFS S]
        have : er G (S ∩ Z) + 2 * ∑ a, mem (S ∩ Lg) a * ((S ∩ T a).card : ℝ) -
            (er G (S ∩ Z) + E) = 2 * ∑ a, mem (S ∩ Lg) a * (((S ∩ T a).card : ℝ) - p * w a) := by
          have hs : ∑ a, mem (S ∩ Lg) a * (((S ∩ T a).card : ℝ) - p * w a) =
              ∑ a, mem (S ∩ Lg) a * ((S ∩ T a).card : ℝ) - p * ∑ a, mem (S ∩ Lg) a * w a := by
            rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro a _; ring
          rw [hs]; simp only [E]; ring
        rw [this, abs_mul, abs_two]
        have hb : |∑ a, mem (S ∩ Lg) a * (((S ∩ T a).card : ℝ) - p * w a)| ≤
            ∑ a, mem (S ∩ Lg) a * (ρ * p * w a) := by
          refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
          intro a _
          rw [abs_mul, abs_of_nonneg (mem_nonneg _ _)]
          by_cases ha : a ∈ S ∩ Lg
          · exact mul_le_mul_of_nonneg_left (hdev a (mem_inter.mp ha).2) (mem_nonneg _ _)
          · simp [mem, ha]
        have : ∑ a, mem (S ∩ Lg) a * (ρ * p * w a) = ρ * p * ∑ a, mem (S ∩ Lg) a * w a := by
          rw [mul_sum]; apply sum_congr rfl; intro a _; ring
        rw [this] at hb
        simp only [E]
        nlinarith
      have hFE : E ≤ F (S ∩ Z) := by rw [hFS S]; linarith [er_nonneg G (S ∩ Z)]
      rw [hSL] at hdiff
      have h1 : |F (S ∩ Z) - L| ≤ ρ * F (S ∩ Z) := by
        rw [abs_sub_comm]; nlinarith
      have h2 : F (S ∩ Z) ≤ 4 / 3 * L := by
        have := (abs_le.mp h1).2
        nlinarith
      calc |F (S ∩ Z) - L| ≤ ρ * F (S ∩ Z) := h1
        _ ≤ ρ * (4 / 3 * L) := by gcongr
        _ ≤ t := by simp only [t]; nlinarith
  have hcard := card_le_card hsplit
  have hcard' : (((univ.powersetCard k).filter fun S => er G S = L).card : ℝ) ≤
      (((univ.powersetCard k).filter fun S => S ∩ Z ∈ 𝒯).card : ℝ) + ∑ a ∈ Lg, ((bad a).card : ℝ) := by
    have := le_trans hcard (card_union_le _ _)
    have h2 := card_biUnion_le (s := Lg) (t := bad)
    have : ((((univ.powersetCard k).filter fun S => er G S = L).card : ℕ) : ℝ) ≤
        (((univ.powersetCard k).filter fun S => S ∩ Z ∈ 𝒯).card : ℝ) +
          ((∑ a ∈ Lg, (bad a).card : ℕ) : ℝ) := by exact_mod_cast le_trans this (by omega)
    push_cast at this
    exact this
  refine le_trans hcard' (add_le_add ?_ le_rfl)
  -- the slice part
  have hrat : 0 < (((n : ℝ) - Z.card) / n) ^ Z.card := by
    apply pow_pos; apply div_pos _ hn
    have : (Z.card : ℝ) < n := by exact_mod_cast hZn
    linarith
  rw [le_div_iff₀ hrat]
  refine le_trans (slice_le_prod k Z hk hZn 𝒯 (filter_subset _ _)) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← hp]
  have ht0 : 0 ≤ t := by simp only [t]; positivity
  have hl : 3 ^ Z.card * t < L := by
    simp only [t]
    have : 3 ^ Z.card * (2 * ρ * L) = (3 ^ Z.card * (2 * ρ)) * L := by ring
    rw [this]; nlinarith
  exact poisson Z p b0 hp0 hp1 hb0 hbin F (Fc_inc G p Lg w) (Fc_empty G p Lg w) L t ht0 hl

end Cover
section Cover2
variable {V : Type} [Fintype V] [DecidableEq V]

lemma gap (D : ℕ → ℕ) (hD : StrictMono D) (B : ℕ) (vals : Finset ℕ) (hv : vals.card ≤ B) :
    ∃ i ≤ B, ∀ x ∈ vals, ¬ (D i ≤ x ∧ x < D (i + 1)) := by
  by_contra hcon
  push_neg at hcon
  choose! f hf using hcon
  obtain ⟨i, hi, j, hj, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (B + 1)) (t := vals) (f := f) (by simp; omega)
    (by intro i hi; exact (hf i (by simp at hi; omega)).1)
  have h1 := hf i (by simp at hi; omega)
  have h2 := hf j (by simp at hj; omega)
  rcases lt_or_gt_of_ne hij with h | h
  · have : D (i + 1) ≤ D j := hD.monotone (by omega)
    omega
  · have : D (j + 1) ≤ D i := hD.monotone (by omega)
    omega

noncomputable def Dsq (B : ℕ) (c : ℝ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Dsq B c i + B * (1 + Dsq B c i) + ⌈c * 9 ^ (B * (1 + Dsq B c i))⌉₊ + 1

lemma Dsq_mono (B : ℕ) (c : ℝ) : StrictMono (Dsq B c) :=
  strictMono_nat_of_lt_succ (fun i => by simp only [Dsq]; omega)

lemma bad_bound (k : ℕ) (hk : k ≤ Fintype.card V) (p : ℝ) (hp : p = (k : ℝ) / Fintype.card V)
    (hp0 : 0 < p) (T : Finset V) (ρ : ℝ) (hρ : 0 < ρ) (hT : 0 < T.card) :
    (((univ.powersetCard k).filter fun S =>
        ρ * p * T.card ≤ |((S ∩ T).card : ℝ) - p * T.card|).card : ℝ) ≤
      ((Fintype.card V).choose k : ℝ) / (ρ ^ 2 * p * T.card) := by
  have hT' : (0:ℝ) < T.card := by exact_mod_cast hT
  have hd : 0 < ρ * p * T.card := by positivity
  have h := cheb k hk T (ρ * p * T.card) hd
  have e : (k : ℝ) * T.card / Fintype.card V = p * T.card := by rw [hp]; ring
  rw [e] at h
  rw [le_div_iff₀ (by positivity)]
  have : (ρ * p * T.card) ^ 2 = (ρ ^ 2 * p * T.card) * (p * T.card) := by ring
  rw [this, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (by positivity)

theorem cover_case (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : k ≤ Fintype.card V)
    (p : ℝ) (hp : p = (k : ℝ) / Fintype.card V) (hp0 : 0 < p) (B : ℕ) (ε' : ℝ) (hε' : 0 < ε')
    (C : Finset V) (hC : C.card ≤ B) (hcov : ∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C)
    (hzn : B * (1 + Dsq B (64 * B / (ε' * p)) B) < Fintype.card V)
    (b0 : ℝ) (hb0 : 0 ≤ b0) (hbin : ∀ d : ℕ, 0 < d → (d : ℝ) * p * (1 - p) ^ (d - 1) ≤ b0)
    (L : ℝ) (hL : 0 < L) :
    (((univ.powersetCard k).filter fun S => er G S = L).card : ℝ) ≤
      ((Fintype.card V).choose k : ℝ) * b0 /
          (((Fintype.card V : ℝ) - (B * (1 + Dsq B (64 * B / (ε' * p)) B) : ℕ)) /
            Fintype.card V) ^ (B * (1 + Dsq B (64 * B / (ε' * p)) B)) +
        ε' / 4 * (Fintype.card V).choose k := by
  set n := Fintype.card V
  set cc := 64 * B / (ε' * p)
  set D := Dsq B cc
  set zB := B * (1 + D B)
  have hD := Dsq_mono B cc
  set od : V → ℕ := fun a => ((univ.filter (G.Adj a)) \ C).card
  obtain ⟨i, hiB, hgap⟩ := gap D hD B (C.image od) (card_image_le.trans hC)
  set z := B * (1 + D i)
  set Small := C.filter (fun a => od a < D i)
  set Lg := C.filter (fun a => D (i + 1) ≤ od a)
  set Z := C ∪ Small.biUnion (fun a => (univ.filter (G.Adj a)) \ C)
  have hZ : Z.card ≤ z := by
    refine le_trans (card_union_le _ _) ?_
    have h1 := card_biUnion_le (s := Small) (t := fun a => (univ.filter (G.Adj a)) \ C)
    have h2 : ∑ a ∈ Small, ((univ.filter (G.Adj a)) \ C).card ≤ Small.card * D i := by
      rw [← smul_eq_mul]
      apply sum_le_card_nsmul
      intro a ha
      exact le_of_lt (mem_filter.mp ha).2
    have h3 : Small.card ≤ B := le_trans (card_filter_le _ _) hC
    have h4 : Small.card * D i ≤ B * D i := Nat.mul_le_mul_right _ h3
    simp only [z]
    nlinarith
  have hzzB : z ≤ zB := Nat.mul_le_mul_left _ (Nat.add_le_add_left (hD.monotone hiB) 1)
  have hCZ : C ⊆ Z := subset_union_left
  have hLZ : Lg ⊆ Z := (filter_subset _ _).trans hCZ
  have hZn : Z.card < n := lt_of_le_of_lt (hZ.trans hzzB) hzn
  have hout : ∀ a b, a ∉ Z → b ∉ Z → ¬ G.Adj a b := by
    intro a b ha hb hab
    rcases hcov a b hab with h | h
    · exact ha (hCZ h)
    · exact hb (hCZ h)
  have hcross : ∀ a b, a ∈ Z → b ∉ Z → G.Adj a b → a ∈ Lg := by
    intro a b ha hb hab
    have hbC : b ∉ C := fun h => hb (hCZ h)
    have haC : a ∈ C := by
      rcases hcov a b hab with h | h
      · exact h
      · exact absurd h hbC
    by_cases hs : od a < D i
    · exfalso; apply hb
      apply mem_union_right
      apply mem_biUnion.mpr
      exact ⟨a, mem_filter.mpr ⟨haC, hs⟩, by simp [hab, hbC]⟩
    · have := hgap (od a) (mem_image_of_mem od haC)
      exact mem_filter.mpr ⟨haC, by omega⟩
  set ρ : ℝ := 1 / (4 * 3 ^ z)
  have h3z : (1:ℝ) ≤ 3 ^ z := one_le_pow₀ (by norm_num)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 / 4 := by
    simp only [ρ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hρZ : 3 ^ Z.card * (2 * ρ) < 1 := by
    have : (3:ℝ) ^ Z.card ≤ 3 ^ z := pow_le_pow_right₀ (by norm_num) hZ
    simp only [ρ]
    rw [show (3:ℝ) ^ Z.card * (2 * (1 / (4 * 3 ^ z))) = 3 ^ Z.card / (2 * 3 ^ z) by ring,
      div_lt_one (by positivity)]
    nlinarith
  have hcore := cover_core G k hk p hp Z Lg hLZ hZn hout hcross ρ hρ0 hρ1 hρZ b0 hb0 hbin L hL
  have hn : (0:ℝ) < n := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hZn
    exact_mod_cast this
  have hzBn : (zB : ℝ) < n := by exact_mod_cast hzn
  have hrat : ((n : ℝ) - zB) / n ^ 1 ≤ 1 := by
    rw [pow_one, div_le_one hn]; linarith [(Nat.cast_nonneg zB : (0:ℝ) ≤ zB)]
  have hratZB : 0 < (((n : ℝ) - zB) / n) ^ zB := by
    apply pow_pos; apply div_pos _ hn; linarith
  have hratle : (((n : ℝ) - zB) / n) ^ zB ≤ (((n : ℝ) - Z.card) / n) ^ Z.card := by
    have hZz : (Z.card : ℝ) ≤ zB := by exact_mod_cast hZ.trans hzzB
    have hb1 : ((n : ℝ) - zB) / n ≤ 1 := by rw [pow_one] at hrat; exact hrat
    have hb0' : 0 ≤ ((n : ℝ) - zB) / n := le_of_lt (div_pos (by linarith) hn)
    calc (((n : ℝ) - zB) / n) ^ zB ≤ (((n : ℝ) - zB) / n) ^ Z.card :=
          pow_le_pow_of_le_one hb0' hb1 (hZ.trans hzzB)
      _ ≤ _ := by
          apply pow_le_pow_left₀ hb0'
          apply div_le_div_of_nonneg_right _ hn.le
          linarith
  have hmq2 : ((n.choose k : ℕ) : ℝ) * b0 / (((n : ℝ) - Z.card) / n) ^ Z.card ≤
      ((n.choose k : ℕ) : ℝ) * b0 / (((n : ℝ) - zB) / n) ^ zB :=
    div_le_div_of_nonneg_left (by positivity) hratZB hratle
  have hbad : ∑ a ∈ Lg, (((univ.powersetCard k).filter fun S =>
          ρ * p * ((univ.filter (G.Adj a)) \ Z).card ≤
            abs (((S ∩ ((univ.filter (G.Adj a)) \ Z)).card : ℝ) -
              p * ((univ.filter (G.Adj a)) \ Z).card)).card : ℝ) ≤
      ε' / 4 * n.choose k := by
    by_cases hB : B = 0
    · have : Lg = ∅ := by
        apply eq_empty_of_forall_notMem; intro a ha
        have := card_pos.mpr ⟨a, (filter_subset _ _) ha⟩
        omega
      rw [this, sum_empty]; positivity
    have hBpos : (0:ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
    have hper : ∀ a ∈ Lg, (((univ.powersetCard k).filter fun S =>
          ρ * p * ((univ.filter (G.Adj a)) \ Z).card ≤
            abs (((S ∩ ((univ.filter (G.Adj a)) \ Z)).card : ℝ) -
              p * ((univ.filter (G.Adj a)) \ Z).card)).card : ℝ) ≤
        ε' / (4 * B) * n.choose k := by
      intro a ha
      set T := (univ.filter (G.Adj a)) \ Z
      have hodT : od a ≤ T.card + Z.card := by
        have : (univ.filter (G.Adj a)) \ C ⊆ T ∪ Z := by
          intro b hb
          by_cases hbZ : b ∈ Z
          · exact mem_union_right _ hbZ
          · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1, hbZ⟩)
        exact le_trans (card_le_card this) (card_union_le _ _)
      have hDa : D (i + 1) ≤ od a := (mem_filter.mp ha).2
      have hDs : D (i + 1) = D i + z + ⌈cc * 9 ^ z⌉₊ + 1 := by simp only [D, z, Dsq]
      have hTc : ⌈cc * 9 ^ z⌉₊ + 1 ≤ T.card := by omega
      have hTpos : 0 < T.card := by omega
      have hTr : cc * 9 ^ z ≤ T.card := by
        have h1 := Nat.le_ceil (cc * 9 ^ z)
        have h2 : ((⌈cc * 9 ^ z⌉₊ : ℕ) : ℝ) ≤ T.card := by exact_mod_cast (by omega : ⌈cc * 9 ^ z⌉₊ ≤ T.card)
        linarith
      refine le_trans (bad_bound k hk p hp hp0 T ρ hρ0 hTpos) ?_
      have hT' : (0:ℝ) < T.card := by exact_mod_cast hTpos
      have h9 : (9:ℝ) ^ z = (3 ^ z) ^ 2 := by
        rw [show (9:ℝ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
      have hρ2 : ρ ^ 2 = 1 / (16 * 9 ^ z) := by
        simp only [ρ]; rw [h9]; field_simp; ring
      rw [hρ2, div_le_iff₀ (by positivity)]
      have hcc : cc * (ε' * p) = 64 * B := by
        simp only [cc]; field_simp
      have hC0 : (0:ℝ) ≤ n.choose k := by positivity
      have : ε' / (4 * B) * n.choose k * (1 / (16 * 9 ^ z) * p * T.card) =
          n.choose k * (ε' * p * T.card / (64 * B * 9 ^ z)) := by
        field_simp; ring
      rw [this]
      have hk2 : 1 ≤ ε' * p * T.card / (64 * B * 9 ^ z) := by
        rw [le_div_iff₀ (by positivity)]
        have : 64 * B * 9 ^ z = cc * 9 ^ z * (ε' * p) := by rw [← hcc]; ring
        rw [this]
        have := mul_le_mul_of_nonneg_right hTr (by positivity : (0:ℝ) ≤ ε' * p)
        linarith
      exact le_mul_of_one_le_right hC0 hk2
    refine le_trans (sum_le_sum hper) ?_
    rw [sum_const, nsmul_eq_mul]
    have hLg : (Lg.card : ℝ) ≤ B := by exact_mod_cast le_trans (card_filter_le _ _) hC
    have : (Lg.card : ℝ) * (ε' / (4 * B) * n.choose k) ≤ B * (ε' / (4 * B) * n.choose k) :=
      mul_le_mul_of_nonneg_right hLg (by positivity)
    refine le_trans this (le_of_eq ?_)
    field_simp
  calc _ ≤ _ := hcore
    _ ≤ _ := add_le_add hmq2 hbad

end Cover2

lemma binBound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * p * (1 - p) ^ (d - 1) ≤ Real.exp p / Real.exp 1 := by
  have h1 : (1 - p) ^ (d - 1) ≤ Real.exp (-p) ^ (d - 1) := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp (-p); linarith
  have h2 : Real.exp (-p) ^ (d - 1) = Real.exp (-(p * d)) * Real.exp p := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have : ((d - 1 : ℕ) : ℝ) = d - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this]; ring
  have h3 : (p * d) * Real.exp (-(p * d)) ≤ Real.exp (-1) := by
    have := Real.add_one_le_exp (p * d - 1)
    have h4 : p * d ≤ Real.exp (p * d - 1) := by linarith
    calc (p * d) * Real.exp (-(p * d)) ≤ Real.exp (p * d - 1) * Real.exp (-(p * d)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  have hpd : 0 ≤ (d : ℝ) * p := by positivity
  calc (d : ℝ) * p * (1 - p) ^ (d - 1) ≤ (d : ℝ) * p * (Real.exp (-p) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left h1 hpd
    _ = ((p * d) * Real.exp (-(p * d))) * Real.exp p := by rw [h2]; ring
    _ ≤ Real.exp (-1) * Real.exp p := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp p / Real.exp 1 := by rw [Real.exp_neg]; ring

section Lin
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

lemma phi_upd_other (u z : I → V) (he : Function.Injective (enc u z)) (ξ : I → Bool) (t : I)
    (b : Bool) (v : V) (hv1 : v ≠ u t) (hv2 : v ≠ z t) :
    phi u z (Function.update ξ t b) v = phi u z ξ v := by
  by_cases hv : ∃ q, enc u z q = v
  · obtain ⟨q, rfl⟩ := hv
    rw [phi_enc u z he, phi_enc u z he]
    have : q.1 ≠ t := by
      intro h
      obtain ⟨q1, q2⟩ := q
      simp only at h
      subst h
      cases q2
      · exact hv1 rfl
      · exact hv2 rfl
    rw [Function.update_of_ne this]
  · push_neg at hv
    rw [phi_out u z _ v hv, phi_out u z _ v hv]

lemma phi_upd_u (u z : I → V) (he : Function.Injective (enc u z)) (ξ : I → Bool) (t : I)
    (b : Bool) : phi u z (Function.update ξ t b) (u t) = if b then z t else u t := by
  have := phi_enc u z he (Function.update ξ t b) (t, false)
  simp only [enc, Bool.false_eq_true, if_false, Function.update_self, Bool.not_false,
    if_true] at this
  exact this

lemma phi_upd_z (u z : I → V) (he : Function.Injective (enc u z)) (ξ : I → Bool) (t : I)
    (b : Bool) : phi u z (Function.update ξ t b) (z t) = if b then u t else z t := by
  have := phi_enc u z he (Function.update ξ t b) (t, true)
  simp only [enc, Function.update_self, Bool.not_true, Bool.false_eq_true, if_false,
    if_true] at this
  exact this

lemma phi_fix (u z : I → V) (ξ : I → Bool) (v : V)
    (hv : v ∉ univ.image (enc u z)) : phi u z ξ v = v := by
  apply phi_out
  intro q hq; exact hv (mem_image.mpr ⟨q, mem_univ _, hq⟩)

lemma er_swap_two (G : SimpleGraph V) [DecidableRel G.Adj] (T0 T1 : Finset V) (x y : V)
    (hxy : x ≠ y) (hx0 : x ∈ T0) (hy0 : y ∉ T0) (hy1 : y ∈ T1) (hx1 : x ∉ T1)
    (hag : ∀ v, v ≠ x → v ≠ y → (v ∈ T1 ↔ v ∈ T0)) :
    er G T1 - er G T0 = 2 * (nb G y (T0.erase x) - nb G x (T0.erase x)) := by
  have e0 : T0 = insert x (T0.erase x) := (insert_erase hx0).symm
  have e1 : T1 = insert y (T0.erase x) := by
    ext v
    by_cases hv : v = y
    · subst hv; simp [hy1]
    · by_cases hvx : v = x
      · subst hvx; simp [hx1, hxy]
      · simp [hv, hvx, hag v hvx hv]
  rw [e1, er_insert G y _ (by simp [hy0]), e0, er_insert G x _ (by simp)]
  rw [← e0]; ring

theorem diff_pos (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (W S Y : Finset V) (x y : V)
    (hW : ∀ b, b ∉ W → (b ∈ Y ↔ b ∈ S))
    (hdx : |((S ∩ (univ.filter (G.Adj x) \ W)).card : ℝ) -
      k * (univ.filter (G.Adj x) \ W).card / Fintype.card V| < k / 8)
    (hdy : |((S ∩ (univ.filter (G.Adj y) \ W)).card : ℝ) -
      k * (univ.filter (G.Adj y) \ W).card / Fintype.card V| < k / 8)
    (hdeg : ((univ.filter (G.Adj y)).card : ℝ) - (univ.filter (G.Adj x)).card >
      Fintype.card V / 2)
    (hk : (k : ℝ) ≤ Fintype.card V) (hWk : 8 * (W.card : ℝ) ≤ k) :
    0 < nb G y Y - nb G x Y := by
  set n := Fintype.card V
  set Tx := univ.filter (G.Adj x) \ W
  set Ty := univ.filter (G.Adj y) \ W
  have hy : ((S ∩ Ty).card : ℝ) ≤ nb G y Y := by
    rw [nb_eq_card]
    have : S ∩ Ty ⊆ Y.filter (G.Adj y) := by
      intro b hb
      simp only [Ty, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and] at hb
      exact mem_filter.mpr ⟨(hW b hb.2.2).mpr hb.1, hb.2.1⟩
    exact_mod_cast card_le_card this
  have hx : nb G x Y ≤ ((S ∩ Tx).card : ℝ) + W.card := by
    rw [nb_eq_card]
    have : Y.filter (G.Adj x) ⊆ (S ∩ Tx) ∪ W := by
      intro b hb
      by_cases hbW : b ∈ W
      · exact mem_union_right _ hbW
      · apply mem_union_left
        simp only [mem_filter] at hb
        simp only [Tx, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and]
        exact ⟨(hW b hbW).mp hb.1, hb.2, hbW⟩
    have := le_trans (card_le_card this) (card_union_le _ _)
    exact_mod_cast this
  have hTy : ((univ.filter (G.Adj y)).card : ℝ) ≤ Ty.card + W.card := by
    have : univ.filter (G.Adj y) ⊆ Ty ∪ W := by
      intro b hb
      by_cases hbW : b ∈ W
      · exact mem_union_right _ hbW
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hb, hbW⟩)
    have := le_trans (card_le_card this) (card_union_le _ _)
    exact_mod_cast this
  have hTx : (Tx.card : ℝ) ≤ (univ.filter (G.Adj x)).card := by
    exact_mod_cast card_le_card sdiff_subset
  have hn : (0:ℝ) < n := by
    have h2 : ((univ.filter (G.Adj y)).card : ℝ) ≤ n := by exact_mod_cast card_le_univ _
    have h3 := (Nat.cast_nonneg (univ.filter (G.Adj x)).card : (0:ℝ) ≤ _)
    linarith
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hpn : (k : ℝ) / n ≤ 1 := by rw [div_le_one hn]; exact hk
  have e1 := (abs_lt.mp hdx).2
  have e2 := (abs_lt.mp hdy).1
  have hW0 : (0:ℝ) ≤ W.card := Nat.cast_nonneg _
  -- k * Ty / n ≥ k * (deg y - W) / n
  have hA : (k : ℝ) * Ty.card / n - k * Tx.card / n ≥
      (k : ℝ) / n * (((univ.filter (G.Adj y)).card : ℝ) - (univ.filter (G.Adj x)).card) -
        (k : ℝ) / n * W.card := by
    have : (k : ℝ) * Ty.card / n - k * Tx.card / n = (k : ℝ) / n * (Ty.card - Tx.card) := by ring
    rw [this]
    have hkn : 0 ≤ (k : ℝ) / n := by positivity
    nlinarith
  have hB : (k : ℝ) / n * (((univ.filter (G.Adj y)).card : ℝ) - (univ.filter (G.Adj x)).card) ≥
      k / 2 := by
    have hkn : 0 ≤ (k : ℝ) / n := by positivity
    have : (k : ℝ) / n * (n / 2) = k / 2 := by field_simp
    nlinarith
  have hC : (k : ℝ) / n * W.card ≤ W.card := by nlinarith
  nlinarith

end Lin
section Lin2
variable {V : Type} [Fintype V] [DecidableEq V]

lemma pair_one {I : Type} (u z : I → V) (t : I) (huz : u t ≠ z t) (S : Finset V)
    (h : (S ∩ {u t, z t}).card = 1) : (u t ∈ S ∧ z t ∉ S) ∨ (z t ∈ S ∧ u t ∉ S) := by
  by_cases hu : u t ∈ S <;> by_cases hz : z t ∈ S
  · exfalso
    have : S ∩ {u t, z t} = {u t, z t} := by
      ext v; simp only [mem_inter, mem_insert, mem_singleton]; constructor
      · exact fun h => h.2
      · rintro (rfl | rfl) <;> simp_all
    rw [this, card_pair huz] at h; omega
  · exact Or.inl ⟨hu, hz⟩
  · exact Or.inr ⟨hz, hu⟩
  · exfalso
    have : S ∩ {u t, z t} = ∅ := by
      ext v; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨hv, rfl | rfl⟩ <;> contradiction
    rw [this] at h; simp at h

lemma card_filter_ite (s : Finset (Finset V)) (P : Finset V → Prop) [DecidablePred P] :
    ∑ S ∈ s, (if P S then (1:ℝ) else 0) = ((s.filter P).card : ℝ) := by
  rw [card_filter]; push_cast; rfl

def CLO (δ : ℝ) (M1 : ℕ) : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I]
    (c : ℝ) (b : I → ℝ) (a : I → I → ℝ) (T0 : Finset I), M1 ≤ T0.card →
    (∀ t ∈ T0, ∀ ξ : I → Bool,
      qv c b a (Function.update ξ t true) ≠ qv c b a (Function.update ξ t false)) →
    ∀ l : ℝ, (∑ ξ : I → Bool, if qv c b a ξ = l then (1:ℝ) else 0) ≤ δ * 2 ^ Fintype.card I

theorem lin_case (δ : ℝ) (hδ : 0 < δ) (M1 : ℕ) (hM1 : CLO δ M1) : ∀ (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ), k ≤ Fintype.card V → ∀ (m : ℕ) (u z : Fin m → V), Function.Injective (enc u z) →
    (∀ t, ((univ.filter (G.Adj (z t))).card : ℝ) - (univ.filter (G.Adj (u t))).card >
      Fintype.card V / 2) → 16 * (m : ℝ) ≤ k → ∀ l : ℝ,
    (((univ.powersetCard k).filter fun S => er G S = l).card : ℝ) ≤
      δ * (Fintype.card V).choose k +
      (((univ.powersetCard k).filter fun S =>
        (univ.filter fun t => (S ∩ {u t, z t}).card = 1).card < M1).card : ℝ) +
      ∑ v ∈ univ.image (enc u z), (((univ.powersetCard k).filter fun S =>
        (k : ℝ) / 8 ≤ |((S ∩ (univ.filter (G.Adj v) \ univ.image (enc u z))).card : ℝ) -
          k * (univ.filter (G.Adj v) \ univ.image (enc u z)).card / Fintype.card V|).card : ℝ) := by
  intro G _ k hk m u z he hdeg hmk l
  set n := Fintype.card V
  set W := univ.image (enc u z)
  set act : Finset V → Finset (Fin m) := fun S => univ.filter fun t => (S ∩ {u t, z t}).card = 1
  set dev : V → Finset V → Prop := fun v S =>
    (k : ℝ) / 8 ≤ |((S ∩ (univ.filter (G.Adj v) \ W)).card : ℝ) -
          k * (univ.filter (G.Adj v) \ W).card / n|
  set good : Finset V → Prop := fun S => M1 ≤ (act S).card ∧ ∀ v ∈ W, ¬ dev v S
  have hWc : (W.card : ℝ) = 2 * m := by
    rw [card_image_of_injective _ he]; simp; ring
  have hWk : 8 * (W.card : ℝ) ≤ k := by rw [hWc]; linarith
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have huz : ∀ t, u t ≠ z t := fun t => enc_uz u z he t t
  have hinW : ∀ t, u t ∈ W ∧ z t ∈ W := fun t =>
    ⟨mem_image.mpr ⟨(t, false), mem_univ _, rfl⟩, mem_image.mpr ⟨(t, true), mem_univ _, rfl⟩⟩
  have hg : ∀ S ∈ univ.powersetCard k, good S →
      ∑ ξ : Fin m → Bool, (if er G (swp u z ξ S) = l then (1:ℝ) else 0) ≤
        δ * 2 ^ Fintype.card (Fin m) := by
    intro S _ hS
    obtain ⟨c0, b0, hq⟩ := er_swp G u z he S
    simp only [hq]
    apply hM1 c0 b0 (Qc G u z S) (act S) hS.1
    intro t ht ξ
    rw [← hq, ← hq]
    have ht' : (S ∩ {u t, z t}).card = 1 := (mem_filter.mp ht).2
    set ξ1 := Function.update ξ t true
    set ξ0 := Function.update ξ t false
    have hag : ∀ v, v ≠ u t → v ≠ z t → (v ∈ swp u z ξ1 S ↔ v ∈ swp u z ξ0 S) := by
      intro v h1 h2
      rw [mem_swp, mem_swp, phi_upd_other u z he ξ t true v h1 h2,
        phi_upd_other u z he ξ t false v h1 h2]
    have hYW : ∀ Y : Finset V, (∀ b, b ∉ W → (b ∈ Y ↔ b ∈ swp u z ξ0 S)) →
        ∀ b, b ∉ W → (b ∈ Y ↔ b ∈ S) := by
      intro Y hY b hb
      rw [hY b hb, mem_swp, phi_fix u z ξ0 b hb]
    have hdx : ¬ dev (u t) S := hS.2 _ (hinW t).1
    have hdy : ¬ dev (z t) S := hS.2 _ (hinW t).2
    simp only [dev, not_le] at hdx hdy
    rcases pair_one u z t (huz t) S ht' with ⟨hu, hz⟩ | ⟨hz, hu⟩
    · have hx0 : u t ∈ swp u z ξ0 S := by
        rw [mem_swp, phi_upd_u u z he]; simpa using hu
      have hy0 : z t ∉ swp u z ξ0 S := by
        rw [mem_swp, phi_upd_z u z he]; simpa using hz
      have hy1 : z t ∈ swp u z ξ1 S := by
        rw [mem_swp, phi_upd_z u z he]; simpa using hu
      have hx1 : u t ∉ swp u z ξ1 S := by
        rw [mem_swp, phi_upd_u u z he]; simpa using hz
      have e := er_swap_two G _ _ (u t) (z t) (huz t) hx0 hy0 hy1 hx1 hag
      have hpos := diff_pos G k W S ((swp u z ξ0 S).erase (u t)) (u t) (z t)
        (hYW _ (fun b hb => by
          have : b ≠ u t := fun h => hb (h ▸ (hinW t).1)
          simp [this])) hdx hdy (hdeg t) hkn hWk
      intro heq; rw [heq] at e; linarith
    · have hx0 : z t ∈ swp u z ξ0 S := by
        rw [mem_swp, phi_upd_z u z he]; simpa using hz
      have hy0 : u t ∉ swp u z ξ0 S := by
        rw [mem_swp, phi_upd_u u z he]; simpa using hu
      have hy1 : u t ∈ swp u z ξ1 S := by
        rw [mem_swp, phi_upd_u u z he]; simpa using hz
      have hx1 : z t ∉ swp u z ξ1 S := by
        rw [mem_swp, phi_upd_z u z he]; simpa using hu
      have e := er_swap_two G _ _ (z t) (u t) (huz t).symm hx0 hy0 hy1 hx1
        (fun v h1 h2 => hag v h2 h1)
      have hpos := diff_pos G k W S ((swp u z ξ0 S).erase (z t)) (u t) (z t)
        (hYW _ (fun b hb => by
          have : b ≠ z t := fun h => hb (h ▸ (hinW t).2)
          simp [this])) hdx hdy (hdeg t) hkn hWk
      intro heq; rw [heq] at e; linarith
  have key := swap_bound u z he k (er G) l δ hδ.le good hg
  rw [card_filter_ite] at key
  refine le_trans key ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  have hsub : (univ.powersetCard k).filter (fun S => ¬ good S) ⊆
      ((univ.powersetCard k).filter fun S => (act S).card < M1) ∪
        W.biUnion (fun v => (univ.powersetCard k).filter (dev v)) := by
    intro S hS
    obtain ⟨hSk, hng⟩ := mem_filter.mp hS
    simp only [good, not_and_or, not_le, not_forall, not_not] at hng
    rcases hng with h | ⟨v, hv, hd⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hSk, h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hSk, hd⟩⟩)
  have h1 := le_trans (card_le_card hsub) (card_union_le _ _)
  have h2 := card_biUnion_le (s := W) (t := fun v => (univ.powersetCard k).filter (dev v))
  have h3 : (((univ.powersetCard k).filter fun S => ¬ good S).card : ℝ) ≤
      (((univ.powersetCard k).filter fun S => (act S).card < M1).card : ℝ) +
        ((∑ v ∈ W, ((univ.powersetCard k).filter (dev v)).card : ℕ) : ℝ) := by
    exact_mod_cast le_trans h1 (by omega)
  push_cast at h3
  exact h3

end Lin2
section Quad
variable {V : Type} [Fintype V] [DecidableEq V]

lemma beta_ne (u z : (Fin m × Bool) → V) (q : Fin m × Bool) (huz : u q ≠ z q) (S : Finset V)
    (h : (S ∩ {u q, z q}).card = 1) : beta u z S q ≠ 0 := by
  unfold beta mem
  rcases pair_one u z q huz S h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

def QLO (δ : ℝ) (M : ℕ) : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I]
    (c : ℝ) (b : I → ℝ) (a : I → I → ℝ) (u v : Fin M → I), Function.Injective u →
    Function.Injective v → (∀ s t, u s ≠ v t) → (∀ s, a (u s) (v s) + a (v s) (u s) ≠ 0) →
    ∀ l : ℝ, (∑ ξ : I → Bool, if qv c b a ξ = l then (1:ℝ) else 0) ≤ δ * 2 ^ Fintype.card I

theorem quad_case (δ : ℝ) (hδ : 0 < δ) (M : ℕ) (hM : QLO δ M) : ∀ (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (m : ℕ) (u z : Fin m × Bool → V), Function.Injective (enc u z) →
    (∀ t, G.Adj (u (t, false)) (u (t, true)) ∧ ¬ G.Adj (z (t, false)) (u (t, true)) ∧
      ¬ G.Adj (u (t, false)) (z (t, true))) → ∀ l : ℝ,
    (((univ.powersetCard k).filter fun S => er G S = l).card : ℝ) ≤
      δ * (Fintype.card V).choose k +
      (((univ.powersetCard k).filter fun S =>
        (univ.filter fun t => (S ∩ {u (t, false), z (t, false)}).card = 1 ∧
          (S ∩ {u (t, true), z (t, true)}).card = 1).card < M).card : ℝ) := by
  intro G _ k m u z he hadj l
  set blk : Finset V → Finset (Fin m) := fun S => univ.filter fun t =>
    (S ∩ {u (t, false), z (t, false)}).card = 1 ∧ (S ∩ {u (t, true), z (t, true)}).card = 1
  set good : Finset V → Prop := fun S => M ≤ (blk S).card
  have hg : ∀ S ∈ univ.powersetCard k, good S →
      ∑ ξ : Fin m × Bool → Bool, (if er G (swp u z ξ S) = l then (1:ℝ) else 0) ≤
        δ * 2 ^ Fintype.card (Fin m × Bool) := by
    intro S _ hS
    obtain ⟨c0, b0, hq⟩ := er_swp G u z he S
    simp only [hq]
    set B := blk S
    set g : Fin M → Fin m := fun s => B.orderEmbOfFin rfl (Fin.castLE hS s)
    have hgB : ∀ s, g s ∈ B := fun s => B.orderEmbOfFin_mem rfl _
    have hginj : Function.Injective g :=
      (B.orderEmbOfFin rfl).injective.comp (Fin.castLE_injective hS)
    apply hM c0 b0 (Qc G u z S) (fun s => (g s, false)) (fun s => (g s, true))
    · intro s1 s2 h; exact hginj (congrArg Prod.fst h)
    · intro s1 s2 h; exact hginj (congrArg Prod.fst h)
    · intro s1 s2 h; simp at h
    · intro s
      rw [Qc_mixed G u z he]
      have hb := (mem_filter.mp (hgB s)).2
      have h1 := beta_ne u z (g s, false) (enc_uz u z he _ _) S hb.1
      have h2 := beta_ne u z (g s, true) (enc_uz u z he _ _) S hb.2
      obtain ⟨a1, a2, a3⟩ := hadj (g s)
      have hbr : ad G (u (g s, false)) (u (g s, true)) - ad G (u (g s, false)) (z (g s, true)) -
          ad G (z (g s, false)) (u (g s, true)) + ad G (z (g s, false)) (z (g s, true)) ≠ 0 := by
        have := ad_nonneg G (z (g s, false)) (z (g s, true))
        simp only [ad, if_pos a1, if_neg a2, if_neg a3] at this ⊢
        linarith
      exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) hbr)
  have key := swap_bound u z he k (er G) l δ hδ.le good hg
  rw [card_filter_ite] at key
  refine le_trans key (le_of_eq ?_)
  simp only [good, not_le]
  rfl

end Quad

section Graph
variable {V : Type} [Fintype V] [DecidableEq V]

lemma er_card (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    er G T = (((T ×ˢ T).filter fun q => G.Adj q.1 q.2).card : ℝ) := by
  rw [card_filter, Nat.cast_sum, sum_product]
  unfold er ad mem
  have h : ∀ a b : V, (if G.Adj a b then (1:ℝ) else 0) * (if a ∈ T then 1 else 0) *
      (if b ∈ T then 1 else 0) = if a ∈ T then (if b ∈ T then (if G.Adj a b then 1 else 0) else 0)
        else 0 := by
    intro a b; split_ifs <;> simp
  simp only [h]
  have h2 : ∀ a : V, (∑ b : V, if a ∈ T then (if b ∈ T then (if G.Adj a b then (1:ℝ) else 0)
      else 0) else 0) = if a ∈ T then ∑ b ∈ T, (if G.Adj a b then (1:ℝ) else 0) else 0 := by
    intro a
    split_ifs
    · rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    · simp
  simp only [h2]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  push_cast; rfl

lemma er_compl (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    er Gᶜ T = (T.card : ℝ) * T.card - T.card - er G T := by
  rw [er_card, er_card]
  have h1 := card_filter_add_card_filter_not (s := T ×ˢ T) (fun q => G.Adj q.1 q.2)
  have h2 := card_filter_add_card_filter_not (s := (T ×ˢ T).filter (fun q => ¬ G.Adj q.1 q.2))
    (fun q => q.1 = q.2)
  rw [card_product] at h1
  have e1 : ((T ×ˢ T).filter (fun q => ¬ G.Adj q.1 q.2)).filter (fun q => ¬ q.1 = q.2) =
      (T ×ˢ T).filter (fun q => Gᶜ.Adj q.1 q.2) := by
    rw [filter_filter]; apply filter_congr; intro q _
    rw [SimpleGraph.compl_adj]; tauto
  have e2 : ((T ×ˢ T).filter (fun q => ¬ G.Adj q.1 q.2)).filter (fun q => q.1 = q.2) =
      T.image (fun a => (a, a)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
    · rintro ⟨c, hc, rfl, rfl⟩; exact ⟨⟨⟨hc, hc⟩, G.irrefl⟩, rfl⟩
  have e3 : (T.image (fun a => (a, a))).card = T.card :=
    card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h)
  rw [e1, e2, e3] at h2
  have : (((T ×ˢ T).filter fun q => Gᶜ.Adj q.1 q.2).card : ℝ) +
      ((T ×ˢ T).filter fun q => G.Adj q.1 q.2).card + T.card = T.card * T.card := by
    exact_mod_cast (by omega : ((T ×ˢ T).filter fun q => Gᶜ.Adj q.1 q.2).card +
      ((T ×ˢ T).filter fun q => G.Adj q.1 q.2).card + T.card = T.card * T.card)
  linarith

lemma deg_compl (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (univ.filter (Gᶜ.Adj v)).card + (univ.filter (G.Adj v)).card + 1 = Fintype.card V := by
  have h1 := card_filter_add_card_filter_not (s := univ.erase v) (G.Adj v)
  have e1 : (univ.erase v).filter (G.Adj v) = univ.filter (G.Adj v) := by
    ext w; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨(G.ne_of_adj h).symm, h⟩
  have e2 : (univ.erase v).filter (fun w => ¬ G.Adj v w) = univ.filter (Gᶜ.Adj v) := by
    ext w; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, SimpleGraph.compl_adj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 h.symm, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 h.symm, h2⟩
  rw [e1, e2, card_erase_of_mem (mem_univ _), card_univ] at h1
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

end Graph

lemma two_induced {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    er G S = 2 * (inducedEdges G S : ℝ) := by
  rw [er_card]
  unfold inducedEdges
  have h1 := card_filter_add_card_filter_not (s := (S ×ˢ S).filter fun q => G.Adj q.1 q.2)
    (fun q => q.1 < q.2)
  have e1 : ((S ×ˢ S).filter fun q => G.Adj q.1 q.2).filter (fun q => q.1 < q.2) =
      (S ×ˢ S).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 := by
    rw [filter_filter]; apply filter_congr; intro q _; tauto
  have e2 : (((S ×ˢ S).filter fun q => G.Adj q.1 q.2).filter (fun q => ¬ q.1 < q.2)).card =
      ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card := by
    apply card_nbij' (fun q => (q.2, q.1)) (fun q => (q.2, q.1))
    · intro q hq
      simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_product] at hq ⊢
      refine ⟨⟨hq.1.1.2, hq.1.1.1⟩, ?_, G.adj_symm hq.1.2⟩
      have := G.ne_of_adj hq.1.2
      have h3 := hq.2
      push_neg at h3
      exact lt_of_le_of_ne h3 (fun h => this h.symm)
    · intro q hq
      simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.2, hq.1.1⟩, G.adj_symm hq.2.2⟩, not_lt.mpr hq.2.1.le⟩
    · intro q _; rfl
    · intro q _; rfl
  rw [e1, e2] at h1
  rw [← h1]; push_cast; ring
section Match
variable {V : Type} [Fintype V] [DecidableEq V]

def vs (M : Finset (V × V)) : Finset V := M.image Prod.fst ∪ M.image Prod.snd

lemma vs_insert (M : Finset (V × V)) (a b : V) :
    vs (insert (a, b) M) = insert a (insert b (vs M)) := by
  ext v; simp only [vs, image_insert, mem_union, mem_insert]; tauto

lemma enc_mk {I : Type} (u z : I → V) (hu : Function.Injective u) (hz : Function.Injective z)
    (huz : ∀ s t, u s ≠ z t) : Function.Injective (enc u z) := by
  rintro ⟨s, b⟩ ⟨t, c⟩ h
  cases b <;> cases c <;> simp only [enc, Bool.false_eq_true, if_false, if_true] at h
  · rw [hu h]
  · exact absurd h (huz s t)
  · exact absurd h.symm (huz t s)
  · rw [hz h]

theorem maxmatch (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) (m : ℕ) :
    (∃ x y : Fin m → V, Function.Injective (enc x y) ∧
      ∀ t, x t ∈ A ∧ y t ∈ A ∧ H.Adj (x t) (y t)) ∨
    ∃ D : Finset V, D.card < 2 * m ∧ ∀ a b, a ∈ A → b ∈ A → H.Adj a b → a ∈ D ∨ b ∈ D := by
  set E := (A ×ˢ A).filter (fun q => H.Adj q.1 q.2)
  set ℳ := E.powerset.filter (fun M => (vs M).card = 2 * M.card ∧ M.card ≤ m)
  have hne : ℳ.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp [vs]⟩⟩
  obtain ⟨M0, hM0, hmax⟩ := exists_max_image ℳ card hne
  obtain ⟨hM0E, hvs, hle⟩ : M0 ⊆ E ∧ (vs M0).card = 2 * M0.card ∧ M0.card ≤ m := by
    simp only [ℳ, mem_filter, mem_powerset] at hM0; exact ⟨hM0.1, hM0.2⟩
  by_cases hc : M0.card = m
  · left
    set e := M0.equivFin.symm
    set x : Fin m → V := fun t => (e (Fin.cast hc.symm t)).1.1
    set y : Fin m → V := fun t => (e (Fin.cast hc.symm t)).1.2
    have hmemE : ∀ t, (x t, y t) ∈ E := fun t => hM0E (e (Fin.cast hc.symm t)).2
    refine ⟨x, y, ?_, fun t => ?_⟩
    · have hsub : vs M0 ⊆ univ.image (enc x y) := by
        intro v hv
        simp only [vs, mem_union, mem_image] at hv
        rcases hv with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · obtain ⟨t, ht⟩ : ∃ t, e (Fin.cast hc.symm t) = ⟨q, hq⟩ :=
            ⟨Fin.cast hc (e.symm ⟨q, hq⟩), by simp⟩
          exact mem_image.mpr ⟨(t, false), mem_univ _, by simp [enc, x, ht]⟩
        · obtain ⟨t, ht⟩ : ∃ t, e (Fin.cast hc.symm t) = ⟨q, hq⟩ :=
            ⟨Fin.cast hc (e.symm ⟨q, hq⟩), by simp⟩
          exact mem_image.mpr ⟨(t, true), mem_univ _, by simp [enc, y, ht]⟩
      have h1 := card_le_card hsub
      have h2 : (univ.image (enc x y)).card ≤ (univ : Finset (Fin m × Bool)).card :=
        card_image_le
      have h3 : (univ : Finset (Fin m × Bool)).card = 2 * m := by simp; ring
      have h4 : (univ.image (enc x y)).card = (univ : Finset (Fin m × Bool)).card := by omega
      intro a b hab
      exact (card_image_iff.mp h4) (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b)) hab
    · have := hmemE t
      simp only [E, mem_filter, mem_product] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
  · right
    refine ⟨vs M0, by omega, ?_⟩
    intro a b ha hb hab
    by_contra hcon
    push_neg at hcon
    obtain ⟨haD, hbD⟩ := hcon
    have hab' : a ≠ b := H.ne_of_adj hab
    have hnot : (a, b) ∉ M0 := by
      intro h; apply haD
      simp only [vs, mem_union, mem_image]
      exact Or.inl ⟨(a, b), h, rfl⟩
    have hin : insert (a, b) M0 ∈ ℳ := by
      simp only [ℳ, mem_filter, mem_powerset]
      refine ⟨insert_subset (by simp [E, ha, hb, hab]) hM0E, ?_, ?_⟩
      · rw [vs_insert, card_insert_of_notMem (by simp [hab', haD]), card_insert_of_notMem hbD,
          card_insert_of_notMem hnot, hvs]; ring
      · rw [card_insert_of_notMem hnot]; omega
    have := hmax _ hin
    rw [card_insert_of_notMem hnot] at this
    omega

theorem choose_inj {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Finset V) (F : Finset V)
    (h : ∀ i, Fintype.card ι ≤ (A i \ F).card) :
    ∃ c : ι → V, Function.Injective c ∧ ∀ i, c i ∈ A i ∧ c i ∉ F := by
  by_cases hι : IsEmpty ι
  · exact ⟨fun i => isEmptyElim i, fun a => isEmptyElim a, fun i => isEmptyElim i⟩
  rw [not_isEmpty_iff] at hι
  obtain ⟨i0⟩ := hι
  have hne : (A i0 \ F).Nonempty := by
    rw [← card_pos]; exact lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨i0⟩) (h i0)
  obtain ⟨v0, _⟩ := hne
  have key : ∀ s : Finset ι, ∃ c : ι → V, Set.InjOn c s ∧ ∀ i ∈ s, c i ∈ A i \ F := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => v0, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨c, hc1, hc2⟩ := ih
      have hs : s.card < Fintype.card ι := by
        have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ s,
          fun h => hi (h ▸ mem_univ i)⟩)
        simpa using this
      have hlt : (s.image c).card < ((A i) \ F).card :=
        lt_of_le_of_lt card_image_le (lt_of_lt_of_le hs (h i))
      obtain ⟨v, hv, hvn⟩ := exists_mem_notMem_of_card_lt_card hlt
      refine ⟨Function.update c i v, ?_, ?_⟩
      · intro a ha b hb hab
        simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hi hb)] at hab
          exact absurd (hab ▸ mem_image_of_mem c hb) hvn
        · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hi ha)] at hab
          exact absurd (hab.symm ▸ mem_image_of_mem c ha) hvn
        · rw [Function.update_of_ne (by rintro rfl; exact hi ha),
            Function.update_of_ne (by rintro rfl; exact hi hb)] at hab
          exact hc1 ha hb hab
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj'
        · rw [Function.update_self]; exact hv
        · rw [Function.update_of_ne (by rintro rfl; exact hi hj')]; exact hc2 j hj'
  obtain ⟨c, hc1, hc2⟩ := key univ
  refine ⟨c, fun a b hab => hc1 (by simp) (by simp) hab, fun i => ?_⟩
  have := hc2 i (mem_univ i)
  exact ⟨(mem_sdiff.mp this).1, (mem_sdiff.mp this).2⟩

end Match
section Classify
variable {V : Type} [Fintype V] [DecidableEq V]

lemma card_nonadj (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    (univ.filter (fun w => ¬ H.Adj v w)).card + (univ.filter (H.Adj v)).card = Fintype.card V := by
  have := card_filter_add_card_filter_not (s := univ) (H.Adj v)
  rw [card_univ] at this; omega

theorem quad_witness (H : SimpleGraph V) [DecidableRel H.Adj] (m : ℕ) (A : Finset V)
    (hA : ∀ v ∈ A, 4 * (univ.filter (H.Adj v)).card ≤ 3 * Fintype.card V)
    (hn : 16 * m ≤ Fintype.card V) (x y : Fin m → V) (hxy : Function.Injective (enc x y))
    (hx : ∀ t, x t ∈ A ∧ y t ∈ A ∧ H.Adj (x t) (y t)) :
    ∃ u z : Fin m × Bool → V, Function.Injective (enc u z) ∧ ∀ t, H.Adj (u (t, false)) (u (t, true)) ∧
      ¬ H.Adj (z (t, false)) (u (t, true)) ∧ ¬ H.Adj (u (t, false)) (z (t, true)) := by
  set n := Fintype.card V
  set F := univ.image (enc x y)
  have hF : F.card = 2 * m := by rw [card_image_of_injective _ hxy]; simp; ring
  set A' : Fin m × Bool → Finset V := fun q => if q.2 then univ.filter (fun w => ¬ H.Adj (x q.1) w)
    else univ.filter (fun w => ¬ H.Adj (y q.1) w)
  have hbig : ∀ v ∈ A, 4 * m ≤ (univ.filter (fun w => ¬ H.Adj v w)).card := by
    intro v hv
    have := card_nonadj H v
    have := hA v hv
    omega
  have hA' : ∀ q, Fintype.card (Fin m × Bool) ≤ (A' q \ F).card := by
    intro q
    have hc : Fintype.card (Fin m × Bool) = 2 * m := by simp; ring
    rw [hc]
    have h1 : (A' q).card ≤ (A' q \ F).card + F.card := by
      have := card_le_card (show A' q ⊆ (A' q \ F) ∪ F by
        intro w hw; by_cases h : w ∈ F
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hw, h⟩))
      exact le_trans this (card_union_le _ _)
    have h2 : 4 * m ≤ (A' q).card := by
      obtain ⟨t, b⟩ := q
      cases b
      · simp only [A', Bool.false_eq_true, if_false]; exact hbig _ (hx t).2.1
      · simp only [A', if_true]; exact hbig _ (hx t).1
    omega
  obtain ⟨c, hc, hcA⟩ := choose_inj A' F hA'
  refine ⟨enc x y, c, enc_mk _ _ hxy hc (fun s t h => (hcA t).2 (h ▸ mem_image_of_mem _ (mem_univ s))), ?_⟩
  intro t
  have h1 := (hcA (t, false)).1
  have h2 := (hcA (t, true)).1
  simp only [A', Bool.false_eq_true, if_false, if_true, mem_filter, mem_univ, true_and] at h1 h2
  simp only [enc, Bool.false_eq_true, if_false, if_true]
  exact ⟨(hx t).2.2, fun h => h1 (H.adj_symm h), h2⟩

theorem classify (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (hn : 16 * m + 16 ≤ Fintype.card V) :
    (∃ u z : Fin m × Bool → V, Function.Injective (enc u z) ∧ ∀ t, G.Adj (u (t, false)) (u (t, true)) ∧
      ¬ G.Adj (z (t, false)) (u (t, true)) ∧ ¬ G.Adj (u (t, false)) (z (t, true))) ∨
    (∃ u z : Fin m × Bool → V, Function.Injective (enc u z) ∧ ∀ t, Gᶜ.Adj (u (t, false)) (u (t, true)) ∧
      ¬ Gᶜ.Adj (z (t, false)) (u (t, true)) ∧ ¬ Gᶜ.Adj (u (t, false)) (z (t, true))) ∨
    (∃ C : Finset V, C.card ≤ 5 * m ∧ ∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C) ∨
    (∃ C : Finset V, C.card ≤ 5 * m ∧ ∀ a b, Gᶜ.Adj a b → a ∈ C ∨ b ∈ C) ∨
    (∃ u z : Fin m → V, Function.Injective (enc u z) ∧ ∀ t,
      ((univ.filter (G.Adj (z t))).card : ℝ) - (univ.filter (G.Adj (u t))).card >
        Fintype.card V / 2) := by
  set n := Fintype.card V
  set dg : V → ℕ := fun v => (univ.filter (G.Adj v)).card
  set Lo := univ.filter (fun v => 4 * dg v ≤ 3 * n)
  set Hi := univ.filter (fun v => 4 * (univ.filter (Gᶜ.Adj v)).card ≤ 3 * n)
  have hdc : ∀ v, (univ.filter (Gᶜ.Adj v)).card + dg v + 1 = n := fun v => deg_compl G v
  rcases maxmatch G Lo m with ⟨x, y, hxy, hx⟩ | ⟨D1, hD1, hcov1⟩
  · left
    exact quad_witness G m Lo (fun v hv => (mem_filter.mp hv).2) (by omega) x y hxy hx
  rcases maxmatch Gᶜ Hi m with ⟨x, y, hxy, hx⟩ | ⟨D2, hD2, hcov2⟩
  · right; left
    exact quad_witness Gᶜ m Hi (fun v hv => (mem_filter.mp hv).2) (by omega) x y hxy hx
  right; right
  set D := D1 ∪ D2
  set L := univ.filter (fun v => 4 * (dg v + 1) < n) \ D
  set H := univ.filter (fun v => 3 * n < 4 * dg v) \ D
  set Rest := univ \ (D ∪ L ∪ H)
  have hRestLoHi : ∀ v ∈ Rest, v ∈ Lo ∧ v ∈ Hi ∧ v ∉ D := by
    intro v hv
    have hv' := (mem_sdiff.mp hv).2
    have hvD : v ∉ D := fun h => hv' (mem_union_left _ (mem_union_left _ h))
    have hvL : v ∉ L := fun h => hv' (mem_union_left _ (mem_union_right _ h))
    have hvH : v ∉ H := fun h => hv' (mem_union_right _ h)
    have h1 : n ≤ 4 * (dg v + 1) := by
      by_contra h; push_neg at h
      exact hvL (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, hvD⟩)
    have h2 : 4 * dg v ≤ 3 * n := by
      by_contra h; push_neg at h
      exact hvH (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, hvD⟩)
    have := hdc v
    refine ⟨mem_filter.mpr ⟨mem_univ _, h2⟩, mem_filter.mpr ⟨mem_univ _, by omega⟩, hvD⟩
  have hRest : Rest.card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    by_contra hvw
    obtain ⟨hv1, hv2, hv3⟩ := hRestLoHi v hv
    obtain ⟨hw1, hw2, hw3⟩ := hRestLoHi w hw
    by_cases hadj : G.Adj v w
    · rcases hcov1 v w hv1 hw1 hadj with h | h
      · exact hv3 (mem_union_left _ h)
      · exact hw3 (mem_union_left _ h)
    · have : Gᶜ.Adj v w := (SimpleGraph.compl_adj G v w).mpr ⟨hvw, hadj⟩
      rcases hcov2 v w hv2 hw2 this with h | h
      · exact hv3 (mem_union_right _ h)
      · exact hw3 (mem_union_right _ h)
  have hD : D.card ≤ 4 * m - 2 := le_trans (card_union_le D1 D2) (by omega)
  by_cases hH : H.card < m
  · left
    refine ⟨D ∪ H ∪ Rest, ?_, ?_⟩
    · have := card_union_le (D ∪ H) Rest
      have := card_union_le D H
      omega
    · intro a b hab
      by_contra hcon
      push_neg at hcon
      obtain ⟨ha, hb⟩ := hcon
      have hL' : ∀ v, v ∉ D ∪ H ∪ Rest → v ∈ L := by
        intro v hv
        simp only [Rest, mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not] at hv
        tauto
      have hLLo : ∀ v ∈ L, v ∈ Lo ∧ v ∉ D := by
        intro v hv
        simp only [L, mem_sdiff, mem_filter, mem_univ, true_and] at hv
        exact ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, hv.2⟩
      obtain ⟨ha1, ha2⟩ := hLLo a (hL' a ha)
      obtain ⟨hb1, hb2⟩ := hLLo b (hL' b hb)
      rcases hcov1 a b ha1 hb1 hab with h | h
      · exact ha2 (mem_union_left _ h)
      · exact hb2 (mem_union_left _ h)
  by_cases hL : L.card < m
  · right; left
    refine ⟨D ∪ L ∪ Rest, ?_, ?_⟩
    · have := card_union_le (D ∪ L) Rest
      have := card_union_le D L
      omega
    · intro a b hab
      by_contra hcon
      push_neg at hcon
      obtain ⟨ha, hb⟩ := hcon
      have hH' : ∀ v, v ∉ D ∪ L ∪ Rest → v ∈ H := by
        intro v hv
        simp only [Rest, mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not] at hv
        tauto
      have hHHi : ∀ v ∈ H, v ∈ Hi ∧ v ∉ D := by
        intro v hv
        simp only [H, mem_sdiff, mem_filter, mem_univ, true_and] at hv
        have := hdc v
        exact ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, hv.2⟩
      obtain ⟨ha1, ha2⟩ := hHHi a (hH' a ha)
      obtain ⟨hb1, hb2⟩ := hHHi b (hH' b hb)
      rcases hcov2 a b ha1 hb1 hab with h | h
      · exact ha2 (mem_union_right _ h)
      · exact hb2 (mem_union_right _ h)
  right; right
  push_neg at hH hL
  set u : Fin m → V := fun t => (L.equivFin.symm (Fin.castLE hL t)).1
  set z : Fin m → V := fun t => (H.equivFin.symm (Fin.castLE hH t)).1
  have huL : ∀ t, u t ∈ L := fun t => (L.equivFin.symm (Fin.castLE hL t)).2
  have hzH : ∀ t, z t ∈ H := fun t => (H.equivFin.symm (Fin.castLE hH t)).2
  have hdu : ∀ t, 4 * (dg (u t) + 1) < n := fun t => by
    have := huL t; simp only [L, mem_sdiff, mem_filter, mem_univ, true_and] at this; exact this.1
  have hdz : ∀ t, 3 * n < 4 * dg (z t) := fun t => by
    have := hzH t; simp only [H, mem_sdiff, mem_filter, mem_univ, true_and] at this; exact this.1
  refine ⟨u, z, enc_mk u z (Subtype.val_injective.comp
      (L.equivFin.symm.injective.comp (Fin.castLE_injective hL)))
    (Subtype.val_injective.comp (H.equivFin.symm.injective.comp (Fin.castLE_injective hH))) ?_, ?_⟩
  · intro s t h
    have h1 := hdu s
    have h2 := hdz t
    rw [h] at h1
    omega
  · intro t
    have h1 := hdu t
    have h2 := hdz t
    have : (3 * n : ℝ) < 4 * dg (z t) := by exact_mod_cast h2
    have : (4 * (dg (u t) + 1) : ℝ) < n := by exact_mod_cast h1
    show (dg (z t) : ℝ) - dg (u t) > n / 2
    linarith

end Classify

section Bad
variable {V : Type} [Fintype V] [DecidableEq V]

lemma mass_pair_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (W X : Finset V) (hX : X ⊆ W)
    (P : Finset V → Prop) [DecidablePred P] (hP : P X) :
    mass p W X ≤ ∑ Y ∈ W.powerset.filter P, mass p W Y :=
  single_le_sum (f := fun Y => mass p W Y) (fun Y _ => mass_nonneg p hp0 hp1 W Y)
    (mem_filter.mpr ⟨mem_powerset.mpr hX, hP⟩)

theorem lin_bad (k : ℕ) (hk : k ≤ Fintype.card V) (m : ℕ) (u z : Fin m → V)
    (he : Function.Injective (enc u z)) (h : ℕ) (hn : 2 * m < Fintype.card V) :
    (((univ.powersetCard k).filter fun S =>
        (univ.filter fun t => (S ∩ {u t, z t}).card = 1).card < h).card : ℝ) *
      (((Fintype.card V : ℝ) - (2 * m : ℕ)) / Fintype.card V) ^ (2 * m) ≤
      ((Fintype.card V).choose k : ℝ) * (2 ^ h * (1 - ((k : ℝ) / Fintype.card V *
        (1 - k / Fintype.card V)) / 2) ^ m) := by
  set p := (k : ℝ) / Fintype.card V
  have hn0 : (0:ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := by omega
    exact_mod_cast this
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hk
  set W : Fin m → Finset V := fun t => {u t, z t}
  have huz := enc_uz u z he
  have hu := enc_inj_u u z he
  have hz := enc_inj_z u z he
  have hd : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint W := by
    intro s _ t _ hst
    simp only [W, Function.onFun]
    rw [disjoint_iff_ne]
    intro a ha b hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => hst (hu h)
    · exact huz s t
    · exact fun h => huz t s h.symm
    · exact fun h => hst (hz h)
  have hcard : (univ.biUnion W).card = 2 * m := by
    rw [card_biUnion hd]
    simp only [W]
    rw [sum_congr rfl (fun t _ => card_pair (huz t t))]
    simp; ring
  have hc := slice_chernoff k hk univ W hd (by omega) (fun t X => X.card = 1) (p * (1 - p))
    (fun t _ => by
      have := mass_pair_le p hp0 hp1 (W t) {u t} (by simp [W]) (fun X => X.card = 1) (by simp)
      refine le_trans (le_of_eq ?_) this
      simp only [mass, W, card_singleton, card_pair (huz t t)]
      ring) h
  rw [hcard, card_univ, Fintype.card_fin] at hc
  push_cast at hc ⊢
  exact hc

theorem quad_bad (k : ℕ) (hk : k ≤ Fintype.card V) (m : ℕ) (u z : Fin m × Bool → V)
    (he : Function.Injective (enc u z)) (h : ℕ) (hn : 4 * m < Fintype.card V) :
    (((univ.powersetCard k).filter fun S =>
        (univ.filter fun t => (S ∩ {u (t, false), z (t, false)}).card = 1 ∧
          (S ∩ {u (t, true), z (t, true)}).card = 1).card < h).card : ℝ) *
      (((Fintype.card V : ℝ) - (4 * m : ℕ)) / Fintype.card V) ^ (4 * m) ≤
      ((Fintype.card V).choose k : ℝ) * (2 ^ h * (1 - (((k : ℝ) / Fintype.card V) ^ 2 *
        (1 - k / Fintype.card V) ^ 2) / 2) ^ m) := by
  set p := (k : ℝ) / Fintype.card V
  have hn0 : (0:ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := by omega
    exact_mod_cast this
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hk
  have hall : ∀ q q' : Fin m × Bool, ∀ b b' : Bool, enc u z (q, b) = enc u z (q', b') →
      q = q' ∧ b = b' := by
    intro q q' b b' hh
    have := he hh
    simp only [Prod.mk.injEq] at this
    exact this
  set P0 : Fin m → Finset V := fun t => {u (t, false), z (t, false)}
  set P1 : Fin m → Finset V := fun t => {u (t, true), z (t, true)}
  set W : Fin m → Finset V := fun t => P0 t ∪ P1 t
  have hd : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint W := by
    intro s _ t _ hst
    simp only [W, P0, P1, Function.onFun]
    rw [disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    simp only [mem_union, mem_insert, mem_singleton] at ha hb
    have key : ∀ (c d : Bool) (b1 b2 : Bool), enc u z ((s, c), b1) = enc u z ((t, d), b2) → False := by
      intro c d b1 b2 hh
      exact hst (congrArg Prod.fst (hall _ _ _ _ hh).1)
    rcases ha with (ha | ha) | (ha | ha) <;> rcases hb with (hb | hb) | (hb | hb) <;>
      first
      | exact key false false false false (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key false false false true (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key false false true false (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key false false true true (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key false true false false (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key false true false true (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key false true true false (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key false true true true (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key true false false false (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key true false false true (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key true false true false (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key true false true true (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key true true false false (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key true true false true (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key true true true false (by simp only [enc]; rw [← ha, ← hb]; rfl)
      | exact key true true true true (by simp only [enc]; rw [← ha, ← hb]; rfl)
  have hne : ∀ (q q' : Fin m × Bool) (b b' : Bool), (q, b) ≠ (q', b') → enc u z (q, b) ≠ enc u z (q', b') :=
    fun q q' b b' h hh => h (he hh)
  have n1 : ∀ t, u (t, false) ≠ z (t, false) := fun t => hne (t, false) (t, false) false true (by simp)
  have n2 : ∀ t, u (t, true) ≠ z (t, true) := fun t => hne (t, true) (t, true) false true (by simp)
  have n3 : ∀ t, u (t, false) ≠ u (t, true) := fun t => hne (t, false) (t, true) false false (by simp)
  have n4 : ∀ t, u (t, false) ≠ z (t, true) := fun t => hne (t, false) (t, true) false true (by simp)
  have n5 : ∀ t, z (t, false) ≠ u (t, true) := fun t => hne (t, false) (t, true) true false (by simp)
  have n6 : ∀ t, z (t, false) ≠ z (t, true) := fun t => hne (t, false) (t, true) true true (by simp)
  have hdis : ∀ t, Disjoint (P0 t) (P1 t) := by
    intro t
    rw [disjoint_iff_ne]; intro a ha b hb
    simp only [P0, P1, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [n3 t, n4 t, n5 t, n6 t]
  have hW4 : ∀ t, (W t).card = 4 := by
    intro t
    simp only [W]
    rw [card_union_of_disjoint (hdis t)]
    simp only [P0, P1]
    rw [card_pair (n1 t), card_pair (n2 t)]
  have hcard : (univ.biUnion W).card = 4 * m := by
    rw [card_biUnion hd, sum_congr rfl (fun t _ => hW4 t)]
    simp; ring
  set good : Fin m → Finset V → Prop := fun t X => (X ∩ P0 t).card = 1 ∧ (X ∩ P1 t).card = 1
  have hc := slice_chernoff k hk univ W hd (by omega) good (p ^ 2 * (1 - p) ^ 2)
    (fun t _ => by
      set X0 : Finset V := {u (t, false), u (t, true)}
      have hX0 : X0 ⊆ W t := by
        intro v hv
        simp only [X0, mem_insert, mem_singleton] at hv
        simp only [W, P0, P1, mem_union, mem_insert, mem_singleton]
        tauto
      have hg : good t X0 := by
        constructor
        · rw [card_eq_one]; refine ⟨u (t, false), ?_⟩
          ext v; simp only [X0, P0, mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2 | h2⟩
            · exact h1
            · exact absurd (h1.symm.trans h2) (n1 t)
            · exact absurd (h2.symm.trans h1) (n3 t)
            · exact absurd (h2.symm.trans h1) (n5 t)
          · intro h; exact ⟨Or.inl h, Or.inl h⟩
        · rw [card_eq_one]; refine ⟨u (t, true), ?_⟩
          ext v; simp only [X0, P1, mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2 | h2⟩
            · exact absurd (h1.symm.trans h2) (n3 t)
            · exact absurd (h1.symm.trans h2) (n4 t)
            · exact h1
            · exact absurd (h1.symm.trans h2) (n2 t)
          · intro h; exact ⟨Or.inr h, Or.inl h⟩
      have := mass_pair_le p hp0 hp1 (W t) X0 hX0 (good t) hg
      refine le_trans (le_of_eq ?_) this
      simp only [mass, X0, hW4 t]
      rw [card_pair (n3 t)]) h
  rw [hcard, card_univ, Fintype.card_fin] at hc
  have hfil : ((univ.powersetCard k).filter fun S =>
        (univ.filter fun t => good t (S ∩ W t)).card < h) =
      ((univ.powersetCard k).filter fun S =>
        (univ.filter fun t => (S ∩ {u (t, false), z (t, false)}).card = 1 ∧
          (S ∩ {u (t, true), z (t, true)}).card = 1).card < h) := by
    apply filter_congr; intro S _
    have : ∀ t, good t (S ∩ W t) ↔ ((S ∩ {u (t, false), z (t, false)}).card = 1 ∧
          (S ∩ {u (t, true), z (t, true)}).card = 1) := by
      intro t
      simp only [good]
      rw [inter_assoc, inter_eq_right.mpr (subset_union_left : P0 t ⊆ W t), inter_assoc,
        inter_eq_right.mpr (subset_union_right : P1 t ⊆ W t)]
    simp only [this]
  rw [hfil] at hc
  push_cast at hc ⊢
  exact hc

end Bad
section Consts

lemma exists_R (ε : ℝ) (hε : 0 < ε) : ∃ R : ℕ, 16 ≤ R ∧
    Real.exp (1 / R) / Real.exp 1 ≤ 1 / Real.exp 1 + ε / 4 := by
  refine ⟨⌈4 / ε⌉₊ + 17, by omega, ?_⟩
  set R : ℕ := ⌈4 / ε⌉₊ + 17
  have hR : (4 / ε + 17 : ℝ) ≤ R := by
    have := Nat.le_ceil (4 / ε)
    simp only [R]; push_cast; linarith
  have hR1 : (1:ℝ) < R := by have : 0 < 4 / ε := by positivity
                             linarith
  have hx0 : (0:ℝ) < 1 / R := by positivity
  have hx1 : (1:ℝ) / R < 1 := by rw [div_lt_one (by linarith)]; exact hR1
  have hb := Real.exp_bound_div_one_sub_of_interval' hx0 hx1
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  rw [div_le_iff₀ he]
  have : 1 / (1 - 1 / (R:ℝ)) = 1 + 1 / (R - 1) := by
    have h0 : (R:ℝ) - 1 ≠ 0 := by linarith
    have h0' : (R:ℝ) ≠ 0 := by linarith
    have e1 : 1 - 1 / (R:ℝ) = (R - 1) / R := by field_simp
    have e2 : 1 + 1 / ((R:ℝ) - 1) = R / (R - 1) := by field_simp; ring
    rw [e1, e2, one_div_div]
  rw [this] at hb
  have h2 : 1 / ((R:ℝ) - 1) ≤ ε / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have : 4 / ε * ε = 4 := by field_simp
    nlinarith
  have : (1 / Real.exp 1 + ε / 4) * Real.exp 1 = 1 + ε / 4 * Real.exp 1 := by field_simp
  rw [this]
  nlinarith

lemma exists_m (c A η : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) (hη : 0 < η) :
    ∃ m0 : ℕ, ∀ m ≥ m0, A * c ^ m ≤ η := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
  have : Filter.Tendsto (fun m : ℕ => A * c ^ m) Filter.atTop (nhds 0) := by
    simpa using ht.const_mul A
  have hev := (this.eventually (Iic_mem_nhds hη))
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp hev
  exact ⟨m0, fun m hm => hm0 m hm⟩

lemma ratio_half (n w : ℕ) (hn : 0 < n) (hw : 2 * w * w ≤ n) :
    (1:ℝ) / 2 ≤ (((n:ℝ) - w) / n) ^ w := by
  have hwn : w ≤ n := by nlinarith
  refine le_trans ?_ (ratio_ge n w hn hwn)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : (w:ℝ) ^ 2 / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn']
    have : (2 * w * w : ℝ) ≤ n := by exact_mod_cast hw
    nlinarith
  linarith

lemma fin_Q (ε cnt bad C δ η r : ℝ) (hε : 0 < ε) (hC : 0 ≤ C) (h1 : cnt ≤ δ * C + bad)
    (h2 : bad * r ≤ C * η) (hr : 1 / 2 ≤ r) (hδ : δ ≤ ε / 8) (hη : η ≤ ε / 16) :
    cnt ≤ (1 / Real.exp 1 + ε) * C := by
  have he : 0 < 1 / Real.exp 1 := by positivity
  have hb : bad ≤ C * ε / 8 := by
    have hb0 : bad * (1 / 2) ≤ bad * r ∨ bad < 0 := by
      by_cases h : 0 ≤ bad
      · left; exact mul_le_mul_of_nonneg_left hr h
      · right; linarith
    rcases hb0 with hb0 | hb0
    · nlinarith
    · nlinarith
  nlinarith

lemma fin_C (ε cnt C a r b : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 0 ≤ C)
    (ha : a ≤ 1 / Real.exp 1 + ε / 4) (ha0 : 0 ≤ a) (hr : 1 - ε / 4 ≤ r) (hr0 : 0 < r)
    (h1 : cnt ≤ C * a / r + b) (hb : b ≤ ε / 4 / 4 * C) :
    cnt ≤ (1 / Real.exp 1 + ε) * C := by
  have he1 : 1 / Real.exp 1 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.add_one_le_exp 1; linarith
  have ha1 : a ≤ 1 := by linarith
  have key : a / r ≤ a + ε / 2 := by
    rw [div_le_iff₀ hr0]
    nlinarith
  have : C * a / r ≤ C * (a + ε / 2) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left key hC
  nlinarith

end Consts
section Core

lemma fin_L (ε cnt bad d C δ η r : ℝ) (hε : 0 < ε) (hC : 0 ≤ C) (h1 : cnt ≤ δ * C + bad + d)
    (h2 : bad * r ≤ C * η) (hr : 1 / 2 ≤ r) (hδ : δ ≤ ε / 8) (hη : η ≤ ε / 16)
    (hd : d ≤ ε / 16 * C) : cnt ≤ (1 / Real.exp 1 + ε) * C := by
  have he : 0 < 1 / Real.exp 1 := by positivity
  have hb : bad ≤ C * ε / 8 := by
    by_cases h : 0 ≤ bad
    · have : bad * (1 / 2) ≤ bad * r := mul_le_mul_of_nonneg_left hr h
      nlinarith
    · push_neg at h; nlinarith
  nlinarith

lemma dev_bound {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (hk : k ≤ Fintype.card V)
    (hk0 : 0 < k) (T : Finset V) :
    (((univ.powersetCard k).filter fun S =>
        (k : ℝ) / 8 ≤ |((S ∩ T).card : ℝ) - k * T.card / Fintype.card V|).card : ℝ) ≤
      64 * (Fintype.card V).choose k / k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have h := cheb k hk T (k / 8) (by positivity)
  have hn : (0:ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := lt_of_lt_of_le hk0 hk
    exact_mod_cast this
  have hT : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
  have h2 : (k : ℝ) * T.card / Fintype.card V ≤ k := by
    rw [div_le_iff₀ hn]; nlinarith
  have hC : (0:ℝ) ≤ (Fintype.card V).choose k := by positivity
  rw [le_div_iff₀ hk']
  have : (((univ.powersetCard k).filter fun S =>
        (k : ℝ) / 8 ≤ |((S ∩ T).card : ℝ) - k * T.card / Fintype.card V|).card : ℝ) * (k / 8) ^ 2
      ≤ (Fintype.card V).choose k * k := le_trans h (mul_le_mul_of_nonneg_left h2 hC)
  nlinarith

theorem core (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) : ∃ R : ℕ, 16 ≤ R ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = R * k →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ), 0 < L → L < (k : ℝ) * k - k →
    (((univ.powersetCard k).filter fun S => er G S = L).card : ℝ) ≤
      (1 / Real.exp 1 + ε) * (Fintype.card V).choose k := by
  obtain ⟨R, hR16, hRe⟩ := exists_R ε hε
  refine ⟨R, hR16, ?_⟩
  set p : ℝ := 1 / R
  have hRpos : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR16' : (16:ℝ) ≤ R := by exact_mod_cast hR16
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 / 16 := by
    simp only [p]; rw [div_le_div_iff₀ hRpos (by norm_num)]; linarith
  set δ := ε / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := quadLO δ hδ
  obtain ⟨M1, hM1⟩ := combLO δ hδ
  set qQ := p ^ 2 * (1 - p) ^ 2
  set qL := p * (1 - p)
  have hp1' : 0 < 1 - p := by linarith
  have hqQ0 : 0 < qQ := by positivity
  have hqQ1 : qQ ≤ 1 := by
    have : p ^ 2 ≤ 1 := by nlinarith
    have : (1 - p) ^ 2 ≤ 1 := by nlinarith
    simp only [qQ]; nlinarith
  have hqL0 : 0 < qL := by simp only [qL]; nlinarith
  have hqL1 : qL ≤ 1 := by simp only [qL]; nlinarith
  obtain ⟨mQ, hmQ⟩ := exists_m (1 - qQ / 2) (2 ^ M) (ε / 16) (by linarith) (by linarith)
    (by positivity)
  obtain ⟨mL, hmL⟩ := exists_m (1 - qL / 2) (2 ^ M1) (ε / 16) (by linarith) (by linarith)
    (by positivity)
  set m := max (max mQ mL) 1
  have hmQ' := hmQ m (le_trans (le_max_left _ _) (le_max_left _ _))
  have hmL' := hmL m (le_trans (le_max_right _ _) (le_max_left _ _))
  set B := 5 * m
  set ε' := ε / 4
  set zB := B * (1 + Dsq B (64 * B / (ε' * p)) B)
  set K : ℕ := 16 * m + ⌈2048 * m / ε⌉₊ + (32 * m * m + 16 * m + 16) + ⌈4 * zB * zB / ε⌉₊ + zB + 1
  refine ⟨K, ?_⟩
  intro k hk V _ _ hV G _ L hL0 hL1
  set n := Fintype.card V
  have hkn : k ≤ n := by rw [hV]; nlinarith
  have hKk : K ≤ n := le_trans hk hkn
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hpk : (k : ℝ) / n = p := by
    rw [hV]; push_cast; simp only [p]; field_simp
  set C := ((n.choose k : ℕ) : ℝ)
  have hC : 0 ≤ C := by positivity
  have c1 : 16 * m + 16 ≤ n := by omega
  have c2 : 16 * (m : ℝ) ≤ k := by exact_mod_cast (by omega : 16 * m ≤ k)
  have hK3 : 32 * m * m ≤ n := le_trans (by simp only [K]; omega) hKk
  have c3 : 2 * (4 * m) * (4 * m) ≤ n := by
    have : 2 * (4 * m) * (4 * m) = 32 * m * m := by ring
    omega
  have c3' : 2 * (2 * m) * (2 * m) ≤ n := by
    have : 2 * (2 * m) * (2 * m) ≤ 32 * m * m := by nlinarith
    omega
  have c4 : zB < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have c5 : 1 - ε / 4 ≤ (((n : ℝ) - zB) / n) ^ zB := by
    refine le_trans ?_ (ratio_ge n zB (by omega) c4.le)
    have h1 := Nat.le_ceil (4 * zB * zB / ε)
    have h2 : ((⌈4 * zB * zB / ε⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈4 * zB * zB / ε⌉₊ ≤ n)
    have h3 : (zB : ℝ) ^ 2 / n ≤ ε / 4 := by
      rw [div_le_iff₀ hn']
      have : 4 * (zB : ℝ) * zB / ε * ε = 4 * zB * zB := by field_simp
      nlinarith
    linarith
  have c6 : 128 * (m : ℝ) / k ≤ ε / 16 := by
    have h1 := Nat.le_ceil (2048 * m / ε)
    have h2 : ((⌈2048 * m / ε⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : ⌈2048 * m / ε⌉₊ ≤ k)
    rw [div_le_iff₀ hk']
    have : 2048 * (m : ℝ) / ε * ε = 2048 * m := by field_simp
    nlinarith
  -- the case of a quadratic witness, for G or its complement and any level
  have caseQ : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (∃ u z : Fin m × Bool → V, Function.Injective (enc u z) ∧ ∀ t, H.Adj (u (t, false)) (u (t, true)) ∧
        ¬ H.Adj (z (t, false)) (u (t, true)) ∧ ¬ H.Adj (u (t, false)) (z (t, true))) →
      ∀ l : ℝ, (((univ.powersetCard k).filter fun S => er H S = l).card : ℝ) ≤
        (1 / Real.exp 1 + ε) * C := by
    intro H _ ⟨u, z, he, hadj⟩ l
    have h1 := quad_case δ hδ M hM H k m u z he hadj l
    have h2 := quad_bad k hkn m u z he M (by omega)
    rw [hpk] at h2
    have hr := ratio_half n (4 * m) (by omega) c3
    exact fin_Q ε _ _ C δ _ _ hε hC h1 h2 hr le_rfl hmQ'
  have caseC : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (∃ Cv : Finset V, Cv.card ≤ 5 * m ∧ ∀ a b, H.Adj a b → a ∈ Cv ∨ b ∈ Cv) →
      ∀ l : ℝ, 0 < l → (((univ.powersetCard k).filter fun S => er H S = l).card : ℝ) ≤
        (1 / Real.exp 1 + ε) * C := by
    intro H _ ⟨Cv, hCv, hcov⟩ l hl
    have h1 := cover_case H k hkn p hpk.symm hp0 B ε' (by positivity) Cv hCv hcov c4
      (Real.exp p / Real.exp 1) (by positivity) (fun d hd => binBound p hp0.le (by linarith) d hd) l hl
    have hr0 : 0 < (((n : ℝ) - zB) / n) ^ zB := by
      apply pow_pos; apply div_pos _ hn'
      have : (zB : ℝ) < n := by exact_mod_cast c4
      linarith
    exact fin_C ε _ C (Real.exp p / Real.exp 1) _ _ hε hε1 hC hRe (by positivity) c5 hr0 h1 le_rfl
  have hcomp : (((univ.powersetCard k).filter fun S => er G S = L).card : ℝ) =
      (((univ.powersetCard k).filter fun S => er Gᶜ S = (k : ℝ) * k - k - L).card : ℝ) := by
    congr 2
    apply filter_congr
    intro S hS
    rw [er_compl, (mem_powersetCard.mp hS).2]
    constructor <;> intro h <;> linarith
  rcases classify G m c1 with hQ | hQc | hCv | hCvc | hLin
  · exact caseQ G hQ L
  · rw [hcomp]; exact caseQ Gᶜ hQc _
  · exact caseC G hCv L hL0
  · rw [hcomp]; exact caseC Gᶜ hCvc _ (by linarith)
  · obtain ⟨u, z, he, hdeg⟩ := hLin
    have h1 := lin_case δ hδ M1 hM1 G k hkn m u z he hdeg c2 L
    have h2 := lin_bad k hkn m u z he M1 (by omega)
    rw [hpk] at h2
    have hr := ratio_half n (2 * m) (by omega) c3'
    have hW : (univ.image (enc u z)).card = 2 * m := by
      rw [card_image_of_injective _ he]; simp; ring
    have hd : ∑ v ∈ univ.image (enc u z), (((univ.powersetCard k).filter fun S =>
        (k : ℝ) / 8 ≤ |((S ∩ (univ.filter (G.Adj v) \ univ.image (enc u z))).card : ℝ) -
          k * (univ.filter (G.Adj v) \ univ.image (enc u z)).card / Fintype.card V|).card : ℝ) ≤
        ε / 16 * C := by
      refine le_trans (sum_le_sum (fun v _ => dev_bound k hkn hk0 _)) ?_
      rw [sum_const, hW, nsmul_eq_mul]
      push_cast
      have : (2 * m : ℝ) * (64 * C / k) = 128 * m / k * C := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right c6 hC
    exact fin_L ε _ _ _ C δ _ _ hε hC h1 h2 hr le_rfl hmL' hd

end Core

section Avg
variable {V : Type} [Fintype V] [DecidableEq V]

lemma er_map {V' : Type} [Fintype V'] [DecidableEq V'] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V' ↪ V) (S : Finset V') : er G (S.map f) = er (G.comap f) S := by
  rw [er_card, er_card]
  congr 1
  symm
  apply card_bij (fun q _ => (f q.1, f q.2))
  · intro q hq
    simp only [mem_filter, mem_product, mem_map, SimpleGraph.comap_adj] at hq ⊢
    exact ⟨⟨⟨q.1, hq.1.1, rfl⟩, ⟨q.2, hq.1.2, rfl⟩⟩, hq.2⟩
  · intro q1 _ q2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (f.injective h.1) (f.injective h.2)
  · intro q hq
    simp only [mem_filter, mem_product, mem_map] at hq
    obtain ⟨⟨⟨a, ha, hqa⟩, ⟨b, hb, hqb⟩⟩, hadj⟩ := hq
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [mem_filter, mem_product, SimpleGraph.comap_adj]
      rw [hqa, hqb]; exact ⟨⟨ha, hb⟩, hadj⟩
    · simp [hqa, hqb]

theorem avg (G : SimpleGraph V) [DecidableRel G.Adj] (k w : ℕ) (hkw : k ≤ w)
    (hwn : w ≤ Fintype.card V) (L c : ℝ) (hc : 0 ≤ c)
    (h : ∀ W ∈ univ.powersetCard w,
      (((W.powersetCard k).filter fun S => er G S = L).card : ℝ) ≤ c * w.choose k) :
    (((univ.powersetCard k).filter fun S => er G S = L).card : ℝ) ≤
      c * (Fintype.card V).choose k := by
  set n := Fintype.card V
  set A := (univ.powersetCard k).filter fun S => er G S = L
  have hW : ∀ W : Finset V, (W.powersetCard k).filter (fun S => er G S = L) =
      A.filter (fun S => S ⊆ W) := by
    intro W; ext S
    simp only [A, mem_filter, mem_powersetCard, subset_univ, true_and]; tauto
  have hfib : ∀ S ∈ A, ((univ.powersetCard w).filter fun W => S ⊆ W).card =
      (n - k).choose (w - k) := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have := slice_fiber w S S (subset_refl S) (by omega)
    rw [hSk] at this
    rw [← this]
    congr 1
    apply filter_congr; intro W _
    exact inter_eq_right.symm
  have hdc : ∑ W ∈ univ.powersetCard w, ((W.powersetCard k).filter fun S => er G S = L).card =
      A.card * (n - k).choose (w - k) := by
    simp only [hW, card_filter]
    rw [sum_comm]
    rw [sum_congr rfl (fun S hS => by rw [← card_filter, hfib S hS])]
    rw [sum_const, smul_eq_mul]
  have hsum : (∑ W ∈ univ.powersetCard w,
      (((W.powersetCard k).filter fun S => er G S = L).card : ℝ)) ≤
      ∑ W ∈ univ.powersetCard w, c * w.choose k := sum_le_sum h
  rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul] at hsum
  have hdc' : (∑ W ∈ univ.powersetCard w,
      (((W.powersetCard k).filter fun S => er G S = L).card : ℝ)) =
      (A.card : ℝ) * (n - k).choose (w - k) := by exact_mod_cast hdc
  rw [hdc'] at hsum
  have hcm : (n.choose w : ℝ) * w.choose k = n.choose k * (n - k).choose (w - k) := by
    exact_mod_cast Nat.choose_mul hkw
  have hpos : (0:ℝ) < (n - k).choose (w - k) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have : (A.card : ℝ) * (n - k).choose (w - k) ≤ c * n.choose k * (n - k).choose (w - k) := by
    calc _ ≤ _ := hsum
      _ = c * (n.choose w * w.choose k) := by ring
      _ = _ := by rw [hcm]; ring
  exact le_of_mul_le_mul_right this hpos

end Avg

theorem final_thm : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ ℓ : ℕ, 0 < ℓ → ℓ < k.choose 2 →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ((((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S => inducedEdges G S = ℓ).card
      : ℝ) ≤ (1 / Real.exp 1 + ε) * n.choose k := by
  intro ε hε
  set ε0 := min ε (1 / 2)
  obtain ⟨R, hR, K, hK⟩ := core ε0 (lt_min hε (by norm_num)) (min_le_right _ _)
  refine ⟨K, fun k hk => ⟨R * k, fun n hn ℓ hℓ0 hℓ1 G _ => ?_⟩⟩
  have hcount : ((univ : Finset (Fin n)).powersetCard k).filter (fun S => inducedEdges G S = ℓ) =
      ((univ : Finset (Fin n)).powersetCard k).filter (fun S => er G S = 2 * (ℓ : ℝ)) := by
    apply filter_congr; intro S _
    rw [two_induced]
    constructor
    · intro h; rw [h]
    · intro h
      have : (inducedEdges G S : ℝ) = ℓ := by linarith
      exact_mod_cast this
  rw [hcount]
  have hL0 : (0:ℝ) < 2 * (ℓ : ℝ) := by
    have : (0:ℝ) < ℓ := by exact_mod_cast hℓ0
    linarith
  have hk1 : 1 ≤ k := by
    by_contra h; push_neg at h
    have : k = 0 := by omega
    subst this; simp at hℓ1
  have hL1 : 2 * (ℓ : ℝ) < (k : ℝ) * k - k := by
    have h1 : 2 * ℓ < k * (k - 1) := by
      rw [Nat.choose_two_right] at hℓ1
      have := Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
      omega
    have h2 : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * k - k := by
      rw [Nat.cast_mul, Nat.cast_sub hk1]; push_cast; ring
    have : ((2 * ℓ : ℕ) : ℝ) < ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast h1
    rw [h2] at this; push_cast at this; exact this
  have hRk : k ≤ R * k := by nlinarith
  have hc0 : (0:ℝ) ≤ 1 / Real.exp 1 + ε0 := by
    have : 0 < ε0 := lt_min hε (by norm_num)
    positivity
  have := avg G k (R * k) hRk (by simpa using hn) (2 * (ℓ : ℝ)) (1 / Real.exp 1 + ε0) hc0
    (fun W hW => by
      have hWc : Fintype.card W = R * k := by
        rw [Fintype.card_coe]; exact (mem_powersetCard.mp hW).2
      have hc := hK k hk hWc (G.comap (Function.Embedding.subtype (· ∈ W))) (2 * (ℓ : ℝ)) hL0 hL1
      rw [hWc] at hc
      refine le_trans (le_of_eq ?_) hc
      congr 1
      apply card_nbij' (fun S => S.subtype (· ∈ W)) (fun S' => S'.map (Function.Embedding.subtype _))
      · intro S hS
        simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hS ⊢
        refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
        · rw [← hS.1.2, ← card_map (Function.Embedding.subtype (· ∈ W)), subtype_map_of_mem]
          exact fun x hx => hS.1.1 hx
        · rw [← er_map, subtype_map_of_mem (fun x hx => hS.1.1 hx)]; exact hS.2
      · intro S hS
        simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hS ⊢
        refine ⟨⟨?_, by rw [card_map]; exact hS.1.2⟩, by rw [er_map]; exact hS.2⟩
        intro x hx
        obtain ⟨y, _, rfl⟩ := mem_map.mp hx
        exact y.2
      · intro S hS
        simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hS
        exact subtype_map_of_mem (fun x hx => hS.1.1 hx)
      · intro S _
        ext x
        simp)
  refine le_trans this ?_
  rw [Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have : ε0 ≤ ε := min_le_left _ _
  linarith

end OMA.S_arxiv_1805_06848_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06848_c2.main :=
  OMA.S_arxiv_1805_06848_c2.final_thm
