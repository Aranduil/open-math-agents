import OMAStatements.S_mo_236677_c2

open OMA.S_mo_236677_c2

namespace OMA.P_mo_236677_c2

section FieldConstruction

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
private lemma ringChar_ne_two_of_odd_card (hodd : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro h2
  have : CharP F 2 := by rw [← h2]; exact ringChar.charP F
  obtain ⟨k, hk⟩ := hodd
  have hdvd : 2 ∣ Fintype.card F := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨r, hr⟩ := FiniteField.card F 2
    rw [hr.2]; exact dvd_pow_self 2 r.ne_zero
  omega

private lemma quadChar_mul_shift_sum (hF2 : ringChar F ≠ 2) (a b : F) (hab : a ≠ b) :
    ∑ i : F, quadraticChar F (a - i) * quadraticChar F (b - i) = -1 := by
  let d : F := b - a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  -- Reindex t = a - i
  have hreidx : ∑ i : F, quadraticChar F (a - i) * quadraticChar F (b - i) =
      ∑ t : F, quadraticChar F t * quadraticChar F (t + d) := by
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun i => ?_
    simp [d]
  rw [hreidx]
  have h0 : quadraticChar F 0 = 0 := quadraticChar_zero
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)), h0, zero_mul, zero_add]
  have hterm : ∀ t ∈ Finset.univ.erase (0 : F),
      quadraticChar F t * quadraticChar F (t + d) = quadraticChar F (1 + d * t⁻¹) := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have hsq : quadraticChar F t * quadraticChar F t = 1 := by
      rw [← sq, quadraticChar_sq_one ht0]
    have hrew : t + d = t * (1 + d * t⁻¹) := by field_simp [ht0]
    rw [hrew, map_mul, ← mul_assoc, hsq, one_mul]
  rw [Finset.sum_congr rfl hterm]
  -- Bijection t ↦ 1 + d * t⁻¹ from F \ {0} to F \ {1}
  have hbij : ∑ t ∈ Finset.univ.erase (0 : F), quadraticChar F (1 + d * t⁻¹) =
      ∑ z ∈ Finset.univ.erase (1 : F), quadraticChar F z := by
    refine Finset.sum_bij (fun t _ => 1 + d * t⁻¹) ?_ ?_ ?_ ?_
    · intro t ht
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      exact Finset.mem_erase.mpr ⟨by
        intro h1
        have : d * t⁻¹ = 0 := by linear_combination h1
        exact (mul_ne_zero hd (inv_ne_zero ht0)) this, Finset.mem_univ _⟩
    · intro t₁ h₁ t₂ h₂ heq
      have ht1 : t₁ ≠ 0 := (Finset.mem_erase.mp h₁).1
      have ht2 : t₂ ≠ 0 := (Finset.mem_erase.mp h₂).1
      have hmul : d * t₁⁻¹ = d * t₂⁻¹ := add_left_cancel heq
      exact inv_injective (mul_left_cancel₀ hd hmul)
    · intro z hz
      have hz1 : z ≠ 1 := (Finset.mem_erase.mp hz).1
      have hzd : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      refine ⟨d * (z - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hd (inv_ne_zero hzd),
        Finset.mem_univ _⟩, ?_⟩
      field_simp [hd, hzd]; ring
    · intro _ _; rfl
  rw [hbij]
  have htot := quadraticChar_sum_zero hF2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : F)), map_one] at htot
  omega

/-- The sign matrix entry `u (b, i) x ∈ {-1, 1}`. -/
private noncomputable def u (r : Bool × F) (x : Option F) : ℤ :=
  match x with
  | none => if r.1 then 1 else -1
  | some j => if j = r.2 then (if r.1 then -1 else 1) else quadraticChar F (j - r.2)

private lemma u_eq_one_or_neg_one (r : Bool × F) (x : Option F) :
    u r x = 1 ∨ u r x = -1 := by
  cases x with
  | none => cases r.1 <;> simp [u]
  | some j =>
    by_cases h : j = r.2
    · cases r.1 <;> simp [u, h]
    · simp only [u, h, ↓reduceIte]
      have hne : j - r.2 ≠ 0 := sub_ne_zero.mpr h
      have hsq : quadraticChar F (j - r.2) ^ 2 = 1 := quadraticChar_sq_one hne
      have : (quadraticChar F (j - r.2) - 1) * (quadraticChar F (j - r.2) + 1) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp this with h1 | h2
      · left; omega
      · right; omega

private lemma u_sum_zero (hF2 : ringChar F ≠ 2) (r : Bool × F) :
    ∑ x : Option F, u r x = 0 := by
  rw [Fintype.sum_option]
  have h1 : ∑ j : F, (if j = r.2 then (if r.1 then (-1 : ℤ) else 1)
      else quadraticChar F (j - r.2)) =
      (if r.1 then (-1 : ℤ) else 1) + ∑ j ∈ Finset.univ.erase r.2, quadraticChar F (j - r.2) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r.2)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  have h2 : ∑ j ∈ Finset.univ.erase r.2, quadraticChar F (j - r.2) = 0 := by
    have htot := quadraticChar_sum_zero hF2
    have hre : ∑ j : F, quadraticChar F (j - r.2) = ∑ t : F, quadraticChar F t :=
      Fintype.sum_equiv (Equiv.subRight r.2) _ _ fun _ => rfl
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r.2), sub_self,
        quadraticChar_zero, zero_add] at hre
    omega
  simp only [u, h1, h2, add_zero]
  cases r.1 <;> norm_num

private lemma u_col_ip (hF2 : ringChar F ≠ 2) (x y : Option F) (hxy : x ≠ y) :
    ∑ r : Bool × F, u r x * u r y = -2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases x with
  | none =>
    cases y with
    | none => exact (hxy rfl).elim
    | some j =>
      have ht : ∑ i : F, u (true, i) none * u (true, i) (some j) +
          ∑ i : F, u (false, i) none * u (false, i) (some j) =
          ∑ i : F, (if j = i then (-2 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : j = i <;> simp [u, h]
      rw [ht]; simp
  | some j =>
    cases y with
    | none =>
      have ht : ∑ i : F, u (true, i) (some j) * u (true, i) none +
          ∑ i : F, u (false, i) (some j) * u (false, i) none =
          ∑ i : F, (if j = i then (-2 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : j = i <;> simp [u, h]
      rw [ht]; simp
    | some k =>
      have hjk : j ≠ k := fun h => hxy (congrArg some h)
      have ht : ∑ i : F, u (true, i) (some j) * u (true, i) (some k) +
          ∑ i : F, u (false, i) (some j) * u (false, i) (some k) =
          2 * ∑ i : F, quadraticChar F (j - i) * quadraticChar F (k - i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hji : j = i
        · subst hji; simp [u, hjk.symm]
        · by_cases hki : k = i
          · subst hki; simp [u, hji]
          · simp [u, hji, hki]; ring
      rw [ht, quadChar_mul_shift_sum hF2 j k hjk]
      norm_num

private noncomputable def mkBlock (p : Bool × (Bool × F)) : Finset (Option F) :=
  let sgn : ℤ := if p.1 then 1 else -1
  Finset.univ.filter fun x => u p.2 x = sgn

private lemma mkBlock_compl (p : Bool × (Bool × F)) :
    (mkBlock p)ᶜ = mkBlock (!p.1, p.2) := by
  ext x
  simp only [Finset.mem_compl, mkBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases u_eq_one_or_neg_one p.2 x with h | h <;> cases p.1 <;> simp [h]

private lemma mkBlock_injective (hF2 : ringChar F ≠ 2) (hq : 5 ≤ Fintype.card F) :
    Function.Injective (mkBlock (F := F)) := by
  intro ⟨s1, b1, i1⟩ ⟨s2, b2, i2⟩ heq
  have hmem : ∀ x : Option F,
      (u (b1, i1) x = if s1 then 1 else -1) ↔ (u (b2, i2) x = if s2 then 1 else -1) := by
    intro x
    have := Finset.ext_iff.mp heq x
    simpa [mkBlock] using this
  let c1 : ℤ := if s1 then 1 else -1
  let c2 : ℤ := if s2 then 1 else -1
  have hu_eq : ∀ x : Option F, c1 * u (b1, i1) x = c2 * u (b2, i2) x := by
    intro x
    have hx := hmem x
    rcases u_eq_one_or_neg_one (b1, i1) x with h1 | h1 <;>
      rcases u_eq_one_or_neg_one (b2, i2) x with h2 | h2 <;>
      cases s1 <;> cases s2 <;> simp_all [c1, c2]
  have hnone := hu_eq none
  have hs_eq : (c1 * (if b1 then 1 else -1)) = (c2 * (if b2 then 1 else -1)) := by
    simpa [u] using hnone
  by_cases hi : i1 = i2
  · subst hi
    by_cases hbb : b1 = b2
    · subst hbb
      have hcc : c1 = c2 := by
        cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg] at hs_eq <;> linarith
      have hs12 : s1 = s2 := by
        cases s1 <;> cases s2 <;> simp only [c1, c2, ↓reduceIte, Bool.false_eq_true] at hcc <;> first | rfl | norm_num at hcc
      subst hs12; rfl
    · -- b1 ≠ b2 implies c1 = -c2; pick any j ≠ i1 to contradict χ(j-i1) = -χ(j-i1)
      have hcc : c1 = -c2 := by
        cases b1 <;> cases b2 <;> simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg] at hs_eq <;>
          first | contradiction | linarith
      have hex : ∃ j : F, j ≠ i1 := by
        by_contra hall
        push Not at hall
        have hc1 : Fintype.card F ≤ 1 := by
          rw [Fintype.card_le_one_iff]; intro x y; rw [hall x, hall y]
        omega
      rcases hex with ⟨j, hj⟩
      have hxj := hu_eq (some j)
      simp only [u, hj, ↓reduceIte, hcc] at hxj
      have hz : quadraticChar F (j - i1) = 0 := by cases s2 <;> simp only [c2, ↓reduceIte, Bool.false_eq_true] at hxj <;> linarith
      have hsq : quadraticChar F (j - i1) ^ 2 = 1 := quadraticChar_sq_one (sub_ne_zero.mpr hj)
      rw [hz] at hsq; norm_num at hsq
  · -- i1 ≠ i2: compare ∑_j χ(j - i1) * χ(j - i2) = -1 with ±(q - 2)
    have hsum := quadChar_mul_shift_sum hF2 i1 i2 hi
    have hrew : ∑ j : F, quadraticChar F (i1 - j) * quadraticChar F (i2 - j) =
        ∑ j : F, quadraticChar F (j - i1) * quadraticChar F (j - i2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : i1 - j = (-1) * (j - i1) := by ring
      have h2 : i2 - j = (-1) * (j - i2) := by ring
      rw [h1, h2, map_mul, map_mul]
      have hsq : quadraticChar F (-1) * quadraticChar F (-1) = 1 := by
        rw [← map_mul]; norm_num
      have : (quadraticChar F (-1) * quadraticChar F (j - i1)) *
          (quadraticChar F (-1) * quadraticChar F (j - i2)) =
          (quadraticChar F (-1) * quadraticChar F (-1)) *
            (quadraticChar F (j - i1) * quadraticChar F (j - i2)) := by ring
      rw [this, hsq, one_mul]
    rw [hrew] at hsum
    have hprod_const : ∀ j ∈ (Finset.univ.erase i1).erase i2,
        quadraticChar F (j - i1) * quadraticChar F (j - i2) = c1 * c2 := by
      intro j hj
      have hj2 : j ≠ i2 := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hxj := hu_eq (some j)
      simp only [u, hj1, hj2, ↓reduceIte] at hxj
      have hsq1 : quadraticChar F (j - i1) ^ 2 = 1 := quadraticChar_sq_one (sub_ne_zero.mpr hj1)
      have hc2sq : c2 ^ 2 = 1 := by cases s2 <;> norm_num [c2]
      calc quadraticChar F (j - i1) * quadraticChar F (j - i2)
          = (c2 * c2) * (quadraticChar F (j - i1) * quadraticChar F (j - i2)) := by
              rw [show c2 * c2 = 1 by linear_combination hc2sq, one_mul]
        _ = c2 * quadraticChar F (j - i1) * (c2 * quadraticChar F (j - i2)) := by ring
        _ = c2 * quadraticChar F (j - i1) * (c1 * quadraticChar F (j - i1)) := by rw [← hxj]
        _ = (c1 * c2) * quadraticChar F (j - i1) ^ 2 := by ring
        _ = c1 * c2 := by rw [hsq1, mul_one]
    have hsum_val : ∑ j : F, quadraticChar F (j - i1) * quadraticChar F (j - i2) =
        ((Fintype.card F : ℤ) - 2) * (c1 * c2) := by
      have hi2_mem : i2 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1),
          ← Finset.add_sum_erase (Finset.univ.erase i1) _ hi2_mem]
      simp only [sub_self, quadraticChar_zero, zero_mul, mul_zero, zero_add]
      rw [Finset.sum_congr rfl hprod_const, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.erase i1).erase i2).card = Fintype.card F - 2 := by
        rw [Finset.card_erase_of_mem hi2_mem, Finset.card_erase_of_mem (Finset.mem_univ i1),
            Finset.card_univ]
        omega
      rw [hcard, Nat.cast_sub (by omega : 2 ≤ Fintype.card F)]
      norm_num
    rw [hsum_val] at hsum
    have hcc : c1 * c2 = 1 ∨ c1 * c2 = -1 := by cases s1 <;> cases s2 <;> simp [c1, c2]
    rcases hcc with h1 | h1 <;> rw [h1] at hsum <;> omega

private lemma exists_design_of_field (hq : 5 ≤ Fintype.card F) (hodd : Odd (Fintype.card F)) :
    ∃ B : Finset (Finset (Fin (2 * ((Fintype.card F + 1) / 2)))),
      IsSelfComplementaryDesign ((Fintype.card F + 1) / 2) B := by
  have hF2 : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card hodd
  set q := Fintype.card F
  set n := (q + 1) / 2
  have h2n : 2 * n = q + 1 := by obtain ⟨k, hk⟩ := hodd; omega
  have he_card : Fintype.card (Option F) = Fintype.card (Fin (2 * n)) := by
    simp [Fintype.card_option, Fintype.card_fin, h2n, q]
  let e : Option F ≃ Fin (2 * n) := Fintype.equivOfCardEq he_card
  let B0 : Finset (Finset (Option F)) := Finset.univ.image (mkBlock (F := F))
  let B : Finset (Finset (Fin (2 * n))) := B0.image (fun b => b.map e.toEmbedding)
  have hB0_card : B0.card = 8 * n - 4 := by
    rw [Finset.card_image_of_injective _ (mkBlock_injective hF2 hq), Finset.card_univ]
    simp [Fintype.card_prod, Fintype.card_bool]
    omega
  have hmap_inj : Function.Injective (fun b : Finset (Option F) => b.map e.toEmbedding) := by
    intro b1 b2 h
    ext x
    have := Finset.ext_iff.mp h (e x)
    simpa using this
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hmap_inj, hB0_card]
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨b0, hb0, rfl⟩
    rcases Finset.mem_image.mp hb0 with ⟨p, _, rfl⟩
    rw [Finset.card_map]
    let c : ℤ := if p.1 then 1 else -1
    have hsum0 := u_sum_zero hF2 p.2
    have hpm : ∑ x : Option F, u p.2 x =
        ((Finset.univ.filter fun x => u p.2 x = c).card : ℤ) * c +
        ((Finset.univ.filter fun x => u p.2 x = -c).card : ℤ) * (-c) := by
      have hpart : ∀ x : Option F, u p.2 x =
          (if u p.2 x = c then c else 0) + (if u p.2 x = -c then -c else 0) := by
        intro x
        rcases u_eq_one_or_neg_one p.2 x with h | h <;> cases hp1 : p.1 <;> simp [c, h, hp1]
      rw [Finset.sum_congr rfl fun x _ => hpart x, Finset.sum_add_distrib,
          ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have htot_card : (Finset.univ.filter fun x => u p.2 x = c).card +
        (Finset.univ.filter fun x => u p.2 x = -c).card = 2 * n := by
      have hdisj : Disjoint (Finset.univ.filter fun x : Option F => u p.2 x = c)
          (Finset.univ.filter fun x => u p.2 x = -c) := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2; cases hp1 : p.1 <;> simp [c, hp1] at h1 h2 <;> omega
      rw [← Finset.card_union_of_disjoint hdisj]
      have hu : (Finset.univ.filter fun x : Option F => u p.2 x = c) ∪
          (Finset.univ.filter fun x => u p.2 x = -c) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases u_eq_one_or_neg_one p.2 x with h | h <;> cases hp1 : p.1 <;> simp [c, h, hp1]
      rw [hu, Finset.card_univ, Fintype.card_option, h2n]
    rw [hsum0] at hpm
    have heq_card : (Finset.univ.filter fun x : Option F => u p.2 x = c).card =
        (Finset.univ.filter fun x => u p.2 x = -c).card := by
      cases hp1 : p.1 <;> simp [c, hp1] at hpm ⊢ <;> omega
    change (Finset.univ.filter fun x : Option F => u p.2 x = c).card = n
    omega
  · intro x
    let x0 : Option F := e.symm x
    have hbij : (B.filter fun b => x ∈ b).card =
        (Finset.univ.filter fun p : Bool × (Bool × F) => x0 ∈ mkBlock p).card := by
      rw [show B.filter (fun b => x ∈ b) =
          (Finset.univ.filter fun p : Bool × (Bool × F) => x0 ∈ mkBlock p).image
            (fun p => (mkBlock p).map e.toEmbedding) by
        ext b
        simp only [Finset.mem_filter, B, B0, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨b0, ⟨p, rfl⟩, rfl⟩, hxb⟩
          refine ⟨p, ?_, rfl⟩
          simpa [x0] using hxb
        · rintro ⟨p, hxp, rfl⟩
          refine ⟨⟨mkBlock p, ⟨p, rfl⟩, rfl⟩, ?_⟩
          simpa [x0] using hxp]
      exact Finset.card_image_of_injective _ (hmap_inj.comp (mkBlock_injective hF2 hq))
    rw [hbij]
    have hhalf : ∀ r : Bool × F,
        (Finset.univ.filter fun s : Bool => x0 ∈ mkBlock (s, r)).card = 1 := by
      intro r
      rcases u_eq_one_or_neg_one r x0 with h | h <;>
        (have : Finset.univ.filter (fun s : Bool => x0 ∈ mkBlock (s, r)) =
          if u r x0 = 1 then {true} else {false} := by
            ext s; cases s <;> simp [mkBlock, h]
         rw [this]; split_ifs <;> simp)
    calc (Finset.univ.filter fun p : Bool × (Bool × F) => x0 ∈ mkBlock p).card
        = ∑ r : Bool × F, (Finset.univ.filter fun s : Bool => x0 ∈ mkBlock (s, r)).card := by
            rw [Finset.card_filter, Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => (Finset.card_filter _ _).symm
      _ = ∑ _r : Bool × F, 1 := Finset.sum_congr rfl fun r _ => hhalf r
      _ = 2 * q := by simp [Fintype.card_prod, Fintype.card_bool, q]
      _ = 4 * n - 2 := by omega
  · intro x y hxy
    let x0 : Option F := e.symm x
    let y0 : Option F := e.symm y
    have hxy0 : x0 ≠ y0 := fun h => hxy (e.symm.injective h)
    have hbij : (B.filter fun b => x ∈ b ∧ y ∈ b).card =
        (Finset.univ.filter fun p : Bool × (Bool × F) => x0 ∈ mkBlock p ∧ y0 ∈ mkBlock p).card := by
      rw [show B.filter (fun b => x ∈ b ∧ y ∈ b) =
          (Finset.univ.filter fun p : Bool × (Bool × F) => x0 ∈ mkBlock p ∧ y0 ∈ mkBlock p).image
            (fun p => (mkBlock p).map e.toEmbedding) by
        ext b
        simp only [Finset.mem_filter, B, B0, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨b0, ⟨p, rfl⟩, rfl⟩, hxb, hyb⟩
          refine ⟨p, ⟨?_, ?_⟩, rfl⟩
          · simpa [x0] using hxb
          · simpa [y0] using hyb
        · rintro ⟨p, ⟨hxp, hyp⟩, rfl⟩
          refine ⟨⟨mkBlock p, ⟨p, rfl⟩, rfl⟩, ?_, ?_⟩
          · simpa [x0] using hxp
          · simpa [y0] using hyp]
      exact Finset.card_image_of_injective _ (hmap_inj.comp (mkBlock_injective hF2 hq))
    rw [hbij]
    have hip := u_col_ip hF2 x0 y0 hxy0
    have hrel : ∀ r : Bool × F,
        u r x0 * u r y0 =
          2 * ((Finset.univ.filter fun s : Bool => x0 ∈ mkBlock (s, r) ∧ y0 ∈ mkBlock (s, r)).card : ℤ) - 1 := by
      intro r
      rcases u_eq_one_or_neg_one r x0 with h1 | h1 <;>
        rcases u_eq_one_or_neg_one r y0 with h2 | h2
      · have hf : Finset.univ.filter (fun s : Bool => x0 ∈ mkBlock (s, r) ∧ y0 ∈ mkBlock (s, r)) = {true} := by
          ext s; cases s <;> simp [mkBlock, h1, h2]
        rw [hf, h1, h2]; norm_num
      · have hf : Finset.univ.filter (fun s : Bool => x0 ∈ mkBlock (s, r) ∧ y0 ∈ mkBlock (s, r)) = ∅ := by
          ext s; cases s <;> simp [mkBlock, h1, h2]
        rw [hf, h1, h2]; norm_num
      · have hf : Finset.univ.filter (fun s : Bool => x0 ∈ mkBlock (s, r) ∧ y0 ∈ mkBlock (s, r)) = ∅ := by
          ext s; cases s <;> simp [mkBlock, h1, h2]
        rw [hf, h1, h2]; norm_num
      · have hf : Finset.univ.filter (fun s : Bool => x0 ∈ mkBlock (s, r) ∧ y0 ∈ mkBlock (s, r)) = {false} := by
          ext s; cases s <;> simp [mkBlock, h1, h2]
        rw [hf, h1, h2]; norm_num
    rw [Finset.sum_congr rfl fun r _ => hrel r, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hip
    have hcnt :
        (Finset.univ.filter fun p : Bool × (Bool × F) => x0 ∈ mkBlock p ∧ y0 ∈ mkBlock p).card =
          ∑ r : Bool × F,
            (Finset.univ.filter fun s : Bool => x0 ∈ mkBlock (s, r) ∧ y0 ∈ mkBlock (s, r)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => (Finset.card_filter _ _).symm
    have hcard_r : Fintype.card (Bool × F) = 2 * q := by simp [Fintype.card_prod, Fintype.card_bool, q]
    rw [← Nat.cast_sum, ← hcnt, hcard_r] at hip
    omega
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨b0, hb0, rfl⟩
    rcases Finset.mem_image.mp hb0 with ⟨p, _, rfl⟩
    have hc : ((mkBlock p).map e.toEmbedding)ᶜ = (mkBlock (!p.1, p.2)).map e.toEmbedding := by
      rw [← mkBlock_compl p]
      ext x
      simp only [Finset.mem_compl, Finset.mem_map_equiv]
    rw [hc]
    exact Finset.mem_image.mpr ⟨mkBlock (!p.1, p.2),
      Finset.mem_image.mpr ⟨(!p.1, p.2), Finset.mem_univ _, rfl⟩, rfl⟩

end FieldConstruction

private lemma exists_design_of_primePow (q : ℕ) (hq : 5 ≤ q) (hpp : IsPrimePow q) (hodd : Odd q) :
    ∃ B : Finset (Finset (Fin (2 * ((q + 1) / 2)))),
      IsSelfComplementaryDesign ((q + 1) / 2) B := by
  rw [isPrimePow_nat_iff] at hpp
  rcases hpp with ⟨p, r, hp, hr, rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  classical
  let : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  have hcard : Fintype.card (GaloisField p r) = p ^ r := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p r hr.ne'
  have hres := exists_design_of_field (F := GaloisField p r) (by omega) (by rwa [hcard])
  rw [hcard] at hres
  exact hres

private lemma infinite_odd_designs :
    Set.Infinite {n : ℕ | Odd n ∧ 3 ≤ n ∧
      ∃ B : Finset (Finset (Fin (2 * n))), IsSelfComplementaryDesign n B} := by
  have hinf := Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by norm_num)
  have himg : Set.Infinite ((fun p : ℕ => (p + 1) / 2) ''
      {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 4]}) := by
    refine hinf.image ?_
    intro p1 h1 p2 h2 heq
    dsimp only at heq
    have hm1 : p1 % 4 = 1 := h1.2
    have hm2 : p2 % 4 = 1 := h2.2
    omega
  refine himg.mono ?_
  rintro n ⟨p, ⟨hp, hm⟩, rfl⟩
  have hmod : p % 4 = 1 := hm
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have hodd_p : Odd p := ⟨p / 2, by omega⟩
  have hodd_n : Odd ((p + 1) / 2) := ⟨p / 4, by omega⟩
  exact ⟨hodd_n, by dsimp only; omega, exists_design_of_primePow p hp5 hp.isPrimePow hodd_p⟩

end OMA.P_mo_236677_c2

theorem OMA.solution : type_of% @OMA.S_mo_236677_c2.main := by
  refine ⟨?_, OMA.P_mo_236677_c2.exists_design_of_primePow, OMA.P_mo_236677_c2.infinite_odd_designs⟩
  have h9 : IsPrimePow 9 := by
    rw [isPrimePow_nat_iff]
    exact ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
  exact OMA.P_mo_236677_c2.exists_design_of_primePow 9 (by norm_num) h9 ⟨4, by norm_num⟩
