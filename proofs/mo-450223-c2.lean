import OMAStatements.S_mo_450223_c2
import Mathlib

namespace OMA.P_mo_450223_c2

open Finset
open scoped Classical

noncomputable section

variable {F : Type} [Field F] [Fintype F]

/-! ### Small facts about the field -/

lemma two_ne (hc : 3 < ringChar F) : (2 : F) ≠ 0 := by
  intro h
  have : ringChar F ∣ 2 := (ringChar.spec F 2).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd (by norm_num) this
  omega

lemma three_ne (hc : 3 < ringChar F) : (3 : F) ≠ 0 := by
  intro h
  have : ringChar F ∣ 3 := (ringChar.spec F 3).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd (by norm_num) this
  omega

lemma card_odd (hc : 3 < ringChar F) : Fintype.card F % 2 = 1 ∧ 5 ≤ Fintype.card F := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  have hodd : Odd (ringChar F) := hp.eq_two_or_odd'.resolve_left (by omega)
  have h1 : Odd (Fintype.card F) := by rw [hn]; exact hodd.pow
  have h2 : ringChar F ≤ Fintype.card F := by
    rw [hn]; exact Nat.le_self_pow n.ne_zero _
  rw [Nat.odd_iff] at h1 hodd
  omega

/-- `-3` is a square when `q ≡ 1 mod 3`. -/
lemma sq_neg_three (h : Fintype.card F % 3 = 1) : ∃ s : F, s ^ 2 = -3 := by
  have hd : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) 3 hd
  have hp : u ^ 3 = 1 := by
    rw [← hu]
    exact pow_orderOf_eq_one u
  have hn : (u : F) ≠ 1 := by
    intro he
    have : u = 1 := Units.ext he
    simp [this] at hu
  have hp' : (u : F) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hp, Units.val_one]
  have hz : ((u : F) - 1) * ((u : F) ^ 2 + u + 1) = 0 := by linear_combination hp'
  have hr := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)
  exact ⟨2 * (u : F) + 1, by linear_combination 4 * hr⟩

lemma card_nonzero : #{x : F | x ≠ 0} = Fintype.card F - 1 := by
  rw [Finset.filter_ne' univ (0 : F), card_erase_of_mem (mem_univ _), card_univ]

lemma two_roots {c : F} (h2 : (2 : F) ≠ 0) (hc : c ≠ 0) (hs : IsSquare c) :
    #{d : F | d ^ 2 = c} = 2 := by
  obtain ⟨e, rfl⟩ := hs
  have he : e ≠ 0 := by
    rintro rfl
    simp at hc
  have hset : (filter (fun d : F => d ^ 2 = e * e) univ) = {e, -e} := by
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hd
      have : (d - e) * (d + e) = 0 := by linear_combination hd
      rcases mul_eq_zero.mp this with h | h
      · left
        linear_combination h
      · right
        linear_combination h
    · rintro (rfl | rfl) <;> ring
  rw [hset, card_pair]
  intro h
  apply he
  have : 2 * e = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left h2

/-! ### The count of `a^3 + b^2 = δ^2` -/

lemma card_curve (c : F) (hc : c * c = 1) :
    #{p : F × F | p.1 ≠ 0 ∧ p.2 ^ 2 = c * p.1 ^ 3} = Fintype.card F - 1 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  rw [← card_nonzero]
  symm
  apply Finset.card_nbij' (fun w => (c * w ^ 2, c * w ^ 3)) (fun p => p.2 / p.1)
  · intro w hw
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    refine ⟨mul_ne_zero hc0 (pow_ne_zero _ hw), ?_⟩
    linear_combination (-c ^ 2 * w ^ 6) * hc
  · rintro ⟨x, u⟩ hp
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨hx, hu⟩ := hp
    have hu0 : u ≠ 0 := by
      rintro rfl
      have : c * x ^ 3 = 0 := by rw [← hu]; ring
      exact (mul_ne_zero hc0 (pow_ne_zero 3 hx)) this
    exact div_ne_zero hu0 hx
  · intro w hw
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
    field_simp
  · rintro ⟨x, u⟩ hp
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨hx, hu⟩ := hp
    refine Prod.ext ?_ ?_
    · show c * (u / x) ^ 2 = x
      calc c * (u / x) ^ 2 = c * u ^ 2 / x ^ 2 := by ring
        _ = (c * c) * x ^ 3 / x ^ 2 := by rw [hu]; ring
        _ = x := by rw [hc]; field_simp
    · show c * (u / x) ^ 3 = u
      calc c * (u / x) ^ 3 = c * u * u ^ 2 / x ^ 3 := by ring
        _ = (c * c) * u * x ^ 3 / x ^ 3 := by rw [hu]; ring
        _ = u := by rw [hc]; field_simp

lemma card_pairs (h2 : (2 : F) ≠ 0) :
    #{p : F × F | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ^ 2 ≠ 1 * p.1 ^ 3 ∧ p.2 ^ 2 ≠ -1 * p.1 ^ 3} +
      (Fintype.card F - 1) + (Fintype.card F - 1) =
      (Fintype.card F - 1) * (Fintype.card F - 1) := by
  set A := filter (fun p : F × F => p.1 ≠ 0 ∧ p.2 ≠ 0) univ with hA
  have hAc : #A = (Fintype.card F - 1) * (Fintype.card F - 1) := by
    have : A = (filter (fun x : F => x ≠ 0) univ) ×ˢ (filter (fun x : F => x ≠ 0) univ) := by
      ext p
      simp [hA]
    rw [this, card_product, card_nonzero]
  have hcube : ∀ x : F, x ≠ 0 → (1 : F) * x ^ 3 ≠ -1 * x ^ 3 := by
    intro x hx h
    have : 2 * x ^ 3 = 0 := by linear_combination h
    exact (mul_ne_zero h2 (pow_ne_zero 3 hx)) this
  have hu0 : ∀ (c x u : F), c ≠ 0 → x ≠ 0 → u ^ 2 = c * x ^ 3 → u ≠ 0 := by
    intro c x u hc hx hu h
    rw [h] at hu
    have : c * x ^ 3 = 0 := by rw [← hu]; ring
    exact (mul_ne_zero hc (pow_ne_zero 3 hx)) this
  have e1 : A.filter (fun p : F × F => p.2 ^ 2 = 1 * p.1 ^ 3) =
      filter (fun p : F × F => p.1 ≠ 0 ∧ p.2 ^ 2 = 1 * p.1 ^ 3) univ := by
    ext ⟨x, u⟩
    simp only [hA, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hx, _⟩, h⟩
      exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨hx, hu0 1 x u one_ne_zero hx h⟩, h⟩
  have e2 : (A.filter (fun p : F × F => ¬ p.2 ^ 2 = 1 * p.1 ^ 3)).filter
      (fun p : F × F => p.2 ^ 2 = -1 * p.1 ^ 3) =
      filter (fun p : F × F => p.1 ≠ 0 ∧ p.2 ^ 2 = -1 * p.1 ^ 3) univ := by
    ext ⟨x, u⟩
    simp only [hA, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨hx, _⟩, _⟩, h⟩
      exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩
      refine ⟨⟨⟨hx, hu0 (-1) x u (by norm_num) hx h⟩, ?_⟩, h⟩
      intro h'
      exact hcube x hx (h'.symm.trans h)
  have e3 : (A.filter (fun p : F × F => ¬ p.2 ^ 2 = 1 * p.1 ^ 3)).filter
      (fun p : F × F => ¬ p.2 ^ 2 = -1 * p.1 ^ 3) =
      filter (fun p : F × F => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ^ 2 ≠ 1 * p.1 ^ 3 ∧
        p.2 ^ 2 ≠ -1 * p.1 ^ 3) univ := by
    ext ⟨x, u⟩
    simp only [hA, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨hx, hu⟩, h1⟩, h2⟩
      exact ⟨hx, hu, h1, h2⟩
    · rintro ⟨hx, hu, h1, h2⟩
      exact ⟨⟨⟨hx, hu⟩, h1⟩, h2⟩
  have s1 := card_filter_add_card_filter_not (s := A)
    (fun p : F × F => p.2 ^ 2 = 1 * p.1 ^ 3)
  have s2 := card_filter_add_card_filter_not
    (s := A.filter (fun p : F × F => ¬ p.2 ^ 2 = 1 * p.1 ^ 3))
    (fun p : F × F => p.2 ^ 2 = -1 * p.1 ^ 3)
  rw [e1, card_curve 1 (by norm_num)] at s1
  rw [e2, e3, card_curve (-1) (by norm_num)] at s2
  omega

lemma card_core (h2 : (2 : F) ≠ 0) (hq : 3 ≤ Fintype.card F) :
    #{t : F × F × F | t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ t.1 ^ 3 + t.2.1 ^ 2 = t.2.2 ^ 2} =
      (Fintype.card F - 1) * (Fintype.card F - 3) := by
  have hb : #{t : F × F × F | t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
      t.1 ^ 3 + t.2.1 ^ 2 = t.2.2 ^ 2} =
      #{p : F × F | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ^ 2 ≠ 1 * p.1 ^ 3 ∧ p.2 ^ 2 ≠ -1 * p.1 ^ 3} := by
    apply Finset.card_nbij' (fun t => (t.1, t.2.2 - t.2.1))
      (fun p => (p.1, (p.1 ^ 3 / p.2 - p.2) / 2, (p.1 ^ 3 / p.2 + p.2) / 2))
    · rintro ⟨x, y, z⟩ ht
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      obtain ⟨hx, hy, hz, h⟩ := ht
      have hx3 : x ^ 3 = (z - y) * (z + y) := by linear_combination h
      have hzy : z - y ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hx3
        exact pow_ne_zero 3 hx hx3
      refine ⟨hx, hzy, ?_, ?_⟩
      · intro hc
        have : (z - y) * (2 * y) = 0 := by linear_combination -hx3 - hc
        rcases mul_eq_zero.mp this with h0 | h0
        · exact hzy h0
        · exact hy ((mul_eq_zero.mp h0).resolve_left h2)
      · intro hc
        have : (z - y) * (2 * z) = 0 := by linear_combination hc - hx3
        rcases mul_eq_zero.mp this with h0 | h0
        · exact hzy h0
        · exact hz ((mul_eq_zero.mp h0).resolve_left h2)
    · rintro ⟨x, u⟩ hp
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨hx, hu, h1, h3⟩ := hp
      have hA : x ^ 3 / u * u = x ^ 3 := div_mul_cancel₀ _ hu
      refine ⟨hx, ?_, ?_, ?_⟩
      · intro hy
        apply h1
        have : x ^ 3 / u = u :=
          sub_eq_zero.1 ((div_eq_zero_iff.1 hy).resolve_right h2)
        have := (div_eq_iff hu).1 this
        linear_combination -this
      · intro hy
        apply h3
        have : x ^ 3 / u = -u := by
          have := (div_eq_zero_iff.1 hy).resolve_right h2
          linear_combination this
        have := (div_eq_iff hu).1 this
        linear_combination this
      · have key : ((x ^ 3 / u + u) / 2) ^ 2 - ((x ^ 3 / u - u) / 2) ^ 2 = x ^ 3 / u * u := by
          field_simp
          ring
        linear_combination -hA - key
    · rintro ⟨x, y, z⟩ ht
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht
      obtain ⟨hx, hy, hz, h⟩ := ht
      have hx3 : x ^ 3 = (z - y) * (z + y) := by linear_combination h
      have hzy : z - y ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hx3
        exact pow_ne_zero 3 hx hx3
      have hq : x ^ 3 / (z - y) = z + y := by
        rw [hx3, mul_div_cancel_left₀ _ hzy]
      show (x, (x ^ 3 / (z - y) - (z - y)) / 2, (x ^ 3 / (z - y) + (z - y)) / 2) = (x, y, z)
      rw [hq]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show (z + y - (z - y)) / 2 = y
        field_simp
        ring
      · show (z + y + (z - y)) / 2 = z
        field_simp
        ring
    · rintro ⟨x, u⟩ hp
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      have hu := hp.2.1
      show (x, (x ^ 3 / u + u) / 2 - (x ^ 3 / u - u) / 2) = (x, u)
      refine Prod.ext rfl ?_
      show (x ^ 3 / u + u) / 2 - (x ^ 3 / u - u) / 2 = u
      field_simp
      ring
  rw [hb]
  have h := card_pairs h2
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = k + 3 := ⟨Fintype.card F - 3, by omega⟩
  rw [hk] at h ⊢
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1] at h
  rw [e1, e3]
  nlinarith [h]

/-! ### Short curves and the scaling action -/

/-- The discriminant of `y^2 = x^3 + a x + b`. -/
def D (a b : F) : F := -16 * (4 * a ^ 3 + 27 * b ^ 2)

def Pr (p : F × F) : Prop := D p.1 p.2 ≠ 0 ∧ IsSquare (D p.1 p.2)

/-- The short Weierstrass curve `y^2 = x^3 + a x + b`. -/
def sh (p : F × F) : WeierstrassCurve F := ⟨0, 0, 0, p.1, p.2⟩

lemma sh_Δ (p : F × F) : (sh p).Δ = D p.1 p.2 := by
  simp only [sh, D, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma D_smul (g a b : F) : D (g ^ 4 * a) (g ^ 6 * b) = (g ^ 6) ^ 2 * D a b := by
  unfold D
  ring

lemma Pr_smul (g : Fˣ) {p : F × F} (h : Pr p) :
    Pr ((g : F) ^ 4 * p.1, (g : F) ^ 6 * p.2) := by
  obtain ⟨h1, r, hr⟩ := h
  refine ⟨?_, (g : F) ^ 6 * r, ?_⟩
  · show D _ _ ≠ 0
    rw [D_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ g.ne_zero)) h1
  · show D _ _ = _
    rw [D_smul, hr]
    ring

abbrev Y (F : Type) [Field F] [Fintype F] : Type := {p : F × F // Pr p}

def act (g : Fˣ) (y : Y F) : Y F :=
  ⟨((g : F) ^ 4 * y.1.1, (g : F) ^ 6 * y.1.2), Pr_smul g y.2⟩

instance : MulAction Fˣ (Y F) where
  smul := act
  one_smul y := by
    show act 1 y = y
    apply Subtype.ext
    simp [act]
  mul_smul g h y := by
    show act (g * h) y = act g (act h y)
    apply Subtype.ext
    simp only [act, Units.val_mul]
    refine Prod.ext ?_ ?_ <;> simp <;> ring

lemma smul_val (g : Fˣ) (y : Y F) :
    (g • y).1 = ((g : F) ^ 4 * y.1.1, (g : F) ^ 6 * y.1.2) := rfl

lemma rel_iff (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (p p' : F × F) :
    (∃ C : WeierstrassCurve.VariableChange F, C • sh p = sh p') ↔
      ∃ g : Fˣ, p' = ((g : F) ^ 4 * p.1, (g : F) ^ 6 * p.2) := by
  constructor
  · rintro ⟨C, hC⟩
    have e1 := congrArg WeierstrassCurve.a₁ hC
    have e2 := congrArg WeierstrassCurve.a₂ hC
    have e3 := congrArg WeierstrassCurve.a₃ hC
    have e4 := congrArg WeierstrassCurve.a₄ hC
    have e6 := congrArg WeierstrassCurve.a₆ hC
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, sh] at e1 e2 e3 e4 e6
    have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
    have hs : C.s = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) * (2 * C.s) = 0 := by
        rw [← e1]
        ring
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hu
      · exact (mul_eq_zero.mp h).resolve_left h2
    have ht : C.t = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (2 * C.t) = 0 := by
        rw [← e3]
        ring
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h) hu
      · exact (mul_eq_zero.mp h).resolve_left h2
    have hr : C.r = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (3 * C.r) = 0 := by
        rw [← e2, hs]
        ring
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hu
      · exact (mul_eq_zero.mp h).resolve_left h3
    refine ⟨C.u⁻¹, Prod.ext ?_ ?_⟩
    · rw [← e4]
      simp [hs, ht, hr]
    · rw [← e6]
      simp [ht, hr]
  · rintro ⟨g, rfl⟩
    refine ⟨⟨g⁻¹, 0, 0, 0⟩, ?_⟩
    ext <;> simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, sh]

lemma exists_sh (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (W : WeierstrassCurve F) :
    ∃ C : WeierstrassCurve.VariableChange F, ∃ p : F × F, C • W = sh p := by
  letI : Invertible (2 : F) := invertibleOfNonzero h2
  letI : Invertible (3 : F) := invertibleOfNonzero h3
  obtain ⟨C, hC⟩ := W.exists_variableChange_isShortNF
  refine ⟨C, ((C • W).a₄, (C • W).a₆), ?_⟩
  haveI := hC
  ext
  · exact WeierstrassCurve.a₁_of_isShortNF _
  · exact WeierstrassCurve.a₂_of_isShortNF _
  · exact WeierstrassCurve.a₃_of_isShortNF _
  · rfl
  · rfl

/-- The classes counted by the statement. -/
abbrev Cl (F : Type) [Field F] [Fintype F] : Type :=
  {c : Quotient (MulAction.orbitRel (WeierstrassCurve.VariableChange F)
      (WeierstrassCurve F)) //
    ∃ W : WeierstrassCurve F, Quotient.mk _ W = c ∧ W.Δ ≠ 0 ∧ IsSquare W.Δ}

def toCl (y : Y F) : Cl F :=
  ⟨Quotient.mk _ (sh y.1), sh y.1, rfl, by rw [sh_Δ]; exact y.2.1, by rw [sh_Δ]; exact y.2.2⟩

lemma toCl_eq_iff (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (y y' : Y F) :
    toCl y = toCl y' ↔ ∃ g : Fˣ, g • y' = y := by
  rw [Subtype.ext_iff]
  show Quotient.mk _ (sh y.1) = Quotient.mk _ (sh y'.1) ↔ _
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff, rel_iff h2 h3]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, Subtype.ext (by rw [smul_val]; exact hg.symm)⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [← hg, smul_val]⟩

lemma card_Cl (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card (Cl F) = Nat.card (Quotient (MulAction.orbitRel Fˣ (Y F))) := by
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.lift toCl ?_) ⟨?_, ?_⟩
  · intro a b hab
    have : a ∈ MulAction.orbit Fˣ b := MulAction.orbitRel_apply.1 hab
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 this
    exact (toCl_eq_iff h2 h3 a b).2 ⟨g, hg⟩
  · intro x x'
    induction x using Quotient.inductionOn with
    | h y =>
    induction x' using Quotient.inductionOn with
    | h y' =>
    intro h
    apply Quotient.sound
    show MulAction.orbitRel Fˣ (Y F) y y'
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact (toCl_eq_iff h2 h3 y y').1 h
  · rintro ⟨c, W, rfl, hW1, hW2⟩
    obtain ⟨C, p, hC⟩ := exists_sh h2 h3 W
    have hD : D p.1 p.2 = ((C.u⁻¹ : Fˣ) : F) ^ 12 * W.Δ := by
      rw [← sh_Δ, ← hC, WeierstrassCurve.variableChange_Δ]
    have hp : Pr p := by
      refine ⟨?_, ?_⟩
      · rw [hD]
        exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hW1
      · obtain ⟨r, hr⟩ := hW2
        exact ⟨((C.u⁻¹ : Fˣ) : F) ^ 6 * r, by rw [hD, hr]; ring⟩
    refine ⟨Quotient.mk _ ⟨p, hp⟩, ?_⟩
    apply Subtype.ext
    show Quotient.mk _ (sh p) = Quotient.mk _ W
    apply Quotient.sound
    show MulAction.orbitRel _ _ (sh p) W
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨C, hC⟩

/-! ### Stabilizers -/

lemma card_roots (d : ℕ) : #{g : Fˣ | g ^ d = 1} = (Fintype.card F - 1).gcd d := by
  have h := IsCyclic.card_powMonoidHom_ker (G := Fˣ) d
  rw [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units] at h
  rw [← h]
  have e : Nat.card ((powMonoidHom d : Fˣ →* Fˣ).ker) = Nat.card {g : Fˣ // g ^ d = 1} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun g => by simp [MonoidHom.mem_ker]))
  rw [e, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma pow_mul_iff (g : Fˣ) (n : ℕ) (a : F) :
    (g : F) ^ n * a = a ↔ a = 0 ∨ g ^ n = 1 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 : (g : F) ^ n = 1 := mul_right_cancel₀ ha (h.trans (one_mul a).symm)
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, h1, Units.val_one])
  · rintro (rfl | h)
    · simp
    · rw [← Units.val_pow_eq_pow_val, h]
      simp

/-- The size of the stabilizer of `(a, b)`. -/
def st (p : F × F) : ℕ := #{g : Fˣ | (g : F) ^ 4 * p.1 = p.1 ∧ (g : F) ^ 6 * p.2 = p.2}

lemma st_eq (y : Y F) : #{g : Fˣ | g • y = y} = st y.1 := by
  unfold st
  congr 1
  ext g
  simp only [mem_filter, mem_univ, true_and]
  rw [Subtype.ext_iff, smul_val, Prod.ext_iff]

lemma st_a0 {b : F} (hb : b ≠ 0) : st ((0 : F), b) = #{g : Fˣ | g ^ 6 = 1} := by
  unfold st
  congr 1
  ext g
  simp only [mem_filter, mem_univ, true_and, mul_zero, pow_mul_iff, hb, false_or]
  all_goals tauto

lemma st_b0 {a : F} (ha : a ≠ 0) : st (a, (0 : F)) = #{g : Fˣ | g ^ 4 = 1} := by
  unfold st
  congr 1
  ext g
  simp only [mem_filter, mem_univ, true_and, mul_zero, pow_mul_iff, ha, false_or]
  all_goals tauto

lemma st_ab {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    st (a, b) = #{g : Fˣ | g ^ 2 = 1} := by
  unfold st
  congr 1
  ext g
  simp only [mem_filter, mem_univ, true_and, pow_mul_iff, ha, hb, false_or]
  constructor
  · rintro ⟨h4, h6⟩
    calc g ^ 2 = g ^ 6 * (g ^ 4)⁻¹ := by group
      _ = 1 := by rw [h4, h6]; group
  · intro h
    refine ⟨?_, ?_⟩
    · calc g ^ 4 = (g ^ 2) ^ 2 := by group
        _ = 1 := by rw [h]; group
    · calc g ^ 6 = (g ^ 2) ^ 3 := by group
        _ = 1 := by rw [h]; group

/-! ### Counting the three kinds of short curves -/

lemma card_fib (h2 : (2 : F) ≠ 0) (Z : F × F → Prop) [DecidablePred Z] (hZ : ∀ p, Z p → Pr p) :
    #{t : (F × F) × F | Z t.1 ∧ t.2 ^ 2 = D t.1.1 t.1.2} = 2 * #{p : F × F | Z p} := by
  rw [card_filter, Fintype.sum_prod_type, card_filter, mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : Z p
  · simp only [hp, true_and, if_true, mul_one]
    rw [← card_filter]
    exact two_roots h2 (hZ p hp).1 (hZ p hp).2
  · simp [hp]

lemma N0 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {s : F} (hs : s ^ 2 = -3) :
    #{p : F × F | Pr p ∧ p.1 = 0} = Fintype.card F - 1 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : (3 : F) = 0 := by linear_combination hs
    exact h3 this
  have h12 : (12 : F) ≠ 0 := by
    rw [show (12 : F) = 2 * 2 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have hD : ∀ b : F, D 0 b = (12 * s * b) ^ 2 := by
    intro b
    unfold D
    linear_combination (-144 * b ^ 2) * hs
  rw [← card_nonzero]
  symm
  apply Finset.card_nbij' (fun b => ((0 : F), b)) (fun p => p.2)
  · intro b hb
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
    refine ⟨⟨?_, 12 * s * b, ?_⟩, by simp⟩
    · show D 0 b ≠ 0
      rw [hD]
      exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero h12 hs0) hb)
    · show D 0 b = _
      rw [hD]
      ring
  · rintro ⟨a, b⟩ hp
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨h1, _⟩, rfl⟩ := hp
    rintro rfl
    exact h1 (by unfold D; ring)
  · intro b _
    rfl
  · rintro ⟨a, b⟩ hp
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    rw [hp.2]

lemma N1 (h2 : (2 : F) ≠ 0) :
    2 * #{p : F × F | (Pr p ∧ ¬p.1 = 0) ∧ p.2 = 0} = Fintype.card F - 1 := by
  have h8 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  rw [← card_fib h2 _ (fun p hp => hp.1.1), ← card_nonzero]
  symm
  apply Finset.card_nbij' (fun w => ((-w ^ 2, (0 : F)), -8 * w ^ 3))
    (fun t => t.2 / (8 * t.1.1))
  · intro w hw
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    have hD : D (-w ^ 2) 0 = (8 * w ^ 3) ^ 2 := by
      unfold D
      ring
    refine ⟨⟨⟨⟨?_, 8 * w ^ 3, ?_⟩, neg_ne_zero.mpr (pow_ne_zero 2 hw)⟩, by simp⟩, ?_⟩
    · show D _ _ ≠ 0
      rw [hD]
      exact pow_ne_zero 2 (mul_ne_zero h8 (pow_ne_zero 3 hw))
    · show D _ _ = _
      rw [hD]
      ring
    · show (-8 * w ^ 3) ^ 2 = D (-w ^ 2) 0
      rw [hD]
      ring
  · rintro ⟨⟨a, b⟩, δ⟩ ht
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    obtain ⟨⟨⟨⟨h1, _⟩, ha⟩, _⟩, hδ⟩ := ht
    have hδ0 : δ ≠ 0 := by
      rintro rfl
      exact h1 (by rw [← hδ]; ring)
    exact div_ne_zero hδ0 (mul_ne_zero h8 ha)
  · intro w hw
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
    show -8 * w ^ 3 / (8 * -w ^ 2) = w
    field_simp
  · rintro ⟨⟨a, b⟩, δ⟩ ht
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht
    obtain ⟨⟨⟨⟨h1, _⟩, ha⟩, hb⟩, hδ⟩ := ht
    subst hb
    have hd : δ ^ 2 = -64 * a ^ 3 := by
      rw [hδ]
      unfold D
      ring
    show ((-(δ / (8 * a)) ^ 2, (0 : F)), -8 * (δ / (8 * a)) ^ 3) = ((a, 0), δ)
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · show -(δ / (8 * a)) ^ 2 = a
      rw [div_pow, hd]
      field_simp
      ring
    · show -8 * (δ / (8 * a)) ^ 3 = δ
      rw [div_pow, show δ ^ 3 = δ * δ ^ 2 by ring, hd]
      field_simp
      ring

lemma N2 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hq : 3 ≤ Fintype.card F) {s : F}
    (hs : s ^ 2 = -3) :
    2 * #{p : F × F | (Pr p ∧ ¬p.1 = 0) ∧ ¬p.2 = 0} =
      (Fintype.card F - 1) * (Fintype.card F - 3) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : (3 : F) = 0 := by linear_combination hs
    exact h3 this
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have h12 : (12 : F) ≠ 0 := by
    rw [show (12 : F) = 2 * 2 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have h12s : 12 * s ≠ 0 := mul_ne_zero h12 hs0
  rw [← card_fib h2 _ (fun p hp => hp.1.1), ← card_core h2 hq]
  apply Finset.card_nbij' (fun t => (-4 * t.1.1, 12 * s * t.1.2, t.2))
    (fun u => ((-u.1 / 4, u.2.1 / (12 * s)), u.2.2))
  · rintro ⟨⟨a, b⟩, δ⟩ ht
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    obtain ⟨⟨⟨⟨h1, _⟩, ha⟩, hb⟩, hδ⟩ := ht
    have hδ0 : δ ≠ 0 := by
      rintro rfl
      exact h1 (by rw [← hδ]; ring)
    refine ⟨mul_ne_zero (neg_ne_zero.mpr h4) ha, mul_ne_zero h12s hb, hδ0, ?_⟩
    simp only [D] at hδ
    linear_combination 144 * b ^ 2 * hs - hδ
  · rintro ⟨x, y, z⟩ hu
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
    obtain ⟨hx, hy, hz, h⟩ := hu
    have hD : D (-x / 4) (y / (12 * s)) = z ^ 2 := by
      unfold D
      rw [div_pow y, mul_pow, hs, ← h]
      field_simp
      ring
    refine ⟨⟨⟨⟨?_, z, ?_⟩, ?_⟩, ?_⟩, hD.symm⟩
    · rw [hD]
      exact pow_ne_zero 2 hz
    · rw [hD]
      ring
    · exact div_ne_zero (neg_ne_zero.mpr hx) h4
    · exact div_ne_zero hy h12s
  · rintro ⟨⟨a, b⟩, δ⟩ _
    show ((-(-4 * a) / 4, 12 * s * b / (12 * s)), δ) = ((a, b), δ)
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · show -(-4 * a) / 4 = a
      field_simp
    · show 12 * s * b / (12 * s) = b
      field_simp
  · rintro ⟨x, y, z⟩ _
    show (-4 * (-x / 4), 12 * s * (y / (12 * s)), z) = (x, y, z)
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show -4 * (-x / 4) = x
      field_simp
    · show 12 * s * (y / (12 * s)) = y
      field_simp

/-! ### Assembling the count -/

lemma sum_st : ∑ y : Y F, st y.1 = ∑ p ∈ filter (fun p : F × F => Pr p) univ, st p := by
  rw [Finset.sum_subtype (filter (fun p : F × F => Pr p) univ) (p := Pr)
    (fun x => by simp) st]

lemma result (hq3 : Fintype.card F % 3 = 1) (hc : 3 < ringChar F) :
    Nat.card {c : Quotient (MulAction.orbitRel (WeierstrassCurve.VariableChange F)
          (WeierstrassCurve F)) //
        ∃ W : WeierstrassCurve F, Quotient.mk _ W = c ∧ W.Δ ≠ 0 ∧ IsSquare W.Δ} =
      (if Fintype.card F % 4 = 1 then Fintype.card F + 5 else Fintype.card F + 4) ∧
    Nat.card {t : F × F × F // t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
        t.1 ^ 3 + t.2.1 ^ 2 = t.2.2 ^ 2} =
      (Fintype.card F - 1) * (Fintype.card F - 3) := by
  have h2 := two_ne hc
  have h3 := three_ne hc
  obtain ⟨hodd, hq5⟩ := card_odd hc
  obtain ⟨s, hs⟩ := sq_neg_three hq3
  refine ⟨?_, ?_⟩
  · show Nat.card (Cl F) = _
    rw [card_Cl h2 h3, Nat.card_eq_fintype_card]
    have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group Fˣ (Y F)
    have hS : ∑ g : Fˣ, Fintype.card (MulAction.fixedBy (Y F) g) =
        ∑ y : Y F, #{g : Fˣ | g • y = y} := by
      have : ∀ g : Fˣ, Fintype.card (MulAction.fixedBy (Y F) g) =
          #{y : Y F | g • y = y} := by
        intro g
        rw [Fintype.card_eq_nat_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
        rfl
      simp only [this, card_filter]
      exact Finset.sum_comm
    rw [hS] at hB
    simp only [st_eq] at hB
    rw [sum_st] at hB
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : F × F => p.1 = 0),
      ← Finset.sum_filter_add_sum_filter_not (filter (fun p : F × F => ¬p.1 = 0) _)
        (fun p : F × F => p.2 = 0)] at hB
    simp only [Finset.filter_filter] at hB
    have e0 : ∑ p ∈ filter (fun p : F × F => Pr p ∧ p.1 = 0) univ, st p =
        #{p : F × F | Pr p ∧ p.1 = 0} * 6 := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨a, b⟩ := p
      simp only [mem_filter, mem_univ, true_and] at hp
      obtain ⟨h1, rfl⟩ := hp
      have hb : b ≠ 0 := by
        rintro rfl
        exact h1.1 (by unfold D; ring)
      rw [st_a0 hb, card_roots, Nat.gcd_eq_right (by omega)]
    have e1 : ∑ p ∈ filter (fun p : F × F => (Pr p ∧ ¬p.1 = 0) ∧ p.2 = 0) univ, st p =
        #{p : F × F | (Pr p ∧ ¬p.1 = 0) ∧ p.2 = 0} * (Fintype.card F - 1).gcd 4 := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨a, b⟩ := p
      simp only [mem_filter, mem_univ, true_and] at hp
      obtain ⟨⟨_, ha⟩, rfl⟩ := hp
      rw [st_b0 ha, card_roots]
    have e2 : ∑ p ∈ filter (fun p : F × F => (Pr p ∧ ¬p.1 = 0) ∧ ¬p.2 = 0) univ, st p =
        #{p : F × F | (Pr p ∧ ¬p.1 = 0) ∧ ¬p.2 = 0} * 2 := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨a, b⟩ := p
      simp only [mem_filter, mem_univ, true_and] at hp
      obtain ⟨⟨_, ha⟩, hb⟩ := hp
      rw [st_ab ha hb, card_roots, Nat.gcd_eq_right (by omega)]
    rw [e0, e1, e2, N0 h2 h3 hs, Fintype.card_units] at hB
    have n1 := N1 h2
    have n2 := N2 h2 h3 (by omega) hs
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = k + 5 := ⟨Fintype.card F - 5, by omega⟩
    have ek1 : Fintype.card F - 1 = k + 4 := by omega
    have ek3 : Fintype.card F - 3 = k + 2 := by omega
    rw [ek1] at hB n1 n2
    rw [ek3] at n2
    set O := Fintype.card (Quotient (MulAction.orbitRel Fˣ (Y F)))
    set M1 := #{p : F × F | (Pr p ∧ ¬p.1 = 0) ∧ p.2 = 0}
    set M2 := #{p : F × F | (Pr p ∧ ¬p.1 = 0) ∧ ¬p.2 = 0}
    split_ifs with h4
    · have hg : (k + 4).gcd 4 = 4 := Nat.gcd_eq_right (by omega)
      rw [hg] at hB
      have : O * (k + 4) = (Fintype.card F + 5) * (k + 4) := by
        rw [hk]
        nlinarith [hB, n1, n2]
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    · have hg : (k + 4).gcd 4 = 2 := by
        rw [Nat.gcd_comm, Nat.gcd_rec, show (k + 4) % 4 = 2 by omega]
        norm_num
      rw [hg] at hB
      have : O * (k + 4) = (Fintype.card F + 4) * (k + 4) := by
        rw [hk]
        nlinarith [hB, n1, n2]
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_core h2 (by omega)

end

end OMA.P_mo_450223_c2

open OMA.P_mo_450223_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_450223_c2.main := by
  intro F _ _ hq3 hc
  exact OMA.P_mo_450223_c2.result hq3 hc
