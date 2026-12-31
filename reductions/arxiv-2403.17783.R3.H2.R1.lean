import OMAReductions.R_arxiv_2403_17783_R3

-- Credit: reuses `perm_diff_quad_nonneg` and `perm_diff_sum_solves` from
-- `reductions/arxiv-2403.17783.R3.H1.R1.H2.R1.lean` (same author), combined with
-- `OMA.R_arxiv_2403_17783_R3.simple_centralizer_bound` to deduce `|C_T(H)| < |H|`,
-- nonabelianity of `H`, and `[T : H] < |H|`, and splits the remaining
-- non-certified `|T| < |H|^2` stabilizers into nilpotent, solvable non-nilpotent,
-- and nonsolvable subgroups.

namespace OMA.R_arxiv_2403_17783_R3_H2_R1

open Subgroup Finset

/-- Nilpotent large stabilizers (`|T| < |H|^2`) without a permutation-difference sum certificate. -/
def H1 : Prop :=
  ∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ →
    (∃ h ∈ H, h⁻¹ ≠ h) →
    (∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g : T, g * b * g⁻¹ ∉ zpowers a) →
    Nat.card T < Nat.card H ^ 2 →
    Nat.card (centralizer (H : Set T)) < Nat.card H →
    H.index < Nat.card H →
    ¬ (∀ x y : H, x * y = y * x) →
    (¬ ∃ (s : ℕ) (c : Fin s → ℝ) (K L : Fin s → Subgroup T),
      (∀ i, 0 ≤ c i) ∧ (∀ i, K i ≤ L i) ∧
      (∀ h ∈ H, h ≠ 1 →
        (∑ i, c i * ((Nat.card {x : T ⧸ K i // h • x = x} : ℝ) -
          (Nat.card {x : T ⧸ L i // h • x = x} : ℝ))) ≤ -1) ∧
      ((∑ i, c i * ((Nat.card T : ℝ) / Nat.card (K i) -
        (Nat.card T : ℝ) / Nat.card (L i))) + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H) →
    Group.IsNilpotent H →
    ∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧
      (∀ x, k x⁻¹ = k x) ∧
      (∀ a : T → ℝ, (∀ x y, a (x * y) = a (y * x)) →
        (∀ x, a x⁻¹ = a x) → 0 ≤ ∑ x, a x * ∑ y, k (x⁻¹ * y) * a y) ∧
      (∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧
      (k 1 + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H

/-- Solvable non-nilpotent large stabilizers (`|T| < |H|^2`) without a permutation-difference sum certificate. -/
def H2 : Prop :=
  ∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ →
    (∃ h ∈ H, h⁻¹ ≠ h) →
    (∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g : T, g * b * g⁻¹ ∉ zpowers a) →
    Nat.card T < Nat.card H ^ 2 →
    Nat.card (centralizer (H : Set T)) < Nat.card H →
    H.index < Nat.card H →
    ¬ (∀ x y : H, x * y = y * x) →
    (¬ ∃ (s : ℕ) (c : Fin s → ℝ) (K L : Fin s → Subgroup T),
      (∀ i, 0 ≤ c i) ∧ (∀ i, K i ≤ L i) ∧
      (∀ h ∈ H, h ≠ 1 →
        (∑ i, c i * ((Nat.card {x : T ⧸ K i // h • x = x} : ℝ) -
          (Nat.card {x : T ⧸ L i // h • x = x} : ℝ))) ≤ -1) ∧
      ((∑ i, c i * ((Nat.card T : ℝ) / Nat.card (K i) -
        (Nat.card T : ℝ) / Nat.card (L i))) + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H) →
    ¬ Group.IsNilpotent H →
    Group.IsSolvable H →
    ∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧
      (∀ x, k x⁻¹ = k x) ∧
      (∀ a : T → ℝ, (∀ x y, a (x * y) = a (y * x)) →
        (∀ x, a x⁻¹ = a x) → 0 ≤ ∑ x, a x * ∑ y, k (x⁻¹ * y) * a y) ∧
      (∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧
      (k 1 + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H

/-- Nonsolvable large stabilizers (`|T| < |H|^2`) without a permutation-difference sum certificate. -/
def H3 : Prop :=
  ∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ →
    (∃ h ∈ H, h⁻¹ ≠ h) →
    (∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g : T, g * b * g⁻¹ ∉ zpowers a) →
    Nat.card T < Nat.card H ^ 2 →
    Nat.card (centralizer (H : Set T)) < Nat.card H →
    H.index < Nat.card H →
    ¬ (∀ x y : H, x * y = y * x) →
    (¬ ∃ (s : ℕ) (c : Fin s → ℝ) (K L : Fin s → Subgroup T),
      (∀ i, 0 ≤ c i) ∧ (∀ i, K i ≤ L i) ∧
      (∀ h ∈ H, h ≠ 1 →
        (∑ i, c i * ((Nat.card {x : T ⧸ K i // h • x = x} : ℝ) -
          (Nat.card {x : T ⧸ L i // h • x = x} : ℝ))) ≤ -1) ∧
      ((∑ i, c i * ((Nat.card T : ℝ) / Nat.card (K i) -
        (Nat.card T : ℝ) / Nat.card (L i))) + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H) →
    ¬ Group.IsSolvable H →
    ∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧
      (∀ x, k x⁻¹ = k x) ∧
      (∀ a : T → ℝ, (∀ x y, a (x * y) = a (y * x)) →
        (∀ x, a x⁻¹ = a x) → 0 ≤ ∑ x, a x * ∑ y, k (x⁻¹ * y) * a y) ∧
      (∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧
      (k 1 + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H

section PermDiffSum

private lemma fix_card_conj {T X : Type} [Group T] [MulAction T X] (g h : T) :
    Nat.card {x : X // (g * h) • x = x} = Nat.card {x : X // (h * g) • x = x} := by
  refine Nat.card_congr
    { toFun := fun x => ⟨g⁻¹ • x.1, by
        have hx : (g * h) • x.1 = x.1 := x.2
        simpa [mul_smul, inv_smul_smul] using congrArg (g⁻¹ • ·) hx⟩
      invFun := fun y => ⟨g • y.1, by
        have hy : (h * g) • y.1 = y.1 := y.2
        rw [mul_smul] at hy ⊢
        exact congrArg (g • ·) hy⟩
      left_inv := fun x => Subtype.ext (smul_inv_smul g x.1)
      right_inv := fun y => Subtype.ext (inv_smul_smul g y.1) }

private lemma fix_card_inv {T X : Type} [Group T] [MulAction T X] (g : T) :
    Nat.card {x : X // g⁻¹ • x = x} = Nat.card {x : X // g • x = x} := by
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1, by
        have hx : g⁻¹ • x.1 = x.1 := x.2
        simpa [smul_inv_smul] using congrArg (g • ·) hx.symm⟩
      invFun := fun y => ⟨y.1, by
        have hy : g • y.1 = y.1 := y.2
        simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) hy.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma quotient_card_real {T : Type} [Group T] [Finite T] (K : Subgroup T) :
    (Nat.card (T ⧸ K) : ℝ) = (Nat.card T : ℝ) / Nat.card K := by
  have hpos : (Nat.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmul : (Nat.card (T ⧸ K) : ℝ) * Nat.card K = Nat.card T := by
    exact_mod_cast K.index_mul_card
  exact (eq_div_iff hpos).mpr hmul

private lemma fiber_card_eq {T : Type} [Group T] [Fintype T]
    {K L : Subgroup T} (hKL : K ≤ L) (y : T ⧸ L) :
    let q : T ⧸ K → T ⧸ L :=
      Quotient.lift (fun t : T => (t : T ⧸ L))
        (fun _ _ h => QuotientGroup.eq.mpr (hKL (QuotientGroup.leftRel_apply.mp h)))
    Nat.card {x : T ⧸ K // q x = y} = K.relIndex L := by
  intro q
  have hbase : Nat.card {x : T ⧸ K // q x = ((1 : T) : T ⧸ L)} = K.relIndex L := by
    let f : L ⧸ K.subgroupOf L → {x : T ⧸ K // q x = ((1 : T) : T ⧸ L)} :=
      Quotient.lift
        (fun l : L => ⟨(l.1 : T ⧸ K), by
          change (l.1 : T ⧸ L) = ((1 : T) : T ⧸ L)
          exact QuotientGroup.eq.mpr (by simp [l.2])⟩)
        (fun a b h => Subtype.ext <| QuotientGroup.eq.mpr (by
          have hab : a⁻¹ * b ∈ K.subgroupOf L := QuotientGroup.leftRel_apply.mp h
          exact hab))
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro z₁ z₂ h
        induction z₁ using Quotient.inductionOn with
        | h l₁ =>
          induction z₂ using Quotient.inductionOn with
          | h l₂ =>
            have heq : (l₁.1 : T ⧸ K) = (l₂.1 : T ⧸ K) := congrArg Subtype.val h
            have hmem : l₁.1⁻¹ * l₂.1 ∈ K := (@QuotientGroup.eq T _ K l₁.1 l₂.1).mp heq
            exact QuotientGroup.eq.mpr hmem
      · rintro ⟨x, hx⟩
        induction x using Quotient.inductionOn with
        | h t =>
          have ht : t ∈ L := by
            have hq : (t : T ⧸ L) = ((1 : T) : T ⧸ L) := hx
            simpa using QuotientGroup.eq.mp hq
          exact ⟨((⟨t, ht⟩ : L) : L ⧸ K.subgroupOf L), rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hbij)]
    rfl
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  have hshift : Nat.card {x : T ⧸ K // q x = (g : T ⧸ L)} =
      Nat.card {x : T ⧸ K // q x = ((1 : T) : T ⧸ L)} := by
    have hqsmul : ∀ (a : T) (x : T ⧸ K), q (a • x) = a • q x := by
      intro a x
      induction x using Quotient.inductionOn with
      | h t => rfl
    refine Nat.card_congr
      { toFun := fun x => ⟨g⁻¹ • x.1, by
          rw [hqsmul, x.2]
          change ((g⁻¹ * g : T) : T ⧸ L) = ((1 : T) : T ⧸ L)
          simp⟩
        invFun := fun x => ⟨g • x.1, by
          rw [hqsmul, x.2]
          change ((g * 1 : T) : T ⧸ L) = (g : T ⧸ L)
          simp⟩
        left_inv := fun x => Subtype.ext (smul_inv_smul g x.1)
        right_inv := fun x => Subtype.ext (inv_smul_smul g x.1) }
  exact hshift.trans hbase

private lemma perm_diff_quad_nonneg {T : Type} [Group T] [Fintype T]
    {K L : Subgroup T} (hKL : K ≤ L) (a : T → ℝ) :
    0 ≤ ∑ s : T, ∑ t : T, a s *
      (((Nat.card {x : T ⧸ K // (s⁻¹ * t) • x = x} : ℝ) -
        (Nat.card {y : T ⧸ L // (s⁻¹ * t) • y = y} : ℝ)) * a t) := by
  classical
  let X := T ⧸ K
  let Y := T ⧸ L
  let q : X → Y :=
    Quotient.lift (fun t : T => (t : Y))
      (fun _ _ h => QuotientGroup.eq.mpr (hKL (QuotientGroup.leftRel_apply.mp h)))
  have hqsmul : ∀ (g : T) (x : X), q (g • x) = g • q x := by
    intro g x
    induction x using Quotient.inductionOn with
    | h t => rfl
  let d : ℕ := K.relIndex L
  have hdpos : 0 < d := by
    have hmul : Nat.card K * d = Nat.card L := by
      have hs := Subgroup.relIndex_inf_mul_relIndex (⊥ : Subgroup T) K L
      rw [bot_inf_eq, inf_eq_left.mpr hKL, Subgroup.relIndex_bot_left,
        Subgroup.relIndex_bot_left] at hs
      exact hs
    exact Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hmul
      exact Nat.card_pos.ne' hmul.symm
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  have hfiber : ∀ y : Y, ((univ.filter fun x : X => q x = y).card : ℝ) = (d : ℝ) := by
    intro y
    have hf : Nat.card {x : X // q x = y} = d := fiber_card_eq hKL y
    have heq : (univ.filter fun x : X => q x = y).card = Nat.card {x : X // q x = y} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact_mod_cast heq.trans hf
  let P : Matrix X X ℝ := Matrix.of fun x y =>
    (if x = y then 1 else 0) - if q x = q y then (d : ℝ)⁻¹ else 0
  have hPsym : ∀ x y, P x y = P y x := by
    intro x y
    simp only [P, Matrix.of_apply, eq_comm]
  have hPeq : ∀ (g : T) (x y : X), P (g • x) (g • y) = P x y := by
    intro g x y
    simp only [P, Matrix.of_apply, hqsmul, smul_left_cancel_iff]
  have hPidem : ∀ x y : X, (∑ z : X, P x z * P z y) = P x y := by
    intro x y
    have hsum_q : ∀ (w : Y), (∑ z : X, if q z = w then (1 : ℝ) else 0) = (d : ℝ) := by
      intro w
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hfiber w]
    have h1 : (∑ z : X, (if x = z then (1 : ℝ) else 0) * (if z = y then 1 else 0)) =
        if x = y then 1 else 0 := by
      rw [sum_eq_single y]
      · simp
      · intro z _ hz; simp [hz]
      · intro hy; exact (hy (mem_univ y)).elim
    have h2 : (∑ z : X, (if x = z then (1 : ℝ) else 0) * (if q z = q y then (d : ℝ)⁻¹ else 0)) =
        if q x = q y then (d : ℝ)⁻¹ else 0 := by
      rw [sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz.symm]
      · intro hx; exact (hx (mem_univ x)).elim
    have h3 : (∑ z : X, (if q x = q z then (d : ℝ)⁻¹ else 0) * (if z = y then 1 else 0)) =
        if q x = q y then (d : ℝ)⁻¹ else 0 := by
      rw [sum_eq_single y]
      · simp
      · intro z _ hz; simp [hz]
      · intro hy; exact (hy (mem_univ y)).elim
    have h4 : (∑ z : X, (if q x = q z then (d : ℝ)⁻¹ else 0) *
        (if q z = q y then (d : ℝ)⁻¹ else 0)) =
        if q x = q y then (d : ℝ)⁻¹ else 0 := by
      by_cases hxy : q x = q y
      · rw [if_pos hxy]
        have he : ∀ z : X, (if q x = q z then (d : ℝ)⁻¹ else 0) *
            (if q z = q y then (d : ℝ)⁻¹ else 0) =
            (d : ℝ)⁻¹ * (d : ℝ)⁻¹ * (if q z = q y then 1 else 0) := by
          intro z
          by_cases hz : q z = q y
          · simp [hz, hxy]
          · simp [hz]
        simp_rw [he, ← mul_sum, hsum_q]
        field_simp [hdR]
      · rw [if_neg hxy]
        apply sum_eq_zero
        intro z _
        by_cases hxz : q x = q z
        · simp [hxz, show q z ≠ q y from fun h => hxy (hxz.trans h)]
        · simp [hxz]
    simp only [P, Matrix.of_apply, sub_mul, mul_sub, sum_sub_distrib, h1, h2, h3, h4]
    ring
  let k0 : T → ℝ := fun g => ∑ x : X, P (g • x) x
  have hk0_formula : ∀ g : T,
      k0 g = (Nat.card {x : X // g • x = x} : ℝ) - (Nat.card {y : Y // g • y = y} : ℝ) := by
    intro g
    have hA : (∑ x : X, if g • x = x then (1 : ℝ) else 0) =
        (Nat.card {x : X // g • x = x} : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hB : (∑ x : X, if q (g • x) = q x then (d : ℝ)⁻¹ else 0) =
        (Nat.card {y : Y // g • y = y} : ℝ) := by
      have hsplit : (∑ x : X, if q (g • x) = q x then (d : ℝ)⁻¹ else 0) =
          ∑ y : Y, ∑ x : X with q x = y, if g • y = y then (d : ℝ)⁻¹ else 0 := by
        rw [← sum_fiberwise_of_maps_to (g := q) (t := univ) (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun y _ => sum_congr rfl fun x hx => ?_
        have hqx : q x = y := (mem_filter.mp hx).2
        rw [hqsmul, hqx]
      rw [hsplit]
      have hinner : ∀ y : Y, (∑ x : X with q x = y, if g • y = y then (d : ℝ)⁻¹ else 0) =
          if g • y = y then (1 : ℝ) else 0 := by
        intro y
        by_cases hy : g • y = y
        · rw [if_pos hy, sum_const, nsmul_eq_mul, hfiber y, mul_inv_cancel₀ hdR, if_pos hy]
        · simp [hy]
      simp_rw [hinner]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [k0, P, Matrix.of_apply, sum_sub_distrib, hA, hB]
  have hk0_inv : ∀ g : T, k0 g⁻¹ = k0 g := by
    intro g
    simp only [hk0_formula, fix_card_inv g]
  have hk0_gram : ∀ s t : T, k0 (s⁻¹ * t) = ∑ x : X, ∑ y : X, P (s • x) y * P (t • x) y := by
    intro s t
    calc
      k0 (s⁻¹ * t) = k0 ((s⁻¹ * t)⁻¹) := (hk0_inv _).symm
      _ = k0 (t⁻¹ * s) := by group
      _ = ∑ x : X, P ((t⁻¹ * s) • x) x := rfl
      _ = ∑ x : X, P (s • x) (t • x) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← hPeq t ((t⁻¹ * s) • x) x, ← mul_smul, show t * (t⁻¹ * s) = s by group]
      _ = ∑ x : X, ∑ y : X, P (s • x) y * P y (t • x) :=
        sum_congr rfl fun x _ => (hPidem (s • x) (t • x)).symm
      _ = ∑ x : X, ∑ y : X, P (s • x) y * P (t • x) y :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hPsym y (t • x)]
  have hgoal : (∑ s : T, ∑ t : T, a s *
      (((Nat.card {x : T ⧸ K // (s⁻¹ * t) • x = x} : ℝ) -
        (Nat.card {y : T ⧸ L // (s⁻¹ * t) • y = y} : ℝ)) * a t)) =
      ∑ s : T, ∑ t : T, a s * (k0 (s⁻¹ * t) * a t) :=
    sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [hk0_formula (s⁻¹ * t)]
  rw [hgoal]
  have hsum_eq : (∑ s : T, ∑ t : T, a s * (k0 (s⁻¹ * t) * a t)) =
      ∑ x : X, ∑ y : X, (∑ s : T, a s * P (s • x) y) ^ 2 := by
    calc
      _ = ∑ s : T, ∑ t : T, (a s * a t) * k0 (s⁻¹ * t) :=
        sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
      _ = ∑ s : T, ∑ t : T, ∑ x : X, ∑ y : X,
          (a s * P (s • x) y) * (a t * P (t • x) y) := by
        refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
        rw [hk0_gram, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => by ring
      _ = ∑ x : X, ∑ y : X, (∑ s : T, a s * P (s • x) y) ^ 2 := by
        rw [sum_comm]
        conv_lhs =>
          arg 2; ext t
          rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        conv_lhs =>
          arg 2; ext t
          rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sq, Fintype.sum_mul_sum]
        exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  rw [hsum_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private lemma perm_diff_sum_solves {T : Type} [Group T] [Fintype T]
    {H : Subgroup T}
    (hcert : ∃ (s : ℕ) (c : Fin s → ℝ) (K L : Fin s → Subgroup T),
      (∀ i, 0 ≤ c i) ∧ (∀ i, K i ≤ L i) ∧
      (∀ h ∈ H, h ≠ 1 →
        (∑ i, c i * ((Nat.card {x : T ⧸ K i // h • x = x} : ℝ) -
          (Nat.card {x : T ⧸ L i // h • x = x} : ℝ))) ≤ -1) ∧
      ((∑ i, c i * ((Nat.card T : ℝ) / Nat.card (K i) -
        (Nat.card T : ℝ) / Nat.card (L i))) + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H) :
    ∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧
      (∀ x, k x⁻¹ = k x) ∧
      (∀ a : T → ℝ, (∀ x y, a (x * y) = a (y * x)) →
        (∀ x, a x⁻¹ = a x) → 0 ≤ ∑ x, a x * ∑ y, k (x⁻¹ * y) * a y) ∧
      (∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧
      (k 1 + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H := by
  obtain ⟨s, c, K, L, hc, hKL, hneg, hsize⟩ := hcert
  let d : Fin s → T → ℝ := fun i g =>
    (Nat.card {x : T ⧸ K i // g • x = x} : ℝ) -
      (Nat.card {y : T ⧸ L i // g • y = y} : ℝ)
  let k : T → ℝ := fun g => ∑ i : Fin s, c i * d i g
  have hconj : ∀ x y : T, k (x * y) = k (y * x) := by
    intro x y
    refine sum_congr rfl fun i _ => ?_
    simp only [d, fix_card_conj x y]
  have hinv : ∀ x : T, k x⁻¹ = k x := by
    intro x
    refine sum_congr rfl fun i _ => ?_
    simp only [d, fix_card_inv x]
  refine ⟨k, hconj, hinv, fun a _ _ => ?_, hneg, ?_⟩
  · have hrearr : (∑ x : T, a x * ∑ y : T, k (x⁻¹ * y) * a y) =
        ∑ i : Fin s, c i * (∑ x : T, ∑ y : T, a x * (d i (x⁻¹ * y) * a y)) := by
      calc
        _ = ∑ x : T, ∑ y : T, ∑ i : Fin s, c i * (a x * (d i (x⁻¹ * y) * a y)) := by
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          simp only [k]
          rw [sum_mul, mul_sum]
          exact sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin s, ∑ x : T, ∑ y : T, c i * (a x * (d i (x⁻¹ * y) * a y)) := by
          rw [sum_comm]
          conv_lhs =>
            arg 2; ext y
            rw [sum_comm]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => sum_comm
        _ = _ := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
    rw [hrearr]
    exact sum_nonneg fun i _ => mul_nonneg (hc i) (perm_diff_quad_nonneg (hKL i) a)
  · have h1 : k 1 = ∑ i : Fin s, c i * ((Nat.card T : ℝ) / Nat.card (K i) -
        (Nat.card T : ℝ) / Nat.card (L i)) := by
      refine sum_congr rfl fun i _ => ?_
      have h1K : Nat.card {x : T ⧸ K i // (1 : T) • x = x} = Nat.card (T ⧸ K i) :=
        Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => one_smul T _)
      have h1L : Nat.card {y : T ⧸ L i // (1 : T) • y = y} = Nat.card (T ⧸ L i) :=
        Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => one_smul T _)
      simp only [d, h1K, h1L, quotient_card_real (K i), quotient_card_real (L i)]
    rwa [h1]

end PermDiffSum

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2403_17783_R3.H2 := by
  unfold OMA.R_arxiv_2403_17783_R3.H2
  intro h1 h2 h3 T _ _ _ hna H ht hi hpf hlt
  have hcent : Nat.card (centralizer (H : Set T)) < Nat.card H := by
    have hb := OMA.R_arxiv_2403_17783_R3.simple_centralizer_bound hna H
    rw [sq] at hlt
    exact Nat.lt_of_mul_lt_mul_left (hb.trans_lt hlt)
  have hidx : H.index < Nat.card H := by
    have hm : Nat.card H * H.index = Nat.card T := by
      rw [mul_comm]
      exact H.index_mul_card
    rw [sq] at hlt
    exact Nat.lt_of_mul_lt_mul_left (hm.trans_lt hlt)
  have hnab : ¬ (∀ x y : H, x * y = y * x) := by
    intro hab
    have hle : H ≤ centralizer (H : Set T) := fun x hx =>
      mem_centralizer_iff.mpr fun y hy =>
        (congrArg Subtype.val (hab ⟨y, hy⟩ ⟨x, hx⟩))
    exact hcent.not_ge (Subgroup.card_le_of_le hle)
  by_cases hcert : ∃ (s : ℕ) (c : Fin s → ℝ) (K L : Fin s → Subgroup T),
      (∀ i, 0 ≤ c i) ∧ (∀ i, K i ≤ L i) ∧
      (∀ h ∈ H, h ≠ 1 →
        (∑ i, c i * ((Nat.card {x : T ⧸ K i // h • x = x} : ℝ) -
          (Nat.card {x : T ⧸ L i // h • x = x} : ℝ))) ≤ -1) ∧
      ((∑ i, c i * ((Nat.card T : ℝ) / Nat.card (K i) -
        (Nat.card T : ℝ) / Nat.card (L i))) + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H
  · exact perm_diff_sum_solves hcert
  · by_cases hnil : Group.IsNilpotent H
    · exact h1 T hna H ht hi hpf hlt hcent hidx hnab hcert hnil
    · by_cases hsol : Group.IsSolvable H
      · exact h2 T hna H ht hi hpf hlt hcent hidx hnab hcert hnil hsol
      · exact h3 T hna H ht hi hpf hlt hcent hidx hnab hcert hsol

end OMA.R_arxiv_2403_17783_R3_H2_R1
