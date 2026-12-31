import OMAReductions.R_Green60_green_60_R4

/-!
沿用 lefttosolve2/open-math-agents 的 Green60.green_60.R1 与 R1.H1
（Apache-2.0）的能量估计与小集合估计。每一步排除一元多项式的根，
使所得立方体避开指定代数集。
-/
open Finset
open scoped Pointwise Classical
noncomputable section
namespace GreenExtract
private lemma card_le_card_add_self {A : Finset ℕ} (hA : 1 ≤ A.card) :
    A.card ≤ (A + A).card := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hsub : A.image (a + ·) ⊆ A + A := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.add_mem_add ha hx
  calc A.card = (A.image (a + ·)).card := (Finset.card_image_of_injective A (add_right_injective a)).symm
    _ ≤ (A + A).card := Finset.card_le_card hsub

private lemma cauchy_schwarz_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
    have h1 : ∀ i, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
        ∑ j ∈ s, (f j : ℤ) ^ 2 := by
      intro i
      calc ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2
          = ∑ j ∈ s, ((f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2) :=
              Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ _j ∈ s, (f i : ℤ) ^ 2) - (∑ j ∈ s, 2 * (f i : ℤ) * (f j : ℤ)) +
              ∑ j ∈ s, (f j : ℤ) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
              ∑ j ∈ s, (f j : ℤ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : ∑ i ∈ s, ((s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
        ∑ j ∈ s, (f j : ℤ) ^ 2) =
        (s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) -
        2 * (∑ i ∈ s, (f i : ℤ)) * (∑ j ∈ s, (f j : ℤ)) +
        (s.card : ℤ) * (∑ j ∈ s, (f j : ℤ) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      congr 2
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    calc ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2
        = ∑ i ∈ s, ((s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
            ∑ j ∈ s, (f j : ℤ) ^ 2) := Finset.sum_congr rfl fun i _ => h1 i
      _ = (s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) -
            2 * (∑ i ∈ s, (f i : ℤ)) * (∑ j ∈ s, (f j : ℤ)) +
            (s.card : ℤ) * (∑ j ∈ s, (f j : ℤ) ^ 2) := h2
      _ = 2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by ring
  have hZ : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 := by linarith
  exact_mod_cast hZ

private lemma card_energy_ge (X : Finset ℕ) :
    X.card ^ 4 ≤ (X + X).card *
      (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  let r : ℕ → ℕ := fun s => ((X ×ˢ X).filter (fun p => p.1 + p.2 = s)).card
  have hsum_r : ∑ s ∈ X + X, r s = X.card ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := X ×ˢ X) (t := X + X)
      (f := fun p : ℕ × ℕ => p.1 + p.2)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.add_mem_add h1 h2)
    rw [Finset.card_product, ← sq] at hfib
    simpa [r] using hfib.symm
  have hQ_eq :
      (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
      ∑ s ∈ X + X, (r s) ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := ((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2))
      (t := X + X)
      (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.1.2)
      (fun q hq => by
        have hmem := (Finset.mem_filter.mp hq).1
        rcases Finset.mem_product.mp (Finset.mem_product.mp hmem).1 with ⟨h1, h2⟩
        exact Finset.add_mem_add h1 h2)
    rw [hfib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hset :
        (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).filter
          (fun q => q.1.1 + q.1.2 = s) =
        ((X ×ˢ X).filter (fun p => p.1 + p.2 = s)) ×ˢ
          ((X ×ˢ X).filter (fun p => p.1 + p.2 = s)) := by
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hp, hq⟩, heq⟩, hps⟩
        exact ⟨⟨hp, hps⟩, ⟨hq, heq.symm.trans hps⟩⟩
      · rintro ⟨⟨hp, hps⟩, ⟨hq, hqs⟩⟩
        exact ⟨⟨⟨hp, hq⟩, hps.trans hqs.symm⟩, hps⟩
    rw [hset, Finset.card_product, sq]
  rw [hQ_eq]
  have hcs := cauchy_schwarz_nat (X + X) r
  rw [hsum_r] at hcs
  have h4 : (X.card ^ 2) ^ 2 = X.card ^ 4 := by ring
  rwa [h4] at hcs

private lemma two_mul_sum_shifts_le (X : Finset ℕ) :
    2 * ∑ b ∈ ((X ×ˢ X).filter (fun p => p.2 < p.1)).image (fun p => p.1 - p.2),
      (X.filter (fun x => x + b ∈ X)).card ≤ X.card ^ 2 := by
  let P := (X ×ˢ X).filter (fun p => p.2 < p.1)
  let D := P.image (fun p => p.1 - p.2)
  have hsum : ∑ b ∈ D, (X.filter (fun x => x + b ∈ X)).card = P.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := P) (t := D)
      (f := fun p : ℕ × ℕ => p.1 - p.2) (fun p hp => Finset.mem_image_of_mem _ hp)
    rw [hfib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbpos : 0 < b := by
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      have hlt := (Finset.mem_filter.mp hp).2
      omega
    refine Finset.card_bij (fun x _ => (x + b, x)) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, hxbX⟩
      simp only [P, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hxbX, hxX⟩, by omega⟩, by omega⟩
    · intro x₁ _ x₂ _ h
      exact (Prod.mk.inj h).2
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨⟨hp1, hp2⟩, hlt⟩, hsub⟩
      refine ⟨p.2, Finset.mem_filter.mpr ⟨hp2, ?_⟩, ?_⟩
      · have : p.2 + b = p.1 := by omega
        rwa [this]
      · exact Prod.ext (by omega) rfl
  rw [hsum]
  let P' := (X ×ˢ X).filter (fun p => p.1 < p.2)
  have hdisj : Disjoint P P' := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hp').2
    omega
  have hcard_eq : P.card = P'.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [P, P', Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      simp only [P, P', Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have hsub : P ∪ P' ⊆ X ×ˢ X :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle : (P ∪ P').card ≤ (X ×ˢ X).card := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, ← hcard_eq, ← two_mul,
      Finset.card_product, ← sq] at hle
  exact hle

private lemma energy_eq_diag_add_two_mul_shifts (X : Finset ℕ) :
    (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
      X.card ^ 2 + 2 * ∑ b ∈ ((X ×ˢ X).filter (fun p => p.2 < p.1)).image (fun p => p.1 - p.2),
        (X.filter (fun x => x + b ∈ X)).card ^ 2 := by
  let Q := ((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  let Qeq := Q.filter (fun q => q.1.1 = q.2.1)
  let Qgt := Q.filter (fun q => q.2.1 < q.1.1)
  let Qlt := Q.filter (fun q => q.1.1 < q.2.1)
  let D := ((X ×ˢ X).filter (fun p => p.2 < p.1)).image (fun p => p.1 - p.2)
  have hQ_union : Q = Qeq ∪ (Qgt ∪ Qlt) := by
    ext q
    simp only [Qeq, Qgt, Qlt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      rcases lt_trichotomy q.1.1 q.2.1 with hlt | heq | hgt
      · exact Or.inr (Or.inr ⟨hq, hlt⟩)
      · exact Or.inl ⟨hq, heq⟩
      · exact Or.inr (Or.inl ⟨hq, hgt⟩)
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hd1 : Disjoint Qeq (Qgt ∪ Qlt) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have heq := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hgt | hlt
    · have := (Finset.mem_filter.mp hgt).2; omega
    · have := (Finset.mem_filter.mp hlt).2; omega
  have hd2 : Disjoint Qgt Qlt := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hQeq_card : Qeq.card = X.card ^ 2 := by
    have hbij : Qeq.card = (X ×ˢ X).card := by
      refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
      · intro q hq
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
      · intro q₁ hq₁ q₂ hq₂ h1
        have heq₁ := (Finset.mem_filter.mp hq₁).2
        have hsum₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
        have heq₂ := (Finset.mem_filter.mp hq₂).2
        have hsum₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
        have hq1_2 : q₁.2 = q₁.1 := Prod.ext heq₁.symm (by omega)
        have hq2_2 : q₂.2 = q₂.1 := Prod.ext heq₂.symm (by omega)
        exact Prod.ext h1 (by rw [hq1_2, hq2_2, h1])
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        refine ⟨(p, p), ?_, rfl⟩
        simp [Qeq, Q, hp1, hp2]
    rw [hbij, Finset.card_product, sq]
  have hQlt_card : Qlt.card = Qgt.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [Qlt, Qgt, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, hq.1.2.symm⟩, hq.2⟩
    · intro q₁ _ q₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro q hq
      simp only [Qlt, Qgt, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨(q.2, q.1), ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, hq.1.2.symm⟩, hq.2⟩, rfl⟩
  have hQgt_card : Qgt.card = ∑ b ∈ D, (X.filter (fun x => x + b ∈ X)).card ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := Qgt) (t := D)
      (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 - q.2.1)
      (fun q hq => by
        rcases Finset.mem_filter.mp hq with ⟨hqQ, hlt⟩
        rcases Finset.mem_filter.mp hqQ with ⟨hqP, _⟩
        rcases Finset.mem_product.mp hqP with ⟨hq1, hq2⟩
        rcases Finset.mem_product.mp hq1 with ⟨h11, _⟩
        rcases Finset.mem_product.mp hq2 with ⟨h21, _⟩
        refine Finset.mem_image.mpr ⟨(q.1.1, q.2.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨h11, h21⟩, hlt⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbpos : 0 < b := by
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      have hlt := (Finset.mem_filter.mp hp).2
      omega
    let sh := X.filter (fun x => x + b ∈ X)
    have hbij : (Qgt.filter (fun q => q.1.1 - q.2.1 = b)).card = (sh ×ˢ sh).card := by
      refine Finset.card_bij (fun q _ => (q.2.1, q.1.2)) ?_ ?_ ?_
      · intro q hq
        simp only [Qgt, Q, sh, Finset.mem_filter, Finset.mem_product] at hq ⊢
        rcases hq with ⟨⟨⟨⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩, hsum⟩, hlt⟩, hsub⟩
        have h11_eq : q.2.1 + b = q.1.1 := by omega
        have h22_eq : q.1.2 + b = q.2.2 := by omega
        exact ⟨⟨h21, h11_eq.symm ▸ h11⟩, ⟨h12, h22_eq.symm ▸ h22⟩⟩
      · intro q₁ hq₁ q₂ hq₂ h
        simp only [Qgt, Q, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
        have h21 : q₁.2.1 = q₂.2.1 := (Prod.mk.inj h).1
        have h12 : q₁.1.2 = q₂.1.2 := (Prod.mk.inj h).2
        have h11 : q₁.1.1 = q₂.1.1 := by omega
        have h22 : q₁.2.2 = q₂.2.2 := by omega
        exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
      · intro r hr
        simp only [sh, Finset.mem_product, Finset.mem_filter] at hr
        rcases hr with ⟨⟨hr1, hr1b⟩, ⟨hr2, hr2b⟩⟩
        refine ⟨((r.1 + b, r.2), (r.1, r.2 + b)), ?_, rfl⟩
        simp only [Qgt, Q, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨⟨⟨hr1b, hr2⟩, ⟨hr1, hr2b⟩⟩, by omega⟩, by omega⟩, by omega⟩
    rw [hbij, Finset.card_product, sq]
  change Q.card = X.card ^ 2 + 2 * ∑ b ∈ D, (X.filter (fun x => x + b ∈ X)).card ^ 2
  rw [hQ_union, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      hQeq_card, hQlt_card, ← two_mul, hQgt_card]

private lemma exists_good_shift {X A Bad : Finset ℕ} (hXA : X ⊆ A)
    (hbig : (2 * Bad.card + 1) * (A + A).card < X.card ^ 2) :
    ∃ b : ℕ, 0 < b ∧ b ∉ Bad ∧
      X.card ^ 2 ≤ (A + A).card * ((X.filter (fun x => x + b ∈ X)).card + 2 * Bad.card + 1) := by
  let S := (A + A).card
  let D := ((X ×ˢ X).filter (fun p => p.2 < p.1)).image (fun p => p.1 - p.2)
  let G := D \ Bad
  let sh : ℕ → Finset ℕ := fun b => X.filter (fun x => x + b ∈ X)
  have hXpos : 0 < X.card ^ 2 := by omega
  have hsubAA : X + X ⊆ A + A := Finset.add_subset_add hXA hXA
  have hcardAA : (X + X).card ≤ S := Finset.card_le_card hsubAA
  have hE_ge : X.card ^ 4 ≤ S * (X.card ^ 2 + 2 * ∑ b ∈ D, (sh b).card ^ 2) := by
    have h1 := card_energy_ge X
    rw [energy_eq_diag_add_two_mul_shifts X] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ hcardAA)
  have hsplit : ∑ b ∈ D, (sh b).card ^ 2 =
      (∑ b ∈ D ∩ Bad, (sh b).card ^ 2) + (∑ b ∈ G, (sh b).card ^ 2) := by
    have hdu : D = (D ∩ Bad) ∪ G := by
      ext x
      simp only [G, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint (D ∩ Bad) G := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    conv_lhs => rw [hdu]
    exact Finset.sum_union hdisj
  have hbad_le : ∑ b ∈ D ∩ Bad, (sh b).card ^ 2 ≤ Bad.card * X.card ^ 2 := by
    calc ∑ b ∈ D ∩ Bad, (sh b).card ^ 2
        ≤ ∑ _b ∈ D ∩ Bad, X.card ^ 2 :=
            Finset.sum_le_sum fun b _ => Nat.pow_le_pow_left (Finset.card_filter_le X _) 2
      _ = (D ∩ Bad).card * X.card ^ 2 := by simp
      _ ≤ Bad.card * X.card ^ 2 :=
            Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)
  have hGne : G.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsumD : ∑ b ∈ D, (sh b).card ^ 2 ≤ Bad.card * X.card ^ 2 := by
      rw [hsplit, hempty, Finset.sum_empty, add_zero]
      exact hbad_le
    have hE_le : X.card ^ 2 + 2 * ∑ b ∈ D, (sh b).card ^ 2 ≤ (2 * Bad.card + 1) * X.card ^ 2 := by
      nlinarith
    have hcontra : X.card ^ 2 * X.card ^ 2 ≤ ((2 * Bad.card + 1) * S) * X.card ^ 2 := by
      calc X.card ^ 2 * X.card ^ 2 = X.card ^ 4 := by ring
        _ ≤ S * (X.card ^ 2 + 2 * ∑ b ∈ D, (sh b).card ^ 2) := hE_ge
        _ ≤ S * ((2 * Bad.card + 1) * X.card ^ 2) := Nat.mul_le_mul_left S hE_le
        _ = ((2 * Bad.card + 1) * S) * X.card ^ 2 := by ring
    have hle := Nat.le_of_mul_le_mul_right hcontra hXpos
    dsimp only [S] at hle
    omega
  obtain ⟨b, hbG, hbmax⟩ := Finset.exists_max_image G (fun c => (sh c).card) hGne
  have hbD : b ∈ D := (Finset.mem_sdiff.mp hbG).1
  have hbNotBad : b ∉ Bad := (Finset.mem_sdiff.mp hbG).2
  have hbpos : 0 < b := by
    rcases Finset.mem_image.mp hbD with ⟨p, hp, rfl⟩
    have hlt := (Finset.mem_filter.mp hp).2
    omega
  have hG_le : 2 * ∑ c ∈ G, (sh c).card ^ 2 ≤ (sh b).card * X.card ^ 2 := by
    have h1 : ∑ c ∈ G, (sh c).card ^ 2 ≤ (sh b).card * ∑ c ∈ G, (sh c).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      rw [sq]
      exact Nat.mul_le_mul_right _ (hbmax c hc)
    have h2 : ∑ c ∈ G, (sh c).card ≤ ∑ c ∈ D, (sh c).card :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have h3 : 2 * ∑ c ∈ D, (sh c).card ≤ X.card ^ 2 := two_mul_sum_shifts_le X
    calc 2 * ∑ c ∈ G, (sh c).card ^ 2
        ≤ 2 * ((sh b).card * ∑ c ∈ G, (sh c).card) := Nat.mul_le_mul_left 2 h1
      _ = (sh b).card * (2 * ∑ c ∈ G, (sh c).card) := by ring
      _ ≤ (sh b).card * (2 * ∑ c ∈ D, (sh c).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 h2)
      _ ≤ (sh b).card * X.card ^ 2 := Nat.mul_le_mul_left _ h3
  have hE_le : X.card ^ 2 + 2 * ∑ c ∈ D, (sh c).card ^ 2 ≤
      ((sh b).card + 2 * Bad.card + 1) * X.card ^ 2 := by
    rw [hsplit, mul_add]
    nlinarith [hbad_le, hG_le]
  have hmul : X.card ^ 2 * X.card ^ 2 ≤ (S * ((sh b).card + 2 * Bad.card + 1)) * X.card ^ 2 := by
    calc X.card ^ 2 * X.card ^ 2 = X.card ^ 4 := by ring
      _ ≤ S * (X.card ^ 2 + 2 * ∑ c ∈ D, (sh c).card ^ 2) := hE_ge
      _ ≤ S * (((sh b).card + 2 * Bad.card + 1) * X.card ^ 2) := Nat.mul_le_mul_left S hE_le
      _ = (S * ((sh b).card + 2 * Bad.card + 1)) * X.card ^ 2 := by ring
  exact ⟨b, hbpos, hbNotBad, Nat.le_of_mul_le_mul_right hmul hXpos⟩

abbrev I := Fin 5
abbrev V := Finset (Fin 4)
abbrev Poly := MvPolynomial I ℚ

def Lines (p : Poly) (D : ℕ) : Prop :=
  ∀ a b : I → ℚ, ∃ f : Polynomial ℚ, f.natDegree ≤ D ∧
    ∀ t : ℚ, f.eval t = MvPolynomial.eval (fun i => a i + t * b i) p

lemma lines (p : Poly) : ∃ D, Lines p D := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun a b => ⟨Polynomial.C c,by simp, fun t => by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨D,hd⟩ := hp
    obtain ⟨E,he⟩ := hq
    refine ⟨max D E,fun a b => ?_⟩
    obtain ⟨f,hf,hf'⟩ := hd a b
    obtain ⟨g,hg,hg'⟩ := he a b
    exact ⟨f+g,Polynomial.natDegree_add_le _ _ |>.trans (max_le_max hf hg),
      fun t => by simp [hf',hg']⟩
  | mul_X p i hp =>
    obtain ⟨D,hd⟩ := hp
    refine ⟨D+1,fun a b => ?_⟩
    obtain ⟨f,hf,hf'⟩ := hd a b
    
    refine ⟨f * (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)), Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf
        ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp))))),
        fun t => by simp [hf']; exact Or.inl (mul_comm _ _)⟩

lemma exclude {p : Poly} {D : ℕ} (hd : Lines p D) (a b : I → ℚ) (z : ℚ)
    (h : MvPolynomial.eval (fun i => a i + z * b i) p ≠ 0) :
    ∃ Bad : Finset ℕ, Bad.card ≤ D ∧
      ∀ t : ℕ, t ∉ Bad → MvPolynomial.eval (fun i => a i + t * b i) p ≠ 0 := by
  obtain ⟨f,hf,hf'⟩ := hd a b
  have hn : f ≠ 0 := by
    rw [← hf'] at h
    exact fun e => h (by rw [e,Polynomial.eval_zero])
  refine ⟨f.roots.toFinset.image (fun q => q.num.natAbs),
    card_image_le.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hf)),?_⟩
  intro t ht he
  rw [← hf'] at he
  apply ht
  simpa using mem_image_of_mem (fun q : ℚ => q.num.natAbs)
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr he))

lemma exclude_coord {p : Poly} {D : ℕ} (hd : Lines p D) {y : I → ℚ}
    (h : MvPolynomial.eval y p ≠ 0) (j : I) :
    ∃ Bad : Finset ℕ, Bad.card ≤ D ∧
      ∀ t : ℕ, t ∉ Bad → MvPolynomial.eval (Function.update y j t) p ≠ 0 := by
  let a := Function.update y j 0
  let b : I → ℚ := Pi.single j (1:ℚ)
  have he (t : ℚ) : (fun i => a i + t * b i) = Function.update y j t := by
    funext i
    by_cases hi : i = j <;> simp [hi,a,b]
  simpa only [he] using exclude hd a b (y j) (by simpa only [he,Function.update_eq_self] using h)

set_option maxHeartbeats 1200000 in
lemma extract {p : Poly} {D M : ℕ} (hd : Lines p D) (hp : p ≠ 0)
    {A : Finset ℕ} (hA1 : 1 ≤ A.card)
    (hthresh : (M + 2 * D + 1) * (2 * (A + A).card) ^ (2 ^ 4 - 1) ≤ A.card ^ (2 ^ 4)) :
    ∀ J : V, ∃ (b : Fin 4 → ℕ) (y : I → ℚ) (X : Finset ℕ), X ⊆ A ∧
      MvPolynomial.eval y p ≠ 0 ∧
      (∀ i ∈ J, 0 < b i ∧ y i.succ = b i) ∧
      (∀ x ∈ X, ∀ R ⊆ J, x + ∑ i ∈ R, b i ∈ A) ∧
      A.card ^ (2 ^ J.card) ≤ X.card * (2 * (A + A).card) ^ (2 ^ J.card - 1) := by
  let S := (A + A).card
  have hN_le_S : A.card ≤ S := card_le_card_add_self hA1
  have hS_pos : 0 < S := by omega
  have h2S_pos : 0 < 2 * S := by omega
  have hN_le_2S : A.card ≤ 2 * S := by omega
  intro J
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy⟩ : ∃ y, MvPolynomial.eval y p ≠ 0 := by
      by_contra! h
      exact hp (MvPolynomial.funext fun y => by rw [h,map_zero])
    refine ⟨fun _ => 0,y,A,Finset.Subset.rfl,hy,by simp,?_,by simp⟩
    intro x hx R hR
    simpa using hx
  | @insert i J hi ih =>
    obtain ⟨b,y,X,hXA,hy,hb,hXmem,hXsize⟩ := ih
    obtain ⟨Bad,hBad_card,hbad⟩ := exclude_coord hd hy i.succ
    rw [card_insert_of_notMem hi]
    let j := J.card
    have hj1 : j + 1 ≤ 4 := by
      have hj := card_le_univ (insert i J)
      rw [card_insert_of_notMem hi,Fintype.card_fin] at hj
      exact hj
    have h2j1_le_2d : 2 ^ (j + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hj1
    have h2j1_pos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
    have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hN_step : (M + 2 * D + 1) * (2 * S) ^ (2 ^ (j + 1) - 1) ≤ A.card ^ (2 ^ (j + 1)) := by
      have hpow_mul :
          (M + 2 * D + 1) * (2 * S) ^ (2 ^ (j + 1) - 1) * (2 * S) ^ (2 ^ 4 - 2 ^ (j + 1)) ≤
          A.card ^ (2 ^ (j + 1)) * (2 * S) ^ (2 ^ 4 - 2 ^ (j + 1)) := by
        have h1 : (2 * S) ^ (2 ^ (j + 1) - 1) * (2 * S) ^ (2 ^ 4 - 2 ^ (j + 1)) =
            (2 * S) ^ (2 ^ 4 - 1) := by
          rw [← pow_add]
          congr 1
          omega
        have h2 : A.card ^ (2 ^ 4) ≤ A.card ^ (2 ^ (j + 1)) * (2 * S) ^ (2 ^ 4 - 2 ^ (j + 1)) := by
          calc A.card ^ (2 ^ 4)
              = A.card ^ (2 ^ (j + 1) + (2 ^ 4 - 2 ^ (j + 1))) := by congr 1; omega
            _ = A.card ^ (2 ^ (j + 1)) * A.card ^ (2 ^ 4 - 2 ^ (j + 1)) := pow_add _ _ _
            _ ≤ A.card ^ (2 ^ (j + 1)) * (2 * S) ^ (2 ^ 4 - 2 ^ (j + 1)) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_le_2S _)
        calc (M + 2 * D + 1) * (2 * S) ^ (2 ^ (j + 1) - 1) * (2 * S) ^ (2 ^ 4 - 2 ^ (j + 1))
            = (M + 2 * D + 1) * (2 * S) ^ (2 ^ 4 - 1) := by rw [mul_assoc, h1]
          _ ≤ A.card ^ (2 ^ 4) := hthresh
          _ ≤ A.card ^ (2 ^ (j + 1)) * (2 * S) ^ (2 ^ 4 - 2 ^ (j + 1)) := h2
      exact Nat.le_of_mul_le_mul_right hpow_mul (pow_pos h2S_pos _)
    have hX2_bound : A.card ^ (2 ^ (j + 1)) ≤ X.card ^ 2 * (2 * S) ^ (2 ^ (j + 1) - 2) := by
      have hsq := Nat.pow_le_pow_left hXsize 2
      rw [mul_pow, ← pow_mul, ← pow_mul] at hsq
      have he1 : 2 ^ j * 2 = 2 ^ (j + 1) := by rw [pow_succ]
      have he2 : (2 ^ j - 1) * 2 = 2 ^ (j + 1) - 2 := by
        rw [pow_succ]
        omega
      rwa [he1, he2] at hsq
    have hX2_ge : (M + 2 * D + 1) * (2 * S) ≤ X.card ^ 2 := by
      have hmul :
          ((M + 2 * D + 1) * (2 * S)) * (2 * S) ^ (2 ^ (j + 1) - 2) ≤
          X.card ^ 2 * (2 * S) ^ (2 ^ (j + 1) - 2) := by
        have hexp : 1 + (2 ^ (j + 1) - 2) = 2 ^ (j + 1) - 1 := by
          have : 2 ≤ 2 ^ (j + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        calc ((M + 2 * D + 1) * (2 * S)) * (2 * S) ^ (2 ^ (j + 1) - 2)
            = (M + 2 * D + 1) * ((2 * S) ^ 1 * (2 * S) ^ (2 ^ (j + 1) - 2)) := by ring
          _ = (M + 2 * D + 1) * (2 * S) ^ (2 ^ (j + 1) - 1) := by rw [← pow_add, hexp]
          _ ≤ A.card ^ (2 ^ (j + 1)) := hN_step
          _ ≤ X.card ^ 2 * (2 * S) ^ (2 ^ (j + 1) - 2) := hX2_bound
      exact Nat.le_of_mul_le_mul_right hmul (pow_pos h2S_pos _)
    have h2bad_le : 2 * (2 * Bad.card + 1) * S ≤ X.card ^ 2 := by
      have h1 : 2 * Bad.card + 1 ≤ M + 2 * D + 1 := by omega
      calc 2 * (2 * Bad.card + 1) * S = (2 * Bad.card + 1) * (2 * S) := by ring
        _ ≤ (M + 2 * D + 1) * (2 * S) := Nat.mul_le_mul_right _ h1
        _ ≤ X.card ^ 2 := hX2_ge
    have hbig : (2 * Bad.card + 1) * S < X.card ^ 2 := by
      have hpos : 0 < (2 * Bad.card + 1) * S := Nat.mul_pos (by omega) hS_pos
      linarith
    obtain ⟨bj, hbj_pos, hbj_not_bad, hshift⟩ := exists_good_shift hXA hbig
    let X' := X.filter (fun x => x + bj ∈ X)
    let b' := Function.update b i bj
    have hX'_ge : X.card ^ 2 ≤ X'.card * (2 * S) := by
      have h2 := Nat.mul_le_mul_left 2 hshift
      have h2' : 2 * X.card ^ 2 ≤ X'.card * (2 * S) + 2 * (2 * Bad.card + 1) * S := by
        calc 2 * X.card ^ 2
            ≤ 2 * (S * (X'.card + 2 * Bad.card + 1)) := h2
          _ = X'.card * (2 * S) + 2 * (2 * Bad.card + 1) * S := by ring
      omega
    have hX'_size : A.card ^ (2 ^ (j + 1)) ≤ X'.card * (2 * S) ^ (2 ^ (j + 1) - 1) := by
      have hexp : 1 + (2 ^ (j + 1) - 2) = 2 ^ (j + 1) - 1 := by
        have : 2 ≤ 2 ^ (j + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      calc A.card ^ (2 ^ (j + 1))
          ≤ X.card ^ 2 * (2 * S) ^ (2 ^ (j + 1) - 2) := hX2_bound
        _ ≤ (X'.card * (2 * S)) * (2 * S) ^ (2 ^ (j + 1) - 2) := Nat.mul_le_mul_right _ hX'_ge
        _ = X'.card * ((2 * S) ^ 1 * (2 * S) ^ (2 ^ (j + 1) - 2)) := by ring
        _ = X'.card * (2 * S) ^ (2 ^ (j + 1) - 1) := by rw [← pow_add, hexp]
    refine ⟨b',Function.update y i.succ (bj:ℚ),X', (filter_subset _ _).trans hXA,
      hbad _ hbj_not_bad,?_,?_,hX'_size⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · simpa [b'] using hbj_pos
      have hn : k ≠ i := fun e => hi (e ▸ hk)
      simpa [b',hn, Function.update_of_ne (show k.succ ≠ i.succ by simpa)] using hb k hk
    · intro x hx R hr
      obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
      have h' (T : V) (hT : T ⊆ insert i J) (hiT : i ∉ T) :
          T ⊆ J ∧ (∑ k ∈ T, b' k) = ∑ k ∈ T, b k := by
        refine ⟨fun k hk => (mem_insert.mp (hT hk)).resolve_left (fun e => hiT (e ▸ hk)),?_⟩
        exact sum_congr rfl fun k hk => Function.update_of_ne (show k ≠ i from fun e => hiT (e ▸ hk)) _ _
      by_cases hmem : i ∈ R
      · obtain ⟨hsub,hs⟩ := h' (R.erase i) ((erase_subset _ _).trans hr) (notMem_erase _ _)
        rw [← add_sum_erase R b' hmem,hs,← add_assoc,show b' i = bj by simp [b']]
        exact hXmem _ hx2 _ hsub
      obtain ⟨hsub,hs⟩ := h' R hr hmem
      rw [hs]
      exact hXmem _ hx1 _ hsub
lemma prime_sq_dvd_of_isSquare {q n : ℕ} (hq : q.Prime) (hn : IsSquare n)
    (hdvd : q ∣ n) : q ^ 2 ∣ n := by
  rcases hn with ⟨r, rfl⟩
  have hqr : q ∣ r := (hq.dvd_mul.mp hdvd).elim id id
  rcases hqr with ⟨k, rfl⟩
  exact ⟨k * k, by ring⟩

lemma isSquare_div_prime_sq {q n : ℕ} (hq : q.Prime) (hn : IsSquare n)
    (hdvd : q ^ 2 ∣ n) : IsSquare (n / q ^ 2) := by
  rcases hn with ⟨r, rfl⟩
  have hqr : q ∣ r := by
    have hqrr : q ∣ r * r := dvd_trans ⟨q, by ring⟩ hdvd
    exact (hq.dvd_mul.mp hqrr).elim id id
  rcases hqr with ⟨k, rfl⟩
  refine ⟨k, ?_⟩
  have hq2 : 0 < q ^ 2 := pow_pos hq.pos 2
  have heq : q * k * (q * k) = q ^ 2 * (k * k) := by ring
  rw [heq, Nat.mul_div_cancel_left _ hq2]

lemma primitive :
    ∀ (m : ℕ) (x : I → ℕ), x 0 = m → (∀ i, 0 < x i) →
      (∀ S : V, IsSquare (x 0 + ∑ i ∈ S, x i.succ)) →
      ∃ (t : ℕ) (y : I → ℕ), 0 < t ∧ (∀ i, x i = t * y i) ∧
        (∀ i, 0 < y i) ∧ (∀ q : ℕ, q.Prime → ¬ ∀ i, q ∣ y i) ∧
        (∀ S : V, IsSquare (y 0 + ∑ i ∈ S, y i.succ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x hm hx hs
    by_cases hprim : ∀ q : ℕ, q.Prime → ¬ ∀ i, q ∣ x i
    · exact ⟨1,x,one_pos,by simp,hx,hprim,hs⟩
    push Not at hprim
    obtain ⟨q,hq,hdiv⟩ := hprim
    have h0 := prime_sq_dvd_of_isSquare hq (show IsSquare (x 0) by simpa using hs ∅) (hdiv 0)
    have hd (i : I) : q^2 ∣ x i := by
      cases i using Fin.cases with
      | zero => exact h0
      | succ j =>
        apply (Nat.dvd_add_right h0).mp
        exact prime_sq_dvd_of_isSquare hq (by simpa using hs {j}) (dvd_add (hdiv _) (hdiv _))
    let y (i : I) := x i / q^2
    have e (i) : x i = q^2 * y i := (Nat.mul_div_cancel' (hd i)).symm
    have hy (i) : 0 < y i := Nat.pos_of_mul_pos_left (e i ▸ hx i : 0 < q^2 * y i)
    have hlt : y 0 < m := by
      rw [← hm]
      exact Nat.div_lt_self (hx _) (by nlinarith [hq.two_le])
    have hy' (S : V) : IsSquare (y 0 + ∑ i ∈ S, y i.succ) := by
      have he : x 0 + ∑ i ∈ S, x i.succ = q^2 * (y 0 + ∑ i ∈ S, y i.succ) := by
        rw [mul_add,mul_sum]
        exact congrArg₂ (· + ·) (e 0) (sum_congr rfl (fun i _ => e i.succ))
      have h := isSquare_div_prime_sq hq (hs S) ⟨_,he⟩
      rwa [he,Nat.mul_div_cancel_left _ (pow_pos hq.pos 2)] at h
    obtain ⟨t,z,ht,he,hz⟩ := ih _ hlt y rfl hy hy'
    exact ⟨q^2*t,z,mul_pos (pow_pos hq.pos _) ht,fun i => by rw [e,he,mul_assoc],hz⟩

def Obstruction : Prop :=
  ∃ (p : MvPolynomial (Fin 5) ℚ) (L : ℕ), p ≠ 0 ∧
    ∀ x : Fin 5 → ℕ,
      ((∀ i, 0 < x i) ∧ (∀ q : ℕ, q.Prime → ¬ ∀ i, q ∣ x i) ∧
        ∀ s : Finset (Fin 4), IsSquare (x 0 + ∑ i ∈ s, x i.succ)) →
      L ≤ x 0 + ∑ i : Fin 4, x i.succ →
      ∀ t : ℕ, 0 < t → t^32 ≤ x 0 + ∑ i : Fin 4, x i.succ →
        MvPolynomial.eval (fun i => (t : ℚ) * x i) p = 0

set_option maxHeartbeats 1600000 in
lemma growth (ho : Obstruction) :
    ∃ K : ℕ, 0 < K ∧
    ∀ A : Finset ℕ, (∀ a ∈ A, IsSquare a) → 1 ≤ A.card →
      A.card ^ (2 ^ 4 : ℕ) < K * (2 * (A + A).card) ^ (2 ^ 4 - 1 : ℕ) := by
  obtain ⟨p,L,hp,hobs⟩ := ho
  obtain ⟨D,hd⟩ := lines p
  obtain ⟨N,hNL,hND⟩ : ∃ N : ℕ, L ≤ N ∧ (D+1)^32 ≤ N :=
    ⟨L + (D+1)^32,Nat.le_add_right _ _,Nat.le_add_left _ _⟩
  let M := D + N*N + 2
  refine ⟨M+2*D+1,by omega,?_⟩
  intro A hsq hA
  by_contra! hle
  obtain ⟨b,y,X,hXA,hy,hb,hx,hcard⟩ := extract (M:=M) hd hp hA hle univ
  have hX : M + 2*D + 1 ≤ X.card := by
    rw [card_univ,Fintype.card_fin] at hcard
    have hpos : 0 < (A + A).card := hA.trans (card_le_card_add_self hA)
    exact Nat.le_of_mul_le_mul_right (hle.trans hcard) (by positivity)
  obtain ⟨Bad,hBad,hno⟩ := exclude_coord hd hy 0
  let E := (range N ×ˢ range N).image fun r => b 0 * r.1 / r.2
  have hE : E.card ≤ N*N := card_image_le.trans (by simp)
  have hsize : (insert 0 (Bad ∪ E)).card < X.card := by
    have hc := card_insert_le 0 (Bad ∪ E)
    have hu := card_union_le Bad E
    unfold M at hX
    omega
  obtain ⟨x,hxX,havoid⟩ := exists_mem_notMem_of_card_lt_card hsize
  simp only [mem_insert,mem_union,not_or] at havoid
  let z : I → ℕ := Fin.cons x b
  have hz (i) : 0 < z i := by
    cases i using Fin.cases with
    | zero => simpa [z] using Nat.pos_of_ne_zero havoid.1
    | succ i => simpa [z] using (hb i (mem_univ _)).1
  have hs (R : V) : IsSquare (z 0 + ∑ i ∈ R, z i.succ) := by
    simpa [z] using hsq _ (hx x hxX R (subset_univ R))
  have hn : MvPolynomial.eval (fun i => (z i:ℚ)) p ≠ 0 := by
    have he : (fun i => (z i:ℚ)) = Function.update y 0 x := by
      funext i
      cases i using Fin.cases with
      | zero => simp [z]
      | succ i => simp [z,(hb i (mem_univ _)).2]
    rw [he]
    exact hno _ havoid.2.1
  obtain ⟨u,w,hu,hw,hclean⟩ := primitive _ z rfl hz hs
  have hN : N ≤ w 0 + ∑ i : Fin 4, w i.succ := by
    by_contra! h
    apply havoid.2.2
    have h1 : w (Fin.succ (0 : Fin 4)) ≤ ∑ i : Fin 4, w i.succ :=
      single_le_sum (f:=fun i : Fin 4 => w i.succ) (fun _ _ => Nat.zero_le _) (mem_univ _)
    have hr : (w 0,w (Fin.succ (0:Fin 4))) ∈ range N ×ˢ range N :=
      mem_product.mpr ⟨mem_range.mpr ((Nat.le_add_right _ _).trans_lt h),
        mem_range.mpr ((h1.trans (Nat.le_add_left _ _)).trans_lt h)⟩
    unfold E
    refine mem_image.mpr ⟨_,hr,?_⟩
    have he : b 0 = u * w (Fin.succ (0:Fin 4)) := by simpa [z] using hw (Fin.succ (0:Fin 4))
    have hx0 : x = u * w 0 := by simpa [z] using hw 0
    dsimp only
    rw [he,hx0,mul_right_comm,Nat.mul_div_cancel _ (hclean.1 _)]
  obtain ⟨Bad',hbad',hno'⟩ := exclude hd 0 (fun i => (w i:ℚ)) (u:ℚ) (by
    simpa only [Pi.zero_apply,zero_add,← Nat.cast_mul,← hw] using hn)
  have hsmall : (insert 0 Bad').card < (range (D+2)).card := by
    rw [card_range]
    exact Nat.lt_succ_of_le ((card_insert_le 0 Bad').trans (Nat.succ_le_succ hbad'))
  obtain ⟨t,ht,hn'⟩ := exists_mem_notMem_of_card_lt_card hsmall
  rw [mem_range] at ht
  simp only [mem_insert,not_or] at hn'
  have ht' : t^32 ≤ w 0 + ∑ i : Fin 4, w i.succ :=
    (Nat.pow_le_pow_left (Nat.le_of_lt_succ ht : t ≤ D+1) _).trans (hND.trans hN)
  have hh := hobs w hclean (hNL.trans hN) t (Nat.pos_of_ne_zero hn'.1) ht'
  exact hno' t hn'.2 (by simpa only [Pi.zero_apply,zero_add] using hh)
end GreenExtract
end
theorem OMA.solution : OMA.R_Green60_green_60_R4.H3 := GreenExtract.growth
