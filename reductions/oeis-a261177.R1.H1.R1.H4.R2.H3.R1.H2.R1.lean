import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1

/- Side-13 Delacorte corner-lock reduction (a(13) ≤ 3216080). Credit @Magicalliuning, AI-assisted. Uses certified Stage-1 integer duals to force label 168 into a corner and label 120 into a corner-or-adjacent cell, splitting the surviving core by whether 120 occupies a corner or a strictly corner-adjacent cell. -/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1_H2_R1
open scoped BigOperators
open scoped Classical
open Finset


private def cCoord (n : ℕ) (k : Fin n) : ℤ := 2 * (k.val : ℤ) - ((n : ℤ) - 1)


private def radCoord (n : ℕ) (s : Fin n × Fin n) : ℤ :=
  (cCoord n s.1) ^ 2 + (cCoord n s.2) ^ 2


private def W (N m : ℕ) : ℕ :=
  ∑ d ∈ (Icc 1 (N / 2)).filter (fun d => d ∣ m), d.totient * (N / d)


private theorem pairwise_variance {ι : Type*} [DecidableEq ι] (t : Finset ι) (x y : ι → ℤ) :
    (∑ i ∈ t, ∑ j ∈ t, ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
    2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
      ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)) := by
  have h1d : ∀ f : ι → ℤ,
      (∑ i ∈ t, ∑ j ∈ t, (f i - f j) ^ 2) =
      2 * ((t.card : ℤ) * (∑ i ∈ t, (f i) ^ 2) - (∑ i ∈ t, f i) ^ 2) := by
    intro f
    have hexp : ∀ i j : ι, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * (f i * f j) + (f j) ^ 2 := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hadd : ∀ i, (∑ j ∈ t, ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
      (∑ j ∈ t, (x i - x j) ^ 2) + (∑ j ∈ t, (y i - y j) ^ 2) := fun _ => Finset.sum_add_distrib
  simp_rw [hadd]
  rw [Finset.sum_add_distrib, h1d x, h1d y, Finset.sum_add_distrib]
  ring


private theorem gcd_divisor_variance {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (lbl : ι → ℕ) (x y : ι → ℤ) (N : ℕ) (hbound : ∀ i ∈ s, 1 ≤ lbl i ∧ lbl i ≤ N) :
    (∑ i ∈ s, ∑ j ∈ s, (Nat.gcd (lbl i) (lbl j) : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
    ∑ d ∈ Icc 1 N,
      let t := s.filter (fun i => d ∣ lbl i)
      (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2))) := by
  have hgcd : ∀ i ∈ s, ∀ j ∈ s,
      (Nat.gcd (lbl i) (lbl j) : ℤ) =
      ∑ d ∈ Icc 1 N, if d ∣ lbl i ∧ d ∣ lbl j then (d.totient : ℤ) else 0 := by
    intro i hi j hj
    have hpos : 0 < Nat.gcd (lbl i) (lbl j) := Nat.gcd_pos_of_pos_left _ (hbound i hi).1
    have hle : Nat.gcd (lbl i) (lbl j) ≤ N := (Nat.gcd_le_left _ (hbound i hi).1).trans (hbound i hi).2
    have hfilt : (Icc 1 N).filter (fun d => d ∣ lbl i ∧ d ∣ lbl j) = (Nat.gcd (lbl i) (lbl j)).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨_, _⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩
        have hd_dvd : d ∣ Nat.gcd (lbl i) (lbl j) := Nat.dvd_gcd h1 h2
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hpos
        exact ⟨⟨hd_pos, (Nat.le_of_dvd hpos hd_dvd).trans hle⟩, h1, h2⟩
    rw [← Finset.sum_filter, hfilt, ← Nat.cast_sum, Nat.sum_totient]
  calc
    (∑ i ∈ s, ∑ j ∈ s, (Nat.gcd (lbl i) (lbl j) : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2))
      = ∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ Icc 1 N,
          (if d ∣ lbl i ∧ d ∣ lbl j then (d.totient : ℤ) else 0) * ((x i - x j) ^ 2 + (y i - y j) ^ 2) := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          rw [hgcd i hi j hj, Finset.sum_mul]
    _ = ∑ d ∈ Icc 1 N, ∑ i ∈ s, ∑ j ∈ s,
          (if d ∣ lbl i ∧ d ∣ lbl j then (d.totient : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2) else 0) := by
          have h1 : (∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ Icc 1 N,
              (if d ∣ lbl i ∧ d ∣ lbl j then (d.totient : ℤ) else 0) * ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
            ∑ i ∈ s, ∑ d ∈ Icc 1 N, ∑ j ∈ s,
              (if d ∣ lbl i ∧ d ∣ lbl j then (d.totient : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2) else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
          rw [h1, Finset.sum_comm]
    _ = ∑ d ∈ Icc 1 N,
          let t := s.filter (fun i => d ∣ lbl i)
          (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
            ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2))) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          dsimp only
          rw [← pairwise_variance (s.filter (fun i => d ∣ lbl i)) x y, Finset.mul_sum]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hdi : d ∣ lbl i
          · rw [if_pos hdi, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hdj : d ∣ lbl j
            · simp [hdi, hdj]
            · simp [hdi, hdj]
          · rw [if_neg hdi]
            exact Finset.sum_eq_zero fun j _ => if_neg (fun h => hdi h.1)


private theorem card_multiples_fin (N d : ℕ) (hd : 1 ≤ d) :
    (univ.filter (fun i : Fin N => d ∣ i.val + 1)).card = N / d := by
  have hbij : Finset.card (univ.filter (fun i : Fin N => d ∣ i.val + 1)) =
      Finset.card (Finset.range (N / d)) := by
    refine Finset.card_bij (fun i _ => (i.val + 1) / d - 1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
      obtain ⟨k, hk⟩ := hi
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · omega
        · exact hpos
      have hdiv : (i.val + 1) / d = k := by rw [hk, Nat.mul_div_cancel_left k (by omega)]
      rw [hdiv]
      have hle : k ≤ N / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by have := i.isLt; nlinarith)
      omega
    · intro i hi j hj heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hi1 : 1 ≤ (i.val + 1) / d := by
        obtain ⟨k, hk⟩ := hi
        have hk1 : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | hpos <;> omega
        rw [hk, Nat.mul_div_cancel_left k (by omega)]; exact hk1
      have hj1 : 1 ≤ (j.val + 1) / d := by
        obtain ⟨k, hk⟩ := hj
        have hk1 : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | hpos <;> omega
        rw [hk, Nat.mul_div_cancel_left k (by omega)]; exact hk1
      have hqeq : (i.val + 1) / d = (j.val + 1) / d := by omega
      have hi' := Nat.div_mul_cancel hi
      have hj' := Nat.div_mul_cancel hj
      have hmul : (i.val + 1) / d * d = (j.val + 1) / d * d := congrArg (· * d) hqeq
      rw [hi', hj'] at hmul
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_range] at hk
      have hle : (k + 1) * d ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
      have hpos : 1 ≤ d * (k + 1) := Nat.mul_pos (by omega) (by omega)
      have hlt : d * (k + 1) - 1 < N := by rw [mul_comm] at hle; omega
      refine ⟨⟨d * (k + 1) - 1, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨k + 1, by omega⟩
      · have : d * (k + 1) - 1 + 1 = d * (k + 1) := by omega
        rw [this, Nat.mul_div_cancel_left (k + 1) (by omega)]
        omega
  rw [hbij, Finset.card_range]


private theorem variance_eq_zero_of_card_le_one {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (x y : ι → ℤ) (hc : t.card ≤ 1) :
    (t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
      ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]; simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1; simp


private theorem even_ordered_symm_sum {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → α → ℕ) (hsymm : ∀ a b, g a b = g b a) (hdiag : ∀ a, g a a = 0) :
    2 ∣ ∑ a : α, ∑ b : α, g a b := by
  let S : Finset (α × α) := (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset α)
  have hpart : ∑ a : α, ∑ b : α, g a b = ∑ p ∈ S, g p.1 p.2 :=
    (Finset.sum_product (Finset.univ : Finset α) (Finset.univ : Finset α) (fun p : α × α => g p.1 p.2)).symm
  rw [hpart]
  -- Pair each (a, b) with (b, a) via an involution without fixed points on off-diagonal terms
  have hsum_even : ∀ (U : Finset (α × α)),
      (∀ p ∈ U, (p.2, p.1) ∈ U) → (∀ p ∈ U, p.1 ≠ p.2) → 2 ∣ ∑ p ∈ U, g p.1 p.2 := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      intro hsym hne
      by_cases hemp : U = ∅
      · subst hemp; simp
      · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let q : α × α := (p.2, p.1)
        have hq : q ∈ U := hsym p hp
        have hpq : p ≠ q := fun heq => hne p hp (congrArg Prod.fst heq)
        let U' := (U.erase p).erase q
        have hss : U' ⊂ U := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), ?_⟩
          intro hEq
          have : p ∈ U' := hEq ▸ hp
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 rfl
        have hsym' : ∀ r ∈ U', (r.2, r.1) ∈ U' := by
          intro r hr
          have hr1 := Finset.mem_erase.mp hr
          have hr2 := Finset.mem_erase.mp hr1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hsym r hr2.2⟩⟩
          · intro h1; apply hr2.1; exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
          · intro h2; apply hr1.1; exact Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)
        have hne' : ∀ r ∈ U', r.1 ≠ r.2 := fun r hr => hne r (hss.1 hr)
        have hsub : 2 ∣ ∑ r ∈ U', g r.1 r.2 := ih U' hss hsym' hne'
        have hq_mem : q ∈ U.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
        have hsplit : ∑ r ∈ U, g r.1 r.2 = g p.1 p.2 + (g q.1 q.2 + ∑ r ∈ U', g r.1 r.2) := by
          rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hq_mem]
        rw [hsplit, show g q.1 q.2 = g p.1 p.2 from hsymm p.2 p.1]
        obtain ⟨k, hk⟩ := hsub
        exact ⟨g p.1 p.2 + k, by omega⟩
  have hoff : ∑ p ∈ S, g p.1 p.2 = ∑ p ∈ S.filter (fun p => p.1 ≠ p.2), g p.1 p.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1 = p.2
    · rw [if_neg (not_not.mpr h), h, hdiag]
    · rw [if_pos h]
  rw [hoff]
  refine hsum_even _ ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    exact hp.symm
  · intro p hp
    exact (Finset.mem_filter.mp hp).2


private theorem four_val_eq_radial_sub_centroid (n : ℕ) (q : Fin (n * n) ≃ Fin n × Fin n) :
    4 * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ) =
    (∑ i : Fin (n * n), (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i)) -
    ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) *
      ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) ^ 2 +
       (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) ^ 2) := by
  let x : Fin (n * n) → ℤ := fun i => cCoord n (q i).1
  let y : Fin (n * n) → ℤ := fun i => cCoord n (q i).2
  let D : Fin n × Fin n → Fin n × Fin n → ℕ := fun s t =>
    ((((s.1.val : ℤ) - t.1.val) ^ 2 + ((s.2.val : ℤ) - t.2.val) ^ 2)).toNat
  let raw : ℕ := ∑ s : Fin n × Fin n, ∑ t : Fin n × Fin n,
    Nat.gcd ((q.symm s).val + 1) ((q.symm t).val + 1) * D s t
  have hval : OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) = raw / 2 := rfl
  have hraw_even : 2 ∣ raw := by
    refine even_ordered_symm_sum
      (fun s t => Nat.gcd ((q.symm s).val + 1) ((q.symm t).val + 1) * D s t) ?_ ?_
    · intro s t
      rw [Nat.gcd_comm]
      congr 1
      dsimp only [D]
      congr 1; ring
    · intro s; simp [D]
  have hraw_mul : (∑ i : Fin (n * n), ∑ j : Fin (n * n),
      (Nat.gcd (i.val + 1) (j.val + 1) : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2)) = 4 * (raw : ℤ) := by
    have hre : (raw : ℤ) = ∑ i : Fin (n * n), ∑ j : Fin (n * n),
        (Nat.gcd (i.val + 1) (j.val + 1) : ℤ) * (D (q i) (q j) : ℤ) := by
      simp only [raw, Nat.cast_sum, Nat.cast_mul]
      rw [← Equiv.sum_comp q (fun s => ∑ t, (Nat.gcd ((q.symm s).val + 1) ((q.symm t).val + 1) : ℤ) * (D s t : ℤ))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp q (fun t => (Nat.gcd ((q.symm (q i)).val + 1) ((q.symm t).val + 1) : ℤ) * (D (q i) t : ℤ))]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : (x i - x j) ^ 2 + (y i - y j) ^ 2 = 4 * (D (q i) (q j) : ℤ) := by
      simp only [x, y, cCoord, D]
      rw [Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      ring
    rw [hd]; ring
  have hdiv := gcd_divisor_variance Finset.univ (fun i : Fin (n * n) => i.val + 1) x y (n * n)
    (fun i _ => ⟨by omega, by have := i.isLt; omega⟩)
  have hsub : (∑ d ∈ Icc 1 (n * n),
      let t := univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)
      (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)))) =
      ∑ d ∈ Icc 1 (n * n / 2),
      let t := univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)
      (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2))) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self _ _)) ?_
    intro d hd hnot
    simp only [Finset.mem_Icc] at hd hnot
    have hgt : n * n / 2 < d := by omega
    have hcard : (univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)).card ≤ 1 := by
      rw [card_multiples_fin (n * n) d hd.1]
      have : n * n / d < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega
    dsimp only
    rw [variance_eq_zero_of_card_le_one _ x y hcard]; ring
  have hmain : (∑ d ∈ Icc 1 (n * n / 2),
      let t := univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)
      (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)))) =
      2 * ((∑ i : Fin (n * n), (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i)) -
        ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) *
          ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), x i) ^ 2 +
           (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), y i) ^ 2)) := by
    have hterm : ∀ d ∈ Icc 1 (n * n / 2),
        (let t := univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)
         (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
           ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)))) =
        2 * ((∑ i : Fin (n * n), (if d ∣ i.val + 1 then (d.totient : ℤ) * ((n * n / d : ℕ) : ℤ) else 0) * radCoord n (q i)) -
          (d.totient : ℤ) *
            ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), x i) ^ 2 +
             (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), y i) ^ 2)) := by
      intro d hd
      dsimp only
      have hcard := card_multiples_fin (n * n) d (Finset.mem_Icc.mp hd).1
      have hrad : ∀ i : Fin (n * n), (x i) ^ 2 + (y i) ^ 2 = radCoord n (q i) := fun _ => rfl
      have hsum : (∑ i : Fin (n * n), (if d ∣ i.val + 1 then (d.totient : ℤ) * ((n * n / d : ℕ) : ℤ) else 0) * radCoord n (q i)) =
          (d.totient : ℤ) * ((n * n / d : ℕ) : ℤ) *
            (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), radCoord n (q i)) := by
        simp only [ite_mul, zero_mul, ← Finset.sum_filter, Finset.mul_sum]
      simp_rw [hrad]; rw [hcard, hsum]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    unfold W
    rw [Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have h2raw : 4 * (raw : ℤ) = 2 * ((∑ i : Fin (n * n), (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i)) -
      ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) *
        ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) ^ 2 +
         (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) ^ 2)) := by
    rw [← hraw_mul, hdiv, hsub, hmain]
  obtain ⟨k, hk⟩ := hraw_even
  have hdiv2 : raw / 2 = k := by rw [hk, Nat.mul_div_cancel_left k (by decide)]
  rw [hval, hdiv2]
  have hkZ : (raw : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
  omega


private theorem val_spatial_isometry {n : ℕ} (σ : Equiv.Perm (Fin n × Fin n))
    (hiso : ∀ s t : Fin n × Fin n,
      (((σ s).1.val : ℤ) - (σ t).1.val) ^ 2 + (((σ s).2.val : ℤ) - (σ t).2.val) ^ 2 =
      ((s.1.val : ℤ) - t.1.val) ^ 2 + ((s.2.val : ℤ) - t.2.val) ^ 2)
    (f : Fin n × Fin n → ℕ) :
    OMA.S_oeis_a261177.val n (f ∘ σ) = OMA.S_oeis_a261177.val n f := by
  unfold OMA.S_oeis_a261177.val
  congr 1
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := hiso (σ.symm s) (σ.symm t)
  simp only [Equiv.apply_symm_apply, Function.comp] at h ⊢
  rw [← h]



private def nthD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: t, k + 1, d => nthD t k d

private def sumI : List Int → Int
  | [] => 0
  | x :: xs => x + sumI xs

private def sumElem {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | a :: t => f a + sumElem f t

private def coord (n x : Nat) : Int := 2 * (x : Int) - ((n : Int) - 1)

private def radCell (n s : Nat) : Int :=
  coord n (s / n) ^ 2 + coord n (s % n) ^ 2

private structure Band1 where
  d : Nat
  rate : Int
  bX : Int
  bY : Int
  free : List Nat
  frozen : List Nat
  rX : List (List Int)
  rY : List (List Int)
  pX : List (List Int)
  pY : List (List Int)
  mX : Int
  mY : Int

private def emptyBand1 : Band1 :=
  { d := 0, rate := 0, bX := 0, bY := 0, free := [], frozen := [],
    rX := [], rY := [], pX := [], pY := [], mX := 0, mY := 0 }

private def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => y == x)) && noDupNat xs

private def lookupPin : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, v) :: t, i => if k == i then some v else lookupPin t i

private def isPinnedSeat (pins : List (Nat × Nat)) (s : Nat) : Bool :=
  pins.any (fun p => p.2 == s)

private def checkRowShift (pv : Int) : List Int → List Int → Bool
  | [], _ => true
  | r :: rs, nx :: nxs => decide (pv + r <= nx) && checkRowShift pv rs nxs
  | _ :: _, [] => false

private def checkPrev (row : List Int) : List Int → List Int → Bool
  | [], _ => true
  | pv :: pvs, next =>
    checkRowShift pv row next &&
    match next with
    | [] => false
    | _ :: nxs => checkPrev row pvs nxs

private def checkStep (n : Nat) (prev row next : List Int) : Bool :=
  (row.length == n) &&
  (row.all fun v => 0 <= v) &&
  (next.length == prev.length + n - 1) &&
  checkPrev row prev next

private def checkSteps (n : Nat) : List (List Int) → List (List Int) → Bool
  | [], [_] => true
  | r :: rs, p0 :: p1 :: ps => checkStep n p0 r p1 && checkSteps n rs (p1 :: ps)
  | _, _ => false

private def checkLastGo (rate bias margin : Int) (z : Nat) : List Int → Bool
  | [] => true
  | v :: vs =>
    decide (v - rate * (bias + 2 * (z : Int)) ^ 2 <= margin) &&
    checkLastGo rate bias margin (z + 1) vs

private def checkLast (rate bias margin : Int) (last : List Int) : Bool :=
  checkLastGo rate bias margin 0 last

private def checkAxis (n : Nat) (rate bias margin : Int) (k : Nat) (rows pot : List (List Int)) : Bool :=
  (rows.length == k) &&
  (pot.length == k + 1) &&
  (nthD pot 0 [] == [0]) &&
  checkSteps n rows pot &&
  checkLast rate bias margin (nthD pot k [])

private def checkBand (n : Nat) (phiL : List Int) (pins : List (Nat × Nat)) (sc : Int) (b : Band1) : Bool :=
  let N := n * n
  let k := b.free.length
  let allL := b.free ++ b.frozen
  (1 <= b.d) &&
  (b.d <= N / 2) &&
  (b.rate == sc * nthD phiL b.d 0) &&
  (allL.length == N / b.d) &&
  noDupNat allL &&
  (allL.all fun i => i < N && (i + 1) % b.d == 0) &&
  (b.frozen.all fun i => (lookupPin pins i).isSome) &&
  (b.bX == sumElem (fun i => coord n ((lookupPin pins i).getD 0 / n)) b.frozen - ((n : Int) - 1) * (k : Int)) &&
  (b.bY == sumElem (fun i => coord n ((lookupPin pins i).getD 0 % n)) b.frozen - ((n : Int) - 1) * (k : Int)) &&
  checkAxis n b.rate b.bX b.mX k b.rX b.pX &&
  checkAxis n b.rate b.bY b.mY k b.rY b.pY

private def menuGrant (bands : List Band1) (menu : List (Nat × Nat)) (r c : Nat) : Int :=
  sumElem (fun p =>
    let b := nthD bands p.1 emptyBand1
    nthD (nthD b.rX p.2 []) r 0 + nthD (nthD b.rY p.2 []) c 0) menu

private def checkMenuEntry (bands : List Band1) (i : Nat) (p : Nat × Nat) : Bool :=
  let bid := p.1
  let sl := p.2
  (bid < bands.length) &&
  (let b := nthD bands bid emptyBand1
   sl < b.free.length && nthD b.free sl (i + 1) == i)

private def addVec : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: addVec as bs
  | [], bs => bs
  | as, [] => as

private def sumMenuX (bands : List Band1) : List (Nat × Nat) → List Int
  | [] => []
  | (bid, sl) :: rest => addVec (nthD (nthD bands bid emptyBand1).rX sl []) (sumMenuX bands rest)

private def sumMenuY (bands : List Band1) : List (Nat × Nat) → List Int
  | [] => []
  | (bid, sl) :: rest => addVec (nthD (nthD bands bid emptyBand1).rY sl []) (sumMenuY bands rest)

private def checkColsGo (n : Nat) (swi ui : Int) (fm : Nat) (pins : List (Nat × Nat))
    (gx gy : List Int) (s : Nat) : List Int → Bool
  | [] => true
  | cs :: rest =>
    (if fm.testBit s || isPinnedSeat pins s then true
     else decide (swi * radCell n s <= ui + cs + (nthD gx (s / n) 0 + nthD gy (s % n) 0))) &&
    checkColsGo n swi ui fm pins gx gy (s + 1) rest

private def checkAllRows (n : Nat) (cols : List Int) (pins : List (Nat × Nat))
    (sc : Int) (bands : List Band1) (i : Nat) :
    List Int → List Int → List Nat → List (List (Nat × Nat)) → Bool
  | wi :: ws, ui :: rs, fm :: fms, mi :: ms =>
    noDupNat (mi.map Prod.fst) &&
    (mi.all (checkMenuEntry bands i)) &&
    (let gx := sumMenuX bands mi
     let gy := sumMenuY bands mi
     let swi := sc * wi
     match lookupPin pins i with
     | some sp =>
         decide (sp < n * n) &&
         decide (swi * radCell n sp <= ui + nthD cols sp 0 + (nthD gx (sp / n) 0 + nthD gy (sp % n) 0))
     | none => checkColsGo n swi ui fm pins gx gy 0 cols) &&
    checkAllRows n cols pins sc bands (i + 1) ws rs fms ms
  | [], [], [], [] => true
  | _, _, _, _ => false

private def checkS1Any (n : Nat) (phiL wL : List Int) (pins : List (Nat × Nat)) (sc : Int)
    (rows cols : List Int) (forbMs : List Nat) (bands : List Band1)
    (menus : List (List (Nat × Nat))) : Bool :=
  let N := n * n
  (1 <= n) &&
  (0 < sc) &&
  (phiL.length == N / 2 + 1) &&
  (wL.length == N) &&
  (rows.length == N) &&
  (cols.length == N) &&
  (forbMs.length == N) &&
  (menus.length == N) &&
  noDupNat (pins.map Prod.fst) &&
  noDupNat (pins.map Prod.snd) &&
  noDupNat (bands.map Band1.d) &&
  (bands.all (checkBand n phiL pins sc)) &&
  checkAllRows n cols pins sc bands 0 wL rows forbMs menus

private def parityBonus (n : Nat) (sc : Int) (phiL : List Int) (bands : List Band1) : Int :=
  let N := n * n
  if n % 2 != 0 then 0
  else
    let bandDs := bands.map Band1.d
    sumElem (fun d =>
      if d >= 1 && (N / d) % 2 == 1 && !(bandDs.any (fun bd => bd == d))
      then 2 * sc * nthD phiL d 0
      else 0) (List.range (N / 2 + 1))

private def totalCap (n : Nat) (sc : Int) (phiL rows cols : List Int) (bands : List Band1) : Int :=
  sumI rows + sumI cols + sumElem (fun b => b.mX + b.mY) bands - parityBonus n sc phiL bands


private def checkOneRow (n : Nat) (cols : List Int) (pins : List (Nat × Nat))
    (sc : Int) (bands : List Band1) (i : Nat) (wi ui : Int) (fm : Nat) (mi : List (Nat × Nat)) : Bool :=
  noDupNat (mi.map Prod.fst) &&
  (mi.all (checkMenuEntry bands i)) &&
  (let gx := sumMenuX bands mi
   let gy := sumMenuY bands mi
   let swi := sc * wi
   match lookupPin pins i with
   | some sp =>
       decide (sp < n * n) &&
       decide (swi * radCell n sp <= ui + nthD cols sp 0 + (nthD gx (sp / n) 0 + nthD gy (sp % n) 0))
   | none => checkColsGo n swi ui fm pins gx gy 0 cols)

private def checkRowsTake (n : Nat) (cols : List Int) (pins : List (Nat × Nat))
    (sc : Int) (bands : List Band1) :
    Nat → Nat → List Int → List Int → List Nat → List (List (Nat × Nat)) → Bool
  | 0, _, _, _, _, _ => true
  | k + 1, i, wi :: ws, ui :: rs, fm :: fms, mi :: ms =>
    checkOneRow n cols pins sc bands i wi ui fm mi &&
    checkRowsTake n cols pins sc bands k (i + 1) ws rs fms ms
  | _ + 1, _, _, _, _, _ => false

private theorem checkAllRows_of_take {n : Nat} {cols : List Int} {pins : List (Nat × Nat)}
    {sc : Int} {bands : List Band1} :
    ∀ (k i : Nat) (ws rs : List Int) (fms : List Nat) (ms : List (List (Nat × Nat))),
      checkRowsTake n cols pins sc bands k i ws rs fms ms = true →
      checkAllRows n cols pins sc bands (i + k) (ws.drop k) (rs.drop k) (fms.drop k) (ms.drop k) = true →
      checkAllRows n cols pins sc bands i ws rs fms ms = true
  | 0, _, _, _, _, _, _, h2 => h2
  | k + 1, i, wi :: ws, ui :: rs, fm :: fms, mi :: ms, h1, h2 => by
    simp only [checkRowsTake, checkOneRow, Bool.and_eq_true] at h1
    simp only [checkAllRows, Bool.and_eq_true]
    refine ⟨⟨⟨h1.1.1.1, h1.1.1.2⟩, h1.1.2⟩, ?_⟩
    have h2' : checkAllRows n cols pins sc bands (i + 1 + k) (ws.drop k) (rs.drop k) (fms.drop k) (ms.drop k) = true := by
      simpa [Nat.add_assoc, Nat.add_comm 1 k, List.drop_succ_cons] using h2
    exact checkAllRows_of_take k (i + 1) ws rs fms ms h1.2 h2'
  | _ + 1, _, [], _, _, _, h1, _ => by cases h1
  | _ + 1, _, _ :: _, [], _, _, h1, _ => by cases h1
  | _ + 1, _, _ :: _, _ :: _, [], _, h1, _ => by cases h1
  | _ + 1, _, _ :: _, _ :: _, _ :: _, [], h1, _ => by cases h1

private def checkS1Meta (n : Nat) (phiL wL : List Int) (pins : List (Nat × Nat)) (sc : Int)
    (rows cols : List Int) (forbMs : List Nat) (bands : List Band1)
    (menus : List (List (Nat × Nat))) : Bool :=
  let N := n * n
  (1 <= n) && (0 < sc) &&
  (phiL.length == N / 2 + 1) && (wL.length == N) && (rows.length == N) && (cols.length == N) &&
  (forbMs.length == N) && (menus.length == N) &&
  noDupNat (pins.map Prod.fst) && noDupNat (pins.map Prod.snd) && noDupNat (bands.map Band1.d) &&
  (bands.all (checkBand n phiL pins sc))

private theorem list_all_of_take_drop {α : Type} {p : α → Bool} (k : Nat) (l : List α)
    (h1 : (l.take k).all p = true) (h2 : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, h1, h2]; rfl

private def checkS1Header (n : Nat) (phiL wL : List Int) (pins : List (Nat × Nat)) (sc : Int)
    (rows cols : List Int) (forbMs : List Nat) (bands : List Band1)
    (menus : List (List (Nat × Nat))) : Bool :=
  let N := n * n
  (1 <= n) && (0 < sc) &&
  (phiL.length == N / 2 + 1) && (wL.length == N) && (rows.length == N) && (cols.length == N) &&
  (forbMs.length == N) && (menus.length == N) &&
  noDupNat (pins.map Prod.fst) && noDupNat (pins.map Prod.snd) && noDupNat (bands.map Band1.d)

private theorem checkS1Meta_of_parts {n : Nat} {phiL wL : List Int} {pins : List (Nat × Nat)}
    {sc : Int} {rows cols : List Int} {forbMs : List Nat} {bands : List Band1}
    {menus : List (List (Nat × Nat))}
    (hh : checkS1Header n phiL wL pins sc rows cols forbMs bands menus = true)
    (hb : bands.all (checkBand n phiL pins sc) = true) :
    checkS1Meta n phiL wL pins sc rows cols forbMs bands menus = true := by
  unfold checkS1Meta; unfold checkS1Header at hh
  simp only [Bool.and_eq_true] at hh ⊢; exact ⟨hh, hb⟩

private theorem checkS1Any_of_meta_rows {n : Nat} {phiL wL : List Int} {pins : List (Nat × Nat)}
    {sc : Int} {rows cols : List Int} {forbMs : List Nat} {bands : List Band1}
    {menus : List (List (Nat × Nat))}
    (hm : checkS1Meta n phiL wL pins sc rows cols forbMs bands menus = true)
    (hr : checkAllRows n cols pins sc bands 0 wL rows forbMs menus = true) :
    checkS1Any n phiL wL pins sc rows cols forbMs bands menus = true := by
  unfold checkS1Any
  unfold checkS1Meta at hm
  simp only [Bool.and_eq_true] at hm ⊢
  exact ⟨hm, hr⟩

private theorem nthD_eq_getD {α : Type} : ∀ (l : List α) (k : Nat) (d : α),
    nthD l k d = l.getD k d
  | [], _, _ => by simp [nthD]
  | _ :: _, 0, _ => by simp [nthD]
  | _ :: t, k + 1, d => by simp [nthD, nthD_eq_getD t k d]

private theorem all_mem {α : Type} {p : α → Bool} : ∀ {l : List α},
    l.all p = true → ∀ x ∈ l, p x = true
  | [], _, _, h => nomatch h
  | a :: t, h, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | ht
    · exact h.1
    · exact all_mem h.2 x ht

private theorem all_range {p : Nat → Bool} {m : Nat}
    (h : (List.range m).all p = true) {k : Nat} (hk : k < m) : p k = true :=
  all_mem h k (List.mem_range.mpr hk)

private theorem noDupNat_nodup : ∀ {l : List Nat}, noDupNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [noDupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, noDupNat_nodup h.2⟩
    intro hmem
    have : xs.any (fun y => y == x) = true := List.any_eq_true.mpr ⟨x, hmem, beq_self_eq_true x⟩
    rw [this] at h
    exact Bool.noConfusion h.1

private theorem lookupPin_some_mem : ∀ {pins : List (Nat × Nat)} {i s : Nat},
    lookupPin pins i = some s → (i, s) ∈ pins
  | [], _, _, h => by simp [lookupPin] at h
  | (k, v) :: t, i, s, h => by
    simp only [lookupPin] at h
    by_cases hki : k == i
    · rw [if_pos hki] at h
      have h1 : k = i := eq_of_beq hki
      have h2 : v = s := Option.some.inj h
      subst h1; subst h2; exact List.mem_cons_self ..
    · rw [if_neg hki] at h
      exact List.mem_cons_of_mem _ (lookupPin_some_mem h)

private theorem lookupPin_none_not_mem : ∀ {pins : List (Nat × Nat)} {i s : Nat},
    lookupPin pins i = none → (i, s) ∉ pins
  | [], _, _, _ => by simp
  | (k, v) :: t, i, s, h => by
    simp only [lookupPin] at h
    by_cases hki : k == i
    · rw [if_pos hki] at h; cases h
    · rw [if_neg hki] at h
      intro hm
      rcases List.mem_cons.mp hm with heq | ht
      · exact hki (beq_iff_eq.mpr (congrArg Prod.fst heq).symm)
      · exact lookupPin_none_not_mem h ht

private theorem isPinnedSeat_false_not_mem {pins : List (Nat × Nat)} {s : Nat}
    (h : isPinnedSeat pins s = false) : ∀ p ∈ pins, p.2 ≠ s := by
  intro p hp heq
  have : isPinnedSeat pins s = true := List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr heq⟩
  rw [this] at h; exact Bool.noConfusion h

private theorem sumElem_append {α : Type} (f : α → Int) : ∀ (l1 l2 : List α),
    sumElem f (l1 ++ l2) = sumElem f l1 + sumElem f l2
  | [], _ => by simp [sumElem]
  | a :: t, l2 => by simp [sumElem, sumElem_append f t l2]; ring

private theorem sumElem_eq_list_sum {α : Type} (f : α → Int) : ∀ (l : List α),
    sumElem f l = (l.map f).sum
  | [] => rfl
  | a :: t => by simp [sumElem, sumElem_eq_list_sum f t]

private theorem sumI_eq_list_sum : ∀ (l : List Int), sumI l = l.sum
  | [] => rfl
  | a :: t => by simp [sumI, sumI_eq_list_sum t]

private theorem sumElem_range_eq_fin {m : Nat} (f : Nat → Int) :
    sumElem f (List.range m) = ∑ i : Fin m, f i.val := by
  have go : ∀ k, sumElem f (List.range k) = ∑ i ∈ Finset.range k, f i := by
    intro k; induction k with
    | zero => simp [sumElem]
    | succ r ih => rw [List.range_succ, sumElem_append, sumElem, sumElem, Int.add_zero, ih, Finset.sum_range_succ]
  rw [go m, Fin.sum_univ_eq_sum_range]

private theorem sumI_eq_fin_sum {m : Nat} (l : List Int) (hl : l.length = m) :
    sumI l = ∑ i : Fin m, nthD l i.val 0 := by
  rw [← sumElem_range_eq_fin (fun k => nthD l k 0)]
  subst hl
  have go : ∀ (xs : List Int), sumI xs = sumElem (fun k => nthD xs k 0) (List.range xs.length) := by
    intro xs; induction xs with
    | nil => rfl
    | cons a t ih =>
      simp only [sumI, List.length_cons, List.range_succ_eq_map, sumElem]
      have hmap : ∀ (ys : List Nat), sumElem (fun k => nthD (a :: t) k 0) (ys.map (· + 1)) =
          sumElem (fun k => nthD t k 0) ys := by
        intro ys; induction ys with
        | nil => rfl
        | cons y yt ihy => simp [sumElem, nthD, ihy]
      rw [hmap, ih]; rfl
  exact go l

private def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

private def sumZip (rows : List (List Int)) (xs : List Nat) : Int :=
  match rows, xs with
  | r :: rs, x :: xt => nthD r x 0 + sumZip rs xt
  | _, _ => 0

private theorem checkRowShift_sound {pv : Int} :
    ∀ {row next : List Int}, checkRowShift pv row next = true →
      ∀ s, s < row.length → pv + nthD row s 0 ≤ nthD next s 0
  | [], _, _, _, hs => nomatch hs
  | _ :: _, [], hc, _, _ => by simp [checkRowShift] at hc
  | r :: rs, nx :: nxs, hc, s, hs => by
    simp only [checkRowShift, Bool.and_eq_true] at hc
    cases s with
    | zero => simpa [nthD] using decide_eq_true_eq.mp hc.1
    | succ s' =>
      simp only [nthD]
      exact checkRowShift_sound hc.2 s' (Nat.lt_of_succ_lt_succ hs)

private theorem checkPrev_sound {row : List Int} :
    ∀ {prev next : List Int}, checkPrev row prev next = true →
      ∀ z, z < prev.length → ∀ s, s < row.length →
        nthD prev z 0 + nthD row s 0 ≤ nthD next (z + s) 0
  | [], _, _, _, hz, _, _ => nomatch hz
  | pv :: pvs, next, hc, z, hz, s, hs => by
    simp only [checkPrev, Bool.and_eq_true] at hc
    cases z with
    | zero =>
      simp only [nthD, zero_add]
      exact checkRowShift_sound hc.1 s hs
    | succ z' =>
      cases next with
      | nil => simp at hc
      | cons _ nxs =>
        have hidx : (z' + 1) + s = (z' + s) + 1 := by omega
        rw [hidx]; simp only [nthD]
        exact checkPrev_sound hc.2 z' (Nat.lt_of_succ_lt_succ hz) s hs

private theorem checkLastGo_sound {rate bias margin : Int} :
    ∀ {z0 : Nat} {last : List Int}, checkLastGo rate bias margin z0 last = true →
      ∀ k, k < last.length →
        nthD last k 0 - rate * (bias + 2 * ((z0 + k : Nat) : Int)) ^ 2 ≤ margin
  | _, [], _, _, hk => nomatch hk
  | z0, v :: vs, hc, k, hk => by
    simp only [checkLastGo, Bool.and_eq_true] at hc
    cases k with
    | zero =>
      simpa [nthD] using decide_eq_true_eq.mp hc.1
    | succ k' =>
      have hidx : z0 + (k' + 1) = (z0 + 1) + k' := by omega
      rw [hidx]; simp only [nthD]
      exact checkLastGo_sound hc.2 k' (Nat.lt_of_succ_lt_succ hk)

private theorem nthD_addVec : ∀ (xs ys : List Int) (k : Nat),
    nthD (addVec xs ys) k 0 = nthD xs k 0 + nthD ys k 0
  | [], ys, k => by simp [addVec, nthD]
  | a :: as, [], k => by simp [addVec, nthD]
  | a :: as, b :: bs, 0 => by simp [addVec, nthD]
  | a :: as, b :: bs, k + 1 => by simp [addVec, nthD, nthD_addVec as bs k]

private theorem sumMenu_eq_menuGrant (bands : List Band1) (r c : Nat) :
    ∀ (mi : List (Nat × Nat)),
      nthD (sumMenuX bands mi) r 0 + nthD (sumMenuY bands mi) c 0 = menuGrant bands mi r c
  | [] => by simp [sumMenuX, sumMenuY, menuGrant, sumElem, nthD]
  | (bid, sl) :: rest => by
    simp only [sumMenuX, sumMenuY, menuGrant, sumElem, nthD_addVec]
    have ih := sumMenu_eq_menuGrant bands r c rest
    unfold menuGrant at ih
    linarith

private theorem checkColsGo_sound {n : Nat} {swi ui : Int} {fm : Nat} {pins : List (Nat × Nat)}
    {gx gy : List Int} :
    ∀ {s0 : Nat} {cs : List Int}, checkColsGo n swi ui fm pins gx gy s0 cs = true →
      ∀ k, k < cs.length →
        fm.testBit (s0 + k) = false →
        isPinnedSeat pins (s0 + k) = false →
        swi * radCell n (s0 + k) ≤ ui + nthD cs k 0 + (nthD gx ((s0 + k) / n) 0 + nthD gy ((s0 + k) % n) 0)
  | _, [], _, _, hk, _, _ => nomatch hk
  | s0, c0 :: rest, hc, k, hk, hfb, hnp => by
    simp only [checkColsGo, Bool.and_eq_true] at hc
    cases k with
    | zero =>
      simp only [add_zero] at hfb hnp ⊢
      have h1 := hc.1
      rw [hfb, hnp] at h1
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h1
      simpa [nthD] using decide_eq_true_eq.mp h1
    | succ k' =>
      have hidx : s0 + (k' + 1) = (s0 + 1) + k' := by omega
      rw [hidx] at hfb hnp ⊢
      simp only [nthD]
      exact checkColsGo_sound hc.2 k' (Nat.lt_of_succ_lt_succ hk) hfb hnp

private theorem checkAllRows_sound {n : Nat} {cols : List Int} {pins : List (Nat × Nat)}
    {sc : Int} {bands : List Band1} :
    ∀ {i0 : Nat} {ws rs : List Int} {fms : List Nat} {ms : List (List (Nat × Nat))},
      checkAllRows n cols pins sc bands i0 ws rs fms ms = true →
      ∀ k, k < ws.length →
        let i := i0 + k
        let mi := nthD ms k []
        let wi := nthD ws k 0
        let ui := nthD rs k 0
        let fm := nthD fms k 0
        noDupNat (mi.map Prod.fst) = true ∧
        mi.all (checkMenuEntry bands i) = true ∧
        (match lookupPin pins i with
         | some sp =>
             sp < n * n ∧
             sc * wi * radCell n sp ≤ ui + nthD cols sp 0 + menuGrant bands mi (sp / n) (sp % n)
         | none =>
             ∀ s, s < cols.length →
               fm.testBit s = false → isPinnedSeat pins s = false →
               sc * wi * radCell n s ≤ ui + nthD cols s 0 + menuGrant bands mi (s / n) (s % n))
  | _, [], [], [], [], _, _, hk => nomatch hk
  | _, [], _ :: _, _, _, hc, _, _ => by simp [checkAllRows] at hc
  | _, [], _, _ :: _, _, hc, _, _ => by simp [checkAllRows] at hc
  | _, [], _, _, _ :: _, hc, _, _ => by simp [checkAllRows] at hc
  | _, _ :: _, [], _, _, hc, _, _ => by simp [checkAllRows] at hc
  | _, _ :: _, _ :: _, [], _, hc, _, _ => by simp [checkAllRows] at hc
  | _, _ :: _, _ :: _, _ :: _, [], hc, _, _ => by simp [checkAllRows] at hc
  | i0, wi :: ws, ui :: rs, fm :: fms, mi :: ms, hc, k, hk => by
    simp only [checkAllRows, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨hndm, hme⟩, hdom⟩, hrest⟩
    cases k with
    | zero =>
      simp only [add_zero, nthD]
      refine ⟨hndm, hme, ?_⟩
      cases hlp : lookupPin pins i0 with
      | some sp =>
        rw [hlp] at hdom
        simp only [Bool.and_eq_true] at hdom
        have hlt := decide_eq_true_eq.mp hdom.1
        have hle := decide_eq_true_eq.mp hdom.2
        rw [sumMenu_eq_menuGrant] at hle
        exact ⟨hlt, hle⟩
      | none =>
        rw [hlp] at hdom
        intro s hs hfb hnp
        have hle := checkColsGo_sound hdom s hs (by simpa using hfb) (by simpa using hnp)
        simp only [zero_add] at hle
        rwa [sumMenu_eq_menuGrant] at hle
    | succ k' =>
      have hidx : i0 + (k' + 1) = (i0 + 1) + k' := by omega
      simp only [hidx, nthD]
      exact checkAllRows_sound hrest k' (Nat.lt_of_succ_lt_succ hk)

private theorem checkSteps_go (n : Nat) (hn : 1 ≤ n) :
    ∀ (rows : List (List Int)) (p0 : List Int) (ps : List (List Int)) (xs : List Nat) (z0 : Nat),
      checkSteps n rows (p0 :: ps) = true →
      rows.length = xs.length →
      (∀ x ∈ xs, x < n) →
      z0 < p0.length →
      z0 + sumNat xs < (nthD (p0 :: ps) rows.length []).length ∧
      nthD p0 z0 0 + sumZip rows xs ≤ nthD (nthD (p0 :: ps) rows.length []) (z0 + sumNat xs) 0
  | [], p0, [], [], z0, _, _, _, hz0 => by
    simp [sumNat, sumZip, nthD, hz0]
  | [], _, _ :: _, _, _, hc, _, _, _ => by simp [checkSteps] at hc
  | _ :: _, _, [], _, _, hc, _, _, _ => by simp [checkSteps] at hc
  | _ :: _, _, _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | [], _, [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | r :: rs, p0, p1 :: ps', x :: xt, z0, hc, hlen, hxlt, hz0 => by
    simp only [checkSteps, Bool.and_eq_true] at hc
    rcases hc with ⟨hstep, hrest⟩
    simp only [checkStep, Bool.and_eq_true, beq_iff_eq] at hstep
    rcases hstep with ⟨⟨⟨hrlen_n, _⟩, hp1len⟩, htr⟩
    have hx : x < n := hxlt x (List.mem_cons_self ..)
    have hz1 : z0 + x < p1.length := by omega
    have hle1 : nthD p0 z0 0 + nthD r x 0 ≤ nthD p1 (z0 + x) 0 :=
      checkPrev_sound htr z0 hz0 x (hrlen_n.symm ▸ hx)
    have hlen' : rs.length = xt.length := by simpa using hlen
    have hxlt' : ∀ y ∈ xt, y < n := fun y hy => hxlt y (List.mem_cons_of_mem _ hy)
    obtain ⟨hlt2, hle2⟩ := checkSteps_go n hn rs p1 ps' xt (z0 + x) hrest hlen' hxlt' hz1
    simp only [List.length_cons, nthD, sumNat, sumZip]
    have hassoc : z0 + (x + sumNat xt) = (z0 + x) + sumNat xt := by omega
    rw [hassoc]
    exact ⟨hlt2, by linarith⟩

private theorem checkAxis_sound {n : Nat} (hn : 1 ≤ n) {rate bias margin : Int}
    {rows pot : List (List Int)} {xs : List Nat}
    (hax : checkAxis n rate bias margin xs.length rows pot = true)
    (hxlt : ∀ x ∈ xs, x < n) :
    sumZip rows xs - rate * (bias + 2 * (sumNat xs : Int)) ^ 2 ≤ margin := by
  simp only [checkAxis, Bool.and_eq_true, beq_iff_eq] at hax
  rcases hax with ⟨⟨⟨⟨hrlen, hplen⟩, hp0⟩, hsteps⟩, hlast⟩
  cases pot with
  | nil => simp at hplen
  | cons p0 ps =>
    simp only [nthD] at hp0
    subst hp0
    obtain ⟨hlt, hle⟩ := checkSteps_go n hn rows [0] ps xs 0 hsteps hrlen hxlt (by simp)
    rw [hrlen] at hlt hle
    have hlast_le : nthD (nthD ([0] :: ps) xs.length []) (sumNat xs) 0 -
        rate * (bias + 2 * (sumNat xs : Int)) ^ 2 ≤ margin := by
      simpa using checkLastGo_sound hlast (sumNat xs) (by simpa using hlt)
    simp only [nthD, zero_add] at hle
    linarith

private theorem checkSteps_rows_nonneg {n : Nat} :
    ∀ {rows pot : List (List Int)}, checkSteps n rows pot = true →
      ∀ r ∈ rows, ∀ v ∈ r, 0 ≤ v
  | [], [_], _, _, hr => nomatch hr
  | [], [], hc, _, _ => by simp [checkSteps] at hc
  | [], _ :: _ :: _, hc, _, _ => by simp [checkSteps] at hc
  | _ :: _, [], hc, _, _ => by simp [checkSteps] at hc
  | _ :: _, [_], hc, _, _ => by simp [checkSteps] at hc
  | r :: rs, p0 :: p1 :: ps, hc, r0, hr0 => by
    simp only [checkSteps, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hr0 with rfl | hmem
    · simp only [checkStep, Bool.and_eq_true] at hc
      intro v hv
      exact decide_eq_true_eq.mp (all_mem hc.1.1.1.2 v hv)
    · exact checkSteps_rows_nonneg hc.2 r0 hmem

private theorem nthD_nonneg_of_mem {r : List Int} (h : ∀ v ∈ r, 0 ≤ v) (k : Nat) :
    0 ≤ nthD r k 0 := by
  rw [nthD_eq_getD]
  by_cases hk : k < r.length
  · rw [List.getD_eq_getElem _ _ hk]; exact h _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]

private theorem odd_sum_sq_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, Odd (f i)) (hs : Odd s.card) :
    1 ≤ (∑ i ∈ s, f i) ^ 2 := by
  have hodd : Odd (∑ i ∈ s, f i) := by
    have hparity : ∀ t : Finset ι, (∀ i ∈ t, Odd (f i)) → Even (∑ i ∈ t, f i - (t.card : ℤ)) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => intro _; simp
      | cons a t ha ih =>
        intro hft
        rw [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
        obtain ⟨k, hk⟩ := hft a (Finset.mem_cons_self a t)
        obtain ⟨m, hm⟩ := ih (fun i hi => hft i (Finset.mem_cons_of_mem hi))
        exact ⟨k + m, by linarith⟩
    obtain ⟨m, hm⟩ := hparity s hf
    obtain ⟨k, hk⟩ := hs
    have hcard : (s.card : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    exact ⟨m + k, by linarith⟩
  have hne : ∑ i ∈ s, f i ≠ 0 := by
    obtain ⟨k, hk⟩ := hodd; omega
  have h1 : 1 ≤ |∑ i ∈ s, f i| := Int.one_le_abs hne
  nlinarith [sq_abs (∑ i ∈ s, f i)]

set_option maxHeartbeats 600000 in

private theorem checkS1Any_sound {n target : Nat} {phiL wL rows cols : List Int}
    {pins : List (Nat × Nat)} {sc : Int} {forbMs : List Nat}
    {bands : List Band1} {menus : List (List (Nat × Nat))}
    (hcheck : checkS1Any n phiL wL pins sc rows cols forbMs bands menus = true)
    (hcap : totalCap n sc phiL rows cols bands < sc * (4 * ((target : Int) + 1)))
    (hphi : ∀ d, d ∈ Icc 1 (n * n / 2) → nthD phiL d 0 = (d.totient : Int))
    (hw : ∀ i : Fin (n * n), nthD wL i.val 0 = (W (n * n) (i.val + 1) : Int))
    (q : Fin (n * n) ≃ Fin n × Fin n)
    (hpins : ∀ p ∈ pins, ∃ h : p.1 < n * n, n * (q ⟨p.1, h⟩).1.val + (q ⟨p.1, h⟩).2.val = p.2)
    (hforb : ∀ i : Fin (n * n), (nthD forbMs i.val 0).testBit (n * (q i).1.val + (q i).2.val) = false) :
    OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) ≤ target := by
  simp only [checkS1Any, Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hsc_b⟩, _⟩, hwL⟩, hrowL⟩, hcolL⟩, _⟩, _⟩, _⟩, _⟩, hnodupD⟩, hbands⟩, hcells⟩
  have hsc : (0 : Int) < sc := decide_eq_true_eq.mp hsc_b
  have hn : 1 ≤ n := decide_eq_true_eq.mp hn1
  have hnodup_d : (bands.map Band1.d).Nodup := noDupNat_nodup hnodupD
  -- Helper: flat seat index of q i
  let seat (i : Fin (n * n)) : Nat := n * (q i).1.val + (q i).2.val
  have hseat_lt : ∀ i, seat i < n * n := fun i => by
    have h1 := (q i).1.isLt; have h2 := (q i).2.isLt; dsimp only [seat]; nlinarith
  have hseat_div : ∀ i, seat i / n = (q i).1.val := fun i => by
    have h2 := (q i).2.isLt; dsimp only [seat]
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]
  have hseat_mod : ∀ i, seat i % n = (q i).2.val := fun i => by
    have h2 := (q i).2.isLt; dsimp only [seat]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  have hrad_eq : ∀ s : Fin n × Fin n, radCell n (n * s.1.val + s.2.val) = radCoord n s := fun s => by
    have h2 := s.2.isLt
    have hd : (n * s.1.val + s.2.val) / n = s.1.val := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]
    have hm : (n * s.1.val + s.2.val) % n = s.2.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    unfold radCell radCoord coord cCoord
    rw [hd, hm]
  -- Define band lookup by d: for each d, find unique band with b.d = d if any
  let findB (d : Nat) : Option Band1 := bands.find? (fun b => b.d == d)
  have hfindB_eq : ∀ (bid : Nat) (hbid : bid < bands.length),
      findB (nthD bands bid emptyBand1).d = some (nthD bands bid emptyBand1) := by
    intro bid hbid
    have hmem : nthD bands bid emptyBand1 ∈ bands := by
      rw [nthD_eq_getD, List.getD_eq_getElem _ _ hbid]; exact List.getElem_mem hbid
    have h1 : ∀ {l : List Band1} {b : Band1}, (l.map Band1.d).Nodup → b ∈ l →
        l.find? (fun x => x.d == b.d) = some b := by
      intro l; induction l with
      | nil => intro _ _ h; exact nomatch h
      | cons a t ih =>
        intro b hnd hm
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hm with rfl | hmt
        · simp
        · have hne : a.d ≠ b.d := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmt)
          simp [beq_false_of_ne hne, ih hnd.2 hmt]
    exact h1 hnodup_d hmem
  -- Define per-band slot charge c(d, i, s) from band b's rX/rY at the unique slot where b.free[sl] = i
  let bandSlotFee (b : Band1) (i : Nat) (s : Fin n × Fin n) : Int :=
    match b.free.idxOf? i with
    | some sl => nthD (nthD b.rX sl []) s.1.val 0 + nthD (nthD b.rY sl []) s.2.val 0
    | none => 0
  let c (d : Nat) (i : Fin (n * n)) (s : Fin n × Fin n) : Int :=
    match findB d with
    | some b => bandSlotFee b i.val s
    | none => 0
  let M (d : Nat) : Int :=
    match findB d with
    | some b => b.mX + b.mY
    | none => if n % 2 = 0 ∧ (n * n / d) % 2 = 1 then -(2 * sc * (d.totient : Int)) else 0
  let u (i : Fin (n * n)) : Int := nthD rows i.val 0
  let v (s : Fin n × Fin n) : Int := nthD cols (n * s.1.val + s.2.val) 0
  -- Note: val_le_of_dual_certificate only needs cellwise dominance AT (i, q i)!!
  -- Wait: hdom in DelacorteUnified asks ∀ i s, so we apply the proof of val_le_of_dual_certificate OR adjust u/v/c?
  -- WAIT: In val_le_of_dual_certificate, hdom is ∀ i s, but we ONLY have checkRowCell on allowed s (not forbidden / pinned)!
  -- Instead, we instantiate `val_le_of_dual_certificate` with `u_eff i := u i` and `v_eff s := v s`? NO: `hdom` in `val_le_of_dual_certificate` is only used at `(i, q i)`!
  -- Let's check: we can prove the 15-line sum bound DIRECTLY from `four_val_eq_radial_sub_centroid`!
  have hval := four_val_eq_radial_sub_centroid n q
  have hcell_qi : ∀ i : Fin (n * n),
      sc * (W (n * n) (i.val + 1) : Int) * radCoord n (q i) ≤
      u i + v (q i) + ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ i.val + 1), c d i (q i) := by
    intro i
    have hrc := checkAllRows_sound hcells i.val (hwL.symm ▸ i.isLt)
    simp only [zero_add] at hrc
    rcases hrc with ⟨hndm, hmentries, hdom_i⟩
    -- Show menuGrant <= ∑ d, c d i (q i)
    have hmenu_le : menuGrant bands (nthD menus i.val []) (q i).1.val (q i).2.val ≤
        ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ i.val + 1), c d i (q i) := by
      let mi := nthD menus i.val []
      -- Every entry (bid, sl) in mi maps injectively to d = bands[bid].d in the filtered Icc!
      have hterm_eq : ∀ p ∈ mi,
          let b := nthD bands p.1 emptyBand1
          nthD (nthD b.rX p.2 []) (q i).1.val 0 + nthD (nthD b.rY p.2 []) (q i).2.val 0 =
          c b.d i (q i) := by
        intro p hp
        have hme := all_mem hmentries p hp
        simp only [checkMenuEntry, Bool.and_eq_true, beq_iff_eq] at hme
        rcases hme with ⟨hbid, hsl, hfree_eq⟩
        have hbid' : p.1 < bands.length := decide_eq_true_eq.mp hbid
        have hsl' : p.2 < (nthD bands p.1 emptyBand1).free.length := decide_eq_true_eq.mp hsl
        have hfb := hfindB_eq p.1 hbid'
        dsimp only [c]; rw [hfb]
        have hbmem : nthD bands p.1 emptyBand1 ∈ bands := by
          rw [nthD_eq_getD, List.getD_eq_getElem _ _ hbid']; exact List.getElem_mem hbid'
        have hbc := all_mem hbands _ hbmem
        simp only [checkBand, Bool.and_eq_true] at hbc
        have hnd_all : ((nthD bands p.1 emptyBand1).free ++ (nthD bands p.1 emptyBand1).frozen).Nodup :=
          noDupNat_nodup hbc.1.1.1.1.1.1.2
        have hnd_free : (nthD bands p.1 emptyBand1).free.Nodup := (List.nodup_append.mp hnd_all).1
        have hidx : (nthD bands p.1 emptyBand1).free.idxOf? i.val = some p.2 := by
          have hget : (nthD bands p.1 emptyBand1).free[p.2]'hsl' = i.val := by
            rw [← List.getD_eq_getElem _ (i.val + 1) hsl', ← nthD_eq_getD]; exact hfree_eq
          rw [← hget]
          have h1 : ∀ {l : List Nat} (hnd : l.Nodup) {k : Nat} (hk : k < l.length),
              l.idxOf? l[k] = some k := by
            intro l; induction l with
            | nil => intro _ _ hk; exact nomatch hk
            | cons a t ih =>
              intro hnd k hk
              rcases List.nodup_cons.mp hnd with ⟨hnot, hndt⟩
              cases k with
              | zero => simp [List.idxOf?, List.findIdx?_cons]
              | succ j =>
                have hj : j < t.length := Nat.lt_of_succ_lt_succ hk
                simp only [List.getElem_cons_succ, List.idxOf?, List.findIdx?_cons]
                have hne : (a == t[j]'hj) = false := beq_false_of_ne fun h => hnot (h ▸ List.getElem_mem hj)
                rw [hne]
                have := ih hndt hj
                simp only [List.idxOf?] at this
                simp [this]
          exact h1 hnd_free hsl'
        dsimp only [bandSlotFee]; rw [hidx]
      have hc_nonneg : ∀ d, 0 ≤ c d i (q i) := by
        intro d
        dsimp only [c]
        cases hfb : findB d with
        | none => exact le_refl 0
        | some b =>
          have hbmem : b ∈ bands := List.mem_of_find?_eq_some hfb
          have hbc := all_mem hbands b hbmem
          simp only [checkBand, Bool.and_eq_true] at hbc
          simp only [checkAxis, Bool.and_eq_true] at hbc
          have hnnX := checkSteps_rows_nonneg hbc.1.2.1.2
          have hnnY := checkSteps_rows_nonneg hbc.2.1.2
          dsimp only [bandSlotFee]
          cases hidx : b.free.idxOf? i.val with
          | none => exact le_refl 0
          | some sl =>
            have hnn_row : ∀ (rs : List (List Int)), (∀ r ∈ rs, ∀ v ∈ r, 0 ≤ v) → ∀ sl k, 0 ≤ nthD (nthD rs sl []) k 0 := by
              intro rs hrs sl0 k0
              by_cases hs : sl0 < rs.length
              · rw [nthD_eq_getD rs sl0 [], List.getD_eq_getElem rs [] hs]
                exact nthD_nonneg_of_mem (hrs _ (List.getElem_mem hs)) k0
              · rw [nthD_eq_getD rs sl0 [], List.getD_eq_default rs [] (Nat.le_of_not_lt hs)]
                simp [nthD]
            exact add_nonneg (hnn_row b.rX hnnX sl _) (hnn_row b.rY hnnY sl _)
      -- Map mi -> Finset of band d's
      have hmi_ds_nd : (mi.map (fun p => (nthD bands p.1 emptyBand1).d)).Nodup := by
        have hnd_bid : (mi.map Prod.fst).Nodup := noDupNat_nodup hndm
        have hgo : ∀ (l : List (Nat × Nat)), (l.map Prod.fst).Nodup →
            (∀ p ∈ l, p.1 < bands.length) →
            (l.map (fun p => (nthD bands p.1 emptyBand1).d)).Nodup := by
          intro l; induction l with
          | nil => intro _ _; exact List.nodup_nil
          | cons a t ih =>
            intro hnd hall
            simp only [List.map_cons, List.nodup_cons] at hnd ⊢
            refine ⟨?_, ih hnd.2 (fun p hp => hall p (List.mem_cons_of_mem _ hp))⟩
            intro hmem
            obtain ⟨b, hbt, hbd⟩ := List.mem_map.mp hmem
            have ha_lt := hall a (List.mem_cons_self ..)
            have hb_lt := hall b (List.mem_cons_of_mem _ hbt)
            have heq_bid : a.1 = b.1 := by
              have hfa := hfindB_eq a.1 ha_lt
              have hfb := hfindB_eq b.1 hb_lt
              rw [hbd] at hfb
              have hba : nthD bands a.1 emptyBand1 = nthD bands b.1 emptyBand1 := Option.some.inj (hfa.symm.trans hfb)
              -- Since (bands.map Band1.d).Nodup, bands.Nodup, so indices equal
              have hget_eq : (bands.map Band1.d)[a.1]'(by simpa using ha_lt) =
                  (bands.map Band1.d)[b.1]'(by simpa using hb_lt) := by
                simp only [List.getElem_map]
                rw [← List.getD_eq_getElem bands emptyBand1 ha_lt, ← nthD_eq_getD,
                    ← List.getD_eq_getElem bands emptyBand1 hb_lt, ← nthD_eq_getD]
                exact hbd.symm
              exact (List.Nodup.getElem_inj_iff hnodup_d).mp hget_eq
            exact hnd.1 (heq_bid ▸ List.mem_map_of_mem hbt)
        exact hgo mi hnd_bid fun p hp => decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hmentries p hp)).1
      -- Now sum over mi = sum over image Finset <= sum over filtered Icc
      have hsub_ds : (mi.map (fun p => (nthD bands p.1 emptyBand1).d)).toFinset ⊆
          (Icc 1 (n * n / 2)).filter (fun d => d ∣ i.val + 1) := by
        intro d hd
        rw [List.mem_toFinset] at hd
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
        have hme := all_mem hmentries p hp
        simp only [checkMenuEntry, Bool.and_eq_true, beq_iff_eq] at hme
        rcases hme with ⟨hbid, hsl, hfree_eq⟩
        have hbid' : p.1 < bands.length := decide_eq_true_eq.mp hbid
        have hsl' : p.2 < (nthD bands p.1 emptyBand1).free.length := decide_eq_true_eq.mp hsl
        have hbmem : nthD bands p.1 emptyBand1 ∈ bands := by
          rw [nthD_eq_getD, List.getD_eq_getElem _ _ hbid']; exact List.getElem_mem hbid'
        have hbc := all_mem hbands _ hbmem
        simp only [checkBand, Bool.and_eq_true] at hbc
        have hd1 : 1 ≤ (nthD bands p.1 emptyBand1).d := decide_eq_true_eq.mp hbc.1.1.1.1.1.1.1.1.1.1
        have hd2 : (nthD bands p.1 emptyBand1).d ≤ n * n / 2 := decide_eq_true_eq.mp hbc.1.1.1.1.1.1.1.1.1.2
        have himem : i.val ∈ (nthD bands p.1 emptyBand1).free ++ (nthD bands p.1 emptyBand1).frozen := by
          apply List.mem_append_left
          have hget : (nthD bands p.1 emptyBand1).free[p.2]'hsl' = i.val := by
            rw [← List.getD_eq_getElem _ (i.val + 1) hsl', ← nthD_eq_getD]; exact hfree_eq
          rw [← hget]; exact List.getElem_mem hsl'
        have hdiv_b := all_mem hbc.1.1.1.1.1.2 i.val himem
        simp only [Bool.and_eq_true, beq_iff_eq] at hdiv_b
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd2⟩, Nat.dvd_of_mod_eq_zero hdiv_b.2⟩
      have hmg_eq : menuGrant bands mi (q i).1.val (q i).2.val =
          ∑ d ∈ (mi.map (fun p => (nthD bands p.1 emptyBand1).d)).toFinset, c d i (q i) := by
        rw [List.sum_toFinset _ hmi_ds_nd, List.map_map]
        unfold menuGrant
        rw [sumElem_eq_list_sum]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        exact hterm_eq p hp
      rw [hmg_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_ds fun d _ _ => hc_nonneg d
    -- Now case split on lookupPin pins i.val
    cases hlp : lookupPin pins i.val with
    | some sp =>
      rw [hlp] at hdom_i
      have hpin_eq : seat i = sp := by
        obtain ⟨_, h⟩ := hpins (i.val, sp) (lookupPin_some_mem hlp)
        exact h
      have hle_i := hdom_i.2
      rw [← hw i, ← hrad_eq (q i)]
      change sc * nthD wL i.val 0 * radCell n (seat i) ≤
        nthD rows i.val 0 + nthD cols (seat i) 0 + _
      rw [hpin_eq]
      have hsd : sp / n = (q i).1.val := hpin_eq ▸ hseat_div i
      have hsm : sp % n = (q i).2.val := hpin_eq ▸ hseat_mod i
      rw [hsd, hsm] at hle_i
      linarith
    | none =>
      rw [hlp] at hdom_i
      have hfb_i : (nthD forbMs i.val 0).testBit (seat i) = false := hforb i
      have hnot_pin : isPinnedSeat pins (seat i) = false := by
        cases hps : isPinnedSeat pins (seat i) with
        | false => rfl
        | true =>
          obtain ⟨p, hpm, hpeq⟩ := List.any_eq_true.mp hps
          have hps_eq : p.2 = seat i := eq_of_beq hpeq
          obtain ⟨hp1, hp2⟩ := hpins p hpm
          have hqeq : q ⟨p.1, hp1⟩ = q i := by
            have h1 : n * (q ⟨p.1, hp1⟩).1.val + (q ⟨p.1, hp1⟩).2.val =
                n * (q i).1.val + (q i).2.val := hp2.trans hps_eq
            have hl1 := (q ⟨p.1, hp1⟩).2.isLt; have hl2 := (q i).2.isLt
            have hdiv : (q ⟨p.1, hp1⟩).1.val = (q i).1.val := by
              have a1 : (n * (q ⟨p.1, hp1⟩).1.val + (q ⟨p.1, hp1⟩).2.val) / n = (q ⟨p.1, hp1⟩).1.val := by
                rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl1, add_zero]
              have a2 : (n * (q i).1.val + (q i).2.val) / n = (q i).1.val := by
                rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl2, add_zero]
              rw [← a1, ← a2, h1]
            have hmod : (q ⟨p.1, hp1⟩).2.val = (q i).2.val := by rw [hdiv] at h1; omega
            exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
          have hieq : p.1 = i.val := congrArg Fin.val (q.injective hqeq)
          have hpm' : (i.val, p.2) ∈ pins := by rwa [← hieq]
          exact absurd hpm' (lookupPin_none_not_mem hlp)
      have hle_i := hdom_i (seat i) (hcolL.symm ▸ hseat_lt i) hfb_i hnot_pin
      rw [hseat_div i, hseat_mod i] at hle_i
      rw [← hw i, ← hrad_eq (q i)]
      change sc * nthD wL i.val 0 * radCell n (seat i) ≤
        nthD rows i.val 0 + nthD cols (seat i) 0 + _
      linarith
  -- Band validity for every d ∈ Icc 1 (n*n / 2)
  have hband_valid : ∀ d ∈ Icc 1 (n * n / 2),
      (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), c d i (q i)) -
      sc * (d.totient : Int) *
        ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) ^ 2 +
         (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) ^ 2) ≤ M d := by
    intro d hd
    dsimp only [c, M]
    cases hfb : findB d with
    | none =>
      simp only [Finset.sum_const_zero, zero_sub]
      by_cases hpar : n % 2 = 0 ∧ (n * n / d) % 2 = 1
      · rw [if_pos hpar]
        have hcard : (univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1)).card = n * n / d :=
          card_multiples_fin (n * n) d (Finset.mem_Icc.mp hd).1
        have hodd_c : Odd (univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1)).card := by
          rw [hcard]; exact Nat.odd_iff.mpr hpar.2
        have hodd_coord : ∀ k : Fin n, Odd (cCoord n k) := fun k => by
          unfold cCoord
          refine Int.odd_iff.mpr ?_; omega
        have hx1 := odd_sum_sq_ge_one _ (fun i => cCoord n (q i).1) (fun i _ => hodd_coord _) hodd_c
        have hy1 := odd_sum_sq_ge_one _ (fun i => cCoord n (q i).2) (fun i _ => hodd_coord _) hodd_c
        have hsp : (0 : Int) ≤ sc * (d.totient : Int) := mul_nonneg (le_of_lt hsc) (Nat.cast_nonneg _)
        nlinarith
      · rw [if_neg hpar]
        have hnn : 0 ≤ sc * (d.totient : Int) *
            ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) ^ 2 +
             (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) ^ 2) :=
          mul_nonneg (mul_nonneg (le_of_lt hsc) (Nat.cast_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
        linarith
    | some b =>
      dsimp only [findB] at hfb
      have hbmem : b ∈ bands := List.mem_of_find?_eq_some hfb
      have hbd_b : (b.d == d) = true := List.find?_some (p := fun x : Band1 => x.d == d) hfb
      have hbd : b.d = d := eq_of_beq hbd_b
      have hbc := all_mem hbands b hbmem
      simp only [checkBand, Bool.and_eq_true, beq_iff_eq] at hbc
      rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hrate⟩, hall_len⟩, hall_nd⟩, hall_elt⟩, hfrz_pin⟩, hbX⟩, hbY⟩, haxX⟩, haxY⟩
      have hnd_all : (b.free ++ b.frozen).Nodup := noDupNat_nodup hall_nd
      have hnd_free := (List.nodup_append.mp hnd_all).1
      have hnd_frz := (List.nodup_append.mp hnd_all).2.1
      have hdisj := (List.nodup_append.mp hnd_all).2.2
      have hrate_eq : b.rate = sc * (d.totient : Int) := by rw [hrate, hbd, hphi d hd]
      -- Identify univ.filter (d ∣ j+1) with the Finset of elements in b.free ++ b.frozen!
      have hfilt_eq : univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1) =
          ((b.free ++ b.frozen).pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n)))
            (fun i hi => decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hall_elt i hi)).1)).toFinset := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro j hj
          rw [List.mem_toFinset, List.mem_pmap] at hj
          obtain ⟨i, hi, rfl⟩ := hj
          have hinfo := all_mem hall_elt i hi
          simp only [Bool.and_eq_true, beq_iff_eq] at hinfo
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbd ▸ Nat.dvd_of_mod_eq_zero hinfo.2⟩
        · have hnd_pmap : ((b.free ++ b.frozen).pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n)))
              (fun i hi => decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hall_elt i hi)).1)).Nodup := by
            refine List.Nodup.pmap (fun _ _ _ _ heq => congrArg Fin.val heq) hnd_all
          rw [List.toFinset_card_of_nodup hnd_pmap, List.length_pmap, hall_len, hbd,
              card_multiples_fin (n * n) d (Finset.mem_Icc.mp hd).1]
      -- Split sums over b.free and b.frozen!
      let mkFin (l : List Nat) (hl : ∀ i ∈ l, i < n * n) : List (Fin (n * n)) :=
        l.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) hl
      have hfree_lt : ∀ i ∈ b.free, i < n * n := fun i hi =>
        decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hall_elt i (List.mem_append_left _ hi))).1
      have hfrz_lt : ∀ i ∈ b.frozen, i < n * n := fun i hi =>
        decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hall_elt i (List.mem_append_right _ hi))).1
      have hnd_pmap : ((b.free ++ b.frozen).pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n)))
          (fun i hi => decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hall_elt i hi)).1)).Nodup :=
        List.Nodup.pmap (fun _ _ _ _ heq => congrArg Fin.val heq) hnd_all
      have hsum_split : ∀ (f : Fin (n * n) → Int),
          (∑ j ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), f j) =
          ((mkFin b.free hfree_lt).map f).sum + ((mkFin b.frozen hfrz_lt).map f).sum := by
        intro f
        rw [hfilt_eq, List.sum_toFinset _ hnd_pmap]
        have happ : (b.free ++ b.frozen).pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n)))
              (fun i hi => decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hall_elt i hi)).1) =
            mkFin b.free hfree_lt ++ mkFin b.frozen hfrz_lt := by
          simp [mkFin, List.pmap_append]
        rw [happ, List.map_append, List.sum_append]
      -- Evaluate fee sum over b.free (and 0 over b.frozen since disjoint!)
      have hfee_frz : ((mkFin b.frozen hfrz_lt).map (fun i => bandSlotFee b i.val (q i))).sum = 0 := by
        refine List.sum_eq_zero fun z hz => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
        obtain ⟨i, hi, rfl⟩ := List.mem_pmap.mp hj
        have hnot : i ∉ b.free := fun h => hdisj i h i hi rfl
        have hnone : b.free.idxOf? i = none := by
          have : ∀ {l : List Nat} {x : Nat}, x ∉ l → l.idxOf? x = none := by
            intro l; induction l with
            | nil => intro _ _; rfl
            | cons a t ih =>
              intro x hx
              have hne : (a == x) = false := beq_false_of_ne fun h => hx (h ▸ List.mem_cons_self ..)
              simp [List.idxOf?, List.findIdx?_cons, hne, show t.findIdx? (· == x) = none from ih (fun h => hx (List.mem_cons_of_mem _ h))]
          exact this hnot
        simp [bandSlotFee, hnone]
      let xs := (mkFin b.free hfree_lt).map (fun j => (q j).1.val)
      let ys := (mkFin b.free hfree_lt).map (fun j => (q j).2.val)
      have hxs_len : xs.length = b.free.length := by simp [xs, mkFin]
      have hys_len : ys.length = b.free.length := by simp [ys, mkFin]
      have hxs_lt : ∀ x ∈ xs, x < n := by
        intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact (q j).1.isLt
      have hys_lt : ∀ y ∈ ys, y < n := by
        intro y hy; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy; exact (q j).2.isLt
      have hfee_free : ((mkFin b.free hfree_lt).map (fun j => bandSlotFee b j.val (q j))).sum =
          sumZip b.rX xs + sumZip b.rY ys := by
        -- Prove for any prefix-free indexing using idxOf? on Nodup b.free!
        have hgo : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < n * n) (rX rY : List (List Int)),
            l.Nodup → rX.length = l.length → rY.length = l.length →
            ((l.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) hl).map
              (fun j => match l.idxOf? j.val with
                | some sl => nthD (nthD rX sl []) (q j).1.val 0 + nthD (nthD rY sl []) (q j).2.val 0
                | none => 0)).sum =
            sumZip rX ((l.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) hl).map (fun j => (q j).1.val)) +
            sumZip rY ((l.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) hl).map (fun j => (q j).2.val)) := by
          intro l; induction l with
          | nil => intro _ rX rY _ hX hY; cases rX <;> cases rY <;> simp_all [sumZip]
          | cons a t ih =>
            intro hl rX rY hnd hX hY
            cases rX with
            | nil => simp at hX
            | cons rx rxs =>
              cases rY with
              | nil => simp at hY
              | cons ry rys =>
                rcases List.nodup_cons.mp hnd with ⟨hnot, hndt⟩
                simp only [List.pmap_cons, List.map_cons, List.sum_cons, sumZip]
                have h0 : (a :: t).idxOf? a = some 0 := by simp [List.idxOf?, List.findIdx?_cons]
                rw [h0]
                simp only [nthD]
                have htail : (t.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) (fun i hi => hl i (List.mem_cons_of_mem _ hi))).map
                    (fun j => match (a :: t).idxOf? j.val with
                      | some sl => nthD (nthD (rx :: rxs) sl []) (q j).1.val 0 + nthD (nthD (ry :: rys) sl []) (q j).2.val 0
                      | none => 0) =
                    (t.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) (fun i hi => hl i (List.mem_cons_of_mem _ hi))).map
                    (fun j => match t.idxOf? j.val with
                      | some sl => nthD (nthD rxs sl []) (q j).1.val 0 + nthD (nthD rys sl []) (q j).2.val 0
                      | none => 0) := by
                  refine List.map_congr_left fun j hj => ?_
                  obtain ⟨i, hi, rfl⟩ := List.mem_pmap.mp hj
                  have hne : (a == i) = false := beq_false_of_ne fun h => hnot (h ▸ hi)
                  simp only [List.idxOf?, List.findIdx?_cons, hne, Bool.false_eq_true, ↓reduceIte]
                  cases ht : t.findIdx? (· == i) <;> simp [nthD]
                rw [htail, ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) rxs rys hndt (by simpa using hX) (by simpa using hY)]
                ring
        simp only [checkAxis, Bool.and_eq_true, beq_iff_eq] at haxX haxY
        exact hgo b.free hfree_lt b.rX b.rY hnd_free haxX.1.1.1.1 haxY.1.1.1.1
      -- Evaluate X and Y sums over b.free ++ b.frozen!
      have hcoord_frz_X : ((mkFin b.frozen hfrz_lt).map (fun j => cCoord n (q j).1)).sum =
          sumElem (fun i => coord n ((lookupPin pins i).getD 0 / n)) b.frozen := by
        rw [sumElem_eq_list_sum]
        have hgo : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < n * n),
            (∀ i ∈ l, (lookupPin pins i).isSome = true) →
            ((l.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) hl).map (fun j => cCoord n (q j).1)) =
            l.map (fun i => coord n ((lookupPin pins i).getD 0 / n)) := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons a t ih =>
            intro hl hlp
            simp only [List.pmap_cons, List.map_cons]
            congr 1
            · have ha := hlp a (List.mem_cons_self ..)
              cases h : lookupPin pins a with
              | none => rw [h] at ha; simp at ha
              | some sp =>
                have hse : seat ⟨a, hl a (List.mem_cons_self ..)⟩ = sp := by
                  obtain ⟨_, h0⟩ := hpins (a, sp) (lookupPin_some_mem h); exact h0
                have hdiv : sp / n = (q ⟨a, hl a (List.mem_cons_self ..)⟩).1.val := hse ▸ hseat_div ⟨a, hl a (List.mem_cons_self ..)⟩
                simp [cCoord, coord, hdiv]
            · exact ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) (fun i hi => hlp i (List.mem_cons_of_mem _ hi))
        rw [hgo b.frozen hfrz_lt (all_mem hfrz_pin)]
      have hcoord_frz_Y : ((mkFin b.frozen hfrz_lt).map (fun j => cCoord n (q j).2)).sum =
          sumElem (fun i => coord n ((lookupPin pins i).getD 0 % n)) b.frozen := by
        rw [sumElem_eq_list_sum]
        have hgo : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < n * n),
            (∀ i ∈ l, (lookupPin pins i).isSome = true) →
            ((l.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) hl).map (fun j => cCoord n (q j).2)) =
            l.map (fun i => coord n ((lookupPin pins i).getD 0 % n)) := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons a t ih =>
            intro hl hlp
            simp only [List.pmap_cons, List.map_cons]
            congr 1
            · have ha := hlp a (List.mem_cons_self ..)
              cases h : lookupPin pins a with
              | none => rw [h] at ha; simp at ha
              | some sp =>
                have hse : seat ⟨a, hl a (List.mem_cons_self ..)⟩ = sp := by
                  obtain ⟨_, h0⟩ := hpins (a, sp) (lookupPin_some_mem h); exact h0
                have hmod : sp % n = (q ⟨a, hl a (List.mem_cons_self ..)⟩).2.val := hse ▸ hseat_mod ⟨a, hl a (List.mem_cons_self ..)⟩
                simp [cCoord, coord, hmod]
            · exact ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) (fun i hi => hlp i (List.mem_cons_of_mem _ hi))
        rw [hgo b.frozen hfrz_lt (all_mem hfrz_pin)]
      have hcoord_free : ∀ (proj : Fin n × Fin n → Fin n),
          ((mkFin b.free hfree_lt).map (fun j => cCoord n (proj (q j)))).sum =
          2 * (sumNat ((mkFin b.free hfree_lt).map (fun j => (proj (q j)).val)) : Int) - ((n : Int) - 1) * (b.free.length : Int) := by
        intro proj
        have hgo : ∀ (l : List (Fin (n * n))),
            (l.map (fun j => cCoord n (proj (q j)))).sum =
            2 * (sumNat (l.map (fun j => (proj (q j)).val)) : Int) - ((n : Int) - 1) * (l.length : Int) := by
          intro l; induction l with
          | nil => simp [sumNat]
          | cons a t ih =>
            rw [List.map_cons, List.sum_cons, ih]
            simp only [List.map_cons, sumNat, List.length_cons, Nat.cast_add, Nat.cast_one, cCoord]
            ring
        have h := hgo (mkFin b.free hfree_lt)
        simpa [mkFin] using h
      have hSX : (∑ j ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q j).1) =
          b.bX + 2 * (sumNat xs : Int) := by
        rw [hsum_split, hcoord_free Prod.fst, hcoord_frz_X, hbX]; dsimp only [xs]; ring
      have hSY : (∑ j ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q j).2) =
          b.bY + 2 * (sumNat ys : Int) := by
        rw [hsum_split, hcoord_free Prod.snd, hcoord_frz_Y, hbY]; dsimp only [ys]; ring
      have hAX := checkAxis_sound hn (hxs_len ▸ haxX) hxs_lt
      have hAY := checkAxis_sound hn (hys_len ▸ haxY) hys_lt
      rw [hsum_split (fun j => bandSlotFee b j.val (q j)), hfee_free, hfee_frz, add_zero, hSX, hSY, ← hrate_eq]
      linarith
  -- Sum up everything via four_val_eq_radial_sub_centroid!
  have h4sc : 4 * sc * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : Int) ≤
      (∑ i : Fin (n * n), u i) + (∑ s : Fin n × Fin n, v s) + ∑ d ∈ Icc 1 (n * n / 2), M d := by
    have hmul : 4 * sc * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : Int) =
        (∑ i : Fin (n * n), sc * (W (n * n) (i.val + 1) : Int) * radCoord n (q i)) -
        ∑ d ∈ Icc 1 (n * n / 2), sc * (d.totient : Int) *
          ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) ^ 2 +
           (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) ^ 2) := by
      have hm := congrArg (fun z => sc * z) hval
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum] at hm
      calc
        4 * sc * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : Int)
            = sc * (4 * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : Int)) := by ring
        _ = _ := by
            rw [hm]; congr 1
            · refine Finset.sum_congr rfl fun i _ => by ring
            · refine Finset.sum_congr rfl fun d _ => by ring
    rw [hmul]
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcell_qi i
    have hv_eq : ∑ i : Fin (n * n), v (q i) = ∑ s : Fin n × Fin n, v s := Equiv.sum_comp q v
    have hc_eq : (∑ i : Fin (n * n), ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ i.val + 1), c d i (q i)) =
        ∑ d ∈ Icc 1 (n * n / 2), ∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), c d i (q i) := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib] at h1
    rw [hv_eq, hc_eq] at h1
    have h2 := Finset.sum_le_sum hband_valid
    rw [Finset.sum_sub_distrib] at h2
    linarith
  -- Identify ∑ u, ∑ v, ∑ M with totalCap!
  have hu_sum : ∑ i : Fin (n * n), u i = sumI rows := (sumI_eq_fin_sum rows hrowL).symm
  have hv_sum : ∑ s : Fin n × Fin n, v s = sumI cols := by
    have hbij : ∑ s : Fin n × Fin n, v s = ∑ k : Fin (n * n), nthD cols k.val 0 := by
      let e : Fin n × Fin n ≃ Fin (n * n) :=
        { toFun := fun s => ⟨n * s.1.val + s.2.val, by have := s.1.isLt; have := s.2.isLt; nlinarith⟩
          invFun := fun k => (⟨k.val / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr k.isLt⟩,
                              ⟨k.val % n, Nat.mod_lt _ (by omega)⟩)
          left_inv := fun s => by
            have h2 := s.2.isLt
            ext
            · dsimp; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]
            · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
          right_inv := fun k => by ext; dsimp; exact Nat.div_add_mod k.val n }
      exact Equiv.sum_comp e (fun k => nthD cols k.val 0)
    rw [hbij, ← sumI_eq_fin_sum cols hcolL]
  have hM_sum : ∑ d ∈ Icc 1 (n * n / 2), M d =
      sumElem (fun b => b.mX + b.mY) bands - parityBonus n sc phiL bands := by
    -- Split Icc 1 (N/2) into those in bands.map Band1.d and those not in it
    let D := (bands.map Band1.d).toFinset
    have hD_sub : D ⊆ Icc 1 (n * n / 2) := by
      intro d hd
      rw [List.mem_toFinset] at hd
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
      have hbc := all_mem hbands b hb
      simp only [checkBand, Bool.and_eq_true] at hbc
      exact Finset.mem_Icc.mpr ⟨decide_eq_true_eq.mp hbc.1.1.1.1.1.1.1.1.1.1,
                                decide_eq_true_eq.mp hbc.1.1.1.1.1.1.1.1.1.2⟩
    rw [← Finset.sum_sdiff hD_sub]
    have hin : ∑ d ∈ D, M d = sumElem (fun b => b.mX + b.mY) bands := by
      rw [List.sum_toFinset _ hnodup_d, sumElem_eq_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun b hb => ?_
      have hfb : findB b.d = some b := by
        have h1 : ∀ {l : List Band1}, (l.map Band1.d).Nodup → b ∈ l → l.find? (fun x => x.d == b.d) = some b := by
          intro l; induction l with
          | nil => intro _ h; exact nomatch h
          | cons a t ih =>
            intro hnd hm
            simp only [List.map_cons, List.nodup_cons] at hnd
            rcases List.mem_cons.mp hm with rfl | hmt
            · simp
            · have hne : a.d ≠ b.d := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmt)
              simp [beq_false_of_ne hne, ih hnd.2 hmt]
        exact h1 hnodup_d hb
      simp [M, hfb]
    have hout : ∑ d ∈ Icc 1 (n * n / 2) \ D, M d = -parityBonus n sc phiL bands := by
      unfold parityBonus
      by_cases heven : n % 2 = 0
      · have hne_b : (n % 2 != 0) = false := by simp [heven]
        rw [hne_b]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sumElem_range_eq_fin]
        let g : Nat → Int := fun d =>
          if d >= 1 && (n * n / d) % 2 == 1 && !(bands.map Band1.d).any (fun bd => bd == d)
          then 2 * sc * nthD phiL d 0 else 0
        change ∑ d ∈ Icc 1 (n * n / 2) \ D, M d = -(∑ i : Fin (n * n / 2 + 1), g i.val)
        rw [Fin.sum_univ_eq_sum_range g]
        dsimp only [g]
        -- Rewrite sum over range (N/2 + 1) as sum over Icc 1 (N/2) \ D
        have h0 : (if (0 : Nat) >= 1 ∧ (n * n / 0) % 2 == 1 ∧ !(bands.map Band1.d).any (fun bd => bd == 0)
            then 2 * sc * nthD phiL 0 0 else 0) = 0 := by simp
        have hrg : (∑ d ∈ Finset.range (n * n / 2 + 1),
            if d >= 1 && (n * n / d) % 2 == 1 && !(bands.map Band1.d).any (fun bd => bd == d)
            then 2 * sc * nthD phiL d 0 else 0) =
            ∑ d ∈ Icc 1 (n * n / 2) \ D,
              if (n * n / d) % 2 = 1 then 2 * sc * (d.totient : Int) else 0 := by
          have hsub' : Icc 1 (n * n / 2) \ D ⊆ Finset.range (n * n / 2 + 1) := by
            intro d hd
            have hmem := (Finset.mem_sdiff.mp hd).1
            simp only [Finset.mem_Icc, Finset.mem_range] at hmem ⊢; omega
          rw [← Finset.sum_subset hsub']
          · refine Finset.sum_congr rfl fun d hd => ?_
            have h1 := (Finset.mem_sdiff.mp hd).1
            have h2 := (Finset.mem_sdiff.mp hd).2
            have hd1 : d ≥ 1 := (Finset.mem_Icc.mp h1).1
            have hnot_any : (bands.map Band1.d).any (fun bd => bd == d) = false := by
              cases h : (bands.map Band1.d).any (fun bd => bd == d) with
              | false => rfl
              | true =>
                obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp h
                exact absurd (List.mem_toFinset.mpr ((eq_of_beq hxe) ▸ hx)) h2
            rw [hnot_any, hphi d h1]
            by_cases hodd : (n * n / d) % 2 = 1
            · simp [hd1, hodd]
            · simp [hd1, hodd]
          · intro d hd hnot
            simp only [Finset.mem_range] at hd
            by_cases hd0 : d = 0
            · subst hd0; simp
            · have hin_icc : d ∈ Icc 1 (n * n / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hin_D : d ∈ D := by
                by_contra hnd; exact hnot (Finset.mem_sdiff.mpr ⟨hin_icc, hnd⟩)
              have hany : (bands.map Band1.d).any (fun bd => bd == d) = true :=
                List.any_eq_true.mpr ⟨d, List.mem_toFinset.mp hin_D, beq_self_eq_true d⟩
              simp [hany]
        rw [hrg, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hnotD : d ∉ D := (Finset.mem_sdiff.mp hd).2
        have hfb : findB d = none := by
          cases h : findB d with
          | none => rfl
          | some b =>
            dsimp only [findB] at h
            have hbm := List.mem_of_find?_eq_some h
            have hbd_b : (b.d == d) = true := List.find?_some (p := fun x : Band1 => x.d == d) h
            have hbd := eq_of_beq hbd_b
            exact absurd (List.mem_toFinset.mpr (hbd ▸ List.mem_map_of_mem hbm)) hnotD
        dsimp only [M]; rw [hfb]
        by_cases hodd : (n * n / d) % 2 = 1
        · simp [heven, hodd]
        · simp [heven, hodd]
      · have hne_b : (n % 2 != 0) = true := by rw [bne_iff_ne]; exact heven
        rw [hne_b]; simp only [↓reduceIte, neg_zero]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hnotD : d ∉ D := (Finset.mem_sdiff.mp hd).2
        have hfb : findB d = none := by
          cases h : findB d with
          | none => rfl
          | some b =>
            dsimp only [findB] at h
            have hbd_b : (b.d == d) = true := List.find?_some (p := fun x : Band1 => x.d == d) h
            exact absurd (List.mem_toFinset.mpr ((eq_of_beq hbd_b) ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some h))) hnotD
        simp [M, hfb, heven]
    rw [hin, hout]; ring
  rw [hu_sum, hv_sum, hM_sum] at h4sc
  unfold totalCap at hcap
  have htot_lt : 4 * sc * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : Int) <
      4 * sc * ((target : Int) + 1) := by linarith only [h4sc, hcap]
  have h4s : (0 : Int) < 4 * sc := by omega
  have hlt_int : (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : Int) < (target : Int) + 1 :=
    lt_of_mul_lt_mul_left htot_lt (le_of_lt h4s)
  omega




private def isCornerB (n : Nat) (s : Fin n × Fin n) : Bool :=
  (s.1.val == 0 || s.1.val == n - 1) && (s.2.val == 0 || s.2.val == n - 1)

private def isCornerOrAdjB (n : Nat) (s : Fin n × Fin n) : Bool :=
  (s.1.val + s.2.val ≤ 1) ||
  (s.1.val + (n - 1 - s.2.val) ≤ 1) ||
  ((n - 1 - s.1.val) + s.2.val ≤ 1) ||
  ((n - 1 - s.1.val) + (n - 1 - s.2.val) ≤ 1)

private theorem isCornerB_flip_iff {n : Nat} (s : Fin n × Fin n) :
    isCornerB n (⟨n - 1 - s.1.val, by have := s.1.isLt; omega⟩, s.2) = isCornerB n s ∧
    isCornerB n (s.1, ⟨n - 1 - s.2.val, by have := s.2.isLt; omega⟩) = isCornerB n s ∧
    isCornerB n (s.2, s.1) = isCornerB n s := by
  have h1 := s.1.isLt; have h2 := s.2.isLt
  unfold isCornerB
  refine ⟨?_, ?_, ?_⟩
  · cases h : (s.1.val == 0 || s.1.val == n - 1) <;> cases k : (n - 1 - s.1.val == 0 || n - 1 - s.1.val == n - 1) <;> simp_all <;> omega
  · cases h : (s.2.val == 0 || s.2.val == n - 1) <;> cases k : (n - 1 - s.2.val == 0 || n - 1 - s.2.val == n - 1) <;> simp_all <;> omega
  · exact Bool.and_comm _ _

private theorem exists_d4_in_fd_corner {n : Nat} (q : Fin (n * n) ≃ Fin n × Fin n) (lbl : Fin (n * n))
    (hnc : isCornerB n (q lbl) = false) :
    ∃ q' : Fin (n * n) ≃ Fin n × Fin n,
      OMA.S_oeis_a261177.val n (fun s => (q'.symm s).val + 1) =
      OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) ∧
      (q' lbl).1.val ≤ (q' lbl).2.val ∧ (q' lbl).2.val < (n + 1) / 2 ∧
      ((q' lbl).1.val ≠ 0 ∨ (q' lbl).2.val ≠ 0) := by
  let flipFin : Equiv.Perm (Fin n) :=
    { toFun := fun k => ⟨n - 1 - k.val, by have := k.isLt; omega⟩
      invFun := fun k => ⟨n - 1 - k.val, by have := k.isLt; omega⟩
      left_inv := fun k => by ext; dsimp; have := k.isLt; omega
      right_inv := fun k => by ext; dsimp; have := k.isLt; omega }
  let flipRow : Equiv.Perm (Fin n × Fin n) :=
    { toFun := fun s => (flipFin s.1, s.2)
      invFun := fun s => (flipFin s.1, s.2)
      left_inv := fun s => Prod.ext (flipFin.left_inv s.1) rfl
      right_inv := fun s => Prod.ext (flipFin.right_inv s.1) rfl }
  let flipCol : Equiv.Perm (Fin n × Fin n) :=
    { toFun := fun s => (s.1, flipFin s.2)
      invFun := fun s => (s.1, flipFin s.2)
      left_inv := fun s => Prod.ext rfl (flipFin.left_inv s.2)
      right_inv := fun s => Prod.ext rfl (flipFin.right_inv s.2) }
  let swapRC : Equiv.Perm (Fin n × Fin n) := Equiv.prodComm (Fin n) (Fin n)
  let σ1 : Equiv.Perm (Fin n × Fin n) := if (q lbl).1.val < (n + 1) / 2 then Equiv.refl _ else flipRow
  let σ2 : Equiv.Perm (Fin n × Fin n) := if (σ1 (q lbl)).2.val < (n + 1) / 2 then Equiv.refl _ else flipCol
  let σ3 : Equiv.Perm (Fin n × Fin n) := if (σ2 (σ1 (q lbl))).1.val ≤ (σ2 (σ1 (q lbl))).2.val then Equiv.refl _ else swapRC
  let σ : Equiv.Perm (Fin n × Fin n) := (σ1.trans σ2).trans σ3
  let q' : Fin (n * n) ≃ Fin n × Fin n := q.trans σ
  have hflip_dist : ∀ (a b : Fin n), ((flipFin a).val : Int) - (flipFin b).val = -((a.val : Int) - b.val) := by
    intro a b; dsimp [flipFin]; have := a.isLt; have := b.isLt; omega
  have hiso_fr : ∀ s t, (((flipRow s).1.val : Int) - (flipRow t).1.val) ^ 2 + (((flipRow s).2.val : Int) - (flipRow t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    intro s t; dsimp only [flipRow, Equiv.coe_fn_mk]; rw [hflip_dist s.1 t.1]; ring
  have hiso_fc : ∀ s t, (((flipCol s).1.val : Int) - (flipCol t).1.val) ^ 2 + (((flipCol s).2.val : Int) - (flipCol t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    intro s t; dsimp only [flipCol, Equiv.coe_fn_mk]; rw [hflip_dist s.2 t.2]; ring
  have hiso_sw : ∀ s t, (((swapRC s).1.val : Int) - (swapRC t).1.val) ^ 2 + (((swapRC s).2.val : Int) - (swapRC t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    intro s t; dsimp [swapRC]; ring
  have hiso_σ : ∀ s t, (((σ s).1.val : Int) - (σ t).1.val) ^ 2 + (((σ s).2.val : Int) - (σ t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    have step : ∀ (τ : Equiv.Perm (Fin n × Fin n)),
        (∀ s t, (((τ s).1.val : Int) - (τ t).1.val) ^ 2 + (((τ s).2.val : Int) - (τ t).2.val) ^ 2 =
          ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2) →
        ∀ (p : Prop) [Decidable p] s t,
          ((((if p then Equiv.refl _ else τ) s).1.val : Int) - ((if p then Equiv.refl _ else τ) t).1.val) ^ 2 +
          ((((if p then Equiv.refl _ else τ) s).2.val : Int) - ((if p then Equiv.refl _ else τ) t).2.val) ^ 2 =
          ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
      intro τ hτ p _ s t
      split_ifs
      · rfl
      · exact hτ s t
    intro s t; dsimp only [σ, Equiv.trans_apply]
    rw [step swapRC hiso_sw _ _ _, step flipCol hiso_fc _ _ _, step flipRow hiso_fr _ _ _]
  have hiso_symm : ∀ s t, (((σ.symm s).1.val : Int) - (σ.symm t).1.val) ^ 2 + (((σ.symm s).2.val : Int) - (σ.symm t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    intro s t; have h := hiso_σ (σ.symm s) (σ.symm t); simp only [Equiv.apply_symm_apply] at h; exact h.symm
  have hval_eq : OMA.S_oeis_a261177.val n (fun s => (q'.symm s).val + 1) =
      OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) :=
    val_spatial_isometry σ.symm hiso_symm (fun s => (q.symm s).val + 1)
  have hcr1 : isCornerB n (σ1 (q lbl)) = isCornerB n (q lbl) := by
    dsimp only [σ1]
    split_ifs
    · rfl
    · exact (isCornerB_flip_iff _).1
  have hcr2 : isCornerB n (σ2 (σ1 (q lbl))) = isCornerB n (q lbl) := by
    dsimp only [σ2]
    split_ifs
    · exact hcr1
    · dsimp only [flipCol, flipFin, Equiv.coe_fn_mk]; rw [(isCornerB_flip_iff _).2.1, hcr1]
  have hcr3 : isCornerB n (q' lbl) = false := by
    dsimp only [q', σ, Equiv.trans_apply, σ3]
    split_ifs
    · exact hcr2.trans hnc
    · dsimp only [swapRC, Equiv.prodComm_apply, Prod.swap]
      rw [(isCornerB_flip_iff _).2.2, hcr2, hnc]
  have hr1 : (σ1 (q lbl)).1.val < (n + 1) / 2 := by
    dsimp only [σ1]
    split_ifs with h
    · exact h
    · dsimp only [flipRow, flipFin, Equiv.coe_fn_mk]; have := (q lbl).1.isLt; omega
  have hr2 : (σ2 (σ1 (q lbl))).1.val < (n + 1) / 2 := by
    dsimp only [σ2]
    split_ifs <;> simpa [flipCol] using hr1
  have hc2 : (σ2 (σ1 (q lbl))).2.val < (n + 1) / 2 := by
    dsimp only [σ2]
    split_ifs with h
    · exact h
    · dsimp only [flipCol, flipFin, Equiv.coe_fn_mk]; have := (σ1 (q lbl)).2.isLt; omega
  refine ⟨q', hval_eq, ?_, ?_, ?_⟩
  · dsimp only [q', σ, Equiv.trans_apply, σ3]
    split_ifs with h
    · exact h
    · dsimp [swapRC]; omega
  · dsimp only [q', σ, Equiv.trans_apply, σ3]
    split_ifs with h
    · exact hc2
    · dsimp [swapRC]; exact hr2
  · by_contra hboth; push Not at hboth
    have : isCornerB n (q' lbl) = true := by unfold isCornerB; simp [hboth.1, hboth.2]
    rw [this] at hcr3; exact Bool.noConfusion hcr3

private theorem exists_d4_corner_to_zero {n : Nat} (hn : 1 ≤ n)
    (q : Fin (n * n) ≃ Fin n × Fin n) (lbl : Fin (n * n))
    (hcr : ((q lbl).1.val = 0 ∨ (q lbl).1.val = n - 1) ∧ ((q lbl).2.val = 0 ∨ (q lbl).2.val = n - 1)) :
    ∃ q' : Fin (n * n) ≃ Fin n × Fin n,
      OMA.S_oeis_a261177.val n (fun s => (q'.symm s).val + 1) =
      OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) ∧
      q' lbl = (⟨0, by omega⟩, ⟨0, by omega⟩) ∧
      (∀ k, isCornerB n (q' k) = isCornerB n (q k)) ∧
      (∀ k, isCornerOrAdjB n (q' k) = isCornerOrAdjB n (q k)) := by
  let flipFin : Equiv.Perm (Fin n) :=
    { toFun := fun k => ⟨n - 1 - k.val, by have := k.isLt; omega⟩
      invFun := fun k => ⟨n - 1 - k.val, by have := k.isLt; omega⟩
      left_inv := fun k => by ext; dsimp; have := k.isLt; omega
      right_inv := fun k => by ext; dsimp; have := k.isLt; omega }
  let flipRow : Equiv.Perm (Fin n × Fin n) :=
    { toFun := fun s => (flipFin s.1, s.2)
      invFun := fun s => (flipFin s.1, s.2)
      left_inv := fun s => Prod.ext (flipFin.left_inv s.1) rfl
      right_inv := fun s => Prod.ext (flipFin.right_inv s.1) rfl }
  let flipCol : Equiv.Perm (Fin n × Fin n) :=
    { toFun := fun s => (s.1, flipFin s.2)
      invFun := fun s => (s.1, flipFin s.2)
      left_inv := fun s => Prod.ext rfl (flipFin.left_inv s.2)
      right_inv := fun s => Prod.ext rfl (flipFin.right_inv s.2) }
  let σ1 : Equiv.Perm (Fin n × Fin n) := if (q lbl).1.val = 0 then Equiv.refl _ else flipRow
  let σ2 : Equiv.Perm (Fin n × Fin n) := if (q lbl).2.val = 0 then Equiv.refl _ else flipCol
  let σ : Equiv.Perm (Fin n × Fin n) := σ1.trans σ2
  let q' : Fin (n * n) ≃ Fin n × Fin n := q.trans σ
  have hflip_dist : ∀ (a b : Fin n), ((flipFin a).val : Int) - (flipFin b).val = -((a.val : Int) - b.val) := by
    intro a b; dsimp [flipFin]; have := a.isLt; have := b.isLt; omega
  have hiso_fr : ∀ s t, (((flipRow s).1.val : Int) - (flipRow t).1.val) ^ 2 + (((flipRow s).2.val : Int) - (flipRow t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    intro s t; dsimp only [flipRow, Equiv.coe_fn_mk]; rw [hflip_dist s.1 t.1]; ring
  have hiso_fc : ∀ s t, (((flipCol s).1.val : Int) - (flipCol t).1.val) ^ 2 + (((flipCol s).2.val : Int) - (flipCol t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    intro s t; dsimp only [flipCol, Equiv.coe_fn_mk]; rw [hflip_dist s.2 t.2]; ring
  have hiso_σ : ∀ s t, (((σ s).1.val : Int) - (σ t).1.val) ^ 2 + (((σ s).2.val : Int) - (σ t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    have step : ∀ (τ : Equiv.Perm (Fin n × Fin n)),
        (∀ s t, (((τ s).1.val : Int) - (τ t).1.val) ^ 2 + (((τ s).2.val : Int) - (τ t).2.val) ^ 2 =
          ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2) →
        ∀ (p : Prop) [Decidable p] s t,
          ((((if p then Equiv.refl _ else τ) s).1.val : Int) - ((if p then Equiv.refl _ else τ) t).1.val) ^ 2 +
          ((((if p then Equiv.refl _ else τ) s).2.val : Int) - ((if p then Equiv.refl _ else τ) t).2.val) ^ 2 =
          ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
      intro τ hτ p _ s t
      split_ifs
      · rfl
      · exact hτ s t
    intro s t; dsimp only [σ, Equiv.trans_apply]
    rw [step flipCol hiso_fc _ _ _, step flipRow hiso_fr _ _ _]
  have hiso_symm : ∀ s t, (((σ.symm s).1.val : Int) - (σ.symm t).1.val) ^ 2 + (((σ.symm s).2.val : Int) - (σ.symm t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    intro s t; have h := hiso_σ (σ.symm s) (σ.symm t); simp only [Equiv.apply_symm_apply] at h; exact h.symm
  have hval_eq : OMA.S_oeis_a261177.val n (fun s => (q'.symm s).val + 1) =
      OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) :=
    val_spatial_isometry σ.symm hiso_symm (fun s => (q.symm s).val + 1)
  have hcadj_fr : ∀ s : Fin n × Fin n, isCornerOrAdjB n (flipRow s) = isCornerOrAdjB n s := by
    intro s; have h1 := s.1.isLt; have h2 := s.2.isLt
    apply Bool.eq_iff_iff.mpr
    simp only [isCornerOrAdjB, flipRow, flipFin, Equiv.coe_fn_mk, Bool.or_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;> rcases h with ((h | h) | h) | h <;> omega
  have hcadj_fc : ∀ s : Fin n × Fin n, isCornerOrAdjB n (flipCol s) = isCornerOrAdjB n s := by
    intro s; have h1 := s.1.isLt; have h2 := s.2.isLt
    apply Bool.eq_iff_iff.mpr
    simp only [isCornerOrAdjB, flipCol, flipFin, Equiv.coe_fn_mk, Bool.or_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;> rcases h with ((h | h) | h) | h <;> omega
  refine ⟨q', hval_eq, ?_, ?_, ?_⟩
  · apply Prod.ext <;> apply Fin.ext
    · dsimp only [q', σ, Equiv.trans_apply, σ2, σ1]
      split_ifs with h2 h1 h1 <;> dsimp [flipRow, flipCol, flipFin] <;> rcases hcr.1 with r | r <;> omega
    · dsimp only [q', σ, Equiv.trans_apply, σ2, σ1]
      split_ifs with h2 h1 h1 <;> dsimp [flipRow, flipCol, flipFin] <;> rcases hcr.2 with c | c <;> omega
  · intro k; dsimp only [q', σ, Equiv.trans_apply, σ2, σ1]
    split_ifs
    · rfl
    · exact (isCornerB_flip_iff _).1
    · exact (isCornerB_flip_iff _).2.1
    · dsimp only [flipCol, flipFin, Equiv.coe_fn_mk]; rw [(isCornerB_flip_iff _).2.1]; dsimp only [flipRow, flipFin, Equiv.coe_fn_mk]; exact (isCornerB_flip_iff _).1
  · intro k; dsimp only [q', σ, Equiv.trans_apply, σ2, σ1]
    split_ifs
    · rfl
    · exact hcadj_fr _
    · exact hcadj_fc _
    · rw [hcadj_fc, hcadj_fr]

private theorem forb_of_single {n lblIdx : Nat} {forbMs : List Nat} {mask : Nat}
    (hzeros : (List.range (n * n)).all (fun j => j == lblIdx || nthD forbMs j 0 == 0) = true)
    (hmask : nthD forbMs lblIdx 0 = mask)
    (q : Fin (n * n) ≃ Fin n × Fin n)
    (hlbl : ∀ h : lblIdx < n * n, mask.testBit (n * (q ⟨lblIdx, h⟩).1.val + (q ⟨lblIdx, h⟩).2.val) = false) :
    ∀ i : Fin (n * n), (nthD forbMs i.val 0).testBit (n * (q i).1.val + (q i).2.val) = false := by
  intro i
  by_cases hi : i.val = lblIdx
  · have heq : i = ⟨lblIdx, hi ▸ i.isLt⟩ := Fin.ext hi
    rw [heq, hmask]
    exact hlbl (hi ▸ i.isLt)
  · have hall := List.all_eq_true.mp hzeros i.val (List.mem_range.mpr i.isLt)
    have hneb : (i.val == lblIdx) = false := beq_false_of_ne hi
    rw [hneb, Bool.false_or] at hall
    have h0 : nthD forbMs i.val 0 = 0 := eq_of_beq hall
    rw [h0, Nat.zero_testBit]

private theorem hpins_single_zero {n p0 : Nat} (hp0 : p0 < n * n)
    {q : Fin (n * n) ≃ Fin n × Fin n}
    (hq : q ⟨p0, hp0⟩ = (⟨0, by nlinarith⟩, ⟨0, by nlinarith⟩)) :
    ∀ p ∈ [(p0, 0)], ∃ h : p.1 < n * n, n * (q ⟨p.1, h⟩).1.val + (q ⟨p.1, h⟩).2.val = p.2 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact ⟨hp0, by rw [hq]; simp⟩



set_option maxHeartbeats 1200000 in
private theorem hall_of_val_bound (n T : ℕ)
    (x : {i : Fin (n*n) // ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))} → Fin n × Fin n)
    (hx : Function.Injective x)
    (hbound : ∀ q : Fin (n*n) ≃ Fin n × Fin n,
      (∀ i : {i : Fin (n*n) // ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))}, q i.val = x i) →
      OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) ≤ T) :
    let I := Fin (n*n)
    let S := Fin n × Fin n
    let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
    let Wg (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
    let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
    let R := {s // s ∉ Set.range x}
    let P := {i // ¬C i}
    let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ n*n/2
    let X (s : S) : ℤ := s.1.val
    let Y (s : S) : ℤ := s.2.val
    let a (i : Subtype A) (j : Subtype C) := Wg i.val.val j.val - 1
    let w (i : Subtype A) (s : R) :=
      (∑ j, a i j) * ((X s.val)^2 + (Y s.val)^2) -
      2 * (∑ j, a i j * X (x j)) * X s.val -
      2 * (∑ j, a i j * Y (x j)) * Y s.val
    let b (i : Subtype A) := ∑ j, a i j * ((X (x j))^2 + (Y (x j))^2)
    ∃ (L : Subtype A → Finset R) (u : Subtype A → ℤ) (v : R → ℤ),
      (∀ i, (L i).card = Fintype.card (Subtype A) ∧
        ∀ s, s ∉ L i → ∀ t ∈ L i, w i s ≤ w i t) ∧
      (∀ i, ∀ s ∈ L i, w i s ≤ u i + v s) ∧ (∀ s, 0 ≤ v s) ∧
      (∑ s, ∑ t, D s t) +
      (∑ i : {i // C i}, ∑ j : {j // C j}, (Wg i.val j.val - 1) * D (x i) (x j)) +
      2 * ((∑ i, b i) + (∑ i, u i) + ∑ s, v s) < 2*((T:ℤ)+1) := by
  let I := Fin (n*n)
  let S := Fin n × Fin n
  let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
  let Wg (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
  let R := {s // s ∉ Set.range x}
  let P := {i // ¬C i}
  let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ n*n/2
  let X (s : S) : ℤ := s.1.val
  let Y (s : S) : ℤ := s.2.val
  let a (i : Subtype A) (j : Subtype C) := Wg i.val.val j.val - 1
  let w (i : Subtype A) (s : R) :=
    (∑ j, a i j) * ((X s.val)^2 + (Y s.val)^2) -
    2 * (∑ j, a i j * X (x j)) * X s.val -
    2 * (∑ j, a i j * Y (x j)) * Y s.val
  let b (i : Subtype A) := ∑ j, a i j * ((X (x j))^2 + (Y (x j))^2)
  have e : Nonempty (P ≃ R) := by
    have h := Fintype.card_congr (Equiv.ofInjective x hx)
    have size : Fintype.card I = Fintype.card S := Fintype.card_congr
      (finProdFinEquiv (m:=n) (n:=n)).symm
    refine ⟨Fintype.equivOfCardEq ?_⟩
    unfold P R
    rw [Fintype.card_subtype_compl C,Fintype.card_subtype_compl (fun j => j ∈ Set.range x)]
    exact congrArg₂ Nat.sub size h
  let gain (i : P) (s : R) := ∑ j : Subtype C, (Wg i.val j.val - 1) * D s.val (x j)
  have free : ∀ i, ¬A i → ∀ j, gain i j = 0 := by
    intro i hi j
    apply sum_eq_zero
    intro k _
    have ne : i.val ≠ k.val := fun h => i.property (h.symm ▸ k.property)
    have one : Wg i.val k.val = 1 := by
      rcases not_not.mp i.property with u|p
      · simp [Wg,u]
      have low := OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1.common _ _ ne
      have h := (p.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ (k.val.val+1))).resolve_right
        (by intro eq; exact hi ⟨p.one_lt,eq ▸ low⟩)
      unfold Wg; rw [h]; rfl
    rw [one,sub_self,zero_mul]
  have moment (i : Subtype A) (s : R) : gain i.val s = w i s + b i :=
    OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1.single_row (a i) (fun j => X (x j)) (fun j => Y (x j)) (X s.val) (Y s.val)
  obtain ⟨equiv⟩ := e
  apply (OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1.short_iff A gain equiv free w b moment
    ((∑ s, ∑ t, D s t) + (∑ i : Subtype C, ∑ j : Subtype C,
      (Wg i.val j.val - 1) * D (x i) (x j))) (2*((T:ℤ)+1))).mp
  obtain ⟨u, v, f, feas, eqf⟩ := OMA.R_oeis_a261177_R1_H1_R1_H4_R2.prices equiv gain
  let q : I ≃ S := (Equiv.sumCompl C).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective x hx) f).trans (Equiv.sumCompl (fun s => s ∈ Set.range x)))
  have qc (i : Subtype C) : q i.val = x i := by
    rw [show i.val = Equiv.sumCompl C (.inl i) from rfl]
    unfold q; rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  have qp (i : P) : q i.val = (f i).val := by
    rw [show i.val = Equiv.sumCompl C (.inr i) from rfl]
    unfold q; rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  have hval := hbound q qc
  let σ : Equiv.Perm S := q.symm.trans finProdFinEquiv.symm
  have hfn : (fun s : S => (finProdFinEquiv (σ s)).val + 1) = (fun s : S => (q.symm s).val + 1) := by
    funext s; simp [σ]
  have hval' : OMA.S_oeis_a261177.val n (fun s => (finProdFinEquiv (σ s)).val + 1) ≤ T := by
    rwa [hfn]
  have hsum := (OMA.R_oeis_a261177_R1_H1_R1_H4_R2.undo n T σ).mp hval'
  have qeq : finProdFinEquiv.symm.trans σ.symm = q := by
    apply Equiv.ext; intro i; change q (finProdFinEquiv (finProdFinEquiv.symm i)) = q i
    rw [Equiv.apply_symm_apply]
  change (∑ i, ∑ j, Wg i j * D ((finProdFinEquiv.symm.trans σ.symm) i) ((finProdFinEquiv.symm.trans σ.symm) j)) < _ at hsum
  rw [qeq] at hsum
  have ind : ∀ i j : I, ¬C i → ¬C j → i ≠ j → Wg i j = 1 := by
    intro i j ha hb ij
    rcases not_not.mp ha with ha|ha
    · simp [Wg, ha]
    rcases not_not.mp hb with hb|hb
    · simp [Wg, hb]
    have ne : i.val + 1 ≠ j.val + 1 := fun u => ij (Fin.ext (Nat.succ.inj u))
    have w1 : Nat.gcd (i.val + 1) (j.val + 1) = 1 := (Nat.coprime_primes ha hb).mpr ne
    simp [Wg, w1]
  rw [OMA.R_oeis_a261177_R1_H1_R1_H4_R2.expandPairs C Wg D q
    (fun i j => by unfold Wg; rw [Nat.gcd_comm])
    (fun s t => by unfold D; ring) (fun s => by simp [D]) ind] at hsum
  refine ⟨u, v, feas, ?_⟩
  rw [eqf]
  simp only [qc, qp] at hsum
  exact hsum


private def c0_n : Nat := 13
private def c0_target : Nat := 3216080
private def c0_sc : Int := 1
set_option maxRecDepth 200000 in
private def shared_phiL : List Int := [0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8,20,12,18,12,28,8,30,16,20,16,24,12,36,18,24,16,40,12,42,20,24,22,46,16,42,20,32,24,52,18,40,24,36,28,58,16,60,30,36,32,48,20,66,32,44,24,70,24,72,36,40,36,60,24,78,32,54,40,82,24]
set_option maxRecDepth 200000 in
private def shared_wL : List Int := [169,253,281,337,301,421,313,421,389,449,319,561,325,469,501,501,313,583,313,597,521,473,323,701,421,481,497,625,309,745,319,581,531,461,541,771,313,469,533,745,329,781,295,617,681,473,307,829,439,629,521,637,325,745,571,781,497,449,285,981,289,463,701,645,553,781,301,609,523,809,309,959,313,469,701,625,583,793,325,889,605,493,333,1041,445,379,421,701,169,979,469,557,431,391,445,909,169,595,639,777,169,725,169,721,837,409,169,933,169,789,425,861,169,709,455,533,641,369,457,1185,319,373,441,547,421,1015,169,645,407,773,169,981,457,385,789,693,169,729,169,1029,419,393,475,1087,441,397,647,553,169,1005,169,709,629,809,451,1005,169,409,437,969,467,853,169,577,871,417,169,1253,325]
private def c0_pins : List (Nat × Nat) := []
set_option maxRecDepth 200000 in
private def c0_rows : List Int := [(-3504),(-1824),(-1264),624,(-864),5776,(-480),5776,3616,8075,(-240),20611,0,10075,13403,13403,(-480),23611,(-30287),24331,13944,4852,(-27728),39026,(-5237),6390,9463,29083,(-31297),44324,(-28751),22040,15261,2582,17108,47664,(-30341),2344,15652,42237,(-26252),48740,(-34801),26208,34882,4136,(-31793),51985,(-1533),27892,14334,28428,(-27158),43681,19917,47294,8462,(-10),(-21618),64359,(-21115),2517,35653,31462,18699,47714,(-18915),25958,13136,46641,(-17587),63178,(-17275),3627,34301,27897,22171,48101,(-15547),57859,22082,8114,(-14555),56538,7675,(-14736),(-5215),38504,(-3504),64130,10075,19009,(-3339),(-12048),(-427),57977,(-3504),23976,30779,45372,(-3504),42272,(-3504),40640,53517,(-7845),(-3504),53834,(-3504),48422,(-4224),54833,(-3504),39349,1454,15454,31156,(-7435),8875,58007,(-240),(-6867),(-1105),17414,(-5237),65148,(-3504),31082,(-8352),47020,(-3504),64265,1830,1992,48593,37410,(-3504),42127,(-3504),64739,(-5664),3256,10699,64734,(-1186),3408,31447,18465,(-3504),65100,(-3504),39071,29619,50540,701,65685,(-3504),4256,(-1877),63191,3891,53566,(-3504),21067,56252,4672,(-3504),(-85305),0]
set_option maxRecDepth 200000 in
private def c0_cols : List Int := [186732,142964,107700,85257,70593,62853,60452,62853,70593,85257,107716,142507,186889,142499,101021,73240,55677,44713,38701,36825,38701,44713,55677,73245,101037,142496,107692,73240,51189,36825,27925,22852,21280,22852,27925,36825,51189,73240,107754,85257,55677,36825,24536,16900,13000,11748,13000,16900,24536,36825,55677,85277,70600,44713,27925,16900,10496,6884,6208,6884,10496,16900,27925,44713,70600,62852,38701,22852,13000,6884,4856,4180,4856,6884,13000,22852,38701,62851,60454,36825,21281,11748,6208,4180,3504,4180,6208,11748,21280,36825,60451,62854,38701,22852,13000,6884,4856,4180,4856,6884,13000,22852,38701,62853,70602,44713,27925,16900,10496,6884,6208,6884,10496,16900,27925,44713,70602,85257,55677,36825,24536,16900,13000,11748,13000,16900,24536,36825,55677,85271,107720,73241,51189,36825,27925,22852,21280,22852,27925,36825,51189,73241,107766,142536,101076,73241,55678,44720,38701,36825,38701,44720,55678,73246,101091,142532,186836,142582,107752,85270,70601,62861,60459,62861,70601,85259,107754,142538,186993]
set_option maxRecDepth 200000 in
private def c0_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,748288838313422294120286615004381512898481147101057,0]
set_option maxRecDepth 200000 in
private def c0_menus : List (List (Nat × Nat)) := [
  [],[],[],[],[],[],[],[],[],[],[],[(0,0)],[],[],[],[],[],[],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(0,1),(6,0)],[(7,0)],[(8,0)],[(9,0)],[(10,0)],[(11,0)],[(12,0)],[(13,0)],[(14,0)],[(15,0)],[(16,0)],[(17,0)],[(0,2),(18,0)],[(19,0)],[(1,1),(20,0)],[(21,0)],[(2,1),(22,0)],[(23,0)],[(3,1),(24,0)],[(25,0)],[(4,1),(26,0)],[(27,0)],[(5,1),(28,0)],[(29,0)],[(0,3),(6,1),(30,0)],[(31,0)],[(7,1),(32,0)],[(33,0)],[(8,1),(34,0)],[(35,0)],[(9,1),(36,0)],[(37,0)],[(10,1),(38,0)],[(1,2),(39,0)],[(11,1),(40,0)],[(41,0)],[(0,4),(2,2),(12,1),(42,0)],[(43,0)],[(13,1),(44,0)],[(3,2),(45,0)],[(14,1),(46,0)],[(47,0)],[(4,2),(15,1),(48,0)],[(49,0)],[(16,1),(50,0)],[(5,2),(51,0)],[(17,1),(52,0)],[(53,0)],[(0,5),(6,2),(18,1),(54,0)],[(55,0)],[(19,1),(56,0)],[(7,2),(57,0)],[(1,3),(20,1),(58,0)],[(59,0)],[(8,2),(21,1),(60,0)],[(61,0)],[(2,3),(22,1),(62,0)],[(9,2),(63,0)],[(23,1),(64,0)],[(65,0)],[(0,6),(3,3),(10,2),(24,1),(66,0)],[],[(25,1)],[(11,2)],[(4,3),(26,1)],[],[(12,2),(27,1)],[],[(5,3),(28,1)],[(13,2)],[(29,1)],[(1,4)],[(0,7),(6,3),(14,2),(30,1)],[],[(31,1)],[(15,2)],[(2,4),(7,3),(32,1)],[],[(16,2),(33,1)],[],[(8,3),(34,1)],[(3,4),(17,2)],[(35,1)],[],[(0,8),(9,3),(18,2),(36,1)],[],[(4,4),(37,1)],[(19,2)],[(10,3),(38,1)],[],[(1,5),(20,2),(39,1)],[(5,4)],[(11,3),(40,1)],[(21,2)],[(41,1)],[],[(0,9),(2,5),(6,4),(12,3),(22,2),(42,1)],[],[(43,1)],[(23,2)],[(13,3),(44,1)],[(7,4)],[(3,5),(24,2),(45,1)],[],[(14,3),(46,1)],[(25,2)],[(8,4),(47,1)],[],[(0,10),(4,5),(15,3),(26,2),(48,1)],[(1,6)],[(49,1)],[(9,4),(27,2)],[(16,3),(50,1)],[],[(5,5),(28,2),(51,1)],[],[(2,6),(10,4),(17,3),(52,1)],[(29,2)],[(53,1)],[],[(0,11),(6,5),(18,3),(30,2),(54,1)],[(11,4)],[(55,1)],[(3,6),(31,2)],[(19,3),(56,1)],[],[(7,5),(12,4),(32,2),(57,1)],[],[(1,7),(20,3),(58,1)],[(33,2)],[(4,6),(59,1)],[(13,4)],[(0,12),(8,5),(21,3),(34,2),(60,1)],[],[(61,1)],[(35,2)],[(2,7),(14,4),(22,3),(62,1)],[(5,6)],[(9,5),(36,2),(63,1)],[],[(23,3),(64,1)],[(15,4),(37,2)],[(65,1)],[],[(0,13),(3,7),(6,6),(10,5),(24,3),(38,2),(66,1)],[]
]
set_option maxRecDepth 200000 in
private def c0_bands : List Band1 := [
  { d := 12,rate := 4,bX := (-168),bY := (-168),free := [11,23,35,47,59,71,83,95,107,119,131,143,155,167],frozen := [],rX := [[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24]],rY := [[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24]],pX := [[0],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,258,260,262,264],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,258,260,262,264,266,268,270,272,274,276,278,280,282,284,286,288],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,258,260,262,264,266,268,270,272,274,276,278,280,282,284,286,288,290,292,294,296,298,300,302,304,306,308,310,312],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,258,260,262,264,266,268,270,272,274,276,278,280,282,284,286,288,290,292,294,296,298,300,302,304,306,308,310,312,314,316,318,320,322,324,326,328,330,332,334,336]],pY := [[0],[0,2,4,6,8,10,12,14,16,18,20,22,24],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,258,260,262,264],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,258,260,262,264,266,268,270,272,274,276,278,280,282,284,286,288],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,258,260,262,264,266,268,270,272,274,276,278,280,282,284,286,288,290,292,294,296,298,300,302,304,306,308,310,312],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,258,260,262,264,266,268,270,272,274,276,278,280,282,284,286,288,290,292,294,296,298,300,302,304,306,308,310,312,314,316,318,320,322,324,326,328,330,332,334,336]],mX := 168,mY := 168 },{ d := 19,rate := 18,bX := (-96),bY := (-96),free := [18,37,56,75,94,113,132,151],frozen := [],rX := [[6,9861,14138,14906,14906,14906,14906,14906,14906,14906,14138,9861,0],[0,2985,2985,2985,2985,2985,2985,2985,2985,2985,2985,2985,1363],[0,1622,1622,1622,1622,1526,1270,1526,1622,1622,1622,1622,1],[530,530,501,420,419,530,0,530,419,420,501,530,530],[6,4053,4053,4053,4053,3957,4053,3957,4053,4053,4053,4053,0],[901,901,901,292,901,292,0,290,899,292,901,901,901],[7,3525,3525,3525,3285,3477,3525,3477,3285,3525,3525,3525,0],[549,549,549,0,549,549,477,477,549,3,549,549,549]],rY := [[0,9856,14133,14902,14902,14902,14902,14902,14902,14902,14134,9856,3],[0,2986,2986,2986,2986,2986,2986,2986,2986,2986,2986,2986,3],[0,1616,1616,1616,1616,1527,1271,1527,1616,1616,1616,1616,2],[434,434,400,319,332,434,0,434,332,325,400,434,434],[0,4049,4049,4049,4049,3953,4049,3953,4049,4049,4049,4049,3],[908,908,908,286,908,290,0,290,908,292,903,908,908],[0,3520,3520,3520,3280,3472,3520,3472,3280,3520,3520,3520,2],[556,556,556,0,556,340,268,340,556,7,556,556,556]],pX := [[0],[6,9861,14138,14906,14906,14906,14906,14906,14906,14906,14138,9861,0],[6,9861,14138,17123,17891,17891,17891,17891,17891,17891,17891,17891,17891,17891,17891,17891,17891,17891,17891,17891,17891,17123,15501,11224,1363],[6,9861,14138,17123,18745,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,19513,18745,17124,15502,11225,1364],[536,10391,14668,17653,19275,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,20043,19275,17654,16032,11755,1894],[542,10397,14674,18721,21706,23328,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,24096,23328,21707,20085,16032,11755,1894],[1443,11298,15575,19622,22607,24229,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24997,24229,22608,20986,16933,12656,2795],[1450,11305,15582,19629,23147,26132,27754,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,28522,27754,26133,24511,20986,16933,12656,2795],[1999,11854,16131,20178,23696,26681,28303,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,29071,28303,26682,25060,21535,17482,13205,3344]],pY := [[0],[0,9856,14133,14902,14902,14902,14902,14902,14902,14902,14134,9856,3],[0,9856,14133,17119,17888,17888,17888,17888,17888,17888,17888,17888,17888,17888,17888,17888,17888,17888,17888,17888,17888,17120,14137,9859,6],[0,9856,14133,17119,18735,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,19504,18736,17122,14139,9861,8],[434,10290,14567,17553,19169,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19938,19170,17556,14573,10295,442],[434,10290,14567,18616,21602,23218,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23987,23219,21605,18622,14576,10298,445],[1342,11198,15475,19524,22510,24126,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24895,24127,22513,19530,15484,11206,1353],[1342,11198,15475,19524,23044,26030,27646,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,28415,27647,26033,23050,19532,15486,11208,1355],[1898,11754,16031,20080,23600,26586,28202,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28971,28203,26589,23606,20088,16042,11764,1911]],mX := 29071,mY := 28971 },{ d := 20,rate := 8,bX := (-96),bY := (-96),free := [19,39,59,79,99,119,139,159],frozen := [],rX := [[597,596,584,597,2,587,597,585,0,597,589,596,590],[1823,1910,1923,1911,1751,1911,0,449,1703,1891,1916,1923,1855],[14040,14040,13580,9655,5125,1671,0,1389,4628,9184,13595,14040,14040],[9058,8755,9058,6563,3799,1072,0,1090,3580,6662,9058,8748,9058],[2746,2746,2746,2746,2116,628,0,2714,2720,2746,2746,2746,2746],[41873,41393,28630,18885,10263,2515,0,2016,8548,17541,27840,35092,41873],[20355,20020,18246,12295,6631,1792,0,2146,6889,12465,18253,20003,20355],[14103,14103,14103,10040,5616,1860,0,1602,5608,10068,14097,14103,14103]],rY := [[587,587,312,588,0,577,589,576,0,588,312,587,590],[1903,1968,1969,1946,1755,1958,0,614,1786,1958,1970,1970,1885],[13608,13568,13091,9366,4960,1625,0,1601,4956,9355,13136,13611,13611],[9513,9504,9514,7012,3966,1218,0,1234,4077,7047,9515,9514,9514],[2742,2008,1986,2742,2085,627,0,627,2114,2744,2004,2024,2745],[42705,36457,29480,19356,10533,2739,0,2769,9373,18164,28521,35857,42708],[19302,18921,17699,12089,6706,2146,0,1186,5938,11525,17217,18953,19305],[13464,13465,13464,9561,5117,1346,0,1097,4857,9451,13454,13467,13467]],pX := [[0],[597,596,584,597,2,587,597,585,0,597,589,596,590],[2420,2507,2520,2519,2507,2520,2508,2510,2520,2508,2513,2520,2519,2519,2520,2503,2513,2520,2508,2513,2520,2512,2519,2513,2445],[16460,16547,16560,16560,16559,16560,16560,16550,16560,16560,16553,16560,16560,16560,16560,16560,16560,16560,16560,16560,16560,16560,16560,16560,16559,16560,16560,16553,16560,16560,16553,16560,16560,16559,16559,16553,16485],[25518,25605,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25618,25617,25617,25611,25543],[28264,28351,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28364,28363,28363,28357,28289],[70137,70224,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70237,70236,70236,70230,70162],[90492,90579,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90592,90591,90591,90585,90517],[104595,104682,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104695,104694,104694,104688,104620]],pY := [[0],[587,587,312,588,0,577,589,576,0,588,312,587,590],[2490,2555,2556,2556,2556,2557,2545,2557,2558,2545,2557,2557,2557,2558,2559,2547,2559,2559,2546,2558,2558,2557,2560,2560,2475],[16098,16163,16164,16164,16164,16165,16153,16165,16166,16153,16165,16165,16166,16167,16167,16167,16168,16168,16168,16169,16169,16168,16168,16168,16169,16170,16170,16170,16170,16170,16169,16169,16169,16171,16171,16171,16086],[25611,25676,25677,25677,25678,25678,25678,25679,25679,25679,25680,25678,25679,25680,25680,25681,25681,25681,25682,25682,25682,25683,25683,25682,25682,25683,25683,25684,25684,25684,25684,25684,25683,25684,25684,25685,25685,25685,25685,25685,25684,25684,25684,25686,25686,25686,25685,25685,25600],[28353,28418,28419,28419,28420,28420,28420,28421,28421,28421,28422,28421,28421,28422,28422,28423,28423,28423,28424,28424,28424,28425,28425,28424,28425,28425,28425,28426,28426,28426,28427,28427,28427,28428,28428,28427,28428,28428,28428,28429,28429,28429,28429,28429,28429,28429,28429,28430,28430,28430,28430,28430,28430,28430,28430,28431,28431,28431,28430,28430,28345],[71058,71123,71124,71124,71125,71125,71125,71126,71126,71126,71127,71126,71126,71127,71127,71128,71128,71128,71129,71129,71129,71130,71130,71129,71130,71130,71130,71131,71131,71131,71132,71132,71132,71133,71133,71132,71133,71133,71133,71134,71134,71134,71135,71135,71135,71136,71136,71135,71136,71136,71136,71137,71137,71137,71137,71137,71137,71137,71137,71138,71138,71138,71138,71138,71138,71138,71138,71139,71139,71139,71138,71138,71053],[90360,90425,90426,90426,90427,90427,90427,90428,90428,90428,90429,90428,90428,90429,90429,90430,90430,90430,90431,90431,90431,90432,90432,90431,90432,90432,90432,90433,90433,90433,90434,90434,90434,90435,90435,90434,90435,90435,90435,90436,90436,90436,90437,90437,90437,90438,90438,90437,90438,90438,90438,90439,90439,90439,90440,90440,90440,90441,90441,90440,90441,90441,90441,90442,90442,90442,90442,90442,90442,90442,90442,90443,90443,90443,90443,90443,90443,90443,90443,90444,90444,90444,90443,90443,90358],[103824,103889,103890,103891,103891,103892,103892,103892,103893,103893,103893,103894,103893,103893,103894,103894,103895,103895,103895,103896,103896,103896,103897,103897,103896,103897,103897,103897,103898,103898,103898,103899,103899,103899,103900,103900,103899,103900,103900,103900,103901,103901,103901,103902,103902,103902,103903,103903,103902,103903,103903,103903,103904,103904,103904,103905,103905,103905,103906,103906,103905,103906,103906,103906,103907,103907,103907,103907,103908,103908,103908,103908,103908,103908,103909,103909,103909,103909,103909,103909,103909,103909,103910,103910,103910,103910,103910,103910,103910,103910,103911,103911,103911,103911,103910,103910,103825]],mX := 104695,mY := 103902 },{ d := 21,rate := 12,bX := (-96),bY := (-96),free := [20,41,62,83,104,125,146,167],frozen := [],rX := [[7,882,697,473,879,639,627,639,879,473,697,875,0],[3014,3002,2685,2993,2167,877,0,570,2090,2994,2693,2990,2997],[2550,2572,2560,1705,1642,259,0,546,1642,1702,2551,2558,2540],[14525,14546,13578,8826,4382,952,0,2762,8279,15461,21572,24166,24721],[6280,6301,6234,5355,3243,1044,0,995,3241,5409,6253,6294,6282],[17613,17602,16786,11216,5957,1621,0,1832,6243,11504,16693,17595,17608],[533,521,527,0,517,530,515,528,517,0,526,514,527],[72410,69098,47685,26121,9107,0,1329,50090,47258,44522,41882,39338,36890]],rY := [[0,901,858,634,897,664,622,664,897,634,858,901,3],[2799,2757,2336,2566,1828,680,0,492,1993,2809,2486,2805,2762],[2546,2779,2798,1729,1653,260,0,547,1664,1739,2802,2792,2538],[15074,15094,13977,9006,4141,892,0,2398,7727,16205,20684,22998,23840],[6320,6339,6265,5401,3249,1042,0,1026,3249,5428,6273,6339,6289],[17345,17355,16539,10916,5581,1297,0,1947,6291,11447,16556,17355,17345],[514,515,521,1,516,524,476,524,515,0,514,514,514],[24096,26928,23897,18294,14488,18096,16128,13200,10368,7632,4992,2448,0]],pX := [[0],[7,882,697,473,879,639,627,639,879,473,697,875,0],[3021,3896,3884,3699,3893,3881,3641,3872,3893,3881,3876,3889,3877,3879,3868,3869,3876,3873,3629,3869,3876,3687,3865,3872,2997],[5571,6446,6468,6456,6444,6465,6453,6441,6444,6465,6453,6448,6461,6449,6451,6451,6441,6448,6445,6451,6441,6448,6447,6437,6444,6432,6427,6434,6431,6420,6427,6434,6416,6423,6430,6412,5537],[20096,20971,20993,21014,21002,20990,21011,20999,20987,21032,27143,29737,30612,31167,31189,31177,31165,31186,31174,31162,31165,31186,31174,31169,31182,31170,31172,31172,31162,31169,31166,31172,31162,31169,31168,31158,31165,31153,31148,31155,31152,31141,31148,31155,31137,31144,31151,31133,30258],[26376,27251,27273,27294,27315,27303,27291,27312,27300,27312,33423,36017,36892,37447,37469,37490,37478,37466,37487,37475,37463,37466,37487,37475,37470,37483,37471,37473,37480,37468,37470,37467,37480,37468,37470,37476,37464,37466,37466,37456,37463,37460,37466,37456,37463,37462,37452,37459,37447,37442,37449,37446,37435,37442,37449,37437,37438,37445,37433,37415,36540],[43989,44864,44886,44907,44928,44917,44905,44925,44914,44925,51036,53630,54505,55060,55082,55103,55092,55080,55100,55089,55077,55079,55100,55089,55083,55096,55085,55098,55093,55082,55095,55083,55093,55082,55095,55089,55078,55091,55079,55081,55088,55076,55079,55075,55088,55076,55078,55084,55072,55074,55074,55064,55071,55068,55074,55064,55071,55070,55060,55067,55055,55050,55057,55054,55043,55050,55057,55045,55046,55053,55041,55023,54148],[44522,45397,45419,45440,45461,45450,45455,45458,45447,45458,51569,54163,55038,55593,55615,55636,55625,55630,55633,55622,55633,55622,55633,55630,55627,55629,55618,55631,55626,55628,55628,55616,55628,55623,55628,55625,55622,55624,55619,55625,55621,55623,55622,55610,55621,55618,55622,55617,55605,55618,55614,55616,55615,55606,55614,55604,55615,55610,55605,55611,55600,55602,55601,55599,55600,55595,55601,55596,55598,55597,55587,55594,55583,55585,55584,55581,55583,55577,55584,55579,55573,55580,55568,55550,54675],[116932,117807,117829,117850,117871,117860,117865,117868,117857,117868,123979,126573,127448,128003,128025,128046,128035,128040,128043,128032,128043,128032,128043,128040,128037,128039,128028,128041,128036,128038,128038,128026,128038,128033,128038,128035,128032,128034,128029,128035,128031,128033,128032,128020,128031,128028,128032,128027,128015,128028,128024,128026,128025,128016,128024,128014,128025,128020,128015,128021,128010,128012,128011,128009,128010,128005,128011,128006,128008,128007,127997,128004,127993,127995,127994,127991,127993,127987,127994,127989,127983,127990,127978,127960,127085,123773,105669,105663,105670,105658,105640,104765,101933,99197,96557,94013,91565]],pY := [[0],[0,901,858,634,897,664,622,664,897,634,858,901,3],[2799,3700,3658,3615,3696,3654,3421,3463,3696,3654,3710,3700,3706,3706,3620,3702,3659,3706,3469,3702,3710,3663,3706,3663,2765],[5345,6246,6479,6498,6456,6475,6494,6452,6242,6475,6494,6502,6508,6498,6504,6504,6481,6500,6498,6504,6512,6502,6508,6508,6504,6504,6494,6508,6498,6504,6512,6502,6508,6498,6455,6201,5303],[20419,21320,21553,21573,21592,21550,21569,21588,21546,21550,26029,28343,29244,30086,30319,30338,30296,30315,30334,30292,30082,30315,30334,30342,30348,30338,30344,30344,30321,30340,30338,30344,30352,30342,30348,30348,30344,30344,30334,30348,30338,30344,30352,30342,30348,30338,30295,30041,29143],[26739,27640,27873,27893,27912,27931,27889,27908,27927,27885,32349,34663,35564,36406,36639,36658,36677,36635,36654,36673,36631,36635,36654,36673,36681,36687,36677,36683,36683,36673,36679,36677,36683,36691,36681,36687,36687,36683,36683,36673,36687,36677,36683,36691,36681,36687,36687,36683,36683,36673,36687,36677,36683,36691,36681,36687,36677,36634,36584,36330,35432],[44084,44985,45218,45238,45257,45276,45286,45253,45272,45282,49694,52008,52909,53751,53984,54003,54022,54032,53999,54018,54028,53986,53999,54018,54028,54036,54042,54032,54038,54038,54028,54034,54032,54038,54046,54036,54042,54042,54038,54038,54032,54042,54032,54038,54046,54036,54042,54042,54038,54038,54032,54042,54032,54038,54046,54036,54042,54042,54038,54038,54028,54042,54032,54038,54046,54036,54042,54032,54022,53979,53929,53675,52777],[44598,45499,45732,45752,45771,45790,45800,45801,45807,45796,50208,52522,53423,54265,54498,54517,54536,54546,54547,54553,54542,54548,54556,54546,54556,54552,54556,54557,54563,54553,54560,54566,54560,54566,54562,54562,54567,54557,54563,54570,54562,54570,54566,54566,54566,54562,54567,54557,54566,54570,54562,54570,54566,54566,54566,54562,54567,54557,54566,54570,54562,54570,54566,54566,54566,54562,54567,54557,54566,54570,54562,54570,54561,54566,54560,54560,54560,54556,54556,54546,54536,54493,54443,54189,53291],[68694,71526,72427,72660,72680,72699,72718,72728,72729,72735,74304,77136,79450,80351,81193,81426,81445,81464,81474,81475,81481,81470,81476,81484,81474,81484,81480,81484,81485,81491,81481,81488,81494,81488,81494,81490,81490,81495,81485,81491,81498,81490,81498,81494,81494,81494,81490,81495,81485,81494,81498,81490,81498,81494,81494,81494,81490,81495,81485,81494,81498,81490,81498,81494,81494,81494,81490,81495,81485,81494,81498,81490,81498,81489,81494,81488,81488,81488,81484,81484,81474,81464,81421,81371,81117,80219,77188,72539,72285,71387,69419,66491,63659,60923,58283,55739,53291]],mX := 128015,mY := 81485 },{ d := 22,rate := 10,bX := (-84),bY := (-84),free := [21,43,65,87,109,131,153],frozen := [],rX := [[7,2822,2810,2810,2486,2822,2806,2822,2502,2810,2810,2822,0],[675,309,0,339,241,665,675,663,238,356,368,368,675],[3512,3547,3187,3520,2314,638,0,705,2387,3548,3256,3548,3548],[904,892,702,57,904,325,0,322,904,72,716,899,904],[3136,2118,2313,3136,2192,634,0,638,2197,3136,2288,2123,3136],[13842,13842,13802,9765,5360,1574,0,1599,5379,9782,13802,13842,13842],[4002,4002,3979,4002,2315,596,0,594,2313,4002,3962,3962,4001]],rY := [[0,2817,2813,2813,2481,2817,2801,2817,2481,2813,2813,2817,3],[429,319,319,315,0,416,429,416,0,341,345,345,429],[3509,3509,3236,3509,2314,833,0,698,2290,3509,3225,3509,3509],[903,899,676,29,903,322,0,322,903,52,693,899,903],[3128,2781,3083,3136,2185,618,0,600,2174,3136,2941,2793,3136],[13999,13999,13999,9857,5464,1639,0,1439,5386,9845,13959,13999,13999],[4018,4018,3987,4018,2323,595,0,595,2323,4018,3978,4003,4005]],pX := [[0],[7,2822,2810,2810,2486,2822,2806,2822,2502,2810,2810,2822,0],[682,3497,3485,3485,3161,3497,3487,3497,3485,3485,3487,3497,3487,3497,3485,3485,3487,3497,3485,3497,3178,3485,3485,3497,675],[4194,7009,7044,7032,7032,7009,7044,7034,7044,7032,7045,7034,7045,7045,7045,7035,7045,7045,7045,7045,7045,7035,7045,7045,7045,7045,7045,7035,7045,7045,7045,7045,7045,7033,7045,7045,4223],[5098,7913,7948,7936,7936,7924,7948,7938,7948,7936,7949,7938,7949,7949,7949,7939,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7949,7944,7949,7949,5127],[8234,11049,11084,11072,11072,11084,11084,11074,11084,11084,11085,11084,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11085,11080,11085,11085,8263],[22076,24891,24926,24926,24914,24926,24926,24926,24926,24926,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,24927,22105],[26078,28893,28928,28928,28928,28928,28928,28928,28928,28928,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28929,28928,28928,28928,26106]],pY := [[0],[0,2817,2813,2813,2481,2817,2801,2817,2481,2813,2813,2817,3],[429,3246,3242,3242,3132,3246,3233,3246,3242,3242,3242,3246,3233,3246,3242,3242,3242,3246,3233,3246,3158,3242,3242,3246,432],[3938,6755,6755,6751,6755,6755,6755,6755,6755,6751,6755,6755,6755,6755,6755,6751,6755,6755,6755,6755,6755,6751,6755,6755,6755,6755,6755,6751,6755,6755,6755,6755,6755,6751,6755,6755,3941],[4841,7658,7658,7654,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7658,7654,7658,7658,4844],[7969,10786,10786,10782,10794,10794,10790,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10794,10790,10794,10794,7980],[21968,24785,24785,24785,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,24793,21979],[25986,28803,28803,28803,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28811,28798,28798,28798,25984]],mX := 28929,mY := 28811 },{ d := 23,rate := 22,bX := (-84),bY := (-84),free := [22,45,68,91,114,137,160],frozen := [],rX := [[7,9421,13339,13827,13803,13827,13787,13827,13803,13827,13339,9421,0],[6,2733,2709,2733,2709,2734,2719,2734,2710,2734,2710,2734,0],[0,970,946,642,970,530,660,530,970,642,946,970,0],[305,307,305,307,219,3,173,0,219,307,305,307,300],[6,3613,3613,3613,3413,3557,3613,3557,3413,3613,3613,3613,0],[811,761,753,470,811,252,0,251,811,472,753,761,811],[176,3080,3080,3080,2664,3072,3080,3072,2664,3080,3080,3080,0]],rY := [[0,9417,13333,13822,13798,13822,13782,13822,13798,13822,13334,9417,3],[0,2728,2704,2728,2704,2728,2721,2728,2383,2728,2704,2728,2],[0,962,938,617,962,529,662,529,962,641,938,962,2],[306,306,261,306,218,0,182,0,218,306,261,306,306],[0,3608,3608,3608,3408,3552,3608,3552,3408,3608,3608,3608,2],[1073,1073,1073,725,1073,329,0,329,1073,755,1073,1073,1073],[0,2904,2904,2904,2488,2896,2904,2896,2488,2904,2904,2904,0]],pX := [[0],[7,9421,13339,13827,13803,13827,13787,13827,13803,13827,13339,9421,0],[13,9427,13345,16072,16560,16536,16560,16536,16561,16546,16561,16546,16561,16546,16561,16546,16561,16537,16561,16537,16561,16073,13339,9421,0],[13,9427,13345,16072,17042,17530,17506,17530,17530,17531,17530,17531,17531,17531,17531,17531,17531,17531,17531,17531,17531,17531,17531,17531,17531,17531,17531,17531,17531,17531,17507,17531,17043,16073,13339,9421,0],[318,9732,13650,16377,17347,17835,17837,17835,17837,17837,17838,17837,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17838,17836,17838,17831,17343,16373,13639,9721,300],[324,9738,13656,17263,19990,20960,21448,21450,21450,21450,21450,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21451,21444,20956,19986,17252,13639,9721,300],[1135,10549,14467,18074,20801,21771,22259,22261,22261,22261,22261,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22262,22255,21767,20797,18063,14450,10532,1111],[1311,10725,14643,18250,21154,23881,24851,25339,25341,25341,25341,25341,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25342,25335,24847,23877,21143,18063,14450,10532,1111]],pY := [[0],[0,9417,13333,13822,13798,13822,13782,13822,13798,13822,13334,9417,3],[0,9417,13333,16061,16550,16526,16550,16526,16550,16543,16550,16543,16550,16543,16550,16543,16550,16526,16550,16526,16550,16062,13336,9419,5],[0,9417,13333,16061,17023,17512,17488,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17512,17488,17512,17024,16064,13338,9421,7],[306,9723,13639,16367,17329,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17818,17330,16370,13644,9727,313],[306,9723,13639,17247,19975,20937,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,21426,20938,19978,17252,13646,9729,315],[1379,10796,14712,18320,21048,22010,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22499,22011,21051,18325,14719,10802,1388],[1379,10796,14712,18320,21224,23952,24914,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,25403,24915,23955,21229,18325,14719,10802,1388]],mX := 25342,mY := 25403 },{ d := 24,rate := 8,bX := (-84),bY := (-84),free := [23,47,71,95,119,143,167],frozen := [],rX := [[1460,1364,1268,437,1071,406,0,400,1060,424,1249,1341,1426],[4928,4755,4737,4454,2863,854,0,848,2852,4442,4708,4725,4896],[12468,12382,12282,8747,5275,1557,0,1187,4507,8368,12262,12353,12440],[10059,9959,9863,7340,4154,1174,0,1162,4132,7328,9834,9866,10021],[6430,0,5150,4478,4126,5400,5368,5400,5496,5656,5880,6104,6392],[26761,24376,20960,13786,7280,2127,0,1448,6789,13490,20932,24512,26723],[19200,16424,15360,13536,11776,10080,8448,6880,5376,3936,2560,1248,0]],rY := [[1460,1430,1334,436,1078,404,0,400,1069,429,1310,1407,1432],[4940,4844,4748,4464,2870,852,0,848,2861,4461,4728,4801,4846],[13211,12989,12994,9463,5504,1774,0,1410,4748,9081,12963,13036,13116],[10112,9890,9856,7359,4159,1177,0,1160,4129,7325,9824,9486,9954],[2048,1440,832,416,0,1152,1118,1152,1186,1282,1442,1666,1890],[26831,24406,21981,13817,7286,2124,0,1352,6701,13509,20951,24502,26673],[12992,14432,12800,11232,9728,3430,6912,5600,4352,3168,2048,992,0]],pX := [[0],[1460,1364,1268,437,1071,406,0,400,1060,424,1249,1341,1426],[6388,6292,6197,6101,6005,5826,5808,5525,5988,5902,6177,6269,6356,6260,6164,5880,5967,5502,5768,5785,5957,6049,6145,6237,6322],[18856,18770,18674,18579,18483,18387,18287,18190,18456,18370,18650,18741,18828,18738,18642,18546,18446,18349,18250,18341,18439,18531,18622,18709,18796,18704,18604,18320,18407,18121,18219,18311,18407,18499,18590,18677,18762],[28915,28829,28733,28638,28542,28446,28346,28250,28515,28429,28709,28800,28887,28797,28701,28605,28505,28409,28309,28400,28498,28590,28681,28768,28855,28763,28663,28567,28467,28370,28278,28370,28466,28558,28649,28736,28821,28725,28625,28341,28428,28145,28241,28333,28428,28520,28611,28698,28783],[35345,35259,35163,35068,34972,34876,34776,34680,34945,34859,35139,35230,35317,35227,35131,35035,34935,34839,34739,34830,34928,35020,35111,35198,35285,35193,35093,34997,34897,34801,34708,34800,34896,34988,35079,35166,35251,35155,35055,34959,34859,34762,34671,34763,34858,34950,35041,35128,35213,35117,35017,34733,34820,34537,34633,34725,34820,34912,35003,35090,35175],[62106,62020,61924,61829,61733,61637,61537,61441,61706,61620,61900,61991,62078,61988,61892,61796,61696,61600,61500,61591,61689,61781,61872,61959,62046,61954,61854,61758,61658,61562,61469,61561,61657,61749,61840,61927,62012,61916,61816,61720,61620,61524,61432,61524,61619,61711,61802,61889,61974,61878,61778,61682,61582,61485,61394,61486,61581,61673,61764,61851,61936,61840,61740,61456,61543,61260,61356,61448,61543,61635,61726,61813,61898],[81306,81220,81124,81029,80933,80837,80737,80641,80906,80820,81100,81191,81278,81188,81092,80996,80896,80800,80700,80791,80889,80981,81072,81159,81246,81154,81054,80958,80858,80762,80669,80761,80857,80949,81040,81127,81212,81116,81016,80920,80820,80724,80632,80724,80819,80911,81002,81089,81174,81078,80978,80882,80782,80685,80594,80686,80781,80873,80964,81051,81136,81040,80940,80656,80743,80460,80556,80648,80743,80835,80926,81013,81098,78322,77258,75434,73674,71978,70346,68778,67274,65834,64458,63146,61898]],pY := [[0],[1460,1430,1334,436,1078,404,0,400,1069,429,1310,1407,1432],[6400,6370,6274,6178,6082,5922,5826,5542,6009,5921,6250,6347,6372,6276,6180,5896,5924,5530,5797,5870,6038,6135,6208,6253,6278],[19611,19581,19485,19389,19293,19172,19076,18916,19220,19132,19461,19558,19583,19487,19391,19294,19198,19038,19008,19081,19249,19346,19419,19464,19489,19392,19296,19012,19040,18833,19001,19098,19171,19251,19324,19369,19394],[29723,29693,29597,29501,29405,29284,29188,29028,29332,29244,29573,29670,29695,29599,29503,29406,29310,29150,29120,29193,29361,29458,29531,29576,29601,29504,29408,29248,29152,28992,29113,29210,29283,29363,29436,29481,29506,29346,29250,28966,28994,28922,28995,29075,29148,29205,29278,29323,29348],[31771,31741,31645,31549,31453,31332,31236,31076,31380,31292,31621,31718,31743,31647,31551,31454,31358,31198,31168,31241,31409,31506,31579,31624,31649,31552,31456,31296,31200,31040,31161,31258,31331,31411,31484,31529,31554,31394,31298,31138,31042,30970,31043,31123,31196,31253,31326,31371,31396,31236,31140,30856,30884,30812,30885,30965,31038,31095,31168,31213,31238],[58602,58572,58476,58380,58284,58163,58067,57907,58211,58123,58452,58549,58574,58478,58382,58285,58189,58029,57999,58072,58240,58337,58410,58455,58480,58383,58287,58127,58031,57871,57992,58089,58162,58242,58315,58360,58385,58225,58129,57969,57873,57801,57874,57954,58027,58084,58157,58202,58227,58067,57971,57811,57715,57643,57716,57796,57869,57926,57999,58044,58069,57909,57813,57529,57557,57485,57558,57638,57711,57768,57841,57886,57911],[71594,73034,73004,72908,72812,72716,72595,72499,72339,72643,72555,72884,72981,73006,72910,72814,72717,72621,72461,72431,72504,72672,72769,72842,72887,72912,72815,72719,72559,72463,72303,72424,72521,72594,72674,72747,72792,72817,72657,72561,72401,72305,72233,72306,72386,72459,72516,72589,72634,72659,72499,72403,72243,72147,72075,72148,72228,72301,72358,72431,72476,72501,72341,72245,71961,71989,71917,71990,72070,72143,72200,72273,72318,72343,70711,69143,67639,64798,64823,63511,62263,61079,59959,58903,57911]],mX := 80692,mY := 72274 },{ d := 25,rate := 20,bX := (-72),bY := (-72),free := [24,49,74,99,124,149],frozen := [],rX := [[6,5109,5509,5509,5488,5509,5408,5509,5488,5509,5509,5109,0],[375,194,0,274,94,375,339,373,92,274,2,274,375],[3311,3311,3311,2190,2347,884,0,854,2317,2191,3311,3311,3311],[2088,2088,2088,2088,2088,2088,2088,0,1482,2088,2088,2088,2088],[7,5109,5509,5509,5488,5509,5408,5509,5488,5509,5509,5109,0],[13702,13702,13462,9277,4874,1351,0,1349,4844,9277,13462,13702,13702]],rY := [[0,5104,5504,5504,5483,5504,5403,5504,5483,5504,5504,5104,2],[684,201,8,259,412,684,650,684,412,259,0,193,684],[3312,3312,3312,2191,2355,883,0,903,2375,2211,3312,3312,3312],[22,22,22,0,22,22,22,22,22,22,22,22,22],[0,5104,5504,5504,5483,5504,5403,5504,5483,5504,5504,5104,3],[14198,14198,13958,9639,5109,1445,0,1346,4993,9555,13958,14198,14198]],pX := [[0],[6,5109,5509,5509,5488,5509,5408,5509,5488,5509,5509,5109,0],[381,5484,5884,5884,5863,5884,5783,5884,5884,5884,5884,5861,5884,5863,5884,5884,5882,5884,5783,5884,5863,5884,5884,5484,375],[3692,8795,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,9195,8795,3686],[5780,10883,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,11283,10883,5774],[5787,10890,15992,16392,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16792,16392,15992,10883,5774],[19489,24592,29694,30094,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30494,30094,29694,24585,19476]],pY := [[0],[0,5104,5504,5504,5483,5504,5403,5504,5483,5504,5504,5104,2],[684,5788,6188,6188,6167,6188,6087,6188,6188,6188,6188,6167,6188,6167,6188,6188,6188,6188,6087,6188,6167,6188,6188,5788,686],[3996,9100,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9500,9100,3998],[4018,9122,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9522,9122,4020],[4018,9122,14226,14626,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,15026,14626,14226,9125,4023],[18216,23320,28424,28824,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,29224,28824,28424,23323,18221]],mX := 30494,mY := 29224 },{ d := 26,rate := 12,bX := (-72),bY := (-72),free := [25,51,77,103,129,155],frozen := [],rX := [[7,2469,2423,2424,2229,2469,2421,2469,2238,2424,2423,2469,0],[700,505,0,206,495,699,651,697,497,209,8,513,699],[4292,4348,4136,4151,2628,812,0,815,2675,4199,4167,4348,4304],[1187,1141,771,663,1187,384,0,382,1187,665,773,1148,1187],[3105,3059,2868,3104,2219,500,0,498,2217,3104,2867,3056,3104],[14480,14480,14240,9780,5246,1412,0,1404,5233,9813,14240,14480,14479]],rY := [[0,2464,2462,2462,2224,2464,2416,2464,2224,2464,2463,2464,2],[656,417,0,87,454,655,605,655,452,86,400,399,639],[4593,4594,4440,4357,2930,1115,0,1119,2935,4389,4442,4594,4578],[1174,1171,786,623,1155,386,0,386,1174,648,783,1173,1174],[3119,3071,2880,3119,2227,499,0,499,2227,3119,2875,3070,3106],[14104,14103,13863,9394,4791,1333,0,1328,4781,9357,13863,14103,14102]],pX := [[0],[7,2469,2423,2424,2229,2469,2421,2469,2238,2424,2423,2469,0],[707,3169,3123,3124,2929,3169,3168,3169,3166,3124,3168,3169,3168,3168,3166,3123,3168,3168,3166,3168,2937,3123,3122,3168,699],[4999,7461,7517,7471,7472,7461,7517,7516,7517,7514,7472,7516,7517,7516,7516,7514,7517,7516,7517,7514,7516,7516,7517,7516,7516,7514,7471,7516,7516,7514,7516,7472,7471,7470,7516,7472,5003],[6186,8648,8704,8658,8659,8648,8704,8703,8704,8701,8704,8703,8704,8703,8704,8703,8704,8703,8704,8703,8704,8703,8704,8703,8704,8703,8704,8703,8704,8703,8704,8703,8703,8703,8704,8703,8703,8701,8703,8703,8703,8701,8703,8659,8658,8664,8703,8659,6190],[9291,11753,11809,11763,11764,11808,11809,11808,11809,11808,11809,11808,11809,11808,11809,11808,11809,11808,11809,11808,11809,11808,11809,11808,11809,11808,11809,11808,11809,11808,11809,11808,11808,11808,11809,11808,11808,11808,11808,11808,11808,11807,11808,11808,11807,11807,11808,11807,11807,11807,11807,11807,11807,11805,11807,11807,11763,11768,11807,11763,9294],[23771,26233,26289,26289,26244,26288,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26289,26288,26289,26289,26289,26288,26289,26288,26289,26288,26289,26288,26288,26288,26289,26288,26288,26288,26288,26288,26288,26287,26288,26288,26287,26287,26288,26287,26287,26287,26287,26287,26287,26286,26287,26287,26286,26248,26287,26286,26242,23773]],pY := [[0],[0,2464,2462,2462,2224,2464,2416,2464,2224,2464,2463,2464,2],[656,3120,3118,3118,2880,3120,3119,3120,3119,3120,3119,3120,3119,3103,3119,3118,3119,3118,3119,3103,2863,3103,3102,3103,641],[5249,7713,7714,7712,7712,7713,7714,7713,7714,7713,7714,7713,7714,7713,7712,7713,7714,7713,7714,7713,7714,7713,7714,7713,7697,7713,7712,7713,7712,7713,7697,7681,7697,7696,7697,7681,5219],[6423,8887,8888,8886,8886,8887,8888,8887,8888,8887,8888,8887,8888,8887,8888,8887,8888,8887,8888,8887,8888,8887,8888,8887,8888,8887,8888,8887,8888,8887,8888,8887,8888,8887,8888,8887,8886,8887,8886,8887,8886,8887,8871,8870,8871,8870,8871,8855,6393],[9542,12006,12007,12005,12006,12007,12007,12006,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12007,12006,12007,12006,12007,12006,12007,12006,12007,12006,12005,12006,12005,12006,12005,12006,11993,11992,11993,11989,11990,11977,11976,11977,11961,9499],[23646,26110,26111,26110,26110,26111,26111,26110,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26111,26110,26111,26110,26111,26110,26111,26110,26111,26110,26110,26110,26109,26110,26109,26110,26109,26110,26109,26110,26109,26108,26109,26108,26109,26108,26109,26108,26095,26096,26095,26093,26092,26079,26080,26079,26063,23601]],mX := 26288,mY := 26110 },{ d := 27,rate := 18,bX := (-72),bY := (-72),free := [26,53,80,107,134,161],frozen := [],rX := [[0,1759,1681,1729,1717,1766,1654,1767,1720,1732,1685,1764,0],[1445,1433,1482,1403,1483,527,0,506,1481,1397,1493,1446,1496],[1564,1612,1259,1613,827,668,0,608,834,1623,1319,1627,1579],[11406,10778,11409,8152,11389,1310,0,1275,4476,8184,11420,10759,11424],[2764,2423,2297,2816,2090,660,0,659,2090,2824,2299,2453,2782],[4127,4058,4130,3782,2406,724,0,722,2345,3782,4142,4073,4145]],rY := [[5,1765,1688,1736,1720,1767,1655,1766,1717,1732,1683,1759,0],[1439,1434,1481,1404,1482,506,0,498,1482,1392,1484,1441,1484],[1567,1614,1569,1617,837,668,0,617,839,1617,1573,1617,1573],[11435,11365,11435,8223,4502,1308,0,1281,4499,8215,11438,11366,11438],[2788,2715,2568,2833,2099,658,0,657,2096,2834,2551,2720,2791],[4154,4084,4152,3792,2403,722,0,722,2353,3796,4156,4084,4155]],pX := [[0],[0,1759,1681,1729,1717,1766,1654,1767,1720,1732,1685,1764,0],[1445,3204,3192,3241,3163,3242,3199,3248,3200,3249,3202,3252,3205,3255,3210,3259,3213,3262,3213,3263,3216,3257,3210,3260,1496],[3009,4768,4816,4805,4853,4806,4854,4812,4860,4813,4861,4816,4864,4819,4868,4823,4871,4826,4875,4827,4876,4829,4879,4833,4882,4837,4886,4840,4889,4841,4890,4843,4884,4837,4887,4839,3075],[14415,16174,16222,16211,16259,16214,16262,16218,16266,16221,16269,16222,16270,16225,16274,16229,16277,16232,16281,16236,16284,16237,16285,16240,16288,16243,16292,16247,16295,16250,16299,16251,16300,16253,16303,16257,16306,16261,16310,16264,16313,16265,16314,16267,16308,16261,16311,16263,14499],[17179,18938,18986,18975,19023,19038,19027,19075,19030,19078,19034,19082,19037,19085,19038,19086,19042,19090,19045,19093,19048,19097,19052,19100,19053,19101,19056,19105,19060,19108,19063,19111,19066,19115,19067,19116,19071,19119,19074,19123,19077,19126,19081,19129,19082,19130,19085,19134,19088,19137,19092,19138,19095,19132,19096,19135,19090,19043,19093,19045,17281],[21306,23065,23113,23102,23150,23165,23154,23202,23157,23205,23161,23209,23164,23212,23167,23215,23169,23217,23172,23220,23176,23224,23179,23227,23182,23230,23184,23232,23187,23235,23190,23239,23194,23242,23197,23245,23198,23247,23202,23250,23205,23253,23208,23257,23211,23260,23213,23261,23216,23265,23219,23268,23223,23271,23226,23274,23227,23276,23230,23279,23234,23282,23237,23283,23240,23277,23241,23280,23235,23188,23238,23190,21426]],pY := [[0],[5,1765,1688,1736,1720,1767,1655,1766,1717,1732,1683,1759,0],[1444,3204,3199,3246,3170,3247,3201,3248,3202,3249,3198,3249,3206,3249,3204,3251,3208,3251,3207,3250,3201,3243,3200,3243,1484],[3011,4771,4818,4813,4860,4816,4863,4816,4864,4818,4865,4819,4866,4820,4866,4823,4866,4822,4868,4825,4868,4824,4867,4823,4868,4825,4868,4825,4868,4824,4867,4823,4860,4817,4860,4816,3057],[14446,16206,16253,16248,16295,16251,16298,16251,16299,16253,16300,16254,16301,16255,16301,16258,16301,16258,16303,16260,16303,16260,16304,16259,16304,16261,16304,16261,16306,16263,16306,16263,16306,16262,16306,16263,16306,16263,16306,16263,16306,16262,16305,16261,16298,16255,16298,16254,14495],[17234,18994,19041,19036,19083,19086,19086,19128,19087,19131,19088,19132,19089,19133,19089,19134,19089,19134,19091,19134,19091,19136,19093,19136,19093,19137,19092,19137,19094,19137,19094,19139,19096,19139,19096,19139,19095,19140,19097,19140,19097,19140,19097,19140,19097,19140,19097,19140,19097,19140,19097,19139,19097,19132,19096,19132,19089,19046,19089,19045,17286],[21388,23148,23195,23190,23237,23240,23240,23282,23241,23285,23242,23286,23243,23287,23243,23288,23243,23288,23245,23288,23245,23290,23247,23290,23247,23291,23246,23291,23248,23291,23248,23293,23250,23293,23250,23293,23249,23294,23251,23294,23251,23295,23252,23295,23252,23295,23251,23296,23253,23296,23253,23296,23253,23296,23253,23296,23253,23296,23253,23296,23253,23295,23253,23294,23252,23288,23251,23287,23245,23201,23244,23200,21441]],mX := 23198,mY := 23249 },{ d := 28,rate := 12,bX := (-72),bY := (-72),free := [27,55,83,111,139,167],frozen := [],rX := [[291,173,29,64,55,304,213,302,53,64,0,173,342],[1670,1552,1696,2426,1963,628,0,626,1961,2433,2079,2319,2408],[235,117,261,117,0,248,806,756,1005,1562,1513,1762,2492],[5390,5708,6265,5306,3243,948,0,946,3241,5313,6253,6245,6293],[624,480,336,192,144,192,48,0,48,192,336,480,622],[21888,19536,17280,15120,13056,11088,9216,7440,5760,4176,2688,1296,0]],rY := [[262,214,5,67,97,274,175,275,35,68,0,177,263],[2347,2686,2638,2825,2162,626,0,626,1970,2660,2414,2660,2837],[1691,1643,1604,1565,1742,1703,1655,1841,1793,0,2320,2659,2837],[6363,6703,7042,5896,3634,1138,0,819,3122,5205,6337,6341,6914],[816,576,336,192,48,0,48,0,48,192,432,576,688],[15936,17712,15936,14160,12480,10800,9216,7440,5760,4176,2688,1296,0]],pX := [[0],[291,173,29,64,55,304,213,302,53,64,0,173,342],[1961,1843,1987,2717,2599,2455,2490,2481,2730,2724,2728,2610,2699,2581,2737,2768,2735,2712,2621,2710,2606,2775,2492,2661,2750],[2196,2078,2222,2952,2834,2978,2860,2717,2966,3523,3474,3723,4453,4335,4479,5209,5091,4947,4982,4973,5222,5216,5220,5102,5191,5073,5229,5260,5227,5204,5113,5202,5098,5267,4984,5153,5242],[7586,7904,8461,8343,8660,9217,9099,9243,9125,8982,9231,9788,9843,10161,10718,10600,10917,11474,11356,11212,11247,11238,11487,11481,11485,11462,11456,11502,11494,11525,11492,11469,11515,11509,11513,11532,11484,11513,11522,11553,11520,11497,11447,11520,11512,11560,11495,11487,11535],[8210,8528,9085,8967,9284,9841,9723,9867,9749,9606,9855,10412,10467,10785,11342,11224,11541,12098,11980,11836,11871,11862,12111,12105,12109,12086,12080,12126,12118,12149,12116,12093,12139,12133,12137,12156,12108,12137,12146,12177,12144,12147,12114,12144,12137,12184,12135,12154,12159,12135,12144,12175,12142,12119,12069,12142,12134,12182,12117,12109,12157],[30098,30416,30973,30855,31172,31729,31611,31755,31637,31494,31743,32300,32355,32673,33230,33112,33429,33986,33868,33724,33759,33750,33999,33993,33997,33974,33968,34014,34006,34037,34004,33981,34027,34021,34025,34044,33996,34025,34034,34065,34032,34035,34002,34032,34025,34072,34023,34042,34047,34023,34032,34063,34030,34007,33957,34030,34022,34070,34005,33997,34045,31693,29437,27277,25213,23245,21373,19597,17917,16333,14845,13453,12157]],pY := [[0],[262,214,5,67,97,274,175,275,35,68,0,177,263],[2609,2948,2900,3087,3039,2830,2960,2922,3099,3000,3100,2922,3099,3051,3002,3088,2935,3111,3012,3112,2872,2923,2837,3014,3100],[4300,4639,4591,4778,4730,4691,4652,4829,4790,4742,4929,5268,5607,5785,5746,5924,5876,5667,5797,5759,5936,5837,5937,5759,5936,5888,5839,5925,5772,5948,5849,5949,5709,5760,5674,5851,5937],[10663,11003,11342,11681,11633,11820,11772,11733,11694,11871,11832,11784,11971,12310,12649,12827,12788,12966,12918,12709,12839,12801,12978,12879,12979,12801,12978,12930,12881,12967,12814,12990,12891,12991,12851,12802,12850,12893,12979,12839,12686,12862,12763,12863,12623,12674,12588,12765,12851],[11479,11819,12158,12497,12449,12636,12588,12549,12510,12687,12648,12600,12787,13126,13465,13643,13604,13782,13734,13525,13655,13617,13794,13695,13795,13617,13794,13746,13697,13783,13630,13806,13707,13807,13667,13618,13667,13709,13795,13655,13569,13678,13579,13679,13579,13679,13539,13581,13667,13581,13667,13527,13438,13550,13451,13551,13311,13362,13341,13453,13539],[27415,29191,29531,29870,30209,30161,30348,30300,30261,30222,30399,30360,30312,30499,30838,31177,31355,31316,31494,31446,31237,31367,31329,31506,31407,31507,31329,31506,31458,31409,31495,31342,31518,31419,31519,31379,31330,31379,31421,31507,31367,31281,31390,31291,31391,31291,31391,31251,31293,31379,31293,31379,31239,31150,31262,31163,31263,31023,31074,31053,31165,31251,29475,27699,26019,24339,22755,20979,19299,17715,16227,14835,13539]],mX := 33996,mY := 31331 },{ d := 29,rate := 28,bX := (-60),bY := (-60),free := [28,57,86,115,144],frozen := [],rX := [[7,10038,14459,15339,15339,15323,15339,15323,15339,15339,14459,10038,0],[6,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,0],[6,5109,5498,5498,5477,5498,5386,5498,5477,5498,5498,5109,0],[7,742,742,517,742,470,397,470,742,517,742,735,0],[7,4229,4236,4171,4236,4124,4236,4124,4236,4171,4236,4229,0]],rY := [[0,10033,14454,15334,15350,15318,15334,15318,15350,15334,14454,10033,3],[0,3760,3760,3760,3760,3760,3760,3760,3760,3760,3760,3760,2],[0,5104,5494,5494,5472,5494,5382,5494,5472,5494,5494,5104,3],[0,392,392,175,392,127,392,127,392,175,392,392,3],[0,4225,4305,4232,4305,4193,4232,4120,4305,4232,4305,4225,3]],pX := [[0],[7,10038,14459,15339,15339,15323,15339,15323,15339,15339,14459,10038,0],[13,10044,14465,18224,19104,19104,19104,19104,19104,19104,19104,19104,19104,19104,19104,19104,19104,19104,19104,19104,19104,18224,14459,10038,0],[19,10050,15153,19574,23333,24213,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24602,24213,23333,19568,15147,10038,0],[26,10057,15160,19581,23340,24220,24955,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25344,25337,24948,24213,23333,19568,15147,10038,0],[33,10064,15167,19588,23810,27569,28449,29184,29573,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29580,29573,29566,29177,28442,27562,23797,19568,15147,10038,0]],pY := [[0],[0,10033,14454,15334,15350,15318,15334,15318,15350,15334,14454,10033,3],[0,10033,14454,18214,19094,19110,19110,19110,19110,19110,19110,19110,19110,19110,19110,19110,19110,19110,19110,19110,19094,18214,14456,10035,5],[0,10033,15137,19558,23318,24198,24588,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24604,24588,24198,23318,19560,15139,10038,8],[0,10033,15137,19558,23318,24198,24590,24980,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24996,24980,24591,24201,23321,19563,15142,10041,11],[0,10033,15137,19558,23783,27543,28423,28815,29205,29285,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29301,29285,29205,28816,28426,27546,23788,19566,15145,10044,14]],mX := 29580,mY := 29301 },{ d := 30,rate := 8,bX := (-60),bY := (-60),free := [29,59,89,119,149],frozen := [],rX := [[2505,2420,2260,2017,1774,582,0,580,1772,2017,2260,2420,2499],[1944,1785,1542,751,508,0,79,20,482,727,1511,1757,1917],[14316,14156,13993,10140,4872,1295,0,1271,4870,10138,13968,14123,14288],[832,608,448,288,128,32,0,32,128,261,420,580,804],[832,672,448,288,128,32,0,32,128,261,421,645,804]],rY := [[2503,2357,2197,2015,1788,579,0,598,1779,2020,2191,2357,2522],[1924,1753,1571,735,508,0,166,20,503,744,1537,1778,1944],[14544,14339,14213,10409,5137,1562,0,1541,5137,10417,14227,14398,14563],[843,555,331,171,128,32,0,32,128,288,453,638,862],[843,672,448,288,128,32,0,32,128,288,427,697,862]],pX := [[0],[2505,2420,2260,2017,1774,582,0,580,1772,2017,2260,2420,2499],[4449,4364,4205,4045,3802,3559,3316,2525,3716,3961,4204,4364,4443,4337,4177,3934,3691,2499,3283,3529,3774,4017,4177,4337,4416],[18765,18680,18521,18361,18201,18038,17795,17552,18032,18277,18520,18680,18759,18653,18493,18333,18170,17927,17684,17929,18172,18333,18493,18653,18732,18625,18465,18222,17979,17497,17742,17985,18145,18305,18465,18625,18704],[19597,19512,19353,19193,19033,18870,18765,18797,18893,19109,19352,19512,19591,19485,19325,19165,19005,18842,18759,18808,19004,19165,19325,19485,19564,19457,19297,19137,18974,18764,18732,18817,18977,19137,19297,19457,19536,19429,19269,19026,18832,18736,18704,18789,18949,19109,19269,19429,19508],[20429,20344,20185,20025,19865,19705,19597,19629,19725,19941,20184,20344,20423,20317,20157,19997,19837,19677,19591,19640,19836,19997,20157,20317,20396,20289,20129,19969,19809,19646,19564,19649,19810,19970,20130,20289,20368,20261,20101,19941,19778,19568,19536,19622,19782,19942,20102,20261,20340,20233,20073,19830,19636,19540,19508,19594,19754,19914,20074,20233,20312]],pY := [[0],[2503,2357,2197,2015,1788,579,0,598,1779,2020,2191,2357,2522],[4427,4281,4121,3950,3768,3586,3359,2523,3703,3944,4115,4281,4447,4301,4141,3959,3732,2523,3316,3557,3798,3969,4135,4301,4466],[18971,18825,18665,18494,18334,18163,17981,17799,18247,18488,18659,18825,18991,18845,18685,18514,18354,18172,17945,18171,18342,18513,18679,18845,19010,18864,18704,18522,18295,17784,18025,18196,18367,18533,18699,18864,19029],[19814,19668,19508,19337,19177,19006,18971,19003,19099,19331,19502,19668,19834,19688,19528,19357,19197,19025,18991,19023,19185,19356,19522,19688,19853,19707,19547,19376,19216,19042,19010,19042,19210,19376,19542,19707,19872,19726,19566,19384,19157,19061,19029,19061,19229,19395,19561,19726,19891],[20657,20511,20351,20180,20020,19849,19814,19846,19942,20174,20345,20511,20677,20531,20371,20200,20040,19869,19834,19866,20028,20199,20365,20531,20696,20550,20390,20219,20059,19888,19853,19885,20053,20219,20385,20550,20715,20569,20409,20238,20078,19904,19872,19907,20073,20239,20404,20569,20734,20588,20428,20246,20019,19923,19891,19926,20092,20258,20423,20588,20753]],mX := 19682,mY := 19931 },{ d := 31,rate := 30,bX := (-60),bY := (-60),free := [30,61,92,123,154],frozen := [],rX := [[6,9597,13658,14258,14258,14258,14234,14258,14258,14258,13658,9597,0],[7,3142,3182,3182,2846,3182,3182,3182,2846,3182,3182,3142,0],[7,4670,4950,4891,4950,4851,4950,4851,4950,4891,4950,4670,0],[146,426,426,314,354,2,236,0,354,314,426,419,139],[7,3789,3789,3789,3669,3717,3789,3717,3669,3789,3789,3789,0]],rY := [[0,9592,13653,14254,14206,14254,14230,14254,14206,14254,13654,9592,3],[0,3136,3176,3176,2840,3176,3176,3176,3176,3176,3176,3136,2],[0,4664,4944,4944,4944,4846,4944,4846,4944,4944,4944,4664,3],[144,427,427,322,355,0,237,0,355,322,427,427,147],[0,3785,3785,3785,3665,3713,3785,3713,3665,3785,3785,3785,3]],pX := [[0],[6,9597,13658,14258,14258,14258,14234,14258,14258,14258,13658,9597,0],[13,9604,13665,16800,17400,17440,17440,17440,17440,17440,17440,17440,17440,17440,17440,17440,17440,17440,17440,17440,17400,16800,13658,9597,0],[20,9611,14274,18335,21470,22070,22350,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22390,22350,22070,21470,18328,14267,9597,0],[166,9757,14420,18481,21616,22216,22496,22776,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22816,22809,22769,22489,22209,21609,18467,14406,9736,139],[173,9764,14427,18488,22270,25405,26005,26285,26565,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26605,26598,26558,26278,25998,25398,22256,18467,14406,9736,139]],pY := [[0],[0,9592,13653,14254,14206,14254,14230,14254,14206,14254,13654,9592,3],[0,9592,13653,16789,17390,17430,17430,17430,17430,17430,17430,17430,17430,17430,17430,17430,17430,17430,17430,17430,17390,16790,13656,9594,5],[0,9592,14256,18317,21453,22054,22334,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22374,22334,22054,21454,18320,14258,9597,8],[144,9736,14400,18461,21597,22198,22481,22761,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22801,22761,22481,22201,21601,18467,14405,9744,155],[144,9736,14400,18461,22246,25382,25983,26266,26546,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26586,26546,26266,25986,25386,22252,18470,14408,9747,158]],mX := 26605,mY := 26586 },{ d := 32,rate := 16,bX := (-60),bY := (-60),free := [31,63,95,127,159],frozen := [],rX := [[557,644,615,656,0,559,632,556,0,656,627,644,550],[439,410,421,52,416,427,375,433,427,0,369,427,444],[28,0,11,5,5,17,17,22,16,11,11,17,34],[694,666,677,51,671,683,382,688,682,0,625,683,700],[774,768,762,442,250,64,0,64,256,448,768,780,780]],rY := [[539,644,524,655,0,540,616,540,0,655,524,644,541],[389,362,369,0,380,385,335,396,401,26,389,385,424],[340,0,381,353,360,365,369,376,381,385,392,365,404],[705,678,626,0,696,701,406,712,717,26,646,701,740],[745,718,757,437,245,64,0,64,256,448,768,773,780]],pX := [[0],[557,644,615,656,0,559,632,556,0,656,627,644,550],[996,1083,1054,1095,1066,1077,1071,1072,1083,1095,1089,1083,1071,1088,1083,1100,1089,1083,1077,1071,1083,1100,1071,1088,994],[1024,1111,1083,1123,1095,1106,1100,1100,1112,1123,1117,1111,1106,1117,1112,1129,1117,1111,1106,1106,1117,1129,1123,1117,1111,1122,1117,1134,1123,1117,1111,1111,1117,1134,1105,1122,1028],[1718,1805,1777,1817,1789,1800,1794,1794,1806,1817,1811,1805,1800,1811,1806,1823,1811,1806,1800,1800,1812,1823,1817,1811,1806,1817,1812,1829,1817,1811,1806,1806,1817,1829,1823,1817,1811,1822,1817,1834,1823,1817,1811,1811,1817,1834,1805,1822,1728],[2492,2579,2573,2591,2585,2579,2568,2568,2580,2591,2585,2579,2585,2585,2597,2597,2591,2585,2574,2586,2597,2597,2591,2585,2591,2591,2603,2603,2597,2591,2580,2592,2603,2603,2597,2591,2597,2597,2609,2609,2602,2596,2586,2597,2609,2609,2603,2597,2602,2602,2614,2614,2603,2597,2591,2602,2614,2614,2602,2602,2508]],pY := [[0],[539,644,524,655,0,540,616,540,0,655,524,644,541],[928,1033,1006,1044,1017,1024,1029,1035,1040,1045,1051,1056,1029,1068,1040,1079,1051,1056,1040,1045,1040,1079,1029,1068,965],[1268,1373,1346,1414,1387,1425,1398,1405,1410,1416,1421,1426,1432,1437,1411,1449,1421,1460,1433,1439,1444,1449,1455,1460,1464,1472,1444,1483,1455,1460,1464,1471,1453,1483,1433,1472,1369],[1973,2078,2051,2119,2092,2130,2103,2110,2115,2121,2126,2131,2137,2142,2117,2154,2128,2165,2138,2145,2150,2156,2161,2166,2172,2177,2151,2189,2161,2200,2173,2179,2184,2189,2195,2200,2204,2212,2184,2223,2195,2200,2204,2211,2193,2223,2173,2212,2109],[2718,2823,2796,2864,2837,2876,2849,2887,2860,2867,2872,2878,2883,2888,2894,2899,2903,2911,2885,2922,2895,2902,2907,2913,2918,2923,2929,2934,2938,2946,2918,2957,2930,2936,2941,2946,2952,2957,2962,2969,2973,2980,2953,2959,2964,2969,2975,2980,2985,2992,2996,3003,2975,2980,2984,2991,2996,3003,2985,2992,2889]],mX := 2580,mY := 2918 },{ d := 33,rate := 20,bX := (-60),bY := (-60),free := [32,65,98,131,164],frozen := [],rX := [[6,805,773,444,788,476,750,474,788,444,777,798,0],[54,76,44,38,54,28,22,0,21,52,9,64,48],[482,450,329,0,380,461,305,460,380,3,332,453,480],[715,699,678,320,80,0,80,2,82,322,666,686,707],[6229,6174,6218,5091,3147,925,0,922,3145,5097,6202,6125,6205]],rY := [[0,834,746,480,818,469,746,469,818,480,746,834,2],[96,130,41,91,96,25,56,0,88,72,16,116,88],[489,454,333,4,390,461,306,460,387,0,323,448,482],[572,544,553,326,86,6,80,0,80,261,501,531,553],[6886,6608,6880,5759,3488,937,0,922,3474,5756,6873,6607,6867]],pX := [[0],[6,805,773,444,788,476,750,474,788,444,777,798,0],[60,859,881,849,843,864,833,827,842,864,857,853,874,853,836,852,836,840,798,852,850,841,862,846,48],[542,1341,1363,1331,1325,1346,1320,1342,1324,1346,1339,1335,1356,1339,1361,1334,1324,1344,1314,1334,1332,1344,1344,1333,1354,1333,1316,1332,1316,1322,1306,1332,1330,1321,1342,1326,528],[1257,2056,2078,2062,2041,2061,2045,2057,2041,2061,2054,2050,2071,2055,2076,2060,2039,2059,2043,2049,2047,2059,2059,2048,2069,2053,2068,2047,2031,2051,2021,2047,2045,2051,2057,2041,2061,2040,2023,2039,2023,2029,2018,2039,2037,2028,2049,2033,1235],[7486,8285,8307,8291,8296,8290,8274,8286,8270,8290,8283,8279,8300,8284,8305,8289,8294,8288,8272,8278,8276,8288,8288,8277,8298,8282,8297,8276,8286,8280,8250,8276,8274,8280,8286,8270,8290,8269,8279,8268,8252,8258,8247,8268,8266,8257,8278,8262,8267,8251,8228,8244,8228,8241,8239,8244,8251,8235,8254,8238,7440]],pY := [[0],[0,834,746,480,818,469,746,469,818,480,746,834,2],[96,930,964,876,925,948,859,909,914,948,906,930,964,922,925,934,906,890,834,934,906,862,950,922,90],[585,1419,1453,1418,1414,1437,1402,1425,1403,1437,1409,1419,1453,1418,1446,1423,1408,1430,1390,1424,1396,1430,1439,1412,1446,1404,1407,1416,1388,1410,1382,1416,1388,1398,1432,1404,572],[1157,1991,2025,1997,2006,2009,1981,1997,1975,2009,1981,1991,2025,1997,2018,1995,1999,2002,1974,1996,1968,2002,2011,1984,2018,1990,1999,1988,1961,1983,1955,1988,1961,1983,2004,1977,1999,1957,1960,1969,1941,1963,1947,1969,1941,1963,1985,1957,1125],[8043,8877,8911,8883,8905,8895,8886,8889,8861,8895,8867,8889,8911,8883,8905,8882,8898,8888,8879,8882,8854,8888,8898,8882,8904,8876,8898,8875,8879,8869,8841,8875,8884,8869,8891,8863,8885,8861,8879,8856,8840,8861,8834,8856,8877,8850,8872,8844,8866,8842,8827,8836,8820,8842,8814,8836,8858,8830,8852,8824,7992]],mX := 8250,mY := 8841 },{ d := 34,rate := 16,bX := (-48),bY := (-48),free := [33,67,101,135],frozen := [],rX := [[6,3349,3349,3349,3029,3317,3349,3317,3029,3349,3349,3349,0],[379,378,0,378,67,379,215,379,67,379,1,379,379],[1593,1593,1600,1263,1358,536,0,527,1356,1271,1600,1600,1600],[923,923,923,0,923,486,242,484,923,0,923,923,923]],rY := [[0,3344,3344,3344,3024,3312,3344,3312,3024,3344,3344,3344,2],[304,304,299,299,0,304,142,304,0,304,304,304,304],[1600,1601,1601,1263,1368,535,0,540,1374,1264,1601,1601,1601],[929,929,929,0,929,481,239,481,929,12,929,929,929]],pX := [[0],[6,3349,3349,3349,3029,3317,3349,3317,3029,3349,3349,3349,0],[385,3728,3728,3728,3727,3727,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,379],[1978,5321,5321,5328,5328,5328,5327,5327,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,5328,1979],[2901,6244,6244,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,6251,2902]],pY := [[0],[0,3344,3344,3344,3024,3312,3344,3312,3024,3344,3344,3344,2],[304,3648,3648,3648,3648,3643,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,306],[1904,5248,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,5249,1907],[2833,6177,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,6178,2836]],mX := 6251,mY := 6178 },{ d := 35,rate := 24,bX := (-48),bY := (-48),free := [34,69,104,139],frozen := [],rX := [[7,438,534,470,614,134,342,134,614,518,534,438,0],[4058,4171,3939,3626,2411,740,0,738,3995,3796,4075,4171,4075],[224,128,144,48,96,0,96,48,96,0,96,80,176],[1104,816,528,384,96,0,96,0,96,384,672,960,1056]],rY := [[0,321,417,353,497,100,337,100,497,397,417,321,3],[3919,4015,3759,3478,2256,3935,3919,0,1680,3490,3919,4015,3915],[191,95,111,15,96,0,96,15,96,0,96,79,175],[1456,1152,672,384,96,0,96,384,480,768,1056,1344,1440]],pX := [[0],[7,438,534,470,614,134,342,134,614,518,534,438,0],[4065,4496,4609,4705,4672,4785,4553,4513,4672,4785,4689,4705,4609,4705,4689,4785,4689,4513,4689,4785,4689,4705,4609,4513,4075],[4289,4720,4833,4929,4896,5009,4913,4929,4896,5009,4913,4929,4833,4929,4913,5009,4913,4961,4913,5009,4913,4961,4865,4881,4785,4881,4865,4961,4865,4881,4865,4961,4865,4881,4785,4689,4251],[5393,5824,5937,6033,6000,6113,6017,6033,6000,6113,6017,6033,5937,6033,6017,6113,6017,6065,6017,6113,6017,6065,5969,5985,5889,5985,5969,6065,5969,6017,5969,6065,5969,6017,5921,5937,5841,5937,5921,6017,5921,5937,5921,6017,5921,5937,5841,5745,5307]],pY := [[0],[0,321,417,353,497,100,337,100,497,397,417,321,3],[3919,4240,4336,4432,4416,4512,4256,4352,4416,4512,4416,4432,4336,4432,4416,4512,4412,4352,4416,4512,4412,4432,4336,4236,3918],[4110,4431,4527,4623,4607,4703,4607,4623,4607,4703,4607,4623,4527,4623,4607,4703,4607,4687,4607,4703,4607,4687,4591,4608,4512,4608,4591,4687,4587,4608,4591,4687,4587,4607,4511,4411,4093],[5566,5887,5983,6079,6063,6159,6063,6079,6063,6159,6063,6079,5983,6079,6063,6159,6063,6143,6063,6159,6063,6143,6047,6064,5968,6064,6047,6143,6047,6127,6047,6143,6047,6127,6031,6048,5952,6048,6031,6127,6027,6048,6031,6127,6027,6047,5951,5851,5533]],mX := 5889,mY := 5968 },{ d := 36,rate := 12,bX := (-48),bY := (-48),free := [35,71,107,143],frozen := [],rX := [[2906,2862,2885,2938,2192,687,0,680,2182,2930,2882,2843,2866],[1520,1476,1504,758,12,65,88,44,0,748,1496,1448,1480],[6927,6883,6911,6863,0,6846,6894,6876,6903,6855,6887,6839,6887],[956,768,528,288,144,96,48,0,48,192,336,576,912]],rY := [[2921,2654,2677,2952,2199,685,0,680,2189,2949,2653,2630,2873],[1035,1021,1041,288,21,77,319,52,0,266,1026,978,1021],[83,35,54,6,50,2,50,33,52,4,48,0,35],[1424,1136,0,752,608,560,512,560,608,656,800,1040,1376]],pX := [[0],[2906,2862,2885,2938,2192,687,0,680,2182,2930,2882,2843,2866],[4426,4382,4410,4458,4414,4442,3696,2950,3702,4450,4406,4434,4386,4434,4386,4418,3672,2931,3678,4426,4378,4410,4362,4323,4346],[11353,11309,11337,11385,11341,11369,11325,11353,11329,11377,11334,11361,11318,11361,11317,11345,11326,11353,11310,11353,11310,11337,11294,11321,11273,11321,11302,11329,11286,11313,11265,11313,11265,11297,11249,11210,11233],[12309,12265,12293,12341,12297,12325,12281,12309,12285,12333,12290,12317,12274,12317,12273,12301,12282,12309,12266,12309,12266,12293,12250,12277,12230,12277,12258,12285,12242,12269,12222,12269,12222,12253,12206,12233,12189,12233,12214,12241,12198,12225,12177,12225,12177,12209,12161,12122,12145]],pY := [[0],[2921,2654,2677,2952,2199,685,0,680,2189,2949,2653,2630,2873],[3956,3942,3962,3987,3973,3993,3240,2973,3224,3984,3970,3990,3942,3978,3930,3973,3220,2950,3215,3975,3927,3970,3899,3851,3894],[4039,4025,4045,4070,4056,4076,4028,4047,4023,4067,4053,4073,4026,4061,4021,4056,4020,4040,4023,4058,4018,4053,4006,4026,3978,4025,4008,4027,4003,4023,3975,4018,3970,4005,3942,3894,3929],[5463,5449,5469,5494,5480,5500,5452,5471,5447,5491,5477,5497,5450,5485,5445,5480,5444,5464,5447,5482,5442,5477,5430,5450,5402,5449,5432,5451,5427,5447,5399,5442,5394,5429,5382,5402,5354,5401,5384,5403,5379,5399,5351,5394,5346,5381,5318,5270,5305]],mX := 12230,mY := 5402 },{ d := 37,rate := 36,bX := (-48),bY := (-48),free := [36,73,110,147],frozen := [],rX := [[6,9861,14138,14906,14933,14960,14960,14960,14933,14906,14138,9861,0],[7,2854,2880,2854,2560,2800,2800,2800,2560,2854,2880,2854,0],[7,4933,5178,5152,5125,5098,4970,5098,5125,5152,5178,4933,0],[27,171,198,160,144,0,34,0,144,160,198,171,27]],rY := [[0,9856,14133,14901,14928,14955,14955,14955,14928,14901,14133,9856,2],[0,2848,2875,2848,2555,2795,2795,2795,2555,2848,2875,2848,0],[0,4929,5174,5137,5121,5094,4966,5094,5121,5137,5174,4929,3],[26,170,197,160,144,0,33,0,144,160,197,170,26]],pX := [[0],[6,9861,14138,14906,14933,14960,14960,14960,14933,14906,14138,9861,0],[13,9868,14145,16992,17760,17787,17814,17840,17840,17840,17814,17787,17760,17787,17814,17840,17840,17840,17814,17787,17760,16992,14138,9861,0],[20,9875,14801,19078,21925,22693,22938,22965,22992,23018,23018,23018,22992,22966,22939,22966,22992,23018,23018,23018,22992,22966,22939,22966,22992,23018,23018,23018,22992,22965,22938,22693,21925,19071,14794,9861,0],[47,9902,14828,19105,21952,22720,22965,23109,23136,23163,23190,23216,23216,23216,23190,23164,23137,23164,23190,23216,23216,23216,23190,23164,23137,23164,23190,23216,23216,23216,23190,23164,23137,23164,23190,23216,23216,23216,23190,23163,23136,23109,22965,22720,21952,19098,14821,9888,27]],pY := [[0],[0,9856,14133,14901,14928,14955,14955,14955,14928,14901,14133,9856,2],[0,9856,14133,16981,17749,17776,17803,17830,17830,17830,17803,17776,17750,17776,17803,17830,17830,17830,17803,17776,17749,16981,14133,9856,2],[0,9856,14785,19062,21910,22678,22923,22950,22977,23004,23004,23004,22977,22951,22924,22951,22977,23004,23004,23004,22977,22951,22924,22951,22977,23004,23004,23004,22977,22950,22923,22678,21910,19062,14785,9859,5],[26,9882,14811,19088,21936,22704,22949,23093,23120,23147,23174,23201,23201,23201,23174,23148,23121,23148,23174,23201,23201,23201,23174,23148,23121,23148,23174,23201,23201,23201,23174,23148,23121,23148,23174,23201,23201,23201,23174,23147,23120,23093,22949,22704,21936,19088,14811,9885,31]],mX := 23137,mY := 23121 },{ d := 38,rate := 18,bX := (-48),bY := (-48),free := [37,75,113,151],frozen := [],rX := [[1370,1376,1376,1376,992,1376,1376,1376,992,1376,1376,1376,0],[6,0,0,0,6,0,0,0,6,0,0,0,6],[12,6,6,0,12,6,6,6,12,0,6,6,12],[547,541,541,475,547,221,0,331,547,475,541,541,547]],rY := [[378,384,384,384,0,384,384,384,0,384,384,384,377],[7,1,1,1,7,1,1,1,7,0,0,0,7],[6,0,0,0,6,0,0,0,6,0,0,0,6],[434,428,428,362,434,218,0,218,434,362,428,428,434]],pX := [[0],[1370,1376,1376,1376,992,1376,1376,1376,992,1376,1376,1376,0],[1376,1382,1382,1382,1376,1382,1382,1382,1376,1382,1382,1382,1376,1382,1382,1382,1376,1382,1382,1382,1376,1382,1382,1382,6],[1388,1394,1394,1394,1388,1394,1394,1394,1388,1394,1394,1394,1388,1394,1394,1394,1388,1394,1394,1394,1388,1394,1394,1394,1388,1394,1394,1394,1388,1394,1394,1394,1388,1394,1394,1394,18],[1935,1941,1941,1941,1935,1941,1941,1941,1935,1941,1941,1941,1935,1941,1941,1941,1935,1941,1941,1941,1935,1941,1941,1941,1935,1941,1941,1941,1935,1941,1941,1941,1935,1941,1941,1941,1935,1941,1941,1941,1935,1941,1941,1941,1935,1941,1941,1941,565]],pY := [[0],[378,384,384,384,0,384,384,384,0,384,384,384,377],[385,391,391,391,385,391,391,391,385,391,391,391,385,391,391,391,385,391,391,391,384,391,391,391,384],[391,397,397,397,391,397,397,397,391,397,397,397,391,397,397,397,391,397,397,397,391,397,397,397,391,397,397,397,391,397,397,397,391,397,397,397,390],[825,831,831,831,825,831,831,831,825,831,831,831,825,831,831,831,825,831,831,831,825,831,831,831,825,831,831,831,825,831,831,831,825,831,831,831,825,831,831,831,825,831,831,831,825,831,831,831,824]],mX := 1935,mY := 825 },{ d := 39,rate := 24,bX := (-48),bY := (-48),free := [38,77,116,155],frozen := [],rX := [[8,816,760,461,765,381,651,381,765,461,747,809,0],[103,165,108,52,103,57,0,52,101,57,96,158,101],[413,344,385,0,400,458,295,457,400,4,389,349,411],[1570,1632,1344,864,384,96,0,96,384,864,1344,1625,1568]],rY := [[0,698,636,349,647,372,642,372,647,349,642,698,0],[61,117,55,112,61,5,61,0,56,107,51,117,56],[412,350,390,4,402,450,287,449,400,0,379,348,404],[1387,1440,1152,672,384,96,0,96,384,672,1152,1440,1379]],pX := [[0],[8,816,760,461,765,381,651,381,765,461,747,809,0],[111,919,981,925,868,930,873,817,868,930,873,912,974,918,861,923,866,822,861,923,866,905,967,910,101],[524,1332,1394,1338,1366,1343,1381,1439,1383,1438,1388,1331,1387,1331,1392,1336,1387,1432,1376,1431,1381,1341,1380,1323,1385,1329,1380,1425,1368,1424,1367,1334,1356,1316,1378,1321,512],[2094,2902,2964,3026,2970,2998,2975,3013,3071,3015,3070,3020,2963,3019,2963,3024,2968,3019,3064,3008,3063,3013,2973,3012,2956,3017,2961,3012,3057,3001,3056,3006,2966,3005,2948,3010,2954,3005,3050,2993,3049,2992,2959,2981,2941,3003,2946,2889,2080]],pY := [[0],[0,698,636,349,647,372,642,372,647,349,642,698,0],[61,759,815,753,810,764,703,759,708,764,805,759,815,754,810,764,703,759,698,764,805,759,815,754,56],[473,1171,1227,1165,1222,1176,1217,1265,1212,1264,1217,1259,1227,1166,1222,1255,1217,1265,1212,1264,1217,1259,1227,1166,1219,1255,1217,1265,1208,1264,1215,1168,1209,1163,1219,1158,460],[1860,2558,2614,2667,2609,2662,2616,2657,2705,2652,2704,2657,2699,2667,2609,2662,2695,2657,2705,2652,2704,2657,2699,2667,2606,2662,2695,2657,2705,2652,2704,2657,2699,2667,2606,2659,2695,2657,2705,2648,2704,2655,2608,2649,2603,2659,2598,2537,1839]],mX := 2956,mY := 2606 },{ d := 40,rate := 16,bX := (-48),bY := (-48),free := [39,79,119,159],frozen := [],rX := [[1391,1435,1371,1415,1351,0,1332,1461,1397,1441,1377,1421,1357],[143,79,123,59,103,39,84,20,64,0,129,65,109],[481,59,103,39,83,19,64,0,64,0,64,256,448],[461,397,442,256,64,0,64,0,64,256,448,384,428]],rY := [[1378,1442,1390,1447,1402,0,1379,1343,1371,1435,1383,1440,1376],[111,47,104,52,116,64,0,48,5,40,97,45,109],[583,31,71,7,64,0,64,12,76,261,325,389,581],[583,519,576,256,64,0,64,249,313,377,569,517,581]],pX := [[0],[1391,1435,1371,1415,1351,0,1332,1461,1397,1441,1377,1421,1357],[1534,1578,1514,1558,1494,1538,1475,1604,1540,1584,1520,1564,1500,1545,1481,1525,1461,1590,1526,1570,1506,1550,1486,1530,1466],[2015,2059,1995,2039,1975,2019,1956,2085,2021,2065,2001,2045,1982,2026,1962,2006,1942,2071,2007,2052,1988,2032,1968,2012,1948,1993,1929,1973,1909,2038,1974,2018,1954,1998,1934,1978,1914],[2476,2520,2457,2501,2437,2481,2417,2546,2482,2527,2463,2507,2443,2487,2424,2468,2404,2533,2469,2513,2449,2494,2430,2474,2410,2454,2390,2519,2455,2500,2436,2480,2416,2460,2396,2441,2377,2421,2357,2486,2422,2466,2402,2446,2382,2426,2362,2406,2342]],pY := [[0],[1378,1442,1390,1447,1402,0,1379,1343,1371,1435,1383,1440,1376],[1489,1553,1501,1558,1513,1558,1506,1563,1518,1546,1495,1551,1487,1551,1499,1556,1511,1440,1488,1532,1480,1544,1492,1549,1485],[2072,2136,2084,2141,2096,2141,2089,2146,2101,2129,2078,2134,2070,2134,2082,2139,2094,2139,2087,2144,2099,2127,2076,2132,2068,2132,2080,2137,2092,2021,2069,2113,2061,2125,2073,2130,2066],[2655,2719,2667,2724,2679,2724,2672,2729,2684,2722,2677,2717,2654,2717,2665,2722,2677,2722,2670,2727,2682,2720,2675,2715,2652,2715,2663,2720,2675,2720,2668,2725,2680,2708,2657,2713,2649,2713,2661,2718,2673,2682,2650,2694,2642,2706,2654,2711,2647]],mX := 2410,mY := 2652 },{ d := 41,rate := 40,bX := (-48),bY := (-48),free := [40,81,122,163],frozen := [],rX := [[6,9157,12858,13290,13287,13239,13175,13239,13287,13290,12858,9157,0],[6,1788,1784,1788,1785,1788,1778,1781,1785,1788,1785,1781,0],[7,4230,4233,4153,4233,4044,4156,4044,4233,4153,4233,4230,0],[157,160,36,160,0,16,13,7,0,160,36,160,157]],rY := [[0,9152,12853,13173,13170,13122,13170,13122,13170,13173,12853,9152,2],[0,1777,1774,1777,1773,1710,1774,1777,1773,1777,1774,1777,0],[0,4224,4228,4169,4228,4039,4151,4039,4228,4169,4228,4224,3],[413,416,413,416,0,268,268,335,256,416,413,416,413]],pX := [[0],[6,9157,12858,13290,13287,13239,13175,13239,13287,13290,12858,9157,0],[12,9163,12864,14646,15078,15075,15078,15075,15078,15075,15078,15075,15078,15075,15078,15068,15072,15075,15078,15075,15071,14639,12858,9157,0],[19,9170,13393,17094,18876,19308,19311,19308,19311,19308,19311,19308,19311,19308,19311,19308,19311,19308,19311,19308,19311,19308,19311,19308,19311,19308,19311,19308,19311,19308,19305,19301,18869,17088,13387,9157,0],[176,9327,13550,17251,19033,19465,19468,19471,19468,19471,19468,19471,19468,19471,19468,19471,19468,19471,19468,19471,19468,19471,19468,19471,19468,19471,19468,19471,19468,19471,19468,19471,19468,19471,19468,19471,19468,19471,19468,19471,19468,19465,19462,19458,19026,17245,13544,9314,157]],pY := [[0],[0,9152,12853,13173,13170,13122,13170,13122,13170,13173,12853,9152,2],[0,9152,12853,14630,14950,14947,14950,14947,14944,14947,14950,14947,14950,14947,14950,14947,14950,14947,14950,14947,14950,14630,12853,9152,2],[0,9152,13376,17077,18854,19174,19178,19175,19178,19175,19178,19175,19178,19175,19178,19175,19178,19175,19178,19175,19178,19175,19178,19175,19178,19175,19178,19175,19178,19175,19178,19174,18854,17077,13376,9155,5],[413,9565,13789,17490,19267,19587,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19594,19591,19587,19267,17490,13789,9568,418]],mX := 19468,mY := 19591 },{ d := 42,rate := 12,bX := (-48),bY := (-48),free := [41,83,125,167],frozen := [],rX := [[258,306,304,457,333,0,153,306,409,457,295,265,275],[976,1024,1127,1175,1223,1100,976,1079,918,0,1069,1221,1374],[182,192,48,0,48,96,199,172,48,0,48,151,199],[15744,14256,12480,10800,9216,7728,6336,5040,3840,2736,1728,816,0]],rY := [[334,374,514,745,527,44,0,231,363,502,358,310,358],[282,514,654,436,218,0,232,271,411,367,507,638,870],[435,291,243,291,422,410,192,48,0,48,180,411,459],[6912,11568,10464,9456,8544,7728,6912,5520,4224,3024,1920,912,0]],pX := [[0],[258,306,304,457,333,0,153,306,409,457,295,265,275],[1234,1282,1385,1433,1481,1584,1632,1680,1557,1433,1536,1584,1632,1680,1678,1831,1707,1375,1527,1680,1783,1831,1669,1639,1649],[1416,1464,1567,1615,1663,1766,1814,1862,1872,1749,1718,1783,1831,1879,1872,2013,2023,1899,1831,1879,1965,2030,2023,1879,1831,1879,1982,2030,2003,1879,1848,1934,1982,2030,1868,1838,1848],[17160,17208,17311,17359,17407,17510,17558,17606,17616,17493,17462,17527,17575,17623,17616,17757,17767,17643,17575,17623,17709,17774,17767,17623,17575,17623,17726,17774,17747,17623,17592,17678,17726,17774,17612,17582,17592,16104,14328,12648,11064,9576,8184,6888,5688,4584,3576,2664,1848]],pY := [[0],[334,374,514,745,527,44,0,231,363,502,358,310,358],[616,848,988,1028,1259,1399,1181,963,746,977,1017,1156,1204,1252,1384,1615,1397,914,870,1101,1233,1372,1228,1180,1228],[1051,1283,1423,1463,1694,1834,1690,1642,1690,1821,1809,1591,1639,1687,1819,2050,1906,1858,1906,2037,2025,1807,1663,1615,1663,1795,2026,2074,1856,1638,1512,1644,1783,1831,1687,1639,1687],[7963,12619,12851,12991,13031,13262,13402,13258,13210,13258,13389,13377,13159,13207,13255,13387,13618,13474,13426,13474,13605,13593,13375,13231,13183,13231,13363,13594,13642,13424,13206,13080,13212,13351,13399,13255,13207,13255,12151,11143,10231,9415,8599,7207,5911,4711,3607,2599,1687]],mX := 17575,mY := 13183 },{ d := 43,rate := 42,bX := (-36),bY := (-36),free := [42,85,128],frozen := [],rX := [[3703,10654,15579,16851,16939,16883,16827,16883,16939,16851,15579,10654,0],[7,6957,8859,8803,8747,8803,8859,8803,8747,8803,8859,6957,0],[7,5725,6619,6563,6395,6563,6507,6563,6395,6563,6619,5725,0]],rY := [[0,10649,15574,16846,16934,16878,16822,16878,16934,16846,15574,10649,3],[0,6953,8854,8798,8742,8798,8854,8798,8742,8798,8854,6953,3],[0,5721,6614,6558,6502,6558,6502,6558,6369,6558,6614,5721,3]],pX := [[0],[3703,10654,15579,16851,16939,16883,16827,16883,16939,16851,15579,10654,0],[3710,10661,17611,22536,24438,25710,25798,25742,25686,25742,25798,25742,25686,25742,25798,25742,25686,25742,25798,25710,24438,22536,17611,10654,0],[3717,10668,17618,23336,28261,30163,31435,32329,32417,32361,32305,32361,32417,32361,32305,32361,32417,32361,32305,32361,32417,32361,32305,32361,32417,32361,32305,32361,32417,32329,31435,30163,28261,23336,17611,10654,0]],pY := [[0],[0,10649,15574,16846,16934,16878,16822,16878,16934,16846,15574,10649,3],[0,10649,17602,22527,24428,25700,25788,25732,25676,25732,25788,25732,25676,25732,25788,25732,25676,25732,25788,25700,24428,22527,17602,10652,6],[0,10649,17602,23323,28248,30149,31421,32314,32402,32346,32290,32346,32402,32346,32290,32346,32402,32346,32290,32346,32402,32346,32290,32346,32402,32346,32290,32346,32402,32314,31421,30149,28248,23323,17605,10655,9]],mX := 32305,mY := 32290 },{ d := 44,rate := 20,bX := (-36),bY := (-36),free := [43,87,131],frozen := [],rX := [[1085,1003,613,373,160,80,0,80,160,357,246,945,1079],[1087,1007,614,374,164,80,0,80,162,359,599,999,1079],[1087,1004,794,394,154,74,0,80,162,402,802,999,1079]],rY := [[1084,996,647,400,160,80,0,80,160,382,622,971,1087],[1086,1006,646,399,170,79,0,80,170,383,623,1006,1086],[1086,995,759,359,119,39,0,80,162,402,785,998,1086]],pX := [[0],[1085,1003,613,373,160,80,0,80,160,357,246,945,1079],[2172,2092,2010,1620,1380,1167,1087,1167,1247,1444,1684,2084,2166,2086,1693,1453,1243,1159,1079,1159,1356,1544,1944,2078,2158],[3259,3179,3097,3014,2804,2414,2174,2254,2334,2574,2974,3171,3253,3173,3090,2880,2487,2247,2166,2246,2486,2886,3083,3165,3245,3165,2952,2552,2322,2238,2158,2355,2746,2943,3077,3157,3237]],pY := [[0],[1084,996,647,400,160,80,0,80,160,382,622,971,1087],[2170,2090,2002,1653,1406,1166,1086,1166,1254,1468,1708,2090,2173,2093,1733,1486,1257,1166,1087,1167,1388,1628,1977,2093,2173],[3256,3176,3088,2997,2761,2412,2172,2252,2340,2572,2955,3176,3259,3179,3088,2852,2492,2252,2173,2253,2493,2875,3088,3179,3259,3179,2932,2572,2343,2252,2173,2413,2762,2975,3091,3179,3259]],mX := 2167,mY := 2173 },{ d := 45,rate := 24,bX := (-36),bY := (-36),free := [44,89,134],frozen := [],rX := [[2447,2062,1504,0,1037,615,394,614,1037,3,1508,2067,2445],[2077,1700,1412,288,644,222,0,244,644,290,1409,1697,2052],[1817,1529,1049,761,384,96,0,96,384,763,1051,1504,1792]],rY := [[2449,2073,1506,0,1042,610,287,608,1039,1,1495,2058,2441],[1862,1485,1197,71,432,0,48,21,432,75,1182,1470,1832],[1813,1525,1048,760,384,96,0,96,384,767,1055,1498,1783]],pX := [[0],[2447,2062,1504,0,1037,615,394,614,1037,3,1508,2067,2445],[4524,4147,3859,3474,3114,2737,2471,2691,3114,2737,3856,4144,4522,4145,3857,2734,3089,2667,2446,2734,3089,3476,3854,4142,4497],[6341,6053,5676,5388,5003,4643,4524,4620,4931,5287,5673,6028,6339,6051,5674,5386,4906,4618,4522,4619,4907,5360,5671,6026,6314,6026,5649,5258,4881,4593,4497,4617,4980,5358,5646,6001,6289]],pY := [[0],[2449,2073,1506,0,1042,610,287,608,1039,1,1495,2058,2441],[4311,3935,3646,3270,2904,2527,2497,2470,2901,2524,3631,3920,4303,3926,3638,2512,2874,2442,2489,2509,2873,3240,3623,3911,4273],[6124,5836,5460,5171,4795,4429,4311,4407,4714,5078,5444,5809,6116,5828,5451,5163,4687,4399,4303,4399,4687,5129,5436,5801,6086,5798,5421,5033,4657,4369,4273,4390,4738,5121,5409,5771,6056]],mX := 4523,mY := 4303 },{ d := 46,rate := 22,bX := (-36),bY := (-36),free := [45,91,137],frozen := [],rX := [[495,583,496,408,0,312,310,312,0,408,496,582,494],[261,271,263,175,87,0,0,0,87,175,263,271,260],[525,527,525,440,352,88,0,88,351,439,525,526,525]],rY := [[494,582,494,407,0,312,303,312,321,409,497,582,495],[267,279,270,182,94,9,0,9,94,182,270,279,270],[270,279,270,184,97,9,0,9,97,185,264,279,270]],pX := [[0],[495,583,496,408,0,312,310,312,0,408,496,582,494],[756,844,854,846,759,671,583,583,583,670,758,846,854,845,757,669,583,582,583,671,759,845,853,842,754],[1281,1369,1379,1381,1379,1371,1286,1199,1111,1195,1283,1371,1379,1381,1379,1371,1285,1197,1109,1197,1285,1371,1379,1380,1379,1370,1282,1194,1110,1198,1284,1370,1378,1379,1378,1367,1279]],pY := [[0],[494,582,494,407,0,312,303,312,321,409,497,582,495],[761,849,861,852,764,677,591,582,591,676,764,852,861,852,765,677,591,582,591,679,767,852,861,852,765],[1031,1119,1131,1140,1131,1122,1036,949,861,946,1034,1122,1131,1140,1131,1122,1036,949,862,949,1037,1122,1131,1140,1131,1122,1036,949,864,952,1037,1116,1131,1140,1131,1122,1035]],mX := 1109,mY := 862 },{ d := 47,rate := 46,bX := (-36),bY := (-36),free := [46,93,140],frozen := [],rX := [[7,10126,14619,15555,15563,15523,15547,15523,15563,15555,14619,10126,0],[7,6429,7899,7875,7883,7891,7899,7891,7883,7891,7899,6429,0],[7,5197,5659,5651,5605,5651,5547,5651,5605,5651,5659,5197,0]],rY := [[0,10121,14614,15550,15558,15518,15542,15550,15558,15550,14614,10121,3],[0,6425,7894,7870,7878,7886,7894,7886,7878,7886,7894,6425,3],[0,5193,5654,5646,5601,5646,5542,5646,5601,5646,5654,5193,3]],pX := [[0],[7,10126,14619,15555,15563,15523,15547,15523,15563,15555,14619,10126,0],[14,10133,16555,21048,22518,23454,23462,23438,23446,23454,23462,23454,23446,23454,23462,23454,23446,23454,23462,23454,22518,21048,16555,10126,0],[21,10140,16562,21752,26245,27715,28651,29113,29121,29113,29105,29113,29121,29113,29105,29113,29121,29113,29105,29113,29121,29113,29105,29113,29121,29113,29105,29113,29121,29113,28651,27715,26245,21752,16555,10126,0]],pY := [[0],[0,10121,14614,15550,15558,15518,15542,15550,15558,15550,14614,10121,3],[0,10121,16546,21039,22508,23444,23452,23428,23436,23444,23452,23444,23436,23444,23452,23444,23436,23444,23452,23444,22508,21039,16546,10124,6],[0,10121,16546,21739,26232,27701,28637,29098,29106,29098,29090,29098,29106,29098,29090,29098,29106,29098,29090,29098,29106,29098,29090,29098,29106,29098,29090,29098,29106,29098,28637,27701,26232,21739,16549,10127,9]],mX := 29105,mY := 29090 },{ d := 48,rate := 16,bX := (-36),bY := (-36),free := [47,95,143],frozen := [],rX := [[2048,1600,1024,576,256,64,0,64,256,576,1024,1554,2002],[2048,1472,1024,576,256,64,0,64,256,576,1024,1472,2002],[2048,1472,1024,576,256,64,0,64,256,576,1024,1472,2003]],rY := [[2055,1596,1024,576,256,64,0,64,256,576,1024,1600,2059],[2055,1483,1024,576,256,64,0,64,256,576,1024,1483,2059],[2055,1479,1024,576,256,64,0,64,256,576,1024,1483,2059]],pX := [[0],[2048,1600,1024,576,256,64,0,64,256,576,1024,1554,2002],[4096,3648,3072,2624,2304,2112,2048,2112,2304,2624,3072,3602,4050,3602,3026,2578,2258,2066,2002,2066,2258,2578,3026,3556,4004],[6144,5696,5120,4672,4352,4160,4096,4160,4352,4672,5120,5650,6099,5651,5075,4627,4307,4115,4051,4115,4307,4627,5075,5605,6053,5605,5029,4581,4261,4069,4005,4069,4261,4581,5029,5559,6007]],pY := [[0],[2055,1596,1024,576,256,64,0,64,256,576,1024,1600,2059],[4110,3651,3079,2631,2311,2119,2055,2119,2311,2631,3079,3655,4114,3655,3083,2635,2315,2123,2059,2123,2315,2635,3083,3659,4118],[6165,5706,5134,4686,4366,4174,4110,4174,4366,4686,5134,5710,6169,5710,5138,4690,4370,4178,4114,4178,4370,4690,5138,5714,6173,5714,5142,4694,4374,4182,4118,4182,4374,4694,5142,5718,6177]],mX := 4051,mY := 4114 },{ d := 49,rate := 42,bX := (-36),bY := (-36),free := [48,97,146],frozen := [],rX := [[7,4318,4363,4317,4362,4176,4296,4176,4362,4314,4363,4318,0],[631,658,448,612,2,611,630,608,0,612,448,658,625],[263,215,196,169,197,168,0,168,195,169,196,215,261]],rY := [[0,4312,4366,4303,4365,4170,4290,4170,4365,4304,4366,4312,2],[622,655,547,609,0,600,621,600,0,609,547,655,623],[246,185,171,139,170,138,0,138,171,139,172,186,247]],pX := [[0],[7,4318,4363,4317,4362,4176,4296,4176,4362,4314,4363,4318,0],[638,4949,4994,5021,4993,5020,4929,4974,4993,5020,4994,5021,4976,5021,4992,5020,4993,4974,4926,5020,4987,5021,4988,4943,625],[901,5212,5257,5284,5256,5283,5235,5237,5256,5283,5257,5284,5239,5284,5255,5283,5256,5281,5190,5283,5254,5284,5255,5282,5237,5282,5253,5281,5254,5235,5235,5281,5248,5282,5249,5204,886]],pY := [[0],[0,4312,4366,4303,4365,4170,4290,4170,4365,4304,4366,4312,2],[622,4934,4988,5021,4987,5020,4912,4974,4987,5020,4988,5021,4967,5021,4989,5020,4988,4974,4913,5020,4988,5021,4989,4935,625],[868,5180,5234,5267,5233,5266,5205,5220,5233,5266,5234,5267,5213,5267,5235,5268,5234,5267,5160,5266,5234,5267,5235,5268,5214,5268,5236,5267,5235,5221,5206,5267,5235,5268,5236,5182,872]],mX := 5190,mY := 5160 },{ d := 50,rate := 20,bX := (-36),bY := (-36),free := [49,99,149],frozen := [],rX := [[1209,1122,722,400,160,80,0,80,160,400,721,1042,1201],[1209,1129,807,407,167,80,0,80,167,407,807,1128,1208],[1760,1680,1280,720,320,80,0,80,320,720,1273,1673,1759]],rY := [[1211,1101,701,400,160,80,0,80,160,400,709,1109,1211],[1227,1147,846,446,206,80,0,80,176,422,822,1131,1211],[1246,1120,720,320,80,0,19,99,196,436,744,1144,1230]],pX := [[0],[1209,1122,722,400,160,80,0,80,160,400,721,1042,1201],[2418,2338,2251,1929,1529,1289,1209,1289,1376,1616,2016,2337,2417,2330,2008,1608,1368,1288,1208,1288,1528,1849,2170,2329,2409],[4178,4098,4018,3931,3609,3209,2969,3049,3136,3376,3776,4097,4177,4097,4010,3688,3288,3048,2968,3049,3289,3689,4010,4096,4176,4089,3767,3367,3127,3047,2967,3201,3522,3843,4002,4088,4168]],pY := [[0],[1211,1101,701,400,160,80,0,80,160,400,709,1109,1211],[2438,2358,2248,1947,1547,1307,1227,1307,1387,1633,2033,2342,2438,2358,2057,1657,1417,1291,1211,1291,1531,1931,2240,2342,2422],[3684,3604,3494,3368,3067,2667,2473,2553,2634,2879,3279,3588,3684,3604,3478,3177,2777,2537,2457,2538,2778,3177,3486,3588,3668,3588,3287,2887,2647,2521,2441,2676,3075,3384,3486,3572,3652]],mX := 2969,mY := 2458 },{ d := 51,rate := 32,bX := (-36),bY := (-36),free := [50,101,152],frozen := [],rX := [[7,716,588,364,685,445,237,445,685,364,588,709,0],[42,159,31,66,128,0,35,7,128,59,30,152,34],[363,248,120,0,128,329,211,328,128,0,126,254,363]],rY := [[0,704,578,354,674,441,233,441,674,354,578,704,2],[43,158,37,73,132,6,42,0,127,73,31,158,42],[301,260,132,4,68,260,144,259,66,0,128,259,296]],pX := [[0],[7,716,588,364,685,445,237,445,685,364,588,709,0],[49,758,875,747,782,844,716,751,813,844,775,751,868,750,775,837,813,744,716,837,768,740,861,743,34],[412,1121,1238,1123,1145,1207,1092,1204,1176,1207,1173,1114,1231,1142,1238,1200,1176,1207,1079,1200,1176,1207,1224,1141,1231,1113,1165,1200,1176,1189,1091,1200,1131,1115,1224,1106,397]],pY := [[0],[0,704,578,354,674,441,233,441,674,354,578,704,2],[43,747,862,741,777,836,711,747,806,832,777,747,862,747,777,836,801,747,705,832,777,736,862,746,44],[344,1048,1163,1122,1078,1137,1096,1122,1107,1133,1096,1048,1163,1122,1158,1137,1102,1132,1007,1133,1102,1128,1163,1122,1158,1043,1095,1132,1097,1121,1091,1128,1073,1121,1158,1042,340]],mX := 1079,mY := 1007 },{ d := 52,rate := 24,bX := (-36),bY := (-36),free := [51,103,155],frozen := [],rX := [[1546,1446,966,486,199,100,0,100,196,484,958,1438,1539],[1547,1448,968,488,200,100,0,100,197,485,965,1439,1539],[1543,1444,885,405,117,21,0,22,118,406,886,1439,1535]],rY := [[1543,1418,954,489,201,96,0,96,203,491,554,1436,1560],[1560,1455,990,526,238,96,0,96,220,508,988,1454,1560],[1916,1774,1309,829,384,96,0,96,384,864,1238,1810,1916]],pX := [[0],[1546,1446,966,486,199,100,0,100,196,484,958,1438,1539],[3093,2994,2894,2414,1934,1647,1548,1647,1743,2031,2511,2985,3086,2987,2507,2027,1739,1639,1539,1639,1923,2403,2877,2978,3078],[4636,4537,4438,4338,3858,3378,3093,3190,3286,3574,4054,4532,4629,4530,4431,3951,3471,3183,3086,3182,3470,3950,4424,4525,4621,4522,4042,3562,3274,3174,3078,3362,3842,4316,4417,4517,4613]],pY := [[0],[1543,1418,954,489,201,96,0,96,203,491,554,1436,1560],[3103,2998,2873,2409,1944,1656,1560,1656,1763,2051,2531,2997,3120,3015,2550,2086,1798,1656,1560,1657,1945,2424,2890,3014,3120],[5019,4914,4789,4647,4183,3718,3476,3572,3679,3967,4447,4913,5036,4931,4789,4325,3860,3572,3476,3573,3861,4341,4807,4930,5036,4931,4466,4002,3714,3572,3476,3755,4234,4700,4824,4930,5036]],mX := 3087,mY := 3477 },{ d := 53,rate := 52,bX := (-36),bY := (-36),free := [52,105,158],frozen := [],rX := [[7,9334,13179,13611,13552,13552,13504,13552,13552,13611,13179,9334,0],[7,5637,6459,6411,6187,6352,6288,6352,6187,6411,6459,5637,0],[7,4405,4453,4405,4405,4347,4352,4235,4405,4405,4453,4405,0]],rY := [[0,9329,13173,13606,13547,13547,13499,13606,13547,13606,13174,9329,3],[0,5633,6454,6347,6182,6347,6283,6347,6182,6347,6454,5633,3],[0,4400,4507,4400,4459,4400,4347,4400,4459,4400,4507,4459,2]],pX := [[0],[7,9334,13179,13611,13552,13552,13504,13552,13552,13611,13179,9334,0],[14,9341,14971,18816,19638,20070,20022,20011,19963,20011,20011,20070,20022,20070,20011,20011,19963,20011,20022,20070,19638,18816,14971,9334,0],[21,9348,14978,19376,23221,24043,24475,24523,24475,24475,24427,24464,24475,24523,24475,24523,24475,24475,24417,24475,24475,24523,24475,24523,24475,24464,24427,24475,24475,24523,24475,24043,23221,19376,14971,9334,0]],pY := [[0],[0,9329,13173,13606,13547,13547,13499,13606,13547,13606,13174,9329,3],[0,9329,14962,18806,19627,20060,20001,20001,19953,20060,20001,20060,19953,20060,20001,20001,19953,20060,20001,20060,19628,18807,14962,9332,6],[0,9329,14962,19362,23206,24027,24460,24567,24508,24519,24460,24567,24508,24567,24460,24567,24519,24519,24460,24567,24519,24567,24519,24567,24519,24519,24460,24567,24519,24567,24519,24087,23266,19421,14964,9334,8]],mX := 24417,mY := 24460 },{ d := 54,rate := 18,bX := (-36),bY := (-36),free := [53,107,161],frozen := [],rX := [[1709,1349,989,611,288,53,0,72,288,617,977,1336,1644],[1709,1349,1009,649,289,73,0,72,288,616,975,1335,1664],[1709,1349,1008,648,288,72,0,72,288,617,975,1335,1663]],rY := [[1710,1357,997,605,296,72,0,80,296,628,988,1348,1665],[1694,1337,1001,604,288,72,0,64,280,612,972,1332,1665],[1702,1357,997,642,288,72,0,72,288,621,981,1341,1665]],pX := [[0],[1709,1349,989,611,288,53,0,72,288,617,977,1336,1644],[3418,3058,2718,2358,1998,1782,1709,1781,1997,2326,2686,3045,3373,3013,2653,2293,1952,1717,1664,1736,1952,2312,2671,3000,3308],[5127,4767,4427,4067,3726,3491,3418,3490,3706,4035,4395,4754,5082,4722,4381,4021,3661,3445,3373,3445,3662,4021,4380,4709,5036,4676,4316,3956,3615,3380,3327,3399,3647,4006,4335,4663,4971]],pY := [[0],[1710,1357,997,605,296,72,0,80,296,628,988,1348,1665],[3404,3051,2711,2358,1998,1782,1710,1774,1990,2322,2682,3042,3375,3022,2666,2270,1961,1737,1665,1745,1961,2320,2680,3013,3330],[5106,4761,4413,4068,3715,3484,3412,3476,3692,4025,4385,4745,5077,4732,4379,4023,3664,3447,3375,3447,3663,4023,4383,4716,5040,4687,4331,3972,3626,3402,3330,3410,3661,4021,4354,4678,4995]],mX := 3374,mY := 3376 },{ d := 55,rate := 40,bX := (-36),bY := (-36),free := [54,109,164],frozen := [],rX := [[1722,1607,1038,558,20,7,116,0,20,476,1038,1600,1716],[1613,1723,923,443,283,123,0,116,276,449,929,1716,1600],[2522,2400,2240,1440,640,160,0,160,640,1440,2227,2399,2509]],rY := [[1738,1632,945,589,0,32,133,16,0,462,1051,1587,1740],[1635,1736,812,456,296,136,0,154,308,468,948,1725,1608],[1881,1745,1585,785,305,145,0,160,320,800,1576,1730,1854]],pX := [[0],[1722,1607,1038,558,20,7,116,0,20,476,1038,1600,1716],[3335,3445,3330,2761,2281,1890,1730,1839,1998,2171,2651,3438,3329,3439,2639,2159,1999,1839,1716,1876,2192,2754,3316,3432,3316],[5857,5967,5852,5730,5570,5001,4521,4361,4520,4775,5562,5960,5851,5961,5839,5679,4879,4399,4239,4398,4878,5665,5838,5954,5838,5948,5556,4756,4508,4348,4419,4981,5543,5715,5831,5941,5825]],pY := [[0],[1738,1632,945,589,0,32,133,16,0,462,1051,1587,1740],[3373,3474,3368,2681,2325,1928,1768,1892,2046,2206,2686,3463,3375,3476,2553,2197,2036,1876,1741,1895,2187,2776,3312,3465,3348],[5254,5355,5249,5113,4953,4266,3910,3773,3927,4173,4949,5344,5256,5357,5222,5061,4261,3782,3623,3783,4263,5039,5193,5346,5229,5330,4933,4133,3890,3730,3763,4352,4888,5042,5195,5319,5202]],mX := 4239,mY := 3623 },{ d := 56,rate := 24,bX := (-36),bY := (-36),free := [55,111,167],frozen := [],rX := [[3456,2400,1536,864,384,96,0,96,384,864,1152,1632,2304],[3456,2400,1536,864,384,96,0,96,384,864,1536,1824,2304],[12864,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0]],rY := [[2496,1632,960,480,192,96,0,96,384,657,1179,1659,1883],[2400,1536,864,384,96,0,96,320,608,1088,1568,1883,1787],[6912,10848,9792,8928,8064,7392,6912,5280,3840,2592,1536,672,0]],pX := [[0],[3456,2400,1536,864,384,96,0,96,384,864,1152,1632,2304],[6912,5856,4992,4320,3840,3552,3456,3552,3840,4320,4992,5280,5760,4704,3840,3168,2688,2400,2304,2400,2688,3168,3840,4128,4608],[19776,18720,17856,17184,16704,16416,16320,16416,16704,17184,17856,18144,18624,17568,16704,16032,15552,15264,15168,15264,15552,16032,16704,16992,17472,16224,14208,12384,10752,9312,8064,7008,6144,5472,4992,4704,4608]],pY := [[0],[2496,1632,960,480,192,96,0,96,384,657,1179,1659,1883],[4896,4032,3360,2880,2592,2496,2592,2816,3104,3584,4064,4379,4283,3419,2747,2267,1979,1883,1979,2267,2747,3227,3542,3766,3670],[11808,15744,14880,14208,13728,13440,13344,13440,13664,13952,14432,14912,15227,15131,14267,13595,13115,12827,12731,12827,13115,13595,14075,14390,14614,14518,13462,12598,11734,11062,10582,8950,7510,6262,5206,4342,3670]],mX := 15168,mY := 12731 },{ d := 57,rate := 36,bX := (-24),bY := (-24),free := [56,113],frozen := [],rX := [[7,151,519,663,1095,1239,1383,1239,1095,663,519,144,0],[1383,1008,864,432,288,144,0,144,288,432,864,1008,1376]],rY := [[0,144,512,656,1088,1232,1376,1232,1088,656,512,144,0],[1376,1008,864,432,288,144,0,144,288,432,864,1008,1376]],pX := [[0],[7,151,519,663,1095,1239,1383,1239,1095,663,519,144,0],[1390,1534,1902,2046,2478,2622,2766,2622,2478,2103,1959,1527,1383,1527,1959,2103,2471,2615,2759,2615,2471,2039,1895,1520,1376]],pY := [[0],[0,144,512,656,1088,1232,1376,1232,1088,656,512,144,0],[1376,1520,1888,2032,2464,2608,2752,2608,2464,2096,1952,1520,1376,1520,1952,2096,2464,2608,2752,2608,2464,2032,1888,1520,1376]],mX := 1383,mY := 1376 },{ d := 58,rate := 28,bX := (-24),bY := (-24),free := [57,115],frozen := [],rX := [[0,112,224,336,256,368,448,368,256,336,224,112,0],[448,336,224,112,192,80,0,80,192,112,224,336,448]],rY := [[0,112,224,336,256,368,448,368,256,336,224,112,0],[448,336,224,112,192,80,0,80,192,112,224,336,448]],pX := [[0],[0,112,224,336,256,368,448,368,256,336,224,112,0],[448,560,672,784,704,816,896,816,704,784,672,560,448,560,672,784,704,816,896,816,704,784,672,560,448]],pY := [[0],[0,112,224,336,256,368,448,368,256,336,224,112,0],[448,560,672,784,704,816,896,816,704,784,672,560,448,560,672,784,704,816,896,816,704,784,672,560,448]],mX := 448,mY := 448 },{ d := 59,rate := 58,bX := (-24),bY := (-24),free := [58,117],frozen := [],rX := [[18691,11094,16379,17995,18227,18459,18571,18459,18227,17995,16835,11094,0],[2784,1624,928,696,464,232,120,232,464,696,928,232,0]],rY := [[2255,1559,6,1559,2015,2247,2199,2247,2015,1624,928,232,0],[11042,10346,9650,9259,9027,8747,8843,8747,9027,9259,9715,9019,0]],pX := [[0],[18691,11094,16379,17995,18227,18459,18571,18459,18227,17995,16835,11094,0],[21475,20315,19619,20779,21011,21243,21355,21243,21011,20779,19619,18923,18691,18923,19155,19387,19499,19387,19155,18923,18227,17995,16835,11094,0]],pY := [[0],[2255,1559,6,1559,2015,2247,2199,2247,2015,1624,928,232,0],[13297,12601,11905,12601,13057,13289,13241,13289,13057,12666,11970,11274,11042,11274,11730,11962,11914,11962,11730,11339,10643,9947,9715,9019,0]],mX := 18691,mY := 11042 },{ d := 60,rate := 16,bX := (-24),bY := (-24),free := [59,119],frozen := [],rX := [[320,384,576,256,64,0,64,256,576,738,546,354,290],[448,256,64,0,64,226,418,738,418,226,162,226,418]],rY := [[768,832,1024,576,256,64,0,64,256,576,977,785,721],[303,111,47,111,303,623,1024,576,256,64,0,64,256]],pX := [[0],[320,384,576,256,64,0,64,256,576,738,546,354,290],[768,832,1024,832,640,576,738,1058,1122,1314,994,802,738,802,994,1314,1476,1284,1092,1028,994,1156,964,772,708]],pY := [[0],[768,832,1024,576,256,64,0,64,256,576,977,785,721],[1071,1135,1327,1135,1071,1391,1792,1856,2048,1600,1280,1088,1024,1088,1280,1600,2001,1809,1745,1297,977,1041,1233,1041,977]],mX := 738,mY := 1024 },{ d := 61,rate := 60,bX := (-24),bY := (-24),free := [60,121],frozen := [],rX := [[18219,10918,17259,17499,17931,18171,18091,18171,17931,17499,16779,16059,0],[2400,1680,960,528,288,48,128,48,288,528,960,240,0]],rY := [[2400,1680,1440,1680,1936,2176,2272,2176,1936,1680,960,240,0],[10771,10051,9331,9075,8835,8595,8499,8595,8835,9075,9331,8611,0]],pX := [[0],[18219,10918,17259,17499,17931,18171,18091,18171,17931,17499,16779,16059,0],[20619,19899,19659,19899,20331,20571,20491,20571,20331,19899,19179,18459,18219,18459,18891,19131,19051,19131,18891,18459,17931,17499,16779,16059,0]],pY := [[0],[2400,1680,1440,1680,1936,2176,2272,2176,1936,1680,960,240,0],[13171,12451,12211,12451,12707,12947,13043,12947,12707,12451,11731,11011,10771,11011,11267,11507,11603,11507,11267,11011,10291,9571,9331,8611,0]],mX := 18219,mY := 10771 },{ d := 62,rate := 30,bX := (-24),bY := (-24),free := [61,123],frozen := [],rX := [[0,120,240,360,376,496,520,496,376,360,240,120,0],[520,400,280,160,144,24,0,24,144,160,280,400,520]],rY := [[0,120,240,360,376,496,520,496,376,360,240,120,0],[520,400,280,160,144,24,0,24,144,160,280,400,520]],pX := [[0],[0,120,240,360,376,496,520,496,376,360,240,120,0],[520,640,760,880,896,1016,1040,1016,896,880,760,640,520,640,760,880,896,1016,1040,1016,896,880,760,640,520]],pY := [[0],[0,120,240,360,376,496,520,496,376,360,240,120,0],[520,640,760,880,896,1016,1040,1016,896,880,760,640,520,640,760,880,896,1016,1040,1016,896,880,760,640,520]],mX := 520,mY := 520 },{ d := 63,rate := 36,bX := (-24),bY := (-24),free := [62,125],frozen := [],rX := [[0,144,576,1008,1728,2448,2304,2160,1728,1019,587,162,18],[2430,2005,1232,864,432,288,144,0,144,576,1296,2016,2448]],rY := [[20,164,563,995,1715,2435,2291,2147,1701,981,549,144,0],[2435,2030,1266,864,432,288,144,0,144,576,1296,2016,2415]],pX := [[0],[0,144,576,1008,1728,2448,2304,2160,1728,1019,587,162,18],[2430,2574,3006,3438,4158,4878,4734,4590,4165,3733,3024,2592,2448,2592,3024,3744,4464,4896,4752,4608,4176,3467,3035,2610,2466]],pY := [[0],[20,164,563,995,1715,2435,2291,2147,1701,981,549,144,0],[2455,2599,2998,3430,4150,4870,4726,4582,4177,3731,3011,2579,2435,2579,3011,3731,4451,4850,4706,4562,4116,3396,2964,2559,2415]],mX := 2448,mY := 2435 },{ d := 64,rate := 32,bX := (-24),bY := (-24),free := [63,127],frozen := [],rX := [[195,67,130,2,130,128,0,120,117,53,181,49,181],[14,142,14,142,78,75,195,67,65,193,65,128,0]],rY := [[204,166,234,106,133,128,0,117,112,80,208,143,170],[64,91,26,154,122,117,234,106,101,128,0,68,30]],pX := [[0],[195,67,130,2,130,128,0,120,117,53,181,49,181],[209,337,209,337,273,272,390,272,325,388,325,323,195,323,321,323,376,310,376,374,246,374,246,309,181]],pY := [[0],[204,166,234,106,133,128,0,117,112,80,208,143,170],[268,295,298,358,326,388,438,400,468,340,367,362,234,362,346,325,442,377,404,336,271,298,238,238,200]],mX := 195,mY := 234 },{ d := 65,rate := 48,bX := (-24),bY := (-24),free := [64,129],frozen := [],rX := [[0,192,448,640,544,352,544,352,544,640,448,192,0],[640,383,192,0,96,288,96,288,96,0,192,384,640]],rY := [[0,192,448,640,544,352,544,352,544,640,448,192,0],[640,382,192,0,96,288,96,288,96,0,192,384,640]],pX := [[0],[0,192,448,640,544,352,544,352,544,640,448,192,0],[640,832,1088,1280,1184,992,1184,992,1184,1280,1088,832,640,832,1088,1280,1184,992,1184,992,1184,1280,1088,832,640]],pY := [[0],[0,192,448,640,544,352,544,352,544,640,448,192,0],[640,832,1088,1280,1184,992,1184,992,1184,1280,1088,832,640,832,1088,1280,1184,992,1184,992,1184,1280,1088,832,640]],mX := 640,mY := 640 },{ d := 66,rate := 20,bX := (-24),bY := (-24),free := [65,131],frozen := [],rX := [[41,121,201,441,681,761,681,720,640,400,160,80,0],[761,681,441,201,121,41,80,0,80,160,400,640,720]],rY := [[6,82,162,402,642,562,642,722,673,433,193,80,0],[722,609,369,129,49,0,80,160,80,160,400,640,716]],pX := [[0],[41,121,201,441,681,761,681,720,640,400,160,80,0],[802,882,962,1202,1442,1522,1442,1481,1401,1321,1081,841,761,841,1081,1321,1401,1481,1401,1440,1360,1120,880,800,720]],pY := [[0],[6,82,162,402,642,562,642,722,673,433,193,80,0],[728,804,884,1124,1364,1284,1364,1444,1395,1282,1042,802,722,802,1042,1282,1358,1282,1362,1438,1389,1149,909,796,716]],mX := 761,mY := 722 },{ d := 67,rate := 66,bX := (-24),bY := (-24),free := [66,133],frozen := [],rX := [[16995,16203,15939,16203,16467,16635,16683,16635,16467,16203,15939,15147,0],[2112,1320,1056,792,336,360,312,360,336,792,1056,264,0]],rY := [[2112,1320,1056,1320,1584,1752,1800,1832,1584,1320,1056,264,0],[2112,1320,1056,792,528,280,312,360,336,792,1056,264,0]],pX := [[0],[16995,16203,15939,16203,16467,16635,16683,16635,16467,16203,15939,15147,0],[19107,18315,18051,18315,18579,18747,18795,18747,18579,18315,18051,17259,16995,17259,17523,17691,17739,17691,17523,17259,16995,16203,15939,15147,0]],pY := [[0],[2112,1320,1056,1320,1584,1752,1800,1832,1584,1320,1056,264,0],[4224,3432,3168,3432,3696,3864,3912,3944,3696,3432,3168,2376,2112,2376,2640,2808,2856,2888,2640,2376,2112,1320,1056,264,0]],mX := 16995,mY := 2112 },{ d := 68,rate := 32,bX := (-24),bY := (-24),free := [67,135],frozen := [],rX := [[8,129,257,385,513,641,769,639,511,384,256,128,0],[769,641,513,385,258,128,0,128,256,384,512,640,761]],rY := [[0,122,250,384,504,632,760,632,504,379,245,122,0],[760,638,509,381,256,128,0,128,256,376,504,638,760]],pX := [[0],[8,129,257,385,513,641,769,639,511,384,256,128,0],[777,898,1026,1154,1282,1410,1538,1410,1282,1154,1027,897,769,897,1025,1153,1281,1409,1530,1400,1272,1145,1017,889,761]],pY := [[0],[0,122,250,384,504,632,760,632,504,379,245,122,0],[760,882,1010,1144,1264,1392,1520,1398,1270,1142,1017,888,760,888,1022,1144,1270,1398,1520,1392,1264,1139,1005,882,760]],mX := 769,mY := 760 },{ d := 69,rate := 44,bX := (-24),bY := (-24),free := [68,137],frozen := [],rX := [[7,183,359,535,712,888,1063,887,711,535,359,176,0],[1063,879,704,528,352,176,0,175,351,527,704,880,1056]],rY := [[0,176,376,552,704,880,1056,880,704,528,376,176,0],[1056,856,680,528,352,176,0,176,352,504,680,856,1056]],pX := [[0],[7,183,359,535,712,888,1063,887,711,535,359,176,0],[1070,1246,1422,1598,1775,1951,2126,1950,1774,1598,1422,1239,1063,1239,1416,1592,1768,1944,2119,1943,1767,1591,1415,1232,1056]],pY := [[0],[0,176,376,552,704,880,1056,880,704,528,376,176,0],[1056,1232,1432,1608,1760,1936,2112,1936,1760,1584,1432,1232,1056,1232,1432,1608,1760,1936,2112,1936,1760,1584,1432,1232,1056]],mX := 1063,mY := 1056 },{ d := 70,rate := 24,bX := (-24),bY := (-24),free := [69,139],frozen := [],rX := [[1457,1553,1778,1874,1586,1298,1202,1298,0,1711,1615,1499,1403],[471,355,259,163,259,547,672,384,96,0,96,192,417]],rY := [[4303,4399,4657,4753,4465,818,0,4753,5041,4753,4481,4384,4288],[753,656,384,96,0,96,384,672,384,288,384,480,738]],pX := [[0],[1457,1553,1778,1874,1586,1298,1202,1298,0,1711,1615,1499,1403],[1928,2024,2249,2345,2229,2133,2129,2325,2450,2546,2258,1970,1874,1970,2258,2383,2287,2171,2075,1807,1903,2128,2032,1916,1820]],pY := [[0],[4303,4399,4657,4753,4465,818,0,4753,5041,4753,4481,4384,4288],[5056,5152,5410,5506,5409,5137,4849,5506,5794,5697,5425,5137,5041,5137,5425,5713,5425,5329,5425,5521,5779,5491,5219,5122,5026]],mX := 1874,mY := 5041 },{ d := 71,rate := 70,bX := (-24),bY := (-24),free := [70,141],frozen := [],rX := [[15059,10038,15059,15339,15619,15547,15563,15547,15619,15339,15059,14219,0],[1680,840,560,280,0,72,56,72,0,280,560,840,560]],rY := [[1680,1400,1120,1400,1680,1608,1624,1608,1680,1400,1120,280,0],[1680,840,560,280,0,72,56,72,0,280,560,280,0]],pX := [[0],[15059,10038,15059,15339,15619,15547,15563,15547,15619,15339,15059,14219,0],[16739,15899,16739,17019,17299,17227,17243,17227,17299,17019,16739,15899,15619,15899,16179,16459,16387,16403,16387,16459,16179,15899,15619,14779,560]],pY := [[0],[1680,1400,1120,1400,1680,1608,1624,1608,1680,1400,1120,280,0],[3360,3080,2800,3080,3360,3288,3304,3288,3360,3080,2800,1960,1680,1960,2240,2168,2184,2168,2240,1960,1680,1400,1120,280,0]],mX := 15619,mY := 1680 },{ d := 72,rate := 24,bX := (-24),bY := (-24),free := [71,143],frozen := [],rX := [[96,192,480,384,96,0,96,384,864,765,477,189,93],[771,483,195,96,0,96,384,864,576,480,384,480,768]],rY := [[96,192,480,384,96,0,96,384,864,785,497,209,113],[751,463,175,79,0,96,384,864,576,480,384,480,768]],pX := [[0],[96,192,480,384,96,0,96,384,864,765,477,189,93],[867,963,1251,1155,867,771,867,1155,1635,1536,1248,960,864,960,1248,1728,1629,1344,1248,1344,1632,1533,1245,957,861]],pY := [[0],[96,192,480,384,96,0,96,384,864,785,497,209,113],[847,943,1231,1135,847,751,847,1135,1615,1536,1248,960,864,960,1248,1728,1649,1361,1265,1344,1632,1553,1265,977,881]],mX := 864,mY := 864 },{ d := 73,rate := 72,bX := (-24),bY := (-24),free := [72,145],frozen := [],rX := [[14635,9862,14635,14923,15211,15355,15355,15355,15211,14923,14635,13771,0],[1872,1008,720,432,144,0,0,0,144,432,720,1008,720]],rY := [[1728,1440,1152,1440,1728,1872,1888,1872,1728,1440,1152,288,0],[1888,1024,736,448,160,16,0,16,160,448,736,448,160]],pX := [[0],[14635,9862,14635,14923,15211,15355,15355,15355,15211,14923,14635,13771,0],[16507,15643,16507,16795,17083,17227,17227,17227,17083,16795,16507,15643,15355,15643,15931,16219,16363,16363,16363,16219,15931,15643,15355,14491,720]],pY := [[0],[1728,1440,1152,1440,1728,1872,1888,1872,1728,1440,1152,288,0],[3616,3328,3040,3328,3616,3760,3776,3760,3616,3328,3040,2176,1888,2176,2464,2608,2624,2608,2464,2176,1888,1600,1312,448,160]],mX := 15355,mY := 1888 },{ d := 74,rate := 36,bX := (-24),bY := (-24),free := [73,147],frozen := [],rX := [[0,144,288,432,512,656,656,656,512,432,288,144,0],[656,512,368,224,144,0,0,0,144,224,368,512,656]],rY := [[0,144,288,432,512,656,656,656,512,432,288,144,3],[653,512,368,224,144,0,0,0,144,224,368,512,656]],pX := [[0],[0,144,288,432,512,656,656,656,512,432,288,144,0],[656,800,944,1088,1168,1312,1312,1312,1168,1088,944,800,656,800,944,1088,1168,1312,1312,1312,1168,1088,944,800,656]],pY := [[0],[0,144,288,432,512,656,656,656,512,432,288,144,3],[653,797,941,1085,1165,1309,1309,1309,1168,1085,944,800,656,800,944,1088,1168,1312,1312,1312,1168,1088,944,800,659]],mX := 656,mY := 656 },{ d := 75,rate := 40,bX := (-24),bY := (-24),free := [74,149],frozen := [],rX := [[2,162,641,1121,1601,2401,2881,2429,1629,1120,640,160,0],[2881,2401,1892,1092,612,160,0,160,640,1120,1920,2400,2879]],rY := [[0,160,640,1120,1600,2400,2880,2380,1580,1100,634,160,0],[2880,2406,1940,1140,640,160,0,160,640,1120,1920,2400,2880]],pX := [[0],[2,162,641,1121,1601,2401,2881,2429,1629,1120,640,160,0],[2883,3043,3522,4002,4482,5282,5762,5310,4830,4321,3521,3041,2881,3041,3521,4321,4801,5281,5760,5308,4508,3999,3519,3039,2879]],pY := [[0],[0,160,640,1120,1600,2400,2880,2380,1580,1100,634,160,0],[2880,3040,3520,4000,4480,5280,5760,5286,4820,4320,3520,3040,2880,3040,3520,4320,4800,5280,5760,5260,4460,3980,3514,3040,2880]],mX := 2881,mY := 2880 },{ d := 76,rate := 36,bX := (-24),bY := (-24),free := [75,151],frozen := [],rX := [[8,145,284,428,638,782,1212,780,636,427,283,144,0],[1212,1068,929,720,576,144,0,144,574,718,928,1067,1204]],rY := [[0,144,288,432,628,772,1108,772,628,427,283,145,1],[1107,963,825,624,480,144,0,144,480,624,820,964,1108]],pX := [[0],[8,145,284,428,638,782,1212,780,636,427,283,144,0],[1220,1357,1496,1640,1850,1994,2424,2280,2141,1932,1788,1356,1212,1356,1786,1930,2140,2279,2416,1984,1840,1631,1487,1348,1204]],pY := [[0],[0,144,288,432,628,772,1108,772,628,427,283,145,1],[1107,1251,1395,1539,1735,1879,2215,2071,1933,1732,1588,1252,1108,1252,1588,1732,1928,2072,2216,1880,1736,1535,1391,1253,1109]],mX := 1212,mY := 1108 },{ d := 77,rate := 60,bX := (-24),bY := (-24),free := [76,153],frozen := [],rX := [[0,240,495,1200,509,1263,1503,1263,507,1200,480,240,0],[1503,1263,543,303,480,240,0,240,480,303,532,1248,1503]],rY := [[0,240,784,1200,516,1260,1500,1260,516,1200,784,240,0],[1500,956,540,300,480,240,0,240,480,300,540,956,1500]],pX := [[0],[0,240,495,1200,509,1263,1503,1263,507,1200,480,240,0],[1503,1743,1998,2703,2463,2766,3006,2766,2526,2703,2463,1743,1503,1743,2448,2703,2511,2766,3006,2766,2448,2703,1983,1743,1503]],pY := [[0],[0,240,784,1200,516,1260,1500,1260,516,1200,784,240,0],[1500,1740,2284,2700,2156,2760,3000,2760,2216,2700,2284,1740,1500,1740,2284,2700,2216,2760,3000,2760,2156,2700,2284,1740,1500]],mX := 1503,mY := 1500 },{ d := 78,rate := 24,bX := (-24),bY := (-24),free := [77,155],frozen := [],rX := [[47,143,239,527,815,911,1007,911,768,480,192,96,0],[1007,911,623,335,192,96,0,96,192,288,576,864,960]],rY := [[16,112,208,496,784,880,1168,880,784,480,192,96,0],[1168,1072,732,480,384,96,0,96,384,480,768,1056,1152]],pX := [[0],[47,143,239,527,815,911,1007,911,768,480,192,96,0],[1054,1150,1246,1534,1822,1918,2014,1918,1822,1679,1391,1103,1007,1103,1391,1679,1775,1871,1967,1871,1728,1440,1152,1056,960]],pY := [[0],[16,112,208,496,784,880,1168,880,784,480,192,96,0],[1184,1280,1376,1664,1952,2048,2336,2240,1952,1856,1552,1264,1168,1264,1552,1840,1936,2224,2320,2032,1936,1632,1344,1248,1152]],mX := 1007,mY := 1168 },{ d := 79,rate := 78,bX := (-24),bY := (-24),free := [78,157],frozen := [],rX := [[13411,13099,13411,13723,14035,13987,14051,13987,14035,13723,13411,12475,0],[1888,952,640,328,16,64,0,64,16,328,640,952,640]],rY := [[1248,936,1248,1560,1872,1824,1888,1824,1872,1560,1248,312,0],[1888,952,640,328,16,64,0,64,16,328,640,952,640]],pX := [[0],[13411,13099,13411,13723,14035,13987,14051,13987,14035,13723,13411,12475,0],[15299,14987,15299,15611,15923,15875,15939,15875,15923,15611,15299,14363,14051,14363,14675,14987,14939,15003,14939,14987,14675,14363,14051,13115,640]],pY := [[0],[1248,936,1248,1560,1872,1824,1888,1824,1872,1560,1248,312,0],[3136,2824,3136,3448,3760,3712,3776,3712,3760,3448,3136,2200,1888,2200,2512,2824,2776,2840,2776,2824,2512,2200,1888,952,640]],mX := 14051,mY := 1888 },{ d := 80,rate := 32,bX := (-24),bY := (-24),free := [79,159],frozen := [],rX := [[256,384,512,640,256,128,0,128,512,606,478,350,252],[388,290,162,34,128,256,640,512,128,0,128,256,384]],rY := [[45,152,280,408,280,152,280,152,280,397,269,128,0],[408,267,139,11,128,256,128,256,128,0,128,256,363]],pX := [[0],[256,384,512,640,256,128,0,128,512,606,478,350,252],[644,772,900,1028,930,802,896,1024,1152,1280,1152,768,640,768,1152,1246,1118,990,892,768,896,990,862,734,636]],pY := [[0],[45,152,280,408,280,152,280,152,280,397,269,128,0],[453,560,688,816,688,560,688,560,688,805,677,536,408,536,664,771,653,536,643,536,653,760,632,491,363]],mX := 640,mY := 408 },{ d := 81,rate := 54,bX := (-24),bY := (-24),free := [80,161],frozen := [],rX := [[16,232,856,1072,1720,2368,3016,2427,1713,1065,801,222,0],[3010,2431,2167,1453,805,216,0,216,864,1512,2160,2376,3000]],rY := [[14,230,491,1066,1714,2362,3010,2411,1709,1061,491,219,0],[3007,2735,2165,1463,815,216,0,216,864,1512,2160,2735,2996]],pX := [[0],[16,232,856,1072,1720,2368,3016,2427,1713,1065,801,222,0],[3026,3242,3866,4082,4730,5378,6026,5447,5183,4594,3880,3232,3016,3232,3880,4528,5176,5392,6016,5427,4713,4065,3801,3222,3000]],pY := [[0],[14,230,491,1066,1714,2362,3010,2411,1709,1061,491,219,0],[3021,3237,3498,4073,4721,5369,6017,5745,5175,4576,3874,3226,3010,3226,3874,4522,5170,5745,6006,5407,4705,4057,3487,3215,2996]],mX := 3016,mY := 3010 },{ d := 82,rate := 40,bX := (-24),bY := (-24),free := [81,163],frozen := [],rX := [[0,160,320,480,640,733,647,740,640,480,320,160,0],[896,736,576,416,0,156,249,163,0,416,576,736,896]],rY := [[0,160,320,480,640,807,647,739,640,480,320,160,3],[893,736,576,416,256,157,249,89,0,416,576,736,896]],pX := [[0],[0,160,320,480,640,733,647,740,640,480,320,160,0],[896,1056,1216,1376,1536,1629,1543,1636,1536,1376,1216,1056,896,1056,1216,1376,1536,1629,1543,1636,1536,1376,1216,1056,896]],pY := [[0],[0,160,320,480,640,807,647,739,640,480,320,160,3],[893,1053,1213,1373,1533,1700,1543,1632,1533,1376,1216,1056,896,1056,1223,1383,1543,1703,1543,1635,1536,1376,1216,1056,899]],mX := 896,mY := 896 },{ d := 83,rate := 82,bX := (-24),bY := (-24),free := [82,165],frozen := [],rX := [[12675,12347,12675,13003,13331,13315,13411,13315,13331,13003,12675,11691,0],[2048,1064,736,408,80,96,0,96,80,408,736,1064,736]],rY := [[1312,984,1312,1640,1968,1952,2048,1952,1968,1640,1312,328,0],[2048,1064,736,408,80,96,0,96,80,408,736,1064,736]],pX := [[0],[12675,12347,12675,13003,13331,13315,13411,13315,13331,13003,12675,11691,0],[14723,14395,14723,15051,15379,15363,15459,15363,15379,15051,14723,13739,13411,13739,14067,14395,14379,14475,14379,14395,14067,13739,13411,12427,736]],pY := [[0],[1312,984,1312,1640,1968,1952,2048,1952,1968,1640,1312,328,0],[3360,3032,3360,3688,4016,4000,4096,4000,4016,3688,3360,2376,2048,2376,2704,3032,3016,3112,3016,3032,2704,2376,2048,1064,736]],mX := 13411,mY := 2048 },{ d := 84,rate := 24,bX := (-24),bY := (-24),free := [83,167],frozen := [],rX := [[13632,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0],[13632,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0]],rY := [[10848,9024,7392,5952,4704,3456,2400,1536,864,384,96,0,96],[10752,10848,9600,7776,6144,4704,3456,2400,1536,864,384,96,0]],pX := [[0],[13632,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0],[27264,25248,23232,21408,19776,18336,17088,16032,15168,14496,14016,13728,13632,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0]],pY := [[0],[10848,9024,7392,5952,4704,3456,2400,1536,864,384,96,0,96],[21600,21696,20448,18624,16992,15552,14304,13248,12384,11712,11232,10944,10848,10944,9696,7872,6240,4800,3552,2496,1632,960,480,192,96]],mX := 13632,mY := 10848 }
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c0_ok_hdr : checkS1Header c0_n shared_phiL shared_wL c0_pins c0_sc c0_rows c0_cols c0_forbMs c0_bands c0_menus = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c0_ok_b0 : (c0_bands.take 2).all (checkBand c0_n shared_phiL c0_pins c0_sc) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c0_ok_b1 : ((c0_bands.drop 2).take 4).all (checkBand c0_n shared_phiL c0_pins c0_sc) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c0_ok_b2 : (((c0_bands.drop 2).drop 4).take 12).all (checkBand c0_n shared_phiL c0_pins c0_sc) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c0_ok_b3 : (((c0_bands.drop 2).drop 4).drop 12).all (checkBand c0_n shared_phiL c0_pins c0_sc) = true := by rfl

private theorem c0_ok_meta : checkS1Meta c0_n shared_phiL shared_wL c0_pins c0_sc c0_rows c0_cols c0_forbMs c0_bands c0_menus = true :=
  checkS1Meta_of_parts c0_ok_hdr (list_all_of_take_drop 2 _ c0_ok_b0 (list_all_of_take_drop 4 _ c0_ok_b1 (list_all_of_take_drop 12 _ c0_ok_b2 c0_ok_b3)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c0_ok_r0 : checkRowsTake c0_n c0_cols c0_pins c0_sc c0_bands 42 0 shared_wL c0_rows c0_forbMs c0_menus = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c0_ok_r1 : checkRowsTake c0_n c0_cols c0_pins c0_sc c0_bands 42 42 (shared_wL.drop 42) (c0_rows.drop 42) (c0_forbMs.drop 42) (c0_menus.drop 42) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c0_ok_r2 : checkRowsTake c0_n c0_cols c0_pins c0_sc c0_bands 42 84 ((shared_wL.drop 42).drop 42) ((c0_rows.drop 42).drop 42) ((c0_forbMs.drop 42).drop 42) ((c0_menus.drop 42).drop 42) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c0_ok_r3 : checkAllRows c0_n c0_cols c0_pins c0_sc c0_bands 126 (((shared_wL.drop 42).drop 42).drop 42) (((c0_rows.drop 42).drop 42).drop 42) (((c0_forbMs.drop 42).drop 42).drop 42) (((c0_menus.drop 42).drop 42).drop 42) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c0_ok_check : checkS1Any c0_n shared_phiL shared_wL c0_pins c0_sc c0_rows c0_cols c0_forbMs c0_bands c0_menus = true :=
  checkS1Any_of_meta_rows c0_ok_meta (checkAllRows_of_take 42 0 _ _ _ _ c0_ok_r0 (checkAllRows_of_take 42 42 _ _ _ _ c0_ok_r1 (checkAllRows_of_take 42 84 _ _ _ _ c0_ok_r2 c0_ok_r3)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c0_ok_cap : decide (totalCap c0_n c0_sc shared_phiL c0_rows c0_cols c0_bands < c0_sc * (4 * ((c0_target : Int) + 1))) = true := by rfl

private def c1_n : Nat := 13
private def c1_target : Nat := 3216080
private def c1_sc : Int := 1
private def c1_pins : List (Nat × Nat) := [(167,0)]
set_option maxRecDepth 200000 in
private def c1_rows : List Int := [(-3508),(-1828),(-1268),624,(-868),5776,(-484),5776,3616,8096,(-244),20640,0,10096,13424,13424,(-484),23632,(-30236),24320,13904,4880,(-27676),39184,(-5200),6416,9488,29155,(-31260),44528,(-28700),22048,15320,2608,17072,47832,(-30289),1392,15632,44880,(-26204),48720,(-34748),26168,35184,4176,(-31740),52072,(-1488),27744,14368,28688,(-27060),43656,19968,47015,8496,16,(-26620),62904,(-25788),2600,35136,31440,18720,47792,(-8504),25968,13128,48400,(-7528),61760,(-7152),3653,35760,27920,22496,47776,(-3388),57992,22688,8128,(-3192),53327,7696,(-14688),(-5168),38320,(-3508),62768,10096,19156,(-3112),(-12000),(-400),57976,(-3508),23968,30808,47456,(-3508),42256,(-3508),40672,53472,(-7752),(-3508),60264,(-3508),48488,(-4154),54652,(-3508),39392,1480,15504,31152,(-16344),8896,80552,(-244),(-15376),(-1152),17344,(-5232),63776,(-3508),31072,(-8304),47072,(-3508),62920,1856,1992,48240,37392,(-3508),42180,(-3508),62776,(-5616),3256,10720,63248,(-1152),3456,31640,18133,(-3508),62616,(-3508),39280,29664,50896,752,64008,(-3508),4256,(-1788),61288,4088,53816,(-3508),20832,56280,4672,(-3508),360864,0]
set_option maxRecDepth 200000 in
private def c1_cols : List Int := [0,140988,107736,85284,70592,62852,60432,62852,70592,85284,107736,140988,185168,140988,101048,73252,55656,44692,38680,36804,38680,44692,55656,73252,101048,140988,107736,73252,51168,36804,27904,22852,21280,22852,27904,36804,51168,73252,107736,85284,55656,36804,24536,16900,13004,11752,13004,16900,24536,36804,55656,85284,70592,44692,27904,16900,10500,6888,6212,6888,10500,16900,27904,44692,70592,62852,38680,22852,13004,6888,4860,4184,4860,6888,13004,22852,38680,62852,60432,36804,21280,11752,6212,4184,3508,4184,6212,11752,21280,36804,60432,62852,38680,22852,13004,6888,4860,4184,4860,6888,13004,22852,38680,62852,70592,44692,27904,16900,10500,6888,6212,6888,10500,16900,27904,44692,70592,85284,55656,36804,24536,16900,13004,11752,13004,16900,24536,36804,55656,85284,107736,73252,51168,36804,27904,22852,21280,22852,27904,36804,51168,73252,107736,140988,101048,73252,55656,44692,38680,36804,38680,44692,55656,73252,101048,140988,185168,140988,107736,85284,70592,62852,60432,62852,70592,85284,107736,140988,185168]
set_option maxRecDepth 200000 in
private def c1_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,561536343368605454868883602588068502782608618305538,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 200000 in
private def c1_menus : List (List (Nat × Nat)) := [
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(8,0)],[(9,0)],[(10,0)],[(11,0)],[(12,0)],[(13,0)],[(14,0)],[(15,0)],[(16,0)],[(17,0)],[(18,0)],[(0,1),(19,0)],[(20,0)],[(1,1),(21,0)],[(22,0)],[(2,1),(23,0)],[(24,0)],[(3,1),(25,0)],[(26,0)],[(4,1),(27,0)],[(28,0)],[(5,1),(29,0)],[(30,0)],[(6,1),(31,0)],[(32,0)],[(7,1),(33,0)],[(34,0)],[(8,1),(35,0)],[(36,0)],[(9,1),(37,0)],[(0,2),(38,0)],[(10,1),(39,0)],[(40,0)],[(1,2),(11,1),(41,0)],[(42,0)],[(12,1),(43,0)],[(2,2),(44,0)],[(13,1),(45,0)],[(46,0)],[(3,2),(14,1),(47,0)],[(48,0)],[(15,1),(49,0)],[(4,2),(50,0)],[(16,1),(51,0)],[(52,0)],[(5,2),(17,1),(53,0)],[(54,0)],[(18,1),(55,0)],[(6,2),(56,0)],[(0,3),(19,1),(57,0)],[(58,0)],[(7,2),(20,1),(59,0)],[(60,0)],[(1,3),(21,1),(61,0)],[(8,2),(62,0)],[(22,1),(63,0)],[(64,0)],[(2,3),(9,2),(23,1),(65,0)],[],[(24,1)],[(10,2)],[(3,3),(25,1)],[],[(11,2),(26,1)],[],[(4,3),(27,1)],[(12,2)],[(28,1)],[(0,4)],[(5,3),(13,2),(29,1)],[],[(30,1)],[(14,2)],[(1,4),(6,3),(31,1)],[],[(15,2),(32,1)],[],[(7,3),(33,1)],[(2,4),(16,2)],[(34,1)],[],[(8,3),(17,2),(35,1)],[],[(3,4),(36,1)],[(18,2)],[(9,3),(37,1)],[],[(0,5),(19,2),(38,1)],[(4,4)],[(10,3),(39,1)],[(20,2)],[(40,1)],[],[(1,5),(5,4),(11,3),(21,2),(41,1)],[],[(42,1)],[(22,2)],[(12,3),(43,1)],[(6,4)],[(2,5),(23,2),(44,1)],[],[(13,3),(45,1)],[(24,2)],[(7,4),(46,1)],[],[(3,5),(14,3),(25,2),(47,1)],[(0,6)],[(48,1)],[(8,4),(26,2)],[(15,3),(49,1)],[],[(4,5),(27,2),(50,1)],[],[(1,6),(9,4),(16,3),(51,1)],[(28,2)],[(52,1)],[],[(5,5),(17,3),(29,2),(53,1)],[(10,4)],[(54,1)],[(2,6),(30,2)],[(18,3),(55,1)],[],[(6,5),(11,4),(31,2),(56,1)],[],[(0,7),(19,3),(57,1)],[(32,2)],[(3,6),(58,1)],[(12,4)],[(7,5),(20,3),(33,2),(59,1)],[],[(60,1)],[(34,2)],[(1,7),(13,4),(21,3),(61,1)],[(4,6)],[(8,5),(35,2),(62,1)],[],[(22,3),(63,1)],[(14,4),(36,2)],[(64,1)],[],[],[]
]
set_option maxRecDepth 200000 in
private def c1_bands : List Band1 := [
  { d := 19,rate := 18,bX := (-96),bY := (-96),free := [18,37,56,75,94,113,132,151],frozen := [],rX := [[0,9856,14112,14876,14876,14876,14876,14876,14876,14876,14112,9856,0],[1360,2976,2976,2976,2976,2976,2976,2976,2976,2976,2976,2976,0],[0,1616,1616,1616,1616,1520,1264,1520,1616,1616,1616,1616,0],[416,416,384,336,304,416,0,416,304,336,384,416,416],[0,4048,4048,4048,4048,3952,4048,3952,4048,4048,4048,4048,0],[880,880,880,240,880,272,0,272,880,240,880,880,880],[0,3520,3520,3520,3280,3472,3520,3472,3280,3520,3520,3520,0],[584,584,584,0,584,368,296,368,584,0,584,584,584]],rY := [[0,9856,14112,14876,14876,14876,14876,14876,14876,14876,14112,9856,0],[1360,2976,2976,2976,2976,2976,2976,2976,2976,2976,2976,2976,0],[0,1616,1616,1616,1616,1520,1264,1520,1616,1616,1616,1616,0],[512,512,480,432,400,512,0,512,400,432,480,512,512],[0,4048,4048,4048,4048,3952,4048,3952,4048,4048,4048,4048,0],[880,880,880,240,880,272,0,272,880,240,880,880,880],[0,3520,3520,3520,3280,3472,3520,3472,3280,3520,3520,3520,0],[584,584,584,0,584,512,264,512,584,0,584,584,584]],pX := [[0],[0,9856,14112,14876,14876,14876,14876,14876,14876,14876,14112,9856,0],[1360,11216,15472,17088,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17088,14112,9856,0],[1360,11216,15472,17088,18704,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,18704,17088,14112,9856,0],[1776,11632,15888,17504,19120,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19884,19120,17504,14528,10272,416],[1776,11632,15888,19936,21552,23168,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23932,23168,21552,18576,14528,10272,416],[2656,12512,16768,20816,22432,24048,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24812,24048,22432,19456,15408,11152,1296],[2656,12512,16768,20816,24336,25952,27568,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,28332,27568,25952,22976,19456,15408,11152,1296],[3240,13096,17352,21400,24920,26536,28152,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28916,28152,26536,23560,20040,15992,11736,1880]],pY := [[0],[0,9856,14112,14876,14876,14876,14876,14876,14876,14876,14112,9856,0],[1360,11216,15472,17088,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17852,17088,14112,9856,0],[1360,11216,15472,17088,18704,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,19468,18704,17088,14112,9856,0],[1872,11728,15984,17600,19216,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19980,19216,17600,14624,10368,512],[1872,11728,15984,20032,21648,23264,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,24028,23264,21648,18672,14624,10368,512],[2752,12608,16864,20912,22528,24144,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24908,24144,22528,19552,15504,11248,1392],[2752,12608,16864,20912,24432,26048,27664,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,28428,27664,26048,23072,19552,15504,11248,1392],[3336,13192,17448,21496,25016,26632,28248,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,29012,28248,26632,23656,20136,16088,11832,1976]],mX := 28916,mY := 29012 },{ d := 20,rate := 8,bX := (-96),bY := (-96),free := [19,39,59,79,99,119,139,159],frozen := [],rX := [[608,608,608,608,0,576,608,576,0,608,608,608,608],[1968,2080,2080,1968,1760,560,0,560,1760,1968,2080,2080,1968],[15976,15976,14184,9696,5168,1552,0,1296,4656,9312,14184,15976,15976],[9080,9080,9080,6512,3808,1008,0,1008,3552,6512,9080,9080,9080],[2720,2000,2000,2720,2112,608,0,608,2112,2720,2000,2000,2720],[27528,25424,27528,17440,8560,2336,0,1632,8112,17120,27528,25312,27528],[21520,21232,18448,12808,7160,2312,0,1936,6496,12240,17976,21048,21520],[14936,14936,14200,10288,5856,1968,0,1328,5344,9776,13944,14936,14936]],rY := [[608,608,320,608,0,576,608,576,0,608,320,608,608],[1968,1968,1968,1968,1760,560,0,560,1760,1968,1968,1968,1968],[15400,15400,14152,9664,5024,1664,0,1152,4768,9424,14296,15400,15400],[9592,9168,9592,7024,4064,1264,0,1008,3552,7024,9592,9168,9592],[2720,2720,2720,2720,2112,608,0,608,2112,2720,2720,2720,2720],[27576,27224,27576,17296,8608,2384,0,2064,8480,17296,27576,27224,27576],[21232,20760,18168,12528,6880,2032,0,1936,6496,12048,17784,20664,21232],[14552,14552,13688,9904,5728,1840,0,1072,4832,9392,13560,14552,14552]],pX := [[0],[608,608,608,608,0,576,608,576,0,608,608,608,608],[2576,2688,2688,2688,2688,2688,2656,2688,2688,2656,2688,2688,2688,2688,2688,2656,2688,2688,2656,2688,2688,2688,2688,2688,2576],[18552,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18664,18552],[27632,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27744,27632],[30352,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30464,30352],[57880,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57992,57880],[79400,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79512,79400],[94336,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94448,94336]],pY := [[0],[608,608,320,608,0,576,608,576,0,608,320,608,608],[2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576,2576],[17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976,17976],[27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568,27568],[30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288,30288],[57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864,57864],[79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096,79096],[93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648,93648]],mX := 94448,mY := 93648 },{ d := 21,rate := 12,bX := (-96),bY := (-96),free := [20,41,62,83,104,125,146],frozen := [167],rX := [[0,928,704,480,928,688,688,688,928,480,704,928,0],[3024,3024,2656,3024,2144,848,0,656,2144,3024,2656,3024,3024],[2784,2784,2784,1680,1632,240,0,240,1632,1680,2784,2784,2784],[16278,16278,13681,8854,4307,947,0,2651,8219,17206,21307,25675,26603],[6368,6368,6264,5376,3232,1024,0,1024,3232,5376,6264,6368,6368],[19024,19024,16600,11400,6176,1832,0,1928,6272,11400,16600,19024,19024],[352,352,352,0,352,352,304,352,352,0,352,352,352]],rY := [[0,912,912,688,912,688,688,672,912,688,912,912,0],[3120,3120,2752,3120,2240,848,0,656,2240,3120,2896,3120,3120],[3072,3072,3072,1968,1920,528,0,528,1920,1968,3072,3072,3072],[15899,15899,13317,8489,4038,678,0,2617,7955,16811,21374,25608,26520],[6368,6368,6264,5376,3248,1024,0,1024,3248,5376,6264,6368,6368],[18736,18736,16312,11112,5984,1640,0,1640,5984,11112,16312,18736,18736],[496,496,496,144,496,496,496,496,496,0,496,496,496]],pX := [[0],[0,928,704,480,928,688,688,688,928,480,704,928,0],[3024,3952,3952,3728,3952,3952,3712,3952,3952,3952,3952,3952,3952,3952,3952,3952,3952,3952,3712,3952,3952,3728,3952,3952,3024],[5808,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,6736,5808],[22086,23014,23014,23014,23014,23014,23014,23014,23014,23014,27115,31483,32411,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,33339,32411],[28454,29382,29382,29382,29382,29382,29382,29382,29382,29382,33483,37851,38779,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,39707,38779],[47478,48406,48406,48406,48406,48406,48406,48406,48406,48406,52507,56875,57803,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,58731,57803],[47830,48758,48758,48758,48758,48758,48758,48758,48758,48758,52859,57227,58155,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,59083,58155]],pY := [[0],[0,912,912,688,912,688,688,672,912,688,912,912,0],[3120,4032,4032,4032,4032,4032,3808,4032,4032,4032,4032,4032,4032,4032,4032,4032,4032,4032,3808,4032,4032,4032,4032,4032,3120],[6192,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,7104,6192],[22091,23003,23003,23003,23003,23003,23003,23003,23003,23003,27566,31800,32712,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,33624,32712],[28459,29371,29371,29371,29371,29371,29371,29371,29371,29371,33934,38168,39080,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39992,39080],[47195,48107,48107,48107,48107,48107,48107,48107,48107,48107,52670,56904,57816,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,58728,57816],[47691,48603,48603,48603,48603,48603,48603,48603,48603,48603,53166,57400,58312,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,59224,58312]],mX := 59083,mY := 59224 },{ d := 22,rate := 10,bX := (-84),bY := (-84),free := [21,43,65,87,109,131,153],frozen := [],rX := [[0,2816,2816,2816,2480,2816,2800,2816,2496,2816,2816,2816,0],[432,96,96,96,0,416,432,416,16,96,112,112,432],[3472,3472,3104,3472,2272,752,0,656,2272,3472,3168,3472,3472],[912,912,520,32,912,352,32,352,912,0,512,912,912],[3120,2752,2944,3120,2192,624,0,600,2192,3120,2944,2776,3120],[14920,14920,13736,9584,5056,1424,0,1264,5216,9744,13896,14920,14920],[3992,3992,3952,3992,2304,576,0,576,2304,3992,3952,3992,3992]],rY := [[0,2816,2800,2800,2480,2816,2800,2816,2480,2800,2800,2816,0],[552,440,0,424,104,520,552,520,88,424,440,440,552],[3472,3472,3104,3472,2272,752,0,656,2336,3472,3168,3472,3472],[896,880,464,0,896,320,16,320,896,0,464,896,896],[3120,2112,2280,3120,2192,624,0,576,2192,3120,2280,2112,3120],[14792,14792,13656,9488,5104,1472,0,1312,5216,9584,13768,14792,14792],[3992,3992,3952,3992,2304,576,0,576,2304,3992,3952,3992,3992]],pX := [[0],[0,2816,2816,2816,2480,2816,2800,2816,2496,2816,2816,2816,0],[432,3248,3248,3248,2912,3248,3232,3248,3248,3248,3248,3248,3232,3248,3248,3248,3248,3248,3232,3248,2928,3248,3248,3248,432],[3904,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,6720,3904],[4816,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,7632,4816],[7936,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,10752,7936],[22856,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,25672,22856],[26848,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,29664,26848]],pY := [[0],[0,2816,2800,2800,2480,2816,2800,2816,2480,2800,2800,2816,0],[552,3368,3352,3352,3240,3368,3352,3368,3352,3352,3352,3368,3352,3368,3352,3352,3352,3368,3352,3368,3240,3352,3352,3368,552],[4024,6840,6840,6824,6840,6840,6840,6840,6840,6824,6840,6840,6840,6840,6840,6824,6840,6840,6840,6840,6840,6824,6840,6840,6840,6840,6840,6824,6840,6840,6840,6840,6840,6824,6840,6840,4024],[4920,7736,7736,7720,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,7736,4920],[8040,10856,10856,10840,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,10856,8040],[22832,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,25648,22832],[26824,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,29640,26824]],mX := 29664,mY := 29640 },{ d := 23,rate := 22,bX := (-84),bY := (-84),free := [22,45,68,91,114,137,160],frozen := [],rX := [[0,9416,13312,13796,13776,13796,13756,13796,13776,13796,13312,9416,0],[0,2728,2708,2728,2708,2728,2716,2728,2708,2728,2708,2728,0],[0,984,964,656,984,544,696,544,984,656,964,984,0],[196,332,332,332,244,0,196,0,244,332,332,332,196],[0,3608,3608,3608,3408,3552,3608,3552,3408,3608,3608,3608,0],[800,736,736,444,800,232,0,232,800,444,736,736,800],[0,2904,2904,2904,2488,2896,2904,2896,2488,2904,2904,2904,0]],rY := [[0,9416,13312,13796,13776,13796,13756,13796,13776,13796,13312,9416,0],[0,2728,2688,2708,2688,2728,2716,2728,2708,2708,2708,2728,0],[0,984,964,640,984,544,696,544,984,656,964,984,0],[176,196,144,196,108,0,196,0,88,196,144,196,196],[0,3608,3608,3608,3408,3552,3608,3552,3408,3608,3608,3608,0],[800,800,800,424,800,232,0,232,800,460,800,800,800],[0,2904,2904,2904,2488,2896,2904,2896,2488,2904,2904,2904,0]],pX := [[0],[0,9416,13312,13796,13776,13796,13756,13796,13776,13796,13312,9416,0],[0,9416,13312,16040,16524,16504,16524,16504,16524,16512,16524,16512,16524,16512,16524,16512,16524,16504,16524,16504,16524,16040,13312,9416,0],[0,9416,13312,16040,17024,17508,17488,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17488,17508,17024,16040,13312,9416,0],[196,9612,13508,16236,17220,17704,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17840,17704,17220,16236,13508,9612,196],[196,9612,13508,17116,19844,20828,21312,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21448,21312,20828,19844,17116,13508,9612,196],[996,10412,14308,17916,20644,21628,22112,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22248,22112,21628,20644,17916,14308,10412,996],[996,10412,14308,17916,20820,23548,24532,25016,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25152,25016,24532,23548,20820,17916,14308,10412,996]],pY := [[0],[0,9416,13312,13796,13776,13796,13756,13796,13776,13796,13312,9416,0],[0,9416,13312,16040,16524,16504,16524,16484,16524,16512,16524,16512,16524,16512,16524,16512,16524,16504,16524,16504,16524,16040,13312,9416,0],[0,9416,13312,16040,17024,17508,17488,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17508,17488,17508,17024,16040,13312,9416,0],[176,9592,13488,16216,17200,17684,17704,17684,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17704,17220,16236,13508,9612,196],[176,9592,13488,17096,19824,20808,21292,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,21312,20828,19844,17116,13508,9612,196],[976,10392,14288,17896,20624,21608,22092,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,22112,21628,20644,17916,14308,10412,996],[976,10392,14288,17896,20800,23528,24512,24996,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,25016,24532,23548,20820,17916,14308,10412,996]],mX := 25152,mY := 25016 },{ d := 24,rate := 8,bX := (-84),bY := (-84),free := [23,47,71,95,119,143],frozen := [167],rX := [[1328,1296,1232,384,1056,384,0,384,1056,384,1232,1296,1328],[4824,4776,4728,4488,2848,832,0,832,2848,4504,4728,4760,4824],[13616,13584,12168,8784,5312,1656,0,1112,4704,8368,12168,13584,13616],[9944,9896,9848,7392,4128,1152,0,1152,4128,7296,9848,9880,9944],[480,432,384,224,128,32,0,32,128,224,384,416,480],[28424,25920,21240,14040,7360,2200,0,1240,6592,13464,20856,25840,28424]],rY := [[1328,1296,1232,384,1056,384,0,384,1056,384,1232,1296,1328],[4824,4792,4728,4416,2848,832,0,832,2848,4520,4728,4760,4824],[13632,13600,12184,8800,5328,1512,0,1128,4560,8224,12184,13600,13632],[9944,9448,9848,7296,4128,1152,0,1152,4128,7296,9848,9880,9944],[384,320,288,128,32,0,32,0,32,128,288,224,384],[28464,26016,21240,14040,7360,2200,0,1336,6688,13560,20952,25920,28464]],pX := [[0],[1328,1296,1232,384,1056,384,0,384,1056,384,1232,1296,1328],[6152,6120,6072,6024,5960,5832,5784,5544,5880,5832,6056,6120,6152,6120,6056,5816,5880,5560,5784,5816,5960,6024,6056,6120,6152],[19768,19736,19704,19656,19608,19544,19416,19368,19496,19464,19672,19736,19768,19736,19704,19640,19576,19464,19400,19464,19576,19640,19704,19736,19768,19736,19672,19464,19496,19368,19400,19544,19608,19640,19704,19736,19768],[29712,29680,29648,29600,29552,29504,29456,29392,29440,29408,29616,29680,29712,29680,29648,29600,29552,29488,29424,29408,29520,29584,29648,29680,29712,29680,29648,29584,29520,29408,29424,29488,29552,29584,29648,29680,29712,29680,29616,29408,29440,29392,29456,29488,29552,29584,29648,29680,29712],[30192,30160,30128,30080,30032,29984,29936,29888,29920,29936,30096,30160,30192,30160,30128,30080,30032,29984,29936,29888,30000,30064,30128,30160,30192,30160,30128,30080,30032,29968,29904,29968,30032,30064,30128,30160,30192,30160,30128,30064,30000,29888,29936,29968,30032,30064,30128,30160,30192,30160,30096,29936,29920,29872,29936,29968,30032,30064,30128,30160,30192],[58616,58584,58552,58504,58456,58408,58360,58312,58344,58360,58520,58584,58616,58584,58552,58504,58456,58408,58360,58312,58424,58488,58552,58584,58616,58584,58552,58504,58456,58408,58360,58392,58456,58488,58552,58584,58616,58584,58552,58504,58456,58392,58360,58392,58456,58488,58552,58584,58616,58584,58552,58488,58424,58312,58360,58392,58456,58488,58552,58584,58616,58584,58520,58360,58344,58296,58360,58392,58456,58488,58552,58584,58616]],pY := [[0],[1328,1296,1232,384,1056,384,0,384,1056,384,1232,1296,1328],[6152,6120,6088,6024,5960,5848,5784,5472,5880,5848,6056,6120,6152,6120,6056,5816,5880,5576,5784,5816,5960,6024,6056,6120,6152],[19784,19752,19720,19688,19624,19560,19448,19384,19512,19480,19688,19752,19784,19752,19720,19656,19592,19480,19416,19480,19592,19656,19720,19752,19784,19752,19688,19480,19512,19384,19416,19560,19624,19656,19720,19752,19784],[29728,29696,29664,29632,29568,29536,29472,29408,29456,29424,29632,29696,29728,29696,29664,29632,29568,29504,29440,29424,29536,29600,29664,29696,29728,29696,29664,29600,29536,29424,29440,29504,29568,29600,29664,29696,29728,29696,29632,29424,29456,29408,29472,29504,29568,29600,29664,29696,29728],[30112,30080,30048,30016,29952,29920,29856,29824,29840,29856,30016,30080,30112,30080,30048,30016,29952,29920,29856,29808,29920,29984,30048,30080,30112,30080,30048,30016,29952,29888,29824,29888,29952,29984,30048,30080,30112,30080,30048,29984,29920,29808,29856,29888,29952,29984,30048,30080,30112,30080,30016,29856,29840,29792,29856,29888,29952,29984,30048,30080,30112],[58576,58544,58512,58480,58416,58384,58320,58288,58304,58320,58480,58544,58576,58544,58512,58480,58416,58384,58320,58288,58384,58448,58512,58544,58576,58544,58512,58480,58416,58384,58320,58352,58416,58448,58512,58544,58576,58544,58512,58480,58416,58352,58320,58352,58416,58448,58512,58544,58576,58544,58512,58448,58384,58272,58320,58352,58416,58448,58512,58544,58576,58544,58480,58320,58304,58256,58320,58352,58416,58448,58512,58544,58576]],mX := 58360,mY := 58320 },{ d := 25,rate := 20,bX := (-72),bY := (-72),free := [24,49,74,99,124,149],frozen := [],rX := [[0,5104,5504,5504,5504,5504,5392,5504,5504,5504,5504,5104,0],[496,384,0,384,224,496,480,496,224,384,0,384,496],[2192,2592,2592,1824,1696,544,0,544,1696,1824,2592,2592,2192],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,5104,5504,5504,5504,5504,5424,5504,5504,5504,5504,5104,0],[16184,16184,15624,10032,5440,1392,0,1552,5600,10192,14840,16184,16184]],rY := [[0,5104,5472,5472,5472,5472,5392,5472,5472,5472,5472,5104,0],[640,160,0,160,368,640,624,640,368,160,0,160,640],[2192,2560,2560,1824,1696,544,0,544,1696,1824,2560,2560,2192],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,5104,5504,5504,5504,5504,5424,5504,5504,5504,5504,5104,0],[15480,15480,14760,9648,5216,1328,0,1328,5216,9648,14136,15480,15480]],pX := [[0],[0,5104,5504,5504,5504,5504,5392,5504,5504,5504,5504,5104,0],[496,5600,6000,6000,6000,6000,5888,6000,6000,6000,6000,6000,6000,6000,6000,6000,6000,6000,5888,6000,6000,6000,6000,5600,496],[2688,7792,8192,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8192,7792,2688],[2688,7792,8192,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8592,8192,7792,2688],[2688,7792,12896,13296,13696,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,14096,13696,13296,12896,7792,2688],[18872,23976,29080,29480,29880,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,30280,29880,29480,29080,23976,18872]],pY := [[0],[0,5104,5472,5472,5472,5472,5392,5472,5472,5472,5472,5104,0],[640,5744,6112,6112,6112,6112,6032,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6032,6112,6112,6112,6112,5744,640],[2832,7936,8304,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8304,7936,2832],[2832,7936,8304,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8672,8304,7936,2832],[2832,7936,13040,13440,13808,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,14176,13808,13440,13040,7936,2832],[18312,23416,28520,28920,29288,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29656,29288,28920,28520,23416,18312]],mX := 30280,mY := 29656 },{ d := 26,rate := 12,bX := (-72),bY := (-72),free := [25,51,77,103,129,155],frozen := [],rX := [[0,2464,2416,2416,2224,2464,2416,2464,2224,2416,2416,2464,0],[560,368,0,64,368,560,528,560,368,64,368,368,560],[4608,4656,4408,4336,2736,880,0,896,2720,4336,4424,4656,4592],[1184,1136,736,624,1184,368,0,368,1184,624,736,1136,1184],[3072,3024,2848,3072,2208,480,0,480,2208,3072,2848,3024,3072],[16008,16008,14712,10272,5536,1504,0,1312,5152,9888,14520,16008,16008]],rY := [[0,2464,2464,2464,2224,2464,2416,2464,2224,2464,2464,2464,0],[544,304,304,0,352,544,512,544,352,0,304,304,544],[4720,4720,4536,4464,2848,1008,0,1008,2848,4528,4536,4720,4720],[1184,1184,784,624,1184,368,0,368,1184,624,784,1184,1184],[3072,3024,2848,3072,2208,480,0,480,2208,3072,2848,3024,3072],[15240,15240,13944,9696,5152,1504,0,1312,4768,9312,13752,15240,15240]],pX := [[0],[0,2464,2416,2416,2224,2464,2416,2464,2224,2416,2416,2464,0],[560,3024,2976,2976,2784,3024,3024,3024,3024,2976,3024,3024,3024,3024,3024,2976,3024,3024,3024,3024,2784,2976,2976,3024,560],[5168,7632,7680,7632,7632,7632,7680,7680,7680,7680,7632,7680,7680,7680,7680,7680,7680,7680,7680,7680,7680,7680,7680,7680,7680,7680,7632,7680,7680,7680,7680,7616,7632,7632,7680,7616,5152],[6352,8816,8864,8816,8816,8816,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8864,8800,8816,8816,8864,8800,6336],[9424,11888,11936,11888,11888,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11936,11888,11888,11936,11872,9408],[25432,27896,27944,27944,27896,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27944,27896,27944,27944,27880,25416]],pY := [[0],[0,2464,2464,2464,2224,2464,2416,2464,2224,2464,2464,2464,0],[544,3008,3008,3008,2768,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,2768,3008,3008,3008,544],[5264,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,7728,5264],[6448,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,8912,6448],[9520,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,11984,9520],[24760,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,27224,24760]],mX := 27944,mY := 27224 },{ d := 27,rate := 18,bX := (-72),bY := (-72),free := [26,53,80,107,134,161],frozen := [],rX := [[0,1760,1704,1704,1712,1760,1648,1760,1712,1704,1704,1760,0],[1464,1424,1472,1320,1472,488,0,488,1472,1320,1472,1424,1464],[1200,1248,1200,1248,448,216,0,216,448,1248,1200,1248,1200],[11592,11520,11592,8280,4672,1384,0,1384,4672,8280,11592,11520,11592],[2832,2120,2184,2880,2080,640,0,640,2080,2880,2184,2120,2832],[4488,4416,4488,4128,2768,704,0,704,2768,4128,4488,4416,4488]],rY := [[0,1760,1704,1704,1712,1760,1648,1760,1712,1704,1704,1760,0],[1464,1424,1472,1320,1472,488,0,488,1472,1320,1472,1424,1464],[1632,1680,1384,1680,880,648,0,648,880,1680,1384,1680,1632],[11592,11520,11592,8280,4672,1384,0,1384,4672,8280,11592,11520,11592],[2832,2744,2808,2880,2080,640,0,640,2080,2880,2808,2760,2832],[4056,3984,4056,3696,2336,704,0,704,2336,3696,4056,3984,4056]],pX := [[0],[0,1760,1704,1704,1712,1760,1648,1760,1712,1704,1704,1760,0],[1464,3224,3184,3232,3176,3232,3184,3232,3184,3232,3184,3232,3184,3232,3184,3232,3184,3232,3184,3232,3176,3232,3184,3224,1464],[2664,4424,4472,4432,4480,4432,4480,4432,4480,4432,4480,4432,4480,4432,4480,4432,4480,4432,4480,4432,4480,4432,4480,4432,4480,4432,4480,4432,4480,4432,4480,4432,4480,4432,4472,4424,2664],[14256,16016,16064,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16072,16024,16064,16016,14256],[17088,18848,18896,18856,18904,18944,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18952,18904,18944,18904,18856,18896,18848,17088],[21576,23336,23384,23344,23392,23432,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23432,23392,23344,23384,23336,21576]],pY := [[0],[0,1760,1704,1704,1712,1760,1648,1760,1712,1704,1704,1760,0],[1464,3224,3184,3232,3176,3232,3184,3232,3184,3232,3184,3232,3184,3232,3184,3232,3184,3232,3184,3232,3176,3232,3184,3224,1464],[3096,4856,4904,4864,4912,4864,4912,4864,4912,4864,4912,4864,4912,4864,4912,4864,4912,4864,4912,4864,4912,4864,4912,4864,4912,4864,4912,4864,4912,4864,4912,4864,4912,4864,4904,4856,3096],[14688,16448,16496,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16504,16456,16496,16448,14688],[17520,19280,19328,19288,19336,19376,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19384,19336,19376,19336,19288,19328,19280,17520],[21576,23336,23384,23344,23392,23432,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23440,23392,23432,23392,23344,23384,23336,21576]],mX := 23392,mY := 23392 },{ d := 28,rate := 12,bX := (-72),bY := (-72),free := [27,55,83,111,139],frozen := [167],rX := [[45,93,0,96,115,389,227,307,67,96,0,274,45],[1748,1796,2041,2400,1952,608,0,608,1952,2521,2385,2440,2713],[1240,1288,1533,1440,1347,1443,1942,2139,2235,0,2931,3027,3675],[5520,5869,6264,5280,3232,928,0,928,3232,5280,6304,6323,6597],[576,432,192,48,0,48,192,144,192,336,576,720,960]],rY := [[186,93,0,96,218,448,368,448,208,96,0,256,336],[1709,1939,2170,2400,1952,608,0,608,1952,2400,2554,2634,2714],[1042,1272,1503,1410,1317,1413,1644,1874,2104,0,2565,2796,3460],[5602,5832,6264,5280,3232,928,0,928,3232,5280,6264,6408,6597],[480,432,192,48,0,48,192,144,192,336,576,720,864]],pX := [[0],[45,93,0,96,115,389,227,307,67,96,0,274,45],[1793,1841,2086,2445,2493,2400,2496,2515,2789,2627,2707,2521,2758,2806,2910,2809,2829,3102,2940,3020,2795,2809,2714,2987,2758],[3033,3081,3326,3685,3733,3978,4026,3933,4029,4387,4724,4820,5468,5516,5761,6120,6168,6075,6171,6190,6464,6302,6382,6196,6433,6481,6585,6484,6504,6777,6615,6695,6470,6484,6389,6662,6433],[8553,8902,9297,9345,9590,9949,9997,10242,10290,10197,10293,10651,10988,11337,11732,11780,12025,12384,12432,12339,12435,12454,12728,12566,12646,12460,12697,12745,12849,12748,12768,13041,13061,12959,12979,12793,13030,13078,13182,13081,13101,13374,13212,13292,13067,13081,12986,13259,13030],[9129,9478,9873,9921,10166,10525,10573,10818,10866,10773,10869,11227,11564,11913,12308,12356,12601,12960,13008,12915,13011,13030,13304,13160,13222,13078,13273,13321,13425,13344,13392,13617,13637,13535,13688,13526,13606,13654,13758,13705,13809,13950,13806,14001,14021,13919,13939,13835,13990,14038,14142,14041,14094,14334,14172,14252,14027,14041,13979,14219,13990]],pY := [[0],[186,93,0,96,218,448,368,448,208,96,0,256,336],[1895,2125,2356,2586,2493,2400,2496,2618,2848,2768,2848,2820,2900,2807,2848,3002,3082,3162,3082,3162,2922,2810,2890,2970,3050],[2937,3167,3398,3628,3859,4089,3996,3903,4000,4230,4460,4691,5355,5585,5816,6046,5953,5860,5956,6078,6308,6228,6308,6280,6360,6267,6308,6462,6542,6622,6542,6622,6382,6270,6350,6430,6510],[8539,8769,9201,9431,9662,9892,10123,10353,10260,10167,10264,10494,10957,11187,11619,11849,12080,12310,12217,12124,12220,12342,12572,12492,12572,12544,12624,12643,12572,12726,12806,12886,12905,12886,12905,12877,12957,12864,12905,13059,13139,13219,13139,13219,12979,12867,12947,13027,13107],[9019,9249,9681,9911,10142,10372,10603,10833,10785,10692,10744,10974,11437,11667,12099,12329,12560,12790,12742,12649,12700,12822,13052,13004,13052,13024,13104,13123,13075,13206,13286,13366,13385,13366,13436,13357,13437,13408,13488,13539,13619,13699,13670,13750,13769,13750,13769,13741,13821,13728,13779,13923,14003,14083,14003,14083,13843,13731,13811,13891,13971]],mX := 13606,mY := 13437 },{ d := 29,rate := 28,bX := (-60),bY := (-60),free := [28,57,86,115,144],frozen := [],rX := [[0,10032,14432,15308,15324,15308,15324,15308,15324,15308,14432,10032,0],[0,3760,3760,3760,3760,3760,3760,3760,3760,3760,3760,3760,0],[0,5104,5472,5472,5472,5472,5360,5472,5472,5472,5472,5104,0],[0,736,736,512,736,464,368,464,736,512,736,736,0],[0,4224,4224,4144,4224,4112,4224,4112,4224,4144,4224,4224,0]],rY := [[0,10032,14432,15308,15324,15308,15324,15308,15324,15308,14432,10032,0],[0,3760,3760,3760,3760,3760,3760,3760,3760,3760,3760,3760,0],[0,5104,5472,5472,5472,5472,5360,5472,5472,5472,5472,5104,0],[0,368,368,144,368,96,368,96,368,144,368,368,0],[0,4224,4304,4224,4304,4112,4224,4192,4304,4224,4304,4224,0]],pX := [[0],[0,10032,14432,15308,15324,15308,15324,15308,15324,15308,14432,10032,0],[0,10032,14432,18192,19068,19084,19084,19084,19084,19084,19084,19084,19084,19084,19084,19084,19084,19084,19084,19084,19068,18192,14432,10032,0],[0,10032,15136,19536,23296,24172,24540,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24540,24172,23296,19536,15136,10032,0],[0,10032,15136,19536,23296,24172,24908,25276,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25292,25276,24908,24172,23296,19536,15136,10032,0],[0,10032,15136,19536,23760,27520,28396,29132,29500,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29516,29500,29132,28396,27520,23760,19536,15136,10032,0]],pY := [[0],[0,10032,14432,15308,15324,15308,15324,15308,15324,15308,14432,10032,0],[0,10032,14432,18192,19068,19084,19084,19084,19084,19084,19084,19084,19084,19084,19084,19084,19084,19084,19084,19084,19068,18192,14432,10032,0],[0,10032,15136,19536,23296,24172,24540,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24556,24540,24172,23296,19536,15136,10032,0],[0,10032,15136,19536,23296,24172,24540,24908,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24924,24908,24540,24172,23296,19536,15136,10032,0],[0,10032,15136,19536,23760,27520,28396,28764,29132,29212,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29228,29212,29132,28764,28396,27520,23760,19536,15136,10032,0]],mX := 29516,mY := 29228 },{ d := 30,rate := 8,bX := (-60),bY := (-60),free := [29,59,89,119,149],frozen := [],rX := [[2320,2336,2176,1968,1760,560,0,560,1760,1968,2176,2336,2320],[1088,992,784,576,368,16,0,16,368,576,784,992,1088],[15280,15184,14280,9960,4784,1208,0,1208,4784,9960,14280,15184,15280],[1136,976,880,464,368,208,0,336,624,720,880,1040,1136],[1264,1168,0,784,688,656,688,656,688,784,944,1168,1264]],rY := [[2320,2224,2064,1968,1760,560,0,560,1760,1968,2064,2224,2320],[1760,1664,912,704,608,0,96,256,352,560,768,1664,1760],[15616,15520,14616,10296,5120,1544,0,1544,5120,10296,14624,15520,15616],[800,640,544,384,224,128,32,0,288,384,544,704,800],[944,848,0,464,368,336,304,336,368,464,624,848,944]],pX := [[0],[2320,2336,2176,1968,1760,560,0,560,1760,1968,2176,2336,2320],[3408,3424,3328,3168,2960,2752,2544,2336,2848,3056,3264,3424,3408,3424,3264,3056,2848,2336,2544,2752,2960,3168,3328,3424,3408],[18688,18704,18608,18512,18352,18144,17936,17728,18128,18336,18544,18704,18688,18704,18608,18448,18240,18032,17824,18032,18240,18448,18608,18704,18688,18704,18544,18336,18128,17728,17936,18144,18352,18512,18608,18704,18688],[19824,19840,19744,19648,19488,19392,19232,19024,19312,19472,19680,19840,19824,19840,19744,19648,19488,19328,19168,19328,19424,19584,19744,19840,19824,19840,19744,19584,19424,19216,19232,19328,19488,19648,19744,19840,19824,19840,19680,19472,19264,19136,19232,19392,19552,19648,19744,19840,19824],[21088,21104,21008,20912,20816,20656,20560,20528,20576,20736,20944,21104,21088,21104,21008,20912,20816,20656,20512,20592,20688,20848,21008,21104,21088,21104,21008,20912,20752,20592,20512,20592,20752,20912,21008,21104,21088,21104,21008,20848,20688,20528,20512,20656,20816,20912,21008,21104,21088,21104,20944,20736,20528,20528,20560,20720,20816,20912,21008,21104,21088]],pY := [[0],[2320,2224,2064,1968,1760,560,0,560,1760,1968,2064,2224,2320],[4080,3984,3888,3728,3632,3424,2672,2576,3520,3728,3824,3984,4080,3984,3824,3728,3520,2320,2528,3424,3632,3728,3888,3984,4080],[19696,19600,19504,19408,19248,19152,18944,18192,19136,19344,19440,19600,19696,19600,19504,19344,19248,19040,18288,19040,19248,19344,19504,19600,19696,19600,19440,19344,19136,18048,18944,19152,19248,19408,19504,19600,19696],[20496,20400,20304,20208,20048,19952,19792,19696,19984,20144,20240,20400,20496,20400,20304,20208,20048,19952,19792,19888,20048,20144,20304,20400,20496,20400,20304,20144,20048,19888,19792,19952,20048,20208,20304,20400,20496,20400,20240,20144,19936,19824,19856,19952,20112,20208,20304,20400,20496],[21440,21344,21248,21152,21056,20896,20800,20832,20928,21088,21184,21344,21440,21344,21248,21152,21056,20896,20800,20832,20992,21088,21248,21344,21440,21344,21248,21152,20992,20896,20800,20896,20992,21152,21248,21344,21440,21344,21248,21088,20992,20832,20800,20896,21056,21152,21248,21344,21440,21344,21184,21088,20880,20832,20800,20960,21056,21152,21248,21344,21440]],mX := 20624,mY := 20864 },{ d := 31,rate := 30,bX := (-60),bY := (-60),free := [30,61,92,123,154],frozen := [],rX := [[0,9592,13632,14228,14204,14228,14204,14228,14204,14228,13632,9592,0],[0,3136,3160,3184,2872,3184,3160,3184,2872,3184,3160,3136,0],[0,4664,4888,4864,4888,4768,4744,4768,4888,4864,4888,4672,0],[232,456,528,456,432,0,192,0,432,456,528,456,240],[0,3784,3760,3784,3664,3688,3760,3688,3664,3784,3760,3784,0]],rY := [[0,9592,13632,14228,14204,14228,14204,14228,14204,14228,13632,9592,0],[0,3136,3112,3136,2800,3136,3112,3136,2800,3136,3112,3136,0],[0,4664,4800,4744,4800,4680,4744,4680,4800,4744,4800,4664,0],[272,408,448,408,432,0,280,0,432,408,448,408,272],[0,3784,3760,3784,3664,3688,3760,3688,3664,3784,3760,3784,0]],pX := [[0],[0,9592,13632,14228,14204,14228,14204,14228,14204,14228,13632,9592,0],[0,9592,13632,16768,17364,17388,17412,17388,17412,17388,17412,17388,17412,17388,17412,17388,17412,17388,17412,17388,17364,16768,13632,9592,0],[0,9592,14256,18296,21432,22028,22252,22276,22300,22276,22300,22276,22300,22276,22300,22276,22300,22276,22300,22276,22300,22276,22300,22276,22300,22276,22300,22276,22300,22276,22252,22036,21440,18304,14264,9592,0],[232,9824,14488,18528,21664,22260,22484,22708,22780,22804,22828,22804,22828,22804,22828,22804,22828,22804,22828,22804,22828,22804,22828,22804,22828,22804,22828,22804,22828,22804,22828,22804,22828,22804,22828,22804,22828,22804,22828,22804,22780,22708,22492,22276,21680,18544,14504,9832,240],[232,9824,14488,18528,22312,25448,26044,26268,26492,26564,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26612,26588,26564,26492,26276,26060,25464,22328,18544,14504,9832,240]],pY := [[0],[0,9592,13632,14228,14204,14228,14204,14228,14204,14228,13632,9592,0],[0,9592,13632,16768,17364,17340,17364,17340,17364,17340,17364,17340,17364,17340,17364,17340,17364,17340,17364,17340,17364,16768,13632,9592,0],[0,9592,14256,18296,21432,22028,22164,22140,22164,22140,22164,22140,22164,22140,22164,22140,22164,22140,22164,22140,22164,22140,22164,22140,22164,22140,22164,22140,22164,22140,22164,22028,21432,18296,14256,9592,0],[272,9864,14528,18568,21704,22300,22436,22572,22612,22588,22612,22588,22612,22588,22612,22588,22612,22588,22612,22588,22612,22588,22612,22588,22612,22588,22612,22588,22612,22588,22612,22588,22612,22588,22612,22588,22612,22588,22612,22588,22612,22572,22436,22300,21704,18568,14528,9864,272],[272,9864,14528,18568,22352,25488,26084,26220,26356,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26372,26396,26356,26220,26084,25488,22352,18568,14528,9864,272]],mX := 26588,mY := 26372 },{ d := 32,rate := 16,bX := (-60),bY := (-60),free := [31,63,95,127,159],frozen := [],rX := [[528,656,496,656,0,560,656,560,0,656,496,656,528],[336,240,336,0,336,336,304,336,336,0,336,272,336],[96,0,96,0,96,96,96,96,96,96,96,32,96],[752,720,592,0,752,752,464,752,752,0,592,752,752],[1024,1024,576,256,64,0,64,128,320,512,704,1024,1024]],rY := [[528,656,656,656,0,560,656,560,0,656,656,656,528],[480,480,480,0,480,480,480,480,480,144,480,480,480],[400,400,400,400,400,400,400,400,400,400,400,0,400],[656,656,592,0,656,656,368,656,656,144,592,656,656],[960,960,640,320,128,64,0,64,256,448,640,960,960]],pX := [[0],[528,656,496,656,0,560,656,560,0,656,496,656,528],[864,992,896,992,896,992,992,992,992,992,992,992,960,992,992,992,992,992,992,992,928,992,928,992,864],[960,1088,992,1088,992,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1088,1024,1088,960],[1712,1840,1808,1840,1808,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1840,1712],[2736,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2736]],pY := [[0],[528,656,656,656,0,560,656,560,0,656,656,656,528],[1008,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1136,1008],[1408,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1536,1408],[2064,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2192,2064],[3024,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3152,3024]],mX := 2864,mY := 3152 },{ d := 33,rate := 20,bX := (-60),bY := (-60),free := [32,65,98,131,164],frozen := [],rX := [[0,808,704,432,776,416,712,416,776,432,712,808,0],[96,128,96,64,96,64,32,0,96,64,32,128,96],[472,440,296,0,368,440,304,440,368,0,296,440,472],[752,720,480,240,160,80,0,80,0,80,320,720,752],[6224,6144,6224,5088,3136,904,0,904,3136,5064,6224,6144,6224]],rY := [[0,808,776,432,776,416,712,416,776,432,776,808,0],[96,128,96,64,96,64,32,0,32,64,32,128,96],[472,440,296,0,368,440,304,440,368,0,296,440,472],[752,720,432,192,112,32,0,32,0,80,320,720,752],[6224,6144,6224,5064,3136,904,0,904,3136,5064,6224,6144,6224]],pX := [[0],[0,808,704,432,776,416,712,416,776,432,712,808,0],[96,904,936,904,872,904,872,840,872,904,872,904,936,904,872,904,872,840,808,904,872,840,936,904,96],[568,1376,1408,1376,1344,1376,1344,1376,1344,1376,1344,1376,1408,1376,1408,1376,1344,1376,1344,1376,1344,1376,1408,1376,1408,1376,1344,1376,1344,1376,1344,1376,1344,1376,1408,1376,568],[1320,2128,2160,2128,2096,2128,2096,2128,2096,2128,2096,2128,2160,2128,2160,2128,2096,2128,2096,2128,2096,2128,2160,2128,2160,2128,2160,2128,2096,2128,2096,2128,2096,2128,2160,2128,2160,2128,2096,2128,2096,2128,2096,2128,2096,2128,2160,2128,1320],[7544,8352,8384,8352,8384,8352,8320,8352,8320,8352,8320,8352,8384,8352,8384,8352,8384,8352,8320,8352,8320,8352,8384,8352,8384,8352,8384,8352,8384,8352,8320,8352,8384,8352,8384,8352,8384,8352,8384,8352,8320,8352,8320,8352,8384,8352,8384,8352,8384,8352,8320,8352,8320,8352,8320,8352,8384,8352,8384,8352,7544]],pY := [[0],[0,808,776,432,776,416,712,416,776,432,776,808,0],[96,904,936,904,872,904,872,840,872,904,872,904,936,904,872,904,872,840,808,904,872,904,936,904,96],[568,1376,1408,1376,1344,1376,1344,1376,1344,1376,1344,1376,1408,1376,1408,1376,1344,1376,1344,1376,1344,1376,1408,1376,1408,1376,1344,1376,1344,1376,1344,1376,1344,1376,1408,1376,568],[1320,2128,2160,2128,2096,2128,2096,2128,2096,2128,2096,2128,2160,2128,2160,2128,2096,2128,2096,2128,2096,2128,2160,2128,2160,2128,2160,2128,2096,2128,2096,2128,2096,2128,2160,2128,2160,2128,2096,2128,2096,2128,2096,2128,2096,2128,2160,2128,1320],[7544,8352,8384,8352,8384,8352,8320,8352,8320,8352,8320,8352,8384,8352,8384,8352,8384,8352,8320,8352,8320,8352,8384,8352,8384,8352,8384,8352,8384,8352,8320,8352,8384,8352,8384,8352,8384,8352,8384,8352,8320,8352,8320,8352,8384,8352,8384,8352,8384,8352,8320,8352,8320,8352,8320,8352,8384,8352,8384,8352,7544]],mX := 8320,mY := 8320 },{ d := 34,rate := 16,bX := (-48),bY := (-48),free := [33,67,101,135],frozen := [],rX := [[0,3344,3344,3344,3024,3312,3344,3312,3024,3344,3344,3344,0],[304,304,304,304,0,304,160,304,0,304,304,304,304],[1616,1616,1616,1216,1376,544,0,544,1376,1216,1616,1616,1616],[944,944,944,0,944,496,272,496,944,0,944,944,944]],rY := [[0,3344,3344,3344,3024,3312,3344,3312,3024,3344,3344,3344,0],[384,384,0,384,80,384,240,384,80,384,0,384,384],[1584,1584,1584,1216,1344,512,0,512,1344,1280,1584,1584,1584],[944,944,944,0,944,496,272,496,944,0,944,944,944]],pX := [[0],[0,3344,3344,3344,3024,3312,3344,3312,3024,3344,3344,3344,0],[304,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,3648,304],[1920,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,5264,1920],[2864,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,6208,2864]],pY := [[0],[0,3344,3344,3344,3024,3312,3344,3312,3024,3344,3344,3344,0],[384,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,3728,384],[1968,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,5312,1968],[2912,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,6256,2912]],mX := 6208,mY := 6256 },{ d := 35,rate := 24,bX := (-48),bY := (-48),free := [34,69,104,139],frozen := [],rX := [[0,368,464,432,528,144,400,304,528,432,464,368,0],[4128,4224,4128,3600,2400,4160,0,4160,2400,3512,4000,4224,4128],[160,64,96,0,96,0,96,0,96,0,96,64,160],[1440,1344,864,384,96,0,96,192,480,576,864,1152,1440]],rY := [[0,464,544,480,624,144,400,144,624,528,544,464,0],[4128,4208,4112,3600,2400,720,0,720,2400,3600,4112,4208,4128],[160,80,96,0,80,0,96,0,80,0,96,80,160],[1728,1632,960,480,192,96,0,96,384,672,960,1440,1728]],pX := [[0],[0,368,464,432,528,144,400,304,528,432,464,368,0],[4128,4496,4592,4688,4656,4752,4656,4624,4656,4752,4656,4688,4592,4688,4656,4752,4656,4624,4528,4752,4656,4688,4592,4496,4128],[4288,4656,4752,4848,4816,4912,4816,4848,4816,4912,4816,4848,4752,4848,4816,4912,4816,4912,4816,4912,4816,4912,4816,4848,4752,4848,4816,4912,4816,4848,4816,4912,4816,4848,4752,4656,4288],[5728,6096,6192,6288,6256,6352,6256,6288,6256,6352,6256,6288,6192,6288,6256,6352,6256,6352,6256,6352,6256,6352,6256,6288,6192,6288,6256,6352,6256,6352,6256,6352,6256,6352,6256,6288,6192,6288,6256,6352,6256,6288,6256,6352,6256,6288,6192,6096,5728]],pY := [[0],[0,464,544,480,624,144,400,144,624,528,544,464,0],[4128,4592,4672,4752,4752,4832,4736,4608,4752,4832,4736,4752,4672,4752,4736,4832,4752,4608,4736,4832,4752,4752,4672,4592,4128],[4288,4752,4832,4912,4912,4992,4912,4928,4912,4992,4912,4928,4832,4912,4896,4992,4912,4992,4896,4992,4912,4992,4896,4912,4832,4928,4912,4992,4912,4928,4912,4992,4912,4912,4832,4752,4288],[6016,6480,6560,6640,6640,6720,6640,6656,6640,6720,6640,6656,6560,6640,6624,6720,6640,6720,6640,6720,6640,6720,6640,6656,6560,6656,6640,6720,6640,6720,6640,6720,6640,6720,6624,6640,6560,6656,6640,6720,6640,6656,6640,6720,6640,6640,6560,6480,6016]],mX := 6192,mY := 6560 },{ d := 36,rate := 12,bX := (-48),bY := (-48),free := [35,71,107,143],frozen := [],rX := [[2760,2616,2616,2904,2176,664,0,664,2176,2904,2600,2616,2760],[1760,1760,1616,888,160,144,288,304,0,728,1616,1760,1760],[144,48,0,0,0,48,192,48,0,0,0,48,144],[1104,768,432,192,48,0,48,192,240,384,624,864,1104]],rY := [[2760,2760,2744,2904,2176,664,0,664,2176,2904,2760,2760,2760],[1600,1600,1456,728,0,144,144,144,0,728,1456,1600,1600],[144,48,0,0,0,48,192,48,0,0,0,48,144],[1008,672,432,192,48,0,48,96,144,288,528,768,1008]],pX := [[0],[2760,2616,2616,2904,2176,664,0,664,2176,2904,2600,2616,2760],[4520,4520,4376,4664,4664,4520,3792,3064,3936,4664,4664,4520,4520,4520,4664,4664,3936,2904,3792,4520,4664,4664,4376,4520,4520],[4664,4664,4568,4808,4808,4712,4712,4712,4712,4856,4856,4712,4664,4664,4808,4856,4856,4712,4712,4712,4856,4856,4808,4664,4664,4712,4856,4856,4712,4712,4712,4712,4808,4808,4568,4664,4664],[5768,5768,5672,5912,5912,5816,5816,5816,5816,5960,5960,5816,5768,5768,5912,5960,5960,5816,5816,5816,5960,5960,5960,5816,5768,5816,5960,5960,5960,5816,5816,5816,5960,5960,5912,5768,5768,5816,5960,5960,5816,5816,5816,5816,5912,5912,5672,5768,5768]],pY := [[0],[2760,2760,2744,2904,2176,664,0,664,2176,2904,2760,2760,2760],[4360,4360,4360,4504,4504,4360,3632,2904,3776,4504,4504,4360,4360,4360,4504,4504,3776,2904,3632,4360,4504,4504,4360,4360,4360],[4504,4504,4504,4648,4648,4552,4552,4552,4552,4696,4696,4552,4504,4504,4648,4696,4696,4552,4552,4552,4696,4696,4648,4504,4504,4552,4696,4696,4552,4552,4552,4552,4648,4648,4504,4504,4504],[5512,5512,5512,5656,5656,5560,5560,5560,5560,5704,5704,5560,5512,5512,5656,5704,5704,5560,5560,5560,5704,5704,5704,5560,5512,5560,5704,5704,5704,5560,5560,5560,5704,5704,5656,5512,5512,5560,5704,5704,5560,5560,5560,5560,5656,5656,5512,5512,5512]],mX := 5768,mY := 5512 },{ d := 37,rate := 36,bX := (-48),bY := (-48),free := [36,73,110,147],frozen := [],rX := [[0,9856,14112,14876,14903,14929,14929,14929,14903,14876,14112,9856,0],[0,2848,2875,2848,2555,2795,2795,2795,2555,2848,2875,2848,0],[0,4928,5152,5093,5099,5051,4923,5051,5099,5093,5152,4928,0],[27,171,198,160,144,0,32,0,144,160,198,171,27]],rY := [[0,9856,14112,14876,14903,14929,14929,14929,14903,14876,14112,9856,0],[0,2848,2875,2848,2555,2795,2795,2795,2555,2848,2875,2848,0],[0,4928,5152,5125,5099,5051,4923,5051,5099,5125,5152,4928,0],[203,347,374,336,320,0,208,176,320,336,374,347,203]],pX := [[0],[0,9856,14112,14876,14903,14929,14929,14929,14903,14876,14112,9856,0],[0,9856,14112,16960,17724,17751,17778,17804,17804,17804,17778,17751,17724,17751,17778,17804,17804,17804,17778,17751,17724,16960,14112,9856,0],[0,9856,14784,19040,21888,22652,22876,22903,22930,22956,22956,22956,22930,22903,22877,22903,22930,22956,22956,22956,22930,22903,22877,22903,22930,22956,22956,22956,22930,22903,22876,22652,21888,19040,14784,9856,0],[27,9883,14811,19067,21915,22679,22903,23047,23074,23101,23128,23154,23154,23154,23128,23101,23075,23101,23128,23154,23154,23154,23128,23101,23075,23101,23128,23154,23154,23154,23128,23101,23075,23101,23128,23154,23154,23154,23128,23101,23074,23047,22903,22679,21915,19067,14811,9883,27]],pY := [[0],[0,9856,14112,14876,14903,14929,14929,14929,14903,14876,14112,9856,0],[0,9856,14112,16960,17724,17751,17778,17804,17804,17804,17778,17751,17724,17751,17778,17804,17804,17804,17778,17751,17724,16960,14112,9856,0],[0,9856,14784,19040,21888,22652,22876,22903,22930,22956,22956,22956,22930,22903,22877,22903,22930,22956,22956,22956,22930,22903,22877,22903,22930,22956,22956,22956,22930,22903,22876,22652,21888,19040,14784,9856,0],[203,10059,14987,19243,22091,22855,23079,23223,23250,23277,23304,23330,23330,23330,23304,23277,23251,23277,23304,23330,23330,23330,23304,23277,23251,23277,23304,23330,23330,23330,23304,23277,23251,23277,23304,23330,23330,23330,23304,23277,23250,23223,23079,22855,22091,19243,14987,10059,203]],mX := 23075,mY := 23251 },{ d := 38,rate := 18,bX := (-48),bY := (-48),free := [37,75,113,151],frozen := [],rX := [[0,1376,1376,1376,992,1376,1376,1376,992,1376,1376,1376,1360],[16,0,0,0,16,0,0,0,16,0,0,0,16],[16,0,0,0,16,0,0,0,16,0,0,0,16],[416,400,400,344,416,200,0,200,416,344,400,400,416]],rY := [[0,1376,1376,1376,992,1376,1376,1376,992,1376,1376,1376,1360],[16,0,0,0,16,0,0,0,16,0,0,0,16],[16,0,0,0,16,0,0,0,16,0,0,0,16],[288,272,272,216,288,24,0,72,288,216,272,272,288]],pX := [[0],[0,1376,1376,1376,992,1376,1376,1376,992,1376,1376,1376,1360],[16,1392,1392,1392,1376,1392,1392,1392,1376,1392,1392,1392,1376,1392,1392,1392,1376,1392,1392,1392,1376,1392,1392,1392,1376],[32,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392],[448,1824,1824,1824,1808,1824,1824,1824,1808,1824,1824,1824,1808,1824,1824,1824,1808,1824,1824,1824,1808,1824,1824,1824,1808,1824,1824,1824,1808,1824,1824,1824,1808,1824,1824,1824,1808,1824,1824,1824,1808,1824,1824,1824,1808,1824,1824,1824,1808]],pY := [[0],[0,1376,1376,1376,992,1376,1376,1376,992,1376,1376,1376,1360],[16,1392,1392,1392,1376,1392,1392,1392,1376,1392,1392,1392,1376,1392,1392,1392,1376,1392,1392,1392,1376,1392,1392,1392,1376],[32,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392,1408,1408,1408,1392],[320,1696,1696,1696,1680,1696,1696,1696,1680,1696,1696,1696,1680,1696,1696,1696,1680,1696,1696,1696,1680,1696,1696,1696,1680,1696,1696,1696,1680,1696,1696,1696,1680,1696,1696,1696,1680,1696,1696,1696,1680,1696,1696,1696,1680,1696,1696,1696,1680]],mX := 1808,mY := 1680 },{ d := 39,rate := 24,bX := (-48),bY := (-48),free := [38,77,116,155],frozen := [],rX := [[0,736,688,400,704,400,688,400,704,400,672,736,0],[32,96,48,80,32,16,48,0,48,80,32,96,48],[416,368,352,0,400,448,304,448,400,0,352,368,416],[1488,1536,864,384,96,0,96,192,480,768,1056,1536,1488]],rY := [[0,800,752,464,768,400,688,400,768,464,752,800,0],[64,112,64,96,64,32,0,32,64,32,64,112,64],[416,368,352,0,400,448,304,448,400,0,352,368,416],[1488,1536,864,384,96,0,96,192,480,768,1056,1536,1488]],pX := [[0],[0,736,688,400,704,400,688,400,704,400,672,736,0],[32,768,832,784,816,800,752,784,736,800,816,784,832,784,816,800,752,784,736,800,816,768,832,784,48],[448,1184,1248,1200,1232,1216,1232,1280,1232,1280,1248,1264,1248,1200,1248,1264,1248,1280,1232,1280,1248,1264,1248,1200,1248,1264,1248,1280,1232,1280,1232,1216,1232,1200,1248,1200,464],[1936,2672,2736,2784,2736,2768,2752,2768,2816,2768,2816,2784,2800,2784,2736,2784,2800,2784,2816,2768,2816,2784,2800,2784,2736,2784,2800,2784,2816,2768,2816,2784,2800,2784,2736,2784,2800,2784,2816,2768,2816,2768,2752,2768,2736,2784,2736,2688,1952]],pY := [[0],[0,800,752,464,768,400,688,400,768,464,752,800,0],[64,864,912,864,896,880,832,864,832,880,832,864,912,864,896,880,832,800,832,880,832,864,912,864,64],[480,1280,1328,1280,1312,1296,1312,1360,1312,1360,1328,1344,1328,1280,1328,1296,1328,1360,1312,1360,1328,1344,1328,1280,1328,1280,1328,1360,1312,1360,1312,1296,1264,1280,1328,1280,480],[1968,2768,2816,2864,2816,2848,2832,2848,2896,2848,2896,2864,2880,2864,2816,2864,2832,2864,2896,2848,2896,2864,2880,2864,2816,2864,2832,2864,2896,2848,2896,2864,2880,2864,2816,2864,2816,2864,2896,2848,2896,2848,2832,2800,2816,2864,2816,2768,1968]],mX := 2736,mY := 2816 },{ d := 40,rate := 16,bX := (-48),bY := (-48),free := [39,79,119,159],frozen := [],rX := [[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[64,0,64,64,64,0,64,64,0,0,64,64,64],[896,896,576,256,64,0,64,256,320,512,704,896,896]],rY := [[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[448,256,448,384,256,64,0,0,64,256,448,288,448],[768,768,448,256,64,0,64,256,320,384,576,768,768]],pX := [[0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64],[960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960,960]],pY := [[0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448],[1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216,1216]],mX := 960,mY := 1216 },{ d := 41,rate := 40,bX := (-48),bY := (-48),free := [40,81,122,163],frozen := [],rX := [[0,9152,12832,13148,13148,13096,13148,13096,13148,13148,12832,9152,0],[0,1776,1776,1776,1776,1776,1632,1776,1776,1776,1776,1776,0],[0,4224,4304,4224,4304,4112,4224,4112,4304,4224,4304,4224,0],[416,416,288,416,0,256,416,256,256,416,288,416,416]],rY := [[0,9152,12832,13264,13264,13212,13148,13212,13264,13264,12832,9152,0],[16,1792,1792,1792,1792,1792,1792,1792,1792,1792,1792,1792,0],[0,4224,4224,4144,4224,4112,4224,4112,4224,4144,4224,4224,0],[416,416,416,416,256,240,256,240,0,416,416,416,416]],pX := [[0],[0,9152,12832,13148,13148,13096,13148,13096,13148,13148,12832,9152,0],[0,9152,12832,14608,14924,14924,14924,14924,14924,14924,14924,14924,14924,14924,14924,14924,14924,14924,14924,14924,14924,14608,12832,9152,0],[0,9152,13376,17056,18832,19148,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19228,19148,18832,17056,13376,9152,0],[416,9568,13792,17472,19248,19564,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19644,19564,19248,17472,13792,9568,416]],pY := [[0],[0,9152,12832,13264,13264,13212,13148,13212,13264,13264,12832,9152,0],[16,9168,12848,14624,15056,15056,15056,15056,15056,15056,15056,15056,15056,15056,15056,15056,15056,15056,15056,15056,15056,14624,12832,9152,0],[16,9168,13392,17072,18848,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,19280,18848,17056,13376,9152,0],[432,9584,13808,17488,19264,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19696,19264,17472,13792,9568,416]],mX := 19644,mY := 19696 },{ d := 42,rate := 12,bX := (-48),bY := (-48),free := [41,83,125],frozen := [167],rX := [[144,192,240,384,336,0,144,192,336,384,240,192,144],[0,48,192,240,384,336,288,240,192,240,384,432,576],[288,240,96,48,96,144,192,48,0,48,96,240,288]],rY := [[48,96,144,288,240,0,144,192,240,288,144,96,48],[0,48,192,240,288,240,192,144,192,240,288,336,480],[288,240,96,48,0,48,192,48,0,48,96,240,288]],pX := [[0],[144,192,240,384,336,0,144,192,336,384,240,192,144],[144,192,336,384,528,576,624,768,720,672,624,576,720,768,816,960,912,576,720,768,912,960,816,768,720],[432,480,624,672,816,864,912,1056,1008,960,912,864,1008,1056,1104,1248,1200,1152,1008,1056,1200,1248,1200,1056,1008,1056,1200,1248,1200,960,1008,1152,1200,1248,1104,1056,1008]],pY := [[0],[48,96,144,288,240,0,144,192,240,288,144,96,48],[48,96,240,288,336,480,528,576,528,480,432,480,528,576,624,768,720,480,624,672,720,768,624,576,528],[336,384,528,576,624,768,816,864,816,768,720,768,816,864,912,1056,1008,960,912,960,1008,1056,1008,864,816,864,1008,1056,1008,864,912,960,1008,1056,912,864,816]],mX := 1008,mY := 816 },{ d := 43,rate := 42,bX := (-36),bY := (-36),free := [42,85,128],frozen := [],rX := [[0,10648,15552,16820,16908,16852,16796,16852,16908,16820,15552,10648,0],[0,6952,8832,8776,8720,8776,8832,8776,8720,8776,8832,6952,0],[0,5720,6592,6536,6368,6536,6480,6536,6368,6536,6592,5720,0]],rY := [[0,10648,15552,16820,16908,16852,16796,16852,16908,16820,15552,10648,0],[0,6952,8832,8776,8720,8776,8832,8776,8720,8776,8832,6952,0],[0,5720,6592,6536,6368,6536,6480,6536,6368,6536,6592,5720,0]],pX := [[0],[0,10648,15552,16820,16908,16852,16796,16852,16908,16820,15552,10648,0],[0,10648,17600,22504,24384,25652,25740,25684,25628,25684,25740,25684,25628,25684,25740,25684,25628,25684,25740,25652,24384,22504,17600,10648,0],[0,10648,17600,23320,28224,30104,31372,32244,32332,32276,32220,32276,32332,32276,32220,32276,32332,32276,32220,32276,32332,32276,32220,32276,32332,32276,32220,32276,32332,32244,31372,30104,28224,23320,17600,10648,0]],pY := [[0],[0,10648,15552,16820,16908,16852,16796,16852,16908,16820,15552,10648,0],[0,10648,17600,22504,24384,25652,25740,25684,25628,25684,25740,25684,25628,25684,25740,25684,25628,25684,25740,25652,24384,22504,17600,10648,0],[0,10648,17600,23320,28224,30104,31372,32244,32332,32276,32220,32276,32332,32276,32220,32276,32332,32276,32220,32276,32332,32276,32220,32276,32332,32276,32220,32276,32332,32244,31372,30104,28224,23320,17600,10648,0]],mX := 32220,mY := 32220 },{ d := 44,rate := 20,bX := (-36),bY := (-36),free := [43,87,131],frozen := [],rX := [[1264,1168,776,384,144,64,0,64,128,384,768,1152,1264],[1264,1200,808,384,176,64,0,64,176,416,816,1200,1264],[1440,1344,944,560,320,80,0,80,320,560,944,1344,1440]],rY := [[1264,1168,768,400,160,80,0,80,176,400,328,1168,1264],[1264,1184,816,400,176,80,0,80,176,400,816,1168,1264],[1568,1472,1072,704,320,80,0,80,320,720,1072,1472,1568]],pX := [[0],[1264,1168,776,384,144,64,0,64,128,384,768,1152,1264],[2528,2464,2368,1976,1584,1344,1264,1328,1440,1680,2080,2464,2528,2464,2072,1648,1440,1328,1264,1328,1584,1968,2352,2464,2528],[3968,3904,3808,3712,3320,2928,2704,2768,2880,3120,3520,3904,3968,3904,3808,3416,3024,2784,2704,2784,3024,3424,3808,3904,3968,3904,3512,3088,2880,2768,2704,2928,3312,3696,3808,3904,3968]],pY := [[0],[1264,1168,768,400,160,80,0,80,176,400,328,1168,1264],[2528,2448,2352,1984,1584,1344,1264,1344,1440,1664,2080,2432,2528,2448,2080,1664,1440,1344,1264,1344,1568,1984,2336,2432,2528],[4096,4016,3920,3824,3456,3056,2832,2912,3008,3248,3648,4000,4096,4016,3920,3552,3152,2912,2832,2912,3152,3552,3904,4000,4096,4016,3648,3232,3008,2912,2832,3056,3456,3808,3904,4000,4096]],mX := 2704,mY := 2832 },{ d := 45,rate := 24,bX := (-36),bY := (-36),free := [44,89,134],frozen := [],rX := [[2448,2160,1072,432,720,288,0,288,720,432,1072,2160,2448],[2448,2160,1072,432,720,288,0,288,720,432,1072,2160,2448],[2112,1824,1152,672,384,96,0,96,384,672,1152,1824,2112]],rY := [[2464,2176,1088,448,736,304,0,304,736,448,1088,2176,2464],[2160,1872,784,144,432,0,48,0,432,144,784,1872,2160],[2112,1824,1152,672,384,96,0,96,384,672,1152,1824,2112]],pX := [[0],[2448,2160,1072,432,720,288,0,288,720,432,1072,2160,2448],[4896,4608,4320,3232,3168,2880,2448,2736,3168,2880,3520,4608,4896,4608,3520,2880,3168,2736,2448,2880,3168,3232,4320,4608,4896],[7008,6720,6432,6144,5472,4992,4896,4992,5280,5568,6048,6720,7008,6720,6432,5760,5280,4992,4896,4992,5280,5760,6432,6720,7008,6720,6048,5568,5280,4992,4896,4992,5472,6144,6432,6720,7008]],pY := [[0],[2464,2176,1088,448,736,304,0,304,736,448,1088,2176,2464],[4624,4336,4048,2960,2896,2608,2512,2464,2896,2608,3248,4336,4624,4336,3248,2608,2896,2464,2512,2608,2896,2960,4048,4336,4624],[6736,6448,6160,5872,5200,4720,4624,4720,5008,5296,5776,6448,6736,6448,6160,5488,5008,4720,4624,4720,5008,5488,6160,6448,6736,6448,5776,5296,5008,4720,4624,4720,5200,5872,6160,6448,6736]],mX := 4896,mY := 4624 },{ d := 46,rate := 22,bX := (-36),bY := (-36),free := [45,91,137],frozen := [],rX := [[476,564,496,408,0,316,312,316,0,408,496,564,476],[228,252,248,160,72,4,0,4,72,160,248,252,228],[508,512,508,420,352,88,0,88,352,420,508,512,508]],rY := [[476,564,496,408,20,316,312,316,0,408,476,564,476],[248,252,248,160,72,4,0,4,92,160,248,252,228],[508,512,508,440,352,88,0,88,352,420,508,512,508]],pX := [[0],[476,564,496,408,0,316,312,316,0,408,496,564,476],[704,792,816,812,744,656,568,564,568,636,724,812,816,812,724,636,568,564,568,656,744,812,816,792,704],[1212,1300,1324,1328,1324,1320,1252,1164,1096,1144,1232,1320,1324,1328,1324,1320,1252,1164,1076,1164,1252,1320,1324,1328,1324,1320,1232,1144,1096,1164,1252,1320,1324,1328,1324,1300,1212]],pY := [[0],[476,564,496,408,20,316,312,316,0,408,476,564,476],[724,812,816,812,744,656,568,564,568,656,724,812,816,812,724,636,568,564,568,656,724,812,816,792,704],[1232,1320,1324,1328,1324,1320,1252,1184,1096,1164,1232,1320,1324,1328,1324,1320,1252,1164,1076,1164,1232,1320,1324,1328,1324,1320,1232,1144,1076,1164,1232,1320,1324,1328,1324,1300,1212]],mX := 1076,mY := 1076 },{ d := 47,rate := 46,bX := (-36),bY := (-36),free := [46,93,140],frozen := [],rX := [[0,10120,14592,15524,15532,15492,15516,15492,15532,15524,14592,10120,0],[0,6424,7872,7832,7840,7864,7872,7864,7856,7864,7872,6424,0],[0,5192,5632,5624,5600,5624,5520,5624,5600,5624,5632,5192,0]],rY := [[0,10120,14592,15524,15532,15492,15516,15492,15532,15524,14592,10120,0],[0,6424,7872,7848,7856,7864,7872,7864,7856,7864,7872,6424,0],[0,5192,5632,5624,5600,5624,5520,5624,5600,5624,5632,5192,0]],pX := [[0],[0,10120,14592,15524,15532,15492,15516,15492,15532,15524,14592,10120,0],[0,10120,16544,21016,22464,23396,23404,23364,23388,23396,23404,23396,23388,23396,23404,23396,23388,23396,23404,23396,22464,21016,16544,10120,0],[0,10120,16544,21736,26208,27656,28588,29028,29036,29028,29020,29028,29036,29028,29020,29028,29036,29028,29020,29028,29036,29028,29020,29028,29036,29028,29020,29028,29036,29028,28588,27656,26208,21736,16544,10120,0]],pY := [[0],[0,10120,14592,15524,15532,15492,15516,15492,15532,15524,14592,10120,0],[0,10120,16544,21016,22464,23396,23404,23380,23388,23396,23404,23396,23388,23396,23404,23396,23388,23396,23404,23396,22464,21016,16544,10120,0],[0,10120,16544,21736,26208,27656,28588,29028,29036,29028,29020,29028,29036,29028,29020,29028,29036,29028,29020,29028,29036,29028,29020,29028,29036,29028,29020,29028,29036,29028,28588,27656,26208,21736,16544,10120,0]],mX := 29020,mY := 29020 },{ d := 48,rate := 16,bX := (-36),bY := (-36),free := [47,95,143],frozen := [],rX := [[2048,1544,1024,504,256,64,0,64,256,488,1024,1560,2048],[2048,1528,1024,576,256,64,0,64,256,576,1024,1512,2048],[2120,1600,1024,576,256,64,0,64,256,576,1024,1584,2120]],rY := [[2048,1568,1024,576,256,64,0,64,256,472,1024,1600,2048],[2048,1504,1024,576,256,64,0,64,256,576,1024,1472,2048],[2176,1600,1024,576,256,64,0,64,256,576,1024,1600,2176]],pX := [[0],[2048,1544,1024,504,256,64,0,64,256,488,1024,1560,2048],[4096,3592,3072,2624,2304,2112,2048,2112,2304,2624,3072,3608,4096,3592,3072,2624,2304,2112,2048,2112,2304,2624,3072,3608,4096],[6216,5712,5192,4744,4424,4232,4168,4232,4424,4744,5192,5728,6216,5712,5192,4744,4424,4232,4168,4232,4424,4744,5192,5728,6216,5712,5192,4744,4424,4232,4168,4232,4424,4744,5192,5728,6216]],pY := [[0],[2048,1568,1024,576,256,64,0,64,256,472,1024,1600,2048],[4096,3616,3072,2624,2304,2112,2048,2112,2304,2624,3072,3648,4096,3616,3072,2624,2304,2112,2048,2112,2304,2624,3072,3648,4096],[6272,5792,5248,4800,4480,4288,4224,4288,4480,4800,5248,5824,6272,5792,5248,4800,4480,4288,4224,4288,4480,4800,5248,5824,6272,5792,5248,4800,4480,4288,4224,4288,4480,4800,5248,5824,6272]],mX := 4168,mY := 4224 },{ d := 49,rate := 42,bX := (-36),bY := (-36),free := [48,97,146],frozen := [],rX := [[0,4312,4352,4280,4352,4152,4272,4152,4352,4280,4352,4312,0],[640,664,464,632,0,600,640,600,0,632,464,664,640],[248,176,168,0,168,144,24,144,168,0,168,176,248]],rY := [[0,4312,4352,4280,4352,4152,4272,4152,4352,4280,4352,4312,0],[640,664,560,632,0,600,640,600,0,632,560,664,640],[272,200,192,24,192,168,0,168,192,168,192,200,272]],pX := [[0],[0,4312,4352,4280,4352,4152,4272,4152,4352,4280,4352,4312,0],[640,4952,4992,5016,4992,5016,4912,4984,4992,5016,4992,5016,4976,5016,4992,5016,4992,4984,4912,5016,4992,5016,4992,4952,640],[888,5200,5240,5264,5240,5264,5192,5232,5240,5264,5240,5264,5224,5264,5240,5264,5240,5264,5160,5264,5240,5264,5240,5264,5224,5264,5240,5264,5240,5232,5192,5264,5240,5264,5240,5200,888]],pY := [[0],[0,4312,4352,4280,4352,4152,4272,4152,4352,4280,4352,4312,0],[640,4952,4992,5016,4992,5016,4912,4984,4992,5016,4992,5016,4976,5016,4992,5016,4992,4984,4912,5016,4992,5016,4992,4952,640],[912,5224,5264,5288,5264,5288,5216,5256,5264,5288,5264,5288,5248,5288,5264,5288,5264,5288,5184,5288,5264,5288,5264,5288,5248,5288,5264,5288,5264,5256,5216,5288,5264,5288,5264,5224,912]],mX := 5160,mY := 5184 },{ d := 50,rate := 20,bX := (-36),bY := (-36),free := [49,99,149],frozen := [],rX := [[1280,1200,800,400,160,80,0,80,160,400,800,1200,1280],[1280,1200,800,400,160,80,0,80,160,400,800,1200,1280],[1360,1280,880,480,240,160,80,0,80,320,720,1280,1360]],rY := [[1280,1200,800,400,160,80,0,80,160,400,800,1200,1280],[1280,1200,800,400,160,80,0,80,160,400,800,1200,1280],[1920,1840,1280,720,320,80,0,80,320,720,1280,1840,1920]],pX := [[0],[1280,1200,800,400,160,80,0,80,160,400,800,1200,1280],[2560,2480,2400,2000,1600,1360,1280,1360,1440,1680,2080,2480,2560,2480,2080,1680,1440,1360,1280,1360,1600,2000,2400,2480,2560],[3920,3840,3760,3680,3280,2880,2640,2720,2800,3040,3440,3840,3920,3840,3760,3360,2960,2720,2640,2720,2960,3360,3760,3840,3920,3840,3440,3040,2800,2720,2640,2880,3280,3680,3760,3840,3920]],pY := [[0],[1280,1200,800,400,160,80,0,80,160,400,800,1200,1280],[2560,2480,2400,2000,1600,1360,1280,1360,1440,1680,2080,2480,2560,2480,2080,1680,1440,1360,1280,1360,1600,2000,2400,2480,2560],[4480,4400,4320,4240,3840,3440,3200,3280,3360,3600,4000,4400,4480,4400,4320,3920,3520,3280,3200,3280,3520,3920,4320,4400,4480,4400,4000,3600,3360,3280,3200,3440,3840,4240,4320,4400,4480]],mX := 2640,mY := 3200 },{ d := 51,rate := 32,bX := (-36),bY := (-36),free := [50,101,152],frozen := [],rX := [[0,704,576,352,672,432,224,432,672,352,576,704,0],[64,160,32,96,128,0,64,0,128,96,32,160,64],[384,96,16,0,128,320,224,320,128,0,16,144,384]],rY := [[0,704,576,352,672,432,224,432,672,352,576,704,0],[64,160,32,64,128,0,32,0,128,0,32,160,64],[256,224,144,128,64,192,96,192,0,128,160,224,256]],pX := [[0],[0,704,576,352,672,432,224,432,672,352,576,704,0],[64,768,864,736,800,832,704,768,800,832,800,768,864,768,800,832,800,768,704,832,800,736,864,768,64],[448,1152,1248,1120,1184,1216,1088,1184,1184,1216,1184,1152,1248,1152,1248,1216,1184,1216,1088,1216,1184,1216,1248,1152,1248,1152,1184,1216,1184,1184,1088,1216,1184,1120,1248,1152,448]],pY := [[0],[0,704,576,352,672,432,224,432,672,352,576,704,0],[64,768,864,736,768,832,704,736,800,832,704,768,864,768,768,832,800,736,704,832,736,736,864,768,64],[320,1024,1120,1088,1024,1088,1056,1056,1056,1088,1056,1024,1120,1088,1120,1088,1056,1088,960,1088,1056,1088,1120,1088,1120,1024,1056,1088,1056,1056,1056,1088,1024,1088,1120,1024,320]],mX := 1088,mY := 960 },{ d := 52,rate := 24,bX := (-36),bY := (-36),free := [51,103,155],frozen := [],rX := [[1536,1440,960,480,192,96,0,96,192,480,592,1440,1536],[1536,1440,960,480,192,96,0,96,192,480,960,1440,1536],[1536,1440,960,480,192,96,0,96,192,480,960,1440,1536]],rY := [[1536,1440,416,480,192,96,0,96,192,480,416,1440,1536],[1536,1440,960,480,192,96,0,96,192,480,960,1440,1536],[2112,2016,1536,864,384,96,0,96,384,864,1536,2016,2112]],pX := [[0],[1536,1440,960,480,192,96,0,96,192,480,592,1440,1536],[3072,2976,2880,2400,1920,1632,1536,1632,1728,2016,2496,2976,3072,2976,2496,2016,1728,1632,1536,1632,1920,2400,2880,2976,3072],[4608,4512,4416,4320,3840,3360,3072,3168,3264,3552,4032,4512,4608,4512,4416,3936,3456,3168,3072,3168,3456,3936,4416,4512,4608,4512,4032,3552,3264,3168,3072,3360,3840,4320,4416,4512,4608]],pY := [[0],[1536,1440,416,480,192,96,0,96,192,480,416,1440,1536],[3072,2976,2880,2400,1920,1632,1536,1632,1728,2016,2496,2976,3072,2976,2496,2016,1728,1632,1536,1632,1920,2400,2880,2976,3072],[5184,5088,4992,4896,4416,3936,3648,3744,3840,4128,4608,5088,5184,5088,4992,4512,4032,3744,3648,3744,4032,4512,4992,5088,5184,5088,4608,4128,3840,3744,3648,3936,4416,4896,4992,5088,5184]],mX := 3072,mY := 3648 },{ d := 53,rate := 52,bX := (-36),bY := (-36),free := [52,105,158],frozen := [],rX := [[0,9328,13152,13580,13480,13476,13428,13476,13480,13580,13152,9328,0],[0,5632,6432,6332,6136,6280,6216,6280,6136,6332,6432,5632,0],[0,4400,4448,4400,4396,4296,4284,4296,4396,4400,4448,4400,0]],rY := [[0,9328,13152,13580,13480,13476,13428,13476,13480,13580,13152,9328,0],[0,5632,6432,6332,6136,6280,6216,6280,6136,6384,6432,5632,0],[0,4400,4448,4316,4396,4296,4284,4296,4396,4316,4448,4400,0]],pX := [[0],[0,9328,13152,13580,13480,13476,13428,13476,13480,13580,13152,9328,0],[0,9328,14960,18784,19584,20012,19912,19908,19860,19908,19912,20012,19912,20012,19912,19908,19860,19908,19912,20012,19584,18784,14960,9328,0],[0,9328,14960,19360,23184,23984,24412,24460,24412,24408,24308,24356,24412,24460,24412,24460,24412,24408,24308,24408,24412,24460,24412,24460,24412,24356,24308,24408,24412,24460,24412,23984,23184,19360,14960,9328,0]],pY := [[0],[0,9328,13152,13580,13480,13476,13428,13476,13480,13580,13152,9328,0],[0,9328,14960,18784,19584,20012,19912,19908,19860,19908,19912,20012,19964,20012,19912,19908,19860,19908,19964,20012,19584,18784,14960,9328,0],[0,9328,14960,19360,23184,23984,24412,24460,24360,24408,24308,24356,24412,24460,24412,24460,24412,24408,24308,24408,24412,24460,24412,24460,24412,24356,24360,24408,24412,24460,24412,23984,23184,19360,14960,9328,0]],mX := 24308,mY := 24308 },{ d := 54,rate := 18,bX := (-36),bY := (-36),free := [53,107,161],frozen := [],rX := [[1728,1368,1008,648,288,72,0,72,288,648,1008,1368,1728],[1728,1368,1008,648,288,72,0,72,288,648,1008,1368,1728],[1728,1368,1008,648,288,72,0,72,288,648,1008,1368,1728]],rY := [[1728,1368,1008,648,288,72,0,72,288,648,1008,1368,1728],[1728,1368,1008,648,288,72,0,72,288,648,1008,1368,1728],[1728,1368,1008,648,288,72,0,72,288,648,1008,1368,1728]],pX := [[0],[1728,1368,1008,648,288,72,0,72,288,648,1008,1368,1728],[3456,3096,2736,2376,2016,1800,1728,1800,2016,2376,2736,3096,3456,3096,2736,2376,2016,1800,1728,1800,2016,2376,2736,3096,3456],[5184,4824,4464,4104,3744,3528,3456,3528,3744,4104,4464,4824,5184,4824,4464,4104,3744,3528,3456,3528,3744,4104,4464,4824,5184,4824,4464,4104,3744,3528,3456,3528,3744,4104,4464,4824,5184]],pY := [[0],[1728,1368,1008,648,288,72,0,72,288,648,1008,1368,1728],[3456,3096,2736,2376,2016,1800,1728,1800,2016,2376,2736,3096,3456,3096,2736,2376,2016,1800,1728,1800,2016,2376,2736,3096,3456],[5184,4824,4464,4104,3744,3528,3456,3528,3744,4104,4464,4824,5184,4824,4464,4104,3744,3528,3456,3528,3744,4104,4464,4824,5184,4824,4464,4104,3744,3528,3456,3528,3744,4104,4464,4824,5184]],mX := 3456,mY := 3456 },{ d := 55,rate := 40,bX := (-36),bY := (-36),free := [54,109,164],frozen := [],rX := [[1712,1576,1048,568,48,0,136,24,48,568,1048,1576,1712],[1576,1712,912,432,272,112,0,136,272,432,912,1688,1576],[2488,2376,2216,1416,640,160,0,160,640,1440,2216,2256,2488]],rY := [[1688,1528,1024,544,0,0,112,0,0,456,1024,1528,1688],[1576,1688,912,432,272,112,0,160,272,432,912,1688,1576],[2488,2376,2216,1440,640,160,0,160,640,1440,2216,2328,2488]],pX := [[0],[1712,1576,1048,568,48,0,136,24,48,568,1048,1576,1712],[3288,3424,3288,2760,2280,1848,1712,1848,1984,2144,2624,3400,3288,3424,2624,2144,1984,1824,1712,1848,2256,2736,3264,3400,3288],[5776,5912,5800,5664,5504,4976,4496,4336,4472,4728,5504,5888,5776,5912,5800,5640,4840,4360,4200,4360,4840,5616,5752,5888,5776,5912,5504,4704,4472,4312,4472,4952,5480,5616,5752,5888,5776]],pY := [[0],[1688,1528,1024,544,0,0,112,0,0,456,1024,1528,1688],[3264,3376,3216,2712,2232,1800,1688,1848,1960,2120,2600,3376,3264,3376,2600,2120,1960,1800,1688,1848,2144,2712,3216,3376,3264],[5752,5864,5752,5592,5432,4928,4448,4336,4448,4704,5480,5864,5752,5864,5752,5592,4816,4336,4176,4336,4816,5592,5704,5864,5752,5864,5480,4704,4448,4288,4360,4928,5432,5592,5704,5864,5752]],mX := 4200,mY := 4176 },{ d := 56,rate := 24,bX := (-36),bY := (-36),free := [55,111],frozen := [167],rX := [[3456,2315,1536,864,384,96,0,96,384,743,1192,1672,2304],[3456,2400,1536,864,384,96,0,96,384,864,1496,1945,2304]],rY := [[3456,2301,1536,864,384,96,0,96,384,864,1152,1632,2304],[3456,2400,1536,864,384,96,0,96,384,864,1536,1824,2304]],pX := [[0],[3456,2315,1536,864,384,96,0,96,384,743,1192,1672,2304],[6912,5856,4992,4320,3840,3552,3456,3552,3840,4320,4952,5401,5760,4704,3840,3168,2688,2400,2304,2400,2688,3168,3800,4249,4608]],pY := [[0],[3456,2301,1536,864,384,96,0,96,384,864,1152,1632,2304],[6912,5856,4992,4320,3840,3552,3456,3552,3840,4320,4992,5280,5760,4704,3840,3168,2688,2400,2304,2400,2688,3168,3840,4128,4608]],mX := 2304,mY := 2304 },{ d := 57,rate := 36,bX := (-24),bY := (-24),free := [56,113],frozen := [],rX := [[0,144,512,656,1088,1232,1376,1232,1088,656,512,144,0],[1376,1008,864,432,288,144,0,144,288,432,864,1008,1376]],rY := [[0,144,512,656,1088,1232,1376,1232,1088,656,512,144,0],[1376,1008,864,432,288,144,0,144,288,432,864,1008,1376]],pX := [[0],[0,144,512,656,1088,1232,1376,1232,1088,656,512,144,0],[1376,1520,1888,2032,2464,2608,2752,2608,2464,2096,1952,1520,1376,1520,1952,2096,2464,2608,2752,2608,2464,2032,1888,1520,1376]],pY := [[0],[0,144,512,656,1088,1232,1376,1232,1088,656,512,144,0],[1376,1520,1888,2032,2464,2608,2752,2608,2464,2096,1952,1520,1376,1520,1952,2096,2464,2608,2752,2608,2464,2032,1888,1520,1376]],mX := 1376,mY := 1376 },{ d := 58,rate := 28,bX := (-24),bY := (-24),free := [57,115],frozen := [],rX := [[0,112,224,336,256,368,448,368,256,336,224,112,0],[448,336,224,112,192,80,0,80,192,112,224,336,448]],rY := [[0,112,224,336,256,368,448,368,256,336,224,112,0],[448,336,224,112,192,80,0,80,192,112,224,336,448]],pX := [[0],[0,112,224,336,256,368,448,368,256,336,224,112,0],[448,560,672,784,704,816,896,816,704,784,672,560,448,560,672,784,704,816,896,816,704,784,672,560,448]],pY := [[0],[0,112,224,336,256,368,448,368,256,336,224,112,0],[448,560,672,784,704,816,896,816,704,784,672,560,448,560,672,784,704,816,896,816,704,784,672,560,448]],mX := 448,mY := 448 },{ d := 59,rate := 58,bX := (-24),bY := (-24),free := [58,117],frozen := [],rX := [[7508,0,6580,6812,7044,7276,7228,7276,7044,6812,6116,5884,6116],[0,10392,9696,9464,9232,9000,9048,9000,9232,9464,9696,9000,8768]],rY := [[0,17900,17668,17900,18196,18428,18316,18428,18196,17964,17268,17036,17268],[0,10328,9632,9400,9168,8888,9048,8888,9168,9400,9696,9464,9696]],pX := [[0],[7508,0,6580,6812,7044,7276,7228,7276,7044,6812,6116,5884,6116],[7508,17900,17204,16972,17204,17436,17668,17620,17668,17436,17204,16508,16276,16508,16740,16972,16924,16972,16740,16508,15812,15580,15812,15116,14884]],pY := [[0],[0,17900,17668,17900,18196,18428,18316,18428,18196,17964,17268,17036,17268],[0,17900,28228,27996,28228,28524,28756,28644,28756,28524,28292,27596,27364,27596,27892,28124,28012,28124,28012,28124,27892,27660,26964,26732,26964]],mX := 16276,mY := 27364 },{ d := 60,rate := 16,bX := (-24),bY := (-24),free := [59,119],frozen := [],rX := [[704,640,576,256,64,0,64,256,576,640,576,640,704],[0,64,128,64,128,192,384,704,384,192,128,64,0]],rY := [[704,640,576,256,64,0,64,256,576,640,576,640,704],[0,64,128,64,128,192,384,704,384,192,128,64,0]],pX := [[0],[704,640,576,256,64,0,64,256,576,640,576,640,704],[704,768,832,768,832,896,1088,1408,1344,1280,960,768,704,768,960,1280,1344,1280,1344,1408,1088,896,832,768,704]],pY := [[0],[704,640,576,256,64,0,64,256,576,640,576,640,704],[704,768,832,768,832,896,1088,1408,1344,1280,960,768,704,768,960,1280,1344,1280,1344,1408,1088,896,832,768,704]],mX := 704,mY := 704 },{ d := 61,rate := 60,bX := (-24),bY := (-24),free := [60,121],frozen := [],rX := [[7276,0,6316,6556,6812,7052,6972,7052,6812,6556,5836,5596,5836],[0,10032,9312,9056,8816,8576,8656,8576,8816,9056,9312,8592,8352]],rY := [[0,17468,17228,17468,17724,17964,17884,17964,17724,17468,16748,16508,16748],[0,10032,9312,9056,8816,8576,8656,8576,8816,9056,9312,9072,9312]],pX := [[0],[7276,0,6316,6556,6812,7052,6972,7052,6812,6556,5836,5596,5836],[7276,17308,16588,16348,16588,16844,17084,17004,17084,16844,16588,15868,15628,15868,16124,16364,16284,16364,16124,15868,15164,14908,15148,14428,14188]],pY := [[0],[0,17468,17228,17468,17724,17964,17884,17964,17724,17468,16748,16508,16748],[0,17468,27500,27260,27500,27756,27996,27916,27996,27756,27500,26780,26540,26780,27036,27276,27196,27276,27196,27276,27036,26780,26060,25820,26060]],mX := 15628,mY := 26540 },{ d := 62,rate := 30,bX := (-24),bY := (-24),free := [61,123],frozen := [],rX := [[0,120,240,360,312,432,480,432,312,360,240,120,0],[480,360,240,120,168,48,0,48,168,120,240,360,480]],rY := [[0,120,240,360,360,480,528,480,360,360,240,120,0],[528,408,288,168,168,48,0,48,168,168,288,408,528]],pX := [[0],[0,120,240,360,312,432,480,432,312,360,240,120,0],[480,600,720,840,792,912,960,912,792,840,720,600,480,600,720,840,792,912,960,912,792,840,720,600,480]],pY := [[0],[0,120,240,360,360,480,528,480,360,360,240,120,0],[528,648,768,888,888,1008,1056,1008,888,888,768,648,528,648,768,888,888,1008,1056,1008,888,888,768,648,528]],mX := 480,mY := 528 },{ d := 63,rate := 36,bX := (-24),bY := (-24),free := [62,125],frozen := [],rX := [[0,144,576,1008,1728,2448,2304,2448,1728,1008,576,144,0],[2448,2016,1296,576,144,0,144,0,144,576,1296,2016,2448]],rY := [[0,144,576,1008,1728,2448,2592,2448,1728,1008,576,144,0],[2592,2160,1440,720,288,144,0,144,288,720,1440,2160,2592]],pX := [[0],[0,144,576,1008,1728,2448,2304,2448,1728,1008,576,144,0],[2448,2592,3024,3456,4176,4896,4752,4896,4464,3744,3024,2592,2448,2592,3024,3744,4464,4896,4752,4896,4176,3456,3024,2592,2448]],pY := [[0],[0,144,576,1008,1728,2448,2592,2448,1728,1008,576,144,0],[2592,2736,3168,3600,4320,5040,5184,5040,4608,3888,3168,2736,2592,2736,3168,3888,4608,5040,5184,5040,4320,3600,3168,2736,2592]],mX := 2448,mY := 2592 },{ d := 64,rate := 32,bX := (-24),bY := (-24),free := [63,127],frozen := [],rX := [[192,96,128,0,128,128,0,128,128,0,128,64,192],[0,128,64,192,64,64,192,64,64,192,64,96,0]],rY := [[224,144,272,288,160,160,0,160,160,144,272,144,224],[64,144,16,144,128,128,256,128,128,0,16,144,64]],pX := [[0],[192,96,128,0,128,128,0,128,128,0,128,64,192],[192,320,256,384,288,320,384,320,320,384,320,320,192,320,320,384,320,320,384,320,256,384,256,288,192]],pY := [[0],[224,144,272,288,160,160,0,160,160,144,272,144,224],[288,368,336,416,432,416,480,416,528,544,416,416,288,416,432,400,528,400,480,352,352,416,336,368,288]],mX := 192,mY := 288 },{ d := 65,rate := 48,bX := (-24),bY := (-24),free := [64,129],frozen := [],rX := [[0,192,448,640,544,352,544,352,544,640,448,192,0],[640,384,192,0,96,288,96,288,96,0,192,384,640]],rY := [[0,192,448,640,544,352,544,352,544,640,448,192,0],[640,384,192,0,96,288,96,288,96,0,192,384,640]],pX := [[0],[0,192,448,640,544,352,544,352,544,640,448,192,0],[640,832,1088,1280,1184,992,1184,992,1184,1280,1088,832,640,832,1088,1280,1184,992,1184,992,1184,1280,1088,832,640]],pY := [[0],[0,192,448,640,544,352,544,352,544,640,448,192,0],[640,832,1088,1280,1184,992,1184,992,1184,1280,1088,832,640,832,1088,1280,1184,992,1184,992,1184,1280,1088,832,640]],mX := 640,mY := 640 },{ d := 66,rate := 20,bX := (-24),bY := (-24),free := [65,131],frozen := [],rX := [[0,80,160,400,640,560,640,720,640,400,160,80,0],[720,640,400,160,80,0,80,160,80,160,400,640,720]],rY := [[0,80,160,400,640,560,640,720,640,400,160,80,0],[720,640,400,160,80,0,80,160,80,160,400,640,720]],pX := [[0],[0,80,160,400,640,560,640,720,640,400,160,80,0],[720,800,880,1120,1360,1280,1360,1440,1360,1280,1040,800,720,800,1040,1280,1360,1280,1360,1440,1360,1120,880,800,720]],pY := [[0],[0,80,160,400,640,560,640,720,640,400,160,80,0],[720,800,880,1120,1360,1280,1360,1440,1360,1280,1040,800,720,800,1040,1280,1360,1280,1360,1440,1360,1120,880,800,720]],mX := 720,mY := 720 },{ d := 67,rate := 66,bX := (-24),bY := (-24),free := [66,133],frozen := [],rX := [[6580,0,5524,5788,6052,6220,6268,6220,6052,5788,5524,4732,4468],[2112,1320,1056,792,528,360,312,360,528,792,1056,264,0]],rY := [[2112,1320,1056,1320,1584,1752,1800,1752,1584,1320,1056,264,0],[2112,1320,1056,792,336,280,312,360,528,792,1056,264,0]],pX := [[0],[6580,0,5524,5788,6052,6220,6268,6220,6052,5788,5524,4732,4468],[8692,7900,7636,7900,8164,8332,8380,8332,8164,7900,7636,6844,6580,6844,7108,7276,7324,7276,7108,6844,6580,5788,5524,4732,4468]],pY := [[0],[2112,1320,1056,1320,1584,1752,1800,1752,1584,1320,1056,264,0],[4224,3432,3168,3432,3696,3864,3912,3864,3696,3432,3168,2376,2112,2376,2640,2808,2856,2808,2640,2376,2112,1320,1056,264,0]],mX := 6580,mY := 2112 },{ d := 68,rate := 32,bX := (-24),bY := (-24),free := [67,135],frozen := [],rX := [[0,128,256,384,496,624,752,624,496,384,256,128,0],[752,624,496,368,256,128,0,128,256,368,496,624,752]],rY := [[0,128,256,384,496,624,752,624,496,384,256,128,0],[752,624,496,368,256,128,0,128,256,368,496,624,752]],pX := [[0],[0,128,256,384,496,624,752,624,496,384,256,128,0],[752,880,1008,1136,1248,1376,1504,1376,1248,1136,1008,880,752,880,1008,1136,1248,1376,1504,1376,1248,1136,1008,880,752]],pY := [[0],[0,128,256,384,496,624,752,624,496,384,256,128,0],[752,880,1008,1136,1248,1376,1504,1376,1248,1136,1008,880,752,880,1008,1136,1248,1376,1504,1376,1248,1136,1008,880,752]],mX := 752,mY := 752 },{ d := 69,rate := 44,bX := (-24),bY := (-24),free := [68,137],frozen := [],rX := [[0,176,352,528,704,880,1056,880,704,528,352,176,0],[1056,880,704,528,352,176,0,176,352,528,704,880,1056]],rY := [[0,176,368,544,704,880,1056,880,704,528,368,176,0],[1056,864,688,528,352,176,0,176,352,512,688,864,1056]],pX := [[0],[0,176,352,528,704,880,1056,880,704,528,352,176,0],[1056,1232,1408,1584,1760,1936,2112,1936,1760,1584,1408,1232,1056,1232,1408,1584,1760,1936,2112,1936,1760,1584,1408,1232,1056]],pY := [[0],[0,176,368,544,704,880,1056,880,704,528,368,176,0],[1056,1232,1424,1600,1760,1936,2112,1936,1760,1584,1424,1232,1056,1232,1424,1600,1760,1936,2112,1936,1760,1584,1424,1232,1056]],mX := 1056,mY := 1056 },{ d := 70,rate := 24,bX := (-24),bY := (-24),free := [69,139],frozen := [],rX := [[3536,3632,3688,4016,3728,0,3344,0,3728,4104,3816,3632,3536],[568,384,96,0,96,384,760,472,184,88,184,472,568]],rY := [[192,288,360,672,384,96,0,96,384,672,360,288,192],[480,384,96,0,96,384,672,384,96,0,96,384,480]],pX := [[0],[3536,3632,3688,4016,3728,0,3344,0,3728,4104,3816,3632,3536],[4104,4200,4256,4584,4400,4112,4296,4392,4448,4776,4488,4200,4104,4200,4488,4864,4576,4392,4296,4288,4576,4672,4384,4200,4104]],pY := [[0],[192,288,360,672,384,96,0,96,384,672,360,288,192],[672,768,840,1152,1056,768,864,960,1056,1344,1056,768,672,768,1056,1344,1056,960,864,768,1056,1152,840,768,672]],mX := 4104,mY := 672 },{ d := 71,rate := 70,bX := (-24),bY := (-24),free := [70,141],frozen := [],rX := [[4996,0,4996,5276,5556,5484,5500,5500,5556,5276,4996,4156,3876],[1680,840,560,280,0,56,56,72,0,280,560,840,560]],rY := [[1680,1400,1120,1400,1680,1624,1624,1608,1680,1400,1120,280,0],[1680,840,560,280,0,72,56,56,0,280,560,280,0]],pX := [[0],[4996,0,4996,5276,5556,5484,5500,5500,5556,5276,4996,4156,3876],[6676,5836,6676,6956,7236,7164,7180,7180,7236,6956,6676,5836,5556,5836,6116,6396,6324,6340,6340,6396,6116,5836,5556,4716,4436]],pY := [[0],[1680,1400,1120,1400,1680,1624,1624,1608,1680,1400,1120,280,0],[3360,3080,2800,3080,3360,3304,3304,3288,3360,3080,2800,1960,1680,1960,2240,2184,2184,2168,2240,1960,1680,1400,1120,280,0]],mX := 5556,mY := 1680 },{ d := 72,rate := 24,bX := (-24),bY := (-24),free := [71,143],frozen := [],rX := [[288,384,672,384,96,0,96,384,864,960,672,384,288],[672,384,96,0,96,192,480,960,672,384,288,384,672]],rY := [[288,384,672,384,96,0,96,384,864,960,672,384,288],[672,384,96,0,96,192,480,960,672,384,288,384,672]],pX := [[0],[288,384,672,384,96,0,96,384,864,960,672,384,288],[960,1056,1344,1056,768,672,768,1248,1536,1632,1344,1056,960,1056,1344,1824,1920,1632,1344,1248,1536,1632,1344,1056,960]],pY := [[0],[288,384,672,384,96,0,96,384,864,960,672,384,288],[960,1056,1344,1056,768,672,768,1248,1536,1632,1344,1056,960,1056,1344,1824,1920,1632,1344,1248,1536,1632,1344,1056,960]],mX := 960,mY := 960 },{ d := 73,rate := 72,bX := (-24),bY := (-24),free := [72,145],frozen := [],rX := [[4256,0,4256,5036,5324,5228,5244,5228,5324,5036,4748,3884,3596],[1728,864,576,288,0,96,80,96,0,288,576,1356,1068]],rY := [[1728,1440,1152,1440,1728,1632,1648,1632,1728,1440,1152,288,0],[1744,880,592,304,0,112,96,112,16,304,592,304,16]],pX := [[0],[4256,0,4256,5036,5324,5228,5244,5228,5324,5036,4748,3884,3596],[5984,5120,5984,6764,7052,6956,6972,6956,7052,6764,6476,5612,5324,5612,6392,6680,6584,6600,6584,6680,6392,6104,5816,4952,4664]],pY := [[0],[1728,1440,1152,1440,1728,1632,1648,1632,1728,1440,1152,288,0],[3472,3184,2896,3184,3472,3376,3392,3376,3472,3184,2896,2032,1744,2032,2320,2224,2240,2224,2320,2032,1744,1456,1168,304,16]],mX := 5324,mY := 1744 },{ d := 74,rate := 36,bX := (-24),bY := (-24),free := [73,147],frozen := [],rX := [[0,144,288,432,512,656,656,656,512,432,288,144,0],[832,688,544,400,320,176,176,0,320,400,544,688,832]],rY := [[0,144,288,432,512,656,656,656,512,432,288,144,0],[656,512,368,224,144,0,0,0,144,224,368,512,656]],pX := [[0],[0,144,288,432,512,656,656,656,512,432,288,144,0],[832,976,1120,1264,1344,1488,1488,1488,1344,1264,1120,976,832,976,1120,1264,1344,1488,1488,1488,1344,1264,1120,976,832]],pY := [[0],[0,144,288,432,512,656,656,656,512,432,288,144,0],[656,800,944,1088,1168,1312,1312,1312,1168,1088,944,800,656,800,944,1088,1168,1312,1312,1312,1168,1088,944,800,656]],mX := 832,mY := 656 },{ d := 75,rate := 40,bX := (-24),bY := (-24),free := [74,149],frozen := [],rX := [[0,160,640,1120,1920,2400,2560,2400,1920,1120,640,160,0],[2560,2080,1280,800,320,160,0,160,320,800,1280,2080,2560]],rY := [[0,160,640,1120,1920,2400,2560,2400,1920,1120,640,160,0],[2560,2080,1280,800,320,160,0,160,320,800,1280,2080,2560]],pX := [[0],[0,160,640,1120,1920,2400,2560,2400,1920,1120,640,160,0],[2560,2720,3200,3680,4480,4960,5120,4960,4480,4000,3200,2720,2560,2720,3200,4000,4480,4960,5120,4960,4480,3680,3200,2720,2560]],pY := [[0],[0,160,640,1120,1920,2400,2560,2400,1920,1120,640,160,0],[2560,2720,3200,3680,4480,4960,5120,4960,4480,4000,3200,2720,2560,2720,3200,4000,4480,4960,5120,4960,4480,3680,3200,2720,2560]],mX := 2560,mY := 2560 },{ d := 76,rate := 36,bX := (-24),bY := (-24),free := [75,151],frozen := [],rX := [[0,144,288,432,640,784,1120,784,640,432,288,144,0],[1120,976,832,624,480,144,0,144,480,624,832,976,1120]],rY := [[0,144,288,432,640,784,1216,784,640,432,288,144,0],[1216,1072,928,720,576,144,0,144,576,720,928,1072,1216]],pX := [[0],[0,144,288,432,640,784,1120,784,640,432,288,144,0],[1120,1264,1408,1552,1760,1904,2240,2096,1952,1744,1600,1264,1120,1264,1600,1744,1952,2096,2240,1904,1760,1552,1408,1264,1120]],pY := [[0],[0,144,288,432,640,784,1216,784,640,432,288,144,0],[1216,1360,1504,1648,1856,2000,2432,2288,2144,1936,1792,1360,1216,1360,1792,1936,2144,2288,2432,2000,1856,1648,1504,1360,1216]],mX := 1120,mY := 1216 },{ d := 77,rate := 60,bX := (-24),bY := (-24),free := [76,153],frozen := [],rX := [[0,240,480,896,200,936,1176,936,200,896,480,240,0],[1176,936,520,280,480,240,0,240,480,280,520,936,1176]],rY := [[0,240,480,896,200,936,1176,936,200,896,480,240,0],[1176,936,520,280,480,240,0,240,480,280,520,936,1176]],pX := [[0],[0,240,480,896,200,936,1176,936,200,896,480,240,0],[1176,1416,1656,2072,1832,2112,2352,2112,1872,2072,1832,1416,1176,1416,1832,2072,1872,2112,2352,2112,1832,2072,1656,1416,1176]],pY := [[0],[0,240,480,896,200,936,1176,936,200,896,480,240,0],[1176,1416,1656,2072,1832,2112,2352,2112,1872,2072,1832,1416,1176,1416,1832,2072,1872,2112,2352,2112,1832,2072,1656,1416,1176]],mX := 1176,mY := 1176 },{ d := 78,rate := 24,bX := (-24),bY := (-24),free := [77,155],frozen := [],rX := [[0,96,192,480,960,1056,1152,1056,960,480,192,96,0],[1152,1056,576,288,192,96,0,96,192,288,576,1056,1152]],rY := [[0,96,192,480,960,1056,1344,1056,960,480,192,96,0],[1344,1248,768,480,384,96,0,96,384,480,768,1248,1344]],pX := [[0],[0,96,192,480,960,1056,1152,1056,960,480,192,96,0],[1152,1248,1344,1632,2112,2208,2304,2208,2112,2016,1536,1248,1152,1248,1536,2016,2112,2208,2304,2208,2112,1632,1344,1248,1152]],pY := [[0],[0,96,192,480,960,1056,1344,1056,960,480,192,96,0],[1344,1440,1536,1824,2304,2400,2688,2592,2304,2208,1728,1440,1344,1440,1728,2208,2304,2592,2688,2400,2304,1824,1536,1440,1344]],mX := 1152,mY := 1344 },{ d := 79,rate := 78,bX := (-24),bY := (-24),free := [78,157],frozen := [],rX := [[1248,936,1248,1560,1872,1824,1888,1824,1872,1560,1248,312,0],[1888,952,640,328,16,64,0,64,16,328,640,952,640]],rY := [[1248,936,1248,1560,1872,1824,1888,1824,1872,1560,1248,312,0],[1888,952,640,328,16,64,0,64,16,328,640,952,640]],pX := [[0],[1248,936,1248,1560,1872,1824,1888,1824,1872,1560,1248,312,0],[3136,2824,3136,3448,3760,3712,3776,3712,3760,3448,3136,2200,1888,2200,2512,2824,2776,2840,2776,2824,2512,2200,1888,952,640]],pY := [[0],[1248,936,1248,1560,1872,1824,1888,1824,1872,1560,1248,312,0],[3136,2824,3136,3448,3760,3712,3776,3712,3760,3448,3136,2200,1888,2200,2512,2824,2776,2840,2776,2824,2512,2200,1888,952,640]],mX := 1888,mY := 1888 },{ d := 80,rate := 32,bX := (-24),bY := (-24),free := [79,159],frozen := [],rX := [[256,384,512,640,256,128,0,128,512,640,512,384,256],[384,256,128,0,128,256,640,512,128,0,128,256,384]],rY := [[0,128,256,384,256,128,256,384,768,384,256,128,0],[768,640,512,128,0,128,512,640,512,384,512,640,768]],pX := [[0],[256,384,512,640,256,128,0,128,512,640,512,384,256],[640,768,896,1024,896,768,896,1024,1152,1280,1152,768,640,768,1152,1280,1152,1024,896,768,896,1024,896,768,640]],pY := [[0],[0,128,256,384,256,128,256,384,768,384,256,128,0],[768,896,1024,1152,1024,896,1024,1152,1536,1408,1280,896,768,896,1280,1408,1280,1152,1280,1408,1536,1152,1024,896,768]],mX := 640,mY := 768 },{ d := 81,rate := 54,bX := (-24),bY := (-24),free := [80,161],frozen := [],rX := [[0,216,568,792,1440,2152,2368,2152,1440,792,568,216,0],[2368,2016,1792,1080,432,216,0,216,432,1080,1792,2016,2368]],rY := [[0,216,432,792,1440,2152,2800,2152,1440,792,432,216,0],[2800,2584,2224,1512,864,216,0,216,864,1512,2224,2584,2800]],pX := [[0],[0,216,568,792,1440,2152,2368,2152,1440,792,568,216,0],[2368,2584,2936,3160,3808,4520,4736,4520,4168,3944,3232,2584,2368,2584,3232,3944,4168,4520,4736,4520,3808,3160,2936,2584,2368]],pY := [[0],[0,216,432,792,1440,2152,2800,2152,1440,792,432,216,0],[2800,3016,3232,3592,4240,4952,5600,5384,5024,4376,3664,3016,2800,3016,3664,4376,5024,5384,5600,4952,4240,3592,3232,3016,2800]],mX := 2368,mY := 2800 },{ d := 82,rate := 40,bX := (-24),bY := (-24),free := [81,163],frozen := [],rX := [[0,160,320,480,640,736,784,736,640,480,320,160,0],[896,736,576,416,256,160,112,160,0,416,576,736,896]],rY := [[0,160,320,480,640,736,640,736,640,480,320,160,16],[880,736,576,416,0,160,256,160,256,416,576,736,896]],pX := [[0],[0,160,320,480,640,736,784,736,640,480,320,160,0],[896,1056,1216,1376,1536,1632,1680,1632,1536,1376,1216,1056,896,1056,1216,1376,1536,1632,1680,1632,1536,1376,1216,1056,896]],pY := [[0],[0,160,320,480,640,736,640,736,640,480,320,160,16],[880,1040,1200,1360,1520,1616,1520,1616,1520,1376,1216,1056,896,1056,1216,1376,1536,1632,1536,1632,1536,1376,1216,1056,912]],mX := 896,mY := 896 },{ d := 83,rate := 82,bX := (-24),bY := (-24),free := [82,165],frozen := [],rX := [[1312,984,1312,1640,1968,1868,2048,1952,1968,1640,1312,328,0],[2048,1064,736,408,80,96,0,180,80,408,736,1064,736]],rY := [[1312,984,1312,1640,1968,1868,2048,1868,1968,1640,1312,328,0],[2048,1064,736,408,80,180,0,180,80,408,736,1064,736]],pX := [[0],[1312,984,1312,1640,1968,1868,2048,1952,1968,1640,1312,328,0],[3360,3032,3360,3688,4016,3916,4096,4000,4016,3688,3360,2376,2048,2376,2704,3032,2932,3112,3016,3032,2704,2376,2048,1064,736]],pY := [[0],[1312,984,1312,1640,1968,1868,2048,1868,1968,1640,1312,328,0],[3360,3032,3360,3688,4016,3916,4096,3916,4016,3688,3360,2376,2048,2376,2704,3032,2932,3112,2932,3032,2704,2376,2048,1064,736]],mX := 2048,mY := 2048 },{ d := 84,rate := 24,bX := (-24),bY := (-24),free := [83],frozen := [167],rX := [[13824,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0]],rY := [[13824,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0]],pX := [[0],[13824,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0]],pY := [[0],[13824,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0]],mX := 0,mY := 0 }
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c1_ok_hdr : checkS1Header c1_n shared_phiL shared_wL c1_pins c1_sc c1_rows c1_cols c1_forbMs c1_bands c1_menus = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c1_ok_b0 : (c1_bands.take 2).all (checkBand c1_n shared_phiL c1_pins c1_sc) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c1_ok_b1 : ((c1_bands.drop 2).take 4).all (checkBand c1_n shared_phiL c1_pins c1_sc) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c1_ok_b2 : (((c1_bands.drop 2).drop 4).take 12).all (checkBand c1_n shared_phiL c1_pins c1_sc) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c1_ok_b3 : (((c1_bands.drop 2).drop 4).drop 12).all (checkBand c1_n shared_phiL c1_pins c1_sc) = true := by rfl

private theorem c1_ok_meta : checkS1Meta c1_n shared_phiL shared_wL c1_pins c1_sc c1_rows c1_cols c1_forbMs c1_bands c1_menus = true :=
  checkS1Meta_of_parts c1_ok_hdr (list_all_of_take_drop 2 _ c1_ok_b0 (list_all_of_take_drop 4 _ c1_ok_b1 (list_all_of_take_drop 12 _ c1_ok_b2 c1_ok_b3)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c1_ok_r0 : checkRowsTake c1_n c1_cols c1_pins c1_sc c1_bands 42 0 shared_wL c1_rows c1_forbMs c1_menus = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c1_ok_r1 : checkRowsTake c1_n c1_cols c1_pins c1_sc c1_bands 42 42 (shared_wL.drop 42) (c1_rows.drop 42) (c1_forbMs.drop 42) (c1_menus.drop 42) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c1_ok_r2 : checkRowsTake c1_n c1_cols c1_pins c1_sc c1_bands 42 84 ((shared_wL.drop 42).drop 42) ((c1_rows.drop 42).drop 42) ((c1_forbMs.drop 42).drop 42) ((c1_menus.drop 42).drop 42) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c1_ok_r3 : checkAllRows c1_n c1_cols c1_pins c1_sc c1_bands 126 (((shared_wL.drop 42).drop 42).drop 42) (((c1_rows.drop 42).drop 42).drop 42) (((c1_forbMs.drop 42).drop 42).drop 42) (((c1_menus.drop 42).drop 42).drop 42) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c1_ok_check : checkS1Any c1_n shared_phiL shared_wL c1_pins c1_sc c1_rows c1_cols c1_forbMs c1_bands c1_menus = true :=
  checkS1Any_of_meta_rows c1_ok_meta (checkAllRows_of_take 42 0 _ _ _ _ c1_ok_r0 (checkAllRows_of_take 42 42 _ _ _ _ c1_ok_r1 (checkAllRows_of_take 42 84 _ _ _ _ c1_ok_r2 c1_ok_r3)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c1_ok_cap : decide (totalCap c1_n c1_sc shared_phiL c1_rows c1_cols c1_bands < c1_sc * (4 * ((c1_target : Int) + 1))) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem hphi_n : ∀ d, d ∈ Icc 1 (13 * 13 / 2) → nthD shared_phiL d 0 = (d.totient : Int) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem hw_n : ∀ i : Fin (13 * 13), nthD shared_wL i.val 0 = (W (13 * 13) (i.val + 1) : Int) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem c0_mask : ∀ s : Fin 13 × Fin 13,
    s.1.val ≤ s.2.val → s.2.val < 7 → (s.1.val ≠ 0 ∨ s.2.val ≠ 0) →
    (nthD c0_forbMs 167 0).testBit (13 * s.1.val + s.2.val) = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem c1_mask : ∀ s : Fin 13 × Fin 13,
    isCornerOrAdjB 13 s = false →
    (nthD c1_forbMs 119 0).testBit (13 * s.1.val + s.2.val) = false := by decide +kernel

set_option maxRecDepth 200000 in
private theorem bound_not_corner_167 (q0 : Fin (13*13) ≃ Fin 13 × Fin 13)
    (hnc : ¬(((q0 ⟨167, by decide⟩).1.val = 0 ∨ (q0 ⟨167, by decide⟩).1.val = 12) ∧
             ((q0 ⟨167, by decide⟩).2.val = 0 ∨ (q0 ⟨167, by decide⟩).2.val = 12))) :
    OMA.S_oeis_a261177.val 13 (fun s => (q0.symm s).val + 1) ≤ 3216080 := by
  have hb : isCornerB 13 (q0 ⟨167, by decide⟩) = false := by
    unfold isCornerB; cases h : ((q0 ⟨167, by decide⟩).1.val == 0 || (q0 ⟨167, by decide⟩).1.val == 12) <;>
    cases k : ((q0 ⟨167, by decide⟩).2.val == 0 || (q0 ⟨167, by decide⟩).2.val == 12) <;> simp_all
  obtain ⟨q, hval, hle, hlt, hne⟩ := exists_d4_in_fd_corner q0 ⟨167, by decide⟩ hb
  rw [← hval]
  exact checkS1Any_sound c0_ok_check (decide_eq_true_eq.mp c0_ok_cap)
    hphi_n hw_n q (fun _ hp => nomatch hp)
    (forb_of_single (by decide) rfl q fun _ => c0_mask _ hle hlt hne)

set_option maxRecDepth 200000 in
private theorem bound_not_adj_119 (q0 : Fin (13*13) ≃ Fin 13 × Fin 13)
    (h0 : ((q0 ⟨167, by decide⟩).1.val = 0 ∨ (q0 ⟨167, by decide⟩).1.val = 12) ∧
          ((q0 ⟨167, by decide⟩).2.val = 0 ∨ (q0 ⟨167, by decide⟩).2.val = 12))
    (hna : ¬((q0 ⟨119, by decide⟩).1.val + (q0 ⟨119, by decide⟩).2.val ≤ 1 ∨
             (q0 ⟨119, by decide⟩).1.val + (12 - (q0 ⟨119, by decide⟩).2.val) ≤ 1 ∨
             (12 - (q0 ⟨119, by decide⟩).1.val) + (q0 ⟨119, by decide⟩).2.val ≤ 1 ∨
             (12 - (q0 ⟨119, by decide⟩).1.val) + (12 - (q0 ⟨119, by decide⟩).2.val) ≤ 1)) :
    OMA.S_oeis_a261177.val 13 (fun s => (q0.symm s).val + 1) ≤ 3216080 := by
  have hb : isCornerOrAdjB 13 (q0 ⟨119, by decide⟩) = false := by
    unfold isCornerOrAdjB
    cases a : decide ((q0 ⟨119, by decide⟩).1.val + (q0 ⟨119, by decide⟩).2.val ≤ 1) <;>
    cases b : decide ((q0 ⟨119, by decide⟩).1.val + (12 - (q0 ⟨119, by decide⟩).2.val) ≤ 1) <;>
    cases c : decide ((12 - (q0 ⟨119, by decide⟩).1.val) + (q0 ⟨119, by decide⟩).2.val ≤ 1) <;>
    cases d : decide ((12 - (q0 ⟨119, by decide⟩).1.val) + (12 - (q0 ⟨119, by decide⟩).2.val) ≤ 1) <;>
    simp_all <;> omega
  obtain ⟨q, hval, hzero, _, hcadjk⟩ := exists_d4_corner_to_zero (by omega) q0 ⟨167, by decide⟩ h0
  rw [← hval]
  exact checkS1Any_sound c1_ok_check (decide_eq_true_eq.mp c1_ok_cap)
    hphi_n hw_n q (hpins_single_zero (by decide) hzero)
    (forb_of_single (by decide) rfl q fun _ => c1_mask _ ((hcadjk _).trans hb))

def H1 : Prop :=
    let I := Fin (13*13)
  let S := Fin 13 × Fin 13
  let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
  let W (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
  let key := fun x : {i // C i} → S => toLex (fun i => finProdFinEquiv (x i))
  let cr (s : S) := (s.1.val = 0 ∨ s.1.val = 12) ∧ (s.2.val = 0 ∨ s.2.val = 12)
  ∀ x : {i // C i} → S, Function.Injective x →
  (∀ (g : Equiv.Perm I) (h : Equiv.Perm S) (y : {i // C i} → S),
  (∀ i j, i ≠ j → W (g i) (g j) = W i j) →
  (∀ s t, D (h s) (h t) = D s t) →
  (∀ i, ∃ j : {j // C j}, g i.val = j.val ∧ y i = h (x j)) →
  key x ≤ key y) →
  (∀ i : {i // C i}, (i.val = 167 → cr (x i)) ∧ (i.val = 119 → cr (x i))) →
  let R := {s // s ∉ Set.range x}
  let P := {i // ¬C i}
  let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ 13*13/2
  let X (s : S) : ℤ := s.1.val
  let Y (s : S) : ℤ := s.2.val
  let a (i : Subtype A) (j : Subtype C) := W i.val.val j.val - 1
  let w (i : Subtype A) (s : R) :=
  (∑ j, a i j) * ((X s.val)^2 + (Y s.val)^2) -
  2 * (∑ j, a i j * X (x j)) * X s.val -
  2 * (∑ j, a i j * Y (x j)) * Y s.val
  let b (i : Subtype A) := ∑ j, a i j * ((X (x j))^2 + (Y (x j))^2)
  ∃ (L : Subtype A → Finset R) (u : Subtype A → ℤ) (v : R → ℤ),
  (∀ i, (L i).card = Fintype.card (Subtype A) ∧
  ∀ s, s ∉ L i → ∀ t ∈ L i, w i s ≤ w i t) ∧
  (∀ i, ∀ s ∈ L i, w i s ≤ u i + v s) ∧ (∀ s, 0 ≤ v s) ∧
  (∑ s, ∑ t, D s t) +
  (∑ i : {i // C i}, ∑ j : {j // C j}, (W i.val j.val - 1) * D (x i) (x j)) +
  2 * ((∑ i, b i) + (∑ i, u i) + ∑ s, v s) < 2*((3216080:ℤ)+1)

def H2 : Prop :=
    let I := Fin (13*13)
  let S := Fin 13 × Fin 13
  let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
  let W (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
  let key := fun x : {i // C i} → S => toLex (fun i => finProdFinEquiv (x i))
  let cr (s : S) := (s.1.val = 0 ∨ s.1.val = 12) ∧ (s.2.val = 0 ∨ s.2.val = 12)
  let adj (s : S) := s.1.val + s.2.val ≤ 1 ∨ s.1.val + (12 - s.2.val) ≤ 1 ∨ (12 - s.1.val) + s.2.val ≤ 1 ∨ (12 - s.1.val) + (12 - s.2.val) ≤ 1
  ∀ x : {i // C i} → S, Function.Injective x →
  (∀ (g : Equiv.Perm I) (h : Equiv.Perm S) (y : {i // C i} → S),
  (∀ i j, i ≠ j → W (g i) (g j) = W i j) →
  (∀ s t, D (h s) (h t) = D s t) →
  (∀ i, ∃ j : {j // C j}, g i.val = j.val ∧ y i = h (x j)) →
  key x ≤ key y) →
  (∀ i : {i // C i}, (i.val = 167 → cr (x i)) ∧ (i.val = 119 → ¬cr (x i) ∧ adj (x i))) →
  let R := {s // s ∉ Set.range x}
  let P := {i // ¬C i}
  let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ 13*13/2
  let X (s : S) : ℤ := s.1.val
  let Y (s : S) : ℤ := s.2.val
  let a (i : Subtype A) (j : Subtype C) := W i.val.val j.val - 1
  let w (i : Subtype A) (s : R) :=
  (∑ j, a i j) * ((X s.val)^2 + (Y s.val)^2) -
  2 * (∑ j, a i j * X (x j)) * X s.val -
  2 * (∑ j, a i j * Y (x j)) * Y s.val
  let b (i : Subtype A) := ∑ j, a i j * ((X (x j))^2 + (Y (x j))^2)
  ∃ (L : Subtype A → Finset R) (u : Subtype A → ℤ) (v : R → ℤ),
  (∀ i, (L i).card = Fintype.card (Subtype A) ∧
  ∀ s, s ∉ L i → ∀ t ∈ L i, w i s ≤ w i t) ∧
  (∀ i, ∀ s ∈ L i, w i s ≤ u i + v s) ∧ (∀ s, 0 ≤ v s) ∧
  (∑ s, ∑ t, D s t) +
  (∑ i : {i // C i}, ∑ j : {j // C j}, (W i.val j.val - 1) * D (x i) (x j)) +
  2 * ((∑ i, b i) + (∑ i, u i) + ∑ s, v s) < 2*((3216080:ℤ)+1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1.H2 := by
  intro h1 h2 m hm
  subst hm
  dsimp only
  intro x hx canon
  let I := Fin (13*13)
  let S := Fin 13 × Fin 13
  let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
  let cr (s : S) := (s.1.val = 0 ∨ s.1.val = 12) ∧ (s.2.val = 0 ∨ s.2.val = 12)
  let adj (s : S) := s.1.val + s.2.val ≤ 1 ∨ s.1.val + (12 - s.2.val) ≤ 1 ∨ (12 - s.1.val) + s.2.val ≤ 1 ∨ (12 - s.1.val) + (12 - s.2.val) ≤ 1
  have hc_167 : C ⟨167, by decide⟩ := by decide
  have hc_119 : C ⟨119, by decide⟩ := by decide
  by_cases h_167 : cr (x ⟨⟨167, by decide⟩, hc_167⟩)
  · by_cases h_119 : adj (x ⟨⟨119, by decide⟩, hc_119⟩)
    · by_cases hs : cr (x ⟨⟨119, by decide⟩, hc_119⟩)
      · exact h1 x hx canon (fun i => ⟨(fun heq => by have : i = ⟨⟨167, by decide⟩, hc_167⟩ := Subtype.ext heq; rw [this]; exact h_167), (fun heq => by have : i = ⟨⟨119, by decide⟩, hc_119⟩ := Subtype.ext heq; rw [this]; exact hs)⟩)
      · exact h2 x hx canon (fun i => ⟨(fun heq => by have : i = ⟨⟨167, by decide⟩, hc_167⟩ := Subtype.ext heq; rw [this]; exact h_167), (fun heq => by have : i = ⟨⟨119, by decide⟩, hc_119⟩ := Subtype.ext heq; rw [this]; exact ⟨hs, h_119⟩)⟩)
    · exact hall_of_val_bound 13 3216080 x hx (fun q hq => bound_not_adj_119 q (by rw [hq ⟨⟨167, by decide⟩, hc_167⟩]; exact h_167) (by rw [hq ⟨⟨119, by decide⟩, hc_119⟩]; exact h_119))
  · exact hall_of_val_bound 13 3216080 x hx (fun q hq => bound_not_corner_167 q (by rw [hq ⟨⟨167, by decide⟩, hc_167⟩]; exact h_167))

end OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1_H2_R1
