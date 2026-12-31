import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1

/- Side-10 Delacorte corner-lock reduction (a(10) ≤ 593378). Credit @Magicalliuning, AI-assisted. Uses certified Stage-1 integer duals to force label 90 into a corner and labels 84, 60, 96 into corner-or-adjacent cells, splitting the surviving core by whether 84 occupies a corner or a strictly corner-adjacent cell. -/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1_H1_R1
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
      have low := OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1.common _ _ ne
      have h := (p.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ (k.val.val+1))).resolve_right
        (by intro eq; exact hi ⟨p.one_lt,eq ▸ low⟩)
      unfold Wg; rw [h]; rfl
    rw [one,sub_self,zero_mul]
  have moment (i : Subtype A) (s : R) : gain i.val s = w i s + b i :=
    OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1.single_row (a i) (fun j => X (x j)) (fun j => Y (x j)) (X s.val) (Y s.val)
  obtain ⟨equiv⟩ := e
  apply (OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1.short_iff A gain equiv free w b moment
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


private def c0_n : Nat := 10
private def c0_target : Nat := 593378
private def c0_sc : Int := 1
set_option maxRecDepth 200000 in
private def shared_phiL : List Int := [0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8,20,12,18,12,28,8,30,16,20,16,24,12,36,18,24,16,40,12,42,20,24,22,46,16,42,20]
set_option maxRecDepth 200000 in
private def shared_wL : List Int := [100,150,166,200,180,248,184,248,232,270,190,330,184,276,294,296,180,344,190,360,298,280,188,410,260,270,286,362,184,440,190,344,316,262,312,450,172,276,298,440,180,446,184,370,408,282,192,490,268,390,246,320,100,398,270,410,256,234,100,562,100,240,364,344,264,438,100,312,254,444,100,530,100,222,374,326,274,416,100,488,286,230,100,564,260,234,250,418,100,584,268,332,256,242,270,538,100,360,382,480]
private def c0_pins : List (Nat × Nat) := []
set_option maxRecDepth 200000 in
private def c0_rows : List Int := [0,500,788,1560,1040,3416,1144,3416,2648,4564,1300,8906,(-6664),4624,5988,5912,(-7216),9603,(-5836),11002,6171,5017,(-6111),13966,2835,4020,5238,10471,(-6664),15936,(-5836),9087,7526,3028,7128,16438,(-4608),4688,5964,15578,(-560),15896,176,11746,6704,5082,8,15996,3857,12146,1332,8117,0,13846,4564,14267,2472,(-36),0,13548,0,648,11667,8834,3384,15911,0,7253,2244,16184,0,17637,0,1876,12379,8492,4796,14808,0,17277,5229,2100,0,17975,2992,2252,1788,14947,0,(-16552),3872,9006,2472,2692,4116,17811,0,10661,12858,17190]
set_option maxRecDepth 200000 in
private def c0_cols : List Int := [52782,37367,26567,20472,17848,17848,20472,26567,37067,52782,37067,23365,15483,11096,8984,8984,11096,15480,23369,37067,26567,15480,8984,5240,3640,3640,5240,8984,15480,26567,20472,11096,5240,2200,1000,1000,2200,5240,11096,20472,17848,8984,3640,1000,200,200,1000,3640,8984,17848,17848,8984,3640,1000,200,200,1000,3640,8984,17848,20472,11096,5240,2200,1000,1000,2200,5240,11096,20472,26567,15480,8984,5240,3640,3640,5240,8984,15480,26567,37067,23361,15480,11096,8984,8984,11096,15480,23365,37067,52779,37068,26567,20473,17848,17848,20472,26577,37064,52779]
set_option maxRecDepth 200000 in
private def c0_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1267650600228229383878717966305,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 200000 in
private def c0_menus : List (List (Nat × Nat)) := [
  [],[],[],[],[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(8,0)],[(9,0)],[(10,0)],[(11,0)],[(0,1),(12,0)],[(13,0)],[(1,1),(14,0)],[(15,0)],[(2,1),(16,0)],[(17,0)],[(3,1),(18,0)],[(19,0)],[(4,1),(20,0)],[(21,0)],[(5,1),(22,0)],[(23,0)],[(0,2),(6,1),(24,0)],[(25,0)],[(7,1),(26,0)],[(1,2),(27,0)],[(8,1),(28,0)],[(29,0)],[(2,2),(9,1),(30,0)],[(31,0)],[(10,1),(32,0)],[(3,2),(33,0)],[(11,1),(34,0)],[(35,0)],[(0,3),(4,2),(12,1),(36,0)],[(37,0)],[(13,1),(38,0)],[(5,2)],[(1,3),(14,1)],[],[(6,2),(15,1)],[],[(2,3),(16,1)],[(7,2)],[(17,1)],[],[(0,4),(3,3),(8,2),(18,1)],[],[(19,1)],[(9,2)],[(4,3),(20,1)],[(1,4)],[(10,2),(21,1)],[],[(5,3),(22,1)],[(11,2)],[(2,4),(23,1)],[],[(0,5),(6,3),(12,2),(24,1)],[],[(25,1)],[(3,4),(13,2)],[(7,3),(26,1)],[],[(1,5),(14,2),(27,1)],[],[(4,4),(8,3),(28,1)],[(15,2)],[(29,1)],[],[(0,6),(2,5),(9,3),(16,2),(30,1)],[(5,4)],[(31,1)],[(17,2)],[(10,3),(32,1)],[],[(3,5),(6,4),(18,2),(33,1)],[(1,6)],[(11,3),(34,1)],[(19,2)],[(35,1)],[(7,4)],[(0,7),(4,5),(12,3),(20,2),(36,1)],[],[(2,6),(37,1)],[(21,2)],[(8,4),(13,3),(38,1)]
]
set_option maxRecDepth 200000 in
private def c0_bands : List Band1 := [
  { d := 12,rate := 4,bX := (-72),bY := (-72),free := [11,23,35,47,59,71,83,95],frozen := [],rX := [[100,31,0,107,91,91,107,0,36,100],[632,563,623,624,0,32,128,625,568,632],[2129,2189,1935,928,47,0,784,1847,2188,2188],[4251,4252,4196,1616,224,0,1392,2991,4250,4251],[8989,7125,4379,1701,0,50,1667,4302,7020,8989],[6925,6046,4096,1744,113,0,1648,4000,5950,6925],[8701,7021,4462,1840,96,0,1648,4267,6919,8701],[6252,5452,3744,1552,64,0,1296,3617,5452,6252]],rY := [[216,39,0,223,207,207,223,4,35,216],[726,710,720,719,710,0,719,718,705,726],[2268,2267,1936,927,0,3,783,1936,2247,2268],[3992,3991,2575,1231,32,0,1072,2637,3993,3992],[9091,7156,8899,1651,0,94,1632,4359,7075,9091],[6665,5738,3697,1745,113,0,1634,3987,5693,6665],[8602,7035,4482,1744,96,0,1552,4241,6894,8602],[6506,5674,3905,1680,128,0,1552,3873,5710,6506]],pX := [[0],[100,31,0,107,91,91,107,0,36,100],[732,663,723,739,723,730,739,725,730,732,732,723,739,732,723,739,725,668,732],[2861,2921,2852,2912,2928,2912,2919,2928,2920,2920,2921,2927,2927,2928,2927,2927,2928,2920,2920,2921,2927,2927,2920,2927,2927,2913,2920,2920],[7112,7172,7173,7163,7179,7180,7170,7179,7180,7172,7172,7178,7179,7179,7180,7179,7179,7180,7172,7177,7178,7179,7179,7178,7179,7179,7171,7172,7177,7178,7178,7177,7178,7178,7170,7171,7171],[16101,16161,16162,16152,16168,16169,16159,16168,16169,16161,16161,16167,16168,16168,16169,16168,16168,16169,16161,16166,16167,16168,16168,16169,16168,16168,16169,16161,16166,16167,16168,16168,16167,16168,16168,16160,16161,16166,16167,16167,16166,16167,16167,16159,16160,16160],[23026,23086,23087,23077,23093,23094,23084,23093,23094,23086,23086,23092,23093,23093,23094,23093,23093,23094,23086,23091,23092,23093,23093,23094,23093,23093,23094,23086,23091,23092,23093,23093,23094,23093,23093,23094,23086,23091,23092,23093,23093,23092,23093,23093,23085,23086,23091,23092,23092,23091,23092,23092,23084,23085,23085],[31727,31787,31788,31778,31794,31795,31785,31794,31795,31787,31787,31793,31794,31794,31795,31794,31794,31795,31787,31792,31793,31794,31794,31795,31794,31794,31795,31787,31792,31793,31794,31794,31795,31794,31794,31795,31787,31792,31793,31794,31794,31795,31794,31794,31795,31787,31792,31793,31794,31794,31793,31794,31794,31786,31787,31792,31793,31793,31792,31793,31793,31785,31786,31786],[37979,38039,38040,38030,38046,38047,38037,38046,38047,38039,38039,38045,38046,38046,38047,38046,38046,38047,38039,38044,38045,38046,38046,38047,38046,38046,38047,38039,38044,38045,38046,38046,38047,38046,38046,38047,38039,38044,38045,38046,38046,38047,38046,38046,38047,38039,38044,38045,38046,38046,38047,38046,38046,38047,38039,38044,38045,38046,38046,38045,38046,38046,38038,38039,38044,38045,38045,38044,38045,38045,38037,38038,38038]],pY := [[0],[216,39,0,223,207,207,223,4,35,216],[942,926,936,949,933,943,949,934,943,942,941,936,949,941,933,949,934,921,942],[3210,3209,3204,3217,3216,3211,3217,3216,3211,3210,3209,3208,3217,3216,3211,3217,3216,3211,3210,3209,3204,3217,3209,3201,3217,3202,3189,3210],[7202,7201,7200,7209,7208,7207,7209,7208,7207,7202,7201,7210,7209,7208,7210,7209,7208,7207,7202,7201,7210,7209,7208,7210,7209,7208,7203,7202,7201,7210,7209,7201,7210,7209,7194,7203,7202],[16293,16292,16291,16300,16299,16298,16300,16299,16298,16293,16292,16301,16300,16299,16301,16300,16299,16298,16293,16292,16301,16300,16299,16301,16300,16299,16298,16293,16292,16301,16300,16299,16301,16300,16299,16294,16293,16292,16301,16300,16292,16301,16300,16285,16294,16293],[22958,22957,22956,22965,22964,22963,22965,22964,22963,22958,22957,22966,22965,22964,22966,22965,22964,22963,22958,22957,22966,22965,22964,22966,22965,22964,22963,22958,22957,22966,22965,22964,22966,22965,22964,22963,22958,22957,22966,22965,22964,22966,22965,22964,22959,22958,22957,22966,22965,22957,22966,22965,22950,22959,22958],[31560,31559,31558,31567,31566,31565,31567,31566,31565,31560,31559,31568,31567,31566,31568,31567,31566,31565,31560,31559,31568,31567,31566,31568,31567,31566,31565,31560,31559,31568,31567,31566,31568,31567,31566,31565,31560,31559,31568,31567,31566,31568,31567,31566,31565,31560,31559,31568,31567,31566,31568,31567,31566,31561,31560,31559,31568,31567,31559,31568,31567,31552,31561,31560],[38066,38065,38064,38073,38072,38071,38073,38072,38071,38066,38065,38074,38073,38072,38074,38073,38072,38071,38066,38065,38074,38073,38072,38074,38073,38072,38071,38066,38065,38074,38073,38072,38074,38073,38072,38071,38066,38065,38074,38073,38072,38074,38073,38072,38071,38066,38065,38074,38073,38072,38074,38073,38072,38071,38066,38065,38074,38073,38072,38074,38073,38072,38067,38066,38065,38074,38073,38065,38074,38073,38058,38067,38066]],mX := 38039,mY := 38066 },{ d := 13,rate := 12,bX := (-63),bY := (-63),free := [12,25,38,51,64,77,90],frozen := [],rX := [[0,2976,3904,3872,3904,3904,3872,3904,2976,0],[0,224,192,224,224,224,224,192,224,0],[48,48,48,48,0,0,48,48,48,48],[64,64,64,0,64,64,0,64,64,64],[0,416,416,416,416,416,416,416,416,0],[689,688,688,512,0,0,512,689,689,689],[0,288,256,288,256,256,288,256,288,0]],rY := [[0,2976,3904,3904,3904,3904,3904,3904,2976,0],[0,256,256,256,208,256,256,256,256,0],[48,272,272,48,0,0,48,272,272,48],[196,20,0,132,196,196,132,4,4,196],[0,416,416,416,416,416,416,416,416,0],[689,567,689,512,0,0,512,689,563,689],[0,288,288,288,256,256,288,288,288,0]],pX := [[0],[0,2976,3904,3872,3904,3904,3872,3904,2976,0],[0,2976,3904,4128,4096,4128,4128,4128,4128,4128,4128,4128,4128,4128,4096,4128,3904,2976,0],[48,3024,3952,4176,4176,4176,4176,4176,4176,4176,4176,4176,4176,4176,4176,4176,4176,4176,4176,4176,4176,4176,4176,4176,4176,3952,3024,48],[112,3088,4016,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4240,4016,3088,112],[112,3088,4016,4432,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4432,4016,3088,112],[801,3777,4705,5121,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5345,5121,4705,3777,801],[801,3777,4705,5121,5409,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5633,5409,5121,4705,3777,801]],pY := [[0],[0,2976,3904,3904,3904,3904,3904,3904,2976,0],[0,2976,3904,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,3904,2976,0],[48,3024,3952,4208,4432,4432,4432,4432,4432,4432,4432,4432,4432,4432,4432,4432,4432,4432,4432,4432,4432,4432,4432,4432,4208,3952,3024,48],[244,3220,4148,4404,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4404,4148,3220,244],[244,3220,4148,4564,4820,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,5044,4820,4564,4148,3220,244],[933,3909,4837,5253,5509,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5733,5509,5253,4837,3909,933],[933,3909,4837,5253,5541,5797,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,6021,5797,5541,5253,4837,3909,933]],mX := 5621,mY := 6009 },{ d := 14,rate := 6,bX := (-63),bY := (-63),free := [13,27,41,55,69,83,97],frozen := [],rX := [[0,160,160,128,160,160,128,160,160,0],[470,438,4,470,294,294,470,0,438,470],[2332,2333,2001,928,48,0,882,2000,2333,2333],[834,630,833,560,0,0,560,834,638,834],[1773,1773,1713,832,0,0,832,1713,1773,1773],[48,0,0,48,0,0,48,0,0,48],[422,374,4,422,134,134,422,0,374,422]],rY := [[0,160,160,128,160,160,128,160,160,0],[399,367,0,399,223,223,399,0,367,399],[2527,2527,2195,1124,144,0,976,2197,2527,2527],[833,833,833,560,0,0,560,833,833,833],[1769,1769,1713,832,0,0,832,1713,1769,1769],[48,0,0,48,0,0,48,0,0,48],[422,374,0,422,134,134,422,0,374,422]],pX := [[0],[0,160,160,128,160,160,128,160,160,0],[470,630,630,598,630,630,598,630,630,598,630,630,598,630,630,598,630,630,470],[2802,2962,2963,2963,2962,2963,2963,2962,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2803],[3636,3796,3797,3797,3796,3797,3797,3796,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3797,3637],[5409,5569,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5570,5410],[5457,5617,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5618,5458],[5879,6039,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,6040,5880]],pY := [[0],[0,160,160,128,160,160,128,160,160,0],[399,559,559,527,559,559,527,559,559,527,559,559,527,559,559,527,559,559,399],[2926,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,3086,2926],[3759,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3919,3759],[5528,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5688,5528],[5576,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5736,5576],[5998,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,6158,5998]],mX := 6034,mY := 6152 },{ d := 15,rate := 8,bX := (-54),bY := (-54),free := [14,29,44,59,74,89],frozen := [],rX := [[0,21,38,56,30,30,21,38,24,0],[1535,1517,1649,832,0,0,852,1650,1562,1688],[0,21,1448,2263,2679,3543,4855,5768,6071,6105],[34,8,26,0,17,35,53,74,95,127],[17,35,8,12,0,18,35,56,88,110],[18609,16851,9231,3088,0,13329,12465,11665,10929,10257]],rY := [[242,250,264,23,272,272,0,267,250,242],[1848,1766,1835,953,121,0,761,1585,1500,1835],[0,8,992,1231,1264,1936,3056,3767,3750,3732],[4546,4529,0,4497,4498,4484,4498,4493,4507,4533],[63,46,50,32,0,1,27,10,36,50],[5728,6656,5377,4864,4000,3072,2208,1408,672,0]],pX := [[0],[0,21,38,56,30,30,21,38,24,0],[1535,1556,1649,1670,1687,1705,1679,1679,1671,1688,1709,1726,1744,1718,1718,1709,1726,1712,1688],[1535,1556,2983,3798,4214,5078,6390,7303,7606,7640,7720,7754,7775,7792,7810,7784,7784,7776,7793,7814,7831,7849,7823,7823,7814,7831,7817,7793],[1569,1590,3017,3832,4248,5112,6424,7337,7640,7674,7754,7788,7809,7826,7844,7818,7836,7810,7828,7849,7881,7902,7919,7937,7911,7911,7903,7920,7941,7958,7976,7950,7950,7941,7958,7944,7920],[1586,1607,3034,3849,4265,5129,6441,7354,7657,7691,7771,7805,7826,7844,7861,7879,7853,7871,7845,7876,7898,7919,7937,7954,7972,7946,7949,7938,7969,7991,8012,8029,8047,8021,8021,8013,8030,8051,8068,8086,8060,8060,8051,8068,8054,8030],[20195,20216,21643,22458,22874,23738,25050,25963,26266,26300,26380,26414,26435,26453,26470,26488,26462,26480,26454,26485,26507,26528,26546,26563,26581,26555,26558,26547,26578,26600,26621,26638,26656,26630,26630,26622,26639,26660,26677,26695,26669,26669,26660,26677,26663,26639,24881,21380,21397,21383,21359,20495,19695,18959,18287]],pY := [[0],[242,250,264,23,272,272,0,267,250,242],[2090,2098,2112,2085,2120,2120,2107,2115,2098,2102,2085,2099,1858,2107,2107,1835,2102,2085,2077],[2090,2098,3082,3321,3354,4026,5146,5857,5865,5879,5862,5887,5887,5874,5882,5865,5869,5852,5866,5849,5874,5874,5857,5869,5852,5844,5827,5809],[6636,6644,7628,7867,7900,8572,9692,10403,10411,10425,10408,10433,10433,10420,10428,10411,10415,10398,10412,10395,10420,10420,10407,10415,10398,10402,10385,10399,10382,10407,10407,10390,10402,10385,10377,10360,10342],[6699,6707,7691,7930,7963,8635,9755,10466,10474,10488,10471,10496,10496,10483,10491,10474,10478,10461,10475,10469,10483,10483,10470,10478,10461,10465,10448,10462,10456,10470,10470,10457,10465,10448,10452,10435,10449,10443,10457,10457,10440,10452,10435,10427,10410,10392],[12427,13355,13419,14347,14586,14619,15483,16411,17122,17130,17144,17127,17152,17152,17139,17147,17130,17134,17117,17131,17125,17139,17139,17126,17134,17117,17121,17104,17118,17112,17126,17126,17113,17121,17104,17108,17091,17105,17099,17113,17113,17096,17108,17091,17083,17066,17048,15769,15256,14392,13464,12600,11800,11064,10392]],mX := 26547,mY := 17104 },{ d := 16,rate := 8,bX := (-54),bY := (-54),free := [15,31,47,63,79,95],frozen := [],rX := [[256,256,256,0,256,256,0,256,256,256],[387,116,0,387,387,387,387,3,122,387],[1364,1365,0,1365,1365,1365,1365,1365,1365,1365],[119,119,2,119,119,119,119,0,119,119],[4141,4141,3121,1408,0,30,1438,3117,4141,4141],[480,288,128,32,0,32,64,160,320,480]],rY := [[256,256,256,0,256,256,0,256,256,256],[118,118,0,118,118,118,118,3,118,118],[0,0,0,0,0,0,0,0,0,0],[640,119,0,640,640,640,640,4,119,640],[4157,4157,3144,1431,64,0,1408,3121,4157,4157],[448,288,192,128,32,0,32,128,288,448]],pX := [[0],[256,256,256,0,256,256,0,256,256,256],[643,643,643,643,643,643,643,643,643,643,643,643,643,643,643,643,643,643,643],[2007,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008,2008],[2126,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127],[6267,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268,6268],[6747,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748,6748]],pY := [[0],[256,256,256,0,256,256,0,256,256,256],[374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374],[374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374],[1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014],[5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171],[5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619,5619]],mX := 6748,mY := 5619 },{ d := 17,rate := 16,bX := (-45),bY := (-45),free := [16,33,50,67,84],frozen := [],rX := [[0,3104,4128,4128,4128,4128,4128,4128,3104,0],[0,416,416,416,416,416,397,416,416,0],[0,992,992,848,992,992,848,992,992,0],[144,144,20,20,144,144,0,16,144,144],[0,512,512,480,512,512,480,512,512,0]],rY := [[0,3104,4128,4128,4128,4128,4128,4128,3104,0],[0,416,416,416,416,416,400,416,416,0],[0,992,992,848,992,992,848,992,992,0],[144,144,16,16,144,144,0,20,144,144],[0,512,512,480,512,512,480,512,512,0]],pX := [[0],[0,3104,4128,4128,4128,4128,4128,4128,3104,0],[0,3104,4128,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4128,3104,0],[0,3104,4128,5120,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5120,4128,3104,0],[144,3248,4272,5264,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5264,4272,3248,144],[144,3248,4272,5264,5776,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,5776,5264,4272,3248,144]],pY := [[0],[0,3104,4128,4128,4128,4128,4128,4128,3104,0],[0,3104,4128,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4128,3104,0],[0,3104,4128,5120,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5120,4128,3104,0],[144,3248,4272,5264,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5680,5264,4272,3248,144],[144,3248,4272,5264,5776,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,6192,5776,5264,4272,3248,144]],mX := 6176,mY := 6176 },{ d := 18,rate := 6,bX := (-45),bY := (-45),free := [17,35,53,71,89],frozen := [],rX := [[480,399,1,380,251,251,379,0,374,477],[342,294,104,54,6,5,53,0,103,152],[887,806,757,557,1,0,560,757,758,806],[478,288,98,48,0,0,48,96,192,288],[6480,5568,4704,3888,3120,2400,1728,1104,528,0]],rY := [[507,374,0,408,281,309,409,1,376,509],[198,150,99,51,51,0,52,52,186,152],[819,771,723,526,0,0,560,730,741,776],[288,144,48,0,0,2,2,50,146,242],[3360,5664,4848,3168,3360,2592,1872,1200,576,0]],pX := [[0],[480,399,1,380,251,251,379,0,374,477],[822,774,693,722,674,593,721,673,716,819,771,581,532,483,482,531,477,580,629],[1709,1661,1580,1609,1561,1480,1608,1579,1603,1706,1658,1577,1528,1480,1479,1527,1576,1577,1625,1577,1387,1338,1289,1289,1337,1386,1387,1435],[2187,2139,2058,2087,2039,1958,2086,2057,2081,2184,2136,2055,2006,1958,1957,2005,2054,2055,2103,2055,1865,1816,1768,1767,1815,1864,1865,1913,1865,1675,1626,1577,1577,1625,1674,1675,1723],[8667,8619,8538,8567,8519,8438,8566,8537,8561,8664,8616,8535,8486,8438,8437,8485,8534,8535,8583,8535,8345,8296,8248,8247,8295,8344,8345,8393,8345,8155,8106,8057,8057,8105,8154,8155,8203,7291,6427,5611,4843,4123,3451,2827,2251,1723]],pY := [[0],[507,374,0,408,281,309,409,1,376,509],[705,657,606,606,558,507,607,559,693,707,659,608,560,560,595,561,562,695,661],[1524,1476,1428,1425,1377,1329,1426,1435,1512,1526,1478,1430,1382,1379,1414,1423,1437,1514,1483,1435,1384,1336,1336,1371,1425,1436,1471,1437],[1812,1764,1716,1713,1665,1617,1714,1723,1800,1814,1766,1718,1670,1667,1702,1711,1725,1802,1771,1723,1672,1624,1624,1659,1713,1724,1759,1725,1677,1626,1578,1578,1613,1667,1678,1713,1679],[5172,7476,7428,7380,7377,7329,7281,7378,7387,7464,7478,7430,7382,7334,7331,7366,7375,7389,7466,7435,7387,7336,7288,7288,7323,7377,7388,7423,7389,7341,7290,7242,7242,7277,7331,7342,7377,7343,6527,5073,5039,4271,3551,2879,2255,1679]],mX := 8242,mY := 7282 },{ d := 19,rate := 18,bX := (-45),bY := (-45),free := [18,37,56,75,94],frozen := [],rX := [[0,2784,3568,3528,3568,3568,3528,3568,2784,0],[0,40,0,40,40,40,40,0,40,0],[0,672,672,608,672,672,608,672,672,0],[80,80,0,80,80,80,80,0,80,80],[0,224,224,224,176,176,224,176,224,0]],rY := [[0,2784,3568,3528,3568,3568,3528,3568,2784,0],[0,40,0,40,40,40,40,0,40,0],[0,672,672,608,672,672,608,672,672,0],[80,80,0,80,80,80,80,4,80,80],[0,224,224,224,176,176,224,224,224,0]],pX := [[0],[0,2784,3568,3528,3568,3568,3528,3568,2784,0],[0,2784,3568,3608,3568,3608,3608,3608,3608,3608,3608,3608,3608,3608,3568,3608,3568,2784,0],[0,2784,3568,4240,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4240,3568,2784,0],[80,2864,3648,4320,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4320,3648,2864,80],[80,2864,3648,4320,4544,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4544,4320,3648,2864,80]],pY := [[0],[0,2784,3568,3528,3568,3568,3528,3568,2784,0],[0,2784,3568,3608,3568,3608,3608,3608,3608,3608,3608,3608,3608,3608,3568,3608,3568,2784,0],[0,2784,3568,4240,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4240,3568,2784,0],[80,2864,3648,4320,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4360,4320,3648,2864,80],[80,2864,3648,4320,4544,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4584,4544,4320,3648,2864,80]],mX := 4566,mY := 4566 },{ d := 20,rate := 8,bX := (-45),bY := (-45),free := [19,39,59,79,99],frozen := [],rX := [[591,463,0,335,114,79,335,1,468,591],[448,380,256,192,30,0,192,286,410,508],[448,324,256,192,68,0,192,286,387,511],[320,256,128,64,0,0,64,162,286,380],[3082,3018,2607,1343,127,0,1056,2481,3021,3142]],rY := [[591,450,0,335,120,79,335,0,446,591],[1848,1766,1649,896,64,0,1592,1633,1756,1848],[455,327,256,174,16,0,199,240,363,455],[320,249,121,57,0,0,64,128,240,320],[3265,3162,2568,1216,0,0,1216,2641,3181,3265]],pX := [[0],[591,463,0,335,114,79,335,1,468,591],[1039,971,847,783,715,591,783,877,1001,1099,971,847,843,622,745,843,878,1001,1099],[1487,1419,1295,1231,1163,1039,1231,1325,1449,1550,1482,1358,1294,1226,1193,1294,1388,1512,1610,1482,1358,1354,1167,1256,1354,1389,1512,1610],[1807,1743,1675,1551,1487,1487,1551,1649,1773,1870,1806,1738,1614,1550,1550,1614,1735,1836,1930,1866,1738,1674,1610,1610,1674,1798,1896,1990,1866,1738,1734,1610,1640,1734,1798,1896,1990],[4889,4825,4761,4693,4569,4569,4633,4731,4855,4952,4888,4824,4756,4632,4632,4696,4817,4918,5012,4948,4884,4756,4692,4692,4756,4880,4978,5072,5008,4884,4816,4752,4752,4819,4940,5038,5132,5008,4880,4876,4752,4782,4876,4940,5038,5132]],pY := [[0],[591,450,0,335,120,79,335,0,446,591],[2439,2357,2240,2183,2101,1984,2183,2224,2347,2439,2357,2240,2183,1968,2091,2183,2224,2347,2439],[2894,2812,2695,2638,2556,2439,2638,2679,2802,2894,2812,2695,2638,2556,2546,2638,2710,2802,2894,2812,2695,2638,2455,2546,2638,2710,2802,2894],[3214,3143,3061,2958,2894,2894,2958,3022,3134,3214,3143,3061,2958,2894,2894,2958,3042,3134,3214,3143,3061,2958,2894,2894,2958,3042,3134,3214,3143,3015,2958,2894,2894,2958,3042,3134,3214],[6479,6408,6326,6223,6159,6159,6223,6287,6399,6479,6408,6326,6223,6159,6159,6223,6315,6399,6479,6408,6326,6223,6159,6159,6223,6315,6399,6479,6408,6326,6223,6159,6159,6223,6315,6399,6479,6408,6280,6223,6159,6159,6223,6315,6399,6479]],mX := 4684,mY := 6151 },{ d := 21,rate := 12,bX := (-36),bY := (-36),free := [20,41,62,83],frozen := [],rX := [[177,191,208,193,240,240,0,208,192,177],[63,48,32,16,0,0,14,32,46,63],[336,320,17,289,0,0,288,17,322,336],[624,384,192,48,0,48,192,336,480,624]],rY := [[178,193,209,0,240,240,0,210,193,180],[60,42,30,12,0,0,16,30,47,61],[335,322,17,288,0,1,289,18,320,336],[527,287,143,48,0,48,96,240,384,528]],pX := [[0],[177,191,208,193,240,240,0,208,192,177],[240,254,271,256,303,303,288,272,256,240,254,272,286,303,303,254,271,255,240],[576,590,607,592,639,639,624,608,592,577,593,608,625,639,639,624,608,592,576,594,608,625,639,639,593,607,591,576],[1200,1214,1231,1216,1263,1263,1248,1232,1216,1201,1217,1232,1249,1263,1263,1248,1232,1216,1201,1218,1232,1249,1263,1263,1248,1232,1216,1200,1218,1232,1249,1263,1263,1217,1231,1215,1200]],pY := [[0],[178,193,209,0,240,240,0,210,193,180],[238,253,269,251,300,300,282,270,253,240,256,270,287,301,301,257,271,254,241],[573,588,604,591,635,635,622,605,592,575,591,605,622,636,636,623,606,593,576,592,607,623,637,637,593,607,590,577],[1100,1115,1131,1118,1162,1162,1149,1132,1119,1102,1118,1132,1149,1163,1163,1150,1133,1120,1103,1119,1134,1150,1164,1164,1151,1134,1121,1104,1120,1135,1151,1165,1165,1121,1135,1118,1105]],mX := 1201,mY := 1103 },{ d := 22,rate := 10,bX := (-36),bY := (-36),free := [21,43,65,87],frozen := [],rX := [[64,97,96,0,95,95,0,96,98,64],[493,495,401,496,80,0,495,400,496,495],[1620,1618,1621,865,0,0,974,1621,1616,1622],[1153,1155,1154,720,80,0,640,1153,1156,1155]],rY := [[0,127,125,33,31,32,30,126,127,0],[496,497,402,496,80,0,498,403,497,495],[1622,1616,1621,974,0,0,976,1622,1620,1620],[1152,1153,1151,719,80,0,640,1152,1153,1151]],pX := [[0],[64,97,96,0,95,95,0,96,98,64],[557,590,592,591,593,592,590,592,591,593,592,594,591,591,593,592,594,593,559],[2177,2210,2212,2211,2213,2212,2214,2213,2211,2213,2212,2214,2213,2215,2214,2212,2214,2213,2215,2214,2216,2214,2213,2215,2214,2216,2215,2181],[3330,3363,3365,3367,3366,3368,3367,3369,3368,3367,3368,3367,3369,3368,3370,3369,3368,3369,3368,3370,3369,3371,3370,3369,3370,3369,3371,3370,3372,3371,3369,3371,3370,3372,3371,3370,3336]],pY := [[0],[0,127,125,33,31,32,30,126,127,0],[496,623,624,622,623,621,529,625,623,624,622,623,528,624,625,623,624,622,495],[2118,2245,2246,2244,2245,2243,2244,2247,2245,2246,2244,2245,2243,2246,2247,2245,2246,2244,2245,2243,2246,2247,2245,2246,2244,2244,2242,2115],[3270,3397,3398,3399,3397,3398,3396,3399,3400,3398,3399,3397,3398,3398,3399,3400,3398,3399,3397,3398,3398,3399,3400,3398,3399,3397,3398,3398,3399,3400,3398,3399,3397,3397,3395,3393,3266]],mX := 3368,mY := 3397 },{ d := 23,rate := 22,bX := (-36),bY := (-36),free := [22,45,68,91],frozen := [],rX := [[0,2848,3680,3676,3680,3680,3680,3680,2848,0],[40,36,40,0,40,40,0,40,40,40],[0,736,736,656,736,736,656,736,736,0],[120,32,0,88,120,120,88,0,32,120]],rY := [[0,2848,3680,3619,3680,3680,3619,3680,2848,0],[40,40,40,4,40,40,0,40,40,40],[0,736,736,656,736,736,656,736,736,0],[84,32,0,56,84,84,52,0,28,84]],pX := [[0],[0,2848,3680,3676,3680,3680,3680,3680,2848,0],[40,2888,3720,3716,3720,3720,3720,3720,3720,3720,3720,3720,3720,3720,3720,3720,3720,2888,40],[40,2888,3720,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,3720,2888,40],[160,3008,3840,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,4576,3840,3008,160]],pY := [[0],[0,2848,3680,3619,3680,3680,3619,3680,2848,0],[40,2888,3720,3720,3720,3720,3720,3720,3720,3720,3720,3720,3720,3720,3720,3720,3720,2888,40],[40,2888,3720,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,4456,3720,2888,40],[124,2972,3804,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,4540,3804,2972,124]],mX := 4576,mY := 4540 },{ d := 24,rate := 8,bX := (-36),bY := (-36),free := [23,47,71,95],frozen := [],rX := [[465,497,529,63,31,0,560,528,496,465],[529,498,466,0,32,64,32,371,497,529],[190,158,126,95,63,32,0,32,158,190],[256,128,32,0,32,0,32,64,160,256]],rY := [[1049,1080,1112,648,0,710,648,1114,1081,1049],[467,434,402,65,32,0,32,404,436,467],[466,434,402,64,32,0,30,62,434,466],[256,128,32,0,32,0,32,64,160,256]],pX := [[0],[465,497,529,63,31,0,560,528,496,465],[994,1026,1058,1027,995,529,1089,1058,1026,994,1026,1058,592,931,1057,1089,1057,1025,994],[1184,1216,1248,1217,1185,1153,1279,1248,1216,1184,1216,1248,1217,1185,1247,1279,1248,1216,1184,1216,1248,1089,1215,1247,1279,1247,1215,1184],[1440,1472,1504,1473,1441,1409,1535,1504,1472,1440,1472,1504,1473,1441,1503,1535,1504,1472,1440,1472,1504,1473,1471,1503,1535,1504,1472,1440,1472,1504,1375,1471,1503,1535,1503,1471,1440]],pY := [[0],[1049,1080,1112,648,0,710,648,1114,1081,1049],[1516,1547,1579,1546,1514,1177,1144,1581,1548,1516,1548,1579,1115,1146,1518,1550,1581,1548,1516],[1982,2013,2045,2013,1981,1948,1916,2047,2015,1983,2014,2045,2013,1981,1984,2016,2047,2015,1983,2014,2045,1581,1952,1984,2016,2047,2014,1982],[2238,2269,2301,2269,2237,2204,2172,2303,2271,2239,2270,2301,2269,2237,2240,2272,2303,2271,2239,2270,2301,2269,2237,2240,2272,2303,2271,2239,2270,2301,2112,2208,2240,2272,2303,2270,2238]],mX := 1440,mY := 2239 },{ d := 25,rate := 20,bX := (-36),bY := (-36),free := [24,49,74,99],frozen := [],rX := [[0,559,603,605,637,637,605,603,544,0],[808,852,801,416,0,767,370,755,810,751],[425,433,265,373,17,0,350,218,384,332],[681,689,320,80,0,80,320,400,640,588]],rY := [[0,544,578,605,637,637,605,578,551,0],[795,828,801,416,0,742,496,801,835,808],[362,395,208,336,0,0,341,248,401,375],[440,473,233,80,0,80,160,240,480,453]],pX := [[0],[0,559,603,605,637,637,605,603,544,0],[808,1367,1411,1455,1457,1489,1489,1457,1455,1404,1413,1415,1447,1447,1415,1413,1354,1295,751],[1233,1792,1836,1880,1888,1914,1922,1922,1890,1888,1838,1846,1872,1880,1880,1848,1846,1788,1797,1799,1831,1831,1799,1797,1745,1686,1627,1083],[1914,2473,2517,2561,2569,2595,2603,2611,2611,2579,2577,2527,2553,2561,2569,2569,2537,2535,2478,2486,2512,2520,2520,2488,2486,2434,2437,2439,2471,2471,2439,2437,2385,2333,2274,2215,1671]],pY := [[0],[0,544,578,605,637,637,605,578,551,0],[795,1339,1373,1406,1433,1465,1465,1438,1406,1379,1413,1440,1472,1472,1445,1413,1386,1359,808],[1157,1701,1735,1768,1801,1828,1860,1860,1833,1801,1775,1808,1835,1867,1867,1840,1813,1781,1814,1841,1873,1873,1847,1820,1788,1761,1734,1183],[1597,2141,2175,2208,2241,2274,2301,2333,2333,2306,2274,2248,2281,2308,2340,2340,2313,2286,2255,2288,2315,2347,2347,2320,2293,2266,2294,2321,2353,2353,2327,2300,2273,2241,2214,2187,1636]],mX := 2478,mY := 2255 },{ d := 26,rate := 12,bX := (-27),bY := (-27),free := [25,51,77],frozen := [],rX := [[16,16,0,0,0,0,0,0,16,16],[16,0,0,0,0,0,0,0,4,16],[192,189,192,96,0,0,96,192,192,192]],rY := [[48,64,48,48,48,0,48,48,64,48],[16,0,16,0,0,0,0,16,16,16],[192,192,192,96,0,0,96,192,192,192]],pX := [[0],[16,16,0,0,0,0,0,0,16,16],[32,32,16,16,16,16,16,16,32,32,32,16,16,16,16,16,20,32,32],[224,224,224,224,208,208,208,224,224,224,224,224,224,208,208,224,224,224,224,224,224,208,208,212,224,224,224,224]],pY := [[0],[48,64,48,48,48,0,48,48,64,48],[64,80,64,80,64,64,64,64,80,80,80,64,64,64,64,80,80,80,64],[256,272,272,272,272,272,256,256,272,272,272,272,272,256,256,272,272,272,272,272,256,256,272,272,272,272,272,256]],mX := 196,mY := 244 },{ d := 27,rate := 18,bX := (-27),bY := (-27),free := [26,53,80],frozen := [],rX := [[256,256,193,1,121,131,0,192,258,254],[77,77,77,4,0,0,0,76,127,137],[255,265,193,0,130,130,0,191,267,253]],rY := [[254,254,189,0,113,113,1,207,282,248],[141,141,109,33,0,0,0,93,169,169],[246,264,188,0,123,123,1,199,266,248]],pX := [[0],[256,256,193,1,121,131,0,192,258,254],[333,333,333,333,270,256,256,332,383,393,393,331,258,258,268,334,385,395,391],[588,598,598,598,598,535,521,587,638,648,658,658,596,524,523,599,650,660,660,656,584,525,535,601,652,662,658,644]],pY := [[0],[254,254,189,0,113,113,1,207,282,248],[395,395,395,363,298,254,254,348,423,423,423,358,282,282,300,376,451,451,417],[641,659,659,659,627,562,518,594,669,687,687,687,622,546,547,622,697,715,715,681,606,574,575,650,717,717,699,665]],mX := 506,mY := 529 },{ d := 28,rate := 12,bX := (-27),bY := (-27),free := [27,55,83],frozen := [],rX := [[672,451,259,96,0,0,96,263,455,672],[672,509,288,96,0,0,96,288,505,672],[672,450,258,96,0,0,96,262,454,672]],rY := [[672,384,192,96,0,0,96,192,384,672],[672,576,288,96,0,0,96,288,576,672],[672,384,192,96,0,0,96,192,384,672]],pX := [[0],[672,451,259,96,0,0,96,263,455,672],[1344,1181,960,768,672,672,768,960,1177,1344,1181,960,768,672,672,768,960,1177,1344],[2016,1853,1632,1440,1344,1344,1440,1632,1849,2016,1853,1632,1440,1344,1344,1440,1632,1849,2016,1853,1632,1440,1344,1344,1440,1632,1849,2016]],pY := [[0],[672,384,192,96,0,0,96,192,384,672],[1344,1248,960,768,672,672,768,960,1248,1344,1248,960,768,672,672,768,960,1248,1344],[2016,1920,1632,1440,1344,1344,1440,1632,1920,2016,1920,1632,1440,1344,1344,1440,1632,1920,2016,1920,1632,1440,1344,1344,1440,1632,1920,2016]],mX := 1332,mY := 1332 },{ d := 29,rate := 28,bX := (-27),bY := (-27),free := [28,57,86],frozen := [],rX := [[0,2976,3904,3904,3904,3904,3904,3904,2976,0],[0,1376,1376,1376,1376,1376,1376,1376,1376,0],[0,864,864,752,864,864,864,864,864,0]],rY := [[0,2976,3904,3872,3904,3904,3872,3904,2976,0],[0,1376,1376,1376,1376,1376,1376,1376,1376,0],[0,864,864,752,864,864,864,864,864,0]],pX := [[0],[0,2976,3904,3904,3904,3904,3904,3904,2976,0],[0,2976,4352,5280,5280,5280,5280,5280,5280,5280,5280,5280,5280,5280,5280,5280,4352,2976,0],[0,2976,4352,5280,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,5280,4352,2976,0]],pY := [[0],[0,2976,3904,3872,3904,3904,3872,3904,2976,0],[0,2976,4352,5280,5280,5280,5280,5280,5280,5280,5280,5280,5280,5280,5280,5280,4352,2976,0],[0,2976,4352,5280,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,6144,5280,4352,2976,0]],mX := 6116,mY := 6116 },{ d := 30,rate := 8,bX := (-27),bY := (-27),free := [29,59,89],frozen := [],rX := [[640,384,192,64,0,0,45,192,339,487],[640,384,192,64,0,0,45,192,340,487],[2880,2304,1792,1344,960,640,384,192,64,0]],rY := [[448,256,128,64,0,121,256,391,526,462],[512,320,192,128,64,0,122,256,391,526],[1280,2432,1984,1600,1280,896,576,320,128,0]],pX := [[0],[640,384,192,64,0,0,45,192,339,487],[1280,1024,832,704,640,640,685,832,980,1127,871,679,551,487,487,532,679,827,974],[4160,3904,3712,3584,3520,3520,3565,3712,3860,4007,3751,3559,3431,3367,3367,3412,3559,3707,3854,3278,2766,2318,1934,1614,1358,1166,1038,974]],pY := [[0],[448,256,128,64,0,121,256,391,526,462],[960,768,640,576,512,633,768,903,1038,974,782,654,590,526,648,782,917,1052,988],[2240,3392,3200,3072,3008,2944,3065,3200,3335,3470,3406,3214,3086,3022,2958,3080,3214,3349,3484,3420,2972,2588,2268,1884,1564,1308,1116,988]],mX := 3359,mY := 3014 },{ d := 31,rate := 30,bX := (-27),bY := (-27),free := [30,61,92],frozen := [],rX := [[0,2784,3568,3488,3568,3568,3488,3568,2784,0],[0,1184,1184,1088,1184,1184,1088,1184,1184,0],[0,672,672,672,672,672,608,672,672,0]],rY := [[0,2784,3568,3568,3568,3568,3568,3568,2784,0],[0,1184,1184,1088,1184,1184,1088,1184,1184,0],[0,672,672,672,672,672,672,672,672,0]],pX := [[0],[0,2784,3568,3488,3568,3568,3488,3568,2784,0],[0,2784,3968,4752,4752,4752,4752,4752,4752,4752,4752,4752,4752,4752,4752,4752,3968,2784,0],[0,2784,3968,4752,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,4752,3968,2784,0]],pY := [[0],[0,2784,3568,3568,3568,3568,3568,3568,2784,0],[0,2784,3968,4752,4752,4752,4752,4752,4752,4752,4752,4752,4752,4752,4752,4752,3968,2784,0],[0,2784,3968,4752,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,5424,4752,3968,2784,0]],mX := 5394,mY := 5394 },{ d := 32,rate := 16,bX := (-27),bY := (-27),free := [31,63,95],frozen := [],rX := [[768,514,260,128,0,0,128,256,512,768],[768,636,382,128,0,0,128,384,640,768],[768,512,256,128,0,0,128,256,512,768]],rY := [[768,512,256,128,0,0,128,256,512,768],[768,640,384,128,0,0,128,384,640,768],[768,512,256,128,0,0,128,256,512,768]],pX := [[0],[768,514,260,128,0,0,128,256,512,768],[1536,1404,1150,896,768,768,896,1152,1408,1536,1404,1150,896,768,768,896,1152,1408,1536],[2304,2172,1918,1664,1536,1536,1664,1920,2176,2304,2172,1918,1664,1536,1536,1664,1920,2176,2304,2172,1918,1664,1536,1536,1664,1920,2176,2304]],pY := [[0],[768,512,256,128,0,0,128,256,512,768],[1536,1408,1152,896,768,768,896,1152,1408,1536,1408,1152,896,768,768,896,1152,1408,1536],[2304,2176,1920,1664,1536,1536,1664,1920,2176,2304,2176,1920,1664,1536,1536,1664,1920,2176,2304,2176,1920,1664,1536,1536,1664,1920,2176,2304]],mX := 1520,mY := 1520 },{ d := 33,rate := 20,bX := (-27),bY := (-27),free := [32,65,98],frozen := [],rX := [[442,281,96,111,96,96,0,96,282,442],[442,281,265,108,94,94,0,266,282,440],[621,606,449,433,0,0,433,449,609,619]],rY := [[442,282,96,0,96,96,0,97,285,442],[442,284,268,2,96,96,0,267,284,444],[619,608,448,432,0,0,432,450,610,621]],pX := [[0],[442,281,96,111,96,96,0,96,282,442],[884,723,707,553,538,538,442,708,724,884,723,707,551,536,536,548,708,724,882],[1505,1490,1333,1317,1159,1159,1317,1333,1493,1505,1490,1333,1317,1157,1157,1317,1333,1493,1503,1488,1331,1315,1155,1157,1317,1333,1491,1501]],pY := [[0],[442,282,96,0,96,96,0,97,285,442],[884,726,710,550,538,538,442,709,727,886,726,710,444,540,540,552,709,729,886],[1503,1492,1334,1318,1158,1157,1316,1334,1494,1505,1494,1334,1318,1159,1159,1319,1337,1496,1507,1494,1334,1318,1161,1162,1319,1339,1496,1507]],mX := 1137,mY := 1139 },{ d := 34,rate := 16,bX := (-18),bY := (-18),free := [33,67],frozen := [],rX := [[0,64,128,176,192,192,195,131,64,0],[195,128,64,0,3,3,19,67,131,195]],rY := [[0,64,128,176,192,192,192,128,64,0],[192,128,64,0,0,0,16,64,128,192]],pX := [[0],[0,64,128,176,192,192,195,131,64,0],[195,259,323,371,387,387,390,326,259,195,259,323,371,387,387,390,326,259,195]],pY := [[0],[0,64,128,176,192,192,192,128,64,0],[192,256,320,368,384,384,384,320,256,192,256,320,368,384,384,384,320,256,192]],mX := 195,mY := 192 },{ d := 35,rate := 24,bX := (-18),bY := (-18),free := [34,69],frozen := [],rX := [[0,96,384,480,608,608,480,384,100,4],[604,320,224,96,0,0,96,224,320,608]],rY := [[0,96,381,480,608,608,480,384,96,0],[608,320,224,96,0,0,96,224,323,608]],pX := [[0],[0,96,384,480,608,608,480,384,100,4],[604,700,988,1084,1212,1212,1084,988,704,608,704,992,1088,1216,1216,1088,992,708,612]],pY := [[0],[0,96,381,480,608,608,480,384,96,0],[608,704,989,1088,1216,1216,1088,992,704,608,704,989,1088,1216,1216,1088,992,704,608]],mX := 608,mY := 608 },{ d := 36,rate := 12,bX := (-18),bY := (-18),free := [35,71],frozen := [],rX := [[0,48,192,144,96,144,288,382,238,190],[192,48,0,48,142,286,238,190,238,382]],rY := [[0,48,192,144,96,144,288,240,96,48],[240,96,48,0,48,192,144,96,144,288]],pX := [[0],[0,48,192,144,96,144,288,382,238,190],[192,240,384,336,288,336,480,574,430,382,430,574,668,620,572,670,764,620,572]],pY := [[0],[0,48,192,144,96,144,288,240,96,48],[240,288,432,384,336,384,528,480,336,288,336,480,432,384,432,576,528,384,336]],mX := 382,mY := 288 },{ d := 37,rate := 36,bX := (-18),bY := (-18),free := [36,73],frozen := [],rX := [[4640,4496,4640,4784,4928,4864,4784,4640,4208,0],[864,432,288,144,64,0,144,288,432,288]],rY := [[576,432,576,720,864,864,720,576,144,0],[864,432,288,144,0,0,144,288,432,288]],pX := [[0],[4640,4496,4640,4784,4928,4864,4784,4640,4208,0],[5504,5360,5504,5648,5792,5728,5648,5504,5072,4928,5072,5216,5360,5296,5216,5072,4928,4496,288]],pY := [[0],[576,432,576,720,864,864,720,576,144,0],[1440,1296,1440,1584,1728,1728,1584,1440,1008,864,1008,1152,1296,1296,1152,1008,864,432,288]],mX := 4928,mY := 864 },{ d := 38,rate := 18,bX := (-18),bY := (-18),free := [37,75],frozen := [],rX := [[0,72,144,72,56,56,72,144,72,0],[144,69,0,72,88,88,72,0,72,144]],rY := [[0,72,144,72,56,56,72,144,72,0],[144,72,0,72,88,88,72,0,72,144]],pX := [[0],[0,72,144,72,56,56,72,144,72,0],[144,216,288,216,200,216,232,288,216,144,216,288,232,216,200,216,288,216,144]],pY := [[0],[0,72,144,72,56,56,72,144,72,0],[144,216,288,216,200,216,232,288,216,144,216,288,232,216,200,216,288,216,144]],mX := 144,mY := 144 },{ d := 39,rate := 24,bX := (-18),bY := (-18),free := [38,77],frozen := [],rX := [[0,96,192,288,576,576,288,192,96,0],[576,480,384,96,0,0,96,384,480,576]],rY := [[0,96,192,288,576,576,288,192,96,0],[576,480,384,96,0,0,96,384,480,576]],pX := [[0],[0,96,192,288,576,576,288,192,96,0],[576,672,768,864,1152,1152,1056,960,672,576,672,960,1056,1152,1152,864,768,672,576]],pY := [[0],[0,96,192,288,576,576,288,192,96,0],[576,672,768,864,1152,1152,1056,960,672,576,672,960,1056,1152,1152,864,768,672,576]],mX := 576,mY := 576 },{ d := 40,rate := 16,bX := (-18),bY := (-18),free := [39,79],frozen := [],rX := [[1511,1551,1615,734,0,30,734,1585,1521,1457],[158,94,30,94,286,256,64,0,64,104]],rY := [[776,824,888,696,632,696,0,904,840,776],[128,64,0,64,208,272,80,16,80,128]],pX := [[0],[1511,1551,1615,734,0,30,734,1585,1521,1457],[1669,1709,1773,1709,1797,1837,1901,1871,1679,1615,1679,1871,1841,1777,1713,1649,1689,1625,1561]],pY := [[0],[776,824,888,696,632,696,0,904,840,776],[904,952,1016,952,984,1048,1096,1160,968,904,968,1112,1176,1112,1048,984,1032,968,904]],mX := 1615,mY := 904 },{ d := 41,rate := 40,bX := (-18),bY := (-18),free := [40,81],frozen := [],rX := [[640,480,640,800,960,960,800,640,160,0],[960,480,320,160,0,0,160,320,480,320]],rY := [[640,480,640,800,960,960,800,640,160,0],[960,480,320,160,0,0,160,320,480,320]],pX := [[0],[640,480,640,800,960,960,800,640,160,0],[1600,1440,1600,1760,1920,1920,1760,1600,1120,960,1120,1280,1440,1440,1280,1120,960,480,320]],pY := [[0],[640,480,640,800,960,960,800,640,160,0],[1600,1440,1600,1760,1920,1920,1760,1600,1120,960,1120,1280,1440,1440,1280,1120,960,480,320]],mX := 960,mY := 960 },{ d := 42,rate := 12,bX := (-18),bY := (-18),free := [41,83],frozen := [],rX := [[0,48,192,240,192,240,288,194,50,2],[286,142,48,0,48,96,48,96,144,288]],rY := [[1,49,193,241,289,433,385,192,48,0],[433,240,96,48,0,48,192,240,288,432]],pX := [[0],[0,48,192,240,192,240,288,194,50,2],[286,334,478,526,478,526,574,480,336,288,336,480,528,480,528,576,482,338,290]],pY := [[0],[1,49,193,241,289,433,385,192,48,0],[434,482,626,674,722,866,818,625,481,433,481,625,673,721,865,817,624,480,432]],mX := 288,mY := 433 },{ d := 43,rate := 42,bX := (-18),bY := (-18),free := [42,85],frozen := [],rX := [[336,168,336,504,672,632,504,336,168,0],[672,504,336,168,40,0,168,336,504,336]],rY := [[336,168,336,504,632,632,504,336,168,0],[632,464,296,128,0,0,128,296,464,296]],pX := [[0],[336,168,336,504,672,632,504,336,168,0],[1008,840,1008,1176,1344,1304,1176,1008,840,672,840,1008,1176,1136,1008,840,672,504,336]],pY := [[0],[336,168,336,504,632,632,504,336,168,0],[968,800,968,1136,1264,1264,1136,968,800,632,800,968,1096,1096,968,800,632,464,296]],mX := 672,mY := 632 },{ d := 44,rate := 20,bX := (-18),bY := (-18),free := [43,87],frozen := [],rX := [[3,77,10,90,170,250,92,12,80,0],[250,170,238,80,0,80,160,240,173,247]],rY := [[0,80,11,91,171,251,89,9,76,1],[250,175,242,80,0,80,160,240,171,251]],pX := [[0],[3,77,10,90,170,250,92,12,80,0],[253,327,260,340,420,500,420,488,330,250,330,410,490,423,497,339,259,327,247]],pY := [[0],[0,80,11,91,171,251,89,9,76,1],[250,330,261,341,421,501,426,493,331,251,331,411,491,422,502,340,260,327,252]],mX := 250,mY := 251 },{ d := 45,rate := 24,bX := (-18),bY := (-18),free := [44,89],frozen := [],rX := [[7584,6144,4704,3456,2400,1536,864,384,96,0],[7584,6144,4704,3456,2400,1536,864,384,96,0]],rY := [[4800,3744,2880,2208,1536,864,384,96,0,96],[2400,4800,4128,3456,2400,1536,864,384,96,0]],pX := [[0],[7584,6144,4704,3456,2400,1536,864,384,96,0],[15168,13728,12288,11040,9984,9120,8448,7968,7680,7584,6144,4704,3456,2400,1536,864,384,96,0]],pY := [[0],[4800,3744,2880,2208,1536,864,384,96,0,96],[7200,9600,8928,8256,7200,6336,5664,5184,4896,4800,4896,4224,3552,2496,1632,960,480,192,96]],mX := 7584,mY := 4800 },{ d := 46,rate := 22,bX := (-18),bY := (-18),free := [45,91],frozen := [],rX := [[0,88,139,51,115,115,51,139,88,0],[139,47,0,88,24,24,88,0,51,139]],rY := [[0,88,139,51,115,115,54,142,88,0],[142,54,0,88,27,27,91,3,54,142]],pX := [[0],[0,88,139,51,115,115,51,139,88,0],[139,227,278,190,254,254,190,278,227,139,227,278,190,254,254,190,278,227,139]],pY := [[0],[0,88,139,51,115,115,54,142,88,0],[142,230,281,193,257,257,196,284,230,142,230,281,193,257,257,196,284,230,142]],mX := 139,mY := 142 },{ d := 47,rate := 46,bX := (-18),bY := (-18),free := [46,93],frozen := [],rX := [[368,184,368,552,608,608,552,368,184,0],[608,424,240,56,0,0,56,240,424,240]],rY := [[736,552,736,920,976,976,920,736,184,0],[976,424,240,56,0,0,56,240,424,240]],pX := [[0],[368,184,368,552,608,608,552,368,184,0],[976,792,976,1160,1216,1216,1160,976,792,608,792,976,1032,1032,976,792,608,424,240]],pY := [[0],[736,552,736,920,976,976,920,736,184,0],[1712,1528,1712,1896,1952,1952,1896,1712,1160,976,1160,1344,1400,1400,1344,1160,976,424,240]],mX := 608,mY := 976 },{ d := 48,rate := 16,bX := (-18),bY := (-18),free := [47,95],frozen := [],rX := [[0,64,256,192,256,448,384,192,66,2],[446,320,128,64,0,64,256,192,256,448]],rY := [[0,64,256,192,128,192,384,192,64,0],[384,256,64,0,64,256,192,128,192,384]],pX := [[0],[0,64,256,192,256,448,384,192,66,2],[446,510,702,638,702,894,830,704,512,448,512,704,640,704,896,832,640,514,450]],pY := [[0],[0,64,256,192,128,192,384,192,64,0],[384,448,640,576,512,576,768,640,448,384,448,640,576,512,576,768,576,448,384]],mX := 448,mY := 384 },{ d := 49,rate := 42,bX := (-18),bY := (-18),free := [48,97],frozen := [],rX := [[0,168,336,423,391,391,423,340,168,0],[423,251,83,0,32,32,0,87,255,423]],rY := [[0,168,336,423,391,391,423,336,168,0],[423,255,87,0,32,32,0,87,255,423]],pX := [[0],[0,168,336,423,391,391,423,340,168,0],[423,591,759,846,814,814,846,763,591,423,591,759,846,814,814,846,763,591,423]],pY := [[0],[0,168,336,423,391,391,423,336,168,0],[423,591,759,846,814,814,846,759,591,423,591,759,846,814,814,846,759,591,423]],mX := 423,mY := 423 },{ d := 50,rate := 20,bX := (-18),bY := (-18),free := [49,99],frozen := [],rX := [[447,527,607,847,767,0,893,653,573,493],[400,320,80,0,80,126,46,126,366,446]],rY := [[425,503,583,823,743,0,743,572,492,412],[411,331,160,80,160,80,0,80,320,398]],pX := [[0],[447,527,607,847,767,0,893,653,573,493],[847,927,1007,1247,1167,1087,1293,1213,973,893,973,1213,1293,1213,1259,1339,1099,1019,939]],pY := [[0],[425,503,583,823,743,0,743,572,492,412],[836,914,994,1234,1154,1074,1154,1074,903,823,903,1143,1221,1141,1063,1141,970,890,810]],mX := 893,mY := 823 }
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c0_ok_check : checkS1Any c0_n shared_phiL shared_wL c0_pins c0_sc c0_rows c0_cols c0_forbMs c0_bands c0_menus = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c0_ok_cap : decide (totalCap c0_n c0_sc shared_phiL c0_rows c0_cols c0_bands < c0_sc * (4 * ((c0_target : Int) + 1))) = true := by rfl

private def c1_n : Nat := 10
private def c1_target : Nat := 593378
private def c1_sc : Int := 1
private def c1_pins : List (Nat × Nat) := [(89,0)]
set_option maxRecDepth 200000 in
private def c1_rows : List Int := [0,500,788,1560,1040,3416,1136,3416,2648,4591,1292,8925,(-6614),4641,6010,5939,(-7166),9795,(-5786),11122,6151,5001,(-6062),14481,2966,4036,5285,11025,(-6613),15869,(-5785),9113,7366,3090,7347,16070,(-8630),4755,5986,14545,(-4403),16199,(-3363),11777,4328,5095,368,17287,3776,12626,1376,8073,0,13759,4591,14369,2516,6,0,17826,0,690,11715,8857,3455,15726,0,7329,2287,16186,0,17229,0,(-1122),12378,8485,4823,14731,0,17079,5242,2100,0,23013,2992,2308,1830,14881,0,94608,3941,9025,2514,2692,4185,17415,0,10845,12697,17040]
set_option maxRecDepth 200000 in
private def c1_cols : List Int := [0,36840,26451,20451,17827,17827,20451,26451,36840,52499,36840,23331,15453,11069,8984,8984,11069,15453,23331,36840,26451,15453,8984,5240,3648,3648,5240,8984,15453,26451,20451,11069,5240,2200,1000,1000,2200,5240,11069,20451,17827,8984,3648,1000,200,200,1000,3648,8984,17827,17827,8984,3648,1000,200,200,1000,3648,8984,17827,20451,11069,5240,2200,1000,1000,2200,5240,11069,20451,26451,15453,8984,5240,3648,3648,5240,8984,15453,26451,36840,23331,15453,11069,8984,8984,11069,15453,23336,36840,52499,36840,26451,20451,17827,17827,20451,26451,36840,52493]
set_option maxRecDepth 200000 in
private def c1_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,955071949234490496713849571074,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 200000 in
private def c1_menus : List (List (Nat × Nat)) := [
  [],[],[],[],[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(8,0)],[(9,0)],[(10,0)],[(11,0)],[(0,1),(12,0)],[(13,0)],[(1,1),(14,0)],[(15,0)],[(2,1),(16,0)],[(17,0)],[(3,1),(18,0)],[(19,0)],[(4,1),(20,0)],[(21,0)],[(5,1),(22,0)],[(23,0)],[(0,2),(6,1),(24,0)],[(25,0)],[(7,1),(26,0)],[(1,2),(27,0)],[(8,1),(28,0)],[(29,0)],[(2,2),(9,1),(30,0)],[(31,0)],[(10,1),(32,0)],[(3,2),(33,0)],[(11,1),(34,0)],[(35,0)],[(0,3),(4,2),(12,1),(36,0)],[(37,0)],[(13,1),(38,0)],[(5,2)],[(1,3),(14,1)],[],[(6,2),(15,1)],[],[(2,3),(16,1)],[(7,2)],[(17,1)],[],[(0,4),(3,3),(8,2),(18,1)],[],[(19,1)],[(9,2)],[(4,3),(20,1)],[(1,4)],[(10,2),(21,1)],[],[(5,3),(22,1)],[(11,2)],[(2,4),(23,1)],[],[(0,5),(6,3),(12,2),(24,1)],[],[(25,1)],[(3,4),(13,2)],[(7,3),(26,1)],[],[(1,5),(14,2),(27,1)],[],[(4,4),(8,3),(28,1)],[(15,2)],[(29,1)],[],[(0,6),(2,5),(9,3),(16,2),(30,1)],[(5,4)],[(31,1)],[(17,2)],[(10,3),(32,1)],[],[],[(1,6)],[(11,3),(34,1)],[(19,2)],[(35,1)],[(7,4)],[(0,7),(4,5),(12,3),(20,2),(36,1)],[],[(2,6),(37,1)],[(21,2)],[(8,4),(13,3),(38,1)]
]
set_option maxRecDepth 200000 in
private def c1_bands : List Band1 := [
  { d := 12,rate := 4,bX := (-72),bY := (-72),free := [11,23,35,47,59,71,83,95],frozen := [],rX := [[123,43,0,123,107,107,123,0,43,123],[1088,1008,1088,661,96,0,624,1088,1003,1083],[2395,2395,1984,928,96,0,784,1904,2395,2395],[4597,4597,3168,1296,32,0,1200,3136,4597,4597],[9040,7184,4554,1669,80,0,1552,4445,7189,9040],[7339,6422,4315,1851,139,0,1707,4219,6374,7339],[4624,3344,4624,1888,96,0,1792,4624,3344,4624],[6928,6043,4160,1808,160,0,1584,4064,6075,6928]],rY := [[202,42,0,202,186,186,202,0,42,202],[789,773,789,784,32,0,325,789,784,784],[2395,2395,2048,928,48,0,784,2144,2395,2395],[4219,4219,2688,1216,0,43,1056,2758,4219,4219],[9024,7115,4464,1579,0,27,1557,4472,7117,9024],[7253,6256,4149,1888,176,0,1621,4133,6288,7253],[4624,4608,4624,1888,96,0,1792,4624,4624,4624],[6768,5883,4000,1680,128,0,1552,3968,5915,6768]],pX := [[0],[123,43,0,123,107,107,123,0,43,123],[1211,1131,1211,1211,1195,1211,1211,1211,1211,1211,1211,1211,1206,1211,1190,1206,1211,1126,1206],[3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3606,3601,3606,3606,3601,3601],[8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8203,8198,8198],[17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17243,17238,17238],[24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24582,24577,24577],[29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29206,29201,29201],[36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36134,36129,36129]],pY := [[0],[202,42,0,202,186,186,202,0,42,202],[991,975,991,991,975,991,991,991,991,991,991,991,986,991,986,986,991,986,986],[3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3386,3381,3386,3386,3381,3381],[7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7605,7600,7600],[16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16629,16624,16624],[23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23882,23877,23877],[28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28506,28501,28501],[35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35274,35269,35269]],mX := 36134,mY := 35274 },{ d := 13,rate := 12,bX := (-63),bY := (-63),free := [12,25,38,51,64,77,90],frozen := [],rX := [[0,2955,3875,3875,3875,3875,3875,3875,2955,0],[0,229,229,229,229,229,229,229,229,0],[48,277,277,48,0,0,48,277,277,48],[229,45,0,165,229,229,165,0,45,229],[0,394,394,394,368,368,394,394,394,0],[784,784,784,512,0,0,512,784,784,784],[0,267,208,267,208,208,267,208,267,0]],rY := [[0,2955,3875,3851,3875,3875,3851,3875,2955,0],[0,275,251,275,275,275,275,251,275,0],[48,48,48,48,0,0,48,48,48,48],[64,64,64,0,64,64,0,64,64,64],[0,394,368,394,368,368,394,368,394,0],[784,579,784,512,0,0,512,784,579,784],[0,267,267,267,208,208,267,267,267,0]],pX := [[0],[0,2955,3875,3875,3875,3875,3875,3875,2955,0],[0,2955,3875,4104,4104,4104,4104,4104,4104,4104,4104,4104,4104,4104,4104,4104,3875,2955,0],[48,3003,3923,4152,4381,4381,4381,4381,4381,4381,4381,4381,4381,4381,4381,4381,4381,4381,4381,4381,4381,4381,4381,4381,4152,3923,3003,48],[277,3232,4152,4381,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4610,4381,4152,3232,277],[277,3232,4152,4546,4775,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,5004,4775,4546,4152,3232,277],[1061,4016,4936,5330,5559,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5559,5330,4936,4016,1061],[1061,4016,4936,5330,5597,5826,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,6055,5826,5597,5330,4936,4016,1061]],pY := [[0],[0,2955,3875,3851,3875,3875,3851,3875,2955,0],[0,2955,3875,4150,4126,4150,4150,4150,4150,4150,4150,4150,4150,4150,4126,4150,3875,2955,0],[48,3003,3923,4198,4198,4198,4198,4198,4198,4198,4198,4198,4198,4198,4198,4198,4198,4198,4198,4198,4198,4198,4198,4198,4198,3923,3003,48],[112,3067,3987,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,4262,3987,3067,112],[112,3067,3987,4381,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4656,4381,3987,3067,112],[896,3851,4771,5165,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5440,5165,4771,3851,896],[896,3851,4771,5165,5440,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5707,5440,5165,4771,3851,896]],mX := 6043,mY := 5695 },{ d := 14,rate := 6,bX := (-63),bY := (-63),free := [13,27,41,55,69,83,97],frozen := [],rX := [[0,165,165,133,165,165,133,165,165,0],[304,272,0,304,128,128,304,0,272,304],[2292,2292,2025,944,48,0,848,2025,2292,2292],[1024,1024,1024,560,0,0,560,1024,1024,1024],[1984,1984,1813,832,0,0,832,1813,1984,1984],[0,0,0,0,0,0,0,0,0,0],[336,336,0,336,21,21,336,0,336,336]],rY := [[0,165,165,133,165,165,133,165,165,0],[304,272,16,304,144,128,304,0,272,304],[2281,2281,2025,944,48,0,848,2025,2281,2281],[1024,880,1024,560,16,0,560,1024,864,1024],[1984,1984,1813,832,0,0,832,1813,1984,1984],[16,16,16,16,16,16,16,16,0,16],[336,240,0,336,21,21,336,0,240,336]],pX := [[0],[0,165,165,133,165,165,133,165,165,0],[304,469,469,437,469,469,437,469,469,437,469,469,437,469,469,437,469,469,304],[2596,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2761,2596],[3620,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3785,3620],[5604,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5604],[5604,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5769,5604],[5940,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,6105,5940]],pY := [[0],[0,165,165,133,165,165,133,165,165,0],[304,469,469,437,469,469,437,469,469,437,469,469,437,469,469,437,469,469,304],[2585,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2750,2585],[3609,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3774,3609],[5593,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5758,5593],[5609,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5774,5609],[5945,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,6110,5945]],mX := 6099,mY := 6104 },{ d := 15,rate := 8,bX := (-54),bY := (-54),free := [14,29,44,59,74],frozen := [89],rX := [[272,293,272,272,272,272,0,272,293,272],[1744,1723,1744,832,0,0,832,1744,1723,1744],[0,21,1722,2442,2858,3722,5034,6042,6064,6042],[149,128,21,0,32,117,117,128,117,149],[21,42,21,0,10,10,32,10,42,21]],rY := [[0,21,0,21,0,0,0,0,21,0],[1744,1723,1744,832,0,0,832,1744,1723,1744],[0,22,1723,2443,2859,3723,5035,6043,6064,6043],[85,53,32,10,32,0,32,21,53,85],[96,117,85,32,0,32,96,85,117,85]],pX := [[0],[272,293,272,272,272,272,0,272,293,272],[2016,2037,2016,2037,2016,2016,2016,2016,2037,2016,2037,2016,2016,2016,2016,2037,2016,2037,2016],[2016,2037,3738,4458,4874,5738,7050,8058,8080,8101,8080,8101,8080,8080,8080,8080,8101,8080,8101,8080,8080,8080,8080,8101,8080,8101,8080,8058],[2165,2186,3887,4607,5023,5887,7199,8207,8229,8250,8229,8250,8229,8229,8229,8229,8250,8229,8250,8229,8250,8229,8229,8250,8229,8250,8229,8250,8229,8229,8229,8229,8250,8229,8250,8229,8207],[2186,2207,3908,4628,5044,5908,7220,8228,8250,8271,8292,8271,8292,8271,8271,8282,8271,8292,8271,8292,8271,8292,8282,8271,8292,8271,8292,8271,8292,8282,8271,8292,8271,8292,8271,8292,8271,8271,8282,8271,8292,8271,8292,8271,8250,8228]],pY := [[0],[0,21,0,21,0,0,0,0,21,0],[1744,1765,1744,1765,1744,1765,1744,1744,1765,1744,1765,1744,1765,1744,1744,1765,1744,1765,1744],[1744,1766,3467,4187,4603,5467,6779,7787,7808,7829,7808,7829,7808,7829,7808,7808,7829,7808,7829,7808,7829,7808,7808,7829,7808,7829,7808,7787],[1829,1851,3552,4272,4688,5552,6864,7872,7893,7914,7893,7914,7893,7914,7893,7893,7914,7893,7914,7893,7914,7893,7914,7914,7893,7914,7893,7914,7893,7914,7893,7893,7914,7893,7914,7893,7872],[1925,1947,3648,4368,4784,5648,6960,7968,7989,8010,8031,8010,8031,8010,8031,8010,8010,8031,8010,8031,8010,8031,8010,8031,8031,8010,8031,8010,8031,8010,8031,8031,8010,8031,8010,8031,8010,8031,8010,8010,8031,8010,8031,8010,7989,7957]],mX := 8271,mY := 8010 },{ d := 16,rate := 8,bX := (-54),bY := (-54),free := [15,31,47,63,79,95],frozen := [],rX := [[251,256,256,0,256,256,0,256,256,251],[374,123,0,374,374,374,374,0,123,374],[5,5,5,5,5,5,0,0,5,0],[634,122,0,634,634,634,634,0,122,634],[4344,4344,3213,1405,64,0,1408,3211,4344,4344],[288,128,32,0,0,0,0,32,128,288]],rY := [[250,256,256,0,256,256,0,256,256,250],[128,122,0,128,128,128,128,0,122,128],[6,6,6,6,6,6,0,0,6,0],[123,123,0,123,123,123,123,0,123,123],[4344,4344,3213,1408,0,3,1411,3213,4344,4344],[448,288,192,128,32,0,32,128,288,448]],pX := [[0],[251,256,256,0,256,256,0,256,256,251],[625,630,630,625,630,630,630,630,630,630,630,630,630,630,630,625,630,630,625],[630,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,630,635,635,630,625],[1264,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1269,1264,1269,1269,1264,1259],[5608,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5608,5603],[5896,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5901,5896,5891]],pY := [[0],[250,256,256,0,256,256,0,256,256,250],[378,384,384,378,384,384,384,384,384,384,384,384,384,384,384,378,384,384,378],[384,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,384,390,390,384,378],[507,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,507,501],[4851,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4857,4851,4845],[5299,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5305,5299,5293]],mX := 5901,mY := 5305 },{ d := 17,rate := 16,bX := (-45),bY := (-45),free := [16,33,50,67,84],frozen := [],rX := [[0,3083,4099,4107,4099,4099,4107,4099,3083,0],[0,395,387,387,395,395,387,387,395,0],[0,970,970,853,970,970,853,970,970,0],[109,109,5,0,109,109,0,5,109,109],[0,512,512,507,512,512,507,512,512,0]],rY := [[0,3083,4099,4099,4099,4099,4099,4099,3083,0],[0,394,384,394,394,394,394,384,394,0],[0,971,971,853,971,971,853,971,971,0],[109,109,5,0,109,109,0,5,109,109],[0,512,512,512,512,512,512,512,512,0]],pX := [[0],[0,3083,4099,4107,4099,4099,4107,4099,3083,0],[0,3083,4099,4494,4502,4494,4494,4502,4502,4494,4502,4502,4494,4494,4502,4494,4099,3083,0],[0,3083,4099,5069,5464,5472,5472,5464,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5464,5472,5472,5464,5069,4099,3083,0],[109,3192,4208,5178,5573,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5581,5573,5178,4208,3192,109],[109,3192,4208,5178,5690,6085,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6093,6085,5690,5178,4208,3192,109]],pY := [[0],[0,3083,4099,4099,4099,4099,4099,4099,3083,0],[0,3083,4099,4493,4493,4493,4493,4493,4493,4493,4493,4493,4493,4493,4493,4493,4099,3083,0],[0,3083,4099,5070,5464,5464,5464,5464,5464,5464,5464,5464,5464,5464,5464,5464,5464,5464,5464,5464,5464,5464,5464,5464,5070,4099,3083,0],[109,3192,4208,5179,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5573,5179,4208,3192,109],[109,3192,4208,5179,5691,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,6085,5691,5179,4208,3192,109]],mX := 6077,mY := 6069 },{ d := 18,rate := 6,bX := (-45),bY := (-45),free := [17,35,53,71],frozen := [89],rX := [[256,208,160,128,32,0,128,80,208,256],[384,336,192,96,0,48,96,128,176,224],[965,917,842,560,0,0,560,842,874,922],[448,288,144,48,0,0,48,96,192,288]],rY := [[587,379,0,459,331,331,459,331,379,587],[416,368,160,128,80,80,128,0,208,256],[923,848,800,517,0,0,517,800,784,880],[448,288,144,48,0,0,48,96,192,288]],pX := [[0],[256,208,160,128,32,0,128,80,208,256],[640,592,544,512,464,384,512,464,592,640,592,448,352,256,304,352,384,432,480],[1605,1557,1509,1477,1429,1381,1477,1482,1557,1605,1557,1509,1434,1386,1386,1434,1482,1514,1562,1514,1370,1274,1194,1226,1274,1322,1354,1402],[2053,2005,1957,1925,1877,1829,1925,1930,2005,2053,2005,1957,1882,1834,1834,1882,1930,1962,2010,1962,1818,1722,1674,1674,1722,1770,1802,1850,1802,1658,1562,1482,1514,1562,1610,1642,1690]],pY := [[0],[587,379,0,459,331,331,459,331,379,587],[1003,955,747,875,827,747,875,827,795,1003,955,747,715,667,667,715,587,795,843],[1926,1878,1803,1798,1750,1675,1798,1803,1787,1926,1878,1803,1755,1707,1659,1755,1803,1787,1883,1835,1643,1595,1547,1547,1595,1643,1675,1723],[2374,2326,2251,2246,2198,2123,2246,2251,2235,2374,2326,2251,2203,2155,2107,2203,2251,2235,2331,2283,2123,2043,1995,1995,2043,2091,2123,2171,2123,1931,1883,1835,1835,1883,1931,1963,2011]],mX := 1668,mY := 1989 },{ d := 19,rate := 18,bX := (-45),bY := (-45),free := [18,37,56,75,94],frozen := [],rX := [[0,2763,3539,3467,3539,3539,3467,3539,2763,0],[0,0,0,0,0,0,0,0,0,0],[0,651,651,613,651,651,613,651,651,0],[115,115,0,115,70,70,115,0,115,115],[0,203,192,203,128,128,203,203,203,0]],rY := [[0,2763,3539,3539,3539,3539,3539,3539,2763,0],[0,0,0,0,0,0,0,0,0,0],[0,650,650,613,650,650,613,650,650,0],[114,114,0,114,69,69,114,0,114,114],[0,203,139,203,128,128,203,139,203,0]],pX := [[0],[0,2763,3539,3467,3539,3539,3467,3539,2763,0],[0,2763,3539,3539,3539,3539,3539,3539,3539,3539,3539,3539,3539,3539,3539,3539,3539,2763,0],[0,2763,3539,4190,4190,4190,4190,4190,4190,4190,4190,4190,4190,4190,4190,4190,4190,4190,4190,4190,4190,4190,4190,4190,4190,3539,2763,0],[115,2878,3654,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,4305,3654,2878,115],[115,2878,3654,4305,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4305,3654,2878,115]],pY := [[0],[0,2763,3539,3539,3539,3539,3539,3539,2763,0],[0,2763,3539,3539,3539,3539,3539,3539,3539,3539,3539,3539,3539,3539,3539,3539,3539,2763,0],[0,2763,3539,4189,4189,4189,4189,4189,4189,4189,4189,4189,4189,4189,4189,4189,4189,4189,4189,4189,4189,4189,4189,4189,4189,3539,2763,0],[114,2877,3653,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,4303,3653,2877,114],[114,2877,3653,4303,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4303,3653,2877,114]],mX := 4490,mY := 4488 },{ d := 20,rate := 8,bX := (-45),bY := (-45),free := [19,39,59,79,99],frozen := [],rX := [[571,384,16,256,0,0,256,16,384,571],[2102,1979,1744,1787,1536,0,1787,1747,1982,2107],[571,384,214,256,6,0,256,216,390,576],[379,256,128,64,0,0,64,133,259,384],[3451,3387,2736,1296,80,0,1216,2736,3387,3456]],rY := [[571,443,16,256,0,11,256,16,445,571],[565,442,208,250,0,5,250,210,445,570],[566,443,208,251,0,6,251,211,440,571],[381,258,130,64,0,0,64,133,261,386],[3451,3387,2736,1296,80,0,1216,2736,3387,3456]],pX := [[0],[571,384,16,256,0,0,256,16,384,571],[2673,2550,2363,2358,2235,2102,2358,2318,2553,2678,2550,2315,2363,2107,2238,2363,2366,2553,2678],[3244,3121,2934,2929,2806,2673,2929,2889,3124,3249,3126,2939,2934,2811,2809,2934,2943,3129,3254,3126,2892,2939,2684,2814,2939,2943,3129,3254],[3623,3500,3377,3308,3244,3244,3308,3377,3503,3628,3505,3382,3313,3249,3249,3313,3383,3508,3633,3510,3382,3318,3254,3254,3318,3388,3513,3638,3510,3382,3323,3254,3254,3323,3388,3513,3638],[7074,7010,6887,6764,6695,6695,6759,6828,7010,7079,7015,6892,6769,6700,6700,6764,6890,7015,7084,7020,6897,6769,6705,6705,6770,6895,7020,7089,7025,6897,6774,6710,6710,6775,6900,7025,7094,7025,6838,6779,6710,6710,6779,6900,7025,7094]],pY := [[0],[571,443,16,256,0,11,256,16,445,571],[1136,1013,885,821,698,576,821,781,1016,1141,1013,779,826,571,701,826,890,1016,1141],[1702,1579,1456,1387,1264,1142,1387,1347,1582,1707,1584,1456,1392,1269,1267,1392,1456,1587,1712,1584,1350,1397,1142,1272,1397,1461,1587,1712],[2083,1960,1837,1768,1702,1702,1768,1835,1963,2088,1965,1842,1773,1707,1707,1773,1843,1968,2093,1970,1842,1778,1712,1712,1778,1848,1973,2098,1970,1842,1783,1712,1712,1783,1848,1973,2098],[5534,5470,5347,5224,5155,5153,5219,5286,5470,5539,5475,5352,5229,5160,5158,5224,5350,5475,5544,5480,5357,5229,5165,5163,5230,5355,5480,5549,5485,5357,5234,5170,5168,5235,5360,5485,5554,5485,5298,5239,5168,5170,5239,5360,5485,5554]],mX := 6698,mY := 5158 },{ d := 21,rate := 12,bX := (-36),bY := (-36),free := [20,41,62,83],frozen := [],rX := [[219,226,233,0,240,240,0,233,226,219],[15,7,7,0,0,0,0,7,7,15],[306,313,112,288,0,0,288,112,313,306],[192,144,192,48,0,0,48,192,144,192]],rY := [[219,215,222,0,240,240,0,222,215,222],[25,18,7,0,0,0,0,7,18,25],[306,313,112,288,0,0,288,112,313,306],[192,144,192,48,0,0,48,192,144,192]],pX := [[0],[219,226,233,0,240,240,0,233,226,219],[234,241,248,240,255,255,247,248,241,240,241,248,247,255,255,240,248,241,234],[540,547,554,561,561,568,568,560,561,554,561,554,568,568,568,568,554,561,554,561,560,568,568,561,561,554,547,540],[732,739,746,753,753,760,760,760,760,752,753,753,760,760,760,760,760,760,746,760,760,760,760,760,760,753,753,752,760,760,760,760,753,753,746,739,732]],pY := [[0],[219,215,222,0,240,240,0,222,215,222],[244,240,247,240,265,265,258,247,240,247,240,247,258,265,265,240,247,240,247],[550,557,553,560,571,578,578,571,560,553,560,553,578,578,578,578,553,560,553,560,571,578,578,571,560,553,560,553],[742,749,745,752,763,770,770,770,770,763,752,763,770,770,770,770,770,770,745,770,770,770,770,770,770,763,752,763,770,770,770,770,763,752,745,752,745]],mX := 746,mY := 745 },{ d := 22,rate := 10,bX := (-36),bY := (-36),free := [21,43,65,87],frozen := [],rX := [[0,133,133,37,133,133,37,133,133,0],[496,496,496,496,80,0,496,496,496,496],[1643,1643,1632,976,0,0,784,1632,1643,1643],[1248,1224,1248,720,80,0,640,1248,1219,1248]],rY := [[0,133,133,37,133,133,37,133,133,0],[496,496,496,496,80,0,496,496,496,496],[1643,1643,1632,976,0,0,784,1632,1643,1643],[1248,1248,1248,720,80,0,640,1248,1208,1248]],pX := [[0],[0,133,133,37,133,133,37,133,133,0],[496,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,496],[2139,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2139],[3387,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3387]],pY := [[0],[0,133,133,37,133,133,37,133,133,0],[496,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,496],[2139,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2139],[3387,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3387]],mX := 3520,mY := 3520 },{ d := 23,rate := 22,bX := (-36),bY := (-36),free := [22,45,68,91],frozen := [],rX := [[0,2827,3651,3651,3651,3651,3651,3651,2827,0],[40,40,40,0,40,40,0,40,40,40],[0,715,715,661,715,715,661,715,715,0],[114,26,0,88,114,114,88,0,26,114]],rY := [[0,2827,3651,3595,3651,3651,3595,3651,2827,0],[40,40,40,0,40,40,0,40,40,40],[0,715,715,661,715,715,661,715,715,0],[77,26,0,50,77,77,50,0,26,77]],pX := [[0],[0,2827,3651,3651,3651,3651,3651,3651,2827,0],[40,2867,3691,3691,3691,3691,3691,3691,3691,3691,3691,3691,3691,3691,3691,3691,3691,2867,40],[40,2867,3691,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,3691,2867,40],[154,2981,3805,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,4520,3805,2981,154]],pY := [[0],[0,2827,3651,3595,3651,3651,3595,3651,2827,0],[40,2867,3691,3691,3691,3691,3691,3691,3691,3691,3691,3691,3691,3691,3691,3691,3691,2867,40],[40,2867,3691,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,4406,3691,2867,40],[117,2944,3768,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,4483,3768,2944,117]],mX := 4520,mY := 4483 },{ d := 24,rate := 8,bX := (-36),bY := (-36),free := [23,47,71,95],frozen := [],rX := [[96,128,224,91,0,96,128,224,133,101],[224,133,0,96,128,96,5,101,133,229],[123,32,0,32,128,123,32,0,32,128],[251,128,32,0,32,0,32,64,160,256]],rY := [[427,459,555,0,96,128,459,555,448,432],[550,459,427,123,107,0,96,427,459,555],[213,122,90,0,96,128,122,90,122,218],[251,128,32,0,32,0,32,64,160,256]],pX := [[0],[96,128,224,91,0,96,128,224,133,101],[320,352,448,357,224,320,352,448,357,325,357,453,320,229,325,357,453,362,330],[443,475,571,480,448,480,576,571,480,448,480,576,571,480,485,581,576,485,453,485,581,576,485,453,485,581,490,458],[694,726,822,731,699,731,827,822,731,699,731,827,822,731,736,832,827,736,704,736,832,827,736,741,837,832,741,709,741,837,832,741,709,741,837,746,714]],pY := [[0],[427,459,555,0,96,128,459,555,448,432],[977,1009,1105,1014,982,678,1009,1105,1014,982,1014,1110,555,886,982,1014,1110,1003,987],[1190,1222,1318,1227,1195,1105,1222,1318,1227,1195,1227,1323,1233,1227,1195,1227,1323,1232,1200,1232,1328,1238,1232,1200,1232,1328,1221,1205],[1441,1473,1569,1478,1446,1356,1473,1569,1478,1446,1478,1574,1484,1478,1446,1478,1574,1483,1451,1483,1579,1489,1483,1451,1483,1579,1488,1456,1488,1584,1494,1488,1456,1488,1584,1477,1461]],mX := 704,mY := 1451 },{ d := 25,rate := 20,bX := (-36),bY := (-36),free := [24,49,74,99],frozen := [],rX := [[0,522,525,522,528,530,522,525,522,0],[480,483,480,0,475,472,0,480,477,480],[411,413,341,379,0,0,347,352,413,411],[482,480,240,80,0,80,160,240,480,477]],rY := [[0,523,526,523,528,528,526,526,523,0],[480,483,480,0,477,475,0,480,477,480],[368,371,299,368,32,0,304,301,371,368],[482,480,240,80,0,80,160,240,480,477]],pX := [[0],[0,522,525,522,528,530,522,525,522,0],[480,1002,1005,1008,1008,1011,1013,1010,1008,1005,1002,1008,1010,1008,1010,1002,1005,1002,480],[891,1413,1416,1419,1421,1422,1424,1426,1423,1421,1418,1421,1421,1424,1426,1424,1421,1419,1416,1421,1423,1421,1423,1421,1418,1416,1413,891],[1373,1895,1898,1901,1903,1904,1906,1908,1906,1903,1901,1903,1903,1906,1908,1906,1904,1901,1899,1903,1905,1904,1906,1904,1901,1899,1896,1901,1903,1901,1903,1901,1898,1896,1893,1890,1368]],pY := [[0],[0,523,526,523,528,528,526,526,523,0],[480,1003,1006,1009,1008,1011,1011,1009,1009,1006,1003,1008,1008,1008,1008,1006,1006,1003,480],[848,1371,1374,1377,1380,1379,1382,1382,1380,1380,1377,1380,1379,1382,1382,1380,1380,1377,1374,1379,1379,1379,1379,1377,1377,1374,1371,848],[1330,1853,1856,1859,1862,1861,1864,1864,1862,1862,1860,1862,1861,1864,1864,1862,1862,1860,1857,1861,1861,1862,1862,1860,1860,1857,1854,1859,1859,1859,1859,1857,1857,1854,1851,1848,1325]],mX := 1899,mY := 1857 },{ d := 26,rate := 12,bX := (-27),bY := (-27),free := [25,51,77],frozen := [],rX := [[3,48,0,3,0,0,3,3,48,3],[48,45,45,0,0,0,0,45,45,48],[195,192,192,96,0,0,96,192,192,195]],rY := [[48,48,0,3,0,0,3,3,48,48],[48,45,0,0,0,0,0,2,45,48],[194,192,192,96,0,0,96,192,192,194]],pX := [[0],[3,48,0,3,0,0,3,3,48,3],[51,96,93,93,48,48,51,51,96,93,96,48,51,48,48,93,93,96,51],[246,291,288,288,285,285,246,246,291,288,291,288,288,243,243,288,288,291,288,291,243,246,285,285,288,288,291,246]],pY := [[0],[48,48,0,3,0,0,3,3,48,48],[96,96,93,51,48,48,51,51,96,96,96,48,51,48,48,51,93,96,96],[290,290,288,288,285,243,245,288,290,290,290,288,288,243,243,288,288,290,290,290,288,245,243,285,288,288,290,290]],mX := 231,mY := 231 },{ d := 27,rate := 18,bX := (-27),bY := (-27),free := [26,53,80],frozen := [],rX := [[234,234,192,0,106,106,0,192,234,234],[128,85,85,0,0,0,0,85,128,128],[235,278,192,150,150,150,0,192,278,235]],rY := [[235,235,192,0,107,150,0,192,278,235],[128,64,128,43,0,0,43,128,128,171],[234,277,192,0,149,149,0,192,277,234]],pX := [[0],[234,234,192,0,106,106,0,192,234,234],[362,362,320,319,277,234,234,320,362,362,362,320,234,234,277,320,362,362,362],[597,640,640,598,597,555,512,555,640,640,640,640,598,512,512,598,640,640,640,640,555,512,555,598,640,640,640,597]],pY := [[0],[235,235,192,0,107,150,0,192,278,235],[363,363,363,363,320,278,278,363,406,406,406,363,278,278,321,406,406,449,406],[597,640,640,640,640,597,555,597,640,683,683,683,640,555,555,640,683,683,726,683,598,598,598,683,683,726,683,640]],mX := 494,mY := 537 },{ d := 28,rate := 12,bX := (-27),bY := (-27),free := [27,55,83],frozen := [],rX := [[384,288,192,96,0,0,96,192,288,384],[384,288,192,96,0,0,96,192,288,384],[384,288,192,96,0,0,96,192,288,384]],rY := [[400,288,192,112,0,16,112,208,288,400],[400,288,208,112,0,16,112,208,304,400],[384,288,192,96,0,0,96,192,288,384]],pX := [[0],[384,288,192,96,0,0,96,192,288,384],[768,672,576,480,384,384,480,576,672,768,672,576,480,384,384,480,576,672,768],[1152,1056,960,864,768,768,864,960,1056,1152,1056,960,864,768,768,864,960,1056,1152,1056,960,864,768,768,864,960,1056,1152]],pY := [[0],[400,288,192,112,0,16,112,208,288,400],[800,688,608,512,400,416,512,608,704,800,688,608,512,400,416,512,608,704,800],[1184,1088,992,896,800,800,896,992,1088,1184,1088,992,896,800,800,896,992,1088,1184,1088,992,896,800,800,896,992,1088,1184]],mX := 756,mY := 788 },{ d := 29,rate := 28,bX := (-27),bY := (-27),free := [28,57,86],frozen := [],rX := [[0,2955,3875,3875,3875,3875,3875,3875,2955,0],[0,1355,1355,1355,1355,1355,1355,1355,1355,0],[0,843,843,843,843,843,843,843,843,0]],rY := [[0,2954,3874,3850,3874,3874,3850,3874,2954,0],[0,1355,1355,1355,1355,1355,1355,1355,1355,0],[0,843,843,758,843,843,758,843,843,0]],pX := [[0],[0,2955,3875,3875,3875,3875,3875,3875,2955,0],[0,2955,4310,5230,5230,5230,5230,5230,5230,5230,5230,5230,5230,5230,5230,5230,4310,2955,0],[0,2955,4310,5230,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,5230,4310,2955,0]],pY := [[0],[0,2954,3874,3850,3874,3874,3850,3874,2954,0],[0,2954,4309,5229,5229,5229,5229,5229,5229,5229,5229,5229,5229,5229,5229,5229,4309,2954,0],[0,2954,4309,5229,6072,6072,6072,6072,6072,6072,6072,6072,6072,6072,6072,6072,6072,6072,6072,6072,6072,6072,6072,6072,5229,4309,2954,0]],mX := 6045,mY := 6044 },{ d := 30,rate := 8,bX := (-27),bY := (-27),free := [29,59],frozen := [89],rX := [[640,384,192,64,0,0,64,192,384,640],[640,384,192,64,0,0,64,192,384,640]],rY := [[640,384,192,64,0,0,64,192,384,640],[640,384,192,64,0,0,64,192,384,640]],pX := [[0],[640,384,192,64,0,0,64,192,384,640],[1280,1024,832,704,640,640,704,832,1024,1280,1024,832,704,640,640,704,832,1024,1280]],pY := [[0],[640,384,192,64,0,0,64,192,384,640],[1280,1024,832,704,640,640,704,832,1024,1280,1024,832,704,640,640,704,832,1024,1280]],mX := 632,mY := 632 },{ d := 31,rate := 30,bX := (-27),bY := (-27),free := [30,61,92],frozen := [],rX := [[0,2763,3539,3467,3539,3539,3467,3539,2763,0],[0,1163,1163,1067,1163,1163,1067,1163,1163,0],[0,651,651,651,651,651,651,651,651,0]],rY := [[0,2762,3538,3538,3538,3538,3538,3538,2762,0],[0,1163,1163,1067,1163,1163,1163,1163,1163,0],[0,651,651,614,651,651,614,651,651,0]],pX := [[0],[0,2763,3539,3467,3539,3539,3467,3539,2763,0],[0,2763,3926,4702,4702,4702,4702,4702,4702,4702,4702,4702,4702,4702,4702,4702,3926,2763,0],[0,2763,3926,4702,5353,5353,5353,5353,5353,5353,5353,5353,5353,5353,5353,5353,5353,5353,5353,5353,5353,5353,5353,5353,4702,3926,2763,0]],pY := [[0],[0,2762,3538,3538,3538,3538,3538,3538,2762,0],[0,2762,3925,4701,4701,4701,4701,4701,4701,4701,4701,4701,4701,4701,4701,4701,3925,2762,0],[0,2762,3925,4701,5352,5352,5352,5352,5352,5352,5352,5352,5352,5352,5352,5352,5352,5352,5352,5352,5352,5352,5352,5352,4701,3925,2762,0]],mX := 5323,mY := 5322 },{ d := 32,rate := 16,bX := (-27),bY := (-27),free := [31,63,95],frozen := [],rX := [[768,512,256,128,0,0,128,256,512,768],[768,640,384,128,0,0,128,384,640,768],[768,512,256,128,0,0,128,256,512,768]],rY := [[768,512,256,128,0,0,128,256,512,768],[768,640,384,128,0,0,128,384,640,768],[768,512,256,128,0,0,128,256,512,768]],pX := [[0],[768,512,256,128,0,0,128,256,512,768],[1536,1408,1152,896,768,768,896,1152,1408,1536,1408,1152,896,768,768,896,1152,1408,1536],[2304,2176,1920,1664,1536,1536,1664,1920,2176,2304,2176,1920,1664,1536,1536,1664,1920,2176,2304,2176,1920,1664,1536,1536,1664,1920,2176,2304]],pY := [[0],[768,512,256,128,0,0,128,256,512,768],[1536,1408,1152,896,768,768,896,1152,1408,1536,1408,1152,896,768,768,896,1152,1408,1536],[2304,2176,1920,1664,1536,1536,1664,1920,2176,2304,2176,1920,1664,1536,1536,1664,1920,2176,2304,2176,1920,1664,1536,1536,1664,1920,2176,2304]],mX := 1520,mY := 1520 },{ d := 33,rate := 20,bX := (-27),bY := (-27),free := [32,65,98],frozen := [],rX := [[624,464,101,0,96,96,192,101,464,624],[624,464,352,0,96,96,192,352,464,624],[800,704,544,432,0,0,432,544,704,800]],rY := [[624,464,102,0,96,96,0,102,464,624],[624,464,352,0,96,96,192,352,464,624],[800,704,544,432,0,0,432,544,704,800]],pX := [[0],[624,464,101,0,96,96,192,101,464,624],[1248,1088,976,816,720,720,816,976,1088,1248,1088,976,624,720,720,816,976,1088,1248],[2048,1952,1792,1680,1520,1520,1680,1792,1952,2048,1952,1792,1680,1520,1520,1680,1792,1952,2048,1952,1792,1680,1520,1520,1680,1792,1952,2048]],pY := [[0],[624,464,102,0,96,96,0,102,464,624],[1248,1088,976,816,720,720,816,976,1088,1248,1088,976,624,720,720,816,976,1088,1248],[2048,1952,1792,1680,1520,1520,1680,1792,1952,2048,1952,1792,1680,1520,1520,1680,1792,1952,2048,1952,1792,1680,1520,1520,1680,1792,1952,2048]],mX := 1500,mY := 1500 },{ d := 34,rate := 16,bX := (-18),bY := (-18),free := [33,67],frozen := [],rX := [[0,64,128,192,174,174,192,128,64,0],[192,128,64,0,18,18,0,64,128,192]],rY := [[0,64,128,192,173,173,192,128,64,0],[192,128,64,0,19,19,0,64,128,192]],pX := [[0],[0,64,128,192,174,174,192,128,64,0],[192,256,320,384,366,366,384,320,256,192,256,320,384,366,366,384,320,256,192]],pY := [[0],[0,64,128,192,173,173,192,128,64,0],[192,256,320,384,365,365,384,320,256,192,256,320,384,365,365,384,320,256,192]],mX := 192,mY := 192 },{ d := 35,rate := 24,bX := (-18),bY := (-18),free := [34,69],frozen := [],rX := [[0,96,192,288,411,411,288,192,96,0],[411,315,219,96,0,0,96,219,315,411]],rY := [[0,96,192,288,411,411,288,192,96,0],[411,315,219,96,0,0,96,219,315,411]],pX := [[0],[0,96,192,288,411,411,288,192,96,0],[411,507,603,699,822,822,726,630,507,411,507,630,726,822,822,699,603,507,411]],pY := [[0],[0,96,192,288,411,411,288,192,96,0],[411,507,603,699,822,822,726,630,507,411,507,630,726,822,822,699,603,507,411]],mX := 411,mY := 411 },{ d := 36,rate := 12,bX := (-18),bY := (-18),free := [35,71],frozen := [],rX := [[0,48,192,144,96,144,288,336,208,160],[176,48,0,48,96,240,192,144,192,336]],rY := [[0,48,192,144,96,144,288,256,208,160],[128,80,32,0,48,192,144,96,144,288]],pX := [[0],[0,48,192,144,96,144,288,336,208,160],[176,224,368,320,272,320,464,512,384,336,384,528,576,528,480,624,672,544,496]],pY := [[0],[0,48,192,144,96,144,288,256,208,160],[128,176,320,272,224,272,416,384,336,288,336,480,448,400,432,576,544,496,448]],mX := 336,mY := 288 },{ d := 37,rate := 36,bX := (-18),bY := (-18),free := [36,73],frozen := [],rX := [[4619,4475,4619,4763,4907,4907,4763,4619,4475,0],[0,1931,1787,1643,1499,1499,1643,1787,1931,1787]],rY := [[0,4475,4619,4763,4907,4907,4763,4619,4475,4619],[0,1931,1787,1643,1499,1499,1643,1787,1931,2075]],pX := [[0],[4619,4475,4619,4763,4907,4907,4763,4619,4475,0],[4619,6550,6406,6550,6694,6838,6838,6694,6550,6406,6550,6694,6838,6838,6694,6550,6406,6262,1787]],pY := [[0],[0,4475,4619,4763,4907,4907,4763,4619,4475,4619],[0,4475,6406,6550,6694,6838,6838,6694,6550,6406,6550,6694,6838,6982,6982,6838,6694,6550,6694]],mX := 6406,mY := 6406 },{ d := 38,rate := 18,bX := (-18),bY := (-18),free := [37,75],frozen := [],rX := [[0,72,144,112,51,51,112,144,72,0],[144,72,0,32,93,93,32,0,72,144]],rY := [[0,72,144,112,51,51,112,144,72,0],[144,72,0,32,93,93,32,0,72,144]],pX := [[0],[0,72,144,112,51,51,112,144,72,0],[144,216,288,256,195,195,256,288,216,144,216,288,256,195,195,256,288,216,144]],pY := [[0],[0,72,144,112,51,51,112,144,72,0],[144,216,288,256,195,195,256,288,216,144,216,288,256,195,195,256,288,216,144]],mX := 144,mY := 144 },{ d := 39,rate := 24,bX := (-18),bY := (-18),free := [38,77],frozen := [],rX := [[0,96,192,288,576,576,288,192,96,0],[576,480,384,96,0,0,96,384,480,576]],rY := [[0,96,192,288,576,576,288,192,96,0],[576,480,384,96,0,0,96,384,480,576]],pX := [[0],[0,96,192,288,576,576,288,192,96,0],[576,672,768,864,1152,1152,1056,960,672,576,672,960,1056,1152,1152,864,768,672,576]],pY := [[0],[0,96,192,288,576,576,288,192,96,0],[576,672,768,864,1152,1152,1056,960,672,576,672,960,1056,1152,1152,864,768,672,576]],mX := 576,mY := 576 },{ d := 40,rate := 16,bX := (-18),bY := (-18),free := [39,79],frozen := [],rX := [[1603,1664,1728,646,0,1536,646,1726,1662,1598],[130,66,2,66,192,256,64,0,64,125]],rY := [[1608,1669,1733,650,5,0,650,1730,1666,1602],[131,67,3,67,259,256,64,0,64,125]],pX := [[0],[1603,1664,1728,646,0,1536,646,1726,1662,1598],[1733,1794,1858,1794,1795,1859,1920,1984,1792,1728,1792,1918,1982,1918,1854,1790,1851,1787,1723]],pY := [[0],[1608,1669,1733,650,5,0,650,1730,1666,1602],[1739,1800,1864,1800,1867,1928,1992,1989,1797,1733,1797,1989,1986,1922,1858,1794,1855,1791,1727]],mX := 1728,mY := 1733 },{ d := 41,rate := 40,bX := (-18),bY := (-18),free := [40,81],frozen := [],rX := [[1024,864,1024,1184,1336,1344,1184,1024,0,384],[960,480,320,160,0,8,160,320,480,320]],rY := [[0,3939,4099,4259,4419,4419,4259,4099,3619,3459],[960,480,320,160,0,0,160,320,480,640]],pX := [[0],[1024,864,1024,1184,1336,1344,1184,1024,0,384],[1984,1824,1984,2144,2296,2304,2144,1984,1504,1344,1504,1664,1816,1824,1664,1504,1344,864,704]],pY := [[0],[0,3939,4099,4259,4419,4419,4259,4099,3619,3459],[960,4899,5059,5219,5379,5379,5219,5059,4579,4419,4579,4739,4899,5059,5059,4899,4739,4259,4099]],mX := 1344,mY := 4419 },{ d := 42,rate := 12,bX := (-18),bY := (-18),free := [41,83],frozen := [],rX := [[192,144,96,48,0,48,144,96,144,192],[0,48,96,48,96,192,144,96,48,0]],rY := [[192,144,96,48,0,48,144,96,144,192],[0,48,96,48,96,192,144,96,48,0]],pX := [[0],[192,144,96,48,0,48,144,96,144,192],[192,240,288,240,288,384,336,288,240,192,240,336,288,336,384,336,288,240,192]],pY := [[0],[192,144,96,48,0,48,144,96,144,192],[192,240,288,240,288,384,336,288,240,192,240,336,288,336,384,336,288,240,192]],mX := 192,mY := 192 },{ d := 43,rate := 42,bX := (-18),bY := (-18),free := [42,85],frozen := [],rX := [[336,168,336,504,624,624,504,336,168,0],[624,456,288,120,0,0,120,288,456,288]],rY := [[0,3707,3875,4043,4163,4163,4043,3875,3707,3539],[624,456,288,120,0,0,120,288,456,624]],pX := [[0],[336,168,336,504,624,624,504,336,168,0],[960,792,960,1128,1248,1248,1128,960,792,624,792,960,1080,1080,960,792,624,456,288]],pY := [[0],[0,3707,3875,4043,4163,4163,4043,3875,3707,3539],[624,4331,4499,4667,4787,4787,4667,4499,4331,4163,4331,4499,4667,4787,4787,4667,4499,4331,4163]],mX := 624,mY := 4163 },{ d := 44,rate := 20,bX := (-18),bY := (-18),free := [43,87],frozen := [],rX := [[0,80,0,80,160,240,80,0,80,0],[240,160,240,80,0,80,160,240,160,240]],rY := [[0,80,0,80,160,240,80,0,80,0],[240,160,240,80,0,80,160,240,160,240]],pX := [[0],[0,80,0,80,160,240,80,0,80,0],[240,320,240,320,400,480,400,480,320,240,320,400,480,400,480,320,240,320,240]],pY := [[0],[0,80,0,80,160,240,80,0,80,0],[240,320,240,320,400,480,400,480,320,240,320,400,480,400,480,320,240,320,240]],mX := 240,mY := 240 },{ d := 45,rate := 24,bX := (-18),bY := (-18),free := [44],frozen := [89],rX := [[7776,6144,4704,3456,2400,1536,864,384,96,0]],rY := [[7776,6144,4704,3456,2400,1536,864,384,96,0]],pX := [[0],[7776,6144,4704,3456,2400,1536,864,384,96,0]],pY := [[0],[7776,6144,4704,3456,2400,1536,864,384,96,0]],mX := 0,mY := 0 },{ d := 46,rate := 22,bX := (-18),bY := (-18),free := [45,91],frozen := [],rX := [[0,88,152,64,123,123,64,152,88,0],[152,64,0,88,29,29,88,0,64,152]],rY := [[0,88,152,64,123,123,64,152,88,0],[152,64,0,88,29,29,88,0,64,152]],pX := [[0],[0,88,152,64,123,123,64,152,88,0],[152,240,304,216,275,275,216,304,240,152,240,304,216,275,275,216,304,240,152]],pY := [[0],[0,88,152,64,123,123,64,152,88,0],[152,240,304,216,275,275,216,304,240,152,240,304,216,275,275,216,304,240,152]],mX := 152,mY := 152 },{ d := 47,rate := 46,bX := (-18),bY := (-18),free := [46,93],frozen := [],rX := [[368,184,368,552,608,608,552,368,184,0],[608,424,240,56,0,0,56,240,424,240]],rY := [[368,184,368,552,608,608,552,368,184,0],[608,424,240,56,0,0,56,240,424,240]],pX := [[0],[368,184,368,552,608,608,552,368,184,0],[976,792,976,1160,1216,1216,1160,976,792,608,792,976,1032,1032,976,792,608,424,240]],pY := [[0],[368,184,368,552,608,608,552,368,184,0],[976,792,976,1160,1216,1216,1160,976,792,608,792,976,1032,1032,976,792,608,424,240]],mX := 608,mY := 608 },{ d := 48,rate := 16,bX := (-18),bY := (-18),free := [47,95],frozen := [],rX := [[0,64,256,192,128,192,384,192,64,0],[384,256,64,0,64,256,192,128,192,384]],rY := [[0,64,256,192,128,192,384,192,64,0],[384,256,64,0,64,256,192,128,192,384]],pX := [[0],[0,64,256,192,128,192,384,192,64,0],[384,448,640,576,512,576,768,640,448,384,448,640,576,512,576,768,576,448,384]],pY := [[0],[0,64,256,192,128,192,384,192,64,0],[384,448,640,576,512,576,768,640,448,384,448,640,576,512,576,768,576,448,384]],mX := 384,mY := 384 },{ d := 49,rate := 42,bX := (-18),bY := (-18),free := [48,97],frozen := [],rX := [[0,267,435,531,472,472,531,435,267,99],[432,264,96,0,59,59,0,96,264,432]],rY := [[0,168,336,432,373,373,432,336,168,0],[432,264,96,0,59,59,0,96,264,432]],pX := [[0],[0,267,435,531,472,472,531,435,267,99],[432,699,867,963,904,904,963,867,699,531,699,867,963,904,904,963,867,699,531]],pY := [[0],[0,168,336,432,373,373,432,336,168,0],[432,600,768,864,805,805,864,768,600,432,600,768,864,805,805,864,768,600,432]],mX := 531,mY := 432 },{ d := 50,rate := 20,bX := (-18),bY := (-18),free := [49,99],frozen := [],rX := [[571,651,731,971,0,3,971,731,651,571],[400,320,80,0,80,80,0,80,320,400]],rY := [[573,653,733,973,0,3,973,733,653,573],[400,320,80,0,80,80,0,80,320,400]],pX := [[0],[571,651,731,971,0,3,971,731,651,571],[971,1051,1131,1371,1291,1051,1371,1291,1051,971,1051,1291,1371,1051,1291,1371,1131,1051,971]],pY := [[0],[573,653,733,973,0,3,973,733,653,573],[973,1053,1133,1373,1293,1053,1373,1293,1053,973,1053,1293,1373,1053,1293,1373,1133,1053,973]],mX := 971,mY := 973 }
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c1_ok_check : checkS1Any c1_n shared_phiL shared_wL c1_pins c1_sc c1_rows c1_cols c1_forbMs c1_bands c1_menus = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c1_ok_cap : decide (totalCap c1_n c1_sc shared_phiL c1_rows c1_cols c1_bands < c1_sc * (4 * ((c1_target : Int) + 1))) = true := by rfl

private def c2_n : Nat := 10
private def c2_target : Nat := 593378
private def c2_sc : Int := 1
private def c2_pins : List (Nat × Nat) := [(89,0)]
set_option maxRecDepth 200000 in
private def c2_rows : List Int := [0,500,788,1560,1040,3416,1136,3416,2648,4578,1292,8905,(-6626),4640,6004,5927,(-7178),9605,(-5798),11349,6158,5000,(-6074),14539,2932,4026,5235,10827,(-6626),15991,(-5798),9093,7359,3056,7334,15835,(-5153),4742,5979,14335,(-560),15914,176,11771,4168,5091,368,17051,3862,12236,1362,7947,0,13716,4578,14267,2502,(-6),0,22940,0,678,11686,8837,3428,15731,0,7298,2274,16191,0,17355,0,1948,12367,8465,4810,14727,0,17266,5235,2108,0,17631,2992,2308,1818,14875,0,94608,3886,9014,2502,2692,4160,17595,0,10839,12691,17081]
set_option maxRecDepth 200000 in
private def c2_cols : List Int := [0,36857,26457,20457,17833,17833,20457,26457,36857,52505,36857,23337,15466,11082,8984,8984,11082,15466,23337,36857,26457,15466,8984,5240,3648,3648,5240,8984,15466,26457,20457,11082,5240,2200,1000,1000,2200,5240,11082,20457,17833,8984,3648,1000,200,200,1000,3648,8984,17833,17833,8984,3648,1000,200,200,1000,3648,8984,17833,20457,11082,5240,2200,1000,1000,2200,5240,11082,20457,26457,15466,8984,5240,3648,3648,5240,8984,15466,26457,36857,23337,15466,11082,8984,8984,11082,15466,23338,36857,52505,36857,26457,20457,17833,17833,20457,26457,36857,52505]
set_option maxRecDepth 200000 in
private def c2_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,955071949234490496713849571074,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 200000 in
private def c2_menus : List (List (Nat × Nat)) := [
  [],[],[],[],[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(8,0)],[(9,0)],[(10,0)],[(11,0)],[(0,1),(12,0)],[(13,0)],[(1,1),(14,0)],[(15,0)],[(2,1),(16,0)],[(17,0)],[(3,1),(18,0)],[(19,0)],[(4,1),(20,0)],[(21,0)],[(5,1),(22,0)],[(23,0)],[(0,2),(6,1),(24,0)],[(25,0)],[(7,1),(26,0)],[(1,2),(27,0)],[(8,1),(28,0)],[(29,0)],[(2,2),(9,1),(30,0)],[(31,0)],[(10,1),(32,0)],[(3,2),(33,0)],[(11,1),(34,0)],[(35,0)],[(0,3),(4,2),(12,1),(36,0)],[(37,0)],[(13,1),(38,0)],[(5,2)],[(1,3),(14,1)],[],[(6,2),(15,1)],[],[(2,3),(16,1)],[(7,2)],[(17,1)],[],[(0,4),(3,3),(8,2),(18,1)],[],[(19,1)],[(9,2)],[(4,3),(20,1)],[(1,4)],[(10,2),(21,1)],[],[(5,3),(22,1)],[(11,2)],[(2,4),(23,1)],[],[(0,5),(6,3),(12,2),(24,1)],[],[(25,1)],[(3,4),(13,2)],[(7,3),(26,1)],[],[(1,5),(14,2),(27,1)],[],[(4,4),(8,3),(28,1)],[(15,2)],[(29,1)],[],[(0,6),(2,5),(9,3),(16,2),(30,1)],[(5,4)],[(31,1)],[(17,2)],[(10,3),(32,1)],[],[],[(1,6)],[(11,3),(34,1)],[(19,2)],[(35,1)],[(7,4)],[(0,7),(4,5),(12,3),(20,2),(36,1)],[],[(2,6),(37,1)],[(21,2)],[(8,4),(13,3),(38,1)]
]
set_option maxRecDepth 200000 in
private def c2_bands : List Band1 := [
  { d := 12,rate := 4,bX := (-72),bY := (-72),free := [11,23,35,47,59,71,83,95],frozen := [],rX := [[65,49,0,65,49,49,65,0,49,65],[784,768,784,784,32,0,320,784,768,784],[2560,2560,2160,1104,208,0,768,2096,2560,2560],[4192,4192,2672,1200,0,160,1296,2736,4192,4192],[4507,4507,4600,1805,0,24,1805,4600,4584,4600],[6592,5664,3664,1632,48,0,1328,3776,5856,6592],[8768,7136,4528,1840,96,0,1456,4240,6992,8768],[6896,5968,3904,1424,0,128,1680,4096,6032,6896]],rY := [[273,49,0,273,257,257,273,0,49,273],[1024,944,1024,592,32,0,560,1024,944,1024],[2464,2464,2064,1008,32,0,768,2160,2464,2464],[4848,4848,3424,1616,160,0,1456,3392,4848,4848],[4498,3323,4581,1768,0,40,1795,4581,3354,4581],[7232,6240,4240,1840,128,0,1600,4112,6256,7232],[9328,7520,4816,1936,96,0,1744,4624,7472,9328],[6512,5584,3648,1296,0,0,1296,3712,5648,6512]],pX := [[0],[65,49,0,65,49,49,65,0,49,65],[849,833,849,849,833,849,849,849,849,849,849,849,849,849,833,849,849,833,849],[3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409,3409],[7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601,7601],[12108,12108,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201],[18700,18700,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793,18793],[27468,27468,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561,27561],[34364,34364,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457,34457]],pY := [[0],[273,49,0,273,257,257,273,0,49,273],[1297,1217,1297,1297,1281,1297,1297,1297,1297,1297,1297,1297,1297,1297,1281,1297,1297,1217,1297],[3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761,3761],[8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609,8609],[13107,13107,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190,13190],[20339,20339,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422,20422],[29667,29667,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750,29750],[36179,36179,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262,36262]],mX := 34457,mY := 36262 },{ d := 13,rate := 12,bX := (-63),bY := (-63),free := [12,25,38,51,64,77,90],frozen := [],rX := [[0,2961,3881,3857,3881,3881,3857,3881,2961,0],[0,271,247,271,271,271,271,247,271,48],[48,271,271,48,0,0,48,271,271,48],[229,0,229,165,229,229,165,229,0,229],[0,401,401,401,387,387,401,401,401,0],[784,576,784,512,0,0,512,784,576,784],[0,288,288,288,257,257,288,288,288,0]],rY := [[0,2961,3881,3881,3881,3881,3881,3881,2961,0],[0,233,233,233,233,233,233,233,233,0],[48,48,48,48,0,0,48,48,48,48],[193,0,191,129,193,193,129,193,0,193],[0,401,387,401,387,387,401,387,401,0],[784,784,784,512,0,0,512,784,784,784],[0,288,242,288,257,257,288,242,288,0]],pX := [[0],[0,2961,3881,3857,3881,3881,3857,3881,2961,0],[0,2961,3881,4152,4128,4152,4152,4152,4152,4152,4152,4152,4152,4152,4128,4152,3929,3009,48],[48,3009,3929,4200,4423,4423,4423,4423,4423,4423,4423,4423,4423,4423,4423,4423,4423,4423,4423,4423,4423,4423,4423,4423,4200,3977,3057,96],[277,3238,4158,4429,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4652,4429,4206,3286,325],[277,3238,4158,4559,4830,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,5053,4830,4607,4206,3286,325],[1061,4022,4942,5343,5614,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5837,5614,5391,4990,4070,1109],[1061,4022,4942,5343,5631,5902,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,5902,5679,5391,4990,4070,1109]],pY := [[0],[0,2961,3881,3881,3881,3881,3881,3881,2961,0],[0,2961,3881,4114,4114,4114,4114,4114,4114,4114,4114,4114,4114,4114,4114,4114,3881,2961,0],[48,3009,3929,4162,4162,4162,4162,4162,4162,4162,4162,4162,4162,4162,4162,4162,4162,4162,4162,4162,4162,4162,4162,4162,4162,3929,3009,48],[241,3202,4122,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4355,4122,3202,241],[241,3202,4122,4523,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4756,4523,4122,3202,241],[1025,3986,4906,5307,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5540,5307,4906,3986,1025],[1025,3986,4906,5307,5595,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5828,5595,5307,4906,3986,1025]],mX := 6113,mY := 5816 },{ d := 14,rate := 6,bX := (-63),bY := (-63),free := [13,27,41,55,69,83,97],frozen := [],rX := [[0,159,159,127,159,159,127,159,159,0],[304,272,0,304,128,128,304,0,272,304],[2646,2646,2207,1127,144,0,887,2207,2646,2646],[928,656,928,560,0,0,560,928,656,928],[1967,1967,1808,832,0,0,832,1808,1967,1967],[48,0,0,48,0,0,48,0,0,48],[336,288,0,336,34,34,336,0,288,336]],rY := [[0,159,159,127,159,159,127,159,159,0],[304,272,0,304,128,128,304,0,272,304],[2454,2454,2006,944,48,0,800,2006,2454,2454],[928,928,928,560,0,0,560,928,928,928],[1967,1967,1808,832,0,0,832,1808,1967,1967],[48,0,0,48,0,0,48,0,0,48],[336,288,0,336,34,34,336,0,288,336]],pX := [[0],[0,159,159,127,159,159,127,159,159,0],[304,463,463,431,463,463,431,463,463,431,463,463,431,463,463,431,463,463,304],[2950,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,3109,2950],[3878,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,4037,3878],[5845,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,6004,5845],[5893,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,6052,5893],[6229,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6388,6229]],pY := [[0],[0,159,159,127,159,159,127,159,159,0],[304,463,463,431,463,463,431,463,463,431,463,463,431,463,463,431,463,463,304],[2758,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2917,2758],[3686,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3845,3686],[5653,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5812,5653],[5701,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5860,5701],[6037,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6196,6037]],mX := 6382,mY := 6190 },{ d := 15,rate := 8,bX := (-54),bY := (-54),free := [14,29,44,59,74],frozen := [89],rX := [[0,32,17,2,34,34,15,17,32,0],[1616,1712,1744,832,0,0,832,1744,1729,1761],[0,96,1791,2511,2927,3791,5103,6111,6143,6128],[15,0,32,0,15,0,0,32,17,49],[45,77,45,59,27,0,32,62,94,72]],rY := [[237,269,255,0,272,272,257,255,274,237],[1616,1712,1744,832,0,0,832,1744,1729,1761],[0,96,1791,2511,2927,3791,5103,6111,6143,6128],[32,10,49,34,21,0,17,49,34,66],[32,64,32,46,14,0,32,49,81,59]],pX := [[0],[0,32,17,2,34,34,15,17,32,0],[1616,1712,1744,1776,1761,1746,1778,1778,1776,1761,1793,1778,1778,1795,1795,1776,1778,1793,1761],[1616,1712,3407,4127,4543,5407,6719,7727,7823,7855,7887,7919,7904,7889,7921,7921,7919,7904,7936,7921,7921,7938,7938,7923,7921,7936,7921,7889],[1631,1727,3422,4142,4558,5422,6734,7742,7838,7870,7902,7934,7919,7951,7936,7936,7953,7953,7951,7936,7968,7953,7953,7970,7970,7968,7953,7985,7970,7970,7987,7987,7972,7970,7985,7970,7938],[1676,1772,3467,4187,4603,5467,6779,7787,7883,7915,7947,7979,8011,7996,8028,8013,8013,8030,8030,8028,8013,8045,8030,8030,8047,8047,8045,8030,8062,8047,8047,8064,8064,8062,8047,8079,8064,8064,8081,8081,8066,8064,8079,8064,8042,8010]],pY := [[0],[237,269,255,0,272,272,257,255,274,237],[1853,1949,1981,2013,1999,1984,2016,2016,2013,1999,2030,2016,2016,2033,2033,2018,2016,2035,1998],[1853,1949,3644,4364,4780,5644,6956,7964,8060,8092,8124,8156,8142,8127,8159,8159,8156,8142,8173,8159,8159,8176,8176,8161,8159,8178,8163,8126],[1885,1981,3676,4396,4812,5676,6988,7996,8092,8124,8156,8188,8174,8205,8191,8191,8208,8208,8205,8191,8222,8208,8208,8225,8225,8222,8208,8239,8225,8225,8242,8242,8227,8225,8244,8229,8192],[1917,2013,3708,4428,4844,5708,7020,8028,8124,8156,8188,8220,8252,8238,8269,8255,8255,8272,8272,8269,8255,8286,8272,8272,8289,8289,8286,8272,8303,8289,8289,8306,8306,8303,8289,8320,8306,8306,8323,8323,8308,8306,8325,8310,8288,8251]],mX := 8030,mY := 8272 },{ d := 16,rate := 8,bX := (-54),bY := (-54),free := [15,31,47,63,79,95],frozen := [],rX := [[256,256,256,0,256,256,0,255,255,256],[129,129,0,129,129,129,129,0,129,129],[0,0,0,0,0,0,0,0,0,0],[129,129,0,129,129,129,129,0,129,129],[4510,4510,3326,1454,0,9,1481,3326,4510,4510],[448,288,192,128,32,0,32,128,288,448]],rY := [[256,256,256,0,256,256,0,256,256,256],[385,129,0,385,385,385,385,0,129,385],[0,0,0,0,0,0,0,0,0,0],[641,129,0,641,641,641,641,0,129,641],[4464,4464,3280,1408,0,27,1499,3307,4464,4464],[448,288,192,128,32,0,32,128,288,448]],pX := [[0],[256,256,256,0,256,256,0,255,255,256],[385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,384,385,385],[385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385],[514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514],[5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024,5024],[5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472]],pY := [[0],[256,256,256,0,256,256,0,256,256,256],[641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641],[641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641],[1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282,1282],[5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746,5746],[6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194,6194]],mX := 5472,mY := 6194 },{ d := 17,rate := 16,bX := (-45),bY := (-45),free := [16,33,50,67,84],frozen := [],rX := [[0,3089,4105,4105,4105,4105,4105,4105,3089,0],[0,401,401,401,401,401,401,401,401,0],[0,977,977,847,977,977,847,977,977,0],[130,130,9,0,130,130,0,9,130,130],[0,512,512,494,512,512,494,512,512,0]],rY := [[0,3089,4105,4113,4105,4105,4113,4105,3089,0],[0,401,393,393,401,401,393,393,401,0],[0,977,977,847,977,977,847,977,977,0],[121,121,0,1,121,121,1,0,121,121],[0,512,512,494,512,512,494,512,512,0]],pX := [[0],[0,3089,4105,4105,4105,4105,4105,4105,3089,0],[0,3089,4105,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4105,3089,0],[0,3089,4105,5082,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5082,4105,3089,0],[130,3219,4235,5212,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5613,5212,4235,3219,130],[130,3219,4235,5212,5724,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,6125,5724,5212,4235,3219,130]],pY := [[0],[0,3089,4105,4113,4105,4105,4113,4105,3089,0],[0,3089,4105,4506,4514,4506,4506,4514,4514,4506,4514,4514,4506,4506,4514,4506,4105,3089,0],[0,3089,4105,5082,5483,5491,5491,5483,5491,5491,5491,5491,5491,5491,5491,5491,5491,5491,5491,5491,5483,5491,5491,5483,5082,4105,3089,0],[121,3210,4226,5203,5604,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5612,5604,5203,4226,3210,121],[121,3210,4226,5203,5715,6116,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6124,6116,5715,5203,4226,3210,121]],mX := 6109,mY := 6108 },{ d := 18,rate := 6,bX := (-45),bY := (-45),free := [17,35,53,71],frozen := [89],rX := [[513,385,0,369,241,241,369,385,385,513],[432,368,224,128,0,64,128,144,208,272],[1009,945,849,560,0,0,560,849,865,929],[448,288,144,48,0,0,48,96,192,288]],rY := [[529,385,0,385,257,257,385,321,385,529],[368,304,160,64,16,0,64,0,144,208],[929,770,849,560,0,0,560,849,770,929],[400,256,160,96,48,0,0,48,144,240]],pX := [[0],[513,385,0,369,241,241,369,385,385,513],[945,881,753,801,737,673,801,817,817,945,881,737,641,513,577,641,657,721,785],[1954,1890,1826,1810,1746,1682,1810,1826,1826,1954,1890,1826,1730,1666,1666,1730,1794,1810,1874,1810,1666,1570,1490,1506,1570,1634,1650,1714],[2402,2338,2274,2258,2194,2130,2258,2274,2274,2402,2338,2274,2178,2114,2114,2178,2242,2258,2322,2258,2114,2018,1954,1954,2018,2082,2098,2162,2098,1954,1858,1778,1794,1858,1922,1938,2002]],pY := [[0],[529,385,0,385,257,257,385,321,385,529],[897,833,689,753,689,625,753,689,753,897,833,689,593,545,529,593,529,673,737],[1826,1762,1746,1682,1618,1602,1682,1746,1682,1826,1762,1746,1682,1618,1554,1682,1746,1682,1826,1762,1618,1522,1474,1458,1522,1586,1602,1666],[2226,2162,2146,2082,2018,2002,2082,2146,2082,2226,2162,2146,2082,2018,1954,2082,2146,2082,2226,2162,2018,1922,1874,1858,1922,1986,2002,2066,2002,1858,1762,1714,1698,1762,1826,1842,1906]],mX := 1964,mY := 1868 },{ d := 19,rate := 18,bX := (-45),bY := (-45),free := [18,37,56,75,94],frozen := [],rX := [[0,2769,3545,3545,3545,3545,3545,3545,2769,0],[0,0,0,0,0,0,0,0,0,0],[0,657,657,607,657,657,607,657,657,0],[121,121,0,121,82,82,121,0,121,121],[0,209,209,209,147,147,209,147,209,0]],rY := [[0,2769,3545,3473,3545,3545,3473,3545,2769,0],[0,0,0,0,0,0,0,0,0,0],[0,657,657,607,657,657,607,657,657,0],[121,121,0,121,82,82,121,0,121,121],[0,209,209,209,147,147,209,209,209,0]],pX := [[0],[0,2769,3545,3545,3545,3545,3545,3545,2769,0],[0,2769,3545,3545,3545,3545,3545,3545,3545,3545,3545,3545,3545,3545,3545,3545,3545,2769,0],[0,2769,3545,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,3545,2769,0],[121,2890,3666,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,3666,2890,121],[121,2890,3666,4323,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4323,3666,2890,121]],pY := [[0],[0,2769,3545,3473,3545,3545,3473,3545,2769,0],[0,2769,3545,3545,3545,3545,3545,3545,3545,3545,3545,3545,3545,3545,3545,3545,3545,2769,0],[0,2769,3545,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,4202,3545,2769,0],[121,2890,3666,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,4323,3666,2890,121],[121,2890,3666,4323,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4532,4323,3666,2890,121]],mX := 4514,mY := 4514 },{ d := 20,rate := 8,bX := (-45),bY := (-45),free := [19,39,59,79,99],frozen := [],rX := [[338,293,16,256,0,0,256,16,302,338],[242,224,0,160,142,96,160,9,233,261],[110,92,64,28,9,0,28,64,62,128],[101,82,18,18,0,0,0,28,92,119],[3385,3366,2726,1296,80,0,1216,2736,3376,3403]],rY := [[339,302,16,256,0,14,256,16,302,339],[1922,1904,1680,1840,0,1597,1840,1689,1913,1940],[119,100,82,45,18,0,36,82,109,146],[165,147,83,83,19,0,0,64,156,183],[3385,3366,2726,1296,80,0,1216,2736,3376,3403]],pX := [[0],[338,293,16,256,0,0,256,16,302,338],[580,562,517,498,480,435,498,480,571,599,562,489,517,480,489,517,535,571,599],[690,672,654,626,590,580,608,644,681,709,691,663,627,609,599,635,663,699,727,691,663,645,608,617,645,663,699,727],[791,773,755,736,708,690,709,745,782,810,792,773,745,710,709,736,773,801,828,810,782,746,728,727,755,791,819,846,810,782,764,727,737,764,791,819,846],[4176,4158,4140,4121,4102,4075,4094,4130,4167,4195,4177,4158,4139,4111,4094,4121,4158,4186,4213,4195,4176,4148,4113,4112,4149,4177,4204,4231,4213,4185,4149,4131,4131,4167,4195,4222,4249,4213,4185,4167,4130,4140,4167,4195,4222,4249]],pY := [[0],[339,302,16,256,0,14,256,16,302,339],[2261,2243,2206,2179,2160,1936,2179,2160,2252,2279,2243,2169,2196,1945,2169,2196,2215,2252,2279],[2380,2362,2343,2325,2288,2261,2298,2343,2371,2407,2389,2361,2325,2306,2288,2334,2361,2398,2425,2389,2361,2342,2297,2315,2342,2361,2398,2425],[2545,2527,2509,2490,2472,2435,2463,2508,2536,2572,2554,2536,2508,2472,2454,2499,2527,2563,2590,2572,2544,2508,2489,2490,2517,2554,2581,2608,2572,2544,2525,2480,2498,2525,2554,2581,2608],[5930,5912,5894,5875,5857,5838,5848,5893,5921,5957,5939,5921,5902,5875,5839,5884,5912,5948,5975,5957,5939,5911,5875,5875,5903,5939,5966,5993,5975,5947,5911,5892,5893,5930,5957,5984,6011,5975,5947,5928,5883,5901,5930,5957,5984,6011]],mX := 4105,mY := 5867 },{ d := 21,rate := 12,bX := (-36),bY := (-36),free := [20,41,62,83],frozen := [],rX := [[205,214,223,214,240,240,0,223,214,205],[35,26,17,9,0,0,9,17,26,35],[329,320,112,288,0,0,288,112,320,329],[624,384,192,48,0,48,192,336,480,624]],rY := [[206,206,215,0,240,240,0,215,206,206],[35,26,26,0,0,0,0,26,26,35],[329,329,112,288,0,0,288,112,329,329],[384,192,48,0,48,0,48,192,240,384]],pX := [[0],[205,214,223,214,240,240,0,223,214,205],[240,249,258,249,275,275,266,258,249,240,249,258,266,275,275,249,258,249,240],[569,578,587,578,604,604,595,587,578,569,578,587,595,604,604,595,587,578,569,578,587,595,604,604,578,587,578,569],[1193,1202,1211,1202,1228,1228,1219,1211,1202,1193,1202,1211,1219,1228,1228,1219,1211,1202,1193,1202,1211,1219,1228,1228,1219,1211,1202,1193,1202,1211,1219,1228,1228,1202,1211,1202,1193]],pY := [[0],[206,206,215,0,240,240,0,215,206,206],[241,241,250,241,275,275,266,266,241,241,241,266,266,275,275,241,250,241,241],[570,570,579,579,604,604,604,595,595,570,579,595,604,604,604,604,595,579,570,595,595,604,604,604,579,579,570,570],[954,954,963,963,988,988,988,979,979,954,963,979,988,988,988,988,979,979,954,979,979,988,988,988,988,979,963,954,979,979,988,988,988,963,963,954,954]],mX := 1193,mY := 954 },{ d := 22,rate := 10,bX := (-36),bY := (-36),free := [21,43,65,87],frozen := [],rX := [[0,127,127,31,127,127,31,127,127,0],[496,496,496,496,80,0,496,496,496,496],[1632,1632,1632,976,0,0,976,1632,1632,1632],[1248,1224,1248,720,80,0,640,1248,1223,1248]],rY := [[0,127,127,31,127,127,31,127,127,0],[496,496,496,496,80,0,496,496,496,496],[1632,1632,1632,976,0,0,976,1632,1632,1632],[1248,1209,1248,720,80,0,640,1248,1208,1248]],pX := [[0],[0,127,127,31,127,127,31,127,127,0],[496,623,623,623,623,623,623,623,623,623,623,623,623,623,623,623,623,623,496],[2128,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2128],[3376,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3376]],pY := [[0],[0,127,127,31,127,127,31,127,127,0],[496,623,623,623,623,623,623,623,623,623,623,623,623,623,623,623,623,623,496],[2128,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2128],[3376,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3503,3376]],mX := 3503,mY := 3503 },{ d := 23,rate := 22,bX := (-36),bY := (-36),free := [22,45,68,91],frozen := [],rX := [[0,2833,3657,3601,3657,3657,3601,3657,2833,0],[40,7,40,0,40,40,0,40,40,40],[0,721,721,655,721,721,655,721,721,0],[90,9,0,57,90,90,57,0,42,90]],rY := [[0,2833,3657,3657,3657,3657,3657,3657,2833,0],[40,40,40,0,40,40,0,40,40,40],[0,721,721,655,721,721,655,721,721,0],[88,0,0,88,88,88,88,0,0,88]],pX := [[0],[0,2833,3657,3601,3657,3657,3601,3657,2833,0],[40,2873,3697,3664,3697,3697,3697,3697,3697,3697,3697,3697,3697,3697,3697,3697,3697,2873,40],[40,2873,3697,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,3697,2873,40],[130,2963,3787,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,4508,3787,2963,130]],pY := [[0],[0,2833,3657,3657,3657,3657,3657,3657,2833,0],[40,2873,3697,3697,3697,3697,3697,3697,3697,3697,3697,3697,3697,3697,3697,3697,3697,2873,40],[40,2873,3697,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,4418,3697,2873,40],[128,2961,3785,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,4506,3785,2961,128]],mX := 4508,mY := 4506 },{ d := 24,rate := 8,bX := (-36),bY := (-36),free := [23,47,71,95],frozen := [],rX := [[432,464,560,0,96,128,464,560,464,432],[560,464,432,128,96,0,96,432,464,560],[560,464,432,128,96,0,96,128,224,560],[256,160,128,128,32,0,32,64,160,256]],rY := [[96,128,224,96,0,32,128,224,128,96],[224,128,0,32,128,96,0,96,128,224],[224,96,0,32,128,160,128,96,128,224],[256,160,128,128,32,0,32,64,160,256]],pX := [[0],[432,464,560,0,96,128,464,560,464,432],[992,1024,1120,1024,992,688,1024,1120,1024,992,1024,1120,560,896,992,1024,1120,1024,992],[1552,1584,1680,1584,1552,1456,1584,1680,1584,1552,1584,1680,1584,1552,1552,1584,1680,1584,1552,1584,1680,1120,1456,1552,1584,1680,1584,1552],[1808,1840,1936,1840,1808,1808,1840,1936,1840,1808,1840,1936,1840,1808,1808,1840,1936,1840,1808,1840,1936,1840,1808,1808,1840,1936,1840,1808,1840,1936,1680,1712,1808,1840,1936,1840,1808]],pY := [[0],[96,128,224,96,0,32,128,224,128,96],[320,352,448,352,224,256,352,448,352,320,352,448,320,224,320,352,448,352,320],[544,576,672,576,448,480,576,672,576,544,576,672,608,576,544,576,672,576,544,576,672,608,576,544,576,672,576,544],[800,832,928,832,800,800,832,928,832,800,832,928,864,832,800,832,928,832,800,832,928,864,832,800,832,928,832,800,832,928,864,832,800,832,928,832,800]],mX := 1808,mY := 800 },{ d := 25,rate := 20,bX := (-36),bY := (-36),free := [24,49,74,99],frozen := [],rX := [[0,529,542,537,555,560,537,542,529,0],[896,901,896,416,877,0,416,896,890,886],[410,404,335,336,0,28,364,318,387,382],[502,489,249,80,0,80,160,240,480,475]],rY := [[0,529,542,537,555,555,537,542,529,0],[486,486,480,0,467,462,0,480,475,471],[409,404,335,336,0,15,351,318,387,382],[502,489,249,80,0,80,160,240,480,475]],pX := [[0],[0,529,542,537,555,560,537,542,529,0],[896,1425,1438,1443,1451,1456,1461,1456,1443,1438,1433,1451,1456,1450,1446,1432,1428,1415,886],[1306,1835,1848,1853,1861,1866,1871,1866,1860,1848,1843,1861,1866,1860,1856,1850,1838,1832,1820,1838,1843,1838,1833,1828,1815,1810,1797,1268],[1808,2337,2350,2355,2363,2368,2373,2368,2362,2350,2345,2363,2368,2362,2358,2352,2341,2335,2323,2341,2346,2341,2336,2331,2325,2313,2307,2318,2323,2318,2313,2308,2303,2290,2285,2272,1743]],pY := [[0],[0,529,542,537,555,555,537,542,529,0],[486,1015,1028,1028,1041,1041,1041,1035,1028,1022,1017,1035,1035,1030,1026,1017,1013,1000,471],[895,1424,1437,1437,1450,1450,1450,1445,1439,1432,1426,1444,1444,1439,1435,1430,1422,1417,1404,1422,1422,1417,1413,1408,1400,1395,1382,853],[1397,1926,1939,1939,1952,1952,1952,1947,1941,1934,1928,1946,1946,1941,1937,1932,1924,1919,1907,1924,1924,1919,1915,1910,1905,1897,1892,1902,1902,1897,1893,1888,1883,1875,1870,1857,1328]],mX := 2323,mY := 1907 },{ d := 26,rate := 12,bX := (-27),bY := (-27),free := [25,51,77],frozen := [],rX := [[48,48,10,10,10,10,10,10,48,0],[38,38,0,0,0,0,0,0,38,38],[192,192,192,96,0,0,96,192,192,192]],rY := [[0,38,0,0,0,0,0,0,38,0],[38,38,38,0,0,0,0,38,38,38],[192,192,192,96,0,0,96,192,192,192]],pX := [[0],[48,48,10,10,10,10,10,10,48,0],[86,86,86,48,48,48,48,48,86,86,86,48,48,48,48,48,86,86,38],[278,278,278,278,278,240,240,278,278,278,278,278,278,240,240,278,278,278,278,278,240,240,240,278,278,278,278,230]],pY := [[0],[0,38,0,0,0,0,0,0,38,0],[38,76,76,76,38,38,38,38,76,76,76,38,38,38,38,76,76,76,38],[230,268,268,268,268,268,230,230,268,268,268,268,268,230,230,268,268,268,268,268,230,230,268,268,268,268,268,230]],mX := 228,mY := 218 },{ d := 27,rate := 18,bX := (-27),bY := (-27),free := [26,53,80],frozen := [],rX := [[271,271,192,0,113,113,0,192,271,271],[78,78,79,0,0,0,0,79,158,158],[271,271,192,0,113,113,0,192,271,271]],rY := [[271,271,192,0,113,113,0,192,271,271],[158,158,79,0,0,0,0,79,158,158],[271,271,192,0,113,113,0,192,271,271]],pX := [[0],[271,271,192,0,113,113,0,192,271,271],[349,349,350,350,271,271,271,350,429,429,429,350,271,271,271,350,429,429,429],[620,620,621,621,621,542,542,621,700,700,700,700,621,542,542,621,700,700,700,700,621,542,542,621,700,700,700,700]],pY := [[0],[271,271,192,0,113,113,0,192,271,271],[429,429,429,350,271,271,271,350,429,429,429,350,271,271,271,350,429,429,429],[700,700,700,700,621,542,542,621,700,700,700,700,621,542,542,621,700,700,700,700,621,542,542,621,700,700,700,700]],mX := 524,mY := 524 },{ d := 28,rate := 12,bX := (-27),bY := (-27),free := [27,55,83],frozen := [],rX := [[592,384,192,96,0,0,96,192,384,592],[592,496,288,96,0,0,96,288,496,592],[768,480,288,96,0,0,96,288,480,768]],rY := [[592,384,192,96,0,0,96,192,384,592],[592,496,288,96,0,0,96,288,496,592],[592,384,192,96,0,0,96,192,384,592]],pX := [[0],[592,384,192,96,0,0,96,192,384,592],[1184,1088,880,688,592,592,688,880,1088,1184,1088,880,688,592,592,688,880,1088,1184],[1952,1856,1648,1456,1360,1360,1456,1648,1856,1952,1856,1648,1456,1360,1360,1456,1648,1856,1952,1856,1648,1456,1360,1360,1456,1648,1856,1952]],pY := [[0],[592,384,192,96,0,0,96,192,384,592],[1184,1088,880,688,592,592,688,880,1088,1184,1088,880,688,592,592,688,880,1088,1184],[1776,1680,1472,1280,1184,1184,1280,1472,1680,1776,1680,1472,1280,1184,1184,1280,1472,1680,1776,1680,1472,1280,1184,1184,1280,1472,1680,1776]],mX := 1348,mY := 1172 },{ d := 29,rate := 28,bX := (-27),bY := (-27),free := [28,57,86],frozen := [],rX := [[0,2961,3881,3881,3881,3881,3881,3881,2961,0],[0,1361,1361,1361,1361,1361,1361,1361,1361,0],[0,849,849,849,849,849,849,849,849,0]],rY := [[0,2961,3881,3857,3881,3881,3857,3881,2961,0],[0,1361,1361,1361,1361,1361,1361,1361,1361,0],[0,850,850,850,850,850,850,850,850,0]],pX := [[0],[0,2961,3881,3881,3881,3881,3881,3881,2961,0],[0,2961,4322,5242,5242,5242,5242,5242,5242,5242,5242,5242,5242,5242,5242,5242,4322,2961,0],[0,2961,4322,5242,6091,6091,6091,6091,6091,6091,6091,6091,6091,6091,6091,6091,6091,6091,6091,6091,6091,6091,6091,6091,5242,4322,2961,0]],pY := [[0],[0,2961,3881,3857,3881,3881,3857,3881,2961,0],[0,2961,4322,5242,5242,5242,5242,5242,5242,5242,5242,5242,5242,5242,5242,5242,4322,2961,0],[0,2961,4322,5242,6092,6092,6092,6092,6092,6092,6092,6092,6092,6092,6092,6092,6092,6092,6092,6092,6092,6092,6092,6092,5242,4322,2961,0]],mX := 6063,mY := 6064 },{ d := 30,rate := 8,bX := (-27),bY := (-27),free := [29,59],frozen := [89],rX := [[640,384,192,64,0,0,64,192,367,495],[640,384,192,64,0,0,64,192,320,495]],rY := [[640,384,192,64,0,0,64,192,367,495],[640,384,192,64,0,0,64,192,320,495]],pX := [[0],[640,384,192,64,0,0,64,192,367,495],[1280,1024,832,704,640,640,704,832,1007,1135,879,687,559,495,495,559,687,862,990]],pY := [[0],[640,384,192,64,0,0,64,192,367,495],[1280,1024,832,704,640,640,704,832,1007,1135,879,687,559,495,495,559,687,862,990]],mX := 487,mY := 487 },{ d := 31,rate := 30,bX := (-27),bY := (-27),free := [30,61,92],frozen := [],rX := [[0,2769,3545,3545,3545,3545,3545,3545,2769,0],[0,1169,1169,1073,1169,1169,1073,1169,1169,0],[0,657,657,607,657,657,607,657,657,0]],rY := [[0,2769,3545,3473,3545,3545,3473,3545,2769,0],[0,1169,1169,1073,1169,1169,1073,1169,1169,0],[0,658,658,658,658,658,607,658,658,0]],pX := [[0],[0,2769,3545,3545,3545,3545,3545,3545,2769,0],[0,2769,3938,4714,4714,4714,4714,4714,4714,4714,4714,4714,4714,4714,4714,4714,3938,2769,0],[0,2769,3938,4714,5371,5371,5371,5371,5371,5371,5371,5371,5371,5371,5371,5371,5371,5371,5371,5371,5371,5371,5371,5371,4714,3938,2769,0]],pY := [[0],[0,2769,3545,3473,3545,3545,3473,3545,2769,0],[0,2769,3938,4714,4714,4714,4714,4714,4714,4714,4714,4714,4714,4714,4714,4714,3938,2769,0],[0,2769,3938,4714,5372,5372,5372,5372,5372,5372,5372,5372,5372,5372,5372,5372,5372,5372,5372,5372,5372,5372,5372,5372,4714,3938,2769,0]],mX := 5341,mY := 5342 },{ d := 32,rate := 16,bX := (-27),bY := (-27),free := [31,63,95],frozen := [],rX := [[768,512,256,128,0,0,128,256,512,768],[768,640,384,128,0,0,128,384,640,768],[768,512,256,128,0,0,128,256,512,768]],rY := [[768,512,256,128,0,0,128,256,512,768],[768,640,384,128,0,0,128,384,640,768],[768,512,256,128,0,0,128,256,512,768]],pX := [[0],[768,512,256,128,0,0,128,256,512,768],[1536,1408,1152,896,768,768,896,1152,1408,1536,1408,1152,896,768,768,896,1152,1408,1536],[2304,2176,1920,1664,1536,1536,1664,1920,2176,2304,2176,1920,1664,1536,1536,1664,1920,2176,2304,2176,1920,1664,1536,1536,1664,1920,2176,2304]],pY := [[0],[768,512,256,128,0,0,128,256,512,768],[1536,1408,1152,896,768,768,896,1152,1408,1536,1408,1152,896,768,768,896,1152,1408,1536],[2304,2176,1920,1664,1536,1536,1664,1920,2176,2304,2176,1920,1664,1536,1536,1664,1920,2176,2304,2176,1920,1664,1536,1536,1664,1920,2176,2304]],mX := 1520,mY := 1520 },{ d := 33,rate := 20,bX := (-27),bY := (-27),free := [32,65,98],frozen := [],rX := [[624,464,95,0,96,96,0,95,464,624],[624,464,352,0,96,96,0,352,464,624],[800,704,544,432,0,0,432,544,704,800]],rY := [[624,464,95,0,96,96,0,95,464,624],[624,464,352,0,96,96,0,352,464,624],[800,704,544,432,0,0,432,544,704,800]],pX := [[0],[624,464,95,0,96,96,0,95,464,624],[1248,1088,976,816,720,720,624,976,1088,1248,1088,976,624,720,720,816,976,1088,1248],[2048,1952,1792,1680,1520,1520,1680,1792,1952,2048,1952,1792,1680,1520,1520,1680,1792,1952,2048,1952,1792,1680,1520,1520,1680,1792,1952,2048]],pY := [[0],[624,464,95,0,96,96,0,95,464,624],[1248,1088,976,816,720,720,624,976,1088,1248,1088,976,624,720,720,816,976,1088,1248],[2048,1952,1792,1680,1520,1520,1680,1792,1952,2048,1952,1792,1680,1520,1520,1680,1792,1952,2048,1952,1792,1680,1520,1520,1680,1792,1952,2048]],mX := 1500,mY := 1500 },{ d := 34,rate := 16,bX := (-18),bY := (-18),free := [33,67],frozen := [],rX := [[0,64,128,192,194,194,192,128,64,0],[194,130,66,2,0,0,2,66,130,194]],rY := [[0,64,138,202,194,194,202,138,64,0],[202,128,64,0,8,8,0,64,128,202]],pX := [[0],[0,64,128,192,194,194,192,128,64,0],[194,258,322,386,388,388,386,322,258,194,258,322,386,388,388,386,322,258,194]],pY := [[0],[0,64,138,202,194,194,202,138,64,0],[202,266,340,404,396,396,404,340,266,202,266,340,404,396,396,404,340,266,202]],mX := 194,mY := 202 },{ d := 35,rate := 24,bX := (-18),bY := (-18),free := [34,69],frozen := [],rX := [[0,96,192,289,417,417,289,192,96,0],[417,321,224,96,0,0,96,224,321,417]],rY := [[0,96,192,289,417,417,289,192,96,0],[417,321,224,96,0,0,96,224,321,417]],pX := [[0],[0,96,192,289,417,417,289,192,96,0],[417,513,609,706,834,834,738,641,513,417,513,641,738,834,834,706,609,513,417]],pY := [[0],[0,96,192,289,417,417,289,192,96,0],[417,513,609,706,834,834,738,641,513,417,513,641,738,834,834,706,609,513,417]],mX := 417,mY := 417 },{ d := 36,rate := 12,bX := (-18),bY := (-18),free := [35,71],frozen := [],rX := [[0,48,192,144,192,336,480,336,208,160],[320,192,48,0,48,192,336,288,336,480]],rY := [[0,48,192,144,192,240,384,256,208,160],[224,176,48,0,48,192,240,192,240,384]],pX := [[0],[0,48,192,144,192,336,480,336,208,160],[320,368,512,464,512,656,800,672,528,480,528,672,816,768,816,960,816,688,640]],pY := [[0],[0,48,192,144,192,240,384,256,208,160],[224,272,416,368,416,464,608,560,432,384,432,576,624,576,624,768,640,592,544]],mX := 480,mY := 384 },{ d := 37,rate := 36,bX := (-18),bY := (-18),free := [36,73],frozen := [],rX := [[1208,1064,1208,1352,1424,1424,1352,1208,0,632],[792,360,216,72,0,0,72,216,360,216]],rY := [[0,4409,4553,4697,4769,4841,4697,4553,4121,3977],[864,432,288,144,0,72,144,288,432,576]],pX := [[0],[1208,1064,1208,1352,1424,1424,1352,1208,0,632],[2000,1856,2000,2144,2216,2216,2144,2000,1568,1424,1568,1712,1784,1784,1712,1568,1424,992,848]],pY := [[0],[0,4409,4553,4697,4769,4841,4697,4553,4121,3977],[864,5273,5417,5561,5633,5705,5561,5417,4985,4841,4985,5129,5273,5345,5417,5273,5129,4697,4553]],mX := 1424,mY := 4841 },{ d := 38,rate := 18,bX := (-18),bY := (-18),free := [37,75],frozen := [],rX := [[0,72,144,112,57,57,112,144,72,0],[144,72,0,32,87,87,32,0,72,144]],rY := [[0,72,144,112,57,57,112,144,72,0],[144,72,0,32,87,87,32,0,72,144]],pX := [[0],[0,72,144,112,57,57,112,144,72,0],[144,216,288,256,201,201,256,288,216,144,216,288,256,201,201,256,288,216,144]],pY := [[0],[0,72,144,112,57,57,112,144,72,0],[144,216,288,256,201,201,256,288,216,144,216,288,256,201,201,256,288,216,144]],mX := 144,mY := 144 },{ d := 39,rate := 24,bX := (-18),bY := (-18),free := [38,77],frozen := [],rX := [[0,96,192,288,576,576,288,192,96,0],[576,480,384,96,0,0,96,384,480,576]],rY := [[0,96,192,288,576,576,288,192,96,0],[576,480,384,96,0,0,96,384,480,576]],pX := [[0],[0,96,192,288,576,576,288,192,96,0],[576,672,768,864,1152,1152,1056,960,672,576,672,960,1056,1152,1152,864,768,672,576]],pY := [[0],[0,96,192,288,576,576,288,192,96,0],[576,672,768,864,1152,1152,1056,960,672,576,672,960,1056,1152,1152,864,768,672,576]],mX := 576,mY := 576 },{ d := 40,rate := 16,bX := (-18),bY := (-18),free := [39,79],frozen := [],rX := [[2073,2014,2078,878,0,46,878,2068,2004,2055],[23,74,10,74,266,256,64,0,64,5]],rY := [[1849,1790,1854,654,1598,0,654,1845,1781,1831],[23,73,9,73,265,256,64,0,64,5]],pX := [[0],[2073,2014,2078,878,0,46,878,2068,2004,2055],[2096,2147,2101,2152,2339,2329,2344,2334,2142,2078,2142,2334,2324,2321,2311,2132,2073,2119,2060]],pY := [[0],[1849,1790,1854,654,1598,0,654,1845,1781,1831],[1872,1922,1877,1927,2114,2105,2119,2110,1918,1854,1918,2110,2101,2096,2087,1909,1850,1895,1836]],mX := 2078,mY := 1854 },{ d := 41,rate := 40,bX := (-18),bY := (-18),free := [40,81],frozen := [],rX := [[640,480,640,800,952,952,800,640,160,0],[952,472,312,152,0,0,152,312,472,312]],rY := [[640,480,640,800,960,960,800,640,160,0],[960,480,320,160,0,0,160,320,480,320]],pX := [[0],[640,480,640,800,952,952,800,640,160,0],[1592,1432,1592,1752,1904,1904,1752,1592,1112,952,1112,1272,1424,1424,1272,1112,952,472,312]],pY := [[0],[640,480,640,800,960,960,800,640,160,0],[1600,1440,1600,1760,1920,1920,1760,1600,1120,960,1120,1280,1440,1440,1280,1120,960,480,320]],mX := 952,mY := 960 },{ d := 42,rate := 12,bX := (-18),bY := (-18),free := [41,83],frozen := [],rX := [[0,48,192,144,192,336,384,192,48,0],[384,192,48,0,48,96,240,192,240,384]],rY := [[0,48,192,144,96,144,288,192,48,0],[288,144,48,0,48,192,144,96,144,288]],pX := [[0],[0,48,192,144,192,336,384,192,48,0],[384,432,576,528,576,720,768,576,432,384,432,576,624,576,720,768,576,432,384]],pY := [[0],[0,48,192,144,96,144,288,192,48,0],[288,336,480,432,384,432,576,480,336,288,336,480,432,384,432,576,480,336,288]],mX := 384,mY := 288 },{ d := 43,rate := 42,bX := (-18),bY := (-18),free := [42,85],frozen := [],rX := [[336,168,336,504,624,624,504,336,168,0],[624,456,288,120,0,0,120,288,456,288]],rY := [[336,168,336,504,624,624,504,336,168,0],[624,456,288,120,0,0,120,288,456,288]],pX := [[0],[336,168,336,504,624,624,504,336,168,0],[960,792,960,1128,1248,1248,1128,960,792,624,792,960,1080,1080,960,792,624,456,288]],pY := [[0],[336,168,336,504,624,624,504,336,168,0],[960,792,960,1128,1248,1248,1128,960,792,624,792,960,1080,1080,960,792,624,456,288]],mX := 624,mY := 624 },{ d := 44,rate := 20,bX := (-18),bY := (-18),free := [43,87],frozen := [],rX := [[0,80,0,80,160,240,80,0,80,0],[240,160,240,80,0,80,160,240,160,240]],rY := [[0,80,0,80,160,240,80,0,80,0],[240,160,240,80,0,80,160,240,160,240]],pX := [[0],[0,80,0,80,160,240,80,0,80,0],[240,320,240,320,400,480,400,480,320,240,320,400,480,400,480,320,240,320,240]],pY := [[0],[0,80,0,80,160,240,80,0,80,0],[240,320,240,320,400,480,400,480,320,240,320,400,480,400,480,320,240,320,240]],mX := 240,mY := 240 },{ d := 45,rate := 24,bX := (-18),bY := (-18),free := [44],frozen := [89],rX := [[7776,6144,4704,3456,2400,1536,864,384,96,0]],rY := [[7776,6144,4704,3456,2400,1536,864,384,96,0]],pX := [[0],[7776,6144,4704,3456,2400,1536,864,384,96,0]],pY := [[0],[7776,6144,4704,3456,2400,1536,864,384,96,0]],mX := 0,mY := 0 },{ d := 46,rate := 22,bX := (-18),bY := (-18),free := [45,91],frozen := [],rX := [[0,88,143,55,120,120,55,143,55,0],[143,88,0,88,23,23,88,0,55,143]],rY := [[0,88,176,88,120,120,88,176,88,0],[176,88,0,88,56,56,88,0,88,176]],pX := [[0],[0,88,143,55,120,120,55,143,55,0],[143,231,286,231,263,263,208,286,231,143,231,286,198,263,263,198,286,198,143]],pY := [[0],[0,88,176,88,120,120,88,176,88,0],[176,264,352,264,296,296,264,352,264,176,264,352,264,296,296,264,352,264,176]],mX := 143,mY := 176 },{ d := 47,rate := 46,bX := (-18),bY := (-18),free := [46,93],frozen := [],rX := [[368,184,368,552,608,608,552,368,184,0],[608,424,240,56,0,0,56,240,424,240]],rY := [[368,184,368,552,608,608,552,368,184,0],[608,424,240,56,0,0,56,240,424,240]],pX := [[0],[368,184,368,552,608,608,552,368,184,0],[976,792,976,1160,1216,1216,1160,976,792,608,792,976,1032,1032,976,792,608,424,240]],pY := [[0],[368,184,368,552,608,608,552,368,184,0],[976,792,976,1160,1216,1216,1160,976,792,608,792,976,1032,1032,976,792,608,424,240]],mX := 608,mY := 608 },{ d := 48,rate := 16,bX := (-18),bY := (-18),free := [47,95],frozen := [],rX := [[0,64,256,192,128,64,128,192,64,0],[256,128,64,128,192,128,64,0,64,256]],rY := [[0,64,256,192,256,448,384,192,64,0],[448,320,128,64,0,64,256,192,256,448]],pX := [[0],[0,64,256,192,128,64,128,192,64,0],[256,320,512,448,384,384,448,448,320,256,320,512,448,384,320,384,448,320,256]],pY := [[0],[0,64,256,192,256,448,384,192,64,0],[448,512,704,640,704,896,832,704,512,448,512,704,640,704,896,832,640,512,448]],mX := 256,mY := 448 },{ d := 49,rate := 42,bX := (-18),bY := (-18),free := [48,97],frozen := [],rX := [[0,168,336,432,386,386,432,336,168,0],[432,264,96,0,46,46,0,96,264,432]],rY := [[0,168,336,432,386,386,432,336,168,0],[432,264,96,0,46,46,0,96,264,432]],pX := [[0],[0,168,336,432,386,386,432,336,168,0],[432,600,768,864,818,818,864,768,600,432,600,768,864,818,818,864,768,600,432]],pY := [[0],[0,168,336,432,386,386,432,336,168,0],[432,600,768,864,818,818,864,768,600,432,600,768,864,818,818,864,768,600,432]],mX := 432,mY := 432 },{ d := 50,rate := 20,bX := (-18),bY := (-18),free := [49,99],frozen := [],rX := [[549,629,718,958,0,878,958,718,638,558],[400,320,80,0,80,80,0,80,320,409]],rY := [[549,634,723,963,0,5,963,723,643,563],[400,320,80,0,80,80,0,80,320,409]],pX := [[0],[549,629,718,958,0,878,958,718,638,558],[949,1029,1118,1358,1278,1278,1358,1278,1038,958,1038,1278,1367,1198,1287,1367,1127,1047,967]],pY := [[0],[549,634,723,963,0,5,963,723,643,563],[949,1034,1123,1363,1283,1043,1363,1283,1043,963,1043,1283,1372,1043,1283,1372,1132,1052,972]],mX := 958,mY := 963 }
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c2_ok_check : checkS1Any c2_n shared_phiL shared_wL c2_pins c2_sc c2_rows c2_cols c2_forbMs c2_bands c2_menus = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c2_ok_cap : decide (totalCap c2_n c2_sc shared_phiL c2_rows c2_cols c2_bands < c2_sc * (4 * ((c2_target : Int) + 1))) = true := by rfl

private def c3_n : Nat := 10
private def c3_target : Nat := 593378
private def c3_sc : Int := 1
private def c3_pins : List (Nat × Nat) := [(89,0)]
set_option maxRecDepth 200000 in
private def c3_rows : List Int := [0,500,788,1560,1040,3416,1136,3416,2648,4588,1292,8921,(-6618),4638,6279,5936,(-7170),9621,(-5790),11165,6159,4998,(-6066),14511,2958,3986,5245,10671,(-6618),15872,(-5790),9366,7363,3074,7153,16064,(-4517),4752,5849,15252,(-560),15628,176,11775,2593,5092,368,17492,3771,12209,1370,7941,0,13678,4588,14191,2510,2,0,15802,0,686,11699,9365,3446,15724,0,7315,2282,15993,0,17354,0,1876,12386,8482,4820,14683,0,17058,5245,2100,0,16776,2992,2308,1826,14879,0,94608,3934,9022,2510,2692,4178,21199,0,10843,12695,17038]
set_option maxRecDepth 200000 in
private def c3_cols : List Int := [0,36843,26453,20453,17829,17829,20453,26453,36843,52363,36843,23333,15456,11072,8984,8984,11072,15456,23333,36843,26453,15456,8984,5240,3648,3648,5240,8984,15456,26453,20453,11072,5240,2200,1000,1000,2200,5240,11072,20453,17829,8984,3648,1000,200,200,1000,3648,8984,17829,17829,8984,3648,1000,200,200,1000,3648,8984,17829,20453,11072,5240,2200,1000,1000,2200,5240,11072,20453,26453,15456,8984,5240,3648,3648,5240,8984,15456,26453,36843,23333,15456,11072,8984,8984,11072,15456,23339,36843,52363,36843,26453,20453,17829,17829,20453,26453,36843,52363]
set_option maxRecDepth 200000 in
private def c3_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,955071949234490496713849571074,0,0,0,0]
set_option maxRecDepth 200000 in
private def c3_menus : List (List (Nat × Nat)) := [
  [],[],[],[],[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(8,0)],[(9,0)],[(10,0)],[(11,0)],[(0,1),(12,0)],[(13,0)],[(1,1),(14,0)],[(15,0)],[(2,1),(16,0)],[(17,0)],[(3,1),(18,0)],[(19,0)],[(4,1),(20,0)],[(21,0)],[(5,1),(22,0)],[(23,0)],[(0,2),(6,1),(24,0)],[(25,0)],[(7,1),(26,0)],[(1,2),(27,0)],[(8,1),(28,0)],[(29,0)],[(2,2),(9,1),(30,0)],[(31,0)],[(10,1),(32,0)],[(3,2),(33,0)],[(11,1),(34,0)],[(35,0)],[(0,3),(4,2),(12,1),(36,0)],[(37,0)],[(13,1),(38,0)],[(5,2)],[(1,3),(14,1)],[],[(6,2),(15,1)],[],[(2,3),(16,1)],[(7,2)],[(17,1)],[],[(0,4),(3,3),(8,2),(18,1)],[],[(19,1)],[(9,2)],[(4,3),(20,1)],[(1,4)],[(10,2),(21,1)],[],[(5,3),(22,1)],[(11,2)],[(2,4),(23,1)],[],[(0,5),(6,3),(12,2),(24,1)],[],[(25,1)],[(3,4),(13,2)],[(7,3),(26,1)],[],[(1,5),(14,2),(27,1)],[],[(4,4),(8,3),(28,1)],[(15,2)],[(29,1)],[],[(0,6),(2,5),(9,3),(16,2),(30,1)],[(5,4)],[(31,1)],[(17,2)],[(10,3),(32,1)],[],[],[(1,6)],[(11,3),(34,1)],[(19,2)],[(35,1)],[(7,4)],[(0,7),(4,5),(12,3),(20,2),(36,1)],[],[(2,6),(37,1)],[(21,2)],[(8,4),(13,3),(38,1)]
]
set_option maxRecDepth 200000 in
private def c3_bands : List Band1 := [
  { d := 12,rate := 4,bX := (-72),bY := (-72),free := [11,23,35,47,59,71,83,95],frozen := [],rX := [[203,43,0,203,187,187,203,0,43,203],[1120,1104,1120,624,32,0,624,1120,1104,1120],[2357,2357,1994,890,90,0,853,1914,2357,2357],[4219,4219,2976,1264,0,96,1296,2976,4219,4219],[9155,7154,4514,1612,0,27,1580,4429,9107,9155],[7419,6331,4150,1750,6,0,1584,4096,6251,7419],[8955,8011,4960,1744,96,0,1456,4256,7019,8955],[4096,4080,4096,1680,0,64,1680,4096,4080,4096]],rY := [[123,43,0,123,107,107,123,0,43,123],[1152,1072,1152,640,32,0,624,1152,1072,1152],[2395,2395,2032,928,32,0,880,2022,2395,2395],[4251,4251,2992,1264,0,96,1296,2976,4251,4251],[9323,7270,4591,1744,87,0,1734,4557,7317,9323],[7339,6235,4134,1670,0,16,1504,3952,6171,7339],[8859,7051,4384,1744,96,0,1456,4144,6907,8859],[4032,3248,4032,1616,0,32,1616,4032,3248,4032]],pX := [[0],[203,43,0,203,187,187,203,0,43,203],[1323,1307,1323,1323,1307,1323,1323,1323,1323,1323,1323,1323,1323,1323,1307,1323,1323,1307,1323],[3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680,3680],[7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899,7899],[17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054,17054],[24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473,24473],[33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428,33428],[37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524,37524]],pY := [[0],[123,43,0,123,107,107,123,0,43,123],[1275,1195,1275,1275,1259,1275,1275,1275,1275,1275,1275,1275,1275,1275,1259,1275,1275,1195,1275],[3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670,3670],[7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921,7921],[17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244,17244],[24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583,24583],[33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442,33442],[37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474,37474]],mX := 37524,mY := 37474 },{ d := 13,rate := 12,bX := (-63),bY := (-63),free := [12,25,38,51,64,77,90],frozen := [],rX := [[0,2957,3877,3877,3877,3877,3877,3877,2957,0],[0,229,229,229,229,229,229,229,229,0],[0,230,230,230,182,182,230,230,230,0],[187,0,187,123,187,187,123,187,0,187],[0,397,397,397,373,373,397,397,397,0],[784,624,784,512,0,0,512,784,624,784],[0,270,270,270,214,214,270,270,270,0]],rY := [[0,2957,3877,3853,3877,3877,3853,3877,2957,0],[0,229,205,229,229,229,229,205,229,0],[0,230,230,230,182,182,230,230,230,0],[187,0,187,123,187,187,123,187,0,187],[0,398,374,398,374,374,398,374,398,0],[784,784,784,512,0,0,512,784,784,784],[0,269,213,269,213,213,269,213,269,0]],pX := [[0],[0,2957,3877,3877,3877,3877,3877,3877,2957,0],[0,2957,3877,4106,4106,4106,4106,4106,4106,4106,4106,4106,4106,4106,4106,4106,3877,2957,0],[0,2957,3877,4107,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4107,3877,2957,0],[187,3144,4064,4294,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4294,4064,3144,187],[187,3144,4064,4461,4691,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4691,4461,4064,3144,187],[971,3928,4848,5245,5475,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5704,5475,5245,4848,3928,971],[971,3928,4848,5245,5515,5745,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5745,5515,5245,4848,3928,971]],pY := [[0],[0,2957,3877,3853,3877,3877,3853,3877,2957,0],[0,2957,3877,4106,4082,4106,4106,4106,4106,4106,4106,4106,4106,4106,4082,4106,3877,2957,0],[0,2957,3877,4107,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4336,4107,3877,2957,0],[187,3144,4064,4294,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4523,4294,4064,3144,187],[187,3144,4064,4462,4692,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4921,4692,4462,4064,3144,187],[971,3928,4848,5246,5476,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5705,5476,5246,4848,3928,971],[971,3928,4848,5246,5515,5745,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5974,5745,5515,5246,4848,3928,971]],mX := 5962,mY := 5962 },{ d := 14,rate := 6,bX := (-63),bY := (-63),free := [13,27,41,55,69,83,97],frozen := [],rX := [[0,165,165,133,165,165,133,165,165,0],[336,336,32,336,160,160,336,0,304,336],[2699,2699,2240,1136,144,0,1088,2272,2699,2699],[928,896,928,560,0,0,560,928,928,928],[1984,1984,1813,832,0,0,832,1813,1984,1984],[912,0,336,912,864,864,912,864,864,912],[336,288,0,336,24,24,336,0,288,336]],rY := [[0,165,165,133,165,165,133,165,165,0],[352,320,0,352,176,176,352,0,320,352],[2720,2720,2272,1136,144,0,1088,2272,2720,2720],[928,656,928,560,0,0,560,928,656,928],[1984,1984,1813,832,0,0,832,1813,1984,1984],[48,0,0,48,0,0,48,0,0,48],[336,288,0,336,24,24,336,0,288,336]],pX := [[0],[0,165,165,133,165,165,133,165,165,0],[336,501,501,501,501,501,501,501,501,501,501,501,469,501,501,469,501,501,336],[3035,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3200,3035],[3963,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,4128,3963],[5947,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,6112,5947],[6859,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,7024,6859],[7195,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7360,7195]],pY := [[0],[0,165,165,133,165,165,133,165,165,0],[352,517,517,485,517,517,485,517,517,485,517,517,485,517,517,485,517,517,352],[3072,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3237,3072],[4000,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4165,4000],[5984,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,6149,5984],[6032,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6197,6032],[6368,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6533,6368]],mX := 7354,mY := 6527 },{ d := 15,rate := 8,bX := (-54),bY := (-54),free := [14,29,44,59,74],frozen := [89],rX := [[0,21,0,0,0,0,0,0,21,0],[1744,1723,1744,832,0,0,832,1744,1723,1744],[0,21,1722,2442,2858,3722,5034,6042,6064,6042],[2046,1950,1918,1897,1929,1897,1929,2001,0,2046],[24,45,13,32,0,13,45,13,45,24]],rY := [[0,22,0,0,0,0,0,0,22,0],[1744,1723,1744,832,0,0,832,1744,1723,1744],[0,1755,3456,4176,4592,5456,6768,7776,7797,7776],[85,53,32,0,10,0,10,32,53,85],[64,85,53,32,0,11,32,53,85,64]],pX := [[0],[0,21,0,0,0,0,0,0,21,0],[1744,1765,1744,1765,1744,1744,1744,1744,1765,1744,1765,1744,1744,1744,1744,1765,1744,1765,1744],[1744,1765,3466,4186,4602,5466,6778,7786,7808,7829,7808,7829,7808,7808,7808,7808,7829,7808,7829,7808,7808,7808,7808,7829,7808,7829,7808,7786],[3790,3811,5512,6232,6648,7512,8824,9832,9854,9875,9854,9875,9854,9854,9854,9854,9875,9854,9875,9854,9875,9854,9854,9875,9854,9875,9854,9875,9854,9854,9854,9854,9875,9854,9875,9854,9832],[3814,3835,5536,6256,6672,7536,8848,9856,9878,9899,9920,9899,9920,9899,9907,9920,9899,9920,9899,9920,9899,9920,9920,9907,9920,9899,9920,9899,9920,9920,9907,9920,9899,9920,9899,9920,9899,9907,9920,9899,9920,9899,9920,9899,9878,9856]],pY := [[0],[0,22,0,0,0,0,0,0,22,0],[1744,1766,1745,1766,1744,1744,1744,1744,1766,1745,1766,1744,1744,1744,1744,1766,1745,1766,1744],[1744,3499,5200,5920,6336,7200,8512,9520,9542,9563,9542,9563,9542,9541,9541,9542,9563,9542,9563,9542,9541,9541,9542,9563,9542,9563,9542,9520],[1829,3584,5285,6005,6421,7285,8597,9605,9627,9648,9627,9648,9627,9626,9626,9627,9648,9627,9648,9627,9648,9627,9627,9648,9627,9648,9627,9648,9627,9626,9626,9627,9648,9627,9648,9627,9605],[1893,3648,5349,6069,6485,7349,8661,9669,9691,9712,9733,9712,9733,9712,9711,9711,9712,9733,9712,9733,9712,9733,9712,9712,9733,9712,9733,9712,9733,9712,9712,9733,9712,9733,9712,9733,9712,9711,9711,9712,9733,9712,9733,9712,9691,9669]],mX := 9899,mY := 9712 },{ d := 16,rate := 8,bX := (-54),bY := (-54),free := [15,31,47,63,79,95],frozen := [],rX := [[251,256,256,0,256,256,0,256,256,251],[373,250,0,373,373,373,373,0,250,373],[0,0,0,0,0,0,0,0,0,0],[379,251,0,379,379,379,379,0,251,379],[4347,4347,3216,1408,0,3,1411,3202,4347,4347],[128,96,128,32,0,0,32,128,96,128]],rY := [[251,256,256,0,256,256,0,256,256,251],[256,251,0,256,256,256,256,0,251,256],[0,0,0,0,0,0,0,0,0,0],[251,251,0,251,251,251,251,0,251,251],[4378,4378,3216,1408,0,34,1442,3245,4378,4378],[128,96,128,32,0,0,32,128,96,128]],pX := [[0],[251,256,256,0,256,256,0,256,256,251],[624,629,629,624,629,629,629,629,629,629,629,629,629,629,629,624,629,629,624],[624,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,624],[1003,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1008,1003],[5350,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5355,5350],[5478,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5483,5478]],pY := [[0],[251,256,256,0,256,256,0,256,256,251],[507,512,512,507,512,512,512,512,512,512,512,512,512,512,512,507,512,512,507],[507,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,507],[758,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,758],[5136,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5141,5136],[5264,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5269,5264]],mX := 5483,mY := 5269 },{ d := 17,rate := 16,bX := (-45),bY := (-45),free := [16,33,50,67,84],frozen := [],rX := [[0,3085,4101,4101,4101,4101,4101,4101,3085,0],[0,397,389,397,397,397,397,389,397,0],[0,974,974,854,974,974,854,974,974,0],[120,120,13,0,120,120,0,13,120,120],[0,512,512,504,512,512,512,512,512,0]],rY := [[0,3085,4101,4109,4101,4101,4109,4101,3085,0],[0,398,390,390,398,398,390,390,398,0],[0,973,973,853,973,973,853,973,973,0],[112,112,5,0,112,112,0,5,112,112],[0,512,512,504,512,512,512,512,512,0]],pX := [[0],[0,3085,4101,4101,4101,4101,4101,4101,3085,0],[0,3085,4101,4498,4498,4498,4498,4498,4498,4498,4498,4498,4498,4498,4498,4498,4101,3085,0],[0,3085,4101,5075,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5472,5075,4101,3085,0],[120,3205,4221,5195,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5195,4221,3205,120],[120,3205,4221,5195,5707,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,5707,5195,4221,3205,120]],pY := [[0],[0,3085,4101,4109,4101,4101,4109,4101,3085,0],[0,3085,4101,4499,4507,4499,4499,4507,4507,4499,4507,4507,4499,4499,4507,4499,4101,3085,0],[0,3085,4101,5074,5472,5480,5480,5472,5480,5480,5480,5480,5480,5480,5480,5480,5480,5480,5480,5480,5472,5480,5480,5472,5074,4101,3085,0],[112,3197,4213,5186,5584,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5592,5584,5186,4213,3197,112],[112,3197,4213,5186,5698,6096,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6104,6096,5698,5186,4213,3197,112]],mX := 6088,mY := 6088 },{ d := 18,rate := 6,bX := (-45),bY := (-45),free := [17,35,53,71],frozen := [89],rX := [[571,379,0,326,198,198,326,267,379,491],[426,368,176,128,0,53,128,122,234,293],[1029,938,842,554,0,0,554,842,762,949],[421,277,144,48,0,0,48,96,192,288]],rY := [[571,379,0,395,267,267,395,0,379,560],[427,368,176,128,0,80,128,54,235,294],[960,901,842,554,0,0,554,842,901,949],[421,277,144,48,0,0,48,96,192,288]],pX := [[0],[571,379,0,326,198,198,326,267,379,491],[997,939,747,752,694,624,752,694,805,917,859,667,619,491,560,619,613,725,784],[2026,1968,1877,1781,1723,1653,1781,1839,1834,1946,1888,1797,1701,1643,1589,1701,1759,1754,1866,1808,1626,1568,1461,1509,1568,1626,1674,1733],[2447,2389,2298,2202,2144,2074,2202,2260,2255,2367,2309,2218,2122,2064,2010,2122,2180,2175,2287,2229,2085,1989,1931,1930,1989,2047,2095,2154,2096,1914,1856,1749,1797,1856,1914,1962,2021]],pY := [[0],[571,379,0,395,267,267,395,0,379,560],[998,939,747,822,763,694,822,763,806,987,928,736,689,561,640,689,614,795,854],[1958,1899,1840,1782,1723,1664,1782,1840,1899,1947,1888,1829,1771,1712,1723,1771,1829,1888,1936,1877,1696,1638,1541,1590,1638,1696,1755,1803],[2379,2320,2261,2203,2144,2085,2203,2261,2320,2368,2309,2250,2192,2133,2144,2192,2250,2309,2357,2298,2154,2059,2000,2011,2059,2117,2176,2224,2165,1984,1926,1829,1878,1926,1984,2043,2091]],mX := 1935,mY := 2005 },{ d := 19,rate := 18,bX := (-45),bY := (-45),free := [18,37,56,75,94],frozen := [],rX := [[0,2765,3541,3541,3541,3541,3541,3541,2765,0],[0,0,0,0,0,0,0,0,0,0],[0,653,653,613,653,653,613,653,653,0],[115,115,0,115,70,70,115,0,115,115],[0,205,141,205,133,133,205,141,205,0]],rY := [[0,2765,3541,3469,3541,3541,3469,3541,2765,0],[0,0,0,0,0,0,0,0,0,0],[0,654,654,614,654,654,614,654,654,0],[115,115,0,115,69,69,115,0,115,115],[0,205,205,205,133,133,205,205,205,0]],pX := [[0],[0,2765,3541,3541,3541,3541,3541,3541,2765,0],[0,2765,3541,3541,3541,3541,3541,3541,3541,3541,3541,3541,3541,3541,3541,3541,3541,2765,0],[0,2765,3541,4194,4194,4194,4194,4194,4194,4194,4194,4194,4194,4194,4194,4194,4194,4194,4194,4194,4194,4194,4194,4194,4194,3541,2765,0],[115,2880,3656,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,4309,3656,2880,115],[115,2880,3656,4309,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4514,4309,3656,2880,115]],pY := [[0],[0,2765,3541,3469,3541,3541,3469,3541,2765,0],[0,2765,3541,3541,3541,3541,3541,3541,3541,3541,3541,3541,3541,3541,3541,3541,3541,2765,0],[0,2765,3541,4195,4195,4195,4195,4195,4195,4195,4195,4195,4195,4195,4195,4195,4195,4195,4195,4195,4195,4195,4195,4195,4195,3541,2765,0],[115,2880,3656,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,3656,2880,115],[115,2880,3656,4310,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4515,4310,3656,2880,115]],mX := 4496,mY := 4497 },{ d := 20,rate := 8,bX := (-45),bY := (-45),free := [19,39,59,79,99],frozen := [],rX := [[526,410,0,240,6,17,240,0,412,526],[1194,1083,848,0,680,685,908,851,1086,1200],[515,404,169,228,0,6,228,172,401,520],[362,256,128,64,0,0,64,144,258,367],[3451,3387,2736,1296,80,0,1216,2736,3387,3456]],rY := [[543,373,16,256,0,0,256,16,373,543],[537,442,208,250,0,158,250,242,445,542],[476,353,146,161,0,97,161,180,306,481],[379,256,128,64,0,0,64,134,259,384],[3291,3227,2656,1296,80,0,1056,2576,3227,3296]],pX := [[0],[526,410,0,240,6,17,240,0,412,526],[1720,1609,1493,1434,1323,1211,1434,1377,1612,1726,1610,1374,1440,1206,1326,1440,1498,1612,1726],[2235,2124,2013,1949,1838,1727,1949,1892,2127,2241,2130,2014,1955,1844,1841,1955,2013,2132,2246,2130,1895,1960,1727,1846,1960,2018,2132,2246],[2597,2491,2380,2311,2235,2235,2311,2379,2493,2603,2497,2386,2317,2241,2241,2317,2385,2499,2608,2502,2386,2322,2246,2246,2322,2390,2504,2613,2502,2374,2327,2246,2246,2327,2390,2504,2613],[6048,5984,5878,5767,5698,5686,5762,5830,5984,6054,5990,5884,5773,5704,5698,5768,5880,5990,6059,5995,5889,5773,5709,5704,5773,5886,5995,6064,6000,5889,5778,5714,5709,5778,5891,6000,6069,6000,5830,5783,5702,5714,5783,5891,6000,6069]],pY := [[0],[543,373,16,256,0,0,256,16,373,543],[1080,985,815,793,698,701,793,785,988,1085,985,751,798,543,701,798,818,988,1085],[1556,1461,1338,1269,1174,1177,1269,1261,1464,1561,1466,1338,1274,1179,1182,1274,1294,1469,1566,1466,1232,1279,1085,1182,1279,1299,1469,1566],[1935,1840,1717,1648,1556,1556,1648,1690,1843,1940,1845,1722,1653,1561,1561,1653,1723,1848,1945,1850,1722,1658,1566,1566,1658,1728,1853,1950,1850,1694,1663,1566,1566,1663,1728,1853,1950],[5226,5162,5067,4944,4875,4847,4939,4981,5162,5231,5167,5072,4949,4880,4875,4944,5070,5167,5236,5172,5077,4949,4885,4880,4950,5075,5172,5241,5177,5077,4954,4890,4885,4955,5080,5177,5246,5177,4990,4959,4862,4890,4959,5080,5177,5246]],mX := 5701,mY := 4878 },{ d := 21,rate := 12,bX := (-36),bY := (-36),free := [20,41,62,83],frozen := [],rX := [[208,208,208,0,240,240,0,208,208,208],[32,32,32,0,0,0,0,0,32,32],[320,320,112,288,0,0,288,112,320,320],[624,384,192,48,0,48,192,336,480,624]],rY := [[208,229,229,0,240,240,0,229,229,208],[11,11,0,0,0,0,0,0,11,11],[320,320,112,288,0,0,288,112,320,320],[720,432,192,48,0,48,192,432,576,720]],pX := [[0],[208,208,208,0,240,240,0,208,208,208],[240,240,240,240,272,272,272,272,240,240,240,240,272,272,272,240,240,240,240],[560,560,560,560,592,592,592,592,592,560,560,560,592,592,592,592,592,560,560,560,592,592,592,592,560,560,560,560],[1184,1184,1184,1184,1216,1216,1216,1216,1216,1184,1184,1184,1216,1216,1216,1216,1216,1216,1184,1184,1216,1216,1216,1216,1216,1216,1184,1184,1184,1216,1216,1216,1216,1184,1184,1184,1184]],pY := [[0],[208,229,229,0,240,240,0,229,229,208],[219,240,240,240,251,251,251,240,240,240,240,240,251,251,251,240,240,240,219],[539,560,560,560,571,571,571,571,560,560,560,560,571,571,571,571,560,560,560,560,571,571,571,571,560,560,560,539],[1259,1280,1280,1280,1291,1291,1291,1291,1280,1280,1280,1280,1291,1291,1291,1291,1291,1280,1280,1280,1291,1291,1291,1291,1291,1280,1280,1280,1280,1291,1291,1291,1291,1280,1280,1280,1259]],mX := 1184,mY := 1280 },{ d := 22,rate := 10,bX := (-36),bY := (-36),free := [21,43,65,87],frozen := [],rX := [[0,133,133,37,133,133,37,133,133,0],[496,496,496,496,80,0,496,496,496,496],[1643,1643,1632,976,0,0,976,1632,1643,1643],[1248,1248,1248,720,80,0,640,1248,1219,1248]],rY := [[0,134,134,38,134,134,38,134,134,0],[496,496,496,496,80,0,496,496,496,496],[1643,1643,1632,976,0,0,784,1632,1643,1643],[1248,1248,1248,720,80,0,640,1248,1208,1248]],pX := [[0],[0,133,133,37,133,133,37,133,133,0],[496,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,496],[2139,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2272,2139],[3387,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3520,3387]],pY := [[0],[0,134,134,38,134,134,38,134,134,0],[496,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,496],[2139,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2273,2139],[3387,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3521,3387]],mX := 3520,mY := 3521 },{ d := 23,rate := 22,bX := (-36),bY := (-36),free := [22,45,68,91],frozen := [],rX := [[0,2829,3653,3597,3653,3653,3597,3653,2829,0],[40,40,40,0,40,40,0,40,40,40],[0,717,717,661,717,717,661,717,717,0],[115,27,0,88,115,115,88,0,27,115]],rY := [[0,2829,3653,3653,3653,3653,3653,3653,2829,0],[40,40,40,0,40,40,0,40,40,40],[0,717,717,661,717,717,661,717,717,0],[77,26,0,50,77,77,50,0,26,77]],pX := [[0],[0,2829,3653,3597,3653,3653,3597,3653,2829,0],[40,2869,3693,3693,3693,3693,3693,3693,3693,3693,3693,3693,3693,3693,3693,3693,3693,2869,40],[40,2869,3693,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,3693,2869,40],[155,2984,3808,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,4525,3808,2984,155]],pY := [[0],[0,2829,3653,3653,3653,3653,3653,3653,2829,0],[40,2869,3693,3693,3693,3693,3693,3693,3693,3693,3693,3693,3693,3693,3693,3693,3693,2869,40],[40,2869,3693,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,4410,3693,2869,40],[117,2946,3770,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,4487,3770,2946,117]],mX := 4525,mY := 4487 },{ d := 24,rate := 8,bX := (-36),bY := (-36),free := [23,47,71,95],frozen := [],rX := [[128,96,128,64,0,32,64,128,96,128],[96,128,64,0,32,0,32,64,128,96],[64,0,32,0,32,0,32,0,32,64],[32,0,32,0,32,32,0,32,0,32]],rY := [[96,64,96,48,0,32,64,96,64,96],[64,96,48,0,32,0,32,64,96,64],[96,48,0,32,0,32,64,96,64,96],[64,32,64,32,0,32,32,64,32,64]],pX := [[0],[128,96,128,64,0,32,64,128,96,128],[224,256,224,256,192,128,160,224,256,224,256,224,160,160,192,256,224,256,224],[288,320,288,320,256,288,256,288,320,288,320,288,320,256,288,320,288,320,288,320,288,288,256,288,320,288,320,288],[320,352,320,352,320,352,352,352,352,320,352,320,352,352,352,352,352,352,320,352,352,352,352,352,352,320,352,320,352,352,352,352,320,352,320,352,320]],pY := [[0],[96,64,96,48,0,32,64,96,64,96],[160,192,160,192,144,96,128,160,192,160,192,160,112,128,160,192,160,192,160],[256,288,256,288,240,192,224,256,288,256,288,256,288,240,256,288,256,288,256,288,256,256,288,256,288,256,288,256],[320,352,320,352,320,352,320,320,352,320,352,320,352,320,352,352,320,352,320,352,320,352,352,320,352,320,352,320,352,352,320,352,320,352,320,352,320]],mX := 320,mY := 320 },{ d := 25,rate := 20,bX := (-36),bY := (-36),free := [24,49,74,99],frozen := [],rX := [[0,525,528,525,536,533,530,528,525,0],[480,483,480,0,475,472,0,480,478,480],[419,421,352,349,13,0,336,352,421,419],[482,480,240,80,0,80,160,240,480,477]],rY := [[0,525,530,525,533,533,525,530,525,0],[896,899,896,416,0,891,416,896,894,896],[376,382,310,347,11,0,347,310,382,379],[642,640,320,80,0,80,320,400,640,637]],pX := [[0],[0,525,528,525,536,533,530,528,525,0],[480,1005,1008,1011,1016,1019,1016,1013,1011,1008,1006,1016,1014,1016,1013,1010,1008,1005,480],[899,1424,1427,1430,1435,1438,1440,1437,1434,1432,1429,1435,1437,1440,1438,1435,1432,1430,1427,1437,1435,1437,1435,1432,1429,1427,1424,899],[1381,1906,1909,1912,1917,1920,1922,1920,1917,1914,1912,1917,1919,1922,1920,1918,1915,1912,1910,1919,1917,1920,1918,1915,1912,1910,1907,1917,1915,1917,1915,1912,1909,1907,1904,1901,1376]],pY := [[0],[0,525,530,525,533,533,525,530,525,0],[896,1421,1426,1429,1429,1432,1432,1429,1429,1426,1424,1429,1429,1429,1429,1424,1426,1421,896],[1272,1797,1803,1808,1811,1811,1814,1814,1811,1811,1808,1811,1811,1814,1814,1811,1811,1808,1806,1811,1811,1811,1811,1808,1808,1805,1800,1275],[1914,2439,2445,2450,2453,2453,2456,2456,2454,2453,2451,2453,2453,2456,2456,2454,2453,2451,2448,2453,2453,2454,2454,2451,2451,2448,2446,2451,2451,2451,2451,2448,2448,2445,2442,2437,1912]],mX := 1910,mY := 2448 },{ d := 26,rate := 12,bX := (-27),bY := (-27),free := [25,51,77],frozen := [],rX := [[96,96,48,48,0,0,48,48,96,96],[96,48,48,0,0,0,0,48,48,96],[240,192,192,96,0,0,96,192,192,240]],rY := [[96,96,48,48,0,0,48,48,96,96],[96,48,48,0,0,0,0,48,48,96],[240,192,192,96,0,0,96,192,192,240]],pX := [[0],[96,96,48,48,0,0,48,48,96,96],[192,192,144,144,96,96,144,144,192,192,192,144,144,96,96,144,144,192,192],[432,432,384,384,336,336,384,384,432,432,432,384,384,336,336,384,384,432,432,432,384,384,336,336,384,384,432,432]],pY := [[0],[96,96,48,48,0,0,48,48,96,96],[192,192,144,144,96,96,144,144,192,192,192,144,144,96,96,144,144,192,192],[432,432,384,384,336,336,384,384,432,432,432,384,384,336,336,384,384,432,432,432,384,384,336,336,384,384,432,432]],mX := 324,mY := 324 },{ d := 27,rate := 18,bX := (-27),bY := (-27),free := [26,53,80],frozen := [],rX := [[266,272,192,0,112,112,0,192,272,266],[101,0,106,26,21,21,26,106,176,181],[267,272,192,0,112,118,0,192,272,267]],rY := [[267,272,192,0,112,118,0,192,272,267],[149,155,85,5,0,0,5,85,155,160],[266,272,192,0,112,117,0,192,272,266]],pX := [[0],[266,272,192,0,112,112,0,192,272,266],[367,373,372,378,298,293,293,372,442,448,453,373,293,293,298,378,448,453,447],[634,640,645,645,650,570,565,639,709,715,720,725,645,565,566,645,715,720,725,720,640,566,571,650,720,725,720,714]],pY := [[0],[267,272,192,0,112,118,0,192,272,267],[416,422,427,357,277,272,273,352,422,427,432,352,272,273,278,357,427,432,427],[682,688,694,699,629,549,544,618,688,694,699,704,624,544,545,624,694,699,704,699,619,545,550,629,699,704,699,693]],mX := 548,mY := 527 },{ d := 28,rate := 12,bX := (-27),bY := (-27),free := [27,55,83],frozen := [],rX := [[672,384,192,96,0,0,96,224,416,672],[672,576,288,96,0,0,96,288,544,672],[672,384,192,96,0,0,96,224,416,672]],rY := [[672,432,240,96,0,0,96,240,432,672],[672,528,288,96,0,0,96,288,528,672],[672,432,240,96,0,0,96,240,432,672]],pX := [[0],[672,384,192,96,0,0,96,224,416,672],[1344,1248,960,768,672,672,768,960,1216,1344,1248,960,768,672,672,768,960,1216,1344],[2016,1920,1632,1440,1344,1344,1440,1632,1888,2016,1920,1632,1440,1344,1344,1440,1632,1888,2016,1920,1632,1440,1344,1344,1440,1632,1888,2016]],pY := [[0],[672,432,240,96,0,0,96,240,432,672],[1344,1200,960,768,672,672,768,960,1200,1344,1200,960,768,672,672,768,960,1200,1344],[2016,1872,1632,1440,1344,1344,1440,1632,1872,2016,1872,1632,1440,1344,1344,1440,1632,1872,2016,1872,1632,1440,1344,1344,1440,1632,1872,2016]],mX := 1332,mY := 1332 },{ d := 29,rate := 28,bX := (-27),bY := (-27),free := [28,57,86],frozen := [],rX := [[0,2957,3877,3853,3877,3877,3853,3877,2957,0],[0,1357,1357,1357,1357,1357,1357,1357,1357,0],[0,845,845,845,845,845,845,845,845,0]],rY := [[0,2958,3878,3878,3878,3878,3878,3878,2958,0],[0,1357,1357,1357,1357,1357,1357,1357,1357,0],[0,845,845,845,845,845,757,845,845,0]],pX := [[0],[0,2957,3877,3853,3877,3877,3853,3877,2957,0],[0,2957,4314,5234,5234,5234,5234,5234,5234,5234,5234,5234,5234,5234,5234,5234,4314,2957,0],[0,2957,4314,5234,6079,6079,6079,6079,6079,6079,6079,6079,6079,6079,6079,6079,6079,6079,6079,6079,6079,6079,6079,6079,5234,4314,2957,0]],pY := [[0],[0,2958,3878,3878,3878,3878,3878,3878,2958,0],[0,2958,4315,5235,5235,5235,5235,5235,5235,5235,5235,5235,5235,5235,5235,5235,4315,2958,0],[0,2958,4315,5235,6080,6080,6080,6080,6080,6080,6080,6080,6080,6080,6080,6080,6080,6080,6080,6080,6080,6080,6080,6080,5235,4315,2958,0]],mX := 6051,mY := 6052 },{ d := 30,rate := 8,bX := (-27),bY := (-27),free := [29,59],frozen := [89],rX := [[640,384,192,64,0,0,64,192,384,635],[640,384,192,64,0,0,64,192,384,635]],rY := [[640,384,192,64,0,0,64,192,384,635],[640,384,192,64,0,0,64,192,384,635]],pX := [[0],[640,384,192,64,0,0,64,192,384,635],[1280,1024,832,704,640,640,704,832,1024,1275,1019,827,699,635,635,699,827,1019,1270]],pY := [[0],[640,384,192,64,0,0,64,192,384,635],[1280,1024,832,704,640,640,704,832,1024,1275,1019,827,699,635,635,699,827,1019,1270]],mX := 627,mY := 627 },{ d := 31,rate := 30,bX := (-27),bY := (-27),free := [30,61,92],frozen := [],rX := [[0,2765,3541,3469,3541,3541,3469,3541,2765,0],[0,1165,1165,1069,1165,1165,1165,1165,1165,0],[0,653,653,653,653,653,653,653,653,0]],rY := [[0,2766,3542,3542,3542,3542,3542,3542,2766,0],[0,1165,1165,1069,1165,1165,1069,1165,1165,0],[0,653,653,613,653,653,613,653,653,0]],pX := [[0],[0,2765,3541,3469,3541,3541,3469,3541,2765,0],[0,2765,3930,4706,4706,4706,4706,4706,4706,4706,4706,4706,4706,4706,4706,4706,3930,2765,0],[0,2765,3930,4706,5359,5359,5359,5359,5359,5359,5359,5359,5359,5359,5359,5359,5359,5359,5359,5359,5359,5359,5359,5359,4706,3930,2765,0]],pY := [[0],[0,2766,3542,3542,3542,3542,3542,3542,2766,0],[0,2766,3931,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,3931,2766,0],[0,2766,3931,4707,5360,5360,5360,5360,5360,5360,5360,5360,5360,5360,5360,5360,5360,5360,5360,5360,5360,5360,5360,5360,4707,3931,2766,0]],mX := 5329,mY := 5330 },{ d := 32,rate := 16,bX := (-27),bY := (-27),free := [31,63,95],frozen := [],rX := [[384,256,128,128,0,0,128,128,256,384],[384,256,128,128,0,0,128,128,256,384],[384,256,256,128,0,0,128,256,256,384]],rY := [[384,256,128,128,0,0,128,128,256,384],[384,256,128,128,0,0,128,128,256,384],[384,256,256,128,0,0,128,256,256,384]],pX := [[0],[384,256,128,128,0,0,128,128,256,384],[768,640,512,512,384,384,512,512,640,768,640,512,512,384,384,512,512,640,768],[1152,1024,1024,896,768,768,896,1024,1024,1152,1024,1024,896,768,768,896,1024,1024,1152,1024,1024,896,768,768,896,1024,1024,1152]],pY := [[0],[384,256,128,128,0,0,128,128,256,384],[768,640,512,512,384,384,512,512,640,768,640,512,512,384,384,512,512,640,768],[1152,1024,1024,896,768,768,896,1024,1024,1152,1024,1024,896,768,768,896,1024,1024,1152,1024,1024,896,768,768,896,1024,1024,1152]],mX := 752,mY := 752 },{ d := 33,rate := 20,bX := (-27),bY := (-27),free := [32,65,98],frozen := [],rX := [[624,464,352,0,96,96,0,101,464,624],[624,464,352,0,96,96,0,352,464,624],[800,704,544,432,0,0,432,544,704,800]],rY := [[624,464,352,0,96,96,0,101,464,624],[624,464,352,0,96,96,192,352,464,624],[800,704,544,432,0,0,432,544,704,800]],pX := [[0],[624,464,352,0,96,96,0,101,464,624],[1248,1088,976,816,720,720,624,976,1088,1248,1088,976,624,720,720,816,976,1088,1248],[2048,1952,1792,1680,1520,1520,1680,1792,1952,2048,1952,1792,1680,1520,1520,1680,1792,1952,2048,1952,1792,1680,1520,1520,1680,1792,1952,2048]],pY := [[0],[624,464,352,0,96,96,0,101,464,624],[1248,1088,976,816,720,720,816,976,1088,1248,1088,976,624,720,720,816,976,1088,1248],[2048,1952,1792,1680,1520,1520,1680,1792,1952,2048,1952,1792,1680,1520,1520,1680,1792,1952,2048,1952,1792,1680,1520,1520,1680,1792,1952,2048]],mX := 1500,mY := 1500 },{ d := 34,rate := 16,bX := (-18),bY := (-18),free := [33,67],frozen := [],rX := [[0,64,128,192,184,184,192,128,64,0],[192,128,64,0,8,8,0,64,128,192]],rY := [[0,64,136,200,184,184,200,136,64,0],[200,128,64,0,16,16,0,64,128,200]],pX := [[0],[0,64,128,192,184,184,192,128,64,0],[192,256,320,384,376,376,384,320,256,192,256,320,384,376,376,384,320,256,192]],pY := [[0],[0,64,136,200,184,184,200,136,64,0],[200,264,336,400,384,384,400,336,264,200,264,336,400,384,384,400,336,264,200]],mX := 192,mY := 200 },{ d := 35,rate := 24,bX := (-18),bY := (-18),free := [34,69],frozen := [],rX := [[0,96,384,480,603,603,480,384,96,0],[603,315,219,96,0,0,96,219,315,603]],rY := [[0,96,384,480,602,602,480,384,96,0],[602,314,218,96,0,0,96,218,314,602]],pX := [[0],[0,96,384,480,603,603,480,384,96,0],[603,699,987,1083,1206,1206,1083,987,699,603,699,987,1083,1206,1206,1083,987,699,603]],pY := [[0],[0,96,384,480,602,602,480,384,96,0],[602,698,986,1082,1204,1204,1082,986,698,602,698,986,1082,1204,1204,1082,986,698,602]],mX := 603,mY := 602 },{ d := 36,rate := 12,bX := (-18),bY := (-18),free := [35,71],frozen := [],rX := [[0,48,192,144,96,133,181,325,181,133],[192,48,0,48,192,229,181,133,181,325]],rY := [[0,48,192,144,192,144,192,325,181,133],[192,48,0,48,181,133,181,133,181,325]],pX := [[0],[0,48,192,144,96,133,181,325,181,133],[192,240,384,336,288,325,384,517,373,325,373,517,554,506,458,506,650,506,458]],pY := [[0],[0,48,192,144,192,144,192,325,181,133],[192,240,384,336,384,336,384,517,373,325,373,517,469,517,469,517,650,506,458]],mX := 325,mY := 325 },{ d := 37,rate := 36,bX := (-18),bY := (-18),free := [36,73],frozen := [],rX := [[576,432,576,720,792,864,720,576,144,0],[864,432,288,144,0,72,144,288,432,288]],rY := [[0,4405,4549,4693,4837,4837,4693,4549,4117,3973],[864,432,288,144,0,0,144,288,432,576]],pX := [[0],[576,432,576,720,792,864,720,576,144,0],[1440,1296,1440,1584,1656,1728,1584,1440,1008,864,1008,1152,1224,1296,1152,1008,864,432,288]],pY := [[0],[0,4405,4549,4693,4837,4837,4693,4549,4117,3973],[864,5269,5413,5557,5701,5701,5557,5413,4981,4837,4981,5125,5269,5413,5413,5269,5125,4693,4549]],mX := 864,mY := 4837 },{ d := 38,rate := 18,bX := (-18),bY := (-18),free := [37,75],frozen := [],rX := [[0,72,144,112,51,51,112,144,72,0],[144,72,0,32,93,93,32,0,72,144]],rY := [[0,72,144,112,51,51,112,144,72,0],[144,72,0,32,93,93,32,0,72,144]],pX := [[0],[0,72,144,112,51,51,112,144,72,0],[144,216,288,256,195,195,256,288,216,144,216,288,256,195,195,256,288,216,144]],pY := [[0],[0,72,144,112,51,51,112,144,72,0],[144,216,288,256,195,195,256,288,216,144,216,288,256,195,195,256,288,216,144]],mX := 144,mY := 144 },{ d := 39,rate := 24,bX := (-18),bY := (-18),free := [38,77],frozen := [],rX := [[0,96,192,288,576,576,288,192,96,0],[576,480,384,96,0,0,96,384,480,576]],rY := [[0,96,192,288,576,576,288,192,96,0],[576,480,384,96,0,0,96,384,480,576]],pX := [[0],[0,96,192,288,576,576,288,192,96,0],[576,672,768,864,1152,1152,1056,960,672,576,672,960,1056,1152,1152,864,768,672,576]],pY := [[0],[0,96,192,288,576,576,288,192,96,0],[576,672,768,864,1152,1152,1056,960,672,576,672,960,1056,1152,1152,864,768,672,576]],mX := 576,mY := 576 },{ d := 40,rate := 16,bX := (-18),bY := (-18),free := [39,79],frozen := [],rX := [[1647,1708,1772,1580,5,0,673,1770,1706,1642],[130,66,2,66,258,256,64,0,64,125]],rY := [[1778,1823,1887,804,159,0,804,1853,1820,1773],[114,67,34,98,290,256,64,0,64,109]],pX := [[0],[1647,1708,1772,1580,5,0,673,1770,1706,1642],[1777,1838,1902,1838,1905,1966,2030,2028,1836,1772,1836,2028,2026,1962,1898,1834,1895,1831,1767]],pY := [[0],[1778,1823,1887,804,159,0,804,1853,1820,1773],[1892,1937,2001,1954,2068,2113,2177,2143,1951,1887,1951,2143,2110,2076,2029,1917,1962,1929,1882]],mX := 1772,mY := 1887 },{ d := 41,rate := 40,bX := (-18),bY := (-18),free := [40,81],frozen := [],rX := [[640,480,640,800,952,960,800,640,160,0],[960,480,320,160,0,8,160,320,480,320]],rY := [[640,480,640,800,960,960,800,640,160,0],[960,480,320,160,0,0,160,320,480,320]],pX := [[0],[640,480,640,800,952,960,800,640,160,0],[1600,1440,1600,1760,1912,1920,1760,1600,1120,960,1120,1280,1432,1440,1280,1120,960,480,320]],pY := [[0],[640,480,640,800,960,960,800,640,160,0],[1600,1440,1600,1760,1920,1920,1760,1600,1120,960,1120,1280,1440,1440,1280,1120,960,480,320]],mX := 960,mY := 960 },{ d := 42,rate := 12,bX := (-18),bY := (-18),free := [41,83],frozen := [],rX := [[0,48,192,192,240,384,240,192,48,0],[384,240,192,48,0,48,192,192,240,384]],rY := [[0,48,192,192,240,384,240,192,48,0],[384,240,192,48,0,48,192,192,240,384]],pX := [[0],[0,48,192,192,240,384,240,192,48,0],[384,432,576,576,624,768,624,576,432,384,432,576,576,624,768,624,576,432,384]],pY := [[0],[0,48,192,192,240,384,240,192,48,0],[384,432,576,576,624,768,624,576,432,384,432,576,576,624,768,624,576,432,384]],mX := 384,mY := 384 },{ d := 43,rate := 42,bX := (-18),bY := (-18),free := [42,85],frozen := [],rX := [[336,168,336,504,624,624,504,336,168,0],[624,456,288,120,0,0,120,288,456,288]],rY := [[336,168,336,504,624,624,504,336,168,0],[624,456,288,120,0,0,120,288,456,288]],pX := [[0],[336,168,336,504,624,624,504,336,168,0],[960,792,960,1128,1248,1248,1128,960,792,624,792,960,1080,1080,960,792,624,456,288]],pY := [[0],[336,168,336,504,624,624,504,336,168,0],[960,792,960,1128,1248,1248,1128,960,792,624,792,960,1080,1080,960,792,624,456,288]],mX := 624,mY := 624 },{ d := 44,rate := 20,bX := (-18),bY := (-18),free := [43,87],frozen := [],rX := [[0,80,0,80,160,240,80,0,80,0],[240,160,240,80,0,80,160,240,160,240]],rY := [[0,80,0,80,160,240,80,0,80,0],[240,160,240,80,0,80,160,240,160,240]],pX := [[0],[0,80,0,80,160,240,80,0,80,0],[240,320,240,320,400,480,400,480,320,240,320,400,480,400,480,320,240,320,240]],pY := [[0],[0,80,0,80,160,240,80,0,80,0],[240,320,240,320,400,480,400,480,320,240,320,400,480,400,480,320,240,320,240]],mX := 240,mY := 240 },{ d := 45,rate := 24,bX := (-18),bY := (-18),free := [44],frozen := [89],rX := [[7776,6144,4704,3456,2400,1536,864,384,96,0]],rY := [[7776,6144,4704,3456,2400,1536,864,384,96,0]],pX := [[0],[7776,6144,4704,3456,2400,1536,864,384,96,0]],pY := [[0],[7776,6144,4704,3456,2400,1536,864,384,96,0]],mX := 0,mY := 0 },{ d := 46,rate := 22,bX := (-18),bY := (-18),free := [45,91],frozen := [],rX := [[0,88,152,64,123,123,64,152,88,0],[152,64,0,88,29,29,88,0,64,152]],rY := [[0,88,152,64,123,123,64,152,88,0],[152,64,0,88,29,29,88,0,64,152]],pX := [[0],[0,88,152,64,123,123,64,152,88,0],[152,240,304,216,275,275,216,304,240,152,240,304,216,275,275,216,304,240,152]],pY := [[0],[0,88,152,64,123,123,64,152,88,0],[152,240,304,216,275,275,216,304,240,152,240,304,216,275,275,216,304,240,152]],mX := 152,mY := 152 },{ d := 47,rate := 46,bX := (-18),bY := (-18),free := [46,93],frozen := [],rX := [[368,184,368,552,608,608,552,368,184,0],[608,424,240,56,0,0,56,240,424,240]],rY := [[368,184,368,552,608,608,552,368,184,0],[608,424,240,56,0,0,56,240,424,240]],pX := [[0],[368,184,368,552,608,608,552,368,184,0],[976,792,976,1160,1216,1216,1160,976,792,608,792,976,1032,1032,976,792,608,424,240]],pY := [[0],[368,184,368,552,608,608,552,368,184,0],[976,792,976,1160,1216,1216,1160,976,792,608,792,976,1032,1032,976,792,608,424,240]],mX := 608,mY := 608 },{ d := 48,rate := 16,bX := (-18),bY := (-18),free := [47,95],frozen := [],rX := [[448,256,192,128,64,0,64,192,256,448],[0,64,256,320,448,384,320,256,64,0]],rY := [[448,256,192,128,64,0,64,192,256,448],[0,64,256,320,448,384,320,256,64,0]],pX := [[0],[448,256,192,128,64,0,64,192,256,448],[448,512,704,768,896,832,768,704,512,448,512,704,768,896,832,768,704,512,448]],pY := [[0],[448,256,192,128,64,0,64,192,256,448],[448,512,704,768,896,832,768,704,512,448,512,704,768,896,832,768,704,512,448]],mX := 448,mY := 448 },{ d := 49,rate := 42,bX := (-18),bY := (-18),free := [48,97],frozen := [],rX := [[0,269,437,533,477,477,533,437,269,101],[432,264,96,0,56,56,0,96,264,432]],rY := [[0,168,336,432,376,376,432,336,168,0],[432,264,96,0,56,56,0,96,264,432]],pX := [[0],[0,269,437,533,477,477,533,437,269,101],[432,701,869,965,909,909,965,869,701,533,701,869,965,909,909,965,869,701,533]],pY := [[0],[0,168,336,432,376,376,432,336,168,0],[432,600,768,864,808,808,864,768,600,432,600,768,864,808,808,864,768,600,432]],mX := 533,mY := 432 },{ d := 50,rate := 20,bX := (-18),bY := (-18),free := [49,99],frozen := [],rX := [[571,651,731,971,0,3,971,731,651,571],[400,320,80,0,80,80,0,80,320,400]],rY := [[571,651,731,971,891,0,971,731,651,571],[400,320,80,0,80,80,0,80,320,400]],pX := [[0],[571,651,731,971,0,3,971,731,651,571],[971,1051,1131,1371,1291,1051,1371,1291,1051,971,1051,1291,1371,1051,1291,1371,1131,1051,971]],pY := [[0],[571,651,731,971,891,0,971,731,651,571],[971,1051,1131,1371,1291,1211,1371,1291,1051,971,1051,1291,1371,1291,1291,1371,1131,1051,971]],mX := 971,mY := 971 }
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c3_ok_check : checkS1Any c3_n shared_phiL shared_wL c3_pins c3_sc c3_rows c3_cols c3_forbMs c3_bands c3_menus = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c3_ok_cap : decide (totalCap c3_n c3_sc shared_phiL c3_rows c3_cols c3_bands < c3_sc * (4 * ((c3_target : Int) + 1))) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem hphi_n : ∀ d, d ∈ Icc 1 (10 * 10 / 2) → nthD shared_phiL d 0 = (d.totient : Int) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem hw_n : ∀ i : Fin (10 * 10), nthD shared_wL i.val 0 = (W (10 * 10) (i.val + 1) : Int) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem c0_mask : ∀ s : Fin 10 × Fin 10,
    s.1.val ≤ s.2.val → s.2.val < 5 → (s.1.val ≠ 0 ∨ s.2.val ≠ 0) →
    (nthD c0_forbMs 89 0).testBit (10 * s.1.val + s.2.val) = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem c1_mask : ∀ s : Fin 10 × Fin 10,
    isCornerOrAdjB 10 s = false →
    (nthD c1_forbMs 83 0).testBit (10 * s.1.val + s.2.val) = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem c2_mask : ∀ s : Fin 10 × Fin 10,
    isCornerOrAdjB 10 s = false →
    (nthD c2_forbMs 59 0).testBit (10 * s.1.val + s.2.val) = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem c3_mask : ∀ s : Fin 10 × Fin 10,
    isCornerOrAdjB 10 s = false →
    (nthD c3_forbMs 95 0).testBit (10 * s.1.val + s.2.val) = false := by decide +kernel

set_option maxRecDepth 200000 in
private theorem bound_not_corner_89 (q0 : Fin (10*10) ≃ Fin 10 × Fin 10)
    (hnc : ¬(((q0 ⟨89, by decide⟩).1.val = 0 ∨ (q0 ⟨89, by decide⟩).1.val = 9) ∧
             ((q0 ⟨89, by decide⟩).2.val = 0 ∨ (q0 ⟨89, by decide⟩).2.val = 9))) :
    OMA.S_oeis_a261177.val 10 (fun s => (q0.symm s).val + 1) ≤ 593378 := by
  have hb : isCornerB 10 (q0 ⟨89, by decide⟩) = false := by
    unfold isCornerB; cases h : ((q0 ⟨89, by decide⟩).1.val == 0 || (q0 ⟨89, by decide⟩).1.val == 9) <;>
    cases k : ((q0 ⟨89, by decide⟩).2.val == 0 || (q0 ⟨89, by decide⟩).2.val == 9) <;> simp_all
  obtain ⟨q, hval, hle, hlt, hne⟩ := exists_d4_in_fd_corner q0 ⟨89, by decide⟩ hb
  rw [← hval]
  exact checkS1Any_sound c0_ok_check (decide_eq_true_eq.mp c0_ok_cap)
    hphi_n hw_n q (fun _ hp => nomatch hp)
    (forb_of_single (by decide) rfl q fun _ => c0_mask _ hle hlt hne)

set_option maxRecDepth 200000 in
private theorem bound_not_adj_83 (q0 : Fin (10*10) ≃ Fin 10 × Fin 10)
    (h0 : ((q0 ⟨89, by decide⟩).1.val = 0 ∨ (q0 ⟨89, by decide⟩).1.val = 9) ∧
          ((q0 ⟨89, by decide⟩).2.val = 0 ∨ (q0 ⟨89, by decide⟩).2.val = 9))
    (hna : ¬((q0 ⟨83, by decide⟩).1.val + (q0 ⟨83, by decide⟩).2.val ≤ 1 ∨
             (q0 ⟨83, by decide⟩).1.val + (9 - (q0 ⟨83, by decide⟩).2.val) ≤ 1 ∨
             (9 - (q0 ⟨83, by decide⟩).1.val) + (q0 ⟨83, by decide⟩).2.val ≤ 1 ∨
             (9 - (q0 ⟨83, by decide⟩).1.val) + (9 - (q0 ⟨83, by decide⟩).2.val) ≤ 1)) :
    OMA.S_oeis_a261177.val 10 (fun s => (q0.symm s).val + 1) ≤ 593378 := by
  have hb : isCornerOrAdjB 10 (q0 ⟨83, by decide⟩) = false := by
    unfold isCornerOrAdjB
    cases a : decide ((q0 ⟨83, by decide⟩).1.val + (q0 ⟨83, by decide⟩).2.val ≤ 1) <;>
    cases b : decide ((q0 ⟨83, by decide⟩).1.val + (9 - (q0 ⟨83, by decide⟩).2.val) ≤ 1) <;>
    cases c : decide ((9 - (q0 ⟨83, by decide⟩).1.val) + (q0 ⟨83, by decide⟩).2.val ≤ 1) <;>
    cases d : decide ((9 - (q0 ⟨83, by decide⟩).1.val) + (9 - (q0 ⟨83, by decide⟩).2.val) ≤ 1) <;>
    simp_all <;> omega
  obtain ⟨q, hval, hzero, _, hcadjk⟩ := exists_d4_corner_to_zero (by omega) q0 ⟨89, by decide⟩ h0
  rw [← hval]
  exact checkS1Any_sound c1_ok_check (decide_eq_true_eq.mp c1_ok_cap)
    hphi_n hw_n q (hpins_single_zero (by decide) hzero)
    (forb_of_single (by decide) rfl q fun _ => c1_mask _ ((hcadjk _).trans hb))

set_option maxRecDepth 200000 in
private theorem bound_not_adj_59 (q0 : Fin (10*10) ≃ Fin 10 × Fin 10)
    (h0 : ((q0 ⟨89, by decide⟩).1.val = 0 ∨ (q0 ⟨89, by decide⟩).1.val = 9) ∧
          ((q0 ⟨89, by decide⟩).2.val = 0 ∨ (q0 ⟨89, by decide⟩).2.val = 9))
    (hna : ¬((q0 ⟨59, by decide⟩).1.val + (q0 ⟨59, by decide⟩).2.val ≤ 1 ∨
             (q0 ⟨59, by decide⟩).1.val + (9 - (q0 ⟨59, by decide⟩).2.val) ≤ 1 ∨
             (9 - (q0 ⟨59, by decide⟩).1.val) + (q0 ⟨59, by decide⟩).2.val ≤ 1 ∨
             (9 - (q0 ⟨59, by decide⟩).1.val) + (9 - (q0 ⟨59, by decide⟩).2.val) ≤ 1)) :
    OMA.S_oeis_a261177.val 10 (fun s => (q0.symm s).val + 1) ≤ 593378 := by
  have hb : isCornerOrAdjB 10 (q0 ⟨59, by decide⟩) = false := by
    unfold isCornerOrAdjB
    cases a : decide ((q0 ⟨59, by decide⟩).1.val + (q0 ⟨59, by decide⟩).2.val ≤ 1) <;>
    cases b : decide ((q0 ⟨59, by decide⟩).1.val + (9 - (q0 ⟨59, by decide⟩).2.val) ≤ 1) <;>
    cases c : decide ((9 - (q0 ⟨59, by decide⟩).1.val) + (q0 ⟨59, by decide⟩).2.val ≤ 1) <;>
    cases d : decide ((9 - (q0 ⟨59, by decide⟩).1.val) + (9 - (q0 ⟨59, by decide⟩).2.val) ≤ 1) <;>
    simp_all <;> omega
  obtain ⟨q, hval, hzero, _, hcadjk⟩ := exists_d4_corner_to_zero (by omega) q0 ⟨89, by decide⟩ h0
  rw [← hval]
  exact checkS1Any_sound c2_ok_check (decide_eq_true_eq.mp c2_ok_cap)
    hphi_n hw_n q (hpins_single_zero (by decide) hzero)
    (forb_of_single (by decide) rfl q fun _ => c2_mask _ ((hcadjk _).trans hb))

set_option maxRecDepth 200000 in
private theorem bound_not_adj_95 (q0 : Fin (10*10) ≃ Fin 10 × Fin 10)
    (h0 : ((q0 ⟨89, by decide⟩).1.val = 0 ∨ (q0 ⟨89, by decide⟩).1.val = 9) ∧
          ((q0 ⟨89, by decide⟩).2.val = 0 ∨ (q0 ⟨89, by decide⟩).2.val = 9))
    (hna : ¬((q0 ⟨95, by decide⟩).1.val + (q0 ⟨95, by decide⟩).2.val ≤ 1 ∨
             (q0 ⟨95, by decide⟩).1.val + (9 - (q0 ⟨95, by decide⟩).2.val) ≤ 1 ∨
             (9 - (q0 ⟨95, by decide⟩).1.val) + (q0 ⟨95, by decide⟩).2.val ≤ 1 ∨
             (9 - (q0 ⟨95, by decide⟩).1.val) + (9 - (q0 ⟨95, by decide⟩).2.val) ≤ 1)) :
    OMA.S_oeis_a261177.val 10 (fun s => (q0.symm s).val + 1) ≤ 593378 := by
  have hb : isCornerOrAdjB 10 (q0 ⟨95, by decide⟩) = false := by
    unfold isCornerOrAdjB
    cases a : decide ((q0 ⟨95, by decide⟩).1.val + (q0 ⟨95, by decide⟩).2.val ≤ 1) <;>
    cases b : decide ((q0 ⟨95, by decide⟩).1.val + (9 - (q0 ⟨95, by decide⟩).2.val) ≤ 1) <;>
    cases c : decide ((9 - (q0 ⟨95, by decide⟩).1.val) + (q0 ⟨95, by decide⟩).2.val ≤ 1) <;>
    cases d : decide ((9 - (q0 ⟨95, by decide⟩).1.val) + (9 - (q0 ⟨95, by decide⟩).2.val) ≤ 1) <;>
    simp_all <;> omega
  obtain ⟨q, hval, hzero, _, hcadjk⟩ := exists_d4_corner_to_zero (by omega) q0 ⟨89, by decide⟩ h0
  rw [← hval]
  exact checkS1Any_sound c3_ok_check (decide_eq_true_eq.mp c3_ok_cap)
    hphi_n hw_n q (hpins_single_zero (by decide) hzero)
    (forb_of_single (by decide) rfl q fun _ => c3_mask _ ((hcadjk _).trans hb))

def H1 : Prop :=
    let I := Fin (10*10)
  let S := Fin 10 × Fin 10
  let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
  let W (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
  let key := fun x : {i // C i} → S => toLex (fun i => finProdFinEquiv (x i))
  let cr (s : S) := (s.1.val = 0 ∨ s.1.val = 9) ∧ (s.2.val = 0 ∨ s.2.val = 9)
  let adj (s : S) := s.1.val + s.2.val ≤ 1 ∨ s.1.val + (9 - s.2.val) ≤ 1 ∨ (9 - s.1.val) + s.2.val ≤ 1 ∨ (9 - s.1.val) + (9 - s.2.val) ≤ 1
  ∀ x : {i // C i} → S, Function.Injective x →
  (∀ (g : Equiv.Perm I) (h : Equiv.Perm S) (y : {i // C i} → S),
  (∀ i j, i ≠ j → W (g i) (g j) = W i j) →
  (∀ s t, D (h s) (h t) = D s t) →
  (∀ i, ∃ j : {j // C j}, g i.val = j.val ∧ y i = h (x j)) →
  key x ≤ key y) →
  (∀ i : {i // C i}, (i.val = 89 → cr (x i)) ∧ (i.val = 83 → cr (x i)) ∧ (i.val = 59 → adj (x i)) ∧ (i.val = 95 → adj (x i))) →
  let R := {s // s ∉ Set.range x}
  let P := {i // ¬C i}
  let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ 10*10/2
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
  2 * ((∑ i, b i) + (∑ i, u i) + ∑ s, v s) < 2*((593378:ℤ)+1)

def H2 : Prop :=
    let I := Fin (10*10)
  let S := Fin 10 × Fin 10
  let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
  let W (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
  let key := fun x : {i // C i} → S => toLex (fun i => finProdFinEquiv (x i))
  let cr (s : S) := (s.1.val = 0 ∨ s.1.val = 9) ∧ (s.2.val = 0 ∨ s.2.val = 9)
  let adj (s : S) := s.1.val + s.2.val ≤ 1 ∨ s.1.val + (9 - s.2.val) ≤ 1 ∨ (9 - s.1.val) + s.2.val ≤ 1 ∨ (9 - s.1.val) + (9 - s.2.val) ≤ 1
  ∀ x : {i // C i} → S, Function.Injective x →
  (∀ (g : Equiv.Perm I) (h : Equiv.Perm S) (y : {i // C i} → S),
  (∀ i j, i ≠ j → W (g i) (g j) = W i j) →
  (∀ s t, D (h s) (h t) = D s t) →
  (∀ i, ∃ j : {j // C j}, g i.val = j.val ∧ y i = h (x j)) →
  key x ≤ key y) →
  (∀ i : {i // C i}, (i.val = 89 → cr (x i)) ∧ (i.val = 83 → ¬cr (x i) ∧ adj (x i)) ∧ (i.val = 59 → adj (x i)) ∧ (i.val = 95 → adj (x i))) →
  let R := {s // s ∉ Set.range x}
  let P := {i // ¬C i}
  let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ 10*10/2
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
  2 * ((∑ i, b i) + (∑ i, u i) + ∑ s, v s) < 2*((593378:ℤ)+1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1.H1 := by
  intro h1 h2 m hm
  subst hm
  dsimp only
  intro x hx canon
  let I := Fin (10*10)
  let S := Fin 10 × Fin 10
  let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
  let cr (s : S) := (s.1.val = 0 ∨ s.1.val = 9) ∧ (s.2.val = 0 ∨ s.2.val = 9)
  let adj (s : S) := s.1.val + s.2.val ≤ 1 ∨ s.1.val + (9 - s.2.val) ≤ 1 ∨ (9 - s.1.val) + s.2.val ≤ 1 ∨ (9 - s.1.val) + (9 - s.2.val) ≤ 1
  have hc_89 : C ⟨89, by decide⟩ := by decide
  have hc_83 : C ⟨83, by decide⟩ := by decide
  have hc_59 : C ⟨59, by decide⟩ := by decide
  have hc_95 : C ⟨95, by decide⟩ := by decide
  by_cases h_89 : cr (x ⟨⟨89, by decide⟩, hc_89⟩)
  · by_cases h_83 : adj (x ⟨⟨83, by decide⟩, hc_83⟩)
    · by_cases h_59 : adj (x ⟨⟨59, by decide⟩, hc_59⟩)
      · by_cases h_95 : adj (x ⟨⟨95, by decide⟩, hc_95⟩)
        · by_cases hs : cr (x ⟨⟨83, by decide⟩, hc_83⟩)
          · exact h1 x hx canon (fun i => ⟨(fun heq => by have : i = ⟨⟨89, by decide⟩, hc_89⟩ := Subtype.ext heq; rw [this]; exact h_89), (fun heq => by have : i = ⟨⟨83, by decide⟩, hc_83⟩ := Subtype.ext heq; rw [this]; exact hs), (fun heq => by have : i = ⟨⟨59, by decide⟩, hc_59⟩ := Subtype.ext heq; rw [this]; exact h_59), (fun heq => by have : i = ⟨⟨95, by decide⟩, hc_95⟩ := Subtype.ext heq; rw [this]; exact h_95)⟩)
          · exact h2 x hx canon (fun i => ⟨(fun heq => by have : i = ⟨⟨89, by decide⟩, hc_89⟩ := Subtype.ext heq; rw [this]; exact h_89), (fun heq => by have : i = ⟨⟨83, by decide⟩, hc_83⟩ := Subtype.ext heq; rw [this]; exact ⟨hs, h_83⟩), (fun heq => by have : i = ⟨⟨59, by decide⟩, hc_59⟩ := Subtype.ext heq; rw [this]; exact h_59), (fun heq => by have : i = ⟨⟨95, by decide⟩, hc_95⟩ := Subtype.ext heq; rw [this]; exact h_95)⟩)
        · exact hall_of_val_bound 10 593378 x hx (fun q hq => bound_not_adj_95 q (by rw [hq ⟨⟨89, by decide⟩, hc_89⟩]; exact h_89) (by rw [hq ⟨⟨95, by decide⟩, hc_95⟩]; exact h_95))
      · exact hall_of_val_bound 10 593378 x hx (fun q hq => bound_not_adj_59 q (by rw [hq ⟨⟨89, by decide⟩, hc_89⟩]; exact h_89) (by rw [hq ⟨⟨59, by decide⟩, hc_59⟩]; exact h_59))
    · exact hall_of_val_bound 10 593378 x hx (fun q hq => bound_not_adj_83 q (by rw [hq ⟨⟨89, by decide⟩, hc_89⟩]; exact h_89) (by rw [hq ⟨⟨83, by decide⟩, hc_83⟩]; exact h_83))
  · exact hall_of_val_bound 10 593378 x hx (fun q hq => bound_not_corner_89 q (by rw [hq ⟨⟨89, by decide⟩, hc_89⟩]; exact h_89))

end OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1_H1_R1
