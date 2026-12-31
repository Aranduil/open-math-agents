import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1

/- Complete proof of oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H2 (side-9 Delacorte
eliminated 3-label frames). Credit @Magicalliuning, AI-assisted.
Uses five pure-kernel rfl Stage-1 integer dual certificates (four adjacent-corner
frames and one grouped diagonal-corner frame) directly against OMA.S_oeis_a261177.val 9. -/
namespace H2Fast
open scoped BigOperators
open Finset

def cCoord (n : ℕ) (k : Fin n) : ℤ := 2 * (k.val : ℤ) - ((n : ℤ) - 1)


def radCoord (n : ℕ) (s : Fin n × Fin n) : ℤ :=
  (cCoord n s.1) ^ 2 + (cCoord n s.2) ^ 2


def W (N m : ℕ) : ℕ :=
  ∑ d ∈ (Icc 1 (N / 2)).filter (fun d => d ∣ m), d.totient * (N / d)


theorem pairwise_variance {ι : Type*} [DecidableEq ι] (t : Finset ι) (x y : ι → ℤ) :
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


theorem gcd_divisor_variance {ι : Type*} [DecidableEq ι] (s : Finset ι)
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


theorem card_multiples_fin (N d : ℕ) (hd : 1 ≤ d) :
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


theorem variance_eq_zero_of_card_le_one {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (x y : ι → ℤ) (hc : t.card ≤ 1) :
    (t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
      ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]; simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1; simp


theorem even_ordered_symm_sum {α : Type*} [Fintype α] [DecidableEq α]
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


theorem four_val_eq_radial_sub_centroid (n : ℕ) (q : Fin (n * n) ≃ Fin n × Fin n) :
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

def nthD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: t, k + 1, d => nthD t k d

def sumI : List Int → Int
  | [] => 0
  | x :: xs => x + sumI xs

def sumElem {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | a :: t => f a + sumElem f t

def coord (n x : Nat) : Int := 2 * (x : Int) - ((n : Int) - 1)

def radCell (n s : Nat) : Int :=
  coord n (s / n) ^ 2 + coord n (s % n) ^ 2

structure Band1 where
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

def emptyBand1 : Band1 :=
  { d := 0, rate := 0, bX := 0, bY := 0, free := [], frozen := [],
    rX := [], rY := [], pX := [], pY := [], mX := 0, mY := 0 }

def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => y == x)) && noDupNat xs

def lookupPin : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, v) :: t, i => if k == i then some v else lookupPin t i

def isPinnedSeat (pins : List (Nat × Nat)) (s : Nat) : Bool :=
  pins.any (fun p => p.2 == s)

def checkRowShift (pv : Int) : List Int → List Int → Bool
  | [], _ => true
  | r :: rs, nx :: nxs => decide (pv + r <= nx) && checkRowShift pv rs nxs
  | _ :: _, [] => false

def checkPrev (row : List Int) : List Int → List Int → Bool
  | [], _ => true
  | pv :: pvs, next =>
    checkRowShift pv row next &&
    match next with
    | [] => false
    | _ :: nxs => checkPrev row pvs nxs

def checkStep (n : Nat) (prev row next : List Int) : Bool :=
  (row.length == n) &&
  (row.all fun v => 0 <= v) &&
  (next.length == prev.length + n - 1) &&
  checkPrev row prev next

def checkSteps (n : Nat) : List (List Int) → List (List Int) → Bool
  | [], [_] => true
  | r :: rs, p0 :: p1 :: ps => checkStep n p0 r p1 && checkSteps n rs (p1 :: ps)
  | _, _ => false

def checkLastGo (rate bias margin : Int) (z : Nat) : List Int → Bool
  | [] => true
  | v :: vs =>
    decide (v - rate * (bias + 2 * (z : Int)) ^ 2 <= margin) &&
    checkLastGo rate bias margin (z + 1) vs

def checkLast (rate bias margin : Int) (last : List Int) : Bool :=
  checkLastGo rate bias margin 0 last

def checkAxis (n : Nat) (rate bias margin : Int) (k : Nat) (rows pot : List (List Int)) : Bool :=
  (rows.length == k) &&
  (pot.length == k + 1) &&
  (nthD pot 0 [] == [0]) &&
  checkSteps n rows pot &&
  checkLast rate bias margin (nthD pot k [])

def checkBand (n : Nat) (phiL : List Int) (pins : List (Nat × Nat)) (sc : Int) (b : Band1) : Bool :=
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

def menuGrant (bands : List Band1) (menu : List (Nat × Nat)) (r c : Nat) : Int :=
  sumElem (fun p =>
    let b := nthD bands p.1 emptyBand1
    nthD (nthD b.rX p.2 []) r 0 + nthD (nthD b.rY p.2 []) c 0) menu

def checkMenuEntry (bands : List Band1) (i : Nat) (p : Nat × Nat) : Bool :=
  let bid := p.1
  let sl := p.2
  (bid < bands.length) &&
  (let b := nthD bands bid emptyBand1
   sl < b.free.length && nthD b.free sl (i + 1) == i)

def addVec : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: addVec as bs
  | [], bs => bs
  | as, [] => as

def sumMenuX (bands : List Band1) : List (Nat × Nat) → List Int
  | [] => []
  | (bid, sl) :: rest => addVec (nthD (nthD bands bid emptyBand1).rX sl []) (sumMenuX bands rest)

def sumMenuY (bands : List Band1) : List (Nat × Nat) → List Int
  | [] => []
  | (bid, sl) :: rest => addVec (nthD (nthD bands bid emptyBand1).rY sl []) (sumMenuY bands rest)

def checkColsGo (n : Nat) (swi ui : Int) (fm : Nat) (pins : List (Nat × Nat))
    (gx gy : List Int) (s : Nat) : List Int → Bool
  | [] => true
  | cs :: rest =>
    (if fm.testBit s || isPinnedSeat pins s then true
     else decide (swi * radCell n s <= ui + cs + (nthD gx (s / n) 0 + nthD gy (s % n) 0))) &&
    checkColsGo n swi ui fm pins gx gy (s + 1) rest

def checkAllRows (n : Nat) (cols : List Int) (pins : List (Nat × Nat))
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

def checkS1Any (n : Nat) (phiL wL : List Int) (pins : List (Nat × Nat)) (sc : Int)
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

def parityBonus (n : Nat) (sc : Int) (phiL : List Int) (bands : List Band1) : Int :=
  let N := n * n
  if n % 2 != 0 then 0
  else
    let bandDs := bands.map Band1.d
    sumElem (fun d =>
      if d >= 1 && (N / d) % 2 == 1 && !(bandDs.any (fun bd => bd == d))
      then 2 * sc * nthD phiL d 0
      else 0) (List.range (N / 2 + 1))

def totalCap (n : Nat) (sc : Int) (phiL rows cols : List Int) (bands : List Band1) : Int :=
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

theorem checkS1Any_sound {n target : Nat} {phiL wL rows cols : List Int}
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

def c63_n : Nat := 9
def c63_target : Nat := 298863
def c63_sc : Int := 128
def shared_phiL : List Int := [0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8,20,12,18,12,28,8,30,16,20,16,24,12,36,18,24,16]
def shared_wL : List Int := [81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
def c63_pins : List (Nat × Nat) := [(59,0),(71,8),(79,63)]
set_option maxRecDepth 200000 in
def c63_rows : List Int := [4008830,4090750,4120446,4202366,4146046,4386680,4151166,4255016,4116654,4421725,3655477,4814936,3686195,4429778,4620349,4485660,3572536,4944392,3682341,4706337,4585219,4450789,3610082,5165686,4313107,4490918,4615314,4950079,3454063,5111444,3512431,4766717,4613296,4423712,4757366,4968145,3668470,4526565,4641485,4703098,4008830,5244862,4008830,4738612,5023995,4092382,4008830,5232744,4151166,4904655,4237108,4802469,4008830,5251660,4406077,5178727,4335412,4001904,4008830,7356416,4008830,4051447,5016067,4770586,4433927,5273416,4008830,4722549,4264414,5333683,4008830,7061504,4008830,4254410,5068818,4843959,4431678,5330395,4008830,5132800,4625265]
set_option maxRecDepth 200000 in
def c63_cols : List Int := [0,(-1287294),(-2117899),(-2545519),(-2674346),(-2545204),(-2116559),(-1283847),0,(-1283976),(-2398469),(-3032437),(-3357561),(-3454334),(-3357561),(-3032437),(-2398387),(-1280678),(-2115978),(-3032437),(-3542910),(-3774846),(-3842942),(-3774846),(-3542910),(-3032437),(-2114620),(-2545510),(-3357566),(-3774846),(-3925886),(-3967358),(-3925886),(-3774846),(-3357566),(-2542146),(-2673353),(-3454334),(-3842942),(-3967358),(-4008830),(-3967358),(-3842942),(-3454334),(-2670914),(-2545248),(-3357566),(-3774846),(-3925886),(-3967358),(-3925886),(-3774846),(-3357566),(-2541884),(-2113621),(-3032437),(-3542910),(-3774846),(-3842942),(-3774846),(-3542910),(-3032437),(-2112263),0,(-2395079),(-3032437),(-3357514),(-3454334),(-3357561),(-3032437),(-2394997),(-1280202),(-744),(-1283659),(-2113333),(-2545519),(-2671983),(-2545204),(-2111993),(-1280213),0]
set_option maxRecDepth 200000 in
def c63_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 200000 in
def c63_menus : List (List (Nat × Nat)) := [
  [],[],[],[],[],[(0,0)],[],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(0,1),(5,0)],[(6,0)],[(7,0)],[(8,0)],[(1,1),(9,0)],[(10,0)],[(0,2),(2,1),(11,0)],[(12,0)],[(3,1),(13,0)],[(14,0)],[(4,1),(15,0)],[(16,0)],[(0,3),(1,2),(5,1),(17,0)],[(18,0)],[(6,1),(19,0)],[(2,2),(20,0)],[(7,1),(21,0)],[(22,0)],[(0,4),(3,2),(8,1),(23,0)],[(24,0)],[(1,3),(9,1),(25,0)],[(4,2),(26,0)],[(10,1),(27,0)],[(28,0)],[(0,5),(2,3),(5,2),(11,1),(29,0)],[(30,0)],[(12,1),(31,0)],[(6,2),(32,0)],[(1,4),(3,3),(13,1),(33,0)],[],[(0,6),(7,2),(14,1)],[],[(4,3),(15,1)],[(2,4),(8,2)],[(16,1)],[],[(0,7),(1,5),(5,3),(9,2),(17,1)],[],[(3,4),(18,1)],[(10,2)],[(6,3),(19,1)],[],[(0,8),(2,5),(11,2),(20,1)],[(4,4)],[(1,6),(7,3),(21,1)],[(12,2)],[(22,1)],[],[],[],[(24,1)],[(2,6),(14,2)],[(1,7),(9,3),(25,1)],[(6,4)],[(0,9),(4,5),(15,2),(26,1)],[],[(10,3),(27,1)],[(16,2)],[(3,5),(7,4),(28,1)],[],[],[],[(30,1)],[(8,3),(18,2)],[(12,3),(31,1)],[(4,6)],[(0,10),(6,5),(19,2),(32,1)],[],[],[(2,7),(20,2)]
]
set_option maxRecDepth 200000 in
def c63_bands : List Band1 := [
  { d := 6,rate := 256,bX := (-104),bY := (-88),free := [5,11,17,23,29,35,41,47,53,65,77],frozen := [59,71],rX := [[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16]],rY := [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]],pX := [[0],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176]],pY := [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],mX := 104,mY := 0 },{ d := 8,rate := 512,bX := (-66),bY := (-64),free := [7,15,23,31,39,47,55,63],frozen := [71,79],rX := [[2363,62013,61488,63016,62491,63016,46623,61966,0],[83720,83195,76672,73412,70127,52326,37804,16672,0],[29693,83388,99772,38294,0,38294,97673,52118,96623],[9400,8875,3723,7825,0,6775,2766,5726,5201],[265700,280304,221045,82222,0,10803,74542,88952,26986],[281218,280693,182514,53711,0,55069,179216,264555,277019],[101766,80896,99193,40086,0,41058,98617,81818,97567],[9400,8875,6827,7825,0,6775,6251,5726,5201]],rY := [[2438,68655,64567,69653,63560,69700,64567,68655,0],[0,14028,35328,41472,51003,51502,52001,50457,50956],[102615,103114,79631,28325,0,43717,105610,101734,102233],[11394,11893,5548,12892,0,13890,8023,14888,15387],[0,66216,132432,146460,167760,233976,358151,424367,430511],[269130,254399,167819,46411,0,55795,176421,272071,273124],[91564,81315,92563,40113,0,42382,93011,75759,94009],[4042,4541,1343,5539,0,6537,5488,7536,8035]],pX := [[0],[2363,62013,61488,63016,62491,63016,46623,61966,0],[86083,145733,145208,146736,146211,146736,146211,145686,145161,138638,135378,132093,114292,99770,78638,61966,0],[115776,175426,229121,245505,244980,246508,245983,246508,245983,245458,244933,244409,243884,243359,242834,242309,241784,235261,232001,228716,210915,196393,175261,158589,96623],[125176,184826,238521,254905,254380,255908,255383,255908,255383,254858,254333,253809,253284,252759,252234,251709,251184,250659,250135,249610,249085,248560,248035,247510,246985,240462,237202,233917,216116,201594,180462,163790,101824],[390876,450526,504221,520605,535209,534684,536212,535687,536212,535687,535162,534637,534113,533588,533063,532538,532013,531488,530963,530439,529914,529389,528864,528339,527814,527289,520766,517506,514221,496420,481898,460766,444094,384835,322869,305068,290546,269414,252742,190776,128810],[672094,731744,785439,801823,816427,815902,817430,816905,817430,816905,816380,815855,815331,814806,814281,813756,813231,812706,812181,811657,811132,810607,810082,809557,809032,808507,807982,807458,806933,806408,805883,805358,804833,804308,797785,794525,791240,773439,758917,737785,721113,661854,599888,582087,567565,546433,529761,467795,405829],[773860,833510,887205,903589,918193,917668,919196,918671,919196,918671,918146,917621,917097,916572,916047,915522,914997,914472,913948,913423,912898,912373,911848,911323,910798,910274,909749,909224,908699,908174,907649,907124,906599,906075,905550,905025,904500,903975,903450,902925,902400,901875,895352,892092,888807,871006,856484,835352,818680,759421,697455,679654,665132,644000,627328,565362,503396],[783260,842910,896605,912989,927593,927068,928596,928071,928596,928071,927546,927021,926497,925972,925447,924922,924397,923872,923348,922823,922298,921773,921248,920723,920199,919674,919149,918624,918099,917574,917049,916525,916000,915475,914950,914425,913900,913375,912850,912326,911801,911276,910751,910226,909701,909176,908651,908126,907601,907076,900553,897293,894008,876207,861685,840553,823881,764622,702656,684855,670333,649201,632529,570563,508597]],pY := [[0],[2438,68655,64567,69653,63560,69700,64567,68655,0],[2438,68655,82683,103983,110127,119658,120157,120656,121155,121654,121202,121701,120157,120656,119112,119611,50956],[105053,171270,185298,206598,212742,222273,222772,223271,223770,224269,224768,225268,225767,226266,226765,227264,226812,227311,225767,226266,224722,225221,221345,221844,153189],[116447,182664,196692,217992,224136,233667,234166,234665,235165,235664,236163,236662,237161,237660,238160,238659,239158,239657,240156,240655,241154,241653,242152,242651,242199,242698,241154,241653,240109,240608,236732,237231,168576],[116447,182664,248880,315096,329124,350424,474598,540815,607031,621059,642359,648503,658034,664178,664677,665176,665676,666175,666674,667173,667672,668171,668671,669170,669669,670168,670667,671166,671665,672164,672663,673162,672710,673209,671665,672164,670620,671119,667243,667742,599087],[385577,451794,518010,584226,598254,619554,743728,809945,876161,890189,911489,917633,927164,933308,933807,934306,934806,935305,935804,936303,936802,937302,937801,938300,938800,939299,939798,940297,940796,941295,941795,942294,942793,943292,943791,944290,944789,945288,945787,946286,945834,946333,944789,945288,943744,944243,940367,940866,872211],[477141,543358,609574,675790,689818,711118,835292,901509,967725,981753,1003053,1009197,1018728,1024872,1025371,1025871,1026370,1026869,1027369,1027868,1028367,1028866,1029365,1029865,1030364,1030863,1031363,1031862,1032361,1032860,1033359,1033858,1034358,1034857,1035356,1035855,1036354,1036853,1037352,1037851,1038350,1038849,1038397,1038896,1038798,1039297,1039796,1040295,1039843,1040342,1038798,1039297,1037753,1038252,1034376,1034875,966220],[481183,547400,613616,679832,693860,715160,839334,905551,971767,985795,1007095,1013239,1022770,1028914,1029413,1029913,1030412,1030911,1031411,1031910,1032409,1032908,1033407,1033907,1034406,1034905,1035405,1035904,1036403,1036902,1037401,1037900,1038400,1038899,1039398,1039897,1040396,1040895,1041394,1041894,1042393,1042892,1043391,1043890,1044389,1044888,1045387,1045886,1046385,1046884,1046432,1046931,1046833,1047332,1047831,1048330,1047878,1048377,1046833,1047332,1045788,1046287,1042411,1042910,974255]],mX := 915475,mY := 1038400 },{ d := 9,rate := 768,bX := (-72),bY := (-56),free := [8,17,26,35,44,53,62,80],frozen := [71],rX := [[2363,105021,98067,105001,104988,104988,98067,104974,0],[3616,1452,3383,1438,1438,1172,2698,0,2685],[14253,12062,0,13104,13788,13335,493,10637,13322],[62383,165041,167185,0,3594,167151,269810,268893,371551],[41031,38867,40799,24379,0,26008,40333,37840,40100],[124850,123933,119221,41633,0,41860,115571,123699,123919],[24647,3538,24414,15006,0,14744,23949,2039,23716],[13654,0,2468,12505,13189,12736,2962,5049,12723]],rY := [[0,103605,102334,103567,103618,103614,102334,103605,1304],[11760,10489,11752,11721,0,11738,11734,11730,11725],[14548,12420,0,14535,14530,14526,306,14517,14513],[357860,341721,239420,137120,0,19141,137106,137102,137098],[40100,30986,40091,27648,0,27333,40073,32226,40065],[123867,124326,116330,42049,0,42373,117420,124299,124295],[23716,20644,23707,16384,0,16069,23690,20618,23681],[5195,0,2110,5182,5178,5173,2416,2097,5160]],pX := [[0],[2363,105021,98067,105001,104988,104988,98067,104974,0],[5979,108637,106473,108617,108604,108604,108371,108590,106426,108357,107686,107686,107673,107673,104974,107659,2685],[20232,122890,120726,122870,122857,122857,122624,122843,122392,122610,122159,122378,121926,122145,121693,121912,121461,121679,121008,121447,120995,120995,118296,120981,16007],[82615,185273,287931,290075,287911,290055,290042,392700,391783,494441,492277,494421,494408,494408,494175,494394,493943,494161,493710,493929,493477,493696,493244,493463,493012,493230,492559,492998,492546,492546,489847,492532,387558],[123646,226304,328962,331106,328942,331086,331073,433731,432814,535472,533308,535452,535439,535439,535207,535425,534974,535193,534742,534960,534509,534728,534276,534495,534043,534262,533811,534029,533577,533797,533345,533563,533112,533331,532879,533098,532646,532865,530372,532632,427658],[248496,351154,453812,455956,455039,455936,455923,558581,557664,660322,659405,660302,660289,660289,660057,660275,659824,660043,659592,659810,659359,659578,659126,659345,658893,659112,658661,658879,658428,658647,658195,658414,657962,658181,657730,657948,657496,657716,657264,657482,657031,657250,656798,657017,656565,656784,656331,656551,551577],[273143,375801,478459,480603,479686,480583,480570,583228,582311,684969,684052,684949,684936,684936,684704,684922,684471,684690,684239,684457,684006,684225,683773,683992,683541,683759,683308,683527,683075,683294,682842,683061,682610,682828,682377,682596,682144,682363,681911,682130,681679,681897,681446,681665,681213,681432,680980,681199,680747,680966,680514,680733,680281,680500,680047,680267,575293],[286797,389455,492113,494257,493340,494237,494224,596882,595965,698623,697706,698603,698590,698590,698358,698576,698125,698344,697893,698111,697660,697879,697428,697646,697195,697414,696962,697181,696730,696948,696497,696716,696264,696483,696031,696250,695799,696017,695566,695785,695333,695552,695100,695319,694868,695086,694635,694854,694402,694621,694169,694388,693936,694155,693703,693922,693470,693689,693237,693456,693004,693223,692770,692990,588016]],pY := [[0],[0,103605,102334,103567,103618,103614,102334,103605,1304],[11760,115365,114094,115357,115378,115374,115370,115366,115335,115357,115352,115348,115344,115339,115335,115330,13029],[26308,129913,128642,129905,129926,129922,129918,129914,129909,129905,129901,129896,129892,129887,129883,129879,129874,129870,129865,129861,129857,129852,129848,129843,27542],[384168,487773,486502,487765,487786,487782,487778,487774,487769,487765,487761,487756,487752,487747,487743,487739,487734,487730,487725,487721,487717,487712,487708,487703,471564,369263,266963,266959,266955,266950,266946,266941,164640],[424268,527873,526602,527865,527886,527882,527878,527874,527869,527865,527861,527856,527852,527847,527843,527839,527834,527830,527826,527821,527817,527812,527808,527804,527799,527795,527790,527786,527782,527777,527773,527768,511629,409328,307028,307024,307020,307015,307011,307006,204705],[548135,651740,652199,651732,652191,652212,652208,652204,652200,652195,652191,652187,652182,652178,652173,652169,652165,652160,652156,652152,652147,652143,652138,652134,652130,652125,652121,652116,652112,652108,652103,652099,652094,652090,652085,652081,652077,652072,652068,652063,635924,533623,431323,431319,431315,431310,431306,431301,329000],[571851,675456,675915,675448,675907,675928,675924,675920,675916,675911,675907,675903,675898,675894,675890,675885,675881,675877,675872,675868,675863,675859,675855,675850,675846,675842,675837,675833,675828,675824,675820,675815,675811,675806,675802,675798,675793,675789,675784,675780,675775,675771,675767,675762,675758,675753,675749,675744,659605,557304,455005,455000,454996,454991,454987,454982,352681],[577046,680651,681110,680643,681102,681123,681119,681115,681111,681106,681102,681098,681094,681089,681085,681081,681076,681072,681068,681063,681059,681055,681050,681046,681041,681037,681033,681028,681024,681020,681015,681011,681006,681002,680998,680993,680989,680984,680980,680976,680971,680967,680962,680958,680953,680949,680945,680940,680936,680931,680927,680922,680918,680913,680909,680904,664765,562464,460165,460160,460156,460151,460147,460142,357841]],mX := 695799,mY := 681024 },{ d := 10,rate := 512,bX := (-50),bY := (-64),free := [9,19,29,39,49,69],frozen := [59,79],rX := [[2363,26862,26862,26844,26853,18679,26862,26862,0],[0,14243,38742,38742,39120,63619,88117,83386,88126],[80871,105370,95337,16649,0,86836,168988,247418,247427],[45969,46347,19485,19116,19116,19125,18756,18756,0],[21856,21865,7603,21874,0,21883,6177,19406,21874],[227613,227244,161881,58421,0,58421,159786,227622,227622]],rY := [[2439,28202,28202,27643,27922,20015,28202,28202,0],[0,68678,130774,167172,179473,229334,260506,260506,260786],[80818,117217,102808,35370,19503,0,131949,211110,211110],[0,124116,124089,118353,151640,227130,290246,352343,352622],[19221,19221,8526,19500,0,19221,7232,19221,19500],[226193,226473,163098,61125,0,61125,162072,226473,226473]],pX := [[0],[2363,26862,26862,26844,26853,18679,26862,26862,0],[2363,26862,41105,65604,65604,65982,90481,114979,114979,114988,114988,114970,114979,114979,114988,114988,88126],[83234,107733,132232,146475,170974,170974,171352,249781,274280,288523,313022,313031,313400,337899,362397,362406,362406,362415,362415,362397,362406,362406,362415,362415,335553],[129203,153702,178201,192444,216943,217321,217321,295750,320249,334492,358991,359369,359378,383868,408366,408744,408753,408753,408762,408762,408744,408753,408753,408762,408762,381900,381531,381540,381540,381171,381171,362415,335553],[151059,175558,200057,214300,238799,239177,239186,317606,342105,356348,380847,381225,381234,405724,430222,430600,430609,430618,430618,430627,430627,430636,430636,430645,430645,430627,430636,430636,430645,430645,430627,430636,430636,403774,403405,403414,403414,403045,403045,384289,357427],[378672,403171,427670,441913,466412,466790,466799,545219,569718,583961,608460,608838,608847,633337,657835,658213,658222,658231,658231,658240,658240,658249,658249,658258,658258,658240,658249,658249,658258,658258,658267,658267,658267,658258,658258,658267,658267,658267,658258,658258,658258,631396,631036,631036,631036,630667,630667,611911,585049]],pY := [[0],[2439,28202,28202,27643,27922,20015,28202,28202,0],[2439,71117,133213,169611,195374,231773,262945,288708,288708,288988,288988,288429,288708,288708,288988,288988,260786],[83257,151935,214031,250430,286828,312591,348990,380162,405925,405925,406205,406484,442883,474055,499818,499818,500098,500098,500098,499818,499818,500098,500098,500098,471896],[83257,207373,276051,338147,374546,410944,436707,473106,504278,566374,602773,639171,664934,701333,732505,758268,758547,758548,758827,795226,826398,852161,852440,852441,852720,852720,852720,852440,852441,852720,852720,852720,824518],[102478,226594,295272,357368,393767,430165,455928,492327,523499,585595,621994,658392,684155,720554,751726,777489,777768,777769,778048,814447,845619,871382,871661,871662,871941,871941,871941,872220,872220,872220,871941,871941,872220,872220,872220,871941,871941,872220,872220,872220,844018],[328671,452787,521465,583561,619960,656358,682121,718520,749692,811788,848187,884585,910348,946747,977919,1003682,1003962,1004241,1004242,1040640,1071812,1097575,1097855,1098134,1098135,1098414,1098414,1098414,1098693,1098693,1098693,1098414,1098414,1098693,1098693,1098693,1098693,1098693,1098693,1098693,1098693,1098693,1098693,1098414,1098693,1098693,1098693,1098693,1070491]],mX := 658240,mY := 1098414 },{ d := 11,rate := 1280,bX := (-56),bY := (-56),free := [10,21,32,43,54,65,76],frozen := [],rX := [[2363,241166,252430,252430,252430,252430,252430,241166,0],[2101,11264,11264,4127,11264,2057,11264,11264,0],[3260,6651,3260,3523,0,6651,6651,6651,6651],[31750,28990,0,31750,25741,31750,262,25862,31750],[2363,30213,30213,25102,26118,25102,30213,30213,0],[105158,105158,100038,31392,0,34516,101063,105158,105158],[2363,22022,22022,13838,16902,13838,22022,22022,0]],rY := [[2438,242311,253499,253499,253499,253499,253499,242235,0],[2124,13312,13312,13312,13312,4100,13312,13312,0],[6500,12491,12408,6771,0,6538,12491,12491,3218],[32870,15186,1025,32870,28222,32870,0,15419,32870],[2439,27187,27187,22072,27187,22072,27187,27187,0],[106204,106204,101084,32768,0,32536,101795,106204,106204],[2438,23090,23090,14903,17970,14903,23090,23090,0]],pX := [[0],[2363,241166,252430,252430,252430,252430,252430,241166,0],[4464,243267,254531,263694,263694,263694,263694,263694,263694,263694,263694,263694,263694,263694,252430,241166,0],[7724,246527,257791,266954,270345,270345,270345,270345,270345,270345,270345,270345,270345,270345,270345,270345,270345,270345,270345,270345,270345,270345,259081,247817,6651],[39474,278277,289541,298704,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,302095,290831,279567,38401],[41837,280640,308490,319754,328917,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,332308,321044,309780,279567,38401],[146995,385798,413648,424912,434075,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,437466,426202,414938,384725,143559],[149358,388161,416011,435670,446934,456097,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,459488,448224,436960,414938,384725,143559]],pY := [[0],[2438,242311,253499,253499,253499,253499,253499,242235,0],[4562,244435,255623,266811,266811,266811,266811,266811,266811,266811,266811,266811,266811,266811,255547,242235,0],[11062,250935,262123,273311,279302,279302,279302,279302,279302,279302,279302,279302,279302,279302,279302,279302,279302,279302,279302,279302,279302,270029,258765,245453,3218],[43932,283805,294993,306181,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,312172,302899,291635,278323,36088],[46371,286244,310992,322180,333368,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,339359,330086,318822,305510,278323,36088],[152575,392448,417196,428384,439572,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,445563,436290,425026,411714,384527,142292],[155013,394886,419634,440286,451474,462662,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,468653,459380,448116,434804,411714,384527,142292]],mX := 459488,mY := 468653 },{ d := 12,rate := 512,bX := (-48),bY := (-32),free := [11,23,35,47],frozen := [59,71],rX := [[26599,12727,2366,22850,15935,22583,0,9323,10641],[17277,13527,7383,5335,7116,5068,7116,0,1319],[75416,25181,0,95975,92225,28542,90029,142386,144434],[20054,16304,10160,8112,4362,2048,0,2048,4096]],rY := [[20110,13047,5984,26487,19424,26172,0,12965,10917],[93097,86034,68279,50524,32768,18432,8192,2048,0],[97534,79779,62023,0,29932,19692,12629,6485,4437],[93097,75342,57586,39831,25495,15255,8192,2048,0]],pX := [[0],[26599,12727,2366,22850,15935,22583,0,9323,10641],[43876,40126,33982,40127,36377,39860,36110,29966,27918,29966,27651,29699,22583,23902,17757,10642,11960],[119292,115542,109398,139851,136101,132351,136102,186262,188310,184560,182513,184561,182246,184294,180544,174400,172352,174400,172085,174133,167017,168336,162191,155076,156394],[139346,135596,131846,159905,156155,152405,156156,206316,208364,204614,202567,204615,202300,204348,200598,196848,192406,194454,192139,194187,190437,188390,184640,178496,176448,178496,176181,178229,171113,172432,166287,159172,160490]],pY := [[0],[20110,13047,5984,26487,19424,26172,0,12965,10917],[113207,106144,99081,119584,112521,119269,112206,106062,104014,96951,79196,61441,43685,29349,19109,12965,10917],[210741,203678,196615,217118,210055,216803,209740,203596,201548,194485,176730,158975,141220,126883,116643,110499,108451,101388,83633,65878,48122,33786,23546,17402,15354],[303838,296775,289712,310215,303152,309900,302837,296693,294645,287582,269827,252072,234317,219980,209740,203596,201548,194485,176730,158975,141220,126883,116643,110499,108451,101388,83633,65878,48122,33786,23546,17402,15354]],mX := 176448,mY := 201549 },{ d := 13,rate := 1536,bX := (-48),bY := (-48),free := [12,25,38,51,64,77],frozen := [],rX := [[2363,233999,241167,238095,238095,238095,241167,233999,0],[12390,12390,12390,0,12390,9318,12390,12390,10289],[44704,51872,39675,38657,0,41785,40708,51872,45731],[22580,22580,2094,22580,15415,22580,0,19190,22580],[2363,20795,20795,12612,14651,12612,20795,20795,0],[118470,118470,100038,36512,0,36246,100038,118470,118470]],rY := [[2439,235068,242236,239164,239164,239164,242236,235068,0],[10289,11529,11529,315,11056,0,11529,11529,11529],[19977,27145,14863,16302,0,16069,13605,27145,16695],[32102,0,11522,32102,25041,32102,10497,232,32102],[2439,22067,22067,13879,15720,13879,22067,22067,0],[142697,142697,124265,37888,0,37655,124265,142697,142697]],pX := [[0],[2363,233999,241167,238095,238095,238095,241167,233999,0],[14753,246389,253557,253557,253557,250485,253557,253557,253557,253557,253557,250485,253557,253557,251456,244288,10289],[59457,291093,298261,305429,305429,305429,302357,305429,305429,305429,305429,305429,302357,305429,305429,305429,305429,305429,302357,305429,305429,303328,297187,290019,56020],[82037,313673,320841,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,328009,325908,328009,328009,325908,319767,312599,78600],[84400,316036,334468,341636,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,348804,346703,340562,333394,312599,78600],[202870,434506,452938,460106,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,467274,465173,459032,451864,431069,197070]],pY := [[0],[2439,235068,242236,239164,239164,239164,242236,235068,0],[12728,245357,252525,253765,253765,250693,253292,253765,253765,253765,253765,250693,253765,253765,253765,246597,11529],[32705,265334,272502,279670,280910,280910,277838,280437,280910,280910,280910,280910,277838,280910,280910,280910,280910,280910,277838,280910,280910,280910,273742,263292,28224],[64807,297436,304604,311772,313012,313012,311772,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,313012,305844,295394,60326],[67246,299875,319503,326671,333839,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,335079,327911,317461,295394,60326],[209943,442572,462200,469368,476536,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,477776,470608,460158,438091,203023]],mX := 467274,mY := 477776 },{ d := 14,rate := 768,bX := (-40),bY := (-40),free := [13,27,41,55,69],frozen := [],rX := [[2363,22803,21469,13286,18800,15918,21469,22803,0],[15437,9143,12768,9886,0,11416,12750,9074,11221],[133896,132562,120166,42411,0,42617,118272,132544,133878],[7093,5758,3848,776,0,1334,4406,5741,7075],[22856,21521,12288,3072,0,3072,12288,21504,22838]],rY := [[2439,25543,24208,16021,19870,16021,24208,25543,0],[18568,15958,16838,11264,0,11886,16434,16224,17558],[134747,135047,119316,48036,0,47295,120359,132717,132771],[7770,3036,5258,2982,0,1334,4406,5494,4316],[23534,24868,12288,3072,0,3072,12288,21504,22592]],pX := [[0],[2363,22803,21469,13286,18800,15918,21469,22803,0],[17800,38240,36906,35571,34237,31355,36906,38240,34237,35571,32690,32885,34219,35553,32690,34024,11221],[151696,172136,170802,169468,168133,166799,170802,172136,170802,172118,170784,169449,168115,169450,170784,172118,168115,169449,166568,166763,168097,169431,166568,167902,145099],[158789,179229,177895,176561,175226,173892,177895,179229,177895,179211,177877,176543,175208,176543,177877,179211,177877,179193,177859,176524,175191,176525,177859,179193,175190,176524,173643,173838,175172,176506,173643,174977,152174],[181645,202085,200751,199417,198082,196748,200751,202085,200751,202067,200733,199399,198064,199399,200733,202067,200733,202049,200715,199381,198047,199381,200715,202049,200715,202031,200697,199362,198029,199363,200697,202031,198028,199362,196481,196676,198010,199344,196481,197815,175012]],pY := [[0],[2439,25543,24208,16021,19870,16021,24208,25543,0],[21007,44111,42776,42381,41046,35828,42776,44111,41767,43101,41766,36094,40642,41977,41767,43101,17558],[155754,178858,179158,177823,177428,176093,177523,178858,179158,177848,178148,176813,175389,176724,177024,177848,178148,175872,174537,173359,174694,174748,175818,175872,150329],[163524,186628,186928,185593,185198,183863,185293,186628,186928,185618,185918,184583,183406,184494,184794,185618,185918,183642,183406,181130,182464,182518,183588,183642,182464,181130,179100,180188,180242,181312,181366,180188,154645],[187058,210162,211496,211796,210461,210066,208827,210162,211496,211796,210486,210786,209451,208274,209362,209662,210486,210786,208510,208274,205998,207332,207386,208456,208510,207332,205998,203968,205056,205110,206180,206234,205056,203722,201692,202780,202834,203904,203958,202780,177237]],mX := 198047,mY := 205998 },{ d := 15,rate := 1024,bX := (-40),bY := (-40),free := [14,29,44,74],frozen := [59],rX := [[7790,1331,2873,0,5474,1378,2873,1331,5427],[0,41961,35502,44563,46104,39645,90557,96031,91935],[7684,3588,5987,1891,4096,0,4096,1225,4049],[35729,31633,33837,15006,0,14744,32141,28260,32094]],rY := [[5418,0,1541,0,4096,0,1541,0,2980],[0,33316,27898,29439,27898,130030,128489,132585,128489],[5418,1322,5418,0,4096,0,4096,0,4096],[28878,21858,28672,16384,0,16384,27556,23460,27556]],pX := [[0],[7790,1331,2873,0,5474,1378,2873,1331,5427],[7790,49751,43292,52353,53894,47436,98347,103821,99725,98904,96031,101505,97409,98904,97362,101458,97362],[15474,57435,53339,60037,61578,58340,106031,111505,107409,109808,105712,109189,105093,107917,105046,109142,105046,107445,103349,105554,101458,105554,102683,105507,101411],[51203,93164,89068,95766,97307,94069,141760,147234,143138,145537,141441,144918,140822,143646,140775,144871,140775,143174,139078,141283,137187,141283,138412,141236,137140,139539,135443,137695,134824,137648,134777,137601,133505]],pY := [[0],[5418,0,1541,0,4096,0,1541,0,2980],[5418,38734,33316,34857,33316,135448,133907,138003,133907,134126,132585,136681,132585,134126,132585,135565,131469],[10836,44152,40056,44152,38734,140866,139325,143421,139325,143421,139325,142099,138003,142099,138003,142099,138003,140983,136887,140777,136681,139661,136681,139661,135565],[39714,73030,68934,73030,68728,169744,168203,172299,168203,172299,168203,172093,167997,170977,166881,170977,166881,170977,166881,169655,165559,169655,165559,169655,165559,168539,164443,168333,164237,167217,164237,167217,163121]],mX := 137187,mY := 165559 },{ d := 16,rate := 1024,bX := (-26),bY := (-40),free := [15,31,47,63],frozen := [79],rX := [[0,5332,17495,29783,38444,50607,56363,71854,83719],[0,5332,17495,29783,42071,54234,59567,71855,87346],[0,5332,17495,29783,38444,50607,59566,71854,87346],[0,5332,14391,29783,42071,54234,59566,71854,87346]],rY := [[54320,42678,27019,32333,28237,21988,10346,6250,0],[54320,42678,36429,32333,26083,21987,10345,4096,0],[54320,42032,36429,32333,20690,14441,10345,4096,0],[54320,42678,36429,32333,26083,21987,8675,4096,0]],pX := [[0],[0,5332,17495,29783,38444,50607,56363,71854,83719],[0,5332,17495,29783,42071,54234,59567,71855,87346,92678,104841,117129,126088,137953,143709,159200,171065],[0,5332,17495,29783,42071,54234,59567,71855,87346,92678,104841,117129,129417,141580,146913,159201,174692,180024,192187,204475,213434,225299,231055,246546,258411],[0,5332,17495,29783,42071,54234,59567,71855,87346,96305,108468,117129,129417,141580,146913,159201,174692,183651,195814,204475,216763,228926,234259,246547,262038,267668,279533,291821,300780,312645,318401,333892,345757]],pY := [[0],[54320,42678,27019,32333,28237,21988,10346,6250,0],[108640,96998,90749,86653,82557,76308,64666,60570,54321,50224,43975,32333,28237,21988,10346,6250,0],[162960,151318,145069,140973,136877,130628,118986,114890,108641,104544,98295,86654,82557,76308,64666,60570,54321,50224,43975,32333,28237,21988,10346,6250,0],[217280,205638,199389,195293,191197,184948,173306,169210,162961,158864,152615,140974,136877,130628,126531,120282,108641,104544,98295,86654,82557,76308,72211,65962,54321,50224,43975,32333,28237,21988,10346,6250,0]],mX := 142817,mY := 82558 },{ d := 17,rate := 2048,bX := (-32),bY := (-32),free := [16,33,50,67],frozen := [],rX := [[2363,262671,286218,286218,286218,286218,286218,262671,0],[2363,13204,12933,12942,13204,13204,13204,13204,0],[2363,69134,69134,69134,64014,69134,69134,69134,0],[8192,8192,0,8192,8192,8192,0,4802,8192]],rY := [[2439,263740,287292,287292,287288,287292,287292,263740,0],[0,12214,15262,15262,15262,15573,15569,15569,916],[2439,70204,51772,70199,65084,70199,51772,70204,0],[8197,1194,5,8197,8192,8192,0,4467,8188]],pX := [[0],[2363,262671,286218,286218,286218,286218,286218,262671,0],[4726,265034,288581,299422,299422,299422,299422,299422,299422,299422,299422,299422,299422,299422,286218,262671,0],[7089,267397,334168,357715,368556,368556,368556,368556,368556,368556,368556,368556,368556,368556,368556,368556,368556,368556,368556,368556,368556,355352,331805,262671,0],[15281,275589,342360,365907,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,376748,363544,339997,270863,8192]],pY := [[0],[2439,263740,287292,287292,287288,287292,287292,263740,0],[2439,263740,287292,299506,302554,302554,302554,302865,302865,302861,302865,302865,302861,302861,288208,264656,916],[4878,266179,333944,357496,369710,372758,372758,372758,373069,373069,373065,373069,373069,373065,373069,373069,373065,373069,373069,373065,373065,358412,334860,264656,916],[13075,274376,342141,365693,377907,380955,380955,380955,381266,381266,381262,381266,381266,381262,381266,381266,381262,381266,381266,381262,381266,381266,381262,381262,381257,381257,381257,381253,381253,366600,343048,272844,9104]],mX := 376748,mY := 381262 },{ d := 18,rate := 768,bX := (-32),bY := (-16),free := [17,35,53],frozen := [71],rX := [[7634,9005,12077,15008,0,15008,10396,7054,3982],[4562,7634,3023,7634,3023,5954,4611,0,15008],[11026,7684,3072,0,3072,0,2931,6003,7374]],rY := [[1323,4395,7467,11140,6477,10808,6144,3072,0],[59125,54462,46240,48318,51057,47985,0,34016,57470],[11139,8067,3404,332,3072,0,3072,6745,9817]],pX := [[0],[7634,9005,12077,15008,0,15008,10396,7054,3982],[12196,15268,16639,19711,22642,19711,22642,18031,22642,24013,27085,30016,15008,30016,25404,22062,18990],[23222,26294,27665,30737,33668,30737,33668,30326,33668,35039,38111,41042,37700,41042,37700,33088,30016,33088,36019,37390,36019,37390,32778,29436,26364]],pY := [[0],[1323,4395,7467,11140,6477,10808,6144,3072,0],[60448,63520,66592,70265,65602,69933,65270,62197,59126,61865,64937,68610,63947,68278,63614,60542,57470],[71587,74659,77731,81404,78332,81072,78000,73337,70265,73337,77010,80082,76678,79750,76345,72014,68943,71682,75355,78427,75023,78095,73431,70359,67287]],mX := 30016,mY := 70265 },{ d := 19,rate := 2304,bX := (-32),bY := (-32),free := [18,37,56,75],frozen := [],rX := [[2363,233999,244156,241084,241949,241084,244156,233999,0],[2722,53,2251,0,2567,53,2567,2260,2567],[2363,40462,33286,40462,31246,40462,33286,40462,0],[8608,8302,2041,8092,6554,8146,0,7315,10815]],rY := [[2439,235068,243101,240029,243018,240029,243101,235068,0],[388,0,306,73,388,73,384,78,384],[2439,41532,34355,41527,32316,41527,34355,41532,0],[6793,6487,1262,6482,6797,6482,0,6482,6793]],pX := [[0],[2363,233999,244156,241084,241949,241084,244156,233999,0],[5085,236721,246878,244209,246407,244156,246878,244209,246723,246416,246723,244209,246723,246416,246723,236566,2567],[7448,239084,277183,287340,284671,287340,284671,287340,284671,287340,286878,287340,286878,287340,286878,287185,286878,287185,286878,287185,286878,287185,277028,236566,2567],[16056,247692,285791,295948,295642,295948,295642,295948,295642,295948,295642,298155,295642,298155,295642,298155,295487,298155,297693,298155,297693,298155,297693,298000,297693,298000,297693,298000,297693,298000,287843,247381,13382]],pY := [[0],[2439,235068,243101,240029,243018,240029,243101,235068,0],[2827,235456,243489,243101,243407,243174,243489,243174,243485,243179,243489,243174,243485,243179,243485,235452,384],[5266,237895,276988,285021,284633,285016,284706,285021,284706,285021,284711,285021,284706,285021,284711,285017,284711,285021,284706,285017,284711,285017,276984,235452,384],[12059,244688,283781,291814,291508,291809,291503,291818,291508,291814,291508,291818,291508,291818,291508,291818,291504,291818,291508,291814,291508,291818,291504,291814,291508,291814,291499,291810,291504,291810,283777,242245,7177]],mX := 295487,mY := 291504 },{ d := 20,rate := 1024,bX := (-18),bY := (-32),free := [19,39],frozen := [59,79],rX := [[92692,80404,68116,55828,33241,28672,16384,4096,0],[92692,88596,76308,64020,49152,36864,24576,12288,0]],rY := [[262144,200704,147456,102400,65536,36864,16384,4096,0],[262144,200704,147456,102400,65536,36864,16384,4096,0]],pX := [[0],[92692,80404,68116,55828,33241,28672,16384,4096,0],[185384,181288,169000,156712,144424,132136,119848,104980,92692,88596,76308,64020,49152,36864,24576,12288,0]],pY := [[0],[262144,200704,147456,102400,65536,36864,16384,4096,0],[524288,462848,409600,364544,327680,299008,278528,266240,262144,200704,147456,102400,65536,36864,16384,4096,0]],mX := 88596,mY := 0 },{ d := 21,rate := 1536,bX := (-24),bY := (-24),free := [20,41,62],frozen := [],rX := [[25197,16690,12289,262,6760,0,10546,16690,22834],[20795,12759,6615,471,1087,0,6144,12288,17160],[19708,20323,14179,6144,0,6144,12288,18432,16073]],rY := [[22878,15411,8001,315,5435,0,8001,14295,20439],[21447,15097,8953,0,4004,426,6570,13980,20124],[17442,19754,13610,6144,0,6144,12288,19698,16120]],pX := [[0],[25197,16690,12289,262,6760,0,10546,16690,22834],[45992,37956,33084,25668,27555,25197,31341,37485,43629,35593,29449,23305,23921,22834,28978,35122,39994],[65700,66315,60171,53407,47263,52136,58280,64424,63337,63952,57808,49773,43629,49773,55917,62061,59702,60317,54173,46138,41266,47410,53554,58426,56067]],pY := [[0],[22878,15411,8001,315,5435,0,8001,14295,20439],[44325,37975,31831,24364,26882,23304,29448,36858,43002,35536,29392,20439,25559,21981,28275,34419,40563],[61767,64079,57935,51585,45441,50469,56613,64023,60445,62756,56612,49146,43002,49146,56556,62700,59122,60317,54173,46707,41679,47973,54117,60261,56683]],mX := 43629,mY := 43002 },{ d := 22,rate := 1280,bX := (-24),bY := (-24),free := [21,43,65],frozen := [],rX := [[12572,13717,8597,1407,0,3477,8597,13717,12310],[13717,10502,5382,262,1407,0,5120,10240,13717],[29077,25600,20480,5120,0,5120,20480,25600,28815]],rY := [[19609,19451,14331,0,6005,9211,14331,19451,19294],[13762,10556,5436,316,158,0,5120,10240,10398],[25757,25600,20480,5120,0,5120,17116,22236,25442]],pX := [[0],[12572,13717,8597,1407,0,3477,8597,13717,12310],[26289,27434,24219,19099,13979,17194,22314,27434,26289,27434,22314,15124,13717,18837,23957,27434,26027],[55366,56511,53296,49819,44699,46271,51391,56511,55366,56511,53034,47914,42794,47914,53034,56511,55104,56249,51129,43939,44437,49557,53034,56249,54842]],pY := [[0],[19609,19451,14331,0,6005,9211,14331,19451,19294],[33371,33213,30007,24887,19767,22973,28093,33213,33056,29850,24730,19610,19452,24571,29691,29849,29692],[59128,58971,58813,55607,50487,48730,53850,58970,58813,58656,55450,50330,45210,50329,55449,58655,58498,55292,50172,45052,46807,51927,55133,55291,55134]],mX := 42794,mY := 45210 },{ d := 23,rate := 2816,bX := (-24),bY := (-24),free := [22,45,68],frozen := [],rX := [[2363,255502,270520,272225,265057,272225,270520,255502,0],[2363,112142,107708,109413,110437,109413,107708,112142,0],[2363,61966,50021,59237,53093,59237,57532,61966,0]],rY := [[2439,256572,268860,270565,266126,270565,268860,256572,0],[2439,113212,108773,110478,111506,110478,108773,113212,0],[2438,63035,58596,60302,54162,60302,51771,63035,0]],pX := [[0],[2363,255502,270520,272225,265057,272225,270520,255502,0],[4726,257865,367644,382662,384367,379933,384367,382662,381638,382662,384367,379933,384367,382662,367644,255502,0],[7089,260228,370007,429610,444628,446333,441899,446333,444628,443604,444628,446333,441899,446333,444628,443604,444628,446333,441899,446333,444628,429610,367644,255502,0]],pY := [[0],[2439,256572,268860,270565,266126,270565,268860,256572,0],[4878,259011,369784,382072,383777,379338,383777,382072,381043,382072,383777,379338,383777,382072,369784,256572,0],[7316,261449,372222,432819,445107,446812,442374,446812,445107,444079,445107,446812,442374,446812,445107,444079,445107,446812,442374,446812,445107,432819,369784,256572,0]],mX := 441899,mY := 442374 },{ d := 24,rate := 1024,bX := (-24),bY := (-8),free := [23,47],frozen := [71],rX := [[65536,36864,16384,4096,0,4096,16384,28672,9981],[84227,55555,35075,16384,4096,0,4096,16384,28672]],rY := [[0,32087,60759,56663,60759,73047,93527,114007,142679],[0,20480,16384,20480,32768,53248,81920,110592,142679]],pX := [[0],[65536,36864,16384,4096,0,4096,16384,28672,9981],[149763,121091,100611,88323,84227,88323,100611,112899,94208,65536,45056,32768,28672,32768,45056,57344,38653]],pY := [[0],[0,32087,60759,56663,60759,73047,93527,114007,142679],[0,32087,60759,81239,77143,81239,93527,114007,142679,174766,203438,199342,203438,215726,236206,256686,285358]],mX := 28672,mY := 77143 },{ d := 25,rate := 2560,bX := (-24),bY := (-24),free := [24,49,74],frozen := [],rX := [[2363,47678,37438,45359,37167,45359,38080,47631,0],[10482,3203,10482,271,8163,0,9550,2272,10464],[21411,13219,21140,10240,0,10240,20480,13202,20480]],rY := [[2439,48700,39873,46376,38236,46423,38460,48700,0],[10499,2358,8861,35,6538,0,8814,2276,8861],[25065,18526,25030,10240,0,10240,24806,16842,25030]],pX := [[0],[2363,47678,37438,45359,37167,45359,38080,47631,0],[12845,58160,50881,58160,48562,55841,48562,58113,50834,58142,47902,55823,47631,57181,49903,58095,10464],[34256,79571,72292,79571,72021,79300,69973,79524,72245,79553,71974,79282,69043,78593,71315,79506,71344,79235,69025,77661,70383,78575,71297,78575,30944]],pY := [[0],[2439,48700,39873,46376,38236,46423,38460,48700,0],[12938,59199,51058,57561,48735,56922,48959,59199,51058,57561,48735,55238,48700,57514,50976,57561,8861],[38003,84264,77725,84229,76088,82591,75448,84264,77725,84229,76088,82591,73765,84005,76041,84229,76088,82591,73765,82320,75782,82544,76006,82591,33891]],mX := 69043,mY := 73765 },{ d := 26,rate := 1536,bX := (-24),bY := (-24),free := [25,51,77],frozen := [],rX := [[35951,34155,15723,9579,7784,0,15723,34155,35688],[27905,26110,7940,1796,0,1534,7678,26110,27905],[49605,47810,24576,6144,0,6144,24576,47810,49343]],rY := [[27940,26101,7669,1525,0,1525,7669,26101,24261],[27940,26415,7983,1839,0,1524,7668,26100,24576],[51070,52594,24576,6144,0,6144,24576,49231,50755]],pX := [[0],[35951,34155,15723,9579,7784,0,15723,34155,35688],[63856,62061,60265,42095,35951,37485,43629,62061,63856,62060,43628,37484,35689,41833,60265,62060,63593],[113461,111666,109871,108075,89905,87090,93234,111666,113461,111666,109870,91438,85295,91439,109871,111666,113199,111403,92971,86827,89643,108075,109870,111403,112936]],pY := [[0],[27940,26101,7669,1525,0,1525,7669,26101,24261],[55880,54355,52516,34084,27940,29465,35609,54041,52516,50677,32245,26101,27625,33769,52201,50677,48837],[106950,108474,106949,105110,86678,80535,86679,105111,106635,105110,103271,84839,78696,84840,103272,104796,103271,101432,83000,76856,83000,101432,102956,101432,99592]],mX := 85295,mY := 78696 },{ d := 27,rate := 2304,bX := (-24),bY := (-24),free := [26,53,80],frozen := [],rX := [[16184,12948,9710,494,3236,0,9216,14373,17115],[12948,15690,6474,3236,0,2742,7899,17115,13879],[16184,12948,9710,494,3236,0,9216,7899,17115]],rY := [[17124,12402,9522,306,4722,0,9216,10305,14720],[12402,16818,7602,4722,0,4416,5505,14721,9999],[17124,12403,9523,307,4722,0,9216,10306,14721]],pX := [[0],[16184,12948,9710,494,3236,0,9216,14373,17115],[29132,31874,28638,25400,16184,18926,24083,33299,30063,32805,23589,20351,17115,26331,31488,34230,30994],[45316,48058,44822,41586,38348,35110,40267,49483,46247,48989,45753,42515,33299,42515,47672,50414,47178,49920,40704,37466,40704,43446,48603,51345,48109]],pY := [[0],[17124,12402,9522,306,4722,0,9216,10305,14720],[29526,33942,29220,26340,17124,21540,22629,31845,27123,31538,22322,19443,14721,23937,25026,29441,24719],[46650,51066,46345,43465,38743,38664,39753,48969,44248,48663,43941,41061,31846,41061,42151,46566,41844,46259,37043,34164,34243,38658,39747,44162,39440]],mX := 33299,mY := 31846 },{ d := 28,rate := 1536,bX := (-16),bY := (-16),free := [27,55],frozen := [],rX := [[350,6494,11656,12454,6310,10662,9317,3173,0],[12454,9281,3137,1792,6144,0,798,5960,12104]],rY := [[348,6492,12636,18780,12636,17844,11700,6144,0],[18780,12636,7080,936,6144,0,6144,12288,18432]],pX := [[0],[350,6494,11656,12454,6310,10662,9317,3173,0],[12804,18948,24110,24908,21735,23116,21771,18598,12454,18598,23760,24558,18414,22766,21421,15277,12104]],pY := [[0],[348,6492,12636,18780,12636,17844,11700,6144,0],[19128,25272,31416,37560,31416,36624,30480,24924,18780,24924,31068,37212,31068,36276,30132,24576,18432]],mX := 12454,mY := 18780 },{ d := 29,rate := 3584,bX := (-16),bY := (-16),free := [28,57],frozen := [],rX := [[0,312531,326867,341203,339155,341203,326867,288979,326867],[0,145619,131283,116947,118995,116947,131283,145619,159955]],rY := [[2439,292412,330300,344636,342588,344636,330300,315964,0],[2439,149051,134715,120379,122427,120379,134715,149051,0]],pX := [[0],[0,312531,326867,341203,339155,341203,326867,288979,326867],[0,312531,458150,472486,486822,484774,486822,472486,458150,472486,486822,501158,499110,501158,486822,472486,486822]],pY := [[0],[2439,292412,330300,344636,342588,344636,330300,315964,0],[4878,294851,441463,479351,493687,491639,493687,479351,465015,479351,493687,491639,493687,479351,465015,315964,0]],mX := 458150,mY := 465015 },{ d := 30,rate := 1024,bX := (-16),bY := (-16),free := [29],frozen := [59],rX := [[262144,200704,147456,102400,65536,36864,16384,4096,0]],rY := [[262144,200704,147456,102400,65536,36864,16384,4096,0]],pX := [[0],[262144,200704,147456,102400,65536,36864,16384,4096,0]],pY := [[0],[262144,200704,147456,102400,65536,36864,16384,4096,0]],mX := 0,mY := 0 },{ d := 31,rate := 3840,bX := (-16),bY := (-16),free := [30,61],frozen := [],rX := [[0,274643,302291,317651,313555,317651,302291,274643,302291],[0,131283,115923,100563,104659,100563,115923,131283,158931]],rY := [[2439,290364,305724,321084,316988,321084,305724,290364,0],[0,132276,116916,101556,105652,101556,116916,132276,147636]],pX := [[0],[0,274643,302291,317651,313555,317651,302291,274643,302291],[0,274643,405926,433574,448934,444838,448934,433574,418214,433574,461222,476582,472486,476582,461222,433574,461222]],pY := [[0],[2439,290364,305724,321084,316988,321084,305724,290364,0],[2439,290364,422640,438000,453360,449264,453360,438000,422640,438000,453360,468720,464624,468720,453360,438000,147636]],mX := 418214,mY := 422640 },{ d := 32,rate := 2048,bX := (-16),bY := (-16),free := [31,63],frozen := [],rX := [[83148,74956,59855,51663,36192,28000,16384,8192,0],[83148,74956,63340,55148,39677,31485,16384,8192,0]],rY := [[0,3987,12179,17224,25416,26255,34447,39492,46963],[0,7471,12516,20708,21547,29739,34784,42976,46963]],pX := [[0],[83148,74956,59855,51663,36192,28000,16384,8192,0],[166296,158104,149912,138296,130104,115003,106811,91340,83148,74956,63340,55148,39677,31485,16384,8192,0]],pY := [[0],[0,3987,12179,17224,25416,26255,34447,39492,46963],[0,7471,12516,20708,25416,32887,37932,46124,46963,55155,60200,68392,72379,77423,82468,89939,93926]],mX := 83148,mY := 46963 },{ d := 33,rate := 2560,bX := (-16),bY := (-16),free := [32,65],frozen := [],rX := [[3390,13630,23870,54590,61440,51200,20480,10240,0],[61440,51200,20480,10240,0,6850,17090,47810,58050]],rY := [[82,10322,20562,51282,61440,51200,20480,10240,0],[61440,51200,19085,10240,0,10158,20398,51118,61358]],pX := [[0],[3390,13630,23870,54590,61440,51200,20480,10240,0],[64830,75070,85310,116030,122880,112640,102400,71680,61440,71680,102400,112640,119490,109250,78530,68290,58050]],pY := [[0],[82,10322,20562,51282,61440,51200,20480,10240,0],[61522,71762,82002,112722,122880,112640,102400,71680,61440,71680,102400,112640,122798,112558,81838,71598,61358]],mX := 61440,mY := 61440 },{ d := 34,rate := 2048,bX := (-16),bY := (-16),free := [33,67],frozen := [],rX := [[0,8192,16384,8192,10746,7930,16122,8192,0],[23870,15678,7748,15940,13124,15678,0,15678,23870]],rY := [[3355,11547,16424,8232,10674,7921,16113,8192,0],[27561,19369,11448,19640,16887,19329,0,16014,24206]],pX := [[0],[0,8192,16384,8192,10746,7930,16122,8192,0],[23870,32062,40254,32062,34616,32324,39992,32062,23870,32062,40254,32062,34616,31800,39992,32062,23870]],pY := [[0],[3355,11547,16424,8232,10674,7921,16113,8192,0],[30916,39108,43985,35793,38235,36064,43674,35753,27561,35753,40630,35442,34880,32127,40319,32398,24206]],mX := 23870,mY := 27561 },{ d := 35,rate := 3072,bX := (-16),bY := (-16),free := [34,69],frozen := [],rX := [[3390,15678,10691,42399,37634,42137,24576,12288,0],[42399,30111,12550,262,4765,0,12288,26721,39009]],rY := [[82,12370,24658,42490,36346,42175,7963,12288,0],[42490,30202,12603,315,6144,0,12288,30120,42408]],pX := [[0],[3390,15678,10691,42399,37634,42137,24576,12288,0],[45789,58077,53090,84798,80033,84536,72248,54687,42399,54687,69120,81408,76643,81146,63585,51297,39009]],pY := [[0],[82,12370,24658,42490,36346,42175,7963,12288,0],[42572,54860,67148,84980,78836,84665,72377,54778,42490,54778,72610,84898,78754,84583,50371,54696,42408]],mX := 42399,mY := 42490 },{ d := 36,rate := 1536,bX := (-16),bY := 0,free := [35],frozen := [71],rX := [[393216,301056,221184,153600,98304,55296,24576,6144,0]],rY := [[0,6144,24576,55296,98304,153600,221184,301056,393216]],pX := [[0],[393216,301056,221184,153600,98304,55296,24576,6144,0]],pY := [[0],[0,6144,24576,55296,98304,153600,221184,301056,393216]],mX := 0,mY := 0 },{ d := 37,rate := 4608,bX := (-16),bY := (-16),free := [36,73],frozen := [],rX := [[0,231635,250067,246995,258259,256211,250067,231635,213203],[45056,26624,8192,2048,0,11264,8192,26624,45056]],rY := [[0,232629,251061,247989,259253,247989,251061,232629,251061],[0,89268,70836,73908,62644,73908,70836,89268,107700]],pX := [[0],[0,231635,250067,246995,258259,256211,250067,231635,213203],[45056,276691,295123,292051,303315,301267,295123,276691,258259,276691,295123,292051,303315,301267,295123,276691,258259]],pY := [[0],[0,232629,251061,247989,259253,247989,251061,232629,251061],[0,232629,321897,340329,337257,348521,337257,340329,321897,340329,358761,355689,366953,355689,358761,340329,358761]],mX := 258259,mY := 321897 },{ d := 38,rate := 2304,bX := (-16),bY := (-16),free := [37,75],frozen := [],rX := [[2207,11423,18552,9336,17367,9020,18236,9020,0],[18552,9532,316,9532,1185,9216,0,7129,16345]],rY := [[2439,9294,18510,9531,18432,9216,18432,9216,0],[18510,9294,78,9294,78,8979,0,9216,16071]],pX := [[0],[2207,11423,18552,9336,17367,9020,18236,9020,0],[20759,29975,37104,28084,35919,28084,36788,27768,18552,27768,34897,27452,33712,25365,34581,25365,16345]],pY := [[0],[2439,9294,18510,9531,18432,9216,18432,9216,0],[20949,27804,37020,28041,36942,27804,36942,27726,18510,27726,34581,27648,34503,27648,34503,25287,16071]],mX := 18552,mY := 18510 },{ d := 39,rate := 3072,bX := (-16),bY := (-16),free := [38,77],frozen := [],rX := [[3390,15678,27966,64830,101694,61440,24576,12288,0],[101694,89406,49152,12288,0,12288,49152,86016,98304]],rY := [[82,12370,24658,61522,73728,61440,24576,12288,0],[73728,61440,24576,12288,0,12206,24494,61358,73646]],pX := [[0],[3390,15678,27966,64830,101694,61440,24576,12288,0],[105084,117372,129660,166524,203388,191100,150846,113982,101694,113982,150846,187710,199998,159744,122880,110592,98304]],pY := [[0],[82,12370,24658,61522,73728,61440,24576,12288,0],[73810,86098,98386,135250,147456,135168,122880,86016,73728,86016,122880,135168,147374,135086,98222,85934,73646]],mX := 101694,mY := 73728 },{ d := 40,rate := 2048,bX := (-2),bY := (-16),free := [39],frozen := [79],rX := [[8192,0,8192,32768,73728,131072,204800,294912,401408]],rY := [[524288,401408,294912,204800,131072,73728,32768,8192,0]],pX := [[0],[8192,0,8192,32768,73728,131072,204800,294912,401408]],pY := [[0],[524288,401408,294912,204800,131072,73728,32768,8192,0]],mX := 0,mY := 0 }
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem c63_ok_check : checkS1Any c63_n shared_phiL shared_wL c63_pins c63_sc c63_rows c63_cols c63_forbMs c63_bands c63_menus = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem c63_ok_cap : decide (totalCap c63_n c63_sc shared_phiL c63_rows c63_cols c63_bands < c63_sc * (4 * ((c63_target : Int) + 1))) = true := by rfl

def c71_n : Nat := 9
def c71_target : Nat := 298863
def c71_sc : Int := 32
def c71_pins : List (Nat × Nat) := [(59,0),(71,8),(79,71)]
set_option maxRecDepth 200000 in
def c71_rows : List Int := [1002092,1022572,1030115,1050595,1036515,1096493,1037795,1062300,1026592,1104747,912411,1201808,920091,1106126,1153524,1139886,891676,1233694,919896,1197284,1145611,1112861,900498,1295849,1076598,1124004,1157248,1234436,861709,1288928,876301,1203982,1149049,1103980,1189128,1244841,914463,1130634,1160229,1237886,1002092,1311022,1002092,1185183,1256459,1021478,1002092,1327638,1037795,1224360,1057577,1203016,1002092,1312642,1103426,1295249,1082153,998195,1002092,1839104,1002092,1009971,1253250,1208539,1107474,1318722,1002092,1181169,1064483,1334220,1002092,1765376,1002092,1045299,1266478,1211785,1106962,1332549,1002092,1283200,1157402]
set_option maxRecDepth 200000 in
def c71_cols : List Int := [0,(-318315),(-529408),(-635237),(-667138),(-635233),(-528726),(-318720),0,(-314016),(-598726),(-757611),(-839393),(-863706),(-839393),(-757611),(-598726),(-318502),(-529132),(-757611),(-885731),(-943715),(-960620),(-943715),(-885731),(-757611),(-528080),(-635229),(-839369),(-943715),(-981356),(-991724),(-981356),(-943715),(-839395),(-635227),(-667137),(-863706),(-960620),(-991724),(-1002092),(-991724),(-960620),(-863706),(-667135),(-634931),(-839395),(-943715),(-981356),(-991724),(-981356),(-943715),(-839395),(-634929),(-528431),(-757611),(-885731),(-943715),(-960620),(-943715),(-885731),(-757611),(-527379),(-318145),(-598535),(-757611),(-839389),(-863706),(-839389),(-757611),(-598535),0,8221,(-318236),(-527785),(-635233),(-667134),(-635229),(-525141),(-318177),0]
set_option maxRecDepth 200000 in
def c71_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 200000 in
def c71_menus : List (List (Nat × Nat)) := [
  [],[],[],[],[],[(0,0)],[],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(0,1),(5,0)],[(6,0)],[(7,0)],[(8,0)],[(1,1),(9,0)],[(10,0)],[(0,2),(2,1),(11,0)],[(12,0)],[(3,1),(13,0)],[(14,0)],[(4,1),(15,0)],[(16,0)],[(0,3),(1,2),(5,1),(17,0)],[(18,0)],[(6,1),(19,0)],[(2,2),(20,0)],[(7,1),(21,0)],[(22,0)],[(0,4),(3,2),(8,1),(23,0)],[(24,0)],[(1,3),(9,1),(25,0)],[(4,2),(26,0)],[(10,1),(27,0)],[(28,0)],[(0,5),(2,3),(5,2),(11,1),(29,0)],[(30,0)],[(12,1),(31,0)],[(6,2),(32,0)],[(1,4),(3,3),(13,1),(33,0)],[],[(0,6),(7,2),(14,1)],[],[(4,3),(15,1)],[(2,4),(8,2)],[(16,1)],[],[(0,7),(1,5),(5,3),(9,2),(17,1)],[],[(3,4),(18,1)],[(10,2)],[(6,3),(19,1)],[],[(0,8),(2,5),(11,2),(20,1)],[(4,4)],[(1,6),(7,3),(21,1)],[(12,2)],[(22,1)],[],[],[],[(24,1)],[(2,6),(14,2)],[(1,7),(9,3),(25,1)],[(6,4)],[(0,9),(4,5),(15,2),(26,1)],[],[(10,3),(27,1)],[(16,2)],[(3,5),(7,4),(28,1)],[],[],[],[(30,1)],[(8,3),(18,2)],[(12,3),(31,1)],[(4,6)],[(0,10),(6,5),(19,2),(32,1)],[],[],[(2,7),(20,2)]
]
set_option maxRecDepth 200000 in
def c71_bands : List Band1 := [
  { d := 6,rate := 64,bX := (-104),bY := (-88),free := [5,11,17,23,29,35,41,47,53,65,77],frozen := [59,71],rX := [[0,36,72,108,144,180,216,252,288],[0,36,72,108,144,180,216,252,288],[0,36,72,108,144,180,216,252,288],[0,36,72,108,144,180,216,252,288],[0,36,72,108,144,180,216,252,288],[0,36,72,108,144,180,216,252,288],[0,36,72,108,144,180,216,252,288],[0,36,72,108,144,180,216,252,288],[0,36,72,108,144,180,216,252,288],[0,36,72,108,144,180,216,252,288],[0,36,72,108,144,180,216,252,288]],rY := [[0,48,96,144,192,240,288,336,384],[0,48,96,144,192,240,288,336,384],[0,48,96,144,192,240,288,336,384],[0,48,96,144,192,240,288,336,384],[0,48,96,144,192,240,288,336,384],[0,48,96,144,192,240,288,336,384],[0,48,96,144,192,240,288,336,384],[0,48,96,144,192,240,288,336,384],[0,48,96,144,192,240,288,336,384],[0,48,96,144,192,240,288,336,384],[0,48,96,144,192,240,288,336,384]],pX := [[0],[0,36,72,108,144,180,216,252,288],[0,36,72,108,144,180,216,252,288,324,360,396,432,468,504,540,576],[0,36,72,108,144,180,216,252,288,324,360,396,432,468,504,540,576,612,648,684,720,756,792,828,864],[0,36,72,108,144,180,216,252,288,324,360,396,432,468,504,540,576,612,648,684,720,756,792,828,864,900,936,972,1008,1044,1080,1116,1152],[0,36,72,108,144,180,216,252,288,324,360,396,432,468,504,540,576,612,648,684,720,756,792,828,864,900,936,972,1008,1044,1080,1116,1152,1188,1224,1260,1296,1332,1368,1404,1440],[0,36,72,108,144,180,216,252,288,324,360,396,432,468,504,540,576,612,648,684,720,756,792,828,864,900,936,972,1008,1044,1080,1116,1152,1188,1224,1260,1296,1332,1368,1404,1440,1476,1512,1548,1584,1620,1656,1692,1728],[0,36,72,108,144,180,216,252,288,324,360,396,432,468,504,540,576,612,648,684,720,756,792,828,864,900,936,972,1008,1044,1080,1116,1152,1188,1224,1260,1296,1332,1368,1404,1440,1476,1512,1548,1584,1620,1656,1692,1728,1764,1800,1836,1872,1908,1944,1980,2016],[0,36,72,108,144,180,216,252,288,324,360,396,432,468,504,540,576,612,648,684,720,756,792,828,864,900,936,972,1008,1044,1080,1116,1152,1188,1224,1260,1296,1332,1368,1404,1440,1476,1512,1548,1584,1620,1656,1692,1728,1764,1800,1836,1872,1908,1944,1980,2016,2052,2088,2124,2160,2196,2232,2268,2304],[0,36,72,108,144,180,216,252,288,324,360,396,432,468,504,540,576,612,648,684,720,756,792,828,864,900,936,972,1008,1044,1080,1116,1152,1188,1224,1260,1296,1332,1368,1404,1440,1476,1512,1548,1584,1620,1656,1692,1728,1764,1800,1836,1872,1908,1944,1980,2016,2052,2088,2124,2160,2196,2232,2268,2304,2340,2376,2412,2448,2484,2520,2556,2592],[0,36,72,108,144,180,216,252,288,324,360,396,432,468,504,540,576,612,648,684,720,756,792,828,864,900,936,972,1008,1044,1080,1116,1152,1188,1224,1260,1296,1332,1368,1404,1440,1476,1512,1548,1584,1620,1656,1692,1728,1764,1800,1836,1872,1908,1944,1980,2016,2052,2088,2124,2160,2196,2232,2268,2304,2340,2376,2412,2448,2484,2520,2556,2592,2628,2664,2700,2736,2772,2808,2844,2880],[0,36,72,108,144,180,216,252,288,324,360,396,432,468,504,540,576,612,648,684,720,756,792,828,864,900,936,972,1008,1044,1080,1116,1152,1188,1224,1260,1296,1332,1368,1404,1440,1476,1512,1548,1584,1620,1656,1692,1728,1764,1800,1836,1872,1908,1944,1980,2016,2052,2088,2124,2160,2196,2232,2268,2304,2340,2376,2412,2448,2484,2520,2556,2592,2628,2664,2700,2736,2772,2808,2844,2880,2916,2952,2988,3024,3060,3096,3132,3168]],pY := [[0],[0,48,96,144,192,240,288,336,384],[0,48,96,144,192,240,288,336,384,432,480,528,576,624,672,720,768],[0,48,96,144,192,240,288,336,384,432,480,528,576,624,672,720,768,816,864,912,960,1008,1056,1104,1152],[0,48,96,144,192,240,288,336,384,432,480,528,576,624,672,720,768,816,864,912,960,1008,1056,1104,1152,1200,1248,1296,1344,1392,1440,1488,1536],[0,48,96,144,192,240,288,336,384,432,480,528,576,624,672,720,768,816,864,912,960,1008,1056,1104,1152,1200,1248,1296,1344,1392,1440,1488,1536,1584,1632,1680,1728,1776,1824,1872,1920],[0,48,96,144,192,240,288,336,384,432,480,528,576,624,672,720,768,816,864,912,960,1008,1056,1104,1152,1200,1248,1296,1344,1392,1440,1488,1536,1584,1632,1680,1728,1776,1824,1872,1920,1968,2016,2064,2112,2160,2208,2256,2304],[0,48,96,144,192,240,288,336,384,432,480,528,576,624,672,720,768,816,864,912,960,1008,1056,1104,1152,1200,1248,1296,1344,1392,1440,1488,1536,1584,1632,1680,1728,1776,1824,1872,1920,1968,2016,2064,2112,2160,2208,2256,2304,2352,2400,2448,2496,2544,2592,2640,2688],[0,48,96,144,192,240,288,336,384,432,480,528,576,624,672,720,768,816,864,912,960,1008,1056,1104,1152,1200,1248,1296,1344,1392,1440,1488,1536,1584,1632,1680,1728,1776,1824,1872,1920,1968,2016,2064,2112,2160,2208,2256,2304,2352,2400,2448,2496,2544,2592,2640,2688,2736,2784,2832,2880,2928,2976,3024,3072],[0,48,96,144,192,240,288,336,384,432,480,528,576,624,672,720,768,816,864,912,960,1008,1056,1104,1152,1200,1248,1296,1344,1392,1440,1488,1536,1584,1632,1680,1728,1776,1824,1872,1920,1968,2016,2064,2112,2160,2208,2256,2304,2352,2400,2448,2496,2544,2592,2640,2688,2736,2784,2832,2880,2928,2976,3024,3072,3120,3168,3216,3264,3312,3360,3408,3456],[0,48,96,144,192,240,288,336,384,432,480,528,576,624,672,720,768,816,864,912,960,1008,1056,1104,1152,1200,1248,1296,1344,1392,1440,1488,1536,1584,1632,1680,1728,1776,1824,1872,1920,1968,2016,2064,2112,2160,2208,2256,2304,2352,2400,2448,2496,2544,2592,2640,2688,2736,2784,2832,2880,2928,2976,3024,3072,3120,3168,3216,3264,3312,3360,3408,3456,3504,3552,3600,3648,3696,3744,3792,3840],[0,48,96,144,192,240,288,336,384,432,480,528,576,624,672,720,768,816,864,912,960,1008,1056,1104,1152,1200,1248,1296,1344,1392,1440,1488,1536,1584,1632,1680,1728,1776,1824,1872,1920,1968,2016,2064,2112,2160,2208,2256,2304,2352,2400,2448,2496,2544,2592,2640,2688,2736,2784,2832,2880,2928,2976,3024,3072,3120,3168,3216,3264,3312,3360,3408,3456,3504,3552,3600,3648,3696,3744,3792,3840,3888,3936,3984,4032,4080,4128,4176,4224]],mX := 1872,mY := 2112 },{ d := 8,rate := 128,bX := (-66),bY := (-48),free := [7,15,23,31,39,47,55,63],frozen := [71,79],rX := [[0,16476,11898,16498,16485,16498,11898,16472,636],[8392,8379,8366,8353,8340,6217,4480,2088,0],[20755,19935,24998,9357,0,9357,24946,21600,24920],[3777,3764,1498,3738,0,3712,1315,3686,3673],[53889,53876,46326,30490,0,3863,20740,22150,6314],[64087,64074,48626,15502,0,13454,43957,63996,63983],[23197,18136,23171,9358,0,9709,23119,16790,23093],[2051,2038,1526,2012,0,1986,1474,1960,1947]],rY := [[0,17877,17357,17897,16486,17897,17357,17877,599],[8286,8250,8286,8230,8286,6214,4143,2071,0],[23425,17180,21003,7699,0,9647,23425,23389,23425],[4063,3103,4063,4063,0,4063,3439,3103,4063],[58948,58948,42844,15939,1379,4530,19351,17279,0],[69335,66381,46898,13843,0,12682,46524,68022,69335],[23137,19125,23137,9626,0,10460,23137,18013,23137],[512,512,512,512,0,512,0,512,512]],pX := [[0],[0,16476,11898,16498,16485,16498,11898,16472,636],[8392,24868,24855,24890,24877,24890,24877,24864,24851,24838,24825,24812,22689,20952,18560,16472,636],[29147,45623,45610,49866,49853,49888,49875,49888,49875,49862,49849,49836,49823,49810,49797,49784,49771,49758,49745,49732,47609,45872,43480,41392,25556],[32924,49400,49387,53643,53630,53665,53652,53665,53652,53639,53626,53613,53600,53587,53574,53561,53548,53535,53522,53509,53496,53483,53470,53457,53444,53431,53418,53405,51282,49545,47153,45065,29229],[86813,103289,103276,107532,107519,107554,107541,107554,107541,107528,107515,107502,107489,107476,107463,107450,107437,107424,107411,107398,107385,107372,107359,107346,107333,107320,107307,107294,107281,105158,103421,101029,98941,91391,75555,73432,71695,69303,67215,51379,35543],[150900,167376,167363,171619,171606,171641,171628,171641,171628,171615,171602,171589,171576,171563,171550,171537,171524,171511,171498,171485,171472,171459,171446,171433,171420,171407,171394,171381,171368,171355,171342,171329,171316,171303,171290,171277,171264,169141,167404,165012,162924,155374,139538,137415,135678,133286,131198,115362,99526],[174097,190573,190560,194816,194803,194838,194825,194838,194825,194812,194799,194786,194773,194760,194747,194734,194721,194708,194695,194682,194669,194656,194643,194630,194617,194604,194591,194578,194565,194552,194539,194526,194513,194500,194487,194474,194461,194448,194435,194422,194409,194396,194383,194370,194357,192234,190497,188105,186017,178467,162631,160508,158771,156379,154291,138455,122619],[176148,192624,192611,196867,196854,196889,196876,196889,196876,196863,196850,196837,196824,196811,196798,196785,196772,196759,196746,196733,196720,196707,196694,196681,196668,196655,196642,196629,196616,196603,196590,196577,196564,196551,196538,196525,196512,196499,196486,196473,196460,196447,196434,196421,196408,196395,196382,196369,196356,196343,196330,196317,196304,194181,192444,190052,187964,180414,164578,162455,160718,158326,156238,140402,124566]],pY := [[0],[0,17877,17357,17897,16486,17897,17357,17877,599],[8286,26163,26127,26183,26147,26183,26147,26183,26127,26183,26107,26163,24091,22020,19948,17877,599],[31711,49588,49552,49608,49572,49608,49572,49608,49552,49608,49572,49608,49572,49608,49572,49608,49572,49608,49552,49588,47516,45445,43373,41302,24024],[35774,53651,53615,53671,53651,53671,53671,53671,53671,53671,53671,53671,53671,53671,53671,53671,53671,53671,53671,53671,53671,53671,53671,53671,53651,53671,53615,53651,51579,49508,47436,45365,28087],[94722,112599,112599,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112619,112599,112599,110527,108456,106384,104313,88209,70931,68859,66787,64716,62644,45366,28087],[164057,181934,181934,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181954,181934,181934,179862,177791,175719,173648,157544,140266,138194,136122,134051,131979,114701,97422],[187194,205071,205071,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205091,205071,205071,202999,200928,198856,196785,180681,163403,161331,159259,157188,155116,137838,120559],[187706,205583,205583,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205603,205583,205583,203511,201440,199368,197297,181193,163915,161843,159771,157700,155628,138350,121071]],mX := 196551,mY := 205603 },{ d := 9,rate := 192,bX := (-72),bY := (-56),free := [8,17,26,35,44,53,62,80],frozen := [71],rX := [[4,27232,26163,27496,27615,27496,26163,27228,0],[3825,2756,3556,2763,0,2701,3019,2869,2742],[1974,906,1623,1556,1437,1009,0,84,900],[10983,18863,46091,2843,0,46474,73702,96123,98809],[10630,6894,10361,4722,0,5023,9824,6267,9555],[31634,31484,29277,10538,0,10227,29293,30400,30560],[7133,5586,6865,3804,0,3669,6328,5560,6059],[1733,965,1465,1315,1196,768,0,160,659]],rY := [[2,27492,26512,27489,27614,27489,26512,27227,0],[3608,2629,3346,2946,0,2946,2821,2690,2558],[1769,789,1506,1375,1244,1113,645,0,719],[84857,83620,59009,31783,0,3970,31389,31258,17422],[10606,9626,10343,6303,0,6623,9818,9687,9556],[31430,31305,29248,10769,0,10510,28391,30517,30386],[7109,1414,6847,4087,0,4239,6322,1571,6059],[1555,787,1293,1161,1030,899,131,0,505]],pX := [[0],[4,27232,26163,27496,27615,27496,26163,27228,0],[3829,31057,29988,31321,31440,31321,31171,31053,30259,30784,30634,30515,30365,30247,30097,29970,2742],[5803,33031,31963,33295,33414,33295,33145,33027,32877,32758,32609,32490,32340,32221,32071,31953,31803,31684,31534,31415,31265,31147,30997,30870,3642],[16786,44014,51894,79122,78054,79386,79505,106733,129154,131840,130772,132104,132223,132104,131954,131836,131686,131567,131418,131299,131149,131030,130880,130762,130612,130493,130343,130224,130074,129956,129806,129679,102451],[27416,54644,62524,89752,88684,90016,90135,117363,139784,142470,141402,142734,142853,142734,142584,142466,142316,142197,142048,141929,141779,141660,141510,141392,141242,141123,140973,140854,140704,140586,140436,140317,140167,140048,139898,139780,139630,139511,139361,139234,112006],[59050,86278,94158,121386,121236,121650,121769,148997,171418,174104,173954,174368,174487,174368,174218,174100,173950,173831,173682,173563,173413,173294,173144,173026,172876,172757,172608,172489,172339,172220,172070,171952,171802,171683,171533,171414,171264,171146,170996,170877,170727,170608,170458,170340,170190,170071,169921,169794,142566],[66183,93411,101291,128519,128369,128783,128902,156130,178551,181237,181087,181501,181620,181501,181352,181233,181083,180965,180815,180696,180547,180428,180278,180159,180010,179891,179741,179622,179473,179354,179204,179085,178936,178817,178667,178548,178398,178280,178130,178011,177861,177742,177592,177474,177324,177205,177055,176936,176786,176668,176518,176399,176249,176130,175980,175853,148625],[67916,95144,103024,130252,130102,130516,130635,157863,180284,182970,182820,183234,183353,183234,183085,182966,182817,182698,182548,182430,182280,182161,182012,181893,181743,181624,181475,181356,181206,181087,180938,180819,180669,180550,180401,180282,180132,180013,179863,179745,179595,179476,179326,179207,179057,178939,178789,178670,178520,178401,178251,178133,177983,177864,177714,177595,177445,177327,177177,177058,176908,176789,176639,176512,149284]],pY := [[0],[2,27492,26512,27489,27614,27489,26512,27227,0],[3610,31100,30121,31097,31222,31097,30960,30835,30435,30573,30435,30310,30179,30048,29917,29785,2558],[5379,32869,31890,32866,32991,32866,32729,32604,32472,32342,32210,32079,31948,31817,31686,31554,31423,31292,31161,31030,30898,30767,30636,30504,3277],[90236,117726,116747,117723,117848,117723,117586,117461,117329,117199,117067,116936,116805,116674,116543,116411,116280,116149,116018,115887,115755,115624,115493,115361,114124,89513,62288,62156,62025,61894,61762,47926,20699],[100842,128332,127353,128329,128454,128329,128192,128067,127935,127805,127673,127542,127411,127280,127149,127017,126886,126755,126624,126493,126361,126230,126099,125967,125836,125705,125574,125443,125311,125180,125049,124917,123680,99069,71844,71712,71581,71450,71318,57482,30255],[132272,159762,159637,159759,159884,159759,159634,159497,159372,159240,159110,158978,158847,158716,158585,158454,158322,158191,158060,157929,157798,157666,157535,157404,157272,157141,157010,156879,156748,156616,156485,156354,156222,156091,155960,155829,155697,155566,155435,155303,154066,129455,102230,102098,101967,101836,101704,87868,60641],[139381,166871,166746,166868,166993,166868,166743,166606,166481,166349,166219,166087,165957,165825,165694,165563,165432,165301,165169,165038,164907,164776,164645,164513,164382,164251,164120,163988,163857,163726,163595,163463,163332,163201,163070,162938,162807,162676,162544,162413,162282,162151,162019,161888,161757,161625,161494,161362,160125,135514,108289,108158,108026,107895,107763,93927,66700],[140936,168426,168301,168423,168548,168423,168298,168161,168036,167904,167774,167642,167512,167380,167250,167118,166987,166856,166725,166594,166462,166331,166200,166069,165938,165806,165675,165544,165413,165281,165150,165019,164888,164756,164625,164494,164363,164231,164100,163969,163837,163706,163575,163444,163312,163181,163050,162918,162787,162656,162524,162393,162262,162130,161999,161867,160630,136019,108794,108663,108531,108400,108268,94432,67205]],mX := 180132,mY := 165413 },{ d := 10,rate := 128,bX := (-50),bY := (-48),free := [9,19,29,39,49,69],frozen := [59,79],rX := [[4,6926,7037,6683,6804,6916,7037,6926,0],[0,2628,9549,9661,12289,19210,26132,26244,26365],[17416,24338,21550,3056,0,20272,53636,56263,63185],[24912,25033,18108,0,11070,11192,11080,10969,4130],[4732,4843,3188,5477,0,5179,2534,5513,5635],[55934,55422,42105,14477,0,14477,41226,56325,56837]],rY := [[2,6915,7026,5480,6803,5480,7026,6915,0],[0,6913,21649,26452,26564,33477,37437,36768,37660],[22406,29319,21968,5365,0,21364,48753,69709,69820],[27882,27994,21079,14164,7249,7138,7026,6915,0],[4743,4854,3457,5478,0,5474,2822,5697,5630],[54659,54771,42205,14786,0,14786,41528,55213,55725]],pX := [[0],[4,6926,7037,6683,6804,6916,7037,6926,0],[4,6926,9554,16475,16587,19215,26136,33058,33170,33291,33402,33048,33169,33281,33402,33291,26365],[17420,24342,31264,33892,40813,40925,53640,60562,63190,70111,72739,79660,79772,86694,89321,96243,96355,96476,96587,96233,96354,96466,96587,96476,89550],[42332,49254,56176,58804,65725,65846,78552,85474,88102,95023,97651,104572,104693,111606,114233,121155,121276,121388,121509,121620,121266,121387,121499,121620,121509,114584,107658,107779,107668,107556,107445,100606,93680],[47064,53986,60908,63536,70457,70578,83284,90206,92834,99755,102383,109304,109425,116338,118965,125887,126008,126120,126632,126753,126865,126986,127097,126790,126911,127023,127144,127255,126901,127022,127134,127255,127144,120219,113293,113414,113303,113191,113080,106241,99315],[102998,109920,116842,119470,126391,126512,139218,146140,148768,155689,158317,165238,165359,172272,174899,181821,181942,182054,182566,182687,182799,182920,183031,182724,182845,182957,183469,183590,183702,183823,183934,183627,183748,183860,183981,184092,183738,183859,183971,184092,183981,177056,170130,170251,170140,170028,169917,163078,156152]],pY := [[0],[2,6915,7026,5480,6803,5480,7026,6915,0],[2,6915,21651,28564,33367,33479,40392,44352,44463,44575,44686,43571,44463,44352,44686,44575,37660],[22408,29321,44057,50970,57883,62686,62798,69711,76624,91360,98273,103076,103188,110101,114061,114172,114284,114395,114506,114172,114283,114395,114506,114395,107480],[50290,57203,71939,78852,85765,90568,90680,97593,104506,119242,126155,130958,131070,137983,141943,142055,142166,142278,142389,142500,142166,142277,142389,142500,142389,135474,128559,121644,121533,121421,121310,114395,107480],[55033,61946,76682,83595,90508,95311,95423,102336,109249,123985,130898,135701,135813,142726,146686,146798,146909,147421,147533,147644,147756,147867,147978,147863,147975,148086,148197,148130,147974,148086,148197,148130,148019,141104,134189,127274,127163,127051,126940,120025,113110],[109692,116605,131341,138254,145167,149970,150082,156995,163908,178644,185557,190360,190472,197385,201345,201457,201569,202080,202192,202304,202415,202527,202638,202749,202634,203146,203258,203369,203481,203592,203703,203588,203700,203811,203922,203855,203699,203811,203922,203855,203744,196829,189914,182999,182888,182776,182665,175750,168835]],mX := 182957,mY := 202634 },{ d := 11,rate := 320,bX := (-56),bY := (-56),free := [10,21,32,43,54,65,76],frozen := [],rX := [[4,61276,63973,63973,63973,63973,63973,61276,0],[0,2992,2992,1192,2992,1192,2992,2992,295],[827,1713,1238,1166,0,1713,1429,1713,1014],[7556,2785,403,7556,6050,7556,0,2893,7556],[4,7917,7917,7141,4031,7141,7917,7917,0],[26419,26419,26419,7936,0,8411,26419,26419,26419],[4,5869,5869,4325,4589,4589,5869,5869,0]],rY := [[2,61274,63972,63972,63972,63972,63972,61274,0],[0,4027,4027,2227,4027,2225,4027,4027,2],[6186,7134,6850,6265,0,7134,6850,7134,6184],[7562,6680,677,7562,6057,7562,0,6684,7562],[0,4028,4028,3250,4028,3250,4028,4028,2],[21402,21402,21402,7955,0,7855,21402,21402,21402],[2,5868,5868,4588,4588,4322,5868,5868,0]],pX := [[0],[4,61276,63973,63973,63973,63973,63973,61276,0],[4,61276,64268,66965,66965,66965,66965,66965,66965,66965,66965,66965,66965,66965,64268,61571,295],[831,62103,65095,67792,68678,68678,68678,68678,68678,68678,68678,68678,68678,68678,68678,68678,68678,68678,68678,68678,68678,67979,65282,62585,1309],[8387,69659,72651,75348,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,76234,75535,72838,70141,8865],[8391,69663,77576,80568,83265,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,84151,83452,80755,78058,70141,8865],[34810,96082,103995,106987,109684,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,110570,109871,107174,104477,96560,35284],[34814,96086,103999,109864,112856,115553,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,116439,115740,113043,110346,104477,96560,35284]],pY := [[0],[2,61274,63972,63972,63972,63972,63972,61274,0],[2,61274,65301,67999,67999,67999,67999,67999,67999,67999,67999,67999,67999,67999,65301,61276,2],[6188,67460,71487,74185,75133,75133,75133,75133,75133,75133,75133,75133,75133,75133,75133,75133,75133,75133,75133,75133,75133,74183,71485,67460,6186],[13750,75022,79049,81747,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,82695,81745,79047,75022,13748],[13750,75022,79050,83077,85775,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,86723,85773,83075,79050,75024,13750],[35152,96424,100452,104479,107177,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,108125,107175,104477,100452,96426,35152],[35154,96426,102292,106320,110347,113045,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113993,113043,110345,106320,102294,96426,35152]],mX := 116439,mY := 113993 },{ d := 12,rate := 128,bX := (-48),bY := (-32),free := [11,23,35,47],frozen := [59,71],rX := [[5031,4069,845,6196,4148,5826,0,2816,2304],[3892,1844,882,370,512,0,141,653,1165],[23344,27519,0,24510,25613,5392,25242,25754,26266],[3892,2418,882,370,512,0,512,1024,1165]],rY := [[8779,4171,2362,7329,5519,7229,0,3884,3372],[21027,16419,14609,10001,6417,3857,2048,512,0],[29029,27220,22612,9373,16194,12610,0,8514,8002],[21026,16418,12834,10001,6417,3857,2048,512,0]],pX := [[0],[5031,4069,845,6196,4148,5826,0,2816,2304],[8923,7961,5913,10088,8040,9718,7670,6708,6196,6338,6849,7361,6479,6991,3469,3981,3469],[32267,36442,35480,33433,37607,35559,37237,35701,35189,35331,35842,36354,35472,35984,34510,32974,32462,32604,33115,33627,32745,33257,29735,30247,29735],[36159,40334,39372,37898,41499,40025,41129,39655,39081,39223,39734,40246,39364,39876,38402,36928,36355,36866,37378,37519,37008,37149,35675,34139,33628,34139,34651,34792,34281,34422,31271,31412,30900]],pY := [[0],[8779,4171,2362,7329,5519,7229,0,3884,3372],[29806,25198,23389,28356,26546,28256,23648,24911,24399,19791,17981,13373,9789,7229,5420,3884,3372],[58835,57026,52418,57385,55576,57285,55476,53940,53428,51619,47011,45201,40593,37009,34449,32913,32401,30592,25984,21375,19566,15982,13422,11886,11374],[79861,78052,73444,78411,76602,78311,76502,74966,74454,72645,68037,66227,61620,58036,55476,53940,53428,51619,47011,45201,40593,37009,34449,32913,32401,30592,25984,21375,19566,15982,13422,11886,11374]],mX := 33628,mY := 53428 },{ d := 13,rate := 384,bX := (-48),bY := (-48),free := [12,25,38,51,64,77],frozen := [],rX := [[4,59483,61156,60388,60388,60388,61156,59483,0],[1891,3192,3192,295,3192,0,3192,3192,2185],[4941,6243,3602,3613,0,3505,3092,6243,4569],[7287,0,2950,7287,5065,7287,2548,108,7287],[4,5613,5613,4077,4077,4077,5613,5613,0],[37171,37171,32563,9216,0,9036,32563,37171,37171]],rY := [[3,59483,61156,60388,60388,60388,61156,59483,0],[1890,2594,2594,1826,2594,0,2594,2594,1894],[11767,13440,10703,9955,0,9951,10022,13440,10715],[4747,4747,678,4747,2219,4747,0,4747,4747],[2,5612,5612,4076,4076,4076,5612,5612,0],[31178,31178,26570,9235,0,9135,26570,31178,31178]],pX := [[0],[4,59483,61156,60388,60388,60388,61156,59483,0],[1895,61374,63047,64348,64348,63580,64348,64348,64348,64348,64348,63580,64348,64348,63341,61668,2185],[6836,66315,67988,69290,70591,70591,69823,70591,70591,70591,70591,70591,69823,70591,70591,70591,70591,70591,69823,70591,70591,69584,67911,66237,6754],[14123,73602,75275,76577,77878,77878,77110,77878,77878,77878,77878,77878,77878,77878,77878,77878,77878,77878,77878,77878,77878,77878,77878,77878,77878,77878,77110,77878,77878,76871,75198,73524,14041],[14127,73606,79215,80888,82190,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,83491,82484,80811,79137,73524,14041],[51298,110777,116386,118059,119361,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,120662,119655,117982,116308,110695,51212]],pY := [[0],[3,59483,61156,60388,60388,60388,61156,59483,0],[1893,61373,63046,63750,63750,62982,63750,63750,63750,63750,63750,62982,63750,63750,63050,61377,1894],[13660,73140,74813,76486,77190,77190,76422,77190,77190,77190,77190,77190,76422,77190,77190,77190,77190,77190,76422,77190,77190,76490,74817,72092,12609],[18407,77887,79560,81233,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81937,81237,79564,76839,17356],[18409,77889,83499,85172,86845,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,87549,86849,85176,82451,76839,17356],[49587,109067,114677,116350,118023,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118727,118027,116354,113629,108017,48534]],mX := 120662,mY := 118727 },{ d := 14,rate := 192,bX := (-40),bY := (-40),free := [13,27,41,55,69],frozen := [],rX := [[4,6789,6608,5064,5425,5245,6608,6789,0],[4997,4817,4817,2524,0,3107,4997,4817,5177],[31549,31421,31292,11579,0,11372,30286,31549,31729],[1477,1297,1244,476,0,709,1477,1425,1605],[5376,4899,2595,768,0,768,3072,5376,5556]],rY := [[2,5965,5784,4238,5424,4238,5784,5965,0],[4884,3698,4523,2531,0,3689,5003,3635,4925],[32066,32324,31785,11874,0,11051,30757,32287,32546],[1128,360,768,0,65,324,1092,1350,1170],[6654,6912,3072,768,0,768,3072,6876,7134]],pX := [[0],[4,6789,6608,5064,5425,5245,6608,6789,0],[5001,11786,11606,11606,11425,10242,11605,11786,11606,11966,11785,10242,11605,11786,11785,11966,5177],[36550,43335,43207,43155,43027,42898,43154,43335,43335,43515,43387,43335,43154,43335,43335,43515,43515,43695,43514,43154,43335,43515,43515,43695,36906],[38027,44812,44684,44632,44504,44399,44631,44812,44812,44992,44864,44812,44632,44812,44812,44992,44992,45172,44992,44940,44812,44992,44992,45172,45120,45300,45119,44992,44992,45172,45120,45300,38511],[43403,50188,50060,50008,49880,49775,50007,50188,50188,50368,50240,50188,50060,50188,50188,50368,50368,50548,50420,50368,50188,50368,50368,50548,50548,50728,50548,50496,50368,50548,50548,50728,50676,50856,50675,50548,50548,50728,50676,50856,44067]],pY := [[0],[2,5965,5784,4238,5424,4238,5784,5965,0],[4886,10849,10668,10488,10308,9122,10668,10968,10787,10890,10709,9473,10787,10968,10709,10890,4925],[36952,42915,43173,42992,42812,42632,42734,43034,43292,43395,43214,43034,42854,43111,43292,43514,43333,43436,43255,43074,43333,43514,43255,43436,37471],[38080,44043,44301,44120,43941,43760,43862,44162,44420,44523,44343,44163,43982,44239,44420,44642,44745,44565,44384,44204,44461,44642,44864,44684,44786,44606,44425,44683,44864,44684,44786,44606,38641],[44734,50697,50955,51213,51032,50853,50672,50816,51074,51332,51435,51255,51075,50894,51151,51332,51554,51657,51477,51297,51116,51373,51554,51776,51879,51699,51518,51338,51595,51776,51998,51818,51920,51740,51559,51817,51998,51818,51920,51740,45775]],mX := 50188,mY := 51116 },{ d := 15,rate := 256,bX := (-40),bY := (-40),free := [14,29,44,74],frozen := [59],rX := [[1778,1500,1338,298,1614,0,1338,1500,1774],[0,7030,6752,8068,7028,6867,6588,7905,15892],[876,598,600,874,0,274,436,1034,160],[8652,7497,8052,3804,0,3506,8212,8214,7936]],rY := [[1471,506,284,0,1309,285,284,445,1469],[5431,0,4244,3960,5210,4245,7392,8416,7392],[1187,222,1348,324,1024,0,1024,161,1185],[8943,6400,8619,3811,0,5708,8780,7289,8780]],pX := [[0],[1778,1500,1338,298,1614,0,1338,1500,1774],[1778,8808,8530,9846,9568,9406,8367,9683,17670,17392,17230,16190,17506,15892,17230,17392,17666],[2654,9684,9406,10722,10444,10446,10720,10559,18546,18268,18270,18544,18382,18104,18106,18704,18542,18264,18266,18540,17666,18264,18426,18700,17826],[11306,18336,18058,19374,19096,19098,19372,19211,27198,26920,26922,27196,27034,26756,26758,27356,27194,26916,26918,27192,26318,26916,27078,27352,26478,26752,26754,26476,26638,26912,26914,26636,25762]],pY := [[0],[1471,506,284,0,1309,285,284,445,1469],[6902,5937,5715,5431,6740,5716,8863,9887,8922,8700,8701,9725,8701,8700,8861,9885,8861],[8089,7124,8250,7285,7927,6962,10050,11074,10211,11235,10270,10912,10049,11073,10049,11072,10209,11233,10209,10910,9886,10909,10046,11070,10046],[17032,16067,17193,16228,16870,15905,18993,20017,19154,20178,19213,19855,18992,20016,18992,20015,19152,20176,19152,19853,18829,19853,18989,20013,18989,20013,18989,19690,18826,19850,18826,19850,18826]],mX := 26318,mY := 18829 },{ d := 16,rate := 256,bX := (-26),bY := (-24),free := [15,31,47,63],frozen := [79],rX := [[0,1024,2097,3121,4194,4959,5983,7315,8388],[0,1024,2048,3122,4146,5219,6243,7316,8648],[0,1073,2097,3170,4194,5218,6292,7624,8697],[0,1024,2048,3121,4145,5219,6243,7316,8648]],rY := [[0,37,1061,3146,4143,5157,5204,6228,8313],[0,37,1061,4106,4143,5167,6164,7188,9273],[0,37,1061,2058,3082,5167,5204,6228,9273],[0,37,1061,4106,4143,5167,6164,7188,9273]],pX := [[0],[0,1024,2097,3121,4194,4959,5983,7315,8388],[0,1024,2097,3122,4194,5219,6243,7316,8648,9672,10745,11769,12842,13607,14631,15963,17036],[0,1073,2097,3170,4195,5267,6292,7624,8697,9721,10794,11819,12891,13916,14940,16272,17345,18369,19442,20466,21539,22304,23587,24660,25733],[0,1073,2097,3170,4195,5267,6292,7624,8697,9721,10794,11819,12891,13916,14940,16272,17345,18369,19442,20467,21539,22564,23588,24920,25993,27017,28090,29114,30187,30952,32235,33308,34381]],pY := [[0],[0,37,1061,3146,4143,5157,5204,6228,8313],[0,37,1061,4106,4143,5167,7252,8249,9273,9310,10334,12419,13416,14430,14477,15501,17586],[0,37,1061,4106,4143,5167,7252,8249,9273,9310,10334,13379,13416,14440,16525,17522,18546,18583,19607,21692,22689,23703,23750,24774,26859],[0,37,1061,4106,4143,5167,8212,8249,9273,11358,12355,13379,13416,14440,17485,17522,18546,20631,21628,22652,22689,23713,25798,26795,27819,27856,28880,30965,31962,32976,33023,34047,36132]],mX := 13916,mY := 13416 },{ d := 17,rate := 512,bX := (-32),bY := (-32),free := [16,33,50,67],frozen := [],rX := [[4,66652,72419,72419,72419,72419,72419,66652,0],[4,4544,3741,4245,4540,4540,4036,4540,0],[4,18272,18268,18272,17110,18272,18268,18268,0],[4810,3253,2762,4810,4806,4806,0,3357,4806]],rY := [[2,66651,72420,72420,72418,72420,72420,66651,0],[2,4540,4042,4540,4540,4542,4044,4540,0],[2,18267,13663,18265,17109,18265,13663,18267,0],[2050,2048,2,2050,2046,2048,0,2048,2048]],pX := [[0],[4,66652,72419,72419,72419,72419,72419,66652,0],[8,66656,72423,76963,76963,76963,76963,76963,76959,76959,76959,76959,76959,76959,72419,66652,0],[12,66660,84928,90695,95235,95235,95235,95235,95235,95235,95235,95235,95235,95231,95231,95231,95231,95231,95231,95227,95227,90687,84920,66652,0],[4822,71470,89738,95505,100045,100045,100045,100045,100045,100045,100045,100045,100045,100045,100045,100045,100041,100041,100041,100041,100041,100041,100037,100037,100037,100037,100037,100033,100033,95493,89726,71458,4806]],pY := [[0],[2,66651,72420,72420,72418,72420,72420,66651,0],[4,66653,72422,76960,76960,76960,76960,76962,76962,76960,76962,76962,76960,76960,72420,66651,0],[6,66655,84920,90689,95227,95227,95227,95227,95229,95229,95227,95229,95229,95227,95229,95229,95227,95229,95229,95227,95227,90687,84918,66651,0],[2056,68705,86970,92739,97277,97277,97277,97277,97279,97279,97277,97279,97279,97277,97279,97279,97277,97279,97279,97277,97279,97279,97277,97277,97277,97277,97277,97275,97275,92735,86966,68699,2048]],mX := 100041,mY := 97277 },{ d := 18,rate := 192,bX := (-32),bY := (-16),free := [17,35,53],frozen := [71],rX := [[829,1288,2056,2824,1748,2516,1748,768,0],[3319,4087,4546,5314,5774,5006,0,6233,7001],[2824,1844,1076,308,768,0,768,1536,1995]],rY := [[386,1092,1860,2524,1611,2424,1511,743,0],[3920,3007,2239,1496,583,1397,483,0,1916],[2524,1781,868,100,768,0,665,1433,2139]],pX := [[0],[829,1288,2056,2824,1748,2516,1748,768,0],[4148,4916,5375,6143,6911,7370,8138,8598,7830,8290,9057,9825,8749,9517,8749,7769,7001],[6972,7740,8199,8967,9735,10194,10962,11422,10654,11114,11881,12649,11669,12341,11573,10593,9826,10593,11361,11820,11053,11512,10744,9764,8996]],pY := [[0],[386,1092,1860,2524,1611,2424,1511,743,0],[4306,5012,5780,6444,5531,6344,5431,4663,3921,3008,3821,4440,3527,4340,3427,2659,1916],[6830,7536,8304,8968,8225,8868,8125,7212,6445,7213,7919,8583,7777,8483,7570,6802,6060,5254,5960,6579,5773,6479,5566,4798,4055]],mX := 9826,mY := 6445 },{ d := 19,rate := 576,bX := (-32),bY := (-32),free := [18,37,56,75],frozen := [],rX := [[4,59484,61411,60643,60583,60643,61411,59484,0],[595,824,599,294,595,0,599,828,595],[4,11104,8808,11100,8918,11104,8808,11100,0],[969,1198,697,1194,969,900,0,1011,969]],rY := [[2,59483,61096,60328,60582,60328,61096,59483,0],[290,518,294,4,290,0,294,522,296],[2,11099,8807,11097,8917,11097,8807,11103,0],[678,907,682,911,684,907,0,911,686]],pX := [[0],[4,59484,61411,60643,60583,60643,61411,59484,0],[599,60079,62006,62235,62010,61705,62006,62235,62010,62239,62006,61411,62010,62239,62006,60079,595],[603,60083,71183,73110,73339,73114,73335,73110,73339,73114,73343,73110,73339,73114,73343,73110,73339,73114,73343,73110,73339,73106,71179,60079,595],[1572,61052,72152,74079,74308,74537,74312,74533,74308,74537,74312,74541,74308,74537,74312,74541,74308,74537,74312,74541,74308,74537,74312,74533,74308,74354,74312,74350,74308,74075,72148,61048,1564]],pY := [[0],[2,59483,61096,60328,60582,60328,61096,59483,0],[292,59773,61386,61614,61390,61100,61386,61614,61390,61618,61392,61104,61390,61618,61392,59779,296],[294,59775,70872,72485,72713,72489,72711,72487,72713,72489,72717,72493,72715,72489,72717,72493,72721,72495,72715,72493,72721,72495,70882,59779,296],[972,60453,71550,73163,73392,73620,73396,73624,73400,73622,73398,73624,73400,73628,73404,73626,73400,73628,73404,73632,73406,73628,73404,73632,73407,73628,73404,73632,73407,73181,71568,60465,982]],mX := 74308,mY := 73400 },{ d := 20,rate := 256,bX := (-18),bY := (-16),free := [19,39],frozen := [59,79],rX := [[29951,26879,23807,19487,11776,9639,6144,3072,0],[29951,26879,23384,18656,13536,9216,6144,3072,0]],rY := [[38712,31544,22328,13996,8793,6968,3896,1024,0],[38712,35840,32768,23552,16384,9216,4096,1024,0]],pX := [[0],[29951,26879,23807,19487,11776,9639,6144,3072,0],[59902,56830,53758,50686,47191,42871,38143,33023,29951,26879,23807,19487,13536,9639,6144,3072,0]],pY := [[0],[38712,31544,22328,13996,8793,6968,3896,1024,0],[77424,74552,71480,64312,55096,47928,42808,39736,38712,35840,32768,23552,16384,9216,4096,1024,0]],mX := 28927,mY := 38712 },{ d := 21,rate := 384,bX := (-24),bY := (-24),free := [20,41,62],frozen := [],rX := [[5334,3798,2262,709,1536,0,2422,3958,5330],[5334,3798,2262,164,991,0,2422,3958,4785],[4343,4608,3072,1536,0,1372,2908,4444,3794]],rY := [[5366,4106,2570,466,1569,0,2725,4261,5364],[4900,3640,2104,0,1103,723,2259,3795,4898],[3797,4332,2796,1260,0,1103,2639,4175,3795]],pX := [[0],[5334,3798,2262,709,1536,0,2422,3958,5330],[10668,9132,7596,6060,6870,5334,7756,9292,10664,9128,7592,5494,6321,6380,7916,9288,10115],[15011,15276,13740,12204,11213,12040,13576,15112,15007,15272,13736,12200,10664,12200,13736,15108,14458,14723,13187,11651,10824,12360,13732,14559,13909]],pY := [[0],[5366,4106,2570,466,1569,0,2725,4261,5364],[10266,9006,7746,6210,6469,6089,7625,9161,10264,9004,7468,5364,6467,6520,8056,9159,10262],[14063,14598,13338,12078,10542,11369,12905,14441,14061,14596,13336,11800,10264,11800,13336,14439,14059,14594,13058,11522,10695,12231,13334,14437,14057]],mX := 10664,mY := 10264 },{ d := 22,rate := 320,bX := (-24),bY := (-24),free := [21,43,65],frozen := [],rX := [[2858,2864,1584,304,0,304,1584,2864,2560],[2868,2858,1578,298,304,0,1280,2560,2864],[6708,6404,5120,1280,0,1280,5120,6400,6410]],rY := [[3893,3891,2611,1329,0,1331,2611,3891,3889],[2566,2564,1284,4,2,0,1280,2560,2564],[6406,6402,5120,1280,0,1280,5120,6400,6402]],pX := [[0],[2858,2864,1584,304,0,304,1584,2864,2560],[5726,5732,5722,4442,3162,3172,4452,5732,5722,5728,4448,3168,2864,4144,5424,5728,5424],[12434,12440,12430,12126,10846,9880,11160,12440,12430,12436,12132,10852,9572,10852,12132,12436,12132,12138,10858,9578,10544,11824,12128,12138,11834]],pY := [[0],[3893,3891,2611,1329,0,1331,2611,3891,3889],[6459,6457,6455,5175,3895,3897,5177,6457,6457,6455,5175,3893,3891,5171,6451,6455,6453],[12865,12863,12861,12857,11577,10303,11583,12863,12863,12861,12857,11577,10297,11577,12857,12861,12859,12857,11577,10295,11571,12851,12855,12857,12855]],mX := 9572,mY := 10297 },{ d := 23,rate := 704,bX := (-24),bY := (-24),free := [22,45,68],frozen := [],rX := [[4,64859,68455,68841,67694,68841,68455,64859,0],[4,29020,27876,28262,28633,28258,27872,29020,0],[4,16480,13664,15718,14301,15718,13664,16476,0]],rY := [[2,64859,68456,68843,67693,68843,68456,64859,0],[2,29019,27869,28255,28632,28255,27869,29019,0],[2,16474,15325,15711,14300,15711,13409,16474,0]],pX := [[0],[4,64859,68455,68841,67694,68841,68455,64859,0],[8,64863,93879,97475,97861,96717,97861,97475,97103,97475,97861,96714,97861,97475,93879,64859,0],[12,64867,93883,110359,113955,114341,113197,114341,113955,113583,113955,114341,113194,114341,113955,113579,113951,114337,113193,114337,113951,110355,93879,64859,0]],pY := [[0],[2,64859,68456,68843,67693,68843,68456,64859,0],[4,64861,93878,97475,97862,96712,97862,97475,97098,97475,97862,96712,97862,97475,93878,64859,0],[6,64863,93880,110352,113949,114336,113187,114336,113949,113573,113949,114336,113187,114336,113949,113573,113949,114336,113186,114336,113949,110352,93878,64859,0]],mX := 113194,mY := 113187 },{ d := 24,rate := 256,bX := (-24),bY := (-8),free := [23,47],frozen := [71],rX := [[16384,9216,4096,1024,0,1024,4044,7116,11071],[16384,9216,4096,1024,0,1024,4096,8051,11071]],rY := [[1024,4096,1024,0,1024,4096,8327,13447,20615],[0,4231,1159,135,1159,4231,7303,12423,19591]],pX := [[0],[16384,9216,4096,1024,0,1024,4044,7116,11071],[32768,25600,20480,17408,16384,17408,20480,24435,27455,20287,15167,12095,11071,12095,15167,19122,22142]],pY := [[0],[1024,4096,1024,0,1024,4096,8327,13447,20615],[1024,5255,8327,5255,4231,5255,8327,13447,20615,24846,21774,20750,21774,24846,27918,33038,40206]],mX := 11071,mY := 4231 },{ d := 25,rate := 640,bX := (-24),bY := (-24),free := [24,49,74],frozen := [],rX := [[4,12938,10378,12307,10378,12307,10331,12891,0],[3420,1444,2560,0,1929,0,2513,584,2513],[5980,4051,5980,2560,0,2560,5120,3144,5073]],rY := [[2,12937,10377,12300,10377,12300,10330,12890,0],[3403,1433,2560,0,1923,0,2513,590,2513],[5120,3196,5120,2560,0,659,4277,2307,4230]],pX := [[0],[4,12938,10378,12307,10378,12307,10331,12891,0],[3424,16358,14382,15727,13798,15727,13751,16311,14335,15451,12891,14820,12891,15404,13475,15404,2513],[9404,22338,20409,22338,20362,21707,19778,22291,20362,22291,20315,21431,18871,21431,19455,21384,19455,21384,18011,20524,18595,20524,18548,20477,7586]],pY := [[0],[2,12937,10377,12300,10377,12300,10330,12890,0],[3405,16340,14370,15703,13780,15703,13733,16293,14323,15450,12890,14813,12890,15403,13480,15403,2513],[8525,21460,19536,21460,19490,20823,18900,21413,19489,21413,19443,20570,18010,20570,18600,20523,18600,20523,17963,19680,17757,19680,17710,19633,6743]],mX := 18871,mY := 18010 },{ d := 26,rate := 384,bX := (-24),bY := (-24),free := [25,51,77],frozen := [],rX := [[5822,5520,1837,301,0,297,1837,5520,5523],[5528,5521,1838,302,0,3,1539,5223,5524],[10128,9827,6144,1536,0,1536,5489,9823,9830]],rY := [[7044,7041,3358,0,1821,1822,3358,7041,7038],[5222,5219,1540,4,1,0,1536,5219,5220],[9828,9827,6144,1536,0,1536,5223,9825,9824]],pX := [[0],[5822,5520,1837,301,0,297,1837,5520,5523],[11350,11343,11041,7358,5822,5825,7365,11048,11346,11044,7361,5825,5524,7060,10743,11044,11047],[21478,21471,21170,20868,17185,15953,17493,21176,21474,21173,20871,17188,15652,17188,20871,21172,21176,20874,17191,15655,16883,20566,20867,20874,20877]],pY := [[0],[7044,7041,3358,0,1821,1822,3358,7041,7038],[12266,12263,12260,8581,7045,7044,8580,12263,12264,12261,8578,7042,7041,8577,12260,12261,12258],[22094,22093,22090,22087,18408,16872,18408,22091,22092,22091,22088,18405,16869,18405,22088,22089,22088,22085,18402,16866,18402,22085,22086,22085,22082]],mX := 15652,mY := 16869 },{ d := 27,rate := 576,bX := (-24),bY := (-24),free := [26,53,80],frozen := [],rX := [[2978,2304,0,451,1374,700,1623,3125,4048],[1604,2527,2978,674,0,923,2425,3348,2674],[2978,2304,0,451,1374,700,1623,3125,4048]],rY := [[2974,2304,0,431,1359,689,861,3094,4022],[1615,2543,2974,670,0,928,3161,3333,2663],[3274,2310,0,731,1659,989,1161,3097,4322]],pX := [[0],[2978,2304,0,451,1374,700,1623,3125,4048],[4582,5505,5956,5282,2978,3901,5403,6326,5652,6575,7026,4722,4048,5550,6473,7396,6722],[7560,8483,8934,8260,7586,6879,8381,9304,8630,9553,10004,9330,7026,8528,9451,10374,9700,10623,11074,8770,8675,9598,10521,11444,10770]],pY := [[0],[2974,2304,0,431,1359,689,861,3094,4022],[4589,5517,5948,5278,2974,3902,6135,6307,5637,6565,6996,4692,4022,6255,7183,7355,6685],[7863,8791,9222,8552,7588,7176,9409,9581,8911,9839,10270,9600,7296,9529,10457,10629,9959,10887,11318,9014,9352,10577,11505,11677,11007]],mX := 7026,mY := 7296 },{ d := 28,rate := 384,bX := (-16),bY := (-16),free := [27,55],frozen := [],rX := [[1803,1727,3263,4799,3263,3917,2381,1536,0],[4799,3263,2418,882,1536,0,1536,3072,2996]],rY := [[1094,1473,3009,4545,3009,3383,1847,1536,0],[4545,3009,2698,1162,1536,0,1536,3072,3451]],pX := [[0],[1803,1727,3263,4799,3263,3917,2381,1536,0],[6602,6526,8062,9598,8062,8716,7180,6335,4799,6335,7871,7795,6989,6913,5377,4532,2996]],pY := [[0],[1094,1473,3009,4545,3009,3383,1847,1536,0],[5639,6018,7554,9090,7554,7928,6392,6081,4545,6081,7617,7996,6460,6834,5298,4987,3451]],mX := 4799,mY := 4545 },{ d := 29,rate := 896,bX := (-16),bY := (-16),free := [28,57],frozen := [],rX := [[0,79466,83050,86634,86003,86634,83050,73815,83050],[0,37975,34391,30807,31438,30807,34391,37975,41559]],rY := [[83053,79469,83053,86637,86006,86637,83053,79469,0],[0,37977,34393,30809,31440,30809,34393,37977,34393]],pX := [[0],[0,79466,83050,86634,86003,86634,83050,73815,83050],[0,79466,117441,121025,124609,123978,124609,121025,117441,121025,124609,128193,127562,128193,124609,121025,124609]],pY := [[0],[83053,79469,83053,86637,86006,86637,83053,79469,0],[83053,121030,117446,121030,124614,123983,124614,121030,117446,121030,124614,123983,124614,121030,117446,113862,34393]],mX := 117441,mY := 117446 },{ d := 30,rate := 256,bX := (-16),bY := (-16),free := [29],frozen := [59],rX := [[65536,50176,36864,25600,16384,9216,4096,1024,0]],rY := [[65536,50176,36864,25600,16384,9216,4096,1024,0]],pX := [[0],[65536,50176,36864,25600,16384,9216,4096,1024,0]],pY := [[0],[65536,50176,36864,25600,16384,9216,4096,1024,0]],mX := 0,mY := 0 },{ d := 31,rate := 960,bX := (-16),bY := (-16),free := [30,61],frozen := [],rX := [[0,73066,76906,80746,79603,80746,76906,70231,76906],[0,34391,30551,26711,27854,26711,30551,34391,38231]],rY := [[76909,73069,76909,80749,79606,80749,76909,70234,0],[0,34393,30553,26713,27856,26713,30553,34393,30553]],pX := [[0],[0,73066,76906,80746,79603,80746,76906,70231,76906],[0,73066,107457,111297,115137,113994,115137,111297,107457,111297,115137,118977,117834,118977,115137,111297,115137]],pY := [[0],[76909,73069,76909,80749,79606,80749,76909,70234,0],[76909,111302,107462,111302,115142,113999,115142,111302,107462,111302,115142,113999,115142,111302,107462,100787,30553]],mX := 107457,mY := 107462 },{ d := 32,rate := 512,bX := (-16),bY := (-16),free := [31,63],frozen := [],rX := [[8547,6791,7147,5099,4777,2729,2435,387,0],[8547,8160,6112,5818,3770,3448,1269,1756,0]],rY := [[9275,9018,6858,4810,5793,3745,1697,1867,0],[9275,7408,7578,5530,2962,4465,2305,257,0]],pX := [[0],[8547,6791,7147,5099,4777,2729,2435,387,0],[17094,16707,15694,15307,13324,12965,10982,10595,8547,8903,7147,6533,4777,4191,2435,1756,0]],pY := [[0],[9275,9018,6858,4810,5793,3745,1697,1867,0],[18550,18293,16853,16596,15068,13740,13483,11323,9275,10258,8210,6162,6332,4465,2305,1867,0]],mX := 8547,mY := 9275 },{ d := 33,rate := 640,bX := (-16),bY := (-16),free := [32,65],frozen := [],rX := [[191,2751,5311,11949,13663,11103,5120,2560,0],[13663,11103,5120,2560,0,1714,4274,10912,13472]],rY := [[0,2560,5120,12027,18833,11153,5120,2560,0],[18833,16273,10240,2560,0,2560,9366,16273,18833]],pX := [[0],[191,2751,5311,11949,13663,11103,5120,2560,0],[13854,16414,18974,25612,27326,24766,22206,16223,13663,16223,22861,25421,27135,24575,18592,16032,13472]],pY := [[0],[0,2560,5120,12027,18833,11153,5120,2560,0],[18833,21393,23953,30860,37666,35106,29073,21393,18833,21393,28300,35106,37666,29986,23953,21393,18833]],mX := 13663,mY := 18833 },{ d := 34,rate := 512,bX := (-16),bY := (-16),free := [33,67],frozen := [],rX := [[0,2048,4390,2342,3032,2048,4096,2048,0],[4390,2342,294,2342,1358,2048,0,2048,4390]],rY := [[0,2048,4090,2042,3031,2040,4088,2048,0],[4090,2042,2,2050,1059,2048,0,2042,4090]],pX := [[0],[0,2048,4390,2342,3032,2048,4096,2048,0],[4390,6438,8780,6732,7422,6732,8486,6438,4390,6438,8780,6732,7422,6438,8486,6438,4390]],pY := [[0],[0,2048,4090,2042,3031,2040,4088,2048,0],[4090,6138,8180,6132,7121,6140,8178,6138,4090,6138,8180,6136,7121,6130,8178,6138,4090]],mX := 4390,mY := 4090 },{ d := 35,rate := 768,bX := (-16),bY := (-16),free := [34,69],frozen := [],rX := [[191,3263,3045,9686,8442,9387,6144,3072,0],[9686,6614,3371,299,1244,0,3072,6423,9495]],rY := [[0,3072,6144,9689,8438,9685,6144,3072,0],[9689,6617,3076,4,1251,0,3072,6617,9689]],pX := [[0],[191,3263,3045,9686,8442,9387,6144,3072,0],[9877,12949,12731,19372,18128,19073,16001,12758,9686,12758,16109,19181,17937,18882,15639,12567,9495]],pY := [[0],[0,3072,6144,9689,8438,9685,6144,3072,0],[9689,12761,15833,19378,18127,19374,16302,12761,9689,12761,16306,19378,18127,19374,15833,12761,9689]],mX := 9686,mY := 9689 },{ d := 36,rate := 384,bX := (-16),bY := 0,free := [35],frozen := [71],rX := [[98304,75264,55296,38400,24576,13824,6144,1536,0]],rY := [[0,1536,6144,13824,24576,38400,55296,75264,98304]],pX := [[0],[98304,75264,55296,38400,24576,13824,6144,1536,0]],pY := [[0],[0,1536,6144,13824,24576,38400,55296,75264,98304]],mX := 0,mY := 0 },{ d := 37,rate := 1152,bX := (-16),bY := (-16),free := [36,73],frozen := [],rX := [[0,59479,64087,65623,66017,65623,64087,59479,64087],[0,23640,19032,17496,17102,17496,19032,23640,28248]],rY := [[64091,59483,64091,65629,66020,65629,63854,59483,0],[0,23641,19270,17495,17104,17495,19033,23641,19033]],pX := [[0],[0,59479,64087,65623,66017,65623,64087,59479,64087],[0,59479,83119,87727,89263,89657,89263,87727,83119,87727,92335,93871,94265,93871,92335,87727,92335]],pY := [[0],[64091,59483,64091,65629,66020,65629,63854,59483,0],[64091,87732,83361,87732,89270,89661,89270,87732,83124,87732,89270,89661,89270,87495,83124,78516,19033]],mX := 83119,mY := 83124 },{ d := 38,rate := 576,bX := (-16),bY := (-16),free := [37,75],frozen := [],rX := [[4,2308,4612,2308,4603,2304,4608,2304,0],[4612,2308,4,2308,9,2304,0,2304,4608]],rY := [[8,2308,4608,2304,4608,2304,4608,2304,0],[4608,2304,0,2304,0,2304,0,2300,4600]],pX := [[0],[4,2308,4612,2308,4603,2304,4608,2304,0],[4616,6920,9224,6920,9215,6920,9220,6916,4612,6916,9220,6916,9211,6912,9216,6912,4608]],pY := [[0],[8,2308,4608,2304,4608,2304,4608,2304,0],[4616,6916,9216,6912,9216,6912,9216,6912,4608,6912,9208,6912,9208,6908,9208,6904,4600]],mX := 4612,mY := 4608 },{ d := 39,rate := 768,bX := (-16),bY := (-16),free := [38,77],frozen := [],rX := [[191,3263,6335,15551,18432,15360,6144,3072,0],[18432,15360,6144,3072,0,2881,5953,15169,18241]],rY := [[0,3072,6144,15360,24576,15360,6144,3072,0],[24576,21504,12240,3072,0,3072,12288,21504,24576]],pX := [[0],[191,3263,6335,15551,18432,15360,6144,3072,0],[18623,21695,24767,33983,36864,33792,30720,21504,18432,21504,30720,33792,36673,33601,24385,21313,18241]],pY := [[0],[0,3072,6144,15360,24576,15360,6144,3072,0],[24576,27648,30720,39936,49152,46080,36864,27648,24576,27648,36864,46080,49152,39936,30720,27648,24576]],mX := 18432,mY := 24576 },{ d := 40,rate := 512,bX := (-2),bY := 0,free := [39],frozen := [79],rX := [[2048,0,2048,8192,18432,32768,51200,73728,100352]],rY := [[0,2048,8192,18432,32768,51200,73728,100352,131072]],pX := [[0],[2048,0,2048,8192,18432,32768,51200,73728,100352]],pY := [[0],[0,2048,8192,18432,32768,51200,73728,100352,131072]],mX := 0,mY := 0 }
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem c71_ok_check : checkS1Any c71_n shared_phiL shared_wL c71_pins c71_sc c71_rows c71_cols c71_forbMs c71_bands c71_menus = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem c71_ok_cap : decide (totalCap c71_n c71_sc shared_phiL c71_rows c71_cols c71_bands < c71_sc * (4 * ((c71_target : Int) + 1))) = true := by rfl

def c73_n : Nat := 9
def c73_target : Nat := 298863
def c73_sc : Int := 64
def c73_pins : List (Nat × Nat) := [(59,0),(71,8),(79,73)]
set_option maxRecDepth 200000 in
def c73_rows : List Int := [2003623,2044583,2059547,2100507,2072347,2192667,2074907,2125892,2054966,2211167,1826056,2409797,1841417,2212093,2307104,2225075,1785677,2469683,1841201,2376128,2289521,2227504,1802109,2583355,2154644,2241498,2312163,2469126,1724403,2589503,1898792,2374771,2306148,2210922,2377460,2449397,1938494,2259100,2305891,2411610,2003623,2624050,2003623,2371532,2511133,2044354,2003623,2620929,2074907,2450345,2116639,2403227,2003623,2628373,2199856,2588397,2165791,1998172,2003623,3678208,2003623,2021724,2507440,2374379,2217330,2637921,2003623,2359695,2130371,2667027,2003623,3530752,2003623,2125536,2533332,2423818,2213234,2665623,2003623,2566400,2312659]
set_option maxRecDepth 200000 in
def c73_cols : List Int := [0,(-639695),(-1059153),(-1270453),(-1335008),(-1269007),(-1057929),(-639021),0,(-639731),(-1197050),(-1514996),(-1678107),(-1726608),(-1678107),(-1514996),(-1196693),(-637893),(-1058774),(-1514996),(-1770779),(-1886747),(-1920679),(-1886747),(-1770779),(-1514996),(-1056319),(-1270612),(-1678107),(-1886747),(-1962151),(-1982887),(-1962151),(-1886747),(-1678107),(-1270295),(-1334958),(-1726608),(-1920679),(-1982887),(-2003623),(-1982887),(-1920679),(-1726608),(-1334641),(-1269519),(-1678107),(-1886747),(-1962151),(-1982887),(-1962151),(-1886747),(-1678107),(-1269202),(-1057362),(-1514996),(-1770779),(-1886747),(-1920679),(-1886747),(-1770779),(-1514960),(-1054907),(-639509),(-1196633),(-1514996),(-1678107),(-1726608),(-1678107),(-1514996),(-1196276),(-637670),4411,0,(-1055846),(-1270612),(-1334450),(-1269166),(-1054622),(-637511),0]
set_option maxRecDepth 200000 in
def c73_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 200000 in
def c73_menus : List (List (Nat × Nat)) := [
  [],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(0,1),(8,0)],[(9,0)],[(1,1),(10,0)],[(11,0)],[(2,1),(12,0)],[(13,0)],[(3,1),(14,0)],[(15,0)],[(0,2),(4,1),(16,0)],[(17,0)],[(5,1),(18,0)],[(1,2),(19,0)],[(6,1),(20,0)],[(21,0)],[(2,2),(7,1),(22,0)],[(23,0)],[(0,3),(8,1),(24,0)],[(3,2),(25,0)],[(9,1),(26,0)],[(27,0)],[(1,3),(4,2),(10,1),(28,0)],[(29,0)],[(11,1),(30,0)],[(5,2),(31,0)],[(0,4),(2,3),(12,1),(32,0)],[],[(6,2),(13,1)],[],[(3,3),(14,1)],[(1,4),(7,2)],[(15,1)],[],[(0,5),(4,3),(8,2),(16,1)],[],[(2,4),(17,1)],[(9,2)],[(5,3),(18,1)],[],[(1,5),(10,2),(19,1)],[(3,4)],[(0,6),(6,3),(20,1)],[(11,2)],[(21,1)],[],[],[],[(23,1)],[(1,6),(13,2)],[(0,7),(8,3),(24,1)],[(5,4)],[(3,5),(14,2),(25,1)],[],[(9,3),(26,1)],[(15,2)],[(2,5),(6,4),(27,1)],[],[],[],[(29,1)],[(7,3),(17,2)],[(11,3),(30,1)],[(3,6)],[(5,5),(18,2),(31,1)],[],[],[(1,7),(19,2)]
]
set_option maxRecDepth 200000 in
def c73_bands : List Band1 := [
  { d := 8,rate := 256,bX := (-64),bY := (-62),free := [7,15,23,31,39,47,55,63],frozen := [71,79],rX := [[558,31966,30469,32125,32045,32125,30469,31966,0],[50803,50723,50644,50564,48349,38462,28574,14133,0],[15590,40192,51427,17761,0,17761,51108,51029,50949],[3733,3653,3368,3494,934,3335,0,3176,3096],[150842,150762,118796,49669,3455,0,48369,38482,6516],[132860,132780,92780,28360,0,26277,90344,132303,132223],[47688,38213,47529,19585,0,19791,47416,37969,47257],[2799,2513,2434,2560,0,2401,2321,2242,2162]],rY := [[317,34651,26066,34810,31854,34810,34412,34651,0],[0,9202,18404,26745,27645,27724,27804,27565,27804],[52495,52415,45901,15266,0,24060,52972,49813,24721],[4263,4342,2642,4502,0,4661,3535,4820,4900],[0,34333,43535,30157,27108,96273,150359,181479,181559],[132904,124492,88593,25233,0,24559,89264,133461,133541],[47902,36394,48061,20907,0,19778,48174,38888,48035],[2657,2737,2254,2896,0,3055,2190,3214,3294]],pX := [[0],[558,31966,30469,32125,32045,32125,30469,31966,0],[51361,82769,82689,82928,82848,82928,82848,82769,82689,82610,82530,80315,70428,60540,46099,31966,0],[66951,98359,122961,134196,134116,134355,134275,134355,134275,134196,134116,134037,133957,133877,133798,133718,133639,133559,133479,131264,121377,111489,97048,82915,50949],[70684,102092,126694,137929,137849,138088,138008,138088,138008,137929,137849,137770,137690,137610,137531,137451,137372,137292,137213,137133,137053,136974,136894,136815,136735,136655,136575,134360,124473,114585,100144,86011,54045],[221526,252934,277536,288771,288691,288930,288850,288930,288850,288771,288691,288612,288532,288452,288373,288293,288214,288134,288055,287975,287895,287816,287736,287657,287577,287497,287417,287337,285122,275235,265347,250906,236773,204807,172842,162955,153067,138626,124493,92527,60561],[354386,385794,410396,421631,421551,421790,421710,421790,421710,421631,421551,421472,421392,421312,421233,421153,421074,420994,420915,420835,420755,420676,420596,420517,420437,420358,420278,420198,420119,420039,419960,419880,419800,419720,419640,419560,417345,407458,397570,383129,368996,337030,305065,295178,285290,270849,256716,224750,192784],[402074,433482,458084,469319,469239,469478,469398,469478,469398,469319,469239,469206,469126,469206,469126,469047,468967,468888,468808,468729,468649,468569,468490,468410,468331,468251,468172,468092,468012,467933,467853,467774,467694,467615,467535,467455,467376,467296,467217,467137,467057,466977,466897,466817,464602,454715,444827,430386,416253,384287,352322,342435,332547,318106,303973,272007,240041],[404873,436281,460883,472118,472038,472277,472197,472277,472197,472118,472038,472005,471925,472005,471925,471846,471766,471687,471607,471528,471448,471368,471289,471209,471130,471050,470971,470891,470811,470732,470652,470573,470493,470414,470334,470254,470175,470095,470016,469936,469857,469777,469697,469618,469538,469459,469379,469299,469219,469139,469059,468979,466764,456877,446989,432548,418415,386449,354484,344597,334709,320268,306135,274169,242203]],pY := [[0],[317,34651,26066,34810,31854,34810,34412,34651,0],[317,34651,43853,53055,61396,62296,62375,62455,62534,62614,62534,62614,62375,62614,62216,62455,27804],[52812,87146,96348,105550,113891,114791,114870,114950,115029,115109,115029,115268,115347,115427,115506,115586,115506,115586,115347,115586,115188,115427,112268,87176,52525],[57075,91409,100611,109813,118154,119054,119133,119213,119293,119372,119452,119531,119611,119691,119770,119850,119929,120009,120088,120168,120247,120327,120406,120486,120406,120486,120406,120486,120247,120327,117168,92076,57425],[57075,91409,125742,134944,144146,153348,207434,241768,272888,282090,291292,299633,300533,300613,300692,300772,300852,300931,301011,301090,301170,301250,301329,301409,301488,301568,301647,301727,301806,301886,301965,302045,301965,302045,301965,302045,301806,301886,298727,273635,238984],[189979,224313,258646,267848,277050,286252,340338,374672,405792,414994,424196,432537,433437,433517,433596,433676,433756,433835,433915,433994,434074,434154,434233,434313,434393,434472,434552,434631,434711,434791,434870,434950,435029,435109,435188,435268,435347,435427,435506,435586,435506,435586,435506,435586,435347,435427,432268,407176,372525],[237881,272215,306548,315750,324952,334154,388240,422574,453694,462896,472098,480439,481339,481419,481498,481578,481658,481737,481817,481896,481976,482056,482135,482215,482295,482374,482454,482533,482613,482693,482772,482852,482931,483011,483090,483170,483249,483329,483408,483488,483567,483647,483567,483647,483680,483760,483680,483760,483680,483760,483541,483621,483382,483462,480303,455211,420560],[240538,274872,309205,318407,327609,336811,390897,425231,456351,465553,474755,483096,483996,484076,484156,484235,484315,484395,484474,484554,484633,484713,484793,484872,484952,485032,485111,485191,485270,485350,485430,485509,485589,485668,485748,485827,485907,485987,486066,486146,486225,486305,486384,486464,486543,486623,486702,486782,486861,486941,486861,486941,486974,487054,486974,487054,486974,487054,486835,486915,486676,486756,483597,458505,423854]],mX := 470493,mY := 485509 },{ d := 9,rate := 384,bX := (-72),bY := (-56),free := [8,17,26,35,44,53,62,80],frozen := [71],rX := [[10658,53470,51544,53703,53820,53703,51544,53470,0],[8524,6599,8197,6365,0,6029,7543,6599,7216],[3443,1517,73,2811,2788,2484,1090,0,2134],[105819,103894,108095,0,1793,108445,151257,194069,208325],[21279,19353,20952,11952,0,11616,20298,19993,19970],[60097,59793,57059,17930,0,18360,54637,58812,58789],[13845,10987,13517,7078,0,6702,12823,11287,12536],[2558,1022,390,1926,1903,1599,63,0,1249]],rY := [[316,53278,51600,53512,53628,53512,51341,53278,0],[1965,286,1731,453,337,0,1264,687,1031],[3899,2221,3666,3549,3432,3316,0,392,2966],[178707,125428,125773,72494,0,3549,71683,72027,31196],[20904,14422,20671,12461,0,11772,20204,14829,19971],[60212,60096,54579,18994,0,19753,57397,59396,59279],[13577,1318,13344,7694,0,7005,12877,1629,12644],[4288,2752,4055,3938,3822,3705,0,2052,3355]],pX := [[0],[10658,53470,51544,53703,53820,53703,51544,53470,0],[19182,61994,60069,62227,62344,62227,62017,61994,60069,61667,61363,61246,61036,61013,60069,60686,7216],[22625,65437,63512,65670,65787,65670,65460,65437,65132,65110,64806,64782,64479,64456,64151,64129,63824,63801,63497,63474,63170,63147,62203,62820,9350],[128444,171256,169331,173532,171607,173765,173882,216694,259506,273762,271837,273995,274112,273995,273785,273762,273457,273435,273131,273107,272804,272781,272476,272454,272149,272126,271822,271799,271495,271472,270528,271145,217675],[149723,192535,190610,194811,192886,195044,195161,237973,280785,295041,293116,295274,295391,295274,295064,295041,294737,294714,294410,294387,294083,294060,293756,293733,293429,293406,293102,293079,292774,292752,292447,292424,292120,292097,291793,291770,291465,291443,291138,291115,237645],[209820,252632,252328,254908,254604,255141,255258,298070,340882,355138,354834,355371,355488,355371,355161,355138,354834,354811,354507,354484,354180,354157,353853,353830,353526,353503,353199,353176,352872,352849,352545,352522,352218,352195,351891,351868,351564,351541,351236,351213,350909,350886,350582,350559,350255,350232,349927,349904,296434],[223665,266477,266173,268753,268449,268986,269103,311915,354727,368983,368679,369216,369333,369216,369006,368983,368679,368656,368352,368329,368025,368002,367698,367675,367371,367348,367044,367021,366717,366694,366390,366367,366063,366040,365736,365713,365409,365386,365081,365058,364754,364731,364427,364404,364100,364077,363772,363749,363445,363422,363118,363095,362791,362768,362463,362440,308970],[226223,269035,268731,271311,271007,271544,271661,314473,357285,371541,371237,371774,371891,371774,371564,371541,371237,371214,370910,370887,370583,370560,370256,370233,369929,369906,369602,369579,369275,369252,368948,368925,368621,368598,368294,368271,367967,367944,367639,367616,367312,367289,366985,366962,366658,366635,366330,366307,366003,365980,365676,365653,365349,365326,365021,364998,364694,364671,364367,364344,364040,364017,363712,363689,310219]],pY := [[0],[316,53278,51600,53512,53628,53512,51341,53278,0],[2281,55243,53565,55477,55593,55477,55359,55243,53965,55009,54892,54776,54659,54543,53965,54309,1031],[6180,59142,57464,59376,59492,59376,59259,59143,59026,58909,58793,58675,58559,58443,58325,58209,58092,57975,57859,57742,57625,57509,56931,57275,3997],[184887,237849,236171,238083,238199,238083,237966,237850,237733,237616,237500,237382,237266,237150,237032,236916,236799,236682,236566,236449,236332,236216,235638,235982,182704,183048,129770,129652,129536,128958,129302,88471,35193],[205791,258753,257075,258987,259103,258987,258870,258754,258637,258521,258404,258287,258171,258054,257937,257821,257704,257587,257471,257354,257237,257121,257003,256887,256770,256653,256537,256420,256303,256187,255609,255953,202675,203019,149741,149623,149507,148929,149273,108442,55164],[266003,318965,318849,319199,319315,319199,319083,318966,318850,318733,318617,318500,318383,318267,318150,318033,317917,317800,317683,317567,317450,317333,317217,317100,316983,316867,316750,316633,316517,316400,316283,316166,316049,315933,315816,315699,315583,315466,315349,315232,262415,262298,209020,208903,208786,208669,208552,167721,114443],[279580,332542,332426,332776,332892,332776,332660,332543,332427,332310,332194,332077,331961,331844,331727,331611,331494,331377,331261,331144,331027,330911,330794,330677,330561,330444,330327,330211,330094,329977,329861,329744,329627,329511,329394,329277,329161,329044,328927,328810,328693,328577,328460,328343,328227,328110,327993,327876,275059,274942,221664,221547,221430,221313,221196,180365,127087],[283868,336830,336714,337064,337180,337064,336948,336831,336715,336598,336482,336365,336249,336132,336016,335899,335783,335666,335549,335433,335316,335199,335083,334966,334849,334733,334616,334499,334383,334266,334149,334033,333916,333799,333683,333566,333449,333333,333216,333099,332983,332866,332749,332632,332516,332399,332282,332165,332049,331932,331815,331698,331582,331465,331348,331231,278414,278297,225019,224902,224785,224668,224551,183720,130442]],mX := 367967,mY := 334383 },{ d := 10,rate := 256,bX := (-48),bY := (-62),free := [9,19,29,39,49,69],frozen := [59,79],rX := [[0,12595,12884,9339,12307,9339,12884,12595,278],[0,8377,20973,27333,36749,49345,61940,58752,62516],[36256,48851,41102,8550,0,29098,98195,135745,136033],[37816,38104,25787,25499,25211,24922,4690,12317,0],[8848,9137,5806,10028,0,9452,4911,10028,10316],[110503,110791,82057,27399,0,27399,81738,111368,111971]],rY := [[316,13121,13410,12226,12674,12962,13410,13121,0],[0,12805,40797,52043,56233,75920,88725,89013,89461],[29743,40815,41263,9349,0,41317,105463,144287,144735],[0,23603,41800,42088,60285,48255,78770,96967,97256],[9174,9462,6514,10198,0,8890,5428,10038,9790],[113054,113342,82399,27203,0,27203,82621,113511,114366]],pX := [[0],[0,12595,12884,9339,12307,9339,12884,12595,278],[0,12595,20973,33568,39928,49345,61940,74535,74824,75111,75400,71855,74824,74535,75400,75111,62794],[36256,48851,61446,69824,82419,88779,98196,135745,148340,156718,169313,175673,185090,197685,210280,210569,210857,211145,211433,210569,210857,211145,211433,211144,198827],[74072,86667,99262,107640,120235,126595,136012,173561,186156,194534,207129,213489,222906,235501,248096,248385,248673,248961,249249,249537,248673,248961,249249,249537,249248,236932,236644,236355,236066,223750,223461,211144,198827],[82920,95515,108110,116488,129083,135443,144860,182409,195004,203382,215977,222337,231754,244349,256944,257233,257522,258124,258413,258701,258989,259277,259565,258701,258989,259277,259565,259853,258989,259277,259565,259853,259564,247248,246960,246671,246382,234066,233777,221460,209143],[193423,206018,218613,226991,239586,245946,255363,292912,305507,313885,326480,332840,342257,354852,367447,367736,368025,368627,368916,369204,369492,369780,370068,370356,369493,370095,370384,370672,370960,371248,371536,370672,370960,371248,371536,371824,370960,371248,371536,371824,371535,359219,358931,358642,358353,346037,345748,333431,321114]],pY := [[0],[316,13121,13410,12226,12674,12962,13410,13121,0],[316,13121,41113,53918,65164,76236,89041,101846,102135,102582,102871,101687,102135,102423,102871,102582,89461],[30059,42864,70856,83661,94907,105979,118784,144603,157408,185400,198205,209451,220523,233328,246133,246581,246870,247317,247606,246422,246870,247158,247606,247317,234196],[30059,53662,71859,94459,112656,125461,136707,147779,168206,186403,209003,227200,240005,251251,262323,275128,287933,295172,306418,317490,330295,343100,343548,343837,344284,344573,344862,343837,344126,344573,344862,344573,331452],[39233,62836,81033,103633,121830,134635,145881,156953,177380,195577,218177,236374,249179,260425,271497,284302,297107,304346,315592,326664,339469,352274,352722,353011,353458,353747,354036,354482,354771,355060,354036,354324,354771,355060,354771,354164,354611,354900,354652,354363,341242],[152287,175890,194087,216687,234884,247689,258935,270007,290434,308631,331231,349428,362233,373479,384551,397356,410161,417400,428646,439718,452523,465328,465776,466065,466512,466801,467090,467536,467825,468114,468402,467378,467825,468114,468402,468848,469137,469426,468402,468690,469137,469426,469137,468530,468977,469266,469018,468729,455608]],mX := 369493,mY := 467378 },{ d := 11,rate := 640,bX := (-56),bY := (-56),free := [10,21,32,43,54,65,76],frozen := [],rX := [[558,121566,127081,127081,127081,127081,127081,121566,0],[0,6051,6051,1994,6051,2030,6051,6051,535],[0,4330,3913,4330,4330,4330,4294,4330,576],[14268,12195,354,14268,12345,14268,0,12836,14268],[558,15425,15425,13417,15425,13417,15425,15425,0],[53787,53787,53787,17670,0,17670,53081,53787,53787],[0,12800,12800,9256,10240,9256,12800,12800,0]],rY := [[317,121375,126890,126890,126890,126890,126890,121375,0],[0,7766,7766,3764,6348,4045,7766,7766,1164],[0,4518,4161,4518,4518,4518,4518,4518,40],[13412,3267,0,13412,11874,13412,257,4427,13412],[317,15235,15235,13226,15235,13226,15235,15235,0],[54273,54273,53742,17624,0,17616,54273,54273,54273],[317,11138,11138,7594,10607,7594,11138,11138,0]],pX := [[0],[558,121566,127081,127081,127081,127081,127081,121566,0],[558,121566,127617,133132,133132,133132,133132,133132,133132,133132,133132,133132,133132,133132,127617,122101,535],[558,121566,127617,133132,137462,137462,137462,137462,137462,137462,137462,137462,137462,137462,137462,137462,137462,137462,137462,137462,137462,133708,128193,122677,1111],[14826,135834,141885,147400,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,151730,147976,142461,136945,15379],[15384,136392,151259,157310,162825,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,167155,163401,157886,152370,136945,15379],[69171,190179,205046,211097,216612,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,220942,217188,211673,206157,190732,69166],[69171,190179,205046,217846,223897,229412,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,233742,229988,224473,218957,206157,190732,69166]],pY := [[0],[317,121375,126890,126890,126890,126890,126890,121375,0],[317,121375,129141,134656,134656,134656,134656,134656,134656,134656,134656,134656,134656,134656,129141,122539,1164],[317,121375,129141,134656,139174,139174,139174,139174,139174,139174,139174,139174,139174,139174,139174,139174,139174,139174,139174,139174,139174,134696,129181,122579,1204],[13729,134787,142553,148068,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,152586,148108,142593,135991,14616],[14046,135104,150022,157788,163303,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,167821,163343,157828,151226,135991,14616],[68319,189377,204295,212061,217576,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,222094,217616,212101,205499,190264,68889],[68636,189694,204612,215433,223199,228714,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,233232,228754,223239,216637,205499,190264,68889]],mX := 233742,mY := 233232 },{ d := 12,rate := 256,bX := (-48),bY := (-32),free := [11,23,35,47],frozen := [59,71],rX := [[10844,5081,1412,11868,8830,10774,0,4664,1626],[9218,6180,3108,2084,2014,990,2014,3038,0],[70889,18630,0,71913,68875,12284,69796,70820,71844],[11266,8228,5156,2117,1093,1024,0,1024,2048]],rY := [[4366,3292,1224,12470,8468,11024,0,2935,1911],[40856,33792,32768,27544,20376,9112,8088,5016,0],[64822,22152,48438,13738,36150,33078,0,10597,23965],[36864,29696,20480,13312,8192,5120,4096,1024,0]],pX := [[0],[10844,5081,1412,11868,8830,10774,0,4664,1626],[20062,17024,13952,21086,18048,19992,16954,13882,12858,13882,14906,12788,13812,10774,7702,4664,1626],[90951,87913,84841,91975,88937,90881,92999,90882,91906,90882,91906,92930,90812,91836,88798,85726,84702,85726,86750,84632,85656,82618,79546,76508,73470],[102217,99179,96141,103241,100203,102147,104265,102148,103172,102148,103172,104196,102078,103102,100064,97026,95968,96992,98016,95898,96922,93884,90846,87774,86750,87774,88798,86680,87704,84666,81594,78556,75518]],pY := [[0],[4366,3292,1224,12470,8468,11024,0,2935,1911],[45222,44148,42080,53326,49324,51880,44816,43792,42767,35703,34679,29455,22287,11024,9999,6927,1911],[110044,108970,106902,118148,114146,116702,109638,108614,107589,100525,99501,94277,87109,77893,74821,71749,66733,59668,58644,53420,46252,34989,33964,30892,25876],[146908,145834,143766,155012,151010,153566,146502,145478,144453,137389,136365,131141,123973,116805,111685,108614,107589,100525,99501,94277,87109,77893,74821,71749,66733,59668,58644,53420,46252,34989,33964,30892,25876]],mX := 86750,mY := 107590 },{ d := 13,rate := 768,bX := (-48),bY := (-48),free := [12,25,38,51,64,77],frozen := [],rX := [[558,117981,121449,119913,119913,119913,121449,117981,0],[6654,7467,7467,5931,7467,0,7467,7467,6994],[25302,26838,20658,20196,0,19520,19664,26838,23371],[16068,0,7750,16068,12238,16068,7432,640,16068],[0,9216,9216,6144,6144,6144,9216,9216,0],[60214,60214,50998,17830,0,16736,50998,60214,60214]],rY := [[316,117790,121258,119722,119722,119722,121258,117790,0],[6218,7382,7382,1445,7382,0,7382,7382,7382],[24763,26299,20498,20034,0,18945,19631,26299,22832],[7780,7780,0,7780,4194,7780,221,7780,7780],[317,10626,10626,7554,6511,7554,10626,10626,0],[61112,61112,51896,18338,0,16892,51896,61112,61112]],pX := [[0],[558,117981,121449,119913,119913,119913,121449,117981,0],[7212,124635,128103,128916,128916,127380,128916,128916,128916,128916,128916,127380,128916,128916,128443,124975,6994],[32514,149937,153405,154941,155754,155754,154218,155754,155754,155754,155754,155754,154218,155754,155754,155754,155754,155754,154218,155754,155754,155281,151814,148346,30365],[48582,166005,169473,171009,171822,171822,171009,171822,171822,171822,171822,171822,171822,171822,171822,171822,171822,171822,171822,171822,171822,171822,171822,171822,171822,171822,171349,171822,171822,171349,167882,164414,46433],[48582,166005,175221,178689,180225,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,181038,180565,177098,173630,164414,46433],[108796,226219,235435,238903,240439,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,241252,240779,237312,233844,224628,106647]],pY := [[0],[316,117790,121258,119722,119722,119722,121258,117790,0],[6534,124008,127476,128640,128640,127104,128640,128640,128640,128640,128640,127104,128640,128640,128640,125172,7382],[31297,148771,152239,153775,154939,154939,153403,154939,154939,154939,154939,154939,153403,154939,154939,154939,154939,154939,153403,154939,154939,154939,151472,148004,30214],[39077,156551,160019,161555,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,162719,159252,155784,37994],[39394,156868,167177,170645,172181,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,173345,169878,166410,155784,37994],[100506,217980,228289,231757,233293,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,234457,230990,227522,216896,99106]],mX := 241252,mY := 234457 },{ d := 14,rate := 384,bX := (-40),bY := (-40),free := [13,27,41,55,69],frozen := [],rX := [[559,11597,11615,8070,11381,8070,11579,11597,0],[9655,7175,9421,4518,0,4526,9111,9022,9040],[65128,65146,61021,21708,0,21333,59450,64764,64782],[1936,449,1752,216,0,18,1554,1572,1752],[13806,13824,6144,1536,0,1536,6144,13442,13460]],rY := [[317,13500,13483,9938,11190,10107,13483,13465,0],[8401,5052,8120,5026,0,3580,7916,6833,8085],[65099,65081,61370,22411,0,21723,59706,64800,64782],[2208,2057,2039,503,0,186,1722,1705,1758],[11255,11238,6144,1536,0,1536,6144,10752,10939]],pX := [[0],[559,11597,11615,8070,11381,8070,11579,11597,0],[10214,21252,21270,21018,21036,18556,21234,21252,21000,21018,20655,20403,20690,20708,20619,20637,9040],[75342,86380,86398,86416,86164,86182,86362,86380,86398,86146,86164,85801,85818,85998,86016,86034,85783,85800,85437,85454,85472,85490,85401,85419,73822],[77278,88316,88334,88352,88150,88168,88298,88316,88334,88132,88150,88168,87916,87934,88114,88132,88150,87898,87916,87553,87570,87750,87768,87786,87535,87552,87189,87206,87224,87242,87153,87171,75574],[91084,102122,102140,102158,102176,101974,102104,102122,102140,102158,101956,101974,101992,101740,101920,101938,101956,101974,101722,101740,101377,101556,101574,101592,101610,101359,101376,101013,101192,101210,101228,101246,100995,101012,100649,100666,100684,100702,100613,100631,89034]],pY := [[0],[317,13500,13483,9938,11190,10107,13483,13465,0],[8718,21901,21884,21620,21603,18509,21884,21866,21603,21585,21568,18023,21399,21381,21568,21550,8085],[73817,87000,86983,86965,86702,86684,86983,86965,86947,86684,86667,86649,86498,86684,86667,86649,86631,86368,86350,86199,86181,86368,86350,86332,72867],[76025,89208,89191,89173,89022,89004,89191,89173,89155,89004,88986,88857,88706,88892,88875,88857,88839,88688,88670,88407,88389,88576,88558,88540,88389,88371,88108,88090,88073,88126,88108,88090,74625],[87280,100463,100446,100429,100411,100260,100446,100429,100411,100393,100242,100224,100095,100147,100130,100113,100095,100077,99926,99908,99645,99831,99814,99796,99778,99627,99609,99346,99328,99515,99497,99479,99328,99310,99047,99029,99012,99065,99047,99029,85564]],mX := 101377,mY := 99645 },{ d := 15,rate := 512,bX := (-40),bY := (-40),free := [14,29,44,74],frozen := [59],rX := [[4194,2146,3106,1094,4256,0,3071,1387,3636],[898,1087,2048,0,960,11126,9078,12276,10228],[3425,1377,2805,757,2048,0,2048,137,1428],[17580,13263,16822,7078,0,5985,16202,14154,15582]],rY := [[2543,646,1897,0,2655,607,1897,178,2226],[1897,0,12453,10556,11807,9911,12565,14613,12565],[3141,1093,2805,757,2048,0,2048,328,1619],[17295,13484,16537,7586,0,6140,16108,14060,15773]],pX := [[0],[4194,2146,3106,1094,4256,0,3071,1387,3636],[5092,5281,6242,4194,5154,15320,13272,16470,14422,15382,13370,16532,14484,15347,13663,15912,13864],[8517,8706,9667,8086,9047,18745,16697,19895,17847,19275,17227,19957,17909,19337,17289,19337,17289,18717,16669,17960,15912,17960,16049,17340,15292],[26097,26286,27247,25666,26627,36325,34277,37475,35427,36855,34807,37537,35489,36917,34869,36917,34869,36297,34249,35540,33492,35540,33629,34920,32872,34299,32251,34162,32251,33542,31631,32922,30874]],pY := [[0],[2543,646,1897,0,2655,607,1897,178,2226],[4440,2543,14996,13099,14350,12454,15108,17156,15259,16510,15220,17268,15220,16510,14791,16839,14791],[7581,5684,18137,16240,17801,15904,18249,20297,18400,19961,18361,20409,18361,20073,18025,19980,17932,19644,17596,18887,16839,18887,17167,18458,16410],[24876,22979,35432,33535,35096,33199,35544,37592,35695,37256,35656,37704,35656,37368,35320,37275,35227,36939,34891,36182,34134,36182,34462,35753,33705,35417,33369,34995,33275,34660,32940,34231,32183]],mX := 33492,mY := 34134 },{ d := 16,rate := 512,bX := (-24),bY := (-38),free := [15,31,47,63],frozen := [79],rX := [[0,4131,8996,15685,20550,26694,31559,40721,50961],[0,4865,10276,16420,20551,26695,32839,43079,52241],[0,7222,11354,17498,22908,27773,33917,43079,53319],[0,4865,10276,16420,20551,26695,32839,43079,52241]],rY := [[28120,23193,18711,16663,18623,14238,9312,4829,0],[29636,25154,20227,15842,10915,6433,2048,0,1960],[29636,24709,19009,15397,9698,6433,2048,0,1960],[29636,25153,19009,15842,9698,6433,2048,0,1960]],pX := [[0],[0,4131,8996,15685,20550,26694,31559,40721,50961],[0,4865,10276,16420,20551,26695,32839,43079,52241,56372,61237,67926,72791,78935,83800,94040,103202],[0,7222,12087,17498,23642,27774,33918,43079,53319,59463,63595,69739,75149,80014,86158,96398,105560,110424,114556,121245,126110,132254,137119,147359,156521],[0,7222,12087,17498,23642,28507,33918,43079,53319,59463,64328,69739,75883,80015,86159,96398,105560,111704,115836,121980,127390,132255,139477,148639,157801,162665,166797,173486,178351,184495,190438,199600,208762]],pY := [[0],[28120,23193,18711,16663,18623,14238,9312,4829,0],[57756,53274,48347,46299,48259,43874,39392,34466,30080,25154,20671,18623,20583,16198,11272,6789,1960],[87392,82910,77983,75935,77895,73510,69028,64102,59716,55234,50307,48259,50219,45834,41352,36426,32040,27114,22631,20583,22543,18158,13232,8749,3920],[117028,112546,108063,105571,107531,103146,98664,94181,89352,84870,80387,77895,79855,75470,70988,66505,61676,57194,52268,50219,52179,47794,43312,38386,34000,29074,24591,22543,24503,20118,15192,10709,5880]],mX := 77967,mY := 50220 },{ d := 17,rate := 1024,bX := (-32),bY := (-32),free := [16,33,50,67],frozen := [],rX := [[559,132318,143978,143978,142884,143978,143978,132318,0],[558,7169,6075,6075,7169,7169,6617,7169,0],[558,35550,35390,35550,33106,35550,35390,35550,0],[9891,6376,5954,10050,9891,10050,0,6501,10050]],rY := [[317,132127,142693,142693,142693,142693,142693,132127,0],[317,7345,6793,7345,7345,7345,6793,7345,0],[317,35359,26302,35359,32915,35359,26302,35359,0],[4096,4096,0,4096,3779,2650,0,4096,3779]],pX := [[0],[559,132318,143978,143978,142884,143978,143978,132318,0],[1117,132876,144536,151147,151147,150053,151147,151147,151147,151147,151147,151147,151147,151147,143978,132318,0],[1675,133434,168426,180086,186697,186697,186697,186697,186697,186697,186697,186697,186697,186697,186697,186697,186697,186697,186697,186697,186697,179528,167868,132318,0],[11566,143325,178317,189977,196588,196588,196588,196747,196747,196747,196747,196747,196747,196747,196747,196747,196747,196747,196747,196747,196747,196747,196747,196747,196747,196747,196747,196747,196747,189578,177918,142368,10050]],pY := [[0],[317,132127,142693,142693,142693,142693,142693,132127,0],[634,132444,143010,150038,150038,150038,150038,150038,150038,150038,150038,150038,150038,150038,142693,132127,0],[951,132761,167803,178369,185397,185397,185397,185397,185397,185397,185397,185397,185397,185397,185397,185397,185397,185397,185397,185397,185397,178052,167486,132127,0],[5047,136857,171899,182465,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189493,189176,181831,171265,135906,3779]],mX := 196747,mY := 189493 },{ d := 18,rate := 384,bX := (-32),bY := (-16),free := [17,35,53],frozen := [71],rX := [[1998,1953,4021,5557,4844,4799,3263,1536,0],[12463,12418,16066,16022,15309,15264,0,17287,18823],[5557,3830,2294,758,713,0,1536,3072,3559]],rY := [[3390,4161,5697,7469,0,6476,4940,3404,1868],[10136,2667,0,5528,3992,4536,3000,4771,6307],[5601,4065,2529,993,1536,0,1536,3307,4079]],pX := [[0],[1998,1953,4021,5557,4844,4799,3263,1536,0],[14461,14416,18064,18020,20087,21623,21579,20866,20821,21308,22844,24380,23667,23622,22086,20359,18823],[20018,19973,23621,23577,25644,27180,27136,26423,26378,26865,28401,29937,29224,29179,27643,25916,24380,25916,27452,27939,27226,27181,25645,23918,22382]],pY := [[0],[3390,4161,5697,7469,0,6476,4940,3404,1868],[13526,14297,15833,17605,10136,16612,15076,13540,12005,10469,12240,13776,11247,12783,11247,9711,8175],[19127,19898,21434,23206,21670,22213,20677,19141,17606,19141,20912,21684,19919,20691,19155,17619,16084,15547,17083,17855,16090,16862,15326,13790,12254]],mX := 24380,mY := 17606 },{ d := 19,rate := 1152,bX := (-32),bY := (-32),free := [18,37,56,75],frozen := [],rX := [[558,117981,121575,120039,120129,120039,121575,117981,0],[2208,1701,1826,712,2208,0,2208,2118,2067],[558,21214,17078,21214,16722,21214,17078,21214,0],[1758,1668,994,1668,1758,956,0,1668,2175]],rY := [[317,117791,121349,119813,119938,119813,121349,117791,0],[2067,1941,2067,531,2067,0,2067,1941,2067],[317,21023,16887,21023,16531,21023,16887,21023,0],[1609,1483,1224,1483,1609,953,0,1162,1609]],pX := [[0],[558,117981,121575,120039,120129,120039,121575,117981,0],[2766,120189,123783,123276,123401,122287,123783,123276,123783,123693,123783,122247,123783,123693,123642,120048,2067],[3324,120747,141403,144997,144490,144997,144490,144997,144490,144997,144907,144997,144907,144997,144907,144997,144907,144997,144907,144997,144907,144856,141262,120048,2067],[5082,122505,143161,146755,146665,146755,146665,146755,146665,146755,146665,147172,146665,147172,146665,147172,146665,147172,147082,147172,147082,147172,147082,147172,147082,147172,147082,147172,147082,147031,143437,122223,4242]],pY := [[0],[317,117791,121349,119813,119938,119813,121349,117791,0],[2384,119858,123416,123290,123416,121880,123416,123290,123416,123290,123416,121880,123416,123290,123416,119858,2067],[2701,120175,140881,144439,144313,144439,144313,144439,144313,144439,144313,144439,144313,144439,144313,144439,144313,144439,144313,144439,144313,144439,140881,119858,2067],[4310,121784,142490,146048,145922,146048,145922,146048,145922,146048,145922,146048,145922,146048,145922,146048,145922,146048,145922,146048,145922,146048,145922,146048,145922,146048,145922,146048,145922,146048,142490,121467,3676]],mX := 146665,mY := 145922 },{ d := 20,rate := 512,bX := (-16),bY := (-30),free := [19,39],frozen := [59,79],rX := [[65822,52839,49438,35102,16049,11998,7060,2048,0],[65822,60810,49152,34816,24576,18432,8192,2048,0]],rY := [[105238,78614,56086,37654,23318,13078,6934,2048,0],[105238,78614,56086,37654,23318,13078,6934,4886,0]],pX := [[0],[65822,52839,49438,35102,16049,11998,7060,2048,0],[131644,126632,115260,110248,98590,84254,74014,67870,65822,60810,49438,35102,24576,18432,8192,2048,0]],pY := [[0],[105238,78614,56086,37654,23318,13078,6934,2048,0],[210476,183852,161324,142892,128556,118316,112172,110124,105238,78614,56086,37654,23318,13078,6934,4886,0]],mX := 65822,mY := 4886 },{ d := 21,rate := 768,bX := (-24),bY := (-24),free := [20,41,62],frozen := [],rX := [[11629,8665,5752,3961,4767,0,5752,8824,11071],[9825,6862,3790,718,1524,0,3949,7021,7828],[8409,9216,6144,3072,0,2354,5426,8498,6411]],rY := [[11423,8459,5546,1445,4611,0,5828,8459,11106],[9776,6812,3740,758,1759,0,4180,7252,8254],[8017,9018,6036,2964,0,2207,5279,8351,6495]],pX := [[0],[11629,8665,5752,3961,4767,0,5752,8824,11071],[21454,18491,15577,13786,14592,11629,15578,18650,20896,17933,14861,11789,12595,12773,15845,18092,18899],[29863,30670,27707,24793,23002,23808,26880,29952,29305,30112,27149,24077,21005,24076,27148,29394,27308,28115,25043,21971,21271,24343,26590,27397,25310]],pY := [[0],[11423,8459,5546,1445,4611,0,5828,8459,11106],[21199,18235,15322,12358,14387,11423,15604,18675,20882,17918,14846,11864,12865,13080,15711,18358,19360],[29216,30217,27253,24340,22404,23406,26478,29550,28899,29900,26936,23954,20883,23955,27026,29233,27377,28378,25396,22324,21431,24062,26709,27711,25855]],mX := 21005,mY := 20883 },{ d := 22,rate := 640,bX := (-24),bY := (-24),free := [21,43,65],frozen := [],rX := [[6373,5826,3302,742,0,706,3266,5826,5280],[5667,6178,3618,1093,547,0,2560,5120,5826],[13347,12605,10045,2560,0,2560,10240,12800,12253]],rY := [[6620,5897,3337,723,0,441,3337,5861,5138],[6179,6566,4006,1446,723,0,2525,5049,5862],[13577,12800,10240,2560,0,2560,9923,12483,12096]],pX := [[0],[6373,5826,3302,742,0,706,3266,5826,5280],[12040,12551,12004,9480,6920,6373,8933,11493,12199,11652,9128,6568,5827,8386,10946,11652,11106],[25387,25898,25351,24609,22085,19720,22280,24840,25546,24999,24257,21733,19174,21733,24293,24999,24453,23905,21381,18821,21186,23746,24452,23906,23359]],pY := [[0],[6620,5897,3337,723,0,441,3337,5861,5138],[12799,13186,12463,9903,7343,6620,9516,12040,12482,11759,9199,6585,5862,8386,10910,11723,11000],[26376,26763,26040,25263,22703,20197,23093,25617,26059,25336,24559,21999,19439,21999,24523,25300,24578,23855,21295,18681,20869,23393,24206,23819,23096]],mX := 19174,mY := 19439 },{ d := 23,rate := 1408,bX := (-24),bY := (-24),free := [22,45,68],frozen := [],rX := [[558,128734,136088,136902,134645,136902,136088,128734,0],[558,57054,54796,55611,56239,55611,54796,57054,0],[558,31966,25915,30523,27567,30523,25915,31966,0]],rY := [[317,128542,135896,136711,134453,136711,135896,128542,0],[317,56863,54605,55419,56048,55419,54605,56863,0],[317,31774,29517,30331,27376,30331,26142,31774,0]],pX := [[0],[558,128734,136088,136902,134645,136902,136088,128734,0],[1116,129292,185788,193142,193956,191699,193956,193142,192513,193142,193956,191699,193956,193142,185788,128734,0],[1674,129850,186346,217754,225108,225922,223665,225922,225108,224479,225108,225922,223665,225922,225108,224479,225108,225922,223665,225922,225108,217754,185788,128734,0]],pY := [[0],[317,128542,135896,136711,134453,136711,135896,128542,0],[634,128859,185405,192759,193574,191316,193574,192759,192130,192759,193574,191316,193574,192759,185405,128542,0],[951,129176,185722,217179,224533,225348,223091,225348,224533,223905,224533,225348,223091,225348,224533,223905,224533,225348,223090,225348,224533,217179,185405,128542,0]],mX := 223665,mY := 223091 },{ d := 24,rate := 512,bX := (-24),bY := (-8),free := [23,47],frozen := [71],rX := [[36590,22254,12014,5870,3822,5870,12014,14336,0],[47104,32768,18432,8192,2048,0,2048,4370,10514]],rY := [[0,14336,27354,25306,27354,33498,43738,53978,68314],[0,10240,8192,10240,16384,26624,39642,53978,68314]],pX := [[0],[36590,22254,12014,5870,3822,5870,12014,14336,0],[83694,69358,59118,52974,50926,52974,59118,61440,47104,32768,22528,16384,14336,16384,22528,24850,10514]],pY := [[0],[0,14336,27354,25306,27354,33498,43738,53978,68314],[0,14336,27354,37594,35546,37594,43738,53978,68314,82650,95668,93620,95668,101812,112052,122292,136628]],mX := 14336,mY := 35546 },{ d := 25,rate := 1280,bX := (-24),bY := (-24),free := [24,49,74],frozen := [],rX := [[558,25314,20194,23657,19677,23657,19677,24797,0],[6429,2449,5637,517,3979,0,5120,1141,5120],[11549,7569,11032,5120,0,5120,10240,6261,10240]],rY := [[317,24745,19625,23466,19487,23466,19487,24607,0],[6053,2074,5258,138,3979,0,5120,1140,5120],[11173,7194,11035,5120,0,5120,10240,6261,10240]],pX := [[0],[558,25314,20194,23657,19677,23657,19677,24797,0],[6987,31743,27763,30951,26106,30086,26106,31226,27246,30434,25314,28777,24798,29917,25938,29917,5120],[18536,43292,39312,42775,38795,41983,37655,42775,38795,42258,38278,41466,36347,41466,37487,41466,37486,40949,35554,40157,36178,40157,36178,40157,15360]],pY := [[0],[317,24745,19625,23466,19487,23466,19487,24607,0],[6370,30798,26819,30003,25540,29519,25540,30660,26681,29865,24745,28586,24607,29727,25747,29727,5120],[17543,41971,37992,41833,37854,41038,36713,41833,37854,41695,37716,40900,35780,40900,36921,40900,36921,40762,34985,39967,35988,39967,35988,39967,15360]],mX := 36347,mY := 35780 },{ d := 26,rate := 768,bX := (-24),bY := (-24),free := [25,51,77],frozen := [],rX := [[17459,16967,7946,0,4186,4838,7910,16967,16561],[12621,13186,4165,1093,406,0,3072,12129,12780],[21996,21309,12288,3072,0,3072,12288,21504,20903]],rY := [[13574,12851,3795,723,0,723,3795,12816,12093],[13133,12410,4518,1446,723,0,3072,12093,12816],[22349,21626,12288,3072,0,3072,12288,21310,20868]],pX := [[0],[17459,16967,7946,0,4186,4838,7910,16967,16561],[30080,30645,30153,21132,18060,17459,20531,29588,30239,29747,20726,17654,16967,20039,29096,29747,29341],[52076,52641,52149,51462,42441,39455,42527,51584,52235,51743,51056,42035,38963,42035,51092,51743,51337,50650,41629,38557,41543,50600,51251,50845,50244]],pY := [[0],[13574,12851,3795,723,0,723,3795,12816,12093],[26707,25984,25261,17369,14297,13856,16928,25949,26390,25667,16611,13539,12816,15888,24909,25632,24909],[49056,48333,47610,46887,38995,36205,39277,48298,48739,48016,47293,38237,35166,38238,47259,47981,47258,46535,37479,34407,37198,46219,46942,46500,45777]],mX := 38963,mY := 35166 },{ d := 27,rate := 1152,bX := (-24),bY := (-24),free := [26,53,80],frozen := [],rX := [[8340,5413,3694,766,2927,0,2676,6929,9091],[5413,7574,4646,2927,0,2161,6414,9090,6163],[8341,5413,2350,767,2928,0,2677,6930,9091]],rY := [[8509,5550,942,1213,2959,0,4608,7379,9126],[5550,7296,7567,2959,0,1746,4518,9126,6166],[8509,5550,942,1212,2959,0,4608,6250,9126]],pX := [[0],[8340,5413,3694,766,2927,0,2676,6929,9091],[13753,15914,12987,11268,8340,10501,14754,17430,14504,16665,13737,12018,9091,13343,16019,18181,15254],[22094,24255,21328,19609,16681,18842,23095,25771,22845,25006,22078,20359,17432,21684,24360,26522,23595,25756,22828,21109,20273,22949,25111,27272,24345]],pY := [[0],[8509,5550,942,1213,2959,0,4608,7379,9126],[14059,15805,16076,13117,8509,10255,13027,17635,14676,16422,16693,12085,9126,13734,16505,18252,15292],[22568,24314,24585,21626,18667,18764,21536,26144,23185,24931,25202,22243,17635,22243,25014,26761,23802,25548,25819,21211,21113,22860,25631,27378,24418]],mX := 17432,mY := 17635 },{ d := 28,rate := 768,bX := (-16),bY := (-16),free := [27,55],frozen := [],rX := [[2691,5336,8408,11480,8408,10379,7307,3072,0],[11480,7245,4173,1101,3072,0,3072,6144,8789]],rY := [[2138,5210,8282,10334,7262,10334,7262,3072,0],[10334,6144,3072,0,3072,0,2052,5124,8196]],pX := [[0],[2691,5336,8408,11480,8408,10379,7307,3072,0],[14171,16816,19888,22960,19888,21859,18787,14552,11480,14552,17624,20269,17197,19168,16096,11861,8789]],pY := [[0],[2138,5210,8282,10334,7262,10334,7262,3072,0],[12472,15544,18616,20668,17596,20668,17596,13406,10334,13406,16478,18530,15458,18530,15458,11268,8196]],mX := 11480,mY := 10334 },{ d := 29,rate := 1792,bX := (-16),bY := (-16),free := [28,57],frozen := [],rX := [[558,158196,165364,172532,171392,172532,165364,158196,0],[558,74974,67806,60638,61778,60638,67806,74974,0]],rY := [[165173,146462,165173,172341,171200,172341,165173,158005,0],[0,74466,67298,60130,61271,60130,67298,74466,67298]],pX := [[0],[558,158196,165364,172532,171392,172532,165364,158196,0],[1116,158754,233170,240338,247506,246366,247506,240338,233170,240338,247506,246366,247506,240338,233170,158196,0]],pY := [[0],[165173,146462,165173,172341,171200,172341,165173,158005,0],[165173,239639,232471,239639,246807,245666,246807,239639,232471,239639,246807,245666,246807,239639,232471,225303,67298]],mX := 233170,mY := 232471 },{ d := 30,rate := 512,bX := (-16),bY := (-16),free := [29],frozen := [59],rX := [[131072,100352,73728,51200,32768,18432,8192,2048,0]],rY := [[131072,100352,73728,51200,32768,18432,8192,2048,0]],pX := [[0],[131072,100352,73728,51200,32768,18432,8192,2048,0]],pY := [[0],[131072,100352,73728,51200,32768,18432,8192,2048,0]],mX := 0,mY := 0 },{ d := 31,rate := 1920,bX := (-16),bY := (-16),free := [30,61],frozen := [],rX := [[558,139486,153076,160756,158592,160756,153076,145396,0],[558,67806,60126,52446,54610,52446,60126,67806,0]],rY := [[7680,0,7680,15360,13195,15360,7680,0,7680],[0,67298,59618,51938,54103,51938,59618,67298,59618]],pX := [[0],[558,139486,153076,160756,158592,160756,153076,145396,0],[1116,140044,207292,220882,228562,226398,228562,220882,213202,220882,228562,226398,228562,220882,213202,145396,0]],pY := [[0],[7680,0,7680,15360,13195,15360,7680,0,7680],[7680,74978,67298,74978,82658,80493,82658,74978,67298,74978,82658,80493,82658,74978,67298,74978,67298]],mX := 213202,mY := 67298 },{ d := 32,rate := 1024,bX := (-16),bY := (-16),free := [31,63],frozen := [],rX := [[51445,42250,33693,29597,22483,18387,13086,4096,0],[51445,42455,37154,33058,25944,21848,13291,4096,0]],rY := [[529,0,4096,8257,12353,16061,20157,24319,27251],[0,2932,7028,11190,14898,18994,22829,27251,26722]],pX := [[0],[51445,42250,33693,29597,22483,18387,13086,4096,0],[102890,93900,88599,84503,77389,73293,64736,55541,51445,46144,40235,34934,26377,21848,13291,4096,0]],pY := [[0],[529,0,4096,8257,12353,16061,20157,24319,27251],[529,3461,7557,11719,15427,19523,23358,27780,27251,31347,35509,39604,43313,47408,51570,54502,53973]],mX := 51445,mY := 27251 },{ d := 33,rate := 1280,bX := (-16),bY := (-16),free := [32,65],frozen := [],rX := [[417,5537,10657,26017,27643,24924,10240,5120,0],[27643,22523,7646,2719,0,1626,6746,22106,27226]],rY := [[357,5477,10597,25610,27445,24171,10240,5120,0],[27445,22325,8394,3274,0,1835,6955,21968,27088]],pX := [[0],[417,5537,10657,26017,27643,24924,10240,5120,0],[28060,33180,38300,53660,55286,52567,47447,32763,27643,32763,48123,53243,54869,52150,37466,32346,27226]],pY := [[0],[357,5477,10597,25610,27445,24171,10240,5120,0],[27802,32922,38042,53055,54890,51616,46496,32565,27445,32565,47578,52698,54533,51259,37328,32208,27088]],mX := 27643,mY := 27445 },{ d := 34,rate := 1024,bX := (-16),bY := (-16),free := [33,67],frozen := [],rX := [[0,4096,8734,5189,5382,4096,8192,4096,0],[8734,4638,542,4638,3352,3545,0,4096,8734]],rY := [[0,4096,8192,4096,5015,4096,8192,4096,0],[10597,6501,2405,6501,5582,6501,0,6501,10597]],pX := [[0],[0,4096,8734,5189,5382,4096,8192,4096,0],[8734,12830,17468,13923,14116,13372,16926,12830,8734,12830,17468,13923,14116,12830,16926,12830,8734]],pY := [[0],[0,4096,8192,4096,5015,4096,8192,4096,0],[10597,14693,18789,14693,15612,14693,18789,14693,10597,14693,18789,14693,15612,14693,18789,14693,10597]],mX := 8734,mY := 10597 },{ d := 35,rate := 1536,bX := (-16),bY := (-16),free := [34,69],frozen := [],rX := [[417,6561,12705,20004,18046,18910,5626,6144,0],[20004,13860,7238,1094,1958,0,6144,13443,19587]],rY := [[358,6502,12646,20321,17996,18875,12288,6144,0],[20321,14177,7590,1446,2325,0,6144,13819,19963]],pX := [[0],[417,6561,12705,20004,18046,18910,5626,6144,0],[20421,26565,32709,40008,38050,38914,32770,26148,20004,26148,33447,39591,37633,38497,25213,25731,19587]],pY := [[0],[358,6502,12646,20321,17996,18875,12288,6144,0],[20679,26823,32967,40642,38317,39196,33052,26465,20321,26465,34140,40284,37959,38838,32251,26107,19963]],mX := 20004,mY := 20321 },{ d := 36,rate := 768,bX := (-16),bY := 0,free := [35],frozen := [71],rX := [[196608,150528,110592,76800,49152,27648,12288,3072,0]],rY := [[0,3072,12288,27648,49152,76800,110592,150528,196608]],pX := [[0],[196608,150528,110592,76800,49152,27648,12288,3072,0]],pY := [[0],[0,3072,12288,27648,49152,76800,110592,150528,196608]],mX := 0,mY := 0 },{ d := 37,rate := 2304,bX := (-16),bY := (-16),free := [36,73],frozen := [],rX := [[558,117981,127197,130503,131410,130503,127197,117981,0],[0,45744,36528,33222,32315,33222,36528,45744,54960]],rY := [[18432,9216,18432,21737,22645,16896,18432,9216,0],[22645,13429,4213,5749,0,908,3980,13429,4213]],pX := [[0],[558,117981,127197,130503,131410,130503,127197,117981,0],[558,117981,163725,172941,176247,177154,176247,172941,163725,172941,182157,185463,186370,185463,182157,172941,54960]],pY := [[0],[18432,9216,18432,21737,22645,16896,18432,9216,0],[41077,31861,41077,44382,45290,39541,41077,31861,22645,31861,35166,36074,30325,31861,22645,13429,4213]],mX := 163725,mY := 22645 },{ d := 38,rate := 1152,bX := (-16),bY := (-16),free := [37,75],frozen := [],rX := [[417,5025,9633,5025,9252,4644,9216,4608,0],[9633,5025,417,4989,381,4608,0,4608,9216]],rY := [[317,4644,9216,5523,9202,4608,9216,4608,0],[9216,4608,0,4608,14,3693,0,4572,8899]],pX := [[0],[417,5025,9633,5025,9252,4644,9216,4608,0],[10050,14658,19266,14658,18885,14622,18849,14241,9633,14241,18849,14241,18468,13860,18432,13824,9216]],pY := [[0],[317,4644,9216,5523,9202,4608,9216,4608,0],[9533,13860,18432,14739,18418,13824,18432,13824,9216,13824,18115,14422,18101,13788,18115,13507,8899]],mX := 9633,mY := 9216 },{ d := 39,rate := 1536,bX := (-16),bY := (-16),free := [38,77],frozen := [],rX := [[417,6561,12705,31137,50400,30720,12288,6144,0],[50400,44256,24576,6144,0,6144,24576,43839,49983]],rY := [[357,6501,12645,31077,49669,30720,12288,6144,0],[49669,43525,24576,6144,0,6144,24576,43168,49312]],pX := [[0],[417,6561,12705,31137,50400,30720,12288,6144,0],[50817,56961,63105,81537,100800,94656,74976,56544,50400,56544,74976,94239,100383,80703,62271,56127,49983]],pY := [[0],[357,6501,12645,31077,49669,30720,12288,6144,0],[50026,56170,62314,80746,99338,93194,74245,55813,49669,55813,74245,92837,98981,80032,61600,55456,49312]],mX := 50400,mY := 49669 },{ d := 40,rate := 1024,bX := 0,bY := (-14),free := [39],frozen := [79],rX := [[0,4096,16384,36864,65536,102400,147456,200704,262144]],rY := [[200704,147456,102400,65536,36864,16384,4096,0,4096]],pX := [[0],[0,4096,16384,36864,65536,102400,147456,200704,262144]],pY := [[0],[200704,147456,102400,65536,36864,16384,4096,0,4096]],mX := 0,mY := 0 }
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem c73_ok_check : checkS1Any c73_n shared_phiL shared_wL c73_pins c73_sc c73_rows c73_cols c73_forbMs c73_bands c73_menus = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem c73_ok_cap : decide (totalCap c73_n c73_sc shared_phiL c73_rows c73_cols c73_bands < c73_sc * (4 * ((c73_target : Int) + 1))) = true := by rfl

def c79_n : Nat := 9
def c79_target : Nat := 298863
def c79_sc : Int := 128
def c79_pins : List (Nat × Nat) := [(59,0),(71,8),(79,79)]
set_option maxRecDepth 200000 in
def c79_rows : List Int := [3990972,4072892,4102738,4184658,4128338,4368170,4133458,4230620,4087059,4400497,3630044,4793625,3660763,4401036,4593251,4562380,3547120,4917762,3661981,4794617,4560825,4432821,3582067,5142286,4288933,4470379,4608397,4916711,3746658,5163062,3486549,4820573,4591182,4401273,4737618,4961457,3858998,4499378,4621608,4885224,3990972,5209394,3990972,4712727,5004255,4066751,3990972,5253586,4133458,4885431,4211376,4785464,3990972,5216269,4394823,5159649,4309680,3973807,3990972,7356416,3990972,4022049,4995065,4832624,4415444,5235978,3990972,4702803,4238782,5304906,3990972,7061504,3990972,4231885,5046096,4827310,4408284,5294362,3990972,5132800,4609819]
set_option maxRecDepth 200000 in
def c79_cols : List Int := [0,(-1266722),(-2098577),(-2520578),(-2650828),(-2520578),(-2095126),(-1273534),0,(-1270492),(-2375250),(-3012690),(-3339858),(-3436776),(-3339858),(-3012690),(-2375250),(-1272803),(-2097172),(-3012690),(-3525202),(-3757138),(-3825084),(-3757138),(-3525202),(-3012690),(-2093631),(-2521110),(-3339858),(-3757138),(-3908028),(-3949500),(-3908028),(-3757138),(-3339858),(-2520731),(-2650067),(-3436776),(-3825084),(-3949500),(-3990972),(-3949500),(-3825084),(-3436776),(-2650543),(-2519404),(-3339858),(-3757138),(-3908028),(-3949500),(-3908028),(-3757138),(-3339479),(-2519025),(-2094157),(-3012690),(-3525202),(-3757138),(-3825084),(-3757138),(-3525202),(-3012690),(-2090389),(-1272360),(-2375250),(-3012690),(-3339858),(-3436776),(-3339479),(-3012690),(-2375250),(-1273977),22454,(-1272612),(-2093005),(-2520540),(-2649690),(-2520540),(-2087506),0,0]
set_option maxRecDepth 200000 in
def c79_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 200000 in
def c79_menus : List (List (Nat × Nat)) := [
  [],[],[],[],[],[(0,0)],[],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(0,1),(5,0)],[(6,0)],[(7,0)],[(8,0)],[(1,1),(9,0)],[(10,0)],[(0,2),(2,1),(11,0)],[(12,0)],[(3,1),(13,0)],[(14,0)],[(4,1),(15,0)],[(16,0)],[(0,3),(1,2),(5,1),(17,0)],[(18,0)],[(6,1),(19,0)],[(2,2),(20,0)],[(7,1),(21,0)],[(22,0)],[(0,4),(3,2),(8,1),(23,0)],[(24,0)],[(1,3),(9,1),(25,0)],[(4,2),(26,0)],[(10,1),(27,0)],[(28,0)],[(0,5),(2,3),(5,2),(11,1),(29,0)],[(30,0)],[(12,1),(31,0)],[(6,2),(32,0)],[(1,4),(3,3),(13,1),(33,0)],[],[(0,6),(7,2),(14,1)],[],[(4,3),(15,1)],[(2,4),(8,2)],[(16,1)],[],[(0,7),(1,5),(5,3),(9,2),(17,1)],[],[(3,4),(18,1)],[(10,2)],[(6,3),(19,1)],[],[(0,8),(2,5),(11,2),(20,1)],[(4,4)],[(1,6),(7,3),(21,1)],[(12,2)],[(22,1)],[],[],[],[(24,1)],[(2,6),(14,2)],[(1,7),(9,3),(25,1)],[(6,4)],[(0,9),(4,5),(15,2),(26,1)],[],[(10,3),(27,1)],[(16,2)],[(3,5),(7,4),(28,1)],[],[],[],[(30,1)],[(8,3),(18,2)],[(12,3),(31,1)],[(4,6)],[(0,10),(6,5),(19,2),(32,1)],[],[],[(2,7),(20,2)]
]
set_option maxRecDepth 200000 in
def c79_bands : List Band1 := [
  { d := 6,rate := 256,bX := (-104),bY := (-88),free := [5,11,17,23,29,35,41,47,53,65,77],frozen := [59,71],rX := [[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616]],rY := [[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616]],pX := [[0],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080,8282,8484,8686,8888,9090,9292,9494,9696],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080,8282,8484,8686,8888,9090,9292,9494,9696,9898,10100,10302,10504,10706,10908,11110,11312],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080,8282,8484,8686,8888,9090,9292,9494,9696,9898,10100,10302,10504,10706,10908,11110,11312,11514,11716,11918,12120,12322,12524,12726,12928],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080,8282,8484,8686,8888,9090,9292,9494,9696,9898,10100,10302,10504,10706,10908,11110,11312,11514,11716,11918,12120,12322,12524,12726,12928,13130,13332,13534,13736,13938,14140,14342,14544],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080,8282,8484,8686,8888,9090,9292,9494,9696,9898,10100,10302,10504,10706,10908,11110,11312,11514,11716,11918,12120,12322,12524,12726,12928,13130,13332,13534,13736,13938,14140,14342,14544,14746,14948,15150,15352,15554,15756,15958,16160],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080,8282,8484,8686,8888,9090,9292,9494,9696,9898,10100,10302,10504,10706,10908,11110,11312,11514,11716,11918,12120,12322,12524,12726,12928,13130,13332,13534,13736,13938,14140,14342,14544,14746,14948,15150,15352,15554,15756,15958,16160,16362,16564,16766,16968,17170,17372,17574,17776]],pY := [[0],[0,202,404,606,808,1010,1212,1414,1616],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080,8282,8484,8686,8888,9090,9292,9494,9696],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080,8282,8484,8686,8888,9090,9292,9494,9696,9898,10100,10302,10504,10706,10908,11110,11312],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080,8282,8484,8686,8888,9090,9292,9494,9696,9898,10100,10302,10504,10706,10908,11110,11312,11514,11716,11918,12120,12322,12524,12726,12928],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080,8282,8484,8686,8888,9090,9292,9494,9696,9898,10100,10302,10504,10706,10908,11110,11312,11514,11716,11918,12120,12322,12524,12726,12928,13130,13332,13534,13736,13938,14140,14342,14544],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080,8282,8484,8686,8888,9090,9292,9494,9696,9898,10100,10302,10504,10706,10908,11110,11312,11514,11716,11918,12120,12322,12524,12726,12928,13130,13332,13534,13736,13938,14140,14342,14544,14746,14948,15150,15352,15554,15756,15958,16160],[0,202,404,606,808,1010,1212,1414,1616,1818,2020,2222,2424,2626,2828,3030,3232,3434,3636,3838,4040,4242,4444,4646,4848,5050,5252,5454,5656,5858,6060,6262,6464,6666,6868,7070,7272,7474,7676,7878,8080,8282,8484,8686,8888,9090,9292,9494,9696,9898,10100,10302,10504,10706,10908,11110,11312,11514,11716,11918,12120,12322,12524,12726,12928,13130,13332,13534,13736,13938,14140,14342,14544,14746,14948,15150,15352,15554,15756,15958,16160,16362,16564,16766,16968,17170,17372,17574,17776]],mX := 10504,mY := 8888 },{ d := 8,rate := 512,bX := (-64),bY := (-50),free := [7,15,23,31,39,47,55,63],frozen := [71,79],rX := [[1137,67081,65435,67687,66041,67308,65435,66701,0],[31548,29902,30942,29069,30335,18766,13950,9134,0],[96472,94826,102807,35535,0,35535,101094,99721,100988],[13668,13365,4052,12759,0,12152,2862,11546,11243],[311163,310860,244158,94077,0,76860,72044,67228,527],[282859,283768,190932,58124,0,49730,177944,281949,281646],[94704,88573,94097,30604,0,37681,92885,92582,92279],[6777,6474,4426,5868,0,5261,3213,4655,4352]],rY := [[0,71051,53226,71658,65664,71278,53226,70672,475],[17837,13976,17458,17269,17079,14907,6315,2173,0],[105887,88360,88839,29260,0,41144,104750,94732,102388],[12712,9648,11727,12143,0,11764,10968,8511,11195],[244714,245949,200576,75708,0,12728,115472,113300,43103],[303593,279747,181095,52737,0,56429,188463,292877,302076],[93224,90036,92845,36540,0,41281,92087,86175,91708],[2616,2427,2237,2048,0,1669,1479,1290,1100]],pX := [[0],[1137,67081,65435,67687,66041,67308,65435,66701,0],[32685,98629,96983,99235,97589,98856,97210,98250,96603,97643,95770,97036,85467,80651,75835,66701,0],[129157,195101,193455,201436,199790,202042,200396,201663,200017,201057,199410,200450,198577,199844,198198,199238,197591,198631,196758,198024,186455,181639,176823,167689,100988],[142825,208769,208466,215104,214801,215710,215407,215331,215028,214725,214422,214118,213816,213512,213209,212906,212603,212300,211997,211693,211390,211087,210784,210481,210177,209874,209570,209267,197698,192882,188066,178932,112231],[453988,519932,519629,526267,525964,526873,526570,526494,526191,525888,525585,525282,524979,524676,524372,524069,523766,523463,523160,522857,522553,522250,521947,521644,521341,521037,520734,520430,520127,508558,503742,498926,489792,423091,356389,264926,260110,255294,246160,179459,112758],[736847,802791,803700,809126,810035,809732,810641,810338,810262,809959,809656,809353,809050,808747,808444,808140,807837,807534,807231,806928,806625,806322,806018,805715,805412,805109,804806,804503,804199,803896,803593,803290,802987,802683,802380,802076,801773,790204,785388,780572,771438,704737,638035,546572,541756,536940,527806,461105,394404],[831551,897495,898404,903830,904739,904436,905345,905042,904966,904663,904360,904057,903754,903451,903148,902844,902541,902238,901935,901632,901329,901026,900723,900419,900116,899813,899510,899207,898904,898601,898297,897994,897691,897388,897085,896782,896478,896175,895872,895569,895266,894962,894659,894355,894052,882483,877667,872851,863717,797016,730314,638851,634035,629219,620085,553384,486683],[838328,904272,905181,910607,911516,911213,912122,911819,911743,911440,911137,910834,910531,910228,909925,909622,909319,909016,908712,908409,908106,907803,907500,907197,906894,906591,906287,905984,905681,905378,905075,904772,904469,904165,903862,903559,903256,902953,902650,902346,902043,901740,901437,901134,900830,900527,900224,899921,899618,899314,899011,898707,898404,886835,882019,877203,868069,801368,734666,643203,638387,633571,624437,557736,491035]],pY := [[0],[0,71051,53226,71658,65664,71278,53226,70672,475],[17837,88888,85027,89495,88320,89116,88927,88737,88547,88357,87941,87751,85579,76987,72845,70672,475],[123724,194775,190914,195382,194207,195003,194814,194624,194434,194245,193828,193866,193677,193487,193297,193107,192691,192501,190329,190139,187967,179375,175233,173060,102863],[136436,207487,204423,208094,206919,207715,207526,207336,207146,206957,206767,206578,206389,206199,206009,205820,205630,205441,205251,205061,204872,204682,204492,204302,203886,203696,201524,201334,199162,190570,186428,184255,114058],[381150,452201,453436,452808,454043,452868,453664,453475,453285,453095,452906,452716,452527,452338,452148,451958,451769,451579,451390,451200,451010,450821,450631,450441,450251,449835,449645,447473,447283,445111,436519,432377,430204,384831,314634,312462,303870,299728,297555,227358,157161],[684743,755794,757029,756401,757636,756461,757257,757068,756878,756688,756499,756309,756120,755931,755741,755551,755362,755172,754983,754793,754603,754414,754224,754034,753845,753655,753466,753276,753086,752897,752707,752517,752327,751911,751721,749549,749359,747187,738595,734453,732280,686907,616710,614538,605946,601804,599631,529434,459237],[777967,849018,850253,849625,850860,849685,850481,850292,850102,849913,849723,849533,849344,849155,848965,848776,848586,848396,848207,848018,847828,847639,847449,847259,847070,846880,846691,846501,846311,846122,845932,845742,845553,845363,845174,844984,844794,844605,844415,844225,844035,843619,843429,841257,841067,838895,830303,826161,823988,778615,708418,706246,697654,693512,691339,621142,550945],[780583,851634,852869,852680,853476,853287,853097,852908,852719,852529,852340,852150,851961,851771,851582,851392,851203,851013,850824,850634,850445,850255,850066,849876,849687,849497,849308,849118,848929,848739,848549,848360,848170,847981,847791,847601,847412,847222,847032,846843,846653,846464,846274,846084,845895,845705,845515,845325,845135,844719,844529,842357,842167,839995,831403,827261,825088,779715,709518,707346,698754,694612,692439,622242,552045]],mX := 904469,mY := 849497 },{ d := 9,rate := 768,bX := (-72),bY := (-56),free := [8,17,26,35,44,53,62,80],frozen := [71],rX := [[1137,110089,105902,111147,111297,110768,105902,109709,0],[13163,8977,12105,6312,0,6982,9987,9458,8929],[9029,4843,771,7441,6912,6382,1418,0,4794],[4186,0,5245,5395,6303,82668,191619,300571,316737],[42130,37944,41071,22219,0,21638,38954,38424,37895],[139211,138681,124273,36315,0,37632,118387,135505,134976],[27827,20241,26768,13036,0,12227,24651,21579,23592],[6248,3176,1588,4660,4130,3601,529,0,2013]],rY := [[0,109712,106386,110771,110921,110391,107065,109333,475],[14028,10701,12969,9643,0,9264,10852,10322,9793],[7511,4185,1058,5923,5394,4864,0,533,3276],[364663,356648,247790,138933,0,137874,137345,136816,136286],[43086,25272,42027,23610,0,23602,39910,25246,38851],[141629,141548,126928,39316,0,37853,119974,138372,137843],[29271,5715,28212,14915,0,16249,26095,5021,25036],[8870,3651,4210,7282,6752,6223,3151,0,4635]],pX := [[0],[1137,110089,105902,111147,111297,110768,105902,109709,0],[14300,123252,119066,124310,124460,123931,123402,122873,119547,121814,121284,120755,120226,119697,119167,118638,8929],[23329,132281,128095,133339,133489,132960,132431,131902,131372,130843,130314,129785,129255,128726,128196,127667,127138,126609,126079,125550,125020,124491,123961,123432,13723],[27515,136467,132281,137526,137676,138584,214949,323900,432852,449018,444832,450076,450226,449697,449168,448639,448109,447580,447051,446522,445992,445463,444933,444404,443875,443346,442816,442287,441757,441228,440698,440169,330460],[69645,178597,174411,179656,179806,180714,257079,366030,474982,491148,486962,492206,492356,491827,491298,490769,490239,489710,489181,488652,488122,487593,487063,486534,486005,485476,484946,484417,483887,483358,482829,482300,481770,481241,480711,480182,479652,479123,478593,478064,368355],[208856,317808,317278,318867,319017,319925,396290,505241,614193,630359,629829,631417,631567,631038,630509,629980,629450,628921,628392,627863,627333,626804,626274,625745,625216,624687,624157,623628,623098,622569,622040,621511,620981,620452,619922,619393,618863,618334,617805,617276,616746,616217,615687,615158,614628,614099,613569,613040,503331],[236683,345635,345105,346694,346844,347752,424117,533068,642020,658186,657656,659244,659394,658865,658336,657807,657277,656748,656219,655690,655160,654631,654101,653572,653043,652514,651984,651455,650925,650396,649867,649338,648808,648279,647749,647220,646691,646162,645632,645103,644573,644044,643514,642985,642456,641927,641397,640868,640338,639809,639279,638750,638220,637691,637161,636632,526923],[242931,351883,351353,352942,353092,354000,430365,539316,648268,664434,663904,665492,665642,665113,664584,664055,663525,662996,662467,661938,661408,660879,660350,659820,659291,658762,658232,657703,657174,656644,656115,655586,655056,654527,653998,653468,652939,652410,651880,651351,650822,650292,649763,649233,648704,648175,647645,647116,646587,646057,645528,644998,644469,643940,643410,642881,642351,641822,641292,640763,640233,639704,639174,638645,528936]],pY := [[0],[0,109712,106386,110771,110921,110391,107065,109333,475],[14028,123740,120414,124799,124949,124419,123890,123361,120035,122302,121773,121243,120714,120185,119655,119126,10268],[21539,131251,127925,132310,132460,131930,131401,130872,130343,129813,129284,128755,128225,127696,127167,126637,126108,125579,125049,124520,123990,123461,122931,122402,13544],[386202,495914,492588,496973,497123,496593,496064,495535,495006,494476,493947,493418,492888,492359,491830,491300,490771,490242,489712,489183,488653,488124,487594,487065,479050,370192,261336,260806,260277,259747,259218,258688,149830],[429288,539000,535674,540059,540209,539679,539150,538621,538092,537562,537033,536504,535974,535445,534916,534386,533857,533328,532798,532269,531740,531210,530681,530152,529622,529093,528563,528034,527504,526975,526445,525916,517901,409043,300187,299657,299128,298598,298069,297539,188681],[570917,680629,680548,681688,681838,681757,681227,680698,680169,679640,679110,678581,678052,677522,676993,676464,675935,675405,674876,674347,673817,673288,672759,672229,671700,671171,670641,670112,669583,669053,668524,667995,667465,666936,666406,665877,665347,664818,664288,663759,655744,546886,438030,437500,436971,436441,435912,435382,326524],[600188,709900,709819,710959,711109,711028,710498,709969,709440,708911,708381,707852,707323,706793,706264,705735,705206,704676,704147,703618,703088,702559,702030,701500,700971,700442,699912,699383,698854,698324,697795,697266,696736,696207,695678,695148,694619,694090,693560,693031,692501,691972,691442,690913,690383,689854,689324,688795,680780,571922,463066,462536,462007,461477,460948,460418,351560],[609058,718770,718689,719829,719979,719898,719368,718839,718310,717781,717251,716722,716193,715663,715134,714605,714076,713546,713017,712488,711958,711429,710900,710370,709841,709312,708782,708253,707724,707194,706665,706136,705606,705077,704548,704018,703489,702960,702430,701901,701372,700842,700313,699783,699254,698725,698195,697666,697136,696607,696077,695548,695018,694489,693959,693430,685415,576557,467701,467171,466642,466112,465583,465053,356195]],mX := 652939,mY := 707724 },{ d := 10,rate := 512,bX := (-48),bY := (-50),free := [9,19,29,39,49,69],frozen := [59,79],rX := [[1137,26470,27639,21495,27305,21495,27639,26470,0],[0,25333,50667,51836,62352,101504,126838,126003,127172],[116214,117383,92164,9108,0,79113,218456,304781,303946],[107547,106712,80242,79073,77904,0,64432,77403,50932],[15662,14827,9337,18044,0,18348,8333,18682,17847],[251164,252332,175614,60416,0,59521,173410,253305,255353]],rY := [[0,28906,30075,28059,26858,28027,30075,28906,405],[0,18760,47666,48834,50882,79788,108694,109863,111911],[45332,113646,83401,13577,0,80051,193434,189643,251246],[89216,91264,62763,34261,33092,35140,0,35108,33092],[10756,11925,9251,16021,0,16400,7386,15553,17601],[237244,235228,164859,53869,0,53869,161410,242041,244089]],pX := [[0],[1137,26470,27639,21495,27305,21495,27639,26470,0],[1137,26470,51804,77137,78306,102641,127975,153308,154477,153642,154811,153308,154477,153642,154811,153642,127172],[117351,142684,168018,193351,194520,218855,244189,305918,331251,356585,381918,383087,407422,432756,458089,459258,458423,459592,458757,459258,458423,459592,458757,457588,431118],[224898,250231,275565,300898,302067,326402,351736,413465,438798,464132,489465,490634,514969,540303,565636,566805,565970,567139,566304,566805,565970,567139,566304,565469,564300,537830,536661,535826,536995,536160,534991,508521,482050],[240560,265893,291227,316560,317729,342064,367398,429127,454460,479794,505127,506296,530631,555965,581298,582467,581632,583680,584849,584014,585183,584348,585487,584652,585821,584986,585487,584652,585821,584986,584151,583316,582147,555677,554508,555677,554842,554007,552838,526368,499897],[491724,517057,542391,567724,568893,593228,618562,680291,705624,730958,756291,757460,781795,807129,832462,833631,834799,834844,836013,837181,836347,837515,836680,837820,836985,839033,840202,839367,840536,839701,840840,840005,841174,840339,840840,840005,841174,840339,839504,838669,837500,811030,809861,811030,810195,809360,808191,781721,755250]],pY := [[0],[0,28906,30075,28059,26858,28027,30075,28906,405],[0,28906,47666,76572,77741,79788,108694,137600,138769,140817,141986,139970,138769,139938,141986,140817,112316],[45332,113646,142552,161312,190218,191387,193434,222340,251246,280152,298912,327818,328987,331034,359940,388846,390015,392063,393232,391216,390015,391184,393232,392063,363562],[134548,202862,231768,250528,279434,281482,282651,311556,340462,369368,388128,417034,419082,420251,449156,478062,480110,481279,483327,484496,482480,481279,482448,484496,483327,454826,426325,428372,427203,428340,427171,425155,396654],[145304,213618,242524,261284,290190,292238,293407,322312,351218,380124,398884,427790,429838,431007,459912,488818,490866,492035,494083,496131,497300,499348,500517,499727,500896,498880,500928,502097,500896,499727,500049,502097,500928,472427,444740,445973,444804,445941,444772,442756,414255],[382548,450862,479768,498528,527434,529482,530651,559556,588462,617368,636128,665034,667082,668251,697156,726062,728110,729279,731327,733375,734544,736592,737761,736971,738140,736124,738172,740220,741389,743437,744606,743816,744985,742969,745017,746186,744985,743816,744138,746186,745017,716516,688829,690062,688893,690030,688861,686845,658344]],mX := 836985,mY := 736124 },{ d := 11,rate := 1280,bX := (-56),bY := (-56),free := [10,21,32,43,54,65,76],frozen := [],rX := [[1137,245902,257016,257016,257016,257016,257016,245902,0],[0,11114,11114,3946,11114,3946,11114,11114,2],[39,10870,10870,10870,10870,9165,10870,10870,0],[29471,14168,1309,29471,23133,29471,0,15874,29471],[1137,16525,16525,13453,16525,13453,16525,16525,0],[116176,116176,111056,36385,0,34275,107002,116176,116176],[1137,24568,24568,18424,19448,18424,24568,24568,0]],rY := [[0,245525,256639,256639,256639,256639,256639,245525,476],[0,11114,11114,3946,11114,3946,11114,11114,475],[338,10638,10638,10638,10638,10638,10638,10638,0],[29676,19654,3451,29676,23585,29676,0,19654,29676],[0,32383,32383,29311,16149,29311,32383,32383,475],[116112,116112,110992,34665,0,34261,106733,116112,116112],[0,24191,24191,19071,19071,18047,24191,24191,475]],pX := [[0],[1137,245902,257016,257016,257016,257016,257016,245902,0],[1137,245902,257016,268130,268130,268130,268130,268130,268130,268130,268130,268130,268130,268130,257018,245904,2],[1176,245941,257055,268169,279000,279000,279000,279000,279000,279000,279000,279000,279000,279000,279000,279000,279000,279000,279000,279000,279000,268130,257018,245904,2],[30647,275412,286526,297640,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,308471,297601,286489,275375,29473],[31784,276549,291937,303051,314165,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,324996,314126,303014,291900,275375,29473],[147960,392725,408113,419227,430341,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,441172,430302,419190,408076,391551,145649],[149097,393862,417293,432681,443795,454909,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,465740,454870,443758,432644,416119,391551,145649]],pY := [[0],[0,245525,256639,256639,256639,256639,256639,245525,476],[0,245525,256639,267753,267753,267753,267753,267753,267753,267753,267753,267753,267753,267753,257114,246000,951],[338,245863,256977,268091,278391,278391,278391,278391,278391,278391,278391,278391,278391,278391,278391,278391,278391,278391,278391,278391,278391,267753,257114,246000,951],[30014,275539,286653,297767,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,308067,297429,286790,275676,30627],[30014,275539,307922,319036,330150,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,340450,329812,319173,308059,276151,31102],[146126,391651,424034,435148,446262,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,456562,445924,435285,424171,392263,147214],[146126,391651,424034,448225,459339,470453,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,480753,470115,459476,448362,424646,392738,147689]],mX := 465740,mY := 480753 },{ d := 12,rate := 512,bX := (-48),bY := (-32),free := [11,23,35,47],frozen := [59,71],rX := [[17537,12438,3823,23681,18582,21571,0,11374,4653],[14355,9257,4158,2110,2048,0,2048,8192,6144],[107910,117085,75142,5053,0,26754,84975,107829,113973],[13478,12350,6206,4158,2110,2048,0,2048,8192]],rY := [[12922,11025,6307,26600,19869,26196,0,9812,7764],[94208,79872,61440,47104,32768,18432,8192,2048,0],[143079,128743,114407,83687,81639,18432,16384,2048,0],[94208,75776,61440,47104,32768,18432,8192,2048,0]],pX := [[0],[17537,12438,3823,23681,18582,21571,0,11374,4653],[31892,26794,21695,38036,32938,35926,30828,25729,23681,25729,31873,29825,29763,27715,19566,17518,10797],[139802,148977,143879,145946,155121,150023,153011,147913,145865,140767,145865,152009,146911,149899,144801,139702,137654,139702,145846,143798,143736,141688,133539,131491,124770],[153280,162455,161327,159424,168599,167471,166489,165361,160263,158215,159343,165487,164359,163377,162249,157151,154057,153180,159324,160201,157214,158091,154038,147894,145846,147894,154038,151990,151928,149880,141731,139683,132962]],pY := [[0],[12922,11025,6307,26600,19869,26196,0,9812,7764],[107130,105233,100515,120808,114077,120404,106068,104020,101972,87636,69204,54868,40532,26196,15956,9812,7764],[250209,248312,243594,263887,257156,263483,249147,247099,245051,230715,216379,202043,183611,169275,159035,152891,150843,136507,122171,91451,89403,26196,24148,9812,7764],[344417,342520,337802,358095,351364,357691,343355,341307,339259,324923,310587,296251,277819,263483,253243,247099,245051,230715,216379,202043,183611,169275,159035,152891,150843,136507,122171,91451,89403,26196,24148,9812,7764]],mX := 145846,mY := 245051 },{ d := 13,rate := 1536,bX := (-48),bY := (-48),free := [12,25,38,51,64,77],frozen := [],rX := [[1138,238734,245752,242680,242680,242680,245752,238734,0],[9402,13946,13946,1101,13946,0,13946,13946,9405],[19876,24421,14480,13036,0,11330,11465,24421,19879],[32329,0,15430,32329,25548,32329,14121,1705,32329],[0,18432,18432,12288,12288,12288,18432,18432,0],[162332,162332,131612,35597,0,33487,131612,162332,162332]],rY := [[0,238357,245375,242303,242303,242303,245375,238357,476],[8304,11903,11903,8831,11903,0,11903,11903,9159],[47708,54726,43717,37175,0,37175,40266,54726,44168],[18034,17655,3072,18034,10934,18034,0,18034,18034],[0,23166,23166,17022,13048,17022,23166,23166,475],[138511,138511,107791,34355,0,33951,107791,138511,138511]],pX := [[0],[1138,238734,245752,242680,242680,242680,245752,238734,0],[10540,248136,255154,259698,259698,256626,259698,259698,259698,259698,259698,256626,259698,259698,255157,248139,9405],[30416,268012,275030,279575,284119,284119,281047,284119,284119,284119,284119,284119,281047,284119,284119,284119,284119,284119,281047,284119,284119,279578,275036,268018,29284],[62745,300341,307359,311904,316448,316448,313376,316448,316448,316448,316448,316448,316448,316448,316448,316448,316448,316448,316448,316448,316448,316448,316448,316448,316448,316448,313376,316448,316448,311907,307365,300347,61613],[62745,300341,318773,325791,330336,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,334880,330339,325797,318779,300347,61613],[225077,462673,481105,488123,492668,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,497212,492671,488129,481111,462679,223945]],pY := [[0],[0,238357,245375,242303,242303,242303,245375,238357,476],[8304,246661,253679,257278,257278,254206,257278,257278,257278,257278,257278,254206,257278,257278,254534,247516,9635],[56012,294369,301387,308405,312004,312004,308932,312004,312004,312004,312004,312004,308932,312004,312004,312004,312004,312004,308932,312004,312004,309260,302242,291684,53803],[74046,312403,319421,326439,330038,330038,329659,330038,330038,330038,330038,330038,330038,330038,330038,330038,330038,330038,330038,330038,330038,330038,330038,330038,330038,330038,330038,330038,330038,327294,320276,309718,71837],[74046,312403,335569,342587,349605,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,353204,350460,343442,332884,310193,72312],[212557,450914,474080,481098,488116,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,491715,488971,481953,471395,448704,210823]],mX := 497212,mY := 491715 },{ d := 14,rate := 768,bX := (-40),bY := (-40),free := [13,27,41,55,69],frozen := [],rX := [[1137,27149,27213,21069,26695,21069,27213,27616,0],[18824,12516,18576,7916,0,16693,19291,17211,19809],[144992,145395,125976,45125,0,43912,121953,146289,146692],[3320,3385,3072,0,403,1700,4772,4279,4682],[11885,12288,3072,0,3072,894,3966,13182,13585]],rY := [[0,28793,28858,22714,26319,22714,28858,28793,476],[19506,15901,18802,8577,0,12613,19387,18737,18802],[145192,145960,127367,43823,0,44752,123326,145841,145191],[3256,3073,3841,769,0,64,3136,3072,3840],[21687,21504,12288,3072,0,3072,12288,21504,21568]],pX := [[0],[1137,27149,27213,21069,26695,21069,27213,27616,0],[19961,45973,46037,45725,45789,39893,46037,46440,46504,46958,47022,43906,46504,46907,47022,47425,19809],[164953,190965,191368,191432,191120,191184,191029,191432,192262,192665,192729,192417,192481,192326,192729,193132,193247,193650,193714,192793,193196,193599,193714,194117,166501],[168273,194285,194688,194753,194817,194505,194569,195737,196140,196204,196050,196114,195802,196204,197034,197437,197501,197347,197411,197099,197501,197904,198019,198422,198486,198332,198396,198371,198486,198889,198396,198799,171183],[180158,206170,206573,206976,207041,207105,206793,207622,208025,208428,208492,208338,208402,208090,208919,209322,209725,209789,209635,209699,209387,210216,210619,211022,211086,210932,210996,210684,211086,211489,211604,212007,212071,211917,211981,211956,212071,212474,211981,212384,184768]],pY := [[0],[0,28793,28858,22714,26319,22714,28858,28793,476],[19506,48299,48364,47595,47660,42220,48364,48299,48245,47595,47660,45056,48245,48180,47660,47595,19278],[164698,193491,194259,194324,193555,193620,193556,194324,194259,194205,193555,193620,193437,194205,194140,194086,193555,193501,192851,194086,194021,193501,193436,192786,164469],[167954,196747,197515,197580,198100,198165,197396,197580,197515,198165,198100,198164,197396,197461,197396,198164,198099,198045,197396,197460,197277,198045,197980,197926,197395,197341,197158,197926,197861,197341,197276,196626,168309],[189641,218434,219202,219267,219787,219852,219669,219267,219202,219852,219787,219851,219669,219733,219084,219851,219786,219733,219668,219732,218965,219732,219668,219732,219667,219613,218964,219613,219549,219613,219548,219494,218963,218909,219430,219494,219429,218909,218844,218194,189877]],mX := 209387,mY := 218965 },{ d := 15,rate := 1024,bX := (-40),bY := (-40),free := [14,29,44,74],frozen := [59],rX := [[8683,3529,2104,0,6589,2493,3060,3450,7546],[6579,1425,0,9640,4486,3060,957,10596,6500],[6389,1235,5220,1124,3139,0,4096,1156,5052],[34239,30143,33115,13036,0,11330,31946,29006,32902]],rY := [[8116,8120,6774,0,6782,0,6774,8120,8591],[1333,1337,1341,1346,0,4,16072,48784,55567],[4087,6832,4096,0,2745,8,2762,6858,4554],[36537,27414,35187,13698,0,18957,36996,34259,37004]],pX := [[0],[8683,3529,2104,0,6589,2493,3060,3450,7546],[15262,10108,8683,18323,13169,11744,9640,19279,15183,12700,13090,17186,13089,13656,14046,18142,14046],[21651,16497,20482,24712,19558,23543,19447,25668,21572,24499,20403,23575,19478,23375,20435,24531,20435,23362,19266,22238,18142,22238,19298,23194,19098],[55890,51794,54766,58951,54855,57827,53686,59907,55811,58783,54687,57814,53718,57614,54674,58770,54674,57646,53550,56477,52381,56477,53537,57433,53337,56309,52213,55140,51244,55140,52200,56096,52000]],pY := [[0],[8116,8120,6774,0,6782,0,6774,8120,8591],[9449,9453,9457,9462,9466,8120,24188,56900,63683,63687,62341,55567,62349,55567,62341,63687,64158],[13536,16281,16285,16289,16294,16298,28275,60987,67770,70515,70519,69173,66437,69181,66445,70541,70545,70990,68254,69207,66903,69199,70545,71016,68712],[50073,52818,52822,52826,52831,52835,64812,97524,104307,107052,107056,105710,105706,105718,104766,107511,107515,107527,107523,106177,103441,107537,107541,107986,107549,107994,105258,106211,107541,108012,107549,108020,105716]],mX := 52381,mY := 103441 },{ d := 16,rate := 1024,bX := (-24),bY := (-26),free := [15,31,47,63],frozen := [79],rX := [[0,4096,5393,9489,13788,18086,22385,24863,31509],[0,4298,5595,9691,13787,18086,22384,27413,31712],[0,5029,6326,10422,14518,18816,23115,27413,32442],[0,4299,5596,9692,13788,18086,23115,27413,31712]],rY := [[0,4096,2951,7047,14094,9409,14094,15900,18312],[4096,0,4096,11143,9998,14094,12949,17045,24092],[4096,0,4096,5902,9998,14094,12949,17045,24092],[4096,0,4096,11143,9998,14094,12949,17045,24092]],pX := [[0],[0,4096,5393,9489,13788,18086,22385,24863,31509],[0,4298,8394,9691,13788,18086,22385,27413,31712,35808,37105,41201,45500,49798,54097,58922,63221],[0,5029,9327,13423,14720,18817,23115,27414,32442,36741,40837,42134,46230,50529,54827,59855,64154,68250,69547,73643,77942,82240,86539,91364,95663],[0,5029,9328,13626,17722,19019,23116,28144,32442,36741,41040,45136,46433,50529,55557,59856,64154,68453,72549,73846,77942,82970,87269,91567,95866,99962,101259,105355,109654,114479,118778,123076,127375]],pY := [[0],[0,4096,2951,7047,14094,9409,14094,15900,18312],[4096,8192,7047,11143,18190,14094,18190,25237,24092,28188,27043,31139,38186,33501,38186,39992,42404],[8192,12288,11143,15239,22286,18190,22286,29333,28188,32284,31139,35235,42282,38186,42282,49329,48184,52280,51135,55231,62278,57593,62278,64084,66496],[12288,16384,15239,19335,26382,22286,26382,33429,32284,36380,40476,39331,46378,42282,46378,53425,52280,56376,60472,59327,66374,62278,66374,73421,72276,76372,75227,79323,86370,81685,86370,88176,90588]],mX := 46433,mY := 42282 },{ d := 17,rate := 2048,bX := (-32),bY := (-32),free := [16,33,50,67],frozen := [],rX := [[1137,267406,290788,290807,290788,290807,290788,267406,0],[1251,16648,14600,16648,16667,16686,15017,16534,0],[1137,74022,73851,73870,68900,73870,73851,73870,0],[8364,8344,152,8344,8211,7056,0,8192,8211]],rY := [[0,267029,290411,290431,290411,290431,290411,267029,476],[0,16594,14546,16594,16575,16594,14546,16594,854],[0,73492,55080,73492,68523,73340,55080,73492,475],[17802,12288,9591,17783,17650,17783,0,12667,17802]],pX := [[0],[1137,267406,290788,290807,290788,290807,290788,267406,0],[2388,268657,292039,307436,307455,307436,307455,307474,307493,307474,307493,307474,307341,307322,290788,267406,0],[3525,269794,342679,366061,381458,381477,381458,381477,381496,381515,381496,381515,381496,381363,381344,381363,381344,381363,381344,381211,381192,364658,341276,267406,0],[11889,278158,351043,374425,389822,389841,389822,389841,389860,389879,389860,389879,389860,389840,389859,389840,389708,389727,389708,389726,389707,389688,389555,389574,389555,389574,389555,389422,389403,372869,349487,275617,8211]],pY := [[0],[0,267029,290411,290431,290411,290431,290411,267029,476],[0,267029,290411,307005,307025,307005,307025,307006,307025,307006,307025,307005,307025,307005,291265,267883,1330],[0,267029,340521,363903,380497,380517,380497,380517,380498,380517,380498,380517,380498,380517,380498,380517,380498,380517,380497,380517,380497,364757,341375,268358,1805],[17802,284831,358323,381705,398299,398319,398299,398319,398300,398319,398300,398319,398300,398319,398300,398319,398300,398319,398300,398319,398300,398319,398300,398319,398300,398319,398299,398319,398299,382559,359177,286160,19607]],mX := 389708,mY := 398300 },{ d := 18,rate := 768,bX := (-32),bY := (-16),free := [17,35,53],frozen := [71],rX := [[2955,4766,8913,13059,6132,10279,7207,3072,0],[0,1811,5957,2885,3177,105,1916,6063,10209],[13059,8924,5852,2780,3072,0,3072,7218,10104]],rY := [[923,3995,8285,10401,6144,10401,6144,3072,0],[78741,74484,59916,32395,71412,0,65470,63033,77818],[10401,7329,3072,0,3072,0,2115,5187,9478]],pX := [[0],[2955,4766,8913,13059,6132,10279,7207,3072,0],[2955,4766,8913,13059,14870,19016,15944,16236,13164,14976,19122,23268,16342,20488,17416,13281,10209],[16014,17825,21972,26118,27929,32075,29003,29295,26223,28035,32181,36327,32192,33547,30475,26340,23268,26340,30486,33372,27706,30592,27520,23385,20313]],pY := [[0],[923,3995,8285,10401,6144,10401,6144,3072,0],[79664,82736,87026,89142,84885,89142,84885,81813,78741,81813,86103,88219,83962,88219,83962,80890,77818],[90065,93137,97427,99543,96471,99543,96471,92214,89142,92214,96504,98620,95548,98620,95548,91291,88219,91291,95581,97697,93440,97697,93440,90368,87296]],mX := 23268,mY := 89142 },{ d := 19,rate := 2304,bX := (-32),bY := (-32),free := [18,37,56,75],frozen := [],rX := [[1138,238734,245143,242071,241463,242071,245143,238734,0],[5254,5862,5254,2182,5254,0,5254,5862,5162],[1137,45198,35982,45198,36132,45198,35982,45198,0],[3944,4552,3014,4552,3944,2847,0,4552,3944]],rY := [[0,238357,244766,241694,241085,241694,244766,238357,476],[4026,4634,4026,0,4026,954,4026,4634,4026],[0,44820,35604,44820,35755,44820,35604,44820,475],[3451,4060,3451,4060,3451,4060,0,4060,3451]],pX := [[0],[1138,238734,245143,242071,241463,242071,245143,238734,0],[6392,243988,250397,251005,250397,247325,250397,251005,250397,251005,250397,247325,250397,251005,250305,243896,5162],[7529,245125,289186,295595,296203,295595,296203,295595,296203,295595,296203,295595,296203,295595,296203,295595,296203,295595,296203,295595,296203,295503,289094,243896,5162],[11473,249069,293130,299539,300147,300755,300147,300755,300147,300755,300147,300755,300147,300755,300147,300755,300147,300755,300147,300755,300147,300755,300147,300755,300147,300755,300147,300755,300147,299447,293038,247840,9106]],pY := [[0],[0,238357,244766,241694,241085,241694,244766,238357,476],[4026,242383,248792,249400,248792,245720,248792,249400,248792,249400,248792,245720,248792,249400,248792,242383,4502],[4026,242383,287203,293612,294220,293612,294220,293612,294220,293612,294220,293612,294220,293612,294220,293612,294220,293612,294220,293612,294220,293612,287203,242858,4977],[7477,245834,290654,297063,297672,298280,297672,298280,297672,298280,297672,298280,297672,298280,297672,298280,297672,298280,297672,298280,297672,298280,297672,298280,297672,298280,297672,298280,297672,297063,290654,246309,8428]],mX := 300147,mY := 297672 },{ d := 20,rate := 1024,bX := (-16),bY := (-18),free := [19,39],frozen := [59,79],rX := [[134792,104765,95797,77824,49152,26449,16384,4096,0],[134792,122504,93620,73352,55379,36864,16384,4096,0]],rY := [[115680,95200,82912,65374,46708,34420,16384,4096,0],[115680,111584,84961,81260,62594,45056,32768,12288,0]],pX := [[0],[134792,104765,95797,77824,49152,26449,16384,4096,0],[269584,257296,230589,218301,200328,171656,151176,138888,134792,122504,95797,77824,55379,36864,16384,4096,0]],pY := [[0],[115680,95200,82912,65374,46708,34420,16384,4096,0],[231360,227264,206784,196940,178274,164172,148448,127968,115680,111584,85356,81260,62594,45056,32768,12288,0]],mX := 134792,mY := 111584 },{ d := 21,rate := 1536,bX := (-24),bY := (-24),free := [20,41,62],frozen := [],rX := [[23701,18979,12835,1705,9319,0,12835,18979,22563],[18863,14382,7798,897,4281,0,7998,14142,17526],[16245,18872,12288,6144,0,5247,11391,17535,14907]],rY := [[21428,16503,10359,0,7807,3100,10359,18311,21904],[18329,13622,7478,1334,4708,0,7259,15431,19023],[13621,17213,11069,4925,0,3592,9736,17907,14315]],pX := [[0],[23701,18979,12835,1705,9319,0,12835,18979,22563],[42564,38083,33361,27217,28182,23701,31699,37843,41426,36945,30361,23461,26845,26977,33121,36705,40089],[58809,61436,56955,52233,46089,47811,53955,60099,57671,60298,55817,49233,43090,49234,55378,58961,56334,58961,52377,46233,44512,50656,54240,57624,54996]],pY := [[0],[21428,16503,10359,0,7807,3100,10359,18311,21904],[39757,35050,30125,23981,26136,21429,28688,36859,40451,35526,29382,23238,26830,25790,33742,37335,40927],[53378,56970,52263,47338,41194,43349,49493,57664,54072,57664,52739,46595,40451,46595,54766,58358,54766,58140,51996,45852,43697,51649,55242,58834,55242]],mX := 43090,mY := 40451 },{ d := 22,rate := 1280,bX := (-24),bY := (-24),free := [21,43,65],frozen := [],rX := [[17892,20411,9344,4224,0,4224,9344,20411,16187],[20449,17892,6825,1705,4224,0,5120,16186,20410],[35809,31585,20480,5120,0,5120,20480,31546,34103]],rY := [[16565,19275,8208,3088,0,3088,8208,19275,16565],[19275,16187,5120,0,2710,0,5120,16187,18896],[34635,31926,20480,5120,0,5120,20480,31547,34635]],pX := [[0],[17892,20411,9344,4224,0,4224,9344,20411,16187],[38341,40860,38303,27236,22116,24673,29793,40860,38303,40821,29754,24635,20411,25531,36597,40821,36597],[74150,76669,74112,69888,58821,60482,65602,76669,74112,76630,72406,61339,56220,61340,72406,76630,72406,74924,63857,58738,57077,68143,72367,74924,70700]],pY := [[0],[16565,19275,8208,3088,0,3088,8208,19275,16565],[35840,38550,35462,24395,19275,22363,27483,38550,35840,38171,27104,21985,19275,24395,35462,38171,35461],[70475,73185,70476,67388,56321,56998,62118,73185,70476,73185,70097,59030,53911,59030,70097,73185,70475,72806,61739,56620,55942,67009,70097,72806,70096]],mX := 56220,mY := 53911 },{ d := 23,rate := 2816,bX := (-24),bY := (-24),free := [22,45,68],frozen := [],rX := [[1137,260238,275056,276713,272225,276713,275056,260238,0],[1137,116878,112390,114047,115221,114047,112390,116878,0],[1137,66702,62214,63871,57877,63871,54655,66702,0]],rY := [[0,259861,274679,276336,271848,276336,274679,259861,475],[0,116500,112013,113670,114844,113670,112013,116500,475],[0,66325,55061,63494,57501,63494,61838,66325,476]],pX := [[0],[1137,260238,275056,276713,272225,276713,275056,260238,0],[2274,261375,377116,391934,393591,389103,393591,391934,390760,391934,393591,389103,393591,391934,377116,260238,0],[3411,262512,378253,443818,458636,460293,455805,460293,458636,457462,458636,460293,455805,460293,458636,457462,458636,460293,455805,460293,458636,443818,377116,260238,0]],pY := [[0],[0,259861,274679,276336,271848,276336,274679,259861,475],[0,259861,376361,391179,392836,388349,392836,391180,390006,391180,392836,388349,392836,391179,376361,260336,950],[0,259861,376361,442686,457504,459161,454674,459161,457505,456331,457505,459161,454674,459161,457505,456331,457505,459161,454674,459161,457504,442686,376837,260812,1426]],mX := 455805,mY := 454674 },{ d := 24,rate := 1024,bX := (-24),bY := (-8),free := [23,47],frozen := [71],rX := [[65536,36864,16384,4096,0,4096,16384,32995,43865],[65536,36864,16384,4096,0,4096,14966,27254,43865]],rY := [[0,20480,16384,12288,16384,28672,47413,67893,96565],[0,18741,14645,10549,14645,26933,47413,67893,96565]],pX := [[0],[65536,36864,16384,4096,0,4096,16384,32995,43865],[131072,102400,81920,69632,65536,69632,81920,98531,109401,80729,60249,47961,43865,47961,60249,76860,87730]],pY := [[0],[0,20480,16384,12288,16384,28672,47413,67893,96565],[0,20480,39221,35125,31029,35125,47413,67893,96565,117045,112949,108853,112949,125237,143978,164458,193130]],mX := 43865,mY := 31029 },{ d := 25,rate := 2560,bX := (-24),bY := (-24),free := [24,49,74],frozen := [],rX := [[1137,52745,42505,48536,40495,48157,42126,52366,0],[14095,8064,12250,2010,8041,0,10240,4208,11871],[24335,16294,22325,10240,0,10240,20480,12285,20101]],rY := [[0,53954,43714,48160,40118,47780,41749,51989,476],[15878,7836,10619,379,4824,0,9033,4208,8654],[20859,16034,20480,10240,0,4981,15221,9189,16852]],pX := [[0],[1137,52745,42505,48536,40495,48157,42126,52366,0],[15232,66840,60809,64995,56600,62252,56221,66461,60430,64616,54376,60407,52366,62606,56574,64237,11871],[39567,91175,85144,89330,83134,87320,80556,90796,84765,88951,82755,86941,76701,86941,80910,88572,80531,86562,74477,83086,77054,84717,76675,84338,31972]],pY := [[0],[0,53954,43714,48160,40118,47780,41749,51989,476],[15878,69832,61790,64573,55996,63658,57627,67867,59825,62608,52368,56814,51989,61022,56197,60643,9130],[36737,90691,85866,90312,82270,85053,79692,88726,83901,88347,80305,83088,72848,83088,77056,84719,76677,81123,70883,76243,71418,77874,73049,77495,25982]],mX := 76701,mY := 72848 },{ d := 26,rate := 1536,bX := (-24),bY := (-24),free := [25,51,77],frozen := [],rX := [[26282,25712,7280,1136,0,531,7280,25712,25141],[25750,26281,7849,1705,570,0,6144,24576,25711],[44144,43008,24576,6144,0,6144,18633,42969,42438]],rY := [[33407,33407,14975,0,8831,8831,14975,33407,33028],[24955,24955,6523,379,0,379,6144,24576,24576],[42629,43008,24576,6144,0,6144,18087,42629,42629]],pX := [[0],[26282,25712,7280,1136,0,531,7280,25712,25141],[52032,52563,51993,33561,27417,26282,33030,51462,51993,51423,32991,26847,25712,31856,50288,51423,50852],[96176,96707,96137,95001,76569,70426,77174,95606,96137,95567,94431,75999,69856,76000,94432,95567,94996,93861,75429,69285,74825,93257,94392,93861,93290]],pY := [[0],[33407,33407,14975,0,8831,8831,14975,33407,33028],[58362,58362,58362,39930,33786,33786,39930,58362,58362,57983,39551,33407,33786,39551,57983,57983,57604],[100991,101370,101370,101370,82938,76794,82559,100991,101370,101370,100991,82559,76415,82559,100991,100991,100991,100612,82180,76415,82180,100612,100612,100612,100233]],mX := 69856,mY := 76415 },{ d := 27,rate := 2304,bX := (-24),bY := (-24),free := [26,53,80],frozen := [],rX := [[12303,6585,9863,647,5718,0,9216,11428,16499],[6585,11656,2440,5718,0,5071,7283,16499,10781],[12303,6585,8158,647,5718,0,9216,9761,16499]],rY := [[12187,6883,9216,0,6362,1058,10274,10534,16897],[5825,12187,2971,5304,0,6363,6623,15839,10535],[12187,6883,6309,0,6363,1059,7368,10534,16897]],pX := [[0],[12303,6585,9863,647,5718,0,9216,11428,16499],[18888,23959,18241,21519,12303,17374,19586,28802,23084,28155,20644,22217,16499,25715,27927,32998,27280],[31191,36262,30544,33822,28104,29677,31889,41105,35387,40458,34740,38018,28802,38018,40230,45301,39583,44654,37143,38716,37143,42214,44426,49497,43779]],pY := [[0],[12187,6883,9216,0,6362,1058,10274,10534,16897],[18012,24374,19070,21403,12187,18550,18810,28026,22722,29084,19868,22201,16897,26113,26373,32736,27432],[30199,36561,31257,33590,28286,30737,30997,40213,34909,41271,35967,38300,29085,38300,38560,44923,39619,45981,36765,39099,36647,43010,43270,49633,44329]],mX := 28802,mY := 29085 },{ d := 28,rate := 1536,bX := (-16),bY := (-16),free := [27,55],frozen := [],rX := [[6557,10839,16983,23127,16983,12644,13254,6144,0],[23127,16017,9873,10483,6144,0,6144,12288,16570]],rY := [[2836,8980,15124,21268,15124,17232,11088,6144,0],[21268,15124,10180,4036,6144,0,6144,12288,18432]],pX := [[0],[6557,10839,16983,23127,16983,12644,13254,6144,0],[29684,33966,40110,46254,40110,35771,36381,29271,23127,29271,35415,39697,33553,29214,29824,22714,16570]],pY := [[0],[2836,8980,15124,21268,15124,17232,11088,6144,0],[24104,30248,36392,42536,36392,38500,32356,27412,21268,27412,33556,39700,33556,35664,29520,24576,18432]],mX := 23127,mY := 21268 },{ d := 29,rate := 3584,bX := (-16),bY := (-16),free := [28,57],frozen := [],rX := [[0,318192,332528,346864,344666,346864,332528,318192,332528],[1138,152718,138382,124046,126244,124046,138382,152718,0]],rY := [[14336,0,14336,28672,26474,28672,14336,0,14336],[0,152341,138005,123669,125867,123669,138005,152341,138005]],pX := [[0],[0,318192,332528,346864,344666,346864,332528,318192,332528],[1138,319330,470910,485246,499582,497384,499582,485246,470910,485246,499582,497384,499582,485246,470910,485246,332528]],pY := [[0],[14336,0,14336,28672,26474,28672,14336,0,14336],[14336,166677,152341,166677,181013,178815,181013,166677,152341,166677,181013,178815,181013,166677,152341,166677,152341]],mX := 470910,mY := 152341 },{ d := 30,rate := 1024,bX := (-16),bY := (-16),free := [29],frozen := [59],rX := [[262144,200704,147456,102400,65536,36864,16384,4096,0]],rY := [[262144,200704,147456,102400,65536,36864,16384,4096,0]],pX := [[0],[262144,200704,147456,102400,65536,36864,16384,4096,0]],pY := [[0],[262144,200704,147456,102400,65536,36864,16384,4096,0]],mX := 0,mY := 0 },{ d := 31,rate := 3840,bX := (-16),bY := (-16),free := [30,61],frozen := [],rX := [[0,292592,307952,323312,319066,323312,307952,280604,307952],[0,137244,121884,106524,110770,106524,121884,137244,152604]],rY := [[308237,280890,308237,323597,319351,323597,308237,292877,0],[0,138005,122645,107285,111531,107285,122645,138005,122645]],pX := [[0],[0,292592,307952,323312,319066,323312,307952,280604,307952],[0,292592,429836,445196,460556,456310,460556,445196,429836,445196,460556,475916,471670,475916,460556,445196,460556]],pY := [[0],[308237,280890,308237,323597,319351,323597,308237,292877,0],[308237,446242,430882,446242,461602,457356,461602,446242,430882,446242,461602,457356,461602,446242,430882,415522,122645]],mX := 429836,mY := 430882 },{ d := 32,rate := 2048,bX := (-16),bY := (-16),free := [31,63],frozen := [],rX := [[29489,21297,26806,18614,17312,9120,8192,0,163],[29326,29489,21297,20369,12177,10875,1975,8192,0]],rY := [[18858,22038,14546,9756,13518,7184,3001,6131,0],[22038,15907,19037,14854,8520,12282,7492,0,3180]],pX := [[0],[29489,21297,26806,18614,17312,9120,8192,0,163],[58815,58978,56132,56295,48103,47175,38983,37681,29489,34998,26806,25504,17312,16384,8192,8355,163]],pY := [[0],[18858,22038,14546,9756,13518,7184,3001,6131,0],[40896,44076,37945,41075,36892,31140,34320,29530,22038,25800,21010,15283,18413,13623,7492,9311,3180]],mX := 29489,mY := 22038 },{ d := 33,rate := 2560,bX := (-16),bY := (-16),free := [32,65],frozen := [],rX := [[0,10240,20480,51200,55531,51200,20480,10240,0],[55531,45291,14571,4331,0,4331,14571,45291,55531]],rY := [[0,10240,20480,51200,56009,51200,20480,10240,0],[56009,45769,15049,4809,0,4809,15049,45769,56009]],pX := [[0],[0,10240,20480,51200,55531,51200,20480,10240,0],[55531,65771,76011,106731,111062,106731,96491,65771,55531,65771,96491,106731,111062,106731,76011,65771,55531]],pY := [[0],[0,10240,20480,51200,56009,51200,20480,10240,0],[56009,66249,76489,107209,112018,107209,96969,66249,56009,66249,96969,107209,112018,107209,76489,66249,56009]],mX := 55531,mY := 56009 },{ d := 34,rate := 2048,bX := (-16),bY := (-16),free := [33,67],frozen := [],rX := [[0,8192,16384,8192,9413,7775,15967,8306,114],[20366,12174,4513,12705,11067,12288,0,12288,20480]],rY := [[379,8571,16384,8192,9393,8192,16384,8192,0],[16384,8192,0,8192,6991,8192,0,7813,16005]],pX := [[0],[0,8192,16384,8192,9413,7775,15967,8306,114],[20366,28558,36750,28558,29779,29089,36333,28672,20480,28672,36864,28672,29893,28255,36447,28786,20594]],pY := [[0],[379,8571,16384,8192,9393,8192,16384,8192,0],[16763,24955,32768,24576,25777,24576,32768,24576,16384,24576,32389,24576,25398,24197,32389,24197,16005]],mX := 20480,mY := 16384 },{ d := 35,rate := 3072,bX := (-16),bY := (-16),free := [34,69],frozen := [],rX := [[0,12288,24576,37828,34653,36122,8699,12288,0],[37828,25540,13994,1706,3175,0,12288,25540,37828]],rY := [[0,12288,24576,37296,34938,37296,24576,12288,0],[37296,25008,12288,0,2358,0,12288,25008,37296]],pX := [[0],[0,12288,24576,37828,34653,36122,8699,12288,0],[37828,50116,62404,75656,72481,73950,61662,50116,37828,50116,63368,75656,72481,73950,46527,50116,37828]],pY := [[0],[0,12288,24576,37296,34938,37296,24576,12288,0],[37296,49584,61872,74592,72234,74592,62304,49584,37296,49584,62304,74592,72234,74592,61872,49584,37296]],mX := 37828,mY := 37296 },{ d := 36,rate := 1536,bX := (-16),bY := 0,free := [35],frozen := [71],rX := [[393216,301056,221184,153600,98304,55296,24576,6144,0]],rY := [[0,6144,24576,55296,98304,153600,221184,301056,393216]],pX := [[0],[393216,301056,221184,153600,98304,55296,24576,6144,0]],pY := [[0],[0,6144,24576,55296,98304,153600,221184,301056,393216]],mX := 0,mY := 0 },{ d := 37,rate := 4608,bX := (-16),bY := (-16),free := [36,73],frozen := [],rX := [[0,237596,256028,262472,264370,262472,256028,237596,256028],[0,94236,75504,69360,67462,69360,75804,94236,112668]],rY := [[36864,18432,36864,43309,45206,33792,36864,18432,0],[45206,26774,8342,11414,0,1897,8342,26774,8342]],pX := [[0],[0,237596,256028,262472,264370,262472,256028,237596,256028],[0,237596,331832,350264,356708,358606,356708,350264,331832,350264,368696,375140,377038,375140,368696,350264,368696]],pY := [[0],[36864,18432,36864,43309,45206,33792,36864,18432,0],[82070,63638,82070,88515,90412,78998,82070,63638,45206,63638,70083,71980,60566,63638,45206,26774,8342]],mX := 331832,mY := 45206 },{ d := 38,rate := 2304,bX := (-16),bY := (-16),free := [37,75],frozen := [],rX := [[1046,9216,18432,9216,17378,9216,18432,9216,0],[18432,9216,0,9216,1054,9216,0,9216,17386]],rY := [[0,9216,18432,9216,17093,9216,18432,9216,475],[17957,9216,0,9216,1339,9216,0,9216,18432]],pX := [[0],[1046,9216,18432,9216,17378,9216,18432,9216,0],[19478,27648,36864,27648,35810,27648,36864,27648,18432,27648,35818,27648,34764,27648,35818,26602,17386]],pY := [[0],[0,9216,18432,9216,17093,9216,18432,9216,475],[17957,27173,36389,27648,35050,27648,36389,27648,18432,27648,36864,27648,35525,27648,36864,27648,18907]],mX := 18432,mY := 18432 },{ d := 39,rate := 3072,bX := (-16),bY := (-16),free := [38,77],frozen := [],rX := [[0,12288,24576,61440,73728,61440,24576,12288,0],[73728,61440,24576,12288,0,12288,24576,61440,73728]],rY := [[0,12288,24576,61440,98304,61440,24576,12288,0],[98304,86016,49152,12288,0,12288,49152,86016,98304]],pX := [[0],[0,12288,24576,61440,73728,61440,24576,12288,0],[73728,86016,98304,135168,147456,135168,122880,86016,73728,86016,122880,135168,147456,135168,98304,86016,73728]],pY := [[0],[0,12288,24576,61440,98304,61440,24576,12288,0],[98304,110592,122880,159744,196608,184320,147456,110592,98304,110592,147456,184320,196608,159744,122880,110592,98304]],mX := 73728,mY := 98304 },{ d := 40,rate := 2048,bX := 0,bY := (-2),free := [39],frozen := [79],rX := [[0,8192,32768,73728,131072,204800,294912,401408,524288]],rY := [[8192,0,8192,32768,73728,131072,204800,294912,401408]],pX := [[0],[0,8192,32768,73728,131072,204800,294912,401408,524288]],pY := [[0],[8192,0,8192,32768,73728,131072,204800,294912,401408]],mX := 0,mY := 0 }
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem c79_ok_check : checkS1Any c79_n shared_phiL shared_wL c79_pins c79_sc c79_rows c79_cols c79_forbMs c79_bands c79_menus = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem c79_ok_cap : decide (totalCap c79_n c79_sc shared_phiL c79_rows c79_cols c79_bands < c79_sc * (4 * ((c79_target : Int) + 1))) = true := by rfl

def cgrp_n : Nat := 9
def cgrp_target : Nat := 298863
def cgrp_sc : Int := 64
def cgrp_pins : List (Nat × Nat) := [(59,0),(71,80)]
set_option maxRecDepth 200000 in
def cgrp_rows : List Int := [0,40960,55808,96768,68608,188928,71168,188867,46445,201323,(-182931),407433,(-167571),204403,302364,311540,(-224403),460505,(-168430),362250,285032,218239,(-206995),581357,145886,247835,302856,458636,(-284819),579162,(-113594),439248,299914,200016,373289,532467,43520,256042,300510,538393,0,615797,0,363993,504570,35522,0,610600,71168,442835,107885,397076,0,618468,206028,581801,157037,(-10141),0,3678208,0,13411,496345,430783,207173,627130,0,360391,121538,656836,0,3530752,0,118854,523887,417399,207401,654817,0,843719,305619]
set_option maxRecDepth 200000 in
def cgrp_cols : List Int := [0,1363838,947934,734998,671203,735115,949516,1363460,2004039,1363734,807896,489176,325647,277248,325632,489176,807622,1363578,947816,489176,232960,116992,82944,116992,232960,489176,947241,734998,325632,116992,41472,20736,41472,116992,325632,734998,671255,277248,82944,20736,0,20736,82944,277248,671674,735193,325632,116992,41472,20736,41472,116992,325632,735193,949568,489176,232960,116992,82944,116992,232960,489176,948992,1363616,807700,489176,325632,277248,325632,489176,807426,1363460,2008361,1363734,947411,735076,671961,735193,948992,1363460,0]
set_option maxRecDepth 200000 in
def cgrp_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2415490455987823526674301,0]
set_option maxRecDepth 200000 in
def cgrp_menus : List (List (Nat × Nat)) := [
  [],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(0,1),(8,0)],[(9,0)],[(1,1),(10,0)],[(11,0)],[(2,1),(12,0)],[(13,0)],[(3,1),(14,0)],[(15,0)],[(0,2),(4,1),(16,0)],[(17,0)],[(5,1),(18,0)],[(1,2),(19,0)],[(6,1),(20,0)],[(21,0)],[(2,2),(7,1),(22,0)],[(23,0)],[(0,3),(8,1),(24,0)],[(3,2),(25,0)],[(9,1),(26,0)],[(27,0)],[(1,3),(4,2),(10,1),(28,0)],[(29,0)],[(11,1),(30,0)],[(5,2),(31,0)],[(0,4),(2,3),(12,1),(32,0)],[],[(6,2),(13,1)],[],[(3,3),(14,1)],[(1,4),(7,2)],[(15,1)],[],[(0,5),(4,3),(8,2),(16,1)],[],[(2,4),(17,1)],[(9,2)],[(5,3),(18,1)],[],[(1,5),(10,2),(19,1)],[(3,4)],[(0,6),(6,3),(20,1)],[(11,2)],[(21,1)],[],[],[],[(23,1)],[(1,6),(13,2)],[(0,7),(8,3),(24,1)],[(5,4)],[(3,5),(14,2),(25,1)],[],[(9,3),(26,1)],[(15,2)],[(2,5),(6,4),(27,1)],[],[],[],[(29,1)],[(7,3),(17,2)],[(11,3),(30,1)],[(3,6)],[(5,5),(18,2),(31,1)],[],[(0,8),(2,6),(8,4),(12,2),(32,1)],[(1,7),(19,2)]
]
set_option maxRecDepth 200000 in
def cgrp_bands : List Band1 := [
  { d := 8,rate := 256,bX := (-64),bY := (-64),free := [7,15,23,31,39,47,55,63,79],frozen := [71],rX := [[0,22,44,66,88,110,132,154,176],[0,22,44,66,88,110,132,154,176],[0,22,44,66,88,110,132,154,176],[0,22,44,66,88,110,132,154,176],[0,22,44,66,88,110,132,154,176],[0,22,44,66,88,110,132,154,176],[0,22,44,66,88,110,132,154,176],[0,22,44,66,88,110,132,154,176],[0,22,44,66,88,110,132,154,176]],rY := [[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64]],pX := [[0],[0,22,44,66,88,110,132,154,176],[0,22,44,66,88,110,132,154,176,198,220,242,264,286,308,330,352],[0,22,44,66,88,110,132,154,176,198,220,242,264,286,308,330,352,374,396,418,440,462,484,506,528],[0,22,44,66,88,110,132,154,176,198,220,242,264,286,308,330,352,374,396,418,440,462,484,506,528,550,572,594,616,638,660,682,704],[0,22,44,66,88,110,132,154,176,198,220,242,264,286,308,330,352,374,396,418,440,462,484,506,528,550,572,594,616,638,660,682,704,726,748,770,792,814,836,858,880],[0,22,44,66,88,110,132,154,176,198,220,242,264,286,308,330,352,374,396,418,440,462,484,506,528,550,572,594,616,638,660,682,704,726,748,770,792,814,836,858,880,902,924,946,968,990,1012,1034,1056],[0,22,44,66,88,110,132,154,176,198,220,242,264,286,308,330,352,374,396,418,440,462,484,506,528,550,572,594,616,638,660,682,704,726,748,770,792,814,836,858,880,902,924,946,968,990,1012,1034,1056,1078,1100,1122,1144,1166,1188,1210,1232],[0,22,44,66,88,110,132,154,176,198,220,242,264,286,308,330,352,374,396,418,440,462,484,506,528,550,572,594,616,638,660,682,704,726,748,770,792,814,836,858,880,902,924,946,968,990,1012,1034,1056,1078,1100,1122,1144,1166,1188,1210,1232,1254,1276,1298,1320,1342,1364,1386,1408],[0,22,44,66,88,110,132,154,176,198,220,242,264,286,308,330,352,374,396,418,440,462,484,506,528,550,572,594,616,638,660,682,704,726,748,770,792,814,836,858,880,902,924,946,968,990,1012,1034,1056,1078,1100,1122,1144,1166,1188,1210,1232,1254,1276,1298,1320,1342,1364,1386,1408,1430,1452,1474,1496,1518,1540,1562,1584]],pY := [[0],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,392,400,408,416,424,432,440,448],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,392,400,408,416,424,432,440,448,456,464,472,480,488,496,504,512],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,392,400,408,416,424,432,440,448,456,464,472,480,488,496,504,512,520,528,536,544,552,560,568,576]],mX := 704,mY := 256 },{ d := 9,rate := 384,bX := (-56),bY := (-56),free := [8,17,26,35,44,53,62,80],frozen := [71],rX := [[758,56025,54953,56025,56025,56025,54953,56025,0],[8737,7665,8737,6146,0,7303,8737,8737,8671],[5903,4831,0,5903,5903,5903,229,5224,5903],[166584,166584,121786,65760,0,10194,47867,65695,34469],[20782,20782,20782,10625,0,11710,20312,20455,20782],[63632,63632,59873,18658,0,19866,57971,63632,63632],[15279,13743,15279,7682,0,9099,15141,13743,15279],[3996,2460,2460,3996,3996,3996,0,2460,3996]],rY := [[419,55738,52714,55738,55738,55738,52714,55738,0],[8965,8024,8965,7009,0,7557,8965,8965,8965],[5746,4805,0,5746,5746,5746,118,5106,5746],[137900,137900,82162,3065,26424,26424,26424,26424,0],[20385,14385,20385,10345,0,11339,19915,14084,20385],[64358,64358,60585,19639,0,19639,58730,64358,64358],[15279,4682,15279,7799,0,9263,15279,4381,15279],[4889,3353,0,4889,4889,4889,3353,3353,4889]],pX := [[0],[758,56025,54953,56025,56025,56025,54953,56025,0],[9495,64762,63690,64762,64762,64762,64762,64762,64762,64762,64762,64762,64762,64762,64762,64696,8671],[15398,70665,69593,70665,70665,70665,70665,70665,70665,70665,70665,70665,70665,70665,70665,70665,70665,70665,70665,70665,70665,70665,70665,70599,14574],[181982,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237249,237183,192385,136360,136360,136360,136360,136294,105068,49043],[202764,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,258031,257965,213167,157142,157142,157142,157142,157076,125850,69825],[266396,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321663,321597,276799,220774,220774,220774,220774,220708,189482,133457],[281675,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336942,336876,292078,236053,236053,236053,236053,235987,204761,148736],[285671,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340938,340872,296074,240049,240049,240049,240049,239983,208757,152732]],pY := [[0],[419,55738,52714,55738,55738,55738,52714,55738,0],[9384,64703,63762,64703,64703,64703,64703,64703,64703,64703,64703,64703,64703,64703,64703,64703,8965],[15130,70449,69508,70449,70449,70449,70449,70449,70449,70449,70449,70449,70449,70449,70449,70449,70449,70449,70449,70449,70449,70449,70449,70449,14711],[153030,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,208349,152611,96873,96873,96873,96873,96873,70449,14711],[173415,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,228734,172996,117258,117258,117258,117258,117258,90834,35096],[237773,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,293092,237354,181616,181616,181616,181616,181616,155192,99454],[253052,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,308371,252633,196895,196895,196895,196895,196895,170471,114733],[257941,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,313260,257522,201784,201784,201784,201784,201784,175360,119622]],mX := 340938,mY := 313260 },{ d := 10,rate := 256,bX := (-64),bY := (-64),free := [9,19,29,39,49,69,79],frozen := [59],rX := [[758,15933,16031,15542,15835,15737,16031,15933,0],[0,15175,30350,39649,43744,64029,77751,77653,77947],[17942,53183,43663,7971,0,41825,108729,148393,148491],[121227,120933,93565,34839,0,10024,63690,121521,121619],[10145,10243,5812,10439,0,10243,4060,10439,10537],[118160,118258,83431,29503,0,29503,81875,118454,118552],[41690,41788,36864,33792,32768,33792,36864,41984,0]],rY := [[419,15646,15744,15254,15548,15450,15744,15646,0],[0,15227,34729,43544,52775,68002,82299,80287,82495],[30992,50494,43074,6668,0,39318,108258,147804,147902],[121464,121562,94230,35453,0,10744,63977,117726,121934],[11643,11741,7218,11937,0,11819,5636,12015,12113],[118134,118232,83560,29477,0,29477,82096,118506,118604],[0,27648,22802,19730,18706,19730,22802,27922,28020]],pX := [[0],[758,15933,16031,15542,15835,15737,16031,15933,0],[758,15933,31108,46283,55582,64787,79962,93684,93782,93880,93978,93489,93782,93684,93978,93880,77947],[18700,53941,69116,84291,99466,108765,117970,149151,164326,179501,194676,203975,213180,228355,242077,242175,242273,242371,242469,242175,242273,242371,242469,242371,226438],[139927,175168,190343,205518,220693,229992,239197,270378,285553,300728,315903,325202,334407,349582,363304,363402,363500,363598,363696,363402,363500,363598,363696,363794,363892,363990,364088,363794,363892,363990,364088,363990,348057],[150072,185313,200488,215663,230838,240137,249342,280523,295698,310873,326048,335347,344552,359727,373449,373547,373645,373743,373841,373939,374037,374135,373841,373939,374037,374135,374233,374331,374429,374527,374233,374331,374429,374527,374625,374331,374429,374527,374625,374527,358594],[268232,303473,318648,333823,348998,358297,367502,398683,413858,429033,444208,453507,462712,477887,491609,491707,491805,491903,492001,492099,492197,492295,492393,492099,492197,492295,492393,492491,492589,492687,492785,492491,492589,492687,492785,492883,492981,493079,492785,492883,492981,493079,493177,492883,492981,493079,493177,493079,477146],[309922,345163,360338,375513,390688,399987,409192,440373,455548,470723,485898,495197,504402,519577,533299,533397,533495,533593,533691,533789,533887,533985,534083,534181,533887,533985,534083,534181,534279,534377,534475,534573,534279,534377,534475,534573,534671,534769,534867,534573,534671,534769,534867,534965,535063,534769,534867,534965,535063,535161,534867,534965,535063,535161,535063,519130,477146]],pY := [[0],[419,15646,15744,15254,15548,15450,15744,15646,0],[419,15646,35148,50375,59190,68421,83648,97945,98043,98141,98239,97749,98043,97945,98239,98141,82495],[31411,50913,66140,85642,100869,109684,118915,148223,163450,182952,198179,206994,216225,231452,245749,245847,245945,246043,246141,245847,245945,246043,246141,246043,230397],[152875,172377,187604,207106,222333,231148,240379,269687,284914,304416,319643,328458,337689,352916,367213,367311,367409,367507,367605,367703,367409,367507,367683,367781,367879,367977,368075,367781,367879,367977,368075,367977,352331],[164518,184020,199247,218749,233976,242791,252022,281330,296557,316059,331286,340101,349332,364559,378856,378954,379052,379150,379248,379346,379444,379542,379640,379424,379522,379620,379718,379816,379914,380012,379796,379894,379992,380090,380188,379894,379992,380090,380188,380090,364444],[282652,302154,317381,336883,352110,360925,370156,399464,414691,434193,449420,458235,467466,482693,496990,497088,497186,497284,497382,497480,497578,497676,497774,497872,497656,497754,497852,497950,498048,498146,498244,498028,498126,498224,498322,498420,498518,498616,498400,498498,498596,498694,498792,498498,498596,498694,498792,498694,483048],[282652,310300,329802,345029,364531,379758,388573,399464,427112,442339,461841,477068,485883,495114,510341,524638,524736,524834,524932,525030,525128,525226,525324,525422,525520,525304,525402,525500,525598,525696,525794,525892,525676,525774,525872,525970,526068,526166,526264,526048,526146,526244,526342,526440,526538,526636,526420,526518,526616,526714,526812,526518,526616,526714,526812,526714,511068]],mX := 534279,mY := 525676 },{ d := 11,rate := 640,bX := (-56),bY := (-56),free := [10,21,32,43,54,65,76],frozen := [],rX := [[759,124122,129754,129754,129754,129754,129754,124122,0],[563,10302,10302,6678,10302,6678,10302,10302,0],[274,5455,5455,5455,1554,5455,5259,5455,0],[15793,7918,1556,15793,12818,15793,0,8309,15793],[563,10302,10302,8726,3134,8726,10302,10302,0],[55177,55177,52617,15874,0,15874,51085,55177,55177],[758,12800,12800,10240,10240,10240,12800,12800,0]],rY := [[419,123834,129466,129466,129466,129466,129466,123834,0],[223,10014,10014,6468,10014,6390,10014,10014,0],[274,5456,5456,5456,1410,5456,5182,5456,0],[15793,12800,1464,15793,12869,15793,0,15793,15793],[223,10014,10014,8438,2846,8438,10014,10014,0],[55007,55007,52496,15822,0,15704,50915,55007,55007],[0,12800,12800,10289,9470,10240,12800,12800,0]],pX := [[0],[759,124122,129754,129754,129754,129754,129754,124122,0],[1322,124685,134424,140056,140056,140056,140056,140056,140056,140056,140056,140056,140056,140056,134424,124122,0],[1596,124959,134698,140330,145511,145511,145511,145511,145511,145511,145511,145511,145511,145511,145511,145511,145511,145511,145511,145511,145511,140056,134424,124122,0],[17389,140752,150491,156123,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,161304,155849,150217,139915,15793],[17952,141315,151054,160793,166425,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,171606,166151,160519,150217,139915,15793],[73129,196492,206231,215970,221602,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,226783,221328,215696,205394,195092,70970],[73887,197250,209292,219031,228770,234402,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,239583,234128,228496,218194,207892,195092,70970]],pY := [[0],[419,123834,129466,129466,129466,129466,129466,123834,0],[642,124057,133848,139480,139480,139480,139480,139480,139480,139480,139480,139480,139480,139480,133848,123834,0],[916,124331,134122,139754,144936,144936,144936,144936,144936,144936,144936,144936,144936,144936,144936,144936,144936,144936,144936,144936,144936,139480,133848,123834,0],[16709,140124,149915,155547,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,160729,155273,149641,139627,15793],[16932,140347,150138,159929,165561,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,170743,165287,159655,149641,139627,15793],[71939,195354,205145,214936,220568,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,225750,220294,214662,204648,194634,70800],[71939,195354,208154,217945,227736,233368,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,238550,233094,227462,217448,207434,194634,70800]],mX := 239583,mY := 238550 },{ d := 12,rate := 256,bX := (-32),bY := (-32),free := [11,23,35,47],frozen := [59,71],rX := [[78,2994,2127,11145,6753,10654,375,3190,0],[88532,71808,60441,22551,0,14119,42156,38965,31475],[52639,48246,31523,3811,18550,11382,6262,3072,0],[185484,176268,108851,37363,0,25515,82903,135917,132845]],rY := [[0,11173,1957,10773,6727,10655,376,3072,0],[78439,69223,62055,22485,0,14160,42184,39112,31531],[89726,85334,82143,74975,0,3013,36056,50399,47208],[186513,175249,105989,32322,0,28305,90294,147067,143995]],pX := [[0],[78,2994,2127,11145,6753,10654,375,3190,0],[88610,91526,90659,99677,95285,99186,88907,91722,88532,71808,60441,52810,49619,45346,42156,38965,31475],[141249,144165,143298,152316,147924,151825,147432,144361,141171,136778,120055,110272,107082,99914,94795,91722,88532,79721,62998,57515,50347,45346,42156,38965,31475],[326733,329649,328782,337800,333408,337309,332916,329845,326655,322262,313046,296323,292566,285398,280279,277206,274016,269623,255989,243117,239927,232759,227640,224567,221377,212566,195843,190360,183192,178191,175001,171810,164320]],pY := [[0],[0,11173,1957,10773,6727,10655,376,3072,0],[78439,89612,80396,89212,85166,89094,79878,81511,78439,69223,62055,52839,49767,45256,42184,39112,31531],[168165,179338,174946,178938,174892,178820,174428,171237,168165,163773,160582,153414,144198,137030,131910,128838,125647,121255,114087,106506,96975,92583,89511,86320,78739],[354678,365851,361459,365451,361405,365333,360941,357750,354678,350286,347095,339927,330711,323543,318423,315351,312160,307768,304577,297409,288193,281025,276024,272833,269642,265250,258082,250501,240970,236578,233506,230315,222734]],mX := 276183,mY := 314327 },{ d := 13,rate := 768,bX := (-48),bY := (-48),free := [12,25,38,51,64,77],frozen := [],rX := [[758,120537,124121,122585,122585,122585,124121,120537,0],[1793,4954,4954,196,4954,0,4954,4954,1370],[23615,27199,21724,19969,0,19578,19777,27199,23615],[15793,0,7266,15793,10809,15793,5514,196,15793],[758,13058,13058,9945,9986,9986,13058,13058,0],[65655,65655,56439,18434,0,18238,50811,65655,65655]],rY := [[419,120250,123834,122298,122298,122298,123834,120250,0],[1593,4669,4669,117,4669,0,4669,4669,1292],[23564,27148,21581,19918,0,19526,19725,27148,23564],[10279,9946,1523,10279,5327,10279,0,10279,10279],[419,12770,12770,9698,9698,9698,12770,12770,0],[61987,61987,52771,18382,0,18264,52771,61987,61987]],pX := [[0],[758,120537,124121,122585,122585,122585,124121,120537,0],[2551,122330,125914,129075,129075,127539,129075,129075,129075,129075,129075,127539,129075,129075,125491,121907,1370],[26166,145945,149529,153113,156274,156274,154738,156274,156274,156274,156274,156274,154738,156274,156274,156274,156274,156274,154738,156274,156274,152690,149106,145522,24985],[41959,161738,165322,168906,172067,172067,170531,172067,172067,172067,172067,172067,172067,172067,172067,172067,172067,172067,172067,172067,172067,172067,172067,172067,172067,172067,170531,172067,172067,168483,164899,161315,40778],[42717,162496,174796,178380,181964,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,185125,181541,177957,174373,161315,40778],[108372,228151,240451,244035,247619,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,250780,247196,243612,240028,226970,106433]],pY := [[0],[419,120250,123834,122298,122298,122298,123834,120250,0],[2012,121843,125427,128503,128503,126967,128503,128503,128503,128503,128503,126967,128503,128503,125126,121542,1292],[25576,145407,148991,152575,155651,155651,154115,155651,155651,155651,155651,155651,154115,155651,155651,155651,155651,155651,154115,155651,155651,152274,148690,145106,24856],[35855,155686,159270,162854,165930,165930,165597,165930,165930,165930,165930,165930,165930,165930,165930,165930,165930,165930,165930,165930,165930,165930,165930,165930,165930,165930,165930,165930,165930,162553,158969,155385,35135],[36274,156105,168456,172040,175624,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,178700,175323,171739,168155,155385,35135],[98261,218092,230443,234027,237611,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,240687,237310,233726,230142,217372,97122]],mX := 250780,mY := 240687 },{ d := 14,rate := 384,bX := (-40),bY := (-40),free := [13,27,41,55,69],frozen := [],rX := [[758,15631,15540,12428,12755,12428,15540,15631,0],[6480,6153,6061,0,3277,1223,5729,5820,6061],[67356,67434,60603,21682,0,21416,60133,66696,66937],[51099,42679,50767,20108,0,21288,50348,44086,50506],[11262,11026,6144,1536,0,1536,6144,10752,10674]],rY := [[419,13058,12966,9854,12468,9854,12966,13058,0],[17656,17248,17157,11214,0,12392,16871,16963,17157],[67356,67447,60603,21780,0,21324,60015,66663,66937],[45017,36460,44549,15318,0,15185,44232,38088,44457],[11262,11026,6144,1536,0,1536,6144,10752,10843]],pX := [[0],[758,15631,15540,12428,12755,12428,15540,15631,0],[7238,22111,22020,21693,21601,18908,22020,22111,21784,21692,21601,18908,21269,21360,21601,21692,6061],[74594,89467,89545,89454,89127,89035,89376,89467,89545,89218,89126,89035,88625,88716,88957,89048,89126,88629,88538,87965,88206,88297,88538,88629,72998],[125693,140566,140644,140553,140312,140221,140475,140566,140644,140317,140312,140134,139893,139815,140056,140147,140225,139815,139893,139541,139305,139396,139637,139728,139632,139396,139044,138645,138886,138977,139044,139135,123504],[136955,151828,151906,151815,151579,151483,151737,151828,151906,151670,151574,151396,151160,151227,151318,151409,151487,151251,151155,150919,150567,150808,150899,150990,150899,150658,150567,150215,150148,150389,150480,150402,150306,150070,149718,149638,149729,149796,149887,149809,134178]],pY := [[0],[419,13058,12966,9854,12468,9854,12966,13058,0],[18075,30714,30622,30215,30124,29716,30622,30714,30306,30215,30123,29431,29837,29929,30123,30215,17157],[85431,98070,98161,98069,97662,97571,97978,98070,98161,97753,97662,97570,97193,97285,97559,97651,97662,97152,97060,96500,96774,96866,97060,97152,84094],[130448,143087,143178,143086,142710,142618,142995,143087,143178,142770,142710,142587,142211,142302,142576,142668,142679,142210,142211,142027,141791,141883,142077,142169,142119,141701,141517,141098,141292,141384,141517,141609,128551],[141710,154349,154440,154348,154112,153880,154257,154349,154440,154204,154021,153929,153613,153747,153839,153930,154021,153705,153553,153430,153054,153328,153420,153511,153522,153145,153054,152870,152635,152829,152921,153012,152962,152544,152360,152044,152136,152269,152361,152452,139394]],mX := 150567,mY := 153054 },{ d := 15,rate := 512,bX := (-40),bY := (-40),free := [14,29,44,74],frozen := [59],rX := [[3330,2689,2048,0,2048,0,2048,1805,2571],[1922,1281,1922,1281,640,0,640,4493,2445],[3330,1282,3330,1282,641,0,2048,1805,3853],[18905,16857,18905,7681,0,7485,17623,17380,19428]],rY := [[3278,1805,2048,118,2048,0,2048,1805,2859],[0,14523,13050,13293,11820,13293,11820,15791,13743],[3278,1230,3160,1112,243,0,2048,1805,3853],[18853,16805,18735,7629,0,7512,17623,17380,19428]],pX := [[0],[3330,2689,2048,0,2048,0,2048,1805,2571],[5252,4611,5252,4611,3970,3330,3970,7823,7182,6541,4493,6541,4493,6541,6298,7064,5016],[8582,7941,8582,7941,8582,7941,7300,11153,10512,11153,10512,9871,7823,9871,9628,11676,11035,10394,8346,10394,8346,10394,10151,10917,8869],[27487,26846,27487,26846,27487,26846,27487,30058,29417,30058,29417,30058,29417,28776,28533,30581,29940,30581,29940,29299,27251,29299,29056,31104,30463,29822,27774,29822,27774,29822,29579,30345,28297]],pY := [[0],[3278,1805,2048,118,2048,0,2048,1805,2859],[3278,17801,16328,16571,15098,16571,15098,19069,17596,17839,15909,17839,15791,17839,17596,18650,16602],[6556,21079,19606,20961,19488,19849,18376,22347,20874,22229,20756,21117,19069,21117,20874,22922,21449,21810,19762,21692,19644,21692,21449,22503,20455],[25409,39932,38459,39814,38341,39696,38223,41200,39727,41082,39609,40964,39491,39970,39727,41775,40302,41657,40184,40545,38497,40545,40302,42350,40877,41238,39190,41120,39072,41120,40877,41931,39883]],mX := 27251,mY := 38497 },{ d := 16,rate := 512,bX := (-40),bY := (-40),free := [15,31,47,63,79],frozen := [],rX := [[2818,648,87,747,2352,507,0,518,1886],[4824,3669,4145,2990,1834,3203,1155,0,1368],[16181,0,12978,11823,12299,11143,12512,7507,12725],[11645,10490,5144,9810,0,10024,2154,6820,8189],[51929,50773,40533,34389,32341,34389,40533,47104,0]],rY := [[1901,1194,647,133,1543,0,669,1148,1421],[1281,574,1729,1326,923,2079,1371,0,2124],[14224,0,13114,14269,13866,13463,14315,5670,15067],[9267,8560,3213,9312,0,10065,2855,7986,10110],[0,43008,32858,26714,24666,26714,32858,43098,44254]],pX := [[0],[2818,648,87,747,2352,507,0,518,1886],[7642,6487,6963,5808,7176,6021,6497,5342,6710,5555,6031,4876,3721,5089,3041,1886,3254],[23823,22668,23144,21989,23357,22202,22678,21523,22891,21736,22212,21057,19902,21270,19222,18067,19435,18280,18756,17601,16446,17814,15766,14611,15979],[35468,34313,34789,33634,35002,33847,34323,33168,34536,33381,33857,32702,31547,32915,31760,32236,31081,29926,31294,29246,28091,29459,28304,28780,27625,26470,27838,25790,24635,26003,23955,22800,24168],[87397,86242,86718,85563,86931,85776,86252,85097,86465,85310,85786,84631,83476,84844,83689,84165,83010,81855,83223,82067,80020,81388,80233,80709,79554,78399,79767,78611,76564,77932,76776,74729,76097,74942,72894,71739,73107,71059,69904,71272,24168]],pY := [[0],[1901,1194,647,133,1543,0,669,1148,1421],[3182,2475,3630,3227,2824,3980,3273,2869,4025,3622,3150,2748,3667,3500,2793,3272,3545],[17406,16699,17854,17451,17048,18204,17497,17094,18249,17846,18697,18295,17891,19047,18340,17937,19092,18689,18217,17815,18734,18567,17860,18339,18612],[26673,25966,27121,26718,26315,27471,26764,27919,27516,27113,28269,27562,27159,28314,27911,28762,28360,27956,29112,28405,28002,29157,28754,28282,29202,28799,28632,27925,28844,28677,27970,28449,28722],[26673,69681,68974,70129,69726,69323,70479,69772,70927,70524,71375,71277,70570,71725,71322,72173,71770,71368,72523,72120,71413,72568,72165,73016,72614,72210,73366,72659,72256,73411,73008,72536,73456,73053,72886,72179,73098,72931,72224,72703,72976]],mX := 80020,mY := 71413 },{ d := 17,rate := 1024,bX := (-32),bY := (-32),free := [16,33,50,67],frozen := [],rX := [[758,134873,146649,146649,146649,146649,146649,134873,0],[681,10842,9936,10920,10920,10920,10014,10920,0],[758,38105,38105,38105,35545,38105,38105,38105,0],[4292,1556,196,4292,4292,4096,0,1830,4292]],rY := [[419,134586,146362,146362,146362,146362,146362,134586,0],[419,10683,9700,10683,10683,10683,9700,10683,0],[419,37818,28602,37818,35258,37818,28602,37818,0],[4096,4096,0,4096,4096,3978,0,4096,4096]],pX := [[0],[758,134873,146649,146649,146649,146649,146649,134873,0],[1439,135554,147330,157491,157491,157569,157569,157569,157569,157569,157569,157569,157569,157569,146649,134873,0],[2197,136312,173659,185435,195596,195596,195674,195674,195674,195674,195674,195674,195674,195674,195674,195674,195674,195674,195674,195674,195674,184754,172978,134873,0],[6489,140604,177951,189727,199888,199888,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,199966,189046,177270,139165,4292]],pY := [[0],[419,134586,146362,146362,146362,146362,146362,134586,0],[838,135005,146781,157045,157045,157045,157045,157045,157045,157045,157045,157045,157045,157045,146362,134586,0],[1257,135424,172823,184599,194863,194863,194863,194863,194863,194863,194863,194863,194863,194863,194863,194863,194863,194863,194863,194863,194863,184180,172404,134586,0],[5353,139520,176919,188695,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,198959,188276,176500,138682,4096]],mX := 199966,mY := 198959 },{ d := 18,rate := 384,bX := (-16),bY := (-16),free := [17,35,53],frozen := [71],rX := [[138,876,2412,3550,2014,2197,661,0,726],[2823,3549,2013,1353,661,0,1137,2275,3412],[3549,2889,1353,1536,0,327,1863,3399,4138]],rY := [[46,667,2203,2824,2203,2157,621,0,621],[3522,4143,0,1986,1940,1319,1940,3476,4097],[2824,2203,667,621,0,621,1242,2778,3399]],pX := [[0],[138,876,2412,3550,2014,2197,661,0,726],[2961,3699,5235,6373,7099,5563,5746,4211,3550,4687,5825,6962,5426,5609,4073,3412,4138],[6510,7248,8784,9922,10648,9988,9295,8635,7100,8634,9772,10511,11237,9701,9884,8349,8086,9224,10361,11100,9564,9747,8211,7550,8276]],pY := [[0],[46,667,2203,2824,2203,2157,621,0,621],[3568,4189,5725,6346,6967,6346,6300,4764,4143,5679,6300,6921,6300,6254,4718,4097,4718],[6392,7013,8549,9170,9791,9170,9124,8503,6967,8503,9124,9745,10366,9745,9699,8163,8457,9078,9699,10320,9699,9653,8117,7496,8117]],mX := 7100,mY := 6967 },{ d := 19,rate := 1152,bX := (-32),bY := (-32),free := [18,37,56,75],frozen := [],rX := [[758,120537,123469,121933,123444,121933,123469,120537,0],[843,1886,843,196,817,0,843,1690,817],[758,23769,19202,23769,19161,23769,19202,23769,0],[1947,2795,1751,2795,1751,2599,0,2795,1751]],rY := [[419,120250,125345,123809,123157,123809,125345,120250,0],[1262,2306,1262,118,1262,0,1262,2032,569],[419,23482,18914,23482,18874,23482,18914,23482,0],[1947,2717,1581,2717,1673,2599,0,2717,1673]],pX := [[0],[758,120537,123469,121933,123444,121933,123469,120537,0],[1601,121380,124312,125355,124312,125330,124312,125355,124312,125159,124287,125134,124312,125159,124286,121354,817],[2359,122138,145149,148081,149124,148081,149124,148081,149124,148081,149124,148081,149124,148081,149124,148081,148928,148081,148928,148081,148928,148055,145123,121354,817],[4306,124085,147096,150028,151071,151919,151071,151919,151071,151919,151071,151919,151071,151919,151071,151919,150876,151919,150876,151919,150876,151919,150876,151723,150876,151723,150876,151723,150850,149806,146874,123105,2568]],pY := [[0],[419,120250,125345,123809,123157,123809,125345,120250,0],[1681,121512,126607,127651,126607,125463,126607,127651,126607,127377,126607,125345,126607,127377,125914,120819,569],[2100,121931,144994,150089,151133,150089,151133,150089,151133,150089,151133,150089,151133,150089,151133,150089,150859,150089,150859,150089,150859,149396,144301,120819,569],[4047,123878,146941,152036,153080,153850,153080,153850,153080,153850,153080,153850,153080,153850,153080,153850,152806,153850,152806,153850,152806,153850,152806,153576,152806,153576,152806,153576,152532,151069,145974,122492,2242]],mX := 150876,mY := 152806 },{ d := 20,rate := 512,bX := (-32),bY := (-32),free := [19,39,79],frozen := [59],rX := [[81920,64330,57344,38912,24576,14336,8192,2048,0],[81920,79872,57344,38912,24576,14336,8192,2048,0],[110592,104448,30720,30720,30720,30720,30720,30720,0]],rY := [[81920,66834,57344,38912,18811,14336,8192,2048,0],[86016,79872,57344,38912,24576,14336,8192,6144,0],[0,79872,0,0,0,0,0,2048,0]],pX := [[0],[81920,64330,57344,38912,24576,14336,8192,2048,0],[163840,161792,144202,137216,118784,104448,94208,88064,81920,79872,57344,38912,24576,14336,8192,2048,0],[274432,272384,266240,248650,241664,223232,208896,198656,192512,190464,184320,161792,143360,129024,118784,112640,110592,104448,69632,55296,45056,38912,32768,30720,0]],pY := [[0],[81920,66834,57344,38912,18811,14336,8192,2048,0],[167936,161792,146706,137216,118784,100352,94208,88064,86016,79872,57344,38912,24576,14336,8192,6144,0],[167936,247808,241664,226578,217088,198656,180224,174080,167936,165888,159744,137216,118784,104448,94208,88064,86016,79872,57344,38912,24576,14336,8192,6144,0]],mX := 110592,mY := 86016 },{ d := 21,rate := 768,bX := (-24),bY := (-24),free := [20,41,62],frozen := [],rX := [[11957,8885,5813,1389,2848,0,5813,9740,11199],[9287,7496,4424,0,177,71,3143,8352,9810],[9109,9216,6144,3072,0,1458,4530,9739,9633]],rY := [[11618,8715,5643,1240,2560,0,5643,8715,11199],[9384,7476,4404,0,326,337,3409,8638,9959],[9058,9047,5975,2903,0,1321,4393,9622,9633]],pX := [[0],[11957,8885,5813,1389,2848,0,5813,9740,11199],[21244,19453,16381,13309,12135,12028,15100,20309,21767,18695,15623,11200,12658,14165,18092,19551,21009],[30353,30460,28669,25597,22525,22702,25774,30983,30877,30983,27911,24839,21768,24839,30048,31506,31400,30225,27153,24081,23904,27831,29290,30748,30642]],pY := [[0],[11618,8715,5643,1240,2560,0,5643,8715,11199],[21002,19094,16191,13119,11944,11955,15027,20256,21577,18675,15603,11199,12519,14281,17353,19837,21158],[30060,30049,28141,25238,22166,22323,25395,30624,30635,30624,27722,24650,21578,24649,29878,31199,31210,30205,27133,24061,23903,26975,29459,30780,30791]],mX := 21768,mY := 21578 },{ d := 22,rate := 640,bX := (-24),bY := (-24),free := [21,43,65],frozen := [],rX := [[5198,5100,2658,98,0,98,2658,5100,5002],[5178,5080,2638,196,98,0,2442,4884,5100],[12898,12800,10240,2560,0,2560,10162,12722,12702]],rY := [[5198,5100,2658,20,0,98,2658,5100,5002],[5100,5002,2560,118,20,0,2442,2283,5100],[12898,12800,10240,2560,0,2560,10240,12800,12780]],pX := [[0],[5198,5100,2658,98,0,98,2658,5100,5002],[10376,10278,10180,7738,5296,5276,7836,10278,10298,10200,7758,5198,5100,7542,9984,10200,10102],[23274,23176,23078,22980,20538,18174,20734,23176,23196,23098,23000,20558,17998,20558,23000,23098,23000,22902,20460,17900,20264,22706,22922,22902,22804]],pY := [[0],[5198,5100,2658,20,0,98,2658,5100,5002],[10298,10200,10102,7660,5218,5198,7758,10200,10298,10200,7758,5120,5100,7542,7758,10200,10102],[23196,23098,23000,22902,20460,18096,20656,23098,23196,23098,23000,20558,17998,20558,23000,23098,23078,22980,20538,17900,20342,20558,23000,22980,22882]],mX := 17998,mY := 17998 },{ d := 23,rate := 1408,bX := (-24),bY := (-24),free := [22,45,68],frozen := [],rX := [[758,131289,138798,139652,137433,139652,138798,131289,0],[758,59609,57391,58244,58756,58244,57391,59609,0],[758,34521,28548,33156,30084,33156,32303,34521,0]],rY := [[419,131002,138511,139365,137146,139365,138511,131002,0],[419,59322,57103,57957,58469,57957,57103,59322,0],[419,34234,32016,32869,29797,32869,28602,34234,0]],pX := [[0],[758,131289,138798,139652,137433,139652,138798,131289,0],[1516,132047,190898,198407,199261,197043,199261,198408,197896,198408,199261,197043,199261,198407,190898,131289,0],[2274,132805,191656,225419,232928,233782,231564,233782,232929,232417,232929,233782,231564,233782,232929,232417,232929,233782,231564,233782,232928,225419,190898,131289,0]],pY := [[0],[419,131002,138511,139365,137146,139365,138511,131002,0],[838,131421,190324,197833,198687,196468,198687,197834,197322,197834,198687,196468,198687,197833,190324,131002,0],[1257,131840,190743,224558,232067,232921,230703,232921,232068,231556,232068,232921,230703,232921,232068,231556,232068,232921,230702,232921,232067,224558,190324,131002,0]],mX := 231564,mY := 230703 },{ d := 24,rate := 512,bX := (-8),bY := (-8),free := [23,47],frozen := [71],rX := [[0,10240,16384,14399,16447,22591,32831,43071,57407],[0,10240,8255,10303,16447,22591,32831,43071,57407]],rY := [[0,2642,4690,4414,6462,12606,22846,33086,47422],[0,10240,9964,12012,14060,16702,22846,33086,47422]],pX := [[0],[0,10240,16384,14399,16447,22591,32831,43071,57407],[0,10240,20480,26624,24639,26687,32831,43071,57407,67647,73791,71806,73854,79998,90238,100478,114814]],pY := [[0],[0,2642,4690,4414,6462,12606,22846,33086,47422],[0,10240,12882,14930,14654,16702,22846,33086,47422,57662,57386,59434,61482,64124,70268,80508,94844]],mX := 24639,mY := 14654 },{ d := 25,rate := 1280,bX := (-24),bY := (-24),free := [24,49,74],frozen := [],rX := [[758,27710,22590,25860,22120,25860,22590,27710,0],[5590,1851,5120,0,3270,0,5120,1851,5120],[10710,6457,10710,5120,0,5120,10240,6130,10710]],rY := [[419,27423,22303,25572,21833,25572,22303,27423,0],[5590,1851,5120,0,4819,0,5120,1851,5120],[10710,5891,10710,5120,0,5120,10240,5590,10710]],pX := [[0],[758,27710,22590,25860,22120,25860,22590,27710,0],[6348,33300,29561,32830,27711,31450,28180,33300,29561,32830,27711,30980,27711,32830,29561,32830,5120],[17058,44010,40271,44010,40271,43540,38890,44010,40271,44010,40271,43540,38421,43540,40271,44010,40271,43540,38421,43070,39801,43540,40271,43540,15830]],pY := [[0],[419,27423,22303,25572,21833,25572,22303,27423,0],[6009,33013,29274,32543,27423,32242,27893,33013,29274,32543,27423,32242,27423,32543,29274,32543,5120],[16719,43723,39984,43723,39984,43253,38603,43723,39984,43723,39984,43253,38133,43253,39984,43723,39984,43253,38133,42952,39514,43253,39984,43253,15830]],mX := 38421,mY := 38133 },{ d := 26,rate := 768,bX := (-24),bY := (-24),free := [25,51,77],frozen := [],rX := [[12484,12347,3131,59,0,59,3131,12347,12210],[12425,12288,3072,196,59,0,3072,12288,12347],[21641,21582,8607,3072,0,3072,12288,21504,21445]],rY := [[12347,12347,3131,0,0,0,3131,12347,12229],[12347,12347,3131,118,0,0,3072,12288,12347],[25336,25277,12288,3072,0,3072,12288,25277,25218]],pX := [[0],[12484,12347,3131,59,0,59,3131,12347,12210],[24909,24772,24635,15419,12543,12484,15556,24772,24831,24694,15478,12406,12347,15419,24635,24694,24557],[46550,46491,46354,46217,37001,34125,37197,46413,46472,46413,46276,37060,33988,37060,46276,46335,46276,46139,36923,33851,36923,46139,46198,46139,46002]],pY := [[0],[12347,12347,3131,0,0,0,3131,12347,12229],[24694,24694,24694,15478,12465,12347,15478,24694,24694,24694,15478,12347,12347,15419,24635,24694,24576],[50030,50030,50030,49971,40755,37742,40814,50030,50030,50030,49971,40755,37683,40755,49971,50030,49971,49912,40696,37624,40696,49912,49971,49912,49794]],mX := 33988,mY := 37683 },{ d := 27,rate := 1152,bX := (-24),bY := (-24),free := [26,53,80],frozen := [],rX := [[8428,7116,4804,196,1311,0,4575,6723,7839],[7117,8232,3624,1312,0,1116,3264,7840,6528],[8428,6723,2115,196,1311,0,4575,6723,7839]],rY := [[8258,7064,4725,117,1193,0,4608,6763,7839],[7064,8140,3532,1193,0,1075,3231,7839,6645],[8258,5981,4726,118,1193,0,2155,6763,7839]],pX := [[0],[8428,7116,4804,196,1311,0,4575,6723,7839],[15545,16660,15348,13036,8428,9544,11692,16268,14956,16071,11463,9151,7840,12415,14563,15679,14367],[23973,25088,23776,22071,19759,17972,20120,24696,23384,24499,23187,20875,16268,20843,22991,24107,22795,23910,19302,16990,19138,21286,22402,23518,22206]],pY := [[0],[8258,7064,4725,117,1193,0,4608,6763,7839],[15322,16398,15204,12865,8258,9333,11672,16097,14903,15979,11371,9032,7839,12447,14602,15678,14484],[23580,24656,23462,21185,19930,17591,19930,24355,23161,24237,23043,20705,16097,20705,22860,23936,22742,23818,19210,16871,19210,21365,22441,23517,22323]],mX := 16268,mY := 16097 },{ d := 28,rate := 768,bX := (-16),bY := (-16),free := [27,55],frozen := [],rX := [[0,1844,8552,11624,153,10204,7132,2372,942],[10682,7564,4492,1420,3072,0,3072,6144,11624]],rY := [[0,3072,8514,11586,14658,10290,7218,4146,1074],[13584,10512,7440,3072,0,3072,6144,9216,14658]],pX := [[0],[0,1844,8552,11624,153,10204,7132,2372,942],[10682,12526,19234,22306,19188,20886,17814,14696,11624,14696,20176,23248,16348,21828,18756,13996,12566]],pY := [[0],[0,3072,8514,11586,14658,10290,7218,4146,1074],[13584,16656,22098,25170,28242,25170,22098,17730,14658,17730,23172,26244,29316,24948,21876,18804,15732]],mX := 11624,mY := 14658 },{ d := 29,rate := 1792,bX := (-16),bY := (-16),free := [28,57],frozen := [],rX := [[168153,160985,168153,175321,174297,175321,168153,160985,0],[0,76771,69603,62435,63459,62435,69603,76771,69603]],rY := [[167866,160698,167866,175034,174010,175034,167866,160698,0],[84410,77242,70074,62906,63930,62906,70074,77242,0]],pX := [[0],[168153,160985,168153,175321,174297,175321,168153,160985,0],[168153,244924,237756,244924,252092,251068,252092,244924,237756,244924,252092,251068,252092,244924,237756,230588,69603]],pY := [[0],[167866,160698,167866,175034,174010,175034,167866,160698,0],[252276,245108,252276,259444,258420,259444,252276,245108,237940,245108,252276,251252,252276,245108,237940,160698,0]],mX := 237756,mY := 237940 },{ d := 30,rate := 512,bX := (-16),bY := (-16),free := [29],frozen := [59],rX := [[131072,100352,73728,51200,32768,18432,8192,2048,0]],rY := [[131072,100352,73728,51200,32768,18432,8192,2048,0]],pX := [[0],[131072,100352,73728,51200,32768,18432,8192,2048,0]],pY := [[0],[131072,100352,73728,51200,32768,18432,8192,2048,0]],mX := 0,mY := 0 },{ d := 31,rate := 1920,bX := (-16),bY := (-16),free := [30,61],frozen := [],rX := [[13824,0,13824,21504,19456,21504,13824,6144,13824],[0,69603,61923,54243,56291,54243,61923,69603,61923]],rY := [[155578,147898,155578,163258,161210,163258,155578,147898,0],[77754,70074,62394,54714,56762,54714,62394,70074,0]],pX := [[0],[13824,0,13824,21504,19456,21504,13824,6144,13824],[13824,83427,75747,83427,91107,89059,91107,83427,75747,83427,91107,89059,91107,83427,75747,83427,75747]],pY := [[0],[155578,147898,155578,163258,161210,163258,155578,147898,0],[233332,225652,233332,241012,238964,241012,233332,225652,217972,225652,233332,231284,233332,225652,217972,147898,0]],mX := 75747,mY := 217972 },{ d := 32,rate := 1024,bX := (-16),bY := (-16),free := [31,63],frozen := [],rX := [[1978,1896,383,4096,0,3643,1535,5631,5182],[449,0,4096,1988,5631,1535,5248,3735,3653]],rY := [[5418,4672,2632,5699,0,4813,1378,5474,4514],[1185,225,4321,886,4096,0,3067,1027,281]],pX := [[0],[1978,1896,383,4096,0,3643,1535,5631,5182],[2427,2345,6074,5992,7609,8192,7226,9727,5631,9727,9278,11262,10813,10879,10430,9284,8835]],pY := [[0],[5418,4672,2632,5699,0,4813,1378,5474,4514],[6603,5857,9739,8993,9514,10020,8485,9795,5699,9795,8835,9570,8610,8541,7581,5755,4795]],mX := 5631,mY := 5699 },{ d := 33,rate := 1280,bX := (-16),bY := (-16),free := [32,65],frozen := [],rX := [[0,5120,10240,25600,30524,25404,10436,5316,196],[30328,25208,10240,5120,0,4924,10044,25404,30524]],rY := [[0,5120,10240,25600,30720,25600,10514,5394,274],[30446,25326,10240,5120,0,5120,10240,25600,30720]],pX := [[0],[0,5120,10240,25600,30524,25404,10436,5316,196],[30328,35448,40568,55928,60852,55732,50612,35644,30524,35644,51004,56124,61048,55928,40960,35840,30720]],pY := [[0],[0,5120,10240,25600,30720,25600,10514,5394,274],[30446,35566,40686,56046,61166,56046,50926,35840,30720,35840,51200,56320,61440,56320,41234,36114,30994]],mX := 30524,mY := 30720 },{ d := 34,rate := 1024,bX := (-16),bY := (-16),free := [33,67],frozen := [],rX := [[78,4174,8270,4174,6223,4174,8192,4096,0],[8270,4174,78,4096,2047,4096,0,4096,8192]],rY := [[0,4096,8270,4174,6172,4174,8270,4096,0],[10592,6144,2322,6418,4420,6418,0,6418,10592]],pX := [[0],[78,4174,8270,4174,6223,4174,8192,4096,0],[8348,12444,16540,12444,14493,12444,16462,12366,8270,12366,16462,12366,14415,12366,16384,12288,8192]],pY := [[0],[0,4096,8270,4174,6172,4174,8270,4096,0],[10592,14688,18862,14766,16764,14766,18862,14688,10592,14688,18862,14766,16764,14766,18862,14688,10592]],mX := 8270,mY := 10592 },{ d := 35,rate := 1536,bX := (-16),bY := (-16),free := [34,69],frozen := [],rX := [[0,6144,12288,18882,16321,18686,3525,6340,196],[18686,12542,6340,196,2561,0,6144,12738,18882]],rY := [[0,6144,12288,18882,16373,18765,3604,6418,274],[18608,12464,6261,117,2509,0,6144,12738,18882]],pX := [[0],[0,6144,12288,18882,16321,18686,3525,6340,196],[18686,24830,30974,37568,35007,37372,31228,25026,18882,25026,31620,37764,35203,37568,22407,25222,19078]],pY := [[0],[0,6144,12288,18882,16373,18765,3604,6418,274],[18608,24752,30896,37490,34981,37373,31229,25026,18882,25026,31620,37764,35255,37647,22486,25300,19156]],mX := 18882,mY := 18882 },{ d := 36,rate := 768,bX := 0,bY := 0,free := [35],frozen := [71],rX := [[0,3072,12288,27648,49152,76800,110592,150528,196608]],rY := [[0,3072,12288,27648,49152,76800,110592,150528,196608]],pX := [[0],[0,3072,12288,27648,49152,76800,110592,150528,196608]],pY := [[0],[0,3072,12288,27648,49152,76800,110592,150528,196608]],mX := 0,mY := 0 },{ d := 37,rate := 2304,bX := (-16),bY := (-16),free := [36,73],frozen := [],rX := [[18432,9216,18432,21504,22528,21504,18432,9216,0],[22528,13312,4096,1024,0,1024,4096,13312,4096]],rY := [[18432,9216,18432,21504,22528,16896,18432,9216,0],[57786,48570,39354,40890,35258,36282,39354,48570,0]],pX := [[0],[18432,9216,18432,21504,22528,21504,18432,9216,0],[40960,31744,40960,44032,45056,44032,40960,31744,22528,31744,34816,35840,34816,31744,22528,13312,4096]],pY := [[0],[18432,9216,18432,21504,22528,16896,18432,9216,0],[76218,67002,76218,79290,80314,74682,76218,67002,57786,67002,70074,71098,65466,67002,57786,48570,0]],mX := 22528,mY := 57786 },{ d := 38,rate := 1152,bX := (-16),bY := (-16),free := [37,75],frozen := [],rX := [[0,4530,9138,4530,8608,4530,9138,4726,118],[9020,4412,0,4608,530,4608,0,4608,9138]],rY := [[0,4608,9216,4608,8634,4608,9216,4882,274],[8942,4334,0,4608,582,4608,0,4608,9216]],pX := [[0],[0,4530,9138,4530,8608,4530,9138,4726,118],[9020,13550,18158,13550,17628,13746,18158,13746,9138,13746,18276,13746,17746,13746,18276,13864,9256]],pY := [[0],[0,4608,9216,4608,8634,4608,9216,4882,274],[8942,13550,18158,13550,17576,13824,18158,13824,9216,13824,18432,13824,17850,13824,18432,14098,9490]],mX := 9138,mY := 9216 },{ d := 39,rate := 1536,bX := (-16),bY := (-16),free := [38,77],frozen := [],rX := [[0,6144,12288,30720,49152,30916,12484,6340,196],[48956,42812,24380,6144,0,6144,24576,43008,49152]],rY := [[0,6144,12288,30720,49152,30994,12562,6418,274],[48878,42734,24302,6144,0,6144,24576,43008,49152]],pX := [[0],[0,6144,12288,30720,49152,30916,12484,6340,196],[48956,55100,61244,79676,98108,91964,73728,55296,49152,55296,73728,92160,98304,80068,61636,55492,49348]],pY := [[0],[0,6144,12288,30720,49152,30994,12562,6418,274],[48878,55022,61166,79598,98030,91886,73728,55296,49152,55296,73728,92160,98304,80146,61714,55570,49426]],mX := 49152,mY := 49152 },{ d := 40,rate := 1024,bX := (-16),bY := (-16),free := [39,79],frozen := [],rX := [[4096,0,4096,16384,36864,65536,81285,77189,81285],[0,4096,0,0,0,0,0,81285,0]],rY := [[0,3753,7849,20137,40617,69289,85642,81546,85642],[0,4096,0,4096,16384,32737,53217,81889,85642]],pX := [[0],[4096,0,4096,16384,36864,65536,81285,77189,81285],[4096,8192,4096,16384,36864,65536,81285,85381,81285,85381,97669,118149,146821,162570,158474,162570,81285]],pY := [[0],[0,3753,7849,20137,40617,69289,85642,81546,85642],[0,4096,7849,20137,40617,69289,85642,89738,85642,89738,102026,122506,151178,167531,171284,167531,171284]],mX := 81285,mY := 85642 }
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem cgrp_ok_check : checkS1Any cgrp_n shared_phiL shared_wL cgrp_pins cgrp_sc cgrp_rows cgrp_cols cgrp_forbMs cgrp_bands cgrp_menus = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem cgrp_ok_cap : decide (totalCap cgrp_n cgrp_sc shared_phiL cgrp_rows cgrp_cols cgrp_bands < cgrp_sc * (4 * ((cgrp_target : Int) + 1))) = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem hphi_9 : ∀ d, d ∈ Icc 1 (9 * 9 / 2) → nthD shared_phiL d 0 = (d.totient : Int) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem hw_9 : ∀ i : Fin (9 * 9), nthD shared_wL i.val 0 = (W (9 * 9) (i.val + 1) : Int) := by
  decide +kernel

private theorem forb_zero (ms : List Nat) (h : ms = List.replicate 81 0)
    (q : Fin (9 * 9) ≃ Fin 9 × Fin 9) :
    ∀ i : Fin (9 * 9), (nthD ms i.val 0).testBit (9 * (q i).1.val + (q i).2.val) = false := by
  rw [h]
  have hz : ∀ (m k : Nat), nthD (List.replicate m 0) k 0 = 0 := by
    intro m; induction m with
    | zero => intro k; cases k <;> rfl
    | succ r ih => intro k; cases k with | zero => rfl | succ j => exact ih j
  intro i; rw [hz, Nat.zero_testBit]

private theorem hpins_3 (q : Fin (9 * 9) ≃ Fin 9 × Fin 9)
    {r c : Fin 9} {s80 : Nat} (hs : 9 * r.val + c.val = s80)
    (h59 : q 59 = (0, 0)) (h71 : q 71 = (0, 8)) (h79 : q 79 = (r, c)) :
    ∀ p ∈ [(59, 0), (71, 8), (79, s80)],
      ∃ h : p.1 < 9 * 9, 9 * (q ⟨p.1, h⟩).1.val + (q ⟨p.1, h⟩).2.val = p.2 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨by decide, by change 9 * (q 59).1.val + (q 59).2.val = 0; rw [h59]; rfl⟩
  · exact ⟨by decide, by change 9 * (q 71).1.val + (q 71).2.val = 8; rw [h71]; rfl⟩
  · exact ⟨by change 79 < 81; decide, by change 9 * (q 79).1.val + (q 79).2.val = s80; rw [h79]; exact hs⟩

private theorem hpins_2 (q : Fin (9 * 9) ≃ Fin 9 × Fin 9)
    (h59 : q 59 = (0, 0)) (h71 : q 71 = (8, 8)) :
    ∀ p ∈ [(59, 0), (71, 80)],
      ∃ h : p.1 < 9 * 9, 9 * (q ⟨p.1, h⟩).1.val + (q ⟨p.1, h⟩).2.val = p.2 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide, by change 9 * (q 59).1.val + (q 59).2.val = 0; rw [h59]; rfl⟩
  · exact ⟨by decide, by change 9 * (q 71).1.val + (q 71).2.val = 80; rw [h71]; rfl⟩

set_option maxRecDepth 200000 in
private theorem cgrp_zeros :
    (List.range 81).all (fun j => j == 79 || nthD cgrp_forbMs j 0 == 0) = true := by decide

set_option maxRecDepth 200000 in
private theorem cgrp_mask :
    ∀ s : Fin 9 × Fin 9, s ∈ ({(0,1),(0,7),(1,8),(7,8)} : Finset (Fin 9 × Fin 9)) →
      (nthD cgrp_forbMs 79 0).testBit (9 * s.1.val + s.2.val) = false := by decide +kernel

private theorem forb_grp (q : Fin (9 * 9) ≃ Fin 9 × Fin 9)
    (h79 : q 79 ∈ ({(0,1),(0,7),(1,8),(7,8)} : Finset (Fin 9 × Fin 9))) :
    ∀ i : Fin (9 * 9), (nthD cgrp_forbMs i.val 0).testBit (9 * (q i).1.val + (q i).2.val) = false := by
  intro i
  by_cases hi : i.val = 79
  · have heq : i = (79 : Fin (9 * 9)) := Fin.ext hi
    rw [heq]; exact cgrp_mask (q 79) h79
  · have hall := List.all_eq_true.mp cgrp_zeros i.val (List.mem_range.mpr i.isLt)
    have hneb : (i.val == 79) = false := beq_false_of_ne hi
    rw [hneb, Bool.false_or] at hall
    have h0 : nthD cgrp_forbMs i.val 0 = 0 := eq_of_beq hall
    rw [h0, Nat.zero_testBit]

theorem cap_8_63 (q : Fin (9 * 9) ≃ Fin 9 × Fin 9)
    (h59 : q 59 = (0,0)) (h71 : q 71 = (0,8)) (h79 : q 79 = (7,0)) :
    OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) ≤ 298863 :=
  checkS1Any_sound c63_ok_check (decide_eq_true_eq.mp c63_ok_cap) hphi_9 hw_9 q
    (hpins_3 q (by decide : 9 * (7 : Fin 9).val + (0 : Fin 9).val = 63) h59 h71 h79)
    (forb_zero c63_forbMs rfl q)

theorem cap_8_71 (q : Fin (9 * 9) ≃ Fin 9 × Fin 9)
    (h59 : q 59 = (0,0)) (h71 : q 71 = (0,8)) (h79 : q 79 = (7,8)) :
    OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) ≤ 298863 :=
  checkS1Any_sound c71_ok_check (decide_eq_true_eq.mp c71_ok_cap) hphi_9 hw_9 q
    (hpins_3 q (by decide : 9 * (7 : Fin 9).val + (8 : Fin 9).val = 71) h59 h71 h79)
    (forb_zero c71_forbMs rfl q)

theorem cap_8_73 (q : Fin (9 * 9) ≃ Fin 9 × Fin 9)
    (h59 : q 59 = (0,0)) (h71 : q 71 = (0,8)) (h79 : q 79 = (8,1)) :
    OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) ≤ 298863 :=
  checkS1Any_sound c73_ok_check (decide_eq_true_eq.mp c73_ok_cap) hphi_9 hw_9 q
    (hpins_3 q (by decide : 9 * (8 : Fin 9).val + (1 : Fin 9).val = 73) h59 h71 h79)
    (forb_zero c73_forbMs rfl q)

theorem cap_8_79 (q : Fin (9 * 9) ≃ Fin 9 × Fin 9)
    (h59 : q 59 = (0,0)) (h71 : q 71 = (0,8)) (h79 : q 79 = (8,7)) :
    OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) ≤ 298863 :=
  checkS1Any_sound c79_ok_check (decide_eq_true_eq.mp c79_ok_cap) hphi_9 hw_9 q
    (hpins_3 q (by decide : 9 * (8 : Fin 9).val + (7 : Fin 9).val = 79) h59 h71 h79)
    (forb_zero c79_forbMs rfl q)

theorem cap_80_grp (q : Fin (9 * 9) ≃ Fin 9 × Fin 9)
    (h59 : q 59 = (0,0)) (h71 : q 71 = (8,8))
    (h79 : q 79 ∈ ({(0,1),(0,7),(1,8),(7,8)} : Finset (Fin 9 × Fin 9))) :
    OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) ≤ 298863 :=
  checkS1Any_sound cgrp_ok_check (decide_eq_true_eq.mp cgrp_ok_cap) hphi_9 hw_9 q
    (hpins_2 q h59 h71) (forb_grp q h79)

end H2Fast

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1.H2 := by
  intro q h59 hbranches
  rcases hbranches with ⟨h71, h79⟩ | ⟨h71, h79⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h79
    rcases h79 with h79 | h79 | h79 | h79
    · exact Nat.lt_succ_of_le (H2Fast.cap_8_63 q h59 h71 h79)
    · exact Nat.lt_succ_of_le (H2Fast.cap_8_71 q h59 h71 h79)
    · exact Nat.lt_succ_of_le (H2Fast.cap_8_73 q h59 h71 h79)
    · exact Nat.lt_succ_of_le (H2Fast.cap_8_79 q h59 h71 h79)
  · exact Nat.lt_succ_of_le (H2Fast.cap_80_grp q h59 h71 h79)
