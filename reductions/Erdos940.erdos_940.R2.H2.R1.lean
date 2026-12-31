import OMAReductions.R_Erdos940_erdos_940_R2

-- Credit: @Qwert-ly

/-!
# Disjoint representations at intermediate gaps

Count ordered pairs of values only once. Partition the outputs into intervals of
length K*w. For a fixed first representation, partners sharing one of its terms
lie in at most r translates of the exceptional set. The innermost interval of
radius w costs at most 3*w partners. Cauchy-Schwarz then forces many remaining
pairs whenever the represented set is dense.
-/

namespace OMA.R_Erdos940_erdos_940_R2_H2_R1

open Filter Finset
open scoped Classical Topology

/-- Short sums, zeros and repetitions lose a free variable. -/
def H1 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ C : ℕ, ∀ᶠ N : ℕ in atTop,
    ((range N).filter fun n => ∃ S : Multiset ℕ,
      S.card ≤ r ∧ (∀ s ∈ S, r.Full s) ∧ n = S.sum ∧
      ¬ (S.card = r ∧ S.Nodup ∧ 0 ∉ S)).card ≤ C * (N / Nat.nthRoot r N + 1)

/-- Only gaps between w and K*w, with all 2*r summands distinct and positive.
The threshold in N can depend on the selected K. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∀ L : ℕ, ∃ K : ℕ, L ≤ K ∧ ∀ᶠ N : ℕ in atTop,
    let w := N / Nat.nthRoot r N + 1
    (∑ n ∈ range N, ((range N).filter fun m =>
      w < Nat.dist n m ∧ Nat.dist n m < K * w ∧
      ∃ S T : Multiset ℕ,
        (S.card = r ∧ S.Nodup ∧ 0 ∉ S) ∧ (T.card = r ∧ T.Nodup ∧ 0 ∉ T) ∧
        (∀ s ∈ S, r.Full s) ∧ (∀ t ∈ T, r.Full t) ∧
        n = S.sum ∧ m = T.sum ∧ (∀ s ∈ S, s ∉ T)).card) ≤ N * w

section

private lemma bin_bound (A : Finset ℕ) (N b : ℕ) (ha : A ⊆ range N) :
    A.card ^ 2 ≤ (N / b + 1) *
      ∑ n ∈ A, (A.filter fun m => m / b = n / b).card := by
  let bins := range (N / b + 1)
  let f := fun n : ℕ => n / b
  let c := fun j : ℕ => (A.filter fun m => f m = j).card
  have maps : ∀ n ∈ A, f n ∈ bins := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (ha hn)).le))
  have total : ∑ j ∈ bins, c j = A.card := by
    simpa only [c, sum_const, Nat.nsmul_eq_mul, mul_one] using
      (sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ)))
  have pairs : ∑ j ∈ bins, c j ^ 2 = ∑ n ∈ A, c (f n) := by
    simpa only [sum_const, Nat.nsmul_eq_mul, c, sq] using
      (sum_fiberwise_of_maps_to' maps c)
  have h : (∑ j ∈ bins, c j) ^ 2 ≤ bins.card * ∑ j ∈ bins, c j ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [total, pairs, show bins.card = N / b + 1 from card_range _] at h
  exact h

private lemma same_bin {n m b : ℕ} (hb : 0 < b) (h : m / b = n / b) :
    Nat.dist n m < b := by
  have hn := Nat.div_mul_le_self n b
  have hm := Nat.div_mul_le_self m b
  have hn' : n < n / b * b + b := Nat.lt_div_mul_add hb
  have hm' : m < m / b * b + b := Nat.lt_div_mul_add hb
  rw [h] at hm hm'
  unfold Nat.dist
  omega

private lemma translate_bound (S : Multiset ℕ) (E : Finset ℕ) :
    (S.toFinset.biUnion fun s => E.image (fun e => s + e)).card ≤ S.card * E.card := by
  calc
    _ ≤ ∑ s ∈ S.toFinset, (E.image (fun e => s + e)).card := card_biUnion_le
    _ ≤ ∑ _s ∈ S.toFinset, E.card := sum_le_sum fun _ _ => card_image_le
    _ = S.toFinset.card * E.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Multiset.toFinset_card_le _)

private lemma row_bound {r N w K n : ℕ} (hw : 0 < w) (hk : 0 < K)
    (A E P : Finset ℕ) (S : Multiset ℕ) (hs : S.card = r)
    (ha : ∀ m ∈ A, m < N ∧ ∃ T : Multiset ℕ,
      (T.card = r ∧ T.Nodup ∧ 0 ∉ T) ∧ (∀ t ∈ T, r.Full t) ∧ m = T.sum)
    (he : ∀ U : Multiset ℕ, U.card < r → (∀ t ∈ U, r.Full t) → U.sum < N → U.sum ∈ E)
    (hp : ∀ m ∈ A, w < Nat.dist n m → Nat.dist n m < K * w →
      ∀ T : Multiset ℕ, (T.card = r ∧ T.Nodup ∧ 0 ∉ T) → (∀ t ∈ T, r.Full t) →
        m = T.sum → (∀ s ∈ S, s ∉ T) → m ∈ P) :
    (A.filter fun m => m / (K * w) = n / (K * w)).card ≤
      P.card + 3 * w + r * E.card := by
  let I := Icc (n - w) (n + w)
  let D := S.toFinset.biUnion fun s => E.image (fun e => s + e)
  have sub : (A.filter fun m => m / (K * w) = n / (K * w)) ⊆ (P ∪ I) ∪ D := by
    intro m hm
    obtain ⟨hmA, hbin⟩ := mem_filter.mp hm
    obtain ⟨hmN, T, ht, hf, hsum⟩ := ha m hmA
    by_cases close : Nat.dist n m ≤ w
    · apply mem_union.mpr
      left
      apply mem_union.mpr
      right
      unfold Nat.dist at close
      exact mem_Icc.mpr (by omega)
    by_cases dis : ∀ s ∈ S, s ∉ T
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (hp m hmA (lt_of_not_ge close) (same_bin (Nat.mul_pos hk hw) hbin)
          T ht hf hsum dis))))
    push Not at dis
    obtain ⟨s, hsS, hsT⟩ := dis
    obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hsT
    rw [Multiset.sum_cons] at hsum
    have hc := ht.1
    rw [Multiset.card_cons] at hc
    have hu : U.sum ∈ E := he U (by omega)
      (fun t h => hf t (Multiset.mem_cons_of_mem h)) (by omega)
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨s, Multiset.mem_toFinset.mpr hsS,
      mem_image.mpr ⟨U.sum, hu, hsum.symm⟩⟩))
  have hi : I.card ≤ 3 * w := by
    change (Icc (n - w) (n + w)).card ≤ 3 * w
    rw [Nat.card_Icc]
    omega
  have hd : D.card ≤ r * E.card := by
    rw [← hs]
    exact translate_bound S E
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hi _)) hd))

private lemma pack {r N w K C : ℕ} (hw : 0 < w) (hsize : K * w ≤ N)
    (A E : Finset ℕ) (P : ℕ → Finset ℕ) (ha : A ⊆ range N)
    (he : E.card ≤ C * w) (hp : (∑ n ∈ range N, (P n).card) ≤ N * w)
    (rows : ∀ n ∈ A, (A.filter fun m => m / (K * w) = n / (K * w)).card ≤
      (P n).card + 3 * w + r * E.card) :
    K * A.card ^ 2 ≤ 2 * (4 + r * C) * N ^ 2 := by
  let b := K * w
  have bins : (N / b + 1) * b ≤ 2 * N := by
    rw [Nat.add_mul, one_mul]
    have hb : b ≤ N := hsize
    have := Nat.div_mul_le_self N b
    omega
  have total : (∑ n ∈ A, (A.filter fun m => m / b = n / b).card) ≤
      N * w * (4 + r * C) := by
    calc
      _ ≤ ∑ n ∈ A, ((P n).card + 3 * w + r * E.card) := sum_le_sum rows
      _ ≤ ∑ n ∈ range N, ((P n).card + 3 * w + r * E.card) :=
        sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => Nat.zero_le _)
      _ = (∑ n ∈ range N, (P n).card) + N * (3 * w) + N * (r * E.card) := by
        rw [sum_add_distrib, sum_add_distrib]
        simp
      _ ≤ N * w + N * (3 * w) + N * (r * (C * w)) :=
        Nat.add_le_add (Nat.add_le_add_right hp _)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he))
      _ = _ := by ring
  have h := (bin_bound A N b ha).trans (Nat.mul_le_mul_left _ total)
  refine Nat.le_of_mul_le_mul_right ?_ hw
  calc
    K * A.card ^ 2 * w = A.card ^ 2 * b := by dsimp [b]; ring
    _ ≤ ((N / b + 1) * (N * w * (4 + r * C))) * b := Nat.mul_le_mul_right _ h
    _ = (N / b + 1) * b * (N * w * (4 + r * C)) := by ring
    _ ≤ 2 * N * (N * w * (4 + r * C)) := Nat.mul_le_mul_right _ bins
    _ = _ := by ring

private lemma combine {a e t C r N K w : ℕ} (ht : t ≤ a + e)
    (ha : K * a ^ 2 ≤ 2 * (4 + r * C) * N ^ 2)
    (he : e ≤ C * w) (hen : e ≤ N) (hsize : K * w ≤ N) :
    K * t ^ 2 ≤ (4 * (4 + r * C) + 2 * C) * N ^ 2 := by
  have hke : K * e ≤ C * N := calc
    _ ≤ K * (C * w) := Nat.mul_le_mul_left _ he
    _ = C * (K * w) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsize
  have hs : (a + e) ^ 2 ≤ 2 * a ^ 2 + 2 * e ^ 2 := by
    have h : ((a : ℤ) + e) ^ 2 ≤ 2 * (a : ℤ) ^ 2 + 2 * (e : ℤ) ^ 2 := by
      nlinarith [sq_nonneg ((a : ℤ) - e)]
    exact_mod_cast h
  calc
    _ ≤ K * (2 * a ^ 2 + 2 * e ^ 2) :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left ht 2).trans hs)
    _ = 2 * (K * a ^ 2) + 2 * (K * e * e) := by ring
    _ ≤ 2 * (2 * (4 + r * C) * N ^ 2) + 2 * (C * N * N) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ha)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul hke hen))
    _ = _ := by ring

private lemma width_small {r : ℕ} (hr : 0 < r) (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, K * (N / Nat.nthRoot r N + 1) ≤ N := by
  filter_upwards [eventually_ge_atTop ((2 * K) ^ r), eventually_ge_atTop (2 * K)]
    with N h₁ h₂
  have hx : 2 * K ≤ Nat.nthRoot r N := (Nat.le_nthRoot_iff hr.ne').mpr h₁
  have h := (Nat.mul_le_mul_left (N / Nat.nthRoot r N) hx).trans
    (Nat.div_mul_le_self N (Nat.nthRoot r N))
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm K (N / Nat.nthRoot r N)]
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc] at h
  omega

private lemma density_of_packing (B : Set ℕ) (D : ℕ)
    (bounds : ∀ L : ℕ, ∃ K : ℕ, L ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      K * ((range N).filter (fun n => n ∈ B)).card ^ 2 ≤ D * N ^ 2) :
    B.HasDensity 0 := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  intro ε hε
  obtain ⟨L, hL⟩ := exists_nat_gt ((D : ℝ) / ε ^ 2)
  obtain ⟨K, hK, h⟩ := bounds L
  have big : (D : ℝ) < K * ε ^ 2 :=
    (div_lt_iff₀ (by positivity : 0 < ε ^ 2)).mp
      (hL.trans_le (by exact_mod_cast hK))
  filter_upwards [h, eventually_gt_atTop 0] with N hN hpos
  let F := (range N).filter (fun n => n ∈ B)
  have eq : B ∩ Set.Iio N = (F : Set ℕ) := by
    ext n
    simp [F, and_comm]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, eq,
    Set.ncard_coe_finset, Set.ncard_Iio_nat]
  apply (div_lt_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < N)).mpr
  have u : (K : ℝ) * (F.card : ℝ) ^ 2 ≤ D * (N : ℝ) ^ 2 := by
    change K * F.card ^ 2 ≤ D * N ^ 2 at hN
    exact_mod_cast hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast hpos
  by_contra! hbad
  have p := mul_lt_mul_of_pos_right big (by positivity : 0 < (N : ℝ) ^ 2)
  have q := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ ε * (N : ℝ)) hbad 2) (Nat.cast_nonneg (α := ℝ) K)
  nlinarith only [p, q, u]

end

private lemma finite_step {r N K C w : ℕ} (hw : 0 < w) (hk : 0 < K) (hsize : K * w ≤ N)
    (h₁ : ((range N).filter fun n => ∃ S : Multiset ℕ,
      S.card ≤ r ∧ (∀ s ∈ S, r.Full s) ∧ n = S.sum ∧
      ¬ (S.card = r ∧ S.Nodup ∧ 0 ∉ S)).card ≤ C * w)
    (h₂ : (∑ n ∈ range N, ((range N).filter fun m =>
      w < Nat.dist n m ∧ Nat.dist n m < K * w ∧
      ∃ S T : Multiset ℕ,
        (S.card = r ∧ S.Nodup ∧ 0 ∉ S) ∧ (T.card = r ∧ T.Nodup ∧ 0 ∉ T) ∧
        (∀ s ∈ S, r.Full s) ∧ (∀ t ∈ T, r.Full t) ∧
        n = S.sum ∧ m = T.sum ∧ (∀ s ∈ S, s ∉ T)).card) ≤ N * w) :
    K * ((range N).filter fun n => n ∈ {v : ℕ | ∃ S : Multiset ℕ,
      S.card ≤ r ∧ (∀ s ∈ S, r.Full s) ∧ v = S.sum}).card ^ 2 ≤
      (4 * (4 + r * C) + 2 * C) * N ^ 2 := by
  let good := fun S : Multiset ℕ => S.card = r ∧ S.Nodup ∧ 0 ∉ S
  let full := fun S : Multiset ℕ => ∀ s ∈ S, r.Full s
  let A := (range N).filter fun n => ∃ S, good S ∧ full S ∧ n = S.sum
  let E := (range N).filter fun n => ∃ S : Multiset ℕ,
    S.card ≤ r ∧ full S ∧ n = S.sum ∧ ¬ good S
  let P := fun n => (range N).filter fun m =>
    w < Nat.dist n m ∧ Nat.dist n m < K * w ∧
    ∃ S T, good S ∧ good T ∧ full S ∧ full T ∧ n = S.sum ∧ m = T.sum ∧
      (∀ s ∈ S, s ∉ T)
  have ha : ∀ m ∈ A, m < N ∧ ∃ T, good T ∧ full T ∧ m = T.sum := by
    intro m hm
    exact ⟨mem_range.mp (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩
  have he : ∀ U : Multiset ℕ, U.card < r → full U → U.sum < N → U.sum ∈ E := by
    intro U hu hf hn
    exact mem_filter.mpr ⟨mem_range.mpr hn, U, hu.le, hf, rfl, fun h => hu.ne h.1⟩
  have bound : K * A.card ^ 2 ≤ 2 * (4 + r * C) * N ^ 2 := by
    refine pack hw hsize A E P (filter_subset _ _) h₁ h₂ ?_
    intro n hn
    obtain ⟨_, S, hs, hf, hsum⟩ := ha n hn
    refine row_bound hw hk A E (P n) S hs.1 ha he ?_
    intro m hm hlo hhi T ht htfull htsum hdis
    exact mem_filter.mpr ⟨mem_range.mpr (ha m hm).1, hlo, hhi, S, T, hs, ht, hf,
      htfull, hsum, htsum, hdis⟩
  have esize : E.card ≤ N := (card_le_card (show E ⊆ range N from
    filter_subset _ _)).trans_eq (card_range N)
  refine combine ?_ bound h₁ esize hsize
  refine le_trans ?_ (card_union_le A E)
  apply card_le_card
  intro n hn
  obtain ⟨hN, S, hs, hf, hsum⟩ := mem_filter.mp hn
  by_cases h : good S
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hN, S, h, hf, hsum⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hN, S, hs, hf, hsum, h⟩))

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_R2.H2 := by
  intro small gaps r hr
  obtain ⟨C, hC⟩ := small r hr
  apply density_of_packing _ (4 * (4 + r * C) + 2 * C)
  intro L
  obtain ⟨K, hK, hP⟩ := gaps r hr (L + 1)
  refine ⟨K, by omega, ?_⟩
  filter_upwards [hC, hP, width_small (show 0 < r by omega) K] with N he hp hw
  exact finite_step (Nat.succ_pos _) (by omega) hw he hp

end OMA.R_Erdos940_erdos_940_R2_H2_R1
