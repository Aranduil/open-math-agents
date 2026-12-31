import OMAStatements.S_mo_354819_c2
import Mathlib

open Polynomial OMA.S_mo_354819_c2

namespace Q4B

/-! ### Conjugation of partitions, through lists -/

/-- the conjugate multiset (with all parts shifted by `s`) -/
def G : ℕ → List ℕ → Multiset ℕ
  | _, [] => 0
  | s, (x :: xs) => Multiset.replicate (x - xs.headI) (s + 1) + G (s + 1) xs

lemma headI_le {x : ℕ} {xs : List ℕ} (h : (x :: xs).Pairwise (· ≥ ·)) : xs.headI ≤ x := by
  cases xs with
  | nil => simp
  | cons y ys => exact (List.pairwise_cons.1 h).1 y (by simp)

lemma G_gt (l : List ℕ) : ∀ s, ∀ j ∈ G s l, s < j := by
  induction l with
  | nil => intro s j hj; simp [G] at hj
  | cons x xs ih =>
    intro s j hj
    rw [G, Multiset.mem_add] at hj
    rcases hj with hj | hj
    · have := Multiset.eq_of_mem_replicate hj
      omega
    · have := ih _ _ hj
      omega

lemma G_sum (l : List ℕ) : ∀ s, l.Pairwise (· ≥ ·) → (G s l).sum = s * l.headI + l.sum := by
  induction l with
  | nil => intro s _; simp [G]
  | cons x xs ih =>
    intro s h
    have hx := headI_le h
    rw [G, Multiset.sum_add, ih _ (List.pairwise_cons.1 h).2, Multiset.sum_replicate]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
    simp only [List.headI_cons, List.sum_cons, smul_eq_mul, Nat.add_sub_cancel_left]
    ring

lemma G_inj (l : List ℕ) : ∀ s l', l.Pairwise (· ≥ ·) → l'.Pairwise (· ≥ ·) →
    (∀ x ∈ l, 0 < x) → (∀ x ∈ l', 0 < x) → G s l = G s l' → l = l' := by
  induction l with
  | nil =>
    intro s l' _ h' _ hp' h
    cases l' with
    | nil => rfl
    | cons y ys =>
      have h1 := G_sum (y :: ys) s h'
      rw [← h] at h1
      have := hp' y (by simp)
      simp [G] at h1
      omega
  | cons x xs ih =>
    intro s l' h h' hp hp' he
    cases l' with
    | nil =>
      have h1 := G_sum (x :: xs) s h
      rw [he] at h1
      have := hp x (by simp)
      simp [G] at h1
      omega
    | cons y ys =>
      have hc : ∀ l, Multiset.count (s + 1) (G (s + 1) l) = 0 := fun l =>
        Multiset.count_eq_zero.2 fun hm => lt_irrefl _ (G_gt l _ _ hm)
      rw [G, G] at he
      have h1 := congrArg (Multiset.count (s + 1)) he
      simp only [Multiset.count_add, Multiset.count_replicate_self, hc, add_zero] at h1
      rw [h1] at he
      have h2 := ih (s + 1) ys (List.pairwise_cons.1 h).2 (List.pairwise_cons.1 h').2
        (fun z hz => hp z (by simp [hz])) (fun z hz => hp' z (by simp [hz]))
        (add_left_cancel he)
      subst h2
      have := headI_le h
      have := headI_le h'
      congr 1
      omega

lemma gaps_cons (x : ℕ) (xs : List ℕ) : gaps (x :: xs) = (x - xs.headI) :: gaps xs := by
  cases xs <;> simp [gaps]

/-- the value of the factor at `q` -/
noncomputable def ph (q : ℚ) (a : ℕ) : ℚ := (q ^ (2 * a) - 1) * (q - 1) / (q + 1)

/-- the weight of `a` parts equal to `j` in the conjugate partition -/
noncomputable def wt (q : ℚ) (j a : ℕ) : ℚ := if a = 0 then 1 else (q ^ (j - 1)) ^ a * ph q a

lemma toF_rep (a j : ℕ) : Multiset.toFinsupp (Multiset.replicate a j) = Finsupp.single j a := by
  ext i
  rw [Multiset.toFinsupp_apply, Multiset.count_replicate, Finsupp.single_apply]

lemma G_prod (q : ℚ) (l : List ℕ) : ∀ s, l.Pairwise (· ≥ ·) →
    (Multiset.toFinsupp (G s l)).prod (wt q) =
      q ^ (s * l.headI + l.tail.sum) *
        (((gaps l).filter (fun a => 1 ≤ a)).map (ph q)).prod := by
  induction l with
  | nil => intro s _; simp [G, gaps]
  | cons x xs ih =>
    intro s h
    have hx := headI_le h
    have hs : xs.sum = xs.headI + xs.tail.sum := by cases xs <;> simp
    rw [G, map_add, Finsupp.prod_add_index_of_disjoint, ih _ (List.pairwise_cons.1 h).2, gaps_cons,
      toF_rep, Finsupp.prod_single_index (by simp [wt])]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
      simp only [List.headI_cons, List.tail_cons, Nat.add_sub_cancel_left, hs]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [wt]
        left; ring
      · rw [List.filter_cons_of_pos (by simpa using Nat.succ_le_iff.2 hd)]
        simp only [wt, hd.ne', if_false, List.map_cons, List.prod_cons, Nat.add_sub_cancel]
        ring
    · rw [Multiset.toFinsupp_support, Multiset.toFinsupp_support, Finset.disjoint_left]
      intro j hj hj'
      rw [Multiset.mem_toFinset] at hj hj'
      have := Multiset.eq_of_mem_replicate hj
      have := G_gt _ _ _ hj'
      omega

lemma pl_pair {n : ℕ} (p : n.Partition) : (partsList p).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

lemma pl_coe {n : ℕ} (p : n.Partition) : ((partsList p : List ℕ) : Multiset ℕ) = p.parts :=
  Multiset.sort_eq _ _

lemma pl_pos {n : ℕ} (p : n.Partition) : ∀ x ∈ partsList p, 0 < x := by
  intro x hx
  apply p.parts_pos
  rw [← pl_coe]; exact hx

lemma pl_sum {n : ℕ} (p : n.Partition) : (partsList p).sum = n := by
  rw [← Multiset.sum_coe, pl_coe, p.parts_sum]

/-- conjugate partition -/
def conj {n : ℕ} (p : n.Partition) : n.Partition where
  parts := G 0 (partsList p)
  parts_pos := fun h => G_gt _ _ _ h
  parts_sum := by rw [G_sum _ _ (pl_pair p), pl_sum]; simp

lemma conj_inj (n : ℕ) : Function.Injective (conj : n.Partition → n.Partition) := by
  intro p p' h
  have h1 : G 0 (partsList p) = G 0 (partsList p') := congrArg Nat.Partition.parts h
  have h2 := G_inj _ _ _ (pl_pair p) (pl_pair p') (pl_pos p) (pl_pos p') h1
  apply Nat.Partition.ext
  rw [← pl_coe, ← pl_coe, h2]

lemma factor_mul (a : ℕ) : OMA.S_mo_354819_c2.factor a * (X + 1) = (X ^ (2 * a) - 1) * (X - 1) := by
  have hd : (X + 1 : ℚ[X]) ∣ (X ^ (2 * a) - 1) * (X - 1) := by
    apply Dvd.dvd.mul_right
    have h1 : (X ^ 2 - 1 : ℚ[X]) ∣ X ^ (2 * a) - 1 := by
      rw [pow_mul]; simpa using sub_dvd_pow_sub_pow (X ^ 2 : ℚ[X]) 1 a
    exact (Dvd.intro (X - 1) (by ring)).trans h1
  rw [OMA.S_mo_354819_c2.factor, mul_comm]
  exact EuclideanDomain.mul_div_cancel' (by simpa using X_add_C_ne_zero (1 : ℚ)) hd

lemma factor_eval (q : ℚ) (hq : 0 < q) (a : ℕ) : (OMA.S_mo_354819_c2.factor a).eval q = ph q a := by
  have h := congrArg (Polynomial.eval q) (factor_mul a)
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one] at h
  rw [ph, eq_div_iff (by positivity), h]

lemma A_eval (q : ℚ) (hq : 0 < q) (n : ℕ) :
    (A n).eval q = PowerSeries.coeff n (Nat.Partition.genFun (wt q)) := by
  rw [Nat.Partition.coeff_genFun, A, eval_finsetSum]
  rw [← (Finite.injective_iff_bijective.1 (conj_inj n)).sum_comp
    (fun p => (Multiset.toFinsupp p.parts).prod (wt q))]
  refine Finset.sum_congr rfl fun p _ => ?_
  change _ = (Multiset.toFinsupp (G 0 (partsList p))).prod (wt q)
  rw [G_prod q _ _ (pl_pair p), term, eval_mul, eval_pow, eval_X]
  have hs : (partsList p).tail.sum = n - (partsList p).headI := by
    have := pl_sum p
    cases h : partsList p with
    | nil => rw [h] at this; simp at this; simp [← this]
    | cons x xs => rw [h] at this; simp at this ⊢; omega
  rw [hs, zero_mul, zero_add, eval_list_prod, List.map_map]
  congr 3
  funext a
  exact factor_eval q hq a

/-! ### The finite partial fraction identity in a field -/

section field
variable {L : Type*} [Field L]

/-- `(t; t)_n` -/
def fac {R : Type*} [CommRing R] (t : R) (n : ℕ) : R := ∏ j ∈ Finset.range n, (1 - t ^ (j + 1))

lemma fac_succ {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    fac t (n + 1) = fac t n * (1 - t ^ (n + 1)) := Finset.prod_range_succ _ _

lemma fac_ne (t : L) (ht : ∀ j, t ^ (j + 1) ≠ 1) (n : ℕ) : fac t n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (ht j).symm

/-- triangular numbers -/
def T : ℕ → ℕ
  | 0 => 0
  | (m + 1) => T m + (m + 1)

/-- signless coefficient -/
def rho (t : L) (N m : ℕ) : L := fac t N ^ 2 / (fac t (N - m) * fac t (N + m))

/-- telescoping: `∑_{m=1}^{M} (-1)^m t^(m(m-1)/2) (1 + t^m) rho M m = -1` -/
lemma tele (t : L) (ht : ∀ j, t ^ (j + 1) ≠ 1) (M k : ℕ) (hk : k ≤ M) :
    ∑ i ∈ Finset.range k, (-1) ^ (i + 1) * t ^ T i * (1 + t ^ (i + 1)) * rho t (M + 1) (i + 1) =
      -1 + (-1) ^ k * t ^ T k * fac t (M + 1) ^ 2 /
        ((1 - t ^ (M + 1)) * (fac t (M - k) * fac t (M + 1 + k))) := by
  induction k with
  | zero =>
    have h1 := fac_ne t ht M
    have h2 := sub_ne_zero.2 (ht M).symm
    simp only [Finset.range_zero, Finset.sum_empty, T, Nat.sub_zero, add_zero, pow_zero, fac_succ]
    field_simp
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    obtain ⟨r, rfl⟩ : ∃ r, M = k + 1 + r := Nat.exists_eq_add_of_le hk
    have e1 : k + 1 + r - k = r + 1 := by omega
    have e2 : k + 1 + r - (k + 1) = r := by omega
    have e3 : k + 1 + r + 1 - (k + 1) = r + 1 := by omega
    have e4 : k + 1 + r + 1 + (k + 1) = (k + 1 + r + 1 + k) + 1 := by omega
    rw [rho, e1, e2, e3, e4, fac_succ t r, fac_succ t (k + 1 + r + 1 + k)]
    have h1 := fac_ne t ht r
    have h2 := fac_ne t ht (k + 1 + r + 1 + k)
    have h3 := sub_ne_zero.2 (ht (k + 1 + r)).symm
    have h4 := sub_ne_zero.2 (ht r).symm
    have h5 := sub_ne_zero.2 (ht (k + 1 + r + 1 + k)).symm
    generalize fac t (k + 1 + r + 1) = F
    generalize fac t r = a at *
    generalize fac t (k + 1 + r + 1 + k) = b at *
    have p1 : t ^ (k + 1 + r + 1) = t ^ (k + 1) * t ^ (r + 1) := by ring
    have p2 : t ^ (k + 1 + r + 1 + k + 1) = t ^ (k + 1) * t ^ (k + 1) * t ^ (r + 1) := by ring
    have p3 : t ^ T (k + 1) = t ^ T k * t ^ (k + 1) := by rw [T, pow_add]
    rw [p1] at h3
    rw [p2] at h5
    rw [p1, p2, p3, pow_succ (-1 : L) k]
    generalize t ^ (k + 1) = x at *
    generalize t ^ (r + 1) = y at *
    generalize t ^ T k = c at *
    have h5' : 1 - x ^ 2 * y ≠ 0 := by rw [pow_two]; exact h5
    field_simp
    ring

lemma tele_full (t : L) (ht : ∀ j, t ^ (j + 1) ≠ 1) (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1),
      (-1) ^ (i + 1) * t ^ T i * (1 + t ^ (i + 1)) * rho t (M + 1) (i + 1) = -1 := by
  rw [Finset.sum_range_succ, tele t ht M M le_rfl, rho]
  have e4 : M + 1 + (M + 1) = (M + 1 + M) + 1 := by omega
  rw [e4, fac_succ t (M + 1 + M), Nat.sub_self, Nat.sub_self]
  have h2 := fac_ne t ht (M + 1 + M)
  have h3 := sub_ne_zero.2 (ht M).symm
  have h5 := sub_ne_zero.2 (ht (M + 1 + M)).symm
  have h0 : fac t 0 = 1 := by simp [fac]
  rw [h0]
  have p2 : t ^ (M + 1 + M + 1) = t ^ (M + 1) * t ^ (M + 1) := by ring
  rw [p2] at h5
  rw [p2, pow_succ (-1 : L) M]
  generalize t ^ (M + 1) = x at *
  have h5' : 1 - x ^ 2 ≠ 0 := by rw [pow_two]; exact h5
  field_simp
  ring

/-- the denominator -/
def u (t z : L) (m : ℕ) : L := (1 - z * t ^ m) * (1 - z⁻¹ * t ^ m)

lemma key (t z : L) (hz : z ≠ 0) (ht0 : t ≠ 0) (ht : ∀ j, t ^ (j + 1) ≠ 1)
    (hu : ∀ j, u t z (j + 1) ≠ 0) (N : ℕ) :
    ∏ j ∈ Finset.range N, ((1 - t ^ (j + 1)) ^ 2 / u t z (j + 1)) =
      1 + ∑ i ∈ Finset.range N, (-1) ^ (i + 1) * t ^ T (i + 1) * rho t N (i + 1) *
        ((2 - z - z⁻¹) * (1 + t ^ (i + 1)) / u t z (i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, ← mul_div_assoc, div_eq_iff (hu N)]
    -- the individual terms
    have hterm : ∀ i ∈ Finset.range (N + 1),
        (-1) ^ (i + 1) * t ^ T (i + 1) * rho t (N + 1) (i + 1) *
          ((2 - z - z⁻¹) * (1 + t ^ (i + 1)) / u t z (i + 1)) * u t z (N + 1) =
        (if i < N then (-1) ^ (i + 1) * t ^ T (i + 1) * rho t N (i + 1) *
          ((2 - z - z⁻¹) * (1 + t ^ (i + 1)) / u t z (i + 1)) * (1 - t ^ (N + 1)) ^ 2 else 0) +
        (2 - z - z⁻¹) * t ^ (N + 1) *
          ((-1) ^ (i + 1) * t ^ T i * (1 + t ^ (i + 1)) * rho t (N + 1) (i + 1)) := by
      intro i hi
      have hui := hu i
      split_ifs with h
      · obtain ⟨r, rfl⟩ : ∃ r, N = i + 1 + r := Nat.exists_eq_add_of_le h
        have e2 : i + 1 + r - (i + 1) = r := by omega
        have e3 : i + 1 + r + 1 - (i + 1) = r + 1 := by omega
        have e4 : i + 1 + r + 1 + (i + 1) = (i + 1 + r + (i + 1)) + 1 := by omega
        rw [rho, rho, e2, e3, e4, fac_succ t r, fac_succ t (i + 1 + r + (i + 1)),
          fac_succ t (i + 1 + r)]
        have h1 := fac_ne t ht r
        have h2 := fac_ne t ht (i + 1 + r + (i + 1))
        have h4 := sub_ne_zero.2 (ht r).symm
        have h5 := sub_ne_zero.2 (ht (i + 1 + r + (i + 1))).symm
        have p1 : t ^ (i + 1 + r + 1) = t ^ (i + 1) * t ^ (r + 1) := by ring
        have p2 : t ^ (i + 1 + r + (i + 1) + 1) = t ^ (i + 1) * t ^ (i + 1) * t ^ (r + 1) := by
          ring
        have p3 : t ^ T (i + 1) = t ^ T i * t ^ (i + 1) := by rw [T, pow_add]
        rw [p2] at h5
        rw [p1, p2, p3]
        have hx : t ^ (i + 1) ≠ 0 := pow_ne_zero _ ht0
        have hU : u t z (i + 1 + r + 1) = (1 - z * (t ^ (i + 1) * t ^ (r + 1))) *
          (1 - z⁻¹ * (t ^ (i + 1) * t ^ (r + 1))) := by rw [u, p1]
        have hV : u t z (i + 1) = 1 - (z + z⁻¹) * t ^ (i + 1) + t ^ (i + 1) * t ^ (i + 1) := by
          rw [u]; field_simp; ring
        have hU' : u t z (i + 1 + r + 1) = 1 - (z + z⁻¹) * (t ^ (i + 1) * t ^ (r + 1)) +
            (t ^ (i + 1) * t ^ (r + 1)) ^ 2 := by
          rw [hU]; field_simp; ring
        rw [hV] at hui
        rw [hV, hU']
        have hw : 2 - z - z⁻¹ = 2 - (z + z⁻¹) := by ring
        rw [hw]
        generalize z + z⁻¹ = s at *
        generalize fac t (i + 1 + r) = F
        generalize fac t r = a at *
        generalize fac t (i + 1 + r + (i + 1)) = b at *
        generalize t ^ (i + 1) = x at *
        generalize t ^ (r + 1) = y at *
        generalize t ^ T i = c at *
        generalize (-1 : L) ^ (i + 1) = e at *
        obtain ⟨V, hVd⟩ : ∃ V, V = 1 - s * x + x * x := ⟨_, rfl⟩
        have hsx : s = (1 + x * x - V) / x := by rw [hVd]; field_simp; ring
        rw [← hVd] at hui ⊢
        clear hV hU' hU hw hVd
        subst hsx
        have h5' : 1 - x ^ 2 * y ≠ 0 := by rw [pow_two]; exact h5
        field_simp
        ring
      · have : i = N := by have := Finset.mem_range.1 hi; omega
        subst this
        have p3 : t ^ T (i + 1) = t ^ T i * t ^ (i + 1) := by rw [T, pow_add]
        rw [p3]
        field_simp
        ring
    conv_rhs => rw [add_mul, Finset.sum_mul, Finset.sum_congr rfl hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, tele_full t ht N, Finset.sum_range_succ, if_neg (lt_irrefl _), add_zero,
      Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.1 hi)), ← Finset.sum_mul]
    have hU : u t z (N + 1) = (1 - t ^ (N + 1)) ^ 2 + (2 - z - z⁻¹) * t ^ (N + 1) := by
      rw [u]; field_simp; ring
    rw [hU]
    ring

end field

/-! ### Power series -/

section ps
open PowerSeries

/-- the variable `t = q x` -/
noncomputable def tt (q : ℚ) : ℚ⟦X⟧ := PowerSeries.C q * PowerSeries.X

noncomputable def UU (q : ℚ) (m : ℕ) : ℚ⟦X⟧ :=
  (1 - PowerSeries.C q * tt q ^ m) * (1 - PowerSeries.C q⁻¹ * tt q ^ m)

lemma cc_tt (q : ℚ) (m : ℕ) : PowerSeries.constantCoeff (tt q ^ (m + 1)) = 0 := by simp [tt]

lemma cc_UU (q : ℚ) (m : ℕ) : PowerSeries.constantCoeff (UU q (m + 1)) = 1 := by
  rw [UU]; simp only [map_mul, map_sub, cc_tt]; simp

lemma cc_fac (q : ℚ) (m : ℕ) : PowerSeries.constantCoeff (fac (tt q) m) = 1 := by
  rw [fac, map_prod]; simp only [map_sub, cc_tt]; simp

lemma iota_inv {L : Type*} [Field L] (f : ℚ⟦X⟧ →+* L) (a : ℚ⟦X⟧) (h : PowerSeries.constantCoeff a = 1) :
    f a⁻¹ = (f a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul, PowerSeries.mul_inv_cancel a (by rw [h]; exact one_ne_zero), map_one]

noncomputable def rhoP (q : ℚ) (N m : ℕ) : ℚ⟦X⟧ :=
  fac (tt q) N ^ 2 * (fac (tt q) (N - m) * fac (tt q) (N + m))⁻¹

lemma map_fac {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : R) (n : ℕ) :
    f (fac t n) = fac (f t) n := by simp [fac, map_prod]

lemma keyP (q : ℚ) (hq : q ≠ 0) (N : ℕ) :
    ∏ j ∈ Finset.range N, ((1 - tt q ^ (j + 1)) ^ 2 * (UU q (j + 1))⁻¹) =
      1 + ∑ i ∈ Finset.range N, (-1) ^ (i + 1) * tt q ^ T (i + 1) * rhoP q N (i + 1) *
        (PowerSeries.C (2 - q - q⁻¹) * (1 + tt q ^ (i + 1)) * (UU q (i + 1))⁻¹) := by
  let f := algebraMap ℚ⟦X⟧ (FractionRing ℚ⟦X⟧)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hne : ∀ a : ℚ⟦X⟧, PowerSeries.constantCoeff a = 1 → f a ≠ 0 := by
    intro a ha h0
    rw [map_eq_zero_iff f hf] at h0
    simp [h0] at ha
  have hCi : f (PowerSeries.C q⁻¹) = (f (PowerSeries.C q))⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hq, map_one, map_one]
  have hCq : f (PowerSeries.C q) ≠ 0 := by
    rw [Ne, map_eq_zero_iff f hf]
    intro h
    exact hq (by simpa using congrArg PowerSeries.constantCoeff h)
  have hUU : ∀ m, f (UU q m) = u (f (tt q)) (f (PowerSeries.C q)) m := by
    intro m; simp only [UU, u, map_mul, map_sub, map_one, map_pow, hCi]
  have h := key (f (tt q)) (f (PowerSeries.C q)) hCq ?_ ?_ ?_ N
  · apply hf
    rw [map_prod, map_add, map_one, map_sum]
    calc _ = _ := ?_
      _ = _ := h
      _ = _ := ?_
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_mul, iota_inv f _ (cc_UU q j), hUU, div_eq_mul_inv]
      simp only [map_pow, map_sub, map_one]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, iota_inv f _ (cc_UU q i), hUU, rhoP, rho,
        map_mul, iota_inv f _ (by rw [map_mul, cc_fac, cc_fac, one_mul]), map_mul,
        map_pow f (fac _ _), map_fac, map_fac, map_fac]
      simp only [map_pow, map_sub, map_one, map_neg, map_add, map_ofNat, hCi, div_eq_mul_inv]
  · rw [Ne, map_eq_zero_iff f hf]
    intro h
    have := congrArg (PowerSeries.coeff 1) h
    simp [tt, PowerSeries.coeff_C_mul] at this
    exact hq this
  · intro j h
    have : f (1 - tt q ^ (j + 1)) = 0 := by rw [map_sub, map_pow, h, map_one, sub_self]
    exact hne _ (by rw [map_sub, cc_tt]; simp) this
  · intro j
    rw [← hUU]
    exact hne _ (cc_UU q j)

/-- geometric series in `x^m` -/
noncomputable def Ge (m : ℕ) (a : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun d => if m ∣ d then a ^ (d / m) else 0

lemma Ge_mul (m : ℕ) (hm : 0 < m) (a : ℚ) :
    Ge m a * (1 - PowerSeries.C a * PowerSeries.X ^ m) = 1 := by
  ext d
  have e : Ge m a * (1 - PowerSeries.C a * PowerSeries.X ^ m) =
    Ge m a - PowerSeries.C a * (Ge m a * PowerSeries.X ^ m) := by ring
  rw [e, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  simp only [Ge, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge d m with h | h
  · rw [if_neg (not_le.2 h)]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [if_neg (Nat.not_dvd_of_pos_of_lt hd h), if_neg hd.ne']; simp
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    have hdv : (m ∣ m + c) = (m ∣ c) := propext (Nat.dvd_add_right (dvd_refl m))
    rw [if_pos h, Nat.add_sub_cancel_left, if_neg (show ¬ (m + c = 0) by omega)]
    simp only [hdv]
    split_ifs with hc
    · rw [Nat.add_div_left _ hm, pow_succ]; ring
    · simp

lemma UU_eq (q : ℚ) (hq : q ≠ 0) (i : ℕ) : UU q (i + 1) =
    (1 - PowerSeries.C (q ^ (i + 2)) * PowerSeries.X ^ (i + 1)) *
      (1 - PowerSeries.C (q ^ i) * PowerSeries.X ^ (i + 1)) := by
  have h : PowerSeries.C q⁻¹ * PowerSeries.C q = (1 : ℚ⟦X⟧) := by
    rw [← map_mul, inv_mul_cancel₀ hq, map_one]
  rw [UU, tt, mul_pow]
  simp only [map_pow]
  linear_combination (1 - PowerSeries.C q ^ (i + 2) * PowerSeries.X ^ (i + 1)) *
    (-(PowerSeries.C q ^ i * PowerSeries.X ^ (i + 1))) * h

lemma B_eq (q : ℚ) (hq : q ≠ 0) (i : ℕ) :
    PowerSeries.C (2 - q - q⁻¹) * (1 + tt q ^ (i + 1)) * (UU q (i + 1))⁻¹ =
      PowerSeries.C (1 - q) * Ge (i + 1) (q ^ (i + 2)) +
        PowerSeries.C (1 - q⁻¹) * Ge (i + 1) (q ^ i) := by
  have h1 := Ge_mul (i + 1) (by omega) (q ^ (i + 2))
  have h2 := Ge_mul (i + 1) (by omega) (q ^ i)
  have h0 : PowerSeries.constantCoeff (UU q (i + 1)) ≠ 0 := by rw [cc_UU]; exact one_ne_zero
  symm
  rw [PowerSeries.eq_mul_inv_iff_mul_eq h0, UU_eq q hq]
  have h : PowerSeries.C q⁻¹ * PowerSeries.C q = (1 : ℚ⟦X⟧) := by
    rw [← map_mul, inv_mul_cancel₀ hq, map_one]
  have e : PowerSeries.C (2 - q - q⁻¹) * (1 + tt q ^ (i + 1)) =
      PowerSeries.C (1 - q) * (1 - PowerSeries.C (q ^ i) * PowerSeries.X ^ (i + 1)) +
      PowerSeries.C (1 - q⁻¹) * (1 - PowerSeries.C (q ^ (i + 2)) * PowerSeries.X ^ (i + 1)) := by
    rw [tt, mul_pow]
    simp only [map_pow, map_sub, map_one, map_ofNat]
    linear_combination (-(PowerSeries.C q ^ i * PowerSeries.X ^ (i + 1)) -
      PowerSeries.C q ^ (i + 1) * PowerSeries.X ^ (i + 1)) * h
  rw [e]
  linear_combination PowerSeries.C (1 - q) *
      (1 - PowerSeries.C (q ^ i) * PowerSeries.X ^ (i + 1)) * h1 +
    PowerSeries.C (1 - q⁻¹) *
      (1 - PowerSeries.C (q ^ (i + 2)) * PowerSeries.X ^ (i + 1)) * h2

lemma fac_add_dvd {R : Type*} [CommRing R] (t : R) (a b : ℕ) :
    t ^ (a + 1) ∣ fac t (a + b) - fac t a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, fac_succ]
    have : fac t (a + b) * (1 - t ^ (a + b + 1)) - fac t a =
      (fac t (a + b) - fac t a) - t ^ (a + 1) * (t ^ b * fac t (a + b)) := by ring
    rw [this]
    exact dvd_sub ih (Dvd.intro _ rfl)

lemma rhoP_dvd (q : ℚ) (N m : ℕ) (hm : m ≤ N) : tt q ^ (N - m + 1) ∣ rhoP q N m - 1 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [rhoP, Nat.add_sub_cancel]
  set t := tt q
  have h1 : PowerSeries.constantCoeff (fac t a * fac t (a + m + m)) ≠ 0 := by
    rw [map_mul, cc_fac, cc_fac]; norm_num
  have h2 := PowerSeries.mul_inv_cancel _ h1
  have e : fac t (a + m) ^ 2 * (fac t a * fac t (a + m + m))⁻¹ - 1 =
      ((fac t (a + m) - fac t a) * fac t (a + m) -
        (fac t (a + m + m) - fac t (a + m)) * fac t a) * (fac t a * fac t (a + m + m))⁻¹ := by
    linear_combination h2
  rw [e]
  refine Dvd.dvd.mul_right (dvd_sub ((fac_add_dvd t a m).mul_right _) ?_) _
  exact ((pow_dvd_pow t (by omega)).trans (fac_add_dvd t (a + m) m)).mul_right _

lemma T_ge (m : ℕ) : m ≤ T m := by cases m <;> simp [T]

/-- the `i`-th summand of the coefficient of `x^n` -/
noncomputable def v (q : ℚ) (n i : ℕ) : ℚ :=
  if T (i + 1) ≤ n ∧ (i + 1) ∣ n - T (i + 1) then
    (1 - q) * (q ^ (n + (n - T (i + 1)) / (i + 1)) - q ^ (n - 1 - (n - T (i + 1)) / (i + 1)))
  else 0

lemma coeff_term (q : ℚ) (hq : q ≠ 0) (n N i : ℕ) (hn : n ≤ N) (hi : i < N) :
    PowerSeries.coeff n ((-1) ^ (i + 1) * tt q ^ T (i + 1) * rhoP q N (i + 1) *
        (PowerSeries.C (2 - q - q⁻¹) * (1 + tt q ^ (i + 1)) * (UU q (i + 1))⁻¹)) =
      (-1) ^ (i + 1) * v q n i := by
  rw [B_eq q hq]
  set H := PowerSeries.C (1 - q) * Ge (i + 1) (q ^ (i + 2)) +
        PowerSeries.C (1 - q⁻¹) * Ge (i + 1) (q ^ i) with hH
  have e : (-1) ^ (i + 1) * tt q ^ T (i + 1) * rhoP q N (i + 1) * H =
      (-1) ^ (i + 1) * (tt q ^ T (i + 1) * (rhoP q N (i + 1) - 1) * H) +
      PowerSeries.C ((-1) ^ (i + 1) * q ^ T (i + 1)) * (H * PowerSeries.X ^ T (i + 1)) := by
    rw [tt, mul_pow]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  have hz : PowerSeries.coeff n
      ((-1) ^ (i + 1) * (tt q ^ T (i + 1) * (rhoP q N (i + 1) - 1) * H)) = 0 := by
    have hd : (PowerSeries.X : ℚ⟦X⟧) ^ (N + 1) ∣
        (-1) ^ (i + 1) * (tt q ^ T (i + 1) * (rhoP q N (i + 1) - 1) * H) := by
      refine Dvd.dvd.mul_left (Dvd.dvd.mul_right ?_ _) _
      have h1 := mul_dvd_mul_left (tt q ^ T (i + 1)) (rhoP_dvd q N (i + 1) hi)
      refine Dvd.dvd.trans ?_ h1
      rw [← pow_add]
      have := T_ge (i + 1)
      refine Dvd.dvd.trans ?_ (pow_dvd_pow (tt q) (show N + 1 ≤ _ by omega))
      rw [tt, mul_pow]
      exact Dvd.intro_left _ rfl
    exact PowerSeries.X_pow_dvd_iff.1 hd n (by omega)
  rw [e, map_add, hz, zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', mul_assoc]
  congr 1
  rw [v]
  by_cases hT : T (i + 1) ≤ n
  swap
  · rw [if_neg hT, if_neg (fun h => hT h.1), mul_zero]
  rw [if_pos hT, hH, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, Ge, Ge,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hd : (i + 1) ∣ n - T (i + 1)
  swap
  · rw [if_neg hd, if_neg hd, if_neg (fun h => hd h.2)]; ring
  rw [if_pos hd, if_pos hd, if_pos ⟨hT, hd⟩]
  obtain ⟨k, hk⟩ := hd
  rw [hk, Nat.mul_div_cancel_left _ (Nat.succ_pos i)]
  have hT1 := T_ge (i + 1)
  have h1 : n + k = T (i + 1) + (i + 2) * k := by
    have : n = T (i + 1) + (i + 1) * k := by omega
    rw [this]; ring
  obtain ⟨r, hr⟩ : ∃ r, T (i + 1) = r + 1 := ⟨T (i + 1) - 1, by omega⟩
  have h2 : n - 1 - k = r + i * k := by
    have : n = r + 1 + (i * k + k) := by
      have : n = T (i + 1) + (i + 1) * k := by omega
      rw [this, hr]; ring
    omega
  rw [h1, h2, hr]
  field_simp
  ring

lemma coeff_prodP (q : ℚ) (hq : q ≠ 0) (n N : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ N) :
    PowerSeries.coeff n
      (∏ j ∈ Finset.range N, ((1 - tt q ^ (j + 1)) ^ 2 * (UU q (j + 1))⁻¹)) =
      ∑ i ∈ Finset.range n, (-1) ^ (i + 1) * v q n i := by
  rw [keyP q hq, map_add, map_sum, PowerSeries.coeff_one, if_neg (by omega), zero_add,
    Finset.sum_congr rfl fun i hi => coeff_term q hq n N i hn (Finset.mem_range.1 hi)]
  symm
  refine Finset.sum_subset (Finset.range_mono hn) fun i _ hi => ?_
  have := T_ge (i + 1)
  rw [Finset.mem_range] at hi
  rw [v, if_neg (fun h => by omega), mul_zero]

open scoped PowerSeries.WithPiTopology

lemma geo (c : ℚ) (i : ℕ) :
    Summable (fun a : ℕ => (c ^ (a + 1)) • (PowerSeries.X : ℚ⟦X⟧) ^ ((i + 1) * (a + 1))) ∧
    (∑' a : ℕ, (c ^ (a + 1)) • (PowerSeries.X : ℚ⟦X⟧) ^ ((i + 1) * (a + 1))) *
      (1 - PowerSeries.C c * PowerSeries.X ^ (i + 1)) = PowerSeries.C c * PowerSeries.X ^ (i + 1)
    := by
  have hs : Summable (fun a : ℕ => (c ^ (a + 1)) • (PowerSeries.X : ℚ⟦X⟧) ^ ((i + 1) * (a + 1))) :=
    Nat.Partition.summable_genFun_term (fun _ a => c ^ a) i
  refine ⟨hs, ?_⟩
  have h1 := hs.tsum_eq_zero_add
  have h2 : ∀ a : ℕ, (c ^ (a + 1 + 1)) • (PowerSeries.X : ℚ⟦X⟧) ^ ((i + 1) * (a + 1 + 1)) =
      (PowerSeries.C c * PowerSeries.X ^ (i + 1)) *
        ((c ^ (a + 1)) • (PowerSeries.X : ℚ⟦X⟧) ^ ((i + 1) * (a + 1))) := by
    intro a
    simp only [PowerSeries.smul_eq_C_mul, map_pow]
    ring
  simp only [h2] at h1
  rw [hs.tsum_mul_left] at h1
  simp only [zero_add, pow_one, mul_one, PowerSeries.smul_eq_C_mul] at h1 ⊢
  linear_combination h1

lemma factor_ps (q : ℚ) (hq : 0 < q) (i : ℕ) :
    1 + ∑' a : ℕ, wt q (i + 1) (a + 1) • (PowerSeries.X : ℚ⟦X⟧) ^ ((i + 1) * (a + 1)) =
      (1 - tt q ^ (i + 1)) ^ 2 * (UU q (i + 1))⁻¹ := by
  have hq0 := hq.ne'
  obtain ⟨s1, g1⟩ := geo (q ^ i) i
  obtain ⟨s2, g2⟩ := geo (q ^ (i + 2)) i
  have hq1 : q + 1 ≠ 0 := by positivity
  have e : ∀ a : ℕ, wt q (i + 1) (a + 1) • (PowerSeries.X : ℚ⟦X⟧) ^ ((i + 1) * (a + 1)) =
      PowerSeries.C ((q - 1) / (q + 1)) *
        (((q ^ (i + 2)) ^ (a + 1)) • (PowerSeries.X : ℚ⟦X⟧) ^ ((i + 1) * (a + 1)) -
         ((q ^ i) ^ (a + 1)) • (PowerSeries.X : ℚ⟦X⟧) ^ ((i + 1) * (a + 1))) := by
    intro a
    rw [← sub_smul, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul]
    congr 2
    rw [wt, if_neg (Nat.succ_ne_zero a), ph, Nat.add_sub_cancel]
    ring
  simp only [e]
  rw [(s2.sub s1).tsum_mul_left, s2.tsum_sub s1]
  have h0 : PowerSeries.constantCoeff (UU q (i + 1)) ≠ 0 := by rw [cc_UU]; exact one_ne_zero
  rw [PowerSeries.eq_mul_inv_iff_mul_eq h0, UU_eq q hq0]
  generalize (∑' a : ℕ, ((q ^ (i + 2)) ^ (a + 1)) •
    (PowerSeries.X : ℚ⟦X⟧) ^ ((i + 1) * (a + 1))) = S2 at *
  generalize (∑' a : ℕ, ((q ^ i) ^ (a + 1)) •
    (PowerSeries.X : ℚ⟦X⟧) ^ ((i + 1) * (a + 1))) = S1 at *
  have hr : PowerSeries.C ((q - 1) / (q + 1)) * (PowerSeries.C q ^ 2 - 1) =
      ((PowerSeries.C q - 1) ^ 2 : ℚ⟦X⟧) := by
    have : (q - 1) / (q + 1) * (q ^ 2 - 1) = (q - 1) ^ 2 := by field_simp; ring
    have := congrArg (PowerSeries.C (R := ℚ)) this
    simpa only [map_mul, map_sub, map_pow, map_one] using this
  rw [tt, mul_pow]
  simp only [map_pow] at *
  generalize PowerSeries.C ((q - 1) / (q + 1)) = r at *
  generalize PowerSeries.C q = Q at *
  linear_combination r * (1 - Q ^ i * PowerSeries.X ^ (i + 1)) * g2 -
    r * (1 - Q ^ (i + 2) * PowerSeries.X ^ (i + 1)) * g1 +
    Q ^ i * PowerSeries.X ^ (i + 1) * hr

lemma A_eval' (q : ℚ) (hq : 0 < q) (n : ℕ) (hn : 1 ≤ n) :
    (A n).eval q = ∑ i ∈ Finset.range n, (-1) ^ (i + 1) * v q n i := by
  rw [A_eval q hq]
  have h1 := (Nat.Partition.hasProd_genFun (wt q)).tendsto_prod_nat
  have h2 := ((PowerSeries.WithPiTopology.continuous_coeff ℚ n).tendsto _).comp h1
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop n] with N hN
  simp only [Function.comp, factor_ps q hq]
  exact (coeff_prodP q hq.ne' n N hn hN).symm

end ps

/-! ### The explicit formula and its coefficients -/

/-- indices that contribute -/
def S (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => T (i + 1) ≤ n ∧ (i + 1) ∣ n - T (i + 1)

def kk (n i : ℕ) : ℕ := (n - T (i + 1)) / (i + 1)

lemma S_eq {n i : ℕ} (h : i ∈ S n) : n = T (i + 1) + (i + 1) * kk n i := by
  rw [S, Finset.mem_filter] at h
  rw [kk, Nat.mul_div_cancel' h.2.2]
  omega

lemma mem_S {n i k : ℕ} (h : n = T (i + 1) + (i + 1) * k) : i ∈ S n ∧ kk n i = k := by
  have h1 := T_ge (i + 1)
  have h2 : n - T (i + 1) = (i + 1) * k := by omega
  have h3 : i < n := by omega
  constructor
  · rw [S, Finset.mem_filter, Finset.mem_range, h2]
    exact ⟨h3, by omega, Dvd.intro _ rfl⟩
  · rw [kk, h2, Nat.mul_div_cancel_left _ (Nat.succ_pos i)]

lemma T_lt {a b : ℕ} (h : a < b) : T a + b ≤ T b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [T]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · have := ih h; omega
    · exact le_rfl

lemma two_T (m : ℕ) : 2 * T m = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [T, mul_add, ih]; ring

lemma kk_lt {n i : ℕ} (h : i ∈ S n) : kk n i < n := by
  have h1 := S_eq h
  have h2 := T_ge (i + 1)
  have h3 : kk n i ≤ (i + 1) * kk n i := Nat.le_mul_of_pos_left _ (Nat.succ_pos i)
  omega

/-- the exponents of different contributions are at least two apart -/
lemma sep {n i i' : ℕ} (h : i ∈ S n) (h' : i' ∈ S n) (hlt : i < i') : kk n i' + 2 ≤ kk n i := by
  by_contra hcon
  have h1 := S_eq h
  have h2 := S_eq h'
  have h3 := T_lt (show i + 1 < i' + 1 by omega)
  have h4 : (i + 1) * kk n i ≤ (i + 1) * (kk n i' + 1) := Nat.mul_le_mul_left _ (by omega)
  have h5 : (i + 1) * kk n i' ≤ (i' + 1) * kk n i' := Nat.mul_le_mul_right _ (by omega)
  rw [mul_add] at h4
  omega

lemma A_formula (n : ℕ) (hn : 1 ≤ n) : A n =
    ∑ i ∈ S n, C ((-1 : ℚ) ^ (i + 1)) * ((1 - X) * (X ^ (n + kk n i) - X ^ (n - 1 - kk n i))) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0 : ℚ)).mono fun q hq => ?_
  rw [Set.mem_ofPred_eq, A_eval' q hq n hn, S, Finset.sum_filter, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [v]
  split_ifs
  · simp [kk]
  · simp

/-- contribution of an index to the coefficient of `q^j` -/
def cf (n k j : ℕ) : ℚ :=
  (if j = n + k then 1 else 0) - (if j = n + k + 1 then 1 else 0) -
    (if j + k + 1 = n then 1 else 0) + (if j + k = n then 1 else 0)

lemma A_coeff (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    (A n).coeff j = ∑ i ∈ S n, (-1 : ℚ) ^ (i + 1) * cf n (kk n i) j := by
  rw [A_formula n hn, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hk := kk_lt hi
  rw [coeff_C_mul]
  congr 1
  generalize kk n i = k at *
  have e : ((1 - X) * (X ^ (n + k) - X ^ (n - 1 - k)) : ℚ[X]) =
      X ^ (n + k) - X ^ (n + k + 1) - X ^ (n - 1 - k) + X ^ (n - 1 - k + 1) := by ring
  rw [e, coeff_add, coeff_sub, coeff_sub]
  simp only [coeff_X_pow, cf]
  have h1 : (j = n - 1 - k) = (j + k + 1 = n) := by apply propext; omega
  have h2 : (j = n - 1 - k + 1) = (j + k = n) := by apply propext; omega
  simp only [h1, h2]

lemma cf_near {n k j : ℕ} (h : cf n k j ≠ 0) :
    j = n + k ∨ j = n + k + 1 ∨ j + k + 1 = n ∨ j + k = n := by
  by_contra hcon
  push Not at hcon
  apply h
  simp [cf, hcon]

lemma off_mid (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : j ≠ n) :
    (A n).coeff j ∈ ({-1, 0, 1} : Set ℚ) := by
  rw [A_coeff n hn]
  by_cases h : ∃ i ∈ S n, cf n (kk n i) j ≠ 0
  · obtain ⟨i, hi, hc⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · have h1 : cf n (kk n i) j = 1 ∨ cf n (kk n i) j = -1 := by
        rcases cf_near hc with h | h | h | h
        · left; simp only [cf]
          rw [if_pos h, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
        · right; simp only [cf]
          rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega)]; norm_num
        · right; simp only [cf]
          rw [if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega)]; norm_num
        · left; simp only [cf]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]; norm_num
      rcases h1 with h1 | h1 <;> rcases neg_one_pow_eq_or ℚ (i + 1) with h2 | h2 <;>
        rw [h1, h2] <;> simp
    · intro i' hi' hne
      by_contra hc'
      have hc' := cf_near (right_ne_zero_of_mul hc')
      have hc := cf_near hc
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · have := sep hi' hi hl; omega
      · have := sep hi hi' hl; omega
  · push Not at h
    rw [Finset.sum_eq_zero fun i hi => by rw [h i hi, mul_zero]]
    simp

lemma mid_tri (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 2 * n = m * (m + 1)) :
    (A n).coeff n = 2 * (-1) ^ m := by
  rw [← two_T] at hm
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 :=
    ⟨m - 1, by cases m with
      | zero => simp [T] at hm; omega
      | succ m => simp⟩
  obtain ⟨hi, hk⟩ := mem_S (show n = T (i + 1) + (i + 1) * 0 by omega)
  rw [A_coeff n hn, Finset.sum_eq_single_of_mem i hi]
  · rw [hk]; simp [cf]; ring
  · intro i' hi' hne
    by_contra hc'
    have hc' := cf_near (right_ne_zero_of_mul hc')
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · have := sep hi' hi hl; omega
    · have := sep hi hi' hl; omega

lemma mid_not (n : ℕ) (hn : 1 ≤ n) (h : ¬ ∃ m : ℕ, 2 * n = m * (m + 1)) :
    (A n).coeff n = 0 := by
  rw [A_coeff n hn]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hk : kk n i ≠ 0 := by
    intro hk
    have := S_eq hi
    rw [hk, mul_zero, add_zero] at this
    exact h ⟨i + 1, by rw [← two_T, ← this]⟩
  have : cf n (kk n i) n = 0 := by
    simp only [cf]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
  rw [this, mul_zero]

lemma degree (n : ℕ) (hn : 1 ≤ n) : (A n).natDegree = 2 * n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [A_coeff n hn]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hk := kk_lt hi
    by_contra hc
    have := cf_near (right_ne_zero_of_mul hc)
    omega
  · apply le_natDegree_of_ne_zero
    obtain ⟨hi, hk⟩ := mem_S (show n = T (0 + 1) + (0 + 1) * (n - 1) by simp [T]; omega)
    rw [A_coeff n hn, Finset.sum_eq_single_of_mem 0 hi]
    · rw [hk]
      simp only [cf]
      rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
    · intro i' hi' hne
      by_contra hc
      have := cf_near (right_ne_zero_of_mul hc)
      have := sep hi hi' (Nat.pos_of_ne_zero hne)
      omega

lemma sgn (m : ℕ) : ((-1 : ℚ) ^ m = 1 ∧ Even m) ∨ ((-1 : ℚ) ^ m = -1 ∧ Odd m) := by
  rcases Nat.even_or_odd m with h | h
  · exact Or.inl ⟨h.neg_one_pow, h⟩
  · exact Or.inr ⟨h.neg_one_pow, h⟩

lemma good_iff (n : ℕ) (hn : 1 ≤ n) : (∀ i, (A n).coeff i ∈ ({-1, 0, 1, 2} : Set ℚ)) ↔
    ¬ ∃ m : ℕ, Odd m ∧ 2 * n = m * (m + 1) := by
  constructor
  · rintro h ⟨m, hm, he⟩
    have := h n
    rw [mid_tri n hn m he, hm.neg_one_pow] at this
    norm_num at this
  · intro h i
    by_cases hi : i = n
    · subst hi
      by_cases h' : ∃ m : ℕ, 2 * i = m * (m + 1)
      · obtain ⟨m, hm⟩ := h'
        rw [mid_tri i hn m hm]
        rcases sgn m with ⟨h1, -⟩ | ⟨-, h2⟩
        · rw [h1]; norm_num
        · exact absurd ⟨m, h2, hm⟩ h
      · rw [mid_not i hn h']; simp
    · have := off_mid n hn i hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
      tauto

lemma title_iff (n : ℕ) (hn : 1 ≤ n) : (∀ i, (A n).coeff i ∈ ({-1, 0, 1} : Set ℚ)) ↔
    ¬ ∃ m : ℕ, 2 * n = m * (m + 1) := by
  constructor
  · rintro h ⟨m, he⟩
    have := h n
    rw [mid_tri n hn m he] at this
    rcases sgn m with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at this <;> norm_num at this
  · intro h i
    by_cases hi : i = n
    · subst hi
      rw [mid_not i hn h]; simp
    · exact off_mid n hn i hi

end Q4B

theorem OMA.solution : type_of% @OMA.S_mo_354819_c2.main := by
  refine ⟨Q4B.factor_mul, fun n hn => ⟨Q4B.degree n hn, Q4B.off_mid n hn, Q4B.mid_tri n hn,
    Q4B.mid_not n hn, Q4B.good_iff n hn, Q4B.title_iff n hn⟩, ?_, fun N => ?_⟩
  · rw [Q4B.mid_tri 6 (by norm_num) 3 (by norm_num)]; norm_num
  · have h1 := Q4B.T_ge (2 * N + 1)
    have hn : 1 ≤ Q4B.T (2 * N + 1) := by omega
    refine ⟨Q4B.T (2 * N + 1), by omega, ?_⟩
    by_contra hcon
    push Not at hcon
    exact (Q4B.good_iff _ hn).1 hcon ⟨2 * N + 1, ⟨N, rfl⟩, Q4B.two_T _⟩
