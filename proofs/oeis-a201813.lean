import OMAStatements.S_oeis_a201813

namespace OMA.S_oeis_a201813

open PowerSeries

section ZeroSum

open PowerSeries

/-! ### Weighted chains -/

/-! ### Classes: zero, positive, negative -/

/-- The class of an integer: 0 for zero, 1 for positive, 2 for negative. -/
def cls (v : ℤ) : Fin 3 := if v = 0 then 0 else if 0 < v then 1 else 2

lemma cls_eq_zero (v : ℤ) : cls v = 0 ↔ v = 0 := by
  unfold cls
  split_ifs <;> simp_all

lemma cls_eq_one (v : ℤ) : cls v = 1 ↔ 0 < v := by
  unfold cls
  split_ifs with h1 h2 <;> simp_all

lemma cls_eq_two (v : ℤ) : cls v = 2 ↔ v < 0 := by
  unfold cls
  split_ifs with h1 h2 <;> simp_all <;> omega

/-! ### Counts as coefficients -/

lemma card_coeff {ι : Type*} [Fintype ι] (S : Finset (ι → ℤ)) (w : ℤ → ℕ) (m : ℕ) :
    ((S.filter (fun x => ∑ i, w (x i) = m)).card : ℤ) =
      coeff m (∑ x ∈ S, ∏ i, (X : ℤ⟦X⟧) ^ w (x i)) := by
  rw [Finset.card_filter, map_sum]
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.prod_pow_eq_pow_sum, coeff_X_pow]
  exact if_congr eq_comm rfl rfl

lemma zsum_iff {K n : ℕ} (x : Fin K → ℤ) (hx : ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n) :
    ∑ i, x i = 0 ↔ ∑ i, (x i + n).toNat = K * n := by
  have h : ((∑ i, (x i + n).toNat : ℕ) : ℤ) = ∑ i, x i + K * n := by
    push_cast
    rw [Finset.sum_congr rfl (fun i _ => Int.toNat_of_nonneg (by linarith [(hx i).1])),
      Finset.sum_add_distrib]
    simp
  omega

/-- The generating polynomial of 0..n-1. -/
noncomputable def Pn (n : ℕ) : ℤ⟦X⟧ := ∑ j ∈ Finset.range n, X ^ j

/-- The generating functions of the entries of each class in -n..n, shifted by n. -/
noncomputable def Gn (n : ℕ) : Fin 3 → ℤ⟦X⟧ := ![X ^ n, X ^ (n + 1) * Pn n, Pn n]

lemma Gn_zero (n : ℕ) :
    Gn n 0 = ∑ u ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun u => cls u = 0), X ^ (u + n).toNat := by
  have hs : (Finset.Icc (-(n : ℤ)) n).filter (fun u => cls u = 0) = {0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, cls_eq_zero]
    omega
  rw [hs, Finset.sum_singleton]
  simp [Gn]

lemma Gn_one (n : ℕ) :
    Gn n 1 = ∑ u ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun u => cls u = 1), X ^ (u + n).toNat := by
  have hs : (Finset.Icc (-(n : ℤ)) n).filter (fun u => cls u = 1) = Finset.Icc 1 (n : ℤ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, cls_eq_one]
    omega
  rw [hs]
  show X ^ (n + 1) * Pn n = _
  rw [Pn, Finset.mul_sum]
  apply Finset.sum_nbij' (fun j : ℕ => (j : ℤ) + 1) (fun u : ℤ => (u - 1).toNat)
  all_goals intro i h; simp only [Finset.mem_Icc,Finset.mem_range,← pow_add] at *
  all_goals first | omega | (congr 1;omega)

lemma Gn_two (n : ℕ) :
    Gn n 2 = ∑ u ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun u => cls u = 2), X ^ (u + n).toNat := by
  have hs : (Finset.Icc (-(n : ℤ)) n).filter (fun u => cls u = 2) =
      Finset.Icc (-(n : ℤ)) (-1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, cls_eq_two]
    omega
  rw [hs]
  show Pn n = _
  rw [Pn]
  apply Finset.sum_nbij' (fun j : ℕ => (j : ℤ) - n) (fun u : ℤ => (u + n).toNat)
  all_goals intro i h; simp only [Finset.mem_Icc,Finset.mem_range] at *
  all_goals first | omega | (congr 1;omega)

lemma Gn_eq (n : ℕ) (c : Fin 3) :
    Gn n c = ∑ u ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun u => cls u = c), X ^ (u + n).toNat := by
  fin_cases c
  exacts [Gn_zero n, Gn_one n, Gn_two n]

/-! ### The coefficients -/

/-- The coefficient for p positive and q negative entries (and any number of zeros). -/
noncomputable def Mc (p q n : ℕ) : ℤ :=
  if p ≤ q * n then coeff (q * n - p) (Pn n ^ (p + q)) else 0

lemma coeff_mono (p q z K n : ℕ) (hK : p + q + z = K) :
    coeff (K * n) (Gn n 1 ^ p * Gn n 2 ^ q * Gn n 0 ^ z) = Mc p q n := by
  have e : Gn n 1 ^ p * Gn n 2 ^ q * Gn n 0 ^ z =
      X ^ ((n * p + n * z) + p) * Pn n ^ (p + q) := by
    show (X ^ (n + 1) * Pn n) ^ p * Pn n ^ q * (X ^ n) ^ z = _
    ring
  rw [e, coeff_X_pow_mul', Mc, ← hK, show (p + q + z) * n = (n * p + n * z) + q * n by ring]
  simp only [Nat.add_le_add_iff_left, Nat.add_sub_add_left]

lemma coeff_Pn_pow (d n S : ℕ) :
    coeff S (Pn n ^ (d + 1)) = ∑ t ∈ Finset.range (d + 1 + 1), (-1) ^ t * ((d + 1).choose t : ℤ) *
      (if t * n ≤ S then ((d + (S - t * n)).choose d : ℤ) else 0) := by
  have hP : (1 - X) * Pn n = 1 - X ^ n := by
    unfold Pn
    exact mul_neg_geom_sum X n
  have hG := mk_add_choose_mul_one_sub_pow_eq_one ℤ d
  have key : Pn n ^ (d + 1) =
      (mk fun k => ((d + k).choose d : ℤ)) * (1 - X ^ n) ^ (d + 1) := by
    rw [← hP, mul_pow, ← mul_assoc, hG, one_mul]
  have hb : (1 - X ^ n : ℤ⟦X⟧) ^ (d + 1) =
      ∑ t ∈ Finset.range (d + 1 + 1), C ((-1) ^ t * ((d + 1).choose t : ℤ)) * X ^ (t * n) := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm n t, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    ring
  rw [key, hb, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [show (mk fun k => ((d + k).choose d : ℤ)) * (C ((-1) ^ t * ((d + 1).choose t : ℤ)) *
      X ^ (t * n)) = C ((-1) ^ t * ((d + 1).choose t : ℤ)) *
        (X ^ (t * n) * mk fun k => ((d + k).choose d : ℤ)) by ring,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk]

lemma choose_mul_factorial (N : ℕ) : ∀ k : ℕ,
    (N.choose k : ℚ) * k.factorial = ∏ i ∈ Finset.range k, ((N : ℚ) - i)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.prod_range_succ, ← choose_mul_factorial N k, Nat.factorial_succ]
    rcases Nat.lt_or_ge N k with hk | hk
    · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · have h := Nat.choose_succ_right_eq N k
      have h' : (N.choose (k + 1) : ℚ) * (k + 1) = (N.choose k : ℚ) * ((N : ℚ) - k) := by
        rw [← Nat.cast_sub hk]
        exact_mod_cast h
      push_cast
      linear_combination (k.factorial : ℚ) * h'

lemma choose_div (N k : ℕ) :
    (N.choose k : ℚ) = (∏ i ∈ Finset.range k, ((N : ℚ) - i)) / k.factorial := by
  rw [eq_div_iff (by positivity), choose_mul_factorial]

lemma Mc_zero_zero (n : ℕ) : Mc 0 0 n = 1 := by
  unfold Mc
  simp

/-! ### Conditions on the whole class pattern -/

/-- The number of entries of class c in a class pattern. -/
def ncls {K : ℕ} (σ : Fin K → Fin 3) (c : Fin 3) : ℕ := (Finset.univ.filter (fun i => σ i = c)).card

lemma ncls_sum {K : ℕ} (σ : Fin K → Fin 3) : ncls σ 1 + ncls σ 2 + ncls σ 0 = K := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin K)))
    (t := (Finset.univ : Finset (Fin 3))) (f := σ) (fun _ _ => Finset.mem_univ _)
  rw [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin] at h
  unfold ncls
  omega

lemma prod_cls {K : ℕ} {M : Type*} [CommMonoid M] (G : Fin 3 → M) (σ : Fin K → Fin 3) :
    ∏ i, G (σ i) = G 1 ^ ncls σ 1 * G 2 ^ ncls σ 2 * G 0 ^ ncls σ 0 := by
  rw [← Finset.prod_fiberwise Finset.univ σ (fun i => G (σ i)), Fin.prod_univ_three]
  have h : ∀ c : Fin 3, ∏ i ∈ Finset.univ.filter (fun i => σ i = c), G (σ i) = G c ^ ncls σ c := by
    intro c
    rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.prod_const]
    rfl
  rw [h 0, h 1, h 2]
  ac_rfl

/-- The number of class patterns of length K with p entries of class 1 and q of class 2. -/
theorem count_pattern (K n : ℕ) (P : (Fin K → Fin 3) → Prop) [DecidablePred P] :
    ((((Fintype.piFinset fun _ : Fin K => Finset.Icc (-(n : ℤ)) n).filter
      (fun x => P (fun i => cls (x i)))).filter
        (fun x => ∑ i, (x i + (n : ℤ)).toNat = K * n)).card : ℤ) =
      ∑ σ ∈ Finset.univ.filter P, Mc (ncls σ 1) (ncls σ 2) n := by
  rw [card_coeff _ (fun u : ℤ => (u + n).toNat)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin K → ℤ => fun i => cls (x i))
    (t := Finset.univ.filter P) (fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩)]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hset : ((Fintype.piFinset fun _ : Fin K => Finset.Icc (-(n : ℤ)) n).filter
      (fun x => P (fun i => cls (x i)))).filter (fun x => (fun i => cls (x i)) = σ) =
      Fintype.piFinset fun i => (Finset.Icc (-(n : ℤ)) n).filter (fun u => cls u = σ i) := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, funext_iff]
    constructor
    · rintro ⟨⟨hx, _⟩, hσ⟩ i
      exact ⟨hx i, hσ i⟩
    · intro h
      have hσ : (fun i => cls (x i)) = σ := funext fun i => (h i).2
      refine ⟨⟨fun i => (h i).1, ?_⟩, fun i => (h i).2⟩
      rw [hσ]
      simp_all
  rw [hset, ← Finset.prod_univ_sum
    (fun i => (Finset.Icc (-(n : ℤ)) n).filter (fun u => cls u = σ i))
    (fun _ v => (X : ℤ⟦X⟧) ^ (v + n).toNat)]
  simp only [← Gn_eq]
  rw [prod_cls, coeff_mono _ _ _ K n (ncls_sum σ)]

end ZeroSum

/-- Balanced class patterns: as many positive entries (class 1) as negative ones (class 2). -/
def bal (σ : Fin 5 → Fin 3) : Prop := ncls σ 1 = ncls σ 2

instance : DecidablePred bal := fun σ => by unfold bal; infer_instance

/-- The count through the balanced class patterns. -/
theorem a_pattern (n : ℕ) :
    (a n : ℤ) = ∑ σ ∈ Finset.univ.filter bal, Mc (ncls σ 1) (ncls σ 2) n := by
  rw [← count_pattern 5 n bal]
  unfold a arrays
  congr 2
  ext x
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  have hb : (Finset.univ.filter (fun i => 0 < x i)).card =
      (Finset.univ.filter (fun i => x i < 0)).card ↔ bal (fun i => cls (x i)) := by
    unfold bal ncls
    simp only [cls_eq_one, cls_eq_two]
  constructor
  · rintro ⟨hx, hs, hc⟩
    exact ⟨⟨hx, hb.1 hc⟩, (zsum_iff x hx).1 hs⟩
  · rintro ⟨⟨hx, hc⟩, hs⟩
    exact ⟨hx, (zsum_iff x hx).2 hs, hb.2 hc⟩

/-- Grouped by the number p of positive entries (at most half of them). -/
theorem a_group (n : ℕ) :
    (a n : ℤ) = ∑ p ∈ Finset.range 3,
      (((Finset.univ.filter bal).filter (fun σ => ncls σ 1 = p)).card : ℤ) * Mc p p n := by
  rw [a_pattern, ← Finset.sum_fiberwise_of_maps_to (g := fun σ => ncls σ 1)
    (t := Finset.range 3) (fun σ hσ => by
      simp only [Finset.mem_filter, bal] at hσ
      have := ncls_sum σ
      rw [Finset.mem_range]
      omega)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_congr rfl (fun σ hσ => by
    simp only [Finset.mem_filter, bal] at hσ
    rw [← hσ.1.2, hσ.2]), Finset.sum_const, nsmul_eq_mul]

lemma cnt0 : ((Finset.univ.filter bal).filter (fun σ => ncls σ 1 = 0)).card = 1 := by decide +kernel
lemma cnt1 : ((Finset.univ.filter bal).filter (fun σ => ncls σ 1 = 1)).card = 20 := by decide +kernel
lemma cnt2 : ((Finset.univ.filter bal).filter (fun σ => ncls σ 1 = 2)).card = 30 := by decide +kernel

theorem poly (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = 20 * (n : ℚ) ^ 3 + 30 * (n : ℚ) + 1 := by
  have h := a_group n
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cnt0, cnt1, cnt2] at h
  rw [Mc_zero_zero] at h
  have hq : (a n : ℚ) = ((a n : ℤ) : ℚ) := by norm_cast
  rw [hq, h]
  push_cast
  rcases n with _ | _ | n
  · omega
  · norm_num [Mc,Pn]
  · have c1 : Mc 1 1 (n+2) = (n+2 : ℕ) := by
      rw [Mc, if_pos (by omega), coeff_Pn_pow]
      simp (disch := omega) [Finset.sum_range_succ]
      split_ifs <;> omega
    have c2 : Mc 2 2 (n+2) = (((2*n+5).choose 3 : ℕ) : ℤ) - 4 * ((n+3).choose 3 : ℤ) := by
      rw [Mc,if_pos (by omega),show 2+2=3+1 by rfl,coeff_Pn_pow]
      simp (disch := omega) [Finset.sum_range_succ,
        show 3+(2*(n+2)-2) = 2*n+5 by omega,show 3+(2*(n+2)-2-(n+2))=n+3 by omega]
      split_ifs <;> omega
    rw [c1,c2]
    push_cast
    rw [choose_div,choose_div]
    simp only [Finset.prod_range_succ,Finset.prod_range_zero,Nat.factorial]
    push_cast
    ring

theorem small : a 1 = 51 ∧ a 2 = 221 ∧ a 3 = 631 ∧ a 4 = 1401 := by
  have h := poly
  generalize a = f at h ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> rw [← Nat.cast_inj (R:=ℚ),h _ (by decide)] <;> norm_num

theorem recurrence (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  obtain ⟨q,rfl⟩ : ∃ q, n=q+5 := ⟨n-5,by omega⟩
  apply Int.cast_injective (α := ℚ)
  simp (disch := omega) [poly]
  ring

set_option maxHeartbeats 1200000 in
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 4 =
    X * (51 + 17 * X + 53 * X ^ 2 - X ^ 3) := by
  obtain ⟨v1,v2,v3,v4⟩ := small
  ext (_|_|_|_|_|m) <;>
    simp [v1,v2,v3,v4,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,
      coeff_succ_mul_X,coeff_mul_C,coeff_X,-eq_intCast,← map_ofNat (C : ℤ →+* _)]
  have h := recurrence (m+5) (by omega)
  simp only [Nat.reduceSubDiff] at h
  linear_combination h

end OMA.S_oeis_a201813

theorem OMA.solution : type_of% @OMA.S_oeis_a201813.main :=
  ⟨OMA.S_oeis_a201813.gf, OMA.S_oeis_a201813.recurrence⟩
