import OMAStatements.S_oeis_a070057_c2
import Mathlib

/-!
* The recursion has the closed form `T(q + 2, n, i + 1) = C(i+q, q) C(n+q, q+1) - C(i+q, q+1) C(n+q, q)` (`T_closed`), which
  gives `K(q + 2, n) = C(n+q, q+1) ^ 2 - C(n+q, q+2) C(n+q, q)` (`K_closed`).
* So `a(P + 1, N) = -P + ∑ n, C(N, n) g(n)` with a polynomial `g` of degree at most `2 P` (`a_closed`, `g_pol`). It is a sum
  of multiples `c r` of the binomials `C(n, r)`, and it is enough to check this for `n = 0, ..., 2 P` (`Pol.eq`, `a_eq`).
* The series of `∑ n, C(N, n) C(n, r)` is `x ^ r / (1 - 2 x) ^ (r + 1)` (`b_series`), and the sum of these is the claim.
* For matrices with two columns the printed inequality is a relation between two rows, and the matrices are counted row by row
  (`card_chains`, `count_two`).
-/

open Finset

namespace OMA.S_oeis_a070057_c2

/-! ### The recursion in closed form -/

private lemma sum_choose_le (q m : ℕ) : ∑ k ∈ range (m + 1), (k + q).choose q = (m + q + 1).choose (q + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, show m + 1 + q + 1 = (m + q + 1) + 1 by ring, Nat.choose_succ_succ (m + q + 1),
      show m + 1 + q = m + q + 1 by ring, add_comm]

private lemma sum_choose_succ (q m : ℕ) :
    ∑ k ∈ range (m + 1), (k + q).choose (q + 1) = (m + q + 1).choose (q + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, show m + 1 + q + 1 = (m + q + 1) + 1 by ring, Nat.choose_succ_succ (m + q + 1),
      show m + 1 + q = m + q + 1 by ring, add_comm]

private lemma sum_Icc_one (f : ℕ → ℤ) (m : ℕ) : ∑ k ∈ Icc 1 m, f k = ∑ k ∈ range m, f (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

private lemma T_closed (q : ℕ) : ∀ n i, i + 1 ≤ n → (T (q + 2) n (i + 1) : ℤ) =
    (i + q).choose q * (n + q).choose (q + 1) - (i + q).choose (q + 1) * (n + q).choose q := by
  induction q with
  | zero =>
    intro n i h
    have h1 : ∀ j, ∑ k ∈ Icc 1 (i + 1), T 1 j k = 1 := fun j => by
      simp only [T]
      rw [sum_ite_eq' (Icc 1 (i + 1)) 1 fun _ => 1, if_pos (by simp)]
    rw [T]
    simp only [h1, sum_const, Nat.card_Icc]
    simp
    omega
  | succ q ih =>
    intro n i h
    have h1 : ∀ j ∈ Icc (i + 1) n, ((∑ k ∈ Icc 1 (i + 1), T (q + 1 + 1) j k : ℕ) : ℤ) =
        (i + q + 1).choose (q + 1) * (j + q).choose (q + 1) - (i + q + 1).choose (q + 2) * (j + q).choose q := by
      intro j hj
      have hj := (mem_Icc.mp hj).1
      rw [Nat.cast_sum, sum_Icc_one, sum_congr rfl fun k hk => ih j k (by have := mem_range.mp hk; omega),
        sum_sub_distrib, ← sum_mul, ← sum_mul]
      have e1 := sum_choose_le q i
      have e2 := sum_choose_succ q i
      zify at e1 e2
      rw [e1, e2]
    rw [T, Nat.cast_sum, sum_congr rfl h1]
    clear h1
    induction n, h using Nat.le_induction with
    | base =>
      rw [Icc_self, sum_singleton]
      have e1 := Nat.choose_succ_succ (i + 1 + q) (q + 1)
      have e2 := Nat.choose_succ_succ (i + 1 + q) q
      have e3 : i + q + 1 = i + 1 + q := by ring
      have e4 : i + (q + 1) = i + 1 + q := by ring
      have e5 : i + 1 + (q + 1) = i + 1 + q + 1 := by ring
      simp only [Nat.succ_eq_add_one] at e1 e2
      rw [e3, e4, e5, e1, e2]
      push_cast
      ring
    | succ n h ih' =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp), ih']
      have e1 := Nat.choose_succ_succ (n + 1 + q) (q + 1)
      have e2 := Nat.choose_succ_succ (n + 1 + q) q
      have e3 : i + q + 1 = i + (q + 1) := by ring
      have e4 : n + (q + 1) = n + 1 + q := by ring
      have e5 : n + 1 + (q + 1) = n + 1 + q + 1 := by ring
      simp only [Nat.succ_eq_add_one] at e1 e2
      rw [e3, e4, e5, e1, e2]
      push_cast
      ring

private def k (q n : ℕ) : ℤ :=
  ((n + q).choose (q + 1) : ℤ) ^ 2 - (n + q).choose (q + 2) * (n + q).choose q

private lemma K_closed (q n : ℕ) : (K (q + 2) n : ℤ) = k q n := by
  rcases n with _ | n
  · simp [K, k, Nat.choose_eq_zero_of_lt (show q < q + 2 by omega)]
  · rw [K, Nat.cast_sum, sum_Icc_one, sum_congr rfl fun i hi => T_closed q (n + 1) i (by have := mem_range.mp hi; omega),
      sum_sub_distrib, ← sum_mul, ← sum_mul]
    have e1 := sum_choose_le q n
    have e2 := sum_choose_succ q n
    zify at e1 e2
    rw [e1, e2, k, show n + 1 + q = n + q + 1 by ring]
    ring

private lemma K_one (n : ℕ) : K 1 (n + 1) = 1 := by
  simp only [K, T]
  rw [sum_ite_eq' (Icc 1 (n + 1)) 1 fun _ => 1, if_pos (by simp)]

private def g (P n : ℕ) : ℤ := (P + 1 : ℕ) + ∑ q ∈ range P, ((P + 1).choose (q + 2) : ℤ) * k q n

private lemma g_zero (P : ℕ) : g P 0 = P + 1 := by
  have h : ∀ q, k q 0 = 0 := fun q => by simp [k, Nat.choose_eq_zero_of_lt (show q < q + 2 by omega)]
  simp [g, h]

private lemma a_closed (P N : ℕ) : (a (P + 1) N : ℤ) = -P + ∑ n ∈ range (N + 1), (N.choose n : ℤ) * g P n := by
  have h1 : ∀ n ∈ range N, ((∑ p ∈ Icc 1 (P + 1), N.choose (n + 1) * (P + 1).choose p * K p (n + 1) : ℕ) : ℤ) =
      (N.choose (n + 1) : ℤ) * g P (n + 1) := by
    intro n _
    rw [Nat.cast_sum, sum_Icc_one, sum_range_succ', g, mul_add, mul_sum, add_comm]
    congr 1
    · simp [K_one]
    · refine sum_congr rfl fun q _ => ?_
      push_cast
      rw [show q + 1 + 1 = q + 2 by ring, K_closed]
      ring
  rw [a, Nat.cast_add, Nat.cast_sum, sum_Icc_one, sum_congr rfl h1, sum_range_succ', g_zero]
  simp
  ring

/-! ### The generating function of `∑ n, C(N, n) C(n, r)` -/

private def b (r N : ℕ) : ℤ := ∑ n ∈ range (N + 1), (N.choose n : ℤ) * n.choose r

private lemma b_succ (r N : ℕ) : b (r + 1) (N + 1) = 2 * b (r + 1) N + b r N := by
  have hb : b (r + 1) N = ∑ n ∈ range (N + 1), (N.choose (n + 1) : ℤ) * (n + 1).choose (r + 1) := by
    rw [b, sum_range_succ' _ N, sum_range_succ _ N]
    simp
  have h : b (r + 1) (N + 1) = ∑ n ∈ range (N + 1), (N.choose n : ℤ) * (n + 1).choose (r + 1) + b (r + 1) N := by
    rw [hb, b, sum_range_succ' _ (N + 1), ← sum_add_distrib]
    simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, add_zero]
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.choose_succ_succ N n]
    push_cast
    ring
  rw [h]
  simp only [b, Nat.choose_succ_succ _ r, Nat.succ_eq_add_one]
  push_cast
  simp only [mul_add, sum_add_distrib]
  ring

private lemma b_zero (N : ℕ) : b 0 N = 2 ^ N := by
  have := Nat.sum_range_choose N
  simp only [b, Nat.choose_zero_right, Nat.cast_one, mul_one]
  exact_mod_cast this

open PowerSeries in
private lemma b_series (r : ℕ) : (PowerSeries.mk (b r) : ℤ⟦X⟧) * (1 - 2 * X) ^ (r + 1) = X ^ r := by
  have h2 : (2 : ℤ⟦X⟧) = C 2 := by simp
  induction r with
  | zero =>
    ext n
    rw [zero_add, pow_one, mul_sub, mul_one, pow_zero, h2, mul_left_comm, map_sub, coeff_C_mul]
    rcases n with _ | n
    · simp [b_zero]
    · rw [coeff_succ_mul_X, coeff_mk, coeff_mk, b_zero, b_zero, coeff_one, if_neg (by omega)]
      ring
  | succ r ih =>
    have h : (PowerSeries.mk (b (r + 1)) : ℤ⟦X⟧) * (1 - 2 * X) = PowerSeries.mk (b r) * X := by
      ext n
      rw [mul_sub, mul_one, h2, mul_left_comm, map_sub, coeff_C_mul]
      rcases n with _ | n
      · simp [b]
      · rw [coeff_succ_mul_X, coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_mk, b_succ]
        ring
    rw [pow_succ' _ (r + 1), ← mul_assoc, h, mul_right_comm, ih, pow_succ]

/-! ### Polynomial sequences -/

/-- The sequence `f` is given by a polynomial of degree at most `d`. -/
private def Pol (d : ℕ) (f : ℕ → ℤ) : Prop := ∃ p : Polynomial ℚ, p.natDegree ≤ d ∧ ∀ n : ℕ, (f n : ℚ) = p.eval (n : ℚ)

private lemma Pol.mono {d e : ℕ} {f : ℕ → ℤ} (h : Pol d f) (hde : d ≤ e) : Pol e f :=
  h.imp fun _ hp => ⟨hp.1.trans hde, hp.2⟩

private lemma Pol.add {d : ℕ} {f f' : ℕ → ℤ} (h : Pol d f) (h' : Pol d f') : Pol d fun n => f n + f' n := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨p', h1', h2'⟩ := h'
  exact ⟨p + p', Polynomial.natDegree_add_le_of_degree_le h1 h1', fun n => by simp [h2, h2']⟩

private lemma Pol.mul {d e : ℕ} {f f' : ℕ → ℤ} (h : Pol d f) (h' : Pol e f') : Pol (d + e) fun n => f n * f' n := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨p', h1', h2'⟩ := h'
  exact ⟨p * p', Polynomial.natDegree_mul_le_of_le h1 h1', fun n => by simp [h2, h2']⟩

private lemma Pol.const (c : ℤ) (d : ℕ) : Pol d fun _ => c := ⟨Polynomial.C (c : ℚ), by simp, fun n => by simp⟩

private lemma Pol.sum {d : ℕ} (s : Finset ℕ) {f : ℕ → ℕ → ℤ} (h : ∀ i ∈ s, Pol d (f i)) :
    Pol d fun n => ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pol.const 0 d
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma Pol.choose (q r : ℕ) : Pol r fun n => ((n + q).choose r : ℤ) := by
  refine ⟨Polynomial.C (1 / r.factorial : ℚ) * (descPochhammer ℚ r).comp (Polynomial.X + Polynomial.C (q : ℚ)), ?_, ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_comp, descPochhammer_natDegree, Polynomial.natDegree_X_add_C, mul_one]
  · intro n
    have := Nat.cast_choose_eq_descPochhammer_div ℚ (n + q) r
    push_cast at this ⊢
    simp [this]
    ring

/-- Two polynomial sequences of degree at most `d` that agree at `0, ..., d` are equal. -/
private lemma Pol.eq {d : ℕ} {f f' : ℕ → ℤ} (h : Pol d f) (h' : Pol d f') (he : ∀ n ∈ range (d + 1), f n = f' n) :
    f = f' := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨p', h1', h2'⟩ := h'
  have hp : p = p' := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq' p p' ((range (d + 1)).map Nat.castEmbedding) ?_ ?_
    · intro x hx
      obtain ⟨n, hn, rfl⟩ := mem_map.mp hx
      change p.eval (n : ℚ) = p'.eval (n : ℚ)
      rw [← h2, ← h2', he n hn]
    · rw [card_map, card_range]
      omega
  funext n
  have := (h2 n).trans ((congrArg (Polynomial.eval (n : ℚ)) hp).trans (h2' n).symm)
  exact_mod_cast this

private lemma g_pol (P : ℕ) : Pol (2 * P) (g P) := by
  refine (Pol.const _ _).add (Pol.sum _ fun q hq => ?_)
  have hq := mem_range.mp hq
  refine ((Pol.const _ 0).mul (?_ : Pol (2 * q + 2) (k q))).mono (by omega)
  have h1 := ((Pol.choose q (q + 1)).mul (Pol.choose q (q + 1))).mono (show q + 1 + (q + 1) ≤ 2 * q + 2 by omega)
  have h2 := ((Pol.const (-1) 0).mul ((Pol.choose q (q + 2)).mul (Pol.choose q q))).mono
    (show 0 + (q + 2 + q) ≤ 2 * q + 2 by omega)
  convert h1.add h2 using 2
  simp only [k]
  ring

/-- If the numbers `c r` are the differences of `g P` at `0`, then the generating function of `a (P + 1)` follows. -/
private lemma a_eq (P : ℕ) (c : ℕ → ℤ)
    (hc : ∀ n ∈ range (2 * P + 1), g P n = ∑ r ∈ range (2 * P + 1), c r * (n.choose r : ℤ)) (N : ℕ) :
    (a (P + 1) N : ℤ) = -P + ∑ r ∈ range (2 * P + 1), c r * b r N := by
  have h : g P = fun n => ∑ r ∈ range (2 * P + 1), c r * (n.choose r : ℤ) :=
    (g_pol P).eq (Pol.sum _ fun r hr => by
      have h1 := ((Pol.const (c r) 0).mul (Pol.choose 0 r)).mono (show 0 + r ≤ 2 * P by have := mem_range.mp hr; omega)
      exact h1) hc
  rw [a_closed, h]
  congr 1
  simp only [b, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun n _ => by ring

open PowerSeries in
private lemma a_series (P : ℕ) (c : ℕ → ℤ)
    (hc : ∀ n ∈ range (2 * P + 1), g P n = ∑ r ∈ range (2 * P + 1), c r * (n.choose r : ℤ)) :
    (PowerSeries.mk fun N => if N = 0 then 0 else (a (P + 1) N : ℤ)) * ((1 - X) * (1 - 2 * X) ^ (2 * P + 1)) =
      -(1 - X) * (1 - 2 * X) ^ (2 * P + 1) - (P : ℤ⟦X⟧) * (1 - 2 * X) ^ (2 * P + 1) +
        (1 - X) * ∑ r ∈ range (2 * P + 1), (c r : ℤ⟦X⟧) * (X ^ r * (1 - 2 * X) ^ (2 * P - r)) := by
  have h1 : (PowerSeries.mk fun N => if N = 0 then 0 else (a (P + 1) N : ℤ)) =
      -1 - (P : ℤ⟦X⟧) * PowerSeries.mk (fun _ => 1) + ∑ r ∈ range (2 * P + 1), (c r : ℤ⟦X⟧) * PowerSeries.mk (b r) := by
    have hP : (P : ℤ⟦X⟧) = C (P : ℤ) := by simp
    have hcr : ∀ r, (c r : ℤ⟦X⟧) = C (c r) := fun r => by simp
    ext N
    simp only [hP, hcr, map_add, map_sub, map_neg, map_sum, coeff_C_mul, coeff_mk, coeff_one]
    have h0 : a (P + 1) 0 = 1 := by simp [a]
    have := a_eq P c hc N
    split_ifs with h
    · subst h
      rw [h0] at this
      push_cast at this
      linarith
    · linarith
  have h2 : (PowerSeries.mk (fun _ => 1) : ℤ⟦X⟧) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℤ
  have h3 : (∑ r ∈ range (2 * P + 1), (c r : ℤ⟦X⟧) * PowerSeries.mk (b r)) * (1 - 2 * X) ^ (2 * P + 1) =
      ∑ r ∈ range (2 * P + 1), (c r : ℤ⟦X⟧) * (X ^ r * (1 - 2 * X) ^ (2 * P - r)) := by
    rw [sum_mul]
    refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.mp hr
    rw [← b_series r, mul_assoc, mul_assoc, ← pow_add, show r + 1 + (2 * P - r) = 2 * P + 1 by omega]
  rw [h1]
  linear_combination -(P : ℤ⟦X⟧) * (1 - 2 * X) ^ (2 * P + 1) * h2 + (1 - X) * h3

/-! ### The matrices with the printed inequality -/

private abbrev Row := Fin 2 → Fin 2
/-- The printed inequality for two rows of length 2. -/
private def R (r s : Row) : Prop := max (r 1) (s 0) ≤ max (r 0) (s 1)
private instance (r s : Row) : Decidable (R r s) := by unfold R; infer_instance
/-- The number of lists of `n` rows with entries in `S`, where `R` holds for every row and all later rows. -/
private def chains : ℕ → (Row → Bool) → ℕ
  | 0, _ => 1
  | n + 1, S => ∑ t : Row, if S t then chains n (fun s => S s && decide (R t s)) else 0
private lemma card_chains (n : ℕ) (S : Row → Bool) :
    #{A : Fin n → Row | (∀ i, S (A i) = true) ∧ ∀ i j, i < j → R (A i) (A j)} = chains n S := by
  induction n generalizing S with
  | zero => simp [chains]
  | succ n ih =>
    rw [chains, Finset.card_filter, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rw [← ih, Finset.card_filter]
      refine Finset.sum_congr rfl fun A _ => if_congr ?_ rfl rfl
      simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, h, true_and, Fin.succ_lt_succ_iff,
        Fin.succ_pos, Bool.and_eq_true, decide_eq_true_eq, forall_true_left, Fin.not_lt_zero, false_implies,
        forall_and, and_assoc]
    · refine Finset.sum_eq_zero fun A _ => if_neg fun H => h ?_
      simpa using H.1 0

private lemma count_two (P : ℕ) : count P 2 = chains P (fun _ => true) := by
  rw [← card_chains, count, Fintype.card_subtype]
  congr 1
  ext A
  simp only [mem_filter, mem_univ, true_and, implies_true]
  constructor
  · intro h i j hij
    exact h i j 0 1 hij (by decide)
  · intro h i j k l hij hkl
    have hk : k = 0 := by omega
    have hl : l = 1 := by omega
    subst hk hl
    exact h i j hij

end OMA.S_oeis_a070057_c2

open OMA.S_oeis_a070057_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a070057_c2.main := by
  have h2 : (List.range 8).map (fun N => a 9 (N + 1)) =
      [512, 7935, 77950, 597725, 3887592, 22418665, 117789230, 574209267] := by
    have h : ∀ N, a 9 N = ((-8 + ∑ n ∈ range (N + 1), (N.choose n : ℤ) * g 8 n : ℤ)).toNat := fun N => by
      have := a_closed 8 N
      push_cast at this
      rw [← this, Int.toNat_natCast]
    simp only [h]
    decide +kernel
  have hc : count 9 2 = 9728 := (count_two 9).trans (by decide +kernel)
  have ha : a 9 2 = 7935 := by simpa using congrArg (fun L : List ℕ => L.getD 1 0) h2
  have h1 : (PowerSeries.mk fun N => if N = 0 then 0 else (a 9 N : ℤ)) * denominator = numerator := by
    unfold denominator numerator
    rw [a_series 8 (fun r => [9, 502, 5899, 36468, 148205, 434462, 965229, 1671568, 2291947, 2504843, 2180198, 1498497, 798820, 319891, 90948, 16445, 1430].getD r 0) (by decide +kernel)]
    simp only [sum_range_succ, sum_range_zero]
    norm_num
    ring
  refine ⟨h1, h2, hc, by rw [hc, ha]; norm_num, fun h => ?_⟩
  have hd : denominator ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    simp [denominator] at this
  have h3 := congrArg (PowerSeries.coeff 2) (mul_right_cancel₀ hd (h.trans h1.symm))
  simp only [PowerSeries.coeff_mk, hc, ha] at h3
  norm_num at h3
