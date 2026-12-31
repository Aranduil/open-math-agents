import OMAStatements.S_g_learn_two_halfspaces_distribution_free
import Mathlib

-- Reduction g-learn-two-halfspaces-distribution-free.R1 of Distribution-free improper learning of two unrestricted halfspaces
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_g_learn_two_halfspaces_distribution_free_R1

open OMA.S_g_learn_two_halfspaces_distribution_free
open Finset

/-
Take r^9 rows. A test accepts every positive and removes some active
negatives. F proposes r bits (truncate or zero-pad) and G evaluates them.
The input includes a mask of length r^9, so F can recover r.

The first task asks for one randomized test on a restricted finite list.
Every interval with at least r^3 active negatives has all three negative
sign patterns and resists strict separation by sums of products of shifted
affine scores. Only r^3 rejections are needed, anywhere in the active set.

The second task handles a short list of active negatives or one separable
interval. For the latter, enumerate the intervals and look for a separator
in the space of degree-two monomials. There is no need to factor it.

The third task concerns arbitrary polynomial-time bit functions. Split
the coins into trial seeds and spare bits. At each round try both routines
on all seeds and verify the proposed tests on the rows. Output a circuit
computing the conjunction. No accuracy guarantee is part of this task.
-/

def H1 : Prop :=
  ∃ (F G : Word → Word) (A b K d : ℕ), FP F ∧ FP G ∧
    ∀ (n B r : ℕ), 1 ≤ n → 4 ≤ r → polyBound K d (n+B) ≤ r →
    ∀ (f : Cube n → Bool) (xs : Fin (r^9) → Cube n) (mask : Cube (r^9)),
      let N := univ.filter (fun i => f (xs i) = false ∧ mask i = true)
      let side := fun (w : Fin n → ℤ) (a : ℤ) i => a ≤ ∑ j, if xs i j then w j else 0
      let W := (Fin n → ℤ) × ℤ
      let S := fun (p : W) i => 2 * ((∑ j, if xs i j then p.1 j else 0) - p.2) + 1
      let Q := fun (L : List (W × W)) i => (L.map fun q => S q.1 i * S q.2 i).sum
      r^6 ≤ N.card →
      (∃ (w v : Fin n → ℤ) (a z : ℤ),
        (vector encInt w ++ vector encInt v ++ encInt a ++ encInt z).length ≤ B ∧
        (∀ i, f (xs i) = true ↔ side w a i ∧ side v z i) ∧
        ∀ l h : Fin (r^9),
          let I := N.filter (fun i => l ≤ i ∧ i ≤ h)
          r^3 ≤ I.card →
          (∃ i ∈ I, ¬ side w a i ∧ ¬ side v z i) ∧
          (∃ i ∈ I, side w a i ∧ ¬ side v z i) ∧
          (∃ i ∈ I, ¬ side w a i ∧ side v z i) ∧
          ¬ ∃ L, (∀ i, f (xs i) = true → 0 < Q L i) ∧ (∀ i ∈ I, Q L i < 0)) →
      avg (polyBound A b r) (fun y =>
        let s := F (tuple [trainingInput (tuple [unary n, unary B]) f xs,
          List.ofFn mask, List.ofFn y])
        let u : Cube r := fun i => s[i.val]?.getD false
        let g := fun x : Cube n => (G (tuple [List.ofFn u, List.ofFn x])).head?.getD false
        indicator ((∀ i, f (xs i) = true → g (xs i) = true) ∧
          (N.filter (fun i => g (xs i) = true)).card + r^3 ≤ N.card)) ≥ 1/2

def H2 : Prop :=
  ∃ (F G : Word → Word) (K d : ℕ), FP F ∧ FP G ∧
    ∀ (n B r : ℕ), 1 ≤ n → 4 ≤ r → polyBound K d (n+B) ≤ r →
    ∀ (f : Cube n → Bool) (xs : Fin (r^9) → Cube n) (mask : Cube (r^9)),
      let N := univ.filter (fun i => f (xs i) = false ∧ mask i = true)
      let W := (Fin n → ℤ) × ℤ
      let S := fun (p : W) i => 2 * ((∑ j, if xs i j then p.1 j else 0) - p.2) + 1
      let Q := fun (L : List (W × W)) i => (L.map fun q => S q.1 i * S q.2 i).sum
      (N.card < r^6 ∨ ∃ l h : Fin (r^9),
        let I := N.filter (fun i => l ≤ i ∧ i ≤ h)
        r^3 ≤ I.card ∧ ∃ L,
          (∀ i, f (xs i) = true → 0 < Q L i) ∧ (∀ i ∈ I, Q L i < 0)) →
      ∀ y : Word,
        let s := F (tuple [trainingInput (tuple [unary n, unary B]) f xs, List.ofFn mask, y])
        let u : Cube r := fun i => s[i.val]?.getD false
        let g := fun x : Cube n => (G (tuple [List.ofFn u, List.ofFn x])).head?.getD false
        (∀ i, f (xs i) = true → g (xs i) = true) ∧
        (N.Nonempty → (N.filter (fun i => g (xs i) = true)).card < N.card) ∧
        (r^6 ≤ N.card → (N.filter (fun i => g (xs i) = true)).card + r^3 ≤ N.card)

def H3 : Prop :=
  ∀ (F G : Bool → Word → Word) (A b : ℕ), (∀ k, FP (F k)) → (∀ k, FP (G k)) →
    ∃ L : Sampler, fastSampler L ∧
    ∀ (n B r : ℕ) (e : ℚ), 1 ≤ n → 4 ≤ r →
    ∀ (f : Cube n → Bool) (xs : Fin (r^9) → Cube n),
      let input := trainingInput (tuple [unary n, unary B, encRat e]) f xs
      let g := fun (v : Bool × Cube r) (x : Cube n) =>
        (G v.1 (tuple [List.ofFn v.2, List.ofFn x])).head?.getD false
      ∃ (d : ℕ) (split : Cube (randLen L input) ≃
          (Fin (r^9+4) → Cube (polyBound A b r)) × Cube d),
      ∀ coins, ∃ (c : ℕ → Bool × Cube r) (h : BC),
        h.valid ∧ h.inputs = n ∧ h.outputs.length = 1 ∧
        h.code = L.sample input (List.ofFn coins) ∧
        (∀ x : Cube n, prediction h x = true ↔ ∀ j ∈ range (2*r^6), g (c j) x = true) ∧
        ∀ t < 2*r^6,
          let mask := fun i => decide (∀ j ∈ range t, g (c j) (xs i) = true)
          let N := univ.filter (fun i => f (xs i) = false ∧ mask i = true)
          let ok := fun v =>
            (∀ i, f (xs i) = true → g v (xs i) = true) ∧
            (N.Nonempty → (N.filter (fun i => g v (xs i) = true)).card < N.card) ∧
            (r^6 ≤ N.card → (N.filter (fun i => g v (xs i) = true)).card + r^3 ≤ N.card)
          ∀ k j, (let s := F k (tuple [trainingInput (tuple [unary n, unary B]) f xs,
              List.ofFn mask, List.ofFn ((split coins).1 j)])
            ok (k, fun i => s[i.val]?.getD false)) → ok (c t)

lemma mass {n : ℕ} (D : Cube n → ℝ) (hd : distribution D) (m : ℕ) :
    (∑ xs : Fin m → Cube n, ∏ i, D (xs i)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : Cube n) => D x)]
  simp [hd.2]

lemma hit_mass {n : ℕ} (D : Cube n → ℝ) (hd : distribution D)
    (f h : Cube n → Bool) (m : ℕ) :
    (∑ xs : Fin m → Cube n, (∏ i, D (xs i)) *
      indicator (∀ i, h (xs i) = f (xs i))) =
    (1 - ∑ x, D x * indicator (h x ≠ f x)) ^ m := by
  classical
  have he : (∑ x, if h x = f x then D x else 0) =
      1 - ∑ x, D x * indicator (h x ≠ f x) := by
    rw [← hd.2, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases e : h x = f x <;> simp [e, indicator]
  rw [← he]
  have H := Fintype.prod_sum (fun (_ : Fin m) (x : Cube n) =>
    if h x = f x then D x else 0)
  rw [prod_const, card_univ, Fintype.card_fin] at H
  rw [H]
  apply sum_congr rfl
  intro xs _
  rw [prod_ite_zero]
  simp [indicator, mul_ite]

lemma err_floor {n : ℕ} (D : Cube n → ℝ) (hd : distribution D)
    (f h : Cube n → Bool) :
    0 ≤ 1 - ∑ x, D x * indicator (h x ≠ f x) := by
  have H := hit_mass D hd f h 1
  rw [pow_one] at H
  rw [← H]
  exact sum_nonneg fun xs _ => mul_nonneg
    (prod_nonneg fun i _ => hd.1 _) (by unfold indicator; split <;> norm_num)

lemma ind_true {P : Prop} (h : P) : indicator P = 1 := by
  simp [indicator, h]

-- A single table of m+4 trials works for every one of the 2^m masks
-- except with probability at most 1/16, even when masks are adaptive.
lemma prob_seeds {s m b d : ℕ} (p : Cube m → Cube s → Prop)
    (hp : ∀ a, 1 / 2 ≤ avg s (fun y => indicator (p a y)))
    (E : Cube b ≃ (Fin (m+4) → Cube s) × Cube d) :
    15 / 16 ≤ avg b (fun z => indicator (∀ a, ∃ j, p a ((E z).1 j))) := by
  classical
  let fail := fun (a : Cube m) (y : Cube s) => indicator (¬p a y)
  have f0 (a) (y) : 0 ≤ fail a y := by simp only [fail, indicator]; split <;> norm_num
  have hsum (a : Cube m) : ∑ y, fail a y ≤ (2 : ℝ)^s / 2 := by
    have h : (∑ y, fail a y) + ∑ y, indicator (p a y) = (2 : ℝ)^s := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _y : Cube s, (1 : ℝ) := by
          apply sum_congr rfl
          intro y _
          by_cases e : p a y <;> simp [e, fail, indicator]
        _ = _ := by simp [Cube]
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 2^s)).mp (hp a)
    linarith
  let miss := fun (z : Cube b) (a : Cube m) => ∏ j, fail a ((E z).1 j)
  have hcard : (2 : ℝ)^b = ((2 : ℝ)^s)^(m+4) * 2^d := by
    have hc := Fintype.card_congr E
    simp [Cube] at hc
    exact_mod_cast hc
  have hmiss (a) : ∑ z, miss z a ≤ ((2 : ℝ)^s / 2)^(m+4) * 2^d := by
    let W := fun v : (Fin (m+4) → Cube s) × Cube d => ∏ j, fail a (v.1 j)
    have prodEq := Fintype.prod_sum (fun (_ : Fin (m+4)) (y : Cube s) => fail a y)
    rw [prod_const, card_univ, Fintype.card_fin] at prodEq
    change (∑ z, W (E z)) ≤ _
    rw [Equiv.sum_comp E W, Fintype.sum_prod_type]
    simp only [W, sum_const, card_univ, Fintype.card_pi_const, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_sum, ← prodEq, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg fun y _ => f0 a y) (hsum a) _) (by positivity)
  have total : (∑ z, ∑ a, miss z a) ≤ (2 : ℝ)^b / 16 := by
    rw [sum_comm]
    refine (sum_le_sum (fun a _ => hmiss a)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
    simp only [Cube, Fintype.card_pi_const, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_pow, pow_add (2 : ℝ) m 4]
    field_simp
    norm_num
  unfold avg
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ∑ z, (1 - ∑ a, miss z a) := by
      rw [sum_sub_distrib]
      have one : (∑ _z : Cube b, (1 : ℝ)) = 2^b := by simp [Cube]
      rw [one]
      linarith
    _ ≤ _ := by
      apply sum_le_sum
      intro z _
      have pos (a) : 0 ≤ miss z a := prod_nonneg fun j _ => f0 _ _
      by_cases h : ∀ a, ∃ j, p a ((E z).1 j)
      · rw [ind_true h]
        exact sub_le_self _ (sum_nonneg fun a _ => pos a)
      · have h' := h
        push Not at h'
        obtain ⟨a,ha⟩ := h'
        have one : miss z a = 1 := prod_eq_one fun j _ => ind_true (ha j)
        have t := one.ge.trans (single_le_sum (fun i _ => pos i) (mem_univ a))
        simpa [indicator, h] using sub_nonpos.mpr t

lemma compare_avg {k : ℕ} (P : Cube k → Prop) (v : ℝ)
    (hv : 0 ≤ v) (hp : 15/16 ≤ avg k (fun u => indicator (P u)))
    (Q : Cube k → Prop) (h : ∀ u, P u → 1 - v ≤ indicator (Q u)) :
    15/16 - v ≤ avg k (fun u => indicator (Q u)) := by
  have ha : (∑ u, (indicator (P u) - v)) ≤ ∑ u, indicator (Q u) := by
    apply sum_le_sum
    intro u _
    by_cases e : P u
    · rw [ind_true e]
      exact h u e
    · simp only [indicator, if_neg e]
      split <;> linarith
  rw [sum_sub_distrib] at ha
  have hc : (∑ _u : Cube k, v) = v * 2^k := by simp [Cube, mul_comm]
  rw [hc] at ha
  unfold avg at hp ⊢
  rw [le_div_iff₀ (by positivity)] at hp ⊢
  linarith

-- Count possible prediction functions, indexed by transcripts. The
-- circuit code can be longer and need not be unique for a predictor.
lemma finite_fit {n m : ℕ} {α : Type} [Fintype α]
    (D : Cube n → ℝ) (hd : distribution D) (f : Cube n → Bool)
    (L : Sampler) (params : Word) (g : α → Cube n → Bool) (e : ℝ) (he : e ≤ 1)
    (P : ∀ xs : Fin m → Cube n, Cube (randLen L (trainingInput params f xs)) → Prop)
    (hp : ∀ xs, 15/16 ≤ avg _ (fun y => indicator (P xs y)))
    (hw : ∀ xs : Fin m → Cube n, ∀ coins : Cube (randLen L (trainingInput params f xs)), P xs coins →
      ∃ (h : BC) (c : α), h.valid ∧ h.inputs = n ∧ h.outputs.length = 1 ∧
        h.code = L.sample (trainingInput params f xs) (List.ofFn coins) ∧
        (∀ x : Cube n, prediction h x = g c x) ∧ (∀ i, g c (xs i) = f (xs i))) :
    15/16 - (Fintype.card α : ℝ) * (1 - e)^m ≤ fit L params f D m e := by
  classical
  let E := fun c : α => ∑ x, D x * indicator (g c x ≠ f x)
  let bad := fun (xs : Fin m → Cube n) (c : α) =>
    if e < E c then indicator (∀ i, g c (xs i) = f (xs i)) else (0 : ℝ)
  have bpos (xs) (c) : 0 ≤ bad xs c := by
    simp only [bad, indicator]
    split_ifs <;> norm_num
  have bound : (∑ xs : Fin m → Cube n, (∏ i, D (xs i)) * ∑ c, bad xs c) ≤
      (Fintype.card α : ℝ) * (1 - e)^m := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _c : α, (1 - e)^m := by
        apply sum_le_sum
        intro c _
        by_cases h : e < E c
        · simp only [bad, if_pos h]
          rw [hit_mass D hd]
          exact pow_le_pow_left₀ (err_floor D hd f (g c))
            (sub_le_sub_left h.le 1) _
        · simp only [bad, if_neg h, mul_zero, sum_const_zero]
          exact pow_nonneg (sub_nonneg.mpr he) _
      _ = _ := by simp
  calc
    _ ≤ ∑ xs : Fin m → Cube n, (∏ i, D (xs i)) * (15/16 - ∑ c, bad xs c) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, mass D hd, one_mul]
      exact sub_le_sub_left bound _
    _ ≤ fit L params f D m e := by
      unfold fit
      apply sum_le_sum
      intro xs _
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hd.1 _)
      refine compare_avg (P xs) _ (sum_nonneg fun a _ => bpos xs a) (hp xs)
        (fun coins => ∃ h : BC, h.valid ∧ h.inputs = n ∧ h.outputs.length = 1 ∧
          h.code = L.sample (trainingInput params f xs) (List.ofFn coins) ∧
          (∑ x, D x * indicator (prediction h x ≠ f x)) ≤ e) ?_
      intro coins good
      obtain ⟨h,c,hv,hn,ho,hc,hg,hf⟩ := hw xs coins good
      by_cases hh : e < E c
      · have hb : bad xs c = 1 := by simp [bad, hh, indicator, hf]
        have hs : 1 ≤ ∑ a, bad xs a :=
          hb.ge.trans (single_le_sum (fun i _ => bpos xs i) (mem_univ c))
        exact (sub_nonpos.mpr hs).trans (by unfold indicator; split <;> norm_num)
      · have hs : 0 ≤ ∑ a, bad xs a := sum_nonneg fun a _ => bpos xs a
        refine (sub_le_self 1 hs).trans ?_
        rw [ind_true]
        refine ⟨h,hv,hn,ho,hc,?_⟩
        simp_rw [hg]
        exact le_of_not_gt hh

lemma failure_bound {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) {r z m : ℕ}
    (hr : 1 ≤ (r : ℝ) * e) (hm : r * (z + 2) ≤ m) :
    (2 : ℝ) ^ z * (1 - e) ^ m ≤ 1 / 4 := by
  have hz := sub_nonneg.mpr h1
  have htwo : (2 : ℝ) ≤ (1 + e) ^ r :=
    le_trans (by linarith) (one_add_mul_le_pow (by linarith : -2 ≤ e) r)
  have half : (1 - e) ^ r ≤ 1 / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ (1 - e) ^ r * (1 + e) ^ r :=
        mul_le_mul_of_nonneg_left htwo (pow_nonneg hz _)
      _ = ((1 - e) * (1 + e)) ^ r := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hz (by linarith)) (by nlinarith [sq_nonneg e])
  calc
    _ ≤ (2 : ℝ) ^ z * (1 - e) ^ (r * (z + 2)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz (by linarith) hm) (by positivity)
    _ ≤ (2 : ℝ) ^ z * (1 / 2) ^ (z + 2) := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hz _) half _) (by positivity)
    _ ≤ _ := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num

lemma count_bound (r : ℕ) (hr : 4 ≤ r) : r * ((r+1) * (2 * r^6) + 2) ≤ r^9 := by
  have a : 4 * r^8 ≤ r^9 := by rw [pow_succ r 8, mul_comm 4]; exact Nat.mul_le_mul_left _ hr
  have b : 4 * r^7 ≤ r^8 := by rw [pow_succ r 7, mul_comm 4]; exact Nat.mul_le_mul_left _ hr
  have c : r ≤ r^7 := by simpa using Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 1 ≤ 7)
  nlinarith

-- After r^6 large drops at most r^6 rows remain. Strict progress suffices then.
lemma progress {r : ℕ} (a : ℕ → ℕ) (ha : a 0 ≤ r^9)
    (hs : ∀ t < 2*r^6, a (t+1) ≤ a t ∧
      (0 < a t → a (t+1) < a t) ∧ (r^6 ≤ a t → a (t+1) + r^3 ≤ a t)) :
    a (2*r^6) = 0 := by
  have big : ∀ t ≤ r^6, a t ≤ r^6 ∨ a t + t * r^3 ≤ r^9 := by
    intro t ht
    induction t with
    | zero => right; simpa using ha
    | succ t ih =>
      obtain ⟨hle, _, hmany⟩ := hs t (by omega)
      by_cases e : a t ≤ r^6
      · left; omega
      · have hi := (ih (by omega)).resolve_left e
        specialize hmany (by omega)
        right
        rw [Nat.succ_mul]
        omega
  have small : ∀ t ≤ r^6, a (r^6 + t) + t ≤ r^6 := by
    intro t ht
    induction t with
    | zero =>
      have hi := big (r^6) le_rfl
      rw [← pow_add] at hi
      change a (r^6) ≤ r^6 ∨ a (r^6) + r^9 ≤ r^9 at hi
      simp only [Nat.add_zero]
      omega
    | succ t ih =>
      specialize ih (by omega)
      obtain ⟨hle,hlt,_⟩ := hs (r^6+t) (by omega)
      change a (r^6+t+1) + (t+1) ≤ r^6
      cases Nat.eq_zero_or_pos (a (r^6+t)) with
      | inl h => omega
      | inr h => specialize hlt h; omega
  have hi := small (r^6) le_rfl
  rw [two_mul]
  omega

lemma sample_correct {n r : ℕ} (f : Cube n → Bool)
    (xs : Fin (r^9) → Cube n) (p : ℕ → Cube n → Bool)
    (h : ∀ t < 2*r^6,
      let N := univ.filter (fun i => f (xs i) = false ∧
        (∀ j ∈ range t, p j (xs i) = true))
      (∀ i, f (xs i) = true → p t (xs i) = true) ∧
      (N.Nonempty → (N.filter (fun i => p t (xs i) = true)).card < N.card) ∧
      (r^6 ≤ N.card → (N.filter (fun i => p t (xs i) = true)).card + r^3 ≤ N.card)) :
    ∀ i, (∀ j ∈ range (2*r^6), p j (xs i) = true) ↔ f (xs i) = true := by
  let N := fun t => univ.filter (fun i => f (xs i) = false ∧
    (∀ j ∈ range t, p j (xs i) = true))
  have hstep (t : ℕ) : N (t+1) = (N t).filter (fun i => p t (xs i) = true) := by
    ext i
    simp only [N, mem_filter, range_add_one, forall_mem_insert]
    tauto
  have hn : (N (2*r^6)).card = 0 := by
    apply progress (fun t => (N t).card)
    · exact (card_filter_le _ _).trans (by simp)
    intro t ht
    rw [hstep]
    exact ⟨card_filter_le _ _, fun e => (h t ht).2.1 (card_pos.mp e), (h t ht).2.2⟩
  intro i
  constructor
  · intro hi
    by_contra hf
    have e : i ∈ N (2*r^6) := mem_filter.mpr
      ⟨mem_univ _, Bool.eq_false_iff.mpr hf, hi⟩
    rw [card_eq_zero.mp hn] at e
    exact notMem_empty i e
  · intro hi j hj
    exact (h j (mem_range.mp hj)).1 i hi

lemma size_bounds (K d n B : ℕ) (e : ℚ) (he : 0 < e) :
    let X := n + B + ⌈e⁻¹⌉₊ + (encRat e).length
    let r := polyBound (K+4) (d+1) X
    4 ≤ r ∧ polyBound K d (n+B) ≤ r ∧ 1 ≤ (r : ℝ) * (e : ℝ) ∧
    polyBound ((K+4)^9) ((d+1)*9) X = r^9 := by
  intro X r
  have hm : n + B ≤ X := by unfold X; omega
  have hX : X+1 ≤ r := by
    unfold r polyBound
    have ha : 1 ≤ (K+4) * (X+1)^d := by
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_succ, ← mul_assoc]
    simpa using Nat.mul_le_mul_right (X+1) ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold r polyBound
    have hb : 1 ≤ (X+1)^(d+1) := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    simpa using (Nat.mul_le_mul (by omega : 4 ≤ K+4) hb)
  · unfold r polyBound
    exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega : n+B+1 ≤ X+1) d).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · have hce : ⌈e⁻¹⌉₊ ≤ r := by unfold X at hX; omega
    have hi := (Nat.le_ceil (e⁻¹)).trans (Nat.cast_le.mpr hce : (⌈e⁻¹⌉₊ : ℚ) ≤ r)
    have hq : (1 : ℚ) ≤ r * e := by
      rw [← div_le_iff₀ he, one_div]
      exact hi
    exact_mod_cast hq
  · simp only [r, polyBound, mul_pow, pow_mul]

lemma transcript_bound {n r : ℕ} (D : Cube n → ℝ) (hd : distribution D)
    (f : Cube n → Bool) (L : Sampler) (params : Word)
    (g : (Fin (2*r^6) → Bool × Cube r) → Cube n → Bool) (e : ℝ)
    (he : 0 ≤ e) (he' : e ≤ 1) (hr : 4 ≤ r) (hf : 1 ≤ (r : ℝ) * e)
    (P : ∀ xs : Fin (r^9) → Cube n, Cube (randLen L (trainingInput params f xs)) → Prop)
    (hp : ∀ xs, 15/16 ≤ avg _ (fun y => indicator (P xs y)))
    (valid : ∀ xs : Fin (r^9) → Cube n, outputsCircuit L n (trainingInput params f xs))
    (hw : ∀ xs : Fin (r^9) → Cube n, ∀ coins : Cube (randLen L (trainingInput params f xs)), P xs coins →
      ∃ (h : BC) (c : Fin (2*r^6) → Bool × Cube r), h.valid ∧ h.inputs = n ∧ h.outputs.length = 1 ∧
        h.code = L.sample (trainingInput params f xs) (List.ofFn coins) ∧
        (∀ x : Cube n, prediction h x = g c x) ∧ (∀ i, g c (xs i) = f (xs i))) :
    (∀ xs : Fin (r^9) → Cube n, outputsCircuit L n (trainingInput params f xs)) ∧
    fit L params f D (r^9) e ≥ 2 / 3 := by
  refine ⟨valid, ?_⟩
  · have hc : (Fintype.card (Fin (2*r^6) → Bool × Cube r) : ℝ) = (2 : ℝ) ^ ((r+1) * (2*r^6)) := by
      simp [Cube, pow_mul, pow_succ, mul_comm]
    have h := finite_fit D hd f L params g e he' P hp hw
    rw [hc] at h
    linarith [failure_bound he he' hf (count_bound r hr)]

-- On negatives the shifted factors never both pass. If neither factor
-- nor their product rejects the entire interval, all three patterns occur.
lemma patterns {ι : Type} (I : Finset ι) (u v : ι → ℤ)
    (h : ∀ i ∈ I, ¬ (0 ≤ u i ∧ 0 ≤ v i))
    (h₁ : ¬ ∀ i ∈ I, 2*u i + 1 < 0)
    (h₂ : ¬ ∀ i ∈ I, 2*v i + 1 < 0)
    (h₃ : ¬ ∀ i ∈ I, (2*u i + 1)*(2*v i + 1) < 0) :
    (∃ i ∈ I, ¬ 0 ≤ u i ∧ ¬ 0 ≤ v i) ∧
    (∃ i ∈ I, 0 ≤ u i ∧ ¬ 0 ≤ v i) ∧
    (∃ i ∈ I, ¬ 0 ≤ u i ∧ 0 ≤ v i) := by
  push Not at h₁ h₂
  obtain ⟨a,ha,hu⟩ := h₁
  obtain ⟨b,hb,hv⟩ := h₂
  refine ⟨?_,⟨a,ha,by omega,fun t => h a ha ⟨by omega,t⟩⟩,
    ⟨b,hb,fun t => h b hb ⟨t,by omega⟩,by omega⟩⟩
  by_contra hn
  apply h₃
  intro i hi
  by_cases e : 0 ≤ u i
  · have hv' : ¬ 0 ≤ v i := fun t => h i hi ⟨e,t⟩
    exact mul_neg_of_pos_of_neg (by omega) (by omega)
  · have hv' : 0 ≤ v i := by
      by_contra hn'
      exact hn ⟨i,hi,e,hn'⟩
    exact mul_neg_of_neg_of_pos (by omega) (by omega)

lemma avg_floor (k : ℕ) (g : Cube k → ℝ) (v : ℝ) (h : ∀ c, v ≤ g c) :
    v ≤ avg k g := by
  have h' : (∑ _c : Cube k, v) ≤ ∑ c, g c := sum_le_sum fun c _ => h c
  simp [Cube] at h'
  unfold avg
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h'

lemma avg_transfer {s : ℕ} (P R : Cube s → Prop) (h : ∀ y, P y → R y)
    (hp : 1/2 ≤ avg s (fun y => indicator (P y))) :
    1/2 ≤ avg s (fun y => indicator (R y)) := by
  refine hp.trans (div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity))
  intro y _
  by_cases e : P y
  · simp [indicator, e, h y e]
  · simp [indicator, e]
    split <;> norm_num

lemma monotone_bound {A b C d x : ℕ} (h : A ≤ C) (k : b ≤ d) :
    polyBound A b x ≤ polyBound C d x :=
  Nat.mul_le_mul h (Nat.pow_le_pow_right (Nat.succ_pos _) k)

set_option maxHeartbeats 1600000 in
lemma candidates : H1 → H2 →
    ∃ (F G : Bool → Word → Word) (A b K d : ℕ), (∀ k, FP (F k)) ∧ (∀ k, FP (G k)) ∧
    ∀ (n B r : ℕ), 1 ≤ n → 4 ≤ r → polyBound K d (n+B) ≤ r →
    ∀ f : Cube n → Bool, twoHalfspaces n B f →
    ∀ (xs : Fin (r^9) → Cube n) (mask : Cube (r^9)),
      let N := univ.filter (fun i => f (xs i) = false ∧ mask i = true)
      let g := fun (v : Bool × Cube r) (x : Cube n) =>
        (G v.1 (tuple [List.ofFn v.2, List.ofFn x])).head?.getD false
      1/2 ≤ avg (polyBound A b r) (fun y => indicator (∃ k,
        let s := F k (tuple [trainingInput (tuple [unary n, unary B]) f xs,
          List.ofFn mask, List.ofFn y])
        let v : Bool × Cube r := (k, fun i => s[i.val]?.getD false)
        (∀ i, f (xs i) = true → g v (xs i) = true) ∧
        (N.Nonempty → (N.filter (fun i => g v (xs i) = true)).card < N.card) ∧
        (r^6 ≤ N.card → (N.filter (fun i => g v (xs i) = true)).card + r^3 ≤ N.card))) := by
  classical
  rintro ⟨F,G,A,b,K,d,hF,hG,hard⟩ ⟨U,V,J,c,hU,hV,easy⟩
  refine ⟨fun k => if k then F else U, fun k => if k then G else V,
    A,b,K+J,d+c,?_,?_,?_⟩
  · rintro (_|_)
    · exact hU
    · exact hF
  · rintro (_|_)
    · exact hV
    · exact hG
  intro n B r hn hr hb f hf xs mask N g
  let W := (Fin n → ℤ) × ℤ
  let S := fun (p : W) i => 2 * ((∑ j, if xs i j then p.1 j else 0) - p.2) + 1
  let Q := fun (L : List (W × W)) i => (L.map fun q => S q.1 i * S q.2 i).sum
  by_cases h : N.card < r^6 ∨ ∃ l h : Fin (r^9),
      let I := N.filter (fun i => l ≤ i ∧ i ≤ h)
      r^3 ≤ I.card ∧ ∃ L, (∀ i, f (xs i) = true → 0 < Q L i) ∧ (∀ i ∈ I, Q L i < 0)
  · have hj : polyBound J c (n+B) ≤ r := (monotone_bound (by omega : J ≤ K+J)
      (by omega : c ≤ d+c)).trans hb
    apply avg_floor
    intro y
    rw [ind_true]
    · norm_num
    · exact ⟨false,easy n B r hn hr hj f xs mask h (List.ofFn y)⟩
  have hbig : r^6 ≤ N.card := le_of_not_gt (fun e => h (Or.inl e))
  have hk : polyBound K d (n+B) ≤ r := (monotone_bound (by omega : K ≤ K+J)
    (by omega : d ≤ d+c)).trans hb
  obtain ⟨w,v,a,z,hlen,hf⟩ := hf
  have hp := hard n B r hn hr hk f xs mask hbig
  have mixed (l u : Fin (r^9)) (hi : r^3 ≤ (N.filter (fun i => l ≤ i ∧ i ≤ u)).card) :
      let I := N.filter (fun i => l ≤ i ∧ i ≤ u)
      ¬ ∃ L, (∀ i, f (xs i) = true → 0 < Q L i) ∧ (∀ i ∈ I, Q L i < 0) :=
    fun hh => h (Or.inr ⟨l,u,hi,hh⟩)
  have promised : ∀ l u : Fin (r^9),
      let I := N.filter (fun i => l ≤ i ∧ i ≤ u)
      r^3 ≤ I.card →
      (∃ i ∈ I, ¬ (a ≤ ∑ j, if xs i j then w j else 0) ∧ ¬ (z ≤ ∑ j, if xs i j then v j else 0)) ∧
      (∃ i ∈ I, (a ≤ ∑ j, if xs i j then w j else 0) ∧ ¬ (z ≤ ∑ j, if xs i j then v j else 0)) ∧
      (∃ i ∈ I, ¬ (a ≤ ∑ j, if xs i j then w j else 0) ∧ (z ≤ ∑ j, if xs i j then v j else 0)) ∧
      ¬ ∃ L, (∀ i, f (xs i) = true → 0 < Q L i) ∧ (∀ i ∈ I, Q L i < 0) := by
    intro l u I hi
    have hno := mixed l u hi
    let T := fun (p : W) i => (∑ j, if xs i j then p.1 j else 0) - p.2
    have hn' (i) (hI : i ∈ I) : ¬ (0 ≤ T (w,a) i ∧ 0 ≤ T (v,z) i) := by
      have neg := (mem_filter.mp (mem_filter.mp hI).1).2.1
      simp only [T, sub_nonneg]
      exact fun H => Bool.false_ne_true (neg.symm.trans ((hf _).mpr H))
    have ht (i) (e : f (xs i) = true) : 0 < S (w,a) i ∧ 0 < S (v,z) i := by
      have H := (hf _).mp e
      simp only [S]
      omega
    have n1 : ¬ ∀ i ∈ I, 2 * T (w,a) i + 1 < 0 := by
      intro H
      apply hno
      refine ⟨[((w,a),(0,0))], ?_, ?_⟩
      · intro i e
        simpa [S,Q] using (ht i e).1
      · intro i e
        simpa [S,Q,T] using H i e
    have n2 : ¬ ∀ i ∈ I, 2 * T (v,z) i + 1 < 0 := by
      intro H
      apply hno
      refine ⟨[((v,z),(0,0))], ?_, ?_⟩
      · intro i e
        simpa [S,Q] using (ht i e).2
      · intro i e
        simpa [S,Q,T] using H i e
    have n3 : ¬ ∀ i ∈ I, (2*T (w,a) i + 1)*(2*T (v,z) i + 1) < 0 := by
      intro H
      apply hno
      refine ⟨[((w,a),(v,z))], ?_, ?_⟩
      · intro i e
        simpa [Q] using mul_pos (ht i e).1 (ht i e).2
      · intro i e
        simpa [Q,S,T] using H i e
    obtain ⟨h1,h2,h3⟩ := patterns I _ _ hn' n1 n2 n3
    simp only [T, sub_nonneg] at h1 h2 h3
    exact ⟨h1,h2,h3,hno⟩
  specialize hp ⟨w,v,a,z,hlen,fun i => hf (xs i),promised⟩
  refine avg_transfer _ _ ?_ hp
  intro y good
  obtain ⟨hpos,hcount⟩ := good
  refine ⟨true,hpos,fun _ => ?_,fun _ => hcount⟩
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by positivity : 0 < r^3)) hcount

-- Choose a common polynomial r. The trial loss is at most 1/16 and
-- the mass of samples admitting any inaccurate transcript is at most 1/4.
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_g_learn_two_halfspaces_distribution_free.main := by
  intro hard easy compile
  obtain ⟨F,G,A,b,K,d,hF,hG,rules⟩ := candidates hard easy
  obtain ⟨L,hl,implement⟩ := compile F G A b hF hG
  refine ⟨L, (K+4)^9, (d+1)*9, hl, ?_⟩
  intro n B e hn he he' f D hclass hd params m
  let X := n + B + ⌈e⁻¹⌉₊ + (encRat e).length
  let r := polyBound (K+4) (d+1) X
  obtain ⟨hr,hr',hrE,hm⟩ := size_bounds K d n B e he
  have hm' : m = r^9 := hm
  rw [hm']
  have he0 : (0 : ℝ) ≤ e := by exact_mod_cast he.le
  have he1 : (e : ℝ) ≤ 1 := by exact_mod_cast (by linarith : e ≤ 1)
  let g := fun (v : Bool × Cube r) (x : Cube n) =>
    (G v.1 (tuple [List.ofFn v.2, List.ofFn x])).head?.getD false
  let predict := fun (u : Fin (2*r^6) → Bool × Cube r) (x : Cube n) =>
    decide (∀ j, g (u j) x = true)
  choose extra E exec using (implement n B r e hn hr f)
  let p := fun (xs : Fin (r^9) → Cube n) (mask : Cube (r^9)) (y : Cube (polyBound A b r)) =>
    let N := univ.filter (fun i => f (xs i) = false ∧ mask i = true)
    ∃ k, let s := F k (tuple [trainingInput (tuple [unary n, unary B]) f xs,
              List.ofFn mask, List.ofFn y])
         let v : Bool × Cube r := (k, fun i => s[i.val]?.getD false)
         (∀ i, f (xs i) = true → g v (xs i) = true) ∧
           (N.Nonempty → (N.filter (fun i => g v (xs i) = true)).card < N.card) ∧
           (r^6 ≤ N.card → (N.filter (fun i => g v (xs i) = true)).card + r^3 ≤ N.card)
  let P := fun xs coins => ∀ mask, ∃ j, p xs mask ((E xs coins).1 j)
  refine transcript_bound D hd f L params predict e he0 he1 hr hrE P ?_ ?_ ?_
  · intro xs
    exact prob_seeds (p xs) (rules n B r hn hr hr' f hclass xs) (E xs)
  · intro xs coins
    obtain ⟨_,h,hv,hi,ho,hc,_⟩ := exec xs coins
    exact ⟨h,hv,hi,ho,hc⟩
  intro xs coins hall
  obtain ⟨c,h,hv,hi,ho,hc,hp,loop⟩ := exec xs coins
  let u : Fin (2*r^6) → Bool × Cube r := fun j => c j
  have hp' (x : Cube n) :
      predict u x = true ↔ ∀ j ∈ range (2*r^6), g (c j) x = true := by
    simp only [predict, decide_eq_true_eq, u, mem_range]
    exact ⟨fun h j hj => h ⟨j,hj⟩, fun h j => h j j.isLt⟩
  refine ⟨h,u,hv,hi,ho,hc,?_,?_⟩
  · intro x
    exact Bool.eq_iff_iff.mpr ((hp x).trans (hp' x).symm)
  · have correct : ∀ i, (∀ j ∈ range (2*r^6), g (c j) (xs i) = true) ↔
        f (xs i) = true := by
      apply sample_correct f xs (fun j => g (c j))
      intro t ht
      let mask := fun i => decide (∀ j ∈ range t, g (c j) (xs i) = true)
      obtain ⟨j,k,good⟩ := hall mask
      have result := loop t ht k j good
      simpa only [decide_eq_true_eq, g] using result
    intro i
    exact Bool.eq_iff_iff.mpr ((hp' (xs i)).trans (correct i))

end OMA.R_g_learn_two_halfspaces_distribution_free_R1
