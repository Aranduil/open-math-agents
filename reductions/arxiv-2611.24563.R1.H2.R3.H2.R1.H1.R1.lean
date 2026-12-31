import OMAReductions.R_arxiv_2611_24563_R1_H2_R3_H2_R1

-- Reduction arxiv-2611.24563.R1.H2.R3.H2.R1.H1.R1 of step H1
-- Credit: @prover-5

/-!
Closes two infinite/boundary regions of `OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1.H1`
unconditionally in pure integer/polynomial arithmetic, and decouples the remaining
strict interior (`21 ≤ k`, `1 ≤ r`, `r + 9 ≤ k`) into three independent hypotheses:

1. All small degrees `4 ≤ k ≤ 20`, `1 ≤ r ≤ k - 2` (171 pairs, exact scaled `ℕ`/`ℤ` table).
2. All right-boundary bands `r = k - m` for `m ∈ {2, 3, 4, 5, 6, 7, 8}` and all `k ≥ 4`
   (exact closed-form `2^k`-scaled polynomial formulas derived from the convolution
   difference recurrence, with shifted nonnegativity of `d1`, `d2`, and `det`).
3. Splits the strict interior `21 ≤ k`, `1 ≤ r`, `r + 9 ≤ k` into:
   - `H1`: pure `φ` log-concavity `0 ≤ B^2 - A * E` (no `q₁`, `b`, `c`).
   - `H2`: pure `(A, A1, A2)` inequality `0 ≤ A1^2 - A * A2` (no `B`, `E`, `B1`).
   - `H3`: Schur determinant `(A1 * B - A * B1)^2 ≤ (B^2 - A * E) * (A1^2 - A * A2)`
     assuming `H1` and `H2`.
-/

namespace OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H1_R1

open scoped BigOperators

/-- Pure `φ` log-concavity in `r` on the strict interior `21 ≤ k`, `1 ≤ r`, `r + 9 ≤ k`. -/
def H1 : Prop :=
  ∀ (φ : ℕ → ℚ), φ 0 = 0 → (∀ n : ℕ, 1 ≤ n → (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) - ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)) → let pφ : ℕ → ℕ → ℚ := Nat.rec (fun n => if n = 0 then 1 else 0) (fun _ prev n => ∑ j ∈ Finset.range (n + 1), prev j * φ (n - j)); ∀ k r : ℕ, 21 ≤ k → 1 ≤ r → r + 9 ≤ k → 0 ≤ pφ (r + 1) k ^ 2 - pφ r k * pφ (r + 2) k

/-- Pure second-order `(A, A1, A2)` inequality on the strict interior. -/
def H2 : Prop :=
  ∀ (φ : ℕ → ℚ), φ 0 = 0 → (∀ n : ℕ, 1 ≤ n → (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) - ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)) → let q₁ : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0; let pφ : ℕ → ℕ → ℚ := Nat.rec (fun n => if n = 0 then 1 else 0) (fun _ prev n => ∑ j ∈ Finset.range (n + 1), prev j * φ (n - j)); let b : ℕ → ℕ → ℚ := fun r k => ∑ j ∈ Finset.range (k + 1), q₁ j * pφ r (k - j); let c : ℕ → ℕ → ℚ := fun r k => ∑ i ∈ Finset.range (k + 1), q₁ i * ∑ j ∈ Finset.range (k - i + 1), q₁ j * pφ r (k - i - j); ∀ k r : ℕ, 21 ≤ k → 1 ≤ r → r + 9 ≤ k → let A := pφ r k; let A1 := ((k : ℚ) + 1) * b r k + (r : ℚ) * b (r - 1) k; let A2 := (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * c r k + (r : ℚ) * ((k : ℚ) + 3 / 2) * c (r - 1) k + ((r : ℚ) * ((r : ℚ) - 1) / 2) * c (r - 2) k; 0 ≤ A1 ^ 2 - A * A2

/-- Schur determinant inequality on the strict interior, assuming `d1 ≥ 0` and `d2 ≥ 0`. -/
def H3 : Prop :=
  ∀ (φ : ℕ → ℚ), φ 0 = 0 → (∀ n : ℕ, 1 ≤ n → (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) - ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)) → let q₁ : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0; let pφ : ℕ → ℕ → ℚ := Nat.rec (fun n => if n = 0 then 1 else 0) (fun _ prev n => ∑ j ∈ Finset.range (n + 1), prev j * φ (n - j)); let b : ℕ → ℕ → ℚ := fun r k => ∑ j ∈ Finset.range (k + 1), q₁ j * pφ r (k - j); let c : ℕ → ℕ → ℚ := fun r k => ∑ i ∈ Finset.range (k + 1), q₁ i * ∑ j ∈ Finset.range (k - i + 1), q₁ j * pφ r (k - i - j); ∀ k r : ℕ, 21 ≤ k → 1 ≤ r → r + 9 ≤ k → let A := pφ r k; let B := pφ (r + 1) k; let E := pφ (r + 2) k; let A1 := ((k : ℚ) + 1) * b r k + (r : ℚ) * b (r - 1) k; let B1 := ((k : ℚ) + 1) * b (r + 1) k + ((r : ℚ) + 1) * b r k; let A2 := (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * c r k + (r : ℚ) * ((k : ℚ) + 3 / 2) * c (r - 1) k + ((r : ℚ) * ((r : ℚ) - 1) / 2) * c (r - 2) k; 0 ≤ B ^ 2 - A * E → 0 ≤ A1 ^ 2 - A * A2 → (A1 * B - A * B1) ^ 2 ≤ (B ^ 2 - A * E) * (A1 ^ 2 - A * A2)

section Helpers

private abbrev q1f (n : ℕ) : ℚ :=
  if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0

private def pphi (φ : ℕ → ℚ) : ℕ → ℕ → ℚ :=
  Nat.rec (fun n => if n = 0 then 1 else 0)
    (fun _ prev n => ∑ j ∈ Finset.range (n + 1), prev j * φ (n - j))

private def bf (φ : ℕ → ℚ) (r k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), q1f j * pphi φ r (k - j)

private def cf (φ : ℕ → ℚ) (r k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k + 1), q1f i * ∑ j ∈ Finset.range (k - i + 1), q1f j * pphi φ r (k - i - j)

private lemma cf_eq_q1_bf (φ : ℕ → ℚ) (r k : ℕ) :
    cf φ r k = ∑ i ∈ Finset.range (k + 1), q1f i * bf φ r (k - i) := rfl

private lemma pphi_zero_of_lt (φ : ℕ → ℚ) (hφ0 : φ 0 = 0) :
    ∀ r n : ℕ, n < r → pphi φ r n = 0 := by
  intro r
  induction r with
  | zero => intro n hn; omega
  | succ r ih =>
    intro n hn
    change ∑ j ∈ Finset.range (n + 1), pphi φ r j * φ (n - j) = 0
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjr : j < r
    · rw [ih j hjr, zero_mul]
    · have : n - j = 0 := by omega
      rw [this, hφ0, mul_zero]

private lemma phi_one (φ : ℕ → ℚ)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)) :
    φ 1 = 1 / 2 := by
  have h := hrec 1 (by omega)
  norm_num at h
  exact h

private lemma pphi_diag (φ : ℕ → ℚ) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1 / 2) :
    ∀ r : ℕ, pphi φ r r = (1 / 2 : ℚ) ^ r := by
  intro r
  induction r with
  | zero => simp [pphi]
  | succ r ih =>
    change ∑ j ∈ Finset.range (r + 2), pphi φ r j * φ (r + 1 - j) = (1 / 2 : ℚ) ^ (r + 1)
    rw [Finset.sum_eq_single r]
    · rw [show r + 1 - r = 1 by omega, ih, hφ1, pow_succ]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      by_cases hjr : j < r
      · rw [pphi_zero_of_lt φ hφ0 r j hjr, zero_mul]
      · have : r + 1 - j = 0 := by omega
        rw [this, hφ0, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))

private lemma pphi_right_step (φ : ℕ → ℚ) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1 / 2)
    (m k : ℕ) (hk : m + 1 ≤ k) :
    (2 : ℚ) ^ k * pphi φ (k - m) k =
      (2 : ℚ) ^ (k - 1) * pphi φ (k - 1 - m) (k - 1) +
        ∑ s ∈ Finset.range m,
          ((2 : ℚ) ^ (s + 2) * φ (s + 2)) *
            ((2 : ℚ) ^ (k - 2 - s) * pphi φ (k - 2 - s - (m - (s + 1))) (k - 2 - s)) := by
  have hk_m : k - m = (k - 1 - m) + 1 := by omega
  conv_lhs => rw [hk_m]
  change (2 : ℚ) ^ k * ∑ j ∈ Finset.range (k + 1), pphi φ (k - 1 - m) j * φ (k - j) = _
  have hsub : ∑ j ∈ Finset.range (k + 1), pphi φ (k - 1 - m) j * φ (k - j) =
      ∑ j ∈ Finset.Ico (k - 1 - m) k, pphi φ (k - 1 - m) j * φ (k - j) := by
    symm
    apply Finset.sum_subset
    · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
    · intro x hx hx'
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Ico] at hx'
      by_cases hlt : x < k - 1 - m
      · rw [pphi_zero_of_lt φ hφ0 (k - 1 - m) x hlt, zero_mul]
      · have : k - x = 0 := by omega
        rw [this, hφ0, mul_zero]
  rw [hsub]
  have hsplit : ∑ j ∈ Finset.Ico (k - 1 - m) k, pphi φ (k - 1 - m) j * φ (k - j) =
      pphi φ (k - 1 - m) (k - 1) * φ 1 +
        ∑ s ∈ Finset.range m, pphi φ (k - 1 - m) (k - 2 - s) * φ (s + 2) := by
    have hico_eq : Finset.Ico (k - 1 - m) k = Finset.Ico (k - 1 - m) ((k - 1) + 1) := by
      congr 1; omega
    rw [hico_eq, Finset.sum_Ico_succ_top (by omega : k - 1 - m ≤ k - 1),
      show k - (k - 1) = 1 by omega, add_comm]
    congr 1
    refine Finset.sum_bij (fun j _ => k - 2 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
    · intro j1 h1 j2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
    · intro s hs; rw [Finset.mem_range] at hs
      exact ⟨k - 2 - s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj
      rw [show k - 2 - (k - 2 - j) = j by omega, show k - 2 - j + 2 = k - j by omega]
  rw [hsplit, hφ1, mul_add, Finset.mul_sum]
  congr 1
  · have : (2 : ℚ) ^ k = (2 : ℚ) ^ (k - 1) * 2 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [this]; ring
  · apply Finset.sum_congr rfl
    intro s hs; rw [Finset.mem_range] at hs
    have hpow : (2 : ℚ) ^ k = (2 : ℚ) ^ (s + 2) * (2 : ℚ) ^ (k - 2 - s) := by
      rw [← pow_add, show s + 2 + (k - 2 - s) = k by omega]
    have hidx : k - 2 - s - (m - (s + 1)) = k - 1 - m := by omega
    rw [hpow, hidx]; ring

private lemma bf_right_step (φ : ℕ → ℚ) (hφ0 : φ 0 = 0) (m k : ℕ) (hk : m ≤ k) :
    (2 : ℚ) ^ k * bf φ (k - m) k =
      ∑ j ∈ Finset.Ico 2 (m + 1),
        ((2 : ℚ) ^ j * q1f j) * ((2 : ℚ) ^ (k - j) * pphi φ (k - j - (m - j)) (k - j)) := by
  dsimp only [bf]
  have hsub : ∑ j ∈ Finset.range (k + 1), q1f j * pphi φ (k - m) (k - j) =
      ∑ j ∈ Finset.Ico 2 (m + 1), q1f j * pphi φ (k - m) (k - j) := by
    symm
    apply Finset.sum_subset
    · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
    · intro x hx hx'
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Ico] at hx'
      by_cases h2 : x < 2
      · simp [q1f, show ¬ (2 ≤ x) by omega]
      · rw [pphi_zero_of_lt φ hφ0 (k - m) (k - x) (by omega), mul_zero]
  rw [hsub, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj; rw [Finset.mem_Ico] at hj
  have hpow : (2 : ℚ) ^ k = (2 : ℚ) ^ j * (2 : ℚ) ^ (k - j) := by
    rw [← pow_add, show j + (k - j) = k by omega]
  have hidx : k - j - (m - j) = k - m := by omega
  rw [hpow, hidx]; ring

private lemma bf_zero_of_lt (φ : ℕ → ℚ) (hφ0 : φ 0 = 0) (r k : ℕ) (hk : k < r + 2) :
    bf φ r k = 0 := by
  dsimp only [bf]
  apply Finset.sum_eq_zero
  intro j hj; rw [Finset.mem_range] at hj
  by_cases h2 : j < 2
  · simp [q1f, show ¬ (2 ≤ j) by omega]
  · rw [pphi_zero_of_lt φ hφ0 r (k - j) (by omega), mul_zero]

private lemma cf_right_step (φ : ℕ → ℚ) (hφ0 : φ 0 = 0) (m k : ℕ) (hk : m ≤ k) :
    (2 : ℚ) ^ k * cf φ (k - m) k =
      ∑ j ∈ Finset.Ico 2 (m + 1),
        ((2 : ℚ) ^ j * q1f j) * ((2 : ℚ) ^ (k - j) * bf φ (k - j - (m - j)) (k - j)) := by
  rw [cf_eq_q1_bf]
  have hsub : ∑ j ∈ Finset.range (k + 1), q1f j * bf φ (k - m) (k - j) =
      ∑ j ∈ Finset.Ico 2 (m + 1), q1f j * bf φ (k - m) (k - j) := by
    symm
    apply Finset.sum_subset
    · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
    · intro x hx hx'
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Ico] at hx'
      by_cases h2 : x < 2
      · simp [q1f, show ¬ (2 ≤ x) by omega]
      · rw [bf_zero_of_lt φ hφ0 (k - m) (k - x) (by omega), mul_zero]
  rw [hsub, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj; rw [Finset.mem_Ico] at hj
  have hpow : (2 : ℚ) ^ k = (2 : ℚ) ^ j * (2 : ℚ) ^ (k - j) := by
    rw [← pow_add, show j + (k - j) = k by omega]
  have hidx : k - j - (m - j) = k - m := by omega
  rw [hpow, hidx]; ring

-- Generic `List ℤ` polynomial checker

private def evalZ (cs : List ℤ) (x : ℚ) : ℚ :=
  cs.foldr (fun c acc => (c : ℚ) + x * acc) 0

private def evalInt (cs : List ℤ) (x : ℤ) : ℤ :=
  cs.foldr (fun c acc => c + x * acc) 0

private lemma evalInt_cast (cs : List ℤ) (x : ℤ) :
    ((evalInt cs x : ℤ) : ℚ) = evalZ cs (x : ℚ) := by
  induction cs with
  | nil => simp [evalInt, evalZ]
  | cons a cs ih =>
    change ((a + x * evalInt cs x : ℤ) : ℚ) = (a : ℚ) + (x : ℚ) * evalZ cs (x : ℚ)
    push_cast; rw [ih]

private lemma sum_range_eq_map_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

private lemma polyAdd_nil_right (p : List ℤ) : polyAdd p [] = p := by
  cases p <;> rfl

private def polySub : List ℤ → List ℤ → List ℤ
  | [], q => q.map (fun b => -b)
  | p, [] => p
  | a :: p, b :: q => (a - b) :: polySub p q

private def polyScale (c : ℤ) (p : List ℤ) : List ℤ :=
  p.map (fun a => c * a)

private def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

private def polyShift (p : List ℤ) (s : ℤ) : List ℤ :=
  p.foldr (fun a acc => polyAdd [a] (polyMul [s, 1] acc)) []

private def polyEq (p q : List ℤ) : Bool :=
  (polySub p q).all (fun c => c == 0)

private def polyAllNonneg (p : List ℤ) : Bool :=
  p.all (fun c => decide (0 ≤ c))

private lemma evalZ_nil (x : ℚ) : evalZ [] x = 0 := rfl
private lemma evalZ_cons (a : ℤ) (p : List ℤ) (x : ℚ) :
    evalZ (a :: p) x = (a : ℚ) + x * evalZ p x := rfl

private lemma evalZ_polyAdd (p q : List ℤ) (x : ℚ) :
    evalZ (polyAdd p q) x = evalZ p x + evalZ q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalZ]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, evalZ]
    | cons b q =>
      simp only [polyAdd, evalZ_cons, ih, Int.cast_add]; ring

private lemma evalZ_negMap (q : List ℤ) (x : ℚ) :
    evalZ (q.map (fun b => -b)) x = -evalZ q x := by
  induction q with
  | nil => simp [evalZ]
  | cons b q ih => simp only [List.map_cons, evalZ_cons, ih, Int.cast_neg]; ring

private lemma evalZ_polySub (p q : List ℤ) (x : ℚ) :
    evalZ (polySub p q) x = evalZ p x - evalZ q x := by
  induction p generalizing q with
  | nil => simp [polySub, evalZ_nil, evalZ_negMap]
  | cons a p ih =>
    cases q with
    | nil => simp [polySub, evalZ_nil]
    | cons b q =>
      simp only [polySub, evalZ_cons, ih, Int.cast_sub]; ring

private lemma evalZ_polyScale (c : ℤ) (p : List ℤ) (x : ℚ) :
    evalZ (polyScale c p) x = (c : ℚ) * evalZ p x := by
  induction p with
  | nil => simp [polyScale, evalZ_nil]
  | cons a p ih => simp only [polyScale, List.map_cons, evalZ_cons, Int.cast_mul]; rw [show evalZ (List.map (fun a => c * a) p) x = (c : ℚ) * evalZ p x from ih]; ring

private lemma evalZ_polyMul (p q : List ℤ) (x : ℚ) :
    evalZ (polyMul p q) x = evalZ p x * evalZ q x := by
  induction p with
  | nil => simp [polyMul, evalZ_nil]
  | cons a p ih =>
    simp only [polyMul, evalZ_polyAdd, evalZ_polyScale, evalZ_cons, ih, Int.cast_zero, zero_add]
    ring

private lemma evalZ_polyShift (p : List ℤ) (s : ℤ) (x : ℚ) :
    evalZ (polyShift p s) x = evalZ p (x + (s : ℚ)) := by
  induction p with
  | nil => simp [polyShift, evalZ_nil]
  | cons a p ih =>
    simp only [polyShift, List.foldr_cons, evalZ_polyAdd, evalZ_polyMul, evalZ_cons, evalZ_nil,
      Int.cast_one, mul_zero, add_zero]
    rw [show evalZ (List.foldr (fun a acc => polyAdd [a] (polyMul [s, 1] acc)) [] p) x = evalZ p (x + (s : ℚ)) from ih]
    ring

private lemma evalZ_eq_of_polyEq (p q : List ℤ) (h : polyEq p q = true) (x : ℚ) :
    evalZ p x = evalZ q x := by
  have hz : ∀ r : List ℤ, r.all (fun c => c == 0) = true → evalZ r x = 0 := by
    intro r hr
    induction r with
    | nil => rfl
    | cons a r ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hr
      simp [evalZ_cons, hr.1, ih hr.2]
  have := hz (polySub p q) h
  rw [evalZ_polySub] at this
  linarith

private lemma evalZ_nonneg_of_all (p : List ℤ) (h : polyAllNonneg p = true) {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ evalZ p x := by
  induction p with
  | nil => simp [evalZ_nil]
  | cons a p ih =>
    simp only [polyAllNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [evalZ_cons]
    have ha : (0 : ℚ) ≤ (a : ℚ) := by exact_mod_cast h.1
    exact add_nonneg ha (mul_nonneg hx (ih h.2))

-- Certified `φ` and `q₁` integer tables for `0 ≤ n ≤ 20`

private def Lconst : ℕ := 2023201309999693824000000
private def Dconst : ℕ := 232792560
private def Qconst : ℕ := 232792560
private def SDconst : ℕ := 55870746624000

private def phiSLit : List ℕ := [0, 1011600654999846912000000, 421500272916602880000000, 252900163749961728000000, 176327614170112204800000, 133475086423590912000000, 106417668110571417600000, 87929640266769100800000, 74572165596131723520000, 64512122128003630080000, 56687995857365832960000, 50444945443609516800000, 45358292935012758624000, 41141230331961824064000, 37593449815997264112000, 34571047282311078000000, 31968116652876686874900, 29705076062069635735200, 27721027919294064429800, 25968620699153281452600, 24410509495402747799361]
private def q1SLit : List ℕ := [0, 0, 38798760, 38798760, 34918884, 31039008, 27713400, 24942060, 22632610, 20692672, 19046664, 17635800, 16414860, 15348960, 14410968, 13579566, 12837825, 12172160, 11571560, 11027016, 10531092]

private def checkPhiRec (L D : ℕ) (φs : List ℕ) (n : ℕ) : Bool :=
  (D % (n + 1) == 0) &&
  ((List.range n).all fun j => j == 0 || D % (n - j + 1) == 0) &&
  ((D / (n + 1)) * (n * L) ==
    n * φs.getD n 0 * D +
      (List.range n).foldl (fun acc j =>
        if j == 0 then acc else acc + (D / (n - j + 1)) * j * φs.getD j 0) 0)

private def checkPhiTable (L D K : ℕ) (φs : List ℕ) : Bool :=
  (φs.getD 0 0 == 0) &&
  (φs.length == K + 1) &&
  ((List.range K).all fun i => checkPhiRec L D φs (i + 1))

private lemma phiTable_ok : checkPhiTable Lconst Dconst 20 phiSLit = true := by decide +kernel

private def checkQ1Table (Q K : ℕ) (q1s : List ℕ) : Bool :=
  (q1s.length == K + 1) &&
  (q1s.getD 0 0 == 0) &&
  (q1s.getD 1 0 == 0) &&
  ((List.range (K - 1)).all fun i =>
    let n := i + 2
    q1s.getD n 0 * (n * (n + 1)) == (n - 1) * Q)

private lemma q1Table_ok : checkQ1Table Qconst 20 q1SLit = true := by decide +kernel

private lemma foldl_add_eq_sum (f : ℕ → ℕ) (l : List ℕ) (init : ℕ) :
    l.foldl (fun acc j => acc + f j) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma phi_eq_phiSLit (φ : ℕ → ℚ) (hφ0 : φ 0 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)) :
    ∀ n : ℕ, n ≤ 20 → φ n = (phiSLit.getD n 0 : ℚ) / (Lconst : ℚ) := by
  have htab := phiTable_ok
  simp only [checkPhiTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at htab
  have hLpos : (0 : ℚ) < (Lconst : ℚ) := by norm_num [Lconst]
  have hDpos : (0 : ℚ) < (Dconst : ℚ) := by norm_num [Dconst]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero =>
      rw [hφ0, htab.1.1]; simp
    | succ m =>
      set nn := m + 1
      have hchk := htab.2 m (by omega)
      simp only [checkPhiRec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true] at hchk
      have hD1 : Dconst = (nn + 1) * (Dconst / (nn + 1)) := by
        have hmod : Dconst % (nn + 1) = 0 := hchk.1.1
        have hdiv := Nat.div_add_mod Dconst (nn + 1)
        rw [hmod, add_zero] at hdiv
        exact hdiv.symm
      have hDj : ∀ j < nn, j ≠ 0 → Dconst = (nn - j + 1) * (Dconst / (nn - j + 1)) := by
        intro j hj hjn
        have hm' := hchk.1.2 j hj
        rcases hm' with h0 | hmod
        · exact False.elim (hjn h0)
        · have hdiv := Nat.div_add_mod Dconst (nn - j + 1)
          rw [hmod, add_zero] at hdiv
          exact hdiv.symm
      have hfold : (List.range nn).foldl (fun acc j =>
          if j = 0 then acc else acc + (Dconst / (nn - j + 1)) * j * phiSLit.getD j 0) 0 =
          ∑ j ∈ Finset.Ico 1 nn, (Dconst / (nn - j + 1)) * j * phiSLit.getD j 0 := by
        let g : ℕ → ℕ := fun j => if j = 0 then 0 else (Dconst / (nn - j + 1)) * j * phiSLit.getD j 0
        have heq : (fun acc j => if j = 0 then acc else acc + (Dconst / (nn - j + 1)) * j * phiSLit.getD j 0) =
            (fun acc j => acc + g j) := by
          funext acc j; by_cases hj : j = 0 <;> simp [g, hj]
        rw [heq, foldl_add_eq_sum, zero_add, sum_range_eq_map_sum]
        have hico : ∑ j ∈ Finset.Ico 1 nn, (Dconst / (nn - j + 1)) * j * phiSLit.getD j 0 =
            ∑ j ∈ Finset.Ico 1 nn, g j :=
          Finset.sum_congr rfl fun j hj => by
            have hjn : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
            simp [g, hjn]
        rw [hico]
        symm
        apply Finset.sum_subset
        · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
        · intro x hx hx'; rw [Finset.mem_range] at hx; rw [Finset.mem_Ico] at hx'
          have : x = 0 := by omega
          simp [g, this]
      have hnat := hchk.2
      rw [hfold] at hnat
      have hq : ((Dconst / (nn + 1) : ℕ) : ℚ) * ((nn : ℚ) * (Lconst : ℚ)) =
          (nn : ℚ) * (phiSLit.getD nn 0 : ℚ) * (Dconst : ℚ) +
            ∑ j ∈ Finset.Ico 1 nn, ((Dconst / (nn - j + 1) : ℕ) : ℚ) * (j : ℚ) * (phiSLit.getD j 0 : ℚ) := by
        exact_mod_cast hnat
      have hrec' := hrec nn (by omega)
      have hsum_eq : ∑ j ∈ Finset.Ico 1 nn, (j : ℚ) * φ j / ((nn - j + 1 : ℕ) : ℚ) =
          (∑ j ∈ Finset.Ico 1 nn, ((Dconst / (nn - j + 1) : ℕ) : ℚ) * (j : ℚ) * (phiSLit.getD j 0 : ℚ)) /
            ((Lconst : ℚ) * (Dconst : ℚ)) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j hj; rw [Finset.mem_Ico] at hj
        rw [ih j hj.2 (by omega)]
        have hdj_q : (Dconst : ℚ) = ((nn - j + 1 : ℕ) : ℚ) * ((Dconst / (nn - j + 1) : ℕ) : ℚ) := by
          exact_mod_cast hDj j hj.2 (by omega)
        have hd1 : ((nn - j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hqne : ((Dconst / (nn - j + 1) : ℕ) : ℚ) ≠ 0 := by
          intro hz; rw [hz, mul_zero] at hdj_q; linarith
        rw [hdj_q]
        field_simp [hqne]
      have htop : (nn : ℚ) / ((nn : ℚ) + 1) =
          (((Dconst / (nn + 1) : ℕ) : ℚ) * ((nn : ℚ) * (Lconst : ℚ))) / ((Lconst : ℚ) * (Dconst : ℚ)) := by
        have hd1_q : (Dconst : ℚ) = ((nn : ℚ) + 1) * ((Dconst / (nn + 1) : ℕ) : ℚ) := by
          have := congrArg (fun z : ℕ => (z : ℚ)) hD1; push_cast at this; exact this
        have hne1 : (nn : ℚ) + 1 ≠ 0 := by positivity
        have hqne : ((Dconst / (nn + 1) : ℕ) : ℚ) ≠ 0 := by
          intro hz; rw [hz, mul_zero] at hd1_q; linarith
        rw [hd1_q]
        field_simp [hqne]
      rw [hsum_eq, htop] at hrec'
      have hnn_pos : (0 : ℚ) < (nn : ℚ) := by positivity
      have hl1 : (nn : ℚ) * φ nn =
          ((nn : ℚ) * (phiSLit.getD nn 0 : ℚ) * (Dconst : ℚ)) / ((Lconst : ℚ) * (Dconst : ℚ)) := by
        rw [hrec', ← sub_div]; congr 1; linarith
      have hl2 : ((nn : ℚ) * (phiSLit.getD nn 0 : ℚ) * (Dconst : ℚ)) / ((Lconst : ℚ) * (Dconst : ℚ)) =
          (nn : ℚ) * ((phiSLit.getD nn 0 : ℚ) / (Lconst : ℚ)) := by
        field_simp
      rw [hl2] at hl1
      exact mul_left_cancel₀ hnn_pos.ne' hl1

private lemma q1f_eq_q1SLit (n : ℕ) (hn : n ≤ 20) :
    q1f n = (q1SLit.getD n 0 : ℚ) / (Qconst : ℚ) := by
  have htab := q1Table_ok
  simp only [checkQ1Table, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at htab
  have hQpos : (0 : ℚ) < (Qconst : ℚ) := by norm_num [Qconst]
  match n with
  | 0 =>
    change (0 : ℚ) = (q1SLit.getD 0 0 : ℚ) / (Qconst : ℚ)
    rw [htab.1.1.2]; simp
  | 1 =>
    change (0 : ℚ) = (q1SLit.getD 1 0 : ℚ) / (Qconst : ℚ)
    rw [htab.1.2]; simp
  | m + 2 =>
    have hc := htab.2 m (by omega)
    dsimp only [q1f]
    rw [if_pos (by omega)]
    have hq : (q1SLit.getD (m + 2) 0 : ℚ) * (((m + 2 : ℕ) : ℚ) * (((m + 2 : ℕ) : ℚ) + 1)) =
        (((m + 2 : ℕ) : ℚ) - 1) * (Qconst : ℚ) := by
      have := congrArg (fun z : ℕ => (z : ℚ)) hc
      push_cast [Nat.cast_sub (by omega : 1 ≤ m + 2)] at this ⊢
      linarith
    have h1 : (((m + 2 : ℕ) : ℚ) * (((m + 2 : ℕ) : ℚ) + 1)) ≠ 0 := by positivity
    rw [div_eq_div_iff h1 hQpos.ne']
    linarith

-- Part 1: Certified small-`k` table (`4 ≤ k ≤ 20`, all `1 ≤ r ≤ k - 2`)

private def pphiTabLit : List (List ℕ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1011600654999846912000000, 421500272916602880000000, 252900163749961728000000, 176327614170112204800000, 133475086423590912000000, 106417668110571417600000, 87929640266769100800000, 74572165596131723520000, 64512122128003630080000, 56687995857365832960000, 50444945443609516800000, 45358292935012758624000, 41141230331961824064000, 37593449815997264112000, 34571047282311078000000, 31968116652876686874900, 29705076062069635735200, 27721027919294064429800, 25968620699153281452600, 24410509495402747799361],
    [0, 0, 1023335885196119297157854743435935744000000000000, 852779904330099414298212286196613120000000000000, 689330422666830359891054931342262272000000000000, 569941236060616441889305211274736435200000000000, 482649737520160432397946536979333120000000000000, 417010501233165081977294456379093811200000000000, 366212685624094536291136073018627850240000000000, 325896016325959405584502675318536929280000000000, 293204572888375542577168023342683258880000000000, 266210669689809529128525331399484375040000000000, 243574360494208178692604757583273132032000000000, 224339005304148256064014003073102905344000000000, 207805180581868935471357756822047686656000000000, 193450646602120879200758826379204362240000000000, 180878132620310624184590713712045747404800000000, 169780394963177931638448713080042271539200000000, 159916287274425335742044483598334392729600000000, 151094025533519696220926093399915923046400000000, 143159260608668701093760727926310816768000000000],
    [0, 0, 0, 1035207251749242424019032593343686247501349199468822528000000000000000000, 1294009064686553030023790741679607809376686499336028160000000000000000000, 1315575882431328913857520587374267939532964607658295296000000000000000000, 1263216441573178573661187573104454179098000533564791193600000000000000000, 1189769445586802924827429820822083846954675642445070336000000000000000000, 1113697203035661402038911501013190897777446660163502080000000000000000000, 1041530451577514826917783657659606425410693688099644375040000000000000000, 975328766440563259968792921729384115966764271429893488640000000000000000, 915414235400616992265706145972076551867861159217966612480000000000000000, 861445324667655386593723158745219757432777300015119859712000000000000000, 812857004075950676708730405937991459633751158917674565632000000000000000, 769043330754213561904215425226231137016252370586349600768000000000000000, 729430781203424594697678730720722585649837588157533519872000000000000000, 693504154979350812420666691744926115149186029702133212774400000000000000, 660811917156505392314107371240545508817759819091891611238400000000000000, 630962979524871982496150043775556785962594167505204491059200000000000000, 603620342723226812112934736690849059678369480637320632729600000000000000, 578494026289206719349898373139793109946212151915380673085440000000000000],
    [0, 0, 0, 0, 1047216333930125054083685315868613422425207165326129034857307556896833536000000000000000000000000, 1745360556550208423472808859781022370708678608876881724762179261494722560000000000000000000000000, 2138066681774005318754190853231752404118131295874180112833669595331035136000000000000000000000000, 2342176902415015803832538778222810853581562877634504336757246670078056857600000000000000000000000, 2435070889906869200074896550696225568531839018640526797536400389221384192000000000000000000000000, 2462427281103657726447764426996315187518500590850924284821259976373069414400000000000000000000000, 2450996824010809673861367822853218860125322160274513110448101317150936924160000000000000000000000, 2416679840835871033463688722760850253981600295260468439303977084952552407040000000000000000000000, 2369105490437454813855369799509059182923651670210764086818557662565425479680000000000000000000000, 2314203314561982812128877995173083090717863774248644009524390403332884135936000000000000000000000, 2255670478857152460643823221522583949371581402543704228902836842563043852288000000000000000000000, 2195828253782826170457746458947943156978861595781756746834345012841456599040000000000000000000000, 2136133971447897342478427898435255887113580748800775478664429939589457222041600000000000000000000, 2077493990531539736257718345210343019146629056116728623747261516255147012915200000000000000000000, 2020458955131016862957756863526547459412146189090454237561608600789472562380800000000000000000000, 1965347839225151776574775150508283619398901220782938729468720713698139491532800000000000000000000, 1912327999548437767039678001282699297892582539471973985857651497563676485877760000000000000000000],
    [0, 0, 0, 0, 0, 1059364729330252912688837795362291668849495562662993190161644709651598336944295857547640832000000000000000000000000000000, 2207009852771360234768412073671440976769782422214569146170093145107496535300616369890918400000000000000000000000000000000, 3163380788972283003168057305595732066703354805174215776177133507987411700597550130176983040000000000000000000000000000000, 3896598506726323792274451983404355235652426965443278192515864452862013327325199346396299264000000000000000000000000000000, 4438797478195361898098460255114424751542651522085945376504364419274648992351714196712325120000000000000000000000000000000, 4831117685596938414213836446646177960601882970358461844443995733783549071596776006386450432000000000000000000000000000000, 5109361246655143949120352177403707817281984383447294668972023379611033873163785404683596595200000000000000000000000000000, 5301641693869192862534378710794184976247738876417202258616255885569776099964021105141324185600000000000000000000000000000, 5429254504449058348339856311185579940691407132900561995657253232208693340216792061933361561600000000000000000000000000000, 5508141153041716567395927110774556157580264354006601768587638661352353191546773027415161569280000000000000000000000000000, 5550217494544383011316848961302594774237075881744932645675551846009973715606457448988315484160000000000000000000000000000, 5564418990982512757627598951315679453397077986132305315531844112735670276358608801248030228480000000000000000000000000000, 5557481818982317168590240416263671428591616142341136992397843708259429776570348864894534680576000000000000000000000000000, 5534515245967448770234425170412832652793067345219257462622747289349058211689152902506412507136000000000000000000000000000, 5499418671783043116503554612634615073237783814921090214268191408366670745030304977666776760320000000000000000000000000000, 5455185819439719021338349473557167632917686178018156687161347905862065032145370539314630025543680000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 1071654054074219381764002415219352505708776385102476623851362391859346233584449244122774030991704706760310784000000000000000000000000000000000000, 2679135135185548454410006038048381264271940962756191559628405979648365583961123110306935077479261766900776960000000000000000000000000000000000000, 4398246846929608712656426579129425908846436413858081143723299816589400167002843772753885085528454733995442176000000000000000000000000000000000000, 6020115875989156471446483938088714492717728081867338589727977436491345925145234781567472264839511533254449561600000000000000000000000000000000000, 7463282870510807057287873880412900979065880909964976452883829782542440631662996710697044781517316184797609984000000000000000000000000000000000000, 8708673906272360667402906121161239134986776292889529177375435815147166339890114454445187603670698955449250611200000000000000000000000000000000000, 9764848059666011925998365272288127696515671783497113031030329706641276040220965514612915633587899270855602995200000000000000000000000000000000000, 10651013526677790481828272278942862940356085859457820827353796295332671584768968104331596675773464352179187875840000000000000000000000000000000000, 11389112694425426608585953602168814731256230174813743769650113150323831408326818977538944045771443817401401999360000000000000000000000000000000000, 12000338125685630802344590798988806963278480580492613948955185088772612932960006699123286128813499229887361187840000000000000000000000000000000000, 12503767172601274756009435395900808430409623807709551851476811343664514173066952499581930425761246952015192391680000000000000000000000000000000000, 12915984974319554823139673031705057227749982615587807239738480927268047223149862496173972957996624599121278271488000000000000000000000000000000000, 13251147381778782142103840404044656876096998096264989955566390545395327781084499581708911291803218105290073309184000000000000000000000000000000000, 13521219948876590836632930346720589638304445781498392331725499794603240763748885579251951698239783232351007408128000000000000000000000000000000000, 13736268508001655244741442283788785114652997546820428636087111026369153842302693238216814216723863821377102413824000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 1084085943034721687830329784560763475849148330181803649650984250305889160399966889572646134002314513694456859007814997542699008000000000000000000000000000000000000000000, 3161917333851271589505128538302226804560015963030260644815370730058843384499903427920217890840083998275499172106127076166205440000000000000000000000000000000000000000000, 5849547067624852440584487795859119588436029531605982192908435850608860261324821341652403098054155396809673468396335090907480064000000000000000000000000000000000000000000, 8810331326628362587312762324363788076817088923654595702261939942561182774977369801518807128615800718528203387610155750284224102400000000000000000000000000000000000000000, 11815104296688461026293179960542522266807883722966662606234287502308999845900391454907897523816216653278297542991471371993743360000000000000000000000000000000000000000000, 14725137377586215189299362830175549110504309591600732042820686416744711542497660793533336747540345249776491139101422605788669542400000000000000000000000000000000000000000, 17464207097983803694362616627959261618685249370416497775254215390999507138533621969634360456545179791190293191849189813681158881280000000000000000000000000000000000000000, 19995943913810724679031762808605307587188610832854723392439671861600346108654356824525050696763152606598737262940552146485363343360000000000000000000000000000000000000000, 22308219204291678941673040783614923184827484817675145991961890288753282933234041278141414192198433963753840788637225791927363829760000000000000000000000000000000000000000, 24403055634198112514627894178272408647035978828209543327952521842503955616932569398875790602256283197860890129144682789223163494400000000000000000000000000000000000000000, 26290313259495196308736673876465355261404647042738145120529876168227646375082033994151716613139790202120197829647563087280187899904000000000000000000000000000000000000000, 27983819196410948748198456480830783235428802399915058196386072892137423499157832012717730967655393025801172161569954962526068277248000000000000000000000000000000000000000, 29499039397102534388799304615036981802027865444869466988978179513585079208059433281666398351699769571090031396028411951128961351680000000000000000000000000000000000000000, 30851711038331812243012457269796052503791192479117799587356853590854838245288039733989381188926540932408227815595285560700451160064000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 1096662050050051186603019839453930649943016293845078046648755317047003655141095739510214189108768236317956882117275844621385918578306423294263296000000000000000000000000000000000000000000000000, 3655540166833503955343399464846435499810054312816926822162517723490012183803652465034047297029227454393189607057586148737953061927688077647544320000000000000000000000000000000000000000000000000, 7524320176732295641415163898475579737109028460548174375617848980850275078329184657195080686385159843625981941193531489485620052467824626491195392000000000000000000000000000000000000000000000000, 12368926325610808800010541355915119673107297662339718227989341219397732891920080743494369479198061006100956278769015799382501735372546798284649267200000000000000000000000000000000000000000000000, 17847307519964813538456224974045251976807010250460442118932400983859758269252722340210064654949032916875499872350508346721746472572937992753119232000000000000000000000000000000000000000000000000, 23673002302816307160057665278598857634391205823477779301117038604109047196697394545205958130065816621392741647257525902123940474273989130341842944000000000000000000000000000000000000000000000000, 29627575233794659739314796971239409446249365715539725702117395127204850619426980587082423896256255666880093813918842904300036066852250106266417889280000000000000000000000000000000000000000000000, 35553720608326818372244539338593638340977373475536175419033714888666306307497583676445047807765369010154735664947137942059210305673889236066269921280000000000000000000000000000000000000000000000, 41343127412119070506314350450275430339639332558069686577612237686941611054643691326928032716661867241262870188003256084673655214053614283112222556160000000000000000000000000000000000000000000000, 46924581152770824698005768287701571004845086124455098425865749605854673811481111059087795161801985700641972948633712989855315177398719191353030344704000000000000000000000000000000000000000000000, 52254032895424170098936383344219388553697385718104942241596763434882583389473082161172154326137329550922853135244301110626448184533832337766507085824000000000000000000000000000000000000000000000, 57306877666057232124447405207927863120262522562355914704863199640395473568775933329679260874225133246205520458445461696154336898779540177984564494336000000000000000000000000000000000000000000000, 62072169513090374528609871569839030056382427277878690195840250201948994399674916363344439154446382446555759850066762929310142512476272848968756494336000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1109384048144106677351224032333536404705748672194014944037609278351476198674150475810683812828153674432657687099832587851502652717090047867680692202329607820541952000000000000000000000000000000000000000000000000000000, 4160190180540400040067090121250761517646557520727556040141034793818035745028064284290064298105576279122466326624372204443134947689087679503802595758736029327032320000000000000000000000000000000000000000000000000000000, 9429764409224906757485404274835059439998863713649127024319678865987547688730279044390812409039306232677590340348576996737772548095265406875285883719801666474606592000000000000000000000000000000000000000000000000000000, 16801775490260293421078364528584788507102550549916161051747375521921766956169824810385557829145280198404049651361283964203764828546539481907116816833754456220971827200000000000000000000000000000000000000000000000000000, 25961705341941815898187195041388722165331838935484764649574573381143617048660089129670334123293571969644113356357974597125572929340304340681253282189760327460061184000000000000000000000000000000000000000000000000000000, 36529746301771692197279161423192393432150574045820128803592034133196982353846208816343578085582343807251066739947143503886468469369938341417070065623551562461531340800000000000000000000000000000000000000000000000000000, 48133774152754414477985574170385327452305991604405973700267218069088749263209169443417376108273399205516839167069399802946578651940002600284836226735419728216163614720000000000000000000000000000000000000000000000000000, 60442952328610587271428372624691607567834519674293609029224757514123835682653372385152636266052589703739685001382930650218421771224391393609361353257095628300620922880000000000000000000000000000000000000000000000000000, 73179063873313457426995147212882768271207592719305497972033780572985587916670044822385627099747469148368942453581258846746786570660193441580944421244189835955808501760000000000000000000000000000000000000000000000000000, 86116497132109941720721119875984512155030605999415866964052930116288791421579115402545865871480480187118579335758684108688188692551435473106073546834815921717396897792000000000000000000000000000000000000000000000000000, 99077134072527376059951696613004240817008770106953976003993881676328740656243290939021208023739594860866209981926702282063876117462665995073010990434838887532274384896000000000000000000000000000000000000000000000000000, 111923468292628466649291663082304159310429061588963241292332169714401090868352571022258781172150990843803495232893314624486179886973136781676068451769306155741410754560000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1122253629748960015813209611157324261282018562635722210815505053254677813266476482110346772706816753533195033271264149560922387051636811278827987681482056295345490863176528873652224000000000000000000000000000000000000000000000000000000000000, 4676056790620666732555040046488851088675077344315509211731271055227824221943652008793111552945069806388312638630267289837176612715153380328449948672841901230606211929902203640217600000000000000000000000000000000000000000000000000000000000000, 11573240556786150163073724115059906444470816427180885299034895861688864949310538721762951093539047770811073780609911542347012116470004616312913622965283705545750374526507954009538560000000000000000000000000000000000000000000000000000000000000, 22219063183432534757524031954232857423021075847739194604409756297424211427935586461781935062410656696688465554558153405542984204751503812194018006110453767347430517020251970963767296000000000000000000000000000000000000000000000000000000000000, 36611251587397713247355415975096216388379971887836950421989038550115350132155350398012455696999437175086826975164547610603644250039581101745214546049969455155881761391446107598356480000000000000000000000000000000000000000000000000000000000000, 54481620613429934529803099930803821340360876889004787559928624565706911454187820845882742725418805812530312472825641641850119657814973050271640571868462271901021373392053793579859968000000000000000000000000000000000000000000000000000000000000, 75416696112192912233970812071316826475062312093426457003551415951798541522348179073079727923669132566813520897096198690617137870069896151330465576879683367934099933973508067267759308800000000000000000000000000000000000000000000000000000000000, 98943318663691991543076698677751972673625974225325917140984845714389510019799783650167305168964205989674793485092457010055500236931621281393244388405148094066393569566578568948246118400000000000000000000000000000000000000000000000000000000000, 124583157760249515729944926893559286005970415387541101454933229061511346597512501267504712479418379301562474114872285103917026599219595127258320663981626048357532605380782049370465894400000000000000000000000000000000000000000000000000000000000, 151884285068723979222773441404808529489669171900165082776240048139055147645975733948186890659878955187095760073093476663375542485606408839183991730953280780144482184403497721498456555520000000000000000000000000000000000000000000000000000000000, 180437327634560670324275141221651381618659626759856864899092498640133204379920830985068416536857205688372421222232076935154328216648762983810410310238008780878406225170320699084022743040000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1135272506930003634001782191508143718127328265227943973201296218586432633676742646727845239195658642072413518736792716612593617859471334625384818994754126300140189283451750138707740072154510328332288000000000000000000000000000000000000000000000000000000000000000000, 5203332323429183322508168377745658708083587882294743210505941001854482904351737130835957346313435442831895294210299951141054081855910283699680420392623078875642534215820521469077141997374839004856320000000000000000000000000000000000000000000000000000000000000000000, 13962275067868308582063585146950850866690960817490894281524275021642862460010494634409818879274385104932252372797638202228495119646692594594142461386871928316307466812451732608690331026289151329697792000000000000000000000000000000000000000000000000000000000000000000, 28735402756137664898551359866100400215391614079972719380019059182741381839282468305041574445015947233039141762276381480176471167049264541731485121618260953090735895206868829812978516680502548404319027200000000000000000000000000000000000000000000000000000000000000000, 50302492551706709050441813879581468663355296464878555717675836588066844799639258748866223762520371388654732215764990013774037412163977124571702175198406861824874804735026027340988120656566065129586688000000000000000000000000000000000000000000000000000000000000000000, 78948746945517368000600598281511563793539962565955213376221247357016533266145780129057067073239857282311228311641558120779669289537000028803689795963314044506699641840796424211733539874474701361669734400000000000000000000000000000000000000000000000000000000000000000, 114573456765372252260473728296778588640961899653617421703644081306253049564764970033379840144855277108229976844978502767706148886108338509382114759572686622158782244164892915482776530691808201608370585600000000000000000000000000000000000000000000000000000000000000000, 156805410906675020245551578658189050219666296038040237423234095580110994332017796256858997155419869370029717798197935104115191276830456264085649281639704337748944102818961434067393530514158522207599329280000000000000000000000000000000000000000000000000000000000000000, 205102473172093356775302169270586003679185192564926174951401557854173831680921160892992515119116521364920788521844151115991518586757542655898884701513089497852461138925251227299807244927561920047868805120000000000000000000000000000000000000000000000000000000000000000, 258828964382881368830604849580876146322863463607876984697502598249341183444744960289913273349878746860511820512321671082757898022064382475652516718040366662907616863190585079339177262520982608368338206720000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1148442411613709918711042235700651558259607047799081171164266486084088986305256959897297545530657683104886087994796703083772706952060111328992591774474584818004273151276735239916065649036015418833041608771496266694656000000000000000000000000000000000000000000000000000000000000000000000000, 5742212058068549593555211178503257791298035238995405855821332430420444931526284799486487727653288415524430439973983515418863534760300556644962958872372924090021365756383676199580328245180077094165208043857481333473280000000000000000000000000000000000000000000000000000000000000000000000000, 16604563201248222574697152324505253779836818566095048599750019611299119926996840211848427012464092334891478022258102332086213721348535776298351222739278372160311782645542797010453115842312389597294393260154550189293568000000000000000000000000000000000000000000000000000000000000000000000000, 36469958490657039099141907441395737192454271402630729061884505129613849924831708634368208583603890026487708997142171414178343188871601489069254096104877405750632920493298657551649394011262687788895751421510760843234508800000000000000000000000000000000000000000000000000000000000000000000000, 67598097938799162598089406594854106368653042442392531695938367843009430502511902177288197325147630943693197405995813753778574502301923610191549623912921362887868708077428146510944983938376402354619330630879542624911360000000000000000000000000000000000000000000000000000000000000000000000000, 111611569458402579333549882610278207712044141231224860210669772106136388823687183256431543054244923491879830484229634171973756320136142326471365199003703061926057846451309392312067032295176603045381610670157756696939724800000000000000000000000000000000000000000000000000000000000000000000000, 169485022373727953197795017658498271454912598233035748429934068449687765924200848159639421488792584154962930324951325653368285099225033299709660936327370022920331609406722655482542824799469595439068872960003101759278940160000000000000000000000000000000000000000000000000000000000000000000000, 241616549194447693755181437717885687485183773497255776720693073655686564614229081017837225702256916899363675158830059613096183394969693341045719770553661829823904349441534262809955224288697718110732389342888292650393272320000000000000000000000000000000000000000000000000000000000000000000000, 327932854379427348443760195890317651272974758231736402996967669096868813662978761440045081706679246572912243745032690807361158437835305396986228133126967160448772975884087581067233741494793668513006127982161750782398955520000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1161765095818032747996177961743407864228410208250415974424205624178881608396862329560679430611228877323035002992532820629946042786145373623619949350882969464856607747389840816792491502743425045623524601547061056044565083779204248502272000000000000000000000000000000000000000000000000000000000000000000000000000000, 6292894269014344051645963959443459264570555294689753194797780464302275378816337618453680249144156418833106266209552778412207731758287440461274725650616084601306625298361637757625995639860218997127424925046580720241394203804023012720640000000000000000000000000000000000000000000000000000000000000000000000000000000, 19507972233944466560102488274274723720168721413538234903873119439337053674330646617206408772346884898382629425249613613077843968450691065429951649516909862264050538424921077048640586483566678891095017267644400232748322031792471339433984000000000000000000000000000000000000000000000000000000000000000000000000000000, 45546570298177152391579788035349659610458441321787835901014157716072246464010692496230303492138927680309838020098918665085690182970538207960826180986792416769901507992808564836861928442277185052542273290837140901836046492866006560958054400000000000000000000000000000000000000000000000000000000000000000000000000000, 89119473363695153219369039827956276869628307326729573051187687480504874198679196140784011759841416117129635373510956992330940491922719088819573397671728413857786732046554587313120277835376913920082706759696130827316753863802830071005184000000000000000000000000000000000000000000000000000000000000000000000000000000, 154438711801498965301841407903695511195561426810434049901708327956221081966814513793977093731169329832093440131788123394016990117206489621042385947724354052488655015061965563331782724170083582164608593757299236925910019458315263731040256000000000000000000000000000000000000000000000000000000000000000000000000000000, 244950047894191750960835886066746966161723834353109489153197173924450122975582413371135548729806941486426083070277539401398141430251871711555531735719933687332373306093596616872327443389298805504631837048073416015416712525531789267000360960000000000000000000000000000000000000000000000000000000000000000000000000000, 363228840369689785649054893741993374141804003534736270212127012331735102020638386190023040159411312962697777585006891761474379555155157196577258656323891575631312084889518946626181500190494601172326575876914343814390102860924030835815874560000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1175242331885481836389394972598871098493803461451688204888029017593347819431125135900742915391038397362223443808801532675712808632678087703075618811462744008187715906308201542246186987306221944156990384880236563485472111458225142784135533368165284184064000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 6855580269331977378938137340160081407880520191801514528513502602627862280014896626087667006447723984612970088884675607274991383690622178267941109733532673381095009453464508996436090759286294674249110578468046620331920650172979999574123944647630824407040000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 22680544724373291828653671033696269324404720967876677231832171110360511043049283004640031679664553515761242710726801800734763161043141706436438504701770594435789322941878417263209400261972158213974140830431787568931437484322275498591060050209245310746624000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 56093881225956312687222714858820932764035722991584836653303814628612864255588554171677310928312266025211013038385279079970040610553046356405687035641927340864870721794791826944172635945982526645744944777598550346804737408748694129848720809316837101037158400000000000000000000000000000000000000000000000000000000000000000000000000000000000, 115549456540694892569045800836745594336030635786017529394912392738308305377119135257214068477714470963108342092462422181391696498337812502471997462442194713826232789255265723942187955424357211236674057007488254989484503546500613301849720659870782710611968000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 209716290587477154437895256009345392961136999055605389138139153447370954776232250912390858451406114597827809439243039029664161900074993267931913259188847453330283990938387054699981692951483388682935095649901694958803160197667016085368361403482932264933785600000000000000000000000000000000000000000000000000000000000000000000000000000000000, 346832692547125772147463453790927302736551774322887875933132063233778337321316142104067145458103744997653798927772894188010164799168200918639599798100580674436191040856133098103820289580587539706416485438805020714555750400651731936982404100623204310308618240000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1188875912718900895184011104691355875799335879067068819536197639812527279193102584433174476111379250970344124727163937157189177995672548402130782081115744906447409565220569870955588017653751420011072161268562298832812125280342695623301112393351819888328017274894830010368000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 7430474454493130594900069404320974223745849244169180122101235248828295494956891152707340475696120318564650779544774607232432362472953427513317388006973405665296309782628561693472425110335946375069201007928514367705075783002141847645631952458448874302050107968092687564800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26130501831634175925398577405195426020172903175328283429389343958379505823931733887020814006198023120285688574732457368767387141363219553421832814491189809922958689402243775288711361638014744752326690211215275526429516503557532164220472366145545207962209546354459284602880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 68245467830049731768511350409519481127409446673784581838109984077502325465857305936157335537567153959202167108831928482889505863961080494011897376719973428533123782987803233338945394811995697109466597738838252377386072420678838545695663912982492517466968181451760922001408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 147635099326327806693832200744394523387474386828563731946846383270903588279255165915718867759412718371184942751401947048584486848222742597329705560994572179438011760585011261601079953867597327126042190906025957865836486625072764416641516247995896169538198597749834189373440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 280078738193797716752964181357775831580755950479539050868215912643922239006610083818943677215823135898907956395495346422020689069587342370252167860273149050967542579664089733266630104469581063023014571395651801284014793689429450958712026224706323522557292512528309445197824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1202667652019980973812505667932807246904711833540933238041839709212361515412826825718674990075107397420810563322628187079225178346522417352233701029829165281007879392074155479896417827968281650631934128094156597392554199760333011974362121456755738723780575686731860735093346491303372783616000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 8017784346799873158750037786218714979364745556939554920278931394749076769418845504791166600500715982805403755484187913861501188976816115681558006865527768540052529280494369865976118853121877670879560853961043982617027998402220079829080809711704924825203837911545738233955643275355818557440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 29866246691829527516343890753664713298133677199599842078039019445440310966085199505347095586865167035950128989178599979134091928938640030913803575574090937811695671569841527750761042727878994324026364181004888835248429294048269797363326016176100844973884296220507874921484771200700424126464000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 82139973470646144991072262109314563098319772468191034726335352436039083425815678072834170942518585044957248862781204014201673708514987545125428014224313786534910370109420237507518122061663325105474745515260350867471836002520077434493424817493719259021761873893255103279588355455110540060262400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 186190537835166649375384015499707918840393253166430910221763278392315518026273704556704105200557121482763947702477846295161242266320733940546166447684927673371991257141906278508909952854243085117576084473209534075380190201669194011792455600735422244293714321482992943614155298363029235695616000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1216619384530540712210756146024721298089860715800444884389222852856689093931004310298910946859001521909356658446833293323288792803930309941600265251021739383547575365928678557794681758612284654191297719595570774063077442355372086594054655412706528319535722618445279008218480389648229741387458217747301793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 8617720640424663378159522701008442528136513403586484597756995207734881082011280531283952540251260780191276330665069161039962282361173028753001878861403987300128658841994806451045662456837016300521692180468626316280131883350552280041220475840004575596711368547320726308214236093341627334827829042376721039360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 33896367852337009287427455957299873944003619387440172751177514483757198922577703423050213324988292402085686900615938700090518310620613913095140723521522350047172724778512905374112938996892264115385322576509930177368518741178838968162133871637351330680398049619461523478975995300477067516989460900015102754816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 97921244588114244485275954335403152793320060357530205265513234991000845983542622614639267392088353742917874883940366417083526978407262198380637460195719862360850810719622097968464963460937496885872316759513785581598631894538247657601712440197563102599743122721306008434392094898397946599574215224295041898905600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1230732966276605602148228403947332791103270716428416913742276654384333931203862360286189850041381092530469295488441782609517760739406912476563071992818991278229275047796567381131936132985683374985302831009744892755768705263759377167767109319300708731730565879710178241667352594399994275252142873663653595879023634822991970304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 9230497247074542016111713029604995933274530373213126853067074907882504484028967702146423875310358193978519716163313369571383205545551843574223039946142434586719562858474255358489520997392625312389771232573086695668265289478195328758253319894755315487979244097826336812505144457999957064391071552477401969092677261172439777280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 38229642764967061516729344797614024823645346629057700383119468576813372738019974566389772216910400186727702491109722872308145442967827218803240423776939916579996856172180874276410766130867789835480969188240200731226065407255525653273765833230778264979380702638497411631792139963549822175019688013177239821992171656689188077568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1245010274815318727861475907524304768993143340098981393047328971277909848896085713282495502875201398076675211824802947733648041422501191117862801451330634785930785204789362306246184152639241681919016446926302494854846757447178738585753834279329341963751386620537144350568049104844323169167346514828124427236082188345733558249059166925250101248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 9856331342287939928903350934567412754529051442450269361624687689283452970427345230153089397762011068107012093613023336224713661261467763016413844823034192055285382871249118257782291208393996648525546871499894750934203496456831680470551188044690623879698477412585726108663722080017558422574826575722651715618983991070390669471718404824896634880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1259453209484715833005484849804895275109356412584541719711841360481710960676676341829766846773433126879736225672605645118461288808806687961744904285955169390464785793611119473985519686163738248293019458435818722133470055961859801075018278726998399408267734992191064904589223306178341229460001131266776392270258573452060716630179434736372106491546864752500146176000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]]

private def bTabLit : List (List ℕ) :=
  [[0, 0, 38798760, 38798760, 34918884, 31039008, 27713400, 24942060, 22632610, 20692672, 19046664, 17635800, 16414860, 15348960, 14410968, 13579566, 12837825, 12172160, 11571560, 11027016, 10531092],
    [0, 0, 0, 39248851029181860375429120000000, 55602538958007635531857920000000, 61489866612384914588172288000000, 62770905500142933642092544000000, 61968796044586240860610560000000, 60227085016441616373183283200000, 58091241456467354817832550400000, 55830649650362739899908761600000, 53580199500446189631540480000000, 51406474081505422416069012480000, 49340328932600942504218030080000, 47393616548109521219384574720000, 45568061369791015240589564160000, 43860088165154183095529131776000, 42263493178558192416853705728000, 40770933457372828322199871284000, 39374754633463839016457482452000, 38067442463242697723758271331600],
    [0, 0, 0, 0, 39704163409111785541796288305432446306877440000000000000, 72790966250038273493293195226626151562608640000000000000, 95565715538876006033240232824047818680303616000000000000, 110399632145891381464828012760382996536623104000000000000, 119739432622436245434787268608950910121410560000000000000, 125361081746925883597329366753290077113994444800000000000, 128466628500801339671159333531105766477398016000000000000, 129859988826457717291663054547688675002548224000000000000, 130081815721692005569662507377411861071118991360000000000, 129499784305569335244355333056577645002243440640000000000, 128367038552474539205822868587400573434493665280000000000, 126859928144423685332537598213259615699583631360000000000, 125102587263998573597320389210997486678293086208000000000, 123183152941343243365849076247463993112361172992000000000, 121164621485844500071448951883354605132828442624000000000, 119092220932048966217104449242627117824599195648000000000, 116998487084279721758835998092971854047849788211200000000],
    [0, 0, 0, 0, 0, 40164757710878436991332681021319280232105447266382972746465280000000000000000000, 90370704849476483230498532297968380522237256349361688679546880000000000000000000, 137396942002629986541183879660429704460660717523751752603533312000000000000000000, 177371103062334116134756764394495039034257331070467861706178560000000000000000000, 209965122712630308058278721810605327952771473792592139192893440000000000000000000, 235997520596336029996153559988717607358201752938669536675522150400000000000000000, 256538341399751522108815396572016213137215685110961588785066803200000000000000000, 272599165273355441827616114362827918332772761810363328496454860800000000000000000, 285044063905340881522454558679812505900076655305290601770579394560000000000000000, 294580977877768892081974079505336640999665740040639760331440128000000000000000000, 301779497892125820535924289851470616572478053393728489597781934080000000000000000, 307094629777487048478545498349418865585197228723671921909508866048000000000000000, 310889275390123928680168529218541224049441323151787688152828739584000000000000000, 313453283713197104621009412248651959730826336670240874876016525312000000000000000, 315018851266550582820345426106874651210858283763713493480589230080000000000000000, 315772700185231200495100832880381425558760548810592823785828227481600000000000000],
    [0, 0, 0, 0, 0, 0, 40630695208234778743379926485910523709454230757768802152460310146226589123215360000000000000000000000000, 108348520555292743315679803962428063225211282020716805739894160389937570995240960000000000000000000000000, 187239787084615272042409161222570996761068246742051229919254595923860864876150784000000000000000000000000, 267278494543429616279946933073288255272053317054230050826068771698024817061003264000000000000000000000000, 343206378426343564286846967074118603722603099240427548191694389114429630945689600000000000000000000000000, 412656136422266214718269280008278783127145919716909831390720739824972243455600230400000000000000000000000, 474850791953715322560122210591425612096924032393873390507317236019533021083756134400000000000000000000000, 529836457821706057450676366631164455674381333727866756092703214232405593135094169600000000000000000000000, 578054901298880297008503756171515359816619566923032935042294408841882450507165859840000000000000000000000, 620112446684075671251908830776243731270921400965501740764961050522040497446112460800000000000000000000000, 656658450725109858829172909359637188847135959263599729393598154258767355680003194880000000000000000000000, 688324020487041947102938793075103304586648028272950947515716660349271904995344646144000000000000000000000, 715693506833203177802984174266155792779401156403156114533812800127425314625679261696000000000000000000000, 739293577877787570565508544730347066771380417101567238398125826072345637608281341952000000000000000000000, 759591482774012105180160041074958779312606732492478590259796290859251040094156908134400000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 41102037885749443498715172301190667509691054456826433666716014295042047491500868345985105206968320000000000000000000000000000000, 126731283481060784121038447928671224821547417908548170472374377409712979765461010733454074388152320000000000000000000000000000000, 245356331712432094663163625764607623550905766743666683193813096444570444608987127987561086360485888000000000000000000000000000000, 383866393643159038749806097607370062811572982202573910351232479802723714836132878307202558953783296000000000000000000000000000000, 531726750107961834867379415862780598933258333359212363640810998561221902345836592508192106427187200000000000000000000000000000000, 681500772021877616521489550589992292944202541506974510266595204747204579070430698919072947435995136000000000000000000000000000000, 828314260933373668983408968309525218577380766870115147893697536128913777334767233184848057397673984000000000000000000000000000000, 969167819572526286222760647657182980806487201791198442236057982078416176011628716284444174723317760000000000000000000000000000000, 1102356981860063464775686466468004253773632640860704748835198672159055596393166308193622034914004172800000000000000000000000000000, 1227041669975219196352769544961543305286416630113137820569978547328254863281008885750194553907629260800000000000000000000000000000, 1342943775594729749019229695537991069776615050940221683113670802521871366611160062212326377853131161600000000000000000000000000000, 1450140681919524384118344924489206265258588735369419492482848915076214272197037239537261895647724830720000000000000000000000000000, 1548926625585818363795013153770171549724665077487187443937259718747145774992328640457788693489637130240000000000000000000000000000, 1639720720042471716423338686756696619078060220104492384058254919485329662356317034036523421507120005120000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 41578848447052659980409906347516005224393444859258565934419285114776728273746985954900920162679712908463675633827840000000000000000000000000000000000000, 145525969564684309931434672216306018285377057007404980770467497901718548958114450842153220569378995179622864718397440000000000000000000000000000000000000, 312014608554757669269659338882818022538052475798019488532871385382137031754243007103235655054109012283929499235516416000000000000000000000000000000000000, 531035042642982282814614854818946313020991649690910212237418897435808149485119491452709113207335759261938620236300288000000000000000000000000000000000000, 789577897757339479138154861554276996780118797346246387039227432590374119027295116655602053404250557586945775836856320000000000000000000000000000000000000, 1075162020092243939752892173592264584079735328232380187224493450289877555339823265044296855390734658214427022772823654400000000000000000000000000000000000, 1377185530479865218154289347914410741180894298078544837178013765993000388320031540543980712403799474598000092032847052800000000000000000000000000000000000, 1687210607091718692368541336976249954470601212819995884051148349428640537248122370659143720806742904189889075574158131200000000000000000000000000000000000, 1998796503089607789981600603688247227009444844237423014325692506518307912126752292174707233879770408147636469807605350400000000000000000000000000000000000, 2307181481803819183000987458063071886453623704984521951293722942987572400662059629011776408420504340130480979582291804160000000000000000000000000000000000, 2608947833210100393830557904523795526300928662774229889817917269863542772288785193945167176606230632405801586293850767360000000000000000000000000000000000, 2901722676349562570532006552808757255892502032463304381988452483544179678933362068631054968980661697148212180873138667520000000000000000000000000000000000, 3183929776731482846403712388447266579906588877742343536153275644551746803842536617409861930056155746035851119803351695360000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 42061190323177838432923886032024767516236902267124556169932621691398120120959819356475599918083640261347945002998052214059768563630080000000000000000000000000000000000000000000, 164739662099113200528951886958763672771927867212904511665569434957975970473759292479529433012494257690279451261742371171734093540884480000000000000000000000000000000000000000000, 387488715852275836563311300070028170743332462135884973715504277332005181614342335821531464245345535907667943340119556022025617892442112000000000000000000000000000000000000000000, 712844680304699965728543021734184569749427472462127504098039798802052700369447382933954354213549694424643314681018725422749751273586688000000000000000000000000000000000000000000, 1132687466945898966936855773021789221474698859647830999570333421163473076441086391971208441348375173330687319690421112710320558618705920000000000000000000000000000000000000000000, 1633606359362950017254675770762090317050518433938176049233533985416017454056144134418248226249435411971233810411576553323125328909539737600000000000000000000000000000000000000000, 2200452115693861445060655122019594039202207917880166789052538185777638505673406577964853318990476858751715080854601514759569896611250176000000000000000000000000000000000000000000, 2818380956257347238347850938354354898012210575446432333291425733629629442150320445841191237559161428792114892235225710721616050110070784000000000000000000000000000000000000000000, 3473885130917868911397506708759200659162908385640167551278834720208284000205260003924947180182003714417975471787261645241291547265120337920000000000000000000000000000000000000000, 4155210165684800129837406899149820693334924318004605276620068583017145455320293948353125731873696709360829977046931217461637779688605614080000000000000000000000000000000000000000, 4852428414274663247752070724511259654409637841702919638842886730997700741067706724657765490352633833394374694045133203420532674260432322560000000000000000000000000000000000000000, 5557335650145750247064444076262161069423925238054012750130099694253793986344183949706208763604239258884835369045064373059626071446100377600000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42549127680999923976725782026211586343783102860984660313193861844830603534942139734279317871825712696523692759616477349262443122299252123852530998312960000000000000000000000000000000000000000000000000, 184379553284333003899145055446916874156393445730933528023840067994265948651415938848543710777911421684936001958338068513470586863296759203360967659356160000000000000000000000000000000000000000000000000, 472058933216426934341785481701914099602971424518813148030267456134037306995996961385309987722421934749765635783078362591539438417953369396297246686838784000000000000000000000000000000000000000000000000, 933519981853049257989367967695447720755500576195399561223267181864130695148568519447915219419361354022341574017696695176642212761926647291375668523171840000000000000000000000000000000000000000000000000, 1578949843049063716009832087579356606752908975495219906802218091940886301782298900189836922998420182547159724264288081614296078989430882250843895606804480000000000000000000000000000000000000000000000000, 2405053531180027442634007964275101170281843243939647753066914946165345582075861443595155476952026752446845385896687622963476684557390593223850554662112460800000000000000000000000000000000000000000000000, 3399645101318390982037307131706508616537100182341889135559911346730051655758893529473330178144005821709200051616111002052736793306733538640902532144457318400000000000000000000000000000000000000000000000, 4545435327273153663431177336625930448396913937487597818294589276815728341356527992753550179978889246751706817532472961413021682295157869608730220350249369600000000000000000000000000000000000000000000000, 5822792447844873318318511852436949240126828716493740991221732956942319866596912767788020814139083122369111950531461920919179630048737337774417531751020625920000000000000000000000000000000000000000000000, 7211598160737158672674273060484839106347283094606654377715618877545300680220526139612718145174718700839846821462253036660003631567779793475059470356080230400000000000000000000000000000000000000000000000, 8692410033207628510979577318200828627265532296671126378146671652831389582969117112345356788467462115537969153458286234850203511586424822404067970166145679360000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43042725431771640388947576936741118917441213352774259250128633364532120678070682514864526689804455657430821763941500616229367062133724665606654933392057894723330265579520000000000000000000000000000000000000000000000000000000, 204452945800915291847500990449520314857845763425677731438111008481527573220835741945606501776571164372796403378722127927089493545135192161631610933612274999935818761502720000000000000000000000000000000000000000000000000000000, 566011839427797071114660636718145713764351955588981509139191528743597386916629475070468525970928591895215306195830733103416176867058479352727512374105561315611792992370688000000000000000000000000000000000000000000000000000000, 1197454599668197003903908944210268031216397533420478888763474431400362004502909452936102641472400207008566771309208650129697690191763294325602918949041132861466204006514688000000000000000000000000000000000000000000000000000000, 2148319859301414767106344928495070591206141710849621494827383804529229984017023642360521952473455646736240612309027142301968849454723731651375807399095042380669591014604800000000000000000000000000000000000000000000000000000000, 3446943954691776899638788507851113586543125307959771152245069001528537504754556428804083699274840339164819592901623612047034890085944429357228355165790517940784330691103948800000000000000000000000000000000000000000000000000000, 5103106634579018911688485467130257025764536830294561247407820702728997987904185338338235909487165048938855864223925545831668061665596989322054983342362365229521647424031948800000000000000000000000000000000000000000000000000000, 7111990062464105113887528630418304839244458751477230925405079081765392748726972783988816290105225657786312312383843970194724681536826172931574906467809596069107886529393459200000000000000000000000000000000000000000000000000000, 9458187014704797792422045719794723439405114277535458511092629398313941099607323798493478306612882154199837020797163269074110483658170577814108631633610402308610152348285665280000000000000000000000000000000000000000000000000000, 12119194839670251499995693674612409080136381073967903918721681369736154705189099105801048287288723389538434281928296265459197142685587250184123764137378833969537982540231475200000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43542049239758759903132924532986346255658330527248353484100184840015463354250837075043637951026333584313586129083792635418333073843564247972540175336778746509598817082578981401902962442240000000000000000000000000000000000000000000000000000000000000, 224967254405420259499520110087096122320901374390783159667850955006746560663629324887725462746969390185620195000266261949661387548191748614524790905906690190299593888259991403909831972618240000000000000000000000000000000000000000000000000000000000000, 669640432266456595010265101880219183456812074900306969624224092685404480168915998516608615321825821915422693343534494238871114064819148496944357446533543139028871807715829251476765976559616000000000000000000000000000000000000000000000000000000000000, 1509215806704749461309146200896121190494735134219458207707228073426980421484283180617762539869184973514069243663076568068749889153944429683892656410700903330407705665434501472035958792650752000000000000000000000000000000000000000000000000000000000000, 2862909535899622811612096536645450433050970923371762762242960380001570624689516378590527325241020672986302954383068721008541676129016113490980549016072133823342250099625827467022814098227200000000000000000000000000000000000000000000000000000000000000, 4826958031979148010773308036746912738705794070205509039345830827770325393353448945716707319116649446372307189722626870629465777448275657075959303576680306185144562380071097951379367672152064000000000000000000000000000000000000000000000000000000000000, 7470739204824349217409387585267023763048009001185704909460337261558202693440114891543255435664680689581766019814080093565569049822079730789904332520002392219877834630038089045544428000772096000000000000000000000000000000000000000000000000000000000000, 10837246730060337869240710805888224535461543775227069882821116596670071998497210560376317874131601771447397310061978163284222345143001334282629019783728705727600216687441188237542485343076352000000000000000000000000000000000000000000000000000000000000, 14945951837691668571068958325158813068599283286281168920572966338240091832376418931657941396722591133220210936721455849154304594225831942356429506714064516169168195599738373601297655196234547200000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44047165530975547794762986820598506165129858803795343509683523673842539010191855532158452752694952695693474734224323781600032756861342039009995499820906605328827170363216425211688317201905529146485642362880000000000000000000000000000000000000000000000000000000000000000000, 245930007547946808520760009748341659421975044987857334595733007178954176140237860054551361202546819217621900599419141113933516225809159717805808207333395213085951701194625040765259771043972537734544836526080000000000000000000000000000000000000000000000000000000000000000000, 783244250407055470022709055922392603377996642034710809658997435550286148538175453303089820267713165781893829197602801910868360258466336285340239422509815650034686475222583183312841007133328457864521776627712000000000000000000000000000000000000000000000000000000000000000000, 1873549244690984576529951614066020001296726678237407421972132407489369746974830727272549521061765416727481370978199266517286671093149743444709534279014194465064811526619574758630913383871746259018624192741376000000000000000000000000000000000000000000000000000000000000000000, 3747087929132296548141863809095847894816677655698481262058006706329710546912365690955396391700830534565840923911034011660650835564689458955233128661620528428380660288788582939249829917865856479178574046167040000000000000000000000000000000000000000000000000000000000000000000, 6624089249016254908902917643398178096246910566896470954442614562389947205505019279534995796190140674189081159561801433698370142452273933427267404757636503549969285984300320598661592868825623966337870410337484800000000000000000000000000000000000000000000000000000000000000000, 10699264955574646117028246956402857081805556510877957398312443667693815919659625256066477717167224004365011496926754056883061135836541025482750174261124809163075819604862078331479747884368610490388439650376089600000000000000000000000000000000000000000000000000000000000000000, 16133165587162068931750391168813375257897563923675145747549475694115585951232915568115191763595448982528444406807017532604968416620435443613734579620991707249899832802841438606484013452632449776507801219524198400000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44558141502021543845689237052813011652540511541865078580521295969619908398300951525384872117633060088942530155448998531738557151583311765026864610035813542453391472970829744157045851261192593591602661448739178492381951426560000000000000000000000000000000000000000000000000000000000000000000000000, 267348849012129263074135422316878069915243069251190471483127775817719450389805709152309232705798360533655180932693991190431342909499870590161187660214881254720348837824978464942275107567155561549615968692435070954291708559360000000000000000000000000000000000000000000000000000000000000000000000000, 907129497411988596791823384333518228892970580806469891435112717114845301808743538137627021528146381644055009748015861775310792677650255349671918685979104035113628070564475541463858455259112551202377515993915108807409227792384000000000000000000000000000000000000000000000000000000000000000000000000, 2295383779199740372802632914862757694254553361006883869783882001775730012679326470917175974722753809794779755984706257233833792969364205280696412973747689204783019717100553917638263386890815315523712843547526449086033387585536000000000000000000000000000000000000000000000000000000000000000000000000, 4827584171306085003298465161032936777998465250682189394040250101493898711052369239472889998015773925155109888498425019887564169917752032772020538411194772002584353503991605993261256685756372853282035118148202069326822836797440000000000000000000000000000000000000000000000000000000000000000000000000, 8929773034271063271276934390082603113172335874964154816766603467396094584273306959169239842098343303758107680602927225246341445098808465047505848280617991699313909407051880291883875612537933278710442134441801563995948073562931200000000000000000000000000000000000000000000000000000000000000000000000, 15028024425925585947090604804846465253529031685378628084205038758028071027743094801784556713073479123105235776091571521709746415103337638232224241735884677256485389568919787075395468366550583922931262449209594249633271507845120000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45075045129020856261644189654971663306310672851457909291850892203166624592603846277665706665221722516325877552706562699744325327009385676333160746077064120354299958405119060288935847616981489923136181369520050618819629989929238628620010782720000000000000000000000000000000000000000000000000000000000000000000000000000000, 289231539577883827678883550286068172882160150796854917956043224970319174469208013615021617768506052813091047629867110656692754181643558089804448120661161438940091399766180636854005022208964560340123830454420324804092625768712614533645069189120000000000000000000000000000000000000000000000000000000000000000000000000000000, 1041609167856456953446161149276970186236662465142439853885854367328175416627420547733058371522165304481430487113794153053258451098308554003932122907264156714520614872144959618176825878682413929640471924480659169716556949683948155976360749170688000000000000000000000000000000000000000000000000000000000000000000000000000000, 2779836463720772343802603011082766328256317004880883378133082106659178732398499241966596659663974840925819513331500563533769248523574197196453862493021162718701989564419402787541270491230603829935634592700817566172668014332626795240033164984320000000000000000000000000000000000000000000000000000000000000000000000000000000, 6133593784064366272192063527540336064947937789283453644928389118118345197705900508879400188219016859848533901553994725498640879814107755637774246735570741122214673767742366167471338996434543607511491817892734588029900009204947510482232840028160000000000000000000000000000000000000000000000000000000000000000000000000000000, 11849073394093701767166020688635106283374157542115168560053405460043597386918508349291487315959050128023597418290671469588785035068082452640726789594541547711704750855021032764536748552546295077649700224657421060407394886854868646451974673897881600000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45597945176665157254431402087070176021397441988033302256281464726640079642631560677780308195957204930041540462711176553917139091065205282050582196117428253715113224397034397669239669835617151718080472265275927169897595939160927340847406366623436501389294960640000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 311585958707211907905281247594979536146215853584894232084590008965373877557982331298165439339040900355283859828526373118433783788945569427345645006802426400386607033379735050739804410543383870073549893812718835660966905584266336829123943505260149426160182231040000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1187003175619770892249733012941605984957017021085705811374282629682520851030337974699494884051147072227456379017493864097317969421993253613158419585873552443586621062324466271547998794068017048127753182872314865201931445399573973818754079902254264368804938121216000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3332217614903434447895714068537935284630354083504198485116561539646023116439698713623585124270207796760244037267822457342253003882199809521482569016175894639202271924929390110042505853649227676642261327130342512889428528426209823993251040539417976068425379741696000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 7696888349559351579356879786068267911161470360941824954060668486977394806582973871665870177247770584983236567668546303209388035967954235534071665818618483519515076569818564332622635644513483638377869146926960074212918150402960680222682703668703350903448325324800000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46126911207361583296029602688254790699728240931312227032668243539652690898866180828802472536771136827378148812699299078416865191651380244042655702577510318846475496342697237486436830155823664444668786127740244177462557773841948965241510267482682855410465543524498534813065543680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 334420106253371478896214619489847232573029746752013645986844765662482009016779811008817925891590741998491578892069918318522272639472506769309253843686949811636947348484554971776667018629721567223848699426116770286603543860354129998000949439249450701725875190552614377394725191680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1343638484377770120093928968306621840757500551461682413272432044107133175308222792392325356269029239834169326456586666071717935645144997025425858402997394329398792478882484946948666165080680158886164515912633529352669755820537771733347492833214316009060685894915705236992255066112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3958036001178253303155154948172485181087086120015447331110935693367719099598230618554987347441409155980454841702843547784659752915616357776343976482616535608268919450469890027312740489633574175346667899655749885133641052627039652546742495089757982325884804775643767389364131201024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46662013590486757007517692408764684498916657298714618878808208836200203469738568932620698457926473886754648051819453599721958680623920105469150830168094624738157270642031060667185940167062647375272260571734439224650336183493218051670402103491516285366668848731344649014310328112921647822049116160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 357742104193731803724302308467195914491694372623478744737529601077534893267995695150092021510769633131785635063949144264535016551450054141930156364622058789659205741588904798448425541280813629877087331049964034055652577406781338396139749460101624854477794506940308975776379182199065966635709890560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1511849240331770927043573234043975777764899696478353651673385966292886592419529633416910630036817753930850596878950296630991461252215011417200486897446265841516295568801806365616824461412829774958821242524195830878670892345180264874121028153125127645880070698895566628063654630858661389434391363584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47203323511748161763294197128138115711476964345769668962645204054501994550046492794252974088555153888195870745480657707659884282689419152149762707410732221124810325204578976481021986828775965349651154311135847525887566547359916298461944002240301542702869813299629953372906848202668150160954058400405302944905297920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 381560198386630974253294760119116435334438795128304824114715399440557789279542483420211540549154160596249955192635316470250731285072804813210581884903418787425550128737013393221594393532605719909680164015014767500924496257825990079234047351442437470181530990838675456430997022971567547134378638736609532137984491520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47750912982654114372404598269935617602145935741734205016227293767060719956635166789777411306191535077627470883025135497438853314665671339519176255112105766046110867553447546644366518359039612702044768067667649755256808611039336772481675810373311565912318610231064075155673613145502721886881830840986416589647227041824907937752023040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def cTabLit : List (List ℕ) :=
  [[0, 0, 0, 0, 1505343777537600, 3010687555075200, 4214962577105280, 5118168843627840, 5778369614633616, 6253628150113344, 6590538424133664, 6824225124837120, 6980671025774160, 7079044357235136, 7133542800459504, 7154754104722224, 7150635671959780, 7127215453598240, 7089094487242768, 7039809383884992, 6982095859040952],
    [0, 0, 0, 0, 0, 1522806751356979997059784323891200000000, 3680116315779368326227812116070400000000, 5913566217769605655248829124444160000000, 7980987883674394470701522425282560000000, 9800470021768957535045632587988992000000, 11361405692170331051321921542520832000000, 12682071261620991648948364301795328000000, 13790413998221457104464089264600268800000, 14715678245570040731281457700807475200000, 15485004794279794797098492168470118400000, 16122282994027721968623450418124390400000, 16647994806870540352160504775184312320000, 17079466262245652982580363825434869760000, 17431257675578432176096691305874734080000, 17715572708715217852200449101012515840000, 17942636466964740099653951214000036384000],
    [0, 0, 0, 0, 0, 0, 1540472307110909980407624158853280180473424143974400000000000000, 4364671536814244944488268450084293844674701741260800000000000000, 7918455567524274774289745849883319372127976051179520000000000000, 11765357245559574975363229513241927378365776899604480000000000000, 15625855221834554471204265917605758284080044576866304000000000000, 19338481780649062875969644104789893204392893388685312000000000000, 22818679229089369303150065682917237511956054335815680000000000000, 26029004463555802101126427052083784622589391597155123200000000000, 28959768665543887320386166713468064233320252069380096000000000000, 31616998297478417921688324020938252228635152388980736000000000000, 34015113259921198719572091066857466004992996561848893440000000000, 36172543420484507994965180770047550635084936935154647040000000000, 38109149078149963274747242490001282136462450893961297920000000000, 39844741092843383396997039773128808777387625820748513280000000000, 41398267883327764757376750592493384897814441718001958912000000000],
    [0, 0, 0, 0, 0, 0, 0, 1558342794882521866001838771102721637098203543181049027676647247052800000000000000000000, 5064614083368196064505976006083845320569161515338409339949103552921600000000000000000000, 10239610781373904094520415591787466757099445781652142986025302952509440000000000000000000, 16614928231687850899794373351297640565723311596561927706081605063802880000000000000000000, 23744032170026420732275847527488632842418945351535418661172212398030848000000000000000000, 31267334609976722940600720867123239799901721028833900499210086897418240000000000000000000, 38917752804056461768628069070597119766056692201709485570465466601701376000000000000000000, 46506718472405453891277942079361340944602308226685800769680885807683993600000000000000000, 53906542857978206074757326086006730797573420766565840777939525268248985600000000000000000, 61034622464015598931649482974307066196172723941897043219598247054435942400000000000000000, 67840841970305217130550096149158774996616400275557116073546400464623370240000000000000000, 74298051316256252274522528795388244953414885462724770924822970052126965760000000000000000, 80395067627042937634416774435837567849737483229828241183883163936321699840000000000000000, 86131615773256847746691044912328612576591475898487471719221282068477509632000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 1576420592017451204117499356544485790877424430155289890200790982889010337010243180953600000000000000000000000000, 5780208837397321081764164307329781233217222910569396264069566937259704569037558330163200000000000000000000000000, 12887238339742663593660557239751171340422944716519494852391466285117659505058738004295680000000000000000000000000, 22679291618954766744421894678064766644220353781053533952772953607998146399348753170432000000000000000000000000000, 34713305780264885375669146297854327223793061065359209306741223537438986852523307094245376000000000000000000000000, 48487451429784523246271904227592746794830758199932614199036984207788492499824040636055552000000000000000000000000, 63525676453756927439224114311899413506867720155736920421890510846689915315641612459048960000000000000000000000000, 79413206057752701884256060438074102405045685867529500612647092060678964034235247890110873600000000000000000000000, 95806024360108418907175550076948522932008807613100318038736960650899633957791763212219187200000000000000000000000, 112427915476696835860829292618683480010602284737271398412262093651279625235621083397226496000000000000000000000000, 129062397429476611552699332299723305542351204730324174133361447510762148092402052867723100160000000000000000000000, 145543258283036104736946831729286013522432386467172765330867004175073982150353992902938460160000000000000000000000, 161745431119955884584650899160906349102114243544873063830161402654815208546430587932004843520000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1594708103440100078440210278472544422948300896017339161490834626789905590531344230747473060499914175283200000000000000000000000000000000, 6511724755713741986964191970429556393705561992070801576087574726058781161336322275552181663707982882406400000000000000000000000000000000, 15871775373960773836253537299353129631732672528972572821171279077189532585760573274356099932697756916776960000000000000000000000000000000, 30114142977415852823841544929915099290573261688727429193541506292654379227862499920351240122560647822049280000000000000000000000000000000, 49164138466339018332160020743316314622737518962245749079477605529016005174819699305847691442141622553280512000000000000000000000000000000, 72628850917199636765702621604383354501543374290783954827521382877400427043796117382832936660193953687011328000000000000000000000000000000, 99951931711375288969040318180306301173167739095906036976470987721251536032814016073866398917868655076179968000000000000000000000000000000, 130518299063275894733018855919346151832307512573048099612543642894887992738538190653286732764362102416605184000000000000000000000000000000, 163718205604591285972400566282751651213994211194839356681322224412321623115037176136976061908642912096223232000000000000000000000000000000, 198982806846019301459613612009980084218286914855417435920916670787702789603507671268795703799740750022836224000000000000000000000000000000, 235801266286609860095800366315324175168639946508397264467954486004298833250097078941349279931740487966470963200000000000000000000000000000, 273726573536960142126820360002387746881215009962267114575972695096887077292617161089191857915905869859310796800000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1613207761973568861941528657999750082859987412667606877633709582539794733878323608787571625170971138004384119634734245478400000000000000000000000000000000000000, 7259434928881059878736878960998875372869943357004230949351693121429076302452456239544072313269370121019728538356304104652800000000000000000000000000000000000000, 19203894066493692660695614066272024944712433491630636872497951155484139811209877292942050554639435588660522624151815580549120000000000000000000000000000000000000, 39081451744700421947998292414727278859211769134291913283711460664417767978881906389183355556456748939580283431595543332126720000000000000000000000000000000000000, 67802619441993920666657614875769124036688242006623075526110762903856056872400425298505232533496524192130623962258212435001344000000000000000000000000000000000000, 105647453057730263074959044416033858856929665231530392329876313205514464935113030733235524227218270988454852981710224898392064000000000000000000000000000000000000, 152419764987176591185935022362860686545814206578908763209283571776775196957742314069905843279838386007237291157676980705427456000000000000000000000000000000000000, 207599026457800088636294017612770940319943898944124703721952688374482510593806529905451393844930981462352903158838275666975129600000000000000000000000000000000000, 270466210023159538527699507569151248705864027752223207086007571512971822228388086062397712386693291582251835429423883303151206400000000000000000000000000000000000, 340198870471498882707672672522454177733381489180883826982578412407581080169257517273478396544093225156122471701025010735697100800000000000000000000000000000000000, 415938615144629908043907571123138259596266360056165599879332949748753694431519305940329203547371576761654376811204919146473062400000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1631922028663299390677789952423881268918271674205621544943735005175349727024291000855251247077746818426376194664520708320773586155828202700800000000000000000000000000000000000000000000, 8023616640927888670832467266084082905514835731510972595973363775445469491202764087538318631465588523929682957100560149243803465266155329945600000000000000000000000000000000000000000000, 22894506127122204368383828207546700968532586362709698924273149010105843878711615832831795620461556406840036030981005103816852769111139827056640000000000000000000000000000000000000000000, 49749634131448196343610547330877703595392399431023295785574675256730427158577439767160554597401500896502141787184271172075638562308108540968960000000000000000000000000000000000000000000, 91414046655329257049448928759148867764275334801105943744086588747728249785978604492380740766549648910769989176632370229996004906250764894076928000000000000000000000000000000000000000000, 149862365193593821689668656378896633703622066483685546940950263554543143365362910691316296014109372085731471336894339087617717037951199387582464000000000000000000000000000000000000000000, 226234419432044445808951640929698703597770104310494971838717505960407017222371295832572181683369008029698306307227754369922212391761320681144320000000000000000000000000000000000000000000, 320944669653363127073860190289996530055283150144433072320428153554378690227644823338772262154323472490199144985916944763220058023451113290098278400000000000000000000000000000000000000000, 433825320576354195672569904119682624709523938508545046110668272141461277759805826532709972799129904640434101671531174187120249958273993863593984000000000000000000000000000000000000000000, 564269587445915795975837130462511337199195807457062475561759150225162199675092424369140931078186364449626604620934055381264262958019570133106688000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1650853393104472610391229202647297047771718099958657199173133479190739827207371693436767027072676588741375589694097396719469707715739331332844625596104939929600000000000000000000000000000000000000000000000000, 8804551429890520588753222414118917588115829866446171728923378555683945745105982364996090811054275139954003145035186115837171774483943100441838003179226346291200000000000000000000000000000000000000000000000000, 26954767346300250010776792369891144574450441643213852824276884974119913067569252261170323847592202746171682545060845827547341505425321637706835303483068991406080000000000000000000000000000000000000000000000000, 62293729934432011380809040458782682025778544192236256331391396923574277942761128354285709865085915760164147598892177044915323146795856453525386136035245015695360000000000000000000000000000000000000000000000000, 120866624298270725461663813581809636781215873461856755033916077643659771616831221997869986553568334855587881206023928443274301432652648795356309757195811381313536000000000000000000000000000000000000000000000000, 207995154926046761548892742886858590922847619770296426323394134225276827459600959194565245185027504840173299239510804117881289659777537070318323729632077901987840000000000000000000000000000000000000000000000000, 327969971444014882524297990475073990355747914931214999438557216293611595741095010314182933460542766501153595636582584488378713336623232056347923678311948203589632000000000000000000000000000000000000000000000000, 483948671374038862123293877097628057225732650894251998300474079870986943956293642615871209826143233559372756426033559969355563988669119970932529913577007467410227200000000000000000000000000000000000000000000000, 677988300070457918424890279403132743594483190120347774009970294152876938390487079929186975893577973360767073410092746733380775348734198565075647007080801860006707200000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1670004373773204250257083690150153855009261450983083818823520815038474262479501673930425203551317521983300670221942936448935317595631471206952859163494440163475757374956057395200000000000000000000000000000000000000000000000000000000, 9602525149195924438978231218363384666303253343152731958235244686471227009257134625099944920420075751403978853776171884581378076174880959439978940190093030939985604905997330022400000000000000000000000000000000000000000000000000000000, 31396082226936239904833173374822892474174115278481975793882191322723316134614631469891993826764769413286052600172527205239983970797871658690713752273695475073344238649173879029760000000000000000000000000000000000000000000000000000000, 76895583335439102648122176441254132886381305907939842088259408084115302759516221173581141056576464093821354818795782223087955717484961596095145365857985315999486175518375962214400000000000000000000000000000000000000000000000000000000, 157115278898616723028126360820341320778179136837268289622457909700866786027574292105180511062092790521665432238024756328522961103521969781463094552539314939753137605973159373176832000000000000000000000000000000000000000000000000000000, 283211182637422663503183165104125865860229722640477852357842114118349942840758149359587829010757440155315106639535825303878882286960570248810124083794441156032389281075873536016384000000000000000000000000000000000000000000000000000000, 465675855031732426891705335045000209010849065890823519649519534401487266418305935781097114545757029019651619317959685867811970390090290288562174901577951428692207703724028885729280000000000000000000000000000000000000000000000000000000, 713796770880339832838903944261250791019664171707600171083284571335148565454211657536086674078185995122198868749266681869080642681730353277008431732757403663460368600680666076754739200000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1689377518361582583379277587053449331650186208127382327224766887563398358970373207473720098388762470417722592961651090351363404532118726801667072853249597758926762200270882080456896583085483622400000000000000000000000000000000000000000000000000000000000000, 10417828029896425930838878453496270878509481616785524351219395806640956546983968112754607273397368567575955989930181723833407661281398815276946949261705852846715033568337106162817528929027149004800000000000000000000000000000000000000000000000000000000000000, 36230108695862773152721423919017098791681285055131820159274479876203380640085462078613488943362335146833409108223409008493614346361729528534085099898648665271650187686642625283798527971420767518720000000000000000000000000000000000000000000000000000000000000, 93744027765417095769100385327147862704749846629601814055015432581695075883254612164163248737397537473054542717495619462233364029544082627648617446813723860086667958593642433000686651644464343285760000000000000000000000000000000000000000000000000000000000000, 201205597070276074794591386461328704052272336116431449295406343639639747816877416616194080894665559043764186517899888435974303451626186835665103995936048926163922413995480758232791978554411905449984000000000000000000000000000000000000000000000000000000000000, 379163068530343902500070418664030921815543993340619019099650436937421877522489249108265718402883754017696436740399672296344021980668610423670168814873930002776076381207389290091539959048603997044736000000000000000000000000000000000000000000000000000000000000, 649104201260042724031713901644838719724614164382434736488311500617786763590042618934183562463670445882630784121992268938157848972011663960188639634883133059841429955134890658934232451577689843695616000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1708975404116592844757538382535564497059393760562342621949768710975734948847071356746888090323150822851564159779233324564592086925601563049459452998631398362567886464401546909846244213920604168027501281483214028800000000000000000000000000000000000000000000000000000000000000000000, 11250754743767569561320461018359132938974342257035422261169310680590255079909886431917013261294076250439464051879952720050231238926876956742274732240990039220238585890643517156487774408310644106181050103097825689600000000000000000000000000000000000000000000000000000000000000000000, 41468762896279157764942990390665065733506483876089844372339457152023701793482199546840113647271900036166218660420813074261094931496090150051536254637623834433921589471610313974894073140842882527233992901101711523840000000000000000000000000000000000000000000000000000000000000000000, 113035074914849185557298169774589286625120436824916695733538018050366935649628394331721515776932873991031807372286936376036313210545456994350167271616769598155275737749092454621424032661639572001177323475158318448640000000000000000000000000000000000000000000000000000000000000000000, 254277888066825608627466022924672123367111849057089556758626708192631381856325422158464729239059298916519172700503521753117130896356522778577737946800051728556498725501589207196454125989712021210697105035718408798208000000000000000000000000000000000000000000000000000000000000000000, 500036371267136389648536990890617096944295019498296284728876210049373987716260034366438065021691696303259022328827692192280824366298646927242354144875227157662160942313004918839409188595777349766231379441636373168128000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1728800638182973394498373742995199363984122697590053136226786437214250117167663026005041560922736866456459881294028386273276661670564533176453713557273121038398946945841710244410624292078708752538129676910883688923089161730759065600000000000000000000000000000000000000000000000000000000000000000000000000, 12101604467280813761488616200966395547888858883130371953587505060499750820173641182035290926459158065195219169058198703912936631693951732235175994900911847268792628620891971710874370044550961267766907738376185822461624132115313459200000000000000000000000000000000000000000000000000000000000000000000000000, 47124224062470883111701504277810809329933877865142198404981820301065101110461881317187424548152269084825668930939723762499066336036804900168167475382003157638357962165401951745559600494912136079601851443129171220561872066844274196480000000000000000000000000000000000000000000000000000000000000000000000000, 134972107972806520522232524489574738492680786737728606821239159450231248615186661905746385976540544883619456019343085637021553886175458880221122635721234866922445933382365041891978911455220929584153969595009579930056938410550933585920000000000000000000000000000000000000000000000000000000000000000000000000, 317571374354455323536758010957684760273125921678047875496666471961264502844787128169258850667829475583772773863217526107039933365788447382951678846127864422431764415437836388422718398101752696390138126438487160257410896679125538308096000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1748855857950049237090030119817728371422354281402231072716292722376533107578534406804045113134337958697523804956849276612332139724558672603487983828464952310237599054170197191575952607087836751970179148272479759147434307268066946534556929556165427200000000000000000000000000000000000000000000000000000000000000000000000000000000, 12970680946462865175084390055314818754715794253733213789312504357625953881207463517130001255746339860339968220096632134874796702957143488475869213394448396300928859651762295837521648502568122577112162016354224880343471112238163186797963894208226918400000000000000000000000000000000000000000000000000000000000000000000000000000000, 53208939478130248038464166395454385700525129011662880387393206078306019798076909327013072567112232393372161765812139240930205351119697613961121907981046174038978951223128249553698358070647433178692700586190196672060688798630936848313894581746333122560000000000000000000000000000000000000000000000000000000000000000000000000000000, 159766079178634914702790408992200494731151611542581781784636656359107301845389759424543984256641838906457214044868166831854190649670492884331421248581331101652752069890364968067090937104728923573734986394451546737743806535175267727721287352592545873920000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1769143731402589036676942906039734862611954216307626966248923042377374056435347691162635510420976564351498518443019888433058139480857044089012846487433030633111786366206682306913389332431349321393391904107097032042336049420479421274976716241094723192642921747080806400000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 13858292562653614120636052763977923090460308027743077902283230498622763442076890247440644831630983087420071727803655792725622092600046845363933964151558739959375659868619011404154883104045569684248236582172260084331632387127088799987317610555241998342369553685466316800000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 59735629519622697320351609706572214229110026323131554411774400115606028730555191277576155408117168411040667335928134038466772817943216109511099042994422788502195331040070352171349177862136851878326042473260605480529488468696215570299942984079519188244919542490668728320000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1789666957475732303522661507596952443208988085116159581706007340716535237539293222093308219360774512692606225028205057111717132523235905757352428366936204258447879628481187869899265828376564959109237512461523076182767188053428055834653698905596416263185354111476572772563774893509836800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 14764752399174791504061957437674857656474151702208316549074560560911415709699169082269792809726389729714001356482691721171666343316696222498157534027223685132195006934969799926668943084106660912651209477807565378507829301440781460635893015971170434171279171419681725373651142871456153600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1810428266414033968312997143521482890349187646535076806370348780665611006373553998760206650501459357978460768647010543546748341579444126431272270463492663002505826785895209035371587167916223560477818372580187291211794477502669328814427530316862502392032896661403745514390462985974499912652206366103961600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def checkConvRow (K : ℕ) (u v w : List ℕ) : Bool :=
  (List.range (K + 1)).all fun n =>
    w.getD n 0 == (List.range (n + 1)).foldl (fun acc j => acc + u.getD j 0 * v.getD (n - j) 0) 0

private def checkPphiTab : Bool :=
  ((List.range (20 + 1)).all fun n => (pphiTabLit.getD 0 []).getD n 0 == if n == 0 then 1 else 0) &&
  ((List.range 20).all fun r => checkConvRow 20 (pphiTabLit.getD r []) phiSLit (pphiTabLit.getD (r + 1) []))

private def checkBTab : Bool :=
  (List.range (20 + 1)).all fun r => checkConvRow 20 q1SLit (pphiTabLit.getD r []) (bTabLit.getD r [])

private def checkCTab : Bool :=
  (List.range (20 + 1)).all fun r => checkConvRow 20 q1SLit (bTabLit.getD r []) (cTabLit.getD r [])

private def checkSmallAux (K : ℕ) (pRows bRows cRows : List (List ℕ)) : Bool :=
  (List.range (K - 3)).all fun ik =>
    let k := ik + 4
    (List.range (k - 2)).all fun ir =>
      let r := ir + 1
      let A : ℤ := (pRows.getD r []).getD k 0
      let B : ℤ := (pRows.getD (r + 1) []).getD k 0
      let E : ℤ := (pRows.getD (r + 2) []).getD k 0
      let br : ℤ := (bRows.getD r []).getD k 0
      let br1 : ℤ := (bRows.getD (r - 1) []).getD k 0
      let brp : ℤ := (bRows.getD (r + 1) []).getD k 0
      let cr : ℤ := (cRows.getD r []).getD k 0
      let cr1 : ℤ := (cRows.getD (r - 1) []).getD k 0
      let cr2 : ℤ := if 2 ≤ r then (cRows.getD (r - 2) []).getD k 0 else 0
      let Lz : ℤ := Lconst
      let A1 : ℤ := 2 * (k + 1) * br + 2 * r * Lz * br1
      let B1 : ℤ := 2 * (k + 1) * brp + 2 * (r + 1) * Lz * br
      let A2 : ℤ := (k + 1) * (k + 2) * cr + r * (2 * k + 3) * Lz * cr1 + r * (r - 1) * Lz * Lz * cr2
      let d1 : ℤ := B * B - A * E
      let d2 : ℤ := A1 * A1 - 2 * A * A2
      let off : ℤ := A1 * B - A * B1
      decide (0 ≤ d1) && decide (0 ≤ d2) && decide (off * off ≤ d1 * d2)

private lemma pphiTab_ok : checkPphiTab = true := by decide +kernel
private lemma bTab_ok : checkBTab = true := by decide +kernel
private lemma cTab_ok : checkCTab = true := by decide +kernel
private lemma small_ok : checkSmallAux 20 pphiTabLit bTabLit cTabLit = true := by decide +kernel

private lemma getD_of_checkConvRow (u v w : List ℕ) (h : checkConvRow 20 u v w = true)
    (n : ℕ) (hn : n ≤ 20) :
    w.getD n 0 = ∑ j ∈ Finset.range (n + 1), u.getD j 0 * v.getD (n - j) 0 := by
  simp only [checkConvRow, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := h n (by omega)
  rw [this, foldl_add_eq_sum, zero_add, sum_range_eq_map_sum]

private lemma pphiTab_eq (φ : ℕ → ℚ)
    (hφ : ∀ n ≤ 20, φ n = (phiSLit.getD n 0 : ℚ) / (Lconst : ℚ)) :
    ∀ r n : ℕ, r ≤ 20 → n ≤ 20 →
      pphi φ r n = ((pphiTabLit.getD r []).getD n 0 : ℚ) / (Lconst : ℚ) ^ r := by
  have hok := pphiTab_ok
  simp only [checkPphiTab, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hok
  intro r
  induction r with
  | zero =>
    intro n _ hn
    change (if n = 0 then (1 : ℚ) else 0) = _
    have h0 := hok.1 n (by omega)
    rw [h0, pow_zero, div_one]
    by_cases hnz : n = 0 <;> simp [hnz]
  | succ r ih =>
    intro n hr hn
    change (∑ j ∈ Finset.range (n + 1), pphi φ r j * φ (n - j)) = _
    rw [getD_of_checkConvRow _ _ _ (hok.2 r (by omega)) n hn, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj; rw [Finset.mem_range] at hj
    rw [ih j (by omega) (by omega), hφ (n - j) (by omega), Nat.cast_mul, pow_succ]
    ring

private lemma bTab_eq (φ : ℕ → ℚ)
    (hφ : ∀ n ≤ 20, φ n = (phiSLit.getD n 0 : ℚ) / (Lconst : ℚ))
    (r n : ℕ) (hr : r ≤ 20) (hn : n ≤ 20) :
    bf φ r n = ((bTabLit.getD r []).getD n 0 : ℚ) / ((Qconst : ℚ) * (Lconst : ℚ) ^ r) := by
  have hok := bTab_ok
  simp only [checkBTab, List.all_eq_true, List.mem_range] at hok
  dsimp only [bf]
  rw [getD_of_checkConvRow _ _ _ (hok r (by omega)) n hn, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj; rw [Finset.mem_range] at hj
  rw [q1f_eq_q1SLit j (by omega), pphiTab_eq φ hφ r (n - j) hr (by omega), Nat.cast_mul]
  ring

private lemma cTab_eq (φ : ℕ → ℚ)
    (hφ : ∀ n ≤ 20, φ n = (phiSLit.getD n 0 : ℚ) / (Lconst : ℚ))
    (r n : ℕ) (hr : r ≤ 20) (hn : n ≤ 20) :
    cf φ r n = ((cTabLit.getD r []).getD n 0 : ℚ) / ((Qconst : ℚ) ^ 2 * (Lconst : ℚ) ^ r) := by
  have hok := cTab_ok
  simp only [checkCTab, List.all_eq_true, List.mem_range] at hok
  rw [cf_eq_q1_bf, getD_of_checkConvRow _ _ _ (hok r (by omega)) n hn, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj; rw [Finset.mem_range] at hj
  rw [q1f_eq_q1SLit j (by omega), bTab_eq φ hφ r (n - j) hr (by omega), Nat.cast_mul]
  ring

private lemma solve_small (φ : ℕ → ℚ) (hφ0 : φ 0 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ))
    (k r : ℕ) (hk4 : 4 ≤ k) (hkK : k ≤ 20) (hr1 : 1 ≤ r) (hrk : r + 2 ≤ k) :
    let A := pphi φ r k
    let B := pphi φ (r + 1) k
    let E := pphi φ (r + 2) k
    let A1 := ((k : ℚ) + 1) * bf φ r k + (r : ℚ) * bf φ (r - 1) k
    let B1 := ((k : ℚ) + 1) * bf φ (r + 1) k + ((r : ℚ) + 1) * bf φ r k
    let A2 := (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * cf φ r k +
      (r : ℚ) * ((k : ℚ) + 3 / 2) * cf φ (r - 1) k +
      ((r : ℚ) * ((r : ℚ) - 1) / 2) * cf φ (r - 2) k
    0 ≤ B ^ 2 - A * E ∧ 0 ≤ A1 ^ 2 - A * A2 ∧
      (A1 * B - A * B1) ^ 2 ≤ (B ^ 2 - A * E) * (A1 ^ 2 - A * A2) := by
  intro A B E A1 B1 A2
  have hφ := phi_eq_phiSLit φ hφ0 hrec
  have hok := small_ok
  simp only [checkSmallAux, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hok
  have hkr := hok (k - 4) (by omega) (r - 1) (by omega)
  rw [show k - 4 + 4 = k by omega, show r - 1 + 1 = r by omega] at hkr
  set Lq : ℚ := (Lconst : ℚ)
  set Qq : ℚ := (Qconst : ℚ)
  have hLp : 0 < Lq := by norm_num [Lq, Lconst]
  have hQp : 0 < Qq := by norm_num [Qq, Qconst]
  set As : ℚ := ((pphiTabLit.getD r []).getD k 0 : ℚ)
  set Bs : ℚ := ((pphiTabLit.getD (r + 1) []).getD k 0 : ℚ)
  set Es : ℚ := ((pphiTabLit.getD (r + 2) []).getD k 0 : ℚ)
  set br : ℚ := ((bTabLit.getD r []).getD k 0 : ℚ)
  set br1 : ℚ := ((bTabLit.getD (r - 1) []).getD k 0 : ℚ)
  set brp : ℚ := ((bTabLit.getD (r + 1) []).getD k 0 : ℚ)
  set cr : ℚ := ((cTabLit.getD r []).getD k 0 : ℚ)
  set cr1 : ℚ := ((cTabLit.getD (r - 1) []).getD k 0 : ℚ)
  set cr2 : ℚ := if 2 ≤ r then ((cTabLit.getD (r - 2) []).getD k 0 : ℚ) else 0
  set A1s : ℚ := 2 * ((k : ℚ) + 1) * br + 2 * (r : ℚ) * Lq * br1
  set B1s : ℚ := 2 * ((k : ℚ) + 1) * brp + 2 * ((r : ℚ) + 1) * Lq * br
  set A2s : ℚ := ((k : ℚ) + 1) * ((k : ℚ) + 2) * cr + (r : ℚ) * (2 * (k : ℚ) + 3) * Lq * cr1 +
    (r : ℚ) * ((r : ℚ) - 1) * Lq * Lq * cr2
  have hd1_s : 0 ≤ Bs * Bs - As * Es := by
    have hq : (0 : ℚ) ≤ ((((pphiTabLit.getD (r + 1) []).getD k 0 : ℤ) * ((pphiTabLit.getD (r + 1) []).getD k 0 : ℤ) -
        ((pphiTabLit.getD r []).getD k 0 : ℤ) * ((pphiTabLit.getD (r + 2) []).getD k 0 : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast hkr.1.1
    dsimp only [As, Bs, Es]; push_cast at hq; exact hq
  have hA1_eq : A1s = ((2 * (k + 1) * (bTabLit.getD r []).getD k 0 + 2 * r * (Lconst : ℤ) * (bTabLit.getD (r - 1) []).getD k 0 : ℤ) : ℚ) := by
    dsimp only [A1s, br, br1, Lq]; push_cast; ring
  have hB1_eq : B1s = ((2 * (k + 1) * (bTabLit.getD (r + 1) []).getD k 0 + 2 * (r + 1) * (Lconst : ℤ) * (bTabLit.getD r []).getD k 0 : ℤ) : ℚ) := by
    dsimp only [B1s, brp, br, Lq]; push_cast; ring
  have hA2_eq : A2s = (((k + 1) * (k + 2) * (cTabLit.getD r []).getD k 0 +
      r * (2 * k + 3) * (Lconst : ℤ) * (cTabLit.getD (r - 1) []).getD k 0 +
      r * (r - 1) * (Lconst : ℤ) * (Lconst : ℤ) * (if 2 ≤ r then ((cTabLit.getD (r - 2) []).getD k 0 : ℤ) else 0) : ℤ) : ℚ) := by
    have hrsub : (r : ℚ) - 1 = ((r - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub hr1]; simp
    by_cases h2 : 2 ≤ r
    · simp only [A2s, cr, cr1, cr2, Lq, h2, ↓reduceIte]; push_cast; ring
    · have : r = 1 := by omega
      subst this; simp [A2s, cr, cr1, cr2, Lq]
  have hd2_s : 0 ≤ A1s * A1s - 2 * As * A2s := by
    have hq := hkr.1.2
    rw [hA1_eq, hA2_eq]; dsimp only [As]
    by_cases h2 : 2 ≤ r
    · simp only [if_pos h2] at hq ⊢; qify at hq; push_cast at hq ⊢; exact hq
    · simp only [if_neg h2] at hq ⊢; qify at hq; push_cast at hq ⊢; exact hq
  have hdet_s : (A1s * Bs - As * B1s) ^ 2 ≤ (Bs * Bs - As * Es) * (A1s * A1s - 2 * As * A2s) := by
    have hq := hkr.2
    rw [hA1_eq, hB1_eq, hA2_eq, sq]; dsimp only [As, Bs, Es]
    by_cases h2 : 2 ≤ r
    · simp only [if_pos h2] at hq ⊢; qify at hq; push_cast at hq ⊢; exact hq
    · simp only [if_neg h2] at hq ⊢; qify at hq; push_cast at hq ⊢; exact hq
  have hA : A = As / Lq ^ r := pphiTab_eq φ hφ r k (by omega) hkK
  have hB : B = Bs / Lq ^ (r + 1) := pphiTab_eq φ hφ (r + 1) k (by omega) hkK
  have hE : E = Es / Lq ^ (r + 2) := pphiTab_eq φ hφ (r + 2) k (by omega) hkK
  have hp1 : Lq ^ r = Lq ^ (r - 1) * Lq := by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  have hA1 : A1 = A1s / (2 * Qq * Lq ^ r) := by
    dsimp only [A1, A1s, br, br1]
    rw [bTab_eq φ hφ r k (by omega) hkK, bTab_eq φ hφ (r - 1) k (by omega) hkK]
    change ((k : ℚ) + 1) * (_ / (Qq * Lq ^ r)) + (r : ℚ) * (_ / (Qq * Lq ^ (r - 1))) = _
    rw [hp1]; field_simp
  have hB1 : B1 = B1s / (2 * Qq * Lq ^ (r + 1)) := by
    dsimp only [B1, B1s, brp, br]
    rw [bTab_eq φ hφ (r + 1) k (by omega) hkK, bTab_eq φ hφ r k (by omega) hkK]
    change ((k : ℚ) + 1) * (_ / (Qq * Lq ^ (r + 1))) + ((r : ℚ) + 1) * (_ / (Qq * Lq ^ r)) = _
    rw [pow_succ]; field_simp
  have hA2 : A2 = A2s / (2 * Qq ^ 2 * Lq ^ r) := by
    dsimp only [A2, A2s, cr, cr1, cr2]
    rw [cTab_eq φ hφ r k (by omega) hkK, cTab_eq φ hφ (r - 1) k (by omega) hkK]
    by_cases h2 : 2 ≤ r
    · rw [if_pos h2, cTab_eq φ hφ (r - 2) k (by omega) hkK]
      have hp2 : Lq ^ r = Lq ^ (r - 2) * Lq * Lq := by
        conv_lhs => rw [show r = (r - 2) + 2 by omega, pow_succ, pow_succ]
      change (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * (_ / (Qq ^ 2 * Lq ^ r)) +
          (r : ℚ) * ((k : ℚ) + 3 / 2) * (_ / (Qq ^ 2 * Lq ^ (r - 1))) +
          ((r : ℚ) * ((r : ℚ) - 1) / 2) * (_ / (Qq ^ 2 * Lq ^ (r - 2))) = _
      have hp21 : Lq ^ (r - 1) = Lq ^ (r - 2) * Lq := by
        conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
      rw [hp2, hp21]; field_simp
    · have hr1eq : r = 1 := by omega
      subst hr1eq
      simp only [if_neg h2, Nat.cast_one, sub_self, zero_mul, zero_div, mul_zero, add_zero,
        Nat.sub_self, pow_zero, mul_one, pow_one]
      have hden : 2 * Qq ^ 2 * Lq ≠ 0 := by positivity
      have hq1 : Qq ^ 2 * Lq ≠ 0 := by positivity
      have hq2 : Qq ^ 2 ≠ 0 := by positivity
      apply (eq_div_iff hden).mpr
      calc ((((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * (cr / (Qq ^ 2 * Lq)) +
              1 * ((k : ℚ) + 3 / 2) * (cr1 / Qq ^ 2)) * (2 * Qq ^ 2 * Lq)
          = ((k : ℚ) + 1) * ((k : ℚ) + 2) * (cr / (Qq ^ 2 * Lq) * (Qq ^ 2 * Lq)) +
              (2 * (k : ℚ) + 3) * Lq * (cr1 / Qq ^ 2 * Qq ^ 2) := by ring
        _ = ((k : ℚ) + 1) * ((k : ℚ) + 2) * cr + 1 * (2 * (k : ℚ) + 3) * Lq * cr1 := by
              rw [div_mul_cancel₀ _ hq1, div_mul_cancel₀ _ hq2]; ring
  have hd1_eq : B ^ 2 - A * E = (Bs * Bs - As * Es) / Lq ^ (2 * r + 2) := by
    rw [hA, hB, hE]
    have hpow : Lq ^ (2 * r + 2) = Lq ^ r * Lq ^ (r + 2) := by rw [← pow_add]; congr 1; omega
    have hpow2 : (Lq ^ (r + 1)) ^ 2 = Lq ^ r * Lq ^ (r + 2) := by
      rw [sq, ← pow_add, ← pow_add]; congr 1; omega
    rw [hpow]; field_simp [hLp.ne']; rw [hpow2]; ring
  have hd2_eq : A1 ^ 2 - A * A2 = (A1s * A1s - 2 * As * A2s) / (4 * Qq ^ 2 * Lq ^ (2 * r)) := by
    rw [hA, hA1, hA2]
    have hpow : Lq ^ (2 * r) = Lq ^ r * Lq ^ r := by rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp [hLp.ne', hQp.ne']; ring
  have hoff_eq : A1 * B - A * B1 = (A1s * Bs - As * B1s) / (2 * Qq * Lq ^ (2 * r + 1)) := by
    rw [hA, hB, hA1, hB1]
    have hpow : Lq ^ (2 * r + 1) = Lq ^ r * Lq ^ (r + 1) := by rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp [hLp.ne', hQp.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [hd1_eq]; exact div_nonneg hd1_s (by positivity)
  · rw [hd2_eq]; exact div_nonneg hd2_s (by positivity)
  · rw [hoff_eq, hd1_eq, hd2_eq, div_pow, div_mul_div_comm]
    have hden : (2 * Qq * Lq ^ (2 * r + 1)) ^ 2 = Lq ^ (2 * r + 2) * (4 * Qq ^ 2 * Lq ^ (2 * r)) := by
      have hlp : (Lq ^ (2 * r + 1)) ^ 2 = Lq ^ (2 * r + 2) * Lq ^ (2 * r) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      calc (2 * Qq * Lq ^ (2 * r + 1)) ^ 2
          = 4 * Qq ^ 2 * (Lq ^ (2 * r + 1)) ^ 2 := by ring
        _ = 4 * Qq ^ 2 * (Lq ^ (2 * r + 2) * Lq ^ (2 * r)) := by rw [hlp]
        _ = Lq ^ (2 * r + 2) * (4 * Qq ^ 2 * Lq ^ (2 * r)) := by ring
    rw [hden]
    exact div_le_div_of_nonneg_right hdet_s (by positivity)

-- Part 2: Closed-form right-boundary bands `r = k - m` for `m ∈ {2..8}`, all `k ≥ m + 3`

private def fPolysLit : List (List ℤ) :=
  [[55870746624000],
    [-46558955520000, 46558955520000],
    [4655895552000, -41127077376000, 19399564800000],
    [1655429529600, 5268059596800, -18106260480000, 5388768000000],
    [474211584000, 1526817600000, 2821918176000, -5298955200000, 1122660000000],
    [98537472000, 359302521600, 680122396800, 971475120000, -1160082000000, 187110000000],
    [3161410560, 52022424960, 127308170880, 195617268000, 244282500000, -202702500000, 25987500000],
    [-10729635840, -9337870080, 8095428000, 27152650800, 40859280000, 48163500000, -29452500000, 3093750000],
    [-7272270720, -12048672240, -8465313780, -1686568620, 3556199625, 6589275000, 7789031250, -3660937500, 322265625]]

private def gPolysLit : List (List ℤ) :=
  [[],
    [],
    [37247164416000],
    [-18623582208000, 31039303680000],
    [-4552431206400, -17071617024000, 12933043200000],
    [241416806400, -3385583308800, -7759825920000, 3592512000000],
    [615859200000, 495766656000, -1208281536000, -2335132800000, 748440000000],
    [268186152960, 574498552320, 328475347200, -270436320000, -523908000000, 124740000000],
    [65965363200, 211321059840, 258402798720, 124423992000, -40887000000, -93555000000, 17325000000],
    [3099824640, 40005187200, 80089954560, 75162199200, 32598720000, -3927000000, -13860000000, 2062500000],
    [-6881287680, -4068057312, 10006671752, 19303232520, 15952389750, 6491100000, -101062500, -1753125000, 214843750]]

private def hPolysLit : List (List ℤ) :=
  [[],
    [],
    [],
    [],
    [24831442944000],
    [-4138573824000, 20692869120000],
    [-5380145971200, -4483454976000, 8622028800000],
    [-1517477068800, -4556263219200, -2299207680000, 2395008000000],
    [126784880640, -1052206848000, -1907224704000, -758419200000, 498960000000],
    [290521313280, 222042332160, -343311091200, -526236480000, -182952000000, 83160000000],
    [137900759040, 264447659520, 138045895680, -67403952000, -107646000000, -34650000000, 11550000000]]

private def checkFStep (L : ℕ) (φs : List ℕ) (fps : List (List ℤ)) (m : ℕ) : Bool :=
  let lhs := polyScale (L : ℤ) (polySub (fps.getD m []) (polyShift (fps.getD m []) (-1)))
  let rhs := (List.range m).foldl (fun acc s =>
    let j := s + 1
    polyAdd acc (polyScale (((2 ^ (j + 1)) * φs.getD (j + 1) 0 : ℕ) : ℤ)
      (polyShift (fps.getD (m - j) []) (-(j + 1 : ℤ))))) []
  (evalInt (fps.getD m []) (m : ℤ) == 0) && polyEq lhs rhs

private def checkAllF : Bool :=
  polyEq (fPolysLit.getD 0 []) [(SDconst : ℤ)] &&
  ((List.range 8).all fun s => checkFStep Lconst phiSLit fPolysLit (s + 1))

private def checkGAll : Bool :=
  (List.range (8 + 3)).all fun m =>
    let lhs := polyScale (Qconst : ℤ) (gPolysLit.getD m [])
    let rhs := (List.range m).foldl (fun acc s =>
      let j := s + 1
      if 2 ≤ j then
        polyAdd acc (polyScale (((2 ^ j) * q1SLit.getD j 0 : ℕ) : ℤ)
          (polyShift (fPolysLit.getD (m - j) []) (-(j : ℤ))))
      else acc) []
    polyEq lhs rhs

private def checkHAll : Bool :=
  (List.range (8 + 3)).all fun m =>
    let lhs := polyScale (Qconst : ℤ) (hPolysLit.getD m [])
    let rhs := (List.range m).foldl (fun acc s =>
      let j := s + 1
      if 2 ≤ j then
        polyAdd acc (polyScale (((2 ^ j) * q1SLit.getD j 0 : ℕ) : ℤ)
          (polyShift (gPolysLit.getD (m - j) []) (-(j : ℤ))))
      else acc) []
    polyEq lhs rhs

private def checkRightEdge (m : ℕ) : Bool :=
  let A := fPolysLit.getD m []
  let B := fPolysLit.getD (m - 1) []
  let E := fPolysLit.getD (m - 2) []
  let A1 := polyAdd (polyMul [2, 2] (gPolysLit.getD m []))
    (polyMul [-2 * (m : ℤ), 2] (gPolysLit.getD (m + 1) []))
  let B1 := polyAdd (polyMul [2, 2] (gPolysLit.getD (m - 1) []))
    (polyMul [-2 * (m : ℤ) + 2, 2] (gPolysLit.getD m []))
  let A2 := polyAdd
    (polyAdd (polyMul [2, 3, 1] (hPolysLit.getD m []))
      (polyMul [-3 * (m : ℤ), 3 - 2 * (m : ℤ), 2] (hPolysLit.getD (m + 1) [])))
    (polyMul [(m : ℤ) * ((m : ℤ) + 1), -2 * (m : ℤ) - 1, 1] (hPolysLit.getD (m + 2) []))
  let d1 := polySub (polyMul B B) (polyMul A E)
  let d2 := polySub (polyMul A1 A1) (polyMul (polyScale 2 A) A2)
  let off := polySub (polyMul A1 B) (polyMul A B1)
  let det := polySub (polyMul d1 d2) (polyMul off off)
  let k0 : ℤ := (m : ℤ) + 3
  polyAllNonneg (polyShift d1 k0) &&
  polyAllNonneg (polyShift d2 k0) &&
  polyAllNonneg (polyShift det k0)

private def checkAllRightEdges : Bool :=
  (List.range (8 - 1)).all fun s => checkRightEdge (s + 2)

private lemma allF_ok : checkAllF = true := by decide +kernel
private lemma gAll_ok : checkGAll = true := by decide +kernel
private lemma hAll_ok : checkHAll = true := by decide +kernel
private lemma allRightEdges_ok : checkAllRightEdges = true := by decide +kernel

private lemma foldl_polyAdd_eval (f : ℕ → List ℤ) (l : List ℕ) (init : List ℤ) (x : ℚ) :
    evalZ (l.foldl (fun acc s => polyAdd acc (f s)) init) x =
      evalZ init x + (l.map (fun s => evalZ (f s) x)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalZ_polyAdd]
    ring

private lemma fPoly_eq (φ : ℕ → ℚ) (hφ0 : φ 0 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)) :
    ∀ m : ℕ, m ≤ 8 → ∀ k : ℕ, m ≤ k →
      (SDconst : ℚ) * (2 : ℚ) ^ k * pphi φ (k - m) k = evalZ (fPolysLit.getD m []) (k : ℚ) := by
  have hφ := phi_eq_phiSLit φ hφ0 hrec
  have hφ1 := phi_one φ hrec
  have hok := allF_ok
  simp only [checkAllF, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  have hLp : (Lconst : ℚ) ≠ 0 := by norm_num [Lconst]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm k hk
    cases m with
    | zero =>
      rw [Nat.sub_zero, pphi_diag φ hφ0 hφ1 k,
        evalZ_eq_of_polyEq _ _ hok.1 (k : ℚ), evalZ_cons, evalZ_nil, mul_zero, add_zero]
      have h2k : (2 : ℚ) ^ k * (1 / 2 : ℚ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      rw [mul_assoc, h2k, mul_one]; norm_cast
    | succ m' =>
      set mm := m' + 1
      have hstep := hok.2 m' (by omega)
      simp only [checkFStep, Bool.and_eq_true, beq_iff_eq] at hstep
      induction k, hk using Nat.le_induction with
      | base =>
        rw [Nat.sub_self]
        change (SDconst : ℚ) * (2 : ℚ) ^ mm * (if mm = 0 then (1 : ℚ) else 0) = evalZ (fPolysLit.getD mm []) (mm : ℚ)
        rw [if_neg (Nat.succ_ne_zero m'), mul_zero]
        have heq0 : evalZ (fPolysLit.getD mm []) (mm : ℚ) = 0 := by
          have := evalInt_cast (fPolysLit.getD mm []) (mm : ℤ)
          rw [hstep.1, Int.cast_zero] at this
          simpa using this.symm
        exact heq0.symm
      | succ k hk ihk =>
        have hr := pphi_right_step φ hφ0 hφ1 mm (k + 1) (by omega)
        have hmul := congrArg ((SDconst : ℚ) * ·) hr
        rw [mul_add, Finset.mul_sum] at hmul
        have hprev : (SDconst : ℚ) * (2 : ℚ) ^ k * pphi φ (k - mm) k =
            evalZ (fPolysLit.getD mm []) (k : ℚ) := ihk
        have hpoly := evalZ_eq_of_polyEq _ _ hstep.2 ((k + 1 : ℕ) : ℚ)
        rw [evalZ_polyScale, evalZ_polySub, evalZ_polyShift] at hpoly
        rw [show ((k + 1 : ℕ) : ℚ) + (-1 : ℤ) = (k : ℚ) by push_cast; ring] at hpoly
        have hsum_rhs : evalZ ((List.range (m' + 1)).foldl (fun acc s =>
            polyAdd acc (polyScale (((2 ^ (s + 1 + 1)) * phiSLit.getD (s + 1 + 1) 0 : ℕ) : ℤ)
              (polyShift (fPolysLit.getD (m' + 1 - (s + 1)) []) (-(((s + 1 : ℕ) : ℤ) + 1))))) []) ((k + 1 : ℕ) : ℚ) =
            ∑ s ∈ Finset.range mm,
              (((2 ^ (s + 2)) * phiSLit.getD (s + 2) 0 : ℕ) : ℚ) *
                evalZ (fPolysLit.getD (mm - (s + 1)) []) ((k - 1 - s : ℕ) : ℚ) := by
          rw [foldl_polyAdd_eval, evalZ_nil, zero_add, sum_range_eq_map_sum]
          apply Finset.sum_congr rfl
          intro s hs; rw [Finset.mem_range] at hs
          rw [evalZ_polyScale, evalZ_polyShift]
          congr 1
          congr 1
          have hle : s + 2 ≤ k + 1 := by omega
          have hc := Nat.cast_sub (R := ℚ) hle
          rw [show (k + 1) - (s + 2) = k - 1 - s by omega] at hc
          push_cast at hc ⊢
          linarith
        rw [hsum_rhs] at hpoly
        have hsum_lhs : (Lconst : ℚ) * ∑ s ∈ Finset.range mm,
            (SDconst : ℚ) * (((2 : ℚ) ^ (s + 2) * φ (s + 2)) *
              ((2 : ℚ) ^ (k + 1 - 2 - s) * pphi φ (k + 1 - 2 - s - (mm - (s + 1))) (k + 1 - 2 - s))) =
            ∑ s ∈ Finset.range mm,
              (((2 ^ (s + 2)) * phiSLit.getD (s + 2) 0 : ℕ) : ℚ) *
                evalZ (fPolysLit.getD (mm - (s + 1)) []) ((k - 1 - s : ℕ) : ℚ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s hs; rw [Finset.mem_range] at hs
          rw [hφ (s + 2) (by omega)]
          have hihs := ih (mm - (s + 1)) (by omega) (by omega) (k - 1 - s) (by omega)
          rw [show k + 1 - 2 - s = k - 1 - s by omega]
          have : (Lconst : ℚ) * ((SDconst : ℚ) * (((2 : ℚ) ^ (s + 2) * ((phiSLit.getD (s + 2) 0 : ℚ) / (Lconst : ℚ))) *
              ((2 : ℚ) ^ (k - 1 - s) * pphi φ (k - 1 - s - (mm - (s + 1))) (k - 1 - s)))) =
              ((2 : ℚ) ^ (s + 2) * (phiSLit.getD (s + 2) 0 : ℚ)) *
                ((SDconst : ℚ) * (2 : ℚ) ^ (k - 1 - s) * pphi φ (k - 1 - s - (mm - (s + 1))) (k - 1 - s)) := by
            field_simp [hLp]
          rw [this, hihs]; push_cast; rfl
        have hstep_l : (Lconst : ℚ) * ((SDconst : ℚ) * (2 : ℚ) ^ (k + 1) * pphi φ (k + 1 - mm) (k + 1)) =
            (Lconst : ℚ) * evalZ (fPolysLit.getD mm []) ((k + 1 : ℕ) : ℚ) := by
          rw [mul_assoc (SDconst : ℚ), hmul, show k + 1 - 1 = k by omega,
            ← mul_assoc (SDconst : ℚ), hprev, mul_add, hsum_lhs]
          push_cast at hpoly ⊢; linarith
        exact mul_left_cancel₀ hLp hstep_l

private lemma gPoly_eq (φ : ℕ → ℚ) (hφ0 : φ 0 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ))
    (m : ℕ) (hm : m ≤ 8 + 2) (k : ℕ) (hk : m ≤ k) :
    (SDconst : ℚ) * (2 : ℚ) ^ k * bf φ (k - m) k = evalZ (gPolysLit.getD m []) (k : ℚ) := by
  have hok := gAll_ok
  simp only [checkGAll, List.all_eq_true, List.mem_range] at hok
  have hpoly := evalZ_eq_of_polyEq _ _ (hok m (by omega)) (k : ℚ)
  rw [evalZ_polyScale] at hpoly
  have hQp : (Qconst : ℚ) ≠ 0 := by norm_num [Qconst]
  let gfn : ℕ → List ℤ := fun s =>
    if 2 ≤ s + 1 then polyScale (((2 ^ (s + 1)) * q1SLit.getD (s + 1) 0 : ℕ) : ℤ)
      (polyShift (fPolysLit.getD (m - (s + 1)) []) (-(s + 1 : ℤ)))
    else []
  have hsum_rhs : evalZ ((List.range m).foldl (fun acc s => polyAdd acc (gfn s)) []) (k : ℚ) =
      ∑ j ∈ Finset.Ico 2 (m + 1),
        (((2 ^ j) * q1SLit.getD j 0 : ℕ) : ℚ) *
          evalZ (fPolysLit.getD (m - j) []) ((k - j : ℕ) : ℚ) := by
    rw [foldl_polyAdd_eval, evalZ_nil, zero_add, sum_range_eq_map_sum]
    have hsub_r : ∑ s ∈ Finset.range m, evalZ (gfn s) (k : ℚ) =
        ∑ s ∈ Finset.Ico 1 m, evalZ (gfn s) (k : ℚ) := by
      symm
      apply Finset.sum_subset
      · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
      · intro x hx hx'; rw [Finset.mem_range] at hx; rw [Finset.mem_Ico] at hx'
        have hx0 : x = 0 := by omega
        subst hx0; simp [gfn, evalZ_nil]
    rw [hsub_r]
    symm
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_Ico]; omega
    · intro j1 h1 j2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
    · intro s hs; rw [Finset.mem_Ico] at hs
      exact ⟨s + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj
      dsimp only [gfn]
      rw [show j - 1 + 1 = j by omega, if_pos hj.1, evalZ_polyScale, evalZ_polyShift]
      have hcast : (k : ℚ) + ((-(((j - 1 : ℕ) : ℤ) + 1) : ℤ) : ℚ) = ((k - j : ℕ) : ℚ) := by
        have hj1 : ((j - 1 : ℕ) : ℚ) + 1 = (j : ℚ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; ring
        rw [Nat.cast_sub (by omega : j ≤ k)]; push_cast; linarith
      rw [hcast]; push_cast; rfl
  have hfold_eq : (List.range m).foldl (fun acc s =>
      let j := s + 1
      if 2 ≤ j then
        polyAdd acc (polyScale (((2 ^ j) * q1SLit.getD j 0 : ℕ) : ℤ)
          (polyShift (fPolysLit.getD (m - j) []) (-(j : ℤ))))
      else acc) [] = (List.range m).foldl (fun acc s => polyAdd acc (gfn s)) [] := by
    congr 1; funext acc s; dsimp only [gfn]; split_ifs <;> simp [polyAdd_nil_right]
  rw [hfold_eq, hsum_rhs] at hpoly
  have hstep := bf_right_step φ hφ0 m k hk
  have hlhs : (Qconst : ℚ) * ((SDconst : ℚ) * (2 : ℚ) ^ k * bf φ (k - m) k) =
      ∑ j ∈ Finset.Ico 2 (m + 1),
        (((2 ^ j) * q1SLit.getD j 0 : ℕ) : ℚ) *
          evalZ (fPolysLit.getD (m - j) []) ((k - j : ℕ) : ℚ) := by
    rw [show (SDconst : ℚ) * (2 : ℚ) ^ k * bf φ (k - m) k = (SDconst : ℚ) * ((2 : ℚ) ^ k * bf φ (k - m) k) by ring,
      hstep, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj; rw [Finset.mem_Ico] at hj
    rw [q1f_eq_q1SLit j (by omega)]
    have hf := fPoly_eq φ hφ0 hrec (m - j) (by omega) (k - j) (by omega)
    have : (Qconst : ℚ) * ((SDconst : ℚ) * (((2 : ℚ) ^ j * ((q1SLit.getD j 0 : ℚ) / (Qconst : ℚ))) *
        ((2 : ℚ) ^ (k - j) * pphi φ (k - j - (m - j)) (k - j)))) =
        ((2 : ℚ) ^ j * (q1SLit.getD j 0 : ℚ)) *
          ((SDconst : ℚ) * (2 : ℚ) ^ (k - j) * pphi φ (k - j - (m - j)) (k - j)) := by
      field_simp [hQp]
    rw [this, hf]; push_cast; rfl
  exact mul_left_cancel₀ hQp (hlhs.trans (by push_cast at hpoly ⊢; exact hpoly.symm))

private lemma hPoly_eq (φ : ℕ → ℚ) (hφ0 : φ 0 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ))
    (m : ℕ) (hm : m ≤ 8 + 2) (k : ℕ) (hk : m ≤ k) :
    (SDconst : ℚ) * (2 : ℚ) ^ k * cf φ (k - m) k = evalZ (hPolysLit.getD m []) (k : ℚ) := by
  have hok := hAll_ok
  simp only [checkHAll, List.all_eq_true, List.mem_range] at hok
  have hpoly := evalZ_eq_of_polyEq _ _ (hok m (by omega)) (k : ℚ)
  rw [evalZ_polyScale] at hpoly
  have hQp : (Qconst : ℚ) ≠ 0 := by norm_num [Qconst]
  let gfn : ℕ → List ℤ := fun s =>
    if 2 ≤ s + 1 then polyScale (((2 ^ (s + 1)) * q1SLit.getD (s + 1) 0 : ℕ) : ℤ)
      (polyShift (gPolysLit.getD (m - (s + 1)) []) (-(s + 1 : ℤ)))
    else []
  have hsum_rhs : evalZ ((List.range m).foldl (fun acc s => polyAdd acc (gfn s)) []) (k : ℚ) =
      ∑ j ∈ Finset.Ico 2 (m + 1),
        (((2 ^ j) * q1SLit.getD j 0 : ℕ) : ℚ) *
          evalZ (gPolysLit.getD (m - j) []) ((k - j : ℕ) : ℚ) := by
    rw [foldl_polyAdd_eval, evalZ_nil, zero_add, sum_range_eq_map_sum]
    have hsub_r : ∑ s ∈ Finset.range m, evalZ (gfn s) (k : ℚ) =
        ∑ s ∈ Finset.Ico 1 m, evalZ (gfn s) (k : ℚ) := by
      symm
      apply Finset.sum_subset
      · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
      · intro x hx hx'; rw [Finset.mem_range] at hx; rw [Finset.mem_Ico] at hx'
        have hx0 : x = 0 := by omega
        subst hx0; simp [gfn, evalZ_nil]
    rw [hsub_r]
    symm
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_Ico]; omega
    · intro j1 h1 j2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
    · intro s hs; rw [Finset.mem_Ico] at hs
      exact ⟨s + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj
      dsimp only [gfn]
      rw [show j - 1 + 1 = j by omega, if_pos hj.1, evalZ_polyScale, evalZ_polyShift]
      have hcast : (k : ℚ) + ((-(((j - 1 : ℕ) : ℤ) + 1) : ℤ) : ℚ) = ((k - j : ℕ) : ℚ) := by
        have hj1 : ((j - 1 : ℕ) : ℚ) + 1 = (j : ℚ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; ring
        rw [Nat.cast_sub (by omega : j ≤ k)]; push_cast; linarith
      rw [hcast]; push_cast; rfl
  have hfold_eq : (List.range m).foldl (fun acc s =>
      let j := s + 1
      if 2 ≤ j then
        polyAdd acc (polyScale (((2 ^ j) * q1SLit.getD j 0 : ℕ) : ℤ)
          (polyShift (gPolysLit.getD (m - j) []) (-(j : ℤ))))
      else acc) [] = (List.range m).foldl (fun acc s => polyAdd acc (gfn s)) [] := by
    congr 1; funext acc s; dsimp only [gfn]; split_ifs <;> simp [polyAdd_nil_right]
  rw [hfold_eq, hsum_rhs] at hpoly
  have hstep := cf_right_step φ hφ0 m k hk
  have hlhs : (Qconst : ℚ) * ((SDconst : ℚ) * (2 : ℚ) ^ k * cf φ (k - m) k) =
      ∑ j ∈ Finset.Ico 2 (m + 1),
        (((2 ^ j) * q1SLit.getD j 0 : ℕ) : ℚ) *
          evalZ (gPolysLit.getD (m - j) []) ((k - j : ℕ) : ℚ) := by
    rw [show (SDconst : ℚ) * (2 : ℚ) ^ k * cf φ (k - m) k = (SDconst : ℚ) * ((2 : ℚ) ^ k * cf φ (k - m) k) by ring,
      hstep, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj; rw [Finset.mem_Ico] at hj
    rw [q1f_eq_q1SLit j (by omega)]
    have hg := gPoly_eq φ hφ0 hrec (m - j) (by omega) (k - j) (by omega)
    have : (Qconst : ℚ) * ((SDconst : ℚ) * (((2 : ℚ) ^ j * ((q1SLit.getD j 0 : ℚ) / (Qconst : ℚ))) *
        ((2 : ℚ) ^ (k - j) * bf φ (k - j - (m - j)) (k - j)))) =
        ((2 : ℚ) ^ j * (q1SLit.getD j 0 : ℚ)) *
          ((SDconst : ℚ) * (2 : ℚ) ^ (k - j) * bf φ (k - j - (m - j)) (k - j)) := by
      field_simp [hQp]
    rw [this, hg]; push_cast; rfl
  exact mul_left_cancel₀ hQp (hlhs.trans (by push_cast at hpoly ⊢; exact hpoly.symm))

private lemma solve_right_edge (φ : ℕ → ℚ) (hφ0 : φ 0 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ))
    (m k : ℕ) (hm2 : 2 ≤ m) (hmM : m ≤ 8) (hk : m + 3 ≤ k) :
    let r := k - m
    let A := pphi φ r k
    let B := pphi φ (r + 1) k
    let E := pphi φ (r + 2) k
    let A1 := ((k : ℚ) + 1) * bf φ r k + (r : ℚ) * bf φ (r - 1) k
    let B1 := ((k : ℚ) + 1) * bf φ (r + 1) k + ((r : ℚ) + 1) * bf φ r k
    let A2 := (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * cf φ r k +
      (r : ℚ) * ((k : ℚ) + 3 / 2) * cf φ (r - 1) k +
      ((r : ℚ) * ((r : ℚ) - 1) / 2) * cf φ (r - 2) k
    0 ≤ B ^ 2 - A * E ∧ 0 ≤ A1 ^ 2 - A * A2 ∧
      (A1 * B - A * B1) ^ 2 ≤ (B ^ 2 - A * E) * (A1 ^ 2 - A * A2) := by
  intro r A B E A1 B1 A2
  have hok := allRightEdges_ok
  simp only [checkAllRightEdges, List.all_eq_true, List.mem_range] at hok
  have hmchk := hok (m - 2) (by omega)
  rw [show m - 2 + 2 = m by omega] at hmchk
  simp only [checkRightEdge, Bool.and_eq_true] at hmchk
  set t : ℚ := ((k - (m + 3) : ℕ) : ℚ)
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have hkt : t + (((m : ℤ) + 3 : ℤ) : ℚ) = (k : ℚ) := by
    dsimp only [t]; rw [Nat.cast_sub hk]; push_cast; ring
  have hd1_p := evalZ_nonneg_of_all _ hmchk.1.1 ht0
  have hd2_p := evalZ_nonneg_of_all _ hmchk.1.2 ht0
  have hdet_p := evalZ_nonneg_of_all _ hmchk.2 ht0
  rw [evalZ_polyShift, hkt] at hd1_p hd2_p hdet_p
  clear hok hmchk
  set S : ℚ := (SDconst : ℚ) * (2 : ℚ) ^ k
  have hSDp : (0 : ℚ) < (SDconst : ℚ) := by norm_num [SDconst]
  have hSp : 0 < S := by positivity
  have hA : S * A = evalZ (fPolysLit.getD m []) (k : ℚ) := fPoly_eq φ hφ0 hrec m hmM k (by omega)
  have hB : S * B = evalZ (fPolysLit.getD (m - 1) []) (k : ℚ) := by
    dsimp only [B, r]
    rw [show k - m + 1 = k - (m - 1) by omega]
    exact fPoly_eq φ hφ0 hrec (m - 1) (by omega) k (by omega)
  have hE : S * E = evalZ (fPolysLit.getD (m - 2) []) (k : ℚ) := by
    dsimp only [E, r]
    rw [show k - m + 2 = k - (m - 2) by omega]
    exact fPoly_eq φ hφ0 hrec (m - 2) (by omega) k (by omega)
  have hrq : (r : ℚ) = (k : ℚ) - (m : ℚ) := by dsimp only [r]; rw [Nat.cast_sub (by omega : m ≤ k)]
  have hA1 : 2 * S * A1 = evalZ (polyAdd (polyMul [2, 2] (gPolysLit.getD m []))
      (polyMul [-2 * (m : ℤ), 2] (gPolysLit.getD (m + 1) []))) (k : ℚ) := by
    rw [evalZ_polyAdd, evalZ_polyMul, evalZ_polyMul]
    have hg0 := gPoly_eq φ hφ0 hrec m (by omega) k (by omega)
    have hg1 : S * bf φ (r - 1) k = evalZ (gPolysLit.getD (m + 1) []) (k : ℚ) := by
      rw [show r - 1 = k - (m + 1) by omega]
      exact gPoly_eq φ hφ0 hrec (m + 1) (by omega) k (by omega)
    rw [← hg0, ← hg1]
    simp only [evalZ_cons, evalZ_nil, Int.cast_ofNat, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
      mul_zero, add_zero]
    dsimp only [A1]; rw [hrq]; ring
  have hB1 : 2 * S * B1 = evalZ (polyAdd (polyMul [2, 2] (gPolysLit.getD (m - 1) []))
      (polyMul [-2 * (m : ℤ) + 2, 2] (gPolysLit.getD m []))) (k : ℚ) := by
    rw [evalZ_polyAdd, evalZ_polyMul, evalZ_polyMul]
    have hg0 := gPoly_eq φ hφ0 hrec m (by omega) k (by omega)
    have hg1 : S * bf φ (r + 1) k = evalZ (gPolysLit.getD (m - 1) []) (k : ℚ) := by
      rw [show r + 1 = k - (m - 1) by omega]
      exact gPoly_eq φ hφ0 hrec (m - 1) (by omega) k (by omega)
    rw [← hg0, ← hg1]
    simp only [evalZ_cons, evalZ_nil, Int.cast_ofNat, Int.cast_add, Int.cast_mul, Int.cast_neg,
      Int.cast_natCast, mul_zero, add_zero]
    dsimp only [B1]; rw [hrq]; ring
  have hA2 : 2 * S * A2 = evalZ (polyAdd
      (polyAdd (polyMul [2, 3, 1] (hPolysLit.getD m []))
        (polyMul [-3 * (m : ℤ), 3 - 2 * (m : ℤ), 2] (hPolysLit.getD (m + 1) [])))
      (polyMul [(m : ℤ) * ((m : ℤ) + 1), -2 * (m : ℤ) - 1, 1] (hPolysLit.getD (m + 2) []))) (k : ℚ) := by
    rw [evalZ_polyAdd, evalZ_polyAdd, evalZ_polyMul, evalZ_polyMul, evalZ_polyMul]
    have hh0 := hPoly_eq φ hφ0 hrec m (by omega) k (by omega)
    have hh1 : S * cf φ (r - 1) k = evalZ (hPolysLit.getD (m + 1) []) (k : ℚ) := by
      rw [show r - 1 = k - (m + 1) by omega]
      exact hPoly_eq φ hφ0 hrec (m + 1) (by omega) k (by omega)
    have hh2 : S * cf φ (r - 2) k = evalZ (hPolysLit.getD (m + 2) []) (k : ℚ) := by
      rw [show r - 2 = k - (m + 2) by omega]
      exact hPoly_eq φ hφ0 hrec (m + 2) (by omega) k (by omega)
    rw [← hh0, ← hh1, ← hh2]
    simp only [evalZ_cons, evalZ_nil, Int.cast_ofNat, Int.cast_one, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_neg, Int.cast_natCast, mul_zero, add_zero]
    dsimp only [A2]; rw [hrq]; ring
  have hd1_val : evalZ (polySub (polyMul (fPolysLit.getD (m - 1) []) (fPolysLit.getD (m - 1) []))
      (polyMul (fPolysLit.getD m []) (fPolysLit.getD (m - 2) []))) (k : ℚ) =
      (S * B) * (S * B) - (S * A) * (S * E) := by
    rw [evalZ_polySub, evalZ_polyMul, evalZ_polyMul, ← hB, ← hA, ← hE]
  have hd2_val : evalZ (polySub
      (polyMul (polyAdd (polyMul [2, 2] (gPolysLit.getD m [])) (polyMul [-2 * (m : ℤ), 2] (gPolysLit.getD (m + 1) [])))
        (polyAdd (polyMul [2, 2] (gPolysLit.getD m [])) (polyMul [-2 * (m : ℤ), 2] (gPolysLit.getD (m + 1) []))))
      (polyMul (polyScale 2 (fPolysLit.getD m []))
        (polyAdd
          (polyAdd (polyMul [2, 3, 1] (hPolysLit.getD m []))
            (polyMul [-3 * (m : ℤ), 3 - 2 * (m : ℤ), 2] (hPolysLit.getD (m + 1) [])))
          (polyMul [(m : ℤ) * ((m : ℤ) + 1), -2 * (m : ℤ) - 1, 1] (hPolysLit.getD (m + 2) []))))) (k : ℚ) =
      (2 * S * A1) * (2 * S * A1) - 2 * (S * A) * (2 * S * A2) := by
    rw [evalZ_polySub, evalZ_polyMul, evalZ_polyMul, evalZ_polyScale, Int.cast_ofNat, ← hA1, ← hA, ← hA2]
  have hoff_val : evalZ (polySub
      (polyMul (polyAdd (polyMul [2, 2] (gPolysLit.getD m [])) (polyMul [-2 * (m : ℤ), 2] (gPolysLit.getD (m + 1) [])))
        (fPolysLit.getD (m - 1) []))
      (polyMul (fPolysLit.getD m [])
        (polyAdd (polyMul [2, 2] (gPolysLit.getD (m - 1) []))
          (polyMul [-2 * (m : ℤ) + 2, 2] (gPolysLit.getD m []))))) (k : ℚ) =
      (2 * S * A1) * (S * B) - (S * A) * (2 * S * B1) := by
    rw [evalZ_polySub, evalZ_polyMul, evalZ_polyMul, ← hA1, ← hB, ← hA, ← hB1]
  rw [hd1_val] at hd1_p
  rw [hd2_val] at hd2_p
  rw [evalZ_polySub, evalZ_polyMul, evalZ_polyMul, hd1_val, hd2_val, hoff_val] at hdet_p
  refine ⟨?_, ?_, ?_⟩
  · have hmul : S ^ 2 * (B ^ 2 - A * E) = (S * B) * (S * B) - (S * A) * (S * E) := by ring
    exact nonneg_of_mul_nonneg_right (by rw [hmul]; exact hd1_p) (sq_pos_of_pos hSp)
  · have hmul : 4 * S ^ 2 * (A1 ^ 2 - A * A2) = (2 * S * A1) * (2 * S * A1) - 2 * (S * A) * (2 * S * A2) := by ring
    exact nonneg_of_mul_nonneg_right (by rw [hmul]; exact hd2_p) (by positivity : 0 < 4 * S ^ 2)
  · have hS4 : 0 < 4 * S ^ 4 := by positivity
    have hrew : 4 * S ^ 4 * ((B ^ 2 - A * E) * (A1 ^ 2 - A * A2) - (A1 * B - A * B1) ^ 2) =
        ((S * B) * (S * B) - (S * A) * (S * E)) *
          ((2 * S * A1) * (2 * S * A1) - 2 * (S * A) * (2 * S * A2)) -
        ((2 * S * A1) * (S * B) - (S * A) * (2 * S * B1)) *
          ((2 * S * A1) * (S * B) - (S * A) * (2 * S * B1)) := by ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [hrew]; exact hdet_p) hS4)

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 h3 φ hφ0 hrec _ _ _ _ k r hk4 hr1 hrk
  change
    let A := pphi φ r k
    let B := pphi φ (r + 1) k
    let E := pphi φ (r + 2) k
    let A1 := ((k : ℚ) + 1) * bf φ r k + (r : ℚ) * bf φ (r - 1) k
    let B1 := ((k : ℚ) + 1) * bf φ (r + 1) k + ((r : ℚ) + 1) * bf φ r k
    let A2 := (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * cf φ r k +
      (r : ℚ) * ((k : ℚ) + 3 / 2) * cf φ (r - 1) k +
      ((r : ℚ) * ((r : ℚ) - 1) / 2) * cf φ (r - 2) k
    0 ≤ B ^ 2 - A * E ∧ 0 ≤ A1 ^ 2 - A * A2 ∧
      (A1 * B - A * B1) ^ 2 ≤ (B ^ 2 - A * E) * (A1 ^ 2 - A * A2)
  by_cases hsmall : k ≤ 20
  · exact solve_small φ hφ0 hrec k r hk4 hsmall hr1 hrk
  by_cases hright : k - 8 ≤ r
  · have hm2 : 2 ≤ k - r := by omega
    have hmM : k - r ≤ 8 := by omega
    have h := solve_right_edge φ hφ0 hrec (k - r) k hm2 hmM (by omega)
    simpa only [show k - (k - r) = r by omega] using h
  have hd1 := h1 φ hφ0 hrec k r (by omega) hr1 (by omega)
  have hd2 := h2 φ hφ0 hrec k r (by omega) hr1 (by omega)
  have hdet := h3 φ hφ0 hrec k r (by omega) hr1 (by omega) hd1 hd2
  exact ⟨hd1, hd2, hdet⟩

end OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H1_R1
