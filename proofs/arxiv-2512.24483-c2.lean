import OMAStatements.S_arxiv_2512_24483_c2
import Mathlib

namespace PU

open Matrix Finset Filter Topology OMA.S_arxiv_2512_24483_c2

variable {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}

theorem window_nonneg (h0 : ∀ k i j, 0 ≤ A k i j) (k s : ℕ) : ∀ i j, 0 ≤ window A k s i j := by
  induction s with
  | zero => intro i j; simp only [window, one_apply]; split_ifs <;> norm_num
  | succ s ih =>
    intro i j
    simp only [window, mul_apply]
    exact sum_nonneg fun m _ => mul_nonneg (h0 _ _ _) (ih _ _)

theorem window_row (h1 : ∀ k i, ∑ j, A k i j = 1) (k s : ℕ) : ∀ i, ∑ j, window A k s i j = 1 := by
  induction s with
  | zero => intro i; simp [window, one_apply]
  | succ s ih =>
    intro i
    simp only [window, mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, ih, mul_one, h1]

theorem window_add (k s t : ℕ) : window A k (s + t) = window A (k + s) t * window A k s := by
  induction t with
  | zero => simp [window]
  | succ t ih =>
    rw [← Nat.add_assoc s t 1, window, window, ih, ← Matrix.mul_assoc, Nat.add_assoc]

/-! ### Proposition 1 -/

theorem prop1 (hn : 2 ≤ n) {τ : ℝ} {Bt : ℕ} {E : ℕ → Fin n → Fin n → Prop} (hτ : 0 < τ)
    (hBt : 0 < Bt) (hN : Network n τ Bt E A) :
    ∃ (B : ℕ) (η : ℝ), 0 < B ∧ B ≤ n * Bt ∧ τ ^ B ≤ η ∧ η < 1 ∧
      ∀ k i j, η ≤ window A k B i j := by
  classical
  have h0 : ∀ k i j, 0 ≤ A k i j := by
    intro k i j
    by_cases h : E k j i
    · exact hτ.le.trans (hN.low k i j h)
    · rw [hN.off k i j h]
  have hw0 := fun k s => window_nonneg h0 k s
  -- positive entries are at least a power of `τ`
  have hlow : ∀ k s i j, 0 < window A k s i j → τ ^ s ≤ window A k s i j := by
    intro k s
    induction s with
    | zero =>
      intro i j h
      simp only [window, one_apply] at h ⊢
      split_ifs at h ⊢ with hij
      · simp
      · exact absurd h (lt_irrefl _)
    | succ s ih =>
      intro i j h
      simp only [window, mul_apply] at h ⊢
      obtain ⟨m, -, hm⟩ := exists_lt_of_sum_lt (f := fun _ : Fin n => (0 : ℝ)) (s := univ)
        (g := fun m => A (k + s) i m * window A k s m j) (by simpa using h)
      have hm1 : 0 < A (k + s) i m := by
        rcases (h0 (k + s) i m).lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_mul] at hm; exact absurd hm (lt_irrefl _)
      have hm2 : 0 < window A k s m j := (mul_pos_iff_of_pos_left hm1).mp hm
      have hE : E (k + s) m i := by
        by_contra hE; rw [hN.off _ _ _ hE] at hm1; exact lt_irrefl _ hm1
      calc τ ^ (s + 1) = τ * τ ^ s := by ring
        _ ≤ A (k + s) i m * window A k s m j :=
          mul_le_mul (hN.low _ _ _ hE) (ih _ _ hm2) (by positivity) (h0 _ _ _)
        _ ≤ _ := single_le_sum (f := fun m => A (k + s) i m * window A k s m j)
          (fun m _ => mul_nonneg (h0 _ _ _) (hw0 _ _ _ _)) (mem_univ m)
  -- one more round along an edge
  have hstep : ∀ k s i m j, 0 < window A k s m j → E (k + s) m i →
      0 < window A k (s + 1) i j := by
    intro k s i m j h hE
    simp only [window, mul_apply]
    exact (mul_pos (hτ.trans_le (hN.low _ _ _ hE)) h).trans_le
      (single_le_sum (f := fun m => A (k + s) i m * window A k s m j)
        (fun m _ => mul_nonneg (h0 _ _ _) (hw0 _ _ _ _)) (mem_univ m))
  set S : ℕ → Fin n → ℕ → Finset (Fin n) := fun k j s => univ.filter fun i => 0 < window A k s i j
    with hS
  have hmono : ∀ k j s t, S k j s ⊆ S k j (s + t) := by
    intro k j s t
    induction t with
    | zero => simp
    | succ t ih =>
      intro i hi
      have := ih hi
      simp only [hS, mem_filter, mem_univ, true_and] at this ⊢
      exact hstep k (s + t) i i j this (hN.loop _ _)
  -- within `Bt` rounds the set of reached nodes grows, unless it is everything
  have hgrow : ∀ k j s, S k j s ≠ univ → S k j s ⊂ S k j (s + Bt) := by
    intro k j s hne
    refine (hmono k j s Bt).ssubset_of_ne fun heq => hne ?_
    have hall : ∀ l ≤ Bt, S k j (s + l) = S k j s := by
      intro l hl
      apply Subset.antisymm _ (hmono k j s l)
      have := hmono k j (s + l) (Bt - l)
      rw [Nat.add_assoc, Nat.add_sub_cancel' hl, ← heq] at this
      exact this
    have hjS : j ∈ S k j s := by
      have := hmono k j 0 s
      rw [zero_add] at this
      apply this
      exact mem_filter.mpr ⟨mem_univ _, by rw [window, one_apply_eq]; exact zero_lt_one⟩
    ext i
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    have hpath := hN.conn (k + s) j i
    induction hpath with
    | refl => exact hjS
    | @tail u v _ hedge ih =>
      obtain ⟨l, hl1, hl2, hE⟩ := hedge
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hl1
      have hu : u ∈ S k j (s + t) := by rw [hall t (by omega)]; exact ih (mem_univ _)
      have hv : v ∈ S k j (s + (t + 1)) := by
        simp only [hS, mem_filter, mem_univ, true_and] at hu ⊢
        exact hstep k (s + t) v u j hu (by rw [← Nat.add_assoc]; exact hE)
      rw [hall (t + 1) (by omega)] at hv
      exact hv
  have hcard : ∀ k j m, m < n → m + 1 ≤ (S k j (m * Bt)).card := by
    intro k j m
    induction m with
    | zero =>
      intro _
      rw [Nat.zero_mul]
      exact card_pos.mpr ⟨j, by exact mem_filter.mpr ⟨mem_univ _, by rw [window, one_apply_eq]; exact zero_lt_one⟩⟩
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      rw [Nat.succ_mul]
      by_cases hu : S k j (m * Bt) = univ
      · have h2 := card_le_card (hmono k j (m * Bt) Bt)
        rw [hu, card_univ, Fintype.card_fin] at h2
        omega
      · have := card_lt_card (hgrow k j _ hu)
        omega
  have hpos : ∀ k i j, 0 < window A k ((n - 1) * Bt) i j := by
    intro k i j
    have h1 := hcard k j (n - 1) (by omega)
    have h2 : S k j ((n - 1) * Bt) = univ := by
      apply eq_univ_of_card
      rw [Fintype.card_fin]
      have := card_le_univ (S k j ((n - 1) * Bt))
      rw [Fintype.card_fin] at this
      omega
    have : i ∈ S k j ((n - 1) * Bt) := by rw [h2]; exact mem_univ _
    simpa [hS] using this
  refine ⟨(n - 1) * Bt, τ ^ ((n - 1) * Bt), Nat.mul_pos (by omega) hBt,
    Nat.mul_le_mul_right _ (by omega), le_rfl, ?_, fun k i j => hlow _ _ _ _ (hpos k i j)⟩
  have i₀ : Fin n := ⟨0, by omega⟩
  have h1 := window_row hN.row 0 ((n - 1) * Bt) i₀
  have h2 : (n : ℝ) * τ ^ ((n - 1) * Bt) ≤ 1 := by
    rw [← h1]
    calc _ = ∑ _j : Fin n, τ ^ ((n - 1) * Bt) := by simp
      _ ≤ _ := sum_le_sum fun j _ => hlow _ _ _ _ (hpos 0 i₀ j)
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 0 < τ ^ ((n - 1) * Bt) := by positivity
  nlinarith

/-! ### The states -/

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The weights do not depend on the vectors. -/
theorem rounds_snd (c z₀ : Fin n → V) (r : ℕ) (i j : Fin n) :
    (rounds A c z₀ r i).2 j = weights A r i j := by
  have : ∀ r, (fun i => (rounds A c z₀ r i).2)
      = fun i => (rounds A (0 : Fin n → ℝ) 0 r i).2 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      funext i
      have h : ∀ j, (rounds A c z₀ r j).2 = (rounds A (0 : Fin n → ℝ) 0 r j).2 := congrFun ih
      simp only [rounds, node, h]
  exact congrFun (congrFun (this r) i) j

theorem weights_zero (i j : Fin n) : weights A 0 i j = if i = j then 1 else 0 := by
  simp [weights, rounds, Pi.single_apply, eq_comm]

theorem weights_succ (r : ℕ) (i j : Fin n) : weights A (r + 1) i j
    = if i = j then 1 / (n : ℝ) else ∑ m, A r i m * weights A r m j := by
  unfold weights
  simp only [rounds, node, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h1 h2 h2
  · subst h1; ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

/-- The states in closed form, formulas (15) and (18) of the paper. -/
theorem rounds_fst (c z₀ : Fin n → V) (r : ℕ) (i : Fin n) : (rounds A c z₀ r i).1
    = ∑ j, window A 0 r i j • (z₀ j - c j) + ∑ j, weights A r i j • c j := by
  induction r generalizing i with
  | zero =>
    simp only [rounds, window, one_apply, weights_zero, ite_smul, one_smul, zero_smul,
      sum_ite_eq, mem_univ, if_true]
    abel
  | succ r ih =>
    have e1 : ∑ j, window A 0 (r + 1) i j • (z₀ j - c j)
        = ∑ m, A r i m • ∑ j, window A 0 r m j • (z₀ j - c j) := by
      simp only [window, mul_apply, smul_sum, sum_smul, smul_smul, zero_add]
      rw [sum_comm]
    set d := ∑ m, A r i m * weights A r m i - 1 / (n : ℝ) with hd
    have e2 : ∑ j, weights A (r + 1) i j • c j
        = ∑ m, A r i m • ∑ j, weights A r m j • c j - d • c i := by
      have h1 : ∀ j, weights A (r + 1) i j
          = ∑ m, A r i m * weights A r m j - if i = j then d else 0 := by
        intro j
        rw [weights_succ]
        split_ifs with h
        · subst h; rw [hd]; ring
        · ring
      simp only [h1, sub_smul, sum_sub_distrib, ite_smul, zero_smul, sum_ite_eq, mem_univ, if_true]
      congr 1
      simp only [smul_sum, sum_smul, smul_smul]
      rw [sum_comm]
    have e3 : (∑ m, A r i m • (rounds A c z₀ r m).2) i - 1 / (n : ℝ) = d := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rounds_snd]
      rfl
    simp only [rounds, node]
    rw [e3, e1, e2]
    simp only [ih, smul_add, sum_add_distrib]
    abel

/-! ### Theorem 1 -/

section Contraction

variable {B : ℕ} {η : ℝ}

/-- The errors in one round. -/
theorem err_step (hn : 0 < n) (h0 : ∀ k i j, 0 ≤ A k i j) (h1 : ∀ k i, ∑ j, A k i j = 1)
    {k : ℕ} {M : ℝ} (hM : ∀ i j, |weights A k i j - 1 / n| ≤ M) (i j : Fin n) :
    |weights A (k + 1) i j - 1 / n| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i j)
  rw [weights_succ]
  split_ifs with h
  · simpa using hM0
  · have : ∑ m, A k i m * weights A k m j - 1 / (n : ℝ)
        = ∑ m, A k i m * (weights A k m j - 1 / n) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
    rw [this]
    calc _ ≤ ∑ m, |A k i m * (weights A k m j - 1 / n)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m, A k i m * M := sum_le_sum fun m _ => by
        rw [abs_mul, abs_of_nonneg (h0 _ _ _)]
        exact mul_le_mul_of_nonneg_left (hM m j) (h0 _ _ _)
      _ = M := by rw [← sum_mul, h1, one_mul]

theorem err_mono (hn : 0 < n) (h0 : ∀ k i j, 0 ≤ A k i j) (h1 : ∀ k i, ∑ j, A k i j = 1)
    {k : ℕ} {M : ℝ} (hM : ∀ i j, |weights A k i j - 1 / n| ≤ M) (s : ℕ) (i j : Fin n) :
    |weights A (k + s) i j - 1 / n| ≤ M := by
  induction s generalizing i j with
  | zero => exact hM i j
  | succ s ih => exact err_step hn h0 h1 ih i j

/-- The errors under the substochastic recursion. -/
theorem err_window (h0 : ∀ k i j, 0 ≤ A k i j) (h1 : ∀ k i, ∑ j, A k i j = 1)
    {k : ℕ} {M : ℝ} (hM : ∀ i j, |weights A (k + 1) i j - 1 / n| ≤ M) (j : Fin n) (s : ℕ)
    (i : Fin n) : |weights A (k + 1 + s) i j - 1 / n|
      ≤ (∑ m ∈ univ.erase j, window A (k + 1) s i m) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i j)
  have hd : ∀ r, weights A (r + 1) j j - 1 / (n : ℝ) = 0 := by
    intro r; rw [weights_succ, if_pos rfl, sub_self]
  induction s generalizing i with
  | zero =>
    by_cases h : i = j
    · subst h
      rw [add_zero, hd, abs_zero]
      exact mul_nonneg (sum_nonneg fun m _ => window_nonneg h0 _ _ _ _) hM0
    · have : ∑ m ∈ univ.erase j, window A (k + 1) 0 i m = 1 := by
        simp only [window, one_apply, sum_ite_eq, mem_erase, mem_univ, and_true]
        rw [if_pos h]
      rw [this, one_mul]
      exact hM i j
  | succ s ih =>
    by_cases h : i = j
    · subst h
      have := hd (k + 1 + s)
      rw [← Nat.add_assoc, this, abs_zero]
      exact mul_nonneg (sum_nonneg fun m _ => window_nonneg h0 _ _ _ _) hM0
    · rw [← Nat.add_assoc, weights_succ, if_neg h]
      have : ∑ m, A (k + 1 + s) i m * weights A (k + 1 + s) m j - 1 / (n : ℝ)
          = ∑ m, A (k + 1 + s) i m * (weights A (k + 1 + s) m j - 1 / n) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
      rw [this]
      calc _ ≤ ∑ m, |A (k + 1 + s) i m * (weights A (k + 1 + s) m j - 1 / n)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ m, A (k + 1 + s) i m * ((∑ l ∈ univ.erase j, window A (k + 1) s m l) * M) :=
          sum_le_sum fun m _ => by
            rw [abs_mul, abs_of_nonneg (h0 _ _ _)]
            exact mul_le_mul_of_nonneg_left (ih m) (h0 _ _ _)
        _ = _ := by
          simp only [window, mul_apply]
          rw [sum_comm, sum_mul]
          simp only [mul_sum, sum_mul]
          exact sum_congr rfl fun m _ => sum_congr rfl fun l _ => by ring

theorem err_block (h0 : ∀ k i j, 0 ≤ A k i j) (h1 : ∀ k i, ∑ j, A k i j = 1)
    (hB : ∀ k i j, η ≤ window A k B i j)
    {k : ℕ} {M : ℝ} (hM : ∀ i j, |weights A (k + 1) i j - 1 / n| ≤ M) (i j : Fin n) :
    |weights A (k + 1 + B) i j - 1 / n| ≤ (1 - η) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i j)
  refine (err_window h0 h1 hM j B i).trans (mul_le_mul_of_nonneg_right ?_ hM0)
  have h2 := window_row h1 (k + 1) B i
  rw [← add_sum_erase _ _ (mem_univ j)] at h2
  linarith [hB (k + 1) i j]

theorem err_zero (hn : 0 < n) (i j : Fin n) :
    |weights A 0 i j - 1 / n| ≤ 1 := by
  have h2 : 0 < (1 : ℝ) / n := by positivity
  have h3 : (1 : ℝ) / n ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hn
  rw [weights_zero, abs_le]
  split_ifs <;> constructor <;> linarith

theorem err_zero' (hn : 2 ≤ n) (i j : Fin n) :
    |weights A 0 i j - 1 / n| ≤ 1 - 1 / n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < (1 : ℝ) / n := by positivity
  have h3 : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn'
  rw [weights_zero, abs_le]
  split_ifs <;> constructor <;> linarith

theorem err_all (hn : 2 ≤ n) (h0 : ∀ k i j, 0 ≤ A k i j) (h1 : ∀ k i, ∑ j, A k i j = 1)
    (hB : ∀ k i j, η ≤ window A k B i j) (q s : ℕ) (i j : Fin n) :
    |weights A (q * B + 1 + s) i j - 1 / n| ≤ (1 - η) ^ q * (1 - 1 / n) := by
  have key : ∀ q, ∀ i j, |weights A (q * B + 1) i j - 1 / n| ≤ (1 - η) ^ q * (1 - 1 / n) := by
    intro q
    induction q with
    | zero =>
      intro i j
      rw [Nat.zero_mul, pow_zero, one_mul]
      exact err_step (by omega) h0 h1 (err_zero' hn) i j
    | succ q ih =>
      intro i j
      have := err_block h0 h1 hB ih i j
      rw [show (q + 1) * B + 1 = q * B + 1 + B by ring, pow_succ']
      rw [mul_assoc]
      exact this
  exact err_mono (by omega) h0 h1 (key q) s i j

theorem n_eta (hn : 0 < n) (h1 : ∀ k i, ∑ j, A k i j = 1)
    (hB : ∀ k i j, η ≤ window A k B i j) : (n : ℝ) * η ≤ 1 := by
  rw [← window_row h1 0 B ⟨0, hn⟩]
  calc _ = ∑ _j : Fin n, η := by simp
    _ ≤ _ := sum_le_sum fun j _ => hB _ _ _

/-- A power with the floor of a quotient against the real power. -/
theorem floor_pow {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hB0 : 0 < B) (K : ℕ) :
    ρ ^ ((K : ℕ) / B : ℕ) ≤ ρ⁻¹ * ρ ^ (K / B : ℝ) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB0
  have h1 : (K / B : ℝ) - 1 ≤ ((K / B : ℕ) : ℝ) := by
    have h2 : K < B * (K / B) + B := Nat.lt_mul_div_succ K hB0
    have h3 : (K : ℝ) < B * ((K / B : ℕ) : ℝ) + B := by exact_mod_cast h2
    rw [sub_le_iff_le_add, div_le_iff₀ hB']
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_add hρ0]
  exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (by linarith)

/-- Theorem 1 (ii). -/
theorem thm1 (hn : 2 ≤ n) (h0 : ∀ k i j, 0 ≤ A k i j) (h1 : ∀ k i, ∑ j, A k i j = 1)
    (hB0 : 0 < B) (hη0 : 0 < η) (hη1 : η < 1) (hB : ∀ k i j, η ≤ window A k B i j) (K : ℕ) :
    √(∑ i, ∑ j, (weights A K i j - 1 / n) ^ 2) ≤ n / (1 - η) * (1 - η) ^ (K / B : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ0 : 0 < 1 - η := by linarith
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB0
  have key : ∀ {M : ℝ}, 0 ≤ M → (∀ i j, |weights A K i j - 1 / n| ≤ M) →
      √(∑ i, ∑ j, (weights A K i j - 1 / n) ^ 2) ≤ n * M := by
    intro M hM0 hM
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, M ^ 2 := sum_le_sum fun i _ => sum_le_sum fun j _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
      _ = _ := by simp; ring
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine (key zero_le_one (err_zero (by omega))).trans ?_
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    rw [le_div_iff₀ hρ0]
    nlinarith
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
    have hM : ∀ i j, |weights A (K + 1) i j - 1 / n| ≤ (1 - η) ^ (K / B) * (1 - 1 / n) := by
      intro i j
      have := err_all hn h0 h1 hB (K / B) (K % B) i j
      rw [show K / B * B + 1 + K % B = K + 1 by
        have := Nat.div_add_mod' K B; omega] at this
      exact this
    have h3 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    refine (key (mul_nonneg (by positivity) (by linarith)) hM).trans ?_
    have h4 : (n : ℝ) * (1 - 1 / n) ≤ n * (1 - η) := by
      have := n_eta (by omega) h1 hB
      have e : (n : ℝ) * (1 - 1 / n) = n - 1 := by field_simp
      rw [e]; linarith
    have h5 : (1 - η) ^ (K / B) ≤ (1 - η)⁻¹ * ((1 - η)⁻¹ * (1 - η) ^ ((K + 1 : ℕ) / B : ℝ)) := by
      refine (floor_pow hρ0 (by linarith) hB0 K).trans
        (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hρ0.le))
      rw [← Real.rpow_neg_one, ← Real.rpow_add hρ0]
      apply Real.rpow_le_rpow_of_exponent_ge hρ0 (by linarith)
      have : (1 : ℝ) / B ≤ 1 := by
        rw [div_le_one hB']; exact_mod_cast hB0
      push_cast
      rw [add_div]
      linarith
    calc (n : ℝ) * ((1 - η) ^ (K / B) * (1 - 1 / n))
        = (1 - η) ^ (K / B) * (n * (1 - 1 / n)) := by ring
      _ ≤ (1 - η) ^ (K / B) * (n * (1 - η)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ (1 - η)⁻¹ * ((1 - η)⁻¹ * (1 - η) ^ ((K + 1 : ℕ) / B : ℝ)) * (n * (1 - η)) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by field_simp

/-- Theorem 1 (i). -/
theorem thm1_mono (hn : 2 ≤ n) (h0 : ∀ k i j, 0 ≤ A k i j) (h1 : ∀ k i, ∑ j, A k i j = 1) :
    Antitone fun k => ⨆ p : Fin n × Fin n, |weights A k p.1 p.2 - 1 / n| := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  refine antitone_nat_of_succ_le fun k => ciSup_le fun p => ?_
  refine err_step (by omega) h0 h1 (fun i j => ?_) p.1 p.2
  exact le_ciSup (f := fun p : Fin n × Fin n => |weights A k p.1 p.2 - 1 / n|)
    (Set.finite_range _).bddAbove (i, j)

/-! ### Spread of the rows of a product -/

theorem spread_step {P : Matrix (Fin n) (Fin n) ℝ} (hP1 : ∀ i, ∑ j, P i j = 1)
    (hPη : ∀ i j, η ≤ P i j) (hη : 0 ≤ η) {v : Fin n → ℝ} {D : ℝ} (hv : ∀ i j, v i - v j ≤ D)
    (i j : Fin n) : ∑ m, P i m * v m - ∑ m, P j m * v m ≤ (1 - η) * D := by
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨m₀, hm₀⟩ := Finite.exists_min v
  have hD : 0 ≤ D := by simpa using hv i i
  have e : ∀ i, ∑ m, P i m * v m = v m₀ + ∑ m, P i m * (v m - v m₀) := by
    intro i; simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP1]; ring
  have h1 : ∑ m, P i m * (v m - v m₀) ≤ (1 - η) * D := by
    rw [← add_sum_erase _ _ (mem_univ m₀), sub_self, mul_zero, zero_add]
    calc _ ≤ ∑ m ∈ univ.erase m₀, P i m * D := sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_left (hv m m₀) (hη.trans (hPη _ _))
      _ = (∑ m ∈ univ.erase m₀, P i m) * D := by rw [sum_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hD
        have := hP1 i
        rw [← add_sum_erase _ _ (mem_univ m₀)] at this
        linarith [hPη i m₀]
  have h2 : 0 ≤ ∑ m, P j m * (v m - v m₀) :=
    sum_nonneg fun m _ => mul_nonneg (hη.trans (hPη _ _)) (by linarith [hm₀ m])
  rw [e i, e j]
  linarith

theorem spread_le {P : Matrix (Fin n) (Fin n) ℝ} (hP0 : ∀ i j, 0 ≤ P i j)
    (hP1 : ∀ i, ∑ j, P i j = 1) {v : Fin n → ℝ} {D : ℝ} (hv : ∀ i j, v i - v j ≤ D)
    (i j : Fin n) : ∑ m, P i m * v m - ∑ m, P j m * v m ≤ D := by
  simpa using spread_step hP1 hP0 le_rfl hv i j

theorem spread_window (h0 : ∀ k i j, 0 ≤ A k i j) (h1 : ∀ k i, ∑ j, A k i j = 1) (hη0 : 0 ≤ η)
    (hB : ∀ k i j, η ≤ window A k B i j) (k q s : ℕ) (l i j : Fin n) :
    window A k (q * B + s) i l - window A k (q * B + s) j l ≤ (1 - η) ^ q := by
  have key : ∀ q, ∀ i j, window A k (q * B) i l - window A k (q * B) j l ≤ (1 - η) ^ q := by
    intro q
    induction q with
    | zero =>
      intro i j
      simp only [Nat.zero_mul, window, one_apply, pow_zero]
      split_ifs <;> norm_num
    | succ q ih =>
      intro i j
      rw [Nat.succ_mul, window_add, mul_apply, mul_apply, pow_succ']
      exact spread_step (window_row h1 _ _) (hB _) hη0 ih i j
  rw [window_add, mul_apply, mul_apply]
  exact spread_le (window_nonneg h0 _ _) (window_row h1 _ _) (key q) i j

end Contraction

end PU

namespace PU

open Matrix Finset Filter Topology OMA.S_arxiv_2512_24483_c2

section Analysis

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open RealInnerProductSpace

/-- Cauchy-Schwarz for a linear combination of vectors. -/
theorem cs {ι : Type} (s : Finset ι) (a : ι → ℝ) (v : ι → V) :
    ‖∑ j ∈ s, a j • v j‖ ^ 2 ≤ (∑ j ∈ s, a j ^ 2) * ∑ j ∈ s, ‖v j‖ ^ 2 := by
  have h1 : ‖∑ j ∈ s, a j • v j‖ ≤ ∑ j ∈ s, |a j| * ‖v j‖ :=
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => by rw [norm_smul, Real.norm_eq_abs])
  calc _ ≤ (∑ j ∈ s, |a j| * ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ j ∈ s, |a j| ^ 2) * ∑ j ∈ s, ‖v j‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp only [sq_abs]

theorem sq_add_le (u v : V) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := parallelogram_law_with_norm ℝ u v
  nlinarith [sq_nonneg ‖u - v‖]

/-- The mean minimizes the sum of squared distances. -/
theorem mean_opt {n : ℕ} (hn : 0 < n) (y : Fin n → V) (c : V) :
    ∑ i, ‖y i - mean y‖ ^ 2 ≤ ∑ i, ‖y i - c‖ ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h0 : ∑ i, (y i - mean y) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, mean, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_one_div_cancel hn', one_smul, sub_self]
  have h1 : ∀ i, ‖y i - c‖ ^ 2
      = ‖y i - mean y‖ ^ 2 + 2 * ⟪y i - mean y, mean y - c⟫ + ‖mean y - c‖ ^ 2 := by
    intro i
    rw [← norm_add_sq_real]; congr 2; abel
  simp only [h1, sum_add_distrib, ← mul_sum, ← sum_inner, h0, inner_zero_left, mul_zero, add_zero]
  have : 0 ≤ ∑ _i : Fin n, ‖mean y - c‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  linarith

theorem mean_norm_sq {n : ℕ} (hn : 0 < n) (v : Fin n → V) :
    ‖mean v‖ ^ 2 ≤ 1 / n * ∑ i, ‖v i‖ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := cs univ (fun _ : Fin n => (1 / n : ℝ)) v
  rw [← smul_sum] at this
  refine this.trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

variable [CompleteSpace V]

/-- The descent lemma for a function with Lipschitz gradient. -/
theorem descent {f : V → ℝ} {G : V → V} (hG : ∀ x, HasGradientAt f (G x) x) {L : ℝ}
    (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) (x y : V) :
    f y ≤ f x + ⟪G x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  set e := y - x with he
  set φ : ℝ → ℝ := fun t => f (x + t • e) - t * ⟪G x, e⟫ - L / 2 * ‖e‖ ^ 2 * t ^ 2 with hφ
  have hd : ∀ t, HasDerivAt φ (⟪G (x + t • e), e⟫ - ⟪G x, e⟫ - L / 2 * ‖e‖ ^ 2 * (2 * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x
    have h2 : HasDerivAt (fun t : ℝ => f (x + t • e)) ⟪G (x + t • e), e⟫ t := by
      have := (hasGradientAt_iff_hasFDerivAt.mp (hG (x + t • e))).comp_hasDerivAt t h1
      rw [InnerProductSpace.toDual_apply_apply] at this
      exact this
    have h3 : HasDerivAt (fun t : ℝ => t * ⟪G x, e⟫) ⟪G x, e⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪G x, e⟫
    have h4 : HasDerivAt (fun t : ℝ => L / 2 * ‖e‖ ^ 2 * t ^ 2) (L / 2 * ‖e‖ ^ 2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (L / 2 * ‖e‖ ^ 2)
    exact (h2.sub h3).sub h4
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t).deriv, ← inner_sub_left]
      have h1 : ⟪G (x + t • e) - G x, e⟫ ≤ ‖G (x + t • e) - G x‖ * ‖e‖ := real_inner_le_norm _ _
      have h2 := hL (x + t • e) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg e)
      nlinarith
  have := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [hφ, one_smul, zero_smul, add_zero] at this
  rw [he, add_sub_cancel] at this
  rw [he]
  linarith

/-- The gradient is controlled by the gap to a lower bound. -/
theorem grad_sq_le {f : V → ℝ} {G : V → V} (hG : ∀ x, HasGradientAt f (G x) x) {L : ℝ}
    (hL0 : 0 < L) (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) {m : ℝ} (hm : ∀ y, m ≤ f y) (x : V) :
    ‖G x‖ ^ 2 ≤ 2 * L * (f x - m) := by
  have h1 := descent hG hL x (x - (1 / L) • G x)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow] at h1
  have h2 := hm (x - (1 / L) • G x)
  have h3 : L / 2 * ((1 / L) ^ 2 * ‖G x‖ ^ 2) = 1 / (2 * L) * ‖G x‖ ^ 2 := by field_simp
  have h4 : 1 / L * ‖G x‖ ^ 2 = 2 * (1 / (2 * L) * ‖G x‖ ^ 2) := by field_simp
  have h5 : 1 / (2 * L) * ‖G x‖ ^ 2 ≤ f x - m := by linarith
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h5
  linarith

theorem mean_hasGradient {n : ℕ} {f : Fin n → V → ℝ} {G : Fin n → V → V}
    (hG : ∀ i x, HasGradientAt (f i) (G i x) x) (x : V) :
    HasGradientAt (fun y => mean fun i => f i y) (mean fun i => G i x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y => ∑ i, f i y) (∑ i, InnerProductSpace.toDual ℝ V (G i x)) x :=
    HasFDerivAt.fun_sum fun i _ => hasGradientAt_iff_hasFDerivAt.mp (hG i x)
  have h2 := h1.const_smul (1 / n : ℝ)
  have e : InnerProductSpace.toDual ℝ V (mean fun i => G i x)
      = (1 / n : ℝ) • ∑ i, InnerProductSpace.toDual ℝ V (G i x) := by
    ext v
    simp [mean, real_inner_smul_left, sum_inner]
  rw [e]
  exact h2

theorem mean_lip {n : ℕ} (hn : 0 < n) {G : Fin n → V → V} {L : ℝ}
    (hL : ∀ i x y, ‖G i x - G i y‖ ≤ L * ‖x - y‖) (x y : V) :
    ‖(mean fun i => G i x) - mean fun i => G i y‖ ≤ L * ‖x - y‖ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold mean
  rw [← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc _ ≤ (1 / n : ℝ) * ∑ _i : Fin n, L * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ => hL i x y))
          (by positivity)
    _ = _ := by simp; field_simp

/-- The estimate of the first order terms in Lemma 2 of the paper. -/
theorem quad_est (h s p q : V) {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L) (hγL : L * γ ≤ 1 / 6) :
    ⟪h, -(γ • s) + p - γ • q⟫ + L / 2 * ‖-(γ • s) + p - γ • q‖ ^ 2
      ≤ -(γ / 6) * ‖h‖ ^ 2 + γ / 2 * ‖s - h‖ ^ 2 + 7 / 4 * (γ⁻¹ * ‖p‖ ^ 2)
        + 7 / 4 * (γ * ‖q‖ ^ 2) := by
  have hu : 0 < γ⁻¹ := inv_pos.mpr hγ
  have huγ : γ⁻¹ * γ = 1 := inv_mul_cancel₀ hγ.ne'
  have e1 : ⟪h, -(γ • s) + p - γ • q⟫ = -γ * ⟪h, s⟫ + ⟪h, p⟫ - γ * ⟪h, q⟫ := by
    rw [inner_sub_right, inner_add_right, inner_neg_right, real_inner_smul_right,
      real_inner_smul_right]
    ring
  have e2 : ‖s - h‖ ^ 2 = ‖s‖ ^ 2 - 2 * ⟪h, s⟫ + ‖h‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have e3 : ⟪h, p⟫ ≤ γ / 6 * ‖h‖ ^ 2 + 3 / 2 * (γ⁻¹ * ‖p‖ ^ 2) := by
    have h1 := real_inner_le_norm h p
    have h2 : 0 ≤ γ⁻¹ * (γ * ‖h‖ - 3 * ‖p‖) ^ 2 := by positivity
    have h3 : γ⁻¹ * (γ * ‖h‖ - 3 * ‖p‖) ^ 2
        = γ * ‖h‖ ^ 2 - 6 * (‖h‖ * ‖p‖) + 9 * (γ⁻¹ * ‖p‖ ^ 2) := by
      field_simp
      ring
    linarith
  have e4 : -(γ * ⟪h, q⟫) ≤ γ / 6 * ‖h‖ ^ 2 + 3 / 2 * (γ * ‖q‖ ^ 2) := by
    have h1 : -⟪h, q⟫ ≤ ‖h‖ * ‖q‖ := (neg_le_abs _).trans (abs_real_inner_le_norm h q)
    have h2 : 0 ≤ (‖h‖ - 3 * ‖q‖) ^ 2 := by positivity
    have h3 : -⟪h, q⟫ ≤ 1 / 6 * ‖h‖ ^ 2 + 3 / 2 * ‖q‖ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h3 hγ.le
    linarith
  have e5 : ‖-(γ • s) + p - γ • q‖ ^ 2 ≤ 3 * (γ ^ 2 * ‖s‖ ^ 2 + ‖p‖ ^ 2 + γ ^ 2 * ‖q‖ ^ 2) := by
    have h1 : ‖-(γ • s) + p - γ • q‖ ≤ γ * ‖s‖ + ‖p‖ + γ * ‖q‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (γ * ‖s‖ - ‖p‖), sq_nonneg (γ * ‖s‖ - γ * ‖q‖),
      sq_nonneg (‖p‖ - γ * ‖q‖)]
  have e6 := mul_le_mul_of_nonneg_left e5 (by positivity : 0 ≤ L / 2)
  have f1 : L * (γ ^ 2 * ‖s‖ ^ 2) ≤ 1 / 6 * (γ * ‖s‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hγL (by positivity : 0 ≤ γ * ‖s‖ ^ 2)
    linarith
  have f2 : L * ‖p‖ ^ 2 ≤ 1 / 6 * (γ⁻¹ * ‖p‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hγL (by positivity : 0 ≤ γ⁻¹ * ‖p‖ ^ 2)
    have e : L * γ * (γ⁻¹ * ‖p‖ ^ 2) = L * ‖p‖ ^ 2 := by field_simp
    linarith
  have f3 : L * (γ ^ 2 * ‖q‖ ^ 2) ≤ 1 / 6 * (γ * ‖q‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hγL (by positivity : 0 ≤ γ * ‖q‖ ^ 2)
    linarith
  have f4 : 0 ≤ γ * ‖s‖ ^ 2 := by positivity
  rw [e1]
  have e2' : γ / 2 * ‖s - h‖ ^ 2 = γ / 2 * ‖s‖ ^ 2 - γ * ⟪h, s⟫ + γ / 2 * ‖h‖ ^ 2 := by
    rw [e2]; ring
  rw [e2']
  linarith

/-! ### One outer step -/

theorem outer_step {n : ℕ} (hn : 0 < n) {f : Fin n → V → ℝ} {G : Fin n → V → V}
    (hG : ∀ i x, HasGradientAt (f i) (G i x) x) {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ i x y, ‖G i x - G i y‖ ≤ L * ‖x - y‖) {m : Fin n → ℝ} (hm : ∀ i y, m i ≤ f i y)
    {M W : Fin n → Fin n → ℝ} (hM0 : ∀ i j, 0 ≤ M i j) (hM1 : ∀ i, ∑ j, M i j = 1) {κ : ℝ}
    (i₀ : Fin n) (hMκ : ∑ i, ∑ j, (M i j - M i₀ j) ^ 2 ≤ κ ^ 2)
    (hWκ : ∑ i, ∑ j, (W i j - 1 / n) ^ 2 ≤ κ ^ 2) (hκ : κ ^ 2 ≤ 1 / 9) {γ : ℝ} (hγ : 0 < γ)
    (hγL : L * γ ≤ 1 / 6) (x x' : Fin n → V)
    (hx' : ∀ i, x' i = ∑ j, M i j • x j - γ • ∑ j, W i j • G j (x j)) :
    ∑ i, ‖x' i - mean x'‖ ^ 2 ≤ 1 / 3 * ∑ i, ‖x i - mean x‖ ^ 2
        + 8 * n * γ ^ 2 * L * κ ^ 2 * ((mean fun i => f i (mean x)) - mean m) ∧
    γ / 6 * ‖mean fun i => G i (mean x)‖ ^ 2 ≤
      (1 + 8 * γ * L * κ ^ 2) * ((mean fun i => f i (mean x)) - mean m)
        - ((mean fun i => f i (mean x')) - mean m) + 2 * (γ⁻¹ * ∑ i, ‖x i - mean x‖ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set y := mean x with hy
  set Δ := ∑ i, ‖x i - y‖ ^ 2 with hΔ
  set D := (mean fun i => f i y) - mean m with hD
  set Γ := ∑ i, ‖G i (x i)‖ ^ 2 with hΓ
  have hΔ0 : 0 ≤ Δ := sum_nonneg fun _ _ => by positivity
  have hκ0 : 0 ≤ κ ^ 2 := sq_nonneg _
  have hDeq : (n : ℝ) * D = ∑ i, (f i y - m i) := by
    rw [hD]; unfold mean
    rw [sum_sub_distrib, smul_eq_mul, smul_eq_mul]
    field_simp
  have hD0 : 0 ≤ D := by
    have : 0 ≤ (n : ℝ) * D := by
      rw [hDeq]; exact sum_nonneg fun i _ => sub_nonneg.mpr (hm i y)
    exact (mul_nonneg_iff_of_pos_left hn').mp this
  -- formula (22)
  have hΓle : Γ ≤ 2 * L ^ 2 * Δ + 4 * n * L * D := by
    have h1 : ∀ i, ‖G i (x i)‖ ^ 2 ≤ 2 * L ^ 2 * ‖x i - y‖ ^ 2 + 4 * L * (f i y - m i) := by
      intro i
      have h2 := sq_add_le (G i (x i) - G i y) (G i y)
      rw [sub_add_cancel] at h2
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (hL i (x i) y) 2
      have h4 := grad_sq_le (hG i) hL0 (hL i) (hm i) y
      rw [mul_pow] at h3
      linarith
    calc Γ ≤ ∑ i, (2 * L ^ 2 * ‖x i - y‖ ^ 2 + 4 * L * (f i y - m i)) := sum_le_sum fun i _ => h1 i
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hDeq]; ring
  have hΓ0 : 0 ≤ Γ := sum_nonneg fun _ _ => by positivity
  -- deviations from the mean
  have hMx : ∀ i, ∑ j, M i j • x j = y + ∑ j, M i j • (x j - y) := by
    intro i
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hM1, one_smul]
    abel
  have hWg : ∀ i, ∑ j, W i j • G j (x j)
      = (mean fun j => G j (x j)) + ∑ j, (W i j - 1 / n) • G j (x j) := by
    intro i
    simp only [sub_smul, sum_sub_distrib, ← smul_sum, mean]
    abel
  have hΔsum : ∑ i, ∑ j, (W i j - 1 / (n : ℝ)) ^ 2 * Γ ≤ κ ^ 2 * Γ := by
    simp only [← sum_mul]
    exact mul_le_mul_of_nonneg_right hWκ hΓ0
  constructor
  · -- Lemma 3
    set c := y + ∑ j, M i₀ j • (x j - y) - γ • mean fun j => G j (x j) with hc
    have h1 : ∀ i, ‖x' i - c‖ ^ 2 ≤ 2 * ((∑ j, (M i j - M i₀ j) ^ 2) * Δ)
        + 2 * (γ ^ 2 * ((∑ j, (W i j - 1 / n) ^ 2) * Γ)) := by
      intro i
      have e : x' i - c = ∑ j, (M i j - M i₀ j) • (x j - y)
          + -(γ • ∑ j, (W i j - 1 / (n : ℝ)) • G j (x j)) := by
        rw [hx', hMx, hWg, hc]
        simp only [sub_smul (M i _), sum_sub_distrib, smul_add]
        abel
      rw [e]
      refine (sq_add_le _ _).trans ?_
      rw [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h2 := cs univ (fun j => M i j - M i₀ j) (fun j => x j - y)
      have h3 := cs univ (fun j => W i j - 1 / (n : ℝ)) (fun j => G j (x j))
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg γ)
      linarith
    have h2 : ∑ i, ‖x' i - mean x'‖ ^ 2 ≤ 2 * (κ ^ 2 * Δ) + 2 * (γ ^ 2 * (κ ^ 2 * Γ)) := by
      refine (mean_opt hn x' c).trans ((sum_le_sum fun i _ => h1 i).trans ?_)
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_mul, ← sum_mul]
      have a1 := mul_le_mul_of_nonneg_right hMκ hΔ0
      have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWκ hΓ0) (sq_nonneg γ)
      linarith
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hΓle (by positivity : 0 ≤ 2 * (γ ^ 2 * κ ^ 2))
    have h4 : (L * γ) ^ 2 ≤ (1 / 6) ^ 2 := pow_le_pow_left₀ (by positivity) hγL 2
    have h5 : κ ^ 2 * Δ ≤ 1 / 9 * Δ := mul_le_mul_of_nonneg_right hκ hΔ0
    have h6 : (L * γ) ^ 2 * (κ ^ 2 * Δ) ≤ (1 / 6) ^ 2 * (1 / 9 * Δ) :=
      mul_le_mul h4 h5 (by positivity) (by positivity)
    have h7 : 2 * (γ ^ 2 * κ ^ 2) * (2 * L ^ 2 * Δ + 4 * n * L * D)
        = 4 * ((L * γ) ^ 2 * (κ ^ 2 * Δ)) + 8 * n * γ ^ 2 * L * κ ^ 2 * D := by ring
    rw [h7] at h3
    linarith
  · -- Lemma 2
    set s := mean fun j => G j (x j) with hs
    set h := mean fun i => G i y with hh
    set p := mean fun i => ∑ j, M i j • (x j - y) with hp
    set q := mean fun i => ∑ j, (W i j - 1 / (n : ℝ)) • G j (x j) with hq
    have hmean : mean x' = y + (-(γ • s) + p - γ • q) := by
      have e : ∀ i, x' i = (y - γ • s) + ∑ j, M i j • (x j - y)
          - γ • ∑ j, (W i j - 1 / (n : ℝ)) • G j (x j) := by
        intro i; rw [hx', hMx, hWg, smul_add]; abel
      rw [hp, hq]
      unfold mean
      simp only [e]
      rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub,
        smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hn'.ne', one_smul,
        ← smul_sum, smul_comm γ (1 / (n : ℝ))]
      abel
    have hdesc := descent (mean_hasGradient hG) (mean_lip hn hL) y (mean x')
    rw [hmean, add_sub_cancel_left, ← hh] at hdesc
    have hq1 := quad_est h s p q hγ hL0 hγL
    -- the three errors
    have b1 : ‖s - h‖ ^ 2 ≤ 1 / n * (L ^ 2 * Δ) := by
      have e : s - h = mean fun i => G i (x i) - G i y := by
        rw [hs, hh]; unfold mean; rw [← smul_sub, ← sum_sub_distrib]
      rw [e]
      refine (mean_norm_sq hn _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hΔ, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hL i _ _) 2
    have b2 : ‖p‖ ^ 2 ≤ Δ := by
      refine (mean_norm_sq hn _).trans ?_
      have : ∀ i, ‖∑ j, M i j • (x j - y)‖ ^ 2 ≤ Δ := by
        intro i
        refine (cs univ (M i) fun j => x j - y).trans ?_
        have h1 : ∑ j, M i j ^ 2 ≤ 1 := by
          rw [← hM1 i]
          refine sum_le_sum fun j _ => ?_
          have : M i j ≤ 1 := by
            rw [← hM1 i]
            exact single_le_sum (f := M i) (fun j _ => hM0 i j) (mem_univ j)
          nlinarith [hM0 i j]
        exact mul_le_of_le_one_left hΔ0 h1
      calc _ ≤ 1 / (n : ℝ) * ∑ _i : Fin n, Δ :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => this i) (by positivity)
        _ = Δ := by simp; field_simp
    have b3 : ‖q‖ ^ 2 ≤ 1 / n * (κ ^ 2 * Γ) := by
      refine (mean_norm_sq hn _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (sum_le_sum fun i _ => cs univ (fun j => W i j - 1 / (n : ℝ)) _).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hWκ hΓ0
    have hu : 0 < γ⁻¹ := inv_pos.mpr hγ
    have hinv : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact hn1
    have hLγ2 : L ^ 2 * γ ≤ 1 / 36 * γ⁻¹ := by
      have h4 : (L * γ) ^ 2 ≤ (1 / 6) ^ 2 := pow_le_pow_left₀ (by positivity) hγL 2
      have := mul_le_mul_of_nonneg_right h4 hu.le
      have e : (L * γ) ^ 2 * γ⁻¹ = L ^ 2 * γ := by field_simp
      linarith
    have hLΔ : L ^ 2 * γ * Δ ≤ 1 / 36 * (γ⁻¹ * Δ) := by
      have := mul_le_mul_of_nonneg_right hLγ2 hΔ0
      linarith
    have c1 : γ / 2 * ‖s - h‖ ^ 2 ≤ 1 / 72 * (γ⁻¹ * Δ) := by
      have h1 : 1 / (n : ℝ) * (L ^ 2 * Δ) ≤ L ^ 2 * Δ := mul_le_of_le_one_left (by positivity) hinv
      have := mul_le_mul_of_nonneg_left (b1.trans h1) (by positivity : 0 ≤ γ / 2)
      linarith
    have c2 : γ⁻¹ * ‖p‖ ^ 2 ≤ γ⁻¹ * Δ := mul_le_mul_of_nonneg_left b2 hu.le
    have c3 : γ * ‖q‖ ^ 2 ≤ 1 / 162 * (γ⁻¹ * Δ) + 4 * (γ * L * κ ^ 2 * D) := by
      have h1 : 1 / (n : ℝ) * (κ ^ 2 * Γ) ≤ 2 * κ ^ 2 * L ^ 2 * Δ + 4 * κ ^ 2 * L * D := by
        have h2 := mul_le_mul_of_nonneg_left hΓle (by positivity : 0 ≤ 1 / (n : ℝ) * κ ^ 2)
        have h3 : 1 / (n : ℝ) * κ ^ 2 * (2 * L ^ 2 * Δ + 4 * n * L * D)
            = 1 / (n : ℝ) * (2 * κ ^ 2 * L ^ 2 * Δ) + 4 * κ ^ 2 * L * D := by field_simp
        have h4 : 1 / (n : ℝ) * (2 * κ ^ 2 * L ^ 2 * Δ) ≤ 2 * κ ^ 2 * L ^ 2 * Δ :=
          mul_le_of_le_one_left (by positivity) hinv
        linarith
      have h2 := mul_le_mul_of_nonneg_left (b3.trans h1) hγ.le
      have h3 : κ ^ 2 * (L ^ 2 * γ * Δ) ≤ 1 / 9 * (1 / 36 * (γ⁻¹ * Δ)) :=
        mul_le_mul hκ hLΔ (by positivity) (by norm_num)
      linarith
    have c4 : 0 ≤ γ * L * κ ^ 2 * D := by positivity
    have c5 : 0 ≤ γ⁻¹ * Δ := by positivity
    rw [hmean]
    have hgoal : (1 + 8 * γ * L * κ ^ 2) * D = D + 8 * (γ * L * κ ^ 2 * D) := by ring
    rw [hgoal]
    simp only [hD]
    linarith

/-! ### Summation over the outer steps -/

/-- The weights used in place of Lemma 4 of the paper. -/
noncomputable def om (k : ℕ) : ℝ := (k + 1) / (3 * k + 1)

theorem om_step (k : ℕ) {e : ℝ} (he : e ≤ 1 / (2 * (k + 1) ^ 2)) :
    om (k + 1) * (1 + e) ≤ om k ∧ 1 / 3 ≤ om (k + 1) ∧ om (k + 1) ≤ 1 / 2 := by
  unfold om
  push_cast
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ ((k : ℝ) + 1 + 1) / (3 * (k + 1) + 1) * (1 + 1 / (2 * (k + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1 : ℝ) + 1 / (2 * (k + 1) ^ 2) = (2 * (k + 1) ^ 2 + 1) / (2 * (k + 1) ^ 2) := by
          field_simp
        rw [this, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hk hk, mul_nonneg (mul_nonneg hk hk) hk]
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem telescope {D H Δ : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) (hH : ∀ k, 0 ≤ H k) (hΔ : ∀ k, 0 ≤ Δ k)
    {γ : ℝ} (hγ : 0 < γ) {e : ℕ → ℝ} (he : ∀ k : ℕ, e k ≤ 1 / (2 * ((k : ℝ) + 1) ^ 2))
    (hstep : ∀ k, γ / 6 * H k + 12 * (γ⁻¹ * Δ (k + 1))
      ≤ (1 + e k) * D k - D (k + 1) + 6 * (γ⁻¹ * Δ k)) (hΔ0 : Δ 0 = 0) (K : ℕ) :
    om K * D K + γ / 18 * ∑ k ∈ range K, H k + γ⁻¹ * ∑ k ∈ range K, Δ k + 4 * (γ⁻¹ * Δ K)
      ≤ D 0 := by
  have hu : 0 < γ⁻¹ := inv_pos.mpr hγ
  induction K with
  | zero => simp [om, hΔ0]
  | succ K ih =>
    obtain ⟨h1, h2, h3⟩ := om_step K (he K)
    set w := om (K + 1) with hw
    have a1 := mul_le_mul_of_nonneg_left (hstep K) (by linarith : 0 ≤ w)
    have a2 := mul_le_mul_of_nonneg_right h1 (hD K)
    have a3 := mul_le_mul_of_nonneg_right h2
      (by have := hH K; positivity : 0 ≤ γ / 6 * H K)
    have a4 := mul_le_mul_of_nonneg_right h2
      (by have := hΔ (K + 1); positivity : 0 ≤ 12 * (γ⁻¹ * Δ (K + 1)))
    have a5 := mul_le_mul_of_nonneg_right h3
      (by have := hΔ K; positivity : 0 ≤ 6 * (γ⁻¹ * Δ K))
    rw [sum_range_succ, sum_range_succ, mul_add, mul_add]
    nlinarith

end Analysis

end PU

namespace PU

open Matrix Finset Filter Topology OMA.S_arxiv_2512_24483_c2

section Constants

variable {n B : ℕ} {η : ℝ}

theorem rate_mem (hB0 : 0 < B) (hη0 : 0 < η) (hη1 : η < 1) : 0 < rate B η ∧ rate B η < 1 := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB0
  exact ⟨Real.rpow_pos_of_pos (by linarith) _,
    Real.rpow_lt_one (by linarith) (by linarith) (by positivity)⟩

theorem rate_pow (hη1 : η < 1) (R : ℕ) : rate B η ^ (R : ℝ) = (1 - η) ^ (R / B : ℝ) := by
  unfold rate
  rw [← Real.rpow_mul (by linarith)]
  congr 1
  ring

theorem log_rate_pos (hB0 : 0 < B) (hη0 : 0 < η) (hη1 : η < 1) :
    0 < Real.log (1 / rate B η) := by
  obtain ⟨h1, h2⟩ := rate_mem hB0 hη0 hη1
  exact Real.log_pos (by rw [lt_div_iff₀ h1]; linarith)

theorem need_use (hB0 : 0 < B) (hη0 : 0 < η) (hη1 : η < 1) {y : ℝ} (hy : 0 < y) {R : ℕ}
    (h : Real.log y / Real.log (1 / rate B η) ≤ R) : y * (1 - η) ^ (R / B : ℝ) ≤ 1 := by
  obtain ⟨h1, h2⟩ := rate_mem hB0 hη0 hη1
  rw [div_le_iff₀ (log_rate_pos hB0 hη0 hη1), one_div, Real.log_inv] at h
  rw [← rate_pow hη1, ← Real.exp_log hy, Real.rpow_def_of_pos h1, ← Real.exp_add]
  rw [Real.exp_le_one_iff]
  linarith

theorem CW_pos (hn : 0 < n) (hη1 : η < 1) : 0 < CW n η := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_pos this (by linarith)

theorem CW_le_CA (hn : 0 < n) (hη0 : 0 < η) (hη1 : η < 1) : CW n η ≤ CA n η := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h2 : 1 ≤ η⁻¹ := (one_le_inv₀ hη0).mpr hη1.le
  have h3 : (1 - η)⁻¹ ≤ (1 + η) / (1 - η) := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h4 : 0 < (1 - η)⁻¹ := inv_pos.mpr (by linarith)
  unfold CW CA
  rw [div_eq_mul_inv]
  refine mul_le_mul ?_ h3 h4.le (by positivity)
  calc (n : ℝ) = n * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul h1 h2 zero_le_one (by positivity)

end Constants

section Final

variable {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {B : ℕ} {η : ℝ}

theorem window_shift (t k s : ℕ) : window (fun r => A (t + r)) k s = window A (t + k) s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [window, window, ih, Nat.add_assoc]

/-- The rows of a long product are close to each other. -/
theorem rows_close (h0 : ∀ k i j, 0 ≤ A k i j) (h1 : ∀ k i, ∑ j, A k i j = 1)
    (hB0 : 0 < B) (hη0 : 0 < η) (hη1 : η < 1) (hB : ∀ k i j, η ≤ window A k B i j) (R : ℕ)
    (i₀ : Fin n) : ∑ i, ∑ j, (window A 0 R i j - window A 0 R i₀ j) ^ 2
      ≤ (CW n η * (1 - η) ^ (R / B : ℝ)) ^ 2 := by
  have hρ0 : 0 < 1 - η := by linarith
  have hM : ∀ i j, |window A 0 R i j - window A 0 R i₀ j| ≤ (1 - η)⁻¹ * (1 - η) ^ (R / B : ℝ) := by
    intro i j
    refine le_trans ?_ (floor_pow hρ0 (by linarith) hB0 R)
    have h2 := spread_window h0 h1 hη0.le hB 0 (R / B) (R % B) j
    rw [Nat.div_add_mod'] at h2
    rw [abs_le]
    constructor
    · linarith [h2 i₀ i]
    · exact h2 i i₀
  calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ((1 - η)⁻¹ * (1 - η) ^ (R / B : ℝ)) ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, CW]
      ring

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Formula (16). -/
theorem pulm_bound (hn : 2 ≤ n) (h0 : ∀ k i j, 0 ≤ A k i j) (h1 : ∀ k i, ∑ j, A k i j = 1)
    (hB0 : 0 < B) (hη0 : 0 < η) (hη1 : η < 1) (hB : ∀ k i j, η ≤ window A k B i j)
    (x : Fin n → V) (K : ℕ) : √(∑ i, ‖pulm A x K i - mean x‖ ^ 2) ≤
      n / (1 - η) * (1 - η) ^ (K / B : ℝ) * √(∑ i, ‖x i‖ ^ 2) := by
  have hX : 0 ≤ ∑ i, ‖x i‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (thm1 hn h0 h1 hB0 hη0 hη1 hB K)
    (Real.sqrt_nonneg _))
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _), sum_mul]
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  have : pulm A x K i - mean x = ∑ j, (weights A K i j - 1 / (n : ℝ)) • x j := by
    unfold pulm mean
    rw [rounds_fst]
    simp only [sub_self, smul_zero, sum_const_zero, zero_add, sub_smul, sum_sub_distrib, smul_sum]
  rw [this]
  exact cs _ _ _

end Final

section Optimization

variable {n d : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {B : ℕ} {η : ℝ}
  {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L γ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℕ → ℕ}

theorem mean_const {V : Type} [AddCommGroup V] [Module ℝ V] (hn : 0 < n) (v : V) :
    (mean fun _ : Fin n => v) = v := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [mean, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    one_div_mul_cancel hn', one_smul]

/-- One outer step of Algorithm 2 in closed form, formula (18). -/
theorem dgd_succ (k : ℕ) (i : Fin n) : dgd A f γ R x₀ (k + 1) i
    = ∑ j, window (fun r => A (∑ j ∈ range k, R j + r)) 0 (R k) i j • dgd A f γ R x₀ k j
      - γ • ∑ j, weights (fun r => A (∑ j ∈ range k, R j + r)) (R k) i j •
        gradient (f j) (dgd A f γ R x₀ k j) := by
  rw [dgd]
  refine (rounds_fst _ _ _ _).trans ?_
  simp only [sub_neg_eq_add, sub_add_cancel, smul_neg, sum_neg_distrib, ← sub_eq_add_neg, smul_sum]
  congr 1
  exact sum_congr rfl fun j _ => smul_comm _ _ _

theorem opt_bound (hn : 2 ≤ n) (h0 : ∀ k i j, 0 ≤ A k i j) (h1 : ∀ k i, ∑ j, A k i j = 1)
    (hB0 : 0 < B) (hη0 : 0 < η) (hη1 : η < 1) (hB : ∀ k i j, η ≤ window A k B i j)
    (hf : ∀ i, Differentiable ℝ (f i)) (hfb : ∀ i, BddBelow (Set.range (f i))) (hL0 : 0 < L)
    (hL : ∀ i x y, ‖gradient (f i) x - gradient (f i) y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ)
    (hγ1 : γ ≤ (1 - η) ^ 2 / (16 * n ^ 2 * (1 + 12 * n) * L))
    (hR : ∀ k, need n B η k ≤ R k) (K : ℕ) :
    γ / 18 * ∑ k ∈ range K, ‖gradient (fun y => mean fun i => f i y)
        (mean (dgd A f γ R x₀ k))‖ ^ 2
      + γ⁻¹ * ∑ k ∈ range K, ∑ i, ‖dgd A f γ R x₀ k i - mean (dgd A f γ R x₀ k)‖ ^ 2
      ≤ (mean fun i => f i x₀) - mean fun i => ⨅ y, f i y := by
  have hn0 : 0 < n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ0 : 0 < 1 - η := by linarith
  have hG : ∀ i x, HasGradientAt (f i) (gradient (f i) x) x := fun i x => (hf i x).hasGradientAt
  have hm : ∀ i y, ⨅ y, f i y ≤ f i y := fun i y => ciInf_le (hfb i) y
  have hgF : ∀ y, gradient (fun y => mean fun i => f i y) y = mean fun i => gradient (f i) y :=
    fun y => (mean_hasGradient hG y).gradient
  set x := dgd A f γ R x₀ with hx
  set κ : ℕ → ℝ := fun k => CW n η * (1 - η) ^ (R k / B : ℝ) with hκ
  have hCW := CW_pos hn0 hη1
  have hCA := CW_le_CA hn0 hη0 hη1
  have hκ0 : ∀ k, 0 < κ k := fun k => mul_pos hCW (Real.rpow_pos_of_pos hρ0 _)
  have hκ3 : ∀ k, κ k ≤ 1 / 3 := by
    intro k
    have h2 := need_use hB0 hη0 hη1 (by linarith : 0 < 3 * CA n η)
      (((le_max_left _ _).trans (le_max_left _ _)).trans (hR k))
    have h3 := mul_le_mul_of_nonneg_right hCA (Real.rpow_pos_of_pos hρ0 (R k / B : ℝ)).le
    have : κ k = CW n η * (1 - η) ^ (R k / B : ℝ) := rfl
    rw [this]
    linarith
  have hκk : ∀ k : ℕ, κ k * (k + 1) ≤ CW n η := by
    intro k
    have h2 := need_use hB0 hη0 hη1 (by positivity : (0 : ℝ) < 1 + k)
      ((le_max_right _ _).trans (hR k))
    have h3 := mul_le_mul_of_nonneg_left h2 hCW.le
    have : κ k = CW n η * (1 - η) ^ (R k / B : ℝ) := rfl
    rw [this]
    linarith
  have hκ9 : ∀ k, κ k ^ 2 ≤ 1 / 9 := fun k => by nlinarith [hκ0 k, hκ3 k]
  -- the step size
  have hstepsize : γ * L * (16 * (1 + 12 * n)) * CW n η ^ 2 ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hγ1
    have e : γ * L * (16 * (1 + 12 * n)) * CW n η ^ 2
        = γ * (16 * n ^ 2 * (1 + 12 * n) * L) / (1 - η) ^ 2 := by
      unfold CW; field_simp
    rw [e, div_le_one (by positivity)]
    exact hγ1
  have hCW1 : 2 ≤ CW n η := by
    unfold CW
    rw [le_div_iff₀ hρ0]; linarith
  have hγL : L * γ ≤ 1 / 6 := by
    have h2 : 0 < L * γ := by positivity
    have h3 : 4 ≤ CW n η ^ 2 := by nlinarith
    have h4 : (6 : ℝ) ≤ 16 * (1 + 12 * n) * CW n η ^ 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 h2.le
    linarith
  have i₀ : Fin n := ⟨0, hn0⟩
  -- one outer step
  have hone := fun k => outer_step hn0 hG hL0 hL hm
    (M := window (fun r => A (∑ j ∈ range k, R j + r)) 0 (R k))
    (W := weights (fun r => A (∑ j ∈ range k, R j + r)) (R k)) (κ := κ k)
    (window_nonneg (fun _ => h0 _) _ _) (window_row (fun _ => h1 _) _ _) i₀
    (rows_close (fun _ => h0 _) (fun _ => h1 _) hB0 hη0 hη1
      (fun k' => by rw [window_shift]; exact hB _) _ _)
    (by
      have h2 := thm1 hn (A := fun r => A (∑ j ∈ range k, R j + r)) (fun _ => h0 _)
        (fun _ => h1 _) hB0 hη0 hη1 (fun k' => by rw [window_shift]; exact hB _) (R k)
      exact (Real.sqrt_le_left (hκ0 k).le).mp h2)
    (hκ9 k) hγ hγL (x k) (x (k + 1)) (fun i => dgd_succ k i)
  have hD : ∀ k, 0 ≤ (mean fun i => f i (mean (x k))) - mean fun i => ⨅ y, f i y := by
    intro k
    unfold mean
    rw [← smul_sub, ← sum_sub_distrib, smul_eq_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => sub_nonneg.mpr (hm i _))
  have hx0 : ∀ i, x 0 i = x₀ := fun i => rfl
  have hm0 : mean (x 0) = x₀ := by
    have : x 0 = fun _ => x₀ := funext hx0
    rw [this, mean_const hn0]
  have htel := telescope (D := fun k => (mean fun i => f i (mean (x k))) - mean fun i => ⨅ y, f i y)
    (H := fun k => ‖mean fun i => gradient (f i) (mean (x k))‖ ^ 2)
    (Δ := fun k => ∑ i, ‖x k i - mean (x k)‖ ^ 2) hD (fun k => by positivity)
    (fun k => sum_nonneg fun _ _ => by positivity) hγ
    (e := fun k => (8 + 96 * n) * γ * L * κ k ^ 2) (fun k => by
      have h2 := pow_le_pow_left₀ (mul_nonneg (hκ0 k).le (by positivity)) (hκk k) 2
      rw [le_div_iff₀ (by positivity)]
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ γ * L * (16 * (1 + 12 * n)))
      have e : (8 + 96 * n) * γ * L * κ k ^ 2 * (2 * ((k : ℝ) + 1) ^ 2)
          = γ * L * (16 * (1 + 12 * n)) * (κ k * (k + 1)) ^ 2 := by ring
      rw [e]
      linarith) (fun k => by
      obtain ⟨a1, a2⟩ := hone k
      have hu : 0 < γ⁻¹ := inv_pos.mpr hγ
      have a3 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 12 * γ⁻¹)
      set D := (mean fun i => f i (mean (x k))) - mean fun i => ⨅ y, f i y
      have e : 12 * γ⁻¹ * (1 / 3 * ∑ i, ‖x k i - mean (x k)‖ ^ 2
          + 8 * n * γ ^ 2 * L * κ k ^ 2 * D) = 4 * (γ⁻¹ * ∑ i, ‖x k i - mean (x k)‖ ^ 2)
          + 96 * n * γ * L * κ k ^ 2 * D := by
        field_simp
        ring
      rw [e] at a3
      linarith) (by simp [hm0, hx0]) K
  have hrest : 0 ≤ om K * ((mean fun i => f i (mean (x K))) - mean fun i => ⨅ y, f i y) :=
    mul_nonneg (by unfold om; positivity) (hD K)
  have hrest2 : 0 ≤ 4 * (γ⁻¹ * ∑ i, ‖x K i - mean (x K)‖ ^ 2) := by
    have : 0 < γ⁻¹ := inv_pos.mpr hγ
    have : 0 ≤ ∑ i, ‖x K i - mean (x K)‖ ^ 2 := sum_nonneg fun _ _ => by positivity
    positivity
  simp only [hm0] at htel
  simp only [hgF]
  linarith

theorem tendsto_of_sum_le {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) {c : ℝ}
    (h : ∀ K, ∑ k ∈ range K, u k ≤ c) : Tendsto u atTop (𝓝 0) :=
  (summable_of_sum_range_le hu h).tendsto_atTop_zero

theorem tendsto_of_sq {V : Type} [NormedAddCommGroup V] {u : ℕ → V}
    (h : Tendsto (fun k => ‖u k‖ ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := h.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

theorem exact_nodes (hn : 2 ≤ n) (h0 : ∀ k i j, 0 ≤ A k i j) (h1 : ∀ k i, ∑ j, A k i j = 1)
    (hB0 : 0 < B) (hη0 : 0 < η) (hη1 : η < 1) (hB : ∀ k i j, η ≤ window A k B i j)
    (hf : ∀ i, Differentiable ℝ (f i)) (hfb : ∀ i, BddBelow (Set.range (f i))) (hL0 : 0 < L)
    (hL : ∀ i x y, ‖gradient (f i) x - gradient (f i) y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ)
    (hγ1 : γ ≤ (1 - η) ^ 2 / (16 * n ^ 2 * (1 + 12 * n) * L))
    (hR : ∀ k, need n B η k ≤ R k) (i : Fin n) :
    Tendsto (fun k => dgd A f γ R x₀ k i - mean (dgd A f γ R x₀ k)) atTop (𝓝 0) ∧
    Tendsto (fun k => gradient (fun y => mean fun i => f i y) (dgd A f γ R x₀ k i)) atTop (𝓝 0) ∧
    ∀ y, MapClusterPt y atTop (fun k => dgd A f γ R x₀ k i) →
      gradient (fun y => mean fun i => f i y) y = 0 ∧
        (ConvexOn ℝ Set.univ (fun y => mean fun i => f i y) →
          ∀ z, (mean fun i => f i y) ≤ mean fun i => f i z) := by
  have hn0 : 0 < n := by omega
  have hG : ∀ i x, HasGradientAt (f i) (gradient (f i) x) x := fun i x => (hf i x).hasGradientAt
  have hgF : ∀ y, gradient (fun y => mean fun i => f i y) y = mean fun i => gradient (f i) y :=
    fun y => (mean_hasGradient hG y).gradient
  have hFL : ∀ x y, ‖gradient (fun y => mean fun i => f i y) x
      - gradient (fun y => mean fun i => f i y) y‖ ≤ L * ‖x - y‖ := by
    intro x y; rw [hgF, hgF]; exact mean_lip hn0 hL x y
  have hb := opt_bound (x₀ := x₀) hn h0 h1 hB0 hη0 hη1 hB hf hfb hL0 hL hγ hγ1 hR
  set x := dgd A f γ R x₀ with hx
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun y => mean fun i => f i y with hF
  set c := (mean fun i => f i x₀) - mean fun i => ⨅ y, f i y with hc
  have hu : 0 < γ⁻¹ := inv_pos.mpr hγ
  have hΔ0 : ∀ k, 0 ≤ ∑ i, ‖x k i - mean (x k)‖ ^ 2 := fun k => sum_nonneg fun _ _ => by positivity
  have t1 : Tendsto (fun k => ∑ i, ‖x k i - mean (x k)‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_sum_le hΔ0 (c := γ * c) fun K => ?_
    have h2 : 0 ≤ γ / 18 * ∑ k ∈ range K, ‖gradient F (mean (x k))‖ ^ 2 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    have h3 := mul_le_mul_of_nonneg_left (hb K) hγ.le
    have h4 : γ * (γ⁻¹ * ∑ k ∈ range K, ∑ i, ‖x k i - mean (x k)‖ ^ 2)
        = ∑ k ∈ range K, ∑ i, ‖x k i - mean (x k)‖ ^ 2 := by
      rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
    rw [mul_add, h4] at h3
    linarith [mul_nonneg hγ.le h2]
  have t2 : Tendsto (fun k => ‖gradient F (mean (x k))‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_sum_le (fun _ => by positivity) (c := 18 * γ⁻¹ * c) fun K => ?_
    have h2 : 0 ≤ γ⁻¹ * ∑ k ∈ range K, ∑ i, ‖x k i - mean (x k)‖ ^ 2 :=
      mul_nonneg hu.le (sum_nonneg fun k _ => hΔ0 k)
    have h3 := mul_le_mul_of_nonneg_left (hb K) (by positivity : 0 ≤ 18 * γ⁻¹)
    have h4 : 18 * γ⁻¹ * (γ / 18 * ∑ k ∈ range K, ‖gradient F (mean (x k))‖ ^ 2)
        = ∑ k ∈ range K, ‖gradient F (mean (x k))‖ ^ 2 := by field_simp
    rw [mul_add, h4] at h3
    linarith [mul_nonneg (by positivity : 0 ≤ 18 * γ⁻¹) h2]
  have s1 : Tendsto (fun k => x k i - mean (x k)) atTop (𝓝 0) := by
    apply tendsto_of_sq
    exact squeeze_zero (fun _ => by positivity) (fun k => single_le_sum
      (f := fun i => ‖x k i - mean (x k)‖ ^ 2) (fun _ _ => by positivity) (mem_univ i)) t1
  have s2 : Tendsto (fun k => gradient F (x k i)) atTop (𝓝 0) := by
    have h2 := tendsto_of_sq t2
    have h3 : Tendsto (fun k => gradient F (x k i) - gradient F (mean (x k))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => hFL _ _) ?_
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp s1).const_mul L
    simpa using h3.add h2
  refine ⟨s1, s2, fun y hy => ?_⟩
  have hcont : Continuous (gradient F) := by
    have : LipschitzWith ⟨L, hL0.le⟩ (gradient F) :=
      LipschitzWith.of_dist_le_mul fun x y => by rw [dist_eq_norm, dist_eq_norm]; exact hFL x y
    exact this.continuous
  have hgy : gradient F y = 0 := by
    have h2 : MapClusterPt (gradient F y) atTop fun k => gradient F (x k i) :=
      hy.continuousAt_comp (f := gradient F) hcont.continuousAt
    by_contra hne
    obtain ⟨U, V, hU, hV, hyU, h0V, hdisj⟩ := t2_separation hne
    have h3 := h2.frequently (hU.mem_nhds hyU)
    have h4 := s2.eventually (hV.mem_nhds h0V)
    obtain ⟨k, hk1, hk2⟩ := (h3.and_eventually h4).exists
    exact Set.disjoint_left.mp hdisj hk1 hk2
  refine ⟨hgy, fun hconv z => ?_⟩
  -- a stationary point of a convex function is a minimizer
  have hgrad := mean_hasGradient hG y
  rw [← hgF, hgy] at hgrad
  have h2 : HasFDerivAt F (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y := by
    have := hasGradientAt_iff_hasFDerivAt.mp hgrad
    simpa using this
  have h3 : HasDerivAt (fun t : ℝ => F (y + t • (z - y))) 0 0 := by
    have a1 : HasDerivAt (fun t : ℝ => y + t • (z - y)) (z - y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - y)).const_add y
    have a2 : HasFDerivAt F (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (y + (0 : ℝ) • (z - y)) := by
      rw [zero_smul, add_zero]; exact h2
    exact a2.comp_hasDerivAt (0 : ℝ) a1
  have h4 := h3.tendsto_slope_zero_right
  have h5 : (0 : ℝ) ≤ F z - F y := by
    refine le_of_tendsto h4 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have h6 := hconv.2 (Set.mem_univ y) (Set.mem_univ z) (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le
      (by ring)
    have h7 : (1 - t) • y + t • z = y + t • (z - y) := by module
    rw [h7] at h6
    simp only [smul_eq_mul] at h6
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  exact sub_nonneg.mp h5

theorem rounds_total (hn : 2 ≤ n) (hB0 : 0 < B) (hη0 : 0 < η) (hη1 : η < 1)
    (hR : ∀ k, R k = ⌈need n B η k⌉₊) {K : ℕ} (hK : 0 < K) : (∑ k ∈ range K, R k : ℝ) ≤
      K * max (Real.log K) (Real.log (3 * CA n η)) / Real.log (1 / rate B η) + K := by
  have hn0 : 0 < n := by omega
  have hl := log_rate_pos hB0 hη0 hη1
  have hCW := CW_pos hn0 hη1
  have hCA := CW_le_CA hn0 hη0 hη1
  have key : ∀ k ∈ range K, (R k : ℝ)
      ≤ max (Real.log K) (Real.log (3 * CA n η)) / Real.log (1 / rate B η) + 1 := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast mem_range.mp hk
    have h0 : 0 ≤ need n B η k :=
      (div_nonneg (Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])) hl.le).trans
        (le_max_right _ _)
    rw [hR]
    refine (Nat.ceil_lt_add_one h0).le.trans (add_le_add_left ?_ 1)
    refine max_le (max_le ?_ ?_) ?_
    · exact div_le_div_of_nonneg_right (le_max_right _ _) hl.le
    · refine div_le_div_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hl.le
      exact Real.log_le_log hCW (by linarith)
    · refine div_le_div_of_nonneg_right (le_trans ?_ (le_max_left _ _)) hl.le
      exact Real.log_le_log (by positivity) (by linarith)
  refine (sum_le_sum key).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

end Optimization

end PU

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24483_c2.main := by
  intro n hn
  refine ⟨fun τ Bt E A hτ hBt hN => PU.prop1 hn hτ hBt hN, ?_⟩
  intro A B η h0 h1 hB0 hη0 hη1 hB
  refine ⟨PU.thm1_mono hn h0 h1, PU.thm1 hn h0 h1 hB0 hη0 hη1 hB, fun d =>
    ⟨PU.pulm_bound hn h0 h1 hB0 hη0 hη1 hB, ?_⟩⟩
  intro f L γ x₀ R hf hfb hL0 hL hγ hγ1 hR
  refine ⟨fun K hK => ?_, fun hR' K hK => PU.rounds_total hn hB0 hη0 hη1 hR' hK,
    PU.exact_nodes hn h0 h1 hB0 hη0 hη1 hB hf hfb hL0 hL hγ hγ1 hR⟩
  have h2 := PU.opt_bound (x₀ := x₀) hn h0 h1 hB0 hη0 hη1 hB hf hfb hL0 hL hγ hγ1 hR K
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h3 : 0 ≤ γ⁻¹ * ∑ k ∈ Finset.range K, ∑ i, ‖OMA.S_arxiv_2512_24483_c2.dgd A f γ R x₀ k i
      - OMA.S_arxiv_2512_24483_c2.mean (OMA.S_arxiv_2512_24483_c2.dgd A f γ R x₀ k)‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hγ.le)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  rw [one_div_mul_eq_div, div_le_div_iff₀ hK' (by positivity)]
  have h4 := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right h3) h2)
    (by positivity : (0 : ℝ) ≤ 18 * K)
  simp only
  linarith
