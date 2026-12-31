import OMAReductions.R_Erdos86_erdos_86_R2

-- Reduction Erdos86.erdos_86.R2.H2.R3 of step Erdos86.erdos_86.R2.H2
-- Credit: @kumagi

/-!
# Hall deficits in tournaments indexed by the cube

For each coordinate square select an axis on which at least one of the two
parallel edges is absent. Record i beating j at all four corners when i
is selected. For each i this defines a graph of allowed j-flips. The
vertices carrying an i-edge have all their allowed neighbours among the
vertices missing an i-edge.

We bound the total neighbourhood deficit by a low-score term and the
variation of tournament scores along allowed flips. Thus only highly
oscillatory systems need an expansion estimate. The latter remains open.
-/

namespace OMA.R_Erdos86_erdos_86_R2_H2_R3

open Finset Filter SimpleGraph OMA.R_Erdos86_erdos_86_R2
open scoped Classical

/-- A deterministic bound for all thresholds t. -/
def H1 : Prop :=
  ∀ (n : ℕ) (t : ℝ), 0 < t → ∀ (W : (Fin n → Bool) → Fin n → Fin n → Prop)
      (a b : (Fin n → Bool) → Fin n → ℝ),
      (∀ x i, ¬ W x i i) →
      (∀ x i j, i ≠ j → (W x i j ↔ ¬ W x j i)) →
      (∀ x i j, W (Function.update x j (!x j)) i j ↔ W x i j) →
      (∀ x i, 0 ≤ a x i ∧ a x i ≤ 1 ∧ 0 ≤ b x i ∧ b x i ≤ 1) →
      (∀ x i j, W x i j → a x i ≤ b (Function.update x j (!x j)) i) →
      let d := fun x i => ∑ j, if W x i j then (1:ℝ) else 0
      let V := ∑ x, ∑ i, ∑ j, if W x i j then
        |d x i - d (Function.update x j (!x j)) i| else 0
      t^2 * ((∑ x, ∑ i, (a x i - b x i)) - (2*t+1)*2^n) ≤ V

/-- The remaining expansion question. The weights can be indicators of
sets and their neighbourhoods. The extra flip condition makes the
comparison between i and j constant on its square. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ (W : (Fin n → Bool) → Fin n → Fin n → Prop)
      (a b : (Fin n → Bool) → Fin n → ℝ),
      (∀ x i, ¬ W x i i) →
      (∀ x i j, i ≠ j → (W x i j ↔ ¬ W x j i)) →
      (∀ x i j, W (Function.update x j (!x j)) i j ↔ W x i j) →
      (∀ x i, 0 ≤ a x i ∧ a x i ≤ 1 ∧ 0 ≤ b x i ∧ b x i ≤ 1) →
      (∀ x i j, W x i j → a x i ≤ b (Function.update x j (!x j)) i) →
      let d := fun x i => ∑ j, if W x i j then (1:ℝ) else 0
      let V := ∑ x, ∑ i, ∑ j, if W x i j then
        |d x i - d (Function.update x j (!x j)) i| else 0
      (∀ x i j, W (Function.update x i (!x i)) i j ↔ W x i j) →
      ε^3 * (n:ℝ)^3 * 2^n ≤ 16 * V →
      (∑ x, ∑ i, (a x i - b x i)) ≤ ε * n * 2^n

/-- Few vertices of a tournament can have outdegree below t. -/
theorem low {n : ℕ} (W : Fin n → Fin n → Prop)
    (diag : ∀ i, ¬ W i i) (tour : ∀ i j, i ≠ j → (W i j ↔ ¬ W j i))
    (t : ℝ) (ht : 0 < t) :
    let d := fun i => ∑ j, if W i j then (1:ℝ) else 0
    (∑ i, if d i < t then (1:ℝ) else 0) ≤ 2*t+1 := by
  intro d
  let L := univ.filter fun i => d i < t
  let w := fun i j => if W i j then (1:ℝ) else 0
  have row (i) (hi : i ∈ L) : ∑ j ∈ L, w i j ≤ t := by
    refine le_trans ?_ (mem_filter.mp hi).2.le
    exact sum_le_sum_of_subset_of_nonneg (subset_univ L)
      (fun j _ _ => by unfold w; split <;> simp)
  have both (i j) : w i j + w j i = 1 - (if j = i then (1:ℝ) else 0) := by
    by_cases h : i = j
    · subst j; simp [w, diag]
    by_cases g : W j i <;> simp [w, tour i j h, g, Ne.symm h]
  have eq : 2 * (∑ i ∈ L, ∑ j ∈ L, w i j) = L.card * ((L.card : ℝ)-1) := by
    rw [two_mul]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib, both, sum_sub_distrib, sum_ite_eq']
    simp [sum_const, nsmul_eq_mul, mul_sub]
  have le := sum_le_sum row
  rw [sum_const, nsmul_eq_mul] at le
  rw [sum_boole]
  change (L.card : ℝ) ≤ _
  nlinarith

/-- Truncated reciprocal edge weights have variation at most that of
the scores themselves. -/
theorem reciprocal (t x y : ℝ) (ht : 0 < t) :
    t^2 / max t x - t^2 / max t y ≤ |x-y| := by
  have px : 0 < max t x := ht.trans_le (le_max_left _ _)
  have py : 0 < max t y := ht.trans_le (le_max_left _ _)
  rw [div_sub_div _ _ px.ne' py.ne', div_le_iff₀ (by positivity)]
  have step : max t y - max t x ≤ |x-y| := by
    have := neg_le_abs (x-y)
    rcases max_choice t x with h | h <;> rcases max_choice t y with g | g <;>
      linarith [le_max_left t x, le_max_right t x, abs_nonneg (x-y)]
  have mul : t^2 ≤ max t x * max t y := by
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) ht.le px.le
  nlinarith only [mul_le_mul_of_nonneg_right mul (abs_nonneg (x-y)),
    mul_le_mul_of_nonneg_left step (sq_nonneg t)]

theorem deficit : H1 := by
  intro n t ht W a b diag tour inv box cover d V
  let F := fun (x : Fin n → Bool) i => Function.update x i (!x i)
  let f := fun x i => t^2 / max t (d x i)
  let g := fun x i j => if W x i j then f x i * b x i else 0
  let err := fun x i j => if W x i j then |d x i - d (F x j) i| else 0
  have fp (x i) : 0 ≤ f x i := div_nonneg (sq_nonneg _) (ht.le.trans (le_max_left _ _))
  have edge (x i j) :
      (if W x i j then (1:ℝ) else 0) * (f x i * (a x i - b x i)) ≤
      g (F x j) i j - g x i j + err x i j := by
    have flip : W (F x j) i j ↔ W x i j := inv x i j
    by_cases hw : W x i j
    · simp only [g, err, if_pos hw, if_pos (flip.mpr hw), one_mul]
      have diff : f x i - f (F x j) i ≤ |d x i - d (F x j) i| := reciprocal _ _ _ ht
      have u := (box (F x j) i).2.2
      have le := mul_le_mul_of_nonneg_left (cover x i j hw) (fp x i)
      have le' := mul_le_mul_of_nonneg_right diff u.1
      have le'' := mul_le_mul_of_nonneg_left u.2 (abs_nonneg (d x i - d (F x j) i))
      linarith
    · simp [g, err, flip, hw]
  have vertex (x i) :
      t^2 * (a x i - b x i) ≤ t^2 * (if d x i < t then (1:ℝ) else 0) +
        ∑ j, (g (F x j) i j - g x i j + err x i j) := by
    have h := sum_le_sum (s := univ) fun j _ => edge x i j
    rw [← sum_mul] at h
    change d x i * (f x i * (a x i - b x i)) ≤ _ at h
    apply le_trans _ (add_le_add_right h _)
    have hd : 0 ≤ d x i := sum_nonneg fun j _ => by split <;> simp
    have hb : a x i - b x i ≤ 1 := by linarith [(box x i).2.1, (box x i).2.2.1]
    unfold f
    split
    · rename_i hi
      rw [max_eq_left hi.le, show t^2 / t = t by field_simp, mul_one]
      nlinarith only [mul_nonneg hd ht.le,
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hi.le) ht.le) (sub_nonneg.mpr hb)]
    · rename_i hi
      rw [max_eq_right (le_of_not_gt hi), ← mul_assoc (d x i),
        mul_div_cancel₀ _ (ht.trans_le (le_of_not_gt hi)).ne', mul_zero, zero_add]
  have row (x) : t^2 * (∑ i, (a x i - b x i)) ≤ t^2 * (2*t+1) +
      ∑ i, ∑ j, (g (F x j) i j - g x i j + err x i j) := by
    have h := sum_le_sum (s := univ) fun i _ => vertex x i
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at h
    exact h.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (low (W x) (diag x) (tour x) t ht) (sq_nonneg t)) _)
  have telescope :
      (∑ x, ∑ i, ∑ j, g (F x j) i j) = ∑ x, ∑ i, ∑ j, g x i j := by
    rw [sum_comm, sum_comm (f := fun x i => ∑ j, g x i j)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm, sum_comm (f := fun x j => g x i j)]
    exact sum_congr rfl fun j _ => sum_flip j (fun x => g x i j)
  have total := sum_le_sum (s := univ) fun x _ => row x
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, telescope,
    sub_self, zero_add, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at total
  change t^2 * (_ - _) ≤ ∑ x, ∑ i, ∑ j, err x i j
  simp only [sum_sub_distrib]
  linarith

/-- W is chosen by inspecting both pairs of parallel edges. Ties are
settled by coordinate order, independently of the corner of the square. -/
theorem orient {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (sub : H ≤ hypercube n)
    (free : ¬ cycleGraph 4 ⊑ H) :
    ∃ (W : (Fin n → Bool) → Fin n → Fin n → Prop) (a b : (Fin n → Bool) → Fin n → ℝ),
      (∀ x i, ¬ W x i i) ∧
      (∀ x i j, i ≠ j → (W x i j ↔ ¬ W x j i)) ∧
      (∀ x i j, W (Function.update x j (!x j)) i j ↔ W x i j) ∧
      (∀ x i, 0 ≤ a x i ∧ a x i ≤ 1 ∧ 0 ≤ b x i ∧ b x i ≤ 1) ∧
      (∀ x i j, W x i j → a x i ≤ b (Function.update x j (!x j)) i) ∧
      (∀ x i j, W (Function.update x i (!x i)) i j ↔ W x i j) ∧
      (∑ x, ∑ i, (a x i - b x i)) = 4 * (H.edgeSet.ncard : ℝ) - (n:ℝ)*2^n := by
  let F := fun (x : Fin n → Bool) i => Function.update x i (!x i)
  let E := fun x i => H.Adj x (F x i)
  let ok := fun x i j => ¬ (E x i ∧ E (F x j) i)
  have stable (x i) : E (F x i) i ↔ E x i := by
    unfold E F
    rw [flip_invol]
    exact H.adj_comm _ _
  have cross (x i j) : ok (F x j) i j ↔ ok x i j := by
    unfold ok F
    rw [flip_invol, and_comm]
  have along (x i j) (ne : i ≠ j) : ok (F x i) i j ↔ ok x i j := by
    have eq : F (F x i) j = F (F x j) i := flip_comm x ne
    unfold ok
    rw [eq, stable, stable]
  have one (x i j) (ne : i ≠ j) : ok x i j ∨ ok x j i := by
    by_contra! h
    obtain ⟨⟨a,b⟩, c,d⟩ := show (E x i ∧ E (F x j) i) ∧ E x j ∧ E (F x i) j from
      h
    have eq : F (F x i) j = F (F x j) i := flip_comm x ne
    have b' : H.Adj (F x j) (F (F x i) j) := by rw [eq]; exact b
    exact no_square_of_c4_free H free x ne ⟨a, d, b'.symm, c.symm⟩
  let W := fun x i j => i ≠ j ∧ ok x i j ∧ (¬ ok x j i ∨ i < j)
  let a := fun x i => if E x i then (1:ℝ) else 0
  refine ⟨W, a, fun x i => 1 - a x i, fun _ _ h => h.1 rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x i j ne
    have h := one x i j ne
    unfold W
    rcases lt_or_gt_of_ne ne with l | l
    · simp only [l, not_lt_of_ge l.le]
      tauto
    · simp only [l, not_lt_of_ge l.le]
      tauto
  · intro x i j
    by_cases h : i = j
    · simp [W, h]
    change W (F x j) i j ↔ _
    unfold W
    rw [cross, along x j i (Ne.symm h)]
  · intro x i
    by_cases h : E x i <;> norm_num [a,h]
  · intro x i j hw
    change a x i ≤ 1 - a (F x j) i
    by_cases h : E x i
    · have hh : ¬ E (F x j) i := fun e => hw.2.1 ⟨h, e⟩
      simp [a,h,hh]
    · unfold a
      rw [if_neg h]
      split <;> norm_num
  · intro x i j
    by_cases h : i = j
    · simp [W, h]
    change W (F x i) i j ↔ _
    unfold W
    rw [along x i j h, cross]
  · have mass : ∑ x, ∑ i, a x i = 2 * (H.edgeSet.ncard : ℝ) := by
      have row (x) : (∑ i, a x i) = (H.degree x : ℝ) := by
        rw [degree_eq_card_flip H sub]
        exact sum_boole (E x) univ
      simp_rw [row]
      exact_mod_cast sum_degree_eq_twice_ncard H
    simp only [sum_sub_distrib, mass, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-- H2 alone suffices after the unconditional estimate. The argument
works without the ancillary moment assumptions in the parent. -/
theorem global_bound (small : H1) (large : H2) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      (1/2 + ε) * n * 2^(n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H := by
  obtain ⟨N, hn⟩ := exists_nat_gt (2 / ε)
  filter_upwards [large ε he, eventually_ge_atTop N, eventually_ge_atTop 1] with n next ge pos
  intro H sub density
  by_contra free
  have en : 2 < ε * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (hn.trans_le (by exact_mod_cast ge))
  obtain ⟨W, a, b, diag, tour, inv, box, cover, along, mass⟩ := orient H sub free
  let t := ε * n / 4
  have ht : 0 < t := by unfold t; linarith
  have bd := small n t ht W a b diag tour inv box cover
  have step := next W a b diag tour inv box cover along
  let D := ∑ x, ∑ i, (a x i - b x i)
  have lower : 2 * ε * n * 2^n ≤ D := by
    have eq : (2:ℝ)^n = 2^(n-1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel pos]
    unfold D
    rw [mass, eq]
    linarith only [density]
  have grow : ε * n * 2^n ≤ D - (2*t + 1) * 2^n := by
    have aux : 2*t + 1 ≤ ε * n := by unfold t; linarith
    linarith only [lower, mul_le_mul_of_nonneg_right aux (show (0:ℝ) ≤ 2^n by positivity)]
  have high : D ≤ ε * n * 2^n := by
    apply step
    calc
      ε ^ 3 * (n:ℝ) ^ 3 * 2 ^ n = 16 * (t^2 * (ε * n * 2^n)) := by unfold t; ring
      _ ≤ 16 * _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left grow (sq_nonneg t)).trans bd) (by norm_num)
  have pos' : 0 < ε * n * 2^n := by positivity
  linarith only [high, lower, pos']

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R2.H2 := by
  intro small large ε he _
  filter_upwards [global_bound small large ε he] with n hn
  intro H sub dbar V P f2 E0 E2o h _ _ _ _
  exact hn H sub h

end OMA.R_Erdos86_erdos_86_R2_H2_R3
