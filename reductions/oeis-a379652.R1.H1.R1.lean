import OMAReductions.R_oeis_a379652_R1

-- Reduction oeis-a379652.R1.H1.R1 of step oeis-a379652.R1.H1
-- Credit: @GTXFerrari

/-!
# The two moments of the successful-trial products

Source https://oeis.org/A379652. The definitions of the orbit and
the results on prime selection and injectivity are imported from
@jarrettbranch's statement and @William7743's first reduction.

For the transition from p to q, let l be the number of trials and
d the cofactor left over when q is removed from the successful
candidate. Give that transition the factor d / 2^l. Write W(i)
for the product of all factors strictly before position i.

We prove the exact increment of p_i W(i), compare the summability
of the products with that of the prime reciprocals, and turn block
moments into counts of distinct selected primes. H1 asks only for
mass on some blocks. H2 measures concentration, restarting the
product at one within each block. Both estimates are open.
-/

namespace OMA.R_oeis_a379652_R1_H1_R1
open Finset Filter
open OMA.S_oeis_a379652
open OMA.R_oeis_a379652_R1

/-- A lower bound, up to a power of the block index, for the
total of the prefix products on arbitrarily late blocks. -/
def H1 : Prop :=
  let a := fun n => (terms n).getLast?.getD 2
  let j := fun n => sInf {t : ℕ | a (n+1) ∣ c (a n) t}
  let w := fun n => ((c (a n) (j n) / a (n+1) : ℕ) : ℝ) / 2^(j n+1)
  ∃ k : ℕ, ∀ B : ℕ, ∃ b : ℕ, B ≤ b ∧
    1 ≤ (b:ℝ)^k * ∑ i ∈ Ico (2^b) (2^(b+1)), ∏ m ∈ range i, w m

/-- A relative second moment estimate for local products on every
sufficiently late dyadic block. The first local product is one. -/
def H2 : Prop :=
  let a := fun n => (terms n).getLast?.getD 2
  let j := fun n => sInf {t : ℕ | a (n+1) ∣ c (a n) t}
  let w := fun n => ((c (a n) (j n) / a (n+1) : ℕ) : ℝ) / 2^(j n+1)
  ∃ r B : ℕ, ∀ b : ℕ, B ≤ b →
    let v := fun i => ∏ m ∈ Ico (2^b) i, w m
    (2:ℝ)^b * (∑ i ∈ Ico (2^b) (2^(b+1)), v i ^ 2) ≤
      (b:ℝ)^r * (∑ i ∈ Ico (2^b) (2^(b+1)), v i)^2

/-- The first candidate divisible by the next output really is
the selected trial. The prime was not in the old list. -/
lemma selected_trial (n : ℕ) :
  let a := fun n => (terms n).getLast?.getD 2
  let j := fun n => sInf {t : ℕ | a (n+1) ∣ c (a n) t}
  a (n+1) ∣ c (a n) (j n) ∧
    ∀ i, i < j n → ∀ q : ℕ, q.Prime → q ∣ c (a n) i → q ∈ terms n := by
  intro a j
  obtain ⟨_,fresh,t,div,before,_⟩ := next_spec (terms n) (row_prime n)
  have eq : a (n+1) = OMA.S_oeis_a379652.next (terms n) (a n) := (history n).2
  rw [← eq] at div
  have lo : j n ≤ t := Nat.sInf_le (s := {k : ℕ | a (n+1) ∣ c (a n) k}) div
  have hit : a (n+1) ∣ c (a n) (j n) :=
    Nat.sInf_mem (s := {k : ℕ | a (n+1) ∣ c (a n) k}) ⟨t,div⟩
  have exactTrial : j n = t := by
    refine le_antisymm lo (le_of_not_gt fun h => fresh ?_)
    rw [← eq]
    exact before _ h _ (row_prime _) hit
  exact ⟨hit,fun i hi => before i (by omega)⟩

/-- The exact successful-trial factor depends on the two
adjacent outputs and a bounded positive correction. -/
lemma factor_identity (n : ℕ) :
  let a := fun n => (terms n).getLast?.getD 2
  let j := fun n => sInf {t : ℕ | a (n+1) ∣ c (a n) t}
  let w := fun n => ((c (a n) (j n) / a (n+1) : ℕ) : ℝ) / 2^(j n+1)
  w n * (a (n+1) : ℝ) = a n + (1 - 1/(2:ℝ)^(j n+1)) := by
  intro a j w
  have hit : a (n+1) ∣ c (a n) (j n) := (selected_trial n).1
  have eq : c (a n) (j n) + 1 = 2^(j n+1)*(a n+1) := by
    unfold c
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have e : (c (a n) (j n) : ℝ) + 1 = (2:ℝ)^(j n+1)*((a n:ℝ)+1) := by exact_mod_cast eq
  unfold w
  rw [div_mul_eq_mul_div, ← Nat.cast_mul, Nat.div_mul_cancel hit]
  field_simp
  linarith

/- Copyright 2026 OpenAI. Apache-2.0.
The next two lemmas come from the Mse470527.PiExponent file. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mse-470527.R2.H1.R1.H2.R1.H2.R1.H1.lean#L16-L25 (via LTS Wiki)
theorem sum_range_two_pow_eq_dyadic (f : ℕ → ℝ) (k : ℕ) :
    ∑ q ∈ range (2 ^ k), f q =
      f 0 + ∑ j ∈ range k, ∑ q ∈ Ico (2 ^ j) (2 ^ (j + 1)), f q := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 2 ^ k ≤ 2 ^ (k + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
    rw [← sum_range_add_sum_Ico f hk, ih, sum_range_succ]
    rw [add_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mse-470527.R2.H1.R1.H2.R1.H2.R1.H1.lean#L27-L45 (via LTS Wiki)
theorem summable_of_dyadic_norm_blocks {f g : ℕ → ℝ}
    (hg : Summable g)
    (hblock : ∀ k, ∑ q ∈ Ico (2 ^ k) (2 ^ (k + 1)), ‖f q‖ ≤ g k) :
    Summable f := by
  have hg0 : ∀ k, 0 ≤ g k := fun k =>
    (sum_nonneg fun _ _ => norm_nonneg _).trans (hblock k)
  apply Summable.of_norm
  apply summable_of_sum_range_le (fun _ => norm_nonneg _) (c := ‖f 0‖ + ∑' k, g k)
  intro n
  calc
    ∑ q ∈ range n, ‖f q‖ ≤ ∑ q ∈ range (2 ^ n), ‖f q‖ :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_of_lt n.lt_two_pow_self))
        (fun _ _ _ => norm_nonneg _)
    _ = ‖f 0‖ + ∑ k ∈ range n, ∑ q ∈ Ico (2 ^ k) (2 ^ (k + 1)), ‖f q‖ :=
      sum_range_two_pow_eq_dyadic _ _
    _ ≤ ‖f 0‖ + ∑ k ∈ range n, g k :=
      add_le_add le_rfl (sum_le_sum fun k _ => hblock k)
    _ ≤ ‖f 0‖ + ∑' k, g k :=
      add_le_add le_rfl (hg.sum_le_tsum (range n) (fun k _ => hg0 k))

/-- If the visited range fails even the exponent-two lower bound,
its reciprocals are summable. The argument allows arbitrarily late
first appearances of primes below a given cutoff. -/
theorem sparse_summable
    (cap : ∃ M : ℕ, ∀ b : ℕ, M ≤ b → ∀ A : Finset ℕ,
      (∀ q ∈ A, q ≤ 2^b ∧ ∃ n, q ∈ terms n) → b^2 * A.card ≤ 2^b) :
    Summable (fun i => ((terms i).getLast?.getD 2 : ℝ)⁻¹) := by
  classical
  obtain ⟨M,hM⟩ := cap
  let seen := fun q : ℕ => ∃ n, q ∈ terms n
  let f := fun q : ℕ => if seen q then (q:ℝ)⁻¹ else 0
  let g (k : ℕ) := ∑ q ∈ Ico (2^k) (2^(k+1)), ‖f q‖
  let major := fun k : ℕ => 2 * (1 / ((k+1 : ℕ) : ℝ)^2)
  have conv : Summable major :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).mul_left 2
  have bound (k : ℕ) (hk : M ≤ k) : g k ≤ major k := by
    let A := (Ico (2^k) (2^(k+1))).filter seen
    have size : ((k+1:ℕ):ℝ)^2 * (A.card:ℝ) ≤ (2:ℝ)^(k+1) := by
      have hc := hM (k+1) (by omega) A (fun p hp =>
        ⟨(mem_Ico.mp (mem_filter.mp hp).1).2.le,(mem_filter.mp hp).2⟩)
      exact_mod_cast hc
    calc
      g k = ∑ q ∈ A, (q:ℝ)⁻¹ := by
        unfold g A f
        rw [sum_filter]
        refine sum_congr rfl fun q _ => ?_
        split <;> simp
      _ ≤ ∑ _q ∈ A, 1 / (2:ℝ)^k := by
        refine sum_le_sum fun q hq => ?_
        have h : (2:ℝ)^k ≤ (q:ℝ) := by
          exact_mod_cast (mem_Ico.mp (mem_filter.mp hq).1).1
        rw [← one_div]
        exact one_div_le_one_div_of_le (by positivity) h
      _ ≤ major k := by
        unfold major
        rw [sum_const,nsmul_eq_mul]
        rw [pow_succ (2:ℝ) k] at size
        field_simp
        nlinarith
  have abs : Summable f := by
    apply summable_of_dyadic_norm_blocks (g := fun k => if M ≤ k then major k else g k)
    · apply (summable_congr_atTop _).mpr conv
      filter_upwards [eventually_ge_atTop M] with k hk using if_pos hk
    intro k
    split
    · exact bound k (by assumption)
    exact le_rfl
  have pull := abs.comp_injective unique_rows
  refine (summable_congr ?_).mp pull
  intro i
  have mem : seen ((terms i).getLast?.getD 2) := ⟨i,in_history.mpr ⟨i,le_rfl,rfl⟩⟩
  exact if_pos mem

lemma summable_of_thin (thin : ¬ OMA.R_oeis_a379652_R1.H1) :
    Summable (fun i => ((terms i).getLast?.getD 2 : ℝ)⁻¹) := by
  unfold OMA.R_oeis_a379652_R1.H1 at thin
  push Not at thin
  exact sparse_summable (thin 2)

/-- The increment is between one half and one times the
current product. No density hypothesis is used. -/
theorem budget_step (n : ℕ) :
  let a := fun n => (terms n).getLast?.getD 2
  let j := fun n => sInf {t : ℕ | a (n+1) ∣ c (a n) t}
  let w := fun n => ((c (a n) (j n) / a (n+1) : ℕ) : ℝ) / 2^(j n+1)
  let W := fun i => ∏ m ∈ range i, w m
  W (n+1) * (a (n+1) : ℝ) - W n * (a n : ℝ) =
    W n * (1 - 1/(2:ℝ)^(j n+1)) := by
  intro a j w W
  have id : w n * (a (n+1) : ℝ) = a n + (1 - 1/(2:ℝ)^(j n+1)) := factor_identity n
  unfold W
  rw [prod_range_succ,mul_assoc,id]
  ring

lemma budget_bounds (n : ℕ) :
  let a := fun n => (terms n).getLast?.getD 2
  let j := fun n => sInf {t : ℕ | a (n+1) ∣ c (a n) t}
  let w := fun n => ((c (a n) (j n) / a (n+1) : ℕ) : ℝ) / 2^(j n+1)
  let W := fun i => ∏ m ∈ range i, w m
  W n / 2 ≤ W (n+1) * (a (n+1) : ℝ) - W n * (a n : ℝ) ∧
    W (n+1) * (a (n+1) : ℝ) - W n * (a n : ℝ) ≤ W n := by
  intro a j w W
  have id : W (n+1) * (a (n+1) : ℝ) - W n * (a n : ℝ) =
      W n * (1 - 1/(2:ℝ)^(j n+1)) := budget_step n
  rw [id]
  have pos : 0 ≤ W n := prod_nonneg (fun i _ => by unfold w; positivity)
  have two : (2:ℝ) ≤ 2^(j n+1) := le_self_pow₀ (by norm_num) (by omega)
  have h := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) two) pos
  have hi : 0 ≤ W n * (1/(2:ℝ)^(j n+1)) := by positivity
  constructor <;> linarith

/-- A uniform bound on the product times the current output in
terms of the sum of earlier reciprocals. -/
theorem budget_sandwich (n : ℕ) :
  let a := fun n => (terms n).getLast?.getD 2
  let j := fun n => sInf {t : ℕ | a (n+1) ∣ c (a n) t}
  let w := fun n => ((c (a n) (j n) / a (n+1) : ℕ) : ℝ) / 2^(j n+1)
  let W := fun i => ∏ m ∈ range i, w m
  2 ≤ W n * (a n : ℝ) ∧
    W n * (a n : ℝ) ≤ 2 * Real.exp (∑ i ∈ range n, (a i : ℝ)⁻¹) := by
  intro a j w W
  induction n with
  | zero =>
    have e : a 0 = 2 := rfl
    simp [e,W]
  | succ n ih =>
    have step : W n / 2 ≤ W (n+1) * (a (n+1) : ℝ) - W n * (a n : ℝ) ∧
        W (n+1) * (a (n+1) : ℝ) - W n * (a n : ℝ) ≤ W n := budget_bounds n
    have pos : 0 ≤ W n := prod_nonneg (fun i _ => by unfold w; positivity)
    have p : (0:ℝ) < a n := by exact_mod_cast (row_prime n).pos
    refine ⟨by linarith [ih.1,step.1],?_⟩
    rw [sum_range_succ,Real.exp_add,← mul_assoc]
    calc
      _ ≤ W n * a n + W n := by linarith [step.2]
      _ = W n * (a n : ℝ) * ((a n:ℝ)⁻¹ + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul ih.2 (Real.add_one_le_exp _) (by positivity) (by positivity)

theorem bounded_of_summable
    (conv : Summable (fun i => ((terms i).getLast?.getD 2 : ℝ)⁻¹)) :
  let a := fun n => (terms n).getLast?.getD 2
  let j := fun n => sInf {t : ℕ | a (n+1) ∣ c (a n) t}
  let w := fun n => ((c (a n) (j n) / a (n+1) : ℕ) : ℝ) / 2^(j n+1)
  let W := fun i => ∏ m ∈ range i, w m
  ∃ C : ℝ, ∀ n : ℕ, W n * (a n : ℝ) ≤ C := by
  intro a j w W
  refine ⟨2 * Real.exp (∑' i, (a i:ℝ)⁻¹), fun n => ?_⟩
  have bound : W n * (a n:ℝ) ≤ 2 * Real.exp (∑ i ∈ range n, (a i:ℝ)⁻¹) :=
    (budget_sandwich n).2
  exact bound.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (conv.sum_le_tsum _ fun i _ => by positivity)) (by norm_num))

/-- A test using the successful-trial factors alone for the
divergence of the reciprocals of the visited primes. -/
theorem product_summable_iff :
  let a := fun n => (terms n).getLast?.getD 2
  let j := fun n => sInf {t : ℕ | a (n+1) ∣ c (a n) t}
  let w := fun n => ((c (a n) (j n) / a (n+1) : ℕ) : ℝ) / 2^(j n+1)
  let W := fun i => ∏ m ∈ range i, w m
  Summable W ↔ Summable (fun n => (a n:ℝ)⁻¹) := by
  intro a j w W
  have p (i) : (0:ℝ) < a i := by exact_mod_cast (row_prime i).pos
  constructor
  · intro conv
    apply conv.of_nonneg_of_le (fun i => by positivity)
    intro i
    have e : 2 ≤ W i * (a i:ℝ) := (budget_sandwich i).1
    rw [← one_div,div_le_iff₀ (p i)]
    linarith
  intro conv
  obtain ⟨C,hC⟩ := bounded_of_summable conv
  apply (conv.mul_left C).of_nonneg_of_le (fun i => prod_nonneg (fun m _ => by unfold w; positivity))
  intro i
  rw [← div_eq_mul_inv,le_div_iff₀ (p i)]
  exact hC i

/-- The second-moment estimate survives a change of the initial
weight. Thus only local cofactors and delays matter for H2. -/
lemma restart (w : ℕ → ℝ) (b r : ℕ) :
    let v := fun i => ∏ m ∈ Ico (2^b) i, w m
    let W := fun i => ∏ m ∈ range i, w m
    let I := Ico (2^b) (2^(b+1))
    (2:ℝ)^b * (∑ i ∈ I, v i ^ 2) ≤ (b:ℝ)^r * (∑ i ∈ I, v i)^2 →
    (2:ℝ)^b * (∑ i ∈ I, W i ^ 2) ≤ (b:ℝ)^r * (∑ i ∈ I, W i)^2 := by
  intro v W I hyp
  have scale (i) (hi : i ∈ I) : W i = W (2^b) * v i :=
    (prod_range_mul_prod_Ico w (mem_Ico.mp hi).1).symm
  have lin : (∑ i ∈ I, W i) = W (2^b) * ∑ i ∈ I, v i := by
    rw [mul_sum]
    exact sum_congr rfl scale
  have quad : (∑ i ∈ I, W i ^ 2) = W (2^b)^2 * ∑ i ∈ I, v i ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl (fun i hi => by rw [scale i hi,mul_pow])
  rw [lin,quad,mul_pow,mul_left_comm,mul_left_comm ((b:ℝ)^r)]
  exact mul_le_mul_of_nonneg_left hyp (sq_nonneg _)

/-- A deterministic finite-block second-moment estimate. At least
2^b / (4 b^r) entries carry half the mean weight or more. -/
theorem heavy_subfamily (F : Finset ℕ) (W : ℕ → ℝ) {b r : ℕ}
    (size : F.card = 2^b)
    (first : 0 < ∑ i ∈ F, W i)
    (second : (2:ℝ)^b * (∑ i ∈ F, W i ^ 2) ≤ (b:ℝ)^r * (∑ i ∈ F, W i)^2) :
    ∃ I : Finset ℕ, I ⊆ F ∧ 2^b ≤ 4 * b^r * I.card ∧
      ∀ i ∈ I, (∑ m ∈ F, W m) ≤ 2 * (2:ℝ)^b * W i := by
  let S := ∑ i ∈ F, W i
  let N : ℝ := 2^b
  have npos : 0 < N := by unfold N; positivity
  have spos : 0 < S := first
  let good := fun i => S ≤ 2*N*W i
  let I := F.filter good
  let J := F.filter (fun i => ¬good i)
  have split : (∑ i ∈ I, W i) + (∑ i ∈ J, W i) = S :=
    sum_filter_add_sum_filter_not F good W
  have jcard : (J.card:ℝ) ≤ N := by
    unfold N
    exact_mod_cast (card_filter_le _ _).trans_eq size
  have small : 2 * (∑ i ∈ J, W i) ≤ S := by
    apply le_of_mul_le_mul_left _ npos
    calc
      _ = ∑ i ∈ J, 2*N*W i := by rw [← mul_sum]; ring
      _ ≤ ∑ _i ∈ J, S := sum_le_sum fun i hi => (not_le.mp (mem_filter.mp hi).2).le
      _ ≤ N*S := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right jcard spos.le
  have large : S ≤ 2 * ∑ i ∈ I, W i := by linarith
  have cs : (∑ i ∈ I, W i)^2 ≤ (I.card:ℝ) * ∑ i ∈ I, W i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) W
  have subset : I ⊆ F := filter_subset _ _
  have sq : (∑ i ∈ I, W i ^ 2) ≤ ∑ i ∈ F, W i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => sq_nonneg _)
  have count : N ≤ 4*(b:ℝ)^r*I.card := by
    apply le_of_mul_le_mul_right _ (pow_pos spos 2)
    calc
      N*S^2 ≤ N*(2 * ∑ i ∈ I, W i)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ spos.le large _) npos.le
      _ = 4*N*(∑ i ∈ I, W i)^2 := by ring
      _ ≤ 4*N*((I.card:ℝ)*∑ i ∈ F, W i ^ 2) := mul_le_mul_of_nonneg_left
        (cs.trans (mul_le_mul_of_nonneg_left sq (by positivity))) (by positivity)
      _ = 4*I.card*(N*∑ i ∈ F, W i ^ 2) := by ring
      _ ≤ 4*I.card*((b:ℝ)^r*S^2) := mul_le_mul_of_nonneg_left second (by positivity)
      _ = _ := by ring
  refine ⟨I,subset,?_,?_⟩
  · unfold N at count
    exact_mod_cast count
  exact fun _ hi => (mem_filter.mp hi).2

/-- A late record block controls every preceding block. Its index
can be much smaller than the end of the search interval. -/
lemma record_mass (S : ℕ → ℝ) (nn : ∀ i, 0 ≤ S i) {k : ℕ}
    (often : ∀ B : ℕ, ∃ b : ℕ, B ≤ b ∧ 1 ≤ (b:ℝ)^k * S b) (M : ℕ) :
    ∃ b : ℕ, M ≤ b ∧ 1 ≤ (b:ℝ)^(k+1) * S b ∧
      ∀ i, i ≤ b → S i ≤ (b:ℝ)^(k+1) * S b := by
  let Q := fun i : ℕ => (↑(max i 1):ℝ)^(k+1) * S i
  have small (i) : S i ≤ Q i := by
    have h : 1 ≤ (↑(max i 1):ℝ) := by exact_mod_cast le_max_right i 1
    exact le_mul_of_one_le_left (nn i) (one_le_pow₀ h)
  obtain ⟨t,_,top⟩ := exists_max_image (range (M+1)) Q (nonempty_range_iff.mpr (by omega))
  obtain ⟨L,hL⟩ := exists_nat_gt (Q t)
  obtain ⟨u,hu,high⟩ := often (L+1)
  have big : (u:ℝ) ≤ Q u := by
    unfold Q
    rw [max_eq_left (show 1 ≤ u by omega),pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℝ) u)]
  obtain ⟨b,hb,recmax⟩ := exists_max_image (range (u+1)) Q (nonempty_range_iff.mpr (by omega))
  have hit : (u:ℝ) ≤ Q b := big.trans (recmax u (mem_range.mpr (by omega)))
  have late : M < b := by
    by_contra! e
    have f := hit.trans (top b (mem_range.mpr (by omega)))
    exact (not_lt_of_ge f) (hL.trans_le (by exact_mod_cast show L ≤ u by omega))
  have eq : Q b = (b:ℝ)^(k+1) * S b := by
    unfold Q
    rw [max_eq_left (show 1 ≤ b by omega)]
  refine ⟨b,late.le,?_,?_⟩
  · rw [← eq]
    exact le_trans (by exact_mod_cast show 1 ≤ u by omega) hit
  intro i hi
  rw [← eq]
  exact (small i).trans (recmax i (mem_range.mpr (hi.trans_lt (mem_range.mp hb))))

lemma budget_prefix (n : ℕ) :
  let a := fun n => (terms n).getLast?.getD 2
  let j := fun n => sInf {t : ℕ | a (n+1) ∣ c (a n) t}
  let w := fun n => ((c (a n) (j n) / a (n+1) : ℕ) : ℝ) / 2^(j n+1)
  let W := fun i => ∏ m ∈ range i, w m
  W n * (a n : ℝ) ≤ 2 + ∑ i ∈ range n, W i := by
  intro a j w W
  induction n with
  | zero =>
    have e : a 0 = 2 := rfl
    simp [e,W]
  | succ n ih =>
    have h : W (n+1) * (a (n+1) : ℝ) - W n * (a n : ℝ) ≤ W n :=
      (budget_bounds n).2
    rw [sum_range_succ]
    linarith

/-- On a record block the cumulative budget is paid for by
the mass on the block itself. -/
lemma within_record (W : ℕ → ℝ) (nn : ∀ i, 0 ≤ W i) (base : W 0 = 1)
    {b k : ℕ} (hb : 4 ≤ b) :
    let S := fun j : ℕ => ∑ i ∈ Ico (2^j) (2^(j+1)), W i
    1 ≤ (b:ℝ)^(k+1)*S b →
    (∀ j, j ≤ b → S j ≤ (b:ℝ)^(k+1)*S b) →
    ∀ n ∈ Ico (2^b) (2^(b+1)),
      2 + (∑ i ∈ range n, W i) ≤ 2 * (b:ℝ)^(k+2) * S b := by
  intro S full high n hn
  let Q := (b:ℝ)^(k+1)*S b
  have prior : (∑ j ∈ range (b+1), S j) ≤ ((b:ℝ)+1)*Q := by
    simpa only [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
      sum_le_card_nsmul (range (b+1)) S Q (fun j hj => high j (Nat.le_of_lt_succ (mem_range.mp hj)))
  have hb' : (4:ℝ) ≤ b := by exact_mod_cast hb
  have slack : 3 ≤ ((b:ℝ)-1)*Q := le_trans (by linarith : (3:ℝ) ≤ b-1)
    (le_mul_of_one_le_right (by linarith) full)
  calc
    _ ≤ 2 + ∑ i ∈ range (2^(b+1)), W i := add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg (range_mono (mem_Ico.mp hn).2.le) (fun i _ _ => nn i))
    _ = 3 + ∑ j ∈ range (b+1), S j := by
      rw [sum_range_two_pow_eq_dyadic,base]
      unfold S
      ring
    _ ≤ 2 * b * Q := by linarith
    _ = _ := by unfold Q; ring

/-- The two estimates give a time bound in addition to the desired
range count. The primes in this conclusion all occur between
positions 2^b and 2^(b+1)-1, numbering the initial 2 at position zero. -/
theorem timely (mass : H1) (spread : H2) :
    let a := fun n => (terms n).getLast?.getD 2
    ∃ k r : ℕ, ∀ M : ℕ, ∃ b : ℕ, M ≤ b ∧
      ∃ I : Finset ℕ, I ⊆ Ico (2^b) (2^(b+1)) ∧
        2^b ≤ 4 * b^r * I.card ∧ (∀ i ∈ I, a i ≤ 4 * 2^b * b^(k+2)) := by
  intro a
  let j := fun n => sInf {t : ℕ | a (n+1) ∣ c (a n) t}
  let w := fun n => ((c (a n) (j n) / a (n+1) : ℕ) : ℝ) / 2^(j n+1)
  let W := fun i => ∏ m ∈ range i, w m
  let S := fun b : ℕ => ∑ i ∈ Ico (2^b) (2^(b+1)), W i
  have nn (i) : 0 ≤ W i := prod_nonneg fun j _ => by unfold w; positivity
  have sn (b) : 0 ≤ S b := sum_nonneg fun i _ => nn i
  obtain ⟨k,hk⟩ := mass
  obtain ⟨r,B,hr⟩ := spread
  refine ⟨k,r,fun M => ?_⟩
  obtain ⟨b,late,full,record⟩ := record_mass S sn (k := k) hk (M+B+4)
  have spos : 0 < S b :=
    pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one full) (by positivity)
  have local2 := restart w b r (hr b (by omega))
  have size : (Ico (2^b) (2^(b+1)) : Finset ℕ).card = 2^b := by
    rw [Nat.card_Ico,pow_succ]
    omega
  obtain ⟨I,sub,many,heavy⟩ := heavy_subfamily _ W (r := r) size spos local2
  refine ⟨b,by omega,I,sub,many,?_⟩
  intro i hi
  have hb : W i * (a i:ℝ) ≤ 2 + ∑ t ∈ range i, W t := budget_prefix i
  have ub : W i * (a i:ℝ) ≤ 2 * (b:ℝ)^(k+2) * S b := hb.trans
    (within_record W nn (by simp [W]) (k := k) (by omega : 4 ≤ b)
      full record i (sub hi))
  have lo : S b ≤ 2 * (2:ℝ)^b * W i := heavy i hi
  have pos : 0 < W i := pos_of_mul_pos_right (spos.trans_le lo) (by positivity)
  have bound : (a i:ℝ) ≤ 4 * (2:ℝ)^b * (b:ℝ)^(k+2) := by
    apply le_of_mul_le_mul_left _ pos
    calc
      _ ≤ 2 * (b:ℝ)^(k+2) * S b := ub
      _ ≤ 2 * (b:ℝ)^(k+2) * (2 * (2:ℝ)^b * W i) :=
        mul_le_mul_of_nonneg_left lo (by positivity)
      _ = _ := by ring
  exact_mod_cast bound

/-- Absorb a polynomial enlargement of a size cutoff into a new
dyadic level. The exponent increases by only one beyond the two
polynomial losses. -/
lemma calibrate {b u r D K m : ℕ} (big : 2 * D * K < b)
    (pd : 0 < D) (many : 2^b ≤ K * b^r * m) :
    ∃ t : ℕ, b ≤ t ∧ D * 2^b * b^u ≤ 2^t ∧ 2^t < t^(u+r+1)*m := by
  let X := D * 2^b * b^u
  have bpos : 0 < b := by omega
  have xpos : 0 < X := by unfold X; positivity
  have lower : 2^b ≤ X := (Nat.le_mul_of_pos_left _ pd).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  let t := Nat.log 2 X + 1
  have tb : b ≤ t := le_trans (Nat.le_log_of_pow_le (by decide) lower) (Nat.le_succ _)
  have pm : 0 < m := by
    by_contra! h
    rw [show m=0 by omega,mul_zero] at many
    exact (Nat.two_pow_pos b).not_ge many
  refine ⟨t,tb,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le,?_⟩
  calc
    2^t ≤ 2*X := by
      unfold t
      rw [pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ xpos.ne')
    _ ≤ 2*(D * (K*b^r*m) * b^u) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ many))
    _ = (2*D*K)*(b^(u+r)*m) := by rw [pow_add]; ring
    _ < b*(b^(u+r)*m) := Nat.mul_lt_mul_of_pos_right big (by positivity)
    _ = b^(u+r+1)*m := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left tb _)

lemma from_windows (D u K r : ℕ) (pos : 0 < D)
    (often : ∀ M : ℕ, ∃ b : ℕ, M ≤ b ∧ ∃ I : Finset ℕ,
      2^b ≤ K * b^r * I.card ∧
      ∀ i ∈ I, (terms i).getLast?.getD 2 ≤ D * 2^b * b^u) :
    OMA.R_oeis_a379652_R1.H1 := by
  let a := fun n => (terms n).getLast?.getD 2
  refine ⟨u+r+1,fun M => ?_⟩
  obtain ⟨b,hb,I,many,small⟩ := often (M+2*D*K+1)
  obtain ⟨t,late,fits,room⟩ := calibrate (u := u) (by omega : 2*D*K < b) pos many
  refine ⟨t,by omega,I.image a,?_,?_⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact ⟨(small i hi).trans fits,i,in_history.mpr ⟨i,le_rfl,rfl⟩⟩
  rw [card_image_of_injective _ (show Function.Injective a from unique_rows)]
  exact room

/-- Exact reformulation, without either moment hypothesis. One
may count products above a threshold in place of primes below a
cutoff, with an existential power of the logarithm on both sides. -/
theorem level_iff :
  let a := fun n => (terms n).getLast?.getD 2
  let j := fun n => sInf {t : ℕ | a (n+1) ∣ c (a n) t}
  let w := fun n => ((c (a n) (j n) / a (n+1) : ℕ) : ℝ) / 2^(j n+1)
  let W := fun i => ∏ m ∈ range i, w m
  OMA.R_oeis_a379652_R1.H1 ↔
    ∃ k : ℕ, ∀ M : ℕ, ∃ b : ℕ, M ≤ b ∧ ∃ I : Finset ℕ,
      (∀ i ∈ I, 1 ≤ (2:ℝ)^b * W i) ∧ 2^b < b^k * I.card := by
  intro a j w W
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,fun M => ?_⟩
    obtain ⟨b,late,A,hit,many⟩ := hk M
    let idx := fun p => sInf {i : ℕ | a i = p}
    have eq (p) (hp : p ∈ A) : a (idx p) = p := by
      obtain ⟨n,h⟩ := (hit p hp).2
      obtain ⟨i,_,e⟩ := in_history.mp h
      exact Nat.sInf_mem (s := {m : ℕ | a m = p}) ⟨i,e⟩
    have inj : Set.InjOn idx (↑A : Set ℕ) := by
      intro p hp q hq e
      exact (eq p hp).symm.trans ((congrArg a e).trans (eq q hq))
    refine ⟨b,late,A.image idx,?_,by rwa [card_image_of_injOn inj]⟩
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have e : 2 ≤ W (idx p) * (a (idx p):ℝ) := (budget_sandwich _).1
    rw [eq p hp,mul_comm] at e
    have small : (p:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast (hit p hp).1
    have nn : 0 ≤ W (idx p) := prod_nonneg fun m _ => by unfold w; positivity
    exact le_trans (by norm_num : (1:ℝ) ≤ 2) (e.trans (mul_le_mul_of_nonneg_right small nn))
  rintro ⟨k,hk⟩
  by_contra thin
  obtain ⟨C,hC⟩ := bounded_of_summable (summable_of_thin thin)
  obtain ⟨D,hD⟩ := exists_nat_gt C
  apply thin
  refine from_windows (D+1) 0 1 k (by omega) (fun M => ?_)
  obtain ⟨b,late,I,hit,many⟩ := hk M
  refine ⟨b,late,I,by simpa using many.le,?_⟩
  intro i hi
  have prod : W i * (a i:ℝ) ≤ (↑(D+1:ℕ):ℝ) :=
    le_trans (hC i) (hD.le.trans (by exact_mod_cast (Nat.le_succ D)))
  have small : (a i:ℝ) ≤ (↑(D+1:ℕ):ℝ) * (2:ℝ)^b := by
    calc
      _ ≤ ((2:ℝ)^b * W i) * a i := le_mul_of_one_le_left (by positivity) (hit i hi)
      _ = W i * a i * (2:ℝ)^b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right prod (by positivity)
  rw [pow_zero,mul_one]
  exact_mod_cast small

theorem main : H1 → H2 → OMA.R_oeis_a379652_R1.H1 := by
  intro mass spread
  obtain ⟨k,r,good⟩ := timely mass spread
  refine from_windows 4 (k+2) 4 r (by decide) (fun M => ?_)
  obtain ⟨b,late,I,_,many,small⟩ := good M
  exact ⟨b,late,I,many,small⟩

end OMA.R_oeis_a379652_R1_H1_R1
