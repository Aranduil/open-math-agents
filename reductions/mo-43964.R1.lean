import OMAStatements.S_mo_43964

/-!
Følner balls, approximate recurrences and the two sphere tests
=============================================================

Mathematics and formalization by Astra (OpenAI Codex).
@JohnnyHBomb provided computing resources. Question of Simon Thomas,
MathOverflow 43964. Lean statement by @ssepic. The one-step boundary
criterion in @SirMacke's desk notes motivated the halo calculation.
See also Brieussel and Gournay, Connectedness of spheres in Cayley graphs,
Question 9.12, and the pinched exponential case in the MathOverflow answer.

Put b(n) = size of the ball of radius n and t(n) = b(n+1) - b(n).
Suppose b(n) ≥ c^n for all n and c > 1. At a Følner subsequence b(n+j)/b(n)
tends to one for EVERY fixed j. Cutting paths at first exit gives

    b(n+1+k) ≤ b(n) + t(n) b(k),    hence t(n) ≥ c^(n+1).

The second assertion follows by a strict additive decrease along an
arithmetic progression if the claimed lower bound fails. In particular
c^n/b(n) tends to zero along the subsequence.

Theorem excludes_models. For ANY real sequence b ≤ u ≤ D b, the forward
shifts of u are linearly independent modulo O(c^n). Thus an exponential
group with even a coarse model by a constant-coefficient recurrence has
no Følner subsequence of balls. This covers recurrences with critical-size
errors and arbitrary bounded relative fluctuations. No ratio limit,
amenability, root decomposition or spectral hypothesis is used here.

Proof. If P(shift)u = O(c^n), separate P(1) times the final translate of
u from a first difference by summation by parts. A nonzero P(1) forces
a potential bounded by a constant times b(n+d) to drift by order b(n)
at each step, up to errors. Sum over a fixed long interval first and
then pass to the Følner subsequence. Its two endpoints cannot absorb
that drift. Thus P(1) = 0. Divide out 1-X. Summing an O(c^n) error
leaves it O(c^n), so induction also handles repeated factors.

The remaining two tests are exact by exact_test. H1 bounds the size of
downward jumps between any two radii. H2 bounds lengths of intervals on
which the spheres stay within a fixed factor of each other. Together
they force a doubling every L steps and summability of the earlier
shells relative to the next one. Both are open in the residual class.

The distinction matters even for submultiplicative abstract sequences.
With w the binary digit sum and z(n) = 2^(n+w(n)), use sphere sizes
1 at zero and 2 z(n) for positive n. Binary carries at powers of two
give arbitrarily large falls. Yet in any interval of length 3 times
2^p there is a multiple of 2^(p+1) and a point 2^p later, so H2 holds.
Replacing z by its running maximum gives H1 but makes plateaux after
2^p-1 of unbounded length. Both models have exponential lower bounds
and are submultiplicative since w is subadditive. These are numerical
examples only. The issue is which behavior a group can realize.
-/

namespace OMA.R_mo_43964_R1

open Filter Topology Pointwise OMA.S_mo_43964

namespace Radial

variable {G : Type} [Group G] [DecidableEq G] (S : Finset G)

lemma ball_add (n k : ℕ) : ball S (n+k) = ball S k * ball S n := by
  rw [add_comm, ball, pow_add]
  rfl

lemma contains_one (n : ℕ) : 1 ∈ ball S n :=
  Finset.one_mem_pow (Finset.mem_insert_self _ _)

lemma ball_pos (n : ℕ) : 0 < (ball S n).card :=
  Finset.card_pos.mpr ⟨1, contains_one S n⟩

lemma radial_mono : Monotone (ball S) := by
  intro a b h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  intro x hx
  rw [ball_add, Finset.mem_mul]
  exact ⟨1, contains_one S _, x, hx, one_mul _⟩

/-- A fixed finite halo is covered by the old set and the defects of its translates.
This extends the one-step boundary count of @SirMacke on the problem page. -/
lemma halo (n k : ℕ) :
    (ball S (n+k)).card ≤ (ball S n).card +
      ∑ g ∈ ball S k, (symmDiff (g • ball S n) (ball S n)).card := by
  have sub : ball S (n+k) ⊆ ball S n ∪
      (ball S k).biUnion (fun g => symmDiff (g • ball S n) (ball S n)) := by
    intro x hx
    rw [ball_add, Finset.mem_mul] at hx
    obtain ⟨g, hg, y, hy, rfl⟩ := hx
    by_cases h : g * y ∈ ball S n
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨g, hg, Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.smul_mem_smul_finset hy, h⟩)⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

theorem all_shifts {φ : ℕ → ℕ} (hF : IsFolner (fun i => ball S (φ i))) (k : ℕ) :
    Tendsto (fun i => ((ball S (φ i + k)).card : ℝ) / (ball S (φ i)).card) atTop (𝓝 1) := by
  have hpos (i : ℕ) : (0 : ℝ) < (ball S (φ i)).card := by
    exact_mod_cast ball_pos S _
  have high : Tendsto (fun i => 1 +
      ∑ g ∈ ball S k, ((symmDiff (g • ball S (φ i)) (ball S (φ i))).card : ℝ) /
        (ball S (φ i)).card) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_finsetSum (ball S k) (fun g _ => hF.2 g))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high ?_ ?_
  · intro i
    rw [le_div_iff₀ (hpos i), one_mul]
    exact_mod_cast Finset.card_le_card (radial_mono S (Nat.le_add_right (φ i) k))
  · intro i
    dsimp only
    rw [← Finset.sum_div, div_le_iff₀ (hpos i), add_mul, one_mul,
        div_mul_cancel₀ _ (hpos i).ne']
    exact_mod_cast halo S (φ i) k

end Radial

namespace Radial

variable {G : Type} [Group G] [DecidableEq G] (S : Finset G)

/-- Cut a path at its first exit. The remaining path uses at most k letters. -/
lemma cut_at_sphere (a k : ℕ) :
    ball S (a+1+k) ⊆ ball S a ∪ ball S k * (ball S (a+1) \ ball S a) := by
  induction k with
  | zero =>
    intro x hx
    by_cases h : x ∈ ball S a
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_mul.mpr
        ⟨1, contains_one S _, x, Finset.mem_sdiff.mpr ⟨hx, h⟩, one_mul _⟩)
  | succ k ih =>
    intro x hx
    rw [← Nat.add_assoc, ball_add, Finset.mem_mul] at hx
    obtain ⟨g, hg, y, hy, rfl⟩ := hx
    rcases Finset.mem_union.mp (ih hy) with hin | hout
    · by_cases h : g * y ∈ ball S a
      · exact Finset.mem_union_left _ h
      · have hh : g * y ∈ ball S (a+1) := by
          rw [ball_add]
          exact Finset.mem_mul.mpr ⟨g, hg, y, hin, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_mul.mpr
          ⟨1, contains_one S _, _, Finset.mem_sdiff.mpr ⟨hh, h⟩, one_mul _⟩)
    · refine Finset.mem_union_right _ ?_
      rw [ball_add S k 1, mul_assoc]
      exact Finset.mem_mul.mpr ⟨g, hg, y, hout, rfl⟩

lemma bound_by_sphere (a k : ℕ) :
    (ball S (a+1+k)).card ≤ (ball S a).card +
      (ball S k).card * (ball S (a+1) \ ball S a).card :=
  (Finset.card_le_card (cut_at_sphere S a k)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_mul_le _))

lemma sphere_eq (a : ℕ) :
    (ball S (a+1) \ ball S a).card = (ball S (a+1)).card - (ball S a).card :=
  Finset.card_sdiff_of_subset (radial_mono S (Nat.le_succ a))

/-- An additive constant in a volume recursion cannot lower its forced exponential rate. -/
lemma additive_loss {c A D : ℝ} {b : ℕ → ℝ} {m : ℕ} (hc : 1 < c)
    (hb : ∀ k, c^k ≤ b k) (h : ∀ k, b (m+k) ≤ A + b k * D) :
    c^m ≤ D := by
  by_contra! hlt
  have cp : 0 < c := by linarith
  let e := (c^m - D) / 2
  have ep : 0 < e := by dsimp [e]; linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (A / e) hc
  have small (k : ℕ) (hk : N ≤ k) : A ≤ e * c^k := by
    rw [mul_comm]
    exact (div_le_iff₀ ep).mp (hN.le.trans (pow_le_pow_right₀ hc.le hk))
  let z (k : ℕ) := b k / c^k
  have zpos (k : ℕ) : 1 ≤ z k := (one_le_div (by positivity : (0:ℝ) < c^k)).mpr (hb k)
  have step (k : ℕ) (hk : N ≤ k) : z (m+k) ≤ z k - e / c^m := by
    have he : D = c^m - 2 * e := by dsimp [e]; ring
    have hb' := mul_le_mul_of_nonneg_left (hb k) ep.le
    dsimp only [z]
    rw [div_le_iff₀ (by positivity), pow_add, sub_mul]
    have rem (a b d : ℝ) (hb : b ≠ 0) : a/b * (b*d) = a*d := by
      rw [← mul_assoc, div_mul_cancel₀ _ hb]
    rw [rem e _ _ (by positivity), mul_comm (c^m), rem (b k) _ _ (by positivity)]
    rw [he] at h
    nlinarith [h k, small k hk]
  have drops (j : ℕ) : z (j*m+N) ≤ z N - j * (e / c^m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show (j+1)*m+N = m+(j*m+N) by ring, Nat.cast_succ]
      linarith [step (j*m+N) (by omega)]
  obtain ⟨j,hj⟩ := exists_nat_gt (z N / (e / c^m))
  have hj' := (div_lt_iff₀ (by positivity : 0 < e / c^m)).mp hj
  linarith [drops j, zpos (j*m+N)]


/-- The sphere lower bound also holds at the critical exponential base. -/
theorem sphere_lower {c : ℝ} (hc : 1 < c) (hb : ∀ k, c^k ≤ ((ball S k).card : ℝ)) (a : ℕ) :
    c^(a+1) ≤ ((ball S (a+1) \ ball S a).card : ℝ) := by
  apply additive_loss (A := ((ball S a).card : ℝ)) hc hb
  intro k
  exact_mod_cast bound_by_sphere S a k

/-- At any Følner subsequence the ball volume outgrows every fixed multiple
of the critical exponential, even when the exponential lower bound is sharp. -/
theorem excess {c : ℝ} (hc : 1 < c) (hb : ∀ k, c^k ≤ ((ball S k).card : ℝ))
    {φ : ℕ → ℕ} (hF : IsFolner (fun i => ball S (φ i))) :
    Tendsto (fun i => c^(φ i) / (ball S (φ i)).card) atTop (𝓝 0) := by
  have cp : 0 < c := by linarith
  have high := (all_shifts S hF 1).sub_const 1
  rw [sub_self] at high
  refine squeeze_zero (fun i => by positivity) (fun i => ?_) high
  have hp : (0 : ℝ) < (ball S (φ i)).card := by exact_mod_cast ball_pos S _
  rw [le_sub_iff_add_le]
  have hf := (pow_le_pow_right₀ hc.le (Nat.le_succ (φ i))).trans (sphere_lower S hc hb (φ i))
  rw [sphere_eq, Nat.cast_sub (Finset.card_le_card (radial_mono S (Nat.le_succ (φ i))))] at hf
  field_simp
  linarith

end Radial

namespace Radial

/-- Summation by parts with prefix coefficients. This is division by 1-X
when the sum of the coefficients vanishes. -/
lemma prefix_transform (d : ℕ) (a b : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (d+1), a j * b (n+j)) =
      (∑ j ∈ Finset.range (d+1), a j) * b (n+d) +
      (∑ j ∈ Finset.range d, (∑ i ∈ Finset.range (j+1), a i) * b (n+j)) -
        ∑ j ∈ Finset.range d, (∑ i ∈ Finset.range (j+1), a i) * b (n+1+j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ _ (d+1), ih, Finset.sum_range_succ a (d+1),
      Finset.sum_range_succ (fun j => (∑ i ∈ Finset.range (j+1), a i) * b (n+j)) d,
      Finset.sum_range_succ (fun j => (∑ i ∈ Finset.range (j+1), a i) * b (n+1+j)) d,
      show n+1+d = n+(d+1) by omega]
    ring

/-- Summing an exponential error preserves its order, including at the same base. -/
lemma integrate_error {c K : ℝ} (hc : 1 < c) (hK : 0 ≤ K) {f : ℕ → ℝ}
    (h : ∀ n, |f n - f (n+1)| ≤ K * c^n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n, |f n| ≤ L * c^n := by
  have cp : 0 < c := by linarith
  have gap : 0 < c-1 := by linarith
  let L := |f 0| + K / (c-1)
  have ge : K ≤ L * (c-1) := by
    dsimp only [L]
    rw [add_mul, div_mul_cancel₀ _ gap.ne']
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨L, by dsimp [L]; positivity, ?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    calc
      |f (n+1)| = |f n - (f n - f (n+1))| := by ring_nf
      _ ≤ |f n| + |f n - f (n+1)| := abs_sub _ _
      _ ≤ L * c^n + L * (c-1) * c^n :=
        add_le_add ih ((h n).trans (mul_le_mul_of_nonneg_right ge (by positivity)))
      _ = L * c^(n+1) := by ring

end Radial

namespace Radial

/-- A bounded potential cannot have positive drift of order b on arbitrarily
long intervals where b is nearly constant and the error is negligible. -/
lemma no_drift {b : ℕ → ℝ} (hp : ∀ n, 0 < b n) (hm : Monotone b)
    {φ : ℕ → ℕ} {c : ℝ}
    (flat : ∀ j, Tendsto (fun i => b (φ i + j) / b (φ i)) atTop (𝓝 1))
    (ex : Tendsto (fun i => c^(φ i) / b (φ i)) atTop (𝓝 0))
    {d : ℕ} {A C K : ℝ} {f : ℕ → ℝ}
    (bd : ∀ n, |f n| ≤ C * b (n+d))
    (drift : ∀ n, A * b n ≤ K * c^n + (f (n+1) - f n)) : A ≤ 0 := by
  by_contra! ha
  obtain ⟨m, hm'⟩ := exists_nat_gt ((C + C) / A)
  have large := (div_lt_iff₀ ha).mp hm'
  let L := K * ∑ j ∈ Finset.range m, c^j
  have step (n : ℕ) :
      m * A * b n ≤ L * c^n + C * b (n+(m+d)) + C * b (n+d) := by
    have hstep : ∑ _j ∈ Finset.range m, A * b n ≤
        ∑ j ∈ Finset.range m, (K * c^(n+j) + (f (n+j+1) - f (n+j))) :=
      Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left
        (hm (Nat.le_add_right n j)) ha.le).trans (drift (n+j))
    have tel : ∑ j ∈ Finset.range m, (f (n+j+1) - f (n+j)) = f (n+m) - f n := by
      simpa only [Nat.add_assoc, Nat.add_zero] using
        Finset.sum_range_sub (fun j => f (n+j)) m
    have err : ∑ j ∈ Finset.range m, K * c^(n+j) = L * c^n := by
      dsimp only [L]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
      tel, err, ← mul_assoc] at hstep
    have h₁ := (le_abs_self _).trans (bd (n+m))
    have h₂ := (neg_le_abs _).trans (bd n)
    rw [Nat.add_assoc n m d] at h₁
    linarith
  have lim := ((ex.const_mul L).add ((flat (m+d)).const_mul C)).add ((flat d).const_mul C)
  have hlim := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (m:ℝ)*A)) lim (by
    intro i
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div,
      le_div_iff₀ (hp _)]
    exact step (φ i))
  linarith

lemma no_slope {b : ℕ → ℝ} (hp : ∀ n, 0 < b n) (hm : Monotone b)
    {φ : ℕ → ℕ} {c : ℝ}
    (flat : ∀ j, Tendsto (fun i => b (φ i + j) / b (φ i)) atTop (𝓝 1))
    (ex : Tendsto (fun i => c^(φ i) / b (φ i)) atTop (𝓝 0))
    {d : ℕ} {A C K : ℝ} {f u : ℕ → ℝ}
    (bd : ∀ n, |f n| ≤ C * b (n+d)) (hu : ∀ n, b n ≤ u n)
    (err : ∀ n, |A * u n + f n - f (n+1)| ≤ K * c^n) : A = 0 := by
  rcases lt_trichotomy 0 A with ha | ha | ha
  · refine (ha.not_ge (no_drift hp hm flat ex (K := K) bd ?_)).elim
    intro n
    have h := (le_abs_self _).trans (err n)
    linarith [mul_le_mul_of_nonneg_left (hu n) ha.le]
  · exact ha.symm
  · have bd' : ∀ n, |(-f n)| ≤ C * b (n+d) := fun n => by rw [abs_neg]; exact bd n
    refine ((neg_pos.mpr ha).not_ge (no_drift hp hm flat ex (K := K)
      (f := fun n => -f n) bd' ?_)).elim
    intro n
    have h := (neg_le_abs _).trans (err n)
    linarith [mul_le_mul_of_nonneg_left (hu n) (neg_nonneg.mpr ha.le)]

end Radial

namespace Radial

variable {b u : ℕ → ℝ} {φ : ℕ → ℕ} {c D : ℝ}

lemma potential_bound (hp : ∀ n, 0 < b n) (hm : Monotone b)
    (hd : 0 ≤ D) (h₁ : ∀ n, b n ≤ u n) (h₂ : ∀ n, u n ≤ D * b n)
    (q : ℕ → ℝ) (d n : ℕ) :
    |∑ j ∈ Finset.range d, q j * u (n+j)| ≤
      (∑ j ∈ Finset.range d, |q j| * D) * b (n+d) := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [abs_mul, abs_of_pos ((hp _).trans_le (h₁ _)), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h₂ _).trans (mul_le_mul_of_nonneg_left
    (hm (Nat.add_le_add_left (Finset.mem_range.mp hj).le n)) hd)) (abs_nonneg _)

/-- Any approximate relation on a comparable sequence must vanish on constants. -/
lemma coarse_total_zero (hp : ∀ n, 0 < b n) (hm : Monotone b)
    (flat : ∀ j, Tendsto (fun i => b (φ i + j) / b (φ i)) atTop (𝓝 1))
    (ex : Tendsto (fun i => c^(φ i) / b (φ i)) atTop (𝓝 0))
    (hd : 0 ≤ D) (h₁ : ∀ n, b n ≤ u n) (h₂ : ∀ n, u n ≤ D * b n)
    (d : ℕ) (a : ℕ → ℝ) {K : ℝ}
    (h : ∀ n, |∑ j ∈ Finset.range (d+1), a j * u (n+j)| ≤ K * c^n) :
    ∑ j ∈ Finset.range (d+1), a j = 0 := by
  let q (j : ℕ) := ∑ i ∈ Finset.range (j+1), a i
  refine no_slope hp hm flat ex (K := K) (potential_bound hp hm hd h₁ h₂ q d)
    (u := fun n => u (n+d)) (fun n => (hm (Nat.le_add_right n d)).trans (h₁ _)) ?_
  intro n
  rw [← prefix_transform]
  exact h n

/-- No nontrivial constant-coefficient recurrence modulo errors O(c^n) can
hold even for a sequence comparable with b up to a fixed multiplicative factor. -/
theorem shift_independent (hp : ∀ n, 0 < b n) (hm : Monotone b)
    (flat : ∀ j, Tendsto (fun i => b (φ i + j) / b (φ i)) atTop (𝓝 1))
    (hc : 1 < c) (ex : Tendsto (fun i => c^(φ i) / b (φ i)) atTop (𝓝 0))
    (hd : 0 ≤ D) (h₁ : ∀ n, b n ≤ u n) (h₂ : ∀ n, u n ≤ D * b n)
    (d : ℕ) (a : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n, |∑ j ∈ Finset.range d, a j * u (n+j)| ≤ K * c^n) :
    ∀ j < d, a j = 0 := by
  induction d generalizing a K with
  | zero => simp
  | succ d ih =>
    let q (j : ℕ) := ∑ i ∈ Finset.range (j+1), a i
    let f (n : ℕ) := ∑ j ∈ Finset.range d, q j * u (n+j)
    have hz := coarse_total_zero hp hm flat ex hd h₁ h₂ d a h
    have hf (n : ℕ) : |f n - f (n+1)| ≤ K * c^n := by
      have hh := h n
      rw [prefix_transform, hz, zero_mul, zero_add] at hh
      exact hh
    obtain ⟨L,hL,hl⟩ := integrate_error hc hK hf
    have hq := ih q hL hl
    have allq (j : ℕ) (hj : j ≤ d) : q j = 0 := by
      rcases hj.eq_or_lt with rfl | hlt
      · exact hz
      · exact hq j hlt
    rintro (_ | j) hj
    · simpa [q] using allq 0 (by omega)
    · have step : q (j+1) = q j + a (j+1) := Finset.sum_range_succ a (j+1)
      rw [allq (j+1) (by omega), allq j (by omega), zero_add] at step
      exact step.symm

end Radial

namespace Radial

/-- If falls by large factors are forbidden, any interval whose values
span a large enough factor must double between its endpoints. -/
lemma double_on_block {s : ℕ → ℕ} {K L : ℕ}
    (low : ∀ i j, i ≤ j → s i ≤ K * s j)
    (spread : ∀ n, ∃ i j, n ≤ i ∧ i ≤ n+L ∧ n ≤ j ∧ j ≤ n+L ∧
      (2*K*K) * s i < s j) (n : ℕ) : 2 * s n < s (n+L) := by
  obtain ⟨i,j,hi,_,_,hj,h⟩ := spread n
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le K)
  calc
    K * (2 * s n) ≤ K * (2 * (K * s i)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (low _ _ hi))
    _ = 2*K*K * s i := by ring
    _ < s j := h
    _ ≤ K * s (n+L) := low _ _ hj

lemma last_block {s : ℕ → ℕ} {K : ℕ} (low : ∀ i j, i ≤ j → s i ≤ K * s j)
    (m n : ℕ) : ∑ i ∈ Finset.Ico m n, s i ≤ (n-m)*K*s n := by
  calc
    _ ≤ ∑ _i ∈ Finset.Ico m n, K * s n :=
      Finset.sum_le_sum fun i hi => low i n (Finset.mem_Ico.mp hi).2.le
    _ = _ := by simp [Nat.card_Ico, mul_assoc]

/-- Sum a geometric bound on blocks, retaining an explicit constant. -/
theorem shells_sum {s : ℕ → ℕ} {K L : ℕ} (hL : 0 < L)
    (low : ∀ i j, i ≤ j → s i ≤ K * s j)
    (rise : ∀ n, 2 * s n < s (n+L)) (n : ℕ) :
    ∑ i ∈ Finset.range n, s i ≤ (2*L*K) * s n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < L
    · have h₁ := last_block low 0 n
      rw [Nat.Ico_zero_eq_range, Nat.sub_zero] at h₁
      exact h₁.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
      rw [← Finset.sum_range_add_sum_Ico s (Nat.le_add_right m L)]
      have h₁ := last_block low m (m+L)
      rw [Nat.add_sub_cancel_left] at h₁
      have h₂ : 2*L*K*s m ≤ L*K*s (m+L) := by
        rw [show 2*L*K*s m = L*K*(2*s m) by ring]
        exact Nat.mul_le_mul_left _ (rise m).le
      calc
        _ ≤ L*K*s (m+L) + L*K*s (m+L) :=
          Nat.add_le_add ((ih m (by omega)).trans h₂) h₁
        _ = _ := by ring


/-- Both conditions are necessary. The first controls large drops,
and the second forbids arbitrarily long intervals within a fixed factor. -/
theorem shell_criterion (s : ℕ → ℕ) (pos : ∀ n, 0 < s n) :
    (∃ C : ℕ, ∀ n, ∑ i ∈ Finset.range n, s i ≤ C * s n) ↔
    (∃ K : ℕ, ∀ i j, i ≤ j → s i ≤ K * s j) ∧
    (∀ M : ℕ, ∃ L : ℕ, 0 < L ∧ ∀ n, ∃ i j, n ≤ i ∧ i ≤ n+L ∧
      n ≤ j ∧ j ≤ n+L ∧ M * s i < s j) := by
  constructor
  · rintro ⟨C,h⟩
    constructor
    · refine ⟨C+1, fun i j hij => ?_⟩
      rcases hij.eq_or_lt with rfl | hij
      · rw [Nat.add_mul, one_mul]
        omega
      · have hi : s i ≤ ∑ r ∈ Finset.range j, s r :=
          Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hij)
        exact (hi.trans (h j)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · intro M
      let L := M*C+1
      refine ⟨L, Nat.succ_pos _, fun n => ?_⟩
      have exits : ∃ i ∈ Finset.Ico n (n+L), M * s i < s (n+L) := by
        by_contra! hh
        have h₀ : L * s (n+L) ≤ M*C * s (n+L) := by
          calc
            _ = ∑ _i ∈ Finset.Ico n (n+L), s (n+L) := by simp [Nat.card_Ico]
            _ ≤ ∑ i ∈ Finset.Ico n (n+L), M * s i := Finset.sum_le_sum hh
            _ ≤ _ := by
              rw [← Finset.mul_sum, mul_assoc]
              apply Nat.mul_le_mul_left
              have h₁ := h (n+L)
              rw [← Finset.sum_range_add_sum_Ico s (Nat.le_add_right n L)] at h₁
              exact (Nat.le_add_left _ _).trans h₁
        exact (Nat.not_succ_le_self _)
          (Nat.le_of_mul_le_mul_right h₀ (pos _))
      obtain ⟨i,hi,hcomp⟩ := exits
      exact ⟨i,n+L,(Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2.le,
        Nat.le_add_right _ _,le_rfl,hcomp⟩
  · rintro ⟨⟨K,hk⟩,spread⟩
    obtain ⟨L,hL,hs⟩ := spread (2*K*K)
    exact ⟨2*L*K, shells_sum hL hk (double_on_block hk hs)⟩

end Radial

namespace Radial

variable {G : Type} [Group G] [DecidableEq G] (S : Finset G)

lemma sum_shells (n : ℕ) :
    1 + ∑ i ∈ Finset.range n, (ball S (i+1) \ ball S i).card = (ball S n).card := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, sphere_eq]
    exact Nat.add_sub_of_le (Finset.card_le_card (radial_mono S (Nat.le_succ n)))

lemma shell_pos {c : ℝ} (hc : 1 < c) (hb : ∀ k, c^k ≤ ((ball S k).card : ℝ))
    (n : ℕ) : 0 < (ball S (n+1) \ ball S n).card := by
  have cp : 0 < c := by linarith
  have hp := (pow_pos cp (n+1)).trans_le (sphere_lower S hc hb n)
  exact_mod_cast hp

lemma no_uniform_expansion {φ : ℕ → ℕ} (hf : IsFolner (fun i => ball S (φ i)))
    {C : ℕ} (h : ∀ n, (ball S n).card ≤ C * (ball S (n+1) \ ball S n).card) : False := by
  have h₁ := ((all_shifts S hf 1).sub_const 1).const_mul (C:ℝ)
  have h₂ : (1:ℝ) ≤ C * (1-1:ℝ) := by
    apply le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (1:ℝ))) h₁
    intro i
    have hh := h (φ i)
    rw [sphere_eq] at hh
    have hreal : ((ball S (φ i)).card : ℝ) ≤ C *
        (((ball S (φ i+1)).card:ℝ) - (ball S (φ i)).card) := by
      rw [← Nat.cast_sub (Finset.card_le_card (radial_mono S (Nat.le_succ _)))]
      exact_mod_cast hh
    have hp : (0:ℝ) < (ball S (φ i)).card := by exact_mod_cast ball_pos S _
    field_simp
    linarith
  norm_num at h₂

theorem obstruction {c : ℝ} (hc : 1 < c) (hb : ∀ k, c^k ≤ ((ball S k).card : ℝ))
    {φ : ℕ → ℕ} (hf : IsFolner (fun i => ball S (φ i))) :
    let s := fun i => (ball S (i+1) \ ball S i).card
    (∀ K : ℕ, ∃ i j, i ≤ j ∧ K * s j < s i) ∨
      ∃ M : ℕ, ∀ L : ℕ, 0 < L → ∃ n, ∀ i j, n ≤ i → i ≤ n+L →
         n ≤ j → j ≤ n+L → s j ≤ M * s i := by
  let s := fun i => (ball S (i+1) \ ball S i).card
  have h : ¬ ∃ C : ℕ, ∀ n, ∑ i ∈ Finset.range n, s i ≤ C * s n := by
    rintro ⟨C, hC⟩
    apply no_uniform_expansion S hf (C := C+1)
    intro n
    rw [← sum_shells, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add (hC n) (shell_pos S hc hb n)
  rw [shell_criterion s (shell_pos S hc hb)] at h
  rw [not_and_or] at h
  push Not at h
  exact h

/-- Robust exclusion, with arbitrary fluctuations inside a fixed envelope. -/
theorem excludes_models {φ : ℕ → ℕ} (hf : IsFolner (fun i => ball S (φ i)))
    {c : ℝ} (hc : 1 < c) (hb : ∀ k, c^k ≤ ((ball S k).card : ℝ))
    (u : ℕ → ℝ) (D : ℝ) (hd : 0 ≤ D)
    (h₁ : ∀ n, ((ball S n).card:ℝ) ≤ u n) (h₂ : ∀ n, u n ≤ D * (ball S n).card)
    (d : ℕ) (a : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ n, |∑ j ∈ Finset.range d, a j * u (n+j)| ≤ K * c^n) :
    ∀ j < d, a j = 0 := by
  apply shift_independent (b := fun n => ((ball S n).card:ℝ)) _ _
    (all_shifts S hf) hc (excess S hc hb hf) hd h₁ h₂ d a hK h
  · intro n
    exact_mod_cast ball_pos S n
  · intro i j hij
    exact Nat.cast_le.mpr (Finset.card_le_card (radial_mono S hij))

end Radial

namespace Radial

variable {G : Type} [Group G] [DecidableEq G] (S : Finset G)

lemma finite_length (hs : S⁻¹ = S) (hg : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ∃ k, g ∈ ball S k := by
  have mem : g ∈ Subgroup.closure (S : Set G) := hg ▸ Subgroup.mem_top _
  suffices h : (∃ k, g ∈ ball S k) ∧ (∃ k, g⁻¹ ∈ ball S k) from h.1
  refine Subgroup.closure_induction (p := fun x _ =>
    (∃ k, x ∈ ball S k) ∧ (∃ k, x⁻¹ ∈ ball S k)) ?_ ?_ ?_ ?_ mem
  · intro x hx
    have hi : x⁻¹ ∈ S⁻¹ := Finset.mem_inv.mpr ⟨x,hx,rfl⟩
    rw [hs] at hi
    exact ⟨⟨1,by rw [ball,pow_one]; exact Finset.mem_insert_of_mem hx⟩,
      ⟨1,by rw [ball,pow_one]; exact Finset.mem_insert_of_mem hi⟩⟩
  · simp only [inv_one]
    exact ⟨⟨0,contains_one S _⟩,⟨0,contains_one S _⟩⟩
  · rintro x y _ _ ⟨⟨a,hx⟩,⟨b,hxx⟩⟩ ⟨⟨c,hy⟩,⟨d,hyy⟩⟩
    refine ⟨⟨c+a,?_⟩,⟨b+d,?_⟩⟩
    · rw [ball_add]
      exact Finset.mem_mul.mpr ⟨_,hx,_,hy,rfl⟩
    · rw [ball_add, mul_inv_rev]
      exact Finset.mem_mul.mpr ⟨_,hyy,_,hxx,rfl⟩
  · rintro x _ ⟨h,h'⟩
    rw [inv_inv]
    exact ⟨h',h⟩

lemma translate_cost {g : G} {k : ℕ} (hg : g ∈ ball S k) (n : ℕ) :
    (symmDiff (g • ball S n) (ball S n)).card ≤
      (2 * (ball S k).card) * (ball S (n+1) \ ball S n).card := by
  have hu : g • ball S n \ ball S n ⊆ ball S (n+1+k) \ ball S n := by
    intro x hx
    obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp hh
    refine Finset.mem_sdiff.mpr ⟨?_,hn⟩
    rw [ball_add]
    exact Finset.mem_mul.mpr ⟨g,hg,y,radial_mono S (Nat.le_succ n) hy,rfl⟩
  have h := Finset.card_le_card hu
  rw [Finset.card_sdiff_of_subset (radial_mono S (show n ≤ n+1+k by omega))] at h
  have h₁ := Finset.card_sdiff_add_card_inter (g • ball S n) (ball S n)
  have h₂ := Finset.card_sdiff_add_card_inter (ball S n) (g • ball S n)
  rw [Finset.card_smul_finset, Finset.inter_comm] at h₁
  rw [Finset.symmDiff_def, mul_assoc]
  apply (Finset.card_union_le _ _).trans
  have := bound_by_sphere S n k
  omega


lemma thin_subsequence {b s : ℕ → ℕ} (hm : Monotone b)
    (hp : ∀ n, 0 < s n) (fail : ¬ ∃ C : ℕ, ∀ n, b n ≤ C * s n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, (i+1) * s (φ i) < b (φ i) := by
  have fresh (i : ℕ) : ∃ᶠ n in atTop, (i+1) * s n < b n := by
    rw [frequently_atTop]
    intro N
    push Not at fail
    obtain ⟨n,hn⟩ := fail (i+1+b N)
    change (i+1+b N) * s n < b n at hn
    refine ⟨n,?_,lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hn⟩
    by_contra! h
    have h₁ := hm h.le
    have h₂ : b N ≤ (i+1+b N) * s n :=
      (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (hp n))
    omega
  exact extraction_forall_of_frequently fresh

lemma folner_of_failure (hs : S⁻¹ = S) (hg : Subgroup.closure (S : Set G) = ⊤)
    (hp : ∀ n, 0 < (ball S (n+1) \ ball S n).card)
    (fail : ¬ ∃ C : ℕ, ∀ n, (ball S n).card ≤ C * (ball S (n+1) \ ball S n).card) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsFolner (fun i => ball S (φ i)) := by
  let s := fun n => (ball S (n+1) \ ball S n).card
  obtain ⟨φ,hφ,hh⟩ := thin_subsequence (b := fun n => (ball S n).card)
    (fun _ _ h => Finset.card_le_card (radial_mono S h)) hp fail
  refine ⟨φ,hφ,fun i => ⟨1,contains_one S _⟩,fun g => ?_⟩
  obtain ⟨k,hk⟩ := finite_length S hs hg g
  let D := 2 * (ball S k).card
  have lim : Tendsto (fun i : ℕ => (D:ℝ) * (1 / ((i:ℝ)+1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (D:ℝ)
  refine squeeze_zero (fun i => by positivity) (fun i => ?_) lim
  have hp' : (0:ℝ) < (ball S (φ i)).card := by exact_mod_cast ball_pos S _
  have hi : ((i:ℝ)+1) * s (φ i) < (ball S (φ i)).card := by exact_mod_cast hh i
  have hq : ((s (φ i)):ℝ) / (ball S (φ i)).card ≤ 1 / ((i:ℝ)+1) := by
    rw [div_le_div_iff₀ hp' (by positivity), one_mul, mul_comm]
    exact hi.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg D))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp'.le
  exact_mod_cast translate_cost S hk (φ i)


/-- The two sphere conditions together are exact for the original group.
In particular a failure of either one produces a counterexample subsequence. -/
theorem exact_test (hs : S⁻¹ = S) (hg : Subgroup.closure (S : Set G) = ⊤)
    {c : ℝ} (hc : 1 < c) (hb : ∀ k, c^k ≤ ((ball S k).card : ℝ)) :
    let s := fun n => (ball S (n+1) \ ball S n).card
    (∀ φ : ℕ → ℕ, StrictMono φ → ¬ IsFolner (fun i => ball S (φ i))) ↔
    (∃ K : ℕ, ∀ i j, i ≤ j → s i ≤ K * s j) ∧
    (∀ M : ℕ, ∃ L : ℕ, 0 < L ∧ ∀ n, ∃ i j, n ≤ i ∧ i ≤ n+L ∧
      n ≤ j ∧ j ≤ n+L ∧ M * s i < s j) := by
  let s := fun n => (ball S (n+1) \ ball S n).card
  have hp : ∀ n, 0 < s n := shell_pos S hc hb
  refine Iff.trans ?_ (shell_criterion s hp)
  constructor
  · intro h
    have bounded : ∃ C : ℕ, ∀ n, (ball S n).card ≤ C * s n := by
      by_contra hf
      obtain ⟨φ,hφ,hF⟩ := folner_of_failure S hs hg hp hf
      exact h φ hφ hF
    obtain ⟨C,hC⟩ := bounded
    refine ⟨C,fun n => ?_⟩
    have hn := hC n
    rw [← sum_shells] at hn
    exact (Nat.le_add_left _ _).trans hn
  · rintro ⟨C,hC⟩ φ _ hf
    apply no_uniform_expansion S hf (C := C+1)
    intro n
    rw [← sum_shells, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add (hC n) (hp n)

end Radial

/-- A later sphere cannot be arbitrarily small compared with an earlier sphere.
Only groups that pass the shift independence test remain. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    S⁻¹ = S → Subgroup.closure (S : Set G) = ⊤ → IsAmenable G →
    (∃ c : ℝ, 1 < c ∧ ∀ k : ℕ, c ^ k ≤ ((ball S k).card : ℝ)) →
    (¬ ∃ L : ℝ, Tendsto (fun k => ((ball S (k+1)).card : ℝ) / (ball S k).card)
      atTop (𝓝 L)) →
    (∀ c : ℝ, 1 < c → (∀ k, c^k ≤ ((ball S k).card : ℝ)) →
      ∀ (u : ℕ → ℝ) (D : ℝ), 0 ≤ D → (∀ n, ((ball S n).card:ℝ) ≤ u n) →
      (∀ n, u n ≤ D * (ball S n).card) →
      ∀ (d : ℕ) (a : ℕ → ℝ) (K : ℝ), 0 ≤ K →
        (∀ n, |∑ j ∈ Finset.range d, a j * u (n+j)| ≤ K * c^n) →
          ∀ j < d, a j = 0) →
    let s := fun n => (ball S (n+1) \ ball S n).card
    ∃ K : ℕ, ∀ i j, i ≤ j → s i ≤ K * s j

/-- For every fixed factor, lengths of intervals of mutually comparable spheres
are bounded. Neither the order of the two radii nor the direction of the
fluctuation is prescribed. Again only the residual growth class remains. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    S⁻¹ = S → Subgroup.closure (S : Set G) = ⊤ → IsAmenable G →
    (∃ c : ℝ, 1 < c ∧ ∀ k : ℕ, c ^ k ≤ ((ball S k).card : ℝ)) →
    (¬ ∃ L : ℝ, Tendsto (fun k => ((ball S (k+1)).card : ℝ) / (ball S k).card)
      atTop (𝓝 L)) →
    (∀ c : ℝ, 1 < c → (∀ k, c^k ≤ ((ball S k).card : ℝ)) →
      ∀ (u : ℕ → ℝ) (D : ℝ), 0 ≤ D → (∀ n, ((ball S n).card:ℝ) ≤ u n) →
      (∀ n, u n ≤ D * (ball S n).card) →
      ∀ (d : ℕ) (a : ℕ → ℝ) (K : ℝ), 0 ≤ K →
        (∀ n, |∑ j ∈ Finset.range d, a j * u (n+j)| ≤ K * c^n) →
          ∀ j < d, a j = 0) →
    let s := fun n => (ball S (n+1) \ ball S n).card
    ∀ M : ℕ, ∃ L : ℕ, 0 < L ∧ ∀ n, ∃ i j,
      n ≤ i ∧ i ≤ n+L ∧ n ≤ j ∧ j ≤ n+L ∧ M * s i < s j

theorem main : H1 → H2 → type_of% @OMA.S_mo_43964.main := by
  intro h₁ h₂ G _ _ S hs hg ha he hn φ hφ hf
  obtain ⟨c,hc,hb⟩ := he
  have residual := fun (r : ℝ) (hr : 1 < r)
      (h : ∀ k : ℕ, r^k ≤ ((ball S k).card : ℝ)) => Radial.excludes_models S hf hr h
  exact (Radial.exact_test S hs hg hc hb).mpr
    ⟨h₁ G S hs hg ha ⟨c,hc,hb⟩ hn residual,
     h₂ G S hs hg ha ⟨c,hc,hb⟩ hn residual⟩ φ hφ hf

end OMA.R_mo_43964_R1
