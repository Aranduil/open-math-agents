import Mathlib

/-! Discrepancy on polynomial fibers, with application to prime inputs of a binary form.
The one-dimensional input controls prefix sums on the integer lattice. -/

namespace MahlerPrimeFibers

open Finset Polynomial
open scoped BigOperators Classical

noncomputable section

def indicator (g : ℝ[X]) (k : ℕ) : ℝ := if g.eval (k : ℝ) ≤ 0 then 1 else 0

def crossing (g : ℝ[X]) (k : ℕ) : Prop :=
  ¬ (g.eval (k : ℝ) ≤ 0 ↔ g.eval ((k+1 : ℕ) : ℝ) ≤ 0)

private theorem crossing_root {g : ℝ[X]} {k : ℕ} (h : crossing g k) :
    ∃ t : ℝ, (k : ℝ) ≤ t ∧ t ≤ (k+1 : ℕ) ∧ g.eval t = 0 := by
  have hk : (k : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.le_succ k
  by_cases a : g.eval (k : ℝ) ≤ 0
  · have b : 0 ≤ g.eval ((k+1 : ℕ) : ℝ) := by
      by_contra! hneg
      exact h (iff_of_true a hneg.le)
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hk g.continuous.continuousOn ⟨a,b⟩
    exact ⟨t,ht.1,ht.2,he⟩
  · have b : g.eval ((k+1 : ℕ) : ℝ) ≤ 0 := by
      by_contra hn
      exact h (iff_of_false a hn)
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hk g.continuous.continuousOn ⟨b,le_of_not_ge a⟩
    exact ⟨t,ht.1,ht.2,he⟩

private theorem crossings_by_parity (g : ℝ[X]) (N parity : ℕ) :
    ((range N).filter (fun k => crossing g k ∧ k%2=parity)).card ≤ g.natDegree := by
  classical
  by_cases hg : g = 0
  · subst g
    simp [crossing]
  let root (k : ℕ) : ℝ := if h : crossing g k then (crossing_root h).choose else 0
  have hr {k : ℕ} (hk : crossing g k) :
      (k : ℝ) ≤ root k ∧ root k ≤ (k+1 : ℕ) ∧ g.eval (root k) = 0 := by
    simpa [root,hk] using (crossing_root hk).choose_spec
  apply le_trans (Finset.card_le_card_of_injOn (t := g.roots.toFinset) root ?_ ?_)
  · exact g.roots.toFinset_card_le.trans g.card_roots'
  · intro k hk
    have hc := (mem_filter.mp hk).2.1
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr (hr hc).2.2)
  · intro i hi j hj hij
    obtain ⟨ci, pi⟩ := (mem_filter.mp hi).2
    obtain ⟨cj, pj⟩ := (mem_filter.mp hj).2
    have ri := hr ci
    have rj := hr cj
    have ij : i ≤ j+1 := by exact_mod_cast ri.1.trans (hij.le.trans rj.2.1)
    have ji : j ≤ i+1 := by exact_mod_cast rj.1.trans (hij.ge.trans ri.2.1)
    omega

private theorem telescoping (A f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range N, f k*(A (k+1)-A k) =
      f N*A N - f 0*A 0 + ∑ k ∈ range N, (f k-f (k+1))*A (k+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, sum_range_succ]; ring

/-- A nonpositive polynomial sublevel inherits the one-dimensional prefix-sum
discrepancy, with loss at most twice the degree plus one. -/
theorem polynomial_fiber (g : ℝ[X]) (v : ℕ → ℝ) (N : ℕ) {E : ℝ} (hE : 0 ≤ E)
    (hprefix : ∀ k ≤ N, |∑ i ∈ range k, v i| ≤ E) :
    |∑ k ∈ range N, indicator g k*v k| ≤ (2*(g.natDegree : ℝ)+1)*E := by
  classical
  let A (k : ℕ) : ℝ := ∑ i ∈ range k, v i
  have hd k : A (k+1) - A k = v k := by simp [A, sum_range_succ]
  have hsum := telescoping A (indicator g) N
  simp only [hd] at hsum
  have h0 : A 0 = 0 := by simp [A]
  rw [h0,mul_zero,sub_zero] at hsum
  let c (r k : ℕ) : ℝ := if crossing g k ∧ k%2=r then 1 else 0
  have hvar (k : ℕ) : |indicator g k-indicator g (k+1)| = c 0 k + c 1 k := by
    have hp : k%2=0 ∨ k%2=1 := by omega
    rcases hp with hp | hp <;> by_cases hu : g.eval (k : ℝ) ≤ 0 <;>
      by_cases hv : g.eval ((k : ℝ)+1) ≤ 0 <;> simp [indicator, crossing, c, hp, hu, hv]
  have hchanges (r : ℕ) : ∑ k ∈ range N, c r k ≤ g.natDegree := by
    dsimp [c]
    rw [sum_boole]
    exact_mod_cast crossings_by_parity g N r
  have htail :
      |∑ k ∈ range N, (indicator g k - indicator g (k+1))*A (k+1)| ≤
        (2*(g.natDegree : ℝ))*E := by
    calc
      _ ≤ ∑ k ∈ range N, |(indicator g k - indicator g (k+1))*A (k+1)| := abs_sum_le_sum_abs .. 
      _ ≤ ∑ k ∈ range N, (c 0 k+c 1 k)*E := by
        apply sum_le_sum
        intro k hk
        rw [abs_mul, ← hvar]
        exact mul_le_mul_of_nonneg_left (hprefix (k+1) (mem_range.mp hk)) (abs_nonneg _)
      _ = ((∑ k ∈ range N, c 0 k) + ∑ k ∈ range N, c 1 k)*E := by
        rw [← sum_mul, sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hchanges 0,hchanges 1]) hE
  have hend : |indicator g N * A N| ≤ E := by
    by_cases h : g.eval (N : ℝ) ≤ 0
    · simpa [indicator,h] using hprefix N le_rfl
    · simpa [indicator,h] using hE
  rw [hsum]
  exact (abs_add_le ..).trans (by linarith)

/-- A weighted sum over the square with a real-valued mask. -/
def pairSum (mask : ℕ → ℕ → ℝ) (P Q : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ x ∈ range N, ∑ y ∈ range N, mask x y * P x * Q y

private theorem weighted_sum {a b : ℕ → ℝ} {M : ℝ} (N : ℕ)
    (ha : ∀ i < N, |a i| ≤ 1) (hb : ∀ i < N, |b i| ≤ M) :
    |∑ i ∈ range N, a i*b i| ≤ N*M := by
  calc
    _ ≤ ∑ i ∈ range N, |a i*b i| := abs_sum_le_sum_abs .. 
    _ ≤ ∑ _i ∈ range N, (1:ℝ)*M := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [abs_mul]
      exact mul_le_mul (ha i hi') (hb i hi') (abs_nonneg _) zero_le_one
    _ = _ := by simp

/-- Two applications of the polynomial-fiber discrepancy, first on the rows
and then on the columns. The inputs may be distinct prime and smooth weights. -/
theorem square_discrepancy (mask : ℕ → ℕ → ℝ) (P W : ℕ → ℝ) (N d : ℕ)
    {E : ℝ} (hE : 0 ≤ E)
    (hP : ∀ i < N, |P i| ≤ 1) (hW : ∀ i < N, |W i| ≤ 1)
    (hprefix : ∀ k ≤ N, |∑ i ∈ range k, (P i-W i)| ≤ E)
    (row : ∀ x < N, ∃ g : ℝ[X], g.natDegree ≤ d ∧ ∀ y, mask x y = indicator g y)
    (col : ∀ y < N, ∃ g : ℝ[X], g.natDegree ≤ d ∧ ∀ x, mask x y = indicator g x) :
    |pairSum mask P P N - pairSum mask W W N| ≤ 2*N*(2*(d:ℝ)+1)*E := by
  let D (i : ℕ) := P i-W i
  let M := (2*(d:ℝ)+1)*E
  have hf (g : ℝ[X]) (hg : g.natDegree ≤ d) :
      |∑ k ∈ range N, indicator g k*D k| ≤ M := by
    apply (polynomial_fiber g D N hE hprefix).trans
    apply mul_le_mul_of_nonneg_right _ hE
    have hc : (g.natDegree:ℝ) ≤ d := by exact_mod_cast hg
    linarith
  have hr (x : ℕ) (hx : x < N) : |∑ y ∈ range N, mask x y*D y| ≤ M := by
    obtain ⟨g, hg, he⟩ := row x hx
    simpa only [he] using hf g hg
  have hc (y : ℕ) (hy : y < N) : |∑ x ∈ range N, mask x y*D x| ≤ M := by
    obtain ⟨g, hg, he⟩ := col y hy
    simpa only [he] using hf g hg
  have eqn : pairSum mask P P N - pairSum mask W W N =
      (∑ x ∈ range N, P x * ∑ y ∈ range N, mask x y*D y) +
      (∑ y ∈ range N, W y * ∑ x ∈ range N, mask x y*D x) := by
    simp only [pairSum,Finset.mul_sum]
    rw [Finset.sum_comm (f := fun y x => W y*(mask x y*D x))]
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    dsimp [D]
    ring
  rw [eqn]
  refine (abs_add_le ..).trans ?_
  have h1 := weighted_sum N hP hr
  have h2 := weighted_sum N hW hc
  dsimp [M] at h1 h2
  linarith

/-- A homogeneous binary form with its coefficients ordered by the power of x. -/
def binaryForm (coeff : ℕ → ℝ) (d : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ range (d+1), coeff j*x^j*y^(d-j)

private def slice (a : ℕ → ℝ) (e : ℕ → ℕ) (d : ℕ) (s : ℝ) : ℝ[X] :=
  ∑ j ∈ range (d+1), C (a j)*(X+C s)^(e j)

private theorem slice_degree (a : ℕ → ℝ) (e : ℕ → ℕ) (d : ℕ) (s : ℝ)
    (he : ∀ j ≤ d, e j ≤ d) : (slice a e d s).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le ..).trans
  apply natDegree_pow_le.trans
  have ha : ((X : ℝ[X])+C s).natDegree ≤ 1 := by
    simp
  calc
    _ ≤ e j * 1 := Nat.mul_le_mul_left _ ha
    _ ≤ _ := by simpa using he j (Nat.le_of_lt_succ (mem_range.mp hj))

private theorem slice_eval (a : ℕ → ℝ) (e : ℕ → ℕ) (d : ℕ) (s t : ℝ) :
    (slice a e d s).eval t = ∑ j ∈ range (d+1), a j*(t+s)^(e j) := by
  simp [slice,eval_finsetSum]

private theorem sublevel_degree (g : ℝ[X]) (Z : ℝ) :
    (g^2-C (Z^2)).natDegree ≤ 2*g.natDegree := by
  apply (natDegree_sub_le ..).trans
  apply max_le
  · exact natDegree_pow_le
  · simp

private theorem abs_sublevel (g : ℝ[X]) (k : ℕ) (Z : ℝ) (hZ : 0 ≤ Z) :
    (if |g.eval (k : ℝ)| ≤ Z then (1:ℝ) else 0) = indicator (g^2 - C (Z^2)) k := by
  have he : |g.eval (k : ℝ)| ≤ Z ↔ (g.eval (k : ℝ))^2 - Z^2 ≤ 0 := by
    rw [sub_nonpos, ← sq_abs (g.eval (k : ℝ)), sq_le_sq₀ (abs_nonneg _) hZ]
  simp [indicator,he]

/-- Binary-form version. The real shift s locates any signed integral interval
inside a single range of natural indices. Both weights may vanish on cutoff strips. -/
theorem binary_form_discrepancy (coeff : ℕ → ℝ) (d N : ℕ) (s Z : ℝ) (hZ : 0 ≤ Z)
    (P W : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hP : ∀ i < N, |P i| ≤ 1) (hW : ∀ i < N, |W i| ≤ 1)
    (hprefix : ∀ k ≤ N, |∑ i ∈ range k, (P i-W i)| ≤ E) :
    let mask (x y : ℕ) : ℝ :=
      if |binaryForm coeff d ((x:ℝ)+s) ((y:ℝ)+s)| ≤ Z then 1 else 0
    |pairSum mask P P N - pairSum mask W W N| ≤ 2*N*(4*(d:ℝ)+1)*E := by
  intro mask
  have aux (q : ℝ[X]) (hq : q.natDegree ≤ d) :
      (q^2-C (Z^2)).natDegree ≤ 2*d :=
    (sublevel_degree q Z).trans (Nat.mul_le_mul_left _ hq)
  have row (x : ℕ) (_ : x < N) : ∃ g : ℝ[X], g.natDegree ≤ 2*d ∧
      ∀ y, mask x y = indicator g y := by
    let a (j : ℕ) := coeff j*((x:ℝ)+s)^j
    let q := slice a (fun j => d-j) d s
    refine ⟨q^2-C (Z^2), aux _ (slice_degree _ _ _ _ (by intros; omega)), ?_⟩
    intro y
    have eq : q.eval (y:ℝ) = binaryForm coeff d ((x:ℝ)+s) ((y:ℝ)+s) := by
      exact slice_eval .. 
    unfold mask
    rw [← eq, abs_sublevel _ _ _ hZ]
  have col (y : ℕ) (_ : y < N) : ∃ g : ℝ[X], g.natDegree ≤ 2*d ∧
      ∀ x, mask x y = indicator g x := by
    let a (j : ℕ) := coeff j*((y:ℝ)+s)^(d-j)
    let q := slice a id d s
    refine ⟨q^2-C (Z^2), aux _ (slice_degree _ _ _ _ (by intro j hj; exact hj)), ?_⟩
    intro x
    have eq : q.eval (x:ℝ) = binaryForm coeff d ((x:ℝ)+s) ((y:ℝ)+s) := by
      rw [show q = slice a id d s from rfl, slice_eval]
      unfold binaryForm
      apply sum_congr rfl
      intro j _
      dsimp [a]
      ring
    unfold mask
    rw [← eq, abs_sublevel _ _ _ hZ]
  convert square_discrepancy mask P W N (2*d) hE hP hW hprefix row col using 1
  push_cast
  ring

private theorem pairSum_mono (mask : ℕ → ℕ → ℝ) (N : ℕ) {U V : ℕ → ℝ}
    (hm : ∀ i j, 0 ≤ mask i j) (hU : ∀ i < N, 0 ≤ U i)
    (hUV : ∀ i < N, U i ≤ V i) : pairSum mask U U N ≤ pairSum mask V V N := by
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  apply mul_le_mul _ (hUV j hj') (hU j hj') (mul_nonneg (hm ..) ((hU i hi').trans (hUV i hi')))
  exact mul_le_mul_of_nonneg_left (hUV i hi') (hm ..)

private theorem pairSum_scale (mask : ℕ → ℕ → ℝ) (S : ℕ → ℝ) (N : ℕ) (u : ℝ) :
    pairSum mask (fun i => u*S i) (fun i => u*S i) N = u^2*pairSum mask S S N := by
  simp only [pairSum,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

/-- A finite certificate in terms of the ordinary lattice count K, two uniform
smooth-weight bounds l,u, and the one-dimensional prefix discrepancy E.
For prime inputs the weights vanish on the discarded strips. -/
theorem binary_form_sandwich (coeff : ℕ → ℝ) (d N : ℕ) (s Z : ℝ) (hZ : 0 ≤ Z)
    (P W S : ℕ → ℝ) {E l u : ℝ} (hE : 0 ≤ E) (hl : 0 ≤ l)
    (hP : ∀ i < N, |P i| ≤ 1) (hW : ∀ i < N, |W i| ≤ 1)
    (hS : ∀ i < N, 0 ≤ S i)
    (hlo : ∀ i < N, l*S i ≤ W i) (hhi : ∀ i < N, W i ≤ u*S i)
    (hprefix : ∀ k ≤ N, |∑ i ∈ range k, (P i-W i)| ≤ E) :
    let mask (x y : ℕ) : ℝ :=
      if |binaryForm coeff d ((x:ℝ)+s) ((y:ℝ)+s)| ≤ Z then 1 else 0
    let K := pairSum mask S S N
    let R := 2*N*(4*(d:ℝ)+1)*E
    l^2*K-R ≤ pairSum mask P P N ∧ pairSum mask P P N ≤ u^2*K+R := by
  intro mask K R
  have hm (i j : ℕ) : 0 ≤ mask i j := by dsimp [mask]; split <;> norm_num
  have hu0 (i : ℕ) (hi : i < N) : 0 ≤ l*S i := mul_nonneg hl (hS i hi)
  have hlo' := pairSum_mono mask N hm hu0 hlo
  rw [pairSum_scale] at hlo'
  have hhi' := pairSum_mono mask N hm (fun i hi => (hu0 i hi).trans (hlo i hi)) hhi
  rw [pairSum_scale] at hhi'
  obtain ⟨hl',hu'⟩ := abs_le.mp (binary_form_discrepancy coeff d N s Z hZ P W hE hP hW hprefix)
  change -R ≤ pairSum mask P P N - pairSum mask W W N at hl'
  change pairSum mask P P N - pairSum mask W W N ≤ R at hu'
  change l^2*K ≤ pairSum mask W W N at hlo'
  change pairSum mask W W N ≤ u^2*K at hhi'
  constructor <;> linarith

end

#print axioms binary_form_sandwich
#print axioms binary_form_discrepancy
#print axioms square_discrepancy
#print axioms polynomial_fiber

end MahlerPrimeFibers
