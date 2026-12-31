import OMAStatements.S_oeis_a122535
import Mathlib

/-!
# A finite correlation sieve for Cicuttin's comparisons

Source: https://oeis.org/A122535 (2016 comment). We count the first N
triples, starting at 2. The correlation sums allow arbitrary intervening
primes. Their truncation depth and span cutoffs can be chosen separately.
-/

namespace OMA.R_oeis_a122535_R2

open Finset OMA.S_oeis_a122535
noncomputable section

private def p (i : ℕ) := Nat.nth Nat.Prime i

/-- For each starting prime, sum over arbitrary later pairs up to p(N+1).
The argument of w is the number of interior primes besides the marked one. -/
private def corr (N H a b : ℕ) (w : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range (N+2), ∑ j ∈ range (N+2), ∑ k ∈ range (N+2),
    if i < j ∧ j < k ∧ p k - p i ≤ H ∧ b * (p k - p j) = a * (p j - p i)
    then w (k-i-2) else 0

private def primesTo (X : ℕ) := (range (X+1)).filter Nat.Prime

/-- A count of prime configurations of cardinality t+3. Only the two
outer endpoints, a distinguished interior prime and t additional primes
are required. Extra primes in the interval are allowed. -/
private def tuples (X H a b t : ℕ) : ℤ :=
  ∑ x ∈ primesTo X, ∑ y ∈ primesTo X, ∑ z ∈ primesTo X,
    if x < y ∧ y < z ∧ z - x ≤ H ∧ b * (z - y) = a * (y - x)
    then (((((Ioo x z).filter Nat.Prime).erase y).powersetCard t).card : ℤ)
    else 0

private def moment (N H a b t : ℕ) : ℤ := tuples (p (N+1)) H a b t

private def sieve (N H a b m : ℕ) : ℤ :=
  ∑ t ∈ range (m+1), (-1)^t * moment N H a b t

private def defect (N H a b m : ℕ) : ℤ :=
  corr N H a b (fun n => if n = 0 then 0 else ((n-1).choose m : ℤ))

private def short (N H a b : ℕ) : ℤ :=
  ∑ i ∈ range N, if p (i+2) - p i ≤ H ∧ b * primeGap (i+1) = a * primeGap i
    then 1 else 0

/-- Total span budget, with both endpoint corrections. -/
private def budget (N : ℕ) : ℤ := (p N : ℤ) - p 0 + (p (N+1) : ℤ) - p 1

/-- Compare even sums of unrestricted correlations, paying one more
factorial moment on the competitor side and the total span budget. -/
private def certificate (N a b slack : ℕ) (cost : ℤ) : Prop :=
  ∃ H t : ℕ, cost < (H : ℤ) *
    (sieve N H a b (2*t) - sieve N H 1 1 (2*t) - moment N H a b (2*t+1) - slack)

private def altTuples (X H a b d : ℕ) : ℤ :=
  ∑ t ∈ range (d+1), (-1)^t * tuples X H a b t

/-- A sparse comparison involving only tuples of ordinary primes up to
a square. The margin m+1 absorbs interpolation to the next square. -/
private def grid (m a b : ℕ) : Prop :=
  ∃ H t : ℕ, 2 * ((m*m : ℕ) : ℤ) < (H : ℤ) *
    (altTuples (m*m) H a b (2*t) - altTuples (m*m) H 1 1 (2*t) -
      tuples (m*m) H a b (2*t+1) - ((m : ℤ)+1))

/-- Exact signed error for every truncation. -/
def H1 : Prop := ∀ N H a b m : ℕ,
  sieve N H a b m = short N H a b + (-1)^m * defect N H a b m

/-- Deterministic estimate for the part discarded by the length cutoff. -/
def H2 : Prop := ∀ N H a b : ℕ,
  (H : ℤ) * ((ratioCount N a b : ℤ) - short N H a b) ≤ budget N

/-- Ratios with a predicted first-order advantage. -/
def H3 : Prop := ∃ L : ℕ, ∀ m ≥ L,
  ∀ r ∈ ({(1,2),(2,1),(3,2),(2,3)} : Finset (ℕ × ℕ)), grid m r.1 r.2

/-- The delicate two orientations of the 1:3 gap pattern. -/
def H4 : Prop := ∃ L : ℕ, ∀ m ≥ L, grid m 1 3 ∧ grid m 3 1

section Correlations

private lemma isolated (N H a b : ℕ) :
    corr N H a b (fun n => if n = 0 then 1 else 0) = short N H a b := by
  unfold corr short
  rw [← sum_subset (show range N ⊆ range (N+2) from range_mono (by omega))
    (f := fun i => ∑ j ∈ range (N+2), ∑ k ∈ range (N+2),
      if i < j ∧ j < k ∧ p k - p i ≤ H ∧ b * (p k - p j) = a * (p j - p i)
      then (fun n : ℕ => if n = 0 then (1:ℤ) else 0) (k-i-2) else 0) (by
    intro i _ hi
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro k hk
    simp only [mem_range] at hi hk
    exact if_neg (by omega))]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  rw [sum_eq_single_of_mem (i+1) (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem (i+2) (mem_range.mpr (by omega))]
    · simp [p,primeGap]
    · intro k _ hne
      split
      · exact if_neg (by omega)
      · rfl
  · intro j _ hne
    apply sum_eq_zero
    intro k _
    split
    · exact if_neg (by omega)
    · rfl

private lemma alt (n m : ℕ) :
    (∑ t ∈ range (m+1), (-1)^t * (n.choose t : ℤ)) =
    (if n = 0 then 1 else 0) + (-1)^m * (if n = 0 then 0 else ((n-1).choose m : ℤ)) := by
  cases n with
  | zero =>
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp
    · intro t _ ht
      simp [Nat.choose_eq_zero_of_lt (show 0 < t by omega)]
  | succ n => simpa using (Int.alternating_sum_range_choose_eq_choose (n := n) (m := m))

private lemma prime_p (i : ℕ) : (p i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private lemma pmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma prime_sum (K : ℕ) (g : ℕ → ℤ) :
    (∑ x ∈ primesTo (p K), g x) = ∑ i ∈ range (K+1), g (p i) := by
  symm
  refine sum_bij (fun i _ => p i) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (pmono.monotone (Nat.le_of_lt_succ (mem_range.mp hi)))),prime_p i⟩
  · intro i _ j _ e
    exact pmono.injective e
  · intro x hx
    obtain ⟨hx,hprime⟩ := mem_filter.mp hx
    have e : p (Nat.count Nat.Prime x) = x := Nat.nth_count hprime
    refine ⟨_,mem_range.mpr (Nat.lt_succ_of_le (pmono.le_iff_le.mp ?_)),e⟩
    rw [e]
    exact Nat.le_of_lt_succ (mem_range.mp hx)
  · intros; rfl

private lemma inner_card {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    (((Ioo (p i) (p k)).filter Nat.Prime).erase (p j)).card = k-i-2 := by
  have eq : ((Ioo (p i) (p k)).filter Nat.Prime).card = (Ioo i k).card := by
    symm
    refine card_bij (fun r _ => p r) ?_ ?_ ?_
    · intro r hr
      obtain ⟨l,u⟩ := mem_Ioo.mp hr
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨pmono l,pmono u⟩,prime_p _⟩
    · intro r _ s _ he
      exact pmono.injective he
    · intro x hx
      obtain ⟨hx,hprime⟩ := mem_filter.mp hx
      have e : p (Nat.count Nat.Prime x) = x := Nat.nth_count hprime
      refine ⟨_,mem_Ioo.mpr ⟨pmono.lt_iff_lt.mp ?_,pmono.lt_iff_lt.mp ?_⟩,e⟩
      · rw [e]; exact (mem_Ioo.mp hx).1
      · rw [e]; exact (mem_Ioo.mp hx).2
  rw [card_erase_of_mem (mem_filter.mpr
    ⟨mem_Ioo.mpr ⟨pmono hij,pmono hjk⟩,prime_p _⟩),eq,Nat.card_Ioo]
  omega

theorem moment_eq (N H a b t : ℕ) :
    moment N H a b t = corr N H a b (fun n => n.choose t) := by
  unfold moment tuples corr
  simp_rw [prime_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [pmono.lt_iff_lt]
  split
  · next h => rw [card_powersetCard, inner_card h.1 h.2.1]
  · rfl

theorem H1_holds : H1 := by
  intro N H a b m
  rw [← isolated]
  unfold sieve defect
  simp_rw [moment_eq]
  unfold corr
  simp only [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro k _
  by_cases h : i < j ∧ j < k ∧ p k - p i ≤ H ∧ b * (p k - p j) = a * (p j - p i)
  · simp only [if_pos h]
    exact alt _ _
  · simp only [if_neg h, mul_zero, sum_const_zero, add_zero]

private lemma spans (N : ℕ) :
    (∑ i ∈ range N, ((p (i+2) : ℤ) - p i)) = budget N := by
  unfold budget
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    ring

private lemma counted (N a b : ℕ) :
    (ratioCount N a b : ℤ) =
      ∑ i ∈ range N, if b * primeGap (i+1) = a * primeGap i then (1:ℤ) else 0 := by
  simp [ratioCount]

private lemma short_le (N H a b : ℕ) : short N H a b ≤ (ratioCount N a b : ℤ) := by
  rw [counted]
  unfold short
  apply sum_le_sum
  intro i _
  split_ifs <;> omega

theorem H2_holds : H2 := by
  intro N H a b
  rw [counted, ← spans]
  unfold short
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  have h : p i < p (i+2) := pmono (by omega)
  by_cases hit : b * primeGap (i+1) = a * primeGap i
  · simp only [hit, if_true, and_true]
    split <;> simp only [sub_self, mul_zero, sub_zero, mul_one] <;> omega
  · simp only [hit, if_false, and_false, sub_self, mul_zero]
    omega

private lemma nonneg (N H a b m : ℕ) : 0 ≤ defect N H a b m := by
  unfold defect corr
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split_ifs <;> positivity

/-- The width costs one factorial moment, with no extra factor from the
number of overlapping intervals or the two possible orders of the gaps. -/
theorem sandwich (h1 : H1) (N H a b t : ℕ) :
    sieve N H a b (2*t) - moment N H a b (2*t+1) ≤ short N H a b ∧
    short N H a b ≤ sieve N H a b (2*t) := by
  have even : (-1 : ℤ)^(2*t) = 1 := by rw [pow_mul]; norm_num
  have odd : (-1 : ℤ)^(2*t+1) = -1 := by rw [pow_succ, even, one_mul]
  have e := h1 N H a b (2*t)
  rw [even, one_mul] at e
  have o := h1 N H a b (2*t+1)
  unfold sieve at o
  rw [sum_range_succ, odd, neg_one_mul, neg_one_mul] at o
  change sieve N H a b (2*t) + _ = _ at o
  constructor
  · linarith [nonneg N H a b (2*t+1)]
  · linarith [nonneg N H a b (2*t)]

/-- The certificate checks a signed comparison at common even depth,
with only the competitor requiring the extra moment. -/
theorem sufficient (h1 : H1) (h2 : H2) {N a b s : ℕ} {C : ℤ}
    (hc : budget N ≤ C) (ht : certificate N a b s C) :
    ratioCount N 1 1 + s < ratioCount N a b := by
  obtain ⟨H,t,pass⟩ := ht
  have lc := (sandwich h1 N H a b t).1.trans (short_le N H a b)
  have ub := (sandwich h1 N H 1 1 t).2
  by_contra! bad
  have c : (ratioCount N a b : ℤ) ≤ ratioCount N 1 1 + (s : ℤ) := by exact_mod_cast bad
  apply (not_le.mpr pass)
  refine le_trans ?_ ((h2 N H 1 1).trans hc)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

private lemma prime_spacing {i k : ℕ} (hik : i ≤ k) :
    2*(k-i) ≤ p k - p i + 1 := by
  induction k, hik using Nat.le_induction with
  | base => omega
  | succ k h ih =>
    have first := pmono (show k < k+1 by omega)
    have low := pmono.monotone h
    have gap (hk : 0 < k) : p k + 2 ≤ p (k+1) := by
      have e := pmono hk
      have two := (prime_p 0).two_le
      obtain ⟨u,hu⟩ := (prime_p k).odd_of_ne_two (by omega)
      obtain ⟨v,hv⟩ := (prime_p (k+1)).odd_of_ne_two (by omega)
      omega
    by_cases hk : 0 < k
    · have := gap hk
      omega
    · omega

/-- The even and odd estimates actually coincide as soon as the depth
exceeds the possible number of extra primes. The +1 in prime_spacing
accounts for the exceptional initial gap between 2 and 3. -/
theorem exact_depth (N H a b m : ℕ) (cut : N ≤ m ∨ H ≤ 2*m+4) :
    sieve N H a b m = short N H a b := by
  have zero : defect N H a b m = 0 := by
    unfold defect corr
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k hk => ?_
    split
    · next h =>
      have := mem_range.mp hk
      have := prime_spacing (h.1.trans h.2.1).le
      dsimp only
      split
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · rfl
  rw [H1_holds, zero, mul_zero, add_zero]

private lemma cover (N H a b : ℕ) (h : p (N+1) ≤ H) :
    short N H a b = (ratioCount N a b : ℤ) := by
  rw [counted]
  unfold short
  refine sum_congr rfl fun i hi => ?_
  have u := mem_range.mp hi
  have le := (pmono.monotone (show i+2 ≤ N+1 by omega)).trans h
  simp only [show p (i+2) - p i ≤ H by omega, true_and]

/-- The finite test is lossless when cutoffs are allowed to vary.
This direction uses full depth. The forward estimate permits much less. -/
theorem necessary {N a b s : ℕ} (C : ℤ) (better : ratioCount N 1 1 + s < ratioCount N a b) :
    certificate N a b s C := by
  let H := C.toNat + p (N+1) + 1
  have coverH : p (N+1) ≤ H := by unfold H; omega
  have budgetH : C < (H : ℤ) := by unfold H; omega
  have no_more : moment N H a b (2*N+1) = 0 := by
    rw [moment_eq]
    unfold corr
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k hk => ?_
    have := mem_range.mp hk
    split
    · simp only [Nat.choose_eq_zero_of_lt (show k-i-2 < 2*N+1 by omega), Nat.cast_zero]
    · rfl
  refine ⟨H,N,?_⟩
  rw [exact_depth _ _ _ _ _ (Or.inl (by omega)),exact_depth _ _ _ _ _ (Or.inl (by omega)),
      no_more,cover _ _ _ _ coverH,cover _ _ _ _ coverH]
  exact budgetH.trans_le (le_mul_of_one_le_right (by positivity) (by omega))

theorem finite_criterion (N a b s : ℕ) (C : ℤ) (hc : budget N ≤ C) :
    certificate N a b s C ↔ ratioCount N 1 1 + s < ratioCount N a b :=
  ⟨sufficient H1_holds H2_holds hc, necessary C⟩

private lemma lipschitz {M N : ℕ} (h : M ≤ N) (a b : ℕ) :
    ratioCount M a b ≤ ratioCount N a b ∧
    ratioCount N a b ≤ ratioCount M a b + (N-M) := by
  induction N,h using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    have e : (ratioCount (N+1) a b : ℤ) = ratioCount N a b +
        if b * primeGap (N+1) = a * primeGap N then (1:ℤ) else 0 := by
      rw [counted, counted, sum_range_succ]
    split at e <;> omega

private lemma endpoint (X : ℕ) (hx : p 1 ≤ X) :
    ∃ M : ℕ, p (M+1) ≤ X ∧ X < p (M+2) := by
  let K := Nat.count Nat.Prime (X+1)
  have hK : X+1 ≤ p K := Nat.le_nth_count Nat.infinite_setOfPred_prime _
  have hk : 1 < K := pmono.lt_iff_lt.mp (by omega)
  refine ⟨K-2, ?_, ?_⟩
  · exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (show K-2+1 < K by omega))
  · rwa [show K-2+2=K by omega]

private lemma extend {X M : ℕ} (lo : p (M+1) ≤ X) (hi : X < p (M+2)) :
    primesTo X = primesTo (p (M+1)) := by
  ext q
  simp only [primesTo,mem_filter,mem_range,Nat.lt_succ_iff]
  refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨h.1.trans lo,h.2⟩⟩
  have eq : p (Nat.count Nat.Prime q) = q := Nat.nth_count h.2
  have le := pmono.lt_iff_lt.mp (show p (Nat.count Nat.Prime q) < p (M+2) by
    rw [eq]; exact h.1.trans_lt hi)
  exact eq ▸ pmono.monotone (show Nat.count Nat.Prime q ≤ M+1 by omega)

/-- Exact interpretation at a square. This comparison with a growing margin
is sufficient for the conjecture, which itself asks for strict inequality. -/
theorem grid_criterion (h1 : H1) (h2 : H2) {M m a b : ℕ}
    (lo : p (M+1) ≤ m*m) (hi : m*m < p (M+2)) :
    grid m a b ↔ ratioCount M 1 1 + (m+1) < ratioCount M a b := by
  have eq (H a b t : ℕ) : tuples (m*m) H a b t = moment M H a b t := by
    unfold moment tuples
    rw [extend lo hi]
  have cost : budget M ≤ 2 * ((m*m : ℕ) : ℤ) := by
    unfold budget
    have := pmono (show M < M+1 by omega)
    omega
  unfold grid altTuples
  simp_rw [eq, ← Nat.cast_succ]
  exact ⟨sufficient h1 h2 cost, necessary _⟩

/-- All prefix lengths in a square interval are covered simultaneously. -/
theorem interpolate (h1 : H1) (h2 : H2) {N a b : ℕ}
    (hx : p 1 ≤ Nat.sqrt (p (N+1)))
    (pass : grid (Nat.sqrt (p (N+1))) a b) :
    ratioCount N 1 1 < ratioCount N a b := by
  let m := Nat.sqrt (p (N+1))
  obtain ⟨M,lo,hi⟩ := endpoint (m*m) (hx.trans (Nat.le_mul_self m))
  have hsq : m*m ≤ p (N+1) := Nat.sqrt_le _
  have top : p (N+1) ≤ m*m+m+m := Nat.sqrt_le_add _
  have le : M ≤ N := by
    have := pmono.le_iff_le.mp (lo.trans hsq)
    omega
  have bound : N-M ≤ m+1 := by
    by_cases h : M+2 ≤ N+1
    · have := prime_spacing h
      omega
    · omega
  have c := (grid_criterion h1 h2 lo hi).mp pass
  have s := (lipschitz le 1 1).2
  have t := (lipschitz le a b).1
  omega

end Correlations

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a122535.main := by
  intro h1 h2 h3 h4
  obtain ⟨L,hl⟩ := h3
  obtain ⟨M,hm⟩ := h4
  let B := max (p 1) (max L M)
  refine ⟨B*B, ?_⟩
  intro N hN r hr
  have hb : B ≤ Nat.sqrt (p (N+1)) :=
    Nat.le_sqrt.mpr (hN.trans ((Nat.le_succ N).trans (pmono.id_le _)))
  unfold B at hb
  apply interpolate h1 h2 (by omega)
  have s := hl (Nat.sqrt (p (N+1))) (by omega)
  have t := hm (Nat.sqrt (p (N+1))) (by omega)
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s (1,2) (by simp)
  · exact s (2,1) (by simp)
  · exact s (3,2) (by simp)
  · exact s (2,3) (by simp)
  · exact t.1
  · exact t.2

end OMA.R_oeis_a122535_R2
