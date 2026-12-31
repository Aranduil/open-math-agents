import OMAReductions.R_Erdos950_erdos_950_parts_ii_R2
import Mathlib

-- Credit: @kumagi
/-!
# Erdős 950(ii): a weighted sieve on the prime offsets themselves
Source: https://www.erdosproblems.com/950, second question.
Parent: @dogaozden, #118051. See also Terence Tao's suggestion about
prime tuples at https://www.erdosproblems.com/forum/thread/950 and the
sibling reduction R1 for finite admissible sets of general offsets.

Here every offset is itself prime. We prove that *any* set of primes
of divergent reciprocal sum has a single infinite admissible subset
with divergent reciprocal sum. This is H1, proved unconditionally.
Admissible means missing some residue modulo each prime.

Process the primes of a finite set S in increasing order. When a prime
p is still present, delete two light even residue classes modulo p.
This never deletes a previously processed prime. For nonnegative weights
w and surviving set T the loss satisfies
  w(S) ≤ exp(11 * sum_{p in T} 1/p) * w(T).
With harmonic weights this gives arbitrarily heavy blocks. Of the two
residues omitted at each surviving prime, one can be kept missing in
all future blocks without losing divergence. Past blocks consist of
smaller odd primes and therefore cause no obstruction.

H2 remains open. It asks for large reciprocal mass among Goldbach
representations with one summand in such an infinite set. The common
sum and the finite set of successful offsets are both free. We prove
the implication from a restricted prime-tuples hypothesis (of_tuples)
and an equivalence for H2 (reflection_iff), not a converse to main.
-/
namespace OMA.R_Erdos950_erdos_950_parts_ii_R2_H2_R2
open Finset
open scoped Nat.Prime

/-- Discard a light pair of positive even residues. Smaller odd primes and p itself
are protected. The exponential factor pays for all discarded weight. -/
lemma light (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (S : Finset ℕ) (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) :
    ∃ a : ℕ, 0 < a ∧ 4*a < p ∧
      (∑ d ∈ S, f d) ≤
        Real.exp (11 / (p : ℝ)) * ∑ d ∈ S with (if d % p % 2 = 0 then (d % p + 2) / 4 else 0) ≠ a, f d := by
  let k := p / 4
  let E := (range k).image (fun i => i + 1)
  have ck : E.card = k := by
    unfold E
    rw [card_image_of_injective _ (by intro i j h; dsimp at h; omega),
      card_range]
  have hk : 2 ≤ k := by unfold k; omega
  have ke : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have he : E.Nonempty := card_pos.mp (by omega)
  have b : (∑ a ∈ E, ∑ d ∈ S with (if d % p % 2 = 0 then (d % p + 2) / 4 else 0) = a, f d) ≤
      ∑ _a ∈ E, (∑ d ∈ S, f d) / k := by
    rw [sum_const, ck, nsmul_eq_mul, mul_div_cancel₀ _ ke.ne']
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun d _ => ?_
    rw [sum_ite_eq]
    split_ifs <;> first | exact le_rfl | exact hf d
  obtain ⟨a, ha, small⟩ := exists_le_of_sum_le he b
  have prop : 0 < a ∧ 4*a < p := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have oi := hp.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := oi
    simp only [mem_range] at hi
    unfold k at hi
    omega
  refine ⟨a,prop.1,prop.2,?_⟩
  let lost := ∑ d ∈ S with (if d % p % 2 = 0 then (d % p + 2) / 4 else 0) = a, f d
  let kept := ∑ d ∈ S with (if d % p % 2 = 0 then (d % p + 2) / 4 else 0) ≠ a, f d
  have split : lost + kept = ∑ d ∈ S, f d :=
    sum_filter_add_sum_filter_not S (fun d => (if d % p % 2 = 0 then (d % p + 2) / 4 else 0) = a) f
  have sl : lost * k ≤ lost + kept := by rw [split]; exact (le_div_iff₀ ke).mp small
  have pos : 0 ≤ lost := sum_nonneg fun d _ => hf d
  have non : 0 ≤ kept := sum_nonneg fun d _ => hf d
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have sk : (p : ℝ) + 11 ≤ 11 * k := by exact_mod_cast (by unfold k; omega : p + 11 ≤ 11 * k)
  have pay : lost ≤ 11 / (p : ℝ) * kept := by
    rw [div_mul_eq_mul_div, le_div_iff₀ pp]
    nlinarith [mul_le_mul_of_nonneg_left sk pos]
  change (∑ d ∈ S, f d) ≤ _ * kept
  rw [← split]
  exact (add_le_add pay (le_refl kept)).trans (by
    simpa [add_mul, add_comm] using
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (11 / (p : ℝ))) non)

/-- The processed part of T pays only for primes that remain in T.
All smaller offsets are fixed forever. -/
lemma greedy (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (k : ℕ) :
    ∃ T ⊆ S, (∀ q ∈ T, q < k → ∃ a : ℕ, 0 < a ∧ 4*a < q ∧
      ∀ p ∈ T, (if p % q % 2 = 0 then (p % q + 2) / 4 else 0) ≠ a) ∧
      (∑ d ∈ S, w d) ≤
        Real.exp (11 * ∑ p ∈ T with p < k, (1 : ℝ) / p) * ∑ d ∈ T, w d := by
  induction k with
  | zero => exact ⟨S,Subset.rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨T,hT,avoid,cost⟩ := ih
    by_cases h : k ∈ T
    · obtain ⟨pk,h11⟩ := hs k (hT h)
      obtain ⟨a,ha,ak,paid⟩ := light w hw T k pk h11
      let U := T.filter fun p => (if p % k % 2 = 0 then (p % k + 2) / 4 else 0) ≠ a
      have sub : U ⊆ T := filter_subset _ _
      have fixed : ∀ p ∈ T, p ≤ k → p ∈ U := by
        intro p hp l
        refine mem_filter.mpr ⟨hp,?_⟩
        rcases l.eq_or_lt with rfl | lt
        · simp [ha.ne]
        rw [Nat.mod_eq_of_lt lt]
        obtain ⟨pr,hp11⟩ := hs p (hT hp)
        obtain ⟨i,hi⟩ := pr.odd_of_ne_two (by omega)
        split <;> omega
      refine ⟨U,sub.trans hT,?_,cost.trans ?_⟩
      · intro q pq hq
        rcases (Nat.le_of_lt_succ hq).eq_or_lt with rfl | lt
        · exact ⟨a,ha,ak,fun p hp => (mem_filter.mp hp).2⟩
        obtain ⟨b,hb,bq,skip⟩ := avoid q (sub pq) lt
        exact ⟨b,hb,bq,fun p hp => skip p (sub hp)⟩
      have update : (U.filter fun p => p < k+1) = insert k (T.filter fun p => p < k) := by
        ext p
        simp only [mem_filter, mem_insert]
        constructor
        · intro ⟨hp,l⟩
          exact or_iff_not_imp_left.mpr fun ne => ⟨sub hp,by omega⟩
        · rintro (rfl | ⟨hp,l⟩)
          · exact ⟨fixed _ h le_rfl,by omega⟩
          · exact ⟨fixed p hp l.le,by omega⟩
      rw [update,sum_insert (by simp),mul_add,Real.exp_add,mul_comm (Real.exp (11 * (1 / (k:ℝ))))]
      simpa only [mul_one_div, mul_assoc, U] using
        mul_le_mul_of_nonneg_left paid
          (Real.exp_pos (11 * ∑ p ∈ T with p < k, (1 : ℝ) / p)).le
    · refine ⟨T,hT,?_,?_⟩
      · intro q pq l
        exact avoid q pq (lt_of_le_of_ne (by omega) (by rintro rfl; contradiction))
      have eq : (T.filter fun p => p < k+1) = T.filter fun p => p < k := by
        ext p
        simp only [mem_filter]
        exact ⟨fun ⟨hp,l⟩ => ⟨hp,lt_of_le_of_ne (by omega) (by rintro rfl; contradiction)⟩,
          fun ⟨hp,l⟩ => ⟨hp,by omega⟩⟩
      rwa [eq]

/-- In a two-colouring one class still has divergent reciprocal sum. -/
lemma keep (A : Set ℕ)
    (h : ∀ B : ℝ, ∃ U : Finset ℕ, ↑U ⊆ A ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p)
    (q a b : ℕ) (ab : a ≠ b) :
    ∃ c ∈ ({a,b} : Set ℕ), ∀ B : ℝ, ∃ U : Finset ℕ,
      ↑U ⊆ {p ∈ A | p % q ≠ c} ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p := by
  by_contra! H
  obtain ⟨x,hx⟩ := H a (by simp)
  obtain ⟨y,hy⟩ := H b (by simp)
  obtain ⟨U,u,hu⟩ := h (x+y)
  have l := hx (U.filter fun p => p % q ≠ a) (by
    intro p hp
    exact ⟨u (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have r := hy (U.filter fun p => ¬ p % q ≠ a) (by
    intro p hp
    exact ⟨u (mem_filter.mp hp).1,by rw [not_not.mp (mem_filter.mp hp).2]; exact ab⟩)
  have m := add_lt_add l r
  rw [sum_filter_add_sum_filter_not] at m
  exact m.not_ge hu

lemma trim (A : Set ℕ)
    (h : ∀ B : ℝ, ∃ U : Finset ℕ, ↑U ⊆ A ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p) (k : ℕ) :
    ∀ B : ℝ, ∃ U : Finset ℕ, ↑U ⊆ {p ∈ A | k ≤ p} ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p := by
  intro B
  obtain ⟨U,u,hu⟩ := h (B + ∑ p ∈ range k, (1 : ℝ) / p)
  refine ⟨U.filter fun p => k ≤ p, fun p hp =>
    ⟨u (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩,?_⟩
  have s : (U.filter fun p => ¬ k ≤ p) ⊆ range k :=
    fun p hp => mem_range.mpr (not_le.mp (mem_filter.mp hp).2)
  have small := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / p)
    s (by intros; positivity)
  have e := sum_filter_add_sum_filter_not U (fun p => k ≤ p) (fun p => (1 : ℝ) / p)
  linarith

/-- A block with two unused positive even residues at each of its primes. -/
lemma block (A : Set ℕ) (ha : ∀ p ∈ A, Nat.Prime p ∧ 11 ≤ p)
    (h : ∀ B : ℝ, ∃ U : Finset ℕ, ↑U ⊆ A ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p) (M : ℝ) :
    ∃ T : Finset ℕ, ↑T ⊆ A ∧ M ≤ (∑ p ∈ T, (1 : ℝ) / p) ∧
      ∀ q ∈ T, ∃ a : ℕ, 0 < a ∧ 4*a < q ∧
        ∀ p ∈ T, (if p % q % 2 = 0 then (p % q + 2) / 4 else 0) ≠ a := by
  obtain ⟨S,sub,heavy⟩ := h (Real.exp (11 * M) * M)
  obtain ⟨T,t,sk,cost⟩ := greedy (fun d => (1 : ℝ) / d) (by intro; positivity)
    S (fun p hp => ha p (sub hp)) (S.sup id + 1)
  have bd : ∀ p ∈ T, p < S.sup id + 1 := fun p hp =>
    Nat.lt_succ_of_le (le_sup (f := id) (t hp))
  refine ⟨T, fun p hp => sub (t hp), ?_, fun p hp => sk p hp (bd p hp)⟩
  rw [filter_true_of_mem bd] at cost
  by_contra! small
  exact (heavy.trans cost).not_gt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left small.le (by norm_num)))
    small (by positivity) (by positivity))

/-- Keep one of the two gaps for each prime in the block during *all*
subsequent stages. The remaining eligible primes still have divergent mass. -/
lemma reserve (A : Set ℕ)
    (h : ∀ B : ℝ, ∃ U : Finset ℕ, ↑U ⊆ A ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p)
    (T : Finset ℕ) (ht : ∀ q ∈ T, ∃ a : ℕ, 0 < a ∧ 4*a < q ∧
      ∀ p ∈ T, (if p % q % 2 = 0 then (p % q + 2) / 4 else 0) ≠ a)
    (D : Finset ℕ) (ds : D ⊆ T) :
    ∃ C : Set ℕ, C ⊆ A ∧
      (∀ B : ℝ, ∃ U : Finset ℕ, ↑U ⊆ C ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p) ∧
      ∀ q ∈ D, ∃ b < q, Even b ∧ ∀ p ∈ (↑T : Set ℕ) ∪ C, p % q ≠ b := by
  induction D using Finset.induction_on with
  | empty => exact ⟨A,Set.Subset.rfl,h,by simp⟩
  | @insert q D _ ih =>
    obtain ⟨C,ca,rich,skip⟩ := ih (Subset.trans (subset_insert _ _) ds)
    obtain ⟨a,ha,aq,miss⟩ := ht q (ds (mem_insert_self ..))
    obtain ⟨b,hb,large⟩ := keep C rich q (4*a-2) (4*a) (by omega)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    refine ⟨{p ∈ C | p % q ≠ b},fun p hp => ca hp.1,large,?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · refine ⟨b,by omega,⟨b/2,by omega⟩,?_⟩
      rintro p (hp | hp)
      · have e := miss p hp
        split at e <;> omega
      · exact hp.2
    obtain ⟨c,l,ev,u⟩ := skip r hr
    exact ⟨c,l,ev,fun p hp => u p (hp.imp_right fun e => e.1)⟩

/-- Any set of primes with divergent reciprocal sum contains a *single*
admissible subset whose reciprocal sum still diverges. At each prime
belonging to the subset the omitted residue can be chosen even. -/
theorem extract (P : Set ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (div : ∀ B : ℝ, ∃ U : Finset ℕ, ↑U ⊆ P ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p) :
    ∃ A : Set ℕ, A ⊆ P ∧ (∀ p ∈ A, 11 ≤ p) ∧
      (∀ q : ℕ, q.Prime → ∃ b < q, Even b ∧ ∀ p ∈ A, p % q ≠ b) ∧
      ∀ B : ℝ, ∃ U : Finset ℕ, ↑U ⊆ A ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p := by
  classical
  let Pool := {C : Set ℕ // C ⊆ {p ∈ P | 11 ≤ p} ∧
      ∀ B : ℝ, ∃ U : Finset ℕ, ↑U ⊆ C ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p}
  let first : Pool := ⟨{p ∈ P | 11 ≤ p},Set.Subset.rfl,trim P div 11⟩
  have step : ∀ (n : ℕ) (C : Pool), ∃ (T : Finset ℕ) (D : Pool),
      ↑T ⊆ C.val ∧ (n : ℝ) ≤ (∑ p ∈ T, (1 : ℝ) / p) ∧
      D.val ⊆ C.val ∧ (∀ p ∈ T, ∀ q ∈ D.val, p < q) ∧
      ∀ q ∈ T, ∃ b < q, Even b ∧ ∀ p ∈ (↑T : Set ℕ) ∪ D.val, p % q ≠ b := by
    intro n C
    obtain ⟨T,t,heavy,miss⟩ := block C.val (fun p u =>
      ⟨hp p (C.property.1 u).1,(C.property.1 u).2⟩) C.property.2 n
    obtain ⟨E,e,rich,avoid⟩ := reserve C.val C.property.2 T miss T Subset.rfl
    let D : Pool := ⟨{p ∈ E | T.sup id + 1 ≤ p},fun p u => C.property.1 (e u.1),
      trim E rich _⟩
    refine ⟨T,D,t,heavy,fun p u => e u.1,?_,?_⟩
    · intro p u q v
      exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := id) u)) v.2
    · intro q u
      obtain ⟨b,l,ev,h⟩ := avoid q u
      exact ⟨b,l,ev,fun p v => h p (v.imp_right fun i => i.1)⟩
  choose T D ok using step
  let C : ℕ → Pool := Nat.rec first (fun n A => D n A)
  have dec : Antitone (fun n => (C n).val) :=
    antitone_nat_of_succ_le fun n => (ok n (C n)).2.2.1
  let F (n : ℕ) := T n (C n)
  let A : Set ℕ := {p | ∃ n, p ∈ F n}
  have sub : A ⊆ {p ∈ P | 11 ≤ p} := by
    rintro p ⟨n,u⟩
    exact (C n).property.1 ((ok n (C n)).1 u)
  refine ⟨A,fun p u => (sub u).1,fun p u => (sub u).2,?_,?_⟩
  · intro q prime
    by_cases h : q ∈ A
    · obtain ⟨n,u⟩ := h
      obtain ⟨b,l,ev,skip⟩ := (ok n (C n)).2.2.2.2 q u
      refine ⟨b,l,ev,?_⟩
      rintro p ⟨m,v⟩
      rcases lt_trichotomy m n with lt | rfl | gt
      · have below : p < q := (ok m (C m)).2.2.2.1 p v q
          (dec (show m+1 ≤ n from lt) ((ok n (C n)).1 u))
        rw [Nat.mod_eq_of_lt below]
        have big := (sub (show p ∈ A from ⟨m,v⟩)).2
        obtain ⟨i,hi⟩ := (hp p (sub (show p ∈ A from ⟨m,v⟩)).1).odd_of_ne_two (by omega)
        obtain ⟨j,hj⟩ := ev
        omega
      · exact skip p (Or.inl v)
      · exact skip p (Or.inr (dec (show n+1 ≤ m from gt) ((ok m (C m)).1 v)))
    · refine ⟨0,prime.pos,⟨0,rfl⟩,fun p u e => h ?_⟩
      have eq : q = p := ((Nat.dvd_prime (hp p (sub u).1)).mp
        (Nat.dvd_of_mod_eq_zero e)).resolve_left prime.ne_one
      rwa [eq]
  · intro B
    obtain ⟨n,l⟩ := exists_nat_gt B
    exact ⟨F n, fun p u => ⟨n,u⟩, l.le.trans (ok n (C n)).2.1⟩

lemma all_primes_heavy : ∀ B : ℝ, ∃ U : Finset ℕ,
    ↑U ⊆ {p : ℕ | p.Prime} ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p := by
  by_contra! H
  obtain ⟨B,hB⟩ := H
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := B) (fun n => ?_) (fun S => ?_)
  · change 0 ≤ _
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · classical
    simp only [Set.indicator, ← sum_filter]
    exact (hB _ (fun p hp => (mem_filter.mp hp).2)).le

/-- Divergence-preserving sieve, proved in H1_holds. -/
def H1 : Prop := ∀ P : Set ℕ, (∀ p ∈ P, Nat.Prime p) →
    (∀ B : ℝ, ∃ U : Finset ℕ, ↑U ⊆ P ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p) →
    ∃ A : Set ℕ, A ⊆ P ∧ (∀ p ∈ A, 11 ≤ p) ∧
      (∀ q : ℕ, q.Prime → ∃ b < q, Even b ∧ ∀ p ∈ A, p % q ≠ b) ∧
      ∀ B : ℝ, ∃ U : Finset ℕ, ↑U ⊆ A ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p

/-- Partial reflections on an infinite admissible set of prime offsets.
Only one finite subfamily per requested mass needs to be reflected. -/
def H2 : Prop := ∀ A : Set ℕ, (∀ p ∈ A, Nat.Prime p ∧ 11 ≤ p) →
    (∀ q : ℕ, q.Prime → ∃ b < q, Even b ∧ ∀ p ∈ A, p % q ≠ b) →
    (∀ B : ℝ, ∃ U : Finset ℕ, ↑U ⊆ A ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p) →
    ∀ M : ℕ, ∃ (n : ℕ) (T : Finset ℕ), ↑T ⊆ A ∧
      (∀ p ∈ T, Nat.Prime (n-p)) ∧ (M : ℚ) ≤ ∑ p ∈ T, (1 : ℚ) / p

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_parts_ii_R2.H2 := by
  intro sieve reflect M N
  obtain ⟨A,s,big,skip,heavy⟩ :=
    sieve {p : ℕ | p.Prime} (fun _ h => h) all_primes_heavy
  obtain ⟨n,T,t,pr,l⟩ := reflect A (fun p a => ⟨s a,big p a⟩) skip heavy (M+N)
  have lo : ∀ p ∈ T, 0 < p := fun p u => lt_of_lt_of_le (by decide) (big p (t u))
  have lt : ∀ p ∈ T, p < n := fun p u => by have := (pr p u).pos; omega
  have card : T.card ≤ n := by
    simpa using card_le_card (show T ⊆ range n from fun p u => mem_range.mpr (lt p u))
  have upper : (∑ p ∈ T, (1 : ℚ) / p) ≤ (T.card : ℚ) := by
    simpa using sum_le_card_nsmul T (fun p => (1 : ℚ) / p) 1
      (fun p u => div_le_self (by norm_num) (by exact_mod_cast lo p u))
  have mn : M + N ≤ T.card := by exact_mod_cast l.trans upper
  refine ⟨n,by omega,le_trans (by exact_mod_cast (Nat.le_add_right M N)) (l.trans ?_)⟩
  let g (p : ℕ) := n - p
  have inj : Set.InjOn g ↑T := by
    intro x hx y hy e
    have hx' := lt x hx
    have hy' := lt y hy
    unfold g at e
    omega
  have sub : T.image g ⊆ (range n).filter Prime := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold g; have := lo q hq; have := lt q hq; omega),
      Nat.prime_iff.mp (pr q hq)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℚ) / ((n : ℚ)-p))
    sub (by
      intro p hp _
      have h : (p : ℚ) < n := by exact_mod_cast mem_range.mp (mem_filter.mp hp).1
      exact div_nonneg (by norm_num) (sub_nonneg.mpr h.le)))
  rw [sum_image inj]
  apply le_of_eq
  refine sum_congr rfl fun p u => ?_
  dsimp [g]
  rw [Nat.cast_sub (lt p u).le, sub_sub_cancel]

theorem H1_holds : H1 := extract

/-- Equivalently, the weighted Goldbach assertion need not assume
admissibility at all when quantified over divergent sets of primes. -/
theorem reflection_iff : H2 ↔ ∀ P : Set ℕ, (∀ p ∈ P, Nat.Prime p) →
    (∀ B : ℝ, ∃ U : Finset ℕ, ↑U ⊆ P ∧ B ≤ ∑ p ∈ U, (1 : ℝ) / p) →
    ∀ M : ℕ, ∃ (n : ℕ) (T : Finset ℕ), ↑T ⊆ P ∧
      (∀ p ∈ T, Nat.Prime (n-p)) ∧ (M : ℚ) ≤ ∑ p ∈ T, (1 : ℚ) / p := by
  constructor
  · intro h P hp div M
    obtain ⟨A,s,big,skip,heavy⟩ := extract P hp div
    obtain ⟨n,T,t,pr,l⟩ := h A (fun p a => ⟨hp p (s a),big p a⟩) skip heavy M
    exact ⟨n,T,t.trans s,pr,l⟩
  · intro h A ha _ div
    exact h A (fun p a => (ha p a).1) div

/-- Full tuples would suffice, even restricted to prime offsets and
without any lower bound on the common translate. -/
theorem of_tuples (tuples : ∀ U : Finset ℕ,
    (∀ p ∈ U, Nat.Prime p) →
    (∀ q : ℕ, q.Prime → ∃ b < q, ∀ p ∈ U, p % q ≠ b) →
    ∃ n : ℕ, ∀ p ∈ U, Nat.Prime (n-p)) : H2 := by
  intro A ha avoid div M
  obtain ⟨U,u,heavy⟩ := div M
  obtain ⟨n,h⟩ := tuples U (fun p hp => (ha p (u hp)).1) (by
    intro q pq
    obtain ⟨b,l,_,skip⟩ := avoid q pq
    exact ⟨b,l,fun p hp => skip p (u hp)⟩)
  refine ⟨n,U,u,h,?_⟩
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact heavy

end OMA.R_Erdos950_erdos_950_parts_ii_R2_H2_R2
