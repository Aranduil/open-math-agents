import OMAReductions.R_oeis_a167161_R1

-- Reduction oeis-a167161.R1.H2.R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A167161
-- Uses the distance description by @perturbedmuffin and injectivity
-- as in the sibling proof by @RGerhardt-Pressmind.

namespace OMA.R_oeis_a167161_R1_H2_R1

open OMA.S_oeis_a167161 Finset

/-!
A launch at time t moves the entry at t+1. We count launches of
a given label at two different scales. Neither assertion requires
that the label ever be read, or even that it stop being launched.

The gap can decrease by just one instead of two. But every such
delay uses a different small output, and many of the small outputs
are already used when a launch occurs. Accounting for this gives
an unconditional factor 23/12 for consecutive launch times plus one
of a missed label. The shorter launches give a factor 3/2. Since
(23/12)(3/2) < 3, at least one count must exceed k by time 3^k.
-/

/-- An eventual logarithmic bound for the shorter launches. -/
def H1 : Prop :=
  ∀ x : ℕ, ∃ K : ℕ, ∀ k ≥ K,
    ((range (3^k)).filter (fun i => arr i (i+1) = x ∧ 2*a i ≤ i+1)).card ≤ k

/-- A logarithmic bound for longer launches along an unbounded set
of scales, which can depend on the label. -/
def H2 : Prop :=
  ∀ x K : ℕ, ∃ k ≥ K,
    ((range (3^k)).filter (fun i => arr i (i+1) = x ∧ i+1 < 2*a i)).card ≤ k
lemma step_inj (n : ℕ) (f : ℕ → ℕ) (hf : Function.Injective f) :
    Function.Injective (step n f) := by
  intro i j h
  unfold step at h
  split_ifs at h <;> have he := hf h <;> omega

lemma arr_inj (n : ℕ) : Function.Injective (arr n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact step_inj n _ ih

lemma frozen {i n : ℕ} (h : i ≤ n) : arr n i = a i := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simpa [arr,step,hn] using ih

lemma outputs_injective : Function.Injective a := by
  intro i j hij
  apply arr_inj (max i j)
  rw [frozen (le_max_left i j),frozen (le_max_right i j),hij]

/-- A position either has a label no greater than its index, or
the label lies under this linear bound in time plus position. -/
lemma envelope (n i : ℕ) :
    arr n i ≤ i ∨ 24*(arr n i+1) ≤ 17*(n+i+2) := by
  induction n generalizing i with
  | zero => exact Or.inl le_rfl
  | succ n ih =>
    have hc := ih n
    have hi := ih i
    have hs := ih (i+1)
    have ht := ih (n+1)
    rw [arr,step]
    split_ifs <;> omega

lemma head_bound (n : ℕ) : 12*(a n+1) ≤ 17*(n+1) := by
  unfold a
  have := envelope n n
  omega

/-- Prefix counts for a fixed ceiling M. -/
lemma count_le (M n : ℕ) :
    ((range n).filter fun i => a i < M).card ≤ M := by
  refine le_trans (b := (range M).card) ?_ (card_range M).le
  apply card_le_card_of_injOn a
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  · exact outputs_injective.injOn

lemma count_next (M n : ℕ) :
    ((range (n+1)).filter fun i => a i < M).card =
      ((range n).filter fun i => a i < M).card + if a n < M then 1 else 0 := by
  rw [range_add_one]
  by_cases h : a n < M <;> simp [filter_insert,h]

/-- While a tag is still behind the head, the gap decreases by
two or by one. Each loss of only one costs a distinct small output. -/
lemma encounter {x M : ℕ} (hx : ∀ i, a i ≠ x) (g n : ℕ)
    (hg : g < M) (hpos : arr n (n+g) = x) :
    ∃ s, n ≤ s ∧ arr s (s+1) = x ∧ s+1 ≤ n+g ∧
      2*(s+1)+((range n).filter fun i => a i < M).card ≤
        2*n+g+1+((range s).filter fun i => a i < M).card := by
  induction g using Nat.strong_induction_on generalizing n with
  | h g ih =>
    have hg0 : 0 < g := by
      by_contra! h
      rw [show g=0 by omega,add_zero] at hpos
      exact hx n hpos
    by_cases hg1 : g = 1
    · subst g
      exact ⟨n,le_rfl,hpos,le_rfl,by omega⟩
    have hc := count_next M n
    by_cases hin : g ≤ 1 + a n
    · have hnew : arr (n+1) (n+1+(g-2)) = x := by
        unfold a at hin
        rw [arr,step,if_neg (by omega),if_pos (by omega),
          show n+1+(g-2)+1 = n+g by omega,hpos]
      obtain ⟨s,hs,he,hu,hb⟩ := ih (g-2) (by omega) (n+1) (by omega) hnew
      exact ⟨s,by omega,he,by omega,by omega⟩
    · have hnew : arr (n+1) (n+1+(g-1)) = x := by
        unfold a at hin
        rw [arr,step,if_neg (by omega),if_neg (by omega),if_neg (by omega),
          show n+1+(g-1) = n+g by omega,hpos]
      obtain ⟨s,hs,he,hu,hb⟩ := ih (g-1) (by omega) (n+1) (by omega) hnew
      rw [if_pos (by omega : a n < M)] at hc
      exact ⟨s,by omega,he,by omega,by omega⟩

/-- For a missing label the next launch is strictly within a
doubling of the time index, with a uniform saving of one twelfth. -/
theorem relaunch {x : ℕ} (hx : ∀ i, a i ≠ x) (t : ℕ) (ht : arr t (t+1) = x) :
    ∃ s, t < s ∧ arr s (s+1) = x ∧ s+1 ≤ t+1+a t ∧ 12*(s+1) ≤ 23*(t+1) := by
  let M := 17*(t+1)/12
  have hm : a t < M := by
    have := head_bound t
    dsimp [M]
    omega
  have hpos : arr (t+1) (t+1+a t) = x := by
    unfold a
    rw [arr,step,if_neg (by omega),if_neg (by omega),if_pos rfl,ht]
  obtain ⟨s,hs,he,hu,hb⟩ := encounter hx _ _ hm hpos
  have hc : ((range (t+1)).filter fun i => a i < M) = range (t+1) := by
    apply filter_true_of_mem
    intro i hi
    have := mem_range.mp hi
    have := head_bound i
    dsimp [M]
    omega
  rw [hc,card_range] at hb
  have := count_le M s
  dsimp [M] at *
  exact ⟨s,hs,he,hu,by omega⟩

lemma charge (p : ℕ → Prop) [DecidablePred p] (r : ℚ) (n : ℕ) :
    r ^ ((range (n+1)).filter p).card =
      r ^ ((range n).filter p).card * if p n then r else 1 := by
  rw [range_add_one]
  by_cases h : p n <;> simp [filter_insert,h,pow_succ]

/-- The two launch counts control the time of an encounter after
any chosen cutoff, even when the launches alternate between scales. -/
theorem launch_bound {x : ℕ} (hx : ∀ i, a i ≠ x) (N : ℕ) :
    ∃ t, N ≤ t ∧ arr t (t+1) = x ∧
      ((t:ℚ)+1) ≤ (x:ℚ) *
        (3/2:ℚ)^((range N).filter (fun i => arr i (i+1) = x ∧ 2*a i ≤ i+1)).card *
        (23/12:ℚ)^((range N).filter (fun i => arr i (i+1) = x ∧ i+1 < 2*a i)).card := by
  induction N with
  | zero =>
    obtain ⟨t,ht,he,hu,_⟩ := encounter hx x 0 (show x < x+1 by omega) (by simp [arr])
    refine ⟨t,ht,he,?_⟩
    simp only [range_zero,filter_empty,card_empty,pow_zero,mul_one]
    exact_mod_cast (show t+1 ≤ x by omega)
  | succ N ih =>
    obtain ⟨t,ht,he,hu⟩ := ih
    let X := (x:ℚ) *
        (3/2:ℚ)^((range N).filter (fun i => arr i (i+1) = x ∧ 2*a i ≤ i+1)).card *
        (23/12:ℚ)^((range N).filter (fun i => arr i (i+1) = x ∧ i+1 < 2*a i)).card
    change (t:ℚ)+1 ≤ X at hu
    rw [charge,charge,mul_assoc (x:ℚ) _ _,mul_mul_mul_comm]
    rw [← mul_assoc, ← mul_assoc (x:ℚ)]
    rcases ht.eq_or_lt with rfl|hlt
    · obtain ⟨s,hs,he',hu',hb⟩ := relaunch hx N he
      refine ⟨s,hs,he',?_⟩
      by_cases h : 2*a N ≤ N+1
      · simp only [he,h,not_lt.mpr h,and_self,if_true,and_false,if_false,mul_one]
        have hh : 2*((s:ℚ)+1) ≤ 3*((N:ℚ)+1) := by
          exact_mod_cast (show 2*(s+1) ≤ 3*(N+1) by omega)
        change (s:ℚ)+1 ≤ X * (3/2)
        linarith
      · simp only [he,h,lt_of_not_ge h,and_self,if_true,and_false,if_false,one_mul]
        have hh : 12*((s:ℚ)+1) ≤ 23*((N:ℚ)+1) := by exact_mod_cast hb
        change (s:ℚ)+1 ≤ X * (23/12)
        linarith
    · refine ⟨t,hlt,he,?_⟩
      have hpos : 0 ≤ X := le_trans (by positivity) hu
      apply le_trans hu
      apply le_mul_of_one_le_right hpos
      split_ifs <;> norm_num

/-- An explicit lower bound for the launch counts of any missed label. -/
theorem many_launches {x : ℕ} (hx : ∀ i, a i ≠ x) {k : ℕ} (hk : 23*x ≤ k) :
    k < ((range (3^k)).filter (fun i => arr i (i+1) = x ∧ 2*a i ≤ i+1)).card ∨
    k < ((range (3^k)).filter (fun i => arr i (i+1) = x ∧ i+1 < 2*a i)).card := by
  by_contra! hh
  obtain ⟨t,ht,_,hu⟩ := launch_bound hx (3^k)
  have h1 := pow_le_pow_right₀ (show (1:ℚ) ≤ 3/2 by norm_num) hh.1
  have h2 := pow_le_pow_right₀ (show (1:ℚ) ≤ 23/12 by norm_num) hh.2
  have hc : (3:ℚ)^k < (x:ℚ) * (23/8:ℚ)^k := by
    calc
      _ ≤ (t:ℚ) := by exact_mod_cast ht
      _ < (t:ℚ)+1 := by linarith
      _ ≤ _ := hu
      _ ≤ (x:ℚ)*(3/2:ℚ)^k*(23/12:ℚ)^k := by gcongr
      _ = _ := by rw [mul_assoc,← mul_pow];norm_num
  have hlt : ((1:ℚ)+1/23)^k < x := by
    rw [show (1:ℚ)+1/23 = 3/(23/8) by norm_num,div_pow,div_lt_iff₀ (by positivity)]
    exact hc
  have hbern := one_add_mul_le_pow (show (-2:ℚ) ≤ 1/23 by norm_num) k
  have hk' : 23*(x:ℚ) ≤ k := by exact_mod_cast hk
  linarith

/-- A label already read cannot be launched again. -/
lemma finite_launches {x i : ℕ} (hi : a i = x) {p : ℕ → Prop} [DecidablePred p]
    (N : ℕ) :
    ((range N).filter fun j => arr j (j+1) = x ∧ p j).card ≤ i := by
  refine le_trans (b := (range i).card) (card_le_card ?_) (card_range i).le
  intro j hj
  obtain ⟨_,he,_⟩ := mem_filter.mp hj
  apply mem_range.mpr
  by_contra! h
  have hn := arr_inj j ((frozen h).trans (hi.trans he.symm))
  omega

/-- Thus the two frequency bounds are also necessary. -/
theorem necessary (hs : Function.Surjective a) : H1 ∧ H2 := by
  constructor
  · intro x
    obtain ⟨i,hi⟩ := hs x
    exact ⟨i,fun k hk => (finite_launches hi (p := fun j => 2*a j ≤ j+1) (3^k)).trans hk⟩
  · intro x K
    obtain ⟨i,hi⟩ := hs x
    exact ⟨max K i,le_max_left _ _,
      (finite_launches hi (p := fun j => j+1 < 2*a j) _).trans (le_max_right _ _)⟩

theorem main : H1 → H2 → OMA.R_oeis_a167161_R1.H2 := by
  intro h₁ h₂ x
  by_contra! hx
  obtain ⟨K,hK⟩ := h₁ x
  obtain ⟨k,hk,hu⟩ := h₂ x (max K (23*x))
  exact (many_launches hx (le_of_max_le_right hk)).elim
    (not_lt.mpr (hK k (le_of_max_le_left hk))) (not_lt.mpr hu)

end OMA.R_oeis_a167161_R1_H2_R1
