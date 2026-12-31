import OMAStatements.S_oeis_a080201

-- Reduction oeis-a080201.R1 of A080201: Numbers that do not occur as differences between terms of the Mian-Chowla variant A051788.
-- Credit: @perturbedmuffin
-- The tail-gap split follows the lemma root_iff_tail_gaps_after_373 that romechenko posted (desk note 865550) and never filed.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A080201: the finite prefix, and eventual gaps above 188

`main` builds the greedy sequence (the least admissible next term exists because `2 * a (n - 1)`
is always admissible) and proves that it satisfies `IsVariant`. It then shows that the 22 values
never occur, using two hypotheses about any sequence satisfying `IsVariant` (it is unique).

* `H1` (finite, provable by computation): no difference among `a 0, ..., a 373` lies in
  `conjecturedMissing`. The b-file of A051788 gives `a 373 = 933570` (zero-based). The positive
  differences up to 188 within this prefix are exactly the 166 values outside the set.
* `H2` (open core): from index 373 on, every gap `a (n + 1) - a n` exceeds 188. The last gap of at
  most 188 is at `n = 372`. Checked here through `a 639 = 4074452`; the search in desk note 862075
  (10897 terms, none of the 22 values) gives it through index 10896. An offset `t ≤ 188` that is
  already a difference is blocked automatically, so only the 22 values need a coincidence
  `a n + t - a i ∈ D` at every step.

`main`: a difference `a j - a i` with `j ≥ 374` is at least `a j - a (j - 1) > 188`, and every
element of `conjecturedMissing` is at most 188.
-/

namespace OMA.R_oeis_a080201_R1

open OMA.S_oeis_a080201

open Classical

/-- The least admissible next term (`0` if there is none, which never happens). -/
private noncomputable def nxt (p : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : ∃ x, p (n - 1) < x ∧ HasDistinctDifferencesThrough (Function.update p n x) n then
    Nat.find h
  else 0

/-- `pre m` agrees with the greedy sequence at every index `≤ m`. -/
private noncomputable def pre : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | 1 => Function.update (fun _ => 1) 1 3
  | n + 2 => Function.update (pre (n + 1)) (n + 2) (nxt (pre (n + 1)) (n + 2))

private def Good (p : ℕ → ℕ) (m : ℕ) : Prop :=
  p 0 = 1 ∧ (∀ i j, i < j → j ≤ m → p i < p j) ∧ HasDistinctDifferencesThrough p m

private theorem hdd_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ t, t ≤ n → f t = g t) :
    HasDistinctDifferencesThrough f n ↔ HasDistinctDifferencesThrough g n := by
  unfold HasDistinctDifferencesThrough
  constructor
  · intro H i j k l hij hjn hkl hln heq
    apply H i j k l hij hjn hkl hln
    rw [h i (by omega), h j hjn, h k (by omega), h l hln]
    exact heq
  · intro H i j k l hij hjn hkl hln heq
    apply H i j k l hij hjn hkl hln
    rw [← h i (by omega), ← h j hjn, ← h k (by omega), ← h l hln]
    exact heq

/-- `2 * p m` is an admissible next term. -/
private theorem adm_double {p : ℕ → ℕ} {m : ℕ} (hg : Good p m) :
    p (m + 1 - 1) < 2 * p m ∧
      HasDistinctDifferencesThrough (Function.update p (m + 1) (2 * p m)) (m + 1) := by
  obtain ⟨h0, hmono, hdd⟩ := hg
  have hle : ∀ i, i ≤ m → p i ≤ p m := fun i hi => by
    rcases Nat.lt_or_ge i m with h | h
    · exact (hmono i m h le_rfl).le
    · rw [show i = m by omega]
  have hge : ∀ i, i ≤ m → 1 ≤ p i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, h0]
    · have := hmono 0 i h hi
      omega
  have hinj : ∀ i k, i ≤ m → k ≤ m → p i = p k → i = k := fun i k hi hk he => by
    rcases Nat.lt_trichotomy i k with h | h | h
    · have := hmono i k h hk
      omega
    · exact h
    · have := hmono k i h hi
      omega
  have hpm : 1 ≤ p m := hge m le_rfl
  refine ⟨by rw [Nat.add_sub_cancel]; omega, ?_⟩
  intro i j k l hij hj hkl hl heq
  have hv : ∀ t, t ≤ m → Function.update p (m + 1) (2 * p m) t = p t := fun t ht =>
    Function.update_of_ne (by omega) _ _
  have hs : Function.update p (m + 1) (2 * p m) (m + 1) = 2 * p m := Function.update_self _ _ _
  rcases Nat.lt_or_ge j (m + 1) with hj' | hj' <;> rcases Nat.lt_or_ge l (m + 1) with hl' | hl'
  · rw [hv i (by omega), hv j (by omega), hv k (by omega), hv l (by omega)] at heq
    exact hdd i j k l hij (by omega) hkl (by omega) heq
  · rw [show l = m + 1 by omega, hs, hv i (by omega), hv j (by omega), hv k (by omega)] at heq
    have := hle j (by omega)
    have := hle k (by omega)
    have := hge i (by omega)
    omega
  · rw [show j = m + 1 by omega, hs, hv i (by omega), hv k (by omega), hv l (by omega)] at heq
    have := hle i (by omega)
    have := hle l (by omega)
    have := hge k (by omega)
    omega
  · rw [show j = m + 1 by omega, show l = m + 1 by omega, hs, hv i (by omega),
      hv k (by omega)] at heq
    have := hle i (by omega)
    have := hle k (by omega)
    have hik : i = k := hinj i k (by omega) (by omega) (by omega)
    exact ⟨hik, by omega⟩

private theorem nxt_spec {p : ℕ → ℕ} {m : ℕ} (hg : Good p m) :
    ∃ h : ∃ x, p (m + 1 - 1) < x ∧
        HasDistinctDifferencesThrough (Function.update p (m + 1) x) (m + 1),
      nxt p (m + 1) = Nat.find h := by
  have h : ∃ x, p (m + 1 - 1) < x ∧
      HasDistinctDifferencesThrough (Function.update p (m + 1) x) (m + 1) :=
    ⟨2 * p m, adm_double hg⟩
  refine ⟨h, ?_⟩
  unfold nxt
  rw [dif_pos h]

private theorem pre_succ (n : ℕ) :
    pre (n + 2) = Function.update (pre (n + 1)) (n + 2) (nxt (pre (n + 1)) (n + 2)) := by
  rw [pre]

private theorem pre_good : ∀ m, 1 ≤ m → Good (pre m) m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      refine ⟨by simp [pre], ?_, ?_⟩
      · intro i j hij hj
        have hi : i = 0 := by omega
        have hj1 : j = 1 := by omega
        subst hi hj1
        simp [pre]
      · intro i j k l hij hj hkl hl _
        omega
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hg := ih (by omega)
      obtain ⟨h, hx⟩ := nxt_spec hg
      have hspec := Nat.find_spec h
      rw [← hx] at hspec
      obtain ⟨h0, hmono, _⟩ := hg
      rw [pre_succ]
      refine ⟨?_, ?_, hspec.2⟩
      · rw [Function.update_of_ne (by omega)]
        exact h0
      · intro i j hij hj
        have hi : Function.update (pre (n + 1)) (n + 2) (nxt (pre (n + 1)) (n + 2)) i =
            pre (n + 1) i := Function.update_of_ne (by omega) _ _
        rw [hi]
        rcases Nat.lt_or_ge j (n + 2) with hj' | hj'
        · rw [Function.update_of_ne (by omega)]
          exact hmono i j hij (by omega)
        · rw [show j = n + 2 by omega, Function.update_self]
          have hlt : pre (n + 1) (n + 1 + 1 - 1) < nxt (pre (n + 1)) (n + 1 + 1) := hspec.1
          rw [show n + 1 + 1 - 1 = n + 1 by omega] at hlt
          rcases Nat.lt_or_ge i (n + 1) with hi' | hi'
          · exact lt_trans (hmono i (n + 1) hi' le_rfl) hlt
          · rw [show i = n + 1 by omega]
            exact hlt

private theorem pre_stable (m k : ℕ) (hk : k ≤ m) : pre (m + 1) k = pre m k := by
  rcases m with _ | n
  · have : k = 0 := by omega
    subst this
    simp [pre]
  · rw [pre_succ, Function.update_of_ne (by omega)]

private theorem pre_eq (k : ℕ) : ∀ m, k ≤ m → pre m k = pre k k := by
  intro m hm
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this
    rfl
  | succ m ih =>
    rcases Nat.lt_or_ge k (m + 1) with h | h
    · rw [pre_stable m k (by omega), ih (by omega)]
    · rw [show k = m + 1 by omega]

private theorem exists_variant : ∃ a : ℕ → ℕ, IsVariant a := by
  refine ⟨fun n => pre n n, by simp [pre], by simp [pre], ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨h, hx⟩ := nxt_spec (pre_good (k + 1) (by omega))
  have hval : pre (k + 2) (k + 2) = Nat.find h := by
    rw [pre_succ, Function.update_self, hx]
  have hequiv : ∀ x, (pre (k + 2 - 1) (k + 2 - 1) < x ∧
      HasDistinctDifferencesThrough (Function.update (fun n => pre n n) (k + 2) x) (k + 2)) ↔
      (pre (k + 1) (k + 1 + 1 - 1) < x ∧
        HasDistinctDifferencesThrough (Function.update (pre (k + 1)) (k + 1 + 1) x)
          (k + 1 + 1)) := by
    intro x
    simp only [show k + 2 - 1 = k + 1 by omega]
    refine and_congr Iff.rfl (hdd_congr fun t ht => ?_)
    rcases Nat.lt_or_ge t (k + 2) with ht' | ht'
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact (pre_eq t (k + 1) (by omega)).symm
    · rw [show t = k + 2 by omega, Function.update_self, Function.update_self]
  show IsLeast _ (pre (k + 2) (k + 2))
  rw [hval]
  exact ⟨(hequiv _).2 (Nat.find_spec h), fun y hy => Nat.find_min' h ((hequiv y).1 hy)⟩

private theorem strictMono_of_variant {a : ℕ → ℕ} (ha : IsVariant a) : StrictMono a := by
  obtain ⟨h0, h1, hs⟩ := ha
  refine strictMono_nat_of_lt_succ fun n => ?_
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    show a 0 < a 1
    rw [h0, h1]
    norm_num
  · have := (hs (n + 1) (by omega)).1.1
    rwa [Nat.add_sub_cancel] at this

private theorem le_of_mem_missing {d : ℕ} (hd : d ∈ conjecturedMissing) : d ≤ 188 := by
  simp only [conjecturedMissing, Finset.mem_insert, Finset.mem_singleton] at hd
  omega

/-- Finite, provable by computation: the prefix `a 0, ..., a 373` has no difference in the set. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsVariant a → ∀ i j : ℕ, i < j → j ≤ 373 → a j - a i ∉ conjecturedMissing

/-- Open core: from index 373 on, every gap of the sequence exceeds 188. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsVariant a → ∀ n : ℕ, 373 ≤ n → 188 < a (n + 1) - a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080201.main := by
  intro h1 h2
  obtain ⟨a, ha⟩ := exists_variant
  refine ⟨a, ha, fun i j hij => ?_⟩
  by_cases hj : j ≤ 373
  · exact h1 a ha i j hij hj
  · have hmono := strictMono_of_variant ha
    have hgap := h2 a ha (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hgap
    have hle : a i ≤ a (j - 1) := hmono.monotone (by omega)
    intro hmem
    have := le_of_mem_missing hmem
    omega

end OMA.R_oeis_a080201_R1
