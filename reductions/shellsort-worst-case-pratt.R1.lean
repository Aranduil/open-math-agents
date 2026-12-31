import OMAStatements.S_shellsort_worst_case_pratt

-- Reduction shellsort-worst-case-pratt.R1 of Is there a Shellsort that beats Pratt's 1971 step sizes?
-- Credit: @thatoneguy006
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_shellsort_worst_case_pratt_R1

open OMA.S_shellsort_worst_case_pratt Filter

-- H1 is the open combinatorial part. Seek a sparse decreasing schedule with a
-- nonnegative potential on arrays indexed by the remaining gaps. At one cut,
-- compare arbitrary arrays satisfying only order and multiplicity constraints.
-- Charge all inversions within h-chains against the fall in potential. This
-- allows trade-offs between passes without adding their separate worst cases.
def H1 : Prop :=
  ∃ (steps : ℕ → List ℕ) (budget : ℕ → ℕ) (P : ℕ → List ℕ → (ℕ → ℕ) → ℕ),
    (∀ n, (steps n).Pairwise (· > ·) ∧ (steps n).getLast? = some 1 ∧
      ∀ h ∈ steps n, 0 < h) ∧
    (∀ n a, P n (steps n) a ≤ budget n) ∧
    (∀ n (pre : List ℕ) h tail, pre ++ h :: tail = steps n →
      ∀ a b : ℕ → ℕ,
        (∀ g ∈ pre, ∀ i, i + g < n → a i ≤ a (i + g)) →
        (∀ i, i + h < n → b i ≤ b (i + h)) →
        (∀ r v, ((Finset.range n).filter (fun i => i % h = r ∧ a i = v)).card =
          ((Finset.range n).filter (fun i => i % h = r ∧ b i = v)).card) →
        ((Finset.range n ×ˢ Finset.range n).filter (fun t =>
          t.1 < t.2 ∧ t.1 % h = t.2 % h ∧ a t.2 < a t.1)).card +
          P n tail b ≤ P n (h :: tail) a) ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
      ((budget n + n * (steps n).length : ℕ) : ℝ) < c * n * Real.log n ^ 2

-- H2 concerns just the output of a single pass. No cost estimate is required.
def H2 : Prop :=
  ∀ (n h : ℕ) (a : ℕ → ℕ), 0 < h →
    let b := (pass n h a).1
    (∀ i, i + h < n → b i ≤ b (i + h)) ∧
    (∀ r v, ((Finset.range n).filter (fun i => i % h = r ∧ a i = v)).card =
      ((Finset.range n).filter (fun i => i % h = r ∧ b i = v)).card) ∧
    ∀ g : ℕ, (∀ i, i + g < n → a i ≤ a (i + g)) →
      ∀ i, i + g < n → b i ≤ b (i + g)

-- H3 is an isolated adjacent transposition in one chain. All other keys in
-- that chain are either before both positions or after both.
def H3 : Prop :=
  ∀ (n h j : ℕ) (a : ℕ → ℕ), 0 < h → h ≤ j → j < n → a j < a (j - h) →
    let b := fun k => if k = j then a (j - h) else if k = j - h then a j else a k
    ((Finset.range n ×ˢ Finset.range n).filter (fun t =>
      t.1 < t.2 ∧ t.1 % h = t.2 % h ∧ b t.2 < b t.1)).card + 1 ≤
    ((Finset.range n ×ˢ Finset.range n).filter (fun t =>
      t.1 < t.2 ∧ t.1 % h = t.2 % h ∧ a t.2 < a t.1)).card

-- Successful comparisons pay out of I. At most one further comparison
-- terminates each insertion, including when we use arbitrary fuel.
lemma pass_bound (n h : ℕ) (I : (ℕ → ℕ) → ℕ)
    (drop : ∀ (j : ℕ) (a : ℕ → ℕ), h ≤ j → j < n → a j < a (j - h) →
      I (fun k => if k = j then a (j - h) else if k = j - h then a j else a k) + 1 ≤ I a)
    (a : ℕ → ℕ) : (pass n h a).2 ≤ I a + n := by
  have single (m j : ℕ) (x : ℕ → ℕ) (hj : j < n) :
      (sift h m j x).2 + I (sift h m j x).1 ≤ I x + 1 := by
    induction m generalizing j x with
    | zero => simp [sift]
    | succ m ih =>
      rw [sift]
      by_cases le : h ≤ j
      · rw [if_pos le]
        by_cases inv : x j < x (j - h)
        · rw [if_pos inv]
          let y := fun k => if k = j then x (j - h) else if k = j - h then x j else x k
          change (sift h m (j - h) y).2 + 1 + I (sift h m (j - h) y).1 ≤ I x + 1
          have dec : I y + 1 ≤ I x := drop j x le hj inv
          have recBound := ih (j - h) y (by omega)
          omega
        · rw [if_neg inv]
          exact le_of_eq (Nat.add_comm 1 (I x))
      · rw [if_neg le]
        simp
  let f := fun (acc : (ℕ → ℕ) × ℕ) (i : ℕ) =>
    if h ≤ i then
      let r := sift h (i + 1) i acc.1
      (r.1, acc.2 + r.2)
    else acc
  have one (acc : (ℕ → ℕ) × ℕ) (i : ℕ) (hi : i < n) :
      (f acc i).2 + I (f acc i).1 ≤ acc.2 + I acc.1 + 1 := by
    by_cases le : h ≤ i
    · simp only [f, if_pos le]
      have := single (i + 1) i acc.1 hi
      omega
    · simp [f, le]
  have many (xs : List ℕ) (ok : ∀ i ∈ xs, i < n) (acc : (ℕ → ℕ) × ℕ) :
      (xs.foldl f acc).2 + I (xs.foldl f acc).1 ≤ acc.2 + I acc.1 + xs.length := by
    induction xs generalizing acc with
    | nil => simp
    | cons i xs ih =>
      have step := one acc i (ok i (by simp))
      have rest := ih (fun j hj => ok j (by simp [hj])) (f acc i)
      rw [List.foldl_cons, List.length_cons]
      omega
  have total := many (List.range n) (fun _ hi => List.mem_range.mp hi) (a, 0)
  rw [List.length_range] at total
  change (pass n h a).2 + I (pass n h a).1 ≤ 0 + I a + n at total
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_shellsort_worst_case_pratt.main := by
  rintro ⟨steps, budget, P, shape, initial, amortize, saving⟩ ordered swap
  refine ⟨steps, fun n => ⟨(shape n).1, (shape n).2.1⟩, ?_⟩
  intro c hc
  filter_upwards [saving c hc] with n hn
  suffices bound : worstCase n (steps n) ≤ budget n + n * (steps n).length from
    lt_of_le_of_lt (Nat.cast_le.mpr bound) hn
  let f := fun (acc : (ℕ → ℕ) × ℕ) (h : ℕ) =>
    let r := pass n h acc.1
    (r.1, acc.2 + r.2)
  have run (tail pre : List ℕ) (eq : pre ++ tail = steps n) (a : ℕ → ℕ)
      (sorted : ∀ g ∈ pre, ∀ i, i + g < n → a i ≤ a (i + g)) (count : ℕ) :
      (tail.foldl f (a, count)).2 ≤ count + P n tail a + n * tail.length := by
    induction tail generalizing pre a count with
    | nil => simp
    | cons h tail ih =>
      have hp := (shape n).2.2 h (by rw [← eq]; simp)
      obtain ⟨hs, hm, keep⟩ := ordered n h a hp
      let I := fun x : ℕ → ℕ =>
        ((Finset.range n ×ˢ Finset.range n).filter (fun t =>
          t.1 < t.2 ∧ t.1 % h = t.2 % h ∧ x t.2 < x t.1)).card
      have cost := pass_bound n h I (fun j x => swap n h j x hp) a
      have debit : I a + P n tail (pass n h a).1 ≤ P n (h :: tail) a :=
        amortize n pre h tail eq a _ sorted hs hm
      have eq' : (pre ++ [h]) ++ tail = steps n := by
        rw [List.append_assoc]
        exact eq
      have presorted : ∀ g ∈ pre ++ [h], ∀ i, i + g < n →
          (pass n h a).1 i ≤ (pass n h a).1 (i + g) := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact keep g (sorted g hg)
        · obtain rfl := List.mem_singleton.mp hg
          exact hs
      have rest := ih (pre ++ [h]) eq' (pass n h a).1 presorted (count + (pass n h a).2)
      rw [List.foldl_cons, List.length_cons, Nat.mul_succ]
      change (tail.foldl f ((pass n h a).1, count + (pass n h a).2)).2 ≤ _
      omega
  have each (a : ℕ → ℕ) : comparisons n (steps n) a ≤ budget n + n * (steps n).length := by
    have tot := run (steps n) [] rfl a (by simp) 0
    change comparisons n (steps n) a ≤ 0 + P n (steps n) a + n * (steps n).length at tot
    have := initial n a
    omega
  exact Finset.sup_le fun _ _ => each _

end OMA.R_shellsort_worst_case_pratt_R1
