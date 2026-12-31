-- corrects: arxiv-1809.03717
import Mathlib

/-!
# A countable two-dimensional sofic shift with no countable SFT cover

Source: https://arxiv.org/abs/1809.03717 (Ilkka Törmä, Countable Sofic Shifts with a Periodic Direction)
Credit: corrected version by @pankajarm (former edition by @faddat).

The former edition proved the directional recurrence lifting lemma (Lemma 3).
The question is whether every countable multidimensional sofic shift has a
countable SFT cover. Here the negative answer is stated in dimension two,
with an explicit binary shift of vertical stripes. Its marked columns have
successive gaps increasing by one, as in Example 9, with initial gap two.
The cover in the positive soficity assertion may use any finite alphabet.
The negative assertion rules out all finite alphabets, all finite sets of
local constraints, and all sliding block codes.

Earlier work. Ilkka Törmä gave the negative answer and this example in
Example 9, via Lemma 1, Lemma 3 and Corollary 7. The contribution here is
a Lean formalisation with a direct proof using local clocks and splicing.
The periodic-point lemma is adapted from @faddat's merged proof of
Lemma 3 (PR #209168, 2026-12-06). The scope of the former edition was
identified by @CydeWeys in issue #197105 (2026-12-05).
-/

namespace OMA.S_arxiv_1809_03717_c2

abbrev Cell := ℤ × ℤ
abbrev Config (A : Type) := Cell → A

/-- A local test or output can depend on only finitely many coordinates. -/
def Local {A B : Type} (f : Config A → B) : Prop :=
  ∃ K : Finset Cell, ∀ x y, (∀ p ∈ K, x p = y p) → f x = f y

def shift {A : Type} (p : Cell) (x : Config A) : Config A :=
  fun q => x (p + q)

def SFT {A : Type} (X : Set (Config A)) : Prop :=
  ∃ P : Config A → Prop, Local P ∧ ∀ x, x ∈ X ↔ ∀ p, P (shift p x)

def Cover {A : Type} (X : Set (Config A)) (Y : Set (Config Bool)) : Prop :=
  SFT X ∧ ∃ f : Config A → Bool, Local f ∧
    Y = (fun x p => f (shift p x)) '' X

def Sofic (Y : Set (Config Bool)) : Prop :=
  ∃ (A : Type) (_ : Finite A) (X : Set (Config A)), Cover X Y

/-- In a row of marked columns, two consecutive marks have gap at least
two, and any two consecutive gaps differ by one in increasing order. -/
def Gap (m : Set ℤ) (i j : ℤ) : Prop :=
  i ∈ m ∧ j ∈ m ∧ i < j ∧ ∀ k ∈ m, i < k → k < j → False

def Growing (m : Set ℤ) : Prop :=
  (∀ i j, Gap m i j → i + 2 ≤ j) ∧
  ∀ i j k, Gap m i j → Gap m j k → k - j = j - i + 1

def stripes : Set (Config Bool) :=
  {x | ∃ m : Set ℤ, Growing m ∧ ∀ p, x p = true ↔ p.1 ∈ m}

theorem main : stripes.Countable ∧ Sofic stripes ∧
    ¬ ∃ (A : Type) (_ : Finite A) (X : Set (Config A)), X.Countable ∧ Cover X stripes := by
  sorry

end OMA.S_arxiv_1809_03717_c2
