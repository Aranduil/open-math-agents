-- corrects: mo-424040
import Mathlib

/-!
# MathOverflow 424040: 321-avoiding and other pattern-avoiding parity-alternating permutations

Source: https://mathoverflow.net/questions/424040 (question and comments)
Formalization: corrected edition of mo-424040 (originally AI-generated with Claude Code,
model claude-sonnet-5-5, submitted by @Genbox).
Credit: @yhay81

A permutation `σ` of `Fin n` (corresponding to `{1, ..., n}` by shifting by `1`) is
parity-alternating if `(σ i).val % 2 = i.val % 2` for all `i`. The question asks for an
efficient recursion or generating function for `count321 n` (OEIS A354208), mentions the odd-`n`
bijection between `123`- and `321`-avoiding parity-alternating permutations, and notes that the
other four length-`3` patterns (`132, 213, 231, 312`) are easy to enumerate. The parent
statement `mo-424040` checked only `count321 n` for `1 ≤ n ≤ 7` by enumerating all `n!`
permutations.

This corrected edition formalizes (using `Equiv.Perm (Fin n)`):
1. The exact Billey-Jockusch-Stanley parity-FIFO queue recursion `queueCount n` giving
   `count321 n = queueCount n` for all `n : ℕ` without enumerating all `n!` permutations.
2. The parent values `count321 n = [1, 1, 1, 2, 3, 6, 11].getD (n - 1) 0` for `1 ≤ n ≤ 7`
   (and `count123 4 = 3 ≠ 2 = count321 4`).
3. The odd-`n` bijection `count123 (2 * k + 1) = count321 (2 * k + 1)` for all `k : ℕ`.
4. Equality of counts for the remaining four length-`3` patterns (`132, 213, 231, 312`) for all
   `n : ℕ`, together with their exact ternary-Catalan closed forms:
   `(2 * m + 1) * count132 (2 * m) = (3 * m).choose m` and
   `(m + 1) * count132 (2 * m + 1) = (3 * m + 1).choose m` for all `m : ℕ`.

Not covered: a polynomial-time recursion or closed-form generating function for A354208
(the number of reachable states of `queueCountFrom` still grows exponentially with `n`), and
the even-`n` enumeration of `123`-avoiding parity-alternating permutations.
-/

namespace OMA.S_mo_424040_c2

/-- A permutation of `Fin n` is parity-alternating if it preserves index parity. -/
def IsParityAlt {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (σ i).val % 2 = i.val % 2

instance {n : ℕ} : DecidablePred (@IsParityAlt n) := fun σ => by
  unfold IsParityAlt; infer_instance

/-- Avoidance of pattern `321`. -/
def Avoids321 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ (σ j < σ i ∧ σ k < σ j)

instance {n : ℕ} : DecidablePred (@Avoids321 n) := fun σ => by
  unfold Avoids321; infer_instance

/-- Avoidance of pattern `123`. -/
def Avoids123 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ (σ i < σ j ∧ σ j < σ k)

instance {n : ℕ} : DecidablePred (@Avoids123 n) := fun σ => by
  unfold Avoids123; infer_instance

/-- Avoidance of pattern `132`. -/
def Avoids132 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ (σ i < σ k ∧ σ k < σ j)

instance {n : ℕ} : DecidablePred (@Avoids132 n) := fun σ => by
  unfold Avoids132; infer_instance

/-- Avoidance of pattern `213`. -/
def Avoids213 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ (σ j < σ i ∧ σ i < σ k)

instance {n : ℕ} : DecidablePred (@Avoids213 n) := fun σ => by
  unfold Avoids213; infer_instance

/-- Avoidance of pattern `231`. -/
def Avoids231 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ (σ k < σ i ∧ σ i < σ j)

instance {n : ℕ} : DecidablePred (@Avoids231 n) := fun σ => by
  unfold Avoids231; infer_instance

/-- Avoidance of pattern `312`. -/
def Avoids312 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ (σ j < σ k ∧ σ k < σ i)

instance {n : ℕ} : DecidablePred (@Avoids312 n) := fun σ => by
  unfold Avoids312; infer_instance

def count321 (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsParityAlt σ ∧ Avoids321 σ).card

def count123 (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsParityAlt σ ∧ Avoids123 σ).card

def count132 (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsParityAlt σ ∧ Avoids132 σ).card

def count213 (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsParityAlt σ ∧ Avoids213 σ).card

def count231 (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsParityAlt σ ∧ Avoids231 σ).card

def count312 (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsParityAlt σ ∧ Avoids312 σ).card

/-- Four-transition parity-FIFO queue recursion counting valid exceedance/non-exceedance
matchings starting at index `k` with `r` steps remaining. -/
def queueCountFrom (k : ℕ) (iq qq : List Bool) : ℕ → ℕ
  | 0 => if iq.isEmpty && qq.isEmpty then 1 else 0
  | r + 1 =>
    let pk := decide (k % 2 = 0)
    let c1 := match qq with
      | [] => queueCountFrom (k + 1) iq [] r
      | q :: qs => if q == pk then queueCountFrom (k + 1) iq (qs ++ [pk]) r else 0
    let c2 := queueCountFrom (k + 1) (iq ++ [pk]) (qq ++ [pk]) r
    let c3 := match iq, qq with
      | i :: is, q :: qs => if i == pk && q == pk then queueCountFrom (k + 1) is qs r else 0
      | _, _ => 0
    let c4 := match iq with
      | i :: is => if i == pk then queueCountFrom (k + 1) (is ++ [pk]) qq r else 0
      | [] => 0
    c1 + c2 + c3 + c4

def queueCount (n : ℕ) : ℕ :=
  queueCountFrom 0 [] [] n

theorem main :
    (∀ n : ℕ, count321 n = queueCount n) ∧
    (∀ n ∈ Finset.Icc 1 7, count321 n = [1, 1, 1, 2, 3, 6, 11].getD (n - 1) 0) ∧
    (∀ k : ℕ, count123 (2 * k + 1) = count321 (2 * k + 1)) ∧
    (count123 4 = 3 ∧ count321 4 = 2) ∧
    (∀ n : ℕ, count213 n = count132 n ∧ count231 n = count132 n ∧ count312 n = count132 n) ∧
    (∀ m : ℕ, (2 * m + 1) * count132 (2 * m) = (3 * m).choose m) ∧
    (∀ m : ℕ, (m + 1) * count132 (2 * m + 1) = (3 * m + 1).choose m) := by sorry

end OMA.S_mo_424040_c2
