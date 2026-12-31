import OMAStatements.S_mo_208527_c2

/-!
# Minimal discriminants: one beating field, plus existence in every degree

The statement asks for `n` and numbers `a, b` with `minimumAt n a`,
`minimumAt (n+1) b` and `b < a`.  Two separate inputs are needed.

* `H1` — **number fields of every degree exist.**  This is classical, for example
  `ℚ(2^{1/n})`, irreducible by Eisenstein at `2`, so it is a formalisation target
  and not open.  It is needed because `minimumAt n a` asserts that the minimum is
  *attained*, so some degree-`n` field must exist.
* `H2` — **a degree-`(n+1)` field beats every degree-`n` field**: there is a field
  `L` of degree `n + 1` whose `|disc L|` is strictly below `|disc K|` for every
  field `K` of degree `n`.  This is the open content.  Scholz's 1936 programme is
  exactly this shape: build an unusually small-discriminant field in a degree such
  as `400` from class field towers, and play it against Odlyzko-type lower bounds
  in the degree below.

**Getting from those to the statement is proved below, not assumed.**  The
minimum in each degree is attained: the set of absolute discriminants of degree-`n`
fields is a nonempty set of naturals, so `Nat.find` picks its least element,
which is realised by some field and is a lower bound for all of them.  Then
`b = D_{n+1} ≤ |disc L| < |disc K| = D_n = a` for a field `K` realising `D_n`.

For orientation, the known minima are `D_1, …, D_8 = 1, 3, 23, 117, 1609,
9747, 184607, 1257728`, strictly increasing.  Odlyzko's bounds make the root
discriminant `D_n^{1/n}` grow toward a constant above `22` (about `44.7` under
GRH), so a counterexample needs a degree where the lower-degree bound is nearly
sharp while the upper degree has an exceptionally efficient tower field.  That is
why prime `n` is the natural place to look: a prime degree has no subfield
structure to exploit.

Source: https://mathoverflow.net/q/208527 (Scholz 1936; Odlyzko).
-/

namespace OMA.R_mo_208527_c2_R1

open OMA.S_mo_208527_c2

/-- **Fields of every degree exist.** -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = n

/-- **A degree-`(n+1)` field beats every degree-`n` field.** -/
def H2 : Prop :=
  ∃ n : ℕ, 0 < n ∧
    ∃ (L : Type) (_ : Field L) (_ : NumberField L), Module.finrank ℚ L = n + 1 ∧
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = n →
        (NumberField.discr L).natAbs < (NumberField.discr K).natAbs

private lemma exists_min (n : ℕ)
    (h : ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = n) :
    ∃ d, minimumAt n d := by
  classical
  have hP : ∃ d, ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = n ∧ (NumberField.discr K).natAbs = d := by
    obtain ⟨K, i1, i2, hK⟩ := h
    exact ⟨_, K, i1, i2, hK, rfl⟩
  refine ⟨Nat.find hP, Nat.find_spec hP, ?_⟩
  intro L _ _ hL
  exact Nat.find_min' hP ⟨L, inferInstance, inferInstance, hL, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_208527_c2.main := by
  intro h1 h2
  obtain ⟨n, hn, L, iL1, iL2, hLdeg, hLlt⟩ := h2
  obtain ⟨a, ha⟩ := exists_min n (h1 n hn)
  obtain ⟨b, hb⟩ := exists_min (n + 1) ⟨L, iL1, iL2, hLdeg⟩
  refine ⟨n, a, b, hn, ha, hb, ?_⟩
  obtain ⟨⟨K, iK1, iK2, hKdeg, hKa⟩, _⟩ := ha
  have hbL : b ≤ (NumberField.discr L).natAbs := hb.2 L hLdeg
  have hLK : (NumberField.discr L).natAbs < (NumberField.discr K).natAbs := hLlt K hKdeg
  omega

end OMA.R_mo_208527_c2_R1
