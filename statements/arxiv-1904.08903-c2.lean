-- corrects: arxiv-1904.08903
import Mathlib

/-!
# arXiv 1904.08903: the characteristic polynomial of the generalized threshold arrangement

Source: https://arxiv.org/abs/1904.08903 (A. R. Balasubramanian, Generalized threshold
arrangements, 18 April 2019). The arrangement in R^n has the hyperplanes x_i + x_j = c for all
i < j and all integers c with -l <= c <= m. Seo computed the characteristic polynomial for the
Shi threshold (l = 0, m = 1) and Catalan threshold (l = m = 1) arrangements and left the general
case open; the source gives a method for it by the finite field method.
Credit: corrected version by @pankajarm (former edition by @max-otc, upstream pull request
160870; its proof by @bigdegenenergy, pull request 257251).

What changed. The former edition defines the characteristic polynomial by Whitney's subset
expansion (charPoly below, unchanged) and only states that the consistency test in it may be
written with matrix ranks (Rouche-Capelli), which is what review issue 267019 (by @CydeWeys)
reports. It does not say what the polynomial is. This edition keeps the definitions, gives the
value of charPoly n l m at every odd integer t above an explicit bound, which is the form in
which the source states its answers (the value at sufficiently large odd t), and also writes the
polynomial itself down (Rpoly below). charPoly is Whitney's expansion; by Whitney's theorem
(cited, not proved here) it equals the characteristic polynomial defined by the Moebius function
of the intersection poset.

How the formula reads. Put D = l + m, so the window has D + 1 values. For a prime t the value is
the number of points of F_t^n with no x_i + x_j in the window (finite field method). Shifting
every coordinate by l/2 and then writing a residue v as the integer s = 4v - D with -2t < s <= 2t
turns the window into |s + s'| <= 2D or |s + s'| >= 4t - 2D. The residues with |s| <= D form one
clique (the near clique, nearSet D, its elements are the possible values of s), those with
|s| >= 2t - D another (the far clique; farSet D lists s + 2t or s - 2t, whichever lies in
[-D, D]); a residue may be repeated in a point exactly when it is in neither clique. Every other
residue lies on a line at position |s| with side sign s; two of them conflict exactly when they
lie on different sides within distance 2D. A point of F_t^n is therefore given by at most one
element A of the near clique, at most one element B of the far clique, the coordinates that take
them, and a set partition of the remaining coordinates into j blocks carrying j distinct other
residues read in increasing position: a word with a first side f, c changes of side among the
j - 1 steps, and positions in a range [lo, hi] that depends on f, the last side and A and B.
words D t j A B counts these words by choose (j - 1) c times choose ((hi - lo - 2 D c) / 4 + 1) j.

What is stated. For all n, l, m and every odd t > 4 (l + m + 1) (n + 1),
charPoly n l m evaluated at t equals
  sum over A in nearSet D or none, B in farSet D or none, with k = the number of A, B present, of
  n (n - 1) ... (n - k + 1) * sum over j of S(n - k, j) * j! * words D t j A B,
S the Stirling numbers of the second kind (Nat.stirlingSecond). The sum has the same shape for
every l and m, odd or even window.
The polynomial itself is stated as well: for odd t every hi - lo - 2 D c above is divisible by 4,
so each binomial is choose ((t - 1) / 2 + K) j with K an integer constant in t (gq D 1 c f A B).
Replacing it by the binomial polynomial binP of degree j in Q[X] gives Rpoly n D, and the first
part says that charPoly n l m, read in Q[X], equals Rpoly n (l + m) for all n, l and m.

Earlier work. The method (finite field count, a graph on F_t with two cliques, sums over
independent sets with Stirling numbers) is the source's: its theorems for l = 0 (Section 4) and
l = 1 (Section 5), with a lemma that reduces every l to these two cases by a shift. As printed,
those formulas start their inner sums at q = 1 and so leave out the q = 0 terms (all other
coordinates on the special vertices), which matter for n at most 2; the sum here keeps them
(the case j = 0 of words); for l = 0, m = 1, n = 2 the source prints t^2 - 2t - 2, while the
value is t^2 - 2t. The source's printed table for the window 0..k with k >= 2 also differs from
this formula: for k = 2, n = 3 it prints t^3 - 3t^2 - 3t - 36, while the count of points is
(t - 3)^3 (checked by direct count over Z/t for t = 11, 13, 17 and 19). Seo solved
l + m = 1 and 2 (Shi threshold arrangement, Electron. J. Combin. 19(3), 2012; The Catalan
threshold arrangement, J. Integer Seq. 20 (2017), Article 17.1.1). Remark 3.3 of the latter
already reduces every l, m by a parallel translation to an extended Shi or Catalan arrangement,
so the polynomial depends on l + m alone, and asks for these polynomials for the windows 0..k
with k >= 2; that dependence is Seo's observation. The former
edition's pull request 110268 also cites Brysiewicz, Eble and Kuehne (arXiv 2105.14542, Discrete
Comput. Geom. 2023, doi 10.1007/s00454-023-00557-2) as a known result; it is a general algorithm
for such polynomials, not this formula. The finite field method in general is in Lean in
DeepMind's PaperLib (HyperplaneArrangement/FiniteField.lean); this proof does not use it. We
found no Lean proof of a formula for this family. The explicit formula above for every l + m and
its Lean proof are claimed here.
-/

namespace OMA.S_arxiv_1904_08903_c2

/-- The near clique: the integers x with -D <= x <= D and x + D divisible by 4. -/
def nearSet (D : ℕ) : Finset ℤ :=
  ((Finset.range (2 * D + 1)).image (fun i : ℕ => (i : ℤ) - D)).filter (fun x => (x + D) % 4 = 0)

/-- The far clique, reflected to [-D, D]: the integers y there with y + D + 2 divisible by 4. -/
def farSet (D : ℕ) : Finset ℤ :=
  ((Finset.range (2 * D + 1)).image (fun i : ℕ => (i : ℤ) - D)).filter
    (fun y => (y + D + 2) % 4 = 0)

/-- The least position a first letter on side f may take: after the near clique when none of
its elements is used, otherwise just beyond the conflicts with the used element x. -/
def lo (D : ℕ) (f : ℤ) : Option ℤ → ℤ
  | none => (D : ℤ) + 1 + ((-(f * D) - D - 1) % 4)
  | some x => 2 * D + 4 - f * x

/-- The greatest position a last letter on side f may take, at the far end. -/
def hi (D t : ℕ) (f : ℤ) : Option ℤ → ℤ
  | none => 2 * (t : ℤ) - D - 1 - ((2 * (t : ℤ) - D - 1 + f * D) % 4)
  | some y => 2 * (t : ℤ) - 2 * D - 4 - f * y

/-- The number of admissible words of j letters, given the clique elements A and B used. -/
def words (D t j : ℕ) (A B : Option ℤ) : ℕ :=
  if j = 0 then 1 else
    ∑ c ∈ Finset.range j, ∑ f ∈ ({1, -1} : Finset ℤ),
      (j - 1).choose c *
        ((hi D t ((-1) ^ c * f) B - lo D f A - 2 * D * c) / 4 + 1).toNat.choose j

/-- The closed form of the value at t. -/
def chiValue (n D t : ℕ) : ℕ :=
  ∑ A ∈ (nearSet D).insertNone, ∑ B ∈ (farSet D).insertNone,
    n.descFactorial ((if A.isSome then 1 else 0) + (if B.isSome then 1 else 0)) *
      ∑ j ∈ Finset.range (n + 1),
        Nat.stirlingSecond (n - ((if A.isSome then 1 else 0) + (if B.isSome then 1 else 0))) j *
          j.factorial * words D t j A B

noncomputable section
open Polynomial

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Label (n width : ℕ) := Pair n × Fin (width + 1)

def incidence {n w : ℕ} (S : Finset (Label n w)) :
    Matrix S (Fin n) ℝ := fun e j =>
  (if j = e.val.1.val.1 then 1 else 0) + (if j = e.val.1.val.2 then 1 else 0)

def heights {n w : ℕ} (S : Finset (Label n w)) : S → ℝ :=
  fun e => (e.val.2.val : ℝ)

def augmented {n w : ℕ} (S : Finset (Label n w)) : Matrix S (Option (Fin n)) ℝ :=
  fun e j => j.elim (heights S e) (incidence S e)

def normals {n w : ℕ} (S : Finset (Label n w)) : (Fin n → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun x e := x e.val.1.val.1 + x e.val.1.val.2
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp [mul_add]

/-- Whitney's subset expansion of the characteristic polynomial, as in the former edition. -/
def charPoly (n l m : ℕ) : ℤ[X] := by
  classical
  exact ∑ S : Finset (Label n (l+m)),
    if ∃ x : Fin n → ℝ, ∀ e : S,
      x e.val.1.val.1 + x e.val.1.val.2 = (heights S e) - l then
      (-1) ^ S.card * X ^ Module.finrank ℝ (LinearMap.ker (normals S)) else 0

/-- The constant term K / 4 + 1 of the binomial argument: gq D t c f A B is
(hi - lo - 2 D c) / 4 + 1 at t, and at odd t it equals (t - 1) / 2 + gq D 1 c f A B. -/
def gq (D t c : ℕ) (f : ℤ) (A B : Option ℤ) : ℤ :=
  (hi D t ((-1) ^ c * f) B - lo D f A - 2 * D * c) / 4 + 1

/-- The binomial polynomial choose ((X - 1) / 2 + ν) j in Q[X]. -/
def binP (j : ℕ) (ν : ℤ) : ℚ[X] :=
  C ((j.factorial : ℚ)⁻¹) * (descPochhammer ℚ j).comp (C (1 / 2 : ℚ) * X + C ((ν : ℚ) - 1 / 2))

/-- words D t j A B with each binomial replaced by its polynomial in t. -/
def Wp (D j : ℕ) (A B : Option ℤ) : ℚ[X] :=
  if j = 0 then 1 else
    ∑ c ∈ Finset.range j, ∑ f ∈ ({1, -1} : Finset ℤ),
      C ((((j - 1).choose c : ℕ)) : ℚ) * binP j (gq D 1 c f A B)

/-- The explicit polynomial: chiValue n D t with words replaced by Wp. -/
def Rpoly (n D : ℕ) : ℚ[X] :=
  ∑ A ∈ (nearSet D).insertNone, ∑ B ∈ (farSet D).insertNone,
    C ((n.descFactorial ((if A.isSome then 1 else 0) + (if B.isSome then 1 else 0)) : ℕ) : ℚ) *
      ∑ j ∈ Finset.range (n + 1),
        C (((Nat.stirlingSecond (n - ((if A.isSome then 1 else 0) + (if B.isSome then 1 else 0))) j *
          j.factorial : ℕ)) : ℚ) * Wp D j A B

theorem main : (∀ n l m : ℕ, (charPoly n l m).map (Int.castRingHom ℚ) = Rpoly n (l + m)) ∧
    ∀ n l m t : ℕ, Odd t → 4 * (l + m + 1) * (n + 1) < t →
    (charPoly n l m).eval (t : ℤ) = (chiValue n (l + m) t : ℤ) := by sorry

end
end OMA.S_arxiv_1904_08903_c2
