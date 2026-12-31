import Mathlib

/-!
# A bar-homology algorithm for directed quiver presentations

Source: https://mathoverflow.net/questions/90544
Credit: @czm111111

Use the radical corners V(i,j) of the split basic algebra, numbering
vertices in a topological order. These form a strictly upper triangular
linear semicategory. Identities at the vertices are understood to be
adjoined freely. No choice of a grading by path length is needed.

The reduced relative bar complex begins V ← C₂ ← C₃. Its first
differential μ is composition, and the second has image spanned by
(xy)|z − x|(yz). Thus arrows are a basis of V/im μ, and candidate
relations are indexed by representatives Z of generators of H₂.

Split μ on its image, extending the section linearly to h on V.
To write the relations, start with the universal arrows f on V/im μ
and iterate L := f + product(L,L) h, using path concatenation, n times.
The relations are product(L,L)(z) for z in Z. All are sums of paths
of length at least two. We specify this algorithm by evaluation in
arbitrary linear targets, the universal property of a quiver presentation.

We prove both directions. Even allowing redundant cycles, the recipe
presents the input exactly when Z consists of cycles spanning H₂.
-/

noncomputable section

namespace OMA.S_mo_90544

open scoped TensorProduct

structure Corners (k : Type) [Field k] (n : ℕ) where
  V : Fin n → Fin n → ModuleCat.{0} k
  m : ∀ i r j, V i r →ₗ[k] V r j →ₗ[k] V i j
  assoc : ∀ i r s j (x : V i r) (y : V r s) (z : V s j),
    m i s j (m i r s x y) z = m i r j x (m r s j y z)

variable {k : Type} [Field k] {n : ℕ} (A B : Corners k n)

def Directed := ∀ i j, j ≤ i → ∀ x : A.V i j, x = 0

abbrev Maps := ∀ i j, A.V i j →ₗ[k] B.V i j

abbrev C₂ (i j : Fin n) := ∀ r, A.V i r ⊗[k] A.V r j

def pair (i r j : Fin n) (x : A.V i r) (y : A.V r j) : C₂ A i j :=
  Pi.single r (x ⊗ₜ[k] y)

def μ (i j : Fin n) : C₂ A i j →ₗ[k] A.V i j :=
  ∑ r : Fin n, (TensorProduct.lift (A.m i r j)).comp (LinearMap.proj r)

def boundaries (i j : Fin n) : Set (C₂ A i j) :=
  {w | ∃ (r s : Fin n) (x : A.V i r) (y : A.V r s) (z : A.V s j),
    w = pair A i s j (A.m i r s x y) z - pair A i r j x (A.m r s j y z)}

abbrev Sections := ∀ i j, A.V i j →ₗ[k] C₂ A i j

def Splits (h : Sections A) :=
  ∀ i j w, μ A i j (h i j (μ A i j w)) = μ A i j w

abbrev Choices := ∀ i j, Set (C₂ A i j)

def Generates (Z : Choices A) :=
  ∀ i j, Submodule.span k (Z i j ∪ boundaries A i j) = (μ A i j).ker

variable {A B}

def product (L : Maps A B) (i j : Fin n) : C₂ A i j →ₗ[k] B.V i j :=
  ∑ r : Fin n, ((TensorProduct.lift (B.m i r j)).comp
    (TensorProduct.map (L i r) (L r j))).comp (LinearMap.proj r)

def expand (h : Sections A) (f : Maps A B) : ℕ → Maps A B
  | 0 => f
  | d+1 => fun i j => f i j + (product (expand h f d) i j).comp (h i j)

def ExtendsArrows (h : Sections A) (f L : Maps A B) :=
  (∀ i r j (x : A.V i r) (y : A.V r j),
    L i j (A.m i r j x y) = B.m i r j (L i r x) (L r j y)) ∧
  (∀ i j (x : A.V i j), L i j (x - μ A i j (h i j x)) = f i j x)

def Presents (h : Sections A) (Z : Choices A) :=
  ∀ (T : Corners k n) (f : Maps A T), (∀ i j w, f i j (μ A i j w) = 0) →
    ((∀ i j, ∀ z ∈ Z i j, product (expand h f n) i j z = 0) ↔
     ∃! L : Maps A T, ExtendsArrows h f L)

theorem main : ∀ (k : Type) [Field k] (n : ℕ) (A : Corners k n), Directed A →
    (∃ h : Sections A, Splits A h) ∧
    ∀ h : Sections A, Splits A h → ∀ Z : Choices A, Presents h Z ↔ Generates A Z := by
  sorry

end OMA.S_mo_90544
end
