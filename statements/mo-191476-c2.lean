-- corrects: mo-191476
import Mathlib
/-!
https://mathoverflow.net/questions/191476
Credit: corrected version by @pankajarm (former edition by @DanielZagaynov).

The former edition proved that a natural section exists if and only if every fiber
has a section that commutes with the loops. It left out the single obstruction class.

Let
$$1\to A\to G\to H\to1$$
be a short exact sequence of local systems of groups on a nice connected space $X$, where $A$ is abelian and is a trivial local system (the constant functor with value $A$). What is a necessary and sufficient condition for the extension to split, that is, for $G\to H$ to have a right inverse that is a morphism of local systems? Can it be expressed by one natural obstruction class, for example in some form of sheaf cohomology?

**Definitions**
- A *local system* on $X$ is a functor from the fundamental groupoid of $X$ to groups: a group $G_x$ for each $x\in X$ and, for each homotopy class $h$ of paths from $x$ to $y$, an isomorphism $h_*:G_x\to G_y$, compatible with composition.
- A *morphism* $\alpha:G\to H$ is a natural transformation: group morphisms $\alpha_x:G_x\to H_x$ with $h_*\alpha_x=\alpha_yh_*$ for every such $h$. Kernels and images are taken pointwise.

**What counts as an answer**: a single cohomology class (in an explicitly defined group) whose vanishing is proved to be equivalent to the existence of the splitting.

**Known** (a description by two successive obstructions, which the question finds unnatural)
- The extension splits at a point $x$ if and only if its class in $H^2(H_x;A)$ vanishes. This is necessary but not sufficient, because $\pi_1(X,x)$ may act nontrivially on $G_x$ and $H_x$.
- If it splits at $x$, there is a further obstruction in $H^1\big(\pi_1(X,x);\operatorname{Hom}(H_x,A)\big)$. When it vanishes too, the extension splits as local systems. (If $A$ is not central in $G$, $\operatorname{Hom}$ has to be replaced by crossed homomorphisms.)

The asker already knows the two-step test (the class of the extension in each fiber,
then a class of the loop group with values in the sections of that fiber) and asks for
one obstruction that covers both. Stated here: such a single class. For arbitrary set
lifts s, the multiplication defect F and the transport defect T together form a closed
pair (a 2-cocycle of the Grothendieck groupoid of H relative to the base groupoid, with
coefficients in A twisted by conjugation); changing lifts multiplies the pair by a
coboundary, so its coset is independent of the lifts; and the coset is trivial exactly
when the projection has a natural right inverse. No centrality of A is assumed.
The closed pairs are a subgroup Z of the pointwise abelian group Two. The map delta
is a homomorphism d into Z. The group for the obstruction is Z modulo the range of d,
with cls representing a class by its entire coset in Two. Its identity is cls r 1.

Not stated here: a comparison with sheaf cohomology of the space, or with a named
equivariant cohomology theory; the group of cosets is the one defined in this file.
The asker's second obstruction is valued in Hom(H_x, A); that is right when A is central
in each G_x, and in general it takes values in crossed homomorphisms H_x to A.

Earlier work. AndrewG179 supplied the parent statement (PR 169166, 2026-12-01)
and DanielZagaynov proved it (PR 206405, 2026-12-06). CydeWeys raised the review
in issue 201573 on 2026-12-06 and mradon1337 confirmed it there on 6 December 2026.
The question's own text gives the two-step test; Frol Zapolsky's answer
191542 (2014-12-26) points to equivariant group cohomology. Cegarra, Garcia-Calcines and Ortega,
Cohomology of groups with operators, Homology, Homotopy and Applications 4(1), 2002,
pages 1 to 23,
give the bijection with equivariant extensions in Theorem 3.3. Their 2-cocycles on
G^2 and G × Gamma give the same pair in the one-object case.
Two merged proofs on this site cover the two steps separately, for groups: bigdegenenergy's
proof of mo-451883 (PR 287576, merged 2026-12-15) shows that a split extension with a group
action has an equivariant splitting exactly when a class in the first cohomology vanishes, and
kent234535's proof of mo-24011 (PR 232510, merged 2026-12-09) treats the 2-cocycle of a cloven
fibration and the splitting of a surjective group homomorphism. For central extensions the
2-cocycle criterion is also in mo-420619 (statement merged, yhay81's proof in the open batch
PR 359323). None of them has the joint class of F and T.
Cameron-Lyons (review issue 201573, 2026-12-16) describes the semidirect-product route.
The equivariant extension result is already published. Only the Lean statement and
its Lean proof are claimed here.
-/
namespace OMA.S_mo_191476_c2
open CategoryTheory
universe u v w
variable {C : Type u} [Groupoid.{v} C] {A : Type w} [CommGroup A]
variable {G H : C ⥤ GrpCat.{w}}

abbrev Lift (G H : C ⥤ GrpCat.{w}) := ∀ x, H.obj x → G.obj x
abbrev One (H : C ⥤ GrpCat.{w}) (A : Type w) := ∀ x, H.obj x → A
abbrev Act (H : C ⥤ GrpCat.{w}) (A : Type w) := ∀ x, H.obj x → A → A
abbrev Two (H : C ⥤ GrpCat.{w}) (A : Type w) :=
  (∀ x, H.obj x → H.obj x → A) × (∀ x y, (x ⟶ y) → H.obj x → A)

def sectionOf (p : G ⟶ H) (s : Lift G H) :=
  ∀ x h, (p.app x).hom (s x h) = h

def actionOf (i : ∀ x, A →* G.obj x) (p : G ⟶ H) (r : Act H A) :=
  ∀ x (g : G.obj x) a, i x (r x ((p.app x).hom g) a) = g * i x a * g⁻¹

def defects (i : ∀ x, A →* G.obj x) (s : Lift G H) (z : Two H A) :=
  (∀ x h k, s x h * s x k = i x (z.1 x h k) * s x (h*k)) ∧
  (∀ x y (e : x ⟶ y) h,
    (G.map e).hom (s x h) = i y (z.2 x y e h) * s y ((H.map e).hom h))

def closed (r : Act H A) (z : Two H A) :=
  (∀ x h k l, z.1 x h k * z.1 x (h*k) l =
    r x h (z.1 x k l) * z.1 x h (k*l)) ∧
  (∀ x y (e : x ⟶ y) h k,
    z.1 x h k * z.2 x y e (h*k) =
      z.2 x y e h * r x h (z.2 x y e k) *
      z.1 y ((H.map e).hom h) ((H.map e).hom k)) ∧
  (∀ x y t (e : x ⟶ y) (f : y ⟶ t) h,
    z.2 x t (e ≫ f) h = z.2 x y e h * z.2 y t f ((H.map e).hom h))

def delta (r : Act H A) (b : One H A) : Two H A :=
  (fun x h k => b x h * r x h (b x k) * (b x (h*k))⁻¹,
   fun x y e h => b x h * (b y ((H.map e).hom h))⁻¹)

def cls (r : Act H A) (z : Two H A) : Set (Two H A) :=
  {v | ∃ b : One H A, v = z * delta r b}

theorem main : ∀ (C : Type u) [Groupoid.{v} C] (A : Type w) [CommGroup A]
    (G H : C ⥤ GrpCat.{w}) (i : ∀ x, A →* G.obj x) (p : G ⟶ H),
    (∀ x, Function.Injective (i x)) →
    (∀ x, Function.Surjective (p.app x).hom) →
    (∀ x g, (p.app x).hom g = 1 ↔ ∃ a, i x a = g) →
    (∀ x y (e : x ⟶ y) a, (G.map e).hom (i x a) = i y a) →
    ∃ r : Act H A, actionOf i p r ∧
      (∃ Z : Subgroup (Two H A), (∀ z, (z ∈ Z ↔ closed r z)) ∧
        ∃ d : One H A →* Z, ∀ b, (d b).val = delta r b) ∧
      (∀ b, closed r (delta r b)) ∧
      (∀ s, sectionOf p s → ∃! z, defects i s z) ∧
      ∀ s z, sectionOf p s → defects i s z →
        closed r z ∧
        (∀ t v, sectionOf p t → defects i t v → cls r z = cls r v) ∧
        (cls r z = cls r 1 ↔ ∃ j : H ⟶ G, j ≫ p = 𝟙 H) := by sorry
end OMA.S_mo_191476_c2
