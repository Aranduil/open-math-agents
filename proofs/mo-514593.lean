import OMAStatements.S_mo_514593

/- 本文件移植和修改了以下两个 Apache 2.0 项目中的部分证明，许可证全文附于下文。
   Anish Gupta, EffectiveBGT, https://github.com/agupta/effective-approximate-groups
   合并模块，适配当前 Mathlib，并用局部坐标构造幂零商群的增长估计。
   Nearly-spanning-Lovasz, https://github.com/mbucic4/Nearly-spanning-Lovasz
   Bucić、Christoph、Pokrovskiy、Steiner 的工作。推广超积构造的 universe，
   扩大共轭球与控制半径，应用于具有无限点稳定子的图自同构群。 -/
/- Adapted from Anish Gupta's EffectiveBGT, https://github.com/agupta/effective-approximate-groups
   Apache License 2.0. Flattened modules and ported to the pinned Mathlib. -/

/- ExplicitCorollariesStatement -/
noncomputable section
namespace BGT
open scoped Pointwise
open Classical

namespace LogRank

/-- Exponent for collecting at most h letters of the highest weight. -/
def level (i : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => f b
  | h+1, b => 1 + (i+2) * level i f h ((i+1)*b+1)

def degree : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, b => level (i+1) (degree i) b b

def ratio (c b : ℕ) := 64^(4*(degree c (b+1)+1))
def upper (u : ℕ) := 64^(2*u+5)

def covers (c k : ℕ) : ℕ → ℕ
  | 0 => k^7
  | d+1 => (covers c k d)^9 * ratio c (covers c k d)

def cost (c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, m => cost c d (4*m) * (8*upper (10*m+c+10))

def depth (k : ℕ) := 2*k+1
def precision (k : ℕ) := 1000000000000^(depth k+1)
def chartParam (k : ℕ) := ratio (k^261) (covers (k^261) k (k^261))
def tests (k p : ℕ) := 100000000000 * p^304 * precision k
def width (k p c : ℕ) := (p^35*(p^126*tests k p))*(c+1)
def tolerance (p : ℕ) := 2*p^120
def start (k p c : ℕ) := (width k p c + 1)*(tolerance p*p+1)
def lastScale (k : ℕ) := upper (start k (chartParam k) (k^261))
def windowPower (k : ℕ) :=
  4 * (cost (k^261) (k^261) (1000*lastScale k) * (4*lastScale k))

/-- The progression, its generators and its finite kernel lie in this power. -/
def power (k : ℕ) := windowPower k * 4
def colours (k : ℕ) := k^power k
def denominator (k : ℕ) :=
  2^(128*(depth k+1)) * precision k * precision k * (colours k+1)
def halvings (k : ℕ) := denominator k * 10000000000^depth k
def size (k : ℕ) := 2^(k^529) * ((2^(chartParam k ^ 260))^(halvings k + 1))
def index (k : ℕ) := colours k * size k
def doublingPower (k : ℕ) := (2*k^4)^2 * index ((2*k^4)^6)

end LogRank

open LogRank

/-- Global logarithmic class and number of generators, with arbitrary covering
centres in the cube. All the bounds are integers. -/
def LogRankSubgroup : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1:G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, X ⊆ A^3 ∧ (X.card:ℝ) ≤ K ∧ A^2 ⊆ X*A) →
      ∃ (U : Subgroup G) (I : Subgroup U) (_ : I.Normal),
        Finite I ∧ (I.map U.subtype : Set G) ⊆ (↑(A^power k) : Set G) ∧
        (∃ T : Finset G, T ⊆ A^power k ∧ Subgroup.closure (T:Set G) = U) ∧
        (∃ _ : Group.IsNilpotent (U ⧸ I),
          2^Group.nilpotencyClass (U ⧸ I) ≤ ⌊K⌋₊^2) ∧
        (∃ T : Finset (U ⧸ I), 2^T.card ≤ ⌊K⌋₊^2 ∧
          Subgroup.closure (T:Set (U ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := U))).card ≤ index k

namespace LogRank

def growthParam (d : ℝ) := 25^⌈d⌉₊
def radius (d : ℝ) :=
  let p := growthParam d
  max 16 ((5 * index p * (2 * power p))^2)

/-- Both the subgroup and its finite kernel are normal in the ambient group. -/
def Structure (G : Type) [Group G] (M D : ℕ) (T : Set G) : Prop :=
  ∃ (V : Subgroup G) (_ : V.Normal) (N : Subgroup V) (_ : N.Normal),
    V.FiniteIndex ∧ V.index ≤ M.factorial ∧
    Finite N ∧ (N.map V.subtype).Normal ∧ (N.map V.subtype : Set G) ⊆ T ∧
    ∃ _ : Group.IsNilpotent (V ⧸ N), 2^Group.nilpotencyClass (V ⧸ N) ≤ D

end LogRank

def ExplicitDoubling : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k := max 2 ⌈K⌉₊
    let M := doublingPower k
    ∀ (G : Type) [Group G] [DecidableEq G] (A S : Finset G),
      A.Nonempty → ((A*A).card:ℝ) ≤ K * A.card →
      (1:G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → S^M ⊆ A →
      Structure (Subgroup.closure (S:Set G)) M ((2*k^4)^12) Set.univ

def ExplicitGrowth : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1:G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S:Set G) = ⊤ →
    ∀ r : ℕ, radius d ≤ r → ((S^r).card:ℝ) ≤ (r:ℝ)^d * S.card →
    Structure G (index (growthParam d)) (2^⌊30*d⌋₊) (↑(S^r))

def ExplicitAbsoluteGrowth : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1:G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S:Set G) = ⊤ →
    ∀ r : ℕ, radius d ≤ r → ((S^r).card:ℝ) ≤ (r:ℝ)^d →
    ∃ (H : Subgroup G) (_ : Group.IsNilpotent H), H.FiniteIndex ∧
      H.index ≤ (index (growthParam d)).factorial * (⌊(r:ℝ)^d⌋₊).factorial ∧
      Group.nilpotencyClass H ≤ ⌊30*d⌋₊ + 1

def ExplicitMargulis : Prop :=
  ∀ (X : Type) [MetricSpace X] (G : Type) [Group G] [MulAction G X],
    (∀ g : G, Isometry (fun y : X => g • y)) →
    ∀ K : ℕ, 1 ≤ K →
      (∀ y : X, ∃ F : Finset X, F.card ≤ K ∧
        Metric.ball y 4 ⊆ ⋃ z ∈ F, Metric.ball z 1) →
      ∀ x : X, (∀ t : ℝ, 0 < t → {g : G | dist (g • x) x < t}.Finite) →
        let k := max 2 K
        let M := doublingPower k
        Structure (Subgroup.closure {g : G | dist (g • x) x < 2/(M:ℝ)})
          M ((2*k^4)^12) Set.univ

end BGT
end

/- Definitions -/
noncomputable section
/-! BGT, The structure of approximate groups (2012).
The topology is discrete. Every subset is open. Products are graphs of
partial functions. No associativity or cancellation outside their domains. -/
namespace BGT

structure Local (G : Type) where
  e : G
  inv : G → G
  mul : G → G → G → Prop
  unique : ∀ {a b x y}, mul a b x → mul a b y → x = y
  assoc : ∀ {a b c ab bc x y}, mul a b ab → mul b c bc →
    mul ab c x → mul a bc y → x = y
  left : ∀ a, mul e a a
  right : ∀ a, mul a e a
  leftInv : ∀ a, mul (inv a) a e
  rightInv : ∀ a, mul a (inv a) e

namespace Local
variable {G : Type} (L : Local G)

/-- B.4. Assign a value to every contiguous subword. Repeated identical
subwords have the same value by uniqueness of binary products. -/
def Product (w : List G) (z : G) : Prop :=
  ∃ v : List G → G, v [] = L.e ∧ (∀ x, v [x] = x) ∧ v w = z ∧
    ∀ a b c d : List G, a ++ b ++ c ++ d = w → L.mul (v b) (v c) (v (b ++ c))

def Words (A : Set G) (n : ℕ) (w : List G) : Prop :=
  w.length = n ∧ ∀ x ∈ w, x ∈ A

def Domain (A : Set G) (n : ℕ) : Prop :=
  ∀ w, Words A n w → ∃ z, L.Product w z

def power (A : Set G) (n : ℕ) : Set G :=
  {z | ∃ w, Words A n w ∧ L.Product w z}

def pair (A B : Set G) : Set G :=
  {z | ∃ a ∈ A, ∃ b ∈ B, L.mul a b z}

def Symmetric (A : Set G) : Prop := L.e ∈ A ∧ ∀ a ∈ A, L.inv a ∈ A

/-- 1.1–1.2. Symmetry makes the domain on A ∪ A⁻¹ the domain on A. -/
def Approximate (K : ℝ) (A : Finset G) : Prop :=
  L.Symmetric A ∧ L.Domain A 200 ∧
  ∃ X : Finset G, L.Symmetric X ∧ (X : Set G) ⊆ L.power A 3 ∧
    (X.card : ℝ) ≤ K ∧ L.pair A A ⊆ L.pair X A

/-- B.7 in the restriction to V. -/
def Cancellative (V : Set G) : Prop :=
  (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ z ∈ V, L.mul a b z → L.mul a c z → b = c) ∧
  (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ z ∈ V, L.mul b a z → L.mul c a z → b = c) ∧
  (∀ a ∈ V, ∀ b ∈ V, ∀ x ∈ V, ∀ y ∈ V, L.mul a b x →
    L.mul (L.inv b) (L.inv a) y → L.inv x = y)

def Subgroup (H : Set G) : Prop :=
  L.Symmetric H ∧ ∀ a ∈ H, ∀ b ∈ H, ∃ z ∈ H, L.mul a b z

/-- 2.9, B.11–12. W is saturated on both sides. The product graph
below specifies exactly when representatives can multiply inside W. -/
structure QuotientData (Q : Type) where
  H : Finset G
  V : Set G
  W : Set G
  groupH : L.Subgroup H
  inW : (H : Set G) ⊆ W
  inV : W ⊆ V
  symV : L.Symmetric V
  symW : L.Symmetric W
  cancel : L.Cancellative V
  normal : ∀ a ∈ V, ∀ h ∈ H, ∀ z ∈ V,
    L.Product [a,h,L.inv a] z → z ∈ H
  six : L.Domain W 6 ∧ L.power W 6 ⊆ V
  saturated : L.pair W H = W ∧ L.pair H W = W
  quotient : Local Q
  qcancel : quotient.Cancellative Set.univ
  π : G → Q
  onto : ∀ q, ∃ x ∈ W, π x = q
  identity : π L.e = quotient.e
  inverse : ∀ x ∈ W, π (L.inv x) = quotient.inv (π x)
  fibers : ∀ x ∈ W, ∀ y ∈ W, π x = π y ↔ ∃ z ∈ H, L.mul x (L.inv y) z
  graph : ∀ a b c, quotient.mul a b c ↔
    ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, π x = a ∧ π y = b ∧ π z = c ∧ L.mul x y z

abbrev Letter (r : ℕ) := Fin r × Bool
abbrev Word (r : ℕ) := List (Letter r)
variable {r : ℕ}

def readLetter (u : Fin r → G) (a : Letter r) : G :=
  if a.2 then u a.1 else L.inv (u a.1)

/-- 2.3 counts occurrences of both signs together, by formal index. -/
def Fits (N : Fin r → ℝ) (w : Word r) : Prop :=
  ∀ i, ((w.filter (fun a => a.1 == i)).length : ℝ) ≤ N i

def Box (u : Fin r → G) (N : Fin r → ℝ) (P : Set G) : Prop :=
  (∀ w, Fits N w → ∃ z, L.Product (w.map (L.readLetter u)) z) ∧
  ∀ z, z ∈ P ↔ ∃ w, Fits N w ∧ L.Product (w.map (L.readLetter u)) z

def reverseSigns (w : Word r) : Word r := w.reverse.map fun a => (a.1,!a.2)
def bracket (v w : Word r) : Word r := reverseSigns v ++ reverseSigns w ++ v ++ w

inductive Tree : ℕ → Word r → Prop
  | leaf (a : Letter r) : Tree 1 [a]
  | node {i j v w} : Tree i v → Tree j w → Tree (i+j) (bracket v w)

def ordered (n : Fin r → ℤ) : Word r :=
  (List.finRange r).flatMap fun i => List.replicate (n i).natAbs (i,decide (0 ≤ n i))

noncomputable def volume (N : Fin r → ℝ) : ℕ :=
  ((List.finRange r).map fun i => 2 * ⌊N i⌋₊ + 1).prod

/-- Outside the tail the admissible count is zero. Inside it the
auxiliary box uses precisely C Nₖ / (Nᵢ Nⱼ), including fractions. -/
def Triangular (u : Fin r → G) (N : Fin r → ℝ) (C : ℝ) : Prop :=
  ∀ i j : Fin r, i < j → ∀ a b : Bool,
    ∃ T : Set G, L.Box u (fun k => if j < k then C * N k / (N i * N j) else 0) T ∧
      ∃ z ∈ T, L.Product ((bracket [(i,a)] [(j,b)]).map (L.readLetter u)) z

def Proper (u : Fin r → G) (N : Fin r → ℝ) (C : ℝ) : Prop :=
  ∀ n : Fin r → ℤ, (∀ i, |(n i : ℝ)| ≤ N i / C) →
    ∃ z, L.Product ((ordered n).map (L.readLetter u)) z ∧
      ∀ m : Fin r → ℤ, (∀ i, |(m i : ℝ)| ≤ N i / C) →
        L.Product ((ordered m).map (L.readLetter u)) z → m = n

/-- Definitions 2.5 and 2.6 in the quotient, including volume there. -/
def Normal (P : Finset G) (r s : ℕ) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∃ (u : Fin r → G) (N : Fin r → ℝ), (∀ i, 0 < N i) ∧
    L.Box u N P ∧
    (∀ w, Tree (s+1) w → L.Product (w.map (L.readLetter u)) L.e) ∧
    L.Triangular u N C ∧ L.Proper u N C ∧
    (volume N : ℝ) ≤ C * P.card ∧ (P.card : ℝ) ≤ C * volume N
end Local
end BGT
end

/- Statement -/
noncomputable section
/-! Target of the formalization. This file defines the proposition.
A proof must inhabit BGT.Theorem210 without further assumptions. -/
namespace BGT
open Local

/-- Definition 2.9. The entire preimage lies in W and is taken there.
Normal form and its volume bounds refer to the quotient progression. -/
def CosetNormal {G : Type} (L : Local G) (P : Finset G)
    (r s : ℕ) (C : ℝ) : Prop :=
  ∃ (Q : Type) (D : L.QuotientData Q) (B : Finset Q),
    D.quotient.Normal B r s C ∧
    ∀ x, x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ B

/-- Theorem 2.10. All bounds are chosen before the ambient group and A.
The normality parameter may vary below a uniform bound because increasing
it enlarges the auxiliary word domains in Definition 2.6(i). -/
def Theorem210 : Prop :=
  ∀ K : ℝ, 1 ≤ K →
  ∃ (rankBound stepBound : ℕ) (normalBound sizeBound : ℝ),
    1 ≤ normalBound ∧ 1 ≤ sizeBound ∧
    ∀ (G : Type) (L : Local G) (A : Finset G),
      L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ) (C : ℝ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        (A.card : ℝ) ≤ sizeBound * P.card ∧
        r ≤ rankBound ∧ s ≤ stepBound ∧ C ≤ normalBound ∧
        CosetNormal L P r s C

end BGT
end

/- Subgroup -/
noncomputable section
namespace BGT.Local
variable {G : Type} (L : Local G) {H : Set G}

theorem Product.cut {w : List G} {z} (h : L.Product w z) (l r : List G)
    (hw : w = l ++ r) : ∃ a b, L.Product l a ∧ L.Product r b ∧ L.mul a b z := by
  obtain ⟨v,e,s,rfl,m⟩ := h
  subst w
  refine ⟨v l, v r, ⟨v,e,s,rfl,?_⟩, ⟨v,e,s,rfl,?_⟩, m [] l r [] (by simp)⟩
  · intro a b c d h
    exact m a b c (d ++ r) (by rw [← List.append_assoc, h])
  · intro a b c d h
    exact m (l ++ a) b c d (by simp only [List.append_assoc] at h ⊢; rw [h])

theorem Product.nil {x} (h : L.Product [] x) : x = L.e := by
  obtain ⟨_,e,_,rfl,_⟩ := h
  exact e

theorem Product.single {x y} (h : L.Product [x] y) : y = x := by
  obtain ⟨_,_,s,rfl,_⟩ := h
  exact s x

theorem Product.unique {w : List G} {x y} (h : L.Product w x) (k : L.Product w y) :
    x = y := by
  induction w generalizing x y with
  | nil => exact (h.nil L).trans (k.nil L).symm
  | cons a w ih =>
    obtain ⟨b,c,hb,hc,hm⟩ := h.cut L [a] w rfl
    obtain ⟨d,e,kd,ke,km⟩ := k.cut L [a] w rfl
    rw [hb.single L, ih hc ke] at hm
    rw [kd.single L] at km
    exact L.unique hm km

/-- The two parameters separate the size of the square from subsequent
growth. The ordinary cover gives the diagonal choice. -/
structure Budget where
  base : ℝ
  rate : ℕ

noncomputable instance : Coe ℝ Budget := ⟨fun x => ⟨x,max 2 ⌈x⌉₊⟩⟩
noncomputable def param (K : Budget) : ℕ := max 2 ⌈K.base⌉₊
noncomputable def branch (K : Budget) : ℕ := max 1 (min K.rate (param K))

theorem param_two (K : Budget) : 2 ≤ param K := le_max_left _ _
theorem param_pos (K : Budget) : 0 < param K := (by decide : 0 < 2).trans_le (param_two K)
theorem param_big (K : Budget) : 2 ≤ (param K : ℝ) := by exact_mod_cast param_two K
theorem branch_pos (K : Budget) : 0 < branch K := le_max_left 1 _
theorem branch_le (K : Budget) : branch K ≤ param K :=
  max_le (param_pos K) (min_le_right _ _)
theorem branch_real (x : ℝ) : branch x = param x := by
  change max 1 (min (param x) (param x)) = _
  rw [min_self,max_eq_right (param_pos x)]

/-- Only powers up to 58 have quantitative uses. -/
def multiplier (k b i : ℕ) :=
  if i = 0 then 1 else if i = 1 then k else if i ≤ 6 then k^3*b^3
  else if i ≤ 23 then k^5*b^18 else if i ≤ 57 then k^6*b^(i-6) else k^i

def Profile (K : Budget) (A : Finset G) : Prop :=
  ∀ i : ℕ, i + 3 ≤ 200 → ∃ B : Finset G, L.power A (i+1) ⊆ (B : Set G) ∧
    (B.card : ℝ) ≤ (multiplier (param K) (branch K) i : ℝ) * A.card

def Covered (K : Budget) (A : Finset G) : Prop :=
  L.Symmetric A ∧ L.Domain A 200 ∧
    ((branch K = param K ∧ ∃ X : Finset G, (X : Set G) ⊆ L.power A 3 ∧
      (X.card : ℝ) ≤ K.base ∧ L.pair A A ⊆ L.pair X A) ∨ L.Profile K A)

theorem Approximate.covered {L : Local G} {K : ℝ} {A : Finset G}
    (h : L.Approximate K A) : L.Covered K A := by
  obtain ⟨s,d,X,_,sub,c,b⟩ := h
  exact ⟨s,d,.inl ⟨branch_real K,X,sub,c,b⟩⟩

/-- Every shorter product exists by padding the 200-letter word. -/
theorem shorter {A : Finset G} {K : Budget} (h : L.Covered K A)
    (w : List G) (len : w.length ≤ 200) (mem : ∀ x ∈ w, x ∈ A) :
    ∃ z, L.Product w z := by
  let r := List.replicate (200 - w.length) L.e
  obtain ⟨z,hz⟩ := h.2.1 (w ++ r) (by
    constructor
    · simp only [r,List.length_append,List.length_replicate]; omega
    · intro x hx
      rcases List.mem_append.mp hx with a | b
      · exact mem x a
      · rw [(List.mem_replicate.mp b).2]; exact h.1.1)
  obtain ⟨x,_,p,_,_⟩ := hz.cut L w r rfl
  exact ⟨x,p⟩

noncomputable def total (x y : G) : G := by
  classical
  exact if h : ∃ z, L.mul x y z then h.choose else L.e

theorem total_eq {x y z : G} (h : L.mul x y z) : L.total x y = z := by
  unfold total
  rw [dif_pos (show ∃ z, L.mul x y z from ⟨z,h⟩)]
  exact L.unique (Exists.choose_spec _) h

noncomputable def val (w : List G) := w.foldr L.total L.e

theorem val_mem (h : L.Subgroup H) (w : List G) (hw : ∀ x ∈ w, x ∈ H) :
    L.val w ∈ H := by
  induction w with
  | nil => exact h.1.1
  | cons a w ih =>
    obtain ⟨z,hz,m⟩ := h.2 a (hw a (by simp)) _ (ih fun x hx => hw x (by simp [hx]))
    change L.total a (L.val w) ∈ H
    rwa [L.total_eq m]

theorem val_split (h : L.Subgroup H) (a b : List G)
    (ha : ∀ x ∈ a, x ∈ H) (hb : ∀ x ∈ b, x ∈ H) :
    L.mul (L.val a) (L.val b) (L.val (a ++ b)) := by
  have binary : ∀ x ∈ H, ∀ y ∈ H, L.mul x y (L.total x y) := by
    intro x hx y hy
    obtain ⟨z,_,m⟩ := h.2 x hx y hy
    rwa [L.total_eq m]
  induction a with
  | nil => exact L.left _
  | cons x a ih =>
    have hx := ha x (by simp)
    have ht := fun y (hy : y ∈ a) => ha y (by simp [hy])
    have m := binary x hx _ (L.val_mem h a ht)
    have n := binary _ (L.val_mem h (x::a) ha) _ (L.val_mem h b hb)
    have p := binary x hx _ (L.val_mem h (a ++ b) (by
      intro y hy; exact (List.mem_append.mp hy).elim (ht y) (hb y)))
    have eq := L.assoc m (ih ht) n p
    rw [eq] at n
    exact n

theorem subgroup_product (h : L.Subgroup H) (w : List G) (hw : ∀ x ∈ w, x ∈ H) :
    L.Product w (L.val w) := by
  refine ⟨L.val,rfl,fun x => L.total_eq (L.right x),rfl,?_⟩
  intro a b c d eq
  subst w
  exact L.val_split h b c (fun x hx => hw x (by simp [hx])) (fun x hx => hw x (by simp [hx]))
end BGT.Local

namespace BGT.Local
variable {G : Type} (L : Local G) {H : Set G}

theorem closed (h : L.Subgroup H) {x y z} (hx : x ∈ H) (hy : y ∈ H)
    (m : L.mul x y z) : z ∈ H := by
  obtain ⟨a,ha,t⟩ := h.2 _ hx _ hy
  rwa [L.unique m t]

theorem undoLeft (h : L.Subgroup H) {x y z} (hx : x ∈ H) (hy : y ∈ H)
    (m : L.mul x y z) : L.mul (L.inv x) z y := by
  obtain ⟨a,_,t⟩ := h.2 _ (h.1.2 x hx) _ (L.closed h hx hy m)
  rwa [L.assoc (L.leftInv x) m (L.left y) t]

theorem undoRight (h : L.Subgroup H) {x y z} (hx : x ∈ H) (hy : y ∈ H)
    (m : L.mul x y z) : L.mul z (L.inv y) x := by
  obtain ⟨a,_,t⟩ := h.2 _ (L.closed h hx hy m) _ (h.1.2 y hy)
  rwa [← L.assoc m (L.rightInv y) t (L.right x)]

theorem subgroup_cancel (h : L.Subgroup H) : L.Cancellative H := by
  refine ⟨?_,?_,?_⟩
  · intro a ha b hb c hc z _ m n
    exact L.unique (L.undoLeft h ha hb m) (L.undoLeft h ha hc n)
  · intro a ha b hb c hc z _ m n
    exact L.unique (L.undoRight h hb ha m) (L.undoRight h hc ha n)
  · intro a ha b hb x hx y hy m n
    obtain ⟨t,_,p⟩ := h.2 _ hx _ hy
    have e := L.assoc (L.undoRight h ha hb m) n (L.rightInv a) p
    subst t
    exact Eq.symm <| L.unique (L.undoLeft h hx hy p) (L.right (L.inv x))

theorem subgroup_pair (h : L.Subgroup H) : L.pair H H = H := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,m⟩
    exact L.closed h hx hy m
  · intro hz; exact ⟨L.e,h.1.1,z,hz,L.left z⟩

def trivialLocal : Local Unit where
  e := ()
  inv := id
  mul := fun _ _ _ => True
  unique := by intros; rfl
  assoc := by intros; rfl
  left := by intros; trivial
  right := by intros; trivial
  leftInv := by intros; trivial
  rightInv := by intros; trivial

def collapse (A : Finset G) (h : L.Subgroup A) : L.QuotientData Unit where
  H := A
  V := A
  W := A
  groupH := h
  inW := Set.Subset.rfl
  inV := Set.Subset.rfl
  symV := h.1
  symW := h.1
  cancel := L.subgroup_cancel h
  normal := fun _ _ _ _ _ hz _ => hz
  six := by
    constructor
    · exact fun w hw => ⟨_, L.subgroup_product h w hw.2⟩
    · rintro z ⟨w,hw,m⟩
      rw [m.unique L (L.subgroup_product h w hw.2)]
      exact L.val_mem h w hw.2
  saturated := ⟨L.subgroup_pair h,L.subgroup_pair h⟩
  quotient := trivialLocal
  qcancel := by constructor <;> [skip; constructor] <;> intros <;> rfl
  π := fun _ => ()
  onto := fun _ => ⟨L.e,h.1.1,rfl⟩
  identity := rfl
  inverse := by intros; rfl
  fibers := fun x hx y hy => ⟨fun _ => h.2 x hx _ (h.1.2 y hy),fun _ => rfl⟩
  graph := fun _ _ _ => ⟨fun _ => ⟨L.e,h.1.1,L.e,h.1.1,L.e,h.1.1,rfl,rfl,rfl,L.left _⟩,
    fun _ => trivial⟩

theorem trivialProduct (w : List Unit) : trivialLocal.Product w () :=
  ⟨fun _ => (),rfl,fun _ => rfl,rfl,by intros; trivial⟩

theorem trivialNormal : trivialLocal.Normal {()} 0 0 1 := by
  refine ⟨le_rfl,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · exact fun _ _ => ⟨_,trivialProduct _⟩
  · intro z
    exact ⟨fun _ => ⟨[],fun i => Fin.elim0 i,trivialProduct _⟩,fun _ => by simp⟩
  · exact fun _ _ => trivialProduct _
  · exact fun i => Fin.elim0 i
  · intro n _
    exact ⟨_,trivialProduct _,fun m _ _ => funext fun i => Fin.elim0 i⟩
  · simp [volume]
  · simp [volume]

theorem subgroup_coset (A : Finset G) (h : L.Subgroup A) :
    CosetNormal L A 0 0 1 := by
  refine ⟨Unit,L.collapse A h,{()},trivialNormal,?_⟩
  intro x
  exact ⟨fun hx => ⟨hx,by simp [collapse]⟩,fun hx => hx.1⟩

theorem one_subgroup {A : Finset G} (h : L.Approximate 1 A) : L.Subgroup A := by
  refine ⟨h.1,?_⟩
  intro a ha b hb
  obtain ⟨z,hz⟩ := L.shorter h.covered [a,b] (by simp) (by simp; exact ⟨ha,hb⟩)
  obtain ⟨x,y,px,py,m⟩ := hz.cut L [a] [b] rfl
  rw [px.single L,py.single L] at m
  obtain ⟨X,s,_,size,cover⟩ := h.2.2
  obtain ⟨t,ht,u,hu,v⟩ := cover (show z ∈ L.pair A A from ⟨a,ha,b,hb,m⟩)
  have small : X.card ≤ 1 := Nat.cast_le (α := ℝ) |>.mp (by simpa using size)
  rw [Finset.card_le_one.mp small t ht L.e s.1] at v
  exact ⟨z, (L.unique v (L.left u)).symm ▸ hu, m⟩

theorem one_case (A : Finset G) (h : L.Approximate 1 A) :
    A.Nonempty ∧ (A : Set G) ⊆ L.power A 4 ∧
    (A.card : ℝ) ≤ 1 * A.card ∧ CosetNormal L A 0 0 1 := by
  have g := L.one_subgroup h
  refine ⟨⟨L.e,h.1.1⟩,?_,by simp,L.subgroup_coset A g⟩
  intro x hx
  have mem : ∀ a ∈ [x,L.e,L.e,L.e], a ∈ (A : Set G) := by simp; exact ⟨hx,h.1.1⟩
  refine ⟨[x,L.e,L.e,L.e],⟨rfl,mem⟩,?_⟩
  have p := L.subgroup_product g _ mem
  simpa [val,L.total_eq (L.right L.e),L.total_eq (L.right x)] using p
end BGT.Local
end

/- TotalGroup -/
noncomputable section
namespace BGT.Global
open scoped Pointwise
open Classical
variable {G : Type} [Group G] {Q M : Type} [Group M]

def total (G : Type) [Group G] : Local G where
  e := 1
  inv := Inv.inv
  mul a b c := a * b = c
  unique p q := p.symm.trans q
  assoc := by
    rintro a b c _ _ _ _ rfl rfl rfl rfl
    exact mul_assoc _ _ _
  left := one_mul
  right := mul_one
  leftInv := inv_mul_cancel
  rightInv := mul_inv_cancel

@[simp] theorem total_inv (x : G) : (total G).inv x = x⁻¹ := rfl

theorem product (l : List G) : (total G).Product l l.prod :=
  ⟨List.prod,rfl,by simp,rfl,fun _ _ _ _ _ => (List.prod_append).symm⟩

section
variable [DecidableEq G] {A : Finset G}

theorem power (A : Finset G) (n : ℕ) : (total G).power A n = ↑(A^n) := by
  ext x
  constructor
  · rintro ⟨w,⟨rfl,mem⟩,p⟩
    rw [p.unique _ (product w)]
    clear p
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.length_cons,pow_succ',List.prod_cons]
      exact Finset.mem_mul.mpr ⟨a,mem a (by simp),_,ih (by intro y hy; exact mem y (by simp [hy])),rfl⟩
  · change x ∈ A^n → _
    induction n generalizing x with
    | zero =>
      simp only [pow_zero,Finset.mem_one]
      rintro rfl
      exact ⟨[],⟨rfl,by simp⟩,product []⟩
    | succ n ih =>
      rw [pow_succ',Finset.mem_mul]
      rintro ⟨y,hy,z,hz,rfl⟩
      obtain ⟨w,⟨hw,mw⟩,p⟩ := ih z hz
      rw [p.unique _ (product w)]
      refine ⟨y::w,⟨by simp [hw],?_⟩,product (y::w)⟩
      simpa using And.intro hy mw

theorem approx {K : ℝ} (one : (1:G) ∈ A) (inv : ∀ x ∈ A, x⁻¹ ∈ A)
    (cover : ∃ X : Finset G, (1:G) ∈ X ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧ X ⊆ A^3 ∧
      (X.card:ℝ) ≤ K ∧ A^2 ⊆ X*A) : (total G).Approximate K A := by
  obtain ⟨X,e,i,s,c,b⟩ := cover
  rw [sq] at b
  refine ⟨⟨one,inv⟩,fun w _ => ⟨_,product w⟩,X,⟨e,i⟩,?_,c,?_⟩
  · rw [power]; exact s
  intro x hx
  exact Finset.mem_mul.mp (b (Finset.mem_mul.mpr hx))

end

namespace Window
variable (D : (total G).QuotientData Q)

def kernel : Subgroup G where
  carrier := D.H
  one_mem' := D.groupH.1.1
  inv_mem' := D.groupH.1.2 _
  mul_mem' := by
    intro x y hx hy
    obtain ⟨z,hz,m⟩ := D.groupH.2 x hx y hy
    exact (show x*y = z from m).symm ▸ hz

theorem conjugate {x y : G} (hx : x ∈ D.W) (hy : y ∈ kernel D) :
    x*y*x⁻¹ ∈ kernel D := by
  have inv : x⁻¹ ∈ D.W := D.symW.2 _ hx
  have e : (1:G) ∈ D.W := D.symW.1
  have b := D.inW hy
  have v : x*y*x⁻¹ ∈ D.V := by
    apply D.six.2
    refine ⟨[x,y,x⁻¹,1,1,1],⟨rfl,by simp [hx,b,inv,e]⟩,?_⟩
    simpa [mul_assoc] using product [x,y,x⁻¹,1,1,1]
  apply D.normal x (D.inV hx) y hy _ v
  simpa [mul_assoc] using product [x,y,x⁻¹]

theorem normalizes {x : G} (hx : x ∈ D.W) : x ∈ Subgroup.normalizer (kernel D) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨conjugate D hx,fun h => ?_⟩
  have b := conjugate D (show x⁻¹ ∈ D.W from D.symW.2 x hx) h
  simpa [mul_assoc] using b

theorem fiber {x y : G} (hx : x ∈ D.W) (hy : y ∈ D.W) (e : D.π x = D.π y) :
    x*y⁻¹ ∈ kernel D := by
  obtain ⟨z,h,m⟩ := (D.fibers x hx y hy).mp e
  exact (show x*y⁻¹ = z from m).symm ▸ h

theorem kernel_pi {x : G} (hx : x ∈ kernel D) : D.π x = D.quotient.e := by
  rw [← D.identity]
  exact (D.fibers x (D.inW hx) _ D.symW.1).mpr ⟨x,hx,show x * (1:G)⁻¹ = x by simp⟩

variable {U : Subgroup G} (f : U →* M)

/-- Relate a local class to the image of one of its representatives. -/
def Represents (q : Q) (m : M) : Prop :=
  ∃ x : U, x.val ∈ D.W ∧ D.π x.val = q ∧ f x = m

variable (sub : kernel D ≤ U) (kill : (kernel D).subgroupOf U ≤ f.ker)
include sub kill

theorem transfer {q : Q} {m : M} (h : Represents D f q m)
    {y : G} (hy : y ∈ D.W) (ey : D.π y = q) :
    ∃ b : y ∈ U, f ⟨y,b⟩ = m := by
  obtain ⟨x,hx,ex,rfl⟩ := h
  have k := fiber D hy hx (ey.trans ex.symm)
  have b : y ∈ U := by simpa using U.mul_mem (sub k) x.property
  refine ⟨b,?_⟩
  have t : f ((⟨y,b⟩ : U) * x⁻¹) = 1 := kill k
  rwa [map_mul,map_inv,mul_inv_eq_one] at t

theorem multiply {a b c : Q} {u v : M} (ha : Represents D f a u)
    (hb : Represents D f b v) (m : D.quotient.mul a b c) : Represents D f c (u*v) := by
  obtain ⟨x,hx,y,hy,z,hz,ex,ey,ez,p⟩ := (D.graph _ _ _).mp m
  obtain ⟨bx,fx⟩ := transfer D f sub kill ha hx ex
  obtain ⟨by',fy⟩ := transfer D f sub kill hb hy ey
  change x*y = z at p
  subst z
  exact ⟨(⟨x,bx⟩ : U) * ⟨y,by'⟩,hz,ez,by rw [map_mul,fx,fy]⟩

omit sub kill in
theorem inverse {q : Q} {m : M} (h : Represents D f q m) :
    Represents D f (D.quotient.inv q) m⁻¹ := by
  obtain ⟨x,hx,rfl,rfl⟩ := h
  exact ⟨x⁻¹,D.symW.2 _ hx,D.inverse _ hx,map_inv _ _⟩

variable {r : ℕ} {u : Fin r → Q} {g : Fin r → M}

def signed (g : Fin r → M) (l : Local.Letter r) : M :=
  if l.2 then g l.1 else (g l.1)⁻¹

def eval (g : Fin r → M) (w : Local.Word r) : M := (w.map (signed g)).prod

theorem word (lift : ∀ i, Represents D f (u i) (g i)) (w : Local.Word r) {q : Q}
    (prod : D.quotient.Product (w.map (D.quotient.readLetter u)) q) :
    Represents D f q (eval g w) := by
  induction w generalizing q with
  | nil =>
    rw [prod.nil _]
    exact ⟨1,D.symW.1,D.identity,map_one f⟩
  | cons a w ih =>
    obtain ⟨x,y,hx,hy,m⟩ := prod.cut _ [D.quotient.readLetter u a] (w.map _) rfl
    rw [hx.single _] at m
    have h : Represents D f (D.quotient.readLetter u a) (signed g a) := by
      unfold Local.readLetter signed
      split
      · exact lift _
      exact inverse D f (lift _)
    exact multiply D f sub kill h (ih hy) m

theorem same {q : Q} {x y : M} (hx : Represents D f q x) (hy : Represents D f q y) : x = y := by
  obtain ⟨z,hz,ez,rfl⟩ := hx
  obtain ⟨_,e⟩ := transfer D f sub kill hy hz ez
  exact e

end Window
end BGT.Global
end

/- FixedStatement -/
noncomputable section
namespace BGT.Fixed
open scoped Pointwise
open Classical LogRank

def alphabet (c b : ℕ) := (2*b+2)^(c+1)
def degreeFactor (c b : ℕ) := (2*b+2)*(c+1) + (1 + (1+2*c + (3+2*c)*c)) + 2
def base (c b : ℕ) := (alphabet c b+1)*(degreeFactor c b)^c + b + 1
def exponent (c b d : ℕ) := 12^d * base c b
def price (c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, m => price c d (4*m) * (16*(10*m+c+10)^2)

def param (k : ℕ) := 64^(2*exponent (k^261) (k^7) (k^261))
def scale (k : ℕ) := 2*(start k (param k) (k^261))^2
def length (k : ℕ) := 4 * (price (k^261) (k^261) (1000*scale k) * (4*scale k)) * 4
def steps (k : ℕ) := 300*(depth k+1)+k*length k+1
def loss (k : ℕ) := 2^(k^529) * (2^((param k)^260))^(steps k+1)
def count (k : ℕ) := k^length k * loss k
def threshold (k : ℕ) := (2*k^4)^2 * count ((2*k^4)^6)
def minimumRadius (d : ℝ) :=
  let p := growthParam d
  max 16 ((5 * count p * (2 * length p))^2)

def LogRankProgression : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1:G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, X ⊆ A^3 ∧ (X.card:ℝ) ≤ K ∧ A^2 ⊆ X*A) →
      ∃ (P : Finset G) (r : ℕ), P.Nonempty ∧ P ⊆ A^length k ∧
        A.card ≤ loss k * P.card ∧ 2^r ≤ ⌊K⌋₊^2 ∧
        CosetNormal (Global.total G) P r r ((4:ℝ)^r)

def LogRankSubgroup : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1:G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, X ⊆ A^3 ∧ (X.card:ℝ) ≤ K ∧ A^2 ⊆ X*A) →
      ∃ (U : Subgroup G) (I : Subgroup U) (_ : I.Normal),
        Finite I ∧ (I.map U.subtype : Set G) ⊆ (↑(A^length k) : Set G) ∧
        (∃ T : Finset G, T ⊆ A^length k ∧ Subgroup.closure (T:Set G) = U) ∧
        (∃ _ : Group.IsNilpotent (U ⧸ I),
          2^Group.nilpotencyClass (U ⧸ I) ≤ ⌊K⌋₊^2) ∧
        (∃ T : Finset (U ⧸ I), 2^T.card ≤ ⌊K⌋₊^2 ∧
          Subgroup.closure (T:Set (U ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := U))).card ≤ count k

def ExplicitDoubling : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k := max 2 ⌈K⌉₊
    let M := threshold k
    ∀ (G : Type) [Group G] [DecidableEq G] (A S : Finset G),
      A.Nonempty → ((A*A).card:ℝ) ≤ K * A.card →
      (1:G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → S^M ⊆ A →
      Structure (Subgroup.closure (S:Set G)) M ((2*k^4)^12) Set.univ

def ExplicitGrowth : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1:G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S:Set G) = ⊤ →
    ∀ r : ℕ, minimumRadius d ≤ r → ((S^r).card:ℝ) ≤ (r:ℝ)^d * S.card →
    Structure G (count (growthParam d)) (2^⌊30*d⌋₊) (↑(S^r))

def ExplicitAbsoluteGrowth : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1:G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S:Set G) = ⊤ →
    ∀ r : ℕ, minimumRadius d ≤ r → ((S^r).card:ℝ) ≤ (r:ℝ)^d →
    ∃ (H : Subgroup G) (_ : Group.IsNilpotent H), H.FiniteIndex ∧
      H.index ≤ (count (growthParam d)).factorial * (⌊(r:ℝ)^d⌋₊).factorial ∧
      Group.nilpotencyClass H ≤ ⌊30*d⌋₊ + 1

def ExplicitMargulis : Prop :=
  ∀ (X : Type) [MetricSpace X] (G : Type) [Group G] [MulAction G X],
    (∀ g : G, Isometry (fun y : X => g • y)) →
    ∀ K : ℕ, 1 ≤ K →
      (∀ y : X, ∃ F : Finset X, F.card ≤ K ∧
        Metric.ball y 4 ⊆ ⋃ z ∈ F, Metric.ball z 1) →
      ∀ x : X, (∀ t : ℝ, 0 < t → {g : G | dist (g • x) x < t}.Finite) →
        let k := max 2 K
        let M := threshold k
        Structure (Subgroup.closure {g : G | dist (g • x) x < 2/(M:ℝ)})
          M ((2*k^4)^12) Set.univ

end BGT.Fixed
end

/- Polynomial -/
noncomputable section
namespace BGT.LogRank
open Classical Finset
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G] {U : Subgroup G} {Z : ℕ → Subgroup G}
  {c i n b : ℕ} {W X : Finset G}

structure Series (U : Subgroup G) (Z : ℕ → Subgroup G) (c : ℕ) : Prop where
  top : Z c = U
  le : ∀ i, Z i ≤ U
  mono : Monotone Z
  normal : ∀ i {x y : G}, x ∈ U → y ∈ Z i → x⁻¹*y*x ∈ Z i
  comm : ∀ i {x y : G}, x ∈ U → y ∈ Z (i+1) → x*y*x⁻¹*y⁻¹ ∈ Z i

theorem in_pow (h : ∀ x ∈ W, x ∈ U) (n : ℕ) : ∀ x ∈ W^n, x ∈ U := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_mul.mp hx
    exact U.mul_mem (ih _ hy) (h _ hz)

theorem powers_cover (cov : W^2 ⊆ X*W) (n : ℕ) : W^(n+1) ⊆ X^n*W := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ W (n+1),pow_succ X,mul_assoc]
    exact (mul_subset_mul ih (Finset.Subset.refl _)).trans (by
      rw [mul_assoc,← sq]; exact mul_subset_mul (Finset.Subset.refl _) cov)

theorem mul_pow {x y : G} {m : ℕ} (a : x ∈ W^n) (b : y ∈ W^m) : x*y ∈ W^(n+m) := by
  rw [pow_add]; exact mul_mem_mul a b

theorem pad {x : G} {m : ℕ} (one : (1:G) ∈ W) (h : x ∈ W^n) (le : n ≤ m) :
    x ∈ W^m := pow_subset_pow_right one le h

namespace Series
variable (S : Series U Z c)
include S

omit [DecidableEq G] in
theorem times {x y z w : G} (h : x⁻¹*y ∈ Z i) (k : z⁻¹*w ∈ Z i) (hz : z ∈ U) :
    (x*z)⁻¹*(y*w) ∈ Z i := by
  simpa only [mul_assoc,mul_inv_rev,mul_inv_cancel_left] using
    (Z i).mul_mem (S.normal i hz h) k

omit S [DecidableEq G] in
theorem chain {x y z : G} (h : x⁻¹*y ∈ Z i) (k : y⁻¹*z ∈ Z i) :
    x⁻¹*z ∈ Z i := by
  simpa only [mul_assoc,mul_inv_cancel_left] using (Z i).mul_mem h k

def pool (x : G) : ℕ → Finset G → Finset G
  | 0, _ => {1}
  | i+1, Y => Y ∪ pool x i (Y.image (fun z => x⁻¹*z*x*z⁻¹))

omit S in
theorem pool_one (x : G) (Y : Finset G) (i : ℕ) : (1:G) ∈ pool x i Y := by
  induction i generalizing Y with
  | zero => simp [pool]
  | succ i ih => rw [pool]; exact mem_union_right _ (ih _)

omit S in
theorem pool_size (x : G) (Y : Finset G) (i : ℕ) :
    (pool x i Y).card ≤ i*Y.card+1 := by
  induction i generalizing Y with
  | zero => simp [pool]
  | succ i ih =>
    rw [pool,Nat.succ_mul]
    apply (card_union_le _ _).trans
    rw [add_comm (i*Y.card),add_assoc]
    exact Nat.add_le_add_left ((ih _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ card_image_le) _)) _

theorem pool_in {x : G} (hx : x ∈ U) {Y : Finset G} (hy : ∀ y ∈ Y, y ∈ Z i) :
    ∀ z ∈ pool x i Y, z ∈ Z i := by
  induction i generalizing Y with
  | zero => simp [pool]
  | succ i ih =>
    rw [pool]
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact hy z h
    apply S.mono (Nat.le_succ i)
    apply ih _ z h
    intro w hw
    obtain ⟨y,m,rfl⟩ := mem_image.mp hw
    simpa using S.comm i (U.inv_mem hx) (hy _ m)

theorem conj {x : G} (hx : x ∈ U) (j : ℕ) {Y : Finset G} (hy : ∀ y ∈ Y, y ∈ Z i)
    {y : G} (m : y ∈ Y) :
    ∃ z ∈ (pool x i Y)^((j+1)^i), z⁻¹*((x^j)⁻¹*y*x^j) ∈ Z 0 := by
  induction j generalizing i Y y with
  | zero =>
    cases i with
    | zero => exact ⟨1,one_mem_pow (pool_one _ _ _),by simpa using hy _ m⟩
    | succ i => exact ⟨y,by simp [pool,m],by simp⟩
  | succ j ih =>
    cases i with
    | zero => exact ⟨1,one_mem_pow (pool_one _ _ _),by
        simpa using S.normal 0 (U.pow_mem hx (j+1)) (hy _ m)⟩
    | succ i =>
      let f := fun z : G => x⁻¹*z*x*z⁻¹
      have low : ∀ a ∈ Y.image f, a ∈ Z i := by
        intro a ha
        obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        simpa [f] using S.comm i (U.inv_mem hx) (hy _ hb)
      obtain ⟨a,ma,ea⟩ := ih low (mem_image_of_mem f m)
      obtain ⟨b,mb,eb⟩ := ih hy m
      have ub := S.le _ (in_pow (S.pool_in hx hy) _ _ mb)
      refine ⟨a*b,?_,?_⟩
      · have inc : pool x i (Y.image f) ⊆ pool x (i+1) Y := by
          rw [pool]; exact subset_union_right
        apply pad (pool_one _ _ _) (mul_pow (Finset.pow_subset_pow_left inc ma) mb)
        rw [pow_succ _ i,pow_succ (j+1+1) i]
        rw [add_comm,← Nat.mul_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      · have h := S.times ea eb ub
        convert h using 2
        unfold f
        rw [pow_succ' x]
        group

theorem collect {x : G} (hx : x ∈ U) (hy : ∀ y ∈ X, y ∈ Z i)
    {z : G} (m : z ∈ X^n) :
    ∃ j ≤ n, ∃ w ∈ (pool x i (X.erase x))^(n*(n+1)^i), (x^j*w)⁻¹*z ∈ Z 0 := by
  let Y := pool x i (X.erase x)
  have one : (1:G) ∈ Y := pool_one _ _ _
  have sub : ∀ y ∈ X.erase x, y ∈ Z i := fun y h => hy y (mem_of_mem_erase h)
  induction n generalizing z with
  | zero =>
    simp at m
    exact ⟨0,le_rfl,1,one_mem_pow one,by simp [m]⟩
  | succ n ih =>
    rw [pow_succ'] at m
    obtain ⟨y,ey,v,ev,rfl⟩ := Finset.mem_mul.mp m
    obtain ⟨j,hj,w,mw,ew⟩ := ih ev
    have le : n*(n+1)^i ≤ n*(n+2)^i :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    by_cases h : y = x
    · subst y
      refine ⟨j+1,by omega,w,pad one mw (le.trans (Nat.mul_le_mul_right _ (by omega))),?_⟩
      simpa only [pow_succ' x,mul_assoc,mul_inv_rev,inv_mul_cancel_left] using ew
    obtain ⟨a,ma,ea⟩ := S.conj hx j sub (mem_erase.mpr ⟨h,ey⟩)
    have uw := S.le _ (in_pow (S.pool_in hx sub) _ _ mw)
    refine ⟨j,by omega,a*w,pad one (mul_pow ma mw) ?_,?_⟩
    · rw [Nat.succ_mul,add_comm _ ((n+1+1)^i)]
      exact Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) le
    have e : (x^j*a)⁻¹*(y*x^j) ∈ Z 0 := by
      simpa only [mul_assoc,mul_inv_rev] using ea
    rw [← mul_assoc (x^j)]
    apply chain (S.times e (show w⁻¹*w ∈ Z 0 by simp) uw)
    simpa only [mul_assoc,mul_inv_rev,inv_mul_cancel_left] using ew

def Count (I : Subgroup G) (X : Finset G) (d : ℕ) :=
  ∀ n : ℕ, ∃ F : Finset G, F.card ≤ (n+1)^d ∧
    ∀ z ∈ X^n, ∃ r ∈ F, r⁻¹*z ∈ I

theorem count (sub : ∀ x ∈ X, x ∈ Z i) (size : X.card ≤ b) :
    Count (Z 0) X (degree i b) := by
  induction i generalizing X b with
  | zero =>
    intro n
    exact ⟨{1},by simp [degree],fun z hz => ⟨1,by simp,by simpa using in_pow sub n _ hz⟩⟩
  | succ i ih =>
    suffices ∀ (h : ℕ) (B : Finset G), B.card ≤ h → ∀ {Y : Finset G} {d : ℕ},
        (∀ y ∈ Y, y ∈ Z (i+1)) → Y.card ≤ d → (∀ y ∈ Y, y ∈ Z i ∨ y ∈ B) →
        Count (Z 0) Y (level (i+1) (degree i) h d) by
      rw [degree]
      exact this b X size sub size fun _ hy => Or.inr hy
    intro h
    induction h with
    | zero =>
      intro B hb Y d low small hi
      have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero hb)
      rw [level]
      exact ih (fun y hy => (hi y hy).resolve_right (by simp [e])) small
    | succ h step =>
      intro B hb Y d low small hi
      by_cases existsBad : ∃ x ∈ Y, x ∉ Z i
      · obtain ⟨x,hx,bad⟩ := existsBad
        have E := (hi _ hx).resolve_left bad
        let V := pool x (i+1) (Y.erase x)
        have ux := S.le _ (low x hx)
        have rem : ∀ y ∈ Y.erase x, y ∈ Z (i+1) := fun y hy => low y (mem_of_mem_erase hy)
        have vs : V.card ≤ (i+1+1)*d+1 := (pool_size _ _ _).trans
          (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_succ _) (card_erase_le.trans small)) _)
        have top : ∀ y ∈ V, y ∈ Z i ∨ y ∈ B.erase x := by
          intro y hy
          rw [show V = _ from pool.eq_2 _ _ _] at hy
          rcases mem_union.mp hy with l|r
          · exact (hi y (mem_of_mem_erase l)).imp_right fun a =>
              mem_erase.mpr ⟨(mem_erase.mp l).1,a⟩
          left
          apply S.pool_in ux _ y r
          intro a ha
          obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
          simpa using S.comm i (U.inv_mem ux) (rem _ hz)
        have cv := step (B.erase x) (by rw [card_erase_of_mem E]; omega)
          (S.pool_in ux rem) vs top
        intro n
        obtain ⟨F,sz,cov⟩ := cv (n*(n+1)^(i+1))
        refine ⟨((range (n+1)).image (x^·))*F,card_mul_le.trans ?_,?_⟩
        · rw [level,pow_add,pow_one,pow_mul]
          apply Nat.mul_le_mul (card_image_le.trans (card_range _).le)
          apply sz.trans
          apply Nat.pow_le_pow_left
          apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n+1) (Nat.le_succ (i+1+1)))
          rw [pow_succ _ (i+1)]
          have a := Nat.one_le_pow (i+1) (n+1) (by omega)
          nlinarith
        intro z hz
        obtain ⟨j,hj,w,mw,ew⟩ := S.collect ux low hz
        obtain ⟨r,mr,er⟩ := cov _ mw
        exact ⟨x^j*r,mul_mem_mul (mem_image_of_mem _ (mem_range.mpr (by omega : j < n+1))) mr,
          chain (y := x^j*w) (by simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using er) ew⟩
      push Not at existsBad
      -- Use an empty exceptional alphabet at the next stage.
      have cv := step ∅ (by simp) (Y := Y) (d := (i+1+1)*d+1) low
        (small.trans (by nlinarith)) (fun y hy => Or.inl (existsBad y hy))
      intro n
      obtain ⟨F,sz,cov⟩ := cv n
      refine ⟨F,sz.trans (Nat.pow_le_pow_right (by omega) ?_),cov⟩
      rw [level]
      nlinarith


theorem growth (one : (1:G) ∈ W) (incl : ∀ x ∈ Z 0, x ∈ W)
    (cov : W^2 ⊆ X*W) (sub : ∀ x ∈ X, x ∈ U) (size : X.card ≤ b) (n : ℕ) :
    (W^n).card ≤ (n+1)^degree c (b+1) * (W^2).card := by
  obtain ⟨F,sz,h⟩ := S.count (i := c) (by rwa [S.top]) (size.trans (Nat.le_succ _)) n
  apply le_trans _ (Nat.mul_le_mul_right _ sz)
  apply le_trans _ (Finset.card_mul_le (s := F))
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp (powers_cover cov n (pad one hz (Nat.le_succ _)))
  obtain ⟨r,mr,er⟩ := h _ hx
  rw [sq]
  exact Finset.mem_mul.mpr ⟨r,mr,_,mul_mem_mul (incl _ er) hy,by group⟩

theorem good (one : (1:G) ∈ W) (incl : ∀ x ∈ Z 0, x ∈ W)
    (cov : W^2 ⊆ X*W) (sub : ∀ x ∈ X, x ∈ U) (size : X.card ≤ b) (u : ℕ) :
    ∃ t, u ≤ t ∧ t ≤ upper u ∧ (W^(64*t)).card ≤ ratio c b * (W^t).card := by
  let d := degree c (b+1)
  have eu : u+1 ≤ 64^(u+1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  have two : 2 ≤ 64^(u+1) := (by decide : 2 ≤ 64^1).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra! h
  have more (j : ℕ) (hj : j ≤ u+4) :
      ratio c b ^ j * (W^2).card ≤ (W^(64^(u+1+j))).card := by
    induction j with
    | zero => simpa using card_le_card (pow_subset_pow_right one two)
    | succ j ih =>
      have t := h (64^(u+1+j)) ((Nat.le_succ u).trans (eu.trans
        (Nat.pow_le_pow_right (by decide) (by omega)))) (Nat.pow_le_pow_right (by decide)
          (show u+1+j ≤ 2*u+5 by omega))
      rw [← Nat.add_assoc,pow_succ' (ratio c b),mul_assoc,pow_succ' 64]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans t.le
  have q := (more (u+4) le_rfl).trans (S.growth one incl cov sub size _)
  have bad := Nat.le_of_mul_le_mul_right q (card_pos.mpr ⟨_,one_mem_pow one⟩)
  let a := u+1+(u+4)
  have bound : 64^a + 1 ≤ 64^(a+1) := by
    rw [pow_succ]
    have := Nat.one_le_pow a 64 (by decide)
    omega
  apply (not_lt_of_ge (bad.trans (Nat.pow_le_pow_left bound d)))
  unfold ratio
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  change (a+1)*d < 4*(d+1)*(u+4)
  unfold a
  nlinarith

end Series
end BGT.LogRank
end

/- GrowthBalls -/
noncomputable section
namespace BGT.Balls
open scoped Pointwise
open Classical Finset
variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}

theorem symmetric (sym : ∀ x ∈ S, x⁻¹ ∈ S) (n : ℕ) :
    ∀ x ∈ S^n, x⁻¹ ∈ S^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_mul.mp hx
    rw [mul_inv_rev,pow_succ']
    exact mul_mem_mul (sym z hz) (ih y hy)

variable (one : (1:G) ∈ S) (sym : ∀ x ∈ S, x⁻¹ ∈ S)
  (gen : Subgroup.closure (S:Set G) = ⊤)
include one sym gen

/-- If a word ball stops meeting new left cosets, it meets every coset. -/
theorem stabilize (H : Subgroup G) (n : ℕ)
    (stable : (S^(n+1)).image (QuotientGroup.mk (s := H)) ⊆
      (S^n).image (QuotientGroup.mk (s := H))) : H.FiniteIndex := by
  let q := QuotientGroup.mk (s := H)
  let T := (S^n).image q
  let acts := fun x : G => ∀ y, q y ∈ T → q (x*y) ∈ T
  have act (x : G) (hx : x ∈ S) : acts x := by
    intro y hy
    obtain ⟨z,hz,e⟩ := mem_image.mp hy
    have d : q (x*z) = q (x*y) := by
      apply QuotientGroup.eq.mpr
      simpa [mul_assoc] using (QuotientGroup.eq.mp e : z⁻¹*y ∈ H)
    apply stable
    rw [pow_succ']
    exact mem_image.mpr ⟨_,mul_mem_mul hx hz,d⟩
  have mul {x y : G} (hx : acts x) (hy : acts y) : acts (x*y) := by
    intro z hz
    rw [mul_assoc]
    exact hx _ (hy z hz)
  have both (x : G) : acts x ∧ acts x⁻¹ := by
    have hx : x ∈ Subgroup.closure (S:Set G) := by rw [gen]; trivial
    refine Subgroup.closure_induction (p := fun g _ => acts g ∧ acts g⁻¹) ?_ ?_ ?_ ?_ hx
    · exact fun g hg => ⟨act g hg,act _ (sym g hg)⟩
    · simp [acts]
    · intro a b _ _ ha hb
      rw [mul_inv_rev]
      exact ⟨mul ha.1 hb.1,mul hb.2 ha.2⟩
    · intro a _ ha
      rw [inv_inv]
      exact ha.symm
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective (fun t : ↥T => t.val)
  intro z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
  have b := (both x).1 1 (mem_image_of_mem q (one_mem_pow one))
  rw [mul_one] at b
  exact ⟨⟨q x,b⟩,rfl⟩

theorem coset_growth (H : Subgroup G) (inf : ¬ H.FiniteIndex) (n : ℕ) :
    n+1 ≤ ((S^n).image (QuotientGroup.mk (s := H))).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt ih
    apply card_lt_card
    exact ⟨Finset.image_mono _ (pow_subset_pow_right one (Nat.le_succ n)),
      fun h => inf (stabilize one sym gen H n h)⟩

theorem outside (inf : Infinite G) (n : ℕ) : ∃ x ∈ S^(n+1), x ∉ S^n := by
  by_contra! h
  have fi := stabilize one sym gen (⊥ : Subgroup G) n (Finset.image_mono _ h)
  exact inf.not_finite ((Subgroup.finite_iff_finite_and_finiteIndex (⊥ : Subgroup G)).mpr
    ⟨inferInstance,fi⟩)

/-- At spacing three, a translate of S in the new shell misses the old ball. -/
theorem shell (inf : Infinite G) (n : ℕ) : (S^n).card + S.card ≤ (S^(n+3)).card := by
  obtain ⟨x,hx,out⟩ := outside one sym gen inf (n+1)
  let T := S.image (fun y => x*y)
  have dis : Disjoint (S^n) T := by
    rw [Finset.disjoint_left]
    intro z hz ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    apply out
    rw [pow_succ]
    simpa using mul_mem_mul hz (sym y hy)
  have sub : T ⊆ S^(n+3) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    rw [pow_succ]
    exact mul_mem_mul hx hy
  have c := card_le_card (Finset.union_subset (pow_subset_pow_right one
    (by omega : n ≤ n+3)) sub)
  rw [card_union_of_disjoint dis] at c
  have eq : T.card = S.card := card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
  rwa [eq] at c

theorem spaced (inf : Infinite G) (n : ℕ) :
    (n+1)*S.card ≤ (S^(3*n+1)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3*(n+1)+1 = 3*n+1+3 by omega,add_mul,one_mul]
    exact (Nat.add_le_add_right ih _).trans (shell one sym gen inf _)

theorem small_growth {R : ℕ} (big : 16 ≤ R) {d : ℝ} (low : d ≤ 1/2)
    (bound : ((S^R).card:ℝ) ≤ (R:ℝ)^d * S.card) : Finite G := by
  by_contra h
  let n := (R-1)/3
  have e : 3*n+1 ≤ R := by unfold n; omega
  have t := (spaced one sym gen ⟨h⟩ n).trans (card_le_card (pow_subset_pow_right one e))
  have p : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,one⟩)
  have b : ((n+1:ℕ):ℝ) ≤ (R:ℝ)^d := by
    apply le_of_mul_le_mul_right _ p
    exact (by exact_mod_cast t : ((n+1:ℕ):ℝ) * S.card ≤ (↑(S^R).card : ℝ)).trans bound
  have u := b.trans (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ R by exact_mod_cast (show 1 ≤ R by omega)) low)
  rw [← Real.sqrt_eq_rpow] at u
  have c : R ≤ 3*(n+1) := by unfold n; omega
  have l : 3 < n+1 := by unfold n; omega
  have v := c.trans_lt (Nat.mul_lt_mul_of_pos_right l (show 0 < n+1 by omega))
  apply not_lt_of_ge u
  rw [Real.sqrt_lt (by positivity) (by positivity),sq]
  exact_mod_cast v

end BGT.Balls
end

/- GrowthCover -/
noncomputable section
namespace BGT.Balls
open scoped Pointwise
open Classical Finset
variable {G : Type} [Group G] [DecidableEq G] {A : Finset G}

/-- A maximal family of disjoint left translates of A with centers
in A⁴ covers A⁴ when the translates are enlarged to translates of A². -/
theorem centers (one : (1:G) ∈ A) (sym : ∀ x ∈ A, x⁻¹ ∈ A) {K : ℝ}
    (bound : ((A^5).card:ℝ) ≤ K * A.card) :
    ∃ B ⊆ A^4, B.card ≤ ⌊K⌋₊ ∧ A^4 ⊆ B*A^2 := by
  let ok := fun B : Finset G =>
    ∀ x ∈ B, ∀ y ∈ B, ∀ u ∈ A, ∀ v ∈ A, x*u = y*v → x = y
  let F := (A^4).powerset.filter ok
  have empty : ∅ ∈ F := by simp [F,ok]
  obtain ⟨B,hB,maximal⟩ := exists_max_image F Finset.card ⟨_,empty⟩
  have sub := mem_powerset.mp (mem_filter.mp hB).1
  have dis := (mem_filter.mp hB).2
  have into (w : ↥B × ↥A) : w.1.val*w.2.val ∈ A^5 := by
    rw [pow_succ A 4]
    exact mul_mem_mul (sub w.1.property) w.2.property
  let f : ↥B × ↥A → ↥(A^5) := fun w => ⟨_,into w⟩
  have inj : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    have e : x.val*u.val = y.val*v.val := congrArg Subtype.val h
    have t : x = y := Subtype.ext (dis _ x.property _ y.property _ u.property _ v.property e)
    subst y
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  have card := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at card
  refine ⟨B,sub,Nat.le_floor ?_,?_⟩
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (card_pos.mpr ⟨_,one⟩) : (0:ℝ) < A.card)
    exact (by exact_mod_cast card : (B.card:ℝ)*A.card ≤ (↑(A^5).card:ℝ)).trans bound
  intro x hx
  by_contra out
  have away (y : G) (hy : y ∈ B) (u : G) (hu : u ∈ A) (v : G) (hv : v ∈ A)
      (e : x*u = y*v) : False := by
    apply out
    rw [sq]
    exact Finset.mem_mul.mpr ⟨y,hy,v*u⁻¹,mul_mem_mul hv (sym u hu),by
      rw [← mul_assoc,← e,mul_inv_cancel_right]⟩
  have fresh : x ∉ B := fun b => away x b _ one _ one rfl
  have more : insert x B ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub),?_⟩
    intro y hy z hz u hu v hv e
    rcases mem_insert.mp hy with rfl|a <;> rcases mem_insert.mp hz with rfl|b
    · rfl
    · exact (away _ b _ hu _ hv e).elim
    · exact (away _ a _ hv _ hu e.symm).elim
    exact dis _ a _ b _ hu _ hv e
  have t := maximal _ more
  rw [card_insert_of_notMem fresh] at t
  omega

theorem square_cover (one : (1:G) ∈ A) (sym : ∀ x ∈ A, x⁻¹ ∈ A) {K : ℝ}
    (bound : ((A^5).card:ℝ) ≤ K * A.card) :
    ∃ X : Finset G, (1:G) ∈ X ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧ X ⊆ (A^2)^3 ∧
      X.card ≤ 2*⌊K⌋₊+1 ∧ (A^2)^2 ⊆ X*A^2 := by
  obtain ⟨B,sub,c,cover⟩ := centers one sym bound
  let X := insert (1:G) (B ∪ B⁻¹)
  have incl : B ⊆ X := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  refine ⟨X,mem_insert_self _ _,?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | b
    · simp [X]
    rcases mem_union.mp b with bx|bx
    · exact mem_insert_of_mem (mem_union_right _ (Finset.mem_inv.mpr ⟨_,bx,rfl⟩))
    obtain ⟨y,hy,rfl⟩ := Finset.mem_inv.mp bx
    rw [inv_inv]
    exact incl hy
  · rw [← pow_mul]
    apply Finset.Subset.trans _ (pow_subset_pow_right one (by decide : 4 ≤ 2*3))
    intro x hx
    rcases mem_insert.mp hx with rfl | b
    · exact one_mem_pow one
    rcases mem_union.mp b with bx|bx
    · exact sub bx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_inv.mp bx
    exact symmetric sym 4 y (sub hy)
  · apply (card_insert_le _ _).trans
    have b := Finset.card_union_le B B⁻¹
    rw [Finset.card_inv] at b
    omega
  rw [← pow_mul]
  exact cover.trans (Finset.mul_subset_mul incl (Finset.Subset.refl _))

end BGT.Balls
end

/- Enlarge -/
noncomputable section
namespace BGT.LogRank
open Classical Finset
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G] {U : Subgroup G} {Z : ℕ → Subgroup G}
  {c i n b t k m d : ℕ} {W A X : Finset G}

structure Region (U I : Subgroup G) (W : Finset G) (b : ℕ) : Prop where
  one : (1:G) ∈ W
  sym : ∀ x ∈ W, x⁻¹ ∈ W
  incl : ∀ x ∈ I, x ∈ W
  sub : ∀ x ∈ W, x ∈ U
  cover : ∃ X : Finset G, X.card ≤ b ∧ (∀ x ∈ X, x ∈ U) ∧ W^2 ⊆ X*W

theorem Region.good (H : Region U (Z 0) W b) (S : Series U Z c) (u : ℕ) :
    ∃ t, u ≤ t ∧ t ≤ upper u ∧ (W^(64*t)).card ≤ ratio c b * (W^t).card := by
  obtain ⟨X,hx,sub,cov⟩ := H.cover
  exact S.good H.one H.incl cov sub hx u

def slice (W : Finset G) (U : Subgroup G) := W.filter (· ∈ U)

omit [DecidableEq G] in
theorem slice_sym (sym : ∀ x ∈ W, x⁻¹ ∈ W) (U : Subgroup G) :
    ∀ x ∈ slice W U, x⁻¹ ∈ slice W U := by
  intro x hx
  obtain ⟨h,m⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨sym x h,U.inv_mem m⟩

theorem cover_slice (one : (1:G) ∈ W) (sym : ∀ x ∈ W, x⁻¹ ∈ W)
    (good : (W^(64*t)).card ≤ b * (W^t).card) (I : Subgroup G) :
    ∃ F : Finset G, F.card ≤ b ∧ slice (W^(30*t)) I ⊆ slice (W^(2*t)) I * F := by
  let V := slice (W^(30*t)) I
  have small : (V*W^t).card ≤ b * (W^t).card := by
    apply le_trans _ good
    apply card_le_card
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_mul.mp hx
    exact pad one (mul_pow (mem_filter.mp hy).1 hz) (by omega)
  obtain ⟨F,sub,sz,cov⟩ := ruzsa_covering_mul (A := V) (B := W^t) (K := b)
    ⟨_,one_mem_pow one⟩ (by exact_mod_cast small)
  refine ⟨F⁻¹,by rw [card_inv]; exact_mod_cast sz,?_⟩
  intro x hx
  obtain ⟨y,hy,z,hz,e⟩ := Finset.mem_mul.mp (cov (slice_sym (Balls.symmetric sym _) I x hx))
  have zi : z ∈ I := by
    have : z = y⁻¹*x⁻¹ := by rw [← e,inv_mul_cancel_left]
    rw [this]
    exact I.mul_mem (I.inv_mem (mem_filter.mp (sub hy)).2) (I.inv_mem (mem_filter.mp hx).2)
  have len : z ∈ W^(2*t) := by
    obtain ⟨a,ma,v,mv,rfl⟩ := Finset.mem_div.mp hz
    rw [div_eq_mul_inv,two_mul]
    exact mul_pow ma (Balls.symmetric sym _ _ mv)
  exact Finset.mem_mul.mpr ⟨z⁻¹,mem_filter.mpr ⟨Balls.symmetric sym _ _ len,I.inv_mem zi⟩,
    y⁻¹,Finset.mem_inv.mpr ⟨y,hy,rfl⟩,by rw [← mul_inv_rev,e,inv_inv]⟩

def expand (W : Finset G) (I : Subgroup G) (t : ℕ) := W ∪ slice (W^(2*t)) I

theorem expand_left (I : Subgroup G) (t : ℕ) : W ⊆ expand W I t := subset_union_left

theorem expand_bound (one : (1:G) ∈ W) (ht : 1 ≤ t) (I : Subgroup G) :
    expand W I t ⊆ W^(2*t) := by
  intro x hx
  rcases mem_union.mp hx with a|a
  · exact pad one (by simpa using a : x ∈ W^1) (by omega)
  exact (mem_filter.mp a).1

theorem into_power (one : (1:G) ∈ W) (hn : 1 ≤ n) : W ⊆ W^n := by
  simpa only [pow_one] using (pow_subset_pow_right one hn)

namespace Series
variable (S : Series U Z c) (H : Region U (Z 0) W b)
include S H

theorem reduce (n i t : ℕ) {y : G} (hy : y ∈ (expand W (Z i) t)^n) :
    ∃ z ∈ W^n, z⁻¹*y ∈ Z i := by
  induction n generalizing y with
  | zero =>
    simp at hy
    exact ⟨1,one_mem_pow H.one,by simp [hy]⟩
  | succ n ih =>
    rw [pow_succ] at hy ⊢
    obtain ⟨a,ha,v,hv,rfl⟩ := Finset.mem_mul.mp hy
    obtain ⟨z,mz,ez⟩ := ih ha
    rcases mem_union.mp hv with u|u
    · exact ⟨_,mul_mem_mul mz u,S.times ez (show v⁻¹*v ∈ Z i by simp) (H.sub _ u)⟩
    exact ⟨_,mul_mem_mul mz H.one,S.times ez (show (1:G)⁻¹*v ∈ Z i by
      simpa using (mem_filter.mp u).2) U.one_mem⟩

theorem upgrade (i : ℕ) (ht : 1 ≤ t)
    (good : (W^(64*t)).card ≤ ratio c b * (W^t).card) :
    Region U (Z 0) ((expand W (Z i) t)^4) (b^9*ratio c b) := by
  let E := expand W (Z i) t
  have inc : W ⊆ E := expand_left _ _
  have one := inc H.one
  have sym : ∀ x ∈ E, x⁻¹ ∈ E := by
    intro x hx
    rcases mem_union.mp hx with a|a
    · exact inc (H.sym x a)
    exact mem_union_right _ (slice_sym (Balls.symmetric H.sym _) _ x a)
  have sub := fun x (hx : x ∈ E) => in_pow H.sub _ _ (expand_bound H.one ht _ hx)
  obtain ⟨X,cx,_,cov⟩ := H.cover
  obtain ⟨F,cf,cover⟩ := cover_slice H.one H.sym good (Z i)
  have growth : (E^10).card ≤ b^9*ratio c b * (E^2).card := by
    have bound : E^10 ⊆ X^9*(E^2)*F := by
      intro y hy
      obtain ⟨z,mz,ez⟩ := S.reduce H 10 i t hy
      have len := pow_subset_pow_left (n := 10) (expand_bound H.one ht (Z i)) hy
      rw [← pow_mul] at len
      have sm : z⁻¹*y ∈ slice (W^(30*t)) (Z i) := mem_filter.mpr
        ⟨pad H.one (mul_pow (Balls.symmetric H.sym _ _ mz) len) (by omega),ez⟩
      obtain ⟨a,ha,f,hf,ef⟩ := Finset.mem_mul.mp (cover sm)
      obtain ⟨x,hx,w,hw,e⟩ := Finset.mem_mul.mp (powers_cover cov 9 mz)
      rw [sq]
      exact Finset.mem_mul.mpr ⟨_,mul_mem_mul hx (mul_mem_mul (inc hw)
        (mem_union_right _ ha)),_,hf,by rw [← mul_assoc x,e,mul_assoc,ef,mul_inv_cancel_left]⟩
    apply (card_le_card bound).trans
    apply card_mul_le.trans
    rw [mul_right_comm (b^9)]
    exact Nat.mul_le_mul (card_mul_le.trans (Nat.mul_le_mul_right _
      (card_pow_le.trans (Nat.pow_le_pow_left cx 9)))) cf
  obtain ⟨B,hB,cb,cc⟩ := Balls.centers (A := E^2) (K := ↑(b^9*ratio c b))
    (one_mem_pow one) (Balls.symmetric sym _) (by rw [← pow_mul]; exact_mod_cast growth)
  rw [← pow_mul] at hB
  rw [← pow_mul,← pow_mul] at cc
  rw [Nat.floor_natCast] at cb
  refine ⟨one_mem_pow one,Balls.symmetric sym _,fun _ h =>
    into_power one (by decide) (inc (H.incl _ h)),in_pow sub _,B,cb,
    fun _ h => in_pow sub _ _ (hB h),?_⟩
  rw [← pow_mul]
  exact cc

omit S H in
theorem enlarged_bound {j u : ℕ} (ht : 1 ≤ t) (hi : t ≤ u)
    (one : (1:G) ∈ A) (hv : (1:G) ∈ W) (sub : W ⊆ A^j) (I : Subgroup G) :
    (expand W I t)^4 ⊆ A^(j*(8*u)) := by
  have a := pow_subset_pow_left (n := 4) (expand_bound hv ht I)
  rw [← pow_mul] at a
  rw [pow_mul]
  exact a.trans ((pow_subset_pow_left sub).trans
    (pow_subset_pow_right (one_mem_pow one) (by omega)))

omit H in
theorem amplify (base : Region U (Z 0) A (k^7)) (hd : d ≤ c) (m : ℕ) :
    ∃ W : Finset G, Region U (Z 0) W (covers c k d) ∧ A ⊆ W ∧ W ⊆ A^(cost c d m) ∧
      ∀ x ∈ A, ∀ y ∈ W^m, ∃ z ∈ W^d, z⁻¹*(y⁻¹*x*y) ∈ Z (c-d) := by
  induction d generalizing m with
  | zero =>
    refine ⟨A,base,Finset.Subset.refl _,by simp [cost],?_⟩
    intro x hx y hy
    have uy := in_pow base.sub _ _ hy
    refine ⟨1,one_mem_pow base.one,?_⟩
    rw [Nat.sub_zero,S.top]
    exact U.mul_mem (U.inv_mem U.one_mem) (U.mul_mem (U.mul_mem (U.inv_mem uy)
      (base.sub x hx)) uy)
  | succ d ih =>
    obtain ⟨V,R,inc,sub,h⟩ := ih (by omega) (4*m)
    obtain ⟨t,lo,hi,good⟩ := R.good S (10*m+c+10)
    let i := c-(d+1)
    have eq : c-d = i+1 := by unfold i; omega
    let E := expand V (Z (i+1)) t
    have ve : V ⊆ E := expand_left _ _
    have one : (1:G) ∈ E := ve R.one
    have ew : E ⊆ E^4 := into_power one (by decide)
    have ht : 1 ≤ t := (show 1 ≤ 10*m+c+10 by omega).trans lo
    rw [covers]
    refine ⟨E^4,S.upgrade R _ ht good,inc.trans (ve.trans ew),?_,?_⟩
    · rw [cost]
      exact enlarged_bound ht hi base.one R.one sub _
    intro x hx y hy
    rw [← pow_mul] at hy
    obtain ⟨z,mz,ez⟩ := S.reduce R (4*m) (i+1) t hy
    obtain ⟨v,mv,ev⟩ := h x hx z mz
    rw [eq] at ev
    have zz := in_pow R.sub _ _ mz
    have zlen := mul_pow (mul_pow (Balls.symmetric R.sym _ _ mz)
      (show x ∈ V^1 by simpa using inc hx)) mz
    have err : v⁻¹*(z⁻¹*x*z) ∈ slice (V^(2*t)) (Z (i+1)) := mem_filter.mpr
      ⟨pad R.one (mul_pow (Balls.symmetric R.sym _ _ mv) zlen) (by omega),ev⟩
    have short : z⁻¹*x*z ∈ E^(d+1) := by
      rw [pow_succ]
      exact Finset.mem_mul.mpr ⟨v,pow_subset_pow_left ve mv,_,mem_union_right _ err,
        mul_inv_cancel_left _ _⟩
    have uz := U.mul_mem (U.mul_mem (U.inv_mem zz) (base.sub _ hx)) zz
    refine ⟨_,pow_subset_pow_left ew short,?_⟩
    convert S.comm i (U.inv_mem uz) ((Z (i+1)).inv_mem ez) using 1
    group

omit H in
theorem control (base : Region U (Z 0) A (k^7)) (m : ℕ) :
    ∃ W : Finset G, Region U (Z 0) W (covers c k c) ∧ A ⊆ W ∧ W ⊆ A^(cost c c m) ∧
      ∀ x ∈ A, ∀ y ∈ W^m, y⁻¹*x*y ∈ W^(c+1) := by
  obtain ⟨V,R,inc,sub,h⟩ := S.amplify base (le_refl c) m
  refine ⟨V,R,inc,sub,?_⟩
  intro x hx y hy
  obtain ⟨z,mz,ez⟩ := h x hx y hy
  rw [Nat.sub_self] at ez
  rw [pow_succ]
  exact Finset.mem_mul.mpr ⟨_,mz,_,R.incl _ ez,mul_inv_cancel_left _ _⟩

end Series

theorem smooth_scale {h p L : ℕ} (one : (1:G) ∈ W) (ht : (h+1)*(L*p+1) ≤ t)
    (good : (W^(64*t)).card ≤ p * (W^t).card) :
    ∃ v, t ≤ v ∧ v ≤ 2*t ∧ L*((W^(2*v+h)).card-(W^(2*v)).card) ≤ (W^(2*v)).card := by
  by_contra! fail
  let V := fun j => (W^(2*(t+h*j))).card
  have more (j : ℕ) (hj : j ≤ L*p+1) : j*(W^t).card ≤ L*V j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have b : h*(j+1) ≤ t := (Nat.mul_le_mul (Nat.le_succ h) hj).trans ht
      rw [Nat.mul_succ] at b
      have e := fail (t+h*j) (by omega) (by omega)
      have a : (W^t).card ≤ V j := card_le_card (pow_subset_pow_right one (by omega))
      have g : (W^(2*(t+h*j)+h)).card ≤ V (j+1) :=
        card_le_card (pow_subset_pow_right one (by rw [Nat.mul_succ]; omega))
      have diff : (W^t).card ≤ L*(V (j+1)-V j) :=
        (a.trans e.le).trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right g _))
      rw [Nat.mul_sub] at diff
      have v : L * V j ≤ L * V (j+1) :=
        Nat.mul_le_mul_left _ (card_le_card (pow_subset_pow_right one (by rw [Nat.mul_succ]; omega)))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add (ih (by omega)) diff).trans_eq (Nat.add_sub_of_le v)
  have last : V (L*p+1) ≤ p*(W^t).card := by
    have b := (Nat.mul_le_mul_right (L*p+1) (Nat.le_succ h)).trans ht
    exact (card_le_card (pow_subset_pow_right one (by omega))).trans good
  have bad := (more _ le_rfl).trans (Nat.mul_le_mul_left _ last)
  rw [← mul_assoc L p] at bad
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right bad (card_pos.mpr ⟨_,one_mem_pow one⟩))

end BGT.LogRank
end

/- Frozen -/
noncomputable section
namespace BGT.LogRank.Series
open Classical Finset Fixed
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G] {U : Subgroup G} {Z : ℕ → Subgroup G}
  {c i n b j k l : ℕ} {W X Y T : Finset G} {v w x y : G}

/-- Use only commutators with original letters. Each new generator has a
short spelling, so we can also conjugate by words in the enlarged alphabet. -/
def letters (X : Finset G) : ℕ → Finset G
  | 0 => X
  | d+1 => letters X d ∪ ((letters X d ×ˢ X).image
      (fun p => p.1⁻¹*p.2⁻¹*p.1*p.2))

theorem letters_sub (X : Finset G) (d : ℕ) : X ⊆ letters X d := by
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ _ e => exact e.trans subset_union_left

theorem letters_size (size : X.card ≤ b) (d : ℕ) :
    (letters X d).card ≤ (b+1)^(d+1) := by
  induction d with
  | zero => simpa [letters] using size.trans (Nat.le_succ b)
  | succ d ih =>
    rw [letters,pow_succ,mul_add,mul_one,add_comm]
    apply (card_union_le _ _).trans
    apply Nat.add_le_add ih
    exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul ih size)

theorem spelling (one : (1:G) ∈ X) (sym : ∀ x ∈ X, x⁻¹ ∈ X) (d : ℕ) :
    letters X d ⊆ X^(4^d) := by
  induction d with
  | zero => simp [letters]
  | succ d ih =>
    have u : X ⊆ X^(4^d) := (letters_sub _ _).trans ih
    intro x hx
    rcases mem_union.mp hx with a|a
    · exact pad one (ih a) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    obtain ⟨⟨y,z⟩,m,rfl⟩ := mem_image.mp a
    obtain ⟨p,q⟩ := mem_product.mp m
    rw [pow_succ,show 4^d*4=4^d+4^d+4^d+4^d by omega]
    exact mul_pow (mul_pow (mul_pow (Balls.symmetric sym _ _ (ih p)) (u (sym _ q))) (ih p)) (u q)

variable (S : Series U Z c)
include S

omit [DecidableEq G] in
theorem bracket (hx : x ∈ U) (hy : y ∈ Z (i+1)) :
    y⁻¹*x⁻¹*y*x ∈ Z i := by
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using
    (Z i).inv_mem (S.comm i (U.inv_mem hx) ((Z (i+1)).inv_mem hy))

theorem truncate (sub : ∀ x ∈ X, x ∈ U) (d j : ℕ) (hj : j ≤ c) :
    ∀ x ∈ letters X d, x ∈ letters X j ∨ x ∈ Z (c-j) := by
  induction j generalizing d with
  | zero =>
    rw [Nat.sub_zero,S.top]
    induction d with
    | zero => exact fun _ h => .inr (sub _ h)
    | succ d ih =>
      intro x hx
      rcases mem_union.mp hx with a|a
      · exact ih _ a
      obtain ⟨⟨y,z⟩,m,rfl⟩ := mem_image.mp a
      obtain ⟨p,q⟩ := mem_product.mp m
      have u := (ih _ p).elim (sub _) id
      exact .inr (U.mul_mem (U.mul_mem (U.mul_mem (U.inv_mem u) (U.inv_mem (sub _ q))) u) (sub _ q))
  | succ j ih =>
    induction d with
    | zero => exact fun _ h => .inl (letters_sub _ _ h)
    | succ d rec =>
      intro x hx
      rcases mem_union.mp hx with a|a
      · exact rec _ a
      obtain ⟨⟨y,z⟩,m,rfl⟩ := mem_image.mp a
      obtain ⟨p,q⟩ := mem_product.mp m
      rcases ih d (by omega) _ p with h|h
      · exact .inl (mem_union_right _ (mem_image.mpr ⟨(y,z),mem_product.mpr ⟨h,q⟩,rfl⟩))
      rw [show c-j=c-(j+1)+1 by omega] at h
      exact .inr (S.bracket (sub _ q) h)

omit S in
structure Dictionary (U : Subgroup G) (Z : ℕ → Subgroup G) (X Y : Finset G) (l : ℕ) : Prop where
  one : (1:G) ∈ X
  sub : ∀ x ∈ X, x ∈ U
  unit : (1:G) ∈ Y
  spell : Y ⊆ X^l
  closed : ∀ y ∈ Y, ∀ x ∈ X, y⁻¹*x⁻¹*y*x ∈ Y ∨ y⁻¹*x⁻¹*y*x ∈ Z 0

variable (D : Dictionary U Z X Y l)
include D

theorem conjugated (hv : v ∈ X^j) (hy : y ∈ Y ∨ y ∈ Z 0) (lo : y ∈ Z i)
    (bound : Z i ≤ Z k) :
    ∃ z ∈ (slice Y (Z k))^((j+1)^i), z⁻¹*(v⁻¹*y*v) ∈ Z 0 := by
  have one : (1:G) ∈ slice Y (Z k) := mem_filter.mpr ⟨D.unit,(Z _).one_mem⟩
  have su : ∀ x ∈ slice Y (Z k), x ∈ U := fun _ h => S.le _ (mem_filter.mp h).2
  induction j generalizing y i v with
  | zero =>
    simp at hv
    subst v
    rcases hy with m|m
    · exact ⟨y,by simp [slice,m,bound lo],by simp⟩
    exact ⟨1,one_mem_pow one,by simpa⟩
  | succ j ih =>
    cases i with
    | zero => exact ⟨1,one_mem_pow one,by simpa using S.normal _ (in_pow D.sub _ _ hv) lo⟩
    | succ i =>
      rcases hy with m|m
      · rw [pow_succ'] at hv
        obtain ⟨x,hx,u,hu,rfl⟩ := Finset.mem_mul.mp hv
        obtain ⟨a,ma,ea⟩ := ih hu (.inl m) lo bound
        obtain ⟨b,mb,eb⟩ := ih hu (D.closed _ m _ hx) (S.bracket (D.sub _ hx) lo)
          ((S.mono (Nat.le_succ i)).trans bound)
        refine ⟨a*b,pad one (mul_pow ma mb) ?_,?_⟩
        · rw [pow_succ _ i,pow_succ (j+1+1) i,← Nat.mul_succ]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        have e := S.times ea eb (in_pow su _ _ mb)
        convert e using 2
        group
      exact ⟨1,one_mem_pow one,by simpa using S.normal _ (in_pow D.sub _ _ hv) m⟩

/-- Move a letter across a word v in the presence of a suffix w. Only the
commutator is charged to the next layer. -/
theorem move (hv : v ∈ X^j) (hw : w ∈ X^k) (hy : y ∈ Y) (lo : y ∈ Z (i+1)) :
    ∃ z ∈ (slice Y (Z i))^(j*(j+k+1)^i), (v*y*w*z)⁻¹*(y*v*w) ∈ Z 0 := by
  have one : (1:G) ∈ slice Y (Z i) := mem_filter.mpr ⟨D.unit,(Z _).one_mem⟩
  induction j generalizing v with
  | zero =>
    simp at hv
    exact ⟨1,one_mem_pow one,by simp [hv,mul_assoc]⟩
  | succ j ih =>
    rw [pow_succ'] at hv
    obtain ⟨x,hx,u,hu,rfl⟩ := Finset.mem_mul.mp hv
    obtain ⟨a,ma,ea⟩ := ih hu
    obtain ⟨b,mb,eb⟩ := S.conjugated D (mul_pow hu hw) (D.closed _ hy _ hx)
      (S.bracket (D.sub _ hx) lo) le_rfl
    refine ⟨a*b,pad one (mul_pow ma mb) ?_,?_⟩
    · rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have ub := S.le _ (in_pow (fun _ m => (mem_filter.mp m).2) _ _ mb)
    have e := S.times ea eb ub
    convert e using 1
    group

omit S in
theorem spell_word (sub : T ⊆ Y) (hv : v ∈ T^j) : v ∈ X^(j*l) := by
  rw [mul_comm,pow_mul]
  exact Finset.pow_subset_pow_left (sub.trans D.spell) hv

theorem extract_letter (sub : T ⊆ Y) (low : ∀ t ∈ T, t ∈ Z (i+1))
    (hx : x ∈ T) (hz : v ∈ T^n) {B : ℕ}
    (big : n*l * (2*(n*l)+1)^i ≤ B) :
    ∃ j ≤ n, ∃ w ∈ (insert 1 (T.erase x))^n, ∃ a ∈ (slice Y (Z i))^(n*B),
      (x^j*w*a)⁻¹*v ∈ Z 0 := by
  let R := insert 1 (T.erase x)
  have one : (1:G) ∈ R := mem_insert_self ..
  have sy : R ⊆ Y := insert_subset D.unit ((erase_subset ..).trans sub)
  have unit : (1:G) ∈ slice Y (Z i) := mem_filter.mpr ⟨D.unit,(Z _).one_mem⟩
  induction n generalizing v with
  | zero =>
    simp at hz
    exact ⟨0,le_rfl,1,one_mem_pow one,1,one_mem_pow unit,by simp [hz]⟩
  | succ n ih =>
    rw [pow_succ'] at hz
    obtain ⟨y,hy,z,mz,rfl⟩ := Finset.mem_mul.mp hz
    have le : n*l ≤ (n+1)*l := Nat.mul_le_mul_right _ (Nat.le_succ n)
    obtain ⟨j,hj,w,mw,a,ma,ea⟩ := ih mz (le_trans (by gcongr) big)
    rw [Nat.succ_mul n B]
    by_cases h : y = x
    · subst y
      refine ⟨j+1,by omega,w,pad one mw (Nat.le_succ _),a,pad unit ma (by omega),?_⟩
      simpa only [pow_succ' x,mul_assoc,mul_inv_rev,inv_mul_cancel_left] using ea
    have pv : x^j ∈ T^j := Finset.pow_mem_pow hx
    obtain ⟨d,md,ed⟩ := S.move D (spell_word D sub pv) (spell_word D sy mw) (sub hy) (low y hy)
    have jl := (Nat.mul_le_mul_right l hj).trans le
    refine ⟨j,by omega,y*w,?_,d*a,pad unit (mul_pow md ma) ?_,?_⟩
    · rw [pow_succ']
      exact mul_mem_mul (mem_insert_of_mem (mem_erase.mpr ⟨h,hy⟩)) mw
    · rw [add_comm _ (n*B)]
      exact Nat.add_le_add_left ((Nat.mul_le_mul jl
        (Nat.pow_le_pow_left (by omega) i)).trans big) _
    have ua := S.le _ (in_pow (fun _ m => (mem_filter.mp m).2) _ _ ma)
    have e := S.times ed (show a⁻¹*a ∈ Z 0 by simp) ua
    rw [← mul_assoc (x^j),← mul_assoc _ d]
    apply chain e
    simpa only [mul_assoc,mul_inv_rev,inv_mul_cancel_left] using ea

/-- Collect all letters before recursively collecting the errors. The
word being sorted stays of length n during the whole pass. -/
theorem sort_layer (sub : T ⊆ Y) (low : ∀ t ∈ T, t ∈ Z (i+1)) (h : ℕ)
    (card : (T.erase 1).card ≤ h) (n B : ℕ) (big : n*l * (2*(n*l)+1)^i ≤ B) :
    ∃ F : Finset G, F.card ≤ (n+1)^h ∧ ∀ z ∈ T^n,
      ∃ r ∈ F, ∃ a ∈ (slice Y (Z i))^(h*(n*B)), (r*a)⁻¹*z ∈ Z 0 := by
  have one : (1:G) ∈ slice Y (Z i) := mem_filter.mpr ⟨D.unit,(Z _).one_mem⟩
  have empty {T : Finset G} (ne : ¬ (T.erase 1).Nonempty) (h : ℕ) :
      ∃ F : Finset G, F.card ≤ (n+1)^h ∧ ∀ z ∈ T^n,
        ∃ r ∈ F, ∃ a ∈ (slice Y (Z i))^(h*(n*B)), (r*a)⁻¹*z ∈ Z 0 := by
    have s : T ⊆ (1 : Finset G) := fun x hx => mem_one.mpr
      (by_contra fun p => ne ⟨x,mem_erase.mpr ⟨p,hx⟩⟩)
    refine ⟨{1},by rw [card_singleton]; exact Nat.one_le_pow _ _ (by omega),
      fun z hz => ⟨1,by simp,1,one_mem_pow one,?_⟩⟩
    have m := Finset.pow_subset_pow_left s hz
    simp at m
    simp [m]
  induction h generalizing T with
  | zero => exact empty (fun m => (Nat.not_lt_of_ge card) (card_pos.mpr m)) _
  | succ h ih =>
      by_cases ne : (T.erase 1).Nonempty
      case neg => exact empty ne _
      obtain ⟨x,hx⟩ := ne
      obtain ⟨nx,mx⟩ := mem_erase.mp hx
      let R := insert 1 (T.erase x)
      have sy : R ⊆ Y := insert_subset D.unit ((erase_subset ..).trans sub)
      have lo : ∀ t ∈ R, t ∈ Z (i+1) := by
        intro t ht
        rcases mem_insert.mp ht with rfl|e
        · exact (Z _).one_mem
        exact low _ (mem_of_mem_erase e)
      have small : (R.erase 1).card ≤ h := by
        unfold R
        rw [erase_insert_eq_erase,erase_right_comm,card_erase_of_mem hx]
        omega
      obtain ⟨F,sz,cov⟩ := ih sy lo small
      refine ⟨((range (n+1)).image (x^·))*F,card_mul_le.trans ?_,?_⟩
      · rw [pow_succ']
        exact Nat.mul_le_mul (card_image_le.trans (card_range _).le) sz
      intro z hz
      obtain ⟨j,hj,w,mw,a,ma,ea⟩ := S.extract_letter D sub low mx hz big
      obtain ⟨r,mr,d,md,ed⟩ := cov _ mw
      rw [Nat.succ_mul]
      refine ⟨x^j*r,mul_mem_mul (mem_image_of_mem _ (mem_range.mpr (by omega : j<n+1))) mr,
        d*a,mul_pow md ma,?_⟩
      have ua := S.le _ (in_pow (fun _ m => (mem_filter.mp m).2) _ _ ma)
      have e := S.times ed (show a⁻¹*a ∈ Z 0 by simp) ua
      apply chain _ ea
      simpa only [mul_assoc,mul_inv_rev,inv_mul_cancel_left] using e

omit S D in
theorem error_length (b : ℕ) (hn : 0 < n) (hi : i ≤ c) :
    alphabet c b * (n * (n*4^c * (2*(n*4^c)+1)^i)) + 1 ≤ (n+1)^(degreeFactor c b - 1) := by
  let m := n+1
  have two : 2 ≤ m := by unfold m; omega
  have h : alphabet c b ≤ m^((2*b+2)*(c+1)) := by
    rw [alphabet,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left two _)) _
  have f : n*4^c ≤ m^(1+2*c) := by
    rw [pow_add,pow_one,pow_mul]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (Nat.pow_le_pow_left two 2) _)
  have g : 2*(n*4^c)+1 ≤ m^(3+2*c) := by
    rw [show 3+2*c=2+(1+2*c) by omega,pow_add]
    have w := Nat.mul_le_mul (Nat.pow_le_pow_left two 2) f
    have := Nat.mul_pos hn (by positivity : 0 < 4^c)
    omega
  have u := Nat.mul_le_mul h (Nat.mul_le_mul (show n ≤ m^1 by simp [m])
    (Nat.mul_le_mul f ((Nat.pow_le_pow_left g i).trans (Nat.pow_le_pow_right (by positivity) hi))))
  rw [← pow_mul,← pow_add,← pow_add,← pow_add] at u
  unfold degreeFactor
  rw [show ∀ x : ℕ, x+2-1=x+1 by intro; omega,pow_succ]
  apply le_trans (Nat.add_le_add_right u 1)
  change m^_ + 1 ≤ m^_ * m
  have pos (j : ℕ) : 1 ≤ m^j := Nat.one_le_pow _ _ (by omega)
  nlinarith [pos ((2*b+2)*(c+1)+(1+(1+2*c+(3+2*c)*c)))]

omit D in
theorem frozen_count (dict : Dictionary U Z X Y (4^c)) (size : Y.card ≤ alphabet c b)
    (hi : i ≤ c) (sub : T ⊆ Y) (low : ∀ t ∈ T, t ∈ Z i) :
    Count (Z 0) T ((alphabet c b+1)*(degreeFactor c b)^i) := by
  induction i generalizing T with
  | zero =>
    intro n
    exact ⟨{1},by rw [card_singleton]; exact Nat.one_le_pow _ _ (by omega),
      fun z hz => ⟨1,by simp,by simpa using in_pow low n _ hz⟩⟩
  | succ i ih =>
    intro n
    by_cases hn : n = 0
    · simp [hn]
      exact ⟨{1},by simp⟩
    let B := n*4^c * (2*(n*4^c)+1)^i
    let N := alphabet c b * (n*B)
    have small : (T.erase 1).card ≤ alphabet c b :=
      (card_le_card ((erase_subset ..).trans sub)).trans size
    obtain ⟨F,sz,cov⟩ := S.sort_layer dict sub low _ small n B le_rfl
    have t : slice Y (Z i) ⊆ Y := filter_subset ..
    obtain ⟨M,sz',cov'⟩ := ih (by omega) t (fun _ m => (mem_filter.mp m).2) N
    refine ⟨F*M,card_mul_le.trans ?_,?_⟩
    · apply (Nat.mul_le_mul sz (sz'.trans
        (Nat.pow_le_pow_left (error_length b (Nat.pos_of_ne_zero hn) (by omega : i ≤ c)) _))).trans
      rw [← pow_mul,← pow_add,pow_succ (degreeFactor c b),← mul_assoc (alphabet c b+1)]
      apply Nat.pow_le_pow_right (by omega)
      have p : 1 ≤ degreeFactor c b := by unfold degreeFactor; omega
      have u : alphabet c b ≤ (alphabet c b+1)*degreeFactor c b^i :=
        (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos p _))
      nlinarith [Nat.sub_add_cancel p]
    intro z hz
    obtain ⟨r,mr,a,ma,ea⟩ := cov _ hz
    obtain ⟨q,mq,eq⟩ := cov' a ma
    exact ⟨r*q,mul_mem_mul mr mq,chain (y := r*a) (by
      simpa only [mul_assoc,mul_inv_rev,inv_mul_cancel_left] using eq) ea⟩

omit S D in
def Growth (W : Finset G) (D : ℕ) :=
  ∀ n : ℕ, (W^n).card ≤ (n+1)^D * W.card

omit D in
theorem frozen_growth (H : Region U (Z 0) W b) : Growth W (base c b) := by
  obtain ⟨X,size,sub,cov⟩ := H.cover
  let V := insert (1:G) (X ∪ X⁻¹)
  have one : (1:G) ∈ V := mem_insert_self ..
  have sym : ∀ x ∈ V, x⁻¹ ∈ V := by
    intro x hx
    simpa [V,or_comm,or_left_comm,or_assoc] using hx
  have su : ∀ x ∈ V, x ∈ U := by
    intro x hx
    rcases mem_insert.mp hx with rfl|e
    · exact U.one_mem
    rcases mem_union.mp e with m|m
    · exact sub _ m
    simpa using U.inv_mem (sub _ (show x⁻¹ ∈ X by simpa using m))
  have szV : V.card ≤ 2*b+1 := by
    have a := (card_insert_le (1:G) (X ∪ X⁻¹)).trans (Nat.add_le_add_right (card_union_le ..) 1)
    rw [card_inv] at a
    unfold V
    omega
  have d : Dictionary U Z V (letters V c) (4^c) := by
    refine ⟨one,su,letters_sub _ _ one,spelling one sym _,?_⟩
    intro y hy x hx
    simpa only [Nat.sub_self] using S.truncate su (c+1) c le_rfl _
      (mem_union_right _ (mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩))
  have bnd : (letters V c).card ≤ alphabet c b := letters_size szV _
  have inc : X ⊆ letters V c := (subset_union_left.trans (subset_insert ..)).trans (letters_sub V c)
  intro n
  by_cases hn : n = 0
  · simpa [hn] using (card_pos.mpr (show W.Nonempty from ⟨_,H.one⟩))
  obtain ⟨F,sz,h⟩ := S.frozen_count d bnd (le_refl c) inc (by rwa [S.top]) n
  have ub : W^n ⊆ F*(W^2) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp (powers_cover cov n (pad H.one hz (Nat.le_succ _)))
    obtain ⟨r,mr,er⟩ := h _ hx
    rw [sq]
    exact Finset.mem_mul.mpr ⟨r,mr,_,mul_mem_mul (H.incl _ er) hy,by group⟩
  have sm : (W^2).card ≤ (n+1)^(b+1)*W.card :=
    (card_le_card cov).trans (card_mul_le.trans (Nat.mul_le_mul_right _
      (size.trans (Nat.lt_two_pow_self.le.trans
        ((Nat.pow_le_pow_left (by omega : 2 ≤ n+1) b).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))))))
  rw [base,add_assoc,pow_add,mul_assoc]
  exact (card_le_card ub).trans (card_mul_le.trans (Nat.mul_le_mul sz sm))

end BGT.LogRank.Series
end

/- Stable -/
noncomputable section
namespace BGT.LogRank.Series
open Classical Finset Fixed
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G] {U : Subgroup G} {Z : ℕ → Subgroup G}
  {c i n D u b t d m : ℕ} {W A X Y : Finset G}

def Stable (W : Finset G) (D t : ℕ) :=
  ∀ n : ℕ, 1 ≤ n → (W^(n*t)).card ≤ n^(2*D)*(W^t).card

/-- Take the last scale above a polynomial threshold. -/
theorem stable_scale (one : (1:G) ∈ W) (grow : Growth W D) (pos : 0 < D) (hu : 1 ≤ u) :
    ∃ t, u ≤ t ∧ t ≤ 2*u^2 ∧ Stable W D t := by
  let ok (t : ℕ) := t^(2*D)*W.card ≤ (W^t).card*u^(2*D)
  have lim {x : ℕ} (hx : ok x) : x ≤ 2*u^2 := by
    have e := hx.trans (Nat.mul_le_mul_right _ (grow x))
    rw [mul_right_comm _ W.card,pow_mul x,pow_mul u,← _root_.mul_pow] at e
    have a := Nat.le_of_mul_le_mul_right e (card_pos.mpr ⟨_,one⟩)
    have h : x^2 ≤ (x+1)*u^2 := le_of_not_gt fun h =>
      (Nat.pow_lt_pow_left h pos.ne').not_ge a
    by_contra! h'
    nlinarith [Nat.mul_le_mul_right (u^2) (show 1 ≤ x by omega)]
  let F := (range (2*u^2+1)).filter ok
  have good : ok u := by
    unfold ok
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (card_le_card (into_power one hu))
  have mem : u ∈ F := mem_filter.mpr ⟨mem_range.mpr (by have := lim good; omega),good⟩
  let t := F.max' ⟨u,mem⟩
  have ht : u ≤ t := le_max' F _ mem
  have a : ok t := (mem_filter.mp (max'_mem F ⟨u,mem⟩)).2
  refine ⟨t,ht,lim a,?_⟩
  intro n hn
  by_cases e : n = 1
  · simp [e]
  have no : ¬ ok (n*t) := by
    intro w
    have l : n*t ≤ t := le_max' F _ (mem_filter.mpr
      ⟨mem_range.mpr (by have := lim w; omega),w⟩)
    nlinarith [show 2 ≤ n by omega]
  unfold ok at no a
  rw [_root_.mul_pow] at no
  apply Nat.le_of_mul_le_mul_right _ (show 0 < u^(2*D) by positivity)
  rw [mul_assoc]
  exact (lt_of_not_ge no).le.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ a)

theorem cover_slice_at (one : (1:G) ∈ W) (sym : ∀ x ∈ W, x⁻¹ ∈ W)
    (good : (W^(n+t)).card ≤ b * (W^t).card) (I : Subgroup G) :
    ∃ F : Finset G, F.card ≤ b ∧ slice (W^(n)) I ⊆ slice (W^(2*t)) I * F := by
  let V := slice (W^(n)) I
  have small : (V*W^t).card ≤ b * (W^t).card := by
    apply le_trans _ good
    apply card_le_card
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_mul.mp hx
    exact pad one (mul_pow (mem_filter.mp hy).1 hz) (by omega)
  obtain ⟨F,sub,sz,cov⟩ := ruzsa_covering_mul (A := V) (B := W^t) (K := b)
    ⟨_,one_mem_pow one⟩ (by exact_mod_cast small)
  refine ⟨F⁻¹,by rw [card_inv]; exact_mod_cast sz,?_⟩
  intro x hx
  obtain ⟨y,hy,z,hz,e⟩ := Finset.mem_mul.mp (cov (slice_sym (Balls.symmetric sym _) I x hx))
  have zi : z ∈ I := by
    have : z = y⁻¹*x⁻¹ := by rw [← e,inv_mul_cancel_left]
    rw [this]
    exact I.mul_mem (I.inv_mem (mem_filter.mp (sub hy)).2) (I.inv_mem (mem_filter.mp hx).2)
  have len : z ∈ W^(2*t) := by
    obtain ⟨a,ma,v,mv,rfl⟩ := Finset.mem_div.mp hz
    rw [div_eq_mul_inv,two_mul]
    exact mul_pow ma (Balls.symmetric sym _ _ mv)
  exact Finset.mem_mul.mpr ⟨z⁻¹,mem_filter.mpr ⟨Balls.symmetric sym _ _ len,I.inv_mem zi⟩,
    y⁻¹,Finset.mem_inv.mpr ⟨y,hy,rfl⟩,by rw [← mul_inv_rev,e,inv_inv]⟩

theorem trivial_region (one : (1:G) ∈ W) (sym : ∀ x ∈ W, x⁻¹ ∈ W)
    (incl : ∀ x ∈ Z 0, x ∈ W) (sub : ∀ x ∈ W, x ∈ U) :
    Region U (Z 0) W (W^2).card :=
  ⟨one,sym,incl,sub,W^2,le_rfl,in_pow sub _,fun _ hx =>
    Finset.mem_mul.mpr ⟨_,hx,_,one,mul_one _⟩⟩

theorem upgrade_growth (S : Series U Z c) (H : Region U (Z 0) W b)
    (g : Growth W D) (ht : 1 ≤ t) (st : Stable W D t) (i : ℕ) :
    Growth ((expand W (Z i) t)^4) (12*D) := by
  let E := expand W (Z i) t
  have inc : W ⊆ E := expand_left _ _
  have one := inc H.one
  intro n
  by_cases hn : n = 0
  · simpa [hn] using (card_pos.mpr (show (E^4).Nonempty from ⟨_,one_mem_pow one⟩))
  have small : (W^(4*n)*W).card ≤ (4*n+2)^D*W.card := by
    rw [← pow_succ]
    exact g _
  obtain ⟨X,_,cx,cov⟩ := ruzsa_covering_mul (A := W^(4*n)) (B := W) (K := ↑((4*n+2)^D))
    ⟨_,H.one⟩ (by exact_mod_cast small)
  have h := st (12*n+1) (by omega)
  rw [add_mul,one_mul] at h
  obtain ⟨F,cf,cover⟩ := cover_slice_at H.one H.sym h (Z i)
  have bound : E^(4*n) ⊆ X*(E^4)*F := by
    intro y hy
    obtain ⟨z,mz,ez⟩ := S.reduce H (4*n) i t hy
    have len := pow_subset_pow_left (n := 4*n) (expand_bound H.one ht (Z i)) hy
    rw [← pow_mul] at len
    have sm : z⁻¹*y ∈ slice (W^(12*n*t)) (Z i) := mem_filter.mpr
      ⟨pad H.one (mul_pow (Balls.symmetric H.sym _ _ mz) len)
        (by nlinarith [Nat.mul_le_mul_left n ht]),ez⟩
    obtain ⟨a,ha,f,hf,ef⟩ := Finset.mem_mul.mp (cover sm)
    obtain ⟨x,hx,w,hw,e⟩ := Finset.mem_mul.mp (cov mz)
    have w2 : w ∈ E^2 := by
      obtain ⟨l,hl,r,hr,rfl⟩ := Finset.mem_div.mp hw
      rw [div_eq_mul_inv,sq]
      exact mul_mem_mul (inc hl) (inc (H.sym _ hr))
    have p : w*a ∈ E^4 := by
      rw [show 4 = 2+2 by decide,pow_add]
      exact mul_mem_mul w2 (into_power one (by decide) (mem_union_right _ ha))
    exact Finset.mem_mul.mpr ⟨_,mul_mem_mul hx p,_,hf,by
      rw [← mul_assoc x,e,mul_assoc,ef,mul_inv_cancel_left]⟩
  have e : (4*n+2)^D*(12*n+1)^(2*D) ≤ (n+1)^(12*D) := by
    have np : 1 ≤ n := by omega
    have u : 4*n+2 ≤ (n+1)^3 := by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) n]
    have v : 12*n+1 ≤ (n+1)^4 := by
      nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) n, Nat.le_self_pow (by decide : 2 ≠ 0) n]
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left u D) (Nat.pow_le_pow_left v (2*D))).trans
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [← pow_mul]
  apply (card_le_card bound).trans
  apply card_mul_le.trans
  apply (Nat.mul_le_mul (card_mul_le.trans (Nat.mul_le_mul_right _ (Nat.cast_le.mp cx))) cf).trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ e

end BGT.LogRank.Series
end

/- Chart -/
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} {L : Local G}

def weightSum (d : G → ℝ) (w : List G) := (w.map d).sum

@[simp] theorem weightSum_nil (d : G → ℝ) : weightSum d [] = 0 := rfl
@[simp] theorem weightSum_cons (d : G → ℝ) (x : G) (w : List G) :
    weightSum d (x::w) = d x + weightSum d w := by simp [weightSum]
@[simp] theorem weightSum_append (d : G → ℝ) (u w : List G) :
    weightSum d (u++w) = weightSum d u + weightSum d w := by simp [weightSum]
@[simp] theorem weightSum_replicate (d : G → ℝ) (x : G) (n : ℕ) :
    weightSum d (List.replicate n x) = n*d x := by simp [weightSum,nsmul_eq_mul]

theorem weightSum_nn {d : G → ℝ} (pos : ∀ x, 0 ≤ d x) (w : List G) :
    0 ≤ weightSum d w := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact pos y

theorem weightSum_mem {d : G → ℝ} (pos : ∀ x, 0 ≤ d x) {w : List G} {x : G}
    (hx : x ∈ w) : d x ≤ weightSum d w := by
  apply List.single_le_sum _ _ (List.mem_map_of_mem hx)
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact pos y

theorem weightSum_abs {v d : G → ℝ} (bd : ∀ x, |v x| ≤ d x) (w : List G) :
    |weightSum v w| ≤ weightSum d w := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [weightSum_cons,weightSum_cons]
    exact (abs_add_le _ _).trans (add_le_add (bd _) ih)

theorem weightSum_map_le {H : Type} {d : G → ℝ} {e : H → ℝ} {f : G → H} {c : ℝ}
    {w : List G} (b : ∀ x ∈ w, e (f x) ≤ c*d x) :
    weightSum e (w.map f) ≤ c * weightSum d w := by
  rw [weightSum,List.map_map,weightSum,← List.sum_map_mul_left]
  exact List.sum_le_sum b

/-- A finite vector chart. Values of length above one are allowed to
give room for binary products. All word bounds use the total cost. -/
structure Chart (L : Local G) where
  finite : Finite G
  cancel : L.Cancellative Set.univ
  I : Type
  v : G → I → ℝ
  d : G → ℝ
  nn : ∀ x, 0 ≤ d x
  zero : ∀ x, d x = 0 ↔ x = L.e
  inv : ∀ x, d (L.inv x) = d x
  coord : ∀ x i, |v x i| ≤ d x
  sup : ∀ x c, 0 ≤ c → (∀ i, |v x i| ≤ c) → d x ≤ c
  binary : ∀ {x y}, d x + d y ≤ 5 → L.mul x y (L.total x y)
  estimate : ∀ w : List G, weightSum d w ≤ 1 → ∀ i,
    |v (L.val w) i - weightSum (fun x => v x i) w| ≤ (weightSum d w)^2 / 1000
  bracket : ∀ x y, d x + d y ≤ 1/10 →
    ∃ z, L.mul (L.total y x) z (L.total x y) ∧ d z ≤ d x * d y

namespace Chart
variable (C : Chart L)

theorem unit : C.d L.e = 0 := (C.zero _).mpr rfl

theorem zero_v (i : C.I) : C.v L.e i = 0 :=
  abs_nonpos_iff.mp ((C.coord _ _).trans_eq C.unit)

theorem cost_bound (w : List G) (le : weightSum C.d w ≤ 1) :
    C.d (L.val w) ≤ weightSum C.d w + (weightSum C.d w)^2/1000 := by
  have p := weightSum_nn C.nn w
  apply C.sup _ _ (by positivity)
  intro i
  have a := C.estimate w le i
  have b := weightSum_abs (fun x => C.coord x i) w
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp a).1,(abs_le.mp b).1],
    by linarith [(abs_le.mp a).2,(abs_le.mp b).2]⟩)

theorem short (w : List G) (le : weightSum C.d w ≤ 1) :
    C.d (L.val w) ≤ 2 * weightSum C.d w :=
  (C.cost_bound w le).trans (by nlinarith [weightSum_nn C.nn w])

theorem split (x y : List G) (le : weightSum C.d x + weightSum C.d y ≤ 1) :
    L.mul (L.val x) (L.val y) (L.val (x++y)) := by
  induction x with
  | nil => exact L.left _
  | cons a x ih =>
    rw [weightSum_cons] at le
    have ax := weightSum_nn C.nn x
    have ay := weightSum_nn C.nn y
    have na := C.nn a
    have b := C.short x (by linarith)
    have c := C.short y (by linarith)
    have f := C.short (a::x) (by rw [weightSum_cons]; linarith)
    have g := C.short (x++y) (by rw [weightSum_append]; linarith)
    rw [weightSum_cons] at f
    rw [weightSum_append] at g
    have m := C.binary (x := a) (y := L.val x) (by linarith)
    have n := C.binary (x := L.val (a::x)) (y := L.val y) (by linarith)
    have p := C.binary (x := a) (y := L.val (x++y)) (by linarith)
    rw [L.assoc m (ih (by linarith)) n p] at n
    exact n

theorem product (w : List G) (le : weightSum C.d w ≤ 1) : L.Product w (L.val w) := by
  refine ⟨L.val,rfl,fun x => L.total_eq (L.right _),rfl,?_⟩
  intro a b c d eq
  subst w
  simp only [weightSum_append] at le
  exact C.split b c (by linarith [weightSum_nn C.nn a,weightSum_nn C.nn d])

theorem total_le {x y : G} (le : C.d x + C.d y ≤ 1) :
    C.d (L.total x y) ≤ 2*(C.d x + C.d y) := by
  simpa [val,L.total_eq (L.right y)] using C.short [x,y] (by simpa)

theorem assoc {x y z : G} (le : C.d x + C.d y + C.d z ≤ 1) :
    L.total (L.total x y) z = L.total x (L.total y z) := by
  have p := C.nn x
  have q := C.nn y
  have r := C.nn z
  exact L.assoc (C.binary (by linarith)) (C.binary (by linarith))
    (C.binary (by linarith [C.total_le (x := x) (y := y) (by linarith)]))
    (C.binary (by linarith [C.total_le (x := y) (y := z) (by linarith)]))

theorem power_lower (x : G) (n : ℕ) (le : (n:ℝ)*C.d x ≤ 1) :
    (99:ℝ)/100*n*C.d x ≤ C.d (L.val (List.replicate n x)) := by
  let z := L.val (List.replicate n x)
  have nx := C.nn x
  have nz := C.nn z
  by_cases hn : n = 0
  · subst n; simpa [z] using nz
  have p : 0 < (n:ℝ) := by positivity
  have b : C.d x ≤ (C.d z + (n*C.d x)^2/1000)/n := by
    apply C.sup _ _ (by positivity)
    intro i
    have a := C.estimate (List.replicate n x) (by rwa [weightSum_replicate]) i
    rw [weightSum_replicate,weightSum_replicate] at a
    have c := C.coord z i
    rw [le_div_iff₀ p,mul_comm,← abs_of_pos p,← abs_mul,abs_of_pos p,abs_le]
    change |C.v z i - _| ≤ _ at a
    constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp c).1,(abs_le.mp c).2]
  rw [le_div_iff₀ p] at b
  change _ ≤ C.d z
  nlinarith [mul_nonneg p.le nx]

end Chart
end BGT.Local
end

/- Translation -/
noncomputable section
namespace BGT.Local
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
variable (h : L.Covered K A)

theorem letter {x : G} (hx : x ∈ A) (h : L.Covered K A) :
    x ∈ L.power A 1 := by
  obtain ⟨z,p⟩ := L.shorter h [x] (by simp) (by simp [hx])
  exact ⟨[x],⟨rfl,by simp [hx]⟩,p.single L ▸ p⟩

include h

theorem join {m n : ℕ} {x y : G}
    (hx : x ∈ L.power A m) (hy : y ∈ L.power A n) (len : m+n ≤ 200) :
    ∃ z ∈ L.power A (m+n), L.mul x y z := by
  obtain ⟨a,⟨ha,ma⟩,pa⟩ := hx
  obtain ⟨b,⟨hb,mb⟩,pb⟩ := hy
  have mem : ∀ t ∈ a ++ b, t ∈ A := by
    intro t ht
    exact (List.mem_append.mp ht).elim (ma t) (mb t)
  have l : (a ++ b).length = m+n := by rw [List.length_append,ha,hb]
  obtain ⟨z,p⟩ := L.shorter h _ (l ▸ len : (a ++ b).length ≤ 200) mem
  obtain ⟨u,v,pu,pv,t⟩ := p.cut L a b rfl
  rw [pu.unique L pa,pv.unique L pb] at t
  exact ⟨z,⟨a ++ b,⟨l,mem⟩,p⟩,t⟩

theorem joined {m n : ℕ} {x y z : G}
    (hx : x ∈ L.power A m) (hy : y ∈ L.power A n) (len : m+n ≤ 200)
    (p : L.mul x y z) : z ∈ L.power A (m+n) := by
  obtain ⟨u,hu,t⟩ := join h hx hy len
  rwa [L.unique p t]

theorem shift_undo {n : ℕ} {s x y : G} (hs : s ∈ A)
    (hx : x ∈ L.power A n) (len : 1+(1+n) ≤ 200)
    (p : L.mul (L.inv s) x y) : L.mul s y x := by
  have hy := joined h (letter (h.1.2 s hs) h) hx (by omega) p
  obtain ⟨z,_,q⟩ := join h (letter hs h) hy len
  rwa [L.assoc (L.rightInv s) p (L.left x) q]

theorem shift_cancel {n : ℕ} {s x y : G} (hs : s ∈ A)
    (hx : x ∈ L.power A n) (len : 1+(1+n) ≤ 200)
    (p : L.mul s x y) : L.mul (L.inv s) y x := by
  have hy := joined h (letter hs h) hx (by omega) p
  obtain ⟨z,_,q⟩ := join h (letter (h.1.2 s hs) h) hy len
  rwa [L.assoc (L.leftInv s) p (L.left x) q]

/-- Nonzero entries of the untruncated right-step kernel J. -/
def Edge (M : Local G) (B : Finset G) (x y : G) : Prop :=
  ∃ b ∈ B, M.mul x b y

/-- Entrywise R J L_s = (L_{s⁻¹})* J R*. No translation on the
outer boundary of the 60-fold domain is used. -/
theorem restricted_shift {s x y sx sy : G} (hs : s ∈ A)
    (hx : x ∈ L.power A 54) (hy : y ∈ L.power A 54)
    (px : L.mul (L.inv s) x sx) (py : L.mul s y sy) :
    L.Edge A x sy ↔ L.Edge A sx y := by
  have hsi := letter (h.1.2 s hs) h
  have hsx := joined h hsi hx (by decide) px
  constructor
  · rintro ⟨b,hb,t⟩
    obtain ⟨z,_,p⟩ := join h hsx (letter hb h) (by decide)
    have eq := L.assoc px t p (shift_cancel h hs hy (by decide) py)
    exact ⟨b,hb,eq ▸ p⟩
  · rintro ⟨b,hb,t⟩
    obtain ⟨z,_,p⟩ := join h hx (letter hb h) (by decide)
    have eq := L.assoc (shift_undo h hs hx (by decide) px) t p py
    exact ⟨b,hb,eq ▸ p⟩

end BGT.Local

namespace BGT.Local
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

theorem inverse_of_left {x y : G} (m : L.mul y x L.e) : L.inv x = y :=
  L.assoc m (L.rightInv x) (L.left _) (L.right _)

variable (h : L.Covered K A)
include h

theorem inverse_power {n : ℕ} {x : G} (hx : x ∈ L.power A n) (l : n ≤ 100) :
    L.inv x ∈ L.power A n := by
  induction n generalizing x with
  | zero =>
    obtain ⟨w,⟨len,_⟩,p⟩ := hx
    have e := List.eq_nil_of_length_eq_zero len
    subst w
    rw [p.nil L, inverse_of_left (L.left L.e)]
    exact ⟨[],⟨rfl,by simp⟩,p.nil L ▸ p⟩
  | succ n ih =>
    obtain ⟨w,⟨len,mem⟩,p⟩ := hx
    cases w with
    | nil => simp at len
    | cons a w =>
      have ha := mem a (by simp)
      obtain ⟨b,y,pb,py,m⟩ := p.cut L [a] w rfl
      rw [pb.single L] at m
      have hy : y ∈ L.power A n :=
        ⟨w,⟨by simpa using len,fun u hu => mem u (by simp [hu])⟩,py⟩
      have hi := ih hy (by omega)
      obtain ⟨z,hz,q⟩ := join h hi (letter (h.1.2 a ha) h) (by omega)
      obtain ⟨u,_,t⟩ := join h hz (letter ha h) (by omega)
      have e := L.assoc q (L.leftInv a) t (L.right _)
      subst u
      have xx := joined h (letter ha h) hy (by omega) m
      obtain ⟨v,_,r⟩ := join h hz xx (by omega)
      have f := L.assoc t m (L.leftInv y) r
      subst v
      rwa [inverse_of_left r]

theorem edge_formula {x y : G} {m n : ℕ}
    (hx : x ∈ L.power A m) (hy : y ∈ L.power A n) (l : m ≤ 99) (k : n ≤ 100) :
    L.Edge A x y ↔ ∃ b ∈ A, L.mul (L.inv x) y b := by
  constructor
  · rintro ⟨b,hb,p⟩
    obtain ⟨z,_,q⟩ := join h (inverse_power h hx (by omega)) hy (by omega)
    exact ⟨b,hb,(L.assoc (L.leftInv x) p (L.left b) q).symm ▸ q⟩
  · rintro ⟨b,hb,p⟩
    obtain ⟨z,_,q⟩ := join h hx (letter hb h) (by omega)
    exact ⟨b,hb,(L.assoc (L.rightInv x) p (L.left y) q).symm ▸ q⟩

theorem kernel_identity {s x y sx sy : G} (hs : s ∈ A)
    (hx : x ∈ L.power A 54) (hy : y ∈ L.power A 54)
    (px : L.mul (L.inv s) x sx) (py : L.mul s y sy) :
    (∃ b ∈ A, L.mul (L.inv x) sy b) ↔ (∃ b ∈ A, L.mul (L.inv sx) y b) := by
  have hsx := joined h (letter (h.1.2 s hs) h) hx (by decide) px
  have hsy := joined h (letter hs h) hy (by decide) py
  rw [← edge_formula h hx hsy (by decide) (by decide),
      ← edge_formula h hsx hy (by decide) (by decide)]
  exact restricted_shift h hs hx hy px py

end BGT.Local
end

/- Action -/
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
abbrev Window (L : Local G) (A : Finset G) := {x // x ∈ L.power A 72}

def Extends (g : G) (σ : Equiv.Perm (Window L A)) : Prop :=
  ∀ x : Window L A, x.val ∈ L.power A 60 → L.mul g x.val (σ x).val

variable (h : L.Covered K A)
include h

theorem pad {m n : ℕ} {x : G} (hx : x ∈ L.power A m) (le : m ≤ n) (hn : n ≤ 200) :
    x ∈ L.power A n := by
  induction n with
  | zero => simpa [Nat.eq_zero_of_le_zero le] using hx
  | succ n ih =>
    by_cases eq : m = n+1
    · rwa [← eq]
    exact joined h (ih (by omega) (by omega)) (letter h.1.1 h) hn (L.right _)

theorem cancel_shift {g x y : G} (hg : g ∈ L.power A 12)
    (hy : y ∈ L.power A 72) (p : L.mul g x y) : L.mul (L.inv g) y x := by
  obtain ⟨z,_,q⟩ := join h (inverse_power h hg (by decide)) hy (by decide)
  rwa [L.assoc (L.leftInv g) p (L.left _) q]

theorem extend_shift [Fintype (Window L A)] {g : G} (hg : g ∈ L.power A 12) :
    ∃ σ : Equiv.Perm (Window L A), Extends g σ := by
  let p : Window L A → Prop := fun x => x.val ∈ L.power A 60
  have ex : ∀ x : Subtype p, ∃ y : Window L A, L.mul g x.val.val y.val := by
    intro x
    obtain ⟨z,hz,m⟩ := join h hg x.property (by decide)
    exact ⟨⟨z,pad h hz (by decide) (by decide)⟩,m⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x y e
    have a := cancel_shift h hg (f x).property (hf x)
    rw [e] at a
    exact Subtype.ext (Subtype.ext (L.unique a (cancel_shift h hg (f y).property (hf y))))
  let e := Equiv.ofInjective f inj
  refine ⟨e.extendSubtype,?_⟩
  intro x hx
  rw [e.extendSubtype_apply_of_mem x hx]
  exact hf ⟨x,hx⟩

theorem back_active {g : G} {σ : Equiv.Perm (Window L A)}
    (hg : g ∈ L.power A 12) (ext : Extends g σ)
    {x : Window L A} (hx : (σ x).val ∈ L.power A 36) : x.val ∈ L.power A 60 := by
  obtain ⟨z,hz,q⟩ := join h (inverse_power h hg (by decide)) hx (by decide)
  let y : Window L A := ⟨z,pad h hz (by decide) (by decide)⟩
  have m := ext y (pad h hz (by decide) (by decide))
  have e : σ x = σ y := Subtype.ext (L.assoc (L.rightInv g) q (L.left _) m)
  rw [σ.injective e]
  exact pad h hz (by decide) (by decide)

theorem edge_shift {g : G} {σ : Equiv.Perm (Window L A)}
    (hg : g ∈ L.power A 12) (ext : Extends g σ) (x y : Window L A)
    (hx : (σ x).val ∈ L.power A 36) (hy : y.val ∈ L.power A 36) :
    L.Edge A x y ↔ L.Edge A (σ x) (σ y) := by
  have px := ext x (back_active h hg ext hx)
  have py := ext y (pad h hy (by decide) (by decide))
  constructor
  · rintro ⟨b,hb,m⟩
    obtain ⟨z,_,q⟩ := join h (σ x).property (letter hb h) (by decide)
    exact ⟨b,hb,L.assoc px m q py ▸ q⟩
  · rintro ⟨b,hb,m⟩
    obtain ⟨z,_,q⟩ := join h x.property (letter hb h) (by decide)
    have a := cancel_shift h hg (σ x).property px
    have c := cancel_shift h hg (σ y).property py
    exact ⟨b,hb,L.assoc a m q c ▸ q⟩
end BGT.Local
end

/- Path -/
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

/-- Left paths in A²⁴. A common denominator clears finite-cap prices. -/
inductive Walk (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ)
    (start : G) : G → ℕ → Prop
  | nil (hs : start ∈ L.power A 24) : Walk L A V w start start 0
  | step {x y v n} : Walk L A V w start x n → v ∈ V →
      L.mul v x y → y ∈ L.power A 24 → Walk L A V w start y (n + w v)

namespace Paths
variable {V : Set G} {w : G → ℕ} {cap : ℕ}

def Exit (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ) (n : ℕ) :=
  ∃ x, L.Walk A V w L.e x n ∧ x ∉ L.power A 4

def least (cap : ℕ) (P : ℕ → Prop) : ℕ :=
  Nat.find (show ∃ n, n = cap ∨ P n from ⟨cap,Or.inl rfl⟩)

theorem least_spec (cap : ℕ) (P : ℕ → Prop) :
    least cap P = cap ∨ P (least cap P) := Nat.find_spec (show ∃ n, n = cap ∨ P n from ⟨cap,Or.inl rfl⟩)

theorem least_le {P : ℕ → Prop} {n : ℕ} (h : n = cap ∨ P n) :
    least cap P ≤ n := Nat.find_min' _ h

abbrev radius (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ) (cap : ℕ) :=
  least cap (Exit L A V w)

abbrev dist (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ) (cap : ℕ) (x : G) :=
  least cap (fun n => ∃ a ∈ L.power A 3, L.Walk A V w a x n)

theorem safe {x : G} {n : ℕ} (p : L.Walk A V w L.e x n)
    (l : n < radius L A V w cap) : x ∈ L.power A 4 := by
  by_contra bad
  exact Nat.not_le_of_lt l (least_le (.inr ⟨x,p,bad⟩))

variable (h : L.Covered K A)
include h

theorem identity_mem (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 200) : L.e ∈ L.power A n :=
  pad h (letter h.1.1 h) lo hi

theorem radius_pos (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v) :
    0 < radius L A V w cap := by
  by_contra! hz
  have z : radius L A V w cap = 0 := by omega
  have sp := least_spec cap (Exit L A V w)
  change radius L A V w cap = cap ∨ Exit L A V w (radius L A V w cap) at sp
  rw [z] at sp
  rcases sp with e|⟨x,p,bad⟩
  · omega
  · generalize eq : 0 = n at p
    cases p with
    | nil => exact bad (identity_mem h 4 (by decide) (by decide))
    | @step x y v k _ hv _ _ =>
      have := hw v hv
      omega

/-- A cheap path from a ∈ A³ lifts one edge at a time. No product
with a number of letters proportional to the path length is formed. -/
theorem copy {a x : G} {n : ℕ} (small : V ⊆ L.power A 4)
    (ha : a ∈ L.power A 3) (p : L.Walk A V w a x n)
    (l : n < radius L A V w cap) :
    ∃ z ∈ L.power A 4, L.Walk A V w L.e z n ∧ L.mul z a x := by
  induction p with
  | nil =>
    exact ⟨_,identity_mem h 4 (by decide) (by decide),
      .nil (identity_mem h 24 (by decide) (by decide)), L.left a⟩
  | @step x y v n _ hv m _ ih =>
    obtain ⟨z,hz,pz,q⟩ := ih (by omega)
    obtain ⟨t,ht,u⟩ := join h (small hv) hz (by decide)
    have pt := Walk.step pz hv u (pad h ht (by decide) (by decide))
    obtain ⟨b,_,r⟩ := join h ht ha (by decide)
    exact ⟨t,safe pt l,pt,L.assoc u q r m ▸ r⟩

theorem support {x : G} (small : V ⊆ L.power A 4)
    (l : dist L A V w cap x < radius L A V w cap) : x ∈ L.power A 7 := by
  have rc : radius L A V w cap ≤ cap := least_le (.inl rfl)
  have p := least_spec cap (fun n => ∃ a ∈ L.power A 3, L.Walk A V w a x n)
  rcases p with e|⟨a,ha,path⟩
  · exact False.elim ((Nat.ne_of_lt (lt_of_lt_of_le l rc)) e)
  obtain ⟨z,hz,_,q⟩ := copy h small ha path l
  exact joined h hz ha (by decide) q

omit h in
def weight (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ) (cap : ℕ) (x : G) : ℝ :=
  max 0 (1 - (dist L A V w cap x : ℝ) / radius L A V w cap)

theorem weight_mem (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v) (x : G) :
    weight L A V w cap x ∈ Set.Icc (0 : ℝ) 1 := by
  have hr := radius_pos h pos hw
  exact ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (by positivity))⟩

theorem weight_one {x : G} (hx : x ∈ L.power A 3) : weight L A V w cap x = 1 := by
  have z : dist L A V w cap x ≤ 0 :=
    least_le (.inr ⟨x,hx,.nil (pad h hx (by decide) (by decide))⟩)
  simp [weight,Nat.eq_zero_of_le_zero z]

theorem weight_support (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v)
    (small : V ⊆ L.power A 4) (x : G) (nonzero : weight L A V w cap x ≠ 0) :
    x ∈ L.power A 7 := by
  have hr : 0 < (radius L A V w cap : ℝ) := Nat.cast_pos.mpr (radius_pos h pos hw)
  apply support h small (cap := cap) (w := w)
  by_contra! le
  have b : (1:ℝ) ≤ (dist L A V w cap x : ℝ) / radius L A V w cap :=
    (one_le_div hr).mpr (Nat.cast_le.mpr le)
  exact nonzero (max_eq_left (sub_nonpos.mpr b))

end Paths
end BGT.Local

namespace BGT.Local.Paths
open Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable {V : Set G} {w : G → ℕ} {cap : ℕ}

theorem edge_cost {x y v : G} (hv : v ∈ V) (m : L.mul v x y)
    (hy : y ∈ L.power A 24) :
    dist L A V w cap y ≤ dist L A V w cap x + w v := by
  have hd := least_spec cap (fun n => ∃ a ∈ L.power A 3, L.Walk A V w a x n)
  rcases hd with hc | ⟨a,ha,p⟩
  · unfold dist
    rw [hc]
    exact Nat.le_trans (least_le (.inl rfl)) (Nat.le_add_right _ _)
  · exact least_le (.inr ⟨a,ha,p.step hv m hy⟩)

theorem weight_edge (h : L.Covered K A) (pos : 0 < cap)
    (hw : ∀ v ∈ V, 0 < w v) (small : V ⊆ L.power A 4)
    {x y v : G} (hv : v ∈ V) (m : L.mul v x y) :
    weight L A V w cap x - weight L A V w cap y ≤
      (w v : ℝ) / radius L A V w cap := by
  have hr : 0 < (radius L A V w cap : ℝ) := Nat.cast_pos.mpr (radius_pos h pos hw)
  by_cases z : weight L A V w cap x = 0
  · rw [z]
    exact (sub_nonpos.mpr (weight_mem h pos hw y).1).trans (by positivity)
  have hy := joined h (small hv) (weight_support h pos hw small x z) (by decide) m
  have d := edge_cost (w := w) (cap := cap) hv m (pad h hy (by decide) (by decide))
  have e : (dist L A V w cap y : ℝ) ≤ (dist L A V w cap x : ℝ) + w v := by
    exact_mod_cast d
  have q := div_le_div_of_nonneg_right e hr.le
  rw [add_div] at q
  apply sub_le_iff_le_add.mpr
  have y0 := (weight_mem h pos hw y).1
  unfold weight at *
  apply max_le
  · exact add_nonneg (by positivity) y0
  · linarith [le_max_right (0:ℝ) (1 - (dist L A V w cap y : ℝ) / radius L A V w cap)]

theorem radius_dichotomy :
    radius L A V w cap = cap ∨
    ∃ x, L.Walk A V w L.e x (radius L A V w cap) ∧ x ∉ L.power A 4 :=
  least_spec cap (Exit L A V w)
end BGT.Local.Paths
end

/- Growth -/
noncomputable section
namespace BGT.Local
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
variable (h : L.Covered K A)
include h

/-- Replace the first two letters using A² ⊆ XA. The reassociation
needs only 3 + (1 + n) letters in the original local domain. -/
theorem cover_step {X : Finset G} (cube : (X : Set G) ⊆ L.power A 3)
    (cover : L.pair A A ⊆ L.pair X A) {n : ℕ} (len : n + 4 ≤ 200) :
    L.power A (n+2) ⊆ L.pair X (L.power A (n+1)) := by
  rintro z ⟨w,⟨l,mem⟩,p⟩
  match w with
  | [] => simp at l
  | [_] => simp at l
  | a::b::w =>
    have ha := mem a (by simp)
    have hb := mem b (by simp)
    obtain ⟨t,v,pt,pv,m⟩ := p.cut L [a,b] w rfl
    obtain ⟨u,r,pu,pr,d⟩ := pt.cut L [a] [b] rfl
    rw [pu.single L,pr.single L] at d
    obtain ⟨x,hx,c,hc,f⟩ := cover (show t ∈ L.pair A A from ⟨a,ha,b,hb,d⟩)
    have hv : v ∈ L.power A n := by
      refine ⟨w,⟨?_,fun i hi => mem i (by simp [hi])⟩,pv⟩
      simp only [List.length_cons] at l
      omega
    obtain ⟨y,hy,g⟩ := join h (letter hc h) hv (by omega)
    obtain ⟨k,_,q⟩ := join h (cube hx) hy (by omega)
    rw [Nat.add_comm] at hy
    exact ⟨x,hx,y,hy,(L.assoc f g m q).symm ▸ q⟩

theorem cover_growth {X : Finset G} (cube : (X : Set G) ⊆ L.power A 3)
    (cover : L.pair A A ⊆ L.pair X A) (n : ℕ) (len : n+3 ≤ 200) :
    ∃ B : Finset G, L.power A (n+1) ⊆ (B : Set G) ∧
      (B.card : ℝ) ≤ (X.card:ℝ)^n * A.card := by
  classical
  induction n with
  | zero =>
    refine ⟨A,?_,by simp⟩
    rintro x ⟨w,⟨l,mem⟩,p⟩
    match w with
    | [] => simp at l
    | [a] => rw [p.single L]; exact mem a (by simp)
    | _::_::_ => simp at l
  | succ n ih =>
    obtain ⟨B,sub,bound⟩ := ih (by omega)
    let f : G × G → G := fun q => L.total q.1 q.2
    refine ⟨(X ×ˢ B).image f,?_,?_⟩
    · intro z hz
      obtain ⟨x,hx,y,hy,m⟩ := cover_step h cube cover (n := n) (by omega) hz
      exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,sub hy⟩,L.total_eq m⟩
    · have b : ((X ×ˢ B).image f).card ≤ X.card * B.card := by
        rw [← Finset.card_product]; exact Finset.card_image_le
      have bc := (Nat.cast_le (α := ℝ)).mpr b
      rw [Nat.cast_mul] at bc
      rw [pow_succ',mul_assoc]
      exact bc.trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))

omit h in
theorem diagonal_le {k : ℕ} (p : 0 < k) (i : ℕ) :
    k^i ≤ multiplier k k i := by
  unfold multiplier
  split
  · subst i; simp
  split
  · subst i; simp
  split
  · rw [← pow_add]; exact Nat.pow_le_pow_right p (by omega)
  split
  · rw [← pow_add]; exact Nat.pow_le_pow_right p (by omega)
  split
  · rw [← pow_add,show 6+(i-6)=i by omega]
  exact le_rfl

theorem growth : L.Profile K A := by
  rcases h.2.2 with ⟨eq,X,cube,size,cover⟩ | bound
  · intro i hi
    obtain ⟨B,sub,bd⟩ := cover_growth h cube cover i hi
    refine ⟨B,sub,bd.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
    rw [eq]
    have le : (X.card:ℝ) ≤ param K :=
      size.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) le i).trans
    exact_mod_cast diagonal_le (param_pos K) i
  exact bound

theorem sixty :
    ∃ B : Finset G, L.power A 60 ⊆ (B : Set G) ∧
      (B.card : ℝ) ≤ (param K:ℝ)^59 * A.card := by
  simpa [multiplier] using growth h 59 (by decide)

end BGT.Local
end

/- Kernel -/
noncomputable section
namespace BGT.Local
open Classical Matrix
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}


variable (h : L.Covered K A)
include h

theorem finite_window : (L.power A 72).Finite := by
  obtain ⟨B,sub,_⟩ := growth h 71 (by decide)
  exact B.finite_toSet.subset sub

theorem window_size [Fintype (Window L A)] :
    (Fintype.card (Window L A) : ℝ) ≤ (param K:ℝ)^71 * A.card := by
  obtain ⟨B,sub,size⟩ := growth h 71 (by decide)
  simp only [multiplier,show ¬ 71 = 0 by decide,show ¬ 71 = 1 by decide,
    show ¬ 71 ≤ 6 by decide,show ¬ 71 ≤ 23 by decide,show ¬ 71 ≤ 57 by decide,
    ite_false,Nat.cast_pow] at size
  let f : Window L A → ↥B := fun x => ⟨x.val,sub x.property⟩
  have inj : Function.Injective f := fun x y eq => Subtype.ext (congrArg (fun t : ↥B => (t.val : G)) eq)
  have b := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at b
  exact (Nat.cast_le.mpr b).trans size

theorem reverse_edge {x y : Window L A} (e : L.Edge A x y) : L.Edge A y x := by
  obtain ⟨a,ha,m⟩ := e
  obtain ⟨z,_,p⟩ := join h y.property (letter (h.1.2 a ha) h) (by decide)
  exact ⟨_,h.1.2 a ha,(L.assoc m (L.rightInv a) p (L.right x.val)) ▸ p⟩

omit h in
def kernel (L : Local G) (A : Finset G) : Matrix (Window L A) (Window L A) ℝ :=
  Matrix.of fun x y => if L.Edge A x y then (A.card : ℝ)⁻¹ else 0

omit h in
def weighted (u : Window L A → ℝ) : Matrix (Window L A) (Window L A) ℝ :=
  Matrix.of fun x y => u x * L.kernel A x y * u y

theorem hermitian (u : Window L A → ℝ) : (weighted u).IsHermitian := by
  ext x y
  have e : L.Edge A y x ↔ L.Edge A x y :=
    ⟨fun p => reverse_edge h (x := y) (y := x) p, fun p => reverse_edge h (x := x) (y := y) p⟩
  simp only [conjTranspose_apply, star_trivial, weighted, kernel, of_apply, e]
  ring

omit h in
theorem row_card [Fintype (Window L A)] (x : Window L A) :
    (Finset.univ.filter (fun y : Window L A => L.Edge A x y)).card ≤ A.card := by
  let f : Window L A → G := Subtype.val
  let S := Finset.univ.filter (fun y : Window L A => L.Edge A x y)
  have sub : S.image f ⊆ A.image (L.total x) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a,ha,m⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_image.mpr ⟨a,ha,L.total_eq m⟩
  have t := Finset.card_le_card sub
  rw [Finset.card_image_of_injective S (show Function.Injective f from Subtype.val_injective)] at t
  exact t.trans Finset.card_image_le

theorem card_pos : 0 < (A.card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨L.e,h.1.1⟩)

theorem row_energy [Fintype (Window L A)] (u : Window L A → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (x : Window L A) :
    ∑ y, weighted u x y ^ 2 ≤ (A.card : ℝ)⁻¹ := by
  have pos := card_pos h
  calc
    _ ≤ ∑ y : Window L A, if L.Edge A x y then ((A.card : ℝ)⁻¹)^2 else 0 := by
      apply Finset.sum_le_sum
      intro y _
      simp only [weighted, kernel, Matrix.of_apply]
      split
      · have hx := hu x
        have hy := hu y
        have nonneg : 0 ≤ u x * (A.card : ℝ)⁻¹ := mul_nonneg hx.1 (by positivity)
        apply pow_le_pow_left₀ (mul_nonneg nonneg hy.1)
        calc
          _ ≤ 1 * (A.card : ℝ)⁻¹ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hx.2 (by positivity)) hy.2 hy.1 (by positivity)
          _ = _ := by ring
      · simp
    _ = ((Finset.univ.filter (fun y : Window L A => L.Edge A x y)).card : ℝ) *
        ((A.card : ℝ)⁻¹)^2 := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A.card : ℝ) * ((A.card : ℝ)⁻¹)^2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (row_card x)) (by positivity)
    _ = _ := by field_simp

theorem energy [Fintype (Window L A)] (u : Window L A → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ x, ∑ y, weighted u x y ^ 2 ≤ (param K:ℝ)^71 := by
  have pos := card_pos h
  calc
    _ ≤ ∑ _x : Window L A, (A.card : ℝ)⁻¹ :=
      Finset.sum_le_sum (fun i _ => row_energy h u hu i)
    _ = (Fintype.card (Window L A) : ℝ) * (A.card : ℝ)⁻¹ := by simp
    _ ≤ (param K:ℝ)^71 * A.card * (A.card : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (window_size h) (by positivity)
    _ = _ := by field_simp
end BGT.Local
end

/- Spectral -/
noncomputable section
namespace BGT.Spectral
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mass (M : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

omit [DecidableEq ι] in
theorem mass_trace (M : Matrix ι ι ℝ) : mass M = trace (M * star M) := by
  simp [mass,trace,Matrix.mul_apply,pow_two,Matrix.star_eq_conjTranspose]

def change (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  star (U : Matrix ι ι ℝ) * M * U

theorem change_mul (U : Matrix.unitaryGroup ι ℝ) (M N : Matrix ι ι ℝ) :
    change U (M*N) = change U M * change U N := by
  unfold change
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix ι ι ℝ) (star _),U.property.2,one_mul]

theorem mass_change (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    mass (change U M) = mass M := by
  have st : star (change U M) = change U (star M) := by
    simp only [change,StarMul.star_mul,star_star,Matrix.mul_assoc]
  rw [mass_trace, st, ← change_mul, mass_trace]
  unfold change
  rw [trace_mul_cycle,U.property.2,one_mul]

theorem diag_change {M : Matrix ι ι ℝ} (h : M.IsHermitian) :
    change h.eigenvectorUnitary M = diagonal h.eigenvalues := by
  simpa [change,Unitary.conjStarAlgAut_star_apply] using h.conjStarAlgAut_star_eigenvectorUnitary

theorem spectral_mass {M : Matrix ι ι ℝ} (h : M.IsHermitian) :
    ∑ i, h.eigenvalues i ^ 2 = mass M := by
  rw [← mass_change h.eigenvectorUnitary M,diag_change h]
  simp [mass,Matrix.diagonal_apply]

omit [DecidableEq ι] in
/-- An empty open interval of width a³/(2H) with a = 1/L.
The argument counts disjoint occupied intervals using total energy. -/
theorem gap (v : ι → ℝ) (H L : ℕ) (hH : 0 < H) (hL : 0 < L)
    (bound : ∑ i, v i ^ 2 ≤ (H : ℝ)) :
    ∃ t : ℝ, (L : ℝ)⁻¹ ≤ t ∧ t + (2*(H:ℝ)*L^3)⁻¹ ≤ 2*(L:ℝ)⁻¹ ∧
      ∀ i, |v i| ≤ t ∨ t + (2*(H:ℝ)*L^3)⁻¹ ≤ |v i| := by
  classical
  let N := 2*H*L^2
  let a := (L:ℝ)⁻¹
  let d := (2*(H:ℝ)*L^3)⁻¹
  have dp : 0 < d := by unfold d; positivity
  have ap : 0 < a := by unfold a; positivity
  have span : (N:ℝ)*d = a := by unfold N d a; push_cast; field_simp
  by_contra fail
  have occ : ∀ k : Fin N, ∃ i, a + k.val*d < |v i| ∧ |v i| < a + k.val*d + d := by
    intro k
    by_contra empty
    apply fail
    refine ⟨a + k.val*d, le_add_of_nonneg_right (by positivity),?_,?_⟩
    · have le : ((k.val : ℝ) + 1)*d ≤ (N : ℝ)*d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt) dp.le
      change a + k.val*d + d ≤ 2*a
      linarith
    · intro i
      by_cases e : |v i| ≤ a + k.val*d
      · exact .inl e
      exact .inr (le_of_not_gt (fun u => empty ⟨i,lt_of_not_ge e,u⟩))
  choose f hf using occ
  have sep : ∀ k j : Fin N, k < j → f k ≠ f j := by
    intro k j lt eq
    have le : ((k.val : ℝ) + 1)*d ≤ (j.val : ℝ)*d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show k.val + 1 ≤ j.val from lt)) dp.le
    have u := (hf k).2
    rw [eq] at u
    linarith [(hf j).1]
  have inj : Function.Injective f := by
    intro k j eq
    rcases lt_trichotomy k j with lt|e|gt
    · exact (sep k j lt eq).elim
    · exact e
    · exact (sep j k gt eq.symm).elim
  have high : (N:ℝ)*a^2 ≤ (H:ℝ) := by
    calc
      _ = ∑ _ : Fin N, a^2 := by simp
      _ ≤ ∑ k : Fin N, v (f k)^2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [← sq_abs (v (f k))]
        exact pow_le_pow_left₀ ap.le ((le_add_of_nonneg_right (by positivity)).trans (hf k).1.le) _
      _ = ∑ i ∈ univ.image f, v i^2 := by rw [sum_image inj.injOn]
      _ ≤ ∑ i, v i^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ _ := bound
  have eq : (N:ℝ)*a^2 = 2*(H:ℝ) := by unfold N a; push_cast; field_simp
  have : 0 < (H:ℝ) := by positivity
  linarith
end BGT.Spectral
end

/- Sylvester -/
noncomputable section
namespace BGT.Spectral
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cut (v : ι → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => if t < |v i| then 1 else 0)

theorem cut_idem (v : ι → ℝ) (t : ℝ) : cut v t * cut v t = cut v t := by
  unfold cut
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  simp

omit [Fintype ι] in
theorem cut_star (v : ι → ℝ) (t : ℝ) : star (cut v t) = cut v t := by
  simp [cut, Matrix.star_eq_conjTranspose]

theorem separated_diag (v : ι → ℝ) (t b d : ℝ) (hd : 0 ≤ d)
    (sep : ∀ i, b < |v i| → t + d ≤ |v i|) (U : Matrix ι ι ℝ) :
    d^2 * mass ((1 - cut v t) * U * cut v b) ≤
      mass (U * diagonal v - diagonal v * U) := by
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [sub_mul,one_mul,cut,cut,Matrix.mul_diagonal, Matrix.sub_apply,Matrix.diagonal_mul,
      Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : t < |v i|
  · simp [hi, sq_nonneg]
  by_cases hj : b < |v j|
  · have low := le_of_not_gt hi
    have high := sep j hj
    have dist : d ≤ |v j - v i| := by linarith [abs_sub_abs_le_abs_sub (v j) (v i)]
    have bd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd dist 2) (sq_nonneg (U i j))
    rw [sq_abs] at bd
    simp only [hi,hj,ite_true,ite_false,zero_mul,sub_zero,mul_one]
    exact bd.trans_eq (by ring)
  · simp [hj, sq_nonneg]

def back (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  U * M * star (U : Matrix ι ι ℝ)

theorem change_back (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    change U (back U M) = M := by
  simp only [change,back,← Matrix.mul_assoc,U.property.1,one_mul]
  rw [Matrix.mul_assoc,U.property.1,mul_one]

theorem back_change (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    back U (change U M) = M := by
  simp only [change,back,← Matrix.mul_assoc,U.property.2,one_mul]
  rw [Matrix.mul_assoc,U.property.2,mul_one]

theorem change_sub (U : Matrix.unitaryGroup ι ℝ) (M N : Matrix ι ι ℝ) :
    change U (M-N) = change U M - change U N := by simp [change,mul_sub,sub_mul]

theorem change_one (U : Matrix.unitaryGroup ι ℝ) : change U 1 = 1 := by
  simp [change]

def projection {M : Matrix ι ι ℝ} (h : M.IsHermitian) (t : ℝ) :=
  back h.eigenvectorUnitary (cut h.eigenvalues t)

theorem projection_laws {M : Matrix ι ι ℝ} (h : M.IsHermitian) (t : ℝ) :
    let P := projection h t
    P * P = P ∧ star P = P := by
  dsimp only [projection]
  constructor
  · apply (Function.LeftInverse.injective (back_change h.eigenvectorUnitary))
    rw [change_mul, change_back, cut_idem]
  · simp only [back,StarMul.star_mul,star_star,cut_star,Matrix.mul_assoc]

theorem separated {M : Matrix ι ι ℝ} (h : M.IsHermitian) (t b d : ℝ) (hd : 0 ≤ d)
    (sep : ∀ i, b < |h.eigenvalues i| → t + d ≤ |h.eigenvalues i|)
    (U : Matrix ι ι ℝ) :
    d^2 * mass ((1 - projection h t) * U * projection h b) ≤ mass (U*M - M*U) := by
  let W := h.eigenvectorUnitary
  rw [← mass_change W ((1 - projection h t) * U * projection h b),
      ← mass_change W (U*M - M*U)]
  simp only [W, projection,change_mul,change_sub,change_one,change_back,diag_change h]
  exact separated_diag _ _ _ _ hd sep _

theorem sylvester {M : Matrix ι ι ℝ} (h : M.IsHermitian) (t d : ℝ) (hd : 0 ≤ d)
    (sep : ∀ i, |h.eigenvalues i| ≤ t ∨ t + d ≤ |h.eigenvalues i|)
    (U : Matrix ι ι ℝ) :
    d^2 * mass ((1 - projection h t) * U * projection h t) ≤ mass (U*M - M*U) :=
  separated h t t d hd (fun i hi => (sep i).resolve_left (not_le.mpr hi)) U

end BGT.Spectral
end

/- Commutator -/
noncomputable section
namespace BGT.Spectral
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def shift (σ : Equiv.Perm ι) : Matrix ι ι ℝ :=
  Matrix.of fun x y => if x = σ y then 1 else 0

theorem shift_diff (σ : Equiv.Perm ι) (T : Matrix ι ι ℝ) :
    mass (shift σ * T - T * shift σ) =
      ∑ x, ∑ y, (T x y - T (σ x) (σ y))^2 := by
  unfold mass
  rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [shift, Matrix.mul_apply]

private theorem scalar (a b c d x y : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (same : a ≠ 0 → d ≠ 0 → x = y) :
    (b*x*d - a*y*c)^2 ≤ 2*((b-a)^2*x^2 + (d-c)^2*y^2) := by
  have cut : a*x*d = a*y*d := by
    by_cases h : a = 0
    · simp [h]
    by_cases k : d = 0
    · simp [k]
    rw [same h k]
  have decomp : b*x*d - a*y*c = (b-a)*x*d + (d-c)*y*a := by linarith
  have small : ∀ r u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → (r*u)^2 ≤ r^2 := by
    intro r u hu
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hu.1,hu.2])
  rw [decomp]
  have l := small ((b-a)*x) d hd
  have r := small ((d-c)*y) a ha
  rw [mul_pow (b-a)] at l
  rw [mul_pow (d-c)] at r
  nlinarith [sq_nonneg ((b-a)*x*d - (d-c)*y*a)]

/-- Only mixed active indices require invariance. -/
theorem commutator (J : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (u : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (sym : ∀ x y, J x y = J y x)
    (same : ∀ i j, u (σ i) ≠ 0 → u j ≠ 0 → J i j = J (σ i) (σ j))
    (b : ℝ) (row : ∀ i, ∑ j, J i j ^ 2 ≤ b) :
    let T := Matrix.of (fun i j => u i * J i j * u j)
    mass (shift σ * T - T * shift σ) ≤ 4 * ((∑ i, (u i - u (σ i))^2)*b) := by
  let w := fun i => (u i - u (σ i))^2
  have block (f : ι → ι) (hf : ∀ i, ∑ j, J (f i) (f j)^2 ≤ b) :
      ∑ i, ∑ j, w i * J (f i) (f j)^2 ≤ (∑ i, w i)*b := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf i) (sq_nonneg _)
  have left := block id row
  have right := block σ (fun i => by
    rw [Equiv.sum_comp σ (fun j => J (σ i) j ^ 2)]
    exact row _)
  have swap : (∑ i, ∑ j, w j * J (σ i) (σ j)^2) =
      ∑ i, ∑ j, w i * J (σ i) (σ j)^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym (σ j)]
  dsimp only
  rw [shift_diff]
  calc
    _ ≤ ∑ i, ∑ j, 2 * (w i * J i j ^ 2 + w j * J (σ i) (σ j) ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        scalar _ _ _ _ _ _ (hu (σ i)) (hu j) (same i j)
    _ = 2 * ((∑ i, ∑ j, w i * J i j ^ 2) + (∑ i, ∑ j, w i * J (σ i) (σ j) ^ 2)) := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,swap]
    _ ≤ _ := by
      change _ ≤ 4 * ((∑ i, w i)*b)
      simp only [id] at left
      linarith
end BGT.Spectral
end

/- Cutoff -/
noncomputable section
namespace BGT.Local
open Spectral Matrix Classical
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

def H (K : Budget) : ℕ := param K ^ 5 * branch K ^ 18
theorem H_pos (K : Budget) : 0 < H K := Nat.mul_pos (pow_pos (param_pos K) _) (pow_pos (branch_pos K) _)

def unitCost (K : Budget) := param K ^ 4 * branch K
def spread (K : Budget) := param K ^ 3 * branch K ^ 9
def cutoffD (K : Budget) := 2048 * unitCost K
def extra (K : Budget) := 8 * cutoffD K * spread K

theorem unit_pos (K : Budget) : 0 < unitCost K :=
  Nat.mul_pos (pow_pos (param_pos K) _) (branch_pos K)
theorem spread_pos (K : Budget) : 0 < spread K :=
  Nat.mul_pos (pow_pos (param_pos K) _) (pow_pos (branch_pos K) _)
theorem cutoffD_pos (K : Budget) : 0 < cutoffD K := Nat.mul_pos (by decide) (unit_pos K)
theorem extra_pos (K : Budget) : 0 < extra K :=
  Nat.mul_pos (Nat.mul_pos (by decide) (cutoffD_pos K)) (spread_pos K)

open Finset

def patch (L : Local G) (A : Finset G) [Fintype (Window L A)] (i : ℕ) :=
  univ.filter fun x : Window L A => x.val ∈ L.power A (i+1)

theorem patch_size [Fintype (Window L A)] (h : L.Covered K A) (_hK : 1 ≤ K.base)
    {i : ℕ} (hi : i+3 ≤ 200) :
    ((patch L A i).card:ℝ) ≤ (multiplier (param K) (branch K) i:ℝ) * A.card := by
  obtain ⟨B,hB,b⟩ := growth h i hi
  have sub : (patch L A i).image Subtype.val ⊆ B :=
    fun _ hx => by
      obtain ⟨x,hm,rfl⟩ := mem_image.mp hx
      exact hB (mem_filter.mp hm).2
  have le := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at le
  exact (Nat.cast_le.mpr le).trans b

theorem patch_energy [Fintype (Window L A)] (h : L.Covered K A) (hK : 1 ≤ K.base)
    {i : ℕ} (hi : i+3 ≤ 200) (u : Window L A → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A (i+1)) :
    mass (weighted u) ≤ (multiplier (param K) (branch K) i:ℝ) := by
  have pos := card_pos h
  unfold mass
  rw [← sum_subset (subset_univ (patch L A i)) (by
    intro x _ hx
    have z : u x = 0 := Classical.byContradiction fun e => hx (mem_filter.mpr ⟨mem_univ _,supp x e⟩)
    simp [weighted,z])]
  apply (sum_le_sum (s := patch L A i) (fun x _ => row_energy h u hu x)).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (patch_size h hK hi)
    (by positivity : 0 ≤ (A.card:ℝ)⁻¹)).trans_eq (by field_simp)

/-- From the original local hypothesis, for each diagonal weight and
each reciprocal cutoff, construct the actual spectral projection.
The final inequality is the squared Frobenius form, before the
commutator is estimated by the translation of the weight. -/
theorem cutoff (hK : 1 ≤ K.base) (h : L.Covered K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 24)
    (D : ℕ) (hD : 0 < D) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have T := weighted u
    have v := (hermitian h u).eigenvalues
    have d := (2*(H K:ℝ)*(D:ℝ)^3)⁻¹
    ∃ t : ℝ, (D:ℝ)⁻¹ ≤ t ∧ t + d ≤ 2*(D:ℝ)⁻¹ ∧
      (∀ i, |v i| ≤ t ∨ t+d ≤ |v i|) ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ U : Matrix (Window L A) (Window L A) ℝ,
        d^2 * mass ((1-P)*U*P) ≤ mass (U*T - T*U) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  have ht := hermitian h u
  have bound : ∑ i, ht.eigenvalues i ^ 2 ≤ (H K:ℝ) := (spectral_mass ht).le.trans ((patch_energy h hK (i := 23) (by decide) u hu supp).trans_eq rfl)
  obtain ⟨t,lo,hi,sep⟩ := gap ht.eigenvalues (H K) D (H_pos K) hD bound
  have hp := projection_laws ht t
  exact ⟨t,lo,hi,sep,hp.1,hp.2,fun U => sylvester ht t _ (by positivity) sep U⟩

end BGT.Local

namespace BGT.Local
open Spectral Matrix Classical
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

/-- Every allowed local shift has a permutation extension. For any one
of them the squared commutator bound uses only the weight displacement. -/
theorem comm_bound [Fintype (Window L A)] (h : L.Covered K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 24)
    {g : G} (hg : g ∈ L.power A 12) {σ : Equiv.Perm (Window L A)}
    (ext : Extends g σ) :
    mass (shift σ * weighted u - weighted u * shift σ) ≤
      4 * ((∑ i, (u i - u (σ i))^2) * (A.card : ℝ)⁻¹) := by
  apply Spectral.commutator (L.kernel A) σ u hu
  · intro i j
    have e : L.Edge A i j ↔ L.Edge A j i :=
      ⟨fun p => reverse_edge h (x := i) (y := j) p,fun p => reverse_edge h (x := j) (y := i) p⟩
    simp only [kernel,of_apply,e]
  · intro i j a b
    simp only [kernel,of_apply,edge_shift h hg ext i j (pad h (supp _ a) (by decide) (by decide))
      (pad h (supp _ b) (by decide) (by decide))]
  · intro i
    simpa [weighted] using row_energy h (fun _ => 1) (by intro; simp) i

/-- The same projection works for all g in A¹². No abstract spectral,
commutator, gap or local extension assumptions. -/
theorem leakage (hK : 1 ≤ K.base) (h : L.Covered K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 24)
    (D : ℕ) (hD : 0 < D) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    ∃ t : ℝ, (D:ℝ)⁻¹ ≤ t ∧ t ≤ 2*(D:ℝ)⁻¹ ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ g ∈ L.power A 12, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
        mass ((1-P)*shift σ*P) ≤ (4*(H K:ℝ)*(D:ℝ)^3)^2 *
          ((∑ i, (u i - u (σ i))^2) * (A.card : ℝ)⁻¹) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨t,lo,hi,_,p,s,b⟩ := cutoff hK h u hu supp D hD
  have hp : 0 < (H K:ℝ) := Nat.cast_pos.mpr (H_pos K)
  refine ⟨t,lo,(le_add_of_nonneg_right (by positivity)).trans hi,p,s,?_⟩
  intro g hg
  obtain ⟨σ,ex⟩ := extend_shift h hg
  refine ⟨σ,ex,?_⟩
  have r := (b (shift σ)).trans (comm_bound h u hu supp hg ex)
  apply le_of_mul_le_mul_left _ (show 0 < ((2*(H K:ℝ)*(D:ℝ)^3)⁻¹)^2 by positivity)
  apply r.trans_eq
  field_simp
  ring
end BGT.Local
end

/- Operator -/
noncomputable section
namespace BGT.Spectral
open Matrix Finset
variable {ι : Type} [Fintype ι]

def normSq (v : ι → ℝ) := ∑ i, v i ^ 2

/-- A bound on the squared Euclidean operator norm. -/
def OpSq (M : Matrix ι ι ℝ) (c : ℝ) : Prop :=
  ∀ v, normSq (M *ᵥ v) ≤ c * normSq v

theorem op_of_mass {M : Matrix ι ι ℝ} {c : ℝ} (b : mass M ≤ c) : OpSq M c := by
  intro v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b (show 0 ≤ normSq v by
    unfold normSq; positivity))
  unfold mass normSq
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq univ (M i) v
end BGT.Spectral

namespace BGT.Local
open Spectral Classical
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

/-- §1 leakage in operator form, with the normalisation written out.
The cutoff is simultaneous over the 12-fold domain. -/
theorem operator_leakage (hK : 1 ≤ K.base) (h : L.Covered K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 24)
    (D : ℕ) (hD : 0 < D) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    ∃ t : ℝ, (D:ℝ)⁻¹ ≤ t ∧ t ≤ 2*(D:ℝ)⁻¹ ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ g ∈ L.power A 12, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
        OpSq ((1-P)*shift σ*P) ((4*(H K:ℝ)*(D:ℝ)^3)^2 *
          ((∑ i, (u i - u (σ i))^2) * (A.card : ℝ)⁻¹)) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨t,lo,hi,p,s,b⟩ := leakage hK h u hu supp D hD
  refine ⟨t,lo,hi,p,s,?_⟩
  intro g hg
  obtain ⟨σ,ext,bd⟩ := b g hg
  exact ⟨σ,ext,op_of_mass bd⟩
end BGT.Local
end

/- Smooth -/
noncomputable section
namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable {V : Set G} {w : G → ℕ} {cap : ℕ}

def smooth (L : Local G) (A : Finset G) [Fintype (Window L A)]
    (V : Set G) (w : G → ℕ) (cap : ℕ) : Window L A → ℝ :=
  L.kernel A *ᵥ fun y => weight L A V w cap y.val

variable (h : L.Covered K A)
include h

theorem smooth_mem [Fintype (Window L A)] (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v)
    (x : Window L A) : smooth L A V w cap x ∈ Set.Icc (0 : ℝ) 1 := by
  have hn := card_pos h
  unfold smooth mulVec dotProduct
  constructor
  · apply sum_nonneg
    intro i _
    exact mul_nonneg (by simp only [kernel,of_apply]; split <;> positivity)
      (weight_mem h pos hw i.val).1
  · calc
      _ ≤ ∑ y : Window L A, if L.Edge A x y then (A.card:ℝ)⁻¹ else 0 := by
        apply sum_le_sum
        intro i _
        simp only [kernel,of_apply]
        split
        · exact mul_le_of_le_one_right (by positivity) (weight_mem h pos hw i.val).2
        · simp
      _ ≤ (A.card:ℝ) * (A.card:ℝ)⁻¹ := by
        rw [← sum_filter, sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (row_card x)) (by positivity)
      _ = _ := by field_simp

theorem smooth_support [Fintype (Window L A)] (pos : 0 < cap)
    (hw : ∀ v ∈ V, 0 < w v) (small : V ⊆ L.power A 4)
    (x : Window L A) (nz : smooth L A V w cap x ≠ 0) :
    x.val ∈ L.power A 8 := by
  by_contra bad
  apply nz
  unfold smooth mulVec dotProduct
  apply sum_eq_zero
  intro y _
  by_cases hy : weight L A V w cap y.val = 0
  · simp [hy]
  have p := weight_support h pos hw small y.val hy
  have none : ¬ L.Edge A x y := by
    intro e
    obtain ⟨a,ha,m⟩ := reverse_edge h (x := x) (y := y) e
    exact bad (joined h p (letter ha h) (by decide) m)
  simp [kernel,none]

theorem smooth_one [Fintype (Window L A)] (x : Window L A) (hx : x.val ∈ L.power A 2) :
    smooth L A V w cap x = 1 := by
  have hn := card_pos h
  have ex : ∀ a ∈ A, ∃ y : Window L A, L.mul x a y := by
    intro a ha
    obtain ⟨z,hz,q⟩ := join h hx (letter ha h) (by decide)
    exact ⟨⟨z,pad h hz (by decide) (by decide)⟩,q⟩
  have : Nonempty (Window L A) := ⟨x⟩
  choose! f hf using ex
  let S := univ.filter (fun y : Window L A => L.Edge A x y)
  have eq : A.image f = S := by
    ext y
    constructor
    · intro e
      obtain ⟨a,ha,rfl⟩ := mem_image.mp e
      exact mem_filter.mpr ⟨mem_univ _,a,ha,hf a ha⟩
    · intro e
      obtain ⟨a,ha,m⟩ := (mem_filter.mp e).2
      exact mem_image.mpr ⟨a,ha,Subtype.ext (L.unique (hf a ha) m)⟩
  have inj : Set.InjOn f A := by
    intro a ha b hb e
    have pa := hf a ha
    rw [e] at pa
    obtain ⟨t,_,q⟩ := join h (inverse_power h hx (by decide)) (f b).property (by decide)
    exact (L.assoc (L.leftInv _) pa (L.left a) q).trans
      (L.assoc (L.leftInv _) (hf b hb) (L.left b) q).symm
  have card : S.card = A.card := by rw [← eq,card_image_of_injOn inj]
  unfold smooth mulVec dotProduct
  calc
    _ = ∑ y : Window L A, if L.Edge A x y then (A.card:ℝ)⁻¹ else 0 := by
      apply sum_congr rfl
      intro y _
      simp only [kernel,of_apply]
      split
      · rename_i e
        obtain ⟨a,ha,m⟩ := e
        rw [weight_one h (joined h hx (letter ha h) (by decide) m),mul_one]
      · rw [zero_mul]
    _ = 1 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,card]
      field_simp

end BGT.Local.Paths

namespace BGT.Local.Paths
open Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable {V : Set G} {w : G → ℕ} {cap : ℕ}

/-- Specialize the spectral estimate to the distance cutoff smoothed
with the original averaging kernel. The threshold is H⁻². -/
theorem first_cut (hK : 1 ≤ K.base) (h : L.Covered K A)
    (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v) (small : V ⊆ L.power A 4) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have u := smooth L A V w cap
    have D := H K ^ 2
    (∀ x : Window L A, x.val ∈ L.power A 2 → u x = 1) ∧
    ∃ t : ℝ, (D:ℝ)⁻¹ ≤ t ∧ t ≤ 2*(D:ℝ)⁻¹ ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ g ∈ L.power A 12, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
        OpSq ((1-P)*shift σ*P) ((4*(H K:ℝ)*(D:ℝ)^3)^2 *
          ((∑ i, (u i - u (σ i))^2) * (A.card : ℝ)⁻¹)) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  exact ⟨fun x hx => smooth_one h x hx,
    operator_leakage hK h _ (smooth_mem h pos hw)
      (fun x nz => pad h (smooth_support h pos hw small x nz) (by decide) (by decide))
      _ (pow_pos (H_pos K) _)⟩
end BGT.Local.Paths
end

/- Prices -/
noncomputable section
namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

/-- J_g − J on the 16-fold square, extended by zero.
For g ∈ A⁴, the intermediate point gy lies in A²⁰. -/
def difference (L : Local G) (A : Finset G) (g : G) :
    Matrix (Window L A) (Window L A) ℝ :=
  Matrix.of fun x y =>
    if x.val ∈ L.power A 16 ∧ y.val ∈ L.power A 16 then
      (if ∃ z, L.mul g y z ∧ L.Edge A x z then (A.card : ℝ)⁻¹ else 0) - L.kernel A x y
    else 0

def shifts (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget) : Set G :=
  {g | g ∈ L.power A 4 ∧ OpSq (difference L A g) (((272*(unitCost K:ℝ))⁻¹)^2)}

def Run (L : Local G) (V : Set G) (g : G) (n : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → ∃ z ∈ V, L.Product (List.replicate i g) z

def times (L : Local G) (V : Set G) (N : ℕ) (g : G) :=
  (range (N+1)).filter (Run L V g)

theorem times_nonempty (L : Local G) (V : Set G) (N : ℕ) (g : G) :
    (times L V N g).Nonempty :=
  ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), fun i hi h => by omega⟩⟩

def longest (L : Local G) (V : Set G) (N : ℕ) (g : G) :=
  (times L V N g).max' (times_nonempty L V N g)

def price (L : Local G) (V : Set G) (N : ℕ) (g : G) :=
  N.factorial / longest L V N g

theorem longest_spec (L : Local G) (V : Set G) (N : ℕ) (g : G) :
    longest L V N g ≤ N ∧ Run L V g (longest L V N g) ∧
    ∀ j, j ≤ N → Run L V g j → j ≤ longest L V N g := by
  have a := mem_filter.mp (max'_mem (times L V N g) (times_nonempty L V N g))
  exact ⟨Nat.le_of_lt_succ (mem_range.mp a.1),a.2,fun j hj r =>
    le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),r⟩)⟩

theorem single_product (L : Local G) (g : G) : L.Product [g] g := by
  refine ⟨L.val,rfl,fun x => L.total_eq (L.right x),L.total_eq (L.right g),?_⟩
  intro a b c d eq
  have l := congrArg List.length eq
  simp only [List.length_append,List.length_singleton] at l
  by_cases e : b = []
  · subst b; exact L.left _
  · have n : 0 < b.length := List.length_pos_of_ne_nil e
    have z : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst c
    rw [List.append_nil]
    exact L.right _

theorem price_spec {V : Set G} {N : ℕ} (L : Local G) (pos : 0 < N) (g : G) (hg : g ∈ V) :
    0 < longest L V N g ∧ price L V N g * longest L V N g = N.factorial ∧
    0 < price L V N g := by
  obtain ⟨le,_,m⟩ := longest_spec L V N g
  have a : 1 ≤ longest L V N g := by
    apply m 1 pos
    intro i hi l
    rw [show i = 1 by omega]
    exact ⟨g,hg,single_product L g⟩
  have p : price L V N g * longest L V N g = N.factorial :=
    Nat.div_mul_cancel (Nat.dvd_factorial a le)
  refine ⟨a,p,?_⟩
  by_contra! z
  rw [Nat.eq_zero_of_le_zero z,zero_mul] at p
  exact (Nat.factorial_pos N).ne p

/-- The capped exit problem has an actual minimizing path if the
normalized cost is below one. The common denominator is N!. -/
theorem capped (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have w := price L V N
    have cap := N.factorial
    have R := radius L A V w cap
    have u := smooth L A V w cap
    0 < R ∧ (R = cap ∨ ∃ x, L.Walk A V w L.e x R ∧ x ∉ L.power A 4) ∧
    (∀ x, u x ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ x : Window L A, x.val ∈ L.power A 2 → u x = 1) ∧
    (∀ x : Window L A, u x ≠ 0 → x.val ∈ L.power A 8) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  have hw := fun g (hg : g ∈ shifts L A K) => (price_spec L pos g hg).2.2
  have cp := Nat.factorial_pos N
  exact ⟨radius_pos h cp hw, radius_dichotomy,smooth_mem h cp hw,
    fun x hx => smooth_one h x hx, smooth_support h cp hw (fun _ hx => hx.1)⟩
end BGT.Local.Paths

namespace BGT.Local.Paths
open Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

/-- The single-cut estimate for the capped weight. The sharper proof
of the exit bound uses the two thresholds in priced_leakage. -/
theorem capped_leakage (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have u := smooth L A V (price L V N) N.factorial
    have D := H K ^ 2
    (∀ x : Window L A, x.val ∈ L.power A 2 → u x = 1) ∧
    ∃ t : ℝ, (D:ℝ)⁻¹ ≤ t ∧ t ≤ 2*(D:ℝ)⁻¹ ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ g ∈ L.power A 12, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
        OpSq ((1-P)*shift σ*P) ((4*(H K:ℝ)*(D:ℝ)^3)^2 *
          ((∑ i, (u i - u (σ i))^2) * (A.card : ℝ)⁻¹)) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  have hw := fun g (hg : g ∈ shifts L A K) => (price_spec L pos g hg).2.2
  exact first_cut hK h (Nat.factorial_pos N) hw (fun _ hx => hx.1)
end BGT.Local.Paths
end

/- Mixed -/
noncomputable section
namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

def Supported (n : ℕ) (b : Window L A → ℝ) : Prop :=
  ∀ x, b x ≠ 0 → x.val ∈ L.power A n

def delta {ι : Type} (σ : Equiv.Perm ι) (b : ι → ℝ) : ι → ℝ :=
  fun x => b x - b (σ.symm x)

variable (h : L.Covered K A)
include h

omit [Fintype (Window L A)] in
theorem delta_support (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {b : Window L A → ℝ} (hb : Supported 7 b) : Supported 11 (delta σ b) := by
  intro x nz
  by_cases eq : b x = 0
  · have p := hb (σ.symm x) (by intro e; exact nz (by simp [delta,eq,e]))
    have m := ext _ (pad h p (by decide) (by decide))
    rw [Equiv.apply_symm_apply] at m
    exact joined h hg p (by decide) m
  exact pad h (hb x eq) (by decide) (by decide)

omit [Fintype (Window L A)] in
theorem kernel_move (hg : g ∈ L.power A 4) (ext : Extends g σ)
    (x y : Window L A) (hy : y.val ∈ L.power A 11) :
    L.kernel A (σ.symm x) y = L.kernel A x (σ y) := by
  have py := ext y (pad h hy (by decide) (by decide))
  have eq : L.Edge A (σ.symm x) y ↔ L.Edge A x (σ y) := by
    by_cases hx : x.val ∈ L.power A 36
    · simpa using edge_shift h (pad h hg (by decide) (by decide)) ext (σ.symm x) y
        (by simpa using hx) (pad h hy (by decide) (by decide))
    constructor
    · intro e
      obtain ⟨a,ha,m⟩ := reverse_edge h (x := σ.symm x) (y := y) e
      have p := joined h hy (letter ha h) (by decide) m
      have t := ext _ (pad h p (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at t
      exact False.elim (hx (pad h (joined h hg p (by decide) t) (by decide) (by decide)))
    · intro e
      obtain ⟨a,ha,m⟩ := reverse_edge h (x := x) (y := σ y) e
      have p := joined h hg hy (by decide) py
      exact False.elim (hx (pad h (joined h p (letter ha h) (by decide) m) (by decide) (by decide)))
  simp only [kernel,of_apply,eq]

theorem kernel_commute (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {b : Window L A → ℝ} (hb : Supported 11 b) :
    delta σ (L.kernel A *ᵥ b) = L.kernel A *ᵥ delta σ b := by
  funext x
  simp only [delta,mulVec,dotProduct,mul_sub,sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp σ (fun y => L.kernel A x y * b (σ.symm y))]
  apply sum_congr rfl
  intro y _
  rw [Equiv.symm_apply_apply]
  by_cases e : b y = 0
  · simp [e]
  rw [kernel_move h hg ext x y (hb y e)]

omit [Fintype (Window L A)] in
theorem shifted_entry (ext : Extends g σ)
    (x y : Window L A) (hy : y.val ∈ L.power A 16) :
    (∃ z, L.mul g y z ∧ L.Edge A x z) ↔ L.Edge A x (σ y) := by
  have p := ext y (pad h hy (by decide) (by decide))
  exact ⟨fun ⟨_,m,e⟩ => L.unique m p ▸ e,fun e => ⟨_,p,e⟩⟩

theorem difference_apply (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {b : Window L A → ℝ} (hb : Supported 11 b) :
    difference L A g *ᵥ b = -delta σ (L.kernel A *ᵥ b) := by
  funext x
  simp only [Pi.neg_apply,delta,neg_sub,mulVec,dotProduct]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  by_cases e : b y = 0
  · simp [e]
  have hy := hb y e
  have py : y.val ∈ L.power A 16 := pad h hy (by decide) (by decide)
  rw [kernel_move h hg ext x y hy,← sub_mul]
  by_cases hx : x.val ∈ L.power A 16
  · simp only [difference,of_apply,if_pos (And.intro hx py),shifted_entry h ext x y py,kernel]
  have none : ∀ z : Window L A, z.val ∈ L.power A 15 → ¬ L.Edge A x z := by
    intro z hz edge
    obtain ⟨a,ha,m⟩ := reverse_edge h (x := x) (y := z) edge
    exact hx (pad h (joined h hz (letter ha h) (by decide) m) (by decide) (by decide))
  have p := ext y (pad h hy (by decide) (by decide))
  simp [difference,hx,kernel,none y (pad h hy (by decide) (by decide)),
    none (σ y) (joined h hg hy (by decide) p)]

theorem smooth_bound (hg : g ∈ shifts L A K) (ext : Extends g σ)
    {b : Window L A → ℝ} (hb : Supported 11 b) :
    normSq (delta σ (L.kernel A *ᵥ b)) ≤ ((272*(unitCost K:ℝ))⁻¹)^2 * normSq b := by
  have a := hg.2 b
  rw [difference_apply h hg.1 ext hb] at a
  simpa only [normSq,Pi.neg_apply,neg_sq] using a

theorem mixed_bound {v : G} {τ : Equiv.Perm (Window L A)}
    (hg : g ∈ shifts L A K) (ext : Extends g σ)
    (hv : v ∈ L.power A 4) (ev : Extends v τ)
    {b : Window L A → ℝ} (hb : Supported 7 b) :
    normSq (delta σ (delta τ (L.kernel A *ᵥ b))) ≤
      ((272*(unitCost K:ℝ))⁻¹)^2 * normSq (delta τ b) := by
  have hs : Supported 11 b := fun x e => pad h (hb x e) (by decide) (by decide)
  rw [kernel_commute h hv ev hs]
  exact smooth_bound h hg ext (delta_support h hv ev hb)
end BGT.Local.Paths

namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

theorem op_transpose {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ} {c : ℝ}
    (b : OpSq M c) : OpSq Mᵀ c := by
  intro v
  let u := Mᵀ *ᵥ v
  have eq : normSq u = v ⬝ᵥ (M *ᵥ u) := by
    rw [dotProduct_mulVec,← mulVec_transpose]
    simp only [normSq,dotProduct,sq,u]
  have e : normSq u ^ 2 ≤ normSq v * (c * normSq u) := by
    calc
      _ = (v ⬝ᵥ (M *ᵥ u)) ^ 2 := congrArg (· ^ 2) eq
      _ ≤ normSq v * normSq (M *ᵥ u) := sum_mul_sq_le_sq_mul_sq univ v _
      _ ≤ _ := mul_le_mul_of_nonneg_left (b u) (by unfold normSq; positivity)
  by_cases p : 0 < normSq u
  · exact le_of_mul_le_mul_right (by change normSq u * normSq u ≤ c * normSq v * normSq u; rw [← sq, mul_assoc, mul_left_comm c]; exact e) p
  have z : normSq u = 0 := le_antisymm (le_of_not_gt p) (by unfold normSq; positivity)
  have q := b v
  exact z.le.trans ((show 0 ≤ normSq (M *ᵥ v) by unfold normSq; positivity).trans q)

variable (h : L.Covered K A)
include h

theorem diff_transpose {g : G} (hg : g ∈ L.power A 4) :
    difference L A (L.inv g) = (difference L A g)ᵀ := by
  ext x y
  by_cases p : x.val ∈ L.power A 16 ∧ y.val ∈ L.power A 16
  · obtain ⟨z,hz,m⟩ := join h (inverse_power h hg (by decide)) p.2 (by decide)
    obtain ⟨t,ht,n⟩ := join h hg p.1 (by decide)
    let u : Window L A := ⟨z,pad h hz (by decide) (by decide)⟩
    let v : Window L A := ⟨t,pad h ht (by decide) (by decide)⟩
    have e : (∃ a, L.mul (L.inv g) y a ∧ L.Edge A x a) ↔
        (∃ a, L.mul g x a ∧ L.Edge A y a) := by
      constructor
      · rintro ⟨a,ma,ea⟩
        rw [L.unique ma m] at ea
        obtain ⟨b,hb,q⟩ := reverse_edge h (x := x) (y := u) ea
        obtain ⟨d,_,r⟩ := join h y.property (letter hb h) (by decide)
        obtain ⟨c,_,s⟩ := join h hg hz (by decide)
        have iden := L.assoc (L.rightInv g) m (L.left _) s
        subst c
        exact ⟨t,n,b,hb,L.assoc s q r n ▸ r⟩
      · rintro ⟨a,ma,ea⟩
        rw [L.unique ma n] at ea
        obtain ⟨b,hb,q⟩ := reverse_edge h (x := y) (y := v) ea
        obtain ⟨d,_,r⟩ := join h x.property (letter hb h) (by decide)
        have s := cancel_shift h (pad h hg (by decide) (by decide)) v.property n
        exact ⟨z,m,b,hb,L.assoc s q r m ▸ r⟩
    have ex : L.Edge A x y ↔ L.Edge A y x :=
      ⟨fun a => reverse_edge h (x := x) (y := y) a,fun a => reverse_edge h (x := y) (y := x) a⟩
    simp only [difference,transpose_apply,of_apply,kernel,e,ex,p.1,p.2]
  · have q := mt And.symm p
    simp only [difference,transpose_apply,of_apply,if_neg p,if_neg q]

theorem shifts_inv [Fintype (Window L A)] {g : G} (hg : g ∈ shifts L A K) :
    L.inv g ∈ shifts L A K := by
  refine ⟨inverse_power h hg.1 (by decide),?_⟩
  rw [diff_transpose h hg.1]
  exact op_transpose hg.2

theorem inv_mul_four {x y z : G} (hx : x ∈ L.power A 4) (hy : y ∈ L.power A 4)
    (m : L.mul x y z) : L.mul (L.inv y) (L.inv x) (L.inv z) := by
  obtain ⟨t,ht,q⟩ := join h (inverse_power h hy (by decide))
    (inverse_power h hx (by decide)) (by decide)
  obtain ⟨u,_,s⟩ := join h ht hx (by decide)
  have e := L.assoc q (L.leftInv x) s (L.right _)
  subst u
  obtain ⟨r,_,p⟩ := join h ht (joined h hx hy (by decide) m) (by decide)
  have eq := L.assoc s m (L.leftInv y) p
  subst r
  rwa [inverse_of_left p]

theorem run_inv [Fintype (Window L A)] {g : G} {n : ℕ}
    (run : Run L (shifts L A K) g n) :
    Run L (shifts L A K) (L.inv g) n := by
  intro i hi lim
  obtain ⟨z,hz,⟨v,ve,vs,vz,vm⟩⟩ := run i hi lim
  have ii : ∀ a, L.inv (L.inv a) = a := fun a => inverse_of_left (L.rightInv a)
  let rev := fun w : List G => w.reverse.map L.inv
  have rr : rev (List.replicate i (L.inv g)) = List.replicate i g := by
    simp [rev,List.map_replicate,ii]
  have sm : ∀ a b c, a ++ b ++ c = List.replicate i g → v b ∈ L.power A 4 := by
    intro a b c eq
    by_cases e : b = []
    · rw [e,ve]
      exact pad h (letter h.1.1 h) (by decide) (by decide)
    have len := congrArg List.length eq
    simp only [List.length_append,List.length_replicate] at len
    have l := List.length_pos_of_ne_nil e
    obtain ⟨x,hx,px⟩ := run b.length l (by omega)
    have bb : b = List.replicate b.length g := by
      apply List.ext_getElem
      · simp
      intro j hj _
      have mem : b[j] ∈ a ++ b ++ c := by simp [List.getElem_mem]
      rw [eq] at mem
      simpa using (List.mem_replicate.mp mem).2
    have pb : L.Product b (v b) := by
      refine ⟨v,ve,vs,rfl,?_⟩
      intro d f k t w
      apply vm (a ++ d) f k (t ++ c)
      rw [← eq,← w]
      simp [List.append_assoc]
    exact (pb.unique L (bb.symm ▸ px)).symm ▸ hx.1
  refine ⟨_,shifts_inv h hz,fun w => L.inv (v (rev w)),by simp [rev,ve,inverse_of_left (L.left L.e)],
    fun x => by simp [rev,vs,ii],by simp only [rr,vz],?_⟩
  intro a b c d eq
  have m : rev d ++ rev c ++ rev b ++ rev a = List.replicate i g := by
    rw [← rr,← eq]
    simp [rev,List.append_assoc]
  have q := inv_mul_four h (sm (rev d) (rev c) (rev b ++ rev a)
    (by rw [← List.append_assoc]; exact m)) (sm _ _ _ m) (vm _ _ _ _ m)
  simpa only [rev,List.reverse_append,List.map_append] using q

theorem price_inv [Fintype (Window L A)] (N : ℕ) (g : G) :
    price L (shifts L A K) N (L.inv g) = price L (shifts L A K) N g := by
  let V := shifts L A K
  have le : ∀ a, longest L V N a ≤ longest L V N (L.inv a) := by
    intro a
    obtain ⟨l,r,_⟩ := longest_spec L V N a
    exact (longest_spec L V N (L.inv a)).2.2 _ l (run_inv h r)
  have e := le (L.inv g)
  rw [inverse_of_left (L.rightInv g)] at e
  unfold price
  rw [le_antisymm e (le g)]
end BGT.Local.Paths
namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

def cutoffWeight (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (N : ℕ) (x : Window L A) : ℝ :=
  weight L A (shifts L A K) (price L (shifts L A K) N) N.factorial x.val

variable (h : L.Covered K A)
include h

theorem weight_supp {N : ℕ} (pos : 0 < N) : Supported 7 (cutoffWeight L A K N) :=
  fun x nz => weight_support h (V := shifts L A K) (Nat.factorial_pos N)
    (fun v hv => (price_spec L pos v hv).2.2) (fun _ hv => hv.1) x.val nz

theorem price_lipschitz {N : ℕ} (pos : 0 < N) (hg : g ∈ shifts L A K)
    (ext : Extends g σ) (x : Window L A) :
    let V := shifts L A K
    let w := price L V N
    |delta σ (cutoffWeight L A K N) x| ≤ (w g : ℝ) / radius L A V w N.factorial := by
  let V := shifts L A K
  let w := price L V N
  have hw : ∀ a ∈ V, 0 < w a := fun a ha => (price_spec L pos a ha).2.2
  have small : V ⊆ L.power A 4 := fun _ e => e.1
  have s := weight_supp h (K := K) pos
  by_cases a : (σ.symm x).val ∈ L.power A 60
  · have m := ext _ a
    rw [Equiv.apply_symm_apply] at m
    have r := cancel_shift h (pad h hg.1 (by decide) (by decide)) x.property m
    have u := weight_edge h (Nat.factorial_pos N) hw small (shifts_inv h hg) r
    have eq : w (L.inv g) = w g := price_inv h N g
    rw [eq] at u
    exact abs_sub_le_iff.mpr ⟨u,weight_edge h (Nat.factorial_pos N) hw small hg m⟩
  · have q : cutoffWeight L A K N (σ.symm x) = 0 :=
      Classical.byContradiction fun nz => a (pad h (s _ nz) (by decide) (by decide))
    have p : cutoffWeight L A K N x = 0 := by
      by_contra nz
      have b := back_active h (pad h hg.1 (by decide) (by decide)) ext
        (x := σ.symm x) (by rw [Equiv.apply_symm_apply]; exact pad h (s _ nz) (by decide) (by decide))
      exact a b
    simp only [delta,p,q,sub_zero,abs_zero]
    positivity

omit h [Fintype (Window L A)] in
theorem first_size (K : Budget) :
    2*(multiplier (param K) (branch K) 6:ℝ) ≤
      2*(param K:ℝ)^4*(branch K:ℝ)^2 := by
  have b : (branch K:ℝ) ≤ param K := by exact_mod_cast branch_le K
  simp only [show multiplier (param K) (branch K) 6 = param K^3 * branch K^3 from rfl,
    Nat.cast_mul,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_right b
    (by positivity : 0 ≤ (param K:ℝ)^3 * (branch K:ℝ)^2)]

omit h [Fintype (Window L A)] in
theorem broad_size (K : Budget) :
    2*(multiplier (param K) (branch K) 23:ℝ) ≤ (spread K:ℝ)^2 := by
  change 2*((param K^5*branch K^18:ℕ):ℝ) ≤ _
  unfold spread
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (param_big K)
    (by positivity : 0 ≤ (param K:ℝ)^5 * (branch K:ℝ)^18)]

theorem norm_control (hK : 1 ≤ K.base) {b : Window L A → ℝ} {c : ℝ} {i : ℕ}
    (hi : i+3 ≤ 200) {d : ℝ} (hd : 2*(multiplier (param K) (branch K) i:ℝ) ≤ d)
    (σ : Equiv.Perm (Window L A))
    (supp : ∀ x, b x ≠ 0 → x ∈ patch L A i ∨ σ.symm x ∈ patch L A i)
    (bd : ∀ x, |b x| ≤ c) : normSq b ≤ d * A.card * c^2 := by
  let S := patch L A i
  let B := S ∪ S.image σ
  have size : B.card ≤ 2*S.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have big : (B.card:ℝ) ≤ d * A.card := by
    have e := Nat.cast_le (α := ℝ) |>.mpr size
    rw [Nat.cast_mul,Nat.cast_ofNat] at e
    apply (e.trans (mul_le_mul_of_nonneg_left (patch_size h hK hi) (by norm_num))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  unfold normSq
  rw [← sum_subset (subset_univ B) (by
    intro x _ hx
    have z : b x = 0 := by
      by_contra nz
      apply hx
      exact mem_union.mpr ((supp x nz).imp_right fun a =>
        mem_image.mpr ⟨_,a,σ.apply_symm_apply x⟩)
    rw [z,zero_pow (by decide : 2 ≠ 0)])]
  apply (sum_le_sum (s := B) (fun x _ => (sq_abs (b x)).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (bd x) 2))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right big (sq_nonneg _)

omit h in
theorem delta_patch {b : Window L A → ℝ} {i : ℕ}
    (hb : Supported (i+1) b) (x : Window L A) (nz : delta σ b x ≠ 0) :
    x ∈ patch L A i ∨ σ.symm x ∈ patch L A i := by
  by_cases z : b x = 0
  · exact .inr (mem_filter.mpr ⟨mem_univ _,hb _ (fun e => nz (by simp [delta,z,e]))⟩)
  exact .inl (mem_filter.mpr ⟨mem_univ _,hb _ z⟩)
end BGT.Local.Paths

namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {ι : Type} [Fintype ι]

/-- Average the first difference over an orbit segment. The error term
uses the mixed differences only at times strictly below the endpoint. -/
theorem average_delta (σ : Equiv.Perm ι) (b : ι → ℝ) (j : ℕ)
    {E D : ℝ} (last : normSq (delta (σ ^ j) b) ≤ E)
    (mix : ∀ i < j, normSq (delta (σ ^ i) (delta σ b)) ≤ D) :
    (j:ℝ)^2 * normSq (delta σ b) ≤ 2 * E + 2 * (j:ℝ)^2 * D := by
  let d := delta σ b
  let r := fun i => delta (σ ^ i) d
  have telesc : ∀ k : ℕ, ∀ x, ∑ i ∈ range k, d ((σ ^ i).symm x) =
      delta (σ ^ k) b x := by
    intro k x
    induction k with
    | zero => simp [delta, pull_end]
    | succ k ih =>
      rw [sum_range_succ,ih,pow_succ]
      change (b x - b ((σ ^ k).symm x)) + (b ((σ ^ k).symm x) - b (σ.symm ((σ ^ k).symm x))) = b x - b (σ.symm ((σ ^ k).symm x))
      ring
  have eq (x : ι) : (j:ℝ) * d x = delta (σ ^ j) b x + ∑ i ∈ range j, r i x := by
    change _ = _ + ∑ i ∈ range j, (d x - d ((σ ^ i).symm x))
    rw [sum_sub_distrib,telesc,sum_const,card_range,nsmul_eq_mul]
    ring
  have est (x : ι) : ((j:ℝ) * d x)^2 ≤ 2 * (delta (σ ^ j) b x)^2 +
      2 * (j:ℝ) * ∑ i ∈ range j, r i x ^ 2 := by
    have a := sum_mul_sq_le_sq_mul_sq (range j) (fun _ => (1:ℝ)) (fun i => r i x)
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at a
    rw [eq]
    nlinarith [sq_nonneg (delta (σ ^ j) b x - ∑ i ∈ range j, r i x)]
  have s := sum_le_sum (s := univ) (fun x _ => est x)
  simp only [mul_pow,← mul_sum,sum_add_distrib] at s
  rw [sum_comm (s := univ) (t := range j)] at s
  have t : ∑ i ∈ range j, normSq (r i) ≤ (j:ℝ) * D := by
    simpa using (sum_le_sum (s := range j) (fun i hi => mix i (mem_range.mp hi)))
  refine s.trans (add_le_add (mul_le_mul_of_nonneg_left last (by norm_num)) ?_)
  rw [show 2 * (j:ℝ)^2 * D = 2 * j * (j * D) by ring]
  exact mul_le_mul_of_nonneg_left t (by positivity)
end BGT.Local.Paths

namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Covered K A)
include h

omit [Fintype (Window L A)] in
theorem power_action (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {i : ℕ} {z : G} (p : L.Product (List.replicate i g) z)
    (r : Run L (L.power A 4) g i) (x : Window L A) (hx : x.val ∈ L.power A 36) :
    L.mul z x ((σ ^ i) x) := by
  induction i generalizing z with
  | zero =>
    rw [p.nil L,pow_zero]
    exact L.left _
  | succ i ih =>
    obtain ⟨a,b,pa,pb,m⟩ := p.cut L [g] (List.replicate i g) (by simp [List.replicate_succ])
    rw [pa.single L] at m
    have sm : b ∈ L.power A 4 := by
      by_cases e : i = 0
      · subst i
        rw [pb.nil L]
        exact pad h (letter h.1.1 h) (by decide) (by decide)
      obtain ⟨y,hy,q⟩ := r i (by omega) (by omega)
      rwa [pb.unique L q]
    have t := ih pb (fun j hj jl => r j hj (by omega))
    have s := ext _ (pad h (joined h sm hx (by decide) t) (by decide) (by decide))
    obtain ⟨y,_,u⟩ := join h (joined h hg sm (by decide) m) hx (by decide)
    rw [pow_succ',Equiv.Perm.mul_apply]
    rw [L.assoc m t u s] at u
    exact u

theorem delta_power {j : ℕ} (hg : g ∈ shifts L A K) (ext : Extends g σ)
    (r : Run L (shifts L A K) g j) {i : ℕ} (hi : 0 < i) (le : i ≤ j) :
    ∃ z ∈ shifts L A K, ∃ τ : Equiv.Perm (Window L A), Extends z τ ∧
      ∀ b : Window L A → ℝ, Supported 36 b → delta (σ ^ i) b = delta τ b := by
  obtain ⟨z,hz,p⟩ := r i hi le
  obtain ⟨τ,et⟩ := extend_shift h (pad h hz.1 (by decide) (by decide))
  refine ⟨z,hz,τ,et,?_⟩
  intro b hb
  have eq : ∀ y, b y ≠ 0 → (σ ^ i) y = τ y := by
    intro y hy
    have rs : Run L (L.power A 4) g i := by
      intro k lo up
      obtain ⟨v,hv,q⟩ := r k lo (up.trans le)
      exact ⟨v,hv.1,q⟩
    exact Subtype.ext (L.unique (power_action h hg.1 ext p rs y (hb y hy))
      (et y (pad h (hb y hy) (by decide) (by decide))))
  funext x
  unfold delta
  by_cases a : b ((σ ^ i).symm x) = 0
  · by_cases c : b (τ.symm x) = 0
    · rw [a,c]
    have w := eq _ c
    rw [Equiv.apply_symm_apply] at w
    rw [(Equiv.symm_apply_eq _).mpr w.symm]
  have w := eq _ a
  rw [Equiv.apply_symm_apply] at w
  rw [(Equiv.eq_symm_apply _).mpr w.symm]
end BGT.Local.Paths

namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

/-- The first averaging estimate from §2, before taking square roots. -/
theorem weighted_smoothing (hK : 1 ≤ K.base) (h : L.Covered K A)
    {N : ℕ} (pos : 0 < N) (hg : g ∈ shifts L A K) (ext : Extends g σ) :
    let V := shifts L A K
    let w := price L V N
    let R := radius L A V w N.factorial
    let u := smooth L A V w N.factorial
    normSq (delta σ u) ≤ 4 * ((272*(unitCost K:ℝ))⁻¹)^2 * (2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card * ((w g : ℝ) / R)^2 := by
  let V := shifts L A K
  let w := price L V N
  let R := radius L A V w N.factorial
  let j := longest L V N g
  let f := cutoffWeight L A K N
  let u := smooth L A V w N.factorial
  let c := (w g : ℝ) / R
  let E := ((272*(unitCost K:ℝ))⁻¹)^2 * ((2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card)
  have hw : ∀ a ∈ V, 0 < w a := fun a ha => (price_spec L pos a ha).2.2
  have r := (longest_spec L V N g).2.1
  have hj : 0 < j := (price_spec L pos g hg).1
  have hs : Supported 7 f := weight_supp h pos
  have hu : Supported 8 u := smooth_support h (Nat.factorial_pos N) hw (fun _ hv => hv.1)
  have su : Supported 36 u := fun x p => pad h (hu x p) (by decide) (by decide)
  have sd : Supported 36 (delta σ u) := by
    intro x nz
    by_cases e : u x = 0
    · have p := hu (σ.symm x) (by intro z; exact nz (by simp [delta,e,z]))
      have t := ext _ (pad h p (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at t
      exact pad h (joined h hg.1 p (by decide) t) (by decide) (by decide)
    exact su x e
  have last : normSq (delta (σ ^ j) u) ≤ E := by
    obtain ⟨z,hz,τ,et,eq⟩ := delta_power h hg ext r hj le_rfl
    rw [eq u su]
    have nf : normSq f ≤ (2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card := by
      rw [← mul_one ((2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card),← show (1:ℝ)^2 = 1 by norm_num]
      apply norm_control h hK (i := 6) (by decide) (first_size K) σ (fun x nz => .inl (mem_filter.mpr ⟨mem_univ _,hs x nz⟩))
      intro x
      have a := weight_mem h (Nat.factorial_pos N) hw x.val
      exact (abs_of_nonneg a.1).le.trans a.2
    exact (smooth_bound h hz et (b := f) (fun x p => pad h (hs x p) (by decide) (by decide))).trans
      (mul_le_mul_of_nonneg_left nf (sq_nonneg _))
  have mix : ∀ i < j, normSq (delta (σ ^ i) (delta σ u)) ≤ E * c^2 := by
    intro i hi
    by_cases e : i = 0
    · subst i
      simp [normSq,delta,pull_end]
      unfold E
      positivity
    obtain ⟨z,hz,τ,et,eq⟩ := delta_power h hg ext r (show 0 < i by omega) hi.le
    rw [eq _ sd]
    have nf : normSq (delta σ f) ≤ (2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card * c^2 :=
      norm_control h hK (i := 6) (by decide) (first_size K) σ (delta_patch hs) (price_lipschitz h pos hg ext)
    unfold E
    rw [mul_assoc _ ((2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card)]
    exact (mixed_bound h hz et hg.1 ext hs).trans (mul_le_mul_of_nonneg_left nf (sq_nonneg _))
  have av := average_delta σ u j last mix
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (radius_pos h (Nat.factorial_pos N) hw)
  have rc : R ≤ N.factorial := least_le (.inl rfl)
  have pc : 1 ≤ (j:ℝ) * c := by
    unfold c
    rw [← mul_div_assoc,one_le_div hr,mul_comm]
    exact_mod_cast rc.trans_eq (price_spec L pos g hg).2.1.symm
  have pe : 0 ≤ E := by unfold E; positivity
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one pc 2) pe
  rw [one_pow,mul_one,mul_pow] at a
  change normSq (delta σ u) ≤ _ * c^2
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)^2 by positivity)
  refine av.trans ?_
  unfold E at *
  linarith only [a]
end BGT.Local.Paths

namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

/-- Simultaneous leakage bound linear in the normalized step price
after taking square roots. No estimate on the radius is assumed. -/
theorem priced_leakage (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have w := price L V N
    have R := radius L A V w N.factorial
    have u := smooth L A V w N.factorial
    have a := (6 * (param K:ℝ))⁻¹
    have P := projection (hermitian h u) (2*a)
    have Q := projection (hermitian h u) a
    ∀ g ∈ V, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
      OpSq ((1-Q)*shift σ*P) (1152/(272*(param K:ℝ))^2 * ((w g : ℝ) / R)^2) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  let u := smooth L A V w N.factorial
  let a := (6 * (param K:ℝ))⁻¹
  have hp : 0 < (param K:ℝ) := Nat.cast_pos.mpr (param_pos K)
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨_,_,hu,_,su⟩ := capped h N pos
  dsimp only
  intro g hg
  have gz := pad h hg.1 (n := 12) (by decide) (by decide)
  obtain ⟨σ,ext⟩ := extend_shift h gz
  refine ⟨σ,ext,op_of_mass ?_⟩
  have b := separated (hermitian h u) a (2*a) a ap.le
    (fun _ e => by rw [← two_mul]; exact e.le) (shift σ)
  have c := comm_bound h u hu (fun x z => pad h (su x z) (by decide) (by decide)) gz ext
  have e : (∑ i, (u i - u (σ i))^2) = normSq (delta σ u) := by
    unfold normSq
    rw [← Equiv.sum_comp σ (fun i => delta σ u i ^ 2)]
    exact sum_congr rfl fun i _ => by simp [delta,sub_sq_comm]
  rw [e] at c
  have sm := weighted_smoothing hK h pos hg ext
  have hn := card_pos h
  apply le_of_mul_le_mul_left _ (pow_pos ap 2)
  apply (b.trans c).trans
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sm
    (by positivity : 0 ≤ (A.card:ℝ)⁻¹)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  have bp : 0 < (branch K:ℝ) := Nat.cast_pos.mpr (branch_pos K)
  unfold a unitCost
  push_cast
  field_simp
  ring
end BGT.Local.Paths
end

/- Compression -/
noncomputable section
namespace BGT.Local.Paths
open Classical Matrix Finset Spectral
variable {ι : Type} [Fintype ι]

theorem norm_sub (x y : ι → ℝ) :
    normSq (x - y) ≤ 2 * normSq x + 2 * normSq y := by
  unfold normSq
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (x i + y i)]

theorem norm_delta (σ : Equiv.Perm ι) (x : ι → ℝ) :
    normSq (delta σ x) ≤ 4 * normSq x := by
  have e : normSq (fun i => x (σ.symm i)) = normSq x :=
    Equiv.sum_comp σ.symm (fun i => x i ^ 2)
  refine (norm_sub x (fun i => x (σ.symm i))).trans ?_
  rw [e]
  exact le_of_eq (by ring)

variable [DecidableEq ι]

theorem shift_apply (σ : Equiv.Perm ι) (x : ι → ℝ) (i : ι) :
    (shift σ *ᵥ x) i = x (σ.symm i) := by
  simp [shift,mulVec,dotProduct,← Equiv.symm_apply_eq]

theorem delta_apply (σ : Equiv.Perm ι) (x : ι → ℝ) :
    (1-shift σ) *ᵥ x = delta σ x := by
  rw [sub_mulVec,one_mulVec]
  funext i
  simp only [Pi.sub_apply,shift_apply,delta]

/-- Average on the projected range. The component outside the range
costs only the leakage of a single step. All bounds are squared. -/
theorem buffered_average (P Q : Matrix ι ι ℝ) (idem : Q * P = P)
    (σ : Equiv.Perm ι) (j : ℕ) {c l : ℝ} (small : c ≤ 1/8)
    (run : ∀ i ≤ j, OpSq ((1-shift (σ ^ i))*P) c)
    (outer : ∀ i ≤ j, OpSq ((1-shift (σ ^ i))*Q) c)
    (leak : OpSq ((1-Q)*shift σ*P) l) (x : ι → ℝ) :
    (j:ℝ)^2 * normSq (delta σ (P *ᵥ x)) ≤
      (4*c + 32*(j:ℝ)^2*l) * normSq x := by
  let d := delta σ (P *ᵥ x)
  let y := ((1-Q)*shift σ*P) *ᵥ x
  have eq : d = Q *ᵥ d - y := by
    have q : Q *ᵥ (P *ᵥ x) = P *ᵥ x := by rw [mulVec_mulVec,idem]
    unfold d y
    rw [← delta_apply,sub_mulVec,one_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      sub_mulVec,one_mulVec,mulVec_sub,q]
    funext i
    simp only [Pi.sub_apply]
    ring
  have power : ∀ i ≤ j, ∀ v, normSq (delta (σ ^ i) (Q *ᵥ v)) ≤ c * normSq v := by
    intro i hi v
    rw [← delta_apply,mulVec_mulVec]
    exact outer i hi v
  have mix : ∀ i < j, normSq (delta (σ ^ i) d) ≤ 2*c*normSq d + 8*l*normSq x := by
    intro i hi
    have r : delta (σ ^ i) d =
        delta (σ ^ i) (Q *ᵥ d) - delta (σ ^ i) y := by
      conv_lhs => rw [eq]
      funext a
      simp only [delta,Pi.sub_apply]
      ring
    rw [r]
    refine (norm_sub _ _).trans ?_
    have a := norm_delta (σ ^ i) y
    have b : normSq y ≤ l * normSq x := leak x
    linarith only [a,b,power i hi.le d]
  have last := run j le_rfl x
  rw [← mulVec_mulVec,delta_apply] at last
  have av := average_delta σ (P *ᵥ x) j last mix
  have bd := mul_le_mul_of_nonneg_right small
    (show 0 ≤ (j:ℝ)^2 * normSq d by unfold normSq; positivity)
  change (j:ℝ)^2 * normSq d ≤ _
  change (j:ℝ)^2 * normSq d ≤ _ at av
  linarith only [av,bd]

theorem compression_average (P : Matrix ι ι ℝ) (idem : P * P = P)
    (σ : Equiv.Perm ι) (j : ℕ) {c l : ℝ} (small : c ≤ 1/8)
    (run : ∀ i ≤ j, OpSq ((1-shift (σ ^ i))*P) c)
    (leak : OpSq ((1-P)*shift σ*P) l) (x : ι → ℝ) :
    (j:ℝ)^2 * normSq (delta σ (P *ᵥ x)) ≤
      (4*c + 32*(j:ℝ)^2*l) * normSq x :=
  buffered_average P P idem σ j small run run leak x

end BGT.Local.Paths
end

/- Bounds -/
noncomputable section
namespace BGT.Spectral
open Matrix Finset
variable {ι : Type} [Fintype ι]

theorem normSq_nonneg (x : ι → ℝ) : 0 ≤ normSq x := by unfold normSq; positivity

theorem OpSq.mono {M : Matrix ι ι ℝ} {a b : ℝ} (p : OpSq M a) (le : a ≤ b) :
    OpSq M b := fun x => (p x).trans (mul_le_mul_of_nonneg_right le (normSq_nonneg x))

theorem OpSq.mul {M N : Matrix ι ι ℝ} {a b : ℝ} (p : OpSq M a) (q : OpSq N b)
    (ha : 0 ≤ a) : OpSq (M * N) (a * b) := by
  intro x
  rw [← mulVec_mulVec,mul_assoc]
  exact (p _).trans (mul_le_mul_of_nonneg_left (q _) ha)

theorem normSq_add {x y : ι → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : normSq x ≤ a^2 * c) (hy : normSq y ≤ b^2 * c) :
    normSq (x + y) ≤ (a+b)^2 * c := by
  have cs : (∑ i, x i * y i)^2 ≤ (a*b*c)^2 := by
    refine (sum_mul_sq_le_sq_mul_sq univ x y).trans ?_
    exact (mul_le_mul hx hy (normSq_nonneg _) (by positivity)).trans_eq (by ring)
  have bd := le_of_sq_le_sq cs (by positivity)
  have e : normSq (x+y) = normSq x + normSq y + 2 * ∑ i, x i * y i := by
    simp only [normSq,← sum_add_distrib,mul_sum,Pi.add_apply]
    apply sum_congr rfl
    intros
    ring
  rw [e]
  linarith only [hx,hy,bd]

theorem OpSq.add {M N : Matrix ι ι ℝ} {a b : ℝ}
    (p : OpSq M (a^2)) (q : OpSq N (b^2)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    OpSq (M + N) ((a+b)^2) := by
  intro x
  rw [add_mulVec]
  exact normSq_add ha hb (normSq_nonneg _) (p _) (q _)

theorem normSq_diag {v : ι → ℝ} {a : ℝ} (bd : ∀ i, |v i| ≤ a) (x : ι → ℝ) :
    normSq (fun i => v i * x i) ≤ a^2 * normSq x := by
  unfold normSq
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_pow,← sq_abs (v i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (bd i) _) (sq_nonneg _)

variable [DecidableEq ι]

theorem normSq_unitary {U : Matrix ι ι ℝ} (h : star U * U = 1) (x : ι → ℝ) :
    normSq (U *ᵥ x) = normSq x := by
  have t : Uᵀ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using h
  have e : (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,t,one_mulVec]
  simpa only [normSq,dotProduct,sq] using e

theorem op_back (U : Matrix.unitaryGroup ι ℝ) {v : ι → ℝ} {a : ℝ}
    (bd : ∀ i, |v i| ≤ a) : OpSq (back U (diagonal v)) (a^2) := by
  intro x
  rw [back,← mulVec_mulVec,← mulVec_mulVec,normSq_unitary U.property.1]
  have e := normSq_diag bd (star (U : Matrix ι ι ℝ) *ᵥ x)
  rw [normSq_unitary (by rw [star_star]; exact U.property.2)] at e
  simpa only [normSq,mulVec_diagonal] using e

theorem projection_factor {T : Matrix ι ι ℝ} (h : T.IsHermitian) {t a : ℝ}
    (ha : 0 < a) (lo : a ≤ t) :
    ∃ B, projection h t = T * B ∧ OpSq B (a⁻¹ ^ 2) := by
  let v := h.eigenvalues
  let b := fun i => if t < |v i| then (v i)⁻¹ else 0
  refine ⟨back h.eigenvectorUnitary (diagonal b),?_,op_back _ ?_⟩
  · apply (Function.LeftInverse.injective (back_change h.eigenvectorUnitary))
    rw [projection,change_back,change_mul,diag_change h,change_back,diagonal_mul_diagonal]
    unfold cut
    congr 1
    funext i
    change (if t < |v i| then _ else _) = v i * b i
    by_cases e : t < |v i|
    · have nz := abs_pos.mp (ha.trans (lo.trans_lt e))
      simp [b,e,nz]
    simp [b,e]
  · intro i
    unfold b
    split
    · rename_i hi
      rw [abs_inv]
      exact inv_anti₀ ha (lo.trans hi.le)
    simp [ha.le]

theorem projection_residual {T : Matrix ι ι ℝ} (h : T.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    OpSq ((1-projection h t)*T) (t^2) := by
  let v := h.eigenvalues
  let b := fun i => if t < |v i| then 0 else v i
  have e : (1-projection h t)*T = back h.eigenvectorUnitary (diagonal b) := by
    apply (Function.LeftInverse.injective (back_change h.eigenvectorUnitary))
    rw [change_mul,change_sub,change_one,projection,change_back,change_back,diag_change h,
      sub_mul,one_mul,cut,diagonal_mul_diagonal,diagonal_sub]
    congr 1
    funext i
    simp only [b,v]
    split <;> simp
  rw [e]
  apply op_back
  intro i
  unfold b
  split
  · simpa using ht
  exact le_of_not_gt (by assumption)

end BGT.Spectral

namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem op_delta {P : Matrix ι ι ℝ} {σ : Equiv.Perm ι} {c : ℝ} :
    OpSq ((1-shift σ)*P) c ↔ ∀ x, normSq (delta σ (P *ᵥ x)) ≤ c * normSq x := by
  simp only [OpSq,← mulVec_mulVec,delta_apply]

theorem lift_displacement {T : Matrix ι ι ℝ} (h : T.IsHermitian) {t a c : ℝ}
    (ha : 0 < a) (lo : a ≤ t) (hc : 0 ≤ c)
    {σ : Equiv.Perm ι} (op : OpSq ((1-shift σ)*T) c) :
    OpSq ((1-shift σ)*projection h t) (c * (a⁻¹)^2) := by
  obtain ⟨B,e,b⟩ := projection_factor h ha lo
  rw [e,← Matrix.mul_assoc]
  exact op.mul b hc

theorem lower_displacement {T : Matrix ι ι ℝ} (h : T.IsHermitian) {t c d : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) (bd : OpSq T d)
    {σ : Equiv.Perm ι} (op : OpSq ((1-shift σ)*projection h t) c) :
    OpSq ((1-shift σ)*T) (2*c*d + 8*t^2) := by
  let P := projection h t
  intro x
  have e : (1-shift σ)*T = (1-shift σ)*P*T - (1-shift σ)*(-(1-P)*T) := by
    simp only [neg_mul,mul_neg,sub_neg_eq_add,← Matrix.mul_assoc,← add_mul,← mul_add,
      add_sub_cancel,mul_one]
  rw [e,sub_mulVec]
  refine (norm_sub _ _).trans ?_
  have a := (op.mul bd hc) x
  have b := (projection_residual h ht) x
  have r : normSq (((1-shift σ)*(-(1-P)*T)) *ᵥ x) ≤ 4 * (t^2 * normSq x) := by
    rw [← mulVec_mulVec,delta_apply]
    apply (norm_delta _ _).trans
    simp only [neg_mul,neg_mulVec,normSq,Pi.neg_apply,neg_sq]
    exact mul_le_mul_of_nonneg_left b (by norm_num)
  change normSq (((1-shift σ)*P*T) *ᵥ x) ≤ _ at a
  linarith only [r,a]

end BGT.Local.Paths
end

/- Displacement -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem delta_congr (σ τ : Equiv.Perm ι) (x : ι → ℝ)
    (eq : ∀ i, x i ≠ 0 → σ i = τ i) : delta σ x = delta τ x := by
  funext i
  unfold delta
  by_cases a : x (σ.symm i) = 0
  · by_cases c : x (τ.symm i) = 0
    · rw [a,c]
    have w := eq _ c
    rw [Equiv.apply_symm_apply] at w
    rw [(Equiv.symm_apply_eq _).mpr w.symm]
  have w := eq _ a
  rw [Equiv.apply_symm_apply] at w
  rw [(Equiv.eq_symm_apply _).mpr w.symm]

theorem delta_mul (σ τ : Equiv.Perm ι) (x : ι → ℝ) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p : normSq (delta σ x) ≤ a^2*c) (q : normSq (delta τ x) ≤ b^2*c) :
    normSq (delta (σ * τ) x) ≤ (a+b)^2*c := by
  have e : delta (σ * τ) x = delta σ x + fun i => delta τ x (σ.symm i) := by
    funext i
    change x i - x (τ.symm (σ.symm i)) = x i - x (σ.symm i) + (x (σ.symm i) - _)
    ring
  rw [e]
  apply normSq_add ha hb hc p
  exact (Equiv.sum_comp σ.symm (fun i => (delta τ x i)^2)).le.trans q

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable {u : Window L A → ℝ}

theorem weighted_apply (x : Window L A → ℝ) (i : Window L A) :
    (weighted u *ᵥ x) i = u i * (L.kernel A *ᵥ (fun j => u j * x j)) i := by
  simp [mulVec,dotProduct,weighted,mul_sum,mul_assoc]

theorem kernel_contract (h : L.Covered K A) : OpSq (L.kernel A) 1 := by
  intro x
  let S := fun i : Window L A => univ.filter (fun j : Window L A => L.Edge A i j)
  have hn := card_pos h
  have b (i : Window L A) :
      ((L.kernel A *ᵥ x) i)^2 ≤ ∑ j ∈ S i, (A.card:ℝ)⁻¹ * x j ^ 2 := by
    have e : (L.kernel A *ᵥ x) i = ∑ j ∈ S i, L.kernel A i j * x j := by
      exact (sum_subset (subset_univ (S i)) (by
        intro j _ hj
        have ne : ¬ L.Edge A i j := fun z => hj (mem_filter.mpr ⟨mem_univ _,z⟩)
        simp [kernel,ne])).symm
    rw [e,← mul_sum]
    apply (sum_mul_sq_le_sq_mul_sq (S i) _ _).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ (S i)) (by intros; positivity)).trans
    simpa [weighted] using row_energy h (fun _ => 1) (by intro; simp) i
  apply (sum_le_sum (s := univ) (fun i _ => b i)).trans
  unfold S
  simp only [sum_filter]
  rw [sum_comm,one_mul]
  apply sum_le_sum
  intro j _
  simp_rw [show ∀ i : Window L A, L.Edge A i j ↔ L.Edge A j i from fun i =>
    ⟨fun p => reverse_edge h (x := i) (y := j) p, fun p => reverse_edge h (x := j) (y := i) p⟩]
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (row_card j)) (by positivity : 0 ≤ (A.card:ℝ)⁻¹)).trans_eq (mul_inv_cancel₀ hn.ne'))

theorem weighted_contract (h : L.Covered K A) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    OpSq (weighted u) 1 := by
  intro x
  have d (v : Window L A → ℝ) : normSq (fun i => u i * v i) ≤ normSq v := by
    simpa using normSq_diag (v := u) (a := 1)
      (fun i => (abs_of_nonneg (hu i).1).le.trans (hu i).2) v
  let y := fun i => u i * x i
  rw [show weighted u *ᵥ x = fun i => u i * (L.kernel A *ᵥ y) i from funext (weighted_apply x)]
  exact (d _).trans ((kernel_contract h y).trans (mul_le_mul_of_nonneg_left (d x) zero_le_one))

theorem projection_support (h : L.Covered K A) {n : ℕ} (supp : Supported n u)
    {t : ℝ} (ht : 0 < t) (x : Window L A → ℝ) :
    Supported n (projection (hermitian h u) t *ᵥ x) := by
  obtain ⟨B,e,_⟩ := projection_factor (hermitian h u) ht le_rfl
  rw [e,← mulVec_mulVec]
  intro i hi
  apply supp
  intro z
  exact hi (by rw [weighted_apply,z,zero_mul])

/-- Differentiate the two outer weights and the averaging operator.
The change of the output weight uses the squared row bound of J. -/
theorem weighted_delta (h : L.Covered K A) {n : ℕ} (supp : Supported n u)
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (du : normSq (delta σ u) ≤ s * A.card)
    (dj : ∀ b : Window L A → ℝ, Supported n b →
      normSq (delta σ (L.kernel A *ᵥ b)) ≤ c * normSq b) :
    OpSq ((1-shift σ)*weighted u) (2*c + 2*s) := by
  rw [op_delta]
  intro x
  let b := fun i => u i * x i
  let y := L.kernel A *ᵥ b
  have ub : ∀ i, |u i| ≤ 1 := fun i => (abs_of_nonneg (hu i).1).le.trans (hu i).2
  have nb : normSq b ≤ normSq x := by simpa using normSq_diag ub x
  have sb : Supported n b := fun i nz => supp i (left_ne_zero_of_mul nz)
  have bd : normSq (fun i => u i * delta σ y i) ≤ c * normSq b :=
    (show normSq (fun i => u i * delta σ y i) ≤ normSq (delta σ y) by
      simpa using normSq_diag ub (delta σ y)).trans (dj b sb)
  have row (i : Window L A) : y i ^ 2 ≤ (A.card:ℝ)⁻¹ * normSq b := by
    refine (sum_mul_sq_le_sq_mul_sq univ (L.kernel A i) b).trans ?_
    apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
    simpa [weighted] using row_energy h (fun _ => 1) (by intro; simp) i
  have err : normSq (fun i => -(delta σ u i) * y (σ.symm i)) ≤ s * normSq b := by
    calc
      _ ≤ normSq (delta σ u) * ((A.card:ℝ)⁻¹ * normSq b) := by
        unfold normSq
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        rw [mul_pow,neg_sq]
        exact mul_le_mul_of_nonneg_left (row _) (sq_nonneg _)
      _ ≤ (s * A.card) * ((A.card:ℝ)⁻¹ * normSq b) :=
        mul_le_mul_of_nonneg_right du (mul_nonneg (by positivity) (normSq_nonneg _))
      _ = _ := by have := card_pos h; field_simp
  have e : delta σ (weighted u *ᵥ x) =
      (fun i => u i * delta σ y i) - (fun i => -(delta σ u i) * y (σ.symm i)) := by
    funext i
    simp only [delta,weighted_apply,Pi.sub_apply,y,b]
    ring
  rw [e]
  refine (norm_sub _ _).trans ?_
  linarith only [bd,err,mul_le_mul_of_nonneg_left nb hc,mul_le_mul_of_nonneg_left nb hs]

variable {P : Matrix (Window L A) (Window L A) ℝ}

theorem displacement_mul (h : L.Covered K A)
    (supp : ∀ x, Supported 36 (P *ᵥ x)) {v w : G} (hg : g ∈ L.power A 12)
    {τ π : Equiv.Perm (Window L A)} (ev : Extends v σ) (eg : Extends g τ)
    (ew : Extends w π) (m : L.mul v g w) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : OpSq ((1-shift σ)*P) (a^2)) (q : OpSq ((1-shift τ)*P) (b^2)) :
    OpSq ((1-shift π)*P) ((a+b)^2) := by
  rw [op_delta]
  intro x
  have eq : delta π (P *ᵥ x) = delta (σ*τ) (P *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := supp x i nz
    have hi' := pad h hi (n := 60) (by decide) (by decide)
    have t := eg i hi'
    exact Subtype.ext (L.assoc m t (ew i hi') (ev (τ i) (pad h (joined h hg hi (by decide) t) (by decide) (by decide))))
  rw [eq]
  exact delta_mul _ _ _ ha hb (normSq_nonneg _) (op_delta.mp p _) (op_delta.mp q _)

/-- The path can have arbitrarily many steps. Only the proper prefixes
need to lie inside A⁴, and the final displacement is independent of
the permutation extension at the endpoint. -/
theorem walk_displacement (h : L.Covered K A)
    (supp : ∀ x, Supported 36 (P *ᵥ x)) {V : Set G} {w : G → ℕ} {cap : ℕ}
    (pos : ∀ v ∈ V, 0 < w v) {a : ℝ} (ha : 0 ≤ a)
    (step : ∀ v ∈ V, ∃ τ : Equiv.Perm (Window L A), Extends v τ ∧
      OpSq ((1-shift τ)*P) ((a * w v)^2))
    {n : ℕ} (path : L.Walk A V w L.e g n) (le : n ≤ radius L A V w cap)
    (ext : Extends g σ) : OpSq ((1-shift σ)*P) ((a*n)^2) := by
  induction path generalizing σ with
  | nil =>
    rw [op_delta]
    intro x
    have e : delta σ (P *ᵥ x) = delta 1 (P *ᵥ x) :=
      delta_congr _ _ _ fun i nz => Subtype.ext
        (L.unique (ext i (pad h (supp x i nz) (by decide) (by decide))) (L.left _))
    rw [e]
    simp [normSq,delta,pull_end]
  | @step x y v n prev hv m _ ih =>
    have pv := pos v hv
    have hx := pad h (safe (cap := cap) prev (by omega)) (n := 12) (by decide) (by decide)
    obtain ⟨τ,et⟩ := extend_shift h hx
    obtain ⟨π,ep,p⟩ := step v hv
    rw [Nat.cast_add,mul_add,add_comm]
    exact displacement_mul h supp hx ep et ext m (by positivity) (by positivity)
      p (ih (by omega) et)

end BGT.Local.Paths
end

/- Coeff -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {ι : Type} [Fintype ι]

theorem normalized_dot {v w : ι → ℝ} {a b x y : ℝ} (na : 0 ≤ a) (nb : 0 ≤ b)
    (nx : 0 ≤ x) (ny : 0 ≤ y) (p : normSq v ≤ a^2*x) (q : normSq w ≤ b^2*y) :
    |(v ⬝ᵥ w) / ((x+y)/2)| ≤ a*b := by
  by_cases z : (x+y)/2 = 0
  · rw [z,div_zero,abs_zero]; positivity
  have pos : 0 < (x+y)/2 := lt_of_le_of_ne (by positivity) (Ne.symm z)
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  calc
    _ ≤ normSq v * normSq w := sum_mul_sq_le_sq_mul_sq univ _ _
    _ ≤ a^2*x * (b^2*y) := mul_le_mul p q (normSq_nonneg _) (by positivity)
    _ = (a*b)^2 * (x*y) := by ring
    _ ≤ _ := by
      rw [mul_pow (a*b)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x-y)]) (sq_nonneg _)

theorem delta_dot (σ : Equiv.Perm ι) (x : ι → ℝ) :
    normSq (delta σ x) = 2 * (x ⬝ᵥ delta σ x) := by
  have e := Equiv.sum_comp σ.symm (fun i => x i ^ 2)
  calc
    _ = 2 * (x ⬝ᵥ delta σ x) + ((∑ i, x (σ.symm i)^2) - ∑ i, x i ^ 2) := by
      simp only [normSq,dotProduct,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold delta
      ring
    _ = _ := by rw [e,sub_self,add_zero]

variable [DecidableEq ι]

theorem adjoint_shift (σ : Equiv.Perm ι) (v w : ι → ℝ) :
    v ⬝ᵥ (shift σ *ᵥ w) = (shift σ.symm *ᵥ v) ⬝ᵥ w := by
  unfold dotProduct
  rw [← Equiv.sum_comp σ (fun i => v i * (shift σ *ᵥ w) i)]
  simp [shift_apply]

theorem delta_adjoint_norm (σ : Equiv.Perm ι) (v : ι → ℝ) :
    normSq (v - shift σ.symm *ᵥ v) = normSq (delta σ v) := by
  unfold normSq
  rw [← Equiv.sum_comp σ (fun i => delta σ v i ^ 2)]
  apply sum_congr rfl
  intro i _
  simp [shift_apply,delta,sub_sq_comm]

theorem shift_agree {σ τ : Equiv.Perm ι} {v : ι → ℝ} (eq : ∀ i, v i ≠ 0 → σ i = τ i) :
    shift σ *ᵥ v = shift τ *ᵥ v := by
  have e := delta_congr σ τ v eq
  rw [← delta_apply,← delta_apply,sub_mulVec,sub_mulVec] at e
  exact sub_right_inj.mp e

theorem shift_compose (σ τ : Equiv.Perm ι) (v : ι → ℝ) :
    shift σ *ᵥ shift τ *ᵥ v = shift (σ*τ) *ᵥ v := by
  funext i
  simp only [shift_apply]
  rfl

end BGT.Local.Paths
end

/- Cells -/
noncomputable section
namespace BGT.Spectral
open Matrix Finset Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The full product of the sixteen squared reciprocal thresholds. -/
def precision (k d : ℕ) := k^240 * d^32

def cellCount (w k d : ℕ) :=
  let l := 16*w*d^2
  (2*w*(precision k d*l)+1)^(l*l)

def retained {J : Matrix ι ι ℝ} (h : J.IsHermitian) (D : ℕ) :=
  univ.filter (fun i => (D:ℝ)⁻¹ < |h.eigenvalues i|)

theorem retained_card {J : Matrix ι ι ℝ} (h : J.IsHermitian)
    {H D : ℕ} (bound : mass J ≤ (H:ℝ)) (hd : 0 < D) :
    (retained h D).card ≤ H*D^2 := by
  let S := retained h D
  have b : (S.card:ℝ) * ((D:ℝ)⁻¹)^2 ≤ H := by
    calc
      _ = ∑ _ ∈ S, ((D:ℝ)⁻¹)^2 := by simp
      _ ≤ ∑ i ∈ S, h.eigenvalues i ^ 2 := by
        apply sum_le_sum
        intro i hi
        rw [← sq_abs (h.eigenvalues i)]
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2.le _
      _ ≤ ∑ i, h.eigenvalues i ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ _ := (spectral_mass h).le.trans bound
  field_simp at b
  rw [mul_comm H]
  exact_mod_cast b

omit [DecidableEq ι] in
theorem entry_bound {M : Matrix ι ι ℝ} {H : ℕ} (hh : 0 < H)
    (bound : mass M ≤ (H:ℝ)) (i j : ι) : |M i j| ≤ H := by
  have b : M i j ^ 2 ≤ H := by
    refine le_trans (single_le_sum (f := fun k => M i k ^ 2) (by intros; positivity)
      (mem_univ j)) ?_
    exact (single_le_sum (f := fun k => ∑ l, M k l ^ 2) (by intros; positivity)
      (mem_univ i)).trans bound
  have one : (1:ℝ) ≤ H := by exact_mod_cast hh
  exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith) (by positivity)

def bin (H m : ℕ) (x : ℝ) (hx : |x| ≤ H) : Fin (2*H*m+1) :=
  ⟨⌊(x+H)*m⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hx).2]) (by positivity)))⟩

theorem bin_dist {H m : ℕ} (hm : 0 < m) {x y : ℝ} {hx : |x| ≤ H} {hy : |y| ≤ H}
    (eq : bin H m x hx = bin H m y hy) : |x-y| ≤ (m:ℝ)⁻¹ := by
  have e : ⌊(x+H)*m⌋₊ = ⌊(y+H)*m⌋₊ := congrArg Fin.val eq
  have p := Nat.floor_le (mul_nonneg (show 0 ≤ x+H by linarith [(abs_le.mp hx).1])
    (Nat.cast_nonneg m))
  have q := Nat.floor_le (mul_nonneg (show 0 ≤ y+H by linarith [(abs_le.mp hy).1])
    (Nat.cast_nonneg m))
  have a := Nat.lt_floor_add_one ((x+H)*m)
  have b := Nat.lt_floor_add_one ((y+H)*m)
  rw [e] at p a
  rw [← one_div,le_div_iff₀ (by positivity),← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
    ← abs_mul,abs_le]
  constructor <;> linarith

/-- The nonzero eigenspaces of a Gram matrix give the two bases in
which the translated operators will be compared. -/
def active {J : Matrix ι ι ℝ} (h : J.IsHermitian) :=
  univ.filter (fun i => 0 < |h.eigenvalues i|)

theorem active_card {J : Matrix ι ι ℝ} (h : J.IsHermitian) :
    (active h).card ≤ J.rank := by
  have e : (active h).card = (diagonal h.eigenvalues).rank := by
    rw [rank_diagonal]
    simp [active,abs_pos,Fintype.card_subtype]
  rw [e,← diag_change h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem projection_rank {J : Matrix ι ι ℝ} (h : J.IsHermitian) (D : ℕ) :
    (projection h (D:ℝ)⁻¹).rank ≤ (retained h D).card := by
  apply (rank_mul_le_left _ _).trans
  apply (rank_mul_le_right _ _).trans
  rw [cut,rank_diagonal]
  simp [retained,Fintype.card_subtype]

omit [DecidableEq ι] in
theorem rank_sum (A B : Matrix ι ι ℝ) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [mulVecLin_add]
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩

theorem gram_right (N : Matrix ι ι ℝ) {J : Matrix ι ι ℝ} (h : J.IsHermitian) (e : Nᴴ*N = J) :
    N * (1 - projection h 0) = 0 := by
  subst J
  have e : (Nᴴ*N)*(1-projection h 0) = 0 := by
    apply Function.LeftInverse.injective (back_change h.eigenvectorUnitary)
    rw [change_mul,change_sub,change_one,projection,change_back,diag_change h,
      mul_sub,mul_one,cut,diagonal_mul_diagonal]
    have w : (fun i => h.eigenvalues i * (if 0 < |h.eigenvalues i| then 1 else 0)) =
        h.eigenvalues := by
      funext i
      by_cases z : h.eigenvalues i = 0
      · rw [z, zero_mul]
      · simp only [abs_pos, ne_eq, z, not_false_eq_true, ↓reduceIte, mul_one]
    rw [w,sub_self]
    simp [change]
  rw [← conjTranspose_mul_self_eq_zero,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Nᴴ,e,
    Matrix.mul_zero]

theorem gram_left (N : Matrix ι ι ℝ) :
    (1 - projection (isHermitian_mul_conjTranspose_self N) 0)*N = 0 := by
  have e := gram_right Nᴴ (isHermitian_mul_conjTranspose_self N) (by rw [conjTranspose_conjTranspose])
  have u := congrArg star e
  rw [StarMul.star_mul,star_sub,star_one,(projection_laws _ _).2,star_zero,
    Matrix.star_eq_conjTranspose,conjTranspose_conjTranspose] at u
  exact u

def changeLR (U V : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :=
  star (U : Matrix ι ι ℝ) * M * (V : Matrix ι ι ℝ)

theorem mass_changeLR (U V : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    mass (changeLR U V M) = mass M := by
  rw [mass_trace, mass_trace]
  unfold changeLR
  rw [StarMul.star_mul,← Matrix.mul_assoc, Matrix.mul_assoc _ (V : Matrix ι ι ℝ),
    V.property.2,Matrix.mul_one,StarMul.star_mul,star_star,← Matrix.mul_assoc,
    trace_mul_cycle,← Matrix.mul_assoc,U.property.2,one_mul]

theorem compressed_dist {J K M N : Matrix ι ι ℝ} (h : J.IsHermitian) (g : K.IsHermitian)
    {l D : ℕ} (hl : 0 < l) (hd : 0 < D) (sl : (active h).card ≤ l) (rl : (active g).card ≤ l)
    (close : ∀ i ∈ active h, ∀ j ∈ active g,
      |changeLR h.eigenvectorUnitary g.eigenvectorUnitary M i j -
        changeLR h.eigenvectorUnitary g.eigenvectorUnitary N i j| ≤ ((D:ℝ)*l)⁻¹) :
    let P := projection h 0
    let Q := projection g 0
    OpSq (P*M*Q - P*N*Q) (((D:ℝ)⁻¹)^2) := by
  let S := active h
  let R := active g
  let U := h.eigenvectorUnitary
  let V := g.eigenvectorUnitary
  let T := cut h.eigenvalues 0
  let W := cut g.eigenvalues 0
  let B := T*changeLR U V M*W - T*changeLR U V N*W
  have point (i j : ι) : B i j ^ 2 ≤
      if i ∈ S then if j ∈ R then (((D:ℝ)*l)⁻¹)^2 else 0 else 0 := by
    simp only [B,T,W,cut,Matrix.sub_apply,mul_diagonal,diagonal_mul]
    by_cases hi : i ∈ S
    · have a := (mem_filter.mp hi).2
      by_cases hj : j ∈ R
      · have b := (mem_filter.mp hj).2
        simp only [a,b,hi,hj,ite_true,one_mul,mul_one]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (close i hi j hj) _
      have b : ¬ 0 < |g.eigenvalues j| := fun z => hj (mem_filter.mpr ⟨mem_univ _,z⟩)
      simp [hi,hj,b]
    have a : ¬ 0 < |h.eigenvalues i| := fun z => hi (mem_filter.mpr ⟨mem_univ _,z⟩)
    simp [hi,a]
  dsimp only
  apply op_of_mass
  rw [← mass_changeLR U V]
  have e (Z : Matrix ι ι ℝ) :
      changeLR U V (projection h 0 * Z * projection g 0) = T * changeLR U V Z * W := by
    change changeLR U V (back U T * Z * back V W) = _
    simp only [changeLR,back,← Matrix.mul_assoc,U.property.1,Matrix.one_mul]
    rw [Matrix.mul_assoc _ (star (V : Matrix ι ι ℝ)),V.property.1,Matrix.mul_one]
  rw [show ∀ X Y, changeLR U V (X-Y) = changeLR U V X - changeLR U V Y from
    fun _ _ => by simp [changeLR,mul_sub,sub_mul],e,e]
  change mass B ≤ _
  calc
    _ ≤ _ := sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => point i j))
    _ = (S.card:ℝ)*((R.card:ℝ)*(((D:ℝ)*l)⁻¹)^2) := by
      simp only [sum_ite_irrel,sum_const_zero]
      simp only [← sum_filter,filter_mem_eq_inter,
        univ_inter,sum_const,nsmul_eq_mul]
    _ ≤ (l:ℝ)*(l*(((D:ℝ)*l)⁻¹)^2) := by
      gcongr
    _ = _ := by
      field_simp

variable {α : Type}

theorem large_fiber {β : Type} [Fintype β] [DecidableEq β] (A : Finset α)
    (ha : A.Nonempty) (f : α → β) :
    ∃ F ⊆ A, A.card ≤ Fintype.card β * F.card ∧ ∀ s ∈ F, ∀ t ∈ F, f s = f t := by
  let B := fun i => A.filter (fun a => f a = i)
  obtain ⟨x,hx⟩ := ha
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset β) (fun j => (B j).card)
    ⟨f x,mem_univ _⟩
  refine ⟨B i,filter_subset _ _,?_,fun _ hs _ ht =>
    (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm⟩
  have e : ∑ j, (B j).card = A.card := by
    simpa [B] using sum_card_fiberwise_eq_card_filter A univ f
  simpa only [e,sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := univ) (f := fun j => (B j).card) (g := fun _ => (B i).card) hi

/-- The left and right bases come from the column and row spaces of a
single low-rank approximation. Both dimensions are at most its rank. -/
theorem spectral_cell {w k d : ℕ} (hw : 0 < w) (hk : 0 < k) (hd : 0 < d)
    (N : Matrix ι ι ℝ) (rank : N.rank ≤ 16*w*d^2)
    (A : Finset α) (ha : A.Nonempty) (M : α → Matrix ι ι ℝ)
    (energy : ∀ s, mass (M s) ≤ (w:ℝ)) :
    let P := projection (isHermitian_mul_conjTranspose_self N) 0
    let Q := projection (isHermitian_conjTranspose_mul_self N) 0
    ∃ F ⊆ A, A.card ≤ cellCount w k d * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, OpSq (P*M s*Q - P*M t*Q) (((precision k d:ℝ)⁻¹)^2) := by
  have h := isHermitian_mul_conjTranspose_self N
  have g := isHermitian_conjTranspose_mul_self N
  let S := active h
  let R := active g
  let l := 16*w*d^2
  let m := precision k d * l
  let B := fun s => changeLR h.eigenvectorUnitary g.eigenvectorUnitary (M s)
  have bd (s : α) : mass (B s) ≤ (w:ℝ) := (mass_changeLR _ _ _).le.trans (energy s)
  let color := fun s (i : ↥S) (j : ↥R) => bin w m (B s i j)
    (entry_bound hw (bd s) i j)
  obtain ⟨F,sub,size,eq⟩ := large_fiber A ha color
  have sl : S.card ≤ l := (active_card h).trans ((rank_mul_le_left _ _).trans rank)
  have rl : R.card ≤ l := (active_card g).trans ((rank_mul_le_right _ _).trans rank)
  refine ⟨F,sub,size.trans (Nat.mul_le_mul_right _ ?_),?_⟩
  · rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,← pow_mul]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul rl sl)
  intro s hs t ht
  have hl : 0 < l := by unfold l; positivity
  have pd : 0 < precision k d := by unfold precision; positivity
  apply compressed_dist h g hl pd sl rl
  intro i hi j hj
  have e := congrFun (congrFun (eq s hs t ht) ⟨i,hi⟩) ⟨j,hj⟩
  have hm : 0 < m := Nat.mul_pos pd hl
  simpa only [m,Nat.cast_mul] using bin_dist hm e

end BGT.Spectral
end

/- Stages -/
/-! Approximate 32 right steps on inputs supported in the 26th power.
Stage i takes two steps on the (28 + 2i)-th power. The spectral threshold
increases by a factor b at each stage, offsetting the increase in mass. -/

noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {ι : Type} [Fintype ι]

variable [DecidableEq ι]

theorem projection_contract {J : Matrix ι ι ℝ} (h : J.IsHermitian) (t : ℝ) :
    OpSq (projection h t) (1^2) := by
  apply op_back
  intro i
  split <;> simp

theorem projection_commutes {J : Matrix ι ι ℝ} (h : J.IsHermitian) (t : ℝ) :
    J * (1-projection h t) = (1-projection h t) * J := by
  apply (Function.LeftInverse.injective (back_change h.eigenvectorUnitary))
  simp only [projection,change_mul,change_sub,change_back,diag_change h,
    cut,mul_sub,sub_mul,mul_one,one_mul,diagonal_mul_diagonal,mul_comm]

theorem power_residual {J : Matrix ι ι ℝ} (h : J.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) : OpSq ((1-projection h t)*J^(n+1)) ((t^(n+1))^2) := by
  let P := projection h t
  have comm := projection_commutes h t
  induction n with
  | zero => simpa using projection_residual h ht
  | succ n ih =>
    have e : (1-P)*J*((1-P)*J^(n+1)) = (1-P)*J^(n+1+1) := by
      have idem : (1-P)*(1-P) = 1-P := by
        rw [mul_sub,mul_one,sub_mul,one_mul,show P*P=P from (projection_laws h t).1,
          sub_self,sub_zero]
      rw [← Matrix.mul_assoc,Matrix.mul_assoc (1-P) J,comm,← Matrix.mul_assoc,idem,
        Matrix.mul_assoc,← pow_succ']
    rw [← e,pow_succ' t (n+1),mul_pow]
    exact (projection_residual h ht).mul ih (sq_nonneg _)

theorem complement_contract {J : Matrix ι ι ℝ} (h : J.IsHermitian) (t : ℝ) :
    OpSq (1-projection h t) (1^2) := by
  have e : 1 - projection h t = back h.eigenvectorUnitary
      (diagonal (fun i => (1:ℝ) - if t < |h.eigenvalues i| then 1 else 0)) := by
    apply Function.LeftInverse.injective (back_change h.eigenvectorUnitary)
    rw [change_sub,change_one,projection,change_back,change_back,cut,← diagonal_one,
      diagonal_sub]
  rw [e]
  apply op_back
  intro i
  split <;> simp

omit [DecidableEq ι] in
theorem mass_left {J : Matrix ι ι ℝ} (b : OpSq J 1) (M : Matrix ι ι ℝ) :
    mass (J*M) ≤ mass M := by
  unfold mass
  rw [sum_comm,sum_comm (f := fun i j => M i j ^ 2)]
  apply sum_le_sum
  intro j _
  have hb := b (fun i => M i j)
  rw [one_mul] at hb
  exact hb

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Covered K A)
include h

theorem kernel_commute_wide (ext : Extends g σ)
    (x : Window L A → ℝ) (supp : Supported 59 x) :
    shift σ *ᵥ L.kernel A *ᵥ x = L.kernel A *ᵥ shift σ *ᵥ x := by
  funext i
  rw [shift_apply]
  change ∑ j, L.kernel A (σ.symm i) j * x j = ∑ j, L.kernel A i j * (shift σ *ᵥ x) j
  rw [← Equiv.sum_comp σ (fun j => L.kernel A i j * (shift σ *ᵥ x) j)]
  apply sum_congr rfl
  intro j _
  rw [shift_apply,Equiv.symm_apply_apply]
  by_cases z : x j = 0
  · simp [z]
  have hj := supp j z
  have sj := ext j (pad h hj (by decide) (by decide))
  have same : L.Edge A (σ.symm i) j ↔ L.Edge A i (σ j) := by
    constructor
    · intro e
      obtain ⟨a,ha,q⟩ := reverse_edge h (x := σ.symm i) (y := j) e
      have u := ext _ (pad h (joined h hj (letter ha h) (by decide) q) (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at u
      obtain ⟨v,_,r⟩ := join h (σ j).property (letter ha h) (by decide)
      exact reverse_edge h (x := σ j) (y := i) ⟨a,ha,L.assoc sj q r u ▸ r⟩
    · intro e
      obtain ⟨a,ha,q⟩ := reverse_edge h (x := i) (y := σ j) e
      obtain ⟨v,hv,r⟩ := join h hj (letter ha h) (by decide)
      let y : Window L A := ⟨v,pad h hv (by decide) (by decide)⟩
      have u := ext y (pad h hv (by decide) (by decide))
      have eq : σ.symm i = y := (Equiv.symm_apply_eq _).mpr (Subtype.ext (L.assoc sj r q u))
      rw [eq]
      exact reverse_edge h (x := j) (y := y) ⟨a,ha,r⟩
  simp only [kernel,of_apply,same]

theorem kernel_supported {n : ℕ} (hn : n+1 ≤ 200)
    {b : Window L A → ℝ} (sb : Supported n b) : Supported (n+1) (L.kernel A *ᵥ b) := by
  intro i nz
  by_contra bad
  apply nz
  unfold mulVec dotProduct
  apply sum_eq_zero
  intro j _
  by_cases z : b j = 0
  · simp [z]
  have no : ¬ L.Edge A i j := by
    intro e
    obtain ⟨a,ha,q⟩ := reverse_edge h (x := i) (y := j) e
    exact bad (joined h (sb j z) (letter ha h) hn q)
  simp [kernel,no]

theorem power_supported {n m : ℕ} (hm : n+m ≤ 200)
    {x : Window L A → ℝ} (sx : Supported n x) : Supported (n+m) (L.kernel A ^ m *ᵥ x) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ',← mulVec_mulVec,← Nat.add_assoc]
    exact kernel_supported h (by omega) (ih (by omega))

theorem power_commute (ext : Extends g σ) {n m : ℕ} (hm : n+m ≤ 60)
    {x : Window L A → ℝ} (sx : Supported n x) :
    shift σ *ᵥ L.kernel A ^ m *ᵥ x = L.kernel A ^ m *ᵥ shift σ *ᵥ x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',← mulVec_mulVec,← mulVec_mulVec,
      ← ih (by omega)]
    exact kernel_commute_wide h ext _ fun i nz =>
      pad h (power_supported h (m := m) (by omega) sx i nz) (by omega) (by decide)

omit h in
def mask (L : Local G) (A : Finset G) (a : ℕ) (x : Window L A) : ℝ :=
  if x.val ∈ L.power A a then 1 else 0

theorem masked_power {n m a : ℕ} (ha : a ≤ 200) (hm : n+m ≤ a)
    {x : Window L A → ℝ} (sx : Supported n x) :
    weighted (mask L A a) ^ m *ᵥ x = L.kernel A ^ m *ᵥ x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',pow_succ' (L.kernel A),← mulVec_mulVec,← mulVec_mulVec,ih (by omega)]
    let y := L.kernel A ^ m *ᵥ x
    have sy := power_supported h (m := m) (by omega) sx
    have e : (fun i => mask L A a i * y i) = y := by
      funext i
      by_cases z : y i = 0
      · simp [z]
      simp [mask,pad h (sy i z) (n := a) (by omega) ha]
    funext i
    change (weighted (mask L A a) *ᵥ y) i = (L.kernel A *ᵥ y) i
    rw [weighted_apply,e]
    by_cases z : (L.kernel A *ᵥ y) i = 0
    · simp [z]
    simp [mask,pad h (kernel_supported h (by omega) sy i z) (n := a) (by omega) ha]

omit h [Fintype (Window L A)] in
theorem mask_mem (a : ℕ) (i : Window L A) : mask L A a i ∈ Set.Icc (0:ℝ) 1 := by
  unfold mask
  split <;> simp

omit h in
def stages (L : Local G) (A : Finset G) [Fintype (Window L A)] :
    ℕ → Matrix (Window L A) (Window L A) ℝ
  | 0 => 1
  | i+1 => weighted (mask L A (27+2*i+1)) ^ 2 * stages L A i

theorem stages_exact {n : ℕ} (le : n ≤ 16) {x : Window L A → ℝ} (sx : Supported 26 x) :
    stages L A n *ᵥ x = L.kernel A ^ (2*n) *ᵥ x := by
  induction n with
  | zero => simp [stages]
  | succ n ih =>
    rw [stages,← mulVec_mulVec,ih (by omega),
      masked_power h (by omega) (by omega) (power_supported h (m := 2*n) (by omega) sx),
      mulVec_mulVec,← pow_add,show 2 + 2*n = 2*(n+1) by omega]

def stageMass (K : Budget) := param K^6 * branch K^51

omit h [Fintype (Window L A)] in
theorem stageMass_pos (K : Budget) : 0 < stageMass K :=
  Nat.mul_pos (pow_pos (param_pos K) _) (pow_pos (branch_pos K) _)

theorem stages_mass (hK : 1 ≤ K.base) (n : ℕ) :
    mass (stages L A (n+1)) ≤ ((stageMass K:ℕ):ℝ) := by
  induction n with
  | zero =>
    rw [stages,stages,Matrix.mul_one,sq]
    apply (mass_left (weighted_contract h (mask_mem _)) _).trans
    have le : multiplier (param K) (branch K) (27+2*0) ≤ stageMass K :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (branch_pos K) (by decide : 21 ≤ 51))
    apply le_trans _ (Nat.cast_le.mpr le)
    apply patch_energy h hK (by decide) _ (mask_mem _)
    intro i nz
    exact of_not_not fun e => nz (by simp [mask,e])
  | succ n ih =>
    rw [stages,sq,Matrix.mul_assoc]
    exact (mass_left (weighted_contract h (mask_mem _)) _).trans
      ((mass_left (weighted_contract h (mask_mem _)) _).trans ih)

/-- Product of the first n squared reciprocal thresholds, for n ≤ 16. -/
def stagePrecision (k d n : ℕ) := k^(n*(31-n)) * d^(2*n)

omit h [Fintype (Window L A)] in
theorem stagePrecision_step (k d i : ℕ) (le : i < 16) :
    stagePrecision k d (i+1) = (k^(15-i)*d)^2 * stagePrecision k d i := by
  have e : (i+1)*(31-(i+1)) = (15-i)*2+i*(31-i) := by
    have e₁ : i+(31-i) = 31 := by omega
    have e₂ : i+(31-(i+1)) = 30 := by omega
    nlinarith [congrArg (fun z : ℕ => i*z) e₁,congrArg (fun z : ℕ => i*z) e₂,
      show i+(15-i) = 15 by omega]
  rw [stagePrecision,stagePrecision,e,pow_add,show 2*(i+1) = 2 + 2*i by omega,pow_add,
    pow_mul,mul_pow]
  ring

/-- At each pair of right steps, only the previously unapproximated
part needs a new low-rank correction. The errors therefore multiply. -/
theorem stages_rank (hK : 1 ≤ K.base) {d : ℕ} (pd : 0 < d) {n : ℕ} (le : n ≤ 16) :
    ∃ N : Matrix (Window L A) (Window L A) ℝ, N.rank ≤ n * stageMass K * d^2 ∧
      OpSq (stages L A n - N) (((stagePrecision (branch K) d n:ℝ)⁻¹)^2) := by
  induction n with
  | zero =>
    refine ⟨0,by simp,?_⟩
    intro x
    simp [stages,stagePrecision]
  | succ i ih =>
    obtain ⟨N,r,a⟩ := ih (by omega)
    let k := branch K
    let D := k^(15-i)*d
    let u := mask L A (27+2*i+1)
    let J := weighted u
    have g := hermitian h u
    let P := projection g (D:ℝ)⁻¹
    let B := stages L A i
    have pk : 0 < k := branch_pos K
    have dp : 0 < D := by unfold D; positivity
    have m : mass J ≤ (multiplier (param K) k (27+2*i):ℝ) := by
      apply patch_energy h hK (by omega) _ (mask_mem _)
      intro x nz
      exact of_not_not fun e => nz (by simp [mask,e])
    have b : P.rank ≤ stageMass K*d^2 := by
      apply ((projection_rank g D).trans (retained_card g m dp)).trans
      unfold D
      have me : multiplier (param K) k (27+2*i) = param K^6 * k^(21+2*i) := by
        unfold multiplier
        split_ifs <;> first | omega | rw [show 27+2*i-6=21+2*i by omega]
      rw [me,mul_pow,← pow_mul,← mul_assoc,mul_assoc (param K^6),← pow_add,
        show 21+2*i+(15-i)*2=51 by omega]
      exact le_rfl
    refine ⟨J^2*N + P*J^2*(B-N),?_,?_⟩
    · apply (rank_sum _ _).trans
      apply (Nat.add_le_add ((rank_mul_le_right _ _).trans r)
        ((rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans b))).trans
      rw [Nat.succ_mul,add_mul]
    have e : stages L A (i+1) - (J^2*N + P*J^2*(B-N)) = (1-P)*J^2*(B-N) := by
      change J^2*B - _ = _
      rw [sub_mul,one_mul,sub_mul,Matrix.mul_sub (J^2),sub_add_eq_sub_sub]
    rw [e,stagePrecision_step _ _ _ le,Nat.cast_mul,Nat.cast_pow,mul_inv,← inv_pow,mul_pow]
    exact (power_residual g (by positivity : 0 ≤ (D:ℝ)⁻¹) 1).mul a (sq_nonneg _)

end BGT.Local.Paths
end

/- Costs -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical

def scale (K : Budget) := (131072*(unitCost K:ℝ))⁻¹

def testLength (K : Budget) := 32*H K*(cutoffD K)^3*spread K*(131072*unitCost K)

theorem testLength_pos (K : Budget) : 0 < testLength K := by
  have := H_pos K
  have := cutoffD_pos K
  have := spread_pos K
  have := unit_pos K
  unfold testLength
  positivity

theorem scale_pos (K : Budget) : 0 < scale K := by
  have := unit_pos K
  unfold scale
  positivity

theorem test_cost (K : Budget) {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ 2*(cutoffD K:ℝ)⁻¹) :
    2*(200*scale K)^2*1 + 8*t^2 ≤ ((272*(unitCost K:ℝ))⁻¹)^2 := by
  have hp := unit_pos K
  calc
    _ ≤ 2*(200*scale K)^2*1 + 8*(2*(cutoffD K:ℝ)⁻¹)^2 := by gcongr
    _ ≤ _ := by
      unfold scale cutoffD
      push_cast
      field_simp
      norm_num

theorem run_small (K : Budget) : (100*scale K)^2 ≤ 1/8 := by
  have hp : 1 ≤ (unitCost K:ℝ) := by exact_mod_cast unit_pos K
  unfold scale
  field_simp
  nlinarith

theorem sharp_cost (K : Budget) {j : ℝ} (hj : 0 < j) :
    4*(1/8) + 32*j^2*((4*(H K:ℝ)*(cutoffD K:ℝ)^3)^2*((spread K:ℝ)^2*(j⁻¹)^2)) ≤
      j^2*(((testLength K:ℝ)/j)*scale K)^2 := by
  have hp := unit_pos K
  have high : 1 ≤ (H K:ℝ)^2*(cutoffD K:ℝ)^6*(spread K:ℝ)^2 := by
    have a : 1 ≤ (H K:ℝ) := by exact_mod_cast H_pos K
    have b : 1 ≤ (cutoffD K:ℝ) := by exact_mod_cast cutoffD_pos K
    have c : 1 ≤ (spread K:ℝ) := by exact_mod_cast spread_pos K
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a) (one_le_pow₀ b)) (one_le_pow₀ c)
  unfold testLength scale
  push_cast
  field_simp
  linarith only [high]

theorem dense_cost (K : Budget) :
    (2*((8*(cutoffD K:ℝ))⁻¹)^2 + 2*((spread K:ℝ)^2*((extra K:ℝ)⁻¹)^2))*
      (((cutoffD K:ℝ)⁻¹)⁻¹)^2 ≤ 1/8 := by
  have hp := cutoffD_pos K
  have sp := spread_pos K
  rw [inv_inv,extra]
  push_cast
  field_simp
  norm_num

def demand (K : Budget) (n : ℕ) :=
  5 * (extra K * (testLength K * n)) * (16*cutoffD K)^32

theorem resolution_exists (K : Budget) (n : ℕ) : ∃ d : ℕ, 0 < d ∧ demand K n ≤ precision (branch K) d :=
  ⟨demand K n + 1, Nat.succ_pos _,(Nat.le_succ _).trans
    ((le_self_pow₀ (Nat.succ_pos _) (by decide : 32 ≠ 0)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (branch_pos K) 240)))⟩

/-- Only the 32nd root of the demand enters the rank estimate. -/
def resolution (K : Budget) (n : ℕ) := Nat.find (resolution_exists K n)

theorem resolution_spec (K : Budget) (n : ℕ) :
    0 < resolution K n ∧ demand K n ≤ precision (branch K) (resolution K n) :=
  Nat.find_spec (resolution_exists K n)

theorem resolution_cost (K : Budget) (n : ℕ) :
    ((extra K * (testLength K * n) : ℕ):ℝ) * (5*(precision (branch K) (resolution K n):ℝ)⁻¹)
      ≤ ((16*(cutoffD K:ℝ))⁻¹)^32 := by
  have hp := branch_pos K
  have cp := cutoffD_pos K
  have hd : 0 < (resolution K n:ℝ) := Nat.cast_pos.mpr (resolution_spec K n).1
  have pd : 0 < (precision (branch K) (resolution K n):ℝ) := by
    unfold precision
    push_cast
    positivity
  rw [inv_pow,← mul_assoc,mul_comm _ (5:ℝ),← div_eq_mul_inv,
    div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact_mod_cast (resolution_spec K n).2

def coverCount (K : Budget) (n : ℕ) := cellCount (stageMass K) (branch K) (resolution K n)

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

/-- The output of the second spectral cut. The same length function is
used for the power tests and for cells at every finer scale. -/
structure Tests (L : Local G) (A : Finset G) (K : Budget) where
  q : G → ℝ
  nonneg : ∀ g, 0 ≤ q g
  zero : q L.e = 0
  inv : ∀ {g}, g ∈ L.power A 12 → q (L.inv g) = q g
  add : ∀ {x y z}, x ∈ L.power A 12 → y ∈ L.power A 12 → L.mul x y z → q z ≤ q x + q y
  detect : ∀ {g}, g ∈ L.power A 12 → q g ≤ 200 → g ∈ L.power A 4
  sharp : ∀ {g j}, 0 < j → Run L {x | x ∈ L.power A 4 ∧ q x ≤ 100} g j →
    q g ≤ (testLength K:ℝ)/j
  dense : ∀ n : ℕ, 0 < n → ∃ F ⊆ A, A.card ≤ coverCount K n * F.card ∧
    ∀ s ∈ F, ∀ t ∈ F, ∀ g, L.mul s (L.inv t) g → q g ≤ (n:ℝ)⁻¹

end BGT.Local.Paths
end

/- Gauge -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]
variable {g : G} {σ : Equiv.Perm (Window L A)}

def rates (P : Matrix (Window L A) (Window L A) ℝ) (g : G) : Set ℝ :=
  {b | b = 0 ∨ ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
    ∃ x, b = normSq (delta σ (P *ᵥ x)) / normSq x}

def gauge (P : Matrix (Window L A) (Window L A) ℝ) (g : G) : ℝ :=
  Real.sqrt (sSup (rates P g))

variable {P : Matrix (Window L A) (Window L A) ℝ}
theorem gauge_nonneg (P : Matrix (Window L A) (Window L A) ℝ) (g : G) :
    0 ≤ gauge P g := Real.sqrt_nonneg _

theorem gauge_le {a : ℝ} (ha : 0 ≤ a)
    (b : ∀ τ : Equiv.Perm (Window L A), Extends g τ → OpSq ((1-shift τ)*P) (a^2)) :
    gauge P g ≤ a := by
  refine Real.sqrt_le_iff.mpr ⟨ha,csSup_le ⟨0,Or.inl rfl⟩ ?_⟩
  rintro _ (rfl | ⟨τ,ext,x,rfl⟩)
  · exact sq_nonneg _
  rcases (normSq_nonneg x).eq_or_lt with z|p
  · rw [← z,div_zero]; exact sq_nonneg _
  exact (div_le_iff₀ p).mpr (op_delta.mp (b τ ext) x)

theorem gauge_bound (ext : Extends g σ) :
    OpSq ((1-shift σ)*P) ((gauge P g)^2) := by
  have bound : BddAbove (rates P g) := by
    refine ⟨4*mass P,?_⟩
    rintro _ (rfl | ⟨τ,_,x,rfl⟩)
    · unfold mass; positivity
    rcases (normSq_nonneg x).eq_or_lt with z|p
    · rw [← z,div_zero]; unfold mass; positivity
    rw [div_le_iff₀ p,mul_assoc]
    exact (norm_delta τ _).trans (mul_le_mul_of_nonneg_left (op_of_mass le_rfl x) (by norm_num))
  rw [op_delta,gauge,Real.sq_sqrt (le_csSup bound (show 0 ∈ rates P g from .inl rfl))]
  intro x
  rcases (normSq_nonneg x).eq_or_lt with z|p
  · rw [← z,mul_zero]
    have b := op_of_mass (M := P) le_rfl x
    rw [← z,mul_zero] at b
    exact (norm_delta σ _).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) b)
  exact (div_le_iff₀ p).mp (le_csSup bound (.inr ⟨σ,ext,x,rfl⟩))

theorem gauge_op (ext : Extends g σ) {a : ℝ} (b : gauge P g ≤ a) :
    OpSq ((1-shift σ)*P) (a^2) :=
  (gauge_bound ext).mono (pow_le_pow_left₀ (gauge_nonneg _ _) b _)

variable (h : L.Covered K A) (supp : ∀ x, Supported 36 (P *ᵥ x))
include h supp

theorem gauge_of_op (ext : Extends g σ) {a : ℝ} (ha : 0 ≤ a)
    (op : OpSq ((1-shift σ)*P) (a^2)) : gauge P g ≤ a := by
  apply gauge_le ha
  intro τ et
  rw [op_delta]
  intro x
  have e : delta τ (P *ᵥ x) = delta σ (P *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := pad h (supp x i nz) (n := 60) (by decide) (by decide)
    exact Subtype.ext (L.unique (et i hi) (ext i hi))
  rw [e]
  exact op_delta.mp op x

theorem gauge_zero : gauge P L.e = 0 := by
  refine le_antisymm (gauge_of_op h supp (σ := 1) (fun _ _ => L.left _) le_rfl ?_)
    (gauge_nonneg _ _)
  rw [op_delta]
  intro x
  simp [normSq,delta,pull_end]

theorem gauge_add {x y z : G} (hx : x ∈ L.power A 12) (hy : y ∈ L.power A 12)
    (m : L.mul x y z) : gauge P z ≤ gauge P x + gauge P y := by
  obtain ⟨π,ep⟩ := extend_shift h hx
  obtain ⟨τ,et⟩ := extend_shift h hy
  have a := gauge_nonneg P x
  have b := gauge_nonneg P y
  exact gauge_le (add_nonneg a b) fun _ ez =>
    displacement_mul h supp hy ep et ez m a b (gauge_bound ep) (gauge_bound et)

theorem gauge_inv_le (hg : g ∈ L.power A 12) : gauge P (L.inv g) ≤ gauge P g := by
  obtain ⟨τ,et⟩ := extend_shift h hg
  apply gauge_le (gauge_nonneg P g)
  intro π ep
  rw [op_delta]
  intro x
  have eq : delta π (P *ᵥ x) = delta τ.symm (P *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := supp x i nz
    have q := ep _ (pad h hi (by decide) (by decide))
    have s := et _ (pad h (joined h (inverse_power h hg (by decide)) hi (by decide) q) (by decide) (by decide))
    exact (Equiv.eq_symm_apply _).mpr (Subtype.ext (L.assoc (L.rightInv g) q (L.left _) s).symm)
  rw [eq]
  refine le_trans (le_of_eq ?_) (op_delta.mp (gauge_bound et) x)
  unfold normSq
  rw [← Equiv.sum_comp τ (fun i => (delta τ (P *ᵥ x) i)^2)]
  apply sum_congr rfl
  intro i _
  simp [delta,sub_sq_comm]

theorem gauge_inv (hg : g ∈ L.power A 12) : gauge P (L.inv g) = gauge P g := by
  have e := gauge_inv_le h supp (inverse_power h hg (by decide))
  rw [inverse_of_left (L.rightInv g)] at e
  exact le_antisymm (gauge_inv_le h supp hg) e

end BGT.Local.Paths
end

/- Detection -/
noncomputable section
namespace BGT.Local
open Matrix Finset Classical Spectral
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
variable (h : L.Covered K A)
include h

/-- If translated A² intersects A², cancel on the 200-fold window. -/
theorem overlap {x y g : G} (hx : x ∈ L.power A 2) (hy : y ∈ L.power A 2)
    (m : L.mul g x y) : g ∈ L.power A 4 := by
  obtain ⟨b,hb,t⟩ := join h hy (inverse_power h hx (by decide)) (by decide)
  rwa [← L.assoc m (L.rightInv x) t (L.right g)]

variable [Fintype (Window L A)] (u : Window L A → ℝ)
  (one : ∀ x : Window L A, x.val ∈ L.power A 2 → u x = 1)

include one in
theorem row_full (x : Window L A) (hx : x.val ∈ A) :
    ∑ y, weighted u x y = 1 := by
  have hx2 := pad h (letter hx h) (n := 2) (by decide) (by decide)
  rw [← Paths.smooth_one (V := ∅) (w := fun _ => 1) (cap := 1) h x hx2]
  unfold Paths.smooth mulVec dotProduct
  apply sum_congr rfl
  intro y _
  simp only [weighted,of_apply,one x hx2,one_mul]
  by_cases e : L.Edge A x y
  · obtain ⟨a,ha,m⟩ := e
    have hy := joined h (letter hx h) (letter ha h) (by decide) m
    rw [one y (pad h hy (by decide) (by decide)),
        Paths.weight_one h (pad h hy (by decide) (by decide))]
  · simp [kernel,e]

omit h in
def indicator (L : Local G) (A : Finset G) (x : Window L A) : ℝ :=
  if x.val ∈ A then 1 else 0

theorem test_support {x : Window L A} (nonzero : (weighted u *ᵥ L.indicator A) x ≠ 0) :
    x.val ∈ L.power A 2 := by
  by_contra bad
  apply nonzero
  unfold mulVec dotProduct
  apply sum_eq_zero
  intro y _
  by_cases hy : y.val ∈ A
  · have no : ¬ L.Edge A x y := by
      intro e
      obtain ⟨a,ha,m⟩ := reverse_edge h (x := x) (y := y) e
      exact bad (joined h (letter hy h) (letter ha h) (by decide) m)
    simp [weighted,kernel,no]
  · simp [indicator,hy]

theorem test_mass :
    ∑ x : Window L A, L.indicator A x = (A.card:ℝ) := by
  let S := univ.filter fun x : Window L A => x.val ∈ A
  have e : S.image Subtype.val = A := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      exact mem_image.mpr ⟨⟨x,pad h (letter hx h) (by decide) (by decide)⟩,
        mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have card : S.card = A.card := by
    have t := congrArg Finset.card e
    rwa [card_image_of_injective _ Subtype.val_injective] at t
  unfold indicator
  rw [← sum_filter,sum_const,nsmul_eq_mul,card,mul_one]

include one in
theorem output_mass :
    ∑ x, (weighted u *ᵥ L.indicator A) x = (A.card:ℝ) := by
  rw [← test_mass h]
  unfold mulVec dotProduct
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases hy : y.val ∈ A
  · have eq : ∀ x, weighted u x y = weighted u y x := by
      intro x
      have e := congrArg (fun M : Matrix (Window L A) (Window L A) ℝ => M y x)
        (hermitian h u).eq
      simpa using e
    simp_rw [eq]
    rw [← sum_mul,row_full h u one y hy,one_mul]
  · simp [indicator,hy]

include one in
theorem test_lower (hK : 1 ≤ K.base) :
    (A.card:ℝ) ≤ (param K:ℝ) * normSq (weighted u *ᵥ L.indicator A) := by
  let f := weighted u *ᵥ L.indicator A
  let B := patch L A 1
  have cs := sum_mul_sq_le_sq_mul_sq B (fun _ : Window L A => (1:ℝ)) f
  have mass : ∑ i ∈ B, f i = (A.card:ℝ) := by
    refine (sum_subset (subset_univ B) ?_).trans (output_mass h u one)
    intro i _ hi
    exact Classical.byContradiction fun e => hi (mem_filter.mpr ⟨mem_univ _,test_support h u e⟩)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,mass] at cs
  have b : (B.card:ℝ) ≤ (param K:ℝ) * A.card := by
    simpa [B,multiplier] using patch_size h hK (i := 1) (by decide)
  have c := cs.trans (mul_le_mul b
    (sum_le_sum_of_subset_of_nonneg (f := fun i => f i ^ 2)
      (subset_univ B) (by intros; positivity)) (by positivity) (by positivity))
  apply le_of_mul_le_mul_left _ (card_pos h)
  change (A.card:ℝ)*A.card ≤ (A.card:ℝ)*((param K:ℝ)*(∑ i, f i ^ 2))
  exact (pow_two _).ge.trans (c.trans_eq (by ring))

end BGT.Local

namespace BGT.Local
open Matrix Finset Classical Spectral
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
variable [Fintype (Window L A)]

/-- The first detection step. A displacement with squared operator
norm strictly below 1/k forces membership in A⁴. -/
theorem detect (hK : 1 ≤ K.base) (h : L.Covered K A)
    (u : Window L A → ℝ) (one : ∀ x : Window L A, x.val ∈ L.power A 2 → u x = 1)
    {g : G} {σ : Equiv.Perm (Window L A)} (ext : Extends g σ) {c : ℝ}
    (small : (param K:ℝ)*c < 1) (op : OpSq ((1-shift σ)*weighted u) c) :
    g ∈ L.power A 4 := by
  by_contra bad
  let a := L.indicator A
  let f := weighted u *ᵥ a
  have disjoint : ∀ x, f x ≠ 0 → f (σ x) = 0 := by
    intro x hx
    by_contra hy
    have hx' := test_support h u hx
    exact bad (overlap h hx' (test_support h u hy) (ext x (pad h hx' (by decide) (by decide))))
  have lb : normSq f ≤ normSq ((1-shift σ) *ᵥ f) := by
    unfold normSq
    rw [← Equiv.sum_comp σ (fun i => ((1-shift σ) *ᵥ f) i ^ 2)]
    apply sum_le_sum
    intro i _
    by_cases hi : f i = 0
    · rw [hi]; simp [sq_nonneg]
    have e : (shift σ *ᵥ f) (σ i) = f i := by simp [shift,mulVec,dotProduct]
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, disjoint i hi, e]
    simp
  have norm : normSq a = (A.card:ℝ) := by
    rw [← test_mass h]
    exact sum_congr rfl (fun i _ => by simp [a,indicator])
  have r := op a
  rw [← Matrix.mulVec_mulVec,norm] at r
  have lo := (test_lower h u one hK).trans
    (mul_le_mul_of_nonneg_left (lb.trans r) (Nat.cast_nonneg _))
  rw [← mul_assoc] at lo
  exact (not_lt_of_ge lo) (mul_lt_of_lt_one_left (card_pos h) small)
end BGT.Local

namespace BGT.Local.Paths
open Spectral Classical
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

/-- Any strict saving forces a *specific* large-displacement endpoint
in A¹². The displacement lower bound applies to every allowed extension. -/
theorem exit_obstruction (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have w := price L V N
    have R := radius L A V w N.factorial
    have u := smooth L A V w N.factorial
    R = N.factorial ∨
      ∃ g ∈ L.power A 12, L.Walk A V w L.e g R ∧ g ∉ L.power A 4 ∧
        (∃ σ : Equiv.Perm (Window L A), Extends g σ) ∧
        ∀ σ : Equiv.Perm (Window L A), Extends g σ →
          ∀ c : ℝ, OpSq ((1-shift σ)*weighted u) c → 1 ≤ (param K:ℝ)*c := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  obtain ⟨_,choice,_,one,_⟩ := capped h N pos
  rcases choice with full | ⟨g,p,bad⟩
  · exact .inl full
  have hg : g ∈ L.power A 12 := by
    have ends : ∀ x n, L.Walk A V w L.e x n → n = radius L A V w N.factorial →
        x ∈ L.power A 12 := by
      intro x n path eq
      cases path with
      | nil => exact identity_mem h 12 (by decide) (by decide)
      | @step a b v k prev hv m _ =>
        have pv : 0 < w v := (price_spec L pos v hv).2.2
        have short := safe (cap := N.factorial) prev (by omega)
        exact pad h (joined h (show v ∈ L.power A 4 from hv.1) short (by decide) m) (by decide) (by decide)
    exact ends _ _ p rfl
  refine .inr ⟨g,hg,p,bad,extend_shift h hg,?_⟩
  intro σ ext c op
  exact le_of_not_gt fun lt => bad (pad h (detect hK h _ one ext lt op) (by decide) (by decide))
end BGT.Local.Paths
end

/- Exit -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical

private theorem coarse_cost (K : Budget) :
    (2*((272*(unitCost K:ℝ))⁻¹)^2 +
      2*(((272*(unitCost K:ℝ))⁻¹)^2*(2*(param K:ℝ)^4*(branch K:ℝ)^2)))*
      (((6*(param K:ℝ))⁻¹)⁻¹)^2 ≤ 216/(272*(param K:ℝ))^2 := by
  have p := param_big K
  have b : 1 ≤ (branch K:ℝ) := by exact_mod_cast branch_pos K
  have a : 1 ≤ (param K:ℝ)^4 * (branch K:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ b)
  rw [inv_inv,unitCost]
  push_cast
  field_simp
  linarith

private theorem fine_cost {k j a : ℝ} (big : 2 ≤ k) (p : 1 ≤ j*a) :
    4*(216/(272*k)^2) + 32*j^2*(1152/(272*k)^2*a^2) ≤ j^2*((0.73/k)*a)^2 := by
  have hp : 0 < k := by linarith
  have one := pow_le_pow_left₀ zero_le_one p 2
  rw [one_pow,mul_pow] at one
  field_simp
  linarith

private theorem detect_cost {k t : ℝ} (big : 2 ≤ k) (ht : 0 ≤ t) (hi : t ≤ 2*(6*k)⁻¹) :
    k * (2*(0.73/k)^2*1 + 8*t^2) < 1 := by
  have hp : 0 < k := by linarith
  calc
    _ ≤ k * (2*(0.73/k)^2*1 + 8*(2*(6*k)⁻¹)^2) := by gcongr
    _ < 1 := by field_simp; linarith

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (hK : 1 ≤ K.base) (h : L.Covered K A)

include hK h in
theorem uniform_displacement {N : ℕ} (pos : 0 < N) (hg : g ∈ shifts L A K)
    (ext : Extends g σ) {t : ℝ} (lo : (6*(param K:ℝ))⁻¹ ≤ t) :
    let V := shifts L A K
    let u := smooth L A V (price L V N) N.factorial
    OpSq ((1-shift σ)*projection (hermitian h u) t) (216/(272*(param K:ℝ))^2) := by
  let V := shifts L A K
  let w := price L V N
  let f := cutoffWeight L A K N
  let u := smooth L A V w N.factorial
  let ε := (272*(unitCost K:ℝ))⁻¹
  have hw : ∀ a ∈ V, 0 < w a := fun a ha => (price_spec L pos a ha).2.2
  have hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1 := smooth_mem h (Nat.factorial_pos N) hw
  have su : Supported 11 u := fun x nz => pad h
    (smooth_support h (Nat.factorial_pos N) hw (fun _ hv => hv.1) x nz) (by decide) (by decide)
  have nf : normSq f ≤ (2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card := by
    rw [← mul_one ((2*(param K:ℝ)^4*(branch K:ℝ)^2) * A.card),← show (1:ℝ)^2 = 1 by norm_num]
    apply norm_control h hK (i := 6) (by decide) (first_size K) σ (fun x nz => .inl
      (mem_filter.mpr ⟨mem_univ _,weight_supp h pos x nz⟩))
    intro x
    have a := weight_mem h (Nat.factorial_pos N) hw x.val
    exact (abs_of_nonneg a.1).le.trans a.2
  have du : normSq (delta σ u) ≤ (ε^2 * (2*(param K:ℝ)^4*(branch K:ℝ)^2)) * A.card := by
    have hs : Supported 11 f := fun x p => pad h (weight_supp h pos x p) (by decide) (by decide)
    rw [mul_assoc]
    exact (smooth_bound h hg ext hs).trans (mul_le_mul_of_nonneg_left nf (sq_nonneg _))
  have op := weighted_delta h su hu (sq_nonneg ε) (by positivity) du
    (fun _ sb => smooth_bound h hg ext sb)
  have hp : 0 < (param K:ℝ) := Nat.cast_pos.mpr (param_pos K)
  exact (lift_displacement (hermitian h u) (by positivity) lo (by positivity) op).mono
    (coarse_cost K)

include h in
theorem run_displacement {P : Matrix (Window L A) (Window L A) ℝ}
    (supp : ∀ x, Supported 36 (P *ᵥ x)) {j : ℕ} (hg : g ∈ shifts L A K)
    (ext : Extends g σ) (r : Run L (shifts L A K) g j)
    {c : ℝ} (hc : 0 ≤ c)
    (bd : ∀ z ∈ shifts L A K, ∀ τ : Equiv.Perm (Window L A), Extends z τ →
      OpSq ((1-shift τ)*P) c) :
    ∀ i ≤ j, OpSq ((1-shift (σ^i))*P) c := by
  intro i hi
  rw [op_delta]
  intro x
  by_cases e : i = 0
  · subst i
    simp [normSq,delta,pull_end]
    positivity
  obtain ⟨z,hz,τ,et,eq⟩ := delta_power h hg ext r (show 0 < i by omega) hi
  rw [eq _ (supp x)]
  exact op_delta.mp (bd z hz τ et) x

omit [Fintype (Window L A)] in
/-- Each shift costs at most 0.73/k times its price divided by R.
This is simultaneous for the same spectral projection. -/
theorem priced_displacement (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have w := price L V N
    have R := radius L A V w N.factorial
    have u := smooth L A V w N.factorial
    ∃ t : ℝ, (6*(param K:ℝ))⁻¹ ≤ t ∧ t ≤ 2*(6*(param K:ℝ))⁻¹ ∧
      have P := projection (hermitian h u) t
      (∀ x, Supported 36 (P *ᵥ x)) ∧
      ∀ v ∈ V, ∃ σ : Equiv.Perm (Window L A), Extends v σ ∧
        OpSq ((1-shift σ)*P) (((0.73/(param K:ℝ)) / R * w v)^2) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  let R := radius L A V w N.factorial
  let u := smooth L A V w N.factorial
  have hw : ∀ v ∈ V, 0 < w v := fun v hv => (price_spec L pos v hv).2.2
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (radius_pos h (Nat.factorial_pos N) hw)
  have big := param_big K
  have hp : 0 < (param K:ℝ) := by linarith
  have leak := priced_leakage hK h N pos
  let a := (6*(param K:ℝ))⁻¹
  have ap : 0 < a := by unfold a; positivity
  let t := 2*a
  have lo : a ≤ t := by unfold t; linarith
  let Q := projection (hermitian h u) a
  let P := projection (hermitian h u) t
  have su : Supported 36 u := fun x nz => pad h
    (smooth_support h (Nat.factorial_pos N) hw (fun _ hv => hv.1) x nz) (by decide) (by decide)
  have supp : ∀ x, Supported 36 (P *ᵥ x) :=
    projection_support h su (lt_of_lt_of_le (by positivity) lo)
  refine ⟨t,lo,le_rfl,supp,?_⟩
  intro v hv
  obtain ⟨σ,ext,bd⟩ := leak v hv
  refine ⟨σ,ext,op_delta.mpr ?_⟩
  intro x
  let j := longest L V N v
  have hj : 0 < j := (price_spec L pos v hv).1
  have pc : 1 ≤ (j:ℝ) * ((w v:ℝ)/R) := by
    rw [← mul_div_assoc,one_le_div hr,mul_comm]
    have rc : R ≤ N.factorial := least_le (.inl rfl)
    exact_mod_cast rc.trans_eq (price_spec L pos v hv).2.1.symm
  have run := run_displacement h supp hv ext (longest_spec L V N v).2.1
    (by positivity : 0 ≤ 216/(272*(param K:ℝ))^2) (fun _ hz _ ez => uniform_displacement hK h pos hz ez lo)
  have outer := run_displacement h (projection_support h su ap) hv ext
    (longest_spec L V N v).2.1 (by positivity : 0 ≤ 216/(272*(param K:ℝ))^2)
    (fun _ hz _ ez => uniform_displacement hK h pos hz ez le_rfl)
  have small : 216/(272*(param K:ℝ))^2 ≤ 1/8 := by
    field_simp
    nlinarith
  have nest : Q*P = P := by
    apply Function.LeftInverse.injective (back_change (hermitian h u).eigenvectorUnitary)
    unfold Q P
    rw [change_mul,projection,projection,change_back,change_back,cut,cut,diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases b : t < |(hermitian h u).eigenvalues i|
    · simp [b,lo.trans_lt b]
    simp [b]
  have av := buffered_average P Q nest σ j small run outer bd x
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)^2 by positivity)
  refine av.trans ?_
  rw [← mul_assoc ((j:ℝ)^2),div_mul_eq_mul_div (0.73/_), mul_div_assoc (0.73/_)]
  exact mul_le_mul_of_nonneg_right (fine_cost big pc) (normSq_nonneg x)

omit [Fintype (Window L A)] in
/-- The normalized exit radius is one, for every positive finite cap. -/
theorem radius_eq (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    radius L A V (price L V N) N.factorial = N.factorial := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  let R := radius L A V w N.factorial
  let u := smooth L A V w N.factorial
  rcases exit_obstruction hK h N pos with full | ⟨g,_,path,_,⟨σ,ext⟩,ob⟩
  · exact full
  obtain ⟨t,lo,hi,supp,step⟩ := priced_displacement hK h N pos
  have hw : ∀ v ∈ V, 0 < w v := fun v hv => (price_spec L pos v hv).2.2
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (radius_pos h (Nat.factorial_pos N) hw)
  have disp := walk_displacement h supp hw (by positivity) step path
    (cap := N.factorial) le_rfl ext
  rw [div_mul_cancel₀ _ hr.ne'] at disp
  have hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1 := smooth_mem h (Nat.factorial_pos N) hw
  have bound := weighted_contract h hu
  have ht := le_trans (by positivity : 0 ≤ (6*(param K:ℝ))⁻¹) lo
  have d := lower_displacement (hermitian h u) ht (sq_nonneg _) bound disp
  exact False.elim ((not_lt_of_ge (ob σ ext _ d)) (detect_cost (param_big K) ht hi))

end BGT.Local.Paths
end

/- Plateau -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical Filter
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

def reaches (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (N : ℕ) (x : G) (n : ℕ) : Prop :=
  let V := shifts L A K
  ∃ a ∈ L.power A 20, ∃ z, L.Walk A V (price L V N) L.e z n ∧ L.mul z a x

def level (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (N : ℕ) (x : G) := least N.factorial (reaches L A K N x)

def hill (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (N : ℕ) (x : G) : ℝ := 1 - (level L A K N x:ℝ) / N.factorial

def plateauWeight (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (x : G) := limsup (fun n : ℕ => hill L A K (n+1) x) atTop

def broad (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (x : Window L A) := plateauWeight L A K x.val

theorem hill_mem (N : ℕ) (x : G) : hill L A K N x ∈ Set.Icc (0:ℝ) 1 := by
  have b : level L A K N x ≤ N.factorial := least_le (.inl rfl)
  have p := Nat.factorial_pos N
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr b)),
    sub_le_self _ (by positivity)⟩

theorem plateau_mem (x : G) : plateauWeight L A K x ∈ Set.Icc (0:ℝ) 1 := by
  have z := Eventually.of_forall (f := atTop) fun n => (hill_mem (L := L) (A := A)
    (K := K) (n+1) x).1
  have o := Eventually.of_forall (f := atTop) fun n => (hill_mem (L := L) (A := A)
    (K := K) (n+1) x).2
  exact ⟨le_limsup_of_le (isBoundedUnder_of_eventually_le o)
    (fun b hb => (z.and hb).exists.elim fun _ e => e.1.trans e.2),
    limsup_le_of_le (isBoundedUnder_of_eventually_ge z).isCoboundedUnder_le o⟩

variable (h : L.Covered K A)
include h

theorem broad_one (x : Window L A) (hx : x.val ∈ L.power A 20) : broad L A K x = 1 := by
  have z (N : ℕ) : level L A K N x.val = 0 := Nat.eq_zero_of_le_zero
    (least_le (.inr ⟨x.val,hx,L.e,.nil (identity_mem h 24 (by decide) (by decide)),L.left _⟩))
  simp [broad,plateauWeight,hill,z,limsup_const]

variable (hK : 1 ≤ K.base)
include hK

theorem cheap_level {x : G} {N : ℕ} (pos : 0 < N) (lt : level L A K N x < N.factorial) :
    ∃ a ∈ L.power A 20, ∃ z ∈ L.power A 4,
      L.Walk A (shifts L A K) (price L (shifts L A K) N) L.e z (level L A K N x) ∧
      L.mul z a x := by
  have eq : radius L A (shifts L A K) (price L (shifts L A K) N) N.factorial =
      N.factorial := by
    have e := radius_eq hK h N pos
    dsimp only at e
    convert e using 1
    congr 3 <;> apply Subsingleton.elim
  obtain ⟨a,ha,z,p,m⟩ := (least_spec _ (reaches L A K N x)).resolve_left lt.ne
  exact ⟨a,ha,z,safe p (cap := N.factorial) (by rw [eq]; exact lt),p,m⟩

theorem broad_support : Supported 24 (broad L A K) := by
  intro i nz
  by_contra bad
  have z (n : ℕ) : hill L A K (n+1) i.val = 0 := by
    have e : level L A K (n+1) i.val = (n+1).factorial := by
      apply le_antisymm (least_le (.inl rfl))
      by_contra! lt
      obtain ⟨_,ha,_,hz,_,m⟩ := cheap_level h hK (Nat.succ_pos n) lt
      exact bad (joined h hz ha (by decide) m)
    have p := Nat.factorial_pos (n+1)
    rw [hill,e,div_self (by positivity),sub_self]
  apply nz
  unfold broad plateauWeight
  simp only [z,limsup_const]

theorem hill_edge {x y : G} (hg : g ∈ shifts L A K) (m : L.mul g x y)
    {j N : ℕ} (pos : 0 < j) (run : Run L (shifts L A K) g j) (le : j ≤ N) :
    hill L A K N x - hill L A K N y ≤ (j:ℝ)⁻¹ := by
  let V := shifts L A K
  let w := price L V N
  have hd : level L A K N y ≤ level L A K N x + w g := by
    by_cases lt : level L A K N x < N.factorial
    · obtain ⟨a,ha,z,hz,p,q⟩ := cheap_level h hK (pos.trans_le le) lt
      obtain ⟨b,hb,r⟩ := join h hg.1 hz (by decide)
      obtain ⟨c,_,s⟩ := join h hb ha (by decide)
      exact least_le (.inr ⟨a,ha,b,p.step hg r (pad h hb (by decide) (by decide)),L.assoc r q s m ▸ s⟩)
    exact le_trans (show level L A K N y ≤ N.factorial from least_le (.inl rfl)) (by omega)
  have pj : w g * j ≤ N.factorial := (Nat.mul_le_mul_left _
    ((longest_spec L V N g).2.2 _ le run)).trans_eq (price_spec L (pos.trans_le le) g hg).2.1
  have p := Nat.factorial_pos N
  have d : (level L A K N y:ℝ) ≤ level L A K N x + (w g:ℝ) := by exact_mod_cast hd
  have r : (w g:ℝ)*j ≤ N.factorial := by exact_mod_cast pj
  have u := div_le_div_of_nonneg_right d (Nat.cast_nonneg N.factorial)
  rw [add_div] at u
  have b : (w g:ℝ)/N.factorial ≤ (j:ℝ)⁻¹ := by field_simp; exact r
  unfold hill
  linarith only [u,b]

theorem plateau_edge {x y : G} (hg : g ∈ shifts L A K) (m : L.mul g x y)
    {j : ℕ} (pos : 0 < j) (run : Run L (shifts L A K) g j) :
    plateauWeight L A K x - plateauWeight L A K y ≤ (j:ℝ)⁻¹ := by
  have z := Eventually.of_forall (f := atTop) fun n => (hill_mem (L := L) (A := A)
    (K := K) (n+1) x).1
  have o := Eventually.of_forall (f := atTop) fun n => (hill_mem (L := L) (A := A)
    (K := K) (n+1) y).2
  rw [sub_le_comm]
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le o)
  intro b hb
  rw [sub_le_iff_le_add]
  apply limsup_le_of_le (isBoundedUnder_of_eventually_ge z).isCoboundedUnder_le
  apply (hb.and (eventually_ge_atTop j)).mono
  intro n hn
  exact (sub_le_iff_le_add.mp (hill_edge h hK hg m pos run (N := n+1) (by omega))).trans
    (by linarith [hn.1])

theorem broad_lipschitz (hg : g ∈ shifts L A K) (ext : Extends g σ)
    {j : ℕ} (pos : 0 < j) (run : Run L (shifts L A K) g j) (x : Window L A) :
    |delta σ (broad L A K) x| ≤ (j:ℝ)⁻¹ := by
  have s := broad_support h hK
  by_cases a : (σ.symm x).val ∈ L.power A 60
  · have m := ext _ a
    rw [Equiv.apply_symm_apply] at m
    have r := cancel_shift h (pad h hg.1 (by decide) (by decide)) x.property m
    exact abs_sub_le_iff.mpr ⟨plateau_edge h hK (shifts_inv h hg) r pos (run_inv h run),
      plateau_edge h hK hg m pos run⟩
  have q : broad L A K (σ.symm x) = 0 :=
    Classical.byContradiction fun nz => a (pad h (s _ nz) (by decide) (by decide))
  have p : broad L A K x = 0 := by
    by_contra nz
    exact a (back_active h (pad h hg.1 (by decide) (by decide)) ext
      (x := σ.symm x) (by rw [Equiv.apply_symm_apply]; exact pad h (s _ nz) (by decide) (by decide)))
  simp only [delta,p,q,sub_zero,abs_zero]
  positivity

end BGT.Local.Paths
end

/- Probe -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

def Probe (σ : Equiv.Perm (Window L A)) (c : ℝ) :=
  ∀ x, Supported 24 x → normSq (delta σ (L.kernel A *ᵥ x)) ≤ c^2 * normSq x

def restrict16 (x : Window L A → ℝ) (i : Window L A) : ℝ :=
  if i.val ∈ L.power A 16 then x i else 0

theorem restrict_norm (x : Window L A → ℝ) : normSq (restrict16 x) ≤ normSq x := by
  apply sum_le_sum
  intro i _
  simp only [restrict16]
  split <;> simp [sq_nonneg]

omit [Fintype (Window L A)] in
theorem restrict_support (x : Window L A → ℝ) : Supported 16 (restrict16 x) := by
  intro i hi
  by_contra b
  simp [restrict16,b] at hi

variable (h : L.Covered K A)
include h

theorem plateau_apply (hg : g ∈ L.power A 4) (ext : Extends g σ)
    (u : Window L A → ℝ) (flat : ∀ i : Window L A, i.val ∈ L.power A 20 → u i = 1)
    (x : Window L A → ℝ) :
    difference L A g *ᵥ x = -restrict16 (delta σ (weighted u *ᵥ restrict16 x)) := by
  funext i
  simp only [Pi.neg_apply,delta,restrict16]
  by_cases hi : i.val ∈ L.power A 16
  · have inv := back_active h (pad h hg (by decide) (by decide)) ext (x := σ.symm i)
      (by rw [Equiv.apply_symm_apply]; exact pad h hi (by decide) (by decide))
    have q := ext (σ.symm i) inv
    rw [Equiv.apply_symm_apply] at q
    have r := cancel_shift h (pad h hg (by decide) (by decide)) i.property q
    have hi' := joined h (inverse_power h hg (by decide)) hi (by decide) r
    rw [if_pos hi,neg_sub]
    simp only [mulVec,dotProduct,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : j.val ∈ L.power A 16
    · have e := edge_shift h (pad h hg (by decide) (by decide)) ext (σ.symm i) j
        (by rw [Equiv.apply_symm_apply]; exact pad h hi (by decide) (by decide))
        (pad h hj (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at e
      simp only [weighted,of_apply,flat _ hi',flat i (pad h hi (by decide) (by decide)),
        flat j (pad h hj (by decide) (by decide)),one_mul,mul_one,difference,
        if_pos (And.intro hi hj),shifted_entry h ext i j hj,restrict16,if_pos hj,kernel,e,sub_mul]
    simp [difference,restrict16,hj]
  simp [mulVec,dotProduct,difference,hi]

theorem plateau (hg : g ∈ L.power A 4) (ext : Extends g σ)
    (u : Window L A → ℝ) (flat : ∀ i : Window L A, i.val ∈ L.power A 20 → u i = 1)
    (op : ∀ x, Supported 16 x →
      normSq (delta σ (weighted u *ᵥ x)) ≤ ((272*(unitCost K:ℝ))⁻¹)^2 * normSq x) :
    g ∈ shifts L A K := by
  refine ⟨hg,?_⟩
  intro x
  rw [plateau_apply h hg ext u flat]
  simp only [normSq,Pi.neg_apply,neg_sq]
  exact (restrict_norm _).trans ((op _ (restrict_support x)).trans
    (mul_le_mul_of_nonneg_left (restrict_norm x) (sq_nonneg _)))

omit h in
def PowerProbe (σ : Equiv.Perm (Window L A)) (c : ℝ) :=
  ∀ x, Supported 24 x → normSq (delta σ (L.kernel A ^ 32 *ᵥ x)) ≤ c^2 * normSq x

theorem probe_mul {v w : G} (hg : g ∈ L.power A 4)
    {τ π : Equiv.Perm (Window L A)} (ev : Extends v σ) (eg : Extends g τ)
    (ew : Extends w π) (m : L.mul v g w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : PowerProbe σ a) (q : PowerProbe τ b) : PowerProbe π (a+b) := by
  intro x sx
  have eq : delta π (L.kernel A ^ 32 *ᵥ x) = delta (σ*τ) (L.kernel A ^ 32 *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := pad h (power_supported h (m := 32) (by decide) sx i nz) (n := 56) (by decide) (by decide)
    have hi' := pad h hi (n := 60) (by decide) (by decide)
    have t := eg i hi'
    exact Subtype.ext (L.assoc m t (ew i hi') (ev (τ i) (pad h (joined h hg hi (by decide) t) (by decide) (by decide))))
  rw [eq]
  exact delta_mul _ _ _ ha hb (normSq_nonneg _) (p _ sx) (q _ sx)

omit [Fintype (Window L A)] h in
theorem kernel_unweighted : weighted (L := L) (A := A) (fun _ => 1) = L.kernel A := by
  ext
  simp [weighted]

/-- Local interpolation only needs commutation on the original input. -/
theorem probe_half (ext : Extends g σ) {m : ℕ} (hm : 24+(m+m) ≤ 60)
    {x : Window L A → ℝ} (sx : Supported 24 x) {b : ℝ}
    (bd : normSq (delta σ (L.kernel A ^ (m+m) *ᵥ x)) ≤
      (2*b^(m+m))^2 * normSq x) :
    normSq (delta σ (L.kernel A ^ m *ᵥ x)) ≤ (2*b^m)^2 * normSq x := by
  let J := L.kernel A
  let z := delta σ x
  have comm (j : ℕ) (hj : 24+j ≤ 60) : delta σ (J ^ j *ᵥ x) = J ^ j *ᵥ z := by
    unfold z J
    rw [← delta_apply,← delta_apply,sub_mulVec,one_mulVec,sub_mulVec,one_mulVec,
        mulVec_sub,power_commute h ext hj sx]
  rw [comm _ hm] at bd
  rw [comm _ (by omega)]
  have tr : Jᵀ = J := by
    have e := (hermitian h (fun _ => 1)).eq
    simpa [kernel_unweighted,J,Matrix.conjTranspose_eq_transpose_of_trivial] using e
  have eq : normSq (J^m *ᵥ z) = z ⬝ᵥ (J^(m+m) *ᵥ z) := by
    rw [show normSq (J^m *ᵥ z) = (J^m *ᵥ z) ⬝ᵥ (J^m *ᵥ z) by simp [dotProduct,normSq,sq],
      dotProduct_mulVec,← mulVec_transpose,transpose_pow,tr,mulVec_mulVec,pow_add,dotProduct_comm]
  apply le_of_sq_le_sq _ (mul_nonneg (sq_nonneg _) (normSq_nonneg _))
  rw [eq]
  refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
  refine (mul_le_mul (norm_delta σ x) bd (normSq_nonneg _)
    (mul_nonneg (by norm_num) (normSq_nonneg _))).trans_eq ?_
  rw [pow_add]
  ring

theorem interpolate (ext : Extends g σ) {c : ℝ} (hc : 0 ≤ c)
    (cost : c ≤ ((16*(cutoffD K:ℝ))⁻¹) ^ 32) (p : PowerProbe σ c) :
    Probe σ (8*(cutoffD K:ℝ))⁻¹ := by
  intro x sx
  let b := (16*(cutoffD K:ℝ))⁻¹
  have h32 : normSq (delta σ (L.kernel A ^ (16+16) *ᵥ x)) ≤
      (2*b^(16+16))^2 * normSq x := by
    apply (p x sx).trans
    apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
    exact pow_le_pow_left₀ hc (cost.trans (le_mul_of_one_le_left (by positivity) (by norm_num))) _
  have h16 := probe_half h ext (m := 16) (by decide) sx h32
  have h8 := probe_half h ext (m := 8) (by decide) sx h16
  have h4 := probe_half h ext (m := 4) (by decide) sx h8
  have h2 := probe_half h ext (m := 2) (by decide) sx h4
  have h1 := probe_half h ext (m := 1) (by decide) sx h2
  rw [pow_one,pow_one] at h1
  apply h1.trans
  apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
  have hp := cutoffD_pos K
  apply pow_le_pow_left₀ (by unfold b; positivity)
  unfold b
  field_simp
  norm_num

theorem probe_detect (hK : 1 ≤ K.base) (ext : Extends g σ) {c : ℝ}
    (small : (param K:ℝ)*c^2 < 1) (probe : Probe σ c) : g ∈ L.power A 4 := by
  let u := fun _ : Window L A => (1:ℝ)
  let a := L.indicator A
  let f := weighted u *ᵥ a
  by_contra bad
  have disjoint : ∀ x, f x ≠ 0 → f (σ x) = 0 := by
    intro x hx
    by_contra hy
    have hx' := test_support h u hx
    exact bad (overlap h hx' (test_support h u hy) (ext x (pad h hx' (by decide) (by decide))))
  have lb : normSq f ≤ normSq (delta σ f) := by
    unfold normSq
    rw [← Equiv.sum_comp σ (fun i => (delta σ f) i ^ 2)]
    apply sum_le_sum
    intro i _
    by_cases hi : f i = 0
    · rw [hi]; simp [sq_nonneg]
    simp [delta,disjoint i hi]
  have norm : normSq a = (A.card:ℝ) := by
    rw [← test_mass h]
    exact sum_congr rfl (fun i _ => by simp [a,indicator])
  have sa : Supported 24 a := by
    intro i hi
    have hi' : i.val ∈ A := by simpa [a,indicator] using hi
    exact pad h (letter hi' h) (by decide) (by decide)
  have bd : normSq (delta σ f) ≤ c^2 * A.card := by
    unfold f u
    rw [kernel_unweighted,← norm]
    exact probe a sa
  have lo := (test_lower h u (fun _ _ => rfl) hK).trans
    (mul_le_mul_of_nonneg_left (lb.trans bd) (Nat.cast_nonneg _))
  rw [← mul_assoc] at lo
  exact (not_lt_of_ge lo) (mul_lt_of_lt_one_left (card_pos h) small)

omit h [Fintype (Window L A)] in
theorem test_small (K : Budget) : (param K:ℝ) * ((272*(unitCost K:ℝ))⁻¹)^2 < 1 := by
  have hp := param_big K
  have b : 1 ≤ (branch K:ℝ) := by exact_mod_cast branch_pos K
  have p : 0 < (param K:ℝ) := by linarith
  have le : (param K:ℝ) ≤ 272*(unitCost K:ℝ) := by
    unfold unitCost
    push_cast
    have e : (param K:ℝ) ≤ (param K:ℝ)^4 := le_self_pow₀ (by linarith) (by decide)
    linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (param K:ℝ)^4)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ p le) 2) p.le)
  field_simp
  linarith

theorem probe_shift (hK : 1 ≤ K.base) (ext : Extends g σ) {c : ℝ}
    (hc : 0 ≤ c) (small : c ≤ (272*(unitCost K:ℝ))⁻¹) (probe : Probe σ c) : g ∈ shifts L A K := by
  have tiny : (param K:ℝ) * c^2 < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc small _) (by positivity)) (test_small K)
  apply plateau h (probe_detect h hK ext tiny probe) ext (fun _ => 1) (by intros; rfl)
  intro x sx
  rw [kernel_unweighted]
  exact (probe x (fun i z => pad h (sx i z) (by decide) (by decide))).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hc small _) (normSq_nonneg x))
end BGT.Local.Paths
end

/- KernelCell -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {ι : Type} [Fintype ι]

theorem triangle {x y z : ι → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p : normSq (x-y) ≤ a^2*c) (q : normSq (y-z) ≤ b^2*c) :
    normSq (x-z) ≤ (a+b)^2*c := by
  simpa only [sub_add_sub_cancel] using normSq_add ha hb hc p q

theorem normSq_comm (x y : ι → ℝ) : normSq (x-y) = normSq (y-x) := by
  unfold normSq
  exact sum_congr rfl fun i _ => sub_sq_comm _ _

variable [DecidableEq ι]

theorem shift_norm (σ : Equiv.Perm ι) (x : ι → ℝ) :
    normSq (shift σ *ᵥ x) = normSq x := by
  simp only [normSq,shift_apply]
  exact Equiv.sum_comp σ.symm (fun i => x i ^ 2)

theorem shift_mass (σ : Equiv.Perm ι) (J : Matrix ι ι ℝ) :
    mass (shift σ * J) = mass J := by
  have e (i j : ι) : (shift σ * J) i j = J (σ.symm i) j :=
    shift_apply σ (fun k => J k j) i
  simp only [mass,e]
  exact Equiv.sum_comp σ.symm (fun i => ∑ j, J i j ^ 2)

/-- Use the column and row spaces of the same low-rank approximation.
Only the left-hand residual requires commutation on the input. -/
theorem truncate_shift {J N : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (res : OpSq (J-N) (t^2)) (σ : Equiv.Perm ι) (x : ι → ℝ)
    (comm : shift σ *ᵥ J *ᵥ x = J *ᵥ shift σ *ᵥ x) :
    let P := projection (isHermitian_mul_conjTranspose_self N) 0
    let Q := projection (isHermitian_conjTranspose_mul_self N) 0
    let M := shift σ * J
    normSq (M *ᵥ x - (P*M*Q) *ᵥ x) ≤ (t+t)^2 * normSq x := by
  have h := isHermitian_mul_conjTranspose_self N
  have g := isHermitian_conjTranspose_mul_self N
  let P := projection h 0
  let Q := projection g 0
  let M := shift σ * J
  apply triangle (y := P *ᵥ M *ᵥ x) ht ht (normSq_nonneg x)
  · have e := ((complement_contract h 0).mul res (sq_nonneg _)) (shift σ *ᵥ x)
    rw [shift_norm,Matrix.mul_sub,gram_left,sub_zero,← mulVec_mulVec,← comm,
      sub_mulVec,one_mulVec,mulVec_mulVec x,one_pow,one_mul] at e
    exact e
  · have e := res.mul (complement_contract g 0) (sq_nonneg _)
    rw [sub_mul,gram_right N g rfl,sub_zero,one_pow,mul_one] at e
    have eq : P *ᵥ M *ᵥ x - (P*M*Q) *ᵥ x =
        P *ᵥ shift σ *ᵥ (J*(1-Q)) *ᵥ x := by
      simp only [M,← mulVec_mulVec,sub_mulVec,one_mulVec,mulVec_sub]
    rw [eq]
    have b := projection_contract h 0 (shift σ *ᵥ (J*(1-Q)) *ᵥ x)
    rw [one_pow,one_mul,shift_norm] at b
    exact b.trans (e x)

theorem close_shifts {J N : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (res : OpSq (J-N) (t^2)) (σ τ : Equiv.Perm ι) (x : ι → ℝ)
    (cs : shift σ *ᵥ J *ᵥ x = J *ᵥ shift σ *ᵥ x)
    (ct : shift τ *ᵥ J *ᵥ x = J *ᵥ shift τ *ᵥ x)
    (bd : let P := projection (isHermitian_mul_conjTranspose_self N) 0
          let Q := projection (isHermitian_conjTranspose_mul_self N) 0
          OpSq (P*(shift σ*J)*Q - P*(shift τ*J)*Q) (t^2)) :
    normSq (shift σ *ᵥ J *ᵥ x - shift τ *ᵥ J *ᵥ x) ≤ (5*t)^2 * normSq x := by
  have a := truncate_shift ht res σ x cs
  have b := truncate_shift ht res τ x ct
  have m := bd x
  rw [sub_mulVec] at m
  have p := triangle (by positivity) ht (normSq_nonneg x) a m
  dsimp only at b
  rw [normSq_comm] at b
  rw [mulVec_mulVec,mulVec_mulVec,show 5*t = t+t+t+(t+t) by ring]
  exact triangle (by positivity) (by positivity) (normSq_nonneg x) p b

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Covered K A)
include h

theorem stages_commute {s : G} (hs : s ∈ A) (ext : Extends s σ)
    (x : Window L A → ℝ) (sx : Supported 25 x) :
    shift σ *ᵥ stages L A 16 *ᵥ x =
      stages L A 16 *ᵥ shift σ *ᵥ x := by
  have sy : Supported 26 (shift σ *ᵥ x) := by
    intro i nz
    rw [shift_apply] at nz
    have q := sx _ nz
    have a := ext _ (pad h q (by decide) (by decide))
    rw [Equiv.apply_symm_apply] at a
    exact joined h (letter hs h) q (by decide) a
  have q : Supported 26 x := fun i nz => pad h (sx i nz) (by decide) (by decide)
  rw [stages_exact h (by decide) q,stages_exact h (by decide) sy]
  exact power_commute h ext (by decide) sx

theorem translated_cell {s t : G} {τ π : Equiv.Perm (Window L A)}
    (et : Extends t τ) (es : Extends s σ) (ht : t ∈ A)
    (m : L.mul s (L.inv t) g) (eg : Extends g π)
    {c : ℝ} (close : ∀ y, Supported 25 y →
      normSq (shift σ *ᵥ L.kernel A ^ 32 *ᵥ y - shift τ *ᵥ L.kernel A ^ 32 *ᵥ y) ≤ c * normSq y)
    (x : Window L A → ℝ) (sx : Supported 24 x) :
    normSq (delta π (L.kernel A ^ 32 *ᵥ x)) ≤ c * normSq x := by
  let y := shift τ.symm *ᵥ x
  have ty : shift τ *ᵥ y = x := by funext i; simp [y,shift_apply]
  have sy : Supported 25 y := by
    intro i nz
    have b := sx (τ i) (by simpa [y,shift_apply] using nz)
    have t12 := pad h (letter ht h) (n := 12) (by decide) (by decide)
    have q := cancel_shift h t12 (τ i).property (et i (back_active h t12 et (pad h b (by decide) (by decide))))
    exact pad h (joined h (letter (h.1.2 t ht) h) b (by decide) q) (by decide) (by decide)
  have kt : shift τ *ᵥ L.kernel A ^ 32 *ᵥ y = L.kernel A ^ 32 *ᵥ x := by
    rw [power_commute h et (by decide) sy,ty]
  have ks : shift σ *ᵥ L.kernel A ^ 32 *ᵥ y = shift π *ᵥ L.kernel A ^ 32 *ᵥ x := by
    have e : delta σ (L.kernel A ^ 32 *ᵥ y) = delta (π*τ) (L.kernel A ^ 32 *ᵥ y) := by
      apply delta_congr
      intro i nz
      have hi := power_supported h (m := 32) (by decide) sy i nz
      have t1 := letter ht h
      have ti := et i (pad h hi (by decide) (by decide))
      have pti := joined h t1 hi (by decide) ti
      have sgi := es i (pad h hi (by decide) (by decide))
      have undo := cancel_shift h (pad h t1 (by decide) (by decide)) (τ i).property ti
      exact Subtype.ext (L.assoc m undo (eg (τ i) (pad h pti (by decide) (by decide))) sgi).symm
    rw [← delta_apply,← delta_apply,sub_mulVec,sub_mulVec] at e
    rw [sub_right_inj.mp e,← kt]
    funext i
    simp only [shift_apply]
    rfl
  have b := close y sy
  rw [ks,kt,normSq_comm] at b
  rw [← delta_apply,sub_mulVec,one_mulVec]
  simpa only [y,shift_norm] using b

/-- All the ratios in a single large cell have small displacement on
J³² applied to inputs supported on A²⁴, including both cutoff weights. -/
theorem kernel_cell (hK : 1 ≤ K.base) {D : ℕ} (hd : 0 < D) :
    ∃ F ⊆ A, A.card ≤ cellCount (stageMass K) (branch K) D * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, ∀ g, L.mul s (L.inv t) g →
        ∀ π : Equiv.Perm (Window L A), Extends g π →
        ∀ x, Supported 24 x →
          normSq (delta π (L.kernel A ^ 32 *ᵥ x)) ≤ (5*(precision (branch K) D:ℝ)⁻¹)^2 * normSq x := by
  have ex (s : G) (hs : s ∈ A) := extend_shift h
    (pad h (letter hs h) (n := 12) (by decide) (by decide))
  choose! σ ext using ex
  let J := stages L A 16
  obtain ⟨N,r,a⟩ := stages_rank h hK hd (le_refl 16)
  obtain ⟨F,sub,size,close⟩ := spectral_cell (stageMass_pos K) (branch_pos K) hd N r A ⟨_,h.1.1⟩
    (fun s => shift (σ s) * J) (fun s => (shift_mass _ _).le.trans (stages_mass h hK 15))
  refine ⟨F,sub,size,?_⟩
  intro s hs t ht v m π ep
  apply translated_cell h (ext t (sub ht)) (ext s (sub hs)) (sub ht) m ep
  intro y sy
  have q : Supported 26 y := fun i nz => pad h (sy i nz) (by decide) (by decide)
  rw [show 32 = 2*16 from rfl,← stages_exact h (le_refl 16) q]
  exact close_shifts (by positivity) a _ _ y (stages_commute h (sub hs) (ext s (sub hs)) y sy)
    (stages_commute h (sub ht) (ext t (sub ht)) y sy) (close s hs t ht)

end BGT.Local.Paths
end

/- Runs -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} {S : Set G}

theorem product_val {w : List G} {z : G} (p : L.Product w z) : L.val w = z := by
  induction w generalizing z with
  | nil => exact (p.nil L).symm
  | cons a w ih =>
    obtain ⟨b,c,hb,hc,m⟩ := p.cut L [a] w rfl
    rw [hb.single L,← ih hc] at m
    exact L.total_eq m

variable (h : L.Covered K A)
include h

theorem total_mul {x y : G} {i j : ℕ} (hx : x ∈ L.power A i)
    (hy : y ∈ L.power A j) (len : i+j ≤ 200) : L.mul x y (L.total x y) := by
  obtain ⟨z,_,p⟩ := join h hx hy len
  rwa [L.total_eq p]

/-- A bound for the right fold on short words supplies all interval
products and all their splits, regardless of the number of letters. -/
theorem controlled_product {n : ℕ}
    (small : ∀ w : List G, w.length ≤ n → (∀ a ∈ w, a ∈ S) → L.val w ∈ L.power A 4)
    {w : List G} (len : w.length ≤ n) (mem : ∀ a ∈ w, a ∈ S) :
    L.Product w (L.val w) := by
  have split (b c : List G) (l : b.length+c.length ≤ n)
      (mb : ∀ a ∈ b, a ∈ S) (mc : ∀ a ∈ c, a ∈ S) :
      L.mul (L.val b) (L.val c) (L.val (b++c)) := by
    induction b with
    | nil => exact L.left _
    | cons x b ih =>
      rw [List.length_cons] at l
      have mx := mb x (by simp)
      have mt := fun a (ha : a ∈ b) => mb a (by simp [ha])
      have hx := small [x] (by simp; omega) (by simpa using mx)
      rw [show L.val [x] = x from L.total_eq (L.right _)] at hx
      have hb := small b (by omega) mt
      have hc := small c (by omega) mc
      have xb := total_mul h hx hb (by decide)
      have hxb := small (x::b) (by simp; omega) mb
      have hbc := small (b++c) (by rw [List.length_append]; omega)
        (fun a ha => (List.mem_append.mp ha).elim (mt a) (mc a))
      have q := total_mul h hxb hc (by decide)
      have r := total_mul h hx hbc (by decide)
      have e := L.assoc xb (ih (by omega) mt) q r
      rw [e] at q
      exact q
  refine ⟨L.val,rfl,fun x => L.total_eq (L.right _),rfl,?_⟩
  intro a b c d eq
  subst w
  simp only [List.length_append] at len
  exact split b c (by omega) (fun x hx => mem x (by simp [hx]))
    (fun x hx => mem x (by simp [hx]))

theorem run_of_values {g : G} {j : ℕ} (small : S ⊆ L.power A 4)
    (p : ∀ i, 1 ≤ i → i ≤ j → L.val (List.replicate i g) ∈ S) :
    Run L S g j := by
  intro i hi le
  refine ⟨_,p i hi le,controlled_product h (S := {g}) (n := j) ?_ (by simpa) ?_⟩
  · intro w len mem
    by_cases hw : w = []
    · subst w
      exact identity_mem h 4 (by decide) (by decide)
    have e : w = List.replicate w.length g := by
      apply List.ext_getElem
      · simp
      intro k hk _
      simpa using mem w[k] (List.getElem_mem hk)
    rw [e]
    exact small (p _ (List.length_pos_of_ne_nil hw) len)
  · intro a ha
    exact (List.mem_replicate.mp ha).2

variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

def Monitored (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (g : G) (j : ℕ) :=
  Run L (shifts L A K) g j ∧
  ∀ i ≤ j, ∃ z, L.Product (List.replicate i g) z ∧ ∃ τ : Equiv.Perm (Window L A),
    Extends z τ ∧ Probe τ (8*(cutoffD K:ℝ))⁻¹

/-- Each prefix is tested on the high power and then interpolated. -/
theorem probe_run (hK : 1 ≤ K.base) (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {c : ℝ} (hc : 0 ≤ c) (p : PowerProbe σ c)
    {j : ℕ} (cost : (j:ℝ)*c ≤ ((16*(cutoffD K:ℝ))⁻¹)^32) : Monitored L A K g j := by
  have sm : (8*(cutoffD K:ℝ))⁻¹ ≤ (272*(unitCost K:ℝ))⁻¹ :=
    inv_anti₀ (by have := unit_pos K; positivity)
      (by rw [cutoffD,Nat.cast_mul]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (unitCost K)])
  have aux (i : ℕ) (le : i ≤ j) :
      have z := L.val (List.replicate i g)
      z ∈ shifts L A K ∧ ∃ τ : Equiv.Perm (Window L A), Extends z τ ∧ PowerProbe τ (i*c) := by
    induction i with
    | zero =>
      have e : Extends (L.e) (1 : Equiv.Perm (Window L A)) := fun _ _ => L.left _
      have b : PowerProbe (1 : Equiv.Perm (Window L A)) (0*c) := by
        intro x _
        simp [normSq,delta,pull_end]
      simp only [List.replicate_zero,Nat.cast_zero]
      exact ⟨probe_shift h hK e (by positivity) sm (interpolate h e (by positivity) (by rw [zero_mul]; positivity) b),1,e,b⟩
    | succ i ih =>
      obtain ⟨hz,τ,et,q⟩ := ih (by omega)
      have m := total_mul h hg hz.1 (by decide)
      have sy := joined h hg hz.1 (by decide) m
      obtain ⟨π,ep⟩ := extend_shift h (pad h sy (n := 12) (by decide) (by decide))
      have r := probe_mul h hz.1 ext et ep m hc
        (by positivity) p q
      rw [show c+(i:ℝ)*c = (↑(i+1:ℕ):ℝ)*c by push_cast; ring] at r
      have b : (↑(i+1:ℕ):ℝ)*c ≤ ((16*(cutoffD K:ℝ))⁻¹)^32 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hc).trans cost
      rw [List.replicate_succ]
      exact ⟨probe_shift h hK ep (by positivity) sm (interpolate h ep (by positivity) b r),π,ep,r⟩
  have mem (i : ℕ) (hi : i ≤ j) := (aux i hi).1
  refine ⟨run_of_values h (fun _ hz => hz.1) (fun i _ le => mem i le),?_⟩
  intro i hi
  obtain ⟨_,τ,et,q⟩ := aux i hi
  refine ⟨_,controlled_product h (S := {g}) (n := i) ?_ (by simp) ?_,τ,et,
    interpolate h et (by positivity)
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hc).trans cost) q⟩
  · intro w len all
    rw [show w = List.replicate w.length g from by
      apply List.ext_getElem
      · simp
      intro k hk _
      simpa using all w[k] (List.getElem_mem hk)]
    exact (mem _ (len.trans hi)).1
  · intro x hx
    exact (List.mem_replicate.mp hx).2

theorem cell_runs (hK : 1 ≤ K.base) {D j : ℕ} (hd : 0 < D)
    (cost : (j:ℝ)*(5*(precision (branch K) D:ℝ)⁻¹) ≤ ((16*(cutoffD K:ℝ))⁻¹)^32) :
    ∃ F ⊆ A, A.card ≤ cellCount (stageMass K) (branch K) D * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, ∀ g, L.mul s (L.inv t) g →
        Monitored L A K g j := by
  obtain ⟨F,sub,size,close⟩ := kernel_cell h hK hd
  refine ⟨F,sub,size,?_⟩
  intro s hs t ht v m
  have hv := pad h (joined h (letter (sub hs) h) (letter (h.1.2 t (sub ht)) h)
    (by decide) m) (n := 4) (by decide) (by decide)
  obtain ⟨τ,et⟩ := extend_shift h (pad h hv (n := 12) (by decide) (by decide))
  have b := close s hs t ht v m
  exact probe_run h hK hv et (by positivity) (b τ et) cost

end BGT.Local.Paths
end

/- Second -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]
variable {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Covered K A)

def second (t : ℝ) := projection (hermitian h (broad L A K)) t

variable (hK : 1 ≤ K.base) {t : ℝ} (lo : ((cutoffD K:ℝ))⁻¹ ≤ t) (hi : t ≤ 2*((cutoffD K:ℝ))⁻¹)
include h hK

theorem broad_change (hg : g ∈ shifts L A K) (ext : Extends g σ)
    {j : ℕ} (pos : 0 < j) (run : Run L (shifts L A K) g j) :
    normSq (delta σ (broad L A K)) ≤ ((spread K:ℝ)^2*((j:ℝ)⁻¹)^2) * A.card :=
  (norm_control h hK (i := 23) (by decide) (broad_size K) σ (delta_patch (broad_support h hK)) (broad_lipschitz h hK hg ext pos run)).trans_eq (by ring)

include lo

theorem second_support (x : Window L A → ℝ) : Supported 36 (second h t *ᵥ x) :=
  projection_support h (fun i z => pad h (broad_support h hK i z) (by decide) (by decide)) (lt_of_lt_of_le
    (inv_pos.mpr (Nat.cast_pos.mpr (cutoffD_pos K))) lo) x

include hi in
theorem second_detect (hg : g ∈ L.power A 12)
    (b : gauge (second h t) g ≤ 200 * scale K) : g ∈ shifts L A K := by
  let u := broad L A K
  have hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1 := fun i => plateau_mem i.val
  have ht := le_trans (by positivity : 0 ≤ ((cutoffD K:ℝ))⁻¹) lo
  obtain ⟨τ,ext⟩ := extend_shift h hg
  have op := (lower_displacement (hermitian h u) ht (sq_nonneg _)
    (weighted_contract h hu) (gauge_op ext b)).mono
    (test_cost K ht hi)
  have flat : ∀ i : Window L A, i.val ∈ L.power A 20 → u i = 1 := broad_one h
  have sm := detect hK h u (fun i a => flat i (pad h a (by decide) (by decide))) ext
    (test_small K) op
  exact plateau h sm ext u flat (fun x _ => op_delta.mp op x)

omit h hK lo in
theorem delta_iteration {ι : Type} [Fintype ι] (π : Equiv.Perm ι) (x : ι → ℝ)
    {c : ℝ} (bd : ∀ i, |delta π x i| ≤ c) (n : ℕ) (i : ι) :
    |delta (π^n) x i| ≤ n*c := by
  induction n generalizing i with
  | zero => simp [delta,pull_end]
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ,add_mul,one_mul,add_comm]
    have e : delta (π*π^n) x i = delta π x i + delta (π^n) x (π.symm i) := by
      change x i - x ((π^n).symm (π.symm i)) = x i - x (π.symm i) + (x (π.symm i) - _)
      ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (bd i) (ih _))

theorem dense_step {j : ℕ} (hj : 0 < j) (hg : g ∈ shifts L A K)
    (ext : Extends g σ) (r : Monitored L A K g (extra K * j))
    (i : ℕ) (hi : 1 ≤ i) (le : i ≤ j) :
    OpSq ((1-shift (σ^i))*second h t) (1/8) := by
  let u := broad L A K
  have hp := extra_pos K
  have cp := cutoffD_pos K
  have il : i ≤ extra K*j := le.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨z,p,τ,et,probe⟩ := r.2 i il
  obtain ⟨v,hv,pv⟩ := r.1 i hi il
  rw [p.unique L pv] at et
  have eq (b : Window L A → ℝ) (sb : Supported 36 b) : delta (σ^i) b = delta τ b := by
    apply delta_congr
    intro x nz
    have rs : Run L (L.power A 4) g i := by
      intro a ha la
      obtain ⟨w,hw,q⟩ := r.1 a ha (la.trans il)
      exact ⟨w,hw.1,q⟩
    exact Subtype.ext (L.unique (power_action h hg.1 ext pv rs _ (sb x nz))
      (et _ (pad h (sb x nz) (by decide) (by decide))))
  have su : Supported 24 u := broad_support h hK
  have du : normSq (delta τ u) ≤ (spread K:ℝ)^2 * (((extra K:ℝ))⁻¹)^2 * A.card := by
    rw [mul_right_comm,← eq u (fun x nz => pad h (su x nz) (by decide) (by decide))]
    apply norm_control h hK (i := 23) (by decide) (broad_size K) _ (delta_patch su)
    intro x
    have q := broad_lipschitz h hK hg ext (show 0 < extra K*j by positivity) r.1
    apply (delta_iteration σ u q i x).trans
    rw [Nat.cast_mul,mul_inv,← mul_assoc,mul_right_comm]
    have a : (i:ℝ) * (j:ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv,div_le_one (by positivity)]; exact_mod_cast le
    exact mul_le_of_le_one_left (by positivity) a
  have op := weighted_delta h su (fun x => plateau_mem x.val) (sq_nonneg _) (by positivity) du probe
  have lift := (lift_displacement (hermitian h u) (by positivity) lo (by positivity) op).mono
    (dense_cost K)
  rw [op_delta]
  intro x
  rw [eq _ (second_support h hK lo x)]
  exact op_delta.mp lift x

theorem second_sharp_aux {j : ℕ} (hj : 0 < j)
    (ext : Extends g σ)
    (steps : ∀ i ≤ j, OpSq ((1-shift (σ^i))*second h t) (1/8))
    (leak : OpSq ((1-second h t)*shift σ*second h t)
      ((4*(H K:ℝ)*((cutoffD K:ℝ))^3)^2 *((spread K:ℝ)^2*((j:ℝ)⁻¹)^2))) :
    gauge (second h t) g ≤ ((testLength K:ℝ)/j)*scale K := by
  let P := second h t
  have supp := second_support h hK lo
  have hp := scale_pos K
  apply gauge_of_op h supp ext (by positivity)
  rw [op_delta]
  intro x
  have av := compression_average P (projection_laws _ _).1 σ j le_rfl steps leak x
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)^2 by positivity)
  rw [← mul_assoc ((j:ℝ)^2)]
  refine av.trans (mul_le_mul_of_nonneg_right ?_ (normSq_nonneg x))
  exact sharp_cost K (Nat.cast_pos.mpr hj)

end BGT.Local.Paths

namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

structure Model (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    extends Tests L A K where
  P : Matrix (Window L A) (Window L A) ℝ
  support : ∀ x, Supported 36 (P *ᵥ x)
  contract : OpSq P (1^2)
  formula : ∀ g, gauge P g = q g * scale K

/-- The second projection gives one normalized length at all scales.
Neither an abstract trace nor a power-increment hypothesis is required. -/
theorem model_exists_monitored (hK : 1 ≤ K.base) (h : L.Covered K A) :
    let : Fintype (Window L A) := (finite_window h).fintype
    ∃ M : Model L A K, ∀ {g j}, 0 < j → Monitored L A K g (extra K*j) →
      M.q g ≤ (testLength K:ℝ)/j := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let u := broad L A K
  obtain ⟨t,lo,hi,_,_,leak⟩ := operator_leakage hK h u
    (fun i => plateau_mem i.val) (broad_support h hK) (cutoffD K) (cutoffD_pos K)
  let P := second h t
  let q := fun g => gauge P g / scale K
  have hp := scale_pos K
  have supp := second_support h hK lo
  have enter (x : G) (hx : x ∈ L.power A 12) (b : q x ≤ 200) : x ∈ shifts L A K :=
    second_detect h hK lo hi hx ((div_le_iff₀ hp).mp b)
  have apply_run (g : G) (j : ℕ) (hj : 0 < j) (hg : g ∈ shifts L A K)
      (run : Run L (shifts L A K) g j)
      (steps : ∀ σ : Equiv.Perm (Window L A), Extends g σ →
        ∀ i ≤ j, OpSq ((1-shift (σ^i))*P) (1/8)) : q g ≤ (testLength K:ℝ)/j := by
    obtain ⟨σ,ext,bd⟩ := leak g (pad h hg.1 (by decide) (by decide))
    apply (div_le_iff₀ hp).mpr
    apply second_sharp_aux h hK lo hj ext (steps σ ext)
    · have e : (∑ i, (u i - u (σ i))^2) = normSq (delta σ u) := by
        unfold normSq
        rw [← Equiv.sum_comp σ (fun i => delta σ u i ^ 2)]
        exact sum_congr rfl fun i _ => by simp [delta,sub_sq_comm]
      rw [e] at bd
      have hn := card_pos h
      refine bd.mono (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have c := broad_change h hK hg ext hj run
      exact (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (A.card:ℝ)⁻¹)).trans_eq
        (by field_simp)
  have monitor {g : G} {j : ℕ} (hj : 0 < j) (mon : Monitored L A K g (extra K*j)) :
      q g ≤ (testLength K:ℝ)/j := by
    have pk := extra_pos K
    have jl : j ≤ extra K*j := Nat.le_mul_of_pos_left _ (by positivity)
    have run : Run L (shifts L A K) g j := fun i pi li => mon.1 i pi (li.trans jl)
    obtain ⟨z,hz,p⟩ := run 1 le_rfl hj
    have hg : g ∈ shifts L A K := p.single L ▸ hz
    apply apply_run g j hj hg run
    intro σ ext i li
    by_cases e : i = 0
    · subst i; rw [op_delta]; intro x; simp [normSq,delta,pull_end]; positivity
    exact dense_step h hK lo hj hg ext mon i (by omega) li
  refine ⟨⟨⟨q,fun g => div_nonneg (gauge_nonneg P g) hp.le,?_,?_,?_,?_,?_,?_⟩,
    P,supp,projection_contract _ _,fun _ => (div_mul_cancel₀ _ hp.ne').symm⟩,fun {_ _} hj mon => monitor hj mon⟩
  · unfold q
    rw [gauge_zero h supp,zero_div]
  · intro g hg
    unfold q
    rw [gauge_inv h supp hg]
  · intro x y z hx hy m
    unfold q
    rw [← add_div]
    exact div_le_div_of_nonneg_right (gauge_add h supp hx hy m) hp.le
  · exact fun hg b => (enter _ hg b).1
  · intro g j hj r
    have run : Run L (shifts L A K) g j := by
      intro i pi li
      obtain ⟨z,⟨hz,b⟩,p⟩ := r i pi li
      exact ⟨z,enter z (pad h hz (by decide) (by decide)) (b.trans (by norm_num)),p⟩
    obtain ⟨z,hz,p⟩ := run 1 le_rfl hj
    have hg : g ∈ shifts L A K := p.single L ▸ hz
    apply apply_run g j hj hg run
    intro σ ext i le
    rw [op_delta]
    intro x
    by_cases e : i = 0
    · subst i; simp [normSq,delta,pull_end]; positivity
    have pos : 1 ≤ i := by omega
    obtain ⟨z,hz,prod⟩ := run i pos le
    obtain ⟨τ,et⟩ := extend_shift h (pad h hz.1 (n := 12) (by decide) (by decide))
    have rs : Run L (L.power A 4) g i := by
      intro k hk lk
      obtain ⟨a,ha,pa⟩ := run k hk (lk.trans le)
      exact ⟨a,ha.1,pa⟩
    have eq : delta (σ^i) (P *ᵥ x) = delta τ (P *ᵥ x) := by
      apply delta_congr
      intro y nz
      have hy := supp x y nz
      exact Subtype.ext (L.unique (power_action h hg.1 ext prod rs y hy)
        (et y (pad h hy (by decide) (by decide))))
    rw [eq]
    obtain ⟨v,⟨_,b⟩,pv⟩ := r i pos le
    have bv := (div_le_iff₀ hp).mp b
    rw [← prod.unique L pv] at bv
    exact op_delta.mp ((gauge_op et bv).mono (run_small K)) x
  · intro n hn
    let j := testLength K * n
    have hj : 0 < j := Nat.mul_pos (testLength_pos K) hn
    obtain ⟨F,sub,size,r⟩ := cell_runs h hK (resolution_spec K n).1 (resolution_cost K n)
    refine ⟨F,sub,size,?_⟩
    intro s hs b hb g m
    have mon : Monitored L A K g (extra K*j) := r s hs b hb _ m
    refine (monitor hj mon).trans_eq ?_
    have := testLength_pos K
    unfold j
    rw [Nat.cast_mul]
    field_simp

theorem monitored_model (hK : 1 ≤ K.base) (h : L.Covered K A) :
    let : Fintype (Window L A) := (finite_window h).fintype
    ∃ M : Model L A K, ∀ {g : G} {n : ℕ}, 0 < n →
      Monitored L A K g (extra K * (testLength K * n)) → M.q g ≤ (n:ℝ)⁻¹ := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨M, hm⟩ := model_exists_monitored hK h
  refine ⟨M, fun {g n} hn mon => ?_⟩
  have hj : 0 < testLength K * n := Nat.mul_pos (testLength_pos K) hn
  refine (hm hj mon).trans_eq ?_
  have := testLength_pos K
  rw [Nat.cast_mul]
  field_simp

theorem model_exists (hK : 1 ≤ K.base) (h : L.Covered K A) :
    let : Fintype (Window L A) := (finite_window h).fintype
    Nonempty (Model L A K) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨M,_⟩ := model_exists_monitored hK h
  exact ⟨M⟩

theorem tests_exist (hK : 1 ≤ K.base) (h : L.Covered K A) :
    Nonempty (Tests L A K) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨M⟩ := model_exists hK h
  exact ⟨M.toTests⟩

end BGT.Local.Paths
end

/- PowerTests -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

def conjugate (L : Local G) (u x : G) := L.total (L.total u x) (L.inv u)

variable (h : L.Covered K A)
include h

theorem near_assoc {a b c : G} (ha : a ∈ L.power A 4) (hb : b ∈ L.power A 4)
    (hc : c ∈ L.power A 4) :
    L.total (L.total a b) c = L.total a (L.total b c) := by
  have p := total_mul h ha hb (by decide)
  have r := total_mul h hb hc (by decide)
  exact L.assoc p r (total_mul h (joined h ha hb (by decide) p) hc (by decide))
    (total_mul h ha (joined h hb hc (by decide) r) (by decide))

theorem undo_total {a b : G} (ha : a ∈ L.power A 4) (hb : b ∈ L.power A 4) :
    L.total (L.total b (L.inv a)) a = b := by
  rw [near_assoc h hb (inverse_power h ha (by decide)) ha,L.total_eq (L.leftInv _),
    L.total_eq (L.right _)]

namespace Tests

variable (T : Tests L A K)
def ball (r : ℝ) : Set G := {x | x ∈ L.power A 4 ∧ T.q x ≤ r}

omit h in
theorem ball_mono {a b : ℝ} (le : a ≤ b) : T.ball a ⊆ T.ball b :=
  fun _ e => ⟨e.1,e.2.trans le⟩

theorem unit {r : ℝ} (hr : 0 ≤ r) : L.e ∈ T.ball r :=
  ⟨identity_mem h 4 (by decide) (by decide),T.zero.le.trans hr⟩

theorem inverse {r : ℝ} {a : G} (ha : a ∈ T.ball r) : L.inv a ∈ T.ball r :=
  ⟨inverse_power h ha.1 (by decide),(T.inv (pad h ha.1 (by decide) (by decide))).le.trans ha.2⟩

theorem symm {r : ℝ} (hr : 0 ≤ r) : L.Symmetric (T.ball r) :=
  ⟨T.unit h hr,fun _ ha => T.inverse h ha⟩

theorem binary {r s : ℝ} {a b : G} (ha : a ∈ T.ball r) (hb : b ∈ T.ball s)
    (budget : r+s ≤ 200) : L.total a b ∈ T.ball (r+s) := by
  have m := total_mul h ha.1 hb.1 (by decide)
  have bd := (T.add (pad h ha.1 (by decide) (by decide))
    (pad h hb.1 (by decide) (by decide)) m).trans (add_le_add ha.2 hb.2)
  exact ⟨T.detect (pad h (joined h ha.1 hb.1 (by decide) m) (by decide) (by decide))
    (bd.trans budget),bd⟩

theorem fold {r : ℝ} (hr : 0 ≤ r) (w : List G) (mem : ∀ a ∈ w, a ∈ T.ball r)
    (budget : (w.length:ℝ)*r ≤ 200) :
    L.val w ∈ T.ball (w.length*r) := by
  induction w with
  | nil => simpa [val] using T.unit h (r := 0) le_rfl
  | cons a w ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm] at budget ⊢
    exact T.binary h (mem a (by simp)) (ih (fun x hx => mem x (by simp [hx]))
      (by linarith)) budget

theorem product {r : ℝ} (hr : 0 ≤ r) (w : List G) (mem : ∀ a ∈ w, a ∈ T.ball r)
    (budget : (w.length:ℝ)*r ≤ 200) :
    L.Product w (L.val w) ∧ L.val w ∈ T.ball (w.length*r) := by
  refine ⟨controlled_product h (S := T.ball r) ?_ le_rfl mem,T.fold h hr w mem budget⟩
  intro u l m
  exact (T.fold h hr u m ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) hr).trans budget)).1

theorem domain {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (budget : (n:ℝ)*r ≤ 200) :
    L.Domain (T.ball r) n ∧ L.power (T.ball r) n ⊆ T.ball (n*r) := by
  constructor
  · rintro w ⟨l,m⟩
    exact ⟨_,(T.product h hr w m (by rwa [l])).1⟩
  · rintro a ⟨w,⟨l,m⟩,p⟩
    rw [← product_val p,← l]
    exact T.fold h hr w m (by rwa [l])

theorem power_ball {r : ℝ} {a : G} (ha : a ∈ T.ball r)
    {i : ℕ} (budget : (i:ℝ)*r ≤ 200) :
    L.val (List.replicate i a) ∈ T.ball (i*r) := by
  simpa only [List.length_replicate] using T.fold h ((T.nonneg a).trans ha.2)
    (List.replicate i a) (fun b hb => (List.mem_replicate.mp hb).2.symm ▸ ha)
    (by simpa)

theorem power_test {g : G} (p : Run L (L.power (T.ball 1) 100) g (testLength K)) :
    g ∈ T.ball 1 := by
  have pos := testLength_pos K
  have sub : L.power (T.ball 1) 100 ⊆ T.ball 100 := by
    simpa using (T.domain h (r := 1) (n := 100) zero_le_one (by norm_num)).2
  have run : Run L (T.ball 100) g (testLength K) := by
    intro i hi le
    obtain ⟨a,ha,e⟩ := p i hi le
    exact ⟨a,sub ha,e⟩
  obtain ⟨a,ha,e⟩ := run 1 le_rfl pos
  exact ⟨e.single L ▸ ha.1,(T.sharp pos run).trans_eq (div_self (by positivity))⟩

theorem conj_bound {u x : G} (hu : u ∈ T.ball 4) (hx : x ∈ T.ball 4) :
    conjugate L u x ∈ T.ball 12 :=
  T.ball_mono (by norm_num : (4:ℝ)+4+4 ≤ 12)
    (T.binary h (T.binary h hu hx (by norm_num)) (T.inverse h hu) (by norm_num))

theorem conjugate_power {u x : G} (hu : u ∈ T.ball 4) (hx : x ∈ T.ball 4)
    {i : ℕ} (powers : ∀ n ≤ i, L.val (List.replicate n x) ∈ T.ball 4) :
    L.val (List.replicate i (conjugate L u x)) =
      conjugate L u (L.val (List.replicate i x)) := by
  induction i with
  | zero =>
    change L.e = L.total (L.total u L.e) (L.inv u)
    rw [L.total_eq (L.right _),L.total_eq (L.rightInv _)]
  | succ i ih =>
    let y := L.val (List.replicate i x)
    have hy : y ∈ T.ball 4 := powers i (by omega)
    have nux := (T.binary h hu hx (by norm_num)).1
    have nuy := (T.binary h hu hy (by norm_num)).1
    have nc := (T.conj_bound h hu hx).1
    have nv := (T.inverse h hu).1
    rw [List.replicate_succ,List.replicate_succ]
    change L.total _ (L.val (List.replicate i (conjugate L u x))) =
      conjugate L u (L.total x y)
    rw [ih (fun n hn => powers n (by omega))]
    change L.total (conjugate L u x) (L.total (L.total u y) (L.inv u)) = _
    rw [← near_assoc h nc nuy nv,← near_assoc h nc hu.1 hy.1]
    unfold conjugate
    rw [undo_total h hu.1 nux,near_assoc h hu.1 hx.1 hy.1]

theorem conjugate_test {u x : G} (hu : u ∈ T.ball 4) {j : ℕ} (hj : 0 < j)
    (run : Run L (T.ball 4) x j) :
    conjugate L u x ∈ T.ball ((testLength K:ℝ)/j) := by
  have powers (i : ℕ) (hi : i ≤ j) : L.val (List.replicate i x) ∈ T.ball 4 := by
    by_cases z : i = 0
    · subst i; exact T.unit h (by norm_num)
    obtain ⟨a,ha,p⟩ := run i (by omega) hi
    rwa [product_val p]
  have hx : x ∈ T.ball 4 := by
    have a := powers 1 hj
    change L.total x L.e ∈ T.ball 4 at a
    rwa [L.total_eq (L.right _)] at a
  refine ⟨(T.conj_bound h hu hx).1,T.sharp hj (run_of_values h (S := T.ball 100)
    (fun _ hz => hz.1) ?_)⟩
  intro i _ hi
  rw [T.conjugate_power h hu hx (fun n le => powers n (le.trans hi))]
  exact T.ball_mono (by norm_num : (12:ℝ) ≤ 100) (T.conj_bound h hu (powers i hi))

def factors (M : ℕ) : Set G :=
  {z | ∃ u ∈ L.power (T.ball 1) 4, ∃ x, Run L (T.ball 1) x M ∧ conjugate L u x = z}

/-- The second power test, including all subproducts, for any target
number N of conjugated factors. -/
theorem product_test {N : ℕ} (hn : 0 < N) (w : List G) (len : w.length ≤ N)
    (mem : ∀ a ∈ w, a ∈ T.factors (testLength K * N)) :
    L.Product w (L.val w) ∧ L.val w ∈ T.ball 1 := by
  have hp := testLength_pos K
  have sub : L.power (T.ball 1) 4 ⊆ T.ball 4 := by
    simpa using (T.domain h (r := 1) (n := 4) zero_le_one (by norm_num)).2
  have each (a : G) (ha : a ∈ w) : a ∈ T.ball (N:ℝ)⁻¹ := by
    obtain ⟨u,hu,x,run,rfl⟩ := mem a ha
    have r : Run L (T.ball 4) x (testLength K * N) := by
      intro i lo hi
      obtain ⟨b,hb,p⟩ := run i lo hi
      exact ⟨b,T.ball_mono (by norm_num : (1:ℝ) ≤ 4) hb,p⟩
    apply T.ball_mono _ (T.conjugate_test h (sub hu) (Nat.mul_pos hp hn) r)
    rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)
  have cost : (w.length:ℝ)*(N:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact Nat.cast_le.mpr len
  obtain ⟨p,hp'⟩ := T.product h (by positivity) w each (cost.trans (by norm_num))
  exact ⟨p,T.ball_mono cost hp'⟩

end Tests
end BGT.Local.Paths

namespace BGT.Local.Paths
open Classical Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

theorem Tests.ball_finite (h : L.Covered K A) (T : Tests L A K) (r : ℝ) :
    (T.ball r).Finite :=
  (finite_window h).subset (fun _ hx => pad h hx.1 (by decide) (by decide))

theorem Tests.ball_size (h : L.Covered K A) (T : Tests L A K) {n : ℕ} (hn : 0 < n)
    {B : Finset G} (sub : T.ball (n:ℝ)⁻¹ ⊆ B) :
    A.card ≤ coverCount K n * B.card := by
  obtain ⟨F,small,size,close⟩ := T.dense n hn
  have pos : 0 < A.card := Finset.card_pos.mpr ⟨L.e,h.1.1⟩
  have fpos : F.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at size
    omega
  obtain ⟨t,ht⟩ := fpos
  have hi := letter (h.1.2 t (small ht)) h
  let f := fun s => L.total s (L.inv t)
  have m (s : G) (hs : s ∈ F) : L.mul s (L.inv t) (f s) :=
    total_mul h (letter (small hs) h) hi (by decide)
  have undo (s : G) (hs : s ∈ F) : L.total (f s) t = s :=
    undo_total h (pad h (letter (small ht) h) (by decide) (by decide))
      (pad h (letter (small hs) h) (by decide) (by decide))
  have inj : Set.InjOn f F := by
    intro x hx y hy e
    exact (undo x hx).symm.trans ((congrArg (fun z => L.total z t) e).trans (undo y hy))
  refine size.trans (Nat.mul_le_mul_left _ ?_)
  rw [← Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
  exact sub ⟨pad h (joined h (letter (small hs) h) hi (by decide) (m s hs))
    (by decide) (by decide),close s hs t ht _ (m s hs)⟩

/-- Both power tests, with a large finite symmetric witness obtained
directly from the approximate group and a uniform covering constant. -/
theorem power_tests (hK : 1 ≤ K.base) (h : L.Covered K A) :
    ∃ B : Finset G, L.Symmetric B ∧ A.card ≤ coverCount K 1 * B.card ∧
      L.Domain B 200 ∧ L.power B 200 ⊆ L.power A 4 ∧
      (∀ g, Run L (L.power B 100) g (testLength K) → g ∈ B) ∧
      ∀ N : ℕ, 0 < N → ∀ w : List G, w.length ≤ N →
        (∀ z ∈ w, ∃ u ∈ L.power B 4, ∃ x, Run L B x (testLength K*N) ∧ conjugate L u x = z) →
        L.Product w (L.val w) ∧ L.val w ∈ B := by
  obtain ⟨T⟩ := tests_exist hK h
  let B := (T.ball_finite h 1).toFinset
  have e : (B : Set G) = T.ball 1 := Set.Finite.coe_toFinset _
  have bound := T.ball_size h (n := 1) (by decide) (B := B) (by rw [e]; simp)
  have d := T.domain h zero_le_one (n := 200) (by norm_num)
  refine ⟨B,?_,bound,?_,?_,?_,?_⟩
  · rw [e]; exact T.symm h zero_le_one
  · rw [e]; exact d.1
  · rw [e]; exact fun _ hx => (d.2 hx).1
  · rw [e]
    intro g r
    exact show g ∈ (B : Set G) from e.symm ▸ T.power_test h r
  · rw [e]
    intro N pos w len mem
    obtain ⟨p,hp⟩ := T.product_test h pos w len mem
    exact ⟨p,show L.val w ∈ (B : Set G) from e.symm ▸ hp⟩
end BGT.Local.Paths
end

/- Vector -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]
variable (h : L.Covered K A)

def action (g : G) : Equiv.Perm (Window L A) :=
  if hg : g ∈ L.power A 12 then (extend_shift h hg).choose else 1

theorem action_ext {g : G} (hg : g ∈ L.power A 12) : Extends g (action h g) := by
  rw [action,dif_pos hg]
  exact (extend_shift h hg).choose_spec

theorem action_mul {x y z : G} (hx : x ∈ L.power A 12)
    (hy : y ∈ L.power A 12) (hz : z ∈ L.power A 12) (m : L.mul x y z)
    {v : Window L A → ℝ} (sv : Supported 36 v) :
    shift (action h z) *ᵥ v = shift (action h x) *ᵥ shift (action h y) *ᵥ v := by
  rw [shift_compose]
  apply shift_agree
  intro i hi
  have si := sv i hi
  have p := pad h si (n := 60) (by decide) (by decide)
  have a := action_ext h hy i p
  exact Subtype.ext (L.assoc m a (action_ext h hz i p)
    (action_ext h hx _ (pad h (joined h hy si (by decide) a) (by decide) (by decide))))

theorem action_zero {v : Window L A → ℝ} (sv : Supported 36 v) :
    shift (action h L.e) *ᵥ v = v := by
  have e := action_ext h (identity_mem h 12 (by decide) (by decide))
  have a : shift (action h L.e) *ᵥ v = shift 1 *ᵥ v := by
    apply shift_agree
    intro i hi
    exact Subtype.ext (L.unique (e i (pad h (sv i hi) (by decide) (by decide))) (L.left _))
  rw [a]
  funext i
  simp [shift_apply,pull_end]

theorem wide_delta {g : G} (hg : g ∈ L.power A 4) {v : Window L A → ℝ} (sv : Supported 36 v) :
    Supported 40 (delta (action h g) v) := by
  intro i nz
  by_cases z : v i = 0
  · have a := sv ((action h g).symm i) (fun e => nz (by simp [delta,z,e]))
    have m := action_ext h (pad h hg (by decide) (by decide)) _ (pad h a (by decide) (by decide))
    rw [Equiv.apply_symm_apply] at m
    exact joined h hg a (by decide) m
  exact pad h (sv i z) (by decide) (by decide)

/-- Transport the left difference across a probe. The right input
can already have been differenced once, hence the 40-fold domain. -/
theorem move_probe {g y : G} (hg : g ∈ L.power A 4) (hy : y ∈ L.power A 4)
    {v : Window L A → ℝ} (sv : Supported 40 v) :
    shift (action h y) *ᵥ shift (action h g) *ᵥ v =
      shift (action h (conjugate L y g)) *ᵥ shift (action h y) *ᵥ v := by
  have m := total_mul h hy hg (by decide)
  have p := joined h hy hg (by decide) m
  have a := total_mul h p (inverse_power h hy (by decide)) (by decide)
  have b : conjugate L y g ∈ L.power A 12 :=
    joined h p (inverse_power h hy (by decide)) (by decide) a
  have undo : L.mul (conjugate L y g) y (L.total y g) := by
    have r := total_mul h b hy (by decide)
    rwa [L.assoc a (L.leftInv y) r (L.right _)] at r
  rw [shift_compose,shift_compose]
  apply shift_agree
  intro i hi
  have si := sv i hi
  have e := action_ext h (pad h hg (by decide) (by decide))
  have f := action_ext h (pad h hy (by decide) (by decide))
  have si' := pad h si (n := 60) (by decide) (by decide)
  have u := e i si'
  have r := f i si'
  have q := total_mul h p si (by decide)
  have s := f _ (pad h (joined h hg si (by decide) u) (by decide) (by decide))
  have t := action_ext h b _ (pad h (joined h hy si (by decide) r) (by decide) (by decide))
  exact Subtype.ext ((L.assoc m u q s).symm.trans (L.assoc undo r q t))

namespace Model
variable (M : Model L A K)
abbrev Index := ↥(M.toTests.ball 1) × (Window L A → ℝ)

def coeff (g : G) (i : M.Index) : ℝ :=
  let v := M.P *ᵥ i.2
  (v ⬝ᵥ (shift (action h i.1.val) *ᵥ delta (action h g) v)) / normSq i.2

def vector (g : G) (i : Bool × M.Index) : ℝ :=
  M.coeff h (if i.1 then g else L.inv g) i.2

def length (g : G) : ℝ :=
  sSup (Set.range (fun i => |M.vector h g i|) ∪ {0})

theorem delta_bound {g : G} (hg : g ∈ L.power A 12) (x : Window L A → ℝ) :
    normSq (delta (action h g) (M.P *ᵥ x)) ≤ (M.q g * scale K)^2 * normSq x := by
  rw [← M.formula]
  exact op_delta.mp (gauge_bound (action_ext h hg)) x

theorem coeff_bound {g : G} (hg : g ∈ L.power A 12) (i : M.Index) :
    |M.coeff h g i| ≤ M.q g * scale K := by
  let v := M.P *ᵥ i.2
  let w := shift (action h i.1.val) *ᵥ delta (action h g) v
  have bd : normSq w ≤ (M.q g * scale K)^2 * normSq i.2 :=
    (shift_norm _ _).le.trans (M.delta_bound h hg i.2)
  have p := normalized_dot zero_le_one (mul_nonneg (M.nonneg g) (scale_pos K).le)
    (normSq_nonneg i.2) (normSq_nonneg i.2) (M.contract i.2) bd
  rwa [one_mul,show (normSq i.2+normSq i.2)/2 = normSq i.2 by ring] at p

theorem length_le {g : G} {c : ℝ} (hc : 0 ≤ c)
    (bd : ∀ i, |M.vector h g i| ≤ c) : M.length h g ≤ c := by
  refine csSup_le ⟨0,Or.inr rfl⟩ ?_
  rintro _ (⟨i,rfl⟩|rfl)
  · exact bd i
  exact hc

theorem coord_bound {g : G} (hg : g ∈ L.power A 12) (i : Bool × M.Index) :
    |M.vector h g i| ≤ M.q g * scale K := by
  unfold vector
  split
  · exact M.coeff_bound h hg _
  simpa only [M.inv hg] using M.coeff_bound h (inverse_power h hg (by decide)) i.2

theorem length_bound {g : G} (hg : g ∈ L.power A 12) :
    M.length h g ≤ M.q g * scale K :=
  M.length_le h (mul_nonneg (M.nonneg _) (scale_pos K).le) (M.coord_bound h hg)

theorem length_bdd {g : G} (hg : g ∈ L.power A 12) :
    BddAbove (Set.range (fun i => |M.vector h g i|) ∪ {0}) := by
  refine ⟨M.q g * scale K,?_⟩
  rintro _ (⟨i,rfl⟩|rfl)
  · exact M.coord_bound h hg _
  exact mul_nonneg (M.nonneg _) (scale_pos K).le

theorem length_nn {g : G} (hg : g ∈ L.power A 12) : 0 ≤ M.length h g :=
  le_csSup (M.length_bdd h hg) (.inr rfl)

theorem coord_le {g : G} (hg : g ∈ L.power A 12) (i : Bool × M.Index) :
    |M.vector h g i| ≤ M.length h g :=
  le_csSup (M.length_bdd h hg) (.inl ⟨i,rfl⟩)

theorem coeff_le {g : G} (hg : g ∈ L.power A 12) (i : M.Index) :
    |M.coeff h g i| ≤ M.length h g := M.coord_le h hg (true,i)

theorem length_inv {g : G} (hg : g ∈ L.power A 12) :
    M.length h (L.inv g) = M.length h g := by
  have le (x : G) (hx : x ∈ L.power A 12) : M.length h (L.inv x) ≤ M.length h x := by
    apply M.length_le h (M.length_nn h hx)
    rintro ⟨b,i⟩
    have a := M.coord_le h hx (!b,i)
    cases b <;> simpa [vector,inverse_of_left (L.rightInv x)] using a
  have a := le (L.inv g) (inverse_power h hg (by decide))
  rw [inverse_of_left (L.rightInv _)] at a
  exact le_antisymm (le g hg) a

end Model
end BGT.Local.Paths
end

/- Telescope -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]
variable (h : L.Covered K A)

omit [Fintype (Window L A)] in
include h in
theorem power_right {g : G} (hg : g ∈ L.power A 4) {i : ℕ}
    (prev : ∀ k ≤ i, L.val (List.replicate k g) ∈ L.power A 4) :
    L.mul (L.val (List.replicate i g)) g (L.val (List.replicate (i+1) g)) := by
  induction i with
  | zero =>
    change L.mul L.e g (L.total g L.e)
    rw [L.total_eq (L.right _)]
    exact L.left _
  | succ i ih =>
    have p := ih (fun k hk => prev k (by omega))
    have m := total_mul h hg (prev i (by omega)) (by decide)
    have r := total_mul h (prev _ le_rfl) hg (by decide)
    have q := total_mul h hg (prev _ le_rfl) (by decide)
    rw [List.replicate_succ (n := i+1),List.replicate_succ (n := i)]
    rw [List.replicate_succ] at r q p
    have e := L.assoc m p r q
    rw [e] at r
    exact r

def slope (K : Budget) : ℝ := 32 * testLength K / (scale K)^2

theorem slope_pos (K : Budget) : 0 < slope K := by
  have := scale_pos K
  have := testLength_pos K
  unfold slope
  positivity

namespace Model
variable (M : Model L A K)
variable {g y z : G}

theorem square_step (hg : g ∈ L.power A 4) (hy : y ∈ M.toTests.ball 1)
    (m : L.mul y g z) (x : Window L A → ℝ) :
    let v := M.P *ᵥ x
    normSq (delta (action h z) v) ≤ normSq (delta (action h y) v) +
      2 * M.length h g * normSq x := by
  let v := M.P *ᵥ x
  have gy := pad h hg (n := 12) (by decide) (by decide)
  have yy := pad h hy.1 (n := 12) (by decide) (by decide)
  have zy := pad h (joined h hy.1 hg (by decide) m) (n := 12) (by decide) (by decide)
  have eq : delta (action h z) v = delta (action h y) v +
      shift (action h y) *ᵥ delta (action h g) v := by
    simp only [← delta_apply,sub_mulVec,one_mulVec,mulVec_sub,
      action_mul h yy gy zy m (M.support x),sub_add_sub_cancel,v]
  have est : (v ⬝ᵥ (shift (action h y) *ᵥ delta (action h g) v)) ≤ M.length h g * normSq x := by
    rcases (normSq_nonneg x).eq_or_lt with e|p
    · have b := M.contract x
      rw [← e,mul_zero] at b
      have zero : v = 0 := by
        funext i
        have a := (single_le_sum (f := fun j => v j ^ 2) (by intros; positivity)
          (mem_univ i)).trans b
        exact (sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _)))
      rw [zero,zero_dotProduct,← e,mul_zero]
    exact (div_le_iff₀ p).mp ((le_abs_self _).trans (M.coeff_le h gy (⟨y,hy⟩,x)))
  dsimp only
  rw [delta_dot,delta_dot,eq,dotProduct_add]
  unfold v at est
  linarith only [est]

theorem square_bound (hz : z ∈ L.power A 12) {b : ℝ} (hb : 0 ≤ b)
    (bd : ∀ x, normSq (delta (action h z) (M.P *ᵥ x)) ≤ b * normSq x) :
    (M.q z * scale K)^2 ≤ b := by
  have op : OpSq ((1-shift (action h z))*M.P) ((Real.sqrt b)^2) := by
    rw [Real.sq_sqrt hb,op_delta]
    exact bd
  have q := gauge_of_op h M.support (action_ext h hz) (Real.sqrt_nonneg b) op
  rw [M.formula] at q
  exact (pow_le_pow_left₀ (mul_nonneg (M.nonneg z) (scale_pos K).le) q _).trans_eq
    (Real.sq_sqrt hb)

/-- Telescope the compressed coefficients at successive prefixes.
The bootstrap closes on the unit ball using the squared displacement. -/
theorem length_run (hg : g ∈ L.power A 4) {j : ℕ}
    (small : 2*(j:ℝ)*M.length h g ≤ (scale K)^2) :
    Run L (M.toTests.ball 1) g j := by
  let p := fun i => L.val (List.replicate i g)
  have hp := scale_pos K
  have nn := M.length_nn h (pad h hg (by decide) (by decide))
  have aux (i : ℕ) (le : i ≤ j) :
      p i ∈ M.toTests.ball 1 ∧ ∀ x, normSq (delta (action h (p i)) (M.P *ᵥ x)) ≤
        2*(i:ℝ)*M.length h g * normSq x := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      cases i with
      | zero =>
        refine ⟨M.toTests.unit h zero_le_one,?_⟩
        intro x
        change normSq (delta (action h L.e) _) ≤ _
        rw [← delta_apply,sub_mulVec,one_mulVec,action_zero h (M.support x)]
        simp [normSq]
      | succ i =>
        have prev (k : ℕ) (hk : k ≤ i) := (ih k (by omega) (by omega)).1
        have m : L.mul (p i) g (p (i+1)) :=
          power_right h hg (fun k hk => (prev k hk).1)
        have bound (x) : normSq (delta (action h (p (i+1))) (M.P *ᵥ x)) ≤
            2*(↑(i+1:ℕ):ℝ)*M.length h g * normSq x := by
          refine (M.square_step h hg (prev i le_rfl) m x).trans ?_
          rw [Nat.cast_succ]
          linarith only [(ih i (by omega) (by omega)).2 x]
        have hz := pad h (joined h (prev i le_rfl).1 hg (by decide) m) (n := 12)
          (by decide) (by decide)
        have b := M.square_bound h hz (by positivity) bound
        have e : (M.q (p (i+1))*scale K)^2 ≤ (scale K)^2 :=
          b.trans (le_trans (by gcongr : 2*(↑(i+1:ℕ):ℝ)*M.length h g ≤ 2*(j:ℝ)*M.length h g) small)
        have q : M.q (p (i+1)) ≤ 1 := by
          apply le_of_mul_le_mul_right _ hp
          rw [one_mul]
          exact le_of_sq_le_sq e hp.le
        exact ⟨⟨M.detect hz (q.trans (by norm_num)),q⟩,bound⟩
  exact run_of_values h (fun _ hz => hz.1) (fun i _ le => (aux i le).1)

theorem slope_bound (hg : g ∈ L.power A 4) {a : ℝ} (ha : a ≤ 12)
    (test : ∀ j : ℕ, 0 < j → Run L (M.toTests.ball 1) g j → a ≤ (testLength K:ℝ)/j) :
    a ≤ slope K * M.length h g := by
  have ht := M.length_nn h (pad h hg (by decide) (by decide))
  have hp := scale_pos K
  have tp := testLength_pos K
  have one : (1:ℝ) ≤ testLength K := by exact_mod_cast tp
  by_contra! fail
  have pos : 0 < a := (mul_nonneg (slope_pos K).le ht).trans_lt fail
  let j := ⌊(testLength K:ℝ)/a⌋₊+1
  have hj : 0 < j := Nat.succ_pos _
  have lt : (testLength K:ℝ)/a < j := by
    simpa [j] using Nat.lt_floor_add_one ((testLength K:ℝ)/a)
  have ub : (j:ℝ)*a ≤ 13*testLength K := by
    have b := (le_div_iff₀ pos).mp (Nat.floor_le (by positivity : 0 ≤ (testLength K:ℝ)/a))
    unfold j
    rw [Nat.cast_succ]
    linarith
  have small : 2*(j:ℝ)*M.length h g ≤ (scale K)^2 := by
    unfold slope at fail
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at fail
    apply le_of_mul_le_mul_right _ pos
    linarith only [fail,mul_le_mul_of_nonneg_right ub ht,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (testLength K)) ht]
  have b := (le_div_iff₀ (Nat.cast_pos.mpr hj)).mp (test j hj (M.length_run h hg small))
  linarith only [b,(div_lt_iff₀ pos).mp lt]

theorem linear_bound (hg : g ∈ M.toTests.ball 4) : M.q g ≤ slope K * M.length h g := by
  apply M.slope_bound h hg.1 (hg.2.trans (by norm_num))
  intro j hj r
  apply M.sharp hj
  intro i hi le
  obtain ⟨z,hz,p⟩ := r i hi le
  exact ⟨z,⟨hz.1,hz.2.trans (by norm_num)⟩,p⟩

theorem conjugate_bound (hg : g ∈ M.toTests.ball 4) (hy : y ∈ M.toTests.ball 4) :
    M.q (conjugate L y g) ≤ slope K * M.length h g := by
  apply M.slope_bound h hg.1 (M.toTests.conj_bound h hy hg).2
  intro j hj r
  apply (M.toTests.conjugate_test h hy hj _).2
  intro i hi le
  obtain ⟨z,hz,p⟩ := r i hi le
  exact ⟨z,M.toTests.ball_mono (by norm_num : (1:ℝ) ≤ 4) hz,p⟩

end Model
end BGT.Local.Paths
end

/- Defect -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]

def defect (K : Budget) := (slope K * scale K)^2

namespace Model
variable (h : L.Covered K A) (M : Model L A K)
variable {g y z : G}

theorem mixed_identity (hg : g ∈ L.power A 4) (hy : y ∈ L.power A 4) (m : L.mul g y z)
    (i : M.Index) :
    let v := M.P *ᵥ i.2
    let a := shift (action h i.1.val) *ᵥ delta (action h y) v
    let b := shift (action h (conjugate L i.1.val g)).symm *ᵥ v - v
    M.coeff h z i - M.coeff h g i - M.coeff h y i = (b ⬝ᵥ a) / normSq i.2 := by
  let v := M.P *ᵥ i.2
  have gx := pad h hg (n := 12) (by decide) (by decide)
  have yx := pad h hy (n := 12) (by decide) (by decide)
  have zx := pad h (joined h hg hy (by decide) m) (n := 12) (by decide) (by decide)
  have eq : delta (action h z) v - delta (action h g) v =
      shift (action h g) *ᵥ delta (action h y) v := by
    simp only [← delta_apply,sub_mulVec,one_mulVec,mulVec_sub,v,
      action_mul h gx yx zx m (M.support i.2),sub_sub_sub_cancel_left]
  have mov := move_probe h hg i.1.property.1 (wide_delta h hy (M.support i.2))
  dsimp only [coeff]
  rw [← sub_div,← dotProduct_sub,← mulVec_sub,eq,mov,adjoint_shift
    (action h (conjugate L i.1.val g)),← sub_div,sub_dotProduct]

theorem coeff_defect (hg : g ∈ M.toTests.ball 4) (hy : y ∈ M.toTests.ball 4) (m : L.mul g y z)
    (i : M.Index) :
    |M.coeff h z i - M.coeff h g i - M.coeff h y i| ≤
      defect K * M.length h g * M.length h y := by
  let v := M.P *ᵥ i.2
  let a := shift (action h i.1.val) *ᵥ delta (action h y) v
  let w := conjugate L i.1.val g
  let b := shift (action h w).symm *ᵥ v - v
  have hw := M.toTests.ball_mono (by norm_num : (1:ℝ) ≤ 4) i.1.property
  have p := M.toTests.conj_bound h hw hg
  have hp := (scale_pos K).le
  have ca := mul_nonneg (M.nonneg y) hp
  have cb := mul_nonneg (M.nonneg w) hp
  have bd : normSq b ≤ (M.q w * scale K)^2 * normSq i.2 := by
    rw [show b = shift (action h w).symm *ᵥ v - v by rfl,normSq_comm,delta_adjoint_norm]
    exact M.delta_bound h (pad h p.1 (by decide) (by decide)) _
  have ad : normSq a ≤ (M.q y * scale K)^2 * normSq i.2 :=
    (shift_norm _ _).le.trans (M.delta_bound h (pad h hy.1 (by decide) (by decide)) _)
  have t := normalized_dot cb ca (normSq_nonneg i.2) (normSq_nonneg i.2) bd ad
  rw [show (normSq i.2+normSq i.2)/2 = normSq i.2 by ring] at t
  rw [M.mixed_identity h hg.1 hy.1 m i]
  refine t.trans ?_
  have e := mul_le_mul_of_nonneg_right (M.conjugate_bound h hg hw) hp
  have f := mul_le_mul_of_nonneg_right (M.linear_bound h hy) hp
  exact (mul_le_mul e f ca (cb.trans e)).trans_eq (by unfold defect; ring)

/-- Both signs of the coefficient vector have quadratic additive error.
The negative sign uses the reversed binary product inside A⁸. -/
theorem vector_defect (hg : g ∈ M.toTests.ball 4) (hy : y ∈ M.toTests.ball 4) (m : L.mul g y z)
    (i : Bool × M.Index) :
    |M.vector h z i - M.vector h g i - M.vector h y i| ≤
      defect K * M.length h g * M.length h y := by
  unfold vector
  cases i.1 with
  | true => exact M.coeff_defect h hg hy m i.2
  | false =>
    have e := M.coeff_defect h (M.toTests.inverse h hy) (M.toTests.inverse h hg)
      (inv_mul_four h hg.1 hy.1 m) i.2
    rw [M.length_inv h (pad h hy.1 (by decide) (by decide)),
      M.length_inv h (pad h hg.1 (by decide) (by decide)),mul_right_comm,sub_right_comm] at e
    exact e

theorem length_mul (hg : g ∈ M.toTests.ball 4) (hy : y ∈ M.toTests.ball 4) (m : L.mul g y z) :
    M.length h z ≤ M.length h g + M.length h y + defect K * M.length h g * M.length h y := by
  have a := pad h hg.1 (n := 12) (by decide) (by decide)
  have b := pad h hy.1 (n := 12) (by decide) (by decide)
  have ng := M.length_nn h a
  have ny := M.length_nn h b
  have nd : 0 ≤ defect K := sq_nonneg _
  apply M.length_le h (by positivity)
  intro i
  obtain ⟨p,q⟩ := abs_le.mp (M.vector_defect h hg hy m i)
  obtain ⟨e,f⟩ := abs_le.mp (M.coord_le h a i)
  obtain ⟨u,v⟩ := abs_le.mp (M.coord_le h b i)
  exact abs_le.mpr ⟨by linarith only [p,e,u],by linarith only [q,f,v]⟩

end Model
end BGT.Local.Paths
end

/- Regular -/
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

def stretch (K : Budget) : ℝ := 1000000 * (1 + slope K + defect K)

theorem stretch_spec (K : Budget) :
    0 < stretch K ∧ 1000*slope K ≤ stretch K ∧ 1000000*defect K ≤ stretch K := by
  have a := slope_pos K
  have b : 0 ≤ defect K := sq_nonneg _
  unfold stretch
  constructor
  · positivity
  constructor <;> linarith

/-- Coefficient lengths normalized so that words of cost at most 200
remain in the unit ball of the first power tests. -/
structure Regular (L : Local G) (A : Finset G) (K : Budget) extends Tests L A K where
  I : Type
  v : G → I → ℝ
  t : G → ℝ
  nn : ∀ {g}, g ∈ L.power A 12 → 0 ≤ t g
  sym : ∀ {g}, g ∈ L.power A 12 → t (L.inv g) = t g
  lower : ∀ {g}, g ∈ toTests.ball 4 → 1000 * q g ≤ t g
  upper : ∀ {g}, g ∈ L.power A 12 → t g ≤ (stretch K * scale K) * q g
  coord : ∀ {g}, g ∈ L.power A 12 → ∀ i, |v g i| ≤ t g
  sup : ∀ {g c}, 0 ≤ c → (∀ i, |v g i| ≤ c) → t g ≤ c
  error : ∀ {g y z}, g ∈ toTests.ball 4 → y ∈ toTests.ball 4 → L.mul g y z →
    ∀ i, |v z i - v g i - v y i| ≤ t g * t y / 1000000
  normal : ∀ {g y}, g ∈ toTests.ball 4 → y ∈ toTests.ball 4 → t g = 0 →
    q (conjugate L y g) = 0

def Model.regular [Fintype (Window L A)] (h : L.Covered K A) (M : Model L A K) :
    Regular L A K := by
  have hp := (stretch_spec K).1
  have sl := (stretch_spec K).2.1
  have df := (stretch_spec K).2.2
  refine ⟨M.toTests,Bool × M.Index,fun g i => stretch K * M.vector h g i,
    fun g => stretch K * M.length h g,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun hg => mul_nonneg hp.le (M.length_nn h hg)
  · intro g hg
    rw [M.length_inv h hg]
  · intro g hg
    have a := M.linear_bound h hg
    have b := M.length_nn h (pad h hg.1 (by decide) (by decide))
    linarith only [a,mul_le_mul_of_nonneg_right sl b]
  · intro g hg
    exact (mul_le_mul_of_nonneg_left (M.length_bound h hg) hp.le).trans_eq (by ring)
  · intro g hg i
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (M.coord_le h hg i) hp.le
  · intro g c hc bd
    rw [mul_comm,← le_div_iff₀ hp]
    apply M.length_le h (by positivity)
    intro i
    rw [le_div_iff₀ hp,mul_comm,← abs_of_pos hp,← abs_mul]
    exact bd i
  · intro g y z hg hy m i
    have a := M.length_nn h (pad h hg.1 (by decide) (by decide))
    have b := M.length_nn h (pad h hy.1 (by decide) (by decide))
    rw [← mul_sub,← mul_sub,abs_mul,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left (M.vector_defect h hg hy m i) hp.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right df
      (show 0 ≤ stretch K * M.length h g * M.length h y by positivity)]
  · intro g y hg hy z
    have eq := (mul_eq_zero.mp z).resolve_left hp.ne'
    have a := M.conjugate_bound h hg hy
    rw [eq,mul_zero] at a
    exact le_antisymm a (M.nonneg _)

theorem regular_exists (hK : 1 ≤ K.base) (h : L.Covered K A) : Nonempty (Regular L A K) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨M⟩ := model_exists hK h
  exact ⟨M.regular h⟩

namespace Regular
variable (h : L.Covered K A) (R : Regular L A K)

def inner (a : ℝ) : Set G := {g | g ∈ R.toTests.ball 1 ∧ R.t g ≤ a}

theorem mono {a b : ℝ} (le : a ≤ b) : R.inner a ⊆ R.inner b :=
  fun _ e => ⟨e.1,e.2.trans le⟩

include h

theorem near {x : G} {a : ℝ} (hx : x ∈ R.inner a) : x ∈ L.power A 12 :=
  pad h hx.1.1 (by decide) (by decide)

theorem zero_t : R.t L.e = 0 := by
  have u := identity_mem h 12 (by decide) (by decide)
  exact le_antisymm ((R.upper u).trans_eq (by rw [R.zero,mul_zero])) (R.nn u)

theorem zero_v (i : R.I) : R.v L.e i = 0 := by
  have a := R.coord (identity_mem h 12 (by decide) (by decide)) i
  rw [R.zero_t h] at a
  exact abs_nonpos_iff.mp a

theorem unit {a : ℝ} (ha : 0 ≤ a) : L.e ∈ R.inner a :=
  ⟨R.toTests.unit h zero_le_one,(R.zero_t h).le.trans ha⟩

theorem inverse {a : ℝ} {x : G} (hx : x ∈ R.inner a) : L.inv x ∈ R.inner a :=
  ⟨R.toTests.inverse h hx.1,(R.sym (R.near h hx)).le.trans hx.2⟩

theorem symm {a : ℝ} (ha : 0 ≤ a) : L.Symmetric (R.inner a) :=
  ⟨R.unit h ha,fun _ e => R.inverse h e⟩

theorem length_mul {x y z : G} (hx : x ∈ R.toTests.ball 4) (hy : y ∈ R.toTests.ball 4)
    (m : L.mul x y z) :
    R.t z ≤ R.t x + R.t y + R.t x * R.t y / 1000000 := by
  have a := pad h hx.1 (n := 12) (by decide) (by decide)
  have b := pad h hy.1 (n := 12) (by decide) (by decide)
  have ng := R.nn a
  have ny := R.nn b
  apply R.sup (by positivity)
  intro i
  obtain ⟨p,q⟩ := abs_le.mp (R.error hx hy m i)
  obtain ⟨e,f⟩ := abs_le.mp (R.coord a i)
  obtain ⟨u,v⟩ := abs_le.mp (R.coord b i)
  exact abs_le.mpr ⟨by linarith only [p,e,u],by linarith only [q,f,v]⟩

omit h in
theorem four {x : G} {a : ℝ} (hx : x ∈ R.inner a) : x ∈ R.toTests.ball 4 :=
  R.toTests.ball_mono (by norm_num : (1:ℝ) ≤ 4) hx.1

theorem combine {x y z : G} {a b c : ℝ} (hx : x ∈ R.inner a) (hy : y ∈ R.inner b)
    (m : L.mul x y z) (le : a + b + a*b/1000000 ≤ c) (small : c ≤ 1000) :
    z ∈ R.inner c := by
  have p := R.toTests.binary h hx.1 hy.1 (by norm_num)
  rw [L.total_eq m] at p
  have q := R.toTests.ball_mono (by norm_num : (1:ℝ)+1 ≤ 4) p
  have nx := R.nn (R.near h hx)
  have ny := R.nn (R.near h hy)
  have ax := hx.2
  have ay := hy.2
  have na := nx.trans ax
  have t := (R.length_mul h (R.four hx) (R.four hy) m).trans
    (le_trans (by gcongr : R.t x + R.t y + R.t x * R.t y / 1000000 ≤ a+b+a*b/1000000) le)
  exact ⟨⟨p.1,by linarith only [R.lower q,t,small]⟩,t⟩

end Regular
end BGT.Local.Paths
end

/- Fibers -/
noncomputable section
namespace BGT.Local.Paths.Regular
open Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable (h : L.Covered K A) (R : Regular L A K)
include h

theorem inner_finite (a : ℝ) : (R.inner a).Finite :=
  (R.toTests.ball_finite h 1).subset (fun _ hx => hx.1)

theorem mul4 {a b : G} {r s : ℝ} (ha : a ∈ R.inner r) (hb : b ∈ R.inner s) :
    L.total a b ∈ R.toTests.ball 4 :=
  R.toTests.ball_mono (by norm_num : (1:ℝ)+1 ≤ 4) (R.toTests.binary h ha.1 hb.1 (by norm_num))

theorem vec_mul_zero {x y z : G} (hx : x ∈ R.toTests.ball 4) (hy : y ∈ R.toTests.ball 4)
    (m : L.mul x y z) (e : R.t y = 0) : R.v z = R.v x := by
  funext i
  have b := R.coord (pad h hy.1 (by decide) (by decide)) i
  rw [e] at b
  have d := R.error hx hy m i
  rw [abs_nonpos_iff.mp b,e,mul_zero,zero_div,sub_zero] at d
  exact sub_eq_zero.mp (abs_nonpos_iff.mp d)

theorem zero_mul_vec {x y z : G} (hx : x ∈ R.toTests.ball 4) (hy : y ∈ R.toTests.ball 4)
    (m : L.mul x y z) (e : R.t x = 0) : R.v z = R.v y := by
  funext i
  have b := R.coord (pad h hx.1 (by decide) (by decide)) i
  rw [e] at b
  have d := R.error hx hy m i
  rw [abs_nonpos_iff.mp b,e,zero_mul,zero_div,sub_zero] at d
  exact sub_eq_zero.mp (abs_nonpos_iff.mp d)

omit h in
theorem length_congr {x y : G} (hx : x ∈ L.power A 12) (hy : y ∈ L.power A 12)
    (e : R.v x = R.v y) : R.t x = R.t y := by
  apply le_antisymm
  · exact R.sup (R.nn hy) (fun i => by rw [e]; exact R.coord hy i)
  exact R.sup (R.nn hx) (fun i => by rw [← e]; exact R.coord hx i)

theorem zero_iff {a : G} {r : ℝ} (ha : a ∈ R.inner r) :
    a ∈ R.inner 0 ↔ R.t a = 0 :=
  ⟨fun z => le_antisymm z.2 (R.nn (R.near h ha)),fun e => ⟨ha.1,e.le⟩⟩

theorem small_of_vec {x y : G} (hx : x ∈ R.toTests.ball 4)
    (hy : y ∈ R.inner 1) (e : R.v x = R.v y) : x ∈ R.inner 1 := by
  have t := (R.length_congr (pad h hx.1 (by decide) (by decide)) (R.near h hy) e).le.trans hy.2
  exact ⟨⟨hx.1,by linarith only [R.lower hx,t]⟩,t⟩

theorem kernel_difference {x y z : G} (hx : x ∈ R.toTests.ball 4) (hy : y ∈ R.inner 1)
    (m : L.mul x y z ∨ L.mul y x z) (e : R.v z = R.v y) : x ∈ R.inner 0 := by
  have p := R.nn (pad h hx.1 (by decide) (by decide))
  have b : R.t x ≤ R.t x/1000000 := by
    apply R.sup (by positivity)
    intro i
    have d : |R.v x i| ≤ R.t x * R.t y / 1000000 := by
      rcases m with m|m
      · have d := R.error hx (R.four hy) m i
        rwa [e,sub_right_comm,sub_self,zero_sub,abs_neg] at d
      have d := R.error (R.four hy) hx m i
      rwa [e,sub_self,zero_sub,abs_neg,mul_comm (R.t y)] at d
    exact d.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right p hy.2) (by norm_num))
  exact ⟨⟨hx.1,by linarith only [R.lower hx,b]⟩,by linarith⟩

theorem cancel_right {x y : G} (hx : x ∈ L.power A 4) (hy : y ∈ L.power A 4) :
    L.mul (L.total x (L.inv y)) y x := by
  have z := total_mul h hx (inverse_power h hy (by decide)) (by decide)
  have m := total_mul h (joined h hx (inverse_power h hy (by decide)) (by decide) z) hy (by decide)
  rwa [undo_total h hy hx] at m

theorem cancel_left {x y : G} (hx : x ∈ L.power A 4) (hy : y ∈ L.power A 4) :
    L.mul y (L.total (L.inv y) x) x := by
  have z := total_mul h (inverse_power h hy (by decide)) hx (by decide)
  have m := total_mul h hy (joined h (inverse_power h hy (by decide)) hx (by decide) z) (by decide)
  rwa [← L.assoc (L.rightInv y) z (L.left _) m] at m

theorem diff_iff {x y : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1) :
    R.v x = R.v y ↔ L.total x (L.inv y) ∈ R.inner 0 := by
  have m := cancel_right h hx.1.1 hy.1.1
  have p := R.mul4 h hx (R.inverse h hy)
  exact ⟨R.kernel_difference h p hy (.inl m),fun z =>
    R.zero_mul_vec h p (R.four hy) m ((R.zero_iff h z).mp z)⟩

theorem inv_congr {x y : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1)
    (e : R.v x = R.v y) : R.v (L.inv x) = R.v (L.inv y) := by
  apply (R.diff_iff h (R.inverse h hx) (R.inverse h hy)).mpr
  rw [inverse_of_left (L.rightInv y)]
  exact R.kernel_difference h (R.mul4 h (R.inverse h hx) hy) hx
    (.inr (cancel_left h hy.1.1 hx.1.1)) e.symm

theorem mul_congr {x y a b : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1)
    (ha : a ∈ R.inner 1) (hb : b ∈ R.inner 1)
    (ex : R.v x = R.v a) (ey : R.v y = R.v b) :
    R.v (L.total x y) = R.v (L.total a b) := by
  have u := (R.diff_iff h hx ha).mp ex
  have v := R.kernel_difference h (R.mul4 h (R.inverse h hb) hy) hb
    (.inr (cancel_left h hy.1.1 hb.1.1)) ey
  have l := R.zero_mul_vec h (R.four u) (R.mul4 h ha hy)
    (total_mul h u.1.1 (R.mul4 h ha hy).1 (by decide)) ((R.zero_iff h u).mp u)
  rw [← near_assoc h u.1.1 ha.1.1 hy.1.1,undo_total h ha.1.1 hx.1.1] at l
  have r := R.vec_mul_zero h (R.mul4 h ha hb) (R.four v)
    (total_mul h (R.mul4 h ha hb).1 v.1.1 (by decide)) ((R.zero_iff h v).mp v)
  rw [near_assoc h ha.1.1 hb.1.1 v.1.1,L.total_eq (cancel_left h hy.1.1 hb.1.1)] at r
  exact l.trans r

theorem kernel_group : L.Subgroup (R.inner 0) := by
  refine ⟨R.symm h le_rfl,?_⟩
  intro x hx y hy
  have m := total_mul h hx.1.1 hy.1.1 (by decide)
  exact ⟨_,R.combine h hx hy m (by norm_num) (by norm_num),m⟩

theorem saturated :
    L.pair (R.inner 1) (R.inner 0) = R.inner 1 ∧
    L.pair (R.inner 0) (R.inner 1) = R.inner 1 := by
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨_,hx,_,hy,m⟩
      exact R.combine h hx hy m (by norm_num) (by norm_num)
    exact fun x hx => ⟨x,hx,L.e,R.unit h le_rfl,L.right x⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨_,hx,_,hy,m⟩
    exact R.combine h hx hy m (by norm_num) (by norm_num)
  exact fun x hx => ⟨L.e,R.unit h le_rfl,x,hx,L.left x⟩

theorem kernel_normal {a x z : G} (ha : a ∈ R.inner 20) (hx : x ∈ R.inner 0)
    (prod : L.Product [a,x,L.inv a] z) : z ∈ R.inner 0 := by
  have p := R.toTests.conj_bound h (R.four ha) (R.four hx)
  obtain ⟨v,b,hv,hb,m⟩ := prod.cut L [a,x] [L.inv a] rfl
  have e : L.total a x = v := by
    have eq := product_val hv
    change L.total a (L.total x L.e) = v at eq
    rwa [L.total_eq (L.right _)] at eq
  have eq : conjugate L a x = z := by
    rw [conjugate,e,← hb.single L]
    exact L.total_eq m
  have zero := R.normal (R.four hx) (R.four ha) ((R.zero_iff h hx).mp hx)
  rw [← eq]
  exact ⟨⟨p.1,zero.le.trans zero_le_one⟩,
    (R.upper (pad h p.1 (by decide) (by decide))).trans_eq (by rw [zero,mul_zero])⟩

end BGT.Local.Paths.Regular
end

/- Chain -/
noncomputable section
namespace BGT.Local.Paths.Regular
open Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable (h : L.Covered K A) (R : Regular L A K)
include h

theorem fold {a : ℝ} (ha : 0 ≤ a) (w : List G) (mem : ∀ x ∈ w, x ∈ R.inner a)
    (budget : (w.length:ℝ)*a ≤ 200) :
    L.val w ∈ R.inner (2*(w.length*a)) := by
  induction w with
  | nil => simpa [val] using R.unit h (a := 0) le_rfl
  | cons x w ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul] at budget ⊢
    have hx := mem x (by simp)
    have le : (w.length:ℝ)*a ≤ 200 := by linarith
    have hy := ih (fun y hy => mem y (by simp [hy])) le
    exact R.combine h hx hy (total_mul h hx.1.1 hy.1.1 (by decide))
      (by linarith only [ha,mul_le_mul_of_nonneg_left le ha]) (by linarith)

theorem product {a : ℝ} (ha : 0 ≤ a) (w : List G) (mem : ∀ x ∈ w, x ∈ R.inner a)
    (budget : (w.length:ℝ)*a ≤ 200) :
    L.Product w (L.val w) ∧ L.val w ∈ R.inner (2*(w.length*a)) := by
  refine ⟨controlled_product h (S := R.inner a) ?_ le_rfl mem,R.fold h ha w mem budget⟩
  intro u l m
  exact (R.fold h ha u m ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) ha).trans budget)).1.1

theorem domain {n : ℕ} (le : n ≤ 200) :
    L.Domain (R.inner 1) n ∧ L.power (R.inner 1) n ⊆ R.inner (2*n) := by
  have b : (n:ℝ) ≤ 200 := by exact_mod_cast le
  constructor
  · rintro w ⟨l,m⟩
    exact ⟨_,(R.product h zero_le_one w m (by rwa [l,mul_one])).1⟩
  · rintro a ⟨w,⟨l,m⟩,p⟩
    rw [← product_val p]
    simpa only [l,mul_one] using R.fold h zero_le_one w m (by rwa [l,mul_one])

theorem power_linear {a : ℝ} {g : G} {j : ℕ} (ha : 0 ≤ a) (hg : g ∈ R.inner a)
    (run : Run L (R.inner a) g j) (i : R.I) :
    |R.v (L.val (List.replicate j g)) i - j*R.v g i| ≤
      j*(R.t g*a/1000000) := by
  induction j with
  | zero =>
    change |R.v L.e i - (↑(0:ℕ):ℝ)*R.v g i| ≤ _
    simp [R.zero_v h]
  | succ j ih =>
    let y := L.val (List.replicate j g)
    have hy : y ∈ R.inner a := by
      by_cases z : j = 0
      · subst j; exact R.unit h ha
      obtain ⟨v,hv,p⟩ := run j (by omega) (by omega)
      unfold y
      rwa [product_val p]
    have m := total_mul h hg.1.1 hy.1.1 (by decide)
    have p := R.error (R.four hg) (R.four hy) m i
    have q := ih (fun k hk lk => run k hk (by omega))
    have b := mul_le_mul_of_nonneg_left hy.2 (R.nn (R.near h hg))
    rw [List.replicate_succ,Nat.cast_succ]
    change |R.v (L.total g y) i - ((j:ℝ)+1)*R.v g i| ≤ _
    change |R.v y i - (j:ℝ)*R.v g i| ≤ _ at q
    obtain ⟨u,v⟩ := abs_le.mp p
    obtain ⟨r,s⟩ := abs_le.mp q
    exact abs_le.mpr ⟨by linarith only [b,u,r],by linarith only [b,v,s]⟩

theorem sharpen {a : ℝ} {g : G} {j : ℕ} (ha : 0 ≤ a) (la : a ≤ 200) (hj : 0 < j)
    (run : Run L (R.inner a) g j) : g ∈ R.inner (2*a/j) := by
  obtain ⟨x,hx,p⟩ := run 1 le_rfl hj
  have hg : g ∈ R.inner a := p.single L ▸ hx
  obtain ⟨z,hz,q⟩ := run j hj le_rfl
  have nj : 0 < (j:ℝ) := by positivity
  have nt := R.nn (R.near h hg)
  have bd : R.t g ≤ (a + j*(R.t g*a/1000000))/j := by
    apply R.sup (by positivity)
    intro i
    have e := R.power_linear h ha hg run i
    rw [product_val q] at e
    have f := (R.coord (R.near h hz) i).trans hz.2
    rw [le_div_iff₀ nj,mul_comm,← abs_of_pos nj,← abs_mul,abs_of_pos nj]
    rw [abs_le] at e f ⊢
    constructor <;> linarith only [e.1,e.2,f.1,f.2]
  rw [le_div_iff₀ nj] at bd
  refine ⟨hg.1,(le_div_iff₀ nj).mpr ?_⟩
  have np := mul_nonneg nj.le nt
  linarith only [bd,np,mul_le_mul_of_nonneg_left la np]

theorem first_test {g : G} (run : Run L (L.power (R.inner 1) 100) g 1000) :
    g ∈ R.inner 1 := by
  have p : Run L (R.inner 200) g 1000 := by
    intro i hi le
    obtain ⟨z,hz,q⟩ := run i hi le
    exact ⟨z,R.mono (by norm_num : (2:ℝ)*(↑(100:ℕ):ℝ) ≤ 200)
      ((R.domain h (by decide : 100 ≤ 200)).2 hz),q⟩
  exact R.mono (by norm_num : (2:ℝ)*200/(↑(1000:ℕ):ℝ) ≤ 1)
    (R.sharpen h (by norm_num) le_rfl (by decide) p)

theorem conjugate_run {u g : G} (hu : u ∈ L.power (R.inner 1) 4)
    {j : ℕ} (hj : 0 < j) (run : Run L (R.inner 1) g j) :
    Run L (R.inner 18) (conjugate L u g) j := by
  have su := (R.domain h (by decide : 4 ≤ 200)).2 hu
  have pu := R.four su
  have inv := R.inverse h su
  obtain ⟨a,ha,pa⟩ := run 1 le_rfl hj
  have hg : g ∈ R.inner 1 := pa.single L ▸ ha
  have powers (i : ℕ) (le : i ≤ j) : L.val (List.replicate i g) ∈ R.inner 1 := by
    by_cases e : i = 0
    · subst i; exact R.unit h zero_le_one
    obtain ⟨z,hz,q⟩ := run i (by omega) le
    rwa [product_val q]
  refine run_of_values h (fun _ hz => hz.1.1) ?_
  intro i _ le
  rw [R.toTests.conjugate_power h pu (R.four hg) (fun n hn => R.four (powers n (hn.trans le)))]
  have hx := powers i le
  have b := R.combine h su hx (total_mul h su.1.1 hx.1.1 (by decide))
    (by norm_num : (2:ℝ)*(↑(4:ℕ):ℝ)+1+2*↑(4:ℕ)*1/1000000 ≤ 9.1) (by norm_num)
  exact R.combine h b inv (total_mul h b.1.1 inv.1.1 (by decide)) (by norm_num) (by norm_num)

def factors (M : ℕ) : Set G :=
  {z | ∃ u ∈ L.power (R.inner 1) 4, ∃ x, Run L (R.inner 1) x M ∧ conjugate L u x = z}

theorem conjugate_count {N M : ℕ} (hm : 0 < M) (count : 72*N ≤ M) (w : List G)
    (len : w.length ≤ N) (mem : ∀ z ∈ w, z ∈ R.factors M) :
    L.Product w (L.val w) ∧ L.val w ∈ R.inner 1 := by
  have each (z : G) (hz : z ∈ w) : z ∈ R.inner (2*18/M) := by
    obtain ⟨u,hu,x,run,rfl⟩ := mem z hz
    exact R.sharpen h (by norm_num) (by norm_num) hm (R.conjugate_run h hu hm run)
  have e : (72:ℝ)*w.length ≤ M := by exact_mod_cast (Nat.mul_le_mul_left 72 len).trans count
  have small : 2*((w.length:ℝ)*(2*18/(M:ℝ))) ≤ 1 := by field_simp; linarith
  obtain ⟨p,hp⟩ := R.product h (by positivity) w each (by linarith)
  exact ⟨p,R.mono small hp⟩

end BGT.Local.Paths.Regular
end

/- Quotient -/
noncomputable section
namespace BGT.Local.Paths
open Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

theorem cancellative_four (h : L.Covered K A) {V : Set G} (sub : V ⊆ L.power A 4) :
    L.Cancellative V := by
  constructor
  · intro a ha b _ c _ z hz p q
    have a12 := pad h (sub ha) (n := 12) (by decide) (by decide)
    have z60 := pad h (sub hz) (n := 72) (by decide) (by decide)
    exact L.unique (cancel_shift h a12 z60 p) (cancel_shift h a12 z60 q)
  constructor
  · intro a ha b _ c _ z hz p q
    have r := total_mul h (sub hz) (inverse_power h (sub ha) (by decide)) (by decide)
    exact (L.assoc p (L.rightInv a) r (L.right _)).symm.trans
      (L.assoc q (L.rightInv a) r (L.right _))
  intro a ha b hb x _ y _ m n
  exact L.unique (inv_mul_four h (sub ha) (sub hb) m) n

namespace Regular
variable (h : L.Covered K A) (R : Regular L A K)

abbrev Class := {c : R.I → ℝ // ∃ g ∈ R.inner 1, R.v g = c}

def rep (a : R.Class) : G := a.property.choose

theorem rep_mem (a : R.Class) : R.rep a ∈ R.inner 1 := a.property.choose_spec.1
theorem rep_vec (a : R.Class) : R.v (R.rep a) = a.val := a.property.choose_spec.2

def pi (x : G) : R.Class :=
  if hx : x ∈ R.inner 1 then ⟨R.v x,x,hx,rfl⟩
  else ⟨R.v L.e,L.e,R.unit h zero_le_one,rfl⟩

theorem pi_val {x : G} (hx : x ∈ R.inner 1) : (R.pi h x).val = R.v x := by
  rw [pi,dif_pos hx]

theorem pi_rep (a : R.Class) : R.pi h (R.rep a) = a :=
  Subtype.ext ((R.pi_val h (R.rep_mem a)).trans (R.rep_vec a))

include h in
theorem class_finite : Finite R.Class := by
  have b := R.inner_finite h 1
  have : Fintype (R.inner 1) := b.fintype
  let f : R.Class → ↥(R.inner 1) := fun x => ⟨R.rep x,R.rep_mem x⟩
  refine Finite.of_injective f ?_
  intro x y e
  apply Subtype.ext
  rw [← R.rep_vec x,← R.rep_vec y,show R.rep x = R.rep y from congrArg Subtype.val e]

def mult (a b c : R.Class) : Prop :=
  R.v (L.total (R.rep a) (R.rep b)) = c.val

def flipClass (a : R.Class) : R.Class := R.pi h (L.inv (R.rep a))

theorem flip_pi {x : G} (hx : x ∈ R.inner 1) :
    R.flipClass h (R.pi h x) = R.pi h (L.inv x) := by
  apply Subtype.ext
  rw [flipClass,pi_val h R (R.inverse h (R.rep_mem _)),pi_val h R (R.inverse h hx)]
  exact R.inv_congr h (R.rep_mem _) hx ((R.rep_vec _).trans (R.pi_val h hx))

theorem mult_iff {x y : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1) (c : R.Class) :
    R.mult (R.pi h x) (R.pi h y) c ↔ R.v (L.total x y) = c.val := by
  unfold mult
  rw [R.mul_congr h (R.rep_mem _) (R.rep_mem _) hx hy
    ((R.rep_vec _).trans (R.pi_val h hx)) ((R.rep_vec _).trans (R.pi_val h hy))]

theorem descend {x y z : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1)
    (hz : z ∈ R.inner 1) (m : L.mul x y z) : R.mult (R.pi h x) (R.pi h y) (R.pi h z) := by
  rw [R.mult_iff h hx hy,L.total_eq m,R.pi_val h hz]

theorem lift {x y : G} {c : R.Class} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1)
    (m : R.mult (R.pi h x) (R.pi h y) c) :
    ∃ z ∈ R.inner 1, R.pi h z = c ∧ L.mul x y z := by
  have e := (R.mult_iff h hx hy c).mp m
  have hz := R.small_of_vec h (R.mul4 h hx hy) (R.rep_mem c) (e.trans (R.rep_vec c).symm)
  exact ⟨_,hz,Subtype.ext ((R.pi_val h hz).trans e),total_mul h hx.1.1 hy.1.1 (by decide)⟩

theorem lift_rep {a b c : R.Class} (m : R.mult a b c) :
    ∃ z ∈ R.inner 1, R.pi h z = c ∧ L.mul (R.rep a) (R.rep b) z :=
  R.lift h (R.rep_mem a) (R.rep_mem b) (by rwa [R.pi_rep,R.pi_rep])

def quotient : Local R.Class where
  e := R.pi h L.e
  inv := R.flipClass h
  mul := R.mult
  unique := fun m n => Subtype.ext (Eq.trans (Eq.symm m) n)
  assoc := by
    intro a b c ab bc x y p q r s
    obtain ⟨u,hu,eu,mu⟩ := R.lift_rep h p
    obtain ⟨v,hv,ev,mv⟩ := R.lift_rep h q
    obtain ⟨w,_,ew,mw⟩ := R.lift h hu (R.rep_mem c) (c := x) (by rwa [eu,R.pi_rep])
    obtain ⟨t,_,et,mt⟩ := R.lift h (R.rep_mem a) hv (c := y) (by rwa [ev,R.pi_rep])
    exact ew.symm.trans ((congrArg (R.pi h) (L.assoc mu mv mw mt)).trans et)
  left := by
    intro a
    have p := R.descend h (R.unit h zero_le_one) (R.rep_mem a) (R.rep_mem a) (L.left _)
    rwa [R.pi_rep] at p
  right := by
    intro a
    have p := R.descend h (R.rep_mem a) (R.unit h zero_le_one) (R.rep_mem a) (L.right _)
    rwa [R.pi_rep] at p
  leftInv := by
    intro a
    have p := R.descend h (R.inverse h (R.rep_mem a)) (R.rep_mem a) (R.unit h zero_le_one)
      (L.leftInv _)
    rw [R.pi_rep] at p
    exact p
  rightInv := by
    intro a
    have p := R.descend h (R.rep_mem a) (R.inverse h (R.rep_mem a)) (R.unit h zero_le_one)
      (L.rightInv _)
    rw [R.pi_rep] at p
    exact p

theorem quotient_cancel : (R.quotient h).Cancellative Set.univ := by
  have undo {a b c : R.Class} (p : R.mult a b c) :
      R.mult (R.flipClass h a) c b ∧ R.mult c (R.flipClass h b) a ∧
        R.mult (R.flipClass h b) (R.flipClass h a) (R.flipClass h c) := by
    obtain ⟨z,hz,ez,m⟩ := R.lift_rep h p
    have ha := R.rep_mem a
    have hb := R.rep_mem b
    have ia := R.inverse h ha
    have ib := R.inverse h hb
    have iz := R.inverse h hz
    have s := cancel_shift h (R.near h ha) (pad h hz.1.1 (by decide) (by decide)) m
    have q := total_mul h hz.1.1 ib.1.1 (by decide)
    have e := L.assoc m (L.rightInv _) q (L.right _)
    rw [e] at q
    have u := R.descend h ia hz hb s
    have v := R.descend h hz ib ha q
    have w := R.descend h ib ia iz (inv_mul_four h ha.1.1 hb.1.1 m)
    rw [ez,R.pi_rep] at u v
    rw [← R.flip_pi h hz,ez] at w
    exact ⟨u,v,w⟩
  refine ⟨?_,?_,?_⟩
  · intro a _ b _ c _ z _ p q
    exact (R.quotient h).unique (undo p).1 (undo q).1
  · intro a _ b _ c _ z _ p q
    exact (R.quotient h).unique (undo p).2.1 (undo q).2.1
  intro a _ b _ x _ y _ p q
  exact (R.quotient h).unique (undo p).2.2 q

/-- The window, normal subgroup, and quotient product graph required
by Definition 2.9. Classes are represented by their coefficient vectors. -/
def quotientData : L.QuotientData R.Class where
  H := (R.inner_finite h 0).toFinset
  V := R.inner 20
  W := R.inner 1
  groupH := by rw [Set.Finite.coe_toFinset]; exact R.kernel_group h
  inW := by rw [Set.Finite.coe_toFinset]; exact R.mono zero_le_one
  inV := R.mono (by norm_num)
  symV := R.symm h (by norm_num)
  symW := R.symm h zero_le_one
  cancel := cancellative_four h (fun _ hx => hx.1.1)
  normal := by
    intro a ha x hx z _ p
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact R.kernel_normal h ha hx p
  six := by
    have d := R.domain h (by decide : 6 ≤ 200)
    exact ⟨d.1,d.2.trans (R.mono (by norm_num))⟩
  saturated := by rw [Set.Finite.coe_toFinset]; exact R.saturated h
  quotient := R.quotient h
  qcancel := R.quotient_cancel h
  π := R.pi h
  onto := fun a => ⟨_,R.rep_mem a,R.pi_rep h a⟩
  identity := rfl
  inverse := fun _ hx => (R.flip_pi h hx).symm
  fibers := by
    intro x hx y hy
    rw [Subtype.ext_iff,R.pi_val h hx,R.pi_val h hy,R.diff_iff h hx hy]
    simp only [Set.Finite.mem_toFinset]
    exact ⟨fun p => ⟨_,p,total_mul h hx.1.1 (R.inverse h hy).1.1 (by decide)⟩,
      fun ⟨_,p,m⟩ => (L.total_eq m).symm ▸ p⟩
  graph := by
    intro a b c
    constructor
    · intro m
      obtain ⟨z,hz,ez,p⟩ := R.lift_rep h m
      exact ⟨_,R.rep_mem a,_,R.rep_mem b,z,hz,R.pi_rep h a,R.pi_rep h b,ez,p⟩
    rintro ⟨x,hx,y,hy,z,hz,rfl,rfl,rfl,m⟩
    exact R.descend h hx hy hz m

end Regular
end BGT.Local.Paths
end

/- FirstChart -/
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} {L : Local G}

/-- Before any central quotient we have a stronger binary estimate. -/
structure Initial (L : Local G) where
  finite : Finite G
  cancel : L.Cancellative Set.univ
  I : Type
  v : G → I → ℝ
  d : G → ℝ
  nn : ∀ x, 0 ≤ d x
  zero : ∀ x, d x = 0 ↔ x = L.e
  inv : ∀ x, d (L.inv x) = d x
  coord : ∀ x i, |v x i| ≤ d x
  sup : ∀ x c, 0 ≤ c → (∀ i, |v x i| ≤ c) → d x ≤ c
  binary : ∀ {x y}, d x + d y ≤ 5 → L.mul x y (L.total x y)
  error : ∀ {x y z}, L.mul x y z → ∀ i, |v z i - v x i - v y i| ≤ d x * d y / 1000000

namespace Initial
variable (C : Initial L)

theorem bound {x y z : G} (m : L.mul x y z) :
    C.d z ≤ C.d x + C.d y + C.d x * C.d y / 1000000 := by
  have a := C.nn x
  have b := C.nn y
  apply C.sup _ _ (by positivity)
  intro i
  obtain ⟨p,q⟩ := abs_le.mp (C.error m i)
  obtain ⟨e,f⟩ := abs_le.mp (C.coord x i)
  obtain ⟨u,v⟩ := abs_le.mp (C.coord y i)
  exact abs_le.mpr ⟨by linarith only [p,e,u],by linarith only [q,f,v]⟩

theorem word (w : List G) (le : weightSum C.d w ≤ 1) :
    C.d (L.val w) ≤ 2*weightSum C.d w ∧
    ∀ i, |C.v (L.val w) i - weightSum (fun x => C.v x i) w| ≤ (weightSum C.d w)^2/1000 := by
  induction w with
  | nil =>
    have e := (C.zero L.e).mpr rfl
    simp [val,e,fun i => abs_nonpos_iff.mp ((C.coord _ i).trans_eq e)]
  | cons x w ih =>
    rw [weightSum_cons] at le ⊢
    have nx := C.nn x
    have ny := weightSum_nn C.nn w
    obtain ⟨b,est⟩ := ih (by linarith)
    have m := C.binary (x := x) (y := L.val w) (by linarith)
    have bd := mul_le_mul_of_nonneg_left b nx
    constructor
    · change C.d (L.total x (L.val w)) ≤ _
      refine (C.bound m).trans ?_
      nlinarith
    intro i
    rw [weightSum_cons]
    change |C.v (L.total x (L.val w)) i - _| ≤ _
    obtain ⟨p,q⟩ := abs_le.mp (C.error m i)
    obtain ⟨u,v⟩ := abs_le.mp (est i)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg nx ny]

theorem bracket (x y : G) (le : C.d x + C.d y ≤ 1/10) :
    ∃ z, L.mul (L.total y x) z (L.total x y) ∧ C.d z ≤ C.d x * C.d y := by
  let a := L.total y x
  let b := L.total x y
  let z := L.total (L.inv a) b
  have nx := C.nn x
  have ny := C.nn y
  have p := C.binary (x := y) (y := x) (by linarith)
  have q := C.binary (x := x) (y := y) (by linarith)
  have na : C.d a ≤ 1/5 := (C.bound p).trans (by nlinarith)
  have nb : C.d b ≤ 1/5 := (C.bound q).trans (by nlinarith)
  have r : L.mul (L.inv a) b z := C.binary (by rw [C.inv]; linarith)
  have nz := C.nn z
  have s := C.bound r
  rw [C.inv] at s
  have t := C.binary (x := a) (y := z) (by nlinarith [C.nn a,C.nn b])
  rw [← L.assoc (L.rightInv a) r (L.left b) t] at t
  refine ⟨z,t,?_⟩
  have u : C.d z ≤ 2*C.d x*C.d y/1000000 + C.d a*C.d z/1000000 := by
    have := C.nn a
    apply C.sup _ _ (by positivity)
    intro i
    obtain ⟨a1,a2⟩ := abs_le.mp (C.error p i)
    obtain ⟨b1,b2⟩ := abs_le.mp (C.error q i)
    obtain ⟨c1,c2⟩ := abs_le.mp (C.error t i)
    unfold a b at c1 c2
    unfold a
    rw [abs_le]
    constructor <;> linarith only [a1,a2,b1,b2,c1,c2]
  linarith only [u,mul_le_mul_of_nonneg_right na nz,nz]

def chart : Chart L where
  finite := C.finite
  cancel := C.cancel
  I := C.I
  v := C.v
  d := C.d
  nn := C.nn
  zero := C.zero
  inv := C.inv
  coord := C.coord
  sup := C.sup
  binary := C.binary
  estimate := fun w le => (C.word w le).2
  bracket := C.bracket

end Initial

namespace Paths.Regular
variable {A : Finset G} {K : Budget} (h : L.Covered K A) (R : Regular L A K)

def size (x : R.Class) := 10 * R.t (R.rep x)

theorem size_pi {x : G} (hx : x ∈ R.inner 1) : R.size (R.pi h x) = 10 * R.t x := by
  rw [size,R.length_congr (R.near h (R.rep_mem _)) (R.near h hx)
    ((R.rep_vec _).trans (R.pi_val h hx))]

include h in
theorem size_nn (x : R.Class) : 0 ≤ R.size x :=
  mul_nonneg (by norm_num) (R.nn (R.near h (R.rep_mem x)))

theorem size_zero (x : R.Class) : R.size x = 0 ↔ x = (R.quotient h).e := by
  constructor
  · intro e
    unfold size at e
    have z := (mul_eq_zero.mp e).resolve_left (by norm_num)
    apply Subtype.ext
    change x.val = (R.pi h L.e).val
    rw [R.pi_val h (R.unit h zero_le_one),← R.rep_vec x]
    funext i
    exact (abs_nonpos_iff.mp ((R.coord (R.near h (R.rep_mem x)) i).trans_eq z)).trans
      (R.zero_v h i).symm
  rintro rfl
  change R.size (R.pi h L.e) = _
  rw [R.size_pi h (R.unit h zero_le_one),R.zero_t h,mul_zero]

theorem size_binary {x y : R.Class} (le : R.size x + R.size y ≤ 5) :
    (R.quotient h).mul x y ((R.quotient h).total x y) := by
  have hx := R.rep_mem x
  have hy := R.rep_mem y
  have nx := R.nn (R.near h hx)
  have ny := R.nn (R.near h hy)
  unfold size at le
  have ax : R.rep x ∈ R.inner (1/2) := ⟨hx.1,by linarith⟩
  have ay : R.rep y ∈ R.inner (1/2) := ⟨hy.1,by linarith⟩
  have m := total_mul h hx.1.1 hy.1.1 (by decide)
  have b := R.combine h (c := 1) (show R.rep x ∈ R.inner (R.t (R.rep x)) from ⟨hx.1,le_rfl⟩)
    (show R.rep y ∈ R.inner (R.t (R.rep y)) from ⟨hy.1,le_rfl⟩) m
    (by nlinarith [ax.2,ay.2]) (by norm_num)
  have r := R.descend h hx hy b m
  rw [R.pi_rep,R.pi_rep] at r
  rw [(R.quotient h).total_eq r]
  exact r

def initial : Initial (R.quotient h) where
  finite := R.class_finite h
  cancel := R.quotient_cancel h
  I := R.I
  v := fun x i => 10*x.val i
  d := R.size
  nn := R.size_nn h
  zero := R.size_zero h
  inv := by
    intro x
    change R.size (R.pi h (L.inv (R.rep x))) = _
    rw [R.size_pi h (R.inverse h (R.rep_mem _)),R.sym (R.near h (R.rep_mem _))]
    rfl
  coord := by
    intro x i
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10),← R.rep_vec x]
    exact mul_le_mul_of_nonneg_left (R.coord (R.near h (R.rep_mem x)) i) (by norm_num)
  sup := by
    intro x c hc b
    change 10*R.t (R.rep x) ≤ c
    rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 10)]
    apply R.sup (by positivity)
    intro i
    rw [R.rep_vec,le_div_iff₀ (by norm_num : (0:ℝ) < 10),mul_comm]
    simpa [abs_mul] using b i
  binary := R.size_binary h
  error := by
    intro x y z m i
    obtain ⟨a,ha,ea,p⟩ := R.lift_rep h m
    have e := R.error (R.four (R.rep_mem x)) (R.four (R.rep_mem y)) p i
    rw [← ea,R.pi_val h ha,← R.rep_vec x,← R.rep_vec y,← mul_sub,← mul_sub,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 10)]
    have nx := R.nn (R.near h (R.rep_mem x))
    have ny := R.nn (R.near h (R.rep_mem y))
    unfold size
    linarith only [e,mul_nonneg nx ny]

def chart : Chart (R.quotient h) := (R.initial h).chart

end Paths.Regular
end BGT.Local
end

/- Packing -/
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} {L : Local G}

namespace Chart
variable (C : Chart L)
def dist (x y : G) := C.d (L.total (L.inv x) y)

def Packed (a s : ℝ) {α : Type} (f : α → G) : Prop :=
  (∀ i, C.d (f i) ≤ a) ∧ ∀ i j, C.dist (f i) (f j) < s → i = j

def HalfPacking (P : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/10 → ∀ {α : Type} [Fintype α] (f : α → G),
    C.Packed a (a/2) f → Fintype.card α ≤ P

theorem pair_error {x y : G} (le : C.d x + C.d y ≤ 1) (i : C.I) :
    |C.v (L.total x y) i - C.v x i - C.v y i| ≤ (C.d x + C.d y)^2 / 1000 := by
  rw [sub_sub]
  simpa [val,L.total_eq (L.right y)] using C.estimate [x,y] (by simpa) i

theorem inv_error (x : G) (le : 2*C.d x ≤ 1) (i : C.I) :
    |C.v (L.inv x) i + C.v x i| ≤ (2*C.d x)^2/1000 := by
  have b := C.pair_error (x := L.inv x) (y := x) (by rw [C.inv]; linarith) i
  rw [L.total_eq (L.leftInv _),C.zero_v,sub_sub,zero_sub,abs_neg,C.inv,← two_mul] at b
  exact b

theorem dist_small {a : ℝ} (pos : 0 < a) (le : a ≤ 1/10) {x y : G}
    (hx : C.d x ≤ a) (hy : C.d y ≤ a)
    (close : ∀ i, |C.v x i - C.v y i| ≤ a/4) : C.dist x y < a/2 := by
  refine lt_of_le_of_lt (C.sup _ (a/3) (by positivity) ?_) (by linarith)
  intro i
  have b := C.pair_error (x := L.inv x) (y := y) (by rw [C.inv]; linarith) i
  rw [C.inv] at b
  have nx := C.nn x
  have ny := C.nn y
  have e := pow_le_pow_left₀ (add_nonneg nx ny) (add_le_add hx hy) 2
  obtain ⟨p,q⟩ := abs_le.mp b
  obtain ⟨r,s⟩ := abs_le.mp (C.inv_error x (by linarith) i)
  obtain ⟨u,v⟩ := abs_le.mp (close i)
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left le pos.le]

theorem amplify {a : ℝ} (pos : 0 < a) (le : a ≤ 1/10) {x y : G}
    (hx : C.d x ≤ a) (hy : C.d y ≤ a)
    {k : ℕ} (low : 1/20 ≤ (k:ℝ)*a) (high : (k:ℝ)*a ≤ 1/10)
    (close : ∀ i, |C.v (L.val (List.replicate k x)) i -
      C.v (L.val (List.replicate k y)) i| ≤ 1/200) :
    C.dist x y < a/2 := by
  apply C.dist_small pos le hx hy
  intro i
  have p (z : G) (hz : C.d z ≤ a) :
      |C.v (L.val (List.replicate k z)) i - k*C.v z i| ≤ 1/100000 := by
    have d := (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k)).trans high
    have b := C.estimate (List.replicate k z) (by rw [weightSum_replicate]; linarith) i
    rw [weightSum_replicate,weightSum_replicate] at b
    exact b.trans (by nlinarith [pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) (C.nn z)) d 2])
  have kp : 0 < (k:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (k:ℝ)*a) pos.le
  apply le_of_mul_le_mul_left _ kp
  rw [← abs_of_pos kp,← abs_mul,abs_of_pos kp,abs_le]
  obtain ⟨b,c⟩ := abs_le.mp (p x hx)
  obtain ⟨d,e⟩ := abs_le.mp (p y hy)
  obtain ⟨s,t⟩ := abs_le.mp (close i)
  constructor <;> linarith

theorem amplify_family {a : ℝ} (pos : 0 < a) (le : a ≤ 1/10)
    {α : Type} {f : α → G} (p : C.Packed a (a/2) f) :
    ∃ g : α → G, (∀ i, C.d (g i) ≤ 1/5) ∧
      ∀ i j, (∀ k, |C.v (g i) k - C.v (g j) k| ≤ 1/200) → i = j := by
  let k := ⌊(1/10:ℝ)/a⌋₊
  have b : 1 ≤ (1/10:ℝ)/a := (one_le_div pos).mpr le
  have hi : (k:ℝ)*a ≤ 1/10 := (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have hk : 1 ≤ k := Nat.le_floor (by simpa using b)
  have l : 1/10 < ((k:ℝ)+1)*a := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have u := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ k by exact_mod_cast hk) pos.le
  have lo : 1/20 ≤ (k:ℝ)*a := by linarith
  refine ⟨fun i => L.val (List.replicate k (f i)),?_,fun i j e =>
    p.2 i j (C.amplify pos le (p.1 i) (p.1 j) lo hi e)⟩
  intro i
  have d := (mul_le_mul_of_nonneg_left (p.1 i) (Nat.cast_nonneg k)).trans hi
  refine (C.short _ ?_).trans ?_ <;> rw [weightSum_replicate] <;> linarith

end Chart

namespace Paths
open Spectral
variable {A : Finset G} {K : Budget}

def densityScale (K : Budget) (a : ℝ) := ⌈10 * stretch K * scale K / a⌉₊ + 1
def densityCount (K : Budget) (a : ℝ) := coverCount K (densityScale K a)
def packingCount (K : Budget) := H K * densityCount K (1/1000)

namespace Regular
variable (h : L.Covered K A) (R : Regular L A K)
include h

theorem small_density {a : ℝ} (ha : 0 < a) {B : Finset G}
    (sub : R.inner (a/10) ⊆ B) : A.card ≤ densityCount K a * B.card := by
  let n := densityScale K a
  have hn : 0 < n := Nat.succ_pos _
  have s := (stretch_spec K).1
  have p := scale_pos K
  have b : 10*stretch K*scale K/a ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (Nat.le_succ _))
  apply R.toTests.ball_size h hn
  intro x hx
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have le : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one
  have q := R.toTests.ball_mono le hx
  apply sub
  refine ⟨q,(R.upper (pad h q.1 (by decide) (by decide))).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans ?_
  rw [div_le_iff₀ ha] at b
  field_simp
  linarith

theorem packing_shift {x y : R.Class} (hx : R.size x ≤ 1/5) (hy : R.size y ≤ 1/5)
    {a b : G} (ha : a ∈ R.inner (1/1000/10)) (hb : b ∈ R.inner (1/1000/10))
    (eq : L.total (R.rep x) a = L.total (R.rep y) b) (i : R.I) :
    |10*x.val i - 10*y.val i| ≤ 1/200 := by
  have est (z : R.Class) (hz : R.size z ≤ 1/5) (c : G) (hc : c ∈ R.inner (1/1000/10)) :
      |R.v (L.total (R.rep z) c) i - z.val i| ≤ 1/5000 := by
    have m := total_mul h (R.rep_mem z).1.1 hc.1.1 (by decide)
    have t := R.error (R.four (R.rep_mem z)) (R.four hc) m i
    rw [R.rep_vec] at t
    have u := (R.coord (R.near h hc) i).trans hc.2
    have d := mul_le_mul (by unfold size at hz; linarith : R.t (R.rep z) ≤ 1/50)
      hc.2 (R.nn (R.near h hc)) (by norm_num)
    rw [abs_le] at u t ⊢
    constructor <;> linarith only [d,t.1,t.2,u.1,u.2]
  have p := est x hx a ha
  have q := est y hy b hb
  rw [eq] at p
  rw [abs_le] at p q ⊢
  constructor <;> linarith only [p.1,p.2,q.1,q.2]

theorem packing (_hK : 1 ≤ K.base) : (R.chart h).HalfPacking (packingCount K) := by
  intro a pos le α inst f hf
  obtain ⟨g,bound,sep⟩ := (R.chart h).amplify_family pos le hf
  let B := (R.inner_finite h (1/1000/10)).toFinset
  have sub : (B : Set G) = R.inner (1/1000/10) := Set.Finite.coe_toFinset _
  have size := R.small_density h (a := 1/1000) (by norm_num) (B := B) sub.ge
  obtain ⟨W,large,limit⟩ := growth h 23 (by decide)
  have mem (x : ↥B) : x.val ∈ R.inner (1/1000/10) := sub ▸ x.property
  have into (x : α × ↥B) : L.total (R.rep (g x.1)) x.2.val ∈ W := by
    have p := (R.rep_mem (g x.1)).1.1
    have q := (mem x.2).1.1
    exact large (pad h (joined h p q (by decide) (total_mul h p q (by decide)))
      (by decide) (by decide))
  let F : α × ↥B → ↥W := fun x => ⟨_,into x⟩
  have inj : Function.Injective F := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    have e : L.total (R.rep (g i)) u.val = L.total (R.rep (g j)) v.val := congrArg Subtype.val eq
    have ij := sep i j (R.packing_shift h (bound i) (bound j) (mem u) (mem v) e)
    subst j
    have p := (R.rep_mem (g i)).1.1
    have m := total_mul h p (mem u).1.1 (by decide)
    have n := total_mul h p (mem v).1.1 (by decide)
    rw [e] at m
    have r := pad h (joined h p (mem v).1.1 (by decide) n) (n := 72) (by decide) (by decide)
    have s := pad h p (n := 12) (by decide) (by decide)
    exact Prod.ext rfl (Subtype.ext (L.unique (cancel_shift h s r m) (cancel_shift h s r n)))
  have count := Fintype.card_le_of_injective F inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at count
  have w : W.card ≤ H K * A.card := by
    exact_mod_cast limit
  have p : 0 < A.card := Finset.card_pos.mpr ⟨_,h.1.1⟩
  apply Nat.le_of_mul_le_mul_right _ p
  exact (Nat.mul_le_mul_left _ size).trans (by
    unfold packingCount
    rw [← mul_assoc,mul_right_comm,mul_right_comm (H K)]
    exact Nat.mul_le_mul_right _ (count.trans w))

end Regular
end Paths
end BGT.Local
end

/- Counting -/
noncomputable section
namespace BGT.Local.Paths
open Spectral

theorem densityScale_le (K : Budget) :
    densityScale K (1/1000) ≤ 2^44 * testLength K ^ 2 * (131072 * unitCost K) := by
  let p := (testLength K:ℝ)
  let u := 131072 * (unitCost K:ℝ)
  have hp : 1 ≤ p := by unfold p; exact_mod_cast testLength_pos K
  have hu : 1 ≤ u := by
    have a : 1 ≤ (unitCost K:ℝ) := by exact_mod_cast unit_pos K
    unfold u; linarith
  have up : 0 < u := by linarith
  have ps : 1 ≤ p^2 := one_le_pow₀ hp
  have bu : 1 ≤ p^2*u := one_le_mul_of_one_le_of_one_le ps hu
  have s : stretch K * scale K = 1000000 * (u⁻¹ + 32*p*u + 1024*p^2*u) := by
    change 1000000 * (1 + 32*p/(u⁻¹)^2 + (32*p/(u⁻¹)^2*u⁻¹)^2) * u⁻¹ = _
    field_simp
    ring
  have z := (stretch_spec K).1
  have w := scale_pos K
  have a := Nat.ceil_lt_add_one (by positivity :
    0 ≤ 10 * stretch K * scale K / (1/1000))
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [densityScale,Nat.cast_add,Nat.cast_one]
  push_cast
  change _ ≤ (17592186044416:ℝ) * p^2 * u
  rw [mul_assoc 10,s] at a ⊢
  linarith only [a,bu,inv_le_one_of_one_le₀ hu,
    mul_le_mul_of_nonneg_right (show p ≤ p^2 by nlinarith) up.le]

theorem demand_le (K : Budget) :
    demand K (densityScale K (1/1000)) ≤ 44125218104815898389829825659447310364864904872680898823178155169729591099393726561029280015550468702670279148410687446533176513529349858556664892007608532912981188929417439383947376132698492620683708741856789536964608 * param K^211 * branch K^136 := by
  unfold demand
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 5 ≤ 2^3)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (densityScale_le K))))).trans_eq
  unfold extra testLength cutoffD H spread unitCost
  ring


set_option maxRecDepth 3000 in
theorem resolution_le (K : Budget) :
    precision (branch K) (resolution K (densityScale K (1/1000))) ≤
      176500872419263593559319302637789241459459619490723595292712620678918364397574906244117120062201874810681116593642749786132706054117399434226659568030434131651924755717669757535789504530793970482734834967427158147858432 * param K^211 * branch K^136 := by
  let b := branch K
  let k := param K
  let n := densityScale K (1/1000)
  let d := resolution K n
  have hk : 0 < k := param_pos K
  have hb : 0 < b := branch_pos K
  have bk : b ≤ k := branch_le K
  change b^240*d^32 ≤ 176500872419263593559319302637789241459459619490723595292712620678918364397574906244117120062201874810681116593642749786132706054117399434226659568030434131651924755717669757535789504530793970482734834967427158147858432*k^211*b^136
  by_cases sm : d ≤ 33
  · rw [show 240 = 136 + 104 from rfl, pow_add,mul_assoc,mul_comm (b^136)]
    apply Nat.mul_le_mul_right
    rw [mul_comm]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left sm _).trans (by decide))
      ((Nat.pow_le_pow_left bk _).trans (Nat.pow_le_pow_right hk (by decide)))
  have m : b^240*(d-1)^32 ≤ 44125218104815898389829825659447310364864904872680898823178155169729591099393726561029280015550468702670279148410687446533176513529349858556664892007608532912981188929417439383947376132698492620683708741856789536964608*k^211*b^136 := by
    by_contra! h
    have e : d ≤ d-1 := Nat.find_min' (resolution_exists K n)
      ⟨by omega,(demand_le K).trans h.le⟩
    omega
  have a := Nat.pow_le_pow_left (show 32*d ≤ 33*(d-1) by omega) 32
  rw [mul_pow,mul_pow] at a
  have u := a.trans (Nat.mul_le_mul_right _ (by decide : 33^32 ≤ 32^32*4))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (32:ℕ)^32 by decide)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ u).trans
  calc
    _ = 32^32*4*(b^240*(d-1)^32) := by ring
    _ ≤ 32^32*4*(44125218104815898389829825659447310364864904872680898823178155169729591099393726561029280015550468702670279148410687446533176513529349858556664892007608532912981188929417439383947376132698492620683708741856789536964608*k^211*b^136) := Nat.mul_le_mul_left _ m
    _ = _ := by ring

def bits (k b : ℕ) := 768*2^99 * k^40 * b^89

set_option maxRecDepth 5000 in
theorem log_cells {k b d : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (bk : b ≤ k)
    (le : precision b d ≤ 176500872419263593559319302637789241459459619490723595292712620678918364397574906244117120062201874810681116593642749786132706054117399434226659568030434131651924755717669757535789504530793970482734834967427158147858432*k^211*b^136) :
    k^5*b^18 * cellCount (k^6*b^51) b d ≤ 2^bits k b := by
  let l := 16 * (k^6*b^51) * d^2
  have kp : 0 < k := by omega
  have c : b^13*d^4 ≤ 2^91*k^27 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 136)
    calc
      _ = precision b d := by unfold precision; ring
      _ ≤ _ := le
      _ ≤ 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485448932749141998289061648432939195473813276544243473053215398045741358060286316036246351763861878679739417265182867456*k^216*b^136 := by gcongr <;> omega
      _ = _ := by ring
  have size : l*l ≤ 2^99*k^39*b^89 := by
    calc
      _ = 256*k^12*b^89*(b^13*d^4) := by unfold l; ring
      _ ≤ 256*k^12*b^89*(2^91*k^27) := Nat.mul_le_mul_left _ c
      _ = _ := by ring
  have ll : l ≤ 2^50*k^20*b^45 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [sq]
    exact size.trans (by
      rw [show (2^50*k^20*b^45)^2 = 2^100*k^40*b^90 by ring]
      gcongr <;> omega)
  have base : 2*(k^6*b^51)*(precision b d*l)+1 ≤ 794889263257962974796277498092801308291525640763748664903194643469338087775424965801409745320266996710649718116931109481559848982586784968419475084821084743272680947722675151641735826243378403750534655587182832000457137589153821622272*k^469 := by
    have v : 2*(k^6*b^51)*(precision b d*l) ≤ 397444631628981487398138749046400654145762820381874332451597321734669043887712482900704872660133498355324859058465554740779924491293392484209737542410542371636340473861337575820867913121689201875267327793591416000228568794576910811136*k^469 := by
      apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bk 51)))
        (Nat.mul_le_mul (le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bk 136)))
          (ll.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bk 45))))).trans_eq
      ring
    exact (Nat.add_le_add v (show 0 < 397444631628981487398138749046400654145762820381874332451597321734669043887712482900704872660133498355324859058465554740779924491293392484209737542410542371636340473861337575820867913121689201875267327793591416000228568794576910811136*k^469 by positivity)).trans_eq (by ring)
  have ub : k ≤ 2^(k-1) := by have := Nat.lt_two_pow_self (n := k-1); omega
  have u : 794889263257962974796277498092801308291525640763748664903194643469338087775424965801409745320266996710649718116931109481559848982586784968419475084821084743272680947722675151641735826243378403750534655587182832000457137589153821622272*k^469 ≤ 2^(730*k) := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ub 469)).trans
    change 2^777 * (2^(k-1))^469 ≤ 2^(730*k)
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have w : k^5*b^18 ≤ 2^(23*k) := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left ub _) (Nat.pow_le_pow_left (bk.trans ub) _)).trans
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul w (Nat.pow_le_pow_left (base.trans u) (l*l))).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have z : 0 < 2^99*k^39*b^89 := by positivity
  apply (Nat.add_le_add (show 23*k ≤ 23*k*(2^99*k^39*b^89) from Nat.le_mul_of_pos_right _ z)
    (Nat.mul_le_mul_left _ size)).trans
  rw [← add_mul,← add_mul]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k (by decide : 23+730 ≤ 768))).trans_eq
    (by unfold bits; ring)

theorem packing_exponent (K : Budget) :
    Nat.clog 2 (packingCount K) ≤ bits (param K) (branch K) :=
  Nat.clog_le_of_le_pow (log_cells (param_two K) (branch_pos K) (branch_le K) (resolution_le K))

/-- The uniform estimate used when the cover has no reduced growth rate. -/
theorem packing_exponent_uniform (K : Budget) :
    Nat.clog 2 (packingCount K) ≤ param K ^ 260 := by
  have c : 768*2^99 ≤ param K ^ 131 :=
    (by decide : 768*2^99 ≤ 2^131).trans (Nat.pow_le_pow_left (param_two K) _)
  apply (packing_exponent K).trans
  unfold bits
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ c)
    (Nat.pow_le_pow_left (branch_le K) 89)).trans_eq (by ring)

theorem packingCount_le (K : Budget) : packingCount K ≤ 2^(param K ^ 260) :=
  (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (packing_exponent_uniform K))

end BGT.Local.Paths
end

/- Boundary -/
noncomputable section
namespace BGT.LogRank
open Classical Finset Local Local.Paths Matrix Spectral
open scoped Pointwise

theorem difference {ι : Type} [Fintype ι] [DecidableEq ι] (E : Finset ι)
    (σ : Equiv.Perm ι) (f : ι → ℝ) (v : ℝ)
    (eq : ∀ i, f i = if i ∈ E then v else 0) :
    (∑ i, (f i - f (σ.symm i))^2) ≤
      2 * (↑((E ∪ E.image σ).card - E.card):ℝ) * v^2 := by
  let F := E.image σ
  let T := E ∪ F
  have ef (i : ι) : f (σ.symm i) = if i ∈ F then v else 0 := by
    rw [eq]
    simp [F,← Equiv.eq_symm_apply]
  have cf : F.card = E.card := card_image_of_injective _ σ.injective
  calc
    _ ≤ ∑ i, ((if i ∈ T \ E then v^2 else 0) + (if i ∈ T \ F then v^2 else 0)) := by
      apply sum_le_sum
      intro i _
      rw [ef,eq]
      by_cases a : i ∈ E <;> by_cases b : i ∈ F <;> simp [T,a,b]
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,← sum_filter]
      simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
        card_sdiff_of_subset (show E ⊆ T from subset_union_left),
        card_sdiff_of_subset (show F ⊆ T from subset_union_right),cf]
      rw [← two_mul,← mul_assoc]

variable {G : Type} [Group G] [DecidableEq G] {A W : Finset G} {K : ℝ}
  {p k n l v : ℕ} {g : G}


theorem in_total {x : G} (h : x ∈ A^n) : x ∈ (Global.total G).power A n := by
  rw [Global.power]; exact h

set_option maxRecDepth 4000 in
theorem support_bound [Fintype (Window (Global.total G) A)] (h : (Global.total G).Covered K A)
    (one : (1:G) ∈ A) (σ : Equiv.Perm (Window (Global.total G) A)) (ext : Extends g σ)
    (y : (Window (Global.total G) A)) (hy : y.val ∈ A^24) {V : Finset G} (sub : A ⊆ V)
    (right : ∀ a ∈ A, (y.val⁻¹*g*y.val)*a ∈ V) :
    (∑ i : (Window (Global.total G) A), ((Global.total G).kernel A i y -
      (Global.total G).kernel A (σ.symm i) y)^2) ≤
      2 * (↑(V.card-A.card):ℝ) * ((A.card:ℝ)⁻¹)^2 := by
  let E := univ.filter (fun i : (Window (Global.total G) A) => (Global.total G).Edge A i y)
  have iff (i : (Window (Global.total G) A)) : i ∈ E ↔ ∃ a ∈ A, y.val*a = i.val := by
    simp only [E,mem_filter,mem_univ,true_and]
    exact ⟨reverse_edge h,reverse_edge h⟩
  apply (difference E σ (fun i => (Global.total G).kernel A i y) ((A.card:ℝ)⁻¹)
    (by intro i; simp [E,kernel])).trans
  have low : A.card ≤ E.card := by
    have inc : A ⊆ E.image (fun i => y.val⁻¹*i.val) := by
      intro a ha
      have m : y.val*a ∈ (Global.total G).power A 72 := by
        exact in_total (n := 72) (LogRank.pad (m := 72) (n := 24+1) one (mul_pow hy (show a ∈ A^1 by simpa using ha)) (by decide))
      exact mem_image.mpr ⟨⟨_,m⟩,(iff _).mpr ⟨_,ha,rfl⟩,inv_mul_cancel_left _ _⟩
    exact (card_le_card inc).trans card_image_le
  have high : (E ∪ E.image σ).card ≤ V.card := by
    let f := fun i : (Window (Global.total G) A) => y.val⁻¹*i.val
    rw [← card_image_of_injective _ (show Function.Injective f from
      fun _ _ e => Subtype.ext (mul_left_cancel e))]
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    unfold f
    rcases mem_union.mp hi with a|a
    · obtain ⟨z,hz,e⟩ := (iff _).mp a
      rw [← e,inv_mul_cancel_left]
      exact sub hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    obtain ⟨z,hz,e⟩ := (iff _).mp hj
    have m : j.val ∈ (Global.total G).power A 60 := by
      rw [← e]
      exact in_total (n := 60) (LogRank.pad (m := 60) (n := 24+1) one (mul_pow hy (show z ∈ A^1 by simpa using hz)) (by decide))
    have ee : g*j.val = (σ j).val := ext j m
    rw [← ee,← e,← mul_assoc,← mul_assoc]
    exact right z hz
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (tsub_le_tsub high low)) (by norm_num)) (sq_nonneg _)

theorem mass_cost {a p d : ℝ} (ha : 0 < a) (hp : 2 ≤ p) (hd : 0 ≤ d)
    (small : 2*p^120*d ≤ a) :
    p^23*a * (2*d*(a⁻¹)^2) ≤ (p^23)⁻¹^2 := by
  have pos : 0 < p := by linarith
  have le : 2*p^69*d ≤ a :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ p) (by decide : 69 ≤ 120)) (by norm_num)) hd).trans small
  field_simp
  linarith only [le]

theorem boundary_probe [Fintype (Window (Global.total G) A)] (h : (Global.total G).Covered K A) (hK : 1 ≤ K)
    (one : (1:G) ∈ A) {σ : Equiv.Perm (Window (Global.total G) A)} (ext : Extends g σ)
    {V : Finset G} (sub : A ⊆ V)
    (right : ∀ y ∈ A^24, ∀ a ∈ A, (y⁻¹*g*y)*a ∈ V)
    (small : tolerance (param K)*(V.card-A.card) ≤ A.card) :
    Probe σ ((param K:ℝ)^23)⁻¹ := by
  let D := (Global.total G).kernel A
  let B := patch (Global.total G) A 23
  let M : Matrix (Window (Global.total G) A) (Window (Global.total G) A) ℝ := Matrix.of fun i j =>
    if j ∈ B then D i j - D (σ.symm i) j else 0
  have bound : mass M ≤ ((param K:ℝ)^23)⁻¹^2 := by
    unfold mass
    rw [sum_comm]
    rw [← sum_subset (subset_univ B) (by intro j _ hj; simp [M,hj])]
    have e : (2:ℝ)*(param K:ℝ)^120*↑(V.card-A.card) ≤ (A.card:ℝ) := by
      unfold tolerance at small
      exact_mod_cast small
    apply le_trans _ (mass_cost (Local.card_pos h) (param_big K) (Nat.cast_nonneg _) e)
    have patch_bound := patch_size h hK (i := 23) (by decide)
    rw [branch_real,show multiplier (param K) (param K) 23 = param K ^ 23 by
      change param K ^ 5 * param K ^ 18 = _
      rw [← pow_add],Nat.cast_pow] at patch_bound
    apply le_trans _ (mul_le_mul_of_nonneg_right patch_bound (by positivity))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    have m := (mem_filter.mp hj).2
    rw [Global.power] at m
    simpa only [M,Matrix.of_apply,if_pos hj] using
      support_bound h one σ ext j m sub (right _ m)
  intro x hx
  have eq : delta σ (D *ᵥ x) = M *ᵥ x := by
    ext i
    simp only [delta,mulVec,dotProduct,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases nz : x j = 0
    · simp [nz]
    have m : j ∈ B := mem_filter.mpr ⟨mem_univ _,hx _ nz⟩
    simp [M,m,sub_mul]
  change normSq (delta σ (D *ᵥ x)) ≤ _
  rw [eq]
  exact op_of_mass bound x

theorem param_of_nat (hp : 2 ≤ p) : param (p:ℝ) = p := by
  change max 2 ⌈(p:ℝ)⌉₊ = p
  rw [Nat.ceil_natCast,max_eq_right hp]

theorem monitored [Fintype (Window (Global.total G) A)] (h : (Global.total G).Covered K A) (hK : 1 ≤ K)
    (one : (1:G) ∈ A) {V : Finset G} (sub : A ⊆ V)
    (small : tolerance (param K)*(V.card-A.card) ≤ A.card)
    (mem : ∀ i ≤ n, g^i ∈ A)
    (right : ∀ i ≤ n, ∀ y ∈ A^24, ∀ a ∈ A, (y⁻¹*g^i*y)*a ∈ V) :
    Monitored (Global.total G) A K g n := by
  have sm : (8*(cutoffD K:ℝ))⁻¹ ≤ (272*(unitCost K:ℝ))⁻¹ :=
    inv_anti₀ (by have := unit_pos K; positivity)
      (by unfold cutoffD; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (unitCost K)])
  have cut : ((param K:ℝ)^23)⁻¹ ≤ (8*(cutoffD K:ℝ))⁻¹ := by
    apply inv_anti₀ (by have := cutoffD_pos K; positivity)
    have c : 8 * 2048 ≤ param K ^ 18 :=
      (by decide : 8 * 2048 ≤ 2^18).trans (Nat.pow_le_pow_left (param_two K) _)
    rw [cutoffD,unitCost,branch_real]
    exact_mod_cast (show 8 * (2048 * (param K ^ 4 * param K)) ≤ param K ^ 23 from
      (mul_assoc _ _ _).symm.le.trans ((Nat.mul_le_mul_right _ c).trans_eq (by ring)))
  have aux (i : ℕ) (hi : i ≤ n) : ∃ σ : Equiv.Perm (Window (Global.total G) A), Extends (g^i) σ ∧
      Probe σ (8*(cutoffD K:ℝ))⁻¹ := by
    obtain ⟨σ,ext⟩ := extend_shift h (in_total (into_power one (by decide) (mem i hi)))
    refine ⟨σ,ext,fun x hx => (boundary_probe h hK one ext sub (right i hi) small x hx).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) cut _) (normSq_nonneg x)
  have prod (i : ℕ) : (Global.total G).Product (List.replicate i g) (g^i) := by
    simpa using Global.product (List.replicate i g)
  refine ⟨?_,fun i hi => ⟨_,prod i,aux i hi⟩⟩
  intro i _ hi
  obtain ⟨σ,ext,bd⟩ := aux i hi
  exact ⟨_,probe_shift h hK ext (by positivity) sm bd,prod i⟩

def rho (k : ℕ) := 1/(precision k:ℝ)
theorem prec_one (k : ℕ) : 1 ≤ (precision k:ℝ) := by
  unfold precision
  push_cast
  exact one_le_pow₀ (by norm_num)
theorem rho_pos (k : ℕ) : 0 < rho k := by unfold rho; have := prec_one k; positivity
theorem rho_le (k : ℕ) : rho k ≤ 1 := one_div_le_one_div_of_le (by norm_num) (prec_one k) |>.trans
  (by norm_num)

theorem stretch_cost (hp : 2 ≤ p) (k : ℕ) :
    10 * (stretch (p:ℝ) * scale (p:ℝ)) * (tests k p:ℝ)⁻¹ ≤ rho k := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have d : densityScale (p:ℝ) (1/1000) ≤ p^304 := by
    apply (densityScale_le _).trans
    unfold testLength H cutoffD spread unitCost
    rw [branch_real,param_of_nat hp]
    have c : 2^171 ≤ p^189 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 171 ≤ 189)).trans
        (Nat.pow_le_pow_left hp _)
    calc
      _ = 2^171 * p^115 := by ring
      _ ≤ p^189 * p^115 := Nat.mul_le_mul_right _ c
      _ = _ := by ring
  have e : 10 * stretch (p:ℝ) * scale (p:ℝ) / (1/1000) ≤ (p:ℝ)^304 := by
    rw [← Nat.cast_pow]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans d))
  have a : stretch (p:ℝ) * scale (p:ℝ) ≤ (p:ℝ)^304 := by
    linarith only [e,pow_nonneg (Nat.cast_nonneg (α := ℝ) p) 304]
  have q := prec_one k
  rw [← div_eq_mul_inv,rho,div_le_div_iff₀ (by unfold tests precision; positivity) (by linarith)]
  unfold tests
  push_cast
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num))
    (by positivity)).trans
  rw [← mul_assoc,one_mul]
  gcongr
  norm_num

theorem tiny_model (hp : 2 ≤ p) (h : (Global.total G).Covered (p:ℝ) A)
    (one : (1:G) ∈ A) {V T : Finset G} (sub : A ⊆ V)
    (small : tolerance p*(V.card-A.card) ≤ A.card)
    (mem : ∀ g ∈ T, ∀ i ≤ p^35*(p^126*tests k p), g^i ∈ A)
    (right : ∀ g ∈ T, ∀ i ≤ p^35*(p^126*tests k p),
      ∀ y ∈ A^24, ∀ a ∈ A, (y⁻¹*g^i*y)*a ∈ V) :
    ∃ R : Regular (Global.total G) A (p:ℝ), (T:Set G) ⊆ R.inner (rho k / 10) := by
  let : Fintype (Window (Global.total G) A) := (finite_window h).fintype
  have hK : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  obtain ⟨M,run⟩ := monitored_model hK h
  let R := M.regular h
  refine ⟨R,?_⟩
  intro g hg
  have hn : 0 < tests k p := by unfold tests precision; positivity
  have mon : Monitored (Global.total G) A (p:ℝ) g
      (extra (p:ℝ)*(testLength (p:ℝ)*tests k p)) := by
    have len : extra (p:ℝ)*(testLength (p:ℝ)*tests k p) ≤ p^35*(p^126*tests k p) := by
      unfold extra testLength H cutoffD spread unitCost
      rw [branch_real,param_of_nat hp]
      calc
        _ = 2^69 * p^72 * tests k p := by ring
        _ ≤ p^89 * p^72 * tests k p := by gcongr <;> omega
        _ = _ := by ring
    apply monitored h hK one sub _ (fun i hi => mem g hg i (hi.trans len))
      (fun i hi => right g hg i (hi.trans len))
    rwa [param_of_nat hp]
  have q : R.q g ≤ (tests k p:ℝ)⁻¹ := run hn mon
  have m := mem _ hg 1 (show 0 < _ by positivity)
  rw [pow_one] at m
  have e := stretch_cost hp k
  have a := R.upper (in_total (into_power one (by decide) m))
  have b := a.trans (mul_le_mul_of_nonneg_left q
    (mul_nonneg (stretch_spec _).1.le (scale_pos _).le))
  exact ⟨⟨in_total (into_power one (by decide) m),q.trans (inv_le_one_of_one_le₀
    (by exact_mod_cast hn))⟩,by linarith only [e,b]⟩

theorem ratio_two (c b : ℕ) : 2 ≤ ratio c b :=
  (by decide : 2 ≤ 64^1).trans (Nat.pow_le_pow_right (by decide)
    (show 1 ≤ 4*(degree c (b+1)+1) by omega))

theorem chart_cover (one : (1:G) ∈ W) (sym : ∀ x ∈ W, x⁻¹ ∈ W)
    (lo : n ≤ v) (hi : v ≤ 2*n) (good : (W^(64*n)).card ≤ p * (W^n).card) :
    (Global.total G).Covered (p:ℝ) (W^(2*v)) := by
  have sm : ((W^v)^5).card ≤ p*(W^v).card := by
    rw [← pow_mul]
    exact (card_le_card (pow_subset_pow_right one (by omega))).trans (good.trans
      (Nat.mul_le_mul_left _ (card_le_card (pow_subset_pow_right one lo))))
  obtain ⟨B,hB,cb,cc⟩ := Balls.centers (K := p) (one_mem_pow one)
    (Balls.symmetric sym v) (by exact_mod_cast sm)
  rw [Nat.floor_natCast] at cb
  rw [← pow_mul] at hB
  rw [← pow_mul,← pow_mul] at cc
  refine ⟨⟨one_mem_pow one,Balls.symmetric sym _⟩,fun w _ => ⟨_,Global.product w⟩,
    .inl ⟨branch_real (p:ℝ),B,?_,Nat.cast_le.mpr cb,?_⟩⟩
  · rw [Global.power,← pow_mul]
    exact hB.trans (pow_subset_pow_right one (by omega))
  rw [show v*4 = 2*v+2*v by omega,pow_add,show v*2 = 2*v by omega] at cc
  intro x hx
  exact Finset.mem_mul.mp (cc (Finset.mem_mul.mpr hx))

theorem control_model {c r : ℕ} (hp : 2 ≤ p) (one : (1:G) ∈ W)
    (h : (Global.total G).Covered (p:ℝ) (W^(2*v)))
    (ctrl : ∀ g ∈ A, ∀ y ∈ W^r, y⁻¹*g*y ∈ W^(c+1))
    (reach : 2*v*24 ≤ r) (len : width k p c ≤ 2*v)
    (smooth : tolerance p*((W^(2*v+width k p c)).card - (W^(2*v)).card) ≤ (W^(2*v)).card) :
    ∃ R : Regular (Global.total G) (W^(2*v)) (p:ℝ), (A:Set G) ⊆ R.inner (rho k / 10) := by
  have short (g : G) (hg : g ∈ A) (i : ℕ) (le : i ≤ p^35*(p^126*tests k p))
      (y : G) (hy : y ∈ (W^(2*v))^24) :
      y⁻¹*g^i*y ∈ W^(width k p c) := by
    rw [← pow_mul] at hy
    have m := ctrl g hg y (LogRank.pad (n := 2*v*24) one hy reach)
    rw [show y⁻¹*g^i*y = (y⁻¹*g*y)^i by
      simpa using (conj_pow (a := y⁻¹) (b := g) (i := i)).symm]
    have b := Finset.pow_mem_pow (n := i) m
    rw [← pow_mul] at b
    exact LogRank.pad one b ((mul_comm _ _).le.trans (Nat.mul_le_mul_right _ le))
  apply tiny_model hp h (one_mem_pow one) (pow_subset_pow_right one
    (Nat.le_add_right _ (width k p c))) smooth
  · intro g hg i le
    have q := short _ hg i le 1 (one_mem_pow (one_mem_pow one))
    simp only [inv_one,one_mul,mul_one] at q
    exact LogRank.pad one q len
  intro g hg i le y hy a ha
  rw [add_comm (2*v)]
  exact mul_pow (short g hg i le y hy) ha

theorem build_window {c : ℕ} (pdef : p = ratio c (covers c k c))
    {U : Subgroup G} {Z : ℕ → Subgroup G} (S : Series U Z c)
    (base : Region U (Z 0) A (k^7)) :
    let T := upper (start k p c)
    ∃ B : Finset G, (Global.total G).Covered (p:ℝ) B ∧ A ⊆ B ∧
      B ⊆ A^(cost c c (1000*T)*(4*T)) ∧
      ∃ R : Regular (Global.total G) B (p:ℝ), (A:Set G) ⊆ R.inner (rho k / 10) := by
  let T := upper (start k p c)
  dsimp only
  have hp : 2 ≤ p := (ratio_two _ _).trans pdef.ge
  obtain ⟨W,H,inc,sub,ctrl⟩ := S.control base (1000*T)
  obtain ⟨t,lo,hi,good⟩ := H.good S (start k p c)
  rw [← pdef] at good
  obtain ⟨v,tv,vt,smooth⟩ := smooth_scale H.one lo good
  have len : width k p c + 1 ≤ t := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans lo
  have vp : 1 ≤ v := by omega
  have h := chart_cover H.one H.sym tv vt good
  have upper_v : 2*v ≤ 4*T := by change t ≤ T at hi; omega
  refine ⟨W^(2*v),h,inc.trans (into_power H.one (by omega)),?_,?_⟩
  · rw [pow_mul A]
    exact (pow_subset_pow_left (n := 2*v) sub).trans
      (pow_subset_pow_right (one_mem_pow base.one) upper_v)
  exact control_model hp H.one h ctrl (by clear * - upper_v; omega) (by omega) smooth

end BGT.LogRank
end

/- FixedWindow -/
noncomputable section
namespace BGT.LogRank.Series
open Classical Finset Fixed
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G] {U : Subgroup G} {Z : ℕ → Subgroup G}
  {c d b m k p : ℕ} {W A : Finset G}

theorem exponent_pos (c b d : ℕ) : 0 < exponent c b d := by
  unfold exponent base
  positivity

theorem fixed_amplify (S : Series U Z c) (init : Region U (Z 0) A b) (hd : d ≤ c) (m : ℕ) :
    ∃ W : Finset G, Region U (Z 0) W (W^2).card ∧ A ⊆ W ∧ W ⊆ A^(price c d m) ∧
      Growth W (exponent c b d) ∧
      ∀ x ∈ A, ∀ y ∈ W^m, ∃ z ∈ W^d, z⁻¹*(y⁻¹*x*y) ∈ Z (c-d) := by
  induction d generalizing m with
  | zero =>
    refine ⟨A,trivial_region init.one init.sym init.incl init.sub,Finset.Subset.refl _,
      by simp [price],by simpa [exponent] using S.frozen_growth init,?_⟩
    intro x hx y hy
    have uy := in_pow init.sub _ _ hy
    refine ⟨1,one_mem_pow init.one,?_⟩
    rw [Nat.sub_zero,S.top]
    exact U.mul_mem (U.inv_mem U.one_mem) (U.mul_mem (U.mul_mem (U.inv_mem uy)
      (init.sub x hx)) uy)
  | succ d ih =>
    obtain ⟨V,R,inc,sub,g,h⟩ := ih (by omega) (4*m)
    obtain ⟨t,lo,hi,st⟩ := stable_scale R.one g (exponent_pos ..)
      (show 1 ≤ 10*m+c+10 by omega)
    let i := c-(d+1)
    have eq : c-d = i+1 := by unfold i; omega
    let E := expand V (Z (i+1)) t
    have ve : V ⊆ E := expand_left _ _
    have one := ve R.one
    have ew : E ⊆ E^4 := into_power one (by decide)
    have ht : 1 ≤ t := (show 1 ≤ 10*m+c+10 by omega).trans lo
    have sym : ∀ x ∈ E, x⁻¹ ∈ E := by
      intro x hx
      rcases mem_union.mp hx with a|a
      · exact ve (R.sym x a)
      exact mem_union_right _ (slice_sym (Balls.symmetric R.sym _) _ x a)
    have ins : ∀ x ∈ E, x ∈ U := fun _ hx =>
      in_pow R.sub _ _ (expand_bound R.one ht _ hx)
    refine ⟨E^4,trivial_region (one_mem_pow one) (Balls.symmetric sym _)
      (fun x hx => ew (ve (R.incl x hx))) (in_pow ins _),inc.trans (ve.trans ew),?_,?_,?_⟩
    · rw [price,show 16*(10*m+c+10)^2 = 8*(2*(10*m+c+10)^2) by ring]
      exact enlarged_bound ht hi init.one R.one sub _
    · rw [show exponent c b (d+1) = 12*exponent c b d by rw [exponent,pow_succ',mul_assoc,exponent]]
      exact upgrade_growth S R g ht st _
    intro x hx y hy
    rw [← pow_mul] at hy
    obtain ⟨z,mz,ez⟩ := S.reduce R (4*m) (i+1) t hy
    obtain ⟨v,mv,ev⟩ := h x hx z mz
    rw [eq] at ev
    have zz := in_pow R.sub _ _ mz
    have zlen := mul_pow (mul_pow (Balls.symmetric R.sym _ _ mz)
      (show x ∈ V^1 by simpa using inc hx)) mz
    have err : v⁻¹*(z⁻¹*x*z) ∈ slice (V^(2*t)) (Z (i+1)) := mem_filter.mpr
      ⟨pad R.one (mul_pow (Balls.symmetric R.sym _ _ mv) zlen) (by omega),ev⟩
    have short : z⁻¹*x*z ∈ E^(d+1) := by
      rw [pow_succ]
      exact Finset.mem_mul.mpr ⟨v,pow_subset_pow_left ve mv,_,mem_union_right _ err,
        mul_inv_cancel_left _ _⟩
    have uz := U.mul_mem (U.mul_mem (U.inv_mem zz) (init.sub _ hx)) zz
    refine ⟨_,pow_subset_pow_left ew short,?_⟩
    convert S.comm i (U.inv_mem uz) ((Z (i+1)).inv_mem ez) using 1
    group

theorem fixed_control (S : Series U Z c) (init : Region U (Z 0) A b) (m : ℕ) :
    ∃ W : Finset G, Region U (Z 0) W (W^2).card ∧ A ⊆ W ∧ W ⊆ A^(price c c m) ∧
      Growth W (exponent c b c) ∧ ∀ x ∈ A, ∀ y ∈ W^m, y⁻¹*x*y ∈ W^(c+1) := by
  obtain ⟨V,R,inc,sub,g,h⟩ := S.fixed_amplify init (le_refl c) m
  refine ⟨V,R,inc,sub,g,?_⟩
  intro x hx y hy
  obtain ⟨z,mz,ez⟩ := h x hx y hy
  rw [Nat.sub_self] at ez
  rw [pow_succ]
  exact Finset.mem_mul.mpr ⟨_,mz,_,R.incl _ ez,mul_inv_cancel_left _ _⟩


theorem fixed_window (ep : p = 64^(2*exponent c (k^7) c))
    (S : Series U Z c) (init : Region U (Z 0) A (k^7)) :
    let T := 2*(start k p c)^2
    ∃ B : Finset G, (Global.total G).Covered (p:ℝ) B ∧ A ⊆ B ∧
      B ⊆ A^(price c c (1000*T)*(4*T)) ∧
      ∃ R : Local.Paths.Regular (Global.total G) B (p:ℝ),
        (A:Set G) ⊆ R.inner (rho k / 10) := by
  let T := 2*(start k p c)^2
  dsimp only
  have hp : 2 ≤ p := by
    rw [ep]
    exact (by decide : 2 ≤ 64^1).trans
      (Nat.pow_le_pow_right (by decide) (by have := exponent_pos c (k^7) c; omega))
  obtain ⟨W,H,inc,sub,g,ctrl⟩ := S.fixed_control init (1000*T)
  obtain ⟨t,lo,hi,st⟩ := stable_scale H.one g (exponent_pos ..)
    (show 1 ≤ start k p c by unfold start; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have good := st 64 (by decide)
  rw [← ep] at good
  obtain ⟨v,tv,vt,smooth⟩ := smooth_scale H.one lo good
  have len : width k p c + 1 ≤ t := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans lo
  have vp : 1 ≤ v := by omega
  have h := chart_cover H.one H.sym tv vt good
  have upper_v : 2*v ≤ 4*T := by change t ≤ T at hi; omega
  refine ⟨W^(2*v),h,inc.trans (into_power H.one (by omega)),?_,?_⟩
  · rw [pow_mul A]
    exact (pow_subset_pow_left (n := 2*v) sub).trans
      (pow_subset_pow_right (one_mem_pow init.one) upper_v)
  exact control_model hp H.one h ctrl (by clear * - upper_v; omega) (by omega) smooth

end BGT.LogRank.Series
end

/- UltraStatement -/
noncomputable section
namespace BGT
open Local Classical
open scoped Pointwise

def Theorem11Ultra : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) (L : Local G) (A : Finset G),
      L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ) (C : ℝ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        (A.card : ℝ) ≤ (2 : ℝ) ^ (k ^ 309) * P.card ∧
        r ≤ k ^ 154 ∧ s ≤ k ^ 154 ∧
        C ≤ (2 : ℝ) ^ (k ^ 154) ∧
        CosetNormal L P r s C

def Corollary12Ultra : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, (1 : G) ∈ X ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧
        X ⊆ A ^ 3 ∧ (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (G₀ : Subgroup G) (I : Subgroup G₀) (_ : I.Normal),
        Finite I ∧
        (∃ H : Subgroup G₀, H.FiniteIndex ∧ Group.IsNilpotent H) ∧
        (I.map G₀.subtype : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
        (∃ T : Finset G, (T : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
          Subgroup.closure (T : Set G) = G₀) ∧
        (∃ _ : Group.IsNilpotent (G₀ ⧸ I),
          Group.nilpotencyClass (G₀ ⧸ I) ≤ k ^ 154) ∧
        (∃ U : Finset (G₀ ⧸ I), U.card ≤ k ^ 154 ∧
          Subgroup.closure (U : Set (G₀ ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := G₀))).card ≤ 2 ^ (k ^ 309)

def Corollary14Ultra : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G]
    (S : Finset G), (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) →
    Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    ((S ^ R).card : ℝ) ≤
      (R : ℝ) ^ (((1 : ℝ) / 252) * Real.log (Real.log (R : ℝ))) * (S.card : ℝ) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- Keep the ceiling cost additive at large radii. -/
def Corollary14Adaptive : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G]
    (S : Finset G), (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) →
    Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    ((S ^ R).card : ℝ) ≤
      (R : ℝ) ^ (max ((1 / 252) * Real.log (Real.log (R : ℝ)))
        ((Real.log (Real.log (R : ℝ)) - 196) / 56)) * (S.card : ℝ) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

end BGT
end

/- Dyadic -/
noncomputable section
namespace BGT.Local.Chart
open Classical Finset
variable {G : Type} {L : Local G} (C : Chart L)

/-- Uniform packing at dyadic scales. Central removal consumes one
unit of D and can increase the leading coefficient P. -/
def Packing (D P : ℕ) : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a → a ≤ 1/10 → ∀ {α : Type} [Fintype α] (f : α → G),
    C.Packed a (a/2^n) f → Fintype.card α ≤ P * (2^n)^D

theorem inv_total {x y : G} (le : C.d x + C.d y ≤ 1) :
    L.inv (L.total x y) = L.total (L.inv y) (L.inv x) := by
  have p := C.binary (x := x) (y := y) (by linarith)
  have q := C.binary (x := L.inv y) (y := L.inv x) (by rw [C.inv,C.inv]; linarith)
  exact C.cancel.2.2 _ trivial _ trivial _ trivial _ trivial p q

theorem dist_symm {x y : G} (le : C.d x + C.d y ≤ 1) : C.dist x y = C.dist y x := by
  unfold dist
  rw [← C.inv (L.total _ _),C.inv_total (by rw [C.inv]; exact le),
    inverse_of_left (L.rightInv _)]

theorem left_undo {x y : G} (le : 2*C.d x + C.d y ≤ 1) :
    L.total (L.inv x) (L.total x y) = y := by
  rw [← C.assoc (by rw [C.inv]; linarith),L.total_eq (L.leftInv _),L.total_eq (L.left _)]

theorem left_isometry {x y z : G} (le : 3*C.d x + 2*C.d y + 2*C.d z ≤ 1) :
    C.dist (L.total x y) (L.total x z) = C.dist y z := by
  have p := C.nn x
  have q := C.nn y
  have r := C.nn z
  have b := C.total_le (x := x) (y := z) (by linarith)
  unfold dist
  rw [C.inv_total (by linarith),C.assoc (by rw [C.inv,C.inv]; linarith),
    C.left_undo (by linarith)]

theorem cover_at {a s : ℝ} (pos : 0 < s) (le : a ≤ 1/10) {α : Type} [Fintype α]
    (f : α → G) (small : ∀ i, C.d (f i) ≤ a) :
    ∃ B : Finset α, C.Packed a s (fun i : ↥B => f i.val) ∧
      ∀ i, ∃ j ∈ B, C.dist (f j) (f i) < s := by
  let ok := fun B : Finset α => ∀ i ∈ B, ∀ j ∈ B, C.dist (f i) (f j) < s → i = j
  let S := univ.filter ok
  have emp : ∅ ∈ S := mem_filter.mpr ⟨mem_univ _,by simp [ok]⟩
  obtain ⟨B,hB,maximal⟩ := exists_max_image S Finset.card ⟨_,emp⟩
  have sep := (mem_filter.mp hB).2
  refine ⟨B,⟨fun i => small _,fun i j d => Subtype.ext (sep i i.property j j.property d)⟩,?_⟩
  intro i
  by_contra! away
  have out : i ∉ B := by
    intro hi
    have d := away i hi
    rw [dist,L.total_eq (L.leftInv _),C.unit] at d
    linarith
  have add : insert i B ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j hj k hk near
    rcases mem_insert.mp hj with rfl|u <;> rcases mem_insert.mp hk with rfl|v
    · rfl
    · rw [C.dist_symm (by linarith [small j,small k])] at near
      exact False.elim (not_lt_of_ge (away k v) near)
    · exact False.elim (not_lt_of_ge (away j u) near)
    exact sep j u k v near
  have b := maximal _ add
  rw [card_insert_of_notMem out] at b
  omega

theorem cover {a : ℝ} (pos : 0 < a) (le : a ≤ 1/10) {α : Type} [Fintype α]
    (f : α → G) (small : ∀ i, C.d (f i) ≤ a) :
    ∃ B : Finset α, C.Packed a (a/2) (fun i : ↥B => f i.val) ∧
      ∀ i, ∃ j ∈ B, C.dist (f j) (f i) < a/2 := by
  exact C.cover_at (by positivity) le f small

theorem dyadic_of_le_pow {P D : ℕ} (p : C.HalfPacking P) (hD : P ≤ 2^D) :
    C.Packing D P := by
  intro n
  induction n with
  | zero =>
    intro a pos le α inst f hf
    simp only [pow_zero,one_pow,mul_one]
    exact p a pos le f ⟨hf.1,fun i j lt => hf.2 i j (by simp; linarith)⟩
  | succ n ih =>
    intro a pos le α inst f hf
    obtain ⟨B,pk,cover⟩ := C.cover pos le f hf.1
    have card : B.card ≤ P := by simpa using p a pos le _ pk
    have sub (j : α) : (univ.filter (fun i => C.dist (f j) (f i) < a/2)).card ≤ P*(2^n)^D := by
      let S := univ.filter (fun i => C.dist (f j) (f i) < a/2)
      let g := fun i : ↥S => L.total (L.inv (f j)) (f i)
      have pack : C.Packed (a/2) (a/2/2^n) g := by
        refine ⟨fun i => (mem_filter.mp i.property).2.le,?_⟩
        intro u v near
        have e : C.dist (g u) (g v) = C.dist (f u.val) (f v.val) := by
          apply C.left_isometry
          rw [C.inv]
          linarith [hf.1 j,hf.1 u,hf.1 v]
        rw [e,div_div] at near
        exact Subtype.ext (hf.2 _ _ (by rw [pow_succ']; exact near))
      simpa only [Fintype.card_coe] using ih (a/2) (by positivity) (by linarith) g pack
    have bound : Fintype.card α ≤ ∑ j ∈ B, (univ.filter (fun i => C.dist (f j) (f i) < a/2)).card := by
      simp only [card_filter]
      rw [sum_comm]
      have e : Fintype.card α = ∑ _ : α, (1:ℕ) := by simp
      rw [e]
      apply sum_le_sum
      intro i _
      obtain ⟨j,hj,b⟩ := cover i
      exact le_trans (by simp [b]) (single_le_sum (f := fun k => if C.dist (f k) (f i) < a/2 then (1:ℕ) else 0) (by intros; omega) hj)
    calc
      _ ≤ _ := bound
      _ ≤ ∑ _ ∈ B, P * (2^n)^D := sum_le_sum fun j _ => sub j
      _ = B.card * (P*(2^n)^D) := by rw [sum_const,smul_eq_mul]
      _ ≤ 2^D * (P*(2^n)^D) := Nat.mul_le_mul_right _ (card.trans hD)
      _ = _ := by rw [pow_succ,mul_pow]; ring

/-- A half-scale cover costs at most one factor of P per halving. -/
theorem dyadic_clog {P : ℕ} (p : C.HalfPacking P) :
    C.Packing (Nat.clog 2 P) P :=
  C.dyadic_of_le_pow p (Nat.le_pow_clog (by decide) P)

theorem dyadic {P : ℕ} (p : C.HalfPacking P) : C.Packing P P :=
  C.dyadic_of_le_pow p Nat.lt_two_pow_self.le

end BGT.Local.Chart
end

/- Halving -/
noncomputable section
namespace BGT.Local.Paths.Regular
open Classical Finset
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable (h : L.Covered K A) (R : Regular L A K)

/-- The full preimage of a chart ball of radius a in the quotient window. -/
def ballFin (a : ℝ) := (R.inner_finite h (a/10)).toFinset

theorem mem_ballFin {a : ℝ} {x : G} : x ∈ R.ballFin h a ↔ x ∈ R.inner (a/10) :=
  Set.Finite.mem_toFinset _

theorem ball_window {a : ℝ} (le : a ≤ 1) {x : G} (hx : x ∈ R.ballFin h a) :
    x ∈ R.inner 1 :=
  R.mono (by linarith : a/10 ≤ 1) ((R.mem_ballFin h).mp hx)

theorem ball_size_le {a : ℝ} (le : a ≤ 1) {x : G} (hx : x ∈ R.ballFin h a) :
    (R.chart h).d (R.pi h x) ≤ a := by
  change R.size _ ≤ a
  rw [R.size_pi h (R.ball_window h le hx)]
  linarith only [((R.mem_ballFin h).mp hx).2]

/-- Lift the left difference of nearby classes using the actual representatives.
The lift keeps track of all the points of a fiber. -/
theorem difference_mem_at {a b : ℝ} (le : a ≤ 1/10) {x y : G}
    (hx : x ∈ R.ballFin h a) (hy : y ∈ R.ballFin h a)
    (near : (R.chart h).dist (R.pi h x) (R.pi h y) < b) :
    L.total (L.inv x) y ∈ R.ballFin h b := by
  have sm : a ≤ 1 := le.trans (by norm_num)
  have p := R.ball_window h sm hx
  have q := R.ball_window h sm hy
  have b := (R.chart h).binary (x := (R.quotient h).inv (R.pi h x)) (y := R.pi h y)
    (by rw [(R.chart h).inv]; linarith [R.ball_size_le h sm hx,R.ball_size_le h sm hy])
  have eq : (R.quotient h).inv (R.pi h x) = R.pi h (L.inv x) := R.flip_pi h p
  unfold Chart.dist at near
  rw [eq] at near b
  obtain ⟨z,hz,ez,m⟩ := R.lift h (R.inverse h p) q b
  rw [← ez] at near
  change R.size (R.pi h z) < _ at near
  rw [R.size_pi h hz] at near
  rw [L.total_eq m,R.mem_ballFin]
  exact ⟨hz.1,by linarith⟩

theorem difference_mem {a : ℝ} (le : a ≤ 1/10) {x y : G}
    (hx : x ∈ R.ballFin h a) (hy : y ∈ R.ballFin h a)
    (near : (R.chart h).dist (R.pi h x) (R.pi h y) < a/2) :
    L.total (L.inv x) y ∈ R.ballFin h (a/2) := by
  exact R.difference_mem_at h le hx hy near

theorem halve {a : ℝ} (pos : 0 < a) (le : a ≤ 1/10) {P : ℕ}
    (pack : (R.chart h).HalfPacking P) :
    (R.ballFin h a).card ≤ P * (R.ballFin h (a/2)).card := by
  let S := R.ballFin h a
  let T := R.ballFin h (a/2)
  let f := fun x : ↥S => R.pi h x.val
  obtain ⟨B,pk,cover⟩ := (R.chart h).cover pos le f
    (fun x => R.ball_size_le h (le.trans (by norm_num)) x.property)
  have card : B.card ≤ P := by simpa using pack a pos le _ pk
  choose c hc close using cover
  let diff := fun x : ↥S => L.total (L.inv (c x).val) x.val
  have mem (x : ↥S) : diff x ∈ T :=
    R.difference_mem h le (c x).property x.property (close x)
  let F : ↥S → ↥B × ↥T := fun x => (⟨c x,hc x⟩,⟨diff x,mem x⟩)
  have inj : Function.Injective F := by
    intro x y he
    have e : c x = c y := congrArg (fun z : ↥B × ↥T => z.1.val) he
    have d : diff x = diff y := congrArg (fun z : ↥B × ↥T => z.2.val) he
    have sw (v : ↥S) := R.ball_window h (le.trans (by norm_num)) v.property
    have tw := R.ball_window h (by linarith : a/2 ≤ 1) (mem y)
    have m (v : ↥S) : L.mul (L.inv (c v).val) v.val (diff v) :=
      total_mul h (R.inverse h (sw (c v))).1.1 (sw v).1.1 (by decide)
    have mx := m x
    rw [e,d] at mx
    exact Subtype.ext ((cancellative_four h (V := R.inner 1) (fun _ z => z.1.1)).1
      _ (R.inverse h (sw (c y))) _ (sw x) _ (sw y) _ tw mx (m y))
  have b := Fintype.card_le_of_injective F inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at b
  exact b.trans (Nat.mul_le_mul_right _ card)

theorem iterate_halves {P : ℕ} (pack : (R.chart h).HalfPacking P) (j : ℕ)
    {a : ℝ} (pos : 0 < a) (le : a ≤ 1/10) :
    (R.ballFin h a).card ≤ P^j * (R.ballFin h (a/2^j)).card := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    apply (R.halve h pos le pack).trans
    rw [pow_succ',pow_succ',← div_div,mul_assoc]
    exact Nat.mul_le_mul_left P (ih (by positivity) (by linarith))

theorem covered_density {P : ℕ} (pack : (R.chart h).HalfPacking P) (j : ℕ)
    {a : ℝ} (scale : (1/1000:ℝ)/2^j ≤ a) {F : Finset G}
    (sub : R.inner (a/10) ⊆ F) :
    A.card ≤ densityCount K (1/1000) * P^j * F.card := by
  have big := R.small_density h (a := 1/1000) (by norm_num) (B := R.ballFin h (1/1000))
    (fun _ hx => (R.mem_ballFin h).mpr hx)
  have small := R.iterate_halves h pack j (a := 1/1000) (by norm_num) (by norm_num)
  rw [mul_assoc]
  apply big.trans
  apply Nat.mul_le_mul_left
  apply small.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro x hx
  exact sub (R.mono (by linarith : (1/1000:ℝ)/2^j/10 ≤ a/10) ((R.mem_ballFin h).mp hx))

end BGT.Local.Paths.Regular
end

/- Powers -/
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} (L : Local G)

def block (u : G) (k : ℤ) := List.replicate k.natAbs (if 0 ≤ k then u else L.inv u)
def zpower (u : G) (k : ℤ) := L.val (L.block u k)

@[simp] theorem block_nat (x : G) (n : ℕ) :
    L.block x n = List.replicate n x := by simp [block]
@[simp] theorem block_neg_nat (x : G) (n : ℕ) :
    L.block x (-(n:ℤ)) = List.replicate n (L.inv x) := by
  cases n with
  | zero => simp [block]
  | succ n => rw [block,Int.natAbs_neg,Int.natAbs_natCast,if_neg (by omega)]
@[simp] theorem zpower_zero (x : G) : L.zpower x 0 = L.e := rfl
@[simp] theorem zpower_one (x : G) : L.zpower x 1 = x := L.total_eq (L.right _)

theorem zpower_nat_step (x : G) (n : ℕ) :
    L.zpower x (n+1) = L.total x (L.zpower x n) := by
  rw [← Int.natCast_succ,zpower,zpower,block_nat,block_nat,List.replicate_succ]
  rfl

theorem zpower_neg_step (x : G) (n : ℕ) :
    L.zpower x (-↑n-1) = L.total (L.inv x) (L.zpower x (-↑n)) := by
  rw [show -(n:ℤ)-1 = -↑(n+1:ℕ) by omega,zpower,zpower,block_neg_nat,block_neg_nat,
    List.replicate_succ]
  rfl

namespace Chart
variable {L} (C : Chart L)

def bill (u : G) (k : ℤ) := |(k:ℝ)| * C.d u

theorem bill_nn (u : G) (k : ℤ) : 0 ≤ C.bill u k := mul_nonneg (abs_nonneg _) (C.nn _)
@[simp] theorem bill_nat (u : G) (n : ℕ) : C.bill u n = n*C.d u := by simp [bill]
@[simp] theorem bill_neg (u : G) (k : ℤ) : C.bill u (-k) = C.bill u k := by simp [bill]
@[simp] theorem bill_zero (u : G) : C.bill u 0 = 0 := by simp [bill]
@[simp] theorem bill_one (u : G) : C.bill u 1 = C.d u := by simp [bill]

theorem bill_add (u : G) (k l : ℤ) : C.bill u (k+l) ≤ C.bill u k + C.bill u l := by
  simp only [bill,Int.cast_add,← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (C.nn _)

theorem bill_ge {k : ℤ} (ne : k ≠ 0) (u : G) : C.d u ≤ C.bill u k := by
  have b : (1:ℝ) ≤ k.natAbs := by exact_mod_cast Int.natAbs_pos.mpr ne
  rw [Nat.cast_natAbs,Int.cast_abs] at b
  exact le_mul_of_one_le_left (C.nn _) b

@[simp] theorem cost_block (u : G) (k : ℤ) : weightSum C.d (L.block u k) = C.bill u k := by
  rw [block,weightSum_replicate,Nat.cast_natAbs,Int.cast_abs,bill]
  split <;> simp [C.inv]

theorem power_le {u : G} {k : ℤ} (le : C.bill u k ≤ 1) :
    C.d (L.zpower u k) ≤ 2*C.bill u k := by
  have hs := C.short (L.block u k) (by rwa [cost_block])
  rw [cost_block] at hs
  exact hs

theorem power_ge {u : G} {k : ℤ} (le : C.bill u k ≤ 1) :
    99/100*C.bill u k ≤ C.d (L.zpower u k) := by
  have e : (k.natAbs:ℝ)*C.d (if 0 ≤ k then u else L.inv u) = C.bill u k := by
    rw [Nat.cast_natAbs,Int.cast_abs,bill]
    split <;> simp [C.inv]
  rw [← e,← mul_assoc]
  exact C.power_lower _ _ (e.le.trans le)

theorem power_succ (u : G) (k : ℤ) (le : C.d u + C.bill u k ≤ 1/5) :
    L.zpower u (1+k) = L.total u (L.zpower u k) := by
  cases k with
  | ofNat n => rw [add_comm]; exact L.zpower_nat_step u n
  | negSucc n =>
    have e : (Int.negSucc n) = -(n:ℤ)-1 := by omega
    rw [e,show 1+(-(n:ℤ)-1) = -(n:ℤ) by omega,L.zpower_neg_step]
    rw [Int.negSucc_eq,← Int.natCast_succ,C.bill_neg,C.bill_nat,Nat.cast_succ] at le
    have d := C.nn u
    have b := C.power_le (u := u) (k := -(n:ℤ)) (by rw [bill_neg,bill_nat]; nlinarith)
    rw [bill_neg,bill_nat] at b
    rw [← C.assoc (by rw [C.inv]; nlinarith),L.total_eq (L.rightInv _),L.total_eq (L.left _)]

theorem power_pred (u : G) (k : ℤ) (le : C.d u + C.bill u k ≤ 1/5) :
    L.zpower u (-1+k) = L.total (L.inv u) (L.zpower u k) := by
  by_cases a : k ≤ 0
  · obtain ⟨n,e⟩ : ∃ n : ℕ, k = -(n:ℤ) := ⟨(-k).toNat,by omega⟩
    rw [e,show -1+ -(n:ℤ) = -↑n-1 by omega,L.zpower_neg_step]
  obtain ⟨n,e⟩ : ∃ n : ℕ, k = n+1 := ⟨(k-1).toNat,by omega⟩
  rw [e,show -1+((n:ℤ)+1) = (n:ℤ) by omega,L.zpower_nat_step]
  rw [e,← Int.natCast_succ,bill_nat,Nat.cast_succ] at le
  have d := C.nn u
  have b := C.power_le (u := u) (k := n) (by rw [bill_nat]; nlinarith)
  rw [bill_nat] at b
  rw [C.left_undo (by nlinarith)]

theorem power_add {u : G} {k l : ℤ} (le : C.bill u k + C.bill u l ≤ 1/5) :
    L.total (L.zpower u k) (L.zpower u l) = L.zpower u (k+l) := by
  have d := C.nn u
  have a := C.bill_nn u l
  have b := C.power_le (u := u) (k := l) (by linarith [C.bill_nn u k])
  induction k using Int.induction_on with
  | zero => rw [zpower_zero,L.total_eq (L.left _),zero_add]
  | succ n ih =>
    have e : C.bill u (↑n+1) = C.bill u n + C.d u := by
      rw [← Int.natCast_succ,bill_nat,bill_nat,Nat.cast_succ]; ring
    rw [e] at le
    have r := C.power_le (u := u) (k := n) (by linarith)
    rw [zpower_nat_step,C.assoc (by linarith [C.bill_nn u n]),ih (by linarith),
      show (n:ℤ)+1+l = 1+(n+l) by omega,C.power_succ u _ (by linarith [C.bill_add u n l])]
  | pred n ih =>
    have e : C.bill u (-↑n-1) = C.bill u (-↑n) + C.d u := by
      rw [show -(n:ℤ)-1 = -↑(n+1:ℕ) by omega,bill_neg,bill_neg,bill_nat,bill_nat,Nat.cast_succ]; ring
    rw [e] at le
    have r := C.power_le (u := u) (k := -(n:ℤ)) (by linarith)
    rw [zpower_neg_step,C.assoc (by rw [C.inv]; linarith [C.bill_nn u (-↑n)]),ih (by linarith),
      show -(n:ℤ)-1+l = -1+(-↑n+l) by omega,C.power_pred u _ (by linarith [C.bill_add u (-↑n) l])]

theorem power_neg {u : G} {k : ℤ} (le : C.bill u k ≤ 1/10) :
    L.inv (L.zpower u k) = L.zpower u (-k) := by
  have p := C.power_le (le.trans (by norm_num))
  have b := C.power_le (u := u) (k := -k) (by rw [bill_neg]; linarith)
  rw [bill_neg] at b
  have m := C.binary (x := L.zpower u (-k)) (y := L.zpower u k) (by linarith)
  rw [C.power_add (by rw [bill_neg]; linarith),neg_add_cancel,zpower_zero] at m
  exact inverse_of_left m

end Chart
end BGT.Local
end

/- Central -/
noncomputable section
namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} {C : Chart L}

structure Direction (C : Chart L) where
  u : G
  ne : u ≠ L.e
  minimal : ∀ x, x ≠ L.e → C.d u ≤ C.d x
  small : C.d u ≤ 1/10000

theorem direction_of_small (C : Chart L) {x : G} (ne : x ≠ L.e) (hx : C.d x ≤ 1/10000) :
    ∃ U : C.Direction, C.d U.u ≤ C.d x := by
  have := C.finite
  have : Fintype G := Fintype.ofFinite G
  let B := Finset.univ.filter (fun y => y ≠ L.e)
  obtain ⟨u,hu,min⟩ := Finset.exists_min_image B C.d
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
  have b := min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
  exact ⟨⟨u,(Finset.mem_filter.mp hu).2,
    fun y hy => min y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩),b.trans hx⟩,b⟩

namespace Direction
variable (U : C.Direction)

theorem pos : 0 < C.d U.u := (C.nn _).lt_of_ne (Ne.symm (mt (C.zero _).mp U.ne))

theorem central {u x : G} (e : C.d u = C.d U.u) (hx : C.d x ≤ 1/1000) :
    L.total u x = L.total x u := by
  obtain ⟨z,m,b⟩ := C.bracket u x (by linarith [U.small])
  have ez : z = L.e := by
    by_contra ne
    have ub := mul_le_mul_of_nonneg_left hx U.pos.le
    rw [e] at b
    linarith only [ub,b,U.minimal z ne,U.pos]
  rw [ez] at m
  exact L.unique m (L.right _)

theorem power_central {k : ℤ} {x : G} (le : C.bill U.u k ≤ 1/100)
    (hx : C.d x ≤ 1/1000) : L.total (L.zpower U.u k) x = L.total x (L.zpower U.u k) := by
  have aux (u : G) (e : C.d u = C.d U.u) (n : ℕ) (b : (n:ℝ)*C.d u ≤ 1/100) :
      L.total (L.val (List.replicate n u)) x = L.total x (L.val (List.replicate n u)) := by
    induction n with
    | zero => exact (L.total_eq (L.left _)).trans (L.total_eq (L.right _)).symm
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at b
      have p := C.nn u
      have f := C.short (List.replicate n u) (by rw [weightSum_replicate]; linarith)
      rw [weightSum_replicate] at f
      have d := U.small
      rw [List.replicate_succ]
      change L.total (L.total u (L.val (List.replicate n u))) x = L.total x (L.total u (L.val (List.replicate n u)))
      rw [C.assoc (by linarith),ih (by linarith),← C.assoc (by linarith),
        U.central e hx,C.assoc (by linarith)]
  unfold zpower block
  apply aux
  · split <;> simp [C.inv]
  · rw [Nat.cast_natAbs,Int.cast_abs]
    split <;> simpa only [C.inv, bill] using le

/-- Equality in the central quotient, also used to compare products
that temporarily leave the ball of chosen representatives. -/
def Related (x y : G) : Prop :=
  ∃ k : ℤ, C.bill U.u k ≤ 1/100 ∧ L.total x (L.zpower U.u k) = y

theorem refl (x : G) : U.Related x x :=
  ⟨0,by simp,by rw [zpower_zero,L.total_eq (L.right _)]⟩

theorem symm {x y : G} (hx : C.d x ≤ 1/1000) (r : U.Related x y) : U.Related y x := by
  obtain ⟨k,b,rfl⟩ := r
  have p := C.power_le (b.trans (by norm_num))
  have p' := C.power_le (u := U.u) (k := -k) (by rw [bill_neg]; linarith)
  rw [bill_neg] at p'
  refine ⟨-k,by rwa [bill_neg],?_⟩
  rw [C.assoc (by linarith),C.power_add (by rw [bill_neg]; linarith),add_neg_cancel,
    zpower_zero,L.total_eq (L.right _)]

theorem related_cost {x y : G} {k : ℤ} (hx : C.d x ≤ 1/1000) (hy : C.d y ≤ 1/1000)
    (le : C.bill U.u k ≤ 1/10) (e : L.total x (L.zpower U.u k) = y) :
    C.bill U.u k ≤ 3*(C.d x + C.d y) := by
  have p := C.power_le (le.trans (by norm_num))
  have b := C.total_le (x := L.inv x) (y := y) (by rw [C.inv]; linarith)
  rw [C.inv] at b
  have q : L.total (L.inv x) y = L.zpower U.u k := by
    rw [← e,C.left_undo (by linarith)]
  rw [q] at b
  linarith only [C.power_ge (le.trans (by norm_num)),b,C.nn x,C.nn y]

theorem trans {x y z : G} (hx : C.d x ≤ 1/1000) (_hy : C.d y ≤ 1/1000)
    (hz : C.d z ≤ 1/1000) (a : U.Related x y) (b : U.Related y z) : U.Related x z := by
  obtain ⟨k,bk,ek⟩ := a
  obtain ⟨l,bl,el⟩ := b
  have p := C.power_le (bk.trans (by norm_num))
  have q := C.power_le (bl.trans (by norm_num))
  have e : L.total x (L.zpower U.u (k+l)) = z := by
    rw [← C.power_add (by linarith),← C.assoc (by linarith),ek,el]
  have s := U.related_cost hx hz (by linarith [C.bill_add U.u k l]) e
  exact ⟨k+l,by linarith,e⟩

theorem inv_related {x y : G} (hx : C.d x ≤ 1/1000) (r : U.Related x y) :
    U.Related (L.inv x) (L.inv y) := by
  obtain ⟨k,b,rfl⟩ := r
  have p := C.power_le (b.trans (by norm_num))
  refine ⟨-k,by rwa [bill_neg],?_⟩
  rw [C.inv_total (by linarith),C.power_neg (by linarith),
    U.power_central (by rw [bill_neg]; exact b) (by rw [C.inv]; exact hx)]

theorem mul_right {x y z : G} (hx : C.d x ≤ 1/1000) (hz : C.d z ≤ 1/1000)
    (r : U.Related x y) : U.Related (L.total x z) (L.total y z) := by
  obtain ⟨k,b,rfl⟩ := r
  have p := C.power_le (b.trans (by norm_num))
  refine ⟨k,b,?_⟩
  rw [C.assoc (by linarith),← U.power_central b hz,← C.assoc (by linarith)]

theorem mul_left {x y z : G} (hx : C.d x ≤ 1/1000) (hz : C.d z ≤ 1/1000)
    (r : U.Related x y) : U.Related (L.total z x) (L.total z y) := by
  obtain ⟨k,b,rfl⟩ := r
  have p := C.power_le (b.trans (by norm_num))
  exact ⟨k,b,C.assoc (by linarith)⟩

theorem mul_small {x y : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000) :
    C.d (L.total x y) ≤ 1/1000 :=
  (C.total_le (by linarith)).trans (by linarith)

theorem mul_related {x y a b : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000)
    (ha : C.d a ≤ 1/10000) (hb : C.d b ≤ 1/10000) (r : U.Related x a) (s : U.Related y b) :
    U.Related (L.total x y) (L.total a b) :=
  U.trans (mul_small hx hy) (mul_small ha hy) (mul_small ha hb)
    (U.mul_right (by linarith) (by linarith) r) (U.mul_left (by linarith) (by linarith) s)

end Direction
end BGT.Local.Chart
end

/- Removal -/
noncomputable section
namespace BGT.Local.Chart.Direction
open Classical
variable {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)

def relation : Setoid {x // C.d x ≤ 1/10000} where
  r x y := U.Related x.val y.val
  iseqv := ⟨fun x => U.refl x.val,fun {x _} => U.symm (x.property.trans (by norm_num)),
    fun {x y z} => U.trans (x.property.trans (by norm_num)) (y.property.trans (by norm_num))
      (z.property.trans (by norm_num))⟩

abbrev Q := Quotient U.relation

def pi (x : G) : U.Q :=
  Quotient.mk U.relation (if p : C.d x ≤ 1/10000 then ⟨x,p⟩ else ⟨L.e,by rw [C.unit]; norm_num⟩)

theorem pi_eq {x y : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000) :
    U.pi x = U.pi y ↔ U.Related x y := by
  rw [pi,pi,dif_pos hx,dif_pos hy]
  exact ⟨Quotient.exact,fun r => Quotient.sound (s := U.relation) (a := ⟨x,hx⟩) (b := ⟨y,hy⟩) r⟩

theorem representative (a : U.Q) :
    ∃ x, C.d x ≤ 1/10000 ∧ U.pi x = a ∧
      ∀ y, C.d y ≤ 1/10000 → U.pi y = a → C.d x ≤ C.d y := by
  have := C.finite
  have : Fintype G := Fintype.ofFinite G
  let B := Finset.univ.filter (fun x => C.d x ≤ 1/10000 ∧ U.pi x = a)
  have ex : B.Nonempty := by
    obtain ⟨x,e⟩ := Quotient.exists_rep a
    refine ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property,?_⟩⟩
    rwa [pi,dif_pos x.property]
  obtain ⟨x,hx,b⟩ := Finset.exists_min_image B C.d ex
  exact ⟨x,(Finset.mem_filter.mp hx).2.1,(Finset.mem_filter.mp hx).2.2,
    fun y hy e => b y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy,e⟩)⟩

def rep (a : U.Q) := (U.representative a).choose

theorem small_rep (a : U.Q) : C.d (U.rep a) ≤ 1/10000 :=
  (U.representative a).choose_spec.1
theorem wide_rep (a : U.Q) : C.d (U.rep a) ≤ 1/1000 :=
  (U.small_rep a).trans (by norm_num)
theorem pi_rep (a : U.Q) : U.pi (U.rep a) = a := (U.representative a).choose_spec.2.1
theorem shortest_rep {x : G} (hx : C.d x ≤ 1/10000) : C.d (U.rep (U.pi x)) ≤ C.d x :=
  (U.representative _).choose_spec.2.2 x hx rfl
theorem rep_related {x : G} (hx : C.d x ≤ 1/10000) : U.Related (U.rep (U.pi x)) x :=
  (U.pi_eq (U.small_rep _) hx).mp (U.pi_rep _)

theorem finiteQ : Finite U.Q := by
  have := C.finite
  exact Finite.of_injective U.rep (Function.LeftInverse.injective U.pi_rep)

theorem rep_e : U.rep (U.pi L.e) = L.e := by
  apply (C.zero _).mp
  exact le_antisymm ((U.shortest_rep (by rw [C.unit]; norm_num : C.d L.e ≤ 1/10000)).trans_eq
    C.unit) (C.nn _)

def flip (a : U.Q) := U.pi (L.inv (U.rep a))

theorem inv_small (a : U.Q) : C.d (L.inv (U.rep a)) ≤ 1/10000 := by
  rw [C.inv]
  exact U.small_rep a

theorem flip_pi {x : G} (hx : C.d x ≤ 1/10000) : U.flip (U.pi x) = U.pi (L.inv x) :=
  (U.pi_eq (U.inv_small _) (by rwa [C.inv])).mpr
    (U.inv_related (U.wide_rep _) (U.rep_related hx))

theorem flip_flip (a : U.Q) : U.flip (U.flip a) = a := by
  unfold flip
  change U.flip (U.pi (L.inv (U.rep a))) = a
  rw [U.flip_pi (U.inv_small a),inverse_of_left (L.rightInv _),U.pi_rep]

theorem flip_size (a : U.Q) : C.d (U.rep (U.flip a)) = C.d (U.rep a) := by
  have b (x : U.Q) : C.d (U.rep (U.flip x)) ≤ C.d (U.rep x) :=
    (U.shortest_rep (U.inv_small x)).trans_eq (C.inv _)
  have e := b (U.flip a)
  rw [U.flip_flip] at e
  exact le_antisymm (b _) e

def mult (a b c : U.Q) := U.Related (L.total (U.rep a) (U.rep b)) (U.rep c)

theorem mult_iff {x y z : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000)
    (hz : C.d z ≤ 1/10000) :
    U.mult (U.pi x) (U.pi y) (U.pi z) ↔ U.Related (L.total x y) z := by
  have hxy := mul_small hx hy
  have hu := mul_small (U.small_rep (U.pi x)) (U.small_rep (U.pi y))
  have p := U.mul_related (U.small_rep _) (U.small_rep _) hx hy
    (U.rep_related hx) (U.rep_related hy)
  have q := U.rep_related hz
  have wz : C.d z ≤ 1/1000 := hz.trans (by norm_num)
  exact ⟨fun r => U.trans hxy (U.wide_rep _) wz
    (U.trans hxy hu (U.wide_rep _) (U.symm hu p) r) q,
    fun r => U.trans hu wz (U.wide_rep _) (U.trans hu hxy wz p r) (U.symm (U.wide_rep _) q)⟩

theorem same {a b : U.Q} (r : U.Related (U.rep a) (U.rep b)) : a = b := by
  have e := (U.pi_eq (U.small_rep a) (U.small_rep b)).mpr r
  rwa [U.pi_rep,U.pi_rep] at e

theorem triple (a b c : U.Q) :
    C.d (L.total (L.total (U.rep a) (U.rep b)) (U.rep c)) ≤ 1/1000 := by
  have t := C.total_le (x := U.rep a) (y := U.rep b)
    (by linarith [U.small_rep a,U.small_rep b])
  exact (C.total_le (by linarith [U.small_rep a,U.small_rep b,U.small_rep c])).trans
    (by linarith [U.small_rep a,U.small_rep b,U.small_rep c])

def quotient : Local U.Q where
  e := U.pi L.e
  inv := U.flip
  mul := U.mult
  unique := by
    intro a b x y p q
    have d := mul_small (U.small_rep a) (U.small_rep b)
    exact U.same (U.trans (U.wide_rep x) d (U.wide_rep y) (U.symm d p) q)
  assoc := by
    intro a b c ab bc x y p q r s
    have d := mul_small (U.small_rep ab) (U.small_rep c)
    have e := mul_small (U.small_rep a) (U.small_rep bc)
    have t := U.triple a b c
    have i := U.mul_right (mul_small (U.small_rep a) (U.small_rep b)) (U.wide_rep c) p
    have j := U.mul_left (mul_small (U.small_rep b) (U.small_rep c)) (U.wide_rep a) q
    rw [← C.assoc (by linarith [U.small_rep a,U.small_rep b,U.small_rep c])] at j
    exact U.same (U.trans (U.wide_rep x) t (U.wide_rep y)
      (U.symm t (U.trans t d (U.wide_rep x) i r)) (U.trans t e (U.wide_rep y) j s))
  left := by
    intro a
    rw [mult,U.rep_e,L.total_eq (L.left _)]
    exact U.refl _
  right := by
    intro a
    rw [mult,U.rep_e,L.total_eq (L.right _)]
    exact U.refl _
  leftInv := by
    intro a
    have p := (U.mult_iff (U.inv_small a) (U.small_rep a)
      (by rw [C.unit]; norm_num : C.d L.e ≤ 1/10000)).mpr
      (by rw [L.total_eq (L.leftInv _)]; exact U.refl _)
    rw [U.pi_rep] at p
    exact p
  rightInv := by
    intro a
    have p := (U.mult_iff (U.small_rep a) (U.inv_small a)
      (by rw [C.unit]; norm_num : C.d L.e ≤ 1/10000)).mpr
      (by rw [L.total_eq (L.rightInv _)]; exact U.refl _)
    rw [U.pi_rep] at p
    exact p

theorem descend {x y z : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000)
    (hz : C.d z ≤ 1/10000) (m : L.mul x y z) :
    U.quotient.mul (U.pi x) (U.pi y) (U.pi z) :=
  (U.mult_iff hx hy hz).mpr (by rw [L.total_eq m]; exact U.refl z)

theorem cancel : U.quotient.Cancellative Set.univ := by
  have undo {a b c : U.Q} (p : U.mult a b c) :
      U.mult (U.flip a) c b ∧ U.mult c (U.flip b) a ∧ U.mult (U.flip b) (U.flip a) (U.flip c) := by
    have ha := U.small_rep a
    have hb := U.small_rep b
    have hc := U.small_rep c
    have d := mul_small ha hb
    have u := U.mul_left d (U.inv_small a |>.trans (by norm_num : (1:ℝ)/10000 ≤ 1/1000)) p
    have v := U.mul_right d (U.inv_small b |>.trans (by norm_num : (1:ℝ)/10000 ≤ 1/1000)) p
    have w := U.inv_related d p
    rw [C.left_undo (by linarith)] at u
    rw [C.assoc (by rw [C.inv]; linarith),L.total_eq (L.rightInv _),L.total_eq (L.right _)] at v
    rw [C.inv_total (by linarith)] at w
    have m := (U.mult_iff (U.inv_small a) hc hb).mpr (U.symm (U.wide_rep b) u)
    have n := (U.mult_iff hc (U.inv_small b) ha).mpr (U.symm (U.wide_rep a) v)
    rw [U.pi_rep,U.pi_rep] at m n
    exact ⟨m,n,(U.mult_iff (U.inv_small _) (U.inv_small _) (U.inv_small _)).mpr w⟩
  refine ⟨?_,?_,?_⟩
  · intro a _ b _ c _ z _ p q
    exact U.quotient.unique (undo p).1 (undo q).1
  · intro a _ b _ c _ z _ p q
    exact U.quotient.unique (undo p).2.1 (undo q).2.1
  intro a _ b _ x _ y _ p q
  exact U.quotient.unique (undo p).2.2 q

end BGT.Local.Chart.Direction
end

/- Project -/
noncomputable section
namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} {C : Chart L}

theorem zpower_error (C : Chart L) (u : G) (k : ℤ)
    (sm : 2*C.d u ≤ 1) (le : C.bill u k ≤ 1) (i : C.I) :
    |C.v (L.zpower u k) i - k*C.v u i| ≤ (C.bill u k)^2 / 100 := by
  have b := C.estimate (L.block u k) (by rwa [cost_block]) i
  rw [cost_block] at b
  unfold zpower block at *
  rw [weightSum_replicate,Nat.cast_natAbs,Int.cast_abs] at b
  by_cases hk : 0 ≤ k
  · rw [if_pos hk,abs_of_nonneg (by exact_mod_cast hk : (0:ℝ) ≤ k)] at b
    rw [if_pos hk]
    exact b.trans (by nlinarith [sq_nonneg (C.bill u k)])
  rw [if_neg hk] at b ⊢
  have hi : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  rw [abs_of_nonpos (by linarith : (k:ℝ) ≤ 0)] at b
  have err := mul_le_mul_of_nonneg_left (C.inv_error u sm i) (by linarith : 0 ≤ -(k:ℝ))
  have d : -(k:ℝ)*(C.d u)^2 ≤ (C.bill u k)^2 := by
    rw [bill,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have a1 := mul_le_mul_of_nonneg_left (le_abs_self (C.v (L.inv u) i + C.v u i))
    (by linarith : 0 ≤ -(k:ℝ))
  have a2 := mul_le_mul_of_nonneg_left (neg_le_abs (C.v (L.inv u) i + C.v u i))
    (by linarith : 0 ≤ -(k:ℝ))
  rw [abs_le] at b ⊢
  constructor <;> linarith only [b.1,b.2,a1,a2,err,d,sq_nonneg (C.bill u k)]

namespace Direction
variable (U : C.Direction)

/-- A coordinate that sees at least half the length of the direction
defines a linear projection of norm at most three. -/
theorem pivot_exists : ∃ i, C.d U.u / 2 < |C.v U.u i| := by
  by_contra! no
  linarith [C.sup U.u _ (half_pos U.pos).le no,U.pos]

def pivot := U.pivot_exists.choose
def ratio (i : C.I) := C.v U.u i / C.v U.u U.pivot
def proj (x : G) (i : C.I) := C.v x i - U.ratio i * C.v x U.pivot

theorem pivot_bound : C.d U.u / 2 < |C.v U.u U.pivot| := U.pivot_exists.choose_spec

theorem pivot_pos : 0 < |C.v U.u U.pivot| := (half_pos U.pos).trans U.pivot_bound

theorem ratio_le (i : C.I) : |U.ratio i| ≤ 2 := by
  rw [ratio,abs_div,div_le_iff₀ U.pivot_pos]
  linarith [U.pivot_bound,C.coord U.u i]

theorem proj_bound (x : G) (i : C.I) : |U.proj x i| ≤ 3*C.d x := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have e := mul_le_mul (U.ratio_le i) (C.coord x U.pivot) (abs_nonneg _) (by norm_num)
  linarith only [e,C.coord x i]

theorem proj_sub (x y : G) (k : ℤ) {b : ℝ}
    (bd : ∀ i, |C.v x i - C.v y i - k*C.v U.u i| ≤ b) (i : C.I) :
    |U.proj x i - U.proj y i| ≤ 3*b := by
  have e : U.ratio i * C.v U.u U.pivot = C.v U.u i :=
    div_mul_cancel₀ _ (abs_pos.mp U.pivot_pos)
  have eq : U.proj x i - U.proj y i =
      (C.v x i - C.v y i - k*C.v U.u i) -
      U.ratio i * (C.v x U.pivot - C.v y U.pivot - k*C.v U.u U.pivot) := by
    unfold proj
    linarith only [congrArg (fun z : ℝ => k*z) e]
  rw [eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have p := mul_le_mul (U.ratio_le i) (bd U.pivot) (abs_nonneg _) (by norm_num)
  linarith only [bd i,p]

theorem rounded (x : G) (hx : x ≠ L.e) :
    ∃ k : ℤ, C.bill U.u k ≤ 3*C.d x ∧
      ∀ i, |C.v x i - k*C.v U.u i| ≤ |U.proj x i| + C.d x/2 := by
  let a := C.v x U.pivot / C.v U.u U.pivot
  let k := ⌊a+1/2⌋
  have round : |a - k| ≤ 1/2 := abs_le.mpr
    ⟨by linarith [show (k:ℝ) ≤ a+1/2 from Int.floor_le _],
      by linarith [show a+1/2 < (k:ℝ)+1 from Int.lt_floor_add_one _]⟩
  have b : |a| * C.d U.u ≤ 2*C.d x := by
    have p : |a| * |C.v U.u U.pivot| ≤ C.d x := by
      rw [← abs_mul,show a * C.v U.u U.pivot = C.v x U.pivot from
        div_mul_cancel₀ _ (abs_pos.mp U.pivot_pos)]
      exact C.coord x _
    linarith only [p,mul_le_mul_of_nonneg_left U.pivot_bound.le (abs_nonneg a)]
  refine ⟨k,?_,?_⟩
  · have e := abs_sub_abs_le_abs_sub (k:ℝ) a
    rw [abs_sub_comm] at e
    unfold bill
    linarith only [mul_le_mul_of_nonneg_right (e.trans round) U.pos.le,b,U.minimal x hx,U.pos]
  intro i
  have eq : C.v x i - k*C.v U.u i = U.proj x i + (a-k)*C.v U.u i := by
    unfold proj ratio a
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact (mul_le_mul round ((C.coord _ _).trans (U.minimal x hx)) (abs_nonneg _) (by norm_num)).trans_eq
    (by ring)

end Direction
end BGT.Local.Chart

namespace BGT.Local.Chart.Direction
open Classical
variable {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)

/-- If projection nearly erased a shortest lift, rounding the component
in the removed direction would give a strictly shorter lift. -/
theorem proj_lower (a : U.Q) (c : ℝ) (hc : 0 ≤ c)
    (b : ∀ i, |U.proj (U.rep a) i| ≤ c) : C.d (U.rep a) ≤ 4*c := by
  let x := U.rep a
  have hx : C.d x ≤ 1/10000 := U.small_rep _
  have nx := C.nn x
  by_contra! fail
  change 4*c < C.d x at fail
  have ne : x ≠ L.e := mt (C.zero x).mpr (by linarith)
  obtain ⟨k,bk,round⟩ := U.rounded x ne
  let y := L.zpower U.u (-k)
  let z := L.total x y
  have ny := C.nn y
  have by' : C.d y ≤ 6*C.d x := (C.power_le (by rw [bill_neg]; linarith)).trans
    (by rw [bill_neg]; linarith)
  have short : C.d z ≤ 9*C.d x/10 := by
    apply C.sup _ _ (by positivity)
    intro i
    have e := C.pair_error (x := x) (y := y) (by linarith) i
    have p := C.zpower_error U.u (-k) (by linarith [U.small])
      (by rw [bill_neg]; linarith) i
    rw [Int.cast_neg,bill_neg] at p
    have l := (round i).trans (add_le_add (b i) le_rfl)
    have t := pow_le_pow_left₀ (C.bill_nn U.u k) bk 2
    have u := pow_le_pow_left₀ (add_nonneg nx ny)
      (by linarith : C.d x + C.d y ≤ 7*C.d x) 2
    have d := mul_le_mul_of_nonneg_left hx nx
    change |C.v y i - _| ≤ _ at p
    change |C.v (L.total x y) i| ≤ _
    rw [abs_le] at e p l ⊢
    constructor <;> linarith only [e.1,e.2,p.1,p.2,l.1,l.2,t,u,d,nx,fail]
  have hz : C.d z ≤ 1/10000 := by linarith
  have same := (U.pi_eq hx hz).mpr ⟨-k,by rw [bill_neg]; linarith,rfl⟩
  have m := U.shortest_rep hz
  rw [← same,show U.pi x = a from U.pi_rep a] at m
  change C.d x ≤ C.d z at m
  linarith

def size (a : U.Q) := sSup (Set.range (fun i => |U.proj (U.rep a) i|) ∪ {0})
theorem size_bdd (a : U.Q) :
    BddAbove (Set.range (fun i => |U.proj (U.rep a) i|) ∪ {0}) := by
  refine ⟨3*C.d (U.rep a),?_⟩
  rintro _ (⟨i,rfl⟩|rfl)
  · exact U.proj_bound _ _
  exact mul_nonneg (by norm_num) (C.nn _)

theorem size_nn (a : U.Q) : 0 ≤ U.size a := le_csSup (U.size_bdd a) (.inr rfl)
theorem proj_size (a : U.Q) (i : C.I) : |U.proj (U.rep a) i| ≤ U.size a :=
  le_csSup (U.size_bdd a) (.inl ⟨i,rfl⟩)
theorem size_le {a : U.Q} {c : ℝ} (hc : 0 ≤ c) (bd : ∀ i, |U.proj (U.rep a) i| ≤ c) :
    U.size a ≤ c := by
  refine csSup_le ⟨0,Or.inr rfl⟩ ?_
  rintro _ (⟨i,rfl⟩|rfl)
  · exact bd i
  exact hc

def norm (a : U.Q) := 100000000 * max (U.size a) (U.size (U.flip a))

theorem norm_nn (a : U.Q) : 0 ≤ U.norm a :=
  mul_nonneg (by norm_num) ((U.size_nn a).trans (le_max_left _ _))
theorem norm_flip (a : U.Q) : U.norm (U.flip a) = U.norm a := by
  rw [norm,norm,U.flip_flip,max_comm]

theorem norm_lower (a : U.Q) : 25000000*C.d (U.rep a) ≤ U.norm a := by
  have l := U.proj_lower a _ (U.size_nn a) (U.proj_size a)
  unfold norm
  linarith only [l,le_max_left (U.size a) (U.size (U.flip a))]

theorem norm_upper (a : U.Q) : U.norm a ≤ 300000000*C.d (U.rep a) := by
  have b (x : U.Q) : U.size x ≤ 3*C.d (U.rep x) :=
    U.size_le (mul_nonneg (by norm_num) (C.nn _)) (U.proj_bound _)
  have c := b (U.flip a)
  rw [U.flip_size] at c
  unfold norm
  linarith only [max_le (b a) c]

theorem norm_zero (a : U.Q) : U.norm a = 0 ↔ a = U.quotient.e := by
  constructor
  · intro e
    have z := (C.zero _).mp (show C.d (U.rep a) = 0 by
      linarith [U.norm_lower a,C.nn (U.rep a)])
    exact (U.pi_rep a).symm.trans (congrArg U.pi z)
  rintro rfl
  change U.norm (U.pi L.e) = 0
  have b := U.norm_upper (U.pi L.e)
  rw [U.rep_e,C.unit,mul_zero] at b
  exact le_antisymm b (U.norm_nn _)

end BGT.Local.Chart.Direction
end

/- Rescale -/
noncomputable section
namespace BGT.Local.Chart.Direction
open Classical
variable {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)

theorem norm_pi {x : G} (hx : C.d x ≤ 1/10000) : U.norm (U.pi x) ≤ 300000000*C.d x :=
  (U.norm_upper _).trans (mul_le_mul_of_nonneg_left (U.shortest_rep hx) (by norm_num))

theorem pi_mul {x y : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000)
    (hz : C.d (L.total x y) ≤ 1/10000) :
    U.quotient.total (U.pi x) (U.pi y) = U.pi (L.total x y) :=
  U.quotient.total_eq (U.descend hx hy hz (C.binary (by linarith)))

theorem pi_word (w : List G) (le : weightSum C.d w ≤ 1/20000) :
    U.quotient.val (w.map U.pi) = U.pi (L.val w) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [weightSum_cons] at le
    have nx := C.nn x
    have ny := weightSum_nn C.nn w
    have p := C.short w (by linarith)
    have q := C.short (x::w) (by rw [weightSum_cons]; linarith)
    rw [weightSum_cons] at q
    change U.quotient.total (U.pi x) (U.quotient.val (w.map U.pi)) =
      U.pi (L.total x (L.val w))
    rw [ih (by linarith)]
    exact U.pi_mul (by linarith) (by linarith) (q.trans (by linarith))

theorem quotient_binary {x y : U.Q} (le : U.norm x + U.norm y ≤ 5) :
    U.quotient.mul x y (U.quotient.total x y) := by
  have b : C.d (U.rep x) + C.d (U.rep y) ≤ 1/20000 :=
    by linarith [U.norm_lower x,U.norm_lower y]
  have z := (C.total_le (b.trans (by norm_num))).trans (by linarith : 2*_ ≤ (1:ℝ)/10000)
  have m := U.descend (U.small_rep x) (U.small_rep y) z (C.binary (by linarith))
  rw [U.pi_rep,U.pi_rep] at m
  rwa [U.quotient.total_eq m]

theorem proj_word (w : List G) (le : weightSum C.d w ≤ 1) (i : C.I) :
    |U.proj (L.val w) i - weightSum (fun x => U.proj x i) w| ≤ (weightSum C.d w)^2/100 := by
  have e : weightSum (fun x => U.proj x i) w =
      weightSum (fun x => C.v x i) w - U.ratio i * weightSum (fun x => C.v x U.pivot) w := by
    clear le
    induction w with
    | nil => simp
    | cons x w ih => rw [weightSum_cons,weightSum_cons,weightSum_cons,ih,proj]; ring
  have a := C.estimate w le i
  have b := C.estimate w le U.pivot
  rw [e,proj,show ∀ x y z t r : ℝ, x-r*y-(z-r*t) = x-z-r*(y-t) by intros; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have p := mul_le_mul (U.ratio_le i) b (abs_nonneg _) (by norm_num)
  linarith only [a,p,sq_nonneg (weightSum C.d w)]

theorem rep_error {x : G} (hx : C.d x ≤ 1/10000) (i : C.I) :
    |U.proj (U.rep (U.pi x)) i - U.proj x i| ≤ 10*(C.d x)^2 := by
  let y := U.rep (U.pi x)
  have hy : C.d y ≤ C.d x := U.shortest_rep hx
  have nx := C.nn x
  have ny := C.nn y
  obtain ⟨k,bk,e⟩ := U.rep_related hx
  have kx : C.bill U.u k ≤ 6*C.d x :=
    (U.related_cost (U.wide_rep _) (hx.trans (by norm_num)) (bk.trans (by norm_num)) e).trans
      (by change 3*(C.d y+C.d x) ≤ _; linarith)
  have p := C.power_le (bk.trans (by norm_num))
  have a := pow_le_pow_left₀ (C.bill_nn U.u k) kx 2
  have b := pow_le_pow_left₀ (add_nonneg ny (C.nn (L.zpower U.u k)))
    (by linarith : C.d y+C.d (L.zpower U.u k) ≤ 13*C.d x) 2
  have est (j : C.I) : |C.v x j - C.v y j - k*C.v U.u j| ≤ 3*(C.d x)^2 := by
    have m := C.pair_error (x := y) (y := L.zpower U.u k) (by linarith) j
    rw [show L.total y (L.zpower U.u k) = x from e] at m
    have n := C.zpower_error U.u k (by linarith [U.small]) (bk.trans (by norm_num)) j
    rw [abs_le] at m n ⊢
    constructor <;> linarith only [a,b,m.1,m.2,n.1,n.2,sq_nonneg (C.d x)]
  rw [abs_sub_comm]
  exact (U.proj_sub x y k est i).trans (by nlinarith [sq_nonneg (C.d x)])

theorem signed_error (x : U.Q) (i : C.I) :
    |U.proj (U.rep (U.flip x)) i + U.proj (U.rep x) i| ≤ 12*(C.d (U.rep x))^2 := by
  let z := U.rep x
  have a := U.rep_error (U.inv_small x) i
  rw [C.inv] at a
  have h := U.small_rep x
  have e := U.proj_word [L.inv z,z] (by simp [C.inv,z]; linarith) i
  have pe : U.proj L.e i = 0 := by simp [proj,C.zero_v]
  rw [show L.val [L.inv z,z] = L.e by
    change L.total _ (L.total z L.e) = _
    rw [L.total_eq (L.right _),L.total_eq (L.leftInv _)]] at e
  simp only [pe,weightSum_cons,weightSum_nil,C.inv,add_zero,zero_sub,abs_neg,z] at e
  unfold flip
  rw [abs_le] at a e ⊢
  constructor <;> linarith only [a.1,a.2,e.1,e.2,sq_nonneg (C.d (U.rep x))]

def raw (i : C.I) (x : U.Q) : ℝ := U.proj (U.rep x) i
def opposite (i : C.I) (x : U.Q) : ℝ := U.raw i (U.flip x)

theorem lift_cost (w : List U.Q) :
    weightSum C.d (w.map U.rep) ≤ weightSum U.norm w / 25000000 := by
  rw [div_eq_inv_mul]
  apply weightSum_map_le
  intro x _
  linarith only [U.norm_lower x]

theorem raw_error (w : List U.Q) (le : weightSum U.norm w ≤ 1) (i : C.I) :
    |U.raw i (U.quotient.val w) - weightSum (U.raw i) w| ≤
      41*(weightSum C.d (w.map U.rep))^2 := by
  let v := w.map U.rep
  have b := U.lift_cost w
  have c : weightSum C.d v ≤ 1/20000 := by unfold v; linarith
  have d := C.short v (c.trans (by norm_num))
  have p := U.rep_error (d.trans (by linarith)) i
  have q := U.proj_word v (c.trans (by norm_num)) i
  have eq : U.quotient.val w = U.pi (L.val v) := by
    rw [← U.pi_word v c]
    simp [v,Function.comp_def,U.pi_rep]
  rw [eq]
  change |U.proj _ i - _| ≤ 41*(weightSum C.d v)^2
  have e : weightSum (fun x => U.proj x i) v = weightSum (U.raw i) w := by
    simp [weightSum,v,Function.comp_def]
    rfl
  rw [e] at q
  exact (abs_sub_le _ (U.proj (L.val v) i) _).trans
    ((add_le_add p q).trans (by nlinarith [pow_le_pow_left₀ (C.nn _) d 2]))

theorem opposite_error (w : List U.Q) (le : weightSum U.norm w ≤ 1) (i : C.I) :
    |U.opposite i (U.quotient.val w) - weightSum (U.opposite i) w| ≤
      110*(weightSum C.d (w.map U.rep))^2 := by
  have total (u : List U.Q) :
      |weightSum (U.opposite i) u + weightSum (U.raw i) u| ≤
        12*(weightSum C.d (u.map U.rep))^2 := by
    induction u with
    | nil => simp
    | cons x u ih =>
      rw [weightSum_cons,weightSum_cons,List.map_cons,weightSum_cons,add_add_add_comm]
      refine (abs_add_le _ _).trans ((add_le_add (U.signed_error x i) ih).trans ?_)
      nlinarith [mul_nonneg (C.nn (U.rep x)) (weightSum_nn C.nn (u.map U.rep))]
  have c : weightSum C.d (w.map U.rep) ≤ 1/20000 := by linarith [U.lift_cost w]
  have d := C.short _ (c.trans (by norm_num))
  have eq := U.pi_word _ c
  simp [Function.comp_def,U.pi_rep] at eq
  have e : C.d (U.rep (U.quotient.val w)) ≤ 2*weightSum C.d (w.map U.rep) := by
    rw [eq]
    exact (U.shortest_rep (d.trans (by linarith))).trans d
  have p : |U.opposite i (U.quotient.val w) + U.raw i (U.quotient.val w)| ≤
      12*(C.d (U.rep (U.quotient.val w)))^2 := U.signed_error _ _
  have q := total w
  have r := U.raw_error w le i
  have b := pow_le_pow_left₀ (C.nn _) e 2
  rw [abs_le] at p q r ⊢
  constructor <;> linarith only [p.1,p.2,q.1,q.2,r.1,r.2,b,sq_nonneg (weightSum C.d (w.map U.rep))]

end BGT.Local.Chart.Direction

namespace BGT.Local.Chart.Direction
open Classical
variable {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)

def vector (a : U.Q) (i : Bool × C.I) :=
  100000000 * (if i.1 then U.raw i.2 a else U.opposite i.2 a)

theorem estimate (w : List U.Q) (le : weightSum U.norm w ≤ 1) (i : Bool × C.I) :
    |U.vector (U.quotient.val w) i - weightSum (fun x => U.vector x i) w| ≤
      (weightSum U.norm w)^2 / 1000 := by
  let f := fun a => if i.1 then U.raw i.2 a else U.opposite i.2 a
  have b : |f (U.quotient.val w) - weightSum f w| ≤
      110*(weightSum C.d (w.map U.rep))^2 := by
    unfold f
    cases i.1
    · exact U.opposite_error w le i.2
    exact (U.raw_error w le i.2).trans (by nlinarith [sq_nonneg (weightSum C.d (w.map U.rep))])
  have e : weightSum (fun x => U.vector x i) w = 100000000 * weightSum f w :=
    List.sum_map_mul_left w f _
  rw [e,vector,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 100000000)]
  refine (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 100000000)).trans ?_
  have p := pow_le_pow_left₀ (weightSum_nn C.nn _) (U.lift_cost w) 2
  linarith only [p,sq_nonneg (weightSum U.norm w)]

theorem bracket (a b : U.Q) (le : U.norm a + U.norm b ≤ 1/10) :
    ∃ z, U.quotient.mul (U.quotient.total b a) z (U.quotient.total a b) ∧
      U.norm z ≤ U.norm a * U.norm b := by
  have na := C.nn (U.rep a)
  have nb := C.nn (U.rep b)
  have ax := U.norm_lower a
  have bx := U.norm_lower b
  have tiny : C.d (U.rep a) + C.d (U.rep b) ≤ 1/20000 := by linarith
  obtain ⟨z,m,d⟩ := C.bracket (U.rep a) (U.rep b) (by linarith)
  have hz : C.d z ≤ 1/10000 := by nlinarith
  have ab := C.total_le (x := U.rep a) (y := U.rep b) (by linarith)
  have ba := C.total_le (x := U.rep b) (y := U.rep a) (by linarith)
  have p : C.d (L.total (U.rep a) (U.rep b)) ≤ 1/10000 := by linarith
  have q : C.d (L.total (U.rep b) (U.rep a)) ≤ 1/10000 := by linarith
  refine ⟨U.pi z,?_,(U.norm_pi hz).trans ?_⟩
  · have s := U.descend q hz p m
    rw [← U.pi_mul (U.small_rep _) (U.small_rep _) p,
      ← U.pi_mul (U.small_rep _) (U.small_rep _) q,U.pi_rep,U.pi_rep] at s
    exact s
  · have e := mul_le_mul ax bx (by positivity) (U.norm_nn _)
    linarith only [e,d,mul_nonneg na nb]

/-- The rescaled quotient is again a chart with exactly the same
word-error, bracket and power constants. -/
def nextChart : Chart U.quotient where
  finite := U.finiteQ
  cancel := U.cancel
  I := Bool × C.I
  v := U.vector
  d := U.norm
  nn := U.norm_nn
  zero := U.norm_zero
  inv := U.norm_flip
  binary := U.quotient_binary
  estimate := U.estimate
  bracket := U.bracket
  coord := by
    intro x i
    rw [vector,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 100000000),norm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    split
    · exact (U.proj_size x _).trans (le_max_left _ _)
    exact (U.proj_size (U.flip x) _).trans (le_max_right _ _)
  sup := by
    intro x c hc b
    rw [norm,mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 100000000)]
    apply max_le
    · apply U.size_le (by positivity)
      intro i
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100000000),mul_comm]
      simpa [vector,raw,abs_mul] using b (true,i)
    apply U.size_le (by positivity)
    intro i
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100000000),mul_comm]
    simpa [vector,opposite,raw,abs_mul] using b (false,i)

end BGT.Local.Chart.Direction
end

/- Words -/
noncomputable section
namespace BGT.Local
open Classical Finset
variable {G : Type} {L : Local G} {r : ℕ}

def expCost (m : Fin r → ℝ) (n : Fin r → ℤ) := ∑ i, |(n i:ℝ)| * m i

def sequence (L : Local G) (g : Fin r → G) (n : Fin r → ℤ) :=
  (ordered n).map (L.readLetter g)

abbrev initVec {X : Type} (f : Fin (r+1) → X) : Fin r → X := fun i => f i.castSucc
abbrev snoc {X : Type} (f : Fin r → X) (x : X) : Fin (r+1) → X :=
  Fin.snoc (α := fun _ => X) f x

@[simp] theorem initVec_snoc {X : Type} (f : Fin r → X) (x : X) : initVec (snoc f x) = f := by
  funext i
  simp [initVec,snoc]

theorem expCost_succ (m : Fin (r+1) → ℝ) (n : Fin (r+1) → ℤ) :
    expCost m n = expCost (initVec m) (initVec n) +
      |(n (Fin.last r):ℝ)| * m (Fin.last r) := Fin.sum_univ_castSucc _

theorem expCost_nn {m : Fin r → ℝ} (pos : ∀ i, 0 < m i) (n : Fin r → ℤ) :
    0 ≤ expCost m n := sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (pos i).le)

theorem expCost_entry {m : Fin r → ℝ} (pos : ∀ i, 0 < m i) (n : Fin r → ℤ) (i : Fin r) :
    |(n i:ℝ)| * m i ≤ expCost m n :=
  single_le_sum (f := fun j => |(n j:ℝ)| * m j)
    (fun j _ => mul_nonneg (abs_nonneg _) (pos j).le) (mem_univ i)

theorem ordered_count (n : Fin r → ℤ) (i : Fin r) :
    ((ordered n).filter (fun a => a.1 == i)).length = (n i).natAbs := by
  rw [← List.countP_eq_length_filter,ordered,List.countP_flatMap,
    ← List.sum_toFinset _ (List.nodup_finRange r),List.toFinset_finRange]
  simp [List.countP_replicate]

theorem ordered_fits {N : Fin r → ℝ} {n : Fin r → ℤ} :
    Fits N (ordered n) ↔ ∀ i, |(n i:ℝ)| ≤ N i := by
  simp only [Fits,ordered_count,Nat.cast_natAbs,Int.cast_abs]

theorem sequence_eq (L : Local G) (g : Fin r → G) (n : Fin r → ℤ) :
    L.sequence g n = (List.finRange r).flatMap (fun i => L.block (g i) (n i)) := by
  simp [sequence,ordered,List.map_flatMap,List.map_replicate,readLetter,block]

theorem sequence_succ (L : Local G) (g : Fin (r+1) → G) (n : Fin (r+1) → ℤ) :
    L.sequence g n = L.sequence (initVec g) (initVec n) ++
      L.block (g (Fin.last r)) (n (Fin.last r)) := by
  rw [sequence_eq,sequence_eq,List.finRange_succ_last,List.flatMap_append,List.flatMap_map]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem weight_letters (d : Fin r → ℝ) (w : Word r) :
    weightSum (fun a : Letter r => d a.1) w =
      ∑ i, (((w.filter (fun a => a.1 == i)).length:ℝ) * d i) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [weightSum_cons,ih]
    simp only [← List.countP_eq_length_filter,List.countP_cons,Nat.cast_add,add_mul,
      sum_add_distrib,beq_iff_eq]
    simp [ite_mul,add_comm]

namespace Chart
variable {C : Chart L} {g : Fin r → G} {m : Fin r → ℝ}

theorem read_cost (C : Chart L) (g : Fin r → G) (a : Letter r) :
    C.d (L.readLetter g a) = C.d (g a.1) := by unfold readLetter; split <;> simp [C.inv]

theorem word_cost (C : Chart L) (g : Fin r → G) (w : Word r) :
    weightSum C.d (w.map (L.readLetter g)) =
      ∑ i, ((w.filter (fun a => a.1 == i)).length:ℝ) * C.d (g i) := by
  rw [← weight_letters (fun i => C.d (g i)),weightSum,List.map_map]
  simp [weightSum,Function.comp_def,C.read_cost]

theorem fits_cost (C : Chart L) {N : Fin r → ℝ} {w : Word r}
    (fit : Fits N w) {c : ℝ} (le : ∀ i, N i * C.d (g i) ≤ c) :
    weightSum C.d (w.map (L.readLetter g)) ≤ r*c := by
  rw [word_cost]
  simpa using sum_le_sum (s := univ) (fun i _ =>
    (mul_le_mul_of_nonneg_right (fit i) (C.nn (g i))).trans (le i))

theorem sequence_cost (C : Chart L) (b : ∀ i, C.d (g i) ≤ m i) (n : Fin r → ℤ) :
    weightSum C.d (L.sequence g n) ≤ expCost m n := by
  simp only [sequence,word_cost,ordered_count,Nat.cast_natAbs,Int.cast_abs,expCost]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b i) (abs_nonneg _)

namespace Direction
variable (U : C.Direction)

def liftGen (g : Fin r → U.Q) : Fin (r+1) → G :=
  snoc (fun i => U.rep (g i)) U.u

@[simp] theorem lift_cast (g : Fin r → U.Q) (i : Fin r) :
    U.liftGen g (Fin.castSucc i) = U.rep (g i) := by simp [liftGen,snoc]

@[simp] theorem lift_last (g : Fin r → U.Q) :
    U.liftGen g (Fin.last r) = U.u := by simp [liftGen,snoc]

theorem lift_length (g : Fin r → U.Q) (i : Fin r) :
    C.d (U.rep (g i)) ≤ U.nextChart.d (g i) := by
  change _ ≤ U.norm _
  linarith [C.nn (U.rep (g i)),U.norm_lower (g i)]

theorem pi_read (g : Fin r → U.Q) (a : Letter r) :
    U.pi (L.readLetter (fun i => U.rep (g i)) a) = U.quotient.readLetter g a := by
  unfold readLetter
  split
  · exact U.pi_rep _
  exact (U.flip_pi (U.small_rep _)).symm.trans (congrArg U.flip (U.pi_rep _))

/-- The inverse letter is always the inverse of the fixed lift of the
positive generator. No shortest lift is selected for a negative letter. -/
theorem pi_sequence (g : Fin r → U.Q) (n : Fin r → ℤ)
    (le : weightSum C.d (L.sequence (fun i => U.rep (g i)) n) ≤ 1/20000) :
    U.pi (L.val (L.sequence (fun i => U.rep (g i)) n)) =
      U.quotient.val (U.quotient.sequence g n) := by
  rw [← U.pi_word _ le]
  simp only [sequence,List.map_map,Function.comp_def,U.pi_read]

theorem sequence_snoc (g : Fin r → U.Q) (n : Fin (r+1) → ℤ) :
    L.sequence (U.liftGen g) n =
      L.sequence (fun i => U.rep (g i)) (initVec n) ++ L.block U.u (n (Fin.last r)) := by
  rw [sequence_succ,lift_last]
  simp only [liftGen,initVec_snoc]

end Direction
end Chart
end BGT.Local
end

/- Drop -/
noncomputable section
namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} {C : Chart L}

theorem dist_zero (C : Chart L) {x y : G} (hx : C.d x ≤ 1) (hy : C.d y ≤ 1) :
    C.dist x y = 0 ↔ x = y := by
  constructor
  · intro p
    have m := C.binary (x := L.inv x) (y := y) (by rw [C.inv]; linarith)
    rw [(C.zero _).mp p] at m
    exact C.cancel.1 _ trivial _ trivial _ trivial _ trivial (L.leftInv _) m
  rintro rfl
  rw [dist,L.total_eq (L.leftInv _),C.unit]

theorem power_dist (C : Chart L) {u : G} {k l : ℤ}
    (hk : C.bill u k ≤ 1/10) (hl : C.bill u l ≤ 1/10) :
    99/100*C.bill u (-k+l) ≤ C.dist (L.zpower u k) (L.zpower u l) := by
  have b := C.bill_add u (-k) l
  rw [bill_neg] at b
  rw [dist,C.power_neg hk,C.power_add (by rw [bill_neg]; linarith)]
  exact C.power_ge (by linarith)

theorem nat_power_dist (C : Chart L) {u : G} {s : ℝ} {M k l : ℕ}
    (step : 2*s ≤ (M:ℝ)*C.d u)
    (hk : C.bill u (↑(k*M:ℕ)) ≤ 1/10) (hl : C.bill u (↑(l*M:ℕ)) ≤ 1/10)
    (ne : k ≠ l) : s ≤ C.dist (L.zpower u (k*M:ℕ)) (L.zpower u (l*M:ℕ)) := by
  have lo : (M:ℝ) ≤ |((-(↑(k*M:ℕ):ℤ)+↑(l*M:ℕ):ℤ):ℝ)| := by
    push_cast
    rcases lt_or_gt_of_ne ne with a|a
    · have b : (k:ℝ)+1 ≤ l := by exact_mod_cast a
      linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) M),
        le_abs_self (-(k*M:ℝ)+l*M)]
    have b : (l:ℝ)+1 ≤ k := by exact_mod_cast a
    linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) M),
      neg_le_abs (-(k*M:ℝ)+l*M)]
  refine le_trans ?_ (C.power_dist hk hl)
  unfold bill
  linarith only [step,mul_le_mul_of_nonneg_right lo (C.nn u),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (C.nn u)]

theorem dyadic_index {t m : ℝ} (hm : m ≤ t) (n : ℕ) :
    ∃ k ≤ n, m ≤ t/2^k ∧ (k = n ∨ t/2^k ≤ 2*m) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa,Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,l,p,e|e⟩ := ih
    · subst k
      by_cases b : m ≤ t/2^(n+1)
      · exact ⟨_,le_rfl,b,Or.inl rfl⟩
      rw [pow_succ,← div_div] at b
      exact ⟨n,by omega,p,Or.inr (by linarith)⟩
    exact ⟨k,by omega,p,.inr e⟩

namespace Direction
variable (U : C.Direction)

theorem lift_pi {x : U.Q} {k : ℤ} (le : C.d (U.rep x) + 2*C.bill U.u k ≤ 1/20000) :
    U.pi (L.total (U.rep x) (L.zpower U.u k)) = x := by
  have a := C.nn (U.rep x)
  have p := C.power_le (u := U.u) (k := k) (by linarith)
  have z := C.total_le (x := U.rep x) (y := L.zpower U.u k) (by linarith)
  exact ((U.pi_eq (U.small_rep x) (by linarith : C.d (L.total (U.rep x)
    (L.zpower U.u k)) ≤ 1/10000)).mpr ⟨k,by linarith,rfl⟩).symm.trans (U.pi_rep x)

theorem dist_pi {x y : G} (hx : C.d x ≤ 1/100000) (hy : C.d y ≤ 1/100000) :
    U.nextChart.dist (U.pi x) (U.pi y) ≤ 300000000*C.dist x y := by
  have a : C.d (L.inv x) ≤ 1/10000 := by rw [C.inv]; linarith
  have p : C.d (L.total (L.inv x) y) ≤ 1/10000 :=
    (C.total_le (by rw [C.inv]; linarith)).trans (by rw [C.inv]; linarith)
  change U.norm (U.quotient.total (U.flip (U.pi x)) (U.pi y)) ≤ _
  rw [U.flip_pi (by linarith),U.pi_mul a (by linarith) p]
  exact U.norm_pi p

theorem enlarge {a : ℝ} (pos : 0 < a) (le : a ≤ 1/10) {n : ℕ}
    {α : Type} {f : α → U.Q} (p : U.nextChart.Packed a (a/2^n) f)
    {k : ℕ} (hm : C.d U.u ≤ (a/25000000)/2^k)
    (cut : k = n ∨ (a/25000000)/2^k ≤ 2*C.d U.u) :
    ∃ g : α × Fin (2^k) → G,
      C.Packed (16*(a/25000000)) ((16*(a/25000000))/2^(k+8)) g := by
  let t := a/25000000
  let s := t/2^k
  let m := C.d U.u
  let M := ⌈2*s/m⌉₊
  have hp : 0 < s := by unfold s t; positivity
  have mp : 0 < m := U.pos
  have tm : m ≤ s := hm
  have low : 2*s ≤ (M:ℝ)*m := (div_le_iff₀ mp).mp (Nat.le_ceil _)
  have hi : (M:ℝ)*m ≤ 3*s := by
    have b : (M:ℝ) < 2*s/m + 1 := Nat.ceil_lt_add_one (by positivity)
    have c := (lt_div_iff₀ mp).mp (by linarith : (M:ℝ)-1 < 2*s/m)
    linarith
  have nt : 0 < t := by unfold t; positivity
  have tiny : t ≤ 1/250000000 := by unfold t; linarith
  let j := fun i : Fin (2^k) => (↑(i.val*M:ℕ):ℤ)
  let g := fun x : α × Fin (2^k) => L.total (U.rep (f x.1)) (L.zpower U.u (j x.2))
  have bill (i : Fin (2^k)) : C.bill U.u (j i) ≤ 3*t := by
    unfold j
    rw [C.bill_nat,Nat.cast_mul,mul_assoc]
    have b : (i.val:ℝ) ≤ 2^k := by exact_mod_cast i.isLt.le
    refine (mul_le_mul b hi (mul_nonneg (by positivity) mp.le) (by positivity)).trans_eq ?_
    unfold s
    field_simp
  have bd (i : α) : C.d (U.rep (f i)) ≤ t := by
    have b : U.norm (f i) ≤ a := p.1 i
    unfold t
    linarith [U.norm_lower (f i)]
  have gp (i : α × Fin (2^k)) : U.pi (g i) = f i.1 :=
    U.lift_pi (by linarith [bd i.1,bill i.2])
  have size (i : α × Fin (2^k)) : C.d (g i) ≤ 16*t := by
    have b := C.power_le (u := U.u) (k := j i.2) (by linarith [bill i.2])
    have u := bd i.1
    have v := bill i.2
    exact (C.total_le (by linarith)).trans (by linarith)
  refine ⟨g,size,?_⟩
  intro x y close
  have hx : C.d (g x) ≤ 1/100000 := by linarith [size x]
  have hy : C.d (g y) ≤ 1/100000 := by linarith [size y]
  have eq : 16*(a/25000000)/2^(k+8) = s/16 := by unfold s t; rw [pow_add]; ring
  rw [eq] at close
  have first : x.1 = y.1 := by
    rcases cut with e | e
    · have b := U.dist_pi hx hy
      rw [gp,gp] at b
      apply p.2
      have u : a/2^n = 25000000*s := by unfold s t; rw [e]; ring
      rw [u]
      linarith
    have z : C.dist (g x) (g y) = 0 := by
      by_contra ne
      have low := U.minimal _ (mt (C.zero (L.total (L.inv (g x)) (g y))).mpr ne)
      change C.d U.u ≤ C.dist (g x) (g y) at low
      change s ≤ 2*C.d U.u at e
      linarith [U.pos]
    have d := (C.dist_zero (hx.trans (by norm_num)) (hy.trans (by norm_num))).mp z
    apply p.2
    rw [← gp x,← gp y,d,dist,U.quotient.total_eq (U.quotient.leftInv _),U.nextChart.unit]
    positivity
  refine Prod.ext first (Fin.ext ?_)
  by_contra ne
  have b := bill x.2
  have c := bill y.2
  have l := C.power_le (b.trans (by linarith))
  have r := C.power_le (c.trans (by linarith))
  change C.dist (L.total (U.rep (f x.1)) (L.zpower U.u (j x.2)))
    (L.total (U.rep (f y.1)) (L.zpower U.u (j y.2))) < _ at close
  rw [first,C.left_isometry (by linarith [bd y.1])] at close
  have lower := C.nat_power_dist low (b.trans (by linarith)) (c.trans (by linarith)) ne
  exact (not_lt_of_ge lower) (lt_of_lt_of_le close (by linarith))

end Direction
end BGT.Local.Chart

namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} {C : Chart L}

theorem Direction.drop (U : C.Direction) {D P : ℕ} (hP : 0 < P) (pack : C.Packing (D+1) P) :
    U.nextChart.Packing D (P*(2^8)^(D+1)) := by
  intro n a pos le α inst f hf
  by_cases b : C.d U.u ≤ a/25000000
  · obtain ⟨k,kn,hm,cut⟩ := dyadic_index b n
    obtain ⟨g,pg⟩ := U.enlarge pos le hf hm cut
    have size := pack (k+8) (16*(a/25000000)) (by positivity) (by linarith) g pg
    rw [Fintype.card_prod,Fintype.card_fin,pow_add (2:ℕ) k 8,mul_pow (2^k),pow_succ (2^k)] at size
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^k)
    refine size.trans ?_
    have e : (2^k:ℕ)^D ≤ (2^n)^D :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) kn) _
    calc
      _ = P*(2^8)^(D+1)*(2^k)^D*2^k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)
  have zero (i : α) : f i = U.quotient.e := by
    have h : U.norm (f i) ≤ a := hf.1 i
    have z : U.rep (f i) = L.e := by
      by_contra ne
      linarith [U.minimal _ ne,U.norm_lower (f i)]
    exact (U.pi_rep _).symm.trans (congrArg U.pi z)
  have : Subsingleton α := ⟨fun i j => hf.2 i j (by
    rw [zero,zero,dist,U.quotient.total_eq (U.quotient.leftInv _),U.nextChart.unit]
    positivity)⟩
  exact (Fintype.card_le_one_iff_subsingleton.mpr inferInstance).trans
    (Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem Direction.base (U : C.Direction) {P : ℕ} (pack : C.Packing 0 P) :
    1/100 < (P:ℝ) * C.d U.u := by
  by_contra! le
  have hp := U.pos
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1:ℝ)/2 < 1)
  let f := fun i : Fin (P+1) => L.zpower U.u i.val
  have b (i : Fin (P+1)) : C.bill U.u i.val ≤ 1/100 := by
    rw [bill_nat]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hp.le).trans le
  have p : C.Packed (1/50) ((1/50)/2^n) f := by
    refine ⟨fun i => (C.power_le ((b i).trans (by norm_num))).trans (by linarith [b i]),?_⟩
    intro i j close
    apply Fin.ext
    by_contra ne
    have step : 2*((1/50:ℝ)/2^n) ≤ (↑(1:ℕ):ℝ)*C.d U.u := by
      rw [one_div,inv_pow] at hn
      rw [div_eq_mul_inv,Nat.cast_one]
      linarith
    have r := C.nat_power_dist (u := U.u) step
      (k := i.val) (l := j.val) (by rw [mul_one]; exact (b i).trans (by norm_num))
      (by rw [mul_one]; exact (b j).trans (by norm_num)) ne
    rw [mul_one,mul_one] at r
    exact (not_lt_of_ge r) close
  have q := pack n _ (by norm_num) (by norm_num) f p
  simp at q

end BGT.Local.Chart
end

/- Tower -/
noncomputable section
namespace BGT.Local.Chart
open Classical Finset
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ}

def Direction.pull (U : C.Direction) (r : ℕ) (S : ℕ → U.Q → Prop) (k : ℕ) (x : G) :=
  if k ≤ r then S k (U.pi x) else x = L.e

/-- Directions are numbered in the order used in the progression,
with the central direction last. S k consists of elements killed
after removing the directions with indices at least k. -/
inductive Tower (δ : ℝ) :
    {G : Type} → {L : Local G} → (C : Chart L) → {r : ℕ} →
      (Fin r → G) → (Fin r → ℝ) → (ℕ → G → Prop) → Prop
  | stop {G : Type} {L : Local G} (C : Chart L) (done : ∀ x, C.d x ≤ δ → x = L.e) :
    Tower δ C (Fin.elim0 : Fin 0 → G) Fin.elim0 (fun _ x => x = L.e)
  | step {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)
      (small : C.d U.u ≤ δ) {r : ℕ} {g : Fin r → U.Q} {m : Fin r → ℝ}
      {S : ℕ → U.Q → Prop} (prev : Tower δ U.nextChart g m S) :
    Tower δ C (U.liftGen g) (snoc m (C.d U.u)) (U.pull r S)

def limit : ℕ → ℕ → ℝ
  | 0, P => min (1/10000) (1/(100*((P:ℝ)+1)))
  | D+1, P => min (1/10000) (limit D (P*(2^8)^(D+1)))

theorem limit_pos (D P : ℕ) : 0 < limit D P := by
  induction D generalizing P with
  | zero => rw [limit]; positivity
  | succ D ih => rw [limit]; exact lt_min (by norm_num) (ih _)

theorem limit_small (D P : ℕ) : limit D P ≤ 1/10000 := by
  cases D <;> rw [limit] <;> exact min_le_left _ _

def growth (r : ℕ) : ℝ := 10000000000^r

theorem growth_succ (n : ℕ) : growth (n+1) = 10000000000 * growth n := pow_succ' _ _
theorem growth_one (n : ℕ) : 1 ≤ growth n := one_le_pow₀ (by norm_num)
theorem growth_pos (n : ℕ) : 0 < growth n := zero_lt_one.trans_le (growth_one _)
theorem growth_mono {n k : ℕ} (le : k ≤ n) : growth k ≤ growth n :=
  pow_le_pow_right₀ (by norm_num) le

namespace Tower
variable {δ : ℝ} {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

theorem construct {D P : ℕ} (hp : 0 < P) (pack : C.Packing D P) (le : δ ≤ limit D P) :
    ∃ r ≤ D, ∃ g : Fin r → G, ∃ m S, Tower δ C g m S := by
  induction D generalizing G P with
  | zero =>
    refine ⟨0,le_rfl,_,_,_,Tower.stop C ?_⟩
    intro x hx
    by_contra ne
    obtain ⟨U,hu⟩ := direction_of_small C ne (hx.trans (le.trans (limit_small _ _)))
    rw [limit,le_min_iff] at le
    have e := (le_div_iff₀ (by positivity)).mp le.2
    have b := mul_le_mul_of_nonneg_left (hu.trans hx) (Nat.cast_nonneg (α := ℝ) P)
    linarith only [e,b,U.base pack,U.pos,hu,hx]
  | succ D ih =>
    by_cases done : ∀ x, C.d x ≤ δ → x = L.e
    · exact ⟨0,by omega,_,_,_,Tower.stop C done⟩
    push Not at done
    obtain ⟨x,hx,ne⟩ := done
    obtain ⟨U,hu⟩ := direction_of_small C ne (hx.trans (le.trans (limit_small _ _)))
    rw [limit,le_min_iff] at le
    obtain ⟨r,hr,g,m,S,t⟩ := ih (by positivity) (U.drop hp pack) le.2
    exact ⟨r+1,by omega,_,_,_,Tower.step U (hu.trans hx) t⟩

theorem weights (T : Tower δ C g m S) :
    ∀ i, 0 < m i ∧ m i ≤ δ ∧ C.d (g i) ≤ m i := by
  induction T with
  | stop => exact fun i => Fin.elim0 i
  | @step G L C U small r g m S prev ih =>
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [snoc,U.pos,small]
    simp only [snoc,Fin.snoc_castSucc,U.lift_cast]
    exact ⟨(ih j).1,(ih j).2.1,(U.lift_length g j).trans (ih j).2.2⟩

theorem pos (T : Tower δ C g m S) (i : Fin r) : 0 < m i := (T.weights i).1
theorem le (T : Tower δ C g m S) (i : Fin r) : m i ≤ δ := (T.weights i).2.1
theorem gen (T : Tower δ C g m S) (i : Fin r) : C.d (g i) ≤ m i := (T.weights i).2.2

theorem unit (T : Tower δ C g m S) : ∀ k, S k L.e := by
  induction T with
  | stop => exact fun _ => rfl
  | step U _ _ ih =>
    intro k
    unfold Direction.pull
    split
    · exact ih k
    rfl

theorem tiny (T : Tower δ C g m S) (cut : δ ≤ 1/10000) :
    ∀ x, growth r * C.d x ≤ δ → S 0 x := by
  induction T with
  | stop C done =>
    intro x hx
    exact done x (by simpa [growth] using hx)
  | @step G L C U small r g m S prev ih =>
    intro x hx
    rw [Direction.pull,if_pos (Nat.zero_le _)]
    have nx := C.nn x
    have b := le_mul_of_one_le_left nx (growth_one (r+1))
    have p : C.d x ≤ 1/10000 := b.trans (hx.trans cut)
    apply ih
    rw [growth_succ] at hx
    change growth r * U.norm (U.pi x) ≤ _
    exact (mul_le_mul_of_nonneg_left (U.norm_pi p) (growth_pos _).le).trans
      (by linarith only [hx,mul_nonneg (growth_pos r).le nx])

end Tower
end BGT.Local.Chart

namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} {C : Chart L} {δ : ℝ}

/-- The slack of a second block of E directions pays for the packing losses. -/
def linearRadius (D : ℕ) := 1 / (2:ℝ)^(128*(D+1))

theorem linearRadius_pos (D : ℕ) : 0 < linearRadius D := by unfold linearRadius; positivity

theorem linearRadius_small (D : ℕ) : linearRadius D ≤ 1/10000 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (by norm_num : (10000:ℝ) ≤ 2^14).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

namespace Tower

/-- Fail to stop m times and one can stack full strings all the way back.
The scale at which the packed family is produced depends only on m. -/
theorem stack_or_stop (m n : ℕ) (sm : δ ≤ 1/10000)
    (room : δ ≤ 1 / (2:ℝ)^(4+33*m+n)) :
    (∃ r < m, ∃ g : Fin r → G, ∃ b S, Tower δ C g b S) ∨
    (∃ a : ℝ, 1/(2:ℝ)^(4+25*m) ≤ a ∧ a ≤ 1/10 ∧
      ∃ (α : Type) (_ : Fintype α) (f : α → G),
        C.Packed a (a/2^(n+8*m)) f ∧ 2^(n*m) ≤ Fintype.card α) := by
  induction m generalizing G with
  | zero =>
    right
    refine ⟨1/10,by norm_num,le_rfl,Unit,inferInstance,fun _ => L.e,
      ⟨fun _ => by rw [C.unit]; norm_num,fun _ _ _ => Subsingleton.elim _ _⟩,by simp⟩
  | succ m ih =>
    by_cases done : ∀ x, C.d x ≤ δ → x = L.e
    · exact .inl ⟨0,by omega,_,_,_,Tower.stop C done⟩
    push Not at done
    obtain ⟨x,hx,ne⟩ := done
    obtain ⟨U,hu⟩ := direction_of_small C ne (hx.trans sm)
    have cut := hu.trans hx
    have old := room.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (show 4+33*m+n ≤ 4+33*(m+1)+n by omega)))
    rcases ih (C := U.nextChart) old with ⟨r,lt,g,b,S,T⟩ | ⟨a,lo,hi,α,inst,f,p,large⟩
    · exact .inl ⟨r+1,by omega,_,_,_,Tower.step U cut T⟩
    have pos : 0 < a := lt_of_lt_of_le (by positivity) lo
    have next : 1 / (2:ℝ)^(4+25*(m+1)) ≤ a/25000000 := by
      apply le_trans _ (div_le_div_of_nonneg_right lo (by norm_num : (0:ℝ) ≤ 25000000))
      rw [div_div,show 4+25*(m+1) = 4+25*m+25 by omega,pow_add]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
    have step : C.d U.u ≤ (a/25000000)/2^(n+8*m) := by
      apply (cut.trans room).trans
      apply le_trans _ (div_le_div_of_nonneg_right next (show (0:ℝ) ≤ 2^(n+8*m) by positivity))
      rw [div_div,← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    obtain ⟨g,pg⟩ := U.enlarge pos hi p step (.inl rfl)
    rw [show n+8*m+8 = n+8*(m+1) by omega] at pg
    right
    refine ⟨_,next.trans (by linarith),by linarith,_,inferInstance,g,pg,?_⟩
    rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_succ n m,pow_add]
    exact Nat.mul_le_mul large (Nat.pow_le_pow_right (by decide) (by omega))

theorem construct_at {E P : ℕ} (sm : δ ≤ linearRadius (2*E)) (p : P ≤ 2^E) (pack : C.Packing E P) :
    ∃ r ≤ 2*E, ∃ g : Fin r → G, ∃ m S, Tower δ C g m S := by
  let d := 2*E+1
  have room : linearRadius (2*E) ≤ 1/(2:ℝ)^(4+33*d+16*d) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold d; omega))
  rcases stack_or_stop (C := C) d (16*d) (sm.trans (linearRadius_small _)) (sm.trans room) with
    ⟨r,lt,g,m,S,T⟩ | ⟨a,lo,hi,α,inst,f,q,large⟩
  · exact ⟨r,Nat.le_of_lt_succ lt,g,m,S,T⟩
  have b := large.trans ((pack _ a (lt_of_lt_of_le (by positivity) lo) hi f q).trans
    (Nat.mul_le_mul_right _ p))
  rw [← pow_mul,← pow_add] at b
  have e : E + (16*d+8*d)*E < 16*d*d := by unfold d; nlinarith
  exact False.elim ((Nat.not_lt_of_ge b) (Nat.pow_lt_pow_right (by decide) e))

theorem construct_linear {E P : ℕ} (p : P ≤ 2^E) (pack : C.Packing E P) :
    ∃ r ≤ 2*E, ∃ g : Fin r → G, ∃ m S, Tower (linearRadius (2*E)) C g m S := by
  exact construct_at le_rfl p pack

end Tower
end BGT.Local.Chart
end

/- Expansion -/
noncomputable section
namespace BGT.Local.Chart
open Classical Finset
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ}

theorem split_val (C : Chart L) (x y : List G) (le : weightSum C.d x + weightSum C.d y ≤ 1) :
    L.val (x++y) = L.total (L.val x) (L.val y) := (L.total_eq (C.split x y le)).symm

namespace Direction
variable (U : C.Direction)

theorem kernel_lift {x y : G} (hx : C.d x ≤ 1/10000) (hy : C.d y ≤ 1/10000)
    (e : U.pi x = U.pi y) :
    ∃ k : ℤ, C.bill U.u k ≤ 3*(C.d x + C.d y) ∧ L.total x (L.zpower U.u k) = y := by
  obtain ⟨k,bk,m⟩ := (U.pi_eq hx hy).mp e
  exact ⟨k,U.related_cost (hx.trans (by norm_num)) (hy.trans (by norm_num))
    (bk.trans (by norm_num)) m,m⟩

theorem unique_power {k l : ℤ} (hk : C.bill U.u k ≤ 1/10) (hl : C.bill U.u l ≤ 1/10)
    (e : L.zpower U.u k = L.zpower U.u l) : k = l := by
  have b := C.power_dist hk hl
  rw [e,dist,L.total_eq (L.leftInv _),C.unit] at b
  by_contra ne
  linarith only [b,C.bill_ge (show -k+l ≠ 0 by omega) U.u,U.pos]

theorem split_ordered {g : Fin r → U.Q} {m : Fin r → ℝ}
    (gen : ∀ i, U.nextChart.d (g i) ≤ m i) (n : Fin (r+1) → ℤ)
    (le : expCost (snoc m (C.d U.u)) n ≤ 1/1000000) :
    let x := L.val (L.sequence (fun i => U.rep (g i)) (initVec n))
    let z := L.val (L.sequence (U.liftGen g) n)
    L.mul x (L.zpower U.u (n (Fin.last r))) z ∧ U.pi z =
      U.quotient.val (U.quotient.sequence g (initVec n)) ∧
    expCost m (initVec n) ≤ 1/1000000 ∧ C.bill U.u (n (Fin.last r)) ≤ 1/10 := by
  let w := L.sequence (fun i => U.rep (g i)) (initVec n)
  let k := n (Fin.last r)
  have sw : weightSum C.d w ≤ expCost m (initVec n) :=
    C.sequence_cost (fun i => (U.lift_length g i).trans (gen i)) _
  rw [expCost_succ,initVec_snoc] at le
  simp only [snoc,Fin.snoc_last] at le
  change expCost m (initVec n) + C.bill U.u k ≤ _ at le
  have p := weightSum_nn C.nn w
  have q := C.bill_nn U.u k
  have b : weightSum C.d w + weightSum C.d (L.block U.u k) ≤ 1 := by
    rw [cost_block]; linarith
  have h := C.split w _ b
  dsimp only
  rw [U.sequence_snoc]
  refine ⟨h,?_,by linarith,by linarith⟩
  have x := C.short w (by linarith)
  change U.pi (L.val (w ++ L.block U.u k)) = _
  rw [C.split_val w _ b]
  have same : U.pi (L.total (L.val w) (L.zpower U.u k)) = U.pi (L.val w) := by
    have d := C.power_le (by linarith : C.bill U.u k ≤ 1)
    have f := C.total_le (x := L.val w) (y := L.zpower U.u k) (by linarith)
    exact ((U.pi_eq (by linarith : C.d (L.val w) ≤ 1/10000)
      (by linarith : C.d (L.total (L.val w) (L.zpower U.u k)) ≤ 1/10000)).mpr
      ⟨k,by linarith,rfl⟩).symm
  exact same.trans (U.pi_sequence g _ (by change weightSum C.d w ≤ _; linarith))

end Direction

namespace Tower
variable {δ : ℝ} {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

theorem empty_blocks {α β : Type} (l : List α) : (l.flatMap (fun _ => ([] : List β))) = [] := by
  induction l <;> simp_all

theorem expand (T : Tower δ C g m S) (k : ℕ) (x : G)
    (mem : S k x) (le : growth r * C.d x ≤ 1/1000000) :
    ∃ n : Fin r → ℤ, expCost m n ≤ growth r * C.d x ∧
      (∀ i, i.val < k → n i = 0) ∧ L.val (L.sequence g n) = x := by
  by_cases z : x = L.e
  · subst x
    refine ⟨0,?_,fun _ _ => rfl,?_⟩
    · simp [expCost,C.unit]
    rw [sequence_eq]
    simp [block,val,empty_blocks]
  induction T with
  | stop => exact (z mem).elim
  | @step G L C U small r g m S prev ih =>
    rw [Direction.pull] at mem
    have kr : k ≤ r := by split at mem <;> first | assumption | contradiction
    rw [if_pos kr] at mem
    let B := growth (r+1)*C.d x
    have nx := C.nn x
    have base := mul_nonneg (growth_pos r).le nx
    have xle : C.d x ≤ B/10000000000 := by
      unfold B
      rw [growth_succ]
      linarith only [le_mul_of_one_le_left nx (growth_one r)]
    have xb : B ≤ 1/1000000 := le
    have hx : C.d x ≤ 1/10000 := by linarith
    have b : growth r * U.nextChart.d (U.pi x) ≤ B/30 := by
      unfold B
      rw [growth_succ]
      change growth r * U.norm (U.pi x) ≤ _
      linarith only [mul_le_mul_of_nonneg_left (U.norm_pi hx) (growth_pos r).le,base]
    have aux : ∃ n : Fin r → ℤ, expCost m n ≤ B/30 ∧
        (∀ i, i.val < k → n i = 0) ∧ U.quotient.val (U.quotient.sequence g n) = U.pi x := by
      by_cases ze : U.pi x = U.quotient.e
      · refine ⟨0,?_,fun _ _ => rfl,?_⟩
        · simp [expCost]; linarith
        rw [ze,sequence_eq]
        simp [block,val,empty_blocks]
      obtain ⟨n,bn,p,q⟩ := ih (U.pi x) mem (by linarith) ze
      exact ⟨n,bn.trans b,p,q⟩
    obtain ⟨n,bn,p,q⟩ := aux
    let w := L.sequence (fun i => U.rep (g i)) n
    have sw : weightSum C.d w ≤ expCost m n :=
      C.sequence_cost (fun i => (U.lift_length g i).trans (prev.gen i)) _
    have wy := C.short w (by linarith)
    have e : U.pi (L.val w) = U.pi x :=
      (U.pi_sequence g n (show weightSum C.d w ≤ _ by linarith)).trans q
    obtain ⟨j,bj,mj⟩ := U.kernel_lift (by linarith) hx e
    refine ⟨snoc n j,?_,?_,?_⟩
    · rw [expCost_succ,initVec_snoc,initVec_snoc]
      simp only [snoc,Fin.snoc_last]
      change expCost m n + C.bill U.u j ≤ B
      linarith
    · intro i
      refine Fin.lastCases ?_ (fun u => ?_) i
      · intro h
        rw [Fin.val_last] at h
        omega
      intro hi
      simp only [snoc,Fin.snoc_castSucc]
      exact p u hi
    rw [U.sequence_snoc,initVec_snoc]
    simp only [snoc,Fin.snoc_last]
    exact (C.split_val w (L.block U.u j) (by rw [cost_block]; linarith)).trans mj

theorem proper (T : Tower δ C g m S) (n l : Fin r → ℤ)
    (hn : expCost m n ≤ 1/1000000) (hl : expCost m l ≤ 1/1000000)
    (e : L.val (L.sequence g n) = L.val (L.sequence g l)) : n = l := by
  induction T with
  | stop => exact Subsingleton.elim _ _
  | @step G L C U small r g m S prev ih =>
    obtain ⟨p,a,b,c⟩ := U.split_ordered prev.gen n hn
    obtain ⟨q,d,f,h⟩ := U.split_ordered prev.gen l hl
    have eq := ih (initVec n) (initVec l) b f (a.symm.trans ((congrArg U.pi e).trans d))
    rw [eq,e] at p
    have last := U.unique_power c h (C.cancel.1 _ trivial _ trivial _ trivial _ trivial p q)
    funext i
    exact Fin.lastCases last (fun j => congrFun eq j) i

end Tower
end BGT.Local.Chart
end

/- Commutators -/
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} {L : Local G}

def commWord (L : Local G) (x y : G) := [L.inv x,L.inv y,x,y]
def comm (L : Local G) (x y : G) := L.val (L.commWord x y)
def Commutes (L : Local G) (x y : G) := L.total x y = L.total y x

namespace Chart
variable (C : Chart L)

theorem inv_inv (x : G) : L.inv (L.inv x) = x := inverse_of_left (L.rightInv _)

theorem comm_eq {x y : G} (le : C.d x + C.d y ≤ 1/10) :
    L.comm x y = L.total (L.inv (L.total y x)) (L.total x y) := by
  have p := C.split_val [L.inv x,L.inv y] [x,y] (by simp [C.inv]; linarith)
  rw [C.inv_total (by linarith)]
  simpa [comm,commWord,val,L.total_eq (L.right _)] using p

theorem comm_spec {x y : G} (le : C.d x + C.d y ≤ 1/10) :
    L.mul (L.total y x) (L.comm x y) (L.total x y) ∧ C.d (L.comm x y) ≤ C.d x * C.d y := by
  obtain ⟨z,m,d⟩ := C.bracket x y le
  have a := C.total_le (x := y) (y := x) (by linarith)
  have nx := C.nn x
  have ny := C.nn y
  have b := C.left_undo (x := L.total y x) (y := z) (by nlinarith)
  rw [L.total_eq m] at b
  rw [C.comm_eq le,b]
  exact ⟨m,d⟩

theorem comm_inv {x y : G} (le : C.d x + C.d y ≤ 1/10) :
    L.inv (L.comm x y) = L.comm y x := by
  have a := C.total_le (x := x) (y := y) (by linarith)
  have b := C.total_le (x := y) (y := x) (by linarith)
  rw [C.comm_eq le,C.comm_eq (x := y) (by linarith),
    C.inv_total (by rw [C.inv]; linarith),inv_inv]

theorem comm_one {x y : G} (le : C.d x + C.d y ≤ 1/10) :
    L.comm x y = L.e ↔ L.Commutes x y := by
  have m := (C.comm_spec le).1
  constructor
  · intro e
    rw [e] at m
    exact L.unique m (L.right _)
  intro e
  unfold Commutes at e
  rw [e] at m
  exact C.cancel.1 _ trivial _ trivial _ trivial _ trivial m (L.right _)

theorem val_inv (w : List G) (le : weightSum C.d w ≤ 1/10) :
    L.val (w.reverse.map L.inv) = L.inv (L.val w) := by
  have cost : ∀ l : List G, weightSum C.d (l.reverse.map L.inv) = weightSum C.d l := by
    intro l
    simp [weightSum,List.map_map,Function.comp_def,C.inv,List.map_reverse]
  induction w with
  | nil => exact (inverse_of_left (L.left L.e)).symm
  | cons x w ih =>
    rw [weightSum_cons] at le
    have d := C.nn x
    have b := C.short w (by linarith)
    rw [List.reverse_cons,List.map_append,List.map_singleton,C.split_val _ _
      (by rw [cost]; simp [C.inv]; linarith),ih (by linarith)]
    change L.total _ (L.total _ L.e) = L.inv (L.total x (L.val w))
    rw [L.total_eq (L.right _),C.inv_total (by linarith)]

variable {r : ℕ} (g : Fin r → G)
theorem reverse_read (w : Word r) :
    (reverseSigns w).map (L.readLetter g) = (w.map (L.readLetter g)).reverse.map L.inv := by
  rw [reverseSigns,List.map_map,← List.map_reverse,List.map_map]
  apply List.map_congr_left
  rintro ⟨i,b⟩ _
  cases b <;> simp [readLetter,inv_inv]

theorem reverse_cost (w : Word r) :
    weightSum C.d ((reverseSigns w).map (L.readLetter g)) =
      weightSum C.d (w.map (L.readLetter g)) := by
  rw [reverse_read]
  simp [weightSum,List.map_map,Function.comp_def,C.inv,List.map_reverse]

theorem bracket_eval (u v : Word r)
    (le : weightSum C.d (u.map (L.readLetter g)) + weightSum C.d (v.map (L.readLetter g)) ≤ 1/20) :
    L.val ((Local.bracket u v).map (L.readLetter g)) =
      L.comm (L.val (u.map (L.readLetter g))) (L.val (v.map (L.readLetter g))) := by
  let a := u.map (L.readLetter g)
  let b := v.map (L.readLetter g)
  change weightSum C.d a + weightSum C.d b ≤ _ at le
  have na := weightSum_nn C.nn a
  have nb := weightSum_nn C.nn b
  have ax := C.short a (by linarith)
  have bx := C.short b (by linarith)
  rw [show Local.bracket u v = (reverseSigns u ++ reverseSigns v) ++ (u++v) by
    simp [Local.bracket,List.append_assoc],List.map_append,List.map_append,List.map_append]
  rw [C.split_val _ _ (by simp only [weightSum_append,C.reverse_cost]; unfold a b at le; linarith),
    C.split_val _ _ (by rw [C.reverse_cost,C.reverse_cost]; unfold a b at le; linarith),
    C.split_val a b (by linarith),reverse_read,reverse_read]
  change L.total (L.total (L.val (a.reverse.map L.inv)) (L.val (b.reverse.map L.inv))) _ = _
  rw [C.val_inv a (by linarith),C.val_inv b (by linarith),
    C.comm_eq (x := L.val a) (y := L.val b) (by linarith),C.inv_total (by linarith)]

theorem bracket_letters (i j : Letter r)
    (le : C.d (L.readLetter g i) + C.d (L.readLetter g j) ≤ 1/20) :
    L.val ((Local.bracket [i] [j]).map (L.readLetter g)) =
      L.comm (L.readLetter g i) (L.readLetter g j) := by
  rw [C.bracket_eval g [i] [j] (by simpa using le)]
  simp [val,L.total_eq (L.right _)]

end Chart
end BGT.Local
end

/- HallWitt -/
noncomputable section
namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} (C : Chart L) {r : ℕ}

namespace Free
def reduceStep (a : Letter r) (s : Word r) : Word r :=
  match s with
  | [] => [a]
  | b::w => if b = (a.1,!a.2) then w else a::b::w

def reduce (w : Word r) := w.foldr reduceStep []

def term (x y z : Fin 3) : Word 3 :=
  [(y,false)] ++ Local.bracket (Local.bracket [(x,true)] [(y,false)]) [(z,true)] ++ [(y,true)]

theorem hall_witt : reduce (term 0 1 2 ++ (term 1 2 0 ++ term 2 0 1)) = [] := by decide
theorem term_length (x y z : Fin 3) : (term x y z).length = 12 := rfl
end Free

theorem word_length_bound (g : Fin r → G) {b : ℝ} (small : ∀ i, C.d (g i) ≤ b)
    (w : Word r) : weightSum C.d (w.map (L.readLetter g)) ≤ w.length*b := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons,weightSum_cons,C.read_cost,List.length_cons,Nat.cast_succ]
    linarith only [ih,small a.1]

theorem reduce_word (g : Fin r → G) (small : ∀ i, C.d (g i) ≤ 1/1000000)
    (w : Word r) (le : w.length ≤ 100) :
    (Free.reduce w).length ≤ w.length ∧
    L.val (w.map (L.readLetter g)) = L.val ((Free.reduce w).map (L.readLetter g)) := by
  induction w with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons a w ih =>
    rw [List.length_cons] at le
    obtain ⟨l,e⟩ := ih (by omega)
    rw [show Free.reduce (a::w) = Free.reduceStep a (Free.reduce w) from rfl]
    rw [show L.val ((a::w).map (L.readLetter g)) =
      L.total (L.readLetter g a) (L.val (w.map (L.readLetter g))) from rfl,e]
    cases eq : Free.reduce w with
    | nil => exact ⟨by simp [Free.reduceStep],rfl⟩
    | cons b v =>
      rw [eq,List.length_cons] at l
      rw [Free.reduceStep]
      split
      · rename_i h
        subst b
        refine ⟨by simp; omega,?_⟩
        have rev : L.readLetter g (a.1,!a.2) = L.inv (L.readLetter g a) := by
          cases a with
          | mk i t => cases t <;> simp [readLetter,inv_inv]
        let x := L.readLetter g a
        let z := L.val (v.map (L.readLetter g))
        have hx : C.d x ≤ 1/1000000 := (C.read_cost _ _).le.trans (small _)
        have b := C.word_length_bound g small v
        have u : (v.length:ℝ) ≤ 100 := by exact_mod_cast (show v.length ≤ 100 by omega)
        have hz : C.d z ≤ 1/100 := (C.short _ (by linarith)).trans (by linarith)
        rw [List.map_cons,rev]
        change L.total x (L.total (L.inv x) z) = z
        rw [← C.assoc (by rw [C.inv]; linarith),L.total_eq (L.rightInv _),L.total_eq (L.left _)]
      exact ⟨by simp; omega,rfl⟩

theorem term_eval (g : Fin 3 → G) (small : ∀ i, C.d (g i) ≤ 1/1000000) (x y z : Fin 3) :
    L.val ((Free.term x y z).map (L.readLetter g)) = L.e ↔
      L.Commutes (L.comm (g x) (L.inv (g y))) (g z) := by
  let a := Local.bracket [(x,true)] [(y,false)]
  let b := Local.bracket a [(z,true)]
  let c := L.comm (g x) (L.inv (g y))
  have ha := C.word_length_bound g small a
  have hb := C.word_length_bound g small b
  rw [show a.length = 4 from rfl] at ha
  rw [show b.length = 10 from rfl] at hb
  norm_num only [Nat.cast_ofNat] at ha hb
  have ac : L.val (a.map (L.readLetter g)) = c := by
    have d := C.bracket_letters g (x,true) (y,false)
      (by simp only [C.read_cost]; linarith [small x,small y])
    exact d
  have sz : L.readLetter g (z,true) = g z := rfl
  have bc : L.val (b.map (L.readLetter g)) = L.comm c (g z) := by
    have d := C.bracket_eval g a [(z,true)]
      (by simp only [List.map_singleton,weightSum_cons,weightSum_nil,sz]; linarith [small z])
    rw [ac,List.map_singleton,sz,show L.val [g z] = g z from L.total_eq (L.right _)] at d
    exact d
  have sc := C.short (a.map (L.readLetter g)) (by linarith)
  rw [ac] at sc
  let t := L.comm c (g z)
  have sy := small y
  have st : C.d t ≤ 1/1000 := by
    have e := C.short (b.map (L.readLetter g)) (by linarith)
    rw [bc] at e
    unfold t
    linarith
  have m := C.binary (x := L.inv (g y)) (y := L.total t (g y))
    (by rw [C.inv]; linarith [C.total_le (x := t) (y := g y) (by linarith)])
  have eq : L.val ((Free.term x y z).map (L.readLetter g)) =
      L.total (L.inv (g y)) (L.total t (g y)) := by
    change L.val (([(y,false)] ++ b ++ [(y,true)]).map (L.readLetter g)) = _
    rw [List.append_assoc,List.map_append,List.map_append,List.map_singleton,List.map_singleton]
    change L.total (L.inv (g y)) (L.val (b.map (L.readLetter g) ++ [g y])) = _
    rw [C.split_val _ _ (by rw [weightSum_cons,weightSum_nil]; linarith),bc,
      show L.val [g y] = g y from L.total_eq (L.right _)]
  rw [eq,← C.comm_one (x := c) (y := g z) (by linarith [small z])]
  change _ ↔ t = L.e
  constructor
  · intro e
    rw [e] at m
    have k := C.cancel.1 _ trivial _ trivial _ trivial _ trivial m (L.leftInv _)
    have p := C.binary (x := t) (y := g y) (by linarith)
    rw [k] at p
    exact C.cancel.2.1 _ trivial _ trivial _ trivial _ trivial p (L.left _)
  intro e
  rw [e,L.total_eq (L.left _),L.total_eq (L.leftInv _)]

theorem hall_witt {x y z : G} (hx : C.d x ≤ 1/1000000)
    (hy : C.d y ≤ 1/1000000) (hz : C.d z ≤ 1/1000000)
    (p : L.Commutes (L.comm y (L.inv z)) x)
    (q : L.Commutes (L.comm z (L.inv x)) y) :
    L.Commutes (L.comm x (L.inv y)) z := by
  let g : Fin 3 → G := fun i => if i = 0 then x else if i = 1 then y else z
  have small (i : Fin 3) : C.d (g i) ≤ 1/1000000 := by
    unfold g
    split
    · exact hx
    split <;> assumption
  let f := L.readLetter g
  let w := Free.term 0 1 2
  let v := Free.term 1 2 0
  let u := Free.term 2 0 1
  have van : L.val ((w ++ (v ++ u)).map f) = L.e := by
    have e := (C.reduce_word g small (w ++ (v ++ u)) (by unfold w v u; decide)).2
    rw [Free.hall_witt] at e
    exact e
  have b (a b c : Fin 3) : weightSum C.d ((Free.term a b c).map f) ≤ 1/100 :=
    (C.word_length_bound g small _).trans (by rw [Free.term_length]; norm_num)
  have ew : weightSum C.d (w.map f) ≤ 1/100 := b 0 1 2
  have ev : weightSum C.d (v.map f) ≤ 1/100 := b 1 2 0
  have eu : weightSum C.d (u.map f) ≤ 1/100 := b 2 0 1
  have a : L.val (v.map f) = L.e := (C.term_eval g small 1 2 0).mpr p
  have d : L.val (u.map f) = L.e := (C.term_eval g small 2 0 1).mpr q
  rw [List.map_append,List.map_append,C.split_val _ _ (by rw [weightSum_append]; linarith),
    C.split_val _ _ (by linarith),a,d,L.total_eq (L.right _),L.total_eq (L.right _)] at van
  exact (C.term_eval g small 0 1 2).mp van

end BGT.Local.Chart
end

/- Tails -/
noncomputable section
namespace BGT.Local.Chart
open Classical
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ}

namespace Direction
variable (U : C.Direction)

theorem pi_unit : U.pi U.u = U.quotient.e := by
  apply Eq.symm
  apply (U.pi_eq (by rw [C.unit]; norm_num) U.small).mpr
  exact ⟨1,by rw [C.bill_one]; linarith [U.small],by rw [zpower_one,L.total_eq (L.left _)]⟩

theorem pi_read_cast (g : Fin r → U.Q) (i : Fin r) (s : Bool) :
    U.pi (L.readLetter (U.liftGen g) (i.castSucc,s)) =
      U.quotient.readLetter g (i,s) := by
  simpa only [readLetter,lift_cast] using U.pi_read g (i,s)

theorem pi_read_last (g : Fin r → U.Q) (s : Bool) :
    U.pi (L.readLetter (U.liftGen g) (Fin.last r,s)) = U.quotient.e := by
  simp only [readLetter,lift_last]
  split
  · exact U.pi_unit
  rw [← U.flip_pi U.small,U.pi_unit]
  exact (inverse_of_left (U.quotient.left U.quotient.e))

theorem small_pi {x : G} (hx : growth (r+1)*C.d x ≤ 1/10000) :
    growth r * U.nextChart.d (U.pi x) ≤ growth (r+1)*C.d x := by
  have b := (le_mul_of_one_le_left (C.nn x) (growth_one _)).trans hx
  change growth r * U.norm (U.pi x) ≤ _
  rw [growth_succ]
  linarith only [mul_le_mul_of_nonneg_left (U.norm_pi b) (growth_pos r).le,
    mul_nonneg (growth_pos r).le (C.nn x)]

theorem quotient_comm {x y z : G} (hx : C.d x ≤ 1/1000000) (hy : C.d y ≤ 1/1000000)
    (hz : C.d z ≤ 1/1000000) (m : L.mul (L.total y x) z (L.total x y)) :
    U.quotient.mul (U.quotient.total (U.pi y) (U.pi x)) (U.pi z)
      (U.quotient.total (U.pi x) (U.pi y)) := by
  have a : C.d (L.total x y) ≤ 1/10000 := (C.total_le (by linarith)).trans (by linarith)
  have b : C.d (L.total y x) ≤ 1/10000 := (C.total_le (by linarith)).trans (by linarith)
  rw [U.pi_mul (by linarith) (by linarith) b,U.pi_mul (by linarith) (by linarith) a]
  exact U.descend b (by linarith) a m

end Direction

namespace Tower
variable {δ : ℝ} {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

theorem signed (T : Tower δ C g m S) (a : Letter r) : S 0 (L.readLetter g a) := by
  induction T with
  | stop => exact Fin.elim0 a.1
  | @step G L C U small r g m S prev ih =>
    rw [Direction.pull,if_pos (Nat.zero_le _)]
    obtain ⟨i,s⟩ := a
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [U.pi_read_last]
      exact prev.unit _
    rw [U.pi_read_cast]
    exact ih _

theorem multiply (T : Tower δ C g m S) {x y : G} (hx : S 0 x) (hy : S 0 y)
    (le : growth r * (C.d x + C.d y) ≤ 1/100000) : S 0 (L.total x y) := by
  induction T with
  | @stop G L C done =>
    change x = L.e at hx
    change y = L.e at hy
    subst x y
    exact L.total_eq (L.left _)
  | @step G L C U small r g m S prev ih =>
    simp only [Direction.pull,if_pos (Nat.zero_le _)] at hx hy ⊢
    have nx := C.nn x
    have ny := C.nn y
    have a := (le_mul_of_one_le_left (add_nonneg nx ny) (growth_one _)).trans le
    have b := C.total_le (x := x) (y := y) (by linarith)
    rw [← U.pi_mul (by linarith) (by linarith) (by linarith)]
    apply ih hx hy
    have px := mul_nonneg (growth_pos (r+1)).le nx
    have py := mul_nonneg (growth_pos (r+1)).le ny
    have u := U.small_pi (r := r) (x := x) (by linarith)
    have v := U.small_pi (r := r) (x := y) (by linarith)
    linarith only [u,v,le]

theorem word (T : Tower δ C g m S) (w : List G) (mem : ∀ x ∈ w, S 0 x)
    (le : growth r * weightSum C.d w ≤ 1/1000000) : S 0 (L.val w) := by
  induction w with
  | nil => exact T.unit _
  | cons x w ih =>
    rw [weightSum_cons] at le
    have nx := mul_nonneg (growth_pos r).le (C.nn x)
    have b : growth r * weightSum C.d w ≤ 1/1000000 := by linarith
    have sw := C.short w (by
      linarith [(le_mul_of_one_le_left (weightSum_nn C.nn w) (growth_one _)).trans b])
    change S 0 (L.total x (L.val w))
    exact T.multiply (mem x (by simp)) (ih (fun a ha => mem a (by simp [ha])) b)
      (by linarith only [mul_le_mul_of_nonneg_left sw (growth_pos r).le,le,nx])

theorem read_le (T : Tower δ C g m S) (i : Fin r) (s : Bool) :
    C.d (L.readLetter g (i,s)) ≤ m i := (C.read_cost _ _).le.trans (T.gen i)

theorem bracket_tail (T : Tower δ C g m S) (cut : δ ≤ 1/1000000)
    (i j : Fin r) (lt : i < j) (s t : Bool) (z : G)
    (comm : L.mul (L.total (L.readLetter g (j,t)) (L.readLetter g (i,s))) z
      (L.total (L.readLetter g (i,s)) (L.readLetter g (j,t)))) :
    S (j.val+1) z := by
  induction T with
  | stop => exact Fin.elim0 i
  | @step G L C U small r g m S prev ih =>
    have T := Tower.step U small prev
    have bound (a : Fin (r+1)) (b : Bool) :
        C.d (L.readLetter (U.liftGen g) (a,b)) ≤ 1/1000000 :=
      (T.read_le a b).trans ((T.le a).trans cut)
    induction j using Fin.lastCases with
    | last =>
      have e : C.d (L.readLetter (U.liftGen g) (Fin.last r,t)) = C.d U.u := by
        rw [C.read_cost]; simp
      have q := U.central e ((bound i s).trans (by norm_num))
      rw [q] at comm
      have ez := C.cancel.1 _ trivial _ trivial _ trivial _ trivial comm (L.right _)
      rw [ez]
      exact T.unit _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge (Fin.le_last _) lt)
      | cast i =>
        have hx := bound i.castSucc s
        have hy := bound j.castSucc t
        obtain ⟨v,p,b⟩ := C.bracket _ _ (by linarith : C.d (L.readLetter (U.liftGen g)
          (i.castSucc,s)) + C.d (L.readLetter (U.liftGen g) (j.castSucc,t)) ≤ 1/10)
        rw [C.cancel.1 _ trivial _ trivial _ trivial _ trivial p comm] at b
        have hz : C.d z ≤ 1/1000000 := b.trans
          ((mul_le_mul hx hy (C.nn _) (by norm_num)).trans (by norm_num))
        have q := U.quotient_comm hx hy hz comm
        rw [U.pi_read_cast,U.pi_read_cast] at q
        rw [Direction.pull,if_pos (show j.castSucc.val + 1 ≤ r from j.isLt)]
        exact ih i j (Fin.castSucc_lt_castSucc_iff.mp lt) (U.pi z) q

end Tower
end BGT.Local.Chart
end

/- Boxes -/
noncomputable section
namespace BGT.Local.Chart
open Classical Finset
variable {G : Type} {L : Local G} {C : Chart L} {r D P : ℕ} {δ : ℝ}

/-- The enlargement used to count ordered coordinate vectors for arbitrary words. -/
def factor (_ : ℕ) : ℕ := 4
def normalC (D : ℕ) : ℝ := ((factor D ^ D : ℕ) : ℝ)

theorem factor_one (D : ℕ) : 1 ≤ factor D := by unfold factor; decide
theorem normalC_one (D : ℕ) : 1 ≤ normalC D := by
  unfold normalC
  exact_mod_cast one_le_pow₀ (factor_one D)

def cutoff (D P : ℕ) := min (limit D P) (linearRadius D)

theorem cutoff_pos (D P : ℕ) : 0 < cutoff D P :=
  lt_min (limit_pos D P) (linearRadius_pos D)

theorem normalC_eq (D : ℕ) : normalC D = (2:ℝ)^(2*D) := by
  rw [normalC,factor,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  norm_num

/-- All the local product domains are fixed before the choice of chart. -/
structure Budget (r D : ℕ) (δ : ℝ) : Prop where
  rank : r ≤ D
  pos : 0 < δ
  tiny : growth r * δ ≤ 1/1000000
  boxes : growth r * (r*δ) ≤ 1/10000000
  aux : (r:ℝ)*(normalC D * δ) ≤ 1
  tree : (4:ℝ)^(r+1)*δ ≤ 1/10

  slack : (growth r)^3 * ((r:ℝ)+1)^2 * δ ≤ 1/10000000

theorem growth_le_pow (D : ℕ) : growth D ≤ (2:ℝ)^(34*D) := by
  rw [growth,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem succ_le_pow (D : ℕ) : (D:ℝ)+1 ≤ 2^D := by
  exact_mod_cast (show D+1 ≤ 2^D from Nat.lt_two_pow_self)

theorem radius_budget (h : r ≤ D) (pos : 0 < δ) (le : δ ≤ linearRadius D) :
    Budget r D δ := by
  have g := growth_pos r
  have sub {b : ℝ} {n : ℕ} (_p : 0 ≤ b) (bnd : b ≤ 2^n) (hn : n+24 ≤ 128*(D+1)) :
      b*δ ≤ 1/10000000 := by
    apply (mul_le_mul bnd le pos.le (by positivity)).trans
    rw [linearRadius,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact (mul_le_mul_of_nonneg_left (by norm_num : (10000000:ℝ) ≤ 2^24) (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hn)
  have gr := growth_le_pow r
  have z := succ_le_pow r
  have v : (r:ℝ) ≤ 2^r := by linarith
  refine ⟨h,pos,?_,?_,?_,?_,?_⟩
  · exact (sub g.le gr (by omega)).trans (by norm_num)
  · rw [← mul_assoc]
    exact sub (by positivity) ((mul_le_mul gr v (by positivity) (by positivity)).trans_eq
      (pow_add _ _ _).symm) (by omega)
  · rw [← mul_assoc,normalC_eq]
    exact (sub (by positivity) ((mul_le_mul_of_nonneg_right v (by positivity)).trans_eq
      (pow_add _ _ _).symm) (by omega)).trans (by norm_num)
  · rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    exact (sub (by positivity) le_rfl (by omega)).trans (by norm_num)
  · have u := mul_le_mul (pow_le_pow_left₀ g.le gr 3)
      (pow_le_pow_left₀ (by positivity) z 2) (by positivity) (by positivity)
    rw [← pow_mul,← pow_mul,← pow_add] at u
    exact sub (by positivity) u (by omega)

theorem cutoff_budget (P : ℕ) (h : r ≤ D) : Budget r D (cutoff D P) :=
  radius_budget h (cutoff_pos _ _) (min_le_right _ _)

theorem Budget.small (b : Budget r D δ) : δ ≤ 1/1000000 :=
  (le_mul_of_one_le_left b.pos.le (growth_one r)).trans b.tiny

theorem Budget.cost (b : Budget r D δ) : (r:ℝ)*δ ≤ 1/1000000 :=
  (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) b.pos.le)
    (growth_one r)).trans (b.boxes.trans (by norm_num))

def sides (δ : ℝ) (m : Fin r → ℝ) := fun i => δ / m i

def values (L : Local G) (g : Fin r → G) (N : Fin r → ℝ) : Set G :=
  {z | ∃ w, Fits N w ∧ L.Product (w.map (L.readLetter g)) z}

def progression (C : Chart L) (g : Fin r → G) (N : Fin r → ℝ) : Finset G :=
  letI := C.finite
  (Set.toFinite (values L g N)).toFinset

variable {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop} {N : Fin r → ℝ}

theorem mem_progression {x : G} : x ∈ C.progression g N ↔ x ∈ values L g N := by
  unfold progression
  exact Set.Finite.mem_toFinset _

theorem values_box (C : Chart L) {c : ℝ} (le : ∀ i, N i * C.d (g i) ≤ c)
    (small : (r:ℝ)*c ≤ 1) : L.Box g N (values L g N) :=
  ⟨fun _ fit => ⟨_,C.product _ ((C.fits_cost fit le).trans small)⟩,fun _ => Iff.rfl⟩

namespace Tower
variable (T : Tower δ C g m S)
include T

theorem side_one (i : Fin r) : 1 ≤ sides δ m i := (one_le_div (T.pos i)).mpr (T.le i)

theorem side_pos (i : Fin r) : 0 < sides δ m i := zero_lt_one.trans_le (T.side_one i)

theorem side_cost (i : Fin r) : sides δ m i * C.d (g i) ≤ δ :=
  (mul_le_mul_of_nonneg_left (T.gen i) (T.side_pos i).le).trans_eq
    (div_mul_cancel₀ _ (T.pos i).ne')

theorem main_box (b : Budget r D δ) :
    L.Box g (sides δ m) (C.progression g (sides δ m)) :=
  ⟨(C.values_box T.side_cost (b.cost.trans (by norm_num))).1,fun _ => mem_progression⟩

theorem exponent_bound (b : Budget r D δ) {n : Fin r → ℤ}
    (hn : ∀ i, |(n i:ℝ)| ≤ sides δ m i) : expCost m n ≤ 1/1000000 := by
  apply le_trans _ b.cost
  simpa [expCost] using sum_le_sum (s := univ)
    (fun i _ => (le_div_iff₀ (T.pos i)).mp (hn i))

theorem realization {n : Fin r → ℤ} (le : expCost m n ≤ 1/1000000) :
    L.Product (L.sequence g n) (L.val (L.sequence g n)) :=
  C.product _ ((C.sequence_cost T.gen n).trans (le.trans (by norm_num)))

theorem contains_ball (b : Budget r D δ) {x : G} (hx : C.d x ≤ δ/growth D) :
    x ∈ C.progression g (sides δ m) := by
  have h : growth r * C.d x ≤ δ := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (growth_mono b.rank) (C.nn x)).trans
      ((le_div_iff₀ (growth_pos D)).mp hx)
  obtain ⟨n,cost,_,eq⟩ := T.expand 0 x (T.tiny (b.small.trans (by norm_num)) x h)
    (h.trans b.small)
  refine mem_progression.mpr ⟨ordered n,ordered_fits.mpr ?_,?_⟩
  · intro i
    exact (le_div_iff₀ (T.pos i)).mpr ((expCost_entry T.pos n i).trans (cost.trans h))
  exact eq ▸ T.realization (cost.trans (h.trans b.small))

theorem proper_box (b : Budget r D δ) : L.Proper g (sides δ m) (normalC D) := by
  have aux (n : Fin r → ℤ) (hn : ∀ i, |(n i:ℝ)| ≤ sides δ m i / normalC D) :=
    T.exponent_bound b (n := n) (fun i =>
      (hn i).trans (div_le_self (T.side_pos i).le (normalC_one D)))
  intro n hn
  refine ⟨_,T.realization (aux n hn),?_⟩
  intro l hl p
  exact T.proper l n (aux l hl) (aux n hn) (Paths.product_val p)

theorem aux_box (b : Budget r D δ) (i j : Fin r) :
    let M := fun k => if j < k then normalC D * sides δ m k / (sides δ m i * sides δ m j) else 0
    L.Box g M (values L g M) := by
  apply C.values_box _ b.aux
  intro k
  have nc := zero_lt_one.trans_le (normalC_one D)
  have pd := b.pos
  split
  · have den := one_le_mul_of_one_le_of_one_le (T.side_one i) (T.side_one j)
    have pk := T.side_pos k
    exact (mul_le_mul_of_nonneg_right (div_le_self (by positivity) den) (C.nn _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (T.side_cost k) nc.le)
  rw [zero_mul]
  positivity

theorem aux_coord (b : Budget r D δ) (i j k : Fin r) :
    growth r * (m i * m j) / m k ≤
      normalC D * sides δ m k / (sides δ m i * sides δ m j) := by
  have pi := T.pos i
  have pj := T.pos j
  have pk := T.pos k
  have pd := b.pos
  have l : growth r ≤ normalC D / δ :=
    (le_div_iff₀ pd).mpr (b.tiny.trans ((by norm_num : (1:ℝ)/1000000 ≤ 1).trans
      (normalC_one D)))
  calc
    _ ≤ (normalC D / δ) * (m i * m j) / m k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l (by positivity)) pk.le
    _ = _ := by unfold sides; field_simp

theorem triangular (b : Budget r D δ) : L.Triangular g (sides δ m) (normalC D) := by
  intro i j lt a d
  let x := L.readLetter g (i,a)
  let y := L.readLetter g (j,d)
  have ux : C.d x ≤ m i := T.read_le _ _
  have uy : C.d y ≤ m j := T.read_le _ _
  have p := T.pos i
  have q := T.pos j
  have sm : C.d x + C.d y ≤ 1/20 := by linarith [T.le i,T.le j,b.small]
  obtain ⟨prod,bound⟩ := C.comm_spec (sm.trans (by norm_num))
  have hz := bound.trans (mul_le_mul ux uy (C.nn _) p.le)
  have h : m i * m j ≤ δ :=
    (mul_le_of_le_one_right p.le ((T.le j).trans (b.small.trans (by norm_num)))).trans (T.le i)
  have len := mul_le_mul_of_nonneg_left hz (growth_pos r).le
  have cost := len.trans ((mul_le_mul_of_nonneg_left h (growth_pos r).le).trans b.tiny)
  obtain ⟨n,cn,pre,eq⟩ := T.expand _ _ (T.bracket_tail b.small i j lt a d _ prod) cost
  refine ⟨_,T.aux_box b i j,L.comm x y,⟨ordered n,ordered_fits.mpr ?_,?_⟩,?_⟩
  · intro k
    split
    · exact ((le_div_iff₀ (T.pos k)).mpr
        ((expCost_entry T.pos n k).trans (cn.trans len))).trans (T.aux_coord b i j k)
    next h =>
      rw [pre k (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (le_of_not_gt h)))]
      simp
  · exact eq ▸ T.realization (cn.trans cost)
  rw [← C.bracket_letters g (i,a) (j,d) sm]
  apply C.product
  apply (C.word_length_bound g (fun k => (T.gen k).trans (T.le k)) _).trans
  rw [show (Local.bracket [(i,a)] [(j,d)]).length = 4 from rfl]
  norm_num
  linarith [b.small]

end Tower
end BGT.Local.Chart
end

/- Radii -/
noncomputable section
namespace BGT.Local.Chart

theorem two_pow_mono {i j : ℕ} (le : i ≤ j) : (2:ℝ)^i ≤ 2^j :=
  pow_le_pow_right₀ (by norm_num) le

/-- The stacked strings and signed word estimate both use a radius
with a linear exponent. The additional 34 bits per stage pay for growth. -/
def halvings (D : ℕ) := 162 * (D+1)

theorem scale_reached (D : ℕ) :
    (1/1000:ℝ)/2^(halvings D) ≤ linearRadius D / growth D := by
  rw [linearRadius,div_div,div_div]
  apply one_div_le_one_div_of_le (by have := growth_pos D; positivity)
  have e := mul_le_mul_of_nonneg_left (growth_le_pow D)
    (by positivity : 0 ≤ (2:ℝ)^(128*(D+1)))
  rw [← pow_add] at e
  exact e.trans ((two_pow_mono (show 128*(D+1) + 34*D ≤ halvings D by
    unfold halvings; omega)).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

end BGT.Local.Chart
end

/- ExplicitStatement -/
noncomputable section
namespace BGT
open Local

def Theorem11 : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) (L : Local G) (A : Finset G),
      L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ) (C : ℝ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        (A.card : ℝ) ≤ (2 : ℝ) ^ (k ^ 10000000) * P.card ∧
        r ≤ k ^ 1300000 ∧ s ≤ k ^ 1300000 ∧
        C ≤ (2 : ℝ) ^ (k ^ 10000000) ∧
        CosetNormal L P r s C

def Theorem11Sharp : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) (L : Local G) (A : Finset G),
      L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ) (C : ℝ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        (A.card : ℝ) ≤ (2 : ℝ) ^ (k ^ 529) * P.card ∧
        r ≤ k ^ 261 ∧ s ≤ k ^ 261 ∧
        C ≤ (2 : ℝ) ^ (k ^ 262) ∧
        CosetNormal L P r s C

end BGT
end

/- Reduced -/
/-! Growth from symmetric centres. At the frontier of X^i A, neither
the identity nor the inverse of the incoming centre creates a new point. -/
noncomputable section
namespace BGT.Local
open Classical Finset

def reduced (x : ℝ) : Budget := ⟨x,max 1 (param x - 2)⟩

theorem reduced_rate (x : ℝ) : branch (reduced x) = max 1 (param x - 2) := by
  have p := param_two x
  change max 1 (min (max 1 (param x - 2)) (param x)) = _
  omega

def pathsBound (k b i : ℕ) := 1 + (k-1) * ∑ j ∈ range i, b^j

theorem pathsBound_le {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (len : i ≤ 57) :
    let b := max 1 (k-2)
    pathsBound k b i ≤ multiplier k b i := by
  let b := max 1 (k-2)
  change pathsBound k b i ≤ multiplier k b i
  by_cases z : i = 0
  · subst i; simp [pathsBound,multiplier]
  by_cases o : i = 1
  · subst i; simp [pathsBound,multiplier]; omega
  by_cases sm : k ≤ 3
  · have eq : b = 1 := by unfold b; omega
    rw [eq]
    have cases : k = 2 ∨ k = 3 := by omega
    rcases cases with rfl|rfl <;> simp [pathsBound,multiplier,z,o,len] <;> split_ifs <;> omega
  have bp : 2 ≤ b := by unfold b; omega
  have bk : b ≤ k := by unfold b; omega
  have bk' : k = b+2 := by unfold b; omega
  have big (n : ℕ) : (b-1)*pathsBound k b n + 2 = (b+1)*b^n := by
    induction n with
    | zero => simp [pathsBound]; omega
    | succ n ih =>
      have e : pathsBound k b (n+1) = b * pathsBound k b n + 2 := by
        unfold pathsBound
        rw [sum_range_succ']
        simp only [pow_succ',← mul_sum,pow_zero]
        have h : k-1 = b+1 := by omega
        rw [h]; ring
      rw [e,pow_succ']
      nlinarith only [congrArg (fun t => b*t) ih,show b-1+1=b by omega]
  have bp' : 0 < b := by omega
  have ratio : (b+1)*b^3 ≤ (b-1)*k^3 := by
    rw [bk']
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le bp
    rw [e,show 2+d-1=d+1 by omega]
    ring_nf
    omega
  have aux (a j : ℕ) (p : 3 ≤ a) (q : i ≤ a+j) :
      pathsBound k b i ≤ k^a * b^j := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (b-1)*b^3 by
      have : 0 < b-1 := by omega
      positivity)
    calc
      _ = ((b-1)*pathsBound k b i)*b^3 := by ring
      _ ≤ ((b+1)*b^i)*b^3 := Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans_eq (big i))
      _ ≤ ((b+1)*b^(a+j))*b^3 := by gcongr
      _ = (b+1)*b^3*b^(a-3)*(b^3*b^j) := by
        rw [pow_add,← mul_assoc,← mul_assoc, mul_assoc ((b+1)*b^3),
          ← pow_add,Nat.sub_add_cancel p]
        ring
      _ ≤ (b-1)*k^3*k^(a-3)*(b^3*b^j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul ratio (Nat.pow_le_pow_left bk _))
      _ = _ := by
        rw [mul_assoc (b-1),← pow_add,Nat.add_sub_of_le p]
        ring
  unfold multiplier
  split_ifs <;> first | omega | apply aux <;> omega

variable {G : Type} {L : Local G} {X A : Finset G} {K : ℝ}

def layer (L : Local G) (X A : Finset G) : ℕ → Finset G
  | 0 => A
  | n+1 => (X ×ˢ layer L X A n).image (fun p => L.total p.1 p.2)

theorem layer_step {x : G} {i : ℕ} :
    x ∈ layer L X A (i+1) ↔ ∃ z ∈ X, ∃ y ∈ layer L X A i, L.total z y = x := by
  simp [layer,mem_image]
  exact ⟨fun ⟨a,b,⟨u,v⟩,q⟩ => ⟨a,u,b,v,q⟩,fun ⟨a,u,b,v,q⟩ => ⟨a,b,⟨u,v⟩,q⟩⟩

theorem layer_inc (one : L.e ∈ X) (i : ℕ) :
    layer L X A i ⊆ layer L X A (i+1) := fun x hx =>
  layer_step.mpr ⟨_,one,x,hx,L.total_eq (L.left _)⟩

variable (h : L.Covered K A) (cube : (X:Set G) ⊆ L.power A 3)
include h cube

theorem layer_inside {i : ℕ} (hi : i ≤ 57) {y : G} (hy : y ∈ layer L X A i) :
    y ∈ L.power A (3*i+1) := by
  induction i generalizing y with
  | zero => exact letter hy h
  | succ i ih =>
    obtain ⟨z,hz,a,ha,rfl⟩ := layer_step.mp hy
    obtain ⟨w,hw,q⟩ := join h (cube hz) (ih (by omega) ha) (by omega)
    rw [L.total_eq q,show 3*(i+1)+1=3+(3*i+1) by omega]
    exact hw

theorem layer_covers (cov : L.pair A A ⊆ L.pair X A) {i : ℕ} (hi : i ≤ 57) :
    L.power A (i+1) ⊆ (layer L X A i : Set G) := by
  induction i with
  | zero =>
    rintro x ⟨w,⟨l,m⟩,p⟩
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp l
    rw [p.single L]; exact m a (by simp)
  | succ i ih =>
    intro x hx
    obtain ⟨z,hz,y,hy,q⟩ := cover_step h cube cov (n := i) (by omega) hx
    exact layer_step.mpr ⟨_,hz,_,ih (by omega) hy,L.total_eq q⟩

variable (sym : L.Symmetric X) (c : X.card ≤ param K)
include sym c

theorem frontier {i : ℕ} (hi : i ≤ 57) :
    (layer L X A (i+1) \ layer L X A i).card ≤
      (param K-1) * (max 1 (param K-2))^i * A.card := by
  induction i with
  | zero =>
    have u := card_sdiff_add_card_eq_card (layer_inc (A := A) sym.1 0)
    have m : (layer L X A 1).card ≤ param K * A.card := by
      rw [layer]
      apply card_image_le.trans
      rw [card_product,layer]
      exact Nat.mul_le_mul_right _ c
    rw [pow_zero,mul_one,Nat.sub_mul,one_mul]
    change _ + A.card = (layer L X A 1).card at u
    omega
  | succ i ih =>
    let B := layer L X A (i+1)
    let C := layer L X A i
    let D := layer L X A (i+2)
    let F (y : G) := (X.filter (fun x => L.total x y ∉ B)).image (fun x => L.total x y)
    have sub : D \ B ⊆ (B \ C).biUnion F := by
      intro z hz
      obtain ⟨mem,out⟩ := mem_sdiff.mp hz
      obtain ⟨x,hx,y,hy,rfl⟩ := layer_step.mp mem
      have ny : y ∉ C := fun a => out (layer_step.mpr ⟨_,hx,_,a,rfl⟩)
      exact mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hy,ny⟩,
        mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,out⟩,rfl⟩⟩
    have bd (y : G) (hy : y ∈ B \ C) : (F y).card ≤ max 1 (param K-2) := by
      obtain ⟨ub,nc⟩ := mem_sdiff.mp hy
      obtain ⟨x,hx,z,hz,t⟩ := layer_step.mp ub
      have xz := layer_inside h cube (by omega) hz
      obtain ⟨w,hw,m⟩ := join h (cube hx) xz (by omega)
      rw [L.total_eq m] at t
      subst y
      have step : L.total (L.inv x) w = z := by
        obtain ⟨v,_,r⟩ := join h (cube (sym.2 x hx)) hw (by omega)
        exact (L.total_eq r).trans (L.assoc (L.leftInv x) m (L.left _) r).symm
      have ne : L.inv x ≠ L.e := by
        intro e
        rw [e,L.total_eq (L.left _)] at step
        exact nc (step.symm ▸ hz)
      apply card_image_le.trans
      apply le_trans (card_le_card (t := (X.erase L.e).erase (L.inv x)) ?_)
      · rw [card_erase_of_mem (mem_erase.mpr ⟨ne,sym.2 x hx⟩),card_erase_of_mem sym.1]
        omega
      intro a ha
      obtain ⟨u,v⟩ := mem_filter.mp ha
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,u⟩⟩
      · rintro rfl
        exact v (step.symm ▸ layer_inc sym.1 i hz)
      · rintro rfl
        rw [L.total_eq (L.left _)] at v
        exact v ub
    apply (card_le_card sub).trans
    apply (card_biUnion_le_card_mul _ F _ bd).trans
    apply (Nat.mul_le_mul_right _ (ih (by omega))).trans_eq
    rw [pow_succ]; ring

theorem layer_bound {i : ℕ} (hi : i ≤ 57) :
    (layer L X A i).card ≤ pathsBound (param K) (max 1 (param K-2)) i * A.card := by
  induction i with
  | zero => simp [layer,pathsBound]
  | succ i ih =>
    rw [← card_sdiff_add_card_eq_card (layer_inc sym.1 i)]
    apply (Nat.add_le_add (frontier h cube sym c (by omega)) (ih (by omega))).trans_eq
    rw [pathsBound,pathsBound,sum_range_succ]
    ring

omit h cube sym c in
theorem Approximate.controlled {K : ℝ} (a : L.Approximate K A) : L.Covered (reduced K) A := by
  obtain ⟨X,sym,cube,c,cov⟩ := a.2.2
  have x : X.card ≤ param K :=
    Nat.cast_le (α := ℝ) |>.mp (c.trans ((Nat.le_ceil K).trans (Nat.cast_le.mpr (le_max_right _ _))))
  refine ⟨a.1,a.2.1,.inr ?_⟩
  intro i hi
  rw [reduced_rate]
  by_cases le : i ≤ 57
  · refine ⟨_,layer_covers a.covered cube cov le,?_⟩
    exact_mod_cast (layer_bound a.covered cube sym x le).trans
      (Nat.mul_le_mul_right A.card (pathsBound_le (param_two K) i le))
  obtain ⟨B,sub,bd⟩ := cover_growth a.covered cube cov i hi
  refine ⟨B,sub,bd.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  have e : multiplier (param (reduced K)) (max 1 (param K-2)) i = param K^i := by
    unfold multiplier
    split_ifs <;> first | omega | rfl
  rw [e]
  exact_mod_cast Nat.pow_le_pow_left x i

end BGT.Local
end

/- Linear -/
/-! Control ordered coordinates by the signed counts of the original word. -/
noncomputable section
namespace BGT.Local.Chart
open Classical Finset
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ} {δ : ℝ}

def linearCost (m b : Fin r → ℝ) := ∑ i, |b i| * m i

theorem abs_vector_le (C : Chart L) (x : G) {b t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, |b*C.v x i| ≤ t) : |b| * C.d x ≤ t := by
  by_cases z : b = 0
  · simpa [z] using ht
  have p := abs_pos.mpr z
  rw [mul_comm,← le_div_iff₀ p]
  apply C.sup _ _ (by positivity)
  intro i
  rw [le_div_iff₀ p,mul_comm,← abs_mul]
  exact h i

namespace Tower
variable {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

/-- At each removal the raw projection annihilates the last generator.
The second sign of the new chart contributes only a quadratic error. -/
theorem linear_bound (T : Tower δ C g m S) (pd : 0 ≤ δ)
    (b : Fin r → ℝ) {η : ℝ} (nn : 0 ≤ η)
    (bd : ∀ i, |∑ j, b j * C.v (g j) i| ≤ η) :
    linearCost m b ≤ growth r * (η + δ * linearCost m b) := by
  induction T generalizing η with
  | stop => simpa [linearCost,growth] using nn
  | @step G L C U small r g m S prev ih =>
    let a := initVec b
    let B := linearCost m a
    let c := b (Fin.last r)
    have cost : linearCost (snoc m (C.d U.u)) b = B + |c| * C.d U.u := by
      unfold linearCost
      rw [Fin.sum_univ_castSucc]
      simp [B,linearCost,snoc,a,c,initVec]
    have nb : 0 ≤ B := sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (prev.pos j).le
    have split (i : C.I) : |(∑ j, a j * C.v (U.rep (g j)) i) + c*C.v U.u i| ≤ η := by
      have e := bd i
      rw [Fin.sum_univ_castSucc] at e
      simpa only [U.lift_cast,U.lift_last] using e
    have last : |c| * C.d U.u ≤ η + B := by
      apply C.abs_vector_le _ (by positivity)
      intro i
      have e : |∑ j, a j * C.v (U.rep (g j)) i| ≤ B := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((C.coord _ _).trans
          ((U.lift_length g j).trans (prev.gen j))) (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp (split i),abs_le.mp e]
    have raw (i : C.I) : |∑ j, a j * U.raw i (g j)| ≤ 3*η := by
      have e : (∑ j, a j * U.raw i (g j)) =
          ((∑ j, a j * C.v (U.rep (g j)) i) + c*C.v U.u i) -
          U.ratio i * ((∑ j, a j * C.v (U.rep (g j)) U.pivot) + c*C.v U.u U.pivot) := by
        simp only [Direction.raw,Direction.proj,mul_sub,sum_sub_distrib,mul_add,mul_sum]
        simp_rw [mul_left_comm (a _) (U.ratio i)]
        have z : U.ratio i * C.v U.u U.pivot = C.v U.u i :=
          div_mul_cancel₀ _ (abs_pos.mp U.pivot_pos)
        linarith only [congrArg (fun t : ℝ => c*t) z]
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith only [split i,mul_le_mul (U.ratio_le i) (split U.pivot) (abs_nonneg _) (by norm_num)]
    have err (i : C.I) :
        |(∑ j, a j * U.opposite i (g j)) + ∑ j, a j * U.raw i (g j)| ≤ 12*δ*B := by
      rw [← sum_add_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      unfold B linearCost
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [← mul_add,abs_mul]
      have h := (U.lift_length g j).trans (prev.gen j)
      have sq := mul_le_mul (h.trans (prev.le j)) h (C.nn _) pd
      have e := (U.signed_error (g j) i).trans
        (mul_le_mul_of_nonneg_left (show C.d (U.rep (g j)) ^ 2 ≤ δ*m j by rw [pow_two]; exact sq) (by norm_num))
      exact (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans_eq (by ring)
    have next (i : U.nextChart.I) :
        |∑ j, a j * U.nextChart.v (g j) i| ≤ 100000000*(3*η+12*δ*B) := by
      change |∑ j, a j * U.vector (g j) i| ≤ _
      simp only [Direction.vector,mul_left_comm (a _) (100000000:ℝ),← mul_sum,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 100000000)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rcases i with ⟨s,i⟩
      cases s
      · simp only [Bool.false_eq_true,ite_false]
        rw [abs_le]
        constructor <;> linarith only [abs_le.mp (raw i),abs_le.mp (err i)]
      simpa only [ite_true] using (raw i).trans
        (le_add_of_nonneg_right (show 0 ≤ 12*δ*B by positivity))
    have recur := ih a (by positivity) next
    rw [cost,growth_succ]
    have ng := growth_one r
    have q := C.nn U.u
    change B ≤ growth r * (100000000*(3*η+12*δ*B) + δ*B) at recur
    have gp := growth_pos r
    linarith only [last,recur,le_mul_of_one_le_left nn ng,
      mul_nonneg gp.le nn, mul_nonneg gp.le (mul_nonneg pd nb),
      mul_nonneg gp.le (mul_nonneg pd (mul_nonneg (abs_nonneg c) q))]

end Tower
variable {D : ℕ}

def signed (a : Letter r) : ℝ := if a.2 then 1 else -1
def balance (w : Word r) (i : Fin r) :=
  weightSum (fun a : Letter r => if a.1 = i then signed a else 0) w

theorem balance_le (w : Word r) (i : Fin r) :
    |balance w i| ≤ ((w.filter fun a => a.1 == i).length:ℝ) := by
  induction w with
  | nil => simp [balance]
  | cons a w ih =>
    unfold balance at *
    rw [weightSum_cons]
    apply (abs_add_le _ _).trans
    rw [List.filter_cons]
    by_cases h : a.1 = i
    · have z : |signed a| = 1 := by unfold signed; split <;> simp
      simp [h,z]
      linarith
    simp [h,ih]

theorem balance_ordered (n : Fin r → ℤ) (i : Fin r) : balance (ordered n) i = (n i:ℝ) := by
  let f (a : Letter r) := if a.1 = i then signed a else (0:ℝ)
  let block (j : Fin r) := List.replicate (n j).natAbs (j,decide (0 ≤ n j))
  have e (v : List (Fin r)) :
      weightSum f (v.flatMap block) = weightSum (fun j => if j = i then (n i:ℝ) else 0) v := by
    induction v with
    | nil => simp
    | cons j v ih =>
      rw [List.flatMap_cons,weightSum_append,ih,weightSum_cons]
      congr 1
      unfold block
      rw [weightSum_replicate]
      by_cases h : j = i
      · subst j
        by_cases z : 0 ≤ n i
        · simp [f,signed,z,abs_of_nonneg (show 0 ≤ (n i:ℝ) by exact_mod_cast z)]
        simp [f,signed,z,abs_of_neg (show (n i:ℝ) < 0 by exact_mod_cast lt_of_not_ge z)]
      simp [f,h]
  apply (e (List.finRange r)).trans
  rw [weightSum,← List.sum_toFinset _ (List.nodup_finRange r),List.toFinset_finRange]
  simp

/-- Linearization of a signed word. The error for inverses is charged
once for each occurrence, with its own generator length. -/
theorem signed_sum (C : Chart L) (g : Fin r → G) (sm : ∀ j, C.d (g j) ≤ δ)
    (tiny : δ ≤ 1/1000000) (w : Word r) (i : C.I) :
    |weightSum (fun x => C.v x i) (w.map (L.readLetter g)) -
      ∑ j, balance w j * C.v (g j) i| ≤ 4*δ * weightSum C.d (w.map (L.readLetter g)) := by
  induction w with
  | nil => simp [balance]
  | cons a w ih =>
    have update (j : Fin r) :
        balance (a::w) j = (if a.1 = j then signed a else 0) + balance w j := weightSum_cons _ _ _
    simp only [List.map_cons,weightSum_cons,update,add_mul,sum_add_distrib,ite_mul,zero_mul,
      sum_ite_eq,mem_univ,ite_true,C.read_cost]
    rw [add_sub_add_comm,mul_add]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ ih
    have d := C.nn (g a.1)
    have h := sm a.1
    unfold readLetter signed
    split
    · simp; exact mul_nonneg (by linarith) d
    rw [neg_one_mul,sub_neg_eq_add]
    apply (C.inv_error _ (by linarith) i).trans
    nlinarith [mul_le_mul_of_nonneg_right h d]

theorem linearize (C : Chart L) (g : Fin r → G) (sm : ∀ j, C.d (g j) ≤ δ)
    (tiny : δ ≤ 1/1000000) (w : Word r) {B : ℝ}
    (small : weightSum C.d (w.map (L.readLetter g)) ≤ 1)
    (cost : weightSum C.d (w.map (L.readLetter g)) ≤ B) (pd : 0 ≤ δ) (i : C.I) :
    |C.v (L.val (w.map (L.readLetter g))) i - ∑ j, balance w j * C.v (g j) i| ≤
      B^2 + 4*δ*B := by
  have t := C.estimate _ small i
  have e := C.signed_sum g sm tiny w i
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add t e).trans
  exact add_le_add (by nlinarith [pow_le_pow_left₀ (weightSum_nn C.nn _) cost 2])
    (mul_le_mul_of_nonneg_left cost (by positivity))

namespace Tower
variable {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

theorem close_cost (b : Budget r D δ) {η t : ℝ}
    (ht : 0 ≤ t) (h : t ≤ growth r * (η + δ*t))
    (le : η ≤ 2*((2*growth r*((r:ℝ)+1)*δ)^2 + 4*δ*(2*growth r*((r:ℝ)+1)*δ))) :
    t ≤ δ := by
  have g := growth_pos r
  have p := b.pos
  have u := mul_le_mul_of_nonneg_right (growth_one r) (by positivity : 0 ≤ (r:ℝ)+1)
  have a : 1 ≤ growth r * ((r:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have z := mul_le_mul_of_nonneg_left a
    (by positivity : 0 ≤ (growth r)^2*((r:ℝ)+1)*δ^2)
  linarith only [h,mul_le_mul_of_nonneg_left le g.le,
    mul_le_mul_of_nonneg_right b.tiny ht,mul_le_mul_of_nonneg_right b.slack p.le,z,p]

theorem ordered_bound (T : Tower δ C g m S) (b : Budget r D δ)
    {w : Word r} (fit : Fits (sides δ m) w) {n : Fin r → ℤ}
    (en : expCost m n ≤ growth r * (2*(r*δ)))
    (eq : L.val (L.sequence g n) = L.val (w.map (L.readLetter g))) (i : Fin r) :
    |(n i:ℝ)| ≤ 2 * sides δ m i := by
  let a := fun j => balance (ordered n) j - balance w j
  let B := 2*growth r*((r:ℝ)+1)*δ
  have pd := b.pos
  have gp := growth_pos r
  have sm (j) := (T.gen j).trans (T.le j)
  have v := C.fits_cost fit T.side_cost
  have u := (C.sequence_cost T.gen n).trans en
  have dn : weightSum C.d (L.sequence g n) ≤ B := by unfold B; linarith only [u,mul_pos gp pd]
  have dw : weightSum C.d (w.map (L.readLetter g)) ≤ B := by
    apply v.trans
    unfold B
    linarith only [mul_le_mul_of_nonneg_right (growth_one r)
      (by positivity : 0 ≤ (r:ℝ)*δ),mul_pos gp pd,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) pd.le]
  have bd (j : C.I) : |∑ k, a k * C.v (g k) j| ≤ 2*(B^2+4*δ*B) := by
    have x := C.linearize g sm b.small (ordered n) (by
      change weightSum C.d (L.sequence g n) ≤ _
      linarith only [u,b.boxes]) dn pd.le j
    have y := C.linearize g sm b.small w (v.trans (b.cost.trans (by norm_num))) dw pd.le j
    unfold sequence at eq
    rw [eq] at x
    simp only [a,sub_mul,sum_sub_distrib]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp x,abs_le.mp y]
  have q := T.linear_bound pd.le a (by positivity) bd
  have le : linearCost m a ≤ δ := close_cost b
    (sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (T.pos j).le) q le_rfl
  have ei : |a i| * m i ≤ δ := (single_le_sum (f := fun j => |a j| * m j)
    (fun j _ => mul_nonneg (abs_nonneg _) (T.pos j).le) (mem_univ i)).trans le
  have ea : |a i| ≤ sides δ m i := (le_div_iff₀ (T.pos i)).mpr ei
  unfold a at ea
  rw [balance_ordered] at ea
  have e := abs_sub_le (n i:ℝ) (balance w i) 0
  simp only [sub_zero] at e
  linarith only [e,ea,(balance_le w i).trans (fit i)]

end Tower
end BGT.Local.Chart
end

/- Nilpotence -/
noncomputable section
namespace BGT.Local
open Classical
variable {G : Type} {L : Local G} {r : ℕ}

inductive Term (L : Local G) (g : Fin r → G) : ℕ → G → Prop
  | unit : Term L g 1 L.e
  | gen (a : Letter r) : Term L g 1 (L.readLetter g a)
  | node {i j : ℕ} {x y : G} : Term L g i x → Term L g j y →
      Term L g (i+j) (L.comm x y)

theorem Term.pos {g : Fin r → G} {i x} (p : Term L g i x) : 0 < i := by
  induction p <;> omega

theorem Tree.bound {w : Word r} {n : ℕ} (p : Tree n w) : 0 < n ∧ w.length ≤ 4^n := by
  induction p with
  | leaf => exact ⟨by decide,by simp⟩
  | @node i j v w a b ih kh =>
    refine ⟨by omega,?_⟩
    simp only [Local.bracket,reverseSigns,List.length_append,List.length_map,List.length_reverse,pow_add]
    have x : 4 ≤ 4^i := le_self_pow₀ (by decide) ih.1.ne'
    have y : 4 ≤ 4^j := le_self_pow₀ (by decide) kh.1.ne'
    nlinarith [ih.2,kh.2]

namespace Chart
variable {C : Chart L} {δ : ℝ} {g : Fin r → G}

theorem eval_term (C : Chart L) {w : Word r} {n : ℕ}
    (p : Tree n w) (le : weightSum C.d (w.map (L.readLetter g)) ≤ 1/10) :
    Term L g n (L.val (w.map (L.readLetter g))) := by
  induction p with
  | leaf a =>
    rw [List.map_singleton,show L.val [L.readLetter g a] = L.readLetter g a from
      L.total_eq (L.right _)]
    exact .gen a
  | @node i j v w a b ih kh =>
    simp only [Local.bracket,List.map_append,weightSum_append,C.reverse_cost] at le
    have u := weightSum_nn C.nn (v.map (L.readLetter g))
    have z := weightSum_nn C.nn (w.map (L.readLetter g))
    rw [C.bracket_eval g v w (by linarith)]
    exact .node (ih (by linarith)) (kh (by linarith))

theorem term_small (C : Chart L) (small : ∀ i, C.d (g i) ≤ 1/1000000)
    {i : ℕ} {x : G} (t : Term L g i x) : C.d x ≤ 1/1000000 := by
  induction t with
  | unit => rw [C.unit]; norm_num
  | gen a => rw [C.read_cost]; exact small _
  | @node i j x y _ _ p q =>
    exact (C.comm_spec (x := x) (y := y) (by linarith)).2.trans
      ((mul_le_mul p q (C.nn _) (by norm_num)).trans (by norm_num))

theorem term_inv (C : Chart L) (small : ∀ i, C.d (g i) ≤ 1/1000000)
    {i : ℕ} {x : G} (p : Term L g i x) : Term L g i (L.inv x) := by
  cases p with
  | unit =>
    rw [inverse_of_left (L.left L.e)]
    exact .unit
  | gen a =>
    have e : L.inv (L.readLetter g a) = L.readLetter g (a.1,!a.2) := by
      cases a with
      | mk i b => cases b <;> simp [readLetter,inv_inv]
    rw [e]
    exact .gen _
  | node a b =>
    rw [C.comm_inv (by linarith [C.term_small small a,C.term_small small b]),add_comm]
    exact .node b a

namespace Direction
variable (U : C.Direction)

theorem term_pi {f : Fin r → U.Q} (small : ∀ i, C.d (U.liftGen f i) ≤ 1/1000000)
    (small' : ∀ i, U.nextChart.d (f i) ≤ 1/1000000)
    {i : ℕ} {x : G} (p : Term L (U.liftGen f) i x) : Term U.quotient f i (U.pi x) := by
  induction p with
  | unit => exact .unit
  | gen a =>
    obtain ⟨i,s⟩ := a
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [U.pi_read_last]; exact .unit
    rw [U.pi_read_cast]
    exact .gen _
  | @node i j x y a b ih kh =>
    have sx := C.term_small small a
    have sy := C.term_small small b
    have sz := C.term_small small (Term.node a b)
    have m := U.quotient_comm sx sy sz (C.comm_spec (by linarith)).1
    have n := (U.nextChart.comm_spec (x := U.pi x) (y := U.pi y)
      (by linarith [U.nextChart.term_small small' ih,U.nextChart.term_small small' kh])).1
    rw [U.cancel.1 _ trivial _ trivial _ trivial _ trivial m n]
    exact .node ih kh

theorem kernel_central {x y : G} (hx : C.d x ≤ 1/1000000) (hy : C.d y ≤ 1/1000000)
    (e : U.pi y = U.quotient.e) : L.Commutes x y := by
  obtain ⟨k,b,p⟩ := U.kernel_lift (x := L.e) (y := y) (by rw [C.unit]; norm_num)
    (by linarith) e.symm
  rw [L.total_eq (L.left _)] at p
  rw [C.unit] at b
  rw [← p]
  exact (U.power_central (by linarith) (by linarith)).symm

end Direction

/-- The inner Hall–Witt induction. At a composite left input the
other two factors reduce to its two proper subtrees. -/
theorem commute_induction (C : Chart L) (small : ∀ i, C.d (g i) ≤ 1/1000000)
    {n : ℕ} (base : ∀ {x y}, Term L g 1 x → Term L g n y → L.Commutes x y)
    {i : ℕ} {x : G} (p : Term L g i x) {j : ℕ} {y : G} (q : Term L g j y)
    (e : i+j = n+1) : L.Commutes x y := by
  induction p generalizing j y with
  | unit =>
    rw [show j = n by omega] at q
    exact base .unit q
  | gen a =>
    rw [show j = n by omega] at q
    exact base (.gen a) q
  | @node i k a b u v ih kh =>
    have ia := C.term_inv small u
    have ib := C.term_inv small v
    have iy := C.term_inv small q
    have l := ih (Term.node ib iy) (by omega)
    have r := kh (Term.node q ia) (by omega)
    have right : L.Commutes (L.comm y (L.inv a)) (L.inv b) := by
      let z := L.comm y (L.inv a)
      have sb := C.term_small small v
      have sz : C.d z ≤ 1/1000000 := C.term_small small (Term.node q ia)
      change L.total b z = L.total z b at r
      change L.total z (L.inv b) = L.total (L.inv b) z
      have t : L.total (L.inv b) (L.total z b) = z := by
        rw [← r,C.left_undo (by linarith)]
      calc
        _ = L.total (L.total (L.inv b) (L.total z b)) (L.inv b) := by rw [t]
        _ = _ := by
          have d := C.total_le (x := z) (y := b) (by linarith)
          rw [C.assoc (by rw [C.inv]; linarith),C.assoc (by rw [C.inv]; linarith),
            L.total_eq (L.rightInv _),L.total_eq (L.right _)]
    have d := C.hall_witt (C.term_small small u) (C.term_small small ib) (C.term_small small q)
      (Eq.symm l) right
    rwa [inv_inv] at d

namespace Tower
variable {m : Fin r → ℝ} {S : ℕ → G → Prop}

theorem nil_term (T : Tower δ C g m S) (cut : δ ≤ 1/1000000)
    {x : G} {i : ℕ} (p : Term L g i x) (e : i = r+1) : x = L.e := by
  induction T generalizing i with
  | stop =>
    cases p with
    | unit => rfl
    | gen a => exact Fin.elim0 a.1
    | node a b => have := a.pos; have := b.pos; omega
  | @step G L C U small r f m S prev ih =>
    have sg := Tower.step U small prev
    have sz (a) := (sg.gen a).trans ((sg.le a).trans cut)
    have sz' (a) := (prev.gen a).trans ((prev.le a).trans cut)
    have base {x y} (a : Term L (U.liftGen f) 1 x) (b : Term L (U.liftGen f) (r+1) y) :
        L.Commutes x y :=
      U.kernel_central (C.term_small sz a) (C.term_small sz b) (ih (U.term_pi sz sz' b) rfl)
    cases p with
    | unit => rfl
    | gen => omega
    | node a b =>
      exact (C.comm_one (by linarith [C.term_small sz a,C.term_small sz b])).mpr
        (C.commute_induction sz base a b e)

theorem nilpotent (T : Tower δ C g m S) (hd : 0 ≤ δ) (cut : δ ≤ 1/1000000)
    (budget : (4:ℝ)^(r+1)*δ ≤ 1/10) (w : Word r) (tree : Tree (r+1) w) :
    L.Product (w.map (L.readLetter g)) L.e := by
  have small (i) := (T.gen i).trans (T.le i)
  have le := (C.word_length_bound g small w).trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast tree.bound.2 :
      (w.length:ℝ) ≤ 4^(r+1)) hd).trans budget)
  have e := T.nil_term cut (C.eval_term tree le) rfl
  exact e ▸ C.product _ (le.trans (by norm_num))

end Tower
end Chart
end BGT.Local
end

/- Volume -/
noncomputable section
namespace BGT.Local.Chart
open Classical Finset
variable {G : Type} {L : Local G} {C : Chart L} {r D P : ℕ} {δ : ℝ}

/-- Integer vectors in a Cartesian product of closed symmetric intervals. -/
abbrev Points (f : Fin r → ℕ) :=
  (i : Fin r) → ↥(Icc (-(f i:ℤ)) (f i:ℤ))

def raw {f : Fin r → ℕ} (p : Points f) : Fin r → ℤ := fun i => (p i).val

theorem raw_injective (f : Fin r → ℕ) : Function.Injective (raw (f := f)) := by
  intro p q eq
  funext i
  exact Subtype.ext (congrFun eq i)

theorem raw_le {f : Fin r → ℕ} (p : Points f) (i : Fin r) :
    |(raw p i:ℝ)| ≤ (f i:ℝ) := by
  apply abs_le.mpr
  unfold raw
  exact_mod_cast mem_Icc.mp (p i).property

theorem raw_exists {f : Fin r → ℕ} {n : Fin r → ℤ} (h : ∀ i, |(n i:ℝ)| ≤ (f i:ℝ)) :
    ∃ p : Points f, raw p = n := by
  exact ⟨fun i => ⟨n i,mem_Icc.mpr (by exact_mod_cast abs_le.mp (h i))⟩,rfl⟩

theorem points_card (f : Fin r → ℕ) : Fintype.card (Points f) = ∏ i, (2 * f i + 1) := by
  unfold Points
  rw [Fintype.card_pi]
  apply prod_congr rfl
  intro i _
  rw [Fintype.card_coe,Int.card_Icc]
  omega

theorem volume_eq (N : Fin r → ℝ) : volume N = ∏ i, (2 * ⌊N i⌋₊ + 1) := by
  rw [volume,← List.prod_toFinset _ (List.nodup_finRange r),List.toFinset_finRange]

theorem points_upper (N : Fin r → ℝ) (hr : r ≤ D) :
    Fintype.card (Points (fun i => factor D * ⌊N i⌋₊)) ≤ factor D ^ D * volume N := by
  rw [points_card,volume_eq]
  calc
    _ ≤ ∏ i, (factor D * (2 * ⌊N i⌋₊ + 1)) := by
      apply prod_le_prod
      · intros; exact Nat.zero_le _
      intro i _
      have h := factor_one D
      rw [mul_add,mul_one,mul_left_comm (factor D)]
      exact Nat.add_le_add_left h _
    _ = factor D ^ r * ∏ i, (2 * ⌊N i⌋₊ + 1) := by simp [prod_mul_distrib]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (factor_one D) hr)

theorem rounded_side {a : ℝ} (le : 1 ≤ a) : a ≤ 2*(⌊a⌋₊ : ℝ) := by
  have b : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by simpa)
  have w : 1 ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast b
  linarith [Nat.lt_floor_add_one a]

theorem scale_bound {a : ℝ} (le : 1 ≤ a) (D : ℕ) :
    2 * a ≤ ((factor D * ⌊a⌋₊ : ℕ) : ℝ) := by
  unfold factor
  push_cast
  linarith [rounded_side le]

namespace Tower
variable {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}
variable (T : Tower δ C g m S)
include T

theorem volume_lower (b : Budget r D δ) :
    volume (sides δ m) ≤ (C.progression g (sides δ m)).card := by
  let f := fun i => ⌊sides δ m i⌋₊
  let B := C.progression g (sides δ m)
  have le (p : Points f) (i) := (raw_le p i).trans (Nat.floor_le (T.side_pos i).le)
  have small (p : Points f) := T.exponent_bound b (n := raw p) (le p)
  let eval : Points f → ↥B := fun p => ⟨L.val (L.sequence g (raw p)),
    mem_progression.mpr ⟨_,ordered_fits.mpr (le p),T.realization (small p)⟩⟩
  have inj : Function.Injective eval := by
    intro x y e
    exact raw_injective f (T.proper _ _ (small x) (small y) (congrArg Subtype.val e))
  simpa only [points_card,Fintype.card_coe,volume_eq] using Fintype.card_le_of_injective eval inj

/-- Even an unordered word admits coordinates in a uniformly enlarged box. -/
theorem coordinates (b : Budget r D δ) {z : G} (hz : z ∈ C.progression g (sides δ m)) :
    ∃ p : Points (fun i => factor D * ⌊sides δ m i⌋₊), L.val (L.sequence g (raw p)) = z := by
  obtain ⟨w,fit,prod⟩ := mem_progression.mp hz
  let v := w.map (L.readLetter g)
  have sw : weightSum C.d v ≤ r*δ := C.fits_cost fit T.side_cost
  have up := (mul_le_mul_of_nonneg_left sw (growth_pos r).le).trans b.boxes
  have mem : S 0 (L.val v) := by
    refine T.word v ?_ (up.trans (by norm_num))
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact T.signed a
  have d := C.short v (sw.trans (b.cost.trans (by norm_num)))
  have l := mul_le_mul_of_nonneg_left d (growth_pos r).le
  obtain ⟨n,cost,_,eq⟩ := T.expand 0 _ mem (by linarith only [l,up])
  have bound (i : Fin r) : |(n i:ℝ)| ≤ ((factor D * ⌊sides δ m i⌋₊ : ℕ) : ℝ) := by
    apply le_trans _ (scale_bound (T.side_one i) D)
    apply T.ordered_bound b fit (n := n) _ eq i
    exact cost.trans (mul_le_mul_of_nonneg_left
      (d.trans (mul_le_mul_of_nonneg_left sw (by norm_num))) (growth_pos r).le)
  obtain ⟨p,hp⟩ := raw_exists (f := fun i => factor D * ⌊sides δ m i⌋₊) bound
  exact ⟨p,by rw [hp,eq]; exact Paths.product_val prod⟩

theorem volume_upper (b : Budget r D δ) :
    (C.progression g (sides δ m)).card ≤ factor D ^ D * volume (sides δ m) := by
  let f := fun i => factor D * ⌊sides δ m i⌋₊
  let eval : Points f → G := fun p => L.val (L.sequence g (raw p))
  have sub : C.progression g (sides δ m) ⊆ univ.image eval := by
    intro x hx
    obtain ⟨p,e⟩ := T.coordinates b hx
    exact mem_image.mpr ⟨p,mem_univ _,e⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_univ]
  exact points_upper _ b.rank

theorem normal (b : Budget r D δ) :
    L.Normal (C.progression g (sides δ m)) r r (normalC D) := by
  refine ⟨normalC_one D,g,sides δ m,T.side_pos,T.main_box b,
    T.nilpotent b.pos.le b.small b.tree,T.triangular b,T.proper_box b,?_,?_⟩
  · exact (Nat.cast_le.mpr (T.volume_lower b)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (normalC_one D))
  unfold normalC
  exact_mod_cast T.volume_upper b

end Tower

theorem normal_exists (hp : 0 < P) (pack : C.Packing D P) :
    ∃ r ≤ D, ∃ B : Finset G, L.Normal B r r (normalC D) ∧
      ∀ x, C.d x ≤ cutoff D P / growth D → x ∈ B := by
  obtain ⟨r,h,g,m,S,T⟩ := Tower.construct hp pack (show cutoff D P ≤ limit D P from min_le_left _ _)
  have b := cutoff_budget P h
  exact ⟨r,h,_,T.normal b,fun _ => T.contains_ball b⟩

theorem normal_linear {E : ℕ} (p : P ≤ 2^E) (pack : C.Packing E P) :
    ∃ r ≤ 2*E, ∃ B : Finset G, L.Normal B r r (normalC (2*E)) ∧
      ∀ x, C.d x ≤ linearRadius (2*E) / growth (2*E) → x ∈ B := by
  obtain ⟨r,h,g,m,S,T⟩ := Tower.construct_linear p pack
  have b := radius_budget h (linearRadius_pos _) le_rfl
  exact ⟨r,h,_,T.normal b,fun _ => T.contains_ball b⟩

end BGT.Local.Chart
end

/- Explicit -/
/-! Explicit bounds for Theorem 1.1. Stacking full strings bounds the
number of directions by 2E. Getting down to the inner ball then takes
only linearly many halvings, each costing at most E bits. -/

noncomputable section

namespace BGT

open Classical Local Local.Paths Local.Chart

namespace Local.Chart

theorem total_exponent {k b E : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (le : E ≤ bits k b) :
    6*k + E*(halvings (2*E) + 1) ≤ 512 * (bits k b)^2 := by
  have p : 0 < k := by omega
  have u : k ≤ bits k b := by
    apply (le_self_pow₀ (show 1 ≤ k by omega) (by decide : 40 ≠ 0)).trans
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 768*2^99)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hb _))
  calc
    _ ≤ 6*bits k b + bits k b*(halvings (2*bits k b)+1) := by unfold halvings; gcongr
    _ ≤ _ := by unfold halvings; nlinarith

theorem reduced_bounds {k : ℕ} (hk : 2 ≤ k) :
    let m := bits k (max 1 (k-2))
    4*m ≤ k^154 ∧ 512*m^2 ≤ k^309 := by
  by_cases sm : k < 32
  · have all : ∀ i : Fin 32, 2 ≤ i.val →
        4*bits i.val (max 1 (i.val-2)) ≤ i.val^154 ∧
        512*(bits i.val (max 1 (i.val-2)))^2 ≤ i.val^309 := by decide +kernel
    exact all ⟨k,sm⟩ hk
  have p : 0 < k := by omega
  have r : 4*768*2^99 ≤ k^23 :=
    (by decide : 4*768*2^99 ≤ 32^23).trans (Nat.pow_le_pow_left (by omega) _)
  have bd : 4*bits k (max 1 (k-2)) ≤ k^152 := by
    unfold bits
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ r)
      (Nat.pow_le_pow_left (by omega : max 1 (k-2) ≤ k) 89)).trans_eq (by ring)
  refine ⟨bd.trans (Nat.pow_le_pow_right p (by decide)),?_⟩
  calc
    _ = 32*(4*bits k (max 1 (k-2)))^2 := by ring
    _ ≤ k*(k^152)^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left bd _)
    _ = k^305 := by ring
    _ ≤ _ := Nat.pow_le_pow_right p (by decide)

theorem normal_exponent {k E : ℕ} (hk : 2 ≤ k) (le : E ≤ bits k (max 1 (k-2))) :
    normalC (2*E) ≤ (2:ℝ)^(k^154) := by
  rw [normalC_eq,← mul_assoc]
  exact two_pow_mono ((Nat.mul_le_mul_left 4 le).trans (reduced_bounds hk).1)

theorem costs {E P F : ℕ} (hp : P ≤ 2^E) (hf : F ≤ P) :
    F * P^(halvings (2*E)) ≤ 2^(E*(halvings (2*E)+1)) := by
  rw [pow_mul,pow_succ']
  exact Nat.mul_le_mul (hf.trans hp) (Nat.pow_le_pow_left hp _)

end Local.Chart

namespace Local.Paths

theorem density_le_packing (K : Budget) : densityCount K (1/1000) ≤ packingCount K :=
  Nat.le_mul_of_pos_left _ (H_pos K)

theorem Regular.explicit_preimage {G : Type} {L : Local G} {K : Budget} {A : Finset G}
    (h : L.Covered K A) (R : Regular L A K)
    {r j p : ℕ} {c a : ℝ} (pos : 0 < a) (le : a ≤ 1) {B : Finset R.Class}
    (norm : (R.quotient h).Normal B r r c)
    (ball : ∀ q, (R.chart h).d q ≤ a → q ∈ B)
    (pack : (R.chart h).HalfPacking p) (scale : (1/1000:ℝ)/2^j ≤ a) :
    ∃ P : Finset G, P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
      A.card ≤ densityCount K (1/1000) * p^j * P.card ∧ CosetNormal L P r r c := by
  let P := (R.inner_finite h 1).toFinset.filter (fun x => R.pi h x ∈ B)
  have mem (x : G) : x ∈ P ↔ x ∈ R.inner 1 ∧ R.pi h x ∈ B := by
    simp only [P,Finset.mem_filter,Set.Finite.mem_toFinset]
  have sub : R.inner (a/10) ⊆ P := by
    intro x hx
    have q := (R.mem_ballFin h).mpr hx
    exact (mem x).mpr ⟨R.ball_window h le q,ball _ (R.ball_size_le h le q)⟩
  exact ⟨P,⟨L.e,sub (R.unit h (by positivity))⟩,
    fun x hx => ((mem x).mp hx).1.1.1,R.covered_density h pack j scale sub,
    R.Class,R.quotientData h,B,norm,mem⟩

end Local.Paths

/-- Theorem 1.1 with the explicit rank, step, size and normality bounds. -/
theorem theorem11Ultra : BGT.Theorem11Ultra := by
  intro K hK k G L A h
  have h := h.controlled
  let p := packingCount (reduced K)
  let E := Nat.clog 2 p
  let a := linearRadius (2*E) / growth (2*E)
  have pos : 0 < a := div_pos (linearRadius_pos _) (growth_pos _)
  have le : a ≤ 1 := (div_le_self (linearRadius_pos (2*E)).le (growth_one _)).trans
    ((linearRadius_small _).trans (by norm_num))
  have hp : p ≤ 2^E := Nat.le_pow_clog (by decide) p
  obtain ⟨R⟩ := regular_exists hK h
  have half := R.packing h hK
  obtain ⟨r,hr,B,norm,ball⟩ :=
    normal_linear hp ((R.chart h).dyadic_clog half)
  obtain ⟨P,ne,sub,size,coset⟩ :=
    R.explicit_preimage h pos le norm ball half (scale_reached (2*E))
  have hk : 2 ≤ k := le_max_left _ _
  have rank : E ≤ bits k (max 1 (k-2)) := by
    have e := packing_exponent (reduced K)
    rw [reduced_rate] at e
    exact e
  have bound : r ≤ k^154 := by
    have a := (reduced_bounds hk).1
    omega
  have tot := (total_exponent hk (by omega) rank).trans (reduced_bounds hk).2
  have size_le := (costs hp (density_le_packing (reduced K))).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.le_add_left _ _).trans tot))
  refine ⟨P,r,r,normalC (2*E),ne,sub,?_,bound,bound,normal_exponent hk rank,coset⟩
  exact_mod_cast size.trans (Nat.mul_le_mul_right P.card size_le)

theorem theorem11Sharp : BGT.Theorem11Sharp := by
  intro K hK k G L A h
  obtain ⟨P,r,s,c,ne,sub,size,rank,step,normal,coset⟩ := theorem11Ultra K hK G L A h
  have hk : 1 ≤ k := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  have up : k^154 ≤ k^261 := by
    apply pow_le_pow_right₀ hk
    decide
  refine ⟨P,r,s,c,ne,sub,size.trans ?_,rank.trans up,step.trans up,normal.trans ?_,coset⟩
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply two_pow_mono
    apply pow_le_pow_right₀ hk
    decide
  apply two_pow_mono
  apply pow_le_pow_right₀ hk
  decide

/-- The published statement follows by enlarging the numerical bounds. -/
theorem theorem11 : BGT.Theorem11 := by
  intro K hK k G L A h
  obtain ⟨P,r,s,c,ne,sub,size,rank,step,normal,coset⟩ := theorem11Sharp K hK G L A h
  have hk : 1 ≤ k := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  have up : k^261 ≤ k^1300000 := by
    apply pow_le_pow_right₀ hk
    decide
  refine ⟨P,r,s,c,ne,sub,size.trans ?_,rank.trans up,step.trans up,normal.trans ?_,coset⟩
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply two_pow_mono
    apply pow_le_pow_right₀ hk
    decide
  apply two_pow_mono
  apply pow_le_pow_right₀ hk
  decide

end BGT
end

/- GlobalSeries -/
noncomputable section
namespace BGT.Global
open Classical Subgroup
variable {M G Q : Type} [Group M] [Group G] {r : ℕ}

theorem comm_mem {N : Subgroup M} [N.Normal] {x y : M} :
    x*y*x⁻¹*y⁻¹ ∈ N ↔ (QuotientGroup.mk' N) x * (QuotientGroup.mk' N) y =
      (QuotientGroup.mk' N) y * (QuotientGroup.mk' N) x := by
  rw [← QuotientGroup.eq_one_iff]
  change (QuotientGroup.mk' N) _ = 1 ↔ _
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one,mul_inv_eq_iff_eq_mul]

theorem central_step {g : Fin r → M} (gen : Subgroup.closure (Set.range g) = ⊤)
    {x : M} {n : ℕ} (comm : ∀ i, x*g i*x⁻¹*(g i)⁻¹ ∈ Subgroup.upperCentralSeries M n) :
    x ∈ Subgroup.upperCentralSeries M (n+1) := by
  let f := QuotientGroup.mk' (Subgroup.upperCentralSeries M n)
  have h : Subgroup.closure (Set.range g) ≤ (centralizer {f x}).comap f := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact mem_centralizer_singleton_iff.mpr (comm_mem.mp (comm i)).symm
  rw [gen] at h
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro y
  exact comm_mem.mpr (mem_centralizer_singleton_iff.mp (mem_comap.mp (h (mem_top y)))).symm

namespace Window
variable {D : (total G).QuotientData Q} {U : Subgroup G} {f : U →* M}
variable {g : Fin r → M} {u : Fin r → Q} {N : Fin r → ℝ} {C : ℝ}

theorem eval_mem (H : Subgroup M) (w : Local.Word r)
    (h : ∀ a ∈ w, g a.1 ∈ H) : eval g w ∈ H := by
  apply H.list_prod_mem
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  unfold signed
  split
  · exact h a ha
  exact H.inv_mem (h a ha)

theorem tail_comm (sub : kernel D ≤ U) (kill : (kernel D).subgroupOf U ≤ f.ker)
    (lift : ∀ i, Represents D f (u i) (g i)) (tri : D.quotient.Triangular u N C)
    (i j : Fin r) (lt : i < j) (H : Subgroup M) (tail : ∀ k, j < k → g k ∈ H) :
    g i * g j * (g i)⁻¹ * (g j)⁻¹ ∈ H := by
  obtain ⟨T,box,z,hz,p⟩ := tri i j lt false false
  obtain ⟨w,fit,b⟩ := (box.2 z).mp hz
  have eq := same D f sub kill (word D f sub kill lift _ p) (word D f sub kill lift w b)
  have h : eval g w ∈ H := by
    apply eval_mem
    intro a ha
    apply tail
    by_contra ng
    have d := fit a.1
    simp only [if_neg ng] at d
    have m : a ∈ w.filter (fun t => t.1 == a.1) := List.mem_filter.mpr ⟨ha,by simp⟩
    exact not_lt_of_ge d (Nat.cast_pos.mpr (List.length_pos_of_mem m))
  rw [← eq] at h
  simpa [eval,signed,Local.bracket,Local.reverseSigns,mul_assoc] using h

/-- Each final segment lies in the corresponding term of the upper central series. -/
theorem series (sub : kernel D ≤ U) (kill : (kernel D).subgroupOf U ≤ f.ker)
    (lift : ∀ i, Represents D f (u i) (g i)) (tri : D.quotient.Triangular u N C)
    (gen : Subgroup.closure (Set.range g) = ⊤) : Subgroup.upperCentralSeries M r = ⊤ := by
  have inc (n : ℕ) (i : Fin r) (le : r ≤ i.val+n) : g i ∈ Subgroup.upperCentralSeries M n := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      apply central_step gen
      intro j
      rcases lt_trichotomy i j with lt | eq | gt
      · exact tail_comm sub kill lift tri i j lt _ (fun k hk => ih k (by omega))
      · subst j; simp
      exact comm_mem.mpr (comm_mem.mp
        (tail_comm sub kill lift tri j i gt _ (fun k hk => ih k (by omega)))).symm
  apply top_unique
  rw [← gen]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact inc r i (by omega)

theorem quotient_generated {P : Finset G} {B : Set Q} (eq : Subgroup.closure (P:Set G) = U)
    (mem : ∀ x, x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ B) (box : D.quotient.Box u N B)
    (sub : kernel D ≤ U) (kill : (kernel D).subgroupOf U ≤ f.ker)
    (lift : ∀ i, Represents D f (u i) (g i)) (onto : Function.Surjective f) :
    Subgroup.closure (Set.range g) = ⊤ := by
  let H := Subgroup.closure (Set.range g)
  have all : U ≤ (H.comap f).map U.subtype := by
    apply le_trans eq.ge
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨wx,bx⟩ := (mem x).mp hx
    obtain ⟨w,_,prod⟩ := (box.2 _).mp bx
    obtain ⟨b,e⟩ := transfer D f sub kill (word D f sub kill lift w prod) wx rfl
    refine ⟨⟨x,b⟩,mem_comap.mpr ?_,rfl⟩
    rw [e]
    exact eval_mem H w (fun a _ => Subgroup.subset_closure ⟨a.1,rfl⟩)
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := onto x
  obtain ⟨z,hz,ez⟩ := all y.property
  have e : z = y := Subtype.ext ez
  exact e ▸ mem_comap.mp hz

theorem generators {P : Finset G} {B : Set Q} (eq : Subgroup.closure (P:Set G) = U)
    (mem : ∀ x, x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ B) (box : D.quotient.Box u N B)
    (wide : ∀ i, 1 ≤ N i) (f : U →* M) :
    ∃ g : Fin r → M, ∀ i, Represents D f (u i) (g i) := by
  have rep (i : Fin r) : ∃ y : U, y.val ∈ D.W ∧ D.π y.val = u i := by
    have fit : Local.Fits N [(i,true)] := by
      intro k
      exact (Nat.cast_le.mpr (List.length_filter_le _ _)).trans (by simpa using wide k)
    obtain ⟨z,p⟩ := box.1 _ fit
    have bz := (box.2 z).mpr ⟨_,fit,p⟩
    have ez : z = u i := p.single _
    obtain ⟨x,hx,ex⟩ := D.onto z
    have h : x ∈ P := (mem x).mpr ⟨hx,ex.symm ▸ bz⟩
    exact ⟨⟨x,eq.le (Subgroup.subset_closure h)⟩,hx,ex.trans ez⟩
  choose v hv ev using rep
  exact ⟨fun i => f (v i),fun i => ⟨v i,hv i,ev i,rfl⟩⟩

theorem structure_of_box {P : Finset G} {B : Set Q} (eq : Subgroup.closure (P:Set G) = U)
    (mem : ∀ x, x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ B) (box : D.quotient.Box u N B)
    (wide : ∀ i, 1 ≤ N i) (tri : D.quotient.Triangular u N C) :
    ∃ (I : Subgroup U) (_ : I.Normal), Finite I ∧ (I.map U.subtype : Set G) ⊆ P ∧
      Subgroup.upperCentralSeries (U ⧸ I) r = ⊤ ∧
      ∃ g : Fin r → (U ⧸ I), Subgroup.closure (Set.range g) = ⊤ := by
  have fit : Local.Fits N [] := fun i => by simpa using zero_le_one.trans (wide i)
  obtain ⟨z,p⟩ := box.1 _ fit
  have unit : D.quotient.e ∈ B := (p.nil _) ▸ (box.2 z).mpr ⟨_,fit,p⟩
  have sub : (kernel D : Set G) ⊆ P := fun x hx =>
    (mem x).mpr ⟨D.inW hx,by rw [kernel_pi D hx]; exact unit⟩
  have le : kernel D ≤ U := fun _ hx => eq.le (Subgroup.subset_closure (sub hx))
  let I := (kernel D).subgroupOf U
  have norm : U ≤ Subgroup.normalizer (kernel D) := by
    apply le_trans eq.ge
    exact (Subgroup.closure_le _).mpr (fun x hx => normalizes D ((mem x).mp hx).1)
  have : I.Normal := normal_subgroupOf_of_le_normalizer norm
  let f := QuotientGroup.mk' I
  have kill : (kernel D).subgroupOf U ≤ f.ker := (QuotientGroup.ker_mk' I).ge
  obtain ⟨g,lift⟩ := generators eq mem box wide f
  have gen := quotient_generated eq mem box le kill lift QuotientGroup.mk_surjective
  refine ⟨I,inferInstance,?_,?_,series le kill lift tri gen,g,gen⟩
  · exact Finite.of_injective (fun i : I => (⟨i.val.val,i.property⟩ : ↥D.H))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥D.H => z.val) h)))
  rintro _ ⟨x,hx,rfl⟩
  exact sub hx

end Window

/-- The kernel of conjugation on the finite subgroup has finite index.
Its intersection with the finite subgroup is central. -/
theorem virtually (I : Subgroup G) [I.Normal] [Finite I]
    (nil : Group.IsNilpotent (G ⧸ I)) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H := by
  let f : G →* MulAut I := MulAut.conjNormal
  let H := f.ker
  let q := (QuotientGroup.mk' I).comp H.subtype
  refine ⟨H,Subgroup.finiteIndex_ker f,Subgroup.isNilpotent_of_ker_le_center q ?_⟩
  intro x hx
  have b : x.val ∈ I := (QuotientGroup.eq_one_iff _).mp hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  have e : f y.val = 1 := y.property
  have c := MulAut.conjNormal_apply y.val (⟨x.val,b⟩ : I)
  change ((f y.val) (⟨x.val,b⟩ : I)).val = y.val * x.val * y.val⁻¹ at c
  rw [e] at c
  exact Subtype.ext (mul_inv_eq_iff_eq_mul.mp c.symm)

end BGT.Global
end

/- GlobalStatement -/
noncomputable section
namespace BGT
open scoped Pointwise
open Classical

/-- Corollary 1.2. A global approximate group meets boundedly many
left cosets of a virtually nilpotent subgroup with a finite normal
subgroup and a nilpotent quotient of bounded class and rank. -/
def Corollary12 : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, (1 : G) ∈ X ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧
        X ⊆ A ^ 3 ∧ (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (G₀ : Subgroup G) (I : Subgroup G₀) (_ : I.Normal),
        Finite I ∧
        (∃ H : Subgroup G₀, H.FiniteIndex ∧ Group.IsNilpotent H) ∧
        (I.map G₀.subtype : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
        (∃ T : Finset G, (T : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
          Subgroup.closure (T : Set G) = G₀) ∧
        (∃ _ : Group.IsNilpotent (G₀ ⧸ I),
          Group.nilpotencyClass (G₀ ⧸ I) ≤ k ^ 1300000) ∧
        (∃ U : Finset (G₀ ⧸ I), U.card ≤ k ^ 1300000 ∧
          Subgroup.closure (U : Set (G₀ ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := G₀))).card ≤ 2 ^ (k ^ 10000000)

def Corollary12Sharp : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, (1 : G) ∈ X ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧
        X ⊆ A ^ 3 ∧ (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (G₀ : Subgroup G) (I : Subgroup G₀) (_ : I.Normal),
        Finite I ∧
        (∃ H : Subgroup G₀, H.FiniteIndex ∧ Group.IsNilpotent H) ∧
        (I.map G₀.subtype : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
        (∃ T : Finset G, (T : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
          Subgroup.closure (T : Set G) = G₀) ∧
        (∃ _ : Group.IsNilpotent (G₀ ⧸ I),
          Group.nilpotencyClass (G₀ ⧸ I) ≤ k ^ 261) ∧
        (∃ U : Finset (G₀ ⧸ I), U.card ≤ k ^ 261 ∧
          Subgroup.closure (U : Set (G₀ ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := G₀))).card ≤ 2 ^ (k ^ 529)

/-- The same conclusion for a cover by arbitrary centres in the cube. -/
def CoveredStructure : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, X ⊆ A ^ 3 ∧ (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (G₀ : Subgroup G) (I : Subgroup G₀) (_ : I.Normal),
        Finite I ∧
        (∃ H : Subgroup G₀, H.FiniteIndex ∧ Group.IsNilpotent H) ∧
        (I.map G₀.subtype : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
        (∃ T : Finset G, (T : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
          Subgroup.closure (T : Set G) = G₀) ∧
        (∃ _ : Group.IsNilpotent (G₀ ⧸ I),
          Group.nilpotencyClass (G₀ ⧸ I) ≤ k ^ 261) ∧
        (∃ U : Finset (G₀ ⧸ I), U.card ≤ k ^ 261 ∧
          Subgroup.closure (U : Set (G₀ ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := G₀))).card ≤ 2 ^ (k ^ 529)

end BGT
end

/- SubgroupGlobal -/
noncomputable section

namespace BGT.Global
open scoped Pointwise
open Classical Local.Paths Local.Chart
variable {G : Type} [Group G] [DecidableEq G] {A X P : Finset G}

theorem growth_bound (cover : A^2 ⊆ X*A) (n : ℕ) :
    (A^(n+1)).card ≤ X.card^n * A.card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have sub : A^(n+1+1) ⊆ X*A^(n+1) := by
      rw [show n+1+1 = 2+n by omega,pow_add,pow_succ' A n,← mul_assoc]
      exact Finset.mul_subset_mul cover (Finset.Subset.refl _)
    apply (Finset.card_le_card sub).trans
    apply Finset.card_mul_le.trans
    rw [pow_succ' X.card n,mul_assoc]
    exact Nat.mul_le_mul_left _ ih

theorem cosets_times_progression (U : Subgroup G) (sub : P ⊆ A^4)
    (inside : (P:Set G) ⊆ U) :
    (A.image (QuotientGroup.mk (s := U))).card * P.card ≤ (A^5).card := by
  let T := A.image (QuotientGroup.mk (s := U))
  have reps (x : ↥T) : ∃ a ∈ A, (QuotientGroup.mk a : G ⧸ U) = x.val :=
    Finset.mem_image.mp x.property
  choose v hv eq using reps
  have into (x : ↥T × ↥P) : v x.1 * x.2.val ∈ A^5 := by
    rw [pow_succ' A 4]
    exact Finset.mem_mul.mpr ⟨_,hv _,_,sub x.2.property,rfl⟩
  let f : ↥T × ↥P → ↥(A^5) := fun x => ⟨_,into x⟩
  have inj : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,w⟩ h
    have e : v x * u.val = v y * w.val := congrArg Subtype.val h
    have q : x = y := by
      apply Subtype.ext
      rw [← eq,← eq,← QuotientGroup.mk_mul_of_mem (v x) (inside u.property),e,
        QuotientGroup.mk_mul_of_mem _ (inside w.property)]
    subst y
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem coset_bound {k F n m : ℕ} (growth : (A^5).card ≤ k^6 * A.card)
    (ne : P.Nonempty) (sub : P ⊆ A^4) (large : A.card ≤ F * P.card)
    (cost : F ≤ 2^n) (budget : 6*k+n ≤ m) :
    (A.image (QuotientGroup.mk (s := Subgroup.closure (P:Set G)))).card ≤ 2^m := by
  apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr ne)
  apply (cosets_times_progression _ sub Subgroup.subset_closure).trans
  apply growth.trans
  apply (Nat.mul_le_mul_left _ large).trans
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : k ≤ 2^k) 6) cost).trans
  rw [← pow_mul,← pow_add,mul_comm k 6]
  exact Nat.pow_le_pow_right (by decide) budget

end BGT.Global

namespace BGT

open Classical Global Local.Paths Local.Chart
open scoped Pointwise

/-- Only the growth profile is needed to extract the subgroup from the chart. -/
theorem structure_profile {K : Local.Budget} (hK : 1 ≤ K.base)
    {G : Type} [Group G] [DecidableEq G] {A : Finset G} (h : (total G).Covered K A)
    {rank costBound : ℕ}
    (rk : 2*bits (Local.param K) (Local.branch K) ≤ rank)
    (cb : 512*bits (Local.param K) (Local.branch K)^2 ≤ costBound) :
      ∃ (G₀ : Subgroup G) (I : Subgroup G₀) (_ : I.Normal),
        Finite I ∧
        (∃ H : Subgroup G₀, H.FiniteIndex ∧ Group.IsNilpotent H) ∧
        (I.map G₀.subtype : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
        (∃ T : Finset G, (T : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
          Subgroup.closure (T : Set G) = G₀) ∧
        (∃ _ : Group.IsNilpotent (G₀ ⧸ I),
          Group.nilpotencyClass (G₀ ⧸ I) ≤ rank) ∧
        (∃ U : Finset (G₀ ⧸ I), U.card ≤ rank ∧
          Subgroup.closure (U : Set (G₀ ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := G₀))).card ≤ 2 ^ costBound := by
  let k := Local.param K
  have hk := Local.param_two K
  have ga : (A^5).card ≤ k^6 * A.card := by
    obtain ⟨W,sub,limit⟩ := Local.growth h 4 (by decide)
    rw [power] at sub
    apply (Finset.card_le_card (show A^5 ⊆ W from sub)).trans
    have le : W.card ≤ k^3 * Local.branch K^3 * A.card := by
      change (W.card:ℝ) ≤ ((k^3 * Local.branch K^3:ℕ):ℝ) * A.card at limit
      exact_mod_cast limit
    apply le.trans
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Local.branch_le K) _)).trans_eq
      (pow_add k 3 3).symm
  let p := packingCount K
  let E := Nat.clog 2 p
  let a := linearRadius (2*E) / growth (2*E)
  have pos : 0 < a := div_pos (linearRadius_pos _) (growth_pos _)
  have le : a ≤ 1 := (div_le_self (linearRadius_pos (2*E)).le (growth_one _)).trans
    ((linearRadius_small _).trans (by norm_num))
  have hp : p ≤ 2^E := Nat.le_pow_clog (by decide) p
  obtain ⟨R⟩ := regular_exists hK h
  have half := R.packing h hK
  obtain ⟨r,hr,u,m,S,T⟩ := Tower.construct_linear hp ((R.chart h).dyadic_clog half)
  have budget := radius_budget hr (linearRadius_pos _) le_rfl
  let D := R.quotientData h
  let B := (R.chart h).progression u (sides (linearRadius (2*E)) m)
  let P := (R.inner_finite h 1).toFinset.filter (fun x => R.pi h x ∈ B)
  have mem (x : G) : x ∈ P ↔ x ∈ R.inner 1 ∧ R.pi h x ∈ B := by
    simp only [P,Finset.mem_filter,Set.Finite.mem_toFinset]
  have sub : R.inner (a/10) ⊆ P := by
    intro x hx
    have q := (R.mem_ballFin h).mpr hx
    exact (mem x).mpr ⟨R.ball_window h le q,T.contains_ball budget (R.ball_size_le h le q)⟩
  have ne : P.Nonempty := ⟨1,sub (R.unit h (by positivity))⟩
  have large := R.covered_density h half (halvings (2*E)) (scale_reached (2*E)) sub
  have inside : P ⊆ A^4 := by
    intro x hx
    have t := ((mem x).mp hx).1.1.1
    rwa [power] at t
  let U := Subgroup.closure (P:Set G)
  have dm (x : G) : x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ (B:Set R.Class) := mem x
  obtain ⟨I,hn,fin,sm,series,g,gen⟩ := Global.Window.structure_of_box
    (show Subgroup.closure (P:Set G) = U from rfl) dm (T.main_box budget) T.side_one (T.triangular budget)
  have : Group.IsNilpotent (U ⧸ I) := ⟨r,series⟩
  have limit := packing_exponent K
  have bound := hr.trans ((Nat.mul_le_mul_left _ limit).trans rk)
  have cost := costs hp (density_le_packing K)
  refine ⟨U,I,hn,fin,virtually I inferInstance,fun _ hx => inside (sm hx),⟨P,inside,rfl⟩,
    ⟨inferInstance,(Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp series).trans bound⟩,
    ⟨Finset.univ.image g,?_,?_⟩,coset_bound ga ne inside large cost
      ((total_exponent hk (Local.branch_pos K) limit).trans cb)⟩
  · exact Finset.card_image_le.trans (by simpa using bound)
  simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using gen

theorem covered_structure : CoveredStructure := by
  intro K hK k G inst dec A one inv cover
  obtain ⟨X,s,cx,cov⟩ := cover
  have h : (total G).Covered K A := by
    refine ⟨⟨one,inv⟩,fun w _ => ⟨_,product w⟩,.inl ⟨Local.branch_real K,X,?_,cx,?_⟩⟩
    · rw [power]; exact s
    rw [sq] at cov
    intro x hx
    exact Finset.mem_mul.mp (cov (Finset.mem_mul.mpr hx))
  have hk : 2 ≤ k := le_max_left _ _
  have bound : bits (Local.param K) (Local.branch K) ≤ k^260 := by
    rw [Local.branch_real]
    have a : 768*2^99 ≤ k^131 := (by decide : 768*2^99 ≤ 2^131).trans (Nat.pow_le_pow_left hk _)
    change 768*2^99*k^40*k^89 ≤ k^260
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a)).trans_eq (by ring)
  apply structure_profile hK h
  · exact (Nat.mul_le_mul hk bound).trans_eq (pow_succ' _ 260).symm
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hk 9) (Nat.pow_le_pow_left bound 2)).trans_eq
    (by ring)

theorem corollary12Ultra : Corollary12Ultra := by
  intro K hK k G inst dec A one inv cover
  have hk : 2 ≤ k := le_max_left _ _
  have c := reduced_bounds hk
  apply structure_profile hK (approx one inv cover).controlled
  · rw [Local.reduced_rate]
    exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans c.1
  rw [Local.reduced_rate]
  exact c.2

theorem corollary12Sharp : Corollary12Sharp := by
  intro K hK k G inst dec A one inv cover
  obtain ⟨X,_,_,s,c,b⟩ := cover
  exact covered_structure K hK G A one inv ⟨X,s,c,b⟩

theorem corollary12 : Corollary12 := by
  intro K hK k G inst dec A one inv cover
  obtain ⟨U,I,hn,fin,virt,sm,gen,⟨nil,cls⟩,⟨T,sz,span⟩,c⟩ :=
    corollary12Sharp K hK G A one inv cover
  have hk : 1 ≤ k := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  have up : k^261 ≤ k^1300000 := by
    apply pow_le_pow_right₀ hk
    decide
  refine ⟨U,I,hn,fin,virt,sm,gen,⟨nil,cls.trans up⟩,⟨T,sz.trans up,span⟩,c.trans ?_⟩
  apply pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2)
  apply pow_le_pow_right₀ hk
  decide

end BGT
end

namespace OMA.S_mo_514593
open scoped Pointwise

/-- 离散情形下所需的近似群结构，指数通过接触到的陪集数控制。 -/
def DiscreteStructure : Prop :=
  ∀ k : ℝ, 1 ≤ k → ∃ L : ℕ, 0 < L ∧ ∀ (D : Type) [Group D] (A : Set D),
    A.Finite → IsApproximateSubgroup k A →
    ∃ (U : Subgroup D) (Q : Type) (_ : Group Q) (f : U →* Q),
      Function.Surjective f ∧ Subgroup.upperCentralSeries Q L = ⊤ ∧
      (∀ x : U, f x = 1 → x.val ∈ A^4) ∧
      (QuotientGroup.mk (s := U) '' A).ncard ≤ L

/-- 从有界幂零类的近似群中消去其包含的所有子群。 -/
def KillSubgroups : Prop :=
  ∀ (c : ℕ) (k : ℝ), 1 ≤ k → ∃ M : ℕ, ∀ (Q : Type) [Group Q],
    Subgroup.upperCentralSeries Q c = ⊤ → ∀ A : Set Q, A.Finite →
    IsApproximateSubgroup k A → Subgroup.closure A = ⊤ →
    ∃ (I : Subgroup Q), I.Normal ∧ (I : Set Q) ⊆ A^M ∧
      ∀ x : Q, (∀ n : ℕ, x^n ∈ A) → x ∈ I

end OMA.S_mo_514593


open SimpleGraph
namespace OMA.S_mo_514593
variable {V : Type*} {G : SimpleGraph V}

private lemma step_ball (h : G.Connected) {x o : V} {n : ℕ}
    (hx : G.edist o x ≤ ↑(n+1 : ℕ)) (hne : x ≠ o) :
    ∃ y, G.Adj x y ∧ G.edist o y ≤ ↑n := by
  rw [edist_comm] at hx
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_edist x o
  rw [← hp] at hx
  cases p with
  | nil => contradiction
  | cons hxy q =>
    rw [Walk.length_cons] at hx
    have hq : q.length + 1 ≤ n + 1 := by exact_mod_cast hx
    refine ⟨_, hxy, ?_⟩
    rw [edist_comm]
    exact q.edist_le.trans (by exact_mod_cast Nat.le_of_succ_le_succ hq)

private lemma ball_fin (h : Admissible G) (o : V) (n : ℕ) :
    {x | G.edist o x ≤ ↑n}.Finite := by
  induction n with
  | zero => simp [edist_eq_zero_iff]
  | succ n ih =>
    refine ((ih.biUnion (fun y _ => h.2.1 y)).insert o).subset ?_
    intro x hx
    by_cases e : x = o
    · exact Or.inl e
    obtain ⟨y, hy, hy'⟩ := step_ball h.1 hx e
    exact Or.inr (Set.mem_biUnion hy' hy.symm)

private def copies (G : SimpleGraph V) {D : Set V} (x : D) (A : Set V) :
    Set (D → V) := {f | (∃ e : G ≃g G, ∀ i : D, f i = e i) ∧ f x ∈ A}

private lemma copies_fin (h : Admissible G) {D : Set V} [Finite D] (x : D)
    {A : Set V} (ha : A.Finite) : (copies G x A).Finite := by
  choose p hp using fun i : D => h.1.exists_walk_length_eq_edist x.val i.val
  refine (Set.Finite.pi' (t := fun i : D => ⋃ a ∈ A, {v | G.edist a v ≤ ↑(p i).length})
    (fun i => ha.biUnion fun a _ => ball_fin h a _)).subset ?_
  rintro f ⟨⟨e, he⟩, hf⟩ i
  apply Set.mem_biUnion hf
  change G.edist (f x) (f i) ≤ _
  rw [he, he, ← Walk.length_map e.toHom (p i)]
  exact (Walk.map e.toHom (p i)).edist_le

private lemma copies_count (h : Admissible G) {D : Set V} [Finite D] (x : D)
    (o : V) {A : Set V} (ha : A.Finite) :
    (copies G x A).ncard = A.ncard * (copies G x {o}).ncard := by
  classical
  have heq (v : V) : (copies G x {v}).ncard = (copies G x {o}).ncard := by
    obtain ⟨e, he⟩ := h.2.2 v o
    apply Set.BijOn.ncard_eq (f := fun (f : D → V) i => e (f i))
    refine ⟨?_, fun f _ g _ eq => funext fun i => e.injective (congrFun eq i), ?_⟩
    · rintro f ⟨⟨a, ha'⟩, hv⟩
      exact ⟨⟨a.trans e, fun i => congrArg e (ha' i)⟩, (congrArg e (show f x = v from hv)).trans he⟩
    · rintro f ⟨⟨a, ha'⟩, hv⟩
      refine ⟨fun i => e.symm (f i), ⟨⟨a.trans e.symm, fun i => congrArg e.symm (ha' i)⟩, ?_⟩,
        funext fun i => e.apply_symm_apply _⟩
      change e.symm (f x) = v
      rw [show f x = o from hv, ← he, e.symm_apply_apply]
  have hu : copies G x A = ⋃ v ∈ A, copies G x {v} := by
    ext f
    simp [copies, and_comm]
  rw [hu, ha.ncard_biUnion (fun v _ => copies_fin h x (Set.finite_singleton v)) (by
    intro v _ w _ hne
    exact Set.disjoint_left.mpr fun f hf hg => hne ((show f x = v from hf.2).symm.trans hg.2)),
    finsum_mem_eq_finite_toFinset_sum _ ha]
  simp [heq, Set.ncard_eq_toFinset_card A ha]

private lemma vary (h : Admissible G) (o : V) (r : ℕ)
    (g : {x : V // G.edist o x ≤ ↑r} → ℕ) (L : ℕ)
    (hl : ∀ x y, G.Adj x.val y.val → g x ≤ g y + L)
    (x y) : g x ≤ g y + 2 * r * L := by
  let z : {x : V // G.edist o x ≤ ↑r} := ⟨o, by simp⟩
  have aux (n : ℕ) (hn : n ≤ r) (v : {x : V // G.edist o x ≤ ↑r})
      (hv : G.edist o v ≤ ↑n) : g v ≤ g z + n * L ∧ g z ≤ g v + n * L := by
    induction n generalizing v with
    | zero =>
      have he : v = z := Subtype.ext (show o = v.val by simpa [edist_eq_zero_iff] using hv).symm
      simp [he]
    | succ n ih =>
      by_cases he : v.val = o
      · rw [show v = z from Subtype.ext he]
        omega
      obtain ⟨w, ha, hw⟩ := step_ball h.1 hv he
      have hnr : n ≤ r := by omega
      let u : {x : V // G.edist o x ≤ ↑r} := ⟨w, hw.trans (by exact_mod_cast hnr)⟩
      have h₁ := ih hnr u hw
      have h₂ := hl u v ha.symm
      have h₃ := hl v u ha
      rw [Nat.succ_mul]
      omega
  have hx := aux r le_rfl x x.property
  have hy := aux r le_rfl y y.property
  rw [mul_assoc]
  omega

/-- 在球上限制图自同构，按落在 A 内的顶点数双计数。 -/
theorem volume_of_small_boundary (h : Admissible G) (o : V) (r : ℕ) (A : Finset V)
    (ha : 0 < A.card) (hb : 4 * r * boundarySize G A ≤ A.card) :
    ballSize G o r ≤ 2 * A.card := by
  classical
  let D := {x : V | G.edist o x ≤ ↑r}
  let _ : Fintype D := (ball_fin h o r).fintype
  let z : D := ⟨o, by change G.edist o o ≤ ↑r; simp⟩
  let N (v : D) := (copies G v {o}).ncard
  obtain ⟨x, _, hx⟩ := Finset.univ.exists_max_image N ⟨z, Finset.mem_univ _⟩
  let F := (copies_fin h x A.finite_toSet).toFinset
  have hF : F.card = A.card * N x := by
    rw [show F.card = (copies G x ↑A).ncard from
      (Set.ncard_eq_toFinset_card _ (copies_fin h x A.finite_toSet)).symm,
      copies_count h x o A.finite_toSet, Set.ncard_coe_finset]
  have hpos : 0 < F.card := by
    rw [hF]
    apply Nat.mul_pos ha
    obtain ⟨e, he⟩ := h.2.2 x.val o
    exact (Set.ncard_pos (copies_fin h x (Set.finite_singleton o))).mpr
      ⟨fun i => e i, ⟨e, fun _ => rfl⟩, he⟩
  have hf (f : D → V) (hmem : f ∈ F) : f ∈ copies G x A := (copies_fin h x A.finite_toSet).mem_toFinset.mp hmem
  let B := {v : V | v ∉ A ∧ ∃ u ∈ A, G.Adj u v}
  have bfin : B.Finite := (A.finite_toSet.biUnion (fun u _ => h.2.1 u)).subset
    (by rintro v ⟨_, u, hu, huv⟩; exact Set.mem_biUnion hu huv)
  let T (v : D) := F.filter (fun f => f v ∈ A)
  let L := boundarySize G A * N x
  have hl (u v : D) (hadj : G.Adj u v) : (T u).card ≤ (T v).card + L := by
    have hs : (T u : Set (D → V)) ⊆ ↑(T v) ∪ copies G v B := by
      intro f hfu
      obtain ⟨hm, hu⟩ := Finset.mem_filter.mp hfu
      by_cases hv : f v ∈ A
      · exact Or.inl (Finset.mem_filter.mpr ⟨hm, hv⟩)
      obtain ⟨e, he⟩ := (hf f hm).1
      refine Or.inr ⟨⟨e, he⟩, hv, f u, hu, ?_⟩
      rw [he, he]
      exact e.map_rel_iff.mpr hadj
    have hc := (Set.ncard_le_ncard hs ((T v).finite_toSet.union
      (copies_fin h v bfin))).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset, copies_count h v o bfin] at hc
    exact hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left B.ncard (hx v (Finset.mem_univ v))) _)
  have lower (v : D) : F.card - 2 * r * L ≤ (T v).card := by
    have ht : T x = F := Finset.filter_true_of_mem fun f hm => (hf f hm).2
    have hh := vary h o r (fun u => (T u).card) L hl x v
    rw [ht] at hh
    omega
  have up (f : D → V) (hm : f ∈ F) :
      (Finset.univ.filter (fun v => f v ∈ A)).card ≤ A.card := by
    obtain ⟨e, he⟩ := (hf f hm).1
    apply Finset.card_le_card_of_injOn f (fun v hv => (Finset.mem_filter.mp hv).2)
    intro u _ v _ huv
    rw [he, he] at huv
    exact Subtype.ext (e.injective huv)
  have hc := Finset.card_mul_le_card_mul (s := Finset.univ) (t := F)
    (fun v f => f v ∈ A) (fun v _ => lower v) up
  have hq : 2 * (2 * r * L) ≤ F.card := by
    rw [hF]
    convert Nat.mul_le_mul_right (N x) hb using 1
    unfold L
    ring
  have eq : ballSize G o r = (Finset.univ : Finset D).card := by
    change Nat.card D = _
    simp [Nat.card_eq_fintype_card]
  rw [eq]
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ Finset.univ.card (α := D) * (2 * (F.card - 2 * r * L)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 2 * ((Finset.univ : Finset D).card * (F.card - 2 * r * L)) := by ring
    _ ≤ 2 * (F.card * A.card) := Nat.mul_le_mul_left 2 hc
    _ = _ := by ring


private lemma size_one (h : Admissible G) (o : V) (r : ℕ) :
    1 ≤ (ballSize G o r : ℝ) := by
  have hi : 0 < ballSize G o r :=
    (Set.ncard_pos (ball_fin h o r)).mpr ⟨o, by simp⟩
  exact_mod_cast hi

private lemma size_mono (h : Admissible G) (o : V) : Monotone (ballSize G o) := by
  intro i j hij
  exact Set.ncard_le_ncard (fun _ hx => le_trans (show _ ≤ (i : ℕ∞) from hx)
    (show (i : ℕ∞) ≤ ↑j by exact_mod_cast hij)) (ball_fin h o j)

/-- 在半径至少为 R 的尺度中，找到三倍增长受控、归一化体积有界的球。 -/
theorem find_scale (h : Admissible G) (o : V) (d R : ℕ) (hR : 1 ≤ R)
    (r : ℕ) (hr : 1 ≤ r)
    (hvol : (ballSize G o r : ℝ) * (3 * (R : ℝ)) ^ (d+1) < (r : ℝ) ^ (d+1)) :
    ∃ s : ℕ, R ≤ s ∧ s ≤ r ∧
      (ballSize G o (3*s) : ℝ) ≤ 5 ^ (d+1) * ballSize G o s ∧
      ((r : ℝ) / s) ^ (d+1) * ballSize G o s ≤ 5 ^ (d+1) * ballSize G o r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have large : 3 * R < r := by
      by_contra! hf
      have ht : (r : ℝ) ≤ 3 * R := by exact_mod_cast hf
      exact hvol.not_ge ((pow_le_pow_left₀ (Nat.cast_nonneg _) ht _).trans
        (le_mul_of_one_le_left (by positivity) (size_one h o r)))
    let t := r / 3
    have ht : R ≤ t := by unfold t; omega
    have ht0 : 0 < t := by omega
    have htr : t < r := by unfold t; omega
    have hrt : r ≤ 5*t := by unfold t at *; omega
    have hmon : (ballSize G o (3*t) : ℝ) ≤ ballSize G o r := by
      exact_mod_cast size_mono h o (show 3*t ≤ r by unfold t; omega)
    have hr5 : (r : ℝ) / t ≤ 5 :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < t)).mpr (by exact_mod_cast hrt)
    by_cases hg : (ballSize G o r : ℝ) ≤ 5 ^ (d+1) * ballSize G o t
    · exact ⟨t, ht, htr.le, hmon.trans hg, by
        have hl : (ballSize G o t : ℝ) ≤ ballSize G o r := by
          exact_mod_cast size_mono h o htr.le
        gcongr⟩
    have hu : ((r : ℝ) / t) ^ (d+1) * ballSize G o t ≤ ballSize G o r := by
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr5 _)
        (Nat.cast_nonneg _)).trans (not_le.mp hg).le
    have htvol : (ballSize G o t : ℝ) * (3 * (R : ℝ)) ^ (d+1) < (t : ℝ) ^ (d+1) := by
      apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((r : ℝ) / t) ^ (d+1))
      rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (by positivity : (t : ℝ) ≠ 0)]
      exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_lt hvol
    obtain ⟨s, hs, hst, hv, hcomp⟩ := ih t htr ht0 htvol
    refine ⟨s, hs, hst.trans htr.le, hv, ?_⟩
    rw [← div_mul_div_cancel₀ (a := (r : ℝ)) (c := (s : ℝ)) (by positivity : (t : ℝ) ≠ 0), mul_pow,
      mul_assoc]
    apply (mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ ((r : ℝ) / t) ^ (d+1))).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu (by positivity)


private theorem threshold (d R : ℕ) (hR : 1 ≤ R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {b : ℝ} {r : ℕ}, 1 ≤ r → b ≤ ε * (r : ℝ) ^ (d+1) →
      b * (3 * (R : ℝ)) ^ (d+1) < (r : ℝ) ^ (d+1) := by
  have hR' : 0 < R := hR
  refine ⟨1 / (2 * (3 * (R : ℝ)) ^ (d+1)), by positivity, ?_⟩
  intro b r hr hb
  have hr' : 0 < r := hr
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (3 * (R : ℝ)) ^ (d+1))
    _ = (r : ℝ) ^ (d+1) / 2 := by field_simp
    _ < _ := half_lt_self (by positivity)

open Filter

/-- 只需任意大尺度上的三倍增长判据，就可从小边界推出多项式增长。 -/
theorem growth_of_boundary_of_tripling (h : Admissible G) (o : V)
    (trip : ∀ K : ℝ, 1 ≤ K → ∃ R : ℕ, 0 < R ∧
      ((∃ r : ℕ, R ≤ r ∧ (ballSize G o (3 * r) : ℝ) ≤ K * ballSize G o r) →
        PolynomialGrowth G o))
    (small : ∃ p C : ℝ, 0 ≤ p ∧ p < 1 ∧ 0 < C ∧
      ∀ M : ℕ, ∃ A : Finset V, M < A.card ∧
        (boundarySize G A : ℝ) ≤ C * (A.card : ℝ) ^ p) :
    PolynomialGrowth G o := by
  obtain ⟨p, C, _, hp, hC, hs⟩ := small
  let q := (1 - p) / 2
  have hq : 0 < q := by dsimp [q]; linarith
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / q)
  obtain ⟨R, hR, hv⟩ := trip (5 ^ (d+1)) (one_le_pow₀ (by norm_num))
  obtain ⟨ε, hε, he⟩ := threshold d R hR
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop hq).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    (max (8*C) (2/ε))
  obtain ⟨A, hA, hb⟩ := hs M
  let a : ℝ := A.card
  have ha : 1 ≤ a := by unfold a; exact_mod_cast (show 1 ≤ A.card by omega)
  have ha0 : 0 < a := by linarith
  have ht : max (8*C) (2/ε) ≤ a ^ q := hM A.card hA.le
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp ht
  have hq1 : 1 ≤ a ^ q := Real.one_le_rpow ha hq.le
  let r := ⌈a ^ q⌉₊
  have hr : a ^ q ≤ (r : ℝ) := Nat.le_ceil _
  have hr1 : (1 : ℝ) ≤ r := hq1.trans hr
  have hr' : 1 ≤ r := by exact_mod_cast hr1
  have hu : (r : ℝ) ≤ 2 * a ^ q := by
    have hu' : (r : ℝ) < a ^ q + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hb' : 4 * (r : ℝ) * boundarySize G A ≤ a := by
    change (boundarySize G A : ℝ) ≤ C * a ^ p at hb
    calc
      _ ≤ 4 * (2 * a ^ q) * (C * a ^ p) := by gcongr
      _ = (8*C) * a ^ q * a ^ p := by ring
      _ ≤ a ^ q * a ^ q * a ^ p := by gcongr
      _ = a := by
        rw [← Real.rpow_add ha0, ← Real.rpow_add ha0,
          show q + q + p = 1 by dsimp [q]; ring, Real.rpow_one]
  have hb'' : 4 * r * boundarySize G A ≤ A.card := by unfold a at hb'; exact_mod_cast hb'
  have hbv : (ballSize G o r : ℝ) ≤ 2 * a := by
    unfold a; exact_mod_cast volume_of_small_boundary h o r A (by omega) hb''
  have ht' : (ballSize G o r : ℝ) ≤ ε * (r : ℝ) ^ (d + 1) := by
    calc
      _ ≤ 2 * a := hbv
      _ ≤ (a ^ q * ε) * a := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp h₂) ha0.le
      _ = ε * (a ^ q * a) := by ring
      _ = ε * a ^ (q + 1) := by rw [Real.rpow_add ha0, Real.rpow_one]
      _ ≤ ε * a ^ (q * ↑(d+1 : ℕ)) := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        apply Real.rpow_le_rpow_of_exponent_le ha
        push_cast
        nlinarith [(div_lt_iff₀ hq).mp hd]
      _ = ε * (a ^ q) ^ (d+1) := by rw [Real.rpow_mul_natCast ha0.le]
      _ ≤ _ := by gcongr
  obtain ⟨s, hs, _, htrip, _⟩ := find_scale h o d R hR r hr' (he hr' ht')
  exact hv ⟨s, hs, htrip⟩

/-- 在三倍增长受控的尺度上，指数 e 同时给出该尺度的下界和此后的相对上界。 -/
def ScaleBound (sharp : Prop) (V : Type*) (K : ℝ) (R : ℕ) (C : ℝ) : Prop :=
  ∀ (G : SimpleGraph V) (o : V), Admissible G →
    ∀ r : ℕ, R ≤ r → (ballSize G o (3*r) : ℝ) ≤ K * ballSize G o r →
      ∃ e : ℕ, (sharp → (r : ℝ)^e ≤ C * ballSize G o r) ∧
        ∀ m : ℕ, r ≤ m →
          (ballSize G o m : ℝ) ≤ C * ((m : ℝ) / r)^e * ballSize G o r

theorem growth_of_scale {sharp : Prop} (h : Admissible G) (o : V) {K C : ℝ} {R : ℕ}
    (hR : 0 < R) (hc : 0 < C) (hb : ScaleBound sharp V K R C)
    (ht : ∃ r : ℕ, R ≤ r ∧ (ballSize G o (3*r) : ℝ) ≤ K * ballSize G o r) :
    PolynomialGrowth G o := by
  obtain ⟨r, hr, ht⟩ := ht
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hR.trans_le hr
  obtain ⟨d, _, hv⟩ := hb G o h r hr ht
  let b : ℝ := ballSize G o r
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  refine ⟨1 + b + C*b, by positivity, d, ?_⟩
  intro m
  rcases le_total r m with hrm | hmr
  · calc
      _ ≤ C * ((m : ℝ) / r) ^ d * b := hv m hrm
      _ ≤ C * ((m : ℝ) + 1) ^ d * b := by
        gcongr
        exact (div_le_self (by positivity) hr1).trans (by linarith)
      _ = C * b * ((m : ℝ) + 1) ^ d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · calc
      _ ≤ b := by unfold b; exact_mod_cast size_mono h o hmr
      _ ≤ 1 + b + C*b := by nlinarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))

universe u v w

def UniformScale (sharp : Prop) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ (R : ℕ) (C : ℝ), 0 < R ∧ 0 < C ∧
    ∀ V : Type u, ScaleBound sharp V K R C

theorem uniform_volume (bound : UniformScale.{u} True) (d : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {V : Type u} (G : SimpleGraph V) (o : V), Admissible G →
        ∀ r : ℕ, 1 ≤ r → (ballSize G o r : ℝ) ≤ ε * (r : ℝ) ^ (d + 1) →
          ∀ m : ℕ, r ≤ m →
            (ballSize G o m : ℝ) ≤ C * ((m : ℝ) / r) ^ d * ballSize G o r := by
  let K : ℝ := 5 ^ (d+1)
  have hk : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hk' : 0 < K := by linarith
  obtain ⟨R, C, hR, hc, hv⟩ := bound K hk
  obtain ⟨ε, hε, he⟩ := threshold d R hR
  refine ⟨min ε (1 / (2 * C * K)), C*K, by positivity, by positivity, ?_⟩
  intro V G o h r hr hb m hm
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  have hb1 := hb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hb2 := hb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  obtain ⟨s, hs, hsr, ht, hcomp⟩ := find_scale h o d R hR r hr (he hr hb1)
  obtain ⟨e, he1, he2⟩ := hv V G o h s hs ht
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs' : 0 < (s : ℝ) := by linarith
  have hratio : (1 : ℝ) ≤ r / (s : ℝ) := (one_le_div hs').mpr (by exact_mod_cast hsr)
  have ed : e ≤ d := by
    by_contra! hde
    have hlt : (r : ℝ) ^ (d+1) ≤ (r : ℝ) ^ (d+1) / 2 := calc
      _ = ((r : ℝ) / s) ^ (d+1) * (s : ℝ) ^ (d+1) := by
        rw [← mul_pow, div_mul_cancel₀ _ hs'.ne']
      _ ≤ ((r : ℝ) / s) ^ (d+1) * (C * ballSize G o s) :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hs0 hde).trans (he1 trivial)) (by positivity)
      _ = C * (((r : ℝ) / s) ^ (d+1) * ballSize G o s) := by ring
      _ ≤ C * (K * ballSize G o r) := mul_le_mul_of_nonneg_left hcomp hc.le
      _ ≤ C * (K * (1 / (2*C*K) * (r : ℝ) ^ (d+1))) := by gcongr
      _ = _ := by field_simp
    exact (half_lt_self (by positivity : 0 < (r : ℝ) ^ (d+1))).not_ge hlt
  have hms : (1 : ℝ) ≤ m / (s : ℝ) :=
    (one_le_div hs').mpr (by exact_mod_cast hsr.trans hm)
  calc
    _ ≤ C * ((m : ℝ) / s)^e * ballSize G o s := he2 m (hsr.trans hm)
    _ ≤ C * ((m : ℝ) / s)^d * ballSize G o s := by gcongr
    _ = C * ((m : ℝ) / r)^d * (((r : ℝ) / s)^d * ballSize G o s) := by
      rw [← div_mul_div_cancel₀ (a := (m : ℝ)) (c := (s : ℝ)) hr0.ne', mul_pow]
      ring
    _ ≤ C * ((m : ℝ) / r)^d * (((r : ℝ) / s)^(d+1) * ballSize G o s) := by gcongr; omega
    _ ≤ C * ((m : ℝ) / r)^d * (K * ballSize G o r) := mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ = _ := by ring

theorem from_uniform_scale (b₁ : UniformScale.{u} False) (b₂ : UniformScale.{v} True)
    (b₃ : UniformScale.{w} False) : type_of% @OMA.S_mo_514593.main.{u,v,w} := by
  refine ⟨?_, uniform_volume b₂, ?_⟩
  · intro K hk
    obtain ⟨R, C, hR, hC, hb⟩ := b₁ K hk
    exact ⟨R, hR, fun {V} _ o h => growth_of_scale h o hR hC (hb V)⟩
  · intro V G o h
    apply growth_of_boundary_of_tripling h o
    intro K hk
    obtain ⟨R, C, hR, hC, hb⟩ := b₃ K hk
    exact ⟨R, hR, growth_of_scale h o hR hC (hb V)⟩


section Cover

open scoped Pointwise

private lemma join_bound {a b : ℕ} {x y z : V} (p : G.edist x y ≤ ↑a) (q : G.edist y z ≤ ↑b) :
    G.edist x z ≤ ↑(a+b) := by
  rw [Nat.cast_add]
  exact G.edist_triangle.trans (add_le_add p q)

private lemma break_bound (h : Admissible G) {a b : ℕ} {x z : V}
    (p : G.edist x z ≤ ↑(a+b)) :
    ∃ y, G.edist x y ≤ ↑a ∧ G.edist y z ≤ ↑b := by
  induction b generalizing z with
  | zero => exact ⟨z, by simpa using p, by simp⟩
  | succ b ih =>
    by_cases e : z = x
    · subst z; exact ⟨x, by simp, by simp⟩
    obtain ⟨w, hw, hw'⟩ := step_ball h.1 (n := a+b) p e
    obtain ⟨y, hy, hy'⟩ := ih hw'
    exact ⟨y, hy, join_bound hy' (by simpa using (edist_eq_one_iff_adj.mpr hw.symm).le :
      G.edist w z ≤ ↑(1 : ℕ))⟩

private lemma move_le (h : Admissible G) (f : G ≃g G) (x y : V) :
    G.edist (f x) (f y) ≤ G.edist x y := by
  obtain ⟨p, hp⟩ := h.1.exists_walk_length_eq_edist x y
  exact (p.map f.toHom).edist_le.trans_eq (by rw [Walk.length_map, hp])

private lemma move_eq (h : Admissible G) (f : G ≃g G) (x y : V) :
    G.edist (f x) (f y) = G.edist x y := by
  refine le_antisymm (move_le h f x y) ?_
  simpa using move_le h f.symm (f x) (f y)

private noncomputable def disk (h : Admissible G) (x : V) (a : ℕ) : Finset V :=
  (ball_fin h x a).toFinset

private lemma on_disk (h : Admissible G) (x y : V) (a : ℕ) :
    y ∈ disk h x a ↔ G.edist x y ≤ ↑a := (ball_fin h x a).mem_toFinset

private lemma disk_card (h : Admissible G) (o x : V) (a : ℕ) :
    (disk h x a).card = ballSize G o a := by
  obtain ⟨f, hf⟩ := h.2.2 x o
  unfold disk
  rw [← Set.ncard_eq_toFinset_card _ (ball_fin h x a)]
  change _ = {y | G.edist o y ≤ ↑a}.ncard
  apply Set.BijOn.ncard_eq (f := f)
  refine ⟨?_, f.injective.injOn, ?_⟩
  · intro v hv
    change G.edist o (f v) ≤ ↑a
    rwa [← hf, move_eq h]
  intro v hv
  refine ⟨f.symm v, ?_, f.apply_symm_apply _⟩
  change G.edist x (f.symm v) ≤ ↑a
  rwa [← move_eq h f, f.apply_symm_apply, hf]

/-- 经过中间点的半径 r 的球给出双计数，不要求稳定子有限。 -/
theorem ball_product_le (h : Admissible G) (o : V) (a b r : ℕ) :
    ballSize G o (a+b) * ballSize G o r ≤ ballSize G o (a+r) * ballSize G o (b+r) := by
  classical
  rw [← disk_card h o o (a+b), ← disk_card h o o (a+r)]
  refine Finset.card_mul_le_card_mul (fun x y => G.edist y x ≤ ↑(b+r)) ?_ ?_
  · intro x hx
    obtain ⟨z, hz, hz'⟩ := break_bound h ((on_disk h o x (a+b)).mp hx)
    rw [← disk_card h o z r]
    apply Finset.card_le_card
    intro y hy
    have py := (on_disk h _ _ _).mp hy
    refine Finset.mem_filter.mpr ⟨(on_disk h _ _ _).mpr (join_bound hz py), ?_⟩
    rw [edist_comm] at hz'
    rw [edist_comm]
    exact join_bound hz' py
  · intro y _
    rw [← disk_card h o y (b+r)]
    exact Finset.card_le_card fun x hx => (on_disk h _ _ _).mpr (Finset.mem_filter.mp hx).2

theorem size_five (h : Admissible G) (o : V) {K : ℝ} {r : ℕ}
    (hK : 1 ≤ K) (ht : (ballSize G o (3*r) : ℝ) ≤ K * ballSize G o r) :
    (ballSize G o (5*r) : ℝ) ≤ K^3 * ballSize G o r := by
  have hp : 0 < (ballSize G o r : ℝ) := lt_of_lt_of_le zero_lt_one (size_one h o _)
  have step (a : ℕ) : (ballSize G o (a+2*r) : ℝ) ≤ K * ballSize G o (a+r) := by
    apply le_of_mul_le_mul_right _ hp
    have hc := ball_product_le h o a (2*r) r
    rw [show 2*r+r = 3*r by omega] at hc
    calc
      _ ≤ (ballSize G o (a+r) : ℝ) * ballSize G o (3*r) := by exact_mod_cast hc
      _ ≤ (ballSize G o (a+r) : ℝ) * (K * ballSize G o r) := by gcongr
      _ = _ := by ring
  have h₁ := step (3*r)
  have h₂ := step (2*r)
  rw [show 3*r+2*r = 5*r by omega, show 3*r+r = 4*r by omega] at h₁
  rw [show 2*r+2*r = 4*r by omega, show 2*r+r = 3*r by omega] at h₂
  have hk : 0 ≤ K := by linarith
  exact h₁.trans ((mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_left ht hk)) hk).trans_eq (by ring))

/-- 取极大族两两不交的小球，用两倍半径覆盖。 -/
theorem cover_disk (h : Admissible G) (o : V) (r : ℕ) :
    ∃ F : Finset V, F.card * ballSize G o r ≤ ballSize G o (5*r) ∧
      ∀ x, G.edist o x ≤ ↑(4*r) → ∃ y ∈ F, G.edist y x ≤ ↑(2*r) := by
  classical
  let ok (F : Finset V) := ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ disk h x r, z ∈ disk h y r → x = y
  let P := (disk h o (4*r)).powerset.filter ok
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image P Finset.card ⟨∅, by simp [P, ok]⟩
  obtain ⟨hsub, hdis⟩ := Finset.mem_filter.mp hF
  have hf := Finset.mem_powerset.mp hsub
  refine ⟨F, ?_, ?_⟩
  · rw [← disk_card h o o (5*r), show 5*r = 4*r+r by omega]
    rw [← mul_one (disk h o (4*r+r)).card]
    refine Finset.card_mul_le_card_mul (fun x z => z ∈ disk h x r) ?_ ?_
    · intro x hx
      rw [← disk_card h o x r]
      exact Finset.card_le_card fun z hz =>
        Finset.mem_filter.mpr ⟨(on_disk h _ _ _).mpr
          (join_bound ((on_disk h _ _ _).mp (hf hx)) ((on_disk h _ _ _).mp hz)), hz⟩
    intro z _
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hyz⟩ := Finset.mem_filter.mp hy
    exact hdis x hx y hy z hxz hyz
  intro x hx
  by_contra! hn
  have fresh : x ∉ F := fun hxF => (hn x hxF).not_ge (by simp)
  have far (y : V) (hy : y ∈ F) (z : V) (hz : z ∈ disk h x r) (hz' : z ∈ disk h y r) :
      False := by
    apply (hn y hy).not_ge
    rw [two_mul]
    exact join_bound ((on_disk h _ _ _).mp hz') (by rw [edist_comm]; exact (on_disk h _ _ _).mp hz)
  have more : insert x F ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset ((on_disk h _ _ _).mpr hx) hf), ?_⟩
    intro y hy w hw z hz hz'
    rcases Finset.mem_insert.mp hy with e|hyF <;> rcases Finset.mem_insert.mp hw with f|hwF
    · exact e.trans f.symm
    · subst y; exact (far _ hwF z hz hz').elim
    · subst w; exact (far _ hyF z hz' hz).elim
    exact hdis _ hyF _ hwF _ hz hz'
  have a := hmax _ more
  rw [Finset.card_insert_of_notMem fresh] at a
  omega

private def movers (G : SimpleGraph V) (o : V) (a : ℕ) : Set (G ≃g G) :=
  {f | G.edist o (f o) ≤ ↑a}

private lemma mover_inv (h : Admissible G) (o : V) (a : ℕ) :
    (movers G o a)⁻¹ = movers G o a := by
  ext f
  change G.edist o (f⁻¹ o) ≤ ↑a ↔ G.edist o (f o) ≤ ↑a
  rw [← move_eq h f o (f⁻¹ o), RelIso.apply_inv_self, edist_comm]

private lemma mover_mul (h : Admissible G) (o : V) (a b : ℕ) :
    movers G o a * movers G o b = movers G o (a+b) := by
  ext f
  constructor
  · rintro ⟨g, hg, k, hk, rfl⟩
    exact join_bound (y := g o) hg (by rw [RelIso.mul_apply, move_eq h]; exact hk)
  intro hf
  obtain ⟨y, hy, hz⟩ := break_bound h (show G.edist o (f o) ≤ ↑(a+b) from hf)
  obtain ⟨g, hg⟩ := h.2.2 o y
  refine ⟨g, ?_, g⁻¹*f, ?_, mul_inv_cancel_left _ _⟩
  · change G.edist o (g o) ≤ ↑a
    rwa [hg]
  change G.edist o ((g⁻¹*f) o) ≤ ↑b
  rwa [RelIso.mul_apply, ← move_eq h g, RelIso.apply_inv_self, hg]

private lemma mover_pow (h : Admissible G) (o : V) {r : ℕ} (hr : 0 < r) :
    movers G o 1 ^ r = movers G o r := by
  induction r, hr using Nat.le_induction with
  | base => exact pow_one _
  | succ n _ ih => rw [pow_succ, ih, mover_mul h]

private lemma mover_image (h : Admissible G) (o : V) (r : ℕ) :
    (fun f : G ≃g G => f • o) '' movers G o r = {y | G.edist o y ≤ ↑r} := by
  ext y
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact hf
  intro hy
  obtain ⟨f, hf⟩ := h.2.2 o y
  exact ⟨f, by change G.edist o (f o) ≤ ↑r; rwa [hf], hf⟩

/-- 小三倍增长给出自同构群中一个近似子群，即使顶点稳定子无限。 -/
theorem approx_movers (h : Admissible G) (o : V) {K : ℝ} {r : ℕ}
    (hK : 1 ≤ K) (ht : (ballSize G o (3*r) : ℝ) ≤ K * ballSize G o r) :
    IsApproximateSubgroup (K^3) (movers G o (2*r)) := by
  classical
  refine ⟨by change G.edist o o ≤ _; simp, mover_inv h _ _, ?_⟩
  obtain ⟨F, hF, hcov⟩ := cover_disk h o r
  choose p hp using h.2.2 o
  have hsize : (F.card : ℝ) ≤ K^3 := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (size_one h o r))
    exact (show (F.card : ℝ) * ballSize G o r ≤ ballSize G o (5*r) by exact_mod_cast hF).trans
      (size_five h o hK ht)
  refine ⟨F.image p, (Nat.cast_le.mpr Finset.card_image_le).trans hsize, ?_⟩
  rw [sq, mover_mul h, show 2*r+2*r = 4*r by omega, smul_eq_mul]
  intro f hf
  obtain ⟨y, hy, hfy⟩ := hcov (f o) hf
  refine ⟨p y, Finset.mem_image_of_mem p hy, (p y)⁻¹ * f, ?_, mul_inv_cancel_left _ _⟩
  change G.edist o (((p y)⁻¹ * f) o) ≤ ↑(2*r)
  rwa [RelIso.mul_apply, ← move_eq h (p y), RelIso.apply_inv_self, hp]

private lemma disk_of_cover (h : Admissible G) (o : V) {a b : ℕ} {k : ℝ}
    (hc : CovBySMul (G ≃g G) k (movers G o a) (movers G o b)) :
    (ballSize G o a : ℝ) ≤ k * ballSize G o b := by
  classical
  obtain ⟨F, hF, hcov⟩ := hc
  have hs : disk h o a ⊆ F.biUnion (fun f => disk h (f o) b) := by
    intro x hx
    obtain ⟨g, hg⟩ := h.2.2 o x
    have hm : g ∈ movers G o a := by
      change G.edist o (g o) ≤ ↑a
      rw [hg]
      exact (on_disk h _ _ _).mp hx
    rw [smul_eq_mul] at hcov
    obtain ⟨f, hf, l, hl, rfl⟩ := hcov hm
    refine Finset.mem_biUnion.mpr ⟨f, hf, (on_disk h _ _ _).mpr ?_⟩
    rw [← hg, RelIso.mul_apply, move_eq h]
    exact hl
  have he := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  simp only [disk_card h o, Finset.sum_const, smul_eq_mul] at he
  exact (Nat.cast_le.mpr he).trans (by rw [Nat.cast_mul]; gcongr)

end Cover

open scoped Pointwise
namespace Sections

variable {A Q : Type*} [Group A] [Group Q] {S : Set A} {H : Subgroup A}
  {r L a b : ℕ} {k : ℝ}

def cut (S : Set A) (H : Subgroup A) (n : ℕ) : Set H :=
  H.subtype ⁻¹' (S^n)

private lemma one_cut (hs : 1 ∈ S) (H : Subgroup A) (a : ℕ) :
    1 ∈ cut S H a := Set.one_mem_pow hs

private lemma inv_cut (hi : S⁻¹ = S) (H : Subgroup A) (a : ℕ) :
    (cut S H a)⁻¹ = cut S H a := by
  ext x
  change (x : A) ∈ (S^a)⁻¹ ↔ (x : A) ∈ S^a
  rw [← inv_pow, hi]

private lemma cut_pow (S : Set A) (H : Subgroup A) (a n : ℕ) :
    cut S H a ^ n ⊆ cut S H (a*n) := by
  intro x hx
  change H.subtype x ∈ S^(a*n)
  rw [pow_mul]
  have m := Set.mem_image_of_mem H.subtype hx
  rw [Set.image_pow] at m
  exact Set.pow_subset_pow_left (Set.image_preimage_subset H.subtype (S^a)) m

/-- 用短的左陪集代表元逐字改写，最后留下的代表元可取为 1。 -/
theorem rewrite_word (hs : 1 ∈ S) (hi : S⁻¹ = S) {F : Finset A}
    (hsub : (F : Set A) ⊆ S^L) (hcov : ∀ x : A, ∃ y ∈ F, y⁻¹*x ∈ H)
    (n : ℕ) {x : A} (hx : x ∈ S^n) :
    ∀ y ∈ S^L, y⁻¹*x ∈ H →
      ∃ z ∈ cut S H (2*L+1) ^ n, x = y * (z : A) ∨ n = 0 := by
  induction n generalizing x with
  | zero =>
    intro y _ _
    exact ⟨1, by simp, Or.inr rfl⟩
  | succ n ih =>
    intro y hy hyx
    rw [pow_succ'] at hx
    obtain ⟨s, hs', t, ht, rfl⟩ := hx
    obtain ⟨w, hw, hwt, hwz⟩ :
        ∃ w ∈ S^L, w⁻¹*t ∈ H ∧ ∃ z ∈ cut S H (2*L+1)^n, t = w * (z : A) := by
      by_cases hn : n = 0
      · subst n
        simp only [pow_zero, Set.mem_one] at ht
        subst t
        exact ⟨1, Set.one_mem_pow hs, by simp, 1, by simp, by simp⟩
      obtain ⟨w, hw, hw'⟩ := hcov t
      obtain ⟨z, hz, he⟩ := ih ht w (hsub hw) hw'
      exact ⟨w, hsub hw, hw', z, hz, he.resolve_right hn⟩
    obtain ⟨z, hz, rfl⟩ := hwz
    have hm : y⁻¹*s*w ∈ H := by
      convert H.mul_mem hyx (H.inv_mem hwt) using 1
      group
    have hinv : y⁻¹ ∈ S^L := by
      have := Set.inv_mem_inv.mpr hy
      rwa [← inv_pow, hi] at this
    have hc : (⟨_,hm⟩ : H) ∈ cut S H (2*L+1) := by
      change y⁻¹*s*w ∈ S^(2*L+1)
      rw [show 2*L+1 = L+1+L by omega, pow_add, pow_succ]
      exact Set.mul_mem_mul (Set.mul_mem_mul hinv hs') hw
    refine ⟨⟨_,hm⟩ * z, ?_, Or.inl ?_⟩
    · rw [pow_succ']; exact Set.mul_mem_mul hc hz
    simp only [Subgroup.coe_mul]
    group

theorem cut_subset (hs : 1 ∈ S) (hi : S⁻¹ = S) {F : Finset A}
    (hsub : (F : Set A) ⊆ S^L) (hcov : ∀ x : A, ∃ y ∈ F, y⁻¹*x ∈ H)
    (n : ℕ) : cut S H n ⊆ cut S H (2*L+1) ^ n := by
  intro x hx
  obtain ⟨z, hz, he⟩ := rewrite_word hs hi hsub hcov n (x := ↑x) hx 1
    (Set.one_mem_pow hs) (by simp)
  rcases he with he|rfl
  · rw [one_mul] at he
    rwa [show x = z from Subtype.ext he]
  change (x : A) ∈ S^0 at hx
  simp only [pow_zero, Set.mem_one] at hx ⊢
  exact Subtype.ext hx

private lemma restrict_cover (hi : S⁻¹ = S) (H : Subgroup A)
    (hc : CovBySMul A k (S^a) (S^b)) :
    CovBySMul H k (cut S H a) (cut S H (2*b)) := by
  classical
  obtain ⟨F, hc, hs⟩ := hc
  rw [smul_eq_mul] at hs
  have pick (x : A) : ∃ u : H, ∀ y : H, x⁻¹ * (y : A) ∈ S^b → u⁻¹*y ∈ cut S H (2*b) := by
    by_cases he : ∃ u : H, x⁻¹ * (u : A) ∈ S^b
    · obtain ⟨u, hu⟩ := he
      refine ⟨u, fun y hy => ?_⟩
      change (u : A)⁻¹ * (y : A) ∈ S^(2*b)
      have hm := Set.inv_mem_inv.mpr hu
      rw [← inv_pow, hi] at hm
      rw [two_mul, pow_add]
      convert Set.mul_mem_mul hm hy using 1
      group
    exact ⟨1, fun y hy => (he ⟨y, hy⟩).elim⟩
  choose p hp using pick
  refine ⟨F.image p, (Nat.cast_le.mpr Finset.card_image_le).trans hc, ?_⟩
  rw [smul_eq_mul]
  intro y hy
  obtain ⟨x, hx, z, hz, he⟩ := hs (show (y : A) ∈ S^a from hy)
  exact ⟨p x, Finset.mem_image_of_mem p hx, _, hp x y (by rw [← he, inv_mul_cancel_left]; exact hz),
    mul_inv_cancel_left _ _⟩

private lemma image_cover (f : A →* Q) {X Y : Set A} (hc : CovBySMul A k X Y) :
    CovBySMul Q k (f '' X) (f '' Y) := by
  classical
  obtain ⟨F, hc, hs⟩ := hc
  refine ⟨F.image f, (Nat.cast_le.mpr Finset.card_image_le).trans hc, ?_⟩
  rw [smul_eq_mul] at hs ⊢
  rw [Finset.coe_image, ← Set.image_mul]
  exact Set.image_mono hs

private lemma grow_cover (hs : 1 ∈ S) (ht : IsApproximateSubgroup k (S^(2*r)))
    {n : ℕ} (hn : 1 ≤ n) (ha : a ≤ 2*r*n) :
    CovBySMul A (k^(n-1)) (S^a) (S^(2*r)) := by
  classical
  obtain ⟨F, hf, hcov⟩ := ht.sq_covBySMul
  rw [smul_eq_mul] at hcov
  refine ⟨F^(n-1), ?_, ?_⟩
  · have hl : 0 ≤ k := zero_le_one.trans ht.one_le
    exact (Nat.cast_le.mpr Finset.card_pow_le).trans (by rw [Nat.cast_pow]; gcongr)
  rw [smul_eq_mul, Finset.coe_pow]
  have hh := Set.pow_subset_pow_mul_of_sq_subset_mul hcov (show n ≠ 0 by omega)
  rw [← pow_mul] at hh
  exact (Set.pow_subset_pow_right hs ha).trans hh


/-- 有限指数子群的短生成元在商群上仍给出受控的近似群。 -/
theorem quotient_approx (hs : 1 ∈ S) (hi : S⁻¹ = S) (ht : IsApproximateSubgroup k (S^(2*r)))
    {F : Finset A} (hsub : (F : Set A) ⊆ S^L) (hcov : ∀ x : A, ∃ y ∈ F, y⁻¹*x ∈ H)
    (f : H →* Q) :
    IsApproximateSubgroup (k^(4*(2*L+1)-1)) ((f '' cut S H (2*L+1))^(4*r)) := by
  let T := cut S H (2*L+1)
  have h1 : 1 ∈ T := one_cut hs H _
  have hc : CovBySMul A (k^(4*(2*L+1)-1)) (S^((2*L+1)*(4*r*2))) (S^(2*r)) :=
    grow_cover hs ht (by omega) (by exact le_of_eq (by ring))
  have he := (restrict_cover hi H hc).subset (cut_pow S H (2*L+1) (4*r*2))
    (cut_subset hs hi hsub hcov (2*(2*r)))
  rw [show 2*(2*r) = 4*r by ring, pow_mul] at he
  rw [← Set.image_pow]
  refine ⟨⟨1, Set.one_mem_pow h1, map_one f⟩, ?_, ?_⟩
  · rw [← Set.image_inv, ← inv_pow, inv_cut hi]
  rw [← Set.image_pow]
  exact image_cover f he

private lemma lift_cover (hs : 1 ∈ S) (hi : S⁻¹ = S) {F : Finset A}
    (hsub : (F : Set A) ⊆ S^L) (hcov : ∀ x : A, ∃ y ∈ F, y⁻¹*x ∈ H)
    (f : H →* Q) (hf : Function.Surjective f)
    (hker : ∀ x : H, f x = 1 → (x : A) ∈ S^(L*r))
    {m : ℕ} (hm : 0 < m)
    (hc : CovBySMul Q k ((f '' cut S H (2*L+1))^m) ((f '' cut S H (2*L+1))^(4*r))) :
    CovBySMul A (F.card * k) (S^m) (S^((2*L+1)*(4*r)+L*r)) := by
  classical
  choose g hg using hf
  rw [← Set.image_pow, ← Set.image_pow] at hc
  obtain ⟨P, hp, hpc⟩ := hc
  rw [smul_eq_mul] at hpc
  let E := P.image (fun z => (g z : A))
  refine ⟨F * E, ?_, ?_⟩
  · have he : (E.card : ℝ) ≤ k := (Nat.cast_le.mpr Finset.card_image_le).trans hp
    exact (Nat.cast_le.mpr Finset.card_mul_le).trans (by rw [Nat.cast_mul]; gcongr)
  rw [smul_eq_mul]
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hcov x
  obtain ⟨z, hz, he⟩ := rewrite_word hs hi hsub hcov m hx y (hsub hy) hyx
  obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, huv⟩ := hpc (Set.mem_image_of_mem f hz)
  have hw : f ((g u * v)⁻¹ * z) = 1 := by
    rw [map_mul, map_inv, map_mul, hg, show u * f v = f z from huv, inv_mul_cancel]
  have hw' := hker _ hw
  have hv' : (v : A) ∈ S^((2*L+1)*(4*r)) := cut_pow S H _ _ hv
  refine ⟨y * (g u : A), Finset.mul_mem_mul hy (Finset.mem_image_of_mem _ hu),
    (v : A) * ((↑((g u * v)⁻¹ * z) : A)), ?_, ?_⟩
  · rw [pow_add]
    exact Set.mul_mem_mul hv' hw'
  rw [he.resolve_right hm.ne']
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  group

end Sections

/- 集合的收集过程改编自 Anish Gupta 的 EffectiveBGT/Polynomial.lean 和
   EffectiveBGT/ExplicitCorollariesStatement.lean。改动包括提升 universe，截取中心列的计数证明。
   https://github.com/agupta/effective-approximate-groups, Apache License 2.0.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to the Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purposes of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      authorized to submit on behalf of the Contributor and whose
      Contribution has been incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) were submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or indirect patent infringement, then any patent licenses
      granted to You under this License under this License for that Work
      shall terminate as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright notices, patent notices,
          and trademarks that are in the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Work; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, You must retain, in any Derivative Works that
          You distribute, a readable copy of the attribution notices
          contained within such NOTICE file, excluding those notices
          that do not pertain to any part of the Work, in at least one
          of the following places: within a NOTICE file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own NOTICE
          notices within Derivative Works, alongside or as a separate
          text file from the Work, provided that such additional
          notices cannot be construed as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, or distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor for inclusion in the Work shall be under the
      terms and conditions of this License, without any additional terms
      or conditions. Notwithstanding the above, nothing herein shall
      supersede or modify the terms of any separate license agreement you
      may have executed with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, or service marks of the Licensor, except as required
      for reasonable and customary use in describing the origin of the Work
      and reproducing the content of the Work.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contribution) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of the Work and carrying out the License.

   8. Limitation of Liability. In no event and under no Legal Entity
      shall any Contributor be liable to You for damages, including any
      direct, indirect, incidental, or consequential damages of any
      character arising as of this License or out of the use or inability
      to use the Work (including but not limited to damages for loss of
      profit, loss of goodwill, loss of data or work stoppage, computer
      failure or malfunction, or any other commercial damages or losses),
      even if such Contributor has been advised of the possibility of
      such damages.

   9. Accepting Warranty or Liability. While redistributing
      the Work or Derivative Works thereof, You may act only on Your own
      basis, and not on behalf of any Contributor. You may accept
      support, warranty, or indemnity obligations for any such
      obligations, and only if You agree to indemnify, defend, and
      hold each Contributor harmless for any liability incurred by, or
      claims asserted against, such Contributor by reason of your accepting
      any such warranty or liability.

   END OF TERMS AND CONDITIONS

   Copyright 2026 Anish Gupta

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
namespace NilCount


/-- Exponent for collecting at most h letters of the highest weight. -/
def level (i : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => f b
  | h+1, b => 1 + (i+2) * level i f h ((i+1)*b+1)

def degree : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, b => level (i+1) (degree i) b b


open Classical Finset
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G] {U : Subgroup G} {Z : ℕ → Subgroup G}
  {c i n b : ℕ} {W X : Finset G}

structure Series (U : Subgroup G) (Z : ℕ → Subgroup G) (c : ℕ) : Prop where
  top : Z c = U
  le : ∀ i, Z i ≤ U
  mono : Monotone Z
  normal : ∀ i {x y : G}, x ∈ U → y ∈ Z i → x⁻¹*y*x ∈ Z i
  comm : ∀ i {x y : G}, x ∈ U → y ∈ Z (i+1) → x*y*x⁻¹*y⁻¹ ∈ Z i

theorem in_pow (h : ∀ x ∈ W, x ∈ U) (n : ℕ) : ∀ x ∈ W^n, x ∈ U := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_mul.mp hx
    exact U.mul_mem (ih _ hy) (h _ hz)

theorem powers_cover (cov : W^2 ⊆ X*W) (n : ℕ) : W^(n+1) ⊆ X^n*W := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ W (n+1),pow_succ X,mul_assoc]
    exact (mul_subset_mul ih (Finset.Subset.refl _)).trans (by
      rw [mul_assoc,← sq]; exact mul_subset_mul (Finset.Subset.refl _) cov)

theorem mul_pow {x y : G} {m : ℕ} (a : x ∈ W^n) (b : y ∈ W^m) : x*y ∈ W^(n+m) := by
  rw [pow_add]; exact mul_mem_mul a b

theorem pad {x : G} {m : ℕ} (one : (1:G) ∈ W) (h : x ∈ W^n) (le : n ≤ m) :
    x ∈ W^m := pow_subset_pow_right one le h

namespace Series
variable (S : Series U Z c)
include S

omit [DecidableEq G] in
theorem times {x y z w : G} (h : x⁻¹*y ∈ Z i) (k : z⁻¹*w ∈ Z i) (hz : z ∈ U) :
    (x*z)⁻¹*(y*w) ∈ Z i := by
  simpa only [mul_assoc,mul_inv_rev,mul_inv_cancel_left] using
    (Z i).mul_mem (S.normal i hz h) k

omit S [DecidableEq G] in
theorem chain {x y z : G} (h : x⁻¹*y ∈ Z i) (k : y⁻¹*z ∈ Z i) :
    x⁻¹*z ∈ Z i := by
  simpa only [mul_assoc,mul_inv_cancel_left] using (Z i).mul_mem h k

def pool (x : G) : ℕ → Finset G → Finset G
  | 0, _ => {1}
  | i+1, Y => Y ∪ pool x i (Y.image (fun z => x⁻¹*z*x*z⁻¹))

omit S in
theorem pool_one (x : G) (Y : Finset G) (i : ℕ) : (1:G) ∈ pool x i Y := by
  induction i generalizing Y with
  | zero => simp [pool]
  | succ i ih => rw [pool]; exact mem_union_right _ (ih _)

omit S in
theorem pool_size (x : G) (Y : Finset G) (i : ℕ) :
    (pool x i Y).card ≤ i*Y.card+1 := by
  induction i generalizing Y with
  | zero => simp [pool]
  | succ i ih =>
    rw [pool,Nat.succ_mul]
    apply (card_union_le _ _).trans
    rw [add_comm (i*Y.card),add_assoc]
    exact Nat.add_le_add_left ((ih _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ card_image_le) _)) _

theorem pool_in {x : G} (hx : x ∈ U) {Y : Finset G} (hy : ∀ y ∈ Y, y ∈ Z i) :
    ∀ z ∈ pool x i Y, z ∈ Z i := by
  induction i generalizing Y with
  | zero => simp [pool]
  | succ i ih =>
    rw [pool]
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact hy z h
    apply S.mono (Nat.le_succ i)
    apply ih _ z h
    intro w hw
    obtain ⟨y,m,rfl⟩ := mem_image.mp hw
    simpa using S.comm i (U.inv_mem hx) (hy _ m)

theorem conj {x : G} (hx : x ∈ U) (j : ℕ) {Y : Finset G} (hy : ∀ y ∈ Y, y ∈ Z i)
    {y : G} (m : y ∈ Y) :
    ∃ z ∈ (pool x i Y)^((j+1)^i), z⁻¹*((x^j)⁻¹*y*x^j) ∈ Z 0 := by
  induction j generalizing i Y y with
  | zero =>
    cases i with
    | zero => exact ⟨1,one_mem_pow (pool_one _ _ _),by simpa using hy _ m⟩
    | succ i => exact ⟨y,by simp [pool,m],by simp⟩
  | succ j ih =>
    cases i with
    | zero => exact ⟨1,one_mem_pow (pool_one _ _ _),by
        simpa using S.normal 0 (U.pow_mem hx (j+1)) (hy _ m)⟩
    | succ i =>
      let f := fun z : G => x⁻¹*z*x*z⁻¹
      have low : ∀ a ∈ Y.image f, a ∈ Z i := by
        intro a ha
        obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        simpa [f] using S.comm i (U.inv_mem hx) (hy _ hb)
      obtain ⟨a,ma,ea⟩ := ih low (mem_image_of_mem f m)
      obtain ⟨b,mb,eb⟩ := ih hy m
      have ub := S.le _ (in_pow (S.pool_in hx hy) _ _ mb)
      refine ⟨a*b,?_,?_⟩
      · have inc : pool x i (Y.image f) ⊆ pool x (i+1) Y := by
          rw [pool]; exact subset_union_right
        apply pad (pool_one _ _ _) (mul_pow (Finset.pow_subset_pow_left inc ma) mb)
        rw [pow_succ _ i,pow_succ (j+1+1) i]
        rw [add_comm,← Nat.mul_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      · have h := S.times ea eb ub
        convert h using 2
        unfold f
        rw [pow_succ' x]
        group

theorem collect {x : G} (hx : x ∈ U) (hy : ∀ y ∈ X, y ∈ Z i)
    {z : G} (m : z ∈ X^n) :
    ∃ j ≤ n, ∃ w ∈ (pool x i (X.erase x))^(n*(n+1)^i), (x^j*w)⁻¹*z ∈ Z 0 := by
  let Y := pool x i (X.erase x)
  have one : (1:G) ∈ Y := pool_one _ _ _
  have sub : ∀ y ∈ X.erase x, y ∈ Z i := fun y h => hy y (mem_of_mem_erase h)
  induction n generalizing z with
  | zero =>
    simp at m
    exact ⟨0,le_rfl,1,one_mem_pow one,by simp [m]⟩
  | succ n ih =>
    rw [pow_succ'] at m
    obtain ⟨y,ey,v,ev,rfl⟩ := Finset.mem_mul.mp m
    obtain ⟨j,hj,w,mw,ew⟩ := ih ev
    have le : n*(n+1)^i ≤ n*(n+2)^i :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    by_cases h : y = x
    · subst y
      refine ⟨j+1,by omega,w,pad one mw (le.trans (Nat.mul_le_mul_right _ (by omega))),?_⟩
      simpa only [pow_succ' x,mul_assoc,mul_inv_rev,inv_mul_cancel_left] using ew
    obtain ⟨a,ma,ea⟩ := S.conj hx j sub (mem_erase.mpr ⟨h,ey⟩)
    have uw := S.le _ (in_pow (S.pool_in hx sub) _ _ mw)
    refine ⟨j,by omega,a*w,pad one (mul_pow ma mw) ?_,?_⟩
    · rw [Nat.succ_mul,add_comm _ ((n+1+1)^i)]
      exact Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) le
    have e : (x^j*a)⁻¹*(y*x^j) ∈ Z 0 := by
      simpa only [mul_assoc,mul_inv_rev] using ea
    rw [← mul_assoc (x^j)]
    apply chain (S.times e (show w⁻¹*w ∈ Z 0 by simp) uw)
    simpa only [mul_assoc,mul_inv_rev,inv_mul_cancel_left] using ew

def Count (I : Subgroup G) (X : Finset G) (d : ℕ) :=
  ∀ n : ℕ, ∃ F : Finset G, F.card ≤ (n+1)^d ∧
    ∀ z ∈ X^n, ∃ r ∈ F, r⁻¹*z ∈ I

theorem count (sub : ∀ x ∈ X, x ∈ Z i) (size : X.card ≤ b) :
    Count (Z 0) X (degree i b) := by
  induction i generalizing X b with
  | zero =>
    intro n
    exact ⟨{1},by simp [degree],fun z hz => ⟨1,by simp,by simpa using in_pow sub n _ hz⟩⟩
  | succ i ih =>
    suffices ∀ (h : ℕ) (B : Finset G), B.card ≤ h → ∀ {Y : Finset G} {d : ℕ},
        (∀ y ∈ Y, y ∈ Z (i+1)) → Y.card ≤ d → (∀ y ∈ Y, y ∈ Z i ∨ y ∈ B) →
        Count (Z 0) Y (level (i+1) (degree i) h d) by
      rw [degree]
      exact this b X size sub size fun _ hy => Or.inr hy
    intro h
    induction h with
    | zero =>
      intro B hb Y d low small hi
      have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero hb)
      rw [level]
      exact ih (fun y hy => (hi y hy).resolve_right (by simp [e])) small
    | succ h step =>
      intro B hb Y d low small hi
      by_cases existsBad : ∃ x ∈ Y, x ∉ Z i
      · obtain ⟨x,hx,bad⟩ := existsBad
        have E := (hi _ hx).resolve_left bad
        let V := pool x (i+1) (Y.erase x)
        have ux := S.le _ (low x hx)
        have rem : ∀ y ∈ Y.erase x, y ∈ Z (i+1) := fun y hy => low y (mem_of_mem_erase hy)
        have vs : V.card ≤ (i+1+1)*d+1 := (pool_size _ _ _).trans
          (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_succ _) (card_erase_le.trans small)) _)
        have top : ∀ y ∈ V, y ∈ Z i ∨ y ∈ B.erase x := by
          intro y hy
          rw [show V = _ from pool.eq_2 _ _ _] at hy
          rcases mem_union.mp hy with l|r
          · exact (hi y (mem_of_mem_erase l)).imp_right fun a =>
              mem_erase.mpr ⟨(mem_erase.mp l).1,a⟩
          left
          apply S.pool_in ux _ y r
          intro a ha
          obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
          simpa using S.comm i (U.inv_mem ux) (rem _ hz)
        have cv := step (B.erase x) (by rw [card_erase_of_mem E]; omega)
          (S.pool_in ux rem) vs top
        intro n
        obtain ⟨F,sz,cov⟩ := cv (n*(n+1)^(i+1))
        refine ⟨((range (n+1)).image (x^·))*F,card_mul_le.trans ?_,?_⟩
        · rw [level,pow_add,pow_one,pow_mul]
          apply Nat.mul_le_mul (card_image_le.trans (card_range _).le)
          apply sz.trans
          apply Nat.pow_le_pow_left
          apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n+1) (Nat.le_succ (i+1+1)))
          rw [pow_succ _ (i+1)]
          have a := Nat.one_le_pow (i+1) (n+1) (by omega)
          nlinarith
        intro z hz
        obtain ⟨j,hj,w,mw,ew⟩ := S.collect ux low hz
        obtain ⟨r,mr,er⟩ := cov _ mw
        exact ⟨x^j*r,mul_mem_mul (mem_image_of_mem _ (mem_range.mpr (by omega : j < n+1))) mr,
          chain (y := x^j*w) (by simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using er) ew⟩
      push Not at existsBad
      -- Use an empty exceptional alphabet at the next stage.
      have cv := step ∅ (by simp) (Y := Y) (d := (i+1+1)*d+1) low
        (small.trans (by nlinarith)) (fun y hy => Or.inl (existsBad y hy))
      intro n
      obtain ⟨F,sz,cov⟩ := cv n
      refine ⟨F,sz.trans (Nat.pow_le_pow_right (by omega) ?_),cov⟩
      rw [level]
      nlinarith


end Series

private theorem central_series {Q : Type*} [Group Q] {L : ℕ}
    (hc : Subgroup.upperCentralSeries Q L = ⊤) :
    Series ⊤ (Subgroup.upperCentralSeries Q) L := by
  refine ⟨hc, fun _ => le_top, Subgroup.upperCentralSeries_mono Q, ?_, ?_⟩
  · intro i x y _ hy
    exact (inferInstance : (Subgroup.upperCentralSeries Q i).Normal).conj_mem' y hy x
  intro i x y _ hy
  simpa only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc] using
    (Subgroup.upperCentralSeries Q i).inv_mem
      (Subgroup.mem_upperCentralSeries_succ_iff.mp hy x)

theorem coarse {Q : Type*} [Group Q] {L : ℕ}
    (hc : Subgroup.upperCentralSeries Q L = ⊤)
    {T : Set Q} (h1 : 1 ∈ T) {r : ℕ} (hr : 1 ≤ r) {k : ℝ}
    (hap : IsApproximateSubgroup k (T^(4*r))) {m : ℕ} (hm : r ≤ m) :
    CovBySMul Q (2 ^ degree L ⌈k⌉₊ * ((m : ℝ) / r)^degree L ⌈k⌉₊) (T^m) (T^(4*r)) := by
  classical
  obtain ⟨X, hs, hx⟩ := hap.sq_covBySMul
  rw [smul_eq_mul] at hx
  have hsize : X.card ≤ ⌈k⌉₊ := by exact_mod_cast hs.trans (Nat.le_ceil k)
  have sub : ∀ x ∈ X, x ∈ Subgroup.upperCentralSeries Q L := by simp [hc]
  obtain ⟨F, hf, he⟩ := (central_series hc).count sub hsize (m/r)
  refine ⟨F, ?_, ?_⟩
  · have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    have hh : ((m/r : ℕ) : ℝ) ≤ (m : ℝ) / r := by
      apply (le_div_iff₀ hr').mpr
      exact_mod_cast Nat.div_mul_le_self m r
    have hu : (1 : ℝ) ≤ (m : ℝ) / r := (one_le_div hr').mpr (by exact_mod_cast hm)
    rw [← _root_.mul_pow]
    apply (Nat.cast_le (α := ℝ) |>.mpr hf).trans
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [smul_eq_mul]
  have hp := Set.pow_subset_pow_mul_of_sq_subset_mul hx (Nat.succ_ne_zero (m/r))
  rw [← pow_mul, Nat.succ_sub_one, ← Finset.coe_pow] at hp
  have hi : m ≤ 4*r*(m/r+1) := by
    have hv := Nat.mod_lt m hr
    have he := Nat.mod_add_div m r
    nlinarith
  apply ((Set.pow_subset_pow_right h1 hi).trans hp).trans
  rintro _ ⟨z, hz, u, hu, rfl⟩
  obtain ⟨v, hv, hvz⟩ := he z hz
  rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot, inv_mul_eq_one] at hvz
  exact ⟨z, hvz ▸ hv, u, hu, rfl⟩

end NilCount


/-- 所需的群结构结论。H 的各陪集有短代表，商映射消去 H 中的顶点稳定子。 -/
def StructureBound : Prop :=
  ∀ k : ℝ, 1 ≤ k → ∃ R L : ℕ, 0 < R ∧ 0 < L ∧
    ∀ {V : Type u} (G : SimpleGraph V) (o : V), Admissible G →
      ∀ r : ℕ, R ≤ r → IsApproximateSubgroup k (movers G o (2*r)) →
      ∃ (H : Subgroup (G ≃g G)) (Q : Type) (_ : Group Q) (f : H →* Q)
        (F : Finset (G ≃g G)), Function.Surjective f ∧
        F.card ≤ L ∧ (F : Set (G ≃g G)) ⊆ movers G o 1 ^ L ∧
        (∀ x : G ≃g G, ∃ y ∈ F, y⁻¹*x ∈ H) ∧
        (∀ x y : H, x.val o = y.val o → f x = f y) ∧
        (∀ x : H, f x = 1 → x.val ∈ movers G o 1 ^ (L*r)) ∧
        Subgroup.upperCentralSeries Q L = ⊤


/-- 只要求一个离散商。单位球像有限，核中元素将基点移动有界距离。 -/
def OpenBound : Prop :=
  ∀ k : ℝ, 1 ≤ k → ∃ R L : ℕ, 0 < R ∧
    ∀ {V : Type u} (G : SimpleGraph V) (o : V), Admissible G →
      ∀ r : ℕ, R ≤ r → IsApproximateSubgroup k (movers G o (2*r)) →
      ∃ (D : Type) (_ : Group D) (p : (G ≃g G) →* D), Function.Surjective p ∧
        (p '' movers G o 1).Finite ∧
        (∀ x, p x = 1 → x ∈ movers G o 1 ^ (L*r))

namespace Sections
variable {A D : Type*} [Group A] [Group D] {S : Set A} {L r : ℕ}

private lemma short_cover (hs : 1 ∈ S) (hg : ∀ x : A, ∃ n : ℕ, x ∈ S^n)
    (p : A →* D) (U : Subgroup D) (hr : L ≤ 2*r)
    (hfin : (QuotientGroup.mk (s := U) '' (p '' (S^(2*r)))).Finite)
    (hcard : (QuotientGroup.mk (s := U) '' (p '' (S^(2*r)))).ncard ≤ L) :
    ∃ F : Finset A, F.card ≤ L ∧ (F : Set A) ⊆ S^L ∧
      ∀ x : A, ∃ y ∈ F, y⁻¹*x ∈ U.comap p := by
  classical
  let f : A → D ⧸ U := fun x => QuotientGroup.mk (p x)
  let C (i : ℕ) := f '' (S^i)
  have mono : Monotone C := fun _ _ h => Set.image_mono (Set.pow_subset_pow_right hs h)
  have fin : (C (2*r)).Finite := by
    simpa only [C,f, Set.image_image] using hfin
  rw [Set.image_image] at hcard
  have hc : (C (2*r)).ncard ≤ L := hcard
  have step : ∃ i < L, C (i+1) ⊆ C i := by
    by_contra! hn
    have more (i : ℕ) (hi : i ≤ L) : i < (C i).ncard := by
      induction i with
      | zero =>
        exact (Set.ncard_pos (fin.subset (mono (Nat.zero_le _)))).mpr
          ⟨_,Set.mem_image_of_mem f (Set.one_mem_pow hs)⟩
      | succ i ih =>
        have ss : C i ⊂ C (i+1) := ⟨mono (Nat.le_succ _), hn i hi⟩
        exact lt_of_le_of_lt (ih (by omega)) (Set.ncard_lt_ncard ss (fin.subset (mono (hi.trans hr))))
    exact (more L le_rfl).not_ge ((Set.ncard_le_ncard (mono hr) fin).trans hc)
  obtain ⟨i,hi,hstep⟩ := step
  have inside (n : ℕ) : C n ⊆ C i := by
    induction n with
    | zero => exact mono (Nat.zero_le _)
    | succ n ih =>
      rintro _ ⟨x,hx,rfl⟩
      rw [pow_succ'] at hx
      obtain ⟨a,ha,b,hb,rfl⟩ := hx
      obtain ⟨y,hy,he⟩ := ih (Set.mem_image_of_mem f hb)
      apply hstep
      refine ⟨a*y,by rw [pow_succ']; exact Set.mul_mem_mul ha hy,?_⟩
      have hyb : (p y)⁻¹*p b ∈ U := QuotientGroup.eq.mp he
      apply QuotientGroup.eq.mpr
      simpa only [map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left] using hyb
  have pick : ∀ z : C i, ∃ x ∈ S^i, f x = z.val := fun z => z.property
  choose w hw he using pick
  have fi := fin.subset (mono (hi.le.trans hr))
  letI : Fintype (C i) := fi.fintype
  refine ⟨Finset.univ.image w, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact (Set.ncard_le_ncard (mono (hi.le.trans hr)) fin).trans hc
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact Set.pow_subset_pow_right hs hi.le (hw z)
  intro x
  obtain ⟨n,hn⟩ := hg x
  let z : C i := ⟨f x, inside n (Set.mem_image_of_mem _ hn)⟩
  refine ⟨w z, Finset.mem_image_of_mem _ (Finset.mem_univ z), ?_⟩
  change p ((w z)⁻¹*x) ∈ U
  rw [map_mul, map_inv]
  exact QuotientGroup.eq.mp (he z)

end Sections

open Sections

private lemma image_pow_finite {A D : Type*} [Group A] [Group D] {p : A →* D} {S : Set A}
    (h : (p '' S).Finite) (n : ℕ) : (p '' (S^n)).Finite := by
  classical
  rw [Set.image_pow, ← h.coe_toFinset, ← Finset.coe_pow]
  exact Finset.finite_toSet _

theorem structure_of_open (op : OpenBound.{u}) (disc : DiscreteStructure)
    (kill : KillSubgroups) : StructureBound.{u} := by
  classical
  intro k hk
  obtain ⟨R,J,hR,model⟩ := op k hk
  obtain ⟨L,hL,structureD⟩ := disc k hk
  obtain ⟨M,killQ⟩ := kill L (k^(4*(2*L+1)-1)) (one_le_pow₀ hk)
  let a := 2*L+1
  let B := a*(4*M) + (8+J) + L
  have hLB : L ≤ B := Nat.le_add_left _ _
  refine ⟨R+L,B,by omega,by omega,?_⟩
  intro V G o h r hr happ
  have hr' : 0 < r := by omega
  let S := movers G o 1
  have hs : 1 ∈ S := by change G.edist o o ≤ ↑(1 : ℕ); simp
  have hi : S⁻¹ = S := mover_inv h o _
  have gen (x : G ≃g G) : ∃ n : ℕ, x ∈ S^n := by
    obtain ⟨w,hw⟩ := h.1.exists_walk_length_eq_edist o (x o)
    refine ⟨w.length+1,?_⟩
    unfold S
    rw [mover_pow h o (Nat.succ_pos _)]
    change G.edist o (x o) ≤ ↑(w.length+1)
    rw [← hw]
    exact_mod_cast Nat.le_succ _
  obtain ⟨D,inst,p,hp,fin,ker⟩ := model G o h r (by omega) happ
  rw [← mover_pow h o (show 0 < 2*r by omega)] at happ
  have fin' := image_pow_finite (S := S) fin (2*r)
  obtain ⟨U,Q,inst',q,hq,hcls,hker,hcard⟩ := structureD D _ fin' (happ.image p)
  let H := U.comap p
  obtain ⟨F,hF,hsub,hcov⟩ := short_cover hs gen p U (by omega) (fin'.image _) hcard
  let g : H →* U := (p.comp H.subtype).codRestrict U (fun x => x.property)
  let f := q.comp g
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨z,rfl⟩ := hq y
    obtain ⟨x,hx⟩ := hp z.val
    have hxu : x ∈ H := show p x ∈ U from by rw [hx]; exact z.property
    exact ⟨⟨x,hxu⟩, congrArg q (show g ⟨x,hxu⟩ = z from Subtype.ext hx)⟩
  have bound (x : H) (hx : f x = 1) : x.val ∈ S^(8*r+J*r) := by
    have hqk := hker (g x) hx
    change p x.val ∈ (p '' (S^(2*r)))^4 at hqk
    rw [← Set.image_pow, ← pow_mul, show 2*r*4 = 8*r by ring] at hqk
    obtain ⟨y,hy,hey⟩ := hqk
    have hxy := ker (y⁻¹*x.val) (by rw [map_mul,map_inv,hey,inv_mul_cancel])
    rw [pow_add]
    exact ⟨_,hy,_,hxy,mul_inv_cancel_left _ _⟩
  let A := (f '' cut S H a)^(4*r)
  have ha : IsApproximateSubgroup (k^(4*(2*L+1)-1)) A :=
    quotient_approx hs hi happ hsub hcov f
  have fa : A.Finite := by
    have hh : (g '' cut S H (a*(4*r))).Finite := by
      apply ((image_pow_finite (S := S) fin (a*(4*r))).preimage U.subtype_injective.injOn).subset
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
    apply (hh.image q).subset
    rw [Set.image_image]
    unfold A
    rw [← Set.image_pow]
    exact Set.image_mono (cut_pow S H a (4*r))
  have genA : Subgroup.closure A = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := hf y
    obtain ⟨n,hn⟩ := gen x.val
    have hn' : x ∈ cut S H a ^ n := cut_subset hs hi hsub hcov n hn
    have hw : f x ∈ (f '' cut S H a)^n := by
      rw [← Set.image_pow]
      exact Set.mem_image_of_mem f hn'
    have he : 1 ∈ f '' cut S H a := ⟨1,one_cut hs _ _,map_one f⟩
    have sub : (f '' cut S H a) ⊆ A := by
      simpa only [pow_one] using Set.pow_subset_pow_right he (show 1 ≤ 4*r by omega)
    have hi' : f '' cut S H a ⊆ (Subgroup.closure A : Set Q) :=
      sub.trans Subgroup.subset_closure
    exact Subgroup.pow_subset hi' hw
  obtain ⟨I,hn,hI,hkill⟩ := killQ Q hcls A fa ha genA
  let π := QuotientGroup.mk' I
  have onto : Function.Surjective π := QuotientGroup.mk'_surjective _
  refine ⟨H,Q ⧸ I,inferInstance,π.comp f,F,onto.comp hf,hF.trans hLB,
    hsub.trans (Set.pow_subset_pow_right hs hLB),hcov,?_,?_,?_⟩
  · intro x y hxy
    change π (f x) = π (f y)
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
    apply (QuotientGroup.eq_one_iff (N := I) _).mpr
    apply hkill
    intro n
    have hxyo : (x.val⁻¹*y.val) o = o := by rw [RelIso.mul_apply,← hxy,RelIso.inv_apply_self]
    have hpow : ((x.val⁻¹*y.val)^n) o = o := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ,RelIso.mul_apply,hxyo,ih]
    have ht : (x⁻¹*y)^n ∈ cut S H a := by
      change ((x.val⁻¹*y.val)^n) ∈ movers G o 1 ^ a
      rw [mover_pow h o (by unfold a; omega : 0 < a)]
      change G.edist o (((x.val⁻¹*y.val)^n) o) ≤ ↑a
      simp [hpow]
    rw [← map_pow]
    have he : 1 ∈ f '' cut S H a := ⟨1,one_cut hs _ _,map_one f⟩
    exact Set.pow_subset_pow_right he (show 1 ≤ 4*r by omega)
      (by rw [pow_one]; exact Set.mem_image_of_mem f ht)
  · intro x hx
    have hx' : f x ∈ I := (QuotientGroup.eq_one_iff (N := I) _).mp hx
    have hw := hI hx'
    unfold A at hw
    rw [← pow_mul, ← Set.image_pow] at hw
    obtain ⟨y,hy,he⟩ := hw
    have hz := bound (y⁻¹*x) (by rw [map_mul,map_inv,he,inv_mul_cancel])
    have hy' : y.val ∈ S^(a*(4*r*M)) := cut_pow S H _ _ hy
    apply Set.pow_subset_pow_right hs
      (show a*(4*r*M)+(8*r+J*r) ≤ B*r by unfold B; nlinarith)
    rw [pow_add]
    exact ⟨_,hy',_,hz,mul_inv_cancel_left _ _⟩
  apply top_unique
  have hs' := Subgroup.upperCentralSeries.map onto L
  rw [hcls, Subgroup.map_top_of_surjective _ onto] at hs'
  exact hs'.trans (Subgroup.upperCentralSeries_mono _ hLB)

/-- 只涉及有界幂零类、有限对称生成集的多项式覆盖问题。 -/
def NilEstimate (sharp : Prop) : Prop :=
  ∀ (L : ℕ) (k : ℝ), 1 ≤ k → ∃ (R : ℕ) (C : ℝ), 0 < C ∧
    ∀ (Q : Type u) [Group Q], Subgroup.upperCentralSeries Q L = ⊤ →
      ∀ T : Set Q, T.Finite → 1 ∈ T → T⁻¹ = T →
        ∀ r : ℕ, 1 ≤ r → R ≤ r → IsApproximateSubgroup k (T^(4*r)) →
          Subgroup.closure (T^(4*r)) = ⊤ →
          ∃ e : ℕ, (sharp → (r : ℝ)^e ≤ C * (T^(4*r)).ncard) ∧
            ∀ m : ℕ, r ≤ m → CovBySMul Q (C * ((m : ℝ) / r)^e) (T^m) (T^(4*r))

open Sections

private lemma quotient_volume (h : Admissible G) (o : V) {H : Subgroup (G ≃g G)}
    {Q : Type*} [Group Q] (f : H →* Q) (hs : ∀ x y : H, x.val o = y.val o → f x = f y)
    {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    ((f '' cut (movers G o 1) H a)^n).Finite ∧
      ((f '' cut (movers G o 1) H a)^n).ncard ≤ ballSize G o (a*n) := by
  classical
  have pick (v : V) : ∃ q : Q, ∀ x : H, x.val o = v → f x = q := by
    by_cases he : ∃ y : H, y.val o = v
    · obtain ⟨y, hy⟩ := he
      exact ⟨f y, fun x hx => hs x y (hx.trans hy.symm)⟩
    exact ⟨1, fun x hx => (he ⟨x, hx⟩).elim⟩
  choose p hp using pick
  rw [← Set.image_pow]
  have hh : f '' (cut (movers G o 1) H a ^ n) ⊆ p '' {v | G.edist o v ≤ ↑(a*n)} := by
    rintro _ ⟨x, hx, rfl⟩
    have hw : x.val ∈ movers G o 1 ^ (a*n) := cut_pow _ _ a n hx
    rw [mover_pow h o (Nat.mul_pos ha hn)] at hw
    exact ⟨_, hw, (hp _ x rfl).symm⟩
  have fin := ball_fin h o (a*n)
  exact ⟨(fin.image p).subset hh, (Set.ncard_le_ncard hh (fin.image p)).trans
    (Set.ncard_image_le fin)⟩

theorem rough_estimate : NilEstimate.{u} False := by
  intro L k hk
  refine ⟨0, 2 ^ NilCount.degree L ⌈k⌉₊, by positivity, ?_⟩
  intro Q inst hc T _ h1 _ r hr _ ha _
  exact ⟨_, False.elim, fun m hm => NilCount.coarse hc h1 hr ha hm⟩

theorem uniform_of_structure {sharp : Prop} (structureBound : StructureBound.{u}) (nil : NilEstimate.{0} sharp) :
    UniformScale.{u} sharp := by
  intro K hK
  have hk3 : 1 ≤ K^3 := one_le_pow₀ hK
  obtain ⟨R, L, hR, hL, model⟩ := structureBound (K^3) hk3
  obtain ⟨R', C, hC, hnil⟩ := nil L ((K^3)^(4*(2*L+1)-1)) (one_le_pow₀ hk3)
  let W := (K^3)^(5*L+2-1) * K
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hW : 0 < W := by unfold W; positivity
  refine ⟨R+R', ↑L * C * W, by omega, by positivity, ?_⟩
  intro V G o h r hr ht
  have hr0 : 0 < r := by omega
  have happ := approx_movers h o hK ht
  obtain ⟨H, Q, inst, f, F, hf, hF, hsub, hcov, hstab, hker, hclass⟩ :=
    model G o h r (by omega) happ
  let S := movers G o 1
  let T := f '' cut S H (2*L+1)
  have hs : 1 ∈ S := by change G.edist o o ≤ ↑(1 : ℕ); simp
  have hi : S⁻¹ = S := mover_inv h o 1
  have ht1 : 1 ∈ T := ⟨1, one_cut hs _ _, map_one f⟩
  have hti : T⁻¹ = T := by unfold T; rw [← Set.image_inv, inv_cut hi]
  have htf : T.Finite := by
    simpa only [pow_one] using (quotient_volume h o f hstab (a := 2*L+1) (by omega)
      (n := 1) (by decide)).1
  rw [← mover_pow h o (show 0 < 2*r by omega)] at happ
  have hq := quotient_approx hs hi happ hsub hcov f
  have gen (x : G ≃g G) : ∃ n : ℕ, x ∈ S^n := by
    obtain ⟨w,hw⟩ := h.1.exists_walk_length_eq_edist o (x o)
    refine ⟨w.length+1,?_⟩
    unfold S
    rw [mover_pow h o (Nat.succ_pos _)]
    change G.edist o (x o) ≤ ↑(w.length+1)
    rw [← hw]
    exact_mod_cast Nat.le_succ _
  let a₀ := 2*L+1
  let A := T^(4*r)
  have genA : Subgroup.closure A = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := hf y
    obtain ⟨n,hn⟩ := gen x.val
    have hn' : x ∈ cut S H a₀ ^ n := cut_subset hs hi hsub hcov n hn
    have hw : f x ∈ (f '' cut S H a₀)^n := by
      rw [← Set.image_pow]
      exact Set.mem_image_of_mem f hn'
    have he : 1 ∈ f '' cut S H a₀ := ⟨1,one_cut hs _ _,map_one f⟩
    have sub : (f '' cut S H a₀) ⊆ A := by
      simpa only [pow_one] using Set.pow_subset_pow_right he (show 1 ≤ 4*r by omega)
    have hi' : f '' cut S H a₀ ⊆ (Subgroup.closure A : Set Q) :=
      sub.trans Subgroup.subset_closure
    exact Subgroup.pow_subset hi' hw
  obtain ⟨e, he, cover⟩ := hnil Q hclass T htf ht1 hti r hr0 (by omega) hq genA
  let a := (2*L+1)*(4*r)+L*r
  have ha : 0 < a := by unfold a; positivity
  have hle : a ≤ 2*r*(5*L+2) := by unfold a; nlinarith
  have hlarge : (ballSize G o a : ℝ) ≤ W * ballSize G o r := by
    have hc := grow_cover hs happ (by omega : 1 ≤ 5*L+2) hle
    rw [mover_pow h o ha, mover_pow h o (show 0 < 2*r by omega)] at hc
    have h2 : (ballSize G o (2*r) : ℝ) ≤ K * ballSize G o r :=
      (Nat.cast_le.mpr (size_mono h o (show 2*r ≤ 3*r by omega))).trans ht
    exact (disk_of_cover h o hc).trans
      ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  refine ⟨e, ?_, ?_⟩
  · intro sharpProof
    have hb : (T^(4*r)).ncard ≤ ballSize G o a :=
      (quotient_volume h o f hstab (a := 2*L+1) (by omega) (n := 4*r) (by omega)).2.trans
        (size_mono h o (Nat.le_add_right _ _))
    have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
    calc
      _ ≤ C * (T^(4*r)).ncard := he sharpProof
      _ ≤ C * (W * ballSize G o r) :=
        mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hb).trans hlarge) hC.le
      _ ≤ L * (C * (W * ballSize G o r)) := le_mul_of_one_le_left (by positivity) hl
      _ = _ := by ring
  intro m hm
  have hm0 := hr0.trans_le hm
  have hu := lift_cover hs hi hsub hcov f hf hker hm0 (cover m hm)
  rw [mover_pow h o hm0, mover_pow h o ha] at hu
  calc
    _ ≤ (F.card : ℝ) * (C * ((m : ℝ) / r)^e) * ballSize G o a := disk_of_cover h o hu
    _ ≤ (L : ℝ) * (C * ((m : ℝ) / r)^e) * (W * ballSize G o r) := by gcongr
    _ = _ := by ring

theorem from_structure_and_nil
    (s₁ : StructureBound.{u}) (s₂ : StructureBound.{v}) (s₃ : StructureBound.{w})
    (n₂ : NilEstimate.{0} True) :
    type_of% @OMA.S_mo_514593.main.{u,v,w} :=
  from_uniform_scale (uniform_of_structure s₁ rough_estimate) (uniform_of_structure s₂ n₂)
    (uniform_of_structure s₃ rough_estimate)

end OMA.S_mo_514593

/- Adapted from https://github.com/mbucic4/Nearly-spanning-Lovasz
   Apache 2.0. Combined modules. Increased trapping length to cover fourth powers. -/
namespace Lovasz.BGT
def conjSet {G : Type*} [Group G] (S B : Set G) : Set G := {x | ∃ s ∈ S, ∃ b ∈ B, x = b⁻¹ * s * b}
end Lovasz.BGT

/- UltraFiniteTransfer -/
/-!
# Algebraic ultraproducts of groups and transfer of internal sets

Let `U` be an ultrafilter on `ℕ` and `G n` a sequence of groups.  The algebraic ultraproduct is the
quotient of the ordinary product group `∀ n, G n` by the normal subgroup `nullSubgroup U` of
sequences that are eventually `1` along `U`.  A family of sets `S n ⊆ G n` has the *internal
interpretation* `internal U S`: the class of `x` lies in it iff `x n ∈ S n` for `U`-almost all `n`.

This file proves, directly and without first-order syntax:

* `mk_eq_mk_iff`: equality in the ultraproduct is eventual coordinatewise equality;
* `mk_mem_internal_iff`: membership in an internal set is independent of representatives;
* transfer of nonemptiness, inclusion, products, inverses, fixed powers, complements, finite
  intersections and unions, singletons, translates, and preimages under coordinatewise maps
  (in particular under fixed powers `g ↦ g ^ i`);
* transfer of a fixed finite cover by translates, and the resulting cardinality bound in the
  finite coordinates (`eventually_ncard_le_of_subset_translates`);
* an example of transferring a trapping test (`power_trapping_test_transfer`);
* countable saturation for internal sets along a nonprincipal ultrafilter, proved by an explicit
  diagonal argument (`internal_countable_fip_nonempty`).
-/

noncomputable section

open Filter
open scoped Pointwise

namespace Lovasz.Ultra

variable {G : ℕ → Type*} [∀ n, Group (G n)] (U : Ultrafilter ℕ)

/-- Sequences that are eventually `1` along `U`. -/
def nullSubgroup : Subgroup (∀ n, G n) where
  carrier := {x | ∀ᶠ n in U, x n = 1}
  one_mem' := Eventually.of_forall fun _ => rfl
  mul_mem' {a b} ha hb := (ha.and hb).mono fun n h => by simp [h.1, h.2]
  inv_mem' {a} ha := ha.mono fun n h => by simp [h]

instance nullSubgroup_normal : (nullSubgroup (G := G) U).Normal where
  conj_mem x hx g := hx.mono fun n h => by simp [h]

/-- The algebraic ultraproduct of the groups `G n` along `U`. -/
abbrev UProd := (∀ n, G n) ⧸ nullSubgroup (G := G) U

variable {U}

/-- The class of a sequence in the ultraproduct. -/
abbrev mk (x : ∀ n, G n) : UProd (G := G) U := QuotientGroup.mk x

lemma mk_eq_mk_iff (x y : ∀ n, G n) : mk (U := U) x = mk y ↔ ∀ᶠ n in U, x n = y n := by
  rw [QuotientGroup.eq]
  change (∀ᶠ n in U, (x⁻¹ * y) n = 1) ↔ _
  simp [inv_mul_eq_one]

lemma mk_surjective : Function.Surjective (mk (G := G) (U := U)) :=
  QuotientGroup.mk_surjective

@[simp] lemma mk_mul (x y : ∀ n, G n) : mk (U := U) (x * y) = mk x * mk y := rfl

@[simp] lemma mk_inv (x : ∀ n, G n) : mk (U := U) x⁻¹ = (mk x)⁻¹ := rfl

@[simp] lemma mk_one : mk (U := U) (1 : ∀ n, G n) = 1 := rfl

@[simp] lemma mk_pow (x : ∀ n, G n) (j : ℕ) : mk (U := U) (x ^ j) = mk x ^ j := rfl

variable (U)

/-- The internal set determined by the family `S n ⊆ G n`. -/
def internal (S : ∀ n, Set (G n)) : Set (UProd (G := G) U) :=
  {q | ∃ x : ∀ n, G n, mk x = q ∧ ∀ᶠ n in U, x n ∈ S n}

variable {U}

@[simp] lemma mk_mem_internal_iff (S : ∀ n, Set (G n)) (x : ∀ n, G n) :
    mk x ∈ internal U S ↔ ∀ᶠ n in U, x n ∈ S n := by
  constructor
  · rintro ⟨y, hy, hS⟩
    rw [mk_eq_mk_iff] at hy
    exact (hy.and hS).mono fun n h => h.1 ▸ h.2
  · exact fun h => ⟨x, rfl, h⟩

/-! ### First transfer lemmas -/

open Classical in
/-- A choice of an element of `S n` whenever it is nonempty, and `1` otherwise. -/
noncomputable def pick (S : ∀ n, Set (G n)) : ∀ n, G n :=
  fun n => if h : (S n).Nonempty then h.some else 1

lemma pick_mem {S : ∀ n, Set (G n)} {n : ℕ} (h : (S n).Nonempty) : pick S n ∈ S n := by
  simp [pick, h, h.some_mem]

lemma internal_nonempty_iff (S : ∀ n, Set (G n)) :
    (internal U S).Nonempty ↔ ∀ᶠ n in U, (S n).Nonempty := by
  constructor
  · rintro ⟨q, x, -, hx⟩
    exact hx.mono fun n h => ⟨x n, h⟩
  · intro h
    exact ⟨mk (pick S), (mk_mem_internal_iff _ _).2 (h.mono fun n hn => pick_mem hn)⟩

lemma internal_subset_iff (S T : ∀ n, Set (G n)) :
    internal U S ⊆ internal U T ↔ ∀ᶠ n in U, S n ⊆ T n := by
  constructor
  · intro h
    by_contra hne
    have hbad : ∀ᶠ n in U, (S n \ T n).Nonempty := by
      rw [← Ultrafilter.eventually_not] at hne
      exact hne.mono fun n hn => by
        rw [Set.not_subset] at hn
        obtain ⟨a, ha, hb⟩ := hn
        exact ⟨a, ha, hb⟩
    set x := pick (fun n => S n \ T n)
    have hx : ∀ᶠ n in U, x n ∈ S n \ T n := hbad.mono fun n hn => pick_mem hn
    have hxT := (mk_mem_internal_iff T x).1
      (h ((mk_mem_internal_iff S x).2 (hx.mono fun n hn => hn.1)))
    have := (hx.and hxT).exists
    obtain ⟨n, hn1, hn2⟩ := this
    exact hn1.2 hn2
  · intro h q hq
    obtain ⟨x, rfl, hx⟩ := hq
    exact (mk_mem_internal_iff _ _).2 ((h.and hx).mono fun n hn => hn.1 hn.2)

lemma internal_eq_iff (S T : ∀ n, Set (G n)) :
    internal U S = internal U T ↔ ∀ᶠ n in U, S n = T n := by
  rw [Set.Subset.antisymm_iff, internal_subset_iff, internal_subset_iff, ← eventually_and]
  exact eventually_congr (Eventually.of_forall fun n => Set.Subset.antisymm_iff.symm)

lemma internal_mul (S T : ∀ n, Set (G n)) :
    internal U (fun n => S n * T n) = internal U S * internal U T := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective q
  rw [mk_mem_internal_iff]
  constructor
  · intro h
    classical
    set a : ∀ n, G n := fun n =>
      if hn : x n ∈ S n * T n then (Set.mem_mul.1 hn).choose else x n
    set b : ∀ n, G n := fun n =>
      if hn : x n ∈ S n * T n then (Set.mem_mul.1 hn).choose_spec.2.choose else 1
    have hab : a * b = x := by
      funext n
      simp only [Pi.mul_apply, a, b]
      split_ifs with hn
      · exact (Set.mem_mul.1 hn).choose_spec.2.choose_spec.2
      · simp
    refine ⟨mk a, (mk_mem_internal_iff _ _).2 ?_, mk b, (mk_mem_internal_iff _ _).2 ?_, ?_⟩
    · exact h.mono fun n hn => by
        simp only [a, dif_pos hn]
        exact (Set.mem_mul.1 hn).choose_spec.1
    · exact h.mono fun n hn => by
        simp only [b, dif_pos hn]
        exact (Set.mem_mul.1 hn).choose_spec.2.choose_spec.1
    · show mk a * mk b = mk x
      rw [← mk_mul, hab]
  · rintro ⟨q₁, hq₁, q₂, hq₂, hq⟩
    obtain ⟨a, rfl⟩ := mk_surjective q₁
    obtain ⟨b, rfl⟩ := mk_surjective q₂
    change mk a * mk b = mk x at hq
    rw [← mk_mul, mk_eq_mk_iff] at hq
    rw [mk_mem_internal_iff] at hq₁ hq₂
    exact ((hq₁.and hq₂).and hq).mono fun n hn => hn.2 ▸ Set.mul_mem_mul hn.1.1 hn.1.2

lemma internal_inv (S : ∀ n, Set (G n)) :
    internal U (fun n => (S n)⁻¹) = (internal U S)⁻¹ := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective q
  rw [Set.mem_inv, ← mk_inv, mk_mem_internal_iff, mk_mem_internal_iff]
  rfl

lemma internal_one : internal U (fun n => (1 : Set (G n))) = 1 := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective q
  rw [mk_mem_internal_iff, Set.mem_one, ← mk_one, mk_eq_mk_iff]
  rfl

/-- Fixed powers of internal sets are internal. -/
lemma internal_pow (S : ∀ n, Set (G n)) (j : ℕ) :
    internal U (fun n => S n ^ j) = internal U S ^ j := by
  induction j with
  | zero => simpa using internal_one
  | succ j ih =>
    simp only [pow_succ]
    rw [internal_mul, ih]

lemma internal_compl (S : ∀ n, Set (G n)) :
    internal U (fun n => (S n)ᶜ) = (internal U S)ᶜ := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective q
  rw [Set.mem_compl_iff, mk_mem_internal_iff, mk_mem_internal_iff]
  exact Ultrafilter.eventually_not

lemma internal_univ : internal U (fun n => (Set.univ : Set (G n))) = Set.univ := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective q
  simp

lemma internal_inter (S T : ∀ n, Set (G n)) :
    internal U (fun n => S n ∩ T n) = internal U S ∩ internal U T := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective q
  simp only [Set.mem_inter_iff, mk_mem_internal_iff]
  exact eventually_and

lemma internal_union (S T : ∀ n, Set (G n)) :
    internal U (fun n => S n ∪ T n) = internal U S ∪ internal U T := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective q
  simp only [Set.mem_union, mk_mem_internal_iff]
  exact Ultrafilter.eventually_or

lemma internal_biInter_finset {ι : Type*} (s : Finset ι) (S : ι → ∀ n, Set (G n)) :
    internal U (fun n => ⋂ i ∈ s, S i n) = ⋂ i ∈ s, internal U (S i) := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective q
  simp only [Set.mem_iInter, mk_mem_internal_iff]
  exact eventually_all_finset s

lemma internal_biUnion_finset {ι : Type*} (s : Finset ι) (S : ι → ∀ n, Set (G n)) :
    internal U (fun n => ⋃ i ∈ s, S i n) = ⋃ i ∈ s, internal U (S i) := by
  rw [← compl_compl (internal U fun n => ⋃ i ∈ s, S i n), ← internal_compl]
  simp only [Set.compl_iUnion]
  rw [internal_biInter_finset]
  simp only [internal_compl, ← Set.compl_iUnion, compl_compl]

lemma internal_singleton (t : ∀ n, G n) :
    internal U (fun n => ({t n} : Set (G n))) = {mk t} := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective q
  simp only [mk_mem_internal_iff, Set.mem_singleton_iff, mk_eq_mk_iff]

/-- Left translates of internal sets are internal. -/
lemma internal_translate (t : ∀ n, G n) (S : ∀ n, Set (G n)) :
    internal U (fun n => {t n} * S n) = {mk t} * internal U S := by
  rw [internal_mul, internal_singleton]

/-- Preimages of internal sets under coordinatewise maps are internal. -/
lemma preimage_internal (f : ∀ n, G n → G n) (F : UProd (G := G) U → UProd (G := G) U)
    (hF : ∀ x, F (mk x) = mk fun n => f n (x n)) (S : ∀ n, Set (G n)) :
    F ⁻¹' internal U S = internal U (fun n => f n ⁻¹' S n) := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective q
  rw [Set.mem_preimage, hF, mk_mem_internal_iff, mk_mem_internal_iff]
  rfl

/-- Preimages of internal sets under a fixed power map are internal. -/
lemma preimage_pow_internal (i : ℕ) (S : ∀ n, Set (G n)) :
    (fun q : UProd (G := G) U => q ^ i) ⁻¹' internal U S =
      internal U (fun n => (fun g : G n => g ^ i) ⁻¹' S n) :=
  preimage_internal (fun _ g => g ^ i) _ (fun x => (mk_pow x i).symm) S

/-! ### Finite covers by translates -/

/-- A fixed finite cover by translates transfers in both directions. -/
lemma internal_subset_translates_iff {r : ℕ} (t : Fin r → ∀ n, G n) (A B : ∀ n, Set (G n)) :
    internal U A ⊆ ⋃ i, {mk (t i)} * internal U B ↔
      ∀ᶠ n in U, A n ⊆ ⋃ i, {t i n} * B n := by
  have h : internal U (fun n => ⋃ i, {t i n} * B n) = ⋃ i, {mk (t i)} * internal U B := by
    have := internal_biUnion_finset (U := U) Finset.univ (fun i n => {t i n} * B n)
    simp only [Finset.mem_univ, Set.iUnion_true] at this
    rw [this]
    simp only [internal_translate]
  rw [← h, internal_subset_iff]

/-- In a finite group, a set covered by `r` left translates of `B` has at most `r * |B|`
elements. -/
lemma ncard_le_of_subset_translates {K : Type*} [Group K] [Finite K] {r : ℕ} (t : Fin r → K)
    {A B : Set K} (h : A ⊆ ⋃ i, {t i} * B) : A.ncard ≤ r * B.ncard := by
  calc A.ncard ≤ (⋃ i, {t i} * B).ncard := Set.ncard_le_ncard h
    _ ≤ ∑ i, ({t i} * B).ncard := Set.ncard_iUnion_le_of_fintype _
    _ = ∑ _i : Fin r, B.ncard := by
        congr 1; ext i
        rw [Set.singleton_mul]
        exact Set.ncard_image_of_injective _ (mul_right_injective (t i))
    _ = r * B.ncard := by simp

/-- An internal cover by `r` translates gives, in `U`-almost every finite coordinate, the
cardinality bound `|A n| ≤ r |B n|`.  No cardinality is interpreted inside the ultraproduct. -/
lemma eventually_ncard_le_of_subset_translates [∀ n, Finite (G n)] {r : ℕ}
    (t : Fin r → ∀ n, G n) (A B : ∀ n, Set (G n))
    (h : internal U A ⊆ ⋃ i, {mk (t i)} * internal U B) :
    ∀ᶠ n in U, (A n).ncard ≤ r * (B n).ncard :=
  ((internal_subset_translates_iff t A B).1 h).mono fun n hn =>
    ncard_le_of_subset_translates (fun i => t i n) hn

/-- **Transfer of the power-trapping test.**  The internal inclusion
`⋂_{1 ≤ i ≤ p} {g : g^i ∈ B^k} ⊆ B` holds in the ultraproduct iff the corresponding inclusion
holds in `U`-almost every coordinate. -/
lemma power_trapping_test_transfer (p k : ℕ) (B : ∀ n, Set (G n)) :
    (⋂ i ∈ Finset.Icc 1 p, (fun q : UProd (G := G) U => q ^ i) ⁻¹' (internal U B ^ k)) ⊆
        internal U B ↔
      ∀ᶠ n in U, (⋂ i ∈ Finset.Icc 1 p, (fun g : G n => g ^ i) ⁻¹' (B n ^ k)) ⊆ B n := by
  have : (⋂ i ∈ Finset.Icc 1 p, (fun q : UProd (G := G) U => q ^ i) ⁻¹' (internal U B ^ k)) =
      internal U (fun n => ⋂ i ∈ Finset.Icc 1 p, (fun g : G n => g ^ i) ⁻¹' (B n ^ k)) := by
    rw [internal_biInter_finset]
    refine Set.iInter₂_congr fun i _ => ?_
    rw [← internal_pow, preimage_pow_internal]
  rw [this, internal_subset_iff]

/-! ### Countable saturation by an explicit diagonal argument -/

/-- **Countable saturation for internal sets.**  Let `U` be a nonprincipal ultrafilter on `ℕ`
and `S j` (`j : ℕ`) families of sets such that every finite intersection of the internal sets
`internal U (S j)` is nonempty.  Then the intersection of all of them is nonempty.

The proof is the diagonal argument: in coordinate `n` choose a point in `S 0 n ∩ ⋯ ∩ S (k-1) n`
for the largest `k ≤ n` for which this intersection is nonempty.  It never intersects countably
many `U`-large sets. -/
theorem internal_countable_fip_nonempty (hU : (U : Filter ℕ) ≤ cofinite)
    (S : ℕ → ∀ n, Set (G n)) (hfin : ∀ k : ℕ, ∃ q, ∀ j < k, q ∈ internal U (S j)) :
    ∃ q, ∀ j, q ∈ internal U (S j) := by
  classical
  -- `P n k`: the first `k` sets have a common point in coordinate `n`
  set P : ℕ → ℕ → Prop := fun n k => ∃ g : G n, ∀ j < k, g ∈ S j n with hP
  have hP0 : ∀ n, P n 0 := fun n => ⟨1, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  have hPev : ∀ k, ∀ᶠ n in U, P n k := by
    intro k
    obtain ⟨q, hq⟩ := hfin k
    obtain ⟨y, rfl⟩ := mk_surjective q
    have : ∀ᶠ n in U, ∀ j ∈ Finset.range k, y n ∈ S j n :=
      (eventually_all_finset _).2 fun j hj =>
        (mk_mem_internal_iff _ _).1 (hq j (Finset.mem_range.1 hj))
    exact this.mono fun n hn => ⟨y n, fun j hj => hn j (Finset.mem_range.2 hj)⟩
  set kk : ℕ → ℕ := fun n => Nat.findGreatest (P n) n with hkk
  have hkkP : ∀ n, P n (kk n) := fun n => Nat.findGreatest_spec (Nat.zero_le n) (hP0 n)
  choose x hx using hkkP
  refine ⟨mk x, fun j => (mk_mem_internal_iff _ _).2 ?_⟩
  have hge : ∀ᶠ n in U, j + 1 ≤ n :=
    hU (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop (j + 1))
  exact ((hPev (j + 1)).and hge).mono fun n hn =>
    hx n j (lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_findGreatest hn.2 hn.1))

end Lovasz.Ultra
end

/- UltraWordTransfer -/
/-!
# Transfer of bounded words and of flexible trapping data

Continuing `UltraFiniteTransfer.lean`:

* `IsInternal`: a set of the ultraproduct is internal; closure under the Boolean operations,
  products, inverses, fixed powers and translates;
* `internal_conjSet`: the conjugation set `conjSet S T = {t⁻¹ s t}` transfers **with the same
  conjugating variable on both sides** (it is not replaced by `T⁻¹ S T`);
* `internal_powTrap_subset_iff`: transfer of the power-trapping tests
  `(∀ 1 ≤ i ≤ p, gⁱ ∈ C) → g ∈ T`;
* `internal_subset_finite_subcover`: an internal set covered by countably many internal sets is
  covered by finitely many of them (a consequence of countable saturation);
* `hasFlexibleTrapping_transfer`: internal flexible trapping data give flexible trapping data
  in `U`-almost every finite coordinate, with the same numerical parameters.
-/

noncomputable section

open Filter
open scoped Pointwise

namespace Lovasz.Ultra

variable {G : ℕ → Type*} [∀ n, Group (G n)] {U : Ultrafilter ℕ}

variable (U) in
/-- A set in the ultraproduct is internal if it is the internal interpretation of a family. -/
def IsInternal (D : Set (UProd (G := G) U)) : Prop := ∃ S : ∀ n, Set (G n), D = internal U S

lemma isInternal_internal (S : ∀ n, Set (G n)) : IsInternal U (internal U S) := ⟨S, rfl⟩

namespace IsInternal

lemma union {D E : Set (UProd (G := G) U)} (hD : IsInternal U D) (hE : IsInternal U E) :
    IsInternal U (D ∪ E) := by
  obtain ⟨S, rfl⟩ := hD; obtain ⟨T, rfl⟩ := hE
  exact ⟨_, (internal_union S T).symm⟩

lemma inter {D E : Set (UProd (G := G) U)} (hD : IsInternal U D) (hE : IsInternal U E) :
    IsInternal U (D ∩ E) := by
  obtain ⟨S, rfl⟩ := hD; obtain ⟨T, rfl⟩ := hE
  exact ⟨_, (internal_inter S T).symm⟩

lemma compl {D : Set (UProd (G := G) U)} (hD : IsInternal U D) : IsInternal U Dᶜ := by
  obtain ⟨S, rfl⟩ := hD
  exact ⟨_, (internal_compl S).symm⟩

lemma diff {D E : Set (UProd (G := G) U)} (hD : IsInternal U D) (hE : IsInternal U E) :
    IsInternal U (D \ E) := hD.inter hE.compl

lemma mul {D E : Set (UProd (G := G) U)} (hD : IsInternal U D) (hE : IsInternal U E) :
    IsInternal U (D * E) := by
  obtain ⟨S, rfl⟩ := hD; obtain ⟨T, rfl⟩ := hE
  exact ⟨_, (internal_mul S T).symm⟩

lemma inv {D : Set (UProd (G := G) U)} (hD : IsInternal U D) : IsInternal U D⁻¹ := by
  obtain ⟨S, rfl⟩ := hD
  exact ⟨_, (internal_inv S).symm⟩

lemma pow {D : Set (UProd (G := G) U)} (hD : IsInternal U D) (j : ℕ) :
    IsInternal U (D ^ j) := by
  obtain ⟨S, rfl⟩ := hD
  exact ⟨_, (internal_pow S j).symm⟩

lemma singleton (q : UProd (G := G) U) : IsInternal U {q} := by
  obtain ⟨t, rfl⟩ := mk_surjective q
  exact ⟨_, (internal_singleton t).symm⟩

lemma empty : IsInternal U (∅ : Set (UProd (G := G) U)) :=
  ⟨fun _ => ∅, by ext q; obtain ⟨x, rfl⟩ := mk_surjective q; simp [U.neBot.ne]⟩

lemma univ : IsInternal U (Set.univ : Set (UProd (G := G) U)) := ⟨_, internal_univ.symm⟩

lemma translate {D : Set (UProd (G := G) U)} (hD : IsInternal U D) (q : UProd (G := G) U) :
    IsInternal U ({q} * D) := (singleton q).mul hD

lemma biUnion {ι : Type*} (s : Finset ι) {D : ι → Set (UProd (G := G) U)}
    (hD : ∀ i ∈ s, IsInternal U (D i)) : IsInternal U (⋃ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hD a (Finset.mem_insert_self a s)).union
      (ih fun i hi => hD i (Finset.mem_insert_of_mem hi))

lemma biInter {ι : Type*} (s : Finset ι) {D : ι → Set (UProd (G := G) U)}
    (hD : ∀ i ∈ s, IsInternal U (D i)) : IsInternal U (⋂ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using univ
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact (hD a (Finset.mem_insert_self a s)).inter
      (ih fun i hi => hD i (Finset.mem_insert_of_mem hi))

end IsInternal

/-! ### Conjugation sets -/

/-- **Transfer of the conjugated-word condition.**  The conjugation set
`conjSet S T = {t⁻¹ s t : s ∈ S, t ∈ T}` of internal sets is the internal conjugation set; the same
conjugating element occurs on both sides. -/
lemma internal_conjSet (S T : ∀ n, Set (G n)) :
    internal U (fun n => BGT.conjSet (S n) (T n)) =
      BGT.conjSet (internal U S) (internal U T) := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective q
  rw [mk_mem_internal_iff]
  constructor
  · intro h
    classical
    have hex : ∀ n, x n ∈ BGT.conjSet (S n) (T n) →
        ∃ s ∈ S n, ∃ t ∈ T n, x n = t⁻¹ * s * t := fun n hn => hn
    set s : ∀ n, G n := fun n =>
      if hn : x n ∈ BGT.conjSet (S n) (T n) then (hex n hn).choose else 1
    set t : ∀ n, G n := fun n =>
      if hn : x n ∈ BGT.conjSet (S n) (T n) then (hex n hn).choose_spec.2.choose else 1
    refine ⟨mk s, (mk_mem_internal_iff _ _).2 ?_, mk t, (mk_mem_internal_iff _ _).2 ?_, ?_⟩
    · exact h.mono fun n hn => by
        simp only [s, dif_pos hn]; exact (hex n hn).choose_spec.1
    · exact h.mono fun n hn => by
        simp only [t, dif_pos hn]; exact (hex n hn).choose_spec.2.choose_spec.1
    · rw [← mk_inv, ← mk_mul, ← mk_mul, mk_eq_mk_iff]
      exact h.mono fun n hn => by
        simp only [Pi.mul_apply, Pi.inv_apply, s, t, dif_pos hn]
        exact (hex n hn).choose_spec.2.choose_spec.2
  · rintro ⟨q₁, hq₁, q₂, hq₂, hq⟩
    obtain ⟨s, rfl⟩ := mk_surjective q₁
    obtain ⟨t, rfl⟩ := mk_surjective q₂
    rw [← mk_inv, ← mk_mul, ← mk_mul, mk_eq_mk_iff] at hq
    rw [mk_mem_internal_iff] at hq₁ hq₂
    exact ((hq₁.and hq₂).and hq).mono fun n hn => ⟨s n, hn.1.1, t n, hn.1.2, hn.2⟩

/-! ### Power-trapping tests -/

/-- The set of `g` with `gⁱ ∈ C` for `1 ≤ i ≤ p`. -/
def powTrapSet {H : Type*} [Group H] (p : ℕ) (C : Set H) : Set H :=
  {g | ∀ i : ℕ, 1 ≤ i → i ≤ p → g ^ i ∈ C}

lemma internal_powTrapSet (p : ℕ) (C : ∀ n, Set (G n)) :
    internal U (fun n => powTrapSet p (C n)) = powTrapSet p (internal U C) := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective q
  rw [mk_mem_internal_iff]
  simp only [powTrapSet, Set.mem_setOf_eq, ← mk_pow, mk_mem_internal_iff]
  have e : (∀ᶠ n in U, ∀ i ∈ Finset.Icc 1 p, x n ^ i ∈ C n) ↔
      ∀ i ∈ Finset.Icc 1 p, ∀ᶠ n in U, x n ^ i ∈ C n := eventually_all_finset _
  simp only [Finset.mem_Icc, and_imp] at e
  exact e

/-- **Transfer of a power-trapping test** `(∀ 1 ≤ i ≤ p, gⁱ ∈ C) → g ∈ T`. -/
lemma internal_powTrap_iff (p : ℕ) (C T : ∀ n, Set (G n)) :
    (∀ g, (∀ i : ℕ, 1 ≤ i → i ≤ p → g ^ i ∈ internal U C) → g ∈ internal U T) ↔
      ∀ᶠ n in U, ∀ g : G n, (∀ i : ℕ, 1 ≤ i → i ≤ p → g ^ i ∈ C n) → g ∈ T n := by
  have := internal_subset_iff (U := U) (fun n => powTrapSet p (C n)) T
  rw [internal_powTrapSet] at this
  exact this

/-! ### Countable internal covers -/

/-- **Countable internal covers have finite subcovers.**  Along a nonprincipal ultrafilter, if an
internal set is contained in the union of countably many internal sets, it is contained in the
union of finitely many of them. -/
theorem internal_subset_finite_subcover (hU : (U : Filter ℕ) ≤ cofinite)
    {C : Set (UProd (G := G) U)} (hC : IsInternal U C) {D : ℕ → Set (UProd (G := G) U)}
    (hD : ∀ j, IsInternal U (D j)) (hcov : C ⊆ ⋃ j, D j) :
    ∃ J : ℕ, C ⊆ ⋃ j ∈ Finset.range J, D j := by
  by_contra hcon
  push_neg at hcon
  choose S hS using fun j => (hC.diff (hD j))
  have hfin : ∀ k : ℕ, ∃ q, ∀ j < k, q ∈ internal U (S j) := by
    intro k
    obtain ⟨q, hqC, hq⟩ := Set.not_subset.1 (hcon k)
    refine ⟨q, fun j hj => ?_⟩
    rw [← hS j]
    exact ⟨hqC, fun hqD => hq (Set.mem_biUnion (Finset.mem_range.2 hj) hqD)⟩
  obtain ⟨q, hq⟩ := internal_countable_fip_nonempty hU S hfin
  have hqC : q ∈ C := by have := hq 0; rw [← hS 0] at this; exact this.1
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov hqC)
  have := hq j
  rw [← hS j] at this
  exact this.2 hj


end Lovasz.Ultra
end

/- UltraModel -/
/-!
# The locally compact model of an ultraproduct of approximate groups

Let `A*` be an internal set in an algebraic ultraproduct (along a nonprincipal ultrafilter),
together with a normal tower of internal sets `B j` (the internal interpretation of a Sanders
tower, see `SandersTower.lean`) with

* `1 ∈ B j`, `B j` symmetric, `B (j+1) * B (j+1) ⊆ B j`,
* `a⁻¹ B (j+1) a ⊆ B j` for `a ∈ A*`,
* `B j ⊆ A*⁴`,
* for all `r, j`, a finite cover `A*^r ⊆ F · B j` with `F ⊆ A*^r`.

This is packaged as `TowerData`.  Then:

* `TowerData.Γ`: the subgroup `⋃ᵣ A*^r` generated by `A*`;
* `TowerData.basis`: the sets `B j` form a group filter basis on `Γ`; this defines the (not
  necessarily Hausdorff) group topology on `Γ`, which is first countable;
* `TowerData.L = Γ ⧸ Z` with `Z` the closure of the identity, `Z ⊆ ⋂ⱼ B j`; `L` is a Hausdorff,
  first-countable topological group, and `π : Γ → L` is open;
* `isCompact_image_of_internal`: images of bounded internal sets are compact.  The proof is by
  open covers and countable internal covers (`Ultra.internal_subset_finite_subcover`); no metric
  is constructed;
* `L` is locally compact;
* `sandwich`: for compact `F ⊆ O` open in `L` there is a bounded internal `D` with
  `π⁻¹(F) ⊆ D ⊆ π⁻¹(O)` (full fibres), symmetric if `F` and `O` are.
-/

noncomputable section

open Filter Topology
open scoped Pointwise

namespace Lovasz.UltraModel

open Ultra

variable {G : ℕ → Type*} [∀ n, Group (G n)] {U : Ultrafilter ℕ}

/-- A normal tower of internal sets in the ultraproduct (see the module docstring). -/
structure TowerData (U : Ultrafilter ℕ) (G : ℕ → Type*) [∀ n, Group (G n)] where
  nonprincipal : (U : Filter ℕ) ≤ cofinite
  A : Set (UProd (G := G) U)
  B : ℕ → Set (UProd (G := G) U)
  A_int : IsInternal U A
  B_int : ∀ j, IsInternal U (B j)
  one_mem_A : (1 : UProd (G := G) U) ∈ A
  inv_A : A⁻¹ = A
  one_mem_B : ∀ j, (1 : UProd (G := G) U) ∈ B j
  inv_B : ∀ j, (B j)⁻¹ = B j
  mul_B : ∀ j, B (j + 1) * B (j + 1) ⊆ B j
  conj_B : ∀ j, ∀ a ∈ A, ∀ b ∈ B (j + 1), a⁻¹ * b * a ∈ B j
  B_sub : ∀ j, B j ⊆ A ^ 5
  cover : ∀ r j, ∃ F : Finset (UProd (G := G) U), (F : Set (UProd (G := G) U)) ⊆ A ^ r ∧
    A ^ r ⊆ (F : Set (UProd (G := G) U)) * B j

namespace TowerData

variable (T : TowerData U G)

/-! ### The subgroup generated by `A*` -/

/-- The subgroup `⋃ᵣ A*^r` generated by `A*`. -/
def Γ : Subgroup (UProd (G := G) U) where
  carrier := {g | ∃ r : ℕ, g ∈ T.A ^ r}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨r, ha⟩ ⟨s, hb⟩
    exact ⟨r + s, by rw [pow_add]; exact Set.mul_mem_mul ha hb⟩
  inv_mem' := by
    rintro a ⟨r, ha⟩
    refine ⟨r, ?_⟩
    rw [← T.inv_A, inv_pow]
    exact Set.inv_mem_inv.2 ha

lemma mem_Γ {g : UProd (G := G) U} {r : ℕ} (h : g ∈ T.A ^ r) : g ∈ T.Γ := ⟨r, h⟩

lemma pow_subset_Γ (r : ℕ) : T.A ^ r ⊆ T.Γ := fun _ h => T.mem_Γ h

lemma B_subset_Γ (j : ℕ) : T.B j ⊆ T.Γ := (T.B_sub j).trans (T.pow_subset_Γ 5)

lemma pow_subset_pow {r s : ℕ} (h : r ≤ s) : T.A ^ r ⊆ T.A ^ s :=
  Set.pow_subset_pow_right T.one_mem_A h

lemma B_succ_subset (j : ℕ) : T.B (j + 1) ⊆ T.B j := fun b hb => by
  have := T.mul_B j (Set.mul_mem_mul hb (T.one_mem_B (j + 1)))
  simpa using this

lemma B_antitone {j j' : ℕ} (h : j ≤ j') : T.B j' ⊆ T.B j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (T.B_succ_subset _).trans ih

lemma inv_mem_A {a : UProd (G := G) U} (ha : a ∈ T.A) : a⁻¹ ∈ T.A := by
  rw [← T.inv_A]; exact Set.inv_mem_inv.2 ha

lemma inv_mem_B {j : ℕ} {b : UProd (G := G) U} (hb : b ∈ T.B j) : b⁻¹ ∈ T.B j := by
  rw [← T.inv_B j]; exact Set.inv_mem_inv.2 hb

/-- Conjugating a deep scale by a word of length `r` lands `r` scales higher. -/
lemma conj_pow (r : ℕ) {x : UProd (G := G) U} (hx : x ∈ T.A ^ r) (j : ℕ)
    {b : UProd (G := G) U} (hb : b ∈ T.B (j + r)) : x * b * x⁻¹ ∈ T.B j := by
  induction r generalizing x b with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    subst hx; simpa using hb
  | succ r ih =>
    rw [pow_succ] at hx
    obtain ⟨y, hy, a, ha, rfl⟩ := hx
    have h1 : a * b * a⁻¹ ∈ T.B (j + r) := by
      have := T.conj_B (j + r) a⁻¹ (T.inv_mem_A ha) b (by simpa [add_assoc] using hb)
      simpa using this
    have := ih hy h1
    simpa [mul_assoc] using this

/-! ### The group topology on `Γ` -/

/-- The sets `B j` form a group filter basis on `Γ`. -/
def basis : GroupFilterBasis T.Γ where
  sets := {V | ∃ j, V = Subtype.val ⁻¹' T.B j}
  nonempty := ⟨_, 0, rfl⟩
  inter_sets := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨_, ⟨max i j, rfl⟩, fun g hg =>
      ⟨T.B_antitone (le_max_left i j) hg, T.B_antitone (le_max_right i j) hg⟩⟩
  one' := by rintro _ ⟨j, rfl⟩; exact T.one_mem_B j
  mul' := by
    rintro _ ⟨j, rfl⟩
    refine ⟨_, ⟨j + 1, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact T.mul_B j (Set.mul_mem_mul ha hb)
  inv' := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, fun g hg => T.inv_mem_B hg⟩
  conj' := by
    rintro x₀ _ ⟨j, rfl⟩
    obtain ⟨r, hr⟩ := x₀.2
    exact ⟨_, ⟨j + r, rfl⟩, fun g hg => T.conj_pow r hr j hg⟩

instance topology : TopologicalSpace T.Γ := T.basis.topology

instance : IsTopologicalGroup T.Γ := T.basis.isTopologicalGroup

lemma nhds_one_basis :
    (𝓝 (1 : T.Γ)).HasBasis (fun _ : ℕ => True) (fun j => Subtype.val ⁻¹' T.B j) := by
  refine ⟨fun W => ?_⟩
  rw [T.basis.nhds_one_hasBasis.mem_iff]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, h⟩; exact ⟨j, trivial, h⟩
  · rintro ⟨j, -, h⟩; exact ⟨_, ⟨j, rfl⟩, h⟩

lemma nhds_basis (g : T.Γ) :
    (𝓝 g).HasBasis (fun _ : ℕ => True) (fun j => (fun y => g * y) '' (Subtype.val ⁻¹' T.B j)) := by
  refine ⟨fun W => ?_⟩
  rw [(T.basis.nhds_hasBasis g).mem_iff]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, h⟩; exact ⟨j, trivial, h⟩
  · rintro ⟨j, -, h⟩; exact ⟨_, ⟨j, rfl⟩, h⟩

lemma mem_nhds_one (j : ℕ) : Subtype.val ⁻¹' T.B j ∈ 𝓝 (1 : T.Γ) :=
  (T.nhds_one_basis).mem_of_mem trivial

instance : FirstCountableTopology T.Γ :=
  ⟨fun g => (T.nhds_basis g).isCountablyGenerated⟩

/-! ### The Hausdorff quotient `L` -/

/-- The closure of the identity in `Γ`. -/
def Z : Subgroup T.Γ := (⊥ : Subgroup T.Γ).topologicalClosure

instance : T.Z.Normal := Subgroup.is_normal_topologicalClosure _

instance Z_isClosed : IsClosed (T.Z : Set T.Γ) := Subgroup.isClosed_topologicalClosure _

/-- The locally compact model `L = Γ ⧸ Z`. -/
abbrev L : Type _ := T.Γ ⧸ T.Z

/-- The quotient map `π : Γ → L`. -/
def π : T.Γ →* T.L := QuotientGroup.mk' T.Z

lemma π_surjective : Function.Surjective T.π := QuotientGroup.mk'_surjective _

lemma continuous_π : Continuous T.π := continuous_quot_mk

lemma isOpenMap_π : IsOpenMap T.π := QuotientGroup.isOpenMap_coe

lemma Z_subset_B (j : ℕ) {z : T.Γ} (hz : z ∈ T.Z) : (z : UProd (G := G) U) ∈ T.B j := by
  have hz' : z ∈ closure ({1} : Set T.Γ) := by
    have : (z : T.Γ) ∈ ((⊥ : Subgroup T.Γ).topologicalClosure : Set T.Γ) := hz
    rwa [Subgroup.topologicalClosure_coe, Subgroup.coe_bot] at this
  obtain ⟨w, hw, hw1⟩ := mem_closure_iff_nhds.1 hz' _ ((T.nhds_basis z).mem_of_mem (i := j) trivial)
  obtain ⟨b, hb, rfl⟩ := hw
  rw [Set.mem_singleton_iff] at hw1
  have : z = b⁻¹ := eq_inv_of_mul_eq_one_left hw1
  rw [this]
  exact T.inv_mem_B hb

/-! ### Compactness from countable internal covers -/

/-- **Compactness of bounded internal sets.**  If `C` is internal and `C ⊆ A*^r`, then the set
of elements of `Γ` lying in `C` is compact.  The proof uses open covers and countable internal
covers directly. -/
theorem isCompact_of_internal {C : Set (UProd (G := G) U)} (hC : IsInternal U C) {r : ℕ}
    (hCr : C ⊆ T.A ^ r) : IsCompact {g : T.Γ | (g : UProd (G := G) U) ∈ C} := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι Uo hUo hcov
  by_cases hne : Nonempty ι
  swap
  · refine ⟨∅, fun g hg => ?_⟩
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 (hcov hg)
    exact (hne ⟨i⟩).elim
  choose F hFsub hFcov using fun j => T.cover r (j + 1)
  -- the qualifying translates `x B (j+1)`, `x ∈ F j`, lying in one member of the cover
  set qual : ℕ → UProd (G := G) U → Prop := fun j x =>
    ∃ i, ∀ g : T.Γ, (g : UProd (G := G) U) ∈ {x} * T.B (j + 1) → g ∈ Uo i with hqual
  set D : ℕ → Set (UProd (G := G) U) := fun j =>
    ⋃ x ∈ (F j).filter (qual j), {x} * T.B (j + 1) with hD
  have hDint : ∀ j, IsInternal U (D j) := fun j =>
    IsInternal.biUnion _ fun x _ => (T.B_int _).translate x
  have hCD : C ⊆ ⋃ j, D j := by
    intro c hc
    have hcΓ : c ∈ T.Γ := T.mem_Γ (hCr hc)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1
      (hcov (show (⟨c, hcΓ⟩ : T.Γ) ∈ {g : T.Γ | (g : UProd (G := G) U) ∈ C} from hc))
    obtain ⟨j, -, hj⟩ := (T.nhds_basis ⟨c, hcΓ⟩).mem_iff.1 ((hUo i).mem_nhds hi)
    obtain ⟨x, hxF, b, hb, hxb⟩ := hFcov j (hCr hc)
    refine Set.mem_iUnion.2 ⟨j, Set.mem_biUnion (Finset.mem_filter.2 ⟨hxF, i, ?_⟩)
      ⟨x, rfl, b, hb, hxb⟩⟩
    rintro g ⟨_, rfl, b', hb', hg⟩
    apply hj
    have hmem : c⁻¹ * (g : UProd (G := G) U) ∈ T.B j := by
      have e : c⁻¹ * (g : UProd (G := G) U) = b⁻¹ * b' := by
        rw [← hxb, ← hg]; group
      rw [e]
      exact T.mul_B j (Set.mul_mem_mul (T.inv_mem_B hb) hb')
    refine ⟨⟨c⁻¹ * g, T.Γ.mul_mem (T.Γ.inv_mem hcΓ) g.2⟩, hmem, ?_⟩
    apply Subtype.ext
    simp
  obtain ⟨J, hJ⟩ := internal_subset_finite_subcover T.nonprincipal hC hDint hCD
  choose! idx hidx using fun j x (h : qual j x) => h
  refine ⟨(Finset.range J).biUnion fun j => ((F j).filter (qual j)).image (idx j), ?_⟩
  intro g hg
  obtain ⟨j, hjJ, hgj⟩ := Set.mem_iUnion₂.1 (hJ hg)
  obtain ⟨x, hx, hgx⟩ := Set.mem_iUnion₂.1 hgj
  refine Set.mem_iUnion₂.2 ⟨idx j x, Finset.mem_biUnion.2 ⟨j, hjJ,
    Finset.mem_image.2 ⟨x, hx, rfl⟩⟩, hidx j x (Finset.mem_filter.1 hx).2 g hgx⟩

theorem isCompact_image_of_internal {C : Set (UProd (G := G) U)} (hC : IsInternal U C) {r : ℕ}
    (hCr : C ⊆ T.A ^ r) : IsCompact (T.π '' {g : T.Γ | (g : UProd (G := G) U) ∈ C}) :=
  (T.isCompact_of_internal hC hCr).image T.continuous_π

instance : LocallyCompactSpace T.L := by
  have hK := T.isCompact_image_of_internal (T.B_int 0) (T.B_sub 0)
  have hmem : T.π '' {g : T.Γ | (g : UProd (G := G) U) ∈ T.B 0} ∈ 𝓝 (1 : T.L) := by
    have := T.isOpenMap_π.image_mem_nhds (T.mem_nhds_one 0)
    rwa [map_one] at this
  exact hK.locallyCompactSpace_of_mem_nhds_of_group hmem

/-! ### The full-fibre sandwich -/

/-- **Full-fibre sandwich.**  For a compact `F` and an open `O ⊇ F` in `L` there is a bounded
internal set `D` with `π⁻¹(F) ⊆ D ⊆ π⁻¹(O)`. -/
theorem sandwich {F O : Set T.L} (hF : IsCompact F) (hO : IsOpen O) (hFO : F ⊆ O) :
    ∃ D : Set (UProd (G := G) U), IsInternal U D ∧ (∃ q : ℕ, D ⊆ T.A ^ q) ∧
      (∀ g : T.Γ, T.π g ∈ F → (g : UProd (G := G) U) ∈ D) ∧
      (∀ g : T.Γ, (g : UProd (G := G) U) ∈ D → T.π g ∈ O) := by
  classical
  have hch : ∀ y : T.L, ∃ g : T.Γ, ∃ j : ℕ, T.π g = y ∧
      (y ∈ O → ∀ b : T.Γ, (b : UProd (G := G) U) ∈ T.B j → T.π (g * b) ∈ O) := by
    intro y
    obtain ⟨g, rfl⟩ := T.π_surjective y
    by_cases hy : T.π g ∈ O
    · have : T.π ⁻¹' O ∈ 𝓝 g := (hO.preimage T.continuous_π).mem_nhds hy
      obtain ⟨j, -, hj⟩ := (T.nhds_basis g).mem_iff.1 this
      exact ⟨g, j, rfl, fun _ b hb => hj ⟨b, hb, rfl⟩⟩
    · exact ⟨g, 0, rfl, fun h => absurd h hy⟩
  choose g j hgy hgO using hch
  choose r hr using fun y => (g y).2
  set W : T.L → Set T.L := fun y =>
    T.π '' ((fun z => g y * z) '' (Subtype.val ⁻¹' T.B (j y + 1))) with hWdef
  have hW : ∀ y ∈ F, W y ∈ 𝓝 y := by
    intro y _
    have h1 : (fun z => g y * z) '' (Subtype.val ⁻¹' T.B (j y + 1)) ∈ 𝓝 (g y) :=
      (T.nhds_basis (g y)).mem_of_mem trivial
    have := T.isOpenMap_π.image_mem_nhds h1
    rwa [hgy] at this
  obtain ⟨t, htF, hFt⟩ := hF.elim_nhds_subcover W hW
  refine ⟨⋃ y ∈ t, {(g y : UProd (G := G) U)} * T.B (j y),
    IsInternal.biUnion _ fun y _ => (T.B_int _).translate _, ⟨t.sup r + 5, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hyt, _, rfl, b, hb, rfl⟩ := Set.mem_iUnion₂.1 hx
    rw [pow_add]
    exact Set.mul_mem_mul (T.pow_subset_pow (Finset.le_sup hyt) (hr y)) (T.B_sub _ hb)
  · intro h hh
    obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.1 (hFt hh)
    obtain ⟨_, ⟨b, hb, rfl⟩, hπ⟩ := hy
    obtain ⟨z, hz, hzh⟩ := (QuotientGroup.mk'_eq_mk' T.Z).1 hπ
    refine Set.mem_iUnion₂.2 ⟨y, hyt, g y, rfl, (b : UProd (G := G) U) * z,
      T.mul_B _ (Set.mul_mem_mul hb (T.Z_subset_B _ hz)), ?_⟩
    rw [← hzh]; simp [mul_assoc]
  · intro h hh
    obtain ⟨y, hyt, _, rfl, b', hb', hgb⟩ := Set.mem_iUnion₂.1 hh
    have hyO : y ∈ O := hFO (htF y hyt)
    have := hgO y hyO ⟨b', T.B_subset_Γ _ hb'⟩ hb'
    have e : h = g y * ⟨b', T.B_subset_Γ _ hb'⟩ := Subtype.ext hgb.symm
    rw [e]; exact this

/-- The symmetric sandwich: for symmetric compact `F ⊆ O` open, the internal set can be chosen
symmetric. -/
theorem sandwich_symm {F O : Set T.L} (hF : IsCompact F) (hO : IsOpen O) (hFO : F ⊆ O)
    (hFinv : F⁻¹ = F) :
    ∃ D : Set (UProd (G := G) U), IsInternal U D ∧ D⁻¹ = D ∧ (∃ q : ℕ, D ⊆ T.A ^ q) ∧
      (∀ g : T.Γ, T.π g ∈ F → (g : UProd (G := G) U) ∈ D) ∧
      (∀ g : T.Γ, (g : UProd (G := G) U) ∈ D → T.π g ∈ O) := by
  obtain ⟨D, hD, ⟨q, hq⟩, hlow, hup⟩ := T.sandwich hF hO hFO
  refine ⟨D ∩ D⁻¹, hD.inter hD.inv, by rw [Set.inter_inv, inv_inv, Set.inter_comm],
    ⟨q, Set.inter_subset_left.trans hq⟩, fun g hg => ⟨hlow g hg, ?_⟩,
    fun g hg => hup g hg.1⟩
  have : T.π g⁻¹ ∈ F := by
    rw [map_inv, ← hFinv]; exact Set.inv_mem_inv.2 hg
  have := hlow _ this
  rw [Set.mem_inv]; simpa using this

/-- Every identity neighbourhood of `L` contains the image of some scale `B j`. -/
lemma exists_B_subset_preimage {W : Set T.L} (hW : W ∈ 𝓝 (1 : T.L)) :
    ∃ j, ∀ g : T.Γ, (g : UProd (G := G) U) ∈ T.B j → T.π g ∈ W := by
  have : T.π ⁻¹' W ∈ 𝓝 (1 : T.Γ) :=
    T.continuous_π.continuousAt.preimage_mem_nhds (by rwa [map_one])
  obtain ⟨j, -, hj⟩ := T.nhds_one_basis.mem_iff.1 this
  exact ⟨j, fun g hg => hj hg⟩

end TowerData

end Lovasz.UltraModel
end

/- FiniteTrappingLayers -/
/-!
# Finite-indicator layer functions

For a sequence of sets `L : ℕ → Set G` and `n ≥ 1`, `layerAvg L n x = (1/n) ∑_{j<n} 1_{L j}(x)`.
These are the bounded measurable functions used in the pointwise-integral proof of finite trapping
(`FiniteTrapping.lean`).  The key estimate `abs_layerAvg_sub_le` is the finite-layer counting
lemma: if membership of `x` in a layer forces membership of `x'` in the next layer and vice versa,
then the two averages differ by at most `1/n`.
-/

noncomputable section

open scoped Pointwise

namespace Lovasz.Trapping

variable {α : Type*}

/-- The finite average `(1/n) ∑_{j<n} 1_{L j}` of layer indicators. -/
noncomputable def layerAvg (L : ℕ → Set α) (n : ℕ) (x : α) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x

lemma layerAvg_nonneg (L : ℕ → Set α) (n : ℕ) (x : α) : 0 ≤ layerAvg L n x := by
  unfold layerAvg
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma sum_indicator_le_card (L : ℕ → Set α) (n : ℕ) (x : α) :
    ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x ≤ n := by
  calc ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x
      ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => Set.indicator_le_self' (fun _ _ => zero_le_one) x
    _ = n := by simp

lemma layerAvg_le_one (L : ℕ → Set α) (n : ℕ) (x : α) : layerAvg L n x ≤ 1 := by
  unfold layerAvg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [inv_mul_le_iff₀ hn', mul_one]
    exact sum_indicator_le_card L n x

lemma abs_layerAvg_le_one (L : ℕ → Set α) (n : ℕ) (x : α) : |layerAvg L n x| ≤ 1 := by
  rw [abs_of_nonneg (layerAvg_nonneg L n x)]; exact layerAvg_le_one L n x

/-- A layer average is `1` at a point lying in all layers `L j`, `j < n`, when `n ≥ 1`. -/
lemma layerAvg_eq_one {L : ℕ → Set α} {n : ℕ} (hn : 1 ≤ n) {x : α}
    (hx : ∀ j < n, x ∈ L j) : layerAvg L n x = 1 := by
  unfold layerAvg
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun j hj =>
    Set.indicator_of_mem (hx j (Finset.mem_range.1 hj)) _]
  simp [hn']

/-- A layer average vanishes at a point lying in none of the layers `L j`, `j < n`. -/
lemma layerAvg_eq_zero {L : ℕ → Set α} {n : ℕ} {x : α}
    (hx : ∀ j < n, x ∉ L j) : layerAvg L n x = 0 := by
  unfold layerAvg
  rw [Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hx j (Finset.mem_range.1 hj)) _]
  simp

lemma mem_of_layerAvg_ne_zero {L : ℕ → Set α} {n : ℕ} {x : α} (hx : layerAvg L n x ≠ 0) :
    ∃ j < n, x ∈ L j := by
  by_contra h
  push_neg at h
  exact hx (layerAvg_eq_zero h)

/-- One-sided finite-layer counting: if `x ∈ L j` forces `x' ∈ L (j+1)`, then the layer count of
`x` exceeds that of `x'` by at most one. -/
lemma sum_indicator_le_succ {L : ℕ → Set α} (n : ℕ) {x x' : α}
    (h : ∀ j, x ∈ L j → x' ∈ L (j + 1)) :
    ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x ≤
      ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x' + 1 := by
  have hstep : ∀ j, (L j).indicator (fun _ => (1 : ℝ)) x ≤
      (L (j + 1)).indicator (fun _ => (1 : ℝ)) x' := by
    intro j
    by_cases hj : x ∈ L j
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem (h j hj)]
    · rw [Set.indicator_of_notMem hj]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h0 : 0 ≤ (L 0).indicator (fun _ => (1 : ℝ)) x' :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hn1 : (L n).indicator (fun _ => (1 : ℝ)) x' ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) x'
  calc ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x
      ≤ ∑ j ∈ Finset.range n, (L (j + 1)).indicator (fun _ => (1 : ℝ)) x' :=
        Finset.sum_le_sum fun j _ => hstep j
    _ = ∑ j ∈ Finset.range (n + 1), (L j).indicator (fun _ => (1 : ℝ)) x' -
          (L 0).indicator (fun _ => (1 : ℝ)) x' := by
        rw [Finset.sum_range_succ']; ring
    _ = ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x' +
          (L n).indicator (fun _ => (1 : ℝ)) x' - (L 0).indicator (fun _ => (1 : ℝ)) x' := by
        rw [Finset.sum_range_succ]
    _ ≤ _ := by linarith

/-- **Finite-layer counting lemma.**  If `x ∈ L j → x' ∈ L (j+1)` and `x' ∈ L j → x ∈ L (j+1)`
for all `j`, then `|layerAvg L n x - layerAvg L n x'| ≤ 1/n`. -/
lemma abs_layerAvg_sub_le {L : ℕ → Set α} (n : ℕ) {x x' : α}
    (h : ∀ j, x ∈ L j → x' ∈ L (j + 1)) (h' : ∀ j, x' ∈ L j → x ∈ L (j + 1)) :
    |layerAvg L n x - layerAvg L n x'| ≤ (n : ℝ)⁻¹ := by
  have h1 := sum_indicator_le_succ n h
  have h2 := sum_indicator_le_succ n h'
  unfold layerAvg
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  calc (n : ℝ)⁻¹ * |_| ≤ (n : ℝ)⁻¹ * 1 := by
        gcongr
        rw [abs_le]; constructor <;> linarith
    _ = _ := mul_one _

/-- Layer averages of measurable layers are measurable. -/
lemma measurable_layerAvg [MeasurableSpace α] {L : ℕ → Set α} (hL : ∀ j, MeasurableSet (L j))
    (n : ℕ) : Measurable (layerAvg L n) := by
  unfold layerAvg
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun j _ => ?_
  exact measurable_const.indicator (hL j)

end Lovasz.Trapping
end

/- NSSTopology -/
/-!
# Elementary no-small-subgroups (NSS) lemmas

* `Lovasz.NSS.HasNoSmallSubgroups`: a topological group is NSS if some identity neighbourhood
  contains no nontrivial subgroup.
* `Lovasz.NSS.exists_power_trapping_of_compact_no_subgroup`: in a Hausdorff topological group, if
  a compact symmetric set `C ∋ 1` contains no nontrivial subgroup, then for every open identity
  neighbourhood `U` there is a finite trapping time `p ≥ 1` such that `g, g², …, g^p ∈ C`
  forces `g ∈ U`.
* `Lovasz.NSS.units_no_small_subgroups`: in the group of units of a real normed algebra, the ball
  `‖u - 1‖ < 1/2` contains no nontrivial subgroup; hence `Eˣ` is NSS
  (`Lovasz.NSS.units_hasNoSmallSubgroups`).
-/

noncomputable section

open scoped Pointwise Topology

namespace Lovasz.NSS

/-- A topological group has **no small subgroups** (is NSS) if some neighbourhood of the identity
contains no nontrivial subgroup. -/
def HasNoSmallSubgroups (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥

section PowerTrapping

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- **Compact power trapping.**  Let `C` be a compact symmetric subset of a Hausdorff topological
group, containing `1`, that contains no nontrivial subgroup.  Then for every open neighbourhood
`U` of the identity there is `p ≥ 1` such that, whenever `g, g², …, g^p ∈ C`, we have `g ∈ U`. -/
theorem exists_power_trapping_of_compact_no_subgroup {C U : Set G} (hC : IsCompact C)
    (hCinv : C⁻¹ = C) (hC1 : (1 : G) ∈ C)
    (hno : ∀ H : Subgroup G, (H : Set G) ⊆ C → H = ⊥) (hU : IsOpen U) (hU1 : (1 : G) ∈ U) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ g : G, (∀ i : ℕ, 1 ≤ i → i ≤ p → g ^ i ∈ C) → g ∈ U := by
  by_contra hcon
  push_neg at hcon
  -- the decreasing closed sets `E n = {g ∉ U : g, …, g^(n+1) ∈ C}`
  set E : ℕ → Set G := fun n => {g | ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → g ^ i ∈ C} ∩ Uᶜ with hE
  have hEmono : ∀ n, E (n + 1) ⊆ E n := fun n g hg =>
    ⟨fun i hi1 hi2 => hg.1 i hi1 (by omega), hg.2⟩
  have hEne : ∀ n, (E n).Nonempty := fun n => by
    obtain ⟨g, hg, hgU⟩ := hcon (n + 1) (by omega)
    exact ⟨g, hg, hgU⟩
  have hCc : IsClosed C := hC.isClosed
  have hEcl : ∀ n, IsClosed (E n) := by
    intro n
    refine IsClosed.inter ?_ hU.isClosed_compl
    have : {g : G | ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → g ^ i ∈ C} =
        ⋂ i : ℕ, ⋂ (_ : 1 ≤ i), ⋂ (_ : i ≤ n + 1), (fun g : G => g ^ i) ⁻¹' C := by
      ext g; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      hCc.preimage (continuous_pow i)
  have hE0 : IsCompact (E 0) :=
    hC.of_isClosed_subset (hEcl 0) fun g hg => by simpa using hg.1 1 le_rfl le_rfl
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E hEmono
    hEne hE0 hEcl
  rw [Set.mem_iInter] at hg
  have hpos : ∀ n : ℕ, g ^ n ∈ C := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hC1
    · exact (hg n).1 n hn (by omega)
  have hsub : ((Subgroup.zpowers g : Subgroup G) : Set G) ⊆ C := by
    rintro _ ⟨k, rfl⟩
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hpos n
    · have : (g ^ n)⁻¹ ∈ C⁻¹ := by simpa using hpos n
      rw [hCinv] at this
      simpa using this
  have hbot := hno _ hsub
  have hg1 : g = 1 := by
    have : g ∈ Subgroup.zpowers g := Subgroup.mem_zpowers g
    rw [hbot] at this
    exact (Subgroup.mem_bot).1 this
  exact (hg 0).2 (hg1 ▸ hU1)

end PowerTrapping

section Units

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- The key inequality: if `‖x‖ ≤ 1/2` then `‖(1 + x)² - 1‖ ≥ (3/2) ‖x‖`. -/
lemma norm_sq_sub_one_ge {x : E} (hx : ‖x‖ ≤ 1 / 2) :
    3 / 2 * ‖x‖ ≤ ‖(1 + x) * (1 + x) - 1‖ := by
  have e : (1 + x) * (1 + x) - 1 = (2 : ℝ) • x + x * x := by
    rw [two_smul]; noncomm_ring
  rw [e]
  have h1 : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by rw [norm_smul]; norm_num
  have h2 : ‖x * x‖ ≤ ‖x‖ * ‖x‖ := norm_mul_le _ _
  have h3 : ‖(2 : ℝ) • x‖ - ‖x * x‖ ≤ ‖(2 : ℝ) • x + x * x‖ := by
    have := norm_sub_le ((2 : ℝ) • x + x * x) (x * x)
    rw [add_sub_cancel_right] at this
    linarith
  have h4 : ‖x‖ * ‖x‖ ≤ 1 / 2 * ‖x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  linarith

/-- **Units of a real normed algebra have no small subgroups.**  A subgroup of `Eˣ` all of whose
elements satisfy `‖u - 1‖ < 1/2` is trivial. -/
theorem units_no_small_subgroups (H : Subgroup Eˣ) (hH : ∀ u ∈ H, ‖(u : E) - 1‖ < 1 / 2) :
    H = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Subgroup.mem_bot]
  set a : ℕ → ℝ := fun j => ‖((u ^ (2 ^ j) : Eˣ) : E) - 1‖ with ha
  have hlt : ∀ j, a j < 1 / 2 := fun j => hH _ (H.pow_mem hu _)
  have hstep : ∀ j, 3 / 2 * a j ≤ a (j + 1) := by
    intro j
    have := norm_sq_sub_one_ge (x := ((u ^ (2 ^ j) : Eˣ) : E) - 1) (hlt j).le
    simp only [add_sub_cancel] at this
    have e : a (j + 1) = ‖((u ^ (2 ^ j) : Eˣ) : E) * ((u ^ (2 ^ j) : Eˣ) : E) - 1‖ := by
      simp only [ha]; rw [pow_succ, pow_mul, sq, Units.val_mul]
    rw [e]; exact this
  have hgrow : ∀ j, (3 / 2 : ℝ) ^ j * a 0 ≤ a j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc (3 / 2 : ℝ) ^ (j + 1) * a 0 = 3 / 2 * ((3 / 2) ^ j * a 0) := by ring
        _ ≤ 3 / 2 * a j := by gcongr
        _ ≤ a (j + 1) := hstep j
  have ha0 : a 0 = 0 := by
    by_contra hne
    have hpos : 0 < a 0 := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / 2 / a 0) (show (1 : ℝ) < 3 / 2 by norm_num)
    have := hgrow j
    have := hlt j
    rw [div_lt_iff₀ hpos] at hj
    linarith
  have : ((u : Eˣ) : E) - 1 = 0 := by
    simpa [ha] using ha0
  exact Units.ext (sub_eq_zero.1 this)

/-- The group of units of a real normed algebra is NSS. -/
theorem units_hasNoSmallSubgroups : HasNoSmallSubgroups Eˣ := by
  refine ⟨Units.val ⁻¹' {x : E | ‖x - 1‖ < 1 / 2}, ?_, fun H hH =>
    units_no_small_subgroups H fun u hu => hH hu⟩
  apply Units.continuous_val.continuousAt.preimage_mem_nhds
  apply IsOpen.mem_nhds
  · exact isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  · simp

end Units

end Lovasz.NSS
end

/- NSSConj -/
/-!
# Small conjugation-invariant neighbourhoods

`Lovasz.NSS.exists_open_conjSet_pow_subset`: in a topological group, for a compact set `K`, a
neighbourhood `U` of the identity and `N ∈ ℕ`, there is an open symmetric identity neighbourhood
`W` with `(W^K)^N ⊆ U`, where `W^K = {k⁻¹ w k : w ∈ W, k ∈ K}` is `BGT.conjSet W K`.  This is the
topological input for the conjugated-product condition of flexible trapping (step 3 of the
construction of trapping data from an NSS model).
-/

noncomputable section

open scoped Pointwise Topology

namespace Lovasz.NSS

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

/-- For every identity neighbourhood `U` and every `N` there is an identity neighbourhood `V`
with `V^N ⊆ U`. -/
lemma exists_nhds_one_pow_subset (N : ℕ) {U : Set L} (hU : U ∈ 𝓝 (1 : L)) :
    ∃ V ∈ 𝓝 (1 : L), V ^ N ⊆ U := by
  induction N generalizing U with
  | zero => exact ⟨U, hU, by simpa using mem_of_mem_nhds hU⟩
  | succ N ih =>
    obtain ⟨V₁, hV₁o, hV₁1, hV₁⟩ := exists_open_nhds_one_mul_subset hU
    obtain ⟨V₂, hV₂, hV₂N⟩ := ih (hV₁o.mem_nhds hV₁1)
    refine ⟨V₁ ∩ V₂, Filter.inter_mem (hV₁o.mem_nhds hV₁1) hV₂, ?_⟩
    rw [pow_succ]
    refine (Set.mul_subset_mul ((Set.pow_subset_pow_left Set.inter_subset_right).trans hV₂N)
      Set.inter_subset_left).trans hV₁

/-- **Small conjugation-invariant neighbourhoods.**  For compact `K`, an identity neighbourhood
`U` and `N ∈ ℕ`, there is an open symmetric identity neighbourhood `W` with `(W^K)^N ⊆ U`. -/
theorem exists_open_conjSet_pow_subset {K U : Set L} (hK : IsCompact K) (hU : U ∈ 𝓝 (1 : L))
    (N : ℕ) : ∃ W : Set L, IsOpen W ∧ (1 : L) ∈ W ∧ W⁻¹ = W ∧ BGT.conjSet W K ^ N ⊆ U := by
  obtain ⟨U', hU', hU'N⟩ := exists_nhds_one_pow_subset N hU
  set n : Set (L × L) := {p | p.1⁻¹ * p.2 * p.1 ∈ interior U'} with hn
  have hno : IsOpen n := isOpen_interior.preimage
    ((continuous_fst.inv.mul continuous_snd).mul continuous_fst)
  have hsub : K ×ˢ ({1} : Set L) ⊆ n := by
    rintro ⟨k, w⟩ ⟨-, hw⟩
    simp only [Set.mem_singleton_iff] at hw
    subst hw
    simpa [hn] using mem_interior_iff_mem_nhds.2 hU'
  obtain ⟨u, v, -, hv, hKu, h1v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hno hsub
  refine ⟨v ∩ v⁻¹, hv.inter hv.inv, ⟨h1v rfl, by simpa using h1v rfl⟩, by
    rw [Set.inter_inv, inv_inv, Set.inter_comm], ?_⟩
  refine (Set.pow_subset_pow_left ?_).trans hU'N
  rintro _ ⟨w, hw, k, hk, rfl⟩
  exact interior_subset (huv (Set.mk_mem_prod (hKu hk) hw.1))

end Lovasz.NSS
end

/- FiniteTrapping -/
/-!
# Finite trapping by a pointwise integral argument

`Lovasz.Trapping.finite_trapping`: let `G` be a Hausdorff topological group with a left Haar
measure and `U` a symmetric open identity neighbourhood with compact closure.  For every `a ≥ 0`
there is an open identity neighbourhood `V ⊆ U` such that, whenever `Q` is symmetric, contains
`1`, is contained in the union `Q(V)` of all subgroups inside `V`, and `Qⁿ ⊆ U` with `n ≥ 1`, then
`Q^(a n) ⊆ U⁴`.

The proof uses the finite averages of layer indicators
`ψ = (1/n) ∑_{j<n} 1_{Qʲ U}` and `η = (1/M) ∑_{j<M} 1_{Wʲ U}` (`FiniteTrappingLayers.lean`), and
the function `φ(x) = ∫ ψ(y) η(y⁻¹x) dμ(y)`.  All estimates are pointwise; no continuity of the
convolution and no measurability of `Q` is used.
-/

noncomputable section

open scoped Pointwise Topology
open MeasureTheory

namespace Lovasz.Trapping

variable {G : Type*} [Group G]

/-- The union `Q(V)` of all subgroups contained in `V`. -/
def smallSubgroupUnion (V : Set G) : Set G :=
  {g | ∃ H : Subgroup G, (H : Set G) ⊆ V ∧ g ∈ H}

lemma pow_mem_of_mem_smallSubgroupUnion {V : Set G} {g : G} (hg : g ∈ smallSubgroupUnion V)
    (i : ℕ) : g ^ i ∈ V := by
  obtain ⟨H, hHV, hgH⟩ := hg
  exact hHV (H.pow_mem hgH i)

/-! ### Bounded compactly supported integrands -/

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

section Integrals

variable (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

omit [Group G] [IsTopologicalGroup G] in
/-- A measurable function bounded by `c` on a compact set `K` and vanishing off `K` is integrable,
with `|∫ F| ≤ c μ(K)`. -/
lemma integrable_and_abs_integral_le {F : G → ℝ} (hF : Measurable F) {K : Set G}
    (hK : IsCompact K) {c : ℝ} (hbound : ∀ y ∈ K, |F y| ≤ c) (hzero : ∀ y ∉ K, F y = 0) :
    Integrable F μ ∧ |∫ y, F y ∂μ| ≤ c * μ.real K := by
  have hKm : MeasurableSet K := hK.measurableSet
  have hle : ∀ y, ‖F y‖ ≤ K.indicator (fun _ => c) y := by
    intro y
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]; exact hbound y hy
    · rw [Set.indicator_of_notMem hy, hzero y hy, norm_zero]
  have hint : Integrable (K.indicator fun _ => c) μ :=
    (integrableOn_const (hK.measure_lt_top.ne)).integrable_indicator hKm
  refine ⟨hint.mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hle), ?_⟩
  have := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hle)
  rw [integral_indicator_const _ hKm, smul_eq_mul, Real.norm_eq_abs] at this
  linarith

/-- The convolution-type integral `φ(x) = ∫ ψ(y) η(y⁻¹x) dμ(y)`. -/
noncomputable def conv (ψ η : G → ℝ) (x : G) : ℝ := ∫ y, ψ y * η (y⁻¹ * x) ∂μ

variable {μ}

omit [T2Space G] in
lemma measurable_conv_integrand {ψ η : G → ℝ} (hψ : Measurable ψ) (hη : Measurable η) (x : G) :
    Measurable fun y => ψ y * η (y⁻¹ * x) :=
  hψ.mul (hη.comp (continuous_inv.mul continuous_const).measurable)

lemma integrable_conv_integrand {ψ η : G → ℝ} (hψ : Measurable ψ) (hη : Measurable η)
    {K : Set G} (hK : IsCompact K) {A : ℝ} (hψb : ∀ y, |ψ y| ≤ A) (hηb : ∀ z, |η z| ≤ 1)
    (hψK : ∀ y ∉ K, ψ y = 0) (x : G) : Integrable (fun y => ψ y * η (y⁻¹ * x)) μ := by
  refine (integrable_and_abs_integral_le μ (measurable_conv_integrand hψ hη x) hK
    (c := A) (fun y _ => ?_) (fun y hy => by simp [hψK y hy])).1
  rw [abs_mul]
  calc |ψ y| * |η (y⁻¹ * x)| ≤ A * 1 :=
        mul_le_mul (hψb y) (hηb _) (abs_nonneg _) ((abs_nonneg _).trans (hψb y))
    _ = A := mul_one A

/-- Pointwise estimate for differences of `φ`: if the two `η`-values differ by at most `c`
whenever `y ∈ K`, then `|φ(x) - φ(x')| ≤ A c μ(K)`. -/
lemma abs_conv_sub_le {ψ η : G → ℝ} (hψ : Measurable ψ) (hη : Measurable η)
    {K : Set G} (hK : IsCompact K) {A : ℝ} (hψb : ∀ y, |ψ y| ≤ A) (hηb : ∀ z, |η z| ≤ 1)
    (hψK : ∀ y ∉ K, ψ y = 0) (x x' : G) {c : ℝ}
    (hη' : ∀ y ∈ K, |η (y⁻¹ * x) - η (y⁻¹ * x')| ≤ c) :
    |conv μ ψ η x - conv μ ψ η x'| ≤ A * c * μ.real K := by
  unfold conv
  rw [← integral_sub (integrable_conv_integrand hψ hη hK hψb hηb hψK x)
    (integrable_conv_integrand hψ hη hK hψb hηb hψK x')]
  have hm : Measurable fun y => ψ y * η (y⁻¹ * x) - ψ y * η (y⁻¹ * x') :=
    (measurable_conv_integrand hψ hη x).sub (measurable_conv_integrand hψ hη x')
  refine (integrable_and_abs_integral_le μ hm hK (c := A * c) (fun y hy => ?_)
    (fun y hy => by simp [hψK y hy])).2
  rw [← mul_sub, abs_mul]
  exact mul_le_mul (hψb y) (hη' y hy) (abs_nonneg _) ((abs_nonneg _).trans (hψb y))

variable [μ.IsMulLeftInvariant]

/-- Left invariance: `φ(q⁻¹x) - φ` is the convolution of the difference `ψ - ψ(q⁻¹ ·)`. -/
lemma conv_sub_conv_translate {ψ η : G → ℝ} (hψ : Measurable ψ) (hη : Measurable η)
    {K : Set G} (hK : IsCompact K) {A : ℝ} (hψb : ∀ y, |ψ y| ≤ A) (hηb : ∀ z, |η z| ≤ 1)
    (hψK : ∀ y ∉ K, ψ y = 0) (q x : G) {K' : Set G} (hK' : IsCompact K')
    (hψK' : ∀ y ∉ K', ψ (q⁻¹ * y) = 0) :
    conv μ ψ η x - conv μ ψ η (q⁻¹ * x) = conv μ (fun y => ψ y - ψ (q⁻¹ * y)) η x := by
  have htr : conv μ ψ η (q⁻¹ * x) = ∫ y, ψ (q⁻¹ * y) * η (y⁻¹ * x) ∂μ := by
    unfold conv
    rw [← integral_mul_left_eq_self (fun z => ψ (q⁻¹ * z) * η (z⁻¹ * x)) q]
    congr 1; ext y
    simp only [inv_mul_cancel_left, mul_inv_rev, mul_assoc]
  have hψq : Measurable fun y => ψ (q⁻¹ * y) := hψ.comp (measurable_const_mul q⁻¹)
  rw [htr]
  unfold conv
  rw [← integral_sub (integrable_conv_integrand hψ hη hK hψb hηb hψK x)
    (integrable_conv_integrand hψq hη hK' (fun y => hψb _) hηb hψK' x)]
  congr 1; ext y; ring

end Integrals

/-! ### The core estimate -/

section Core

variable (μ : Measure G) [μ.IsHaarMeasure]

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
lemma isCompact_pow {K : Set G} (hK : IsCompact K) : ∀ n : ℕ, IsCompact (K ^ n)
  | 0 => by rw [pow_zero]; exact isCompact_singleton
  | n + 1 => by rw [pow_succ]; exact (isCompact_pow hK n).mul hK

/-- **Core finite-trapping estimate.**  Let `U` be a symmetric open identity neighbourhood, `K` a
compact set containing `U⁴`, `V ⊆ U`, `W = {k⁻¹ v k : v ∈ V, k ∈ K}` and `M ≥ 1` with `W^M ⊆ U`.
If `Q` is symmetric, contains `1`, lies in `Q(V)`, and `Qⁿ ⊆ U` with `n ≥ 1`, then every
`g ∈ Q^k` satisfies `g ∈ U⁴` as soon as `2 k μ(K) / (n M) < μ(U)`. -/
theorem core_trapping {U K V Q : Set G} (hUo : IsOpen U) (hU1 : (1 : G) ∈ U) (hUinv : U⁻¹ = U)
    (hK : IsCompact K) (hUK : U ^ 4 ⊆ K) (hVU : V ⊆ U) (hVinv : V⁻¹ = V) {M : ℕ} (hM : 1 ≤ M)
    (hWM : BGT.conjSet V K ^ M ⊆ U) (hQinv : Q⁻¹ = Q) (hQ1 : (1 : G) ∈ Q)
    (hQV : Q ⊆ smallSubgroupUnion V) {n : ℕ} (hn : 1 ≤ n) (hQn : Q ^ n ⊆ U) {k : ℕ}
    (hk : 2 * k * μ.real K / (n * M) < μ.real U) : Q ^ k ⊆ U ^ 4 := by
  classical
  set W := BGT.conjSet V K with hWdef
  set ψ := layerAvg (fun j => Q ^ j * U) n with hψdef
  set η := layerAvg (fun j => W ^ j * U) M with hηdef
  set b := μ.real K with hb
  have hU2K : U ^ 2 ⊆ K := (Set.pow_subset_pow_right hU1 (by norm_num)).trans hUK
  have hU3K : U ^ 3 ⊆ K := (Set.pow_subset_pow_right hU1 (by norm_num)).trans hUK
  have hqV : ∀ q ∈ Q, ∀ i : ℕ, q ^ i ∈ V := fun q hq i =>
    pow_mem_of_mem_smallSubgroupUnion (hQV hq) i
  have hV1 : (1 : G) ∈ V := by simpa using hqV 1 hQ1 0
  have hQi : ∀ q ∈ Q, q⁻¹ ∈ Q := fun q hq => hQinv ▸ Set.inv_mem_inv.2 hq
  have hVi : ∀ v ∈ V, v⁻¹ ∈ V := fun v hv => hVinv ▸ Set.inv_mem_inv.2 hv
  have hUi : ∀ u ∈ U, u⁻¹ ∈ U := fun u hu => hUinv ▸ Set.inv_mem_inv.2 hu
  have hWmem : ∀ v ∈ V, ∀ y ∈ K, y⁻¹ * v * y ∈ W := fun v hv y hy => ⟨v, hv, y, hy, rfl⟩
  have hWi : ∀ w ∈ W, w⁻¹ ∈ W := by
    rintro _ ⟨v, hv, y, hy, rfl⟩
    exact ⟨v⁻¹, hVi v hv, y, hy, by group⟩
  have hK1 : (1 : G) ∈ K := hUK (Set.one_mem_pow hU1)
  have hW1 : (1 : G) ∈ W := ⟨1, hV1, 1, hK1, by group⟩
  -- the layer function `ψ`
  have hψm : Measurable ψ :=
    measurable_layerAvg (fun j => (hUo.mul_left (s := Q ^ j)).measurableSet) n
  have hψb : ∀ y, |ψ y| ≤ 1 := abs_layerAvg_le_one _ _
  have hψsupp : ∀ y ∉ U ^ 2, ψ y = 0 := by
    intro y hy
    refine layerAvg_eq_zero fun j hj hyj => hy ?_
    rw [pow_two]
    exact Set.mul_subset_mul_right
      ((Set.pow_subset_pow_right hQ1 hj.le).trans hQn) hyj
  have hψK : ∀ y ∉ K, ψ y = 0 := fun y hy => hψsupp y fun h => hy (hU2K h)
  have hψ1 : ∀ y ∈ U, ψ y = 1 := fun y hy =>
    layerAvg_eq_one hn fun j _ => ⟨1, Set.one_mem_pow hQ1, y, hy, one_mul y⟩
  have hψQ : ∀ q ∈ Q, ∀ y, |ψ y - ψ (q⁻¹ * y)| ≤ (n : ℝ)⁻¹ := by
    intro q hq y
    refine abs_layerAvg_sub_le n (fun j hj => ?_) (fun j hj => ?_)
    · rw [pow_succ', mul_assoc]; exact Set.mul_mem_mul (hQi q hq) hj
    · have := Set.mul_mem_mul hq hj
      rw [mul_inv_cancel_left, ← mul_assoc, ← pow_succ'] at this
      exact this
  -- the layer function `η`
  have hηm : Measurable η :=
    measurable_layerAvg (fun j => (hUo.mul_left (s := W ^ j)).measurableSet) M
  have hηb : ∀ z, |η z| ≤ 1 := abs_layerAvg_le_one _ _
  have hηsupp : ∀ z ∉ U ^ 2, η z = 0 := by
    intro z hz
    refine layerAvg_eq_zero fun j hj hzj => hz ?_
    rw [pow_two]
    exact Set.mul_subset_mul_right
      ((Set.pow_subset_pow_right hW1 hj.le).trans hWM) hzj
  have hη1 : ∀ z ∈ U, η z = 1 := fun z hz =>
    layerAvg_eq_one hM fun j _ => ⟨1, Set.one_mem_pow hW1, z, hz, one_mul z⟩
  have hηW : ∀ w ∈ W, ∀ z, |η z - η (w⁻¹ * z)| ≤ (M : ℝ)⁻¹ := by
    intro w hw z
    refine abs_layerAvg_sub_le M (fun j hj => ?_) (fun j hj => ?_)
    · rw [pow_succ', mul_assoc]; exact Set.mul_mem_mul (hWi w hw) hj
    · have := Set.mul_mem_mul hw hj
      rw [mul_inv_cancel_left, ← mul_assoc, ← pow_succ'] at this
      exact this
  have hηconj : ∀ h ∈ V, ∀ y ∈ K, ∀ x,
      |η (y⁻¹ * x) - η (y⁻¹ * (h⁻¹ * x))| ≤ (M : ℝ)⁻¹ := by
    intro h hh y hy x
    have := hηW _ (hWmem h hh y hy) (y⁻¹ * x)
    convert this using 4
    group
  -- the function `φ`
  set φ := conv μ ψ η with hφdef
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hφh : ∀ h ∈ V, ∀ x, |φ x - φ (h⁻¹ * x)| ≤ b / M := by
    intro h hh x
    have := abs_conv_sub_le (μ := μ) hψm hηm hK hψb hηb hψK x (h⁻¹ * x)
      (fun y hy => hηconj h hh y hy x)
    calc _ ≤ 1 * (M : ℝ)⁻¹ * b := this
      _ = b / M := by ring
  have hΦ : ∀ q ∈ Q, ∀ h ∈ V, ∀ x,
      |(φ x - φ (q⁻¹ * x)) - (φ (h⁻¹ * x) - φ (q⁻¹ * (h⁻¹ * x)))| ≤ b / (n * M) := by
    intro q hq h hh x
    have hψqK : ∀ y ∉ K, ψ (q⁻¹ * y) = 0 := by
      intro y hy
      refine hψsupp _ fun hy2 => hy (hU3K ?_)
      have := Set.mul_mem_mul (hVU (by simpa using hqV q hq 1)) hy2
      rwa [mul_inv_cancel_left, ← pow_succ'] at this
    rw [conv_sub_conv_translate hψm hηm hK hψb hηb hψK q x hK hψqK,
      conv_sub_conv_translate hψm hηm hK hψb hηb hψK q (h⁻¹ * x) hK hψqK]
    have hDm : Measurable fun y => ψ y - ψ (q⁻¹ * y) :=
      hψm.sub (hψm.comp (measurable_const_mul q⁻¹))
    have hDK : ∀ y ∉ K, ψ y - ψ (q⁻¹ * y) = 0 := fun y hy => by
      rw [hψK y hy, hψqK y hy, sub_zero]
    have := abs_conv_sub_le (μ := μ) hDm hηm hK (hψQ q hq) hηb hDK x (h⁻¹ * x)
      (fun y hy => hηconj h hh y hy x)
    calc _ ≤ (n : ℝ)⁻¹ * (M : ℝ)⁻¹ * b := this
      _ = b / (n * M) := by field_simp
  -- telescoping over the powers of `q`
  have hstep : ∀ q ∈ Q, ∀ x, |φ x - φ (q⁻¹ * x)| ≤ 2 * b / (n * M) := by
    intro q hq x
    set Φ : G → ℝ := fun z => φ z - φ (q⁻¹ * z) with hΦdef
    set f : ℕ → ℝ := fun i => φ ((q ^ i)⁻¹ * x) with hfdef
    have hΦf : ∀ i, Φ ((q ^ i)⁻¹ * x) = f i - f (i + 1) := by
      intro i
      simp only [hΦdef, hfdef, pow_succ, mul_inv_rev, mul_assoc]
    have hkey : (n : ℝ) * Φ x = (f 0 - f n) +
        ∑ i ∈ Finset.range n, (Φ x - Φ ((q ^ i)⁻¹ * x)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_congr rfl fun i _ => hΦf i, Finset.sum_range_sub']
      ring
    have hf0 : f 0 = φ x := by simp [hfdef]
    have h1 : |f 0 - f n| ≤ b / M := by rw [hf0]; exact hφh _ (hqV q hq n) x
    have h2 : |∑ i ∈ Finset.range n, (Φ x - Φ ((q ^ i)⁻¹ * x))| ≤ n * (b / (n * M)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ Finset.range n, |Φ x - Φ ((q ^ i)⁻¹ * x)|
          ≤ ∑ _i ∈ Finset.range n, b / (n * M) :=
            Finset.sum_le_sum fun i _ => hΦ q hq _ (hqV q hq i) x
        _ = n * (b / (n * M)) := by simp
    have h3 : |(n : ℝ) * Φ x| ≤ 2 * b / M := by
      rw [hkey]
      refine (abs_add_le _ _).trans ?_
      calc |f 0 - f n| + |∑ i ∈ Finset.range n, (Φ x - Φ ((q ^ i)⁻¹ * x))|
          ≤ b / M + n * (b / (n * M)) := add_le_add h1 h2
        _ = 2 * b / M := by field_simp; ring
    rw [abs_mul, abs_of_pos hnpos] at h3
    change |Φ x| ≤ _
    rw [le_div_iff₀ (by positivity)]
    calc |Φ x| * (n * M) = (n * |Φ x|) * M := by ring
      _ ≤ (2 * b / M) * M := by gcongr
      _ = 2 * b := by field_simp
  -- words of length `j`
  have hword : ∀ j : ℕ, ∀ g ∈ Q ^ j, ∀ x, |φ x - φ (g⁻¹ * x)| ≤ j * (2 * b / (n * M)) := by
    intro j
    induction j with
    | zero =>
      intro g hg x
      rw [pow_zero, Set.mem_one] at hg
      subst hg
      simp
    | succ j ih =>
      intro g hg x
      rw [pow_succ] at hg
      obtain ⟨g', hg', q, hq, rfl⟩ := hg
      have e : (g' * q)⁻¹ * x = q⁻¹ * (g'⁻¹ * x) := by group
      rw [e]
      calc |φ x - φ (q⁻¹ * (g'⁻¹ * x))|
          ≤ |φ x - φ (g'⁻¹ * x)| + |φ (g'⁻¹ * x) - φ (q⁻¹ * (g'⁻¹ * x))| := abs_sub_le _ _ _
        _ ≤ j * (2 * b / (n * M)) + 2 * b / (n * M) := add_le_add (ih g' hg' x) (hstep q hq _)
        _ = ((j + 1 : ℕ) : ℝ) * (2 * b / (n * M)) := by push_cast; ring
  -- `φ(1) ≥ μ(U)` and the support of `φ`
  have hφ1 : μ.real U ≤ φ 1 := by
    have hint := integrable_conv_integrand (μ := μ) hψm hηm hK hψb hηb hψK 1
    have hUint : Integrable (U.indicator fun _ => (1 : ℝ)) μ :=
      (integrableOn_const ((measure_mono (hU2K.trans' (by
        rw [pow_two]; exact Set.subset_mul_left U hU1))).trans_lt
          hK.measure_lt_top).ne).integrable_indicator hUo.measurableSet
    have := integral_mono hUint hint (fun y => by
      by_cases hy : y ∈ U
      · rw [Set.indicator_of_mem hy, hψ1 y hy, mul_one, hη1 _ (hUi y hy), mul_one]
      · rw [Set.indicator_of_notMem hy]
        exact mul_nonneg (layerAvg_nonneg _ _ _) (layerAvg_nonneg _ _ _))
    rwa [integral_indicator_const _ hUo.measurableSet, smul_eq_mul, mul_one] at this
  have hφsupp : ∀ x, φ x ≠ 0 → x ∈ U ^ 4 := by
    intro x hx
    by_contra hxU
    apply hx
    have : (fun y => ψ y * η (y⁻¹ * x)) = fun _ => 0 := by
      funext y
      by_contra hne
      rcases mul_ne_zero_iff.1 hne with ⟨h1, h2⟩
      have hy := not_not.1 (mt (hψsupp y) h1)
      have hy' := not_not.1 (mt (hηsupp _) h2)
      apply hxU
      have := Set.mul_mem_mul hy hy'
      rwa [mul_inv_cancel_left, ← pow_add] at this
    change ∫ y, ψ y * η (y⁻¹ * x) ∂μ = 0
    rw [this, integral_zero]
  -- conclusion
  intro g hg
  have hbound := hword k g hg 1
  have hlt : (k : ℝ) * (2 * b / (n * M)) < μ.real U := by
    calc (k : ℝ) * (2 * b / (n * M)) = 2 * k * b / (n * M) := by ring
      _ < μ.real U := hk
  have hpos : 0 < φ (g⁻¹ * 1) := by
    have := (abs_le.1 hbound).2
    linarith
  have hmem := hφsupp _ hpos.ne'
  rw [mul_one] at hmem
  have : g ∈ (U ^ 4)⁻¹ := Set.inv_mem_inv.1 (by simpa using hmem)
  rwa [← inv_pow, hUinv] at this

include μ in
/-- **Finite trapping** (measure form).  Let `U` be a symmetric open identity neighbourhood with
compact closure in a Hausdorff topological group carrying a left Haar measure `μ`.  For every `a` there is a
symmetric open identity neighbourhood `V ⊆ U` such that, whenever `Q` is symmetric, contains `1`,
is contained in the union `Q(V)` of all subgroups inside `V`, `n ≥ 1` and `Qⁿ ⊆ U`, one has
`Q^(a n) ⊆ U⁴`. -/
theorem finite_trapping_of_haar {U : Set G} (hUo : IsOpen U) (hU1 : (1 : G) ∈ U) (hUinv : U⁻¹ = U)
    (hUc : IsCompact (closure U)) (a : ℕ) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V⁻¹ = V ∧ V ⊆ U ∧
      ∀ Q : Set G, Q⁻¹ = Q → (1 : G) ∈ Q → Q ⊆ smallSubgroupUnion V →
        ∀ n : ℕ, 1 ≤ n → Q ^ n ⊆ U → Q ^ (a * n) ⊆ U ^ 4 := by
  set K := closure U ^ 4 with hKdef
  have hK : IsCompact K := isCompact_pow hUc 4
  have hUK : U ^ 4 ⊆ K := Set.pow_subset_pow_left subset_closure
  have hu : 0 < μ.real U := by
    have h1 : 0 < μ U := hUo.measure_pos μ ⟨1, hU1⟩
    have h2 : μ U < ⊤ := (measure_mono subset_closure).trans_lt hUc.measure_lt_top
    exact ENNReal.toReal_pos h1.ne' h2.ne
  set b := μ.real K with hb
  have hb0 : 0 ≤ b := measureReal_nonneg
  set M : ℕ := ⌈2 * a * b / μ.real U⌉₊ + 1 with hMdef
  have hM : 1 ≤ M := by omega
  have hMgt : 2 * a * b / μ.real U < M := by
    rw [hMdef]; push_cast
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  obtain ⟨W, hWo, hW1, hWinv, hWM⟩ :=
    NSS.exists_open_conjSet_pow_subset hK (hUo.mem_nhds hU1) M
  refine ⟨W ∩ U, hWo.inter hUo, ⟨hW1, hU1⟩, by rw [Set.inter_inv, hWinv, hUinv],
    Set.inter_subset_right, ?_⟩
  intro Q hQinv hQ1 hQV n hn hQn
  refine core_trapping μ hUo hU1 hUinv hK hUK Set.inter_subset_right
    (by rw [Set.inter_inv, hWinv, hUinv]) hM ?_ hQinv hQ1 hQV hn hQn ?_
  · refine (Set.pow_subset_pow_left ?_).trans hWM
    rintro _ ⟨v, hv, y, hy, rfl⟩
    exact ⟨v, hv.1, y, hy, rfl⟩
  · have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have : 2 * a * b < μ.real U * M := by rw [div_lt_iff₀ hu] at hMgt; linarith
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith

end Core

/-- **Finite trapping.**  Let `U` be a symmetric open identity neighbourhood with compact closure
in a locally compact Hausdorff group.  For every `a` there is a symmetric open identity
neighbourhood `V ⊆ U` such that, whenever `Q` is symmetric, contains `1`, is contained in the union
`Q(V)` of all subgroups inside `V`, `n ≥ 1` and `Qⁿ ⊆ U`, one has `Q^(a n) ⊆ U⁴`. -/
theorem finite_trapping {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {U : Set G} (hUo : IsOpen U) (hU1 : (1 : G) ∈ U)
    (hUinv : U⁻¹ = U) (hUc : IsCompact (closure U)) (a : ℕ) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V⁻¹ = V ∧ V ⊆ U ∧
      ∀ Q : Set G, Q⁻¹ = Q → (1 : G) ∈ Q → Q ⊆ smallSubgroupUnion V →
        ∀ n : ℕ, 1 ≤ n → Q ^ n ⊆ U → Q ^ (a * n) ⊆ U ^ 4 := by
  borelize G
  exact finite_trapping_of_haar (Measure.haar : Measure G) hUo hU1 hUinv hUc a

end Lovasz.Trapping
end

/- CompactSetUltralimit -/
/-!
# Ultralimits of sets

For an ultrafilter `𝒰` on an index type `ι` and sets `S i` in a topological space, the
*ultralimit* `ultraLimSet 𝒰 S` is the set of points `x` such that every open neighbourhood of `x`
meets `S i` for `𝒰`-almost every `i`.  (Equivalently it is `⋂_{I ∈ 𝒰} closure (⋃_{i ∈ I} S i)`.)
This replaces Hausdorff-distance limits of compact sets: no hyperspace and no metric are used.

Main facts:
* `ultraLimSet_isClosed`;
* `mem_ultraLimSet_of_tendsto`: ultrafilter limits of points `x i ∈ S i` lie in the ultralimit;
* `ultraLimSet_subset_of_eventually`: if `S i ⊆ C` eventually with `C` closed then the ultralimit
  lies in `C`;
* `eventually_subset_of_ultraLimSet_subset`: if all `S i` lie in a compact `K` and the ultralimit
  lies in an open `O`, then `S i ⊆ O` eventually;
* group facts: `one_mem_ultraLimSet`, `inv_mem_ultraLimSet`, `mul_mem_ultraLimSet`, and
  `ultraLimSet_pow_subset` (`S i ^ j ⊆ C` eventually, `C` closed ⇒ `E ^ j ⊆ C`).
-/

noncomputable section

open scoped Pointwise Topology
open Filter

namespace Lovasz.Ultralimit

variable {ι X : Type*} [TopologicalSpace X]

/-- The ultralimit of a family of sets along an ultrafilter. -/
def ultraLimSet (𝒰 : Ultrafilter ι) (S : ι → Set X) : Set X :=
  {x | ∀ O : Set X, IsOpen O → x ∈ O → ∀ᶠ i in (𝒰 : Filter ι), (S i ∩ O).Nonempty}

variable {𝒰 : Ultrafilter ι} {S : ι → Set X}

lemma ultraLimSet_isClosed (𝒰 : Ultrafilter ι) (S : ι → Set X) :
    IsClosed (ultraLimSet 𝒰 S) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  simp only [ultraLimSet, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hx
  obtain ⟨O, hO, hxO, hev⟩ := hx
  exact ⟨O, fun y hyO hy => hev (hy O hO hyO), hO, hxO⟩

/-- Ultrafilter limits of points of `S i` lie in the ultralimit. -/
lemma mem_ultraLimSet_of_tendsto {x : ι → X} {y : X}
    (hx : ∀ᶠ i in (𝒰 : Filter ι), x i ∈ S i) (hy : Tendsto x (𝒰 : Filter ι) (𝓝 y)) :
    y ∈ ultraLimSet 𝒰 S := by
  intro O hO hyO
  filter_upwards [hx, hy (hO.mem_nhds hyO)] with i hi hi' using ⟨x i, hi, hi'⟩

/-- If eventually `S i ⊆ C` with `C` closed, the ultralimit lies in `C`. -/
lemma ultraLimSet_subset_of_eventually {C : Set X} (hC : IsClosed C)
    (hS : ∀ᶠ i in (𝒰 : Filter ι), S i ⊆ C) : ultraLimSet 𝒰 S ⊆ C := by
  intro x hx
  by_contra hxC
  have := hx Cᶜ hC.isOpen_compl hxC
  obtain ⟨i, hi, hi'⟩ := (this.and hS).exists
  obtain ⟨y, hyS, hyC⟩ := hi
  exact hyC (hi' hyS)

/-- Monotonicity of the ultralimit under eventual inclusion. -/
lemma ultraLimSet_mono {T : ι → Set X} (h : ∀ᶠ i in (𝒰 : Filter ι), S i ⊆ T i) :
    ultraLimSet 𝒰 S ⊆ ultraLimSet 𝒰 T := by
  intro x hx O hO hxO
  filter_upwards [hx O hO hxO, h] with i hi hi'
  obtain ⟨y, hyS, hyO⟩ := hi
  exact ⟨y, hi' hyS, hyO⟩

/-- Points chosen in the `S i` inside a compact set have an ultrafilter limit in the
ultralimit. -/
lemma exists_tendsto_of_isCompact {K : Set X} (hK : IsCompact K) {x : ι → X}
    (hx : ∀ᶠ i in (𝒰 : Filter ι), x i ∈ K) :
    ∃ y ∈ K, Tendsto x (𝒰 : Filter ι) (𝓝 y) := by
  have hle : (𝒰.map x : Filter X) ≤ 𝓟 K := by
    rw [Ultrafilter.coe_map, le_principal_iff]; exact hx
  obtain ⟨y, hyK, hy⟩ := hK.ultrafilter_le_nhds (𝒰.map x) hle
  exact ⟨y, hyK, hy⟩

/-- If the `S i` eventually lie in a compact `K` and the ultralimit lies in an open `O`, then
eventually `S i ⊆ O`. -/
lemma eventually_subset_of_ultraLimSet_subset {K O : Set X} (hK : IsCompact K) (hO : IsOpen O)
    (hSK : ∀ᶠ i in (𝒰 : Filter ι), S i ⊆ K) (hEO : ultraLimSet 𝒰 S ⊆ O) :
    ∀ᶠ i in (𝒰 : Filter ι), S i ⊆ O := by
  by_contra hcon
  have hbad : ∀ᶠ i in (𝒰 : Filter ι), ¬ S i ⊆ O := Ultrafilter.eventually_not.2 hcon
  obtain ⟨i₀, hi₀⟩ := (hbad.and hSK).exists
  have hne : ∀ i, ¬ S i ⊆ O → ∃ z, z ∈ S i ∧ z ∉ O := fun i hi => by
    simpa [Set.not_subset] using hi
  obtain ⟨z₀, -, -⟩ := hne i₀ hi₀.1
  classical
  let x : ι → X := fun i => if h : ¬ S i ⊆ O then (hne i h).choose else z₀
  have hxS : ∀ᶠ i in (𝒰 : Filter ι), x i ∈ S i ∧ x i ∉ O := by
    filter_upwards [hbad] with i hi
    simp only [x, dif_pos hi]
    exact (hne i hi).choose_spec
  have hxK : ∀ᶠ i in (𝒰 : Filter ι), x i ∈ K ∩ Oᶜ := by
    filter_upwards [hxS, hSK] with i hi hi' using ⟨hi' hi.1, hi.2⟩
  obtain ⟨y, hyKO, hy⟩ := exists_tendsto_of_isCompact (hK.inter_right hO.isClosed_compl) hxK
  exact hyKO.2 (hEO (mem_ultraLimSet_of_tendsto (hxS.mono fun i hi => hi.1) hy))

/-! ### Group facts -/

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {S T : ι → Set G}

omit [IsTopologicalGroup G] in
lemma one_mem_ultraLimSet (h : ∀ᶠ i in (𝒰 : Filter ι), (1 : G) ∈ S i) :
    (1 : G) ∈ ultraLimSet 𝒰 S := fun _ _ h1O => h.mono fun _ hi => ⟨1, hi, h1O⟩

lemma inv_mem_ultraLimSet (h : ∀ᶠ i in (𝒰 : Filter ι), (S i)⁻¹ = S i) {x : G}
    (hx : x ∈ ultraLimSet 𝒰 S) : x⁻¹ ∈ ultraLimSet 𝒰 S := by
  intro O hO hxO
  filter_upwards [hx O⁻¹ hO.inv (by simpa using hxO), h] with i hi hi'
  obtain ⟨y, hyS, hyO⟩ := hi
  refine ⟨y⁻¹, ?_, hyO⟩
  rw [← hi']; simpa using hyS

lemma ultraLimSet_inv_eq (h : ∀ᶠ i in (𝒰 : Filter ι), (S i)⁻¹ = S i) :
    (ultraLimSet 𝒰 S)⁻¹ = ultraLimSet 𝒰 S := by
  ext x
  refine ⟨fun hx => by simpa using inv_mem_ultraLimSet h hx, fun hx => ?_⟩
  simpa using inv_mem_ultraLimSet h hx

lemma mul_mem_ultraLimSet {x y : G} (hx : x ∈ ultraLimSet 𝒰 S) (hy : y ∈ ultraLimSet 𝒰 T) :
    x * y ∈ ultraLimSet 𝒰 (fun i => S i * T i) := by
  intro O hO hxyO
  have hmem : (fun p : G × G => p.1 * p.2) ⁻¹' O ∈ 𝓝 (x, y) :=
    (continuous_mul.isOpen_preimage O hO).mem_nhds hxyO
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hmem
  obtain ⟨A', hA'A, hA'o, hxA'⟩ := mem_nhds_iff.1 hA
  obtain ⟨B', hB'B, hB'o, hyB'⟩ := mem_nhds_iff.1 hB
  filter_upwards [hx A' hA'o hxA', hy B' hB'o hyB'] with i hi hi'
  obtain ⟨a, haS, haA⟩ := hi
  obtain ⟨b, hbT, hbB⟩ := hi'
  exact ⟨a * b, Set.mul_mem_mul haS hbT, hAB (Set.mk_mem_prod (hA'A haA) (hB'B hbB))⟩

lemma ultraLimSet_pow_subset_ultraLimSet_pow (j : ℕ) :
    ultraLimSet 𝒰 S ^ j ⊆ ultraLimSet 𝒰 (fun i => S i ^ j) := by
  induction j with
  | zero =>
    intro x hx
    rw [pow_zero, Set.mem_one] at hx
    subst hx
    exact one_mem_ultraLimSet (Eventually.of_forall fun i => by simp)
  | succ j ih =>
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have := mul_mem_ultraLimSet (ih hx) hy
    simpa [pow_succ] using this

/-- **Power bounds pass to the ultralimit.**  If `S i ^ j ⊆ C` eventually with `C` closed, then
`E ^ j ⊆ C` for the ultralimit `E`. -/
lemma ultraLimSet_pow_subset {C : Set G} (hC : IsClosed C) (j : ℕ)
    (h : ∀ᶠ i in (𝒰 : Filter ι), S i ^ j ⊆ C) : ultraLimSet 𝒰 S ^ j ⊆ C :=
  (ultraLimSet_pow_subset_ultraLimSet_pow j).trans (ultraLimSet_subset_of_eventually hC h)

end Group

end Lovasz.Ultralimit
end

/- NSSAssembly -/
/-!
# From subgroup trapping and an NSS quotient of `H` to an NSS quotient of an open subgroup

This is the algebra/topology assembly step (Section 9 of the NSS-route notes, following the
NSS-reduction part of the Gleason–Yamabe argument).  Its inputs are stated concretely:

* (subgroup trapping) every subgroup contained in `U` lies in the subgroup `H`;
* (NSS quotient of `H`) `N ≤ H` is a compact subgroup normalised by `H`, and every subgroup
  `P ≤ H` contained in an open set `O₁ ⊇ N` (with `O₁ ⊆ U`) lies in `N`.

The conclusion (`exists_open_subgroup_nss_quotient`) is that some open subgroup `L₀ ⊇ N`
normalises `N` and `L₀ ⧸ N` has no small subgroups.  No Lie theory is used.

The inputs are supplied by weak Peter–Weyl (`WeakPeterWeyl.lean`) and subgroup trapping
(`SubgroupTrapping.lean`).
-/

noncomputable section

open scoped Pointwise Topology

namespace Lovasz.NSS

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

/-- If `K` is compact with `K * K ⊆ O` for an open `O`, there is an open `A ⊇ K` with
`A * A ⊆ O`. -/
lemma exists_open_superset_mul_subset {K O : Set L} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K * K ⊆ O) : ∃ A : Set L, IsOpen A ∧ K ⊆ A ∧ A * A ⊆ O := by
  have hn : IsOpen ((fun p : L × L => p.1 * p.2) ⁻¹' O) := hO.preimage continuous_mul
  have hsub : K ×ˢ K ⊆ (fun p : L × L => p.1 * p.2) ⁻¹' O := fun p hp =>
    hKO (Set.mul_mem_mul hp.1 hp.2)
  obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ := generalized_tube_lemma hK hK hn hsub
  refine ⟨u ∩ v, hu.inter hv, Set.subset_inter hKu hKv, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact huv (Set.mk_mem_prod ha.1 hb.2)

/-- The product `P N` of a subgroup `P` normalising a subgroup `N` is a subgroup. -/
def mulOfNormalizes (P N : Subgroup L) (hPN : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N) :
    Subgroup L where
  carrier := {x | ∃ p ∈ P, ∃ n ∈ N, x = p * n}
  one_mem' := ⟨1, P.one_mem, 1, N.one_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨p₁, hp₁, n₁, hn₁, rfl⟩ ⟨p₂, hp₂, n₂, hn₂, rfl⟩
    refine ⟨p₁ * p₂, P.mul_mem hp₁ hp₂, p₂⁻¹ * n₁ * p₂⁻¹⁻¹ * n₂,
      N.mul_mem (hPN _ (P.inv_mem hp₂) _ hn₁) hn₂, by group⟩
  inv_mem' := by
    rintro _ ⟨p, hp, n, hn, rfl⟩
    exact ⟨p⁻¹, P.inv_mem hp, p * n⁻¹ * p⁻¹, hPN _ hp _ (N.inv_mem hn), by group⟩

omit [TopologicalSpace L] [IsTopologicalGroup L] in
lemma le_mulOfNormalizes (P N : Subgroup L) (hPN : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N) :
    P ≤ mulOfNormalizes P N hPN :=
  fun p hp => ⟨p, hp, 1, N.one_mem, by simp⟩

/-- **Assembly of an NSS quotient.**  Let `U` be a set such that every subgroup contained in `U`
lies in `H` (subgroup trapping).  Let `N ≤ H` be a compact subgroup normalised by `H`, and let
`O₁ ⊆ U` be an open set containing `N` such that every subgroup `P ≤ H` contained in `O₁` lies in
`N` (this is what "`H ⧸ N` is NSS" gives).  Then there is an open subgroup `L₀ ⊇ N` normalising
`N` such that `L₀ ⧸ N` has no small subgroups. -/
theorem exists_open_subgroup_nss_quotient {U O₁ : Set L} {H N : Subgroup L}
    (hNc : IsCompact (N : Set L)) (hNH : N ≤ H) (hNn : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N)
    (htrap : ∀ P : Subgroup L, (P : Set L) ⊆ U → P ≤ H)
    (hO₁ : IsOpen O₁) (hNO₁ : (N : Set L) ⊆ O₁) (hO₁U : O₁ ⊆ U)
    (hnss : ∀ P : Subgroup L, P ≤ H → (P : Set L) ⊆ O₁ → P ≤ N) :
    ∃ L₀ : Subgroup L, IsOpen (L₀ : Set L) ∧ N ≤ L₀ ∧
      ∃ _ : (N.subgroupOf L₀).Normal, HasNoSmallSubgroups (L₀ ⧸ N.subgroupOf L₀) := by
  have hNN : (N : Set L) * N ⊆ N := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact N.mul_mem ha hb
  -- an open symmetric `W ⊇ N` with `W⁴ ⊆ O₁`
  obtain ⟨A, hA, hNA, hAA⟩ := exists_open_superset_mul_subset hNc hO₁ (hNN.trans hNO₁)
  obtain ⟨B, hB, hNB, hBB⟩ := exists_open_superset_mul_subset hNc hA (hNN.trans hNA)
  set W : Set L := B ∩ B⁻¹ with hW
  have hWo : IsOpen W := hB.inter hB.inv
  have hNW : (N : Set L) ⊆ W := fun n hn =>
    ⟨hNB hn, by simpa using hNB (N.inv_mem hn)⟩
  have hWinv : ∀ w ∈ W, w⁻¹ ∈ W := fun w hw => ⟨hw.2, by simpa using hw.1⟩
  have hW1 : (1 : L) ∈ W := hNW N.one_mem
  have hW4 : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, a * b * c * d ∈ O₁ := by
    intro a ha b hb c hc d hd
    have h1 : a * b ∈ A := hBB (Set.mul_mem_mul ha.1 hb.1)
    have h2 : c * d ∈ A := hBB (Set.mul_mem_mul hc.1 hd.1)
    have := hAA (Set.mul_mem_mul h1 h2)
    simpa [mul_assoc] using this
  -- key claim: subgroups inside `W³` lie in `N`
  have hkey : ∀ P : Subgroup L, (∀ x ∈ P, ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, x = a * b * c) → P ≤ N := by
    intro P hP
    have hPO : (P : Set L) ⊆ O₁ := by
      intro x hx
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hP x hx
      simpa using hW4 a ha b hb c hc 1 hW1
    have hPH : P ≤ H := htrap P (hPO.trans hO₁U)
    have hPN : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N := fun p hp n hn => hNn p (hPH hp) n hn
    set Q := mulOfNormalizes P N hPN
    have hQH : Q ≤ H := by
      rintro _ ⟨p, hp, n, hn, rfl⟩; exact H.mul_mem (hPH hp) (hNH hn)
    have hQO : (Q : Set L) ⊆ O₁ := by
      rintro _ ⟨p, hp, n, hn, rfl⟩
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hP p hp
      exact hW4 a ha b hb c hc n (hNW hn)
    exact (le_mulOfNormalizes P N hPN).trans (hnss Q hQH hQO)
  -- elements of `W` normalise `N`
  have hconj : ∀ w ∈ W, ∀ n ∈ N, w * n * w⁻¹ ∈ N := by
    intro w hw n hn
    have hle := hkey (N.map (MulAut.conj w).toMonoidHom) (by
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨w, hw, m, hNW hm, w⁻¹, hWinv w hw, by simp [MulAut.conj_apply]⟩)
    exact hle ⟨n, hn, by simp [MulAut.conj_apply]⟩
  set L₀ := Subgroup.closure W with hL₀
  have hWL₀ : W ⊆ L₀ := Subgroup.subset_closure
  have hL₀o : IsOpen (L₀ : Set L) :=
    Subgroup.isOpen_of_mem_nhds L₀ (g := 1) (Filter.mem_of_superset (hWo.mem_nhds hW1) hWL₀)
  have hNL₀ : N ≤ L₀ := fun n hn => hWL₀ (hNW hn)
  have hnorm : L₀ ≤ Subgroup.normalizer (N : Set L) := by
    rw [hL₀, Subgroup.closure_le]
    intro w hw
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    intro n
    constructor
    · exact hconj w hw n
    · intro h
      have := hconj w⁻¹ (hWinv w hw) _ h
      simpa [mul_assoc] using this
  have hNn₀ : (N.subgroupOf L₀).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNL₀).2 hnorm
  refine ⟨L₀, hL₀o, hNL₀, hNn₀, ?_⟩
  -- the quotient `L₀ ⧸ N` is NSS
  set N' := N.subgroupOf L₀
  set V : Set (L₀ ⧸ N') := (QuotientGroup.mk : L₀ → L₀ ⧸ N') '' (Subtype.val ⁻¹' W) with hV
  have hVo : IsOpen V :=
    QuotientGroup.isOpenMap_coe _ (hWo.preimage continuous_subtype_val)
  have hV1 : (1 : L₀ ⧸ N') ∈ V := ⟨1, hW1, rfl⟩
  refine ⟨V, hVo.mem_nhds hV1, fun Q hQ => ?_⟩
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  set P : Subgroup L := (Q.comap (QuotientGroup.mk' N')).map L₀.subtype with hP
  have hPN : P ≤ N := hkey P (by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hQ hy
    have hzy' : z⁻¹ * y ∈ N' := QuotientGroup.eq.1 hzy
    refine ⟨z, hz, ((z⁻¹ * y : L₀) : L), hNW hzy', 1, hW1, ?_⟩
    simp)
  have hxP : (x : L) ∈ P := ⟨x, hq, rfl⟩
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  exact hPN hxP

end Lovasz.NSS
end

/- NSSRelativeTrapping -/
/-!
# Buffered relative power trapping

`Lovasz.NSS.exists_buffered_power_trapping`: let `H` be a compact subgroup of a locally compact
Hausdorff group, `N ≤ H` a compact subgroup, `U ⊇ N` open, and `O₁ ⊇ N` open such that every
subgroup `P ≤ H` contained in `O₁` lies in `N` (this is what "`H ⧸ N` is NSS" provides, see
`PeterWeyl.exists_compact_normal_nss_of_compact_subgroup`).  Then there are a symmetric open `R`
with compact closure, `N ⊆ R ⊆ U`, and `k ≥ 1` such that for every `h ∈ H`,
`h, h², …, h^k ∈ closure (R⁸)` implies `h ∈ R`.

The proof chooses `R` with `closure (R⁸) ⊆ O₁` and then finds `k` by a compactness argument
along an ultrafilter: a limit `h` of counterexamples would have all its powers in
`closure (R⁸) ∩ H ⊆ O₁`, so the cyclic group it generates lies in `N ⊆ R`, while `h ∉ R`.
No quotient topology is needed.
-/

noncomputable section

open scoped Pointwise Topology
open Filter

namespace Lovasz.NSS

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma isCompact_set_pow {K : Set G} (hK : IsCompact K) : ∀ n : ℕ, IsCompact (K ^ n)
  | 0 => by rw [pow_zero]; exact isCompact_singleton
  | n + 1 => by rw [pow_succ]; exact (isCompact_set_pow hK n).mul hK

/-- A compact subgroup `N` inside an open set `O` has an open neighbourhood `C ⊇ N` with
`C⁸ ⊆ O`. -/
lemma exists_open_superset_pow_eight_subset {N : Subgroup G} (hNc : IsCompact (N : Set G))
    {O : Set G} (hO : IsOpen O) (hNO : (N : Set G) ⊆ O) :
    ∃ C : Set G, IsOpen C ∧ (N : Set G) ⊆ C ∧ C ^ 8 ⊆ O := by
  have hNN : (N : Set G) * N ⊆ N := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact N.mul_mem ha hb
  obtain ⟨A, hA, hNA, hAA⟩ := exists_open_superset_mul_subset hNc hO (hNN.trans hNO)
  obtain ⟨B, hB, hNB, hBB⟩ := exists_open_superset_mul_subset hNc hA (hNN.trans hNA)
  obtain ⟨C, hC, hNC, hCC⟩ := exists_open_superset_mul_subset hNc hB (hNN.trans hNB)
  refine ⟨C, hC, hNC, ?_⟩
  have e : C ^ 8 = ((C ^ 2) ^ 2) ^ 2 := by rw [← pow_mul, ← pow_mul]
  have h2 : C ^ 2 ⊆ B := by rw [pow_two]; exact hCC
  have h4 : (C ^ 2) ^ 2 ⊆ A := by
    rw [pow_two]; exact (Set.mul_subset_mul h2 h2).trans hBB
  rw [e, pow_two]
  exact (Set.mul_subset_mul h4 h4).trans hAA

variable [T2Space G] [LocallyCompactSpace G]

/-- **Buffered relative power trapping.**  See the module docstring. -/
theorem exists_buffered_power_trapping {H N : Subgroup G} (hHc : IsCompact (H : Set G))
    (hNc : IsCompact (N : Set G)) {U O₁ : Set G} (hU : IsOpen U) (hNU : (N : Set G) ⊆ U)
    (hO₁ : IsOpen O₁) (hNO₁ : (N : Set G) ⊆ O₁)
    (hnss : ∀ P : Subgroup G, P ≤ H → (P : Set G) ⊆ O₁ → P ≤ N) :
    ∃ R : Set G, IsOpen R ∧ R⁻¹ = R ∧ IsCompact (closure R) ∧ (N : Set G) ⊆ R ∧ R ⊆ U ∧
      ∃ k : ℕ, 1 ≤ k ∧ ∀ h ∈ H,
        (∀ j : ℕ, 1 ≤ j → j ≤ k → h ^ j ∈ closure (R ^ 8)) → h ∈ R := by
  -- the buffer `R`
  obtain ⟨C, hC, hNC, hC8⟩ := exists_open_superset_pow_eight_subset hNc hO₁ hNO₁
  obtain ⟨R₀, hR₀, hNR₀, hR₀cl, hR₀c⟩ :=
    exists_open_between_and_isCompact_closure hNc (hC.inter hU) (Set.subset_inter hNC hNU)
  set R := R₀ ∩ R₀⁻¹ with hRdef
  have hRo : IsOpen R := hR₀.inter hR₀.inv
  have hRinv : R⁻¹ = R := by rw [hRdef, Set.inter_inv, inv_inv, Set.inter_comm]
  have hNR : (N : Set G) ⊆ R := fun n hn => ⟨hNR₀ hn, by simpa using hNR₀ (N.inv_mem hn)⟩
  have hRcl : closure R ⊆ closure R₀ := closure_mono Set.inter_subset_left
  have hRc : IsCompact (closure R) := hR₀c.of_isClosed_subset isClosed_closure hRcl
  have hRU : R ⊆ U := fun x hx => ((hR₀cl (subset_closure hx.1)).2)
  have hR8 : closure (R ^ 8) ⊆ O₁ := by
    have hc8 : IsCompact (closure R ^ 8) := isCompact_set_pow hRc 8
    refine (closure_minimal (Set.pow_subset_pow_left subset_closure) hc8.isClosed).trans ?_
    refine (Set.pow_subset_pow_left (hRcl.trans ?_)).trans hC8
    exact hR₀cl.trans Set.inter_subset_left
  refine ⟨R, hRo, hRinv, hRc, hNR, hRU, ?_⟩
  -- the trapping time `k`, by compactness
  by_contra hcon
  push_neg at hcon
  have hbad : ∀ k : ℕ, ∃ h ∈ H, (∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → h ^ j ∈ closure (R ^ 8)) ∧
      h ∉ R := fun k => hcon (k + 1) (by omega)
  choose x hxH hxpow hxR using hbad
  set 𝒰 := hyperfilter ℕ
  have hle : (𝒰.map x : Filter G) ≤ 𝓟 (H : Set G) := by
    rw [Ultrafilter.coe_map]
    exact le_principal_iff.2 (mem_map.2 (univ_mem' fun k => hxH k))
  obtain ⟨h, hhH, hlim⟩ := hHc.ultrafilter_le_nhds (𝒰.map x) hle
  have hlim' : Tendsto x (𝒰 : Filter ℕ) (𝓝 h) := hlim
  -- `h ∉ R`
  have hhR : h ∉ R := fun hh => by
    obtain ⟨k, hk⟩ := (hlim'.eventually (hRo.mem_nhds hh)).exists
    exact hxR k hk
  -- all positive powers of `h` lie in `closure (R⁸)`
  have hpow : ∀ j : ℕ, 1 ≤ j → h ^ j ∈ closure (R ^ 8) := by
    intro j hj
    have hev : ∀ᶠ k in (𝒰 : Filter ℕ), x k ^ j ∈ closure (R ^ 8) := by
      have : ∀ᶠ k in (cofinite : Filter ℕ), j ≤ k + 1 := by
        rw [Nat.cofinite_eq_atTop]
        exact eventually_atTop.2 ⟨j, fun k hk => by omega⟩
      filter_upwards [hyperfilter_le_cofinite this] with k hk using hxpow k j hj hk
    exact isClosed_closure.mem_of_tendsto (hlim'.pow j) hev
  -- the cyclic group generated by `h` lies in `O₁`, hence in `N`
  have hR8inv : (closure (R ^ 8))⁻¹ = closure (R ^ 8) := by
    rw [inv_closure, ← inv_pow, hRinv]
  have h1R : (1 : G) ∈ R := hNR N.one_mem
  have hzp : (Subgroup.zpowers h : Set G) ⊆ O₁ := by
    rintro _ ⟨m, rfl⟩
    apply hR8
    rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [Int.natCast_zero, zpow_zero]
        exact subset_closure (Set.one_mem_pow h1R)
      · simpa using hpow j hj
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [Int.natCast_zero, neg_zero, zpow_zero]
        exact subset_closure (Set.one_mem_pow h1R)
      · rw [← hR8inv]
        simpa using hpow j hj
  have hzH : Subgroup.zpowers h ≤ H := (Subgroup.zpowers_le).2 hhH
  exact hhR (hNR (hnss _ hzH hzp (Subgroup.mem_zpowers h)))

end Lovasz.NSS
end

/- CompactPositiveEigen -/
/-!
# Two small facts about compact operators

The pinned Mathlib has no spectral theorem for compact operators (in particular neither the
Fredholm alternative `IsCompactOperator.hasEigenvalue_iff_mem_spectrum` nor a real-scalar
spectral-radius/norm identity is available), so the two facts needed for weak Peter–Weyl are proved
directly here.

* `Lovasz.CompactOp.exists_pos_eigenvalue_of_compact_positive`: a compact symmetric operator on a
  real Hilbert space whose quadratic form is nonnegative and somewhere positive has a positive
  eigenvalue (proved with a maximizing sequence for the quadratic form on the unit sphere).
* `Lovasz.CompactOp.finiteDimensional_eigenspace_of_compact_ne_zero`: the eigenspace of a compact
  operator at a nonzero eigenvalue is finite-dimensional.
-/

noncomputable section

open scoped InnerProductSpace Pointwise
open Filter Topology Metric

namespace Lovasz.CompactOp

section Eigenspace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

omit [CompleteSpace 𝕜] in
/-- The eigenspace `{v | T v = c • v}` of a continuous linear map is closed. -/
lemma isClosed_eigenspace (T : E →L[𝕜] E) (c : 𝕜) :
    IsClosed ((Module.End.eigenspace (T : E →ₗ[𝕜] E) c : Submodule 𝕜 E) : Set E) := by
  have : ((Module.End.eigenspace (T : E →ₗ[𝕜] E) c : Submodule 𝕜 E) : Set E) =
      {v | T v = c • v} := by
    ext v; simp
  rw [this]
  exact isClosed_eq T.continuous (continuous_const_smul c)

/-- **A nonzero eigenspace of a compact operator is finite-dimensional.** -/
theorem finiteDimensional_eigenspace_of_compact_ne_zero (T : E →L[𝕜] E)
    (hT : IsCompactOperator T) {c : 𝕜} (hc : c ≠ 0) :
    FiniteDimensional 𝕜 (Module.End.eigenspace (T : E →ₗ[𝕜] E) c) := by
  set V := Module.End.eigenspace (T : E →ₗ[𝕜] E) c
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (1 : ℝ)
  have hKc : IsCompact (closedBall (0 : E) 1 ∩ (c⁻¹ • K)) :=
    (hK.smul c⁻¹).inter_left isClosed_closedBall
  have hemb : Topology.IsClosedEmbedding (Subtype.val : V → E) :=
    (isClosed_eigenspace T c).isClosedEmbedding_subtypeVal
  have hball : closedBall (0 : V) 1 = Subtype.val ⁻¹' (closedBall (0 : E) 1 ∩ (c⁻¹ • K)) := by
    ext ⟨v, hv⟩
    simp only [mem_closedBall, dist_zero_right, Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨by simpa using h, ?_⟩
      have hTv : T v = c • v := Module.End.mem_eigenspace_iff.1 hv
      refine ⟨T v, hTK ⟨v, by simpa using h, rfl⟩, ?_⟩
      simp [hTv, smul_smul, inv_mul_cancel₀ hc]
    · rintro ⟨h, -⟩
      simpa using h
  have : IsCompact (closedBall (0 : V) 1) := by
    rw [hball]; exact hemb.isCompact_preimage hKc
  exact FiniteDimensional.of_isCompact_closedBall₀ 𝕜 one_pos this

end Eigenspace

section Positive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz for the nonnegative symmetric form `(x, y) ↦ ⟪T x, y⟫`. -/
lemma inner_sq_le_of_nonneg (T : E →L[ℝ] E) (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (x y : E) :
    ⟪T x, y⟫_ℝ ^ 2 ≤ ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ := by
  have key : ∀ t : ℝ, 0 ≤ ⟪T y, y⟫_ℝ * (t * t) + 2 * ⟪T x, y⟫_ℝ * t + ⟪T x, x⟫_ℝ := by
    intro t
    have h := hpos (x + t • y)
    have hyx : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := by
      rw [hsym, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real] at h
    rw [hyx] at h
    nlinarith [h]
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

/-- **A positive compact operator with a positive quadratic value has a positive eigenvalue.**

Let `T` be a compact symmetric operator on a real Hilbert space with `⟪T x, x⟫ ≥ 0` for all `x`
and `⟪T x₀, x₀⟫ > 0` for some `x₀`.  Then `T v = c • v` for some `c > 0` and `v ≠ 0`. -/
theorem exists_pos_eigenvalue_of_compact_positive (T : E →L[ℝ] E) (hT : IsCompactOperator T)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ)
    (hx₀ : ∃ x, 0 < ⟪T x, x⟫_ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ v : E, v ≠ 0 ∧ T v = c • v := by
  set q : E → ℝ := fun x => ⟪T x, x⟫_ℝ with hq
  set S : Set ℝ := q '' sphere (0 : E) 1 with hS
  have hqbound : ∀ x, q x ≤ ‖T‖ * ‖x‖ ^ 2 := by
    intro x
    calc q x ≤ ‖T x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ ‖T‖ * ‖x‖ * ‖x‖ := by gcongr; exact T.le_opNorm x
      _ = ‖T‖ * ‖x‖ ^ 2 := by ring
  have hbdd : BddAbove S := ⟨‖T‖, by
    rintro _ ⟨x, hx, rfl⟩
    have := hqbound x
    rw [mem_sphere_zero_iff_norm] at hx
    simpa [hx] using this⟩
  have hqscale : ∀ (x : E) (t : ℝ), q (t • x) = t ^ 2 * q x := by
    intro x t
    simp only [hq, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  -- normalizing
  have hnorm : ∀ x : E, x ≠ 0 → (‖x‖⁻¹ • x) ∈ sphere (0 : E) 1 := by
    intro x hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  obtain ⟨x₀, hx₀⟩ := hx₀
  have hx₀ne : x₀ ≠ 0 := by rintro rfl; simp at hx₀
  set c := sSup S with hc
  have hSne : S.Nonempty := ⟨_, ‖x₀‖⁻¹ • x₀, hnorm x₀ hx₀ne, rfl⟩
  have hcpos : 0 < c := by
    have h1 : q (‖x₀‖⁻¹ • x₀) ≤ c := le_csSup hbdd ⟨_, hnorm x₀ hx₀ne, rfl⟩
    have h2 : 0 < q (‖x₀‖⁻¹ • x₀) := by
      rw [hqscale]
      exact mul_pos (by positivity) hx₀
    linarith
  have hqle : ∀ x : E, q x ≤ c * ‖x‖ ^ 2 := by
    intro x
    by_cases hx : x = 0
    · simp [hq, hx]
    have h1 : q (‖x‖⁻¹ • x) ≤ c := le_csSup hbdd ⟨_, hnorm x hx, rfl⟩
    rw [hqscale] at h1
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [inv_pow] at h1
    have := (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ‖x‖ ^ 2)).1 h1
    linarith
  -- `‖T x‖² ≤ c * q x`
  have hTx : ∀ x : E, ‖T x‖ ^ 2 ≤ c * q x := by
    intro x
    have hcs := inner_sq_le_of_nonneg T hsym hpos x (T x)
    rw [real_inner_self_eq_norm_sq] at hcs
    have h2 := hqle (T x)
    have hq0 := hpos x
    by_cases h0 : ‖T x‖ = 0
    · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hcpos.le hq0
    have hpos' : 0 < ‖T x‖ ^ 2 := by positivity
    have : (‖T x‖ ^ 2) ^ 2 ≤ q x * (c * ‖T x‖ ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left h2 hq0)
    nlinarith
  -- the defect estimate on the unit sphere
  have hdefect : ∀ x : E, ‖x‖ = 1 → ‖T x - c • x‖ ^ 2 ≤ c * (c - q x) := by
    intro x hx
    rw [← real_inner_self_eq_norm_sq]
    have hsx : ⟪x, T x⟫_ℝ = q x := by rw [real_inner_comm]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hx, hsx]
    have := hTx x
    simp only [hq] at this ⊢
    nlinarith
  -- a maximizing sequence
  have hseq : ∀ n : ℕ, ∃ x : E, ‖x‖ = 1 ∧ c - 1 / ((n : ℝ) + 1) < q x := by
    intro n
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hSne
      (show c - 1 / ((n : ℝ) + 1) < c by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    exact ⟨x, by simpa using hx, hlt⟩
  choose x hxn hxq using hseq
  have hdef0 : Tendsto (fun n => T (x n) - c • x n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun n => ‖T (x n) - c • x n‖ ^ 2) atTop (𝓝 0) := by
      have hbnd : Tendsto (fun n : ℕ => c * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul c
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) hbnd
      have h1 := hdefect (x n) (hxn n)
      have h2 : q (x n) ≤ c := le_csSup hbdd ⟨x n, by simpa using hxn n, rfl⟩
      have h3 := hxq n
      calc ‖T (x n) - c • x n‖ ^ 2 ≤ c * (c - q (x n)) := h1
        _ ≤ c * (1 / ((n : ℝ) + 1)) := by gcongr; linarith
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  -- compactness
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (1 : ℝ)
  obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq (x := fun n => T (x n))
    (fun n => hTK ⟨x n, by simp [hxn n], rfl⟩)
  set v : E := c⁻¹ • y with hv
  have hxv : Tendsto (fun n => x (φ n)) atTop (𝓝 v) := by
    have h1 : Tendsto (fun n => T (x (φ n)) - (T (x (φ n)) - c • x (φ n))) atTop (𝓝 (y - 0)) :=
      hy.sub (hdef0.comp hφ.tendsto_atTop)
    have h2 : Tendsto (fun n => c⁻¹ • (T (x (φ n)) - (T (x (φ n)) - c • x (φ n)))) atTop
        (𝓝 (c⁻¹ • (y - 0))) := h1.const_smul c⁻¹
    simpa [smul_smul, inv_mul_cancel₀ hcpos.ne', hv] using h2
  have hTv : T v = c • v := by
    have h1 : Tendsto (fun n => T (x (φ n))) atTop (𝓝 (T v)) :=
      (T.continuous.tendsto v).comp hxv
    have h2 : T v = y := tendsto_nhds_unique h1 hy
    rw [h2, hv, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  have hvnorm : ‖v‖ = 1 := by
    have h1 : Tendsto (fun n => ‖x (φ n)‖) atTop (𝓝 ‖v‖) := hxv.norm
    have h2 : Tendsto (fun n => ‖x (φ n)‖) atTop (𝓝 1) := by simp [hxn]
    exact tendsto_nhds_unique h1 h2
  exact ⟨c, hcpos, v, fun h => by rw [h] at hvnorm; simp at hvnorm, hTv⟩

end Positive

end Lovasz.CompactOp
end

/- CompactCovariance -/
/-!
# Covariance operators of an orbit, and detection of a single group element

Let `H` be a compact group with a Haar probability measure `μ`, acting on a real
Hilbert space `E` by linear isometries `π : H →* (E ≃ₗᵢ[ℝ] E)`, assumed only *strongly* continuous
(`h ↦ π h x` continuous for every `x`).

For a vector `v` the covariance operator `covariance μ π v = ∫ h, R (π h v) dμ` averages the
rank-one operators `R w = ⟪w, ·⟫ • w` along the orbit of `v`.  It is compact, symmetric,
nonnegative, positive at `v` (if `v ≠ 0`) and commutes with every `π k`.

The main result is `Lovasz.Covariance.exists_finiteDimensional_invariant_moved`: if `π g ≠ 1`,
there is a finite-dimensional `H`-invariant subspace on which `π g` acts nontrivially.
-/

noncomputable section

open scoped InnerProductSpace
open MeasureTheory Filter Topology Metric

namespace Lovasz.Covariance

section RankOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rank-one operator `x ↦ ⟪w, x⟫ • w`. -/
noncomputable def rankOne (w : E) : E →L[ℝ] E := (innerSL ℝ w).smulRight w

@[simp] lemma rankOne_apply (w x : E) : rankOne w x = ⟪w, x⟫_ℝ • w := by
  simp [rankOne]

lemma continuous_rankOne : Continuous (rankOne : E → E →L[ℝ] E) := by
  unfold rankOne; fun_prop

/-- `‖R a - R b‖ ≤ (‖a‖ + ‖b‖) ‖a - b‖`. -/
lemma rankOne_norm_sub_le (a b : E) : ‖rankOne a - rankOne b‖ ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have e : (rankOne a - rankOne b) x = ⟪a - b, x⟫_ℝ • a + ⟪b, x⟫_ℝ • (a - b) := by
    simp only [ContinuousLinearMap.sub_apply, rankOne_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [e]
  calc ‖⟪a - b, x⟫_ℝ • a + ⟪b, x⟫_ℝ • (a - b)‖
      ≤ ‖⟪a - b, x⟫_ℝ • a‖ + ‖⟪b, x⟫_ℝ • (a - b)‖ := norm_add_le _ _
    _ ≤ (‖a - b‖ * ‖x‖) * ‖a‖ + (‖b‖ * ‖x‖) * ‖a - b‖ := by
        rw [norm_smul, norm_smul]
        gcongr
        · exact abs_real_inner_le_norm _ _
        · exact abs_real_inner_le_norm _ _
    _ = (‖a‖ + ‖b‖) * ‖a - b‖ * ‖x‖ := by ring

/-- Rank-one operators are compact. -/
lemma isCompactOperator_rankOne (w : E) : IsCompactOperator (rankOne w) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (rankOne w : E →ₗ[ℝ] E) one_pos).2 ?_
  refine ⟨(fun t : ℝ => t • w) '' Set.Icc (-‖w‖) ‖w‖,
    isCompact_Icc.image (continuous_id.smul continuous_const), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff] at hx
  refine ⟨⟪w, x⟫_ℝ, ?_, by simp⟩
  have h1 := abs_real_inner_le_norm w x
  have h2 : ‖w‖ * ‖x‖ ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  exact abs_le.1 (h1.trans h2)

end RankOne

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]
  (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (π : H →* (E ≃ₗᵢ[ℝ] E))

/-- The covariance operator `∫ h, R (π h v) dμ(h)` of the orbit of `v`. -/
noncomputable def covariance (v : E) : E →L[ℝ] E := ∫ h, rankOne (π h v) ∂μ

variable {π}

section Continuity

variable (hπ : ∀ x : E, Continuous fun h => π h x)
include hπ

omit [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H]
  [BorelSpace H] [CompleteSpace E] in
lemma continuous_rankOne_orbit (v : E) : Continuous fun h => rankOne (π h v) :=
  continuous_rankOne.comp (hπ v)

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ]
  [CompleteSpace E] in
lemma integrable_rankOne_orbit (v : E) : Integrable (fun h => rankOne (π h v)) μ :=
  (continuous_rankOne_orbit hπ v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] [CompleteSpace E] in
lemma covariance_apply (v x : E) :
    covariance μ π v x = ∫ h, ⟪π h v, x⟫_ℝ • π h v ∂μ := by
  rw [covariance, ContinuousLinearMap.integral_apply (integrable_rankOne_orbit μ hπ v)]
  simp

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] [CompleteSpace E] in
lemma integrable_orbit_smul (v x : E) :
    Integrable (fun h => ⟪π h v, x⟫_ℝ • π h v) μ := by
  have := (integrable_rankOne_orbit μ hπ v).apply_continuousLinearMap x
  simpa using this

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] in
lemma covariance_inner (v x y : E) :
    ⟪covariance μ π v x, y⟫_ℝ = ∫ h, ⟪π h v, x⟫_ℝ * ⟪π h v, y⟫_ℝ ∂μ := by
  rw [real_inner_comm, covariance_apply μ hπ, ← integral_inner (integrable_orbit_smul μ hπ v x)]
  congr 1
  ext h
  rw [inner_smul_right, real_inner_comm (π h v) y]

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] in
lemma covariance_isSymmetric (v x y : E) :
    ⟪covariance μ π v x, y⟫_ℝ = ⟪x, covariance μ π v y⟫_ℝ := by
  rw [covariance_inner μ hπ, real_inner_comm, covariance_inner μ hπ]
  congr 1; ext h; ring

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] in
lemma covariance_nonneg (v x : E) : 0 ≤ ⟪covariance μ π v x, x⟫_ℝ := by
  rw [covariance_inner μ hπ]
  exact integral_nonneg fun h => mul_self_nonneg _

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] in
lemma covariance_pos_on_self {v : E} (hv : v ≠ 0) : 0 < ⟪covariance μ π v v, v⟫_ℝ := by
  rw [covariance_inner μ hπ]
  have hc : Continuous fun h => ⟪π h v, v⟫_ℝ * ⟪π h v, v⟫_ℝ := by
    have := Continuous.inner (𝕜 := ℝ) (hπ v) (continuous_const (y := v))
    exact this.mul this
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    (HasCompactSupport.of_compactSpace _) (fun h => mul_self_nonneg _) ?_
  simp only [map_one, LinearIsometryEquiv.coe_one, id_eq, real_inner_self_eq_norm_sq]
  positivity

omit [IsProbabilityMeasure μ] in
lemma covariance_commutes (v x : E) (k : H) :
    π k (covariance μ π v x) = covariance μ π v (π k x) := by
  rw [covariance_apply μ hπ, covariance_apply μ hπ]
  have h1 : π k (∫ h, ⟪π h v, x⟫_ℝ • π h v ∂μ) = ∫ h, π k (⟪π h v, x⟫_ℝ • π h v) ∂μ :=
    ((π k).toLinearIsometry.integral_comp_comm _).symm
  rw [h1, ← integral_mul_left_eq_self (fun h => ⟪π h v, π k x⟫_ℝ • π h v) k]
  congr 1
  ext h
  simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_smul,
    LinearIsometryEquiv.inner_map_map]

omit [IsTopologicalGroup H] in
lemma covariance_isCompact (v : E) : IsCompactOperator (covariance μ π v) := by
  have hconv : Convex ℝ {T : E →L[ℝ] E | IsCompactOperator T} := by
    intro S hS T hT a b _ _ _
    exact (hS.smul a).add (hT.smul b)
  exact hconv.integral_mem isClosed_setOf_isCompactOperator
    (Filter.Eventually.of_forall fun h => isCompactOperator_rankOne _)
    (integrable_rankOne_orbit μ hπ v)

include μ in
/-- **Single-element detection.**  If `π g` moves some vector, there is a finite-dimensional
subspace, invariant under every `π h`, on which `π g` acts nontrivially. -/
theorem exists_finiteDimensional_invariant_moved {g : H} {x : E} (hx : π g x ≠ x) :
    ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧ (∀ h : H, ∀ y ∈ V, π h y ∈ V) ∧
      ∃ w ∈ V, π g w ≠ w := by
  set U := π g with hU
  -- the fixed space of `U` and its orthogonal complement
  set F : Submodule ℝ E :=
    Module.End.eigenspace ((U.toContinuousLinearEquiv : E →L[ℝ] E) : E →ₗ[ℝ] E) 1 with hF
  have hmemF : ∀ y, y ∈ F ↔ U y = y := by
    intro y; simp [hF]
  set M : Submodule ℝ E := Fᗮ with hM
  set v : E := U x - x with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 hx
  have hvM : v ∈ M := by
    rw [hM, Submodule.mem_orthogonal]
    intro f hf
    have hUf : U f = f := (hmemF f).1 hf
    have : ⟪f, U x⟫_ℝ = ⟪f, x⟫_ℝ := by
      conv_lhs => rw [← hUf]
      exact U.inner_map_map f x
    rw [hv, inner_sub_right, this, sub_self]
  set C := covariance μ π v with hC
  -- `C` preserves `F`, hence (being symmetric) preserves `M`
  have hCF : ∀ f ∈ F, C f ∈ F := by
    intro f hf
    rw [hmemF] at hf ⊢
    rw [hC, hU, covariance_commutes μ hπ, ← hU, hf]
  have hCM : ∀ y ∈ M, C y ∈ M := by
    intro y hy
    rw [hM, Submodule.mem_orthogonal] at hy ⊢
    intro f hf
    rw [← covariance_isSymmetric μ hπ]
    exact hy _ (hCF f hf)
  -- the restriction of `C` to `M`
  set CM : M →L[ℝ] M := (C.comp M.subtypeL).codRestrict M (fun y => hCM y y.2) with hCMdef
  have hCMapply : ∀ y : M, (CM y : E) = C y := fun y => rfl
  have hCMc : IsCompactOperator CM := by
    have h1 : IsCompactOperator (C.comp M.subtypeL) :=
      (covariance_isCompact μ hπ v).comp_clm M.subtypeL
    exact h1.codRestrict (fun y => hCM y y.2) (Submodule.isClosed_orthogonal F)
  obtain ⟨c, hc, w, hw0, hw⟩ := Lovasz.CompactOp.exists_pos_eigenvalue_of_compact_positive CM
    hCMc
    (fun a b => by
      simp only [Submodule.coe_inner, hCMapply]
      exact covariance_isSymmetric μ hπ v a b)
    (fun a => by
      simp only [Submodule.coe_inner, hCMapply]
      exact covariance_nonneg μ hπ v a)
    ⟨⟨v, hvM⟩, by
      simp only [Submodule.coe_inner, hCMapply]
      exact covariance_pos_on_self μ hπ hv0⟩
  have hCw : C w = c • (w : E) := by
    have := congrArg Subtype.val hw
    simpa [hCMapply] using this
  refine ⟨Module.End.eigenspace (C : E →ₗ[ℝ] E) c,
    Lovasz.CompactOp.finiteDimensional_eigenspace_of_compact_ne_zero C
      (covariance_isCompact μ hπ v) hc.ne', ?_, w, ?_, ?_⟩
  · intro h y hy
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    change C (π h y) = c • π h y
    change C y = c • y at hy
    rw [hC, ← covariance_commutes μ hπ, ← hC, hy, map_smul]
  · rw [Module.End.mem_eigenspace_iff]; exact hCw
  · intro hUw
    have hwF : (w : E) ∈ F := (hmemF w).2 hUw
    have hwM : (w : E) ∈ M := w.2
    have : ⟪(w : E), (w : E)⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hwM _ hwF
    rw [inner_self_eq_zero] at this
    exact hw0 (Subtype.ext this)

end Continuity

end Lovasz.Covariance
end

/- WeakPeterWeyl -/
/-!
# Weak Peter–Weyl for compact groups, and compact NSS quotients

* `Lovasz.PeterWeyl.leftReg`: the left regular representation of a compact group on `L²(H, μ)`,
  `(leftReg μ g f)(x) = f (g⁻¹ x)`, by linear isometries.  Its strong continuity is Mathlib's
  continuity of the `Hᵈᵐᵃ`-action on `Lp`.
* `Lovasz.PeterWeyl.leftReg_moves`: the regular representation is faithful.
* `Lovasz.PeterWeyl.exists_invariant_subspace_fixer_subset`: for an open `O ∋ 1` there is a
  finite-dimensional invariant subspace of `L²(H, μ)` whose pointwise fixer lies in `O`
  (covariance operators + single-element detection + compactness of `Oᶜ`).
* `Lovasz.PeterWeyl.weak_peter_weyl`: every compact Hausdorff group has, for each open `O ∋ 1`,
  a continuous orthogonal finite-dimensional representation whose kernel lies in `O`.
* `Lovasz.PeterWeyl.exists_normal_nss_quotient`: there is a closed normal `N ⊆ O` such that `H ⧸ N`
  has no small subgroups, together with the concrete "subgroups near `N` lie in `N`" form used
  in `NSSAssembly.lean`.
-/

noncomputable section

open scoped ENNReal Pointwise Topology
open MeasureTheory DomMulAct Filter

namespace Lovasz.PeterWeyl

/-! ### Restricting an isometric action to an invariant subspace -/

section Restrict

variable {H : Type*} [Group H] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (π : H →* (E ≃ₗᵢ[ℝ] E)) (V : Submodule ℝ E) (hV : ∀ h : H, ∀ y ∈ V, π h y ∈ V)

/-- The restriction of `π h` to an invariant subspace, as a continuous linear map. -/
noncomputable def restrictCLM (h : H) : V →L[ℝ] V :=
  (((π h).toContinuousLinearEquiv : E →L[ℝ] E).comp V.subtypeL).codRestrict V
    (fun y => hV h y y.2)

@[simp] lemma coe_restrictCLM_apply (h : H) (y : V) :
    ((restrictCLM π V hV h y : V) : E) = π h y := rfl

/-- The restricted representation `H →* (V →L[ℝ] V)ˣ`. -/
noncomputable def restrictRep : H →* (V →L[ℝ] V)ˣ where
  toFun h :=
    { val := restrictCLM π V hV h
      inv := restrictCLM π V hV h⁻¹
      val_inv := by
        ext y
        change π h (π h⁻¹ y) = y
        rw [show π h (π h⁻¹ y) = (π h * π h⁻¹) y from rfl, ← map_mul, mul_inv_cancel, map_one]
        rfl
      inv_val := by
        ext y
        change π h⁻¹ (π h y) = y
        rw [show π h⁻¹ (π h y) = (π h⁻¹ * π h) y from rfl, ← map_mul, inv_mul_cancel, map_one]
        rfl }
  map_one' := by
    ext y
    change π 1 y = y
    rw [map_one]; rfl
  map_mul' g h := by
    ext y
    change π (g * h) y = π g (π h y)
    rw [map_mul]; rfl

lemma restrictRep_apply (h : H) (y : V) :
    (((restrictRep π V hV h : V →L[ℝ] V) y : V) : E) = π h y := rfl

lemma norm_restrictRep_apply (h : H) (y : V) :
    ‖(restrictRep π V hV h : V →L[ℝ] V) y‖ = ‖y‖ := by
  rw [← Submodule.norm_coe, restrictRep_apply, LinearIsometryEquiv.norm_map, Submodule.norm_coe]

lemma restrictRep_eq_one_iff (h : H) :
    restrictRep π V hV h = 1 ↔ ∀ y ∈ V, π h y = y := by
  constructor
  · intro hh y hy
    have := congrArg (fun u : (V →L[ℝ] V)ˣ => (((u : V →L[ℝ] V) ⟨y, hy⟩ : V) : E)) hh
    simpa [restrictRep_apply] using this
  · intro hh
    ext y
    simp [restrictRep_apply, hh y y.2]

lemma continuous_restrictRep [TopologicalSpace H] [IsTopologicalGroup H] [FiniteDimensional ℝ V]
    (hπ : ∀ x : E, Continuous fun h => π h x) : Continuous (restrictRep π V hV) := by
  have hval : ∀ f : H → H, Continuous f →
      Continuous fun h => (restrictCLM π V hV (f h) : V →L[ℝ] V) := by
    intro f hf
    rw [continuous_clm_apply]
    intro y
    exact ((hπ y).comp hf).subtype_mk _
  rw [Units.continuous_iff]
  exact ⟨hval id continuous_id, hval (·⁻¹) continuous_inv⟩

end Restrict

/-! ### The left regular representation -/

section Regular

local instance fact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [T2Space H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]

/-- The left regular representation of `H` on `L²(H, μ)`: `(leftReg μ g f)(x) = f (g⁻¹ x)`. -/
noncomputable def leftReg : H →* (Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ) where
  toFun g :=
    { DistribMulAction.toLinearEquiv ℝ (Lp ℝ 2 μ) (mk g⁻¹) with
      norm_map' := norm_smul_Lp _ }
  map_one' := by
    ext1 f
    simp
  map_mul' g h := by
    ext1 f
    simp
    letI : SemigroupAction Hᵈᵐᵃ (Lp ℝ 2 μ) :=
      (inferInstance : MulAction Hᵈᵐᵃ (Lp ℝ 2 μ)).toSemigroupAction
    exact mul_smul ((mk g)⁻¹) ((mk h)⁻¹) f

omit [CompactSpace H] [T2Space H] in
lemma leftReg_apply (g : H) (f : Lp ℝ 2 μ) : leftReg μ g f = mk g⁻¹ • f := rfl

/-- Strong continuity of the left regular representation. -/
lemma continuous_leftReg (f : Lp ℝ 2 μ) : Continuous fun g => leftReg μ g f := by
  simp only [leftReg_apply]
  exact (continuous_mk.comp continuous_inv).smul continuous_const

/-- The left regular representation is faithful. -/
lemma leftReg_moves [IsFiniteMeasure μ] {g : H} (hg : g ≠ 1) : ∃ f, leftReg μ g f ≠ f := by
  obtain ⟨u, hu, hu1, hug⟩ := CompletelyRegularSpace.completely_regular (1 : H) {g⁻¹}
    isClosed_singleton (by simpa [eq_comm] using hg)
  set F : C(H, ℝ) := ⟨fun x => (u x : ℝ), continuous_subtype_val.comp hu⟩ with hF
  set G : C(H, ℝ) := F.comp ⟨fun x => g⁻¹ * x, continuous_const.mul continuous_id⟩ with hG
  refine ⟨ContinuousMap.toLp 2 μ ℝ F, fun heq => ?_⟩
  have htrans : leftReg μ g (ContinuousMap.toLp 2 μ ℝ F) = ContinuousMap.toLp 2 μ ℝ G := by
    apply Lp.ext
    rw [leftReg_apply]
    refine (smul_Lp_ae_eq _ _).trans ?_
    refine EventuallyEq.trans ?_ (ContinuousMap.coeFn_toLp μ G).symm
    have := (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ F)
    simpa [Function.comp_def, hG] using this
  rw [htrans] at heq
  have hGF : G = F := ContinuousMap.toLp_injective μ heq
  have := congrArg (fun k : C(H, ℝ) => k 1) hGF
  simp only [hG, hF, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_one] at this
  rw [hug (Set.mem_singleton _), hu1] at this
  simp at this

/-- **Finite-dimensional invariant subspace with small fixer.**  For an open `O ∋ 1` there is a
finite-dimensional subspace of `L²(H, μ)`, invariant under the left regular representation,
such that every `h` fixing it pointwise lies in `O`. -/
theorem exists_invariant_subspace_fixer_subset [IsProbabilityMeasure μ] {O : Set H}
    (hO : IsOpen O) (h1 : (1 : H) ∈ O) :
    ∃ V : Submodule ℝ (Lp ℝ 2 μ), FiniteDimensional ℝ V ∧
      (∀ h : H, ∀ y ∈ V, leftReg μ h y ∈ V) ∧
      ∀ h : H, (∀ y ∈ V, leftReg μ h y = y) → h ∈ O := by
  have hdet : ∀ g : (Oᶜ : Set H), ∃ V : Submodule ℝ (Lp ℝ 2 μ), FiniteDimensional ℝ V ∧
      (∀ h : H, ∀ y ∈ V, leftReg μ h y ∈ V) ∧ ∃ w ∈ V, leftReg μ g w ≠ w := by
    intro g
    have hg : (g : H) ≠ 1 := fun h => g.2 (h ▸ h1)
    obtain ⟨f, hf⟩ := leftReg_moves μ hg
    exact Covariance.exists_finiteDimensional_invariant_moved μ (continuous_leftReg μ) hf
  choose V hVfd hVinv hVmove using hdet
  set W : (Oᶜ : Set H) → Set H := fun g => {h | ∃ w ∈ V g, leftReg μ h w ≠ w} with hW
  have hWo : ∀ g, IsOpen (W g) := by
    intro g
    have : W g = ⋃ w ∈ V g, {h | leftReg μ h w ≠ w} := by ext h; simp [hW]
    rw [this]
    exact isOpen_biUnion fun w _ => isOpen_ne_fun (continuous_leftReg μ w) continuous_const
  have hcover : (Oᶜ : Set H) ⊆ ⋃ g, W g := fun g hg =>
    Set.mem_iUnion.2 ⟨⟨g, hg⟩, hVmove ⟨g, hg⟩⟩
  obtain ⟨t, ht⟩ := hO.isClosed_compl.isCompact.elim_finite_subcover W hWo hcover
  haveI : ∀ g, FiniteDimensional ℝ (V g) := hVfd
  refine ⟨t.sup V, Submodule.finiteDimensional_finset_sup t V, ?_, ?_⟩
  · intro h
    have hle : t.sup V ≤ (t.sup V).comap (leftReg μ h).toLinearEquiv.toLinearMap := by
      refine Finset.sup_le fun g hg => ?_
      intro y hy
      exact Finset.le_sup (f := V) hg (hVinv g h y hy)
    exact fun y hy => hle hy
  · intro h hfix
    by_contra hhO
    obtain ⟨g, hgt, hhg⟩ := Set.mem_iUnion₂.1 (ht hhO)
    obtain ⟨w, hwV, hw⟩ := hhg
    exact hw (hfix w (Finset.le_sup (f := V) hgt hwV))

end Regular

/-! ### Weak Peter–Weyl and the compact NSS quotient -/

section Main

universe u

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [T2Space H]

/-- **Weak Peter–Weyl.**  For every open neighbourhood `O` of the identity in a compact Hausdorff
group `H`, there is a continuous orthogonal representation of `H` on a finite-dimensional real
inner product space whose kernel is contained in `O`. -/
theorem weak_peter_weyl {O : Set H} (hO : IsOpen O) (h1 : (1 : H) ∈ O) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (ρ : H →* (V →L[ℝ] V)ˣ),
      Continuous ρ ∧ (∀ h v, ‖(ρ h : V →L[ℝ] V) v‖ = ‖v‖) ∧ ∀ h, ρ h = 1 → h ∈ O := by
  borelize H
  set μ : Measure H := Measure.haarMeasure ⊤ with hμ
  haveI : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (G := H) (K₀ := ⊤)⟩
  obtain ⟨V, hfd, hinv, hfix⟩ := exists_invariant_subspace_fixer_subset μ hO h1
  exact ⟨V, inferInstance, inferInstance, hfd, restrictRep (leftReg μ) V hinv,
    continuous_restrictRep _ _ _ (continuous_leftReg μ), norm_restrictRep_apply _ _ _,
    fun h hh => hfix h ((restrictRep_eq_one_iff _ _ _ h).1 hh)⟩

/-- **Compact NSS quotient.**  For every open neighbourhood `O` of the identity in a compact
Hausdorff group `H` there is a closed normal subgroup `N ⊆ O` such that `H ⧸ N` has no small
subgroups.  Concretely, there is an open `O₁` with `N ⊆ O₁ ⊆ O` such that every subgroup contained
in `O₁` lies in `N`. -/
theorem exists_normal_nss_quotient {O : Set H} (hO : IsOpen O) (h1 : (1 : H) ∈ O) :
    ∃ N : Subgroup H, ∃ _ : N.Normal, IsClosed (N : Set H) ∧ (N : Set H) ⊆ O ∧
      NSS.HasNoSmallSubgroups (H ⧸ N) ∧
      ∃ O₁ : Set H, IsOpen O₁ ∧ (N : Set H) ⊆ O₁ ∧ O₁ ⊆ O ∧
        ∀ P : Subgroup H, (P : Set H) ⊆ O₁ → P ≤ N := by
  obtain ⟨V, _, _, _, ρ, hρ, -, hker⟩ := weak_peter_weyl hO h1
  obtain ⟨W, hW, hWsub⟩ := NSS.units_hasNoSmallSubgroups (E := V →L[ℝ] V)
  have hmap : ∀ P : Subgroup H, (P : Set H) ⊆ ρ ⁻¹' W → P ≤ ρ.ker := by
    intro P hP
    have : P.map ρ = ⊥ := hWsub _ (by
      rintro _ ⟨p, hp, rfl⟩
      exact hP hp)
    exact (Subgroup.map_eq_bot_iff P).1 this
  refine ⟨ρ.ker, inferInstance, ?_, fun n hn => hker n hn, ?_, ?_⟩
  · have : (ρ.ker : Set H) = ρ ⁻¹' {1} := by ext; simp
    rw [this]
    exact isClosed_singleton.preimage hρ
  · set ρbar := QuotientGroup.kerLift ρ
    have hρbar : Continuous ρbar :=
      (QuotientGroup.isQuotientMap_mk ρ.ker).continuous_iff.2 hρ
    refine ⟨ρbar ⁻¹' W, hρbar.continuousAt.preimage_mem_nhds (by simpa using hW), ?_⟩
    intro Q hQ
    have : Q.map ρbar = ⊥ := hWsub _ (by
      rintro _ ⟨q, hq, rfl⟩
      exact hQ hq)
    exact (Subgroup.map_eq_bot_iff_of_injective Q (QuotientGroup.kerLift_injective ρ)).1 this
  · refine ⟨ρ ⁻¹' interior W ∩ O, isOpen_interior.preimage hρ |>.inter hO, ?_,
      Set.inter_subset_right, ?_⟩
    · intro n hn
      refine ⟨?_, hker n hn⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker] at hn
      rw [Set.mem_preimage, hn]
      exact mem_interior_iff_mem_nhds.2 hW
    · intro P hP
      exact hmap P fun p hp => interior_subset (s := W) (hP hp).1

end Main

/-! ### Compact subgroups of an ambient group -/

section Ambient

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]

/-- **Compact NSS quotient, ambient form.**  Let `H` be a compact subgroup of a Hausdorff
topological group `L` and `O` an open identity neighbourhood of `L`.  There is a compact subgroup
`N ≤ H`, normalised by `H`, with `N ⊆ O`, and an open `O₁` with `N ⊆ O₁ ⊆ O`, such that every
subgroup `P ≤ H` contained in `O₁` lies in `N` (i.e. `H ⧸ N` has no small subgroups).  This is the
compact-group input of `NSS.exists_open_subgroup_nss_quotient`. -/
theorem exists_compact_normal_nss_of_compact_subgroup {H : Subgroup L}
    (hHc : IsCompact (H : Set L)) {O : Set L} (hO : IsOpen O) (h1 : (1 : L) ∈ O) :
    ∃ N : Subgroup L, N ≤ H ∧ IsCompact (N : Set L) ∧ (∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N) ∧
      (N : Set L) ⊆ O ∧ ∃ O₁ : Set L, IsOpen O₁ ∧ (N : Set L) ⊆ O₁ ∧ O₁ ⊆ O ∧
        ∀ P : Subgroup L, P ≤ H → (P : Set L) ⊆ O₁ → P ≤ N := by
  haveI : CompactSpace H := isCompact_iff_compactSpace.1 hHc
  obtain ⟨N', hN'n, hN'c, hN'O, -, O₁', hO₁'o, hN'O₁', -, hP'⟩ :=
    exists_normal_nss_quotient (H := H) (O := Subtype.val ⁻¹' O)
      (hO.preimage continuous_subtype_val) h1
  obtain ⟨t, ht, htO₁'⟩ := isOpen_induced_iff.1 hO₁'o
  refine ⟨N'.map H.subtype, Subgroup.map_subtype_le N', ?_, ?_, ?_, t ∩ O, ht.inter hO, ?_,
    Set.inter_subset_right, ?_⟩
  · rw [Subgroup.coe_map]
    exact hN'c.isCompact.image continuous_subtype_val
  · rintro h hh _ ⟨n, hn, rfl⟩
    exact ⟨⟨h, hh⟩ * n * ⟨h, hh⟩⁻¹, hN'n.conj_mem n hn _, by simp⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact hN'O hn
  · rintro _ ⟨n, hn, rfl⟩
    refine ⟨?_, hN'O hn⟩
    have : n ∈ Subtype.val ⁻¹' t := htO₁' ▸ hN'O₁' hn
    exact this
  · intro P hPH hPO₁ p hp
    have hle := hP' (P.subgroupOf H) (by
      intro q hq
      rw [← htO₁']
      exact (hPO₁ (Subgroup.mem_subgroupOf.1 hq)).1)
    exact ⟨⟨p, hPH hp⟩, hle (Subgroup.mem_subgroupOf.2 hp), rfl⟩

/-- **NSS quotient from subgroup trapping.**  If every subgroup contained in an open identity
neighbourhood `U` lies in a compact subgroup `H`, then there are a compact subgroup `N ⊆ U` and an
open subgroup `L₀ ⊇ N`, normalising `N`, such that `L₀ ⧸ N` has no small subgroups.  The only
remaining input is the subgroup-trapping hypothesis `htrap`. -/
theorem exists_open_subgroup_nss_quotient_of_trapping {U : Set L} {H : Subgroup L}
    (hHc : IsCompact (H : Set L)) (hU : IsOpen U) (h1 : (1 : L) ∈ U)
    (htrap : ∀ P : Subgroup L, (P : Set L) ⊆ U → P ≤ H) :
    ∃ N : Subgroup L, IsCompact (N : Set L) ∧ (N : Set L) ⊆ U ∧
      ∃ L₀ : Subgroup L, IsOpen (L₀ : Set L) ∧ N ≤ L₀ ∧
        ∃ _ : (N.subgroupOf L₀).Normal, NSS.HasNoSmallSubgroups (L₀ ⧸ N.subgroupOf L₀) := by
  obtain ⟨N, hNH, hNc, hNn, hNU, O₁, hO₁, hNO₁, hO₁U, hnss⟩ :=
    exists_compact_normal_nss_of_compact_subgroup hHc hU h1
  exact ⟨N, hNc, hNU, NSS.exists_open_subgroup_nss_quotient hNc hNH hNn htrap hO₁ hNO₁ hO₁U hnss⟩

end Ambient

end Lovasz.PeterWeyl
end

/- SubgroupTrapping -/
/-!
# Subgroup trapping

Let `G` be a locally compact Hausdorff group with a countable neighbourhood basis at the identity.

* `Lovasz.Trapping.exists_smallSubgroups_closure_subset`: for every symmetric open identity
  neighbourhood `U` with compact closure there is an open identity neighbourhood `V` such that the
  subgroup generated by all subgroups contained in `V` lies in `U`.
* `Lovasz.Trapping.subgroup_trapping`: for every open `O ∋ 1` there are an open `V ∋ 1` and a
  compact subgroup `H ⊆ O` containing every subgroup contained in `V`.
* `Lovasz.Trapping.exists_open_subgroup_nss_quotient`: for every open `U ∋ 1` there are a compact
  subgroup `N ⊆ U` and an open subgroup `L₀ ⊇ N` normalising `N` with `L₀ ⧸ N` NSS.  This is
  `PeterWeyl.exists_open_subgroup_nss_quotient_of_trapping` with its trapping hypothesis
  discharged.

The proof follows the ultrafilter/buffer argument: the first-exit powers `S i = Q(V i)^(r i)` have
an ultralimit `E` whose powers stay in `closure U ^ 4` (finite trapping), so `E` generates a
compact subgroup `H`; the compact NSS quotient of `H` gives a buffer `R`; the first exits `g i`
from `R` converge to `h ∈ H \ R`, while finite trapping at `R` forces all small powers of `h` into
`closure (R⁸)`, whence `h ∈ R` by buffered power trapping.  No metric and no Hausdorff distance
is used.
-/

noncomputable section

open scoped Pointwise Topology
open Filter

namespace Lovasz.Trapping

variable {G : Type*} [Group G]

lemma smallSubgroupUnion_mono {V V' : Set G} (h : V ⊆ V') :
    smallSubgroupUnion V ⊆ smallSubgroupUnion V' := by
  rintro g ⟨H, hHV, hgH⟩; exact ⟨H, hHV.trans h, hgH⟩

lemma one_mem_smallSubgroupUnion {V : Set G} (h1 : (1 : G) ∈ V) :
    (1 : G) ∈ smallSubgroupUnion V :=
  ⟨⊥, by simpa using h1, Subgroup.one_mem _⟩

lemma smallSubgroupUnion_inv (V : Set G) : (smallSubgroupUnion V)⁻¹ = smallSubgroupUnion V := by
  ext g
  constructor
  · rintro ⟨H, hHV, hgH⟩; exact ⟨H, hHV, by simpa using H.inv_mem hgH⟩
  · rintro ⟨H, hHV, hgH⟩; exact ⟨H, hHV, H.inv_mem hgH⟩

lemma smallSubgroupUnion_subset (V : Set G) : smallSubgroupUnion V ⊆ V := by
  rintro _ ⟨H, hHV, hgH⟩; exact hHV hgH

lemma subgroup_subset_smallSubgroupUnion {V : Set G} (P : Subgroup G) (hP : (P : Set G) ⊆ V) :
    (P : Set G) ⊆ smallSubgroupUnion V := fun _ hg => ⟨P, hP, hg⟩

/-- The subgroup generated by a symmetric set `Q` is `⋃ₙ Qⁿ`; in particular it lies in `U`
if all powers do. -/
lemma closure_subset_of_pow_subset {Q U : Set G} (hQinv : Q⁻¹ = Q)
    (h : ∀ n : ℕ, Q ^ n ⊆ U) : (Subgroup.closure Q : Set G) ⊆ U := by
  let P : Subgroup G :=
    { carrier := {g | ∃ n : ℕ, g ∈ Q ^ n}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro a b ⟨m, ha⟩ ⟨n, hb⟩
        exact ⟨m + n, by rw [pow_add]; exact Set.mul_mem_mul ha hb⟩
      inv_mem' := by
        rintro a ⟨n, ha⟩
        refine ⟨n, ?_⟩
        rw [← hQinv, inv_pow]
        exact Set.inv_mem_inv.2 ha }
  have hle : Subgroup.closure Q ≤ P :=
    (Subgroup.closure_le P).2 fun q hq => ⟨1, by simpa using hq⟩
  rintro g hg
  obtain ⟨n, hn⟩ := hle hg
  exact h n hn

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
/-- A shrinking sequence of open identity neighbourhoods inside `U`: for a first-countable group,
every identity neighbourhood eventually contains `V i`. -/
lemma exists_shrinking_open_nhds [FirstCountableTopology G] {U : Set G} (hUo : IsOpen U)
    (hU1 : (1 : G) ∈ U) :
    ∃ V : ℕ → Set G, (∀ i, IsOpen (V i)) ∧ (∀ i, (1 : G) ∈ V i) ∧ (∀ i, V i ⊆ U) ∧
      ∀ W ∈ 𝓝 (1 : G), ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), V i ⊆ W := by
  obtain ⟨x, hx⟩ := (𝓝 (1 : G)).exists_antitone_basis
  refine ⟨fun i => interior (x i) ∩ U, fun i => isOpen_interior.inter hUo,
    fun i => ⟨mem_interior_iff_mem_nhds.2 (hx.mem i), hU1⟩, fun i => Set.inter_subset_right, ?_⟩
  intro W hW
  obtain ⟨i₀, -, hi₀⟩ := hx.1.mem_iff.1 hW
  have : ∀ᶠ i in (cofinite : Filter ℕ), interior (x i) ∩ U ⊆ W := by
    rw [Nat.cofinite_eq_atTop]
    exact eventually_atTop.2 ⟨i₀, fun i hi =>
      Set.inter_subset_left.trans (interior_subset.trans ((hx.antitone hi).trans hi₀))⟩
  exact hyperfilter_le_cofinite this

/-- **Subgroup trapping, core form.**  In a first-countable locally compact Hausdorff group, for
every symmetric open identity neighbourhood `U` with compact closure there is an open identity
neighbourhood `V` such that the subgroup generated by all subgroups contained in `V` lies in
`U`. -/
theorem exists_smallSubgroups_closure_subset [FirstCountableTopology G] {U : Set G}
    (hUo : IsOpen U) (hU1 : (1 : G) ∈ U) (hUinv : U⁻¹ = U) (hUc : IsCompact (closure U)) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      (Subgroup.closure (smallSubgroupUnion V) : Set G) ⊆ U := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨V, hVo, hV1, hVU, hVev⟩ := exists_shrinking_open_nhds hUo hU1
  set 𝒰 := hyperfilter ℕ with h𝒰
  set Q : ℕ → Set G := fun i => smallSubgroupUnion (V i) with hQdef
  have hQinv : ∀ i, (Q i)⁻¹ = Q i := fun i => smallSubgroupUnion_inv _
  have hQ1 : ∀ i, (1 : G) ∈ Q i := fun i => one_mem_smallSubgroupUnion (hV1 i)
  have hQV : ∀ i, Q i ⊆ V i := fun i => smallSubgroupUnion_subset _
  have hQU : ∀ i, Q i ⊆ U := fun i => (hQV i).trans (hVU i)
  -- eventual trapping inside any neighbourhood
  have hQev : ∀ W ∈ 𝓝 (1 : G), ∀ᶠ i in (𝒰 : Filter ℕ),
      Q i ⊆ smallSubgroupUnion W := fun W hW =>
    (hVev W hW).mono fun i hi => smallSubgroupUnion_mono hi
  -- first exit from `U`
  have hexit : ∀ i, ∃ n : ℕ, ¬ Q i ^ n ⊆ U := by
    intro i
    by_contra h
    push_neg at h
    exact hcon (V i) (hVo i) (hV1 i) (closure_subset_of_pow_subset (hQinv i) h)
  set e : ℕ → ℕ := fun i => Nat.find (hexit i) with hedef
  have he0 : ∀ i, e i ≠ 0 := by
    intro i h0
    have : ¬ Q i ^ e i ⊆ U := Nat.find_spec (hexit i)
    rw [h0] at this
    exact this (by simpa using hU1)
  have he1 : ∀ i, e i ≠ 1 := by
    intro i h1
    have : ¬ Q i ^ e i ⊆ U := Nat.find_spec (hexit i)
    rw [h1, pow_one] at this
    exact this (hQU i)
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ i, r i = e i - 1 := ⟨fun i => e i - 1, fun _ => rfl⟩
  have hr1 : ∀ i, 1 ≤ r i := fun i => by have := he0 i; have := he1 i; have := hr i; omega
  have hrU : ∀ i, Q i ^ r i ⊆ U := fun i => by
    have := Nat.find_min (hexit i) (show r i < e i by have := he0 i; have := hr i; omega)
    simpa using this
  have hrexit : ∀ i, ¬ Q i ^ (r i + 1) ⊆ U := fun i => by
    have : ¬ Q i ^ e i ⊆ U := Nat.find_spec (hexit i)
    rwa [show r i + 1 = e i by have := he0 i; have := hr i; omega]
  set S : ℕ → Set G := fun i => Q i ^ r i with hSdef
  have hS1 : ∀ i, (1 : G) ∈ S i := fun i => Set.one_mem_pow (hQ1 i)
  have hSinv : ∀ i, (S i)⁻¹ = S i := fun i => by
    simp only [hSdef]; rw [← inv_pow, hQinv]
  have hSU : ∀ i, S i ⊆ U := hrU
  -- the ultralimit `E` and the compact subgroup `H` it generates
  set E := Ultralimit.ultraLimSet 𝒰 S with hEdef
  have hE1 : (1 : G) ∈ E := Ultralimit.one_mem_ultraLimSet (Eventually.of_forall hS1)
  have hEinv : E⁻¹ = E := Ultralimit.ultraLimSet_inv_eq (Eventually.of_forall hSinv)
  set C := closure U ^ 4 with hCdef
  have hCc : IsCompact C := isCompact_pow hUc 4
  have hEpow : ∀ a : ℕ, E ^ a ⊆ C := by
    intro a
    obtain ⟨V', hV'o, hV'1, -, -, htrap⟩ := finite_trapping hUo hU1 hUinv hUc a
    refine Ultralimit.ultraLimSet_pow_subset hCc.isClosed a ?_
    filter_upwards [hQev V' (hV'o.mem_nhds hV'1)] with i hi
    have := htrap (Q i) (hQinv i) (hQ1 i) hi (r i) (hr1 i) (hrU i)
    simp only [hSdef]
    rw [← pow_mul, mul_comm]
    exact this.trans (Set.pow_subset_pow_left subset_closure)
  set H := (Subgroup.closure E).topologicalClosure with hHdef
  have hHC : (H : Set G) ⊆ C := by
    rw [hHdef, Subgroup.topologicalClosure_coe]
    exact closure_minimal (closure_subset_of_pow_subset hEinv hEpow) hCc.isClosed
  have hHc : IsCompact (H : Set G) :=
    hCc.of_isClosed_subset (Subgroup.isClosed_topologicalClosure _) hHC
  have hEH : E ⊆ H := fun x hx =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  -- the compact NSS quotient of `H` and the buffer `R`
  obtain ⟨N, hNH, hNc, -, hNU, O₁, hO₁, hNO₁, -, hnss⟩ :=
    PeterWeyl.exists_compact_normal_nss_of_compact_subgroup hHc hUo hU1
  obtain ⟨R, hRo, hRinv, hRc, hNR, hRU, k, hk, htrapR⟩ :=
    NSS.exists_buffered_power_trapping hHc hNc hUo hNU hO₁ hNO₁ hnss
  have h1R : (1 : G) ∈ R := hNR N.one_mem
  -- first exit from `R`
  have hexitR : ∀ i, ∃ t : ℕ, ¬ Q i ^ t ⊆ R := fun i =>
    ⟨r i + 1, fun h => hrexit i (h.trans hRU)⟩
  set t : ℕ → ℕ := fun i => Nat.find (hexitR i) with htdef
  have ht0 : ∀ i, t i ≠ 0 := by
    intro i h0
    have : ¬ Q i ^ t i ⊆ R := Nat.find_spec (hexitR i)
    rw [h0] at this
    exact this (by simpa using h1R)
  have htr : ∀ i, t i ≤ r i + 1 := fun i =>
    Nat.find_min' (hexitR i) (fun h => hrexit i (h.trans hRU))
  have htR : ∀ i, Q i ^ (t i - 1) ⊆ R := fun i => by
    have := Nat.find_min (hexitR i) (show t i - 1 < t i by have := ht0 i; omega)
    simpa using this
  have hg : ∀ i, ∃ g, g ∈ Q i ^ t i ∧ g ∉ R := fun i => by
    have := Nat.find_spec (hexitR i)
    exact Set.not_subset.1 this
  choose g hgQ hgR using hg
  have hgSS : ∀ i, ∃ a ∈ S i, ∃ b ∈ S i, a * b = g i := by
    intro i
    have hsub : Q i ^ t i ⊆ S i * S i := by
      simp only [hSdef]
      rw [← pow_add]
      exact Set.pow_subset_pow_right (hQ1 i) (by have := htr i; have := hr1 i; omega)
    exact hsub (hgQ i)
  choose a ha b hb hab using hgSS
  -- limits
  have hUcl : ∀ i, S i ⊆ closure U := fun i => (hSU i).trans subset_closure
  obtain ⟨α, -, hα⟩ := Ultralimit.exists_tendsto_of_isCompact (𝒰 := 𝒰) hUc
    (Eventually.of_forall fun i => hUcl i (ha i))
  obtain ⟨β, -, hβ⟩ := Ultralimit.exists_tendsto_of_isCompact (𝒰 := 𝒰) hUc
    (Eventually.of_forall fun i => hUcl i (hb i))
  have hαE : α ∈ E := Ultralimit.mem_ultraLimSet_of_tendsto (Eventually.of_forall ha) hα
  have hβE : β ∈ E := Ultralimit.mem_ultraLimSet_of_tendsto (Eventually.of_forall hb) hβ
  have hglim : Tendsto g (𝒰 : Filter ℕ) (𝓝 (α * β)) := by
    have : g = fun i => a i * b i := funext fun i => (hab i).symm
    rw [this]; exact hα.mul hβ
  have hhH : α * β ∈ H := H.mul_mem (hEH hαE) (hEH hβE)
  have hhR : α * β ∉ R := fun hh => by
    obtain ⟨i, hi⟩ := (hglim.eventually (hRo.mem_nhds hh)).exists
    exact hgR i hi
  -- finite trapping at `R` forces the small powers of `α β` into `closure (R⁸)`
  obtain ⟨V'', hV''o, hV''1, -, -, htrap2⟩ := finite_trapping hRo h1R hRinv hRc (2 * k)
  have hevR : ∀ᶠ i in (𝒰 : Filter ℕ), Q i ⊆ R :=
    (hVev R (hRo.mem_nhds h1R)).mono fun i hi => (hQV i).trans hi
  have hpow : ∀ j : ℕ, 1 ≤ j → j ≤ k → (α * β) ^ j ∈ closure (R ^ 8) := by
    intro j hj hjk
    have hev : ∀ᶠ i in (𝒰 : Filter ℕ), g i ^ j ∈ closure (R ^ 8) := by
      filter_upwards [hevR, hQev V'' (hV''o.mem_nhds hV''1)] with i hiR hiV
      have ht2 : 2 ≤ t i := by
        by_contra hlt
        have h1 : t i = 1 := by have := ht0 i; omega
        have : ¬ Q i ^ t i ⊆ R := Nat.find_spec (hexitR i)
        rw [h1, pow_one] at this
        exact this hiR
      have hsub := htrap2 (Q i) (hQinv i) (hQ1 i) hiV (t i - 1) (by omega) (htR i)
      have hmem : g i ^ j ∈ Q i ^ (t i * j) := by
        rw [pow_mul]; exact Set.pow_mem_pow (hgQ i)
      have hle : t i * j ≤ 2 * k * (t i - 1) := by
        obtain ⟨s, hs⟩ : ∃ s, t i = s + 2 := ⟨t i - 2, by omega⟩
        rw [hs, show s + 2 - 1 = s + 1 by omega]
        nlinarith
      have h48 : R ^ 4 ⊆ R ^ 8 := Set.pow_subset_pow_right h1R (by norm_num)
      exact subset_closure (h48 (hsub (Set.pow_subset_pow_right (hQ1 i) hle hmem)))
    exact isClosed_closure.mem_of_tendsto (hglim.pow j) hev
  exact hhR (htrapR _ hhH hpow)

/-- **Subgroup trapping.**  In a first-countable locally compact Hausdorff group, for every open
`O ∋ 1` there are an open `V ∋ 1` and a compact subgroup `H ⊆ O` such that every subgroup contained
in `V` lies in `H`. -/
theorem subgroup_trapping [FirstCountableTopology G] {O : Set G} (hO : IsOpen O)
    (h1 : (1 : G) ∈ O) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V ⊆ O ∧ ∃ H : Subgroup G, IsCompact (H : Set G) ∧
      (H : Set G) ⊆ O ∧ ∀ P : Subgroup G, (P : Set G) ⊆ V → P ≤ H := by
  obtain ⟨W, hWo, h1W, hWcl, hWc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hO
      (Set.singleton_subset_iff.2 h1)
  set U := W ∩ W⁻¹ with hUdef
  have hUo : IsOpen U := hWo.inter hWo.inv
  have hU1 : (1 : G) ∈ U := ⟨h1W rfl, by simpa using h1W rfl⟩
  have hUinv : U⁻¹ = U := by rw [hUdef, Set.inter_inv, inv_inv, Set.inter_comm]
  have hUcl : closure U ⊆ closure W := closure_mono Set.inter_subset_left
  have hUc : IsCompact (closure U) := hWc.of_isClosed_subset isClosed_closure hUcl
  obtain ⟨V, hVo, hV1, hVsub⟩ := exists_smallSubgroups_closure_subset hUo hU1 hUinv hUc
  set H := (Subgroup.closure (smallSubgroupUnion V)).topologicalClosure with hHdef
  have hHU : (H : Set G) ⊆ closure U := by
    rw [hHdef, Subgroup.topologicalClosure_coe]; exact closure_mono hVsub
  refine ⟨V ∩ O, hVo.inter hO, ⟨hV1, h1⟩, Set.inter_subset_right, H,
    hUc.of_isClosed_subset (Subgroup.isClosed_topologicalClosure _) hHU,
    hHU.trans (hUcl.trans hWcl), ?_⟩
  intro P hP p hp
  exact Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure (subgroup_subset_smallSubgroupUnion P
      (hP.trans Set.inter_subset_left) hp))

/-- **Locally compact NSS quotient.**  In a first-countable locally compact Hausdorff group, for
every open `U ∋ 1` there are a compact subgroup `N ⊆ U` and an open subgroup `L₀ ⊇ N` normalising
`N` such that `L₀ ⧸ N` has no small subgroups.  (No trapping hypothesis remains.) -/
theorem exists_open_subgroup_nss_quotient [FirstCountableTopology G] {U : Set G}
    (hU : IsOpen U) (h1 : (1 : G) ∈ U) :
    ∃ N : Subgroup G, IsCompact (N : Set G) ∧ (N : Set G) ⊆ U ∧
      ∃ L₀ : Subgroup G, IsOpen (L₀ : Set G) ∧ N ≤ L₀ ∧
        ∃ _ : (N.subgroupOf L₀).Normal, NSS.HasNoSmallSubgroups (L₀ ⧸ N.subgroupOf L₀) := by
  obtain ⟨V, hVo, hV1, hVU, H, hHc, -, htrap⟩ := subgroup_trapping hU h1
  obtain ⟨N, hNc, hNV, hrest⟩ :=
    PeterWeyl.exists_open_subgroup_nss_quotient_of_trapping hHc hVo hV1 htrap
  exact ⟨N, hNc, hNV.trans hVU, hrest⟩

end Lovasz.Trapping
end

/- NSSRelativeTools -/
/-!
# Working modulo a compact kernel

Let `L` be a first-countable locally compact Hausdorff group.  Subgroup trapping and the compact
NSS quotient provide a compact subgroup `N` and an open symmetric `W ⊇ N` such that every subgroup
inside `W` lies in `N` and every element of `W` normalises `N` (`exists_compact_kernel_data`): this
is the statement "`⟨W⟩ ⧸ N` has no small subgroups", pulled back to `L`.  All witnesses for
flexible trapping are then chosen among `N`-neighbourhoods in `L`, which is equivalent to working
in the quotient by the compact kernel `N`.

* `exists_power_trapping_rel`: compact power trapping modulo subgroups (`C` compact symmetric; if
  every subgroup inside `C` lies in an open `U`, then `g, …, g^p ∈ C ⇒ g ∈ U`);
* `exists_open_superset_pow_subset`: a compact subgroup `N ⊆ O` has an open `C ⊇ N` with
  `C^m ⊆ O`;
* `exists_open_conjSet_pow_subset_rel`: for `N` normalised by a compact `K`, an open `W ⊇ N` with
  `(conjSet W K)^m ⊆ O`;
* `exists_compact_symm_nbhd`: a compact symmetric `F` with `N ⊆ interior F` and `F ⊆ O`.
-/

noncomputable section

open scoped Pointwise Topology
open Filter

namespace Lovasz.NSS

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A compact subgroup `N` inside an open set `O` has an open neighbourhood `C ⊇ N` with
`C^m ⊆ O`. -/
lemma exists_open_superset_pow_subset {N : Subgroup G} (hNc : IsCompact (N : Set G)) (m : ℕ) :
    ∀ {O : Set G}, IsOpen O → (N : Set G) ⊆ O → ∃ C : Set G, IsOpen C ∧ (N : Set G) ⊆ C ∧
      C ^ m ⊆ O := by
  have hNN : (N : Set G) * N ⊆ N := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact N.mul_mem ha hb
  induction m with
  | zero =>
    intro O hO hNO
    exact ⟨O, hO, hNO, by simpa using hNO N.one_mem⟩
  | succ m ih =>
    intro O hO hNO
    obtain ⟨A, hA, hNA, hAA⟩ := exists_open_superset_mul_subset hNc hO (hNN.trans hNO)
    obtain ⟨C, hC, hNC, hCm⟩ := ih hA hNA
    refine ⟨C ∩ A, hC.inter hA, Set.subset_inter hNC hNA, ?_⟩
    rw [pow_succ]
    exact (Set.mul_subset_mul ((Set.pow_subset_pow_left Set.inter_subset_left).trans hCm)
      Set.inter_subset_right).trans hAA

/-- Conjugation-small neighbourhoods of a compact subgroup: if `N` is compact and normalised by a
compact set `K` (`k⁻¹ n k ∈ N`), then for every open `O ⊇ N` and `m` there is an open symmetric
`W ⊇ N` with `(conjSet W K)^m ⊆ O`. -/
theorem exists_open_conjSet_pow_subset_rel {N : Subgroup G} (hNc : IsCompact (N : Set G))
    {K : Set G} (hK : IsCompact K) (hKN : ∀ k ∈ K, ∀ n ∈ N, k⁻¹ * n * k ∈ N)
    {O : Set G} (hO : IsOpen O) (hNO : (N : Set G) ⊆ O) (m : ℕ) :
    ∃ W : Set G, IsOpen W ∧ (N : Set G) ⊆ W ∧ W⁻¹ = W ∧ BGT.conjSet W K ^ m ⊆ O := by
  obtain ⟨O', hO', hNO', hO'm⟩ := exists_open_superset_pow_subset hNc m hO hNO
  set n : Set (G × G) := {p | p.1⁻¹ * p.2 * p.1 ∈ O'} with hn
  have hno : IsOpen n := hO'.preimage
    ((continuous_fst.inv.mul continuous_snd).mul continuous_fst)
  have hsub : K ×ˢ (N : Set G) ⊆ n := by
    rintro ⟨k, x⟩ ⟨hk, hx⟩
    exact hNO' (hKN k hk x hx)
  obtain ⟨u, v, -, hv, hKu, hNv, huv⟩ := generalized_tube_lemma hK hNc hno hsub
  refine ⟨v ∩ v⁻¹, hv.inter hv.inv, fun x hx => ⟨hNv hx, by simpa using hNv (N.inv_mem hx)⟩,
    by rw [Set.inter_inv, inv_inv, Set.inter_comm], ?_⟩
  refine (Set.pow_subset_pow_left ?_).trans hO'm
  rintro _ ⟨w, hw, k, hk, rfl⟩
  exact huv (Set.mk_mem_prod (hKu hk) hw.1)

variable [T2Space G]

/-- **Compact power trapping modulo subgroups.**  Let `C` be compact and symmetric with `1 ∈ C`,
and `U` open, such that every subgroup contained in `C` is contained in `U`.  Then there is
`p ≥ 1` such that `g, g², …, g^p ∈ C` implies `g ∈ U`. -/
theorem exists_power_trapping_rel {C U : Set G} (hC : IsCompact C) (hCinv : C⁻¹ = C)
    (hC1 : (1 : G) ∈ C) (hU : IsOpen U) (hno : ∀ P : Subgroup G, (P : Set G) ⊆ C → (P : Set G) ⊆ U) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ g : G, (∀ i : ℕ, 1 ≤ i → i ≤ p → g ^ i ∈ C) → g ∈ U := by
  by_contra hcon
  push_neg at hcon
  have hbad : ∀ k : ℕ, ∃ g, (∀ i : ℕ, 1 ≤ i → i ≤ k + 1 → g ^ i ∈ C) ∧ g ∉ U :=
    fun k => hcon (k + 1) (by omega)
  choose x hxpow hxU using hbad
  set 𝒰 := hyperfilter ℕ
  have hle : (𝒰.map x : Filter G) ≤ 𝓟 C := by
    rw [Ultrafilter.coe_map]
    exact le_principal_iff.2 (mem_map.2 (univ_mem' fun k => by
      simpa using hxpow k 1 le_rfl (by omega)))
  obtain ⟨g, hgC, hlim⟩ := hC.ultrafilter_le_nhds (𝒰.map x) hle
  have hlim' : Tendsto x (𝒰 : Filter ℕ) (𝓝 g) := hlim
  have hgU : g ∉ U := fun hg => by
    obtain ⟨k, hk⟩ := (hlim'.eventually (hU.mem_nhds hg)).exists
    exact hxU k hk
  have hpow : ∀ j : ℕ, 1 ≤ j → g ^ j ∈ C := by
    intro j hj
    have hev : ∀ᶠ k in (𝒰 : Filter ℕ), x k ^ j ∈ C := by
      have : ∀ᶠ k in (cofinite : Filter ℕ), j ≤ k + 1 := by
        rw [Nat.cofinite_eq_atTop]
        exact eventually_atTop.2 ⟨j, fun k hk => by omega⟩
      filter_upwards [hyperfilter_le_cofinite this] with k hk using hxpow k j hj hk
    exact hC.isClosed.mem_of_tendsto (hlim'.pow j) hev
  have hzp : (Subgroup.zpowers g : Set G) ⊆ C := by
    rintro _ ⟨m, rfl⟩
    rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using hC1
      · simpa using hpow j hj
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using hC1
      · rw [← hCinv]; simpa using hpow j hj
  exact hgU (hno _ hzp (Subgroup.mem_zpowers g))

omit [T2Space G] in
/-- A compact symmetric neighbourhood of a compact subgroup `N` inside an open set `O`. -/
lemma exists_compact_symm_nbhd [LocallyCompactSpace G] {N : Subgroup G}
    (hNc : IsCompact (N : Set G)) {O : Set G} (hO : IsOpen O) (hNO : (N : Set G) ⊆ O) :
    ∃ F : Set G, IsCompact F ∧ F⁻¹ = F ∧ (N : Set G) ⊆ interior F ∧ F ⊆ O := by
  obtain ⟨V, hV, hNV, hVcl, hVc⟩ := exists_open_between_and_isCompact_closure hNc hO hNO
  refine ⟨closure (V ∩ V⁻¹), hVc.of_isClosed_subset isClosed_closure
    (closure_mono Set.inter_subset_left), ?_, ?_, (closure_mono Set.inter_subset_left).trans hVcl⟩
  · rw [inv_closure, Set.inter_inv, inv_inv, Set.inter_comm]
  · refine subset_trans ?_ (interior_mono (subset_closure (s := V ∩ V⁻¹)))
    rw [(hV.inter hV.inv).interior_eq]
    exact fun x hx => ⟨hNV hx, by simpa using hNV (N.inv_mem hx)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
/-- Products of elements normalising `N` normalise `N`. -/
lemma conj_mem_of_mem_pow {N : Subgroup G} {W : Set G}
    (hW : ∀ w ∈ W, ∀ n ∈ N, w⁻¹ * n * w ∈ N) (m : ℕ) :
    ∀ k ∈ W ^ m, ∀ n ∈ N, k⁻¹ * n * k ∈ N := by
  induction m with
  | zero =>
    intro k hk n hn
    rw [pow_zero, Set.mem_one] at hk; subst hk; simpa using hn
  | succ m ih =>
    intro k hk n hn
    rw [pow_succ] at hk
    obtain ⟨k', hk', w, hw, rfl⟩ := hk
    have := hW w hw _ (ih k' hk' n hn)
    simpa [mul_assoc] using this

variable [LocallyCompactSpace G] [FirstCountableTopology G]

/-- **Compact-kernel data.**  In a first-countable locally compact Hausdorff group there are a
compact subgroup `N` and an open symmetric `W ⊇ N` such that every subgroup contained in `W` lies
in `N`, and every element of `W` normalises `N`. -/
theorem exists_compact_kernel_data :
    ∃ N : Subgroup G, IsCompact (N : Set G) ∧ ∃ W : Set G, IsOpen W ∧ (N : Set G) ⊆ W ∧
      W⁻¹ = W ∧ (∀ P : Subgroup G, (P : Set G) ⊆ W → P ≤ N) ∧
      (∀ w ∈ W, ∀ n ∈ N, w⁻¹ * n * w ∈ N) := by
  obtain ⟨V₁, hV₁o, hV₁1, -, H, hHc, -, htrap⟩ :=
    Trapping.subgroup_trapping (G := G) isOpen_univ (Set.mem_univ 1)
  obtain ⟨N, hNH, hNc, -, -, O₁, hO₁, hNO₁, hO₁V₁, hnss⟩ :=
    PeterWeyl.exists_compact_normal_nss_of_compact_subgroup hHc hV₁o hV₁1
  obtain ⟨C, hC, hNC, hC3⟩ := exists_open_superset_pow_subset hNc 3 hO₁ hNO₁
  set W := C ∩ C⁻¹ with hWdef
  have hNW : (N : Set G) ⊆ W := fun x hx => ⟨hNC hx, by simpa using hNC (N.inv_mem hx)⟩
  have hW1 : (1 : G) ∈ W := hNW N.one_mem
  have hW3 : W ^ 3 ⊆ O₁ := (Set.pow_subset_pow_left Set.inter_subset_left).trans hC3
  have hWO₁ : W ⊆ O₁ := fun x hx => hW3 (by
    rw [pow_succ, pow_two]; simpa using Set.mul_mem_mul (Set.mul_mem_mul hx hW1) hW1)
  have hsub : ∀ P : Subgroup G, (P : Set G) ⊆ O₁ → P ≤ N := fun P hP =>
    hnss P (htrap P (hP.trans hO₁V₁)) hP
  refine ⟨N, hNc, W, hC.inter hC.inv, hNW, by rw [hWdef, Set.inter_inv, inv_inv, Set.inter_comm],
    fun P hP => hsub P (hP.trans hWO₁), ?_⟩
  intro w hw n hn
  have hwi : w⁻¹ ∈ W := ⟨hw.2, by simpa using hw.1⟩
  have hle := hsub (N.map (MulAut.conj w⁻¹).toMonoidHom) (by
    rintro _ ⟨x, hx, rfl⟩
    apply hW3
    have : (MulAut.conj w⁻¹).toMonoidHom x = w⁻¹ * x * w⁻¹⁻¹ := by
      simp
    rw [this, pow_succ, pow_two]
    exact Set.mul_mem_mul (Set.mul_mem_mul hwi (hNW hx)) (by simpa using hw))
  exact hle ⟨n, hn, by simp⟩

end Lovasz.NSS
end

/- FlexibleWitness -/
/-!
# Flexible trapping witnesses in the ultraproduct

Given tower data `T` on an ultraproduct, the model `L = T.L` is a first-countable locally compact
Hausdorff group.  Subgroup trapping and the compact NSS quotient give the compact kernel `N` and an
open `W ⊇ N` with "`⟨W⟩ ⧸ N` NSS" (`NSS.exists_compact_kernel_data`).  We then choose, in this
order (Section 10 of the note, with every neighbourhood of the identity replaced by an
`N`-neighbourhood, i.e. working modulo the compact kernel):

1. a compact symmetric `V ⊇ N` (`N ⊆ interior V`) with `V¹⁰⁰ ⊆ W`;
2. a compact symmetric `F`, `N ⊆ interior F`, `F ⊆ interior V`, and by the full-fibre sandwich an
   internal symmetric `B*` with `π⁻¹(F) ⊆ B* ⊆ π⁻¹(interior V)`;
3. the first trapping time `p` (relative power trapping for `V¹⁰⁰` and `interior F`);
4. a finite cover `B*² ⊆ ⋃ tᵢ B*` with `tᵢ ∈ B*²`, from compactness of `π(B*)`; `κ = max 2 (2k)`;
5. `N_len = 3 p κ` and an open symmetric `O_S ⊇ N` with `(conjSet O_S (V⁴))^{N_len} ⊆ interior F`;
6. a compact symmetric `F_S`, `N ⊆ interior F_S ⊆ F_S ⊆ O_S`, and an internal symmetric `S*` with
   `π⁻¹(F_S) ⊆ S* ⊆ π⁻¹(O_S)`;
7. the second trapping time `m` (relative power trapping for `V` and `interior F_S`).

All word inclusions lift because the lower sandwich contains full fibres.  The size comparison
uses a scale `B j ⊆ B*` of the tower and the tower's finite cover of `A*` by translates of `B j`.
The result `exists_internal_flexible_data` is the internal form of the flexible trapping data,
ready for `Ultra.hasFlexibleTrapping_transfer`.
-/

noncomputable section

open Filter Topology
open scoped Pointwise

namespace Lovasz.UltraModel

open Ultra

variable {G : ℕ → Type*} [∀ n, Group (G n)] {U : Ultrafilter ℕ}

namespace TowerData

variable (T : TowerData U G)

lemma pow_subset_Γ_of_subset {D : Set (UProd (G := G) U)} (hD : D ⊆ T.Γ) (k : ℕ) :
    D ^ k ⊆ T.Γ := by
  induction k with
  | zero => intro x hx; rw [pow_zero, Set.mem_one] at hx; subst hx; exact T.Γ.one_mem
  | succ k ih =>
    rintro _ ⟨a, ha, d, hd, rfl⟩
    exact T.Γ.mul_mem (ih ha) (hD hd)

/-- Images of products: if `π` maps the elements of `D ⊆ Γ` into `E`, it maps the elements of
`Dᵏ` into `Eᵏ`. -/
lemma π_mem_pow {D : Set (UProd (G := G) U)} (hD : D ⊆ T.Γ) {E : Set T.L}
    (h : ∀ g : T.Γ, (g : UProd (G := G) U) ∈ D → T.π g ∈ E) (k : ℕ) :
    ∀ g : T.Γ, (g : UProd (G := G) U) ∈ D ^ k → T.π g ∈ E ^ k := by
  induction k with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    have : g = 1 := Subtype.ext hg
    subst this
    simp
  | succ k ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, d, hd, hgad⟩ := hg
    have hdΓ : d ∈ T.Γ := hD hd
    have haΓ : a ∈ T.Γ := T.pow_subset_Γ_of_subset hD k ha
    have e : g = ⟨a, haΓ⟩ * ⟨d, hdΓ⟩ := Subtype.ext hgad.symm
    rw [e, map_mul, pow_succ]
    exact Set.mul_mem_mul (ih _ ha) (h _ hd)

/-- **Internal flexible trapping data.**  From tower data one obtains internal sets
`B* = internal U Bs`, `S* = internal U Ss` and numbers `κ, p, m, N_len, k, q, r` satisfying all
hypotheses of `Ultra.hasFlexibleTrapping_transfer`, together with the localisation `B* ⊆ A*^q` and
a cover of `A*` by `r` translates of `B*`. -/
theorem exists_internal_flexible_data :
    ∃ (Bs Ss : ∀ n, Set (G n)) (κ p m Nlen k q r : ℕ) (t : Fin k → ∀ n, G n)
      (y : Fin r → ∀ n, G n),
      2 ≤ κ ∧ 1 ≤ p ∧ 1 ≤ m ∧ 8 * p * κ^11 ≤ Nlen ∧ 2 * k ≤ κ ∧
      (1 : UProd (G := G) U) ∈ internal U Bs ∧ (internal U Bs)⁻¹ = internal U Bs ∧
      (∀ i, Ultra.mk (t i) ∈ internal U Bs ^ 3) ∧
      internal U Bs * internal U Bs ⊆ ⋃ i, {Ultra.mk (t i)} * internal U Bs ∧
      (internal U Ss)⁻¹ = internal U Ss ∧
      BGT.conjSet (internal U Ss) (internal U Bs ^ 12) ^ Nlen ⊆ internal U Bs ∧
      (∀ g, (∀ i : ℕ, 1 ≤ i → i ≤ p → g ^ i ∈ internal U Bs ^ 100) → g ∈ internal U Bs) ∧
      (∀ g, (∀ i : ℕ, 1 ≤ i → i ≤ m → g ^ i ∈ internal U Bs) → g ∈ internal U Ss) ∧
      (∃ j : ℕ, T.B j ⊆ internal U Bs) ∧ internal U Bs ⊆ T.A ^ q ∧
      T.A ⊆ ⋃ i, {Ultra.mk (y i)} * internal U Bs := by
  classical
  set rep : UProd (G := G) U → ∀ n, G n := Function.surjInv (Ultra.mk_surjective (G := G) (U := U))
    with hrep
  have hmkrep : ∀ q, Ultra.mk (rep q) = q := Function.surjInv_eq _
  -- the compact kernel
  obtain ⟨N, hNc, W, hWo, hNW, -, hWsub, hWnorm⟩ := NSS.exists_compact_kernel_data (G := T.L)
  have h1N : (1 : T.L) ∈ N := N.one_mem
  -- step 1: `V`
  obtain ⟨C, hCo, hNC, hC100⟩ := NSS.exists_open_superset_pow_subset hNc 100 hWo hNW
  obtain ⟨V, hVc, hVinv, hNV, hVC⟩ := NSS.exists_compact_symm_nbhd hNc hCo hNC
  have h1V : (1 : T.L) ∈ V := interior_subset (hNV h1N)
  have hV100 : V ^ 100 ⊆ W := (Set.pow_subset_pow_left hVC).trans hC100
  have hVW : V ⊆ W := fun x hx => hV100 (by
    simpa using Set.pow_subset_pow_right h1V (by norm_num : 1 ≤ 100) (by simpa using hx))
  -- step 2: `F` and `B*`
  obtain ⟨F, hFc, hFinv, hNF, hFV⟩ := NSS.exists_compact_symm_nbhd hNc isOpen_interior hNV
  obtain ⟨Bset, hBint, hBinv, ⟨q, hBq⟩, hBlow, hBup⟩ :=
    T.sandwich_symm hFc isOpen_interior hFV hFinv
  obtain ⟨Bs, rfl⟩ := hBint
  have hBΓ : internal U Bs ⊆ T.Γ := hBq.trans (T.pow_subset_Γ q)
  have h1F : (1 : T.L) ∈ F := interior_subset (hNF h1N)
  have h1B : (1 : UProd (G := G) U) ∈ internal U Bs := by
    have := hBlow 1 (by rw [map_one]; exact h1F)
    simpa using this
  have hBV : ∀ (k : ℕ) (g : T.Γ), (g : UProd (G := G) U) ∈ internal U Bs ^ k → T.π g ∈ V ^ k :=
    fun k g hg => Set.pow_subset_pow_left interior_subset (T.π_mem_pow hBΓ hBup k g hg)
  -- step 3: the first trapping time
  obtain ⟨p, hp, htrapP⟩ := NSS.exists_power_trapping_rel (NSS.isCompact_set_pow hVc 100)
    (by rw [← inv_pow, hVinv]) (Set.one_mem_pow h1V) isOpen_interior
    (fun P hP => (SetLike.coe_subset_coe.2 (hWsub P (hP.trans hV100))).trans hNF)
  -- step 4: covering `B*²`
  set KB : Set T.L := T.π '' {g : T.Γ | (g : UProd (G := G) U) ∈ internal U Bs} with hKB
  have hKBc : IsCompact KB := T.isCompact_image_of_internal (isInternal_internal Bs) hBq
  have hlift : ∀ z : T.L, ∃ b : T.Γ, z ∈ KB * KB →
      (b : UProd (G := G) U) ∈ internal U Bs ^ 2 ∧ T.π b = z := by
    intro z
    by_cases hz : z ∈ KB * KB
    · obtain ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, rfl⟩ := hz
      refine ⟨b₁ * b₂, fun _ => ⟨?_, by rw [map_mul]⟩⟩
      rw [pow_two]
      exact Set.mul_mem_mul hb₁ hb₂
    · exact ⟨1, fun h => absurd h hz⟩
  choose bb hbb using hlift
  have hnb : ∀ z ∈ KB * KB, (fun w => z⁻¹ * w) ⁻¹' interior F ∈ 𝓝 z := by
    intro z _
    refine (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds ?_
    simpa using isOpen_interior.mem_nhds (hNF h1N)
  obtain ⟨t₀, ht₀, hcov₀⟩ := (hKBc.mul hKBc).elim_nhds_subcover _ hnb
  set k := t₀.card with hk
  set e := t₀.equivFin with he
  set t : Fin k → ∀ n, G n := fun i => rep (bb (e.symm i)) with htdef
  have hmkt : ∀ i, Ultra.mk (t i) = (bb (e.symm i) : UProd (G := G) U) := fun i => hmkrep _
  have ht3 : ∀ i, Ultra.mk (t i) ∈ internal U Bs ^ 3 := by
    intro i
    rw [hmkt]
    have := (hbb _ (ht₀ _ (e.symm i).2)).1
    exact Set.pow_subset_pow_right h1B (by norm_num) this
  have hcovB : internal U Bs * internal U Bs ⊆ ⋃ i, {Ultra.mk (t i)} * internal U Bs := by
    rintro _ ⟨g₁, hg₁, g₂, hg₂, rfl⟩
    set x : T.Γ := ⟨g₁, hBΓ hg₁⟩ * ⟨g₂, hBΓ hg₂⟩ with hx
    have hxK : T.π x ∈ KB * KB := by
      rw [hx, map_mul]
      exact Set.mul_mem_mul ⟨_, hg₁, rfl⟩ ⟨_, hg₂, rfl⟩
    obtain ⟨z, hzt, hz⟩ := Set.mem_iUnion₂.1 (hcov₀ hxK)
    have hbz := hbb z (ht₀ z hzt)
    have hmem : T.π ((bb z)⁻¹ * x) ∈ F := by
      rw [map_mul, map_inv, hbz.2]; exact interior_subset hz
    have hlow := hBlow _ hmem
    refine Set.mem_iUnion.2 ⟨e ⟨z, hzt⟩, Ultra.mk (t (e ⟨z, hzt⟩)), rfl, _, hlow, ?_⟩
    rw [hmkt, Equiv.symm_apply_apply]
    simp [hx]
  set κ := max 2 (2 * k) with hκ
  -- step 5: `N_len` and `O_S`
  set Nlen := 8 * p * κ^11 with hNlen
  have hV4norm : ∀ x ∈ V ^ 12, ∀ n ∈ N, x⁻¹ * n * x ∈ N :=
    NSS.conj_mem_of_mem_pow (fun w hw => hWnorm w (hVW hw)) 12
  obtain ⟨OS, hOSo, hNOS, -, hOSconj⟩ := NSS.exists_open_conjSet_pow_subset_rel hNc
    (NSS.isCompact_set_pow hVc 12) hV4norm isOpen_interior hNF Nlen
  -- step 6: `F_S` and `S*`
  obtain ⟨FS, hFSc, hFSinv, hNFS, hFSOS⟩ := NSS.exists_compact_symm_nbhd hNc hOSo hNOS
  obtain ⟨Sset, hSint, hSinv, ⟨qS, hSq⟩, hSlow, hSup⟩ := T.sandwich_symm hFSc hOSo hFSOS hFSinv
  obtain ⟨Ss, rfl⟩ := hSint
  have hSΓ : internal U Ss ⊆ T.Γ := hSq.trans (T.pow_subset_Γ qS)
  -- step 7: the second trapping time
  obtain ⟨m, hm, htrapM⟩ := NSS.exists_power_trapping_rel hVc hVinv h1V isOpen_interior
    (fun P hP => (SetLike.coe_subset_coe.2 (hWsub P (hP.trans hVW))).trans hNFS)
  -- the size comparison
  obtain ⟨j, hj⟩ := T.exists_B_subset_preimage (isOpen_interior.mem_nhds (hNF h1N))
  have hBjB : T.B j ⊆ internal U Bs := fun b hb => by
    have := hBlow ⟨b, T.B_subset_Γ j hb⟩ (interior_subset (hj _ hb))
    exact this
  obtain ⟨F₁, -, hF₁cov⟩ := T.cover 1 j
  set r := F₁.card with hr
  set y : Fin r → ∀ n, G n := fun i => rep (F₁.equivFin.symm i) with hydef
  have hcovA : T.A ⊆ ⋃ i, {Ultra.mk (y i)} * internal U Bs := by
    intro a ha
    obtain ⟨f, hf, b, hb, rfl⟩ := hF₁cov (by simpa using ha)
    refine Set.mem_iUnion.2 ⟨F₁.equivFin ⟨f, hf⟩, f, ?_, b, hBjB hb, rfl⟩
    simp [hydef, hmkrep]
  -- the conjugated-product condition
  have hconjΓ : BGT.conjSet (internal U Ss) (internal U Bs ^ 12) ⊆ T.Γ := by
    rintro _ ⟨s, hs, b, hb, rfl⟩
    have hbΓ := T.pow_subset_Γ_of_subset hBΓ 12 hb
    exact T.Γ.mul_mem (T.Γ.mul_mem (T.Γ.inv_mem hbΓ) (hSΓ hs)) hbΓ
  have hconjπ : ∀ g : T.Γ, (g : UProd (G := G) U) ∈ BGT.conjSet (internal U Ss)
      (internal U Bs ^ 12) → T.π g ∈ BGT.conjSet OS (V ^ 12) := by
    rintro g ⟨s, hs, b, hb, hg⟩
    have hbΓ := T.pow_subset_Γ_of_subset hBΓ 12 hb
    have e : g = (⟨b, hbΓ⟩ : T.Γ)⁻¹ * ⟨s, hSΓ hs⟩ * ⟨b, hbΓ⟩ := Subtype.ext hg
    refine ⟨T.π ⟨s, hSΓ hs⟩, hSup _ hs, T.π ⟨b, hbΓ⟩, hBV 12 _ hb, ?_⟩
    rw [e, map_mul, map_mul, map_inv]
  have hconj : BGT.conjSet (internal U Ss) (internal U Bs ^ 12) ^ Nlen ⊆ internal U Bs := by
    intro x hx
    have hxΓ := T.pow_subset_Γ_of_subset hconjΓ Nlen hx
    have := T.π_mem_pow hconjΓ hconjπ Nlen ⟨x, hxΓ⟩ hx
    exact hBlow ⟨x, hxΓ⟩ (interior_subset (hOSconj this))
  refine ⟨Bs, Ss, κ, p, m, Nlen, k, q, r, t, y, le_max_left _ _, hp, hm, le_rfl, le_max_right _ _,
    h1B, hBinv, ht3, hcovB, hSinv, hconj, ?_, ?_, ⟨j,hBjB⟩, hBq, hcovA⟩
  · -- first trapping
    intro g hg
    have hgΓ : g ∈ T.Γ := T.pow_subset_Γ_of_subset hBΓ 100 (by simpa using hg 1 le_rfl hp)
    have hπ : T.π ⟨g, hgΓ⟩ ∈ interior F := htrapP _ fun i hi1 hip => by
      rw [← map_pow]; exact hBV 100 _ (by simpa using hg i hi1 hip)
    exact hBlow ⟨g, hgΓ⟩ (interior_subset hπ)
  · -- second trapping
    intro g hg
    have hgΓ : g ∈ T.Γ := hBΓ (by simpa using hg 1 le_rfl hm)
    have hπ : T.π ⟨g, hgΓ⟩ ∈ interior FS := htrapM _ fun i hi1 him => by
      rw [← map_pow]
      have := hBV 1 (⟨g, hgΓ⟩ ^ i) (by simpa using hg i hi1 him)
      simpa using this
    exact hSlow ⟨g, hgΓ⟩ (interior_subset hπ)

end TowerData

end Lovasz.UltraModel
end


namespace OMA.S_mo_514593
open SimpleGraph Filter Topology
variable {V : Type*} {G : SimpleGraph V}

namespace ActionTopology
variable [TopologicalSpace V] [DiscreteTopology V]

def ev (G : SimpleGraph V) (f : G ≃g G) : V → V := fun x => f x

local instance actionTopology (G : SimpleGraph V) : TopologicalSpace (G ≃g G) :=
  TopologicalSpace.induced (ev G) inferInstance

theorem embed (G : SimpleGraph V) : IsEmbedding (ev G) :=
  ⟨⟨rfl⟩, fun _ _ h => RelIso.ext (congrFun h)⟩

theorem at_iff {I : Type*} {l : Filter I} {f : I → (G ≃g G)} {g : G ≃g G} :
    Tendsto f l (𝓝 g) ↔ ∀ x : V, ∀ᶠ i in l, f i x = g x := by
  rw [(embed G).tendsto_nhds_iff, tendsto_pi_nhds]
  simp only [nhds_discrete V, tendsto_pure, Function.comp_apply, ev]

theorem group_topology (G : SimpleGraph V) : IsTopologicalGroup (G ≃g G) where
  continuous_mul := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply at_iff.mpr
    intro x
    filter_upwards [at_iff.mp (continuous_fst.tendsto p) (p.2 x),
      at_iff.mp (continuous_snd.tendsto p) x] with q h₁ h₂
    exact (congrArg q.1 h₂).trans h₁
  continuous_inv := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply at_iff.mpr
    intro x
    filter_upwards [at_iff.mp (tendsto_id (x := 𝓝 p)) (p⁻¹ x)] with q hq
    apply q.injective
    change q (p⁻¹ x) = p (p⁻¹ x) at hq
    rw [RelIso.apply_inv_self,hq,RelIso.apply_inv_self]

theorem movers_open (o : V) (r : ℕ) : IsOpen (movers G o r) :=
  isOpen_iff_mem_nhds.mpr fun g hg => by
    filter_upwards [at_iff.mp (tendsto_id (x := 𝓝 g)) o] with f hf
    change G.edist o (f o) ≤ ↑r
    rw [show f o = g o from hf]
    exact hg

omit [TopologicalSpace V] [DiscreteTopology V] in
private theorem point_limit (h : Admissible G) (o : V) (r : ℕ) (u : Ultrafilter (G ≃g G))
    (q : (G ≃g G) → (G ≃g G)) (hq : ∀ᶠ g in u, q g ∈ movers G o r) (x : V) :
    ∃ y, ∀ᶠ g in u, q g x = y := by
  obtain ⟨w,hw⟩ := h.1.exists_walk_length_eq_edist o x
  have hm : ∀ᶠ g in u, ∃ y ∈ {v | G.edist o v ≤ ↑(r+w.length)}, q g x = y := by
    filter_upwards [hq] with g hg
    exact ⟨_,join_bound (y := q g o) hg (by rw [move_eq h,hw]), rfl⟩
  obtain ⟨y,_,hy⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f := u) (P := fun y g => q g x = y) (ball_fin h o (r+w.length))).mp hm
  exact ⟨y,hy⟩

theorem movers_compact (h : Admissible G) (o : V) (r : ℕ) :
    IsCompact (movers G o r) := by
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro u hu
  have hp : ∀ᶠ g in u, g ∈ movers G o r := hu
  have hi : ∀ᶠ g in u, g⁻¹ ∈ movers G o r := by
    filter_upwards [hp] with g hg
    change g ∈ (movers G o r)⁻¹
    rwa [mover_inv h]
  choose f hf using point_limit h o r u id hp
  choose k hk using point_limit h o r u Inv.inv hi
  have left (x : V) : k (f x) = x := by
    obtain ⟨g,hg,hk'⟩ := ((hf x).and (hk (f x))).exists
    rw [← hk',← hg]
    exact g.symm_apply_apply _
  have right (x : V) : f (k x) = x := by
    obtain ⟨g,hg,hf'⟩ := ((hk x).and (hf (k x))).exists
    rw [← hf',← hg]
    exact g.apply_symm_apply _
  have adj (x y : V) : G.Adj (f x) (f y) ↔ G.Adj x y := by
    obtain ⟨g,hx,hy⟩ := ((hf x).and (hf y)).exists
    rw [← hx,← hy]
    exact g.map_rel_iff
  let e : G ≃g G := ⟨⟨f,k,left,right⟩, adj _ _⟩
  refine ⟨e,?_,?_⟩
  · obtain ⟨g,hg,he⟩ := (hp.and (hf o)).exists
    change G.edist o (f o) ≤ ↑r
    rw [← he]
    exact hg
  exact tendsto_id'.mp ((at_iff (f := id) (g := e) (l := u)).mpr hf)

end ActionTopology
end OMA.S_mo_514593


namespace OMA.S_mo_514593
open MeasureTheory Lovasz.Trapping
open scoped Pointwise
variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [MeasurableSpace D] [BorelSpace D]

/-- 陷获条件保证 U 包含一个最大子群，且 U 归一化这个子群。 -/
theorem maximal_inside (μ : Measure D) [μ.IsHaarMeasure]
    {U V : Set D} (ho : IsOpen U) (hc : IsCompact U)
    (h1 : 1 ∈ U) (hi : U⁻¹ = U) (hv : V⁻¹ = V)
    {M p : ℕ} (hp : 1 ≤ p) (hM : 1 ≤ M)
    (hm : 4 * (p : ℝ) * μ.real (U^4) < μ.real U * M)
    (conj : Lovasz.BGT.conjSet V (U^4) ^ M ⊆ U)
    (first : ∀ g : D, (∀ i : ℕ, 1 ≤ i → i ≤ p → g^i ∈ U^4) → g ∈ U)
    {m : ℕ} (second : ∀ g : D, (∀ i : ℕ, 1 ≤ i → i ≤ m → g^i ∈ U) → g ∈ V) :
    ∃ H : Subgroup D, (H : Set D) ⊆ U ∧ U ⊆ (Subgroup.normalizer (H : Set D) : Set D) ∧
      ∀ W : Subgroup D, (W : Set D) ⊆ U → W ≤ H := by
  let Q := smallSubgroupUnion U
  have q1 : 1 ∈ Q := ⟨⊥, by simpa using h1, Subgroup.one_mem _⟩
  have qi : ∀ x ∈ Q, x⁻¹ ∈ Q := by
    rintro x ⟨W,hW,hx⟩
    exact ⟨W,hW,W.inv_mem hx⟩
  have qinv : Q⁻¹ = Q := by
    ext x
    exact ⟨fun h => by simpa using qi x⁻¹ h, qi x⟩
  have sub : Q ⊆ U := by rintro x ⟨W,hW,hx⟩; exact hW hx
  have qv : Q ⊆ smallSubgroupUnion (V ∩ U) := by
    rintro x ⟨W,hW,hx⟩
    refine ⟨W,?_,hx⟩
    exact fun y hy => ⟨second y (fun i _ _ => hW (W.pow_mem hy i)),hW hy⟩
  have iv : (V ∩ U)⁻¹ = V ∩ U := by rw [Set.inter_inv,hv,hi]
  have cm : Lovasz.BGT.conjSet (V ∩ U) (U^4) ^ M ⊆ U := by
    apply Set.Subset.trans _ conj
    apply Set.pow_subset_pow_left
    rintro _ ⟨v,hv',g,hg,rfl⟩
    exact ⟨v,hv'.1,g,hg,rfl⟩
  have bound (n : ℕ) (hn : 1 ≤ n) : Q^n ⊆ U := by
    induction n,hn using Nat.le_induction with
    | base => simpa using sub
    | succ n hn ih =>
      have ratio : 2 * (((n+1)*p : ℕ) : ℝ) * μ.real (U^4) / ((n : ℝ)*M) < μ.real U := by
        apply (div_lt_iff₀ (by positivity)).mpr
        push_cast
        have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
        have hp' : 0 ≤ (p : ℝ) * μ.real (U^4) :=
          mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
        linarith only [mul_nonneg (sub_nonneg.mpr hn') hp',
          mul_lt_mul_of_pos_left hm (by positivity : 0 < (n : ℝ))]
      have hbig := core_trapping μ ho h1 hi (isCompact_pow hc 4) Set.Subset.rfl
        Set.inter_subset_right iv hM cm qinv q1 qv hn ih ratio
      intro g hg
      apply first
      intro i _ hip
      have hg' : g^i ∈ (Q^(n+1))^i := Set.pow_mem_pow hg
      rw [← pow_mul] at hg'
      exact Set.pow_subset_pow_right h1 (by decide : 4 ≤ 4)
        (hbig (Set.pow_subset_pow_right q1 (Nat.mul_le_mul_left _ hip) hg'))
  have all (n : ℕ) : Q^n ⊆ Q := by
    intro x hx
    have step : ∀ y ∈ Subgroup.zpowers x, y ∈ U := by
      intro y hy
      obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      have hx' : x⁻¹ ∈ Q^n := by
        have := Set.inv_mem_inv.mpr hx
        rwa [← inv_pow,qinv] at this
      have aux (a : D) (ha : a ∈ Q^n) (k : ℕ) : a^k ∈ U := by
        have hw : a^k ∈ (Q^n)^k := Set.pow_mem_pow ha
        rw [← pow_mul] at hw
        exact bound (n*k+1) (by omega) (Set.pow_subset_pow_right q1 (by omega) hw)
      cases z with
      | ofNat k => simpa using aux x hx k
      | negSucc k => simpa using aux x⁻¹ hx' (k+1)
    exact ⟨_,step,Subgroup.mem_zpowers x⟩
  let H : Subgroup D := {
    carrier := Q
    one_mem' := q1
    inv_mem' := fun {x} => qi x
    mul_mem' := fun {x y} hx hy => all 2 (by rw [sq]; exact Set.mul_mem_mul hx hy) }
  have maximal (W : Subgroup D) (hw : (W : Set D) ⊆ U) : W ≤ H := fun x hx => ⟨W,hw,hx⟩
  have norm (x : D) (hx : x ∈ U) {y : D} (hy : y ∈ H) : x*y*x⁻¹ ∈ H := by
    have hx' := Set.inv_mem_inv.mpr hx
    rw [hi] at hx'
    have hm' : (H.map (MulAut.conj x).toMonoidHom : Set D) ⊆ U := by
      rintro _ ⟨a,ha,rfl⟩
      apply first
      intro i _ _
      rw [← map_pow]
      apply Set.pow_subset_pow_right h1 (by decide : 3 ≤ 4)
      rw [pow_succ,sq]
      exact Set.mul_mem_mul (Set.mul_mem_mul hx (sub (H.pow_mem ha i))) hx'
    exact maximal _ hm' ⟨y,hy,rfl⟩
  refine ⟨H,sub,?_,maximal⟩
  intro x hx
  change x ∈ Subgroup.normalizer (H : Set D)
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨norm x hx,fun hy => ?_⟩
  have hx' := Set.inv_mem_inv.mpr hx
  rw [hi] at hx'
  simpa [mul_assoc] using norm x⁻¹ hx' hy

end OMA.S_mo_514593

namespace OMA.S_mo_514593
open scoped RealInnerProductSpace
namespace Packing
universe u v

private lemma quantize {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : ℝ → Fin N, ∀ x y, |x| ≤ 1 → |y| ≤ 1 →
      f x = f y → |x-y| ≤ ε := by
  let N := ⌊2/ε⌋₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  let f := fun x : ℝ => ⌊(x+1)/ε⌋₊
  have low (x : ℝ) (hx : |x| ≤ 1) : f x < N := by
    exact Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) he.le))
  refine ⟨N,hN,fun x => ⟨f x % N, Nat.mod_lt _ hN⟩,?_⟩
  intro x y hx hy h
  have eq : f x = f y := by
    have hh : f x % N = f y % N := congrArg Fin.val h
    rwa [Nat.mod_eq_of_lt (low x hx), Nat.mod_eq_of_lt (low y hy)] at hh
  have aux (x y : ℝ) (hy : |y| ≤ 1) (hh : f x = f y) : x-y ≤ ε := by
    have a : (x+1)/ε < f x + (1 : ℝ) := Nat.lt_floor_add_one _
    rw [hh] at a
    have b : (f y : ℝ) ≤ (y+1)/ε := Nat.floor_le (div_nonneg
      (by linarith [(abs_le.mp hy).1]) he.le)
    linarith [(div_lt_iff₀ he).mp a, (le_div_iff₀ he).mp b]
  exact abs_le.mpr ⟨by linarith [aux y x hx eq.symm],aux x y hy eq⟩

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma bound {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : |⟪x,y⟫| ≤ 1 :=
  (abs_real_inner_le_norm x y).trans (mul_le_one₀ hx (norm_nonneg _) hy)

private noncomputable def remove (u x : E) := x - ⟪x,u⟫ • u

private lemma energy (u x : E) (h : ‖u‖ ≤ 1) :
    ‖remove u x‖^2 + ⟪x,u⟫^2 ≤ ‖x‖^2 := by
  rw [remove,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_left (show ‖u‖^2 ≤ 1 by
    nlinarith [norm_nonneg u]) (sq_nonneg ⟪x,u⟫)]

private lemma diff (u x y z : E) (hu : ‖u‖ ≤ 1) (hz : ‖z‖ ≤ 1) {η : ℝ}
    (small : |⟪x,u⟫ - ⟪y,u⟫| ≤ η) :
    |⟪x,z⟫ - ⟪y,z⟫| ≤
    |⟪remove u x,remove u z⟫ - ⟪remove u y,remove u z⟫| + 2*η := by
  let w := (2-‖u‖^2)*⟪z,u⟫*(⟪x,u⟫-⟪y,u⟫)
  have hw : |w| ≤ 2*η := by
    unfold w
    rw [abs_mul,abs_mul]
    have a : |2-‖u‖^2| ≤ 2 := abs_le.mpr ⟨by nlinarith [norm_nonneg u],by nlinarith⟩
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (bound hz hu)).trans a)
      small (abs_nonneg _) (by norm_num)
  have he : ⟪x,z⟫-⟪y,z⟫ =
      (⟪remove u x,remove u z⟫-⟪remove u y,remove u z⟫) + w := by
    simp only [remove,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,w]
    rw [real_inner_comm z u]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hw)

private lemma codes {δ η : ℝ} (hd : 0 < δ) (he : 0 < η)
    {N : ℕ} (hN : 0 < N) (q : ℝ → Fin N)
    (hq : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → q x = q y → |x-y| ≤ η)
    {X : Type*} (W : Finset X) (b : ℕ) (v : X → E)
    (hv : ∀ x, ‖v x‖ ≤ 1)
    (hb : ∑ z ∈ W, ‖v z‖^2 ≤ (b : ℝ) * δ^2 * W.card) :
    ∃ c : X → Fin (N^b), ∀ x y, c x = c y →
      ∑ z ∈ W, |⟪v x,v z⟫-⟪v y,v z⟫| ≤
        (2*δ + (b : ℝ)*(2*η)) * W.card := by
  by_cases small : ∀ x, ∑ z ∈ W, |⟪v x,v z⟫| ≤ δ * W.card
  · refine ⟨fun _ => ⟨0,by positivity⟩,?_⟩
    intro x y _
    apply (Finset.sum_le_sum (fun z _ => abs_sub _ _)).trans
    rw [Finset.sum_add_distrib]
    linarith only [small x,small y,show 0 ≤ (b:ℝ)*(2*η)*W.card by positivity]
  push Not at small
  obtain ⟨x,hx⟩ := small
  let w := fun z => remove (v x) (v z)
  have hw : ∀ z, ‖w z‖ ≤ 1 := by
    intro z
    unfold w
    nlinarith [energy (v x) (v z) (hv x),hv z,norm_nonneg (v z),norm_nonneg (remove (v x) (v z))]
  have hl : ∑ z ∈ W, ‖w z‖^2 + 2*δ*(∑ z ∈ W, |⟪v x,v z⟫|) ≤
      (∑ z ∈ W, ‖v z‖^2) + W.card*δ^2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, show (W.card:ℝ)*δ^2 = ∑ _z ∈ W, δ^2 by simp,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    unfold w
    rw [real_inner_comm (v z) (v x)]
    nlinarith only [energy (v x) (v z) (hv x),sq_nonneg (δ-|⟪v z,v x⟫|),
      sq_abs ⟪v z,v x⟫]
  cases b with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hb
    linarith only [hl,hb,mul_lt_mul_of_pos_left hx hd,show 0 ≤ δ^2 * W.card by positivity,Finset.sum_nonneg
      (s := W) (f := fun z => ‖w z‖^2) (fun z _ => sq_nonneg _)]
  | succ b =>
    rw [Nat.cast_succ] at hb ⊢
    have hb' : ∑ z ∈ W, ‖w z‖^2 ≤ (b : ℝ)*δ^2*W.card := by
      linarith only [hl,hb,mul_lt_mul_of_pos_left hx hd]
    obtain ⟨c,hc⟩ := codes hd he hN q hq W b w hw hb'
    rw [pow_succ]
    refine ⟨fun y => finProdFinEquiv (c y, q ⟪v y,v x⟫),?_⟩
    intro y z hyz
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (finProdFinEquiv.injective hyz)
    have h₃ := hq _ _ (bound (hv y) (hv x)) (bound (hv z) (hv x)) h₂
    apply (Finset.sum_le_sum (fun i _ => diff (v x) (v y) (v z) (v i)
      (hv x) (hv i) h₃)).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    exact (add_le_add_left (hc _ _ h₁) _).trans_eq (by ring)
termination_by b

theorem code_bound {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ {X : Type v} (W : Finset X) (E : Type u)
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : X → E),
      (∀ x, ‖v x‖ ≤ 1) → ∃ c : X → Fin N, ∀ x y, c x = c y →
        ∑ z ∈ W, |⟪v x,v z⟫-⟪v y,v z⟫| ≤ δ * W.card := by
  let d := δ/4
  have hd' : 0 < d := by unfold d; positivity
  let b := ⌈1/d^2⌉₊
  let η := d/((b:ℝ)+1)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨N,hN,q,hq⟩ := quantize he
  refine ⟨N^b,by positivity,?_⟩
  intro X W E inst ip v hv
  have hb : ∑ z ∈ W, ‖v z‖^2 ≤ (b : ℝ) * d^2 * W.card := by
    have hb1 : 1 ≤ (b : ℝ)*d^2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
    apply (Finset.sum_le_sum (s := W) (g := fun _ => (1:ℝ)) (fun z _ =>
      show ‖v z‖^2 ≤ 1 by nlinarith [hv z,norm_nonneg (v z)])).trans
    simpa using mul_le_mul_of_nonneg_right hb1 (Nat.cast_nonneg (α := ℝ) W.card)
  obtain ⟨c,hc⟩ := codes hd' he hN q hq W b v hv hb
  refine ⟨c, fun x y h => (hc x y h).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hmul : η * ((b:ℝ)+1) = d := div_mul_cancel₀ _ (by positivity)
  linarith [show d = δ/4 from rfl]

end Packing
end OMA.S_mo_514593


namespace OMA.S_mo_514593
open scoped Pointwise RealInnerProductSpace Classical
open SimpleGraph
namespace Packing
universe u
variable {V : Type u} {G : SimpleGraph V} (h : Admissible G) (o : V) (a : ℕ)

noncomputable def overlap (x y : V) : ℝ :=
  ((disk h x (2*a) ∩ disk h y (2*a)).card : ℝ) / ballSize G o (2*a)

def close (e : ℝ) (x y : V) :=
  ∀ Z : Finset V, ∑ z ∈ Z, |overlap h o a x z - overlap h o a y z| ≤ e * ballSize G o a

variable {h o a} {e e' : ℝ} {x y z : V}

lemma triangle_close (hxy : close h o a e x y) (hyz : close h o a e' y z) :
    close h o a (e+e') x z := by
  intro Z
  unfold close at hxy hyz
  simp only [add_mul]
  apply (Finset.sum_le_sum (s := Z) (fun i _ =>
    abs_sub_le (overlap h o a x i) (overlap h o a y i) (overlap h o a z i))).trans
  rw [Finset.sum_add_distrib]
  exact add_le_add (hxy _) (hyz _)

lemma sym_close (hxy : close h o a e x y) : close h o a e y x := by
  intro Z
  simpa only [abs_sub_comm (overlap h o a x _) (overlap h o a y _)] using hxy Z

lemma refl_close (x : V) (he : 0 ≤ e) : close h o a e x x := by
  intro Z
  simpa using mul_nonneg he (Nat.cast_nonneg (α := ℝ) (ballSize G o a))

lemma mono_close (hxy : close h o a e x y) (he : e ≤ e') : close h o a e' x y :=
  fun Z => (hxy Z).trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

lemma move_close (g : G ≃g G) (hxy : close h o a e x y) :
    close h o a e (g x) (g y) := by
  intro Z
  have hu (x z : V) : overlap h o a (g x) z = overlap h o a x (g.symm z) := by
    have hh : (disk h (g x) (2*a) ∩ disk h z (2*a)).image g.symm =
        disk h x (2*a) ∩ disk h (g.symm z) (2*a) := by
      ext v
      rw [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨w,hw,rfl⟩
        rw [Finset.mem_inter,on_disk,on_disk] at hw
        rw [on_disk,on_disk,← move_eq h g x, g.apply_symm_apply, move_eq h g.symm]
        exact hw
      intro hv
      exact ⟨g v, by
        rw [on_disk,on_disk] at hv
        rw [Finset.mem_inter,on_disk,on_disk,move_eq h,← move_eq h g.symm z,g.symm_apply_apply]
        exact hv, g.symm_apply_apply v⟩
    rw [overlap,overlap,← hh,Finset.card_image_of_injective _ g.symm.injective]
  simpa only [Finset.sum_image g.symm.injective.injOn,hu] using hxy (Z.image g.symm)

lemma far_zero (hy : ¬G.edist x y ≤ ↑(4*a)) : overlap h o a x y = 0 := by
  have he : disk h x (2*a) ∩ disk h y (2*a) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [Finset.mem_inter,on_disk,on_disk] at hz
    apply hy
    rw [show 4*a = 2*a+2*a by omega]
    exact join_bound hz.1 (by rw [edist_comm]; exact hz.2)
  simp [overlap,he]

lemma detects {k : ℝ} (hk : 1 ≤ k)
    (hb : (ballSize G o (2*a) : ℝ) ≤ k * ballSize G o a)
    (he : e < 1/k) (hxy : close h o a e x y) : G.edist x y ≤ ↑(5*a) := by
  by_contra hf
  have hk' := zero_lt_one.trans_le hk
  have h0 := zero_lt_one.trans_le (size_one h o a)
  have h1 := zero_lt_one.trans_le (size_one h o (2*a))
  have hv (z : V) (hz : z ∈ disk h x a) : 1/k ≤ |overlap h o a x z - overlap h o a y z| := by
    rw [on_disk] at hz
    have sub : disk h x a ⊆ disk h x (2*a) ∩ disk h z (2*a) := by
      intro w hw
      rw [on_disk] at hw
      rw [two_mul,Finset.mem_inter,on_disk,on_disk]
      exact ⟨hw.trans (by exact_mod_cast Nat.le_add_right a a),
        join_bound (by rw [edist_comm]; exact hz) hw⟩
    have fy : ¬G.edist y z ≤ ↑(4*a) := by
      intro f
      exact hf (by
        have := join_bound hz (show G.edist z y ≤ ↑(4*a) by rw [edist_comm]; exact f)
        rwa [show 5*a = a + 4*a by omega])
    rw [far_zero fy,sub_zero]
    apply le_trans _ (le_abs_self _)
    rw [overlap,div_le_div_iff₀ hk' h1,one_mul,mul_comm _ k]
    apply hb.trans
    rw [← disk_card h o x a]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card sub)) hk'.le
  have hc := (Finset.sum_le_sum hv).trans (hxy (disk h x a))
  rw [Finset.sum_const,nsmul_eq_mul,disk_card h o x a,mul_comm] at hc
  exact he.not_ge (le_of_mul_le_mul_right hc h0)

lemma represent (h : Admissible G) (o : V) (a : ℕ) (W : Finset V) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (v : V → E),
      (∀ x, ‖v x‖ ≤ 1) ∧
      ∀ x ∈ W, ∀ z ∈ W, ⟪v x,v z⟫ = overlap h o a x z := by
  classical
  let B := W.biUnion (fun x => disk h x (2*a))
  let b := (ballSize G o (2*a) : ℝ)
  have hb : 0 < b := zero_lt_one.trans_le (size_one h o _)
  let w : V → EuclideanSpace ℝ B := fun x => WithLp.toLp 2
    (fun i => if i.val ∈ disk h x (2*a) then (Real.sqrt b)⁻¹ else 0)
  have hw (x : V) (hx : x ∈ W) (z : V) : ⟪w x,w z⟫ = overlap h o a x z := by
    let T := disk h x (2*a) ∩ disk h z (2*a)
    let g := fun y => if y ∈ T then b⁻¹ else (0:ℝ)
    have sub : T ⊆ B := fun _ hi => Finset.mem_biUnion.mpr
      ⟨x,hx,(Finset.mem_inter.mp hi).1⟩
    calc
      _ = ∑ i : B, g i.val := by
        rw [PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hix : i.val ∈ disk h x (2*a) <;> by_cases hiz : i.val ∈ disk h z (2*a) <;>
          simp [w,g,T,hix,hiz,Real.inner_apply,← mul_inv,← sq,Real.sq_sqrt hb.le]
      _ = ∑ i ∈ B, g i := Finset.sum_attach B g
      _ = ∑ i ∈ T, g i := (Finset.sum_subset sub (fun i _ hi => if_neg hi)).symm
      _ = overlap h o a x z := by
        rw [Finset.sum_congr rfl (g := fun _ => b⁻¹) (fun i hi => if_pos hi),
          Finset.sum_const,nsmul_eq_mul]
        exact (div_eq_mul_inv _ _).symm
  refine ⟨EuclideanSpace ℝ B,inferInstance,inferInstance,fun x => if x ∈ W then w x else 0,?_,?_⟩
  · intro x
    by_cases hx : x ∈ W
    · simp only [if_pos hx]
      have hh := hw x hx x
      rw [real_inner_self_eq_norm_sq,overlap,Finset.inter_self,disk_card h o x (2*a),
        div_self (show (ballSize G o (2*a):ℝ) ≠ 0 from hb.ne')] at hh
      nlinarith
    simp [hx]
  intro x hx z hz
  simp only [if_pos hx,if_pos hz,hw x hx]

lemma nets {δ k : ℝ} (hd : 0 < δ) (hk : 1 ≤ k) (s : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ {V : Type u} {G : SimpleGraph V} (h : Admissible G) (o : V) (a : ℕ),
      (ballSize G o (s*a+4*a) : ℝ) ≤ k * ballSize G o a →
      ∃ c : V → Fin N, ∀ x ∈ disk h o (s*a), ∀ y ∈ disk h o (s*a),
        c x = c y → close h o a δ x y := by
  have hk' := zero_lt_one.trans_le hk
  obtain ⟨N,hN,hc⟩ := code_bound.{u,u} (div_pos hd hk')
  refine ⟨N,hN,?_⟩
  intro V G h o a hb
  let W := disk h o (s*a+4*a)
  obtain ⟨E,inst,inst',v,hv,hr⟩ := represent h o a W
  obtain ⟨c,hs⟩ := hc W E v hv
  refine ⟨c,?_⟩
  intro x hx y hy eq Z
  have inc : disk h o (s*a) ⊆ W := by
    intro z hz
    rw [on_disk] at hz
    exact (on_disk ..).mpr (hz.trans (by exact_mod_cast Nat.le_add_right (s*a) (4*a)))
  have out (z : V) (hz : z ∉ W) (x : V) (hx : x ∈ disk h o (s*a)) : overlap h o a x z = 0 :=
    far_zero (fun e => hz ((on_disk ..).mpr (join_bound ((on_disk ..).mp hx) e)))
  calc
    _ ≤ ∑ z ∈ W, |overlap h o a x z - overlap h o a y z| := by
      apply le_trans (b := ∑ z ∈ Z ∩ W, |overlap h o a x z - overlap h o a y z|)
      · exact le_of_eq (Finset.sum_subset Finset.inter_subset_left (by
          intro z hz hn
          have hzw : z ∉ W := fun h' => hn (Finset.mem_inter.mpr ⟨hz,h'⟩)
          rw [out z hzw x hx,out z hzw y hy, sub_self,abs_zero])).symm
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ => abs_nonneg _)
    _ = ∑ z ∈ W, |⟪v x,v z⟫ - ⟪v y,v z⟫| := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [hr _ (inc hx) _ hz,hr _ (inc hy) _ hz]
    _ ≤ δ / k * W.card := hs x y eq
    _ ≤ δ * ballSize G o a := by
      unfold W
      rw [disk_card h o o]
      exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ δ / k)).trans_eq
        (by rw [← mul_assoc, div_mul_cancel₀ _ hk'.ne'])

end Packing
end OMA.S_mo_514593


namespace OMA.S_mo_514593
open SimpleGraph
open scoped Pointwise
namespace Packing
universe u
variable {V : Type*} {G : SimpleGraph V} {h : Admissible G} {o : V}
  {a s : ℕ} {k : ℝ}

private lemma act_disk {g : G ≃g G} {x : V} {t : ℕ}
    (hg : g ∈ movers G o a ^ t) (hx : x ∈ disk h o (s*a)) :
    g x ∈ disk h o ((t+s)*a) := by
  have hg' : G.edist o (g o) ≤ ↑(t*a) := by
    clear hx
    induction t generalizing g with
    | zero =>
      rw [pow_zero,Set.mem_one] at hg
      subst g
      change G.edist o o ≤ _
      simp
    | succ t ih =>
      rw [pow_succ] at hg
      obtain ⟨p,hp,q,hq,rfl⟩ := hg
      rw [Nat.succ_mul,RelIso.mul_apply]
      exact join_bound (ih hp) (by rw [move_eq h]; exact hq)
  rw [on_disk,add_mul]
  exact join_bound hg' (by rw [move_eq h]; exact (on_disk ..).mp hx)

private noncomputable def tol (k : ℝ) (j : ℕ) := 1 / (2*k*2^j)
private lemma tol_pos (hk : 1 ≤ k) (j : ℕ) : 0 < tol k j := by
  have := zero_lt_one.trans_le hk
  unfold tol
  positivity

def small (h : Admissible G) (o : V) (a : ℕ) (k : ℝ) (j : ℕ) : Set (G ≃g G) :=
  {g | ∀ x ∈ disk h o (j*a), close h o a (tol k j) (g x) x}

lemma tower_rules (h : Admissible G) (o : V) (hk : 1 ≤ k) (ha : 0 < a)
    (hap : IsApproximateSubgroup k (movers G o a)) (j : ℕ) :
    1 ∈ small h o a k j ∧ (small h o a k j)⁻¹ = small h o a k j ∧
    small h o a k (j+1) * small h o a k (j+1) ⊆ small h o a k j ∧
    (∀ p ∈ movers G o a, ∀ g ∈ small h o a k (j+1),
      p⁻¹ * g * p ∈ small h o a k j) ∧
    small h o a k j ⊆ movers G o a ^ 5 := by
  have ht := tol_pos hk j
  have half : tol k (j+1) + tol k (j+1) = tol k j := by
    unfold tol
    rw [pow_succ]
    ring
  have inc : disk h o (j*a) ⊆ disk h o ((j+1)*a) := by
    intro x hx
    rw [on_disk] at hx ⊢
    exact hx.trans (by exact_mod_cast Nat.mul_le_mul_right a (Nat.le_succ j))
  have inv (g : G ≃g G) (hg : g ∈ small h o a k j) : g⁻¹ ∈ small h o a k j := by
    intro x hx
    simpa only [RelIso.inv_apply_self] using
      sym_close (move_close g⁻¹ (hg x hx))
  refine ⟨fun x _ => refl_close x ht.le,?_,?_,?_,?_⟩
  · ext g
    exact ⟨fun hh => by simpa using inv g⁻¹ hh,inv g⟩
  · rintro _ ⟨g,hg,p,hp,rfl⟩ x hx
    rw [RelIso.mul_apply,← half]
    exact triangle_close (move_close g (hp x (inc hx))) (hg x (inc hx))
  · intro p hp g hg x hx
    have hp' : p ∈ movers G o a ^ 1 := by rwa [pow_one]
    have hz := act_disk hp' hx
    rw [Nat.add_comm 1] at hz
    have hz' := move_close p⁻¹ (hg _ hz)
    simp only [RelIso.mul_apply,RelIso.inv_apply_self] at hz' ⊢
    exact mono_close hz' (by linarith)
  intro g hg
  have hsq := hap.sq_covBySMul
  rw [sq,mover_mul h,← two_mul] at hsq
  have hv := disk_of_cover h o hsq
  have ht' : tol k j < 1/k := by
    apply one_div_lt_one_div_of_lt (by linarith)
    exact lt_of_lt_of_le (show k < 2*k by linarith)
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num)))
  have hdist := detects hk hv ht' (sym_close (hg o (by rw [on_disk]; simp)))
  rw [← mover_pow h o ha, ← pow_mul,mul_comm a, mover_pow h o (by positivity : 0 < 5*a)]
  exact hdist

lemma tower_cover (hk : 1 ≤ k) (t j : ℕ) :
    ∃ L : ℕ, ∀ {V : Type u} {G : SimpleGraph V} (h : Admissible G) (o : V) (a : ℕ),
      0 < a → IsApproximateSubgroup k (movers G o a) →
      ∃ F : Finset (G ≃g G), (F : Set (G ≃g G)) ⊆ movers G o a ^ t ∧
        movers G o a ^ t ⊆ (F : Set (G ≃g G)) * small h o a k j ∧ F.card ≤ L := by
  classical
  let d := t+j+4
  have hd := tol_pos hk j
  obtain ⟨N,hN,net⟩ := nets.{u} (show 0 < tol k j/3 by positivity)
    (one_le_pow₀ hk (n := d-1)) (t+j)
  refine ⟨N^N,?_⟩
  intro V G h o a ha hap
  let A := movers G o a
  have h1 := hap.one_mem
  have hb : (ballSize G o ((t+j)*a+4*a) : ℝ) ≤ k^(d-1)*ballSize G o a := by
    obtain ⟨X,hX,hc⟩ := hap.sq_covBySMul
    rw [smul_eq_mul] at hc
    have hh : CovBySMul (G ≃g G) (k^(d-1)) (A^d) A := by
      refine ⟨X^(d-1), (Nat.cast_le.mpr Finset.card_pow_le).trans ?_, ?_⟩
      · rw [Nat.cast_pow]; gcongr
      rw [smul_eq_mul,Finset.coe_pow]
      exact Set.pow_subset_pow_mul_of_sq_subset_mul hc (by unfold d; omega)
    have hd' : 0 < d := by unfold d; omega
    have eq : A^d = movers G o (d*a) := by
      unfold A
      rw [← mover_pow h o ha,← pow_mul,mul_comm,mover_pow h o (by positivity : 0 < d*a)]
    rw [eq] at hh
    rw [← add_mul]
    exact disk_of_cover h o hh
  obtain ⟨c,hc⟩ := net h o a hb
  let W := disk h o (j*a)
  have chooseX (i : Fin N) : ∃ x ∈ W, ∀ y ∈ W, c y = i → c x = i := by
    by_cases he : ∃ x ∈ W, c x = i
    · obtain ⟨x,hx,hi⟩ := he
      exact ⟨x,hx,fun _ _ _ => hi⟩
    exact ⟨o,(on_disk ..).mpr (by simp),fun y hy hi => (he ⟨y,hy,hi⟩).elim⟩
  choose w hw hcw using chooseX
  let code := fun (g : G ≃g G) i => c (g (w i))
  have pick (b : Fin N → Fin N) : ∃ p ∈ A^t, ∀ g ∈ A^t, code g = b → code p = b := by
    by_cases he : ∃ p ∈ A^t, code p = b
    · obtain ⟨p,hp,hb⟩ := he
      exact ⟨p,hp,fun _ _ _ => hb⟩
    exact ⟨1,Set.one_mem_pow h1,fun g hg hb => (he ⟨g,hg,hb⟩).elim⟩
  choose p hp hcp using pick
  refine ⟨Finset.univ.image p,?_,?_,Finset.card_image_le.trans (by simp)⟩
  · intro g hg
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hg
    exact hp b
  intro g hg
  let q := p (code g)
  refine ⟨q,Finset.mem_image_of_mem p (Finset.mem_univ _),q⁻¹*g,?_,mul_inv_cancel_left _ _⟩
  intro x hx
  let y := w (c x)
  have hy := hw (c x)
  have hxy := hc _ (act_disk (t := t) (g := 1) (Set.one_mem_pow h1) hx)
    _ (act_disk (t := t) (g := 1) (Set.one_mem_pow h1) hy) (hcw _ _ hx rfl).symm
  have hq : q ∈ A^t := hp _
  have hmid := hc _ (act_disk hg hy) _ (act_disk hq hy) (congrFun (hcp _ g hg rfl).symm (c x))
  have htotal := triangle_close (triangle_close (move_close g hxy) hmid)
    (move_close q (sym_close hxy))
  have hres := move_close q⁻¹ htotal
  change close h o a _ (q⁻¹ (g x)) (q⁻¹ (q x)) at hres
  rw [RelIso.inv_apply_self] at hres
  exact mono_close hres (by linarith)

end Packing
end OMA.S_mo_514593


namespace OMA.S_mo_514593
open MeasureTheory Lovasz.Trapping
open scoped Pointwise
variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [MeasurableSpace D] [BorelSpace D]

private lemma measure_cover (μ : Measure D) [μ.IsHaarMeasure]
    {U B : Set D} (hc : IsCompact U) (hbu : B ⊆ U) (hub : U ⊆ B^3)
    {X : Finset D} (hcov : B^2 ⊆ (X : Set D) * B) :
    μ.real (U^4) ≤ (X.card : ℝ)^11 * μ.real U := by
  classical
  let F := X^11
  let f (x : D) := (fun y => x⁻¹*y) ⁻¹' U
  have hcover : U^4 ⊆ ⋃ x ∈ F, f x := by
    have hp := Set.pow_subset_pow_mul_of_sq_subset_mul hcov (by decide : 12 ≠ 0)
    rw [show 12-1 = 11 by decide, ← Finset.coe_pow] at hp
    have hh := Set.pow_subset_pow_left (n := 4) hub
    rw [← pow_mul] at hh
    intro y hy
    obtain ⟨x,hx,z,hz,rfl⟩ := hp (hh hy)
    apply Set.mem_biUnion hx
    change x⁻¹*(x*z) ∈ U
    rw [inv_mul_cancel_left]; exact hbu hz
  have hcomp : IsCompact (⋃ x ∈ F, f x) := by
    apply F.finite_toSet.isCompact_biUnion
    intro x _
    have he : f x = (fun y => x*y) '' U := by
      ext y
      exact ⟨fun hy => ⟨_,hy,mul_inv_cancel_left _ _⟩, by
        rintro ⟨z,hz,rfl⟩
        change x⁻¹*(x*z) ∈ U
        rwa [inv_mul_cancel_left]⟩
    rw [he]
    exact hc.image (continuous_const.mul continuous_id)
  have eq (x : D) : μ.real (f x) = μ.real U := by
    simp only [Measure.real, f,measure_preimage_mul]
  apply (measureReal_mono hcover hcomp.measure_lt_top.ne).trans
  apply (measureReal_biUnion_finset_le F f).trans
  simp only [eq,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  exact_mod_cast (Finset.card_pow_le (s := X) (n := 11))

theorem kernel_inside (μ : Measure D) [μ.IsHaarMeasure]
    {B V : Set D} (hbc : IsCompact (closure B)) (h1 : 1 ∈ B) (hi : B⁻¹ = B)
    (hv : V⁻¹ = V) (J : Subgroup D) (ho : IsOpen (J : Set D)) (hj : (J : Set D) ⊆ B)
    {M p κ : ℕ} (hp : 1 ≤ p) (hk : 2 ≤ κ) (hM : 8*p*κ^11 ≤ M)
    {X : Finset D} (hX : X.card ≤ κ) (hcov : B^2 ⊆ (X : Set D) * B)
    (conj : Lovasz.BGT.conjSet V (B^12) ^ M ⊆ B)
    (first : ∀ g : D, (∀ i : ℕ, 1 ≤ i → i ≤ p → g^i ∈ B^100) → g ∈ B)
    {m : ℕ} (second : ∀ g : D, (∀ i : ℕ, 1 ≤ i → i ≤ m → g^i ∈ B) → g ∈ V) :
    ∃ H : Subgroup D, (H : Set D) ⊆ B^3 ∧ B ⊆ (Subgroup.normalizer (H : Set D) : Set D) ∧
      J ≤ H := by
  let U := (J : Set D) * B * (J : Set D)
  have hbu : B ⊆ U := fun x hx =>
    ⟨_,Set.mul_mem_mul J.one_mem hx,_,J.one_mem,by simp⟩
  have hub : U ⊆ B^3 := by
    rw [pow_succ,sq]
    exact Set.mul_subset_mul (Set.mul_subset_mul hj Set.Subset.rfl) hj
  have hu : IsOpen U := ho.mul_left
  have hs : U⁻¹ = U := by
    have inv (x : D) (hx : x ∈ U) : x⁻¹ ∈ U := by
      obtain ⟨_,⟨z,hz,y,hy,rfl⟩,w,hw,rfl⟩ := hx
      have hy' := Set.inv_mem_inv.mpr hy
      rw [hi] at hy'
      exact ⟨_,Set.mul_mem_mul (J.inv_mem hw) hy',_,J.inv_mem hz,by simp [mul_inv_rev,mul_assoc]⟩
    ext x
    exact ⟨fun h => by simpa using inv x⁻¹ h,inv x⟩
  have hcl : IsClosed U := by
    have he : Uᶜ * (J : Set D) = Uᶜ := by
      refine Set.Subset.antisymm ?_ (fun x hx => ⟨x,hx,1,J.one_mem,mul_one _⟩)
      rintro _ ⟨x,hx,y,hy,rfl⟩ ⟨z,hz,w,hw,e⟩
      apply hx
      exact ⟨z,hz,w*y⁻¹,J.mul_mem hw (J.inv_mem hy),by change z * (w*y⁻¹) = x; change z*w=x*y at e; rw [← mul_assoc,e,mul_inv_cancel_right]⟩
    rw [← isOpen_compl_iff,← he]
    exact ho.mul_left
  have hc : IsCompact U := (isCompact_pow hbc 3).of_isClosed_subset hcl
    (hub.trans (Set.pow_subset_pow_left subset_closure))
  have hv' := measure_cover μ hc hbu hub hcov
  have hm0 : 1 ≤ M := by
    have hκ : 0 < κ := by omega
    exact (show 0 < 8*p*κ^11 by positivity).trans_le hM
  have hm : 4 * (p : ℝ) * μ.real (U^4) < μ.real U * M := by
    have hpos : 0 < μ.real U := ENNReal.toReal_pos (hu.measure_pos μ ⟨1,hbu h1⟩).ne'
      hc.measure_lt_top.ne
    have hκ : 0 < (κ : ℝ) := by exact_mod_cast (show 0 < κ by omega)
    have hk' : (X.card : ℝ) ≤ κ := by exact_mod_cast hX
    have hM' : (8:ℝ)*p*(κ:ℝ)^11 ≤ M := by exact_mod_cast hM
    calc
      _ ≤ 4 * (p : ℝ) * ((X.card : ℝ)^11 * μ.real U) := by gcongr
      _ ≤ 4 * (p : ℝ) * ((κ : ℝ)^11 * μ.real U) := by gcongr
      _ < μ.real U * (8 * (p : ℝ) * (κ : ℝ)^11) := by
        linarith only [show 0 < (p:ℝ) * (κ:ℝ)^11 * μ.real U by positivity]
      _ ≤ _ := by gcongr
  have h4 : U^4 ⊆ B^12 := by simpa only [← pow_mul] using Set.pow_subset_pow_left (n := 4) hub
  have hconj : Lovasz.BGT.conjSet V (U^4)^M ⊆ U := by
    apply Set.Subset.trans _ (conj.trans hbu)
    apply Set.pow_subset_pow_left
    rintro _ ⟨v,hv',g,hg,rfl⟩
    exact ⟨v,hv',g,h4 hg,rfl⟩
  have first' (g : D) (hg : ∀ i : ℕ, 1 ≤ i → i ≤ p → g^i ∈ U^4) : g ∈ U :=
    hbu (first g (fun i hi' hip => Set.pow_subset_pow_right h1 (by decide : 12 ≤ 100)
      (h4 (hg i hi' hip))))
  have second' (g : D) (hg : ∀ i : ℕ, 1 ≤ i → i ≤ m*p → g^i ∈ U) : g ∈ V := by
    apply second
    intro i hi' him
    apply first
    intro j hj' hjp
    rw [← pow_mul]
    exact Set.pow_subset_pow_right h1 (by decide : 3 ≤ 100)
      (hub (hg _ (Nat.mul_pos hi' hj') (Nat.mul_le_mul him hjp)))
  obtain ⟨H,sub,norm,maxi⟩ := maximal_inside μ hu hc (hbu h1) hs hv hp hm0 hm hconj first' second'
  exact ⟨H,sub.trans hub,hbu.trans norm,maxi J (hj.trans hbu)⟩
end OMA.S_mo_514593

open scoped Pointwise
open Filter
namespace Lovasz.UltraModel

open Ultra

/-- A set covered by at most `M` translates `F · B` (with `F ⊆ C`, `1 ∈ C`) is covered by the
translates by an explicit `M`-tuple of elements of `C`. -/
lemma exists_tuple_of_finset_cover {H : Type*} [Group H] {F : Finset H} {M : ℕ}
    (hF : F.card ≤ M) {A B C : Set H} (hC1 : (1 : H) ∈ C) (hFC : (F : Set H) ⊆ C)
    (hcov : A ⊆ (F : Set H) * B) :
    (∀ i : Fin M, F.toList.getD i 1 ∈ C) ∧ A ⊆ ⋃ i : Fin M, {F.toList.getD i 1} * B := by
  refine ⟨fun i => ?_, fun a ha => ?_⟩
  · by_cases hi : (i : ℕ) < F.toList.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hFC (Finset.mem_toList.1 (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact hC1
  · obtain ⟨f, hf, b, hb, rfl⟩ := hcov ha
    obtain ⟨k, hk, hkf⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hf)
    have hkM : k < M := by rw [Finset.length_toList] at hk; omega
    refine Set.mem_iUnion.2 ⟨⟨k, hkM⟩, f, ?_, b, hb, rfl⟩
    simp only [Set.mem_singleton_iff]
    rw [List.getD_eq_getElem _ _ hk, hkf]

theorem make_tower {K : ℝ} (G : ℕ → Type*) [∀ n, Group (G n)]
    (A : ∀ n, Set (G n)) (hA : ∀ n, IsApproximateSubgroup K (A n))
    (B : ∀ n, ℕ → Set (G n)) (hB1 : ∀ n j, 1 ∈ B n j)
    (hBinv : ∀ n j, (B n j)⁻¹ = B n j)
    (hBmul : ∀ n j, B n (j+1) * B n (j+1) ⊆ B n j)
    (hBconj : ∀ n j, ∀ a ∈ A n, ∀ b ∈ B n (j+1), a⁻¹*b*a ∈ B n j)
    (hBA : ∀ n j, B n j ⊆ A n ^ 5) (M : ℕ → ℕ → ℕ)
    (hcov : ∀ n r j, ∃ F : Finset (G n), (F : Set (G n)) ⊆ A n ^ r ∧
      A n ^ r ⊆ (F : Set (G n)) * B n j ∧ F.card ≤ M r j)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) :
    ∃ T : TowerData U G, T.A = internal U A ∧ ∀ j, T.B j = internal U (fun n => B n j) := by
  classical
  refine ⟨{
    nonprincipal := hU
    A := internal U A
    B := fun j => internal U (fun n => B n j)
    A_int := isInternal_internal A
    B_int := fun j => isInternal_internal _
    one_mem_A := (mk_mem_internal_iff A 1).2 (Eventually.of_forall fun n => (hA n).one_mem)
    inv_A := by
      rw [← internal_inv, internal_eq_iff]
      exact Eventually.of_forall fun n => (hA n).inv_eq_self
    one_mem_B := fun j => (mk_mem_internal_iff _ 1).2 (Eventually.of_forall fun n => hB1 n j)
    inv_B := fun j => by
      rw [← internal_inv, internal_eq_iff]
      exact Eventually.of_forall fun n => hBinv n j
    mul_B := fun j => by
      rw [← internal_mul, internal_subset_iff]
      exact Eventually.of_forall fun n => hBmul n j
    conj_B := fun j a ha b hb => by
      obtain ⟨x, rfl⟩ := mk_surjective a
      obtain ⟨y, rfl⟩ := mk_surjective b
      rw [mk_mem_internal_iff] at ha hb
      rw [← mk_inv, ← mk_mul, ← mk_mul, mk_mem_internal_iff]
      exact (ha.and hb).mono fun n hn => hBconj n j _ hn.1 _ hn.2
    B_sub := fun j => by
      rw [← internal_pow, internal_subset_iff]
      exact Eventually.of_forall fun n => hBA n j
    cover := fun r j => by
      choose F hFA hFcov hFcard using fun n => hcov n r j
      set t : Fin (M r j) → ∀ n, G n := fun i n => (F n).toList.getD i 1 with htdef
      have ht : ∀ n, (∀ i : Fin (M r j), t i n ∈ A n ^ r) ∧
          A n ^ r ⊆ ⋃ i : Fin (M r j), {t i n} * B n j := fun n =>
        exists_tuple_of_finset_cover (hFcard n) (Set.one_mem_pow (hA n).one_mem) (hFA n) (hFcov n)
      have hcovU : internal U (fun n => A n ^ r) ⊆
          ⋃ i, {mk (t i)} * internal U (fun n => B n j) :=
        (internal_subset_translates_iff t _ _).2 (Eventually.of_forall fun n => (ht n).2)
      rw [internal_pow] at hcovU
      refine ⟨Finset.univ.image fun i => mk (t i), ?_, ?_⟩
      · intro q hq
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hq
        obtain ⟨i, rfl⟩ := hq
        rw [← internal_pow, mk_mem_internal_iff]
        exact Eventually.of_forall fun n => (ht n).1 i
      · refine hcovU.trans fun q hq => ?_
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq
        obtain ⟨_, rfl, b, hb, rfl⟩ := hi
        exact Set.mul_mem_mul (by simp) hb }, rfl, fun _ => rfl⟩


def Data {D : Type*} [Group D] (A J : Set D) (q r : ℕ) :=
  ∃ (B S : Set D) (p m κ N : ℕ) (X Y : Finset D), 1 ≤ p ∧ 2 ≤ κ ∧ 8*p*κ^11 ≤ N ∧
    1 ∈ B ∧ B⁻¹ = B ∧ S⁻¹ = S ∧ J ⊆ B ∧ B ⊆ A^q ∧
    X.card ≤ κ ∧ B^2 ⊆ (X : Set D) * B ∧
    Y.card ≤ r ∧ A ⊆ (Y : Set D) * B ∧
    Lovasz.BGT.conjSet S (B^12)^N ⊆ B ∧
    (∀ g : D, (∀ i : ℕ, 1 ≤ i → i ≤ p → g^i ∈ B^100) → g ∈ B) ∧
    (∀ g : D, (∀ i : ℕ, 1 ≤ i → i ≤ m → g^i ∈ B) → g ∈ S)

theorem transfer {G : ℕ → Type*} [∀ n, Group (G n)] {U : Ultrafilter ℕ}
    (T : TowerData U G) {A : ∀ n, Set (G n)} {B : ∀ n, ℕ → Set (G n)}
    (eA : T.A = internal U A) (eB : ∀ j, T.B j = internal U (fun n => B n j)) :
    ∃ j q r : ℕ, ∀ᶠ n in U, Data (A n) (B n j) q r := by
  classical
  obtain ⟨Bs,Ss,κ,p,m,N,k,q,r,t,y,hκ,hp,hm,hN,hk,h1,hBinv,ht,hcov,hSinv,hconj,
    htrap1,htrap2,⟨j,hBJ⟩,hBq,hYA⟩ := T.exists_internal_flexible_data
  refine ⟨j,q,r,?_⟩
  have e1 : ∀ᶠ n in U, (1 : G n) ∈ Bs n := by
    have := (mk_mem_internal_iff Bs 1).1 h1; exact this
  have e2 : ∀ᶠ n in U, (Bs n)⁻¹ = Bs n := by
    rw [← internal_inv, internal_eq_iff] at hBinv; exact hBinv
  have e3 : ∀ᶠ n in U, ∀ i, t i n ∈ Bs n ^ 3 := by
    refine eventually_all.2 fun i => ?_
    have := ht i
    rw [← internal_pow, mk_mem_internal_iff] at this
    exact this
  have e4 : ∀ᶠ n in U, Bs n * Bs n ⊆ ⋃ i, {t i n} * Bs n := by
    rw [← internal_mul] at hcov
    exact (internal_subset_translates_iff t _ Bs).1 hcov
  have e5 : ∀ᶠ n in U, (Ss n)⁻¹ = Ss n := by
    rw [← internal_inv, internal_eq_iff] at hSinv; exact hSinv
  have e6 : ∀ᶠ n in U, Lovasz.BGT.conjSet (Ss n) (Bs n ^ 12) ^ N ⊆ Bs n := by
    rw [← internal_pow Bs 12, ← internal_conjSet, ← internal_pow, internal_subset_iff] at hconj
    exact hconj
  have e7 : ∀ᶠ n in U, ∀ g : G n, (∀ i : ℕ, 1 ≤ i → i ≤ p → g ^ i ∈ Bs n ^ 100) → g ∈ Bs n := by
    rw [← internal_pow Bs 100] at htrap1
    exact (internal_powTrap_iff p _ Bs).1 htrap1
  have e8 : ∀ᶠ n in U, ∀ g : G n, (∀ i : ℕ, 1 ≤ i → i ≤ m → g ^ i ∈ Bs n) → g ∈ Ss n :=
    (internal_powTrap_iff m Bs Ss).1 htrap2
  rw [eA,← internal_pow, internal_subset_iff] at hBq
  rw [eB,internal_subset_iff] at hBJ
  rw [eA] at hYA
  have e9 := (internal_subset_translates_iff y A Bs).1 hYA
  filter_upwards [e1, e2, e4, e5, e6, e7, e8, hBq, hBJ, e9] with n h1 h2 h4 h5 h6 h7 h8 h9 h10 h11

  let X := Finset.univ.image fun i => t i n
  let Y := Finset.univ.image fun i => y i n
  have hX : X.card ≤ κ := Finset.card_image_le.trans (by simp; omega)
  have hY : Y.card ≤ r := Finset.card_image_le.trans (by simp)
  refine ⟨Bs n,Ss n,p,m,κ,N,X,Y,hp,hκ,hN,h1,h2,h5,h10,h9,hX,?_,hY,?_,h6,h7,h8⟩
  · rw [sq]
    intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (h4 hz)
    obtain ⟨_,rfl,b,hb,rfl⟩ := hi
    exact ⟨t i n,Finset.mem_image_of_mem _ (Finset.mem_univ i),b,hb,rfl⟩
  intro z hz
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (h11 hz)
  obtain ⟨_,rfl,b,hb,rfl⟩ := hi
  exact ⟨y i n,Finset.mem_image_of_mem _ (Finset.mem_univ i),b,hb,rfl⟩

end Lovasz.UltraModel


namespace OMA.S_mo_514593
open SimpleGraph Filter Topology Sections
open scoped Pointwise
namespace ActionTopology

private theorem get_quotient {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (H J : Subgroup D) (hj : J ≤ H) (ho : IsOpen (J : Set D))
    {S : Set D} (hs : 1 ∈ S) (hc : IsCompact S) (hg : ∀ x : D, ∃ n : ℕ, x ∈ S^n)
    {L r : ℕ} (hr : L ≤ 2*r)
    {Y : Finset D} (hy : Y.card ≤ L) (hcov : S^(2*r) ⊆ (Y : Set D) * (Subgroup.normalizer (H : Set D) : Set D)) :
    ∃ (Q : Type) (_ : Group Q) (p : D →* Q), Function.Surjective p ∧
      (p '' S).Finite ∧ ∀ x, p x = 1 → x ∈ H := by
  classical
  let N := Subgroup.normalizer (H : Set D)
  let idD := MonoidHom.id D
  let m := QuotientGroup.mk (s := N)
  have sub : m '' (idD '' (S^(2*r))) ⊆ m '' (Y : Set D) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := hcov hx
    exact ⟨y,hy,QuotientGroup.eq.mpr (by change y⁻¹*(y*z) ∈ N; rwa [inv_mul_cancel_left])⟩
  have hf := Y.finite_toSet.image m
  have hi := (Set.ncard_le_ncard sub hf).trans (Set.ncard_image_le Y.finite_toSet)
  rw [Set.ncard_coe_finset] at hi
  obtain ⟨F,_,_,rep⟩ := short_cover hs hg idD N hr (hf.subset sub) (hi.trans hy)
  let P := H.normalCore
  have nh : (P : Set D) ∈ 𝓝 (1 : D) := by
    have near (y : D) : ∀ᶠ x in 𝓝 (1 : D), y⁻¹*x*y ∈ J := by
      have c : Continuous (fun x => y⁻¹*x*y) :=
        (continuous_const.mul continuous_id).mul continuous_const
      exact (c.tendsto 1).eventually (ho.mem_nhds (by simp))
    filter_upwards [(eventually_all_finset F).mpr (fun y _ => near y)] with x hx
    change x ∈ H.normalCore
    intro z
    obtain ⟨y,hy,hzy⟩ := rep z⁻¹
    change y⁻¹*z⁻¹ ∈ N at hzy
    have hz : z*y ∈ N := by simpa using N.inv_mem hzy
    have mem : y⁻¹*x*y ∈ H := hj (hx y hy)
    have hn := (Subgroup.mem_normalizer_iff.mp hz _).mp mem
    convert hn using 1
    group
  let p := QuotientGroup.mk' P
  have onto : Function.Surjective p := QuotientGroup.mk'_surjective _
  have finite : (p '' S).Finite := by
    let W (x : D) := {y | x⁻¹*y ∈ P}
    have hw (x : D) (_ : x ∈ S) : W x ∈ 𝓝 x := by
      have ht := (continuous_const.mul continuous_id : Continuous (fun y => x⁻¹*y)).tendsto x
      exact ht (by simpa using nh)
    obtain ⟨F,_,hf⟩ := hc.elim_nhds_subcover W hw
    apply (F.finite_toSet.image p).subset
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hyx⟩ := Set.mem_iUnion₂.mp (hf hx)
    exact ⟨y,hy,QuotientGroup.eq.mpr hyx⟩
  haveI : Countable (D ⧸ P) := by
    apply Set.countable_univ_iff.mp
    apply (Set.countable_iUnion (fun n => (image_pow_finite finite n).countable)).mono
    intro x _
    obtain ⟨y,rfl⟩ := onto x
    obtain ⟨n,hn⟩ := hg y
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_image_of_mem p hn⟩
  let e : Shrink.{0} (D ⧸ P) ≃* (D ⧸ P) := Shrink.mulEquiv
  refine ⟨_,inferInstance,e.symm.toMonoidHom.comp p,e.symm.surjective.comp onto,?_,?_⟩
  · change ((fun x => e.symm (p x)) '' S).Finite
    rw [← Set.image_image]
    exact finite.image _
  intro x hx
  have hw : p x = 1 := e.symm.injective (hx.trans (map_one e.symm).symm)
  exact H.normalCore_le ((QuotientGroup.eq_one_iff (N := P) _).mp hw)

variable {V : Type*} {G : SimpleGraph V}
local instance actionTopoAgain [TopologicalSpace V] (G : SimpleGraph V) : TopologicalSpace (G ≃g G) := actionTopology G
private theorem local_quotient [TopologicalSpace V] [DiscreteTopology V]
    (h : Admissible G) (o : V) {r j q L : ℕ} (hr : 0 < r) (hl : L ≤ 2*r)
    {k : ℝ} (hk : 1 ≤ k)
    (hd : Lovasz.UltraModel.Data (movers G o (2*r)) (Packing.small h o (2*r) k j) q L) :
    ∃ (D : Type) (_ : Group D) (p : (G ≃g G) →* D), Function.Surjective p ∧
      (p '' movers G o 1).Finite ∧
      ∀ x, p x = 1 → x ∈ movers G o 1 ^ ((6*q)*r) := by
  classical
  letI := group_topology G
  letI := (embed G).t2Space
  letI : LocallyCompactSpace (G ≃g G) :=
    (movers_compact h o 1).locallyCompactSpace_of_mem_nhds_of_group
      ((movers_open o 1).mem_nhds (x := (1 : G ≃g G)) (by change G.edist o o ≤ _; simp))
  letI := borel (G ≃g G)
  letI : BorelSpace (G ≃g G) := ⟨rfl⟩
  let W := disk h o (j*(2*r))
  let J := fixingSubgroup (G ≃g G) (W : Set V)
  have ho : IsOpen (J : Set (G ≃g G)) := by
    apply J.isOpen_of_mem_nhds (g := 1)
    filter_upwards [(eventually_all_finset W).mpr (fun x _ =>
      at_iff.mp (tendsto_id (x := 𝓝 (1 : G ≃g G))) x)] with g hg
    exact (mem_fixingSubgroup_iff (G ≃g G)).mpr fun x hx => hg x hx
  obtain ⟨B,S,p,m,κ,N,X,Y,hp,hκ,hN,h1,hi,hv,hj,hb,hX,hcov,hY,hA,hconj,first,second⟩ := hd
  have hJB : (J : Set (G ≃g G)) ⊆ B := by
    intro g hg
    apply hj
    intro x hx
    have he : g x = x := (mem_fixingSubgroup_iff (G ≃g G)).mp hg x hx
    rw [he]
    exact Packing.refl_close _ (Packing.tol_pos hk _).le
  have hbc : IsCompact (closure B) :=
    (Lovasz.Trapping.isCompact_pow (movers_compact h o (2*r)) q).closure_of_subset hb
  obtain ⟨H,hsub,hn,hJ⟩ := kernel_inside (MeasureTheory.Measure.haar) hbc h1 hi hv J ho hJB hp hκ
    hN hX hcov hconj first second
  have hgen (x : G ≃g G) : ∃ n : ℕ, x ∈ movers G o 1 ^ n := by
    obtain ⟨w,hw⟩ := h.1.exists_walk_length_eq_edist o (x o)
    refine ⟨w.length+1,?_⟩
    rw [mover_pow h o (Nat.succ_pos _)]
    change G.edist o (x o) ≤ ↑(w.length+1)
    rw [← hw]
    exact_mod_cast Nat.le_succ _
  rw [← mover_pow h o (by omega : 0 < 2*r)] at hA hb
  obtain ⟨D,inst,f,hf,fin,ker⟩ := get_quotient H J hJ ho
    (by change G.edist o o ≤ _; simp : (1 : G ≃g G) ∈ movers G o 1)
    (movers_compact h o 1) hgen hl hY (hA.trans (Set.mul_subset_mul Set.Subset.rfl hn))
  refine ⟨D,inst,f,hf,fin,?_⟩
  intro x hx
  have he := Set.pow_subset_pow_left (n := 3) hb (hsub (ker x hx))
  rwa [← pow_mul,← pow_mul,show 2*r*(q*3) = 6*q*r by ring] at he

end ActionTopology
end OMA.S_mo_514593


namespace OMA.S_mo_514593
open SimpleGraph Filter Packing
open scoped Pointwise
universe u
theorem open_bound : OpenBound.{u} := by
  classical
  intro k hk
  let good {V : Type u} (G : SimpleGraph V) (o : V) (r L : ℕ) :=
      ∃ (D : Type) (_ : Group D) (p : (G ≃g G) →* D), Function.Surjective p ∧
        (p '' movers G o 1).Finite ∧ (∀ x, p x = 1 → x ∈ movers G o 1 ^ (L*r))
  suffices ∃ n : ℕ, ∀ {V : Type u} (G : SimpleGraph V) (o : V), Admissible G →
      ∀ r : ℕ, n+1 ≤ r → IsApproximateSubgroup k (movers G o (2*r)) → good G o r n by
    obtain ⟨n,hn⟩ := this
    exact ⟨n+1,n,Nat.succ_pos n,hn⟩
  by_contra! bad
  choose V G o h r hr hap fail using bad
  let D := fun n => G n ≃g G n
  let A : ∀ n, Set (D n) := fun n => movers (G n) (o n) (2*r n)
  let B : ∀ n, ℕ → Set (D n) := fun n => small (h n) (o n) (2*r n) k
  have rp (n : ℕ) : 0 < 2*r n := by have := hr n; omega
  have rules := fun n => tower_rules (h n) (o n) hk (rp n) (hap n)
  choose M covers using fun t j => tower_cover.{u} hk t j
  obtain ⟨T,hA,hB⟩ := Lovasz.UltraModel.make_tower D A hap B
    (fun n j => (rules n j).1) (fun n j => (rules n j).2.1)
    (fun n j => (rules n j).2.2.1) (fun n j => (rules n j).2.2.2.1)
    (fun n j => (rules n j).2.2.2.2) M
    (fun n t j => covers t j (h n) (o n) _ (rp n) (hap n))
    (U := Filter.hyperfilter ℕ) Filter.hyperfilter_le_cofinite
  obtain ⟨j,q,L,hd⟩ := Lovasz.UltraModel.transfer T (B := B) hA hB
  obtain ⟨n,hn,hdata⟩ := (((eventually_ge_atTop (6*q+L)).filter_mono Nat.hyperfilter_le_atTop).and hd).exists
  letI : TopologicalSpace (V n) := ⊥
  letI := discreteTopology_bot (V n)
  have hnr := hr n
  obtain ⟨Q,inst,p,hp,hf,hker⟩ := ActionTopology.local_quotient (h n) (o n)
    (r := r n) (j := j) (q := q) (L := L) (by omega) (by omega) hk hdata
  apply fail n
  refine ⟨Q,inst,p,hp,hf,?_⟩
  intro x hx
  have hs : 1 ∈ movers (G n) (o n) 1 := by change (G n).edist (o n) (o n) ≤ _; simp
  exact Set.pow_subset_pow_right hs (Nat.mul_le_mul_right _ (by omega : 6*q ≤ n)) (hker x hx)

end OMA.S_mo_514593

namespace OMA.S_mo_514593
open scoped Pointwise
open BGT BGT.Global BGT.LogRank
private theorem prepare {D : Type} [Group D] [DecidableEq D] {A : Set D}
    {k : ℝ} (hfin : A.Finite) (ha : IsApproximateSubgroup k A) :
    ∃ (B X : Finset D), (B : Set D) = A ∧ (1 : D) ∈ B ∧ (∀ x ∈ B, x⁻¹ ∈ B) ∧
      X ⊆ B^3 ∧ (X.card : ℝ) ≤ k ∧ B^2 ⊆ X * B := by
  classical
  obtain ⟨F, hF, h⟩ := ha.sq_covBySMul
  rw [smul_eq_mul] at h
  let X := F.filter (· ∈ A^3)
  have hs : (X : Set D) ⊆ A^3 := fun _ hx => (Finset.mem_filter.mp hx).2
  have hc : A^2 ⊆ (X : Set D)*A := by
    intro y hy
    obtain ⟨x, hx, a, ha', rfl⟩ := h hy
    have hi : a⁻¹ ∈ A := by
      have hh := Set.inv_mem_inv.mpr ha'
      rwa [ha.inv_eq_self] at hh
    have hx' : x ∈ A^3 := by
      rw [pow_succ]
      exact ⟨_, hy, _, hi, mul_inv_cancel_right _ _⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hx'⟩, a, ha', rfl⟩
  refine ⟨hfin.toFinset, X, hfin.coe_toFinset, hfin.mem_toFinset.mpr ha.one_mem, ?_, ?_,
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hF, ?_⟩
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    have hn := Set.inv_mem_inv.mpr hx
    rwa [ha.inv_eq_self] at hn
  · rw [← Finset.coe_subset, Finset.coe_pow, hfin.coe_toFinset]
    exact hs
  rw [← Finset.coe_subset, Finset.coe_pow, Finset.coe_mul, hfin.coe_toFinset]
  exact hc

theorem discrete_structure : DiscreteStructure := by
  classical
  intro k hk
  let b : ℕ := max 2 ⌈k⌉₊
  refine ⟨b^261 + 2^(b^529), by positivity, ?_⟩
  intro D inst A hfin ha
  obtain ⟨B,X,rfl,h1,hi,hx,hk',hc⟩ := prepare hfin ha
  obtain ⟨U,I,hn,_,_,hsub,_,⟨hcls,hcl⟩,_,hcard⟩ :=
    covered_structure k hk D B h1 hi ⟨X,hx,hk',hc⟩
  refine ⟨U, U ⧸ I, inferInstance, QuotientGroup.mk' I, QuotientGroup.mk'_surjective _,
    Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr
      (hcl.trans (Nat.le_add_right _ _)), ?_, ?_⟩
  · intro x hx
    rw [← Finset.coe_pow]
    exact hsub ⟨x, (QuotientGroup.eq_one_iff (N := I) _).mp hx, rfl⟩
  rw [← Finset.coe_image, Set.ncard_coe_finset]
  exact hcard.trans (Nat.le_add_left _ _)

private theorem vanish {Q : Type} [Group Q] [DecidableEq Q] {B : Finset Q} {p : ℝ}
    (h : (total Q).Covered p B) (R : Local.Paths.Regular (total Q) B p)
    {A : Set Q} (fin : A.Finite) (sub : A ⊆ R.inner 1)
    (x : Q) (hx : ∀ n : ℕ, x^n ∈ A) : x ∈ R.inner 0 := by
  classical
  let P : Set Q := Set.range (fun n : ℕ => x^n)
  have hp : P ⊆ A := by rintro _ ⟨n, rfl⟩; exact hx n
  have hx1 : x ∈ P := ⟨1, pow_one _⟩
  obtain ⟨y,hy,hm'⟩ := Set.exists_max_image P R.t (fin.subset hp) ⟨x,hx1⟩
  have hy2 : y*y ∈ P := by
    obtain ⟨n,rfl⟩ := hy
    exact ⟨n+n, pow_add _ _ _⟩
  have hy' := sub (hp hy)
  have h0 := R.nn (R.near h hy')
  have h1 := hy'.2
  have h2 := hm' _ hy2
  have h3 : R.t y ≤ R.t y / 2 + R.t y * R.t y / 2000000 := by
    apply R.sup (by positivity)
    intro i
    have hv := abs_le.mp (R.coord (R.near h (sub (hp hy2))) i)
    have he := abs_le.mp (R.error (z := y*y) (R.four hy') (R.four hy') rfl i)
    rw [abs_le]
    constructor <;> linarith
  exact ⟨(sub (hp hx1)).1,(hm' x hx1).trans (by nlinarith)⟩

theorem kill_subgroups : KillSubgroups := by
  classical
  intro c k hk
  let b := max 2 ⌈k⌉₊
  let p := 64^(2*Fixed.exponent c (b^7) c)
  let t := 2*(start b p c)^2
  let d := Fixed.price c c (1000*t)*(4*t)
  refine ⟨d*4, ?_⟩
  intro Q inst hc A fin ha gen
  obtain ⟨W,X,hw,h1,hi,_,hx,hcov⟩ := prepare fin ha
  have hs : Series ⊤ (Subgroup.upperCentralSeries Q) c := by
    refine ⟨hc, fun _ => le_top, Subgroup.upperCentralSeries_mono Q, ?_, ?_⟩
    · intro i x y _ hy
      exact (inferInstance : (Subgroup.upperCentralSeries Q i).Normal).conj_mem' y hy x
    intro i x y _ hy
    simpa only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc] using
      (Subgroup.upperCentralSeries Q i).inv_mem
        (Subgroup.mem_upperCentralSeries_succ_iff.mp hy x)
  have hb : X.card ≤ b := by
    have hh : X.card ≤ ⌈k⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil k)
    exact hh.trans (le_max_right _ _)
  have init : Region ⊤ (Subgroup.upperCentralSeries Q 0) W (b^7) := by
    refine ⟨h1,hi,?_,fun _ _ => trivial,X,hb.trans (Nat.le_self_pow (by decide) _),
      fun _ _ => trivial,hcov⟩
    simp [h1]
  obtain ⟨B,h,_,hb',R,hin⟩ := hs.fixed_window (p := p) rfl init
  rw [hw] at hin
  have sub : A ⊆ R.inner 1 := hin.trans (R.mono (by linarith [rho_le b]))
  let D := R.quotientData h
  let I := Window.kernel D
  have mem (x : Q) : x ∈ I ↔ x ∈ R.inner 0 := by
    change x ∈ (R.inner_finite h 0).toFinset ↔ _
    exact (R.inner_finite h 0).mem_toFinset
  refine ⟨I,?_,?_,fun x hx => (mem x).mpr (vanish h R fin sub x hx)⟩
  · apply Subgroup.normalizer_eq_top_iff.mp
    apply top_unique
    rw [← gen]
    exact (Subgroup.closure_le _).mpr fun x hx => Window.normalizes D (sub hx)
  intro x hx
  have hh := ((mem x).mp hx).1.1
  rw [Global.power] at hh
  rw [← hw, pow_mul, ← Finset.coe_pow, ← Finset.coe_pow]
  exact Finset.pow_subset_pow_left (n := 4) hb' hh

end OMA.S_mo_514593

namespace OMA.S_mo_514593
universe u v w
theorem graph_structure : StructureBound.{u} :=
  structure_of_open open_bound discrete_structure kill_subgroups

theorem reduce_to_nil (nil : NilEstimate.{0} True) :
    type_of% @OMA.S_mo_514593.main.{u,v,w} :=
  from_structure_and_nil graph_structure graph_structure graph_structure nil

end OMA.S_mo_514593

namespace OMA.S_mo_514593.Weights
open scoped Pointwise
open Finset
variable {d : ℕ} {Q : Type*} [Group Q]

abbrev Letter (d : ℕ) := Fin d × Bool
abbrev Word (d : ℕ) := List (Letter d)

def signed (g : Fin d → Q) (a : Letter d) : Q := if a.2 then g a.1 else (g a.1)⁻¹
def eval (g : Fin d → Q) (w : Word d) : Q := (w.map (signed g)).prod

noncomputable def cost (U : Fin d → ℝ) (w : Word d) : ℝ :=
  (w.map (fun a => (U a.1)⁻¹)).sum

def Valid (e : Fin d → ℕ) (i : ℕ) (w : Word d) : Prop :=
  ∀ a ∈ w, i ≤ a.1.val ∧ 0 < e a.1

def Rules (g : Fin d → Q) (e : Fin d → ℕ) (U : Fin d → ℝ) (c : ℝ) :=
  ∀ a b : Letter d, a.1 < b.1 → 0 < e a.1 → 0 < e b.1 →
    ∃ w : Word d, Valid e (a.1.val+1) w ∧
      eval g w = (signed g a)⁻¹ * signed g b * signed g a ∧
      cost U w ≤ (U b.1)⁻¹ * (1 + c * (U a.1)⁻¹)

variable {e : Fin d → ℕ} {g : Fin d → Q} {U : Fin d → ℝ} {c : ℝ}

theorem append_cost (U : Fin d → ℝ) (v w : Word d) :
    cost U (v ++ w) = cost U v + cost U w := by simp [cost]
theorem append_eval (g : Fin d → Q) (v w : Word d) :
    eval g (v ++ w) = eval g v * eval g w := by simp [eval]
theorem append_valid {v w : Word d} {i : ℕ} (hv : Valid e i v) (hw : Valid e i w) :
    Valid e i (v ++ w) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hv a) (hw a)

theorem cost_nn (hu : ∀ i, 1 ≤ U i) (v : Word d) : 0 ≤ cost U v := by
  induction v with
  | nil => simp [cost]
  | cons a v ih =>
    change 0 ≤ (U a.1)⁻¹ + cost U v
    exact add_nonneg (inv_nonneg.mpr (zero_le_one.trans (hu _))) ih

theorem pass (rules : Rules g e U c) {a : Letter d} (ha : 0 < e a.1)
    {v : Word d} (hv : Valid e (a.1.val+1) v) :
    ∃ w : Word d, Valid e (a.1.val+1) w ∧
      eval g v * signed g a = signed g a * eval g w ∧
      cost U w ≤ cost U v * (1+c*(U a.1)⁻¹) := by
  induction v with
  | nil => exact ⟨[],hv,by simp [eval],by simp [cost]⟩
  | cons b v ih =>
    obtain ⟨hlt,hb⟩ := hv b (by simp)
    obtain ⟨x,hx,ex,cx⟩ := rules a b hlt ha hb
    obtain ⟨w,hw,ew,cw⟩ := ih (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    refine ⟨x++w,append_valid hx hw,?_,?_⟩
    · change signed g b * eval g v * _ = _
      rw [append_eval,ex,mul_assoc,ew]
      group
    rw [append_cost]
    change _ ≤ ((U b.1)⁻¹ + cost U v) * _
    rw [add_mul]
    exact add_le_add cx cw

/-- 把第 i 个生成元的所有出现移到字的最左端。 -/
theorem collect (hu : ∀ i, 1 ≤ U i) (hc : 0 ≤ c) (rules : Rules g e U c)
    (i : Fin d) (v : Word d) (hv : Valid e i.val v) :
    ∃ (n : ℤ) (w : Word d), Valid e (i.val+1) w ∧ eval g v = (g i)^n * eval g w ∧
      |(n:ℝ)| ≤ U i * cost U v ∧ cost U w ≤ cost U v * Real.exp (c * cost U v) := by
  induction v using List.reverseRecOn with
  | nil =>
    exact ⟨0,[],fun _ h => by simp at h,by simp [eval],by simp [cost],by simp [cost]⟩
  | append_singleton v a ih =>
    obtain ⟨n,w,hw,he,hn,hc'⟩ := ih (fun b hb => hv b (List.mem_append_left _ hb))
    obtain ⟨le,ha⟩ := hv a (by simp)
    have hx := cost_nn hu v
    have hy := zero_lt_one.trans_le (hu a.1)
    have hy' := inv_pos.mpr hy
    have ct : cost U (v ++ [a]) = cost U v + (U a.1)⁻¹ := by
      rw [append_cost]; simp [cost]
    have ev : eval g (v ++ [a]) = eval g v * signed g a := by
      rw [append_eval]; simp [eval]
    have et : 1 ≤ Real.exp (c*(cost U v + (U a.1)⁻¹)) :=
      Real.one_le_exp (by positivity)
    by_cases eq : a.1 = i
    · subst i
      let k : ℤ := if a.2 then 1 else -1
      have ek : signed g a = g a.1 ^ k := by simp [signed,k]
      have ak : |(k:ℝ)| = 1 := by unfold k; split <;> norm_num
      obtain ⟨u,hu',eu,cu⟩ := pass rules ha hw
      refine ⟨n+k,u,hu',?_,?_,?_⟩
      · rw [ev,he,mul_assoc,eu,ek,zpow_add,mul_assoc]
      · rw [Int.cast_add,ct,mul_add,mul_inv_cancel₀ hy.ne']
        exact (abs_add_le _ _).trans (add_le_add hn ak.le)
      rw [ct,mul_add c,Real.exp_add,← mul_assoc]
      apply cu.trans
      have hh : 1+c*(U a.1)⁻¹ ≤ Real.exp (c*(U a.1)⁻¹) := by
        rw [add_comm]; exact Real.add_one_le_exp _
      exact mul_le_mul (hc'.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hy'.le) (Real.exp_pos _).le)) hh (by positivity) (by positivity)
    have lt : i.val < a.1.val := lt_of_le_of_ne le (fun h => eq (Fin.ext h.symm))
    refine ⟨n,w++[a],append_valid hw (by
      intro b hb; rw [List.mem_singleton] at hb; subst b; exact ⟨lt,ha⟩),?_,?_,?_⟩
    · rw [ev,he,append_eval,mul_assoc]; simp [eval]
    · rw [ct]
      exact hn.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy'.le)
        (zero_le_one.trans (hu _)))
    rw [append_cost,ct,add_mul]
    have hsmall : cost U [a] = (U a.1)⁻¹ := by simp [cost]
    rw [hsmall]
    refine add_le_add (hc'.trans ?_) (le_mul_of_one_le_right hy'.le et)
    gcongr
    exact le_add_of_nonneg_right hy'.le

noncomputable def cap (c b : ℝ) : ℕ → ℝ
  | 0 => b
  | n+1 => cap c b n * Real.exp (c * cap c b n)

lemma cap_pos {b : ℝ} (hb : 0 < b) (c : ℝ) (n : ℕ) : 0 < cap c b n := by
  induction n with
  | zero => exact hb
  | succ n ih => rw [cap]; positivity

lemma cap_mono {b : ℝ} (hb : 0 < b) (hc : 0 ≤ c) : Monotone (cap c b) := by
  apply monotone_nat_of_le_succ
  intro n
  have hp := cap_pos hb c n
  rw [cap]
  exact le_mul_of_one_le_right hp.le (Real.one_le_exp (by positivity))

end OMA.S_mo_514593.Weights

namespace OMA.S_mo_514593.Weights
open Finset
open scoped Pointwise
variable {d : ℕ} {Q : Type*} [Group Q] {e : Fin d → ℕ}
    {g : Fin d → Q} {U : Fin d → ℝ} {c b : ℝ}

private lemma integers (x : ℝ) (hx : 0 ≤ x) :
    ∃ F : Finset ℤ, (F.card : ℝ) ≤ 2*x+1 ∧ ∀ z : ℤ, |(z:ℝ)| ≤ x → z ∈ F := by
  let n := ⌊x⌋
  have hn : 0 ≤ n := Int.floor_nonneg.mpr hx
  refine ⟨Icc (-n) n,?_,?_⟩
  · have h1 : ((Icc (-n) n).card : ℤ) = n+1-(-n) := Int.card_Icc_of_le _ _ (by omega)
    have h2 : ((Icc (-n) n).card : ℝ) = (n:ℝ)+1-(-n) := by exact_mod_cast h1
    linarith [show (n:ℝ) ≤ x from Int.floor_le x]
  intro z hz
  have hm : |z| ≤ n := Int.le_floor.mpr (by simpa using hz)
  exact Finset.mem_Icc.mpr (abs_le.mp hm)

theorem count (hu : ∀ i, 1 ≤ U i) (hc : 0 ≤ c) (hb : 0 < b)
    (rules : Rules g e U c) {D : ℕ} (hd : d ≤ D) :
    ∃ F : Finset Q, (F.card : ℝ) ≤ (2 * cap c b D + 1)^d * (∏ i, U i) ∧
      ∀ w : Word d, Valid e 0 w → cost U w ≤ b → eval g w ∈ F := by
  classical
  let L := cap c b D
  have hL : 0 < L := cap_pos hb c D
  let I (j : ℕ) := Finset.univ.filter (fun i : Fin d => j ≤ i.val)
  have aux (j : ℕ) (hj : j ≤ d) :
      ∃ F : Finset Q, (F.card : ℝ) ≤ ∏ i ∈ I j, ((2*L+1) * U i) ∧
        ∀ w : Word d, Valid e j w → cost U w ≤ cap c b j → eval g w ∈ F := by
    induction hj using Nat.decreasingInduction with
    | self =>
      refine ⟨{1},?_,?_⟩
      · have he : I d = ∅ := by ext i; simp [I]
        simp [he]
      intro w hv _
      cases w with
      | nil => simp [eval]
      | cons a w => exact (a.1.isLt.not_ge (hv a (by simp)).1).elim
    | of_succ j hj ih =>
      let i : Fin d := ⟨j,hj⟩
      obtain ⟨F,hF,hf⟩ := ih
      have hi := zero_lt_one.trans_le (hu i)
      obtain ⟨Z,hZ,hz⟩ := integers (U i * L) (by positivity)
      let E := Z.image (fun n => (g i)^n)
      refine ⟨E * F,?_,?_⟩
      · have eq : I j = insert i (I (j+1)) := by
          ext a
          simp only [I,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
          change j ≤ a.val ↔ a.val = j ∨ j+1 ≤ a.val
          omega
        have he : (E.card:ℝ) ≤ (2*L+1)*U i := by
          apply (Nat.cast_le.mpr Finset.card_image_le).trans
          linarith [hu i]
        rw [eq,prod_insert (by simp [I,i])]
        apply (Nat.cast_le.mpr Finset.card_mul_le).trans
        rw [Nat.cast_mul]
        exact mul_le_mul he hF (Nat.cast_nonneg _) (by positivity)
      intro w hw hl
      obtain ⟨n,v,hv,he,hn,hc'⟩ := collect hu hc rules i w hw
      have hnj : |(n : ℝ)| ≤ U i*L :=
        hn.trans (mul_le_mul_of_nonneg_left (hl.trans (cap_mono hb hc (hj.le.trans hd))) hi.le)
      have hcv : cost U v ≤ cap c b (j+1) := by
        rw [cap]
        apply hc'.trans
        have := cost_nn hu w
        have := cap_pos hb c j
        gcongr
      rw [he]
      exact Finset.mul_mem_mul (Finset.mem_image_of_mem _ (hz n hnj)) (hf _ hv hcv)
  obtain ⟨F,hF,hf⟩ := aux 0 (Nat.zero_le _)
  refine ⟨F,?_,hf⟩
  simpa [I,prod_mul_distrib,L] using hF

end OMA.S_mo_514593.Weights

namespace OMA.S_mo_514593.Weights
open Finset
open scoped Pointwise
variable {d D : ℕ} {Q : Type*} [Group Q] {g : Fin d → Q}
    {N : Fin d → ℝ} {C r : ℝ}

def occ (w : Word d) (i : Fin d) := (w.filter (fun a => a.1 == i)).length

def Tri (g : Fin d → Q) (N : Fin d → ℝ) (C : ℝ) :=
  ∀ a b : Letter d, a.1 < b.1 → ∃ w : Word d,
    (∀ i, (occ w i : ℝ) ≤ if b.1 < i then C*N i / (N a.1*N b.1) else 0) ∧
    eval g w * signed g b = (signed g a)⁻¹ * signed g b * signed g a

def Short (g : Fin d → Q) (N : Fin d → ℝ) (C r : ℝ) (T : Set Q) :=
  ∀ t ∈ T, ∃ w : Word d, (∀ i, (occ w i : ℝ) ≤ C * N i / r) ∧ eval g w = t

private lemma occ_pos {w : Word d} {a : Letter d} (h : a ∈ w) :
    (1:ℝ) ≤ occ w a.1 := by
  have m : a ∈ w.filter (fun b => b.1 == a.1) := List.mem_filter.mpr ⟨h,by simp⟩
  exact_mod_cast (show 1 ≤ occ w a.1 from List.length_pos_of_mem m)

private lemma cost_sum (U : Fin d → ℝ) (w : Word d) :
    cost U w = ∑ i, (occ w i : ℝ) * (U i)⁻¹ := by
  induction w with
  | nil => simp [cost,occ]
  | cons a w ih =>
    change (U a.1)⁻¹ + cost U w = _
    have add (i : Fin d) : (occ (a::w) i : ℝ) * (U i)⁻¹ =
        (if a.1 = i then (U i)⁻¹ else 0) + (occ w i : ℝ) * (U i)⁻¹ := by
      by_cases he : a.1 = i
      · simp [occ,List.filter_cons,he,add_mul,add_comm]
      simp [occ,List.filter_cons,he]
    rw [ih,Finset.sum_congr rfl (fun i _ => add i),sum_add_distrib]
    simp

private lemma cost_le (U : Fin d → ℝ) (hu : ∀ i, 1 ≤ U i)
    (w : Word d) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ a ∈ w, (occ w a.1 : ℝ) ≤ t * U a.1) :
    cost U w ≤ d * t := by
  rw [cost_sum,show (d:ℝ)*t = ∑ _ : Fin d,t by simp]
  apply Finset.sum_le_sum
  intro i _
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (zero_lt_one.trans_le (hu _))).mpr
  by_cases he : ∃ a ∈ w, a.1 = i
  · obtain ⟨a,ha,rfl⟩ := he
    exact h a ha
  have empty : w.filter (fun a => a.1 == i) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨hm,hh⟩ := List.mem_filter.mp ha
    exact he ⟨a,hm,by simpa using hh⟩
  simpa only [occ,empty,List.length_nil,Nat.cast_zero] using
    mul_nonneg ht (zero_le_one.trans (hu i))

/-- 各坐标取能容纳的最大整数权，截断于 2^i。 -/
theorem weights (hN : ∀ i, 1 ≤ N i) (hC : 1 ≤ C) (hr : 0 < r) (hd : d ≤ D) :
    ∃ e : Fin d → ℕ, (∑ i, e i) ≤ D*2^D ∧
      r^(∑ i, e i) ≤ (C^2)^(D*2^D) * ∏ i, N i ∧
      (∀ i, r ≤ C*N i → 0 < e i) ∧
      ∀ i j k, i < j → j < k → 0 < e i → 0 < e j →
        N i * N j ≤ C * N k → e i + e j ≤ e k := by
  classical
  let B := r / C^2
  let P := fun (i : Fin d) (n : ℕ) => B^n * C ≤ N i
  let e := fun i : Fin d => Nat.findGreatest (P i) (2^i.val)
  have hC' := zero_lt_one.trans_le hC
  have hB : 0 < B := by unfold B; positivity
  have ev (i : Fin d) : e i ≤ 2^i.val := Nat.findGreatest_le _
  have spec (i : Fin d) (hi : 0 < e i) : B^e i*C ≤ N i :=
    (Nat.findGreatest_eq_iff (P := P i) (k := 2^i.val) (m := e i)).mp rfl |>.2.1 hi.ne'
  have es : (∑ i, e i) ≤ D*2^D := by
    calc
      _ ≤ ∑ _i : Fin d, 2^D := Finset.sum_le_sum fun i _ =>
        (ev _).trans (Nat.pow_le_pow_right (by decide) (i.isLt.le.trans hd))
      _ = d*2^D := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hd
  refine ⟨e,es,?_,?_,?_⟩
  · have he (i : Fin d) : B^e i ≤ N i := by
      by_cases hi : e i = 0
      · rw [hi,pow_zero]; exact hN i
      exact (le_mul_of_one_le_right (by positivity) hC).trans (spec _ (Nat.pos_of_ne_zero hi))
    have hp : B^(∑ i, e i) ≤ ∏ i, N i := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => he i)
    unfold B at hp
    rw [div_pow,div_le_iff₀ (by positivity),mul_comm] at hp
    apply hp.trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ hC) es)
      (Finset.prod_nonneg fun i _ => zero_le_one.trans (hN i))
  · intro i hi
    apply Nat.le_findGreatest (Nat.one_le_pow _ _ (by decide))
    change B^1*C ≤ N i
    rw [pow_one]
    unfold B
    field_simp
    linarith
  intro i j k hij hjk hi hj h
  have hstep : e i + e j ≤ 2^k.val := by
    have lt : j.val+1 ≤ k.val := hjk
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) lt)
    rw [pow_succ,mul_two]
    exact Nat.add_le_add ((ev i).trans (Nat.pow_le_pow_right (by decide) hij.le)) (ev j)
  apply Nat.le_findGreatest hstep
  change B^(e i+e j) * C ≤ N k
  rw [pow_add]
  apply le_of_mul_le_mul_left _ hC'
  have hi' := spec i hi
  have hj' := spec j hj
  have := (mul_le_mul hi' hj' (by positivity) (zero_le_one.trans (hN _))).trans h
  linarith

end OMA.S_mo_514593.Weights

namespace OMA.S_mo_514593.Weights
open Finset
open scoped Pointwise
variable {d D : ℕ} {Q : Type*} [Group Q] {g : Fin d → Q}
    {N : Fin d → ℝ} {C r : ℝ} {T : Set Q}

noncomputable def loss (D : ℕ) (C : ℝ) :=
  (2*cap ((D+1 : ℝ)*C) ((D+1 : ℝ)*C) D + 1)^D

theorem sharp_count (hd : d ≤ D) (hN : ∀ i, 1 ≤ N i) (hC : 1 ≤ C) (hr : 0 < r)
    (tri : Tri g N C) (tiny : Short g N C r T) :
    ∃ l : ℕ, l ≤ D*2^D ∧ r^l ≤ (C^2)^(D*2^D) * ∏ i, N i ∧
      ∀ m : ℕ, r ≤ m → ∃ F : Finset Q, (T^m) ⊆ (F : Set Q) ∧
        (F.card : ℝ) ≤ loss D C * ((m:ℝ)/r)^l * ∏ i, N i := by
  classical
  obtain ⟨e,es,er,init,step⟩ := weights hN hC hr hd
  refine ⟨_,es,er,?_⟩
  intro m hm
  let ratio := (m:ℝ)/r
  have hm' := hr.trans_le hm
  have hratio : 1 ≤ ratio := (one_le_div hr).mpr hm
  let U := fun i => N i * ratio^e i
  let b := ((D:ℝ)+1)*C
  have hC' := zero_lt_one.trans_le hC
  have hb : 0 < b := by unfold b; positivity
  have hd' : (d:ℝ) * C ≤ b :=
    mul_le_mul_of_nonneg_right (by linarith [show (d:ℝ) ≤ D by exact_mod_cast hd]) hC'.le
  have hu (i) : 1 ≤ U i := one_le_mul_of_one_le_of_one_le (hN i) (one_le_pow₀ hratio)
  have hu' (i) := zero_lt_one.trans_le (hu i)
  have hn (i) := zero_lt_one.trans_le (hN i)
  have rules : Rules g e U b := by
    intro a z lt ha hz
    obtain ⟨w,fit,ev⟩ := tri a z lt
    have ord (i : Fin d) (hi : (1:ℝ) ≤ occ w i) :
        z.1 < i ∧ e a.1 + e z.1 ≤ e i ∧ (occ w i:ℝ)*(N a.1*N z.1) ≤ C*N i := by
      have hh := fit i
      split at hh
      next h =>
        have hno := (le_div_iff₀ (mul_pos (hn _) (hn _))).mp hh
        exact ⟨h,step _ _ _ lt h ha hz
          ((le_mul_of_one_le_left (mul_pos (hn _) (hn _)).le hi).trans hno),hno⟩
      next => linarith
    refine ⟨w++[z],append_valid ?_ ?_,?_,?_⟩
    · intro x hx
      obtain ⟨lt',ge,_⟩ := ord _ (occ_pos hx)
      exact ⟨lt.trans lt', (Nat.add_pos_left ha _).trans_le ge⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      subst x
      exact ⟨lt,hz⟩
    · rw [append_eval]; simpa [eval] using ev
    have hh := cost_le U hu w (C / (U a.1*U z.1))
      (div_nonneg hC'.le (mul_pos (hu' _) (hu' _)).le) (by
        intro x hx
        obtain ⟨_,ge,hw⟩ := ord _ (occ_pos hx)
        rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (hu' _) (hu' _))]
        unfold U
        calc
          _ = (occ w x.1:ℝ)*(N a.1*N z.1)*ratio^(e a.1+e z.1) := by rw [pow_add];ring
          _ ≤ C*N x.1 * ratio^e x.1 := mul_le_mul hw (pow_le_pow_right₀ hratio ge)
            (pow_nonneg (zero_le_one.trans hratio) _) (mul_pos hC' (hn _)).le
          _ = _ := by ring)
    rw [append_cost,show cost U [z] = (U z.1)⁻¹ by simp [cost]]
    have ca := hu' a.1
    have cz := hu' z.1
    apply (add_le_add_left hh _).trans
    rw [← mul_div_assoc]
    apply le_trans (add_le_add_left (div_le_div_of_nonneg_right hd' (mul_pos ca cz).le) _)
    exact le_of_eq (by field_simp;ring)
  have single (x : Q) (hx : x ∈ T) :
      ∃ w, Valid e 0 w ∧ eval g w = x ∧ cost U w ≤ b/m := by
    obtain ⟨w,fit,rfl⟩ := tiny x hx
    have live (z : Letter d) (hz : z ∈ w) : 0 < e z.1 := by
      apply init
      simpa using (le_div_iff₀ hr).mp ((occ_pos hz).trans (fit z.1))
    refine ⟨w,fun z hz => ⟨Nat.zero_le _,live z hz⟩,rfl,?_⟩
    have hc := cost_le U hu w (C/m) (by positivity) (by
      intro z hz
      apply (fit z.1).trans
      have le : ratio ≤ ratio^e z.1 := by
        simpa using pow_le_pow_right₀ hratio (show 1 ≤ e z.1 from live z hz)
      calc
        _ = C / m * (N z.1 * ratio) := by unfold ratio; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le (hn _).le) (by positivity))
    rw [← mul_div_assoc] at hc
    exact hc.trans (div_le_div_of_nonneg_right hd' hm'.le)
  have many (n : ℕ) : ∀ x ∈ T^n, ∃ w, Valid e 0 w ∧ eval g w = x ∧
      cost U w ≤ n * (b / m) := by
    induction n with
    | zero =>
      simp only [pow_zero,Set.mem_one]
      rintro _ rfl
      exact ⟨[],fun _ h => by simp at h,by simp [eval],by simp [cost]⟩
    | succ n ih =>
      rw [pow_succ]
      rintro _ ⟨x,hx,y,hy,rfl⟩
      obtain ⟨v,hv,rfl,cv⟩ := ih x hx
      obtain ⟨w,hw,rfl,cw⟩ := single y hy
      refine ⟨v++w,append_valid hv hw,append_eval ..,?_⟩
      rw [append_cost,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add cv cw
  obtain ⟨F,hF,hf⟩ := count hu hb.le hb rules hd
  refine ⟨F,?_,?_⟩
  · intro x hx
    obtain ⟨w,hw,rfl,cw⟩ := many m x hx
    exact hf w hw (cw.trans_eq (by field_simp))
  apply hF.trans
  unfold U
  rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  have hcap := cap_pos hb b D
  calc
    _ ≤ (2*cap b b D+1)^D * ((∏ i, N i)*ratio^(∑ i,e i)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hd)
        (mul_nonneg (prod_nonneg fun i _ => (hn i).le) (pow_nonneg (zero_le_one.trans hratio) _))
    _ = _ := by change _ = (2*cap b b D+1)^D * ratio^(∑ i,e i) * _; ring
end OMA.S_mo_514593.Weights

namespace OMA.S_mo_514593
open scoped Pointwise
open Weights

def Frame (Q : Type) [Group Q] (T A : Set Q) (r D M : ℕ) (C : ℝ) :=
  ∃ (Z : Type) (_ : Group Z) (p : Q →* Z), Function.Surjective p ∧
    (∀ x, p x = 1 → x ∈ A^M) ∧
    ∃ (d : ℕ) (_ : d ≤ D) (g : Fin d → Z) (N : Fin d → ℝ),
      (∀ i, 1 ≤ N i) ∧ (∏ i, N i) ≤ (p '' (A^M)).ncard ∧
        Tri g N C ∧ Short g N C r (p '' T)

def Frames : Prop :=
  ∀ (c : ℕ) (k : ℝ), 1 ≤ k → ∃ (D M R : ℕ) (C : ℝ), 1 ≤ C ∧
    ∀ (Q : Type) [Group Q], Subgroup.upperCentralSeries Q c = ⊤ →
    ∀ (T : Set Q), 1 ∈ T → ∀ r : ℕ, 1 ≤ r → R ≤ r →
      (T^(4*r)).Finite → IsApproximateSubgroup k (T^(4*r)) →
      Subgroup.closure (T^(4*r)) = ⊤ → Frame Q T (T^(4*r)) r D M C

end OMA.S_mo_514593

namespace OMA.S_mo_514593
open scoped Pointwise
open Weights BGT BGT.Global BGT.LogRank BGT.Local BGT.Local.Chart BGT.Local.Paths

private theorem bridge_word {Q Z : Type} [Group Q] {D : (total Q).QuotientData Z}
    [hn : (Global.Window.kernel D).Normal] {d : ℕ} (u : Fin d → Z)
    (lift : Z → Q) (mem : ∀ i, lift i ∈ D.W) (right : ∀ i, D.π (lift i) = i)
    (w : Weights.Word d) {x : Q} (hx : x ∈ D.W)
    (hw : D.quotient.Product (w.map (D.quotient.readLetter u)) (D.π x)) :
    let p := QuotientGroup.mk' (Global.Window.kernel D)
    Weights.eval (fun i => p (lift (u i))) w = p x := by
  let I := Global.Window.kernel D
  let p := QuotientGroup.mk' I
  let f := p.comp (⊤ : Subgroup Q).subtype
  have sub : I ≤ ⊤ := le_top
  have kill : I.subgroupOf ⊤ ≤ f.ker := by
    intro y hy
    exact (QuotientGroup.eq_one_iff (N := I) y.val).mpr hy
  have rep (i : Fin d) : Global.Window.Represents D f (u i) (p (lift (u i))) :=
    ⟨⟨_,trivial⟩,mem _,right _,rfl⟩
  exact Global.Window.same D f sub kill (Global.Window.word D f sub kill rep w hw)
    ⟨⟨x,trivial⟩,hx,rfl,rfl⟩

private theorem bridge_tri {Q Z : Type} [Group Q] {D : (total Q).QuotientData Z}
    [hn : (Global.Window.kernel D).Normal] {d : ℕ} {u : Fin d → Z}
    (lift : Z → Q) (mem : ∀ i, lift i ∈ D.W) (right : ∀ i, D.π (lift i) = i)
    {N : Fin d → ℝ} {C C' : ℝ} (hN : ∀ i, 1 ≤ N i) (hc : C ≤ C')
    (tri : D.quotient.Triangular u N C) :
    let p := QuotientGroup.mk' (Global.Window.kernel D)
    Tri (fun i => p (lift (u i))) N C' := by
  intro p a b lt
  obtain ⟨Y,box,z,hz,prod⟩ := tri a.1 b.1 lt a.2 (!b.2)
  obtain ⟨w,fit,hw⟩ := (box.2 _).mp hz
  rw [← right z] at prod hw
  have eq := (bridge_word (D := D) u lift mem right w (mem z) hw).trans
    (bridge_word (D := D) u lift mem right _ (mem z) prod).symm
  refine ⟨w,?_,?_⟩
  · intro i
    apply (fit i).trans
    dsimp only
    by_cases he : b.1 < i
    · simp only [if_pos he]
      have pos (j) := zero_lt_one.trans_le (hN j)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pos _).le)
        (mul_pos (pos _) (pos _)).le
    simp only [if_neg he,le_refl]
  rw [eq]
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  cases s <;> cases t <;>
    simp [Local.bracket,Local.reverseSigns,Weights.signed,Weights.eval,p,mul_assoc]

private theorem lift_volume {Q : Type} [Group Q] [DecidableEq Q] {B : Finset Q} {K : Local.Budget}
    {R : Paths.Regular (total Q) B K} (h : (total Q).Covered K B)
    [hn : (Global.Window.kernel (R.quotientData h)).Normal]
    {d : ℕ} {u : Fin d → R.Class} {N : Fin d → ℝ}
    (hv : Local.volume N ≤ ((R.chart h).progression u N).card)
    (hN : ∀ i, 1 ≤ N i) {A : Set Q} (hA : A.Finite) (sub : (↑(B^4) : Set Q) ⊆ A) :
    (∏ i, N i) ≤ ((QuotientGroup.mk' (Global.Window.kernel (R.quotientData h))) '' A).ncard := by
  classical
  let D := R.quotientData h
  let I := Global.Window.kernel D
  let p := QuotientGroup.mk' I
  let W := (R.chart h).progression u N
  let v : R.Class → Q ⧸ I := fun z => p (R.rep z)
  have inj : Function.Injective v := by
    intro x y hxy
    have he : p (R.rep x * (R.rep y)⁻¹) = 1 := by
      rw [map_mul,map_inv,mul_inv_eq_one]
      exact hxy
    have hm : R.rep x * (R.rep y)⁻¹ ∈ I := (QuotientGroup.eq_one_iff _).mp he
    have hh := (D.fibers (R.rep x) (R.rep_mem _) (R.rep y) (R.rep_mem _)).mpr
      ⟨_,hm,rfl⟩
    change R.pi h (R.rep x) = R.pi h (R.rep y) at hh
    rwa [R.pi_rep h,R.pi_rep h] at hh
  have ha : (↑(W.image v) : Set (Q ⧸ I)) ⊆ p '' A := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    have ht := (R.rep_mem x).1.1
    rw [Global.power] at ht
    exact ⟨_,sub ht,rfl⟩
  have hc := Set.ncard_le_ncard ha (hA.image p)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ inj] at hc
  apply le_trans _ (Nat.cast_le.mpr (hv.trans hc))
  rw [volume_eq, Nat.cast_prod]
  apply Finset.prod_le_prod (fun i _ => zero_le_one.trans (hN i))
  intro i _
  push_cast
  linarith [rounded_side (hN i)]

set_option maxHeartbeats 1200000 in
private theorem bridge_short {Q : Type} [Group Q] [DecidableEq Q] {B : Finset Q} {K : Local.Budget}
    {R : Paths.Regular (total Q) B K} (h : (total Q).Covered K B)
    [hn : (Global.Window.kernel (R.quotientData h)).Normal]
    {d D r : ℕ} {u : Fin d → R.Class} {m : Fin d → ℝ} {S : ℕ → R.Class → Prop}
    {δ C : ℝ} (tower : Tower δ (R.chart h) u m S) (budget : Chart.Budget d D δ)
    (hc : 20*growth D/δ ≤ C) (hr : 1 ≤ r) (hr' : C ≤ r)
    {T : Set Q} (ht : 1 ∈ T) (sub : T^(4*r) ⊆ R.inner 1) :
    let p := QuotientGroup.mk' (Global.Window.kernel (R.quotientData h))
    Short (fun i => p (R.rep (u i))) (sides δ m) C r (p '' T) := by
  intro p
  rintro _ ⟨x,hx,rfl⟩
  have power (i : ℕ) (hi : i ≤ r) : x^i ∈ R.inner 1 :=
    sub (Set.pow_subset_pow_right ht (show i ≤ 4*r by omega) (Set.pow_mem_pow hx))
  have run : Paths.Run (total Q) (R.inner 1) x r := by
    intro i _ hi
    exact ⟨_,power i hi,by simpa using Global.product (List.replicate i x)⟩
  have win : x ∈ R.inner 1 := by simpa using power 1 hr
  have bd := (R.sharpen h zero_le_one (by norm_num) hr run).2
  have dist : (R.chart h).d (R.pi h x) ≤ 20/(r:ℝ) := by
    change R.size _ ≤ _
    rw [R.size_pi h win]
    exact (mul_le_mul_of_nonneg_left bd (by norm_num : (0:ℝ) ≤ 10)).trans_eq (by ring)
  have pos : 0 < (r:ℝ) := by exact_mod_cast hr
  have le : growth d * (R.chart h).d (R.pi h x) ≤ C*δ/r := by
    calc
      _ ≤ growth D * (20/(r:ℝ)) :=
        mul_le_mul (growth_mono budget.rank) dist ((R.chart h).nn _) (growth_pos _).le
      _ = 20 * growth D / r := by ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ budget.pos).mp hc) pos.le
  have small := le.trans ((div_le_iff₀ pos).mpr
    (show C*δ ≤ δ*r by rw [mul_comm δ]; exact mul_le_mul_of_nonneg_right hr' budget.pos.le))
  obtain ⟨n,cost,_,eq⟩ := tower.expand 0 (R.pi h x)
    (tower.tiny (budget.small.trans (by norm_num)) _ small) (small.trans budget.small)
  have fit : Local.Fits (fun i => C*sides δ m i/r) (Local.ordered n) := by
    apply Local.ordered_fits.mpr
    intro i
    have he := (expCost_entry tower.pos n i).trans (cost.trans le)
    exact ((le_div_iff₀ (tower.pos i)).mpr he).trans_eq (by unfold sides; ring)
  have prod := tower.realization (cost.trans (small.trans budget.small))
  rw [eq] at prod
  exact ⟨Local.ordered n,fit,
    bridge_word (D := R.quotientData h) u R.rep R.rep_mem (R.pi_rep h) _ win prod⟩

set_option maxHeartbeats 2000000 in
theorem frames : Frames := by
  classical
  intro c k hk
  let b := max 2 ⌈k⌉₊
  let p := 64^(2*Fixed.exponent c (b^7) c)
  let t := 2*(start b p c)^2
  let a := Fixed.price c c (1000*t)*(4*t)
  let K : Local.Budget := (p:ℝ)
  let P := packingCount K
  let E := Nat.clog 2 P
  let D := 2*E
  let δ := linearRadius D
  let C := max (normalC D) (20*growth D/δ)
  have hp : 2 ≤ p := by
    exact (by decide : 2 ≤ 64^1).trans
      (Nat.pow_le_pow_right (by decide) (by have := Series.exponent_pos c (b^7) c; omega))
  have hK : 1 ≤ K.base := by
    change (1:ℝ) ≤ p
    exact_mod_cast (show 1 ≤ p by omega)
  refine ⟨D,a*4,⌈C⌉₊,C,(normalC_one D).trans (le_max_left _ _),?_⟩
  intro Q inst hc T ht r hr hr' fin ha gen
  let A := T^(4*r)
  obtain ⟨W,X,hw,h1,hi,_,hx,hcov⟩ := prepare fin ha
  have hs : Series ⊤ (Subgroup.upperCentralSeries Q) c := by
    refine ⟨hc, fun _ => le_top, Subgroup.upperCentralSeries_mono Q, ?_, ?_⟩
    · intro i x y _ hy
      exact (inferInstance : (Subgroup.upperCentralSeries Q i).Normal).conj_mem' y hy x
    intro i x y _ hy
    simpa only [commutatorElement_def, mul_inv_rev, _root_.inv_inv, mul_assoc] using
      (Subgroup.upperCentralSeries Q i).inv_mem
        (Subgroup.mem_upperCentralSeries_succ_iff.mp hy x)
  have hb : X.card ≤ b := by
    have hh : X.card ≤ ⌈k⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil k)
    exact hh.trans (le_max_right _ _)
  have init : Region ⊤ (Subgroup.upperCentralSeries Q 0) W (b^7) := by
    refine ⟨h1,hi,?_,fun _ _ => trivial,X,hb.trans (Nat.le_self_pow (by decide) _),
      fun _ _ => trivial,hcov⟩
    simp [h1]
  obtain ⟨B,h,_,hb',R,hin⟩ := hs.fixed_window (p := p) rfl init
  rw [hw] at hin
  have sub : A ⊆ R.inner 1 := hin.trans (R.mono (by linarith [rho_le b]))
  let data := R.quotientData h
  let I := Global.Window.kernel data
  have mem (x : Q) : x ∈ I ↔ x ∈ R.inner 0 := by
    change x ∈ (R.inner_finite h 0).toFinset ↔ _
    exact (R.inner_finite h 0).mem_toFinset
  haveI hn : I.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_unique
    rw [← gen]
    exact (Subgroup.closure_le _).mpr fun x hx => Global.Window.normalizes data (sub hx)
  let π := QuotientGroup.mk' I
  have inc : (↑(B^4) : Set Q) ⊆ A^(a*4) := by
    unfold A
    rw [← hw, pow_mul, ← Finset.coe_pow, ← Finset.coe_pow]
    exact Finset.pow_subset_pow_left (n := 4) hb'
  have fa : (A^(a*4)).Finite := by
    unfold A
    rw [← hw, ← Finset.coe_pow]
    exact Finset.finite_toSet _
  have hpP : P ≤ 2^E := Nat.le_pow_clog (by decide) _
  have half := R.packing h hK
  obtain ⟨d,hd,u,m,S,tower⟩ := Tower.construct_linear hpP ((R.chart h).dyadic_clog half)
  have budget := radius_budget hd (linearRadius_pos _) le_rfl
  refine ⟨Q ⧸ I,inferInstance,π,QuotientGroup.mk'_surjective _,?_,d,hd,
    fun i => π (R.rep (u i)),sides δ m,tower.side_one,?_,?_,?_⟩
  · intro x hx
    have hh := ((mem x).mp ((QuotientGroup.eq_one_iff (N := I) _).mp hx)).1.1
    rw [Global.power] at hh
    exact inc hh
  · exact lift_volume (R := R) h (u := u) (tower.volume_lower budget) tower.side_one fa inc
  · exact bridge_tri (D := data) (u := u) R.rep R.rep_mem (R.pi_rep h)
      tower.side_one (le_max_left _ _) (tower.triangular budget)
  exact bridge_short (R := R) h tower budget (le_max_right _ _) hr
    ((Nat.le_ceil C).trans (Nat.cast_le.mpr hr')) ht sub

end OMA.S_mo_514593

namespace OMA.S_mo_514593
open scoped Pointwise
open Weights

private lemma approx_power_card {Q : Type} [Group Q] {k : ℝ} {A : Set Q}
    (fin : A.Finite) (ha : IsApproximateSubgroup k A) (m : ℕ) :
    ((A^m).ncard : ℝ) ≤ k^(m-1) * A.ncard := by
  classical
  rw [← fin.coe_toFinset] at ha ⊢
  rw [← Finset.coe_pow, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact ha.card_pow_le

private lemma approx_power_cover {Q : Type} [Group Q] {k : ℝ} {A : Set Q}
    (ha : IsApproximateSubgroup k A) (m : ℕ) :
    CovBySMul Q (k^(2+m-1)) (A^(2+m)) A := by
  classical
  obtain ⟨F,hf,hcov⟩ := ha.sq_covBySMul
  rw [smul_eq_mul] at hcov
  refine ⟨F^(2+m-1),?_,?_⟩
  · have hl : 0 ≤ k := zero_le_one.trans ha.one_le
    exact (Nat.cast_le.mpr Finset.card_pow_le).trans (by rw [Nat.cast_pow]; gcongr)
  rw [smul_eq_mul, Finset.coe_pow]
  exact Set.pow_subset_pow_mul_of_sq_subset_mul hcov (by omega)

private lemma lift_ruzsa {Q Z : Type} [Group Q] [Group Z] {p : Q →* Z}
    (onto : Function.Surjective p) {A U : Set Q} {M : ℕ} (ker : ∀ x, p x = 1 → x ∈ A^M)
    {k K : ℝ} (ha : IsApproximateSubgroup k A) (fa : A.Finite) (fu : U.Finite)
    (h : (((p '' U)*(p '' A)).ncard : ℝ) ≤ K * (p '' A).ncard) :
    CovBySMul Q K U (A^(2+M)) := by
  classical
  have hb := ha.image p
  obtain ⟨F,_,hc,hcov,fin⟩ :=
    Set.ruzsa_covering_mul (fu.image p) (fa.image p) hb.nonempty h
  rw [div_eq_mul_inv,hb.inv_eq_self,← sq,← Set.image_pow] at hcov
  choose s hs using onto
  refine ⟨fin.toFinset.image s,?_,?_⟩
  · apply (Nat.cast_le.mpr Finset.card_image_le).trans
    rw [← Set.ncard_coe_finset,fin.coe_toFinset]
    exact hc
  rw [smul_eq_mul, pow_add]
  intro x hx
  obtain ⟨z,hz,_,⟨y,hy,rfl⟩,he⟩ := hcov (Set.mem_image_of_mem p hx)
  change z * p y = p x at he
  have hker : (s z*y)⁻¹*x ∈ A^M := ker _ (by rw [map_mul,map_inv,map_mul,hs,he,inv_mul_cancel])
  exact ⟨s z,Finset.mem_image_of_mem s (fin.mem_toFinset.mpr hz),_,
    Set.mul_mem_mul hy hker,by group⟩

set_option maxHeartbeats 1000000 in
theorem nil_of_frames (frame : Frames) : NilEstimate.{0} True := by
  classical
  intro c k hk
  obtain ⟨D,M,R,C,hC,chart⟩ := frame c k hk
  let E := D*2^D
  let b := Weights.loss D C * 5^E * k^(M-1)
  have hk' := zero_lt_one.trans_le hk
  have hC' := zero_lt_one.trans_le hC
  have hl : 0 < Weights.loss D C := by
    unfold Weights.loss
    have := cap_pos (show 0 < ((D:ℝ)+1)*C by positivity) (((D:ℝ)+1)*C) D
    positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨R, max ((C^2)^E * k^(M-1)) (b * k^(2+M-1)), by positivity, ?_⟩
  intro Q inst hc T ft ht _ r hr hr' ha gen
  let A := T^(4*r)
  have ft' (j : ℕ) : (T^j).Finite := by
    rw [← ft.coe_toFinset, ← Finset.coe_pow]
    exact Finset.finite_toSet _
  have fa : A.Finite := ft' _
  obtain ⟨Z,instZ,p,onto,ker,d,hd,g,N,hN,hv,tri,tiny⟩ := chart Q hc T ht r hr hr' fa ha gen
  have hrp : 0 < (r:ℝ) := by exact_mod_cast hr
  obtain ⟨e,he,hsmall,hbig⟩ := sharp_count hd hN hC hrp tri tiny
  rw [Set.image_pow] at hv
  have hv' : ∏ i, N i ≤ k^(M-1) * (p '' A).ncard :=
    hv.trans (approx_power_card (fa.image p) (ha.image p) M)
  refine ⟨e,?_,?_⟩
  · intro _
    calc
      _ ≤ (C^2)^E * (k^(M-1) * (p '' A).ncard) :=
        hsmall.trans (mul_le_mul_of_nonneg_left hv' (by positivity))
      _ = (C^2)^E * k^(M-1) * (p '' A).ncard := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul (le_max_left _ _) (Nat.cast_le.mpr (Set.ncard_image_le fa))
        (by positivity) (by positivity)
  intro m hm
  have hcov : CovBySMul Q (b*((m:ℝ)/r)^e) (T^m) (A^(2+M)) := by
    apply lift_ruzsa onto ker ha fa (ft' m)
    obtain ⟨F,hF,hsize⟩ := hbig (m+4*r) (by exact_mod_cast (show r ≤ m+4*r by omega))
    rw [Set.image_pow, Set.image_pow, ← pow_add]
    have hs : (((p '' T)^(m+4*r)).ncard : ℝ) ≤ F.card := by
      exact Nat.cast_le.mpr ((Set.ncard_le_ncard hF (Finset.finite_toSet _)).trans_eq
        (Set.ncard_coe_finset _))
    have hratio : ((↑(m+4*r) : ℝ)/r)^e ≤ (5:ℝ)^E * ((m:ℝ)/r)^e := by
      calc
        _ ≤ (5*((m:ℝ)/r))^e := by
          apply pow_le_pow_left₀ (by positivity)
          rw [← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ hrp.le
          push_cast
          linarith [show (r:ℝ) ≤ m by exact_mod_cast hm]
        _ = 5^e*((m:ℝ)/r)^e := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) (by positivity)
    rw [show (p '' T)^(4*r) = p '' A by unfold A; rw [Set.image_pow]]
    apply (hs.trans hsize).trans
    calc
      _ ≤ Weights.loss D C * (5^E*((m:ℝ)/r)^e) * (k^(M-1) * (p '' A).ncard) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio hl.le) hv'
          (Finset.prod_nonneg fun i _ => zero_le_one.trans (hN i)) (by positivity)
      _ = _ := by unfold b; ring
  apply (hcov.trans (approx_power_cover ha M)).mono
  rw [mul_right_comm b]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end OMA.S_mo_514593

theorem OMA.solution : type_of% @OMA.S_mo_514593.main :=
  OMA.S_mo_514593.reduce_to_nil (OMA.S_mo_514593.nil_of_frames OMA.S_mo_514593.frames)
