import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1

/-!
# Three threes in the marked tight problem

The children are the bounded box, the triangular family, the case
with one maximum at most five, and a sparse case with both maxima
at least six. The fourth child also includes the boundary with
three threes opposite a marked four and own mark four or five.

At three threes on each side, charge a tetrahedron. A marked four
leaves one. Against a residual three this calls for two successive
pendant removals in opposite directions. This uses the leaf rule of
gp11 adapted from gp1's mixed triangle argument and the ancestor's
insertion and symmetry theorems (xa1, #400782, gp4 and gp11).
-/

namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue

def H1 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    3 ≤ x → 3 ≤ y → (∀ a ∈ I, 3 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    (∃ i ∈ x ::ₘ I, i ≠ 4) → (∃ j ∈ y ::ₘ J, j ≠ 4) →
    (∀ i ∈ x ::ₘ I, i ≤ 5) → (∀ j ∈ y ::ₘ J, j ≤ 5) → P x y I J

def H2 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    3 ≤ x → (∀ i ∈ I, 3 ≤ i) → (∀ j ∈ J, j = 3) →
    x + I.sum = 2*(I.card + J.card + 2) → 3 + J.sum = x + I.sum → P x 3 I J

def H3 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    3 ≤ x → 3 ≤ y → (∀ a ∈ I, 3 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    (∀ i ∈ x ::ₘ I, i ≤ 5) → (∃ i ∈ x ::ₘ I, i ≠ 4) → (∃ i ∈ x ::ₘ I, i ≠ 3) →
    (∃ j ∈ y ::ₘ J, 6 ≤ j) → P x y I J

def H4 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    3 ≤ x → 3 ≤ y → (∀ a ∈ I, 3 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    (∃ i ∈ x ::ₘ I, 6 ≤ i) → (∃ j ∈ y ::ₘ J, 6 ≤ j) →
    ((x ::ₘ I).count 3 ≤ 2 ∨ ((x ::ₘ I).count 3 = 3 ∧ (x = 4 ∨ x = 5) ∧ y = 4)) → P x y I J

section
variable (wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ)
  (hw : ∀ {V : Type} [DecidableEq V] (a : Bool → V) i, wt a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
variable (W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop)
  (hW : ∀ {V F : Type} [DecidableEq V] [DecidableEq F] (L : List ((Bool → V) × (Bool → F))) C,
    W L C ↔ (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l))
variable (O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop)
  (hO : ∀ {V F : Type} (L : List ((Bool → V) × (Bool → F))), O L ↔
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a)
variable (P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hP : ∀ x y I J, P x y I J ↔ ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L)
variable (T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hT : ∀ a b x y A B, T a b x y A B ↔ ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tipX : T 1 2 1 0 (0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 0
    [1000] [10, 0]
    [10, 0] [10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tipY : T 2 1 0 1 (0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 0 1
    [10] [1, 0]
    [1, 0] [1, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

section
variable {k n x y : ℕ} {I J : Multiset ℕ}
include hw hW hO hP hT in
theorem withLeaf
    (ih : ∀ (x y : ℕ) (I J : Multiset ℕ), I.card + J.card < n →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, k ≤ a) → (∀ b ∈ J, k ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum → P x y I J) (lt : I.card + J.card < n)
    (hi : ∀ a ∈ I, k ≤ a) (hj : ∀ b ∈ J, k ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2))
    (sy : y + J.sum = x + I.sum)
    (pay : (2 ≤ x ∧ 2 ≤ y) ∨ (x = 1 ∧ 4 ≤ y ∧ ∃ a ∈ I, 3 ≤ a) ∨
           (y = 1 ∧ 4 ≤ x ∧ ∃ b ∈ J, 3 ≤ b)) :
    P x y I J := by
  rcases pay with ⟨hx,hy⟩ | ⟨rfl,hy,a,ha,h⟩ | ⟨rfl,hx,b,hb,h⟩
  · exact ih _ _ _ _ lt hx hy hi hj sx sy
  · obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ha
    simp only [Multiset.card_cons,Multiset.sum_cons] at lt sx sy
    have base := ih (a-1) (y-2) K J (by omega) (by omega) (by omega)
      (fun i hi' => hi i (Multiset.mem_cons_of_mem hi')) hj (by omega) (by omega)
    have h' := glue @wt @hw @W @hW @O @hO P hP T hT (tipX @wt @hw @W @hW T hT) base
    simpa [Nat.sub_add_cancel (show 1 ≤ a by omega),Nat.sub_add_cancel (show 2 ≤ y by omega)] using h'
  · obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hb
    simp only [Multiset.card_cons,Multiset.sum_cons] at lt sx sy
    have base := ih (x-2) (b-1) I K (by omega) (by omega) (by omega)
      hi (fun i hj' => hj i (Multiset.mem_cons_of_mem hj')) (by omega) (by omega)
    have h' := glue @wt @hw @W @hW @O @hO P hP T hT (tipY @wt @hw @W @hW T hT) base
    simpa [Nat.sub_add_cancel (show 1 ≤ b by omega),Nat.sub_add_cancel (show 2 ≤ x by omega)] using h'
include hw hW hO hP hT in
theorem residual
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < n →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) (lt : I.card + J.card < n)
    (hi : ∀ a ∈ I, 3 ≤ a) (hj : ∀ b ∈ J, 3 ≤ b)
    (sx : 1 + I.sum = 2*(I.card+J.card+2)) (sy : y+J.sum=1+I.sum)
    (hy : 3 ≤ y) (high : ∃ a ∈ I, 6 ≤ a) : P 1 y I J := by
  obtain ⟨a,ha,la⟩ := high
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ha
  simp only [Multiset.card_cons,Multiset.sum_cons] at lt sx sy
  have k : ∀ i ∈ K, 1 ≤ i :=
    fun i h => Nat.le_trans (by decide) (hi i (Multiset.mem_cons_of_mem h))
  have j : ∀ i ∈ J, 1 ≤ i := fun i h => Nat.le_trans (by decide) (hj i h)
  have pay : (2 ≤ a-1 ∧ 2 ≤ y-2) ∨ (a-1=1 ∧ 4 ≤ y-2 ∧ ∃ i ∈ K, 3 ≤ i) ∨
      (y-2=1 ∧ 4 ≤ a-1 ∧ ∃ b ∈ J, 3 ≤ b) := by
    by_cases h : y = 3
    · have nz : J ≠ 0 := by
        intro e
        rw [e,Multiset.sum_zero] at sy
        omega
      obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero nz
      exact Or.inr (Or.inr ⟨by omega,by omega,b,hb,hj b hb⟩)
    · exact Or.inl ⟨by omega,by omega⟩
  have base := withLeaf @wt @hw @W @hW @O @hO P hP T hT ih (by omega) k j (by omega) (by omega) pay
  have h' := glue @wt @hw @W @hW @O @hO P hP T hT (tipX @wt @hw @W @hW T hT) base
  simpa [Nat.sub_add_cancel (show 1 ≤ a by omega),Nat.sub_add_cancel (show 2 ≤ y by omega)] using h'
end

theorem pull3 {I : Multiset ℕ} {n : ℕ}
    (h : n ≤ I.count 3) (hi : ∀ i ∈ I, 3 ≤ i)
    (l : ∃ i ∈ I, 6 ≤ i) :
    ∃ K, Multiset.replicate n 3 + K = I ∧ (∀ i ∈ K, 3 ≤ i) ∧ (∃ i ∈ K, 6 ≤ i) := by
  have le := Multiset.le_count_iff_replicate_le.mp h
  obtain ⟨a,ha,h⟩ := l
  refine ⟨_,add_tsub_cancel_of_le le,fun i hi' => hi i (Multiset.mem_of_le tsub_le_self hi'),a,?_,h⟩
  apply Multiset.count_pos.mp
  rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem (s:=Multiset.replicate n 3) (a:=a)
    (by intro hmem; have := Multiset.eq_of_mem_replicate hmem; omega)]
  simpa using Multiset.count_pos.mpr ha

include hw hW hO hP hT in
theorem markedFour {y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hy : 3 ≤ y) (hi : ∀ i ∈ I, 3 ≤ i) (hj : ∀ j ∈ J, 3 ≤ j)
    (sx : 4+I.sum=2*(I.card+J.card+2)) (sy : y+J.sum=4+I.sum)
    (lx : ∃ a ∈ 4 ::ₘ I, 6 ≤ a) (ly : ∃ b ∈ y ::ₘ J, 6 ≤ b)
    (ci : 3 ≤ (4 ::ₘ I).count 3) (cj : 3 ≤ (y ::ₘ J).count 3)
    (rem : y=4 ∨ y=5 → 4 ≤ (y ::ₘ J).count 3) : P 4 y I J := by
  simp at ci
  by_cases b : y=4 ∨ y=5
  · exact goodFour @wt @hw @W @hW @O @hO P hP T hT ih (fun i h => Nat.le_trans (by decide) (hi i h))
      (fun j h => Nat.le_trans (by decide) (hj j h)) sx sy lx (by omega)
      ⟨fun z h => (Multiset.mem_cons.mp h).elim (fun e => e.symm ▸ hy) (hj z),ly,rem b⟩
  obtain ⟨a,ha,la⟩ := lx
  obtain ⟨K,rfl,hK,e⟩ := pull3 ci hi ⟨a,(Multiset.mem_cons.mp ha).resolve_left (by omega),la⟩
  rw [Multiset.count_cons] at cj
  by_cases h : y=3
  · subst y
    obtain ⟨z,hz,lz⟩ := ly
    obtain ⟨L,rfl,hL,k,hk,lk⟩ := pull3 (n:=2) (by simp at cj; omega) hj
      ⟨z,(Multiset.mem_cons.mp hz).resolve_left (by omega),lz⟩
    obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hk
    simp at sx sy
    have base := residual @wt @hw @W @hW @O @hO P hP T hT (y:=k-3) ih (by simp; omega) hK
      (show ∀ i ∈ R, 3 ≤ i from fun i h => hL i (Multiset.mem_cons_of_mem h))
      (by omega) (by omega) (by omega) e
    have a := glue @wt @hw @W @hW @O @hO P hP T hT (tetraBA @wt @hw @W @hW T hT) base
    simpa [Nat.sub_add_cancel (show 3 ≤ k by omega),Multiset.replicate_succ] using a
  · have h3 : 3 ≤ J.count 3 := by split at cj <;> omega
    have le := Multiset.le_count_iff_replicate_le.mp h3
    obtain ⟨L,rfl⟩ := exists_add_of_le le
    simp at sx sy
    have base := residual @wt @hw @W @hW @O @hO P hP T hT (y:=y-3) ih (by simp; omega) hK
      (show ∀ i ∈ L, 3 ≤ i from fun i h => hj i (Multiset.mem_add.mpr (Or.inr h)))
      (by omega) (by omega) (by omega) e
    have a := glue @wt @hw @W @hW @O @hO P hP T hT (tetraBB @wt @hw @W @hW T hT) base
    simpa [Nat.sub_add_cancel hy,Multiset.replicate_succ] using a

include hw hW hO hP hT in
theorem assemble (box : ∀ x y (I J : Multiset ℕ),
    3 ≤ x → 3 ≤ y → (∀ a ∈ I, 3 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    (∃ i ∈ x ::ₘ I, i ≠ 4) → (∃ j ∈ y ::ₘ J, j ≠ 4) →
    (∀ i ∈ x ::ₘ I, i ≤ 5) → (∀ j ∈ y ::ₘ J, j ≤ 5) → P x y I J) (tri : ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    3 ≤ x → (∀ i ∈ I, 3 ≤ i) → (∀ j ∈ J, j = 3) →
    x + I.sum = 2*(I.card + J.card + 2) → 3 + J.sum = x + I.sum → P x 3 I J) (mix : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    3 ≤ x → 3 ≤ y → (∀ a ∈ I, 3 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    (∀ i ∈ x ::ₘ I, i ≤ 5) → (∃ i ∈ x ::ₘ I, i ≠ 4) → (∃ i ∈ x ::ₘ I, i ≠ 3) →
    (∃ j ∈ y ::ₘ J, 6 ≤ j) → P x y I J) (sparse : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    3 ≤ x → 3 ≤ y → (∀ a ∈ I, 3 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    (∃ i ∈ x ::ₘ I, 6 ≤ i) → (∃ j ∈ y ::ₘ J, 6 ≤ j) →
    ((x ::ₘ I).count 3 ≤ 2 ∨ ((x ::ₘ I).count 3 = 3 ∧ (x = 4 ∨ x = 5) ∧ y = 4)) → P x y I J)
    (x y : ℕ) (I J : Multiset ℕ) (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hi : ∀ i ∈ I, 3 ≤ i) (hj : ∀ j ∈ J, 3 ≤ j)
    (sx : x+I.sum=2*(I.card+J.card+2)) (sy : y+J.sum=x+I.sum)
    (nx : ∃ i ∈ x ::ₘ I, i ≠ 4) (ny : ∃ j ∈ y ::ₘ J, j ≠ 4) : P x y I J := by
  have dual := OMA.R_arxiv_2008_00573_R4_H2_R1.flipP @wt @W @hW @O @hO P hP y x J I
  have rev : ∀ u v (K L : Multiset ℕ), K.card + L.card < J.card + I.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L := by rwa [add_comm J.card]
  have s : y + J.sum = 2*(J.card+I.card+2) := by omega
  by_cases a : ∀ i ∈ x ::ₘ I, i=3
  · obtain rfl := a x (Multiset.mem_cons_self _ _)
    exact dual (tri y J I rev hy hj (fun i h => a i (Multiset.mem_cons_of_mem h)) s sy.symm)
  by_cases b : ∀ j ∈ y ::ₘ J, j=3
  · obtain rfl := b y (Multiset.mem_cons_self _ _)
    exact tri x I J ih hx hi (fun j h => b j (Multiset.mem_cons_of_mem h)) sx sy
  push Not at a b
  by_cases lx : ∀ i ∈ x ::ₘ I, i≤5
  · by_cases ly : ∀ j ∈ y ::ₘ J, j≤5
    · exact box x y I J hx hy hi hj sx sy nx ny lx ly
    push Not at ly
    exact mix x y I J ih hx hy hi hj sx sy lx nx a ly
  push Not at lx
  by_cases ly : ∀ j ∈ y ::ₘ J, j≤5
  · exact dual (mix y x J I rev hy hx hj hi s sy.symm ly ny b lx)
  push Not at ly
  by_cases ci : (x ::ₘ I).count 3 ≤ 2
  · exact sparse x y I J ih hx hy hi hj sx sy lx ly (Or.inl ci)
  by_cases cj : (y ::ₘ J).count 3 ≤ 2
  · exact dual (sparse y x J I rev hy hx hj hi s sy.symm ly lx (Or.inl cj))
  by_cases d : x=4
  · subst x
    by_cases u : (y ::ₘ J).count 3 = 3 ∧ (y=4 ∨ y=5)
    · exact dual (sparse y 4 J I rev hy hx hj hi s sy.symm ly lx (Or.inr ⟨u.1,u.2,rfl⟩))
    exact markedFour @wt @hw @W @hW @O @hO P hP T hT ih hy hi hj sx sy lx ly (by omega) (by omega) (by omega)
  by_cases e : y=4
  · subst y
    by_cases u : (x ::ₘ I).count 3 = 3 ∧ (x=4 ∨ x=5)
    · exact sparse x 4 I J ih hx hy hi hj sx sy lx ly (Or.inr ⟨u.1,u.2,rfl⟩)
    exact dual (markedFour @wt @hw @W @hW @O @hO P hP T hT rev hx hj hi s sy.symm ly lx (by omega) (by omega) (by omega))
  rw [Multiset.count_cons] at ci cj
  have k : ∀ i ∈ I, 1 ≤ i := fun i h => Nat.le_trans (by decide) (hi i h)
  have l : ∀ j ∈ J, 1 ≤ j := fun j h => Nat.le_trans (by decide) (hj j h)
  have dx : (x=3 ∧ 2 ≤ I.count 3) ∨ (5 ≤ x ∧ 3 ≤ I.count 3) := by split at ci <;> omega
  have dy : (y=3 ∧ 2 ≤ J.count 3) ∨ (5 ≤ y ∧ 3 ≤ J.count 3) := by split at cj <;> omega
  by_cases r : x = 3
  · subst x
    have u := fresh3 (a:=3) (n:=2) lx (Or.inl rfl) (by decide) (by omega)
    by_cases s : y = 3
    · subst y
      have v := fresh3 (a:=3) (n:=2) ly (Or.inl rfl) (by decide) (by omega)
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih k l sx sy (tetraAA @wt @hw @W @hW T hT) u v (by decide)
    · have v := join3 (x:=y) (a:=3) (n:=3) (I:=J) (by omega) (by omega)
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih k l sx sy (tetraAB @wt @hw @W @hW T hT) u v (by decide)
  · have u := join3 (x:=x) (a:=3) (n:=3) (I:=I) (by omega) (by omega)
    by_cases s : y = 3
    · subst y
      have v := fresh3 (a:=3) (n:=2) ly (Or.inl rfl) (by decide) (by omega)
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih k l sx sy (tetraBA @wt @hw @W @hW T hT) u v (by decide)
    · have v := join3 (x:=y) (a:=3) (n:=3) (I:=J) (by omega) (by omega)
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih k l sx sy (tetraBB @wt @hw @W @hW T hT) u v (by decide)

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.H2 := by
  intro box tri mix sparse x y I J ih hx hy hi hj sx sy nx ny _
  let wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {V} [_] => fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
  let W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)
  let O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop := fun {_ _} L =>
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  let P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun x y I J =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L
  let T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun a b x y A B =>
    ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C
  exact assemble @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) box tri mix sparse x y I J ih hx hy hi hj sx sy nx ny

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1
