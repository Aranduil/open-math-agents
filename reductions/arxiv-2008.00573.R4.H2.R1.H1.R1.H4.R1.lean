import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1

/-!
# The degree-one and simultaneous degree-two steps

For two non-leaf lists with a two on each side, use a parallel pair
when both lists reach four and neither mark is three. Otherwise split
at maximum six. For a leaf use a pendant at the marks, a path with
the two as its middle vertex or a loop with an interior pendant.
This leaves the simultaneous leaf case with ordered marks and the
one-sided leaf case with a short list of possible marks.

The marked predicate and gluing construction follow xa1 (#400782).
This uses the extended insertion and reader by gp4 and gp11.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1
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
  ∀ y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    3 + I.sum = 2*(I.card + J.card + 2) → y + J.sum = 3 + I.sum →
    2 ∈ I → 2 ∈ y ::ₘ J → (∃ a ∈ I, 7 ≤ a) → (∃ b ∈ y ::ₘ J, 7 ≤ b) → P 3 y I J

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
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    2 ∈ x ::ₘ I → 2 ∈ y ::ₘ J → (∀ b ∈ y ::ₘ J, b ≤ 6) →
    (x = 3 ∨ y = 3 ∨ (∀ a ∈ x ::ₘ I, a ≤ 3) ∨ (∀ b ∈ y ::ₘ J, b ≤ 3)) → P x y I J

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
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    1 ∈ I → 1 ∈ J → x ≤ y → ((x = 2 ∧ y ≤ 5) ∨ (x = 3 ∧ y = 3)) → P x y I J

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
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    1 ∈ I → (y = 2 ∨ (y = 3 ∧ x ≤ 4) ∨ (x = 2 ∧ y ≤ 5)) → P x y I J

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
theorem pairAA : T 2 2 2 2 (0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 1
    [101, 101] [11, 10, 1, 0]
    [11, 10, 1, 0] [11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem pairAB : T 2 2 2 0 (0) (2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 1
    [101, 101] [11, 10, 1, 0]
    [11, 10, 1, 0] [11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem pairBA : T 2 2 0 2 (2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 1
    [101, 101] [11, 10, 1, 0]
    [11, 10, 1, 0] [11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem pairBB : T 2 2 0 0 (2 ::ₘ 0) (2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 1
    [101, 101] [11, 10, 1, 0]
    [11, 10, 1, 0] [11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem pendant : T 1 2 0 0 (1 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 0
    [1000] [10, 0]
    [10, 0] [10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem twoPath : T 1 4 2 0 (1 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 0
    [100, 200] [20, 10, 0]
    [20, 10, 0] [20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem circle : T 3 1 0 3 (1 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 1
    [1101, 1000] [11, 10, 0]
    [11, 10, 0] [11, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem upperSum {I : Multiset ℕ} (h : ∀ i ∈ I, i ≤ 2) :
    I.sum ≤ 2*I.card := by
  induction I using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have e := h a (Multiset.mem_cons_self _ _)
    have f := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    rw [Multiset.sum_cons,Multiset.card_cons]
    omega

theorem spare {x : ℕ} {I : Multiset ℕ}
    (h : x ≤ 3) (l : 2*I.card + 4 ≤ x + I.sum) : ∃ i ∈ I, 3 ≤ i := by
  by_contra hn
  have := upperSum (I:=I) (fun i hi => by
    by_contra k
    exact hn ⟨i,hi,by omega⟩)
  omega

include hw hW hO hP hT in
theorem leafStep {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (one : 1 ∈ I)
    (easy : (3 ≤ x ∧ 4 ≤ y) ∨ (x = 2 ∧ 6 ≤ y) ∨ (5 ≤ x ∧ y = 3)) :
    P x y I J := by
  rcases easy with ⟨u,v⟩|⟨rfl,v⟩|⟨u,rfl⟩
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (pendant @wt @hw @W @hW T hT)
      (by simpa using And.intro one (show 1+2 ≤ x by omega))
      (by simpa using (show 2+2 ≤ y by omega)) (by decide)
  · have e := spare (x:=2) (I:=I) (by decide) (by omega)
    obtain ⟨z,hz,h⟩ := e
    have f : z ∈ I - (1 ::ₘ 0) := by
      apply Multiset.count_pos.mp
      rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem (s:=1 ::ₘ 0)
        (a:=z) (by simp; omega)]
      simpa using Multiset.count_pos.mpr hz
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (twoPath @wt @hw @W @hW T hT)
      ⟨by simpa using one,by rw [if_neg (by decide)];exact ⟨rfl,z,f,h⟩⟩
      (by simpa using (show 4+2 ≤ y by omega)) (by decide)
  · have e := spare (x:=3) (I:=J) (by decide) (by omega)
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (circle @wt @hw @W @hW T hT)
      (by simpa using And.intro one (show 3+2 ≤ x by omega))
      (by simpa using e) (by decide)

theorem needTwo {I : Multiset ℕ} (h : ∃ z ∈ 2 ::ₘ I, 4 ≤ z) :
    (0 : Multiset ℕ) ≤ I ∧
      (if (2:ℕ) = 0 then 2+2 ≤ 2 else 2=2 ∧ ∃ z ∈ I-0, 2+2 ≤ z) := by
  obtain ⟨z,hz,p⟩ := h
  have e := (Multiset.mem_cons.mp hz).resolve_left (by omega)
  exact ⟨by simp,by simp; exact ⟨z,e,p⟩⟩

theorem payTwo {x : ℕ} {I : Multiset ℕ} (h : 4 ≤ x) (c : 2 ∈ x ::ₘ I) :
    (2 ::ₘ 0 : Multiset ℕ) ≤ I ∧
      (if (0:ℕ) = 0 then 2+2 ≤ x else x=0 ∧ ∃ z ∈ I-(2 ::ₘ 0), 2+2 ≤ z) := by
  have e := (Multiset.mem_cons.mp c).resolve_left (by omega)
  simpa using And.intro e h

include hw hW hO hP hT in
theorem parallel {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (cx : 2 ∈ x ::ₘ I) (cy : 2 ∈ y ::ₘ J)
    (dx : x ≠ 3) (dy : y ≠ 3) (mx : ∃ a ∈ x ::ₘ I, 4 ≤ a) (my : ∃ b ∈ y ::ₘ J, 4 ≤ b) :
    P x y I J := by
  rcases show x=2 ∨ x≥4 by omega with rfl|u <;>
    rcases show y=2 ∨ y≥4 by omega with rfl|v
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (pairAA @wt @hw @W @hW T hT) (needTwo mx) (needTwo my) (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (pairAB @wt @hw @W @hW T hT) (needTwo mx) (payTwo v cy) (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (pairBA @wt @hw @W @hW T hT) (payTwo u cx) (needTwo my) (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (pairBB @wt @hw @W @hW T hT) (payTwo u cx) (payTwo v cy) (by decide)

include hw hW hO hP hT in
theorem assemble (flip : ∀ x y I J, P x y I J → P y x J I)
    (c1 : ∀ y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    3 + I.sum = 2*(I.card + J.card + 2) → y + J.sum = 3 + I.sum →
    2 ∈ I → 2 ∈ y ::ₘ J → (∃ a ∈ I, 7 ≤ a) → (∃ b ∈ y ::ₘ J, 7 ≤ b) → P 3 y I J)
    (c2 : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    2 ∈ x ::ₘ I → 2 ∈ y ::ₘ J → (∀ b ∈ y ::ₘ J, b ≤ 6) →
    (x = 3 ∨ y = 3 ∨ (∀ a ∈ x ::ₘ I, a ≤ 3) ∨ (∀ b ∈ y ::ₘ J, b ≤ 3)) → P x y I J)
    (c3 : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    1 ∈ I → 1 ∈ J → x ≤ y → ((x = 2 ∧ y ≤ 5) ∨ (x = 3 ∧ y = 3)) → P x y I J)
    (c4 : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    1 ∈ I → (y = 2 ∨ (y = 3 ∧ x ≤ 4) ∨ (x = 2 ∧ y ≤ 5)) → P x y I J)
    {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (h : 1 ∈ I ∨ (2 ∈ x ::ₘ I ∧ 2 ∈ y ::ₘ J)) : P x y I J := by

  by_cases a : 1 ∈ I
  · by_cases b : 1 ∈ J
    · by_cases le : x ≤ y
      · by_cases t : (x = 2 ∧ y ≤ 5) ∨ (x = 3 ∧ y = 3)
        · exact c3 x y I J ih hx hy hi hj sx sy a b le t
        exact leafStep @wt @hw @W @hW @O @hO P hP T hT ih hx hy hi hj sx sy a (by omega)
      by_cases t : (y = 2 ∧ x ≤ 5) ∨ (y = 3 ∧ x = 3)
      · exact flip _ _ _ _ (c3 y x J I (by rwa [add_comm]) hy hx hj hi (by omega) sy.symm b a (by omega) t)
      exact flip _ _ _ _ (leafStep @wt @hw @W @hW @O @hO P hP T hT (I:=J) (J:=I)
        (by rwa [add_comm]) hy hx hj hi (by omega) sy.symm b (by omega))
    by_cases t : y = 2 ∨ (y = 3 ∧ x ≤ 4) ∨ (x = 2 ∧ y ≤ 5)
    · have j2 (j) (e : j ∈ J) : 2 ≤ j := by
        have := hj j e
        have : j ≠ 1 := by rintro rfl; contradiction
        omega
      exact c4 x y I J ih hx hy hi j2 sx sy a t
    exact leafStep @wt @hw @W @hW @O @hO P hP T hT ih hx hy hi hj sx sy a (by omega)
  obtain ⟨cx,cy⟩ := h.resolve_left a
  by_cases b : 1 ∈ J
  · have i2 (i) (e : i ∈ I) : 2 ≤ i := by
      have := hi i e
      have : i ≠ 1 := by rintro rfl; contradiction
      omega
    by_cases t : x = 2 ∨ (x = 3 ∧ y ≤ 4) ∨ (y = 2 ∧ x ≤ 5)
    · exact flip _ _ _ _ (c4 y x J I (by rwa [add_comm]) hy hx hj i2 (by omega) sy.symm b t)
    exact flip _ _ _ _ (leafStep @wt @hw @W @hW @O @hO P hP T hT (I:=J) (J:=I)
      (by rwa [add_comm]) hy hx hj hi (by omega) sy.symm b (by omega))
  have i2 (i) (e : i ∈ I) : 2 ≤ i := by
    have := hi i e
    have : i ≠ 1 := by rintro rfl; contradiction
    omega
  have j2 (j) (e : j ∈ J) : 2 ≤ j := by
    have := hj j e
    have : j ≠ 1 := by rintro rfl; contradiction
    omega
  by_cases t : x = 3 ∨ y = 3 ∨ (∀ i ∈ x ::ₘ I, i ≤ 3) ∨ (∀ j ∈ y ::ₘ J, j ≤ 3)
  case neg =>
    push Not at t
    exact parallel @wt @hw @W @hW @O @hO P hP T hT ih hx hy hi hj sx sy cx cy t.1 t.2.1 t.2.2.1 t.2.2.2
  by_cases d : ∀ j ∈ y ::ₘ J, j ≤ 6
  · exact c2 x y I J ih hx hy i2 j2 sx sy cx cy d t
  by_cases e : ∀ i ∈ x ::ₘ I, i ≤ 6
  · exact flip _ _ _ _ (c2 y x J I (by rwa [add_comm]) hy hx j2 i2 (by omega) sy.symm cy cx e (by tauto))
  push Not at d e
  have f : x = 3 ∨ y = 3 := by
    rcases t with h|h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨i,m,l⟩ := e
      have := h i m
      omega
    · obtain ⟨j,m,l⟩ := d
      have := h j m
      omega
  rcases f with rfl|rfl
  · obtain ⟨i,m,l⟩ := e
    exact c1 y I J ih hy i2 j2 sx sy (by simpa using cx) cy
      ⟨i,(Multiset.mem_cons.mp m).resolve_left (by omega),l⟩ d
  · obtain ⟨j,m,l⟩ := d
    exact flip _ _ _ _ (c1 x J I (by rwa [add_comm]) hx j2 i2 (by omega) sy.symm
      (by simpa using cy) cx ⟨j,(Multiset.mem_cons.mp m).resolve_left (by omega),l⟩ e)

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.H4 := by
  intro c1 c2 c3 c4 x y I J ih hx hy hi hj sx sy h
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
    P (by intros; rfl) T (by intros; rfl)
    (OMA.R_arxiv_2008_00573_R4_H2_R1.flipP @wt @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl))
    c1 c2 c3 c4 ih hx hy hi hj sx sy h

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1
