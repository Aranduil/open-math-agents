import OMAReductions.R_oeis_a389335_R2


-- Credit: @kent234535 (Lean adaptations and reductions), vinnor (three-color cycle Ramsey proof, MIT).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6068a52703e29e4c991a26eb397333ab9baff6c1/reductions/Erdos556.erdos_556.R3.H4.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/554e2e4ae21fe49950c1f609d69e888a0b1facff/reductions/Erdos556.erdos_556.R3.H4.R1.H3.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/64344b5b3d65a5c82c1d9ba8a565d53c8eb2ee64/proofs/Erdos556.erdos_556.R3.H4.R1.H3.R1.H1.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/64344b5b3d65a5c82c1d9ba8a565d53c8eb2ee64/proofs/Erdos556.erdos_556.R3.H4.R1.H3.R1.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/64344b5b3d65a5c82c1d9ba8a565d53c8eb2ee64/proofs/Erdos556.erdos_556.R3.H4.R1.H3.R1.H1.R1.H3.lean

-- 3つの補題を名前空間ごとにまとめ、9頂点の単色閉路の場合に適用する。

namespace CycleLaws
def H1 : Prop :=
  ∀ m k : ℕ, 4 ≤ k → ∀ c : Fin m → Fin m → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin (2*k+1) → Fin m) (r : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val+1)%(2*k+1), Nat.mod_lt _ (by omega)⟩) = r) →
    ∀ g : Fin 3, ∀ S : List (Fin m), S.Nodup → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ g) →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 →
    ∃ (r b : Fin 3) (u : Fin m) (A B : List (Fin m)),
      r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i j = r) ∧ (∀ i ∈ B, ∀ j ∈ B, i ≠ j → c i j = r) ∧
      ∀ i ∈ A, ∀ j ∈ B, c i j = b

def H2 : Prop :=
  ∀ k m : ℕ, 4 ≤ k → k ≤ 9 → m = 8*k+1 →
    ∀ G : SimpleGraph (Fin m), ∀ [DecidableRel G.Adj],
    let e := fun S : Finset (Fin m) => (∑ i ∈ S, (S.filter (G.Adj i)).card) / 2
    let cyc := fun (S : Finset (Fin m)) (n : ℕ) => ∃ f : Fin n → Fin m, Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    ¬cyc Finset.univ (2*k+1) →
    (∀ B : Finset (Fin m), (5 ≤ k ∧ k ≤ 7 → B.card ≤ 8*k-7) →
      (¬∃ n, 3 ≤ n ∧ n%2=1 ∧ cyc B n) → e B ≤ k*B.card) →
    e Finset.univ ≤ k*m + (if k=4 then 43 else if k=5 then 64 else
      if k=6 then 87 else if k=7 then 106 else if k=8 then 156 else 179)
end CycleLaws

namespace CycleSubgoals

def H1 : Prop :=
  (∀ m k : ℕ, 4 ≤ k → ∀ c : Fin m → Fin m → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin (2*k+1) → Fin m) (r : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val+1)%(2*k+1), Nat.mod_lt _ (by omega)⟩) = r) →
    ∀ g : Fin 3, ∀ S : List (Fin m), S.Nodup → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ g) →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 →
    ∃ (r b : Fin 3) (u : Fin m) (A B : List (Fin m)),
      r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i j = r) ∧ (∀ i ∈ B, ∀ j ∈ B, i ≠ j → c i j = r) ∧
      ∀ i ∈ A, ∀ j ∈ B, c i j = b) →
  ∀ c : Fin 33 → Fin 33 → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin 9 → Fin 33) (g : Fin 3), (∀ i j, f i = f j → i = j) ∧
        ∀ i, c (f i) (f ⟨(i.val+1)%9, Nat.mod_lt _ (by decide)⟩) = g) →
    let V := List.finRange 33
    let sz := fun X : Fin 33 → Bool => V.countP X
    let opt := fun (g : Fin 3) (B : Fin 33 → Bool) =>
      let F := (V.flatMap fun i => V.map fun j => (i,j)).filter
        (fun p => decide (p.1 < p.2 ∧ c p.1 p.2 = g))
      let e := fun X : Fin 33 → Bool => F.countP (fun p => X p.1 && X p.2)
      let val := fun X => (e X : ℤ) - ↑(4 * sz X)
      let bip := fun X : Fin 33 → Bool => ∃ t : Fin 33 → Bool, ∀ i j, i ≠ j → X i = true →
        X j = true → c i j = g → t i ≠ t j
      176 ≤ e (fun _ => true) ∧ 44 ≤ val (fun _ => true) ∧ bip B ∧
        (∀ X, bip X → val X ≤ val B) ∧ (∀ X, bip X → val X = val B → sz B ≤ sz X) ∧
        (0 < sz B → 4*sz B < e B)
    ∀ g B, opt g B → sz B = 0 ∨ 27 ≤ sz B

def H2 : Prop :=
  (∀ m k : ℕ, 4 ≤ k → ∀ c : Fin m → Fin m → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin (2*k+1) → Fin m) (r : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val+1)%(2*k+1), Nat.mod_lt _ (by omega)⟩) = r) →
    ∀ g : Fin 3, ∀ S : List (Fin m), S.Nodup → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ g) →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 →
    ∃ (r b : Fin 3) (u : Fin m) (A B : List (Fin m)),
      r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i j = r) ∧ (∀ i ∈ B, ∀ j ∈ B, i ≠ j → c i j = r) ∧
      ∀ i ∈ A, ∀ j ∈ B, c i j = b) →
  ∀ c : Fin 33 → Fin 33 → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin 9 → Fin 33) (g : Fin 3), (∀ i j, f i = f j → i = j) ∧
        ∀ i, c (f i) (f ⟨(i.val+1)%9, Nat.mod_lt _ (by decide)⟩) = g) →
    let V := List.finRange 33
    let sz := fun X : Fin 33 → Bool => V.countP X
    let opt := fun (g : Fin 3) (B : Fin 33 → Bool) =>
      let F := (V.flatMap fun i => V.map fun j => (i,j)).filter
        (fun p => decide (p.1 < p.2 ∧ c p.1 p.2 = g))
      let e := fun X : Fin 33 → Bool => F.countP (fun p => X p.1 && X p.2)
      let val := fun X => (e X : ℤ) - ↑(4 * sz X)
      let bip := fun X : Fin 33 → Bool => ∃ t : Fin 33 → Bool, ∀ i j, i ≠ j → X i = true →
        X j = true → c i j = g → t i ≠ t j
      176 ≤ e (fun _ => true) ∧ 44 ≤ val (fun _ => true) ∧ bip B ∧
        (∀ X, bip X → val X ≤ val B) ∧ (∀ X, bip X → val X = val B → sz B ≤ sz X) ∧
        (0 < sz B → 4*sz B < e B)
    ∀ g B, opt g B → 27 ≤ sz B → False

def H3 : Prop :=
  (∀ k m : ℕ, 4 ≤ k → k ≤ 9 → m = 8*k+1 →
    ∀ G : SimpleGraph (Fin m), ∀ [DecidableRel G.Adj],
    let e := fun S : Finset (Fin m) => (∑ i ∈ S, (S.filter (G.Adj i)).card) / 2
    let cyc := fun (S : Finset (Fin m)) (n : ℕ) => ∃ f : Fin n → Fin m, Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    ¬cyc Finset.univ (2*k+1) →
    (∀ B : Finset (Fin m), (5 ≤ k ∧ k ≤ 7 → B.card ≤ 8*k-7) →
      (¬∃ n, 3 ≤ n ∧ n%2=1 ∧ cyc B n) → e B ≤ k*B.card) →
    e Finset.univ ≤ k*m + (if k=4 then 43 else if k=5 then 64 else
      if k=6 then 87 else if k=7 then 106 else if k=8 then 156 else 179)) →
  ∀ c : Fin 33 → Fin 33 → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin 9 → Fin 33) (g : Fin 3), (∀ i j, f i = f j → i = j) ∧
        ∀ i, c (f i) (f ⟨(i.val+1)%9, Nat.mod_lt _ (by decide)⟩) = g) →
    let V := List.finRange 33
    let sz := fun X : Fin 33 → Bool => V.countP X
    let opt := fun (g : Fin 3) (B : Fin 33 → Bool) =>
      let F := (V.flatMap fun i => V.map fun j => (i,j)).filter
        (fun p => decide (p.1 < p.2 ∧ c p.1 p.2 = g))
      let e := fun X : Fin 33 → Bool => F.countP (fun p => X p.1 && X p.2)
      let val := fun X => (e X : ℤ) - ↑(4 * sz X)
      let bip := fun X : Fin 33 → Bool => ∃ t : Fin 33 → Bool, ∀ i j, i ≠ j → X i = true →
        X j = true → c i j = g → t i ≠ t j
      176 ≤ e (fun _ => true) ∧ 44 ≤ val (fun _ => true) ∧ bip B ∧
        (∀ X, bip X → val X ≤ val B) ∧ (∀ X, bip X → val X = val B → sz B ≤ sz X) ∧
        (0 < sz B → 4*sz B < e B)
    ∃ g B, opt g B ∧ sz B ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a389335_R2.H3 := by
  intro medium big pick law cap c sy
  by_contra avoid
  have no : ¬ ∃ (f : Fin 9 → Fin 33) (g : Fin 3), (∀ i j, f i = f j → i = j) ∧
      ∀ i, c (f i) (f ⟨(i.val+1)%9, Nat.mod_lt _ (by decide)⟩) = g := by
    rintro ⟨f,g,inj,t⟩
    exact avoid ⟨f,g,fun {_ _} e => inj _ _ e,t⟩
  obtain ⟨g,B,t,ne⟩ := pick cap c sy no
  exact big law c sy no g B t ((medium law c sy no g B t).resolve_left ne)

end CycleSubgoals


-- 2つの補題で共通のグラフと閉路の補題を共有する。
namespace CyclePart1
/-
本文件改编自 vinnor 编写并发布的三色圈 Ramsey 数上界 Lean 证明。
https://github.com/vinnor/proof-ledger/tree/76eb2acc6d9888f388fe8d6e65523c21ba123f00/erdos/erdos-556/lean
MIT License

Copyright (c) 2026 vinnor

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Spec
section
namespace Erdos556
abbrev Vertex (m : Nat) := Fin m
abbrev Color := Fin 3
structure Coloring (m : Nat) where
  color : Vertex m → Vertex m → Color
  symm : ∀ x y, color x y = color y x
def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def HasMonoCycle {m : Nat} (c : Coloring m) (n : Nat) : Prop :=
  ∃ (f : Fin n → Vertex m) (k : Color),
    (∀ i j, f i = f j → i = j) ∧
    ∀ i, c.color (f i) (f (next i)) = k
def RamseyCycle (n m : Nat) : Prop :=
  ∀ c : Coloring m, HasMonoCycle c n
def Statement : Prop :=
  ∀ n : Nat, 4 ≤ n → RamseyCycle n (4 * n - 3)
end Erdos556
end

-- Foundation
section
namespace Erdos556
theorem Coloring.symmetric {m : Nat} (c : Coloring m) (x y : Vertex m) :
    c.color x y = c.color y x :=
  c.symm x y
variable {n : Nat}
theorem next_val_of_lt {i : Fin n} (h : i.val + 1 < n) :
    (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h
theorem next_val_of_last {i : Fin n} (h : i.val + 1 = n) :
    (next i).val = 0 := by
  change (i.val + 1) % n = 0
  rw [h, Nat.mod_self]
theorem next_ne_self (hn : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [next_val_of_lt hi] at he
    omega
  · have hl : i.val + 1 = n := by omega
    rw [next_val_of_last hl] at he
    omega
theorem statement_iff_int :
    Statement ↔ ∀ z : Int, 4 ≤ z → RamseyCycle z.toNat (4 * z - 3).toNat := by
  constructor
  · intro h z hz
    have hm : (4 * z - 3).toNat = 4 * z.toNat - 3 := by omega
    rw [hm]
    exact h z.toNat (by omega)
  · intro h n hn
    have hm : (4 * (n : Int) - 3).toNat = 4 * n - 3 := by omega
    have hc := h n (by omega)
    rw [hm, Int.toNat_natCast] at hc
    exact hc
end Erdos556
end

-- CoreMax
section
namespace Erdos556.Core
abbrev Mask (m : Nat) := Fin m → Bool
variable {m : Nat}
def join (S T : Mask m) : Mask m := fun i => S i || T i
def Apart (S T : Mask m) : Prop := ∀ i, S i = true → T i = false
def size (S : Mask m) : Nat := (List.finRange m).countP S
def edges (c : Coloring m) (r : Color) : List (Fin m × Fin m) :=
  ((List.finRange m).flatMap fun i =>
    (List.finRange m).map fun j => (i, j)).filter
      fun p => decide (p.1 < p.2 ∧ c.color p.1 p.2 = r)
def inside (S : Mask m) (p : Fin m × Fin m) : Bool := S p.1 && S p.2
def across (S T : Mask m) (p : Fin m × Fin m) : Bool :=
  (S p.1 && T p.2) || (T p.1 && S p.2)
def e (c : Coloring m) (r : Color) (S : Mask m) : Nat :=
  (edges c r).countP (inside S)
def cut (c : Coloring m) (r : Color) (S T : Mask m) : Nat :=
  (edges c r).countP (across S T)
def phi (c : Coloring m) (r : Color) (k : Nat) (S : Mask m) : Int :=
  (e c r S : Int) - (↑(k * size S) : Int)
def Bip (c : Coloring m) (r : Color) (S : Mask m) : Prop :=
  ∃ side : Mask m, ∀ i j, i ≠ j → S i = true → S j = true →
    c.color i j = r → side i ≠ side j
structure Optimal (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (B : Mask m) : Prop where
  ok : P B
  best : ∀ X, P X → phi c r k X ≤ phi c r k B
  least : ∀ X, P X → phi c r k X = phi c r k B → size B ≤ size X
theorem size_join {S T : Mask m} (h : Apart S T) :
    size (join S T) = size S + size T := by
  unfold size
  induction List.finRange m with
  | nil => rfl
  | cons i l ih =>
    have point : (if join S T i then 1 else 0 : Nat) =
        (if S i then 1 else 0) + (if T i then 1 else 0) := by
      have ni := h i
      unfold join
      cases hs : S i <;> cases ht : T i <;> simp_all
    simp only [List.countP_cons, point]
    omega
private theorem split_indicator {S T : Mask m} (h : Apart S T) (p : Fin m × Fin m) :
    (if inside (join S T) p then 1 else 0 : Nat) =
      (if inside S p then 1 else 0) + (if inside T p then 1 else 0) +
      (if across S T p then 1 else 0) := by
  have ha := h p.1
  have hb := h p.2
  unfold inside join across
  cases sa : S p.1 <;> cases sb : S p.2 <;>
    cases ta : T p.1 <;> cases tb : T p.2 <;> simp_all
theorem e_join (c : Coloring m) (r : Color) {S T : Mask m} (h : Apart S T) :
    e c r (join S T) = e c r S + e c r T + cut c r S T := by
  unfold e cut
  induction edges c r with
  | nil => rfl
  | cons p l ih =>
    simp only [List.countP_cons, split_indicator h p]
    omega
variable {c : Coloring m} {r : Color} {k : Nat}
private theorem gain {A X : Mask m} (h : Apart A X) :
    phi c r k (join A X) = phi c r k A + ↑(e c r X + cut c r A X) - ↑(k * size X) := by
  unfold phi
  rw [size_join h, Nat.mul_add, e_join c r h]
  omega
theorem extension {P : Mask m → Prop} {B X : Mask m}
    (opt : Optimal c r k P B) (h : Apart B X) (ok : P (join B X)) :
    e c r X + cut c r B X ≤ k * size X := by
  have cmp := opt.best _ ok
  rw [gain h] at cmp
  omega
private theorem strict_of_smaller {P : Mask m → Prop} {B A : Mask m}
    (opt : Optimal c r k P B) (ok : P A) (sm : size A < size B) :
    phi c r k A < phi c r k B := by
  have le := opt.best _ ok
  have ne : phi c r k A ≠ phi c r k B := fun eq => Nat.not_le_of_gt sm (opt.least _ ok eq)
  omega
theorem bip_deletion {A X : Mask m} (opt : Optimal c r k (Bip c r) (join A X))
    (h : Apart A X) (pos : 0 < size X) :
    k * size X < e c r X + cut c r A X := by
  have ok : Bip c r A := by
    obtain ⟨side, good⟩ := opt.ok
    refine ⟨side, fun i j ne ai aj col => good i j ne ?_ ?_ col⟩
    · simp [join, ai]
    · simp [join, aj]
  have cmp := strict_of_smaller opt ok (by rw [size_join h]; omega)
  rw [gain h] at cmp
  omega
private theorem minimum {α : Type} (P : α → Prop) (rank : α → Nat) (x : α) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → rank y ≤ rank z := by
  generalize heq : rank x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : ∃ y, P y ∧ rank y < rank x
    · obtain ⟨y, hy, lt⟩ := h
      exact ih (rank y) (by omega) y hy rfl
    · refine ⟨x, hx, fun z hz => Nat.le_of_not_gt ?_⟩
      exact fun lt => h ⟨z, hz, lt⟩
private theorem optimize (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (x : Mask m) (hx : P x) :
    ∃ B, Optimal c r k P B := by
  let gap := fun S => (edges c r).length - e c r S + k * size S
  have relate (S : Mask m) : (gap S : Int) + phi c r k S = ↑(edges c r).length := by
    have bound : e c r S ≤ (edges c r).length := List.countP_le_length
    unfold gap phi
    omega
  obtain ⟨Y, hy, low⟩ := minimum P gap x hx
  obtain ⟨B, ⟨hb, eq⟩, small⟩ :=
    minimum (fun S => P S ∧ gap S = gap Y) size Y ⟨hy, rfl⟩
  have rb := relate B
  refine ⟨B, hb, ?_, ?_⟩
  · intro X ok
    have rx := relate X
    have cmp := low X ok
    omega
  · intro X ok tie
    have rx := relate X
    exact small X ⟨ok, by omega⟩
theorem bip_core (c : Coloring m) (r : Color) (k : Nat) :
    ∃ B, Optimal c r k (Bip c r) B ∧ (0 < size B → k * size B < e c r B) := by
  let Z : Mask m := fun _ => false
  have ok : Bip c r Z := ⟨Z, fun _ _ _ h => Bool.noConfusion h⟩
  obtain ⟨B, opt⟩ := optimize c r k (Bip c r) Z ok
  refine ⟨B, opt, fun pos => ?_⟩
  have sz : size Z = 0 := List.countP_eq_zero.mpr (by simp [Z])
  have ez : e c r Z = 0 := List.countP_eq_zero.mpr (by simp [inside, Z])
  have cmp := strict_of_smaller opt ok (by omega)
  unfold phi at cmp
  rw [sz, ez, Nat.mul_zero] at cmp
  omega
end Erdos556.Core
end

-- Density
section
namespace Erdos556.Core
def whole (m : Nat) : Mask m := fun _ => true
variable {m : Nat}
private theorem count_whole (c : Coloring m) (r : Color) :
    e c r (whole m) = (edges c r).length :=
  List.countP_eq_length.mpr (fun _ _ => rfl)
private theorem partition (c : Coloring m) (L : List (Fin m × Fin m)) :
    let count := fun r : Color =>
      L.countP fun p => decide (p.1 < p.2 ∧ c.color p.1 p.2 = r)
    count 0 + count 1 + count 2 = L.countP (fun p => decide (p.1 < p.2)) := by
  dsimp only
  induction L with
  | nil => rfl
  | cons p l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    have point :
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 0 then 1 else 0 : Nat) +
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 1 then 1 else 0) +
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 2 then 1 else 0) =
        (if p.1 < p.2 then 1 else 0) := by
      have colors : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
      rcases colors (c.color p.1 p.2) with hr | hr | hr <;> simp [hr]
    omega
private theorem colour_total (c : Coloring 33) :
    e c 0 (whole 33) + e c 1 (whole 33) + e c 2 (whole 33) = 528 := by
  simp only [count_whole, edges, ← List.countP_eq_length_filter]
  rw [partition]
  decide +kernel
theorem nine (c : Coloring 33) :
    ∃ r B, 176 ≤ e c r (whole 33) ∧ 44 ≤ phi c r 4 (whole 33) ∧
      Optimal c r 4 (Bip c r) B ∧ (0 < size B → 4 * size B < e c r B) := by
  have dense : ∃ r, 176 ≤ e c r (whole 33) := by
    have total := colour_total c
    by_cases h0 : 176 ≤ e c 0 (whole 33)
    · exact ⟨0, h0⟩
    by_cases h1 : 176 ≤ e c 1 (whole 33)
    · exact ⟨1, h1⟩
    exact ⟨2, by omega⟩
  obtain ⟨r, hr⟩ := dense
  obtain ⟨B, opt, pos⟩ := bip_core c r 4
  refine ⟨r, B, hr, ?_, opt, pos⟩
  have sz : size (whole 33) = 33 :=
    (List.countP_eq_length.mpr (fun _ _ => rfl)).trans List.length_finRange
  unfold phi
  rw [sz]
  omega
end Erdos556.Core
end

-- GraphBridge
section
namespace Erdos556
variable {n : Nat}
theorem next_eq_add_one (hn : 2 ≤ n) [NeZero n] (i : Fin n) : next i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n from hn)]
  rfl
theorem cycleGraph_adj_iff_next (hn : 2 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔ a = next b ∨ b = next a := by
  match n with
  | 0 | 1 => omega
  | t + 2 =>
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add',
      next_eq_add_one hn b, next_eq_add_one hn a]
variable {m : Nat}
def Coloring.colourGraph (c : Coloring m) (k : Color) : SimpleGraph (Vertex m) where
  Adj x y := x ≠ y ∧ c.color x y = k
  symm := ⟨fun x y h => ⟨Ne.symm h.1, (c.symm y x).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
instance Coloring.decidableColourGraph (c : Coloring m) (k : Color) :
    DecidableRel (c.colourGraph k).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ c.color x y = k))
end Erdos556
end

-- OddRepair
section
namespace Erdos556.Repair
variable {m : Nat} {c : Coloring m} {r : Color}
variable {C X A B : List (Vertex m)} {x : Vertex m}
variable {F : List (List (Vertex m))}
def ValidChunk (c : Coloring m) (r : Color) (C A : List (Vertex m)) : Prop :=
  ∃ h : A ≠ [], A.head h ∈ C ∧ A.getLast h ∈ C ∧
    A.IsChain (fun a b => c.color a b = r)
private theorem distinctReps (f : List (Vertex m) → Vertex m)
    (h : F.flatten.Nodup) (hf : ∀ A ∈ F, f A ∈ A) : (F.map f).Nodup := by
  induction F with
  | nil => simp
  | cons A F ih =>
    rw [List.flatten_cons,List.nodup_append] at h
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2.1 (fun B hb => hf B (by simp [hb]))⟩
    intro he
    obtain ⟨B,hB,e⟩ := List.mem_map.mp he
    exact h.2.2 _ (hf A (by simp)) _
      (List.mem_flatten.mpr ⟨B,hB,hf B (by simp [hB])⟩) e.symm
private theorem chooseChunk (f : List (Vertex m) → Vertex m)
    (hn : F.flatten.Nodup) (hf : ∀ A ∈ F, f A ∈ A ∧ f A ∈ C)
    {N : List (Vertex m)} (nd : N.Nodup) (ns : N ⊆ C)
    (size : C.length < F.length + N.length) :
    ∃ A G, F.Perm (A :: G) ∧ f A ∈ N := by
  by_contra! h
  have dis : ∀ a ∈ F.map f, ∀ b ∈ N, a ≠ b := by
    intro a ha b hb e
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    exact h A _ (List.perm_cons_erase hA) (e.symm ▸ hb)
  have hd := List.nodup_append.mpr
    ⟨distinctReps f hn (fun A hA => (hf A hA).1), nd, dis⟩
  have ss : F.map f ⊆ C := by
    intro a ha
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    exact (hf A hA).2
  have le := hd.length_le_of_subset (List.append_subset.mpr ⟨ss,ns⟩)
  simp only [List.length_append,List.length_map] at le
  omega
private theorem mergeChunk (ha : ValidChunk c r C A) (hb : ValidChunk c r C B)
    (left : c.color x (A.getLast?.getD x) = r)
    (right : c.color x (B.head?.getD x) = r) :
    ValidChunk c r C (A ++ x :: B) := by
  obtain ⟨na,fa,_,ca⟩ := ha
  obtain ⟨nb,_,lb,cb⟩ := hb
  have nx : x :: B ≠ [] := by simp
  refine ⟨by simp,by rw [List.head_append_of_ne_nil na]; exact fa,
    by rw [List.getLast_append_of_ne_nil _ nx,List.getLast_cons nb]; exact lb,?_⟩
  refine List.isChain_append.mpr ⟨ca,List.isChain_cons.mpr ⟨?_,cb⟩,?_⟩
  · simpa [List.head?_eq_some_head nb] using right
  · simp only [List.getLast?_eq_some_getLast na,Option.getD_some] at left
    simpa [List.getLast?_eq_some_getLast na] using (c.symmetric _ x).trans left
theorem insertOutsiders
    (nd : (X ++ C).Nodup)
    (near : ∀ x ∈ X, ∃ N : List (Vertex m), N.Nodup ∧ N ⊆ C ∧
      X.length + 1 ≤ N.length ∧ ∀ a ∈ N, c.color x a = r) :
    ∃ F : List (List (Vertex m)), F.flatten.Perm (X ++ C) ∧
      F.length + X.length = C.length ∧ ∀ A ∈ F, ValidChunk c r C A := by
  induction X with
  | nil =>
    refine ⟨C.map (fun a => [a]),?_,by simp,?_⟩
    · have e : (C.map fun a => [a]).flatten = C := by
        clear nd near
        induction C with
        | nil => rfl
        | cons a C ih => simp [ih]
      rw [e,List.nil_append]
    · intro A hA
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
      exact ⟨by simp, by simpa, by simpa, by simp⟩
  | cons x X ih =>
    rw [List.cons_append,List.nodup_cons] at nd
    obtain ⟨F,perm,len,valid⟩ := ih nd.2 (by
      intro z hz
      obtain ⟨N,d,s,n,col⟩ := near z (List.mem_cons_of_mem _ hz)
      exact ⟨N,d,s,by simp only [List.length_cons] at n; omega,col⟩)
    obtain ⟨N,ndN,sub,nlen,col⟩ := near x (by simp)
    rw [List.length_cons] at nlen
    have ndF := perm.symm.nodup nd.2
    obtain ⟨A,G,p,qa⟩ := chooseChunk (fun L => L.getLast?.getD x) ndF (by
      intro L hL
      obtain ⟨ne,_,last,_⟩ := valid L hL
      simpa [List.getLast?_eq_some_getLast ne] using And.intro (List.getLast_mem ne) last)
      ndN sub (by omega)
    have ndG : G.flatten.Nodup :=
      (List.nodup_append.mp (List.flatten_cons ▸ (p.flatten.nodup ndF))).2.1
    have validG : ∀ A ∈ G, ValidChunk c r C A :=
      fun D hd => valid D (p.mem_iff.mpr (List.mem_cons_of_mem _ hd))
    have lg := p.length_eq
    rw [List.length_cons] at lg
    obtain ⟨B,H,q,qb⟩ := chooseChunk (fun L => L.head?.getD x) ndG (by
      intro L hL
      obtain ⟨ne,first,_,_⟩ := validG L hL
      simpa [List.head?_eq_some_head ne] using And.intro (List.head_mem ne) first)
      ndN sub (by omega)
    have lh := q.length_eq
    rw [List.length_cons] at lh
    refine ⟨(A ++ x :: B) :: H,?_,by simp only [List.length_cons]; omega,?_⟩
    · have via := (p.trans (q.cons A)).flatten.symm.trans perm
      simp only [List.flatten_cons] at via ⊢
      rw [List.append_assoc,List.cons_append,List.cons_append]
      exact List.perm_middle.trans (via.cons x)
    · intro D hD
      rcases List.mem_cons.mp hD with e | h
      · subst D
        exact mergeChunk (valid A (p.mem_iff.mpr (by simp)))
          (validG B (q.mem_iff.mpr (by simp))) (col _ qa) (col _ qb)
      · exact validG D (q.mem_iff.mpr (List.mem_cons_of_mem _ h))
theorem joinChunks
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (nd : F.flatten.Nodup) (nf : F ≠ [])
    (valid : ∀ A ∈ F, ValidChunk c r C A) :
    ValidChunk c r C F.flatten := by
  induction F with
  | nil => contradiction
  | cons A F ih =>
    have ha := valid A (by simp)
    rw [List.flatten_cons] at nd ⊢
    by_cases e : F = []
    · simpa [e] using ha
    obtain ⟨na,fa,la,ca⟩ := ha
    obtain ⟨_,ndF,dis⟩ := List.nodup_append.mp nd
    obtain ⟨nb,fb,lb,cb⟩ := ih ndF e (fun B hb => valid B (List.mem_cons_of_mem _ hb))
    refine ⟨by simp [na],by rw [List.head_append_of_ne_nil na]; exact fa,
      by rw [List.getLast_append_of_ne_nil _ nb]; exact lb,?_⟩
    refine List.isChain_append.mpr ⟨ca,cb,?_⟩
    simpa [List.getLast?_eq_some_getLast na,List.head?_eq_some_head nb] using
      clique _ la _ fb (dis _ (List.getLast_mem na) _ (List.head_mem nb))
theorem closeChunk
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (nd : A.Nodup) (len : 2 ≤ A.length) (valid : ValidChunk c r C A) :
    HasMonoCycle c A.length := by
  obtain ⟨ne,first,last,chain⟩ := valid
  refine ⟨fun i => A[i.val],r,fun i j e => Fin.ext ((List.getElem_inj nd).mp e),?_⟩
  intro i
  change c.color A[i.val] A[(next i).val] = r
  by_cases h : i.val + 1 < A.length
  · simp only [next_val_of_lt h]
    exact List.isChain_iff_getElem.mp chain _ h
  · have hi : i.val = A.length - 1 := by omega
    have he : (next i).val = 0 := next_val_of_last (by omega)
    have memlast : A[i.val] ∈ C := by
      rw [List.getLast_eq_getElem] at last
      simpa only [hi] using last
    have memfirst : A[(next i).val] ∈ C := by
      rw [List.head_eq_getElem] at first
      simpa only [he] using first
    exact clique _ memlast _ memfirst (fun eq =>
      (next_ne_self len i) (Fin.ext ((List.getElem_inj nd).mp eq.symm)))
theorem repairedInsertion {k d : Nat} (hk : 1 ≤ k)
    (size : C.length + d = 2*k) (count : X.length = d+1)
    (nd : (X ++ C).Nodup)
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (near : ∀ x ∈ X, ∃ N : List (Vertex m), N.Nodup ∧ N ⊆ C ∧
      d + 2 ≤ N.length ∧ ∀ a ∈ N, c.color x a = r) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨F,p,_,v⟩ := insertOutsiders nd (c := c) (r := r) (by
    rw [count]; exact near)
  have eq : F.flatten.length = 2*k+1 := by
    rw [p.length_eq,List.length_append]
    omega
  have ne : F ≠ [] := by
    intro e
    simp [e] at eq
  have good := joinChunks clique (p.symm.nodup nd) ne v
  rw [← eq]
  exact closeChunk clique (p.symm.nodup nd) (by omega) good
end Erdos556.Repair
end

-- Alternating
section
namespace Erdos556.Repair
variable {m k : Nat} {c : Coloring m} {blue : Color}
variable {a b : Nat → Vertex m} {x u : Vertex m}
theorem alternatingClosure (hk : 2 ≤ k)
    (ha : ∀ i j, i < k-1 → j < k-1 → a i = a j → i = j)
    (hb : ∀ i j, i < k → j < k → b i = b j → i = j)
    (hab : ∀ i j, i < k-1 → j < k → a i ≠ b j ∧ c.color (a i) (b j) = blue)
    (haout : ∀ i, i < k-1 → a i ≠ x ∧ a i ≠ u)
    (hbout : ∀ j, j < k → b j ≠ x ∧ b j ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    (first : c.color u (b 0) = blue) (last : c.color (b (k-1)) x = blue) :
    HasMonoCycle c (2*k+1) := by
  let f : Nat → Vertex m := fun i =>
    if i = 2*k then u else if i = 2*k-1 then x else
    if i%2 = 0 then b (i/2) else a (i/2)
  have inj : ∀ i j, i ≤ 2*k → j ≤ 2*k → f i = f j → i = j := by
    intro i j hi hj he
    have oi : i/2 < k-1 → a (i/2) ≠ x ∧ a (i/2) ≠ u := haout _
    have oj : j/2 < k-1 → a (j/2) ≠ x ∧ a (j/2) ≠ u := haout _
    have pi := hbout (i/2)
    have pj := hbout (j/2)
    have ca := ha (i/2) (j/2)
    have cb := hb (i/2) (j/2)
    have dij := hab (i/2) (j/2)
    have dji := hab (j/2) (i/2)
    unfold f at he
    split at he <;> split at he <;> try grind
  refine ⟨fun i => f i.val, blue, fun i j h => Fin.ext (inj i j (by omega) (by omega) h), ?_⟩
  intro i
  change c.color (f i.val) (f (next i).val) = blue
  by_cases hi : i.val = 2*k
  · rw [next_val_of_last (by omega),hi]
    simpa [f,show 0 ≠ 2*k by omega,show 0 ≠ 2*k-1 by omega] using first
  rw [next_val_of_lt (by omega)]
  by_cases hx : i.val = 2*k-1
  · simpa [f,hx,show 2*k-1 ≠ 2*k by omega,show 2*k-1+1 = 2*k by omega] using cross
  by_cases hz : i.val = 2*k-2
  · simp only [f,if_neg hi,if_neg hx,if_neg (show i.val+1 ≠ 2*k by omega),
      if_pos (show i.val+1 = 2*k-1 by omega), if_pos (show i.val%2 = 0 by omega),
      show i.val/2 = k-1 by omega]
    exact last
  simp only [f, if_neg hi, if_neg hx, if_neg (show i.val+1 ≠ 2*k by omega),
    if_neg (show i.val+1 ≠ 2*k-1 by omega)]
  by_cases he : i.val%2 = 0
  · rw [if_pos he, if_neg (show (i.val+1)%2 ≠ 0 by omega),c.symmetric]
    exact (hab _ _ (by omega) (by omega)).2
  · rw [if_neg he, if_pos (show (i.val+1)%2 = 0 by omega)]
    exact (hab _ _ (by omega) (by omega)).2
def entry (L : List (Vertex m)) (fallback : Vertex m) (i : Nat) :=
  L[i]?.getD fallback
theorem entry_mem {L : List (Vertex m)} {i : Nat} (h : i < L.length) :
    entry L x i ∈ L := by
  simp only [entry,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h
theorem entry_inj {L : List (Vertex m)} (hd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (he : entry L x i = entry L x j) : i = j := by
  apply (List.getElem?_inj hi hd).mp
  simp only [entry,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some] at he ⊢
  exact congrArg some he
theorem equalityObstruction (hk : 2 ≤ k)
    {A B : List (Vertex m)} (na : A.Nodup) (nb : B.Nodup)
    (sa : k-1 ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue)
    (ao : ∀ i ∈ A, i ≠ x ∧ i ≠ u)
    (bo : ∀ i ∈ B, i ≠ x ∧ i ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    {v w : Vertex m} (hv : v ∈ B) (hw : w ∈ B) (hne : v ≠ w)
    (first : c.color u v = blue) (last : c.color w x = blue) :
    HasMonoCycle c (2*k+1) := by
  have hw' : w ∈ B.erase v := (List.mem_erase_of_ne hne.symm).mpr hw
  let L := v :: (B.erase v).erase w
  have len : k-1 ≤ L.length := by
    simp only [L, List.length_cons,List.length_erase_of_mem hw',List.length_erase_of_mem hv]
    omega
  have nd : L.Nodup :=
    List.nodup_cons.mpr ⟨fun h => nb.not_mem_erase (List.mem_of_mem_erase h),
      (nb.erase v).erase w⟩
  have nw : w ∉ L := by
    simp only [L,List.mem_cons]
    exact fun h => h.elim hne.symm (nb.erase v).not_mem_erase
  let a := entry A x
  let b := fun i => if i = k-1 then w else entry L x i
  have am (i : Nat) (hi : i < k-1) : a i ∈ A := entry_mem (by omega)
  have bm (i : Nat) (hi : i < k) : b i ∈ B := by
    unfold b
    split
    · exact hw
    · have he : entry L x i ∈ L := entry_mem (by omega)
      rcases List.mem_cons.mp he with h|h
      · exact h ▸ hv
      · exact List.mem_of_mem_erase (List.mem_of_mem_erase h)
  have binj (i j : Nat) (hi : i < k) (hj : j < k) (e : b i = b j) : i = j := by
    unfold b at e
    split at e <;> split at e
    · omega
    · exact False.elim (nw (e.symm ▸ (entry_mem (x := x) (L := L) (i := j) (by omega))))
    · exact False.elim (nw (e ▸ (entry_mem (x := x) (L := L) (i := i) (by omega))))
    · exact entry_inj nd (by omega) (by omega) e
  refine alternatingClosure (a := a) (b := b) hk ?_ binj
    (fun i j hi hj => join _ (am i hi) _ (bm j hj))
    (fun i hi => ao _ (am i hi)) (fun i hi => bo _ (bm i hi)) hxu cross ?_ ?_
  · intro i j hi hj e
    exact entry_inj na (by omega) (by omega) e
  · simpa [b, show 0 ≠ k-1 by omega, entry,L] using first
  · simpa [b] using last
theorem repairedJoin (hk : 2 ≤ k)
    {A B : List (Vertex m)} (na : A.Nodup) (nb : B.Nodup)
    (sa : k-1 ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue)
    (ao : ∀ i ∈ A, i ≠ x ∧ i ≠ u)
    (bo : ∀ i ∈ B, i ≠ x ∧ i ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    (hu : ∃ v ∈ B, c.color u v = blue)
    (hx : ∃ w ∈ B, ∃ z ∈ B, w ≠ z ∧ c.color x w = blue ∧ c.color x z = blue) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨v,hv,h1⟩ := hu
  obtain ⟨w,hw,z,hz,hwz,h2,h3⟩ := hx
  by_cases he : v = w
  · subst v
    exact equalityObstruction hk na nb sa sb join ao bo hxu cross hw hz hwz h1
      ((c.symmetric z x).trans h3)
  · exact equalityObstruction hk na nb sa sb join ao bo hxu cross hv hw he h1
      ((c.symmetric w x).trans h2)
end Erdos556.Repair
end

-- RepairArithmetic
section
namespace Erdos556.Repair
theorem contactContradiction {k b m t g h σ : Nat}
    (_hk : 4 ≤ k) (total : m + t + b = 8 * k + 1)
    (hm : m ≤ 4 * k) (ht : t ≤ 4 * k)
    (small : b < (3 * k - σ) / 2) (cap : g + h ≤ k + σ)
    (left : 3 * k + 2 ≤ m → 2 * k ≤ g + 2 * (4 * k - m) + 1)
    (right : 3 * k + 2 ≤ t → 2 * k ≤ h + 2 * (4 * k - t) + 1) : False := by
  have budget : 2 * b + σ + 2 ≤ 3 * k := by omega
  by_cases lm : 3 * k + 2 ≤ m
  · have l := left lm
    by_cases rt : 3 * k + 2 ≤ t
    · have r := right rt
      omega
    · omega
  · have r := right (by omega)
    omega
end Erdos556.Repair
end

-- OddFamilies
section
namespace Erdos556.Repair
variable {m k : Nat} {c : Coloring m} {g r b : Color}
variable {A B S X : List (Vertex m)} {x u : Vertex m}
def contacts (c : Coloring m) (x : Vertex m) (r : Color) (A : List (Vertex m)) : Nat :=
  A.countP (fun a => decide (c.color x a = r))
def Clique (c : Coloring m) (r : Color) (A : List (Vertex m)) : Prop :=
  ∀ a ∈ A, ∀ z ∈ A, a ≠ z → c.color a z = r
theorem cliqueCycle (cl : Clique c r A) (nd : A.Nodup)
    {n : Nat} (hn : 2 ≤ n) (sn : n ≤ A.length) : HasMonoCycle c n := by
  refine ⟨fun i => A[i.val]'(by omega),r,
    fun _ _ e => Fin.ext ((List.getElem_inj nd).mp e),?_⟩
  intro i
  exact cl _ (List.getElem_mem _) _ (List.getElem_mem _)
    (fun e => next_ne_self hn i (Fin.ext ((List.getElem_inj nd).mp e.symm)))
private theorem twoContacts (nd : A.Nodup) (h : 2 ≤ contacts c x b A) :
    ∃ w ∈ A, ∃ z ∈ A, w ≠ z ∧ c.color x w = b ∧ c.color x z = b := by
  unfold contacts at h
  rw [List.countP_eq_length_filter] at h
  let p := fun a => decide (c.color x a = b)
  have aux : ∀ L : List (Vertex m), L.Nodup → 2 ≤ L.length →
      ∃ w ∈ L, ∃ z ∈ L, w ≠ z := by
    intro L d n
    refine ⟨L[0],List.getElem_mem _,L[1],List.getElem_mem _,?_⟩
    exact fun e => Nat.zero_ne_one ((List.getElem_inj d).mp e)
  obtain ⟨w,hw,z,hz,ne⟩ := aux _ (nd.filter p) h
  rw [List.mem_filter] at hw hz
  exact ⟨w,hw.1,z,hz.1,ne,of_decide_eq_true hw.2,of_decide_eq_true hz.2⟩
theorem bothBlue (hk : 2 ≤ k)
    (na : A.Nodup) (nb : B.Nodup) (sa : k ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = b)
    (xa : x ∉ A) (xb : x ∉ B)
    (ha : ∃ a ∈ A, c.color x a = b)
    (hb : ∃ y ∈ B, c.color x y = b) : HasMonoCycle c (2*k+1) := by
  obtain ⟨a,ma,ea⟩ := ha
  obtain ⟨y,my,ey⟩ := hb
  obtain ⟨z,mz,nz⟩ : ∃ z ∈ B, z ≠ y := by
    by_contra! bad
    have sub : B ⊆ [y] := by intro z hz; simp [bad z hz]
    have h := nb.length_le_of_subset sub
    simp at h
    omega
  refine equalityObstruction (x := x) (u := a) hk (na.erase a) nb ?_ sb
    (fun i hi j hj => join i (List.mem_of_mem_erase hi) j hj) ?_ ?_
    (fun e => xa (e.symm ▸ ma)) ea mz my nz (join a ma z mz).2
    ((c.symmetric y x).trans ey)
  · rw [List.length_erase_of_mem ma]; omega
  · intro i hi
    exact ⟨fun e => xa (e ▸ List.mem_of_mem_erase hi),
      fun e => na.not_mem_erase (e ▸ hi)⟩
  · intro j hj
    exact ⟨fun e => xb (e ▸ hj),(join a ma j hj).1.symm⟩
structure Restored (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m)) where
  red : Color
  blue : Color
  palette : ∀ e : Color, e = red ∨ e = blue ∨ e = g
  u : Vertex m
  A : List (Vertex m)
  B : List (Vertex m)
  order : S.Perm (u :: (A ++ B))
  nd : S.Nodup
  bigA : k ≤ A.length
  bigB : k ≤ B.length
  smallA : (u :: A).length ≤ 2*k
  smallB : B.length ≤ 2*k
  clA : Clique c red (u :: A)
  clB : Clique c red B
  join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue
  side : ∀ j ∈ B, c.color u j = red ∨ c.color u j = blue
private theorem contactsBound (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g) :
    A.length ≤ contacts c x r A + contacts c x b A + contacts c x g A := by
  unfold contacts
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.length_cons,List.countP_cons,decide_eq_true_eq]
    rcases palette (c.color x a) with h|h|h <;> rw [if_pos h] <;> omega
private theorem contactZero (h : ¬ ∃ y ∈ A, c.color x y = b) :
    contacts c x b A = 0 := by
  apply List.countP_eq_zero.mpr
  exact fun y hy e => h ⟨y,hy,of_decide_eq_true e⟩
def Eligible (c : Coloring m) (r : Color) (k : Nat)
    (C : List (Vertex m)) (x : Vertex m) : Prop :=
  2*k - C.length + 2 ≤ contacts c x r C
def Restored.assignable (T : Restored c g k S) (x : Vertex m) : Prop :=
  Eligible c T.red k (T.u :: T.A) x ∨ Eligible c T.red k T.B x
theorem Restored.localFloor (T : Restored c g k S) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (out : x ∉ S)
    (miss : ¬ T.assignable x) :
    2*k ≤ contacts c x g S + 2*(4*k-S.length) + 1 := by
  have nd := T.order.nodup T.nd
  rw [List.nodup_cons,List.nodup_append] at nd
  have na := nd.2.1
  have nb := nd.2.2.1
  have ho : x ∉ T.u :: (T.A ++ T.B) := fun h => out (T.order.mem_iff.mpr h)
  simp only [List.mem_cons,List.mem_append,not_or] at ho
  have leA := T.smallA
  rw [List.length_cons] at leA
  have leB := T.smallB
  have len := T.order.length_eq
  rw [List.length_cons,List.length_append] at len
  have cA := contactsBound (A := T.A) (c := c) (x := x) T.palette
  have cB := contactsBound (A := T.B) (c := c) (x := x) T.palette
  have hredA : contacts c x T.red T.A + (if c.color x T.u = T.red then 1 else 0)
      ≤ 2*k - (T.A.length+1) + 1 := by
    have h : ¬ Eligible c T.red k (T.u :: T.A) x := fun e => miss (.inl e)
    simp only [Eligible,List.length_cons,contacts,List.countP_cons,decide_eq_true_eq] at h
    unfold contacts
    omega
  have hredB : contacts c x T.red T.B ≤ 2*k - T.B.length + 1 := by
    have h : ¬ Eligible c T.red k T.B x := fun e => miss (.inr e)
    unfold Eligible at h
    omega
  have gr : contacts c x g S = contacts c x g T.A + contacts c x g T.B +
      (if c.color x T.u = g then 1 else 0) := by
    unfold contacts
    rw [T.order.countP_eq,List.countP_cons,List.countP_append]
    simp only [decide_eq_true_eq]
  by_cases hb : ∃ y ∈ T.B, c.color x y = T.blue
  · have ha : ¬ ∃ a ∈ T.A, c.color x a = T.blue :=
      fun h => avoid (bothBlue hk na nb T.bigA T.bigB T.join ho.2.1 ho.2.2 h hb)
    have zero := contactZero ha
    by_contra bad
    have full : T.B.length = 2*k := by omega
    have xu : c.color x T.u = T.blue := by
      rcases T.palette (c.color x T.u) with e|e|e
      · rw [if_pos e] at hredA; omega
      · exact e
      · rw [if_pos e] at gr; omega
    have ub : ∃ y ∈ T.B, c.color T.u y = T.blue := by
      by_contra! h
      have red : ∀ y ∈ T.B, c.color T.u y = T.red :=
        fun y hy => (T.side y hy).resolve_right (h y hy)
      have cl : Clique c T.red (T.u :: T.B) := by
        intro a ha z hz ne
        rcases List.mem_cons.mp ha with rfl|ha <;>
          rcases List.mem_cons.mp hz with rfl|hz
        · exact absurd rfl ne
        · exact red z hz
        · rw [c.symmetric]; exact red a ha
        · exact T.clB a ha z hz ne
      have d : (T.u :: T.B).Nodup :=
        List.nodup_cons.mpr ⟨fun h => nd.1 (List.mem_append_right _ h),nb⟩
      exact avoid (cliqueCycle cl d (by omega) (by simp [full]))
    have xb := twoContacts (c := c) (b := T.blue) (x := x) nb (by omega)
    have outs : ∀ z ∈ T.A ++ T.B, z ≠ x ∧ z ≠ T.u := by
      intro z hz
      exact ⟨fun e => out (T.order.mem_iff.mpr (List.mem_cons_of_mem _ (e ▸ hz))),
        fun e => nd.1 (e ▸ hz)⟩
    exact avoid (repairedJoin hk na nb (by have := T.bigA; omega) T.bigB T.join
      (fun i hi => outs i (List.mem_append_left _ hi))
      (fun j hj => outs j (List.mem_append_right _ hj)) ho.1 xu ub xb)
  · have zero := contactZero hb
    omega
theorem eligibleCapacity (hk : 1 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (size : A.length ≤ 2*k) (cl : Clique c r A)
    (nd : (X ++ A).Nodup) :
    X.countP (fun x => decide (2*k - A.length + 2 ≤ contacts c x r A)) ≤
      2*k - A.length := by
  let d := 2*k - A.length
  let p := fun x => decide (d + 2 ≤ contacts c x r A)
  change X.countP p ≤ d
  rw [List.countP_eq_length_filter]
  by_contra! h
  let Y := (X.filter p).take (d+1)
  have sub : ∀ y ∈ Y, y ∈ X ∧ p y = true :=
    fun _ hy => List.mem_filter.mp (List.mem_of_mem_take hy)
  obtain ⟨nx,na,dis⟩ := List.nodup_append.mp nd
  have dy : (Y ++ A).Nodup :=
    List.nodup_append.mpr ⟨(nx.filter p).sublist (List.take_sublist _ _),na,
      fun a ha => dis a (sub a ha).1⟩
  refine avoid (repairedInsertion (d := d) hk (by unfold d; omega)
    (by simp only [Y,List.length_take]; omega) dy cl ?_)
  intro x hx
  let q := fun y => decide (c.color x y = r)
  refine ⟨A.filter q,na.filter q,fun _ h => (List.mem_filter.mp h).1,?_,
    fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2⟩
  have hr : d+2 ≤ contacts c x r A := of_decide_eq_true (sub x hx).2
  rwa [contacts,List.countP_eq_length_filter] at hr
private theorem countCover (p q s : Vertex m → Bool)
    (h : ∀ x ∈ X, p x = true → q x = true ∨ s x = true) :
    X.countP p ≤ X.countP q + X.countP s := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    simp only [List.countP_cons]
    split
    · rcases hx (by assumption) with e|e <;> rw [if_pos e] <;> omega
    · omega
def demand (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m))
    (x : Vertex m) : Bool :=
  decide (3*k + 2 ≤ S.length ∧ contacts c x g S + 2*(4*k-S.length) + 1 < 2*k)
theorem sideCapacity (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : (X ++ S).Nodup)
    (structureOn : 3*k+2 ≤ S.length → Nonempty (Restored c g k S)) :
    X.countP (demand c g k S) ≤ 4*k - S.length := by
  by_cases h : 3*k+2 ≤ S.length
  · obtain ⟨T⟩ := structureOn h
    obtain ⟨nx,_,dis⟩ := List.nodup_append.mp nd
    have out : ∀ x ∈ X, x ∉ S := fun x hx hs => dis x hx x hs rfl
    have nd' : (X ++ (T.u :: T.A) ++ T.B).Nodup := by
      rw [List.append_assoc,List.cons_append]
      exact ((List.Perm.refl X).append T.order).nodup nd
    obtain ⟨da,db,disb⟩ := List.nodup_append.mp nd'
    have dxb := List.nodup_append.mpr
      ⟨nx,db,fun x hx => disb x (List.mem_append_left _ hx)⟩
    have ca := eligibleCapacity (by omega : 1 ≤ k) avoid T.smallA T.clA da
    have cb := eligibleCapacity (by omega : 1 ≤ k) avoid T.smallB T.clB dxb
    have cover := countCover (X := X) (demand c g k S)
      (fun x => decide (2*k-(T.u :: T.A).length+2 ≤ contacts c x T.red (T.u :: T.A)))
      (fun x => decide (2*k-T.B.length+2 ≤ contacts c x T.red T.B)) (by
        intro x hx e
        have lt := (of_decide_eq_true e).2
        have yes : T.assignable x := by
          by_contra no
          exact Nat.not_lt_of_ge (T.localFloor hk avoid (out x hx) no) lt
        simpa only [decide_eq_true_eq, Restored.assignable, Eligible] using yes)
    have len := T.order.length_eq
    rw [List.length_cons,List.length_append] at len
    have sa := T.smallA
    have sb := T.smallB
    have la : (T.u :: T.A).length = T.A.length + 1 := rfl
    omega
  · have z : X.countP (demand c g k S) = 0 := by
      apply List.countP_eq_zero.mpr
      exact fun x _ e => h (of_decide_eq_true e).1
    omega
theorem assignmentFloor {σ : Nat} (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (order : A.length + B.length + X.length = 8*k+1)
    (sa : A.length ≤ 4*k) (sb : B.length ≤ 4*k)
    (na : (X ++ A).Nodup) (nb : (X ++ B).Nodup)
    (left : 3*k+2 ≤ A.length → Nonempty (Restored c g k A))
    (right : 3*k+2 ≤ B.length → Nonempty (Restored c g k B))
    (cap : ∀ x ∈ X, contacts c x g A + contacts c x g B ≤ k+σ) :
    (3*k-σ)/2 ≤ X.length := by
  by_contra! bad
  have cover := countCover (X := X) (fun _ => true) (demand c g k A) (demand c g k B)
    (by
      intro x hx _
      by_contra! no
      simp only [demand, ne_eq, decide_eq_true_eq,not_and,not_lt] at no
      exact contactContradiction hk order sa sb bad (cap x hx) no.1 no.2)
  rw [List.countP_true] at cover
  have ca := sideCapacity (by omega : 2 ≤ k) avoid na left
  have cb := sideCapacity (by omega : 2 ≤ k) avoid nb right
  omega
def SideSplit (c : Coloring m) (g : Color) (S : List (Vertex m)) : Prop :=
  ∃ (r b : Color) (u : Vertex m) (A B : List (Vertex m)),
    r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
    Clique c r A ∧ Clique c r B ∧ ∀ i ∈ A, ∀ j ∈ B, c.color i j = b
def Free (c : Coloring m) (g : Color) (S : List (Vertex m)) : Prop :=
  ∀ a ∈ S, ∀ z ∈ S, a ≠ z → c.color a z ≠ g
def SideLaw (c : Coloring m) (g : Color) (k : Nat) : Prop :=
  ∀ S : List (Vertex m), S.Nodup → Free c g S →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 → SideSplit c g S
private theorem cliqueBound (hk : 1 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : A.Nodup) (cl : Clique c r A) : A.length ≤ 2*k := by
  by_contra! h
  exact avoid (cliqueCycle cl nd (by omega) h)
private theorem putBack (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S)
    (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (p : S.Perm (u :: (A ++ B)))
    (ca : Clique c r A) (cb : Clique c r B)
    (join : ∀ i ∈ A, ∀ j ∈ B, c.color i j = b)
    (ba : k ≤ A.length) (bb : k ≤ B.length)
    (miss : ¬ ∃ a ∈ A, c.color u a = b) :
    Nonempty (Restored c g k S) := by
  have d := p.nodup nd
  rw [List.nodup_cons,List.nodup_append] at d
  have ru : ∀ z ∈ A ++ B, c.color u z = r ∨ c.color u z = b := by
    intro z hz
    rcases palette (c.color u z) with h|h|h
    · exact .inl h
    · exact .inr h
    · exact False.elim (free u (p.mem_iff.mpr (by simp)) z
        (p.mem_iff.mpr (List.mem_cons_of_mem _ hz)) (fun e => d.1 (e.symm ▸ hz)) h)
  have red : ∀ z ∈ A, c.color u z = r := by
    intro z hz
    exact (ru z (List.mem_append_left _ hz)).resolve_right (fun e => miss ⟨z,hz,e⟩)
  have cc : Clique c r (u :: A) := by
    intro a ha z hz ne
    rcases List.mem_cons.mp ha with rfl|ha1 <;> rcases List.mem_cons.mp hz with rfl|hz1
    · exact absurd rfl ne
    · exact red z hz1
    · rw [c.symmetric]; exact red a ha1
    · exact ca a ha1 z hz1 ne
  have dn := List.nodup_cons.mpr
    ⟨show u ∉ A from fun h => d.1 (List.mem_append_left _ h),d.2.1⟩
  exact ⟨⟨r,b,palette,u,A,B,p,nd,ba,bb,
    cliqueBound (by omega) avoid dn cc,cliqueBound (by omega) avoid d.2.2.1 cb,
    cc,cb,(fun i hi j hj => ⟨d.2.2.2 i hi j hj,join i hi j hj⟩),
    fun j hj => ru j (List.mem_append_right _ hj)⟩⟩
theorem restoreSide (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S) (size : 3*k+2 ≤ S.length)
    (split : SideSplit c g S) :
    Nonempty (Restored c g k S) := by
  obtain ⟨r,b,u,A,B,rg,bg,rb,p,ca,cb,join⟩ := split
  have palette : ∀ e : Color, e = r ∨ e = b ∨ e = g := by
    have all : ∀ x y z : Color, x ≠ z → y ≠ z → x ≠ y →
        ∀ e : Color, e = x ∨ e = y ∨ e = z := by decide
    exact all r b g rg bg rb
  have d := p.nodup nd
  rw [List.nodup_cons,List.nodup_append] at d
  have a := cliqueBound (by omega) avoid d.2.1 ca
  have t := cliqueBound (by omega) avoid d.2.2.1 cb
  have len := p.length_eq
  rw [List.length_cons,List.length_append] at len
  by_cases h : ∃ z ∈ A, c.color u z = b
  · have miss : ¬ ∃ z ∈ B, c.color u z = b := by
      intro h'
      exact avoid (bothBlue hk d.2.1 d.2.2.1 (by omega) (by omega)
        (fun i hi j hj => ⟨d.2.2.2 i hi j hj,join i hi j hj⟩)
        (fun hh => d.1 (List.mem_append_left _ hh))
        (fun hh => d.1 (List.mem_append_right _ hh)) h h')
    exact putBack hk avoid nd free palette (p.trans (List.perm_append_comm.cons u)) cb ca
      (fun i hi j hj => (c.symmetric i j).trans (join j hj i hi)) (by omega) (by omega) miss
  · exact putBack hk avoid nd free palette p ca cb join (by omega) (by omega) h
theorem sideBound (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (law : SideLaw c g k) (nd : S.Nodup) (free : Free c g S) :
    S.length ≤ 4*k ∧ (3*k+2 ≤ S.length → Nonempty (Restored c g k S)) := by
  have size : S.length ≤ 4*k := by
    by_contra! bad
    let V := S.take (4*k+1)
    have len : V.length = 4*k+1 := by simp only [V,List.length_take]; omega
    have d : V.Nodup := nd.sublist (List.take_sublist _ _)
    have f : Free c g V :=
      fun a ha z hz => free a (List.mem_of_mem_take ha) z (List.mem_of_mem_take hz)
    obtain ⟨T⟩ := restoreSide hk avoid d f (by omega) (law V d f (by omega) (by omega))
    have ha := T.smallA
    have hb := T.smallB
    have le := T.order.length_eq
    rw [List.length_cons] at ha
    rw [List.length_cons,List.length_append] at le
    omega
  exact ⟨size,fun h => restoreSide hk avoid nd free h (law S nd free h (by omega))⟩
theorem correctedAssignment {σ : Nat} (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (law : SideLaw c g k)
    (order : A.length + B.length + X.length = 8*k+1)
    (na : (X ++ A).Nodup) (nb : (X ++ B).Nodup)
    (fa : Free c g A) (fb : Free c g B)
    (cap : ∀ x ∈ X, contacts c x g A + contacts c x g B ≤ k+σ) :
    (3*k-σ)/2 ≤ X.length := by
  obtain ⟨sa,a⟩ := sideBound (by omega) avoid law (List.nodup_append.mp na).2.1 fa
  obtain ⟨sb,b⟩ := sideBound (by omega) avoid law (List.nodup_append.mp nb).2.1 fb
  exact assignmentFloor hk avoid order sa sb na nb a b cap
end Erdos556.Repair
end

-- OddSide
section
namespace Erdos556.Repair
variable {m k : Nat} {c : Coloring m} {r b g : Color}
variable {S A B V W : List (Vertex m)} {u x y z t : Vertex m}
def Seed (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m)) : Prop :=
  ∃ (r b : Color) (u : Vertex m) (A B : List (Vertex m)),
    r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ (u :: (A ++ B)).Nodup ∧ (u :: (A ++ B)) ⊆ S ∧
    A.length = k ∧ B.length = k+1 ∧ Clique c r (u :: A) ∧ Clique c r B ∧
    ∀ i ∈ A, ∀ j ∈ B, c.color i j = b
def Sees (c : Coloring m) (r : Color) (V A : List (Vertex m)) : Prop :=
  ∀ x ∈ V, ∀ a ∈ A, x ≠ a → c.color x a = r
private theorem lengthErase (A : List (Vertex m)) (x : Vertex m) :
    A.length ≤ (A.erase x).length + 1 := by
  by_cases h : x ∈ A
  · rw [List.length_erase_of_mem h]; omega
  · simp [List.erase_of_not_mem h]
theorem corePath {q : Nat}
    (lo : 3 ≤ q) (hi : q ≤ A.length) (nd : A.Nodup) (sub : A ⊆ V)
    (sees : Sees c r V A) (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y) :
    ∃ P : List (Vertex m), P.Nodup ∧ P ⊆ V ∧ P.length = q ∧
      P.head? = some x ∧ P.getLast? = some y ∧
      P.IsChain (fun a z => c.color a z = r) := by
  let L := ((A.erase x).erase y).take (q-2)
  have len : L.length = q-2 := by
    have h1 := lengthErase A x
    have h2 := lengthErase (A.erase x) y
    simp only [L,List.length_take]
    omega
  have d : L.Nodup := ((nd.erase x).erase y).sublist (List.take_sublist _ _)
  have sm : L ⊆ A :=
    fun _ h => List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_take h))
  have nx : x ∉ L :=
    fun h => nd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_take h))
  have ny : y ∉ L :=
    fun h => (nd.erase x).not_mem_erase (List.mem_of_mem_take h)
  have dl := List.nodup_cons.mpr ⟨nx,d⟩
  have df : ((x :: L) ++ [y]).Nodup := by
    refine List.nodup_append.mpr ⟨dl,by simp,?_⟩
    intro a ha z hz
    obtain rfl := List.mem_singleton.mp hz
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ne
    · exact fun e => ny (e ▸ ha)
  have sl : x :: L ⊆ V := by
    intro a ha
    exact (List.mem_cons.mp ha).elim (fun e => e ▸ hx) (fun h => sub (sm h))
  have path : (x :: L).IsChain (fun a z => c.color a z = r) := by
    apply List.Pairwise.isChain
    rw [List.pairwise_cons]
    exact ⟨fun a ha => sees x hx a (sm ha) (fun e => nx (e.symm ▸ ha)),
      d.pairwise_of_forall_ne (fun a ha z hz => sees a (sub (sm ha)) z (sm hz))⟩
  refine ⟨(x :: L) ++ [y],df,List.append_subset.mpr ⟨sl,by simpa⟩,
    by simp only [List.length_append,List.length_cons,List.length_nil]; omega,
    by simp,List.getLast?_concat, List.isChain_append.mpr ⟨path,by simp,?_⟩⟩
  have nl : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ml := List.getLast_mem nl
  have e := (c.symmetric (L.getLast nl) y).trans
    (sees y hy _ (sm ml) (fun h => ny (h.symm ▸ ml)))
  simpa [List.getLast?_eq_some_getLast (show x :: L ≠ [] by simp),List.getLast_cons nl]
    using e
theorem independentCrossings (hk : 3 ≤ k)
    (da : A.Nodup) (db : B.Nodup)
    (sa : k ≤ A.length) (sb : k+1 ≤ B.length)
    (va : A ⊆ V) (wb : B ⊆ W) (sep : ∀ i ∈ V, ∀ j ∈ W, i ≠ j)
    (ra : Sees c r V A) (rb : Sees c r W B)
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ W) (ht : t ∈ W)
    (ne : x ≠ y) (ne' : z ≠ t)
    (xz : c.color x z = r) (yt : c.color y t = r) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨P,dp,pv,lp,hp,tp,cp⟩ := corePath hk sa da va ra hx hy ne
  obtain ⟨Q,dq,qw,lq,hq,tq,cq⟩ := corePath (by omega) sb db wb rb ht hz ne'.symm
  have nd := List.nodup_append.mpr
    ⟨dp,dq,fun i hi j hj => sep i (pv hi) j (qw hj)⟩
  have len : (P ++ Q).length = 2*k+1 := by rw [List.length_append,lp,lq]; omega
  have chain : (P ++ Q).IsChain (fun a z => c.color a z = r) :=
    List.isChain_append.mpr ⟨cp,cq,by simpa [tp,hq] using yt⟩
  have pn : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have qn : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have cl : Clique c r [x,z] := by
    intro a ha u hu h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hu
    rcases ha with rfl|rfl <;> rcases hu with rfl|rfl
    · contradiction
    · exact xz
    · exact (c.symmetric _ _).trans xz
    · contradiction
  rw [List.head?_eq_some_head pn,Option.some.injEq] at hp
  rw [List.getLast?_eq_some_getLast qn,Option.some.injEq] at tq
  rw [←len]
  exact closeChunk cl nd (by omega)
    ⟨by simp [pn],by rw [List.head_append_of_ne_nil pn,hp]; simp,
      by rw [List.getLast_append_of_ne_nil _ qn,tq]; simp,chain⟩
theorem growParts (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g S) (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (unlike : r ≠ b)
    (nd : (u :: (A ++ B)).Nodup) (sub : (u :: (A ++ B)) ⊆ S)
    (sa : A.length = k) (sb : B.length = k+1)
    (ca : Clique c r (u :: A)) (cb : Clique c r B)
    (join : ∀ i ∈ A, ∀ j ∈ B, c.color i j = b) :
    ∃ V W : List (Vertex m), S.Perm (V ++ W) ∧ A ⊆ V ∧ B ⊆ W ∧
      k+1 ≤ V.length ∧ k+1 ≤ W.length ∧ Sees c r V A ∧ Sees c r W B := by
  classical
  have da : (u :: A).Nodup := by
    rw [← List.cons_append,List.nodup_append] at nd
    exact nd.1
  rw [List.nodup_cons,List.nodup_append] at nd
  let blueA := fun x => ∃ a ∈ A, x ≠ a ∧ c.color x a = b
  let p := fun x => decide (¬blueA x)
  let V := S.filter p
  let W := S.filter (fun x => !p x)
  have v (x) : x ∈ V ↔ x ∈ S ∧ ¬blueA x := by simp [V,p]
  have w (x) : x ∈ W ↔ x ∈ S ∧ blueA x := by simp [W,p]
  have va : u :: A ⊆ V := by
    intro x hx
    refine (v x).mpr ⟨sub ?_,?_⟩
    · rw [← List.cons_append]; exact List.mem_append_left _ hx
    · rintro ⟨a,ha,ne,blue⟩
      exact unlike ((ca _ hx _ (List.mem_cons_of_mem _ ha) ne).symm.trans blue)
  have wb : B ⊆ W := by
    intro x hx
    have pos : 0 < A.length := by omega
    have h0 := List.getElem_mem pos
    refine (w x).mpr ⟨sub (List.mem_cons_of_mem _ (List.mem_append_right _ hx)),?_⟩
    exact ⟨_,h0,(nd.2.2.2 _ h0 _ hx).symm,(c.symmetric _ _).trans (join _ h0 _ hx)⟩
  have aV : A ⊆ V := fun _ h => va (List.mem_cons_of_mem _ h)
  have lv := da.length_le_of_subset va
  have lw := nd.2.2.1.length_le_of_subset wb
  rw [List.length_cons] at lv
  refine ⟨V,W,(List.filter_append_perm p S).symm,aV,wb,by omega,by omega,?_,?_⟩
  · intro i hi j hj ne
    obtain ⟨si,miss⟩ := (v i).mp hi
    rcases palette (c.color i j) with h|h|h
    · exact h
    · exact False.elim (miss ⟨j,hj,ne,h⟩)
    · exact False.elim (free _ si _ ((v _).mp (aV hj)).1 ne h)
  · intro i hi j hj ne
    obtain ⟨si,blue⟩ := (w i).mp hi
    by_cases ib : i ∈ B
    · exact cb _ ib _ hj ne
    have ia : i ∉ A := fun h => ((v _).mp (aV h)).2 blue
    rcases palette (c.color i j) with h|h|h
    · exact h
    · obtain ⟨a,ha,_,e⟩ := blue
      exact False.elim (avoid (bothBlue hk nd.2.1 nd.2.2.1 (by omega) (by omega)
        (fun s hs t ht => ⟨nd.2.2.2 _ hs _ ht,join _ hs _ ht⟩)
        ia ib ⟨a,ha,e⟩ ⟨j,hj,h⟩))
    · exact False.elim (free _ si _ ((w _).mp (wb hj)).1 ne h)
theorem crossingStar (pos : 0 < V.length)
    (meet : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ W, ∀ t ∈ W,
      c.color x z = r → c.color y t = r → x = y ∨ z = t) :
    (∃ u ∈ V, ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → i = u) ∨
    (∃ u ∈ W, ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → j = u) := by
  by_cases e : ∃ x ∈ V, ∃ z ∈ W, c.color x z = r
  · obtain ⟨x,hx,z,hz,xz⟩ := e
    by_cases h : ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → i = x
    · exact .inl ⟨x,hx,h⟩
    push Not at h
    obtain ⟨y,hy,t,ht,yt,ne⟩ := h
    have tz := (meet y hy x hx t ht z hz yt xz).resolve_left ne
    subst t
    refine .inr ⟨z,hz,?_⟩
    intro i hi j hj ij
    rcases meet i hi x hx j hj z hz ij xz with e|e
    · subst i
      exact (meet x hx y hy j hj z hz ij yt).resolve_left ne.symm
    · exact e
  · exact .inl ⟨V[0],List.getElem_mem pos,
      fun i hi j hj h => False.elim (e ⟨i,hi,j,hj,h⟩)⟩
theorem completeJoinClique (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g V) (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (nd : (V ++ W).Nodup) (lv : k+1 ≤ V.length) (lw : k ≤ W.length)
    (cross : ∀ i ∈ V, ∀ j ∈ W, c.color i j = b) :
    Clique c r V := by
  obtain ⟨dv,dw,sep⟩ := List.nodup_append.mp nd
  intro x hx y hy ne
  rcases palette (c.color x y) with h|h|h
  · exact h
  · let L := (V.erase x).erase y
    have d : L.Nodup := (dv.erase x).erase y
    have sub : L ⊆ V := fun _ hz => List.mem_of_mem_erase (List.mem_of_mem_erase hz)
    have len : k-1 ≤ L.length := by
      have h1 := lengthErase V x
      have h2 := lengthErase (V.erase x) y
      unfold L
      omega
    have h0 : 0 < W.length := by omega
    have h1 : 1 < W.length := by omega
    have m0 := List.getElem_mem h0
    have m1 := List.getElem_mem h1
    have neq : W[0] ≠ W[1] := fun e => Nat.zero_ne_one ((List.getElem_inj dw).mp e)
    refine False.elim (avoid (equalityObstruction hk d dw len lw
      (fun i hi j hj => ⟨sep i (sub hi) j hj,cross _ (sub hi) _ hj⟩) ?_
      (fun j hj => ⟨(sep _ hx _ hj).symm,(sep _ hy _ hj).symm⟩)
      ne h m0 m1 neq (cross _ hy _ m0) ((c.symmetric _ _).trans (cross _ hx _ m1))))
    intro i hi
    exact ⟨fun e => dv.not_mem_erase (List.mem_of_mem_erase (e ▸ hi)),
      fun e => (dv.erase x).not_mem_erase (e ▸ hi)⟩
  · exact False.elim (free _ hx _ hy ne h)
private theorem removeCenter (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g S) (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (rg : r ≠ g) (bg : b ≠ g) (rb : r ≠ b)
    (nd : S.Nodup) (size : 3*k+2 ≤ S.length) (p : S.Perm (V ++ W))
    (lv : k+1 ≤ V.length) (lw : k+1 ≤ W.length)
    (hu : u ∈ V) (star : ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → i = u) :
    SideSplit c g S := by
  let U := V.erase u
  have order : S.Perm (u :: (U ++ W)) := p.trans ((List.perm_cons_erase hu).append_right W)
  have duw := (List.nodup_cons.mp (order.nodup nd)).2
  have ndv := (List.nodup_append.mp (p.nodup nd)).1
  have sep := (List.nodup_append.mp duw).2.2
  have us : U ⊆ S := fun _ h => order.mem_iff.mpr
    (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have ws : W ⊆ S := fun _ h => p.mem_iff.mpr (List.mem_append_right _ h)
  have cross : ∀ i ∈ U, ∀ j ∈ W, c.color i j = b := by
    intro i hi j hj
    rcases palette (c.color i j) with h|h|h
    · have e := star i (List.mem_of_mem_erase hi) j hj h
      exact False.elim (ndv.not_mem_erase (e ▸ hi))
    · exact h
    · exact False.elim (free _ (us hi) _ (ws hj) (sep _ hi _ hj) h)
  have lu : k ≤ U.length := by unfold U; rw [List.length_erase_of_mem hu]; omega
  have clw := completeJoinClique hk avoid
    (fun i hi j hj => free i (ws hi) j (ws hj)) palette
    (List.perm_append_comm.nodup duw) lw lu
    (fun j hj i hi => (c.symmetric _ _).trans (cross _ hi _ hj))
  have bound : W.length ≤ 2*k := by
    by_contra! h
    exact avoid (cliqueCycle clw (List.nodup_append.mp duw).2.1 (by omega) h)
  have len := order.length_eq
  rw [List.length_cons,List.length_append] at len
  have clu := completeJoinClique hk avoid
    (fun i hi j hj => free i (us hi) j (us hj)) palette duw (by omega) (by omega) cross
  exact ⟨r,b,u,U,W,rg,bg,rb,order,clu,clw,cross⟩
theorem expandSeed (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S) (size : 3*k+2 ≤ S.length)
    (seed : Seed c g k S) : SideSplit c g S := by
  obtain ⟨r,b,u,A,B,rg,bg,rb,d,sub,sa,sb,ca,cb,join⟩ := seed
  have palette : ∀ e : Color, e = r ∨ e = b ∨ e = g := by
    have all : ∀ x y z : Color, x ≠ z → y ≠ z → x ≠ y →
        ∀ e : Color, e = x ∨ e = y ∨ e = z := by decide
    exact all r b g rg bg rb
  obtain ⟨V,W,p,va,wb,lv,lw,ra,rw⟩ :=
    growParts (by omega : 2 ≤ k) avoid free palette rb d sub sa sb ca cb join
  have sep := (List.nodup_append.mp (p.nodup nd)).2.2
  rw [List.nodup_cons,List.nodup_append] at d
  have meet : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ W, ∀ t ∈ W,
      c.color x z = r → c.color y t = r → x = y ∨ z = t := by
    intro x hx y hy z hz t ht xz yt
    by_contra! bad
    exact avoid (independentCrossings hk d.2.1 d.2.2.1
      (by omega) (by omega) va wb sep ra rw hx hy hz ht bad.1 bad.2 xz yt)
  rcases crossingStar (by omega) meet with ⟨v,hv,h⟩|⟨v,hv,h⟩
  · exact removeCenter (by omega) avoid free palette rg bg rb nd size p lv lw hv h
  · exact removeCenter (by omega) avoid free palette rg bg rb nd size
      (p.trans List.perm_append_comm) lw lv hv
      (fun i hi j hj e => h j hj i hi ((c.symmetric _ _).trans e))
theorem sideLawOfSeed (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (h : ∀ S : List (Vertex m), S.Nodup → Free c g S →
      3*k+2 ≤ S.length → S.length ≤ 4*k+1 → Seed c g k S) :
    SideLaw c g k :=
  fun S nd free size bound => expandSeed hk avoid nd free size (h S nd free size bound)
end Erdos556.Repair
end

-- OddCoreBridge
section
namespace Erdos556.Core
variable {m k : Nat} {c : Coloring m} {g : Color} {A B : Mask m}
variable {x : Vertex m}
def verts (A : Mask m) := (List.finRange m).filter A
@[simp] theorem mem_verts : x ∈ verts A ↔ A x = true := by
  simp [verts,List.mem_finRange]
@[simp] theorem verts_length (A : Mask m) : (verts A).length = size A := by
  rw [size,List.countP_eq_length_filter,verts]
theorem distinctVerts (A : Mask m) : (verts A).Nodup :=
  (List.nodup_finRange _).filter _
theorem verts_join (ab : Apart A B) : (verts (join A B)).Perm (verts A ++ verts B) := by
  have d := List.nodup_append.mpr ⟨distinctVerts A, distinctVerts B, by
    intro i hi j hj eq
    subst j
    exact Bool.false_ne_true ((ab i (mem_verts.mp hi)).symm.trans (mem_verts.mp hj))⟩
  apply (List.perm_ext_iff_of_nodup (distinctVerts _) d).mpr
  intro i
  simp [join]
def one (x : Vertex m) : Mask m := fun i => decide (i = x)
theorem verts_one (x : Vertex m) : verts (one x) = [x] := by
  have perm : (verts (one x)).Perm [x] := by
    apply (List.perm_ext_iff_of_nodup (distinctVerts _) (by simp)).mpr
    intro i
    simp [one]
  exact List.perm_singleton.mp perm
@[simp] theorem size_one (x : Vertex m) : size (one x) = 1 := by
  rw [← verts_length,verts_one]; rfl
private theorem productTranspose (L M : List (Vertex m))
    (p : Vertex m × Vertex m → Bool) :
    (L ×ˢ M).countP p = (M ×ˢ L).countP (fun q => p q.swap) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.product_cons,List.countP_append,ih]
    clear ih
    induction M with
    | nil => simp
    | cons j M ih =>
      simp only [List.map_cons,List.product_cons,List.countP_cons,List.countP_append,
        Prod.swap_prod_mk] at ih ⊢
      omega
private theorem productRestrict (L M : List (Vertex m)) (A B : Mask m)
    (p : Vertex m × Vertex m → Bool) :
    (L ×ˢ M).countP (fun q => (p q && A q.1) && B q.2) =
      ((L.filter A) ×ˢ (M.filter B)).countP p := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.product_cons,List.countP_append,ih]
    by_cases h : A i = true
    · simp only [List.filter_cons,if_true,List.product_cons,List.countP_append,
        List.countP_map,List.countP_filter,Function.comp_def,h,Bool.and_true]
    · simp [h,List.countP_map,Function.comp_def]
private theorem countSplit {P Q R : Vertex m × Vertex m → Bool}
    (h : ∀ q, P q = (Q q || R q)) (sep : ∀ q, Q q = true → R q = false)
    (L : List (Vertex m × Vertex m)) :
    L.countP P = L.countP Q + L.countP R := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons,h,ih]
    by_cases e : Q a = true
    · rw [sep a e,e]; simp; omega
    · simp [e]; omega
theorem cutProduct (c : Coloring m) (g : Color) (ab : Apart A B) :
    cut c g A B = ((verts A) ×ˢ (verts B)).countP
      (fun q => decide (c.color q.1 q.2 = g)) := by
  let L := List.finRange m
  let p := fun q : Vertex m × Vertex m =>
    decide (q.1 < q.2 ∧ c.color q.1 q.2 = g)
  let d := fun q : Vertex m × Vertex m => decide (c.color q.1 q.2 = g)
  let r := fun q => p q && A q.1 && B q.2
  let s := fun q => p q && B q.1 && A q.2
  change ((L ×ˢ L).filter p).countP (across A B) = _
  rw [List.countP_filter,countSplit (Q := r) (R := s) ?_ ?_]
  · rw [productTranspose L L s]
    rw [← countSplit (P := fun q => d q && A q.1 && B q.2) ?_ ?_]
    · exact productRestrict L L A B d
    · rintro ⟨i,j⟩
      simp only [Prod.swap_prod_mk,r,s,p,d,c.symmetric j i]
      by_cases h : A i = true
      · by_cases t : B j = true
        · have ne : i ≠ j := by intro e; subst j; simp [ab i h] at t
          rcases lt_or_gt_of_ne ne with l|l
          · simp [h,t,l,not_lt.mpr l.le]
          · simp [h,t,l,not_lt.mpr l.le]
        · simp [t]
      · simp [h]
    · rintro ⟨i,j⟩ h
      simp [r,p] at h
      simp [s,p,not_lt.mpr h.1.1.1.le]
  · rintro ⟨i,j⟩
    simp only [r,s,across]
    cases p (i,j) <;> simp
  · rintro ⟨i,j⟩ h
    simp [r] at h
    simp [s,ab i h.1.2]
theorem cutBound (c : Coloring m) (g : Color) (ab : Apart A B) :
    cut c g A B ≤ size A * size B := by
  rw [cutProduct c g ab,List.countP_eq_length_filter,← verts_length,← verts_length B,
    ← List.length_product]
  exact List.length_filter_le _ _
theorem cutOne (c : Coloring m) (g : Color) (out : A x = false) :
    cut c g A (one x) = Repair.contacts c x g (verts A) := by
  have ab : Apart A (one x) := by
    intro i hi
    have ne : i ≠ x := fun e => Bool.false_ne_true (out.symm.trans (e ▸ hi))
    simp [one,ne]
  rw [cutProduct c g ab, verts_one,productTranspose]
  simp [List.product_cons,List.countP_map,Function.comp_def,Repair.contacts,
    fun z => c.symmetric z x]
theorem freeEdges (f : Repair.Free c g (verts A)) : e c g A = 0 := by
  apply List.countP_eq_zero.mpr
  rintro ⟨i,j⟩ h t
  simp only [edges,List.mem_filter,decide_eq_true_eq] at h
  simp only [inside,Bool.and_eq_true] at t
  exact f _ (mem_verts.mpr t.1) _ (mem_verts.mpr t.2) h.2.1.ne h.2.2
theorem shores (bip : Bip c g B) :
    ∃ L R : Mask m, Apart L R ∧ join L R = B ∧
      Repair.Free c g (verts L) ∧ Repair.Free c g (verts R) ∧
      e c g B = cut c g L R ∧ size B = size L + size R ∧
      e c g B ≤ size L * size R := by
  obtain ⟨s,h⟩ := bip
  let side := fun t : Bool => fun i => B i && decide (s i = t)
  have ab : Apart (side false) (side true) := by
    intro i hi
    simp [side] at hi
    simp [side,hi]
  have eq : join (side false) (side true) = B := by
    funext i
    cases hs : s i <;> simp [join,side,hs]
  have free (t : Bool) : Repair.Free c g (verts (side t)) := by
    intro i hi j hj ne e
    simp [side] at hi hj
    exact h i j ne hi.1 hj.1 e (hi.2.trans hj.2.symm)
  have edge := e_join c g ab
  rw [eq,freeEdges (free false),freeEdges (free true),Nat.zero_add] at edge
  exact ⟨_,_,ab,eq,free false,free true,edge,eq ▸ size_join ab,
    edge.symm ▸ cutBound c g ab⟩
theorem addOne (out : B x = false) : Apart B (one x) := by
  intro i hi
  have ne : i ≠ x := fun e => Bool.false_ne_true (out.symm.trans (e ▸ hi))
  simp [one,ne]
theorem outsiderPrice {P : Mask m → Prop} (opt : Optimal c g k P B)
    (out : B x = false) (ok : P (join B (one x))) :
    Repair.contacts c x g (verts B) ≤ k := by
  have cap := extension opt (addOne out) ok
  rw [size_one,Nat.mul_one,cutOne c g out] at cap
  omega
theorem bip_of_parts
    (fa : Repair.Free c g (verts A)) (fb : Repair.Free c g (verts B)) :
    Bip c g (join A B) := by
  refine ⟨A,?_⟩
  intro i j ne hi hj e eq
  simp only [join,Bool.or_eq_true] at hi hj
  by_cases h : A i = true
  · exact fa _ (mem_verts.mpr h) _ (mem_verts.mpr (eq.symm.trans h)) ne e
  · have nj : ¬ A j = true := fun d => h (eq.trans d)
    exact fb _ (mem_verts.mpr (hi.resolve_left h)) _ (mem_verts.mpr (hj.resolve_left nj)) ne e
theorem missFree (fa : Repair.Free c g (verts A))
    (miss : ∀ i ∈ verts A, c.color x i ≠ g) :
    Repair.Free c g (verts (join A (one x))) := by
  intro i hi j hj ne
  simp [join,one] at hi hj
  rcases hi with ha|rfl <;> rcases hj with hb|rfl
  · exact fa _ (mem_verts.mpr ha) _ (mem_verts.mpr hb) ne
  · rw [c.symmetric]; exact miss _ (mem_verts.mpr ha)
  · exact miss _ (mem_verts.mpr hb)
  · contradiction
theorem missedShorePrice (opt : Optimal c g k (Bip c g) (join A B))
    (fa : Repair.Free c g (verts A)) (fb : Repair.Free c g (verts B))
    (out : join A B x = false) (miss : ∀ i ∈ verts B, c.color x i ≠ g) :
    Repair.contacts c x g (verts (join A B)) ≤ k := by
  apply outsiderPrice opt out
  have e : join (join A B) (one x) = join A (join B (one x)) := by
    funext i
    simp [join,Bool.or_assoc]
  rw [e]
  exact bip_of_parts fa (missFree fb miss)
def dropOne (B : Mask m) (x : Vertex m) : Mask m :=
  fun i => B i && decide (i ≠ x)
theorem insidePrice (opt : Optimal c g k (Bip c g) B) (mem : B x = true) :
    k < Repair.contacts c x g (verts (dropOne B x)) := by
  have out : dropOne B x x = false := by simp [dropOne]
  have eq : join (dropOne B x) (one x) = B := by
    funext i
    by_cases h : i = x
    · simp [join,dropOne,one,h,mem]
    · simp [join,dropOne,one,h]
  have hopt : Optimal c g k (Bip c g) (join (dropOne B x) (one x)) := eq.symm ▸ opt
  have strict := bip_deletion hopt (addOne out) (by simp)
  have no : Repair.Free c g (verts (one x)) := by
    rw [verts_one]
    intro i hi j hj ne
    exact False.elim (ne ((List.mem_singleton.mp hi).trans (List.mem_singleton.mp hj).symm))
  rw [size_one,Nat.mul_one,freeEdges no,Nat.zero_add,cutOne c g out] at strict
  exact strict
end Erdos556.Core
end

namespace Erdos556.Repair

theorem sideLawExact [hh : Fact CycleLaws.H1] {m k : ℕ} {c : Coloring m} {g : Color}
    (hk : 4 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1)) : SideLaw c g k := by
  apply hh.out m k hk c.color c.symm _ g
  rintro ⟨f,r,fi,e⟩
  exact avoid ⟨f,r,fun _ _ h => fi h,e⟩

end Erdos556.Repair
section
variable [Fact CycleLaws.H1]

-- Nine
section
namespace Erdos556.Nine
private theorem smallSide (a d : Nat) (pos : 4*(a+d) < a*d)
    : 17 ≤ a+d ∧ 5 ≤ a ∧ 5 ≤ d := by
  by_contra! h
  have low : a+d ≤ 16 ∨ a ≤ 4 ∨ d ≤ 4 := by omega
  rcases low with e|e|e
  · have sq : 4*(a*d) ≤ (a+d)*(a+d) := by
      rcases Nat.le_total a d with t|t
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w a]
        omega
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w d]
        omega
    have bd := Nat.mul_le_mul_left (a+d) e
    omega
  · have bd := Nat.mul_le_mul_right d e
    omega
  · have bd := Nat.mul_le_mul_left a e
    omega
open Core Repair
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
variable {x y a d : Vertex 33}
def outside (B : Mask 33) : Mask 33 := fun i => !B i
theorem outside_count (B : Mask 33) : size B + size (outside B) = 33 := by
  have ap : Apart B (outside B) := by intro i h; simp [outside,h]
  have e : join B (outside B) = whole 33 := by
    funext i
    cases h : B i <;> simp [join,whole,outside,h]
  rw [← size_join ap,e]
  unfold whole size
  rw [List.countP_true,List.length_finRange]
structure Setup (c : Coloring 33) (g : Color) (B L R : Mask 33) : Prop where
  dense : 176 ≤ e c g (whole 33)
  target : 44 ≤ phi c g 4 (whole 33)
  opt : Optimal c g 4 (Bip c g) B
  ap : Apart L R
  union : join L R = B
  fl : Free c g (verts L)
  fr : Free c g (verts R)
  el : e c g B = cut c g L R
  split : size B = size L + size R
  bound : e c g B ≤ size L * size R
  strict : 0 < size B → 4 * size B < e c g B
  degree : ∀ i ∈ verts B, 5 ≤ contacts c i g (verts (dropOne B i))
  range : size B = 0 ∨ (17 ≤ size B ∧ 5 ≤ size L ∧ 5 ≤ size R)
theorem setup (c : Coloring 33) : ∃ g B L R, Setup c g B L R := by
  obtain ⟨g,B,de,t,opt,pos⟩ := Core.nine c
  obtain ⟨L,R,ap,u,fl,fr,el,s,bd⟩ := shores opt.ok
  refine ⟨g,B,L,R,de,t,opt,ap,u,fl,fr,el,s,bd,pos,
    fun _ hi => insidePrice opt (mem_verts.mp hi),?_⟩
  by_cases empty : size B = 0
  · exact .inl empty
  · have pr := pos (by omega)
    rw [s] at pr ⊢
    exact .inr (smallSide _ _ (lt_of_lt_of_le pr bd))
def Even14 (c : Coloring 33) (g : Color) : Prop :=
  SideLaw c g 4
theorem Setup.sizeBounds (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (even : Even14 c g) : size L ≤ 16 ∧ size R ≤ 16 ∧ size B ≤ 32 := by
  have law := even
  have l := (sideBound (by decide) avoid law (distinctVerts L) h.fl).1
  have r := (sideBound (by decide) avoid law (distinctVerts R) h.fr).1
  rw [verts_length] at l r
  have sum := h.split
  omega
def PathOn (c : Coloring 33) (g : Color) (B : Mask 33) (a d : Vertex 33)
    (q : Nat) : Prop :=
  ∃ P : List (Vertex 33), P.Nodup ∧ P ⊆ verts B ∧ P.length = q ∧
    P.head? = some a ∧ P.getLast? = some d ∧ P.IsChain (fun i j => c.color i j = g)
theorem closeEar {q : Nat} (path : PathOn c g B a d q)
    {W : List (Vertex 33)} (nd : W.Nodup) (out : ∀ i ∈ W, B i = false)
    (len : q + W.length = 9) (fst : W.head? = some x) (lst : W.getLast? = some y)
    (inside : W.IsChain (fun i j => c.color i j = g))
    (cx : c.color d x = g) (cy : c.color y a = g) : HasMonoCycle c 9 := by
  obtain ⟨P,np,s,lp,hp,tp,cp⟩ := path
  have sep : ∀ i ∈ P, ∀ j ∈ W, i ≠ j := by
    intro i hi j hj e
    subst j
    exact Bool.false_ne_true ((out i hj).symm.trans (mem_verts.mp (s hi)))
  have du := List.nodup_append.mpr ⟨np,nd,sep⟩
  have le : (P ++ W).length = 9 := by rw [List.length_append,lp,len]
  have chain : (P ++ W).IsChain (fun i j => c.color i j = g) :=
    List.isChain_append.mpr ⟨cp,inside,by simpa [tp,fst] using cx⟩
  have pn : P ≠ [] := by intro e; simp [e] at hp
  have wn : W ≠ [] := by intro e; simp [e] at fst
  have cl : Clique c g [y,a] := by
    intro i hi j hj ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · contradiction
    · exact cy
    · exact (c.symmetric _ _).trans cy
    · contradiction
  rw [List.head?_eq_some_head pn,Option.some.injEq] at hp
  rw [List.getLast?_eq_some_getLast wn,Option.some.injEq] at lst
  rw [←le]
  exact closeChunk cl du (by omega)
    ⟨by simp [pn],by rw [List.head_append_of_ne_nil pn,hp]; simp,
      by rw [List.getLast_append_of_ne_nil _ wn,lst]; simp,chain⟩
def Opposite (c : Coloring 33) (g : Color) (B L R : Mask 33) : Prop :=
  ∀ a ∈ verts L, ∀ d ∈ verts R, PathOn c g B a d 8
def Same (c : Coloring 33) (g : Color) (B L : Mask 33) : Prop :=
  ∀ a ∈ verts L, ∀ d ∈ verts L, a ≠ d → PathOn c g B a d 7
def Miss (c : Coloring 33) (g : Color) (x : Vertex 33) (L : Mask 33) : Prop :=
  ∀ a ∈ verts L, c.color x a ≠ g
theorem oneSide (avoid : ¬ HasMonoCycle c 9) (opp : Opposite c g B L R)
    (out : B x = false) : Miss c g x L ∨ Miss c g x R := by
  by_contra! bad
  unfold Miss at bad
  push Not at bad
  obtain ⟨⟨a,ha,e⟩,⟨d,hd,t⟩⟩ := bad
  exact avoid (closeEar (W := [x]) (opp a ha d hd) (by simp)
    (by simpa) rfl rfl rfl (by simp) ((c.symmetric _ _).trans t) e)
theorem Setup.price (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (opp : Opposite c g B L R) (out : B x = false) : contacts c x g (verts B) ≤ 4 := by
  rcases oneSide avoid opp out with miss|miss
  · have swap : join R L = B := by
      rw [←h.union]
      funext i
      simp [join,Bool.or_comm]
    rw [←swap] at out ⊢
    exact missedShorePrice (swap.symm ▸ h.opt) h.fr h.fl out miss
  · rw [←h.union] at out ⊢
    exact missedShorePrice (h.union.symm ▸ h.opt) h.fl h.fr out miss
theorem separated (avoid : ¬ HasMonoCycle c 9) (same : Same c g B L)
    (ox : B x = false) (oy : B y = false) (xy : x ≠ y)
    (ha : a ∈ verts L) (hd : d ∈ verts L) (ad : a ≠ d)
    (xa : c.color x a = g) (yd : c.color y d = g) : c.color x y ≠ g := by
  intro eq
  apply avoid
  refine closeEar (W := [y,x]) (x := y) (y := x) (same a ha d hd ad) (by simp [xy.symm])
    ?_ rfl rfl rfl ?_ ((c.symmetric _ _).trans yd) xa
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> assumption
  · simp [List.isChain_cons_cons,(c.symmetric y x).trans eq]
variable {X T : List (Vertex 33)}
private theorem two {x : Vertex 33} (big : 2 ≤ contacts c x g (verts L)) (a : Vertex 33) :
    ∃ d ∈ verts L, a ≠ d ∧ c.color x d = g := by
  let p := fun i => decide (c.color x i = g)
  by_contra! bad
  have sub : (verts L).filter p ⊆ [a] := by
    intro i hi
    obtain ⟨t,e⟩ := List.mem_filter.mp hi
    have eq : a = i := by
      by_contra n
      exact bad i t n (of_decide_eq_true e)
    simp [eq]
  have h := ((distinctVerts L).filter p).length_le_of_subset sub
  simp only [List.length_singleton] at h
  rw [contacts,List.countP_eq_length_filter] at big
  change 2 ≤ (List.filter p (verts L)).length at big
  omega
theorem freeMany (avoid : ¬ HasMonoCycle c 9) (same : Same c g B L)
    (single : ∀ x ∈ X, Miss c g x L ∨ Miss c g x R)
    (fr : Free c g (verts R))
    (outs : ∀ x ∈ X, B x = false)
    (many : ∀ x ∈ X, 2 ≤ contacts c x g (verts L)) :
    Free c g (X ++ verts R) := by
  have sees : ∀ x ∈ X, ∃ a ∈ verts L, c.color x a = g := by
    intro x hx
    have h := many x hx
    obtain ⟨a,ha,e⟩ := List.countP_pos_iff.mp
      (show 0 < contacts c x g (verts L) by omega)
    exact ⟨a,ha,of_decide_eq_true e⟩
  have miss : ∀ x ∈ X, Miss c g x R := by
    intro x hx
    obtain ⟨a,ha,e⟩ := sees x hx
    exact (single _ hx).resolve_left (fun t => t _ ha e)
  intro x hx y hy ne
  rcases List.mem_append.mp hx with xx|xr <;> rcases List.mem_append.mp hy with yx|yr
  · obtain ⟨a,ha,e⟩ := sees x xx
    obtain ⟨d,hd,n,t⟩ := two (many y yx) a
    exact separated avoid same (outs _ xx) (outs _ yx) ne ha hd n e t
  · exact miss x xx y yr
  · rw [c.symmetric]; exact miss y yx x xr
  · exact fr x xr y yr ne
private theorem limit (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (nd : X.Nodup) (free : Free c g X) : X.length ≤ 16 :=
  (sideBound (by decide) avoid law nd free).1
theorem extendedTest (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (same : Same c g B L) (fr : Free c g (verts R))
    (single : ∀ x ∈ X, Miss c g x L ∨ Miss c g x R)
    (outs : ∀ x ∈ X, B x = false)
    (nr : (X ++ verts R).Nodup)
    (nt : (X ++ T).Nodup) (ft : Free c g T)
    (large : 14 ≤ T.length) (total : T.length + X.length + size R = 33)
    (loss : ∀ x ∈ X, contacts c x g T ≤ contacts c x g (verts L) + 1) :
    False := by
  have maxT := limit avoid law (List.nodup_append.mp nt).2.1 ft
  have structOn := (sideBound (by decide) avoid law (List.nodup_append.mp nt).2.1 ft).2
  have cap := sideCapacity (by decide : 2 ≤ 4) avoid nt structOn
  let p := demand c g 4 T
  let U := X.filter (fun x => !p x)
  have sub : U ⊆ X := fun _ h => (List.mem_filter.mp h).1
  have many : ∀ x ∈ U, 2 ≤ contacts c x g (verts L) := by
    intro x hx
    have h := (List.mem_filter.mp hx).2
    have e := loss x (sub hx)
    simp [p,demand] at h
    omega
  have free := freeMany avoid same (fun x hx => single x (sub hx)) fr
    (fun x hx => outs x (sub hx)) many
  obtain ⟨nx,dr,sep⟩ := List.nodup_append.mp nr
  have nd : (U ++ verts R).Nodup := List.nodup_append.mpr
    ⟨nx.filter _,dr,fun x hx => sep x (sub hx)⟩
  have bound := limit avoid law nd free
  have part : X.countP p + U.length = X.length := by
    rw [List.countP_eq_length_filter]
    simpa only [List.length_append] using (List.filter_append_perm p X).length_eq
  rw [List.length_append,verts_length] at bound
  change X.countP p ≤ 4*4 - T.length at cap
  omega
private theorem outsideDisjoint (sub : ∀ i, L i = true → B i = true) :
    (verts (outside B) ++ verts L).Nodup := by
  refine List.nodup_append.mpr ⟨distinctVerts _,distinctVerts _,?_⟩
  intro i hi j hj e
  subst j
  simp [outside,sub i (mem_verts.mp hj)] at hi
private theorem bound13 (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (same : Same c g B L) (fl : Free c g (verts L)) (fr : Free c g (verts R))
    (sl : ∀ i, L i = true → B i = true) (sr : ∀ i, R i = true → B i = true)
    (sum : size B = size L + size R)
    (single : ∀ x, B x = false → Miss c g x L ∨ Miss c g x R) :
    size L ≤ 13 ∧ (size L = 13 → ∀ x, B x = false → ¬Miss c g x L) := by
  let O := verts (outside B)
  have out : ∀ i ∈ O, B i = false := by simp [O,outside]
  have nr := outsideDisjoint sr
  have nl := outsideDisjoint sl
  have len : O.length + size B = 33 := by
    rw [show O.length = size (outside B) from verts_length _]
    have := outside_count B
    omega
  constructor
  · by_contra! h
    exact extendedTest avoid law same fr (fun i hi => single i (out i hi)) out nr nl fl
      (by rw [verts_length]; omega) (by rw [verts_length]; change size L + O.length + _ = _; omega)
      (by intros; omega)
  · intro h x hx miss
    have mx : x ∈ O := by simp [O,outside,hx]
    have p := List.perm_cons_erase mx
    let X := O.erase x
    have nd : (X ++ (x :: verts L)).Nodup := by
      have t : (x :: (X ++ verts L)).Nodup := (p.append_right (verts L)).nodup nl
      exact List.perm_middle.symm.nodup t
    have sub : X ⊆ O := List.erase_subset
    obtain ⟨no,dr,sep⟩ := List.nodup_append.mp nr
    have nR : (X ++ verts R).Nodup := List.nodup_append.mpr
      ⟨no.erase x,dr,fun i hi => sep i (sub hi)⟩
    have free : Free c g (x :: verts L) := by
      intro a ha d hd ne
      rcases List.mem_cons.mp ha with e|ha' <;> rcases List.mem_cons.mp hd with t|hd'
      · exact False.elim (ne (e.trans t.symm))
      · rw [e]; exact miss _ hd'
      · rw [t,c.symmetric]; exact miss _ ha'
      · exact fl _ ha' _ hd' ne
    refine extendedTest avoid law same fr (fun i hi => single i (out i (sub hi)))
      (fun i hi => out i (sub hi)) nR nd free (by simp [h]) ?_ ?_
    · simp only [List.length_cons,verts_length,X,List.length_erase_of_mem mx]
      have := List.length_pos_of_mem mx
      omega
    · intro i _
      unfold contacts
      rw [List.countP_cons]
      split <;> omega
private theorem cliqueOfMiss (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fr : Free c g (verts R)) (r : size R = 12)
    (nd : (X ++ verts R).Nodup) (sz : X.length = 8)
    (miss : ∀ x ∈ X, Miss c g x R) : Clique c g X := by
  intro x hx y hy ne
  by_contra bad
  have hy' : y ∈ X.erase x := (List.mem_erase_of_ne ne.symm).mpr hy
  let U := (X.erase x).erase y
  let W := x :: y :: verts R
  have sub : U ⊆ X := fun _ h => List.mem_of_mem_erase (List.mem_of_mem_erase h)
  have p : X.Perm (x :: y :: U) :=
    (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x)
  have n : (U ++ W).Nodup := by
    have t : (x :: y :: (U ++ verts R)).Nodup := (p.append_right _).nodup nd
    exact List.perm_middle.symm.nodup ((List.perm_middle.symm.cons x).nodup t)
  have free : Free c g W := by
    intro i hi j hj e
    simp only [W,List.mem_cons] at hi hj
    rcases hi with rfl|rfl|hi' <;> rcases hj with rfl|rfl|hj'
    · contradiction
    · exact bad
    · exact miss _ hx _ hj'
    · rw [c.symmetric]; exact bad
    · contradiction
    · exact miss _ hy _ hj'
    · rw [c.symmetric]; exact miss _ hx _ hi'
    · rw [c.symmetric]; exact miss _ hy _ hi'
    · exact fr _ hi' _ hj' e
  have size : W.length = 14 := by simp [W,r]
  have cap := sideCapacity (by decide : 2 ≤ 4) avoid n
    (sideBound (by decide) avoid law (List.nodup_append.mp n).2.1 free).2
  have all : U.countP (demand c g 4 W) = U.length := by
    apply List.countP_eq_length.mpr
    intro i hi
    have z : contacts c i g (verts R) = 0 :=
      List.countP_eq_zero.mpr (fun a ha e => miss i (sub hi) a ha (of_decide_eq_true e))
    have low : contacts c i g W ≤ 2 := by
      unfold contacts at z
      simp only [W,contacts,List.countP_cons,z]
      split_ifs <;> omega
    simp only [demand,decide_eq_true_eq,size]
    omega
  have lu := p.length_eq
  rw [List.length_cons,List.length_cons] at lu
  omega
private theorem impossiblePair (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (same : Same c g B L) (fr : Free c g (verts R)) (r : size R = 12)
    (sl : ∀ i, L i = true → B i = true) (sr : ∀ i, R i = true → B i = true)
    (count : size B = 25)
    (single : ∀ x, B x = false → Miss c g x L ∨ Miss c g x R)
    (all : ∀ x, B x = false → ¬Miss c g x L) : False := by
  let X := verts (outside B)
  have out : ∀ i ∈ X, B i = false := by simp [X,outside]
  have len : X.length = 8 := by
    rw [show X.length = size (outside B) from verts_length _]
    have := outside_count B
    omega
  have hit : ∀ i ∈ X, ∃ a ∈ verts L, c.color i a = g := by
    intro i hi
    have h := all i (out i hi)
    unfold Miss at h
    push Not at h
    exact h
  have cl := cliqueOfMiss avoid law fr r (outsideDisjoint sr) len
    (fun i hi => (single i (out i hi)).resolve_left (all i (out i hi)))
  let x := X[0]'(by omega)
  have mx : x ∈ X := List.getElem_mem _
  obtain ⟨a,ha,e⟩ := hit x mx
  have common : ∀ y ∈ X, c.color y a = g := by
    intro y hy
    by_cases t : x = y
    · exact t ▸ e
    obtain ⟨d,hd,j⟩ := hit y hy
    by_cases u : a = d
    · exact u.symm ▸ j
    exact False.elim (separated avoid same (out x mx) (out y hy)
      t ha hd u e j (cl x mx y hy t))
  have no : a ∉ X := fun h => Bool.false_ne_true
    ((out a h).symm.trans (sl a (mem_verts.mp ha)))
  have ca : Clique c g (a :: X) := by
    intro i hi j hj ne
    rcases List.mem_cons.mp hi with rfl|hi' <;> rcases List.mem_cons.mp hj with rfl|hj'
    · contradiction
    · rw [c.symmetric]; exact common _ hj'
    · exact common _ hi'
    · exact cl _ hi' _ hj' ne
  exact avoid (cliqueCycle ca (List.nodup_cons.mpr ⟨no,distinctVerts _⟩)
    (by decide) (by rw [List.length_cons,len]))
theorem Setup.enhanced (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (even : Even14 c g) (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R) :
    size B ≤ 24 ∧ size L ≤ 13 ∧ size R ≤ 13 ∧
      (size L = 13 → ∀ x, B x = false → ¬Miss c g x L) ∧
      (size R = 13 → ∀ x, B x = false → ¬Miss c g x R) := by
  have law := even
  have sl : ∀ i, L i = true → B i = true := by
    intro i hi
    rw [←h.union]
    simp [join,hi]
  have sr : ∀ i, R i = true → B i = true := by
    intro i hi
    rw [←h.union]
    simp [join,hi]
  have single := fun x hx => oneSide (x := x) avoid opp hx
  have flip := fun x hx => (single x hx).symm
  have sum := h.split
  obtain ⟨l,hl⟩ := bound13 avoid law left h.fl h.fr sl sr sum single
  obtain ⟨r,hr⟩ := bound13 avoid law right h.fr h.fl sr sl (by omega) flip
  refine ⟨?_,l,r,hl,hr⟩
  by_contra! bad
  have both : ¬ (size L = 13 ∧ size R = 13) := by
    intro e
    have len := outside_count B
    have pos : 0 < (verts (outside B)).length := by rw [verts_length]; omega
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos pos
    have out : B x = false := by simpa [outside] using hx
    exact (single x out).elim (hl e.1 x out) (hr e.2 x out)
  by_cases e : size L = 13
  · exact impossiblePair avoid law left h.fr (by omega) sl sr (by omega) single (hl e)
  · exact impossiblePair avoid law right h.fl (by omega) sr sl (by omega) flip (hr (by omega))
end Erdos556.Nine
end

-- GraphPartition
section
namespace Erdos556
variable {m : Nat}
def IsCompletePartition (G : Color → SimpleGraph (Vertex m)) : Prop :=
  ⊤ = (⨆ k, G k) ∧ Pairwise (fun k l => Disjoint (G k) (G l))
theorem Coloring.isCompletePartition (c : Coloring m) : IsCompletePartition c.colourGraph := by
  constructor
  · apply SimpleGraph.ext
    funext x y
    apply propext
    rw [SimpleGraph.top_adj, SimpleGraph.iSup_adj]
    exact ⟨fun h => ⟨c.color x y, h, rfl⟩, fun ⟨_, h⟩ => h.1⟩
  · intro k l hkl
    apply SimpleGraph.disjoint_left.mpr
    intro x y hk hl
    exact hkl (hk.2.symm.trans hl.2)
end Erdos556
end

-- PPDCExist
section
namespace Erdos556.PPDC.Dual
open Finset
variable {V : Type}
structure Price (V : Type) where
  b : V → ℤ
  e : V → V → ℤ
  symm : ∀ u v, e u v = e v u
variable (P : Price V)
def term (f : V → ℤ) (o : Option V) : ℤ := o.elim 0 f
def links (e : V → V → ℤ) : List V → ℤ
  | [] => 0
  | x :: l => term (e x) l.head? + links e l
def value (p : List V) : ℤ :=
  term P.b p.head? + links P.e p + term P.b p.getLast?
def wing (v : V) (p : List V) : ℤ :=
  term (P.e v) p.head? + links P.e p + P.b (p.getLast?.getD v)
lemma links_snoc (l : List V) (v : V) :
    links P.e (l ++ [v]) = links P.e l + term (P.e v) l.getLast? := by
  induction l with
  | nil => simp [links, term]
  | cons a l ih =>
    cases l with
    | nil => simp [links, term, P.symm a v]
    | cons b l =>
      rw [List.cons_append, links, ih, links.eq_2 P.e a (b :: l)]
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]; omega
lemma links_reverse (l : List V) : links P.e l.reverse = links P.e l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, links_snoc, ih, List.getLast?_reverse, links, add_comm]
lemma links_split (a b : List V) (v : V) :
    links P.e (a ++ v :: b) = links P.e a + term (P.e v) a.getLast? + links P.e (v :: b) := by
  induction a with
  | nil => simp [links, term]
  | cons x a ih =>
    cases a with
    | nil => simp [links, term, P.symm x v]
    | cons y a =>
      rw [List.cons_append, links, ih, links.eq_2 P.e x (y :: a)]
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]; omega
lemma split_value (a b : List V) (v : V) :
    value P (a.reverse ++ v :: b) = wing P v a + wing P v b := by
  unfold value wing
  rw [links_split, links_reverse, List.getLast?_reverse, links.eq_2 P.e v b]
  have h : term P.b (a.reverse ++ v :: b).head? = P.b (a.getLast?.getD v) := by
    rw [List.head?_append, List.head?_reverse]; cases a.getLast? <;> rfl
  have k : term P.b (a.reverse ++ v :: b).getLast? = P.b (b.getLast?.getD v) := by
    simp [List.getLast?_append, List.getLast?_cons, term]
  rw [h,k]; omega
lemma value_reverse (l : List V) : value P l.reverse = value P l := by
  unfold value
  rw [links_reverse, List.head?_reverse, List.getLast?_reverse]; omega
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
def gain (v x : V) : ℤ := if G.Adj v x then max 0 (P.b v + P.e v x - P.b x) else 0
def shift (v : V) : Price V where
  b x := 2 * P.b x + gain P G v x
  e x y := 2 * P.e x y - (if x = v then gain P G v y else 0) -
    (if y = v then gain P G v x else 0)
  symm x y := by rw [P.symm x y]; omega
lemma links_shift (v : V) {p : List V} (h : v ∉ p) :
    links (shift P G v).e p = 2 * links P.e p := by
  induction p with
  | nil => simp [links]
  | cons a p ih =>
    simp only [List.mem_cons, not_or] at h
    rw [links, links, ih h.2]
    cases p with
    | nil => simp [term]
    | cons b p =>
      have ha : a ≠ v := Ne.symm h.1
      have hb : b ≠ v := fun t => h.2 (by simp [t])
      simp only [List.head?_cons, term, Option.elim_some, shift, if_neg ha, if_neg hb]
      omega
lemma wing_shift (v : V) (a : List V) (h : v ∉ a) (c : (v :: a).IsChain G.Adj) :
    ∃ z : List V, z.Perm a ∧ (v :: z).IsChain G.Adj ∧
      wing (shift P G v) v a ≤ 2 * wing P v z := by
  cases a with
  | nil =>
    refine ⟨[], .refl _, c, ?_⟩
    simp [wing, shift, gain, links, term]
  | cons x l =>
    let y := (l.getLast?).getD x
    have hx : x ≠ v := fun e => h (by simp [e])
    have eq : wing (shift P G v) v (x :: l) =
        2 * wing P v (x :: l) + gain P G v y - gain P G v x := by
      unfold wing
      rw [links_shift P G v h]
      simp only [List.head?_cons, List.getLast?_cons, Option.getD_some, term, Option.elim_some,
        shift, if_neg hx]
      dsimp [y]; omega
    by_cases d : gain P G v y ≤ gain P G v x
    · exact ⟨x :: l, .refl _, c, by omega⟩
    have hp : G.Adj v y := by
      by_contra hh
      simp only [gain, if_neg hh, if_pos c.rel] at d
      omega
    have e : wing P v (x :: l).reverse =
        wing P v (x :: l) + (P.b v + P.e v y - P.b y) - (P.b v + P.e v x - P.b x) := by
      unfold wing
      rw [links_reverse, List.getLast?_reverse, List.head?_reverse]
      simp only [List.getLast?_cons, List.head?_cons, Option.getD_some, term, Option.elim_some]
      dsimp [y]; omega
    refine ⟨(x :: l).reverse, List.reverse_perm _, ?_, ?_⟩
    · apply List.IsChain.cons
      · rw [List.isChain_reverse]
        exact List.IsChain.imp (fun {_ _} h' => h'.symm) (List.isChain_cons_cons.mp c).2
      · simpa [List.head?_reverse, List.getLast?_cons, y] using hp
    · simp only [gain, if_pos hp, if_pos c.rel] at d eq
      omega
def capped (L : ℤ) := ∀ p : List V, p.Nodup → p.IsChain G.Adj → value P p ≤ L
omit [DecidableRel G.Adj] [DecidableEq V] in
lemma split_chain (a b : List V) (v : V) :
    (a.reverse ++ v :: b).IsChain G.Adj ↔
      (v :: a).IsChain G.Adj ∧ (v :: b).IsChain G.Adj := by
  rw [List.isChain_append, List.isChain_reverse, List.getLast?_reverse, List.head?_cons]
  constructor
  · rintro ⟨ha,hb,e⟩
    refine ⟨List.IsChain.cons (ha.imp (fun {_ _} k => k.symm)) ?_,hb⟩
    exact fun y hy => (e y hy v rfl).symm
  · rintro ⟨ha,hb⟩
    refine ⟨List.IsChain.imp (fun {_ _} k => k.symm)
      (show a.IsChain G.Adj from ha.tail), hb, ?_⟩
    intro x hx y hy
    change some v = some y at hy
    obtain rfl := Option.some.inj hy
    cases a with
    | nil => contradiction
    | cons z l =>
      change some z = some x at hx
      obtain rfl := Option.some.inj hx
      exact ha.rel.symm
omit [DecidableEq V] in
lemma first_gain (v : V) {L : ℤ} (hb : capped P G L) (l : List V)
    (nd : l.Nodup) (hc : l.IsChain G.Adj) (hf : v ∉ l) :
    value P l + term (gain P G v) l.head? ≤ L := by
  have old := hb l nd hc
  cases l with
  | nil => simpa [term] using old
  | cons x xs =>
    by_cases adj : G.Adj v x
    · have he := hb (v :: x :: xs) (List.nodup_cons.mpr ⟨hf,nd⟩)
        (List.isChain_cons_cons.mpr ⟨adj,hc⟩)
      unfold value at he old ⊢
      rw [links] at he
      simp only [List.head?_cons, List.getLast?_cons_cons, term, Option.elim_some, gain,
        if_pos adj] at he old ⊢
      omega
    · simpa [gain, term, adj] using old
lemma cap_shift (v : V) {L : ℤ} (hb : capped P G L) :
    capped (shift P G v) G (2 * L) := by
  intro p nd hc
  by_cases hv : v ∈ p
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem hv
    rw [← List.reverse_reverse a] at nd hc ⊢
    have ha := (List.nodup_append.mp nd).2.2
    have h1 : v ∉ a.reverse := fun h => ha v (by simpa using h) v (by simp) rfl
    have h2 : v ∉ b := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    obtain ⟨c,d⟩ := (split_chain G a.reverse b v).mp hc
    obtain ⟨x,hx,cx,ex⟩ := wing_shift P G v a.reverse h1 c
    obtain ⟨y,hy,cy,ey⟩ := wing_shift P G v b h2 d
    have perm : (x.reverse ++ v :: y).Perm (a.reverse.reverse ++ v :: b) :=
      ((List.reverse_perm x).trans (hx.trans (List.reverse_perm a.reverse).symm)).append (hy.cons v)
    have h := hb _ (perm.nodup_iff.mpr nd) ((split_chain G x y v).mpr ⟨cx,cy⟩)
    rw [split_value] at h ⊢
    omega
  · have first := first_gain P G v hb p nd hc hv
    have last := first_gain P G v hb p.reverse (List.nodup_reverse.mpr nd)
      (List.isChain_reverse.mpr (hc.imp (fun {_ _} k => k.symm)))
      (by simpa using hv)
    rw [value_reverse, List.head?_reverse] at last
    have mult (o : Option V) : term (shift P G v).b o =
        2 * term P.b o + term (gain P G v) o := by
      cases o <;> simp [term,shift]
    unfold value at first last ⊢
    rw [mult,mult,links_shift P G v hv]
    omega
lemma edge_drop {v w : V} (h : G.Adj v w) :
    (shift (shift P G v) G w).e v w ≤ 0 := by
  have e := P.symm v w
  have hv := h.ne
  have hw := hv.symm
  simp only [shift, gain, if_pos h, if_pos h.symm, if_neg hv, if_neg hw,
    G.loopless.irrefl, ↓reduceIte]
  omega
variable [Fintype V]
def score : ℤ := (∑ x, 2 * P.b x) + ∑ x, ∑ y, if G.Adj x y then P.e x y else 0
lemma score_shift (v : V) : score (shift P G v) G = 2 * score P G := by
  have id (x y : V) : (if G.Adj x y then (shift P G v).e x y else 0) =
      2 * (if G.Adj x y then P.e x y else 0) -
        (if x = v then gain P G v y else 0) -
        (if y = v then gain P G v x else 0) := by
    by_cases h : G.Adj x y
    · simp [shift,h]
    by_cases a : x = v
    · subst x; simp [gain,h]
    by_cases b : y = v
    · subst y
      have hn : ¬G.Adj v x := fun t => h t.symm
      simp [gain,h,hn,a]
    simp [h,a,b]
  have su : (∑ x, ∑ y, if x = v then gain P G v y else 0) =
      ∑ x, gain P G v x := by rw [sum_comm]; simp
  have st : (∑ x, ∑ y, if y = v then gain P G v x else 0) =
      ∑ x, gain P G v x := by simp
  unfold score
  simp only [id, sum_sub_distrib, su, st, ← mul_sum]
  simp only [shift, sum_add_distrib, ← mul_sum]
  omega
omit [DecidableEq V] in
lemma score_delete {v w : V} (h : P.e v w ≤ 0)
    [DecidableRel (G.deleteEdges {s(v,w)}).Adj] :
    score P G ≤ score P (G.deleteEdges {s(v,w)}) := by
  unfold score
  apply add_le_add_right
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases a : G.Adj x y
  · rw [if_pos a]
    split
    · exact le_rfl
    · rename_i no
      have bad : s(x,y) = s(v,w) := by
        by_contra ne
        exact no (SimpleGraph.deleteEdges_adj.mpr ⟨a,ne⟩)
      rcases Sym2.eq_iff.mp bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · rw [P.symm]; exact h
  · simp [a]
lemma dual_bound (L : ℤ) (hb : capped P G L) :
    score P G ≤ L * Fintype.card V := by
  classical
  induction hk : G.edgeFinset.card using Nat.strongRecOn generalizing G P L with
  | ind k ih =>
    by_cases he : ∃ v w, G.Adj v w
    · obtain ⟨v,w,h⟩ := he
      let H := G.deleteEdges {s(v,w)}
      have hl : H < G := by
        refine lt_of_le_not_ge (SimpleGraph.deleteEdges_le _) (fun rev => ?_)
        exact (SimpleGraph.deleteEdges_adj.mp (rev h)).2 rfl
      have sh : H.edgeFinset.card < k := by
        rw [← hk]
        exact Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr hl)
      let Q := shift (shift P G v) G w
      have cap : capped Q H (2 * (2 * L)) := by
        intro p nd ch
        exact cap_shift _ G w (cap_shift P G v hb) p nd
          (ch.imp (fun {_ _} t => hl.le t))
      have step := ih H.edgeFinset.card sh Q H _ cap rfl
      have le := score_delete Q G (edge_drop P G h)
      change score Q G ≤ score Q H at le
      have eq : score Q G = 2 * (2 * score P G) := by
        unfold Q
        rw [score_shift, score_shift]
      rw [mul_assoc, mul_assoc] at step
      omega
    · have no (a b : V) : ¬ G.Adj a b := fun t => he ⟨_,_,t⟩
      have hv (a : V) : 2 * P.b a ≤ L := by
        have := hb [a] (by simp) (by simp)
        simpa [value, links, term, two_mul] using this
      simp only [score, if_neg (no _ _), Finset.sum_const_zero, add_zero]
      calc
        _ ≤ ∑ _ : V, L := Finset.sum_le_sum fun a _ => hv a
        _ = _ := by simp [mul_comm]
def pricing (w : V → ℕ) : Price V where
  b x := w x
  e x y := (w x : ℤ) + w y
  symm _ _ := add_comm _ _
omit [DecidableEq V] [Fintype V] in
lemma value_pricing (w : V → ℕ) (p : List V) :
    value (pricing w) p = 2 * ((p.map w).sum : ℤ) := by
  induction p with
  | nil => simp [value, links, term]
  | cons a p ih =>
    cases p with
    | nil => simp [value, links, term, pricing, two_mul]
    | cons b p =>
      unfold value at ih ⊢
      rw [links]
      simp only [List.head?_cons, List.getLast?_cons_cons, term, Option.elim_some, pricing,
        List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
      omega
omit [DecidableEq V] in
lemma score_pricing (w : V → ℕ) :
    score (pricing w) G = 2 * ((∑ x, w x * (G.degree x + 1)) : ℕ) := by
  have sym :
      (∑ x, ∑ y, if G.Adj x y then (w y : ℤ) else 0) =
      (∑ x, ∑ y, if G.Adj x y then (w x : ℤ) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      if_congr (G.adj_comm y x) rfl rfl
  have rows (x : V) : (∑ y, if G.Adj x y then (w x : ℤ) else 0) =
      (w x : ℤ) * (G.degree x : ℤ) := by
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
  have spl (x y : V) :
      (if G.Adj x y then (pricing w).e x y else 0) =
      (if G.Adj x y then (w x : ℤ) else 0) + (if G.Adj x y then (w y : ℤ) else 0) := by
    split <;> simp [pricing]
  unfold score
  simp only [spl, Finset.sum_add_distrib, sym, rows]
  simp only [Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_add, mul_add, mul_one, ← Finset.mul_sum, pricing]
  omega
end Erdos556.PPDC.Dual
namespace Erdos556.PPDC
open Dual
theorem weighted_bound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (l : ℕ)
    (budget : ∀ p : List V, p.Nodup → p.IsChain G.Adj → (p.map w).sum ≤ l) :
    (∑ x, w x * (G.degree x + 1)) ≤ l * Fintype.card V := by
  classical
  have hb : capped (pricing w) G (2 * (l : ℤ)) := by
    intro p nd ch
    rw [value_pricing]
    have := budget p nd ch
    omega
  have bound := dual_bound (pricing w) G _ hb
  rw [score_pricing, mul_assoc, ← Nat.cast_mul] at bound
  omega
end Erdos556.PPDC
end

-- ColourCount
section
namespace Erdos556
variable {m B : Nat}
theorem Coloring.sum_colour_edges (c : Coloring m) :
    (∑ k : Color, (c.colourGraph k).edgeFinset.card) = m.choose 2 := by
  let E := fun k => (c.colourGraph k).edgeFinset
  obtain ⟨cover, separated⟩ := c.isCompletePartition
  have hd : (↑(Finset.univ : Finset Color) : Set Color).PairwiseDisjoint E := by
    intro k _ l _ hkl
    exact SimpleGraph.disjoint_edgeFinset.mpr (separated hkl)
  have hu : Finset.univ.biUnion E = (⊤ : SimpleGraph (Vertex m)).edgeFinset := by
    apply Finset.ext
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rw [cover, SimpleGraph.iSup_adj]
  calc
    _ = (Finset.univ.biUnion E).card := (Finset.card_biUnion hd).symm
    _ = m.choose 2 := by
      rw [hu, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
theorem exists_colour_above (c : Coloring m) (hB : 3 * B < m.choose 2) :
    ∃ k, B < (c.colourGraph k).edgeFinset.card := by
  by_contra h
  apply (not_le.mpr hB)
  rw [← c.sum_colour_edges]
  calc
    _ ≤ ∑ _k : Color, B := Finset.sum_le_sum fun k _ => le_of_not_gt fun hk => h ⟨k, hk⟩
    _ = 3 * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
end Erdos556
end

-- SixBase
section
namespace Erdos556.Six
open Finset
variable {V : Type}
def NoSix (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, ∀ e ∈ U, ∀ f ∈ U,
    [a,b,c,d,e,f].Nodup → G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d e → G.Adj e f → G.Adj f a → False
def NoFive (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A,
    [a,b,c,d,e].Nodup → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → False
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def N (U : Finset V) (v : V) := U.filter (G.Adj v)
def d (U : Finset V) (v : V) : ℕ := (N G U v).card
def Protected (A T : Finset V) : Prop :=
  T ⊆ A ∧ (∑ x ∈ A, d G A x) ≤ 2 * A.card + T.card ∧
  (∀ x ∈ T, N G A x ⊆ T) ∧
  (∀ x ∈ T, d G A x ≤ 3) ∧
  ∀ x ∈ T, ∀ y ∈ A, x ≠ y → ∃ a ∈ A, ∃ b ∈ A,
    [x,y,a,b].Nodup ∧ G.Adj x a ∧ (G.Adj a b ∨ G.Adj y b)
def H (A B : Finset V) := B.filter fun y => 2 ≤ d G A y
def excess (A B : Finset V) := ∑ y ∈ H G A B, (d G A y - 2)
theorem sum_cross_weighted (L R : Finset V) (w : V → ℕ) :
    ∑ x ∈ L, ∑ y ∈ N G R x, w y = ∑ y ∈ R, d G L y * w y := by
  simp only [N, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  change _ = (L.filter (G.Adj y)).card * w y
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun x _ => if_congr (G.adj_comm _ _) rfl rfl
theorem sum_cross (L R : Finset V) :
    ∑ x ∈ L, d G R x = ∑ y ∈ R, d G L y := by
  simpa [d] using sum_cross_weighted G L R (fun _ => 1)
theorem five_free {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {v : V}
    (hv : v ∈ U) (h : NoSix G U) : NoFive G (N G U v) := by
  intro a ha b hb c hc d hd e he nd ab bc cd de
  simp only [N, mem_filter] at ha hb hc hd he
  refine h v hv a ha.1 b hb.1 c hc.1 d hd.1 e he.1 ?_ ha.2 ab bc cd de he.2.symm
  exact List.nodup_cons.mpr ⟨by simp [ha.2.ne, hb.2.ne, hc.2.ne, hd.2.ne, he.2.ne], nd⟩
variable [DecidableEq V]
theorem d_union (L R : Finset V) (x : V) (h : Disjoint L R) :
    d G (L ∪ R) x = d G L x + d G R x := by
  unfold d N
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)
theorem d_cut (U T : Finset V) (x : V) (h : T ⊆ U) :
    d G U x = d G (U \ T) x + d G T x := by
  rw [← d_union _ _ _ _ disjoint_sdiff.symm, sdiff_union_of_subset h]
theorem degrees_cut (G : SimpleGraph V) [DecidableRel G.Adj] (U T : Finset V) (h : T ⊆ U) :
    ∑ x ∈ U, d G U x = ∑ x ∈ U \ T, d G (U \ T) x + ∑ x ∈ T, d G T x +
      2 * ∑ x ∈ T, d G (U \ T) x := by
  rw [← sum_sdiff h]
  simp only [d_cut G U T _ h, sum_add_distrib]
  rw [sum_cross G (U \ T) T]
  omega
end Erdos556.Six
end

-- SixCore
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V]
structure Around (G : SimpleGraph V) [DecidableRel G.Adj] (U A B T : Finset V)
    (v : V) : Prop where
  center : v ∈ U
  near : A = N G U v
  far : B = U \ insert v A
  guard : Protected G A T
  free : NoSix G U
namespace Around
variable {G : SimpleGraph V} [DecidableRel G.Adj] {U A B T : Finset V} {v : V}
    (s : Around G U A B T v)
include s
theorem part : insert v A ⊆ U ∧ v ∉ A ∧ Disjoint (insert v A) B ∧ insert v A ∪ B = U := by
  have h : insert v A ⊆ U := insert_subset s.center (s.near ▸ filter_subset _ _)
  rw [s.far]
  exact ⟨h, by simp [s.near, N], disjoint_sdiff, union_sdiff_of_subset h⟩
theorem cost :
    ∑ x ∈ A, d G U x ≤ 3 * A.card + T.card + B.card + (H G A B).card + excess G A B := by
  have h : H G A B ⊆ B := filter_subset _ _
  have lo : ∑ y ∈ B \ H G A B, d G A y ≤ (B \ H G A B).card := by
    rw [← mul_one (B \ H G A B).card, ← smul_eq_mul]
    apply sum_le_card_nsmul
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    exact Nat.le_of_lt_succ (lt_of_not_ge fun hd => hn (mem_filter.mpr ⟨hy, hd⟩))
  have hi : ∑ y ∈ H G A B, d G A y = 2 * (H G A B).card + excess G A B := by
    unfold excess
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun y hy => (Nat.add_sub_of_le (mem_filter.mp hy).2).symm
  have eq : ∑ x ∈ A, d G U x =
      A.card + ∑ x ∈ A, d G A x + ∑ y ∈ B, d G A y := by
    rw [← s.part.2.2.2, ← sum_cross G A B]
    conv => rhs; lhs; lhs; rw [← mul_one A.card, ← smul_eq_mul, ← sum_const]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have av : G.Adj x v := ((mem_filter.mp (s.near ▸ hx : x ∈ N G U v)).2).symm
    rw [d_union _ _ _ _ s.part.2.2.1]
    simp [d, N, filter_insert, av, s.part.2.1, Nat.add_comm]
  have := card_sdiff_add_card_eq_card h
  have := sum_sdiff (f := d G A) h
  have := s.guard.2.1
  omega
private theorem fromA {x : V} (hx : x ∈ A) : x ∈ U ∧ G.Adj v x :=
  mem_filter.mp (s.near ▸ hx : x ∈ N G U v)
private theorem fromB {r : V} (hr : r ∈ B) :
    r ∈ U ∧ r ≠ v ∧ ∀ x ∈ A, r ≠ x := by
  rw [s.far] at hr
  obtain ⟨hu, h⟩ := mem_sdiff.mp hr
  exact ⟨hu, fun e => h (mem_insert.mpr (.inl e)),
    fun x hx e => h (mem_insert.mpr (.inr (e ▸ hx)))⟩
theorem avoid {r : V} (hr : r ∈ H G A B) : N G A r ⊆ A \ T := by
  obtain ⟨rb, two⟩ := mem_filter.mp hr
  obtain ⟨ru, rv, ra⟩ := s.fromB rb
  intro x hx
  obtain ⟨xa, rx⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨xa, fun xt => ?_⟩
  obtain ⟨y, hy, yx⟩ := exists_mem_ne (s := N G A r) two x
  obtain ⟨ya, ry⟩ := mem_filter.mp hy
  obtain ⟨a, ha, b, hb, nd, xa', ab⟩ := s.guard.2.2.2.2 x xt y ya yx.symm
  obtain ⟨au, va⟩ := s.fromA ha
  obtain ⟨bu, vb⟩ := s.fromA hb
  obtain ⟨xu, vx⟩ := s.fromA xa
  obtain ⟨yu, vy⟩ := s.fromA ya
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at nd
  obtain ⟨⟨xy, xaa, xb⟩, ⟨ya', yb⟩, ab'⟩ := nd
  rcases ab with ab | yb'
  · refine s.free v s.center y yu r ru x xu a au b bu ?_ vy ry.symm rx xa' ab vb.symm
    simp [vx.ne, vy.ne, va.ne, vb.ne, rv.symm, yx, ry.ne.symm, ya', yb,
      ra _ ha, ra _ hb, rx.ne, xaa, xb, ab']
  · refine s.free v s.center a au x xu r ru y yu b bu ?_ va xa'.symm rx.symm ry yb' vb.symm
    simp [vx.ne, vy.ne, va.ne, vb.ne, rv.symm, (Ne.symm xaa), (ra _ ha).symm,
      (Ne.symm ya'), ab', rx.ne.symm, xy, xb, ry.ne, ra _ hb, yb]
theorem separate {r q : V} (hr : r ∈ H G A B) (hq : q ∈ H G A B)
    (rq : r ≠ q) (three : 2 < d G A r) : Disjoint (N G A r) (N G A q) := by
  obtain ⟨ru, rv, ra⟩ := s.fromB (mem_filter.mp hr).1
  obtain ⟨qu, qv, qa⟩ := s.fromB (mem_filter.mp hq).1
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨xa, rx⟩ := mem_filter.mp hx
  have qx := (mem_filter.mp hx').2
  obtain ⟨y, hy, yx⟩ := exists_mem_ne (s := N G A q) (mem_filter.mp hq).2 x
  obtain ⟨ya, qy⟩ := mem_filter.mp hy
  obtain ⟨z, hz, hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x,y}) (t := N G A r) (card_le_two.trans_lt three)
  obtain ⟨za, rz⟩ := mem_filter.mp hz
  simp only [mem_insert, mem_singleton, not_or] at hn
  obtain ⟨xu, vx⟩ := s.fromA xa
  obtain ⟨yu, vy⟩ := s.fromA ya
  obtain ⟨zu, vz⟩ := s.fromA za
  refine s.free v s.center z zu r ru x xu q qu y yu ?_ vz rz.symm rx qx.symm qy vy.symm
  simp [vz.ne, vx.ne, vy.ne, rv.symm, qv.symm, rz.ne.symm, hn.1, (qa _ za).symm,
    hn.2, rx.ne, rq, ra _ ya, qx.ne.symm, yx.symm, qy.ne]
private theorem spend (S : Finset V) (hs : S ⊆ H G A B) (ne : S.Nonempty) :
    2 + ∑ r ∈ S, (d G A r - 2) ≤ (S.biUnion (N G A)).card := by
  induction S using strongInductionOn with
  | _ S ih =>
    by_cases pos : ∃ r ∈ S, 2 < d G A r
    · obtain ⟨r, hr, rd⟩ := pos
      have sub := (erase_subset r S).trans hs
      have dis : Disjoint (N G A r) ((S.erase r).biUnion (N G A)) := by
        rw [disjoint_biUnion_right]
        exact fun q hq => s.separate (hs hr) (sub hq) (mem_erase.mp hq).1.symm rd
      have hu : S.biUnion (N G A) = N G A r ∪ (S.erase r).biUnion (N G A) := by
        rw [← biUnion_insert, insert_erase hr]
      rw [hu, card_union_of_disjoint dis, ← add_sum_erase _ _ hr]
      change _ ≤ d G A r + _
      by_cases rem : (S.erase r).Nonempty
      · have := ih _ (erase_ssubset hr) sub rem
        omega
      · rw [not_nonempty_iff_eq_empty.mp rem, sum_empty]
        omega
    · obtain ⟨r, hr⟩ := ne
      have h0 : ∑ q ∈ S, (d G A q - 2) = 0 :=
        sum_eq_zero fun q hq => Nat.sub_eq_zero_of_le (le_of_not_gt fun h => pos ⟨q,hq,h⟩)
      rw [h0, add_zero]
      exact (mem_filter.mp (hs hr)).2.trans (card_le_card (subset_biUnion_of_mem _ hr))
theorem oneCap (h : (H G A B).card = 1) : 2 + excess G A B + T.card ≤ A.card := by
  have hs := s.spend (H G A B) (Subset.refl _) (card_pos.mp (by omega))
  have sub : (H G A B).biUnion (N G A) ⊆ A \ T :=
    biUnion_subset_iff_forall_subset.mpr fun _ hr => s.avoid hr
  exact (Nat.add_le_add_right (hs.trans (card_le_card sub)) _).trans_eq
    (card_sdiff_add_card_eq_card s.guard.1)
theorem manyCap (h : 2 ≤ (H G A B).card) (p : 0 < excess G A B) :
    4 + excess G A B + T.card ≤ A.card := by
  obtain ⟨r,hr,rd⟩ : ∃ r ∈ H G A B, 2 < d G A r := by
    by_contra hn
    exact p.ne' (sum_eq_zero fun q hq =>
      Nat.sub_eq_zero_of_le (le_of_not_gt fun hd => hn ⟨q,hq,hd⟩))
  let S := (H G A B).erase r
  have sub : S ⊆ H G A B := erase_subset _ _
  have hs := s.spend S sub (card_pos.mp (by unfold S; rw [card_erase_of_mem hr]; omega))
  have dis : Disjoint (N G A r) (S.biUnion (N G A)) := by
    rw [disjoint_biUnion_right]
    exact fun q hq => s.separate hr (sub hq) (mem_erase.mp hq).1.symm rd
  have inc : N G A r ∪ S.biUnion (N G A) ⊆ A \ T :=
    union_subset (s.avoid hr) (biUnion_subset_iff_forall_subset.mpr fun _ hq => s.avoid (sub hq))
  have le := card_le_card inc
  rw [card_union_of_disjoint dis] at le
  change d G A r + _ ≤ _ at le
  have := card_sdiff_add_card_eq_card s.guard.1
  unfold excess
  rw [← add_sum_erase _ _ hr]
  unfold S at *
  omega
end Around
end Erdos556.Six
end

-- P5
section
namespace Erdos556.Six
open Finset
variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}
private def Square (G : SimpleGraph V) (A : Finset V) (x : V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, [x,a,b,c].Nodup ∧
    G.Adj x a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c x
omit [DecidableRel G.Adj] in
private theorem Square.lift {R : Finset V} {x : V} (h : Square G R x) (sub : R ⊆ A) :
    Square G A x := by
  obtain ⟨a,ha,b,hb,c,hc,edges⟩ := h
  exact ⟨a,sub ha,b,sub hb,c,sub hc,edges⟩
omit [DecidableRel G.Adj] in
private theorem NoFive.restrict {R : Finset V} (h : NoFive G A) (sub : R ⊆ A) : NoFive G R :=
  fun a ha b hb c hc d hd e he => h a (sub ha) b (sub hb) c (sub hc) d (sub hd) e (sub he)
variable [DecidableEq V]
private theorem closed {x : V} (free : NoFive G A) (hx : x ∈ A) (sq : Square G A x) :
    (∀ y ∈ N G A x, Square G A y) ∧ d G A x ≤ 3 := by
  obtain ⟨a,ha,b,hb,c,hc,nd,xa,ab,bc,cx⟩ := sq
  have sub : N G A x ⊆ {a,b,c} := by
    intro y hy
    obtain ⟨hy, xy⟩ := mem_filter.mp hy
    by_contra hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    refine free y hy x hx a ha b hb c hc (List.nodup_cons.mpr ⟨?_,nd⟩) xy.symm xa ab bc
    simp [xy.ne.symm, hn.1, hn.2.1, hn.2.2]
  refine ⟨?_, (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_le_two _))⟩
  intro y hy
  have hy' := sub hy
  simp only [mem_insert, mem_singleton] at hy'
  have xb : x ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have ac : a ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
  rcases hy' with rfl | rfl | rfl
  · exact ⟨b,hb,c,hc,x,hx,by simp [ab.ne,ac,xa.ne.symm,bc.ne,xb.symm,cx.ne],
      ab,bc,cx,xa⟩
  · exact ⟨c,hc,x,hx,a,ha,by simp [bc.ne,xb.symm,ab.ne.symm,cx.ne,ac.symm,xa.ne],
      bc,cx,xa,ab⟩
  · exact ⟨x,hx,a,ha,b,hb,by simp [cx.ne,ac.symm,bc.ne.symm,xa.ne,xb,ab.ne],
      cx,xa,ab,bc⟩
omit [DecidableRel G.Adj] in
private theorem guard_pair {x y : V} (sq : Square G A x) (xy : x ≠ y) :
    ∃ a ∈ A, ∃ b ∈ A, [x,y,a,b].Nodup ∧ G.Adj x a ∧ (G.Adj a b ∨ G.Adj y b) := by
  obtain ⟨a,ha,b,hb,c,hc,nd,xa,ab,bc,cx⟩ := sq
  have xb : x ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have ac : a ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
  by_cases ya : y = a
  · subst y
    exact ⟨c,hc,b,hb,by simp [xa.ne, cx.ne.symm, xb, ac, ab.ne, bc.ne.symm],
      cx.symm, .inl bc.symm⟩
  by_cases yb : y = b
  · subst y
    exact ⟨a,ha,c,hc,by simp [xb,xa.ne,cx.ne.symm,ab.ne.symm,bc.ne,ac],xa,.inr bc⟩
  exact ⟨a,ha,b,hb,by simp [xy,xa.ne,xb,ya,yb,ab.ne],xa,.inl ab⟩
private theorem lowCore (free : NoFive G A) (none : ∀ x ∈ A, ¬ Square G A x)
    (lo : ∀ x ∈ A, 2 ≤ d G A x) (x : V) (hx : x ∈ A) : d G A x ≤ 2 := by
  by_contra! big
  obtain ⟨a,ha⟩ := (card_pos (s := N G A x)).mp (by exact lt_trans (by decide : 0 < 2) big)
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  obtain ⟨b,hb,bx⟩ := exists_mem_ne (s := N G A a) (lo a ha) x
  obtain ⟨hb,ab⟩ := mem_filter.mp hb
  obtain ⟨c,hc,hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,b}) (t := N G A x) (card_le_two.trans_lt big)
  obtain ⟨hc,xc⟩ := mem_filter.mp hc
  simp only [mem_insert,mem_singleton,not_or] at hn
  have nb : ¬ G.Adj b c := fun bc => none x hx ⟨a,ha,b,hb,c,hc,
    by simp [xa.ne,bx.symm,xc.ne,ab.ne,Ne.symm hn.1,Ne.symm hn.2],xa,ab,bc,xc.symm⟩
  have xb : G.Adj x b := by
    obtain ⟨z,hz,za⟩ := exists_mem_ne (s := N G A b) (lo b hb) a
    obtain ⟨hz,bz⟩ := mem_filter.mp hz
    by_cases zx : z = x
    · exact zx ▸ bz.symm
    have zc : z ≠ c := fun e => nb (e ▸ bz)
    exact False.elim (free z hz b hb a ha x hx c hc
      (by simp [bz.ne.symm,za,zx,zc,ab.ne.symm,bx,Ne.symm hn.2,xa.ne.symm,Ne.symm hn.1,xc.ne])
      bz.symm ab.symm xa.symm xc)
  obtain ⟨z,hz,zx⟩ := exists_mem_ne (s := N G A c) (lo c hc) x
  obtain ⟨hz,cz⟩ := mem_filter.mp hz
  by_cases za : z = a
  · subst z
    exact none x hx ⟨b,hb,a,ha,c,hc,
      by simp [xb.ne,xa.ne,xc.ne,ab.ne.symm,Ne.symm hn.2,Ne.symm hn.1],xb,ab.symm,cz.symm,xc.symm⟩
  have zb : z ≠ b := fun e => nb (e ▸ cz.symm)
  exact free z hz c hc x hx a ha b hb
    (by simp [cz.ne.symm,zx,za,zb,xc.ne.symm,hn.1,hn.2,xa.ne,xb.ne,ab.ne])
    cz.symm xc.symm xa ab
private theorem forestCost (free : NoFive G A) (none : ∀ x ∈ A, ¬ Square G A x) :
    ∑ x ∈ A, d G A x ≤ 2 * A.card := by
  induction A using strongInductionOn with
  | _ A ih =>
    by_cases lo : ∀ x ∈ A, 2 ≤ d G A x
    · rw [mul_comm, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (lowCore free none lo)
    push Not at lo
    obtain ⟨x,hx,small⟩ := lo
    have sub : ({x} : Finset V) ⊆ A := singleton_subset_iff.mpr hx
    have cut := degrees_cut G A _ sub
    have css := card_sdiff_add_card_eq_card sub
    have ss : A \ {x} ⊂ A := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h hx)).2 (mem_singleton_self x)
    have cost := ih _ ss (free.restrict ss.1) fun y hy sq => none y (ss.1 hy) (sq.lift ss.1)
    have eq := d_cut G A _ x sub
    have iso : d G {x} x = 0 := by simp [d,N]
    rw [sum_singleton, sum_singleton] at cut
    rw [card_singleton] at css
    omega
theorem p5_bound (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (free : NoFive G A) : ∃ T, Protected G A T := by
  classical
  let T := A.filter (Square G A)
  have sub : T ⊆ A := filter_subset _ _
  have enclosed : ∀ x ∈ T, N G A x ⊆ T := by
    intro x hx y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,
      (closed free (sub hx) (mem_filter.mp hx).2).1 y hy⟩
  have bound : ∀ x ∈ T, d G A x ≤ 3 := fun _ hx =>
    (closed free (sub hx) (mem_filter.mp hx).2).2
  refine ⟨T,sub,?_,enclosed,bound,fun _ hx _ _ h => guard_pair (mem_filter.mp hx).2 h⟩
  have cost := forestCost (free.restrict (show A \ T ⊆ A from sdiff_subset)) (by
    intro x hx sq
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, sq.lift sdiff_subset⟩))
  have zero : ∑ x ∈ T, d G (A \ T) x = 0 := by
    refine sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_of_forall_notMem fun y hy => ?_)
    obtain ⟨hy,xy⟩ := mem_filter.mp hy
    exact (mem_sdiff.mp hy).2 (enclosed x hx (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,xy⟩))
  have le : ∑ x ∈ T, d G T x ≤ T.card * 3 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    have h := bound x hx
    rw [d_cut G A T x sub] at h
    omega
  have := card_sdiff_add_card_eq_card sub
  rw [degrees_cut _ _ _ sub,zero]
  omega
end Erdos556.Six
end

-- SixLocal
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U A B T : Finset V} {v : V}
namespace Around
variable (s : Around G U A B T v)
include s
private theorem sparseB {u : V} (hu : u ∈ B) : d G (H G A B) u ≤ 1 := by
  apply card_le_one.mpr
  intro r hr q hq
  by_contra rq
  obtain ⟨hr,ur⟩ := mem_filter.mp hr
  obtain ⟨hq,uq⟩ := mem_filter.mp hq
  obtain ⟨rb,r2⟩ := mem_filter.mp hr
  obtain ⟨qb,q2⟩ := mem_filter.mp hq
  obtain ⟨x,hx,_⟩ := exists_mem_ne (s := N G A r) r2 v
  obtain ⟨y,hy,yx⟩ := exists_mem_ne (s := N G A q) q2 x
  obtain ⟨xa,rx⟩ := mem_filter.mp hx
  obtain ⟨ya,qy⟩ := mem_filter.mp hy
  obtain ⟨xu,vx⟩ := mem_filter.mp (s.near ▸ xa : x ∈ N G U v)
  obtain ⟨yu,vy⟩ := mem_filter.mp (s.near ▸ ya : y ∈ N G U v)
  have diff : ∀ z ∈ B, z ≠ v ∧ z ≠ x ∧ z ≠ y := by
    intro z hz
    have nh := (mem_sdiff.mp (s.far ▸ hz : z ∈ U \ insert v A)).2
    exact ⟨fun e => nh (mem_insert.mpr (.inl e)), fun e => nh (mem_insert.mpr (.inr (e ▸ xa))),
      fun e => nh (mem_insert.mpr (.inr (e ▸ ya)))⟩
  have sub : B ⊆ U := s.far ▸ sdiff_subset
  obtain ⟨rv,_,ry⟩ := diff r rb
  obtain ⟨qv,qx,_⟩ := diff q qb
  obtain ⟨uv,ux,uy⟩ := diff u hu
  refine s.free v s.center x xu r (sub rb) u (sub hu) q (sub qb) y yu ?_
    vx rx.symm ur.symm uq qy vy.symm
  simp [vx.ne,rv.symm,uv.symm,qv.symm,vy.ne,rx.ne.symm,ux.symm,qx.symm,yx.symm,
    ur.ne.symm,rq,ry,uq.ne,uy,qy.ne]
theorem heavy (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x) :
    k * (H G A B).card ≤ B.card + excess G A B := by
  have budget : ∑ r ∈ H G A B, d G B r ≤ B.card := by
    rw [sum_cross, ← mul_one B.card, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ hu => s.sparseB hu
  have h : k * (H G A B).card ≤ ∑ r ∈ H G A B, (d G B r + (d G A r - 2)) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro r hr
    obtain ⟨ru,rn⟩ := mem_sdiff.mp (s.far ▸ (mem_filter.mp hr).1 : r ∈ U \ insert v A)
    have rv : ¬ G.Adj r v := fun e => rn (mem_insert.mpr (.inr
      (s.near.symm ▸ (mem_filter.mpr ⟨ru,e.symm⟩ : r ∈ N G U v))))
    have kk := lo r ru
    rw [← s.part.2.2.2, d_union _ _ _ _ s.part.2.2.1] at kk
    have eq : d G (insert v A) r = d G A r := by simp [d,N,filter_insert,rv]
    omega
  rw [sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_right budget _)
theorem localBudget :
    ∑ x ∈ A, d G U x ≤ 3 * A.card + B.card + (H G A B).card + A.card ∧
    ((H G A B).card ≤ 1 ∨
      (excess G A B = 0 ∧ 2 + T.card ≤ A.card) ∨ 4 + excess G A B + T.card ≤ A.card) := by
  have le := s.cost
  have t := card_le_card s.guard.1
  rcases Nat.eq_zero_or_pos (H G A B).card with z|pos
  · have eq : excess G A B = 0 := by simp [excess,card_eq_zero.mp z]
    omega
  by_cases one : (H G A B).card = 1
  · have := s.oneCap one
    omega
  by_cases zero : excess G A B = 0
  · obtain ⟨r,hr⟩ := card_pos.mp pos
    have h : 2 ≤ (A \ T).card := (mem_filter.mp hr).2.trans (card_le_card (s.avoid hr))
    have := card_sdiff_add_card_eq_card s.guard.1
    omega
  have := s.manyCap (by omega) (by omega)
  omega
theorem balance (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x)
    (regime : (k = 2 ∧ U.card ≤ 20) ∨ (k = 3 ∧ U.card = 21)) :
    (k = 2 → 2 * (∑ x ∈ A, d G U x) + 21 * A.card ≤ 2 * (A.card * A.card) + 137) ∧
    (k = 3 → 3 * (∑ x ∈ A, d G U x) + 31 * A.card ≤ 3 * (A.card * A.card) + 200) := by
  have eq := card_sdiff_add_card_eq_card s.part.1
  rw [← s.far, card_insert_of_notMem s.part.2.1] at eq
  have h := s.heavy k lo
  have le := s.cost
  obtain ⟨basic,alt⟩ := s.localBudget
  have tan (a m : ℕ) : (2 * m + 1) * a ≤ a * a + m * (m + 1) := by
    rcases le_or_gt a m with p|p
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le p
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_comm b a]
      omega
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ a from p)
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_comm b m]
      omega
  have six := tan A.card 6
  have seven := tan A.card 7
  rcases regime with ⟨r,n⟩|⟨r,n⟩ <;> subst k <;> omega
end Around
end Erdos556.Six
end

-- Six
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V}
omit [DecidableEq V] in
private theorem cancelSquares (k p q : ℕ)
    (pt : ∀ v ∈ U, k * (∑ x ∈ N G U v, d G U x) + p * d G U v ≤
      k * (d G U v * d G U v) + q) :
    p * (∑ x ∈ U, d G U x) ≤ U.card * q := by
  have h := sum_le_sum pt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_cross_weighted, sum_const, smul_eq_mul] at h
  exact Nat.le_of_add_le_add_left h
private theorem coreEstimate (free : NoSix G U) (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x)
    (regime : (k = 2 ∧ U.card ≤ 20) ∨ (k = 3 ∧ U.card = 21)) :
    (k = 2 → 21 * (∑ x ∈ U, d G U x) ≤ U.card * 137) ∧
    (k = 3 → 31 * (∑ x ∈ U, d G U x) ≤ U.card * 200) := by
  have pt (v : V) (hv : v ∈ U) :
      (k = 2 → 2 * (∑ x ∈ N G U v, d G U x) + 21 * d G U v ≤
        2 * (d G U v * d G U v) + 137) ∧
      (k = 3 → 3 * (∑ x ∈ N G U v, d G U x) + 31 * d G U v ≤
        3 * (d G U v * d G U v) + 200) := by
    obtain ⟨T,ht⟩ := p5_bound G _ (five_free hv free)
    exact (Around.mk hv rfl rfl ht free).balance k lo regime
  exact ⟨fun e => cancelSquares 2 _ _ fun v hv => (pt v hv).1 e,
    fun e => cancelSquares 3 _ _ fun v hv => (pt v hv).2 e⟩
private theorem peel {v : V} (hv : v ∈ U) :
    (∑ x ∈ U, d G U x) = (∑ x ∈ U \ {v}, d G (U \ {v}) x) + 2 * d G U v := by
  have sub := singleton_subset_iff.mpr hv
  have iso : d G {v} v = 0 := by simp [d,N]
  rw [degrees_cut _ _ _ sub, sum_singleton, sum_singleton, d_cut G U {v} v sub, iso,
    add_zero, add_zero]
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem restrictSix (free : NoSix G U) {S : Finset V} (sub : S ⊆ U) : NoSix G S :=
  fun a ha b hb c hc d hd e he f hf =>
    free a (sub ha) b (sub hb) c (sub hc) d (sub hd) e (sub he) f (sub hf)
theorem smallWindow (free : NoSix G U) (order : U.card ≤ 20) :
    ∑ x ∈ U, d G U x < 6 * U.card + 12 := by
  induction U using strongInductionOn with
  | _ U ih =>
    by_cases lo : ∀ x ∈ U, 2 + 2 ≤ d G U x
    · have := (coreEstimate free 2 lo (.inl ⟨rfl,order⟩)).1 rfl
      omega
    push Not at lo
    obtain ⟨v,hv,small⟩ := lo
    have eq := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hv)
    rw [card_singleton] at eq
    have ss : U \ {v} ⊂ U := ⟨sdiff_subset,
      fun h => (mem_sdiff.mp (h hv)).2 (mem_singleton_self v)⟩
    have := ih _ ss (restrictSix free ss.1) (by omega)
    rw [peel (G := G) hv]
    omega
theorem cap21 (free : NoSix G U) (order : U.card = 21) :
    ∑ x ∈ U, d G U x < 140 := by
  by_cases lo : ∀ x ∈ U, 3 + 2 ≤ d G U x
  · have := (coreEstimate free 3 lo (.inr ⟨rfl,order⟩)).2 rfl
    omega
  push Not at lo
  obtain ⟨v,hv,small⟩ := lo
  have eq := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hv)
  rw [card_singleton] at eq
  have := smallWindow (restrictSix free (show U \ {v} ⊆ U from sdiff_subset)) (by omega)
  rw [peel (G := G) hv]
  omega
private theorem avoidColour (c : Coloring 21) (h : ¬ HasMonoCycle c 6) (k : Color) :
    NoSix (c.colourGraph k) univ := by
  intro a _ b _ x _ y _ z _ w _ nd ab bx xy yz zw wa
  apply h
  refine ⟨[a,b,x,y,z,w].get,k,fun _ _ e => nd.get_inj_iff.mp e,?_⟩
  intro i
  fin_cases i
  · exact ab.2
  · exact bx.2
  · exact xy.2
  · exact yz.2
  · exact zw.2
  · exact wa.2
theorem ramsey_six : RamseyCycle 6 21 := by
  intro c
  by_contra h
  obtain ⟨k,large⟩ := exists_colour_above (B := 69) c (by decide)
  let F := c.colourGraph k
  have small := cap21 (avoidColour c h k) (by simp [Vertex])
  have eq (v : Vertex 21) : d F univ v = F.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rfl
  change ∑ v, d F univ v < 140 at small
  simp only [eq, SimpleGraph.sum_degrees_eq_twice_card_edges] at small
  change 69 < F.edgeFinset.card at large
  omega
end Erdos556.Six
end

-- LevelsArithmetic
section
namespace Erdos556.Levels
def pairs (m : ℕ) : ℕ := m * (m - 1) / 2
private def entry (data i : ℕ) : ℕ := (data / 1000^i) % 1000
def p6 : ℕ → ℕ := entry
  257248240232224216208201193185178171163156149142135129122116109103097091085079073068062057052047042038033029025021017014010006003001000000
def p8 : ℕ → ℕ := entry
  292281270260250240231221211202193184176167159151142135128120113106098092086080074069062057052049043038033029025022021015010006003001000000
def p10 : ℕ → ℕ := entry
  299289279270260249240230220211203196187177169160151144137131123115109102095088083081073064058053048044039037036028021015010006003001000000
def p12 : ℕ → ℕ := entry
  316305296287277267257248238227217208201194184174167160154145136128123121111100092086080074069063058056055045036028021015010006003001000000
def allTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n + 1 => f (n + 1) && allTo f n
theorem extract {f : ℕ → Bool} {m i : ℕ} (h : allTo f m = true) (le : i ≤ m) :
    f i = true := by
  induction m with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h
  | succ m ih =>
    rw [allTo, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact h.1
    · exact ih h.2 (by omega)
private def baseCheck (m : ℕ) : Bool :=
  let x := p6 m + 1
  decide (pairs m < x) ||
    (decide (22 * m ≤ 20 * x) &&
      decide (22 * m * x + 12 * (m - 1) * m * m < 20 * x * x))
private theorem baseTable : allTo baseCheck 45 = true := by decide +kernel
theorem baseBound (m e : ℕ) (hm : m ≤ 45) (he : e ≤ pairs m)
    (quad : 20 * e * e ≤ 22 * m * e + 12 * (m - 1) * m * m) : e ≤ p6 m := by
  have tab := extract baseTable hm
  simp only [baseCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at tab
  by_contra bad
  let x := p6 m + 1
  have inc : x ≤ e := by omega
  rcases tab with trivial | ⟨slope, gap⟩
  · omega
  · have right := Nat.mul_le_mul_right e (Nat.mul_le_mul_left 20 inc)
    have left := Nat.mul_le_mul_right (e - x) slope
    rw [Nat.mul_sub, Nat.mul_sub] at left
    have a := Nat.mul_le_mul_left (22 * m) inc
    have b := Nat.mul_le_mul_left (20 * x) inc
    unfold x at *
    omega
def nearCheck (l : ℕ) (p q : ℕ → ℕ) (M : ℕ) : Bool :=
  if M < l + 2 then decide (pairs M ≤ p M) else
  let m := M - l
  decide (q M ≤ p M) &&
    decide (pairs l + p (m - 1) + l + m - 1 ≤ p M) &&
    allTo (fun u => decide (pairs l + p u + 2 * m ≤ p M + u)) m
def cut (budget target a d sub one zh : ℕ) : Bool :=
  decide (budget + sub + 2 * one + zh + (d + 1) * a < (d + 2) * (target + 1)) ||
  decide (budget + sub + one + d * a < (d + 1) * (target + 1)) ||
  (decide (1 ≤ d) && decide (budget + sub + (d - 1) * a < d * (target + 1)))
theorem cutSound {budget target a d sub one zh E A : ℕ}
    (ha : A ≤ a) (h0 : d * E + A ≤ budget + sub)
    (h1 : (d + 1) * E + A ≤ budget + sub + one)
    (h2 : (d + 2) * E + A ≤ budget + sub + 2 * one + zh)
    (hc : cut budget target a d sub one zh = true) : E + A ≤ target := by
  by_contra bad
  have inc : target + 1 ≤ E + A := by omega
  simp only [cut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ((c | c) | ⟨hd, c⟩)
  · have u := Nat.mul_le_mul_left (d + 2) inc
    have v := Nat.mul_le_mul_left (d + 1) ha
    rw [Nat.mul_add _ E A, Nat.add_mul _ _ A] at u
    rw [Nat.add_mul _ _ A] at v
    omega
  · have u := Nat.mul_le_mul_left (d + 1) inc
    have v := Nat.mul_le_mul_left d ha
    rw [Nat.mul_add _ E A, Nat.add_mul _ _ A] at u
    omega
  · have u := Nat.mul_le_mul_left d inc
    have v := Nat.mul_le_mul_left (d - 1) ha
    rw [Nat.mul_add _ E A] at u
    rw [Nat.sub_mul _ _ A] at v
    omega
theorem near8 : allTo (nearCheck 6 p8 p6) 45 = true := by decide +kernel
theorem near10 : allTo (nearCheck 8 p10 p8) 45 = true := by decide +kernel
theorem near12 : allTo (nearCheck 10 p12 p10) 45 = true := by decide +kernel
def tailCheck (budget target a one zh step : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, d, sub => cut budget target a d sub one zh
  | r + 1, d, sub =>
    cut budget target a d sub one zh ||
      tailCheck budget target a one zh step r (d + 1) (sub + step)
def tree (p : ℕ → ℕ) (l m target low tail z h : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, alpha, d, sub =>
    let a := alpha + tail
    decide (p m + a ≤ target) ||
      tailCheck (l * m) target a (p z + z * (m - z - h)) (z * h) (p (m - 1)) tail d sub
  | r + 1, top, alpha, d, sub =>
    let a := alpha + (r + 1) * top + tail
    decide (p m + a ≤ target) ||
      cut (l * m) target a d sub (p z + z * (m - z - h)) (z * h) ||
      allTo (fun t => decide (t < low) ||
        tree p l m target low tail z h r t (alpha + t) (d + 1) (sub + p (m - t))) top
def profileCheck (l : ℕ) (p : ℕ → ℕ) (M : ℕ) : Bool :=
  if M < l + 2 then true else
  let m := M - l
  let target := p M - (pairs l - (l - 4))
  allTo (fun b =>
    if b = 1 ∨ l / 2 < b then
      let low := if b = 1 then 0 else 1
      let cap := min (l / 2) (l + 1 - b)
      let tail := b - cap
      allTo (fun y =>
        decide (y < low) || decide (cap * y + tail + p m ≤ target) ||
        if cap = 1 then
          tree p l m target low tail (m - y) 1 0 y y 0 0
        else
          allTo (fun x => decide (x < low) ||
            tree p l m target low tail (m - y) x (cap - 2) x (y + x) 1 (p (m - x))) y) m
    else true) l
private theorem checkedSucc {f : ℕ → Bool} {m : ℕ} (x : f (m + 1) = true)
    (xs : allTo f m = true) : allTo f (m + 1) = true := by
  rw [allTo, x, xs]; rfl
set_option maxHeartbeats 30000000 in
theorem profiles8_45 : allTo (profileCheck 6 p8) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel
set_option maxHeartbeats 30000000 in
theorem profiles10_45 : allTo (profileCheck 8 p10) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel
set_option maxHeartbeats 30000000 in
theorem profiles12_45 : allTo (profileCheck 10 p12) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel
end Erdos556.Levels
end

-- LevelsBridge
section
namespace Erdos556.Levels
def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 => prefixSum f d + f (d+1)
def cost (p H : Nat → Nat) (m : Nat) := prefixSum (fun i => p (m-H i))
structure Profile (p H L : Nat → Nat) (l m E A b c t low : Nat) : Prop where
  sentinel : b = 1 ∨ l/2 < b
  ceiling : b ≤ l
  cap : c = min (l/2) (l+1-b)
  tail : t = b-c
  lower : low = if b = 1 then 0 else 1
  size : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  floorH : ∀ i, i < c → low ≤ H i
  ones : ∀ i, c ≤ i → i < c+t → H i = 1
  area : A = H 0 + prefixSum H (c-1) + t
  outside : E ≤ p m
  first : E ≤ L 0 + (p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1))
  twice : 2*E ≤ L 0 + 2*(p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1)) + (m-H 0)*H 1
  levels : ∀ i, 1 ≤ i → i < c+t → E ≤ L i + p (m-H i)
  budget : A + L 0 + prefixSum L (c+t-1) ≤ l*m
variable {p H L : Nat → Nat} {l m E A b c t low : Nat}
theorem sumMono (f : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    prefixSum f i ≤ prefixSum f j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    · rw [prefixSum]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
theorem levelSum (a : Profile p H L l m E A b c t low) {d : Nat} (hd : d < c+t) :
    d*E ≤ prefixSum L d + cost p H m d := by
  induction d with
  | zero => simp
  | succ i ih =>
    have h := ih (by omega)
    have h' := a.levels (i+1) (by omega) hd
    rw [Nat.succ_mul, prefixSum, show cost p H m (i+1) = cost p H m i + p (m-H (i+1)) from rfl]
    omega
theorem profilePrune (a : Profile p H L l m E A b c t low)
    {d bound T : Nat} (hd : d < c+t) (ha : A ≤ bound)
    (hc : cut (l*m) T bound d (cost p H m d)
      (p (m-H 0)+(m-H 0)*(m-(m-H 0)-H 1)) ((m-H 0)*H 1) = true) :
    E+A ≤ T := by
  have r := levelSum a hd
  have u := sumMono L (show d ≤ c+t-1 by omega)
  have v := a.budget
  have w := a.first
  have x := a.twice
  apply cutSound ha _ _ _ hc
  · omega
  · rw [Nat.succ_mul]; omega
  · rw [Nat.succ_mul, Nat.succ_mul]; omega
theorem tailSound (a : Profile p H L l m E A b c t low)
    {d n T : Nat} (hd : d+1+n = c+t) (hstart : c ≤ d+1)
    (hc : tailCheck (l*m) T A (p (m-H 0)+(m-H 0)*(m-(m-H 0)-H 1))
       ((m-H 0)*H 1) (p (m-1)) n d (cost p H m d) = true) : E+A ≤ T := by
  induction n generalizing d with
  | zero => exact profilePrune a (d := d) (by omega) (Nat.le_refl A) (by simpa [tailCheck] using hc)
  | succ n ih =>
    rw [tailCheck, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact profilePrune a (d := d) (by omega) (Nat.le_refl A) hc
    · have he : cost p H m (d+1) = cost p H m d + p (m-1) := by
        change cost p H m d + p (m-H (d+1)) = _
        rw [a.ones _ hstart (by omega)]
      apply ih (d := d+1) (by omega) (by omega)
      rw [he]; exact hc
theorem areaBound (a : Profile p H L l m E A b c t low)
    {d n : Nat} (hd : d+n+1 = c) :
    A ≤ H 0 + prefixSum H d + n * H d + t := by
  induction n generalizing d with
  | zero =>
    have hu : c-1 = d := by omega
    simp only [a.area, hu, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | succ n ih =>
    have h := ih (d := d+1) (by omega)
    rw [prefixSum] at h
    have r := a.mono d
    have u := Nat.mul_le_mul_left n r
    rw [Nat.succ_mul]
    omega
theorem treeSound (a : Profile p H L l m E A b c t low)
    {d n T : Nat} (hd : d+n+1 = c)
    (hc : tree p l m T low t (m-H 0) (H 1) n (H d) (H 0 + prefixSum H d)
      d (cost p H m d) = true) : E+A ≤ T := by
  have hA := areaBound a hd
  have hE := a.outside
  induction n generalizing d with
  | zero =>
    have he : c-1 = d := by omega
    have he' := a.area
    rw [he] at he'
    rw [tree, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · rw [decide_eq_true_eq] at hc; omega
    · rw [← he'] at hc
      exact tailSound a (d := d) (n := t) (by omega) (by omega) hc
  | succ n ih =>
    simp only [tree, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with (hc | hc) | hc
    · omega
    · exact profilePrune a (d := d) (by omega) hA hc
    · have u := extract hc (a.mono d)
      rw [Bool.or_eq_true, decide_eq_true_eq] at u
      rcases u with u | u
      · have := a.floorH (d+1) (by omega); omega
      · have hd' : (d+1)+n+1 = c := by omega
        apply ih hd' _ (areaBound a hd')
        rw [prefixSum, ← Nat.add_assoc]
        exact u
theorem profileBound (a : Profile p H L l m E A b c t low) (hl : 6 ≤ l) (hm : 2 ≤ m)
    (hc : profileCheck l p (l+m) = true) :
    E+A ≤ p (l+m) - (pairs l - (l-4)) := by
  simp only [profileCheck, if_neg (show ¬ l+m < l+2 by omega),
    Nat.add_sub_cancel_left] at hc
  have u := extract hc a.ceiling
  simp only [if_pos a.sentinel, ← a.lower, ← a.cap, ← a.tail] at u
  have v := extract u a.size
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at v
  have hb := a.ceiling
  have hcap := a.cap
  have htail := a.tail
  have hsent := a.sentinel
  have hcpos : 1 ≤ c := by omega
  rcases v with (v | v) | v
  · have := a.floorH 0 hcpos; omega
  · have r := areaBound a (d := 0) (n := c-1) (by omega)
    have e : c * H 0 = (c-1)*H 0 + H 0 := by
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hcpos] using Nat.succ_mul (c-1) (H 0)
    rw [prefixSum] at r
    have := a.outside
    omega
  · split at v
    next he =>
      have h1 := a.ones 1 (by omega) (by omega)
      rw [← h1] at v
      exact treeSound a (d := 0) (n := 0) (by omega) v
    next he =>
      have w := extract v (a.mono 0)
      rw [Bool.or_eq_true, decide_eq_true_eq] at w
      rcases w with w | w
      · have := a.floorH (0+1) (by omega); omega
      · apply treeSound a (d := 1) (n := c-2) (by omega)
        simpa [prefixSum, cost] using w
theorem stepBound {q : Nat → Nat} {G : Nat} (hl : 6 ≤ l) (hm : 2 ≤ m)
    (hn : nearCheck l p q (l+m) = true) (hc : profileCheck l p (l+m) = true)
    (branches : G ≤ q (l+m) ∨
      G ≤ pairs l + p (m-1) + l + m - 1 ∨
      (∃ u ≤ m, G ≤ pairs l + p u + 2*m - u) ∨
      (∃ H L E A b c t low, Profile p H L l m E A b c t low ∧
         G ≤ pairs l - (l-4) + (E+A))) : G ≤ p (l+m) := by
  simp only [nearCheck, if_neg (show ¬ l+m < l+2 by omega),
    Nat.add_sub_cancel_left, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨hq, hu⟩, hall⟩ := hn
  rcases branches with h | h | ⟨u, hum, h⟩ | ⟨H', L', E', A', b', c', t', low', r, h⟩
  · omega
  · omega
  · have e := extract hall hum
    rw [decide_eq_true_eq] at e; omega
  · have e := profileBound r hl hm hc
    omega
def Cases (l m : Nat) (p q : Nat → Nat) (G : Nat) : Prop :=
  G ≤ q (l+m) ∨
      G ≤ pairs l + p (m-1) + l + m - 1 ∨
      (∃ u ≤ m, G ≤ pairs l + p u + 2*m - u) ∨
      (∃ H L E A b c t low, Profile p H L l m E A b c t low ∧
         G ≤ pairs l - (l-4) + (E+A))
def Reduction (l : Nat) (p q : Nat → Nat) (F : Nat → Nat → Prop) : Prop :=
  (∀ M G, F M G → G ≤ pairs M) ∧
  (∀ m G, 2 ≤ m → l+m ≤ 45 → F (l+m) G →
     (∀ u e, u ≤ m → F u e → e ≤ p u) → Cases l m p q G)
theorem familyBound {F : Nat → Nat → Prop} {q : Nat → Nat}
    (hl : 6 ≤ l) (hn : allTo (nearCheck l p q) 45 = true)
    (hc : allTo (profileCheck l p) 45 = true) (hr : Reduction l p q F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p M := by
  induction M using Nat.strongRecOn generalizing G with
  | ind M ih =>
    by_cases hs : M < l+2
    · have h := extract hn hm
      simp only [nearCheck, if_pos hs, decide_eq_true_eq] at h
      exact Nat.le_trans (hr.1 M G hg) h
    · let x := M-l
      have he : M = l+x := by omega
      have hmx : l+x ≤ 45 := by omega
      have hx : 2 ≤ x := by omega
      rw [he] at hg ⊢
      apply stepBound hl hx (extract hn hmx) (extract hc hmx)
      exact hr.2 x G hx hmx hg fun u e hu hu' => ih u (by omega) e (by omega) hu'
theorem family8 {F : Nat → Nat → Prop} (hr : Reduction 6 p8 p6 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p8 M :=
  familyBound (by decide) near8 profiles8_45 hr M G hm hg
theorem family10 {F : Nat → Nat → Prop} (hr : Reduction 8 p10 p8 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p10 M :=
  familyBound (by decide) near10 profiles10_45 hr M G hm hg
theorem family12 {F : Nat → Nat → Prop} (hr : Reduction 10 p12 p10 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p12 M :=
  familyBound (by decide) near12 profiles12_45 hr M G hm hg
end Erdos556.Levels
end

-- LevelsGraph
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def edges (U : Finset V) := (∑ x ∈ U, d G U x) / 2
theorem hand (U : Finset V) : ∑ x ∈ U, d G U x = 2 * edges G U := by
  unfold edges
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have e := degrees_cut G (insert a U) {a} (by simp)
    have s : insert a U \ {a} = U := by ext x; simp; grind
    have z : d G {a} a = 0 := by simp [d,N]
    rw [s, sum_singleton, z] at e
    omega
theorem bound_edges (U : Finset V) : edges G U ≤ pairs #U := by
  have h : (∑ x ∈ U, d G U x) ≤ ∑ _ ∈ U, (#U - 1) := by
    refine sum_le_sum fun x hx => ?_
    rw [← card_erase_of_mem hx]
    apply card_le_card
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨hxy.ne.symm,hy⟩
  rw [hand,sum_const] at h; change 2 * edges G U ≤ #U * (#U - 1) at h
  unfold pairs
  omega
theorem split_edges {U Q : Finset V} (hq : Q ⊆ U) :
    edges G U = edges G (U \ Q) + edges G Q + ∑ x ∈ Q, d G (U \ Q) x := by
  have he := degrees_cut G U Q hq
  rw [hand, hand, hand] at he
  omega
theorem split_d {U Q : Finset V} (hq : Q ⊆ U) (x : V) :
    d G U x = d G Q x + d G (U \ Q) x := by
  have h : N G U x = N G Q x ∪ N G (U \ Q) x := by
    simp only [N,← filter_union,union_sdiff_of_subset hq]
  unfold d
  rw [h]; apply card_union_of_disjoint; exact disjoint_sdiff.mono (filter_subset ..) (filter_subset ..)
omit [DecidableEq V] in
theorem cross_bound (A B : Finset V) :
    (∑ x ∈ A, d G B x) ≤ #B * #A := by
  have h : (∑ x ∈ A, d G B x) ≤ ∑ _ ∈ A, #B :=
    sum_le_sum fun _ _ => card_le_card (filter_subset ..)
  simpa [Nat.mul_comm] using h
def level (U : Finset V) (a : V → Nat) (i : Nat) := U.filter fun x => i < a x
def retained (G : SimpleGraph V) (a : V → Nat) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ 2 ≤ a x + a y
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Nat.add_comm]; exact h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩
instance (a : V → Nat) : DecidableRel (retained G a).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ 2 ≤ a x + a y))
def charge (U : Finset V) (a : V → Nat) (i : Nat) :=
  ∑ x ∈ level U a i, d (retained G a) U x
variable {U : Finset V} {a : V → Nat} {p : Nat → Nat}
omit [DecidableEq V] in
theorem levelSub {i j : Nat} (h : i ≤ j) : level U a j ⊆ level U a i :=
  filter_subset_filter _ (Subset.refl _) |>.trans (by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_le_of_lt h (mem_filter.mp hx).2⟩)
theorem high_charge (ih : ∀ T ⊆ U, edges G T ≤ p #T) (i : Nat) (hi : 1 ≤ i) :
    edges G U ≤ charge G U a i + p (#U - #(level U a i)) := by
  let Q := level U a i
  have hq : Q ⊆ U := filter_subset ..
  have h := ih _ (sdiff_subset (s:=U) (t:=Q))
  rw [card_sdiff_of_subset hq] at h
  have e : charge G U a i = ∑ x ∈ Q, (d G Q x + d G (U \ Q) x) := by
    refine sum_congr rfl fun x hx => ?_
    rw [← split_d G hq x]
    have hx' : i < a x := (mem_filter.mp hx).2
    unfold d
    congr 1
    ext y
    simp only [N,mem_filter]; change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2, by omega⟩⟩
  rw [sum_add_distrib,hand] at e
  rw [split_edges G hq,e]
  change _ ≤ _ + p (#U - #Q)
  omega
theorem low_charge (ih : ∀ T ⊆ U, edges G T ≤ p #T) (a : V → Nat) :
    let z := #U - #(level U a 0)
    let h := #(level U a 1)
    let B := p z + z * (#U-z-h)
    edges G U ≤ charge G U a 0 + B ∧
    2 * edges G U ≤ charge G U a 0 + 2*B + z*h := by
  let P := level U a 0
  let R := level U a 1
  let Z := U \ P
  let S := P \ R
  have hp : P ⊆ U := filter_subset ..
  have hr : R ⊆ P := levelSub (by decide)
  have hs : #S = #P - #R := card_sdiff_of_subset hr
  have hz : #Z = #U - #P := card_sdiff_of_subset hp
  have hu : #U - (#U - #P) = #P := by have := card_le_card hp; omega
  have h := ih Z sdiff_subset
  have eq : edges G U = edges G Z + edges G P +
      ((∑ x ∈ R, d G Z x) + ∑ x ∈ S, d G Z x) := by
    rw [split_edges G hp,← sum_union disjoint_sdiff,union_sdiff_of_subset hr]
  have sum0 : charge G U a 0 =
      (∑ x ∈ P, (d G P x + if x ∈ R then d G Z x else 0)) := by
    refine sum_congr rfl fun x hx => ?_
    have hx' : 0 < a x := (mem_filter.mp hx).2
    by_cases hxR : x ∈ R
    · have hx'' : 1 < a x := (mem_filter.mp hxR).2
      rw [if_pos hxR]
      unfold Z
      rw [← split_d G hp x]
      unfold d
      congr 1
      ext y
      simp only [N,mem_filter]
      change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by omega⟩⟩
    · have hx'' : ¬ 1 < a x := fun h' => hxR (mem_filter.mpr ⟨hp hx,h'⟩)
      rw [if_neg hxR,Nat.add_zero]
      unfold d
      congr 1
      ext y
      simp only [N,mem_filter,P,level]
      change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
      grind
  have eqR : P.filter (· ∈ R) = R := by ext x; simp; exact fun h => hr h
  rw [sum_add_distrib,hand,← sum_filter,eqR] at sum0
  have cs := cross_bound G S Z
  have cr := cross_bound G R Z
  rw [hs] at cs
  change edges G U ≤ charge G U a 0 + (p (#U-#P) + (#U-#P)*(#U-(#U-#P)-#R)) ∧
    2 * edges G U ≤ charge G U a 0 + 2*(p (#U-#P) + (#U-#P)*(#U-(#U-#P)-#R)) + (#U-#P)*#R
  rw [hu,←hz]
  omega
theorem prefix_eq (f : Nat → Nat) (n : Nat) (hn : 1 ≤ n) :
    ∑ i ∈ range n, f i = f 0 + prefixSum f (n-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.succ_sub_one,Nat.succ_sub_one,prefixSum,add_assoc]
omit [DecidableEq V] in
theorem level_measure (w : V → Nat) {n : Nat} (hn : 1 ≤ n)
    (ha : ∀ x ∈ U, a x ≤ n) :
    (∑ x ∈ U, a x * w x) =
      (∑ x ∈ level U a 0, w x) +
        prefixSum (fun i => ∑ x ∈ level U a i, w x) (n-1) := by
  rw [← prefix_eq (fun i => ∑ x ∈ level U a i, w x) n hn]
  simp only [level,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter]
  have e : (range n).filter (fun i => i < a x) = range (a x) := by
    ext i
    simp only [mem_filter,mem_range]
    have := ha x hx
    omega
  rw [e,sum_const,card_range]
  rfl
omit [DecidableEq V] in
theorem level_area {n : Nat} (hn : 1 ≤ n) (ha : ∀ x ∈ U, a x ≤ n) :
    (∑ x ∈ U, a x) =
      #(level U a 0) + prefixSum (fun i => #(level U a i)) (n-1) := by
  simpa using (level_measure (fun _ => 1) hn ha)
omit [DecidableEq V] in
theorem tail_area {c t : Nat} (hc : 1 ≤ c)
    (ones : ∀ i, c ≤ i → i < c+t → #(level U a i) = 1) :
    prefixSum (fun i => #(level U a i)) (c+t-1) =
      prefixSum (fun i => #(level U a i)) (c-1) + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show c+t.succ-1 = (c+t-1)+1 by omega,prefixSum,ih (by
        intro i h hi; exact ones i h (by omega)),ones _ (by omega) (by omega)]
    omega
def Budget (U : Finset V) (a : V → Nat) (l : Nat) : Prop :=
  (∑ x ∈ U, a x * (d (retained G a) U x + 1)) ≤ l * #U
theorem realize {l : Nat} (hl : 6 ≤ l) (heven : l % 2 = 0)
    (cap : ∀ x ∈ U, a x ≤ l)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ l+1)
    (budget : Budget G U a l) (ih : ∀ T ⊆ U, edges G T ≤ p #T) :
    ∃ b c t low, Profile p (fun i => #(level U a i)) (charge G U a)
      l #U (edges G U) (∑ x ∈ U, a x) b c t low := by
  obtain ⟨b,hs,hb,hbig,hrest⟩ : ∃ b : Nat, (b = 1 ∨ l/2 < b) ∧ b ≤ l ∧
      (b ≠ 1 → ∃ x ∈ U, a x = b ∧ ∀ y ∈ U, y ≠ x → a y ≤ min (l/2) (l+1-b)) ∧
      (b = 1 → ∀ x ∈ U, a x ≤ l/2) := by
    by_cases ex : ∃ x ∈ U, l/2 < a x
    · obtain ⟨x,hx,h⟩ := ex
      refine ⟨a x,Or.inr h,cap _ hx,fun _ => ⟨x,hx,rfl,?_⟩,by omega⟩
      intro y hy ne
      have := pair y hy x hx ne
      apply le_min <;> omega
    · exact ⟨1,Or.inl rfl,by omega,by simp,fun _ x hx =>
        le_of_not_gt fun h => ex ⟨x,hx,h⟩⟩
  let c := min (l/2) (l+1-b)
  let t := b-c
  have hc : 1 ≤ c := by unfold c; omega
  have hn : 1 ≤ c+t := by omega
  have all : ∀ x ∈ U, a x ≤ c+t := by
    intro x hx
    by_cases he : b = 1
    · have := hrest he x hx; unfold c; omega
    · obtain ⟨y,_,hy,hh⟩ := hbig he
      by_cases heq : x = y
      · subst x; unfold t; omega
      · exact le_trans (hh x hx heq) (Nat.le_add_right ..)
  have tail : ∀ i, c ≤ i → i < c+t → #(level U a i) = 1 := by
    intro i hi hi'
    have he : b ≠ 1 := by unfold t at hi'; omega
    obtain ⟨x,hx,hxa,hother⟩ := hbig he
    have eq : level U a i = {x} := by
      ext y
      simp only [level,mem_filter,mem_singleton]
      constructor
      · intro h
        by_contra ne
        exact not_lt_of_ge (le_trans (hother y h.1 ne) hi) h.2
      · rintro rfl
        exact ⟨hx,by unfold t at hi';omega⟩
    rw [eq,card_singleton]
  have hlow := low_charge G ih a
  refine ⟨b,c,t,if b = 1 then 0 else 1,hs,hb,rfl,rfl,rfl,card_le_card (filter_subset ..),
    fun i => card_le_card (levelSub (Nat.le_succ i)),?_,tail,?_,ih U (Subset.refl _),
    hlow.1,hlow.2,fun i hi _ => high_charge G ih i hi,?_⟩
  · intro i hi
    split
    · omega
    next he =>
      obtain ⟨x,hx,hxa,_⟩ := hbig he
      have ib : i < b := lt_trans (lt_of_lt_of_le hi (min_le_left _ _)) (hs.resolve_left he)
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hxa.symm ▸ ib⟩⟩
  · rw [level_area hn all,tail_area hc tail,add_assoc]
  · unfold Budget at budget
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at budget
    rw [level_measure (d (retained G a) U) hn all] at budget
    unfold charge
    omega
omit [DecidableEq V] in
theorem meanSq (f : V → Nat) (S : Finset V) :
    (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ≤ #S * (∑ x ∈ S, f x * f x) := by
  have am (x y : Nat) : x*y+x*y ≤ x*x+y*y := by
    have z := mul_self_nonneg ((x : Int) - y)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (y : Int) x] at z
    simp only [← Int.natCast_mul] at z
    omega
  have h : (∑ x ∈ S, ∑ y ∈ S, (f x * f y + f x * f y)) ≤
      ∑ x ∈ S, ∑ y ∈ S, (f x * f x + f y * f y) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => am _ _
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at h
  simp only [← mul_sum,← sum_mul] at h
  omega
theorem six_local (hf : NoSix G U) (x : V) (hx : x ∈ U) :
    ∑ y ∈ N G U x, d G U y ≤ 2 * d G U x + 2*(#U-1) := by
  let A := N G U x
  let B := U \ insert x A
  obtain ⟨T,ht⟩ := p5_bound G A (five_free hx hf)
  have r : Around G U A B T x := ⟨hx,rfl,rfl,ht,hf⟩
  obtain ⟨_,nv,dj,un⟩ := r.part
  have sz := congrArg Finset.card un
  rw [card_union_of_disjoint dj,card_insert_of_notMem nv] at sz
  have hsub : #(H G A B) ≤ #B := card_le_card (filter_subset ..)
  have hex : #T + excess G A B ≤ #A := by
    have tsub := card_le_card ht.1
    by_cases e : #(H G A B) = 0
    · simp [excess,card_eq_zero.mp e,tsub]
    by_cases e' : #(H G A B) = 1
    · have := r.oneCap e'; omega
    by_cases ex : 0 < excess G A B
    · have := r.manyCap (by omega) ex; omega
    omega
  have cost := r.cost
  change (∑ y ∈ A, d G U y) ≤ 2 * #A + 2*(#U-1)
  omega
theorem six_quadratic (hf : NoSix G U) :
    4*edges G U*edges G U ≤ 4*#U*edges G U + 2*(#U-1)*#U*#U := by
  have h := sum_le_sum (six_local G hf)
  rw [sum_cross_weighted,sum_add_distrib,← mul_sum,hand,sum_const] at h
  have cs := meanSq (d G U) U
  rw [hand] at cs
  have e := le_trans cs (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_add, Nat.mul_mul_mul_comm] at e
  rw [show 2*2 = (4:Nat) by decide,smul_eq_mul,← Nat.mul_assoc 2 2,show 2*2 = (4:Nat) by decide] at e
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at e ⊢
  omega
theorem six_bound (hf : NoSix G U) (hm : #U ≤ 45) : edges G U ≤ p6 #U := by
  apply baseBound _ _ hm (bound_edges G U)
  have e := six_quadratic G hf
  simp only [Nat.mul_assoc] at e ⊢
  omega
end Erdos556.Levels
end

-- NearComplete
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {a : V → Nat} {p : Nat → Nat} {l : Nat}
structure Shape (G : SimpleGraph V) (U : Finset V) (a : V → Nat) : Prop where
  two : ∀ x ∈ level U a 1, ∀ y ∈ level U a 1, x ≠ y → a x = 2
  zero : ∀ x ∈ level U a 1, ∀ y ∈ U, G.Adj x y → a y = 0
  sep : ∀ x ∈ level U a 1, ∀ y ∈ level U a 1, x ≠ y →
    ∀ z ∈ U, G.Adj x z → G.Adj y z → False
theorem one_heavy (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    (cho : Shape G U a) (cap : ∀ x ∈ U, a x ≤ l) (cnt : #(level U a 1) = 1) :
    edges G U + (∑ x ∈ U, a x) + 1 ≤ p (#U-1) + l + #U := by
  obtain ⟨x,hx⟩ := card_eq_one.mp cnt
  have hx' : x ∈ level U a 1 := by simp [hx]
  have xu : x ∈ U := (mem_filter.mp hx').1
  have B : ({x} : Finset V) ⊆ U := singleton_subset_iff.mpr xu
  have E := split_edges G B
  have E0 : edges G {x} = 0 := Nat.eq_zero_of_le_zero (by simpa [pairs] using bound_edges G {x})
  rw [E0,sum_singleton] at E
  have R := ih (U \ {x}) sdiff_subset
  rw [card_sdiff_of_subset B,card_singleton] at R
  have cost : ∑ y ∈ U \ {x}, (a y + if G.Adj x y then 1 else 0) ≤
      ∑ _ ∈ U \ {x}, 1 := by
    refine sum_le_sum fun y hy => ?_
    have yu := (mem_sdiff.mp hy).1
    split
    next e => rw [cho.zero x hx' y yu e]
    next _ =>
      have hle : ¬ 1 < a y := fun h =>
        (mem_sdiff.mp hy).2 (hx ▸ (mem_filter.mpr ⟨yu,h⟩ : y ∈ level U a 1))
      omega
  rw [sum_add_distrib,← sum_filter] at cost
  simp only [sum_const,smul_eq_mul,mul_one, card_sdiff_of_subset B,card_singleton] at cost
  have eq := sum_sdiff B (f:=a)
  rw [sum_singleton] at eq
  have := cap _ xu
  have : 0 < #U := card_pos.mpr ⟨_,xu⟩
  change (∑ y ∈ U \ {x}, a y) + d G (U \ {x}) x ≤ #U - 1 at cost
  omega
def isolated (U : Finset V) (a : V → Nat) :=
  (level U a 1).filter fun x => d G U x = 0
theorem isolate_delete (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    {I : Finset V} (hi : I ⊆ U) (hz : ∀ x ∈ I, d G U x = 0) :
    edges G U ≤ p (#U-#I) := by
  have e : (∑ x ∈ I, d G U x) = 0 := sum_eq_zero hz
  have split : (∑ x ∈ I, d G U x) =
      ∑ x ∈ I, (d G I x + d G (U \ I) x) :=
    sum_congr rfl fun x _ => split_d G hi x
  rw [sum_add_distrib,hand] at split
  have h := ih _ (sdiff_subset (s:=U) (t:=I))
  rw [card_sdiff_of_subset hi] at h
  rw [split_edges G hi]
  omega
theorem distinct_zeros (cho : Shape G U a) :
    #(level U a 1) ≤ #(U \ level U a 0) + #(isolated G U a) := by
  let D := level U a 1
  let I := isolated G U a
  have hI : I ⊆ D := filter_subset ..
  have sub : (D \ I).biUnion (N G U) ⊆ U \ level U a 0 := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_biUnion.mp hz
    obtain ⟨zu,xz⟩ := mem_filter.mp hzx
    have h := cho.zero x (mem_sdiff.mp hx).1 z zu xz
    exact mem_sdiff.mpr ⟨zu,by simp [level,h]⟩
  have disj : (↑(D \ I) : Set V).PairwiseDisjoint (N G U) := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun z hz hz' =>
      cho.sep x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy z
        (mem_filter.mp hz).1 (mem_filter.mp hz).2 (mem_filter.mp hz').2
  have b := card_le_card sub
  rw [card_biUnion disj] at b
  have c : (∑ _ ∈ D \ I, 1) ≤ ∑ x ∈ D \ I, #(N G U x) := by
    refine sum_le_sum fun x hx => ?_
    have e : d G U x ≠ 0 := fun e =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩)
    exact Nat.one_le_iff_ne_zero.mpr e
  simp only [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset hI] at c
  change #D ≤ _ + #I
  omega
theorem near_delete (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    (cho : Shape G U a) (cap : ∀ x ∈ U, a x ≤ l) :
    edges G U + (∑ x ∈ U, a x) + 1 ≤ p (#U-1) + l + #U ∨
    ∃ u ≤ #U, edges G U + (∑ x ∈ U, a x) + u ≤ p u + 2*#U := by
  by_cases cnt : #(level U a 1) = 1
  · exact Or.inl (one_heavy G ih cho cap cnt)
  have card : ∀ x ∈ U, a x ≤ 2 := by
    intro x hx
    by_contra h
    have h1 : x ∈ level U a 1 := mem_filter.mpr ⟨hx,by omega⟩
    have pos := card_pos.mpr ⟨x,h1⟩
    obtain ⟨y,hy,hne⟩ := exists_mem_ne (s := level U a 1) (by omega) x
    exact h (cho.two x h1 y hy hne.symm).le
  have A := level_area (by decide : 1 ≤ 2) card
  simp only [Nat.reduceSub,prefixSum,Nat.zero_add] at A
  have zeros := distinct_zeros G cho
  have h0 : level U a 0 ⊆ U := filter_subset ..
  rw [card_sdiff_of_subset h0] at zeros
  have := card_le_card h0
  have sub : isolated G U a ⊆ U :=
    Subset.trans (filter_subset ..) (filter_subset ..)
  have cardI := card_le_card sub
  have E := isolate_delete G ih sub (fun _ hx => (mem_filter.mp hx).2)
  exact Or.inr ⟨#U-#(isolated G U a),Nat.sub_le _ _,by omega⟩
end Erdos556.Levels
end

-- EvenFinite
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def Occurs (S : Finset V) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f (next i))
def Family (n M E : Nat) : Prop :=
  ∃ S : Finset V, #S = M ∧ edges G S = E ∧ ¬ Occurs G S n
def Upper (n : Nat) (p : Nat → Nat) : Prop :=
  ∀ S : Finset V, #S ≤ 45 → ¬ Occurs G S n → edges G S ≤ p #S
theorem six_upper : Upper G 6 p6 := by
  intro S hs h
  refine six_bound G ?_ hs
  intro a ha b hb c hc e he f hf g hg hn ab bc ce ef fg ga
  let L := [a,b,c,e,f,g]
  let q : Fin 6 → V := fun i => L.get ⟨i.val,by exact i.isLt⟩
  refine h ⟨q,?_,?_,?_⟩
  · intro x y eq
    exact Fin.ext (congrArg Fin.val (List.nodup_iff_injective_get.mp hn eq))
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact he
    · exact hf
    · exact hg
  · intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact ce
    · exact ef
    · exact fg
    · exact ga
def Geometry (l : Nat) : Prop :=
  ∀ S C : Finset V, #S ≤ 45 → C ⊆ S → #C = l → 2 ≤ #(S \ C) →
    Occurs G C l → ¬ Occurs G S (l+2) →
    let a := d G C
    let U := S \ C
    (pairs l - (l-4) < edges G C → Shape G U a) ∧
      (edges G C ≤ pairs l - (l-4) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ l+1) ∧ Budget G U a l)
theorem reduce_graph {l : Nat} {p q : Nat → Nat} (hl : 6 ≤ l)
    (even : l % 2 = 0) (prev : Upper G l q) (geo : Geometry G l) :
    Reduction l p q (Family G (l+2)) := by
  constructor
  · rintro _ _ ⟨S,rfl,rfl,_⟩
    exact bound_edges G S
  intro m E hm hm' hF ih
  obtain ⟨S,hS,rfl,hfree⟩ := hF
  have size := le_trans hS.le hm'
  by_cases hL : Occurs G S l
  · obtain ⟨f,inj,mem,adj⟩ := hL
    let C := univ.image f
    have sub : C ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem i
    have hC : #C = l := by simp [C,card_image_of_injective _ inj]
    have cycle : Occurs G C l := ⟨f,inj,fun i => mem_image_of_mem _ (mem_univ i),adj⟩
    let U := S \ C
    have hu : #U = m := by rw [show U = S \ C from rfl,card_sdiff_of_subset sub,hC,hS];omega
    have hu' : 2 ≤ #U := by omega
    have hgeo := geo S C size sub hC hu' cycle hfree
    let a := d G C
    have hc : ∀ x ∈ U, a x ≤ l := fun x _ =>
      (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans hC.le
    have hih : ∀ T ⊆ U, edges G T ≤ p #T := by
      intro T ht
      refine ih _ _ (le_trans (card_le_card ht) hu.le) ⟨T,rfl,rfl,?_⟩
      rintro ⟨v,vi,vm,va⟩
      exact hfree ⟨v,vi,fun i => (mem_sdiff.mp (ht (vm i))).1,va⟩
    have eq : edges G S = edges G U + edges G C + ∑ x ∈ U, a x := by
      have e := split_edges G sub
      have r : (∑ x ∈ C, d G U x) = ∑ x ∈ U, a x := by
        simpa only [a,d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
      rw [e,r]
    have ec := bound_edges G C
    rw [hC] at ec
    by_cases lo : edges G C ≤ pairs l - (l-4)
    · obtain ⟨pair,budget⟩ := hgeo.2 lo
      obtain ⟨b,c,t,low,profile⟩ := realize G hl even hc pair budget hih
      rw [hu] at profile
      exact Or.inr (Or.inr (Or.inr ⟨_,_,_,_,b,c,t,low,profile,by omega⟩))
    · unfold a at eq
      rcases near_delete G hih (hgeo.1 (by omega)) hc with h | ⟨u,um,h⟩
      · rw [hu] at h
        exact Or.inr (Or.inl (by omega))
      · rw [hu] at h um
        exact Or.inr (Or.inr (Or.inl ⟨u,um,by omega⟩))
  · exact Or.inl (by rw [← hS]; exact prev S size hL)
theorem upper8 (g6 : Geometry G 6) : Upper G 8 p8 := by
  intro S hs h
  exact family8 (reduce_graph G (by decide) (by decide) (six_upper G) g6)
    _ _ hs ⟨S,rfl,rfl,h⟩
theorem upper10 (g6 : Geometry G 6) (g8 : Geometry G 8) : Upper G 10 p10 := by
  intro S hs h
  exact family10 (reduce_graph G (by decide) (by decide) (upper8 G g6) g8)
    _ _ hs ⟨S,rfl,rfl,h⟩
theorem upper12 (g6 : Geometry G 6) (g8 : Geometry G 8) (g10 : Geometry G 10) :
    Upper G 12 p12 := by
  intro S hs h
  exact family12 (reduce_graph G (by decide) (by decide) (upper10 G g6 g8) g10)
    _ _ hs ⟨S,rfl,rfl,h⟩
theorem ramsey_of_upper {n m : Nat} {p : Nat → Nat}
    (hm : m ≤ 45) (hp : 3*p m < m.choose 2)
    (upper : ∀ (c : Coloring m) (k : Color), Upper (c.colourGraph k) n p) : RamseyCycle n m := by
  intro c
  obtain ⟨k,hk⟩ := exists_colour_above c hp
  let g := c.colourGraph k
  by_contra no
  have f : ¬Occurs g univ n := by
    rintro ⟨v,inj,_,adj⟩
    exact no ⟨v,k,fun _ _ e => inj e,fun i => (adj i).2⟩
  have card : #(univ : Finset (Vertex m)) = m := by simp
  have h := upper c k univ (le_trans card.le hm) f
  have eq (v : Vertex m) : d g univ v = g.degree v := by
    simp [d,N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have hs := hand g univ
  simp only [eq,SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  change edges g univ ≤ _ at h
  change p m < g.edgeFinset.card at hk
  rw [card] at h
  omega
theorem ten_of_geometry
    (geo : ∀ (c : Coloring 37) (k : Color), Geometry (c.colourGraph k) 6 ∧
       Geometry (c.colourGraph k) 8) : RamseyCycle 10 37 :=
  ramsey_of_upper (p:=p10) (by decide) (by decide) fun c k =>
    upper10 _ (geo c k).1 (geo c k).2
theorem twelve_of_geometry
    (geo : ∀ (c : Coloring 45) (k : Color), Geometry (c.colourGraph k) 6 ∧
       Geometry (c.colourGraph k) 8 ∧ Geometry (c.colourGraph k) 10) : RamseyCycle 12 45 :=
  ramsey_of_upper (p:=p12) (by decide) (by decide) fun c k =>
    upper12 _ (geo c k).1 (geo c k).2.1 (geo c k).2.2
end Erdos556.Levels
end

-- LevelsPair
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {S C : Finset V} {l : Nat}
omit [DecidableEq V] in
theorem occurs_nat {w : Nat → V} (hin : ∀ i, i < l → w i ∈ S)
    (hinj : ∀ i j, i < l → j < l → w i = w j → i = j)
    (step : ∀ i, i+1 < l → G.Adj (w i) (w (i+1))) (close : G.Adj (w (l-1)) (w 0)) :
    Occurs G S l := by
  refine ⟨fun i => w i,fun i j e => Fin.ext (hinj i j i.isLt j.isLt e),
    fun i => hin i i.isLt,?_⟩
  intro i
  change G.Adj (w i.val) (w (next i).val)
  have h := i.isLt
  by_cases e : i.val+1 < l
  · rw [next_val_of_lt e]; exact step i e
  · rw [next_val_of_last (by omega),show i.val = l-1 by omega]
    exact close
theorem splice {x y : V} {v : Nat → V} {i j : Nat}
    (sub : C ⊆ S) (xc : x ∈ S \ C) (yc : y ∈ S \ C) (xy : x ≠ y)
    (inside : ∀ t, t < l → v t ∈ C)
    (inj : ∀ r s, r < l → s < l → v r = v s → r = s)
    (step : ∀ t, t < l → G.Adj (v t) (v (t+1))) (per : v l = v 0)
    (ij : i < j) (jl : j < l)
    (xi : G.Adj x (v i)) (xj : G.Adj x (v j))
    (yi : G.Adj y (v (i+1))) (yj : G.Adj y (v (j+1))) :
    Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp xc
  obtain ⟨ys,yn⟩ := mem_sdiff.mp yc
  let k := fun t : Nat => if t ≤ i then t else if t ≤ j+1 then i+j+2-t else t-2
  let w := fun t => if t = i+1 then x else if t = j+2 then y else v (k t)
  have lt (t : Nat) (ht : t < l+2) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : k t < l := by
    unfold k; split_ifs <;> omega
  have ev (t : Nat) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : w t = v (k t) := by
    simp [w,t1,t2]
  have ex (t : Nat) (ht : t < l+2) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : w t ∈ C := by
    rw [ev t t1 t2]
    exact inside _ (lt t ht t1 t2)
  have wx : w (i+1) = x := by simp [w]
  have wy : w (j+2) = y := by simp [w,show j+2 ≠ i+1 by omega]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t ht
    by_cases e : t = i+1
    · rw [e,wx]; exact xs
    by_cases e' : t = j+2
    · rw [e',wy]; exact ys
    exact sub (ex t ht e e')
  · intro r s hr hs h
    have wx' (t : Nat) (ht : t < l+2) (e : w t = x) : t = i+1 := by
      by_contra n
      by_cases n' : t = j+2
      · rw [n',wy] at e; exact xy e.symm
      exact xn (e ▸ ex t ht n n')
    have wy' (t : Nat) (ht : t < l+2) (e : w t = y) : t = j+2 := by
      by_contra n
      by_cases n' : t = i+1
      · rw [n',wx] at e; exact xy e
      exact yn (e ▸ ex t ht n' n)
    by_cases a : r = i+1
    · rw [a,wx] at h; exact a.trans (wx' s hs h.symm).symm
    by_cases b : r = j+2
    · rw [b,wy] at h; exact b.trans (wy' s hs h.symm).symm
    have c : s ≠ i+1 := by intro e; rw [e,wx] at h; exact a (wx' r hr h)
    have d' : s ≠ j+2 := by intro e; rw [e,wy] at h; exact b (wy' r hr h)
    rw [ev _ a b,ev _ c d'] at h
    have hh := inj _ _ (lt r hr a b) (lt s hs c d') h
    unfold k at hh; split_ifs at hh <;> omega
  · intro t ht
    by_cases t0 : t = i
    · rw [t0,wx,ev _ (by omega) (by omega),show k i = i by simp [k]]
      exact xi.symm
    by_cases t1 : t = i+1
    · rw [t1,wx,ev _ (by omega) (by omega),show k (i+1+1) = j by unfold k; split_ifs <;> omega]
      exact xj
    by_cases t2 : t = j+1
    · rw [t2,wy,ev _ (by omega) (by omega),show k (j+1) = i+1 by unfold k; split_ifs <;> omega]
      exact yi.symm
    by_cases t3 : t = j+2
    · rw [t3,wy,ev _ (by omega) (by omega),show k (j+2+1) = j+1 by unfold k; split_ifs <;> omega]
      exact yj
    have h : k t < l := lt t (by omega) t1 t3
    have h' : k (t+1) < l := lt _ ht (by omega) (by omega)
    have adj : k t+1 = k (t+1) ∨ k (t+1)+1 = k t := by
      unfold k; split_ifs <;> omega
    rw [ev _ t1 t3,ev _ (by omega) (by omega)]
    rcases adj with e | e
    · rw [← e]; exact step _ h
    · rw [← e]; exact (step _ h').symm
  · rw [ev 0 (by omega) (by omega),show k 0 = 0 by simp [k]]
    by_cases eq : j+1 = l
    · rw [eq,per] at yj
      rw [show l+2-1 = j+2 by omega,wy]
      exact yj
    · rw [ev _ (by omega) (by omega),show k (l+2-1) = l-1 by unfold k; split_ifs <;> omega]
      have hh := step (l-1) (by omega)
      rw [show l-1+1=l by omega,per] at hh
      exact hh
omit [DecidableEq V] in
theorem occurs_iff_induce (hl : 2 ≤ l) :
    Occurs G C l ↔ cycleGraph l ⊑ G.induce (C : Set V) := by
  constructor
  · rintro ⟨f,inj,mem,adj⟩
    let v := fun i => (⟨f i,mem i⟩ : ↥(C : Set V))
    refine ⟨⟨⟨v,?_⟩,fun {_ _} e => inj (congrArg Subtype.val e)⟩⟩
    intro i j hij
    rcases (cycleGraph_adj_iff_next hl i j).mp hij with rfl|rfl
    · exact (adj j).symm
    · exact adj i
  · rintro ⟨f⟩
    refine ⟨fun i => (f i).val,fun _ _ e => f.injective (Subtype.ext e),
      fun i => (f i).property,fun i => ?_⟩
    exact f.toHom.map_adj ((cycleGraph_adj_iff_next hl i (next i)).mpr (Or.inr rfl))
variable [DecidableRel G.Adj]
theorem pair_cap (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (x : V) (hx : x ∈ S \ C) (y : V) (hy : y ∈ S \ C) (xy : x ≠ y) :
    d G C x + d G C y ≤ l+1 := by
  obtain ⟨f,fi,fm,adj⟩ := cycle
  have ni : Function.Injective (@next l) := by
    intro i j eq
    have e := congrArg Fin.val eq
    have i' := i.isLt
    have j' := j.isLt
    apply Fin.ext
    by_cases a : i.val+1 < l
    · rw [next_val_of_lt a] at e
      by_cases b : j.val+1 < l
      · rw [next_val_of_lt b] at e; omega
      · rw [next_val_of_last (by omega)] at e; omega
    · rw [next_val_of_last (by omega)] at e
      by_cases b : j.val+1 < l
      · rw [next_val_of_lt b] at e; omega
      · omega
  have cnt (g : Fin l → V) (ginj : Function.Injective g) (gm : ∀ i, g i ∈ C) (v : V) :
      d G C v = #(univ.filter fun i => G.Adj v (g i)) := by
    have subg : univ.image g ⊆ C := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact gm i
    have eq : C = univ.image g := (eq_of_subset_of_card_le subg (by
      rw [card_image_of_injective _ ginj,card_univ,Fintype.card_fin,hC])).symm
    unfold d N
    rw [eq,filter_image,card_image_of_injective _ ginj]
  let A := univ.filter fun i => G.Adj x (f i)
  let B := univ.filter fun i => G.Adj y (f (next i))
  have pos : 0 < l := by omega
  let v := fun t : Nat => f ⟨t%l,Nat.mod_lt _ pos⟩
  have no (i : Fin l) (hi : i ∈ A ∩ B) (j : Fin l) (hj : j ∈ A ∩ B) (ij : i < j) :
      False := by
    have e (u : Fin l) : v u.val = f u := by simp [v,Nat.mod_eq_of_lt u.isLt]
    have act (u : Fin l) (h : u ∈ A ∩ B) :
        G.Adj x (v u.val) ∧ G.Adj y (v (u.val+1)) := by
      obtain ⟨hu,hv⟩ := mem_inter.mp h
      rw [e]
      exact ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩
    refine avoid (splice G (i:=i.val) (j:=j.val) (v:=v) sub hx hy xy
      (fun _ _ => fm _) ?_ ?_ (by simp [v]) ij j.isLt
      (act i hi).1 (act j hj).1 (act i hi).2 (act j hj).2)
    · intro r s hr hs he
      have he' := congrArg Fin.val (fi he)
      change r%l = s%l at he'
      simpa only [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] using he'
    · intro t ht
      rw [show v t = f ⟨t,ht⟩ from e ⟨t,ht⟩]
      exact adj ⟨t,ht⟩
  have one : #(A ∩ B) ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (no i hi j hj h)
    · exact h
    · exact False.elim (no j hj i hi h)
  have h := card_union_add_card_inter A B
  have b := card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at b
  rw [cnt f fi fm x,cnt (f ∘ next) (fi.comp ni) (fun _ => fm _) y]
  change #A + #B ≤ l + 1
  omega
end Erdos556.Levels
end

-- EvenCore
section
namespace Erdos556.EvenCore
open Finset SimpleGraph Six Levels
variable {V : Type} {l : ℕ} {S C : Finset V} (G : SimpleGraph V)
lemma ofAdd [NeZero l] (i j : ℕ) : Fin.ofNat l (i+j) = Fin.ofNat l i + Fin.ofNat l j := by
  apply Fin.ext
  change (i+j)%l = (i%l + j%l)%l
  exact Nat.add_mod _ _ _
lemma ofSucc [NeZero l] (_hl : 2 ≤ l) (i : ℕ) : Fin.ofNat l (i+1) = Fin.ofNat l i + 1 :=
  ofAdd i 1
lemma detour [DecidableEq V] [NeZero l] (hl : 2 ≤ l) (sub : C ⊆ S)
    {f : Fin l → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    {x : ℕ → V} {q : ℕ} (pos : 0 < q) (le : q ≤ l)
    (xm : ∀ i, i ≤ q → x i ∈ S \ C)
    (xi : ∀ i j, i ≤ q → j ≤ q → x i = x j → i = j)
    (xe : ∀ i, i < q → G.Adj (x i) (x (i+1)))
    {a : Fin l} (left : G.Adj (x 0) (f a)) (right : G.Adj (x q) (f (a + Fin.ofNat l q))) :
    Occurs G S (l+2) := by
  let w := fun i : ℕ => if i ≤ q then x i else f (a + Fin.ofNat l (i-1))
  have sep (i : ℕ) (hi : i ≤ q) (j : Fin l) : x i ≠ f j :=
    fun h => (mem_sdiff.mp (xm i hi)).2 (h.symm ▸ fm j)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi; unfold w; split
    · exact (mem_sdiff.mp (xm i (by omega))).1
    · exact sub (fm _)
  · intro i j hi hj eq
    unfold w at eq
    split at eq <;> split at eq
    · exact xi _ _ (by omega) (by omega) eq
    · exact False.elim (sep i (by omega) _ eq)
    · exact False.elim (sep j (by omega) _ eq.symm)
    · have e := congrArg Fin.val (add_left_cancel (fi eq))
      change (i-1)%l = (j-1)%l at e
      have md (s : ℕ) (hs : s ≤ l) : s % l = if s = l then 0 else s := by
        split
        · subst s; exact Nat.mod_self _
        · exact Nat.mod_eq_of_lt (by omega)
      rw [md _ (by omega), md _ (by omega)] at e
      split at e <;> split at e <;> omega
  · intro i hi
    by_cases a1 : i < q
    · simpa [w,show i ≤ q by omega,show i+1 ≤ q by omega] using xe i a1
    by_cases a2 : i = q
    · subst i; simpa [w] using right
    have e := fe (a + Fin.ofNat l (i-1))
    rw [next_eq_add_one hl, add_assoc, ← ofSucc hl, show i-1+1 = i by omega] at e
    simpa [w,show ¬i ≤ q by omega,show ¬i+1 ≤ q by omega] using e
  · simp [w,show ¬ l+1 ≤ q by omega, left.symm]
variable [DecidableEq V] [DecidableRel G.Adj]
omit [DecidableEq V] in
lemma row [NeZero l] (hC : #C = l) {f : Fin l → V}
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (x : V) (i : ℕ) :
    d G C x = ∑ a : Fin l, if G.Adj x (f (a + Fin.ofNat l i)) then 1 else 0 := by
  let g := fun a : Fin l => f (a + Fin.ofNat l i)
  have gi : Function.Injective g := fun _ _ e => add_right_cancel (fi e)
  classical
  have eq : univ.image g = C := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact fm _
    · rw [card_image_of_injective _ gi, card_univ, Fintype.card_fin, hC]
  unfold d N
  rw [Finset.card_filter, ← eq, sum_image gi.injOn]
lemma window [NeZero l] (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {x : ℕ → V} {r : ℕ} (le : r ≤ l+1)
    (xm : ∀ i, i < r → x i ∈ S \ C)
    (xi : ∀ i j, i < r → j < r → x i = x j → i = j)
    (xe : ∀ i, i+1 < r → G.Adj (x i) (x (i+1))) :
    (∑ i ∈ range r, d G C (x i)) ≤ l := by
  obtain ⟨f,fi,fm,fe⟩ := cycle
  have collision (a : Fin l) (i j : ℕ) (ij : i < j) (hj : j < r)
      (u : G.Adj (x i) (f (a+Fin.ofNat l i))) (v : G.Adj (x j) (f (a+Fin.ofNat l j))) : False := by
    apply avoid
    apply detour G hl sub fi fm fe (x:=fun t => x (i+t)) (q:=j-i)
      (by omega) (by omega) _ _ _ (a:=a+Fin.ofNat l i)
    · simpa using u
    · rw [add_assoc, ← ofAdd, show i+(j-i) = j by omega]
      exact v
    · intro t ht; exact xm _ (by omega)
    · intro s t hs ht h; exact Nat.add_left_cancel (xi _ _ (by omega) (by omega) h)
    · intro t ht; exact xe _ (by omega)
  calc
    _ = ∑ i ∈ range r, ∑ a : Fin l, if G.Adj (x i) (f (a+Fin.ofNat l i)) then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => row G hC fi fm _ i
    _ ≤ ∑ _ : Fin l, 1 := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [← Finset.card_filter]
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨i1,i2⟩ := mem_filter.mp hi
      obtain ⟨j1,j2⟩ := mem_filter.mp hj
      rcases lt_trichotomy i j with e | e | e
      · exact False.elim (collision a i j e (mem_range.mp j1) i2 j2)
      · exact e
      · exact False.elim (collision a j i e (mem_range.mp i1) j2 i2)
    _ = _ := by simp
lemma zero_first (w : ℕ → ℕ) (cap : (∑ i ∈ range (l+1), w i) ≤ l)
    (pair : ∀ i, i < l → 2 ≤ w i + w (i+1)) : w 0 = 0 := by
  have e : (∑ _ ∈ range l, 2) ≤ ∑ i ∈ range l, (w i + w (i+1)) :=
    sum_le_sum fun i hi => pair i (mem_range.mp hi)
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib] at e
  have e1 := sum_range_succ w l
  have e2 := sum_range_succ' w l
  omega
lemma sum_list {A : Type} (p : List A) (w : A → ℕ) (y : ℕ → A)
    (hy : ∀ i, (h : i < p.length) → y i = p[i]) :
    (p.map w).sum = ∑ i ∈ range p.length, w (y i) := by
  induction p generalizing y with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, sum_range_succ']
    have head : y 0 = a := hy 0 (by simp)
    rw [head, ih (fun i => y (i+1)) (fun i hi => hy (i+1) (by simpa)), Nat.add_comm]
lemma retained_path (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (p : List ↥(S \ C)) (nd : p.Nodup)
    (ch : p.IsChain ((retained G (d G C)).induce (↑(S \ C) : Set V)).Adj) :
    (p.map fun i => d G C i.val).sum ≤ l := by
  let _ : NeZero l := ⟨by omega⟩
  by_cases hp : p = []
  · simp [hp]
  let y := fun i : ℕ => p[i]?.getD (p.head hp)
  have hy (i : ℕ) (h : i < p.length) : y i = p[i] := by
    simp [y, List.getElem?_eq_getElem h]
  let f := fun i => d G C (y i).val
  have step (i : ℕ) (h : i+1 < p.length) :
      G.Adj (y i).val (y (i+1)).val ∧ 2 ≤ f i + f (i+1) := by
    unfold f; rw [hy _ (by omega), hy _ h]
    exact ch.getElem i h
  have bound (s r : ℕ) (sr : s+r ≤ p.length) (len : r ≤ l+1) :
      (∑ i ∈ range r, f (s+i)) ≤ l := by
    refine window G hl hC sub cycle avoid (x:=fun i => (y (s+i)).val) len
      (fun i _ => (y (s+i)).property) ?_ (fun i hi => (step (s+i) (by omega)).1)
    intro i j hi hj eq
    have e : y (s+i) = y (s+j) := Subtype.ext eq
    rw [hy _ (by omega),hy _ (by omega)] at e
    exact Nat.add_left_cancel (nd.getElem_inj_iff.mp e)
  have len : p.length ≤ l+1 := by
    by_contra h
    have z (s : ℕ) (hs : s ≤ 1) : f (s+0) = 0 :=
      zero_first (fun i => f (s+i)) (bound s (l+1) (by omega) le_rfl)
        (fun i hi => (step (s+i) (by omega)).2)
    have a : f 0 = 0 := z 0 (by decide)
    have b : f 1 = 0 := z 1 (by decide)
    have c : 2 ≤ f 0 + f 1 := (step 0 (by omega)).2
    omega
  rw [sum_list p _ y hy]
  simpa [f] using bound 0 p.length (by omega) len
omit [DecidableEq V] in
lemma degree_in (T : Finset V) (x : ↥T) :
    (G.induce (T : Set V)).degree x = d G T x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  change (∑ y : ↥T, if G.Adj x.val y.val then 1 else 0) = _
  rw [Finset.sum_coe_sort T (fun y => if G.Adj x.val y then 1 else 0)]
  exact (Finset.card_filter (G.Adj x.val) T).symm
theorem charge (hl : 2 ≤ l) (_he : l % 2 = 0) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    (∑ x ∈ S \ C, d G C x * (d (retained G (d G C)) (S \ C) x + 1)) ≤ l * #(S \ C) := by
  let U := S \ C
  let H := retained G (d G C)
  have h := PPDC.weighted_bound (H.induce (U : Set V)) (fun x => d G C x.val) l
    (retained_path G hl hC sub cycle avoid)
  change (∑ x : ↥U, d G C x.val * ((H.induce (U : Set V)).degree x + 1)) ≤
    l * Fintype.card ↥U at h
  simp only [degree_in, Fintype.card_coe] at h
  rw [sum_coe_sort U (fun x => d G C x * (d H U x + 1))] at h
  exact h
end Erdos556.EvenCore
end

-- NineBudget
section
namespace Erdos556.Nine
open Core Repair
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
variable {x y z a : Vertex 33} {X Y W T : List (Vertex 33)}
theorem sparse14 (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (nd : (X ++ T).Nodup) (sz : T.length = 14) (ft : Free c g T)
    (low : ∀ x ∈ X, contacts c x g T ≤ 2) : X.length ≤ 2 := by
  have cap := sideCapacity (by decide : 2 ≤ 4) avoid nd
    (sideBound (by decide) avoid law (List.nodup_append.mp nd).2.1 ft).2
  have full : X.countP (demand c g 4 T) = X.length := by
    apply List.countP_eq_length.mpr
    intro i hi
    have u := low i hi
    simp only [demand,decide_eq_true_eq,sz]
    omega
  omega
private theorem except14 (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (nx : X.Nodup) (nt : T.Nodup) (sz : T.length = 14) (ft : Free c g T)
    (out : ∀ x ∈ X, x ∉ W → x ∉ T)
    (low : ∀ x ∈ X, x ∉ W → contacts c x g T ≤ 2) :
    X.length ≤ W.length + 2 := by
  let p := fun i => decide (i ∈ W)
  let U := X.filter (fun i => !p i)
  have sub : ∀ i ∈ U, i ∈ X ∧ i ∉ W := by
    intro i hi
    simpa [U,p] using hi
  have sep : (U ++ T).Nodup := by
    refine List.nodup_append.mpr ⟨nx.filter _,nt,?_⟩
    intro i hi j hj e
    exact out i (sub i hi).1 (sub i hi).2 (e.symm ▸ hj)
  have cap := sparse14 avoid law sep sz ft (fun i hi => low i (sub i hi).1 (sub i hi).2)
  have inside : X.filter p ⊆ W :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have bd := (nx.filter p).length_le_of_subset inside
  have eq : (X.filter p).length + U.length = X.length := by
    simpa only [List.length_append] using (List.filter_append_perm p X).length_eq
  omega
private theorem prependFree (f : Free c g T) (miss : ∀ y ∈ T, c.color x y ≠ g) :
    Free c g (x :: T) := by
  intro i hi j hj e
  rcases List.mem_cons.mp hi with a|hi' <;> rcases List.mem_cons.mp hj with b|hj'
  · exact False.elim (e (a.trans b.symm))
  · rw [a]; exact miss _ hj'
  · rw [b,c.symmetric]; exact miss _ hi'
  · exact f _ hi' _ hj' e
structure Long (c : Coloring 33) (g : Color) (L R : Mask 33) (X : List (Vertex 33)) : Prop where
  avoid : ¬ HasMonoCycle c 9
  law : SideLaw c g 4
  nx : X.Nodup
  sz : X.length = 9
  fl : Free c g (verts L)
  fr : Free c g (verts R)
  l : size L = 13
  r : size R = 11
  disL : ∀ x ∈ X, x ∉ verts L
  disR : ∀ x ∈ X, x ∉ verts R
  hit : ∀ x ∈ X, ∃ a ∈ verts L, c.color x a = g
  miss : ∀ x ∈ X, Miss c g x R
  separate : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    ∀ a ∈ verts L, ∀ d ∈ verts L, a ≠ d →
      c.color x a = g → c.color y d = g → c.color x y ≠ g
namespace Long
private theorem triple (h : Long c g L R X)
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (p : c.color x y ≠ g) (q : c.color x z ≠ g) (t : c.color y z ≠ g) :
    ∃ i ∈ X, i ∉ [x,y,z] ∧ c.color i x = g ∧ c.color i y = g ∧ c.color i z = g := by
  let T := x :: y :: z :: verts R
  have d : T.Nodup := by
    simp only [T,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨xy,xz,h.disR _ hx⟩,⟨yz,h.disR _ hy⟩,h.disR _ hz,distinctVerts _⟩
  have f : Free c g T :=
    prependFree (prependFree (prependFree h.fr (h.miss _ hz))
      (List.forall_mem_cons.mpr ⟨t,h.miss _ hy⟩))
      (List.forall_mem_cons.mpr ⟨p,List.forall_mem_cons.mpr ⟨q,h.miss _ hx⟩⟩)
  by_contra! bad
  have bound : X.length ≤ [x,y,z].length + 2 := by
    refine except14 h.avoid h.law h.nx d (by simp [T,h.r]) f ?_ ?_
    · intro i hi ni
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
      intro m; simp [T,ni.1,ni.2.1,ni.2.2,h.disR _ hi] at m
    · intro i hi ni
      have no := bad i hi ni
      have m : contacts c i g (verts R) = 0 :=
        List.countP_eq_zero.mpr fun j hj e => h.miss i hi j hj (of_decide_eq_true e)
      unfold contacts at m
      simp only [T,contacts,List.countP_cons,m,decide_eq_true_eq]
      split_ifs <;> first | omega | solve_by_elim
  have := h.sz
  simp at bound
  omega
private theorem commonAnchor (h : Long c g L R X)
    (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y)
    (edge : c.color x y = g) {a d : Vertex 33}
    (ha : a ∈ verts L) (hd : d ∈ verts L)
    (xa : c.color x a = g) (yd : c.color y d = g) : a = d :=
  by_contra fun n => h.separate x hx y hy ne a ha d hd n xa yd edge
theorem neighbor (h : Long c g L R X) (hx : x ∈ X) :
    ∃ y ∈ X, x ≠ y ∧ c.color x y = g := by
  by_contra! bad
  let U := X.erase x
  have n : U.Nodup := h.nx.erase x
  have len : U.length = 8 := by simp [U,List.length_erase_of_mem hx,h.sz]
  have sub : U ⊆ X := List.erase_subset
  have dif : ∀ y ∈ U, x ≠ y := fun y hy eq => h.nx.not_mem_erase (eq.symm ▸ hy)
  have cl : Clique c g U := by
    intro y hy z hz ne
    by_contra no
    obtain ⟨i,hi,di,e,_⟩ := h.triple hx (sub hy) (sub hz) (dif _ hy) (dif _ hz) ne
      (bad y (sub hy) (dif _ hy)) (bad z (sub hz) (dif _ hz)) no
    exact bad i hi (fun eq => di (by simp [eq])) ((c.symmetric _ _).trans e)
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (show 0 < U.length by omega)
  obtain ⟨a,ha,ya⟩ := h.hit _ (sub hy)
  have all : ∀ z ∈ U, c.color z a = g := by
    intro z hz
    by_cases e : y = z
    · exact e ▸ ya
    obtain ⟨d,hd,zd⟩ := h.hit _ (sub hz)
    have ad := h.commonAnchor (sub hy) (sub hz) e (cl y hy z hz e) ha hd ya zd
    exact ad.symm ▸ zd
  have na : a ∉ U := fun m => h.disL _ (sub m) ha
  have ca : Clique c g (a :: U) := by
    intro i hi j hj ne
    rcases List.mem_cons.mp hi with rfl|hi' <;> rcases List.mem_cons.mp hj with rfl|hj'
    · contradiction
    · rw [c.symmetric]; exact all _ hj'
    · exact all _ hi'
    · exact cl _ hi' _ hj' ne
  exact h.avoid (cliqueCycle ca (List.nodup_cons.mpr ⟨na,n⟩) (by decide)
    (by rw [List.length_cons,len]))
theorem uniqueContact (h : Long c g L R X) (hx : x ∈ X)
    {a d : Vertex 33} (ha : a ∈ verts L) (hd : d ∈ verts L)
    (xa : c.color x a = g) (xd : c.color x d = g) : a = d := by
  obtain ⟨y,hy,ne,e⟩ := h.neighbor hx
  obtain ⟨t,ht,yt⟩ := h.hit _ hy
  exact (h.commonAnchor hx hy ne e ha ht xa yt).trans
    (h.commonAnchor hx hy ne e hd ht xd yt).symm
theorem priceOne (h : Long c g L R X) (hx : x ∈ X) : contacts c x g (verts L) = 1 := by
  obtain ⟨a,ha,e⟩ := h.hit _ hx
  let p := fun i => decide (c.color x i = g)
  have singleton : ((verts L).filter p).Perm [a] := by
    apply (List.perm_ext_iff_of_nodup ((distinctVerts L).filter p) (by simp)).mpr
    intro i
    rw [List.mem_filter,List.mem_singleton]
    exact ⟨fun t => h.uniqueContact hx t.1 ha (of_decide_eq_true t.2) e,
      by intro eq; subst i; simp [p,ha,e]⟩
  rw [contacts,List.countP_eq_length_filter]
  exact singleton.length_eq
theorem sameAnchor (h : Long c g L R X) (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) (ha : a ∈ verts L) (xa : c.color x a = g)
    (ya : c.color y a = g) : c.color x y = g := by
  by_contra bad
  let U := (verts L).erase a
  let T := x :: y :: U
  have u : U ⊆ verts L := List.erase_subset
  have nx : x ∉ U := fun m => h.disL _ hx (u m)
  have ny : y ∉ U := fun m => h.disL _ hy (u m)
  have miss : ∀ i ∈ X, c.color i a = g → ∀ z ∈ U, c.color i z ≠ g := by
    intro i hi e z hz t
    have eq := h.uniqueContact hi ha (u hz) e t
    exact (distinctVerts L).not_mem_erase (eq.symm ▸ hz)
  have nt : T.Nodup := List.nodup_cons.mpr ⟨by simp [ne,nx],
    List.nodup_cons.mpr ⟨ny,(distinctVerts L).erase a⟩⟩
  have fu : Free c g U := fun i hi j hj => h.fl _ (u hi) _ (u hj)
  have ft : Free c g T :=
    prependFree (prependFree fu (miss _ hy ya))
      (List.forall_mem_cons.mpr ⟨bad,miss _ hx xa⟩)
  have sz : T.length = 14 := by simp [T,U,List.length_erase_of_mem ha,h.l]
  have bound : X.length ≤ [x,y].length + 2 := by
    refine except14 h.avoid h.law h.nx nt sz ft ?_ ?_
    · intro i hi ni
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
      intro mem
      have no : i ∉ U := fun m => h.disL _ hi (u m)
      simp [T,ni.1,ni.2,no] at mem
    · intro i hi ni
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
      by_cases t : c.color i a = g
      · have z : contacts c i g U = 0 :=
          List.countP_eq_zero.mpr (fun j hj e => miss _ hi t _ hj (of_decide_eq_true e))
        unfold contacts at z
        simp only [T,contacts,List.countP_cons,z]
        split_ifs <;> omega
      · obtain ⟨d,hd,e⟩ := h.hit _ hi
        have dif : d ≠ a := fun eq => t (eq ▸ e)
        have ix := h.separate _ hi _ hx ni.1 _ hd _ ha dif e xa
        have iy := h.separate _ hi _ hy ni.2 _ hd _ ha dif e ya
        have p := h.priceOne hi
        unfold contacts at p
        simp [T,U,contacts,ix,iy,t,List.countP_erase,p]
  have := h.sz
  simp at bound
  omega
theorem twoClasses (h : Long c g L R X)
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (p : c.color x y ≠ g) (q : c.color x z ≠ g) : c.color y z = g := by
  by_contra t
  obtain ⟨i,hi,no,ix,iy,_⟩ := h.triple hx hy hz xy xz yz p q t
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
  obtain ⟨a,ha,e⟩ := h.hit _ hi
  obtain ⟨d,hd,j⟩ := h.hit _ hx
  obtain ⟨b,hb,l⟩ := h.hit _ hy
  have ad := h.commonAnchor hi hx no.1 ix ha hd e j
  have ab := h.commonAnchor hi hy no.2.1 iy ha hb e l
  exact p (h.sameAnchor hx hy xy ha (ad.symm ▸ j) (ab.symm ▸ l))
private theorem smallClass (h : Long c g L R X) (sub : Y ⊆ X)
    (nd : Y.Nodup) (cl : Clique c g Y) : Y.length ≤ 7 := by
  by_contra! big
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < Y.length by omega)
  obtain ⟨a,ha,e⟩ := h.hit _ (sub hi)
  have all : ∀ y ∈ Y, c.color y a = g := by
    intro y hy
    by_cases n : i = y
    · exact n ▸ e
    obtain ⟨d,hd,t⟩ := h.hit _ (sub hy)
    have eq := h.commonAnchor (sub hi) (sub hy) n (cl i hi y hy n) ha hd e t
    exact eq.symm ▸ t
  have no : a ∉ Y := fun m => h.disL _ (sub m) ha
  have ca : Clique c g (a :: Y) := by
    intro i hi j hj ne
    rcases List.mem_cons.mp hi with rfl|hi' <;> rcases List.mem_cons.mp hj with rfl|hj'
    · contradiction
    · rw [c.symmetric]; exact all _ hj'
    · exact all _ hi'
    · exact cl _ hi' _ hj' ne
  exact h.avoid (cliqueCycle ca (List.nodup_cons.mpr ⟨no,nd⟩)
    (by decide) (by rw [List.length_cons]; omega))
theorem partition (h : Long c g L R (verts (outside B))) :
    ∃ P Q : Mask 33, Apart P Q ∧ join P Q = outside B ∧
      size P ≤ 7 ∧ size Q ≤ 7 ∧ cut c g P Q = 0 := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos
    (show 0 < (verts (outside B)).length by rw [h.sz]; decide)
  obtain ⟨a,ha,e⟩ := h.hit _ hi
  let P : Mask 33 := fun x => outside B x && decide (c.color x a = g)
  let Q : Mask 33 := fun x => outside B x && !decide (c.color x a = g)
  have pm (j) : j ∈ verts P ↔ j ∈ verts (outside B) ∧ c.color j a = g := by simp [P]
  have qm (j) : j ∈ verts Q ↔ j ∈ verts (outside B) ∧ c.color j a ≠ g := by simp [Q]
  have ap : Apart P Q := by
    intro j hj
    simp [P] at hj
    simp [Q,hj]
  have un : join P Q = outside B := by
    funext j
    by_cases t : c.color j a = g <;> simp [join,P,Q,t]
  have no : ∀ x ∈ verts P, ∀ y ∈ verts Q, c.color x y ≠ g := by
    intro x hx y hy ey
    obtain ⟨sx,ex⟩ := (pm _).mp hx
    obtain ⟨sy,ny⟩ := (qm _).mp hy
    have n : x ≠ y := fun eq => ny (eq ▸ ex)
    obtain ⟨d,hd,dy⟩ := h.hit _ sy
    have eq := h.commonAnchor sx sy n ey ha hd ex dy
    exact ny (eq.symm ▸ dy)
  refine ⟨P,Q,ap,un,?_,?_,?_⟩
  · rw [← verts_length]
    refine h.smallClass (fun _ t => ((pm _).mp t).1) (distinctVerts _) ?_
    intro x hx y hy ne
    obtain ⟨sx,ex⟩ := (pm _).mp hx
    obtain ⟨sy,ey⟩ := (pm _).mp hy
    exact h.sameAnchor sx sy ne ha ex ey
  · rw [← verts_length]
    refine h.smallClass (fun _ t => ((qm _).mp t).1) (distinctVerts _) ?_
    intro x hx y hy ne
    obtain ⟨sx,ex⟩ := (qm _).mp hx
    obtain ⟨sy,ey⟩ := (qm _).mp hy
    have ip := (pm _).mpr ⟨hi,e⟩
    exact h.twoClasses hi sx sy (fun t => ex (t ▸ e)) (fun t => ey (t ▸ e))
      ne (no _ ip _ hx) (no _ ip _ hy)
  · rw [cutProduct c g ap]
    apply List.countP_eq_zero.mpr
    rintro ⟨x,y⟩ hx t
    rw [List.mem_product] at hx
    exact no _ hx.1 _ hx.2 (of_decide_eq_true t)
end Long
theorem completeCap (c : Coloring 33) (g : Color) (A : Mask 33) :
    2*e c g A + size A ≤ size A * size A := by
  generalize h : size A = n
  induction n generalizing A with
  | zero =>
    have no : Free c g (verts A) := by
      have empty : verts A = [] := List.eq_nil_of_length_eq_zero (by rw [verts_length,h])
      simp [empty,Free]
    rw [freeEdges no]
  | succ n ih =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos
      (show 0 < (verts A).length by rw [verts_length,h]; omega)
    have mem := mem_verts.mp hx
    have ap : Apart (dropOne A x) (one x) := addOne (by simp [dropOne])
    have eq : join (dropOne A x) (one x) = A := by
      funext i
      by_cases t : i = x
      · simp [join,dropOne,one,t,mem]
      · simp [join,dropOne,one,t]
    have len := size_join ap
    rw [eq,h,size_one] at len
    have lower := ih _ (show size (dropOne A x) = n by omega)
    have cap := cutBound c g ap
    rw [size_one,Nat.mul_one] at cap
    have no : Free c g (verts (one x)) := by
      rw [verts_one]
      intro i hi j hj ne
      exact False.elim (ne ((List.mem_singleton.mp hi).trans (List.mem_singleton.mp hj).symm))
    have ed := e_join c g ap
    rw [eq,freeEdges no] at ed
    rw [Nat.succ_mul n (n+1),Nat.mul_succ n n]
    omega
theorem cutSum (c : Coloring 33) (g : Color) (ap : Apart L R) :
    cut c g L R = ((verts L).map (fun x => contacts c x g (verts R))).sum := by
  rw [cutProduct c g ap]
  generalize verts L = U
  induction U with
  | nil => simp
  | cons i U ih =>
    simp [List.product_cons,List.countP_append,List.countP_map,ih,contacts,Function.comp_def]
theorem Long.budget (h : Long c g L R (verts (outside B))) (union : join L R = B) (lr : Apart L R) :
    e c g (outside B) + cut c g (outside B) B ≤ 31 := by
  obtain ⟨P,Q,ap,un,p,q,zero⟩ := h.partition
  have len := h.sz
  rw [verts_length] at len
  have sum := size_join ap
  rw [un,len] at sum
  have ed := e_join c g ap
  rw [un,zero] at ed
  have cp := completeCap c g P
  have cq := completeCap c g Q
  have a : Apart (outside B) B := by simp [Apart,outside]
  have cross := cutSum c g a
  have costs : ∀ x ∈ verts (outside B), contacts c x g (verts B) = 1 := by
    intro x hx
    have price := h.priceOne hx
    have miss : contacts c x g (verts R) = 0 := List.countP_eq_zero.mpr
      (fun y hy e => h.miss _ hx _ hy (of_decide_eq_true e))
    have perm : (verts B).Perm (verts L ++ verts R) := union ▸ verts_join lr
    unfold contacts at *
    rw [perm.countP_eq,List.countP_append,price,miss]
  rw [List.map_congr_left costs] at cross
  simp [len] at cross
  have cases : size P = 2 ∨ size P = 3 ∨ size P = 4 ∨ size P = 5 ∨ size P = 6 ∨ size P = 7 := by omega
  rcases cases with t|t|t|t|t|t <;> rw [t] at cp sum <;>
    have v : size Q = 9-size P := by omega
  all_goals rw [v,t] at cq; omega
theorem decompose (c : Coloring 33) (g : Color) (B : Mask 33) :
    e c g (whole 33) = e c g (outside B) + e c g B + cut c g (outside B) B := by
  have ap : Apart (outside B) B := by simp [Apart,outside]
  have eq : join (outside B) B = whole 33 := by
    funext i
    cases h : B i <;> simp [join,whole,outside,h]
  exact eq ▸ e_join c g ap
private theorem asymmetric (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fl : Free c g (verts L)) (fr : Free c g (verts R))
    (l : size L = 13) (r : size R = 11) (sz : size B = 24)
    (ap : Apart L R) (un : join L R = B)
    (single : ∀ x, B x = false → Miss c g x L ∨ Miss c g x R)
    (all : ∀ x, B x = false → ¬Miss c g x L)
    (same : Same c g B L) :
    e c g (outside B) + cut c g (outside B) B ≤ 31 := by
  have out : ∀ i ∈ verts (outside B), B i = false := by simp [outside]
  have prop : Long c g L R (verts (outside B)) := by
    refine ⟨avoid,law,distinctVerts _,?_,fl,fr,l,r,?_,?_,?_,
      fun i hi => (single i (out i hi)).resolve_left (all i (out i hi)),?_⟩
    · rw [verts_length]
      have := outside_count B
      omega
    · intro i hi t
      have li := mem_verts.mp t
      have bi : B i = true := by rw [←un]; simp [join,li]
      exact Bool.false_ne_true ((out i hi).symm.trans bi)
    · intro i hi t
      have ri := mem_verts.mp t
      have bi : B i = true := by rw [←un]; simp [join,ri]
      exact Bool.false_ne_true ((out i hi).symm.trans bi)
    · intro i hi
      have e := all i (out i hi)
      unfold Miss at e
      push Not at e
      exact e
    · intro i hi j hj n a ha d hd ne
      exact separated avoid same (out i hi) (out j hj) n ha hd ne
  exact prop.budget un ap
theorem Setup.balanced (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (even : Even14 c g) (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R) (sz : size B = 24) :
    size L = 12 ∧ size R = 12 := by
  obtain ⟨_,l,r,hl,hr⟩ := h.enhanced avoid even opp left right
  have law := even
  have side := fun i hi => oneSide (x := i) avoid opp hi
  have sum := h.split
  have dec := decompose c g B
  have dense := h.dense
  have bd := h.bound
  by_cases t : size L = 13
  · have s : size R = 11 := by omega
    have cap := asymmetric avoid law h.fl h.fr t s sz h.ap h.union side (hl t) left
    rw [t,s] at bd
    omega
  by_cases q : size R = 13
  · have s : size L = 11 := by omega
    have sep : Apart R L := by
      intro i ri
      by_cases l : L i = true
      · exact False.elim (Bool.false_ne_true ((h.ap i l).symm.trans ri))
      · exact Bool.eq_false_iff.mpr l
    have un : join R L = B := by
      rw [← h.union]
      funext i
      simp [join,Bool.or_comm]
    have cap := asymmetric avoid law h.fr h.fl q s sz sep un
      (fun i hi => (side i hi).symm) (hr q) right
    rw [q,s] at bd
    omega
  omega
theorem missingClique (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fr : Free c g (verts R)) (r : size R = 12) (nx : X.Nodup)
    (out : ∀ i ∈ X, i ∉ verts R) (many : 5 ≤ X.length)
    (miss : ∀ i ∈ X, Miss c g i R) : Clique c g X := by
  intro x hx y hy ne
  by_contra bad
  let T := x :: y :: verts R
  have d : T.Nodup := List.nodup_cons.mpr ⟨by simp only [List.mem_cons,not_or]; exact ⟨ne,out _ hx⟩,
    List.nodup_cons.mpr ⟨out _ hy,distinctVerts _⟩⟩
  have f : Free c g T := prependFree (prependFree fr (miss _ hy))
    (List.forall_mem_cons.mpr ⟨bad,miss _ hx⟩)
  have bound : X.length ≤ [x,y].length + 2 := by
    refine except14 avoid law nx d (by simp [T,r]) f ?_ ?_
    · intro i hi ni
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
      intro mem
      simp [T,ni.1,ni.2,out _ hi] at mem
    · intro i hi _
      have z : contacts c i g (verts R) = 0 := List.countP_eq_zero.mpr
        (fun j hj t => miss i hi j hj (of_decide_eq_true t))
      unfold contacts at z
      simp only [T,contacts,List.countP_cons,z]
      split_ifs <;> omega
  simp at bound
  omega
private theorem fiveRich (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fr : Free c g (verts R)) (r : size R = 12)
    (n : (X ++ Y).Nodup) (sz : X.length + Y.length = 9)
    (out : ∀ i ∈ X ++ Y, i ∉ verts R)
    (miss : ∀ i ∈ Y, Miss c g i R) (hx : x ∈ Y) (hy : y ∈ Y)
    (ne : x ≠ y) (bad : c.color x y ≠ g) :
    ∃ H : List (Vertex 33), H.Nodup ∧ H ⊆ X ∧ 5 ≤ H.length ∧
      ∀ i ∈ H, 3 ≤ contacts c i g (x :: y :: verts R) := by
  let T := x :: y :: verts R
  have mx := List.mem_append_right X hx
  have my := List.mem_append_right X hy
  have d : T.Nodup := List.nodup_cons.mpr
    ⟨by simp only [List.mem_cons,not_or]; exact ⟨ne,out _ mx⟩,
      List.nodup_cons.mpr ⟨out _ my,distinctVerts _⟩⟩
  have f : Free c g T := prependFree (prependFree fr (miss _ hy))
    (List.forall_mem_cons.mpr ⟨bad,miss _ hx⟩)
  let p := fun i => decide (3 ≤ contacts c i g T)
  let H := X.filter p
  have sub : H ⊆ X := fun _ h => (List.mem_filter.mp h).1
  refine ⟨H,(List.nodup_append.mp n).1.filter _,sub,?_,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩
  have b : (X ++ Y).length ≤ (x :: y :: H).length + 2 := by
    refine except14 avoid law n d (by simp [T,r]) f ?_ ?_
    · intro i hi ni
      simp only [List.mem_cons,not_or] at ni
      intro mem
      simp [T,ni.1,ni.2.1,out _ hi] at mem
    · intro i hi ni
      rcases List.mem_append.mp hi with xx|yy
      · by_contra! e
        exact ni (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_filter.mpr ⟨xx,decide_eq_true e⟩)))
      · have z : contacts c i g (verts R) = 0 :=
          List.countP_eq_zero.mpr (fun j hj t => miss _ yy _ hj (of_decide_eq_true t))
        unfold contacts at z
        simp only [T,contacts,List.countP_cons,z]
        split_ifs <;> omega
  simp only [List.length_cons,List.length_append] at b
  omega
private theorem insertFive (avoid : ¬ HasMonoCycle c 9)
    (cl : Clique c g X) (d : (Y ++ X).Nodup) (s : 5 ≤ X.length)
    (big : 9 ≤ X.length + Y.length)
    (rich : ∀ i ∈ Y, ∃ H : List (Vertex 33), H.Nodup ∧ H ⊆ X ∧
      5 ≤ H.length ∧ ∀ j ∈ H, c.color i j = g) : False := by
  obtain ⟨dy,dx,sep⟩ := List.nodup_append.mp d
  have u : X.length ≤ 8 := by
    by_contra! t
    exact avoid (cliqueCycle cl dx (by decide) t)
  let W := Y.take (9-X.length)
  have n : (W ++ X).Nodup := List.nodup_append.mpr
    ⟨dy.sublist (List.take_sublist _ _),dx,fun i hi => sep _ (List.mem_of_mem_take hi)⟩
  refine avoid (repairedInsertion (k := 4) (d := 8-X.length) (by decide) (by omega)
    (by simp only [W,List.length_take]; omega) n cl ?_)
  intro i hi
  obtain ⟨H,dh,sh,lh,r⟩ := rich i (List.mem_of_mem_take hi)
  exact ⟨H,dh,sh,by omega,r⟩
private theorem anchors (avoid : ¬ HasMonoCycle c 9) (same : Same c g B R)
    (out : ∀ i ∈ X, B i = false) (cl : Clique c g X)
    (n : W.Nodup) (sub : W ⊆ X) (many : 5 ≤ W.length)
    (rich : ∀ i ∈ W, 3 ≤ contacts c i g (x :: y :: verts R)) :
    ∃ a ∈ verts R, ∀ i ∈ W, c.color x i = g ∧ c.color y i = g ∧ c.color a i = g := by
  have hit : ∀ i ∈ W, ∃ a ∈ verts R, c.color i a = g := by
    intro i hi
    have bound := rich _ hi
    have pos : 0 < contacts c i g (verts R) := by
      unfold contacts at *
      simp only [List.countP_cons] at bound
      split_ifs at bound <;> omega
    obtain ⟨a,ha,e⟩ := List.countP_pos_iff.mp pos
    exact ⟨a,ha,of_decide_eq_true e⟩
  have equal : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ∀ a ∈ verts R, ∀ d ∈ verts R,
      c.color i a = g → c.color j d = g → a = d := by
    intro i hi j hj ne a ha d hd e t
    by_contra dif
    exact separated avoid same (out _ (sub hi)) (out _ (sub hj)) ne ha hd dif e t
      (cl _ (sub hi) _ (sub hj) ne)
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < W.length by omega)
  obtain ⟨a,ha,e⟩ := hit i hi
  have common : ∀ j ∈ W, c.color j a = g := by
    intro j hj
    by_cases ne : i = j
    · exact ne ▸ e
    obtain ⟨d,hd,t⟩ := hit j hj
    exact (equal _ hi _ hj ne _ ha _ hd e t).symm ▸ t
  refine ⟨a,ha,?_⟩
  intro j hj
  have t : 0 < (W.erase j).length := by rw [List.length_erase_of_mem hj]; omega
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos t
  have zw := List.mem_of_mem_erase hz
  have zj : z ≠ j := fun eq => n.not_mem_erase (eq ▸ hz)
  let p := fun v => decide (c.color j v = g)
  have s : (verts R).filter p ⊆ [a] := by
    intro v hv
    obtain ⟨mv,jv⟩ := List.mem_filter.mp hv
    exact List.mem_singleton.mpr (equal _ zw _ hj zj _ ha _ mv (common _ zw)
      (of_decide_eq_true jv)).symm
  have u : contacts c j g (verts R) ≤ 1 := by
    rw [contacts,List.countP_eq_length_filter]
    exact ((distinctVerts R).filter p).length_le_of_subset s
  have t := rich j hj
  unfold contacts at u t
  simp only [List.countP_cons,decide_eq_true_eq] at t
  rw [c.symmetric x j,c.symmetric y j,c.symmetric a j]
  split_ifs at t <;> first | omega | exact ⟨by assumption,by assumption,common j hj⟩
private def Rich (c : Coloring 33) (g : Color) (X : List (Vertex 33)) (i : Vertex 33) :=
  ∃ H : List (Vertex 33), H.Nodup ∧ H ⊆ X ∧ 5 ≤ H.length ∧ ∀ j ∈ H, c.color i j = g
private theorem completeRich (sz : X.length = 5) (r : Rich c g X x) :
    ∀ i ∈ X, c.color x i = g := by
  obtain ⟨H,d,s,l,t⟩ := r
  intro i hi
  by_cases m : i ∈ H
  · exact t i m
  · have sub : i :: H ⊆ X := by
      intro j hj
      rcases List.mem_cons.mp hj with e|u
      · exact e.symm ▸ hi
      · exact s u
    have h := (List.nodup_cons.mpr ⟨m,d⟩).length_le_of_subset sub
    rw [List.length_cons] at h
    omega
private theorem pathFour (avoid : ¬ HasMonoCycle c 9)
    (n : (X ++ Y).Nodup) (sz : X.length = 5) (sy : Y.length = 4)
    (cl : Clique c g X) (hx : x ∈ Y) (hy : y ∈ Y) (ne : x ≠ y)
    (rx : Rich c g X x) (ry : Rich c g X y)
    (all : ∀ z ∈ Y, z ≠ x → z ≠ y → ∀ i ∈ Y, z ≠ i → c.color z i = g) :
    False := by
  obtain ⟨nx,ny,sep⟩ := List.nodup_append.mp n
  have hy' : y ∈ Y.erase x := (List.mem_erase_of_ne ne.symm).mpr hy
  have eq : ((Y.erase x).erase y).length = 2 := by
    rw [List.length_erase_of_mem hy',List.length_erase_of_mem hx,sy]
  obtain ⟨z,w,e⟩ : ∃ z w, (Y.erase x).erase y = [z,w] := by
    generalize (Y.erase x).erase y = L at *
    cases L with
    | nil => simp at eq
    | cons z L =>
      cases L with
      | nil => simp at eq
      | cons w L =>
        simp at eq
        exact ⟨z,w,by simp [eq]⟩
  have p : Y.Perm [x,y,z,w] := by
    have t := (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x)
    rwa [e] at t
  have d := p.nodup ny
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at d
  have hz : z ∈ Y := p.mem_iff.mpr (by simp)
  have hw : w ∈ Y := p.mem_iff.mpr (by simp)
  have az := all z hz (Ne.symm d.1.2.1) (Ne.symm d.2.1.1)
  have aw := all w hw (Ne.symm d.1.2.2) (Ne.symm d.2.1.2)
  let C : Mask 33 := fun i => decide (i ∈ X)
  have nc : X ≠ [] := List.ne_nil_of_length_pos (by omega)
  have path : PathOn c g C (X.head nc) (X.getLast nc) 5 :=
    ⟨X,nx,fun _ h => mem_verts.mpr (decide_eq_true h),sz,
      List.head?_eq_some_head nc,List.getLast?_eq_some_getLast nc,
      (nx.pairwise_of_forall_ne cl).isChain⟩
  have sub : [x,z,w,y] ⊆ Y := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> assumption
  have chain : [x,z,w,y].IsChain (fun i j => c.color i j = g) := by
    simp only [List.isChain_cons_cons]
    exact ⟨(c.symmetric _ _).trans (az _ hx (Ne.symm d.1.2.1)),
      az _ hw d.2.2.1,aw _ hy (Ne.symm d.2.1.2),by simp⟩
  apply avoid
  refine closeEar (W := [x,z,w,y]) (x := x) (y := y) path ?_ ?_ rfl rfl rfl chain
    ((c.symmetric _ _).trans (completeRich sz rx _ (List.getLast_mem nc)))
    (completeRich sz ry _ (List.head_mem nc))
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨d.1.2.1,d.1.2.2,ne⟩,⟨d.2.2.1,(Ne.symm d.2.1.1)⟩,(Ne.symm d.2.1.2),by simp⟩
  · intro i hi
    exact decide_eq_false (fun m => sep i m i (sub hi) rfl)
theorem secondClique (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fr : Free c g (verts R)) (r : size R = 12)
    (n : (X ++ Y).Nodup) (sz : X.length + Y.length = 9)
    (out : ∀ i ∈ X ++ Y, i ∉ verts R)
    (miss : ∀ i ∈ Y, Miss c g i R)
    (same : Same c g B R) (ox : ∀ i ∈ X, B i = false)
    (cl : Clique c g X) (big : 5 ≤ X.length) :
    Clique c g Y := by
  obtain ⟨nx,_,sep⟩ := List.nodup_append.mp n
  have rich : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → c.color x y ≠ g →
      Rich c g X x ∧ Rich c g X y ∧ ∃ a ∈ verts R, Rich c g X a := by
    intro x hx y hy ne bad
    obtain ⟨H,d,s,l,t⟩ := fiveRich avoid law fr r n sz out miss hx hy ne bad
    obtain ⟨a,ha,h⟩ := anchors avoid same ox cl d s l t
    exact ⟨⟨H,d,s,l,fun i hi => (h i hi).1⟩,⟨H,d,s,l,fun i hi => (h i hi).2.1⟩,
      a,ha,⟨H,d,s,l,fun i hi => (h i hi).2.2⟩⟩
  intro x hx y hy ne
  by_contra bad
  obtain ⟨rx,ry,a,ha,ra⟩ := rich x hx y hy ne bad
  have ax : a ∉ X := fun m => out a (List.mem_append_left _ m) ha
  have ay : a ∉ Y := fun m => out a (List.mem_append_right _ m) ha
  have pre : ([a,x,y] ++ X).Nodup := by
    have na : a ≠ x := fun e => ay (e.symm ▸ hx)
    have nb : a ≠ y := fun e => ay (e.symm ▸ hy)
    have xx : x ∉ X := fun m => sep x m x hx rfl
    have yy : y ∉ X := fun m => sep y m y hy rfl
    simp [na,nb,ax,ne,xx,yy,nx]
  have all : ∀ i ∈ [a,x,y], Rich c g X i := by
    simp only [List.forall_mem_cons]
    exact ⟨ra,rx,ry,by simp⟩
  have len : X.length = 5 := by
    by_contra t
    exact insertFive avoid cl pre big (by simp; omega) all
  apply pathFour avoid n len (by omega) cl hx hy ne rx ry
  intro z hz zx zy i hi zi
  by_contra t
  have rz := (rich z hz i hi zi t).1
  have za : z ≠ a := fun e => ay (e ▸ hz)
  have zz : z ∉ X := fun m => sep z m z hz rfl
  have plus : ([z,a,x,y] ++ X).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,pre⟩
    simp [za,zx,zy,zz]
  exact insertFive avoid cl plus big (by simp [len])
    (List.forall_mem_cons.mpr ⟨rz,all⟩)
structure Balanced (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (X Y : List (Vertex 33)) : Prop where
  avoid : ¬ HasMonoCycle c 9
  law : SideLaw c g 4
  l : size L = 12
  r : size R = 12
  union : join L R = B
  ap : Apart L R
  fr : Free c g (verts R)
  n : (X ++ Y).Nodup
  sz : X.length + Y.length = 9
  big : 5 ≤ X.length
  out : ∀ i ∈ X ++ Y, B i = false
  missL : ∀ i ∈ X, Miss c g i L
  missR : ∀ i ∈ Y, Miss c g i R
  see : ∀ i ∈ Y, ∃ a ∈ verts L, c.color i a = g
  clX : Clique c g X
  clY : Clique c g Y
  left : Same c g B L
  right : Same c g B R
namespace Balanced
private theorem outsideR (h : Balanced c g B L R X Y) :
    ∀ i ∈ X ++ Y, i ∉ verts R := by
  intro i hi ri
  have b : B i = true := by rw [←h.union]; simp [join,mem_verts.mp ri]
  exact Bool.false_ne_true ((h.out _ hi).symm.trans b)
theorem witnesses (h : Balanced c g B L R X Y) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ¬Miss c g x R ∧ ¬Miss c g y R := by
  have many := h.big
  have len : (X ++ Y).length = 9 := by rw [List.length_append,h.sz]
  have existsHit : ∃ x ∈ X, ¬ Miss c g x R := by
    by_contra! bad
    have miss : ∀ i ∈ X ++ Y, Miss c g i R :=
      fun i hi => (List.mem_append.mp hi).elim (bad i) (h.missR i)
    have cl := missingClique h.avoid h.law h.fr h.r h.n h.outsideR (by omega) miss
    exact h.avoid (cliqueCycle cl h.n (by decide) len.ge)
  obtain ⟨x,hx,hit⟩ := existsHit
  by_contra! bad
  let W := (X.erase x) ++ Y
  have p : (X ++ Y).Perm (x :: W) := (List.perm_cons_erase hx).append_right Y
  have d := p.nodup h.n
  have nw := (List.nodup_cons.mp d).2
  have sub : W ⊆ X ++ Y := fun _ hi => p.mem_iff.mpr (List.mem_cons_of_mem _ hi)
  have l := p.length_eq
  rw [List.length_cons] at l
  have miss : ∀ i ∈ W, Miss c g i R := by
    intro i hi
    have ne : x ≠ i := fun e => (List.nodup_cons.mp d).1 (e.symm ▸ hi)
    exact (List.mem_append.mp (sub hi)).elim (fun t => bad x hx i t ne hit) (h.missR i)
  have cl := missingClique h.avoid h.law h.fr h.r nw
    (fun i hi => h.outsideR _ (sub hi)) (by omega) miss
  refine h.avoid (repairedInsertion (k := 4) (d := 0) (X := [x]) (C := W) (by decide)
    (by omega) rfl d cl ?_)
  intro i hi
  obtain rfl := List.mem_singleton.mp hi
  have dx := (List.nodup_append.mp h.n).1
  exact ⟨_,dx.erase _,List.subset_append_left _ _,by rw [List.length_erase_of_mem hx]; omega,
    fun j hj => h.clX _ hx _ (List.mem_of_mem_erase hj)
      (fun e => dx.not_mem_erase (e.symm ▸ hj))⟩
def Anchored (c : Coloring 33) (g : Color) (X : List (Vertex 33))
    (R : Mask 33) (a : Vertex 33) : Prop :=
  a ∈ verts R ∧ (∀ i ∈ X, ∀ d ∈ verts R, c.color i d = g → d = a) ∧
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ c.color x a = g ∧ c.color y a = g
private theorem anchor (avoid : ¬ HasMonoCycle c 9) (same : Same c g B R)
    (out : ∀ i ∈ X, B i = false) (cl : Clique c g X)
    (see : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ¬Miss c g x R ∧ ¬Miss c g y R) :
    ∃ a, Anchored c g X R a := by
  obtain ⟨x,hx,y,hy,ne,s,t⟩ := see
  unfold Miss at s t
  push Not at s t
  obtain ⟨a,ha,xa⟩ := s
  obtain ⟨d,hd,yd⟩ := t
  have eq : a = d := by
    by_contra dif
    exact separated avoid same (out _ hx) (out _ hy) ne ha hd dif xa yd (cl _ hx _ hy ne)
  subst d
  refine ⟨a,ha,?_,x,hx,y,hy,ne,xa,yd⟩
  intro z hz d hd zd
  by_contra dif
  by_cases zx : z = x
  · exact separated avoid same (out _ hz) (out _ hy) (by rw [zx]; exact ne)
      hd ha dif zd yd (cl _ hz _ hy (by rw [zx]; exact ne))
  · exact separated avoid same (out _ hz) (out _ hx) zx
      hd ha dif zd xa (cl _ hz _ hx zx)
theorem anchorsBoth (h : Balanced c g B L R X Y) :
    X.length ≤ 7 ∧ 2 ≤ Y.length ∧
      (∃ a, Anchored c g X R a) ∧ (∃ d, Anchored c g Y L d) := by
  obtain ⟨a,sa⟩ := anchor h.avoid h.right (fun i hi => h.out i (List.mem_append_left _ hi))
    h.clX h.witnesses
  obtain ⟨dx,dy,_⟩ := List.nodup_append.mp h.n
  have bound : X.length ≤ 7 := by
    by_contra! large
    have hi : X.length ≤ 8 := by
      by_contra! big
      exact h.avoid (cliqueCycle h.clX dx (by decide) big)
    obtain ⟨x,hx,y,hy,ne,xa,ya⟩ := sa.2.2
    have ax : a ∉ X := fun t => h.outsideR a (List.mem_append_left _ t) sa.1
    refine h.avoid (repairedInsertion (k := 4) (d := 0) (X := [a]) (C := X) (by decide)
      (by omega) rfl (List.nodup_cons.mpr ⟨ax,dx⟩) h.clX ?_)
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    refine ⟨[x,y],by simp [ne],?_,by simp,?_⟩
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl <;> assumption
    · simp only [List.forall_mem_cons]
      exact ⟨(c.symmetric _ _).trans xa,(c.symmetric _ _).trans ya,by simp⟩
  have sz := h.sz
  have see : ∀ i ∈ Y, ¬Miss c g i L := by
    intro i hi bad
    obtain ⟨d,hd,e⟩ := h.see i hi
    exact bad _ hd e
  refine ⟨bound,by omega,⟨a,sa⟩,anchor h.avoid h.left
    (fun i hi => h.out i (List.mem_append_right _ hi)) h.clY ?_⟩
  have g0 : 0 < Y.length := by omega
  have g1 : 1 < Y.length := by omega
  exact ⟨_,List.getElem_mem g0,_,List.getElem_mem g1,
    fun e => Nat.zero_ne_one ((List.getElem_inj dy).mp e),see _ (List.getElem_mem g0),
    see _ (List.getElem_mem g1)⟩
end Balanced
private theorem cliqueWalk (cl : Clique c g X) (dx : X.Nodup)
    (s : 2 ≤ X.length) (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y) :
    ∃ P : List (Vertex 33), P.Nodup ∧ P ⊆ X ∧ P.length = X.length ∧
      P.head? = some x ∧ P.getLast? = some y ∧
      P.IsChain (fun i j => c.color i j = g) := by
  by_cases t : X.length = 2
  · refine ⟨[x,y],by simp [ne],?_,by simp [t],rfl,rfl,by simp [List.isChain_cons_cons,cl _ hx _ hy ne]⟩
    intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> assumption
  exact corePath (by omega) le_rfl dx (List.Subset.refl _) cl hx hy ne
theorem exteriorStar (avoid : ¬ HasMonoCycle c 9) (dx : (X ++ Y).Nodup)
    (sz : X.length + Y.length = 9) (a : 2 ≤ X.length) (b : 2 ≤ Y.length)
    (cx : Clique c g X) (cy : Clique c g Y) :
    (∃ u ∈ X, ∀ i ∈ X, ∀ j ∈ Y, c.color i j = g → i = u) ∨
    (∃ u ∈ Y, ∀ i ∈ X, ∀ j ∈ Y, c.color i j = g → j = u) := by
  apply crossingStar (by omega)
  intro i hi j hj v hv w hw iv jw
  by_contra! bad
  obtain ⟨n,n',sep⟩ := List.nodup_append.mp dx
  obtain ⟨P,np,sp,lp,hp,tp,cp⟩ := cliqueWalk cx n a hi hj bad.1
  obtain ⟨Q,nq,sq,lq,hq,tq,cq⟩ := cliqueWalk cy n' b hw hv bad.2.symm
  let D : Mask 33 := fun k => decide (k ∈ X)
  have path : PathOn c g D i j X.length :=
    ⟨P,np,fun k hk => mem_verts.mpr (decide_eq_true (sp hk)),lp,hp,tp,cp⟩
  exact avoid (closeEar path nq
    (fun k hk => decide_eq_false (fun e => sep k e k (sq hk) rfl))
    (by omega) hq tq cq jw ((c.symmetric _ _).trans iv))
variable {P Q : Mask 33}
private theorem starCost (ap : Apart P Q)
    (sp : size P ≤ 7) (sq : size Q ≤ 7)
    (star : (∃ u ∈ verts P, ∀ i ∈ verts P, ∀ j ∈ verts Q, c.color i j = g → i = u) ∨
      (∃ u ∈ verts Q, ∀ i ∈ verts P, ∀ j ∈ verts Q, c.color i j = g → j = u)) :
    cut c g P Q ≤ 7 := by
  rw [cutProduct c g ap,List.countP_eq_length_filter]
  have nd : (verts P ×ˢ verts Q).Nodup := by
    change ((verts P).flatMap (fun i => (verts Q).map (fun j => (i,j)))).Nodup
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact (distinctVerts Q).map (fun _ _ h => (Prod.mk.inj h).2)
    · apply (distinctVerts P).pairwise_of_forall_ne
      intro i _ j _ ne p hi hj
      obtain ⟨x,_,eq⟩ := List.mem_map.mp hi
      obtain ⟨y,_,e⟩ := List.mem_map.mp hj
      exact ne (Prod.mk.inj (eq.trans e.symm)).1
  let f := fun q : Vertex 33 × Vertex 33 => decide (c.color q.1 q.2 = g)
  rcases star with ⟨u,_,h⟩|⟨u,_,h⟩
  · have sub : (verts P ×ˢ verts Q).filter f ⊆ ([u] ×ˢ verts Q) := by
      rintro ⟨i,j⟩ hi
      obtain ⟨m,e⟩ := List.mem_filter.mp hi
      rw [List.mem_product] at m ⊢
      exact ⟨List.mem_singleton.mpr (h _ m.1 _ m.2 (of_decide_eq_true e)),m.2⟩
    exact ((nd.filter f).length_le_of_subset sub).trans (by simp [sq])
  · have sub : (verts P ×ˢ verts Q).filter f ⊆ (verts P ×ˢ [u]) := by
      rintro ⟨i,j⟩ hi
      obtain ⟨m,e⟩ := List.mem_filter.mp hi
      rw [List.mem_product] at m ⊢
      exact ⟨m.1,List.mem_singleton.mpr (h _ m.1 _ m.2 (of_decide_eq_true e))⟩
    exact ((nd.filter f).length_le_of_subset sub).trans (by rw [List.length_product,verts_length,List.length_singleton,Nat.mul_one]; exact sp)
private theorem fullPair (l : size L = 12) (r : size R = 12)
    (ap : Apart L R) (high : 138 ≤ cut c g L R) (a : Vertex 33) :
    ∃ i ∈ verts L, ∃ j ∈ verts L, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧
      (∀ y ∈ verts R, c.color i y = g) ∧ (∀ y ∈ verts R, c.color j y = g) := by
  let p := fun i => decide (contacts c i g (verts R) = 12)
  have sum (U : List (Vertex 33)) :
      (U.map (fun i => contacts c i g (verts R))).sum ≤ 11*U.length + U.countP p := by
    induction U with
    | nil => simp
    | cons i U ih =>
      have bd : contacts c i g (verts R) ≤ 12 :=
        List.countP_le_length.trans (by rw [verts_length,r])
      rw [List.map_cons,List.sum_cons,List.length_cons,List.countP_cons]
      by_cases e : contacts c i g (verts R) = 12
      · rw [if_pos (show p i = true from decide_eq_true e)]
        omega
      · omega
  have h := sum (verts L)
  rw [←cutSum c g ap,verts_length,l,List.countP_eq_length_filter] at h
  let U := ((verts L).filter p).erase a
  have length : 2 ≤ U.length := by
    by_cases m : a ∈ (verts L).filter p
    · unfold U; rw [List.length_erase_of_mem m]; omega
    · unfold U; rw [List.erase_of_not_mem m]; omega
  have f : ∀ x ∈ U, x ∈ verts L ∧ x ≠ a ∧ ∀ y ∈ verts R, c.color x y = g := by
    intro x hx
    obtain ⟨mx,e⟩ := List.mem_filter.mp (List.mem_of_mem_erase hx)
    have t : contacts c x g (verts R) = 12 := of_decide_eq_true e
    rw [←r,←verts_length] at t
    exact ⟨mx,fun v => ((distinctVerts L).filter p).not_mem_erase (v ▸ hx),
      fun y hy => of_decide_eq_true (List.countP_eq_length.mp t y hy)⟩
  have d : U.Nodup := ((distinctVerts L).filter p).erase a
  have f0 := f _ (List.getElem_mem (by omega : 0 < U.length))
  have f1 := f _ (List.getElem_mem (by omega : 1 < U.length))
  exact ⟨_,f0.1,_,f1.1,fun e => Nat.zero_ne_one ((List.getElem_inj d).mp e),
    f0.2.1,f1.2.1,f0.2.2,f1.2.2⟩
private theorem swapApart (ap : Apart L R) : Apart R L := by
  intro i ri
  by_cases t : L i = true
  · exact False.elim (Bool.false_ne_true ((ap i t).symm.trans ri))
  · exact Bool.eq_false_iff.mpr t
private theorem swapJoin (L R : Mask 33) : join R L = join L R := by
  funext i
  simp [join,Bool.or_comm]
private theorem swapCut (c : Coloring 33) (g : Color) (L R : Mask 33) :
    cut c g R L = cut c g L R := by
  apply List.countP_congr
  intro i _
  simp [across,Bool.or_comm]
theorem shortPath (l : size L = 12) (r : size R = 12)
    (ap : Apart L R) (un : join L R = B) (high : 138 ≤ cut c g L R)
    (ha : a ∈ verts R) {d : Vertex 33} (hd : d ∈ verts L) :
    PathOn c g B a d 6 := by
  obtain ⟨i,li,j,lj,ij,id,jd,ic,jc⟩ := fullPair l r ap high d
  have hi : 138 ≤ cut c g R L := by rw [swapCut c g L R]; exact high
  obtain ⟨s,rs,t,rt,st,sa,ta,sc,tc⟩ := fullPair r l (swapApart ap) hi a
  have sep : ∀ x ∈ verts L, ∀ y ∈ verts R, x ≠ y := by
    intro x hx y hy eq
    subst y
    exact Bool.false_ne_true ((ap x (mem_verts.mp hx)).symm.trans (mem_verts.mp hy))
  have ls : ∀ x ∈ verts L, x ∈ verts B := by
    intro x hx
    rw [←un]; simp [join,mem_verts.mp hx]
  have rr : ∀ x ∈ verts R, x ∈ verts B := by
    intro x hx
    rw [←un]; simp [join,mem_verts.mp hx]
  refine ⟨[a,i,s,j,t,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨(sep _ li _ ha).symm,sa.symm,(sep _ lj _ ha).symm,ta.symm,(sep _ hd _ ha).symm⟩,
      ⟨sep _ li _ rs,ij,sep _ li _ rt,id⟩,
      ⟨(sep _ lj _ rs).symm,st,(sep _ hd _ rs).symm⟩,
      ⟨sep _ lj _ rt,jd⟩,(sep _ hd _ rt).symm,by simp⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact rr _ ha
    · exact ls _ li
    · exact rr _ rs
    · exact ls _ lj
    · exact rr _ rt
    · exact ls _ hd
  · simp only [List.isChain_cons_cons]
    exact ⟨(c.symmetric _ _).trans (ic _ ha),ic _ rs,sc _ lj,jc _ rt,tc _ hd,by simp⟩
theorem Balanced.noCross (h : Balanced c g B L R X Y)
    (high : 138 ≤ cut c g L R) : ∀ i ∈ X, ∀ j ∈ Y, c.color i j ≠ g := by
  obtain ⟨_,_,⟨a,ha⟩,_⟩ := h.anchorsBoth
  obtain ⟨x,hx,y,hy,n,xa,ya⟩ := ha.2.2
  intro i hi j hj e
  obtain ⟨z,hz,ne,za⟩ : ∃ z ∈ X, z ≠ i ∧ c.color z a = g := by
    by_cases q : x = i
    · exact ⟨y,hy,by rw [←q]; exact n.symm,ya⟩
    · exact ⟨x,hx,q,xa⟩
  obtain ⟨d,hd,jd⟩ := h.see _ hj
  have path := shortPath h.l h.r h.ap h.union high ha.1 hd
  have sep := (List.nodup_append.mp h.n).2.2
  apply h.avoid
  refine closeEar (W := [j,i,z]) (x := j) (y := z) path ?_ ?_ rfl rfl rfl ?_
    ((c.symmetric _ _).trans jd) za
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨(sep _ hi _ hj).symm,(sep _ hz _ hj).symm⟩,ne.symm,by simp⟩
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact h.out _ (List.mem_append_right _ hj)
    · exact h.out _ (List.mem_append_left _ hi)
    · exact h.out _ (List.mem_append_left _ hz)
  · simp only [List.isChain_cons_cons]
    exact ⟨(c.symmetric _ _).trans e,h.clX _ hi _ hz ne.symm,by simp⟩
private theorem onePrice (ap : Apart L R) (un : join L R = B)
    (miss : Miss c g x L) (anchor : Balanced.Anchored c g X R a)
    (hx : x ∈ X) : contacts c x g (verts B) ≤ 1 := by
  let p := fun i => decide (c.color x i = g)
  have perm : (verts B).Perm (verts L ++ verts R) := un ▸ verts_join ap
  have sub : (verts B).filter p ⊆ [a] := by
    intro i hi
    obtain ⟨m,e⟩ := List.mem_filter.mp hi
    rcases List.mem_append.mp (perm.mem_iff.mp m) with t|t
    · exact False.elim (miss i t (of_decide_eq_true e))
    · exact List.mem_singleton.mpr (anchor.2.1 x hx i t (of_decide_eq_true e))
  rw [contacts,List.countP_eq_length_filter]
  exact ((distinctVerts B).filter p).length_le_of_subset sub
theorem Balanced.budget (h : Balanced c g B L R (verts P) (verts Q))
    (ap : Apart P Q) (un : join P Q = outside B)
    (core : e c g B = cut c g L R) : e c g (whole 33) ≤ 175 := by
  obtain ⟨p,q,⟨a,ha⟩,⟨d,hd⟩⟩ := h.anchorsBoth
  have cost : ∀ i ∈ verts (outside B), contacts c i g (verts B) ≤ 1 := by
    intro i hi
    rw [←un] at hi
    rcases List.mem_append.mp ((verts_join ap).mem_iff.mp hi) with m|m
    · exact onePrice h.ap h.union (h.missL i m) ha m
    · exact onePrice (swapApart h.ap) ((swapJoin L R).trans h.union) (h.missR i m) hd m
  have bound : ∀ T : List (Vertex 33), (∀ i ∈ T, contacts c i g (verts B) ≤ 1) →
      (T.map (fun i => contacts c i g (verts B))).sum ≤ T.length := by
    intro T
    induction T with
    | nil => simp
    | cons i T ih =>
      intro t
      have a := ih (fun j hj => t j (List.mem_cons_of_mem _ hj))
      have b := t i (by simp)
      rw [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have cb := bound _ cost
  have sep : Apart (outside B) B := by simp [Apart,outside]
  rw [←cutSum c g sep,verts_length] at cb
  have sz := h.sz
  have big := h.big
  have st := exteriorStar h.avoid h.n sz (by omega) q h.clX h.clY
  rw [verts_length,verts_length] at sz
  rw [verts_length] at big p q
  have star := starCost ap p (by omega) st
  have lo := completeCap c g P
  have hi := completeCap c g Q
  have inter : e c g P + e c g Q ≤ 22 := by
    have cases : size P = 5 ∨ size P = 6 ∨ size P = 7 := by omega
    rcases cases with t|t|t <;> rw [t] at lo sz <;>
      have v : size Q = 9-size P := by omega
    all_goals rw [v,t] at hi; omega
  have outer := e_join c g ap
  rw [un] at outer
  have total := size_join ap
  rw [un,sz] at total
  have cap := cutBound c g h.ap
  rw [h.l,h.r] at cap
  rw [decompose c g B]
  by_cases large : 138 ≤ cut c g L R
  · have no : cut c g P Q = 0 := by
      rw [cutProduct c g ap]
      apply List.countP_eq_zero.mpr
      rintro ⟨i,j⟩ m t
      rw [List.mem_product] at m
      exact h.noCross large i m.1 j m.2 (of_decide_eq_true t)
    omega
  · omega
private noncomputable def misses (c : Coloring 33) (g : Color) (B L : Mask 33) : Mask 33 := by
  classical
  exact fun i => outside B i && decide (Miss c g i L)
private theorem balancedOfMany (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fl : Free c g (verts L)) (fr : Free c g (verts R))
    (l : size L = 12) (r : size R = 12) (sz : size B = 24)
    (ap : Apart L R) (un : join L R = B)
    (single : ∀ x, B x = false → Miss c g x L ∨ Miss c g x R)
    (left : Same c g B L) (right : Same c g B R)
    (core : e c g B = cut c g L R) (many : 5 ≤ size (misses c g B L)) :
    e c g (whole 33) ≤ 175 := by
  classical
  let P := misses c g B L
  let Q : Mask 33 := fun i => outside B i && !decide (Miss c g i L)
  have sep : Apart P Q := by
    intro i hi
    simp [P,misses] at hi
    simp [Q,hi]
  have union : join P Q = outside B := by
    funext i
    by_cases t : Miss c g i L <;> simp [join,P,Q,misses,t]
  have labels : (verts (outside B)).Perm (verts P ++ verts Q) := union ▸ verts_join sep
  have nd := labels.nodup (distinctVerts _)
  have out : ∀ i ∈ verts P ++ verts Q, B i = false := by
    intro i hi
    simpa [outside] using labels.mem_iff.mpr hi
  have missL : ∀ i ∈ verts P, Miss c g i L := by
    intro i hi
    simp [P,misses] at hi
    exact hi.2
  have see : ∀ i ∈ verts Q, ¬ Miss c g i L := by
    intro i hi
    simp [Q] at hi
    exact hi.2
  have missR : ∀ i ∈ verts Q, Miss c g i R := fun i hi =>
    (single i (out _ (List.mem_append_right _ hi))).resolve_left (see _ hi)
  have count : (verts P).length + (verts Q).length = 9 := by
    have t := labels.length_eq
    rw [verts_length,List.length_append] at t
    have := outside_count B
    omega
  have big : 5 ≤ (verts P).length := by rw [verts_length]; exact many
  have ol : ∀ i ∈ verts P, i ∉ verts L := by
    intro i hi li
    have bi : B i = true := by rw [←un]; simp [join,mem_verts.mp li]
    exact Bool.false_ne_true ((out i (List.mem_append_left _ hi)).symm.trans bi)
  have or' : ∀ i ∈ verts P ++ verts Q, i ∉ verts R := by
    intro i hi ri
    have bi : B i = true := by rw [←un]; simp [join,mem_verts.mp ri]
    exact Bool.false_ne_true ((out i hi).symm.trans bi)
  have cl := missingClique avoid law fl l (distinctVerts P) ol big missL
  have other := secondClique avoid law fr r nd count or' missR right
    (fun i hi => out _ (List.mem_append_left _ hi)) cl big
  have h : Balanced c g B L R (verts P) (verts Q) := by
    refine ⟨avoid,law,l,r,un,ap,fr,nd,count,big,out,missL,missR,?_,cl,other,left,right⟩
    intro i hi
    have t := see i hi
    unfold Miss at t
    push Not at t
    exact t
  exact h.budget sep union core
theorem Setup.not24 (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (even : Even14 c g) (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R) :
    size B ≠ 24 := by
  classical
  intro sz
  obtain ⟨l,r⟩ := h.balanced avoid even opp left right sz
  have law := even
  have side := fun x hx => oneSide (x := x) avoid opp hx
  have de := h.dense
  by_cases large : 5 ≤ size (misses c g B L)
  · have cap := balancedOfMany avoid law h.fl h.fr l r sz h.ap h.union side left right
      h.el large
    omega
  have many : 5 ≤ size (misses c g B R) := by
    have sub : verts (outside B) ⊆ verts (misses c g B L) ++ verts (misses c g B R) := by
      intro i hi
      have oi : B i = false := by simpa [outside] using hi
      rcases side i oi with t|t <;> simp [outside,misses,oi,t]
    have t := (distinctVerts _).length_le_of_subset sub
    simp only [List.length_append,verts_length] at t
    have := outside_count B
    omega
  have cap := balancedOfMany avoid law h.fr h.fl r l sz (swapApart h.ap)
    ((swapJoin L R).trans h.union) (fun i hi => (side i hi).symm) right left
    (h.el.trans (swapCut c g L R).symm) many
  omega
theorem even14OfAvoid (avoid : ¬ HasMonoCycle c 9) : Even14 c g :=
  sideLawExact (by decide : 4 ≤ 4) avoid
theorem Setup.strictRange (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R) :
    size B ≤ 23 := by
  have even : Even14 c g := even14OfAvoid avoid
  have le := (h.enhanced avoid even opp left right).1
  have ne := h.not24 avoid even opp left right
  omega
end Erdos556.Nine
end

-- NineEar
section
namespace Erdos556.Nine.Ear
open Core Repair
variable {c : Coloring 33} {g : Color} {B L R X Y Z P : Mask 33}
variable {x y a d : Vertex 33}
private def tour (u : Fin 4) (i : Fin 9) : Fin 9 :=
  if i.val = 0 then 8 else
    ⟨(u.val + (if i.val % 2 = 1 then i.val/2 else 8-i.val/2)) % 8,by omega⟩
private theorem tourInj : ∀ u : Fin 4, ∀ i j : Fin 9, tour u i = tour u j → i = j := by
  decide +kernel
private theorem separateTours : ∀ u v : Fin 4, u ≠ v → ∀ i j : Fin 9,
    ¬ ((tour u i = tour v j ∧ tour u (next i) = tour v (next j)) ∨
       (tour u i = tour v (next j) ∧ tour u (next i) = tour v j)) := by
  decide +kernel
private def mono (g : Color) : Coloring 33 := ⟨fun _ _ => g,fun _ _ => rfl⟩
theorem nineCap (avoid : ¬ HasMonoCycle c 9) (g : Color)
    (sz : size X = 9) : e c g X ≤ 32 := by
  have len : (verts X).length = 9 := (verts_length _).trans sz
  let f := fun i : Fin 9 => (verts X)[i.val]'(by omega)
  have inj : Function.Injective f := fun _ _ h => Fin.ext ((List.getElem_inj (distinctVerts X)).mp h)
  have mem : ∀ i, X (f i) = true := fun i => mem_verts.mp (List.getElem_mem _)
  have fail : ∀ u, ∃ i, c.color (f (tour u i)) (f (tour u (next i))) ≠ g := by
    intro u
    by_contra! h
    exact avoid ⟨fun i => f (tour u i),g,fun i j e => tourInj _ i j (inj e),h⟩
  choose w bad using fail
  let s := fun u => f (tour u (w u))
  let t := fun u => f (tour u (next (w u)))
  let edge := fun u => if s u < t u then (s u,t u) else (t u,s u)
  have ne : ∀ u, s u ≠ t u :=
    fun u h => next_ne_self (by decide : 2 ≤ 9) _ (tourInj u _ _ (inj h)).symm
  have ie : Function.Injective edge := by
    intro u v eq
    by_contra h
    apply separateTours u v h (w u) (w v)
    unfold edge at eq
    split_ifs at eq <;> obtain ⟨p,q⟩ := Prod.mk.inj eq
    · exact .inl ⟨inj p,inj q⟩
    · exact .inr ⟨inj p,inj q⟩
    · exact .inr ⟨inj q,inj p⟩
    · exact .inl ⟨inj q,inj p⟩
  let U := (edges (mono g) g).filter (inside X)
  let p := fun ij : Vertex 33 × Vertex 33 => decide (c.color ij.1 ij.2 = g)
  have sub : (List.finRange 4).map edge ⊆ U.filter (fun ij => !p ij) := by
    intro ij hij
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hij
    have hu : c.color (s u) (t u) ≠ g := bad u
    have ht : c.color (t u) (s u) ≠ g := by rw [c.symmetric]; exact hu
    have ms : X (s u) = true := mem _
    have mt : X (t u) = true := mem _
    have facts (v z : Vertex 33) (le : v < z) (n : c.color v z ≠ g)
        (mv : X v = true) (mz : X z = true) :
        (v,z) ∈ U.filter (fun ij => !p ij) := by
      have m : (v,z) ∈ List.finRange 33 ×ˢ List.finRange 33 :=
        List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨m,decide_eq_true ⟨le,rfl⟩⟩,by simp [inside,mv,mz]⟩,by simp [p,n]⟩
    unfold edge
    split
    · exact facts _ _ (by assumption) hu ms mt
    · exact facts (t u) (s u) (lt_of_le_of_ne (not_lt.mp (by assumption)) (ne u).symm) ht mt ms
  have bd := ((List.nodup_finRange _).map ie).length_le_of_subset sub
  rw [List.length_map,List.length_finRange] at bd
  have count : (U.filter p).length = e c g X := by
    unfold U e edges
    rw [List.countP_eq_length_filter,List.filter_filter,List.filter_filter,List.filter_filter]
    congr 2
    funext q
    simp [p,mono,Bool.and_left_comm,Bool.and_comm]
  have all : U.length = e (mono g) g X := List.countP_eq_length_filter.symm
  have eq := (List.filter_append_perm p U).length_eq
  rw [List.length_append,count,all] at eq
  change 4 ≤ (U.filter (fun x => !p x)).length at bd
  have h := completeCap (mono g) g X
  rw [sz] at h
  omega
def f (s : Nat) := s*s/4 - 4*s
def h₀ (s p : Nat) : Nat :=
  if p = 5 then s+6 else if p = 6 then 10 else if p = 7 then 1 else 0
def chords (p : Nat) := 2*(p-1) + (p-1)/2
def allowance (p : Nat) : Nat := if p = 5 then 3 else 2
def pairs (r : Nat) := r*(r-1)/2
def charge (r l : Nat) := min (pairs r - pairs (r-l)) (4*(r-1))
def ceilingH (s : Nat) := if s = 23 then 41 else if s = 22 then 38 else
  if s = 21 then 36 else if s = 20 then 36 else if s = 19 then 37 else
  if s = 18 then 40 else 42
theorem residualRange {s p r : Nat} (lo : 17 ≤ s) (hi : s ≤ 23)
    (ear : 5 ≤ p) (order : s+p+r ≤ 33) (gap : h₀ s p < f s) : r ≤ 9 := by
  by_contra! h
  have a : s = 17 ∨ s = 18 := by omega
  have b : p = 5 ∨ p = 6 := by omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> revert gap <;> decide
theorem residualCap {s p : Nat} (avoid : ¬HasMonoCycle c 9) (g : Color)
    (lo : 17 ≤ s) (hi : s ≤ 23) (ear : 5 ≤ p)
    (order : s+p+size X ≤ 33) (gap : h₀ s p < f s) :
    e c g X ≤ 4*(size X - 1) := by
  have r := residualRange lo hi ear order gap
  by_cases h : size X = 9
  · simpa [h] using nineCap avoid g h
  have edge := completeCap c g X
  have t : size X = 0 ∨ size X = 1 ∨ size X = 2 ∨ size X = 3 ∨ size X = 4 ∨
      size X = 5 ∨ size X = 6 ∨ size X = 7 ∨ size X = 8 := by omega
  rcases t with t|t|t|t|t|t|t|t|t <;> rw [t] at edge ⊢ <;> omega
private def table (s : Nat) : Prop :=
  ∀ p : Fin 17, 5 ≤ p.val → h₀ s p < f s →
    ∀ r : Fin 10, s + p.val + r.val ≤ 33 →
    ∀ l : Fin 10, l.val ≤ r.val →
    f s + chords p + 8 + allowance p * (r.val - l.val) + l.val + charge r l ≤
      ceilingH s + h₀ s p + 4*p.val
private instance tableDec (s : Nat) : Decidable (table s) := by
  unfold table
  infer_instance
private theorem checked (s : Nat) (lo : 17 ≤ s) (hi : s ≤ 23) : table s := by
  have e : s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem arithmetic {s p r l : Nat} (lo : 17 ≤ s) (hi : s ≤ 23)
    (ear : 5 ≤ p) (order : s+p+r ≤ 33) (gap : h₀ s p < f s) (low : l ≤ r) :
    f s + chords p + 8 + allowance p*(r-l) + l + charge r l ≤
      42 + h₀ s p + 4*p := by
  have range := residualRange lo hi ear order gap
  have bound : ceilingH s ≤ 42 := by unfold ceilingH; split_ifs <;> omega
  have e := checked s lo hi ⟨p,by omega⟩ ear gap ⟨r,by omega⟩ order ⟨l,by omega⟩ low
  change f s + chords p + 8 + allowance p*(r-l) + l + charge r l ≤
    ceilingH s + h₀ s p + 4*p at e
  omega
private theorem swapCut (c : Coloring 33) (g : Color) (A D : Mask 33) :
    cut c g A D = cut c g D A := by
  apply List.countP_congr
  intro i _
  simp [across,Bool.or_comm]
private theorem swap (a : Apart X B) : Apart B X := by
  intro i hi
  by_cases t : X i = true
  · exact False.elim (Bool.false_ne_true ((a i t).symm.trans hi))
  · exact Bool.eq_false_iff.mpr t
private theorem sumCap (c : Coloring 33) (g : Color) (ap : Apart X B)
    {q : Nat} (h : ∀ i ∈ verts X, contacts c i g (verts B) ≤ q) :
    cut c g X B ≤ q*size X := by
  rw [cutSum c g ap,← verts_length]
  generalize verts X = T at *
  induction T with
  | nil => simp
  | cons i T ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega
private theorem cutAdd (c : Coloring 33) (g : Color)
    (ap : Apart X Y) (sep : Apart (join X Y) B) :
    cut c g (join X Y) B = cut c g X B + cut c g Y B := by
  have xb : Apart X B := fun i hi => sep i (by simp [join,hi])
  have yb : Apart Y B := fun i hi => sep i (by simp [join,hi])
  rw [cutSum c g sep,cutSum c g xb,cutSum c g yb,
    ((verts_join ap).map _).sum_eq,List.map_append,List.sum_append]
private theorem manyFree (avoid : ¬HasMonoCycle c 9)
    (union : join L R = B) (ap : Apart L R)
    (fr : Free c g (verts R)) (left : Same c g B L)
    (sep : Apart X B) (miss : ∀ i ∈ verts X, Miss c g i R)
    (high : ∀ i ∈ verts X, 2 ≤ contacts c i g (verts B)) :
    Free c g (verts (join X R)) := by
  have sr : Apart X R := by
    intro i hi
    have h := sep i hi
    rw [←union] at h
    simp [join] at h
    exact h.2
  have fm : Free c g (verts X ++ verts R) := by
    refine freeMany avoid left (fun i hi => .inr (miss i hi)) fr
      (fun i hi => sep i (mem_verts.mp hi)) ?_
    intro i hi
    have u := high i hi
    have no : contacts c i g (verts R) = 0 :=
      List.countP_eq_zero.mpr (fun j hj t => miss _ hi _ hj (of_decide_eq_true t))
    have p : (verts B).Perm (verts L ++ verts R) := union ▸ verts_join ap
    unfold contacts at u no ⊢
    rw [p.countP_eq,List.countP_append,no,Nat.add_zero] at u
    exact u
  exact fun i hi j hj => fm i ((verts_join sr).mem_iff.mp hi)
    j ((verts_join sr).mem_iff.mp hj)
theorem simultaneous (h : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (opp : Opposite c g B L R) (left : Same c g B L) (right : Same c g B R)
    (sep : Apart X B) (high : ∀ i ∈ verts X, 2 ≤ contacts c i g (verts B)) :
    e c g X + cut c g X B ≤ 4*size X := by
  classical
  let D : Mask 33 := fun i => X i && decide (Miss c g i R)
  let F : Mask 33 := fun i => X i && !decide (Miss c g i R)
  have dm : ∀ i ∈ verts D, i ∈ verts X ∧ Miss c g i R := by simp [D]
  have fm : ∀ i ∈ verts F, i ∈ verts X ∧ ¬Miss c g i R := by simp [F]
  have sd : Apart D B := fun i hi =>
    sep i (mem_verts.mp (dm i (mem_verts.mpr hi)).1)
  have sf : Apart F B := fun i hi =>
    sep i (mem_verts.mp (fm i (mem_verts.mpr hi)).1)
  have freeD := manyFree avoid h.union h.ap h.fr left sd (fun i hi => (dm i hi).2)
    (fun i hi => high i (dm i hi).1)
  have rev : join R L = B := by
    rw [←h.union]
    funext i
    simp [join,Bool.or_comm]
  have freeF := manyFree avoid rev (swap h.ap) h.fl right sf
    (fun i hi => (oneSide avoid opp (sf i (mem_verts.mp hi))).resolve_right (fm i hi).2)
    (fun i hi => high i (fm i hi).1)
  have eq : join (join D R) (join F L) = join B X := by
    funext i
    rw [←h.union]
    by_cases t : Miss c g i R <;> cases l : L i <;> cases r : R i <;>
      simp [join,D,F,t,l,r]
  have bip : Bip c g (join B X) := eq ▸ bip_of_parts freeD freeF
  rw [swapCut]
  exact extension h.opt (swap sep) bip
private theorem pairArith :
    ∀ x y : Fin 10, x.val + y.val ≤ 9 →
      pairs y + x.val*y.val = pairs (x.val+y.val) - pairs x := by decide +kernel
theorem residualPrice (h : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (opp : Opposite c g B L R) (left : Same c g B L) (right : Same c g B R)
    (lo : 17 ≤ size B) (hi : size B ≤ 23)
    {p : Nat} (ear : 5 ≤ p) (order : size B+p+size Z ≤ 33)
    (gap : h₀ (size B) p < f (size B)) (sep : Apart Z B)
    (ap : Apart X Y) (union : join X Y = Z)
    (high : ∀ i ∈ verts X, 2 ≤ contacts c i g (verts B))
    (low : ∀ i ∈ verts Y, contacts c i g (verts B) ≤ 1) :
    e c g Z + cut c g Z B + 3*size Y ≤ 4*size Z + charge (size Z) (size Y) := by
  have range := residualRange lo hi ear order gap
  have sz := size_join ap
  have edges := e_join c g ap
  rw [union] at sz edges
  have xb : Apart X B := fun i hi => sep i (by rw [←union]; simp [join,hi])
  have yb : Apart Y B := fun i hi => sep i (by rw [←union]; simp [join,hi])
  have s := simultaneous h avoid opp left right xb high
  have capX := sumCap c g xb (q := 4)
    (fun i m => h.price avoid opp (xb i (mem_verts.mp m)))
  have capY := sumCap c g yb low
  have cutZ := cutAdd c g ap (show Apart (join X Y) B from union.symm ▸ sep)
  rw [union] at cutZ
  have er := residualCap avoid g lo hi ear order gap
  have ey : e c g Y ≤ pairs (size Y) := by
    have bd := completeCap c g Y
    unfold pairs
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have xy := cutBound c g ap
  have num : pairs (size Y) + size X * size Y = pairs (size Z) - pairs (size Z - size Y) := by
    rw [sz,Nat.add_sub_cancel]
    exact pairArith ⟨size X,by omega⟩ ⟨size Y,by omega⟩ (by change size X + size Y ≤ 9; omega)
  unfold charge
  omega
structure Charges (c : Coloring 33) (g : Color) (B P Z : Mask 33) : Prop where
  lo : 5 ≤ size P
  missing : e c g B + h₀ (size B) (size P) ≤ size B * size B / 4
  ear : e c g P + cut c g P B ≤ chords (size P) + 8
  high : ∀ i ∈ verts Z, 2 ≤ contacts c i g (verts B) →
    contacts c i g (verts P) ≤ allowance (size P)
  low : ∀ i ∈ verts Z, contacts c i g (verts B) ≤ 1 →
    contacts c i g (verts P) ≤ 4
theorem earBudget (h : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (opp : Opposite c g B L R) (left : Same c g B L) (right : Same c g B R)
    (lo : 17 ≤ size B) (hi : size B ≤ 23)
    (pb : Apart P B) (zp : Apart Z (join P B)) (price : Charges c g B P Z) :
    phi c g 4 (join Z (join P B)) ≤ 42 := by
  let X : Mask 33 := fun i => Z i && decide (2 ≤ contacts c i g (verts B))
  let Y : Mask 33 := fun i => Z i && !decide (2 ≤ contacts c i g (verts B))
  have xy : Apart X Y := by
    intro i hi
    simp [X] at hi
    simp [Y,hi]
  have un : join X Y = Z := by
    funext i
    by_cases t : 2 ≤ contacts c i g (verts B) <;> simp [join,X,Y,t]
  have xh : ∀ i ∈ verts X, i ∈ verts Z ∧ 2 ≤ contacts c i g (verts B) := by simp [X]
  have yl : ∀ i ∈ verts Y, i ∈ verts Z ∧ contacts c i g (verts B) ≤ 1 := by
    intro i t
    simp [Y] at t
    exact ⟨mem_verts.mpr t.1,by omega⟩
  have zb : Apart Z B := by
    intro i hi
    have e := zp i hi
    simp [join] at e
    exact e.2
  have zp' : Apart Z P := by
    intro i hi
    have e := zp i hi
    simp [join] at e
    exact e.1
  have len := size_join zp
  rw [size_join pb] at len
  have order : size B + size P + size Z ≤ 33 := by
    have := outside_count (join Z (join P B))
    omega
  have pos := h.strict (by omega)
  have miss := price.missing
  have gap : h₀ (size B) (size P) < f (size B) := by unfold f; omega
  have res := residualPrice h avoid opp left right lo hi price.lo order gap zb xy un
    (fun _ t => (xh _ t).2) (fun _ t => (yl _ t).2)
  have total := size_join xy
  rw [un] at total
  have ar := arithmetic lo hi price.lo order gap (l := size Y) (by omega)
  have xp : Apart X P := fun i t => zp' i (mem_verts.mp (xh i (mem_verts.mpr t)).1)
  have yp : Apart Y P := fun i t => zp' i (mem_verts.mp (yl i (mem_verts.mpr t)).1)
  have capX := sumCap c g xp (q := allowance (size P)) (fun i t =>
    price.high i (xh i t).1 (xh i t).2)
  have capY := sumCap c g yp (q := 4) (fun i t =>
    price.low i (yl i t).1 (yl i t).2)
  have split := cutAdd c g xy (show Apart (join X Y) P from un.symm ▸ zp')
  rw [un] at split
  have cross := cutAdd c g pb (swap zp)
  rw [swapCut c g (join P B) Z,swapCut c g P Z,swapCut c g B Z] at cross
  have capP := price.ear
  have bound : e c g B + h₀ (size B) (size P) ≤ 4*size B + f (size B) := by
    unfold f
    omega
  rw [show size Z - size Y = size X by omega] at ar
  unfold phi
  rw [e_join c g zp,e_join c g pb,len]
  omega
end Erdos556.Nine.Ear
end

-- NineEarGeometry
section
namespace Erdos556.Nine.Ear
open Core Repair
variable {c : Coloring 33} {g : Color} {B H L : Mask 33}
variable {n i j t : Nat} {v : Nat → Vertex 33} {x a : Vertex 33}
structure Wrong (c : Coloring 33) (g : Color) (B H L : Mask 33)
    (n : Nat) (v : Nat → Vertex 33) : Prop where
  pos : 0 < n
  start : B (v 0) = true
  stop : B (v n) = true
  parity : L (v 0) = L (v n) ↔ n % 2 = 1
  inside : ∀ i, 0 < i → i < n → B (v i) = false ∧ H (v i) = true
  inj : ∀ i j, i ≤ n → j ≤ n → v i = v j → i = j
  edge : ∀ i, i < n → c.color (v i) (v (i+1)) = g
structure Shortest (c : Coloring 33) (g : Color) (B H L : Mask 33)
    (n : Nat) (v : Nat → Vertex 33) : Prop extends Wrong c g B H L n v where
  minimal : ∀ q, q < n → ∀ w, ¬ Wrong c g B H L q w
namespace Shortest
private theorem detour (h : Shortest c g B H L n v) {q : Nat}
    (short : q < n) (par : q%2 = n%2) (p : Nat → Nat)
    (start : p 0 = 0) (stop : p q = n)
    (range : ∀ i, i ≤ q → p i ≤ n)
    (inj : ∀ i j, i ≤ q → j ≤ q → p i = p j → i = j)
    (edge : ∀ i, i < q → c.color (v (p i)) (v (p (i+1))) = g) :
    False := by
  have pos : 0 < q := by
    by_contra! a
    have p0 : q = 0 := by omega
    rw [p0,start] at stop
    omega
  apply h.minimal q short (fun i => v (p i))
  refine ⟨pos,by rw [start]; exact h.start,by rw [stop]; exact h.stop,
    by rw [start,stop,par]; exact h.parity,?_,?_,edge⟩
  · intro i lo hi
    have r := range i hi.le
    have a : p i ≠ 0 := fun e => (Nat.ne_of_gt lo) (inj i 0 hi.le (by omega) (e.trans start.symm))
    have b : p i ≠ n := fun e => (Nat.ne_of_lt hi) (inj i q hi.le le_rfl (e.trans stop.symm))
    exact h.inside _ (by omega) (by omega)
  · intro i j hi hj e
    exact inj i j hi hj (h.inj _ _ (range i hi) (range j hj) e)
theorem noOddChord (h : Shortest c g B H L n v)
    (gap : i+2 ≤ j) (bound : j ≤ n) (odd : (j-i)%2 = 1) :
    c.color (v i) (v j) ≠ g := by
  intro chord
  let p := fun a : Nat => if a ≤ i then a else j+(a-i-1)
  refine h.detour (q := n-j+i+1) (by omega) (by omega) p ?_ ?_ ?_ ?_ ?_
  · simp [p]
  · unfold p; split <;> omega
  · intro a ha; unfold p; split <;> omega
  · intro a b ha hb e; unfold p at e; split_ifs at e <;> omega
  · intro a ha
    by_cases m : a = i
    · subst a; simpa [p] using chord
    have step : p (a+1) = p a + 1 := by unfold p; split_ifs <;> omega
    rw [step]
    apply h.edge
    unfold p; split <;> omega
theorem noDouble (h : Shortest c g B H L n v)
    (gap : i+2 ≤ j) (span : 2 ≤ t) (bound : j+t ≤ n)
    (a : c.color (v i) (v (i+t)) = g) (b : c.color (v j) (v (j+t)) = g) :
    False := by
  by_cases side : i+t ≤ j
  · let p := fun z : Nat => if z ≤ i then z else
      if z ≤ j-t+1 then z+t-1 else z+2*t-2
    refine h.detour (q := n-2*t+2) (by omega) (by omega) p ?_ ?_ ?_ ?_ ?_
    · simp [p]
    · unfold p; split_ifs <;> omega
    · intro z hz; unfold p; split_ifs <;> omega
    · intro u w hu hw e; unfold p at e; split_ifs at e <;> omega
    · intro z hz
      by_cases l : z = i
      · rw [show p z = i by unfold p; split_ifs <;> omega,
          show p (z+1) = i+t by unfold p; split_ifs <;> omega]
        exact a
      by_cases r : z = j-t+1
      · rw [show p z = j by unfold p; split_ifs <;> omega,
          show p (z+1) = j+t by unfold p; split_ifs <;> omega]
        exact b
      rw [show p (z+1) = p z+1 by unfold p; split_ifs <;> omega]
      apply h.edge
      unfold p; split_ifs <;> omega
  · let u := i+1+(i+t-j)
    let p := fun z : Nat => if z ≤ i then z else
      if z ≤ u then i+t-(z-i-1) else z+2*(j-i)-2
    have l : i+1 ≤ u := by unfold u; omega
    have r : u+1 + 2*(j-i) = j+t+2 := by unfold u; omega
    refine h.detour (q := n-2*(j-i)+2) (by omega) (by omega) p ?_ ?_ ?_ ?_ ?_
    · simp [p]
    · unfold p; split_ifs <;> omega
    · intro z hz; unfold p; split_ifs <;> omega
    · intro x y hx hy e; unfold p at e; split_ifs at e <;> omega
    · intro z hz
      by_cases f : z = i
      · rw [show p z = i by unfold p; split_ifs <;> omega,
          show p (z+1) = i+t by unfold p; split_ifs <;> omega]
        exact a
      by_cases e : z = u
      · rw [show p z = j by unfold p; split_ifs <;> omega,
          show p (z+1) = j+t by unfold p; split_ifs <;> omega]
        exact b
      by_cases mid : i < z ∧ z < u
      · rw [c.symmetric,show p z = p (z+1)+1 by unfold p; split_ifs <;> omega]
        apply h.edge
        unfold p; split_ifs <;> omega
      rw [show p (z+1) = p z+1 by unfold p; split_ifs <;> omega]
      apply h.edge
      unfold p; split_ifs <;> omega
theorem noShortcut (h : Shortest c g B H L n v)
    (ox : B x = false) (hx : H x = true) (ext : ∀ s, s ≤ n → v s ≠ x)
    (gap : i+4 ≤ j) (bound : j ≤ n) (even : (j-i)%2 = 0)
    (a : c.color x (v i) = g) (b : c.color x (v j) = g) : False := by
  let q := n-j+i+2
  let p := fun u : Nat => if u ≤ i then u else j+(u-i-2)
  let w := fun u : Nat => if u = i+1 then x else v (p u)
  have l : w 0 = v 0 := by simp [w,p]
  have r : w q = v n := by
    rw [show w q = v (p q) by unfold w; rw [if_neg (by unfold q; omega)]]
    congr 1
    unfold p q
    split <;> omega
  have range : ∀ u, u ≤ q → p u ≤ n := by
    intro u hu
    unfold q at hu
    unfold p
    split <;> omega
  unfold q at *
  apply h.minimal (n-j+i+2) (by omega) w
  refine ⟨by omega,by rw [l]; exact h.start,by rw [r]; exact h.stop,?_,?_,?_,?_⟩
  · rw [l,r,h.parity]; omega
  · intro u s e
    unfold w
    split
    · exact ⟨ox,hx⟩
    · apply h.inside <;> unfold p <;> split <;> omega
  · intro u z hu hz eq
    unfold w at eq
    split_ifs at eq
    · omega
    · exact False.elim (ext _ (range z hz) eq.symm)
    · exact False.elim (ext _ (range u hu) eq)
    · have t := h.inj _ _ (range u hu) (range z hz) eq
      unfold p at t
      split_ifs at t <;> omega
  · intro u hu
    by_cases a1 : u = i
    · subst u
      simpa [w,p] using (c.symmetric (v i) x).trans a
    by_cases a2 : u = i+1
    · subst u
      simpa [w,p,show i+1+1-i-2=0 by omega,show ¬ i+1+1 ≤ i by omega] using b
    simp only [w,if_neg a2,if_neg (show u+1 ≠ i+1 by omega)]
    rw [show p (u+1) = p u + 1 by unfold p; split_ifs <;> omega]
    exact h.edge _ (by unfold p; split <;> omega)
theorem reverse (h : Shortest c g B H L n v) :
    Shortest c g B H L n (fun i => v (n-i)) := by
  refine ⟨⟨h.pos,by simpa using h.stop,by simpa using h.start,?_,?_,?_,?_⟩,h.minimal⟩
  · simp only [Nat.sub_zero,Nat.sub_self,eq_comm (a := L (v n)),h.parity]
  · intro i l r
    exact h.inside _ (by omega) (by omega)
  · intro i j hi hj eq
    have e := h.inj _ _ (by omega) (by omega) eq
    omega
  · intro i hi
    rw [c.symmetric,show n-i = n-(i+1)+1 by omega]
    exact h.edge _ (by omega)
private theorem prefixParity (h : Shortest c g B H L n v)
    (ia : 0 < i) (short : i+t < n) (ma : B a = true) (ne : v 0 ≠ a)
    (link : (t = 1 ∧ c.color (v i) a = g) ∨
      (t = 2 ∧ B x = false ∧ H x = true ∧ (∀ j, j ≤ n → v j ≠ x) ∧
        c.color x (v i) = g ∧ c.color x a = g)) :
    (L (v 0) = L a ↔ (i+t)%2 = 0) := by
  have small : t = 1 ∨ t = 2 := link.elim (fun l => .inl l.1) (fun r => .inr r.1)
  have fresh : ∀ j, j ≤ i → v j ≠ a := by
    intro j hj
    by_cases e : j = 0
    · exact e.symm ▸ ne
    · intro q
      have miss := (h.inside j (by omega) (by omega)).1
      rw [q,ma] at miss
      contradiction
  let w := fun j : Nat => if j ≤ i then v j else if j = i+t then a else x
  have s : w 0 = v 0 := by simp [w]
  have e : w (i+t) = a := by simp [w,show ¬ i+t ≤ i by omega]
  by_contra bad
  apply h.minimal (i+t) short w
  refine ⟨by omega,by rw [s]; exact h.start,by rw [e]; exact ma,?_,?_,?_,?_⟩
  · rw [s,e]
    by_cases b : L (v 0) = L a <;> simp [b] at bad ⊢ <;> omega
  · intro j l r
    unfold w
    split_ifs
    · exact h.inside j l (by omega)
    · omega
    · exact ⟨(link.resolve_left (by rintro ⟨q,_⟩; omega)).2.1,
        (link.resolve_left (by rintro ⟨q,_⟩; omega)).2.2.1⟩
  · intro j k hj hk eq
    have nx : t = 2 → ∀ z, z ≤ n → v z ≠ x :=
      fun u => (link.resolve_left (by rintro ⟨q,_⟩; omega)).2.2.2.1
    have ax : t = 2 → a ≠ x := by
      intro u eq
      have miss := (link.resolve_left (by rintro ⟨q,_⟩; omega)).2.1
      rw [←eq,ma] at miss
      contradiction
    unfold w at eq
    split_ifs at eq
    · exact h.inj _ _ (by omega) (by omega) eq
    · exact False.elim (fresh _ (by omega) eq)
    · exact False.elim (nx (by omega) _ (by omega) eq)
    · exact False.elim (fresh _ (by omega) eq.symm)
    · omega
    · exact False.elim (ax (by omega) eq)
    · exact False.elim (nx (by omega) _ (by omega) eq.symm)
    · exact False.elim (ax (by omega) eq.symm)
    · omega
  · intro j hj
    by_cases l : j < i
    · simp only [w,if_pos l.le,if_pos (show j+1 ≤ i by omega)]
      exact h.edge _ (by omega)
    rcases link with ⟨rfl,d⟩|⟨rfl,_,_,_,d,f⟩
    · have q : j = i := by omega
      subst j
      simpa [w] using d
    · by_cases q : j = i
      · subst j; simpa [w] using (c.symmetric _ _).trans d
      · have r : j = i+1 := by omega
        subst j; simpa [w,show ¬i+1+1 ≤ i by omega] using f
private theorem twoPrefixes (h : Shortest c g B H L n v)
    (il : t < i) (ir : i+t < n) (ma : B a = true)
    (link : (t = 1 ∧ c.color (v i) a = g) ∨
      (t = 2 ∧ B x = false ∧ H x = true ∧ (∀ j, j ≤ n → v j ≠ x) ∧
        c.color x (v i) = g ∧ c.color x a = g)) : a = v 0 ∨ a = v n := by
  by_contra! ne
  have l := h.prefixParity (by omega) ir ma ne.1.symm link
  have link' : (t = 1 ∧ c.color (v (n-(n-i))) a = g) ∨
      (t = 2 ∧ B x = false ∧ H x = true ∧ (∀ j, j ≤ n → v (n-j) ≠ x) ∧
        c.color x (v (n-(n-i))) = g ∧ c.color x a = g) := by
    rw [show n-(n-i) = i by omega]
    rcases link with l|⟨q,e,f,ext,b,d⟩
    · exact .inl l
    · exact .inr ⟨q,e,f,fun j _ => ext _ (by omega),b,d⟩
  have r := h.reverse.prefixParity (by omega : 0 < n-i) (by omega : n-i+t < n) ma
    (by simpa using ne.2.symm) link'
  rw [Nat.sub_zero] at r
  have par := h.parity
  cases u : L (v 0) <;> cases z : L (v n) <;> cases b : L a <;>
    simp [u,z,b] at l r par <;> omega
theorem interior (h : Shortest c g B H L n v)
    (il : 1 < i) (ir : i+1 < n) (ma : B a = true)
    (link : c.color (v i) a = g) :
    (a = v 0 ∧ i%2 = 0) ∨ (a = v n ∧ (n-i)%2 = 0) := by
  rcases h.twoPrefixes (x := a) il ir ma (.inl ⟨rfl,link⟩) with t|t
  · subst a
    refine .inl ⟨rfl,?_⟩
    by_contra! e
    exact h.noOddChord (i := 0) (j := i) (by omega) (by omega) (by omega)
      ((c.symmetric _ _).trans link)
  · subst a
    refine .inr ⟨rfl,?_⟩
    by_contra! e
    exact h.noOddChord (i := i) (j := n) (by omega) (by omega) (by omega) link
theorem commonEnd (h : Shortest c g B H L n v)
    (il : 1 < i) (ir : i+1 < n) (jl : 1 < j) (jr : j+1 < n)
    (a : c.color (v i) (v 0) = g) (b : c.color (v j) (v n) = g) : False := by
  have ne : v 0 ≠ v n := fun e => Nat.ne_of_lt h.pos (h.inj 0 n (by omega) le_rfl e)
  have ev := ((h.interior il ir h.start a).resolve_right (fun e => ne e.1)).2
  have ew := ((h.interior jl jr h.stop b).resolve_left (fun e => ne e.1.symm)).2
  let q := if i ≤ j then j-i+2 else i-j+2
  let p := fun s => if s = 0 then 0 else if s = q then n else
    if i ≤ j then i+s-1 else i-(s-1)
  have bounds : 2 ≤ q ∧ q < n ∧ q%2 = n%2 := by unfold q; split <;> omega
  have config : (i ≤ j ∧ q = j-i+2) ∨ (j < i ∧ q = i-j+2) := by unfold q; split <;> omega
  have range : ∀ s, 0 < s → s < q → 0 < p s ∧ p s < n := by
    intro s hl hr
    unfold p
    split_ifs <;> omega
  have fst : p 0 = 0 := by simp [p]
  have lst : p q = n := by simp [p,show q ≠ 0 by omega]
  refine h.detour bounds.2.1 bounds.2.2 p fst lst ?_ ?_ ?_
  · intro s hs
    by_cases a : s = 0
    · rw [a,fst]; omega
    by_cases e : s = q
    · rw [e,lst]
    exact (range s (by omega) (by omega)).2.le
  · intro s t hs ht eq
    have rs := range s
    have rt := range t
    unfold p at eq
    split_ifs at eq <;> omega
  · intro s hs
    by_cases e : s = 0
    · subst s
      have f : p 1 = i := by
        unfold p
        rw [if_neg (by decide : ¬ (1:Nat) = 0),if_neg (by omega : 1 ≠ q)]
        split <;> simp
      rw [fst,f]
      exact (c.symmetric _ _).trans a
    by_cases z : s+1 = q
    · have l : p s = j := by unfold p; split_ifs <;> omega
      rw [z,lst,l]
      exact b
    have r := range s (by omega) hs
    have t := range (s+1) (by omega) (by omega)
    by_cases m : i ≤ j
    · rw [show p (s+1) = p s + 1 by unfold p; split_ifs <;> omega]
      exact h.edge _ r.2
    · have dec : p s = p (s+1)+1 := by
        unfold p
        simp only [if_neg e,if_neg (Nat.ne_of_lt hs), if_neg (by omega : s+1 ≠ 0),if_neg z,if_neg m]
        have le : s ≤ i := by omega
        omega
      rw [c.symmetric,dec]
      exact h.edge _ t.2
theorem highFar (h : Shortest c g B H L n v)
    (ox : B x = false) (hx : H x = true) (ext : ∀ s, s ≤ n → v s ≠ x)
    (il : 2 < i) (ir : i+2 < n) (xi : c.color x (v i) = g)
    (ma : B a = true) (md : B d = true) (ne : a ≠ d)
    (xa : c.color x a = g) (xd : c.color x d = g)
    (same : L a = L d) : False := by
  have ea := h.twoPrefixes il ir ma (.inr ⟨rfl,ox,hx,ext,xi,xa⟩)
  have ed := h.twoPrefixes il ir md (.inr ⟨rfl,ox,hx,ext,xi,xd⟩)
  have ends : L (v 0) = L (v n) ∧ c.color x (v 0) = g ∧ c.color x (v n) = g := by
    rcases ea with rfl|rfl <;> rcases ed with rfl|rfl
    · contradiction
    · exact ⟨same,xa,xd⟩
    · exact ⟨same.symm,xd,xa⟩
    · contradiction
  have odd := h.parity.mp ends.1
  by_cases e : i%2 = 0
  · exact h.noShortcut ox hx ext (i := 0) (j := i) (by omega) (by omega)
      (by omega) ends.2.1 xi
  · exact h.noShortcut ox hx ext (i := i) (j := n) (by omega) le_rfl
      (by omega) xi ends.2.2
end Shortest
end Erdos556.Nine.Ear
end

-- NineEarCount
section
namespace Erdos556.Nine.Ear
open Core Repair
variable {c : Coloring 33} {g : Color} {B H L R Z : Mask 33}
variable {n i j : Nat} {v : Nat → Vertex 33} {x a : Vertex 33}
def interiorList (n : Nat) (v : Nat → Vertex 33) : List (Vertex 33) :=
  List.ofFn (fun i : Fin (n-1) => v (i.val+1))
def region (n : Nat) (v : Nat → Vertex 33) : Mask 33 :=
  fun x => decide (x ∈ interiorList n v)
def pos (n : Nat) (v : Nat → Vertex 33) (x : Vertex 33) : Nat :=
  (interiorList n v).idxOf x + 1
theorem atPos (m : region n v x = true) :
    0 < pos n v x ∧ pos n v x < n ∧ v (pos n v x) = x := by
  have mem : x ∈ interiorList n v := of_decide_eq_true m
  have h := List.idxOf_lt_length_of_mem mem
  have e := List.getElem_idxOf h
  have len : (interiorList n v).length = n-1 := by simp [interiorList]
  refine ⟨by unfold pos; omega,by unfold pos; omega,?_⟩
  unfold interiorList at h e
  rw [List.getElem_ofFn] at e
  exact e
theorem inRegion (v : Nat → Vertex 33) (lo : 0 < i) (hi : i < n) :
    region n v (v i) = true := by
  apply decide_eq_true
  exact List.mem_ofFn.mpr ⟨⟨i-1,by omega⟩,by simp [Nat.sub_add_cancel lo]⟩
private theorem injectionBound {α : Type} {T : List α} {b : Nat} (code : α → Nat)
    (nd : T.Nodup) (bd : ∀ z ∈ T, code z < b)
    (inj : ∀ x ∈ T, ∀ y ∈ T, code x = code y → x = y) : T.length ≤ b := by
  have sub : T.map code ⊆ List.range b := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (bd z hz)
  simpa using (nd.map_on inj).length_le_of_subset sub
private theorem edgeDistinct (c : Coloring 33) (g : Color) : (edges c g).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact (List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).2)
  · apply (List.nodup_finRange _).pairwise_of_forall_ne
    intro i _ j _ ne p hi hj
    obtain ⟨x,_,eq⟩ := List.mem_map.mp hi
    obtain ⟨y,_,e⟩ := List.mem_map.mp hj
    exact ne (Prod.mk.inj (eq.trans e.symm)).1
namespace Shortest
theorem regionSize (h : Shortest c g B H L n v) : size (region n v) = n-1 := by
  let T := interiorList n v
  have eq : T = (List.range (n-1)).map (fun i => v (i+1)) := by
    apply List.ext_getElem
    · simp [T,interiorList]
    intro i hi hj
    simp [T,interiorList,List.getElem_map]
  have nd : T.Nodup := by
    rw [eq]
    apply List.nodup_range.map_on
    intro i hi j hj e
    rw [List.mem_range] at hi hj
    have t := h.inj (i+1) (j+1) (by omega) (by omega) e
    omega
  have p : (verts (region n v)).Perm T := by
    apply (List.perm_ext_iff_of_nodup (distinctVerts _) nd).mpr
    intro x
    simp [region,T]
  rw [← verts_length,p.length_eq,eq,List.length_map,List.length_range]
theorem regionApart (h : Shortest c g B H L n v) : Apart (region n v) B := by
  intro x hx
  obtain ⟨l,r,e⟩ := atPos hx
  exact e ▸ (h.inside _ l r).1
private def code (n i j : Nat) : Nat :=
  if j = i+1 then i-1 else (n-2) + (j-i-2) + i%2
private theorem codeBound (h : Shortest c g B H L n v)
    (l : 0 < i) (t : i < j) (r : j < n) (e : c.color (v i) (v j) = g) :
    code n i j < 2*(n-2) ∧ (j = i+1 ∨ (j-i)%2 = 0) := by
  by_cases a : j = i+1
  · unfold code; rw [if_pos a]; omega
  have ev : (j-i)%2 = 0 := by
    by_contra ne
    exact h.noOddChord (by omega) (by omega) (by omega) e
  unfold code
  rw [if_neg a]
  omega
private theorem codeInjective (h : Shortest c g B H L n v)
    {u w : Nat} (l : 0 < i) (t : i < j) (r : j < n)
    (ll : 0 < u) (tt : u < w) (rr : w < n)
    (e : c.color (v i) (v j) = g) (f : c.color (v u) (v w) = g)
    (same : code n i j = code n u w) : i = u ∧ j = w := by
  have a := (h.codeBound l t r e).2
  have b := (h.codeBound ll tt rr f).2
  unfold code at same
  split_ifs at same <;> try omega
  by_contra bad
  have span : j-i = w-u := by omega
  have cases : i+2 ≤ u ∨ u+2 ≤ i := by omega
  rcases cases with k|k
  · exact h.noDouble (t := j-i) k (by omega) (by omega)
      (by rw [show i+(j-i) = j by omega]; exact e)
      (by rw [show u+(j-i) = w by omega]; exact f)
  · exact h.noDouble (t := j-i) k (by omega) (by omega)
      (by rw [show u+(j-i) = w by omega]; exact f)
      (by rw [show i+(j-i) = j by omega]; exact e)
theorem regionEdges (h : Shortest c g B H L n v) :
    e c g (region n v) ≤ 2*(n-2) := by
  let T := (edges c g).filter (inside (region n v))
  let l := fun q : Vertex 33 × Vertex 33 => min (pos n v q.1) (pos n v q.2)
  let r := fun q : Vertex 33 × Vertex 33 => max (pos n v q.1) (pos n v q.2)
  have data : ∀ q ∈ T, 0 < l q ∧ l q < r q ∧ r q < n ∧
      c.color (v (l q)) (v (r q)) = g ∧
      min (v (l q)) (v (r q)) = q.1 ∧ max (v (l q)) (v (r q)) = q.2 := by
    rintro ⟨x,y⟩ m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    simp only [edges,List.mem_filter,decide_eq_true_eq] at a
    simp only [inside,Bool.and_eq_true] at b
    obtain ⟨u,w,x'⟩ := atPos b.1
    obtain ⟨t,z,y'⟩ := atPos b.2
    have ne : pos n v x ≠ pos n v y :=
      fun e => a.2.1.ne (x'.symm.trans ((congrArg v e).trans y'))
    unfold l r
    by_cases q : pos n v x < pos n v y
    · simp only [min_eq_left q.le,max_eq_right q.le,x',y']
      exact ⟨u,q,z,a.2.2,min_eq_left a.2.1.le,max_eq_right a.2.1.le⟩
    · have s : pos n v y < pos n v x := by omega
      simp only [min_eq_right s.le,max_eq_left s.le,x',y']
      exact ⟨t,s,w,(c.symmetric _ _).trans a.2.2,min_eq_right a.2.1.le,max_eq_left a.2.1.le⟩
  rw [e,List.countP_eq_length_filter]
  refine injectionBound (fun q => code n (l q) (r q)) ((edgeDistinct c g).filter _) ?_ ?_
  · intro q hq
    obtain ⟨u,t,w,e,_⟩ := data _ hq
    exact (h.codeBound u t w e).1
  · intro q hq z hz eq
    obtain ⟨a,b,d,e,m,t⟩ := data _ hq
    obtain ⟨f,i,j,k,o,p⟩ := data _ hz
    obtain ⟨x,y⟩ := h.codeInjective a b d f i j e k eq
    rw [x,y] at m t
    exact Prod.ext (m.symm.trans o) (t.symm.trans p)
private theorem fromOutside (h : Shortest c g B H L n v)
    (zp : Apart Z (join (region n v) B)) (xz : x ∈ verts Z) :
    B x = false ∧ ∀ s, s ≤ n → v s ≠ x := by
  have p := zp _ (mem_verts.mp xz)
  simp [join] at p
  refine ⟨p.2,?_⟩
  rintro s hs rfl
  by_cases l : s = 0
  · subst s; exact Bool.noConfusion (p.2.symm.trans h.start)
  by_cases r : s = n
  · subst s; exact Bool.noConfusion (p.2.symm.trans h.stop)
  exact Bool.noConfusion (p.1.symm.trans (inRegion v (by omega) (by omega)))
private theorem contactsBound (h : Shortest c g B H L n v)
    (ox : B x = false) (hx : H x = true) (ext : ∀ s, s ≤ n → v s ≠ x)
    (f : Nat → Nat) (b : Nat) (T : Nat → Prop)
    (range : ∀ i, 0 < i → i < n → c.color x (v i) = g → T i)
    (bd : ∀ i, 0 < i → i < n → T i → f i < b)
    (step : ∀ i j, 0 < i → i < j → j < n → T i → T j → f i = f j →
      i+4 ≤ j ∧ (j-i)%2 = 0) : contacts c x g (verts (region n v)) ≤ b := by
  have inj : ∀ i j, 0 < i → i < n → 0 < j → j < n → c.color x (v i) = g →
      c.color x (v j) = g → f i = f j → ¬ i < j := by
    intro i j il ir jl jr a b eq lt
    have p := step i j il lt jr (range i il ir a) (range j jl jr b) eq
    exact h.noShortcut ox hx ext p.1 jr.le p.2 a b
  rw [contacts,List.countP_eq_length_filter]
  refine injectionBound (fun y => f (pos n v y)) ((distinctVerts _).filter _) ?_ ?_
  · intro y hy
    simp only [List.mem_filter,mem_verts,decide_eq_true_eq] at hy
    obtain ⟨l,r,e⟩ := atPos hy.1
    exact bd _ l r (range _ l r (by rw [e]; exact hy.2))
  · intro y hy z hz eq
    simp only [List.mem_filter,mem_verts,decide_eq_true_eq] at hy hz
    obtain ⟨l,r,e⟩ := atPos hy.1
    obtain ⟨u,w,t⟩ := atPos hz.1
    have a : c.color x (v (pos n v y)) = g := e.symm ▸ hy.2
    have b : c.color x (v (pos n v z)) = g := t.symm ▸ hz.2
    have k := inj _ _ l r u w a b eq
    have k' := inj _ _ u w l r b a eq.symm
    exact e.symm.trans ((congrArg v (show pos n v y = pos n v z by omega)).trans t)
theorem contactsFour (h : Shortest c g B H L n v)
    (hx : H x = true) (zp : Apart Z (join (region n v) B)) (xz : x ∈ verts Z) :
    contacts c x g (verts (region n v)) ≤ 4 := by
  obtain ⟨ox,ext⟩ := h.fromOutside zp xz
  apply h.contactsBound ox hx ext (fun i => i%4) 4 (fun _ => True)
  · intros; trivial
  · intros; omega
  · intros; omega
theorem contactsHigh (h : Shortest c g B H L n v)
    (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) (opp : Opposite c g B L R)
    (long : 6 ≤ n) (hx : H x = true) (zp : Apart Z (join (region n v) B))
    (xz : x ∈ verts Z) (high : 2 ≤ contacts c x g (verts B)) :
    contacts c x g (verts (region n v)) ≤ allowance (n-1) := by
  obtain ⟨ox,ext⟩ := h.fromOutside zp xz
  let U := (verts B).filter (fun a => decide (c.color x a = g))
  rw [contacts,List.countP_eq_length_filter] at high
  change 2 ≤ U.length at high
  have da : 0 < U.length := by omega
  have dd : 1 < U.length := by omega
  have nd : U.Nodup := (distinctVerts _).filter _
  have ne : U[0] ≠ U[1] := fun e => Nat.zero_ne_one ((List.Nodup.getElem_inj_iff nd).mp e)
  have ma := List.getElem_mem da
  have md := List.getElem_mem dd
  simp only [U,List.mem_filter,mem_verts,decide_eq_true_eq] at ma md
  have same : L U[0] = L U[1] := by
    rcases oneSide avoid opp ox with miss|miss
    · have a : L U[0] ≠ true := fun t => miss _ (mem_verts.mpr t) ma.2
      have d : L U[1] ≠ true := fun t => miss _ (mem_verts.mpr t) md.2
      simp [a,d]
    · have a : R U[0] ≠ true := fun t => miss _ (mem_verts.mpr t) ma.2
      have d : R U[1] ≠ true := fun t => miss _ (mem_verts.mpr t) md.2
      have ea : join L R U[0] = true := (congrFun s.union U[0]).trans ma.1
      have ed : join L R U[1] = true := (congrFun s.union U[1]).trans md.1
      simp [join,a,d] at ea ed
      exact ea.trans ed.symm
  have range : ∀ i, 0 < i → i < n → c.color x (v i) = g → i ≤ 2 ∨ n ≤ i+2 := by
    intro i _ _ xi
    by_contra! bad
    exact h.highFar ox hx ext bad.1 bad.2 xi ma.1 md.1 ne ma.2 md.2 same
  unfold allowance
  split
  · apply h.contactsBound ox hx ext (fun i => i%4) _ _ range <;> intros <;> omega
  · apply h.contactsBound ox hx ext (fun i => i%2) _ _ range <;> intros <;> omega
private theorem interiorBound (h : Shortest c g B H L n v)
    {T : List (Vertex 33 × Vertex 33)} (nd : T.Nodup)
    (data : ∀ q ∈ T, 1 < pos n v q.1 ∧ pos n v q.1+1 < n ∧
      v (pos n v q.1) = q.1 ∧ B q.2 = true ∧ c.color q.1 q.2 = g) :
    T.length ≤ (n-2)/2 := by
  let i := fun q : Vertex 33 × Vertex 33 => pos n v q.1
  have ne : v n ≠ v 0 := fun e => (Nat.ne_of_gt h.pos) (h.inj n 0 le_rfl (by omega) e)
  have info : ∀ q ∈ T, 1 < i q ∧ i q+1 < n ∧ v (i q) = q.1 ∧
      c.color (v (i q)) q.2 = g ∧
      ((q.2 = v 0 ∧ i q%2 = 0) ∨ (q.2 = v n ∧ (n-i q)%2 = 0)) := by
    intro q m
    obtain ⟨lo,hi,eq,a,e⟩ := data q m
    have edge : c.color (v (i q)) q.2 = g := by unfold i; rw [eq,e]
    exact ⟨lo,hi,eq,edge,h.interior lo hi a edge⟩
  refine injectionBound (fun q => if q.2 = v 0 then i q/2-1 else (n-i q)/2-1) nd ?_ ?_
  · intro q m
    obtain ⟨l,r,_⟩ := info q m
    split <;> omega
  · intro q mq p mp eq
    obtain ⟨u,w,t,e,a⟩ := info q mq
    obtain ⟨l,r,z,f,b⟩ := info p mp
    rcases a with ⟨a,m⟩|⟨a,m⟩ <;> rcases b with ⟨b,o⟩|⟨b,o⟩
    · rw [if_pos a,if_pos b] at eq
      exact Prod.ext (t.symm.trans ((congrArg v (show i q = i p by omega)).trans z)) (a.trans b.symm)
    · rw [a] at e; rw [b] at f
      exact False.elim (h.commonEnd u w l r e f)
    · rw [a] at e; rw [b] at f
      exact False.elim (h.commonEnd l r u w f e)
    · rw [if_neg (a ▸ ne : q.2 ≠ v 0),if_neg (b ▸ ne : p.2 ≠ v 0)] at eq
      exact Prod.ext (t.symm.trans ((congrArg v (show i q = i p by omega)).trans z)) (a.trans b.symm)
theorem regionCut (h : Shortest c g B H L n v)
    (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) (opp : Opposite c g B L R)
    (long : 6 ≤ n) : cut c g (region n v) B ≤ 8 + (n-2)/2 := by
  let P := region n v
  let f := fun q : Vertex 33 × Vertex 33 => decide (c.color q.1 q.2 = g)
  let T := (verts P ×ˢ verts B).filter f
  let p := fun q : Vertex 33 × Vertex 33 => decide (pos n v q.1 = 1 ∨ pos n v q.1 = n-1)
  have nd : T.Nodup := by
    apply List.Nodup.filter
    change ((verts P).flatMap (fun i => (verts B).map (fun j => (i,j)))).Nodup
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact (distinctVerts B).map (fun _ _ h => (Prod.mk.inj h).2)
    · apply (distinctVerts P).pairwise_of_forall_ne
      intro i _ j _ ne q hi hj
      obtain ⟨x,_,eq⟩ := List.mem_map.mp hi
      obtain ⟨y,_,e⟩ := List.mem_map.mp hj
      exact ne (Prod.mk.inj (eq.trans e.symm)).1
  have sub : T.filter p ⊆ ([v 1,v (n-1)] ×ˢ verts B).filter f := by
    intro q m
    obtain ⟨t,e⟩ := List.mem_filter.mp m
    obtain ⟨a,b⟩ := List.mem_filter.mp t
    rw [List.mem_product] at a
    have eq := (atPos (mem_verts.mp a.1)).2.2
    refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨?_,a.2⟩,b⟩
    rcases of_decide_eq_true e with j|j <;> rw [j] at eq <;> simp [eq]
  have lo : (T.filter p).length ≤ 8 := by
    apply ((nd.filter _).length_le_of_subset sub).trans
    have a := s.price avoid opp (h.inside 1 (by omega) (by omega)).1
    have b := s.price avoid opp (h.inside (n-1) (by omega) (by omega)).1
    rw [←List.countP_eq_length_filter]
    simp [List.product_cons,List.countP_append,List.countP_map,f,Function.comp_def]
    exact Nat.add_le_add a b
  have hi : (T.filter (fun q => !p q)).length ≤ (n-2)/2 := by
    apply h.interiorBound (nd.filter _)
    intro q m
    obtain ⟨m,t⟩ := List.mem_filter.mp m
    obtain ⟨m,e⟩ := List.mem_filter.mp m
    rw [List.mem_product] at m
    obtain ⟨u,w,z⟩ := atPos (mem_verts.mp m.1)
    simp [p] at t
    exact ⟨by omega,by omega,z,mem_verts.mp m.2,of_decide_eq_true e⟩
  rw [cutProduct c g h.regionApart,List.countP_eq_length_filter]
  change T.length ≤ _
  rw [←(List.filter_append_perm p T).length_eq,List.length_append]
  exact Nat.add_le_add lo hi
theorem charges (h : Shortest c g B H L n v)
    (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) (opp : Opposite c g B L R)
    (long : 6 ≤ n) (zp : Apart Z (join (region n v) B))
    (sub : ∀ x ∈ verts Z, H x = true)
    (missing : e c g B + h₀ (size B) (n-1) ≤ size B * size B / 4) :
    Charges c g B (region n v) Z := by
  refine ⟨by rw [h.regionSize]; omega,by rw [h.regionSize]; exact missing,?_,?_,?_⟩
  · rw [h.regionSize,chords]
    have a := h.regionEdges
    have b := h.regionCut s avoid opp long
    omega
  · intro x m high
    rw [h.regionSize]
    exact h.contactsHigh s avoid opp long (sub _ m) zp m high
  · intro x m _
    exact h.contactsFour (sub _ m) zp m
theorem budget (h : Shortest c g B H L n v)
    (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R)
    (lo : 17 ≤ size B) (hi : size B ≤ 23)
    (long : 6 ≤ n) (zp : Apart Z (join (region n v) B))
    (sub : ∀ x ∈ verts Z, H x = true)
    (missing : e c g B + h₀ (size B) (n-1) ≤ size B * size B / 4) :
    phi c g 4 (join Z (join (region n v) B)) ≤ 42 :=
  earBudget s avoid opp left right lo hi h.regionApart zp
    (h.charges s avoid opp long zp sub missing)
end Shortest
end Erdos556.Nine.Ear
end

-- NineEarLoss
section
namespace Erdos556.Nine.Ear
open Core Repair
variable {c : Coloring 33} {g : Color} {B H L R Z : Mask 33}
variable {n q : Nat} {v : Nat → Vertex 33} {x a d : Vertex 33}
theorem flipPath (p : PathOn c g B a d q) : PathOn c g B d a q := by
  obtain ⟨T,nd,sub,len,h,t,e⟩ := p
  refine ⟨T.reverse,by simpa using nd,fun _ m => sub (List.mem_reverse.mp m),by simpa using len,
    by simpa using t,by simpa using h,List.isChain_reverse.mpr ?_⟩
  exact e.imp (fun i j a => (c.symmetric j i).trans a)
theorem flipSetup (s : Setup c g B L R) : Setup c g B R L := by
  refine ⟨s.dense,s.target,s.opt,?_,?_,s.fr,s.fl,?_,?_,?_,s.strict,s.degree,?_⟩
  · intro i m
    exact Bool.eq_false_iff.mpr (fun k => Bool.false_ne_true ((s.ap _ k).symm.trans m))
  · rw [←s.union]
    funext i
    simp [join,Bool.or_comm]
  · rw [s.el]
    apply List.countP_congr
    intro i _
    simp [across,Bool.or_comm]
  · rw [Nat.add_comm,s.split]
  · rw [Nat.mul_comm]
    exact s.bound
  · exact s.range.imp_right (fun h => ⟨h.1,h.2.2,h.2.1⟩)
theorem balanced (s : Setup c g B L R) :
    size L * size R ≤ size B * size B / 4 := by
  rw [s.split]
  generalize size L = a
  generalize size R = b
  rcases Nat.le_total a b with t|t
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w a]
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w b]
    omega
private theorem badCount (s : Setup c g B L R)
    {T : List (Vertex 33 × Vertex 33)} (nd : T.Nodup)
    (bad : ∀ i j, (i,j) ∈ T → i ∈ verts L ∧ j ∈ verts R ∧ c.color i j ≠ g) :
    e c g B + T.length ≤ size B * size B / 4 := by
  let U := verts L ×ˢ verts R
  let p := fun q : Vertex 33 × Vertex 33 => decide (c.color q.1 q.2 = g)
  have sub : T ⊆ U.filter (fun q => !p q) := by
    rintro ⟨i,j⟩ m
    obtain ⟨u,w,t⟩ := bad _ _ m
    exact List.mem_filter.mpr ⟨List.mem_product.mpr ⟨u,w⟩,by simp [p,t]⟩
  apply le_trans _ (balanced s)
  rw [s.el,cutProduct c g s.ap,List.countP_eq_length_filter]
  have len := (List.filter_append_perm p U).length_eq
  rw [List.length_append] at len
  have total : U.length = size L * size R := by unfold U; rw [List.length_product,verts_length,verts_length]
  rw [←total,←len]
  exact Nat.add_le_add_left (nd.length_le_of_subset sub) _
private def nbr (c : Coloring 33) (g : Color) (a : Vertex 33)
    (U : List (Vertex 33)) := U.filter (fun y => decide (c.color a y = g))
private theorem degree (s : Setup c g B L R) (ha : a ∈ verts L) :
    5 ≤ (nbr c g a (verts R)).length := by
  have m : a ∈ verts B := by rw [←s.union]; simp [join,mem_verts.mp ha]
  have d := s.degree _ m
  rw [contacts,List.countP_eq_length_filter] at d
  apply le_trans d
  apply ((distinctVerts (dropOne B a)).filter _).length_le_of_subset
  intro i hi
  obtain ⟨u,w⟩ := List.mem_filter.mp hi
  have t := mem_verts.mp u
  simp only [dropOne,Bool.and_eq_true,decide_eq_true_eq] at t
  have h := t.1
  rw [←s.union] at h
  simp only [join,Bool.or_eq_true] at h
  exact List.mem_filter.mpr ⟨mem_verts.mpr (h.resolve_left (fun l =>
    s.fl _ ha _ (mem_verts.mpr l) (Ne.symm t.2) (of_decide_eq_true w))),w⟩
private theorem sep (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts R) :
    a ≠ d := by
  rintro rfl
  exact Bool.false_ne_true ((s.ap _ (mem_verts.mp ha)).symm.trans (mem_verts.mp hd))
private theorem inB (s : Setup c g B L R) (ha : a ∈ verts L) : a ∈ verts B := by
  rw [←s.union]
  simp [join,mem_verts.mp ha]
theorem lossOne (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts R)
    (no : ¬ PathOn c g B a d 2) : e c g B + 1 ≤ size B * size B / 4 := by
  have miss : c.color a d ≠ g := by
    intro m
    refine no ⟨[a,d],by simp [sep s ha hd],?_,rfl,rfl,rfl,by simp [m]⟩
    simp [List.cons_subset,inB s ha,inB (flipSetup s) hd]
  apply badCount s (T := [(a,d)]) (by simp)
  rintro i j m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
  exact ⟨ha,hd,miss⟩
theorem lossTwo (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts L)
    (ne : a ≠ d) (no : ¬ PathOn c g B a d 3) :
    e c g B + 10 ≤ size B * size B / 4 := by
  let A := nbr c g a (verts R)
  let D := nbr c g d (verts R)
  have m : ∀ y ∈ verts R, c.color a y = g → c.color d y = g → False := by
    intro y hy u w
    have e := (c.symmetric _ _).trans w
    refine no ⟨[a,y,d],by simp [sep s ha hy,ne,(sep s hd hy).symm],?_,rfl,rfl,rfl,by simp [u,e]⟩
    simp [List.cons_subset,inB s ha,inB s hd,inB (flipSetup s) hy]
  let T := ([d] ×ˢ A) ++ ([a] ×ˢ D)
  have nd : T.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_singleton _).product ((distinctVerts _).filter _),
      (List.nodup_singleton _).product ((distinctVerts _).filter _),?_⟩
    rintro ⟨i,j⟩ u z w rfl
    exact ne ((List.mem_singleton.mp (List.mem_product.mp w).1).symm.trans
      (List.mem_singleton.mp (List.mem_product.mp u).1))
  have len : 10 ≤ T.length := by
    rw [show T.length = A.length + D.length by
      simp only [T,List.length_append,List.length_product,List.length_singleton,Nat.one_mul]]
    exact Nat.add_le_add (degree s ha) (degree s hd)
  apply le_trans (Nat.add_le_add_left len _)
  apply badCount s nd
  intro i j t
  rcases List.mem_append.mp t with u|w
  · obtain ⟨l,r⟩ := List.mem_product.mp u
    obtain rfl := List.mem_singleton.mp l
    obtain ⟨jR,e⟩ := List.mem_filter.mp r
    exact ⟨hd,jR,m j jR (of_decide_eq_true e)⟩
  · obtain ⟨l,r⟩ := List.mem_product.mp w
    obtain rfl := List.mem_singleton.mp l
    obtain ⟨jR,e⟩ := List.mem_filter.mp r
    exact ⟨ha,jR,fun f => m j jR f (of_decide_eq_true e)⟩
private def miss (c : Coloring 33) (g : Color) (a : Vertex 33)
    (U : List (Vertex 33)) := U.filter (fun y => !decide (c.color a y = g))
private theorem trim (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts R) :
    let X := (verts R).erase d
    4 ≤ (nbr c g a X).length ∧
    (nbr c g a X).length + (miss c g a X).length + 1 = size R := by
  intro X
  have big := degree s ha
  have sub : (nbr c g a (verts R)).erase d ⊆ nbr c g a X := by
    intro y m
    obtain ⟨ne,z⟩ := (((distinctVerts R).filter _).mem_erase_iff.mp m)
    obtain ⟨t,e⟩ := List.mem_filter.mp z
    exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne ne).mpr t,e⟩
  have high := (((distinctVerts R).filter _).erase _).length_le_of_subset sub
  change ((nbr c g a (verts R)).erase d).length ≤ (nbr c g a X).length at high
  have len := (List.filter_append_perm (fun y => decide (c.color a y = g)) X).length_eq
  rw [List.length_append] at len
  change (nbr c g a X).length + (miss c g a X).length = X.length at len
  refine ⟨?_,?_⟩
  · by_cases m : d ∈ nbr c g a (verts R)
    · rw [List.length_erase_of_mem m] at high
      omega
    · rw [List.erase_of_not_mem m] at high
      omega
  · rw [len,List.length_erase_of_mem hd,verts_length]
    have pos := List.length_pos_of_mem hd
    rw [verts_length] at pos
    omega
theorem lossThree (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts R)
    (no : ¬ PathOn c g B a d 4) : e c g B + (size B+6) ≤ size B * size B / 4 := by
  let X := (verts R).erase d
  let Y := (verts L).erase a
  let A := nbr c g a X
  let D := nbr c g d Y
  let M := miss c g a X
  let N := miss c g d Y
  let T := ([a] ×ˢ M) ++ ((N ×ˢ [d]) ++ (D ×ˢ A))
  have xy : ∀ j ∈ X, j ≠ d ∧ j ∈ verts R := fun _ t => (distinctVerts R).mem_erase_iff.mp t
  have yx : ∀ i ∈ Y, i ≠ a ∧ i ∈ verts L := fun _ t => (distinctVerts L).mem_erase_iff.mp t
  have nx : X.Nodup := (distinctVerts _).erase _
  have ny : Y.Nodup := (distinctVerts _).erase _
  have nd : T.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_singleton _).product (nx.filter _),
      List.nodup_append.mpr ⟨(ny.filter _).product (List.nodup_singleton _),
        (ny.filter _).product (nx.filter _),?_⟩,?_⟩
    · rintro ⟨i,j⟩ u z w rfl
      exact (xy _ (List.mem_filter.mp (List.mem_product.mp w).2).1).1
        (List.mem_singleton.mp (List.mem_product.mp u).2)
    · rintro ⟨i,j⟩ u z w rfl
      have ia := List.mem_singleton.mp (List.mem_product.mp u).1
      rcases List.mem_append.mp w with t|t
      · exact (yx _ (List.mem_filter.mp (List.mem_product.mp t).1).1).1 ia
      · exact (yx _ (List.mem_filter.mp (List.mem_product.mp t).1).1).1 ia
  have len : size B + 6 ≤ T.length := by
    obtain ⟨a4,ar⟩ : 4 ≤ A.length ∧ A.length + M.length + 1 = size R := trim s ha hd
    obtain ⟨d4,dl⟩ : 4 ≤ D.length ∧ D.length + N.length + 1 = size L :=
      trim (flipSetup s) hd ha
    have e := Nat.mul_le_mul_right A.length d4
    have f := Nat.mul_le_mul_left 4 a4
    have k : D.length + A.length + 8 ≤ D.length * A.length := by
      have b := Nat.mul_le_mul_left D.length a4
      omega
    simp only [s.split,T,List.length_append,List.length_product,List.length_singleton,
      Nat.one_mul,Nat.mul_one]
    omega
  apply le_trans (Nat.add_le_add_left len _)
  apply badCount s nd
  intro i j t
  rcases List.mem_append.mp t with t|t
  · obtain ⟨l,r⟩ := List.mem_product.mp t
    obtain rfl := List.mem_singleton.mp l
    obtain ⟨m,e⟩ := List.mem_filter.mp r
    exact ⟨ha,(xy _ m).2,by simpa using e⟩
  rcases List.mem_append.mp t with t|t
  · obtain ⟨l,r⟩ := List.mem_product.mp t
    obtain rfl := List.mem_singleton.mp r
    obtain ⟨m,e⟩ := List.mem_filter.mp l
    exact ⟨(yx _ m).2,hd,by rw [c.symmetric]; simpa using e⟩
  obtain ⟨l,r⟩ := List.mem_product.mp t
  obtain ⟨u,e⟩ := List.mem_filter.mp l
  obtain ⟨w,f⟩ := List.mem_filter.mp r
  obtain ⟨ia,iL⟩ := yx _ u
  obtain ⟨jd,jR⟩ := xy _ w
  refine ⟨iL,jR,?_⟩
  intro ij
  have ji := (c.symmetric _ _).trans ij
  have aj : c.color a j = g := of_decide_eq_true f
  have id : c.color i d = g := (c.symmetric _ _).trans (of_decide_eq_true e)
  refine no ⟨[a,j,i,d],?_,?_,rfl,rfl,rfl,by simp [aj,ji,id]⟩
  · simp [sep s ha jR,ia.symm,sep s ha hd,(sep s iL jR).symm,jd,sep s iL hd]
  · simp [List.cons_subset,inB s ha,inB (flipSetup s) jR,inB s iL,inB (flipSetup s) hd]
theorem Shortest.noComplement (h : Shortest c g B H L n v)
    (avoid : ¬HasMonoCycle c 9) (lo : 2 ≤ n) (total : q+n = 10) :
    ¬PathOn c g B (v 0) (v n) q := by
  intro path
  let W := interiorList n v
  have len : W.length = n-1 := by simp [W,interiorList]
  have elem : ∀ i (hi : i < W.length), W[i] = v (i+1) := by
    intro i hi
    simp [W,interiorList]
  have nd : W.Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j eq
    have k := h.inj (i.val+1) (j.val+1) (by omega) (by omega) eq
    exact Fin.ext (by omega)
  have fst : W.head? = some (v 1) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),elem]
  have lst : W.getLast? = some (v (n-1)) := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),elem,
      show W.length-1+1 = n-1 by omega]
  have last : c.color (v (n-1)) (v n) = g := by
    have e := h.edge (n-1) (by omega)
    rwa [Nat.sub_add_cancel h.pos] at e
  refine avoid (closeEar (flipPath path) nd ?_ (by omega) fst lst ?_ (h.edge 0 h.pos) last)
  · intro i m
    exact h.regionApart i (decide_eq_true m)
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [elem,elem]
    exact h.edge (i+1) (by omega)
private theorem shore (s : Setup c g B L R) (m : B x = true) :
    (x ∈ verts L ∧ L x = true) ∨ (x ∈ verts R ∧ L x = false) := by
  by_cases l : L x = true
  · exact .inl ⟨mem_verts.mpr l,l⟩
  rw [←s.union] at m
  simp only [join,Bool.or_eq_true] at m
  exact .inr ⟨mem_verts.mpr (m.resolve_left l),Bool.eq_false_iff.mpr l⟩
private theorem Shortest.ends (h : Shortest c g B H L n v) (s : Setup c g B L R) :
    ((v 0 ∈ verts L ∧ v n ∈ verts L ∨ v 0 ∈ verts R ∧ v n ∈ verts R) ∧ n%2 = 1) ∨
    ((v 0 ∈ verts L ∧ v n ∈ verts R ∨ v 0 ∈ verts R ∧ v n ∈ verts L) ∧ n%2 = 0) := by
  rcases shore s h.start with ⟨a,l⟩|⟨a,l⟩ <;> rcases shore s h.stop with ⟨d,r⟩|⟨d,r⟩
  · exact .inl ⟨.inl ⟨a,d⟩,h.parity.mp (l.trans r.symm)⟩
  · have e : n%2 ≠ 1 := fun t => Ne.symm Bool.false_ne_true (l.symm.trans ((h.parity.mpr t).trans r))
    exact .inr ⟨.inl ⟨a,d⟩,by omega⟩
  · have e : n%2 ≠ 1 := fun t => Bool.false_ne_true (l.symm.trans ((h.parity.mpr t).trans r))
    exact .inr ⟨.inr ⟨a,d⟩,by omega⟩
  · exact .inl ⟨.inr ⟨a,d⟩,h.parity.mp (l.trans r.symm)⟩
theorem Shortest.loss (h : Shortest c g B H L n v) (s : Setup c g B L R)
    (avoid : ¬HasMonoCycle c 9) :
    e c g B + h₀ (size B) (n-1) ≤ size B * size B / 4 := by
  have ne : v 0 ≠ v n := fun e => Nat.ne_of_lt h.pos (h.inj 0 n (by omega) le_rfl e)
  unfold h₀
  split
  · have no := h.noComplement (q := 4) avoid (by omega) (by omega)
    rcases h.ends s with ⟨_,k⟩|⟨⟨a,d⟩|⟨a,d⟩,_⟩
    · omega
    · exact lossThree s a d no
    · exact lossThree (flipSetup s) a d no
  split
  · have no := h.noComplement (q := 3) avoid (by omega) (by omega)
    rcases h.ends s with ⟨⟨a,d⟩|⟨a,d⟩,_⟩|⟨_,k⟩
    · exact lossTwo s a d ne no
    · exact lossTwo (flipSetup s) a d ne no
    · omega
  split
  · have no := h.noComplement (q := 2) avoid (by omega) (by omega)
    rcases h.ends s with ⟨_,k⟩|⟨⟨a,d⟩|⟨a,d⟩,_⟩
    · omega
    · exact lossOne s a d no
    · exact lossOne (flipSetup s) a d no
  exact s.bound.trans (balanced s)
structure Paths (c : Coloring 33) (g : Color) (B L R : Mask 33) : Prop where
  seven : Opposite c g B L R
  sixL : Same c g B L
  sixR : Same c g B R
  five : ∀ a ∈ verts L, ∀ d ∈ verts R, PathOn c g B a d 6
  fourL : ∀ a ∈ verts L, ∀ d ∈ verts L, a ≠ d → PathOn c g B a d 5
  fourR : ∀ a ∈ verts R, ∀ d ∈ verts R, a ≠ d → PathOn c g B a d 5
theorem Shortest.long (h : Shortest c g B H L n v) (s : Setup c g B L R)
    (avoid : ¬HasMonoCycle c 9) (p : Paths c g B L R) : 6 ≤ n := by
  by_contra! short
  have pos := h.pos
  have ne : v 0 ≠ v n := fun e => Nat.ne_of_lt h.pos (h.inj 0 n (by omega) le_rfl e)
  have no1 : n ≠ 1 := by
    intro e
    have f : c.color (v 0) (v n) = g := by rw [e]; exact h.edge 0 pos
    rcases h.ends s with ⟨⟨a,d⟩|⟨a,d⟩,_⟩|⟨_,k⟩
    · exact s.fl _ a _ d ne f
    · exact s.fr _ a _ d ne f
    · omega
  rcases h.ends s with ⟨same,k⟩|⟨opp,k⟩
  · by_cases t : n = 3
    · apply h.noComplement (q := 7) avoid (by omega) (by omega)
      rcases same with ⟨a,d⟩|⟨a,d⟩
      · exact p.sixL _ a _ d ne
      · exact p.sixR _ a _ d ne
    · apply h.noComplement (q := 5) avoid (by omega) (by omega)
      rcases same with ⟨a,d⟩|⟨a,d⟩
      · exact p.fourL _ a _ d ne
      · exact p.fourR _ a _ d ne
  · by_cases t : n = 2
    · apply h.noComplement (q := 8) avoid (by omega) (by omega)
      rcases opp with ⟨a,d⟩|⟨a,d⟩
      · exact p.seven _ a _ d
      · exact flipPath (p.seven _ d _ a)
    · apply h.noComplement (q := 6) avoid (by omega) (by omega)
      rcases opp with ⟨a,d⟩|⟨a,d⟩
      · exact p.five _ a _ d
      · exact flipPath (p.five _ d _ a)
theorem withEar (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (lo : 17 ≤ size B) (hi : size B ≤ 23) (p : Paths c g B L R)
    (sub : ∀ x, B x = true → H x = true) (ear : ∃ n v, Wrong c g B H L n v) :
    phi c g 4 H ≤ 42 := by
  classical
  let n := Nat.find ear
  obtain ⟨v,w⟩ := Nat.find_spec ear
  have h : Shortest c g B H L n v :=
    ⟨w,fun _ lt u t => Nat.find_min ear lt ⟨u,t⟩⟩
  let P := join (region n v) B
  let Z : Mask 33 := fun x => H x && !P x
  have incl : ∀ x, P x = true → H x = true := by
    intro x m
    rcases Bool.or_eq_true _ _ |>.mp m with t|t
    · obtain ⟨l,r,e⟩ := atPos t
      exact e ▸ (h.inside _ l r).2
    · exact sub _ t
  have ap : Apart Z P := by
    intro x m
    simp [Z] at m
    exact m.2
  have eq : join Z P = H := by
    funext x
    by_cases m : P x = true
    · simp [join,m,incl x m]
    · simp [join,Z,m]
  have bd := h.budget s avoid p.seven p.sixL p.sixR lo hi (h.long s avoid p) ap
    (fun x m => (Bool.and_eq_true _ _ |>.mp (mem_verts.mp m)).1) (h.loss s avoid)
  rw [←eq]
  exact bd
theorem noEar (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (lo : 17 ≤ size B) (hi : size B ≤ 23) (p : Paths c g B L R) :
    ¬ ∃ n v, Wrong c g B (whole 33) L n v := by
  intro ear
  have bd := withEar (H := whole 33) s avoid lo hi p (fun _ _ => rfl) ear
  have t := s.target
  omega
end Erdos556.Nine.Ear
end

-- NinePaths
section
namespace Erdos556.Nine.Detour
def charge (a : Nat) : List Nat → Nat
  | [] => 0
  | [b] => a+b-1
  | b::_::r => a+b-1 + charge a r
def price : List Nat → Nat
  | [] => 0
  | a::r => a-1 + charge a r
def requirement (H u : Nat) : List Nat → Nat
  | [] => 1
  | a::_ => if a = 0 then H else u
def admissible (H : Nat) (s : List Nat) : Prop :=
  (∀ a ∈ s, a ≤ H) ∧ s.IsChain (fun a b => 2 ≤ a+b)
private theorem sumLength (s : List Nat) (chain : s.IsChain (fun a b => 2 ≤ a+b)) :
    s.length ≤ s.sum + 1 := by
  induction s using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b t ih =>
    have pair := (List.isChain_cons_cons.mp chain).1
    have small := ih (List.IsChain.tail (List.isChain_cons_cons.mp chain).2)
    simp only [List.length_cons,List.sum_cons]
    omega
private theorem shortCost {H u v : Nat} (uh : u ≤ H) (vh : v ≤ H)
    (us : 2 ≤ u) (vs : 2 ≤ v) (hs : H ≤ 3)
    (s : List Nat) (valid : admissible H s)
    (pack : 2*s.sum+1 ≤ u+v+s.length)
    (trim : s.head? = some 0 → s.getLast? = some 0 → 2 ≤ s.length →
      2*s.sum+3 ≤ 2*H+s.length)
    (pair : ∀ a b, s = [a,b] → u ≠ v → a = 0 ∨ b = 0 ∨ a+b ≤ 2)
    (front : requirement H u s ≤ price s)
    (back : requirement H v s.reverse ≤ price s.reverse) : False := by
  have len : s.length ≤ 7 := by have := sumLength s valid.2; omega
  obtain _|⟨a,_|⟨b,_|⟨d,_|⟨e,_|⟨f,_|⟨i,_|⟨j,_|⟨k,t⟩⟩⟩⟩⟩⟩⟩⟩ := s
  · simp [requirement,price] at front
  · simp [admissible,requirement,price,charge] at valid front back pack
    split at front <;> omega
  · specialize pair a b rfl
    simp [admissible,requirement,price,charge] at valid front back pack
    split at front <;> split at back <;> omega
  all_goals
    simp [admissible,requirement,price,charge] at valid front back pack len trim
    first | omega | split at front <;> split at back <;> try omega
variable {V : Type} [DecidableEq V] {U S : Finset V} {w : V → V → Nat}
  {a u : V → Nat} {H : Nat} {side : V → Bool} {x y : V} {P : List V}
structure Walk (S : Finset V) (w : V → V → Nat) (P : List V) : Prop where
  sub : ∀ x ∈ P, x ∈ S
  nd : P.Nodup
  chain : P.IsChain (fun x y => 0 < w x y)
omit [DecidableEq V] in
theorem Walk.mono (p : Walk S w P) (inc : S ⊆ U) : Walk U w P :=
  ⟨fun x m => inc (p.sub x m),p.nd,p.chain⟩
theorem Walk.bound (p : Walk S w P) : P.length ≤ S.card := by
  rw [←List.toFinset_card_of_nodup p.nd]
  exact Finset.card_le_card (fun _ m => p.sub _ (List.mem_toFinset.mp m))
omit [DecidableEq V] in
theorem Walk.reverse (p : Walk S w P) (sym : ∀ x y, w x y = w y x) : Walk S w P.reverse :=
  ⟨fun x m => p.sub x (List.mem_reverse.mp m),by simpa using p.nd,
    List.isChain_reverse.mpr (p.chain.imp (fun x y t => by rw [sym]; exact t))⟩
omit [DecidableEq V] in
theorem Walk.tail (p : Walk S w P) : Walk S w P.tail :=
  ⟨fun _ m => p.sub _ (List.mem_of_mem_tail m),p.nd.tail,p.chain.tail⟩
structure Packing (U : Finset V) (w : V → V → Nat) (a u : V → Nat)
    (H : Nat) (side : V → Bool) : Prop where
  small : H ≤ 3
  bounds : ∀ x ∈ U, 2 ≤ u x ∧ u x ≤ H ∧ a x ≤ H
  sym : ∀ x y, w x y = w y x
  cross : ∀ x y, 0 < w x y → side x ≠ side y
  value : ∀ x y, 0 < w x y → w x y = a x + a y - 1
  step : ∀ x ∈ U, ∀ y ∈ U, 0 < w x y → u x ≠ u y →
    a x = 0 ∨ a y = 0 ∨ a x + a y ≤ 2
  pack : ∀ P, Walk U w P → ∀ x y, P.head? = some x → P.getLast? = some y →
    2*(P.map a).sum + 1 ≤ u x + u y + P.length
def cap (H : Nat) (u a : V → Nat) (x : V) : Nat :=
  if a x = 0 then H else u x
namespace Packing
omit [DecidableEq V] in
private theorem costTail (h : Packing U w a u H side) (x : V) (Q : List V)
    (chain : Q.IsChain (fun i j => 0 < w i j))
    (flip : ∀ y ∈ Q.head?, side x ≠ side y) :
    (Q.map (w x)).sum ≤ charge (a x) (Q.map a) := by
  have each : ∀ y, w x y ≤ a x + a y - 1 := by
    intro y
    by_cases pos : 0 < w x y
    · exact (h.value _ _ pos).le
    · omega
  induction Q using List.twoStepInduction with
  | nil => simp [charge]
  | singleton y => simpa [charge] using each y
  | cons_cons y z Q ih =>
    have xy := flip y rfl
    have yz := h.cross _ _ (List.isChain_cons_cons.mp chain).1
    have xz : side x = side z := by
      revert xy yz
      cases side x <;> cases side y <;> cases side z <;> simp
    have zero : w x z = 0 := Nat.eq_zero_of_not_pos (fun t => h.cross _ _ t xz)
    have t := (List.isChain_cons_cons.mp chain).2
    have tailCost := ih (List.isChain_cons.mp t).2 (fun j hj =>
      xz ▸ h.cross z j ((List.isChain_cons.mp t).1 j hj))
    simp only [List.map_cons,List.sum_cons,charge,zero,Nat.zero_add]
    exact Nat.add_le_add (each y) tailCost
private theorem cost (h : Packing U w a u H side) (p : Walk S w P)
    (maximal : ∀ Q, Walk S w Q → Q.length ≤ P.length)
    (hd : P.head? = some x) :
    a x - 1 + ∑ y ∈ S, w x y ≤ price (P.map a) := by
  obtain ⟨Q,rfl⟩ := List.head?_eq_some_iff.mp hd
  have eq : ∑ y ∈ S, w x y = ((x :: Q).map (w x)).sum := by
    rw [←List.sum_toFinset _ p.nd]
    symm
    apply Finset.sum_subset (fun _ m => p.sub _ (List.mem_toFinset.mp m))
    intro y hy out
    by_contra! bad
    have path : Walk S w (y::x::Q) := by
      refine ⟨?_,List.nodup_cons.mpr ⟨fun m => out (List.mem_toFinset.mpr m),p.nd⟩,
        List.isChain_cons_cons.mpr ⟨by rw [h.sym]; omega,p.chain⟩⟩
      intro z m
      rcases List.mem_cons.mp m with rfl|t
      · exact hy
      · exact p.sub _ t
    have := maximal _ path
    simp at this
  have zero : w x x = 0 := Nat.eq_zero_of_not_pos (fun t => h.cross _ _ t rfl)
  have t := List.isChain_cons.mp p.chain
  rw [eq,List.map_cons,List.sum_cons,zero,Nat.zero_add,List.map_cons,price]
  exact Nat.add_le_add_left (h.costTail _ _ t.2 (fun y m => h.cross _ _ (t.1 y m))) _
omit [DecidableEq V] in
private theorem coarse (h : Packing U w a u H side) (low : 2 ≤ H) (p : Walk U w P) :
    2*(P.map a).sum + 1 ≤ 2*H + P.length := by
  by_cases e : P = []
  · subst P
    simp
    exact Nat.zero_lt_of_lt (by omega : 1 < 2*H)
  have l := List.head?_eq_some_head e
  have r := List.getLast?_eq_some_getLast e
  have t := h.pack _ p _ _ l r
  have f := h.bounds _ (p.sub _ (List.head_mem e))
  have b := h.bounds _ (p.sub _ (List.getLast_mem e))
  omega
omit [DecidableEq V] in
private theorem trimmed (h : Packing U w a u H side) (p : Walk U w P)
    (hd : (P.map a).head? = some 0) (tl : (P.map a).getLast? = some 0)
    (big : 2 ≤ (P.map a).length) :
    2*(P.map a).sum + 3 ≤ 2*H + (P.map a).length := by
  cases P with
  | nil => simp at big
  | cons x Q =>
    have ne : Q ≠ [] := by rintro rfl; simp at big
    obtain ⟨R,e⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
    generalize Q.getLast ne = y at e
    subst Q
    have mid : Walk U w R := by
      have t := ((p.tail.reverse h.sym).tail.reverse h.sym)
      simpa using t
    have pos := h.bounds _ (p.sub x (by simp))
    have b : 2*(R.map a).sum + 1 ≤ 2*H + R.length := h.coarse (by omega) mid
    simp at hd
    have last : a y = 0 := by
      rw [←List.head?_reverse] at tl
      simpa using tl
    simp [hd,last]
    omega
theorem light (h : Packing U w a u H side) (sub : S ⊆ U) (ne : S.Nonempty) :
    ∃ x ∈ S, a x - 1 + ∑ y ∈ S, w x y < cap H u a x := by
  classical
  by_contra! heavy
  let F := fun n => ∃ P, Walk S w P ∧ P.length = n
  obtain ⟨z,m⟩ := ne
  have one : F 1 := ⟨[z],⟨by simpa,by simp,by simp⟩,rfl⟩
  have bd := Finset.card_pos.mpr (show S.Nonempty from ⟨z,m⟩)
  obtain ⟨P,p,e⟩ := Nat.findGreatest_spec bd one
  have maximal : ∀ Q, Walk S w Q → Q.length ≤ P.length := by
    intro Q t
    rw [e]
    exact Nat.le_findGreatest t.bound ⟨Q,t,rfl⟩
  have neP : P ≠ [] := by
    have b := Nat.le_findGreatest bd one
    rintro rfl
    simp at e
    omega
  let x := P.head neP
  let y := P.getLast neP
  have l : P.head? = some x := List.head?_eq_some_head neP
  have r : P.getLast? = some y := List.getLast?_eq_some_getLast neP
  have mx : x ∈ S := p.sub _ (List.head_mem neP)
  have my : y ∈ S := p.sub _ (List.getLast_mem neP)
  have f := (heavy _ mx).trans (h.cost p maximal l)
  have b := (heavy _ my).trans (h.cost (p.reverse h.sym) (by simpa)
    (by simpa using r))
  have dx := h.bounds _ (sub mx)
  have dy := h.bounds _ (sub my)
  have valid : admissible H (P.map a) := by
    constructor
    · intro i hi
      obtain ⟨j,t,rfl⟩ := List.mem_map.mp hi
      exact (h.bounds _ (sub (p.sub j t))).2.2
    · apply (List.isChain_map a).mpr
      apply p.chain.imp
      intro i j t
      have v := h.value i j t
      omega
  apply shortCost dx.2.1 dy.2.1 dx.1 dy.1 h.small _ valid
    (by rw [List.length_map]; exact h.pack _ (p.mono sub) _ _ l r)
    (h.trimmed (p.mono sub))
  · intro i j eq diff
    have len : P.length = 2 := by simpa using congrArg List.length eq
    have xx : P = [x,y] := by
      obtain ⟨Q,t⟩ := List.head?_eq_some_iff.mp l
      rw [t] at len r ⊢
      obtain _|⟨q,_|⟨z,Q⟩⟩ := Q <;> simp_all only [List.length_cons,List.length_nil]
      · omega
      · simpa using r
      · omega
    have wxy : 0 < w x y := by
      have c := p.chain
      rw [xx] at c
      exact (List.isChain_cons_cons.mp c).1
    rw [xx] at eq
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at eq
    rw [←eq.1,←eq.2.1]
    exact h.step _ (sub mx) _ (sub my) wxy diff
  · have t : requirement H (u x) (P.map a) = cap H u a x := by
      obtain ⟨Q,e⟩ := List.head?_eq_some_iff.mp l
      rw [e,List.map_cons,requirement,cap]
    rw [t]
    exact f
  · have t : requirement H (u y) (P.reverse.map a) = cap H u a y := by
      obtain ⟨Q,e⟩ := List.head?_eq_some_iff.mp (show P.reverse.head? = some y by simpa using r)
      rw [e,List.map_cons,requirement,cap]
    rw [←List.map_reverse,t]
    exact b
theorem weighted (h : Packing U w a u H side) (sub : S ⊆ U) :
    2*(∑ x ∈ S, (a x - 1)) + (∑ x ∈ S, ∑ y ∈ S, w x y) ≤
    2*(∑ x ∈ S, (cap H u a x - 1)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.Nonempty
    · obtain ⟨x,m,c⟩ := h.light sub e
      let T := S.erase x
      have eq : insert x T = S := Finset.insert_erase m
      have out : x ∉ T := Finset.notMem_erase _ _
      have zero : w x x = 0 := Nat.eq_zero_of_not_pos (fun t => h.cross _ _ t rfl)
      have lower := ih T (Finset.erase_ssubset m) ((Finset.erase_subset _ _).trans sub)
      have cost : (∑ y ∈ S, w x y) = ∑ y ∈ T, w x y := by
        rw [←eq,Finset.sum_insert out,zero,Nat.zero_add]
      have inc : (∑ z ∈ S, ∑ y ∈ S, w z y) =
          2*(∑ y ∈ T, w x y) + (∑ z ∈ T, ∑ y ∈ T, w z y) := by
        rw [←eq,Finset.sum_insert out]
        simp only [Finset.sum_insert out,Finset.sum_add_distrib,zero,Nat.zero_add]
        have sym : (∑ y ∈ T, w y x) = ∑ y ∈ T, w x y :=
          Finset.sum_congr rfl (fun _ _ => h.sym _ _)
        rw [sym]
        omega
      rw [cost] at c
      rw [inc,←eq,Finset.sum_insert out,Finset.sum_insert out]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp e]
      simp
end Packing
end Erdos556.Nine.Detour
end

-- NineShift
section
namespace Erdos556.Nine.Detour
open Core Repair
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {P Q : List (Vertex 33)} {x y : Vertex 33}
structure Seed (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (P : List (Vertex 33)) (x y : Vertex 33) : Prop where
  core : Setup c g B L R
  first : L x = true
  nd : P.Nodup
  sub : P ⊆ verts B
  head : P.head? = some x
  last : P.getLast? = some y
  chain : P.IsChain (fun i j => c.color i j = g)
  low : 4 ≤ P.length
  high : P.length ≤ 6
  blocked : ¬PathOn c g B x y (P.length+2)
def exterior (B : Mask 33) (P : List (Vertex 33)) : Finset (Vertex 33) :=
  (verts B).toFinset \ P.toFinset
def labels (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (z : Vertex 33) :=
  Finset.univ.filter (fun i : Fin P.length => c.color z (P.get i) = g)
def count (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (z : Vertex 33) :=
  (labels c g P z).card
def edge (c : Coloring 33) (g : Color) (L : Mask 33) (P : List (Vertex 33)) (s t : Vertex 33) :=
  if L s ≠ L t ∧ c.color s t = g then count c g P s + count c g P t - 1 else 0
namespace Seed
private theorem splice (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {i j : Fin Q.length} {a b : Fin P.length} (lt : i.val < j.val)
    (eq : b.val + i.val = a.val + j.val)
    (u : c.color (Q.get i) (P.get a) = g) (v : c.color (Q.get j) (P.get b) = g) :
    False := by
  have ab : a.val < b.val := by omega
  let A := P.take (a.val+1)
  let M := (Q.take (j.val+1)).drop i.val
  let D := P.drop b.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have mm : M ⊆ Q := fun _ t => List.mem_of_mem_take (List.mem_of_mem_drop t)
  have md : D ⊆ P := fun _ t => List.mem_of_mem_drop t
  have sep : ∀ z ∈ M, z ∉ P := by
    intro z m n
    exact (Finset.mem_sdiff.mp (q.sub z (mm m))).2 (List.mem_toFinset.mpr n)
  have dis : A.Disjoint D := by
    intro z h k
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    obtain ⟨j,hj,f⟩ := List.mem_iff_getElem.mp k
    unfold A at hi e
    unfold D at hj f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj s.nd).mp (e.trans f.symm)
    rw [List.length_take] at hi
    omega
  have na : A.Nodup := s.nd.sublist (List.take_sublist _ _)
  have nd : D.Nodup := s.nd.sublist (List.drop_sublist _ _)
  have nm : M.Nodup := (q.nd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get a) := by
    simp [A,List.getLast?_take]
  have fm : M.head? = some (Q.get i) := by
    simp [M,List.head?_drop,show i.val < j.val+1 by omega]
  have lm : M.getLast? = some (Q.get j) := by
    simp [M,List.getLast?_drop,List.getLast?_take,List.length_take_of_le j.isLt,
      show ¬j.val+1 ≤ i.val by omega]
  have fd : D.head? = some (P.get b) := by
    simp [D,List.head?_drop]
  have chain : Q.IsChain (fun i j => c.color i j = g) := by
    apply q.chain.imp
    intro i j e
    unfold edge at e
    split at e
    · rename_i h; exact h.2
    · omega
  have join : (A ++ M).IsChain (fun i j => c.color i j = g) :=
    List.isChain_append.mpr ⟨s.chain.take _,(chain.take _).drop _,
      by simpa [la,fm] using (c.symmetric _ _).trans u⟩
  apply s.blocked
  refine ⟨(A ++ M) ++ D,?_,?_,?_,?_,?_,?_⟩
  · apply (na.append nm (fun _ a m => sep _ m (ma a))).append nd
    intro z h k
    rcases List.mem_append.mp h with t|t
    · exact dis t k
    · exact sep _ t (md k)
  · intro z h
    rcases List.mem_append.mp h with t|t
    · rcases List.mem_append.mp t with m|m
      · exact s.sub (ma m)
      · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp (q.sub z (mm m))).1
    · exact s.sub (md t)
  · simp only [A,M,D,List.length_append,List.length_take,List.length_drop]
    omega
  · simp [List.head?_append,A,List.head?_take,s.head]
  · simp [List.getLast?_append,D,List.getLast?_drop,s.last,show ¬P.length ≤ b.val by omega]
  · exact List.isChain_append.mpr ⟨join,s.chain.drop _,
      by simpa [List.getLast?_append,lm,fd] using v⟩
private theorem baseCross (s : Seed c g B L R P x y)
    {i j : Vertex 33} (mi : i ∈ verts B) (mj : j ∈ verts B)
    (ne : i ≠ j) (e : c.color i j = g) : L i ≠ L j := by
  intro same
  by_cases h : L i = true
  · exact s.core.fl _ (mem_verts.mpr h) _ (mem_verts.mpr (same.symm.trans h)) ne e
  have u := mem_verts.mp mi
  have t := mem_verts.mp mj
  rw [←s.core.union] at u t
  simp only [join,Bool.or_eq_true] at u t
  exact s.core.fr _ (mem_verts.mpr (u.resolve_left h)) _
    (mem_verts.mpr (t.resolve_left (fun l => h (same.trans l)))) ne e
private theorem parity {T : List (Vertex 33)} {z : Vertex 33}
    (hd : T.head? = some z)
    (chain : T.IsChain (fun i j => L i ≠ L j))
    (i : Fin T.length) : L (T.get i) = L z ↔ i.val%2 = 0 := by
  obtain ⟨i,hi⟩ := i
  rw [List.get_eq_getElem]
  change L T[i] = L z ↔ i%2 = 0
  induction i with
  | zero =>
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd]
    simp
  | succ i ih =>
    have e := List.isChain_iff_getElem.mp chain i hi
    specialize ih (by omega)
    revert e ih
    cases L T[i] <;> cases L T[i+1] <;> cases L z <;> simp <;> omega
private theorem spineParity (s : Seed c g B L R P x y) (i : Fin P.length) :
    L (P.get i) = true ↔ i.val%2 = 0 := by
  rw [←s.first]
  apply parity s.head
  apply List.isChain_iff_getElem.mpr
  intro i hi
  exact s.baseCross (s.sub (List.getElem_mem _)) (s.sub (List.getElem_mem _))
    (fun eq => Nat.ne_of_lt (Nat.lt_succ_self i) ((List.getElem_inj s.nd).mp eq))
    (List.isChain_iff_getElem.mp s.chain i hi)
private theorem walkCross (q : Walk (exterior B P) (edge c g L P) Q) :
    Q.IsChain (fun i j => L i ≠ L j) := by
  apply q.chain.imp
  intro i j e
  unfold edge at e
  split at e
  · rename_i t; exact t.1
  · omega
private theorem touchParity (s : Seed c g B L R P x y)
    {z : Vertex 33} (mz : z ∈ exterior B P) (j : Fin P.length)
    (m : j ∈ labels c g P z) : L z = true ↔ j.val%2 = 1 := by
  obtain ⟨t,o⟩ := Finset.mem_sdiff.mp mz
  have ne : z ≠ P.get j := fun e => o (List.mem_toFinset.mpr (e.symm ▸ P.get_mem j))
  have cross := s.baseCross (List.mem_toFinset.mp t) (s.sub (P.get_mem j)) ne
    (Finset.mem_filter.mp m).2
  have also := s.spineParity j
  revert cross also
  cases L z <;> cases L (P.get j) <;> simp
private theorem endParity (q : Walk (exterior B P) (edge c g L P) Q)
    {z t : Vertex 33} (hd : Q.head? = some z) (tl : Q.getLast? = some t) :
    L t = L z ↔ Q.length%2 = 1 := by
  have len : 0 < Q.length := by
    obtain ⟨T,e⟩ := List.head?_eq_some_iff.mp hd
    simp [e]
  have e := parity hd (walkCross q) ⟨Q.length-1,by omega⟩
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),Option.some.injEq] at tl
  simp only [List.get_eq_getElem,tl] at e
  rw [e]
  omega
private theorem arcSum (nd : Q.Nodup) (f : Vertex 33 → Nat) :
    ∑ i : Fin Q.length, f (Q.get i) = (Q.map f).sum := by
  rw [←List.sum_toFinset _ nd]
  apply Finset.sum_bij (fun i _ => Q.get i)
  · exact fun i _ => List.mem_toFinset.mpr (Q.get_mem i)
  · intro i _ j _ e
    exact Fin.ext ((List.getElem_inj nd).mp e)
  · intro x hx
    obtain ⟨i,e⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
    exact ⟨i,Finset.mem_univ _,e⟩
  · intro i _; rfl
private def shift {p r : Nat} (i : Fin r) (j : Fin p) : Nat :=
  j.val + (r-1-i.val)
private theorem shiftInj (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {i k : Fin Q.length} {j l : Fin P.length}
    (a : j ∈ labels c g P (Q.get i)) (b : l ∈ labels c g P (Q.get k))
    (eq : shift i j = shift k l) : i = k ∧ j = l := by
  unfold shift at eq
  rcases Nat.lt_trichotomy i.val k.val with lt|same|gt
  · exact False.elim (s.splice q (a := j) (b := l) lt (by omega)
      (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2)
  · exact ⟨Fin.ext same,Fin.ext (by omega)⟩
  · exact False.elim (s.splice q (a := l) (b := j) gt (by omega)
      (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2)
private theorem shiftParity (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {z t : Vertex 33} (hd : Q.head? = some z) (tl : Q.getLast? = some t)
    {i : Fin Q.length} {j : Fin P.length}
    (a : j ∈ labels c g P (Q.get i)) :
    shift i j % 2 = if L t then 1 else 0 := by
  have one := s.touchParity (q.sub _ (Q.get_mem i)) _ a
  have two := parity hd (walkCross q) i
  have three := endParity q hd tl
  unfold shift
  revert one two three
  cases L (Q.get i) <;> cases L z <;> cases L t <;> simp <;> omega
theorem shiftSum (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {z t : Vertex 33} (hd : Q.head? = some z) (tl : Q.getLast? = some t) :
    2*(Q.map (count c g P)).sum + (if L t then 1 else 0) ≤ P.length + Q.length := by
  let D := Finset.univ.sigma (fun i : Fin Q.length => labels c g P (Q.get i))
  let b := (P.length + Q.length - (if L t then 1 else 0))/2
  have size : D.card = (Q.map (count c g P)).sum := by
    rw [←arcSum q.nd]
    exact Finset.card_sigma _ _
  have bound : D.card ≤ b := by
    rw [←Finset.card_range b]
    apply Finset.card_le_card_of_injOn (fun a => shift a.1 a.2 / 2)
    · rintro ⟨i,j⟩ m
      have u : j ∈ labels c g P (Q.get i) := (Finset.mem_sigma.mp m).2
      have f := s.shiftParity q hd tl u
      apply Finset.mem_range.mpr
      change shift i j / 2 < b
      unfold b shift at *
      omega
    · rintro ⟨i,j⟩ m ⟨k,l⟩ n eq
      have a : j ∈ labels c g P (Q.get i) := (Finset.mem_sigma.mp m).2
      have d : l ∈ labels c g P (Q.get k) := (Finset.mem_sigma.mp n).2
      have f := s.shiftParity q hd tl a
      have g := s.shiftParity q hd tl d
      change shift i j / 2 = shift k l / 2 at eq
      obtain ⟨rfl,rfl⟩ := s.shiftInj q a d (by omega)
      rfl
  rw [size] at bound
  unfold b at bound
  have := s.low
  split_ifs at * <;> omega
theorem edgeSym (c : Coloring 33) (g : Color) (L : Mask 33) (P : List (Vertex 33))
    (i j : Vertex 33) : edge c g L P i j = edge c g L P j i := by
  unfold edge
  simp only [ne_comm (a := L i),c.symmetric i j,Nat.add_comm (count c g P i)]
def threshold (P : List (Vertex 33)) (L : Mask 33) (z : Vertex 33) :=
  if L z then P.length/2 else (P.length+1)/2
theorem countBound (s : Seed c g B L R P x y)
    {z : Vertex 33} (mz : z ∈ exterior B P) :
    count c g P z ≤ threshold P L z := by
  have q : Walk (exterior B P) (edge c g L P) [z] := ⟨by simpa,by simp,by simp⟩
  have f := s.shiftSum q (z := z) (t := z) rfl rfl
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    List.length_cons,List.length_nil] at f
  unfold threshold
  split_ifs at * <;> omega
theorem packed (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {z t : Vertex 33} (hd : Q.head? = some z) (tl : Q.getLast? = some t) :
    2*(Q.map (count c g P)).sum + 1 ≤ threshold P L z + threshold P L t + Q.length := by
  have f := s.shiftSum q hd tl
  have b := s.shiftSum (q.reverse (edgeSym _ _ _ _)) (z := t) (t := z)
    (by simpa using tl) (by simpa using hd)
  rw [List.map_reverse,List.sum_reverse,List.length_reverse] at b
  have p := endParity q hd tl
  unfold threshold
  revert p f b
  cases L t <;> cases L z <;> simp <;> omega
private theorem noNext (s : Seed c g B L R P x y)
    {z t : Vertex 33} (mz : z ∈ exterior B P) (mt : t ∈ exterior B P)
    (e : 0 < edge c g L P z t)
    {i j : Fin P.length} (zi : i ∈ labels c g P z) (tj : j ∈ labels c g P t) :
    i.val+1 ≠ j.val := by
  have ne : z ≠ t := by
    intro eq
    subst t
    simp [edge] at e
  have q : Walk (exterior B P) (edge c g L P) [z,t] :=
    ⟨by simp [mz,mt],by simp [ne],by simp [e]⟩
  intro eq
  exact s.splice q (i := ⟨0,by simp⟩) (j := ⟨1,by simp⟩)
    (a := i) (b := j) (by simp) (by simpa using eq.symm)
    (Finset.mem_filter.mp zi).2 (Finset.mem_filter.mp tj).2
private theorem far (s : Seed c g B L R P x y) (len : P.length = 5)
    {z t : Vertex 33} (mz : z ∈ exterior B P) (mt : t ∈ exterior B P)
    (e : 0 < edge c g L P z t)
    {i j : Fin P.length} (zi : i ∈ labels c g P z) (tj : j ∈ labels c g P t) :
    i.val+3 = j.val ∨ j.val+3 = i.val := by
  have a := s.noNext mz mt e zi tj
  have b := s.noNext mt mz (by rw [edgeSym]; exact e) tj zi
  have p := s.touchParity mz _ zi
  have q := s.touchParity mt _ tj
  have ne : L z ≠ L t := by
    unfold edge at e
    split at e
    · rename_i h; exact h.1
    · omega
  revert p q ne
  cases L z <;> cases L t <;> simp <;> omega
private theorem one (s : Seed c g B L R P x y) (len : P.length = 5)
    {z t : Vertex 33} (mz : z ∈ exterior B P) (mt : t ∈ exterior B P)
    (e : 0 < edge c g L P z t) (pos : 0 < count c g P t) : count c g P z ≤ 1 := by
  obtain ⟨j,m⟩ := Finset.card_pos.mp pos
  apply Finset.card_le_one.mpr
  intro i a k b
  have u := s.far len mz mt e a m
  have v := s.far len mz mt e b m
  exact Fin.ext (by omega)
theorem packing (s : Seed c g B L R P x y) :
    Packing (exterior B P) (edge c g L P) (count c g P)
      (threshold P L) ((P.length+1)/2) L := by
  have l := s.low
  have r := s.high
  refine ⟨by omega,?_,edgeSym _ _ _ _,?_,?_,?_,?_⟩
  · intro z m
    refine ⟨?_,?_,(s.countBound m).trans ?_⟩ <;> unfold threshold <;> split <;> omega
  · intro i j e
    unfold edge at e
    split at e
    · rename_i h; exact h.1
    · omega
  · intro i j e
    unfold edge at *
    split_ifs at * <;> omega
  · intro z mz t mt e ne
    have len : P.length = 5 := by unfold threshold at ne; split_ifs at ne <;> omega
    by_cases a : count c g P z = 0
    · exact .inl a
    by_cases b : count c g P t = 0
    · exact .inr (.inl b)
    have u := s.one len mz mt e (by omega)
    have v := s.one len mt mz (by rw [edgeSym]; exact e) (by omega)
    omega
  · exact fun _ q _ _ hd tl => s.packed q hd tl
theorem weighted (s : Seed c g B L R P x y) :
    let U := exterior B P
    let a := count c g P
    let u := threshold P L
    2*(∑ z ∈ U, (a z - 1)) + (∑ z ∈ U, ∑ t ∈ U, edge c g L P z t) ≤
      2*(∑ z ∈ U, (cap ((P.length+1)/2) u a z - 1)) :=
  s.packing.weighted (Finset.Subset.refl _)
end Seed
end Erdos556.Nine.Detour
end

-- NineContact
section
namespace Erdos556.Nine.Detour
namespace Price
def h (q : Nat) := q/2
def H (q : Nat) := (q+1)/2
def T (q : Nat) := 4*q+1-h q*H q
def r (q : Nat) := 5-H q
def y (q : Nat) := 5-h q
def mx (q X : Nat) := min (r q) (X-1)
def my (q Y : Nat) := min (y q) (Y-1)
def M (q : Nat) := 26-q
def screen (q X Y : Nat) : Prop :=
  r q ≤ X → y q ≤ Y → X+Y ≤ M q → T q ≤ h q*X + H q*Y →
  3*((M q-mx q X-my q Y)*(M q-mx q X-my q Y)) +
    8*min (X*(Y-y q)) (Y*(X-r q)) + 4*((H q-1)*M q) + 12*(X+Y) <
  48*M q + 12*T q + 12*((X-mx q X)*(Y-my q Y))
instance (q X Y : Nat) : Decidable (screen q X Y) := by unfold screen; infer_instance
set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
private theorem allRows : ∀ q : Fin 3, ∀ X Y : Fin 23, screen (q.val+4) X.val Y.val := by
  decide +kernel
private theorem square (a b : Nat) : 4*(a*b) ≤ (a+b)*(a+b) := by
  rcases Nat.le_total a b with t|t
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w a]
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w b]
    omega
private theorem increase {m n d k : Nat} (mn : m ≤ n) (dm : d ≤ m)
    (gap : 16 ≤ (n-d)+(m-d)) :
    3*((m-d)*(m-d)) + 4*(k*m) + 48*n ≤ 3*((n-d)*(n-d)) + 4*(k*n) + 48*m := by
  have t := Nat.mul_le_mul_left (n-m) gap
  have add : n-d = (m-d)+(n-m) := by omega
  have le := Nat.mul_le_mul_left k mn
  rw [add] at t ⊢
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm (m-d) (n-m)] at t ⊢
  omega
theorem impossible {q m X Y u v A E Z : Nat}
    (ql : 4 ≤ q) (qh : q ≤ 6) (lo : 17 ≤ q+m) (hi : q+m ≤ 26)
    (parts : m = X+u+Y+v)
    (left : r q ≤ X) (right : y q ≤ Y)
    (floor : T q ≤ A) (cap : A ≤ h q*X + H q*Y)
    (profit : 4*m + T q ≤ A+E+Z)
    (positive : E ≤ min (X*(Y-y q)) (Y*(X-r q)))
    (zero : Z ≤ u*v+u*(Y-my q Y)+(X-mx q X)*v)
    (contact : 3*A+E ≤ (H q-1)*m + 3*(X+Y)) : False := by
  have row : screen q X Y := by
    have t := allRows ⟨q-4,by omega⟩ ⟨X,by omega⟩ ⟨Y,by omega⟩
    change screen (q-4+4) X Y at t
    rwa [Nat.sub_add_cancel ql] at t
  have mn : m ≤ M q := by unfold M; omega
  specialize row left right (by omega) (floor.trans cap)
  let d := mx q X + my q Y
  have bd : d ≤ m ∧ 16 ≤ (M q-d)+(m-d) := by
    unfold d M mx my r y h H
    omega
  have inc := increase mn bd.1 bd.2 (k := H q-1)
  have eq : u+(X-mx q X)+(v+(Y-my q Y)) = m-d := by
    unfold d mx my
    omega
  have sq := square (u+(X-mx q X)) (v+(Y-my q Y))
  rw [eq,Nat.add_mul,Nat.mul_add u,Nat.mul_add (X-mx q X)] at sq
  have a : M q - mx q X - my q Y = M q - d := by unfold d; omega
  rw [a] at row
  omega
end Price
open Core Repair
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {P : List (Vertex 33)} {x y z : Vertex 33}
abbrev Group := Finset (Vertex 33)
def arc (c : Coloring 33) (g : Color) (L : Mask 33) (i j : Vertex 33) :=
  if L i ≠ L j ∧ c.color i j = g then 1 else 0
def links (c : Coloring 33) (g : Color) (L : Mask 33) (U V : Group) :=
  ∑ i ∈ U, ∑ j ∈ V, arc c g L i j
def positive (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (U : Group) :=
  U.filter (fun i => 0 < count c g P i)
theorem arcSym (c : Coloring 33) (g : Color) (L : Mask 33) (i j : Vertex 33) :
    arc c g L i j = arc c g L j i := by
  simp only [arc,ne_comm (a := L i),c.symmetric i j]
theorem linksSym (c : Coloring 33) (g : Color) (L : Mask 33) (U V : Group) :
    links c g L U V = links c g L V U := by
  unfold links
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => arcSym _ _ _ _ _))
theorem pathCount (c : Coloring 33) (g : Color) (z : Vertex 33) (nd : P.Nodup) :
    count c g P z = (P.toFinset.filter (fun j => c.color z j = g)).card := by
  apply Finset.card_bij (fun i _ => P.get i)
  · intro i m
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (P.get_mem i),(Finset.mem_filter.mp m).2⟩
  · intro i _ j _ h
    exact Fin.ext ((List.getElem_inj nd).mp h)
  · intro t m
    obtain ⟨v,e⟩ := Finset.mem_filter.mp m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp v)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩
namespace Seed
theorem acrossCore (s : Seed c g B L R P x y)
    {i j : Vertex 33} (mi : i ∈ verts B) (mj : j ∈ verts B)
    (ne : i ≠ j) (e : c.color i j = g) : L i ≠ L j := by
  intro same
  by_cases h : L i = true
  · exact s.core.fl _ (mem_verts.mpr h) _ (mem_verts.mpr (same.symm.trans h)) ne e
  have u := mem_verts.mp mi
  have t := mem_verts.mp mj
  rw [←s.core.union] at u t
  simp only [join,Bool.or_eq_true] at u t
  exact s.core.fr _ (mem_verts.mpr (u.resolve_left h)) _
    (mem_verts.mpr (t.resolve_left (fun l => h (same.trans l)))) ne e
theorem degreeSplit (s : Seed c g B L R P x y)
    (mz : z ∈ verts B) :
    5 ≤ (∑ j ∈ exterior B P, arc c g L z j) +
      (∑ j ∈ P.toFinset, arc c g L z j) := by
  let U := exterior B P
  let W := (verts (dropOne B z)).filter (fun j => decide (c.color z j = g))
  have nd : W.Nodup := (distinctVerts _).filter _
  have len : 5 ≤ W.toFinset.card := by
    rw [List.toFinset_card_of_nodup nd]
    simpa only [W,contacts,List.countP_eq_length_filter] using s.core.degree _ mz
  let p := fun j => L z ≠ L j ∧ c.color z j = g
  have sub : W.toFinset ⊆ U.filter p ∪ P.toFinset.filter p := by
    intro j m
    obtain ⟨t,e⟩ := List.mem_filter.mp (List.mem_toFinset.mp m)
    simp [dropOne] at t
    have pj : p j := ⟨s.acrossCore mz (mem_verts.mpr t.1) (Ne.symm t.2)
      (of_decide_eq_true e),of_decide_eq_true e⟩
    by_cases w : j ∈ P.toFinset
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨w,pj⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr (mem_verts.mpr t.1),w⟩,pj⟩)
  have bd := len.trans ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
  simpa only [arc,Finset.sum_boole,Nat.cast_id] using bd
theorem exteriorDegree (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) : 2 ≤ ∑ j ∈ exterior B P, arc c g L z j := by
  have bd := s.degreeSplit (List.mem_toFinset.mp (Finset.mem_sdiff.mp mz).1)
  have low : (∑ j ∈ P.toFinset, arc c g L z j) ≤ count c g P z := by
    rw [pathCount c g z s.nd]
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    apply Finset.card_le_card
    intro j m
    obtain ⟨t,_,e⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨t,e⟩
  have cap := (s.packing.bounds _ mz).2.2
  have lim := s.high
  omega
private theorem weightSum (U : Group) (c : Coloring 33) (g : Color) (L : Mask 33)
    (P : List (Vertex 33)) :
    (∑ z ∈ U, ∑ t ∈ U, edge c g L P z t) =
      2*(∑ z ∈ U, (count c g P z - 1)*(∑ t ∈ U, arc c g L z t)) +
      links c g L (positive c g P U) (positive c g P U) := by
  let a := count c g P
  let w := fun z t => (a z - 1)*arc c g L z t
  let b := fun z t => if 0 < a z then if 0 < a t then arc c g L z t else 0 else 0
  have val : ∀ z t, edge c g L P z t = w z t + w t z + b z t := by
    intro z t
    unfold w b a
    rw [arcSym c g L t z]
    unfold edge arc
    split_ifs <;> simp <;> omega
  have e : (∑ z ∈ U, ∑ t ∈ U, b z t) =
      links c g L (positive c g P U) (positive c g P U) := by
    simp only [links,positive,Finset.sum_filter,b,a,Finset.sum_ite_irrel,Finset.sum_const_zero]
  have f : (∑ z ∈ U, ∑ t ∈ U, w t z) = ∑ z ∈ U, ∑ t ∈ U, w z t := Finset.sum_comm
  have k : (∑ z ∈ U, ∑ t ∈ U, w z t) =
      ∑ z ∈ U, (count c g P z - 1)*(∑ t ∈ U, arc c g L z t) := by
    simp only [w,a,Finset.mul_sum]
  simp only [val,Finset.sum_add_distrib]
  rw [e,f,k,two_mul]
theorem totalContact (s : Seed c g B L R P x y) :
    let U := exterior B P
    let V := positive c g P U
    6*(∑ z ∈ U, count c g P z) + links c g L V V ≤
      2*((Price.H P.length-1)*U.card) + 6*V.card := by
  intro U V
  let a := count c g P
  have id : (∑ z ∈ U, a z) = (∑ z ∈ U, (a z-1)) + V.card := by
    have val : ∀ z, a z = (a z-1) + if 0 < a z then 1 else 0 := by
      intro z; split <;> omega
    have eq := Finset.sum_congr (s₁ := U) rfl (fun z _ => val z)
    rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at eq
    exact eq
  have lower : 2*(∑ z ∈ U, (a z-1)) ≤
      ∑ z ∈ U, (a z-1)*(∑ t ∈ U, arc c g L z t) := by
    rw [Nat.mul_comm,Finset.sum_mul]
    exact Finset.sum_le_sum (fun z mz => Nat.mul_le_mul_left _ (s.exteriorDegree mz))
  have upper : (∑ z ∈ U, (cap ((P.length+1)/2) (threshold P L) a z - 1)) ≤
      (Price.H P.length-1)*U.card := by
    rw [Nat.mul_comm,←smul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro z _
    unfold cap threshold Price.H
    split_ifs <;> omega
  have w := s.weighted
  dsimp only at w
  rw [weightSum] at w
  change 2*(∑ z ∈ U, (a z-1)) +
    (2*(∑ z ∈ U, (a z-1)*(∑ t ∈ U, arc c g L z t)) + links c g L V V) ≤
    2*(∑ z ∈ U, (cap ((P.length+1)/2) (threshold P L) a z - 1)) at w
  change 6*(∑ z ∈ U, a z) + _ ≤ _
  omega
end Seed
end Erdos556.Nine.Detour
end

-- NineAvailable
section
namespace Erdos556.Nine.Detour
open Core Repair
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {P : List (Vertex 33)} {x y z t w : Vertex 33} {b : Bool}
def shore (S : Group) (L : Mask 33) (b : Bool) := S.filter (fun i => L i = b)
def active (c : Coloring 33) (g : Color) (B L : Mask 33) (P : List (Vertex 33)) (b : Bool) :=
  shore (positive c g P (exterior B P)) L b
def need (q : Nat) (b : Bool) := if b then Price.r q else Price.y q
namespace Seed
private theorem insertList (s : Seed c g B L R P x y)
    {i j : Fin P.length} (lt : i.val < j.val)
    {Q : List (Vertex 33)} (nd : Q.Nodup) (sub : ∀ u ∈ Q, u ∈ exterior B P)
    (len : Q.length + i.val = j.val + 1)
    (hd : Q.head? = some z) (tl : Q.getLast? = some w)
    (inside : Q.IsChain (fun a d => c.color a d = g))
    (a : i ∈ labels c g P z) (d : j ∈ labels c g P w) : False := by
  let A := P.take (i.val+1)
  let D := P.drop j.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have md : D ⊆ P := fun _ t => List.mem_of_mem_drop t
  have sep : ∀ v ∈ Q, v ∉ P := by
    intro v m n
    exact (Finset.mem_sdiff.mp (sub _ m)).2 (List.mem_toFinset.mpr n)
  have dis : A.Disjoint D := by
    intro v u r
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp u
    obtain ⟨l,hl,f⟩ := List.mem_iff_getElem.mp r
    unfold A at hk e
    unfold D at hl f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj s.nd).mp (e.trans f.symm)
    rw [List.length_take] at hk
    omega
  have na : A.Nodup := s.nd.sublist (List.take_sublist _ _)
  have nd' : D.Nodup := s.nd.sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get i) := by simp [A,List.getLast?_take]
  have fd : D.head? = some (P.get j) := by simp [D,List.head?_drop]
  have first : c.color (P.get i) z = g := (c.symmetric _ _).trans (Finset.mem_filter.mp a).2
  have last : c.color w (P.get j) = g := (Finset.mem_filter.mp d).2
  have join : (A ++ Q).IsChain (fun i j => c.color i j = g) :=
    List.isChain_append.mpr ⟨s.chain.take _,inside,by simpa [la,hd] using first⟩
  apply s.blocked
  refine ⟨(A ++ Q) ++ D,?_,?_,?_,?_,?_,?_⟩
  · apply (na.append nd (fun _ a m => sep _ m (ma a))).append nd'
    intro v h k
    rcases List.mem_append.mp h with t|t
    · exact dis t k
    · exact sep _ t (md k)
  · intro v h
    rcases List.mem_append.mp h with t|t
    · rcases List.mem_append.mp t with m|m
      · exact s.sub (ma m)
      · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp (sub _ m)).1
    · exact s.sub (md t)
  · simp only [A,D,List.length_append,List.length_take,List.length_drop]
    omega
  · simp [List.head?_append,A,List.head?_take,s.head]
  · simp [List.getLast?_append,D,List.getLast?_drop,s.last,show ¬P.length ≤ j.val by omega]
  · exact List.isChain_append.mpr ⟨join,s.chain.drop _,
      by simpa [List.getLast?_append,tl,fd] using last⟩
private theorem noOne (s : Seed c g B L R P x y)
    {i j : Fin P.length} (mz : z ∈ exterior B P) (mw : w ∈ exterior B P)
    (ne : z ≠ w) (e : c.color z w = g)
    (a : i ∈ labels c g P z) (d : j ∈ labels c g P w) :
    i.val+1 ≠ j.val := by
  intro eq
  exact s.insertList (by omega : i.val < j.val) (Q := [z,w]) (by simp [ne])
    (by simp [mz,mw]) (by simp; omega) rfl rfl (by simp [e]) a d
private theorem sameTwo (s : Seed c g B L R P x y)
    {i j : Fin P.length} (mz : z ∈ exterior B P) (mt : t ∈ exterior B P)
    (mw : w ∈ exterior B P) (tz : t ≠ z) (wz : w ≠ z) (u : c.color z t = g)
    (v : c.color z w = g) (a : i ∈ labels c g P t) (d : j ∈ labels c g P w)
    (gap : i.val+2 = j.val ∨ j.val+2 = i.val) : t = w := by
  by_contra ne
  have u' := (c.symmetric _ _).trans u
  have v' := (c.symmetric _ _).trans v
  rcases gap with e|e
  · exact s.insertList (by omega : i.val < j.val) (Q := [t,z,w])
      (by simp [tz,ne,wz.symm]) (by simp [mt,mz,mw]) (by simp; omega)
      rfl rfl (by simp [u',v]) a d
  · exact s.insertList (by omega : j.val < i.val) (Q := [w,z,t])
      (by simp [wz,Ne.symm ne,tz.symm]) (by simp [mt,mz,mw]) (by simp; omega)
      rfl rfl (by simp [v',u]) d a
theorem atLabel (s : Seed c g B L R P x y) (i : Fin P.length) :
    L (P.get i) = true ↔ i.val%2 = 0 := by
  obtain ⟨i,hi⟩ := i
  change L P[i] = true ↔ i%2 = 0
  induction i with
  | zero =>
    have hd := s.head
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd,s.first]
    simp
  | succ i ih =>
    have e := s.acrossCore (s.sub (List.getElem_mem (by omega : i < P.length)))
      (s.sub (List.getElem_mem hi))
      (fun eq => Nat.ne_of_lt (Nat.lt_succ_self i) ((List.getElem_inj s.nd).mp eq))
      (List.isChain_iff_getElem.mp s.chain i hi)
    specialize ih (by omega)
    revert e ih
    cases L P[i] <;> cases L P[i+1] <;> simp <;> omega
theorem shoreBound (s : Seed c g B L R P x y) (b : Bool) :
    (shore P.toFinset L b).card ≤ if b then Price.H P.length else Price.h P.length := by
  rw [←Finset.card_range (if b then Price.H P.length else Price.h P.length)]
  let i := fun z => P.idxOf z
  have data : ∀ z ∈ shore P.toFinset L b,
      i z < P.length ∧ P[i z]? = some z ∧ (b = true ↔ i z % 2 = 0) := by
    intro z mz
    obtain ⟨m,e⟩ := Finset.mem_filter.mp mz
    have lt := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp m)
    have t := List.getElem_idxOf lt
    have p := s.atLabel ⟨i z,lt⟩
    change L P[P.idxOf z] = true ↔ i z%2 = 0 at p
    rw [t,e] at p
    exact ⟨lt,by unfold i; rw [List.getElem?_eq_getElem lt,t],p⟩
  apply Finset.card_le_card_of_injOn (fun z => i z/2)
  · intro z m
    obtain ⟨l,_,e⟩ := data _ m
    apply Finset.mem_range.mpr
    change i z/2 < _
    unfold Price.H Price.h
    split
    · omega
    · rename_i h
      have odd := e.not.mp h
      omega
  · intro z m w n eq
    obtain ⟨_,ez,hz⟩ := data _ m
    obtain ⟨_,ew,hw⟩ := data _ n
    change i z/2 = i w/2 at eq
    have same : i z = i w := by
      by_cases t : b = true
      · have a := hz.mp t; have d := hw.mp t; omega
      · have a := hz.not.mp t; have d := hw.not.mp t; omega
    rw [same,ew] at ez
    exact (Option.some.inj ez).symm
theorem labelFloor (s : Seed c g B L R P x y)
    (i : Fin P.length) (side : L (P.get i) = !b) :
    need P.length b ≤ ((active c g B L P b).filter (fun t => i ∈ labels c g P t)).card := by
  let h := P.get i
  let e := fun z => L h ≠ L z ∧ c.color h z = g
  have bd := s.degreeSplit (s.sub (P.get_mem i))
  simp only [arc,Finset.sum_boole,Nat.cast_id] at bd
  have sub : P.toFinset.filter e ⊆ shore P.toFinset L b := by
    intro z m
    obtain ⟨p,t,_⟩ := Finset.mem_filter.mp m
    refine Finset.mem_filter.mpr ⟨p,?_⟩
    change L (P.get i) ≠ L z at t
    rw [side] at t
    revert t
    cases b <;> cases L z <;> simp
  have out : (exterior B P).filter e ⊆
      (active c g B L P b).filter (fun t => i ∈ labels c g P t) := by
    intro z m
    obtain ⟨p,t,w⟩ := Finset.mem_filter.mp m
    have l : i ∈ labels c g P z := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(c.symmetric _ _).trans w⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨p,Finset.card_pos.mpr ⟨i,l⟩⟩,?_⟩,l⟩
    change L (P.get i) ≠ L z at t
    rw [side] at t
    revert t
    cases b <;> cases L z <;> simp
  have a := (Finset.card_le_card sub).trans (s.shoreBound b)
  have d := Finset.card_le_card out
  change 5 ≤ ((exterior B P).filter e).card + (P.toFinset.filter e).card at bd
  apply le_trans _ d
  unfold need Price.r Price.y
  split_ifs at * <;> omega
theorem activeFloor (s : Seed c g B L R P x y) (b : Bool) :
    need P.length b ≤ (active c g B L P b).card := by
  have lo := s.low
  let i : Fin P.length := ⟨if b then 1 else 0,by split <;> omega⟩
  have t := s.atLabel i
  have side : L (P.get i) = !b := by
    revert t
    cases h : L (P.get i) <;> cases e : b <;> simp [i,e]
  exact (s.labelFloor i side).trans (Finset.card_filter_le _ _)
private theorem activeLabel (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) (lz : L z = b)
    {i : Fin P.length} (a : i ∈ labels c g P z) : L (P.get i) = !b := by
  obtain ⟨m,o⟩ := Finset.mem_sdiff.mp mz
  have ne : z ≠ P.get i := fun e => o (List.mem_toFinset.mpr (e.symm ▸ P.get_mem i))
  have h := s.acrossCore (List.mem_toFinset.mp m) (s.sub (P.get_mem i)) ne
    (Finset.mem_filter.mp a).2
  exact (Bool.eq_not_of_ne (Ne.symm h)).trans (by rw [lz])
private def seen (c : Coloring 33) (g : Color) (B L : Mask 33)
    (P : List (Vertex 33)) (z : Vertex 33) (b : Bool) :=
  (active c g B L P b).filter (fun t => c.color z t = g)
private theorem supply (s : Seed c g B L R P x y)
    (ovr : (active c g B L P b).card < (seen c g B L P z b).card + need P.length b)
    (i : Fin P.length) (l : L (P.get i) = !b) :
    ∃ t ∈ seen c g B L P z b, i ∈ labels c g P t := by
  let A := active c g B L P b
  let V := seen c g B L P z b
  let X := A.filter (fun t => i ∈ labels c g P t)
  have le : V ⊆ A := Finset.filter_subset _ _
  have eq := Finset.card_sdiff_add_card_eq_card le
  by_contra! bad
  have sub : X ⊆ A \ V := by
    intro t m
    obtain ⟨a,k⟩ := Finset.mem_filter.mp m
    exact Finset.mem_sdiff.mpr ⟨a,fun e => bad t e k⟩
  have f := (s.labelFloor _ l).trans (Finset.card_le_card sub)
  change A.card < V.card + need P.length b at ovr
  omega
private theorem witness (m : t ∈ seen c g B L P z b) (lz : L z = !b) :
    t ∈ exterior B P ∧ L t = b ∧ c.color z t = g ∧ t ≠ z ∧ 0 < count c g P t := by
  obtain ⟨u,e⟩ := Finset.mem_filter.mp m
  obtain ⟨v,k⟩ := Finset.mem_filter.mp u
  obtain ⟨p,n⟩ := Finset.mem_filter.mp v
  refine ⟨p,k,e,?_,n⟩
  rintro rfl
  rw [k] at lz
  cases b <;> simp at lz
private theorem blockPositive (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) (lz : L z = !b)
    (ovr : (active c g B L P b).card < (seen c g B L P z b).card + need P.length b)
    (pos : 0 < count c g P z) : False := by
  obtain ⟨i,t⟩ := Finset.card_pos.mp pos
  have p := s.activeLabel mz lz t
  rw [Bool.not_not] at p
  have low := s.low
  let j : Fin P.length := ⟨if i.val+1 < P.length then i.val+1 else i.val-1,
    by split <;> omega⟩
  have step : i.val+1 = j.val ∨ j.val+1 = i.val := by unfold j; split <;> simp; omega
  have l : L (P.get j) = !b := by
    have a := s.atLabel i
    have d := s.atLabel j
    rw [p] at a
    revert a d
    cases b <;> cases L (P.get j) <;> simp <;> omega
  obtain ⟨w,m,h⟩ := s.supply ovr j l
  obtain ⟨mw,_,e,ne,_⟩ := witness m lz
  rcases step with k|k
  · exact s.noOne mz mw ne.symm e t h k
  · exact s.noOne mw mz ne ((c.symmetric _ _).trans e) h t k
private theorem unique (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) (lz : L z = !b)
    (ovr : (active c g B L P b).card < (seen c g B L P z b).card + need P.length b) :
    (seen c g B L P z b).card ≤ 1 := by
  have lo := s.low
  have hi := s.high
  let i : Fin P.length := ⟨if b then 1 else 0,by split <;> omega⟩
  let j : Fin P.length := ⟨i.val+2,by unfold i; split <;> simp <;> omega⟩
  have il : L (P.get i) = !b := by
    have t := s.atLabel i
    revert t
    cases L (P.get i) <;> cases e : b <;> simp [i,e]
  have jl : L (P.get j) = !b := by
    have t := s.atLabel j
    revert t
    cases L (P.get j) <;> cases e : b <;> simp [j,i,e]
  obtain ⟨a,ma,aa⟩ := s.supply ovr i il
  obtain ⟨d,md,dd⟩ := s.supply ovr j jl
  obtain ⟨oa,_,ea,na,_⟩ := witness ma lz
  obtain ⟨od,_,ed,nd,_⟩ := witness md lz
  have ad := s.sameTwo mz oa od na nd ea ed aa dd (.inl rfl)
  have eq : ∀ t ∈ seen c g B L P z b, t = d := by
    intro t m
    obtain ⟨o,k,e,n,pos⟩ := witness m lz
    obtain ⟨u,mm⟩ := Finset.card_pos.mp pos
    have p := s.activeLabel o k mm
    have ru := s.atLabel u
    rw [p] at ru
    have pat : u.val = i.val ∨ u.val = j.val ∨ u.val = j.val+2 := by
      unfold j i
      revert ru
      cases b <;> simp <;> omega
    rcases pat with r|r|r
    · exact s.sameTwo mz o od n nd e ed mm dd (.inl (by rw [r]))
    · rw [←ad]
      exact s.sameTwo mz o oa n na e ea mm aa (.inr (by rw [r]))
    · exact s.sameTwo mz o od n nd e ed mm dd (.inr r.symm)
  exact Finset.card_le_one.mpr (fun _ m _ n => (eq _ m).trans (eq _ n).symm)
theorem unavailable (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) (lz : L z = !b) :
    let X := (active c g B L P b).card
    let k := need P.length b
    let hits := ∑ w ∈ active c g B L P b, arc c g L z w
    hits ≤ X - min k (X-1) ∧ (0 < count c g P z → hits ≤ X-k) := by
  intro X k hits
  have le : hits ≤ (seen c g B L P z b).card := by
    unfold hits
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    apply Finset.card_le_card
    intro w m
    obtain ⟨u,_,t⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨u,t⟩
  by_cases ovr : X < (seen c g B L P z b).card + k
  · have unique := s.unique mz lz ovr
    have low : 1 ≤ X := by
      have f := s.activeFloor b
      have high := s.high
      unfold need Price.r Price.y Price.h Price.H at f
      unfold X
      split at f <;> omega
    exact ⟨by omega,fun pos => False.elim (s.blockPositive mz lz ovr pos)⟩
  · omega
end Seed
def cold (c : Coloring 33) (g : Color) (B L : Mask 33) (P : List (Vertex 33)) (b : Bool) :=
  shore ((exterior B P).filter (fun z => ¬0 < count c g P z)) L b
namespace Seed
theorem between (s : Seed c g B L R P x y) (b : Bool) :
    let F := active c g B L P
    links c g L (F (!b)) (F b) ≤ (F (!b)).card * ((F b).card - need P.length b) := by
  intro F
  unfold links
  rw [←smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro z m
  obtain ⟨a,l⟩ := Finset.mem_filter.mp m
  obtain ⟨mz,p⟩ := Finset.mem_filter.mp a
  exact (s.unavailable mz l).2 p
theorem fringe (s : Seed c g B L R P x y) (b : Bool) :
    let X := active c g B L P b
    let Z := cold c g B L P (!b)
    links c g L Z X ≤ Z.card * (X.card - min (need P.length b) (X.card-1)) := by
  intro X Z
  unfold links
  rw [←smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro z m
  obtain ⟨a,l⟩ := Finset.mem_filter.mp m
  exact (s.unavailable (Finset.mem_filter.mp a).1 l).1
end Seed
def restrict (S : Group) : Mask 33 := fun i => decide (i ∈ S)
theorem vertsRestrict (S : Group) : (verts (restrict S)).toFinset = S := by
  ext i; simp [restrict]
theorem sizeRestrict (S : Group) : size (restrict S) = S.card := by
  rw [←verts_length,←List.toFinset_card_of_nodup (distinctVerts _),vertsRestrict]
theorem splitShore (S : Group) (L : Mask 33) :
    Disjoint (shore S L true) (shore S L false) ∧ shore S L true ∪ shore S L false = S := by
  constructor
  · simp [Finset.disjoint_left,shore]; aesop
  · ext i
    cases v : L i <;> simp [shore,v]
theorem linksAdd (c : Coloring 33) (g : Color) (L : Mask 33) {U V : Group}
    (ap : Disjoint U V) (W : Group) :
    links c g L (U ∪ V) W = links c g L U W + links c g L V W :=
  Finset.sum_union ap
theorem linksSplit (c : Coloring 33) (g : Color) (L : Mask 33) {U V : Group}
    (ap : Disjoint U V) :
    links c g L (U ∪ V) (U ∪ V) =
    links c g L U U + links c g L V V + 2*links c g L U V := by
  rw [linksAdd _ _ _ ap,linksSym _ _ _ U (U ∪ V),linksSym _ _ _ V (U ∪ V),
    linksAdd _ _ _ ap,linksAdd _ _ _ ap,linksSym _ _ _ V U]
  omega
theorem acrossSum (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) :
    links c g L U U = 2*links c g L (shore U L true) (shore U L false) := by
  have no (b : Bool) : links c g L (shore U L b) (shore U L b) = 0 := by
    apply Finset.sum_eq_zero
    intro z m
    apply Finset.sum_eq_zero
    intro w n
    simp [arc,(Finset.mem_filter.mp m).2,(Finset.mem_filter.mp n).2]
  obtain ⟨ap,e⟩ := splitShore U L
  have k := linksSplit c g L ap
  rwa [e,no,no,Nat.zero_add] at k
theorem linkCap (c : Coloring 33) (g : Color) (L : Mask 33) (U V : Group) :
    links c g L U V ≤ U.card * V.card := by
  rw [←smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i _
  simp only [arc,Finset.sum_boole,Nat.cast_id]
  exact Finset.card_filter_le _ _
namespace Seed
theorem cutLinks (s : Seed c g B L R P x y)
    {U V : Group} (ap : Disjoint U V) (us : U ⊆ (verts B).toFinset)
    (vs : V ⊆ (verts B).toFinset) :
    cut c g (restrict U) (restrict V) = links c g L U V := by
  have apart : Apart (restrict U) (restrict V) := by
    intro i m
    exact decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  rw [cutSum _ _ apart,←List.sum_toFinset _ (distinctVerts _),vertsRestrict]
  apply Finset.sum_congr rfl
  intro i hi
  unfold contacts
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((distinctVerts _).filter _),
    List.toFinset_filter,vertsRestrict]
  simp only [arc,Finset.sum_boole,Nat.cast_id,decide_eq_true_eq]
  congr 1
  ext j
  simp only [Finset.mem_filter]
  exact ⟨fun m => ⟨m.1,s.acrossCore (List.mem_toFinset.mp (us hi))
    (List.mem_toFinset.mp (vs m.1)) (fun e => Finset.disjoint_left.mp ap hi (e.symm ▸ m.1)) m.2,m.2⟩,
    fun m => ⟨m.1,m.2.2⟩⟩
theorem induced (s : Seed c g B L R P x y) {U : Group} (sub : U ⊆ (verts B).toFinset) :
    e c g (restrict U) = links c g L (shore U L true) (shore U L false) := by
  have free (b : Bool) : Free c g (verts (restrict (shore U L b))) := by
    intro i m j n ne link
    simp [restrict,shore] at m n
    exact s.acrossCore (List.mem_toFinset.mp (sub m.1)) (List.mem_toFinset.mp (sub n.1))
      ne link (m.2.trans n.2.symm)
  obtain ⟨ap,un⟩ := splitShore U L
  have apart : Apart (restrict (shore U L true)) (restrict (shore U L false)) :=
    fun _ m => decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  have eq : join (restrict (shore U L true)) (restrict (shore U L false)) = restrict U := by
    funext i
    cases p : L i <;> simp [join,restrict,shore,p]
  have k := e_join c g apart
  rw [eq,freeEdges (free true),freeEdges (free false),Nat.zero_add] at k
  exact k.trans (s.cutLinks ap ((Finset.filter_subset _ _).trans sub)
    ((Finset.filter_subset _ _).trans sub))
end Seed
namespace Seed
private theorem coreEdges (s : Seed c g B L R P x y) :
    let U := exterior B P
    let A := ∑ i ∈ U, count c g P i
    P.length + U.card = size B ∧ Price.T P.length ≤ A ∧
    4*U.card + Price.T P.length ≤ A + links c g L (shore U L true) (shore U L false) := by
  intro U A
  let W := P.toFinset
  have sub : W ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (s.sub (List.mem_toFinset.mp m))
  have us : U ⊆ (verts B).toFinset := Finset.sdiff_subset
  have ap : Disjoint U W := Finset.sdiff_disjoint
  have sep : Apart (restrict U) (restrict W) := fun _ m =>
    decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  have eq : join (restrict U) (restrict W) = B := by
    funext i
    cases h : B i <;> by_cases m : i ∈ P
    · exact False.elim (Bool.false_ne_true (h.symm.trans (mem_verts.mp (s.sub m))))
    all_goals simp [join,restrict,U,W,exterior,h,m]
  have len : size (restrict W) = P.length := (sizeRestrict _).trans
    (List.toFinset_card_of_nodup s.nd)
  have sizeEq := size_join sep
  rw [eq,len,sizeRestrict] at sizeEq
  have cap : e c g (restrict W) ≤ Price.h P.length * Price.H P.length := by
    rw [s.induced sub,linksSym]
    exact (linkCap _ _ _ _ _).trans (Nat.mul_le_mul (s.shoreBound false) (s.shoreBound true))
  have cutEq : cut c g (restrict U) (restrict W) = A := by
    rw [s.cutLinks ap us sub]
    apply Finset.sum_congr rfl
    intro i m
    rw [pathCount c g i s.nd]
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,
      fun p => ⟨p.1,s.acrossCore (List.mem_toFinset.mp (us m)) (List.mem_toFinset.mp (sub p.1))
        (fun t => Finset.disjoint_left.mp ap m (t.symm ▸ p.1)) p.2,p.2⟩⟩
  have lo := s.low
  have high := s.high
  have opt := s.core.opt
  rw [←eq] at opt
  have deleted := bip_deletion opt sep (by omega)
  rw [len,cutEq] at deleted
  have total := e_join c g sep
  rw [eq,s.induced us,cutEq] at total
  have gain := s.core.strict (by omega)
  have small : Price.h P.length * Price.H P.length ≤ 4*P.length := by
    apply le_trans (Nat.mul_le_mul_right _ (show Price.h P.length ≤ 4 by unfold Price.h; omega))
    exact Nat.mul_le_mul_left _ (by unfold Price.H; omega)
  unfold Price.T
  omega
private theorem activeCap (s : Seed c g B L R P x y) :
    (∑ i ∈ exterior B P, count c g P i) ≤
    Price.h P.length*(active c g B L P true).card +
    Price.H P.length*(active c g B L P false).card := by
  let U := exterior B P
  let V := positive c g P U
  have eq : (∑ i ∈ V, count c g P i) = ∑ i ∈ U, count c g P i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z m n
    exact Nat.eq_zero_of_not_pos (fun t => n (Finset.mem_filter.mpr ⟨m,t⟩))
  obtain ⟨ap,u⟩ := splitShore V L
  rw [←eq,←u,Finset.sum_union ap]
  have bd (b : Bool) : (∑ i ∈ shore V L b, count c g P i) ≤
      (if b then Price.h P.length else Price.H P.length)*(shore V L b).card := by
    rw [Nat.mul_comm,←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i m
    obtain ⟨t,k⟩ := Finset.mem_filter.mp m
    have v := s.countBound (Finset.mem_filter.mp t).1
    rw [threshold,k] at v
    exact v
  exact Nat.add_le_add (bd true) (bd false)
end Seed
private theorem partition (c : Coloring 33) (g : Color) (B L : Mask 33)
    (P : List (Vertex 33)) (b : Bool) :
    Disjoint (active c g B L P b) (cold c g B L P b) ∧
    active c g B L P b ∪ cold c g B L P b = shore (exterior B P) L b := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro i m n
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp n).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2
  · ext i
    by_cases h : 0 < count c g P i <;> simp [cold,active,positive,shore,h] <;> grind
namespace Seed
theorem extendsTwo (s : Seed c g B L R P x y)
    (lo : 17 ≤ size B) (hi : size B ≤ 26) : False := by
  let U := exterior B P
  let V := positive c g P U
  let X := active c g B L P true
  let Y := active c g B L P false
  let D := cold c g B L P true
  let F := cold c g B L P false
  let Z := links c g L D F + links c g L D Y + links c g L F X
  let E := links c g L X Y
  let A := ∑ i ∈ U, count c g P i
  obtain ⟨dx,l⟩ : Disjoint X D ∧ X ∪ D = shore U L true := partition _ _ _ _ _ _
  obtain ⟨fy,r⟩ : Disjoint Y F ∧ Y ∪ F = shore U L false := partition _ _ _ _ _ _
  have parts : U.card = X.card + D.card + Y.card + F.card := by
    obtain ⟨ap,eq⟩ := splitShore U L
    have len := Finset.card_union_of_disjoint ap
    rw [eq,←l,←r,Finset.card_union_of_disjoint dx,Finset.card_union_of_disjoint fy] at len
    omega
  have ed : links c g L (shore U L true) (shore U L false) = E + Z := by
    rw [←l,←r,linksAdd _ _ _ dx,linksSym _ _ _ X (Y ∪ F),linksSym _ _ _ D (Y ∪ F),
      linksAdd _ _ _ fy,linksAdd _ _ _ fy,linksSym _ _ _ Y X,linksSym _ _ _ Y D,
      linksSym _ _ _ F D]
    unfold E Z
    omega
  obtain ⟨len,floor,total⟩ := s.coreEdges
  change P.length + U.card = size B at len
  change 4*U.card + Price.T P.length ≤ A + links c g L (shore U L true) (shore U L false) at total
  rw [ed,←Nat.add_assoc] at total
  apply Price.impossible (A := A) s.low s.high (by omega) (by omega) parts
    (s.activeFloor true) (s.activeFloor false) floor s.activeCap total
  · apply le_min
    · exact s.between false
    · rw [show E = links c g L Y X from linksSym _ _ _ _ _]
      exact s.between true
  · have d : links c g L D Y ≤ D.card*(Y.card-Price.my P.length Y.card) := s.fringe false
    have f : links c g L F X ≤ (X.card-Price.mx P.length X.card)*F.card := by
      rw [Nat.mul_comm]
      exact s.fringe true
    exact Nat.add_le_add (Nat.add_le_add (linkCap _ _ _ _ _) d) f
  · have w : 6*A + links c g L V V ≤ 2*((Price.H P.length-1)*U.card) + 6*V.card :=
      s.totalContact
    have de : links c g L V V = 2*E := acrossSum c g L V
    have pv : V.card = X.card + Y.card := by
      obtain ⟨ap,eq⟩ := splitShore V L
      exact (congrArg Finset.card eq.symm).trans (Finset.card_union_of_disjoint ap)
    rw [de,pv] at w
    omega
end Seed
theorem extendPath (s : Setup c g B L R) (lo : 17 ≤ size B) (hi : size B ≤ 26)
    (first : x ∈ verts L) {q : Nat} (low : 4 ≤ q) (high : q ≤ 6)
    (p : PathOn c g B x y q) : PathOn c g B x y (q+2) := by
  obtain ⟨P,nd,sub,rfl,hd,tl,ch⟩ := p
  by_contra no
  exact Seed.extendsTwo ⟨s,mem_verts.mp first,nd,sub,hd,tl,ch,low,high,no⟩ lo hi
end Erdos556.Nine.Detour
end

-- NineSeed
section
namespace Erdos556.Nine.Detour
open Core Repair
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {U V X Y : Group} {a d i j : Vertex 33}
namespace Start
def allV (L : Mask 33) : Group := (verts L).toFinset
def N (c : Coloring 33) (g : Color) (U : Group) (i : Vertex 33) :=
  U.filter (fun j => c.color i j = g)
def edges (c : Coloring 33) (g : Color) (U V : Group) :=
  ∑ i ∈ U, (N c g V i).card
@[simp] theorem allSize (L : Mask 33) : (allV L).card = size L := by
  rw [allV,List.toFinset_card_of_nodup (distinctVerts _),verts_length]
theorem swap (c : Coloring 33) (g : Color) (U V : Group) :
    edges c g U V = edges c g V U := by
  have sum (U V : Group) :
      edges c g U V = ∑ i ∈ U, ∑ j ∈ V, if c.color i j = g then 1 else 0 := by
    simp only [edges,N,Finset.sum_boole,Nat.cast_id]
  rw [sum,sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [c.symmetric]
theorem upper (c : Coloring 33) (g : Color) (U V : Group) :
    edges c g U V ≤ U.card * V.card := by
  rw [←smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun _ _ => Finset.card_filter_le _ _)
theorem split (c : Coloring 33) (g : Color) (dis : Disjoint U V) (X : Group) :
    edges c g (U ∪ V) X = edges c g U X + edges c g V X := Finset.sum_union dis
theorem splitRight (c : Coloring 33) (g : Color) (U : Group) (dis : Disjoint X Y) :
    edges c g U (X ∪ Y) = edges c g U X + edges c g U Y := by
  rw [swap,split _ _ dis,swap _ _ X,swap _ _ Y]
theorem takeOut (c : Coloring 33) (g : Color) (V : Group) (m : i ∈ U) :
    edges c g U V = (N c g V i).card + edges c g (U.erase i) V :=
  (Finset.add_sum_erase _ _ m).symm
theorem total (s : Setup c g B L R) :
    e c g B = edges c g (allV L) (allV R) := by
  rw [s.el,cutSum _ _ s.ap,←List.sum_toFinset _ (distinctVerts _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
    ((distinctVerts _).filter _),List.toFinset_filter]
  simp only [N,allV,decide_eq_true_eq]
theorem inB (s : Setup c g B L R) (m : i ∈ allV L) : i ∈ verts B := by
  rw [←s.union]
  simp [join,mem_verts.mp (List.mem_toFinset.mp m)]
theorem apart (s : Setup c g B L R) (m : i ∈ allV L) (n : j ∈ allV R) :
    i ≠ j := by
  rintro rfl
  exact Bool.false_ne_true ((s.ap _ (mem_verts.mp (List.mem_toFinset.mp m))).symm.trans
    (mem_verts.mp (List.mem_toFinset.mp n)))
theorem deg (s : Setup c g B L R) (m : i ∈ allV L) : 5 ≤ (N c g (allV R) i).card := by
  have d := s.degree _ (inB s m)
  rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
    ((distinctVerts _).filter _)] at d
  apply le_trans d
  apply Finset.card_le_card
  intro j t
  obtain ⟨u,w⟩ := List.mem_filter.mp (List.mem_toFinset.mp t)
  have v := mem_verts.mp u
  simp only [dropOne,Bool.and_eq_true,decide_eq_true_eq] at v
  have h := v.1
  rw [←s.union] at h
  simp only [join,Bool.or_eq_true] at h
  have r := h.resolve_left (fun l => s.fl _ (List.mem_toFinset.mp m) _ (mem_verts.mpr l)
    (Ne.symm v.2) (of_decide_eq_true w))
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_verts.mpr r),of_decide_eq_true w⟩
theorem loseOne (c : Coloring 33) (g : Color) (U : Group) (i j : Vertex 33) :
    (N c g U i).card ≤ (N c g (U.erase j) i).card + 1 := by
  have sub : N c g U i ⊆ insert j (N c g (U.erase j) i) := by
    intro x m
    obtain ⟨t,e⟩ := Finset.mem_filter.mp m
    by_cases h : x = j
    · exact Finset.mem_insert.mpr (.inl h)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h,t⟩,e⟩))
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
def rest (L : Mask 33) (a d : Vertex 33) := ((allV L).erase a).erase d
theorem remDegree (s : Setup c g B L R) (a d : Vertex 33)
    (m : j ∈ allV R) : 3 ≤ (N c g (rest L a d) j).card := by
  have bd := deg (Ear.flipSetup s) m
  have l := loseOne c g (allV L) j a
  have r := loseOne c g ((allV L).erase a) j d
  unfold rest
  omega
theorem remSize (ha : a ∈ allV L) (hd : d ∈ allV L) (ne : a ≠ d) :
    (rest L a d).card + 2 = size L := by
  have e := Finset.card_erase_add_one ha
  have f := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne.symm,hd⟩)
  change (rest L a d).card + 1 = ((allV L).erase a).card at f
  rw [allSize] at e
  omega
private theorem bridge (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    {z t w : Vertex 33} (mz : z ∈ rest L a d)
    (u : t ∈ N c g (allV R) a) (v : w ∈ N c g (allV R) d)
    (zt : c.color z t = g) (zw : c.color z w = g) : t = w := by
  obtain ⟨zd,h⟩ := Finset.mem_erase.mp mz
  obtain ⟨za,ml⟩ := Finset.mem_erase.mp h
  obtain ⟨mt,at'⟩ := Finset.mem_filter.mp u
  obtain ⟨mw,dw⟩ := Finset.mem_filter.mp v
  by_contra bad
  refine no ⟨[a,t,z,w,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha mt,Ne.symm za,apart s ha mw,ne,(apart s ml mt).symm,bad,
      (apart s hd mt).symm,apart s ml mw,zd,(apart s hd mw).symm]
  · simp [List.cons_subset,inB s ha,inB s hd,inB s ml,inB (Ear.flipSetup s) mt,
      inB (Ear.flipSetup s) mw]
  · simp [at',(c.symmetric _ _).trans zt,zw,(c.symmetric _ _).trans dw]
private theorem largeUnion (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    (small : size L ≤ 16) :
    6 ≤ (N c g (allV R) a ∪ N c g (allV R) d).card := by
  let A := N c g (allV R) a
  let D := N c g (allV R) d
  let T := rest L a d
  by_contra! bad
  have aa : 5 ≤ A.card := deg s ha
  have dd : 5 ≤ D.card := deg s hd
  change (A ∪ D).card < 6 at bad
  have eq : A = D :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₂ := D)) (by omega)).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm
  have low : A.card*3 ≤ edges c g A T := by
    rw [←smul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum (fun _ m => remDegree s _ _ (Finset.mem_filter.mp m).1)
  have upper : edges c g T A ≤ T.card := by
    rw [←Nat.mul_one T.card,←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro z m
    apply Finset.card_le_one.mpr
    intro t ht w hw
    obtain ⟨u,p⟩ := Finset.mem_filter.mp ht
    obtain ⟨v,q⟩ := Finset.mem_filter.mp hw
    exact bridge s ha hd ne no m u (show w ∈ D by rw [←eq]; exact v) p q
  rw [swap] at low
  have len : T.card+2 = size L := remSize ha hd ne
  omega
private theorem missing (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    {z : Vertex 33} (mz : z ∈ rest L a d) :
    let A := N c g (allV R) a
    let D := N c g (allV R) d
    let Z := N c g (allV R) z
    Z.card + (if size L ≤ 16 then 5 else 4) ≤ size R ∧
    (¬Disjoint Z A → Z.card + D.card ≤ size R + 1) ∧
    (¬Disjoint Z D → Z.card + A.card ≤ size R + 1) := by
  intro A D Z
  have sum : ∀ V, V ⊆ allV R → V.card + Z.card ≤ size R + (Z ∩ V).card := by
    intro V sub
    have e := Finset.card_union_add_card_inter Z V
    have k : (Z ∪ V).card ≤ size R :=
      (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) sub)).trans
        (allSize R).le
    omega
  have ar : A ⊆ allV R := Finset.filter_subset _ _
  have dr : D ⊆ allV R := Finset.filter_subset _ _
  have aa : 5 ≤ A.card := deg s ha
  have dd : 5 ≤ D.card := deg s hd
  have eq : ∀ i ∈ Z ∩ A, ∀ j ∈ Z ∩ D, i = j := by
    intro i m j n
    obtain ⟨p,u⟩ := Finset.mem_inter.mp m
    obtain ⟨q,v⟩ := Finset.mem_inter.mp n
    exact bridge s ha hd ne no mz u v (Finset.mem_filter.mp p).2 (Finset.mem_filter.mp q).2
  have first : ¬Disjoint Z A → Z.card + D.card ≤ size R + 1 := by
    intro hit
    obtain ⟨i,m,u⟩ := Finset.not_disjoint_iff.mp hit
    have e := eq i (Finset.mem_inter.mpr ⟨m,u⟩)
    have k := (Finset.card_le_one (s := Z ∩ D)).mpr
      (fun _ p _ q => (e _ p).symm.trans (e _ q))
    have := sum D dr
    omega
  have last : ¬Disjoint Z D → Z.card + A.card ≤ size R + 1 := by
    intro hit
    obtain ⟨j,m,v⟩ := Finset.not_disjoint_iff.mp hit
    have e := fun i u => eq i u j (Finset.mem_inter.mpr ⟨m,v⟩)
    have k := (Finset.card_le_one (s := Z ∩ A)).mpr
      (fun _ p _ q => (e _ p).trans (e _ q).symm)
    have := sum A ar
    omega
  refine ⟨?_,first,last⟩
  by_cases l : Disjoint Z A
  · have e := sum A ar
    rw [Finset.disjoint_iff_inter_eq_empty.mp l,Finset.card_empty] at e
    split <;> omega
  by_cases r : Disjoint Z D
  · have e := sum D dr
    rw [Finset.disjoint_iff_inter_eq_empty.mp r,Finset.card_empty] at e
    split <;> omega
  split
  · rename_i small
    have big : 6 ≤ (A ∪ D).card := largeUnion s ha hd ne no small
    obtain ⟨i,m,u⟩ := Finset.not_disjoint_iff.mp l
    obtain ⟨j,n,v⟩ := Finset.not_disjoint_iff.mp r
    have t : i ∈ Z ∩ A := Finset.mem_inter.mpr ⟨m,u⟩
    have w : j ∈ Z ∩ D := Finset.mem_inter.mpr ⟨n,v⟩
    have all : ∀ k ∈ Z ∩ (A ∪ D), k = j := by
      intro k mk
      obtain ⟨p,q⟩ := Finset.mem_inter.mp mk
      rcases Finset.mem_union.mp q with a|d
      · exact eq k (Finset.mem_inter.mpr ⟨p,a⟩) _ w
      · exact (eq _ t k (Finset.mem_inter.mpr ⟨p,d⟩)).symm.trans (eq _ t _ w)
    have one := (Finset.card_le_one (s := Z ∩ (A ∪ D))).mpr
      (fun _ p _ q => (all _ p).trans (all _ q).symm)
    have := sum _ (Finset.union_subset ar dr)
    omega
  · have := first l
    omega
private theorem twoRows (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L) :
    let T := rest L a d
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
      ¬Disjoint (N c g (allV R) i) (N c g (allV R) a) ∧
      ¬Disjoint (N c g (allV R) j) (N c g (allV R) d) := by
  intro T
  obtain ⟨u,mu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (deg s ha))
  obtain ⟨v,mv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (deg s hd))
  have del := remDegree s a d (Finset.mem_filter.mp mu).1
  have der := remDegree s a d (Finset.mem_filter.mp mv).1
  obtain ⟨i,mi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) del)
  obtain ⟨j,mj,ne⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (by decide) der) i
  obtain ⟨ti,ei⟩ := Finset.mem_filter.mp mi
  obtain ⟨tj,ej⟩ := Finset.mem_filter.mp mj
  exact ⟨i,ti,j,tj,ne.symm,Finset.not_disjoint_iff.mpr
    ⟨u,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mu).1,(c.symmetric _ _).trans ei⟩,mu⟩,
    Finset.not_disjoint_iff.mpr
    ⟨v,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mv).1,(c.symmetric _ _).trans ej⟩,mv⟩⟩
private theorem rowCheck : ∀ a b : Fin 27, a.val+b.val ≤ 26 → 5 ≤ a.val → 5 ≤ b.val →
    2*(b.val+1) + (a.val-4)*(b.val - if a.val ≤ 16 then 5 else 4) ≤ 4*(a.val+b.val) := by
  decide +kernel
theorem four (s : Setup c g B L R) (hi : size B ≤ 26)
    (ha : a ∈ verts L) (hd : d ∈ verts L) (ne : a ≠ d) :
    PathOn c g B a d 5 := by
  have al : a ∈ allV L := List.mem_toFinset.mpr ha
  have dl : d ∈ allV L := List.mem_toFinset.mpr hd
  have pos : 0 < size B := by
    have := List.length_pos_of_mem (inB s al)
    rwa [verts_length] at this
  have split := s.split
  obtain ⟨_,l,r⟩ := s.range.resolve_left (by omega)
  by_contra no
  let T := rest L a d
  obtain ⟨i,mi,j,mj,ij,u,v⟩ := twoRows s al dl
  have left := (missing s al dl ne no mi).2.1 u
  have right := (missing s al dl ne no mj).2.2 v
  let W := (T.erase i).erase j
  have len : W.card = size L - 4 := by
    have a : T.card+2 = size L := remSize al dl ne
    have b : (T.erase i).card + 1 = T.card := Finset.card_erase_add_one mi
    have z : W.card + 1 = (T.erase i).card :=
      Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ij.symm,mj⟩)
    omega
  have row : edges c g W (allV R) ≤ W.card * (size R - if size L ≤ 16 then 5 else 4) := by
    rw [←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro z m
    have t := (missing s al dl ne no (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase m))).1
    omega
  rw [len] at row
  have eq := total s
  rw [takeOut _ _ _ al,takeOut _ _ _ (Finset.mem_erase.mpr ⟨ne.symm,dl⟩)] at eq
  change e c g B = _ + (_ + edges c g T (allV R)) at eq
  rw [takeOut _ _ _ mi,takeOut _ _ _ (Finset.mem_erase.mpr ⟨ij.symm,mj⟩)] at eq
  have ar : 2*(size R+1) + (size L-4)*(size R - if size L ≤ 16 then 5 else 4) ≤
      4*(size L+size R) :=
    rowCheck ⟨size L,by omega⟩ ⟨size R,by omega⟩ (by change size L+size R ≤ 26; omega) l r
  have ovr := s.strict pos
  unfold W T at *
  omega
end Start
namespace Start
def reach (c : Coloring 33) (g : Color) (U V : Group) :=
  U.filter (fun i => (N c g V i).Nonempty)
private theorem apart3 (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV R)
    (no : ¬PathOn c g B a d 4)
    (u : i ∈ N c g ((allV L).erase a) d) (v : j ∈ N c g ((allV R).erase d) a) :
    c.color i j ≠ g := by
  intro e
  obtain ⟨l,di⟩ := Finset.mem_filter.mp u
  obtain ⟨r,aj⟩ := Finset.mem_filter.mp v
  obtain ⟨ia,il⟩ := Finset.mem_erase.mp l
  obtain ⟨jd,jr⟩ := Finset.mem_erase.mp r
  refine no ⟨[a,j,i,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha jr,Ne.symm ia,apart s ha hd,(apart s il jr).symm,jd,apart s il hd]
  · simp [List.cons_subset,inB s ha,inB s il,inB (Ear.flipSetup s) jr,inB (Ear.flipSetup s) hd]
  · simp [aj,(c.symmetric _ _).trans e,(c.symmetric _ _).trans di]
private theorem apart5 (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV R)
    (no : ¬PathOn c g B a d 4) (long : ¬PathOn c g B a d 6)
    (u : i ∈ reach c g ((allV L).erase a) (N c g ((allV R).erase d) a))
    (v : j ∈ reach c g ((allV R).erase d) (N c g ((allV L).erase a) d)) :
    c.color i j ≠ g := by
  intro e
  obtain ⟨l,p,mp⟩ := Finset.mem_filter.mp u
  obtain ⟨r,q,mq⟩ := Finset.mem_filter.mp v
  obtain ⟨ia,il⟩ := Finset.mem_erase.mp l
  obtain ⟨jd,jr⟩ := Finset.mem_erase.mp r
  obtain ⟨pa,ip⟩ := Finset.mem_filter.mp mp
  obtain ⟨qd,jq⟩ := Finset.mem_filter.mp mq
  have miss := apart3 s ha hd no qd pa
  have iq : i ≠ q := fun k => miss (k ▸ ip)
  have pj : p ≠ j := fun k => miss ((c.symmetric _ _).trans (k.symm ▸ jq))
  obtain ⟨t,ap⟩ := Finset.mem_filter.mp pa
  obtain ⟨m,dq⟩ := Finset.mem_filter.mp qd
  obtain ⟨pd,pr⟩ := Finset.mem_erase.mp t
  obtain ⟨qa,ql⟩ := Finset.mem_erase.mp m
  refine long ⟨[a,p,i,j,q,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha pr,Ne.symm ia,apart s ha jr,Ne.symm qa,apart s ha hd,
      (apart s il pr).symm,pj,(apart s ql pr).symm,pd,apart s il jr,iq,
      apart s il hd,(apart s ql jr).symm,jd,apart s ql hd]
  · simp [List.cons_subset,inB s ha,inB s il,inB s ql,inB (Ear.flipSetup s) pr,
      inB (Ear.flipSetup s) jr,inB (Ear.flipSetup s) hd]
  · simp [ap,(c.symmetric _ _).trans ip,e,jq,(c.symmetric _ _).trans dq]
private theorem grow (s : Setup c g B L R) (ha : a ∈ allV L) (d : Vertex 33) :
    let U := (allV L).erase a
    let A := N c g ((allV R).erase d) a
    4 ≤ A.card ∧ 4 ≤ (reach c g U A).card := by
  intro U A
  have n := loseOne c g (allV R) a d
  have o := deg s ha
  have l : 4 ≤ A.card := by unfold A; omega
  obtain ⟨p,m⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) l)
  have t := (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).2
  have h := deg (Ear.flipSetup s) t
  have k := loseOne c g (allV L) p a
  have sub : N c g U p ⊆ reach c g U A := by
    intro i mi
    obtain ⟨li,e⟩ := Finset.mem_filter.mp mi
    exact Finset.mem_filter.mpr ⟨li,p,Finset.mem_filter.mpr ⟨m,(c.symmetric _ _).trans e⟩⟩
  exact ⟨l,le_trans (by unfold U; omega) (Finset.card_le_card sub)⟩
private theorem unreachable (c : Coloring 33) (g : Color) {U V : Group} :
    ∀ i ∈ U \ reach c g U V, ∀ j ∈ V, c.color i j ≠ g := by
  intro i mi j mj e
  obtain ⟨m,no⟩ := Finset.mem_sdiff.mp mi
  exact no (Finset.mem_filter.mpr ⟨m,j,Finset.mem_filter.mpr ⟨mj,e⟩⟩)
private theorem noEdges (h : ∀ i ∈ U, ∀ j ∈ V, c.color i j ≠ g) : edges c g U V = 0 := by
  apply Finset.sum_eq_zero
  intro i m
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_of_forall_notMem (fun j t =>
    h _ m j (Finset.mem_filter.mp t).1 (Finset.mem_filter.mp t).2)
end Start
namespace Start
private theorem layerArithmetic {a b c d u v : Nat}
    (la : 4 ≤ a) (lb : 4 ≤ b) (lc : 4 ≤ c) (ld : 4 ≤ d)
    (hi : 2+a+b+c+d+u+v ≤ 26) :
    1+a+b+c*a+b*d+c*v+u*d+u*v ≤ 4*(2+a+b+c+d+u+v) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le la
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le lc
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ld
  have small : ∀ x y : Fin 9, x.val+y.val ≤ 8 → x.val*y.val ≤ 16 := by decide +kernel
  have cap : (c+b+u)*(a+d+v) ≤ 16 :=
    small ⟨c+b+u,by omega⟩ ⟨a+d+v,by omega⟩ (by change c+b+u+(a+d+v) ≤ 8; omega)
  simp only [Nat.add_mul,Nat.mul_add] at cap ⊢
  omega
private theorem layers {A D : Group} (asub : A ⊆ V) (dsub : D ⊆ U)
    (no : ∀ i ∈ D, ∀ j ∈ A, c.color i j ≠ g)
    (long : ∀ i ∈ reach c g U A, ∀ j ∈ reach c g V D, c.color i j ≠ g)
    (la : 4 ≤ A.card) (ld : 4 ≤ D.card) (ls : 4 ≤ (reach c g U A).card)
    (lt : 4 ≤ (reach c g V D).card) (hi : 2+U.card+V.card ≤ 26) :
    1+A.card+D.card+edges c g U V ≤ 4*(2+U.card+V.card) := by
  let S := reach c g U A
  let T := reach c g V D
  let W := (U \ S) \ D
  let Z := (V \ T) \ A
  have su : S ⊆ U := Finset.filter_subset _ _
  have tv : T ⊆ V := Finset.filter_subset _ _
  have ds : D ⊆ U \ S := by
    intro i m
    refine Finset.mem_sdiff.mpr ⟨dsub m,?_⟩
    intro h
    obtain ⟨_,j,t⟩ := Finset.mem_filter.mp h
    exact no _ m _ (Finset.mem_filter.mp t).1 (Finset.mem_filter.mp t).2
  have at' : A ⊆ V \ T := by
    intro j m
    refine Finset.mem_sdiff.mpr ⟨asub m,?_⟩
    intro h
    obtain ⟨_,i,t⟩ := Finset.mem_filter.mp h
    exact no _ (Finset.mem_filter.mp t).1 _ m ((c.symmetric _ _).trans (Finset.mem_filter.mp t).2)
  have wa : edges c g W A = 0 :=
    noEdges (fun _ m => unreachable c g _ (Finset.mem_sdiff.mp m).1)
  have dz : edges c g D Z = 0 := by
    rw [swap]
    exact noEdges (fun _ m => unreachable c g _ (Finset.mem_sdiff.mp m).1)
  have st : edges c g S T = 0 := noEdges long
  have da : edges c g D A = 0 := noEdges no
  have left (V : Group) :
      edges c g U V = edges c g W V + edges c g D V + edges c g S V := by
    have e := split c g (show Disjoint (U \ S) S from Finset.sdiff_disjoint) V
    have f := split c g (show Disjoint W D from Finset.sdiff_disjoint) V
    have k : W ∪ D = U \ S := Finset.sdiff_union_of_subset ds
    rw [k] at f
    rw [Finset.sdiff_union_of_subset su,f] at e
    exact e
  have right (U : Group) :
      edges c g U V = edges c g U Z + edges c g U A + edges c g U T := by
    have e := splitRight c g U (show Disjoint (V \ T) T from Finset.sdiff_disjoint)
    have f := splitRight c g U (show Disjoint Z A from Finset.sdiff_disjoint)
    have k : Z ∪ A = V \ T := Finset.sdiff_union_of_subset at'
    rw [k] at f
    rw [Finset.sdiff_union_of_subset tv,f] at e
    exact e
  have l : W.card+D.card+S.card = U.card := by
    rw [show W.card+D.card = (U \ S).card from Finset.card_sdiff_add_card_eq_card ds,
      Finset.card_sdiff_add_card_eq_card su]
  have r : Z.card+A.card+T.card = V.card := by
    rw [show Z.card+A.card = (V \ T).card from Finset.card_sdiff_add_card_eq_card at',
      Finset.card_sdiff_add_card_eq_card tv]
  change 4 ≤ S.card at ls
  change 4 ≤ T.card at lt
  have bound := layerArithmetic (u := W.card) (v := Z.card) la ld ls lt (by omega)
  rw [left,right W,right D,right S,wa,dz,st,da]
  have wz := upper c g W Z
  have wt := upper c g W T
  have dt := upper c g D T
  have sz := upper c g S Z
  have sa := upper c g S A
  omega
theorem five (s : Setup c g B L R) (lo : 17 ≤ size B) (hi : size B ≤ 26)
    (ha : a ∈ verts L) (hd : d ∈ verts R) : PathOn c g B a d 6 := by
  by_cases short : PathOn c g B a d 4
  · exact extendPath s lo hi ha (by decide) (by decide) short
  by_contra long
  have al : a ∈ allV L := List.mem_toFinset.mpr ha
  have dr : d ∈ allV R := List.mem_toFinset.mpr hd
  let U := (allV L).erase a
  let V := (allV R).erase d
  let A := N c g V a
  let D := N c g U d
  have eq : 2+U.card+V.card = size B := by
    have l : U.card+1 = size L := (Finset.card_erase_add_one al).trans (allSize _)
    have r : V.card+1 = size R := (Finset.card_erase_add_one dr).trans (allSize _)
    have t := s.split
    omega
  obtain ⟨la,ls⟩ := grow s al d
  obtain ⟨ld,lt⟩ := grow (Ear.flipSetup s) dr a
  have cap : 1+A.card+D.card+edges c g U V ≤ 4*(2+U.card+V.card) :=
    layers (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun _ p _ q => apart3 s al dr short p q)
      (fun _ p _ q => apart5 s al dr short long p q) la ld ls lt (eq.le.trans hi)
  have cost := total s
  rw [takeOut _ _ _ al,swap _ _ _ (allV R),takeOut _ _ _ dr,swap _ _ V U] at cost
  have upper : (N c g (allV R) a).card ≤ A.card+1 := loseOne c g (allV R) a d
  change e c g B = (N c g (allV R) a).card + (D.card + edges c g U V) at cost
  have gain := s.strict (by omega)
  omega
end Start
theorem paths (s : Setup c g B L R) (lo : 17 ≤ size B) (hi : size B ≤ 26) :
    Ear.Paths c g B L R := by
  have flip := Ear.flipSetup s
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x m y n
    exact extendPath s lo hi m (by decide) (by decide) (Start.five s lo hi m n)
  · intro x m y n ne
    exact extendPath s lo hi m (by decide) (by decide) (Start.four s hi m n ne)
  · intro x m y n ne
    exact extendPath flip lo hi m (by decide) (by decide) (Start.four flip hi m n ne)
  · exact fun _ m _ n => Start.five s lo hi m n
  · exact fun _ m _ n ne => Start.four s hi m n ne
  · exact fun _ m _ n ne => Start.four flip hi m n ne
theorem medium (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (lo : 17 ≤ size B) (hi : size B ≤ 26) :
    size B ≤ 23 ∧ ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v := by
  have p := paths s lo hi
  have k := s.strictRange avoid p.seven p.sixL p.sixR
  exact ⟨k,Ear.noEar s avoid lo k p⟩
theorem remaining (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) :
    size B = 0 ∨ 27 ≤ size B ∨
      (17 ≤ size B ∧ size B ≤ 23 ∧ ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v) := by
  rcases s.range with empty|⟨low,_⟩
  · exact .inl empty
  by_cases hi : size B ≤ 26
  · exact .inr (.inr ⟨low,medium s avoid low hi⟩)
  · exact .inr (.inl (by omega))
end Erdos556.Nine.Detour
end

-- LevelsBudget
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
def NearShape : Prop :=
  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S C : Finset V) {l : Nat}, 6 ≤ l → C ⊆ S → #C = l →
      ¬ Occurs G S (l+2) → pairs l - (l-4) < edges G C →
      Shape G (S \ C) (d G C)
theorem geometry_of_near (near : NearShape) {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {l : Nat} (hl : 6 ≤ l) (even : l % 2 = 0) :
    Geometry G l := by
  intro S C _ sub hc _ cycle avoid
  exact ⟨near G S C hl sub hc avoid, fun _ =>
    ⟨pair_cap G (by omega) hc sub cycle avoid,
     EvenCore.charge G (by omega) even hc sub cycle avoid⟩⟩
theorem ten_of_near (near : NearShape) : RamseyCycle 10 37 :=
  ten_of_geometry fun _ _ => ⟨geometry_of_near near _ (by decide) (by decide),
    geometry_of_near near _ (by decide) (by decide)⟩
theorem twelve_of_near (near : NearShape) : RamseyCycle 12 45 :=
  twelve_of_geometry fun _ _ => ⟨geometry_of_near near _ (by decide) (by decide),
    geometry_of_near near _ (by decide) (by decide),
    geometry_of_near near _ (by decide) (by decide)⟩
end Erdos556.Levels
end

-- LevelsClosure
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {C S : Finset V} {n : Nat}
def Loose (C S : Finset V) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    ∀ i, G.Adj (f i) (f (next i)) ∨ (f i ∈ C ∧ f (next i) ∈ C)
def allowed (T : Finset (V × V)) (x y : V) :=
  G.Adj x y ∨ (x,y) ∈ T ∨ (y,x) ∈ T
omit [DecidableEq V] in
theorem allows_symm {T : Finset (V × V)} {x y : V} (h : allowed G T x y) :
    allowed G T y x := h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
private def flipAt (i : Fin n) (k : Fin n) : Fin n :=
  ⟨if k.val ≤ i.val then k.val else i.val + n - k.val, by split <;> omega⟩
private theorem flipInj (i : Fin n) : Function.Injective (flipAt i) := by
  intro k j e
  have h := congrArg Fin.val e
  simp only [flipAt] at h
  apply Fin.ext
  split_ifs at h <;> omega
private theorem next_inj : Function.Injective (@next n) := by
  intro i j eq
  have e := congrArg Fin.val eq
  apply Fin.ext
  by_cases a : i.val+1 < n
  · rw [next_val_of_lt a] at e
    by_cases b : j.val+1 < n
    · rw [next_val_of_lt b] at e; omega
    · rw [next_val_of_last (by omega)] at e; omega
  · rw [next_val_of_last (by omega)] at e
    by_cases b : j.val+1 < n
    · rw [next_val_of_lt b] at e; omega
    · omega
omit [DecidableEq V] in
private theorem flipCycle (T : Finset (V × V)) (v : Fin n → V)
    (a b i : Fin n) (ha : a.val = 0) (hb : b.val+1 = n)
    (hi : i.val+1 < n)
    (p : ∀ j, j.val+1 < n → allowed G T (v j) (v (next j)))
    (ib : G.Adj (v i) (v b)) (ai : G.Adj (v a) (v (next i))) :
    ∀ j, allowed G T (v (flipAt i j)) (v (flipAt i (next j))) := by
  intro j
  by_cases hj : j.val+1 < n
  · have nj := next_val_of_lt hj
    rcases lt_trichotomy j.val i.val with h|h|h
    · rw [show flipAt i j = j by apply Fin.ext; simp only [flipAt]; split <;> omega,
          show flipAt i (next j) = next j by apply Fin.ext; simp only [flipAt]; split <;> omega]
      exact p _ hj
    · have e := Fin.ext h
      rw [show flipAt i j = i by apply Fin.ext; simp only [flipAt]; split <;> omega,
          show flipAt i (next j) = b by apply Fin.ext; simp only [flipAt]; split <;> omega]
      exact Or.inl ib
    · have h' : (flipAt i (next j)).val + 1 < n := by
        simp only [flipAt]; split <;> omega
      have eq : flipAt i j = next (flipAt i (next j)) := by
        apply Fin.ext
        rw [next_val_of_lt h']
        simp only [flipAt]; split_ifs <;> omega
      rw [eq]
      exact allows_symm G (p _ h')
  · have nj := next_val_of_last (show j.val+1=n by omega)
    rw [show flipAt i j = next i by
          apply Fin.ext; rw [next_val_of_lt hi]; simp only [flipAt]; split <;> omega,
        show flipAt i (next j) = a by apply Fin.ext; simp only [flipAt]; split <;> omega]
    exact Or.inl ai.symm
variable [DecidableRel G.Adj]
private theorem count_indices (x : V) (f : Fin n → V) (inj : Function.Injective f)
    (mem : ∀ i, f i ∈ S) (size : #S = n) :
    #(univ.filter fun i => G.Adj x (f i)) = d G S x := by
  have sub : univ.image f ⊆ S := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem i
  have eq : S = univ.image f := (eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,size])).symm
  unfold d N
  rw [eq,filter_image,card_image_of_injective _ inj]
def Ore (C S : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ G.Adj x y →
    #S ≤ d G C x + d G C y ∨
      (∃ z ∈ S, z ∉ C ∧ (∀ w ∈ C, ¬ G.Adj z w) ∧ #S ≤ d G C x + d G C y + 2)
private theorem count_core (x : V) (f : Fin n → V) (inj : Function.Injective f)
    (mem : ∀ i, f i ∈ S) (size : #S = n) (sub : C ⊆ S) :
    #(univ.filter fun i => f i ∈ C ∧ G.Adj x (f i)) = d G C x := by
  have subf : univ.image f ⊆ S := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem i
  have eq : S = univ.image f := (eq_of_subset_of_card_le subf (by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,size])).symm
  have eq' : N G C x = S.filter (fun u => u ∈ C ∧ G.Adj x u) := by
    ext u
    simp only [N,mem_filter]
    exact ⟨fun h => ⟨sub h.1,h⟩,fun h => h.2⟩
  unfold d
  rw [eq',eq,filter_image,card_image_of_injective _ inj]
private theorem pivot (v : Fin n → V) (vi : Function.Injective v)
    (vm : ∀ i, v i ∈ S) (size : #S = n) (sub : C ⊆ S)
    (ore : Ore G C S) (hn : 2 ≤ n) (a b : Fin n)
    (ha : a.val = 0) (hb : b.val+1 = n)
    (va : v a ∈ C) (vb : v b ∈ C) (no : ¬ G.Adj (v b) (v a))
    (step : ∀ j, G.Adj (v j) (v (next j)) ∨ (v j ∈ C ∧ v (next j) ∈ C)) :
    ∃ i : Fin n, i.val+1 < n ∧ G.Adj (v i) (v b) ∧ G.Adj (v a) (v (next i)) := by
  let A := univ.filter fun i => v i ∈ C ∧ G.Adj (v b) (v i)
  let B := univ.filter fun i => v (next i) ∈ C ∧ G.Adj (v a) (v (next i))
  have cntA : #A = d G C (v b) := count_core G _ v vi vm size sub
  have cntB : #B = d G C (v a) :=
    count_core G _ (v ∘ next) (vi.comp next_inj) (fun _ => vm _) size sub
  have endpt : next b = a := Fin.ext ((next_val_of_last hb).trans ha.symm)
  have bn : b ∉ A ∪ B := by simp [A,B,endpt]
  by_cases some : (A ∩ B).Nonempty
  · obtain ⟨i,hi⟩ := some
    obtain ⟨ai,bi⟩ := mem_inter.mp hi
    have ib : i ≠ b := fun h => bn (h ▸ mem_union_left B ai)
    exact ⟨i,by omega,(mem_filter.mp ai).2.2.symm,(mem_filter.mp bi).2.2⟩
  have eq := card_union_add_card_inter A B
  rw [not_nonempty_iff_eq_empty.mp some,card_empty,cntA,cntB] at eq
  have bsize := card_le_univ (insert b (A ∪ B))
  rw [card_insert_of_notMem bn,Fintype.card_fin] at bsize
  have ne : v b ≠ v a := fun h => (show b ≠ a by omega) (vi h)
  rcases ore _ vb _ va ne no with bound|⟨z,zs,zc,isol,bound⟩
  · omega
  have f : univ.image v = S := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ vi,card_univ,
      Fintype.card_fin,size])
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact vm _
  rw [← f] at zs
  obtain ⟨k,_,rfl⟩ := mem_image.mp zs
  have nk : v (next k) ∉ C := by
    intro h
    rcases step k with t|t
    · exact isol _ h t
    · exact zc t.1
  have bij := (Fintype.bijective_iff_injective_and_card (@next n)).mpr ⟨next_inj,rfl⟩
  obtain ⟨j,hj⟩ := bij.2 k
  have nj : v j ∉ C := by
    intro h
    have q := step j
    rw [hj] at q
    rcases q with t|t
    · exact isol _ h t.symm
    · exact zc t.2
  have kn : k ∉ insert b (A ∪ B) := by
    have kb : k ≠ b := by intro h; rw [h] at zc; contradiction
    simp [kb,A,B,zc,nk]
  have jn : j ∉ insert k (insert b (A ∪ B)) := by
    have jb : j ≠ b := by intro h; rw [h] at nj; contradiction
    have jk : j ≠ k := by intro h; subst k; exact next_ne_self hn j h.symm
    simp [jb,jk,A,B,nj,hj,zc]
  have csize := card_le_univ (insert j (insert k (insert b (A ∪ B))))
  rw [card_insert_of_notMem jn,card_insert_of_notMem kn,card_insert_of_notMem bn,
    Fintype.card_fin] at csize
  omega
theorem close_loose (size : #S = n) (sub : C ⊆ S) (ore : Ore G C S) (hn : 3 ≤ n)
    (seed : Loose G C S n) : Occurs G S n := by
  have : NeZero n := ⟨by omega⟩
  suffices ∀ T ⊆ C ×ˢ C, ∀ f : Fin n → V, Function.Injective f →
      (∀ i, f i ∈ S) → (∀ i, allowed G T (f i) (f (next i))) → Occurs G S n by
    obtain ⟨f,inj,mem,adj⟩ := seed
    exact this _ (Subset.refl _) f inj mem fun i =>
      (adj i).imp_right fun e => Or.inl (mem_product.mpr e)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ct f fi fm adj
    by_cases trueCycle : ∀ i, G.Adj (f i) (f (next i))
    · exact ⟨f,fi,fm,trueCycle⟩
    obtain ⟨k,hk⟩ := not_forall.mp trueCycle
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨n-1,by omega⟩
    have ha : a.val = 0 := rfl
    have hb : b.val+1 = n := by simp [b]; omega
    let v := fun i : Fin n => f (next k + i)
    have vi : Function.Injective v := fun _ _ e => add_left_cancel (fi e)
    have vm : ∀ i, v i ∈ S := fun i => fm _
    have vx : v b = f k := by
      have q : next k + b = k := by
        rw [next_eq_add_one (by omega),add_assoc]
        have e : (1:Fin n)+b = 0 := by
          apply Fin.ext
          rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega)]
          rw [show 1+b.val=n by omega,Nat.mod_self,Fin.val_zero]
        rw [e,add_zero]
      exact congrArg f q
    have vy : v a = f (next k) := by
      have e : a = 0 := Fin.ext ha
      simp [v,e]
    have vn : ¬ G.Adj (v b) (v a) := by rwa [vx,vy]
    have va : ∀ i, allowed G T (v i) (v (next i)) := by
      intro i
      have h := adj (next k + i)
      rw [next_eq_add_one (by omega) (next k + i),add_assoc,
        ← next_eq_add_one (by omega)] at h
      exact h
    have step (i : Fin n) : G.Adj (v i) (v (next i)) ∨
        (v i ∈ C ∧ v (next i) ∈ C) := by
      rcases va i with h|h|h
      · exact .inl h
      · exact .inr (mem_product.mp (ct h))
      · exact .inr (mem_product.mp (ct h)).symm
    have last : next b = a := Fin.ext ((next_val_of_last hb).trans ha.symm)
    have h := step b
    rw [last] at h
    obtain ⟨vb,vc⟩ := h.resolve_left vn
    obtain ⟨i,hi,ib,ai⟩ := pivot G v vi vm size sub ore (by omega) a b ha hb vc vb vn step
    let R := T.filter fun e => ¬ (e = (v b,v a) ∨ e = (v a,v b))
    have rs : R ⊆ T := filter_subset ..
    have proper : R ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨rs,?_⟩
      intro e
      have h := va b
      rw [last] at h
      rcases h.resolve_left vn with h|h
      · rw [← e] at h
        exact (mem_filter.mp h).2 (Or.inl rfl)
      · rw [← e] at h
        exact (mem_filter.mp h).2 (Or.inr rfl)
    have path (j : Fin n) (hj : j.val+1 < n) : allowed G R (v j) (v (next j)) := by
      have jb : v j ≠ v b := fun e => (show j ≠ b by omega) (vi e)
      have jn : v (next j) = v b → v j ≠ v a := by
        intro e e2
        have e1 := congrArg Fin.val (vi e)
        have e3 := congrArg Fin.val (vi e2)
        rw [next_val_of_lt hj] at e1; omega
      rcases va j with h|h|h
      · exact .inl h
      · refine .inr (.inl (mem_filter.mpr ⟨h,?_⟩))
        simp only [Prod.mk.injEq]
        grind
      · refine .inr (.inr (mem_filter.mpr ⟨h,?_⟩))
        simp only [Prod.mk.injEq]
        grind
    exact ih _ proper (rs.trans ct) (v ∘ flipAt i) (vi.comp (flipInj i))
      (fun _ => vm _) (flipCycle G R v a b i ha hb hi path ib ai)
theorem pairs_succ (m : Nat) : pairs (m+1) = pairs m + m := by
  unfold pairs
  rw [← Nat.choose_two_right,← Nat.choose_two_right,Nat.choose_succ_succ,Nat.choose_one_right]
  change m + m.choose 2 = m.choose 2 + m; omega
theorem edge_remove {x : V} (hx : x ∈ C) :
    edges G C ≤ edges G (C.erase x) + d G C x := by
  have h := split_edges G (singleton_subset_iff.mpr hx)
  have e := bound_edges G {x}
  have z : edges G {x} = 0 := Nat.eq_zero_of_le_zero (by simpa [pairs] using e)
  rw [z,sum_singleton,sdiff_singleton_eq_erase] at h
  have hi : d G (C.erase x) x ≤ d G C x :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  omega
theorem core_sum {l : Nat} (hl : 6 ≤ l) (hC : #C = l)
    (dense : pairs l - (l-4) < edges G C)
    (x : V) (hx : x ∈ C) (y : V) (hy : y ∈ C) (xy : x ≠ y) :
    l+2 ≤ d G C x + d G C y := by
  have h1 := edge_remove G hx
  have hy' : y ∈ C.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  have h2 := edge_remove G hy'
  have hi : d G (C.erase x) y ≤ d G C y :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  have b := bound_edges G ((C.erase x).erase y)
  rw [card_erase_of_mem hy',card_erase_of_mem hx,hC] at b
  have pe : pairs l = pairs (l-1-1) + (l-1-1) + (l-1) := by
    rw [← pairs_succ,show l-1-1+1=l-1 by omega,← pairs_succ,show l-1+1=l by omega]
  omega
theorem close_two {l : Nat} (hl : 6 ≤ l) (hC : #C = l)
    (dense : pairs l - (l-4) < edges G C)
    (sub : C ⊆ S) {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    (seed : Loose G C (insert x (insert y C)) (l+2)) : Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  have size : #(insert x (insert y C)) = l+2 := by
    rw [card_insert_of_notMem (by simp [xy,xn]),card_insert_of_notMem yn,hC]
  have ore : Ore G C (insert x (insert y C)) := by
    intro r hr s hs ne _
    rw [size]; exact Or.inl (core_sum G hl hC dense r hr s hs ne)
  obtain ⟨f,fi,fm,fa⟩ := close_loose G size
    (Subset.trans (subset_insert ..) (subset_insert ..)) ore (by omega) seed
  exact ⟨f,fi,fun i => (insert_subset xs (insert_subset ys sub)) (fm i),fa⟩
def joins (C : Finset V) (x y : V) := G.Adj x y ∨ (x ∈ C ∧ y ∈ C)
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem order_list (L : List V) (nd : L.Nodup) (pos : L ≠ [])
    (mem : ∀ x ∈ L, x ∈ S) (path : L.IsChain (joins G C))
    (first : L.head pos ∈ C) (last : L.getLast pos ∈ C) :
    Loose G C S L.length := by
  refine ⟨L.get,List.nodup_iff_injective_get.mp nd,
    fun i => mem _ (List.get_mem L i),?_⟩
  intro i
  change joins G C (L.get i) (L.get (next i))
  by_cases e : i.val+1 < L.length
  · have h : next i = ⟨i.val+1,e⟩ := Fin.ext (next_val_of_lt e)
    rw [h]
    exact path.getElem _ e
  · have ni := next_val_of_last (show i.val+1 = L.length by omega)
    have ein : L.get i = L.getLast pos := by
      rw [List.getLast_eq_getElem, List.get_eq_getElem]
      congr 1;omega
    have enz : L.get (next i) = L.head pos := by
      rw [List.head_eq_getElem,List.get_eq_getElem]
      congr 1
    rw [ein,enz]
    exact Or.inr ⟨last,first⟩
omit [DecidableRel G.Adj] in
theorem loose_of_prefix (L : List V) (nd : L.Nodup) (pos : L ≠ [])
    (path : L.IsChain (joins G C)) (first : L.head pos ∈ C) (last : L.getLast pos ∈ C)
    (support : C ∪ L.toFinset = S) (sz : #S = n) : Loose G C S n := by
  let T := (C \ L.toFinset).toList
  have tm : ∀ x ∈ T, x ∈ C := fun x hx => (mem_sdiff.mp (mem_toList.mp hx)).1
  have all : (L ++ T).toFinset = S := by
    rw [List.toFinset_append,show T.toFinset=C \ L.toFinset from toList_toFinset _,← support]
    ext x
    simp
    grind
  have no : (L ++ T).Nodup := List.nodup_append.mpr ⟨nd,nodup_toList _,by
    intro x hx y hy eq
    subst y
    exact (mem_sdiff.mp (mem_toList.mp hy)).2 (List.mem_toFinset.mpr hx)⟩
  have non : L ++ T ≠ [] := by simp [pos]
  have len : (L ++ T).length = n := by rwa [← List.toFinset_card_of_nodup no,all]
  rw [← len]
  refine order_list G _ no non (fun x hx => all ▸ List.mem_toFinset.mpr hx) ?_ ?_ ?_
  · refine path.append ?_ ?_
    · exact List.isChain_iff_getElem.mpr fun i _ =>
        Or.inr ⟨tm _ (List.getElem_mem _),tm _ (List.getElem_mem _)⟩
    · intro x hx y hy
      have ex : x = L.getLast pos := by symm;simpa [List.getLast?_eq_getLast_of_ne_nil pos] using hx
      exact Or.inr ⟨ex.symm ▸ last,tm _ (List.mem_of_mem_head? hy)⟩
  · rw [List.head_append_of_ne_nil pos];exact first
  · by_cases he : T = []
    · simpa [he] using last
    · rw [List.getLast_append_of_ne_nil _ he]; exact tm _ (List.getLast_mem he)
end Erdos556.Levels
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {C S : Finset V} {l : Nat}
theorem heavy_limit (hl : 6 ≤ l) (hC : #C = l) (dense : pairs l - (l-4) < edges G C)
    (sub : C ⊆ S) (avoid : ¬ Occurs G S (l+2))
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    (dx : 1 < d G C x) (dy : 1 < d G C y) : d G C x = 2 := by
  by_contra ne
  have hn : x ∉ C := (mem_sdiff.mp hx).2
  have yn : y ∉ C := (mem_sdiff.mp hy).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(N G C y) from Nat.lt_trans (by decide) dy)
  obtain ⟨b,hb,ba⟩ := exists_mem_ne (s:=N G C y) dy a
  obtain ⟨c,hc,cn⟩ := exists_mem_notMem_of_card_lt_card
    (show (#{b,a} : Nat) < #(N G C x) from (card_pair ba).trans_lt (by change 2 < d G C x;omega))
  obtain ⟨d',hd,dc⟩ := exists_mem_ne (s:=N G C x) dx c
  obtain ⟨ca,ya⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  obtain ⟨cc,xc⟩ := mem_filter.mp hc
  obtain ⟨cd,xd⟩ := mem_filter.mp hd
  simp at cn
  apply avoid
  apply close_two G hl hC dense sub hx hy xy
  have sz : #(insert x (insert y C)) = l+2 := by
    rw [card_insert_of_notMem (by simp [xy,hn]),card_insert_of_notMem yn,hC]
  by_cases eq : d' = a
  · subst d'
    refine loose_of_prefix G [c,x,a,y,b] (by simp;grind) (by simp) ?_ cc cb ?_ sz
    · simp [joins,xc.symm,xd,ya.symm,yb]
    · ext u; simp; grind
  by_cases eq' : d' = b
  · subst d'
    refine loose_of_prefix G [c,x,b,y,a] (by simp;grind) (by simp) ?_ cc ca ?_ sz
    · simp [joins,xc.symm,xd,yb.symm,ya]
    · ext u; simp; grind
  refine loose_of_prefix G [c,x,d',a,y,b] (by simp;grind) (by simp) ?_ cc cb ?_ sz
  · simp [joins,xc.symm,xd,cd,ca,ya.symm,yb]
  · ext u; simp; grind
theorem heavy_zero (hl : 6 ≤ l) (hC : #C = l) (dense : pairs l - (l-4) < edges G C)
    (sub : C ⊆ S) (avoid : ¬ Occurs G S (l+2))
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C)
    (dx : 1 < d G C x) (adj : G.Adj x y) : d G C y = 0 := by
  by_contra ne
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero ne : 0 < #(N G C y))
  obtain ⟨a,ha,ab⟩ := exists_mem_ne (s:=N G C x) dx b
  obtain ⟨ca,xa⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  have hn : x ∉ C := (mem_sdiff.mp hx).2
  have yn : y ∉ C := (mem_sdiff.mp hy).2
  have xy := adj.ne
  apply avoid
  apply close_two G hl hC dense sub hx hy xy
  have sz : #(insert x (insert y C)) = l+2 := by
    rw [card_insert_of_notMem (by simp [xy,hn]),card_insert_of_notMem yn,hC]
  refine loose_of_prefix G [a,x,y,b] (by simp;grind) (by simp) ?_ ca cb ?_ sz
  · simp [joins,xa.symm,adj,yb]
  · ext u; simp; grind
theorem heavy_sep (hl : 6 ≤ l) (hC : #C = l) (dense : pairs l - (l-4) < edges G C)
    (sub : C ⊆ S) (avoid : ¬ Occurs G S (l+2))
    {x y z : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (dx : 1 < d G C x) (dy : 1 < d G C y)
    (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(N G C y) from Nat.lt_trans (by decide) dy)
  obtain ⟨a,ha,ab⟩ := exists_mem_ne (s:=N G C x) dx b
  obtain ⟨ca,xa⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  obtain ⟨w,hw,wn⟩ := exists_mem_notMem_of_card_lt_card
    (show (#{a,b} : Nat) < #C from (card_pair ab).trans_lt (by omega))
  simp at wn
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  obtain ⟨zs,zn⟩ := mem_sdiff.mp hz
  have nx := xz.ne
  have ny := yz.ne
  let D := C.erase w
  let T := insert x (insert y (insert z D))
  have ds : D ⊆ C := erase_subset ..
  have as : a ∈ D := mem_erase.mpr ⟨Ne.symm wn.1,ca⟩
  have bs : b ∈ D := mem_erase.mpr ⟨Ne.symm wn.2,cb⟩
  have xD : x ∉ D := fun h => xn (ds h)
  have yD : y ∉ D := fun h => yn (ds h)
  have zD : z ∉ D := fun h => zn (ds h)
  have ts : T ⊆ S := insert_subset xs (insert_subset ys (insert_subset zs (ds.trans sub)))
  have sz : #T = l+2 := by
    unfold T
    rw [card_insert_of_notMem (by simp [xy,nx,xD]),card_insert_of_notMem (by simp [ny,yD]),
      card_insert_of_notMem zD,show #D = #C-1 from card_erase_of_mem hw,hC]
    omega
  let J : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ (u = z → v ∉ C) ∧ (v = z → u ∉ C)
    symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
    loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  let : DecidableRel J.Adj := fun u v => inferInstanceAs
    (Decidable (G.Adj u v ∧ (u = z → v ∉ C) ∧ (v = z → u ∉ C)))
  have lower (u : V) (hu : u ∈ D) : d G C u ≤ d J D u + 1 := by
    have ss : N G C u ⊆ insert w (N J D u) := by
      intro v hv
      obtain ⟨cv,uv⟩ := mem_filter.mp hv
      by_cases eq : v = w
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨eq,cv⟩,uv,
        fun h => False.elim (zD (h ▸ hu)),fun h => False.elim (zn (h ▸ cv))⟩))
    exact (card_le_card ss).trans (card_insert_le ..)
  have ore : Ore J D T := by
    intro u hu v hv ne _
    refine Or.inr ⟨z,by simp [T],zD,fun s hs e => e.2.1 rfl (ds hs),?_⟩
    have core := core_sum G hl hC dense u (ds hu) v (ds hv) ne
    have t1 := lower u hu
    have t2 := lower v hv
    omega
  have seed : Loose J D T (l+2) := by
    have t1 : J.Adj a x := ⟨xa.symm,fun _ => xn,fun h => False.elim (nx h)⟩
    have t2 : J.Adj x z := ⟨xz,fun h => False.elim (nx h),fun _ => xn⟩
    have t3 : J.Adj z y := ⟨yz.symm,fun _ => yn,fun h => False.elim (ny h)⟩
    have t4 : J.Adj y b := ⟨yb,fun h => False.elim (ny h),fun _ => yn⟩
    refine loose_of_prefix J [a,x,z,y,b] (by simp;grind) (by simp) ?_ as bs ?_ sz
    · simp [joins,t1,t2,t3,t4]
    · ext u; simp [T];grind
  have dt : D ⊆ T := by intro u hu; simp [T,hu]
  obtain ⟨v,vi,vm,va⟩ := close_loose J sz dt ore (by omega) seed
  exact avoid ⟨v,vi,fun i => ts (vm i),fun i => (va i).1⟩
theorem near_shape : NearShape := by
  intro W inst H instH T D k hk sub hd avoid dense
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy xy
    obtain ⟨hx,dx⟩ := mem_filter.mp hx
    obtain ⟨hy,dy⟩ := mem_filter.mp hy
    exact heavy_limit H hk hd dense sub avoid hx hy xy dx dy
  · intro x hx y hy adj
    obtain ⟨hx,dx⟩ := mem_filter.mp hx
    exact heavy_zero H hk hd dense sub avoid hx hy dx adj
  · intro x hx y hy xy z hz xz yz
    obtain ⟨hx,dx⟩ := mem_filter.mp hx
    obtain ⟨hy,dy⟩ := mem_filter.mp hy
    exact heavy_sep H hk hd dense sub avoid hx hy hz xy dx dy xz yz
theorem ramsey_ten : RamseyCycle 10 37 := ten_of_near near_shape
theorem ramsey_twelve : RamseyCycle 12 45 := twelve_of_near near_shape
end Erdos556.Levels
end

-- OddPaths
section
namespace Erdos556.OddPaths
open SimpleGraph Finset Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {D : Finset V} {x y : V} {q : Nat}
theorem circular (hn : 2 ≤ #D) (hd : ∀ u ∈ D, #D ≤ 2 * d G D u) :
    Occurs G D #D := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #D by omega)
  have loose : Loose G D D #D := by
    refine loose_of_prefix G [u] (by simp) (by simp) (by simp) hu hu ?_ rfl
    ext z; simp; grind
  by_cases long : 3 ≤ #D
  · refine close_loose G rfl (Subset.refl _) ?_ long loose
    intro a ha b hb _ _
    have h := hd a ha
    have h' := hd b hb
    exact Or.inl (by omega)
  obtain ⟨f,fi,fm,_⟩ := loose
  refine ⟨f,fi,fm,?_⟩
  intro i
  have h := hd (f i) (fm i)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(N G D (f i)) by change 0 < d G D (f i); omega)
  obtain ⟨vm,av⟩ := mem_filter.mp hv
  have ne : f i ≠ f (next i) := fun e => next_ne_self hn i (fi e).symm
  have eq : D = {f i,f (next i)} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (fm i) (singleton_subset_iff.mpr (fm _))) ?_
    rw [card_pair ne]
    omega
  rw [eq] at vm
  have := (mem_insert.mp vm).resolve_left av.ne.symm
  rw [← mem_singleton.mp this]
  exact av
omit [DecidableEq V] in
theorem hit [NeZero q] (hc : #D = q)
    {f : Fin q → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ D)
    (high : q < d G D x + d G D y) (r : Nat) :
    ∃ i, G.Adj x (f i) ∧ G.Adj y (f (i + Fin.ofNat q r)) := by
  by_contra no
  have h : (∑ i : Fin q, ((if G.Adj x (f (i + Fin.ofNat q 0)) then 1 else 0) +
      (if G.Adj y (f (i + Fin.ofNat q r)) then 1 else 0))) ≤ ∑ _ : Fin q, 1 := by
    refine sum_le_sum fun i _ => ?_
    have nn : ¬(G.Adj x (f i) ∧ G.Adj y (f (i + Fin.ofNat q r))) := fun e => no ⟨i,e⟩
    simp only [Fin.ofNat_zero,add_zero]
    split_ifs <;> first | decide | exact False.elim (nn (by constructor <;> assumption))
  rw [sum_add_distrib,← EvenCore.row G hc fi fm x 0,← EvenCore.row G hc fi fm y r] at h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  omega
theorem drop_degree (x : V) (z : V) :
    d G D x ≤ d G (D.erase z) x + 1 := by
  have sub : N G D x ⊆ insert z (N G (D.erase z) x) := by
    intro w hw
    obtain ⟨wd,xw⟩ := mem_filter.mp hw
    by_cases e : w = z
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨e,wd⟩,xw⟩))
  exact (card_le_card sub).trans (card_insert_le ..)
theorem own_drop (x : V) : d G (D.erase x) x = d G D x := by
  unfold d
  congr 1
  ext w
  simp only [N,mem_filter,mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
theorem williamson (δ : ∀ u ∈ D, #D + 2 ≤ 2 * d G D u) (hx : x ∈ D) (hy : y ∈ D)
    (ne : x ≠ y) (lo : 3 ≤ q) (hi : q ≤ #D) :
    ∃ f : Fin q → V, Function.Injective f ∧ (∀ i, f i ∈ D) ∧
      f ⟨0,by omega⟩ = x ∧ f ⟨q-1,by omega⟩ = y ∧
      ∀ i j : Fin q, i.val + 1 = j.val → G.Adj (f i) (f j) := by
  let C := (D.erase x).erase y
  have cx : x ∉ C := by simp [C]
  have cy : y ∉ C := by simp [C]
  have cd : C ⊆ D := (erase_subset ..).trans (erase_subset ..)
  have sy : y ∈ D.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  have cs : #C + 2 = #D := by
    unfold C;rw [card_erase_of_mem sy,card_erase_of_mem hx];omega
  have low : 2 ≤ #C := by
    have h := δ x hx
    have u : d G D x ≤ #(D.erase x) := by rw [← own_drop G x]; exact card_le_card (filter_subset ..)
    rw [card_erase_of_mem hx] at u
    omega
  have hd : ∀ u ∈ C, #C ≤ 2 * d G C u := by
    intro u hu
    have a := δ u (cd hu)
    have b := drop_degree G (D:=D) u x
    have e := drop_degree G (D:=D.erase x) u y
    unfold C at cs ⊢; omega
  have many : #C < d G C x + d G C y := by
    have a := δ x hx
    have b := δ y hy
    have e := drop_degree G (D:=D.erase x) x y
    rw [own_drop G x] at e
    have f := drop_degree G (D:=D) y x
    unfold C at cs ⊢; rw [own_drop G y]
    omega
  have : NeZero #C := ⟨by omega⟩
  obtain ⟨v,vi,vm,va⟩ := circular G low hd
  obtain ⟨i,ix,iy⟩ := hit G rfl vi vm many (q-3)
  let r := fun j : Nat => v (i + Fin.ofNat #C j)
  let w := fun j : Nat => if j = 0 then x else if j = q-1 then y else r (j-1)
  have outx (j) : r j ≠ x := fun h => cx (h ▸ (show r j ∈ C from vm _))
  have outy (j) : r j ≠ y := fun h => cy (h ▸ (show r j ∈ C from vm _))
  refine ⟨fun j => w j.val,?_,?_,by simp [w],by simp [w,show q-1≠0 by omega],?_⟩
  · intro j k e
    change w j.val = w k.val at e
    apply Fin.ext
    unfold w at e
    split_ifs at e
    · omega
    · exact False.elim (ne e)
    · exact False.elim (outx _ e.symm)
    · exact False.elim (ne e.symm)
    · omega
    · exact False.elim (outy _ e.symm)
    · exact False.elim (outx _ e)
    · exact False.elim (outy _ e)
    have h := congrArg Fin.val (add_left_cancel (vi e))
    change (j.val-1)%#C = (k.val-1)%#C at h
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro j
    change w j.val ∈ D
    unfold w
    split_ifs <;> first | exact hx | exact hy | exact cd (vm _)
  · intro j k e
    change G.Adj (w j.val) (w k.val)
    by_cases h : j.val = 0
    · have k1 : k.val = 1 := by omega
      simpa [w,r,h,k1,show 1 ≠ q-1 by omega] using ix
    by_cases h' : k.val = q-1
    · have hj : j.val-1 = q-3 := by omega
      simpa [w,r,h,show j.val ≠ q-1 by omega,show k.val ≠ 0 by omega,h',hj,
        show q-1 ≠ 0 by omega] using iy.symm
    have a := va (i + Fin.ofNat #C (j.val-1))
    rw [next_eq_add_one low,add_assoc,← EvenCore.ofSucc low,show j.val-1+1=k.val-1 by omega] at a
    simpa [w,r,h,h',show j.val ≠ q-1 by omega,show k.val ≠ 0 by omega] using a
end Erdos556.OddPaths
end

-- NineBlocks
section
namespace Erdos556.Nine.Blocks
open Core Repair Detour OddPaths
variable {c : Coloring 33} {g : Color} {S T : Group} {x : Vertex 33}
theorem lowDegree (avoid : ¬ HasMonoCycle c 9) (g : Color) (big : 9 ≤ S.card) :
    ∃ x ∈ S, 2*Six.d (c.colourGraph g) S x ≤ S.card := by
  let G := c.colourGraph g
  by_contra! high
  change ∀ x ∈ S, S.card < 2*Six.d G S x at high
  obtain ⟨x,m⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let D := S.erase x
  have len : D.card+1 = S.card := Finset.card_erase_add_one m
  have low : 2 ≤ D.card := by omega
  have hd : ∀ z ∈ D, D.card ≤ 2*Six.d G D z := by
    intro z mz
    have h := high z (Finset.mem_of_mem_erase mz)
    have k : Six.d G S z ≤ Six.d G D z + 1 := drop_degree G z x
    omega
  have dx : Six.d G D x = Six.d G S x := own_drop G x
  have many : D.card < Six.d G D x + Six.d G D x := by have := high _ m; omega
  have : NeZero D.card := ⟨by omega⟩
  obtain ⟨v,vi,vm,va⟩ := circular G low hd
  obtain ⟨i,u,w⟩ := hit G rfl vi vm many 7
  let r := fun j => v (i + Fin.ofNat D.card j)
  let p := fun j : Fin 9 => if j.val = 0 then x else r (j.val-1)
  have out (j : Nat) : r j ≠ x := (Finset.mem_erase.mp (vm _)).1
  apply avoid
  refine ⟨p,g,?_,?_⟩
  · intro j k eq
    apply Fin.ext
    unfold p at eq
    split_ifs at eq
    · omega
    · exact False.elim (out _ eq.symm)
    · exact False.elim (out _ eq)
    have h := congrArg Fin.val (add_left_cancel (vi eq))
    change (j.val-1)%D.card = (k.val-1)%D.card at h
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro j
    by_cases l : j.val = 0
    · have zero : j = 0 := Fin.ext l
      subst j
      rw [show next (0 : Fin 9) = 1 by decide]
      simpa [p,r] using u.2
    by_cases t : j.val = 8
    · have end' : j = 8 := Fin.ext t
      subst j
      rw [show next (8 : Fin 9) = 0 by decide]
      exact (c.symmetric _ _).trans w.2
    have eq := next_val_of_lt (i := j) (by omega)
    have a := va (i + Fin.ofNat D.card (j.val-1))
    rw [next_eq_add_one low,add_assoc,← EvenCore.ofSucc low,Nat.sub_add_cancel (by omega)] at a
    simp only [p,l,if_false,eq,Nat.add_one_ne_zero,Nat.add_sub_cancel]
    exact a.2
theorem joined (S T : Group) : join (restrict S) (restrict T) = restrict (S ∪ T) := by
  funext i
  by_cases a : i ∈ S <;> simp [join,restrict,a]
theorem apart (sep : Disjoint S T) : Apart (restrict S) (restrict T) := fun _ h =>
  decide_eq_false (Finset.disjoint_left.mp sep (of_decide_eq_true h))
theorem oneMask (x : Vertex 33) : restrict {x} = one x := by
  funext i
  simp [restrict,one]
theorem insertEdges (c : Coloring 33) (g : Color) (out : x ∉ S) :
    e c g (restrict (insert x S)) = e c g (restrict S) + Six.d (c.colourGraph g) S x := by
  have zero : e c g (one x) = 0 := by
    apply freeEdges
    rw [verts_one]
    intro i m j n ne
    exact False.elim (ne ((List.mem_singleton.mp m).trans (List.mem_singleton.mp n).symm))
  have eq : S ∪ {x} = insert x S := by ext z; simp
  have un := joined S {x}
  rw [oneMask,eq] at un
  have nx : restrict S x = false := decide_eq_false out
  rw [←un,e_join _ _ (addOne nx),zero,Nat.add_zero,cutOne _ _ nx]
  congr 1
  rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
    ((distinctVerts _).filter _),List.toFinset_filter,vertsRestrict]
  unfold Six.d Six.N
  congr 1
  ext j
  simp only [Finset.mem_filter,decide_eq_true_eq]
  exact ⟨fun m => ⟨m.1,fun t => out (t.symm ▸ m.1),m.2⟩,fun m => ⟨m.1,m.2.2⟩⟩
theorem smallCap (avoid : ¬ HasMonoCycle c 9) (g : Color) (S : Group) :
    4 * e c g (restrict S) ≤ S.card * S.card + 48 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases big : 9 ≤ S.card
    · obtain ⟨x,hx,d⟩ := lowDegree avoid g big
      have cap := ih _ (Finset.erase_ssubset hx)
      have eq := Finset.card_erase_add_one hx
      have k := insertEdges c g (Finset.notMem_erase x S)
      rw [Finset.insert_erase hx,own_drop] at k
      have maxsize : S.card ≤ 33 := by simpa using Finset.card_le_univ S
      have ar : ∀ n : Fin 33, (n.val*n.val+48)/4 + (n.val+1)/2 ≤
          ((n.val+1)*(n.val+1)+48)/4 := by decide +kernel
      have f := ar ⟨(S.erase x).card,by omega⟩
      rw [←eq] at d ⊢
      simp only at f
      omega
    · have cap := completeCap c g (restrict S)
      rw [sizeRestrict] at cap
      have low : ∀ n : Fin 9, n.val*n.val ≤ 2*n.val+48 := by decide +kernel
      have t : S.card*S.card ≤ 2*S.card+48 := low ⟨S.card,by omega⟩
      omega
def excess (r : Nat) : Nat :=
  if r ≤ 7 then 0 else ((r+1)*(r+1)+48)/4 - 4*r
private theorem tables :
    (∀ m n : Fin 17, m.val+n.val ≤ 16 →
      excess m + excess n ≤ excess (m.val+n.val)) ∧
    (∀ n : Fin 17, 4*n.val ≤ ((n.val+1)*(n.val+1)+48)/4) ∧
    (∀ n : Fin 8, (n.val+1)*(n.val+1) ≤ 8*n.val+(n.val+1)) ∧
    (∀ s : Fin 24, 17 ≤ s.val →
      (s.val*s.val)/4 + 4*(33-s.val) + excess (33-s.val) ≤ 174) := by
  decide +kernel
theorem combine {m n : Nat} (le : m+n ≤ 16) :
    excess m + excess n ≤ excess (m+n) :=
  tables.1 ⟨m,by omega⟩ ⟨n,by omega⟩ le
theorem wholeLimit {s : Nat} (l : 17 ≤ s) (r : s ≤ 23) :
    s*s/4 + 4*(33-s) + excess (33-s) ≤ 174 :=
  tables.2.2.2 ⟨s,by omega⟩ l
theorem pendant (avoid : ¬ HasMonoCycle c 9) (g : Color) (out : x ∉ T)
    (limit : T.card ≤ 16) : e c g (restrict (insert x T)) ≤ 4*T.card + excess T.card := by
  by_cases low : T.card ≤ 7
  · have k := completeCap c g (restrict (insert x T))
    rw [sizeRestrict,Finset.card_insert_of_notMem out] at k
    have m : (T.card+1)*(T.card+1) ≤ 8*T.card+(T.card+1) := tables.2.2.1 ⟨T.card,by omega⟩
    omega
  · have k := smallCap avoid g (insert x T)
    rw [Finset.card_insert_of_notMem out] at k
    unfold excess
    rw [if_neg low]
    omega
def Anchored (c : Coloring 33) (g : Color) (Y S : Group) :=
  ∀ z ∈ S, ∀ A D : Group, A.Nonempty → Disjoint A Y → Disjoint A D →
    A ∪ D = S.erase z → ∃ a ∈ A, ∃ d ∈ D, (c.colourGraph g).Adj a d
private theorem split {A D : Group} (out : x ∉ A ∪ D) (sep : Disjoint A D)
    (no : ∀ a ∈ A, ∀ d ∈ D, ¬(c.colourGraph g).Adj a d) :
    e c g (restrict (insert x (A ∪ D))) =
      e c g (restrict (insert x A)) + e c g (restrict (insert x D)) := by
  have xa : x ∉ A := fun t => out (Finset.mem_union_left _ t)
  have xd : x ∉ D := fun t => out (Finset.mem_union_right _ t)
  have zero : cut c g (restrict A) (restrict D) = 0 := by
    rw [cutProduct _ _ (apart sep)]
    apply List.countP_eq_zero.mpr
    rintro ⟨i,j⟩ m e
    obtain ⟨a,d⟩ := List.mem_product.mp m
    simp only [mem_verts,restrict,decide_eq_true_eq] at a d
    exact no i a j d ⟨fun k => Finset.disjoint_left.mp sep a (k.symm ▸ d),of_decide_eq_true e⟩
  have sum : Six.d (c.colourGraph g) (A ∪ D) x =
      Six.d (c.colourGraph g) A x + Six.d (c.colourGraph g) D x := by
    unfold Six.d Six.N
    rw [Finset.filter_union,Finset.card_union_of_disjoint
      (sep.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [insertEdges _ _ out,insertEdges _ _ xa,insertEdges _ _ xd,←joined,
    e_join _ _ (apart sep),zero,sum]
  omega
theorem peel {B L R : Mask 33} (s : Setup c g B L R)
    (avoid : ¬HasMonoCycle c 9) (lo : 17 ≤ size B)
    (anchor : ∀ U, (verts B).toFinset ⊆ U →
      Anchored c g (verts B).toFinset U → Bip c g (restrict U))
    (sub : (verts B).toFinset ⊆ S) :
    e c g (restrict S) ≤ e c g B + 4*(S.card-size B) + excess (S.card-size B) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have big := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (distinctVerts B),verts_length] at big
    by_cases h : Anchored c g (verts B).toFinset S
    · have t := s.opt.best _ (anchor S sub h)
      unfold phi at t
      rw [sizeRestrict] at t
      omega
    unfold Anchored at h
    push Not at h
    obtain ⟨z,mz,A,D,non,away,sep,un,no⟩ := h
    have out : z ∉ A ∪ D := by rw [un]; simp
    have eq : insert z (A ∪ D) = S := by rw [un,Finset.insert_erase mz]
    have xa : z ∉ A := fun t => out (Finset.mem_union_left _ t)
    have xd : z ∉ D := fun t => out (Finset.mem_union_right _ t)
    have y : (verts B).toFinset ⊆ insert z D := by
      intro i m
      by_cases e : i = z
      · exact Finset.mem_insert.mpr (.inl e)
      have u : i ∈ A ∪ D := un.symm ▸ Finset.mem_erase.mpr ⟨e,sub m⟩
      exact Finset.mem_insert.mpr (.inr ((Finset.mem_union.mp u).resolve_left
        (fun t => Finset.disjoint_left.mp away t m)))
    have ds : insert z D ⊆ S :=
      Finset.insert_subset mz ((Finset.subset_union_right.trans un.subset).trans
        (Finset.erase_subset _ _))
    have len : A.card + (insert z D).card = S.card := by
      have k := Finset.card_union_of_disjoint sep
      rw [un] at k
      rw [Finset.card_insert_of_notMem xd]
      have := Finset.card_erase_add_one mz
      omega
    have pos := Finset.card_pos.mpr non
    have ind := ih _ (Finset.ssubset_iff_subset_ne.mpr
      ⟨ds,fun e => by rw [e] at len; omega⟩) y
    have small := Finset.card_le_card y
    rw [List.toFinset_card_of_nodup (distinctVerts B),verts_length] at small
    have maxsize : S.card ≤ 33 := by simpa using Finset.card_le_univ S
    have price := pendant avoid g xa (by omega)
    have add := combine (m := A.card) (n := (insert z D).card - size B) (by omega)
    rw [show A.card + ((insert z D).card - size B) = S.card-size B by omega] at add
    have split' := split out sep no
    rw [eq] at split'
    omega
theorem contradiction {B L R : Mask 33} (s : Setup c g B L R)
    (avoid : ¬HasMonoCycle c 9) (lo : 17 ≤ size B) (hi : size B ≤ 23)
    (anchor : ∀ U, (verts B).toFinset ⊆ U →
      Anchored c g (verts B).toFinset U → Bip c g (restrict U)) : False := by
  have t := peel s avoid lo anchor (Finset.subset_univ _)
  have eq : restrict Finset.univ = whole 33 := by funext x; simp [restrict,whole]
  rw [eq,Finset.card_univ,Fintype.card_fin] at t
  have cap := s.bound.trans (Ear.balanced s)
  have high := s.dense
  have bound := wholeLimit lo hi
  omega
end Erdos556.Nine.Blocks
end

-- OddBlock
section
namespace Erdos556.OddBlock
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S H A B X : Finset V} {k : Nat} {z w : V}
def OddIn (S : Finset V) := ∃ l : Nat, 3 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l
def Piece (H S : Finset V) (z : V) :=
  S ⊆ H ∧ z ∈ S ∧ ∀ x ∈ S, x ≠ z → ∀ y ∈ H, G.Adj x y → y ∈ S
def NoCut (S : Finset V) :=
  ∀ z ∈ S, ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B →
    A ∪ B = S.erase z → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b
end Erdos556.OddBlock
end

-- OddLinkage
section
namespace Erdos556.OddLinkage
open Finset SimpleGraph OddBlock
variable {V : Type} (G : SimpleGraph V)
structure Exit (S Y : Finset V) (x : V) (a : List V) : Prop where
  head : a.head? = some x
  nd : a.Nodup
  chain : a.IsChain G.Adj
  inside : ∀ u ∈ a, u ∈ S
  stop : ∀ u ∈ a.getLast?, u ∈ Y
  interior : ∀ u ∈ a, u ∈ Y → a.getLast? = some u
def Linked (S Y : Finset V) (x y : V) :=
  ∃ a b : List V, Exit G S Y x a ∧ Exit G S Y y b ∧ a.Disjoint b
def Good (S Y : Finset V) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Linked G S Y x y
variable {S T U Y : Finset V} {x y u v : V} {a b L : List V}
theorem root (hx : x ∈ Y) : Exit G Y Y x [x] := by
  constructor <;> simp [hx]
theorem symm {G : SimpleGraph V} (e : Linked G S Y x y) : Linked G S Y y x := by
  obtain ⟨a,b,ha,hb,ds⟩ := e
  exact ⟨b,a,hb,ha,ds.symm⟩
variable [DecidableEq V]
structure Arm (T U : Finset V) (x u : V) (a : List V) : Prop where
  head : (a ++ [u]).head? = some x
  nd : a.Nodup
  chain : (a ++ [u]).IsChain G.Adj
  outside : ∀ r ∈ a, r ∈ U \ T
theorem trivialArm (u : V) : Arm G T U u u [] := by constructor <;> simp
theorem arm_away (p : Arm G T U x u a) (e : Exit G T Y y b) : a.Disjoint b :=
  List.disjoint_left.mpr fun _ hr hb => (mem_sdiff.mp (p.outside _ hr)).2 (e.inside _ hb)
theorem join (tu : T ⊆ U) (yt : Y ⊆ T) (p : Arm G T U x u a)
    (e : Exit G T Y u b) : Exit G U Y x (a ++ b) := by
  have ne : b ≠ [] := by intro h;have := e.head;simp [h] at this
  have last : (a ++ b).getLast? = b.getLast? := by
    rw [List.getLast?_append,List.getLast?_eq_getLast_of_ne_nil ne];rfl
  refine ⟨?_,List.nodup_append.mpr ⟨p.nd,e.nd,
    List.disjoint_iff_ne.mp (arm_away G p e)⟩,?_,?_,?_,?_⟩
  · rw [List.head?_append,e.head]
    simpa only [List.head?_append,List.head?_cons] using p.head
  · obtain ⟨pc,_,edge⟩ := List.isChain_append.mp p.chain
    apply pc.append e.chain
    rw [e.head]
    exact edge
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact (mem_sdiff.mp (p.outside _ h)).1
    · exact tu (e.inside _ h)
  · rw [last];exact e.stop
  · intro w hw hwy
    rw [last]
    exact e.interior w ((List.mem_append.mp hw).resolve_left
      (fun h => (mem_sdiff.mp (p.outside _ h)).2 (yt hwy))) hwy
theorem pairArms (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v)
    (p : Arm G T U x u a) (q : Arm G T U y v b) (ds : a.Disjoint b) :
    Linked G U Y x y := by
  obtain ⟨r,s,hr,hs,sep⟩ := good u hu v hv ne
  exact ⟨_,_,join G tu yt p hr,join G tu yt q hs,List.disjoint_append_left.mpr
    ⟨List.disjoint_append_right.mpr ⟨ds,arm_away G p hs⟩,
      List.disjoint_append_right.mpr ⟨(arm_away G q hr).symm,sep⟩⟩⟩
structure Ear (T U : Finset V) (u v : V) (L : List V) : Prop where
  nd : L.Nodup
  chain : (u :: (L ++ [v])).IsChain G.Adj
  outside : ∀ r ∈ L, r ∈ U \ T
theorem left (h : Ear G T U u v (a ++ x :: b)) : Arm G T U x u (x :: a.reverse) := by
  have e : ((a ++ [x]) ++ b).Nodup := by simpa using h.nd
  have c : ((u :: (a ++ [x])) ++ (b ++ [v])).IsChain G.Adj := by
    simpa using h.chain
  have rev := c.left_of_append
  have r : (u :: (a ++ [x])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (rev.imp (fun _ _ e => e.symm))
  refine ⟨rfl,?_,?_,?_⟩
  · simpa using (List.nodup_reverse.mpr e.of_append_left)
  · simpa using r
  · intro w hw
    apply h.outside
    simp at hw ⊢;tauto
theorem right (h : Ear G T U u v (a ++ x :: b)) : Arm G T U x v (x :: b) := by
  have c : ((u :: a) ++ ((x :: b) ++ [v])).IsChain G.Adj := by simpa using h.chain
  exact ⟨rfl,h.nd.of_append_right,c.right_of_append,
    fun w hw => h.outside _ (List.mem_append_right a hw)⟩
theorem ordered (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v) {m : List V}
    (h : Ear G T U u v (a ++ x :: (m ++ y :: b))) :
    Linked G U Y x y := by
  have e : Ear G T U u v ((a ++ x :: m) ++ y :: b) := by simpa using h
  have ds : (a ++ [x]).Disjoint (m ++ y :: b) := by
    apply List.disjoint_iff_ne.mpr
    exact (List.nodup_append.mp
      (show ((a ++ [x]) ++ (m ++ y :: b)).Nodup by simpa using h.nd)).2.2
  refine pairArms G good tu yt hu hv ne (left G h) (right G e) ?_
  have d := List.disjoint_reverse_left.mpr ((List.disjoint_append_right.mp ds).2)
  simpa using d
theorem extend (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v)
    (h : Ear G T U u v L) (cover : ∀ r ∈ U, r ∈ T ∨ r ∈ L) :
    Good G U Y := by
  have one (x y : V) (hx : x ∈ L) (hy : y ∈ T) : Linked G U Y x y := by
    obtain ⟨a,b,e⟩ := List.mem_iff_append.mp hx
    have q := e ▸ h
    by_cases eq : u = y
    · exact pairArms G good tu yt hv hy (by grind) (right G q) (trivialArm G y) (by simp)
    exact pairArms G good tu yt hu hy eq (left G q) (trivialArm G y) (by simp)
  intro x hx y hy xy
  rcases cover x hx with xt|xl <;> rcases cover y hy with yt'|yl
  · exact pairArms G good tu yt xt yt' xy (trivialArm G x) (trivialArm G y) (by simp)
  · exact symm (one _ _ yl xt)
  · exact one _ _ xl yt'
  · obtain ⟨a,b,e⟩ := List.mem_iff_append.mp xl
    rw [e] at yl h
    rcases List.mem_append.mp yl with ya|yb
    · obtain ⟨p,m,rfl⟩ := List.mem_iff_append.mp ya
      exact symm (ordered G good tu yt hu hv ne (a:=p) (m:=m) (b:=b) (by simpa using h))
    · obtain ⟨m,r,rfl⟩ := List.mem_iff_append.mp ((List.mem_cons.mp yb).resolve_left xy.symm)
      exact ordered G good tu yt hu hv ne h
def Reach (T S : Finset V) (u x : V) :=
  ∃ a : List V, Arm G T S x u a ∧ a ≠ []
theorem cross (nc : NoCut G S) (ts : T ⊆ S) (big : 2 ≤ #T) (proper : T ≠ S) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ∃ L : List V, L ≠ [] ∧ Ear G T S u v L := by
  classical
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #T by omega)
  have small := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ts,proper⟩)
  have e : T.erase w ∪ (S \ T) = S.erase w := by
    ext x
    simp only [mem_union,mem_erase,mem_sdiff]
    grind
  have dn : (S \ T).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset ts]; omega)
  have sep : Disjoint (T.erase w) (S \ T) := disjoint_sdiff.mono_left (erase_subset ..)
  obtain ⟨u,ut,x,xs,ux⟩ := nc w (ts hw) _ _ (card_pos.mp (by rw [card_erase_of_mem hw];omega)) dn sep e
  have um := (mem_erase.mp ut).2
  let R := (S \ T).filter (Reach G T S u)
  have xr : x ∈ R := mem_filter.mpr ⟨xs,[x],⟨rfl,by simp,by simp [ux.symm],
    by simpa using xs⟩,by simp⟩
  have rs : R ⊆ S.erase u := by
    intro a ha
    have p := mem_sdiff.mp (mem_filter.mp ha).1
    exact mem_erase.mpr ⟨fun e => p.2 (e.symm ▸ um),p.1⟩
  obtain ⟨z,zt,zu⟩ := exists_mem_ne big u
  have zf : z ∈ S.erase u \ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨zu,ts zt⟩,
    fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 zt⟩
  obtain ⟨a,ar,b,br,ab⟩ := nc u (ts um) _ _ ⟨x,xr⟩ ⟨z,zf⟩ disjoint_sdiff
    (union_sdiff_of_subset rs)
  obtain ⟨L,p,nl⟩ := (mem_filter.mp ar).2
  obtain ⟨be,bn⟩ := mem_sdiff.mp br
  obtain ⟨bu,bs⟩ := mem_erase.mp be
  obtain ⟨r,t,rfl⟩ := List.exists_cons_of_ne_nil nl
  have ra : r = a := Option.some.inj p.head
  subst r
  have bt : b ∈ T := by
    by_contra hn
    have b0 : b ∈ S \ T := mem_sdiff.mpr ⟨bs,hn⟩
    have out (w) (hw : w ∈ a :: t) : w ∈ R := by
      obtain ⟨s,d,e⟩ := List.mem_iff_append.mp hw
      refine mem_filter.mpr ⟨p.outside _ hw,w :: d,⟨rfl,?_,?_,?_⟩,by simp⟩
      · exact (show (s ++ w :: d).Nodup from e ▸ p.nd).of_append_right
      · have q := p.chain
        rw [e,List.append_assoc] at q
        exact q.right_of_append
      · intro v hv;apply p.outside;rw [e];exact List.mem_append_right s hv
    exact bn (mem_filter.mpr ⟨b0,b :: a :: t,
      ⟨rfl,List.nodup_cons.mpr ⟨fun h => bn (out _ h),p.nd⟩,
        List.IsChain.cons_cons ab.symm p.chain,by
          intro z hz; rcases List.mem_cons.mp hz with rfl|h
          · exact b0
          · exact p.outside _ h⟩,by simp⟩)
  refine ⟨u,um,b,bt,bu.symm,(a :: t).reverse,by simp,
    ⟨List.nodup_reverse.mpr p.nd,?_,fun w hw => p.outside _ (List.mem_reverse.mp hw)⟩⟩
  have h : (b :: ((a :: t) ++ [u])).IsChain G.Adj :=
    List.IsChain.cons_cons ab.symm p.chain
  have r : (b :: ((a :: t) ++ [u])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)
  simpa using r
theorem two (nc : NoCut G S) (sub : Y ⊆ S) (size : 2 ≤ #Y) (x y : V)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : Linked G S Y x y := by
  classical
  let P := fun T => Y ⊆ T ∧ Good G T Y
  have py : P Y := ⟨Subset.refl _,fun u hu v hv uv =>
    ⟨[u],[v],root G hu,root G hv,by simp [uv.symm]⟩⟩
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powerset.filter P) card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub,py⟩⟩
  obtain ⟨ts,yt,good⟩ := mem_filter.mp hT
  have t := mem_powerset.mp ts
  by_cases e : T = S
  · subst T
    exact good _ hx _ hy ne
  obtain ⟨u,ut,v,vt,uv,L,np,h⟩ := cross G nc t (size.trans (card_le_card yt)) e
  let U := T ∪ L.toFinset
  have us : U ⊆ S := union_subset t (fun _ h' =>
    (mem_sdiff.mp (h.outside _ (List.mem_toFinset.mp h'))).1)
  have tu : T ⊆ U := subset_union_left
  have ear : Ear G T U u v L := ⟨h.nd,h.chain,fun w hw =>
    mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr hw),
      (mem_sdiff.mp (h.outside _ hw)).2⟩⟩
  have gu := extend G good tu yt ut vt uv ear (fun _ hm =>
    (mem_union.mp hm).imp_right List.mem_toFinset.mp)
  have eq := eq_of_subset_of_card_le tu (best U (mem_filter.mpr
    ⟨mem_powerset.mpr us,yt.trans tu,gu⟩))
  obtain ⟨a,b,he⟩ := List.exists_cons_of_ne_nil np
  have al : a ∈ L := by rw [he];simp
  have au : a ∈ U := mem_union_right _ (List.mem_toFinset.mpr al)
  exact False.elim ((mem_sdiff.mp (h.outside _ al)).2 (eq.symm ▸ au))
end Erdos556.OddLinkage
end

-- OddLong
section
namespace Erdos556.OddLong
open Finset SimpleGraph Six Levels OddBlock OddLinkage
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S Y T : Finset V} {k n : Nat}
section Colouring
omit [DecidableRel G.Adj]
variable {f g : V → Nat} {x y : V} {L : List V}
def cutGraph (f : V → Nat) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ f x % 2 ≠ f y % 2
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.2 rfl⟩
omit [DecidableEq V] in
theorem chainMod (a : L.head? = some x) (b : L.getLast? = some y)
    (p : L.IsChain (cutGraph G f).Adj) : (f x + L.length)%2 = (f y + 1)%2 := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp a
  induction l generalizing x with
  | nil =>
    have h : x=y := Option.some.inj b
    rw [h];rfl
  | cons z l ih =>
    obtain ⟨⟨_,ne⟩,rest⟩ := List.isChain_cons_cons.mp p
    have h := ih (x:=z) rfl (by rwa [List.getLast?_cons_cons] at b) rest
    rw [List.length_cons];omega
omit [DecidableEq V] in
theorem exitCopy (e : Exit (cutGraph G f) T Y x L) (eq : ∀ z ∈ T, g z = f z) :
    Exit (cutGraph G g) T Y x L := by
  refine ⟨e.head,e.nd,?_,e.inside,e.stop,e.interior⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  obtain ⟨a,h⟩ := e.chain.getElem i hi
  refine ⟨a,?_⟩
  rwa [eq _ (e.inside _ (List.getElem_mem _)),eq _ (e.inside _ (List.getElem_mem _))]
omit [DecidableEq V] in
theorem goodCopy (good : Good (cutGraph G f) T Y) (eq : ∀ z ∈ T, g z = f z) :
    Good (cutGraph G g) T Y := by
  intro u hu v hv hne
  obtain ⟨a,b,ea,eb,d⟩ := good u hu v hv hne
  exact ⟨a,b,exitCopy G ea eq,exitCopy G eb eq,d⟩
theorem paint (nd : L.Nodup) (outx : x ∉ L) (outy : y ∉ L)
    (ch : (x::(L++[y])).IsChain G.Adj)
    (eq : (f x+L.length+1)%2=f y%2) :
    ∃ g, (∀ z ∉ L, g z = f z) ∧ (x::(L++[y])).IsChain (cutGraph G g).Adj := by
  induction L generalizing x f with
  | nil =>
    refine ⟨f,fun _ _ => rfl,List.IsChain.cons_cons ⟨(List.isChain_cons_cons.mp ch).1,?_⟩
      (by simp)⟩
    simp only [List.length_nil] at eq;omega
  | cons a b ih =>
    obtain ⟨an,bn⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons,not_or] at outx outy
    obtain ⟨xa,tail⟩ := List.isChain_cons_cons.mp ch
    let c := fun z => if z=a then f x+1 else f z
    have ca : c a = f x+1 := by simp [c]
    have cy : c y = f y := by simp [c,outy.1]
    have alt : (c a+b.length+1)%2=c y%2 := by
      rw [ca,cy]; rw [List.length_cons] at eq;omega
    obtain ⟨g,gc,ch'⟩ := ih bn an outy.2 tail alt
    refine ⟨g,?_,List.IsChain.cons_cons ⟨xa,?_⟩ ch'⟩
    · intro z hz
      simp only [List.mem_cons,not_or] at hz
      rw [gc _ hz.2];simp [c,hz.1]
    · rw [gc _ outx.2,gc _ an,ca,show c x=f x by simp [c,outx.1]]
      omega
end Colouring
end Erdos556.OddLong
end

-- NineAnchored
section
namespace Erdos556.Nine.Blocks
open Core Detour OddLinkage OddLong Finset
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {S T Y : Group} {x y : Vertex 33}
private def tie (G : SimpleGraph (Vertex 33)) (Y : Group) : SimpleGraph (Vertex 33) where
  Adj i j := G.Adj i j ∨ (i ∈ Y ∧ j ∈ Y ∧ i ≠ j)
  symm := ⟨fun _ _ h => h.imp (fun t => t.symm) (fun t => ⟨t.2.1,t.1,t.2.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun t => t.ne rfl) (fun t => t.2.2 rfl)⟩
private theorem tied (h : Anchored c g Y S) :
    OddBlock.NoCut (tie (c.colourGraph g) Y) S := by
  intro z hz A D a d sep un
  by_cases u : Disjoint A Y
  · obtain ⟨i,m,j,n,e⟩ := h _ hz _ _ a u sep un
    exact ⟨i,m,j,n,.inl e⟩
  by_cases v : Disjoint D Y
  · obtain ⟨j,n,i,m,e⟩ := h _ hz _ _ d v sep.symm ((union_comm D A).trans un)
    exact ⟨i,m,j,n,.inl e.symm⟩
  obtain ⟨i,m,o⟩ := not_disjoint_iff.mp u
  obtain ⟨j,n,p⟩ := not_disjoint_iff.mp v
  exact ⟨i,m,j,n,.inr ⟨o,p,fun t => disjoint_left.mp sep m (t.symm ▸ n)⟩⟩
private theorem original {G : SimpleGraph (Vertex 33)} {W : List (Vertex 33)}
    (ne : W ≠ []) (avoid : ∀ z ∈ W, z ∉ Y)
    (chain : (x::(W++[y])).IsChain (tie G Y).Adj) :
    (x::(W++[y])).IsChain G.Adj := by
  induction W generalizing x with
  | nil => contradiction
  | cons z W ih =>
    obtain ⟨a,t⟩ := List.isChain_cons_cons.mp chain
    have out := avoid z (by simp)
    refine List.isChain_cons_cons.mpr ⟨a.resolve_right (fun k => out k.2.1),?_⟩
    by_cases empty : W = []
    · subst W
      have k : (tie G Y).Adj z y := (List.isChain_cons_cons.mp t).1
      exact List.IsChain.cons_cons (k.resolve_right (fun e => out e.1)) (by simp)
    exact ih empty (fun u m => avoid u (List.mem_cons_of_mem _ m)) t
private theorem parity {W : List (Vertex 33)}
    (no : ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v)
    (hd : W.head? = some x) (tl : W.getLast? = some y)
    (mx : B x = true) (my : B y = true) (ne : x ≠ y)
    (nd : W.Nodup) (chain : W.IsChain (c.colourGraph g).Adj)
    (only : ∀ z ∈ W, B z = true → z = x ∨ z = y) :
    L x = L y ↔ (W.length-1)%2 = 0 := by
  have non : W ≠ [] := by intro e; simp [e] at hd
  have len := List.length_pos_iff.mpr non
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem len,Option.some.injEq] at hd
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at tl
  let n := W.length-1
  let v := fun i : Nat => if h : i < W.length then W[i] else x
  have at' (i : Nat) (hi : i < W.length) : v i = W[i] := dif_pos hi
  have first : v 0 = x := (at' 0 len).trans hd
  have last : v n = y := (at' n (by unfold n; omega)).trans tl
  have pos : 0 < n := Nat.pos_of_ne_zero (fun e => ne
    (first.symm.trans ((congrArg v e.symm).trans last)))
  have inj : ∀ i j, i ≤ n → j ≤ n → v i = v j → i = j := by
    intro i j hi hj e
    rw [at' i (by unfold n at hi; omega),at' j (by unfold n at hj; omega)] at e
    exact (List.getElem_inj nd).mp e
  by_contra bad
  apply no
  refine ⟨n,v,pos,by rw [first,mx],by rw [last,my],?_,?_,inj,?_⟩
  · rw [first,last]
    unfold n
    by_cases h : L x = L y <;> simp [h] at bad ⊢ <;> omega
  · intro i lo hi
    refine ⟨Bool.eq_false_iff.mpr ?_,rfl⟩
    intro m
    have mem : v i ∈ W := by rw [at' i (by unfold n at hi; omega)]; exact List.getElem_mem _
    rcases only _ mem m with l|r
    · have := inj i 0 hi.le (by omega) (l.trans first.symm)
      omega
    · have := inj i n hi.le le_rfl (r.trans last.symm)
      omega
  · intro i hi
    have k : i+1 < W.length := by unfold n at hi; omega
    rw [at' _ (by omega),at' _ k]
    exact (List.isChain_iff_getElem.mp chain i k).2
private theorem properEar {f : Vertex 33 → Nat} {W : List (Vertex 33)}
    (no : ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v)
    (yt : (verts B).toFinset ⊆ T)
    (good : Good (cutGraph (c.colourGraph g) f) T (verts B).toFinset)
    (col : ∀ i ∈ (verts B).toFinset, f i % 2 = if L i then 1 else 0)
    (xt : x ∈ T) (yt' : y ∈ T) (ne : x ≠ y)
    (ear : OddLinkage.Ear (c.colourGraph g) T S x y W) :
    (f x+W.length+1)%2 = f y%2 := by
  let G := c.colourGraph g
  obtain ⟨a,b,ea,eb,ds⟩ := good x xt y yt' ne
  have ha : a ≠ [] := by intro e; have := ea.head; simp [e] at this
  have hb : b ≠ [] := by intro e; have := eb.head; simp [e] at this
  let u := a.getLast ha
  let v := b.getLast hb
  have al : a.getLast? = some u := List.getLast?_eq_getLast_of_ne_nil ha
  have bl : b.getLast? = some v := List.getLast?_eq_getLast_of_ne_nil hb
  have mu := ea.stop _ al
  have mv := eb.stop _ bl
  have uv : u ≠ v := fun e => List.disjoint_left.mp ds (List.mem_of_mem_getLast? al)
    (e.symm ▸ List.mem_of_mem_getLast? bl)
  have chain : (a.reverse ++ (W ++ b)).IsChain G.Adj := by
    have ac : a.reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr (ea.chain.imp fun _ _ e => e.1.symm)
    have bc : b.IsChain G.Adj := eb.chain.imp fun _ _ e => e.1
    have h : ([x] ++ (W ++ [y])).IsChain G.Adj := ear.chain
    obtain ⟨_,d,e⟩ := List.isChain_append.mp h
    obtain ⟨r,_,s⟩ := List.isChain_append.mp d
    apply ac.append (r.append bc (by rw [eb.head];exact s))
    rw [List.getLast?_reverse,ea.head,List.head?_append,eb.head]
    simpa only [List.getLast?_singleton,List.head?_append,List.head?_cons] using e
  have aw : a.reverse.Disjoint W := List.disjoint_left.mpr fun z hz hl =>
    (mem_sdiff.mp (ear.outside z hl)).2 (ea.inside _ (List.mem_reverse.mp hz))
  have wb : W.Disjoint b := List.disjoint_left.mpr fun z hl hz =>
    (mem_sdiff.mp (ear.outside z hl)).2 (eb.inside _ hz)
  have ab : a.reverse.Disjoint b := List.disjoint_left.mpr fun _ hm =>
    List.disjoint_left.mp ds (List.mem_reverse.mp hm)
  have nd := (List.nodup_reverse.mpr ea.nd).append (ear.nd.append eb.nd wb)
    (List.disjoint_append_right.mpr ⟨aw,ab⟩)
  have only : ∀ z ∈ a.reverse ++ (W ++ b), B z = true → z = u ∨ z = v := by
    intro z m h
    have core : z ∈ (verts B).toFinset := List.mem_toFinset.mpr (mem_verts.mpr h)
    simp only [List.mem_append,List.mem_reverse] at m
    rcases m with p|p|p
    · exact .inl (Option.some.inj ((ea.interior _ p core).symm.trans al))
    · exact False.elim ((mem_sdiff.mp (ear.outside _ p)).2 (yt core))
    · exact .inr (Option.some.inj ((eb.interior _ p core).symm.trans bl))
  have first : (a.reverse ++ (W ++ b)).head? = some u := by
    rw [List.head?_append,List.head?_reverse,al];rfl
  have last : (a.reverse ++ (W ++ b)).getLast? = some v := by
    rw [List.getLast?_append,List.getLast?_append,bl];rfl
  have k := parity no first last (mem_verts.mp (List.mem_toFinset.mp mu))
    (mem_verts.mp (List.mem_toFinset.mp mv)) uv nd chain only
  rw [List.length_append,List.length_append,List.length_reverse] at k
  have ca := chainMod G ea.head al ea.chain
  have cb := chainMod G eb.head bl eb.chain
  have ci := col _ mu
  have cj := col _ mv
  have sa := List.length_pos_iff.mpr ha
  have sb := List.length_pos_iff.mpr hb
  revert k ci cj
  cases L u <;> cases L v <;> simp <;> omega
theorem bip (no : ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v)
    (size : 2 ≤ size B) (sub : (verts B).toFinset ⊆ S)
    (h : Anchored c g (verts B).toFinset S) : Bip c g (restrict S) := by
  classical
  let G := c.colourGraph g
  let Y := (verts B).toFinset
  let P := fun T => Y ⊆ T ∧ ∃ f : Vertex 33 → Nat,
    Good (cutGraph G f) T Y ∧ ∀ i ∈ Y, f i%2 = if L i then 1 else 0
  have py : P Y := by
    refine ⟨Subset.refl _,fun i => if L i then 1 else 0,fun u hu v hv uv =>
      ⟨[u],[v],root _ hu,root _ hv,by simp [uv.symm]⟩,?_⟩
    intro i _
    cases h : L i <;> simp [h]
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powerset.filter P) card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub,py⟩⟩
  obtain ⟨ts,yt,f,good,col⟩ := mem_filter.mp hT
  have t := mem_powerset.mp ts
  by_cases e : T = S
  · subst T
    refine ⟨fun i => decide (f i%2 = 1),?_⟩
    intro x y ne mx my ed bad
    have adj : G.Adj x y := ⟨ne,ed⟩
    have ear : OddLinkage.Ear G S S x y [] := ⟨by simp,by simp [adj],by simp⟩
    have eq := properEar no yt good col (of_decide_eq_true mx) (of_decide_eq_true my) ne ear
    simp only [List.length_nil] at eq
    have same : f x%2 = 1 ↔ f y%2 = 1 := by simpa using congrArg (· = true) bad
    omega
  have big : 2 ≤ Y.card := by
    unfold Y
    rw [List.toFinset_card_of_nodup (distinctVerts _),verts_length]
    exact size
  obtain ⟨u,ut,v,vt,uv,W,np,k⟩ := OddLinkage.cross _ (tied h) t
    (big.trans (card_le_card yt)) e
  have out (r) (hr : r ∈ T) : r ∉ W :=
    fun m => (mem_sdiff.mp (k.outside _ m)).2 hr
  have chain : (u::(W ++ [v])).IsChain G.Adj :=
    original np (fun _ m z => out _ (yt z) m) k.chain
  have ear : OddLinkage.Ear G T S u v W := ⟨k.nd,chain,k.outside⟩
  have par := properEar no yt good col ut vt uv ear
  obtain ⟨f',eq,ch⟩ := paint G k.nd (out _ ut) (out _ vt) chain par
  have same : ∀ r ∈ T, f' r = f r := fun _ hr => eq _ (out _ hr)
  let U := T ∪ W.toFinset
  have us : U ⊆ S := union_subset t (fun _ h' =>
    (mem_sdiff.mp (k.outside _ (List.mem_toFinset.mp h'))).1)
  have tu : T ⊆ U := subset_union_left
  have ear' : OddLinkage.Ear (cutGraph G f') T U u v W := ⟨k.nd,ch,fun z hz =>
    mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr hz),
      (mem_sdiff.mp (k.outside _ hz)).2⟩⟩
  have gu := OddLinkage.extend _ (goodCopy G good same) tu yt ut vt uv ear' (fun _ hm =>
    (mem_union.mp hm).imp_right List.mem_toFinset.mp)
  have gc : ∀ i ∈ Y, f' i%2 = if L i then 1 else 0 := fun i m => by rw [same _ (yt m),col _ m]
  have equal := eq_of_subset_of_card_le tu (best U (mem_filter.mpr
    ⟨mem_powerset.mpr us,yt.trans tu,f',gu,gc⟩))
  obtain ⟨a,b,he⟩ := List.exists_cons_of_ne_nil np
  have aw : a ∈ W := by rw [he];simp
  have au : a ∈ U := mem_union_right _ (List.mem_toFinset.mpr aw)
  exact False.elim (out a (equal.symm ▸ au) aw)
theorem mediumImpossible (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (lo : 17 ≤ size B) (hi : size B ≤ 26) : False := by
  obtain ⟨cap,no⟩ := Detour.medium s avoid lo hi
  exact contradiction s avoid lo cap (fun _ => bip no (by omega))
theorem residual (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) :
    size B = 0 ∨ 27 ≤ size B := by
  rcases s.range with e|⟨l,_⟩
  · exact .inl e
  exact .inr (Nat.lt_of_not_ge (fun h => mediumImpossible s avoid l h))
end Erdos556.Nine.Blocks
end

-- NineLarge
section
namespace Erdos556.Nine.Large
open Core Repair Detour Finset
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
    {P Q : List (Vertex 33)} {x a d u v z : Vertex 33}
def Green (c : Coloring 33) (g : Color) (u v : Vertex 33) := c.color u v = g
structure Trial (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (x a d : Vertex 33) (P : List (Vertex 33)) : Prop where
  seed : Seed c g B L R P a d
  len : P.length=4 ∨ P.length=6
  outside : B x=false
  first : c.color x a=g
  last : c.color d x=g
  blocked : ∀ Q : List (Vertex 33), Q.Nodup → Q ⊆ verts B → Q.length=P.length+2 →
    (x :: (Q ++ [x])).IsChain (Green c g) → False
def tip (P : List (Vertex 33)) (b : Bool) := if b then 0 else P.length+1
def extra (c : Coloring 33) (g : Color) (x z : Vertex 33) :=
  if c.color z x=g then 1 else (0 : Nat)
def hits (c : Coloring 33) (g : Color) (L : Mask 33) (P : List (Vertex 33)) (x z : Vertex 33) :=
  let A := (labels c g P z).image fun i => i.val+1
  if c.color z x=g then insert (tip P (L z)) A else A
def wt (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (x z : Vertex 33) :=
  count c g P z + extra c g x z
def point (P : List (Vertex 33)) (x : Vertex 33) (i : Nat) :=
  if i=0 then x else P[i-1]?.getD x
theorem hitCard : #(hits c g L P x z) = wt c g P x z := by
  have ne : tip P (L z) ∉ (labels c g P z).image (fun i => i.val+1) := by
    intro m
    obtain ⟨i,_,e⟩ := mem_image.mp m
    unfold tip at e;split at e <;> omega
  have inj : Function.Injective (fun i : Fin P.length => i.val+1) :=
    fun _ _ e => Fin.ext (Nat.succ.inj e)
  unfold hits wt count extra
  dsimp only
  split <;> simp [card_insert_of_notMem ne,card_image_of_injective _ inj]
theorem oldHit {i : Fin P.length} (m : i ∈ labels c g P z) :
    i.val+1 ∈ hits c g L P x z := by
  unfold hits
  dsimp only
  split
  · exact mem_insert_of_mem (mem_image_of_mem _ m)
  · exact mem_image_of_mem _ m
namespace Trial
variable (t : Trial c g B L R x a d P)
include t
theorem label {i : Nat} (mz : z ∈ exterior B P) (m : i ∈ hits c g L P x z) :
    i ≤ P.length+1 ∧ (L z=true ↔ i%2=0) ∧ c.color z (point P x i)=g := by
  have l := t.len
  have old (j : Fin P.length) (hj : j ∈ labels c g P z) :
      j.val+1 ≤ P.length+1 ∧ (L z=true ↔ (j.val+1)%2=0) ∧
        c.color z (point P x (j.val+1))=g := by
    obtain ⟨b,o⟩ := mem_sdiff.mp mz
    have e := (mem_filter.mp hj).2
    have u := t.seed.acrossCore (List.mem_toFinset.mp b) (t.seed.sub (P.get_mem j))
      (fun eq => o (List.mem_toFinset.mpr (eq.symm ▸ P.get_mem j))) e
    have p := t.seed.atLabel j
    refine ⟨by omega,?_,by simpa [point,List.getElem?_eq_getElem j.isLt] using e⟩
    revert p u
    cases L z <;> cases L (P.get j) <;> simp <;> omega
  unfold hits at m
  dsimp only at m
  split at m
  · rename_i adj
    rcases mem_insert.mp m with rfl|m
    · cases s : L z <;> simp [tip,point,adj];omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact old j hj
  obtain ⟨j,hj,rfl⟩ := mem_image.mp m
  exact old j hj
theorem splice (sub : ∀ y ∈ Q, y ∈ exterior B P)
    (nd : Q.Nodup) (chain : Q.IsChain (Green c g))
    {i j : Fin Q.length} {r s : Nat} (lt : i.val<j.val)
    (eq : s + i.val = r + j.val)
    (hr : r ∈ hits c g L P x (Q.get i)) (hs : s ∈ hits c g L P x (Q.get j)) : False := by
  obtain ⟨_,_,e⟩ := t.label (sub _ (Q.get_mem i)) hr
  obtain ⟨sl,_,f⟩ := t.label (sub _ (Q.get_mem j)) hs
  have rl : r ≤ P.length := by omega
  let A := P.take r
  let M := (Q.take (j.val+1)).drop i.val
  let D := P.drop (s-1)
  have ma : A ⊆ P := fun _ h => List.mem_of_mem_take h
  have mm : M ⊆ Q := fun _ h => List.mem_of_mem_take (List.mem_of_mem_drop h)
  have md : D ⊆ P := fun _ h => List.mem_of_mem_drop h
  have sep : ∀ y ∈ M, y ∉ P := fun y m n =>
    (mem_sdiff.mp (sub y (mm m))).2 (List.mem_toFinset.mpr n)
  have dis : A.Disjoint D := by
    intro z h k
    obtain ⟨u,hu,p⟩ := List.mem_iff_getElem.mp h
    obtain ⟨w,hw,q⟩ := List.mem_iff_getElem.mp k
    unfold A at hu p
    unfold D at hw q
    rw [List.getElem_take] at p
    rw [List.getElem_drop] at q
    have := (List.getElem_inj t.seed.nd).mp (p.trans q.symm)
    rw [List.length_take] at hu
    omega
  have na : A.Nodup := t.seed.nd.sublist (List.take_sublist _ _)
  have dn : D.Nodup := t.seed.nd.sublist (List.drop_sublist _ _)
  have nm : M.Nodup := (nd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
  have la : (x::A).getLast?=some (point P x r) := by
    cases r with
    | zero => rfl
    | succ r =>
      have ne : A ≠ [] := by intro h; have y := List.length_take_of_le rl; change A.length=_ at y;rw [h,List.length_nil] at y;omega
      rw [List.getLast?_cons,List.getLast?_eq_getLast_of_ne_nil ne]
      have e : A.getLast?=some (point P x (r+1)) := by
        simp [A,point,List.getLast?_take,List.getElem?_eq_getElem (show r<P.length by omega)]
      rw [List.getLast?_eq_getLast_of_ne_nil ne] at e
      exact e
  have fm : M.head?=some (Q.get i) := by
    simp [M,List.head?_drop,show i.val<j.val+1 by omega]
  have lm : M.getLast?=some (Q.get j) := by
    simp [M,List.getLast?_drop,List.getLast?_take,List.length_take_of_le j.isLt,
      show ¬j.val+1 ≤ i.val by omega]
  have fd : (D++[x]).head?=some (point P x s) := by
    by_cases p : s=P.length+1
    · simp [D,p,point]
    simp [D,List.head?_append,List.head?_drop,point,show s ≠ 0 by omega,
      List.getElem?_eq_getElem (show s-1<P.length by omega)]
  have left : (x::A).IsChain (Green c g) := by
    apply List.isChain_cons.mpr
    refine ⟨?_,t.seed.chain.take _⟩
    intro y hy
    cases r with
    | zero => simp [A] at hy
    | succ r =>
      have h : y=a := by simpa [A,List.head?_take,t.seed.head,eq_comm] using hy
      exact h.symm ▸ t.first
  have right : (D++[x]).IsChain (Green c g) := by
    have c' : (P++[x]).IsChain (Green c g) :=
      List.isChain_append.mpr ⟨t.seed.chain,by simp,by simpa [t.seed.last,Green] using t.last⟩
    simpa [D,List.drop_append_of_le_length (by omega : s-1 ≤ P.length)] using c'.drop (s-1)
  apply t.blocked ((A++M)++D)
  · apply (na.append nm (fun _ u m => sep _ m (ma u))).append dn
    intro y h k
    rcases List.mem_append.mp h with u|u
    · exact dis u k
    · exact sep _ u (md k)
  · intro y h
    rcases List.mem_append.mp h with u|u
    · rcases List.mem_append.mp u with m|m
      · exact t.seed.sub (ma m)
      · exact List.mem_toFinset.mp (mem_sdiff.mp (sub y (mm m))).1
    exact t.seed.sub (md u)
  · simp only [A,M,D,List.length_append,List.length_take,List.length_drop];omega
  · have start : ((x::A) ++ M).IsChain (Green c g) :=
      List.isChain_append.mpr ⟨left,(chain.take _).drop _,
        by simpa [Green,la,fm] using (c.symmetric _ _).trans e⟩
    have all : (((x::A) ++ M) ++ (D++[x])).IsChain (Green c g) :=
      List.isChain_append.mpr ⟨start,right,by rw [List.getLast?_append,lm,fd];simpa [Green] using f⟩
    simpa using all
omit t in
private theorem parity {T : List (Vertex 33)} (hd : T.head? = some z)
    (chain : T.IsChain (fun i j => L i ≠ L j))
    (i : Fin T.length) : L (T.get i) = L z ↔ i.val%2 = 0 := by
  obtain ⟨i,hi⟩ := i
  rw [List.get_eq_getElem]
  change L T[i] = L z ↔ i%2 = 0
  induction i with
  | zero =>
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd]
    simp
  | succ i ih =>
    have e := List.isChain_iff_getElem.mp chain i hi
    specialize ih (by omega)
    revert e ih
    cases L T[i] <;> cases L T[i+1] <;> cases L z <;> simp <;> omega
theorem oriented (sub : ∀ y ∈ Q, y ∈ exterior B P)
    (nd : Q.Nodup) (chain : Q.IsChain (Green c g)) (n : Q ≠ [])
    (flag : Q.length%2=0 → L (Q.head n)=true) :
    2*(Q.map (wt c g P x)).sum + 1 ≤ P.length + 2 + Q.length := by
  let i0 := Q.head n
  let D := Finset.univ.sigma fun i : Fin Q.length => hits c g L P x (Q.get i)
  have size : #D = (Q.map (wt c g P x)).sum := by
    unfold D
    rw [card_sigma]
    simp_rw [hitCard]
    rw [←List.sum_toFinset _ nd]
    apply Finset.sum_bij (fun i _ => Q.get i)
    · exact fun i _ => List.mem_toFinset.mpr (Q.get_mem i)
    · intro i _ j _ e
      exact Fin.ext ((List.getElem_inj nd).mp e)
    · intro y hy
      obtain ⟨i,e⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hy)
      exact ⟨i,mem_univ _,e⟩
    · intro i _;rfl
  have cross : Q.IsChain (fun i j => L i ≠ L j) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have core (y) (hy : y ∈ Q) := List.mem_toFinset.mp (mem_sdiff.mp (sub _ hy)).1
    exact t.seed.acrossCore (core _ (List.getElem_mem _)) (core _ (List.getElem_mem _))
      (fun eq => Nat.ne_of_lt (Nat.lt_succ_self i) ((List.getElem_inj nd).mp eq))
      (List.isChain_iff_getElem.mp chain i hi)
  let shift := fun (z : (Σ _ : Fin Q.length, Nat)) => z.2 + (Q.length-1-z.1.val)
  have same (i : Fin Q.length) (j : Nat) (h : j ∈ hits c g L P x (Q.get i)) :
      j%2=i.val%2 ↔ L i0=true := by
    have p := parity (List.head?_eq_some_head n) cross i
    have q := (t.label (sub _ (Q.get_mem i)) h).2.1
    change L (Q.get i) = L i0 ↔ _ at p
    revert p q
    cases L (Q.get i) <;> cases L i0 <;> simp <;> omega
  have ar : #D ≤ (P.length+1+Q.length)/2 := by
    rw [← card_range ((P.length+1+Q.length)/2)]
    apply card_le_card_of_injOn (fun z => shift z/2)
    · rintro ⟨i,j⟩ e
      have u := (t.label (sub _ (Q.get_mem i)) (mem_sigma.mp e).2).1
      change j ≤ _ at u
      apply mem_range.mpr
      change (j+(Q.length-1-i.val))/2 < _
      have := t.len
      by_cases ev : Q.length%2=0
      · have m := (same i j (mem_sigma.mp e).2).mpr (flag ev)
        omega
      omega
    · rintro ⟨i,j⟩ e ⟨k,l⟩ f eq
      have a : j ∈ hits c g L P x (Q.get i) := (mem_sigma.mp e).2
      have b : l ∈ hits c g L P x (Q.get k) := (mem_sigma.mp f).2
      have p := same i j a
      have q := same k l b
      change (j+(Q.length-1-i.val))/2=(l+(Q.length-1-k.val))/2 at eq
      have u : j+k.val=l+i.val := by
        by_cases r : L i0=true
        · have := p.mpr r;have := q.mpr r
          omega
        · have := mt p.mp r;have := mt q.mp r
          omega
      rcases lt_trichotomy i.val k.val with r|r|r
      · exact False.elim (t.splice sub nd chain r u.symm a b)
      · have ik : i=k := Fin.ext r
        subst k; rw [show j=l by omega]
      · exact False.elim (t.splice sub nd chain r u b a)
  rw [size] at ar;omega
theorem shifts (sub : ∀ y ∈ Q, y ∈ exterior B P)
    (nd : Q.Nodup) (chain : Q.IsChain (Green c g)) :
    2*(Q.map (wt c g P x)).sum + 1 ≤ P.length + 2 + Q.length := by
  by_cases n : Q=[]
  · simp [n]
  by_cases flag : Q.length%2=0 → L (Q.head n)=true
  · exact t.oriented sub nd chain n flag
  push Not at flag
  have cross : Q.IsChain (fun i j => L i ≠ L j) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have core (y) (hy : y ∈ Q) := List.mem_toFinset.mp (mem_sdiff.mp (sub _ hy)).1
    exact t.seed.acrossCore (core _ (List.getElem_mem _)) (core _ (List.getElem_mem _))
      (fun eq => Nat.ne_of_lt (Nat.lt_succ_self i) ((List.getElem_inj nd).mp eq))
      (List.isChain_iff_getElem.mp chain i hi)
  have r : Q.reverse ≠ [] := by simpa using n
  have p : L (Q.reverse.head r)=true := by
    have pos := List.length_pos_of_ne_nil n
    have z := parity (List.head?_eq_some_head n) cross ⟨Q.length-1,by omega⟩
    rw [List.head_reverse,List.getLast_eq_getElem]
    have k := flag.1
    have ne : L Q[Q.length-1] ≠ L (Q.head n) := fun e => by have := z.mp e;simp at this;omega
    have e := flag.2
    revert ne e
    cases L Q[Q.length-1] <;> cases L (Q.head n) <;> simp
  have s := t.oriented (Q:=Q.reverse) (fun _ m => sub _ (List.mem_reverse.mp m))
    (List.nodup_reverse.mpr nd)
    (List.isChain_reverse.mpr (chain.imp fun i j e => (c.symmetric j i).trans e)) r (fun _ => p)
  rwa [List.map_reverse,List.sum_reverse,List.length_reverse] at s
end Trial
namespace Dual
open PPDC.Dual
variable {V : Type} [DecidableEq V] (a : V → Nat)
def tariff : PPDC.Dual.Price V where
  b x := (a x : Int)-1
  e x y := (a x : Int)+a y-1
  symm _ _ := by omega
omit [DecidableEq V] in
theorem listValue (p : List V) (ne : p ≠ []) :
    value (tariff a) p = 2 * ((p.map a).sum : Int) - p.length - 1 := by
  induction p with
  | nil => contradiction
  | cons u p ih =>
    cases p with
    | nil => simp [value,PPDC.Dual.links,term,tariff];omega
    | cons v r =>
      specialize ih (by simp)
      unfold value at ih ⊢
      rw [PPDC.Dual.links]
      simp only [List.head?_cons,List.getLast?_cons_cons,term,Option.elim_some,
        tariff,List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons] at ih ⊢
      omega
def rebate : PPDC.Dual.Price V where
  b x := (↑(a x - 1) : Int)
  e := (tariff a).e
  symm := (tariff a).symm
omit [DecidableEq V] in
theorem trim (u : V) (q : List V) (zero : a u=0) :
    value (rebate a) (u::q) ≤ value (rebate a) q := by
  cases q with
  | nil => simp [value,term,rebate,tariff,PPDC.Dual.links,zero]
  | cons v q =>
    unfold value
    rw [PPDC.Dual.links]
    simp only [List.head?_cons,List.getLast?_cons_cons,term,Option.elim_some,
      rebate,tariff,zero]
    omega
omit [DecidableEq V] in
theorem capValue (G : SimpleGraph V) (l : Nat)
    (cost : ∀ p : List V, p.Nodup → p.IsChain G.Adj →
      2*(p.map a).sum+1 ≤ l+2+p.length) :
    capped (rebate a) G l := by
  intro p nd ch
  induction h : p.length using Nat.strong_induction_on generalizing p with
  | h m ih =>
    have step (r : List V) (le : r.length<p.length) (n : r.Nodup) (c : r.IsChain G.Adj) :=
      ih r.length (by omega) r n c rfl
    cases p with
    | nil => simp [value,term,PPDC.Dual.links]
    | cons u q =>
      by_cases z : a u=0
      · exact (trim a u q z).trans (step q (by simp) nd.of_cons ch.tail)
      let p := u::q
      have nz : p ≠ [] := by simp [p]
      let v := p.getLast nz
      obtain ⟨r,hr⟩ := List.head?_eq_some_iff.mp
        (show p.reverse.head?=some v by rw [List.head?_reverse,List.getLast?_eq_some_getLast nz])
      by_cases y : a v=0
      · have nc : p.reverse.IsChain G.Adj := List.isChain_reverse.mpr (ch.imp fun _ _ e => e.symm)
        have nn := List.nodup_reverse.mpr nd
        change p.reverse.Nodup at nn
        rw [hr] at nc nn
        have le := congrArg List.length hr
        simp only [List.length_reverse,List.length_cons,p] at le
        rw [← value_reverse]
        change value _ p.reverse ≤ _
        rw [hr]
        exact (trim a v r y).trans (step r (by rw [List.length_cons];omega) nn.of_cons nc.tail)
      have change' : value (rebate a) p = value (tariff a) p := by
        unfold value
        rw [List.getLast?_eq_some_getLast nz]
        change term _ (some u) + _ + term _ (some v) = term _ (some u) + _ + term _ (some v)
        simp only [term,Option.elim_some,rebate,tariff]
        omega
      change value _ p ≤ _
      rw [change',listValue a p nz]
      have := cost p nd ch
      omega
end Dual
def bill (c : Coloring 33) (g : Color) (L : Mask 33)
    (a : Vertex 33 → Nat) (u v : Vertex 33) :=
  if L u ≠ L v ∧ c.color u v=g then a u + a v - 1 else 0
def keep (c : Coloring 33) (g : Color) (L : Mask 33) (a : Vertex 33 → Nat) (U : Group) :
    SimpleGraph U where
  Adj u v := 0 < bill c g L a u v
  symm := ⟨by
    intro u v
    unfold bill
    simp only [ne_comm (a:=L u),c.symmetric u v,Nat.add_comm (a u)]
    exact id⟩
  loopless := ⟨fun _ e => by simp [bill] at e⟩
instance keepDec (c : Coloring 33) (g : Color) (L : Mask 33) (a : Vertex 33 → Nat)
    (U : Group) : DecidableRel (keep c g L a U).Adj :=
  fun u v => inferInstanceAs (Decidable (0 < bill c g L a u v))
namespace Trial
variable (t : Trial c g B L R x a d P)
include t
open PPDC.Dual in
theorem paid :
    let U := exterior B P
    let f := wt c g P x
    2*(∑ z ∈ U, (f z - 1)) + (∑ z ∈ U, ∑ y ∈ U, bill c g L f z y) ≤
      P.length * #U := by
  intro U f
  let G := keep c g L f U
  let A := fun u : U => f u
  have cap : capped (Dual.rebate A) G P.length := by
    apply Dual.capValue
    intro Q nd ch
    have sub (y) (hy : y ∈ Q.map Subtype.val) : y ∈ exterior B P := by
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact v.property
    have chain : (Q.map Subtype.val).IsChain (Green c g) := by
      rw [List.isChain_map]
      apply ch.imp
      intro i j e
      change 0 < bill c g L f i j at e
      unfold bill at e;split at e
      · exact ‹_ ∧ _›.2
      · omega
    have ss := t.shifts sub (nd.map Subtype.val_injective) chain
    rw [List.map_map,List.length_map] at ss
    exact ss
  have edge (u v : U) :
      (if G.Adj u v then (Dual.rebate A).e u v else 0) = (bill c g L f u v : Int) := by
    change (if 0 < bill c g L f u v then ((f u : Int)+f v-1) else 0) = _
    unfold bill;split_ifs <;> omega
  have d := dual_bound (Dual.rebate A) G _ cap
  unfold score at d
  simp_rw [edge] at d
  rw [Fintype.card_coe] at d
  have first : (∑ z ∈ U, (f z-1)) = ∑ z : U, (A z-1) := sum_subtype U (fun _ => Iff.rfl) _
  have second : (∑ z ∈ U, ∑ y ∈ U, bill c g L f z y) =
      ∑ z : U, ∑ y : U, bill c g L f z y := by
    rw [sum_subtype U (p:=fun z => z ∈ U) (fun _ => Iff.rfl)]
    exact sum_congr rfl fun z _ => sum_subtype U (fun _ => Iff.rfl) _
  rw [first,second]
  simp only [Dual.rebate,← mul_sum] at d
  exact_mod_cast d
end Trial
def happy (f : Vertex 33 → Nat) (U : Group) := U.filter fun y => 0 < f y
def deg (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) (i : Vertex 33) :=
  ∑ j ∈ U, arc c g L i j
def loss (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) :=
  ∑ i ∈ U, (4-deg c g L U i)
theorem billSum (U : Group) (c : Coloring 33) (g : Color) (L : Mask 33)
    (f : Vertex 33 → Nat) :
    (∑ z ∈ U, ∑ y ∈ U, bill c g L f z y) =
      2*(∑ z ∈ U, (f z - 1)*deg c g L U z) +
      links c g L (happy f U) (happy f U) := by
  let w := fun z t => (f z - 1)*arc c g L z t
  let b := fun z t => if 0 < f z then if 0 < f t then arc c g L z t else 0 else 0
  have val : ∀ z t, bill c g L f z t = w z t + w t z + b z t := by
    intro z t
    unfold w b
    rw [arcSym c g L t z]
    unfold bill arc
    split_ifs <;> simp <;> omega
  have e : (∑ z ∈ U, ∑ t ∈ U, b z t) = links c g L (happy f U) (happy f U) := by
    simp only [links,happy,Finset.sum_filter,b,Finset.sum_ite_irrel,Finset.sum_const_zero]
  have j : (∑ z ∈ U, ∑ t ∈ U, w t z) = ∑ z ∈ U, ∑ t ∈ U, w z t := Finset.sum_comm
  have k : (∑ z ∈ U, ∑ t ∈ U, w z t) =
      ∑ z ∈ U, (f z - 1)*deg c g L U z := by
    simp only [w,deg,Finset.mul_sum]
  simp only [val,Finset.sum_add_distrib]
  rw [e,j,k,two_mul]
def hot (c : Coloring 33) (g : Color) (B L : Mask 33) (x : Vertex 33)
    (P : List (Vertex 33)) (b : Bool) := shore (happy (wt c g P x) (exterior B P)) L b
def ice (c : Coloring 33) (g : Color) (B L : Mask 33) (x : Vertex 33)
    (P : List (Vertex 33)) (b : Bool) :=
  shore ((exterior B P).filter fun z => ¬0 < wt c g P x z) L b
namespace Trial
variable (t : Trial c g B L R x a d P)
include t
theorem charge :
    let U := exterior B P
    let X := hot c g B L x P true
    let Y := hot c g B L x P false
    let A := ∑ z ∈ U, count c g P z
    let J := ∑ z ∈ U, extra c g x z
    5*(A+J) + links c g L X Y ≤ P.length/2 * (#U+loss c g L U) + 5*(#X+#Y) := by
  intro U X Y A J
  let f := wt c g P x
  let V := happy f U
  let h := P.length/2
  have cap (i) (hi : i ∈ U) : f i-1 ≤ h := by
    have d := t.seed.countBound hi
    have l := t.len
    unfold f wt extra h
    unfold Seed.threshold at d
    split at d <;> split <;> omega
  have pointwise (i) (hi : i ∈ U) :
      5*(f i-1) ≤ (f i-1) + (f i-1)*deg c g L U i + h*(4-deg c g L U i) := by
    have m := Nat.mul_le_mul_right (4-deg c g L U i) (cap i hi)
    have n := Nat.mul_le_mul_left (f i-1) (show 4 ≤ deg c g L U i + (4-deg c g L U i) by omega)
    rw [Nat.mul_add] at n
    omega
  have sum := sum_le_sum pointwise
  simp only [sum_add_distrib,← mul_sum] at sum
  have ids : (∑ i ∈ U, (f i-1)) + (#X+#Y) = A+J := by
    have eq : #V = #X+#Y := by
      obtain ⟨ap,u⟩ := splitShore V L
      exact (congrArg Finset.card u.symm).trans (card_union_of_disjoint ap)
    rw [←eq]
    unfold V happy A J
    rw [card_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold f wt;split <;> omega
  have paid' := t.paid
  dsimp only at paid'
  rw [billSum] at paid'
  have cuts : links c g L V V=2*links c g L X Y := acrossSum c g L V
  change 2*(∑ z ∈ U, (f z-1)) +
    (2*(∑ z ∈ U,(f z-1)*deg c g L U z) + links c g L V V) ≤ P.length * #U at paid'
  have len : P.length=2*h := by have := t.len;unfold h;omega
  rw [len,Nat.mul_assoc] at paid'
  change _ ≤ h*(#U + _) + _
  unfold loss
  rw [Nat.mul_add h]
  omega
theorem eraseBound {U : Group} (inc : U ⊆ (verts B).toFinset) (lt : #U < size B) :
    4*size B + 1 + e c g (restrict U) ≤ e c g B + 4*#U := by
  let K := (verts B).toFinset \ U
  have sep : Apart (restrict U) (restrict K) := fun _ m =>
    decide_eq_false fun h => (mem_sdiff.mp h).2 (of_decide_eq_true m)
  have eq : join (restrict U) (restrict K) = B := by
    have b := union_sdiff_of_subset inc
    funext i
    have iff := Finset.ext_iff.mp b i
    simp only [join,Detour.restrict,K]
    apply Bool.eq_iff_iff.mpr
    simp at iff ⊢;tauto
  have sz := size_join sep
  rw [eq,sizeRestrict] at sz
  have opt := t.seed.core.opt
  rw [←eq] at opt
  have bound := bip_deletion opt sep (by omega)
  have total := e_join c g sep
  rw [eq] at total
  omega
theorem totals :
    let U := exterior B P
    let A := ∑ z ∈ U, count c g P z
    let J := ∑ z ∈ U, extra c g x z
    let C := e c g (restrict P.toFinset)
    let V := links c g L (shore U L true) (shore U L false)
    P.length + #U = size B ∧ e c g B = C+A+V ∧
    4*P.length+1+loss c g L U ≤ C+A ∧
    contacts c x g (verts B) = J+contacts c x g P := by
  intro U A J C V
  let W := P.toFinset
  have sub : W ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (t.seed.sub (List.mem_toFinset.mp m))
  have us : U ⊆ (verts B).toFinset := Finset.sdiff_subset
  have ap : Disjoint U W := Finset.sdiff_disjoint
  have sep : Apart (restrict U) (restrict W) := fun _ m =>
    decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  have eq : join (restrict U) (restrict W) = B := by
    funext i
    cases h : B i <;> by_cases m : i ∈ P
    · exact False.elim (Bool.false_ne_true (h.symm.trans (mem_verts.mp (t.seed.sub m))))
    all_goals simp [join,Detour.restrict,U,W,exterior,h,m]
  have len : size (restrict W) = P.length := (sizeRestrict _).trans
    (List.toFinset_card_of_nodup t.seed.nd)
  have sizeEq := size_join sep
  rw [eq,len,sizeRestrict] at sizeEq
  have cutEq : cut c g (restrict U) (restrict W) = A := by
    rw [t.seed.cutLinks ap us sub]
    apply Finset.sum_congr rfl
    intro i m
    rw [pathCount c g i t.seed.nd]
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,
      fun p => ⟨p.1,t.seed.acrossCore (List.mem_toFinset.mp (us m)) (List.mem_toFinset.mp (sub p.1))
        (fun h => Finset.disjoint_left.mp ap m (h.symm ▸ p.1)) p.2,p.2⟩⟩
  have total := e_join c g sep
  rw [eq,t.seed.induced us,cutEq] at total
  change e c g B = V+C+A at total
  refine ⟨by omega,by omega,?_,?_⟩
  · let Z := U.filter fun i => deg c g L U i < 4
    let T := U \ Z
    have zs : Z ⊆ U := filter_subset ..
    have ts : T ⊆ U := sdiff_subset
    have lengths : #T + #Z=#U := card_sdiff_add_card_eq_card zs
    have q := t.len
    have cut := t.eraseBound (ts.trans us) (by omega)
    have id : loss c g L U + links c g L Z U = 4*#Z := by
      have small : (∑ i ∈ Z, (4-deg c g L U i)) = loss c g L U := by
        apply sum_subset zs
        intro i hi hn
        exact Nat.sub_eq_zero_of_le (le_of_not_gt fun e => hn (mem_filter.mpr ⟨hi,e⟩))
      rw [← small,Nat.mul_comm 4,← Nat.nsmul_eq_mul,←sum_const]
      unfold links
      rw [←sum_add_distrib]
      exact sum_congr rfl fun i hi => Nat.sub_add_cancel (Nat.le_of_lt (mem_filter.mp hi).2)
    have dis : Disjoint Z T := disjoint_sdiff
    have un : Z ∪ T=U := union_sdiff_of_subset zs
    have whole := linksSplit c g L dis
    rw [un,acrossSum c g L U,acrossSum c g L T,←t.seed.induced (ts.trans us)] at whole
    have eqz := linksAdd c g L dis Z
    rw [un,linksSym c g L U Z,linksSym c g L T Z] at eqz
    unfold V at *
    omega
  · have cnt (D : List (Vertex 33)) (nd : D.Nodup) :
        contacts c x g D = ∑ z ∈ D.toFinset, extra c g x z := by
      unfold contacts
      rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (nd.filter _),
        List.toFinset_filter,card_filter]
      exact sum_congr rfl fun i _ => by simp [extra,c.symmetric x i]
    rw [cnt _ (distinctVerts _),cnt _ t.seed.nd,← sdiff_union_of_subset sub]
    exact sum_union ap
end Trial
end Erdos556.Nine.Large
end

-- NineLargePrice
section
namespace Erdos556.Nine.Large.Price
namespace Budget
def dim (h b : Nat) := 33-b-2*h
def lim (h X Y : Nat) := if h=2 then 4 else if 4≤X ∧ 4≤Y then 3 else 2
def offset (h X : Nat) := min (5-h) (X-1)
def ceiling (w q : Nat) := if w ≤ 2*q then q*(w-q) else w*w/4
def iceCap (h b X Y : Nat) :=
  let p := offset h X
  let q := offset h Y
  let w := dim h b-p-q
  ceiling w (max (X-p) (Y-q)) - (X-p)*(Y-q)
def posCap (h X Y : Nat) := min (X*(Y-(5-h))) (Y*(X-(5-h)))
def raw (h b X Y : Nat) :=
  h*dim h b + 5*(X+Y+h*h+lim h X Y) - 5*(8*h+1)
def augmented (h b X Y : Nat) :=
  raw h b X Y + (5-h-1)*posCap h X Y
def demand (h b X Y : Nat) := 175-8*h-b*(b-1)/2-iceCap h b X Y
def base (b : Nat) := if b=1 then 12 else 5
def maxD (h b X Y : Nat) :=
  (augmented h b X Y - (5-h)*(4*dim h b - iceCap h b X Y))/5
def screen (h b X Y : Nat) :=
  let r := 5-h
  let k := demand h b X Y
  let Q := augmented h b X Y
  let R := raw h b X Y
  decide (r*k + (5-r*b)*base b > Q + (r*b-5)*maxD h b X Y ∨
    (b≤5 ∧ k + (5-b)*base b > R))
def check (h b X Y : Nat) :=
  if 5-h ≤ X ∧ 5-h ≤ Y ∧ X+Y ≤ dim h b then screen h b X Y else true
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
theorem checked : ∀ h : Fin 2, ∀ b : Fin 6, ∀ X Y : Fin 17,
    check (h.val+2) (b.val+1) X.val Y.val = true := by
  decide +kernel
theorem sq (i j : Nat) : 4*(i*j) ≤ (i+j)*(i+j) := by
  rcases Nat.le_total i j with t|t
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w i]
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w j]
    omega
theorem ceiling_bound {i j q : Nat} (low : q ≤ max i j) :
    i*j ≤ ceiling (i+j) q := by
  unfold ceiling
  split
  · rcases le_max_iff.mp low with left|right
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le left
      have u := Nat.mul_le_mul_left r (show j ≤ q by omega)
      rw [show q+r+j-q=r+j by omega,Nat.add_mul,Nat.mul_add,Nat.mul_comm q r];omega
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le right
      have u := Nat.mul_le_mul_right r (show i ≤ q by omega)
      rw [show i+(q+r)-q=i+r by omega,Nat.mul_add,Nat.mul_add,Nat.mul_comm q i];omega
  have := sq i j;omega
theorem fringe {h b X Y u v Z : Nat} (length : X+u+Y+v=dim h b)
    (cap : Z ≤ u*v+u*(Y-offset h Y)+(X-offset h X)*v) :
    Z ≤ iceCap h b X Y := by
  let p := X-offset h X
  let q := Y-offset h Y
  have d : dim h b-offset h X-offset h Y=(u+p)+(v+q) := by
    unfold p q offset;omega
  have bound := ceiling_bound (i:=u+p) (j:=v+q)
    (show max p q ≤ max (u+p) (v+q) by omega)
  unfold iceCap
  dsimp only
  rw [d]
  change Z ≤ ceiling _ (max p q)-p*q
  change Z ≤ u*v+u*q+p*v at cap
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at bound
  omega
theorem impossible {h b X Y d E W Z : Nat}
    (hlo : 2 ≤ h) (hhi : h ≤ 3) (blo : 1 ≤ b) (bhi : b ≤ 6)
    (xl : 5-h ≤ X) (yl : 5-h ≤ Y) (xu : X≤16) (yu : Y≤16)
    (size : X+Y ≤ dim h b) (dl : base b ≤ d)
    (hot : E ≤ posCap h X Y) (cold : Z ≤ iceCap h b X Y)
    (profit : 4*dim h b ≤ E+W+Z)
    (total : 175 ≤ 8*h + b*(b-1)/2 + E+W+Z + b*d)
    (paid : 5*d + (5-h)*W + E ≤ raw h b X Y) : False := by
  have test : check h b X Y=true := by
    have c := checked ⟨h-2,by omega⟩ ⟨b-1,by omega⟩ ⟨X,by omega⟩ ⟨Y,by omega⟩
    change check (h-2+2) (b-1+1) X Y = true at c
    rwa [Nat.sub_add_cancel hlo,Nat.sub_add_cancel blo] at c
  unfold check screen at test
  rw [if_pos ⟨xl,yl,size⟩] at test
  simp only [decide_eq_true_eq] at test
  let r := 5-h
  let K := demand h b X Y
  have need : K ≤ E+W+b*d := by unfold K demand;omega
  have aug : 5*d+r*(E+W) ≤ augmented h b X Y := by
    have t := Nat.mul_le_mul_left (r-1) hot
    unfold augmented
    rw [Nat.mul_add,show r*E=(r-1)*E+E by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1≤r by unfold r;omega)]]
    change 5*d+r*W+E ≤ _ at paid
    change _ ≤ raw h b X Y+(r-1)*posCap h X Y
    omega
  have high : d ≤ maxD h b X Y := by
    have e := Nat.mul_le_mul_left r (show 4*dim h b-iceCap h b X Y ≤ E+W by omega)
    change d ≤ (augmented h b X Y-r*(4*dim h b-iceCap h b X Y))/5
    omega
  rcases test with p|⟨small,p⟩
  · have l := Nat.mul_le_mul_left r need
    rw [Nat.mul_add,←Nat.mul_assoc r b d] at l
    have u := Nat.mul_le_mul_left (r*b-5) high
    have v := Nat.mul_le_mul_left (5-r*b) dl
    have eq : (r*b-5)*d + 5*d = (5-r*b)*d + r*b*d := by
      rw [← Nat.add_mul,← Nat.add_mul,show r*b-5+5=5-r*b+r*b by omega]
    change r*K + (5-r*b)*base b > augmented h b X Y+(r*b-5)*maxD h b X Y at p
    omega
  · have w := Nat.mul_le_mul_right W (show 1 ≤ 5-h by omega)
    rw [Nat.one_mul] at w
    have e := Nat.mul_le_mul_left (5-b) dl
    have eq : (5-b)*d+b*d=5*d := by rw [← Nat.add_mul,Nat.sub_add_cancel small]
    unfold K at need
    omega
end Budget
end Erdos556.Nine.Large.Price
namespace Erdos556.Nine.Large
open Core Repair Detour Finset
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
    {P : List (Vertex 33)} {x a d u v z : Vertex 33} {b : Bool}
def seen (c : Coloring 33) (g : Color) (B L : Mask 33)
    (x : Vertex 33) (P : List (Vertex 33)) (z : Vertex 33) (b : Bool) :=
  (hot c g B L x P b).filter fun y => c.color z y=g
theorem active_hot : active c g B L P b ⊆ hot c g B L x P b := by
  intro y hy
  obtain ⟨m,k⟩ := mem_filter.mp hy
  obtain ⟨e,p⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨e,Nat.lt_add_right _ p⟩,k⟩
theorem seenMem (m : u ∈ seen c g B L x P z b) (lz : L z = !b) :
    u ∈ exterior B P ∧ L u=b ∧ c.color z u=g ∧ u≠z ∧ 0 < wt c g P x u := by
  obtain ⟨a,e⟩ := mem_filter.mp m
  obtain ⟨r,k⟩ := mem_filter.mp a
  obtain ⟨s,w⟩ := mem_filter.mp r
  refine ⟨s,k,e,?_,w⟩
  rintro rfl
  rw [k] at lz
  cases b <;> simp at lz
namespace Trial
variable (t : Trial c g B L R x a d P)
include t
theorem floor (b : Bool) : 5-P.length/2 ≤ #(hot c g B L x P b) := by
  have l := t.len
  have f := (t.seed.activeFloor b).trans (card_le_card (active_hot (x:=x)))
  unfold need Detour.Price.r Detour.Price.y Detour.Price.h Detour.Price.H at f
  split at f <;> omega
theorem bound (avoid : ¬ HasMonoCycle c 9) (b : Bool) : #(hot c g B L x P b) ≤ 16 := by
  let T := if b then L else R
  have sub : hot c g B L x P b ⊆ (verts T).toFinset := by
    intro i hi
    obtain ⟨m,l⟩ := mem_filter.mp hi
    have e := (mem_sdiff.mp (mem_filter.mp m).1).1
    have s := mem_verts.mp (List.mem_toFinset.mp e)
    rw [← t.seed.core.union] at s
    exact List.mem_toFinset.mpr (mem_verts.mpr (by cases b <;> simp_all only
      [T,join,Bool.or_eq_true,Bool.false_eq_true,false_or,if_false,if_true]))
  have h := card_le_card sub
  rw [List.toFinset_card_of_nodup (distinctVerts _),verts_length] at h
  obtain ⟨p,q,_⟩ := t.seed.core.sizeBounds avoid (even14OfAvoid avoid)
  unfold T at h;split at h <;> omega
theorem supply
    (ovr : #(hot c g B L x P b) < #(seen c g B L x P z b) + (5-P.length/2))
    (i : Nat) (pos : 1 ≤ i) (hi : i ≤ P.length) (side : b=true ↔ i%2=0) :
    ∃ y ∈ seen c g B L x P z b, i ∈ hits c g L P x y := by
  let j : Fin P.length := ⟨i-1,by omega⟩
  have k : L (P.get j)= !b := by
    have a := t.seed.atLabel j
    change _ ↔ (i-1)%2=0 at a
    revert a side
    cases L (P.get j) <;> cases b <;> simp <;> omega
  let A := hot c g B L x P b
  let D := seen c g B L x P z b
  have le : D ⊆ A := filter_subset ..
  have e := card_sdiff_add_card_eq_card le
  by_contra! bad
  have sub : (active c g B L P b).filter (fun y => j ∈ labels c g P y) ⊆ A \ D := by
    intro y my
    obtain ⟨p,h⟩ := mem_filter.mp my
    exact mem_sdiff.mpr ⟨active_hot p,fun m => bad y m
      (by rw [← show j.val+1=i from Nat.sub_add_cancel pos];exact oldHit h)⟩
  have f := (t.seed.labelFloor _ k).trans (card_le_card sub)
  have l := t.len
  change #A < #D + (5-P.length/2) at ovr
  unfold need Detour.Price.r Detour.Price.y Detour.Price.h Detour.Price.H at f
  split at f <;> omega
theorem pair (mu : u ∈ exterior B P) (mv : v ∈ exterior B P)
    (ne : u≠v) (e : c.color u v=g)
    {i j : Nat} (a : i ∈ hits c g L P x u) (b : j ∈ hits c g L P x v)
    (next : i+1=j) : False := by
  exact t.splice (Q:=[u,v]) (by simp [mu,mv]) (by simp [ne]) (by simp [Green,e])
    (i:=⟨0,by simp⟩) (j:=⟨1,by simp⟩) (r:=i) (s:=j) (by simp) (by simpa using next.symm) a b
theorem distant (mz : z ∈ exterior B P) (lz : L z = !b)
    (mu : u ∈ seen c g B L x P z b) (mv : v ∈ seen c g B L x P z b)
    {i j : Nat} (a : i ∈ hits c g L P x u) (p : j ∈ hits c g L P x v)
    (next : i+2=j) : u=v := by
  obtain ⟨ou,_,zu,nu,_⟩ := seenMem mu lz
  obtain ⟨ov,_,zv,nv,_⟩ := seenMem mv lz
  by_contra ne
  exact t.splice (Q:=[u,z,v]) (by simp [ou,ov,mz]) (by simp [ne,nu,nv.symm])
    (by simp [Green,(c.symmetric u z).trans zu,zv])
    (i:=⟨0,by simp⟩) (j:=⟨2,by simp⟩) (r:=i) (s:=j) (by simp) (by simpa using next.symm) a p
theorem overfull (mz : z ∈ exterior B P) (lz : L z = !b)
    (ovr : #(hot c g B L x P b) < #(seen c g B L x P z b) + (5-P.length/2)) :
    wt c g P x z=0 ∧ #(seen c g B L x P z b) ≤ 1 := by
  have l := t.len
  constructor
  · by_contra! nz
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < #(hits c g L P x z) by rw [hitCard];omega)
    obtain ⟨u,s,_⟩ := t.label mz m
    rw [lz] at s
    let j := if i < P.length then i+1 else i-1
    have step : i+1=j ∨ j+1=i := by unfold j;split <;> omega
    have side : b=true ↔ j%2=0 := by revert s;cases b <;> simp <;> omega
    obtain ⟨y,my,p⟩ := t.supply ovr j (by unfold j;split <;> omega) (by unfold j;split <;> omega) side
    obtain ⟨oy,_,zy,ne,_⟩ := seenMem my lz
    rcases step with e|e
    · exact t.pair mz oy ne.symm zy m p e
    exact t.pair oy mz ne ((c.symmetric _ _).trans zy) p m e
  let i := if b then 2 else 1
  have step : b=true ↔ i%2=0 := by cases b <;> simp [i]
  have low : 1 ≤ i ∧ i ≤ 2 := by unfold i;split <;> omega
  obtain ⟨u,mu,ui⟩ := t.supply ovr i low.1 (by omega) step
  obtain ⟨v,mv,vi⟩ := t.supply ovr (i+2) (by omega) (by omega) (by cases b <;> simp [i])
  have uv := t.distant mz lz mu mv ui vi rfl
  subst v
  have eq (y) (my : y ∈ seen c g B L x P z b) : y=u := by
    obtain ⟨oy,sy,_,_,w⟩ := seenMem my lz
    obtain ⟨j,jm⟩ := card_pos.mp (show 0 < #(hits c g L P x y) by rwa [hitCard])
    obtain ⟨upper,p,_⟩ := t.label oy jm
    rw [sy] at p
    have div : j%2=i%2 := by revert p; cases b <;> simp [i]
    have cases : j+2=i ∨ j=i ∨ j=i+2 ∨ j=i+4 ∨ j=i+6 := by omega
    rcases cases with e|e|e|e|e
    · exact t.distant mz lz my mu jm ui e
    · exact t.distant mz lz my mu jm vi (by omega)
    · exact (t.distant mz lz mu my ui jm e.symm).symm
    · exact (t.distant mz lz mu my vi jm (by omega)).symm
    obtain ⟨r,mr,ri⟩ := t.supply ovr (i+4) (by omega) (by omega) (by cases b <;> simp [i])
    exact (t.distant mz lz mr my ri jm (by omega)).symm.trans
      (t.distant mz lz mu mr vi ri (by omega)).symm
  exact card_le_one.mpr fun y my w mw => (eq _ my).trans (eq _ mw).symm
open Price
theorem unavailable (mz : z ∈ exterior B P) (lz : L z = !b) :
    let X := #(hot c g B L x P b)
    let h := P.length/2
    let taps := ∑ w ∈ hot c g B L x P b, arc c g L z w
    taps ≤ X - Budget.offset h X ∧ (0 < wt c g P x z → taps ≤ X-(5-h)) := by
  intro X h taps
  have le : taps ≤ #(seen c g B L x P z b) := by
    unfold taps
    simp only [arc,sum_boole,Nat.cast_id]
    apply card_le_card
    intro w m
    obtain ⟨u,_,k⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨u,k⟩
  unfold Budget.offset
  by_cases ovr : X < #(seen c g B L x P z b) + (5-h)
  · obtain ⟨zero,one⟩ := t.overfull mz lz ovr
    have low : 1 ≤ X := by
      have f := t.floor b
      have l := t.len
      unfold X; omega
    omega
  omega
theorem between (b : Bool) :
    let F := hot c g B L x P
    links c g L (F (!b)) (F b) ≤ #(F (!b)) * (#(F b) - (5-P.length/2)) := by
  intro F
  unfold links
  rw [←smul_eq_mul]
  apply sum_le_card_nsmul
  intro z m
  obtain ⟨a,l⟩ := mem_filter.mp m
  obtain ⟨mz,p⟩ := mem_filter.mp a
  exact (t.unavailable mz l).2 p
theorem fringe (b : Bool) :
    let X := hot c g B L x P b
    let Z := ice c g B L x P (!b)
    links c g L Z X ≤ #Z * (#X - Budget.offset (P.length/2) #X) := by
  intro X Z
  unfold links
  rw [←smul_eq_mul]
  apply sum_le_card_nsmul
  intro z m
  obtain ⟨a,l⟩ := mem_filter.mp m
  exact (t.unavailable (mem_filter.mp a).1 l).1
omit t in
private theorem partition (c : Coloring 33) (g : Color) (B L : Mask 33)
    (x : Vertex 33) (P : List (Vertex 33)) (b : Bool) :
    Disjoint (hot c g B L x P b) (ice c g B L x P b) ∧
    hot c g B L x P b ∪ ice c g B L x P b = shore (exterior B P) L b := by
  constructor
  · apply disjoint_left.mpr
    intro i m n
    exact (mem_filter.mp (mem_filter.mp n).1).2 (mem_filter.mp (mem_filter.mp m).1).2
  · ext i
    by_cases h : 0 < wt c g P x i <;> simp [hot,ice,happy,shore,h] <;> grind
theorem cap : e c g (restrict P.toFinset) ≤ P.length/2 * (P.length/2) := by
  have sub : P.toFinset ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (t.seed.sub (List.mem_toFinset.mp m))
  rw [t.seed.induced sub,linksSym]
  have l := t.len
  have k := (linkCap c g L _ _).trans
    (Nat.mul_le_mul (t.seed.shoreBound false) (t.seed.shoreBound true))
  rcases l with h|h <;> rw [h] at k ⊢ <;> exact k
omit t in
private theorem balance {h b X Y d E A C J s D : Nat} (hh : h ≤ 3)
    (eq : d=J+s) (pr : 8*h+1+D ≤ C+A)
    (cap : C+s ≤ h*h+Budget.lim h X Y)
    (ch : 5*(A+J)+E ≤ h*(Budget.dim h b+D)+5*(X+Y)) :
    5*d+(5-h)*(C+A-(8*h+1))+E ≤ Budget.raw h b X Y := by
  let W := C+A-(8*h+1)
  have m := Nat.mul_le_mul_left h (show D ≤ W by unfold W;omega)
  have n := Nat.mul_le_mul_right W (show h≤5 by omega)
  change 5*d+(5-h)*W+E ≤ _
  rw [Nat.sub_mul]
  rw [Nat.mul_add h] at ch
  unfold Budget.raw
  have e : W+8*h+1=C+A := by unfold W;omega
  omega
theorem residual (avoid : ¬ HasMonoCycle c 9) (big : 27 ≤ size B)
    (five : 5 ≤ contacts c x g (verts B))
    (twelve : size B=32 → 12 ≤ contacts c x g (verts B))
    (mass : 352 ≤ 2*e c g B + 2*size (Nine.outside B)*contacts c x g (verts B) +
      size (Nine.outside B)*(size (Nine.outside B)-1)) :
    let C := e c g (restrict P.toFinset)
    let s := contacts c x g P
    P.length=6 ∧ 12 ≤ C+s ∧
      (4 ≤ #(hot c g B L x P true) → 4 ≤ #(hot c g B L x P false) → 13 ≤ C+s) := by
  intro C s
  let U := exterior B P
  let X := hot c g B L x P true
  let Y := hot c g B L x P false
  let D := ice c g B L x P true
  let F := ice c g B L x P false
  let Z := links c g L D F + links c g L D Y + links c g L F X
  let E := links c g L X Y
  let A := ∑ z ∈ U, count c g P z
  let J := ∑ z ∈ U, extra c g x z
  let W := C+A-(8*(P.length/2)+1)
  let b := size (Nine.outside B)
  let h := P.length/2
  let n := contacts c x g (verts B)
  obtain ⟨dx,l⟩ : Disjoint X D ∧ X ∪ D = shore U L true := partition _ _ _ _ _ _ _
  obtain ⟨fy,r⟩ : Disjoint Y F ∧ Y ∪ F = shore U L false := partition _ _ _ _ _ _ _
  have parts : #U = #X + #D + #Y + #F := by
    obtain ⟨ap,eq⟩ := splitShore U L
    have len := card_union_of_disjoint ap
    rw [eq,←l,←r,card_union_of_disjoint dx,card_union_of_disjoint fy] at len
    omega
  have ed : links c g L (shore U L true) (shore U L false) = E + Z := by
    rw [←l,←r,linksAdd _ _ _ dx,linksSym _ _ _ X (Y ∪ F),linksSym _ _ _ D (Y ∪ F),
      linksAdd _ _ _ fy,linksAdd _ _ _ fy,linksSym _ _ _ Y X,linksSym _ _ _ Y D,
      linksSym _ _ _ F D]
    unfold E Z
    omega
  obtain ⟨order,tot,margin,contact⟩ := t.totals
  change P.length+#U = size B at order
  change e c g B = C+A+links c g L (shore U L true) (shore U L false) at tot
  rw [ed] at tot
  have lng := t.len
  have upper := (t.seed.core.sizeBounds avoid (even14OfAvoid avoid)).2.2
  have sizeb : size B+b=33 := outside_count B
  have bnds : 2 ≤ h ∧ h ≤ 3 ∧ P.length=2*h := by unfold h;omega
  have dim : Budget.dim h b=#U := by unfold Budget.dim; omega
  have high : h*h+Budget.lim h #X #Y < C+s := by
    by_contra! low
    apply Budget.impossible (X:=#X) (Y:=#Y) (d:=n) (E:=E) (W:=W) (Z:=Z)
      bnds.1 bnds.2.1 (show 1 ≤ b by omega) (by omega)
      (t.floor true) (t.floor false) (t.bound avoid true) (t.bound avoid false) (by omega)
    · unfold Budget.base n
      split
      · exact twelve (by omega)
      exact five
    · apply le_min
      · exact t.between false
      · rw [show E = links c g L Y X from linksSym _ _ _ _ _]
        exact t.between true
    · apply Budget.fringe (u:=#D) (v:=#F) (by omega)
      have left : links c g L D Y ≤ #D*(#Y-Budget.offset h #Y) := t.fringe false
      have right : links c g L F X ≤ (#X-Budget.offset h #X)*#F := by
        rw [Nat.mul_comm]
        exact t.fringe true
      exact Nat.add_le_add (Nat.add_le_add (linkCap _ _ _ _ _) left) right
    · have pos := t.seed.core.strict (by omega)
      change 4*_ ≤ E+(C+A-(8*h+1))+Z
      omega
    · change 352 ≤ 2*e c g B + 2*b*n + b*(b-1) at mass
      rw [Nat.mul_assoc] at mass
      change 175 ≤ 8*h+b*(b-1)/2+E+(C+A-(8*h+1))+Z+b*n
      omega
    · apply balance (D:=loss c g L U) (A:=A) (J:=J) bnds.2.1 contact _ low
      · rw [dim];exact t.charge
      change 4*P.length+1+loss c g L U ≤ C+A at margin
      omega
  have cap : C ≤ h*h := t.cap
  have cnt : s ≤ P.length := List.countP_le_length
  change P.length=6 ∧ 12 ≤ C+s ∧ (4 ≤ #X → 4 ≤ #Y → 13 ≤ C+s)
  unfold Budget.lim at high
  rcases lng with eq|eq
  · rw [show h=2 by omega] at high cap
    rw [if_pos rfl] at high;omega
  rw [show h=3 by omega] at high
  simp only [show ¬ (3:Nat)=2 by decide,if_false] at high
  split at high <;> omega
end Trial
end Erdos556.Nine.Large
end

-- NineLargePerm
section
namespace Erdos556.Nine.Large.Trial
open Core Repair Detour
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
    {P : List (Vertex 33)} {x a d u w : Vertex 33}
namespace Reorder
private structure Choices (r : Nat → Nat → Prop) : Prop where
  pick03 : r 4 1 ∨ r 2 5 ∧ r 9 1 ∨ r 9 2 ∨ r 2 5 ∧ r 9 4 ∨ r 0 5 ∧ r 9 1 ∧ r 9 4
  pick04 : r 2 5 ∨ r 4 1 ∧ r 9 3 ∨ r 9 1 ∨ r 9 2 ∨ r 9 3 ∧ r 9 4
  pick05 : r 4 1 ∧ r 9 3 ∨ r 9 1 ∨ r 9 2 ∧ r 9 3 ∨ r 4 1 ∧ r 9 2 ∨ r 9 4
  pick14 : r 0 3 ∨ r 2 5 ∨ r 0 5 ∧ r 9 3 ∨ r 0 5 ∧ r 9 2
  pick15 : r 9 3 ∨ r 0 3 ∨ r 4 1 ∧ r 9 2 ∨ r 9 1 ∧ r 9 2 ∨ r 9 4
  pick25 : r 9 3 ∨ r 4 1 ∨ r 0 3 ∧ r 9 1 ∨ r 0 3 ∧ r 9 4 ∨ r 0 5 ∧ r 9 1 ∧ r 9 4
private theorem choices (r : Nat → Nat → Prop)
    (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Nat)
    (h₀ : b₀ ≤ 1 ∧ (r 0 3 ↔ b₀ = 1))
    (h₁ : b₁ ≤ 1 ∧ (r 0 5 ↔ b₁ = 1))
    (h₂ : b₂ ≤ 1 ∧ (r 2 5 ↔ b₂ = 1))
    (h₃ : b₃ ≤ 1 ∧ (r 4 1 ↔ b₃ = 1))
    (h₄ : b₄ ≤ 1 ∧ (r 9 1 ↔ b₄ = 1))
    (h₅ : b₅ ≤ 1 ∧ (r 9 2 ↔ b₅ = 1))
    (h₆ : b₆ ≤ 1 ∧ (r 9 3 ↔ b₆ = 1))
    (h₇ : b₇ ≤ 1 ∧ (r 9 4 ↔ b₇ = 1))
    (rich : b₀+b₁+b₂+b₃+b₄+b₅+b₆+b₇ ≥ 5)
    (good : r 0 3 ∨ r 0 5 ∨ r 2 5) : Choices r := by
  simp only [h₀.2,h₁.2,h₂.2] at good
  constructor <;> simp only [h₀.2,h₁.2,h₂.2,h₃.2,h₄.2,h₅.2,h₆.2,h₇.2] <;> omega
private structure Frame (r : Nat → Nat → Prop) (n : Nat) : Prop where
  rev : ∀ {i j}, r i j → r j i
  picks : Choices r
  e90 : r 9 0
  e01 : r 0 1
  e12 : r 1 2
  e23 : r 2 3
  e34 : r 3 4
  e45 : r 4 5
  e59 : r 5 9
  blocked : ∀ Q : List Nat, Q.Nodup → (∀ i ∈ Q, i < n) → Q.length = 8 →
    (9 :: (Q ++ [9])).IsChain r → False
variable {r : Nat → Nat → Prop} {n : Nat}
private theorem pair01 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 0) (hj : r 7 1)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,6,7,1,2,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,1,2,3,4,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.rev hi,e67,hj,h.e12,h.e23,h.e34,h.e45,h.e59⟩
private theorem pair02 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 0) (hj : r 7 2)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  refine h.blocked [0,6,8,7,2,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,8,7,2,3,4,5], j < 9) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.rev hi,e68,e87,hj,h.e23,h.e34,h.e45,h.e59⟩
private theorem pair03 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 0) (hj : r 7 3)
    (e67 : r 6 7) : False := by
  rcases h.picks.pick03 with e41|⟨e25,e91⟩|e92|⟨e25,e94⟩|⟨e05,e91,e94⟩
  · refine h.blocked [0,6,7,3,2,1,4,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,3,2,1,4,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e67,hj,h.rev h.e23,h.rev h.e12,h.rev e41,h.e45,h.e59⟩
  · refine h.blocked [0,6,7,3,4,5,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,3,4,5,2,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e67,hj,h.e34,h.e45,h.rev e25,h.rev h.e12,h.rev e91⟩
  · refine h.blocked [2,1,0,6,7,3,4,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,1,0,6,7,3,4,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.rev h.e12,h.rev h.e01,h.rev hi,e67,hj,h.e34,h.e45,h.e59⟩
  · refine h.blocked [4,3,7,6,0,1,2,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,7,6,0,1,2,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev hj,h.rev e67,hi,h.e01,h.e12,e25,h.e59⟩
  · refine h.blocked [4,5,0,6,7,3,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,5,0,6,7,3,2,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.e45,h.rev e05,h.rev hi,e67,hj,h.rev h.e23,h.rev h.e12,h.rev e91⟩
private theorem pair04 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 0) (hj : r 7 4)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  rcases h.picks.pick04 with e25|⟨e41,e93⟩|e91|e92|⟨e93,e94⟩
  · refine h.blocked [0,6,8,7,4,3,2,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,8,7,4,3,2,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e68,e87,hj,h.rev h.e34,h.rev h.e23,e25,h.e59⟩
  · refine h.blocked [0,6,8,7,4,1,2,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,8,7,4,1,2,3], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e68,e87,hj,e41,h.e12,h.e23,h.rev e93⟩
  · refine h.blocked [0,6,8,7,4,3,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,8,7,4,3,2,1], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e68,e87,hj,h.rev h.e34,h.rev h.e23,h.rev h.e12,h.rev e91⟩
  · refine h.blocked [2,1,0,6,8,7,4,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,1,0,6,8,7,4,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.rev h.e12,h.rev h.e01,h.rev hi,e68,e87,hj,h.e45,h.e59⟩
  · refine h.blocked [4,7,8,6,0,1,2,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,7,8,6,0,1,2,3], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev hj,h.rev e87,h.rev e68,hi,h.e01,h.e12,h.e23,h.rev e93⟩
private theorem pair05 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 0) (hj : r 7 5)
    (e67 : r 6 7) : False := by
  rcases h.picks.pick05 with ⟨e41,e93⟩|e91|⟨e92,e93⟩|⟨e41,e92⟩|e94
  · refine h.blocked [0,6,7,5,4,1,2,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,5,4,1,2,3], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e67,hj,h.rev h.e45,e41,h.e12,h.e23,h.rev e93⟩
  · refine h.blocked [0,6,7,5,4,3,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,5,4,3,2,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e67,hj,h.rev h.e45,h.rev h.e34,h.rev h.e23,h.rev h.e12,h.rev e91⟩
  · refine h.blocked [2,1,0,6,7,5,4,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,1,0,6,7,5,4,3], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.rev h.e12,h.rev h.e01,h.rev hi,e67,hj,h.rev h.e45,h.rev h.e34,h.rev e93⟩
  · refine h.blocked [2,3,4,1,0,6,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,3,4,1,0,6,7,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.e23,h.e34,e41,h.rev h.e01,h.rev hi,e67,hj,h.e59⟩
  · refine h.blocked [4,3,2,1,0,6,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,2,1,0,6,7,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev h.e23,h.rev h.e12,h.rev h.e01,h.rev hi,e67,hj,h.e59⟩
private theorem pair12 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 1) (hj : r 7 2)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,1,6,7,2,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,6,7,2,3,4,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.rev hi,e67,hj,h.e23,h.e34,h.e45,h.e59⟩
private theorem pair13 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 1) (hj : r 7 3)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  refine h.blocked [0,1,6,8,7,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,6,8,7,3,4,5], j < 9) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.rev hi,e68,e87,hj,h.e34,h.e45,h.e59⟩
private theorem pair14 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 1) (hj : r 7 4)
    (e67 : r 6 7) : False := by
  rcases h.picks.pick14 with e03|e25|⟨e05,e93⟩|⟨e05,e92⟩
  · refine h.blocked [0,3,2,1,6,7,4,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,3,2,1,6,7,4,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,e03,h.rev h.e23,h.rev h.e12,h.rev hi,e67,hj,h.e45,h.e59⟩
  · refine h.blocked [0,1,6,7,4,3,2,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,6,7,4,3,2,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.e01,h.rev hi,e67,hj,h.rev h.e34,h.rev h.e23,e25,h.e59⟩
  · refine h.blocked [0,5,4,7,6,1,2,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,5,4,7,6,1,2,3], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,e05,h.rev h.e45,h.rev hj,h.rev e67,hi,h.e12,h.e23,h.rev e93⟩
  · refine h.blocked [2,3,4,7,6,1,0,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,3,4,7,6,1,0,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.e23,h.e34,h.rev hj,h.rev e67,hi,h.rev h.e01,e05,h.e59⟩
private theorem pair15 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 1) (hj : r 7 5)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  rcases h.picks.pick15 with e93|e03|⟨e41,e92⟩|⟨e91,e92⟩|e94
  · refine h.blocked [0,1,6,8,7,5,4,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,6,8,7,5,4,3], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.e01,h.rev hi,e68,e87,hj,h.rev h.e45,h.rev h.e34,h.rev e93⟩
  · refine h.blocked [0,3,2,1,6,8,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,3,2,1,6,8,7,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,e03,h.rev h.e23,h.rev h.e12,h.rev hi,e68,e87,hj,h.e59⟩
  · refine h.blocked [2,3,4,1,6,8,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,3,4,1,6,8,7,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.e23,h.e34,e41,h.rev hi,e68,e87,hj,h.e59⟩
  · refine h.blocked [2,3,4,5,7,8,6,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,3,4,5,7,8,6,1], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.e23,h.e34,h.e45,h.rev hj,h.rev e87,h.rev e68,hi,h.rev e91⟩
  · refine h.blocked [4,3,2,1,6,8,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,2,1,6,8,7,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev h.e23,h.rev h.e12,h.rev hi,e68,e87,hj,h.e59⟩
private theorem pair23 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 2) (hj : r 7 3)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,1,2,6,7,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,6,7,3,4,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.rev hi,e67,hj,h.e34,h.e45,h.e59⟩
private theorem pair24 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 2) (hj : r 7 4)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  refine h.blocked [0,1,2,6,8,7,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,6,8,7,4,5], j < 9) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.rev hi,e68,e87,hj,h.e45,h.e59⟩
private theorem pair25 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 2) (hj : r 7 5)
    (e67 : r 6 7) : False := by
  rcases h.picks.pick25 with e93|e41|⟨e03,e91⟩|⟨e03,e94⟩|⟨e05,e91,e94⟩
  · refine h.blocked [0,1,2,6,7,5,4,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,6,7,5,4,3], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.e01,h.e12,h.rev hi,e67,hj,h.rev h.e45,h.rev h.e34,h.rev e93⟩
  · refine h.blocked [0,1,4,3,2,6,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,4,3,2,6,7,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.e01,h.rev e41,h.rev h.e34,h.rev h.e23,h.rev hi,e67,hj,h.e59⟩
  · refine h.blocked [0,3,4,5,7,6,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,3,4,5,7,6,2,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,e03,h.e34,h.e45,h.rev hj,h.rev e67,hi,h.rev h.e12,h.rev e91⟩
  · refine h.blocked [4,3,0,1,2,6,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,0,1,2,6,7,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev e03,h.e01,h.e12,h.rev hi,e67,hj,h.e59⟩
  · refine h.blocked [4,3,2,6,7,5,0,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,2,6,7,5,0,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev h.e23,h.rev hi,e67,hj,h.rev e05,h.e01,h.rev e91⟩
private theorem pair34 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 3) (hj : r 7 4)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,1,2,3,6,7,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,3,6,7,4,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.e23,h.rev hi,e67,hj,h.e45,h.e59⟩
private theorem pair35 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 3) (hj : r 7 5)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  refine h.blocked [0,1,2,3,6,8,7,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,3,6,8,7,5], j < 9) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.e23,h.rev hi,e68,e87,hj,h.e59⟩
private theorem pair45 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 4) (hj : r 7 5)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,1,2,3,4,6,7,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,3,4,6,7,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.e23,h.e34,h.rev hi,e67,hj,h.e59⟩
private theorem cases6 (i j : Fin 6) : i < j →
    i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 0 ∧ j = 3 ∨
    i = 0 ∧ j = 4 ∨ i = 0 ∧ j = 5 ∨ i = 1 ∧ j = 2 ∨
    i = 1 ∧ j = 3 ∨ i = 1 ∧ j = 4 ∨ i = 1 ∧ j = 5 ∨
    i = 2 ∧ j = 3 ∨ i = 2 ∧ j = 4 ∨ i = 2 ∧ j = 5 ∨
    i = 3 ∧ j = 4 ∨ i = 3 ∧ j = 5 ∨ i = 4 ∧ j = 5 := by
  revert i j; decide +kernel
private theorem cover (h : Frame r n) (i j : Fin 6) (lt : i < j)
    (hi : r 6 i.val) (hj : r 7 j.val)
    (conn : (i.val%2 ≠ j.val%2 ∧ 8 ≤ n ∧ r 6 7) ∨
      (i.val%2 = j.val%2 ∧ 9 ≤ n ∧ r 6 8 ∧ r 8 7)) : False := by
  rcases cases6 i j lt with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (0 : Nat)%2 ≠ 1%2) t.1)
    exact pair01 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair02 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (0 : Nat)%2 ≠ 3%2) t.1)
    exact pair03 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair04 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (0 : Nat)%2 ≠ 5%2) t.1)
    exact pair05 h k hi hj e
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (1 : Nat)%2 ≠ 2%2) t.1)
    exact pair12 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair13 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (1 : Nat)%2 ≠ 4%2) t.1)
    exact pair14 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair15 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (2 : Nat)%2 ≠ 3%2) t.1)
    exact pair23 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair24 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (2 : Nat)%2 ≠ 5%2) t.1)
    exact pair25 h k hi hj e
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (3 : Nat)%2 ≠ 4%2) t.1)
    exact pair34 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair35 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (4 : Nat)%2 ≠ 5%2) t.1)
    exact pair45 h k hi hj e
private def read (T : List (Vertex 33)) (x : Vertex 33) (i : Nat) : Vertex 33 :=
  T[i]?.getD x
private def arcAt (c : Coloring 33) (g : Color) (T : List (Vertex 33)) (x : Vertex 33)
    (i j : Nat) : Prop := c.color (read T x i) (read T x j) = g
private theorem readAt {T : List (Vertex 33)} (x : Vertex 33) {i : Nat} (h : i < T.length) :
    read T x i = T[i] := by simp [read,List.getElem?_eq_getElem h]
private theorem readNine {T : List (Vertex 33)} (x : Vertex 33) (h : T.length ≤ 9) :
    read T x 9 = x := by simp [read,List.getElem?_eq_none h]
private theorem blockedList (t : Trial c g B L R x a d P) {T : List (Vertex 33)}
    (nd : T.Nodup) (sub : T ⊆ verts B) (len : T.length ≤ 9) (q : P.length = 6)
    (Q : List Nat) (nq : Q.Nodup) (bound : ∀ i ∈ Q, i < T.length) (sz : Q.length = 8)
    (chain : (9 :: (Q ++ [9])).IsChain (arcAt c g T x)) : False := by
  apply t.blocked (Q.map (read T x))
  · apply nq.map_on
    intro i mi j mj e
    rw [readAt x (bound i mi),readAt x (bound j mj)] at e
    exact (List.getElem_inj nd).mp e
  · intro i mi
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp mi
    rw [readAt x (bound j m)]
    exact sub (List.getElem_mem _)
  · rw [List.length_map,sz,q]
  · have ch : ((9 :: (Q ++ [9])).map (read T x)).IsChain (Green c g) :=
      (List.isChain_map _).mpr chain
    simpa only [List.map_cons,List.map_append,List.map_nil,readNine x len] using ch
private theorem price (c : Coloring 33) (g : Color) (a d : Vertex 33) :
    extra c g a d ≤ 1 ∧ (c.color a d = g ↔ extra c g a d = 1) := by
  rw [c.symmetric a d]
  unfold extra
  split <;> simp_all
private def row (v : Fin 6 → Vertex 33) := [v 0,v 1,v 2,v 3,v 4,v 5]
private theorem frame (t : Trial c g B L R x a d P) (v : Fin 6 → Vertex 33)
    (eq : P = row v)
    (rich : extra c g (v 0) (v 3) + extra c g (v 0) (v 5) + extra c g (v 2) (v 5) +
      extra c g (v 4) (v 1) + extra c g x (v 1) + extra c g x (v 2) +
      extra c g x (v 3) + extra c g x (v 4) ≥ 5)
    (good : c.color (v 3) (v 0)=g ∨ c.color (v 5) (v 0)=g ∨ c.color (v 5) (v 2)=g)
    {S : List (Vertex 33)} (nd : S.Nodup) (sub : ∀ i ∈ S, i ∈ exterior B P)
    (small : S.length ≤ 3) :
    Frame (arcAt c g (row v ++ S) x) (row v ++ S).length := by
  subst P
  let T := row v ++ S
  have len : T.length ≤ 9 := by simp only [T,row,List.length_append,List.length_cons,List.length_nil]; omega
  have sep : (row v).Disjoint S := by
    intro i m n
    exact (Finset.mem_sdiff.mp (sub i n)).2 (List.mem_toFinset.mpr m)
  have inside : T ⊆ verts B := by
    intro i m
    rcases List.mem_append.mp m with l|r
    · exact t.seed.sub l
    · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp (sub _ r)).1
  have almost := t.seed.chain
  simp only [row,List.isChain_cons_cons,List.isChain_singleton,and_true] at almost
  obtain ⟨e01,e12,e23,e34,e45⟩ := almost
  have hd : v 0 = a := Option.some.inj t.seed.head
  have tl : v 5 = d := Option.some.inj t.seed.last
  have picks : Choices (arcAt c g T x) := by
    refine choices _ _ _ _ _ _ _ _ _
      (price c g (v 0) (v 3)) (price c g (v 0) (v 5)) (price c g (v 2) (v 5))
      (price c g (v 4) (v 1)) ?_ ?_ ?_ ?_ rich ?_
    · unfold arcAt; rw [readNine x len]; exact price c g x (v 1)
    · unfold arcAt; rw [readNine x len]; exact price c g x (v 2)
    · unfold arcAt; rw [readNine x len]; exact price c g x (v 3)
    · unfold arcAt; rw [readNine x len]; exact price c g x (v 4)
    · rw [c.symmetric (v 3) (v 0),c.symmetric (v 5) (v 0),c.symmetric (v 5) (v 2)] at good
      exact good
  refine ⟨fun e => (c.symmetric _ _).trans e,picks,?_,e01,e12,e23,e34,e45,?_,
    blockedList t (t.seed.nd.append nd sep) inside len rfl⟩
  · unfold arcAt
    rw [readNine x len]
    change c.color x (v 0) = g
    rw [hd]; exact t.first
  · unfold arcAt
    rw [readNine x len]
    change c.color (v 5) x = g
    rw [tl]; exact t.last
private theorem readLabel (v : Fin 6 → Vertex 33) (S : List (Vertex 33)) (x : Vertex 33) :
    ∀ i : Fin 6, read (row v ++ S) x i.val = v i := by
  simp [Fin.forall_fin_succ,read,row]
private theorem orderedDetour (t : Trial c g B L R x a d P) (v : Fin 6 → Vertex 33)
    (eq : P = row v)
    (rich : extra c g (v 0) (v 3) + extra c g (v 0) (v 5) + extra c g (v 2) (v 5) +
      extra c g (v 4) (v 1) + extra c g x (v 1) + extra c g x (v 2) +
      extra c g x (v 3) + extra c g x (v 4) ≥ 5)
    (good : c.color (v 3) (v 0)=g ∨ c.color (v 5) (v 0)=g ∨ c.color (v 5) (v 2)=g)
    (mu : u ∈ exterior B P) (mw : w ∈ exterior B P) (ne : u ≠ w)
    (i j : Fin 6) (lt : i < j) (hit : c.color u (v i)=g) (hit' : c.color w (v j)=g)
    (conn : (i.val%2 ≠ j.val%2 ∧ c.color u w=g) ∨
      (i.val%2 = j.val%2 ∧ ∃ z ∈ exterior B P, z ≠ u ∧ z ≠ w ∧ c.color u z=g ∧ c.color z w=g)) :
    False := by
  rcases conn with ⟨pr,e⟩|⟨pr,z,mz,zu,zw,uz,zw'⟩
  · have h := frame t v eq rich good (S := [u,w]) (by simp [ne])
      (by simp [mu,mw]) (by simp)
    refine cover h i j lt ?_ ?_ (.inl ⟨pr,le_rfl,e⟩)
    · unfold arcAt; rw [readLabel]; exact hit
    · unfold arcAt; rw [readLabel]; exact hit'
  · have h := frame t v eq rich good (S := [u,w,z]) (by simp [ne,zu.symm,zw.symm])
      (by simp [mu,mw,mz]) (by simp)
    refine cover h i j lt ?_ ?_ (.inr ⟨pr,le_rfl,uz,zw'⟩)
    · unfold arcAt; rw [readLabel]; exact hit
    · unfold arcAt; rw [readLabel]; exact hit'
end Reorder
theorem detour (t : Trial c g B L R x a d P) (v : Fin 6 → Vertex 33)
    (eq : P = [v 0,v 1,v 2,v 3,v 4,v 5])
    (rich : extra c g (v 0) (v 3) + extra c g (v 0) (v 5) + extra c g (v 2) (v 5) +
      extra c g (v 4) (v 1) + extra c g x (v 1) + extra c g x (v 2) +
      extra c g x (v 3) + extra c g x (v 4) ≥ 5)
    (good : c.color (v 3) (v 0)=g ∨ c.color (v 5) (v 0)=g ∨ c.color (v 5) (v 2)=g)
    {u w : Vertex 33} (mu : u ∈ exterior B P) (mw : w ∈ exterior B P) (ne : u ≠ w)
    (i j : Fin 6) (ij : i ≠ j) (hit : c.color u (v i)=g) (hit' : c.color w (v j)=g)
    (conn : (i.val%2 ≠ j.val%2 ∧ c.color u w=g) ∨
      (i.val%2 = j.val%2 ∧ ∃ z ∈ exterior B P, z ≠ u ∧ z ≠ w ∧ c.color u z=g ∧ c.color z w=g)) :
    False := by
  rcases lt_or_gt_of_ne ij with lt|lt
  · exact Reorder.orderedDetour t v eq rich good mu mw ne i j lt hit hit' conn
  · refine Reorder.orderedDetour t v eq rich good mw mu ne.symm j i lt hit' hit ?_
    rcases conn with ⟨pr,e⟩|⟨pr,z,mz,zu,zw,uz,zw'⟩
    · exact .inl ⟨pr.symm,(c.symmetric _ _).trans e⟩
    · exact .inr ⟨pr.symm,z,mz,zw,zu,(c.symmetric _ _).trans zw',(c.symmetric _ _).trans uz⟩
end Erdos556.Nine.Large.Trial
end

-- NineLargeSeed
section
namespace Erdos556.Nine
open Core Repair Detour Detour.Start
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {U V X Y : Group} {a d i j x y : Vertex 33} {P : List (Vertex 33)}
namespace LargeSeed
open Price
private def exteriorOrder (q : Nat) := 27-q
private def test27 (q X Y : Nat) : Prop :=
  r q ≤ X → Price.y q ≤ Y → X+Y ≤ exteriorOrder q → T q ≤ h q*X + H q*Y →
  3*((exteriorOrder q-mx q X-my q Y)*(exteriorOrder q-mx q X-my q Y)) +
    8*min (X*(Y-Price.y q)) (Y*(X-r q)) + 4*((H q-1)*exteriorOrder q) + 12*(X+Y) <
  12*(137-h q*H q) + 12*((X-mx q X)*(Y-my q Y))
private instance (q X Y : Nat) : Decidable (test27 q X Y) := by unfold test27; infer_instance
set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
private theorem allRows : ∀ q : Fin 3, ∀ X Y : Fin 24, test27 (q.val+4) X.val Y.val := by
  decide +kernel
private theorem square (a b : Nat) : 4*(a*b) ≤ (a+b)*(a+b) := by
  rcases Nat.le_total a b with t|t
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w a]
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w b]
    omega
private theorem blocked27 {q m X Y u v A E Z : Nat}
    (ql : 4 ≤ q) (qh : q ≤ 6) (hi : q+m = 27)
    (parts : m = X+u+Y+v)
    (left : r q ≤ X) (right : Price.y q ≤ Y)
    (floor : T q ≤ A) (cap : A ≤ h q*X + H q*Y)
    (profit : 137-h q*H q ≤ A+E+Z)
    (positive : E ≤ min (X*(Y-Price.y q)) (Y*(X-r q)))
    (zero : Z ≤ u*v+u*(Y-my q Y)+(X-mx q X)*v)
    (contact : 3*A+E ≤ (H q-1)*m + 3*(X+Y)) : False := by
  have row : test27 q X Y := by
    have t := allRows ⟨q-4,by omega⟩ ⟨X,by omega⟩ ⟨Y,by omega⟩
    change test27 (q-4+4) X Y at t
    rwa [Nat.sub_add_cancel ql] at t
  have mn : m = exteriorOrder q := by unfold exteriorOrder; omega
  specialize row left right (by omega) (floor.trans cap)
  let d := mx q X + my q Y
  have eq : u+(X-mx q X)+(v+(Y-my q Y)) = m-d := by
    unfold d mx my
    omega
  have sq := square (u+(X-mx q X)) (v+(Y-my q Y))
  rw [eq,Nat.add_mul,Nat.mul_add u,Nat.mul_add (X-mx q X)] at sq
  have a : m - mx q X - my q Y = m - d := by unfold d; omega
  rw [←mn,a] at row
  omega
private theorem coreEdges (s : Seed c g B L R P x y) (dense : 137 ≤ e c g B) :
    let U := exterior B P
    let A := ∑ i ∈ U, count c g P i
    P.length + U.card = size B ∧ Price.T P.length ≤ A ∧
    137 - Price.h P.length*Price.H P.length ≤ A + links c g L (shore U L true) (shore U L false) := by
  intro U A
  let W := P.toFinset
  have sub : W ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (s.sub (List.mem_toFinset.mp m))
  have us : U ⊆ (verts B).toFinset := Finset.sdiff_subset
  have ap : Disjoint U W := Finset.sdiff_disjoint
  have sep : Apart (restrict U) (restrict W) := fun _ m =>
    decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  have eq : join (restrict U) (restrict W) = B := by
    funext i
    cases h : B i <;> by_cases m : i ∈ P
    · exact False.elim (Bool.false_ne_true (h.symm.trans (mem_verts.mp (s.sub m))))
    all_goals simp [join,restrict,U,W,exterior,h,m]
  have len : size (restrict W) = P.length := (sizeRestrict _).trans
    (List.toFinset_card_of_nodup s.nd)
  have sizeEq := size_join sep
  rw [eq,len,sizeRestrict] at sizeEq
  have cap : e c g (restrict W) ≤ Price.h P.length * Price.H P.length := by
    rw [s.induced sub,linksSym]
    exact (linkCap _ _ _ _ _).trans (Nat.mul_le_mul (s.shoreBound false) (s.shoreBound true))
  have cutEq : cut c g (restrict U) (restrict W) = A := by
    rw [s.cutLinks ap us sub]
    apply Finset.sum_congr rfl
    intro i m
    rw [pathCount c g i s.nd]
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,
      fun p => ⟨p.1,s.acrossCore (List.mem_toFinset.mp (us m)) (List.mem_toFinset.mp (sub p.1))
        (fun t => Finset.disjoint_left.mp ap m (t.symm ▸ p.1)) p.2,p.2⟩⟩
  have lo := s.low
  have high := s.high
  have opt := s.core.opt
  rw [←eq] at opt
  have deleted := bip_deletion opt sep (by omega)
  rw [len,cutEq] at deleted
  have total := e_join c g sep
  rw [eq,s.induced us,cutEq] at total
  have gain := s.core.strict (by omega)
  have small : Price.h P.length * Price.H P.length ≤ 4*P.length := by
    apply le_trans (Nat.mul_le_mul_right _ (show Price.h P.length ≤ 4 by unfold Price.h; omega))
    exact Nat.mul_le_mul_left _ (by unfold Price.H; omega)
  unfold Price.T
  omega
private theorem activeCap (s : Seed c g B L R P x y) :
    (∑ i ∈ exterior B P, count c g P i) ≤
    Price.h P.length*(active c g B L P true).card +
    Price.H P.length*(active c g B L P false).card := by
  let U := exterior B P
  let V := positive c g P U
  have eq : (∑ i ∈ V, count c g P i) = ∑ i ∈ U, count c g P i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z m n
    exact Nat.eq_zero_of_not_pos (fun t => n (Finset.mem_filter.mpr ⟨m,t⟩))
  obtain ⟨ap,u⟩ := splitShore V L
  rw [←eq,←u,Finset.sum_union ap]
  have bd (b : Bool) : (∑ i ∈ shore V L b, count c g P i) ≤
      (if b then Price.h P.length else Price.H P.length)*(shore V L b).card := by
    rw [Nat.mul_comm,←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i m
    obtain ⟨t,k⟩ := Finset.mem_filter.mp m
    have v := s.countBound (Finset.mem_filter.mp t).1
    rw [Seed.threshold,k] at v
    exact v
  exact Nat.add_le_add (bd true) (bd false)
private theorem partition (c : Coloring 33) (g : Color) (B L : Mask 33)
    (P : List (Vertex 33)) (b : Bool) :
    Disjoint (active c g B L P b) (cold c g B L P b) ∧
    active c g B L P b ∪ cold c g B L P b = shore (exterior B P) L b := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro i m n
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp n).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2
  · ext i
    by_cases h : 0 < count c g P i <;> simp [cold,active,positive,shore,h] <;> grind
private theorem notBlocked (s : Seed c g B L R P x y)
    (hi : size B = 27) (dense : 137 ≤ e c g B) : False := by
  let U := exterior B P
  let V := positive c g P U
  let X := active c g B L P true
  let Y := active c g B L P false
  let D := cold c g B L P true
  let F := cold c g B L P false
  let Z := links c g L D F + links c g L D Y + links c g L F X
  let E := links c g L X Y
  let A := ∑ i ∈ U, count c g P i
  obtain ⟨dx,l⟩ : Disjoint X D ∧ X ∪ D = shore U L true := partition _ _ _ _ _ _
  obtain ⟨fy,r⟩ : Disjoint Y F ∧ Y ∪ F = shore U L false := partition _ _ _ _ _ _
  have parts : U.card = X.card + D.card + Y.card + F.card := by
    obtain ⟨ap,eq⟩ := splitShore U L
    have len := Finset.card_union_of_disjoint ap
    rw [eq,←l,←r,Finset.card_union_of_disjoint dx,Finset.card_union_of_disjoint fy] at len
    omega
  have ed : links c g L (shore U L true) (shore U L false) = E + Z := by
    rw [←l,←r,linksAdd _ _ _ dx,linksSym _ _ _ X (Y ∪ F),linksSym _ _ _ D (Y ∪ F),
      linksAdd _ _ _ fy,linksAdd _ _ _ fy,linksSym _ _ _ Y X,linksSym _ _ _ Y D,
      linksSym _ _ _ F D]
    unfold E Z
    omega
  obtain ⟨len,floor,total⟩ := coreEdges s dense
  change P.length + U.card = size B at len
  change 137 - Price.h P.length*Price.H P.length ≤ A + links c g L (shore U L true) (shore U L false) at total
  rw [ed,←Nat.add_assoc] at total
  apply blocked27 (A := A) s.low s.high (by omega) parts
    (s.activeFloor true) (s.activeFloor false) floor (activeCap s) total
  · apply le_min
    · exact s.between false
    · rw [show E = links c g L Y X from linksSym _ _ _ _ _]
      exact s.between true
  · have d : links c g L D Y ≤ D.card*(Y.card-Price.my P.length Y.card) := s.fringe false
    have f : links c g L F X ≤ (X.card-Price.mx P.length X.card)*F.card := by
      rw [Nat.mul_comm]
      exact s.fringe true
    exact Nat.add_le_add (Nat.add_le_add (linkCap _ _ _ _ _) d) f
  · have w : 6*A + links c g L V V ≤ 2*((Price.H P.length-1)*U.card) + 6*V.card :=
      s.totalContact
    have de : links c g L V V = 2*E := acrossSum c g L V
    have pv : V.card = X.card + Y.card := by
      obtain ⟨ap,eq⟩ := splitShore V L
      exact (congrArg Finset.card eq.symm).trans (Finset.card_union_of_disjoint ap)
    rw [de,pv] at w
    omega
theorem extend27 (s : Setup c g B L R) (hi : size B = 27) (dense : 137 ≤ e c g B)
    (first : x ∈ verts L) {q : Nat} (low : 4 ≤ q) (high : q ≤ 6)
    (p : PathOn c g B x y q) : PathOn c g B x y (q+2) := by
  obtain ⟨P,nd,sub,rfl,hd,tl,ch⟩ := p
  by_contra no
  exact notBlocked ⟨s,mem_verts.mp first,nd,sub,hd,tl,ch,low,high,no⟩ hi dense
private theorem bridge (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    {z t w : Vertex 33} (mz : z ∈ rest L a d)
    (u : t ∈ N c g (allV R) a) (v : w ∈ N c g (allV R) d)
    (zt : c.color z t = g) (zw : c.color z w = g) : t = w := by
  obtain ⟨zd,h⟩ := Finset.mem_erase.mp mz
  obtain ⟨za,ml⟩ := Finset.mem_erase.mp h
  obtain ⟨mt,at'⟩ := Finset.mem_filter.mp u
  obtain ⟨mw,dw⟩ := Finset.mem_filter.mp v
  by_contra bad
  refine no ⟨[a,t,z,w,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha mt,Ne.symm za,apart s ha mw,ne,(apart s ml mt).symm,bad,
      (apart s hd mt).symm,apart s ml mw,zd,(apart s hd mw).symm]
  · simp [List.cons_subset,inB s ha,inB s hd,inB s ml,inB (Ear.flipSetup s) mt,
      inB (Ear.flipSetup s) mw]
  · simp [at',(c.symmetric _ _).trans zt,zw,(c.symmetric _ _).trans dw]
private theorem largeUnion (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    (small : size L ≤ 16) :
    6 ≤ (N c g (allV R) a ∪ N c g (allV R) d).card := by
  let A := N c g (allV R) a
  let D := N c g (allV R) d
  let T := rest L a d
  by_contra! bad
  have aa : 5 ≤ A.card := deg s ha
  have dd : 5 ≤ D.card := deg s hd
  change (A ∪ D).card < 6 at bad
  have eq : A = D :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₂ := D)) (by omega)).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm
  have low : A.card*3 ≤ edges c g A T := by
    rw [←smul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum (fun _ m => remDegree s _ _ (Finset.mem_filter.mp m).1)
  have upper : edges c g T A ≤ T.card := by
    rw [←Nat.mul_one T.card,←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro z m
    apply Finset.card_le_one.mpr
    intro t ht w hw
    obtain ⟨u,p⟩ := Finset.mem_filter.mp ht
    obtain ⟨v,q⟩ := Finset.mem_filter.mp hw
    exact bridge s ha hd ne no m u (show w ∈ D by rw [←eq]; exact v) p q
  rw [swap] at low
  have len : T.card+2 = size L := remSize ha hd ne
  omega
private theorem missing (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    {z : Vertex 33} (mz : z ∈ rest L a d) :
    let A := N c g (allV R) a
    let D := N c g (allV R) d
    let Z := N c g (allV R) z
    Z.card + (if size L ≤ 16 then 5 else 4) ≤ size R ∧
    (¬Disjoint Z A → Z.card + D.card ≤ size R + 1) ∧
    (¬Disjoint Z D → Z.card + A.card ≤ size R + 1) := by
  intro A D Z
  have sum : ∀ V, V ⊆ allV R → V.card + Z.card ≤ size R + (Z ∩ V).card := by
    intro V sub
    have e := Finset.card_union_add_card_inter Z V
    have k : (Z ∪ V).card ≤ size R :=
      (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) sub)).trans
        (allSize R).le
    omega
  have ar : A ⊆ allV R := Finset.filter_subset _ _
  have dr : D ⊆ allV R := Finset.filter_subset _ _
  have aa : 5 ≤ A.card := deg s ha
  have dd : 5 ≤ D.card := deg s hd
  have eq : ∀ i ∈ Z ∩ A, ∀ j ∈ Z ∩ D, i = j := by
    intro i m j n
    obtain ⟨p,u⟩ := Finset.mem_inter.mp m
    obtain ⟨q,v⟩ := Finset.mem_inter.mp n
    exact bridge s ha hd ne no mz u v (Finset.mem_filter.mp p).2 (Finset.mem_filter.mp q).2
  have first : ¬Disjoint Z A → Z.card + D.card ≤ size R + 1 := by
    intro hit
    obtain ⟨i,m,u⟩ := Finset.not_disjoint_iff.mp hit
    have e := eq i (Finset.mem_inter.mpr ⟨m,u⟩)
    have k := (Finset.card_le_one (s := Z ∩ D)).mpr
      (fun _ p _ q => (e _ p).symm.trans (e _ q))
    have := sum D dr
    omega
  have last : ¬Disjoint Z D → Z.card + A.card ≤ size R + 1 := by
    intro hit
    obtain ⟨j,m,v⟩ := Finset.not_disjoint_iff.mp hit
    have e := fun i u => eq i u j (Finset.mem_inter.mpr ⟨m,v⟩)
    have k := (Finset.card_le_one (s := Z ∩ A)).mpr
      (fun _ p _ q => (e _ p).trans (e _ q).symm)
    have := sum A ar
    omega
  refine ⟨?_,first,last⟩
  by_cases l : Disjoint Z A
  · have e := sum A ar
    rw [Finset.disjoint_iff_inter_eq_empty.mp l,Finset.card_empty] at e
    split <;> omega
  by_cases r : Disjoint Z D
  · have e := sum D dr
    rw [Finset.disjoint_iff_inter_eq_empty.mp r,Finset.card_empty] at e
    split <;> omega
  split
  · rename_i small
    have big : 6 ≤ (A ∪ D).card := largeUnion s ha hd ne no small
    obtain ⟨i,m,u⟩ := Finset.not_disjoint_iff.mp l
    obtain ⟨j,n,v⟩ := Finset.not_disjoint_iff.mp r
    have t : i ∈ Z ∩ A := Finset.mem_inter.mpr ⟨m,u⟩
    have w : j ∈ Z ∩ D := Finset.mem_inter.mpr ⟨n,v⟩
    have all : ∀ k ∈ Z ∩ (A ∪ D), k = j := by
      intro k mk
      obtain ⟨p,q⟩ := Finset.mem_inter.mp mk
      rcases Finset.mem_union.mp q with a|d
      · exact eq k (Finset.mem_inter.mpr ⟨p,a⟩) _ w
      · exact (eq _ t k (Finset.mem_inter.mpr ⟨p,d⟩)).symm.trans (eq _ t _ w)
    have one := (Finset.card_le_one (s := Z ∩ (A ∪ D))).mpr
      (fun _ p _ q => (all _ p).trans (all _ q).symm)
    have := sum _ (Finset.union_subset ar dr)
    omega
  · have := first l
    omega
private theorem twoRows (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L) :
    let T := rest L a d
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
      ¬Disjoint (N c g (allV R) i) (N c g (allV R) a) ∧
      ¬Disjoint (N c g (allV R) j) (N c g (allV R) d) := by
  intro T
  obtain ⟨u,mu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (deg s ha))
  obtain ⟨v,mv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (deg s hd))
  have del := remDegree s a d (Finset.mem_filter.mp mu).1
  have der := remDegree s a d (Finset.mem_filter.mp mv).1
  obtain ⟨i,mi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) del)
  obtain ⟨j,mj,ne⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (by decide) der) i
  obtain ⟨ti,ei⟩ := Finset.mem_filter.mp mi
  obtain ⟨tj,ej⟩ := Finset.mem_filter.mp mj
  exact ⟨i,ti,j,tj,ne.symm,Finset.not_disjoint_iff.mpr
    ⟨u,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mu).1,(c.symmetric _ _).trans ei⟩,mu⟩,
    Finset.not_disjoint_iff.mpr
    ⟨v,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mv).1,(c.symmetric _ _).trans ej⟩,mv⟩⟩
private theorem rowCheck : ∀ a b : Fin 28, a.val+b.val ≤ 27 → 5 ≤ a.val → 5 ≤ b.val →
    2*(b.val+1) + (a.val-4)*(b.val - if a.val ≤ 16 then 5 else 4) < 137 := by
  decide +kernel
theorem four27 (s : Setup c g B L R) (hi : size B = 27) (dense : 137 ≤ e c g B)
    (ha : a ∈ verts L) (hd : d ∈ verts L) (ne : a ≠ d) :
    PathOn c g B a d 5 := by
  have al : a ∈ allV L := List.mem_toFinset.mpr ha
  have dl : d ∈ allV L := List.mem_toFinset.mpr hd
  have pos : 0 < size B := by
    have := List.length_pos_of_mem (inB s al)
    rwa [verts_length] at this
  have split := s.split
  obtain ⟨_,l,r⟩ := s.range.resolve_left (by omega)
  by_contra no
  let T := rest L a d
  obtain ⟨i,mi,j,mj,ij,u,v⟩ := twoRows s al dl
  have left := (missing s al dl ne no mi).2.1 u
  have right := (missing s al dl ne no mj).2.2 v
  let W := (T.erase i).erase j
  have len : W.card = size L - 4 := by
    have a : T.card+2 = size L := remSize al dl ne
    have b : (T.erase i).card + 1 = T.card := Finset.card_erase_add_one mi
    have z : W.card + 1 = (T.erase i).card :=
      Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ij.symm,mj⟩)
    omega
  have row : edges c g W (allV R) ≤ W.card * (size R - if size L ≤ 16 then 5 else 4) := by
    rw [←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro z m
    have t := (missing s al dl ne no (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase m))).1
    omega
  rw [len] at row
  have eq := total s
  rw [takeOut _ _ _ al,takeOut _ _ _ (Finset.mem_erase.mpr ⟨ne.symm,dl⟩)] at eq
  change e c g B = _ + (_ + edges c g T (allV R)) at eq
  rw [takeOut _ _ _ mi,takeOut _ _ _ (Finset.mem_erase.mpr ⟨ij.symm,mj⟩)] at eq
  have ar : 2*(size R+1) + (size L-4)*(size R - if size L ≤ 16 then 5 else 4) < 137 :=
    rowCheck ⟨size L,by omega⟩ ⟨size R,by omega⟩ (by change size L+size R ≤ 27; omega) l r
  have ovr := s.strict pos
  unfold W T at *
  omega
private theorem apart3 (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV R)
    (no : ¬PathOn c g B a d 4)
    (u : i ∈ N c g ((allV L).erase a) d) (v : j ∈ N c g ((allV R).erase d) a) :
    c.color i j ≠ g := by
  intro e
  obtain ⟨l,di⟩ := Finset.mem_filter.mp u
  obtain ⟨r,aj⟩ := Finset.mem_filter.mp v
  obtain ⟨ia,il⟩ := Finset.mem_erase.mp l
  obtain ⟨jd,jr⟩ := Finset.mem_erase.mp r
  refine no ⟨[a,j,i,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha jr,Ne.symm ia,apart s ha hd,(apart s il jr).symm,jd,apart s il hd]
  · simp [List.cons_subset,inB s ha,inB s il,inB (Ear.flipSetup s) jr,inB (Ear.flipSetup s) hd]
  · simp [aj,(c.symmetric _ _).trans e,(c.symmetric _ _).trans di]
private theorem apart5 (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV R)
    (no : ¬PathOn c g B a d 4) (long : ¬PathOn c g B a d 6)
    (u : i ∈ reach c g ((allV L).erase a) (N c g ((allV R).erase d) a))
    (v : j ∈ reach c g ((allV R).erase d) (N c g ((allV L).erase a) d)) :
    c.color i j ≠ g := by
  intro e
  obtain ⟨l,p,mp⟩ := Finset.mem_filter.mp u
  obtain ⟨r,q,mq⟩ := Finset.mem_filter.mp v
  obtain ⟨ia,il⟩ := Finset.mem_erase.mp l
  obtain ⟨jd,jr⟩ := Finset.mem_erase.mp r
  obtain ⟨pa,ip⟩ := Finset.mem_filter.mp mp
  obtain ⟨qd,jq⟩ := Finset.mem_filter.mp mq
  have miss := apart3 s ha hd no qd pa
  have iq : i ≠ q := fun k => miss (k ▸ ip)
  have pj : p ≠ j := fun k => miss ((c.symmetric _ _).trans (k.symm ▸ jq))
  obtain ⟨t,ap⟩ := Finset.mem_filter.mp pa
  obtain ⟨m,dq⟩ := Finset.mem_filter.mp qd
  obtain ⟨pd,pr⟩ := Finset.mem_erase.mp t
  obtain ⟨qa,ql⟩ := Finset.mem_erase.mp m
  refine long ⟨[a,p,i,j,q,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha pr,Ne.symm ia,apart s ha jr,Ne.symm qa,apart s ha hd,
      (apart s il pr).symm,pj,(apart s ql pr).symm,pd,apart s il jr,iq,
      apart s il hd,(apart s ql jr).symm,jd,apart s ql hd]
  · simp [List.cons_subset,inB s ha,inB s il,inB s ql,inB (Ear.flipSetup s) pr,
      inB (Ear.flipSetup s) jr,inB (Ear.flipSetup s) hd]
  · simp [ap,(c.symmetric _ _).trans ip,e,jq,(c.symmetric _ _).trans dq]
private theorem grow (s : Setup c g B L R) (ha : a ∈ allV L) (d : Vertex 33) :
    let U := (allV L).erase a
    let A := N c g ((allV R).erase d) a
    4 ≤ A.card ∧ 4 ≤ (reach c g U A).card := by
  intro U A
  have n := loseOne c g (allV R) a d
  have o := deg s ha
  have l : 4 ≤ A.card := by unfold A; omega
  obtain ⟨p,m⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) l)
  have t := (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).2
  have h := deg (Ear.flipSetup s) t
  have k := loseOne c g (allV L) p a
  have sub : N c g U p ⊆ reach c g U A := by
    intro i mi
    obtain ⟨li,e⟩ := Finset.mem_filter.mp mi
    exact Finset.mem_filter.mpr ⟨li,p,Finset.mem_filter.mpr ⟨m,(c.symmetric _ _).trans e⟩⟩
  exact ⟨l,le_trans (by unfold U; omega) (Finset.card_le_card sub)⟩
private theorem unreachable (c : Coloring 33) (g : Color) {U V : Group} :
    ∀ i ∈ U \ reach c g U V, ∀ j ∈ V, c.color i j ≠ g := by
  intro i mi j mj e
  obtain ⟨m,no⟩ := Finset.mem_sdiff.mp mi
  exact no (Finset.mem_filter.mpr ⟨m,j,Finset.mem_filter.mpr ⟨mj,e⟩⟩)
private theorem noEdges (h : ∀ i ∈ U, ∀ j ∈ V, c.color i j ≠ g) : edges c g U V = 0 := by
  apply Finset.sum_eq_zero
  intro i m
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_of_forall_notMem (fun j t =>
    h _ m j (Finset.mem_filter.mp t).1 (Finset.mem_filter.mp t).2)
private theorem layerArithmetic {a b c d u v : Nat}
    (la : 4 ≤ a) (lb : 4 ≤ b) (lc : 4 ≤ c) (ld : 4 ≤ d)
    (hi : 2+a+b+c+d+u+v ≤ 27) :
    1+a+b+c*a+b*d+c*v+u*d+u*v ≤ 4*(2+a+b+c+d+u+v)+4 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le la
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le lc
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ld
  have small : ∀ x y : Fin 10, x.val+y.val ≤ 9 → x.val*y.val ≤ 20 := by decide +kernel
  have cap : (c+b+u)*(a+d+v) ≤ 20 :=
    small ⟨c+b+u,by omega⟩ ⟨a+d+v,by omega⟩ (by change c+b+u+(a+d+v) ≤ 9; omega)
  simp only [Nat.add_mul,Nat.mul_add] at cap ⊢
  omega
private theorem layers {A D : Group} (asub : A ⊆ V) (dsub : D ⊆ U)
    (no : ∀ i ∈ D, ∀ j ∈ A, c.color i j ≠ g)
    (long : ∀ i ∈ reach c g U A, ∀ j ∈ reach c g V D, c.color i j ≠ g)
    (la : 4 ≤ A.card) (ld : 4 ≤ D.card) (ls : 4 ≤ (reach c g U A).card)
    (lt : 4 ≤ (reach c g V D).card) (hi : 2+U.card+V.card ≤ 27) :
    1+A.card+D.card+edges c g U V ≤ 4*(2+U.card+V.card)+4 := by
  let S := reach c g U A
  let T := reach c g V D
  let W := (U \ S) \ D
  let Z := (V \ T) \ A
  have su : S ⊆ U := Finset.filter_subset _ _
  have tv : T ⊆ V := Finset.filter_subset _ _
  have ds : D ⊆ U \ S := by
    intro i m
    refine Finset.mem_sdiff.mpr ⟨dsub m,?_⟩
    intro h
    obtain ⟨_,j,t⟩ := Finset.mem_filter.mp h
    exact no _ m _ (Finset.mem_filter.mp t).1 (Finset.mem_filter.mp t).2
  have at' : A ⊆ V \ T := by
    intro j m
    refine Finset.mem_sdiff.mpr ⟨asub m,?_⟩
    intro h
    obtain ⟨_,i,t⟩ := Finset.mem_filter.mp h
    exact no _ (Finset.mem_filter.mp t).1 _ m ((c.symmetric _ _).trans (Finset.mem_filter.mp t).2)
  have wa : edges c g W A = 0 :=
    noEdges (fun _ m => unreachable c g _ (Finset.mem_sdiff.mp m).1)
  have dz : edges c g D Z = 0 := by
    rw [swap]
    exact noEdges (fun _ m => unreachable c g _ (Finset.mem_sdiff.mp m).1)
  have st : edges c g S T = 0 := noEdges long
  have da : edges c g D A = 0 := noEdges no
  have left (V : Group) :
      edges c g U V = edges c g W V + edges c g D V + edges c g S V := by
    have e := split c g (show Disjoint (U \ S) S from Finset.sdiff_disjoint) V
    have f := split c g (show Disjoint W D from Finset.sdiff_disjoint) V
    have k : W ∪ D = U \ S := Finset.sdiff_union_of_subset ds
    rw [k] at f
    rw [Finset.sdiff_union_of_subset su,f] at e
    exact e
  have right (U : Group) :
      edges c g U V = edges c g U Z + edges c g U A + edges c g U T := by
    have e := splitRight c g U (show Disjoint (V \ T) T from Finset.sdiff_disjoint)
    have f := splitRight c g U (show Disjoint Z A from Finset.sdiff_disjoint)
    have k : Z ∪ A = V \ T := Finset.sdiff_union_of_subset at'
    rw [k] at f
    rw [Finset.sdiff_union_of_subset tv,f] at e
    exact e
  have l : W.card+D.card+S.card = U.card := by
    rw [show W.card+D.card = (U \ S).card from Finset.card_sdiff_add_card_eq_card ds,
      Finset.card_sdiff_add_card_eq_card su]
  have r : Z.card+A.card+T.card = V.card := by
    rw [show Z.card+A.card = (V \ T).card from Finset.card_sdiff_add_card_eq_card at',
      Finset.card_sdiff_add_card_eq_card tv]
  change 4 ≤ S.card at ls
  change 4 ≤ T.card at lt
  have bound := layerArithmetic (u := W.card) (v := Z.card) la ld ls lt (by omega)
  rw [left,right W,right D,right S,wa,dz,st,da]
  have wz := upper c g W Z
  have wt := upper c g W T
  have dt := upper c g D T
  have sz := upper c g S Z
  have sa := upper c g S A
  omega
theorem five27 (s : Setup c g B L R) (hi : size B = 27) (dense : 137 ≤ e c g B)
    (ha : a ∈ verts L) (hd : d ∈ verts R) : PathOn c g B a d 6 := by
  by_cases short : PathOn c g B a d 4
  · exact extend27 s hi dense ha (by decide) (by decide) short
  by_contra long
  have al : a ∈ allV L := List.mem_toFinset.mpr ha
  have dr : d ∈ allV R := List.mem_toFinset.mpr hd
  let U := (allV L).erase a
  let V := (allV R).erase d
  let A := N c g V a
  let D := N c g U d
  have eq : 2+U.card+V.card = size B := by
    have l : U.card+1 = size L := (Finset.card_erase_add_one al).trans (allSize _)
    have r : V.card+1 = size R := (Finset.card_erase_add_one dr).trans (allSize _)
    have t := s.split
    omega
  obtain ⟨la,ls⟩ := grow s al d
  obtain ⟨ld,lt⟩ := grow (Ear.flipSetup s) dr a
  have cap : 1+A.card+D.card+edges c g U V ≤ 4*(2+U.card+V.card)+4 :=
    layers (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun _ p _ q => apart3 s al dr short p q)
      (fun _ p _ q => apart5 s al dr short long p q) la ld ls lt (eq.le.trans hi.le)
  have cost := total s
  rw [takeOut _ _ _ al,swap _ _ _ (allV R),takeOut _ _ _ dr,swap _ _ V U] at cost
  have upper : (N c g (allV R) a).card ≤ A.card+1 := loseOne c g (allV R) a d
  change e c g B = (N c g (allV R) a).card + (D.card + edges c g U V) at cost
  have gain := s.strict (by omega)
  omega
theorem exclude27 (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (hi : size B = 27) (dense : 137 ≤ e c g B) : False := by
  have f := Ear.flipSetup s
  have small := s.strictRange avoid
    (fun _ m _ n => extend27 s hi dense m (by decide) (by decide) (five27 s hi dense m n))
    (fun _ m _ n ne => extend27 s hi dense m (by decide) (by decide) (four27 s hi dense m n ne))
    (fun _ m _ n ne => extend27 f hi dense m (by decide) (by decide) (four27 f hi dense m n ne))
  omega
private theorem shares (s : Setup c g B L R) (x : Vertex 33) :
    contacts c x g (verts L) + contacts c x g (verts R) = contacts c x g (verts B) := by
  have perm : (verts B).Perm (verts L ++ verts R) := s.union ▸ verts_join s.ap
  unfold contacts
  rw [perm.countP_eq,List.countP_append]
private theorem disjointOutside (s : Setup c g B L R) :
    (verts (outside B) ++ verts L).Nodup := by
  refine List.nodup_append.mpr ⟨distinctVerts _,distinctVerts _,?_⟩
  rintro i hi j hj rfl
  have eq := mem_verts.mp (inB s (List.mem_toFinset.mpr hj))
  simp [outside,eq] at hi
private theorem cost {σ : Nat} (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (cap : ∀ x ∈ verts (outside B), contacts c x g (verts B) ≤ 4+σ) :
    (12-σ)/2 ≤ size (outside B) := by
  have law := even14OfAvoid (g:=g) avoid
  have floor := correctedAssignment (σ := σ) (by decide : 4 ≤ 4) avoid law
    (by rw [verts_length,verts_length,verts_length,←s.split]; exact outside_count B)
    (disjointOutside s) (disjointOutside (Ear.flipSetup s)) s.fl s.fr
    (fun i hi => (shares s i).le.trans (cap i hi))
  rwa [verts_length] at floor
theorem maximizer (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (big : 27 ≤ size B) :
    ∃ x : Vertex 33, B x = false ∧ 5 ≤ contacts c x g (verts B) ∧
      (size B = 32 → 12 ≤ contacts c x g (verts B)) ∧
      352 ≤ 2*e c g B + 2*size (outside B)*contacts c x g (verts B) +
        size (outside B)*(size (outside B)-1) := by
  have M := (s.sizeBounds avoid (even14OfAvoid avoid)).2.2
  have eq := outside_count B
  have nonempty : (allV (outside B)).Nonempty :=
    Finset.card_pos.mp (by rw [allSize]; omega)
  let w := fun x => contacts c x g (verts B)
  obtain ⟨x,hx,hh⟩ := Finset.exists_max_image _ w nonempty
  have out : B x = false := by simpa [allV,outside] using hx
  have bound : ∀ i ∈ verts (outside B), w i ≤ w x := fun i m => hh i (List.mem_toFinset.mpr m)
  have cutBound : cut c g (outside B) B ≤ size (outside B) * w x := by
    rw [cutSum c g (show Apart (outside B) B by simp [Apart,outside]),
      ←List.sum_toFinset _ (distinctVerts _),←allSize,←smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hh
  have de := s.dense
  rw [decompose c g B] at de
  have cap := completeCap c g (outside B)
  have density : 352 ≤ 2*e c g B + 2*size (outside B)*w x +
      size (outside B)*(size (outside B)-1) := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_assoc 2]
    omega
  refine ⟨x,out,?_,?_,density⟩
  · change 5 ≤ w x
    by_contra! h
    have f := cost (σ := 0) s avoid (fun i m => (bound i m).trans (by omega))
    have t : size (outside B) = 6 := by omega
    rw [t] at density
    exact exclude27 s avoid (by omega) (by omega)
  · change size B = 32 → 12 ≤ w x
    intro k
    by_contra! h
    have f := cost (σ := 7) s avoid (fun i m => (bound i m).trans (by omega))
    omega
private structure Far (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (a d : Vertex 33) : Prop where
  s : Setup c g B L R
  ha : a ∈ allV L
  hd : d ∈ allV R
  one : c.color a d ≠ g
  three : ¬PathOn c g B a d 4
  five : ¬PathOn c g B a d 6
  seven : ¬PathOn c g B a d 8
namespace Far
private theorem short (t : Far c g B L R a d)
    (p : x ∈ allV R) (q : y ∈ allV L)
    (ax : c.color a x = g) (xy : c.color x y = g) (yd : c.color y d = g) : False := by
  have s := t.s
  have h := t.ha
  have k := t.hd
  have ya : y ≠ a := fun e => t.one (e ▸ yd)
  have xd : x ≠ d := fun e => t.one (e ▸ ax)
  refine t.three ⟨[a,x,y,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s h p,ya.symm,apart s h k,(apart s q p).symm,xd,apart s q k]
  · simp [List.cons_subset,inB s h,inB s q,inB (Ear.flipSetup s) p,inB (Ear.flipSetup s) k]
  · simp [ax,xy,yd]
private theorem medium (t : Far c g B L R a d)
    (p : x ∈ allV R) (q : y ∈ allV L) (l : i ∈ allV R) (r : j ∈ allV L)
    (ax : c.color a x = g) (xy : c.color x y = g) (yi : c.color y i = g)
    (ij : c.color i j = g) (jd : c.color j d = g) : False := by
  have s := t.s
  have h := t.ha
  have k := t.hd
  have ay : a ≠ y := fun e => t.short l r (e.symm ▸ yi) ij jd
  have aj : a ≠ j := fun e => t.one (e.symm ▸ jd)
  have xi : x ≠ i := fun e => t.short p r ax (e.symm ▸ ij) jd
  have xd : x ≠ d := fun e => t.one (e ▸ ax)
  have yj : y ≠ j := fun e => t.short p q ax xy (e.symm ▸ jd)
  have id : i ≠ d := fun e => t.short p q ax xy (e ▸ yi)
  refine t.five ⟨[a,x,y,i,j,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s h p,ay,apart s h l,aj,apart s h k,(apart s q p).symm,xi,
      (apart s r p).symm,xd,apart s q l,yj,apart s q k,(apart s r l).symm,id,apart s r k]
  · simp [List.cons_subset,inB s h,inB s q,inB s r,inB (Ear.flipSetup s) p,
      inB (Ear.flipSetup s) l,inB (Ear.flipSetup s) k]
  · simp [ax,xy,yi,ij,jd]
private theorem long (t : Far c g B L R a d) {u v : Vertex 33}
    (p : x ∈ allV R) (q : y ∈ allV L) (l : i ∈ allV R) (r : j ∈ allV L)
    (o : u ∈ allV R) (z : v ∈ allV L)
    (ax : c.color a x = g) (xy : c.color x y = g) (yi : c.color y i = g)
    (ij : c.color i j = g) (ju : c.color j u = g) (uv : c.color u v = g)
    (vd : c.color v d = g) : False := by
  have s := t.s
  have h := t.ha
  have k := t.hd
  have ay : a ≠ y := fun e => t.medium l r o z (e.symm ▸ yi) ij ju uv vd
  have aj : a ≠ j := fun e => t.short o z (e.symm ▸ ju) uv vd
  have av : a ≠ v := fun e => t.one (e.symm ▸ vd)
  have xi : x ≠ i := fun e => t.medium p r o z ax (e.symm ▸ ij) ju uv vd
  have xu : x ≠ u := fun e => t.short p z ax (e.symm ▸ uv) vd
  have xd : x ≠ d := fun e => t.one (e ▸ ax)
  have yj : y ≠ j := fun e => t.medium p q o z ax xy (e.symm ▸ ju) uv vd
  have yv : y ≠ v := fun e => t.short p q ax xy (e.symm ▸ vd)
  have iu : i ≠ u := fun e => t.medium p q l z ax xy yi (e.symm ▸ uv) vd
  have id : i ≠ d := fun e => t.short p q ax xy (e ▸ yi)
  have jv : j ≠ v := fun e => t.medium p q l r ax xy yi ij (e.symm ▸ vd)
  have ud : u ≠ d := fun e => t.medium p q l r ax xy yi ij (e ▸ ju)
  refine t.seven ⟨[a,x,y,i,j,u,v,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s h p,ay,apart s h l,aj,apart s h o,av,apart s h k,(apart s q p).symm,
      xi,(apart s r p).symm,xu,(apart s z p).symm,xd,apart s q l,yj,apart s q o,yv,
      apart s q k,(apart s r l).symm,iu,(apart s z l).symm,id,apart s r o,jv,
      apart s r k,(apart s z o).symm,ud,apart s z k]
  · simp [List.cons_subset,inB s h,inB s q,inB s r,inB s z,inB (Ear.flipSetup s) p,
      inB (Ear.flipSetup s) l,inB (Ear.flipSetup s) o,inB (Ear.flipSetup s) k]
  · simp [ax,xy,yi,ij,ju,uv,vd]
end Far
private def inner (c : Coloring 33) (g : Color) (L R : Mask 33) (a : Vertex 33) :=
  reach c g (allV L) (N c g (allV R) a)
private def ball (c : Coloring 33) (g : Color) (L R : Mask 33) (a : Vertex 33) :=
  reach c g (allV R) (inner c g L R a)
private theorem separatedBalls (t : Far c g B L R a d)
    (mi : i ∈ ball c g L R a) (mj : j ∈ ball c g R L d) : c.color i j ≠ g := by
  intro e
  obtain ⟨ir,y,k⟩ := Finset.mem_filter.mp mi
  obtain ⟨my,iy⟩ := Finset.mem_filter.mp k
  obtain ⟨yl,x,k⟩ := Finset.mem_filter.mp my
  obtain ⟨mx,yx⟩ := Finset.mem_filter.mp k
  obtain ⟨xr,ax⟩ := Finset.mem_filter.mp mx
  obtain ⟨jl,u,k⟩ := Finset.mem_filter.mp mj
  obtain ⟨mu,ju⟩ := Finset.mem_filter.mp k
  obtain ⟨ur,v,k⟩ := Finset.mem_filter.mp mu
  obtain ⟨mv,uv⟩ := Finset.mem_filter.mp k
  obtain ⟨vl,dv⟩ := Finset.mem_filter.mp mv
  exact t.long xr yl ir jl ur vl ax ((c.symmetric _ _).trans yx) ((c.symmetric _ _).trans iy)
    e ju uv ((c.symmetric _ _).trans dv)
private structure Sphere (c : Coloring 33) (g : Color) (M T U V : Group) : Prop where
  left : U ⊆ M
  right : V ⊆ T
  large : 5 ≤ U.card
  cover : ∀ i ∈ U, ∃ j ∈ V, c.color i j = g
  closed : ∀ i ∈ U, ∀ j ∈ T, c.color i j = g → j ∈ V
  protection : ∃ A ⊆ V, 5 ≤ A.card ∧ ∀ i ∈ M, ∀ j ∈ A, c.color i j = g → i ∈ U
private theorem sphere (s : Setup c g B L R) (ha : a ∈ allV L) :
    Sphere c g (allV L) (allV R) (inner c g L R a) (ball c g L R a) := by
  let A := N c g (allV R) a
  have large : 5 ≤ A.card := deg s ha
  have inc : A ⊆ ball c g L R a := by
    intro z mz
    have edge := (Finset.mem_filter.mp mz).2
    have ma : a ∈ inner c g L R a :=
      Finset.mem_filter.mpr ⟨ha,z,Finset.mem_filter.mpr ⟨mz,edge⟩⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mz).1,a,
      Finset.mem_filter.mpr ⟨ma,(c.symmetric _ _).trans edge⟩⟩
  have protect : ∀ i ∈ allV L, ∀ j ∈ A, c.color i j = g → i ∈ inner c g L R a :=
    fun _ mi j mj e => Finset.mem_filter.mpr ⟨mi,j,Finset.mem_filter.mpr ⟨mj,e⟩⟩
  refine ⟨Finset.filter_subset _ _,Finset.filter_subset _ _,?_,?_,?_,A,inc,large,protect⟩
  · obtain ⟨z,mz⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have later := deg (Ear.flipSetup s) (Finset.mem_filter.mp mz).1
    refine later.trans (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨mi,e⟩ := Finset.mem_filter.mp hi
    exact protect _ mi _ mz ((c.symmetric _ _).trans e)
  · intro i hi
    obtain ⟨_,j,mj⟩ := Finset.mem_filter.mp hi
    exact ⟨j,inc (Finset.mem_filter.mp mj).1,(Finset.mem_filter.mp mj).2⟩
  · intro i hi j hj e
    exact Finset.mem_filter.mpr ⟨hj,i,Finset.mem_filter.mpr ⟨hi,(c.symmetric _ _).trans e⟩⟩
variable {M T W Z : Group}
namespace Sphere
private theorem order (h : Sphere c g M T U V) : 10 ≤ U.card+V.card := by
  obtain ⟨A,sub,k,_⟩ := h.protection
  have := Finset.card_le_card sub
  have := h.large
  omega
private theorem apartBall (h : Sphere c g M T U V)
    (no : ∀ i ∈ V, ∀ j ∈ W, c.color i j ≠ g) : Disjoint U W := by
  apply Finset.disjoint_left.mpr
  intro i m n
  obtain ⟨j,mj,e⟩ := h.cover i m
  exact no j mj i n ((c.symmetric _ _).trans e)
private theorem flank (h : Sphere c g M T U V) (left : U ⊆ X) (right : V ⊆ Y)
    (inM : X ⊆ M) (inT : Y ⊆ T) (no : ∀ i ∈ V, ∀ j ∈ W, c.color i j ≠ g) :
    4*edges c g X Y ≤ 4*edges c g (X \ U) (Y \ V) +
      (U.card+V.card)*(U.card+V.card) +
      4*((U.card+V.card-10)*((X \ U) \ W).card) := by
  obtain ⟨A,sub,k,protect⟩ := h.protection
  have back : edges c g U (Y \ V) = 0 :=
    noEdges (fun _ m _ n e => (Finset.mem_sdiff.mp n).2
      (h.closed _ m _ (inT (Finset.mem_sdiff.mp n).1) e))
  let P := (X \ U) \ W
  have only : edges c g (X \ U) V = edges c g P V := by
    symm
    apply Finset.sum_subset Finset.sdiff_subset
    intro i m n
    have mw : i ∈ W := by
      by_contra k
      exact n (Finset.mem_sdiff.mpr ⟨m,k⟩)
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_of_forall_notMem (fun j t =>
      no j (Finset.mem_filter.mp t).1 i mw ((c.symmetric _ _).trans (Finset.mem_filter.mp t).2))
  have cost : edges c g P V ≤ (U.card+V.card-10)*P.card := by
    rw [Nat.mul_comm,←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i m
    obtain ⟨mi,ni⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp m).1
    have bound : N c g V i ⊆ V \ A := by
      intro j t
      obtain ⟨mj,e⟩ := Finset.mem_filter.mp t
      exact Finset.mem_sdiff.mpr ⟨mj,fun ma => ni (protect _ (inM mi) _ ma e)⟩
    have wa := Finset.card_sdiff_add_card_eq_card sub
    have wb := Finset.card_le_card bound
    have wc := h.large
    omega
  have lhs := split c g (show Disjoint (X \ U) U from Finset.sdiff_disjoint) Y
  rw [Finset.sdiff_union_of_subset left] at lhs
  have rhs (D : Group) := splitRight c g D (show Disjoint (Y \ V) V from Finset.sdiff_disjoint)
  simp only [Finset.sdiff_union_of_subset right] at rhs
  have sq : 4*edges c g U V ≤ (U.card+V.card)*(U.card+V.card) :=
    (Nat.mul_le_mul_left _ (upper _ _ _ _)).trans (square _ _)
  rw [lhs,rhs U,rhs (X \ U),back,only]
  unfold P at *
  omega
end Sphere
private theorem remove (s : Setup c g B L R) (left : U ⊆ allV L) (right : V ⊆ allV R)
    (large : 10 ≤ U.card + V.card) :
    4*(U.card+V.card)+edges c g (allV L \ U) (allV R \ V) < e c g B := by
  let A := allV L \ U
  let D := allV R \ V
  have subA : A ⊆ allV L := Finset.sdiff_subset
  have subD : D ⊆ allV R := Finset.sdiff_subset
  have ap : Apart (restrict A) (restrict D) :=
    fun i m => decide_eq_false (fun n => apart s (subA (of_decide_eq_true m)) (subD n) rfl)
  have fl : Free c g (verts (restrict A)) := by
    intro i hi j hj ne
    exact s.fl _ (List.mem_toFinset.mp (subA (of_decide_eq_true (mem_verts.mp hi))))
      _ (List.mem_toFinset.mp (subA (of_decide_eq_true (mem_verts.mp hj)))) ne
  have fr : Free c g (verts (restrict D)) := by
    intro i hi j hj ne
    exact s.fr _ (List.mem_toFinset.mp (subD (of_decide_eq_true (mem_verts.mp hi))))
      _ (List.mem_toFinset.mp (subD (of_decide_eq_true (mem_verts.mp hj)))) ne
  have cost : e c g (join (restrict A) (restrict D)) = edges c g A D := by
    rw [e_join c g ap,freeEdges fl,freeEdges fr,Nat.zero_add,
      cutSum c g ap,←List.sum_toFinset _ (distinctVerts _),vertsRestrict]
    apply Finset.sum_congr rfl
    intro i _
    rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
      ((distinctVerts _).filter _),List.toFinset_filter,vertsRestrict]
    simp only [N,decide_eq_true_eq]
  have eq : size (join (restrict A) (restrict D))+(U.card+V.card) = size B := by
    have l : A.card + U.card = size L :=
      (Finset.card_sdiff_add_card_eq_card left).trans (allSize _)
    have r : D.card + V.card = size R :=
      (Finset.card_sdiff_add_card_eq_card right).trans (allSize _)
    rw [size_join ap,sizeRestrict,sizeRestrict,s.split]
    omega
  have bip := bip_of_parts fl fr
  have lt : phi c g 4 (join (restrict A) (restrict D)) < phi c g 4 B := by
    have best := s.opt.best _ bip
    have least := s.opt.least _ bip
    omega
  unfold phi at lt
  rw [cost] at lt
  change 4*(U.card+V.card)+edges c g A D < e c g B
  omega
private def room (q r w : Nat) : Prop :=
  q ≤ r → q+r+w ≤ 32 → 16*q < q*q + 4*((q-10)*w) →
  q*q+r*r+w*w+4*((r-10)*w) ≤ 16*(q+r+w)
private instance (q r w : Nat) : Decidable (room q r w) := by unfold room; infer_instance
set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem roomTable : ∀ i j k : Fin 13, room (10+i.val) (10+j.val) k.val := by
  decide +kernel
private theorem notEnough {q r u v n : Nat}
    (a : 10 ≤ q) (b : 10 ≤ r) (ord : q ≤ r) (bound : q+r+(u+v) ≤ 32)
    (deletion : 16*q < q*q + 4*((q-10)*u))
    (total : 4*n ≤ q*q+r*r+(u+v)*(u+v)+4*((q-10)*u)+4*((r-10)*v))
    (profit : 4*(q+r+(u+v)) < n) : False := by
  have row : room q r (u+v) := by
    have k := roomTable ⟨q-10,by omega⟩ ⟨r-10,by omega⟩ ⟨u+v,by omega⟩
    change room (10+(q-10)) (10+(r-10)) (u+v) at k
    rwa [Nat.add_sub_of_le a,Nat.add_sub_of_le b] at k
  have inc := Nat.mul_le_mul_right u (show q-10 ≤ r-10 by omega)
  have del : 16*q < q*q + 4*((q-10)*(u+v)) := by rw [Nat.mul_add]; omega
  have limit := row ord bound del
  rw [Nat.mul_add (r-10)] at limit
  omega
private theorem ordered (s : Setup c g B L R) (bound : size B ≤ 32)
    (h : Sphere c g (allV L) (allV R) U V)
    (k : Sphere c g (allV R) (allV L) X Y)
    (no : ∀ i ∈ V, ∀ j ∈ Y, c.color i j ≠ g)
    (ord : U.card+V.card ≤ X.card+Y.card) : False := by
  let M := allV L
  let T := allV R
  let A := M \ U
  let D := T \ V
  let W := A \ Y
  let Z := D \ X
  have rev : ∀ j ∈ Y, ∀ i ∈ V, c.color j i ≠ g :=
    fun j mj i mi e => no i mi j mj ((c.symmetric _ _).trans e)
  have subY : Y ⊆ A := fun _ m => Finset.mem_sdiff.mpr
    ⟨k.right m,fun n => Finset.disjoint_left.mp (h.apartBall no) n m⟩
  have subX : X ⊆ D := fun _ m => Finset.mem_sdiff.mpr
    ⟨k.left m,Finset.disjoint_left.mp (k.apartBall rev) m⟩
  have len : U.card+V.card+(X.card+Y.card)+(W.card+Z.card) = size B := by
    have l : A.card + U.card = size L :=
      (Finset.card_sdiff_add_card_eq_card h.left).trans (allSize _)
    have r : D.card + V.card = size R :=
      (Finset.card_sdiff_add_card_eq_card h.right).trans (allSize _)
    have w : W.card + Y.card = A.card := Finset.card_sdiff_add_card_eq_card subY
    have z : Z.card + X.card = D.card := Finset.card_sdiff_add_card_eq_card subX
    rw [s.split]
    omega
  have first : 4*e c g B ≤ 4*edges c g A D + (U.card+V.card)*(U.card+V.card) +
      4*((U.card+V.card-10)*W.card) := by
    rw [total s]
    exact h.flank h.left h.right (Finset.Subset.refl _) (Finset.Subset.refl _) no
  have second : 4*edges c g A D ≤ 4*edges c g Z W + (X.card+Y.card)*(X.card+Y.card) +
      4*((X.card+Y.card-10)*Z.card) := by
    rw [swap _ _ A D]
    have t := k.flank subX subY Finset.sdiff_subset Finset.sdiff_subset
      (W := ∅) (by simp)
    rw [Finset.sdiff_empty] at t
    exact t
  have third : 4*edges c g Z W ≤ (W.card+Z.card)*(W.card+Z.card) := by
    rw [swap]
    exact (Nat.mul_le_mul_left _ (upper _ _ _ _)).trans (square _ _)
  have strict : 4*(U.card+V.card)+edges c g A D < e c g B :=
    remove s h.left h.right h.order
  have pos := h.order
  exact notEnough (u := W.card) (v := Z.card) (n := e c g B)
    pos k.order ord (len.le.trans bound) (by omega) (by omega) (by rw [len]; exact s.strict (by omega))
private theorem near (t : Far c g B L R a d) (bound : size B ≤ 32) : False := by
  have h := sphere t.s t.ha
  have k := sphere (Ear.flipSetup t.s) t.hd
  rcases Nat.le_total
      ((inner c g L R a).card+(ball c g L R a).card)
      ((inner c g R L d).card+(ball c g R L d).card) with e|e
  · exact ordered t.s bound h k (fun _ m _ n => separatedBalls t m n) e
  · exact ordered (Ear.flipSetup t.s) bound k h
      (fun _ m _ n f => separatedBalls t n m ((c.symmetric _ _).trans f)) e
private theorem fan (s : Setup c g B L R) (bound : size R ≤ 16)
    (sub : U ⊆ allV L) (hd : d ∈ allV R)
    (only : ∀ i ∈ U, ∀ j ∈ U, ∀ p ∈ allV R, c.color i p = g → c.color j p = g →
       i ≠ j → p = d) : U.card ≤ 3 := by
  let V := (allV R).erase d
  have lo : U.card*4 ≤ edges c g U V := by
    rw [←smul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro i m
    have p := deg s (sub m)
    have q := loseOne c g (allV R) i d
    unfold V
    omega
  have hi : edges c g V U ≤ V.card*1 := by
    rw [←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p mp
    obtain ⟨pd,mr⟩ := Finset.mem_erase.mp mp
    apply Finset.card_le_one.mpr
    intro i mi j mj
    obtain ⟨li,pi⟩ := Finset.mem_filter.mp mi
    obtain ⟨lj,pj⟩ := Finset.mem_filter.mp mj
    by_contra ne
    exact pd (only i li j lj p mr ((c.symmetric _ _).trans pi) ((c.symmetric _ _).trans pj) ne)
  have count : V.card+1 = size R := (Finset.card_erase_add_one hd).trans (allSize _)
  rw [swap] at lo
  omega
private theorem completeHits (s : Setup c g B L R) (l : size L ≤ 16) (r : size R ≤ 16)
    (al : U ⊆ allV L) (dr : V ⊆ allV R)
    (nu : U.Nonempty) (nv : V.Nonempty)
    (cross : ∀ i ∈ U, ∀ j ∈ V, c.color i j = g)
    (no : ∀ i ∈ U, ∀ j ∈ V, ¬PathOn c g B i j 4) : U.card + V.card ≤ 4 := by
  have one (a : Vertex 33) (ma : a ∈ U) (d : Vertex 33) (md : d ∈ V)
      (i : Vertex 33) (il : i ∈ allV L) (p : Vertex 33) (pr : p ∈ allV R)
      (ap : c.color a p = g) (ip : c.color i p = g) (id : c.color i d = g)
      (ne : a ≠ i) : p = d := by
    have ha := al ma
    have hd := dr md
    by_contra bad
    refine no a ma d md ⟨[a,p,i,d],?_,?_,rfl,rfl,rfl,?_⟩
    · simp [apart s ha pr,ne,apart s ha hd,(apart s il pr).symm,bad,apart s il hd]
    · simp [List.cons_subset,inB s ha,inB s il,inB (Ear.flipSetup s) pr,inB (Ear.flipSetup s) hd]
    · simp [ap,(c.symmetric _ _).trans ip,id]
  obtain ⟨a,ma⟩ := nu
  obtain ⟨d,md⟩ := nv
  have cu := fan s r al (dr md) (fun i mi j mj p mp ip jp ne =>
    one i mi d md j (al mj) p mp ip jp (cross j mj d md) ne)
  have cv := fan (Ear.flipSetup s) l dr (al ma) (by
    intro u mu v mv p mp up vp ne
    by_contra bad
    exact ne (one a ma v mv p mp u (dr mu) (cross a ma u mu)
      ((c.symmetric _ _).trans up) ((c.symmetric _ _).trans vp) (Ne.symm bad)))
  by_contra! overflow
  obtain ⟨i,mi,j,mj,ne⟩ := Finset.one_lt_card.mp (show 1 < U.card by omega)
  obtain ⟨u,mu,v,mv,uv⟩ := Finset.one_lt_card.mp (show 1 < V.card by omega)
  exact uv (one i mi v mv j (al mj) u (dr mu) (cross i mi u mu)
    (cross j mj u mu) (cross j mj v mv) ne)
private theorem contactsCard (c : Coloring 33) (g : Color) (x : Vertex 33) (L : Mask 33) :
    contacts c x g (verts L) = (N c g (allV L) x).card := by
  rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
    ((distinctVerts _).filter _),List.toFinset_filter]
  simp only [N,allV,decide_eq_true_eq]
private theorem hit (s : Setup c g B L R) (out : B x = false)
    (many : 5 ≤ contacts c x g (verts B)) : (N c g (allV R) x).Nonempty := by
  by_contra empty
  have miss : Miss c g x R :=
    fun i m e => empty ⟨i,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,e⟩⟩
  have cap : contacts c x g (verts B) ≤ 4 := by
    rw [←s.union] at out ⊢
    exact missedShorePrice (s.union.symm ▸ s.opt) s.fl s.fr out miss
  omega
theorem shortEar (s : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (out : B x = false) (many : 5 ≤ contacts c x g (verts B)) :
    ∃ q : Nat, (q=4 ∨ q=6) ∧ ∃ a ∈ verts L, ∃ d ∈ verts R,
      c.color x a = g ∧ c.color d x = g ∧ PathOn c g B a d q := by
  let U := N c g (allV L) x
  let V := N c g (allV R) x
  have al : U ⊆ allV L := Finset.filter_subset _ _
  have dr : V ⊆ allV R := Finset.filter_subset _ _
  have nu : U.Nonempty := hit (Ear.flipSetup s) out many
  have nv : V.Nonempty := hit s out many
  have xa : ∀ a ∈ U, c.color x a = g := fun _ m => (Finset.mem_filter.mp m).2
  have dx : ∀ d ∈ V, c.color d x = g := fun _ m =>
    (c.symmetric _ _).trans (Finset.mem_filter.mp m).2
  obtain ⟨l,r,b⟩ := s.sizeBounds avoid (even14OfAvoid avoid)
  by_contra bad
  have no (a : Vertex 33) (ha : a ∈ U) (d : Vertex 33) (hd : d ∈ V) (q : Nat)
      (len : q = 4 ∨ q = 6) : ¬ PathOn c g B a d q :=
    fun p => bad ⟨q,len,a,List.mem_toFinset.mp (al ha),d,List.mem_toFinset.mp (dr hd),
      xa a ha,dx d hd,p⟩
  have cross : ∀ i ∈ U, ∀ j ∈ V, c.color i j = g := by
    intro i mi j mj
    by_contra ne
    have eight : ¬ PathOn c g B i j 8 := fun p =>
      avoid (closeEar (W := [x]) p (by simp) (by simpa) rfl rfl rfl (by simp) (dx j mj) (xa i mi))
    exact near ⟨s,al mi,dr mj,ne,no i mi j mj 4 (.inl rfl),no i mi j mj 6 (.inr rfl),eight⟩ b
  have lim := completeHits s l r al dr nu nv cross (fun _ m _ n => no _ m _ n 4 (.inl rfl))
  rw [←shares s x,contactsCard,contactsCard] at many
  unfold U V at lim
  omega
end LargeSeed
theorem largeSeed (s : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9) (big : 27 ≤ Core.size B) :
    ∃ x : Vertex 33, B x=false ∧ 5 ≤ Repair.contacts c x g (Core.verts B) ∧
      (Core.size B=32 → 12 ≤ Repair.contacts c x g (Core.verts B)) ∧
      352 ≤ 2*Core.e c g B + 2*Core.size (outside B)*Repair.contacts c x g (Core.verts B) +
        Core.size (outside B)*(Core.size (outside B)-1) ∧
      ∃ q : Nat, (q=4 ∨ q=6) ∧ ∃ a ∈ Core.verts L, ∃ d ∈ Core.verts R,
        c.color x a=g ∧ c.color d x=g ∧ PathOn c g B a d q := by
  obtain ⟨x,out,many,last,budget⟩ := LargeSeed.maximizer s avoid big
  exact ⟨x,out,many,last,budget,LargeSeed.shortEar s avoid out many⟩
end Erdos556.Nine
end

-- NineLargeOrder
section
namespace Erdos556.Nine.Large
open Core Repair Detour Finset
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
    {P : List (Vertex 33)} {x a d u w z : Vertex 33} {b : Bool}
def rich (c : Coloring 33) (g : Color) (x : Vertex 33) (v : Fin 6 → Vertex 33) :=
  extra c g (v 0) (v 3) + extra c g (v 0) (v 5) + extra c g (v 2) (v 5) +
  extra c g (v 4) (v 1) + extra c g x (v 1) + extra c g x (v 2) +
  extra c g x (v 3) + extra c g x (v 4)
namespace Trial
variable (t : Trial c g B L R x a d P)
include t
theorem corner {i : Fin P.length} (side : L (P.get i) = !b)
    (one : (∑ j ∈ P.toFinset, arc c g L (P.get i) j) ≤ 1) :
    4 ≤ #(hot c g B L x P b) := by
  have e := t.seed.degreeSplit (t.seed.sub (P.get_mem i))
  suffices (∑ j ∈ exterior B P, arc c g L (P.get i) j) ≤ #(hot c g B L x P b) by omega
  simp only [arc,sum_boole,Nat.cast_id]
  apply card_le_card
  intro y my
  obtain ⟨m,n,h⟩ := mem_filter.mp my
  apply active_hot
  have hit : i ∈ labels c g P y :=
    mem_filter.mpr ⟨mem_univ _,(c.symmetric _ _).trans h⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨m,card_pos.mpr ⟨i,hit⟩⟩,?_⟩
  rw [side] at n
  revert n
  cases b <;> cases L y <;> simp
theorem chord (v : Fin 6 → Vertex 33) (eq : P = [v 0,v 1,v 2,v 3,v 4,v 5])
    (low : 12 ≤ e c g (restrict P.toFinset)+contacts c x g P)
    (high : 4 ≤ #(hot c g B L x P true) → 4 ≤ #(hot c g B L x P false) →
      13 ≤ e c g (restrict P.toFinset)+contacts c x g P) :
    5 ≤ rich c g x v ∧ (c.color (v 3) (v 0)=g ∨ c.color (v 5) (v 0)=g ∨
      c.color (v 5) (v 2)=g) := by
  subst P
  let Q := [v 0,v 1,v 2,v 3,v 4,v 5]
  have l0 : L (v 0)=true := (t.seed.atLabel ⟨0,by simp⟩).mpr (by simp)
  have l2 : L (v 2)=true := (t.seed.atLabel ⟨2,by simp⟩).mpr (by simp)
  have l4 : L (v 4)=true := (t.seed.atLabel ⟨4,by simp⟩).mpr (by simp)
  have l1 : L (v 1)=false := Bool.eq_false_iff.mpr fun h =>
    (by decide : ¬(1:Nat)%2=0) ((t.seed.atLabel ⟨1,by simp⟩).mp h)
  have l3 : L (v 3)=false := Bool.eq_false_iff.mpr fun h =>
    (by decide : ¬(3:Nat)%2=0) ((t.seed.atLabel ⟨3,by simp⟩).mp h)
  have l5 : L (v 5)=false := Bool.eq_false_iff.mpr fun h =>
    (by decide : ¬(5:Nat)%2=0) ((t.seed.atLabel ⟨5,by simp⟩).mp h)
  have sub : Q.toFinset ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (t.seed.sub (List.mem_toFinset.mp m))
  have ed : e c g (restrict Q.toFinset) =
      5+extra c g (v 0) (v 3)+extra c g (v 0) (v 5)+extra c g (v 2) (v 5)+extra c g (v 4) (v 1) := by
    have ch := t.seed.chain
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at ch
    obtain ⟨a,b,p,d,f⟩ := ch
    rw [t.seed.induced sub]
    unfold links shore
    simp only [sum_filter,Q,List.sum_toFinset _ t.seed.nd,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,arc,extra,l0,l1,l2,l3,l4,l5,a,p,f,c.symmetric (v 2) (v 1),b,
      c.symmetric (v 4) (v 3),d,c.symmetric (v 0) (v 3),c.symmetric (v 0) (v 5),
      c.symmetric (v 2) (v 5),c.symmetric (v 4) (v 1)]
    simp
    omega
  have cnt : contacts c x g Q =
      2+extra c g x (v 1)+extra c g x (v 2)+extra c g x (v 3)+extra c g x (v 4) := by
    have hd : c.color x (v 0)=g := by rw [show v 0=a from Option.some.inj t.seed.head];exact t.first
    have tl : c.color x (v 5)=g := by
      rw [c.symmetric,show v 5=d from Option.some.inj t.seed.last];exact t.last
    simp [contacts,Q,List.countP_cons,extra,hd,tl,c.symmetric (v 1) x,c.symmetric (v 2) x,
      c.symmetric (v 3) x,c.symmetric (v 4) x]
    omega
  change 12 ≤ e c g (restrict Q.toFinset)+contacts c x g Q at low
  rw [ed,cnt] at low
  refine ⟨by unfold rich;omega,?_⟩
  by_contra! bad
  obtain ⟨a,b,p⟩ := bad
  have left : 4 ≤ #(hot c g B L x Q false) := by
    apply t.corner (b:=false) (i:=⟨0,by simp⟩) l0
    change (∑ j ∈ Q.toFinset, arc c g L (v 0) j) ≤ 1
    unfold Q
    rw [List.sum_toFinset _ t.seed.nd]
    simp [arc,l0,l1,l2,l3,l4,l5,c.symmetric (v 0) (v 3),c.symmetric (v 0) (v 5),a,b]
    split <;> omega
  have right : 4 ≤ #(hot c g B L x Q true) := by
    apply t.corner (b:=true) (i:=⟨5,by simp⟩) l5
    change (∑ j ∈ Q.toFinset, arc c g L (v 5) j) ≤ 1
    unfold Q
    rw [List.sum_toFinset _ t.seed.nd]
    simp [arc,l0,l1,l2,l3,l4,l5,b,p]
    split <;> omega
  have q : 13 ≤ e c g (restrict Q.toFinset)+contacts c x g Q := high right left
  have bd (u w) : extra c g u w ≤ 1 := by unfold extra;split <;> omega
  rw [ed] at q
  have top : contacts c x g Q ≤ 6 := List.countP_le_length
  have tail := bd (v 4) (v 1)
  simp only [extra,if_neg a,if_neg b,if_neg p] at q tail
  omega
end Trial
def zone (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) (i : Vertex 33) :=
  U.filter fun j => L i ≠ L j ∧ c.color i j = g
theorem zone_card (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) (i : Vertex 33) :
    #(zone c g L U i) = deg c g L U i := by
  simp only [zone,deg,arc,sum_boole,Nat.cast_id]
def hv (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (U : Group) :=
  U.filter fun i => 2 ≤ count c g P i
structure Locked (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (x a d : Vertex 33) (P : List (Vertex 33)) : Prop where
  trial : Trial c g B L R x a d P
  len : P.length=6
  independent : ∀ u ∈ positive c g P (exterior B P),
    ∀ z ∈ zone c g L (exterior B P) u, z ∉ positive c g P (exterior B P)
  shared : ∀ u ∈ positive c g P (exterior B P),
    ∀ w ∈ positive c g P (exterior B P), u ≠ w →
    ∀ z ∈ zone c g L (exterior B P) u, z ∈ zone c g L (exterior B P) w →
    count c g P u = 1 ∧ count c g P w = 1 ∧ labels c g P u = labels c g P w
private theorem representatives {α : Type} (S : Group)
    (f : Vertex 33 → α) :
    ∃ D ⊆ S, Set.InjOn f D ∧ ∀ y ∈ S, ∃ z ∈ D, f z=f y := by
  classical
  let A := S.powerset.filter fun U : Group => Set.InjOn f U
  have h : ∅ ∈ A := by simp [A]
  obtain ⟨D,m,top⟩ := exists_max_image A Finset.card ⟨_,h⟩
  obtain ⟨s,i⟩ := mem_filter.mp m
  have sub := mem_powerset.mp s
  refine ⟨D,sub,i,?_⟩
  intro y my
  by_contra! bad
  have no : y ∉ D := fun p => bad y p rfl
  have u : insert y D ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset my sub),?_⟩
    intro p hp q hq e
    rcases mem_insert.mp hp with rfl|h <;> rcases mem_insert.mp hq with rfl|k
    · rfl
    · exact False.elim (bad q k e.symm)
    · exact False.elim (bad p h e)
    exact i h k e
  have a := top _ u
  rw [card_insert_of_notMem no] at a
  omega
namespace Locked
variable (k : Locked c g B L R x a d P)
include k
theorem rooms {D : Group} (sub : D ⊆ positive c g P (exterior B P))
    (inj : Set.InjOn (labels c g P) D)
    (h : ∀ i ∈ D, count c g P i=1) :
    let U := exterior B P
    let T := positive c g P U
    let H := hv c g P U
    let Z := U \ T
    let f := deg c g L U
    (∑ i ∈ H, f i) + 4*#D ≤ #Z ∧
      (∀ b, 2*#(shore H L (!b)) ≤ #(shore Z L b)) := by
  intro U T H Z f
  let N := zone c g L U
  have ht : H ⊆ T := fun i hi => by
    obtain ⟨m,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,show 0 < count c g P i by omega⟩
  have sep : Disjoint H D := by
    apply disjoint_left.mpr
    intro i hi di
    have u := (mem_filter.mp hi).2
    have v := h _ di;omega
  have ts : H ∪ D ⊆ T := union_subset ht sub
  have dis : ((H ∪ D : Group) : Set (Vertex 33)).PairwiseDisjoint N := by
    intro i mi j mj ne
    apply disjoint_left.mpr
    intro z zi zj
    obtain ⟨a,b,e⟩ := k.shared i (ts mi) j (ts mj) ne z zi zj
    have only {i} (m : i ∈ H ∪ D) (e : count c g P i=1) : i ∈ D := by
      refine (mem_union.mp m).resolve_left ?_
      intro l;have := (mem_filter.mp l).2;omega
    exact ne (inj (only mi a) (only mj b) e)
  have counting (A : Group) (p : A ⊆ H ∪ D) :
      (∑ i ∈ A, f i) = #(A.biUnion N) := by
    rw [card_biUnion (show (A : Set (Vertex 33)).PairwiseDisjoint N from
      fun _ mi _ mj => dis (p mi) (p mj))]
    exact sum_congr rfl fun i _ => (zone_card _ _ _ _ _).symm
  have into {i j} (mi : i ∈ T) (mj : j ∈ N i) : j ∈ Z :=
    mem_sdiff.mpr ⟨(mem_filter.mp mj).1,k.independent i mi j mj⟩
  constructor
  · have cap : (∑ i ∈ H ∪ D, f i) ≤ #Z := by
      rw [counting _ (Subset.refl _)]
      apply card_le_card
      intro j mj
      obtain ⟨i,mi,r⟩ := mem_biUnion.mp mj
      exact into (ts mi) r
    rw [sum_union sep] at cap
    have floor : 4*#D ≤ ∑ i ∈ D, f i := by
      rw [Nat.mul_comm,← Nat.nsmul_eq_mul,←sum_const]
      apply sum_le_sum
      intro i mi
      have m := (mem_filter.mp (sub mi)).1
      have a := k.trial.seed.degreeSplit (List.mem_toFinset.mp (mem_sdiff.mp m).1)
      have b : (∑ j ∈ P.toFinset, arc c g L i j) ≤ count c g P i := by
        rw [pathCount c g i k.trial.seed.nd]
        simp only [arc,sum_boole,Nat.cast_id]
        exact card_le_card fun j mj => mem_filter.mpr
          ⟨(mem_filter.mp mj).1,(mem_filter.mp mj).2.2⟩
      change 5 ≤ f i + _ at a
      have := h _ mi
      omega
    omega
  intro b
  have su : shore H L (!b) ⊆ H := filter_subset ..
  have bound : 2*#(shore H L (!b)) ≤ ∑ i ∈ shore H L (!b), f i := by
    rw [Nat.mul_comm,← Nat.nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun i mi => k.trial.seed.exteriorDegree (mem_filter.mp (su mi)).1
  rw [counting _ (su.trans subset_union_left)] at bound
  apply bound.trans (card_le_card ?_)
  intro j mj
  obtain ⟨i,mi,r⟩ := mem_biUnion.mp mj
  refine mem_filter.mpr ⟨into (ht (su mi)) r,?_⟩
  have e := (mem_filter.mp r).2.1
  rw [(mem_filter.mp mi).2] at e
  revert e;cases b <;> cases L j <;> simp
theorem margin :
    let U := exterior B P
    let T := positive c g P U
    let H := hv c g P U
    let S := T \ H
    let f := deg c g L U
    2*#H ≤ (∑ i ∈ H, f i) ∧ 16 ≤ 3*#H + #S ∧
      64 ≤ 3*(∑ i ∈ H, f i) + 4*#S := by
  intro U T H S f
  have ht : H ⊆ T := fun i hi => by
    obtain ⟨m,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,show 0 < count c g P i by omega⟩
  have hu : H ⊆ U := filter_subset ..
  have tt : T ⊆ U := filter_subset ..
  have singleton (i) (mi : i ∈ S) : count c g P i=1 := by
    obtain ⟨p,n⟩ := mem_sdiff.mp mi
    obtain ⟨u,l⟩ := mem_filter.mp p
    have : ¬2 ≤ count c g P i := fun a => n (mem_filter.mpr ⟨u,a⟩)
    omega
  have total : (∑ i ∈ U, count c g P i) = (∑ i ∈ H, count c g P i) + #S := by
    have a : (∑ i ∈ T, count c g P i) = (∑ i ∈ U, count c g P i) := by
      apply sum_subset tt
      intro i mi e
      exact Nat.eq_zero_of_not_pos fun h => e (mem_filter.mpr ⟨mi,h⟩)
    rw [←a,←union_sdiff_of_subset ht,sum_union disjoint_sdiff]
    have eq : (∑ i ∈ S, count c g P i)=∑ _i ∈ S, (1:Nat) := sum_congr rfl singleton
    rw [eq,sum_const];simp
  have cap (i) (mi : i ∈ H) : count c g P i ≤ 3 := by
    have a := k.trial.seed.countBound (hu mi)
    unfold Seed.threshold at a
    rw [k.len] at a
    split at a <;> exact a
  have m : 16+loss c g L U ≤ (∑ i ∈ H, count c g P i) + #S := by
    have a := k.trial.totals.2.2.1
    change 4*P.length+1+loss c g L U ≤ _+(∑ i ∈ U, count c g P i) at a
    have b := k.trial.cap
    rw [k.len,total] at a
    rw [k.len] at b
    omega
  refine ⟨?_,?_,?_⟩
  · rw [Nat.mul_comm,←Nat.nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun i mi => k.trial.seed.exteriorDegree (hu mi)
  · have q : (∑ i ∈ H, count c g P i) ≤ ∑ _i ∈ H, (3:Nat) := sum_le_sum cap
    rw [sum_const,Nat.nsmul_eq_mul] at q
    omega
  · have q : (∑ i ∈ H, 4*count c g P i) ≤ (∑ i ∈ H, (3*f i + 4*(4-f i))) := by
      apply sum_le_sum
      intro i mi
      have := cap _ mi
      omega
    rw [←Finset.mul_sum,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at q
    have r : (∑ i ∈ H, (4-f i)) ≤ loss c g L U := sum_le_sum_of_subset hu
    omega
theorem sizes (avoid : ¬HasMonoCycle c 9) (b : Bool) :
    3 ≤ #(shore P.toFinset L b) ∧ #(shore (exterior B P) L b) ≤ 13 := by
  have three : 3 ≤ #(shore P.toFinset L b) := by
    obtain ⟨d,e⟩ := splitShore P.toFinset L
    have q := card_union_of_disjoint d
    rw [e,List.toFinset_card_of_nodup k.trial.seed.nd,k.len] at q
    have l := k.trial.seed.shoreBound true
    have r := k.trial.seed.shoreBound false
    rw [k.len] at l r
    change _ ≤ 3 at l
    change _ ≤ 3 at r
    cases b <;> omega
  let T := if b then L else R
  have inside : shore P.toFinset L b ∪ shore (exterior B P) L b ⊆ (verts T).toFinset := by
    intro i mi
    have p : i ∈ (verts B).toFinset ∧ L i=b := by
      rcases mem_union.mp mi with m|m
      · obtain ⟨q,e⟩ := mem_filter.mp m
        exact ⟨List.mem_toFinset.mpr (k.trial.seed.sub (List.mem_toFinset.mp q)),e⟩
      obtain ⟨q,e⟩ := mem_filter.mp m
      exact ⟨(mem_sdiff.mp q).1,e⟩
    have v := mem_verts.mp (List.mem_toFinset.mp p.1)
    rw [← k.trial.seed.core.union] at v
    apply List.mem_toFinset.mpr
    apply mem_verts.mpr
    cases b <;> simp_all only [T,join,Bool.or_eq_true,Bool.false_eq_true,false_or,if_false,if_true]
  have sep : Disjoint (shore P.toFinset L b) (shore (exterior B P) L b) := by
    apply disjoint_left.mpr
    intro i m n
    exact (mem_sdiff.mp (mem_filter.mp n).1).2 (mem_filter.mp m).1
  have bd := card_le_card inside
  rw [card_union_of_disjoint sep,List.toFinset_card_of_nodup (distinctVerts _),verts_length] at bd
  obtain ⟨l,r,_⟩ := k.trial.seed.core.sizeBounds avoid (even14OfAvoid avoid)
  refine ⟨three,?_⟩
  unfold T at bd;split at bd <;> omega
theorem force (avoid : ¬HasMonoCycle c 9)
    {D : Group} (small : #D ≤ 2) (one : ∀ i ∈ D, count c g P i=1)
    (cover : ∀ y ∈ positive c g P (exterior B P) \ hv c g P (exterior B P),
       ∃ z ∈ D, labels c g P z = labels c g P y) (b : Bool) :
    2 ≤ #(shore (hv c g P (exterior B P)) L b) := by
  let M := D.biUnion (labels c g P)
  have few : #(M.image P.get) ≤ 2 := by
    apply card_image_le.trans
    have e : (∑ i ∈ D, #(labels c g P i)) = ∑ _i ∈ D, (1:Nat) := sum_congr rfl one
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at e
    exact card_biUnion_le.trans (e.le.trans small)
  have miss : ¬ shore P.toFinset L (!b) ⊆ M.image P.get := by
    intro e
    have a := (k.sizes avoid (!b)).1.trans (card_le_card e)
    omega
  obtain ⟨y,my,ny⟩ := not_subset.mp miss
  obtain ⟨r,h⟩ := mem_filter.mp my
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp r)
  have lower : 2 ≤ need P.length b := by
    rw [k.len];cases b <;> decide
  apply (lower.trans (k.trial.seed.labelFloor j h)).trans
  apply card_le_card
  intro w mw
  obtain ⟨a,e⟩ := mem_filter.mp mw
  obtain ⟨m,l⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨?_,l⟩
  by_contra bad
  obtain ⟨z,mz,f⟩ := cover w (mem_sdiff.mpr ⟨m,bad⟩)
  exact ny (mem_image.mpr ⟨j,mem_biUnion.mpr ⟨z,mz,by rwa [f]⟩,rfl⟩)
theorem singleSide {u w : Vertex 33} (mu : u ∈ positive c g P (exterior B P))
    (mw : w ∈ positive c g P (exterior B P))
    (e : labels c g P u=labels c g P w) : L u=L w := by
  obtain ⟨p,h⟩ := mem_filter.mp mu
  obtain ⟨j,mj⟩ := card_pos.mp h
  have n : j ∈ labels c g P w := by rwa [←e]
  have side {z} (mz : z ∈ exterior B P) (hit : j ∈ labels c g P z) :
      L z ≠ L (P.get j) := by
    obtain ⟨a,s⟩ := mem_sdiff.mp mz
    exact k.trial.seed.acrossCore (List.mem_toFinset.mp a) (k.trial.seed.sub (P.get_mem j))
      (fun eq => s (List.mem_toFinset.mpr (eq.symm ▸ P.get_mem j))) (mem_filter.mp hit).2
  have a := side p mj
  have b := side (mem_filter.mp mw).1 n
  revert a b;cases L u <;> cases L w <;> cases L (P.get j) <;> simp
theorem impossible (avoid : ¬HasMonoCycle c 9) : False := by
  let U := exterior B P
  let T := positive c g P U
  let H := hv c g P U
  let S := T \ H
  let Z := U \ T
  let E := ∑ i ∈ H, deg c g L U i
  have ht : H ⊆ T := fun i hi => by
    obtain ⟨m,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,show 0 < count c g P i by omega⟩
  have tt : T ⊆ U := filter_subset ..
  have st : S ⊆ T := sdiff_subset
  have total : #H+#S+#Z ≤ 26 := by
    have a : #S+#H=#T := card_sdiff_add_card_eq_card ht
    have b : #Z+#T=#U := card_sdiff_add_card_eq_card tt
    have l : P.length+#U=size B := k.trial.totals.1
    have r := (k.trial.seed.core.sizeBounds avoid (even14OfAvoid avoid)).2.2
    rw [k.len] at l;omega
  obtain ⟨D,sub,inj,cover⟩ := representatives S (labels c g P)
  have one (i) (mi : i ∈ D) : count c g P i=1 := by
    obtain ⟨p,n⟩ := mem_sdiff.mp (sub mi)
    obtain ⟨u,l⟩ := mem_filter.mp p
    have : ¬2 ≤ count c g P i := fun a => n (mem_filter.mpr ⟨u,a⟩)
    omega
  obtain ⟨cap,side⟩ := k.rooms (sub.trans st) inj one
  obtain ⟨minD,minA,minW⟩ := k.margin
  change E+4*#D ≤ #Z at cap
  change 2*#H ≤ E at minD
  change 16 ≤ 3*#H+#S at minA
  change 64 ≤ 3*E+4*#S at minW
  have small : #D ≤ 2 := by omega
  have both (b) : 2 ≤ #(shore H L b) := k.force avoid small one cover b
  have heavy : 4 ≤ #H := by
    obtain ⟨d,e⟩ := splitShore H L
    have q := card_union_of_disjoint d
    rw [e] at q
    have a := both true
    have b := both false
    omega
  have nonempty : 0 < #S := by omega
  obtain ⟨w,mw⟩ := card_pos.mp nonempty
  obtain ⟨u,mu,hu⟩ := cover w mw
  have unique : #D ≤ 1 := by omega
  have few : #S ≤ 9 := by
    let b := L w
    have inS : S ⊆ shore U L b := by
      intro y my
      obtain ⟨z,mz,e⟩ := cover y my
      have eq := card_le_one.mp unique _ mz _ mu
      subst z
      exact mem_filter.mpr ⟨tt (st my),k.singleSide (st my) (st mw) (e.symm.trans hu)⟩
    have jt : S ∪ shore Z L b ⊆ shore U L b :=
      union_subset inS fun _ m => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp m).1).1,
        (mem_filter.mp m).2⟩
    have sep : Disjoint S (shore Z L b) :=
      disjoint_left.mpr fun _ m n => (mem_sdiff.mp (mem_filter.mp n).1).2 (st m)
    have bd := (card_le_card jt).trans (k.sizes avoid b).2
    rw [card_union_of_disjoint sep] at bd
    have two := both (!b)
    have rooms : 2*#(shore H L (!b)) ≤ #(shore Z L b) := side b
    omega
  have pos : 0 < #D := card_pos.mpr ⟨u,mu⟩
  omega
end Locked
def arch (c : Coloring 33) (g : Color) (B : Mask 33) (x : Vertex 33) (q : Nat) :=
  ∃ a d, c.color x a=g ∧ c.color d x=g ∧ PathOn c g B a d q
private theorem longest (avoid : ¬ HasMonoCycle c 9) (out : B x=false)
    (start : ∃ q : Nat, (q=4 ∨ q=6) ∧ arch c g B x q) :
    ∃ q : Nat, (q=4 ∨ q=6) ∧ arch c g B x q ∧ ¬ arch c g B x (q+2) := by
  by_cases h : arch c g B x 6
  · refine ⟨6,Or.inr rfl,h,?_⟩
    rintro ⟨a,d,e,f,p⟩
    exact avoid (closeEar (W:=[x]) p (by simp) (by simpa) rfl rfl rfl (by simp) f e)
  obtain ⟨q,r|r,p⟩ := start
  · subst q;exact ⟨4,Or.inl rfl,p,h⟩
  subst q;exact False.elim (h p)
theorem trialOfArch (s : Setup c g B L R) (out : B x=false)
    {q : Nat} (len : q=4 ∨ q=6) (h : L a=true)
    (f : c.color x a=g) (l : c.color d x=g) (p : PathOn c g B a d q)
    (block : ¬ arch c g B x (q+2)) :
    ∃ P, Trial c g B L R x a d P := by
  obtain ⟨P,nd,sub,rfl,hd,tl,ch⟩ := p
  refine ⟨P,⟨s,h,nd,sub,hd,tl,ch,by omega,by omega,fun r => block ⟨a,d,f,l,r⟩⟩,
    len,out,f,l,?_⟩
  intro Q n m e chain
  have nz : Q ≠ [] := by intro w;rw [w,List.length_nil] at e;omega
  obtain ⟨beg,rest⟩ := List.isChain_cons.mp chain
  obtain ⟨mid,_,fin⟩ := List.isChain_append.mp rest
  refine block ⟨Q.head nz,Q.getLast nz,beg _ ?_,fin _ ?_ x rfl,
    Q,n,m,e,List.head?_eq_some_head nz,List.getLast?_eq_some_getLast nz,mid⟩
  · rw [List.head?_append,List.head?_eq_some_head nz];rfl
  exact List.getLast?_eq_some_getLast nz
theorem select (s : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9) (out : B x=false)
    (start : ∃ q : Nat, (q=4 ∨ q=6) ∧ arch c g B x q) :
    ∃ a d P, Trial c g B L R x a d P ∨ Trial c g B R L x a d P := by
  obtain ⟨q,len,⟨a,d,f,l,p⟩,block⟩ := longest avoid out start
  have part : L a=true ∨ R a=true := by
    obtain ⟨P,_,sub,_,hd,_⟩ := p
    have m := mem_verts.mp (sub (List.mem_of_mem_head? hd))
    rwa [←s.union,join,Bool.or_eq_true] at m
  rcases part with h|h
  · obtain ⟨P,t⟩ := trialOfArch s out len h f l p block
    exact ⟨a,d,P,Or.inl t⟩
  obtain ⟨P,t⟩ := trialOfArch (Ear.flipSetup s) out len h f l p block
  exact ⟨a,d,P,Or.inr t⟩
namespace Trial
variable (t : Trial c g B L R x a d P)
include t
theorem lock (len : P.length=6)
    (low : 12 ≤ e c g (restrict P.toFinset)+contacts c x g P)
    (high : 4 ≤ #(hot c g B L x P true) → 4 ≤ #(hot c g B L x P false) →
      13 ≤ e c g (restrict P.toFinset)+contacts c x g P) :
    Locked c g B L R x a d P := by
  let v := fun i : Fin 6 => P.get (i.cast len.symm)
  have eq : P = [v 0,v 1,v 2,v 3,v 4,v 5] := by
    apply List.ext_get len
    intro n hn _
    have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨bd,good⟩ := t.chord v eq low high
  have forbid {u w} (mu : u ∈ exterior B P) (mw : w ∈ exterior B P)
      (ne : u ≠ w) {i j : Fin P.length}
      (hit : i ∈ labels c g P u) (hit' : j ∈ labels c g P w) (ij : i ≠ j) :
      ¬ ((i.val%2 ≠ j.val%2 ∧ c.color u w=g) ∨
          (i.val%2 = j.val%2 ∧ ∃ z ∈ exterior B P, z ≠ u ∧ z ≠ w ∧
            c.color u z=g ∧ c.color z w=g)) := by
    intro h
    exact t.detour v eq bd good mu mw ne (i.cast len) (j.cast len)
      (fun p => ij (Fin.cast_injective len p)) (mem_filter.mp hit).2 (mem_filter.mp hit').2 h
  have side {u} (mu : u ∈ exterior B P) {i : Fin P.length} (hit : i ∈ labels c g P u) :
      L u=true ↔ (i.val+1)%2=0 := (t.label mu (oldHit hit)).2.1
  refine ⟨t,len,?_,?_⟩
  · intro u mu w mw pos
    obtain ⟨m,s,e⟩ := mem_filter.mp mw
    obtain ⟨n,h⟩ := mem_filter.mp mu
    obtain ⟨i,hi⟩ := card_pos.mp h
    obtain ⟨j,hj⟩ := card_pos.mp (mem_filter.mp pos).2
    have diff : i.val%2 ≠ j.val%2 := by
      have a := side n hi
      have b := side m hj
      revert s a b
      cases L u <;> cases L w <;> simp <;> omega
    exact forbid n m (fun e => s (congrArg L e)) hi hj (fun p => diff (by rw [p]))
      (Or.inl ⟨diff,e⟩)
  · intro u mu w mw ne z zu zw
    obtain ⟨m,s,e⟩ := mem_filter.mp zu
    obtain ⟨_,s',e'⟩ := mem_filter.mp zw
    obtain ⟨a,h⟩ := mem_filter.mp mu
    obtain ⟨b,h'⟩ := mem_filter.mp mw
    have same (i) (hi : i ∈ labels c g P u) (j) (hj : j ∈ labels c g P w) : i=j := by
      have p : i.val%2=j.val%2 := by
        have r := side a hi
        have q := side b hj
        revert s s' r q
        cases L u <;> cases L w <;> cases L z <;> simp <;> omega
      by_contra ij
      exact forbid a b ne hi hj ij (Or.inr ⟨p,z,m,fun e => s (congrArg L e.symm),
        fun e => s' (congrArg L e.symm),e,(c.symmetric _ _).trans e'⟩)
    obtain ⟨i,hi⟩ := card_pos.mp h
    obtain ⟨j,hj⟩ := card_pos.mp h'
    have eq := same i hi j hj
    subst j
    have au : labels c g P u={i} := eq_singleton_iff_unique_mem.mpr
      ⟨hi,fun l ml => same _ ml _ hj⟩
    have aw : labels c g P w={i} := eq_singleton_iff_unique_mem.mpr
      ⟨hj,fun l ml => (same _ hi _ ml).symm⟩
    exact ⟨card_eq_one.mpr ⟨_,au⟩,card_eq_one.mpr ⟨_,aw⟩,au.trans aw.symm⟩
theorem impossible (avoid : ¬ HasMonoCycle c 9) (big : 27 ≤ size B)
    (five : 5 ≤ contacts c x g (verts B))
    (twelve : size B=32 → 12 ≤ contacts c x g (verts B))
    (mass : 352 ≤ 2*e c g B + 2*size (Nine.outside B)*contacts c x g (verts B) +
      size (Nine.outside B)*(size (Nine.outside B)-1)) : False := by
  obtain ⟨len,low,high⟩ := t.residual avoid big five twelve mass
  exact (t.lock len low high).impossible avoid
end Trial
end Erdos556.Nine.Large
namespace Erdos556.Nine
open Core Repair
theorem largeImpossible {c : Coloring 33} {g : Color} {B L R : Mask 33}
    (s : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9) (big : 27 ≤ size B) : False := by
  obtain ⟨x,out,five,twelve,mass,q,len,a,_,d,_,f,l,p⟩ := largeSeed s avoid big
  obtain ⟨_,_,_,t|t⟩ := Large.select s avoid out ⟨q,len,a,d,f,l,p⟩
  · exact t.impossible avoid big five twelve mass
  exact t.impossible avoid big five twelve mass
end Erdos556.Nine
end
end

section
open Erdos556 Erdos556.Core Erdos556.Nine
theorem result : CycleSubgoals.H1 := by
  intro law c sy avoid
  letI : Fact CycleLaws.H1 := ⟨law⟩
  dsimp only
  intro g B hyp
  let d : Coloring 33 := ⟨c,sy⟩
  obtain ⟨de,t,ok,best,least,pos⟩ := hyp
  have opt : Optimal d g 4 (Bip d g) B := ⟨ok,best,least⟩
  obtain ⟨L,R,ap,u,fl,fr,el,s,bd⟩ := shores opt.ok
  have ss : Setup d g B L R := by
    refine ⟨de,t,opt,ap,u,fl,fr,el,s,bd,pos,fun _ hi => insidePrice opt (mem_verts.mp hi),?_⟩
    by_cases empty : size B = 0
    · exact .inl empty
    · have pr : 4 * size B < e d g B := pos (show 0 < size B by omega)
      rw [s] at pr ⊢
      exact .inr (Erdos556.Nine.smallSide _ _ (lt_of_lt_of_le pr bd))
  exact Blocks.residual ss avoid
end

section
open Erdos556 Erdos556.Core Erdos556.Nine
theorem resultLarge : CycleSubgoals.H2 := by
  intro law c sy avoid
  letI : Fact CycleLaws.H1 := ⟨law⟩
  dsimp only
  intro g B hyp
  let d : Coloring 33 := ⟨c,sy⟩
  obtain ⟨de,t,ok,best,least,pos⟩ := hyp
  have opt : Optimal d g 4 (Bip d g) B := ⟨ok,best,least⟩
  obtain ⟨L,R,ap,u,fl,fr,el,s,bd⟩ := shores opt.ok
  have ss : Setup d g B L R := by
    refine ⟨de,t,opt,ap,u,fl,fr,el,s,bd,pos,fun _ hi => insidePrice opt (mem_verts.mp hi),?_⟩
    by_cases empty : size B = 0
    · exact .inl empty
    · have pr : 4 * size B < e d g B := pos (show 0 < size B by omega)
      rw [s] at pr ⊢
      exact .inr (Erdos556.Nine.smallSide _ _ (lt_of_lt_of_le pr bd))
  exact largeImpossible ss avoid
end

end CyclePart1

namespace CyclePart3
/-
本文件改编自 vinnor 编写并发布的三色圈 Ramsey 数上界 Lean 证明。
https://github.com/vinnor/proof-ledger/tree/76eb2acc6d9888f388fe8d6e65523c21ba123f00/erdos/erdos-556/lean
MIT License

Copyright (c) 2026 vinnor

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Spec
section
namespace Erdos556

abbrev Vertex (m : Nat) := Fin m
abbrev Color := Fin 3

structure Coloring (m : Nat) where
  color : Vertex m → Vertex m → Color
  symm : ∀ x y, color x y = color y x

def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def HasMonoCycle {m : Nat} (c : Coloring m) (n : Nat) : Prop :=
  ∃ (f : Fin n → Vertex m) (k : Color),
    (∀ i j, f i = f j → i = j) ∧
    ∀ i, c.color (f i) (f (next i)) = k

def RamseyCycle (n m : Nat) : Prop :=
  ∀ c : Coloring m, HasMonoCycle c n

def Statement : Prop :=
  ∀ n : Nat, 4 ≤ n → RamseyCycle n (4 * n - 3)

end Erdos556
end

-- Foundation
section
namespace Erdos556
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.symmetric {m : Nat} (c : Coloring m) (x y : Vertex m) :
    c.color x y = c.color y x :=
  c.symm x y

variable {n : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_lt {i : Fin n} (h : i.val + 1 < n) :
    (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_last {i : Fin n} (h : i.val + 1 = n) :
    (next i).val = 0 := by
  change (i.val + 1) % n = 0
  rw [h, Nat.mod_self]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_ne_self (hn : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [next_val_of_lt hi] at he
    omega
  · have hl : i.val + 1 = n := by omega
    rw [next_val_of_last hl] at he
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem statement_iff_int :
    Statement ↔ ∀ z : Int, 4 ≤ z → RamseyCycle z.toNat (4 * z - 3).toNat := by
  constructor
  · intro h z hz
    have hm : (4 * z - 3).toNat = 4 * z.toNat - 3 := by omega
    rw [hm]
    exact h z.toNat (by omega)
  · intro h n hn
    have hm : (4 * (n : Int) - 3).toNat = 4 * n - 3 := by omega
    have hc := h n (by omega)
    rw [hm, Int.toNat_natCast] at hc
    exact hc

end Erdos556
end

-- GraphBridge
section
namespace Erdos556

variable {n : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_eq_add_one (hn : 2 ≤ n) [NeZero n] (i : Fin n) : next i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n from hn)]
  rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cycleGraph_adj_iff_next (hn : 2 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔ a = next b ∨ b = next a := by
  match n with
  | 0 | 1 => omega
  | t + 2 =>
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add',
      next_eq_add_one hn b, next_eq_add_one hn a]

variable {m : Nat}

def Coloring.colourGraph (c : Coloring m) (k : Color) : SimpleGraph (Vertex m) where
  Adj x y := x ≠ y ∧ c.color x y = k
  symm := ⟨fun x y h => ⟨Ne.symm h.1, (c.symm y x).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance Coloring.decidableColourGraph (c : Coloring m) (k : Color) :
    DecidableRel (c.colourGraph k).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ c.color x y = k))

end Erdos556
end

-- OddRepair
section
namespace Erdos556.Repair

variable {m : Nat} {c : Coloring m} {r : Color}
variable {C X A B : List (Vertex m)} {x : Vertex m}
variable {F : List (List (Vertex m))}

def ValidChunk (c : Coloring m) (r : Color) (C A : List (Vertex m)) : Prop :=
  ∃ h : A ≠ [], A.head h ∈ C ∧ A.getLast h ∈ C ∧
    A.IsChain (fun a b => c.color a b = r)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem distinctReps (f : List (Vertex m) → Vertex m)
    (h : F.flatten.Nodup) (hf : ∀ A ∈ F, f A ∈ A) : (F.map f).Nodup := by
  induction F with
  | nil => simp
  | cons A F ih =>
    rw [List.flatten_cons,List.nodup_append] at h
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2.1 (fun B hb => hf B (by simp [hb]))⟩
    intro he
    obtain ⟨B,hB,e⟩ := List.mem_map.mp he
    exact h.2.2 _ (hf A (by simp)) _
      (List.mem_flatten.mpr ⟨B,hB,hf B (by simp [hB])⟩) e.symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem chooseChunk (f : List (Vertex m) → Vertex m)
    (hn : F.flatten.Nodup) (hf : ∀ A ∈ F, f A ∈ A ∧ f A ∈ C)
    {N : List (Vertex m)} (nd : N.Nodup) (ns : N ⊆ C)
    (size : C.length < F.length + N.length) :
    ∃ A G, F.Perm (A :: G) ∧ f A ∈ N := by
  by_contra! h
  have dis : ∀ a ∈ F.map f, ∀ b ∈ N, a ≠ b := by
    intro a ha b hb e
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    exact h A _ (List.perm_cons_erase hA) (e.symm ▸ hb)
  have hd := List.nodup_append.mpr
    ⟨distinctReps f hn (fun A hA => (hf A hA).1), nd, dis⟩
  have ss : F.map f ⊆ C := by
    intro a ha
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    exact (hf A hA).2
  have le := hd.length_le_of_subset (List.append_subset.mpr ⟨ss,ns⟩)
  simp only [List.length_append,List.length_map] at le
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem mergeChunk (ha : ValidChunk c r C A) (hb : ValidChunk c r C B)
    (left : c.color x (A.getLast?.getD x) = r)
    (right : c.color x (B.head?.getD x) = r) :
    ValidChunk c r C (A ++ x :: B) := by
  obtain ⟨na,fa,_,ca⟩ := ha
  obtain ⟨nb,_,lb,cb⟩ := hb
  have nx : x :: B ≠ [] := by simp
  refine ⟨by simp,by rw [List.head_append_of_ne_nil na]; exact fa,
    by rw [List.getLast_append_of_ne_nil _ nx,List.getLast_cons nb]; exact lb,?_⟩
  refine List.isChain_append.mpr ⟨ca,List.isChain_cons.mpr ⟨?_,cb⟩,?_⟩
  · simpa [List.head?_eq_some_head nb] using right
  · simp only [List.getLast?_eq_some_getLast na,Option.getD_some] at left
    simpa [List.getLast?_eq_some_getLast na] using (c.symmetric _ x).trans left
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem insertOutsiders
    (nd : (X ++ C).Nodup)
    (near : ∀ x ∈ X, ∃ N : List (Vertex m), N.Nodup ∧ N ⊆ C ∧
      X.length + 1 ≤ N.length ∧ ∀ a ∈ N, c.color x a = r) :
    ∃ F : List (List (Vertex m)), F.flatten.Perm (X ++ C) ∧
      F.length + X.length = C.length ∧ ∀ A ∈ F, ValidChunk c r C A := by
  induction X with
  | nil =>
    refine ⟨C.map (fun a => [a]),?_,by simp,?_⟩
    · have e : (C.map fun a => [a]).flatten = C := by
        clear nd near
        induction C with
        | nil => rfl
        | cons a C ih => simp [ih]
      rw [e,List.nil_append]
    · intro A hA
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
      exact ⟨by simp, by simpa, by simpa, by simp⟩
  | cons x X ih =>
    rw [List.cons_append,List.nodup_cons] at nd
    obtain ⟨F,perm,len,valid⟩ := ih nd.2 (by
      intro z hz
      obtain ⟨N,d,s,n,col⟩ := near z (List.mem_cons_of_mem _ hz)
      exact ⟨N,d,s,by simp only [List.length_cons] at n; omega,col⟩)
    obtain ⟨N,ndN,sub,nlen,col⟩ := near x (by simp)
    rw [List.length_cons] at nlen
    have ndF := perm.symm.nodup nd.2
    obtain ⟨A,G,p,qa⟩ := chooseChunk (fun L => L.getLast?.getD x) ndF (by
      intro L hL
      obtain ⟨ne,_,last,_⟩ := valid L hL
      simpa [List.getLast?_eq_some_getLast ne] using And.intro (List.getLast_mem ne) last)
      ndN sub (by omega)
    have ndG : G.flatten.Nodup :=
      (List.nodup_append.mp (List.flatten_cons ▸ (p.flatten.nodup ndF))).2.1
    have validG : ∀ A ∈ G, ValidChunk c r C A :=
      fun D hd => valid D (p.mem_iff.mpr (List.mem_cons_of_mem _ hd))
    have lg := p.length_eq
    rw [List.length_cons] at lg
    obtain ⟨B,H,q,qb⟩ := chooseChunk (fun L => L.head?.getD x) ndG (by
      intro L hL
      obtain ⟨ne,first,_,_⟩ := validG L hL
      simpa [List.head?_eq_some_head ne] using And.intro (List.head_mem ne) first)
      ndN sub (by omega)
    have lh := q.length_eq
    rw [List.length_cons] at lh
    refine ⟨(A ++ x :: B) :: H,?_,by simp only [List.length_cons]; omega,?_⟩
    · have via := (p.trans (q.cons A)).flatten.symm.trans perm
      simp only [List.flatten_cons] at via ⊢
      rw [List.append_assoc,List.cons_append,List.cons_append]
      exact List.perm_middle.trans (via.cons x)
    · intro D hD
      rcases List.mem_cons.mp hD with e | h
      · subst D
        exact mergeChunk (valid A (p.mem_iff.mpr (by simp)))
          (validG B (q.mem_iff.mpr (by simp))) (col _ qa) (col _ qb)
      · exact validG D (q.mem_iff.mpr (List.mem_cons_of_mem _ h))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem joinChunks
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (nd : F.flatten.Nodup) (nf : F ≠ [])
    (valid : ∀ A ∈ F, ValidChunk c r C A) :
    ValidChunk c r C F.flatten := by
  induction F with
  | nil => contradiction
  | cons A F ih =>
    have ha := valid A (by simp)
    rw [List.flatten_cons] at nd ⊢
    by_cases e : F = []
    · simpa [e] using ha
    obtain ⟨na,fa,la,ca⟩ := ha
    obtain ⟨_,ndF,dis⟩ := List.nodup_append.mp nd
    obtain ⟨nb,fb,lb,cb⟩ := ih ndF e (fun B hb => valid B (List.mem_cons_of_mem _ hb))
    refine ⟨by simp [na],by rw [List.head_append_of_ne_nil na]; exact fa,
      by rw [List.getLast_append_of_ne_nil _ nb]; exact lb,?_⟩
    refine List.isChain_append.mpr ⟨ca,cb,?_⟩
    simpa [List.getLast?_eq_some_getLast na,List.head?_eq_some_head nb] using
      clique _ la _ fb (dis _ (List.getLast_mem na) _ (List.head_mem nb))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem closeChunk
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (nd : A.Nodup) (len : 2 ≤ A.length) (valid : ValidChunk c r C A) :
    HasMonoCycle c A.length := by
  obtain ⟨ne,first,last,chain⟩ := valid
  refine ⟨fun i => A[i.val],r,fun i j e => Fin.ext ((List.getElem_inj nd).mp e),?_⟩
  intro i
  change c.color A[i.val] A[(next i).val] = r
  by_cases h : i.val + 1 < A.length
  · simp only [next_val_of_lt h]
    exact List.isChain_iff_getElem.mp chain _ h
  · have hi : i.val = A.length - 1 := by omega
    have he : (next i).val = 0 := next_val_of_last (by omega)
    have memlast : A[i.val] ∈ C := by
      rw [List.getLast_eq_getElem] at last
      simpa only [hi] using last
    have memfirst : A[(next i).val] ∈ C := by
      rw [List.head_eq_getElem] at first
      simpa only [he] using first
    exact clique _ memlast _ memfirst (fun eq =>
      (next_ne_self len i) (Fin.ext ((List.getElem_inj nd).mp eq.symm)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem repairedInsertion {k d : Nat} (hk : 1 ≤ k)
    (size : C.length + d = 2*k) (count : X.length = d+1)
    (nd : (X ++ C).Nodup)
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (near : ∀ x ∈ X, ∃ N : List (Vertex m), N.Nodup ∧ N ⊆ C ∧
      d + 2 ≤ N.length ∧ ∀ a ∈ N, c.color x a = r) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨F,p,_,v⟩ := insertOutsiders nd (c := c) (r := r) (by
    rw [count]; exact near)
  have eq : F.flatten.length = 2*k+1 := by
    rw [p.length_eq,List.length_append]
    omega
  have ne : F ≠ [] := by
    intro e
    simp [e] at eq
  have good := joinChunks clique (p.symm.nodup nd) ne v
  rw [← eq]
  exact closeChunk clique (p.symm.nodup nd) (by omega) good

end Erdos556.Repair
end

-- Alternating
section
namespace Erdos556.Repair

variable {m k : Nat} {c : Coloring m} {blue : Color}
variable {a b : Nat → Vertex m} {x u : Vertex m}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem alternatingClosure (hk : 2 ≤ k)
    (ha : ∀ i j, i < k-1 → j < k-1 → a i = a j → i = j)
    (hb : ∀ i j, i < k → j < k → b i = b j → i = j)
    (hab : ∀ i j, i < k-1 → j < k → a i ≠ b j ∧ c.color (a i) (b j) = blue)
    (haout : ∀ i, i < k-1 → a i ≠ x ∧ a i ≠ u)
    (hbout : ∀ j, j < k → b j ≠ x ∧ b j ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    (first : c.color u (b 0) = blue) (last : c.color (b (k-1)) x = blue) :
    HasMonoCycle c (2*k+1) := by
  let f : Nat → Vertex m := fun i =>
    if i = 2*k then u else if i = 2*k-1 then x else
    if i%2 = 0 then b (i/2) else a (i/2)
  have inj : ∀ i j, i ≤ 2*k → j ≤ 2*k → f i = f j → i = j := by
    intro i j hi hj he
    have oi : i/2 < k-1 → a (i/2) ≠ x ∧ a (i/2) ≠ u := haout _
    have oj : j/2 < k-1 → a (j/2) ≠ x ∧ a (j/2) ≠ u := haout _
    have pi := hbout (i/2)
    have pj := hbout (j/2)
    have ca := ha (i/2) (j/2)
    have cb := hb (i/2) (j/2)
    have dij := hab (i/2) (j/2)
    have dji := hab (j/2) (i/2)
    unfold f at he
    split at he <;> split at he <;> try grind
  refine ⟨fun i => f i.val, blue, fun i j h => Fin.ext (inj i j (by omega) (by omega) h), ?_⟩
  intro i
  change c.color (f i.val) (f (next i).val) = blue
  by_cases hi : i.val = 2*k
  · rw [next_val_of_last (by omega),hi]
    simpa [f,show 0 ≠ 2*k by omega,show 0 ≠ 2*k-1 by omega] using first
  rw [next_val_of_lt (by omega)]
  by_cases hx : i.val = 2*k-1
  · simpa [f,hx,show 2*k-1 ≠ 2*k by omega,show 2*k-1+1 = 2*k by omega] using cross
  by_cases hz : i.val = 2*k-2
  · simp only [f,if_neg hi,if_neg hx,if_neg (show i.val+1 ≠ 2*k by omega),
      if_pos (show i.val+1 = 2*k-1 by omega), if_pos (show i.val%2 = 0 by omega),
      show i.val/2 = k-1 by omega]
    exact last
  simp only [f, if_neg hi, if_neg hx, if_neg (show i.val+1 ≠ 2*k by omega),
    if_neg (show i.val+1 ≠ 2*k-1 by omega)]
  by_cases he : i.val%2 = 0
  · rw [if_pos he, if_neg (show (i.val+1)%2 ≠ 0 by omega),c.symmetric]
    exact (hab _ _ (by omega) (by omega)).2
  · rw [if_neg he, if_pos (show (i.val+1)%2 = 0 by omega)]
    exact (hab _ _ (by omega) (by omega)).2

def entry (L : List (Vertex m)) (fallback : Vertex m) (i : Nat) :=
  L[i]?.getD fallback
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem entry_mem {L : List (Vertex m)} {i : Nat} (h : i < L.length) :
    entry L x i ∈ L := by
  simp only [entry,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem entry_inj {L : List (Vertex m)} (hd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (he : entry L x i = entry L x j) : i = j := by
  apply (List.getElem?_inj hi hd).mp
  simp only [entry,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some] at he ⊢
  exact congrArg some he
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem equalityObstruction (hk : 2 ≤ k)
    {A B : List (Vertex m)} (na : A.Nodup) (nb : B.Nodup)
    (sa : k-1 ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue)
    (ao : ∀ i ∈ A, i ≠ x ∧ i ≠ u)
    (bo : ∀ i ∈ B, i ≠ x ∧ i ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    {v w : Vertex m} (hv : v ∈ B) (hw : w ∈ B) (hne : v ≠ w)
    (first : c.color u v = blue) (last : c.color w x = blue) :
    HasMonoCycle c (2*k+1) := by
  have hw' : w ∈ B.erase v := (List.mem_erase_of_ne hne.symm).mpr hw
  let L := v :: (B.erase v).erase w
  have len : k-1 ≤ L.length := by
    simp only [L, List.length_cons,List.length_erase_of_mem hw',List.length_erase_of_mem hv]
    omega
  have nd : L.Nodup :=
    List.nodup_cons.mpr ⟨fun h => nb.not_mem_erase (List.mem_of_mem_erase h),
      (nb.erase v).erase w⟩
  have nw : w ∉ L := by
    simp only [L,List.mem_cons]
    exact fun h => h.elim hne.symm (nb.erase v).not_mem_erase
  let a := entry A x
  let b := fun i => if i = k-1 then w else entry L x i
  have am (i : Nat) (hi : i < k-1) : a i ∈ A := entry_mem (by omega)
  have bm (i : Nat) (hi : i < k) : b i ∈ B := by
    unfold b
    split
    · exact hw
    · have he : entry L x i ∈ L := entry_mem (by omega)
      rcases List.mem_cons.mp he with h|h
      · exact h ▸ hv
      · exact List.mem_of_mem_erase (List.mem_of_mem_erase h)
  have binj (i j : Nat) (hi : i < k) (hj : j < k) (e : b i = b j) : i = j := by
    unfold b at e
    split at e <;> split at e
    · omega
    · exact False.elim (nw (e.symm ▸ (entry_mem (x := x) (L := L) (i := j) (by omega))))
    · exact False.elim (nw (e ▸ (entry_mem (x := x) (L := L) (i := i) (by omega))))
    · exact entry_inj nd (by omega) (by omega) e
  refine alternatingClosure (a := a) (b := b) hk ?_ binj
    (fun i j hi hj => join _ (am i hi) _ (bm j hj))
    (fun i hi => ao _ (am i hi)) (fun i hi => bo _ (bm i hi)) hxu cross ?_ ?_
  · intro i j hi hj e
    exact entry_inj na (by omega) (by omega) e
  · simpa [b, show 0 ≠ k-1 by omega, entry,L] using first
  · simpa [b] using last
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem repairedJoin (hk : 2 ≤ k)
    {A B : List (Vertex m)} (na : A.Nodup) (nb : B.Nodup)
    (sa : k-1 ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue)
    (ao : ∀ i ∈ A, i ≠ x ∧ i ≠ u)
    (bo : ∀ i ∈ B, i ≠ x ∧ i ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    (hu : ∃ v ∈ B, c.color u v = blue)
    (hx : ∃ w ∈ B, ∃ z ∈ B, w ≠ z ∧ c.color x w = blue ∧ c.color x z = blue) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨v,hv,h1⟩ := hu
  obtain ⟨w,hw,z,hz,hwz,h2,h3⟩ := hx
  by_cases he : v = w
  · subst v
    exact equalityObstruction hk na nb sa sb join ao bo hxu cross hw hz hwz h1
      ((c.symmetric z x).trans h3)
  · exact equalityObstruction hk na nb sa sb join ao bo hxu cross hv hw he h1
      ((c.symmetric w x).trans h2)

end Erdos556.Repair
end

-- RepairArithmetic
section
namespace Erdos556.Repair
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem contactContradiction {k b m t g h σ : Nat}
    (_hk : 4 ≤ k) (total : m + t + b = 8 * k + 1)
    (hm : m ≤ 4 * k) (ht : t ≤ 4 * k)
    (small : b < (3 * k - σ) / 2) (cap : g + h ≤ k + σ)
    (left : 3 * k + 2 ≤ m → 2 * k ≤ g + 2 * (4 * k - m) + 1)
    (right : 3 * k + 2 ≤ t → 2 * k ≤ h + 2 * (4 * k - t) + 1) : False := by
  have budget : 2 * b + σ + 2 ≤ 3 * k := by omega
  by_cases lm : 3 * k + 2 ≤ m
  · have l := left lm
    by_cases rt : 3 * k + 2 ≤ t
    · have r := right rt
      omega
    · omega
  · have r := right (by omega)
    omega

end Erdos556.Repair
end

-- OddFamilies
section
namespace Erdos556.Repair

variable {m k : Nat} {c : Coloring m} {g r b : Color}
variable {A B S X : List (Vertex m)} {x u : Vertex m}

def contacts (c : Coloring m) (x : Vertex m) (r : Color) (A : List (Vertex m)) : Nat :=
  A.countP (fun a => decide (c.color x a = r))

def Clique (c : Coloring m) (r : Color) (A : List (Vertex m)) : Prop :=
  ∀ a ∈ A, ∀ z ∈ A, a ≠ z → c.color a z = r
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cliqueCycle (cl : Clique c r A) (nd : A.Nodup)
    {n : Nat} (hn : 2 ≤ n) (sn : n ≤ A.length) : HasMonoCycle c n := by
  refine ⟨fun i => A[i.val]'(by omega),r,
    fun _ _ e => Fin.ext ((List.getElem_inj nd).mp e),?_⟩
  intro i
  exact cl _ (List.getElem_mem _) _ (List.getElem_mem _)
    (fun e => next_ne_self hn i (Fin.ext ((List.getElem_inj nd).mp e.symm)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem twoContacts (nd : A.Nodup) (h : 2 ≤ contacts c x b A) :
    ∃ w ∈ A, ∃ z ∈ A, w ≠ z ∧ c.color x w = b ∧ c.color x z = b := by
  unfold contacts at h
  rw [List.countP_eq_length_filter] at h
  let p := fun a => decide (c.color x a = b)
  have aux : ∀ L : List (Vertex m), L.Nodup → 2 ≤ L.length →
      ∃ w ∈ L, ∃ z ∈ L, w ≠ z := by
    intro L d n
    refine ⟨L[0],List.getElem_mem _,L[1],List.getElem_mem _,?_⟩
    exact fun e => Nat.zero_ne_one ((List.getElem_inj d).mp e)
  obtain ⟨w,hw,z,hz,ne⟩ := aux _ (nd.filter p) h
  rw [List.mem_filter] at hw hz
  exact ⟨w,hw.1,z,hz.1,ne,of_decide_eq_true hw.2,of_decide_eq_true hz.2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bothBlue (hk : 2 ≤ k)
    (na : A.Nodup) (nb : B.Nodup) (sa : k ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = b)
    (xa : x ∉ A) (xb : x ∉ B)
    (ha : ∃ a ∈ A, c.color x a = b)
    (hb : ∃ y ∈ B, c.color x y = b) : HasMonoCycle c (2*k+1) := by
  obtain ⟨a,ma,ea⟩ := ha
  obtain ⟨y,my,ey⟩ := hb
  obtain ⟨z,mz,nz⟩ : ∃ z ∈ B, z ≠ y := by
    by_contra! bad
    have sub : B ⊆ [y] := by intro z hz; simp [bad z hz]
    have h := nb.length_le_of_subset sub
    simp at h
    omega
  refine equalityObstruction (x := x) (u := a) hk (na.erase a) nb ?_ sb
    (fun i hi j hj => join i (List.mem_of_mem_erase hi) j hj) ?_ ?_
    (fun e => xa (e.symm ▸ ma)) ea mz my nz (join a ma z mz).2
    ((c.symmetric y x).trans ey)
  · rw [List.length_erase_of_mem ma]; omega
  · intro i hi
    exact ⟨fun e => xa (e ▸ List.mem_of_mem_erase hi),
      fun e => na.not_mem_erase (e ▸ hi)⟩
  · intro j hj
    exact ⟨fun e => xb (e ▸ hj),(join a ma j hj).1.symm⟩

structure Restored (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m)) where
  red : Color
  blue : Color
  palette : ∀ e : Color, e = red ∨ e = blue ∨ e = g
  u : Vertex m
  A : List (Vertex m)
  B : List (Vertex m)
  order : S.Perm (u :: (A ++ B))
  nd : S.Nodup
  bigA : k ≤ A.length
  bigB : k ≤ B.length
  smallA : (u :: A).length ≤ 2*k
  smallB : B.length ≤ 2*k
  clA : Clique c red (u :: A)
  clB : Clique c red B
  join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue
  side : ∀ j ∈ B, c.color u j = red ∨ c.color u j = blue
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem contactsBound (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g) :
    A.length ≤ contacts c x r A + contacts c x b A + contacts c x g A := by
  unfold contacts
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.length_cons,List.countP_cons,decide_eq_true_eq]
    rcases palette (c.color x a) with h|h|h <;> rw [if_pos h] <;> omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem contactZero (h : ¬ ∃ y ∈ A, c.color x y = b) :
    contacts c x b A = 0 := by
  apply List.countP_eq_zero.mpr
  exact fun y hy e => h ⟨y,hy,of_decide_eq_true e⟩

def Eligible (c : Coloring m) (r : Color) (k : Nat)
    (C : List (Vertex m)) (x : Vertex m) : Prop :=
  2*k - C.length + 2 ≤ contacts c x r C

def Restored.assignable (T : Restored c g k S) (x : Vertex m) : Prop :=
  Eligible c T.red k (T.u :: T.A) x ∨ Eligible c T.red k T.B x
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Restored.localFloor (T : Restored c g k S) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (out : x ∉ S)
    (miss : ¬ T.assignable x) :
    2*k ≤ contacts c x g S + 2*(4*k-S.length) + 1 := by
  have nd := T.order.nodup T.nd
  rw [List.nodup_cons,List.nodup_append] at nd
  have na := nd.2.1
  have nb := nd.2.2.1
  have ho : x ∉ T.u :: (T.A ++ T.B) := fun h => out (T.order.mem_iff.mpr h)
  simp only [List.mem_cons,List.mem_append,not_or] at ho
  have leA := T.smallA
  rw [List.length_cons] at leA
  have leB := T.smallB
  have len := T.order.length_eq
  rw [List.length_cons,List.length_append] at len
  have cA := contactsBound (A := T.A) (c := c) (x := x) T.palette
  have cB := contactsBound (A := T.B) (c := c) (x := x) T.palette
  have hredA : contacts c x T.red T.A + (if c.color x T.u = T.red then 1 else 0)
      ≤ 2*k - (T.A.length+1) + 1 := by
    have h : ¬ Eligible c T.red k (T.u :: T.A) x := fun e => miss (.inl e)
    simp only [Eligible,List.length_cons,contacts,List.countP_cons,decide_eq_true_eq] at h
    unfold contacts
    omega
  have hredB : contacts c x T.red T.B ≤ 2*k - T.B.length + 1 := by
    have h : ¬ Eligible c T.red k T.B x := fun e => miss (.inr e)
    unfold Eligible at h
    omega
  have gr : contacts c x g S = contacts c x g T.A + contacts c x g T.B +
      (if c.color x T.u = g then 1 else 0) := by
    unfold contacts
    rw [T.order.countP_eq,List.countP_cons,List.countP_append]
    simp only [decide_eq_true_eq]
  by_cases hb : ∃ y ∈ T.B, c.color x y = T.blue
  · have ha : ¬ ∃ a ∈ T.A, c.color x a = T.blue :=
      fun h => avoid (bothBlue hk na nb T.bigA T.bigB T.join ho.2.1 ho.2.2 h hb)
    have zero := contactZero ha
    by_contra bad
    have full : T.B.length = 2*k := by omega
    have xu : c.color x T.u = T.blue := by
      rcases T.palette (c.color x T.u) with e|e|e
      · rw [if_pos e] at hredA; omega
      · exact e
      · rw [if_pos e] at gr; omega
    have ub : ∃ y ∈ T.B, c.color T.u y = T.blue := by
      by_contra! h
      have red : ∀ y ∈ T.B, c.color T.u y = T.red :=
        fun y hy => (T.side y hy).resolve_right (h y hy)
      have cl : Clique c T.red (T.u :: T.B) := by
        intro a ha z hz ne
        rcases List.mem_cons.mp ha with rfl|ha <;>
          rcases List.mem_cons.mp hz with rfl|hz
        · exact absurd rfl ne
        · exact red z hz
        · rw [c.symmetric]; exact red a ha
        · exact T.clB a ha z hz ne
      have d : (T.u :: T.B).Nodup :=
        List.nodup_cons.mpr ⟨fun h => nd.1 (List.mem_append_right _ h),nb⟩
      exact avoid (cliqueCycle cl d (by omega) (by simp [full]))
    have xb := twoContacts (c := c) (b := T.blue) (x := x) nb (by omega)
    have outs : ∀ z ∈ T.A ++ T.B, z ≠ x ∧ z ≠ T.u := by
      intro z hz
      exact ⟨fun e => out (T.order.mem_iff.mpr (List.mem_cons_of_mem _ (e ▸ hz))),
        fun e => nd.1 (e ▸ hz)⟩
    exact avoid (repairedJoin hk na nb (by have := T.bigA; omega) T.bigB T.join
      (fun i hi => outs i (List.mem_append_left _ hi))
      (fun j hj => outs j (List.mem_append_right _ hj)) ho.1 xu ub xb)
  · have zero := contactZero hb
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem eligibleCapacity (hk : 1 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (size : A.length ≤ 2*k) (cl : Clique c r A)
    (nd : (X ++ A).Nodup) :
    X.countP (fun x => decide (2*k - A.length + 2 ≤ contacts c x r A)) ≤
      2*k - A.length := by
  let d := 2*k - A.length
  let p := fun x => decide (d + 2 ≤ contacts c x r A)
  change X.countP p ≤ d
  rw [List.countP_eq_length_filter]
  by_contra! h
  let Y := (X.filter p).take (d+1)
  have sub : ∀ y ∈ Y, y ∈ X ∧ p y = true :=
    fun _ hy => List.mem_filter.mp (List.mem_of_mem_take hy)
  obtain ⟨nx,na,dis⟩ := List.nodup_append.mp nd
  have dy : (Y ++ A).Nodup :=
    List.nodup_append.mpr ⟨(nx.filter p).sublist (List.take_sublist _ _),na,
      fun a ha => dis a (sub a ha).1⟩
  refine avoid (repairedInsertion (d := d) hk (by unfold d; omega)
    (by simp only [Y,List.length_take]; omega) dy cl ?_)
  intro x hx
  let q := fun y => decide (c.color x y = r)
  refine ⟨A.filter q,na.filter q,fun _ h => (List.mem_filter.mp h).1,?_,
    fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2⟩
  have hr : d+2 ≤ contacts c x r A := of_decide_eq_true (sub x hx).2
  rwa [contacts,List.countP_eq_length_filter] at hr
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem countCover (p q s : Vertex m → Bool)
    (h : ∀ x ∈ X, p x = true → q x = true ∨ s x = true) :
    X.countP p ≤ X.countP q + X.countP s := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    simp only [List.countP_cons]
    split
    · rcases hx (by assumption) with e|e <;> rw [if_pos e] <;> omega
    · omega

def demand (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m))
    (x : Vertex m) : Bool :=
  decide (3*k + 2 ≤ S.length ∧ contacts c x g S + 2*(4*k-S.length) + 1 < 2*k)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sideCapacity (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : (X ++ S).Nodup)
    (structureOn : 3*k+2 ≤ S.length → Nonempty (Restored c g k S)) :
    X.countP (demand c g k S) ≤ 4*k - S.length := by
  by_cases h : 3*k+2 ≤ S.length
  · obtain ⟨T⟩ := structureOn h
    obtain ⟨nx,_,dis⟩ := List.nodup_append.mp nd
    have out : ∀ x ∈ X, x ∉ S := fun x hx hs => dis x hx x hs rfl
    have nd' : (X ++ (T.u :: T.A) ++ T.B).Nodup := by
      rw [List.append_assoc,List.cons_append]
      exact ((List.Perm.refl X).append T.order).nodup nd
    obtain ⟨da,db,disb⟩ := List.nodup_append.mp nd'
    have dxb := List.nodup_append.mpr
      ⟨nx,db,fun x hx => disb x (List.mem_append_left _ hx)⟩
    have ca := eligibleCapacity (by omega : 1 ≤ k) avoid T.smallA T.clA da
    have cb := eligibleCapacity (by omega : 1 ≤ k) avoid T.smallB T.clB dxb
    have cover := countCover (X := X) (demand c g k S)
      (fun x => decide (2*k-(T.u :: T.A).length+2 ≤ contacts c x T.red (T.u :: T.A)))
      (fun x => decide (2*k-T.B.length+2 ≤ contacts c x T.red T.B)) (by
        intro x hx e
        have lt := (of_decide_eq_true e).2
        have yes : T.assignable x := by
          by_contra no
          exact Nat.not_lt_of_ge (T.localFloor hk avoid (out x hx) no) lt
        simpa only [decide_eq_true_eq, Restored.assignable, Eligible] using yes)
    have len := T.order.length_eq
    rw [List.length_cons,List.length_append] at len
    have sa := T.smallA
    have sb := T.smallB
    have la : (T.u :: T.A).length = T.A.length + 1 := rfl
    omega
  · have z : X.countP (demand c g k S) = 0 := by
      apply List.countP_eq_zero.mpr
      exact fun x _ e => h (of_decide_eq_true e).1
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem assignmentFloor {σ : Nat} (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (order : A.length + B.length + X.length = 8*k+1)
    (sa : A.length ≤ 4*k) (sb : B.length ≤ 4*k)
    (na : (X ++ A).Nodup) (nb : (X ++ B).Nodup)
    (left : 3*k+2 ≤ A.length → Nonempty (Restored c g k A))
    (right : 3*k+2 ≤ B.length → Nonempty (Restored c g k B))
    (cap : ∀ x ∈ X, contacts c x g A + contacts c x g B ≤ k+σ) :
    (3*k-σ)/2 ≤ X.length := by
  by_contra! bad
  have cover := countCover (X := X) (fun _ => true) (demand c g k A) (demand c g k B)
    (by
      intro x hx _
      by_contra! no
      simp only [demand, ne_eq, decide_eq_true_eq,not_and,not_lt] at no
      exact contactContradiction hk order sa sb bad (cap x hx) no.1 no.2)
  rw [List.countP_true] at cover
  have ca := sideCapacity (by omega : 2 ≤ k) avoid na left
  have cb := sideCapacity (by omega : 2 ≤ k) avoid nb right
  omega

def SideSplit (c : Coloring m) (g : Color) (S : List (Vertex m)) : Prop :=
  ∃ (r b : Color) (u : Vertex m) (A B : List (Vertex m)),
    r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
    Clique c r A ∧ Clique c r B ∧ ∀ i ∈ A, ∀ j ∈ B, c.color i j = b

def Free (c : Coloring m) (g : Color) (S : List (Vertex m)) : Prop :=
  ∀ a ∈ S, ∀ z ∈ S, a ≠ z → c.color a z ≠ g

def SideLaw (c : Coloring m) (g : Color) (k : Nat) : Prop :=
  ∀ S : List (Vertex m), S.Nodup → Free c g S →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 → SideSplit c g S
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem cliqueBound (hk : 1 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : A.Nodup) (cl : Clique c r A) : A.length ≤ 2*k := by
  by_contra! h
  exact avoid (cliqueCycle cl nd (by omega) h)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem putBack (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S)
    (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (p : S.Perm (u :: (A ++ B)))
    (ca : Clique c r A) (cb : Clique c r B)
    (join : ∀ i ∈ A, ∀ j ∈ B, c.color i j = b)
    (ba : k ≤ A.length) (bb : k ≤ B.length)
    (miss : ¬ ∃ a ∈ A, c.color u a = b) :
    Nonempty (Restored c g k S) := by
  have d := p.nodup nd
  rw [List.nodup_cons,List.nodup_append] at d
  have ru : ∀ z ∈ A ++ B, c.color u z = r ∨ c.color u z = b := by
    intro z hz
    rcases palette (c.color u z) with h|h|h
    · exact .inl h
    · exact .inr h
    · exact False.elim (free u (p.mem_iff.mpr (by simp)) z
        (p.mem_iff.mpr (List.mem_cons_of_mem _ hz)) (fun e => d.1 (e.symm ▸ hz)) h)
  have red : ∀ z ∈ A, c.color u z = r := by
    intro z hz
    exact (ru z (List.mem_append_left _ hz)).resolve_right (fun e => miss ⟨z,hz,e⟩)
  have cc : Clique c r (u :: A) := by
    intro a ha z hz ne
    rcases List.mem_cons.mp ha with rfl|ha1 <;> rcases List.mem_cons.mp hz with rfl|hz1
    · exact absurd rfl ne
    · exact red z hz1
    · rw [c.symmetric]; exact red a ha1
    · exact ca a ha1 z hz1 ne
  have dn := List.nodup_cons.mpr
    ⟨show u ∉ A from fun h => d.1 (List.mem_append_left _ h),d.2.1⟩
  exact ⟨⟨r,b,palette,u,A,B,p,nd,ba,bb,
    cliqueBound (by omega) avoid dn cc,cliqueBound (by omega) avoid d.2.2.1 cb,
    cc,cb,(fun i hi j hj => ⟨d.2.2.2 i hi j hj,join i hi j hj⟩),
    fun j hj => ru j (List.mem_append_right _ hj)⟩⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem restoreSide (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S) (size : 3*k+2 ≤ S.length)
    (split : SideSplit c g S) :
    Nonempty (Restored c g k S) := by
  obtain ⟨r,b,u,A,B,rg,bg,rb,p,ca,cb,join⟩ := split
  have palette : ∀ e : Color, e = r ∨ e = b ∨ e = g := by
    have all : ∀ x y z : Color, x ≠ z → y ≠ z → x ≠ y →
        ∀ e : Color, e = x ∨ e = y ∨ e = z := by decide
    exact all r b g rg bg rb
  have d := p.nodup nd
  rw [List.nodup_cons,List.nodup_append] at d
  have a := cliqueBound (by omega) avoid d.2.1 ca
  have t := cliqueBound (by omega) avoid d.2.2.1 cb
  have len := p.length_eq
  rw [List.length_cons,List.length_append] at len
  by_cases h : ∃ z ∈ A, c.color u z = b
  · have miss : ¬ ∃ z ∈ B, c.color u z = b := by
      intro h'
      exact avoid (bothBlue hk d.2.1 d.2.2.1 (by omega) (by omega)
        (fun i hi j hj => ⟨d.2.2.2 i hi j hj,join i hi j hj⟩)
        (fun hh => d.1 (List.mem_append_left _ hh))
        (fun hh => d.1 (List.mem_append_right _ hh)) h h')
    exact putBack hk avoid nd free palette (p.trans (List.perm_append_comm.cons u)) cb ca
      (fun i hi j hj => (c.symmetric i j).trans (join j hj i hi)) (by omega) (by omega) miss
  · exact putBack hk avoid nd free palette p ca cb join (by omega) (by omega) h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sideBound (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (law : SideLaw c g k) (nd : S.Nodup) (free : Free c g S) :
    S.length ≤ 4*k ∧ (3*k+2 ≤ S.length → Nonempty (Restored c g k S)) := by
  have size : S.length ≤ 4*k := by
    by_contra! bad
    let V := S.take (4*k+1)
    have len : V.length = 4*k+1 := by simp only [V,List.length_take]; omega
    have d : V.Nodup := nd.sublist (List.take_sublist _ _)
    have f : Free c g V :=
      fun a ha z hz => free a (List.mem_of_mem_take ha) z (List.mem_of_mem_take hz)
    obtain ⟨T⟩ := restoreSide hk avoid d f (by omega) (law V d f (by omega) (by omega))
    have ha := T.smallA
    have hb := T.smallB
    have le := T.order.length_eq
    rw [List.length_cons] at ha
    rw [List.length_cons,List.length_append] at le
    omega
  exact ⟨size,fun h => restoreSide hk avoid nd free h (law S nd free h (by omega))⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem correctedAssignment {σ : Nat} (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (law : SideLaw c g k)
    (order : A.length + B.length + X.length = 8*k+1)
    (na : (X ++ A).Nodup) (nb : (X ++ B).Nodup)
    (fa : Free c g A) (fb : Free c g B)
    (cap : ∀ x ∈ X, contacts c x g A + contacts c x g B ≤ k+σ) :
    (3*k-σ)/2 ≤ X.length := by
  obtain ⟨sa,a⟩ := sideBound (by omega) avoid law (List.nodup_append.mp na).2.1 fa
  obtain ⟨sb,b⟩ := sideBound (by omega) avoid law (List.nodup_append.mp nb).2.1 fb
  exact assignmentFloor hk avoid order sa sb na nb a b cap

end Erdos556.Repair
end

-- CoreMax
section
namespace Erdos556.Core

abbrev Mask (m : Nat) := Fin m → Bool

variable {m : Nat}

def join (S T : Mask m) : Mask m := fun i => S i || T i

def Apart (S T : Mask m) : Prop := ∀ i, S i = true → T i = false

def size (S : Mask m) : Nat := (List.finRange m).countP S

def edges (c : Coloring m) (r : Color) : List (Fin m × Fin m) :=
  ((List.finRange m).flatMap fun i =>
    (List.finRange m).map fun j => (i, j)).filter
      fun p => decide (p.1 < p.2 ∧ c.color p.1 p.2 = r)

def inside (S : Mask m) (p : Fin m × Fin m) : Bool := S p.1 && S p.2

def across (S T : Mask m) (p : Fin m × Fin m) : Bool :=
  (S p.1 && T p.2) || (T p.1 && S p.2)

def e (c : Coloring m) (r : Color) (S : Mask m) : Nat :=
  (edges c r).countP (inside S)

def cut (c : Coloring m) (r : Color) (S T : Mask m) : Nat :=
  (edges c r).countP (across S T)

def phi (c : Coloring m) (r : Color) (k : Nat) (S : Mask m) : Int :=
  (e c r S : Int) - (↑(k * size S) : Int)

def Bip (c : Coloring m) (r : Color) (S : Mask m) : Prop :=
  ∃ side : Mask m, ∀ i j, i ≠ j → S i = true → S j = true →
    c.color i j = r → side i ≠ side j

structure Optimal (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (B : Mask m) : Prop where
  ok : P B
  best : ∀ X, P X → phi c r k X ≤ phi c r k B
  least : ∀ X, P X → phi c r k X = phi c r k B → size B ≤ size X
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem size_join {S T : Mask m} (h : Apart S T) :
    size (join S T) = size S + size T := by
  unfold size
  induction List.finRange m with
  | nil => rfl
  | cons i l ih =>
    have point : (if join S T i then 1 else 0 : Nat) =
        (if S i then 1 else 0) + (if T i then 1 else 0) := by
      have ni := h i
      unfold join
      cases hs : S i <;> cases ht : T i <;> simp_all
    simp only [List.countP_cons, point]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem split_indicator {S T : Mask m} (h : Apart S T) (p : Fin m × Fin m) :
    (if inside (join S T) p then 1 else 0 : Nat) =
      (if inside S p then 1 else 0) + (if inside T p then 1 else 0) +
      (if across S T p then 1 else 0) := by
  have ha := h p.1
  have hb := h p.2
  unfold inside join across
  cases sa : S p.1 <;> cases sb : S p.2 <;>
    cases ta : T p.1 <;> cases tb : T p.2 <;> simp_all
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem e_join (c : Coloring m) (r : Color) {S T : Mask m} (h : Apart S T) :
    e c r (join S T) = e c r S + e c r T + cut c r S T := by
  unfold e cut
  induction edges c r with
  | nil => rfl
  | cons p l ih =>
    simp only [List.countP_cons, split_indicator h p]
    omega

variable {c : Coloring m} {r : Color} {k : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem gain {A X : Mask m} (h : Apart A X) :
    phi c r k (join A X) = phi c r k A + ↑(e c r X + cut c r A X) - ↑(k * size X) := by
  unfold phi
  rw [size_join h, Nat.mul_add, e_join c r h]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem extension {P : Mask m → Prop} {B X : Mask m}
    (opt : Optimal c r k P B) (h : Apart B X) (ok : P (join B X)) :
    e c r X + cut c r B X ≤ k * size X := by
  have cmp := opt.best _ ok
  rw [gain h] at cmp
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem strict_of_smaller {P : Mask m → Prop} {B A : Mask m}
    (opt : Optimal c r k P B) (ok : P A) (sm : size A < size B) :
    phi c r k A < phi c r k B := by
  have le := opt.best _ ok
  have ne : phi c r k A ≠ phi c r k B := fun eq => Nat.not_le_of_gt sm (opt.least _ ok eq)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bip_deletion {A X : Mask m} (opt : Optimal c r k (Bip c r) (join A X))
    (h : Apart A X) (pos : 0 < size X) :
    k * size X < e c r X + cut c r A X := by
  have ok : Bip c r A := by
    obtain ⟨side, good⟩ := opt.ok
    refine ⟨side, fun i j ne ai aj col => good i j ne ?_ ?_ col⟩
    · simp [join, ai]
    · simp [join, aj]
  have cmp := strict_of_smaller opt ok (by rw [size_join h]; omega)
  rw [gain h] at cmp
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem minimum {α : Type} (P : α → Prop) (rank : α → Nat) (x : α) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → rank y ≤ rank z := by
  generalize heq : rank x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : ∃ y, P y ∧ rank y < rank x
    · obtain ⟨y, hy, lt⟩ := h
      exact ih (rank y) (by omega) y hy rfl
    · refine ⟨x, hx, fun z hz => Nat.le_of_not_gt ?_⟩
      exact fun lt => h ⟨z, hz, lt⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem optimize (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (x : Mask m) (hx : P x) :
    ∃ B, Optimal c r k P B := by
  let gap := fun S => (edges c r).length - e c r S + k * size S
  have relate (S : Mask m) : (gap S : Int) + phi c r k S = ↑(edges c r).length := by
    have bound : e c r S ≤ (edges c r).length := List.countP_le_length
    unfold gap phi
    omega
  obtain ⟨Y, hy, low⟩ := minimum P gap x hx
  obtain ⟨B, ⟨hb, eq⟩, small⟩ :=
    minimum (fun S => P S ∧ gap S = gap Y) size Y ⟨hy, rfl⟩
  have rb := relate B
  refine ⟨B, hb, ?_, ?_⟩
  · intro X ok
    have rx := relate X
    have cmp := low X ok
    omega
  · intro X ok tie
    have rx := relate X
    exact small X ⟨ok, by omega⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bip_core (c : Coloring m) (r : Color) (k : Nat) :
    ∃ B, Optimal c r k (Bip c r) B ∧ (0 < size B → k * size B < e c r B) := by
  let Z : Mask m := fun _ => false
  have ok : Bip c r Z := ⟨Z, fun _ _ _ h => Bool.noConfusion h⟩
  obtain ⟨B, opt⟩ := optimize c r k (Bip c r) Z ok
  refine ⟨B, opt, fun pos => ?_⟩
  have sz : size Z = 0 := List.countP_eq_zero.mpr (by simp [Z])
  have ez : e c r Z = 0 := List.countP_eq_zero.mpr (by simp [inside, Z])
  have cmp := strict_of_smaller opt ok (by omega)
  unfold phi at cmp
  rw [sz, ez, Nat.mul_zero] at cmp
  omega

end Erdos556.Core
end

-- OddCoreBridge
section
namespace Erdos556.Core

variable {m k : Nat} {c : Coloring m} {g : Color} {A B : Mask m}
variable {x : Vertex m}

def verts (A : Mask m) := (List.finRange m).filter A
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

@[simp] theorem mem_verts : x ∈ verts A ↔ A x = true := by
  simp [verts,List.mem_finRange]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

@[simp] theorem verts_length (A : Mask m) : (verts A).length = size A := by
  rw [size,List.countP_eq_length_filter,verts]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem distinctVerts (A : Mask m) : (verts A).Nodup :=
  (List.nodup_finRange _).filter _
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem verts_join (ab : Apart A B) : (verts (join A B)).Perm (verts A ++ verts B) := by
  have d := List.nodup_append.mpr ⟨distinctVerts A, distinctVerts B, by
    intro i hi j hj eq
    subst j
    exact Bool.false_ne_true ((ab i (mem_verts.mp hi)).symm.trans (mem_verts.mp hj))⟩
  apply (List.perm_ext_iff_of_nodup (distinctVerts _) d).mpr
  intro i
  simp [join]

def one (x : Vertex m) : Mask m := fun i => decide (i = x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem verts_one (x : Vertex m) : verts (one x) = [x] := by
  have perm : (verts (one x)).Perm [x] := by
    apply (List.perm_ext_iff_of_nodup (distinctVerts _) (by simp)).mpr
    intro i
    simp [one]
  exact List.perm_singleton.mp perm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

@[simp] theorem size_one (x : Vertex m) : size (one x) = 1 := by
  rw [← verts_length,verts_one]; rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem productTranspose (L M : List (Vertex m))
    (p : Vertex m × Vertex m → Bool) :
    (L ×ˢ M).countP p = (M ×ˢ L).countP (fun q => p q.swap) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.product_cons,List.countP_append,ih]
    clear ih
    induction M with
    | nil => simp
    | cons j M ih =>
      simp only [List.map_cons,List.product_cons,List.countP_cons,List.countP_append,
        Prod.swap_prod_mk] at ih ⊢
      omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem productRestrict (L M : List (Vertex m)) (A B : Mask m)
    (p : Vertex m × Vertex m → Bool) :
    (L ×ˢ M).countP (fun q => (p q && A q.1) && B q.2) =
      ((L.filter A) ×ˢ (M.filter B)).countP p := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.product_cons,List.countP_append,ih]
    by_cases h : A i = true
    · simp only [List.filter_cons,if_true,List.product_cons,List.countP_append,
        List.countP_map,List.countP_filter,Function.comp_def,h,Bool.and_true]
    · simp [h,List.countP_map,Function.comp_def]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem countSplit {P Q R : Vertex m × Vertex m → Bool}
    (h : ∀ q, P q = (Q q || R q)) (sep : ∀ q, Q q = true → R q = false)
    (L : List (Vertex m × Vertex m)) :
    L.countP P = L.countP Q + L.countP R := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons,h,ih]
    by_cases e : Q a = true
    · rw [sep a e,e]; simp; omega
    · simp [e]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cutProduct (c : Coloring m) (g : Color) (ab : Apart A B) :
    cut c g A B = ((verts A) ×ˢ (verts B)).countP
      (fun q => decide (c.color q.1 q.2 = g)) := by
  let L := List.finRange m
  let p := fun q : Vertex m × Vertex m =>
    decide (q.1 < q.2 ∧ c.color q.1 q.2 = g)
  let d := fun q : Vertex m × Vertex m => decide (c.color q.1 q.2 = g)
  let r := fun q => p q && A q.1 && B q.2
  let s := fun q => p q && B q.1 && A q.2
  change ((L ×ˢ L).filter p).countP (across A B) = _
  rw [List.countP_filter,countSplit (Q := r) (R := s) ?_ ?_]
  · rw [productTranspose L L s]
    rw [← countSplit (P := fun q => d q && A q.1 && B q.2) ?_ ?_]
    · exact productRestrict L L A B d
    · rintro ⟨i,j⟩
      simp only [Prod.swap_prod_mk,r,s,p,d,c.symmetric j i]
      by_cases h : A i = true
      · by_cases t : B j = true
        · have ne : i ≠ j := by intro e; subst j; simp [ab i h] at t
          rcases lt_or_gt_of_ne ne with l|l
          · simp [h,t,l,not_lt.mpr l.le]
          · simp [h,t,l,not_lt.mpr l.le]
        · simp [t]
      · simp [h]
    · rintro ⟨i,j⟩ h
      simp [r,p] at h
      simp [s,p,not_lt.mpr h.1.1.1.le]
  · rintro ⟨i,j⟩
    simp only [r,s,across]
    cases p (i,j) <;> simp
  · rintro ⟨i,j⟩ h
    simp [r] at h
    simp [s,ab i h.1.2]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cutBound (c : Coloring m) (g : Color) (ab : Apart A B) :
    cut c g A B ≤ size A * size B := by
  rw [cutProduct c g ab,List.countP_eq_length_filter,← verts_length,← verts_length B,
    ← List.length_product]
  exact List.length_filter_le _ _
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cutOne (c : Coloring m) (g : Color) (out : A x = false) :
    cut c g A (one x) = Repair.contacts c x g (verts A) := by
  have ab : Apart A (one x) := by
    intro i hi
    have ne : i ≠ x := fun e => Bool.false_ne_true (out.symm.trans (e ▸ hi))
    simp [one,ne]
  rw [cutProduct c g ab, verts_one,productTranspose]
  simp [List.product_cons,List.countP_map,Function.comp_def,Repair.contacts,
    fun z => c.symmetric z x]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem freeEdges (f : Repair.Free c g (verts A)) : e c g A = 0 := by
  apply List.countP_eq_zero.mpr
  rintro ⟨i,j⟩ h t
  simp only [edges,List.mem_filter,decide_eq_true_eq] at h
  simp only [inside,Bool.and_eq_true] at t
  exact f _ (mem_verts.mpr t.1) _ (mem_verts.mpr t.2) h.2.1.ne h.2.2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem shores (bip : Bip c g B) :
    ∃ L R : Mask m, Apart L R ∧ join L R = B ∧
      Repair.Free c g (verts L) ∧ Repair.Free c g (verts R) ∧
      e c g B = cut c g L R ∧ size B = size L + size R ∧
      e c g B ≤ size L * size R := by
  obtain ⟨s,h⟩ := bip
  let side := fun t : Bool => fun i => B i && decide (s i = t)
  have ab : Apart (side false) (side true) := by
    intro i hi
    simp [side] at hi
    simp [side,hi]
  have eq : join (side false) (side true) = B := by
    funext i
    cases hs : s i <;> simp [join,side,hs]
  have free (t : Bool) : Repair.Free c g (verts (side t)) := by
    intro i hi j hj ne e
    simp [side] at hi hj
    exact h i j ne hi.1 hj.1 e (hi.2.trans hj.2.symm)
  have edge := e_join c g ab
  rw [eq,freeEdges (free false),freeEdges (free true),Nat.zero_add] at edge
  exact ⟨_,_,ab,eq,free false,free true,edge,eq ▸ size_join ab,
    edge.symm ▸ cutBound c g ab⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem addOne (out : B x = false) : Apart B (one x) := by
  intro i hi
  have ne : i ≠ x := fun e => Bool.false_ne_true (out.symm.trans (e ▸ hi))
  simp [one,ne]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem outsiderPrice {P : Mask m → Prop} (opt : Optimal c g k P B)
    (out : B x = false) (ok : P (join B (one x))) :
    Repair.contacts c x g (verts B) ≤ k := by
  have cap := extension opt (addOne out) ok
  rw [size_one,Nat.mul_one,cutOne c g out] at cap
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bip_of_parts
    (fa : Repair.Free c g (verts A)) (fb : Repair.Free c g (verts B)) :
    Bip c g (join A B) := by
  refine ⟨A,?_⟩
  intro i j ne hi hj e eq
  simp only [join,Bool.or_eq_true] at hi hj
  by_cases h : A i = true
  · exact fa _ (mem_verts.mpr h) _ (mem_verts.mpr (eq.symm.trans h)) ne e
  · have nj : ¬ A j = true := fun d => h (eq.trans d)
    exact fb _ (mem_verts.mpr (hi.resolve_left h)) _ (mem_verts.mpr (hj.resolve_left nj)) ne e
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem missFree (fa : Repair.Free c g (verts A))
    (miss : ∀ i ∈ verts A, c.color x i ≠ g) :
    Repair.Free c g (verts (join A (one x))) := by
  intro i hi j hj ne
  simp [join,one] at hi hj
  rcases hi with ha|rfl <;> rcases hj with hb|rfl
  · exact fa _ (mem_verts.mpr ha) _ (mem_verts.mpr hb) ne
  · rw [c.symmetric]; exact miss _ (mem_verts.mpr ha)
  · exact miss _ (mem_verts.mpr hb)
  · contradiction
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem missedShorePrice (opt : Optimal c g k (Bip c g) (join A B))
    (fa : Repair.Free c g (verts A)) (fb : Repair.Free c g (verts B))
    (out : join A B x = false) (miss : ∀ i ∈ verts B, c.color x i ≠ g) :
    Repair.contacts c x g (verts (join A B)) ≤ k := by
  apply outsiderPrice opt out
  have e : join (join A B) (one x) = join A (join B (one x)) := by
    funext i
    simp [join,Bool.or_assoc]
  rw [e]
  exact bip_of_parts fa (missFree fb miss)

def dropOne (B : Mask m) (x : Vertex m) : Mask m :=
  fun i => B i && decide (i ≠ x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem insidePrice (opt : Optimal c g k (Bip c g) B) (mem : B x = true) :
    k < Repair.contacts c x g (verts (dropOne B x)) := by
  have out : dropOne B x x = false := by simp [dropOne]
  have eq : join (dropOne B x) (one x) = B := by
    funext i
    by_cases h : i = x
    · simp [join,dropOne,one,h,mem]
    · simp [join,dropOne,one,h]
  have hopt : Optimal c g k (Bip c g) (join (dropOne B x) (one x)) := eq.symm ▸ opt
  have strict := bip_deletion hopt (addOne out) (by simp)
  have no : Repair.Free c g (verts (one x)) := by
    rw [verts_one]
    intro i hi j hj ne
    exact False.elim (ne ((List.mem_singleton.mp hi).trans (List.mem_singleton.mp hj).symm))
  rw [size_one,Nat.mul_one,freeEdges no,Nat.zero_add,cutOne c g out] at strict
  exact strict

end Erdos556.Core
end

-- Density
section
namespace Erdos556.Core

def whole (m : Nat) : Mask m := fun _ => true

variable {m : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem count_whole (c : Coloring m) (r : Color) :
    e c r (whole m) = (edges c r).length :=
  List.countP_eq_length.mpr (fun _ _ => rfl)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem partition (c : Coloring m) (L : List (Fin m × Fin m)) :
    let count := fun r : Color =>
      L.countP fun p => decide (p.1 < p.2 ∧ c.color p.1 p.2 = r)
    count 0 + count 1 + count 2 = L.countP (fun p => decide (p.1 < p.2)) := by
  dsimp only
  induction L with
  | nil => rfl
  | cons p l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    have point :
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 0 then 1 else 0 : Nat) +
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 1 then 1 else 0) +
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 2 then 1 else 0) =
        (if p.1 < p.2 then 1 else 0) := by
      have colors : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
      rcases colors (c.color p.1 p.2) with hr | hr | hr <;> simp [hr]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem colour_total (c : Coloring 33) :
    e c 0 (whole 33) + e c 1 (whole 33) + e c 2 (whole 33) = 528 := by
  simp only [count_whole, edges, ← List.countP_eq_length_filter]
  rw [partition]
  decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem nine (c : Coloring 33) :
    ∃ r B, 176 ≤ e c r (whole 33) ∧ 44 ≤ phi c r 4 (whole 33) ∧
      Optimal c r 4 (Bip c r) B ∧ (0 < size B → 4 * size B < e c r B) := by
  have dense : ∃ r, 176 ≤ e c r (whole 33) := by
    have total := colour_total c
    by_cases h0 : 176 ≤ e c 0 (whole 33)
    · exact ⟨0, h0⟩
    by_cases h1 : 176 ≤ e c 1 (whole 33)
    · exact ⟨1, h1⟩
    exact ⟨2, by omega⟩
  obtain ⟨r, hr⟩ := dense
  obtain ⟨B, opt, pos⟩ := bip_core c r 4
  refine ⟨r, B, hr, ?_, opt, pos⟩
  have sz : size (whole 33) = 33 :=
    (List.countP_eq_length.mpr (fun _ _ => rfl)).trans List.length_finRange
  unfold phi
  rw [sz]
  omega

end Erdos556.Core
end

-- GraphPartition
section
namespace Erdos556

variable {m : Nat}

def IsCompletePartition (G : Color → SimpleGraph (Vertex m)) : Prop :=
  ⊤ = (⨆ k, G k) ∧ Pairwise (fun k l => Disjoint (G k) (G l))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.isCompletePartition (c : Coloring m) : IsCompletePartition c.colourGraph := by
  constructor
  · apply SimpleGraph.ext
    funext x y
    apply propext
    rw [SimpleGraph.top_adj, SimpleGraph.iSup_adj]
    exact ⟨fun h => ⟨c.color x y, h, rfl⟩, fun ⟨_, h⟩ => h.1⟩
  · intro k l hkl
    apply SimpleGraph.disjoint_left.mpr
    intro x y hk hl
    exact hkl (hk.2.symm.trans hl.2)

end Erdos556
end

-- ColourCount
section
namespace Erdos556

variable {m B : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.sum_colour_edges (c : Coloring m) :
    (∑ k : Color, (c.colourGraph k).edgeFinset.card) = m.choose 2 := by
  let E := fun k => (c.colourGraph k).edgeFinset
  obtain ⟨cover, separated⟩ := c.isCompletePartition
  have hd : (↑(Finset.univ : Finset Color) : Set Color).PairwiseDisjoint E := by
    intro k _ l _ hkl
    exact SimpleGraph.disjoint_edgeFinset.mpr (separated hkl)
  have hu : Finset.univ.biUnion E = (⊤ : SimpleGraph (Vertex m)).edgeFinset := by
    apply Finset.ext
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rw [cover, SimpleGraph.iSup_adj]
  calc
    _ = (Finset.univ.biUnion E).card := (Finset.card_biUnion hd).symm
    _ = m.choose 2 := by
      rw [hu, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem exists_colour_above (c : Coloring m) (hB : 3 * B < m.choose 2) :
    ∃ k, B < (c.colourGraph k).edgeFinset.card := by
  by_contra h
  apply (not_le.mpr hB)
  rw [← c.sum_colour_edges]
  calc
    _ ≤ ∑ _k : Color, B := Finset.sum_le_sum fun k _ => le_of_not_gt fun hk => h ⟨k, hk⟩
    _ = 3 * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Erdos556
end

-- SixBase
section
namespace Erdos556.Six
open Finset

variable {V : Type}

def NoSix (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, ∀ e ∈ U, ∀ f ∈ U,
    [a,b,c,d,e,f].Nodup → G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d e → G.Adj e f → G.Adj f a → False

def NoFive (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A,
    [a,b,c,d,e].Nodup → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → False

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def N (U : Finset V) (v : V) := U.filter (G.Adj v)
def d (U : Finset V) (v : V) : ℕ := (N G U v).card

def Protected (A T : Finset V) : Prop :=
  T ⊆ A ∧ (∑ x ∈ A, d G A x) ≤ 2 * A.card + T.card ∧
  (∀ x ∈ T, N G A x ⊆ T) ∧
  (∀ x ∈ T, d G A x ≤ 3) ∧
  ∀ x ∈ T, ∀ y ∈ A, x ≠ y → ∃ a ∈ A, ∃ b ∈ A,
    [x,y,a,b].Nodup ∧ G.Adj x a ∧ (G.Adj a b ∨ G.Adj y b)

def H (A B : Finset V) := B.filter fun y => 2 ≤ d G A y
def excess (A B : Finset V) := ∑ y ∈ H G A B, (d G A y - 2)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sum_cross_weighted (L R : Finset V) (w : V → ℕ) :
    ∑ x ∈ L, ∑ y ∈ N G R x, w y = ∑ y ∈ R, d G L y * w y := by
  simp only [N, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  change _ = (L.filter (G.Adj y)).card * w y
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun x _ => if_congr (G.adj_comm _ _) rfl rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sum_cross (L R : Finset V) :
    ∑ x ∈ L, d G R x = ∑ y ∈ R, d G L y := by
  simpa [d] using sum_cross_weighted G L R (fun _ => 1)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem five_free {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {v : V}
    (hv : v ∈ U) (h : NoSix G U) : NoFive G (N G U v) := by
  intro a ha b hb c hc d hd e he nd ab bc cd de
  simp only [N, mem_filter] at ha hb hc hd he
  refine h v hv a ha.1 b hb.1 c hc.1 d hd.1 e he.1 ?_ ha.2 ab bc cd de he.2.symm
  exact List.nodup_cons.mpr ⟨by simp [ha.2.ne, hb.2.ne, hc.2.ne, hd.2.ne, he.2.ne], nd⟩

variable [DecidableEq V]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem d_union (L R : Finset V) (x : V) (h : Disjoint L R) :
    d G (L ∪ R) x = d G L x + d G R x := by
  unfold d N
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem d_cut (U T : Finset V) (x : V) (h : T ⊆ U) :
    d G U x = d G (U \ T) x + d G T x := by
  rw [← d_union _ _ _ _ disjoint_sdiff.symm, sdiff_union_of_subset h]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem degrees_cut (G : SimpleGraph V) [DecidableRel G.Adj] (U T : Finset V) (h : T ⊆ U) :
    ∑ x ∈ U, d G U x = ∑ x ∈ U \ T, d G (U \ T) x + ∑ x ∈ T, d G T x +
      2 * ∑ x ∈ T, d G (U \ T) x := by
  rw [← sum_sdiff h]
  simp only [d_cut G U T _ h, sum_add_distrib]
  rw [sum_cross G (U \ T) T]
  omega

end Erdos556.Six
end

-- SixCore
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V]

structure Around (G : SimpleGraph V) [DecidableRel G.Adj] (U A B T : Finset V)
    (v : V) : Prop where
  center : v ∈ U
  near : A = N G U v
  far : B = U \ insert v A
  guard : Protected G A T
  free : NoSix G U

namespace Around
variable {G : SimpleGraph V} [DecidableRel G.Adj] {U A B T : Finset V} {v : V}
    (s : Around G U A B T v)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem part : insert v A ⊆ U ∧ v ∉ A ∧ Disjoint (insert v A) B ∧ insert v A ∪ B = U := by
  have h : insert v A ⊆ U := insert_subset s.center (s.near ▸ filter_subset _ _)
  rw [s.far]
  exact ⟨h, by simp [s.near, N], disjoint_sdiff, union_sdiff_of_subset h⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cost :
    ∑ x ∈ A, d G U x ≤ 3 * A.card + T.card + B.card + (H G A B).card + excess G A B := by
  have h : H G A B ⊆ B := filter_subset _ _
  have lo : ∑ y ∈ B \ H G A B, d G A y ≤ (B \ H G A B).card := by
    rw [← mul_one (B \ H G A B).card, ← smul_eq_mul]
    apply sum_le_card_nsmul
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    exact Nat.le_of_lt_succ (lt_of_not_ge fun hd => hn (mem_filter.mpr ⟨hy, hd⟩))
  have hi : ∑ y ∈ H G A B, d G A y = 2 * (H G A B).card + excess G A B := by
    unfold excess
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun y hy => (Nat.add_sub_of_le (mem_filter.mp hy).2).symm
  have eq : ∑ x ∈ A, d G U x =
      A.card + ∑ x ∈ A, d G A x + ∑ y ∈ B, d G A y := by
    rw [← s.part.2.2.2, ← sum_cross G A B]
    conv => rhs; lhs; lhs; rw [← mul_one A.card, ← smul_eq_mul, ← sum_const]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have av : G.Adj x v := ((mem_filter.mp (s.near ▸ hx : x ∈ N G U v)).2).symm
    rw [d_union _ _ _ _ s.part.2.2.1]
    simp [d, N, filter_insert, av, s.part.2.1, Nat.add_comm]
  have := card_sdiff_add_card_eq_card h
  have := sum_sdiff (f := d G A) h
  have := s.guard.2.1
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fromA {x : V} (hx : x ∈ A) : x ∈ U ∧ G.Adj v x :=
  mem_filter.mp (s.near ▸ hx : x ∈ N G U v)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fromB {r : V} (hr : r ∈ B) :
    r ∈ U ∧ r ≠ v ∧ ∀ x ∈ A, r ≠ x := by
  rw [s.far] at hr
  obtain ⟨hu, h⟩ := mem_sdiff.mp hr
  exact ⟨hu, fun e => h (mem_insert.mpr (.inl e)),
    fun x hx e => h (mem_insert.mpr (.inr (e ▸ hx)))⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem avoid {r : V} (hr : r ∈ H G A B) : N G A r ⊆ A \ T := by
  obtain ⟨rb, two⟩ := mem_filter.mp hr
  obtain ⟨ru, rv, ra⟩ := s.fromB rb
  intro x hx
  obtain ⟨xa, rx⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨xa, fun xt => ?_⟩
  obtain ⟨y, hy, yx⟩ := exists_mem_ne (s := N G A r) two x
  obtain ⟨ya, ry⟩ := mem_filter.mp hy
  obtain ⟨a, ha, b, hb, nd, xa', ab⟩ := s.guard.2.2.2.2 x xt y ya yx.symm
  obtain ⟨au, va⟩ := s.fromA ha
  obtain ⟨bu, vb⟩ := s.fromA hb
  obtain ⟨xu, vx⟩ := s.fromA xa
  obtain ⟨yu, vy⟩ := s.fromA ya
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at nd
  obtain ⟨⟨xy, xaa, xb⟩, ⟨ya', yb⟩, ab'⟩ := nd
  rcases ab with ab | yb'
  · refine s.free v s.center y yu r ru x xu a au b bu ?_ vy ry.symm rx xa' ab vb.symm
    simp [vx.ne, vy.ne, va.ne, vb.ne, rv.symm, yx, ry.ne.symm, ya', yb,
      ra _ ha, ra _ hb, rx.ne, xaa, xb, ab']
  · refine s.free v s.center a au x xu r ru y yu b bu ?_ va xa'.symm rx.symm ry yb' vb.symm
    simp [vx.ne, vy.ne, va.ne, vb.ne, rv.symm, (Ne.symm xaa), (ra _ ha).symm,
      (Ne.symm ya'), ab', rx.ne.symm, xy, xb, ry.ne, ra _ hb, yb]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem separate {r q : V} (hr : r ∈ H G A B) (hq : q ∈ H G A B)
    (rq : r ≠ q) (three : 2 < d G A r) : Disjoint (N G A r) (N G A q) := by
  obtain ⟨ru, rv, ra⟩ := s.fromB (mem_filter.mp hr).1
  obtain ⟨qu, qv, qa⟩ := s.fromB (mem_filter.mp hq).1
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨xa, rx⟩ := mem_filter.mp hx
  have qx := (mem_filter.mp hx').2
  obtain ⟨y, hy, yx⟩ := exists_mem_ne (s := N G A q) (mem_filter.mp hq).2 x
  obtain ⟨ya, qy⟩ := mem_filter.mp hy
  obtain ⟨z, hz, hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x,y}) (t := N G A r) (card_le_two.trans_lt three)
  obtain ⟨za, rz⟩ := mem_filter.mp hz
  simp only [mem_insert, mem_singleton, not_or] at hn
  obtain ⟨xu, vx⟩ := s.fromA xa
  obtain ⟨yu, vy⟩ := s.fromA ya
  obtain ⟨zu, vz⟩ := s.fromA za
  refine s.free v s.center z zu r ru x xu q qu y yu ?_ vz rz.symm rx qx.symm qy vy.symm
  simp [vz.ne, vx.ne, vy.ne, rv.symm, qv.symm, rz.ne.symm, hn.1, (qa _ za).symm,
    hn.2, rx.ne, rq, ra _ ya, qx.ne.symm, yx.symm, qy.ne]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem spend (S : Finset V) (hs : S ⊆ H G A B) (ne : S.Nonempty) :
    2 + ∑ r ∈ S, (d G A r - 2) ≤ (S.biUnion (N G A)).card := by
  induction S using strongInductionOn with
  | _ S ih =>
    by_cases pos : ∃ r ∈ S, 2 < d G A r
    · obtain ⟨r, hr, rd⟩ := pos
      have sub := (erase_subset r S).trans hs
      have dis : Disjoint (N G A r) ((S.erase r).biUnion (N G A)) := by
        rw [disjoint_biUnion_right]
        exact fun q hq => s.separate (hs hr) (sub hq) (mem_erase.mp hq).1.symm rd
      have hu : S.biUnion (N G A) = N G A r ∪ (S.erase r).biUnion (N G A) := by
        rw [← biUnion_insert, insert_erase hr]
      rw [hu, card_union_of_disjoint dis, ← add_sum_erase _ _ hr]
      change _ ≤ d G A r + _
      by_cases rem : (S.erase r).Nonempty
      · have := ih _ (erase_ssubset hr) sub rem
        omega
      · rw [not_nonempty_iff_eq_empty.mp rem, sum_empty]
        omega
    · obtain ⟨r, hr⟩ := ne
      have h0 : ∑ q ∈ S, (d G A q - 2) = 0 :=
        sum_eq_zero fun q hq => Nat.sub_eq_zero_of_le (le_of_not_gt fun h => pos ⟨q,hq,h⟩)
      rw [h0, add_zero]
      exact (mem_filter.mp (hs hr)).2.trans (card_le_card (subset_biUnion_of_mem _ hr))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem oneCap (h : (H G A B).card = 1) : 2 + excess G A B + T.card ≤ A.card := by
  have hs := s.spend (H G A B) (Subset.refl _) (card_pos.mp (by omega))
  have sub : (H G A B).biUnion (N G A) ⊆ A \ T :=
    biUnion_subset_iff_forall_subset.mpr fun _ hr => s.avoid hr
  exact (Nat.add_le_add_right (hs.trans (card_le_card sub)) _).trans_eq
    (card_sdiff_add_card_eq_card s.guard.1)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem manyCap (h : 2 ≤ (H G A B).card) (p : 0 < excess G A B) :
    4 + excess G A B + T.card ≤ A.card := by
  obtain ⟨r,hr,rd⟩ : ∃ r ∈ H G A B, 2 < d G A r := by
    by_contra hn
    exact p.ne' (sum_eq_zero fun q hq =>
      Nat.sub_eq_zero_of_le (le_of_not_gt fun hd => hn ⟨q,hq,hd⟩))
  let S := (H G A B).erase r
  have sub : S ⊆ H G A B := erase_subset _ _
  have hs := s.spend S sub (card_pos.mp (by unfold S; rw [card_erase_of_mem hr]; omega))
  have dis : Disjoint (N G A r) (S.biUnion (N G A)) := by
    rw [disjoint_biUnion_right]
    exact fun q hq => s.separate hr (sub hq) (mem_erase.mp hq).1.symm rd
  have inc : N G A r ∪ S.biUnion (N G A) ⊆ A \ T :=
    union_subset (s.avoid hr) (biUnion_subset_iff_forall_subset.mpr fun _ hq => s.avoid (sub hq))
  have le := card_le_card inc
  rw [card_union_of_disjoint dis] at le
  change d G A r + _ ≤ _ at le
  have := card_sdiff_add_card_eq_card s.guard.1
  unfold excess
  rw [← add_sum_erase _ _ hr]
  unfold S at *
  omega

end Around
end Erdos556.Six
end

-- P5
section
namespace Erdos556.Six
open Finset

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}

private def Square (G : SimpleGraph V) (A : Finset V) (x : V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, [x,a,b,c].Nodup ∧
    G.Adj x a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c x
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem Square.lift {R : Finset V} {x : V} (h : Square G R x) (sub : R ⊆ A) :
    Square G A x := by
  obtain ⟨a,ha,b,hb,c,hc,edges⟩ := h
  exact ⟨a,sub ha,b,sub hb,c,sub hc,edges⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem NoFive.restrict {R : Finset V} (h : NoFive G A) (sub : R ⊆ A) : NoFive G R :=
  fun a ha b hb c hc d hd e he => h a (sub ha) b (sub hb) c (sub hc) d (sub hd) e (sub he)

variable [DecidableEq V]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem closed {x : V} (free : NoFive G A) (hx : x ∈ A) (sq : Square G A x) :
    (∀ y ∈ N G A x, Square G A y) ∧ d G A x ≤ 3 := by
  obtain ⟨a,ha,b,hb,c,hc,nd,xa,ab,bc,cx⟩ := sq
  have sub : N G A x ⊆ {a,b,c} := by
    intro y hy
    obtain ⟨hy, xy⟩ := mem_filter.mp hy
    by_contra hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    refine free y hy x hx a ha b hb c hc (List.nodup_cons.mpr ⟨?_,nd⟩) xy.symm xa ab bc
    simp [xy.ne.symm, hn.1, hn.2.1, hn.2.2]
  refine ⟨?_, (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_le_two _))⟩
  intro y hy
  have hy' := sub hy
  simp only [mem_insert, mem_singleton] at hy'
  have xb : x ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have ac : a ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
  rcases hy' with rfl | rfl | rfl
  · exact ⟨b,hb,c,hc,x,hx,by simp [ab.ne,ac,xa.ne.symm,bc.ne,xb.symm,cx.ne],
      ab,bc,cx,xa⟩
  · exact ⟨c,hc,x,hx,a,ha,by simp [bc.ne,xb.symm,ab.ne.symm,cx.ne,ac.symm,xa.ne],
      bc,cx,xa,ab⟩
  · exact ⟨x,hx,a,ha,b,hb,by simp [cx.ne,ac.symm,bc.ne.symm,xa.ne,xb,ab.ne],
      cx,xa,ab,bc⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem guard_pair {x y : V} (sq : Square G A x) (xy : x ≠ y) :
    ∃ a ∈ A, ∃ b ∈ A, [x,y,a,b].Nodup ∧ G.Adj x a ∧ (G.Adj a b ∨ G.Adj y b) := by
  obtain ⟨a,ha,b,hb,c,hc,nd,xa,ab,bc,cx⟩ := sq
  have xb : x ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have ac : a ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
  by_cases ya : y = a
  · subst y
    exact ⟨c,hc,b,hb,by simp [xa.ne, cx.ne.symm, xb, ac, ab.ne, bc.ne.symm],
      cx.symm, .inl bc.symm⟩
  by_cases yb : y = b
  · subst y
    exact ⟨a,ha,c,hc,by simp [xb,xa.ne,cx.ne.symm,ab.ne.symm,bc.ne,ac],xa,.inr bc⟩
  exact ⟨a,ha,b,hb,by simp [xy,xa.ne,xb,ya,yb,ab.ne],xa,.inl ab⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem lowCore (free : NoFive G A) (none : ∀ x ∈ A, ¬ Square G A x)
    (lo : ∀ x ∈ A, 2 ≤ d G A x) (x : V) (hx : x ∈ A) : d G A x ≤ 2 := by
  by_contra! big
  obtain ⟨a,ha⟩ := (card_pos (s := N G A x)).mp (by exact lt_trans (by decide : 0 < 2) big)
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  obtain ⟨b,hb,bx⟩ := exists_mem_ne (s := N G A a) (lo a ha) x
  obtain ⟨hb,ab⟩ := mem_filter.mp hb
  obtain ⟨c,hc,hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,b}) (t := N G A x) (card_le_two.trans_lt big)
  obtain ⟨hc,xc⟩ := mem_filter.mp hc
  simp only [mem_insert,mem_singleton,not_or] at hn
  have nb : ¬ G.Adj b c := fun bc => none x hx ⟨a,ha,b,hb,c,hc,
    by simp [xa.ne,bx.symm,xc.ne,ab.ne,Ne.symm hn.1,Ne.symm hn.2],xa,ab,bc,xc.symm⟩
  have xb : G.Adj x b := by
    obtain ⟨z,hz,za⟩ := exists_mem_ne (s := N G A b) (lo b hb) a
    obtain ⟨hz,bz⟩ := mem_filter.mp hz
    by_cases zx : z = x
    · exact zx ▸ bz.symm
    have zc : z ≠ c := fun e => nb (e ▸ bz)
    exact False.elim (free z hz b hb a ha x hx c hc
      (by simp [bz.ne.symm,za,zx,zc,ab.ne.symm,bx,Ne.symm hn.2,xa.ne.symm,Ne.symm hn.1,xc.ne])
      bz.symm ab.symm xa.symm xc)
  obtain ⟨z,hz,zx⟩ := exists_mem_ne (s := N G A c) (lo c hc) x
  obtain ⟨hz,cz⟩ := mem_filter.mp hz
  by_cases za : z = a
  · subst z
    exact none x hx ⟨b,hb,a,ha,c,hc,
      by simp [xb.ne,xa.ne,xc.ne,ab.ne.symm,Ne.symm hn.2,Ne.symm hn.1],xb,ab.symm,cz.symm,xc.symm⟩
  have zb : z ≠ b := fun e => nb (e ▸ cz.symm)
  exact free z hz c hc x hx a ha b hb
    (by simp [cz.ne.symm,zx,za,zb,xc.ne.symm,hn.1,hn.2,xa.ne,xb.ne,ab.ne])
    cz.symm xc.symm xa ab
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem forestCost (free : NoFive G A) (none : ∀ x ∈ A, ¬ Square G A x) :
    ∑ x ∈ A, d G A x ≤ 2 * A.card := by
  induction A using strongInductionOn with
  | _ A ih =>
    by_cases lo : ∀ x ∈ A, 2 ≤ d G A x
    · rw [mul_comm, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (lowCore free none lo)
    push Not at lo
    obtain ⟨x,hx,small⟩ := lo
    have sub : ({x} : Finset V) ⊆ A := singleton_subset_iff.mpr hx
    have cut := degrees_cut G A _ sub
    have css := card_sdiff_add_card_eq_card sub
    have ss : A \ {x} ⊂ A := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h hx)).2 (mem_singleton_self x)
    have cost := ih _ ss (free.restrict ss.1) fun y hy sq => none y (ss.1 hy) (sq.lift ss.1)
    have eq := d_cut G A _ x sub
    have iso : d G {x} x = 0 := by simp [d,N]
    rw [sum_singleton, sum_singleton] at cut
    rw [card_singleton] at css
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem p5_bound (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (free : NoFive G A) : ∃ T, Protected G A T := by
  classical
  let T := A.filter (Square G A)
  have sub : T ⊆ A := filter_subset _ _
  have enclosed : ∀ x ∈ T, N G A x ⊆ T := by
    intro x hx y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,
      (closed free (sub hx) (mem_filter.mp hx).2).1 y hy⟩
  have bound : ∀ x ∈ T, d G A x ≤ 3 := fun _ hx =>
    (closed free (sub hx) (mem_filter.mp hx).2).2
  refine ⟨T,sub,?_,enclosed,bound,fun _ hx _ _ h => guard_pair (mem_filter.mp hx).2 h⟩
  have cost := forestCost (free.restrict (show A \ T ⊆ A from sdiff_subset)) (by
    intro x hx sq
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, sq.lift sdiff_subset⟩))
  have zero : ∑ x ∈ T, d G (A \ T) x = 0 := by
    refine sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_of_forall_notMem fun y hy => ?_)
    obtain ⟨hy,xy⟩ := mem_filter.mp hy
    exact (mem_sdiff.mp hy).2 (enclosed x hx (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,xy⟩))
  have le : ∑ x ∈ T, d G T x ≤ T.card * 3 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    have h := bound x hx
    rw [d_cut G A T x sub] at h
    omega
  have := card_sdiff_add_card_eq_card sub
  rw [degrees_cut _ _ _ sub,zero]
  omega

end Erdos556.Six
end

-- SixLocal
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U A B T : Finset V} {v : V}

namespace Around
variable (s : Around G U A B T v)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem sparseB {u : V} (hu : u ∈ B) : d G (H G A B) u ≤ 1 := by
  apply card_le_one.mpr
  intro r hr q hq
  by_contra rq
  obtain ⟨hr,ur⟩ := mem_filter.mp hr
  obtain ⟨hq,uq⟩ := mem_filter.mp hq
  obtain ⟨rb,r2⟩ := mem_filter.mp hr
  obtain ⟨qb,q2⟩ := mem_filter.mp hq
  obtain ⟨x,hx,_⟩ := exists_mem_ne (s := N G A r) r2 v
  obtain ⟨y,hy,yx⟩ := exists_mem_ne (s := N G A q) q2 x
  obtain ⟨xa,rx⟩ := mem_filter.mp hx
  obtain ⟨ya,qy⟩ := mem_filter.mp hy
  obtain ⟨xu,vx⟩ := mem_filter.mp (s.near ▸ xa : x ∈ N G U v)
  obtain ⟨yu,vy⟩ := mem_filter.mp (s.near ▸ ya : y ∈ N G U v)
  have diff : ∀ z ∈ B, z ≠ v ∧ z ≠ x ∧ z ≠ y := by
    intro z hz
    have nh := (mem_sdiff.mp (s.far ▸ hz : z ∈ U \ insert v A)).2
    exact ⟨fun e => nh (mem_insert.mpr (.inl e)), fun e => nh (mem_insert.mpr (.inr (e ▸ xa))),
      fun e => nh (mem_insert.mpr (.inr (e ▸ ya)))⟩
  have sub : B ⊆ U := s.far ▸ sdiff_subset
  obtain ⟨rv,_,ry⟩ := diff r rb
  obtain ⟨qv,qx,_⟩ := diff q qb
  obtain ⟨uv,ux,uy⟩ := diff u hu
  refine s.free v s.center x xu r (sub rb) u (sub hu) q (sub qb) y yu ?_
    vx rx.symm ur.symm uq qy vy.symm
  simp [vx.ne,rv.symm,uv.symm,qv.symm,vy.ne,rx.ne.symm,ux.symm,qx.symm,yx.symm,
    ur.ne.symm,rq,ry,uq.ne,uy,qy.ne]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem heavy (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x) :
    k * (H G A B).card ≤ B.card + excess G A B := by
  have budget : ∑ r ∈ H G A B, d G B r ≤ B.card := by
    rw [sum_cross, ← mul_one B.card, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ hu => s.sparseB hu
  have h : k * (H G A B).card ≤ ∑ r ∈ H G A B, (d G B r + (d G A r - 2)) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro r hr
    obtain ⟨ru,rn⟩ := mem_sdiff.mp (s.far ▸ (mem_filter.mp hr).1 : r ∈ U \ insert v A)
    have rv : ¬ G.Adj r v := fun e => rn (mem_insert.mpr (.inr
      (s.near.symm ▸ (mem_filter.mpr ⟨ru,e.symm⟩ : r ∈ N G U v))))
    have kk := lo r ru
    rw [← s.part.2.2.2, d_union _ _ _ _ s.part.2.2.1] at kk
    have eq : d G (insert v A) r = d G A r := by simp [d,N,filter_insert,rv]
    omega
  rw [sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_right budget _)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem localBudget :
    ∑ x ∈ A, d G U x ≤ 3 * A.card + B.card + (H G A B).card + A.card ∧
    ((H G A B).card ≤ 1 ∨
      (excess G A B = 0 ∧ 2 + T.card ≤ A.card) ∨ 4 + excess G A B + T.card ≤ A.card) := by
  have le := s.cost
  have t := card_le_card s.guard.1
  rcases Nat.eq_zero_or_pos (H G A B).card with z|pos
  · have eq : excess G A B = 0 := by simp [excess,card_eq_zero.mp z]
    omega
  by_cases one : (H G A B).card = 1
  · have := s.oneCap one
    omega
  by_cases zero : excess G A B = 0
  · obtain ⟨r,hr⟩ := card_pos.mp pos
    have h : 2 ≤ (A \ T).card := (mem_filter.mp hr).2.trans (card_le_card (s.avoid hr))
    have := card_sdiff_add_card_eq_card s.guard.1
    omega
  have := s.manyCap (by omega) (by omega)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem balance (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x)
    (regime : (k = 2 ∧ U.card ≤ 20) ∨ (k = 3 ∧ U.card = 21)) :
    (k = 2 → 2 * (∑ x ∈ A, d G U x) + 21 * A.card ≤ 2 * (A.card * A.card) + 137) ∧
    (k = 3 → 3 * (∑ x ∈ A, d G U x) + 31 * A.card ≤ 3 * (A.card * A.card) + 200) := by
  have eq := card_sdiff_add_card_eq_card s.part.1
  rw [← s.far, card_insert_of_notMem s.part.2.1] at eq
  have h := s.heavy k lo
  have le := s.cost
  obtain ⟨basic,alt⟩ := s.localBudget
  have tan (a m : ℕ) : (2 * m + 1) * a ≤ a * a + m * (m + 1) := by
    rcases le_or_gt a m with p|p
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le p
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_comm b a]
      omega
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ a from p)
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_comm b m]
      omega
  have six := tan A.card 6
  have seven := tan A.card 7
  rcases regime with ⟨r,n⟩|⟨r,n⟩ <;> subst k <;> omega

end Around
end Erdos556.Six
end

-- Six
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
private theorem cancelSquares (k p q : ℕ)
    (pt : ∀ v ∈ U, k * (∑ x ∈ N G U v, d G U x) + p * d G U v ≤
      k * (d G U v * d G U v) + q) :
    p * (∑ x ∈ U, d G U x) ≤ U.card * q := by
  have h := sum_le_sum pt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_cross_weighted, sum_const, smul_eq_mul] at h
  exact Nat.le_of_add_le_add_left h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem coreEstimate (free : NoSix G U) (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x)
    (regime : (k = 2 ∧ U.card ≤ 20) ∨ (k = 3 ∧ U.card = 21)) :
    (k = 2 → 21 * (∑ x ∈ U, d G U x) ≤ U.card * 137) ∧
    (k = 3 → 31 * (∑ x ∈ U, d G U x) ≤ U.card * 200) := by
  have pt (v : V) (hv : v ∈ U) :
      (k = 2 → 2 * (∑ x ∈ N G U v, d G U x) + 21 * d G U v ≤
        2 * (d G U v * d G U v) + 137) ∧
      (k = 3 → 3 * (∑ x ∈ N G U v, d G U x) + 31 * d G U v ≤
        3 * (d G U v * d G U v) + 200) := by
    obtain ⟨T,ht⟩ := p5_bound G _ (five_free hv free)
    exact (Around.mk hv rfl rfl ht free).balance k lo regime
  exact ⟨fun e => cancelSquares 2 _ _ fun v hv => (pt v hv).1 e,
    fun e => cancelSquares 3 _ _ fun v hv => (pt v hv).2 e⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem peel {v : V} (hv : v ∈ U) :
    (∑ x ∈ U, d G U x) = (∑ x ∈ U \ {v}, d G (U \ {v}) x) + 2 * d G U v := by
  have sub := singleton_subset_iff.mpr hv
  have iso : d G {v} v = 0 := by simp [d,N]
  rw [degrees_cut _ _ _ sub, sum_singleton, sum_singleton, d_cut G U {v} v sub, iso,
    add_zero, add_zero]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem restrictSix (free : NoSix G U) {S : Finset V} (sub : S ⊆ U) : NoSix G S :=
  fun a ha b hb c hc d hd e he f hf =>
    free a (sub ha) b (sub hb) c (sub hc) d (sub hd) e (sub he) f (sub hf)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem smallWindow (free : NoSix G U) (order : U.card ≤ 20) :
    ∑ x ∈ U, d G U x < 6 * U.card + 12 := by
  induction U using strongInductionOn with
  | _ U ih =>
    by_cases lo : ∀ x ∈ U, 2 + 2 ≤ d G U x
    · have := (coreEstimate free 2 lo (.inl ⟨rfl,order⟩)).1 rfl
      omega
    push Not at lo
    obtain ⟨v,hv,small⟩ := lo
    have eq := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hv)
    rw [card_singleton] at eq
    have ss : U \ {v} ⊂ U := ⟨sdiff_subset,
      fun h => (mem_sdiff.mp (h hv)).2 (mem_singleton_self v)⟩
    have := ih _ ss (restrictSix free ss.1) (by omega)
    rw [peel (G := G) hv]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cap21 (free : NoSix G U) (order : U.card = 21) :
    ∑ x ∈ U, d G U x < 140 := by
  by_cases lo : ∀ x ∈ U, 3 + 2 ≤ d G U x
  · have := (coreEstimate free 3 lo (.inr ⟨rfl,order⟩)).2 rfl
    omega
  push Not at lo
  obtain ⟨v,hv,small⟩ := lo
  have eq := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hv)
  rw [card_singleton] at eq
  have := smallWindow (restrictSix free (show U \ {v} ⊆ U from sdiff_subset)) (by omega)
  rw [peel (G := G) hv]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem avoidColour (c : Coloring 21) (h : ¬ HasMonoCycle c 6) (k : Color) :
    NoSix (c.colourGraph k) univ := by
  intro a _ b _ x _ y _ z _ w _ nd ab bx xy yz zw wa
  apply h
  refine ⟨[a,b,x,y,z,w].get,k,fun _ _ e => nd.get_inj_iff.mp e,?_⟩
  intro i
  fin_cases i
  · exact ab.2
  · exact bx.2
  · exact xy.2
  · exact yz.2
  · exact zw.2
  · exact wa.2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ramsey_six : RamseyCycle 6 21 := by
  intro c
  by_contra h
  obtain ⟨k,large⟩ := exists_colour_above (B := 69) c (by decide)
  let F := c.colourGraph k
  have small := cap21 (avoidColour c h k) (by simp [Vertex])
  have eq (v : Vertex 21) : d F univ v = F.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rfl
  change ∑ v, d F univ v < 140 at small
  simp only [eq, SimpleGraph.sum_degrees_eq_twice_card_edges] at small
  change 69 < F.edgeFinset.card at large
  omega

end Erdos556.Six
end

-- LevelsArithmetic
section
namespace Erdos556.Levels

def pairs (m : ℕ) : ℕ := m * (m - 1) / 2

private def entry (data i : ℕ) : ℕ := (data / 1000^i) % 1000

def p6 : ℕ → ℕ := entry
  257248240232224216208201193185178171163156149142135129122116109103097091085079073068062057052047042038033029025021017014010006003001000000

def p8 : ℕ → ℕ := entry
  292281270260250240231221211202193184176167159151142135128120113106098092086080074069062057052049043038033029025022021015010006003001000000

def p10 : ℕ → ℕ := entry
  299289279270260249240230220211203196187177169160151144137131123115109102095088083081073064058053048044039037036028021015010006003001000000

def p12 : ℕ → ℕ := entry
  316305296287277267257248238227217208201194184174167160154145136128123121111100092086080074069063058056055045036028021015010006003001000000

def allTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n + 1 => f (n + 1) && allTo f n
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem extract {f : ℕ → Bool} {m i : ℕ} (h : allTo f m = true) (le : i ≤ m) :
    f i = true := by
  induction m with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h
  | succ m ih =>
    rw [allTo, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact h.1
    · exact ih h.2 (by omega)

private def baseCheck (m : ℕ) : Bool :=
  let x := p6 m + 1
  decide (pairs m < x) ||
    (decide (22 * m ≤ 20 * x) &&
      decide (22 * m * x + 12 * (m - 1) * m * m < 20 * x * x))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem baseTable : allTo baseCheck 45 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem baseBound (m e : ℕ) (hm : m ≤ 45) (he : e ≤ pairs m)
    (quad : 20 * e * e ≤ 22 * m * e + 12 * (m - 1) * m * m) : e ≤ p6 m := by
  have tab := extract baseTable hm
  simp only [baseCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at tab
  by_contra bad
  let x := p6 m + 1
  have inc : x ≤ e := by omega
  rcases tab with trivial | ⟨slope, gap⟩
  · omega
  · have right := Nat.mul_le_mul_right e (Nat.mul_le_mul_left 20 inc)
    have left := Nat.mul_le_mul_right (e - x) slope
    rw [Nat.mul_sub, Nat.mul_sub] at left
    have a := Nat.mul_le_mul_left (22 * m) inc
    have b := Nat.mul_le_mul_left (20 * x) inc
    unfold x at *
    omega

def nearCheck (l : ℕ) (p q : ℕ → ℕ) (M : ℕ) : Bool :=
  if M < l + 2 then decide (pairs M ≤ p M) else
  let m := M - l
  decide (q M ≤ p M) &&
    decide (pairs l + p (m - 1) + l + m - 1 ≤ p M) &&
    allTo (fun u => decide (pairs l + p u + 2 * m ≤ p M + u)) m

def cut (budget target a d sub one zh : ℕ) : Bool :=
  decide (budget + sub + 2 * one + zh + (d + 1) * a < (d + 2) * (target + 1)) ||
  decide (budget + sub + one + d * a < (d + 1) * (target + 1)) ||
  (decide (1 ≤ d) && decide (budget + sub + (d - 1) * a < d * (target + 1)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cutSound {budget target a d sub one zh E A : ℕ}
    (ha : A ≤ a) (h0 : d * E + A ≤ budget + sub)
    (h1 : (d + 1) * E + A ≤ budget + sub + one)
    (h2 : (d + 2) * E + A ≤ budget + sub + 2 * one + zh)
    (hc : cut budget target a d sub one zh = true) : E + A ≤ target := by
  by_contra bad
  have inc : target + 1 ≤ E + A := by omega
  simp only [cut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ((c | c) | ⟨hd, c⟩)
  · have u := Nat.mul_le_mul_left (d + 2) inc
    have v := Nat.mul_le_mul_left (d + 1) ha
    rw [Nat.mul_add _ E A, Nat.add_mul _ _ A] at u
    rw [Nat.add_mul _ _ A] at v
    omega
  · have u := Nat.mul_le_mul_left (d + 1) inc
    have v := Nat.mul_le_mul_left d ha
    rw [Nat.mul_add _ E A, Nat.add_mul _ _ A] at u
    omega
  · have u := Nat.mul_le_mul_left d inc
    have v := Nat.mul_le_mul_left (d - 1) ha
    rw [Nat.mul_add _ E A] at u
    rw [Nat.sub_mul _ _ A] at v
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem near8 : allTo (nearCheck 6 p8 p6) 45 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem near10 : allTo (nearCheck 8 p10 p8) 45 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem near12 : allTo (nearCheck 10 p12 p10) 45 = true := by decide +kernel

def tailCheck (budget target a one zh step : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, d, sub => cut budget target a d sub one zh
  | r + 1, d, sub =>
    cut budget target a d sub one zh ||
      tailCheck budget target a one zh step r (d + 1) (sub + step)

def tree (p : ℕ → ℕ) (l m target low tail z h : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, alpha, d, sub =>
    let a := alpha + tail
    decide (p m + a ≤ target) ||
      tailCheck (l * m) target a (p z + z * (m - z - h)) (z * h) (p (m - 1)) tail d sub
  | r + 1, top, alpha, d, sub =>
    let a := alpha + (r + 1) * top + tail
    decide (p m + a ≤ target) ||
      cut (l * m) target a d sub (p z + z * (m - z - h)) (z * h) ||
      allTo (fun t => decide (t < low) ||
        tree p l m target low tail z h r t (alpha + t) (d + 1) (sub + p (m - t))) top

def profileCheck (l : ℕ) (p : ℕ → ℕ) (M : ℕ) : Bool :=
  if M < l + 2 then true else
  let m := M - l
  let target := p M - (pairs l - (l - 4))
  allTo (fun b =>
    if b = 1 ∨ l / 2 < b then
      let low := if b = 1 then 0 else 1
      let cap := min (l / 2) (l + 1 - b)
      let tail := b - cap
      allTo (fun y =>
        decide (y < low) || decide (cap * y + tail + p m ≤ target) ||
        if cap = 1 then
          tree p l m target low tail (m - y) 1 0 y y 0 0
        else
          allTo (fun x => decide (x < low) ||
            tree p l m target low tail (m - y) x (cap - 2) x (y + x) 1 (p (m - x))) y) m
    else true) l
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem checkedSucc {f : ℕ → Bool} {m : ℕ} (x : f (m + 1) = true)
    (xs : allTo f m = true) : allTo f (m + 1) = true := by
  rw [allTo, x, xs]; rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profiles8_45 : allTo (profileCheck 6 p8) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profiles10_45 : allTo (profileCheck 8 p10) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profiles12_45 : allTo (profileCheck 10 p12) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel

end Erdos556.Levels
end

-- LevelsBridge
section
namespace Erdos556.Levels

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 => prefixSum f d + f (d+1)

def cost (p H : Nat → Nat) (m : Nat) := prefixSum (fun i => p (m-H i))

structure Profile (p H L : Nat → Nat) (l m E A b c t low : Nat) : Prop where
  sentinel : b = 1 ∨ l/2 < b
  ceiling : b ≤ l
  cap : c = min (l/2) (l+1-b)
  tail : t = b-c
  lower : low = if b = 1 then 0 else 1
  size : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  floorH : ∀ i, i < c → low ≤ H i
  ones : ∀ i, c ≤ i → i < c+t → H i = 1
  area : A = H 0 + prefixSum H (c-1) + t
  outside : E ≤ p m
  first : E ≤ L 0 + (p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1))
  twice : 2*E ≤ L 0 + 2*(p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1)) + (m-H 0)*H 1
  levels : ∀ i, 1 ≤ i → i < c+t → E ≤ L i + p (m-H i)
  budget : A + L 0 + prefixSum L (c+t-1) ≤ l*m

variable {p H L : Nat → Nat} {l m E A b c t low : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sumMono (f : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    prefixSum f i ≤ prefixSum f j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    · rw [prefixSum]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem levelSum (a : Profile p H L l m E A b c t low) {d : Nat} (hd : d < c+t) :
    d*E ≤ prefixSum L d + cost p H m d := by
  induction d with
  | zero => simp
  | succ i ih =>
    have h := ih (by omega)
    have h' := a.levels (i+1) (by omega) hd
    rw [Nat.succ_mul, prefixSum, show cost p H m (i+1) = cost p H m i + p (m-H (i+1)) from rfl]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profilePrune (a : Profile p H L l m E A b c t low)
    {d bound T : Nat} (hd : d < c+t) (ha : A ≤ bound)
    (hc : cut (l*m) T bound d (cost p H m d)
      (p (m-H 0)+(m-H 0)*(m-(m-H 0)-H 1)) ((m-H 0)*H 1) = true) :
    E+A ≤ T := by
  have r := levelSum a hd
  have u := sumMono L (show d ≤ c+t-1 by omega)
  have v := a.budget
  have w := a.first
  have x := a.twice
  apply cutSound ha _ _ _ hc
  · omega
  · rw [Nat.succ_mul]; omega
  · rw [Nat.succ_mul, Nat.succ_mul]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem tailSound (a : Profile p H L l m E A b c t low)
    {d n T : Nat} (hd : d+1+n = c+t) (hstart : c ≤ d+1)
    (hc : tailCheck (l*m) T A (p (m-H 0)+(m-H 0)*(m-(m-H 0)-H 1))
       ((m-H 0)*H 1) (p (m-1)) n d (cost p H m d) = true) : E+A ≤ T := by
  induction n generalizing d with
  | zero => exact profilePrune a (d := d) (by omega) (Nat.le_refl A) (by simpa [tailCheck] using hc)
  | succ n ih =>
    rw [tailCheck, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact profilePrune a (d := d) (by omega) (Nat.le_refl A) hc
    · have he : cost p H m (d+1) = cost p H m d + p (m-1) := by
        change cost p H m d + p (m-H (d+1)) = _
        rw [a.ones _ hstart (by omega)]
      apply ih (d := d+1) (by omega) (by omega)
      rw [he]; exact hc
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem areaBound (a : Profile p H L l m E A b c t low)
    {d n : Nat} (hd : d+n+1 = c) :
    A ≤ H 0 + prefixSum H d + n * H d + t := by
  induction n generalizing d with
  | zero =>
    have hu : c-1 = d := by omega
    simp only [a.area, hu, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | succ n ih =>
    have h := ih (d := d+1) (by omega)
    rw [prefixSum] at h
    have r := a.mono d
    have u := Nat.mul_le_mul_left n r
    rw [Nat.succ_mul]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem treeSound (a : Profile p H L l m E A b c t low)
    {d n T : Nat} (hd : d+n+1 = c)
    (hc : tree p l m T low t (m-H 0) (H 1) n (H d) (H 0 + prefixSum H d)
      d (cost p H m d) = true) : E+A ≤ T := by
  have hA := areaBound a hd
  have hE := a.outside
  induction n generalizing d with
  | zero =>
    have he : c-1 = d := by omega
    have he' := a.area
    rw [he] at he'
    rw [tree, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · rw [decide_eq_true_eq] at hc; omega
    · rw [← he'] at hc
      exact tailSound a (d := d) (n := t) (by omega) (by omega) hc
  | succ n ih =>
    simp only [tree, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with (hc | hc) | hc
    · omega
    · exact profilePrune a (d := d) (by omega) hA hc
    · have u := extract hc (a.mono d)
      rw [Bool.or_eq_true, decide_eq_true_eq] at u
      rcases u with u | u
      · have := a.floorH (d+1) (by omega); omega
      · have hd' : (d+1)+n+1 = c := by omega
        apply ih hd' _ (areaBound a hd')
        rw [prefixSum, ← Nat.add_assoc]
        exact u
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profileBound (a : Profile p H L l m E A b c t low) (hl : 6 ≤ l) (hm : 2 ≤ m)
    (hc : profileCheck l p (l+m) = true) :
    E+A ≤ p (l+m) - (pairs l - (l-4)) := by
  simp only [profileCheck, if_neg (show ¬ l+m < l+2 by omega),
    Nat.add_sub_cancel_left] at hc
  have u := extract hc a.ceiling
  simp only [if_pos a.sentinel, ← a.lower, ← a.cap, ← a.tail] at u
  have v := extract u a.size
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at v
  have hb := a.ceiling
  have hcap := a.cap
  have htail := a.tail
  have hsent := a.sentinel
  have hcpos : 1 ≤ c := by omega
  rcases v with (v | v) | v
  · have := a.floorH 0 hcpos; omega
  · have r := areaBound a (d := 0) (n := c-1) (by omega)
    have e : c * H 0 = (c-1)*H 0 + H 0 := by
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hcpos] using Nat.succ_mul (c-1) (H 0)
    rw [prefixSum] at r
    have := a.outside
    omega
  · split at v
    next he =>
      have h1 := a.ones 1 (by omega) (by omega)
      rw [← h1] at v
      exact treeSound a (d := 0) (n := 0) (by omega) v
    next he =>
      have w := extract v (a.mono 0)
      rw [Bool.or_eq_true, decide_eq_true_eq] at w
      rcases w with w | w
      · have := a.floorH (0+1) (by omega); omega
      · apply treeSound a (d := 1) (n := c-2) (by omega)
        simpa [prefixSum, cost] using w
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem stepBound {q : Nat → Nat} {G : Nat} (hl : 6 ≤ l) (hm : 2 ≤ m)
    (hn : nearCheck l p q (l+m) = true) (hc : profileCheck l p (l+m) = true)
    (branches : G ≤ q (l+m) ∨
      G ≤ pairs l + p (m-1) + l + m - 1 ∨
      (∃ u ≤ m, G ≤ pairs l + p u + 2*m - u) ∨
      (∃ H L E A b c t low, Profile p H L l m E A b c t low ∧
         G ≤ pairs l - (l-4) + (E+A))) : G ≤ p (l+m) := by
  simp only [nearCheck, if_neg (show ¬ l+m < l+2 by omega),
    Nat.add_sub_cancel_left, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨hq, hu⟩, hall⟩ := hn
  rcases branches with h | h | ⟨u, hum, h⟩ | ⟨H', L', E', A', b', c', t', low', r, h⟩
  · omega
  · omega
  · have e := extract hall hum
    rw [decide_eq_true_eq] at e; omega
  · have e := profileBound r hl hm hc
    omega

def Cases (l m : Nat) (p q : Nat → Nat) (G : Nat) : Prop :=
  G ≤ q (l+m) ∨
      G ≤ pairs l + p (m-1) + l + m - 1 ∨
      (∃ u ≤ m, G ≤ pairs l + p u + 2*m - u) ∨
      (∃ H L E A b c t low, Profile p H L l m E A b c t low ∧
         G ≤ pairs l - (l-4) + (E+A))

def Reduction (l : Nat) (p q : Nat → Nat) (F : Nat → Nat → Prop) : Prop :=
  (∀ M G, F M G → G ≤ pairs M) ∧
  (∀ m G, 2 ≤ m → l+m ≤ 45 → F (l+m) G →
     (∀ u e, u ≤ m → F u e → e ≤ p u) → Cases l m p q G)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem familyBound {F : Nat → Nat → Prop} {q : Nat → Nat}
    (hl : 6 ≤ l) (hn : allTo (nearCheck l p q) 45 = true)
    (hc : allTo (profileCheck l p) 45 = true) (hr : Reduction l p q F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p M := by
  induction M using Nat.strongRecOn generalizing G with
  | ind M ih =>
    by_cases hs : M < l+2
    · have h := extract hn hm
      simp only [nearCheck, if_pos hs, decide_eq_true_eq] at h
      exact Nat.le_trans (hr.1 M G hg) h
    · let x := M-l
      have he : M = l+x := by omega
      have hmx : l+x ≤ 45 := by omega
      have hx : 2 ≤ x := by omega
      rw [he] at hg ⊢
      apply stepBound hl hx (extract hn hmx) (extract hc hmx)
      exact hr.2 x G hx hmx hg fun u e hu hu' => ih u (by omega) e (by omega) hu'
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem family8 {F : Nat → Nat → Prop} (hr : Reduction 6 p8 p6 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p8 M :=
  familyBound (by decide) near8 profiles8_45 hr M G hm hg
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem family10 {F : Nat → Nat → Prop} (hr : Reduction 8 p10 p8 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p10 M :=
  familyBound (by decide) near10 profiles10_45 hr M G hm hg
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem family12 {F : Nat → Nat → Prop} (hr : Reduction 10 p12 p10 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p12 M :=
  familyBound (by decide) near12 profiles12_45 hr M G hm hg

end Erdos556.Levels
end

-- LevelsGraph
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edges (U : Finset V) := (∑ x ∈ U, d G U x) / 2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem hand (U : Finset V) : ∑ x ∈ U, d G U x = 2 * edges G U := by
  unfold edges
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have e := degrees_cut G (insert a U) {a} (by simp)
    have s : insert a U \ {a} = U := by ext x; simp; grind
    have z : d G {a} a = 0 := by simp [d,N]
    rw [s, sum_singleton, z] at e
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bound_edges (U : Finset V) : edges G U ≤ pairs #U := by
  have h : (∑ x ∈ U, d G U x) ≤ ∑ _ ∈ U, (#U - 1) := by
    refine sum_le_sum fun x hx => ?_
    rw [← card_erase_of_mem hx]
    apply card_le_card
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨hxy.ne.symm,hy⟩
  rw [hand,sum_const] at h; change 2 * edges G U ≤ #U * (#U - 1) at h
  unfold pairs
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem split_edges {U Q : Finset V} (hq : Q ⊆ U) :
    edges G U = edges G (U \ Q) + edges G Q + ∑ x ∈ Q, d G (U \ Q) x := by
  have he := degrees_cut G U Q hq
  rw [hand, hand, hand] at he
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem split_d {U Q : Finset V} (hq : Q ⊆ U) (x : V) :
    d G U x = d G Q x + d G (U \ Q) x := by
  have h : N G U x = N G Q x ∪ N G (U \ Q) x := by
    simp only [N,← filter_union,union_sdiff_of_subset hq]
  unfold d
  rw [h]; apply card_union_of_disjoint; exact disjoint_sdiff.mono (filter_subset ..) (filter_subset ..)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem cross_bound (A B : Finset V) :
    (∑ x ∈ A, d G B x) ≤ #B * #A := by
  have h : (∑ x ∈ A, d G B x) ≤ ∑ _ ∈ A, #B :=
    sum_le_sum fun _ _ => card_le_card (filter_subset ..)
  simpa [Nat.mul_comm] using h

def level (U : Finset V) (a : V → Nat) (i : Nat) := U.filter fun x => i < a x

def retained (G : SimpleGraph V) (a : V → Nat) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ 2 ≤ a x + a y
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Nat.add_comm]; exact h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance (a : V → Nat) : DecidableRel (retained G a).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ 2 ≤ a x + a y))

def charge (U : Finset V) (a : V → Nat) (i : Nat) :=
  ∑ x ∈ level U a i, d (retained G a) U x

variable {U : Finset V} {a : V → Nat} {p : Nat → Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem levelSub {i j : Nat} (h : i ≤ j) : level U a j ⊆ level U a i :=
  filter_subset_filter _ (Subset.refl _) |>.trans (by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_le_of_lt h (mem_filter.mp hx).2⟩)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem high_charge (ih : ∀ T ⊆ U, edges G T ≤ p #T) (i : Nat) (hi : 1 ≤ i) :
    edges G U ≤ charge G U a i + p (#U - #(level U a i)) := by
  let Q := level U a i
  have hq : Q ⊆ U := filter_subset ..
  have h := ih _ (sdiff_subset (s:=U) (t:=Q))
  rw [card_sdiff_of_subset hq] at h
  have e : charge G U a i = ∑ x ∈ Q, (d G Q x + d G (U \ Q) x) := by
    refine sum_congr rfl fun x hx => ?_
    rw [← split_d G hq x]
    have hx' : i < a x := (mem_filter.mp hx).2
    unfold d
    congr 1
    ext y
    simp only [N,mem_filter]; change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2, by omega⟩⟩
  rw [sum_add_distrib,hand] at e
  rw [split_edges G hq,e]
  change _ ≤ _ + p (#U - #Q)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem low_charge (ih : ∀ T ⊆ U, edges G T ≤ p #T) (a : V → Nat) :
    let z := #U - #(level U a 0)
    let h := #(level U a 1)
    let B := p z + z * (#U-z-h)
    edges G U ≤ charge G U a 0 + B ∧
    2 * edges G U ≤ charge G U a 0 + 2*B + z*h := by
  let P := level U a 0
  let R := level U a 1
  let Z := U \ P
  let S := P \ R
  have hp : P ⊆ U := filter_subset ..
  have hr : R ⊆ P := levelSub (by decide)
  have hs : #S = #P - #R := card_sdiff_of_subset hr
  have hz : #Z = #U - #P := card_sdiff_of_subset hp
  have hu : #U - (#U - #P) = #P := by have := card_le_card hp; omega
  have h := ih Z sdiff_subset
  have eq : edges G U = edges G Z + edges G P +
      ((∑ x ∈ R, d G Z x) + ∑ x ∈ S, d G Z x) := by
    rw [split_edges G hp,← sum_union disjoint_sdiff,union_sdiff_of_subset hr]
  have sum0 : charge G U a 0 =
      (∑ x ∈ P, (d G P x + if x ∈ R then d G Z x else 0)) := by
    refine sum_congr rfl fun x hx => ?_
    have hx' : 0 < a x := (mem_filter.mp hx).2
    by_cases hxR : x ∈ R
    · have hx'' : 1 < a x := (mem_filter.mp hxR).2
      rw [if_pos hxR]
      unfold Z
      rw [← split_d G hp x]
      unfold d
      congr 1
      ext y
      simp only [N,mem_filter]
      change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by omega⟩⟩
    · have hx'' : ¬ 1 < a x := fun h' => hxR (mem_filter.mpr ⟨hp hx,h'⟩)
      rw [if_neg hxR,Nat.add_zero]
      unfold d
      congr 1
      ext y
      simp only [N,mem_filter,P,level]
      change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
      grind
  have eqR : P.filter (· ∈ R) = R := by ext x; simp; exact fun h => hr h
  rw [sum_add_distrib,hand,← sum_filter,eqR] at sum0
  have cs := cross_bound G S Z
  have cr := cross_bound G R Z
  rw [hs] at cs
  change edges G U ≤ charge G U a 0 + (p (#U-#P) + (#U-#P)*(#U-(#U-#P)-#R)) ∧
    2 * edges G U ≤ charge G U a 0 + 2*(p (#U-#P) + (#U-#P)*(#U-(#U-#P)-#R)) + (#U-#P)*#R
  rw [hu,←hz]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem prefix_eq (f : Nat → Nat) (n : Nat) (hn : 1 ≤ n) :
    ∑ i ∈ range n, f i = f 0 + prefixSum f (n-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.succ_sub_one,Nat.succ_sub_one,prefixSum,add_assoc]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem level_measure (w : V → Nat) {n : Nat} (hn : 1 ≤ n)
    (ha : ∀ x ∈ U, a x ≤ n) :
    (∑ x ∈ U, a x * w x) =
      (∑ x ∈ level U a 0, w x) +
        prefixSum (fun i => ∑ x ∈ level U a i, w x) (n-1) := by
  rw [← prefix_eq (fun i => ∑ x ∈ level U a i, w x) n hn]
  simp only [level,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter]
  have e : (range n).filter (fun i => i < a x) = range (a x) := by
    ext i
    simp only [mem_filter,mem_range]
    have := ha x hx
    omega
  rw [e,sum_const,card_range]
  rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem level_area {n : Nat} (hn : 1 ≤ n) (ha : ∀ x ∈ U, a x ≤ n) :
    (∑ x ∈ U, a x) =
      #(level U a 0) + prefixSum (fun i => #(level U a i)) (n-1) := by
  simpa using (level_measure (fun _ => 1) hn ha)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem tail_area {c t : Nat} (hc : 1 ≤ c)
    (ones : ∀ i, c ≤ i → i < c+t → #(level U a i) = 1) :
    prefixSum (fun i => #(level U a i)) (c+t-1) =
      prefixSum (fun i => #(level U a i)) (c-1) + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show c+t.succ-1 = (c+t-1)+1 by omega,prefixSum,ih (by
        intro i h hi; exact ones i h (by omega)),ones _ (by omega) (by omega)]
    omega

def Budget (U : Finset V) (a : V → Nat) (l : Nat) : Prop :=
  (∑ x ∈ U, a x * (d (retained G a) U x + 1)) ≤ l * #U
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem realize {l : Nat} (hl : 6 ≤ l) (heven : l % 2 = 0)
    (cap : ∀ x ∈ U, a x ≤ l)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ l+1)
    (budget : Budget G U a l) (ih : ∀ T ⊆ U, edges G T ≤ p #T) :
    ∃ b c t low, Profile p (fun i => #(level U a i)) (charge G U a)
      l #U (edges G U) (∑ x ∈ U, a x) b c t low := by
  obtain ⟨b,hs,hb,hbig,hrest⟩ : ∃ b : Nat, (b = 1 ∨ l/2 < b) ∧ b ≤ l ∧
      (b ≠ 1 → ∃ x ∈ U, a x = b ∧ ∀ y ∈ U, y ≠ x → a y ≤ min (l/2) (l+1-b)) ∧
      (b = 1 → ∀ x ∈ U, a x ≤ l/2) := by
    by_cases ex : ∃ x ∈ U, l/2 < a x
    · obtain ⟨x,hx,h⟩ := ex
      refine ⟨a x,Or.inr h,cap _ hx,fun _ => ⟨x,hx,rfl,?_⟩,by omega⟩
      intro y hy ne
      have := pair y hy x hx ne
      apply le_min <;> omega
    · exact ⟨1,Or.inl rfl,by omega,by simp,fun _ x hx =>
        le_of_not_gt fun h => ex ⟨x,hx,h⟩⟩
  let c := min (l/2) (l+1-b)
  let t := b-c
  have hc : 1 ≤ c := by unfold c; omega
  have hn : 1 ≤ c+t := by omega
  have all : ∀ x ∈ U, a x ≤ c+t := by
    intro x hx
    by_cases he : b = 1
    · have := hrest he x hx; unfold c; omega
    · obtain ⟨y,_,hy,hh⟩ := hbig he
      by_cases heq : x = y
      · subst x; unfold t; omega
      · exact le_trans (hh x hx heq) (Nat.le_add_right ..)
  have tail : ∀ i, c ≤ i → i < c+t → #(level U a i) = 1 := by
    intro i hi hi'
    have he : b ≠ 1 := by unfold t at hi'; omega
    obtain ⟨x,hx,hxa,hother⟩ := hbig he
    have eq : level U a i = {x} := by
      ext y
      simp only [level,mem_filter,mem_singleton]
      constructor
      · intro h
        by_contra ne
        exact not_lt_of_ge (le_trans (hother y h.1 ne) hi) h.2
      · rintro rfl
        exact ⟨hx,by unfold t at hi';omega⟩
    rw [eq,card_singleton]
  have hlow := low_charge G ih a
  refine ⟨b,c,t,if b = 1 then 0 else 1,hs,hb,rfl,rfl,rfl,card_le_card (filter_subset ..),
    fun i => card_le_card (levelSub (Nat.le_succ i)),?_,tail,?_,ih U (Subset.refl _),
    hlow.1,hlow.2,fun i hi _ => high_charge G ih i hi,?_⟩
  · intro i hi
    split
    · omega
    next he =>
      obtain ⟨x,hx,hxa,_⟩ := hbig he
      have ib : i < b := lt_trans (lt_of_lt_of_le hi (min_le_left _ _)) (hs.resolve_left he)
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hxa.symm ▸ ib⟩⟩
  · rw [level_area hn all,tail_area hc tail,add_assoc]
  · unfold Budget at budget
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at budget
    rw [level_measure (d (retained G a) U) hn all] at budget
    unfold charge
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem meanSq (f : V → Nat) (S : Finset V) :
    (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ≤ #S * (∑ x ∈ S, f x * f x) := by
  have am (x y : Nat) : x*y+x*y ≤ x*x+y*y := by
    have z := mul_self_nonneg ((x : Int) - y)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (y : Int) x] at z
    simp only [← Int.natCast_mul] at z
    omega
  have h : (∑ x ∈ S, ∑ y ∈ S, (f x * f y + f x * f y)) ≤
      ∑ x ∈ S, ∑ y ∈ S, (f x * f x + f y * f y) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => am _ _
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at h
  simp only [← mul_sum,← sum_mul] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_local (hf : NoSix G U) (x : V) (hx : x ∈ U) :
    ∑ y ∈ N G U x, d G U y ≤ 2 * d G U x + 2*(#U-1) := by
  let A := N G U x
  let B := U \ insert x A
  obtain ⟨T,ht⟩ := p5_bound G A (five_free hx hf)
  have r : Around G U A B T x := ⟨hx,rfl,rfl,ht,hf⟩
  obtain ⟨_,nv,dj,un⟩ := r.part
  have sz := congrArg Finset.card un
  rw [card_union_of_disjoint dj,card_insert_of_notMem nv] at sz
  have hsub : #(H G A B) ≤ #B := card_le_card (filter_subset ..)
  have hex : #T + excess G A B ≤ #A := by
    have tsub := card_le_card ht.1
    by_cases e : #(H G A B) = 0
    · simp [excess,card_eq_zero.mp e,tsub]
    by_cases e' : #(H G A B) = 1
    · have := r.oneCap e'; omega
    by_cases ex : 0 < excess G A B
    · have := r.manyCap (by omega) ex; omega
    omega
  have cost := r.cost
  change (∑ y ∈ A, d G U y) ≤ 2 * #A + 2*(#U-1)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_quadratic (hf : NoSix G U) :
    4*edges G U*edges G U ≤ 4*#U*edges G U + 2*(#U-1)*#U*#U := by
  have h := sum_le_sum (six_local G hf)
  rw [sum_cross_weighted,sum_add_distrib,← mul_sum,hand,sum_const] at h
  have cs := meanSq (d G U) U
  rw [hand] at cs
  have e := le_trans cs (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_add, Nat.mul_mul_mul_comm] at e
  rw [show 2*2 = (4:Nat) by decide,smul_eq_mul,← Nat.mul_assoc 2 2,show 2*2 = (4:Nat) by decide] at e
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at e ⊢
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_bound (hf : NoSix G U) (hm : #U ≤ 45) : edges G U ≤ p6 #U := by
  apply baseBound _ _ hm (bound_edges G U)
  have e := six_quadratic G hf
  simp only [Nat.mul_assoc] at e ⊢
  omega

end Erdos556.Levels
end

-- NearComplete
section
namespace Erdos556.Levels
open Finset SimpleGraph Six

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {a : V → Nat} {p : Nat → Nat} {l : Nat}

structure Shape (G : SimpleGraph V) (U : Finset V) (a : V → Nat) : Prop where
  two : ∀ x ∈ level U a 1, ∀ y ∈ level U a 1, x ≠ y → a x = 2
  zero : ∀ x ∈ level U a 1, ∀ y ∈ U, G.Adj x y → a y = 0
  sep : ∀ x ∈ level U a 1, ∀ y ∈ level U a 1, x ≠ y →
    ∀ z ∈ U, G.Adj x z → G.Adj y z → False
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem one_heavy (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    (cho : Shape G U a) (cap : ∀ x ∈ U, a x ≤ l) (cnt : #(level U a 1) = 1) :
    edges G U + (∑ x ∈ U, a x) + 1 ≤ p (#U-1) + l + #U := by
  obtain ⟨x,hx⟩ := card_eq_one.mp cnt
  have hx' : x ∈ level U a 1 := by simp [hx]
  have xu : x ∈ U := (mem_filter.mp hx').1
  have B : ({x} : Finset V) ⊆ U := singleton_subset_iff.mpr xu
  have E := split_edges G B
  have E0 : edges G {x} = 0 := Nat.eq_zero_of_le_zero (by simpa [pairs] using bound_edges G {x})
  rw [E0,sum_singleton] at E
  have R := ih (U \ {x}) sdiff_subset
  rw [card_sdiff_of_subset B,card_singleton] at R
  have cost : ∑ y ∈ U \ {x}, (a y + if G.Adj x y then 1 else 0) ≤
      ∑ _ ∈ U \ {x}, 1 := by
    refine sum_le_sum fun y hy => ?_
    have yu := (mem_sdiff.mp hy).1
    split
    next e => rw [cho.zero x hx' y yu e]
    next _ =>
      have hle : ¬ 1 < a y := fun h =>
        (mem_sdiff.mp hy).2 (hx ▸ (mem_filter.mpr ⟨yu,h⟩ : y ∈ level U a 1))
      omega
  rw [sum_add_distrib,← sum_filter] at cost
  simp only [sum_const,smul_eq_mul,mul_one, card_sdiff_of_subset B,card_singleton] at cost
  have eq := sum_sdiff B (f:=a)
  rw [sum_singleton] at eq
  have := cap _ xu
  have : 0 < #U := card_pos.mpr ⟨_,xu⟩
  change (∑ y ∈ U \ {x}, a y) + d G (U \ {x}) x ≤ #U - 1 at cost
  omega

def isolated (U : Finset V) (a : V → Nat) :=
  (level U a 1).filter fun x => d G U x = 0
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem isolate_delete (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    {I : Finset V} (hi : I ⊆ U) (hz : ∀ x ∈ I, d G U x = 0) :
    edges G U ≤ p (#U-#I) := by
  have e : (∑ x ∈ I, d G U x) = 0 := sum_eq_zero hz
  have split : (∑ x ∈ I, d G U x) =
      ∑ x ∈ I, (d G I x + d G (U \ I) x) :=
    sum_congr rfl fun x _ => split_d G hi x
  rw [sum_add_distrib,hand] at split
  have h := ih _ (sdiff_subset (s:=U) (t:=I))
  rw [card_sdiff_of_subset hi] at h
  rw [split_edges G hi]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem distinct_zeros (cho : Shape G U a) :
    #(level U a 1) ≤ #(U \ level U a 0) + #(isolated G U a) := by
  let D := level U a 1
  let I := isolated G U a
  have hI : I ⊆ D := filter_subset ..
  have sub : (D \ I).biUnion (N G U) ⊆ U \ level U a 0 := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_biUnion.mp hz
    obtain ⟨zu,xz⟩ := mem_filter.mp hzx
    have h := cho.zero x (mem_sdiff.mp hx).1 z zu xz
    exact mem_sdiff.mpr ⟨zu,by simp [level,h]⟩
  have disj : (↑(D \ I) : Set V).PairwiseDisjoint (N G U) := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun z hz hz' =>
      cho.sep x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy z
        (mem_filter.mp hz).1 (mem_filter.mp hz).2 (mem_filter.mp hz').2
  have b := card_le_card sub
  rw [card_biUnion disj] at b
  have c : (∑ _ ∈ D \ I, 1) ≤ ∑ x ∈ D \ I, #(N G U x) := by
    refine sum_le_sum fun x hx => ?_
    have e : d G U x ≠ 0 := fun e =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩)
    exact Nat.one_le_iff_ne_zero.mpr e
  simp only [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset hI] at c
  change #D ≤ _ + #I
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem near_delete (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    (cho : Shape G U a) (cap : ∀ x ∈ U, a x ≤ l) :
    edges G U + (∑ x ∈ U, a x) + 1 ≤ p (#U-1) + l + #U ∨
    ∃ u ≤ #U, edges G U + (∑ x ∈ U, a x) + u ≤ p u + 2*#U := by
  by_cases cnt : #(level U a 1) = 1
  · exact Or.inl (one_heavy G ih cho cap cnt)
  have card : ∀ x ∈ U, a x ≤ 2 := by
    intro x hx
    by_contra h
    have h1 : x ∈ level U a 1 := mem_filter.mpr ⟨hx,by omega⟩
    have pos := card_pos.mpr ⟨x,h1⟩
    obtain ⟨y,hy,hne⟩ := exists_mem_ne (s := level U a 1) (by omega) x
    exact h (cho.two x h1 y hy hne.symm).le
  have A := level_area (by decide : 1 ≤ 2) card
  simp only [Nat.reduceSub,prefixSum,Nat.zero_add] at A
  have zeros := distinct_zeros G cho
  have h0 : level U a 0 ⊆ U := filter_subset ..
  rw [card_sdiff_of_subset h0] at zeros
  have := card_le_card h0
  have sub : isolated G U a ⊆ U :=
    Subset.trans (filter_subset ..) (filter_subset ..)
  have cardI := card_le_card sub
  have E := isolate_delete G ih sub (fun _ hx => (mem_filter.mp hx).2)
  exact Or.inr ⟨#U-#(isolated G U a),Nat.sub_le _ _,by omega⟩

end Erdos556.Levels
end

-- EvenFinite
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Occurs (S : Finset V) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f (next i))

def Family (n M E : Nat) : Prop :=
  ∃ S : Finset V, #S = M ∧ edges G S = E ∧ ¬ Occurs G S n

def Upper (n : Nat) (p : Nat → Nat) : Prop :=
  ∀ S : Finset V, #S ≤ 45 → ¬ Occurs G S n → edges G S ≤ p #S
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_upper : Upper G 6 p6 := by
  intro S hs h
  refine six_bound G ?_ hs
  intro a ha b hb c hc e he f hf g hg hn ab bc ce ef fg ga
  let L := [a,b,c,e,f,g]
  let q : Fin 6 → V := fun i => L.get ⟨i.val,by exact i.isLt⟩
  refine h ⟨q,?_,?_,?_⟩
  · intro x y eq
    exact Fin.ext (congrArg Fin.val (List.nodup_iff_injective_get.mp hn eq))
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact he
    · exact hf
    · exact hg
  · intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact ce
    · exact ef
    · exact fg
    · exact ga

def Geometry (l : Nat) : Prop :=
  ∀ S C : Finset V, #S ≤ 45 → C ⊆ S → #C = l → 2 ≤ #(S \ C) →
    Occurs G C l → ¬ Occurs G S (l+2) →
    let a := d G C
    let U := S \ C
    (pairs l - (l-4) < edges G C → Shape G U a) ∧
      (edges G C ≤ pairs l - (l-4) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ l+1) ∧ Budget G U a l)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem reduce_graph {l : Nat} {p q : Nat → Nat} (hl : 6 ≤ l)
    (even : l % 2 = 0) (prev : Upper G l q) (geo : Geometry G l) :
    Reduction l p q (Family G (l+2)) := by
  constructor
  · rintro _ _ ⟨S,rfl,rfl,_⟩
    exact bound_edges G S
  intro m E hm hm' hF ih
  obtain ⟨S,hS,rfl,hfree⟩ := hF
  have size := le_trans hS.le hm'
  by_cases hL : Occurs G S l
  · obtain ⟨f,inj,mem,adj⟩ := hL
    let C := univ.image f
    have sub : C ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem i
    have hC : #C = l := by simp [C,card_image_of_injective _ inj]
    have cycle : Occurs G C l := ⟨f,inj,fun i => mem_image_of_mem _ (mem_univ i),adj⟩
    let U := S \ C
    have hu : #U = m := by rw [show U = S \ C from rfl,card_sdiff_of_subset sub,hC,hS];omega
    have hu' : 2 ≤ #U := by omega
    have hgeo := geo S C size sub hC hu' cycle hfree
    let a := d G C
    have hc : ∀ x ∈ U, a x ≤ l := fun x _ =>
      (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans hC.le
    have hih : ∀ T ⊆ U, edges G T ≤ p #T := by
      intro T ht
      refine ih _ _ (le_trans (card_le_card ht) hu.le) ⟨T,rfl,rfl,?_⟩
      rintro ⟨v,vi,vm,va⟩
      exact hfree ⟨v,vi,fun i => (mem_sdiff.mp (ht (vm i))).1,va⟩
    have eq : edges G S = edges G U + edges G C + ∑ x ∈ U, a x := by
      have e := split_edges G sub
      have r : (∑ x ∈ C, d G U x) = ∑ x ∈ U, a x := by
        simpa only [a,d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
      rw [e,r]
    have ec := bound_edges G C
    rw [hC] at ec
    by_cases lo : edges G C ≤ pairs l - (l-4)
    · obtain ⟨pair,budget⟩ := hgeo.2 lo
      obtain ⟨b,c,t,low,profile⟩ := realize G hl even hc pair budget hih
      rw [hu] at profile
      exact Or.inr (Or.inr (Or.inr ⟨_,_,_,_,b,c,t,low,profile,by omega⟩))
    · unfold a at eq
      rcases near_delete G hih (hgeo.1 (by omega)) hc with h | ⟨u,um,h⟩
      · rw [hu] at h
        exact Or.inr (Or.inl (by omega))
      · rw [hu] at h um
        exact Or.inr (Or.inr (Or.inl ⟨u,um,by omega⟩))
  · exact Or.inl (by rw [← hS]; exact prev S size hL)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem upper8 (g6 : Geometry G 6) : Upper G 8 p8 := by
  intro S hs h
  exact family8 (reduce_graph G (by decide) (by decide) (six_upper G) g6)
    _ _ hs ⟨S,rfl,rfl,h⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem upper10 (g6 : Geometry G 6) (g8 : Geometry G 8) : Upper G 10 p10 := by
  intro S hs h
  exact family10 (reduce_graph G (by decide) (by decide) (upper8 G g6) g8)
    _ _ hs ⟨S,rfl,rfl,h⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem upper12 (g6 : Geometry G 6) (g8 : Geometry G 8) (g10 : Geometry G 10) :
    Upper G 12 p12 := by
  intro S hs h
  exact family12 (reduce_graph G (by decide) (by decide) (upper10 G g6 g8) g10)
    _ _ hs ⟨S,rfl,rfl,h⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ramsey_of_upper {n m : Nat} {p : Nat → Nat}
    (hm : m ≤ 45) (hp : 3*p m < m.choose 2)
    (upper : ∀ (c : Coloring m) (k : Color), Upper (c.colourGraph k) n p) : RamseyCycle n m := by
  intro c
  obtain ⟨k,hk⟩ := exists_colour_above c hp
  let g := c.colourGraph k
  by_contra no
  have f : ¬Occurs g univ n := by
    rintro ⟨v,inj,_,adj⟩
    exact no ⟨v,k,fun _ _ e => inj e,fun i => (adj i).2⟩
  have card : #(univ : Finset (Vertex m)) = m := by simp
  have h := upper c k univ (le_trans card.le hm) f
  have eq (v : Vertex m) : d g univ v = g.degree v := by
    simp [d,N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have hs := hand g univ
  simp only [eq,SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  change edges g univ ≤ _ at h
  change p m < g.edgeFinset.card at hk
  rw [card] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ten_of_geometry
    (geo : ∀ (c : Coloring 37) (k : Color), Geometry (c.colourGraph k) 6 ∧
       Geometry (c.colourGraph k) 8) : RamseyCycle 10 37 :=
  ramsey_of_upper (p:=p10) (by decide) (by decide) fun c k =>
    upper10 _ (geo c k).1 (geo c k).2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem twelve_of_geometry
    (geo : ∀ (c : Coloring 45) (k : Color), Geometry (c.colourGraph k) 6 ∧
       Geometry (c.colourGraph k) 8 ∧ Geometry (c.colourGraph k) 10) : RamseyCycle 12 45 :=
  ramsey_of_upper (p:=p12) (by decide) (by decide) fun c k =>
    upper12 _ (geo c k).1 (geo c k).2.1 (geo c k).2.2

end Erdos556.Levels
end

-- LevelsPair
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {S C : Finset V} {l : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem occurs_nat {w : Nat → V} (hin : ∀ i, i < l → w i ∈ S)
    (hinj : ∀ i j, i < l → j < l → w i = w j → i = j)
    (step : ∀ i, i+1 < l → G.Adj (w i) (w (i+1))) (close : G.Adj (w (l-1)) (w 0)) :
    Occurs G S l := by
  refine ⟨fun i => w i,fun i j e => Fin.ext (hinj i j i.isLt j.isLt e),
    fun i => hin i i.isLt,?_⟩
  intro i
  change G.Adj (w i.val) (w (next i).val)
  have h := i.isLt
  by_cases e : i.val+1 < l
  · rw [next_val_of_lt e]; exact step i e
  · rw [next_val_of_last (by omega),show i.val = l-1 by omega]
    exact close
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem splice {x y : V} {v : Nat → V} {i j : Nat}
    (sub : C ⊆ S) (xc : x ∈ S \ C) (yc : y ∈ S \ C) (xy : x ≠ y)
    (inside : ∀ t, t < l → v t ∈ C)
    (inj : ∀ r s, r < l → s < l → v r = v s → r = s)
    (step : ∀ t, t < l → G.Adj (v t) (v (t+1))) (per : v l = v 0)
    (ij : i < j) (jl : j < l)
    (xi : G.Adj x (v i)) (xj : G.Adj x (v j))
    (yi : G.Adj y (v (i+1))) (yj : G.Adj y (v (j+1))) :
    Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp xc
  obtain ⟨ys,yn⟩ := mem_sdiff.mp yc
  let k := fun t : Nat => if t ≤ i then t else if t ≤ j+1 then i+j+2-t else t-2
  let w := fun t => if t = i+1 then x else if t = j+2 then y else v (k t)
  have lt (t : Nat) (ht : t < l+2) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : k t < l := by
    unfold k; split_ifs <;> omega
  have ev (t : Nat) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : w t = v (k t) := by
    simp [w,t1,t2]
  have ex (t : Nat) (ht : t < l+2) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : w t ∈ C := by
    rw [ev t t1 t2]
    exact inside _ (lt t ht t1 t2)
  have wx : w (i+1) = x := by simp [w]
  have wy : w (j+2) = y := by simp [w,show j+2 ≠ i+1 by omega]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t ht
    by_cases e : t = i+1
    · rw [e,wx]; exact xs
    by_cases e' : t = j+2
    · rw [e',wy]; exact ys
    exact sub (ex t ht e e')
  · intro r s hr hs h
    have wx' (t : Nat) (ht : t < l+2) (e : w t = x) : t = i+1 := by
      by_contra n
      by_cases n' : t = j+2
      · rw [n',wy] at e; exact xy e.symm
      exact xn (e ▸ ex t ht n n')
    have wy' (t : Nat) (ht : t < l+2) (e : w t = y) : t = j+2 := by
      by_contra n
      by_cases n' : t = i+1
      · rw [n',wx] at e; exact xy e
      exact yn (e ▸ ex t ht n' n)
    by_cases a : r = i+1
    · rw [a,wx] at h; exact a.trans (wx' s hs h.symm).symm
    by_cases b : r = j+2
    · rw [b,wy] at h; exact b.trans (wy' s hs h.symm).symm
    have c : s ≠ i+1 := by intro e; rw [e,wx] at h; exact a (wx' r hr h)
    have d' : s ≠ j+2 := by intro e; rw [e,wy] at h; exact b (wy' r hr h)
    rw [ev _ a b,ev _ c d'] at h
    have hh := inj _ _ (lt r hr a b) (lt s hs c d') h
    unfold k at hh; split_ifs at hh <;> omega
  · intro t ht
    by_cases t0 : t = i
    · rw [t0,wx,ev _ (by omega) (by omega),show k i = i by simp [k]]
      exact xi.symm
    by_cases t1 : t = i+1
    · rw [t1,wx,ev _ (by omega) (by omega),show k (i+1+1) = j by unfold k; split_ifs <;> omega]
      exact xj
    by_cases t2 : t = j+1
    · rw [t2,wy,ev _ (by omega) (by omega),show k (j+1) = i+1 by unfold k; split_ifs <;> omega]
      exact yi.symm
    by_cases t3 : t = j+2
    · rw [t3,wy,ev _ (by omega) (by omega),show k (j+2+1) = j+1 by unfold k; split_ifs <;> omega]
      exact yj
    have h : k t < l := lt t (by omega) t1 t3
    have h' : k (t+1) < l := lt _ ht (by omega) (by omega)
    have adj : k t+1 = k (t+1) ∨ k (t+1)+1 = k t := by
      unfold k; split_ifs <;> omega
    rw [ev _ t1 t3,ev _ (by omega) (by omega)]
    rcases adj with e | e
    · rw [← e]; exact step _ h
    · rw [← e]; exact (step _ h').symm
  · rw [ev 0 (by omega) (by omega),show k 0 = 0 by simp [k]]
    by_cases eq : j+1 = l
    · rw [eq,per] at yj
      rw [show l+2-1 = j+2 by omega,wy]
      exact yj
    · rw [ev _ (by omega) (by omega),show k (l+2-1) = l-1 by unfold k; split_ifs <;> omega]
      have hh := step (l-1) (by omega)
      rw [show l-1+1=l by omega,per] at hh
      exact hh
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem occurs_iff_induce (hl : 2 ≤ l) :
    Occurs G C l ↔ cycleGraph l ⊑ G.induce (C : Set V) := by
  constructor
  · rintro ⟨f,inj,mem,adj⟩
    let v := fun i => (⟨f i,mem i⟩ : ↥(C : Set V))
    refine ⟨⟨⟨v,?_⟩,fun {_ _} e => inj (congrArg Subtype.val e)⟩⟩
    intro i j hij
    rcases (cycleGraph_adj_iff_next hl i j).mp hij with rfl|rfl
    · exact (adj j).symm
    · exact adj i
  · rintro ⟨f⟩
    refine ⟨fun i => (f i).val,fun _ _ e => f.injective (Subtype.ext e),
      fun i => (f i).property,fun i => ?_⟩
    exact f.toHom.map_adj ((cycleGraph_adj_iff_next hl i (next i)).mpr (Or.inr rfl))

variable [DecidableRel G.Adj]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pair_cap (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (x : V) (hx : x ∈ S \ C) (y : V) (hy : y ∈ S \ C) (xy : x ≠ y) :
    d G C x + d G C y ≤ l+1 := by
  obtain ⟨f,fi,fm,adj⟩ := cycle
  have ni : Function.Injective (@next l) := by
    intro i j eq
    have e := congrArg Fin.val eq
    have i' := i.isLt
    have j' := j.isLt
    apply Fin.ext
    by_cases a : i.val+1 < l
    · rw [next_val_of_lt a] at e
      by_cases b : j.val+1 < l
      · rw [next_val_of_lt b] at e; omega
      · rw [next_val_of_last (by omega)] at e; omega
    · rw [next_val_of_last (by omega)] at e
      by_cases b : j.val+1 < l
      · rw [next_val_of_lt b] at e; omega
      · omega
  have cnt (g : Fin l → V) (ginj : Function.Injective g) (gm : ∀ i, g i ∈ C) (v : V) :
      d G C v = #(univ.filter fun i => G.Adj v (g i)) := by
    have subg : univ.image g ⊆ C := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact gm i
    have eq : C = univ.image g := (eq_of_subset_of_card_le subg (by
      rw [card_image_of_injective _ ginj,card_univ,Fintype.card_fin,hC])).symm
    unfold d N
    rw [eq,filter_image,card_image_of_injective _ ginj]
  let A := univ.filter fun i => G.Adj x (f i)
  let B := univ.filter fun i => G.Adj y (f (next i))
  have pos : 0 < l := by omega
  let v := fun t : Nat => f ⟨t%l,Nat.mod_lt _ pos⟩
  have no (i : Fin l) (hi : i ∈ A ∩ B) (j : Fin l) (hj : j ∈ A ∩ B) (ij : i < j) :
      False := by
    have e (u : Fin l) : v u.val = f u := by simp [v,Nat.mod_eq_of_lt u.isLt]
    have act (u : Fin l) (h : u ∈ A ∩ B) :
        G.Adj x (v u.val) ∧ G.Adj y (v (u.val+1)) := by
      obtain ⟨hu,hv⟩ := mem_inter.mp h
      rw [e]
      exact ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩
    refine avoid (splice G (i:=i.val) (j:=j.val) (v:=v) sub hx hy xy
      (fun _ _ => fm _) ?_ ?_ (by simp [v]) ij j.isLt
      (act i hi).1 (act j hj).1 (act i hi).2 (act j hj).2)
    · intro r s hr hs he
      have he' := congrArg Fin.val (fi he)
      change r%l = s%l at he'
      simpa only [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] using he'
    · intro t ht
      rw [show v t = f ⟨t,ht⟩ from e ⟨t,ht⟩]
      exact adj ⟨t,ht⟩
  have one : #(A ∩ B) ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (no i hi j hj h)
    · exact h
    · exact False.elim (no j hj i hi h)
  have h := card_union_add_card_inter A B
  have b := card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at b
  rw [cnt f fi fm x,cnt (f ∘ next) (fi.comp ni) (fun _ => fm _) y]
  change #A + #B ≤ l + 1
  omega

end Erdos556.Levels
end

-- Nine
section
namespace Erdos556.Nine
private theorem smallSide (a d : Nat) (pos : 4*(a+d) < a*d)
    : 17 ≤ a+d ∧ 5 ≤ a ∧ 5 ≤ d := by
  by_contra! h
  have low : a+d ≤ 16 ∨ a ≤ 4 ∨ d ≤ 4 := by omega
  rcases low with e|e|e
  · have sq : 4*(a*d) ≤ (a+d)*(a+d) := by
      rcases Nat.le_total a d with t|t
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w a]
        omega
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w d]
        omega
    have bd := Nat.mul_le_mul_left (a+d) e
    omega
  · have bd := Nat.mul_le_mul_right d e
    omega
  · have bd := Nat.mul_le_mul_left a e
    omega
open Core Repair
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
variable {x y a d : Vertex 33}
def outside (B : Mask 33) : Mask 33 := fun i => !B i
theorem outside_count (B : Mask 33) : size B + size (outside B) = 33 := by
  have ap : Apart B (outside B) := by intro i h; simp [outside,h]
  have e : join B (outside B) = whole 33 := by
    funext i
    cases h : B i <;> simp [join,whole,outside,h]
  rw [← size_join ap,e]
  unfold whole size
  rw [List.countP_true,List.length_finRange]
structure Setup (c : Coloring 33) (g : Color) (B L R : Mask 33) : Prop where
  dense : 176 ≤ e c g (whole 33)
  target : 44 ≤ phi c g 4 (whole 33)
  opt : Optimal c g 4 (Bip c g) B
  ap : Apart L R
  union : join L R = B
  fl : Free c g (verts L)
  fr : Free c g (verts R)
  el : e c g B = cut c g L R
  split : size B = size L + size R
  bound : e c g B ≤ size L * size R
  strict : 0 < size B → 4 * size B < e c g B
  degree : ∀ i ∈ verts B, 5 ≤ contacts c i g (verts (dropOne B i))
  range : size B = 0 ∨ (17 ≤ size B ∧ 5 ≤ size L ∧ 5 ≤ size R)
theorem setup (c : Coloring 33) : ∃ g B L R, Setup c g B L R := by
  obtain ⟨g,B,de,t,opt,pos⟩ := Core.nine c
  obtain ⟨L,R,ap,u,fl,fr,el,s,bd⟩ := shores opt.ok
  refine ⟨g,B,L,R,de,t,opt,ap,u,fl,fr,el,s,bd,pos,
    fun _ hi => insidePrice opt (mem_verts.mp hi),?_⟩
  by_cases empty : size B = 0
  · exact .inl empty
  · have pr := pos (by omega)
    rw [s] at pr ⊢
    exact .inr (smallSide _ _ (lt_of_lt_of_le pr bd))
end Erdos556.Nine
end

-- OddBlock
section
namespace Erdos556.OddBlock
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S H A B X : Finset V} {k : Nat} {z w : V}
def OddIn (S : Finset V) := ∃ l : Nat, 3 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l
def Piece (H S : Finset V) (z : V) :=
  S ⊆ H ∧ z ∈ S ∧ ∀ x ∈ S, x ≠ z → ∀ y ∈ H, G.Adj x y → y ∈ S
def NoCut (S : Finset V) :=
  ∀ z ∈ S, ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B →
    A ∪ B = S.erase z → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b
end Erdos556.OddBlock
end

-- OddLong
section
namespace Erdos556.OddLong
open Finset SimpleGraph Six Levels OddBlock
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S Y T : Finset V} {k n : Nat}
section Colouring
omit [DecidableRel G.Adj]
variable {f g : V → Nat} {x y : V} {L : List V}
def cutGraph (f : V → Nat) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ f x % 2 ≠ f y % 2
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.2 rfl⟩
omit [DecidableEq V] in
theorem chainMod (a : L.head? = some x) (b : L.getLast? = some y)
    (p : L.IsChain (cutGraph G f).Adj) : (f x + L.length)%2 = (f y + 1)%2 := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp a
  induction l generalizing x with
  | nil =>
    have h : x=y := Option.some.inj b
    rw [h];rfl
  | cons z l ih =>
    obtain ⟨⟨_,ne⟩,rest⟩ := List.isChain_cons_cons.mp p
    have h := ih (x:=z) rfl (by rwa [List.getLast?_cons_cons] at b) rest
    rw [List.length_cons];omega
end Colouring
end Erdos556.OddLong
end

-- OddBip
section
namespace Erdos556.OddBip
open Finset SimpleGraph Levels OddBlock OddLong
variable {V : Type} (G : SimpleGraph V) {S : Finset V} {x y z : V} {f : V → Nat}
def Flip (S : Finset V) (x : V) (f : V → Nat) (z : V) :=
  ∃ (L : List V) (w : V), L.head? = some z ∧ L.getLast? = some w ∧
    L.Nodup ∧ L.IsChain G.Adj ∧ (∀ u ∈ L, u ∈ S) ∧ G.Adj x w ∧ f w%2 = 1
theorem spread (hz : Flip G S x f z) (ys : y ∈ S) (zy : G.Adj z y) : Flip G S x f y := by
  obtain ⟨L,w,hd,tl,nd,ch,mem,xw,fw⟩ := hz
  by_cases ym : y ∈ L
  · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp ym
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at tl
    exact ⟨y :: b,w,rfl,tl,nd.of_append_right,ch.right_of_append,
      fun u hu => mem _ (List.mem_append_right a hu),xw,fw⟩
  refine ⟨y::L,w,rfl,?_,List.nodup_cons.mpr ⟨ym,nd⟩,?_,?_,xw,fw⟩
  · obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp hd
    rwa [List.getLast?_cons_cons]
  · obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp hd
    exact List.IsChain.cons_cons zy.symm ch
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|h
    · exact ys
    · exact mem _ h
theorem close {P : List V} (nd : P.Nodup) (chain : P.IsChain G.Adj)
    (mem : ∀ u ∈ P, u ∈ S) (head : P.head? = some x) (last : P.getLast? = some y)
    (xy : G.Adj x y) : Occurs G S P.length := by
  have nz : P ≠ [] := by intro e;simp [e] at head
  let w := fun i : Nat => P[i]?.getD x
  have atP (i : Nat) (hi : i < P.length) : w i = P[i] := by
    simp [w,List.getElem?_eq_getElem hi]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi;rw [atP _ hi];exact mem _ (List.getElem_mem _)
  · intro i j hi hj e;rw [atP _ hi,atP _ hj] at e;exact nd.getElem_inj_iff.mp e
  · intro i hi;rw [atP _ (by omega),atP _ hi];exact chain.getElem i hi
  · have pos : 0 < P.length := List.length_pos_of_ne_nil nz
    rw [List.head?_eq_some_head nz,List.head_eq_getElem] at head
    rw [List.getLast?_eq_getLast_of_ne_nil nz,List.getLast_eq_getElem] at last
    rw [atP _ (by omega),atP _ pos,Option.some.inj head,Option.some.inj last]
    exact xy.symm
theorem agree [DecidableEq V] (h : ¬OddIn G (insert x S)) (nx : x ∉ S)
    (proper : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u%2 ≠ f v%2)
    (ys : y ∈ S) (xy : G.Adj x y) : Flip G S x f y ↔ f y%2=1 := by
  constructor
  · rintro ⟨L,w,hd,tl,nd,ch,mem,xw,fw⟩
    have p : L.IsChain (cutGraph G f).Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have e := ch.getElem i hi
      exact ⟨e,proper _ (mem _ (List.getElem_mem _)) _ (mem _ (List.getElem_mem _)) e⟩
    have alt := chainMod G hd tl p
    by_contra bad
    have nz : L ≠ [] := by intro e;simp [e] at hd
    have pos := List.length_pos_of_ne_nil nz
    have nd' := List.nodup_cons.mpr (show x ∉ L ∧ L.Nodup from ⟨fun hx => nx (mem _ hx),nd⟩)
    have ch' : (x :: L).IsChain G.Adj := by
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hd
      exact List.IsChain.cons_cons xy ch
    have tl' : (x :: L).getLast? = some w := by
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hd
      rwa [List.getLast?_cons_cons]
    have mem' : ∀ u ∈ x :: L, u ∈ insert x S := by
      intro u hu
      exact mem_insert.mpr ((List.mem_cons.mp hu).imp_right (mem _))
    have cyc := close G nd' ch' mem' rfl tl' xw
    rw [List.length_cons] at cyc
    exact h ⟨_,by omega,by omega,cyc⟩
  · intro fy
    exact ⟨[y],y,rfl,rfl,by simp,by simp,by simp [ys],xy,fy⟩
theorem colour (h : ¬OddIn G S) :
    ∃ f : V → Nat, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u%2 ≠ f v%2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert x S nx ih =>
    have sub : ¬OddIn G S := by
      rintro ⟨l,hl,par,v,vi,vs,va⟩
      exact h ⟨l,hl,par,v,vi,fun i => mem_insert_of_mem (vs i),va⟩
    obtain ⟨f,p⟩ := ih sub
    let g := fun y => if y=x then 1 else if Flip G S x f y then f y+1 else f y
    have old (y) (hy : y ∈ S) :
        g y = if Flip G S x f y then f y+1 else f y := by
      simp [g,show y ≠ x from fun e => nx (e ▸ hy)]
    have new (y) (hy : y ∈ S) (xy : G.Adj x y) : g x%2 ≠ g y%2 := by
      rw [show g x=1 by simp [g],old _ hy,agree G h nx p hy xy]
      split <;> omega
    refine ⟨g,?_⟩
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl|us
    · exact new v ((mem_insert.mp hv).resolve_left e.ne.symm) e
    rcases mem_insert.mp hv with rfl|vs
    · exact (new u us e.symm).symm
    have iff : Flip G S x f u ↔ Flip G S x f v :=
      ⟨fun m => spread G m vs e,fun m => spread G m us e.symm⟩
    have ne := p u us v vs e
    rw [old u us,old v vs,iff]
    split <;> omega
theorem bipOfNoOdd (h : ¬OddIn G S) :
    ∃ side : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → side x ≠ side y := by
  obtain ⟨f,hf⟩ := colour G h
  refine ⟨fun z => decide (f z%2=1),?_⟩
  intro x hx y hy xy e
  have ne := hf x hx y hy xy
  simp only [decide_eq_decide] at e
  omega
end Erdos556.OddBip
end

-- Alignment
section
namespace Erdos556.Nine.Detour
open Core
abbrev Group := Finset (Vertex 33)
def restrict (S : Group) : Mask 33 := fun i => decide (i ∈ S)
theorem vertsRestrict (S : Group) : (verts (restrict S)).toFinset = S := by
  ext i; simp [restrict]
theorem sizeRestrict (S : Group) : size (restrict S) = S.card := by
  rw [←verts_length,←List.toFinset_card_of_nodup (distinctVerts _),vertsRestrict]
end Erdos556.Nine.Detour
namespace Erdos556.Nine.Blocks
open Core Repair Detour
variable {c : Coloring 33} {g : Color} {S T : Group} {x : Vertex 33}
theorem joined (S T : Group) : join (restrict S) (restrict T) = restrict (S ∪ T) := by
  funext i
  by_cases a : i ∈ S <;> simp [join,restrict,a]
theorem apart (sep : Disjoint S T) : Apart (restrict S) (restrict T) := fun _ h =>
  decide_eq_false (Finset.disjoint_left.mp sep (of_decide_eq_true h))
theorem oneMask (x : Vertex 33) : restrict {x} = one x := by
  funext i
  simp [restrict,one]
theorem insertEdges (c : Coloring 33) (g : Color) (out : x ∉ S) :
    e c g (restrict (insert x S)) = e c g (restrict S) + Six.d (c.colourGraph g) S x := by
  have zero : e c g (one x) = 0 := by
    apply freeEdges
    rw [verts_one]
    intro i m j n ne
    exact False.elim (ne ((List.mem_singleton.mp m).trans (List.mem_singleton.mp n).symm))
  have eq : S ∪ {x} = insert x S := by ext z; simp
  have un := joined S {x}
  rw [oneMask,eq] at un
  have nx : restrict S x = false := decide_eq_false out
  rw [←un,e_join _ _ (addOne nx),zero,Nat.add_zero,cutOne _ _ nx]
  congr 1
  rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
    ((distinctVerts _).filter _),List.toFinset_filter,vertsRestrict]
  unfold Six.d Six.N
  congr 1
  ext j
  simp only [Finset.mem_filter,decide_eq_true_eq]
  exact ⟨fun m => ⟨m.1,fun t => out (t.symm ▸ m.1),m.2⟩,fun m => ⟨m.1,m.2.2⟩⟩
end Erdos556.Nine.Blocks
namespace Erdos556.Nine
open Finset SimpleGraph Levels
private theorem alignment (c : Coloring 33) (g : Color) (S : Finset (Vertex 33)) :
    Core.e c g (Detour.restrict S) = edges (c.colourGraph g) S := by
  induction S using Finset.induction_on with
  | empty =>
    have e : Core.e c g (Detour.restrict ∅)=0 := by
      apply Core.freeEdges
      intro i hi
      have m := Core.mem_verts.mp hi
      simp [Detour.restrict] at m
    simp [e,edges]
  | @insert x S hx ih =>
    let G := c.colourGraph g
    have t := split_edges G (show {x} ⊆ insert x S by simp)
    have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
    have rem : insert x S \ {x}=S := by ext i;simp;grind
    rw [rem,one,sum_singleton,Nat.add_zero] at t
    rw [Blocks.insertEdges _ _ hx,ih]
    exact t.symm
private theorem emptyCap {c : Coloring 33} {g : Color} {B L R : Core.Mask 33}
    (s : Setup c g B L R) (empty : Core.size B=0)
    (T : Finset (Vertex 33)) (no : ¬OddBlock.OddIn (c.colourGraph g) T) :
    edges (c.colourGraph g) T ≤ 4*#T := by
  obtain ⟨side,proper⟩ := OddBip.bipOfNoOdd _ no
  have good : Core.Bip c g (Detour.restrict T) := by
    refine ⟨side,?_⟩
    intro i j ne mi mj e
    exact proper i (of_decide_eq_true mi) j (of_decide_eq_true mj) ⟨ne,e⟩
  have h := s.opt.best _ good
  have b := s.bound
  have a := s.split
  rw [show Core.size L=0 by omega,Nat.zero_mul] at b
  unfold Core.phi at h
  rw [empty,Detour.sizeRestrict,alignment] at h
  omega
theorem choose9 (bound : CycleLaws.H2) (c : Coloring 33) (avoid : ¬HasMonoCycle c 9) :
    ∃ g B L R, Setup c g B L R ∧ Core.size B ≠ 0 := by
  obtain ⟨g,B,L,R,s⟩ := setup c
  refine ⟨g,B,L,R,s,?_⟩
  intro empty
  have miss : ¬Occurs (c.colourGraph g) univ 9 := by
    rintro ⟨v,inj,_,adj⟩
    exact avoid ⟨v,g,fun _ _ e => inj e,fun i => (adj i).2⟩
  have limit : edges (c.colourGraph g) univ ≤ 175 :=
    bound 4 33 (by decide) (by decide) rfl (c.colourGraph g) miss
      (fun T _ => emptyCap s empty T)
  rw [←alignment,show Detour.restrict univ=Core.whole 33 by
    funext i;simp [Detour.restrict,Core.whole]] at limit
  exact Nat.not_le_of_lt (show 175 < _ from s.dense) limit
end Erdos556.Nine
end

theorem result : CycleSubgoals.H3 := by
  intro bound c sy avoid
  obtain ⟨g,B,L,R,s,h⟩ := Erdos556.Nine.choose9 bound ⟨c,sy⟩ avoid
  exact ⟨g,B,⟨s.dense,s.target,s.opt.ok,s.opt.best,s.opt.least,s.strict⟩,h⟩
end CyclePart3

theorem OMA.solution : OMA.R_oeis_a389335_R2.H3 :=
  CycleSubgoals.main CyclePart1.result CyclePart1.resultLarge CyclePart3.result
