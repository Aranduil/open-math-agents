import OMAReductions.R_oeis_a389335_R2

/- 选取非空的最优二部诱导子图。H1 排除小于 27 个顶点的情形，H2 排除其余大小。 -/
namespace OMA.R_oeis_a389335_R2_H3_R1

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

end OMA.R_oeis_a389335_R2_H3_R1
