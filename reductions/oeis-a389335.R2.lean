import OMAStatements.S_oeis_a389335

/- H1 处理偶数阶，H2 处理五阶和七阶。H4 提供缺色顶点集的结构、边数界和十一阶起的奇数阶结论。
   H3 利用前两项估计处理九阶。 -/
namespace OMA.R_oeis_a389335_R2

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 2 = 0 →
  ∀ c : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin n → Fin (4 * n - 3)) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k

def H2 : Prop :=
  (∀ c : Fin 17 → Fin 17 → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin 5 → Fin 17) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 5, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k) ∧
  (∀ c : Fin 25 → Fin 25 → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin 7 → Fin 25) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 7, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k)

def H3 : Prop :=
  (∀ m k : ℕ, 4 ≤ k → ∀ c : Fin m → Fin m → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin (2*k+1) → Fin m) (r : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val+1)%(2*k+1), Nat.mod_lt _ (by omega)⟩) = r) →
    ∀ g : Fin 3, ∀ S : List (Fin m), S.Nodup → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ g) →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 →
    ∃ (r b : Fin 3) (u : Fin m) (A B : List (Fin m)),
      r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i j = r) ∧ (∀ i ∈ B, ∀ j ∈ B, i ≠ j → c i j = r) ∧
      ∀ i ∈ A, ∀ j ∈ B, c i j = b) →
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
  ∀ c : Fin 33 → Fin 33 → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin 9 → Fin 33) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 9, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k

def H4 : Prop :=
  (∀ m k : ℕ, 4 ≤ k → ∀ c : Fin m → Fin m → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin (2*k+1) → Fin m) (r : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val+1)%(2*k+1), Nat.mod_lt _ (by omega)⟩) = r) →
    ∀ g : Fin 3, ∀ S : List (Fin m), S.Nodup → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ g) →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 →
    ∃ (r b : Fin 3) (u : Fin m) (A B : List (Fin m)),
      r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i j = r) ∧ (∀ i ∈ B, ∀ j ∈ B, i ≠ j → c i j = r) ∧
      ∀ i ∈ A, ∀ j ∈ B, c i j = b) ∧
  (∀ k m : ℕ, 4 ≤ k → k ≤ 9 → m = 8*k+1 →
    ∀ G : SimpleGraph (Fin m), ∀ [DecidableRel G.Adj],
    let e := fun S : Finset (Fin m) => (∑ i ∈ S, (S.filter (G.Adj i)).card) / 2
    let cyc := fun (S : Finset (Fin m)) (n : ℕ) => ∃ f : Fin n → Fin m, Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    ¬cyc Finset.univ (2*k+1) →
    (∀ B : Finset (Fin m), (5 ≤ k ∧ k ≤ 7 → B.card ≤ 8*k-7) →
      (¬∃ n, 3 ≤ n ∧ n%2=1 ∧ cyc B n) → e B ≤ k*B.card) →
    e Finset.univ ≤ k*m + (if k=4 then 43 else if k=5 then 64 else
      if k=6 then 87 else if k=7 then 106 else if k=8 then 156 else 179)) ∧
  (∀ n : ℕ, 11 ≤ n → n % 2 = 1 →
  ∀ c : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin n → Fin (4 * n - 3)) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a389335.main := by
  intro ev small nine other n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  apply Nat.sInf_le
  intro c
  have force : ∀ d : Fin (4 * (m + 3) - 3) → Fin (4 * (m + 3) - 3) → Fin 3,
      (∀ x y, d x y = d y x) →
      ∃ (f : Fin (m + 3) → Fin (4 * (m + 3) - 3)) (k : Fin 3), Function.Injective f ∧
        ∀ i, d (f i) (f ⟨(i.val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩) = k := by
    by_cases hp : (m + 3) % 2 = 0
    · exact ev _ hn hp
    by_cases hl : 11 ≤ m + 3
    · exact other.2.2 _ hl (by omega)
    rcases show m = 2 ∨ m = 4 ∨ m = 6 by omega with rfl | rfl | rfl
    · exact small.1
    · exact small.2
    · exact nine other.1 other.2.1
  obtain ⟨f, k, hf, he⟩ := force (fun x y => c s(x,y))
    (fun x y => congrArg c (Sym2.eq_swap ..))
  have step (i : Fin (m + 3)) : c s(f i, f (i + 1)) = k := by
    have inc : i + 1 = (⟨(i.val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one]
    rw [inc]
    exact he i
  -- 把标准圈沿单射映入完全图。单射保持简单性，边的两个方向由 Sym2 识别。
  let F : cycleGraph (m + 3) →g (⊤ : SimpleGraph (Fin (4 * (m + 3) - 3))) :=
    ⟨f, fun {_ _} h => (top_adj _ _).mpr (hf.ne h.ne)⟩
  refine ⟨k, F 0, (cycleGraph.cycle m).map F, ?_, ?_, ?_⟩
  · exact (Walk.isCycle_map_iff_of_injective (f := F) hf).mpr cycleGraph.isCycle_cycle
  · rw [Walk.length_map, cycleGraph.length_cycle]
  · intro e h
    rw [Walk.edges_map] at h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    induction a using Sym2.inductionOn with
    | hf i j =>
      have hij := (cycleGraph.cycle m).adj_of_mem_edges ha
      change c s(f i, f j) = k
      rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add'] at hij
      rcases hij with rfl | rfl
      · rw [Sym2.eq_swap]
        exact step _
      · exact step _

end OMA.R_oeis_a389335_R2
