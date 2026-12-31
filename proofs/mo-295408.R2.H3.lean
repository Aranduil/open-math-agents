import OMAReductions.R_mo_295408_R2

-- Credit: @Aranduil
/-! Encode ordinary labels by ranks zero and two, and the distinguished singleton by one.
Sorting by the sum of ranks in each block produces exactly the tableaux weakly decreasing
in both directions with the prescribed entries. Transposing them swaps the two block shapes,
and doing so twice is the identity. -/
namespace OMA.MarkedBlocks

open Finset OMA.S_mo_295408

private def srt (k : ℕ) (L : Multiset ℕ) (i : Fin k) : ℕ := (L.sort (· ≥ ·)).getD i 0

private theorem srt_list {k : ℕ} (L : Multiset ℕ) (h : L.card = k) :
    List.ofFn (srt k L) = L.sort (· ≥ ·) :=
  List.ext_getElem (by simp [h]) fun _ _ hi =>
    (List.getElem_ofFn _).trans (List.getD_eq_getElem _ _ hi)

private def bag {α β : Type} [Fintype α] (f : α → β) : Multiset β := univ.val.map f

private theorem single {α : Type} (s : Finset α) (f : α → ℕ) : s.val.map f = ∑ a ∈ s, {f a} := by
  rw [← Multiset.sum_map_singleton (s.val.map f), Multiset.map_map]; rfl

private theorem srt_bag {k : ℕ} {l : Fin k → ℕ} (hl : Antitone l) : srt k (bag l) = l := by
  apply List.ofFn_injective
  rw [srt_list _ (by simp [bag]), bag, Fin.univ_val_map, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (by simpa using hl.sortedGE_ofFn.pairwise)

private def cell (c j : ℕ) : ℕ := min 2 (c - 2*j)

private def color (u v w r : ℕ) : ℕ := if r = 2 then u else if r = 1 then w else v

private def rank (u w x : ℕ) : ℕ := if x = u then 2 else if x = w then 1 else 0

private def score (u w : ℕ) (s : Multiset ℕ) : ℕ := (s.map (rank u w)).sum

private theorem rank_color {u v w r : ℕ} (hr : r ≤ 2)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : rank u w (color u v w r) = r := by
  unfold rank color; split_ifs <;> omega

private theorem partition_data {k b : ℕ} {xs : List ℕ} {P : Multiset (Multiset ℕ)}
    (hp : P ∈ equalPartitions xs k b) :
    P.card = k ∧ (∀ s ∈ P, s.card = b ∧ s ≤ xs) ∧ P.sum = xs := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
  have total : ∑ j, partAt xs f j = (xs : Multiset ℕ) := by
    simp only [partAt, single, Finset.sum_fiberwise]
    rw [← single, Fin.univ_val_map, List.ofFn_get]
  refine ⟨by simp, fun s hs => ?_, total⟩
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hs
  exact ⟨(Finset.mem_filter.mp hf).2 j,
    total ▸ Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)⟩

private theorem realize {k b : ℕ} (xs : List ℕ) (A : Fin k × Fin b → ℕ)
    (colors : ∑ i, bag (fun j => A (i,j)) = (xs : Multiset ℕ)) :
    bag (fun i => bag (fun j => A (i,j))) ∈ equalPartitions xs k b := by
  classical
  have source : bag xs.get = bag A := by
    rw [bag, Fin.univ_val_map, List.ofFn_get, ← colors]
    simp only [bag, single, Fintype.sum_prod_type]
  have same (u : ℕ) : Fintype.card {z // xs.get z = u} = Fintype.card {z // A z = u} := by
    have := congrArg (Multiset.count u) source
    simp only [bag, Multiset.count_map] at this
    simp only [Fintype.card_subtype, @eq_comm _ _ u]
    exact this
  let e := Equiv.ofFiberEquiv fun u => Fintype.equivOfCardEq (same u)
  have roweq (i : Fin k) : partAt xs (fun z => (e z).1) i = bag (fun j => A (i,j)) := by
    have compat : xs.get = fun z => A (e z) := funext fun z => (Equiv.ofFiberEquiv_map _ z).symm
    simp only [partAt, bag, single, compat, Finset.sum_filter]
    rw [e.sum_comp fun p => if p.1 = i then ({A p} : Multiset ℕ) else 0, Fintype.sum_prod_type_right]
    simp
  rw [← funext roweq]
  exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun j => by simp [roweq, bag]⟩, rfl⟩

private theorem recovers_row {u v w b : ℕ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {xs : List ℕ} (hc : ∀ a ∈ xs, a = u ∨ a = v ∨ a = w) (hw : xs.count w = 1)
    {s : Multiset ℕ} (hs : s.card = b) (hle : s ≤ xs) :
    bag (fun j : Fin b ↦ color u v w (cell (score u w s) j)) = s := by
  have e : s = (List.replicate (s.count u) u ++ List.replicate (s.count w) w ++
      List.replicate (s.count v) v : List ℕ) := by
    refine Multiset.ext' fun x => ?_
    have : x ∈ s → x = u ∨ x = v ∨ x = w := fun h => hc x (Multiset.mem_of_le hle h)
    rw [← Multiset.count_pos] at this
    simp [List.count_replicate]; split_ifs <;> subst_vars <;> omega
  have mark : s.count w ≤ 1 := by simpa [hw] using Multiset.count_le_of_le w hle
  obtain ⟨a, m, n, rfl⟩ : ∃ a m n, s = (List.replicate a u ++ List.replicate m w ++
      List.replicate n v : List ℕ) := ⟨_, _, _, e⟩
  simp [List.count_replicate, huw, hvw] at mark hs
  subst hs
  simp only [bag, score, Fin.univ_val_map]
  congr 1
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp [rank, cell, color, List.getElem_append, huv.symm, huw.symm, hvw]
  split_ifs <;> omega

private def flipP (k b u v w : ℕ) (P : Multiset (Multiset ℕ)) :=
  bag fun j : Fin b => bag fun i : Fin k => color u v w (cell (srt k (P.map (score u w)) i) j)

private theorem swap_rows {k b u v w : ℕ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {xs : List ℕ} (hc : ∀ a ∈ xs, a = u ∨ a = v ∨ a = w) (hw : xs.count w = 1)
    {P : Multiset (Multiset ℕ)} (hp : P ∈ equalPartitions xs k b) :
    flipP k b u v w P ∈ equalPartitions xs b k ∧ flipP b k u v w (flipP k b u v w P) = P := by
  have data := partition_data hp
  have len : (P.map (score u w)).card = k := by simpa using data.1
  set l := srt k (P.map (score u w)) with hl
  have rows : bag (fun i => bag fun j : Fin b => color u v w (cell (l i) j)) = P := by
    refine (Multiset.map_map (fun q => bag fun j : Fin b => color u v w (cell q j)) l _).symm.trans ?_
    rw [show univ.val.map l = P.map (score u w) by
      rw [Fin.univ_val_map, hl, srt_list _ len, Multiset.sort_eq], Multiset.map_map]
    exact (Multiset.map_congr rfl fun s hs => recovers_row huv huw hvw hc hw (data.2.1 s hs).1
      (data.2.1 s hs).2).trans (Multiset.map_id' _)
  have mem : flipP k b u v w P ∈ equalPartitions xs b k := by
    refine realize xs (fun z => color u v w (cell (l z.2) z.1)) ?_
    rw [← data.2.2, ← rows]
    simp only [bag, single]
    exact Finset.sum_comm
  refine ⟨mem, ?_⟩
  have anti : Antitone l := by
    rw [← List.sortedGE_ofFn_iff, hl, srt_list _ len]
    exact (Multiset.pairwise_sort _ _).sortedGE
  have rowa (n c : ℕ) : Antitone (fun j : Fin n => cell c j) := fun _ _ h =>
    min_le_min_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 h) _)
  have cola (j : Fin b) : Antitone (fun i => cell (l i) j) := fun _ _ h =>
    min_le_min_left _ (Nat.sub_le_sub_right (anti h) _)
  have sc (j : Fin b) : score u w (bag fun i => color u v w (cell (l i) j)) = ∑ i, cell (l i) j := by
    simp only [score, bag, Multiset.map_map, Function.comp_def, cell,
      rank_color (min_le_left _ _) huv huw hvw]
    rfl
  have sums : Antitone (fun j : Fin b => ∑ i, cell (l i) j) := fun _ _ h =>
    sum_le_sum fun i _ => rowa _ _ h
  have key : (flipP k b u v w P).map (score u w) = bag fun j : Fin b => ∑ i, cell (l i) j :=
    (Multiset.map_map (score u w) _ univ.val).trans (Multiset.map_congr rfl fun j _ => sc j)
  have row (j : Fin b) (i : Fin k) : cell (∑ i, cell (l i) j) i = cell (l i) j := by
    have s_mem : (bag fun i => color u v w (cell (l i) j)) ∈ flipP k b u v w P :=
      Multiset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have d := (partition_data mem).2.1 _ s_mem
    have := congrArg (Multiset.map (rank u w)) (recovers_row huv huw hvw hc hw d.1 d.2)
    simp only [sc] at this
    simp only [bag, Multiset.map_map, Function.comp_def, cell,
      rank_color (min_le_left _ _) huv huw hvw] at this
    exact congrFun ((srt_bag (rowa _ _)).symm.trans ((congrArg (srt k) this).trans
      (srt_bag (cola j)))) i
  rw [flipP, key, srt_bag sums]
  simp only [row]
  exact rows

theorem marked_equality (k b u v w : ℕ) (xs : List ℕ)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hc : ∀ a ∈ xs, a = u ∨ a = v ∨ a = w) (hw : xs.count w = 1) :
    countPartitions xs k b = countPartitions xs b k := by
  have key (k b P) (hp : P ∈ equalPartitions xs k b) := swap_rows huv huw hvw hc hw hp
  exact Finset.card_nbij' (flipP k b u v w) (flipP b k u v w) (fun P h => (key k b P h).1)
    (fun P h => (key b k P h).1) (fun P h => (key k b P h).2) (fun P h => (key b k P h).2)

end OMA.MarkedBlocks

theorem OMA.solution : OMA.R_mo_295408_R2.H3 := OMA.MarkedBlocks.marked_equality
