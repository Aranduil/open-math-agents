import OMAStatements.S_mo_107726_c2

open OMA.S_mo_107726_c2
open Finset

private theorem memM {α : Type} [DecidableEq α] [PartialOrder α] (U : Finset α) (x : α) :
    x ∈ meetIrred U ↔ x ∈ U ∧ (∃ y ∈ U, x < y) ∧
    ∀ y ∈ U, ∀ z ∈ U, x < y → x < z → ∃ w ∈ U, x < w ∧ w ≤ y ∧ w ≤ z := by
  classical
  simp only [meetIrred, mem_filter]

private theorem memJ {α : Type} [DecidableEq α] [SemilatticeSup α] [OrderBot α]
    (U : Finset α) (x : α) :
    x ∈ joinIrred U ↔ x ∈ U ∧ x ≠ ⊥ ∧ ∀ y ∈ U, ∀ z ∈ U, y ⊔ z = x → y = x ∨ z = x := by
  simp only [joinIrred, mem_filter]

private theorem meet_bound (α : Type) [Lattice α] [Fintype α] [DecidableEq α]
    (T : Finset α) (closed : ∀ y ∈ T, ∀ z ∈ T, y ⊔ z ∈ T) :
    (meetIrred T).card ≤ (meetIrred (univ : Finset α)).card := by
  classical
  have lift (x : α) (hx : x ∈ meetIrred T) :
      ∃ m ∈ meetIrred (univ : Finset α), x ≤ m ∧ ∀ t ∈ T, t ≤ m → t ≤ x := by
    rcases (memM T x).mp hx with ⟨hxt, hex, hdir⟩
    obtain ⟨y, hy, hymin⟩ := (T.filter (x < ·)).exists_minimal (by
      obtain ⟨z, hz, hzx⟩ := hex
      exact ⟨z, mem_filter.mpr ⟨hz, hzx⟩⟩)
    obtain ⟨hyt, hxy⟩ := mem_filter.mp hy
    have hy_le (z : α) (hz : z ∈ T) (hxz : x < z) : y ≤ z := by
      obtain ⟨w, hwt, hxw, hwy, hwz⟩ := hdir y hyt z hz hxy hxz
      exact (hymin (mem_filter.mpr ⟨hwt, hxw⟩) hwy).trans hwz
    obtain ⟨m, hm, hmmax⟩ := ((univ : Finset α).filter fun t => x ≤ t ∧ ¬ y ≤ t).exists_maximal
      ⟨x, mem_filter.mpr ⟨mem_univ _, le_rfl, not_le_of_gt hxy⟩⟩
    obtain ⟨_, hxm, hym⟩ := mem_filter.mp hm
    have above (z : α) (hmz : m < z) : y ≤ z := by
      by_contra hn
      exact (not_le_of_gt hmz) (hmmax (mem_filter.mpr ⟨mem_univ _, hxm.trans hmz.le, hn⟩) hmz.le)
    refine ⟨m, (memM _ _).mpr ⟨mem_univ _, ?_, ?_⟩, hxm, ?_⟩
    · exact ⟨m ⊔ y, mem_univ _, lt_of_le_of_ne le_sup_left (fun e => hym (e ▸ le_sup_right))⟩
    · intro a ha b hb hma hmb
      exact ⟨a ⊓ b, mem_univ _, lt_of_le_of_ne (le_inf hma.le hmb.le)
        (fun e => hym (e ▸ le_inf (above a hma) (above b hmb))), inf_le_left, inf_le_right⟩
    · intro t ht htm
      by_contra htx
      have hlt : x < x ⊔ t := lt_of_le_of_ne le_sup_left (fun e => htx (e ▸ le_sup_right))
      exact hym ((hy_le _ (closed x hxt t ht) hlt).trans (sup_le hxm htm))
  choose f hf hxf hg using lift
  let g (x : α) := if h : x ∈ meetIrred T then f x h else x
  have ge (x : α) (hx : x ∈ meetIrred T) : g x = f x hx := dif_pos hx
  refine card_le_card_of_injOn g ?_ ?_
  · intro x hx
    change x ∈ meetIrred T at hx
    change g x ∈ meetIrred _
    rw [ge x hx]
    exact hf x hx
  · intro x hx y hy e
    change x ∈ meetIrred T at hx
    change y ∈ meetIrred T at hy
    rw [ge x hx, ge y hy] at e
    exact le_antisymm
      (hg y hy x ((memM T x).mp hx).1 (e ▸ hxf x hx))
      (hg x hx y ((memM T y).mp hy).1 (e.symm ▸ hxf y hy))

private theorem boolean_count (n : ℕ) :
    (joinIrred (univ : Finset (Finset (Fin n)))).card = n := by
  have eq : joinIrred (univ : Finset (Finset (Fin n))) =
      univ.image (fun a : Fin n => ({a} : Finset (Fin n))) := by
    ext x
    simp only [joinIrred, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hn, h⟩
      obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hn
      rcases h {a} (by simp) (x.erase a) (by simp) (by
        change {a} ∪ x.erase a = x
        rw [singleton_union, insert_erase ha]) with e | e
      · exact ⟨a, e⟩
      · exact False.elim ((notMem_erase a x) (by rwa [e]))
    · rintro ⟨a, rfl⟩
      refine ⟨by simp, ?_⟩
      intro y _ z _ e
      change y ∪ z = {a} at e
      have h : a ∈ y ∪ z := e.symm ▸ mem_singleton_self a
      rcases mem_union.mp h with hy | hz
      · exact Or.inl (Subset.antisymm (e ▸ subset_union_left) (singleton_subset_iff.mpr hy))
      · exact Or.inr (Subset.antisymm (e ▸ subset_union_right) (singleton_subset_iff.mpr hz))
  rw [eq, card_image_of_injective _ (fun a b h => singleton_inj.mp h)]
  simp

private theorem boolean_bound (n : ℕ) (hn : 3 ≤ n) :
    ∃ T : Finset (Finset (Fin n)),
      ∅ ∈ T ∧ (∀ y ∈ T, ∀ z ∈ T, y ∪ z ∈ T) ∧
      n * (joinIrred T).card ≥ n * n.choose (n / 2) + n.choose ((n + 1) / 2 - 1) := by
  classical
  let k := (n + 1) / 2
  have hk : 2 ≤ k := by dsimp [k]; omega
  let s (x : Finset (Fin n)) : ℕ := (∑ a ∈ x, a.val) % n
  let A := (univ : Finset (Fin n)).powersetCard (k - 1)
  let size (r : ℕ) := (A.filter (fun x => s x = r)).card
  obtain ⟨r, hr, hmax⟩ := (range n).exists_max_image size ⟨0, mem_range.mpr (by omega)⟩
  have hcount : A.card ≤ n * size r := by
    calc
      A.card = ∑ j ∈ range n, size j :=
        card_eq_sum_card_fiberwise (fun x hx => mem_range.mpr (Nat.mod_lt _ (by omega)))
      _ ≤ ∑ _j ∈ range n, size r := sum_le_sum (fun j hj => hmax j hj)
      _ = n * size r := by simp
  let B := A.filter (fun x => s x = r)
  have hb (x : Finset (Fin n)) : x ∈ B ↔ x.card = k - 1 ∧ s x = r := by
    simp [B, A, mem_powersetCard]
  have distinct (x y z : Finset (Fin n)) (hz : z.card = k)
      (hx : x ∈ B) (hy : y ∈ B) (hxz : x ⊆ z) (hyz : y ⊆ z) : x = y := by
    have cx := (hb x).mp hx
    have cy := (hb y).mp hy
    obtain ⟨a, ha, hax⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hxz, fun e => by rw [e] at cx; omega⟩)
    obtain ⟨b, hbz, hby⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hyz, fun e => by rw [e] at cy; omega⟩)
    have ex : insert a x = z := eq_of_subset_of_card_le (insert_subset ha hxz) (by rw [card_insert_of_notMem hax]; omega)
    have ey : insert b y = z := eq_of_subset_of_card_le (insert_subset hbz hyz) (by rw [card_insert_of_notMem hby]; omega)
    have em : (a.val + ∑ i ∈ x, i.val) % n = (b.val + ∑ i ∈ y, i.val) % n := by
      rw [← sum_insert hax, ← sum_insert hby, ex, ey]
    rw [Nat.add_mod a.val, Nat.add_mod b.val,
      show (∑ i ∈ x, i.val) % n = r from cx.2,
      show (∑ i ∈ y, i.val) % n = r from cy.2,
      Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at em
    have ev : a.val = b.val := by
      have hmod : a.val ≡ b.val [MOD n] := Nat.ModEq.add_right_cancel' r em
      simpa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hmod
    have eab : a = b := Fin.ext ev
    rw [← erase_insert hax, ex, ← erase_insert hby, ey, eab]
  let T := (univ : Finset (Finset (Fin n))).filter fun x => x = ∅ ∨ x ∈ B ∨ k ≤ x.card
  have ht (x : Finset (Fin n)) : x ∈ T ↔ x = ∅ ∨ x ∈ B ∨ k ≤ x.card := by simp [T]
  have hc : ∀ y ∈ T, ∀ z ∈ T, y ∪ z ∈ T := by
    intro y hy z hz
    rcases (ht y).mp hy with rfl | hyb | hyk
    · simpa using hz
    · rcases (ht z).mp hz with rfl | hzb | hzk
      · simpa using hy
      · by_cases e : y = z
        · simpa [e] using hz
        refine (ht _).mpr (Or.inr (Or.inr ?_))
        have hh := card_le_card (subset_union_left : y ⊆ y ∪ z)
        have hyc := ((hb y).mp hyb).1
        have hzc := ((hb z).mp hzb).1
        by_contra! hl
        have he : y ∪ z = y := (eq_of_subset_of_card_le subset_union_left (by omega)).symm
        exact e (eq_of_subset_of_card_le (he ▸ subset_union_right) (by omega)).symm
      · exact (ht _).mpr (Or.inr (Or.inr (hzk.trans (card_le_card subset_union_right))))
    · exact (ht _).mpr (Or.inr (Or.inr (hyk.trans (card_le_card subset_union_left))))
  let D := (univ : Finset (Fin n)).powersetCard k
  have sub : B ∪ D ⊆ joinIrred T := by
    intro x hx
    have hs : x ∈ B ∨ x.card = k := by simpa [D, mem_powersetCard] using hx
    have hxc : k - 1 ≤ x.card ∧ x.card ≤ k := by
      rcases hs with h | h
      · have := ((hb x).mp h).1
        omega
      · omega
    refine (memJ T x).mpr ⟨(ht _).mpr (Or.inr (hs.imp_right (fun h => h.ge))), ?_, ?_⟩
    · intro e
      change x = ∅ at e
      simp [e] at hxc
      omega
    · intro y hy z hz e
      change y ∪ z = x at e
      have hyx : y ⊆ x := e ▸ subset_union_left
      have hzx : z ⊆ x := e ▸ subset_union_right
      rcases (ht y).mp hy with rfl | hyb | hyk
      · exact Or.inr (by simpa using e)
      · rcases (ht z).mp hz with rfl | hzb | hzk
        · exact Or.inl (by simpa using e)
        · by_cases h : x.card = k
          · have eyz := distinct y z x h hyb hzb hyx hzx
            exact Or.inr (by simpa [eyz] using e)
          · have := ((hb y).mp hyb).1
            exact Or.inl (eq_of_subset_of_card_le hyx (by omega))
        · exact Or.inr (eq_of_subset_of_card_le hzx (by omega))
      · exact Or.inl (eq_of_subset_of_card_le hyx (by omega))
  have hd : Disjoint B D := disjoint_left.mpr fun x hB hD => by
    have := ((hb x).mp hB).1
    have : x.card = k := (mem_powersetCard.mp hD).2
    omega
  have hcard := card_le_card sub
  rw [card_union_of_disjoint hd] at hcard
  have hdcard : D.card = n.choose (n / 2) := by
    simp only [D, card_powersetCard, card_univ, Fintype.card_fin]
    by_cases he : k = n / 2
    · rw [he]
    · have h : k = n - n / 2 := by dsimp [k] at *; omega
      rw [h, Nat.choose_symm (by omega : n / 2 ≤ n)]
  refine ⟨T, (ht _).mpr (Or.inl rfl), hc, ?_⟩
  have hB : A.card ≤ n * B.card := hcount
  have hs := Nat.mul_le_mul_left n hcard
  rw [Nat.mul_add, hdcard] at hs
  have hA : A.card = n.choose ((n + 1) / 2 - 1) := by simp [A, k]
  exact (Nat.add_le_add_left (hA ▸ hB) _).trans (by simpa [Nat.add_comm] using hs)

theorem OMA.solution : type_of% @OMA.S_mo_107726_c2.main := by
  refine ⟨meet_bound, boolean_count, boolean_bound, ?_⟩
  decide
