import OMAReductions.R_Erdos617_erdos_617_R5_H3_R1_H3_R1
import Mathlib

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace Bounty
section
namespace Erdos617.RowExtraction
open Finset
variable {V : Type*} [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]
omit [DecidableEq V] in
private theorem sum_internal_degrees (row : Finset V) :
    ∑ x ∈ row, (row.filter (H.Adj x)).card =
        2 * (H.induce (row : Set V)).edgeFinset.card := by
  classical
  have degree (x : row) :
      (H.induce (row : Set V)).degree x = (row.filter (H.Adj x)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun (y : row) _ => (y : V))
    · intro y hy
      exact Finset.mem_filter.mpr
        ⟨y.property, (SimpleGraph.mem_neighborFinset (H.induce (row : Set V)) x y).mp hy⟩
    · intro y _ z _ h
      exact Subtype.ext h
    · intro y hy
      obtain ⟨inside, adj⟩ := Finset.mem_filter.mp hy
      exact ⟨⟨y, inside⟩,
        (SimpleGraph.mem_neighborFinset (H.induce (row : Set V)) x ⟨y, inside⟩).mpr adj, rfl⟩
  rw [← (H.induce (row : Set V)).sum_degrees_eq_twice_card_edges]
  simp_rw [degree]
  exact (Finset.sum_coe_sort row _).symm
theorem forward_edges_of_max_degree (remaining : Finset V) (pivot : V)
    (hmax : ∀ x ∈ remaining,
      (remaining.filter (H.Adj x)).card ≤ (remaining.filter (H.Adj pivot)).card) :
    let later := remaining.filter (H.Adj pivot)
    let row := remaining \ later
    (∀ x ∈ row, (row.filter (H.Adj x)).card ≤ (later.filter (Hᶜ.Adj x)).card) ∧
    2 * (H.induce (row : Set V)).edgeFinset.card ≤
      ∑ x ∈ row, (later.filter (Hᶜ.Adj x)).card := by
  classical
  let later := remaining.filter (H.Adj pivot)
  let row := remaining \ later
  have partition : row ∪ later = remaining :=
    Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  have disjoint : Disjoint row later := Finset.sdiff_disjoint
  have outgoing (x : V) (hx : x ∈ row) :
      (row.filter (H.Adj x)).card ≤ (later.filter (Hᶜ.Adj x)).card := by
    obtain ⟨hxS, hxL⟩ := Finset.mem_sdiff.mp hx
    have split : (row.filter (H.Adj x)).card + (later.filter (H.Adj x)).card =
        (remaining.filter (H.Adj x)).card := by
      rw [← Finset.card_union_of_disjoint (disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)), ← Finset.filter_union, partition]
    have cross : (later.filter (fun y => ¬ H.Adj x y)) = later.filter (Hᶜ.Adj x) := by
      ext y
      simp only [Finset.mem_filter, SimpleGraph.compl_adj]
      constructor
      · rintro ⟨hy, hxy⟩
        exact ⟨hy, fun e => hxL (e ▸ hy), hxy⟩
      · rintro ⟨hy, _, hxy⟩
        exact ⟨hy, hxy⟩
    have available := Finset.card_filter_add_card_filter_not (s := later) (H.Adj x)
    rw [cross] at available
    have cap := hmax x hxS
    change (remaining.filter (H.Adj x)).card ≤ later.card at cap
    omega
  refine ⟨outgoing, ?_⟩
  change 2 * (H.induce (row : Set V)).edgeFinset.card ≤ _
  rw [← sum_internal_degrees H row]
  exact Finset.sum_le_sum outgoing
end Erdos617.RowExtraction
namespace Erdos617.RowExtraction
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} (H : SimpleGraph V)
def fiber (A : Finset V) (row : V → ℕ) (i : ℕ) := A.filter fun x ↦ row x = i
def laterRows (A : Finset V) (row : V → ℕ) (i : ℕ) := A.filter fun x ↦ i < row x
structure RowStep (P L : Finset V) : Prop where
  pivot : P.Nonempty → ∃ x ∈ P, (P ∪ L).filter (H.Adj x) = L ∧
    ∀ y ∈ P ∪ L, ((P ∪ L).filter (H.Adj y)).card ≤ L.card
  at_vertex : ∀ x ∈ P, (P.filter (H.Adj x)).card ≤ (L.filter (Hᶜ.Adj x)).card
  forward : 2*(H.induce (P:Set V)).edgeFinset.card ≤ ∑ x ∈ P, (L.filter (Hᶜ.Adj x)).card
private theorem empty_step : RowStep H ∅ ∅ where
  pivot := by simp
  at_vertex := by simp
  forward := by
    simp
    ext v w
    exact ((Finset.notMem_empty _) v.property).elim
theorem exists_ordered_rows (k : ℕ) (A : Finset V)
    (cap : ∀ S ⊆ A, H.IsClique (S:Set V) → S.card ≤ k) :
    ∃ row : V → ℕ, (∀ v ∈ A, row v < k) ∧
      ∀ i < k, RowStep H (fiber A row i) (laterRows A row i) := by
  induction k generalizing A with
  | zero =>
    have hempty : A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have h := cap {v} (singleton_subset_iff.mpr hv) (by simp)
      simp at h
    subst A
    exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | succ k ih =>
    by_cases ne : A.Nonempty
    · obtain ⟨p,hp,hm⟩ := A.exists_max_image (fun x ↦ (A.filter (H.Adj x)).card) ne
      let L := A.filter (H.Adj p)
      let P := A \ L
      have hL : L ⊆ A := filter_subset ..
      have hpL : p ∉ L := by simp [L]
      have union : P ∪ L = A := sdiff_union_of_subset hL
      have nextCap (S : Finset V) (hs : S ⊆ L) (cl : H.IsClique (S:Set V)) : S.card ≤ k := by
        have fresh : p ∉ S := fun h ↦ hpL (hs h)
        have hcl : H.IsClique ((insert p S:Finset V):Set V) := by
          rw [coe_insert]
          exact cl.insert (fun x hx _ ↦ (mem_filter.mp (hs hx)).2)
        have bound := cap (insert p S) (insert_subset hp (hs.trans hL)) hcl
        simpa [card_insert_of_notMem fresh] using bound
      obtain ⟨tail, labels, steps⟩ := ih L nextCap
      let row := fun v ↦ if v ∈ L then tail v+1 else 0
      have zeroPart : fiber A row 0 = P := by
        ext v
        by_cases h : v ∈ L <;> simp [fiber,row,P,h]
      have zeroLater : laterRows A row 0 = L := by
        ext v
        by_cases h : v ∈ L
        · simp [laterRows,row,h,hL h]
        · simp [laterRows,row,h]
      have succPart (i : ℕ) : fiber A row (i+1) = fiber L tail i := by
        ext v
        by_cases h : v ∈ L
        · simp [fiber,row,h,hL h]
        · simp [fiber,row,h]
      have succLater (i : ℕ) : laterRows A row (i+1) = laterRows L tail i := by
        ext v
        by_cases h : v ∈ L
        · simp [laterRows,row,h,hL h]
        · simp [laterRows,row,h]
      refine ⟨row, ?_, ?_⟩
      · intro v _
        by_cases h : v ∈ L
        · simpa [row,h] using labels v h
        · simp [row,h]
      · intro i hi
        cases i with
        | zero =>
          rw [zeroPart,zeroLater]
          have fw := forward_edges_of_max_degree H A p hm
          refine ⟨fun _ ↦ ⟨p, mem_sdiff.mpr ⟨hp,hpL⟩, ?_, ?_⟩, fw.1, fw.2⟩
          · rw [union]
          · rw [union]; exact hm
        | succ i =>
          rw [succPart, succLater]
          exact steps i (by omega)
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _ ↦ 0, by simp, fun i _ ↦ by simpa [fiber,laterRows] using empty_step H⟩
end
end Erdos617.RowExtraction
namespace Erdos617.PackingLists
open Finset
open scoped Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [DecidableEq I]
def cross (G : SimpleGraph V) (row : V → I) : SimpleGraph V where
  Adj x y := row x ≠ row y ∧ G.Adj x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, G.adj_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
end
end Erdos617.PackingLists
namespace Erdos617.ColoredLists
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {r : ℕ}
def Witness (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) : Prop :=
  ∃ (S : Finset V) (j : Fin r), S.card = r+1 ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ h : x ≠ y,
    color ⟨s(x,y), fun d ↦ h (Sym2.mk_isDiag_iff.mp d)⟩ ≠ j
def targetGraph (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) (j : Fin r) : SimpleGraph V where
  Adj x y := ∃ h : x ≠ y, color ⟨s(x,y), fun d ↦ h (Sym2.mk_isDiag_iff.mp d)⟩ = j
  symm := ⟨by
    rintro x y ⟨h,hc⟩
    exact ⟨h.symm,(congrArg color (Subtype.ext Sym2.eq_swap)).trans hc⟩⟩
  loopless := ⟨fun _ ⟨h,_⟩ ↦ h rfl⟩
theorem caps_of_no_witness (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) (j : Fin r)
    (hr : 2 ≤ r) (no : ¬Witness color) :
    (∀ S : Finset V, (targetGraph color j).IsIndepSet (S:Set V) → S.card ≤ r) ∧
    (∀ S : Finset V, (targetGraph color j).IsClique (S:Set V) → S.card ≤ r) := by
  classical
  have cap (S : Finset V) (k : Fin r) (avoid : ∀ x ∈ S, ∀ y ∈ S, ∀ h : x ≠ y,
      color ⟨s(x,y), fun d ↦ h (Sym2.mk_isDiag_iff.mp d)⟩ ≠ k) : S.card ≤ r := by
    by_contra h
    obtain ⟨T,sub,card⟩ := S.exists_subset_card_eq (show r+1 ≤ S.card by omega)
    exact no ⟨T,k,card,fun x hx y hy hne ↦ avoid x (sub hx) y (sub hy) hne⟩
  obtain ⟨k,hk⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin r) (by simp; omega) j
  constructor
  · intro S hS
    exact cap S j fun _ hx _ hy hne he ↦ hS hx hy hne ⟨hne,he⟩
  · intro S hS
    apply cap S k
    intro x hx y hy hne he
    obtain ⟨_,hj⟩ := hS hx hy hne
    exact hk (he.symm.trans hj)
theorem sum_other_colors (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) (j : Fin r) (A : Finset V) :
    ∑ k ∈ univ.erase j, ((targetGraph color k).induce (A:Set V)).edgeFinset.card =
      ((targetGraph color j)ᶜ.induce (A:Set V)).edgeFinset.card := by
  let F := fun k ↦ ((targetGraph color k).induce (A:Set V)).edgeFinset
  let other := ((targetGraph color j)ᶜ.induce (A:Set V)).edgeFinset
  have member (k : Fin r) (u v : A) : s(u,v) ∈ F k ↔ (targetGraph color k).Adj u v :=
    SimpleGraph.mem_edgeFinset
  have hm (u v : A) : s(u,v) ∈ other ↔ (targetGraph color j)ᶜ.Adj u v :=
    SimpleGraph.mem_edgeFinset
  have dis : ((univ.erase j:Finset (Fin r)):Set (Fin r)).PairwiseDisjoint F := by
    intro k _ l _ ne
    apply disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro hk hl
      obtain ⟨_,he⟩ := (member k u v).mp hk
      obtain ⟨_,he'⟩ := (member l u v).mp hl
      exact ne (he.symm.trans he')
  have cover : (univ.erase j).biUnion F = other := by
    apply Finset.ext
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [mem_biUnion, hm, SimpleGraph.compl_adj]
      constructor
      · rintro ⟨k,hk,he⟩
        obtain ⟨ne,lab⟩ := (member k u v).mp he
        refine ⟨ne, ?_⟩
        rintro ⟨_,lab'⟩
        exact (mem_erase.mp hk).1 (lab.symm.trans lab')
      · rintro ⟨ne,hn⟩
        let k := color ⟨s((u:V),(v:V)),fun d ↦ ne (Sym2.mk_isDiag_iff.mp d)⟩
        have adj : (targetGraph color k).Adj u v := ⟨ne,rfl⟩
        have diff : k ≠ j := fun h ↦ hn (h ▸ adj)
        exact ⟨k,mem_erase.mpr ⟨diff,mem_univ _⟩,(member k u v).mpr adj⟩
  exact (card_biUnion dis).symm.trans (congrArg Finset.card cover)
private def edgeEnd (G : SimpleGraph V) (x y : V) : ℝ := if G.Adj x y then 1 else 0
private theorem end_sum [Fintype V] (G : SimpleGraph V) :
    (∑ x, ∑ y, edgeEnd G x y) = 2*(G.edgeFinset.card:ℝ) := by
  have per (x : V) : (∑ y, edgeEnd G x y) = (G.degree x:ℝ) := by
    simp [edgeEnd, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp_rw [per]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges
private theorem part_sum (G : SimpleGraph V) (A : Finset V) :
    (∑ x ∈ A, ∑ y ∈ A, edgeEnd G x y) = 2*((G.induce (A:Set V)).edgeFinset.card:ℝ) := by
  have per (x y : A) : edgeEnd (G.induce (A:Set V)) x y = edgeEnd G x y := by
    simp [edgeEnd]
  have h := end_sum (G.induce (A:Set V))
  simp_rw [per] at h
  calc (∑ x ∈ A, ∑ y ∈ A, edgeEnd G x y) = ∑ x : A, ∑ y ∈ A, edgeEnd G x y :=
         (Finset.sum_coe_sort A _).symm
       _ = ∑ x : A, ∑ y : A, edgeEnd G x y := by
         exact sum_congr rfl fun x _ ↦ (Finset.sum_coe_sort A (edgeEnd G x)).symm
       _ = _ := by convert h using 2 <;> congr 7
theorem internal_end_sum (G : SimpleGraph V) (A : Finset V) :
    (∑ x ∈ A, ∑ y ∈ A, if G.Adj x y then (1:ℝ) else 0) =
      2*((G.induce (A:Set V)).edgeFinset.card:ℝ) := part_sum G A
variable [Fintype V]
def Sparsest (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) (j : Fin r) : Prop :=
  ∀ k, (targetGraph color j).edgeFinset.card ≤ (targetGraph color k).edgeFinset.card
theorem edge_color_partition (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) :
    ∑ k, (targetGraph color k).edgeFinset.card = (Fintype.card V).choose 2 := by
  let F := fun k ↦ (targetGraph color k).edgeFinset
  have dis : ((univ:Finset (Fin r)):Set (Fin r)).PairwiseDisjoint F := by
    intro k _ l _ ne
    apply disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro hk hl
      obtain ⟨_,hk⟩ := SimpleGraph.mem_edgeFinset.mp hk
      obtain ⟨_,hl⟩ := SimpleGraph.mem_edgeFinset.mp hl
      exact ne (hk.symm.trans hl)
  have cover : univ.biUnion F = (⊤ : SimpleGraph V).edgeFinset := by
    apply Finset.ext
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_biUnion, SimpleGraph.mem_edgeFinset]
      change (∃ k ∈ univ, s(x,y) ∈ F k) ↔ x ≠ y
      constructor
      · rintro ⟨k,_,hk⟩
        exact (SimpleGraph.mem_edgeFinset.mp hk).1
      · intro ne
        let k := color ⟨s(x,y),fun h ↦ ne (Sym2.mk_isDiag_iff.mp h)⟩
        exact ⟨k,mem_univ _,SimpleGraph.mem_edgeFinset.mpr ⟨ne,rfl⟩⟩
  calc _ = (univ.biUnion F).card := (card_biUnion dis).symm
       _ = _ := cover ▸ SimpleGraph.card_edgeFinset_top_eq_card_choose_two
theorem sparse_edge_cap (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) (j : Fin r)
    (least : Sparsest color j) :
    (r:ℝ)*2*((targetGraph color j).edgeFinset.card:ℝ) ≤
      (Fintype.card V:ℝ)*((Fintype.card V:ℝ)-1) := by
  let n := Fintype.card V
  have bound : r*(targetGraph color j).edgeFinset.card ≤ n.choose 2 := by
    rw [← edge_color_partition color]
    simpa using Finset.sum_le_sum (s := (univ:Finset (Fin r))) (fun k _ ↦ least k)
  have count : n.choose 2 * 2 = n*(n-1) := by
    rw [Nat.choose_two_right, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)]
  have paid := Nat.mul_le_mul_right 2 bound
  rw [count] at paid
  change (r:ℝ)*2*(targetGraph color j).edgeFinset.card ≤ (n:ℝ)*((n:ℝ)-1)
  have pred (k : ℕ) : (k:ℝ)*(↑(k-1:ℕ):ℝ) = (k:ℝ)*((k:ℝ)-1) := by
    cases k <;> simp
  calc _ = (r:ℝ)*(targetGraph color j).edgeFinset.card*2 := by ring
       _ ≤ (n:ℝ)*(↑(n-1:ℕ):ℝ) := by exact_mod_cast paid
       _ = _ := pred n
end
end Erdos617.ColoredLists
namespace Erdos617.GraphPartitionCount
open Finset RowExtraction PackingLists
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
def size (row : V → ℕ) (i : ℕ) := (fiber univ row i).card
theorem sum_sizes (row : V → ℕ) (k : ℕ) (covers : ∀ x, row x < k) :
    ∑ i ∈ range k, size row i = Fintype.card V := by
  simpa only [size, fiber, card_univ] using
    (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := range k) (f := row)
      (fun x _ ↦ mem_range.mpr (covers x))).symm
private def earlier (H : SimpleGraph V) (row : V → ℕ) (x y : V) : ℝ :=
  if row y < row x ∧ H.Adj x y then 1 else 0
private theorem all_ends (H : SimpleGraph V) :
    (∑ x, ∑ y, if H.Adj x y then (1:ℝ) else 0) = 2*(H.edgeFinset.card:ℝ) := by
  have eqv (x : V) : (∑ y, if H.Adj x y then (1:ℝ) else 0) = (H.degree x:ℝ) := by
    simp [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp_rw [eqv]
  exact_mod_cast H.sum_degrees_eq_twice_card_edges
private theorem all_earlier (H : SimpleGraph V) (row : V → ℕ) :
    (∑ x, ∑ y, earlier H row x y) = ((cross H row).edgeFinset.card:ℝ) := by
  have pair (x y : V) : earlier H row x y + earlier H row y x =
      if (cross H row).Adj x y then (1:ℝ) else 0 := by
    rcases lt_trichotomy (row x) (row y) with h | h | h
    · by_cases adj : H.Adj x y <;>
        simp [earlier,cross,h,h.ne,not_lt.mpr h.le,adj,H.adj_comm y x]
    · simp [earlier,cross,h]
    · by_cases adj : H.Adj x y <;>
        simp [earlier,cross,h,h.ne.symm,not_lt.mpr h.le,adj,H.adj_comm y x]
  have ends := all_ends (cross H row)
  simp_rw [← pair, Finset.sum_add_distrib] at ends
  rw [Finset.sum_comm (f := fun x y ↦ earlier H row y x)] at ends
  linarith only [ends]
private theorem at_vertex (H : SimpleGraph V) (row : V → ℕ) (x : V)
    (p : RowStep Hᶜ (fiber univ row (row x)) (laterRows univ row (row x))) :
    (size row (row x):ℝ)-1 + (∑ y, earlier H row x y) ≤
      ∑ y, if H.Adj x y then (1:ℝ) else 0 := by
  let P := fiber univ row (row x)
  let L := laterRows univ row (row x)
  have hx : x ∈ P := by simp [P,fiber]
  have pivot := p.at_vertex x hx
  have edge_bound : (∑ y ∈ P, if Hᶜ.Adj x y then (1:ℝ) else 0) ≤
      ∑ y ∈ L, if Hᶜᶜ.Adj x y then (1:ℝ) else 0 := by
    simp only [Finset.sum_boole]
    apply Nat.cast_le.mpr
    convert pivot using 2 <;> congr 3
  simp only [compl_compl] at edge_bound
  have both (y : V) :
      (if H.Adj x y then (1:ℝ) else 0) +
      (if row y = row x then (if Hᶜ.Adj x y then 1 else 0) else 0) +
      (if y=x then 1 else 0) =
      (if row y = row x then 1 else 0) + earlier H row x y +
      (if row x < row y then (if H.Adj x y then 1 else 0) else 0) := by
    by_cases eq : x=y
    · subst y; simp [earlier]
    · rcases lt_trichotomy (row x) (row y) with h | h | h
      · by_cases adj : H.Adj x y <;> simp [earlier,Ne.symm eq,h,h.ne.symm,not_lt.mpr h.le,adj]
      · by_cases adj : H.Adj x y <;> simp [earlier,SimpleGraph.compl_adj,eq,Ne.symm eq,h,adj]
      · by_cases adj : H.Adj x y <;> simp [earlier,Ne.symm eq,h,h.ne,not_lt.mpr h.le,adj]
  have total := sum_congr (s₁ := (univ:Finset V)) rfl fun y _ ↦ both y
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at total
  have counter : (∑ y, if row y = row x then (1:ℝ) else 0) = size row (row x) := by
    simp [size,fiber]
  rw [counter] at total
  simp only [P,L,fiber,laterRows,Finset.sum_filter] at edge_bound
  linarith only [total,edge_bound]
theorem pivot_edge_budget (H : SimpleGraph V) (row : V → ℕ) (k : ℕ)
    (covers : ∀ x, row x < k)
    (pivots : ∀ i < k, RowStep Hᶜ (fiber univ row i) (laterRows univ row i)) :
    ((cross H row).edgeFinset.card:ℝ) + (∑ i ∈ range k, (size row i:ℝ)*((size row i:ℝ)-1)) ≤
      2*(H.edgeFinset.card:ℝ) := by
  have weight : (∑ x, ((size row (row x):ℝ)-1)) =
      ∑ i ∈ range k, (size row i:ℝ)*((size row i:ℝ)-1) := by
    rw [← sum_fiberwise_of_maps_to (s := (univ:Finset V)) (t := range k) (g := row)
      (fun x _ ↦ mem_range.mpr (covers x))]
    apply sum_congr rfl
    intro i _
    calc (∑ x ∈ fiber univ row i, ((size row (row x):ℝ)-1)) =
          ∑ _x ∈ fiber univ row i, ((size row i:ℝ)-1) :=
            sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]
         _ = _ := by simp [size]; ring
  have bound := sum_le_sum (s := (univ:Finset V)) fun x _ ↦ at_vertex H row x (pivots _ (covers x))
  rw [sum_add_distrib,weight,all_earlier,all_ends] at bound
  linarith only [bound]
end
end Erdos617.GraphPartitionCount
namespace Erdos617.AuxiliaryMoments
open Finset RowExtraction GraphPartitionCount ColoredLists PackingLists
open scoped Classical
noncomputable section
variable {V : Type*} {r : ℕ} [Fintype V]
private theorem integer_tangents (s h : ℕ) :
    (h:ℝ)*(h-1)+2*((h:ℝ)-1)*((s:ℝ)-h) ≤ (s:ℝ)*(s-1) ∧
    (h:ℝ)*(h-1)+2*h*((s:ℝ)-h) ≤ (s:ℝ)*(s-1) := by
  by_cases eq : s = h
  · subst s; simp
  · by_cases lt : s < h
    · have le : (s:ℝ)+1 ≤ h := by exact_mod_cast (show s+1 ≤ h by omega)
      constructor <;> nlinarith only [mul_nonneg (show (0:ℝ) ≤ h-s by linarith)
        (show (0:ℝ) ≤ h-s-1 by linarith),le]
    · have le : (h:ℝ)+1 ≤ s := by exact_mod_cast (show h+1 ≤ s by omega)
      constructor <;> nlinarith only [mul_nonneg (show (0:ℝ) ≤ s-h by linarith)
        (show (0:ℝ) ≤ s-h-1 by linarith),le]
theorem tangent_floor (G : SimpleGraph V) (r h : ℕ) (b : ℝ)
    (order : (Fintype.card V:ℝ) = h*r+b)
    (cap : ∀ S : Finset V, G.IsIndepSet (S:Set V) → S.card ≤ r) :
    (r:ℝ)*h*(h-1)+2*((h:ℝ)-1)*b ≤ 2*(G.edgeFinset.card:ℝ) ∧
    (r:ℝ)*h*(h-1)+2*h*b ≤ 2*(G.edgeFinset.card:ℝ) := by
  obtain ⟨row,inRange,pivots⟩ := exists_ordered_rows Gᶜ r univ
    (fun S _ cl ↦ cap S (by simpa using cl))
  have cover (x : V) := inRange x (mem_univ _)
  have paid := pivot_edge_budget G row r cover pivots
  have parts : (∑ i ∈ range r, (size row i:ℝ)) = Fintype.card V := by exact_mod_cast sum_sizes row r cover
  have dev : (∑ i ∈ range r, ((size row i:ℝ)-h)) = b := by
    rw [Finset.sum_sub_distrib,parts,order]
    simp
    ring
  have summed (a : ℝ) (each : ∀ i ∈ range r, (h:ℝ)*(h-1)+a*((size row i:ℝ)-h) ≤
      (size row i:ℝ)*((size row i:ℝ)-1)) :
      (r:ℝ)*h*(h-1)+a*b ≤ 2*(G.edgeFinset.card:ℝ) := by
    have sum := Finset.sum_le_sum each
    rw [Finset.sum_add_distrib,← Finset.mul_sum (a := a),dev] at sum
    simp only [sum_const,card_range,nsmul_eq_mul] at sum
    linarith only [sum,paid,Nat.cast_nonneg (α := ℝ) (cross G row).edgeFinset.card]
  exact ⟨summed _ (fun i _ ↦ (integer_tangents (size row i) h).1),
    summed _ (fun i _ ↦ (integer_tangents (size row i) h).2)⟩
end
end Erdos617.AuxiliaryMoments
end
section
namespace Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
def crossTerm (w z : V → ℝ) := ∑ i, ∑ j, if G.Adj i j then w i * z j else 0
def energy (R : ℝ) (w : V → ℝ) :=
  ∑ i, R * (2*w i - (w i)^2) - crossTerm G w w
def nbr (w : V → ℝ) (i : V) := ∑ j, if G.Adj i j then w j else 0
lemma swapTerm (w z : V → ℝ) : crossTerm G w z = crossTerm G z w := by
  unfold crossTerm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [G.adj_comm (v := i), mul_comm]
def changeAt (w : V → ℝ) (i : V) (t : ℝ) (j : V) :=
  w j + if i = j then t else 0
lemma leftChange (w z : V → ℝ) (i : V) (t : ℝ) :
    crossTerm G (changeAt w i t) z = crossTerm G w z + t * nbr G z i := by
  unfold crossTerm nbr
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  rw [sum_eq_single i]
  · rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : G.Adj i j <;> simp [changeAt,h,add_mul]
  · intro j _ h
    simp [changeAt, Ne.symm h]
  · simp
lemma energyChange (R : ℝ) (w : V → ℝ) (i : V) (t : ℝ) :
    energy G R (changeAt w i t) - energy G R w =
    t*(2*(R - R*w i - nbr G w i) - R*t) := by
  have hn : nbr G (changeAt w i t) i = nbr G w i := by
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j; simp
    · simp [changeAt,h]
  have step : (∑ j, R*(2*changeAt w i t j - (changeAt w i t j)^2)) -
      (∑ j, R*(2*w j - (w j)^2)) = R*(2*t - 2*w i*t - t^2) := by
    rw [← sum_sub_distrib, sum_eq_single i]
    · simp [changeAt]; ring
    · intro j _ h
      simp [changeAt,Ne.symm h]
    · simp
  unfold energy
  rw [leftChange, hn, swapTerm G w (changeAt w i t), leftChange]
  linarith only [step]
lemma weights {r : ℕ} (hr : 0 < r)
    (sparse : 2*(G.edgeFinset.card:ℝ) ≤ r*(Fintype.card V:ℝ)) :
    ∃ w : V → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ i, 0 < w i → (r:ℝ)*w i + nbr G w i = r) ∧
      (Fintype.card V:ℝ) ≤ 2*∑ i, w i := by
  let R : ℝ := r
  have hp : 0 < R := by unfold R; exact_mod_cast hr
  let b : V → ℝ := fun _ => 1/2
  have hb : b ∈ Set.Icc (0 : V → ℝ) 1 :=
    ⟨fun i => by change (0:ℝ) ≤ 1/2; norm_num,fun i => by change (1:ℝ)/2 ≤ 1; norm_num⟩
  have cont : Continuous (energy G R) := by
    unfold energy crossTerm
    refine Continuous.sub (by fun_prop) ?_
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    split <;> fun_prop
  obtain ⟨w, hw, best⟩ := isCompact_Icc.exists_isMaxOn ⟨b,hb⟩ cont.continuousOn
  have stat (i : V) (pos : 0 < w i) : R*w i + nbr G w i = R := by
    have non : 0 ≤ nbr G w i := sum_nonneg fun j _ => by
      split
      · exact hw.1 j
      · exact le_rfl
    let u := max 0 (1 - nbr G w i / R)
    have hu : u ≤ 1 := max_le zero_le_one (sub_le_self _ (div_nonneg non hp.le))
    have inside : changeAt w i (u-w i) ∈ Set.Icc (0 : V → ℝ) 1 := by
      constructor
      · intro j
        change 0 ≤ changeAt w i (u-w i) j
        by_cases hij : i = j
        · subst j; simp [changeAt,u]
        · simpa [changeAt,hij] using (show 0 ≤ w j from hw.1 j)
      · intro j
        change changeAt w i (u-w i) j ≤ 1
        by_cases hij : i = j
        · subst j; simpa [changeAt] using hu
        · simpa [changeAt,hij] using (show w j ≤ 1 from hw.2 j)
    have h : energy G R (changeAt w i (u-w i)) - energy G R w ≤ 0 := sub_nonpos.mpr (best inside)
    rw [energyChange] at h
    rcases le_total (1 - nbr G w i/R) 0 with ha|ha
    · have hz : u = 0 := max_eq_left ha
      have hq := (le_div_iff₀ hp).mp (show 1 ≤ nbr G w i/R by linarith)
      rw [hz] at h
      nlinarith only [h,mul_pos hp (sq_pos_of_pos pos),
        mul_le_mul_of_nonneg_left hq pos.le]
    · have hz : R*u = R - nbr G w i := by
        dsimp [u]; rw [max_eq_right ha]; field_simp
      have eq : u = w i := by
        by_contra hne
        nlinarith only [h,congrArg (fun v => v * (u-w i)) hz,
          mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
      rw [eq] at hz
      linarith
  refine ⟨w, hw.1, stat, ?_⟩
  have idx (i : V) : w i * (R*w i + nbr G w i) = R*w i := by
    rcases (show 0 ≤ w i from hw.1 i).eq_or_lt with h|h
    · simp [← h]
    · rw [stat i h, mul_comm]
  have ew : energy G R w = R * ∑ i, w i := by
    unfold energy crossTerm
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    have q := idx i
    unfold nbr at q
    rw [mul_add,mul_sum] at q
    simp only [mul_ite,mul_zero] at q
    linarith
  have eb : crossTerm G b b = (2*(G.edgeFinset.card:ℝ))/4 := by
    have h : crossTerm G b b = ∑ i, (G.degree i:ℝ)/4 := by
      apply sum_congr rfl
      intro i _
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
        ← sum_boole, sum_div]
      exact sum_congr rfl fun j _ => by split <;> norm_num [b]
    rw [h,← sum_div,← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    norm_num
  have h : energy G R b ≤ energy G R w := best hb
  rw [ew] at h
  unfold energy at h
  rw [eb] at h
  have hc : (∑ i, R * (2*b i - (b i)^2)) = ∑ _ : V, R * (2*(1/2)-(1/2)^2) := rfl
  rw [hc] at h
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hp
  dsimp [R] at *
  linarith
def touch (i x : V) := i = x ∨ G.Adj i x
def privateTo (w : V → ℝ) (I : Finset V) (i : V) :=
  univ.filter fun x => 0 < w x ∧ ∀ j ∈ I, touch G j x → j = i
omit [Fintype V] in
private lemma ins_ind {I : Finset V} {x : V} (ind : G.IsIndepSet (I : Set V))
    (avoid : ∀ i ∈ I, ¬touch G i x) :
    G.IsIndepSet (insert x I : Finset V) := by
  intro i hi j hj ne
  rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
  · exact (ne rfl).elim
  · exact fun h => avoid j hj' (.inr h.symm)
  · exact fun h => avoid i hi' (.inr h)
  · exact ind hi' hj' ne
omit [Fintype V] in
private lemma away {I : Finset V} {x : V} (avoid : ∀ i ∈ I, ¬touch G i x) : x ∉ I :=
  fun h => avoid x h (.inl rfl)
theorem centers (w : V → ℝ) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ (∀ i ∈ I, 0 < w i) ∧
    (∀ x, 0 < w x → ∃ i ∈ I, touch G i x) ∧
    (∀ i ∈ I, G.IsClique (privateTo G w I i : Set V) ∧
      ∀ x ∈ privateTo G w I i, w x ≤ w i) := by
  let A := (univ : Finset V).powerset.filter fun (S : Finset V) =>
    G.IsIndepSet (S : Set V) ∧ ∀ i ∈ S, 0 < w i
  have spec (S : Finset V) : S ∈ A ↔ G.IsIndepSet (S : Set V) ∧ ∀ i ∈ S, 0 < w i := by
    simp [A]
  have non : A.Nonempty := ⟨∅,(spec _).mpr ⟨fun _ h => (notMem_empty _ h).elim,by simp⟩⟩
  obtain ⟨T,t,top⟩ := A.exists_max_image card non
  obtain ⟨I,mem,heavy⟩ := (A.filter fun S => S.card = T.card).exists_max_image
    (fun S => ∑ x ∈ S, w x) ⟨T,mem_filter.mpr ⟨t,rfl⟩⟩
  obtain ⟨mi,sz⟩ := mem_filter.mp mem
  obtain ⟨ind,supp⟩ := (spec I).mp mi
  refine ⟨I,ind,supp,?_,?_⟩
  · intro x pos
    by_contra! h
    have hm : insert x I ∈ A := (spec _).mpr ⟨ins_ind G ind h,by
      intro j hj; rcases mem_insert.mp hj with rfl|s; exact pos; exact supp _ s⟩
    have := top _ hm
    rw [card_insert_of_notMem (away G h),sz] at this
    omega
  intro i hi
  have inc : (I.erase i).card + 1 = T.card := by rw [card_erase_add_one hi,sz]
  have keep : G.IsIndepSet (I.erase i : Finset V) :=
    fun _ hx _ hy => ind (mem_of_mem_erase hx) (mem_of_mem_erase hy)
  have priv (x : V) (hx : x ∈ privateTo G w I i) :
      (∀ j ∈ I.erase i, ¬touch G j x) ∧ insert x (I.erase i) ∈ A := by
    obtain ⟨po,un⟩ := (mem_filter.mp hx).2
    have avoid : ∀ j ∈ I.erase i, ¬touch G j x :=
      fun j hj h => (mem_erase.mp hj).1 (un j (mem_erase.mp hj).2 h)
    refine ⟨avoid,(spec _).mpr ⟨ins_ind G keep avoid,?_⟩⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|h; exact po; exact supp y (mem_erase.mp h).2
  constructor
  · intro x hx y hy ne
    by_contra hn
    obtain ⟨ax,mx⟩ := priv x hx
    have ay : ∀ j ∈ insert x (I.erase i), ¬touch G j y := by
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact fun ht => ht.elim ne hn
      · exact (priv y hy).1 j h
    have ib := (spec _).mp mx
    have bigger : insert y (insert x (I.erase i)) ∈ A := (spec _).mpr ⟨ins_ind G ib.1 ay,by
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact (mem_filter.mp hy).2.1
      · exact ib.2 _ h⟩
    have lim := top _ bigger
    rw [card_insert_of_notMem (away G ay),card_insert_of_notMem (away G ax),inc] at lim
    omega
  · intro x hx
    obtain ⟨ax,mx⟩ := priv x hx
    have h := heavy _ (mem_filter.mpr ⟨mx, by rw [card_insert_of_notMem (away G ax),inc]⟩)
    rw [sum_insert (away G ax)] at h
    linarith [add_sum_erase I w hi]
lemma double_cover (w : V → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (I : Finset V) (dom : ∀ x, 0 < w x → ∃ i ∈ I, touch G i x)
    (pw : ∀ i ∈ I, ∀ x ∈ privateTo G w I i, w x ≤ w i) (x : V) :
    2*w x ≤ ∑ i ∈ I, ((if touch G i x then w x else 0) +
      if x ∈ privateTo G w I i then w i else 0) := by
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  have nn (i : V) (_ : i ∈ I) : 0 ≤ if x ∈ privateTo G w I i then w i else 0 := by
    split; exact nonneg _; exact le_rfl
  by_cases two : 2 ≤ (I.filter fun i => touch G i x).card
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by exact_mod_cast two)
      (nonneg _)) (sum_nonneg nn)
  rcases (nonneg x).eq_or_lt with h|h
  · rw [← h]; simpa using sum_nonneg nn
  obtain ⟨i,hi,ht⟩ := dom x h
  have m : i ∈ I.filter (fun j => touch G j x) := mem_filter.mpr ⟨hi,ht⟩
  have one := card_le_one.mp (show (I.filter fun j => touch G j x).card ≤ 1 by omega)
  have priv : x ∈ privateTo G w I i := mem_filter.mpr
    ⟨mem_univ _,h,fun j hj t => one j (mem_filter.mpr ⟨hj,t⟩) i m⟩
  have sum := single_le_sum nn hi
  simp only [priv, ↓reduceIte] at sum
  have sz : (I.filter fun i => touch G i x).card = 1 :=
    le_antisymm (by omega) (card_pos.mpr ⟨_,m⟩)
  rw [sz,Nat.cast_one,one_mul,two_mul]
  exact add_le_add le_rfl ((pw i hi x priv).trans sum)
theorem pivot_clique {r : ℕ} (hr : 2 ≤ r)
    (hn : Fintype.card V = r^2+1)
    (sparse : 2*(G.edgeFinset.card:ℝ) ≤ r*(Fintype.card V:ℝ))
    (cap : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ r) :
    ∃ S : Finset V, r ≤ S.card ∧ G.IsClique (S : Set V) := by
  by_contra! no
  obtain ⟨w,non,stat,big⟩ := weights G (by omega) sparse
  obtain ⟨I,ind,supp,cover,pw⟩ := centers G w
  have count := sum_le_sum (s := (univ : Finset V))
    (fun x _ => double_cover G w non I cover (fun i hi => (pw i hi).2) x)
  rw [← mul_sum,sum_comm (s := univ) (t := I)] at count
  have bill (i : V) (hi : i ∈ I) :
      (∑ x, ((if touch G i x then w x else 0) +
        if x ∈ privateTo G w I i then w i else 0)) ≤ r := by
    have part : (∑ x, if touch G i x then w x else 0) = w i + nbr G w i := by
      calc
        _ = ∑ x, ((if i = x then w x else 0) + if G.Adj i x then w x else 0) := by
          apply sum_congr rfl
          intro x _
          by_cases h : i = x
          · subst x; simp [touch]
          · simp [touch,h]
        _ = _ := by simp [sum_add_distrib,nbr]
    have card : (privateTo G w I i).card < r := lt_of_not_ge fun h => no _ h (pw i hi).1
    have h : ((privateTo G w I i).card:ℝ)+1 ≤ r := by exact_mod_cast card
    rw [sum_add_distrib,part,← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    linarith only [stat i (supp i hi),mul_le_mul_of_nonneg_right h (non i)]
  have cost := (big.trans count).trans (sum_le_sum bill)
  rw [sum_const,nsmul_eq_mul,hn] at cost
  have ci : (I.card:ℝ) ≤ r := by exact_mod_cast cap I ind
  push_cast at cost
  nlinarith [mul_le_mul_of_nonneg_right ci (Nat.cast_nonneg (α := ℝ) r)]
end
end Davis617
end
section
namespace Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type*} {r : ℕ}
def support (G : SimpleGraph V) (P : Finset V) (x : V) := P.filter fun i => touch G i x
variable {P : Finset V}
lemma support_pivot {G : SimpleGraph V} (ind : G.IsIndepSet (P : Set V)) {x : V} (hx : x ∈ P) :
    support G P x = {x} := by
  ext i
  rw [support,mem_filter,mem_singleton]
  exact ⟨fun ⟨hi,ht⟩ => ht.elim id fun h => by_contra fun ne => ind hi hx ne h,
    fun e => ⟨e ▸ hx,.inl e⟩⟩
end
end Davis617
end
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ}
variable (G : SimpleGraph V)
def deg (X : Finset V) (v : V) : ℕ := (X.filter (G.Adj v)).card
def cnt (X Y : Finset V) : ℕ := ∑ v ∈ X, deg G Y v
def mass (X : Finset V) : ℕ := cnt G X X
def IndepCap (X : Finset V) (t : ℕ) : Prop :=
  ∀ I : Finset V, I ⊆ X → G.IsIndepSet (I : Set V) → I.card ≤ t
def CliqueCap (X : Finset V) (t : ℕ) : Prop :=
  ∀ I : Finset V, I ⊆ X → G.IsClique (I : Set V) → I.card ≤ t
lemma cnt_eq (A B : Finset V) :
    cnt G A B = ∑ v ∈ A, ∑ w ∈ B, if G.Adj v w then 1 else 0 := by
  simp [cnt, deg, sum_boole]
lemma symm_cnt (A B : Finset V) : cnt G A B = cnt G B A := by
  rw [cnt_eq, cnt_eq, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_comm]
lemma mass_eq (A : Finset V) :
    mass G A = 2 * (G.induce (A : Set V)).edgeFinset.card := by
  unfold mass
  rw [cnt_eq]
  exact_mod_cast internal_end_sum G A
lemma mass_all [Fintype V] : mass G univ = 2 * G.edgeFinset.card := by
  simpa [mass, cnt, deg, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    using G.sum_degrees_eq_twice_card_edges
lemma cnt_sum (A B : Finset V) (d : ℕ) (lo : ∀ v ∈ A, d ≤ deg G B v) :
    A.card*d ≤ cnt G A B := by
  simpa [cnt] using card_nsmul_le_sum A (deg G B) d lo
lemma cnt_ub (A B : Finset V) (d : ℕ) (hi : ∀ v ∈ A, deg G B v ≤ d) :
    cnt G A B ≤ A.card*d := by
  simpa [cnt] using sum_le_sum hi
variable {G} {A B X Y : Finset V} {s t d : ℕ} {x y : V}
lemma cnt_sdiff (h : A ⊆ X) (B : Finset V) :
    cnt G (X \ A) B + cnt G A B = cnt G X B := sum_sdiff h
lemma part_cnt (G : SimpleGraph V) (h : A ⊆ X) :
    mass G (X \ A) + 2 * cnt G A X = mass G X + mass G A := by
  have a := cnt_sdiff (G := G) h X
  have b := cnt_sdiff (G := G) h (X \ A)
  have c := cnt_sdiff (G := G) h A
  rw [symm_cnt G (X \ A) A] at c
  rw [symm_cnt G X A] at c
  rw [symm_cnt G X (X \ A)] at b
  unfold mass
  omega
lemma clique_deg (cl : G.IsClique (A : Set V)) (hx : x ∈ A) :
    deg G A x + 1 = A.card := by
  have eq : A.filter (G.Adj x) = A.erase x := by
    ext y
    rw [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.2.ne.symm,h.1⟩, fun h => ⟨h.2,cl hx h.2 h.1.symm⟩⟩
  rw [deg, eq, card_erase_add_one hx]
lemma clique_mass (cl : G.IsClique (A : Set V)) :
    mass G A + A.card = A.card^2 := by
  have eq := sum_congr (s₁ := A) (s₂ := A) rfl fun v hv => clique_deg cl hv
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at eq
  simpa [mass,cnt,pow_two] using eq
lemma indep_mass (hi : G.IsIndepSet (A : Set V)) : mass G A = 0 := by
  rw [mass,cnt_eq]
  exact sum_eq_zero fun _ hx => sum_eq_zero fun _ hy =>
    if_neg fun edge => hi hx hy edge.ne edge
lemma IndepCap.mono (c : IndepCap G X t) (h : A ⊆ X) : IndepCap G A t :=
  fun I sub => c I (sub.trans h)
lemma CliqueCap.mono (c : CliqueCap G X t) (h : A ⊆ X) : CliqueCap G A t :=
  fun I sub => c I (sub.trans h)
lemma mass_compl (G : SimpleGraph V) (X : Finset V) :
    mass G X + mass Gᶜ X + X.card = X.card^2 := by
  have pair (x : V) (hx : x ∈ X) : deg G X x + deg Gᶜ X x + 1 = X.card := by
    have e : deg Gᶜ X x = ((X.erase x).filter (fun y => ¬G.Adj x y)).card := by
      unfold deg
      congr 1
      ext y
      simp [ne_comm, and_assoc, and_left_comm]
    have f : X.filter (G.Adj x) = (X.erase x).filter (G.Adj x) := by
      ext y
      simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩, fun h => ⟨h.1.2,h.2⟩⟩
    rw [e, deg, f, card_filter_add_card_filter_not, card_erase_add_one hx]
  have eq := sum_congr (s₁ := X) (s₂ := X) rfl pair
  simpa [mass,cnt,sum_add_distrib,pow_two] using eq
lemma floor_mass (c : IndepCap G X t) (k : ℕ) :
    2*k*X.card ≤ mass G X + t*k*(k+1) := by
  have cap (S : Finset X) (i : (G.induce (X:Set V)).IsIndepSet (S : Set X)) : S.card ≤ t := by
    let emb : X ↪ V := Function.Embedding.subtype _
    rw [← card_map (f := emb) (s := S)]
    apply c
    · intro v hv
      obtain ⟨w,_,rfl⟩ := mem_map.mp hv
      exact w.property
    · intro v hv w hw ne
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
      exact i ha hb (fun h => ne (congrArg emb h))
  have h := (Erdos617.AuxiliaryMoments.tangent_floor (G.induce (X:Set V)) t k
    ((X.card:ℝ) - k*t) (by change (Fintype.card X:ℝ) = _; rw [Fintype.card_coe]; ring) cap).2
  rw [mass_eq]
  have h' : 2*(k:ℝ)*X.card ≤ 2*((G.induce (X:Set V)).edgeFinset.card:ℝ) +
      t*(k:ℝ)*(k+1) := by linarith! only [h]
  exact_mod_cast h'
structure Palette (G : SimpleGraph V) (r : ℕ) : Prop where
  hr : 3 ≤ r
  realized : ∃ (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) (j : Fin r), ¬Witness color ∧ G = targetGraph color j
  cap : ∀ X, IndepCap G X r
  cl : ∀ X, CliqueCap G X r
  pay : ∀ (X : Finset V) (k : ℕ), mass G X + X.card + (r-1)*(2*k*X.card) ≤
    X.card^2 + (r-1)*(r*k*(k+1))
lemma palette_of_no (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) (j : Fin r)
    (hr : 3 ≤ r) (no : ¬Witness color) : Palette (targetGraph color j) r := by
  have h (i : Fin r) := caps_of_no_witness color i (by omega) no
  refine ⟨hr, ⟨color,j,no,rfl⟩, fun X I _ => (h j).1 I, fun X I _ => (h j).2 I, ?_⟩
  intro X k
  have each (i : Fin r) (_ : i ∈ univ.erase j) :
      2*k*X.card ≤ 2*((targetGraph color i).induce (X:Set V)).edgeFinset.card + r*k*(k+1) := by
    rw [← mass_eq]
    exact floor_mass (fun I _ => (h i).1 I) k
  have bill := sum_le_sum each
  rw [sum_add_distrib, ← mul_sum (a := 2), sum_other_colors, sum_const, sum_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at bill
  simp only [smul_eq_mul] at bill
  have eq : 2*((targetGraph color j)ᶜ.induce (X:Set V)).edgeFinset.card =
      mass (targetGraph color j)ᶜ X := by
    rw [mass_eq]
    congr 2
    ext e
    simp
  rw [eq] at bill
  have part := mass_compl (targetGraph color j) X
  omega
lemma cnt_insert (G : SimpleGraph V) (hx : x ∉ A) (Y : Finset V) :
    cnt G (insert x A) Y = deg G Y x + cnt G A Y := sum_insert hx
lemma mass_insert (G : SimpleGraph V) (hx : x ∉ A) :
    mass G (insert x A) = mass G A + 2*deg G A x := by
  have ed : deg G (insert x A) x = deg G A x := by simp [deg,filter_insert]
  rw [mass, cnt_insert _ hx, ed, symm_cnt, cnt_insert _ hx, mass]
  omega
lemma Palette.transversal (C : Palette G r) (cl : G.IsClique (A:Set V))
    (sz : A.card = r) (hx : x ∉ A) : deg G A x ≤ 1 := by
  have bill := C.pay (insert x A) 1
  rw [mass_insert _ hx, card_insert_of_notMem hx, sz] at bill
  have cm := clique_mass cl
  rw [sz] at cm
  have h : r - 1 + 1 = r := by have := C.hr; omega
  nlinarith only [bill,cm,h,congrArg (fun a => a*r) h]
lemma indep_insert (hi : G.IsIndepSet (A : Set V))
    (hn : ∀ y ∈ A, ¬G.Adj x y) : G.IsIndepSet (↑(insert x A : Finset V) : Set V) := by
  intro u hu v hv ne
  rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
  · exact absurd rfl ne
  · exact hn _ hv'
  · exact fun a => hn _ hu' a.symm
  · exact hi hu' hv' ne
lemma IndepCap.dominates (c : IndepCap G X t)
    (ha : A ⊆ X) (hi : G.IsIndepSet (A : Set V)) (sz : A.card = t)
    (hx : x ∈ X \ A) : 1 ≤ deg G A x := by
  have ex : ∃ y ∈ A, G.Adj x y := by
    by_contra! h
    have low := c (insert x A) (insert_subset_iff.mpr ⟨(mem_sdiff.mp hx).1,ha⟩)
      (indep_insert hi h)
    rw [card_insert_of_notMem (mem_sdiff.mp hx).2, sz] at low
    omega
  obtain ⟨y,hy,h⟩ := ex
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,h⟩⟩
lemma IndepCap.le_of_cover (c : IndepCap G X t)
    (ha : A ⊆ X) (hi : G.IsIndepSet (A : Set V)) (sz : A.card = t)
    (hb : B ⊆ X \ A) : B.card ≤ cnt G B A := by
  simpa using cnt_sum G B A 1 (fun _ hy => c.dominates ha hi sz (hb hy))
lemma Palette.delete_line (C : Palette G r) (c : IndepCap G X (s+1)) (lt : s+1 < r)
    (ha : A ⊆ X) (cl : G.IsClique (A:Set V)) (sz : A.card = r) :
    IndepCap G (X \ A) s := by
  intro I hi ind
  have sub : I ⊆ X := hi.trans sdiff_subset
  have h := c I sub ind
  by_contra h'
  have eq : I.card = s+1 := by omega
  have a : A ⊆ X \ I := by
    intro x hx
    exact mem_sdiff.mpr ⟨ha hx,fun hx' => (mem_sdiff.mp (hi hx')).2 hx⟩
  have b := c.le_of_cover sub ind eq a
  rw [symm_cnt] at b
  have u := cnt_ub G I A 1 fun _ hy => C.transversal cl sz (mem_sdiff.mp (hi hy)).2
  omega
def block (G : SimpleGraph V) (X : Finset V) (x : V) : Finset V :=
  insert x (X.filter (G.Adj x))
lemma block_subset (G : SimpleGraph V) (hx : x ∈ X) : block G X x ⊆ X :=
  insert_subset_iff.mpr ⟨hx,filter_subset _ _⟩
lemma block_card (G : SimpleGraph V) (X : Finset V) (x : V) :
    (block G X x).card = deg G X x + 1 := by
  unfold block deg
  rw [card_insert_of_notMem (by simp)]
lemma IndepCap.delete_block (c : IndepCap G X (s+1)) (hx : x ∈ X) :
    IndepCap G (X \ block G X x) s := by
  intro I hi ind
  have sub : I ⊆ X := hi.trans sdiff_subset
  have hn : x ∉ I := fun h => (mem_sdiff.mp (hi h)).2 (mem_insert_self _ _)
  have e : ∀ y ∈ I, ¬G.Adj x y := fun y hy h =>
    (mem_sdiff.mp (hi hy)).2 (mem_insert_of_mem (mem_filter.mpr ⟨sub hy,h⟩))
  have a := c _ (insert_subset_iff.mpr ⟨hx,sub⟩) (indep_insert ind e)
  rw [card_insert_of_notMem hn] at a
  omega
lemma IndepCap.one_clique (h : IndepCap G X 1) : G.IsClique (X : Set V) := by
  intro x hx y hy ne
  by_contra he
  have c := h {x,y} (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)
    (indep_insert (by simp) (by simpa))
  simp [ne] at c
lemma cap2_deg (h : IndepCap G X 2) (k : CliqueCap G X t) (hx : x ∈ X) :
    X.card ≤ deg G X x + 1 + t := by
  have a := card_sdiff_add_card_eq_card (block_subset G hx)
  rw [block_card] at a
  have b := k _ sdiff_subset (h.delete_block hx).one_clique
  omega
lemma deg_split (G : SimpleGraph V) (hs : A ⊆ X) (x : V) :
    deg G (X \ A) x + deg G A x = deg G X x := by
  have h := cnt_sdiff (G := G) hs ({x} : Finset V)
  rw [symm_cnt, symm_cnt G A, symm_cnt G X] at h
  simpa [cnt] using h
variable {U I : Finset V}
lemma deg_le_of_mem (h : G.Adj x y) (hy : y ∈ A) : 1 ≤ deg G A x :=
  card_pos.mpr ⟨y, mem_filter.mpr ⟨hy,h⟩⟩
lemma cnt_right (G : SimpleGraph V) (h : A ⊆ X) (B : Finset V) :
    cnt G B (X \ A) + cnt G B A = cnt G B X := by
  rw [symm_cnt, symm_cnt G B A, symm_cnt G B X]
  exact cnt_sdiff h B
lemma split_mass (G : SimpleGraph V) (h : A ⊆ X) :
    mass G X = mass G (X \ A) + 2*cnt G (X \ A) A + mass G A := by
  have e := cnt_sdiff (G := G) h A
  rw [symm_cnt G X A] at e
  have f := part_cnt G h
  unfold mass at *
  omega
lemma indep_deg (hi : G.IsIndepSet (I:Set V)) (hx : x ∈ I) :
    deg G I x = 0 := by
  by_contra h
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero h : 0 < (I.filter (G.Adj x)).card)
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  exact hi hx hy e.ne e
lemma block_free (G : SimpleGraph V) (hy : y ∈ X \ block G X x) :
    y ≠ x ∧ ¬G.Adj x y := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hy
  exact ⟨fun e => h' (mem_insert.mpr (.inl e)),
    fun a => h' (mem_insert_of_mem (mem_filter.mpr ⟨h,a⟩))⟩
lemma IndepCap.delete_set (c : IndepCap G X t)
    (hi : I ⊆ X) (ind : G.IsIndepSet (I : Set V))
    (ha : A ⊆ X \ I) (avoid : ∀ a ∈ A, ∀ y ∈ I, ¬G.Adj a y)
    (len : I.card + s = t) : IndepCap G A s := by
  intro J sub jnd
  have dis : Disjoint J I := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (ha (sub hx))).2
  have h := c (J ∪ I) (union_subset (sub.trans (ha.trans sdiff_subset)) hi) (by
    intro u hu v hv ne
    rcases mem_union.mp hu with a|a <;> rcases mem_union.mp hv with b|b
    · exact jnd a b ne
    · exact avoid _ (sub a) _ b
    · exact fun e => avoid _ (sub b) _ a e.symm
    · exact ind a b ne)
  rw [card_union_of_disjoint dis] at h
  omega
lemma Palette.double (C : Palette G r) (n : U.card = r^2+1)
    (hi : I ⊆ U) (ind : G.IsIndepSet (I:Set V)) (sz : I.card = r) :
    ∃ y ∈ U \ I, 2 ≤ deg G I y := by
  by_contra! thin
  have low := (C.cap U).le_of_cover hi ind sz (Subset.refl (U \ I))
  rw [symm_cnt] at low
  have ub : ∀ i ∈ I, deg G (U \ I) i ≤ r-1 := by
    intro i h
    have e := deg_split G hi i
    rw [indep_deg ind h] at e
    have step := (C.cap U).delete_set (s := 1) (A := block G U i) ((erase_subset i I).trans hi)
      (fun _ hx _ hy => ind (mem_of_mem_erase hx) (mem_of_mem_erase hy))
    have cl : G.IsClique (block G U i:Set V) := by
      apply IndepCap.one_clique
      have free (a : V) (ha : a ∈ block G U i) (j : V) (hj : j ∈ I.erase i) :
          a ≠ j ∧ ¬G.Adj a j := by
        obtain ⟨ne,mem⟩ := mem_erase.mp hj
        rcases mem_insert.mp ha with eq|mem'
        · subst a
          exact ⟨ne.symm,ind h mem ne.symm⟩
        obtain ⟨au,ia⟩ := mem_filter.mp mem'
        have out : a ∉ I := fun m => ind h m ia.ne ia
        refine ⟨fun eq => out (eq.symm ▸ mem), fun aj => ?_⟩
        have one := card_le_one.mp
          (show (I.filter (G.Adj a)).card ≤ 1 from Nat.le_of_lt_succ (thin a (mem_sdiff.mpr ⟨au,out⟩)))
        exact ne (one j (mem_filter.mpr ⟨mem,aj⟩) i (mem_filter.mpr ⟨h,ia.symm⟩))
      exact step
        (fun a ha => mem_sdiff.mpr ⟨block_subset G (hi h) ha, fun mem => (free a ha a mem).1 rfl⟩)
        (fun a ha j hj => (free a ha j hj).2)
        (by rw [card_erase_add_one h, sz])
    have top := C.cl U _ (block_subset G (hi h)) cl
    rw [block_card] at top
    omega
  have bill := cnt_ub G I (U \ I) _ ub
  have eq := card_sdiff_add_card_eq_card hi
  rw [sz] at bill eq
  have b : r - 1 + 1 = r := by have := C.hr; omega
  nlinarith only [bill,low,n,eq,b,congrArg (fun a => a*r) b]
lemma Palette.avoid_line (C : Palette G r) (ha : A ⊆ U) (cl : G.IsClique (A:Set V))
    (sz : A.card = r) (hy : y ∈ U \ A) (away : deg G A y = 0) :
    IndepCap G ((U \ A) \ block G (U \ A) y) (r-2) := by
  have hr := C.hr
  have c : IndepCap G U (r-1+1) := by rw [Nat.sub_add_cancel (by omega)]; exact C.cap U
  have c' : IndepCap G (U \ block G U y) (r-2+1) := by
    rw [show r-2+1 = r-1 by omega]
    exact c.delete_block (mem_sdiff.mp hy).1
  have aa : A ⊆ U \ block G U y := by
    intro a h
    refine mem_sdiff.mpr ⟨ha h, ?_⟩
    intro e
    rcases mem_insert.mp e with eq|m
    · exact (mem_sdiff.mp hy).2 (eq ▸ h)
    have l := deg_le_of_mem (mem_filter.mp m).2 h
    omega
  apply (C.delete_line c' (by omega) aa cl sz).mono
  intro a h
  obtain ⟨hu,hna⟩ := mem_sdiff.mp (mem_sdiff.mp h).1
  obtain ⟨ne,ne'⟩ := block_free G h
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu, fun m =>
    (mem_insert.mp m).elim ne fun e => ne' (mem_filter.mp e).2⟩,hna⟩
lemma Palette.avoid_two (C : Palette G r) (ha : A ⊆ U) (cl : G.IsClique (A:Set V))
    (sz : A.card = r) (hi : I ⊆ U \ A) (ind : G.IsIndepSet (I:Set V))
    (len : I.card = r) (hy : y ∈ (U \ A) \ I) (away : deg G A y = 0) :
    2 ≤ deg G I y := by
  have c := C.avoid_line ha cl sz (mem_sdiff.mp hy).1 away
  have q : I \ I.filter (G.Adj y) ⊆ (U \ A) \ block G (U \ A) y := by
    intro j hj
    obtain ⟨h,h'⟩ := mem_sdiff.mp hj
    refine mem_sdiff.mpr ⟨hi h, ?_⟩
    intro e
    rcases mem_insert.mp e with rfl|m
    · exact (mem_sdiff.mp hy).2 h
    · exact h' (mem_filter.mpr ⟨h,(mem_filter.mp m).2⟩)
  have a := c _ q (fun _ hx _ hy =>
    ind (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1)
  have b := card_sdiff_add_card_eq_card (filter_subset (G.Adj y) I)
  unfold deg
  have := C.hr
  omega
lemma cnt_strict (d : ℕ) (a : ∀ v ∈ A, d ≤ deg G B v)
    (b : ∃ v ∈ A, d < deg G B v) : A.card*d < cnt G A B := by
  simpa [cnt] using sum_lt_sum a b
lemma mass_erase (G : SimpleGraph V) (hy : y ∈ Y) :
    mass G Y = mass G (Y.erase y) + 2*deg G Y y := by
  have eq := mass_insert G (notMem_erase y Y)
  rw [insert_erase hy] at eq
  have key : deg G (Y.erase y) y = deg G Y y := by
    unfold deg
    congr 1
    ext a
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  rwa [key] at eq
lemma mass_mono (G : SimpleGraph V) (sub : A ⊆ X) :
    mass G A ≤ mass G X := by
  unfold mass cnt
  exact le_trans (sum_le_sum (s := A) fun x _ =>
    show deg G A x ≤ deg G X x from card_le_card (filter_subset_filter _ sub))
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
lemma floor_slack {k : ℕ} (hk : 1 ≤ k) (n : Y.card = (k+1)^2)
    (c : IndepCap G Y (k+2)) (hy : y ∈ Y)
    (strong : IndepCap G (Y \ block G Y y) k) :
    (k+1)*k^2 < mass G Y := by
  by_contra! le
  have l := floor_mass (c.mono (erase_subset y Y)) k
  have sz := card_erase_add_one hy
  have e := mass_erase G hy
  have d : deg G Y y ≤ k := by
    nlinarith only [l,le,e,congrArg (fun a => k*a) (sz.trans n)]
  have l' := floor_mass strong k
  have sz' := card_sdiff_add_card_eq_card (block_subset G hy)
  rw [block_card, n] at sz'
  have sub : Y \ block G Y y ⊆ Y.erase y :=
    fun _ h => mem_erase.mpr ⟨(block_free G h).1,(mem_sdiff.mp h).1⟩
  have l'' := mass_mono G sub
  nlinarith only [l',l'',le,e,d,hk,Nat.mul_le_mul_left k d,
    Nat.mul_le_mul_left (k-1) d, show (k-1)*deg G Y y + deg G Y y = k*deg G Y y by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk],
    show (k-1)*k + k = k*k by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk], congrArg (fun a => k*a) sz',
    Nat.mul_le_mul_left k hk]
lemma Palette.sparse_line (C : Palette G r) (n : U.card = r^2+1)
    (budget : mass G U ≤ r*U.card) (ha : A ⊆ U) (cl : G.IsClique (A:Set V))
    (sz : A.card = r) : IndepCap G (U \ A) (r-1) := by
  intro I hi ind
  have c := C.cap U
  have iu : I ⊆ U := hi.trans sdiff_subset
  have bound := c I iu ind
  by_contra bad
  have len : I.card = r := by omega
  let Y := (U \ A) \ I
  have hr := C.hr
  have cardY : Y.card = (r-2+1)^2 := by
    have a := card_sdiff_add_card_eq_card ha
    have b := card_sdiff_add_card_eq_card hi
    change Y.card + I.card = (U \ A).card at b
    rw [len] at b
    rw [sz,n] at a
    have q : r-2+2 = r := by omega
    rw [← q] at a b
    linarith only [a,b]
  have sub : Y ⊆ U \ I :=
    fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
  have pair : 2*Y.card ≤ cnt G Y I + cnt G Y A := by
    have ll (y : V) (hy : y ∈ Y) : 2 ≤ deg G I y + deg G A y := by
      by_cases e : deg G A y = 0
      · exact le_add_right (C.avoid_two ha cl sz hi ind len hy e)
      have := c.dominates iu ind len (sub hy)
      omega
    have bill := sum_le_sum ll
    simpa [cnt,sum_add_distrib,mul_comm] using bill
  have sa : A ⊆ U \ I := fun _ h =>
    mem_sdiff.mpr ⟨ha h,fun h' => (mem_sdiff.mp (hi h')).2 h⟩
  have low := c.le_of_cover iu ind len sa
  have dbl := cnt_strict 1 (fun _ hy => c.dominates iu ind len hy) (C.double n iu ind len)
  have bill : mass G Y + 2*(cnt G Y I + cnt G Y A + cnt G A I) + mass G A ≤ r*U.card := by
    rw [split_mass G ha, split_mass G hi, indep_mass ind, ← cnt_sdiff (G := G) hi A,
      symm_cnt G I A] at budget
    unfold Y
    omega
  have sharp : (r-2+1)*(r-2)^2 ≤ mass G Y := by
    have f := floor_mass (C.cap Y) (r-2)
    rw [cardY] at f
    have q : r-2+2 = r := by omega
    conv at f => rhs; rhs; lhs; lhs; rw [← q]
    linarith only [f]
  have cost : (r-2+1)*(r-2)^2 + 2*(2*Y.card+r) + mass G A = r*U.card := by
    have ca := clique_mass cl
    rw [sz] at ca
    rw [cardY,n]
    have q : r-2+2 = r := by omega
    generalize r-2 = k at *
    rw [← q] at ca ⊢
    linarith only [ca]
  have full (y : V) (hy : y ∈ Y) : 1 ≤ deg G A y := by
    by_contra! h
    have z := C.avoid_line ha cl sz (mem_sdiff.mp hy).1 (by omega)
    have zi : IndepCap G (Y \ block G Y y) (r-2) := by
      apply z.mono
      intro v hv
      obtain ⟨ne,ed⟩ := block_free G hv
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hv).1).1,
        fun e => (mem_insert.mp e).elim ne fun e' => ed (mem_filter.mp e').2⟩
    have cz : IndepCap G Y (r-2+2) := by rw [Nat.sub_add_cancel (by omega)]; exact C.cap Y
    have strict := floor_slack (by omega) cardY cz hy zi
    omega
  have only := cnt_sum G Y A 1 full
  have ci := cnt_sdiff (G := G) hi I
  have ca := cnt_sdiff (G := G) ha I
  have cu := cnt_sdiff (G := G) iu I
  have eq : cnt G I I = 0 := indep_mass ind
  have a := card_sdiff_add_card_eq_card ha
  have b := card_sdiff_add_card_eq_card hi
  have f := card_sdiff_add_card_eq_card iu
  change cnt G Y I + _ = _ at ci
  change Y.card + _ = _ at b
  omega
lemma drop_clique (c : CliqueCap G X r)
    (no : ¬∃ A ⊆ X, A.card = r ∧ G.IsClique (A:Set V)) : CliqueCap G X (r-1) := by
  intro I hi cl
  have a := c I hi cl
  have b : I.card ≠ r := fun eq => no ⟨I,hi,eq,cl⟩
  omega
lemma Palette.cap_two (C : Palette G r) (h : IndepCap G X 2) :
    X.card ≤ 2*r := by
  have hr := C.hr
  by_cases a : ∃ A ⊆ X, A.card = r ∧ G.IsClique (A:Set V)
  · obtain ⟨A,ha,sz,cl⟩ := a
    have u := (C.delete_line h (by omega) ha cl sz).one_clique
    have l := C.cl X _ sdiff_subset u
    have c := card_sdiff_add_card_eq_card ha
    omega
  have b := drop_clique (C.cl X) a
  by_contra! large
  have lo : ∀ x ∈ X, X.card-r ≤ deg G X x := by
    intro x hx
    have p := cap2_deg h b hx
    omega
  have bill : X.card*(X.card-r) ≤ mass G X := cnt_sum G X X _ lo
  have ub := C.pay X 2
  have eq : X.card-r+r = X.card := by omega
  have gt := Nat.mul_lt_mul_of_pos_left large (show 0 < r-1 by omega)
  have e : r-1+1 = r := by omega
  nlinarith only [bill,ub,gt,congrArg (fun a => X.card*a) eq,
    congrArg (fun a => X.card*a) e]
lemma choose_sparse [Fintype V] (hr : 3 ≤ r) (hn : Fintype.card V = r^2+1)
    (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) (no : ¬Witness color) :
    ∃ (G : SimpleGraph V) (A : Finset V), Palette G r ∧ mass G univ ≤ r*(Fintype.card V) ∧
      A.card = r ∧ G.IsClique (A:Set V) := by
  obtain ⟨j,_,best⟩ := (univ : Finset (Fin r)).exists_min_image
    (fun i => (targetGraph color i).edgeFinset.card) ⟨⟨0,by omega⟩,mem_univ _⟩
  have sparse := sparse_edge_cap color j (fun i => best i (mem_univ _))
  have n : (Fintype.card V:ℝ)-1 = (r:ℝ)^2 := by rw [hn]; push_cast; ring
  rw [n] at sparse
  have hp : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have b : 2*((targetGraph color j).edgeFinset.card:ℝ) ≤ r*(Fintype.card V:ℝ) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [sparse]
  obtain ⟨i,c⟩ := caps_of_no_witness color j (by omega) no
  obtain ⟨S,lo,cl⟩ := Davis617.pivot_clique _ (by omega) hn b i
  refine ⟨targetGraph color j,S,palette_of_no color j hr no,?_,le_antisymm (c _ cl) lo,cl⟩
  rw [mass_all]
  exact_mod_cast b
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d : ℕ} {x y : V}
lemma unique_triangle (i : IndepCap G X 2)
    (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y) (h : ¬G.Adj x y) {z : V}
    (hz : z ∈ X) (zx : z ≠ x) (zy : z ≠ y) : G.Adj x z ∨ G.Adj y z := by
  by_contra! k
  have c := i {z,x,y}
    (insert_subset_iff.mpr ⟨hz,insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩⟩)
    (indep_insert (indep_insert (by simp) (by simpa))
      (by simp [show ¬G.Adj z x from mt Adj.symm k.1, show ¬G.Adj z y from mt Adj.symm k.2]))
  simp [ne,zx,zy] at c
lemma has_gap (k : CliqueCap G X t) (sub : A ⊆ X) (h : t < A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬G.Adj x y := by
  by_contra! no
  exact h.not_ge (k _ sub (fun _ hx _ hy ne => no _ hx _ hy ne))
lemma deg_bound (G : SimpleGraph V) (A : Finset V) (x : V) :
    deg G A x ≤ A.card := card_le_card (filter_subset ..)
lemma cnt_erase (G : SimpleGraph V) (B : Finset V) (hx : x ∈ A) :
    cnt G (A.erase x) B + deg G B x = cnt G A B := sum_erase_add _ _ hx
lemma deg_nonadj_erase (h : ¬G.Adj x y) (A : Finset V) :
    deg G (A.erase y) x = deg G A x := by
  unfold deg
  congr 1
  ext z
  simp only [mem_filter, mem_erase]
  exact ⟨fun e => ⟨e.1.2,e.2⟩,fun e => ⟨⟨fun hc => h (hc ▸ e.2),e.1⟩,e.2⟩⟩
lemma deg_paired (C : IndepCap G X 2) (ha : A ⊆ X)
    (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) (h : ¬G.Adj x y) :
    (X \ A).card ≤ deg G (X \ A) x + deg G (X \ A) y := by
  have sub : X \ A ⊆ ((X \ A).filter (G.Adj x)) ∪ ((X \ A).filter (G.Adj y)) := by
    intro z hz
    obtain ⟨m,n⟩ := mem_sdiff.mp hz
    have u := unique_triangle C (ha hx) (ha hy) ne h m
      (fun e => n (e.symm ▸ hx)) (fun e => n (e.symm ▸ hy))
    simp only [mem_union,mem_filter,hz,true_and]
    exact u
  exact (card_le_card sub).trans (card_union_le _ _)
lemma pair_cut (ha : A ⊆ X) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) (h : ¬G.Adj x y)
    (sz : A.card = d+1) (low : ∀ v ∈ A, d ≤ deg G X v) :
    mass G (X \ A) + d*(d+1) + 2*(deg G (X \ A) x + deg G (X \ A) y) ≤
      mass G X + 2 := by
  have hm := part_cnt G ha
  let R := (A.erase x).erase y
  have hy' : y ∈ A.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  have r : R.card + 1 = d := by
    have c := card_erase_add_one hx
    have e := card_erase_add_one hy'
    unfold R
    omega
  have eq : mass G A = mass G R + 2*deg G A y + 2*deg G A x := by
    rw [mass_erase G hx, mass_erase G hy', deg_nonadj_erase (mt Adj.symm h)]
  have bound := mass_compl G R
  have bill : cnt G R X + deg G X y + deg G X x = cnt G A X := by
    rw [show R = _ from rfl, cnt_erase G X hy', cnt_erase G X hx]
  have lo := cnt_sum G R X d
    (fun _ hv => low _ (mem_of_mem_erase (mem_of_mem_erase hv)))
  have ddx := deg_split G ha x
  have ddy := deg_split G ha y
  rw [← r] at lo ⊢
  linarith only [hm, eq, bill, lo, ddx, ddy, bound, Nat.zero_le (mass Gᶜ R)]
lemma complete_floor (G : SimpleGraph V) (d : ℕ) (sub : A ⊆ X) (sz : A.card = d+1)
    (low : ∀ v ∈ A, d ≤ deg G X v) : mass G (X \ A) + d*(d+1) ≤ mass G X := by
  have h := cnt_sum G A X d low
  have e := part_cnt G sub
  have b := mass_compl G A
  rw [sz] at h b
  linarith only [h,e,b,Nat.zero_le (mass Gᶜ A)]
lemma cap_two_floor (ht : 2 ≤ t) (i : IndepCap G X 2) (c : CliqueCap G X t)
    (n : X.card = 2*t+1) : 2*t*(t-1)+4*t ≤ mass G X + 2 := by
  obtain ⟨u,hu,hmin⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  have lo := cap2_deg i c hu
  have e : t-1+1=t := by omega
  by_cases h : t+1 ≤ deg G X u
  · have b : X.card*(t+1) ≤ mass G X := cnt_sum G X X _ fun v hv => h.trans (hmin v hv)
    rw [n] at b
    nlinarith only [b,congrArg (fun a => 2*t*a) e,ht]
  have eq : deg G X u = t := by omega
  have sub := block_subset G hu
  have len := (block_card G X u).trans (congrArg (· + 1) eq)
  have tail : (X \ block G X u).card = t := by
    have f := card_sdiff_add_card_eq_card sub
    omega
  obtain ⟨x,hx,y,hy,ne,miss⟩ := has_gap c sub (by omega)
  have b := pair_cut sub hx hy ne miss len (fun v hv => eq ▸ hmin v (sub hv))
  have xtra := deg_paired i sub hx hy ne miss
  have m := clique_mass (i.delete_block hu).one_clique
  rw [tail] at m xtra
  linarith only [b,m,xtra,congrArg (fun a => 2*t*a) e]
lemma exists_top_degree (i : IndepCap G X s) (ht : 1 ≤ t) (n : s*t < X.card) :
    ∃ v ∈ X, t ≤ deg G X v := by
  by_contra! h
  have ub : mass G X ≤ X.card*(t-1) := cnt_ub G _ _ _ fun v hv => Nat.le_sub_one_of_lt (h v hv)
  have e : t-1+1=t := by omega
  have b := floor_mass i t
  nlinarith only [ub,b,congrArg (fun a => X.card*a) e,Nat.mul_lt_mul_of_pos_right n
    (show 0 < t+1 by omega)]
lemma trim_cap (ht : 1 ≤ t) (i : IndepCap G X s) (n : s*t+1 ≤ X.card) :
    ∃ Y ⊆ X, Y.card = s*t+1 ∧ mass G Y + 2*t*(X.card-(s*t+1)) ≤ mass G X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases n.eq_or_lt with hn|hn
    · exact ⟨X,Subset.rfl,hn.symm,by simp [hn]⟩
    obtain ⟨v,hv,lo⟩ := exists_top_degree i ht (by omega : s*t < X.card)
    have h := card_erase_add_one hv
    obtain ⟨Y,sub,sz,e⟩ := ih (X.erase v) (erase_ssubset hv) (i.mono (erase_subset _ _)) (by omega)
    refine ⟨Y,sub.trans (erase_subset _ _),sz,?_⟩
    have a : X.card-(s*t+1)=(X.erase v).card-(s*t+1)+1 := by omega
    rw [a,mass_erase G hv]
    linarith only [e,lo]
lemma product_floor (hs : 2 ≤ s) (ht : 2 ≤ t) (i : IndepCap G X s) (c : CliqueCap G X t)
    (n : X.card = s*t+1) : s*t*(t-1)+4*t ≤ mass G X + 2 := by
  induction s,hs using Nat.le_induction generalizing X with
  | base => exact cap_two_floor ht i c n
  | succ s hs ih =>
    obtain ⟨u,hu,low⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
    have eq : t-1+1=t := by omega
    by_cases h : t ≤ deg G X u
    · have m : X.card*t ≤ mass G X := cnt_sum G X X _ fun v hv => h.trans (low v hv)
      rw [n] at m
      nlinarith only [m, Nat.mul_le_mul_right t hs,
        congrArg (fun z => (s+1)*t*z) eq]
    have sub := block_subset G hu
    have b := card_sdiff_add_card_eq_card sub
    rw [block_card,n,Nat.succ_mul] at b
    have step := i.delete_block hu
    obtain ⟨Y,sy,ny,m⟩ := trim_cap (t := t) (by omega) step (by omega)
    have l := ih (step.mono sy) (c.mono (sy.trans sdiff_subset)) ny
    have a := complete_floor G (deg G X u) sub (block_card ..) (fun x hx => low x (sub hx))
    let k := (X \ block G X u).card - (s*t+1)
    have e : k + deg G X u + 1 = t := by unfold k; omega
    change mass G Y + 2*t*k ≤ _ at m
    change (s+1)*t*(t-1)+4*t ≤ _
    have gain : t*(t-1) ≤ (deg G X u)*(deg G X u+1)+2*t*k := by
      have e' : k + deg G X u = t-1 := by omega
      rw [← e',← e]
      nlinarith
    linarith only [gain, l, m, a]
lemma Palette.other_budget (C : Palette G r) (ht : 2 ≤ t) (i : IndepCap G X t)
    (n : X.card = t*r+1) :
    mass G X + X.card + (r-1)*(r*t*(t-1)+4*t) ≤ X.card^2 + (r-1)*2 := by
  obtain ⟨color,j,no,rfl⟩ := C.realized
  have lower (k : Fin r) (hk : k ∈ univ.erase j) :
      r*t*(t-1)+4*t ≤ 2*((targetGraph color k).induce (X:Set V)).edgeFinset.card + 2 := by
    have h : CliqueCap (targetGraph color k) X t := by
      intro A ha cl
      apply i A ha
      intro x hx y hy ne a
      obtain ⟨_,p⟩ := cl hx hy ne
      obtain ⟨_,q⟩ := a
      exact (mem_erase.mp hk).1 (p.symm.trans q)
    rw [← mass_eq]
    exact product_floor (by have := C.hr; omega) ht
      ((palette_of_no color k C.hr no).cap X) h (by rw [n, mul_comm])
  have bill := sum_le_sum lower
  rw [sum_const, sum_add_distrib, ← mul_sum (a := 2), sum_other_colors, sum_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at bill
  simp only [smul_eq_mul] at bill
  have eq : 2*((targetGraph color j)ᶜ.induce (X:Set V)).edgeFinset.card =
      mass (targetGraph color j)ᶜ X := by
    rw [mass_eq]
    congr 2
    ext e
    simp
  rw [eq] at bill
  have part := mass_compl (targetGraph color j) X
  omega
open Davis617
lemma akp_energy {W : Type} [Fintype W] (G : SimpleGraph W) (hr : 0 < r)
    (cap : ∀ I : Finset W, G.IsIndepSet (I : Set W) → I.card ≤ s)
    (no : ∀ S : Finset W, r ≤ S.card → ¬G.IsClique (S : Set W))
    (b : W → ℝ) (hb : b ∈ Set.Icc (0 : W → ℝ) 1) :
    2*energy G r b ≤ (r:ℝ)^2*s := by
  let R : ℝ := r
  have hp : 0 < R := by unfold R; exact_mod_cast hr
  have cont : Continuous (energy G R) := by
    unfold energy crossTerm
    refine Continuous.sub (by fun_prop) ?_
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    split <;> fun_prop
  obtain ⟨w, hw, best⟩ := isCompact_Icc.exists_isMaxOn ⟨b,hb⟩ cont.continuousOn
  have stat (i : W) (pos : 0 < w i) : R*w i + nbr G w i = R := by
    have non : 0 ≤ nbr G w i := sum_nonneg fun j _ => by
      split
      · exact hw.1 j
      · exact le_rfl
    let u := max 0 (1 - nbr G w i / R)
    have hu : u ≤ 1 := max_le zero_le_one (sub_le_self _ (div_nonneg non hp.le))
    have inside : changeAt w i (u-w i) ∈ Set.Icc (0 : W → ℝ) 1 := by
      constructor
      · intro j
        change 0 ≤ changeAt w i (u-w i) j
        by_cases hij : i = j
        · subst j; simp [changeAt,u]
        · simpa [changeAt,hij] using (show 0 ≤ w j from hw.1 j)
      · intro j
        change changeAt w i (u-w i) j ≤ 1
        by_cases hij : i = j
        · subst j; simpa [changeAt] using hu
        · simpa [changeAt,hij] using (show w j ≤ 1 from hw.2 j)
    have h : energy G R (changeAt w i (u-w i)) - energy G R w ≤ 0 := sub_nonpos.mpr (best inside)
    rw [energyChange] at h
    rcases le_total (1 - nbr G w i/R) 0 with ha|ha
    · have hz : u = 0 := max_eq_left ha
      have hq := (le_div_iff₀ hp).mp (show 1 ≤ nbr G w i/R by linarith)
      rw [hz] at h
      nlinarith only [h,mul_pos hp (sq_pos_of_pos pos),
        mul_le_mul_of_nonneg_left hq pos.le]
    · have hz : R*u = R - nbr G w i := by
        dsimp [u]; rw [max_eq_right ha]; field_simp
      have eq : u = w i := by
        by_contra hne
        nlinarith only [h,congrArg (fun v => v * (u-w i)) hz,
          mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
      rw [eq] at hz
      linarith
  have non : ∀ i, 0 ≤ w i := hw.1
  have idx (i : W) : w i * (R*w i + nbr G w i) = R*w i := by
    rcases (show 0 ≤ w i from hw.1 i).eq_or_lt with h|h
    · simp [← h]
    · rw [stat i h, mul_comm]
  have ew : energy G R w = R * ∑ i, w i := by
    unfold energy crossTerm
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    have q := idx i
    unfold nbr at q
    rw [mul_add,mul_sum] at q
    simp only [mul_ite,mul_zero] at q
    linarith
  obtain ⟨I,ind,supp,cover,pw⟩ := centers G w
  have count := sum_le_sum (s := (univ : Finset W))
    (fun x _ => double_cover G w non I cover (fun i hi => (pw i hi).2) x)
  rw [← mul_sum,sum_comm (s := univ) (t := I)] at count
  have bill (i : W) (hi : i ∈ I) :
      (∑ x, ((if touch G i x then w x else 0) +
        if x ∈ privateTo G w I i then w i else 0)) ≤ r := by
    have part : (∑ x, if touch G i x then w x else 0) = w i + nbr G w i := by
      calc
        _ = ∑ x, ((if i = x then w x else 0) + if G.Adj i x then w x else 0) := by
          apply sum_congr rfl
          intro x _
          by_cases h : i = x
          · subst x; simp [touch]
          · simp [touch,h]
        _ = _ := by simp [sum_add_distrib,nbr]
    have card : (privateTo G w I i).card < r := lt_of_not_ge fun h => no _ h (pw i hi).1
    have h : ((privateTo G w I i).card:ℝ)+1 ≤ r := by exact_mod_cast card
    rw [sum_add_distrib,part,← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    linarith only [stat i (supp i hi),mul_le_mul_of_nonneg_right h (non i)]
  have cost := count.trans (sum_le_sum bill)
  rw [sum_const,nsmul_eq_mul] at cost
  have ci : (I.card:ℝ) ≤ s := by exact_mod_cast cap I ind
  have hh : energy G R b ≤ R * ∑ i, w i := (best hb).trans_eq ew
  dsimp [R] at *
  linarith only [hh,mul_le_mul_of_nonneg_left cost hp.le,
    mul_le_mul_of_nonneg_left ci (sq_nonneg (r:ℝ))]
lemma akp_quadratic {W : Type} [Fintype W] (G : SimpleGraph W) (hr : 0 < r)
    (cap : ∀ I : Finset W, G.IsIndepSet (I : Set W) → I.card ≤ s)
    (no : ∀ S : Finset W, r ≤ S.card → ¬G.IsClique (S : Set W)) :
    2*(Fintype.card W)^2 ≤ s*(r*Fintype.card W + 2*G.edgeFinset.card) := by
  by_cases empty : Fintype.card W = 0
  · simp [empty]
  let R : ℝ := r
  let n : ℝ := Fintype.card W
  let m : ℝ := 2*(G.edgeFinset.card:ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Nat.pos_of_ne_zero empty
  have hm : 0 ≤ m := by unfold m; positivity
  have hp : 0 < R := by unfold R; exact_mod_cast hr
  have hd : 0 < R*n+m := by positivity
  let x := R*n/(R*n+m)
  let b : W → ℝ := fun _ => x
  have hb : b ∈ Set.Icc (0 : W → ℝ) 1 :=
    ⟨fun i => show 0 ≤ x by unfold x; positivity,
     fun i => show x ≤ 1 from (div_le_one hd).mpr (by linarith)⟩
  have eb : crossTerm G b b = m*x^2 := by
    have h : crossTerm G b b = ∑ i, (G.degree i:ℝ)*x^2 := by
      apply sum_congr rfl
      intro i _
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
        ← sum_boole, sum_mul]
      exact sum_congr rfl fun j _ => by split <;> simp [b,pow_two]
    rw [h,← sum_mul,← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    simp [m]
  have h := akp_energy G hr cap no b hb
  change 2 * energy G R b ≤ R^2*s at h
  unfold energy at h
  rw [eb] at h
  have hc : (∑ i, R * (2*b i - (b i)^2)) = ∑ _ : W, R * (2*x-x^2) := rfl
  rw [hc,sum_const,card_univ,nsmul_eq_mul] at h
  have hh : n * (R * (2*x-x^2)) - m*x^2 = R^2*n^2/(R*n+m) := by
    unfold x
    field_simp
    ring
  rw [show (Fintype.card W:ℝ) = n from rfl,hh,← mul_div_assoc] at h
  have u : 2*n^2 ≤ (s:ℝ)*(R*n+m) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linarith only [(div_le_iff₀ hd).mp h]
  dsimp [R,n,m] at u
  exact_mod_cast u
lemma akp (hr : 2 ≤ r) (i : IndepCap G X s) (c : CliqueCap G X (r-1)) :
    2*X.card^2 ≤ s*(r*X.card + mass G X) := by
  let emb : X ↪ V := Function.Embedding.subtype _
  have sub (S : Finset X) : S.map emb ⊆ X := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := mem_map.mp hv
    exact w.property
  have cap (S : Finset X) (ind : (G.induce (X:Set V)).IsIndepSet (S:Set X)) :
      S.card ≤ s := by
    rw [← card_map (f := emb) (s := S)]
    apply i _ (sub _)
    intro v hv w hw ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
    exact ind ha hb (fun h => ne (congrArg emb h))
  have cl (S : Finset X) (n : r ≤ S.card) (a : (G.induce (X:Set V)).IsClique (S:Set X)) :
      False := by
    have b := c _ (sub S) (by
      intro v hv w hw ne
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
      exact a hx hy (fun h => ne (congrArg emb h)))
    rw [card_map] at b
    omega
  rw [mass_eq, ← Fintype.card_coe (s := X)]
  exact akp_quadratic (G.induce (X:Set V)) (by omega) cap cl
lemma akp_at (hr : 2 ≤ r) (i : IndepCap G X s) (c : CliqueCap G X (r-1))
    (n : X.card = s*r) : r*X.card ≤ mass G X := by
  have b := akp hr i c
  rw [n] at b ⊢
  by_cases e : s = 0
  · simp [e]
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero e)
  linarith only [b]
lemma akp_over (hr : 2 ≤ r) (i : IndepCap G X s) (c : CliqueCap G X (r-1))
    (n : X.card = s*r+1) : r*X.card+2*r < mass G X := by
  have b := akp hr i c
  rw [n] at b ⊢
  by_contra! le
  linarith only [b,Nat.mul_le_mul_left s le]
lemma Palette.cap_three (C : Palette G r) (hr : 4 ≤ r) (h : IndepCap G X 3) :
    X.card ≤ 3*r := by
  by_contra! big
  obtain ⟨Y,sy,n⟩ := X.exists_subset_card_eq (show 3*r+1 ≤ X.card by omega)
  have u := h.mono sy
  have no : ¬∃ A ⊆ Y, A.card = r ∧ G.IsClique (A:Set V) := by
    rintro ⟨A,ha,sz,cl⟩
    have b := C.cap_two (C.delete_line u (by omega) ha cl sz)
    have e := card_sdiff_add_card_eq_card ha
    omega
  have lo := akp_over (by omega) u (drop_clique (C.cl Y) no) n
  have hi := C.other_budget (by decide) u n
  rw [n] at lo hi
  have e : r-1+1 = r := by omega
  norm_num at hi
  nlinarith only [hi,lo,e,congrArg (fun a => r*a) e,hr]
lemma Palette.line_of_low (C : Palette G r) (i : IndepCap G X s)
    (n : X.card = s*r+1) (b : mass G X ≤ r*X.card + 2*r) :
    ∃ A ⊆ X, A.card = r ∧ G.IsClique (A:Set V) := by
  by_contra h
  exact (akp_over (by have := C.hr; omega) i (drop_clique (C.cl X) h) n).not_ge b
lemma Palette.trim_line (C : Palette G r) (i : IndepCap G X (s+1))
    (n : X.card = (s+1)*r+1) (hs : s+1 < r) (b : mass G X ≤ r*X.card + t)
    (le : t ≤ 2*r) :
    ∃ Y ⊆ X, Y.card = s*r+1 ∧ IndepCap G Y s ∧ mass G Y ≤ r*Y.card+(t+r) := by
  obtain ⟨A,ha,sz,cl⟩ := C.line_of_low i n (by omega)
  have c := card_sdiff_add_card_eq_card ha
  rw [Nat.succ_mul] at n
  refine ⟨X \ A,sdiff_subset,by omega,C.delete_line i hs ha cl sz,?_⟩
  have h := clique_mass cl
  rw [sz] at h c
  rw [split_mass G ha] at b
  linarith only [b,h,congrArg (fun a => r*a) c, Nat.zero_le (cnt G (X \ A) A)]
lemma Palette.reduce_three (C : Palette G r) (hr : 5 ≤ r) (n : U.card = r^2+1)
    (budget : mass G U ≤ r*U.card) (ha : A ⊆ U) (cl : G.IsClique (A:Set V))
    (sz : A.card = r) :
    ∃ Y ⊆ U, Y.card = (r-3)*r+1 ∧ IndepCap G Y (r-3) ∧ mass G Y ≤ r*Y.card+3*r := by
  have c := C.sparse_line n budget ha cl sz
  have e := card_sdiff_add_card_eq_card ha
  rw [sz] at e
  have m := clique_mass cl
  rw [sz] at m
  have b : mass G (U \ A) ≤ r*(U \ A).card+r := by
    rw [split_mass G ha] at budget
    linarith only [budget,m,congrArg (fun a => r*a) e, Nat.zero_le (cnt G (U \ A) A)]
  have l : r-2+1+1=r := by omega
  have len : (U \ A).card = (r-2+1)*r+1 := by
    linarith only [n,e,congrArg (fun a => a*r) l]
  rw [show r-1=r-2+1 by omega] at c
  obtain ⟨W,sw,nw,cw,bw⟩ := C.trim_line c len (by omega) b (by omega)
  rw [show r-2 = r-3+1 by omega] at nw cw
  obtain ⟨Y,sy,ny,cy,by'⟩ := C.trim_line cw nw (by omega) bw (by omega)
  exact ⟨Y,sy.trans (sw.trans sdiff_subset),ny,cy,by omega⟩
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d : ℕ} {x y : V}
def PairBound (G : SimpleGraph V) (X : Finset V) (t : ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬G.Adj x y → ∀ Y ⊆ X,
    (∀ z ∈ Y, z ≠ x ∧ z ≠ y ∧ ¬G.Adj x z ∧ ¬G.Adj y z) → Y.card ≤ t
lemma IndepCap.pair_bound (c : IndepCap G X (s+2))
    (h : ∀ Y ⊆ X, IndepCap G Y s → Y.card ≤ t) : PairBound G X t := by
  intro x hx y hy ne a Y sy free
  apply h Y sy
  have ni : G.IsIndepSet (↑({x,y} : Finset V) : Set V) := indep_insert (by simp) (by simpa)
  apply c.delete_set (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩) ni
  · intro z hz
    obtain ⟨x',y',_⟩ := free z hz
    exact mem_sdiff.mpr ⟨sy hz,by simp [x',y']⟩
  · intro z hz v hv
    obtain ⟨_,_,p,q⟩ := free z hz
    rcases mem_insert.mp hv with rfl|hv'
    · exact mt Adj.symm p
    · obtain rfl := mem_singleton.mp hv'
      exact mt Adj.symm q
  · simp [ne,add_comm]
lemma PairBound.contact (c : PairBound G X t) (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) (a : ¬G.Adj x y) (sy : Y ⊆ X) :
    Y.card ≤ t + (block G Y x ∩ Y).card + (block G Y y ∩ Y).card := by
  let Z := (Y \ (block G Y x ∩ Y)) \ (block G Y y ∩ Y)
  have f : Z.card ≤ t := by
    apply c x hx y hy ne a Z ((sdiff_subset.trans sdiff_subset).trans sy)
    intro z hz
    obtain ⟨u,v⟩ := mem_sdiff.mp hz
    obtain ⟨m,w⟩ := mem_sdiff.mp u
    have fx := block_free G (show z ∈ Y \ block G Y x from
      mem_sdiff.mpr ⟨m,fun e => w (mem_inter.mpr ⟨e,m⟩)⟩)
    have fy := block_free G (show z ∈ Y \ block G Y y from
      mem_sdiff.mpr ⟨m,fun e => v (mem_inter.mpr ⟨e,m⟩)⟩)
    exact ⟨fx.1,fy.1,fx.2,fy.2⟩
  have l := card_le_card_sdiff_add_card (s := Y) (t := block G Y x ∩ Y)
  have k := card_le_card_sdiff_add_card (s := Y \ (block G Y x ∩ Y)) (t := block G Y y ∩ Y)
  unfold Z at f
  omega
lemma PairBound.inside (c : PairBound G X t) (sub : Y ⊆ X)
    (hx : x ∈ Y) (hy : y ∈ Y) (ne : x ≠ y) (a : ¬G.Adj x y) :
    Y.card ≤ t + (deg G Y x + 1) + (deg G Y y + 1) := by
  have l := c.contact (sub hx) (sub hy) ne a sub
  rw [inter_eq_left.mpr (block_subset G hx), inter_eq_left.mpr (block_subset G hy),
    block_card,block_card] at l
  exact l
lemma PairBound.outside (c : PairBound G X t) (ha : A ⊆ X)
    (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) (a : ¬G.Adj x y) :
    (X \ A).card ≤ t + deg G (X \ A) x + deg G (X \ A) y := by
  have l := c.contact (ha hx) (ha hy) ne a (sdiff_subset (t := A))
  have step (v : V) (hv : v ∈ A) : block G (X \ A) v ∩ (X \ A) = (X \ A).filter (G.Adj v) := by
    ext z
    simp only [block,mem_inter,mem_insert,mem_filter]
    constructor
    · rintro ⟨h,h'⟩
      exact h.resolve_left fun e => (mem_sdiff.mp h').2 (e.symm ▸ hv)
    · exact fun e => ⟨.inr e,e.1⟩
  rw [step _ hx,step _ hy] at l
  exact l
lemma cut_identity (G : SimpleGraph V) (ha : A ⊆ X) (hb : B ⊆ A) :
    mass G (X \ A) + 2*cnt G (A \ B) X + mass G B + 2*cnt G B (X \ A) =
      mass G X + mass G (A \ B) := by
  have h := part_cnt G ha
  have e := split_mass G hb
  rw [symm_cnt G (A \ B) B] at e
  have a := cnt_sdiff (G := G) hb X
  have b := cnt_right G ha B
  have d := cnt_right G hb B
  unfold mass at *
  omega
def Mix (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ (w : V → ℕ) (b p : ℕ), (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬G.Adj x y →
    b ≤ w x + w y + p) → A.card*b ≤ 2*∑ x ∈ A, w x + A.card*p
lemma mix_pair (ne : x ≠ y) (h : ¬G.Adj x y) : Mix G {x,y} := by
  intro w b p h'
  have := h' x (by simp) y (by simp) ne h
  simp [ne]
  omega
lemma Mix.join (m : Mix G A) (n : Mix G B) (dis : Disjoint A B) : Mix G (A ∪ B) := by
  intro w b p h
  have l := m w b p (fun x hx y hy => h x (mem_union_left _ hx) y (mem_union_left _ hy))
  have u := n w b p (fun x hx y hy => h x (mem_union_right _ hx) y (mem_union_right _ hy))
  rw [card_union_of_disjoint dis, sum_union dis,mul_add,add_mul,add_mul]
  omega
lemma mix_charge (c : PairBound G X t) (ha : A ⊆ X) (hb : B ⊆ A) (m : Mix G B) :
    B.card*(2*(X \ A).card+B.card) ≤
      2*(mass G B + 2*cnt G B (X \ A)) + B.card*(2*t+2) := by
  let T := X \ A
  let w (x : V) := deg G B x + 2*deg G T x
  have dis : Disjoint T B := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hx).2 (hb hy))
  have side : T ∪ B ⊆ X := union_subset sdiff_subset (hb.trans ha)
  have ds (x : V) : deg G (T ∪ B) x = deg G T x + deg G B x := by
    unfold deg
    rw [filter_union, card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]
  have lo (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B) (ne : x ≠ y) (h : ¬G.Adj x y) :
      2*T.card + B.card ≤ w x + w y + (2*t+2) := by
    have p := c.inside side (mem_union_right T hx) (mem_union_right T hy) ne h
    rw [card_union_of_disjoint dis,ds,ds] at p
    have q := c.outside ha (hb hx) (hb hy) ne h
    unfold w T at *
    omega
  have q := m w _ _ lo
  unfold w at q
  rw [sum_add_distrib, ← mul_sum] at q
  exact q
lemma mix_cut (c : PairBound G X t) (ha : A ⊆ X) (hb : B ⊆ A) (m : Mix G B)
    (sz : A.card = d+1) (low : ∀ v ∈ A, d ≤ deg G X v) :
    2*mass G (X \ A) + 2*d*A.card + 2*B.card*(X \ A).card ≤
      2*mass G X + B.card^2 + 2*B.card*t := by
  have b := mix_charge c ha hb m
  have f := cut_identity G ha hb
  have u := cnt_sum G (A \ B) X d fun _ hv => low _ (mem_sdiff.mp hv).1
  have e := mass_compl G (A \ B)
  have n := card_sdiff_add_card_eq_card hb
  rw [← n] at sz ⊢
  linarith only [b,f,u,e,Nat.zero_le (mass Gᶜ (A \ B)),
    congrArg (fun z => (A \ B).card*z) sz,congrArg (fun z => B.card*z) sz]
def Pack (G : SimpleGraph V) (A : Finset V) (s : ℕ) :=
  ∃ B ⊆ A, B.card = s ∧ Mix G B
lemma pack_two (h : ¬G.IsClique (A:Set V)) : Pack G A 2 := by
  have e : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬G.Adj x y := by
    by_contra! no
    exact h (fun _ hx _ hy ne => no _ hx _ hy ne)
  obtain ⟨x,hx,y,hy,ne,n⟩ := e
  exact ⟨{x,y},insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩,
    by simp [ne],mix_pair ne n⟩
lemma Pack.join (p : Pack G A s) (q : Pack G B t) (dis : Disjoint A B) :
    Pack G (A ∪ B) (s+t) := by
  obtain ⟨C,hc,sz,m⟩ := p
  obtain ⟨D,hd,len,n⟩ := q
  have u := dis.mono hc hd
  exact ⟨C ∪ D,union_subset_union hc hd,by rw [card_union_of_disjoint u,sz,len],m.join n u⟩
lemma Pack.prepend (p : Pack G (A \ B) s) (hb : B ⊆ A) (sz : B.card = t) (m : Mix G B) :
    Pack G A (s+t) := by
  have q : Pack G B t := ⟨B,Subset.rfl,sz,m⟩
  have w := p.join q (sdiff_disjoint)
  rwa [sdiff_union_of_subset hb] at w
lemma deg_to_subset (G : SimpleGraph V) (A B : Finset V) (x : V)
    (h : ∀ z ∈ A, G.Adj x z → z ∈ B) : deg G A x ≤ B.card := by
  apply card_le_card
  intro z hz
  exact h z (mem_filter.mp hz).1 (mem_filter.mp hz).2
lemma has_four (c : CliqueCap G A t) (n : A.card = t+2) (h : 6 < mass Gᶜ A) :
    Pack G A 4 := by
  obtain ⟨x,hx,y,hy,ne,miss⟩ := has_gap c Subset.rfl (by omega)
  let R := (A.erase x).erase y
  have sub : R ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have free (u : V) (hu : u ∈ R) : u ≠ x ∧ u ≠ y :=
    ⟨(mem_erase.mp (mem_of_mem_erase hu)).1,(mem_erase.mp hu).1⟩
  have hy' := mem_erase.mpr ⟨ne.symm,hy⟩
  have r : R.card = t := by
    have a := card_erase_add_one hx
    have b := card_erase_add_one hy'
    unfold R
    omega
  by_cases cl : G.IsClique (R:Set V)
  · have hit (v : V) (hv : v ∈ A) (out : v ∉ R) : ∃ u ∈ R, ¬G.Adj v u := by
      by_contra! no
      have b := c (insert v R) (insert_subset_iff.mpr ⟨hv,sub⟩) (by
        rw [coe_insert]
        exact cl.insert (fun _ hu _ => no _ hu))
      rw [card_insert_of_notMem out,r] at b
      omega
    have xx : x ∉ R := fun e => (free _ e).1 rfl
    have yy : y ∉ R := fun e => (free _ e).2 rfl
    obtain ⟨u,hu,mu⟩ := hit x hx xx
    obtain ⟨v,hv,mv⟩ := hit y hy yy
    by_contra bad
    have uniq (a : V) (ha : a ∈ R) (na : ¬G.Adj x a)
        (b : V) (hb : b ∈ R) (nb : ¬G.Adj y b) : a = b := by
      by_contra e
      apply bad
      have ax := (free a ha).1.symm
      have by' := (free b hb).2.symm
      have d : Disjoint ({x,a}:Finset V) {y,b} := by
        simp [ne.symm,(free b hb).1,(free a ha).2.symm,Ne.symm e]
      refine ⟨{x,a} ∪ {y,b}, union_subset
        (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr (sub ha)⟩)
        (insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr (sub hb)⟩),?_,
        (mix_pair ax na).join (mix_pair by' nb) d⟩
      rw [card_union_of_disjoint d]
      simp [ax,by']
    have dx : deg Gᶜ A x ≤ 2 := by
      have p : deg Gᶜ A x ≤ ({y,v}:Finset V).card := by
        apply deg_to_subset
        intro z mem e
        obtain ⟨xn,edge⟩ := compl_adj .. |>.mp e
        by_cases zy : z = y
        · exact mem_insert.mpr (.inl zy)
        have zr : z ∈ R := mem_erase.mpr ⟨zy,mem_erase.mpr ⟨xn.symm,mem⟩⟩
        exact mem_insert.mpr (.inr (mem_singleton.mpr (uniq _ zr edge _ hv mv)))
      simpa [(free v hv).2.symm] using p
    have dy : deg Gᶜ (A.erase x) y ≤ 1 := by
      have p : deg Gᶜ (A.erase x) y ≤ ({u}:Finset V).card := by
        apply deg_to_subset
        intro a ma ea
        exact mem_singleton.mpr
          (uniq u hu mu a (mem_erase.mpr ⟨ea.ne.symm,ma⟩) (compl_adj .. |>.mp ea).2).symm
      simpa using p
    have eq : mass Gᶜ R = 0 := indep_mass (by simpa)
    rw [mass_erase Gᶜ hx,mass_erase Gᶜ hy',eq] at h
    omega
  · have p := pack_two cl
    have f : R = A \ {x,y} := by ext; simp [R,and_assoc,and_left_comm,and_comm]
    rw [f] at p
    exact p.prepend (t := 2) (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)
      (by simp [ne]) (mix_pair ne miss)
lemma Palette.small_mass (C : Palette G r) (X : Finset V) :
    2*(r-1)*X.card ≤ mass Gᶜ X + 2*(r-1)*r := by
  have a := C.pay X 1
  have b := mass_compl G X
  linarith only [a,b]
lemma Palette.pack_four (C : Palette G r) (hr : 5 ≤ r) (k : CliqueCap G A (r-1))
    (sz : A.card = r+1) : Pack G A 4 := by
  have q := C.small_mass A
  rw [sz] at q
  exact has_four k (by omega) (by linarith only [hr,q,show 4 ≤ r-1 by omega])
lemma four_cost (C : Palette G r) (hr : 5 ≤ r) (k : CliqueCap G X (r-1))
    (c : PairBound G X t) (ha : A ⊆ X) (sz : A.card = r+1)
    (lo : ∀ v ∈ A, r ≤ deg G X v) :
    mass G (X \ A) + r*A.card + 4*(X \ A).card ≤ mass G X + 8 + 4*t := by
  obtain ⟨B,hb,b,m⟩ := C.pack_four hr (k.mono ha) sz
  have p := mix_cut c ha hb m sz lo
  rw [b] at p
  linarith only [p]
lemma two_cost (k : CliqueCap G X (r-1)) (hr : 1 ≤ r)
    (c : PairBound G X t) (ha : A ⊆ X) (sz : A.card = r)
    (lo : ∀ v ∈ A, r-1 ≤ deg G X v) :
    mass G (X \ A) + (r-1)*A.card + 2*(X \ A).card ≤ mass G X + 2 + 2*t := by
  obtain ⟨x,hx,y,hy,ne,h⟩ := has_gap k ha (by omega)
  have p := pair_cut ha hx hy ne h (by omega) lo
  have q := c.outside ha hx hy ne h
  rw [show A.card = r-1+1 by omega]
  omega
lemma four_upper (C : Palette G r) (c : IndepCap G X 4) (n : X.card = 4*r+1) :
    mass G X ≤ r*X.card + r+14 := by
  have h := C.other_budget (by decide) c n
  have e : r-1+1=r := by have := C.hr; omega
  rw [n] at h ⊢
  norm_num at h
  linarith only [h,e,congrArg (fun a => a*r) e]
lemma three_lower (C : Palette G r) (hr : 5 ≤ r) (c : IndepCap G X 3)
    (k : CliqueCap G X (r-1)) (n : X.card = 3*r) : r*X.card+r ≤ mass G X := by
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  have u : X.card*deg G X x ≤ mass G X := cnt_sum G X X _ hmin
  have a := block_subset G hx
  have p := c.delete_block hx
  have q := C.cap_two p
  have m := card_sdiff_add_card_eq_card a
  have l := block_card G X x
  have j : PairBound G X (r-1) := c.pair_bound (fun Y hy i => k Y hy i.one_clique)
  rcases lt_trichotomy (deg G X x) r with hi|hi|hi
  · have e : deg G X x = r-1 := by omega
    have f := two_cost k (by omega) j a (by omega) (fun v hv => e ▸ hmin v (a hv))
    have b := akp_at (by omega) p (k.mono sdiff_subset) (by omega)
    have z : (r-1)*(block G X x).card + (block G X x).card = r*(block G X x).card := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have y : (X \ block G X x).card = 2*r := by omega
    have h : (block G X x).card = r := by omega
    linarith only [f,b,z,y,h,congrArg (fun w => r*w) m,show r-1+1=r by omega]
  · have f := four_cost C hr k j a (by omega) (fun v hv => hi ▸ hmin v (a hv))
    have y : (X \ block G X x).card = 2*(r-1)+1 := by omega
    have b := product_floor (by decide) (by omega) p (k.mono sdiff_subset) y
    have eq : r-1-1+2=r := by omega
    have h : (block G X x).card = r+1 := by omega
    rw [h] at f
    rw [y] at f
    rw [n]
    have e : r-1+1=r := by omega
    nlinarith only [f,b,hr,e,eq,congrArg (fun z => z*(r-1)) eq,
      congrArg (fun z => z*(r-1)) e,congrArg (fun z => z*r) e]
  · have g := Nat.mul_le_mul_left X.card (show r+1 ≤ deg G X x by omega)
    linarith only [u,n,g]
def Limit (G : SimpleGraph V) (X : Finset V) (s t : ℕ) : Prop :=
  ∀ Y ⊆ X, IndepCap G Y s → Y.card ≤ t
lemma Palette.limit_two (C : Palette G r) (X : Finset V) : Limit G X 2 (2*r) :=
  fun _ _ => C.cap_two
lemma Palette.limit_three (C : Palette G r) (hr : 4 ≤ r) (X : Finset V) :
    Limit G X 3 (3*r) := fun _ _ => C.cap_three hr
lemma no_line (C : Palette G r) (c : IndepCap G X (s+1)) (h : s+1 < r)
    (n : X.card = (s+1)*r+1) (l : Limit G X s (s*r)) : CliqueCap G X (r-1) := by
  apply drop_clique (C.cl X)
  rintro ⟨A,ha,sz,cl⟩
  have b := l _ sdiff_subset (C.delete_line c h ha cl sz)
  have e := card_sdiff_add_card_eq_card ha
  rw [Nat.succ_mul] at n
  omega
lemma cost_over (C : Palette G r) (hr : 5 ≤ r) (c : IndepCap G X (s+2))
    (k : CliqueCap G X (r-1)) (n : X.card = (s+2)*r+1)
    (l : Limit G X (s+1) ((s+1)*r)) (j : Limit G X s (s*r))
    (small : mass G X < r*X.card+X.card) :
    ∃ Y ⊆ X, Y.card = (s+1)*r ∧ IndepCap G Y (s+1) ∧
      mass G Y + r*X.card + 4*r ≤ mass G X + r*Y.card + 8 := by
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  have u : X.card*deg G X x ≤ mass G X := cnt_sum G X X _ hmin
  have a := block_subset G hx
  have p := c.delete_block hx
  have q := l _ sdiff_subset p
  have m := card_sdiff_add_card_eq_card a
  have b := block_card G X x
  rw [Nat.succ_mul,Nat.succ_mul] at n
  rw [Nat.succ_mul] at q
  have e : deg G X x = r := by
    by_contra h
    have g := Nat.mul_le_mul_left X.card (show r+1 ≤ deg G X x by omega)
    linarith only [g,small,u]
  have f := four_cost C hr k (c.pair_bound j) a (by omega) (fun v hv => e ▸ hmin v (a hv))
  have eq : (X \ block G X x).card = (s+1)*r := by rw [Nat.succ_mul]; omega
  refine ⟨_,sdiff_subset,eq,p,?_⟩
  linarith only [f,eq,congrArg (fun w => r*w) m]
lemma Palette.cap_four (C : Palette G r) (hr : 7 ≤ r) (i : IndepCap G X 4) :
    X.card ≤ 4*r := by
  by_contra! large
  obtain ⟨Y,sy,n⟩ := X.exists_subset_card_eq (show 4*r+1 ≤ X.card by omega)
  have c := i.mono sy
  have l := C.limit_three (by omega) Y
  have k := no_line C c (by omega) n l
  have u := four_upper C c n
  obtain ⟨Z,z,len,ind,b⟩ := cost_over C (by omega) c k n l (C.limit_two Y) (by omega)
  have a := three_lower C (by omega) ind (k.mono z) len
  omega
structure Candidate (G : SimpleGraph V) (r : ℕ) (X : Finset V) (s : ℕ) : Prop where
  n : X.card = s*r+1
  cap : IndepCap G X s
  pay : mass G X + r*s ≤ r*X.card + r^2
structure Core (G : SimpleGraph V) (r : ℕ) (X : Finset V) (s : ℕ) : Prop
    extends Candidate G r X s where
  pal : Palette G r
  hr : 7 ≤ r
  lo : 5 ≤ s
  hi : s+3 ≤ r
  best : ∀ t < s, ∀ Y : Finset V, ¬Candidate G r Y t
lemma candidate_core (C : Palette G r) (hr : 7 ≤ r) (h : Candidate G r X s)
    (le : s+3 ≤ r) : ∃ (a : ℕ) (Y : Finset V), Core G r Y a := by
  let P := fun t : ℕ => ∃ Y, Candidate G r Y t
  have non : ∃ a, P a := ⟨s,X,h⟩
  let a := Nat.find non
  obtain ⟨Y,b⟩ := Nat.find_spec non
  have l : a ≤ s := Nat.find_min' non ⟨X,h⟩
  change Candidate G r Y a at b
  refine ⟨a,Y,b,C,hr,?_,by omega,?_⟩
  · have c := b.cap
    have n := b.n
    by_contra! sm
    interval_cases a
    · have u : 0 < Y.card := by omega
      obtain ⟨y,hy⟩ := card_pos.mp u
      have e := c {y} (singleton_subset_iff.mpr hy) (by simp)
      simp at e
    · have := C.cl Y Y Subset.rfl c.one_clique
      omega
    · have := C.cap_two c
      omega
    · have := C.cap_three (by omega) c
      omega
    · have := C.cap_four hr c
      omega
  · exact fun t lt Z hz => Nat.find_min non lt ⟨Z,hz⟩
lemma get_core [Fintype V] (hr : 7 ≤ r) (hn : Fintype.card V = r^2+1)
    (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) (no : ¬Witness color) :
    ∃ (G : SimpleGraph V) (a : ℕ) (Y : Finset V), Core G r Y a := by
  obtain ⟨F,D,C,budget,sz,cl⟩ := choose_sparse (by omega) hn color no
  have n : (univ:Finset V).card = r^2+1 := by rw [card_univ,hn]
  rw [← card_univ] at budget
  obtain ⟨Y,_,ny,cy,by'⟩ := C.reduce_three (by omega) n budget (subset_univ D) cl sz
  refine ⟨F,candidate_core C hr (X := Y) (s := r-3) ⟨ny,cy,?_⟩ (by omega)⟩
  linarith only [by',congrArg (fun a => r*a) (show r-3+3=r by omega)]
variable {a b : ℕ}
lemma Core.expensive (M : Core G r X a) (lt : b < a)
    (ha : A ⊆ X) (len : A.card + b*r ≤ a*r)
    (c : IndepCap G (X \ A) b) :
    mass G X + (a-b)*r*(r+1) < mass G (X \ A) + 2*r*A.card := by
  have n := M.n
  have e := card_sdiff_add_card_eq_card ha
  obtain ⟨Y,sub,ny,u⟩ := trim_cap (t := r) (by have := M.hr; omega) c (by omega)
  have hi := M.pay
  have lo : r*Y.card+r^2 < mass G Y+r*b := by
    by_contra! cheap
    exact M.best b lt Y ⟨ny,c.mono sub,cheap⟩
  rw [ny] at lo
  have z : (X \ A).card - (b*r+1) + A.card + b*r = a*r := by omega
  have d := congrArg (fun x => x*r*(r+1)) (show a-b+b=a by omega)
  linarith only [u,lo,hi,d,congrArg (fun x => x*r) z,congrArg (fun x => x*r) n]
lemma Core.mindeg (M : Core G r X a) (hx : x ∈ X) : r ≤ deg G X x := by
  by_contra! cheap
  have c := M.cap
  have lo := M.lo
  rw [show a=a-1+1 by omega] at c
  obtain ⟨y,hy,h⟩ := X.exists_min_image (deg G X) ⟨x,hx⟩
  have sub := block_subset G hy
  have sy := block_card G X y
  have dy : deg G X y < r := (h x hx).trans_lt cheap
  have n : (a-1)*r+r=a*r := by rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have u := M.expensive (by omega) sub (by omega) (c.delete_block hy)
  have f := complete_floor G (deg G X y) sub sy fun v hv => h v (sub hv)
  rw [show a-(a-1)=1 by omega, sy] at u
  nlinarith only [f,u,dy,sq_nonneg ((r:ℤ)-(deg G X y+1))]
lemma Core.limit (M : Core G r X a) (hb : b < a) (ha : a ≤ b+3) :
    Limit G X b (b*r) := by
  intro Y hy c
  by_contra! big
  obtain ⟨Z,hz,nz⟩ := Y.exists_subset_card_eq (show b*r+1 ≤ Y.card by omega)
  let A := X \ Z
  have sub : A ⊆ X := sdiff_subset
  have len := card_sdiff_add_card_eq_card (hz.trans hy)
  have n := M.n
  change A.card + Z.card = X.card at len
  have p : IndepCap G (X \ A) b := by
    apply (c.mono hz).mono
    intro v hv
    obtain ⟨h,h'⟩ := mem_sdiff.mp hv
    exact by_contra fun out => h' (mem_sdiff.mpr ⟨h,out⟩)
  have strict := M.expensive hb sub (by omega) p
  have q := part_cnt G sub
  have d := cnt_sum G A X r fun _ hx => M.mindeg (sub hx)
  have m : A.card = (a-b)*r := by
    have e : (a-b)*r+b*r=a*r := by rw [← add_mul,Nat.sub_add_cancel hb.le]
    omega
  have bad : (a-b)*r*(r+1) < mass G A := by linarith only [strict,q,d]
  have bill := M.pal.pay A (a-b)
  rw [m] at bill
  have l : r-1+1=r := by have := M.hr; omega
  have diff : 1 ≤ a-b := by omega
  have last : a-b ≤ 3 := by omega
  generalize a-b = k at bad bill diff last
  interval_cases k <;> norm_num at bill bad <;>
    linarith only [bad,bill,l,congrArg (fun w => r*w) l,Nat.zero_le r]
lemma Core.cl (M : Core G r X a) : CliqueCap G X (r-1) := by
  have lo := M.lo
  have hi := M.hi
  have c := M.cap
  have n := M.n
  rw [show a=a-1+1 by omega] at c n
  exact no_line M.pal c (by omega) n (M.limit (by omega) (by omega))
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d : ℕ} {x y : V}
open Davis617
variable {a b : ℕ} {i j z : V}
lemma deg_compl (G : SimpleGraph V) (out : x ∉ A) :
    deg G A x + deg Gᶜ A x = A.card := by
  have e := mass_compl G (insert x A)
  rw [mass_insert G out,mass_insert Gᶜ out,card_insert_of_notMem out] at e
  linarith only [e,mass_compl G A]
lemma mass_union (G : SimpleGraph V) (d : Disjoint A B) :
    mass G (A ∪ B) = mass G A + mass G B + 2*cnt G B A := by
  have eq : (A ∪ B) \ A = B := by
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,Finset.disjoint_right.mp d h⟩⟩
  rw [split_mass G (subset_union_left (s₂ := B) (s₁ := A)),eq]
  omega
lemma mass_upper (G : SimpleGraph V) (X : Finset V) : mass G X + X.card ≤ X.card^2 := by
  have h := mass_compl G X
  omega
def row (G : SimpleGraph V) (X I : Finset V) (i : V) : Finset V :=
  X.filter fun x => Davis617.support G I x = {i}
lemma row_sub (G : SimpleGraph V) (X I : Finset V) (i : V) : row G X I i ⊆ X :=
  filter_subset .. 
structure Base (G : SimpleGraph V) (X I : Finset V) : Prop where
  sub : I ⊆ X
  ind : G.IsIndepSet (I:Set V)
  cap : IndepCap G X I.card
lemma Base.row_mem (B : Base G X I) (hi : i ∈ I) : i ∈ row G X I i :=
  mem_filter.mpr ⟨B.sub hi, support_pivot B.ind hi⟩
lemma Base.nbr (B : Base G X I) (hx : x ∈ X) : 1 ≤ (Davis617.support G I x).card := by
  by_cases m : x ∈ I
  · simp [support_pivot B.ind m]
  have n := B.cap.dominates B.sub B.ind rfl (mem_sdiff.mpr ⟨hx,m⟩)
  have l : I.filter (G.Adj x) ⊆ Davis617.support G I x := by
    intro j hj
    obtain ⟨u,v⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨u,.inr v.symm⟩
  exact n.trans (card_le_card l)
def restrictRows (G : SimpleGraph V) (X I J : Finset V) :=
  X.filter fun v => Davis617.support G I v ⊆ J
lemma Base.induced (B : Base G X I) {J : Finset V} (sj : J ⊆ I) :
    IndepCap G (restrictRows G X I J) J.card := by
  apply B.cap.delete_set (sdiff_subset.trans B.sub)
    (I := I \ J) (fun _ hx _ hy => B.ind (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1)
  · intro z hz
    obtain ⟨zx,sz⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨zx,fun h => (mem_sdiff.mp h).2 (sz ?_)⟩
    exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,.inl rfl⟩
  · intro z hz v hv e
    exact (mem_sdiff.mp hv).2 ((mem_filter.mp hz).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,.inr e.symm⟩))
  · exact card_sdiff_add_card_eq_card sj
lemma Base.row_cl (B : Base G X I) (hi : i ∈ I) :
    G.IsClique (row G X I i:Set V) := by
  have c := B.induced (singleton_subset_iff.mpr hi)
  rw [card_singleton] at c
  apply IndepCap.one_clique
  apply c.mono
  intro v hv
  obtain ⟨u,e⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨u,e.subset⟩
def nbrs (G : SimpleGraph V) (A : Finset V) (x : V) := A.filter (G.Adj x)
lemma small_bill (C : Palette G r) (cl : G.IsClique (A:Set V))
    (d : Disjoint A B) (p : A.card + b = r-1) :
    2*(r-1)*B.card + B.card ≤
      2*(r-1)*(b+1) + B.card^2 + 2*cnt Gᶜ B A := by
  have f := C.small_mass (A ∪ B)
  have e : mass Gᶜ A = 0 := indep_mass (by simpa)
  rw [card_union_of_disjoint d, mass_union Gᶜ d, e] at f
  have h : A.card + (b+1)=r := by have := C.hr; omega
  linarith only [f, mass_upper Gᶜ B,congrArg (fun u => u*(r-1)) h]
def solo (G : SimpleGraph V) (X I : Finset V) (x : V) : ℕ :=
  ∑ i ∈ I, if x ∈ row G X I i then 1 else 0
lemma solo_total (G : SimpleGraph V) (X I : Finset V) :
    ∑ x ∈ X, solo G X I x = ∑ i ∈ I, (row G X I i).card := by
  unfold solo
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    simp only [sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr (row_sub G X I i)]
lemma support_total (G : SimpleGraph V) (X I : Finset V) (sub : I ⊆ X) :
    ∑ x ∈ X, (Davis617.support G I x).card = ∑ i ∈ I, (deg G X i + 1) := by
  have eq (x : V) : (Davis617.support G I x).card =
      ∑ i ∈ I, if touch G i x then 1 else 0 := by simp [Davis617.support]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have n : X.filter (touch G i) = block G X i := by
    ext x
    simp only [mem_filter,touch,block,mem_insert]
    by_cases e : i = x
    · subst x; simp [sub hi]
    · simp [e,Ne.symm e]
  rw [sum_boole,n,block_card,Nat.cast_id]
lemma Base.solo_pos (_B : Base G X I) (hx : x ∈ X)
    (one : (Davis617.support G I x).card = 1) : 1 ≤ solo G X I x := by
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  have mem : i ∈ I := (mem_filter.mp
    (show i ∈ Davis617.support G I x by rw [hi]; simp)).1
  have solo' : x ∈ row G X I i := mem_filter.mpr ⟨hx,hi⟩
  have bound := single_le_sum (s := I)
    (f := fun j => if x ∈ row G X I j then 1 else (0:ℕ)) (fun _ _ => Nat.zero_le _) mem
  simpa [solo,solo'] using bound
lemma row_total (B : Base G X I) :
    2*X.card ≤ (∑ i ∈ I, (row G X I i).card) + (∑ i ∈ I, (deg G X i+1)) := by
  have l (x : V) (hx : x ∈ X) : 2 ≤ solo G X I x + (Davis617.support G I x).card := by
    have u := B.nbr hx
    have v := B.solo_pos hx
    by_cases h : (Davis617.support G I x).card = 1
    · have := v h; omega
    omega
  have b := sum_le_sum l
  rw [sum_add_distrib,solo_total,support_total _ _ _ B.sub,sum_const,smul_eq_mul] at b
  rwa [mul_comm]
lemma Core.avoid (M : Core G r X a) (sub : A ⊆ X) (small : A.card ≤ r) :
    ∃ I : Finset V, I ⊆ X \ A ∧ I.card = a ∧ Base G X I := by
  have ok : ¬IndepCap G (X \ A) (a-1) := by
    intro c
    have h := M.lo
    have u := M.limit (b := a-1) (by omega) (by omega) _ sdiff_subset c
    have e := card_sdiff_add_card_eq_card sub
    have n := M.n
    have p : (a-1)*r+r = a*r := by rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
    omega
  unfold IndepCap at ok
  push Not at ok
  obtain ⟨I,si,ind,b⟩ := ok
  have side : I ⊆ X := si.trans sdiff_subset
  have l := M.cap I side ind
  have e : I.card = a := by omega
  exact ⟨I,si,e,side,ind,by rw [e]; exact M.cap⟩
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d : ℕ} {x y : V}
variable {a b : ℕ} {z : V}
lemma cnt_compl (G : SimpleGraph V) (dis : Disjoint A B) :
    cnt G B A + cnt Gᶜ B A = B.card*A.card := by
  have eq := sum_congr (s₁ := B) (s₂ := B) rfl fun v hv =>
    deg_compl G (Finset.disjoint_right.mp dis hv)
  simpa [cnt,sum_add_distrib] using eq
lemma Palette.contacts (C : Palette G r) (dis : Disjoint A B)
    (p : A.card + d = r) :
    2*cnt G B A + B.card + 2*B.card*d ≤
      2*(r-1)*d + mass Gᶜ A + B.card^2 + 2*B.card := by
  have u := C.small_mass (A ∪ B)
  rw [card_union_of_disjoint dis, mass_union _ dis] at u
  have h : r-1+1=r := by have := C.hr; omega
  linarith only [u,cnt_compl G dis,mass_upper Gᶜ B,congrArg (fun w => w*(r-1)) p,
    congrArg (fun w => w*B.card) p,congrArg (fun w => w*B.card) h]
def Few (G : SimpleGraph V) (X : Finset V) (r t : ℕ) :=
  ∀ A ⊆ X, A.card = r → 2*t ≤ mass Gᶜ A
lemma Core.three_missing (M : Core G r X a) (h : 2*a+1 < r) : Few G X r 3 := by
  intro A ha n
  by_contra! bad
  obtain ⟨I,hi,z,b⟩ := M.avoid ha n.le
  have pair (x : V) (hx : x ∈ I) (y : V) (hy : y ∈ I) (ne : x ≠ y) :
      deg G A x + deg G A y ≤ 5 := by
    have d : Disjoint A ({x,y}:Finset V) := by
      apply Finset.disjoint_right.mpr
      intro w hw
      rcases mem_insert.mp hw with rfl|m
      · exact (mem_sdiff.mp (hi hx)).2
      obtain rfl := mem_singleton.mp m
      exact (mem_sdiff.mp (hi hy)).2
    have v := M.pal.contacts d (d := 0) (by omega)
    simp only [cnt,sum_pair ne,card_insert_of_notMem (show x ∉ ({y}:Finset V) by simp [ne]),
      card_singleton,mul_zero] at v
    omega
  have each (x : V) (hx : x ∈ I) : deg G A x ≤ 3 := by
    have out := (mem_sdiff.mp (hi hx)).2
    have v := M.pal.small_mass (insert x A)
    rw [mass_insert _ out,card_insert_of_notMem out,n] at v
    have q := deg_compl G out
    rw [n] at q
    have hr := M.hr
    linarith only [bad,v,q,show r-1+1=r by omega]
  have cntI := M.cap.le_of_cover b.sub b.ind z
    (B := A) (fun _ hv => mem_sdiff.mpr ⟨ha hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
  rw [symm_cnt] at cntI
  by_cases lo : ∀ v ∈ I, deg G A v ≤ 2
  · have := cnt_ub G I A 2 lo
    omega
  push Not at lo
  obtain ⟨x,hx,g⟩ := lo
  have lim := cnt_ub G (I.erase x) A 2 (by
    intro y hy
    obtain ⟨ne,u⟩ := mem_erase.mp hy
    have := pair y u x hx ne
    omega)
  have e := cnt_erase G A hx
  have f := each x hx
  have q := card_erase_add_one hx
  omega
lemma deg_mono (G : SimpleGraph V) (sub : A ⊆ X) (x : V) : deg G A x ≤ deg G X x :=
  card_le_card (filter_subset_filter _ sub)
lemma disjoint_sides (h : B ⊆ X \ A) : Disjoint A B :=
  Finset.disjoint_right.mpr fun _ hb => (mem_sdiff.mp (h hb)).2
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
lemma sparse_sub (lo : ∀ v ∈ X, r ≤ deg G X v) (sy : Y ⊆ X) :
    mass G Y + r*X.card ≤ mass G X + r*Y.card := by
  have a := cnt_sum G (X \ Y) X r (fun _ hv => lo _ (mem_sdiff.mp hv).1)
  have b := cnt_sdiff (G:=G) sy X
  have c := cnt_right G sy Y
  have n := card_sdiff_add_card_eq_card sy
  unfold mass
  linarith only [a,b,c,Nat.zero_le (cnt G Y (X \ Y)),congrArg (fun x => r*x) n]
lemma Core.strict (M : Core G r X a) (lt : b<a) : Limit G X b (b*r) := by
  intro Y sub c
  by_contra! bigger
  obtain ⟨Z,sz,nz⟩ := Y.exists_subset_card_eq (show b*r+1 ≤ Y.card from bigger)
  have lo := sparse_sub (fun _ hx => M.mindeg hx) (sz.trans sub)
  apply M.best b lt Z
  exact ⟨nz,c.mono sz,by linarith only [lo,M.pay,Nat.mul_le_mul_left r lt.le]⟩
lemma deg_self_compl (G : SimpleGraph V) (hx : x ∈ A) :
    deg G A x + deg Gᶜ A x + 1 = A.card := by
  have h := deg_compl G (notMem_erase x A)
  rw [deg_nonadj_erase G.irrefl,deg_nonadj_erase Gᶜ.irrefl] at h
  rw [h,card_erase_add_one hx]
lemma deg_erase_loss (G : SimpleGraph V) (A : Finset V) (x y : V) :
    deg G A y ≤ deg G (A.erase x) y + 1 := by
    refine (deg_to_subset G A (insert x (nbrs G (A.erase x) y)) y ?_).trans (card_insert_le ..)
    intro v hv e
    by_cases l : v = x
    · exact mem_insert.mpr (.inl l)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨l,hv⟩,e⟩)
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
lemma tight_other {color : {e : Sym2 V // ¬e.IsDiag} → Fin r}
    {c k : Fin r} (no : ¬Witness color) (hr : 3 ≤ r)
    (other : k ≠ c) (n : Y.card = r+t)
    (bound : mass (targetGraph color c)ᶜ Y < 2*(r-1)*t+2) :
    mass (targetGraph color k) Y = 2*t := by
  have lo (j : Fin r) (_ : j ∈ univ.erase c) :
      t ≤ ((targetGraph color j).induce (Y:Set V)).edgeFinset.card := by
    have h := caps_of_no_witness color j (by omega) no
    have z := floor_mass (G:=targetGraph color j) (X:=Y) (t:=r) (fun I _ => h.1 I) 1
    rw [mass_eq] at z
    omega
  have eq : 2 * ((targetGraph color c)ᶜ.induce (Y:Set V)).edgeFinset.card =
      mass (targetGraph color c)ᶜ Y := by
    rw [mass_eq]
    congr 2
    ext e
    simp
  have z := sum_le_sum lo
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul,
    sum_other_colors] at z
  have lm : (r-1)*t = ((targetGraph color c)ᶜ.induce (Y:Set V)).edgeFinset.card := by
    rw [mul_assoc] at bound
    omega
  have q := sum_eq_sum_iff_of_le lo |>.mp (by
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul,
      sum_other_colors,lm])
  rw [mass_eq,q k (mem_erase.mpr ⟨other,mem_univ _⟩)]
lemma deg_step (G : SimpleGraph V) (out : y ∉ Y) (x : V) :
    deg G (insert y Y) x = deg G Y x + if G.Adj x y then 1 else 0 := by
  unfold deg
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => out (mem_filter.mp h).1)]
  simp
end
end Local617
end Bounty
namespace Bounty
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
namespace Half
def Bound (G : SimpleGraph V) (X : Finset V) (r a : ℕ) :=
  4*r*X.card + 8*r*a ≤ mass G X + 7*X.card + (3*r^2+5)*a
structure Sink (G : SimpleGraph V) (X : Finset V) (r a : ℕ) : Prop where
  hr : 17 ≤ r
  pal : Palette G r
  cl : CliqueCap G X (r-1)
  cap : IndepCap G X a
  bad : ¬Bound G X r a
  prev : ∀ b < a, ∀ Y ⊆ X, IndepCap G Y b → Bound G Y r b
lemma Sink.cheap (D : Sink G X r a) (sub : A ⊆ X) (drop : s + b = a)
    (dec : IndepCap G (X \ A) b) (pos : 0 < s) :
    2 * cnt G A X + 7*A.card + (3*r^2+5)*s <
      mass G A + 4*r*A.card + 8*r*s := by
  have m := D.prev b (by omega) _ sdiff_subset dec
  have n := D.bad
  unfold Bound at m n
  rw [← drop] at n
  have c := card_sdiff_add_card_eq_card sub
  rw [← c] at n
  linarith only [m,n,part_cnt G sub]
structure Chamber (G : SimpleGraph V) (X : Finset V) (r a : ℕ) (A : Finset V) : Prop
    extends Sink G X r a where
  sub : A ⊆ X
  ne : A.Nonempty
  low : ∀ x ∈ X, A.card ≤ deg G X x + 1
  price : 2 * cnt G A X + 7*A.card + (3*r^2+5) <
      mass G A + 4*r*A.card + 8*r
lemma Sink.pivot (D : Sink G X r a) : ∃ A, Chamber G X r a A := by
  have s : X.Nonempty := by
    by_contra! e
    have n := D.bad
    rw [e] at n
    have h : 8*r ≤ 3*r^2+5 := by nlinarith [D.hr]
    apply n
    simp only [Bound,card_empty,mul_zero,zero_add]
    exact le_trans (Nat.mul_le_mul_right a h) (by omega)
  obtain ⟨x,hx,min⟩ := X.exists_min_image (deg G X) s
  have pos := D.cap {x} (singleton_subset_iff.mpr hx) (by simp)
  rw [card_singleton] at pos
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le pos
  have cap := D.cap
  rw [hb,add_comm] at cap
  have c := D.cheap (block_subset G hx) hb.symm (cap.delete_block hx) (by decide)
  refine ⟨block G X x,D,block_subset G hx,⟨x,mem_insert_self ..⟩,fun y hy => ?_, by simpa using c⟩
  rw [block_card]
  exact Nat.add_le_add_right (min y hy) _
variable {u h j' e : ℕ}
lemma Chamber.mind (D : Chamber G X r a A) (sub : B ⊆ X) :
    B.card * A.card ≤ cnt G B X + B.card := by
  have p := cnt_sum G B X (A.card-1) (fun x hx => by have := D.low x (sub hx); omega)
  have q := card_pos.mpr D.ne
  have z := Nat.sub_add_cancel q
  linarith only [p,congrArg (fun n => B.card*n) z]
lemma Chamber.clash (D : Chamber G X r a A) :
    mass Gᶜ A ≤ cnt G A (X \ A) := by
  have z := cnt_right G D.sub A
  have p := D.mind D.sub
  have e := mass_compl G A
  unfold mass at *
  linarith
lemma Chamber.wide (D : Chamber G X r a A) : r ≤ A.card := by
  have p := D.price
  have h := cnt_right G D.sub A
  have k := mass_compl G A
  have c := D.clash
  unfold mass at *
  by_contra! m
  nlinarith [D.hr]
structure Site (G : SimpleGraph V) (X : Finset V) (r a : ℕ) (A : Finset V)
    (u : ℕ) : Prop extends Chamber G X r a A where
  size : A.card + 1 = r + u
lemma Site.pos (D : Site G X r a A u) : 0 < u := by
  have := D.size
  have := D.wide
  omega
lemma Site.cost (D : Site G X r a A u) :
    2*cnt G A (X \ A) + u*(4+u) < mass Gᶜ A + 2*r*u := by
  have p := D.price
  have h := cnt_right G D.sub A
  have k := mass_compl G A
  have n := congrArg (fun x => x^2) D.size
  have b := congrArg (fun x => r*x) D.size
  unfold mass at *
  linarith only [p,h,k,n,b,D.size]
lemma Site.pair_cut (D : Site G X r a A u) (hx : x ∈ A) (hy : y ∈ A)
    (ne : x ≠ y) (xy : ¬G.Adj x y)
    (sub : A ⊆ B) (big : B ⊆ X) (out : ∀ v ∈ X \ B, ¬G.Adj x v ∧ ¬G.Adj y v)
    (ss : Y ⊆ A) (free : ∀ v ∈ Y, v ≠ x ∧ v ≠ y ∧ ¬G.Adj x v ∧ ¬G.Adj y v) :
    2*cnt G B X + 7*B.card + 2*(3*r^2+5) + 4*r*Y.card <
      mass G B + 4*r*B.card + 16*r + 7*Y.card + mass G Y + 2*cnt G Y (X \ A) := by
  have hI : ({x,y} : Finset V) ⊆ X :=
    insert_subset_iff.mpr ⟨D.sub hx,singleton_subset_iff.mpr (D.sub hy)⟩
  have iI : G.IsIndepSet (↑({x,y} : Finset V) : Set V) := indep_insert (by simp) (by simpa)
  have co : ({x,y} : Finset V).card = 2 := by simp [ne]
  have h := D.cap _ hI iI
  rw [co] at h
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h
  let U := (X \ B) ∪ Y
  have sep : Disjoint (X \ B) Y := disjoint_left.mpr fun v hv hv' =>
    (mem_sdiff.mp hv).2 (sub (ss hv'))
  have su : U ⊆ X := union_subset sdiff_subset (ss.trans D.sub)
  have k (v : V) (hv : v ∈ U) : v ≠ x ∧ v ≠ y ∧ ¬G.Adj x v ∧ ¬G.Adj y v := by
    rcases mem_union.mp hv with c|c
    · exact ⟨fun e => (mem_sdiff.mp c).2 (e.symm ▸ sub hx),
        fun e => (mem_sdiff.mp c).2 (e.symm ▸ sub hy),out v c⟩
    · exact free v c
  have w : IndepCap G U b := by
    apply D.cap.delete_set hI iI
    · intro v hv
      obtain ⟨l,g,_⟩ := k v hv
      exact mem_sdiff.mpr ⟨su hv,by simp [l,g]⟩
    · intro v hv z hz
      obtain ⟨_,_,m,n⟩ := k v hv
      rcases mem_insert.mp hz with rfl | a
      · exact mt Adj.symm m
      obtain rfl := mem_singleton.mp a
      exact mt Adj.symm n
    · omega
  have prev := D.prev b (by omega) _ su w
  have eq : U \ Y = X \ B := by
    rw [show U = _ from rfl,union_sdiff_cancel_right sep]
  have f := split_mass G (show Y ⊆ U from subset_union_right)
  rw [eq,symm_cnt] at f
  have sz : U.card = (X \ B).card + Y.card := card_union_of_disjoint sep
  have go : cnt G Y (X \ B) ≤ cnt G Y (X \ A) :=
    sum_le_sum (fun v _ => deg_mono G (sdiff_subset_sdiff (by rfl) sub) v)
  have n := D.bad
  unfold Bound at prev n
  rw [hb,← card_sdiff_add_card_eq_card big] at n
  linarith only [f,prev,go,n,part_cnt G big,sz,congrArg (fun v => 4*r*v) sz]
lemma Site.exterior (D : Site G X r a A u) (hx : x ∈ A) (hy : y ∈ A)
    (ne : x ≠ y) (xy : ¬G.Adj x y) :
    A.card ≤ deg G (X \ A) x + deg G (X \ A) y + 2 ∧
    ((u = 1 ∨ ∃ z ∈ A, z ≠ x ∧ z ≠ y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧
       deg G (X \ A) z + 2 ≤ A.card) →
       A.card ≤ deg G (X \ A) x + deg G (X \ A) y + 1) := by
  let Q := (X \ A).filter (G.Adj x) ∪ (X \ A).filter (G.Adj y)
  have s : Q ⊆ X \ A := union_subset (filter_subset ..) (filter_subset ..)
  have dis : Disjoint A Q := disjoint_sides s
  let B := A ∪ Q
  have v : A ⊆ B := subset_union_left
  have sb : B ⊆ X := union_subset D.sub (s.trans sdiff_subset)
  have sz : B.card = A.card + Q.card := card_union_of_disjoint dis
  have up : Q.card ≤ deg G (X \ A) x + deg G (X \ A) y := card_union_le ..
  have out (w : V) (hw : w ∈ X \ B) : ¬G.Adj x w ∧ ¬G.Adj y w := by
    have h := mem_sdiff.mp hw
    have q : w ∈ X \ A := mem_sdiff.mpr ⟨h.1,fun m => h.2 (v m)⟩
    exact ⟨fun m => h.2 (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨q,m⟩))),
      fun m => h.2 (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨q,m⟩)))⟩
  have f := D.pair_cut hx hy ne xy v sb out (empty_subset _) (by simp)
  simp only [card_empty,mul_zero,mass,cnt,sum_empty,add_zero] at f
  have z := D.mind sb
  have hr := D.hr
  have n := D.size
  have w := D.wide
  have h : r-1+1=r := by omega
  have p := D.pal.pay B 1
  have q := D.pal.pay B 2
  unfold mass at p q
  unfold cnt at p q z
  rw [sz] at p q z f
  have m : 0 < u := D.pos
  have g := congrArg (fun t => t * (A.card + Q.card)) h
  have l := congrArg (fun t => t * r) h
  by_cases hu : u = 1
  · have eq : A.card = r := by omega
    rw [eq] at p z f g
    suffices r ≤ Q.card + 1 by omega
    by_contra! sm
    have b := Nat.mul_le_mul_left (3*r+Q.card-6) (show Q.card+2≤r by omega)
    have e : 3*r+Q.card-6+6=3*r+Q.card := by omega
    linarith only [p,z,g,l,f,hr,b,e,congrArg (fun t => t*r) e,
      congrArg (fun t => t*Q.card) e]
  have small : A.card ≤ Q.card + 2 := by
    by_contra! hm
    have j := Nat.mul_le_mul_left (A.card+Q.card-5) (show Q.card+3≤A.card by omega)
    have e : A.card + Q.card - 5 + 5 = A.card + Q.card := by omega
    linarith only [q,f,z,g,l,j,congrArg (fun x => Q.card*x) e,
      congrArg (fun x => A.card*x) e, e,show r+1≤A.card by omega]
  refine ⟨by omega,?_⟩
  intro l'
  obtain ⟨i,hi,xx,yy,ni,mi,ec⟩ := l'.resolve_left hu
  have g' := D.pair_cut hx hy ne xy v sb out (singleton_subset_iff.mpr hi)
    (by simpa using And.intro xx (And.intro yy (And.intro ni mi)))
  rw [card_singleton,indep_mass (hi:=show G.IsIndepSet (↑({i} : Finset V) : Set V) by simp),
    show cnt G {i} (X \ A) = _ from sum_singleton _ _] at g'
  unfold mass cnt at g'
  rw [sz] at g'
  by_contra! sm
  have e : A.card = Q.card+2 := by omega
  rw [e] at g' z q g
  have hq : r ≤ Q.card+1 := by omega
  linarith only [z,q,g,l,g',hq,e,ec,hr]
lemma layers (A : Finset V) (f : V → ℕ) (n : ℕ) :
    ∑ i ∈ range n, (A.filter fun x => i < f x).card =
    ∑ x ∈ A, min n (f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,← Nat.cast_id (A.filter fun x => n < f x).card,
      ← sum_boole,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by split <;> omega)
variable {H L : Finset V}
def Covers (G : SimpleGraph V) (H L : Finset V) (e : ℕ) :=
  ∀ T ⊆ H, ∀ U ⊆ L, (∀ x ∈ T, ∀ y ∈ L, ¬G.Adj x y → y ∈ U) → T.card ≤ U.card + e
lemma layers_cost (cov : Covers G H L e) (p v : V → ℕ) (b j m : ℕ)
    (hb : b = m+j)
    (l : ∀ x ∈ H, m ≤ p x)
    (c : ∀ x ∈ H, ∀ y ∈ L, ¬G.Adj x y → b ≤ p x + v y) :
    H.card * b ≤ ∑ x ∈ H, min b (p x) + ∑ y ∈ L, v y + j*e := by
  let f := fun x => b - p x
  have eq : H.card * b = (∑ x ∈ H, min b (p x)) + ∑ x ∈ H, min j (f x) := by
    rw [← sum_add_distrib,← smul_eq_mul,← sum_const]
    exact sum_congr rfl (fun x hx => by have := l x hx; unfold f; omega)
  have t : (∑ i ∈ range j, (H.filter fun x => i < f x).card) ≤
      ∑ i ∈ range j, ((L.filter fun x => i < v x).card+e) := by
    apply sum_le_sum
    intro i _
    apply cov _ (filter_subset ..) _ (filter_subset ..)
    intro x hx y hy a
    have q := c x (mem_filter.mp hx).1 y hy a
    have k : i < b - p x := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨hy,by omega⟩
  rw [sum_add_distrib,layers,layers,sum_const,card_range,smul_eq_mul] at t
  have fin : ∑ y ∈ L, min j (v y) ≤ ∑ y ∈ L, v y :=
    sum_le_sum (fun _ _ => min_le_right ..)
  omega
variable {R : ℕ}
structure Divide (G : SimpleGraph V) (X : Finset V) (r a : ℕ)
    (A : Finset V) (u R : ℕ) (H L : Finset V) : Prop extends Site G X r a A u where
  rad : R+2 = A.card
  high : H ⊆ A
  comp : L = A \ H
  mark : ∀ x ∈ H, R ≤ 2*deg G (X \ A) x
  complete : G.IsClique (L : Set V)
lemma Site.divide (D : Site G X r a A u) : ∃ R H L, Divide G X r a A u R H L := by
  let R := A.card-2
  let H := A.filter (fun x => R ≤ 2*deg G (X \ A) x)
  have e : R+2 = A.card := by have := D.wide; have := D.hr; unfold R; omega
  refine ⟨R,H,A\H,D,e,filter_subset ..,rfl,fun x hx => (mem_filter.mp hx).2,?_⟩
  intro x hx y hy ne
  obtain ⟨u',v⟩ := mem_sdiff.mp (show x ∈ A \ H from hx)
  obtain ⟨w',z⟩ := mem_sdiff.mp (show y ∈ A \ H from hy)
  by_contra bad
  have t := (D.exterior u' w' ne bad).1
  have m : ¬R ≤ 2*deg G (X \ A) x := fun h => v (mem_filter.mpr ⟨u',h⟩)
  have n : ¬R ≤ 2*deg G (X \ A) y := fun h => z (mem_filter.mpr ⟨w',h⟩)
  omega
lemma Divide.lowpart (D : Divide G X r a A u R H L) : L ⊆ A := D.comp ▸ sdiff_subset
lemma Divide.disj (D : Divide G X r a A u R H L) : Disjoint L H := by
  rw [D.comp]; exact sdiff_disjoint
lemma Divide.sizeL (D : Divide G X r a A u R H L) : L.card + H.card = A.card := by
  rw [D.comp]; exact card_sdiff_add_card_eq_card D.high
lemma Divide.order (D : Divide G X r a A u R H L) : u ≤ H.card := by
  have := D.cl _ (D.lowpart.trans D.sub) D.complete
  have := D.sizeL
  have := D.size
  have := D.hr
  omega
lemma Divide.rangeH (D : Divide G X r a A u R H L) : H.card < 4*u := by
  have q : H.card * R ≤ 2 * cnt G H (X \ A) := by
    unfold cnt
    rw [mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum D.mark
  have f := cnt_sdiff (G:=G) D.high (X \ A)
  have g := D.rad
  have k := D.size
  have z := D.cost
  have l := D.clash
  by_contra! big
  have e := Nat.mul_le_mul_right R big
  have up := D.pos
  linarith only [e,z,l,q,f,congrArg (fun x => u*x) g,
    congrArg (fun x => u*x) k,Nat.zero_le (cnt G (A\H) (X \ A)),Nat.mul_le_mul_left u up]
def changeOf (G : SimpleGraph V) (X A : Finset V) (x : V) :=
  deg G (X \ A) x - deg Gᶜ A x
lemma Chamber.change (D : Chamber G X r a A) (hx : x ∈ A) :
    changeOf G X A x + deg Gᶜ A x = deg G (X \ A) x := by
  unfold changeOf
  have := D.low x (D.sub hx)
  have := deg_self_compl G hx
  have := deg_split G D.sub x
  omega
lemma Divide.costH (D : Divide G X r a A u R H L) :
    (∑ x ∈ H, 2 * deg G (X \ A) x) +
    (∑ y ∈ L, 2 * changeOf G X A y) + mass G H + H.card + u*(4+u) <
      H.card^2 + 2*r*u := by
  have z : ∑ y ∈ L, changeOf G X A y + cnt Gᶜ L A = cnt G L (X \ A) := by
    unfold cnt
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun y hy => D.change (D.lowpart hy))
  have f := cnt_sdiff (G:=G) D.high (X \ A)
  have m := split_mass Gᶜ D.high
  have p := cnt_right Gᶜ D.high L
  rw [← D.comp] at f m p
  have v : mass Gᶜ L = 0 := indep_mass (by
    intro x hx y hy ne
    exact fun e => e.2 (D.complete hx hy ne))
  rw [← mul_sum,← mul_sum]
  have u' := mass_compl G H
  have c := D.cost
  unfold mass cnt at *
  linarith only [z,f,m,p,v,u',c]
lemma cover_arith {m n s : ℕ} (hm : 5*m + 2 ≤ 2*r) (hr : 1 ≤ r)
    (tall : s+2 ≤ m)
    (c : 2*(r-1)*m + m ≤ 2*(r-1)*(s+1)+m^2+2*m*n) :
    2*m ≤ 2*n+3*s := by
  by_contra! h
  have a := Nat.mul_le_mul_left m (show m + 2*n + 1 ≤ 3*(m-s-1)+3 by omega)
  have b := Nat.mul_le_mul_right (m-s-1) hm
  have e : m-s-1+(s+1)=m := by omega
  have d : 1 ≤ m-s-1 := by omega
  have q : r-1+1=r := by omega
  linarith only [c,a,b,congrArg (m * ·) e,congrArg (r * ·) e,
    congrArg (m * ·) q,congrArg ((s+1) * ·) q,Nat.mul_le_mul_left m d,e,show 0 < m by omega]
def Exceptional (G : SimpleGraph V) (H L : Finset V) :=
  ∃ T ⊆ H, T.card = 2 ∧ cnt Gᶜ T L = 0
lemma Divide.clean (D : Divide G X r a A u R H L) (sz : u+1=H.card) :
    ¬ Exceptional G H L := by
  rintro ⟨T,st,ct,c⟩
  have hr := D.hr
  have dt := D.disj.mono_right st
  have su : L ∪ T ⊆ A := union_subset D.lowpart (st.trans D.high)
  have n : (L ∪ T).card = r := by
    rw [card_union_of_disjoint dt,ct]
    have := D.sizeL
    have := D.size
    omega
  have m : mass Gᶜ (L ∪ T) = 2 := by
    have u' := split_mass Gᶜ (show L ⊆ L ∪ T from subset_union_left)
    rw [union_comm,union_sdiff_cancel_right dt.symm,c,union_comm] at u'
    have f := clique_mass D.complete
    have l := mass_compl G L
    have a' := mass_compl G T
    rw [ct] at a'
    by_contra b
    have sm : mass Gᶜ (L ∪ T) ≤ 1 := by omega
    have g := D.cl (L ∪ T) (su.trans D.sub)
    apply (show ¬G.IsClique (↑(L ∪ T) : Set V) from fun cl => by have := g cl; omega)
    intro x hx y hy ne
    by_contra no
    have z : mass Gᶜ {x,y} ≤ mass Gᶜ (L ∪ T) :=
      mass_mono _ (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)
    have z' : 1 ≤ deg Gᶜ {x,y} x := deg_le_of_mem (show Gᶜ.Adj x y from ⟨ne,no⟩) (by simp)
    have z'' : 1 ≤ deg Gᶜ {x,y} y := deg_le_of_mem (show Gᶜ.Adj x y from ⟨ne,no⟩).symm (by simp)
    rw [mass,cnt,sum_pair ne] at z
    omega
  have hi (w : V) (hw : w ∈ H \ T) : r-2 ≤ deg G (X \ A) w := by
    obtain ⟨hw',nt⟩ := mem_sdiff.mp hw
    have out : w ∉ L ∪ T := fun e => (mem_union.mp e).elim
      (disjoint_right.mp D.disj hw') nt
    have a' := D.pal.contacts (disjoint_singleton_right.mpr out) (d:=0) (by omega)
    simp only [card_singleton,cnt,sum_singleton,m,mul_zero] at a'
    have l := deg_compl G out
    have g := deg_mono Gᶜ su w
    have p := D.change (D.high hw')
    omega
  have v : R ≤ cnt G T (X \ A) ∧ (u=1 → R < cnt G T (X \ A)) := by
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp ct
    have f : ¬G.Adj x y := by
      intro bad
      have u' := split_mass Gᶜ (show L ⊆ L ∪ {x,y} from subset_union_left)
      rw [union_comm,union_sdiff_cancel_right dt.symm,c,union_comm] at u'
      have l := mass_compl G L
      have g := clique_mass D.complete
      have p : mass Gᶜ {x,y} = 0 := indep_mass (by simpa [ne] using bad)
      omega
    have t := D.exterior (D.high (st (mem_insert_self ..)))
      (D.high (st (mem_insert_of_mem (mem_singleton_self y)))) ne f
    rw [cnt,sum_pair ne]
    have g := D.rad
    exact ⟨by omega,fun h => by have := t.2 (.inl h); omega⟩
  have p := cnt_sum G (H\T) (X\A) _ hi
  have f := cnt_sdiff (G:=G) st (X\A)
  have w := card_sdiff_add_card_eq_card st
  have a' := D.costH
  rw [← mul_sum] at a'
  have z : 2 * cnt G H (X\A) + H.card + u*(4+u) < H.card^2 + 2*r*u := by
    unfold cnt
    omega
  rw [← sz] at z
  have e : (H \ T).card+1=u := by omega
  have o : r-2+2=r := by omega
  have b := D.pos
  have g : R+3=r+u := by have := D.rad; have := D.size; omega
  by_cases u1 : u = 1
  · rw [u1] at z
    have := v.2 u1
    omega
  linarith only [p,f,z,g,e,o,congrArg (· * (r-2)) e,congrArg (u * ·) o,
    show 2≤u by omega,v.1]
lemma Divide.bill (D : Divide G X r a A u R H L) (cov : Covers G H L e)
    (b : ℕ) (rb : R ≤ b)
    (localPay : ∀ x ∈ H, ∀ y ∈ L, ¬ G.Adj x y →
      b ≤ 2 * deg G (X \ A) x + 2 * changeOf G X A y) :
    H.card*b + (∑ x ∈ H, (2*deg G (X \ A) x-b)) + mass G H +
      H.card + u*(4+u) < H.card^2 + 2*r*u + (b-R)*e := by
  let p := fun x => 2 * deg G (X\A) x
  have t := layers_cost cov p (fun y => 2*changeOf G X A y) b (b-R) R
    (by omega) D.mark localPay
  have n : (∑ x ∈ H, min b (p x)) + (∑ x ∈ H, (p x-b)) = ∑ x ∈ H, p x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by omega)
  unfold p at *
  have v := D.costH
  omega
lemma Divide.loss (D : Divide G X r a A u R H L) (hy : y ∈ L) :
    deg Gᶜ A y = deg Gᶜ H y := by
  have z : Gᶜ.IsIndepSet (L : Set V) := by
    intro p hp q hq ne
    exact fun e => e.2 (D.complete hp hq ne)
  have t := deg_split Gᶜ D.high y
  rw [← D.comp,indep_deg z hy,zero_add] at t
  exact t.symm
lemma Divide.point (D : Divide G X r a A u R H L) (hx : x ∈ H)
    (hy : y ∈ L) (xy : ¬ G.Adj x y) :
    R ≤ deg G (X\A) x + changeOf G X A y + H.card := by
  have ne : x ≠ y := fun a => disjoint_right.mp D.disj hx (a.symm ▸ hy)
  have z := (D.exterior (D.high hx) (D.lowpart hy) ne xy).1
  have k := D.change (D.lowpart hy)
  have p := D.loss hy
  have v := deg_bound Gᶜ H y
  have f := D.rad
  omega
lemma charge_arith (_pos : 0 < u) (ratio : 6*u+2 ≤ r)
    (sz : u+s=h) (hr : R+3 = r+u) (t : 2*h ≤ R) (bs : b + 2*h = 2*R)
    (w : h*b + h + u*(4+u) < h^2 + 2*r*u + (b-R)*(3*s/2)) : s=0 := by
  have z : R+ (b-R) = b := by omega
  have g := Nat.div_mul_le_self (3*s) 2
  have high := Nat.mul_le_mul_left (b-R) g
  by_cases a : s=1
  · rw [a] at w sz
    simp only [show 3*1/2=1 by decide,mul_one] at w
    rw [← sz] at w
    linarith only [w,ratio,hr,z,bs,sz,
      congrArg (u * ·) hr,congrArg (u * ·) bs,congrArg (u * ·) sz,_pos]
  by_contra p
  have h2 : 2 ≤ s := by omega
  rw [← sz] at w
  linarith only [w,high,congrArg (s * ·) z,congrArg (u * ·) hr,congrArg (s * ·) hr,
    congrArg (s * ·) bs,congrArg (u * ·) bs,congrArg (s * ·) sz,congrArg (u * ·) sz,
    Nat.mul_le_mul_left s ratio,Nat.mul_le_mul_left u h2,h2]
end Half
end
end Local617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
structure Web (V : Type) where
  link : V → V → Prop
  diag : ∀ x, link x x
  sym : ∀ {x y}, link x y → link y x
variable {G : Web V}
def Web.hit (G : Web V) (x y : V) : ℝ := if G.link x y then 1 else 0
lemma Web.on (h : G.link x y) : G.hit x y = 1 := if_pos h
lemma Web.off (h : ¬G.link x y) : G.hit x y = 0 := if_neg h
lemma Web.self (G : Web V) (x : V) : G.hit x x = 1 := Web.on (G.diag x)
lemma Web.flip (G : Web V) (x y : V) : G.hit x y = G.hit y x := by
  have a : G.link x y ↔ G.link y x := ⟨G.sym,G.sym⟩
  simp only [hit,a]
lemma Web.nn (G : Web V) (x y : V) : 0 ≤ G.hit x y := by
  unfold hit; split <;> norm_num
lemma Web.ub (G : Web V) (x y : V) : G.hit x y ≤ 1 := by
  unfold hit; split <;> norm_num
def Cap (G : Web V) (X : Finset V) (a : ℕ) :=
  ∀ I ⊆ X, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬G.link x y) → I.card ≤ a
def Full (G : Web V) (X : Finset V) :=
  ∀ x ∈ X, ∀ y ∈ X, G.link x y
def rect (G : Web V) (X Y : Finset V) (w v : V → ℝ) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, w i * v j * G.hit i j
def sq (G : Web V) (X : Finset V) (w : V → ℝ) := rect G X X w w
def load (G : Web V) (X : Finset V) (w : V → ℝ) (x : V) :=
  ∑ y ∈ X, w y * G.hit x y
def Nonneg (X : Finset V) (v : V → ℝ) := ∀ x ∈ X, 0 ≤ v x
def Positive (X : Finset V) (w : V → ℝ) := ∀ x ∈ X, 0 < w x
def normCost (X : Finset V) (w v : V → ℝ) := ∑ x ∈ X, (v x)^2 / w x
def Pal (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∀ v : V → ℝ, Nonneg X v → sq G X v ≤
    (1-δ) * normCost X w v + δ * (∑ x ∈ X, l x * v x)^2
def energy (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :=
  sq G X w - 2 * ∑ i ∈ X, w i + a
def lengthCost (X : Finset V) (w l : V → ℝ) :=
  ∑ i ∈ X, w i * (l i-1)
structure System (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) : Prop where
  pos : Positive X w
  len : ∀ i ∈ X, 1 ≤ l i
  cap : Cap G X a
  pal : Pal G X w l δ
lemma Nonneg.mono (h : Nonneg X v) (s : Y ⊆ X) : Nonneg Y v := fun i hi => h i (s hi)
lemma Positive.nn (h : Positive X v) : Nonneg X v := fun i hi => (h i hi).le
lemma Nonneg.sum (h : Nonneg X v) : 0 ≤ ∑ i ∈ X, v i := sum_nonneg h
lemma rect_load (G : Web V) (X Y : Finset V) (w v : V → ℝ) :
    rect G X Y w v = ∑ i ∈ X, w i * load G Y v i := by
  simp only [rect, load, mul_sum, mul_assoc]
lemma rect_sym (G : Web V) (X Y : Finset V) (w v : V → ℝ) :
    rect G X Y w v = rect G Y X v w := by
  unfold rect
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [G.flip i j,mul_comm (w i)]
lemma rect_add (G : Web V) (X Y : Finset V) (w v t : V → ℝ) :
    rect G X Y (w+v) t = rect G X Y w t + rect G X Y v t := by
  simp only [rect_load,Pi.add_apply,add_mul,sum_add_distrib]
lemma sq_add (G : Web V) (X : Finset V) (w v : V → ℝ) :
    sq G X (w+v) = sq G X w + 2 * rect G X X w v + sq G X v := by
  unfold sq
  rw [rect_add,rect_sym G X X w (w+v),rect_sym G X X v (w+v),rect_add,rect_add,
    rect_sym G X X v w]
  ring
lemma rect_left (G : Web V) (h : Y ⊆ X) (Z : Finset V) (w v : V → ℝ) :
    rect G X Z w v = rect G (X \ Y) Z w v + rect G Y Z w v :=
  (sum_sdiff h).symm
lemma rect_right (G : Web V) (h : Y ⊆ X) (Z : Finset V) (w v : V → ℝ) :
    rect G Z X w v = rect G Z (X \ Y) w v + rect G Z Y w v := by
  rw [rect_sym,rect_left G h,rect_sym G (X\Y),rect_sym G Y]
lemma sq_split (G : Web V) (h : Y ⊆ X) (w : V → ℝ) :
    sq G X w = sq G (X\Y) w + 2 * rect G Y (X\Y) w w + sq G Y w := by
  unfold sq
  rw [rect_left G h,rect_right G h,rect_right G h,rect_sym G (X\Y) Y]
  ring
lemma rect_nn (G : Web V) (hw : Nonneg X w) (hv : Nonneg Y v) :
    0 ≤ rect G X Y w v :=
  sum_nonneg fun i hi => sum_nonneg fun j hj => mul_nonneg (mul_nonneg (hw i hi)
    (hv j hj)) (G.nn i j)
lemma rect_upper (G : Web V) (hw : Nonneg X w) (hv : Nonneg Y v) :
    rect G X Y w v ≤ (∑ i ∈ X, w i) * ∑ j ∈ Y, v j := by
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  exact sum_le_sum fun j hj =>
    mul_le_of_le_one_right (mul_nonneg (hw i hi) (hv j hj)) (G.ub i j)
lemma sq_upper (G : Web V) (hw : Nonneg X w) :
    sq G X w ≤ (∑ i ∈ X, w i)^2 := by
  rw [sq,pow_two]
  exact rect_upper G hw hw
lemma sq_full (h : Full G X) (w : V → ℝ) :
    sq G X w = (∑ i ∈ X, w i)^2 := by
  rw [pow_two,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j hj => by rw [Web.on (h i hi j hj),mul_one]
lemma sq_erase (G : Web V) (hx : x ∈ X) (e : w x = 0) :
    sq G (X.erase x) w = sq G X w := by
  have h := sq_split G (singleton_subset_iff.mpr hx) w
  rw [sdiff_singleton_eq_erase] at h
  simpa [sq,rect,e] using h.symm
def transferOne (x y : V) (c : ℝ) (i : V) : ℝ :=
  (if y=i then c else 0) - (if x=i then c else 0)
lemma shift_total (hx : x ∈ X) (hy : y ∈ X) (c : ℝ) (w : V → ℝ) :
    ∑ i ∈ X, transferOne x y c i * w i = c * w y - c * w x := by
  simp [transferOne,sub_mul,ite_mul,sum_sub_distrib,hx,hy]
lemma shift_rect (G : Web V) (hx : x ∈ X) (hy : y ∈ X) (c : ℝ) (v : V → ℝ) :
    rect G X X (transferOne x y c) v = c * load G X v y - c * load G X v x := by
  rw [rect_load,shift_total hx hy]
lemma shift_sq (hx : x ∈ X) (hy : y ∈ X) (link : G.link x y) (c : ℝ) :
    sq G X (transferOne x y c) = 0 := by
  unfold sq
  rw [shift_rect G hx hy]
  unfold load
  rw [shift_total hx hy,shift_total hx hy,Web.on link,Web.on (G.sym link),G.self,G.self]
  ring
lemma Cap.mono (h : Cap G X a) (sub : Y ⊆ X) : Cap G Y a :=
  fun I si => h I (si.trans sub)
theorem Cap.lower (h : Cap G X a) (nw : Nonneg X w) :
    (∑ i ∈ X, w i)^2 ≤ (a:ℝ) * sq G X w := by
  induction X using Finset.strongInductionOn generalizing w with
  | _ X ih =>
    by_cases free : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬G.link x y
    · have n := h X (by rfl) free
      have q : sq G X w = ∑ i ∈ X, (w i)^2 := by
        apply sum_congr rfl
        intro i hi
        rw [sum_eq_single_of_mem i hi,G.self,mul_one,pow_two]
        intro j hj ne
        rw [Web.off (free i hi j hj ne.symm),mul_zero]
      have f : (∑ i ∈ X, w i)^2 ≤ (X.card:ℝ)*∑ i ∈ X, (w i)^2 := by
        simpa using sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℝ)) w
      rw [q]
      exact f.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n)
        (sum_nonneg fun _ _ => sq_nonneg _))
    push Not at free
    obtain ⟨i,hi,j,hj,ne,l⟩ := free
    suffices ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.link x y → load G X w y ≤ load G X w x →
        (∑ k ∈ X, w k)^2 ≤ (a:ℝ) * sq G X w by
      rcases le_total (load G X w i) (load G X w j) with a|a
      · exact this j hj i hi ne.symm (G.sym l) a
      · exact this i hi j hj ne l a
    intro x hx y hy ne l less
    let u := transferOne x y (w x)
    have e : (w+u) x = 0 := by simp [u,transferOne,ne.symm]
    have hn : Nonneg (X.erase x) (w+u) := by
      intro i h
      obtain ⟨n,a⟩ := mem_erase.mp h
      simp only [Pi.add_apply,u,transferOne,if_neg n.symm,sub_zero]
      exact add_nonneg (nw _ a) (by split; exact nw _ hx; exact le_rfl)
    have p := ih _ (erase_ssubset hx) (h.mono (erase_subset ..)) hn
    have t : ∑ i ∈ X, u i = 0 := by
      simpa [u] using shift_total hx hy (w x) (fun _ => 1)
    rw [sq_erase G hx e,sum_erase_eq_sub hx,e,sub_zero] at p
    simp only [Pi.add_apply] at p
    rw [Finset.sum_add_distrib,
      t,add_zero,sq_add,rect_sym] at p
    unfold u at p
    rw [shift_sq hx hy l,shift_rect G hx hy] at p
    exact p.trans (mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_left less (nw _ hx)]) (by positivity))
open Erdos617.ColoredLists
def fromGraph (J : SimpleGraph V) : Web V where
  link i j := i = j ∨ J.Adj i j
  diag i := .inl rfl
  sym _ := by
    rename_i x y h
    exact h.imp Eq.symm SimpleGraph.Adj.symm
lemma fromGraph_cap {J : SimpleGraph V} (h : Local617.IndepCap J X a) :
    Cap (fromGraph J) X a := by
  intro I s free
  exact h I s (fun _ hx _ hy ne e => free _ hx _ hy ne (.inr e))
lemma color_hit (col : {e : Sym2 V // ¬e.IsDiag} → Fin r) (x y : V) :
    (∑ i, (fromGraph (targetGraph col i)).hit x y) =
      1 + if x=y then (r:ℝ)-1 else 0 := by
  by_cases ne : x = y
  · subst y; simp [Web.self]
  let j := col ⟨s(x,y),by simpa⟩
  have h : (targetGraph col j).Adj x y := ⟨ne,rfl⟩
  rw [sum_eq_single j]
  · rw [Web.on (Or.inr h),if_neg ne,add_zero]
  · intro i _ n
    apply Web.off
    rintro (e|⟨h',w⟩)
    · exact ne e
    · exact n w.symm
  · simp
lemma color_energy (col : {e : Sym2 V // ¬e.IsDiag} → Fin r) (X : Finset V) (w : V → ℝ) :
    ∑ i, sq (fromGraph (targetGraph col i)) X w =
      (∑ x ∈ X, w x)^2 + ((r:ℝ)-1) * ∑ x ∈ X, (w x)^2 := by
  unfold sq rect
  rw [sum_comm,pow_two,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm,mul_sum]
  simp only [← mul_sum,color_hit,mul_add,mul_one,mul_ite,mul_zero,sum_add_distrib]
  simp [hx]
  ring
lemma palette_bound {J : SimpleGraph V} (h : Local617.Palette J r) (X : Finset V)
    (rate : (r:ℝ)*δ = 1) :
    Pal (fromGraph J) X (fun _ => δ) (fun _ => 1) δ := by
  intro v hv
  have hr := h.hr
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have dp : 0 < δ := pos_of_mul_pos_right (by rw [rate]; norm_num : 0 < (r:ℝ)*δ) rp.le
  obtain ⟨col,j,no,rfl⟩ := h.realized
  have low (i : Fin r) (_ : i ∈ univ.erase j) :
      δ*(∑ x ∈ X, v x)^2 ≤ sq (fromGraph (targetGraph col i)) X v := by
    have p := Cap.lower (fromGraph_cap (J:=targetGraph col i) (a:=r)
      (fun I _ => (caps_of_no_witness col i (by omega) no).1 I)) hv
    calc
      _ ≤ δ * (r * sq (fromGraph (targetGraph col i)) X v) :=
        mul_le_mul_of_nonneg_left p dp.le
      _ = _ := by rw [← mul_assoc,mul_comm δ,rate,one_mul]
  have b := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      Nat.cast_sub (show 1≤r by omega),Nat.cast_one,
      sum_erase_eq_sub (mem_univ _),color_energy] at b
  have q := congrArg (· * (∑ x ∈ X, v x)^2) rate
  have c : normCost X (fun _ => δ) v = r * ∑ x ∈ X, (v x)^2 := by
    rw [normCost,← sum_div,div_eq_iff dp.ne']
    rw [mul_right_comm,rate,one_mul]
  simp only [c,one_mul]
  linarith only [b,q,congrArg (· * ∑ x ∈ X, (v x)^2) rate]
def row (G : Web V) (X : Finset V) (x : V) := X.filter (G.link x)
lemma row_sub (G : Web V) (X : Finset V) (x : V) : row G X x ⊆ X := filter_subset ..
lemma row_mem (G : Web V) (hx : x ∈ X) : x ∈ row G X x := mem_filter.mpr ⟨hx,G.diag x⟩
lemma row_sum (G : Web V) (X : Finset V) (v : V → ℝ) (x : V) :
    ∑ i ∈ row G X x, v i = load G X v x := by
  simp [row,load,Web.hit,sum_filter]
lemma fromGraph_row (J : SimpleGraph V) (hx : x ∈ X) :
    row (fromGraph J) X x = Local617.block J X x := by
  ext y
  rw [row,Local617.block,mem_filter,mem_insert,mem_filter]
  change y ∈ X ∧ (x = y ∨ J.Adj x y) ↔ _
  aesop
lemma fromGraph_sq (J : SimpleGraph V) (X : Finset V) (δ : ℝ) :
    sq (fromGraph J) X (fun _ => δ) =
    δ^2 * ((Local617.mass J X:ℝ) + X.card) := by
  rw [sq,rect_load]
  have z : (Local617.mass J X:ℝ) + X.card = ∑ i ∈ X, ((Local617.deg J X i:ℝ)+1) := by
    simp [Local617.mass,Local617.cnt,sum_add_distrib]
  rw [z,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← row_sum,fromGraph_row J hi,sum_const,Local617.block_card,nsmul_eq_mul]
  push_cast
  ring
lemma initial {J : SimpleGraph V} (D : Local617.Core J r X a)
    (rate : (r:ℝ)*δ = 1) :
    System (fromGraph J) X (fun _ => δ) (fun _ => 1) δ a ∧
    (∑ _i ∈ X, δ) = a+δ ∧
    lengthCost X (fun _ => δ) (fun _ => 1) = 0 ∧
    energy (fromGraph J) X (fun _ => δ) a ≤ 1-δ+δ^2 := by
  have hr := D.hr
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have dp : 0 < δ := pos_of_mul_pos_right (by rw [rate]; norm_num : 0 < (r:ℝ)*δ) rp.le
  have n : (∑ _i ∈ X, δ) = a+δ := by
    rw [sum_const,nsmul_eq_mul,D.n]
    push_cast
    rw [add_mul,mul_assoc,rate,mul_one,one_mul]
  refine ⟨⟨fun _ _ => dp,fun _ _ => le_rfl,fromGraph_cap D.cap,
    palette_bound D.pal X rate⟩,n,by simp [lengthCost],?_⟩
  rw [energy,n,fromGraph_sq]
  have c : (Local617.mass J X:ℝ) + r*a ≤ (r:ℝ)*X.card + (r:ℝ)^2 := by
    exact_mod_cast D.pay
  have e : (X.card:ℝ)*δ = a+δ := by simpa using n
  linarith only [mul_le_mul_of_nonneg_left c (sq_nonneg δ), congrArg (· ^2) rate,
    congrArg (· * ((X.card:ℝ)*δ)) rate,congrArg (· * ((a:ℝ)*δ)) rate,
    congrArg (· * δ) e, e]
def gather (E : Finset W) (f : W → V) (v : W → ℝ) (i : V) :=
  ∑ e ∈ E, if f e = i then v e else 0
lemma gather_nn {E : Finset W} {u : W → ℝ} (f : W → V) (hn : Nonneg E u) (i : V) :
    0 ≤ gather E f u i :=
  sum_nonneg fun e he => by split; exact hn e he; exact le_rfl
lemma gather_sum {E : Finset W} {f : W → V} (hf : ∀ e ∈ E, f e ∈ Y)
    (u : W → ℝ) (t : V → ℝ) :
    ∑ i ∈ Y, gather E f u i * t i = ∑ e ∈ E, u e * t (f e) := by
  simp only [gather,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun e he => by rw [sum_ite_eq,if_pos (hf e he)]
lemma gather_total {E : Finset W} {f : W → V} (hf : ∀ e ∈ E, f e ∈ Y)
    (u : W → ℝ) :
    ∑ i ∈ Y, gather E f u i = ∑ e ∈ E, u e := by
  simpa using gather_sum hf u (fun _ => 1)
structure Arcs (V W : Type) where
  E : Finset W
  fst : W → V
  snd : W → V
  wt : W → ℝ
namespace Arcs
variable {D : Arcs V W}
def both (D : Arcs V W) (v : W → ℝ) := gather D.E D.fst v + gather D.E D.snd v
def pay (D : Arcs V W) := D.both D.wt
def total (D : Arcs V W) := ∑ e ∈ D.E, D.wt e
def defect (D : Arcs V W) (Y : Finset V) (w l : V → ℝ) :=
  ∑ x ∈ Y, (w x - D.pay x)*(l x-1)
def cost (D : Arcs V W) (l : V → ℝ) (e : W) := l (D.fst e) + l (D.snd e)
structure Ready (D : Arcs V W) (G : Web V) (Y : Finset V) : Prop where
  pos : Positive D.E D.wt
  left : ∀ e ∈ D.E, D.fst e ∈ Y
  right : ∀ e ∈ D.E, D.snd e ∈ Y
  gap : ∀ e ∈ D.E, ¬G.link (D.fst e) (D.snd e)
def Test (D : Arcs V W) (G : Web V) (Y : Finset V) (w : V → ℝ) (δ : ℝ) :=
  ∀ v : W → ℝ, Nonneg D.E v →
    (1-δ) * normCost Y w (D.both v) ≤
      (1-δ) * normCost D.E D.wt v + sq G Y (gather D.E D.snd v)
structure Valid (D : Arcs V W) (G : Web V) (Y : Finset V) (w : V → ℝ) (δ : ℝ) : Prop
    extends Ready D G Y where
  le : ∀ x ∈ Y, D.pay x ≤ w x
  test : D.Test G Y w δ
lemma both_nn {u : W → ℝ} (h : Nonneg D.E u) (x : V) : 0 ≤ D.both u x :=
  add_nonneg (gather_nn _ h x) (gather_nn _ h x)
lemma Ready.pay_nn (h : D.Ready G Y) (x : V) : 0 ≤ D.pay x := both_nn h.pos.nn x
lemma Ready.total_nn (h : D.Ready G Y) : 0 ≤ D.total := h.pos.nn.sum
lemma Ready.paid (h : D.Ready G Y) : (∑ x ∈ Y, D.pay x) = 2*D.total := by
  simp only [pay,both,Pi.add_apply,sum_add_distrib,gather_total h.left,gather_total h.right,
    total,two_mul]
lemma Ready.integrate (h : D.Ready G Y) (v : W → ℝ) (l : V → ℝ) :
    ∑ x ∈ Y, D.both v x * l x = ∑ e ∈ D.E, v e * D.cost l e := by
  simp only [both,cost,Pi.add_apply,add_mul,sum_add_distrib,gather_sum h.left,
    gather_sum h.right,mul_add]
def attach (D : Arcs V W) (G : Web V) : Web (V ⊕ W) where
  link
    | .inl x, .inl y => G.link x y
    | .inl x, .inr i => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inl x => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inr j => G.link (D.fst i) (D.fst j) ∨ G.link (D.fst i) (D.snd j) ∨
        G.link (D.snd i) (D.fst j)
  diag x := by cases x with
    | inl a => exact G.diag a
    | inr i => exact Or.inl (G.diag _)
  sym := by
    intro x y h
    cases x <;> cases y
    · exact G.sym h
    · exact h
    · exact h
    · rcases h with h|h|h
      · exact .inl (G.sym h)
      · exact .inr (.inr (G.sym h))
      · exact .inr (.inl (G.sym h))
lemma Ready.lower_cap (h : D.Ready G (row G X x)) (hx : x ∈ X)
    (cap : Cap G X (a+1)) :
    Cap (D.attach G) ((X \ row G X x).disjSum D.E) a := by
  intro I sub ind
  let Y := row G X x
  have sy : Y ⊆ X := row_sub ..
  have lf (v : V) (hv : v ∈ I.toLeft) : v ∈ X \ Y :=
    inl_mem_disjSum.mp (sub (mem_toLeft.mp hv))
  have rt (e : W) (he : e ∈ I.toRight) : e ∈ D.E :=
    inr_mem_disjSum.mp (sub (mem_toRight.mp he))
  have avoid (i : W) (hi : i ∈ I.toRight) (v : V) (hv : v ∈ I.toLeft) :
      ¬ G.link (D.fst i) v ∧ ¬ G.link (D.snd i) v :=
    not_or.mp (ind _ (mem_toRight.mp hi) _ (mem_toLeft.mp hv) (by simp))
  have both (i : W) (hi : i ∈ I.toRight) (j : W) (hj : j ∈ I.toRight)
      (ne : i ≠ j) : ¬G.link (D.fst i) (D.fst j) ∧ ¬G.link (D.snd i) (D.fst j) := by
    have t := ind _ (mem_toRight.mp hi) _ (mem_toRight.mp hj) (by simp [ne])
    exact ⟨fun e => t (.inl e),fun e => t (.inr (.inr e))⟩
  have inj : Set.InjOn D.fst (I.toRight : Set W) := by
    intro i hi j hj eq
    by_contra ne
    exact (both i hi j hj ne).1 (by rw [eq]; exact G.diag _)
  let F := I.toRight.image D.fst
  have ss : F ⊆ Y := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact h.left e (rt e he)
  let J := I.toLeft ∪ F
  have dis : Disjoint I.toLeft F := disjoint_left.mpr fun v hv hm =>
    (mem_sdiff.mp (lf v hv)).2 (ss hm)
  have size : J.card = I.card := by
    rw [show J = _ from rfl,card_union_of_disjoint dis,show F = _ from rfl,
      card_image_of_injOn inj,card_toLeft_add_card_toRight]
  have sj : J ⊆ X := union_subset (fun v hv => (mem_sdiff.mp (lf v hv)).1) (ss.trans sy)
  have extra : ∃ y ∈ Y, ∀ v ∈ J, ¬G.link y v := by
    by_cases ne : I.toRight.Nonempty
    · obtain ⟨e,he⟩ := ne
      refine ⟨D.snd e,h.right _ (rt e he),?_⟩
      intro v hv
      rcases mem_union.mp hv with m|m
      · exact (avoid _ he _ m).2
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      by_cases eq : e=i
      · subst i; exact mt G.sym (h.gap _ (rt e he))
      · exact (both e he i hi eq).2
    · refine ⟨x,row_mem G hx,fun v hv => ?_⟩
      rcases mem_union.mp hv with m|m
      · have e := mem_sdiff.mp (lf v m)
        exact fun t => e.2 (mem_filter.mpr ⟨e.1,t⟩)
      obtain ⟨i,hi,_⟩ := mem_image.mp m
      exact (ne ⟨i,hi⟩).elim
  obtain ⟨y,hy,plus⟩ := extra
  have absent : y ∉ J := fun m => plus y m (G.diag _)
  have bill := cap (insert y J) (insert_subset_iff.mpr ⟨sy hy,sj⟩)
  rw [card_insert_of_notMem absent,size] at bill
  apply Nat.le_of_succ_le_succ
  apply bill
  intro p hp q hq ne
  rcases mem_insert.mp hp with rfl|p'
  · exact plus _ ((mem_insert.mp hq).resolve_left ne.symm)
  rcases mem_insert.mp hq with rfl|q'
  · exact mt G.sym (plus _ p')
  rcases mem_union.mp p' with pp|pp <;> rcases mem_union.mp q' with qq|qq
  · exact ind _ (mem_toLeft.mp pp) _ (mem_toLeft.mp qq) (by simp [ne])
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    exact mt G.sym (avoid _ hj _ pp).1
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (avoid _ hi _ qq).1
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (both i hi j hj (fun e => ne (congrArg D.fst e))).1
def cross (D : Arcs V W) (G : Web V) (Z : Finset V) (u : W → ℝ) (v : V → ℝ) :=
  ∑ i ∈ D.E, ∑ j ∈ Z, u i * v j * (D.attach G).hit (.inr i) (.inl j)
def internal (D : Arcs V W) (G : Web V) (u : W → ℝ) :=
  ∑ i ∈ D.E, ∑ j ∈ D.E, u i * u j * (D.attach G).hit (.inr i) (.inr j)
lemma attach_sq (D : Arcs V W) (G : Web V) (Z : Finset V) (f : V ⊕ W → ℝ) :
    sq (D.attach G) (Z.disjSum D.E) f =
      sq G Z (f ∘ Sum.inl) + 2 * D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) +
        D.internal G (f ∘ Sum.inr) := by
  simp only [sq,rect,sum_disjSum,sum_add_distrib,Function.comp_apply]
  have h : ∑ i ∈ Z, ∑ j ∈ D.E,
      f (.inl i) * f (.inr j) * (D.attach G).hit (.inl i) (.inr j) =
      D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [mul_comm (f _),(D.attach G).flip]
    rfl
  rw [h]
  unfold internal cross
  have b (x y : V) : (D.attach G).hit (.inl x) (.inl y) = G.hit x y := rfl
  simp only [b,Function.comp_apply]
  ring
lemma Ready.cross_le (h : D.Ready G Y) {u : W → ℝ} (nu : Nonneg D.E u)
    (nv : Nonneg Z v) :
    D.cross G Z u v ≤ rect G Y Z (D.both u) v := by
  rw [rect_load,h.integrate]
  unfold cross cost load
  refine sum_le_sum fun e he => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have t : (D.attach G).hit (.inr e) (.inl i) ≤ G.hit (D.fst e) i + G.hit (D.snd e) i := by
    by_cases b : (D.attach G).link (.inr e) (.inl i)
    · rw [Web.on b]
      rcases b with b|b
      · rw [Web.on b]; exact le_add_of_nonneg_right (G.nn ..)
      · rw [Web.on b]; exact le_add_of_nonneg_left (G.nn ..)
    rw [Web.off b]
    exact add_nonneg (G.nn ..) (G.nn ..)
  rw [← mul_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left t (mul_nonneg (nu e he) (nv i hi))
lemma Ready.inside_le (h : D.Ready G Y) {u : W → ℝ} (nu : Nonneg D.E u) :
    D.internal G u + sq G Y (gather D.E D.snd u) ≤ sq G Y (D.both u) := by
  unfold both
  rw [sq_add, ← sub_le_iff_le_add,add_sub_cancel_right]
  have rect_eq {f g : W → V} (ff : ∀ e ∈ D.E, f e ∈ Y) (gg : ∀ e ∈ D.E, g e ∈ Y) :
      rect G Y Y (gather D.E f u) (gather D.E g u) =
        ∑ e ∈ D.E, ∑ j ∈ D.E, u e * u j * G.hit (f e) (g j) := by
    rw [rect_load,gather_sum ff]
    apply sum_congr rfl
    intro i _
    rw [load,gather_sum gg,mul_sum]
    simp only [mul_assoc]
  have m : ∀ a b c : ℝ, b = c → a + 2*b = a + (b+c) := fun _ _ _ e => by rw [← e,two_mul]
  rw [m _ _ _ (rect_sym G Y Y (gather D.E D.fst u) (gather D.E D.snd u)),
      sq,rect_eq h.left h.left,rect_eq h.left h.right,rect_eq h.right h.left]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (nu _ hi) (nu _ hj))
  have a := G.nn (D.fst i) (D.fst j)
  have b := G.nn (D.fst i) (D.snd j)
  have c := G.nn (D.snd i) (D.fst j)
  by_cases d : (D.attach G).link (.inr i) (.inr j)
  · rw [Web.on d]
    rcases d with d|d|d <;> rw [Web.on d] <;> linarith
  rw [Web.off d]
  positivity
def newW (D : Arcs V W) (w : V → ℝ) : V ⊕ W → ℝ := Sum.elim w D.wt
def newL (D : Arcs V W) (l : V → ℝ) : V ⊕ W → ℝ := Sum.elim l (D.cost l)
lemma rect_eq_of_agree (G : Web V) {w' v' : V → ℝ} (a : ∀ i ∈ X, w i = w' i)
    (b : ∀ i ∈ Y, v i = v' i) : rect G X Y w v = rect G X Y w' v' :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [a i hi,b j hj]
lemma Valid.palette (h : D.Valid G Y w δ) (pal : Pal G X w l δ) (s : Y ⊆ X) :
    Pal (D.attach G) ((X\Y).disjSum D.E) (D.newW w) (D.newL l) δ := by
  intro f nf
  let v := f ∘ Sum.inl
  let u := f ∘ Sum.inr
  let g := fun i => if i ∈ Y then D.both u i else v i
  have nv : Nonneg (X\Y) v := fun i hi => nf _ (inl_mem_disjSum.mpr hi)
  have nu : Nonneg D.E u := fun i hi => nf _ (inr_mem_disjSum.mpr hi)
  have g₁ (i : V) (hi : i ∈ X\Y) : g i = v i := if_neg (mem_sdiff.mp hi).2
  have g₂ (i : V) (hi : i ∈ Y) : g i = D.both u i := if_pos hi
  have b := pal g (by
    intro i hi
    by_cases a : i ∈ Y
    · rw [g₂ i a]; exact both_nn nu _
    · have eq := mem_sdiff.mpr ⟨hi,a⟩
      rw [g₁ _ eq]; exact nv _ eq)
  rw [sq_split G s,sq,sq,rect_eq_of_agree G g₁ g₁,
    rect_eq_of_agree G g₂ g₂,rect_eq_of_agree G g₂ g₁] at b
  have ll : ∑ x ∈ X, l x * g x = ∑ i ∈ (X\Y).disjSum D.E, D.newL l i * f i := by
    rw [← sum_sdiff s,sum_disjSum]
    congr 1
    · apply sum_congr rfl; intro i hi; rw [g₁ i hi]; rfl
    · calc
        _ = ∑ i ∈ Y, D.both u i * l i :=
          sum_congr rfl fun i hi => by rw [g₂ i hi,mul_comm]
        _ = _ := by rw [h.integrate]; exact sum_congr rfl fun _ _ => mul_comm ..
  have n : normCost X w g + normCost D.E D.wt u =
      normCost ((X\Y).disjSum D.E) (D.newW w) f + normCost Y w (D.both u) := by
    unfold normCost
    rw [← sum_sdiff s,sum_disjSum,add_right_comm]
    congr 1
    · congr 1
      apply sum_congr rfl
      intro i hi
      rw [g₁ i hi]
      rfl
    · apply sum_congr rfl; intro i hi; rw [g₂ i hi]
  rw [ll] at b
  rw [attach_sq]
  have t := h.test u nu
  have c := h.cross_le nu nv
  have p := h.inside_le nu
  unfold sq at *
  dsimp only [v,u] at *
  linarith only [b,t,c,p,congrArg ((1-δ) * ·) n]
lemma Valid.step (h : D.Valid G (row G X x) w δ) (s : System G X w l δ (a+1)) (hx : x ∈ X) :
    System (D.attach G) ((X\row G X x).disjSum D.E) (D.newW w) (D.newL l) δ a := by
  refine ⟨?_,?_,h.lower_cap hx s.cap,h.palette s.pal (row_sub ..)⟩
  · rintro (i|i) hi
    · exact s.pos _ (mem_sdiff.mp (inl_mem_disjSum.mp hi)).1
    · exact h.pos _ (inr_mem_disjSum.mp hi)
  · rintro (i|i) hi
    · exact s.len _ (mem_sdiff.mp (inl_mem_disjSum.mp hi)).1
    · have he := inr_mem_disjSum.mp hi
      have e := s.len _ (row_sub G X x (h.left _ he))
      have t := s.len _ (row_sub G X x (h.right _ he))
      change 1 ≤ l (D.fst i) + l (D.snd i)
      linarith
lemma new_total (D : Arcs V W) (s : Y ⊆ X) (w : V → ℝ) :
    ∑ i ∈ (X\Y).disjSum D.E, D.newW w i =
      (∑ i ∈ X, w i) - (∑ i ∈ Y, w i) + D.total := by
  rw [sum_disjSum,← sum_sdiff s,add_sub_cancel_right]
  rfl
lemma Ready.new_length (h : D.Ready G Y) (s : Y ⊆ X) (w l : V → ℝ) :
    lengthCost ((X\Y).disjSum D.E) (D.newW w) (D.newL l) =
      lengthCost X w l + D.total - D.defect Y w l := by
  have p := h.integrate D.wt l
  have t := h.paid
  unfold lengthCost defect
  rw [sum_disjSum,← sum_sdiff s]
  change _ + (∑ i ∈ D.E, D.wt i * (D.cost l i-1)) = _
  simp only [newW, newL, Sum.elim_inl, sub_mul,mul_sub,mul_one,sum_sub_distrib]
  unfold pay total at *
  linarith
lemma Valid.defect_nn (h : D.Valid G Y w δ) (len : ∀ x ∈ Y, 1 ≤ l x) :
    0 ≤ D.defect Y w l := sum_nonneg fun x hx =>
  mul_nonneg (sub_nonneg.mpr (h.le x hx)) (sub_nonneg.mpr (len x hx))
lemma Valid.residual (h : D.Valid G Y w δ) :
    Nonneg Y (w-D.pay) := fun i hi => sub_nonneg.mpr (h.le i hi)
def scale (D : Arcs V W) (s : ℝ) : Arcs V W :=
  { D with wt := fun i => s * D.wt i }
lemma scale_total (D : Arcs V W) (s : ℝ) : (D.scale s).total = s * D.total := by
  simp only [total,scale,mul_sum]
lemma scale_pay (D : Arcs V W) (s : ℝ) (i : V) : (D.scale s).pay i = s * D.pay i := by
  simp only [scale,pay,both,gather,Pi.add_apply,mul_add,mul_sum,mul_ite,mul_zero]
lemma Valid.scale_of (h : D.Valid G Y w δ) (d : δ ≤ 1) {s : ℝ} (p : 0 < s) (u : s ≤ 1) :
    (D.scale s).Valid G Y w δ := by
  refine ⟨⟨fun i hi => mul_pos p (h.pos _ hi),h.left,h.right,h.gap⟩,?_,?_⟩
  · intro i hi
    rw [scale_pay]
    exact (mul_le_of_le_one_left (h.pay_nn _) u).trans (h.le _ hi)
  intro v nv
  refine (h.test v nv).trans (add_le_add_left ?_ _)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr d)
  unfold normCost
  apply sum_le_sum
  intro i hi
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos p (h.pos _ hi))
    (mul_le_of_le_one_left (h.pos _ hi).le u)
end Arcs
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
namespace Arcs
lemma Ready.no_load (h : D.Ready G Y) (e : D.pay x = 0) (v : W → ℝ) : D.both v x = 0 := by
  have t {f : W → V} (ha : gather D.E f D.wt x = 0) : gather D.E f v x = 0 := by
    apply sum_eq_zero
    intro i hi
    have p := single_le_sum (f:=fun j => if f j = x then D.wt j else 0)
      (fun j hj => by split; exact (h.pos _ hj).le; exact le_rfl) hi
    change _ ≤ gather D.E f D.wt x at p
    rw [ha] at p
    split
    · rename_i a
      rw [if_pos a] at p
      exact ((h.pos _ hi).not_ge p).elim
    · rfl
  have a := gather_nn D.fst h.pos.nn x
  have b := gather_nn D.snd h.pos.nn x
  change gather D.E D.fst D.wt x + gather D.E D.snd D.wt x = 0 at e
  unfold both
  rw [Pi.add_apply,t (f:=D.fst) (by linarith),t (f:=D.snd) (by linarith),add_zero]
end Arcs
variable {c : ℝ}
lemma len_mono (nw : Nonneg X w) (le : ∀ i ∈ X, 1 ≤ l i) (sub : Y ⊆ X) :
    lengthCost Y w l ≤ lengthCost X w l :=
  sum_le_sum_of_subset_of_nonneg sub fun _ hi _ => mul_nonneg (nw _ hi) (sub_nonneg.mpr (le _ hi))
namespace System
variable {q z m : ℝ}
lemma energy_nn (h : System G X w l δ a) (pa : 0 < a) :
    0 ≤ energy G X w a := by
  have p : (0:ℝ) < a := by exact_mod_cast pa
  unfold energy
  apply nonneg_of_mul_nonneg_right _ p
  linarith only [h.cap.lower h.pos.nn,sq_nonneg ((∑ i ∈ X, w i)-(a:ℝ))]
end System
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Arcs
def ordered (D : Arcs V W) (G : Web V) (R : W → W → Prop) : Web (V ⊕ W) where
  link
    | .inl x, .inl y => G.link x y
    | .inl x, .inr i => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inl x => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inr j => G.link (D.fst i) (D.fst j) ∨ (R j i ∧ G.link (D.fst i) (D.snd j)) ∨
        (R i j ∧ G.link (D.snd i) (D.fst j))
  diag x := by cases x with
    | inl a => exact G.diag a
    | inr i => exact Or.inl (G.diag _)
  sym := by
    intro x y h
    cases x <;> cases y
    · exact G.sym h
    · exact h
    · exact h
    · rcases h with h|h|h
      · exact .inl (G.sym h)
      · exact .inr (.inr ⟨h.1,G.sym h.2⟩)
      · exact .inr (.inl ⟨h.1,G.sym h.2⟩)
def Early (R : W → W → Prop) := ∀ S : Finset W, S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, R i j
variable {R : W → W → Prop}
lemma Ready.ordered_cap (early : Early R) (h : D.Ready G (row G X x)) (hx : x ∈ X)
    (cap : Cap G X (a+1)) :
    Cap (D.ordered G R) ((X \ row G X x).disjSum D.E) a := by
  intro I sub ind
  let Y := row G X x
  have sy : Y ⊆ X := row_sub ..
  have lf (v : V) (hv : v ∈ I.toLeft) : v ∈ X \ Y :=
    inl_mem_disjSum.mp (sub (mem_toLeft.mp hv))
  have rt (e : W) (he : e ∈ I.toRight) : e ∈ D.E :=
    inr_mem_disjSum.mp (sub (mem_toRight.mp he))
  have avoid (i : W) (hi : i ∈ I.toRight) (v : V) (hv : v ∈ I.toLeft) :
      ¬ G.link (D.fst i) v ∧ ¬ G.link (D.snd i) v :=
    not_or.mp (ind _ (mem_toRight.mp hi) _ (mem_toLeft.mp hv) (by simp))
  have both (i : W) (hi : i ∈ I.toRight) (j : W) (hj : j ∈ I.toRight)
      (ne : i ≠ j) : ¬G.link (D.fst i) (D.fst j) ∧ (R i j → ¬G.link (D.snd i) (D.fst j)) := by
    have t := ind _ (mem_toRight.mp hi) _ (mem_toRight.mp hj) (by simp [ne])
    exact ⟨fun e => t (.inl e),fun r e => t (.inr (.inr ⟨r,e⟩))⟩
  have inj : Set.InjOn D.fst (I.toRight : Set W) := by
    intro i hi j hj eq
    by_contra ne
    exact (both i hi j hj ne).1 (by rw [eq]; exact G.diag _)
  let F := I.toRight.image D.fst
  have ss : F ⊆ Y := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact h.left e (rt e he)
  let J := I.toLeft ∪ F
  have dis : Disjoint I.toLeft F := disjoint_left.mpr fun v hv hm =>
    (mem_sdiff.mp (lf v hv)).2 (ss hm)
  have size : J.card = I.card := by
    rw [show J = _ from rfl,card_union_of_disjoint dis,show F = _ from rfl,
      card_image_of_injOn inj,card_toLeft_add_card_toRight]
  have sj : J ⊆ X := union_subset (fun v hv => (mem_sdiff.mp (lf v hv)).1) (ss.trans sy)
  have extra : ∃ y ∈ Y, ∀ v ∈ J, ¬G.link y v := by
    by_cases ne : I.toRight.Nonempty
    · obtain ⟨e,he,first⟩ := early _ ne
      refine ⟨D.snd e,h.right _ (rt e he),?_⟩
      intro v hv
      rcases mem_union.mp hv with m|m
      · exact (avoid _ he _ m).2
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      by_cases eq : e=i
      · subst i; exact mt G.sym (h.gap _ (rt e he))
      · exact (both e he i hi eq).2 (first _ hi)
    · refine ⟨x,row_mem G hx,fun v hv => ?_⟩
      rcases mem_union.mp hv with m|m
      · have e := mem_sdiff.mp (lf v m)
        exact fun t => e.2 (mem_filter.mpr ⟨e.1,t⟩)
      obtain ⟨i,hi,_⟩ := mem_image.mp m
      exact (ne ⟨i,hi⟩).elim
  obtain ⟨y,hy,plus⟩ := extra
  have absent : y ∉ J := fun m => plus y m (G.diag _)
  have bill := cap (insert y J) (insert_subset_iff.mpr ⟨sy hy,sj⟩)
  rw [card_insert_of_notMem absent,size] at bill
  apply Nat.le_of_succ_le_succ
  apply bill
  intro p hp q hq ne
  rcases mem_insert.mp hp with rfl|p'
  · exact plus _ ((mem_insert.mp hq).resolve_left ne.symm)
  rcases mem_insert.mp hq with rfl|q'
  · exact mt G.sym (plus _ p')
  rcases mem_union.mp p' with pp|pp <;> rcases mem_union.mp q' with qq|qq
  · exact ind _ (mem_toLeft.mp pp) _ (mem_toLeft.mp qq) (by simp [ne])
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    exact mt G.sym (avoid _ hj _ pp).1
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (avoid _ hi _ qq).1
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (both i hi j hj (fun e => ne (congrArg D.fst e))).1
def inside (D : Arcs V W) (G : Web V) (R : W → W → Prop) (u : W → ℝ) :=
  ∑ i ∈ D.E, ∑ j ∈ D.E, u i * u j * (D.ordered G R).hit (.inr i) (.inr j)
lemma ordered_sq (R : W → W → Prop) (D : Arcs V W) (G : Web V) (Z : Finset V) (f : V ⊕ W → ℝ) :
    sq (D.ordered G R) (Z.disjSum D.E) f =
      sq G Z (f ∘ Sum.inl) + 2 * D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) +
        D.inside G R (f ∘ Sum.inr) := by
  simp only [sq,rect,sum_disjSum,sum_add_distrib,Function.comp_apply]
  have h : ∑ i ∈ Z, ∑ j ∈ D.E,
      f (.inl i) * f (.inr j) * (D.ordered G R).hit (.inl i) (.inr j) =
      D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [mul_comm (f _),(D.ordered G R).flip]
    rfl
  rw [h]
  unfold inside cross
  have b (x y : V) : (D.ordered G R).hit (.inl x) (.inl y) = G.hit x y := rfl
  have j (x : W) (y : V) : (D.ordered G R).hit (.inr x) (.inl y) =
      (D.attach G).hit (.inr x) (.inl y) := rfl
  simp only [b,j,Function.comp_apply]
  ring
lemma ordered_hit_le (D : Arcs V W) (G : Web V) (R : W → W → Prop) (x y : V ⊕ W) :
    (D.ordered G R).hit x y ≤ (D.attach G).hit x y := by
  by_cases h : (D.ordered G R).link x y
  · rw [Web.on h]; apply le_of_eq; symm; apply Web.on
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · rcases h with h|h|h
      · exact .inl h
      · exact .inr (.inl h.2)
      · exact .inr (.inr h.2)
  rw [Web.off h]
  exact Web.nn ..
lemma ordered_le (D : Arcs V W) (G : Web V) (R : W → W → Prop)
    {S : Finset (V ⊕ W)} {v : V ⊕ W → ℝ} (nn : Nonneg S v) :
    sq (D.ordered G R) S v ≤ sq (D.attach G) S v :=
  sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (D.ordered_hit_le G R i j) (mul_nonneg (nn _ hi) (nn _ hj))
lemma Valid.ordered_step (h : D.Valid G (row G X x) w δ)
    (s : System G X w l δ (a+1)) (hx : x ∈ X) (early : Early R) :
    System (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) (D.newL l) δ a := by
  have p := h.step s hx
  exact ⟨p.pos,p.len,h.ordered_cap early hx s.cap,
    fun v nv => (D.ordered_le G R nv).trans (p.pal _ nv)⟩
lemma pair_count (D : Arcs V W) (G : Web V) {i j : W}
    (a : ¬R j i) :
    (D.ordered G R).hit (.inr i) (.inr j) ≤
      G.hit (D.fst i) (D.fst j) + G.hit (D.snd i) (D.fst j) := by
  have l := G.nn (D.fst i) (D.fst j)
  have r := G.nn (D.snd i) (D.fst j)
  by_cases e : (D.ordered G R).link (.inr i) (.inr j)
  · rw [Web.on e]
    rcases e with e|e|e
    · rw [Web.on e]; linarith
    · exact (a e.1).elim
    · rw [Web.on e.2]; linarith
  rw [Web.off e]
  exact add_nonneg l r
lemma inside_pair [LinearOrder W] (D : Arcs V W) (G : Web V) (i j : W) :
    (D.ordered G (· ≤ ·)).hit (.inr i) (.inr j) +
    (D.ordered G (· ≥ ·)).hit (.inr i) (.inr j) ≤
      2*G.hit (D.fst i) (D.fst j) + G.hit (D.fst i) (D.snd j) +
      G.hit (D.snd i) (D.fst j) := by
  rcases lt_trichotomy i j with l|e|l
  · have a := D.pair_count (R:=(· ≤ ·)) (i:=i) (j:=j) G l.not_ge
    have b := D.pair_count (R:=(· ≥ ·)) (i:=j) (j:=i) G l.not_ge
    rw [Web.flip,G.flip (D.fst j),G.flip (D.snd j)] at b
    linarith
  · subst j; simp only [Web.self]; linarith only [G.nn (D.fst i) (D.snd i),G.nn (D.snd i) (D.fst i)]
  · have a := D.pair_count (R:=(· ≥ ·)) (i:=i) (j:=j) G l.not_ge
    have b := D.pair_count (R:=(· ≤ ·)) (i:=j) (j:=i) G l.not_ge
    rw [Web.flip,G.flip (D.fst j),G.flip (D.snd j)] at b
    linarith
lemma Ready.average [LinearOrder W] (h : D.Ready G Y) :
    D.inside G (· ≤ ·) D.wt + D.inside G (· ≥ ·) D.wt ≤
    2*(sq G Y D.pay - rect G Y Y (gather D.E D.snd D.wt) D.pay) := by
  let p := gather D.E D.fst D.wt
  let s := gather D.E D.snd D.wt
  have red : 2*(sq G Y D.pay - rect G Y Y s D.pay) =
      2*rect G Y Y p p + rect G Y Y p s + rect G Y Y s p := by
    change 2*(rect G Y Y (p+s) D.pay - _) = _
    rw [rect_add,show D.pay = p+s from rfl,rect_sym G Y Y p (p+s),rect_add,rect_sym G Y Y s p]
    ring
  have rect_eq {f g : W → V} (ff : ∀ e ∈ D.E, f e ∈ Y) (gg : ∀ e ∈ D.E, g e ∈ Y) :
      rect G Y Y (gather D.E f D.wt) (gather D.E g D.wt) =
        ∑ e ∈ D.E, ∑ j ∈ D.E, D.wt e * D.wt j * G.hit (f e) (g j) := by
    rw [rect_load,gather_sum ff]
    apply sum_congr rfl
    intro i _
    rw [load,gather_sum gg,mul_sum]
    simp only [mul_assoc]
  unfold s p at red
  rw [red,rect_eq h.left h.left,rect_eq h.left h.right,rect_eq h.right h.left]
  simp only [inside,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have t := mul_le_mul_of_nonneg_left (D.inside_pair G i j)
    (mul_nonneg (h.pos.nn i hi) (h.pos.nn j hj))
  linarith only [t]
lemma Ready.save_order [Fintype W] (h : D.Ready G Y) :
    ∃ R, Early R ∧ D.inside G R D.wt + rect G Y Y (gather D.E D.snd D.wt) D.pay ≤
      sq G Y D.pay := by
  let : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  have pair := h.average
  by_cases e : D.inside G (· ≤ ·) D.wt ≤ D.inside G (· ≥ ·) D.wt
  · exact ⟨(· ≤ ·),fun S n => ⟨S.min' n,min'_mem _ _,fun _ m => min'_le _ _ m⟩,by linarith⟩
  exact ⟨(· ≥ ·),fun S n => ⟨S.max' n,max'_mem _ _,fun _ m => le_max' _ _ m⟩,by linarith⟩
def margin (D : Arcs V W) (Y : Finset V) (w f : V → ℝ) :=
  ∑ i ∈ Y, (w i-D.pay i)*f i
def surplus (G : Web V) (X : Finset V) (w : V → ℝ) (z : ℝ) :=
  fun i => load G X w i - (1+z)
def gone (G : Web V) (Y : Finset V) (v : V → ℝ) := (∑ i ∈ Y, v i)^2 - sq G Y v
def returned (D : Arcs V W) (G : Web V) (Y : Finset V) :=
  rect G Y Y (gather D.E D.snd D.wt) D.pay
lemma Valid.ordered_drop (h : D.Valid G Y w δ) (sub : Y ⊆ X)
    (nw : Nonneg X w) (a : ℕ)
    {z : ℝ} (n : (∑ i ∈ Y, w i) = 1+z)
    (save : D.inside G R D.wt + D.returned G Y ≤ sq G Y D.pay) :
    energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
      2*D.total + z^2 - 4*D.total^2 + D.returned G Y + gone G Y (w-D.pay) +
      2*D.margin Y w (surplus G X w z) ≤ energy G X w (a+1) := by
  let t := w-D.pay
  have nt : (∑ i ∈ Y, t i) = (1+z)-2*D.total := by
    simp only [t,Pi.sub_apply,sum_sub_distrib,h.paid,n]
  have m : (1+z-2*D.total)*(1+z)+D.margin Y w (surplus G X w z) = rect G Y X t w := by
    rw [← nt,rect_load,sum_mul,margin,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by simp only [surplus,t,Pi.sub_apply]; ring
  rw [rect_right G sub] at m
  have e : rect G Y Y t w = rect G Y Y t t + rect G Y Y t D.pay := by
    rw [rect_sym,rect_sym G Y Y t D.pay]
    rw [← rect_add,show t + D.pay = w from sub_add_cancel ..]
  have d : rect G Y (X\Y) w w = rect G Y (X\Y) t w +
      rect G Y (X\Y) D.pay w := by
    rw [← rect_add,show t + D.pay = w from sub_add_cancel ..]
  have v := sq_add G Y t D.pay
  rw [show t + D.pay = w from sub_add_cancel ..] at v
  have k : gone G Y (w-D.pay) = ((1+z)-2*D.total)^2 - sq G Y t := by rw [← nt]; rfl
  have p := h.cross_le h.pos.nn (nw.mono (sdiff_subset (t:=Y)))
  unfold energy
  rw [ordered_sq,new_total D sub,n,sq_split G sub,Nat.cast_add,Nat.cast_one]
  have c : D.newW w ∘ Sum.inl = w := rfl
  have l : D.newW w ∘ Sum.inr = D.wt := rfl
  rw [c,l]
  change D.cross G (X\Y) D.wt w ≤ rect G Y (X\Y) D.pay w at p
  change rect G Y Y t w = sq G Y t + rect G Y Y t D.pay at e
  linarith only [e,m,d,v,k,p,save]
lemma gone_rows (G : Web V) (Y : Finset V) (v : V → ℝ) :
    gone G Y v = ∑ i ∈ Y, ∑ j ∈ Y, v i*v j*(1-G.hit i j) := by
  simp only [gone, pow_two, sq, rect,mul_sub,mul_one,sum_sub_distrib,← mul_sum,← sum_mul]
lemma gone_mono (G : Web V) (nv : Nonneg Y v) (h : ∀ i ∈ Y, v i ≤ w i) :
    gone G Y v ≤ gone G Y w := by
  rw [gone_rows,gone_rows]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (mul_le_mul (h _ hi) (h _ hj) (nv _ hj)
      ((nv _ hi).trans (h _ hi))) (sub_nonneg.mpr (G.ub _ _))
end Arcs
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
namespace Initial
open Local617
variable {K : SimpleGraph V}
def Density (G : Web V) (w : V → ℝ) (δ : ℝ) :=
  ∀ P, sq G P w ≤ (∑ i ∈ P, w i)^2 - 2*(1-δ)*((∑ i ∈ P, w i)-1)
lemma density (p : Palette K r) (hr : 1 ≤ r) (rate : (r:ℝ)*δ=1) :
    Density (fromGraph K) (fun _ => δ) δ := by
  intro P
  rw [fromGraph_sq,sum_const,nsmul_eq_mul]
  have e : (mass K P:ℝ) + mass Kᶜ P + P.card = (P.card:ℝ)^2 := by
    exact_mod_cast mass_compl K P
  have g : (2:ℝ)*((r:ℝ)-1)*P.card ≤ (mass Kᶜ P:ℝ)+2*((r:ℝ)-1)*r := by
    have a := p.small_mass P
    exact_mod_cast a
  linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg δ),congrArg (δ^2 * ·) e,
    congrArg (fun u => u*((P.card:ℝ)*δ)) rate,congrArg (fun u => u*δ) rate,
    congrArg (· ^2) rate]
end Initial
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
def Box (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∀ v : V → ℝ, Nonneg X v → (∀ i ∈ X, v i ≤ w i) →
    sq G X v ≤ (∑ i ∈ X, l i*v i)^2 - 2*(1-δ)*((∑ i ∈ X, l i*v i)-1)
namespace Initial
def excess (G : Web V) (X : Finset V) (v : V → ℝ) (δ : ℝ) :=
  sq G X v - (∑ i ∈ X, v i)^2 + 2*(1-δ)*((∑ i ∈ X,v i)-1)
lemma excess_one (G : Web V) (h : x ∈ X) (v u : V → ℝ) (δ : ℝ)
    (eq : ∀ i ∈ X.erase x, u i = v i) :
    excess G X u δ = excess G (X.erase x) v δ +
      u x * (2*load G (X.erase x) v x - 2*(∑ i ∈ X.erase x, v i) + 2*(1-δ)) := by
  have j := sq_split G (singleton_subset_iff.mpr h) u
  have ll : load G (X.erase x) u x = load G (X.erase x) v x :=
    sum_congr rfl fun i hi => by rw [eq _ hi]
  rw [sdiff_singleton_eq_erase,rect_load,sum_singleton,ll,
    show sq G (X.erase x) u = sq G (X.erase x) v from Arcs.rect_eq_of_agree G eq eq,show sq G {x} u = u x ^ 2 by simp [sq,rect,pow_two,Web.self]] at j
  unfold excess
  rw [j,← add_sum_erase _ _ h,sum_congr rfl eq]
  ring
lemma partial_density (h : Density G w δ) (T : Finset V) (X : Finset V)
    (nv : Nonneg X v) (ub : ∀ i ∈ X, v i ≤ w i) (eq : ∀ i ∈ X, i ∉ T → v i = w i) :
    excess G X v δ ≤ 0 := by
  induction T using Finset.induction_on generalizing X v with
  | empty =>
    have a (i) (hi : i ∈ X) := eq i hi (notMem_empty _)
    unfold excess sq
    rw [Arcs.rect_eq_of_agree G a a,sum_congr rfl a]
    have b := h X
    unfold sq at b
    linarith only [b]
  | @insert x T hx ih =>
    by_cases g : x ∈ X
    · have j := ih (X.erase x) (nv.mono (erase_subset _ _))
        (fun i hi => ub _ (mem_erase.mp hi).2)
        (fun i hi ht => eq _ (mem_erase.mp hi).2 (by simp [(mem_erase.mp hi).1,ht]))
      let u := Function.update v x (w x)
      have e (i) (hi : i ∈ X.erase x) : u i = v i :=
        Function.update_of_ne (mem_erase.mp hi).1 _ _
      have a : u x = w x := Function.update_self ..
      have b := ih X (v := u) (by
          intro i hi
          by_cases m : i = x
          · subst i; rw [a]; exact (nv _ g).trans (ub _ g)
          · rw [e _ (mem_erase.mpr ⟨m,hi⟩)]; exact nv _ hi)
        (by
          intro i hi
          by_cases m : i = x
          · subst i; exact a.le
          · rw [e _ (mem_erase.mpr ⟨m,hi⟩)]; exact ub _ hi)
        (by
          intro i hi nt
          by_cases m : i = x
          · subst i; exact a
          · rw [e _ (mem_erase.mpr ⟨m,hi⟩)]; exact eq _ hi (by simp [m,nt]))
      rw [excess_one G g v u δ e,a] at b
      rw [excess_one G g v v δ (fun _ _ => rfl)]
      generalize (2*load G (X.erase x) v x - 2*(∑ i ∈ X.erase x, v i) + 2*(1-δ)) = k at b ⊢
      rcases le_total k 0 with t|t
      · exact add_nonpos j (mul_nonpos_of_nonneg_of_nonpos (nv _ g) t)
      · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (ub x g) t)) b
    · refine ih X nv ub ?_
      intro i hi nt
      exact eq _ hi (fun d => nt ((mem_insert.mp d).resolve_left fun t => g (t ▸ hi)))
lemma Density.box (h : Density G w δ) (X : Finset V) : Box G X w (fun _ => 1) δ := by
  intro v nv ub
  have j := partial_density h X X nv ub (fun _ m u => (u m).elim)
  simp only [one_mul]
  unfold excess at j
  linarith only [j]
end Initial
namespace Arcs
lemma both_mono (D : Arcs V W) {u v : W → ℝ} (uv : ∀ i ∈ D.E, u i ≤ v i) (i : V) :
    D.both u i ≤ D.both v i := by
  have a (f : W → V) : gather D.E f u i ≤ gather D.E f v i := by
    refine sum_le_sum fun e he => ?_
    split
    · exact uv _ he
    · exact le_rfl
  exact add_le_add (a _) (a _)
lemma Valid.box (h : D.Valid G Y w δ) (pal : Box G X w l δ) (s : Y ⊆ X)
    (R : W → W → Prop) :
    Box (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) (D.newL l) δ := by
  intro f nf uf
  apply le_trans (ordered_le D G R nf)
  let v := f ∘ Sum.inl
  let u := f ∘ Sum.inr
  let g := fun i => if i ∈ Y then D.both u i else v i
  have nv : Nonneg (X\Y) v := fun i hi => nf _ (inl_mem_disjSum.mpr hi)
  have nu : Nonneg D.E u := fun i hi => nf _ (inr_mem_disjSum.mpr hi)
  have g₁ (i : V) (hi : i ∈ X\Y) : g i = v i := if_neg (mem_sdiff.mp hi).2
  have g₂ (i : V) (hi : i ∈ Y) : g i = D.both u i := if_pos hi
  have b := pal g (by
    intro i hi
    by_cases a : i ∈ Y
    · rw [g₂ i a]; exact both_nn nu _
    · have eq := mem_sdiff.mpr ⟨hi,a⟩
      rw [g₁ _ eq]; exact nv _ eq) (by
    intro i hi
    by_cases a : i ∈ Y
    · rw [g₂ _ a]; apply le_trans _ (h.le i a); exact both_mono D (fun e he => uf _ (inr_mem_disjSum.mpr he)) _
    · have eq := mem_sdiff.mpr ⟨hi,a⟩
      rw [g₁ _ eq]; exact uf _ (inl_mem_disjSum.mpr eq))
  rw [sq_split G s,sq,sq,rect_eq_of_agree G g₁ g₁,
    rect_eq_of_agree G g₂ g₂,rect_eq_of_agree G g₂ g₁] at b
  have ll : ∑ x ∈ X, l x * g x = ∑ i ∈ (X\Y).disjSum D.E, D.newL l i * f i := by
    rw [← sum_sdiff s,sum_disjSum]
    congr 1
    · apply sum_congr rfl; intro i hi; rw [g₁ i hi]; rfl
    · calc
        _ = ∑ i ∈ Y, D.both u i * l i :=
          sum_congr rfl fun i hi => by rw [g₂ i hi,mul_comm]
        _ = _ := by rw [h.integrate]; exact sum_congr rfl fun _ _ => mul_comm ..
  rw [ll] at b
  rw [attach_sq]
  have c := h.cross_le nu nv
  have p := h.inside_le nu
  have e : 0 ≤ sq G Y (gather D.E D.snd u) :=
    rect_nn G (fun i _ => gather_nn _ nu i) (fun i _ => gather_nn _ nu i)
  unfold sq at *
  dsimp only [v,u] at *
  linarith only [b,c,p,e]
end Arcs
end
end Packet617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
namespace Forced
variable {J N L S R : Finset V}
structure Hub (G : SimpleGraph V) (X A : Finset V) (r a : ℕ) : Prop
    extends Core G r X a where
  hr' : 17 ≤ r
  sub : A ⊆ X
  size : A.card = r
  missing : mass Gᶜ A < 6
  half : 2*a < r
def roots (G : SimpleGraph V) (X A : Finset V) :=
  (X\A).filter fun x => 2 ≤ deg G A x
lemma Hub.each (M : Hub G X A r a) (out : x ∉ A) : deg G A x ≤ 3 := by
  have v := M.pal.small_mass (insert x A)
  rw [mass_insert _ out,card_insert_of_notMem out,M.size] at v
  have q := deg_compl G out
  rw [M.size] at q
  have hr := M.hr
  linarith only [M.missing,v,q,show r-1+1=r by omega]
lemma Hub.contact (M : Hub G X A r a) (u : x ∉ A) (v : y ∉ A) (ne : x ≠ y) :
    deg G A x + deg G A y ≤ 5 := by
  have d : Disjoint A ({x,y}:Finset V) := by simp [disjoint_insert_right,u,v]
  have t := M.pal.contacts d (d := 0) (by rw [M.size,add_zero])
  simp only [cnt,sum_pair ne,card_insert_of_notMem (show x ∉ ({y}:Finset V) by simp [ne]),
    card_singleton,mul_zero] at t
  have := M.missing
  omega
lemma Hub.ratio (M : Hub G X A r a) : r = 2*a+1 := by
  have u := M.half
  by_contra ne
  have i := M.toCore.three_missing (by omega) A M.sub M.size
  have := M.missing
  omega
lemma Hub.tally (M : Hub G X A r a) (sub : I ⊆ X\A) (sz : I.card = a)
    (ind : G.IsIndepSet (I:Set V)) :
    cnt G I A = r ∧ I ⊆ roots G X A := by
  have cntI := M.cap.le_of_cover (sub.trans sdiff_subset) ind sz
    (B := A) (fun _ hv => mem_sdiff.mpr ⟨M.sub hv,fun h => (mem_sdiff.mp (sub h)).2 hv⟩)
  rw [symm_cnt,M.size] at cntI
  have rr := M.ratio
  by_cases lo : ∀ v ∈ I, deg G A v ≤ 2
  · have := cnt_ub G I A 2 lo
    omega
  push Not at lo
  obtain ⟨x,hx,g⟩ := lo
  have out := (mem_sdiff.mp (sub hx)).2
  have low (y) (hy : y ∈ I.erase x) : deg G A y ≤ 2 := by
    obtain ⟨ne,u⟩ := mem_erase.mp hy
    have := M.contact (mem_sdiff.mp (sub u)).2 out ne
    omega
  have lim := cnt_ub G (I.erase x) A 2 low
  have e := cnt_erase G A hx
  have f := M.each out
  have q := card_erase_add_one hx
  refine ⟨by omega,fun y hy => mem_filter.mpr ⟨sub hy,?_⟩⟩
  by_cases d : y = x
  · subst y; omega
  have h := mem_erase.mpr ⟨d,hy⟩
  have l := cnt_ub G ((I.erase x).erase y) A 2 (fun z hz => low z (mem_erase.mp hz).2)
  have c := card_erase_add_one h
  have m := cnt_erase G A h
  omega
def Split (G : SimpleGraph V) (X P : Finset V) :=
  ∀ ⦃i⦄, i ∈ X → ∀ ⦃j⦄, j ∈ X → G.Adj i j → (i ∈ P ↔ j ∉ P)
lemma Hub.split (M : Hub G X A r a) : ∃ P : Finset V, Split G (roots G X A) P := by
  obtain ⟨I,hI,sz,d⟩ := M.toCore.avoid M.sub M.size.le
  have cost := (M.tally hI sz d.ind).1
  obtain ⟨v,hv,g⟩ : ∃ i ∈ I, 2 < deg G A i := by
    by_contra! no
    have := cnt_ub G I A 2 no
    have := M.half
    omega
  obtain ⟨x,hx,y,hy,ne,nl⟩ := has_gap M.cl M.sub (by have := M.size; have := M.hr; omega)
  obtain ⟨color,c,no,gg⟩ := M.pal.realized
  let k := color ⟨s(x,y),fun d => ne (Sym2.mk_isDiag_iff.mp d)⟩
  have other : k ≠ c := fun e => nl (gg.symm ▸ (show (targetGraph color c).Adj x y from ⟨ne,e⟩))
  let F := targetGraph color k
  have edge : F.Adj x y := ⟨ne,rfl⟩
  have hr := M.hr'
  have n := M.size
  have miss := M.missing
  have v' := (mem_sdiff.mp (hI hv)).2
  have m : mass Gᶜ (insert v A) < 2*(r-1)*1+2 := by
    rw [mass_insert _ v']
    have l := deg_compl G v'
    omega
  rw [gg] at m
  have p : mass F (insert v A) = 2*1 :=
    tight_other no M.pal.hr other (by rw [card_insert_of_notMem v',n]) m
  have f : 0 < mass F A := by
    have a : 0 < deg F A x := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,edge⟩⟩
    exact lt_of_lt_of_le a (single_le_sum (f:=deg F A) (fun i _ => Nat.zero_le _) hx)
  rw [mass_insert _ v'] at p
  have t : mass F A = 2 := by omega
  let P := (roots G X A).filter fun i => deg F A i = 0
  refine ⟨P,?_⟩
  intro i hi j hj e
  obtain ⟨h,u⟩ := mem_filter.mp hi
  obtain ⟨h',u'⟩ := mem_filter.mp hj
  have a := (mem_sdiff.mp h).2
  have b := (mem_sdiff.mp h').2
  have ij := e.ne
  have out : i ∉ insert j A := by simp [a,ij]
  have t' : mass Gᶜ (insert i (insert j A)) < 2*(r-1)*2+2 := by
    rw [mass_insert _ out,mass_insert _ b,deg_step _ b,if_neg (show ¬Gᶜ.Adj i j from fun l => l.2 e)]
    have := deg_compl G a
    have := deg_compl G b
    omega
  rw [gg] at t'
  have eq : mass F (insert i (insert j A)) = 2*2 :=
    tight_other no M.pal.hr other (by rw [card_insert_of_notMem out,card_insert_of_notMem b,n]) t'
  have inj : ¬F.Adj i j := by
    intro l
    rw [gg] at e
    exact other (l.2.symm.trans e.2)
  rw [mass_insert _ out,mass_insert _ b,deg_step _ b,if_neg inj,t] at eq
  simp only [P,mem_filter,hi,hj,true_and]
  omega
lemma Split.flip (p : Split G X S) : Split G X (X\S) := by
  intro i hi j hj e
  simp [hi,hj,p hi hj e]
def join (S I J : Finset V) := ((I∩J) ∪ ((I∪J)\S))
lemma Split.stable (p : Split G X S) (si : I ⊆ X) (sj : J ⊆ X)
    (ii : G.IsIndepSet (I:Set V)) (jj : G.IsIndepSet (J:Set V)) :
    G.IsIndepSet (join S I J : Set V) := by
  intro x hx y hy ne e
  have v : join S I J ⊆ X := union_subset ((inter_subset_left).trans si)
    (sdiff_subset.trans (union_subset si sj))
  have b := p (v hx) (v hy) e
  have m : ¬ (x ∈ I ∧ y ∈ I) := fun t => ii t.1 t.2 ne e
  have n : ¬ (x ∈ J ∧ y ∈ J) := fun t => jj t.1 t.2 ne e
  change x ∈ join S I J at hx
  change y ∈ join S I J at hy
  simp only [join,mem_union,mem_inter,mem_sdiff] at hx hy
  tauto
lemma Split.minimum (p : Split G X S) (cap : IndepCap G X a)
    (e : ∃ I ⊆ X, I.card = a ∧ G.IsIndepSet (I:Set V)) :
    ∃ I ⊆ X, I.card = a ∧ G.IsIndepSet (I:Set V) ∧
      ∀ J ⊆ X, J.card = a → G.IsIndepSet (J:Set V) → I∩S ⊆ J := by
  let T := X.powerset.filter fun (B : Finset V) => B.card = a ∧ G.IsIndepSet (B:Set V)
  have ne : T.Nonempty := by
    obtain ⟨B,hB,y⟩ := e
    exact ⟨B,mem_filter.mpr ⟨mem_powerset.mpr hB,y⟩⟩
  obtain ⟨I,h,lo⟩ := T.exists_min_image (fun (B : Finset V) => (B∩S).card) ne
  obtain ⟨si,n,ii⟩ := mem_filter.mp h
  have mi := mem_powerset.mp si
  refine ⟨I,mi,n,ii,?_⟩
  intro J sj m jj
  let K := join S I J
  let L := join (X\S) I J
  have v := p.stable mi sj ii jj
  have w := p.flip.stable mi sj ii jj
  have sk : K ⊆ X := union_subset (inter_subset_left.trans mi) (sdiff_subset.trans (union_subset mi sj))
  have sl : L ⊆ X := union_subset (inter_subset_left.trans mi) (sdiff_subset.trans (union_subset mi sj))
  have eq : K ∪ L = I ∪ J := by
    ext x
    have i : x ∈ I → x ∈ X := @mi x
    have j : x ∈ J → x ∈ X := @sj x
    simp only [K,L,join,mem_union,mem_inter,mem_sdiff]
    tauto
  have eq' : K ∩ L = I ∩ J := by
    ext x
    have i : x ∈ I → x ∈ X := @mi x
    have j : x ∈ J → x ∈ X := @sj x
    simp only [K,L,join,mem_union,mem_inter,mem_sdiff]
    tauto
  have b := card_union_add_card_inter K L
  rw [eq,eq',card_union_add_card_inter,n,m] at b
  have sz : K.card = a := by have := cap _ sk v; have := cap _ sl w; omega
  have h := lo K (mem_filter.mpr ⟨mem_powerset.mpr sk,sz,v⟩)
  have t : K∩S = I∩S := eq_of_subset_of_card_le (by
    intro x hx; simp only [K,join,mem_union,mem_inter,mem_sdiff] at *; tauto) h
  rw [← t]
  intro x hx
  simp only [K,join,mem_union,mem_inter,mem_sdiff] at hx
  tauto
lemma Hub.force (M : Hub G X A r a) :
    ∃ I ⊆ X\A, I.card = a ∧ Base G X I ∧
      ∃ J ⊆ X\A, J.card = a ∧ Base G X J ∧
        ∀ L ⊆ X\A, L.card = a → G.IsIndepSet (L:Set V) → I∩J ⊆ L := by
  obtain ⟨P,p⟩ := M.split
  have sr : roots G X A ⊆ X\A := filter_subset ..
  have ss := sr.trans sdiff_subset
  have cap := M.cap.mono ss
  have ne : ∃ I ⊆ roots G X A, I.card = a ∧ G.IsIndepSet (I:Set V) := by
    obtain ⟨I,si,n,d⟩ := M.toCore.avoid M.sub M.size.le
    exact ⟨I,(M.tally si n d.ind).2,n,d.ind⟩
  obtain ⟨I,si,n,ii,u⟩ := p.minimum cap ne
  obtain ⟨J,sj,m,jj,v⟩ := p.flip.minimum cap ne
  refine ⟨I,si.trans sr,n,⟨si.trans ss,ii,n.symm ▸ M.cap⟩,J,sj.trans sr,m,
    ⟨sj.trans ss,jj,m.symm ▸ M.cap⟩,?_⟩
  intro L sl card ind x hx
  obtain ⟨h,k⟩ := mem_inter.mp hx
  have g := (M.tally sl card ind).2
  by_cases a : x ∈ P
  · exact u _ g card ind (mem_inter.mpr ⟨h,a⟩)
  · exact v _ g card ind (mem_inter.mpr ⟨k,mem_sdiff.mpr ⟨si h,a⟩⟩)
lemma Hub.unique (M : Hub G X A r a) (sub : I ⊆ X\A) (sz : I.card = a)
    (b : Base G X I) (hx : x ∈ A) : deg G I x = 1 := by
  have f (v) (hv : v ∈ A) : 1 ≤ deg G I v :=
    b.cap.dominates b.sub b.ind rfl (mem_sdiff.mpr ⟨M.sub hv,
      fun m => (mem_sdiff.mp (sub m)).2 hv⟩)
  have h := (M.tally sub sz b.ind).1
  rw [symm_cnt] at h
  by_contra! ne
  have j := cnt_strict (B:=I) 1 f ⟨x,hx,by have := f _ hx; omega⟩
  have := M.size
  omega
lemma Hub.priv (M : Hub G X A r a) (sub : I ⊆ X\A) (sz : I.card = a)
    (b : Base G X I) (hi : i ∈ I) (hx : x ∈ A) (g : G.Adj i x) :
    x ∈ row G X I i := by
  have out : x ∉ I := fun t => (mem_sdiff.mp (sub t)).2 hx
  have h : I.filter (G.Adj x) = {i} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hi,g.symm⟩))
      (by rw [card_singleton]; exact (M.unique sub sz b hx).le)
  refine mem_filter.mpr ⟨M.sub hx,?_⟩
  rw [← h]
  ext j
  simp only [Davis617.support,mem_filter]
  constructor
  · rintro ⟨p,e|e⟩
    · subst j; contradiction
    · exact ⟨p,e.symm⟩
  · rintro ⟨p,e⟩; exact ⟨p,.inr e.symm⟩
lemma Split.two (p : Split G X S) (sub : I ⊆ X) (cl : G.IsClique (I:Set V)) :
    I.card ≤ 2 := by
  have h (P : Finset V) (c : Split G X P) : (I∩P).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨m,k⟩ := mem_inter.mp hx
    obtain ⟨u,v⟩ := mem_inter.mp hy
    by_contra n
    exact (c (sub m) (sub u) (cl m u n)).mp k v
  have e : I∩(X\S) = I\S := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,sub q.1,q.2⟩⟩
  have q := h _ p.flip
  rw [e] at q
  have := h _ p
  have := card_sdiff_add_card_inter I S
  omega
lemma Hub.short (M : Hub G X A r a) (sub : I ⊆ X\A) (sz : I.card = a)
    (b : Base G X I) (hi : i ∈ I) :
    (row G X I i).card ≤ 2+deg G A i := by
  obtain ⟨P,p⟩ := M.split
  have cl := b.row_cl hi
  have n : row G X I i \ A ⊆ roots G X A := by
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    have xx : x ∈ X := row_sub _ _ _ _ u
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨xx,v⟩,?_⟩
    have l := (mem_filter.mp ((M.tally sub sz b.ind).2 hi)).2
    apply le_trans l
    apply card_le_card
    intro y hy
    obtain ⟨w,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨w,cl u (M.priv sub sz b hi w e) (fun h => v (h.symm ▸ w))⟩
  have u := p.two n (fun x hx y hy ne => cl (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 ne)
  have s : row G X I i ∩ A ⊆ A.filter (G.Adj i) := by
    intro x hx
    obtain ⟨v,g⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨g,cl (b.row_mem hi) v (fun e => (mem_sdiff.mp (sub hi)).2 (e.symm ▸ g))⟩
  rw [← card_sdiff_add_card_inter (row G X I i) A]
  exact Nat.add_le_add u (card_le_card s)
lemma Hub.bill (M : Hub G X A r a) (sub : I ⊆ X\A) (sz : I.card = a) (b : Base G X I) :
    2*X.card ≤ cnt G I X + 3*a+r := by
  have l := sum_le_sum (fun i hi => M.short sub sz b (i:=i) hi)
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at l
  have cost := (M.tally sub sz b.ind).1
  have e := row_total b
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at e
  unfold cnt at *
  omega
lemma Hub.earned (M : Hub G X A r a) : r^2+r ≤ cnt G A X + 5 := by
  obtain ⟨x,hx,y,hy,ne,nl⟩ := has_gap M.cl M.sub (by have := M.size; have := M.hr; omega)
  have hr := M.hr'
  have h := M.lo
  have p := M.toCore.strict (b:=a-2) (by omega)
  have pc := M.cap
  rw [show a = (a-2)+2 by omega] at pc
  have q := (pc.pair_bound p).outside M.sub hx hy ne nl
  have f := card_sdiff_add_card_eq_card M.sub
  have ar : (a-2)*r + 2*r = a*r := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
  obtain ⟨I,hI,sz,d⟩ := M.toCore.avoid M.sub M.size.le
  have eg (z) (hz : z ∈ A) : 1 ≤ deg G (X\A) z := (M.unique hI sz d hz).ge.trans
    (deg_mono G hI z)
  have t := cnt_sum G ((A.erase y).erase x) (X\A) 1
    (fun z h => eg z (mem_erase.mp (mem_erase.mp h).2).2)
  have m := mem_erase.mpr ⟨ne,hx⟩
  have b := cnt_erase G (X\A) m
  have c := cnt_erase G (X\A) hy
  have l : 2*r ≤ cnt G A (X\A)+1 := by
    have := M.n
    have := M.size
    have := card_erase_add_one m
    have := card_erase_add_one hy
    omega
  have k := mass_compl G A
  rw [M.size] at k
  have miss : mass Gᶜ A ≤ 4 := by
    have := M.missing
    rw [mass_eq] at this ⊢
    omega
  have z := cnt_right G M.sub A
  change cnt G A (X\A) + mass G A = cnt G A X at z
  omega
lemma Hub.costly (M : Hub G X A r a)
    (si : I ⊆ X\A) (e : I.card = a) (bi : Base G X I)
    (sj : J ⊆ X\A) (f : J.card = a) (bj : Base G X J) :
    ∃ x ∈ I∩J, 2*r ≤ deg G X x + 10 := by
  have v := M.bill si e bi
  have w := M.bill sj f bj
  have u := M.earned
  have di : Disjoint (I ∪ J) A := disjoint_left.mpr (by
    intro i h k
    rcases mem_union.mp h with p|p
    · exact (mem_sdiff.mp (si p)).2 k
    · exact (mem_sdiff.mp (sj p)).2 k)
  have sz := card_union_of_disjoint di
  have sub : (I∪J)∪A ⊆ X := union_subset (union_subset bi.sub bj.sub) M.sub
  have d : cnt G ((I∪J)∪A) X = cnt G (I∪J) X + cnt G A X := sum_union di
  have g : cnt G (I∪J) X + cnt G (I∩J) X = cnt G I X + cnt G J X :=
    sum_union_inter ..
  have z := cnt_sum G (X \ ((I ∪ J) ∪ A)) X r (fun _ h => M.toCore.mindeg (mem_sdiff.mp h).1)
  have c := cnt_sdiff (G:=G) sub X
  change _ + _ = mass G X at c
  have t := card_sdiff_add_card_eq_card sub
  have uc := card_union_add_card_inter I J
  by_contra! ll
  have lo := cnt_ub G (I∩J) X (2*r-11) (fun i hi => by have := ll _ hi; omega)
  have step : 2*r-11+11 = 2*r := by have := M.hr'; omega
  have b := card_le_card (inter_subset_left (s₂:=J) (s₁:=I))
  have h := M.lo
  linarith only [v,w,u,d,g,z,c,M.n,M.pay,h,lo,b,M.ratio,
    Nat.mul_le_mul_right (r-11) (b.trans e.le),
    congrArg (fun n => (I∩J).card*n) (show r-11+11=r by have := M.hr'; omega),
    congrArg (fun n => a*n) (show r-11+11=r by have := M.hr'; omega),
    congrArg (fun n => r*n) M.ratio,congrArg (fun n => (I∩J).card*n) step,
    congrArg (· * r) t,congrArg (· * r) sz,congrArg (· * r) uc,congrArg (· * r) e,
    congrArg (· * r) f,congrArg (· * r) M.size,e]
theorem Hub.impossible (M : Hub G X A r a)
    (strong : ∀ Y ⊆ X, IndepCap G Y (a-1) → Half.Bound G Y r (a-1)) : False := by
  obtain ⟨I,si,e,bi,J,sj,f,bj,ue⟩ := M.force
  obtain ⟨x,hx,ll⟩ := M.costly si e bi sj f bj
  have out := (mem_sdiff.mp (si (mem_inter.mp hx).1)).2
  have sub : insert x A ⊆ X := insert_subset_iff.mpr ⟨bi.sub (mem_inter.mp hx).1,M.sub⟩
  have cp : IndepCap G (X \ insert x A) (a-1) := by
    intro L sl il
    have sz := M.cap L (sl.trans sdiff_subset) il
    have q : L ⊆ X\A := sl.trans (sdiff_subset_sdiff (by rfl) (subset_insert ..))
    by_contra! gt
    have hn := sl (ue L q (by omega) il hx)
    exact (mem_sdiff.mp hn).2 (mem_insert_self ..)
  have c := strong _ sdiff_subset cp
  unfold Half.Bound at c
  have z := card_sdiff_add_card_eq_card sub
  rw [card_insert_of_notMem out,M.size,M.n] at z
  have h := part_cnt G sub
  rw [cnt_insert G out,mass_insert G out] at h
  have lo := M.lo
  have comp := mass_compl G A
  rw [M.size] at comp
  have m : mass G A+4+r ≤ r^2 := by
    have edge : mass Gᶜ A ≥ 4 := by
      have s := (M.tally si e bi.ind).1
      have v : ∃ j ∈ I, 2 < deg G A j := by
        by_contra! q
        have := cnt_ub G I A 2 q
        have := M.half
        omega
      obtain ⟨u,w,g⟩ := v
      have o := (mem_sdiff.mp (si w)).2
      have p := M.pal.small_mass (insert u A)
      rw [mass_insert _ o,card_insert_of_notMem o,M.size] at p
      have b := deg_compl G o
      rw [M.size] at b
      linarith only [b,p,g,show r-1+1=r by have := M.hr'; omega]
    omega
  have sz := M.n
  have k : a-1+1=a := by omega
  linarith only [c,z,h,ll,M.earned,M.each out,M.pay,sz,M.hr',M.ratio,k,m,
    congrArg (r * ·) z,congrArg (r * ·) sz,congrArg (r * ·) k,
    congrArg (r^2 * ·) k,congrArg (r * ·) M.ratio]
end Forced
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
namespace Half
variable {u h e R : ℕ} {H L : Finset V}
lemma Divide.compactH (D : Divide G X r a A u R H L) (hr : 6*u+2 ≤ r) :
    5*H.card+2 ≤ 2*r := by
  have high : H.card*R ≤ ∑ x ∈ H, 2 * deg G (X \ A) x := by
    rw [← smul_eq_mul,← sum_const]; exact sum_le_sum D.mark
  have q := hr
  have rr := D.hr
  have w := D.rangeH
  have k := D.size
  have v := D.rad
  have lo := D.pos
  have cheap : H.card*R + H.card + u*(4+u) < H.card^2 + 2*r*u := by
    have := D.costH
    omega
  by_contra! bad
  have m : 2*r*(3*r+5*u) + (5*H.card+2)*(5*H.card+8) ≤
      (5*H.card+2)*(3*r+5*u) + 2*r*(5*H.card+8) := by
    obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le bad.le
    linarith only [congrArg (· * (5*H.card+8)) hp,congrArg (· * (3*r+5*u)) hp,
      Nat.mul_le_mul_left p (show 5*H.card+8≤3*r+5*u by omega)]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le q
  have t : 2*(3*r+5*u) + 16*r + 50*r*u ≤
      2*r*(3*r+5*u) + 16 + 25*u*(4+u) := by
    rw [hz]
    nlinarith
  linarith only [cheap,m,congrArg (fun x => H.card*x) k,congrArg (fun x => H.card*x) v,t]
lemma Divide.compactCover (D : Divide G X r a A u R H L) (hr : 6*u+2 ≤ r) (sz : u+s=H.card)
    (notEx : s=1 → ¬Exceptional G H L) :
    Covers G H L (3*s/2) := by
  have n : L.card + s = r-1 := by
    have := D.sizeL
    have := D.size
    omega
  intro T sT U sU sub
  have dis := D.disj.mono_right sT
  have l : cnt Gᶜ T L ≤ T.card*U.card := by
    apply cnt_ub
    intro x hx
    apply card_le_card
    intro y hy
    obtain ⟨m,v⟩ := @Finset.mem_filter V (Gᶜ.Adj x) (fun _ => Classical.propDecidable _) L y |>.mp hy
    exact sub x hx y m v.2
  by_contra! bad
  have t : T.card < s+2 := by
    by_contra! big
    have c := small_bill D.pal D.complete dis n
    have W : 5*T.card+2 ≤ 2*r :=
      le_trans (by gcongr) (D.compactH hr)
    have f := cover_arith (s:=s) (n:=U.card) W (by omega) big (by linarith only [l,c])
    omega
  by_cases a : s=1
  · exact notEx a ⟨T,sT,by omega,by rw [show U.card = 0 by omega,mul_zero] at l; omega⟩
  have u0 : U = ∅ := card_eq_zero.mp (by omega)
  have lt : T.card = 1 := by omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp lt
  have xH := sT (mem_singleton_self x)
  have nx := disjoint_right.mp D.disj xH
  have cl : G.IsClique (↑(insert x L) : Set V) := by
    have h (y : V) (hy : y ∈ L) : G.Adj x y := by
      by_contra! b
      simpa [u0] using sub x (mem_singleton_self _) y hy b
    intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|p <;> rcases mem_insert.mp hj with rfl|q
    · exact (ne rfl).elim
    · exact h _ q
    · exact (h _ p).symm
    · exact D.complete p q ne
  have e := D.cl _ (insert_subset_iff.mpr ⟨D.sub (D.high xH),D.lowpart.trans D.sub⟩) cl
  rw [card_insert_of_notMem nx] at e
  omega
lemma Divide.compactStop (D : Divide G X r a A u R H L) (hr : 6*u+2 ≤ r) :
    H.card = u ∧ Covers G H L 0 ∧ mass G H < u ∧
      ∀ x ∈ H, deg G (X\A) x ≤ R := by
  obtain ⟨s,sz⟩ := Nat.exists_eq_add_of_le D.order
  have cov := D.compactCover hr sz.symm (by rintro rfl; exact D.clean sz.symm)
  have h := D.compactH hr
  have q := hr
  have rr := D.hr
  have k : R+3=r+u := by have := D.rad; have := D.size; omega
  let b := 2*R-2*H.card
  have t : 2*H.card ≤ R := by omega
  have v : b + 2*H.card = 2*R := by unfold b; omega
  have a := D.bill cov b (by omega) (fun x hx y hy e => by have := D.point hx hy e; omega)
  have s0 := charge_arith (b:=b) D.pos q sz.symm k t v (by omega)
  subst s
  rw [add_zero] at sz
  have c : Covers G H L 0 := cov
  simp only [mul_zero,Nat.zero_div,sz] at a v
  have e : (∑ x ∈ H, (2*deg G (X \ A) x-b)) + mass G H < u := by
    linarith only [a,congrArg (u * ·) v,congrArg (u * ·) k]
  refine ⟨sz,c,by omega,fun x hx => ?_⟩
  have g := single_le_sum (f:=fun x => 2*deg G (X \ A) x-b)
    (fun _ _ => Nat.zero_le _) hx
  omega
lemma Divide.compactFail (D : Divide G X r a A u R H L) (hr : 6*u+2 ≤ r) : False := by
  obtain ⟨sz,cov,m,high⟩ := D.compactStop hr
  have k : R+3=r+u := by have := D.rad; have := D.size; omega
  have p := hr
  have rr := D.hr
  let b := 2*R+2-2*u
  have eq : b+2*u = 2*R+2 := by unfold b; omega
  have gain (x : V) (hx : x ∈ H) (y : V) (hy : y ∈ L) (xy : ¬ G.Adj x y) :
      b ≤ 2 * deg G (X \ A) x + 2 * changeOf G X A y := by
    have ne : x ≠ y := fun h => disjoint_right.mp D.disj hx (h.symm ▸ hy)
    have joint := D.exterior (D.high hx) (D.lowpart hy) ne xy
    have l := D.change (D.lowpart hy)
    have s := D.loss hy
    have v := deg_bound Gᶜ H y
    have w := D.rad
    by_cases less : deg Gᶜ H y < u
    · omega
    have adj : ∀ z ∈ H, Gᶜ.Adj y z := by
      have t : @Finset.filter V (Gᶜ.Adj y) (fun _ => Classical.propDecidable _) H = H :=
        eq_of_subset_of_card_le (@Finset.filter_subset V (Gᶜ.Adj y) (fun _ => Classical.propDecidable _) H)
          (sz.le.trans (le_of_not_gt less))
      exact (@Finset.filter_eq_self V (Gᶜ.Adj y) (fun _ => Classical.propDecidable _) H).mp t
    by_cases sm : u = 1
    · have := joint.2 (.inl sm); omega
    have e := mass_erase G hx
    have q := deg_self_compl G hx
    have z : 0 < deg Gᶜ H x := by omega
    unfold deg at z
    obtain ⟨z,hz⟩ := card_pos.mp z
    obtain ⟨hz,ez⟩ := @Finset.mem_filter V (Gᶜ.Adj x) (fun _ => Classical.propDecidable _) H z |>.mp hz
    have zy := adj z hz
    have t := joint.2 (.inr ⟨z,D.high hz,ez.1.symm,zy.1.symm,ez.2,zy.2,by
      have := high _ hz; omega⟩)
    omega
  have g := D.bill cov b (by omega) gain
  rw [sz,mul_zero] at g
  linarith only [g,congrArg (u * ·) eq,congrArg (u * ·) k,
    Nat.zero_le (mass G H), Nat.zero_le (∑ x ∈ H, (2*deg G (X \ A) x-b)),D.pos]
lemma Site.narrow (D : Site G X r a A u) (n : X.card ≤ a*r) : u ≤ 2 := by
  by_contra! hu
  have c := D.bad
  unfold Bound at c
  have k : (r+1)*X.card ≤ mass G X := by
    rw [mul_comm]
    exact cnt_sum G X X (r+1) (fun x hx => by have := D.low x hx; have := D.size; omega)
  have h := Nat.mul_le_mul_left (3*r-8) n
  have e : 3*r-8+8=3*r := by have := D.hr; omega
  linarith only [c,k,h,congrArg (· * X.card) e,congrArg (· * (a*r)) e,Nat.zero_le a]
lemma restricted (D : Core G r X a) (hr : 17 ≤ r)
    (lt : b < a) (sub : B ⊆ X) (cap : IndepCap G B b) : Bound G B r b := by
  induction b using Nat.strong_induction_on generalizing B with
  | h b ih =>
    by_contra bad
    have k : Sink G B r b :=
      ⟨hr,D.pal,D.cl.mono sub,cap,bad,fun c h _ s => ih c h (h.trans lt) (s.trans sub)⟩
    obtain ⟨A,m⟩ := k.pivot
    obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show r ≤ A.card+1 by have := m.wide; omega)
    have site : Site G B r b A u := ⟨m,e⟩
    have limit := site.narrow (D.strict lt _ sub cap)
    obtain ⟨R,H,L,d⟩ := site.divide
    exact d.compactFail (by omega)
lemma high_bound (D : Core G r X a) (hr : 17 ≤ r)
    (hi : r ≤ 2*a) : Bound G X r a := by
  by_contra bad
  have k : Sink G X r a :=
    ⟨hr,D.pal,D.cl,D.cap,bad,fun _ lt _ => restricted D hr lt⟩
  obtain ⟨A,m⟩ := k.pivot
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show r ≤ A.card+1 by have := m.wide; omega)
  have site : Site G X r a A u := ⟨m,e⟩
  have limit : u ≤ 2 := by
    by_contra! hu
    have c := cnt_sum G X X (r+1) (fun x hx => by have := m.low x hx; omega)
    change _ ≤ mass G X at c
    linarith only [D.pay,c,D.n,Nat.mul_le_mul_left r hi]
  obtain ⟨R,H,L,d⟩ := site.divide
  exact d.compactFail (by omega)
end Half
theorem Core.half17 (D : Core G r X a) (hr : 17 ≤ r) : 2*a < r := by
  by_contra! bad
  have p := Half.high_bound D hr bad
  unfold Half.Bound at p
  have w := D.pay
  rw [D.n] at p w
  have g := Nat.mul_le_mul_left (2*r-5) bad
  have e : 2*r-5+5=2*r := by omega
  linarith only [g,p,w,congrArg (r * ·) e,congrArg (a * ·) e,hr]
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
theorem Core.three17 (M : Core G r X a) (hr : 17 ≤ r) : Few G X r 3 := by
  intro A sub sz
  by_contra! h
  have c : Forced.Hub G X A r a := ⟨M,hr,sub,sz,h,M.half17 hr⟩
  have := M.lo
  exact c.impossible (fun _ => Half.restricted M hr (by omega))
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
lemma small_free (G : SimpleGraph V) (cap : IndepCap G (A∪B) r) (dj : Disjoint A B)
    (n : A.card + d = r) (t : ℕ) :
    4*t*B.card ≤ 4*t*cnt G B A + 2*mass G B + (mass G A+2*d)*t*(t+1) := by
  let S := B.filter fun x => deg G A x = 0
  have s : S ⊆ B := filter_subset ..
  have l : IndepCap G S (mass G A/2 + d) := by
    intro I si ind
    have e : cnt G I A = 0 := sum_eq_zero fun i hi => (mem_filter.mp (si hi)).2
    have di := dj.mono_right (si.trans s)
    have p := floor_mass (cap.mono (union_subset_union (show A ⊆ A from by rfl) (si.trans s))) 1
    rw [card_union_of_disjoint di,mass_union _ di,e,indep_mass ind] at p
    omega
  have e := floor_mass l t
  have h := mass_mono G s
  have k := cnt_sum G (B\S) A 1 (by
    intro i hi
    obtain ⟨hi,no⟩ := mem_sdiff.mp hi
    exact Nat.one_le_iff_ne_zero.mpr (fun m => no (mem_filter.mpr ⟨hi,m⟩)))
  have p := cnt_sdiff (G:=G) s A
  have c := card_sdiff_add_card_eq_card s
  have b := Nat.mul_le_mul_right (t*(t+1)) (Nat.div_mul_le_self (mass G A) 2)
  linarith only [e,h,b,Nat.mul_le_mul_left t (show B.card ≤ S.card+cnt G B A by omega)]
lemma others_mass (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) (j : Fin r) (X : Finset V) :
    ∑ k ∈ univ.erase j, mass (targetGraph color k) X = mass (targetGraph color j)ᶜ X := by
  simp only [mass_eq,← mul_sum,sum_other_colors]
  congr 2
  ext e
  simp
lemma others_cnt (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) (j : Fin r) (dj : Disjoint A B) :
    ∑ k ∈ univ.erase j, cnt (targetGraph color k) B A = cnt (targetGraph color j)ᶜ B A := by
  have h := others_mass color j (A∪B)
  simp only [mass_union _ dj,sum_add_distrib,← mul_sum,others_mass] at h
  omega
lemma Palette.mixed (C : Palette G r) (dj : Disjoint A B)
    (n : A.card + d = r) (t : ℕ) :
    4*t*(cnt G B A + d*B.card) ≤ 4*t*B.card + 2*mass Gᶜ B +
      (mass Gᶜ A+2*d*(r-1))*t*(t+1) := by
  obtain ⟨color,j,no,rfl⟩ := C.realized
  have h := sum_le_sum (s := univ.erase j) fun k _ =>
    small_free _ ((palette_of_no color k C.hr no).cap _) dj n t
  rw [sum_const,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,← sum_mul,
    sum_add_distrib,sum_const,others_cnt color j dj,others_mass,others_mass,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
  simp only [smul_eq_mul] at h
  have e : r-1+1=r := by have := C.hr; omega
  linarith only [h,congrArg (t * ·) (cnt_compl (targetGraph color j) dj),
    congrArg (fun i => t*B.card*i) e,congrArg (fun i => t*B.card*i) n]
namespace Core
variable {Z : ℕ}
lemma obstruction (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r) (t : ℕ) :
    4*t*r + 2*a ≤ 4*t*a + 2*a^2 + mass Gᶜ A*t*(t+1) := by
  obtain ⟨I,si,s,b⟩ := M.avoid sub n.le
  have d : Disjoint A I := disjoint_right.mpr fun _ h => (mem_sdiff.mp (si h)).2
  have p := M.pal.mixed d (d:=0) (by omega) t
  simp only [s,mul_zero,zero_mul,add_zero] at p
  have q := M.cap.le_of_cover b.sub b.ind s
    (B := A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at q
  have e := mass_upper Gᶜ I
  rw [s] at e
  linarith only [p,e,Nat.mul_le_mul_left (4*t) q]
lemma square_gap (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (g : 0 < Z) (z : Z < a) (y : a*(Z+1) ≤ r) : Z^2 < mass Gᶜ A := by
  let t := a/Z + 1
  have u : 2 ≤ t := by
    have : 1 ≤ a/Z := (Nat.le_div_iff_mul_le g).mpr (by simpa using z.le)
    exact Nat.succ_le_succ this
  have q : a ≤ t*Z := by
    have e := Nat.mod_add_div a Z
    have := Nat.mod_lt a g
    unfold t
    rw [add_mul,one_mul,mul_comm (a/Z)]
    omega
  have b : t*Z ≤ a+Z := by
    unfold t
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have j : (t*Z-a)^2 ≤ Z^2 := Nat.pow_le_pow_left (show t*Z-a≤Z by omega) _
  have s := Nat.sub_add_cancel q
  have m : t*(t+1)+2 ≤ 2*t^2 := by nlinarith
  by_contra! h
  linarith only [M.obstruction sub n t,Nat.mul_le_mul_left (4*t) y,j,
    congrArg (fun v => v^2) s,congrArg (· * a) s,
    Nat.mul_le_mul_right (Z^2) m,Nat.mul_le_mul_right (t*(t+1)) h,M.lo]
lemma boundZ (M : Core G r X a) (z : 0 < Z)
    (lo : ∀ i ∈ X, r+Z ≤ deg G X i + 1) :
    Z*a < r ∧ Z+3 ≤ a := by
  have q := cnt_sum G X X (r+Z-1) (fun i hi => by have := lo _ hi; omega)
  change _ ≤ mass G X at q
  have eq : r+Z-1+1=r+Z := by omega
  have ar := M.n
  rw [ar] at q
  have p := M.pay
  rw [ar] at p
  have ra : Z*a < r := by
    by_contra! n
    have j := Nat.mul_le_mul_left r n
    by_cases w : Z=1
    · have := M.hi; subst Z; omega
    linarith only [q,p,j,congrArg (fun m => (a*r+1)*m) eq,show 1<Z by omega]
  have t := M.pal.other_budget (by have := M.lo; omega) M.cap ar
  rw [ar] at t
  have hr := M.hr
  have h : r-1+1=r := by omega
  have e : a-1+1=a := by have := M.lo; omega
  have k : (a*r+1)*Z + (r-1)*(3*a-1) ≤ (a*r+1)*a := by
    have l : 3*a-1+1=3*a := by have := M.lo; omega
    linarith only [q,t,congrArg (fun m => (a*r+1)*m) eq,congrArg (· * (r*a*(a-1))) h,
      congrArg (fun m => r^2*a*m) e,congrArg (fun m => r*a*m) e,congrArg (fun m => (r-1)*m) l,
      congrArg (· * (4*a)) h,congrArg (· * (3*a)) h,h]
  refine ⟨ra,?_⟩
  by_contra! v
  have u := M.lo
  linarith only [k,Nat.mul_le_mul_left (a*r+1) (show a ≤ Z+2 by omega),
    Nat.mul_le_mul_left (r-1) (show 3*a-1+1=3*a by omega).le,
    congrArg (fun m => (r-1)*m) (show 3*a-1+1=3*a by omega),
    congrArg (· * (3*a)) h,h,Nat.mul_le_mul_left r u,Nat.mul_le_mul_right a hr,u,hr]
lemma fewZ (M : Core G r X a) (hr : 17 ≤ r) (z : 0 < Z) (k : Z*a < r) (u : Z+3 ≤ a) :
    Few G X r Z := by
  intro A s n
  by_cases e : Z ≤ 3
  · have := M.three17 hr A s n; omega
  have h := M.square_gap s n (Z:=Z-1) (by omega) (by omega) (by
    rw [Nat.sub_add_cancel (by omega),mul_comm]; exact k.le)
  have l : Z-1+1=Z := by omega
  nlinarith
theorem first (M : Core G r X a) (hr : 17 ≤ r) :
    ∃ x ∈ X, ∃ Z, 1 ≤ Z ∧ (block G X x).card = r+Z ∧
      (∀ i ∈ X, r+Z ≤ deg G X i + 1) ∧ Z*(Z+3) < r ∧
      Z*a < r ∧ Z+3 ≤ a ∧ Few G X r 3 ∧ Few G X r Z := by
  have ne : X.Nonempty := card_pos.mp (by rw [M.n]; omega)
  obtain ⟨i,hi,low⟩ := X.exists_min_image (deg G X) ne
  obtain ⟨Z,sz⟩ := Nat.exists_eq_add_of_le (show r ≤ deg G X i + 1 by have := M.mindeg hi; omega)
  have z : 1 ≤ Z := by have := M.mindeg hi; omega
  have lo (j : V) (hj : j ∈ X) : r+Z ≤ deg G X j+1 := by have := low j hj; omega
  obtain ⟨k,u⟩ := M.boundZ z lo
  exact ⟨i,hi,Z,z,by rw [block_card,sz],lo,lt_of_le_of_lt (Nat.mul_le_mul_left Z u) k,
    k,u,M.three17 hr,M.fewZ hr z k u⟩
end Core
end
end Local617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Launch
variable {V W : Type} {X Y C J L S H : Finset V} {x y i : V} {r a Z d K : ℕ} {δ P u k f m c α β b F : ℝ} {g e : V → ℝ} {G : Web V} {D : Arcs V W} {N : SimpleGraph V}
open Local617
lemma complement (h : Full (fromGraph N) C) : mass Nᶜ C = 0 := by
  apply indep_mass
  intro i hi j hj ne e
  exact e.2 ((h i hi j hj).resolve_left ne)
end Launch
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Strong
variable {c k z T Q F b : ℝ} {h s : V → ℝ}
namespace Sample
def sqFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)*c-f+u-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*t)
end Sample
end Strong
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Sharp
open Arcs
def Gap (X : Finset V) (l : V → ℝ) := ∀ i ∈ X, l i = 1 ∨ 2 ≤ l i
namespace Gap
lemma one (X : Finset V) : Gap X (fun _ => 1) := fun _ _ => .inl rfl
lemma lower (g : Gap X l) (i : V) (hi : i ∈ X) : 1 ≤ l i := by rcases g i hi with h|h <;> linarith
lemma update (g : Gap X l) (h : D.Ready G Y) (s : Y ⊆ X) :
    Gap ((X\Y).disjSum D.E) (D.newL l) := by
  rintro (i|i) hi
  · exact g i (mem_sdiff.mp (inl_mem_disjSum.mp hi)).1
  have a := inr_mem_disjSum.mp hi
  right
  change 2 ≤ l (D.fst i)+l (D.snd i)
  linarith only [g.lower _ (s (h.left _ a)),g.lower _ (s (h.right _ a))]
end Gap
end Sharp
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Climb
open Arcs Strong
variable {z γ c d e T J H P K Q k : ℝ}
lemma def_le (h : System G X w l δ a) (sub : Y ⊆ X)
    (v : D.Valid G Y w δ) : D.defect Y w l ≤ lengthCost X w l := by
  apply le_trans _ (len_mono h.pos.nn h.len sub)
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (sub_le_self _ (v.pay_nn _)) (sub_nonneg.mpr (h.len i (sub hi)))
end Climb
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Pool
open Arcs
variable {s q z b h : ℝ} {I : Finset V}
def join (D : Arcs V W) (E : Arcs V U) : Arcs V (W ⊕ U) where
  E := D.E.disjSum E.E
  fst := Sum.elim D.fst E.fst
  snd := Sum.elim D.snd E.snd
  wt := Sum.elim D.wt E.wt
lemma join_total (D : Arcs V W) (E : Arcs V U) :
    (join D E).total = D.total+E.total := by
  simp [total,join]
lemma join_ready (a : D.Ready G Y) (b : E.Ready G Y) : (join D E).Ready G Y := by
  constructor
  · rintro (e|e) he
    · exact a.pos _ (inl_mem_disjSum.mp he)
    · exact b.pos _ (inr_mem_disjSum.mp he)
  · rintro (e|e) he
    · exact a.left _ (inl_mem_disjSum.mp he)
    · exact b.left _ (inr_mem_disjSum.mp he)
  · rintro (e|e) he
    · exact a.right _ (inl_mem_disjSum.mp he)
    · exact b.right _ (inr_mem_disjSum.mp he)
  · rintro (e|e) he
    · exact a.gap _ (inl_mem_disjSum.mp he)
    · exact b.gap _ (inr_mem_disjSum.mp he)
lemma gather_join (D : Arcs V W) (E : Arcs V U) (v : W ⊕ U → ℝ) :
    gather (join D E).E (join D E).snd v =
      gather D.E D.snd (v ∘ Sum.inl)+gather E.E E.snd (v ∘ Sum.inr) := by
  ext i
  simp [join,gather]
  rfl
lemma join_load (D : Arcs V W) (E : Arcs V U) (v : W ⊕ U → ℝ) :
    (join D E).both v = D.both (v ∘ Sum.inl)+E.both (v ∘ Sum.inr) := by
  ext i
  simp [both,join,gather]
  exact add_add_add_comm _ _ _ _
lemma avoid {i : V} {f : W → V} {A : Finset W} (v : W → ℝ)
    (avoid : ∀ e ∈ A, f e ≠ i) : gather A f v i = 0 :=
  sum_eq_zero fun e he => if_neg (avoid e he)
def Within (D : Arcs V W) (I : Finset V) :=
  ∀ e ∈ D.E, D.fst e ∈ I ∧ D.snd e ∈ I
lemma Within.outside {i : V} (p : Within D I) (v : W → ℝ) (hi : i ∉ I) :
    D.both v i = 0 := by
  rw [both,Pi.add_apply,avoid (f:=D.fst) (i:=i) v (fun e he t => hi (t ▸ (p e he).1)),
    avoid (f:=D.snd) (i:=i) v (fun e he t => hi (t ▸ (p e he).2)),add_zero]
lemma join_valid (a : D.Valid G Y w δ) (b : E.Valid G Y w δ)
    (p : Within D I) (q : Within E C) (j : Disjoint I C) :
    (join D E).Valid G Y w δ := by
  refine ⟨join_ready a.toReady b.toReady,?_,?_⟩
  · intro i hi
    rw [pay,join_load,Pi.add_apply]
    by_cases u : i ∈ I
    · rw [q.outside _ (disjoint_left.mp j u),add_zero]
      exact a.le _ hi
    rw [p.outside _ u,zero_add]
    exact b.le _ hi
  intro v nv
  have fl : Nonneg D.E (v ∘ Sum.inl) := fun _ hi => nv _ (inl_mem_disjSum.mpr hi)
  have fr : Nonneg E.E (v ∘ Sum.inr) := fun _ hi => nv _ (inr_mem_disjSum.mpr hi)
  have e : normCost Y w ((join D E).both v) =
      normCost Y w (D.both (v ∘ Sum.inl)) + normCost Y w (E.both (v ∘ Sum.inr)) := by
    rw [join_load,normCost,normCost,normCost,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases u : i ∈ I
    · simp [q.outside _ (disjoint_left.mp j u)]
    simp [p.outside _ u]
  have t : normCost (join D E).E (join D E).wt v =
      normCost D.E D.wt (v ∘ Sum.inl) + normCost E.E E.wt (v ∘ Sum.inr) := by
    simp [normCost,join]
  rw [e,t,gather_join,sq_add]
  have nr := rect_nn (G:=G) (X:=Y) (Y:=Y) (fun i _ => gather_nn D.snd fl i)
    (fun i _ => gather_nn E.snd fr i)
  linarith only [a.test _ fl,b.test _ fr,nr]
lemma bonus (a : D.Ready G Y) (b : E.Ready G Y)
    (j : ∀ e ∈ E.E, ∀ i ∈ (join D E).E, G.link (E.snd e) ((join D E).snd i)) :
    E.total*(join D E).total ≤ (join D E).returned G Y := by
  let R := join D E
  have r := join_ready a b
  have price (i : V) : 0 ≤ load G Y R.pay i := by
    exact sum_nonneg fun x _ => mul_nonneg (r.pay_nn x) (G.nn ..)
  have right (e) (he : e ∈ E.E) : R.total ≤ load G Y R.pay (E.snd e) := by
    have at_e : (∑ x ∈ Y,gather R.E R.snd R.wt x * G.hit (E.snd e) x) = R.total := by
      rw [gather_sum r.right]
      exact sum_congr rfl fun i hi => by rw [Web.on (j e he i hi),mul_one]
    rw [← at_e]
    refine sum_le_sum fun i _ => ?_
    simp only [R,pay,both,Pi.add_apply] at *
    linarith only [mul_nonneg (G.nn (E.snd e) i) (gather_nn (join D E).fst r.pos.nn i)]
  rw [returned,rect_load,gather_sum r.right]
  simp only [join,sum_disjSum,Sum.elim_inl,Sum.elim_inr]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg fun i hi => mul_nonneg (a.pos i hi).le (price _)
  change E.total*R.total ≤ _
  rw [total,sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (right _ hi) (b.pos _ hi).le
lemma pair_diff (X : Finset V) (v : V → ℝ) :
    (∑ i ∈ X,∑ j ∈ X,(v i-v j)^2) =
      2*((X.card:ℝ)*(∑ i ∈ X, v i^2)-(∑ i ∈ X,v i)^2) := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring
lemma pooled (F C : Finset V) (v : V → V → ℝ) {B : ℝ} (j : (C.card:ℝ) ≤ B) :
    (F.card:ℝ)*(∑ i ∈ F, (∑ x ∈ C,v i x)^2) +
      B*(∑ x ∈ C,(∑ i ∈ F,v i x)^2) ≤
    B*F.card*(∑ i ∈ F, ∑ x ∈ C, v i x^2)+(∑ i ∈ F, ∑ x ∈ C, v i x)^2 := by
  have h : (∑ i ∈ F,∑ k ∈ F,((∑ x ∈ C,v i x)-(∑ x ∈ C,v k x))^2) ≤
      B*(∑ i ∈ F, ∑ k ∈ F, ∑ x ∈ C, (v i x-v k x)^2) := by
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => sq_sum_le_card_mul_sum_sq.trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_right j (sum_nonneg fun _ _ => sq_nonneg _)
  rw [pair_diff] at h
  have q : (∑ i ∈ F, ∑ k ∈ F, ∑ x ∈ C, (v i x-v k x)^2) =
      2*((F.card:ℝ)*(∑ i ∈ F, ∑ x ∈ C,v i x^2)-(∑ x ∈ C, (∑ i ∈ F, v i x)^2)) := by
    rw [sum_comm (s:=F) (t:=C)]
    rw [mul_sum (a:=(F.card:ℝ))]
    rw [← sum_sub_distrib,mul_sum]
    simp_rw [sum_comm (s:=F) (t:=C)]
    exact sum_congr rfl fun x hx => pair_diff F (fun i => v i x)
  rw [q] at h
  linarith only [h]
def holes (G : Web V) (C : Finset V) (i : V) :=
  C.filter fun j => ¬ G.link i j
def edges (G : Web V) (F C : Finset V) :=
  (F ×ˢ C).filter fun e => ¬ G.link e.1 e.2
def unitCost (F : Finset V) (B f : ℝ) := (F.card:ℝ)+(1-F.card/B)*f
def outer (G : Web V) (F C : Finset V) (δ B : ℝ) : Arcs V (V × V) :=
  ⟨edges G F C,Prod.fst,Prod.snd,fun e => δ/unitCost F B (holes G C e.1).card⟩
def val (G : Web V) (v : V × V → ℝ) (i j : V) :=
  if G.link i j then 0 else v (i,j)
lemma edges_sum (v : V × V → ℝ) :
    (∑ e ∈ edges G F C,v e) = ∑ i ∈ F,∑ j ∈ holes G C i,v (i,j) := by
  simp only [edges,holes,sum_filter,sum_product]
lemma val_sum (v : V × V → ℝ) (i : V) :
    (∑ j ∈ C,val G v i j) = ∑ j ∈ holes G C i,v (i,j) := by
  simp [val,holes,sum_filter]
lemma val_sq (v : V × V → ℝ) (i : V) :
    (∑ j ∈ C,(val G v i j)^2) = ∑ j ∈ holes G C i,v (i,j)^2 := by
  simp [val,holes,sum_filter,ite_pow]
lemma left (G : Web V) (F C : Finset V) (v : V × V → ℝ) (i : V) :
    gather (edges G F C) Prod.fst v i =
      if i ∈ F then ∑ j ∈ holes G C i, v (i,j) else 0 := by
  rw [gather,edges_sum]
  by_cases h : i ∈ F
  · rw [if_pos h,sum_eq_single_of_mem i h]
    · simp
    · intro j _ e
      simp [e]
  rw [if_neg h]
  exact sum_eq_zero fun j hj => sum_eq_zero fun k _ => if_neg
    (show (j,k).1 ≠ i from fun e => h (e ▸ hj))
lemma right (G : Web V) (F C : Finset V) (v : V × V → ℝ) (j : V) :
    gather (edges G F C) Prod.snd v j =
      if j ∈ C then ∑ i ∈ F,val G v i j else 0 := by
  rw [gather,edges_sum]
  simp [holes,val]
  by_cases h : j ∈ C
  · simp [h,ite_not]
  simp [h]
lemma edges_mem {e : V × V} (h : e ∈ edges G F C) :
    e.1 ∈ F ∧ e.2 ∈ C ∧ ¬ G.link e.1 e.2 := by
  simpa [edges,and_assoc] using h
lemma outer_within {B : ℝ} :
    Within (outer G F C δ B) (F ∪ C) :=
  fun _ he => ⟨mem_union_left _ (edges_mem he).1,mem_union_right _ (edges_mem he).2.1⟩
structure Batch (G : Web V) (Y F C : Finset V) (δ B : ℝ) : Prop where
  cl : Full G C
  sf : F ⊆ Y
  sc : C ⊆ Y
  dis : Disjoint F C
  pd : 0 < δ
  rate : 1-δ=δ*B
  nz : 0 < (F.card:ℝ)
  uf : (F.card:ℝ) ≤ B
  uc : (C.card:ℝ) ≤ B
namespace Batch
variable {B : ℝ} (m : Batch G Y F C δ B)
include m
lemma pos : 0 < B := m.nz.trans_le m.uf
lemma reduce : (F.card:ℝ)/B ≤ 1 := (div_le_one m.pos).mpr m.uf
lemma unit (n : ℕ) : (F.card:ℝ) ≤ unitCost F B n :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr m.reduce) (by positivity))
lemma cost (i : V) : ((holes G C i).card:ℝ) ≤ unitCost F B (holes G C i).card := by
  have b : ((holes G C i).card:ℝ) ≤ B :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans m.uc
  unfold unitCost
  have r := mul_le_mul_of_nonneg_left b (div_nonneg m.nz.le m.pos.le)
  rw [div_mul_cancel₀ _ m.pos.ne'] at r
  linarith only [r]
lemma ready : (outer G F C δ B).Ready G Y := by
  refine ⟨fun _ _ => div_pos m.pd (m.nz.trans_le (m.unit _)),?_,?_,?_⟩
  · exact fun _ he => m.sf (edges_mem he).1
  · exact fun _ he => m.sc (edges_mem he).2.1
  · exact fun _ he => (edges_mem he).2.2
lemma le (i : V) : (outer G F C δ B).pay i ≤ δ := by
  rw [pay,both,Pi.add_apply]
  simp only [outer,left,right]
  by_cases hi : i ∈ F
  · rw [if_pos hi,if_neg (disjoint_left.mp m.dis hi),add_zero,sum_const,nsmul_eq_mul]
    rw [← mul_div_assoc,div_le_iff₀ (m.nz.trans_le (m.unit _)),mul_comm _ δ]
    exact mul_le_mul_of_nonneg_left (m.cost i) m.pd.le
  rw [if_neg hi,zero_add]
  split
  · have p : (∑ j ∈ F, δ/(F.card:ℝ))=δ := by
      rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ m.nz.ne']
    refine le_trans (sum_le_sum fun j hj => ?_) p.le
    unfold val
    split
    · exact div_nonneg m.pd.le m.nz.le
    · exact div_le_div_of_nonneg_left m.pd.le m.nz (m.unit _)
  exact m.pd.le
lemma norm (v : V × V → ℝ) :
    (∑ i ∈ Y,((outer G F C δ B).both v i)^2) =
     (∑ i ∈ F,(∑ j ∈ C,val G v i j)^2) + (∑ j ∈ C,(∑ i ∈ F,val G v i j)^2) := by
  have lf : (∑ i ∈ Y, (gather (edges G F C) Prod.fst v i)^2) =
       (∑ i ∈ F,(∑ j ∈ C,val G v i j)^2) := by
    rw [← sum_subset m.sf (f:=fun i => (gather (edges G F C) Prod.fst v i)^2)
      (by intro x _ hx; simp [left,hx])]
    exact sum_congr rfl fun i hi => by rw [left,if_pos hi,val_sum]
  have rt : (∑ j ∈ Y,(gather (edges G F C) Prod.snd v j)^2) =
       (∑ j ∈ C,(∑ i ∈ F,val G v i j)^2) := by
    rw [← sum_subset m.sc (f:=fun i => (gather (edges G F C) Prod.snd v i)^2)
      (by intro x _ hx; simp [right,hx])]
    exact sum_congr rfl fun j hj => by rw [right,if_pos hj]
  rw [← lf,← rt,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [outer,both,Pi.add_apply,left,right]
  by_cases h : i ∈ F
  · simp [disjoint_left.mp m.dis h]
  simp [h]
lemma form (v : V × V → ℝ) (nv : Nonneg (edges G F C) v) :
    (∑ i ∈ F,∑ j ∈ C,val G v i j)^2 ≤ sq G Y (gather (edges G F C) Prod.snd v) := by
  let f := gather (edges G F C) Prod.snd v
  have d : Nonneg (Y\C) f := fun i _ => gather_nn _ nv i
  have q : Nonneg C f := fun i _ => gather_nn _ nv i
  have r := sq_split G m.sc f
  rw [sq_full m.cl] at r
  have x : (∑ j ∈ C, f j) = ∑ i ∈ F,∑ j ∈ C,val G v i j := by
    rw [sum_comm (s:=F) (t:=C)]
    unfold f
    exact sum_congr rfl fun j hj => by rw [right,if_pos hj]
  rw [← x]
  change _ ≤ sq G Y f
  linarith only [r,rect_nn G q d,rect_nn G d d,show rect G (Y\C) (Y\C) f f=sq G (Y\C) f by rfl]
lemma funds (v : V × V → ℝ) :
    B*F.card*(∑ i ∈ F,∑ j ∈ C,(val G v i j)^2) +
      (B-F.card)*(∑ i ∈ F,(∑ j ∈ C,val G v i j)^2) ≤
    (1-δ)*normCost (outer G F C δ B).E (outer G F C δ B).wt v := by
  simp only [normCost,outer]
  rw [edges_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [val_sum,val_sq]
  let h := (holes G C i).card
  have spot : (1-δ)*(∑ j ∈ holes G C i,v (i,j)^2/(δ/unitCost F B h)) =
      (B*F.card+(B-F.card)*h)*(∑ j ∈ holes G C i,v (i,j)^2) := by
    rw [← sum_div,m.rate]
    unfold unitCost
    have := m.pd
    have := m.pos
    field_simp
  rw [spot]
  have e := mul_le_mul_of_nonneg_left
    (sq_sum_le_card_mul_sum_sq (s:=holes G C i) (f:=fun j => v (i,j))) (sub_nonneg.mpr m.uf)
  dsimp [h]
  linarith only [e]
lemma valid : (outer G F C δ B).Valid G Y (fun _ => δ) δ := by
  refine ⟨m.ready,fun i _ => m.le i,?_⟩
  intro v nv
  rw [normCost,← sum_div,m.rate,show ∀ x, δ*B*(x/δ)=B*x by
    intro x; have := m.pd; field_simp, m.norm]
  have f := m.funds v
  rw [m.rate] at f
  change _ ≤ _+sq G Y (gather (edges G F C) Prod.snd v)
  linarith only [pooled F C (val G v) m.uc,m.form v nv,f]
lemma mass (k : ℝ) (lo : ∀ i ∈ F, k ≤ ((holes G C i).card:ℝ))
    (nk : 0 ≤ k) :
    δ*(F.card*k/unitCost F B k) ≤ (outer G F C δ B).total := by
  have uk : 0 < unitCost F B k := m.nz.trans_le
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr m.reduce) nk))
  have s : (∑ _i ∈ F,δ*k/unitCost F B k) = δ*(F.card*k/unitCost F B k) := by
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [← s,total,outer]
  dsimp only
  rw [edges_sum]
  refine sum_le_sum fun i hi => ?_
  dsimp only
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ uk (m.nz.trans_le (m.unit _))]
  unfold unitCost
  linarith only [mul_le_mul_of_nonneg_left (lo i hi) (mul_nonneg m.pd.le m.nz.le)]
end Batch
end Pool
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Pool
open Arcs Local617
variable {S I : Finset V} {z h T B : ℝ} {Z H : ℕ} {N : SimpleGraph V}
lemma card_holes (N : SimpleGraph V) (S : Finset V) (i : V) :
    (holes (fromGraph N) S i).card = deg Nᶜ S i := by
  unfold deg
  apply congrArg Finset.card
  ext j
  simp [holes,fromGraph,SimpleGraph.compl_adj]
lemma missing_count (N : SimpleGraph V) (S : Finset V) :
    (edges (fromGraph N) S S).card = mass Nᶜ S := by
  have t := edges_sum (G:=fromGraph N) (F:=S) (C:=S) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_holes] at t
  unfold mass cnt
  exact_mod_cast t
variable [Fintype V]
def before (e : V × V) := Fintype.equivFin V e.1 < Fintype.equivFin V e.2
def pins (G : Web V) (S : Finset V) :=
  (edges G S S).filter before
lemma flip {e : V × V} (h : e ∈ edges G S S) :
    e.swap ∈ edges G S S ∧ (before e.swap ↔ ¬ before e) := by
  obtain ⟨a,b,c⟩ := edges_mem h
  have d : Fintype.equivFin V e.1 ≠ Fintype.equivFin V e.2 :=
    fun he => c (by rw [(Fintype.equivFin V).injective he]; exact G.diag _)
  constructor
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,fun t => c (G.sym t)⟩
  · exact ⟨fun t => not_lt.mpr (le_of_lt t),fun t => lt_of_le_of_ne (not_lt.mp t) d.symm⟩
lemma two_pins (G : Web V) (S : Finset V) :
    2*(pins G S).card = (edges G S S).card := by
  have b : (pins G S).card = ((edges G S S).filter fun i => ¬ before i).card := by
    refine card_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_
      (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _)
    · intro i hi
      obtain ⟨s,t⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(flip s).1, fun he => (flip s).2.mp he t⟩
    intro i hi
    obtain ⟨s,t⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(flip s).1,(flip s).2.mpr t⟩
  rw [two_mul, show (pins G S).card+(pins G S).card =
      (pins G S).card+((edges G S S).filter fun i => ¬ before i).card by rw [← b]]
  exact card_filter_add_card_filter_not _
end Pool
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Wall
open Local617
variable {y c M n d a z j l u h Z H U L A : ℕ} {x e p : ℝ}
def unit (n : ℕ) : ℝ := (n:ℝ)/100000
end Wall
end
end Packet617
end Bounty

namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Arcs
lemma Valid.margin_nn (h : D.Valid G Y w δ) (nf : Nonneg Y f) : 0 ≤ D.margin Y w f :=
  sum_nonneg fun _ hi => mul_nonneg (h.residual _ hi) (nf _ hi)
end Arcs
namespace Bay
structure Span (δ : ℝ) : Prop where
  large : 0.01428 ≤ δ
  small : 46*δ ≤ 1
lemma Span.top (s : Span δ) : δ ≤ 0.02174 := by linarith only [s.small]
lemma Span.pd (s : Span δ) : 0 < δ := by linarith only [s.large]
end Bay
namespace Coast
def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) :=
  energy G X w a+1.625*lengthCost X w l ≤ 1
end Coast
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Mast
open Bay (Span)
variable {δ X Y U V : ℝ}
def quad (δ : ℝ) := 0.515+8.2*δ
def tilt (δ : ℝ) := 1.52+11.53*δ
def phi (δ Q T : ℝ) := Q*(1.08+quad δ*Q)+T*(2.023+tilt δ*Q+T)
namespace SpanPrice
variable (s : Span δ)
include s
lemma lw : 0.63 ≤ quad δ := by unfold quad; linarith only [s.large]
lemma pw : 0 < quad δ := by linarith only [lw s]
lemma lt : 1.68 ≤ tilt δ := by unfold tilt; linarith only [s.large]
lemma ut : tilt δ ≤ 1.8 := by unfold tilt; linarith only [s.top]
lemma pt : 0 < tilt δ := by linarith only [lt s]
end SpanPrice
open SpanPrice
lemma phi_diff (δ X Y U V : ℝ) :
    phi δ Y V-phi δ X U =
      (Y-X)*(1.08+quad δ*(X+Y)+tilt δ*V)+(V-U)*(2.023+tilt δ*X+U+V) := by
  unfold phi; ring
lemma phi_rise (s : Span δ) (nx : 0 ≤ X) (xy : X ≤ Y) (u : -0.05 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have k : 0 ≤ 1.08+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_nonneg (pw s).le (add_nonneg nx (nx.trans xy)),
      mul_le_mul_of_nonneg_left u (pt s).le,ut s]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) k]
end Mast
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
namespace Mast
def Limit (δ A T M : ℝ) : Prop :=
  M ≤ 2*δ ∧ M ≤ δ*phi δ (A+M) T
def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  Limit δ (energy G X w a) (lengthCost X w l) ((∑ i ∈ X,w i)-(a:ℝ))
def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, System N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → 0 < b → Coast.Safe N Y v t b → Target N Y v t δ b
end Mast
end
end Packet617
end Bounty

namespace Bounty
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
namespace Bloom
variable {Z h m : ℕ} {F : Finset V}
def first (G : SimpleGraph V) (X A I : Finset V) :=
  ∀ J : Finset V, J ⊆ X\A → J.card = I.card → G.IsIndepSet (J:Set V) →
    cnt G I A ≤ cnt G J A
lemma pick (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r) :
    ∃ I ⊆ X\A, I.card = a ∧ Base G X I ∧ first G X A I := by
  let P := (X\A).powerset.filter (fun J : Finset V => J.card=a ∧ G.IsIndepSet (J:Set V))
  have e : P.Nonempty := by
    obtain ⟨I,si,k,b⟩ := M.avoid sub n.le
    exact ⟨I,mem_filter.mpr ⟨mem_powerset.mpr si,k,b.ind⟩⟩
  obtain ⟨I,hi,l⟩ := P.exists_min_image (fun J => cnt G J A) e
  obtain ⟨si,k,ind⟩ := mem_filter.mp hi
  have s := mem_powerset.mp si
  refine ⟨I,s,k,⟨s.trans sdiff_subset,ind,by rw [k]; exact M.cap⟩,?_⟩
  intro J sj e i
  exact l J (mem_filter.mpr ⟨mem_powerset.mpr sj,e.trans k,i⟩)
lemma contact (si : I ⊆ X\A) (m : Base G X I) (f : first G X A I) (hi : i ∈ I)
    (hx : x ∈ row G (X\A) I i) : deg G A i ≤ deg G A x := by
  obtain ⟨xx,px⟩ := mem_filter.mp hx
  have y (u : V) (hu : u ∈ I.erase i) : x ≠ u ∧ ¬ G.Adj x u := by
    obtain ⟨ni,vi⟩ := mem_erase.mp hu
    have n : u ∉ Davis617.support G I x := by simpa [px] using ni
    exact ⟨fun e => n (mem_filter.mpr ⟨vi,.inl e.symm⟩),
      fun e => n (mem_filter.mpr ⟨vi,.inr e.symm⟩)⟩
  have nx : x ∉ I.erase i := fun h => (y x h).1 rfl
  have p : G.IsIndepSet (↑(insert x (I.erase i)) : Set V) :=
    indep_insert (fun _ u _ v => m.ind (mem_erase.mp u).2 (mem_erase.mp v).2)
      (fun _ h => (y _ h).2)
  have a := f _ (insert_subset_iff.mpr ⟨xx,(erase_subset _ _).trans si⟩)
    ((card_insert_of_notMem nx).trans (card_erase_add_one hi)) p
  rw [cnt_insert G nx] at a
  have b := cnt_erase G A hi
  omega
lemma charge (M : Core G r X a) (n : A.card=r) (small : mass Gᶜ A ≤ 2*h)
    (si : I ⊆ X\A) (m : Base G X I) (f : first G X A I) (hi : i ∈ I) :
    (row G (X\A) I i).card * deg G A i ≤ (row G (X\A) I i).card + h := by
  let W := row G (X\A) I i
  have b : Base G (X\A) I := ⟨si,m.ind,m.cap.mono sdiff_subset⟩
  have c : mass Gᶜ W = 0 := indep_mass ((isIndepSet_compl G).mpr (b.row_cl hi))
  have dj : Disjoint A W :=
    disjoint_right.mpr (fun _ hy => (mem_sdiff.mp (row_sub G (X\A) I i hy)).2)
  have j := M.pal.small_mass (A∪W)
  rw [mass_union _ dj,card_union_of_disjoint dj,c,n] at j
  have p := cnt_compl G dj
  rw [n] at p
  have u := cnt_sum G W A _ (fun _ hy => contact si m f hi hy)
  change W.card * _ ≤ W.card + h
  linarith only [j,p,u,small,congrArg (· * W.card)
    (show r-1+1=r by have := M.hr; omega)]
lemma pair (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*h)
    (hx : x ∈ A) (hy : y ∈ A) (ne : y ≠ x) (bad : ¬G.Adj x y) :
    3*r ≤ deg G X x+1+(deg G X y+1)+h := by
  have ma := M.lo
  have c : PairBound G X ((a-2)*r) := by
    have v : IndepCap G X (a-2+2) := by rw [Nat.sub_add_cancel (by omega)]; exact M.cap
    exact v.pair_bound (M.strict (by omega))
  have b := c.outside sub hx hy ne.symm bad
  have w := card_sdiff_add_card_eq_card sub
  have k := M.n
  have g := congrArg (· * r) (show a-2+2=a by omega)
  rw [add_mul] at g
  have sl := mass_erase Gᶜ hx
  have sl' := mass_erase Gᶜ (show y ∈ A.erase x from mem_erase.mpr ⟨ne,hy⟩)
  have eq := deg_erase_loss Gᶜ A x y
  have dx := deg_self_compl G hx
  have dy := deg_self_compl G hy
  have ex := deg_split G sub x
  have ey := deg_split G sub y
  omega
lemma local_charge (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*h)
    (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) :
    r*(r+Z)+(r-(2*Z+h)) ≤ cnt G A X+r := by
  have hr := M.hr
  have c : ¬ G.IsClique (A:Set V) := fun e => by have := M.cl A sub e; omega
  have w : ∃ x ∈ A, ∃ y ∈ A, y ≠ x ∧ ¬G.Adj x y := by
    by_contra! d
    exact c fun i hi j hj ne => d i hi j hj ne.symm
  obtain ⟨x,hx,y,hy,ne,bad⟩ := w
  have yx := mem_erase.mpr ⟨ne,hy⟩
  have u := pair M sub n small hx hy ne bad
  have f := cnt_erase G X hx
  have g := cnt_erase G X yx
  have b := card_erase_add_one hx
  have d := card_erase_add_one yx
  have v := cnt_sum G ((A.erase x).erase y) X (r+Z-1) (fun i hi =>
    by have := lo i (sub (mem_of_mem_erase (mem_of_mem_erase hi))); omega)
  rw [n] at b
  have e : ((A.erase x).erase y).card+2=r := by omega
  have er : ((A.erase x).erase y).card * (r+Z-1) + r+2*(r+Z)=r*(r+Z)+2 := by
    have q : r+Z-1+1=r+Z := by omega
    linarith only [congrArg (· * (r+Z)) e,congrArg (((A.erase x).erase y).card * ·) q,e]
  have l := lo x (sub hx)
  have j := lo y (sub hy)
  omega
lemma row_bound (M : Core G r X a) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*h) (si : I ⊆ X\A)
    (m : Base G X I) (f : first G X A I) (hi : i ∈ I) (u : 2 ≤ deg G A i) :
    (row G (X\A) I i).card + deg G A i ≤ h+2 := by
  have c := charge M n small si m f hi
  have d : Base G (X\A) I := ⟨si,m.ind,m.cap.mono sdiff_subset⟩
  have l := card_pos.mpr (show (row G (X\A) I i).Nonempty from ⟨i,d.row_mem hi⟩)
  obtain ⟨k,he⟩ := Nat.exists_eq_add_of_le u
  rw [he] at c ⊢
  linarith only [c,Nat.mul_le_mul_right k l]
structure Record (r Z a h m e : ℕ) : Prop where
  ma : m ≤ a
  bal : ∀ t : ℕ, 2*t*r+m ≤ 2*t*a+m^2+h*t*(t+1)
  row : 2*(a*r+1-r)+2*r+(r-(2*Z+h)) ≤
    (a-m)*r+m*(h+2)+a*(r+Z)+e
  pay : e+Z*(a*r+1) ≤ r^2+1
  alt : e+Z*(a*r+1)+(r-1)*(3*a-1) ≤ (a*r+1)*a
lemma record (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*h)
    (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) :
    ∃ m e, Record r Z a h m e := by
  obtain ⟨I,si,na,b,f⟩ := pick M sub n
  have si' := si.trans sdiff_subset
  have hr := M.hr
  let P := I.filter (fun i => 2 ≤ deg G A i)
  have sp : P ⊆ I := filter_subset ..
  have cn := card_sdiff_add_card_eq_card sp
  have c : cnt G (I\P) A ≤ a-P.card := by
    refine le_trans (sum_le_card_nsmul _ _ 1 ?_) ?_
    · intro i hi
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      simp [P,u] at v
      omega
    rw [smul_eq_mul,mul_one]
    omega
  have cover := M.cap.le_of_cover b.sub b.ind na
    (B:=A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at cover
  have k := cnt_sdiff (G:=G) sp A
  have l : r + P.card ≤ a + cnt G P A := by omega
  have u := cnt_sum G X X (r+Z-1) (fun i hi => by have := lo i hi; omega)
  change _ ≤ mass G X at u
  have er : X.card*(r+Z-1)+X.card=X.card*(r+Z) := by
    rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le
    (show X.card*(r+Z) ≤ mass G X + X.card by omega)
  refine ⟨P.card,e,by rw [← na]; exact card_le_card sp,?_,?_,?_,?_⟩
  · intro t
    have dj : Disjoint A P :=
      disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si (sp hy))).2
    have g := M.pal.mixed dj (d:=0) (by omega) t
    linarith only [g,mass_upper Gᶜ P,Nat.mul_le_mul_left (4*t) l,
      Nat.mul_le_mul_right (t*(t+1)) small]
  · let R := row G (X\A) I
    have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
    have sr : (∑ i ∈ P,(R i).card)+cnt G P A ≤ P.card*(h+2) := by
      rw [cnt,← sum_add_distrib]
      exact sum_le_card_nsmul _ _ _ (fun i hi =>
        row_bound M n small si b f (sp hi) (mem_filter.mp hi).2)
    have sf : (∑ i ∈ I\P,(R i).card) ≤ (I\P).card*(r-1) :=
      sum_le_card_nsmul _ _ _ (fun i hi => M.cl _ ((row_sub G _ _ _).trans sdiff_subset)
        (w.row_cl (mem_sdiff.mp hi).1))
    have rs := sum_sdiff (f:=fun i => (R i).card) sp
    have nr : (I\P).card*(r-1)+(I\P).card = (a-P.card)*r := by
      rw [← mul_add_one,Nat.sub_add_cancel (by omega),card_sdiff_of_subset sp,na]
    have bound : (∑ i ∈ I,(R i).card)+r ≤ (a-P.card)*r+P.card*(h+2) := by omega
    have o := row_total w
    have num := card_sdiff_add_card_eq_card sub
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,na,card_sdiff_of_subset sub,n,M.n] at o
    have fc : cnt G I (X\A) + cnt G I A = cnt G I X := by
      unfold cnt
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => deg_split G sub i)
    change 2*(a*r+1-r) ≤ (∑ i ∈ I, (R i).card)+(cnt G I (X\A)+a) at o
    have right : 2*(a*r+1-r)+2*r ≤ (a-P.card)*r+P.card*(h+2)+(cnt G I X+a) := by omega
    have dj : Disjoint A I := disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si hy)).2
    have sx : A∪I ⊆ X := union_subset sub si'
    have all := cnt_sdiff (G:=G) sx X
    unfold cnt at all
    rw [sum_union dj] at all
    change cnt G (X\(A∪I)) X+(cnt G A X+cnt G I X)=mass G X at all
    have ord := cnt_sum G (X\(A∪I)) X (r+Z-1)
      (fun i hi => by have := lo i (mem_sdiff.mp hi).1; omega)
    have eq := card_sdiff_add_card_eq_card sx
    rw [card_union_of_disjoint dj,n,na] at eq
    have ar : (X\(A∪I)).card*(r+Z-1)+(X\(A∪I)).card+(r+a)*(r+Z)=X.card*(r+Z) := by
      rw [← mul_add_one,Nat.sub_add_cancel (by omega),← add_mul,eq]
    linarith only [right,all,he,ord,ar,eq,local_charge M sub n small lo]
  · rw [M.n] at he
    have g := M.pay
    rw [M.n] at g
    linarith only [g,he]
  have g := M.pal.other_budget (by have := M.lo; omega) M.cap M.n
  rw [M.n] at he g
  have h : r-1+1=r := by omega
  have c : a-1+1=a := by have := M.lo; omega
  have k : 3*a-1+1=3*a := by have := M.lo; omega
  linarith only [g,he,congrArg (fun m => m*(r*a*(a-1))) h,
    congrArg (fun m => r^2*a*m) c,congrArg (fun m => r*a*m) c,congrArg (fun m => (r-1)*m) k,
    congrArg (· * (4*a)) h,congrArg (· * (3*a)) h,h]
def limit (r Z a : ℕ) :=
  min (r^2+1-Z*(a*r+1)) ((a*r+1)*a-(Z*(a*r+1)+(r-1)*(3*a-1)))
def bound (r Z a h : ℕ) :=
  min a ((a*Z+limit r Z a-(2+(r-(2*Z+h))))/(r-(h+2)))
def omitAt (r Z a h : ℕ) : Bool :=
  let t := (r-a)/h
  let m := bound r Z a h
  decide (h+2 < r ∧ 2*t*a+m^2+h*t*(t+1) < 2*t*r+m)
lemma excludes {e : ℕ} (hd : 0 < a) (b : Record r Z a h m e)
    (p : omitAt r Z a h) : False := by
  unfold omitAt at p
  dsimp only [decide_eq_true_eq] at p
  have l := of_decide_eq_true p
  have e1 : e ≤ limit r Z a :=
    le_min (by have := b.pay; omega) (by have := b.alt; omega)
  have u : m ≤ bound r Z a h := by
    apply le_min b.ma
    refine (Nat.le_div_iff_mul_le (by have := l.1; omega)).mpr ?_
    have z := b.row
    have v : r ≤ a*r+1 := by nlinarith
    have eq := Nat.sub_add_cancel v
    have q := Nat.sub_add_cancel b.ma
    have g := Nat.sub_add_cancel l.1.le
    have s : m*(r-(h+2))+(2+(r-(2*Z+h))) ≤ a*Z+limit r Z a := by
      linarith only [z,e1,eq,congrArg (· * r) q,congrArg (m * ·) g]
    omega
  have y : m^2+bound r Z a h ≤ (bound r Z a h)^2 + m := by
    rcases eq_or_lt_of_le u with f|f
    · rw [f]
    nlinarith
  linarith only [b.bal ((r-a)/h),l.2,y]
lemma few [Fintype V] (M : Core G r X a) (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1)
    (p : omitAt r Z a h) : Few G X r (h+1) := by
  intro A s n
  by_contra! v
  have ce := Packet617.Pool.two_pins (Packet617.fromGraph G) A
  rw [Packet617.Pool.missing_count] at ce
  obtain ⟨_,_,b⟩ := record M s n (h:=h) (by omega) lo
  exact excludes (by have := M.lo; omega) b p
def test (r Z H : ℕ) : Bool :=
  decide (1 ≤ H) && (List.range (r/Z+1)).all fun a =>
    decide (a < Z+3 ∨ r ≤ Z*a) || omitAt r Z a (H-1)
lemma tested [Fintype V] (M : Core G r X a) (nz : 1 ≤ Z) (za : Z*a < r) (pa : Z+3 ≤ a)
    (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) (p : test r Z h) : Few G X r h := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at p
  have u : a ≤ r/Z := (Nat.le_div_iff_mul_le nz).mpr (by rw [mul_comm]; exact za.le)
  have l := p.2 a (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at l
  have b := few M lo (l.resolve_left (by omega))
  rwa [Nat.sub_add_cancel p.1] at b
end Bloom
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
namespace Garden
variable {C F : Finset V} {k Z D H L M : ℕ}
lemma cover (M : Core G r X a) (sc : C ⊆ X)
    (si : I ⊆ X\C) (ind : G.IsIndepSet (I:Set V)) (pos : I.Nonempty) :
    I.card*r+1 ≤ C.card+∑ i ∈ I,(deg G (X\C) i+1) := by
  let T := I.biUnion (block G (X\C))
  have sub : T ⊆ X\C := by
    intro i hi
    obtain ⟨j,hj,u⟩ := mem_biUnion.mp hi
    exact block_subset G (si hj) u
  have s := si.trans sdiff_subset
  have l := M.cap I s ind
  have e : I.card+(a-I.card)=a := Nat.add_sub_of_le l
  have p : a-I.card < a := by have := card_pos.mpr pos; omega
  have cap : IndepCap G ((X\C)\T) (a-I.card) := by
    apply M.cap.delete_set s ind _ _ e
    · intro v hv
      obtain ⟨u,b⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp u).1,fun h => b
        (mem_biUnion.mpr ⟨v,h,mem_insert_self ..⟩)⟩
    intro v hv i hi no
    obtain ⟨u,b⟩ := mem_sdiff.mp hv
    exact b (mem_biUnion.mpr ⟨i,hi,mem_insert_of_mem
      (mem_filter.mpr ⟨u,no.symm⟩)⟩)
  have k := M.strict p _ (sdiff_subset.trans sdiff_subset) cap
  have cnt : T.card ≤ ∑ i ∈ I,(deg G (X\C) i+1) := by
    apply card_biUnion_le.trans
    simp [block_card]
  have t := congrArg (· * r) e
  rw [add_mul] at t
  have u := card_sdiff_add_card_eq_card sub
  have v := card_sdiff_add_card_eq_card sc
  have n := M.n
  omega
end Garden
end
end Local617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Torch
open Arcs Mast Wall Coast
open Bay (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}
def scale := 100000
def price (r Z A c k : ℕ) : Bool :=
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  decide (8*X+13*T ≤ 8*(L+(scale+A)*scale*b) ∧
    scale*(X*(1080*r*L+(515*r+8200)*X)+T*(2023*r*L+(1520*r+11530)*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2))
lemma result {X T L : ℕ} (p : Span δ) (e : (r:ℝ)*δ=1)
    (pl : 0 < (L:ℝ)) (pr : 0 < (r:ℝ))
    (xt : (T:ℝ) = (L:ℝ)*t)
    (nx : 0 ≤ u) (ux : (L:ℝ)*u ≤ X)
    (ok : scale*(X*(1080*r*L+(515*r+8200)*X)+T*(2023*r*L+(1520*r+11530)*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2)) :
    Mast.phi δ u t < 1+unit A := by
  have nt : 0 ≤ t := nonneg_of_mul_nonneg_right (xt ▸ Nat.cast_nonneg (α:=ℝ) T) pl
  apply lt_of_le_of_lt (phi_rise p nx ((le_div_iff₀' pl).mpr ux) (by linarith only [nt] : -0.05 ≤ t))
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  rw [pe,show t=(T:ℝ)/L from (eq_div_iff pl.ne').mpr (by linarith only [xt])]
  unfold Wall.unit Mast.phi Mast.quad tilt
  unfold scale at ok
  rify at ok
  field_simp
  linarith only [ok]
lemma check (p : Span δ) (e : (r:ℝ)*δ=1)
    (ok : price r Z A c k) (na : 0 ≤ u)
    (z0 : z = (Z:ℝ)*δ) (t0 : t=z+unit A*δ)
    (paid : u+2*t+z^2-unit c*t^2+unit k*δ^2 ≤ 1-δ+δ^2) :
    u+1.625*t ≤ 1 ∧ Mast.phi δ (u+(1+unit A)*δ) t < 1+unit A := by
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  have pr : 0 < (r:ℝ) := pos_of_mul_pos_left (by linarith only [e] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  have pl : 0 < (L:ℝ) := by unfold L b scale; push_cast; positivity
  let m := (1+unit A)*δ
  have nm : 0 ≤ u+m := by unfold m unit; positivity
  have xt : (T:ℝ) = (L:ℝ)*t := by
    unfold T L b n scale
    rw [t0,z0,pe]
    unfold unit
    push_cast
    field_simp
  have em : (((scale+A)*scale*b:ℕ):ℝ)=(L:ℝ)*m := by
    unfold L b m scale unit
    rw [pe]
    push_cast
    field_simp
  have xu : (L:ℝ)*(u+m) ≤ X := by
    have g : scale*(b^2+scale^2)+c*n^2 ≤ X+(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2) :=
      by unfold X; omega
    have a : (L:ℝ)*(u+m) ≤ (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) :=
      mul_le_mul_of_nonneg_left (by linarith only [paid]) pl.le
    apply a.trans
    unfold scale at g
    rify at g
    have h : (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) +
        (100000*((b:ℝ)*(100000*Z+n)+(100000*Z:ℝ)^2)+k*(100000:ℝ)^2) =
        100000*((b:ℝ)^2+100000^2)+c*(n:ℝ)^2 := by
      unfold L b n scale m
      rw [t0,z0,pe]
      unfold unit
      push_cast
      field_simp
      ring
    linarith only [h,g]
  have ok' := of_decide_eq_true ok
  constructor
  · have g : 8*X+13*T ≤ 8*(L+(scale+A)*scale*b) := ok'.1
    push_cast at em
    rify at g
    apply le_of_mul_le_mul_left _ pl
    linarith only [xt,em,xu,g]
  exact result p e pl pr xt nm xu ok'.2
theorem launch [Fintype V] [Fintype W] (hHolds : ∀ b, Mast.Holds δ b) (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (pa : 0 < a)
    (p : Span δ) (rate : (r:ℝ)*δ=1)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X,w i) = ((a+1:ℕ):ℝ)+δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (z0 : z=(Z:ℝ)*δ) (ok : price r Z A c k)
    (v : D.Valid G (row G X x) w δ)
    (eq : D.total = z+unit A*δ)
    (bonus : (4-unit c)*D.total^2 + unit k*δ^2 ≤
      D.returned G (row G X x)+gone G (row G X x) (w-D.pay)+
      2*D.margin (row G X x) w (surplus G X w z)) : False := by
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := v.save_order
  have t := v.ordered_step h hx er
  obtain ⟨u,uc⟩ := check p rate ok (t.energy_nn pa) z0 eq (by
    linarith only [v.ordered_drop sub h.pos.nn a n (R:=R) s,bonus,en])
  have line := v.new_length sub w l
  have ef := Climb.def_le h sub v
  have nt := v.defect_nn (fun i hi => h.len _ (sub hi))
  rw [lt] at line ef
  rw [le_antisymm ef nt,zero_add,sub_zero] at line
  have b := hHolds a t (v.box box sub R) (gap.update v.toReady sub) pa
    (by unfold Safe; rwa [line])
  have claim := b.2
  rw [line,D.new_total sub,size,n] at claim
  have norm : ((a+1:ℕ):ℝ)+δ-(1+z)+D.total-(a:ℝ)=(1+unit A)*δ := by
    rw [eq,Nat.cast_add,Nat.cast_one]
    ring
  rw [norm] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])
end Torch
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Shell
open Strong Strong.Sample
variable {c k z T Q b : ℝ} {h s : V → ℝ}
def rate (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)*c-f+u-δ*E)-(1-δ+δ*(k+T))*x-δ*(2*c+(k+T)*x)*t)
end Shell
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Quartz
open Arcs Pool
variable {u : V × V → ℝ} {e : V × V} {c : ℝ}
def raw (G : Web V) (Y : Finset V) (u : V × V → ℝ) : Arcs V (V × V) :=
  ⟨edges G Y Y,Prod.fst,Prod.snd,u⟩
def score (G : Web V) (Y : Finset V) (u : V × V → ℝ) :=
  2*(raw G Y u).total - ∑ i ∈ Y,(raw G Y u).pay i ^ 2
def Tame (u : V × V → ℝ) := ∀ e, 0 ≤ u e ∧ u e ≤ 1
lemma best [Fintype V] (G : Web V) (Y : Finset V) :
    ∃ u, Tame u ∧ ∀ v, Tame v → score G Y v ≤ score G Y u := by
  have t : Continuous (score G Y) := by
    unfold score total pay both gather raw
    have mul (b : Prop) [Decidable b] (x : ℝ) : (if b then x else 0) = (if b then 1 else 0)*x := by split <;> simp
    simp only [Pi.add_apply,show ∀ (b : Prop) [Decidable b] (u : V × V → ℝ) (i : V × V), (if b then u i else 0) = (if b then 1 else 0)*u i from fun b _ u i => mul _ _]
    fun_prop
  obtain ⟨u,hu,h⟩ := (isCompact_Icc (a := (0:V × V → ℝ)) (b:=fun _ => 1)).exists_isMaxOn
    ⟨0,le_rfl,fun _ => zero_le_one⟩ t.continuousOn
  exact ⟨u,fun i => ⟨hu.1 i,hu.2 i⟩,fun v hv =>
    h ⟨fun i => (hv i).1,fun i => (hv i).2⟩⟩
def vary (u : V × V → ℝ) (e : V × V) (c : ℝ) (j : V × V) :=
  u j + if j = e then c else 0
lemma tame_vary (t : Tame u) (low : 0 ≤ u e+c) (high : u e+c ≤ 1) : Tame (vary u e c) := by
  intro j
  by_cases he : j=e
  · simp only [vary,he,ite_true]; exact ⟨low,high⟩
  simpa only [vary,if_neg he,add_zero] using t j
lemma charges (u : V × V → ℝ) (e : V × V) (he : e ∈ edges G Y Y)
    (c : ℝ) (f : V × V → V) (i : V) :
    gather (edges G Y Y) f (vary u e c) i =
    gather (edges G Y Y) f u i + if f e=i then c else 0 := by
  unfold gather
  rw [show (if f e=i then c else 0) =
    ∑ j ∈ edges G Y Y, if j=e then (if f j=i then c else 0) else 0 by
      rw [sum_ite_eq',if_pos he],← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold vary; split_ifs <;> simp_all
lemma vary_score (u : V × V → ℝ) (e : V × V) (he : e ∈ edges G Y Y) (c : ℝ) :
    score G Y (vary u e c) = score G Y u +
      2*c*(1-(raw G Y u).pay e.1-(raw G Y u).pay e.2-c) := by
  obtain ⟨hy,hz,g⟩ := edges_mem he
  have ne : e.1 ≠ e.2 := fun t => g (by rw [t]; exact G.diag _)
  let d := raw G Y u
  let a := raw G Y (vary u e c)
  let p := fun (i j : V) => if j = i then 2*c*d.pay j+c^2 else 0
  have eq : (∑ i ∈ Y,(a.pay i)^2) =
      (∑ i ∈ Y,(d.pay i)^2)+(∑ i ∈ Y,p e.1 i)+(∑ i ∈ Y,p e.2 i) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [p,a,d,pay,both,Pi.add_apply,raw,charges u e he c]
    by_cases h : i=e.1
    · rw [h]; simp only [ite_true,if_neg ne.symm,if_neg ne]; ring
    by_cases j : i=e.2
    · rw [j]; simp only [ite_true,if_neg ne.symm,if_neg ne]; ring
    simp [h,j,Ne.symm h,Ne.symm j]
  have tot : a.total=d.total+c := by
    simp only [total,a,d,raw,vary,sum_add_distrib,sum_ite_eq',if_pos he]
  change 2*a.total - _ = 2*d.total - _ + 2*c*(1-d.pay e.1-d.pay e.2-c)
  unfold p at eq
  rw [sum_ite_eq',sum_ite_eq',if_pos hy,if_pos hz] at eq
  change 2*a.total - (∑ i ∈ Y,(a.pay i)^2) = _
  rw [tot,eq]
  ring
lemma cover (t : Tame u) (op : ∀ v, Tame v → score G Y v ≤ score G Y u)
    (he : e ∈ edges G Y Y) :
    1 ≤ (raw G Y u).pay e.1+(raw G Y u).pay e.2 := by
  have n : 0 ≤ (raw G Y u).pay e.2 := both_nn (D:=raw G Y u) (fun i _ => (t i).1) _
  have a : u e ≤ (raw G Y u).pay e.1 := by
    have h : 0 ≤ gather (edges G Y Y) Prod.snd u e.1 :=
      gather_nn _ (fun i _ => (t i).1) _
    refine le_trans ?_ (le_add_of_nonneg_right h)
    unfold gather
    apply le_trans _ (single_le_sum (f:=fun j : V × V => if j.1=e.1 then u j else 0) (s:=edges G Y Y) (fun i _ => ?_) he)
    · simp
    split <;> [exact (t i).1; exact le_rfl]
  by_contra! l
  let c := (1-(raw G Y u).pay e.1-(raw G Y u).pay e.2)/2
  have pc : 0 < c := by unfold c; linarith
  have g := op _ (tame_vary t (e:=e) (c:=c) (add_nonneg (t e).1 pc.le) (by unfold c; linarith))
  rw [vary_score u e he] at g
  linarith only [g,mul_pos (show 0<2*c by positivity)
    (show 0 < 1-(raw G Y u).pay e.1-(raw G Y u).pay e.2-c by unfold c; linarith)]
lemma tight (t : Tame u) (op : ∀ v, Tame v → score G Y v ≤ score G Y u)
    (he : e ∈ edges G Y Y) (pu : 0 < u e) :
    (raw G Y u).pay e.1+(raw G Y u).pay e.2 = 1 := by
  refine le_antisymm ?_ (cover t op he)
  by_contra! hh
  let c := min (u e) (((raw G Y u).pay e.1+(raw G Y u).pay e.2-1)/2)
  have pc : 0 < c := lt_min pu (by linarith)
  have g := op _ (tame_vary t (e:=e) (c:=-c) (by have : c ≤ u e := min_le_left ..; linarith)
    (by linarith only [(t e).2,pc]))
  rw [vary_score u e he] at g
  have ce : c ≤ ((raw G Y u).pay e.1+(raw G Y u).pay e.2-1)/2 := min_le_right ..
  linarith only [g,mul_pos pc (show 0 < (raw G Y u).pay e.1+(raw G Y u).pay e.2-1-c by linarith)]
structure Balanced (D : Arcs V W) (G : Web V) (Y : Finset V) : Prop extends D.Ready G Y where
  bound : ∀ i ∈ Y, ∀ j ∈ Y, ¬G.link i j → 1 ≤ D.pay i+D.pay j
  exact : ∀ e ∈ D.E, D.pay (D.fst e)+D.pay (D.snd e)=1
  order : ∀ e ∈ D.E, D.pay (D.snd e) ≤ D.pay (D.fst e)
def assign (G : Web V) (Y : Finset V) (u : V × V → ℝ) : Arcs V (V × V) where
  E := (edges G Y Y).filter (fun e => 0 < u e)
  fst e := if (raw G Y u).pay e.2 ≤ (raw G Y u).pay e.1 then e.1 else e.2
  snd e := if (raw G Y u).pay e.2 ≤ (raw G Y u).pay e.1 then e.2 else e.1
  wt := u
lemma agree (t : Tame u) (G : Web V) (Y : Finset V) :
    (assign G Y u).pay=(raw G Y u).pay := by
  ext i
  simp only [pay,both,Pi.add_apply,gather,assign,raw,← sum_add_distrib,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : 0 < u j
  · rw [if_pos h]
    split <;> simp_all [add_comm]
  simp [le_antisymm (le_of_not_gt h) (t j).1]
theorem obtain_balanced [Fintype V] (G : Web V) (Y : Finset V) :
    ∃ D : Arcs V (V × V), Balanced D G Y := by
  obtain ⟨u,t,op⟩ := best G Y
  let D := assign G Y u
  have h : D.pay=(raw G Y u).pay := agree t _ _
  refine ⟨D,⟨fun i hi => (mem_filter.mp hi).2,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,b,_⟩ := edges_mem (mem_filter.mp hi).1
    dsimp only [D,assign]; split <;> assumption
  · intro i hi
    obtain ⟨a,b,_⟩ := edges_mem (mem_filter.mp hi).1
    dsimp only [D,assign]; split <;> assumption
  · intro i hi
    have g := (edges_mem (mem_filter.mp hi).1).2.2
    dsimp only [D,assign]; split
    · exact g
    exact fun b => g (G.sym b)
  · intro i hi j hj g
    rw [h]
    exact cover t op (e:=(i,j)) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,g⟩)
  · intro i hi
    have g := tight t op (mem_filter.mp hi).1 (mem_filter.mp hi).2
    rw [h]
    dsimp only [D,assign]
    split <;> linarith only [g]
  intro i _
  rw [h]
  dsimp only [D,assign]
  split <;> linarith
lemma spend (a : D.Ready G Y) (u : W → ℝ) (i : V) :
    let v e := (u e)^2/D.wt e
    (D.both u i)^2 ≤ D.both v i*D.pay i := by
  intro v
  rcases eq_or_lt_of_le (a.pay_nn i) with h|h
  · simp [← h,a.no_load h.symm]
  let x := D.both u i/D.pay i
  have eq : D.pay i*x=D.both u i := mul_div_cancel₀ _ h.ne'
  have t : 2*x*D.both u i ≤ D.both v i + x^2*D.pay i := by
    simp only [pay,both,Pi.add_apply,gather,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun j hj => ?_
    have p : 2*x*u j ≤ v j+x^2*D.wt j := by
      unfold v
      rw [← sub_le_iff_le_add,le_div_iff₀ (a.pos _ hj)]
      linarith only [sq_nonneg (u j-x*D.wt j)]
    split_ifs <;> linarith only [p]
  rw [← eq] at t ⊢
  linarith only [mul_le_mul_of_nonneg_right t h.le]
lemma scaled (a : D.Ready G Y)
    (tight : ∀ e ∈ D.E, D.pay (D.fst e)+D.pay (D.snd e) ≤ 1)
    (pd : 0 < δ) (ud : δ ≤ 1) :
    (D.scale δ).Valid G Y (fun _ => δ) δ := by
  refine ⟨⟨fun i hi => mul_pos pd (a.pos i hi),a.left,a.right,a.gap⟩,?_,?_⟩
  · intro i hi
    rw [scale_pay]
    apply mul_le_of_le_one_right pd.le
    rcases eq_or_ne (D.pay i) 0 with b|b
    · linarith only [b]
    by_contra! l
    have t : D.pay i = 0 := by
      rw [pay,both,Pi.add_apply,gather,gather]
      have s (e : W) (he : e ∈ D.E) : D.fst e ≠ i ∧ D.snd e ≠ i := by
        constructor <;> intro eq
        · have := tight _ he
          rw [eq] at this
          linarith only [l,this,a.pay_nn (D.snd e)]
        · have := tight _ he
          rw [eq] at this
          linarith only [l,this,a.pay_nn (D.fst e)]
      rw [sum_eq_zero fun e he => if_neg (s e he).1,
        sum_eq_zero fun e he => if_neg (s e he).2,add_zero]
    exact b t
  intro v n
  let u e := v e ^ 2/D.wt e
  have s : (∑ i ∈ Y, (D.both v i)^2) ≤ ∑ e ∈ D.E,u e := by
    apply le_trans (sum_le_sum fun i _ => spend a v i)
    change (∑ i ∈ Y,D.both u i * D.pay i) ≤ _
    rw [a.integrate]
    exact sum_le_sum fun e he => mul_le_of_le_one_right
      (div_nonneg (sq_nonneg _) (a.pos.nn _ he)) (tight _ he)
  have e : normCost (D.scale δ).E (D.scale δ).wt v = (∑ e ∈ D.E,u e)/δ := by
    rw [normCost,sum_div]
    exact sum_congr rfl fun _ _ => by dsimp only [scale,u]; ring
  rw [e,normCost,← sum_div]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right s pd.le)
    (sub_nonneg.mpr ud)) (rect_nn G (fun _ _ => gather_nn _ n _) (fun _ _ => gather_nn _ n _))
def low (D : Arcs V W) (Y : Finset V) := Y.filter (fun i => D.pay i < 1/2)
def mid (D : Arcs V W) (Y : Finset V) := Y.filter (fun i => D.pay i = 1/2)
def high (D : Arcs V W) (Y : Finset V) := Y.filter (fun i => 1/2 < D.pay i)
lemma partition (D : Arcs V W) (Y : Finset V) :
    Y=(low D Y∪mid D Y)∪high D Y := by
  ext i
  simp only [low,mid,high,mem_union,mem_filter]
  rcases lt_trichotomy (D.pay i) (1/2) with l|l|l <;> tauto
lemma split_sum (D : Arcs V W) (Y : Finset V) (w : V → ℝ) :
    (∑ i ∈ Y,w i)=(∑ i ∈ low D Y,w i)+(∑ i ∈ mid D Y,w i)+(∑ i ∈ high D Y,w i) := by
  conv_lhs => rw [partition D Y]
  rw [sum_union, sum_union]
  · exact disjoint_left.mpr fun _ hi hj => (mem_filter.mp hi).2.ne (mem_filter.mp hj).2
  exact disjoint_left.mpr fun i hi hj => by
    have t : 1/2 < D.pay i := (mem_filter.mp hj).2
    rcases mem_union.mp hi with h|h
    · exact t.not_ge (mem_filter.mp h).2.le
    · exact t.ne' (mem_filter.mp h).2
lemma partition_card (D : Arcs V W) (Y : Finset V) :
    (low D Y).card+(mid D Y).card+(high D Y).card=Y.card := by
  have h := split_sum D Y (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h.symm
namespace Balanced
variable {i j : V} (m : Balanced D G Y)
include m
lemma up {e : W} (he : e ∈ D.E) : 1/2 ≤ D.pay (D.fst e) := by
  linarith only [m.exact _ he,m.order _ he]
lemma down {e : W} (he : e ∈ D.E) : D.pay (D.snd e) ≤ 1/2 := by
  linarith only [m.exact _ he,m.order _ he]
lemma fst_pos {e : W} (he : e ∈ D.E) : 0 < D.pay (D.fst e) := by
  linarith only [m.up he]
lemma snd_pos {e : W} (he : e ∈ D.E) : 0 < D.pay (D.snd e) := by
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_left (gather_nn D.fst m.pos.nn _))
  unfold gather
  exact (show 0 < (if D.snd e=D.snd e then D.wt e else 0) from by simpa using m.pos e he).trans_le
    (single_le_sum (f:=fun j => if D.snd j=D.snd e then D.wt j else 0)
      (fun j hj => by split; exact m.pos.nn j hj; exact le_rfl) he)
lemma incident (hi : D.pay i ≠ 0) : ∃ e ∈ D.E, D.fst e=i ∨ D.snd e=i := by
  by_contra! f
  apply hi
  rw [pay,both,Pi.add_apply,gather,gather]
  rw [sum_eq_zero fun e he => if_neg (f e he).1,
    sum_eq_zero fun e he => if_neg (f e he).2,add_zero]
lemma cap (i : V) : D.pay i < 1 := by
  rcases eq_or_ne (D.pay i) 0 with h|h
  · linarith only [h]
  obtain ⟨e,he,h|h⟩ := m.incident h
  · rw [← h]
    linarith only [m.snd_pos he,m.exact _ he]
  rw [← h]
  linarith only [m.fst_pos he,m.exact _ he]
lemma linked (hi : i ∈ low D Y) (hj : j ∈ Y) (dj : D.pay j ≤ 1/2) : G.link i j := by
  obtain ⟨u,g⟩ := mem_filter.mp hi
  by_contra a
  linarith only [m.bound i u j hj a,g,dj]
lemma full : Full G (low D Y) :=
  fun _ hi _ hj => m.linked hi (mem_filter.mp hj).1 (mem_filter.mp hj).2.le
lemma center (hi : i ∈ Y) (li : ∀ j ∈ Y,G.link i j) : D.pay i=0 := by
  by_contra h
  obtain ⟨e,he,eq|eq⟩ := m.incident h
  · exact m.gap _ he (eq.symm ▸ li _ (m.right _ he))
  · exact m.gap _ he (G.sym (eq.symm ▸ li _ (m.left _ he)))
lemma pay_low :
    (∑ i ∈ low D Y,D.pay i)=(∑ i ∈ high D Y,D.pay i) := by
  let L (i) := if D.pay i < 1/2 then (1:ℝ) else 0
  let H (i) := if 1/2 < D.pay i then (1:ℝ) else 0
  have a : (∑ i ∈ low D Y,D.pay i)=∑ i ∈ Y,D.both D.wt i * L i := by
    simp [pay,low,L,sum_filter,mul_ite]
  have b : (∑ i ∈ high D Y,D.pay i)=∑ i ∈ Y,D.both D.wt i * H i := by
    simp [pay,high,H,sum_filter,mul_ite]
  rw [a,b,m.integrate,m.integrate]
  refine sum_congr rfl fun e he => ?_
  simp only [cost,L,H]
  have t := m.exact _ he
  rw [if_neg (m.up he).not_gt,if_neg (m.down he).not_gt]
  split_ifs <;> norm_num <;> linarith
lemma pay_mid : (∑ i ∈ mid D Y,D.pay i)=(mid D Y).card/2 := by
  rw [sum_congr (s₁:=mid D Y) (f:=D.pay) rfl (g:=fun _ => (1:ℝ)/2) (fun _ hi => (mem_filter.mp hi).2),
    sum_const,nsmul_eq_mul]
  ring
lemma total :
    D.total = (mid D Y).card/4+∑ i ∈ high D Y,D.pay i := by
  have p := m.paid
  rw [split_sum D Y,m.pay_mid,m.pay_low] at p
  linarith only [p]
lemma bound_total :
    (mid D Y).card/4+(high D Y).card/2 ≤ D.total := by
  rw [m.total]
  refine add_le_add le_rfl (le_trans ?_ (sum_le_sum (s:=high D Y) (f:=fun _ => (1:ℝ)/2)
    fun i hi => (mem_filter.mp hi).2.le))
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)
lemma mid_size : (mid D Y).card ≠ 1 := by
  intro h
  obtain ⟨i,h⟩ := card_eq_one.mp h
  have hi : i ∈ mid D Y := h.symm ▸ mem_singleton_self _
  have p : D.pay i = 1/2 := (mem_filter.mp hi).2
  obtain ⟨e,he,hi⟩ := m.incident (i:=i) (by linarith only [p])
  have a : D.pay (D.fst e)=1/2 ∧ D.pay (D.snd e)=1/2 := by
    rcases hi with f|f <;> rw [← f] at p <;> constructor <;> linarith only [p,m.exact _ he]
  have u : D.fst e ∈ mid D Y := mem_filter.mpr ⟨m.left _ he,a.1⟩
  have v : D.snd e ∈ mid D Y := mem_filter.mpr ⟨m.right _ he,a.2⟩
  rw [h,mem_singleton] at u v
  exact m.gap _ he (by rw [u,v]; exact G.diag _)
lemma zero_snd (hi : 1/2 < D.pay i) (u : W → ℝ) : gather D.E D.snd u i = 0 := by
  exact sum_eq_zero fun e he => if_neg fun (eq : D.snd e=i) => hi.not_ge (eq ▸ m.down he)
lemma fst_high (hi : 1/2 < D.pay i) : gather D.E D.fst D.wt i=D.pay i := by
  rw [pay,both,Pi.add_apply,m.zero_snd hi,add_zero]
lemma group (v : ℝ) (lv : 1/2 < v) :
    let A := Y.filter (fun i => D.pay i=v)
    let B := Y.filter (fun i => D.pay i=1-v)
    (A.card:ℝ)*v=(B.card:ℝ)*(1-v) := by
  intro A B
  have w (x : ℝ) :
      ((Y.filter (fun i => D.pay i=x)).card:ℝ)*x =
        ∑ e ∈ D.E,D.wt e * D.cost (fun j => if D.pay j=x then 1 else 0) e := by
    rw [← m.integrate,← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    change (if D.pay i=x then x else 0)=D.pay i*(if D.pay i=x then 1 else 0)
    split <;> simp_all
  dsimp [A,B]
  rw [w,w]
  refine sum_congr rfl fun e he => ?_
  have t := m.exact _ he
  simp only [cost,if_neg (show D.pay (D.snd e) ≠ v from (lt_of_le_of_lt (m.down he) lv).ne),
    if_neg (show D.pay (D.fst e) ≠ 1-v by linarith only [m.up he,lv]),zero_add,add_zero]
  have w : D.pay (D.fst e)=v ↔ D.pay (D.snd e)=1-v := by constructor <;> intro u <;> linarith only [u,t]
  simp only [w]
lemma send (hi : 1/2 < D.pay i) {S : Finset V}
    (k : ∀ e ∈ D.E,D.fst e=i → D.snd e ∈ S) : D.pay i ≤ ∑ j ∈ S,D.pay j := by
  have a : D.pay i ≤ ∑ j ∈ S,gather D.E D.snd D.wt j := by
    rw [← m.fst_high hi,gather]
    unfold gather
    rw [sum_comm (s:=S)]
    refine sum_le_sum fun e he => ?_
    split
    next h =>
      simp only [sum_ite_eq,if_pos (k e he h),le_refl]
    exact sum_nonneg fun _ _ => by split; exact m.pos.nn _ he; exact le_rfl
  exact a.trans (sum_le_sum fun j _ => le_add_of_nonneg_left (gather_nn _ m.pos.nn _))
lemma degree (hi : 1/2 < D.pay i) :
    D.pay i ≤ ((Pool.holes G (low D Y) i).card:ℝ)*(1-D.pay i) := by
  let S := Pool.holes G (low D Y) i
  let A := S.filter (fun j => D.pay j=1-D.pay i)
  have s (e : W) (he : e ∈ D.E) (t : D.fst e=i) : D.snd e ∈ A := by
    have h := m.exact _ he
    rw [t] at h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨m.right _ he,by linarith⟩,
      by rw [← t]; exact m.gap _ he⟩,by linarith⟩
  refine (m.send hi s).trans ?_
  rw [sum_congr (s₁:=A) (f:=D.pay) rfl (g:=fun _ => 1-D.pay i) (fun _ h => (mem_filter.mp h).2),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    (sub_nonneg.mpr (m.cap i).le)
end Balanced
end Quartz
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Quartz
open Arcs
def ash (D : Arcs V W) (G : Web V) (Y : Finset V) (i : V) :=
  ∑ j ∈ low D Y,(1-D.pay j)*(1-G.hit i j)
def bank (D : Arcs V W) (G : Web V) (i j : V) :=
  if D.pay j < 1/2 then (1-D.pay i)*(1-D.pay j)*(1-G.hit i j) else 0
def kept (D : Arcs V W) (i : V) := if D.pay i ≤ 1/2 then D.pay i else 0
namespace Balanced
variable {i j : V} (m : Balanced D G Y)
include m
lemma kept_sum :
    (∑ i ∈ Y,kept D i)=D.total+(mid D Y).card/4 := by
  have a : (∑ i ∈ low D Y,kept D i) = ∑ i ∈ low D Y,D.pay i :=
    sum_congr rfl fun i hi => if_pos (mem_filter.mp hi).2.le
  have b : (∑ i ∈ mid D Y,kept D i) = ∑ i ∈ mid D Y,D.pay i :=
    sum_congr rfl fun i hi => if_pos (mem_filter.mp hi).2.le
  have c : (∑ i ∈ high D Y,kept D i) = 0 :=
    sum_eq_zero fun i hi => if_neg (mem_filter.mp hi).2.not_ge
  rw [split_sum D Y,a,b,c,m.pay_mid,m.pay_low,m.total]
  ring
lemma reserve {d : ℝ} (nd : 0 ≤ d) (ud : d ≤ 1) (hi : i ∈ Y) (hj : j ∈ Y) :
    d*(gather D.E D.snd D.wt i*kept D j) + bank D G i j + bank D G j i ≤
      d*(gather D.E D.snd D.wt i*D.pay j*G.hit i j)+(1-D.pay i)*(1-D.pay j)*(1-G.hit i j) := by
  have si : gather D.E D.snd D.wt i ≤ D.pay i :=
    le_add_of_nonneg_left (gather_nn _ m.pos.nn _)
  have ns := gather_nn D.snd m.pos.nn i
  have s := mul_le_of_le_one_left ns ud
  have a := sub_nonneg.mpr (m.cap i).le
  have b := sub_nonneg.mpr (m.cap j).le
  have w := mul_nonneg a b
  unfold bank kept
  rw [G.flip j i]
  by_cases l : G.link i j
  · rw [G.on l]
    have r := mul_nonneg nd (mul_nonneg ns (m.pay_nn j))
    split_ifs <;> linarith only [r]
  rw [G.off l]
  have f := m.bound i hi j hj l
  rcases lt_trichotomy (D.pay i) (1/2) with u|u|u
  · have t : 1/2 < D.pay j := by linarith only [u,f]
    rw [if_neg t.not_ge,if_neg t.le.not_gt,if_pos u]
    exact le_of_eq (by ring)
  · have t : 1/2 ≤ D.pay j := by linarith only [u,f]
    rw [if_neg t.not_gt,if_neg u.not_lt]
    split
    next h =>
      rw [u] at si
      rw [le_antisymm h t,u]
      linarith only [si,s]
    linarith only [w]
  rw [m.zero_snd u,if_neg u.le.not_gt]
  split_ifs <;> linarith only [w]
lemma reserve_total {d : ℝ} (nd : 0 ≤ d) (ud : d ≤ 1) :
    d*(D.total*(D.total+(mid D Y).card/4)) +
        2*(∑ i ∈ Y,(1-D.pay i)*ash D G Y i) ≤
      d*D.returned G Y + gone G Y (fun i => 1-D.pay i) := by
  have b : (∑ i ∈ Y,(1-D.pay i)*ash D G Y i)=∑ i ∈ Y, ∑ j ∈ Y, bank D G i j := by
    simp only [ash,low,bank,mul_sum,sum_filter,mul_ite,mul_zero,mul_assoc]
  have k : D.total*(D.total+(mid D Y).card/4) =
      ∑ i ∈ Y,∑ j ∈ Y,gather D.E D.snd D.wt i * kept D j := by
    simp only [← mul_sum,← sum_mul,gather_total m.right,m.kept_sum,Arcs.total]
  rw [b,k,two_mul,← add_assoc, sum_comm (f:=fun i j => bank D G i j) (s:=Y) (t:=Y)]
  conv_lhs =>
    lhs; rhs; rw [sum_comm]
  rw [returned,rect,gone_rows]
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => m.reserve nd ud hi hj
lemma ash_nn (i : V) : 0 ≤ ash D G Y i :=
  sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (m.cap j).le) (sub_nonneg.mpr (G.ub _ _))
lemma ash_bound (i : V) :
    ((Pool.holes G (low D Y) i).card:ℝ) ≤ ash D G Y i + ∑ j ∈ high D Y,D.pay j := by
  rw [← m.pay_low,ash,← sum_add_distrib,← mul_one (((Pool.holes G (low D Y) i).card:ℝ)),
    ← nsmul_eq_mul,← sum_const,Pool.holes,sum_filter]
  refine sum_le_sum fun j hj => ?_
  by_cases t : G.link i j
  · simpa [t,G.on t] using m.pay_nn j
  simp only [if_pos t,G.off t]
  linarith
lemma allocation (nw : Nonneg Y w) {R L : ℝ}
    (pair : ∀ e ∈ D.E, (if D.pay (D.fst e) = 1/2 then R else L) ≤ D.cost w e) :
    (mid D Y).card/4*R+((high D Y).card-∑ i ∈ high D Y,D.pay i)*L ≤
    ∑ i ∈ Y,(1-D.pay i)*w i := by
  let r i := (1-D.pay i)/D.pay i
  let f i := if D.pay i=1/2 then R/2 else if 1/2 < D.pay i then r i * L else 0
  have eq : (∑ i ∈ Y,D.pay i * f i) =
      (mid D Y).card/4*R+((high D Y).card-∑ i ∈ high D Y,D.pay i)*L := by
    rw [split_sum D Y]
    have l : (∑ i ∈ low D Y,D.pay i * f i) = 0 := sum_eq_zero fun i hi => by
      have g := (mem_filter.mp hi).2
      simp only [f,g.ne,g.not_gt,ite_false,mul_zero]
    have b : (∑ i ∈ mid D Y,D.pay i * f i) = (mid D Y).card/4*R := by
      rw [sum_congr rfl (g:=fun _ => R/4) (fun i hi => by
        have e : D.pay i=1/2 := (mem_filter.mp hi).2
        rw [show f i=R/2 from if_pos e,e]
        ring),sum_const,nsmul_eq_mul]
      ring
    rw [l,b,zero_add]
    congr 1
    rw [sum_congr rfl (g:=fun i => (1-D.pay i)*L) (fun i hi => ?_)]
    · rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    have p : 1/2 < D.pay i := (mem_filter.mp hi).2
    rw [show f i=r i*L by simp only [f,p,p.ne',ite_false,ite_true],← mul_assoc]
    unfold r
    rw [mul_div_cancel₀ _ (by linarith : D.pay i ≠ 0)]
  let g i := r i*w i
  have k : (∑ i ∈ Y,D.pay i*g i) ≤ ∑ i ∈ Y,(1-D.pay i)*w i := by
    refine sum_le_sum fun i hi => ?_
    rcases eq_or_ne (D.pay i) 0 with p|p
    · simpa [p] using nw i hi
    unfold g r
    rw [← mul_assoc,mul_div_cancel₀ _ p]
  apply le_trans _ k
  rw [← eq,pay,m.integrate,m.integrate]
  refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (m.pos.nn e he)
  have u := pair _ he
  have t := m.exact _ he
  have p := m.fst_pos he
  have q := m.snd_pos he
  have a : 0 ≤ r (D.fst e) := div_nonneg (sub_nonneg.mpr (m.cap _).le) p.le
  rcases eq_or_lt_of_le (m.up he) with h|h
  · have v : D.pay (D.snd e)=1/2 := by linarith only [t,h]
    simp only [cost,f,g,r,v,← h,ite_true] at *
    linarith only [u]
  have v : D.pay (D.snd e)<1/2 := by linarith only [t,h]
  have w₁ : r (D.fst e) ≤ 1 := (div_le_one p).mpr (by linarith)
  have w₂ : 1 ≤ r (D.snd e) := (one_le_div q).mpr (by linarith)
  rw [if_neg h.ne'] at u
  unfold cost at u
  simp only [cost,f,h,h.ne',v.ne,v.not_gt,ite_true,ite_false,add_zero,g]
  linarith only [mul_le_mul_of_nonneg_left u a,
    mul_le_mul_of_nonneg_right (w₁.trans w₂) (nw _ (m.right _ he))]
lemma hall {d : ℝ} (nd : 0 ≤ d) (ud : d ≤ 1) (nw : Nonneg Y w) {R : ℝ}
    (pair : ∀ e ∈ D.E, R ≤ D.cost w e + ((Pool.holes G (low D Y) (D.fst e)).card:ℝ)) :
    let k := (mid D Y).card
    let h := (high D Y).card
    let Q := ∑ i ∈ high D Y,D.pay i
    d*(D.total*(D.total+k/4)) + 2*(k/4*max 0 R+(h-Q)*max 0 (R-Q)) ≤
    d*D.returned G Y + gone G Y (fun i => 1-D.pay i) + 2*(∑ i ∈ Y,(1-D.pay i)*w i) := by
  intro k h Q
  let v i := w i + ash D G Y i
  have nv : Nonneg Y v := fun i hi => add_nonneg (nw i hi) (m.ash_nn i)
  have h₁ : (k:ℝ)/4*max 0 R+((h:ℝ)-Q)*max 0 (R-Q) ≤
      ∑ i ∈ Y,(1-D.pay i)*v i := by
    refine m.allocation nv (R:=max 0 R) (L:=max 0 (R-Q)) fun e he => ?_
    have nn : 0 ≤ D.cost v e := add_nonneg (nv _ (m.left _ he)) (nv _ (m.right _ he))
    have t := pair e he
    have r : D.cost w e + ash D G Y (D.fst e) ≤ D.cost v e := by
      unfold cost v
      linarith only [m.ash_nn (D.snd e)]
    split
    next p =>
      have eq : Pool.holes G (low D Y) (D.fst e)=∅ := eq_empty_iff_forall_notMem.mpr
        (fun j hj => (mem_filter.mp hj).2 (G.sym (m.linked (mem_filter.mp hj).1
          (m.left _ he) p.le)))
      rw [eq,card_empty,Nat.cast_zero,add_zero] at t
      exact max_le nn (by linarith only [t,r,m.ash_nn (D.fst e)])
    exact max_le nn (by unfold Q; linarith only [t,r,m.ash_bound (D.fst e)])
  simp only [v,mul_add,sum_add_distrib] at h₁
  dsimp only [k,h,Q] at *
  linarith only [h₁,m.reserve_total nd ud]
end Balanced
open Local617
variable {N : SimpleGraph V} {i j : V} {Z : ℕ}
def excess (N : SimpleGraph V) (X : Finset V) (r Z : ℕ) (i : V) :=
  ((deg N X i:ℝ)+1) - ((r:ℝ)+Z)
lemma excess_nn (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) :
    Nonneg X (excess N X r Z) := by
  intro i hi
  exact sub_nonneg.mpr (by exact_mod_cast mi i hi)
lemma pair (M : Core N r X a) (s : C ⊆ X) (hi : i ∈ X) (hj : j ∈ X)
    (ni : i ∉ C) (miss : ¬(fromGraph N).link i j)
    (full : ∀ t ∈ C,(fromGraph N).link j t) :
    (C.card:ℝ)+1-2*Z ≤ excess N X r Z i + excess N X r Z j +
      ((Pool.holes (fromGraph N) C i).card:ℝ) := by
  let A := Packet617.row (fromGraph N) C i
  have sub : A ⊆ X := (row_sub _ _ _).trans s
  have u : A.card+(Pool.holes (fromGraph N) C i).card=C.card := card_filter_add_card_filter_not ..
  have e : i ≠ j := fun t => miss (Or.inl t)
  have pi : i ∉ A := fun h => ni (row_sub _ _ _ h)
  have pj : j ∉ A := fun h => miss (mem_filter.mp h).2
  have r₀ : N.IsIndepSet (↑({i,j} : Finset V) : Set V) :=
    indep_insert (fun _ h _ k ne => by simp at h k; exact (ne (by rw [h,k])).elim)
      fun y h => by simp at h; subst y; exact fun t => miss (Or.inr t)
  have v := Garden.cover M sub (I:={i,j})
    (insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hi,pi⟩,singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hj,pj⟩)⟩)
    r₀ (by simp)
  simp only [card_insert_of_notMem (show i ∉ ({j} : Finset V) by simp [e]),
    card_singleton,sum_insert (show i ∉ ({j} : Finset V) by simp [e]),sum_singleton] at v
  have d (x : V) (nx : x ∉ A) (px : ∀ t ∈ A,(fromGraph N).link x t) :
      deg N (X\A) x + A.card = deg N X x := by
    have l : A.filter (N.Adj x)=A := filter_eq_self.mpr fun y hy =>
      (px y hy).resolve_left (fun a => nx (a.symm ▸ hy))
    have h : deg N A x=A.card := congrArg Finset.card l
    have g := deg_split N sub x
    omega
  have p := d i pi (fun y hy => (mem_filter.mp hy).2)
  have q := d j pj (fun y hy => full y (row_sub _ _ _ hy))
  unfold excess
  rify at u v p q
  linarith only [u,v,p,q]
def windfall (d : ℝ) (D : Arcs V W) (G : Web V) (Y : Finset V) (w : V → ℝ) :=
  d*D.returned G Y + gone G Y (fun i => 1-D.pay i) + 2*(∑ i ∈ Y,(1-D.pay i)*w i)
def expected (d : ℝ) (r Z k h : ℕ) (q : ℝ) :=
  let R := (r:ℝ)+1-Z-k-h
  d*(q*(q+k/4))+2*((k:ℝ)/4*max 0 R+(h-(q-k/4))*max 0 (R-(q-k/4)))
theorem Balanced.earns {d : ℝ} (nd : 0 ≤ d) (ud : d ≤ 1) (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) :
    expected d r Z (mid D Y).card (high D Y).card D.total ≤
    windfall d D (fromGraph N) Y (excess N X r Z) := by
  have e : ((low D Y).card:ℝ)+1-2*Z = (r:ℝ)+1-Z-(mid D Y).card-(high D Y).card := by
    have w := partition_card D Y
    rw [ny] at w
    rify at w
    linarith only [w]
  have p (i : W) (hi : i ∈ D.E) : ((low D Y).card:ℝ)+1-2*Z ≤
      D.cost (excess N X r Z) i + ((Pool.holes (fromGraph N) (low D Y) (D.fst i)).card:ℝ) :=
    pair M ((filter_subset _ _).trans s) (s (m.left _ hi)) (s (m.right _ hi))
      (fun h => (m.up hi).not_gt (mem_filter.mp h).2) (m.gap _ hi)
      (fun _ h => (fromGraph N).sym (m.linked h (m.right _ hi) (m.down hi)))
  have g := m.hall nd ud ((excess_nn mi).mono s) p
  have u : (∑ i ∈ high D Y,D.pay i) = D.total - (mid D Y).card/4 := by
    linarith only [m.total]
  dsimp only at g
  rw [e,u] at g
  exact g
lemma excess_eq (rate : (r:ℝ)*δ=1) (hi : i ∈ X) :
    surplus (fromGraph N) X (fun _ => δ) (Z*δ) i = δ*excess N X r Z i := by
  rw [surplus,← row_sum,fromGraph_row N hi,sum_const,nsmul_eq_mul,block_card,excess]
  push_cast
  linarith only [rate]
def Prize (G : Web V) (Y : Finset V) (w : V → ℝ) (δ q b : ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), D.Valid G Y (fun _ => δ) δ ∧ D.total=δ*q ∧
    δ^2*b ≤ D.returned G Y + gone G Y ((fun _ => δ)-D.pay) +
      2*D.margin Y (fun _ => δ) (fun i => δ*w i)
lemma Prize.weaken {u p b : ℝ} (g : Prize G Y w δ u p) (v : b ≤ p) :
    Prize G Y w δ u b := by
  obtain ⟨W,i,D,h,e,a⟩ := g
  exact ⟨W,i,D,h,e,(mul_le_mul_of_nonneg_left v (sq_nonneg δ)).trans a⟩
lemma scaled_return (D : Arcs V W) (G : Web V) (Y : Finset V) (d : ℝ) :
    (D.scale d).returned G Y=d^2*D.returned G Y := by
  have r (i : V) : gather (D.scale d).E (D.scale d).snd (D.scale d).wt i=
      d*gather D.E D.snd D.wt i := by
    change gather D.E D.snd (fun e => d*D.wt e) i = _
    simp [gather,mul_sum,mul_ite]
  simp only [returned,rect,mul_sum,scale_pay,r]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma scaled_gone (G : Web V) (Y : Finset V) (v : V → ℝ) (d : ℝ) :
    gone G Y (fun i => d*v i)=d^2*gone G Y v := by
  simp only [gone_rows,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma scaled_total {s : ℝ} (v : D.Ready G Y) (nw : Nonneg Y w)
    (cap : ∀ i ∈ Y,D.pay i ≤ 1) (pd : 0 < δ) (us : s ≤ 1) :
    let E := (D.scale δ).scale s
    δ^2*windfall (s^2) D G Y w ≤ E.returned G Y + gone G Y ((fun _ => δ)-E.pay) +
      2*E.margin Y (fun _ => δ) (fun i => δ*w i) := by
  intro E
  have g (i) : δ*(1-D.pay i) ≤ δ-E.pay i := by
    rw [show E.pay i=s*(δ*D.pay i) by rw [show E=(D.scale δ).scale s from rfl,scale_pay,scale_pay]]
    linarith only [mul_le_of_le_one_left (mul_nonneg pd.le (v.pay_nn i)) us]
  have h : δ^2*gone G Y (fun i => 1-D.pay i) ≤ gone G Y ((fun _ => δ)-E.pay) := by
    rw [← scaled_gone]
    exact gone_mono G (fun i hi => mul_nonneg pd.le (sub_nonneg.mpr (cap i hi))) fun i _ => g i
  have t : δ^2*(∑ i ∈ Y,(1-D.pay i)*w i) ≤ E.margin Y (fun _ => δ) (fun i => δ*w i) := by
    rw [margin,mul_sum]
    exact sum_le_sum fun i hi => by
      linarith only [mul_le_mul_of_nonneg_right (g i) (mul_nonneg pd.le (nw _ hi))]
  have e : E.returned G Y=s^2*(δ^2*D.returned G Y) := by
    dsimp only [E]
    rw [scaled_return,scaled_return]
  unfold windfall
  linarith only [e,h,t]
def floorBonus (r Z k h : ℕ) (p u : ℝ) :=
  let R := (r:ℝ)+1-Z-k-h
  p^2*(1+k/(4*u))+2*((k:ℝ)/4*max 0 R+max 0 (h-(u-k/4))*max 0 (R-(u-k/4)))
theorem Balanced.prize [Fintype W] (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) {p : ℝ} (pp : 0 < p) (lp : p ≤ D.total) :
    let k := (mid D Y).card
    let h := (high D Y).card
    ∀ b : ℝ, (b ≤ p^2 ∨ ∃ u, D.total ≤ u ∧ b ≤ floorBonus r Z k h p u) →
      Prize (fromGraph N) Y (excess N X r Z) δ p b := by
  intro k h b ok
  have pw := pp.trans_le lp
  let d := p/D.total
  have nd : 0 < d := div_pos pp pw
  have cd : d ≤ 1 := (div_le_one pw).mpr lp
  have eq : d*D.total=p := div_mul_cancel₀ _ pw.ne'
  have g := scaled m.toReady (fun i hi => (m.exact i hi).le) pd ud
  have b₀ := m.earns (sq_nonneg d) (by nlinarith : d^2 ≤ 1) M s ny mi
  refine ⟨W,inferInstance,_,g.scale_of ud nd cd,?_,?_⟩
  · rw [scale_total,scale_total,mul_left_comm,eq]
  refine le_trans ?_ (scaled_total m.toReady ((excess_nn mi).mono s)
    (fun _ _ => (m.cap _).le) pd cd)
  refine mul_le_mul_of_nonneg_left (le_trans ?_ b₀) (sq_nonneg δ)
  have hq : D.total-(k:ℝ)/4 ≤ h := by
    rw [m.total]
    have l : (∑ i ∈ high D Y,D.pay i) ≤ (h:ℝ) := by
      apply le_trans (sum_le_sum fun i _ => (m.cap i).le)
      simp [h]
    exact (show (k:ℝ)/4+_-(k:ℝ)/4 ≤ h by linarith only [l])
  let R := (r:ℝ)+1-Z-k-h
  change b ≤ d^2*(D.total*(D.total+k/4))+
    2*((k:ℝ)/4*max 0 R+((h:ℝ)-(D.total-k/4))*max 0 (R-(D.total-k/4)))
  rcases ok with l|⟨u,v,t⟩
  · have a := mul_nonneg (sub_nonneg.mpr hq) (le_max_left (0:ℝ) (R-(D.total-k/4)))
    have w : 0 ≤ (k:ℝ)/4*max 0 R := by positivity
    have y : d^2*D.total^2=p^2 := by rw [← mul_pow,eq]
    linarith only [l,y,w,a,show 0 ≤ d^2*D.total*k by positivity]
  apply t.trans
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul (max_le (sub_nonneg.mpr hq) (by linarith only [v])) (max_le_max le_rfl
      (by linarith only [v])) (le_max_left _ _) (sub_nonneg.mpr hq))) (by norm_num))
  have pu := pw.trans_le v
  rw [← eq]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) k)]
end Quartz
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Jewel
open Arcs Pool Quartz
variable {B s u p L N M : ℝ} {i : V}
def core (D : Arcs V W) : Arcs V W :=
  {D with E:=D.E.filter (fun e => D.pay (D.fst e)=1/2)}
lemma core_within (v : Balanced D G Y) :
    Within (core D) (mid D Y) := by
  intro e he
  obtain ⟨h,g⟩ := mem_filter.mp he
  exact ⟨mem_filter.mpr ⟨v.left _ h,g⟩,
    mem_filter.mpr ⟨v.right _ h,by change D.pay (D.snd e)=1/2; linarith only [g,v.exact _ h]⟩⟩
lemma core_ready (v : Balanced D G Y) : (core D).Ready G Y :=
  ⟨fun _ he => v.pos _ (mem_filter.mp he).1,fun _ he => v.left _ (mem_filter.mp he).1,
    fun _ he => v.right _ (mem_filter.mp he).1,fun _ he => v.gap _ (mem_filter.mp he).1⟩
lemma core_pay (v : Balanced D G Y) (hi : D.pay i=1/2) : (core D).pay i=1/2 := by
  refine Eq.trans (b:=D.pay i) ?_ hi
  rw [pay,pay,both,both,Pi.add_apply,Pi.add_apply]
  simp only [gather,core,← sum_add_distrib,sum_filter]
  refine sum_congr rfl fun e he => ?_
  split
  · rfl
  next h =>
    have a : D.fst e ≠ i := fun q => h (by rw [q,hi])
    have b : D.snd e ≠ i := fun q => h (by
      have g := v.exact _ he
      rw [q,hi] at g
      linarith only [g])
    simp [a,b]
lemma core_total (v : Balanced D G Y) : (core D).total = (mid D Y).card/4 := by
  have n := core_within v
  have r : (core D).Ready G (mid D Y) := ⟨(core_ready v).pos,fun _ h => (n _ h).1,
    fun _ h => (n _ h).2,(core_ready v).gap⟩
  have g := r.paid
  rw [sum_congr (s₁:=mid D Y) (f:=(core D).pay) rfl (g:=fun _ => (1:ℝ)/2) (fun i hi => core_pay v (mem_filter.mp hi).2),
    sum_const,nsmul_eq_mul] at g
  linarith only [g]
lemma core_valid (v : Balanced D G Y) (pd : 0 < δ) (ud : δ ≤ 1) :
    ((core D).scale δ).Valid G Y (fun _ => δ) δ := by
  apply scaled (core_ready v) _ pd ud
  intro e he
  obtain ⟨a,b⟩ := core_within v _ he
  rw [core_pay v (mem_filter.mp a).2,core_pay v (mem_filter.mp b).2]
  norm_num
def chord (B h L N M : ℝ) :=
  let c := 1-h/B
  h*(M+c*L*N)/((h+c*L)*(h+c*N))
lemma strand {h c f : ℝ} (ph : 0 < h) (nc : 0 ≤ c) (l : 0 ≤ L) (fl : L ≤ f) (fn : f ≤ N) :
    (h*f+c*L*N)/((h+c*L)*(h+c*N)) ≤ f/(h+c*f) := by
  have nf := l.trans fl
  have nn := nf.trans fn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg ph.le nc)
    (mul_nonneg (sub_nonneg.mpr fl) (sub_nonneg.mpr fn))]
lemma fee (v : Batch G Y F C δ B) (L0 : 0 ≤ L) (NN : L ≤ N)
    (hl : ∀ i ∈ F,L ≤ ((Pool.holes G C i).card:ℝ)) (hu : ∀ i ∈ F,((Pool.holes G C i).card:ℝ) ≤ N)
    (m : M ≤ ∑ i ∈ F,((Pool.holes G C i).card:ℝ)) :
    δ*chord B F.card L N M ≤ (outer G F C δ B).total := by
  let h := (F.card:ℝ)
  let c := 1-h/B
  let d := (h+c*L)*(h+c*N)
  have ph : 0 < h := v.nz
  have pc : 0 ≤ c := sub_nonneg.mpr v.reduce
  have nn := L0.trans NN
  have pd : 0 < d := by unfold d; positivity
  let f i := ((Pool.holes G C i).card:ℝ)
  have l : chord B F.card L N M ≤ ∑ i ∈ F,(h*f i+c*L*N)/d := by
    rw [← sum_div,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    refine div_le_div_of_nonneg_right ?_ pd.le
    change h*(M+c*L*N) ≤ h*(∑ i ∈ F,f i)+(F.card:ℝ)*(c*L*N)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left m ph.le) le_rfl
  apply le_trans (mul_le_mul_of_nonneg_left l v.pd.le)
  rw [mul_sum,total,outer]
  dsimp only
  rw [edges_sum]
  refine sum_le_sum fun i hi => ?_
  apply le_trans (mul_le_mul_of_nonneg_left (strand ph pc L0 (hl i hi) (hu i hi)) v.pd.le)
  dsimp only
  rw [sum_const,nsmul_eq_mul]
  unfold unitCost
  dsimp only [h,c]
  exact le_of_eq (by ring)
lemma packed [Fintype W] [Fintype V] (m : Balanced D G Y)
    (v : Batch G Y (high D Y) (low D Y) δ B) (ud : δ ≤ 1)
    (nw : Nonneg Y w) (pp : 0 < p)
    (enough : δ*p ≤ δ*((mid D Y).card/4)+(outer G (high D Y) (low D Y) δ B).total) :
    Prize G Y w δ p (p*(p-(mid D Y).card/4)) := by
  let C := low D Y
  let T := (core D).scale δ
  let A := outer G (high D Y) C δ B
  have t := core_valid m v.pd ud
  have a := v.valid
  have eq : T.total=δ*((mid D Y).card/4) := by unfold T; rw [scale_total,core_total m]
  have l : δ*p ≤ T.total+A.total := by rw [eq]; exact enough
  have pd := v.pd
  have pos := (mul_pos pd pp).trans_le l
  let r := δ*p/(T.total+A.total)
  have pr : 0 < r := by unfold r; positivity
  have ur : r ≤ 1 := (div_le_one pos).mpr l
  have tc : (T.scale r).Valid G Y (fun _ => δ) δ := t.scale_of ud pr ur
  have ac : (A.scale r).Valid G Y (fun _ => δ) δ := a.scale_of ud pr ur
  have wt : Within (T.scale r) (mid D Y) := core_within m
  have wa : Within (A.scale r) (high D Y ∪ C) := outer_within (B:=B) (δ:=δ)
  have sep : Disjoint (mid D Y) (high D Y ∪ C) := by
    apply disjoint_left.mpr
    intro i hi u
    have k : D.pay i=1/2 := (mem_filter.mp hi).2
    rcases mem_union.mp u with h|h
    · exact (mem_filter.mp h).2.ne' k
    exact (mem_filter.mp h).2.ne k
  let R := join (T.scale r) (A.scale r)
  have h := join_valid tc ac wt wa sep
  have z : R.total=δ*p := by
    unfold R
    rw [join_total,scale_total T,scale_total A,← mul_add]
    exact div_mul_cancel₀ _ pos.ne'
  have f (e) (he : e ∈ (A.scale r).E) (i) (hi : i ∈ R.E) :
      G.link ((A.scale r).snd e) (R.snd i) := by
    have j : (A.scale r).snd e ∈ C := (edges_mem he).2.1
    cases i with
    | inl i =>
      have q : R.snd (Sum.inl i) ∈ mid D Y :=
        (wt i (by simpa only [R,join,inl_mem_disjSum] using hi)).2
      exact m.linked j (mem_filter.mp q).1 (mem_filter.mp q).2.le
    | inr i =>
      have q : R.snd (Sum.inr i) ∈ C :=
        (edges_mem (G:=G) (F:=high D Y) (e:=i) (by simpa only [R,join,inr_mem_disjSum,A,scale,outer] using hi)).2.1
      exact m.full _ j _ q
  have ret : (A.scale r).total*R.total ≤ R.returned G Y := bonus tc.toReady ac.toReady f
  have tr : δ*(p-(mid D Y).card/4) ≤ (A.scale r).total := by
    have x := z
    unfold R at x
    rw [join_total,scale_total] at x
    linarith only [x,mul_le_of_le_one_left t.total_nn ur,eq]
  have gn : 0 ≤ gone G Y ((fun _ => δ)-R.pay) := sub_nonneg.mpr (sq_upper _ h.residual)
  have pm : 0 ≤ R.margin Y (fun _ => δ) (fun i => δ*w i) :=
    h.margin_nn (fun i hi => mul_nonneg pd.le (nw _ hi))
  refine ⟨_,inferInstance,R,h,z,?_⟩
  rw [z] at ret
  linarith only [ret,gn,pm,mul_le_mul_of_nonneg_right tr (mul_pos pd pp).le]
lemma caseBatch [Fintype W] [Fintype V] (m : Balanced D G Y)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : 1-δ=δ*B)
    (hp : 0 < ((high D Y).card:ℝ)) (hc : ((high D Y).card:ℝ) ≤ B)
    (lc : ((low D Y).card:ℝ) ≤ B)
    (nw : Nonneg Y w) (pp : 0 < p)
    (L0 : 0 ≤ L) (NN : L ≤ N)
    (hl : ∀ i ∈ high D Y,L ≤ ((Pool.holes G (low D Y) i).card:ℝ))
    (hu : ∀ i ∈ high D Y,((Pool.holes G (low D Y) i).card:ℝ) ≤ N)
    (sum : M ≤ ∑ i ∈ high D Y,((Pool.holes G (low D Y) i).card:ℝ))
    (enough : p ≤ (mid D Y).card/4 + chord B (high D Y).card L N M) :
    Prize G Y w δ p (p*(p-(mid D Y).card/4)) := by
  have v : Batch G Y (high D Y) (low D Y) δ B :=
    ⟨m.full,filter_subset ..,filter_subset ..,disjoint_left.mpr fun _ hi hj =>
      (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le,pd,rate,hp,hc,lc⟩
  refine packed m v ud nw pp ?_
  linarith only [mul_le_mul_of_nonneg_left enough pd.le,fee v L0 NN hl hu sum]
end Jewel
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Gem
open Arcs Quartz
variable {d v : ℝ} {n Z h H : ℕ} {i j : V}
def left (D : Arcs V W) (Y : Finset V) (d : ℝ) := Y.filter (fun i => d < D.pay i)
def past (D : Arcs V W) (Y : Finset V) (d : ℝ) := high D Y \ left D Y d
def used (D : Arcs V W) (Y : Finset V) (d : ℝ) :=
  (low D Y).filter (fun i => 1-d ≤ D.pay i)
def deep (D : Arcs V W) (Y : Finset V) (d : ℝ) :=
  Y.filter (fun i => 0 < D.pay i ∧ D.pay i < 1-d)
def loadAt (D : Arcs V W) (G : Web V) (Y : Finset V) (i : V) :=
  (Pool.holes G (low D Y) i).card
lemma left_high (D : Arcs V W) (Y : Finset V) (pd : 1/2 ≤ d) :
    left D Y d ⊆ high D Y := by
  intro _ hi
  obtain ⟨u,t⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨u,pd.trans_lt t⟩
lemma in_past :
    i ∈ past D Y d ↔ i ∈ high D Y ∧ D.pay i ≤ d := by
  rw [past,mem_sdiff,left,mem_filter]
  exact ⟨fun u => ⟨u.1,le_of_not_gt fun t => u.2 ⟨(mem_filter.mp u.1).1,t⟩⟩,
    fun u => ⟨u.1,fun w => u.2.not_gt w.2⟩⟩
lemma count_used (pd : 1/2 ≤ d) (ud : d < 1)
    (isolated : ∃ i ∈ Y,D.pay i=0) :
    (used D Y d).card+(deep D Y d).card+1 ≤ (low D Y).card := by
  obtain ⟨x,hx,q⟩ := isolated
  have sub : used D Y d∪deep D Y d ⊆ (low D Y).erase x := by
    intro i hi
    refine mem_erase.mpr ⟨?_,?_⟩
    · rintro rfl
      rcases mem_union.mp hi with t|t
      · linarith only [(mem_filter.mp t).2,q,ud]
      · exact (mem_filter.mp t).2.1.ne q.symm
    rcases mem_union.mp hi with t|t
    · exact (mem_filter.mp t).1
    exact mem_filter.mpr ⟨(mem_filter.mp t).1,by linarith only [(mem_filter.mp t).2.2,pd]⟩
  have k := card_le_card sub
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ h g =>
    (mem_filter.mp g).2.2.not_ge (mem_filter.mp h).2)] at k
  apply le_trans (Nat.add_le_add_right k 1)
  exact (card_erase_add_one (mem_filter.mpr ⟨hx,by linarith only [q]⟩ : x ∈ low D Y)).le
lemma past_bound (m : Balanced D G Y) (hi : i ∈ Y) (di : D.pay i ≤ d) :
    loadAt D G Y i ≤ (used D Y d).card := by
  apply card_le_card
  intro j hj
  obtain ⟨u,t⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨u,by linarith only [di,m.bound i hi j (mem_filter.mp u).1 t]⟩
lemma counted (m : Balanced D G Y) (pd : 1/2 ≤ d) :
    (∑ i ∈ deep D Y d,D.pay i) = ∑ i ∈ left D Y d,D.pay i := by
  let L (i) := if 0 < D.pay i ∧ D.pay i < 1-d then (1:ℝ) else 0
  let H (i) := if d < D.pay i then (1:ℝ) else 0
  have a : (∑ i ∈ deep D Y d,D.pay i)=∑ i ∈ Y,D.both D.wt i * L i := by
    rw [deep,sum_filter]
    exact sum_congr rfl fun i _ => by unfold L; split_ifs <;> simp [pay]
  have b : (∑ i ∈ left D Y d,D.pay i)=∑ i ∈ Y,D.both D.wt i * H i := by
    rw [left,sum_filter]
    exact sum_congr rfl fun i _ => by unfold H; split_ifs <;> simp [pay]
  rw [a,b,m.integrate,m.integrate]
  refine sum_congr rfl fun e he => ?_
  have t := m.exact _ he
  have a : ¬(0 < D.pay (D.fst e) ∧ D.pay (D.fst e) < 1-d) := by
    rintro ⟨_,u⟩
    linarith only [u,pd,m.up he]
  have g : (0 < D.pay (D.snd e) ∧ D.pay (D.snd e) < 1-d) ↔ d < D.pay (D.fst e) :=
    ⟨fun h => by linarith only [t,h.2],fun h => ⟨m.snd_pos he,by linarith only [t,h]⟩⟩
  simp only [cost,L,H,a,g,ite_false,if_neg ((m.down he).trans pd).not_gt,zero_add,add_zero]
lemma inside (m : Balanced D G Y) (hi : i ∈ Y) (di : d ≤ D.pay i) :
    (1-d)*(loadAt D G Y i:ℝ) ≤
    (1-d)*(used D Y d).card+(∑ j ∈ deep D Y d,D.pay j)+(deep D Y d).card*(D.pay i-d) := by
  let H := Pool.holes G (low D Y) i
  let A := H \ used D Y d
  have sub : A ⊆ deep D Y d := by
    intro j hj
    obtain ⟨u,w⟩ := mem_sdiff.mp hj
    obtain ⟨t,g⟩ := mem_filter.mp u
    have a : D.pay j < 1-d := lt_of_not_ge fun l => w (mem_filter.mpr ⟨t,l⟩)
    have b := (mem_filter.mp t).1
    exact mem_filter.mpr ⟨b,by linarith only [m.cap i,m.bound _ hi _ b g],a⟩
  have z : (1-d)*A.card ≤ (∑ j ∈ deep D Y d, (D.pay j+(D.pay i-d))) := by
    have n := (show A ⊆ deep D Y d from sub)

    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg n (fun j _ _ =>
      add_nonneg (m.pay_nn j) (sub_nonneg.mpr di)))
    have u : (1-d)*A.card=∑ _j ∈ A,(1-d) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [u]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hj,g⟩ := mem_filter.mp (mem_sdiff.mp hj).1
    linarith only [m.bound _ hi _ (mem_filter.mp hj).1 g]
  have c : H.card ≤ A.card + (used D Y d).card := by
    have e : H ⊆ A ∪ used D Y d := by intro j hj; by_cases t : j ∈ used D Y d; exact mem_union_right _ t; exact mem_union_left _ (mem_sdiff.mpr ⟨hj,t⟩)
    exact (card_le_card e).trans (card_union_le _ _)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at z
  have ud := di.trans (m.cap i).le
  have k := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr c) (sub_nonneg.mpr ud)
  rw [Nat.cast_add] at k
  change (1-d)*(H.card:ℝ) ≤ _
  linarith only [z,k]
structure State where
  j : ℕ
  c : ℕ
  a : ℕ
  b : ℕ
  L : ℕ
  S : ℕ
  P : ℕ
def State.level (o : State) : ℝ := (o.b:ℝ)/((o.a:ℝ)+o.b)
def origin (h k : ℕ) : State := ⟨h,0,1,1,2,0,25000*k⟩
def step (o : State) (x y : ℕ) : State :=
  ⟨o.j-x,o.c+y,x,y,if o.a=o.b then (y+x-1)/x else o.L,
   o.S+x*(o.c+y),o.P+100000*x*y/(x+y)⟩
structure Ledger (D : Arcs V W) (G : Web V) (Y : Finset V) (o : State) : Prop where
  pa : 0 < o.a
  ge : o.a ≤ o.b
  size : (left D Y o.level).card=o.j
  count : (used D Y o.level).card=o.c
  lower : ∀ i ∈ high D Y, o.L ≤ loadAt D G Y i
  seen : (∑ i ∈ past D Y o.level,loadAt D G Y i) ≤ o.S
  due : (o.P:ℝ) + 100000*(∑ i ∈ left D Y o.level,D.pay i) ≤ 100000*D.total
variable {o : State}
lemma start (m : Balanced D G Y) :
    Ledger D G Y (origin (high D Y).card (mid D Y).card) := by
  have a (h k) : (origin h k).level=1/2 := by norm_num [origin,State.level]
  refine ⟨Nat.one_pos,le_rfl,?_,?_,?_,?_,?_⟩
  · rw [a]; rfl
  · rw [a]
    have b : used D Y (1/2)=∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨g,f⟩ := mem_filter.mp hi
      linarith only [f,(mem_filter.mp g).2]
    rw [b]; rfl
  · intro i hi
    have p : 1/2 < D.pay i := (mem_filter.mp hi).2
    have l := m.degree p
    change 2 ≤ loadAt D G Y i
    by_contra! no
    have c := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
      (show loadAt D G Y i ≤ 1 by omega)) (sub_nonneg.mpr (m.cap i).le)
    unfold loadAt at c
    rw [Nat.cast_one] at c
    linarith only [c,p,l]
  · rw [a]
    have b : past D Y (1/2)=∅ := by simp [past,high,left]
    rw [b,sum_empty]; exact Nat.zero_le _
  rw [a,m.total]
  change ((25000*(mid D Y).card:ℕ):ℝ) + 100000*(∑ i ∈ high D Y,D.pay i) ≤ _
  push_cast
  exact le_of_eq (by ring)
namespace Ledger
variable (s : Ledger D G Y o)
include s
lemma pos : (0:ℝ) < o.a := Nat.cast_pos.mpr s.pa
lemma sum_pos : 0 < (o.a:ℝ)+o.b := by have := s.pos; positivity
lemma lower_d : 1/2 ≤ o.level := by
  rw [State.level,le_div_iff₀ s.sum_pos]
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr s.ge]
lemma upper_d : o.level < 1 := by
  rw [State.level,div_lt_iff₀ s.sum_pos]
  linarith only [s.pos]
lemma lower_mass :
    (o.j:ℝ)*o.level ≤ ∑ i ∈ left D Y o.level,D.pay i := by
  apply le_trans _ (sum_le_sum (f:=fun _ => o.level) fun i hi => (mem_filter.mp hi).2.le)
  rw [sum_const,nsmul_eq_mul,s.size]
lemma admissible (m : Balanced D G Y) (hj : 0 < o.j) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ o.j ∧ x*o.b < y*o.a ∧
      (o.P:ℝ)+100000*o.j*((y:ℝ)/((x:ℝ)+y)) ≤ 100000*D.total ∧
      Ledger D G Y (step o x y) := by
  obtain ⟨t,ht,least⟩ := (left D Y o.level).exists_min_image D.pay
    (card_pos.mp (s.size.symm ▸ hj))
  let v := D.pay t
  have lt : o.level < v := (mem_filter.mp ht).2
  have hv := s.lower_d.trans_lt lt
  have uv : v < 1 := m.cap _
  let A := Y.filter (fun i => D.pay i=v)
  let B := Y.filter (fun i => D.pay i=1-v)
  let x := A.card
  let y := B.card
  have px : 0 < x := card_pos.mpr ⟨t,mem_filter.mpr ⟨(mem_filter.mp ht).1,rfl⟩⟩
  have p : 0 < (x:ℝ) := Nat.cast_pos.mpr px
  have n : 0 < (x:ℝ)+y := by positivity
  have g : (x:ℝ)*v=y*(1-v) := m.group v hv
  have eq : v=(y:ℝ)/((x:ℝ)+y) := (eq_div_iff n.ne').mpr (by linarith only [g])
  have lev : (step o x y).level=v := eq.symm
  have xy : x < y := by
    rw [eq,lt_div_iff₀ n] at hv
    exact_mod_cast (by linarith only [hv] : (x:ℝ)<y)
  have ax : x*o.b < y*o.a := by
    rw [State.level,eq,div_lt_div_iff₀ s.sum_pos n] at lt
    exact_mod_cast (by linarith only [lt] : (x:ℝ)*o.b < y*o.a)
  have sa : A ⊆ left D Y o.level := by
    intro i hi
    obtain ⟨u,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨u,h.symm ▸ lt⟩
  have lx : x ≤ o.j := (card_le_card sa).trans_eq s.size
  have pay : (o.j:ℝ)*v ≤ ∑ i ∈ left D Y o.level,D.pay i := by
    apply le_trans _ (sum_le_sum (f:=fun _ => v) least)
    rw [sum_const,nsmul_eq_mul,s.size]
  have nextLeft : left D Y v = left D Y o.level \ A := by
    ext i
    simp only [left,mem_filter,mem_sdiff,A]
    constructor
    · exact fun ⟨u,w⟩ => ⟨⟨u,lt.trans w⟩,fun z => w.ne' z.2⟩
    rintro ⟨⟨u,w⟩,z⟩
    exact ⟨u,lt_of_le_of_ne (least i (mem_filter.mpr ⟨u,w⟩)) (fun q => z ⟨u,q.symm⟩)⟩
  have ub : used D Y v=used D Y o.level∪B := by
    ext i
    constructor
    · intro hi
      obtain ⟨u,gi⟩ := mem_filter.mp hi
      rcases le_total (1-o.level) (D.pay i) with b|b
      · exact mem_union_left _ (mem_filter.mpr ⟨u,b⟩)
      by_cases r : 1-o.level = D.pay i
      · exact mem_union_left _ (mem_filter.mpr ⟨u,r.le⟩)
      have ip : D.pay i ≠ 0 := by linarith only [gi,uv]
      obtain ⟨e,he,w|w⟩ := m.incident ip
      · have a := m.up he
        rw [w] at a
        exact (a.not_gt (mem_filter.mp u).2).elim
      have z := m.exact e he
      rw [w] at z
      have l : D.fst e ∈ left D Y o.level := mem_filter.mpr
        ⟨m.left _ he,by linarith only [z,lt_of_le_of_ne b (Ne.symm r)]⟩
      have rt : v ≤ D.pay (D.fst e) := least _ l
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp u).1,
        by linarith only [z,gi,rt]⟩)
    intro hi
    rcases mem_union.mp hi with h|h
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,by linarith only [lt,(mem_filter.mp h).2]⟩
    obtain ⟨u,k⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨u,by linarith only [k,hv]⟩,k.ge⟩
  have dj : Disjoint (used D Y o.level) B := disjoint_left.mpr
    fun _ hi hj => by linarith only [lt,(mem_filter.mp hi).2,(mem_filter.mp hj).2]
  have count : (used D Y v).card = o.c+y := by rw [ub,card_union_of_disjoint dj,s.count]
  refine ⟨x,y,px,lx,ax,?_,px,xy.le,?_,?_,?_,?_,?_⟩
  · rw [← eq]
    linarith only [s.due,pay]
  · rw [lev,nextLeft,card_sdiff_of_subset sa,s.size]
    rfl
  · rw [lev]; exact count
  · intro i hi
    change (if o.a=o.b then (y+x-1)/x else o.L) ≤ _
    split
    next h =>
      have w : o.level=1/2 := by
        rw [State.level,div_eq_iff s.sum_pos.ne']
        rw [h]
        ring
      have j : v ≤ D.pay i := least _ (by rw [w]; exact hi)
      have e := m.degree (mem_filter.mp hi).2
      change D.pay i ≤ (loadAt D G Y i:ℝ)*(1-D.pay i) at e
      have c : v ≤ (loadAt D G Y i:ℝ)*(1-v) :=
        j.trans (e.trans (mul_le_mul_of_nonneg_left (by linarith only [j]) (by positivity)))
      have q : (y:ℝ) ≤ (loadAt D G Y i:ℝ)*x := by
        rw [eq] at c
        field_simp at c
        linarith only [c]
      have d : y ≤ (loadAt D G Y i)*x := by exact_mod_cast q
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul px).mpr (by rw [Nat.succ_mul]; omega))
    exact s.lower _ hi
  · have b : past D Y v=past D Y o.level∪A := by
      ext i
      rw [in_past,mem_union,in_past]
      constructor
      · rintro ⟨u,e⟩
        rcases le_or_gt (D.pay i) o.level with a|a
        · exact .inl ⟨u,a⟩
        have g : v ≤ D.pay i := least i (mem_filter.mpr ⟨(mem_filter.mp u).1,a⟩)
        exact .inr (mem_filter.mpr ⟨(mem_filter.mp u).1,e.antisymm g⟩)
      rintro (⟨u,w⟩|l)
      · exact ⟨u,w.trans lt.le⟩
      obtain ⟨u,w⟩ := mem_filter.mp l
      exact ⟨mem_filter.mpr ⟨u,w.symm ▸ hv⟩,w.le⟩
    have dj : Disjoint (past D Y o.level) A := disjoint_left.mpr fun _ hi hj =>
      (in_past.mp hi).2.not_gt ((mem_filter.mp hj).2.symm ▸ lt)
    rw [lev,b,sum_union dj]
    refine Nat.add_le_add s.seen ?_
    exact sum_le_card_nsmul _ _ _ (fun i hi =>
      (past_bound m (mem_filter.mp hi).1 (mem_filter.mp hi).2.le).trans_eq count)
  · have t : (∑ i ∈ left D Y o.level,D.pay i) =
        (∑ i ∈ left D Y v,D.pay i)+(x:ℝ)*v := by
      rw [nextLeft,← sum_sdiff (f:=D.pay) sa]
      rw [sum_congr (s₁:=A) (f:=D.pay) rfl (g:=fun _ => v) (fun _ hi => (mem_filter.mp hi).2),
        sum_const,nsmul_eq_mul]
    have q := Nat.div_mul_le_self (100000*x*y) (x+y)
    have k : ((100000*x*y/(x+y):ℕ):ℝ)*((x:ℝ)+y) ≤ 100000*x*y := by exact_mod_cast q
    have l : ((100000*x*y/(x+y):ℕ):ℝ) ≤ 100000*(x:ℝ)*v := by
      rw [eq,← mul_div_assoc,le_div_iff₀ n]
      exact k
    rw [lev]
    dsimp only [step]
    rw [Nat.cast_add]
    linarith only [t,s.due,l]
lemma fits (isolated : ∃ i ∈ Y,D.pay i=0) (nlow : (low D Y).card=n+1) :
    o.c+(deep D Y o.level).card ≤ n := by
  have u := count_used s.lower_d s.upper_d isolated
  rw [s.count,nlow] at u
  omega
lemma upper (m : Balanced D G Y) (isolated : ∃ i ∈ Y,D.pay i=0)
    (nlow : (low D Y).card=n+1) :
    ∀ i ∈ high D Y, loadAt D G Y i ≤ if o.j=0 then o.c else n := by
  intro i hi
  split
  next z =>
    have l : D.pay i ≤ o.level := by
      by_contra! a
      have g := card_pos.mpr (show (left D Y o.level).Nonempty from
        ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,a⟩⟩)
      rw [s.size,z] at g
      omega
    exact (past_bound m (mem_filter.mp hi).1 l).trans_eq s.count
  obtain ⟨j,hj,q⟩ := isolated
  have sub : Pool.holes G (low D Y) i ⊆ (low D Y).erase j := by
    intro t ht
    obtain ⟨u,k⟩ := mem_filter.mp ht
    refine mem_erase.mpr ⟨?_,u⟩
    intro t
    subst t
    linarith only [m.bound _ (mem_filter.mp hi).1 _ hj k,m.cap i,q]
  have z := card_le_card sub
  have a := card_erase_add_one (mem_filter.mpr ⟨hj,by linarith only [q]⟩ : j ∈ low D Y)
  change ((low D Y).erase j).card + 1 = (low D Y).card at a
  rw [nlow] at a
  unfold loadAt
  omega
lemma budget {M : ℕ} (m : Balanced D G Y) (isolated : ∃ i ∈ Y,D.pay i=0)
    (nlow : (low D Y).card=n+1)
    (total : M ≤ ∑ i ∈ high D Y,loadAt D G Y i) :
    M ≤ o.S+n*o.j ∧
    (o.a:ℝ)*M+(n-o.c:ℕ)*(o.j:ℝ)*o.b ≤
      (o.a:ℝ)*(o.S+(o.j:ℝ)*o.c) +
        ((o.a:ℝ)+o.b)*((o.j:ℝ)+(n-o.c:ℕ))*(∑ i ∈ left D Y o.level,D.pay i) := by
  let F := left D Y o.level
  let N := n-o.c
  have co := s.fits isolated nlow
  have z : (deep D Y o.level).card ≤ N := by unfold N; omega
  have t : M ≤ o.S+∑ i ∈ F,loadAt D G Y i := by
    apply total.trans
    rw [← sum_sdiff (f:=loadAt D G Y) (left_high D Y s.lower_d)]
    exact Nat.add_le_add_right s.seen _
  constructor
  · have c : (∑ i ∈ F,loadAt D G Y i) ≤ F.card*n := by
      refine sum_le_card_nsmul _ _ _ (fun i hi => ?_)
      have a := s.upper m isolated nlow i (left_high D Y s.lower_d hi)
      split at a <;> omega
    rw [show F.card=o.j from s.size,mul_comm] at c
    omega
  let q := ∑ i ∈ F,D.pay i
  have a (i) (hi : i ∈ F) :
      (1-o.level)*(loadAt D G Y i:ℝ) ≤
      ((1-o.level)*o.c+q)+(N:ℝ)*(D.pay i-o.level) := by
    have w := inside m (mem_filter.mp hi).1 (mem_filter.mp hi).2.le
    rw [counted m s.lower_d,s.count] at w
    exact w.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z)
      (sub_nonneg.mpr (mem_filter.mp hi).2.le)))
  have sum := sum_le_sum a
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,
     sum_const,nsmul_eq_mul,show F.card=o.j from s.size] at sum
  rify at t
  have u : (1-o.level)*(M:ℝ)+(N:ℝ)*o.j*o.level ≤
      (1-o.level)*(o.S+(o.j:ℝ)*o.c)+((o.j:ℝ)+N)*q := by
    unfold q at *
    linarith only [sum,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr s.upper_d.le)]
  rw [State.level] at u
  have a₀ := s.sum_pos
  field_simp at u
  change (o.a:ℝ)*M+(N:ℝ)*o.j*o.b ≤
      (o.a:ℝ)*(o.S+(o.j:ℝ)*o.c)+((o.a:ℝ)+o.b)*((o.j:ℝ)+N)*q
  linarith only [u]
end Ledger
open Local617
variable {K : SimpleGraph V}
lemma miss_cap (m : Balanced D (fromGraph K) Y) (sub : A ⊆ high D Y) :
    let T := mid D Y ∪ A
    let C := low D Y
    Disjoint C T ∧ T.card=(mid D Y).card+A.card ∧
      mass Kᶜ (C∪T)+T.card ≤ T.card^2+2*(∑ i ∈ A, loadAt D (fromGraph K) Y i) := by
  intro T C
  have dj : Disjoint C T := by
    refine disjoint_left.mpr fun i hi ht => ?_
    have l : D.pay i < 1/2 := (mem_filter.mp hi).2
    rcases mem_union.mp ht with h|h
    · exact l.ne (mem_filter.mp h).2
    exact l.not_ge (mem_filter.mp (sub h)).2.le
  have ma : Disjoint (mid D Y) A := disjoint_left.mpr fun _ hi hj =>
    (mem_filter.mp (sub hj)).2.ne' (mem_filter.mp hi).2
  have w : cnt Kᶜ T C=∑ i ∈ A,loadAt D (fromGraph K) Y i := by
    rw [cnt,show T=mid D Y∪A from rfl,sum_union ma]
    have e (i) (hi : i ∈ mid D Y) : deg Kᶜ C i=0 := by
      rw [← Pool.card_holes,card_eq_zero,eq_empty_iff_forall_notMem]
      exact fun j hj => (mem_filter.mp hj).2
        ((fromGraph K).sym (m.linked (mem_filter.mp hj).1 (mem_filter.mp hi).1 (mem_filter.mp hi).2.le))
    rw [sum_eq_zero e,zero_add]
    exact sum_congr rfl (fun i _ => (Pool.card_holes K C i).symm)
  refine ⟨dj,card_union_of_disjoint ma,?_⟩
  rw [mass_union _ dj,w,Launch.complement m.full]
  linarith only [mass_upper Kᶜ T]
def need (r Z k h : ℕ) := ((2*(r-1)*Z+(k+h)+1)-(k+h)^2)/2
lemma total (m : Balanced D (fromGraph K) Y) (P : Palette K r) (ny : Y.card=r+Z) :
    need r Z (mid D Y).card (high D Y).card ≤
      ∑ i ∈ high D Y,loadAt D (fromGraph K) Y i := by
  obtain ⟨dj,n,v⟩ := miss_cap m (Subset.rfl)
  have b := P.small_mass (low D Y∪(mid D Y∪high D Y))
  rw [card_union_of_disjoint dj,n,← add_assoc,partition_card D Y,ny] at b
  rw [n] at v
  unfold need
  have w := show 2*(r-1)*(r+Z)=2*(r-1)*r+2*(r-1)*Z by ring
  omega
lemma Ledger.few (s : Ledger D (fromGraph K) Y o) (m : Balanced D (fromGraph K) Y)
    (f : Few K Y r H) (ny : Y.card=r+Z) (z : o.j=Z) :
    let t := (mid D Y).card+(high D Y).card-Z
    2*H+t ≤ t^2+2*o.S := by
  intro t
  have sub : past D Y o.level ⊆ high D Y := sdiff_subset
  obtain ⟨dj,n,v⟩ := miss_cap m sub
  let T := mid D Y ∪ past D Y o.level
  have h := card_le_card (left_high D Y s.lower_d)
  rw [s.size,z] at h
  have g : T.card=t := by
    rw [show T=mid D Y∪past D Y o.level from rfl,n,past,card_sdiff_of_subset (left_high D Y s.lower_d),
       s.size,z]
    dsimp only [t]
    omega
  have pl : (low D Y).card + (mid D Y).card + (high D Y).card = r+Z :=
    (partition_card D Y).trans ny
  have k : (low D Y∪T).card=r := by
    rw [card_union_of_disjoint dj,g]
    unfold t
    omega
  have a := f (low D Y ∪ T) (union_subset (filter_subset ..)
    (union_subset (filter_subset ..) (sub.trans (filter_subset ..)))) k
  change mass Kᶜ (low D Y∪T) + T.card ≤ T.card^2+2*_ at v
  rw [g] at v
  have b := s.seen
  omega
end Gem
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Gem
open Quartz Arcs Wall
abbrev Gate := ℕ → ℕ → Bool
def Stop (G : Web V) (Y : Finset V) (w : V → ℝ) (δ : ℝ) (Z : ℕ) (pay : Gate) :=
  ∀ A E : ℕ, pay A E → Prize G Y w δ (unit (100000*Z+A)) (unit E) → False
def baseBonus (Z U : ℕ) := (100000*Z+U)^2/100000
def strictBonus (r Z k h U A : ℕ) :=
  let R := r+1-(Z+k+h)
  let u := 100000*Z+U
  let p := 100000*Z+A
  p^2/100000+k*p^2/(4*u) + (50000*k*R) +
    (2*(100000*h+25000*k-u)*(100000*(r+1)+25000*k-(100000*(Z+k+h)+u)))/100000
def looseBonus (Z k B : ℕ) :=
  let p := 100000*Z+B
  p*(p-25000*k)/100000
variable {Z H k h U A B M t L n l : ℕ} {o : State} {pay : Gate}
lemma div_le (m n : ℕ) : ((m/n:ℕ):ℝ)*(n:ℝ) ≤ m := by
  exact_mod_cast Nat.div_mul_le_self m n
lemma base : unit (baseBonus Z U) ≤ (unit (100000*Z+U))^2 := by
  unfold unit baseBonus
  have g := div_le ((100000*Z+U)^2) 100000
  push_cast at *
  linarith only [g]
lemma loose (v : 25000*k ≤ 100000*Z+B) :
    unit (looseBonus Z k B) ≤ unit (100000*Z+B)*(unit (100000*Z+B)-k/4) := by
  let p := 100000*Z+B
  have g := div_le (p*(p-25000*k)) 100000
  unfold unit looseBonus
  rw [Nat.cast_mul,Nat.cast_sub v] at g
  norm_num only [Nat.cast_ofNat,Nat.cast_mul] at g
  unfold p at g
  linarith only [g]
lemma remMax (m n : ℕ) :
    ((m-n:ℕ):ℝ) = max 0 ((m:ℝ)-n) := by
  rcases le_total m n with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
lemma strict (p : 0 < 100000*Z+U) :
    unit (strictBonus r Z k h U A) ≤
      floorBonus r Z k h (unit (100000*Z+A)) (unit (100000*Z+U)) := by
  let R := (r:ℝ)+1-Z-k-h
  let x := 100000*Z+A
  let y := 100000*Z+U
  let a := 100000*h+25000*k-y
  let b := 100000*(r+1)+25000*k-(100000*(Z+k+h)+y)
  have g : 0 < (y:ℝ) := Nat.cast_pos.mpr p
  have j := div_le (x^2) 100000
  have c := div_le (k*x^2) (4*y)
  have z := div_le (2*a*b) 100000
  have a₀ : (a:ℝ)=100000*max 0 ((h:ℝ)-(unit y-k/4)) := by
    rw [show a=100000*h+25000*k-y from rfl,remMax,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100000)]
    unfold unit
    push_cast
    rw [mul_zero]
    exact congrArg (max 0) (by ring)
  have b₀ : (b:ℝ)=100000*max 0 (R-(unit y-k/4)) := by
    dsimp only [b]
    rw [remMax,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100000)]
    unfold unit R
    push_cast
    rw [mul_zero]
    exact congrArg (max 0) (by ring)
  have r₁ : ((r+1-(Z+k+h):ℕ):ℝ)=max 0 R := by
    rw [remMax]
    push_cast
    unfold R
    exact congrArg (max 0) (by ring)
  have u : ((k*x^2/(4*y):ℕ):ℝ) ≤ 100000*(unit x)^2*(k/(4*unit y)) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow] at c
    unfold unit
    norm_num only [Nat.cast_ofNat] at c
    field_simp
    linarith only [c]
  rw [Nat.cast_mul,Nat.cast_mul] at z
  rw [Nat.cast_pow] at j
  norm_num only [Nat.cast_ofNat] at j z
  rw [a₀,b₀] at z
  change unit (x^2/100000+k*x^2/(4*y)+50000*k*(r+1-(Z+k+h))+(2*a*b)/100000) ≤
    (unit x)^2*(1+k/(4*unit y))+2*((k:ℝ)/4*max 0 R+max 0 (h-(unit y-k/4))*max 0 (R-(unit y-k/4)))
  rw [unit,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul (50000*k),Nat.cast_mul 50000,r₁]
  norm_num only [Nat.cast_ofNat]
  have v : (unit x)^2 = (x:ℝ)^2/100000^2 := by unfold unit; ring
  linarith only [u,v,z,j]
def rigid (n M t : ℕ) (o : State) : Bool :=
  let s := o.a+o.b
  let N := n-o.c
  decide (s*t ≤ o.P*s+100000*o.j*o.b ∨
    (0 < o.j ∧ t*(s*(o.j+N))+100000*o.a*(o.S+o.j*o.c) ≤
      o.P*(s*(o.j+N))+100000*(o.a*M+N*o.j*o.b)))
def cover (b k h L N M t : ℕ) : Bool :=
  let d := (b*h+(b-h)*L)*(b*h+(b-h)*N)
  decide (0 < h ∧ h ≤ b ∧ L ≤ N ∧ 25000*k ≤ t ∧
    t*d ≤ 25000*k*d+100000*h*b*(b*M+(b-h)*L*N))
lemma rigid_ok (s : Ledger D G Y o) (m : Balanced D G Y)
    (isolated : ∃ i ∈ Y,D.pay i=0) (nlow : (low D Y).card=n+1)
    (total : M ≤ ∑ i ∈ high D Y,loadAt D G Y i) (ok : rigid n M t o) :
    (t:ℝ) ≤ 100000*D.total := by
  let q := ∑ i ∈ left D Y o.level,D.pay i
  let N := n-o.c
  have a : (o.j:ℝ)*o.b ≤ q*((o.a:ℝ)+o.b) := by
    have b := s.lower_mass
    rw [State.level,← mul_div_assoc,div_le_iff₀ s.sum_pos] at b
    exact b
  have b : (o.P:ℝ)+100000*q ≤ 100000*D.total := s.due
  unfold rigid at ok
  rcases of_decide_eq_true ok with l|⟨p,l⟩
  · rify at l
    apply le_of_mul_le_mul_left _ s.sum_pos
    linarith only [l,a,mul_le_mul_of_nonneg_right b s.sum_pos.le]
  change t*((o.a+o.b)*(o.j+N))+100000*o.a*(o.S+o.j*o.c) ≤
      o.P*((o.a+o.b)*(o.j+N))+100000*(o.a*M+N*o.j*o.b) at l
  rify at l
  have u : 0 < (o.j:ℝ)+N := by have := Nat.cast_pos (α:=ℝ) |>.mpr p; positivity
  have g := mul_pos s.sum_pos u
  have w := (s.budget m isolated nlow total).2
  dsimp only [q,N] at *
  apply le_of_mul_le_mul_left _ g
  linarith only [l,w,mul_le_mul_of_nonneg_right b g.le]
lemma cover_ok {b N : ℕ} (ok : cover b k h L N M t) :
    0 < h ∧ h ≤ b ∧ L ≤ N ∧ 25000*k ≤ t ∧
    unit t ≤ k/4+Jewel.chord b h L N M := by
  unfold cover at ok
  obtain ⟨p,g,v,i,w⟩ := of_decide_eq_true ok
  refine ⟨p,g,v,i,?_⟩
  have ph : 0 < (h:ℝ) := Nat.cast_pos.mpr p
  have pb := ph.trans_le (Nat.cast_le.mpr g)
  rify [g] at w
  have n : 0 ≤ (b:ℝ)-h := sub_nonneg.mpr (Nat.cast_le.mpr g)
  have z : 0 ≤ 1-(h:ℝ)/b := sub_nonneg.mpr ((div_le_one pb).mpr (Nat.cast_le.mpr g))
  unfold unit Jewel.chord
  dsimp only
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  field_simp
  linarith only [w]
def children (o : State) (t n : ℕ) (f : State → Bool) : Bool :=
  decide (0 < o.j) && (List.range (o.j+1)).all fun x =>
    decide (x=0) || (List.range (n-o.c+1)).all fun y =>
      decide (y*o.a ≤ x*o.b ∨ t*(x+y) ≤ o.P*(x+y)+100000*o.j*y) ||
        f (step o x y)
lemma children_ok {f : State → Bool} (s : Ledger D G Y o) (m : Balanced D G Y)
    (isolated : ∃ i ∈ Y,D.pay i=0) (nlow : (low D Y).card=n+1) (lt : 100000*D.total < (t:ℝ))
    (ok : children o t n f) :
    ∃ u : State, Ledger D G Y u ∧ f u := by
  rw [children,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨x,y,p,q,v,w,c⟩ := s.admissible m ok.1
  have a := ok.2 x (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at a
  have a := a.resolve_left p.ne'
  rw [List.all_eq_true] at a
  have u : o.c + y ≤ n := by
    have k := c.fits isolated nlow
    dsimp only [step] at k
    omega
  have a := a y (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at a
  refine ⟨_,c,a.resolve_left ?_⟩
  rintro (h|h)
  · exact v.not_ge h
  rify at h
  have l := w.trans_lt lt
  have e : 0 < (x:ℝ)+y := by have := Nat.cast_pos (α:=ℝ) |>.mpr p; positivity
  field_simp at l
  linarith only [h,l]
def done (r Z H k h A B : ℕ) (o : State) : Bool :=
  let M := need r Z k h
  let n := r+Z-(k+h+1)
  let t := k+h-Z
  decide (o.S+n*o.j < M ∨ (o.j=Z ∧ t^2+2*o.S < 2*H+t)) ||
    rigid n M (100000*Z+A) o ||
    (decide (B ≠ 0) && cover (r-1) k h o.L (if o.j=0 then o.c else n) M (100000*Z+B))
def walk (r Z H k h A B : ℕ) : ℕ → State → Bool
  | 0,o => done r Z H k h A B o
  | d+1,o => done r Z H k h A B o ||
    children o (100000*Z+A) (r+Z-(k+h+1)) (walk r Z H k h A B d)
open Local617
variable {K : SimpleGraph V}
structure Arena (D : Arcs V W) (K : SimpleGraph V) (Y : Finset V) (r Z H k h : ℕ) : Prop where
  m : Balanced D (fromGraph K) Y
  isolated : ∃ i ∈ Y,D.pay i=0
  pal : Palette K r
  few : Few K Y r H
  ny : Y.card=r+Z
  mid : (Quartz.mid D Y).card=k
  high : (Quartz.high D Y).card=h
  t : Z+1 ≤ k+h
namespace Arena
variable (field : Arena D K Y r Z H k h)
include field
lemma size : (low D Y).card=r+Z-(k+h+1)+1 := by
  have e := partition_card D Y
  rw [field.mid,field.high,field.ny] at e
  obtain ⟨i,hi,l⟩ := field.isolated
  have g : 0 < (low D Y).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,by linarith only [l]⟩⟩
  omega
lemma cost : need r Z k h ≤ ∑ i ∈ Quartz.high D Y,loadAt D (fromGraph K) Y i := by
  have g := total field.m field.pal field.ny
  rwa [field.mid,field.high] at g
lemma run [Fintype V] [Fintype W] (pd : 0 < δ) (ud : δ ≤ 1)
    (rate : (r:ℝ)*δ=1) (nw : Nonneg Y w)
    (stop : Stop (fromGraph K) Y w δ Z pay) (nz : 0 < Z)
    (rateB : B ≠ 0 → pay B (looseBonus Z k B))
    (lt : 100000*D.total < (↑(100000*Z+A:ℕ):ℝ))
    (d : ℕ) (s : Ledger D (fromGraph K) Y o)
    (run : walk r Z H k h A B d o) : False := by
  have complete (o : State) (s : Ledger D (fromGraph K) Y o)
      (endp : done r Z H k h A B o) : False := by
    unfold done at endp
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at endp
    rcases endp with ((small|⟨v,f⟩)|reg)|⟨ne,c⟩
    · exact small.not_ge (s.budget field.m field.isolated field.size field.cost).1
    · have g := s.few field.m field.few field.ny v
      rw [field.mid,field.high] at g
      exact f.not_ge g
    · exact lt.not_ge (rigid_ok s field.m field.isolated field.size field.cost reg)
    obtain ⟨hp,hb,LN,hk,good⟩ := cover_ok c
    have lr := field.t
    have n := field.size
    have v : 1 ≤ r := by omega
    have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
    have sub : (low D Y).card ≤ r-1 := by omega
    have p : 0 < unit (100000*Z+B) := by unfold unit; positivity
    have a := s.upper field.m field.isolated field.size
    have cc := field.cost
    apply stop B _ (rateB ne)
    apply Prize.weaken (p:= unit (100000*Z+B)*(unit (100000*Z+B)-k/4)) _ (loose hk)
    rw [← field.mid]
    apply Jewel.caseBatch field.m pd ud dr _ _ (Nat.cast_le.mpr sub) nw p
      (Nat.cast_nonneg o.L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (s.lower i hi))
      (fun i hi => Nat.cast_le.mpr (a i hi)) (M:=↑(need r Z k h)) _ _
    · rw [field.high]; exact Nat.cast_pos.mpr hp
    · rw [field.high]; exact Nat.cast_le.mpr hb
    · have b := Nat.cast_le (α:=ℝ) |>.mpr cc
      rw [Nat.cast_sum] at b
      exact b
    · rw [field.mid,field.high]
      exact good
  induction d generalizing o with
  | zero => exact complete o s run
  | succ d ih =>
    rw [walk,Bool.or_eq_true] at run
    rcases run with r|r
    · exact complete o s r
    obtain ⟨a,sa,ta⟩ := children_ok s field.m field.isolated field.size lt r
    exact ih sa ta
end Arena
def process (r Z H U d k h : ℕ) (pay : Gate) (t : ℕ × ℕ) : Bool :=
  let A := t.1
  let B := t.2
  (pay A (strictBonus r Z k h U A)) &&
    (decide (B=0) || pay B (looseBonus Z k B)) &&
    walk r Z H k h A B d (origin h k)
def ballot (r Z H U d : ℕ) (pay : Gate) (data : List (List (ℕ × ℕ))) : Bool :=
  decide (U ≤ 100000) && pay U (baseBonus Z U) &&
    (List.range (4*Z+4)).all fun k =>
      decide (k=1) || (List.range (2*Z+2)).all fun h =>
        decide (k+h < Z+2 ∨ 4*Z+4 ≤ k+2*h) ||
          process r Z H U d k h pay ((data.getD k []).getD h (U,0))
def Trial (r Z H : ℕ) (pay : Gate) :=
  ∃ U d data, ballot r Z H U d pay data
lemma trial [Fintype V] [Fintype W] (m : Balanced D (fromGraph K) Y)
    (M : Core K r X a) (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg K X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (isolated : ∃ i ∈ Y,D.pay i=0) (f : Few K Y r H) (nz : 0 < Z)
    (stop : Stop (fromGraph K) Y (excess K X r Z) δ Z pay)
    (ok : Trial r Z H pay)
    (enough : Z+2 ≤ (mid D Y).card+(high D Y).card) : False := by
  obtain ⟨U,d,data,ok⟩ := ok
  rw [ballot,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨uu,base_ok⟩,all⟩ := ok
  have lim : D.total < unit (100000*Z+U) := by
    by_contra! l
    exact stop U _ base_ok (m.prize M s ny mi pd ud (by unfold unit; positivity) l _
      (Or.inl base))
  let k := (mid D Y).card
  let h := (high D Y).card
  have kh : k+2*h < 4*Z+4 := by
    have v := m.bound_total
    unfold unit at lim
    push_cast at lim
    have n : (U:ℝ) ≤ 100000 := by exact_mod_cast uu
    have y : (k:ℝ)+2*h < (4:ℝ)*Z+4 := by
      dsimp only [k,h]
      linarith only [lim,v,n]
    exact_mod_cast y
  have a := all k (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at a
  have b := a.resolve_left m.mid_size
  rw [List.all_eq_true] at b
  have c := b h (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at c
  have g := c.resolve_left (not_or.mpr ⟨enough.not_gt,kh.not_ge⟩)
  let A := ((data.getD k []).getD h (U,0)).1
  let B := ((data.getD k []).getD h (U,0)).2
  change (pay A (strictBonus r Z k h U A) &&
    (decide (B=0) || pay B (looseBonus Z k B)) &&
    walk r Z H k h A B d (origin h k)) = true at g
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at g
  have l : 100000*D.total < (↑(100000*Z+A:ℕ):ℝ) := by
    by_contra! l
    have v : unit (100000*Z+A) ≤ D.total := by unfold unit; linarith only [l]
    exact stop A _ g.1.1 (m.prize M s ny mi pd ud (by unfold unit; positivity) v _
      (Or.inr ⟨_,lim.le,strict (by omega)⟩))
  have field : Arena D K Y r Z H k h := ⟨m,isolated,M.pal,f,ny,rfl,rfl,
    (Nat.le_succ _).trans enough⟩
  exact field.run pd ud rate ((excess_nn mi).mono s) stop nz (fun z => g.1.2.resolve_left z)
    l d (start m) g.2
end Gem
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Almond
open Gem Quartz
def rate (r Z : ℕ) : Gate := fun A E => Torch.price r Z A 0x61a80 E
lemma test46z1 : Trial 46 1 3 (rate 46 1) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x10488,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x1041c,0)],
    [(0x14438,0),(0x11362,0),(0xf262,0)],
    [(0x14438,0),(0x10425,0)],
    [(0x14438,0),(0xf2e5,0)]],?_⟩
  decide +kernel
lemma test46z2 : Trial 46 2 4 (rate 46 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x102a7,0),(0xe1d3,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x1018b,0),(0xe13a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xf0d0,0),(0xd1fc,0)],
    [(0x14438,0),(0x14438,0),(0x100e5,0),(0xe113,0)],
    [(0x14438,0),(0x14438,0),(0xf0a5,0),(0xd24c,0)],
    [(0x14438,0),(0x14438,0),(0xe160,0)],
    [(0x14438,0),(0x14438,0),(0xd30e,0)]],?_⟩
  decide +kernel
lemma test46z3 : Trial 46 3 7 (rate 46 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10294,0),(0xe45d,0),(0xc88a,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x100c6,0),(0xe314,0),(0xc7c1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf106,0),(0xd4c7,0),(0xbad6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe240,0),(0xc769,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xf02d,0),(0xd46c,0),(0xbaf4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe1e0,0),(0xc784,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd483,0),(0xbb81,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc80f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbc7f,0)],
    [(0x14438,0),(0x14438,0),(0xc90b,0)],
    [(0x14438,0),(0x14438,0),(0xbdec,0)]],?_⟩
  decide +kernel
lemma test46z4 : Trial 46 4 12 (rate 46 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10455,0),(0xe8b6,0),(0xcf67,0),(0xb84e,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x101d2,0),(0xe6bc,0),(0xcdef,0),(0xb753,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf30a,0),(0xd95d,0),(0xc1ea,0),(0xac9a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe537,0),(0xccea,0),(0xb6c9,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd853,0),(0xc15d,0),(0xac84,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe428,0),(0xcc58,0),(0xb6af,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd7bd,0),(0xc140,0),(0xacdd,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcc38,0),(0xb706,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc195,0),(0xada5,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcc8b,0),(0xb7cd,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc25a,0),(0xaedc,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb903,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb082,0)],
    [(0x14438,0),(0x14438,0),(0xbaaa,0)],
    [(0x14438,0),(0x14438,0),(0xb297,0)],
    [],
    [(0x14438,0),(0xb51b,0)]],?_⟩
  decide +kernel
lemma test46z5 : Trial 46 5 16 (rate 46 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x107ef,0),(0xeee8,0),(0xd81e,0),(0xc379,0),(0xb0e6,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x104b4,0x12991),(0xec38,0),(0xd5f3,0),(0xc1ce,0),(0xafb5,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf6e1,0),(0xdfc6,0),(0xcad4,0),(0xb7f5,0),(0xa717,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xea00,0),(0xd43d,0),(0xc095,0),(0xaef6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xde0b,0),(0xc997,0),(0xb733,0),(0xa6cb,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd2fb,0),(0xbfcf,0),(0xaea7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdcc4,0),(0xc8cd,0),(0xb6e1,0),(0xa6ee,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd22e,0),(0xbf7b,0),(0xaec8,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdbf2,0),(0xc876,0),(0xb700,0),(0xa780,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd1d3,0),(0xbf98,0),(0xaf59,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc890,0),(0xb78f,0),(0xa881,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc025,0),(0xb059,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb88f,0),(0xa9f0,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc124,0),(0xb1c8,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb9fe,0),(0xabcf,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb3a7,0)],
    [(0x14438,0),(0x14438,0),(0xbbdd,0),(0xae1c,0)],
    [(0x14438,0),(0x14438,0),(0xb5f5,0)],
    [(0x14438,0),(0x14438,0),(0xb0d8,0)],
    [(0x14438,0),(0xb8b3,0)],
    [(0x14438,0),(0xb404,0)],
    [(0xb635,0)],
    [(0xb64e,0)]],?_⟩
  decide +kernel
lemma test47z1 : Trial 47 1 3 (rate 47 1) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x103ec,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x10385,0)],
    [(0x14438,0),(0x11278,0),(0xf22a,0)],
    [(0x14438,0),(0x1038e,0)],
    [(0x14438,0),(0xf2a6,0)]],?_⟩
  decide +kernel
lemma test47z2 : Trial 47 2 4 (rate 47 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x101f9,0),(0xe1c6,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x100ea,0),(0xe133,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xf083,0),(0xd238,0)],
    [(0x14438,0),(0x14438,0),(0x1004c,0),(0xe10e,0)],
    [(0x14438,0),(0x14438,0),(0xf05a,0),(0xd284,0)],
    [(0x14438,0),(0x14438,0),(0xe157,0)],
    [(0x14438,0),(0x14438,0),(0xd33d,0)]],?_⟩
  decide +kernel
lemma test47z3 : Trial 47 3 7 (rate 47 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x101c0,0),(0xe40b,0),(0xc8a1,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10007,0),(0xe2d2,0),(0xc7e1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf090,0),(0xd4be,0),(0xbb20,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe207,0),(0xc78d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xefc1,0),(0xd466,0),(0xbb3b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe1ac,0),(0xc7a6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd47c,0),(0xbbc3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc82b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbcb5,0)],
    [(0x14438,0),(0x14438,0),(0xc91c,0)],
    [(0x14438,0),(0x14438,0),(0xbe12,0)]],?_⟩
  decide +kernel
lemma test47z4 : Trial 47 4 12 (rate 47 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10344,0),(0xe80b,0),(0xcf09,0),(0xb825,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x100df,0),(0xe628,0),(0xcda2,0),(0xb735,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf255,0),(0xd8f8,0),(0xc1bd,0),(0xac8f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe4b6,0),(0xcca9,0),(0xb6b1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd7fb,0),(0xc136,0),(0xac79,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe3b3,0),(0xcc1e,0),(0xb699,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd76b,0),(0xc11b,0),(0xacce,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcc00,0),(0xb6ec,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc16c,0),(0xad8d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcc4e,0),(0xb7aa,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc228,0),(0xaeb6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8d2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb049,0)],
    [(0x14438,0),(0x14438,0),(0xba66,0)],
    [(0x14438,0),(0x14438,0),(0xb246,0)],
    [],
    [(0x14438,0),(0xb4ad,0)]],?_⟩
  decide +kernel
lemma test47z5 : Trial 47 5 16 (rate 47 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x1068b,0),(0xedcd,0),(0xd733,0),(0xc2a8,0),(0xb018,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10377,0x127a5),(0xeb3d,0),(0xd522,0),(0xc111,0),(0xaef6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf5d8,0),(0xdeef,0),(0xca19,0),(0xb741,0),(0xa654,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe91f,0x128f5),(0xd381,0),(0xbfe7,0),(0xae40,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdd49,0),(0xc8eb,0),(0xb687,0),(0xa60b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd24e,0),(0xbf2a,0),(0xadf5,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdc12,0),(0xc82b,0),(0xb639,0),(0xa62d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd18a,0),(0xbeda,0),(0xae15,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdb4a,0),(0xc7d7,0),(0xb657,0),(0xa6b8,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd134,0),(0xbef5,0),(0xae9f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc7f1,0),(0xb6e0,0),(0xa7ad,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbf7d,0),(0xaf93,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb7d4,0),(0xa90c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc070,0),(0xb0f2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb932,0),(0xaad5,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb2bb,0)],
    [(0x14438,0),(0x14438,0),(0xbafc,0),(0xad07,0)],
    [(0x14438,0),(0x14438,0),(0xb4ee,0)],
    [(0x14438,0),(0x14438,0),(0xafa3,0)],
    [(0x14438,0),(0xb78c,0)],
    [(0x14438,0),(0xb2aa,0)],
    [(0xb4e6,0)],
    [(0xb4c8,0)]],?_⟩
  decide +kernel
lemma test48z1 : Trial 48 1 3 (rate 48 1) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x10357,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x102f5,0)],
    [(0x14438,0),(0x11199,0),(0xf1f4,0)],
    [(0x14438,0),(0x102fe,0)],
    [(0x14438,0),(0xf26b,0)]],?_⟩
  decide +kernel
lemma test48z2 : Trial 48 2 4 (rate 48 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10155,0),(0xe1bb,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x10052,0),(0xe12f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xf03b,0),(0xd274,0)],
    [(0x14438,0),(0x14438,0),(0xffbc,0),(0xe10c,0)],
    [(0x14438,0),(0x14438,0),(0xf014,0),(0xd2bd,0)],
    [(0x14438,0),(0x14438,0),(0xe152,0)],
    [(0x14438,0),(0x14438,0),(0xd36e,0)]],?_⟩
  decide +kernel
lemma test48z3 : Trial 48 3 7 (rate 48 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x100f9,0),(0xe3c3,0),(0xc8bf,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff54,0),(0xe297,0),(0xc807,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf023,0),(0xd4ba,0),(0xbb6e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe1d6,0),(0xc7b7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xef5d,0),(0xd466,0),(0xbb89,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe17e,0),(0xc7cf,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd47b,0),(0xbc0a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc84e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbcf1,0)],
    [(0x14438,0),(0x14438,0),(0xc934,0)],
    [(0x14438,0),(0x14438,0),(0xbe3f,0)]],?_⟩
  decide +kernel
lemma test48z4 : Trial 48 4 12 (rate 48 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10245,0),(0xe770,0),(0xceba,0),(0xb80c,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfffc,0),(0xe5a3,0),(0xcd63,0),(0xb727,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf1af,0),(0xd8a1,0),(0xc19f,0),(0xac94,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe441,0),(0xcc76,0),(0xb6aa,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd7af,0),(0xc11d,0),(0xac7f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe34a,0),(0xcbf1,0),(0xb692,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd726,0),(0xc103,0),(0xacd0,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcbd4,0),(0xb6e2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc151,0),(0xad87,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcc1f,0),(0xb797,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc205,0),(0xaea3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8b2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb024,0)],
    [(0x14438,0),(0x14438,0),(0xba34,0)],
    [(0x14438,0),(0x14438,0),(0xb20a,0)]],?_⟩
  decide +kernel
lemma test48z5 : Trial 48 5 16 (rate 48 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x1053f,0),(0xecca,0),(0xd662,0),(0xc1f4,0),(0xaf6c,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10250,0x125d6),(0xea58,0),(0xd469,0),(0xc06f,0),(0xae58,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf4e3,0),(0xde2f,0),(0xc977,0),(0xb6a9,0),(0xa5b3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe853,0),(0xd2db,0),(0xbf53,0),(0xadaa,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdc9c,0),(0xc857,0),(0xb5f8,0),(0xa56d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd1b6,0),(0xbe9f,0),(0xad62,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdb73,0),(0xc79f,0),(0xb5ae,0),(0xa58d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd0fb,0),(0xbe52,0),(0xad80,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc750,0),(0xb5ca,0),(0xa613,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd0a9,0),(0xbe6d,0),(0xae04,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc769,0),(0xb64d,0),(0xa6fd,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbeee,0),(0xaeee,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb736,0),(0xa84c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbfd6,0),(0xb03d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb885,0),(0xaa01,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb1f2,0)],
    [(0x14438,0),(0x14438,0),(0xba3a,0),(0xac1a,0)],
    [(0x14438,0),(0x14438,0),(0xb40c,0)],
    [(0x14438,0),(0x14438,0),(0xae99,0)],
    [(0x14438,0),(0xb68d,0)],
    [(0x14438,0),(0xb17d,0)],
    [],
    [(0xb372,0)]],?_⟩
  decide +kernel
lemma test49z1 : Trial 49 1 3 (rate 49 1) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x102c9,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x1026b,0)],
    [(0x14438,0),(0x110c2,0),(0xf1c0,0)],
    [(0x14438,0),(0x10274,0)],
    [(0x14438,0),(0xf232,0)]],?_⟩
  decide +kernel
lemma test49z2 : Trial 49 2 4 (rate 49 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x100ba,0),(0xe1b3,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xffc2,0),(0xe12d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xeff8,0),(0xd2b1,0)],
    [(0x14438,0),(0x14438,0),(0xff32,0),(0xe10c,0)],
    [(0x14438,0),(0x14438,0),(0xefd3,0),(0xd2f7,0)],
    [(0x14438,0),(0x14438,0),(0xe14f,0)],
    [(0x14438,0),(0x14438,0),(0xd3a0,0)]],?_⟩
  decide +kernel
lemma test49z3 : Trial 49 3 7 (rate 49 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x1003d,0),(0xe382,0),(0xc8e2,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfeab,0),(0xe264,0),(0xc832,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xefbe,0),(0xd4bc,0),(0xbbc2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe1ab,0),(0xc7e6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xef00,0),(0xd46c,0),(0xbbdb,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe157,0),(0xc7fc,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd480,0),(0xbc57,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc876,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbd34,0)],
    [(0x14438,0),(0x14438,0),(0xc952,0)],
    [(0x14438,0),(0x14438,0),(0xbe73,0)]],?_⟩
  decide +kernel
lemma test49z4 : Trial 49 4 12 (rate 49 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10156,0),(0xe6e3,0),(0xce79,0),(0xb802,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff28,0),(0xe52b,0),(0xcd31,0),(0xb727,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf115,0),(0xd855,0),(0xc18d,0),(0xaca7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe3d9,0),(0xcc4e,0),(0xb6af,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd76e,0),(0xc111,0),(0xac94,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe2ec,0),(0xcbcf,0),(0xb699,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd6eb,0),(0xc0f8,0),(0xace1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcbb4,0),(0xb6e4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc142,0),(0xad90,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcbfb,0),(0xb792,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc1ee,0),(0xae9f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8a1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb010,0)],
    [(0x14438,0),(0x14438,0),(0xba12,0)],
    [(0x14438,0),(0x14438,0),(0xb1e1,0)]],?_⟩
  decide +kernel
lemma test49z5 : Trial 49 5 16 (rate 49 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x1040a,0),(0xebdd,0),(0xd5a9,0),(0xc15a,0),(0xaede,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x1013d,0x12421),(0xe988,0),(0xd3c6,0),(0xbfe6,0),(0xadd5,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf401,0),(0xdd83,0),(0xc8ec,0),(0xb62b,0),(0xa530,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe79a,0),(0xd24a,0),(0xbed6,0),(0xad2f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdc01,0),(0xc7d8,0),(0xb582,0),(0xa4ee,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd132,0),(0xbe2a,0),(0xacea,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdae5,0),(0xc729,0),(0xb53b,0),(0xa50d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd07f,0),(0xbde1,0),(0xad08,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc6dd,0),(0xb556,0),(0xa58c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd031,0),(0xbdfa,0),(0xad86,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc6f5,0),(0xb5d4,0),(0xa66c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbe76,0),(0xae66,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb6b3,0),(0xa7ad,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbf55,0),(0xafa6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb7f3,0),(0xa94f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb148,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xab51,0)],
    [(0x14438,0),(0x14438,0),(0xb34b,0)],
    [(0x14438,0),(0x14438,0),(0xadb3,0)],
    [(0x14438,0),(0xb5af,0)],
    [(0x14438,0),(0xb077,0)],
    [],
    [(0xb247,0)]],?_⟩
  decide +kernel
lemma test50z1 : Trial 50 1 3 (rate 50 1) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x10241,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x101e7,0)],
    [(0x14438,0),(0x10ff5,0),(0xf18f,0)],
    [(0x14438,0),(0x101ef,0)],
    [(0x14438,0),(0xf1fc,0)]],?_⟩
  decide +kernel
lemma test50z2 : Trial 50 2 4 (rate 50 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10026,0),(0xe1ae,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xff39,0),(0xe12e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xefb9,0),(0xd2ee,0)],
    [(0x14438,0),(0x14438,0),(0xfeaf,0),(0xe10e,0)],
    [(0x14438,0),(0x14438,0),(0xef95,0),(0xd331,0)],
    [(0x14438,0),(0x14438,0),(0xe14e,0)],
    [(0x14438,0),(0x14438,0),(0xd3d3,0)]],?_⟩
  decide +kernel
lemma test50z3 : Trial 50 3 7 (rate 50 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff8c,0),(0xe349,0),(0xc90a,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe0b,0),(0xe236,0),(0xc861,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xef60,0),(0xd4c3,0),(0xbc19,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe185,0),(0xc818,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xeeaa,0),(0xd476,0),(0xbc31,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe135,0),(0xc82e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd489,0),(0xbca7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc8a2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbd7b,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xbead,0)]],?_⟩
  decide +kernel
lemma test50z4 : Trial 50 4 12 (rate 50 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10077,0),(0xe664,0),(0xce44,0),(0xb804,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe60,0),(0xe4be,0),(0xcd0a,0),(0xb733,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf086,0),(0xd814,0),(0xc185,0),(0xacc7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe37a,0),(0xcc31,0),(0xb6bf,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd737,0),(0xc10f,0),(0xacb4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe298,0),(0xcbb7,0),(0xb6aa,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd6ba,0),(0xc0f7,0),(0xacff,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb9d,0),(0xb6f3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc13e,0),(0xada6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcbe2,0),(0xb799,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc1e3,0),(0xaeaa,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb89d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb00b,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xb1c9,0)]],?_⟩
  decide +kernel
lemma test50z5 : Trial 50 5 16 (rate 50 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x102e9,0),(0xeb05,0),(0xd504,0),(0xc0d6,0),(0xae69,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x1003b,0),(0xe8c9,0),(0xd337,0),(0xbf72,0),(0xad6c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf331,0),(0xdce8,0),(0xc874,0),(0xb5c4,0),(0xa4c8,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe6f1,0),(0xd1ca,0),(0xbe6e,0),(0xaccd,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdb77,0),(0xc76c,0),(0xb522,0),(0xa489,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd0bf,0),(0xbdca,0),(0xac8b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xda68,0),(0xc6c4,0),(0xb4de,0),(0xa4a7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd014,0),(0xbd84,0),(0xaca7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc67c,0),(0xb4f9,0),(0xa521,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcfc9,0),(0xbd9c,0),(0xad20,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc693,0),(0xb571,0),(0xa5f8,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbe13,0),(0xadf7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb646,0),(0xa72b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbee8,0),(0xaf2a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb779,0),(0xa8ba,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb0ba,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xaaa6,0)],
    [(0x14438,0),(0x14438,0),(0xb2a7,0)],
    [(0x14438,0),(0x14438,0),(0xacef,0)],
    [],
    [(0x14438,0),(0xaf95,0)],
    [],
    [(0xb143,0)]],?_⟩
  decide +kernel
lemma test51z1 : Trial 51 1 3 (rate 51 1) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x101be,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x10168,0)],
    [(0x14438,0),(0x10f2f,0),(0xf161,0)],
    [(0x14438,0),(0x10170,0)],
    [(0x14438,0),(0xf1c9,0)]],?_⟩
  decide +kernel
lemma test51z2 : Trial 51 2 4 (rate 51 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff99,0),(0xe1ac,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xfeb6,0),(0xe130,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xef7e,0),(0xd32b,0)],
    [(0x14438,0),(0x14438,0),(0xfe32,0),(0xe111,0)],
    [(0x14438,0),(0x14438,0),(0xef5c,0),(0xd36b,0)],
    [(0x14438,0),(0x14438,0),(0xe14f,0)],
    [(0x14438,0),(0x14438,0),(0xd407,0)]],?_⟩
  decide +kernel
lemma test51z3 : Trial 51 3 7 (rate 51 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfee5,0),(0xe315,0),(0xc936,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfd74,0),(0xe20e,0),(0xc894,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xef09,0),(0xd4ce,0),(0xbc73,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe165,0),(0xc84e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xee5b,0),(0xd485,0),(0xbc8a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe118,0),(0xc863,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd497,0),(0xbcfc,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc8d3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbdc7,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xbeec,0)]],?_⟩
  decide +kernel
lemma test51z4 : Trial 51 4 12 (rate 51 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xffa5,0),(0xe5ef,0),(0xce1a,0),(0xb812,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfda5,0),(0xe45b,0),(0xcced,0),(0xb749,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf003,0),(0xd7dd,0),(0xc188,0),(0xacf2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe325,0),(0xcc1d,0),(0xb6da,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd709,0),(0xc116,0),(0xace0,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe24d,0),(0xcba8,0),(0xb6c6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd691,0),(0xc100,0),(0xad27,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb8f,0),(0xb70b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc144,0),(0xadc7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcbd1,0),(0xb7ab,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc1e2,0),(0xaec1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8a4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb013,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xb1be,0)]],?_⟩
  decide +kernel
lemma test51z5 : Trial 51 5 16 (rate 51 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x101dc,0),(0xea3e,0),(0xd472,0),(0xc066,0),(0xae0b,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff4b,0),(0xe81b,0),(0xd2b8,0),(0xbf12,0),(0xad18,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf26f,0),(0xdc5d,0),(0xc80e,0),(0xb571,0),(0xa478,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe657,0),(0xd15b,0),(0xbe19,0),(0xac80,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdafc,0),(0xc711,0),(0xb4d6,0),(0xa43c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd05b,0),(0xbd7b,0),(0xac42,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd9f8,0),(0xc670,0),(0xb495,0),(0xa458,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcfb7,0),(0xbd38,0),(0xac5c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc62b,0),(0xb4af,0),(0xa4ce,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcf70,0),(0xbd50,0),(0xacd1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc641,0),(0xb522,0),(0xa59b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbdc1,0),(0xad9e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb5ee,0),(0xa6c2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbe8d,0),(0xaec4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb714,0),(0xa841,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb044,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xaa18,0)],
    [(0x14438,0),(0x14438,0),(0xb21c,0)],
    [(0x14438,0),(0x14438,0),(0xac49,0)],
    [],
    [(0x14438,0),(0xaed2,0)],
    [],
    [(0xb060,0)]],?_⟩
  decide +kernel
lemma test52z1 : Trial 52 1 3 (rate 52 1) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x10141,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x100ee,0)],
    [(0x14438,0),(0x10e72,0),(0xf134,0)],
    [(0x14438,0),(0x100f6,0)],
    [(0x14438,0),(0xf198,0)]],?_⟩
  decide +kernel
lemma test52z2 : Trial 52 2 4 (rate 52 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff13,0),(0xe1ab,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xfe39,0),(0xe134,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xef47,0),(0xd369,0)],
    [(0x14438,0),(0x14438,0),(0xfdbb,0),(0xe117,0)],
    [(0x14438,0),(0x14438,0),(0xef26,0),(0xd3a6,0)],
    [(0x14438,0),(0x14438,0),(0xe152,0)],
    [(0x14438,0),(0x14438,0),(0xd43b,0)]],?_⟩
  decide +kernel
lemma test52z3 : Trial 52 3 7 (rate 52 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe47,0),(0xe2e8,0),(0xc965,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfce6,0),(0xe1ec,0),(0xc8ca,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xeeb7,0),(0xd4dd,0),(0xbcd0,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe149,0),(0xc887,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xee10,0),(0xd496,0),(0xbce6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe0ff,0),(0xc89b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd4a8,0),(0xbd53,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc906,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbe16,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xbf2f,0)]],?_⟩
  decide +kernel
lemma test52z4 : Trial 52 4 12 (rate 52 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfedf,0),(0xe585,0),(0xcdf9,0),(0xb829,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfcf5,0),(0xe402,0),(0xccd9,0),(0xb768,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xef88,0),(0xd7ae,0),(0xc193,0),(0xad27,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe2d9,0),(0xcc11,0),(0xb6fe,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd6e2,0),(0xc126,0),(0xad15,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe209,0),(0xcba1,0),(0xb6ea,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd66f,0),(0xc110,0),(0xad59,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb89,0),(0xb72d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc151,0),(0xadf3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcbc8,0),(0xb7c6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc1e9,0),(0xaee2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8b4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb027,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xb1c1,0)]],?_⟩
  decide +kernel
lemma test52z5 : Trial 52 5 16 (rate 52 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x100df,0),(0xe988,0),(0xd3f0,0),(0xc009,0),(0xadc1,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe6a,0),(0xe77b,0),(0xd249,0),(0xbec2,0),(0xacd9,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf1bc,0),(0xdbe1,0),(0xc7b7,0),(0xb530,0),(0xa43e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe5ca,0),(0xd0fa,0),(0xbdd4,0),(0xac47,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xda8e,0),(0xc6c5,0),(0xb49c,0),(0xa404,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd005,0),(0xbd3c,0),(0xac0b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd995,0),(0xc62b,0),(0xb45e,0),(0xa41f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcf68,0),(0xbcfc,0),(0xac25,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc5e9,0),(0xb476,0),(0xa490,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcf23,0),(0xbd13,0),(0xac94,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc5fd,0),(0xb4e4,0),(0xa555,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbd80,0),(0xad59,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb5a8,0),(0xa670,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xae74,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb6c3,0),(0xa7df,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xafe3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xa9a3,0)],
    [(0x14438,0),(0x14438,0),(0xb1a9,0)],
    [(0x14438,0),(0x14438,0),(0xabbd,0)],
    [],
    [(0x14438,0),(0xae2c,0)]],?_⟩
  decide +kernel
lemma test53z1 : Trial 53 1 3 (rate 53 1) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x100c8,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x10079,0)],
    [(0x14438,0),(0x10dbb,0),(0xf109,0)],
    [(0x14438,0),(0x10081,0)],
    [(0x14438,0),(0xf16a,0)]],?_⟩
  decide +kernel
lemma test53z2 : Trial 53 2 4 (rate 53 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe93,0),(0xe1ac,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xfdc2,0),(0xe13a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xef12,0),(0xd3a6,0)],
    [(0x14438,0),(0x14438,0),(0xfd49,0),(0xe11e,0)],
    [(0x14438,0),(0x14438,0),(0xeef3,0),(0xd3e0,0)],
    [(0x14438,0),(0x14438,0),(0xe157,0)],
    [(0x14438,0),(0x14438,0),(0xd46f,0)]],?_⟩
  decide +kernel
lemma test53z3 : Trial 53 3 7 (rate 53 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfdb1,0),(0xe2bf,0),(0xc998,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfc5e,0),(0xe1cd,0),(0xc903,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xee6b,0),(0xd4ef,0),(0xbd2f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe131,0),(0xc8c2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xedcb,0),(0xd4ab,0),(0xbd44,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe0ea,0),(0xc8d5,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd4bc,0),(0xbdac,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc93c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbe67,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xbf75,0)]],?_⟩
  decide +kernel
lemma test53z4 : Trial 53 4 12 (rate 53 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe25,0),(0xe525,0),(0xcde0,0),(0xb848,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfc4f,0),(0xe3b1,0),(0xcccc,0),(0xb78f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xef16,0),(0xd787,0),(0xc1a6,0),(0xad63,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe294,0),(0xcc0c,0),(0xb729,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd6c3,0),(0xc13d,0),(0xad53,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe1cd,0),(0xcba1,0),(0xb716,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd655,0),(0xc128,0),(0xad94,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb89,0),(0xb756,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc166,0),(0xae28,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb7e9,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc1f8,0),(0xaf0d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8ce,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb045,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xb1cf,0)]],?_⟩
  decide +kernel
lemma test53z5 : Trial 53 5 16 (rate 53 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfff1,0),(0xe8e0,0),(0xd37e,0),(0xbfbb,0),(0xad8a,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfd96,0),(0xe6e9,0),(0xd1e7,0),(0xbe82,0),(0xacab,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf116,0),(0xdb71,0),(0xc76e,0),(0xb4ff,0),(0xa416,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe549,0),(0xd0a7,0),(0xbd9d,0),(0xac1f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xda2c,0),(0xc686,0),(0xb471,0),(0xa3df,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcfbb,0),(0xbd0c,0),(0xabe6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd93e,0),(0xc5f2,0),(0xb435,0),(0xa3f9,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcf25,0),(0xbccf,0),(0xabfe,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc5b3,0),(0xb44c,0),(0xa465,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcee3,0),(0xbce4,0),(0xac69,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc5c7,0),(0xb4b6,0),(0xa522,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbd4d,0),(0xad26,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb573,0),(0xa632,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xae36,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb682,0),(0xa792,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xaf97,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xa945,0)],
    [(0x14438,0),(0x14438,0),(0xb14a,0)],
    [(0x14438,0),(0x14438,0),(0xab49,0)],
    [],
    [(0x14438,0),(0xad9f,0)]],?_⟩
  decide +kernel
lemma test54z1 : Trial 54 1 3 (rate 54 1) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x10055,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x10009,0)],
    [(0x14438,0),(0x10d0c,0),(0xf0e0,0)],
    [(0x14438,0),(0x10010,0)],
    [(0x14438,0),(0xf13d,0)]],?_⟩
  decide +kernel
lemma test54z2 : Trial 54 2 4 (rate 54 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe18,0),(0xe1ae,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xfd50,0),(0xe141,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xeee1,0),(0xd3e2,0)],
    [(0x14438,0),(0x14438,0),(0xfcdc,0),(0xe126,0)],
    [(0x14438,0),(0x14438,0),(0xeec3,0),(0xd41b,0)],
    [(0x14438,0),(0x14438,0),(0xe15c,0)],
    [(0x14438,0),(0x14438,0),(0xd4a4,0)]],?_⟩
  decide +kernel
lemma test54z3 : Trial 54 3 7 (rate 54 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfd23,0),(0xe29b,0),(0xc9cd,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfbde,0),(0xe1b3,0),(0xc93e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xee24,0),(0xd504,0),(0xbd8f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe11d,0),(0xc900,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xed8b,0),(0xd4c2,0),(0xbda3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe0d9,0),(0xc912,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd4d3,0),(0xbe07,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc975,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbebb,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xbfbe,0)]],?_⟩
  decide +kernel
lemma test54z4 : Trial 54 4 12 (rate 54 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfd75,0),(0xe4cc,0),(0xcdd0,0),(0xb86f,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfbb2,0),(0xe368,0),(0xccc6,0),(0xb7bd,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xeeac,0),(0xd766,0),(0xc1bf,0),(0xada7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe256,0),(0xcc0d,0),(0xb75b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd6aa,0),(0xc15a,0),(0xad97,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe197,0),(0xcba6,0),(0xb749,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd640,0),(0xc146,0),(0xadd6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb90,0),(0xb786,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc182,0),(0xae64,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb813,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc20e,0),(0xaf40,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8ef,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb06c,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xb1e6,0)]],?_⟩
  decide +kernel
lemma test54z5 : Trial 54 5 16 (rate 54 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff12,0),(0xe846,0),(0xd319,0),(0xbf7c,0),(0xad63,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfccf,0),(0xe663,0),(0xd193,0),(0xbe50,0),(0xac8d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf07b,0),(0xdb0d,0),(0xc732,0),(0xb4dd,0),(0xa3ff,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe4d4,0),(0xd05f,0),(0xbd74,0),(0xac06,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd9d6,0),(0xc653,0),(0xb454,0),(0xa3ca,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcf7c,0),(0xbce8,0),(0xabcf,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd8f0,0),(0xc5c5,0),(0xb41b,0),(0xa3e3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xceec,0),(0xbcad,0),(0xabe7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc588,0),(0xb431,0),(0xa44b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcead,0),(0xbcc2,0),(0xac4e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc59c,0),(0xb497,0),(0xa501,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbd27,0),(0xad03,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb54c,0),(0xa606,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xae08,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb650,0),(0xa759,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xaf5b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xa8fa,0)],
    [(0x14438,0),(0x14438,0),(0xb0fd,0)],
    [(0x14438,0),(0x14438,0),(0xaaea,0)],
    [],
    [(0x14438,0),(0xad29,0)]],?_⟩
  decide +kernel
lemma test55z1 : Trial 55 1 3 (rate 55 1) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xffe5,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xff9c,0)],
    [(0x14438,0),(0x10c63,0),(0xf0b9,0)],
    [(0x14438,0),(0xffa4,0)],
    [(0x14438,0),(0xf112,0)]],?_⟩
  decide +kernel
lemma test55z2 : Trial 55 2 4 (rate 55 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfda4,0),(0xe1b2,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xfce3,0),(0xe149,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xeeb2,0),(0xd41f,0)],
    [(0x14438,0),(0x14438,0),(0xfc73,0),(0xe12f,0)],
    [(0x14438,0),(0x14438,0),(0xee95,0),(0xd455,0)],
    [(0x14438,0),(0x14438,0),(0xe163,0)],
    [(0x14438,0),(0x14438,0),(0xd4d9,0)]],?_⟩
  decide +kernel
lemma test55z3 : Trial 55 3 7 (rate 55 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfc9c,0),(0xe27b,0),(0xca04,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfb63,0),(0xe19c,0),(0xc97a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xede2,0),(0xd51b,0),(0xbdf0,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe10c,0),(0xc93e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xed4e,0),(0xd4dc,0),(0xbe03,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe0ca,0),(0xc950,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd4ec,0),(0xbe64,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc9af,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbf11,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xc00a,0)]],?_⟩
  decide +kernel
lemma test55z4 : Trial 55 4 12 (rate 55 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfcd0,0),(0xe47c,0),(0xcdc5,0),(0xb89c,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfb1e,0),(0xe325,0),(0xccc6,0),(0xb7f1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xee4a,0),(0xd74b,0),(0xc1dd,0),(0xadf1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe21e,0),(0xcc14,0),(0xb792,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd697,0),(0xc17d,0),(0xade2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe166,0),(0xcbb1,0),(0xb781,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd631,0),(0xc169,0),(0xae1e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb9c,0),(0xb7bc,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc1a3,0),(0xaea6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb844,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc22a,0),(0xaf7b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb917,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb09b,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xb207,0)]],?_⟩
  decide +kernel
lemma test55z5 : Trial 55 5 16 (rate 55 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe41,0),(0xe7b8,0),(0xd2c0,0),(0xbf4b,0),(0xad4a,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfc15,0),(0xe5e8,0),(0xd149,0),(0xbe29,0),(0xac7d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xefeb,0),(0xdab4,0),(0xc702,0),(0xb4c7,0),(0xa3f7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe469,0),(0xd021,0),(0xbd56,0),(0xabfb,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd988,0),(0xc62b,0),(0xb443,0),(0xa3c4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcf48,0),(0xbcd0,0),(0xabc6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd8ac,0),(0xc5a3,0),(0xb40c,0),(0xa3dc,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcebd,0),(0xbc97,0),(0xabdd,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc568,0),(0xb422,0),(0xa440,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xce80,0),(0xbcab,0),(0xac40,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc57b,0),(0xb484,0),(0xa4ef,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbd0c,0),(0xacef,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb532,0),(0xa5ea,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xade9,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb62c,0),(0xa730,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xaf2f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xa8c1,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xaa9e,0)]],?_⟩
  decide +kernel
lemma test55z6 : Trial 55 6 33 (rate 55 6) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x100f1,0x11b38),(0xec33,0),(0xd8f9,0),(0xc739,0),(0xb6e5,0),(0xa7f2,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe4a,0x11c4d),(0xe9e8,0),(0xd709,0),(0xc59f,0),(0xb5a0,0),(0xa700,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf2ca,0),(0xdf59,0),(0xcd62,0),(0xbcd9,0),(0xadb4,0),(0x9fe8,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe7ef,0),(0xd568,0),(0xc455,0),(0xb4a9,0),(0xa65a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xddb4,0),(0xcc14,0),(0xbbdf,0),(0xad0c,0),(0x9f90,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd417,0),(0xc358,0),(0xb3ff,0),(0xa600,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb15,0),(0xbb33,0),(0xacb1,0),(0x9f83,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc2aa,0),(0xb3a2,0),(0xa5f2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xca64,0),(0xbad4,0),(0xaca2,0),(0x9fc2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd262,0),(0xc249,0),(0xb391,0),(0xa630,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xca01,0),(0xbac3,0),(0xacdf,0),(0xa04c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc236,0),(0xb3cd,0),(0xa6ba,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbafe,0),(0xad68,0),(0xa121,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb456,0),(0xa78f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbb85,0),(0xae3d,0),(0xa242,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb52a,0),(0xa8b0,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xaf5d,0),(0xa3ae,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb64b,0),(0xaa1c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb0ca,0),(0xa565,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xabd4,0)],
    [(0x14438,0),(0x14438,0),(0xb283,0),(0xa767,0)],
    [(0x14438,0),(0x14438,0),(0xadd8,0)],
    [(0x14438,0),(0x14438,0),(0xa9b6,0)],
    [(0x14438,0),(0xb027,0)],
    [(0x14438,0),(0xac50,0)],
    [(0xae21,0)],
    [(0xae20,0)]],?_⟩
  decide +kernel
end Almond
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Gem
open Local617 Arcs Quartz
variable {N : SimpleGraph V} {Z H T : ℕ} {pay : Gate}
structure Pivot (N : SimpleGraph V) (X : Finset V) (r Z H a : ℕ) (δ : ℝ) (pay : Gate) : Prop where
  core : Core N r X a
  nz : 1 ≤ Z
  pd : 0 < δ
  ud : δ ≤ 1
  rate : (r:ℝ)*δ=1
  mi : ∀ i ∈ X,r+Z ≤ deg N X i+1
  few : Few N X r H
  stop : ∀ x ∈ X, (block N X x).card=r+Z →
    Stop (fromGraph N) (block N X x) (excess N X r Z) δ Z pay
structure Cluster (N : SimpleGraph V) (X C : Finset V) (r Z : ℕ) : Prop where
  sub : C ⊆ X
  cl : Full (fromGraph N) C
  size : C.card+1=r
  witness : ∃ x ∈ C,(block N X x).card=r+Z
theorem cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (ok : Trial r Z H pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z := by
  let Y := block N X x
  have sub : Y ⊆ X := block_subset N hx
  obtain ⟨D,m⟩ := obtain_balanced (fromGraph N) Y
  have v : x ∈ Y := mem_insert_self ..
  have e : D.pay x=0 := m.center v (fun j hj =>
    (mem_filter.mp (show j ∈ Packet617.row (fromGraph N) X x by
      rw [fromGraph_row _ hx]; exact hj)).2)
  have l := P.core.cl (low D Y) ((filter_subset _ _).trans sub)
    (fun i hi j hj ne => (m.full i hi j hj).resolve_left ne)
  have u := partition_card D Y
  change Y.card=r+Z at ny
  rw [ny] at u
  have nr := P.core.hr
  by_cases large : Z+2 ≤ (mid D Y).card+(high D Y).card
  · exact (trial m P.core sub ny P.mi P.pd P.ud P.rate ⟨x,v,e⟩
      (fun A s => P.few A (s.trans sub)) P.nz (P.stop x hx ny) ok large).elim
  exact ⟨low D Y,(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩
def mastGate (r Z : ℕ) : Gate := fun A E => Torch.price r Z A 400000 E
lemma first [Fintype V] (hHolds : ∀ b, Mast.Holds δ b) (M : Core N r X (a+1)) (pa : 0 < a)
    (p : Bay.Span δ) (rate : (r:ℝ)*δ=1) (nz : 1 ≤ Z)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (f : Few N X r H) :
    Pivot N X r Z H (a+1) δ (mastGate r Z) := by
  have pr : (0:ℝ) < r := pos_of_mul_pos_left (by linarith only [rate] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have ud := p.2
  refine ⟨M,nz,pd,by linarith,rate,mi,f,?_⟩
  obtain ⟨h,size,L,en⟩ := initial M rate
  intro x hx n A E valid cr
  obtain ⟨W,i,D,v,eq,bonus⟩ := cr
  rw [← fromGraph_row N hx] at n v bonus
  have count : (∑ _j ∈ Packet617.row (fromGraph N) X x,δ) = 1+(Z:ℝ)*δ := by
    rw [sum_const,nsmul_eq_mul,n,Nat.cast_add,add_mul,rate]
  refine Torch.launch hHolds h ((Initial.density M.pal (by have := M.hr; omega) rate).box X)
    (Sharp.Gap.one _) pa p rate en L size hx count rfl valid v ?_ ?_
  · rw [eq]
    unfold Wall.unit
    push_cast
    ring
  rw [show Wall.unit 400000=4 by norm_num [Wall.unit],sub_self,zero_mul,zero_add]
  have e : D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
      (surplus (fromGraph N) X (fun _ => δ) (Z*δ)) =
      D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
        (fun i => δ*excess N X r Z i) := by
    exact sum_congr rfl fun i hi => by rw [excess_eq rate (row_sub _ _ _ hi)]
  rw [e,mul_comm (Wall.unit E)]
  exact bonus
def holes (N : SimpleGraph V) (C : Finset V) (i : V) :=
  (Pool.holes (fromGraph N) C i).card
structure Orbit (N : SimpleGraph V) (X C Y F : Finset V) (r Z H : ℕ) : Prop where
  sub : Y ⊆ X
  cl : Full (fromGraph N) C
  size : C.card+1=r
  sides : Disjoint F C
  whole : F∪C=Y
  count : F.card=Z+1
  small : ∀ i ∈ F,H ≤ holes N C i
  large : ∀ i ∈ F,holes N C i < C.card
  pair : ∀ i ∈ F,∀ j ∈ F,i ≠ j → C.card ≤ holes N C i+holes N C j+1
  amount : 2*(r-1)*Z ≤ 2*(∑ i ∈ F,holes N C i)+Z*(Z+1)
theorem orbit (P : Pivot N X r Z H a δ pay)
    (cl : Cluster N X C r Z) (hx : x ∈ C) (ny : (block N X x).card=r+Z) :
    Orbit N X C (block N X x) (block N X x \ C) r Z H := by
  let Y := block N X x
  let F := Y\C
  have sx := cl.sub hx
  have s : Y ⊆ X := block_subset N sx
  have c : C ⊆ Y := by
    unfold Y
    rw [← fromGraph_row N sx]
    exact fun i hi => mem_filter.mpr ⟨cl.sub hi,cl.cl _ hx _ hi⟩
  have whole : F∪C=Y := sdiff_union_of_subset c
  have k := cl.size
  have f := card_sdiff_add_card_eq_card c
  change Y.card=r+Z at ny
  have z : F.card=Z+1 := by unfold F; omega
  have l : ∀ i ∈ F, i ∉ C := fun _ hi => (mem_sdiff.mp hi).2
  have dj : Disjoint F C := disjoint_left.mpr l
  have e : C.card=r-1 := by omega
  have p := P.core.pal
  have fin (i : V) : holes N C i=deg Nᶜ C i := Pool.card_holes _ _ _
  refine ⟨s,cl.cl,k,dj,whole,z,?_,?_,?_,?_⟩
  · intro i hi
    have t := P.few (insert i C) (insert_subset_iff.mpr ⟨s (mem_sdiff.mp hi).1,cl.sub⟩)
      ((card_insert_of_notMem (l _ hi)).trans k)
    rw [mass_insert _ (l _ hi),Launch.complement cl.cl] at t
    rw [fin]
    omega
  · intro i hi
    have a : (fromGraph N).link x i := by
      have j := (mem_sdiff.mp hi).1
      rw [← fromGraph_row N sx] at j
      exact (mem_filter.mp j).2
    apply card_lt_card
    refine ⟨filter_subset ..,?_⟩
    exact fun h => (mem_filter.mp (h hx)).2 ((fromGraph N).sym a)
  · intro i hi j hj ne
    have ni := l i hi
    have nj := l j hj
    have w : i ∉ insert j C := by simp [ni,ne]
    have o := p.small_mass (insert i (insert j C))
    rw [mass_insert _ w,mass_insert _ nj,Launch.complement cl.cl,card_insert_of_notMem w,
      card_insert_of_notMem nj,k] at o
    rw [fin,fin]
    have d : deg Nᶜ (insert j C) i ≤ deg Nᶜ C i+1 := by
      unfold deg; rw [filter_insert]; split
      · exact card_insert_le ..
      omega
    linarith only [o,d,e]
  have b := p.small_mass Y
  rw [ny,← whole,union_comm,mass_union _ dj.symm,Launch.complement cl.cl] at b
  have h := mass_upper Nᶜ F
  rw [z] at h
  change 2*(r-1)*Z ≤ 2*(∑ i ∈ F,holes N C i)+Z*(Z+1)
  simp only [fin]
  unfold cnt at b
  linarith only [b,h]
namespace Orbit
variable (c : Orbit N X C Y F r Z H)
include c
lemma sf : F ⊆ Y := by rw [← c.whole]; exact subset_union_left
lemma sc : C ⊆ Y := by rw [← c.whole]; exact subset_union_right
lemma add (w : V → ℝ) :
    ∑ i ∈ Y,w i = (∑ i ∈ F,w i)+(∑ i ∈ C,w i) := by
  rw [← c.whole,sum_union c.sides]
end Orbit
end Gem
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Sprig
open Arcs Quartz Gem Local617
variable {N : SimpleGraph V} {Z H : ℕ} {p c e B : ℝ} {i j : V} {pay : Gate}
structure Scatter (D : Arcs V W) (F C : Finset V) (c : ℝ) : Prop where
  front : ∀ e ∈ D.E,D.fst e ∈ F
  back : ∀ e ∈ D.E,D.snd e ∈ C
  top : ∀ j ∈ C,D.pay j ≤ c
lemma exchange (D : Arcs V W) (u v : ℝ) : (D.scale u).scale v=(D.scale v).scale u := by
  have e : (fun i => v*(u*D.wt i)) = (fun i => u*(v*D.wt i)) := funext fun _ => mul_left_comm ..
  simp only [scale,e]
lemma scaled_one (D : Arcs V W) : D.scale 1=D := by simp [scale]
lemma ready (pd : 0 < δ) (v : (D.scale δ).Valid G Y (fun _ => δ) δ) :
    D.Ready G Y := by
  refine ⟨?_,v.left,v.right,v.gap⟩
  exact fun i hi => pos_of_mul_pos_right (v.pos i hi) pd.le
lemma cap (pd : 0 < δ) (v : (D.scale δ).Valid G Y (fun _ => δ) δ) (hi : i ∈ Y) :
    D.pay i ≤ 1 := by
  have a := v.le i hi
  rw [scale_pay] at a
  exact le_of_mul_le_mul_left (by rwa [mul_one]) pd
namespace Scatter
variable (q : Scatter D F C c)
include q
lemma cut (n : D.Ready G Y) (s : ℝ) (us : s ≤ 1) :
    Scatter (D.scale s) F C c := by
  refine ⟨q.front,q.back,fun i hi => ?_⟩
  rw [scale_pay]
  exact (mul_le_of_le_one_left (n.pay_nn _) us).trans (q.top _ hi)
lemma front_sum (dj : Disjoint F C) :
    (∑ i ∈ F,D.pay i)=D.total := by
  have w (i) (hi : i ∈ F) : D.pay i=gather D.E D.fst D.wt i := by
    rw [pay,both,Pi.add_apply,Pool.avoid D.wt (f:=D.snd) (i:=i)
      (fun e he h => disjoint_left.mp dj hi (h ▸ q.back _ he)),add_zero]
  rw [sum_congr rfl w,gather_total q.front]
  rfl
lemma back_sum (dj : Disjoint F C) :
    (∑ i ∈ C,D.pay i)=D.total := by
  have w (i) (hi : i ∈ C) : D.pay i=gather D.E D.snd D.wt i := by
    rw [pay,both,Pi.add_apply,Pool.avoid D.wt (f:=D.fst) (i:=i)
      (fun e he h => disjoint_right.mp dj hi (h ▸ q.front _ he)),zero_add]
  rw [sum_congr rfl w,gather_total q.back]
  rfl
lemma rebate (n : D.Ready G Y) (cl : Full G C) (sc : C ⊆ Y) (dj : Disjoint F C) :
    D.total^2 ≤ D.returned G Y := by
  rw [returned,rect_load,gather_sum n.right,pow_two]
  conv_lhs => lhs; rw [Arcs.total]
  rw [sum_mul]
  refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (n.pos.nn _ he)
  have x : load G C D.pay (D.snd e)=D.total := by
    rw [← q.back_sum dj]
    exact sum_congr rfl fun i hi => by rw [G.on (cl _ (q.back _ he) _ hi),mul_one]
  exact x.ge.trans (sum_le_sum_of_subset_of_nonneg sc fun i _ _ =>
    mul_nonneg (n.pay_nn _) (G.nn _ _))
end Scatter
def missing (G : Web V) (F C : Finset V) (v : V → ℝ) :=
  ∑ i ∈ F,∑ j ∈ C,v i*v j*(1-G.hit i j)
lemma flip (G : Web V) (F C : Finset V) (v : V → ℝ) :
    missing G F C v=missing G C F v := by
  unfold missing
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.flip j i,mul_comm (v j)]
lemma missing_nn (nf : Nonneg F v) (nc : Nonneg C v) : 0 ≤ missing G F C v :=
  sum_nonneg fun _ hi => sum_nonneg fun _ hj =>
    mul_nonneg (mul_nonneg (nf _ hi) (nc _ hj)) (sub_nonneg.mpr (G.ub ..))
lemma two (A : Orbit N X C Y F r Z H) (n : Nonneg Y v) :
    2*missing G F C v ≤ gone G Y v := by
  have z : gone G Y v =
      missing G F F v+missing G F C v+(missing G C F v+missing G C C v) := by
    rw [gone_rows,← A.whole]
    simp only [missing,sum_union A.sides,sum_add_distrib]
  rw [z,flip G C F]
  linarith only [missing_nn (G:=G) (n.mono A.sf) (n.mono A.sf),
    missing_nn (G:=G) (n.mono A.sc) (n.mono A.sc)]
lemma owed (G : Web V) (n : D.Ready G Y) (dj' : (∑ i ∈ C,D.pay i)=D.total)
    (i : V) :
    ((Pool.holes G C i).card:ℝ) ≤ (∑ j ∈ C,(1-D.pay j)*(1-G.hit i j)) + D.total := by
  rw [← dj',← sum_add_distrib,← mul_one ((Pool.holes G C i).card:ℝ),
     ← nsmul_eq_mul,← sum_const,Pool.holes,sum_filter]
  exact sum_le_sum fun j _ => by
    by_cases a : G.link i j
    · simpa [a,G.on a] using n.pay_nn j
    simp only [if_pos a,G.off a]
    linarith
namespace Scatter
variable (q : Scatter D F C c)
include q
lemma saving (A : Orbit N X C Y F r Z H)
    (n : D.Ready (fromGraph N) Y) (cap : ∀ i ∈ Y,D.pay i ≤ 1)
    (w : V → ℝ) (nw : Nonneg Y w) (ph : 0 < H)
    (flux : (F.card:ℝ)-D.total ≤ 1-c)
    (pairwise : ∀ i ∈ F, ∀ j ∈ C, ¬(fromGraph N).link i j →
      (r:ℝ)-2*Z ≤ w i + w j + (Gem.holes N C i:ℝ))
    (fund : e ≤ ∑ j ∈ C,w j) :
    ((F.card:ℝ)-D.total)*((r:ℝ)-2*Z-D.total) +
      (1-c-((F.card:ℝ)-D.total))*e ≤
      missing (fromGraph N) F C (fun i => 1-D.pay i) + ∑ i ∈ Y,(1-D.pay i)*w i := by
  let R := (r:ℝ)-2*Z-D.total
  let m := ∑ j ∈ C,w j
  let v i := ∑ j ∈ C,(1-D.pay j)*(1-(fromGraph N).hit i j)
  let u i := 1-D.pay i
  have c₀ : ∑ i ∈ F,u i=(F.card:ℝ)-D.total := by
    simp only [u,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,q.front_sum A.sides]
  have t (i : V) (hi : i ∈ F) : R-m ≤ v i+w i := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Pool.holes (fromGraph N) C i).card from ph.trans_le (A.small _ hi))
    obtain ⟨u,k⟩ := mem_filter.mp hj
    have l : w j ≤ m := single_le_sum (nw.mono A.sc) u
    have a : (Gem.holes N C i:ℝ) ≤ v i+D.total := owed _ n (q.back_sum A.sides) _
    unfold R
    linarith only [l,a,pairwise i hi j u k]
  have x := sum_le_sum (s:=F) fun i hi =>
    mul_le_mul_of_nonneg_left (t i hi) (sub_nonneg.mpr (cap _ (A.sf hi)))
  change (∑ i ∈ F,u i*(R-m)) ≤ ∑ i ∈ F,u i*(v i+w i) at x
  rw [← sum_mul,c₀] at x
  simp only [mul_add,sum_add_distrib] at x
  have g : (∑ i ∈ F,u i*v i) = missing (fromGraph N) F C u := by
    simp only [missing,u,v,mul_sum,mul_assoc]
  rw [g] at x
  have y : (1-c)*m ≤ ∑ j ∈ C,u j*w j := by
    unfold m
    rw [mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (sub_le_sub_left (q.top _ hj) _) (nw j (A.sc hj))
  rw [A.add]
  change ((F.card:ℝ)-D.total)*R+(1-c-((F.card:ℝ)-D.total))*e ≤
    missing (fromGraph N) F C u + ((∑ i ∈ F,u i*w i)+(∑ i ∈ C,u i*w i))
  change e ≤ m at fund
  linarith only [x,y,mul_le_mul_of_nonneg_left fund (sub_nonneg.mpr flux)]
def credit (r Z : ℕ) (p c e : ℝ) :=
  p^2+2*(((Z:ℝ)+1-p)*((r:ℝ)-2*Z-p)+(1-c-((Z:ℝ)+1-p))*e)
theorem exact_prize [Fintype W] (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (ph : 0 < H) (v : (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ)
    (eq : D.total=p) (ok : (Z:ℝ)+1-p ≤ 1-c)
    (fund : e ≤ ∑ j ∈ C,excess N X r Z j) :
    Prize (fromGraph N) Y (excess N X r Z) δ p (credit r Z p c e) := by
  have n := ready P.pd v
  have w := (excess_nn P.mi).mono A.sub
  have ub (i) (hi : i ∈ Y) := cap P.pd v hi
  have f : (F.card:ℝ)-D.total ≤ 1-c := by rw [A.count,Nat.cast_add,Nat.cast_one,eq]; exact ok
  have s := q.saving A n ub _ w ph f (by
    intro i hi j hj ne
    have r₁ := Quartz.pair (Z:=Z) P.core (A.sc.trans A.sub) (A.sub (A.sf hi))
      (A.sub (A.sc hj)) (disjoint_left.mp A.sides hi) ne (A.cl _ hj)
    have d := A.size
    rify at d
    unfold Gem.holes
    linarith only [r₁,d]) fund
  have b := two (G:=fromGraph N) A (v:=fun i => 1-D.pay i) (fun i hi => sub_nonneg.mpr (ub i hi))
  have y := q.rebate n A.cl A.sc A.sides
  have z := scaled_total n w ub P.pd (le_refl (1:ℝ))
  dsimp only at z
  rw [scaled_one,one_pow] at z
  refine ⟨_,inferInstance,_,v,?_,le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)) z⟩
  · rw [scale_total,eq]
  rw [A.count,Nat.cast_add,Nat.cast_one] at s
  unfold credit windfall
  rw [← eq]
  linarith only [s,b,y]
theorem prize [Fintype W] (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (ph : 0 < H) (v : (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ)
    (pp : 0 < p) (enough : p ≤ D.total) (ok : (Z:ℝ)+1-p ≤ 1-c)
    (fund : e ≤ ∑ j ∈ C,excess N X r Z j) :
    Prize (fromGraph N) Y (excess N X r Z) δ p (credit r Z p c e) := by
  let s := p/D.total
  have t := pp.trans_le enough
  have u : s ≤ 1 := (div_le_one t).mpr enough
  apply (q.cut (ready P.pd v) s u).exact_prize P A ph _ _ ok fund
  · rw [exchange]
    exact v.scale_of P.ud (div_pos pp t) u
  rw [scale_total]
  exact div_mul_cancel₀ _ t.ne'
end Scatter
open Pool
def Bunch (G : Web V) (Y F C : Finset V) (δ c p : ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), Scatter D F C c ∧
    (D.scale δ).Valid G Y (fun _ => δ) δ ∧ p ≤ D.total
lemma Bunch.prize (b : Bunch (fromGraph N) Y F C δ c p)
    (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (ph : 0 < H) (pp : 0 < p) (ok : (Z:ℝ)+1-p ≤ 1-c)
    (fund : e ≤ ∑ j ∈ C,excess N X r Z j) :
    Prize (fromGraph N) Y (excess N X r Z) δ p (Scatter.credit r Z p c e) := by
  obtain ⟨_,_,D,q,v,l⟩ := b
  exact q.prize P A ph v pp l ok fund
lemma Bunch.fuse {I J : Finset V} {a b : ℝ}
    (x : Bunch G Y F C δ c a) (y : Bunch G Y I J δ c b)
    (sep : Disjoint (F∪C) (I∪J)) (lp : p ≤ a+b) :
    Bunch G Y (F∪I) (C∪J) δ c p := by
  obtain ⟨W,_,D,d,vD,d₀⟩ := x
  obtain ⟨U,_,E,u,vE,e₀⟩ := y
  have wd : Within D (F∪C) := fun e he =>
    ⟨mem_union_left _ (d.front _ he),mem_union_right _ (d.back _ he)⟩
  have we : Within E (I∪J) := fun e he =>
    ⟨mem_union_left _ (u.front _ he),mem_union_right _ (u.back _ he)⟩
  have g : join (D.scale δ) (E.scale δ)=(join D E).scale δ := by
    have z : Sum.elim (fun e => δ*D.wt e) (fun e => δ*E.wt e) =
        fun e => δ*Sum.elim D.wt E.wt e := by ext e; cases e <;> rfl
    simp only [scale,join,z]
  refine ⟨_,inferInstance,join D E,⟨?_,?_,?_⟩,?_,?_⟩
  · rintro (i|i) hi
    · exact mem_union_left _ (d.front i (inl_mem_disjSum.mp hi))
    exact mem_union_right _ (u.front i (inr_mem_disjSum.mp hi))
  · rintro (i|i) hi
    · exact mem_union_left _ (d.back i (inl_mem_disjSum.mp hi))
    exact mem_union_right _ (u.back i (inr_mem_disjSum.mp hi))
  · intro j hj
    rw [Arcs.pay,join_load,Pi.add_apply]
    rcases mem_union.mp hj with h|h
    · rw [we.outside _ (disjoint_left.mp sep (mem_union_right _ h)),add_zero]
      exact d.top j h
    rw [wd.outside _ (disjoint_right.mp sep (mem_union_right _ h)),zero_add]
    exact u.top j h
  · rw [← g]
    exact join_valid vD vE wd we sep
  rw [join_total]
  exact lp.trans (add_le_add d₀ e₀)
def star (h B f : ℝ) := h*f/(h+(1-h/B)*f)
lemma fixed [Fintype V] (m : Batch G Y F C δ B) {f : ℝ} (pf : 0 < f)
    (lo : ∀ i ∈ F,f ≤ ((Pool.holes G C i).card:ℝ))
    (good : (F.card:ℝ) ≤ c*f) :
    Bunch G Y F C δ c (star F.card B f) := by
  let D := outer G F C 1 B
  have h : D.scale δ = outer G F C δ B := by
    simp only [D,outer,scale,mul_one_div]
  refine ⟨_,inferInstance,D,⟨fun _ he => (edges_mem he).1,fun _ he => (edges_mem he).2.1,?_⟩,
    h.symm ▸ m.valid,?_⟩
  · intro j hj
    rw [Arcs.pay,both,Pi.add_apply]
    simp only [D,outer,Pool.left,Pool.right,if_pos hj,if_neg (disjoint_right.mp m.dis hj),zero_add]
    have u : ∑ _i ∈ F,(1:ℝ)/f ≤ c := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      exact (div_le_iff₀ pf).mpr good
    refine le_trans (sum_le_sum fun i hi => ?_) u
    unfold Pool.val
    split
    · positivity
    exact div_le_div_of_nonneg_left zero_le_one pf ((lo i hi).trans (m.cost i))
  have l := m.mass f lo pf.le
  rw [← h,scale_total] at l
  exact le_of_mul_le_mul_left l m.pd
lemma portion (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    {S T : Finset V} (s : S ⊆ F) (t : T ⊆ C) (l : 0 < S.card)
    (u : S.card ≤ C.card) :
    Batch (fromGraph N) Y S T δ C.card := by
  have d := A.size
  rify at d
  refine ⟨fun i hi j hj => A.cl i (t hi) j (t hj),s.trans A.sf,t.trans A.sc,
    A.sides.mono s t,P.pd,?_,by exact_mod_cast l,by exact_mod_cast u,by exact_mod_cast card_le_card t⟩
  linarith only [P.rate,congrArg (·*δ) d]
theorem split [Fintype V] (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (hi : i ∈ F) {d l : ℕ} (di : Gem.holes N C i=d) (pd : 0 < d)
    (pl : 0 < l) (z : Z ≤ C.card)
    (others : ∀ j ∈ F,j ≠ i → l+d ≤ Gem.holes N C j)
    (pc : 1 ≤ c*d) (uc : (Z:ℝ) ≤ c*l)
    (pr : p ≤ star 1 C.card d + star Z C.card l) :
    Bunch (fromGraph N) Y F C δ c p := by
  let S := Pool.holes (fromGraph N) C i
  let T := C\S
  let I := F.erase i
  have d₀ : S.card=d := di
  have sc : S ⊆ C := filter_subset _ _
  have sne : 0 < S.card := by omega
  have n : I.card=Z := by
    have x := card_erase_add_one hi
    rw [A.count] at x
    exact Nat.succ.inj x
  have nz := P.nz
  have u := portion P A (singleton_subset_iff.mpr hi) sc (by simp) (by rw [card_singleton]; omega)
  have v := portion P A (S:=I) (T:=T) (erase_subset _ _) sdiff_subset (by omega) (by omega)
  have b := fixed u (Nat.cast_pos.mpr pd) (c:=c) (by
    intro t ht
    rw [mem_singleton] at ht
    have l : Pool.holes (fromGraph N) S i = S :=
      filter_eq_self.mpr fun _ h => (mem_filter.mp h).2
    rw [ht,l,d₀]) (by simpa using pc)
  have f (j) (hj : j ∈ I) : l ≤ (Pool.holes (fromGraph N) T j).card := by
    have g := others j (mem_erase.mp hj).2 (mem_erase.mp hj).1
    have s : Pool.holes (fromGraph N) C j ⊆ Pool.holes (fromGraph N) T j ∪ S := by
      intro x hx
      obtain ⟨k,no⟩ := mem_filter.mp hx
      by_cases h : x ∈ S
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨k,h⟩,no⟩)
    have w := (card_le_card s).trans (card_union_le _ _)
    unfold Gem.holes at g
    omega
  have a := fixed v (Nat.cast_pos.mpr pl) (c:=c)
    (fun _ h => Nat.cast_le.mpr (f _ h)) (by rw [n]; exact uc)
  have sep : Disjoint ({i}∪S) (I∪T) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    refine ⟨⟨?_,A.sides.mono (singleton_subset_iff.mpr hi) sdiff_subset⟩,
      A.sides.symm.mono sc (erase_subset _ _),?_⟩
    · exact disjoint_singleton_left.mpr (notMem_erase _ _)
    exact disjoint_sdiff_self_right
  rw [n] at a
  rw [card_singleton,Nat.cast_one] at b
  have w := b.fuse a sep pr
  rw [show {i} ∪ I = F by simp [I,hi],show S∪T=C by exact union_sdiff_of_subset sc] at w
  exact w
end Sprig
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Flower
open Pool Arcs
variable {B c L p : ℝ} {N : SimpleGraph V} {i j : V} {u : V → ℝ}
lemma avg (a : Positive F u) (b : (∑ i ∈ F,u i) ≤ 1) (v : V → ℝ) :
    (∑ i ∈ F,v i)^2 ≤ ∑ i ∈ F,(v i)^2/u i := by
  let s := ∑ i ∈ F,v i
  have h : 2*s*(∑ i ∈ F,v i) - s^2*(∑ i ∈ F,u i) ≤ ∑ i ∈ F,(v i)^2/u i := by
    rw [mul_sum (a:=2*s),mul_sum (a:=s^2),← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [le_div_iff₀ (a i hi)]
    linarith only [sq_nonneg (v i-s*u i)]
  change s^2 ≤ _
  change 2*s*s-s^2*(∑ i ∈ F,u i) ≤ _ at h
  linarith only [h,mul_le_mul_of_nonneg_left b (sq_nonneg s)]
lemma compare (a : Positive F u) (b : (∑ i ∈ F,u i) ≤ 1)
    (C : Finset V) (v : V → V → ℝ) :
    let B := (C.card:ℝ)
    B*(∑ j ∈ C,(∑ i ∈ F,v i j)^2) ≤
      (∑ i ∈ F, (B*(∑ j ∈ C,(v i j)^2)-(∑ j ∈ C,v i j)^2)/u i)
        +(∑ i ∈ F,∑ j ∈ C,v i j)^2 := by
  intro B
  have g : (∑ j ∈ C,∑ k ∈ C,((∑ i ∈ F,v i j)-(∑ i ∈ F,v i k))^2) ≤
      ∑ i ∈ F,(∑ j ∈ C,∑ k ∈ C,(v i j-v i k)^2)/u i := by
    simp only [sum_div,← sum_sub_distrib]
    rw [sum_comm (s:=F) (t:=C)]
    refine sum_le_sum fun j hj => ?_
    rw [sum_comm (s:=F) (t:=C)]
    exact sum_le_sum fun k hk => avg a b (fun i => v i j-v i k)
  rw [pair_diff,sum_comm (s:=C) (t:=F)] at g
  have h : (∑ i ∈ F,(∑ j ∈ C,∑ k ∈ C,(v i j-v i k)^2)/u i) =
      2*(∑ i ∈ F,(B*(∑ j ∈ C,(v i j)^2)-(∑ j ∈ C,v i j)^2)/u i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [pair_diff]; unfold B; ring
  rw [h] at g
  dsimp only [B] at *
  linarith only [g]
open Sprig
def fee (B f y : ℝ) := y/(1+(y-1/B)*f)
def batch (G : Web V) (F C : Finset V) (u : V → ℝ) : Arcs V (V × V) :=
  ⟨edges G F C,Prod.fst,Prod.snd,fun e => fee C.card (Pool.holes G C e.1).card (u e.1)⟩
lemma tall {f y : ℝ} (pb : 0 < B) (nf : 0 ≤ f) (ub : f ≤ B) (l : 1/B ≤ y) :
    f*fee B f y ≤ 1 := by
  have w := sub_nonneg.mpr l
  rw [fee,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have q : 1/B*f ≤ 1 := by rw [one_div,inv_mul_le_iff₀ pb]; simpa
  linarith only [q]
lemma row_bill {S : Finset V} {y : ℝ} (pb : 0 < B) (pd : 0 < δ)
    (rate : 1-δ=δ*B) (l : 1/B ≤ y)
    (t : V → ℝ) :
    B*(∑ j ∈ S,t j)^2 + (B*(∑ j ∈ S,(t j)^2)-(∑ j ∈ S,t j)^2)/y ≤
      (1-δ)*(∑ j ∈ S,(t j)^2/(δ*fee B S.card y)) := by
  have py := (one_div_pos.mpr pb).trans_le l
  have nn := sub_nonneg.mpr l
  have a : 0 < 1+(y-1/B)*(S.card:ℝ) := by positivity
  have b : 0 ≤ B-1/y := sub_nonneg.mpr ((div_le_iff₀ py).mpr
    (by linarith only [(div_le_iff₀ pb).mp l]))
  have k := mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s:=S) (f:=t)) b
  have h : (1-δ)*(∑ j ∈ S,(t j)^2/(δ*fee B S.card y)) =
      (B/y+(B-1/y)*S.card)*(∑ j ∈ S,(t j)^2) := by
    rw [← sum_div,rate,fee]
    field_simp
  rw [h]
  simp only [div_eq_mul_inv] at *
  linarith only [k]
structure Weights (G : Web V) (Y F C : Finset V) (δ : ℝ) (u : V → ℝ) : Prop where
  group : Batch G Y F C δ C.card
  price : ∀ i ∈ F,1/(C.card:ℝ) ≤ u i
  paid : ∑ i ∈ F,u i ≤ 1
namespace Weights
variable (m : Weights G Y F C δ u)
include m
lemma pos : Positive F u :=
  fun _ hi => (one_div_pos.mpr m.group.pos).trans_le (m.price _ hi)
lemma pay_high (hi : i ∈ F) :
    (batch G F C u).pay i = (Pool.holes G C i).card * fee C.card (Pool.holes G C i).card (u i) := by
  rw [Arcs.pay,both,Pi.add_apply]
  simp only [batch,Pool.left,Pool.right,if_pos hi,
    if_neg (disjoint_left.mp m.group.dis hi),sum_const,nsmul_eq_mul,add_zero]
lemma le_high (hi : i ∈ F) : (batch G F C u).pay i ≤ 1 := by
  rw [m.pay_high hi]
  exact tall m.group.pos (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (m.price _ hi)
lemma le_low (ni : i ∉ F) : (batch G F C u).pay i ≤ 1 := by
  rw [Arcs.pay,both,Pi.add_apply]
  simp only [batch,Pool.left,Pool.right,if_neg ni,zero_add]
  split
  · apply le_trans _ m.paid
    refine sum_le_sum fun j hj => ?_
    unfold Pool.val
    split
    · exact m.pos.nn j hj
    have w := sub_nonneg.mpr (m.price j hj)
    exact div_le_self (m.pos.nn j hj) (le_add_of_nonneg_right (by dsimp; positivity))
  exact zero_le_one
lemma valid : ((batch G F C u).scale δ).Valid G Y (fun _ => δ) δ := by
  refine ⟨⟨?_,m.group.ready.left,m.group.ready.right,m.group.ready.gap⟩,?_,?_⟩
  · intro e he
    have h : e.1 ∈ F := (edges_mem he).1
    have w := sub_nonneg.mpr (m.price e.1 h)
    exact mul_pos m.group.pd (div_pos (m.pos _ h) (by positivity))
  · intro i _
    rw [scale_pay]
    apply mul_le_of_le_one_right m.group.pd.le
    by_cases hi : i ∈ F
    · exact m.le_high hi
    exact m.le_low hi
  intro v nv
  rw [normCost,← sum_div,m.group.rate,show ∀ x, δ*C.card*(x/δ)=C.card*x by
    intro x; have := m.group.pd; field_simp]
  change (C.card:ℝ)*(∑ i ∈ Y, ((outer G F C δ C.card).both v i)^2) ≤ _
  rw [m.group.norm]
  have f : (C.card:ℝ)*(∑ i ∈ F,(∑ j ∈ C,Pool.val G v i j)^2) +
      (∑ i ∈ F,(C.card*(∑ j ∈ C,(Pool.val G v i j)^2)-(∑ j ∈ C,Pool.val G v i j)^2)/u i) ≤
      (1-δ)*normCost ((batch G F C u).scale δ).E ((batch G F C u).scale δ).wt v := by
    simp only [normCost,scale,batch]
    rw [edges_sum,mul_sum,← sum_add_distrib,mul_sum (a:=1-δ)]
    refine sum_le_sum fun i hi => ?_
    rw [val_sum,val_sq]
    exact row_bill m.group.pos m.group.pd m.group.rate (m.price _ hi) _
  rw [m.group.rate] at f
  change _ ≤ _+sq G Y (gather (edges G F C) Prod.snd v)
  have a := compare m.pos m.paid C (Pool.val G v)
  dsimp only at a
  linarith only [a,m.group.form v nv,f]
lemma scatter (pl : 0 < L) (l : ∀ i ∈ F, L ≤ ((Pool.holes G C i).card:ℝ))
    (uc : (F.card:ℝ) ≤ c*L) : Scatter (batch G F C u) F C c := by
  refine ⟨fun _ h => (edges_mem h).1,fun _ h => (edges_mem h).2.1,?_⟩
  intro j hj
  rw [Arcs.pay,both,Pi.add_apply]
  simp only [batch,Pool.left,Pool.right,if_pos hj,if_neg (disjoint_right.mp m.group.dis hj),zero_add]
  have a : (∑ _i ∈ F, (1:ℝ)/L) ≤ c := by
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact (div_le_iff₀ pl).mpr uc
  refine (sum_le_sum fun i hi => ?_).trans a
  unfold Pool.val
  split
  · positivity
  have k := m.le_high hi
  rw [m.pay_high hi] at k
  have d := sub_nonneg.mpr (m.price i hi)
  rw [le_div_iff₀' pl]
  exact (mul_le_mul_of_nonneg_right (l i hi) (div_nonneg (m.pos.nn _ hi)
    (by positivity))).trans k
lemma bunch [Fintype V] (pl : 0 < L) (l : ∀ i ∈ F, L ≤ ((Pool.holes G C i).card:ℝ))
    (uc : (F.card:ℝ) ≤ c*L)
    (v : V → ℝ) (t : p ≤ ∑ i ∈ F,v i)
    (g : ∀ i ∈ F,v i ≤ (Pool.holes G C i).card *
       fee C.card (Pool.holes G C i).card (u i)) : Bunch G Y F C δ c p := by
  have s := m.scatter pl l uc
  refine ⟨_,inferInstance,_,s,m.valid,?_⟩
  rw [← s.front_sum m.group.dis]
  exact t.trans (sum_le_sum fun i hi => (g i hi).trans_eq (m.pay_high hi).symm)
end Weights
open Gem Wall
variable {L f A b h Z M H d U T y m n : ℕ}
def coverLine (b h M A m n f : ℕ) : Bool :=
  let x := 100000*h
  let y := 100000 + m*M-m*(h*f)
  let z := b*x+(b*y-x)*f
  decide (m*(h*f) ≤ 100000+m*M ∧ x ≤ b*y ∧
    (A+n*(h*f))*z ≤ x*b*f*y+n*M*z)
def lineFee (h M m f : ℕ) : ℝ :=
  (100000+(m:ℝ)*(M-(h:ℝ)*f))/(100000*h)
def lineRate (h M A n f : ℕ) : ℝ :=
  ((A:ℝ)+n*((h:ℝ)*f-M))/(100000*h)
lemma covered (pb : 0 < (b:ℝ)) (ph : 0 < (h:ℝ)) (ok : coverLine b h M A m n f) :
    1/(b:ℝ) ≤ lineFee h M m f ∧
    lineRate h M A n f ≤ (f:ℝ)*fee b f (lineFee h M m f) := by
  unfold coverLine at ok
  obtain ⟨l,k,a⟩ := of_decide_eq_true ok
  rify [l,k] at a
  rify [l] at k
  have u : 1/(b:ℝ) ≤ lineFee h M m f := by
    rw [lineFee,div_le_div_iff₀ pb (by positivity)]
    linarith only [k]
  refine ⟨u,?_⟩
  have t := mul_nonneg (sub_nonneg.mpr u) (Nat.cast_nonneg (α:=ℝ) f)
  rw [fee,← mul_div_assoc,le_div_iff₀ (by linarith only [t])]
  unfold lineRate lineFee
  field_simp
  linarith only [a]
def table (b h L M A m n : ℕ) : Bool :=
  decide (0 < L ∧ 4*h ≤ 3*L) && (List.range b).all
    (fun f => decide (f < L) || coverLine b h M A m n f)
lemma ticket [Fintype V] (group : Batch G Y F C δ C.card)
    (size : F.card=h) (cc : C.card=b)
    (lo : ∀ i ∈ F,L ≤ (Pool.holes G C i).card)
    (up : ∀ i ∈ F,(Pool.holes G C i).card < b)
    (quota : M ≤ ∑ i ∈ F,(Pool.holes G C i).card)
    (ok : table b h L M A m n) :
    Bunch G Y F C δ 0.75 (unit A) := by
  rw [table,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  let w i := (Pool.holes G C i).card
  let y i := lineFee h M m (w i)
  let r i := lineRate h M A n (w i)
  have pb : 0 < (C.card:ℝ) := group.pos
  have ph : 0 < (h:ℝ) := by rw [← size]; exact group.nz
  have e (i) (hi : i ∈ F) :
      1/(C.card:ℝ) ≤ y i ∧ r i ≤ (w i:ℝ)*fee C.card (w i) (y i) := by
    have g := ok.2 _ (List.mem_range.mpr (up i hi))
    rw [Bool.or_eq_true,decide_eq_true_eq] at g
    exact covered pb ph (by rw [cc]; exact g.resolve_left (lo i hi).not_gt)
  have k : (M:ℝ) ≤ ∑ i ∈ F,(w i:ℝ) := by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr quota
  have gate : Weights G Y F C δ y := by
    refine ⟨group,fun i hi => (e i hi).1,?_⟩
    simp only [y,lineFee,← sum_div,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,size]
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ (m:ℝ)*h by positivity)]
  apply gate.bunch (Nat.cast_pos.mpr ok.1.1)
    (fun i hi => Nat.cast_le.mpr (lo _ hi)) _ r _ (fun i hi => (e i hi).2)
  · rw [size]
    have u := ok.1.2
    rify at u
    linarith only [u]
  simp only [r,lineRate,← sum_div,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,size]
  rw [le_div_iff₀ (by positivity),unit]
  linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ (n:ℝ)*h by positivity)]
end Flower
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Orchid
open Gem Local617 Quartz Sprig Wall
variable {N : SimpleGraph V} {Z H L M A m n d l B T : ℕ} {pay : Gate}
def doubled (b Z T d : ℕ) : Bool :=
  let l := b-(2*d+1)
  let a := b+(b-1)*d
  let c := Z*b+(b-Z)*l
  decide (4 ≤ 3*d ∧ 4*Z ≤ 3*l ∧
    T*a*c ≤ 100000*(b*d*c+Z*b*l*a))
lemma one_star (p : 0 < Z) (u : Z ≤ B) :
    star Z B l=(Z:ℝ)*B*l/((Z:ℝ)*B+(B-Z:ℝ)*l) := by
  have pb : 0 < (B:ℝ) := by exact_mod_cast lt_of_lt_of_le p u
  unfold Sprig.star
  rw [show (Z:ℝ)+(1-(Z:ℝ)/B)*l=((Z:ℝ)*B+(B-Z:ℝ)*l)/B by field_simp,
    div_div_eq_mul_div]
  ring
lemma doubleStar (p : 0 < Z) (u : Z ≤ B) (f : doubled B Z T d)
    (e : l=B-(2*d+1)) : 0 < d ∧ 0 < l ∧ 1 ≤ (0.75:ℝ)*d ∧ (Z:ℝ) ≤ 0.75*l ∧
      unit T ≤ star 1 B d+star Z B l := by
  unfold doubled at f
  obtain ⟨i,j,g⟩ := of_decide_eq_true f
  rw [← e] at j g
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rify at i; linarith
  · rify at j; linarith
  have w : 1 ≤ B := by omega
  rify [u,w] at g
  have z : 0 < (Z:ℝ) := by exact_mod_cast p
  have k : (Z:ℝ) ≤ B := by exact_mod_cast u
  have m : (1:ℝ) ≤ B := by exact_mod_cast w
  have pb : 0 < (B:ℝ) := z.trans_le k
  have b := sub_nonneg.mpr k
  have h := sub_nonneg.mpr m
  have eq := one_star (Z:=1) (l:=d) (by decide) w
  norm_num at eq
  rw [one_star p u,eq,div_add_div,unit,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [g]
  all_goals positivity
def scheme (r Z H L T m n : ℕ) : Bool :=
  (List.range L).all (fun d => decide (d < H) || doubled (r-1) Z T d) &&
  Flower.table (r-1) (Z+1) L (need r Z 0 (Z+1)) T m n
theorem apply_scheme [Fintype V] (P : Pivot N X r Z H a δ pay)
    (O : Orbit N X C Y F r Z H) (sz : Z+2 ≤ r)
    (ok : scheme r Z H L T m n) :
    Bunch (fromGraph N) Y F C δ 0.75 (unit T) := by
  have b := O.size
  have nz := P.nz
  have u : C.card=r-1 := by omega
  rw [scheme,Bool.and_eq_true,List.all_eq_true] at ok
  by_cases lo : ∀ i ∈ F,L ≤ Gem.holes N C i
  · have k := O.count
    have g := portion P O (Subset.rfl) (Subset.rfl) (by omega) (by omega)
    refine Flower.ticket g k u lo (fun i hi => u ▸ O.large i hi) ?_ ok.2
    unfold need
    change _ ≤ ∑ i ∈ F,Gem.holes N C i
    have t : 2*(r-1)*Z+(0+(Z+1))+1 ≤
        2*(∑ i ∈ F,Gem.holes N C i)+1+(0+(Z+1))^2 := by
      linarith only [O.amount]
    omega
  push Not at lo
  obtain ⟨i,hi,sm⟩ := lo
  have s := ok.1 _ (List.mem_range.mpr sm)
  rw [Bool.or_eq_true,decide_eq_true_eq,← u] at s
  obtain ⟨pd,pl,v,w,q⟩ := doubleStar nz (by omega) (s.resolve_left (O.small _ hi).not_gt) rfl
  apply Sprig.split P O hi rfl pd pl (by omega) _ v w q
  intro j hj ne
  have x := O.pair _ hj _ hi ne
  omega
lemma enough (u : 3*Z+1 ≤ r) (t : A ≤ 100000) (pn : 0 < 100000*Z+A) :
    unit (strictBonus r Z 0 (Z+1) A A) ≤
      Scatter.credit r Z (unit (100000*Z+A)) 0.75 0 := by
  apply (Gem.strict pn).trans
  rify at u t
  unfold floorBonus Scatter.credit
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_div,sub_zero,
    zero_mul,add_zero,mul_one,mul_zero]
  rw [max_eq_right (show (0:ℝ) ≤ Z+1-unit (100000*Z+A) by
    unfold unit;push_cast;linarith),max_eq_right (by unfold unit; push_cast;linarith)]
  exact le_of_eq (by ring)
def solve (r Z H L A m n : ℕ) (pay : Gate) : Bool :=
  decide (0 < H ∧ 3*Z+1 ≤ r ∧ 75000 ≤ A ∧ A ≤ 100000) &&
    scheme r Z H L (100000*Z+A) m n && pay A (strictBonus r Z 0 (Z+1) A A)
lemma closed [Fintype V] (P : Pivot N X r Z H a δ pay)
    (O : Orbit N X C Y F r Z H)
    (st : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    (ok : solve r Z H L A m n pay) : False := by
  rw [solve,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ph,sz,u,t⟩,s⟩,g⟩ := ok
  have z := P.nz
  have pn : 0 < 100000*Z+A := by omega
  have po : 0 < unit (100000*Z+A) := div_pos (Nat.cast_pos.mpr pn) (by norm_num)
  have y : (Z:ℝ)+1-unit (100000*Z+A) ≤ 1-0.75 := by
    unfold unit;push_cast;rify at u;linarith
  have e : 0 ≤ ∑ j ∈ C,excess N X r Z j :=
    sum_nonneg fun i hi => excess_nn P.mi _ (O.sub (O.sc hi))
  exact st _ _ g (((apply_scheme P O (by omega) s).prize P O ph po y e).weaken (enough sz t pn))
def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H L A m n : ℕ, (H ≤ 3 ∨ Bloom.test r Z H) ∧ Trial r Z H pay ∧ solve r Z H L A m n pay
theorem run [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z)
    (set : ∀ H, Few N X r H → Pivot N X r Z H a δ pay)
    (ok : Plan r Z pay) : False := by
  obtain ⟨H,L,A,m,n,f,v,c⟩ := ok
  have w : Few N X r H := by
    rcases f with k|k
    · intro Y s t
      have e := M.three17 hr Y s t
      omega
    exact Bloom.tested M nz za pa mi k
  have P := set H w
  obtain ⟨C,h⟩ := cluster P v hx ny
  obtain ⟨i,hi,j⟩ := h.witness
  exact closed P (orbit P h hi j) (P.stop _ (h.sub hi) j) c
lemma plan46 (p : 1 ≤ Z) (q : Z*(Z+3) < 46) : Plan 46 Z (mastGate 46 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,2160,460,Or.inl ?_,Almond.test46z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,2063,400,Or.inr ?_,Almond.test46z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1938,321,Or.inr ?_,Almond.test46z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1777,232,Or.inr ?_,Almond.test46z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1479,222,Or.inr ?_,Almond.test46z5,?_⟩ <;> decide +kernel
lemma plan47 (p : 1 ≤ Z) (q : Z*(Z+3) < 47) : Plan 47 Z (mastGate 47 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,2121,446,Or.inl ?_,Almond.test47z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,2030,387,Or.inr ?_,Almond.test47z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1902,315,Or.inr ?_,Almond.test47z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1747,228,Or.inr ?_,Almond.test47z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1541,197,Or.inr ?_,Almond.test47z5,?_⟩ <;> decide +kernel
lemma plan48 (p : 1 ≤ Z) (q : Z*(Z+3) < 48) : Plan 48 Z (mastGate 48 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,2081,434,Or.inl ?_,Almond.test48z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1991,378,Or.inr ?_,Almond.test48z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1867,308,Or.inr ?_,Almond.test48z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1718,224,Or.inr ?_,Almond.test48z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1557,183,Or.inr ?_,Almond.test48z5,?_⟩ <;> decide +kernel
lemma plan49 (p : 1 ≤ Z) (q : Z*(Z+3) < 49) : Plan 49 Z (mastGate 49 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,2039,424,Or.inl ?_,Almond.test49z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1953,369,Or.inr ?_,Almond.test49z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1833,302,Or.inr ?_,Almond.test49z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1690,220,Or.inr ?_,Almond.test49z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1535,180,Or.inr ?_,Almond.test49z5,?_⟩ <;> decide +kernel
lemma plan50 (p : 1 ≤ Z) (q : Z*(Z+3) < 50) : Plan 50 Z (mastGate 50 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1998,415,Or.inl ?_,Almond.test50z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1915,362,Or.inr ?_,Almond.test50z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1800,296,Or.inr ?_,Almond.test50z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1662,217,Or.inr ?_,Almond.test50z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1513,177,Or.inr ?_,Almond.test50z5,?_⟩ <;> decide +kernel
lemma plan51 (p : 1 ≤ Z) (q : Z*(Z+3) < 51) : Plan 51 Z (mastGate 51 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1959,407,Or.inl ?_,Almond.test51z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1880,355,Or.inr ?_,Almond.test51z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1769,291,Or.inr ?_,Almond.test51z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1636,213,Or.inr ?_,Almond.test51z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1491,175,Or.inr ?_,Almond.test51z5,?_⟩ <;> decide +kernel
lemma plan52 (p : 1 ≤ Z) (q : Z*(Z+3) < 52) : Plan 52 Z (mastGate 52 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1921,398,Or.inl ?_,Almond.test52z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1845,348,Or.inr ?_,Almond.test52z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1738,286,Or.inr ?_,Almond.test52z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1610,210,Or.inr ?_,Almond.test52z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1470,173,Or.inr ?_,Almond.test52z5,?_⟩ <;> decide +kernel
lemma plan53 (p : 1 ≤ Z) (q : Z*(Z+3) < 53) : Plan 53 Z (mastGate 53 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1885,391,Or.inl ?_,Almond.test53z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1812,342,Or.inr ?_,Almond.test53z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1709,280,Or.inr ?_,Almond.test53z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1585,206,Or.inr ?_,Almond.test53z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1450,170,Or.inr ?_,Almond.test53z5,?_⟩ <;> decide +kernel
lemma plan54 (p : 1 ≤ Z) (q : Z*(Z+3) < 54) : Plan 54 Z (mastGate 54 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1850,383,Or.inl ?_,Almond.test54z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1779,336,Or.inr ?_,Almond.test54z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1680,276,Or.inr ?_,Almond.test54z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1561,202,Or.inr ?_,Almond.test54z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1430,168,Or.inr ?_,Almond.test54z5,?_⟩ <;> decide +kernel
lemma plan55 (p : 1 ≤ Z) (q : Z*(Z+3) < 55) : Plan 55 Z (mastGate 55 Z) := by
  have u : Z ≤ 6 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1816,376,Or.inl ?_,Almond.test55z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1748,329,Or.inr ?_,Almond.test55z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1653,271,Or.inr ?_,Almond.test55z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1537,200,Or.inr ?_,Almond.test55z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1410,166,Or.inr ?_,Almond.test55z5,?_⟩ <;> decide +kernel
  · refine ⟨33,33,75760,1279,100,Or.inr ?_,Almond.test55z6,?_⟩ <;> decide +kernel
lemma checked (hr : 46 ≤ r) (ur : r < 56) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (mastGate r Z) := by
  interval_cases r
  · exact plan46 p q
  · exact plan47 p q
  · exact plan48 p q
  · exact plan49 p q
  · exact plan50 p q
  · exact plan51 p q
  · exact plan52 p q
  · exact plan53 p q
  · exact plan54 p q
  · exact plan55 p q
theorem impossible [Fintype V] {K : SimpleGraph V} (hHolds : ∀ δ, 0.01428 ≤ δ → 46*δ ≤ 1 → ∀ b, Mast.Holds δ b)
    (M : Local617.Core K r X (a+1)) (hr : 46 ≤ r) (ur : r < 56) : False := by
  have lo := M.lo
  have rp : (46:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.01428 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤56 by exact_mod_cast ur.le])
  have ud : 46*δ ≤ 1 := by unfold δ; field_simp; linarith
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  exact run M (by omega) loz za pa mi hx s
    (fun _ f => Gem.first (hHolds δ ld ud) M (by omega) ⟨ld,ud⟩ rate loz mi f) (checked hr ur loz gap)
theorem fortySix (hHolds : ∀ δ, 0.01428 ≤ δ → 46*δ ≤ 1 → ∀ b, Mast.Holds δ b) (r : ℕ) (hr : 46 ≤ r) (ur : r < 56) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible hHolds M hr ur
end Orchid
end
end Packet617
end Bounty


theorem OMA.solution : OMA.R_Erdos617_erdos_617_R5_H3_R1_H3_R1.H4 := by
  intro hHolds r hr ur V _ _ hV coloring
  refine Bounty.Packet617.Orchid.fortySix (fun δ ld ud b U _ G Y v t hsys hbx hgap pb hsf => ?_) r hr ur hV coloring
  classical
  have hsq : ∀ f : U → ℝ, Bounty.Packet617.sq G Y f = ∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if G.link i j then 1 else 0 := by
    intro f
    simp only [Bounty.Packet617.sq, Bounty.Packet617.rect, Bounty.Packet617.Web.hit]
  have hA : (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - 2 * (∑ i ∈ Y, v i) + (b : ℝ) +
      1.625 * (∑ i ∈ Y, v i * (t i - 1)) ≤ 1 := by
    simpa only [Bounty.Packet617.Coast.Safe, Bounty.Packet617.energy, Bounty.Packet617.lengthCost, hsq] using hsf
  have res := hHolds δ ld ud b pb G.link Y v t G.diag (fun _ _ h => G.sym h) hsys.pos hsys.len hsys.cap
    (fun f hf => by simpa only [hsq, Bounty.Packet617.normCost] using hsys.pal f hf)
    (fun f hf hle => by simpa only [hsq] using hbx f hf hle)
    hgap hA
  have hEq : Bounty.Packet617.energy G Y v b + ((∑ i ∈ Y, v i) - (b : ℝ)) =
      (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) := by
    simp only [Bounty.Packet617.energy, hsq]; ring
  refine ⟨res.1, ?_⟩
  simpa only [Bounty.Packet617.Mast.Target, Bounty.Packet617.Mast.Limit, Bounty.Packet617.Mast.phi,
    Bounty.Packet617.Mast.quad, Bounty.Packet617.Mast.tilt, Bounty.Packet617.lengthCost, hEq] using res.2
