import OMAReductions.R_Erdos617_erdos_617_R5_H3_R1_H4_R1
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
end Arena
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
end Orchid
end
end Packet617
end Bounty
namespace Bounty
namespace Bits
open Finset
open scoped Classical
namespace Fern
noncomputable section
def rate (a z T x : ℝ) := 1-0.4*z-0.3*((2-x)*(a*z)+(1-x)*T)
end
end Fern
end Bits
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Bay.Spire
open Strong Sample Arcs
variable {γ ν z c k e T E P J F H Q u h f q m d : ℝ}
structure Span (δ : ℝ) : Prop where
  ld : 0.02222 ≤ δ
  ud : δ ≤ 0.02858
lemma Span.pd (s : Span δ) : 0 < δ := by linarith only [s.ld]
end Bay.Spire
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Crest
open Bits
def quad (δ : ℝ) := 0.564+5.8*δ
def tilt (_δ : ℝ) : ℝ := 1.7
def pitch (δ : ℝ) := 2+1.04*δ
def phi (δ Q T : ℝ) := Q*(1.062+quad δ*Q)+T*(pitch δ+tilt δ*Q+T)
end Crest
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Crest
open Bay.Spire (Span)
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}
namespace SpanPrice
variable (s : Span δ)
include s
lemma lw : 0.69 ≤ quad δ := by unfold quad; linarith only [s.ld]
lemma pw : 0 < quad δ := by linarith only [lw s]
lemma lt : 1.68 ≤ tilt δ := by unfold tilt; linarith only [s.ld]
lemma ut : tilt δ ≤ 1.8 := by unfold tilt; linarith only [s.ud]
lemma pt : 0 < tilt δ := by linarith only [lt s]
end SpanPrice
open SpanPrice
open SpanPrice
variable {X Y U V i q₀ q₁ : ℝ}
lemma phi_diff (δ X Y U V : ℝ) :
    phi δ Y V-phi δ X U =
      (Y-X)*(1.062+quad δ*(X+Y)+tilt δ*V)+(V-U)*(pitch δ+tilt δ*X+U+V) := by
  unfold phi
  ring
lemma phi_rise (s : Span δ) (nx : 0 ≤ X) (xy : X ≤ Y) (u : -0.066 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have k : 0 ≤ 1.062+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_nonneg (pw s).le (add_nonneg nx (nx.trans xy)),
      mul_le_mul_of_nonneg_left u (pt s).le,ut s]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) k]
end Crest
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Crest
open Arcs SpanPrice
open Bay.Spire (Span)
def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) :=
  energy G X w a+1.57*lengthCost X w l ≤ 1.004 ∧
    energy G X w a+((∑ i ∈ X,w i)-(a:ℝ))+1.57*lengthCost X w l ≤ 1.004
variable {z d T : ℝ}
def Limit (δ A T M : ℝ) : Prop :=
  M ≤ 2.08*δ ∧ M ≤ δ*phi δ (A+M) T
def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  Limit δ (energy G X w a) (lengthCost X w l) ((∑ i ∈ X,w i)-(a:ℝ))
def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, System N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → 0 < b → Safe N Y v t b → Target N Y v t δ b
end Crest
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Hazel
open Arcs Crest Wall
open Bay.Spire (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}
def scale := 100000
def price (r Z A c k : ℕ) : Bool :=
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  decide (1000*X+1570*T ≤ 1004*L ∧
    scale*(X*(1062*r*L+(564*r+5800)*X)+T*((2000*r+1040)*L+1700*r*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2))
lemma result {X T L : ℕ} (p : Span δ) (e : (r:ℝ)*δ=1)
    (pl : 0 < (L:ℝ)) (pr : 0 < (r:ℝ))
    (xt : (T:ℝ) = (L:ℝ)*t)
    (nx : 0 ≤ u) (ux : (L:ℝ)*u ≤ X)
    (ok : scale*(X*(1062*r*L+(564*r+5800)*X)+T*((2000*r+1040)*L+1700*r*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2)) :
    Crest.phi δ u t < 1+unit A := by
  have nt : 0 ≤ t := nonneg_of_mul_nonneg_right (xt ▸ Nat.cast_nonneg (α:=ℝ) T) pl
  apply lt_of_le_of_lt (phi_rise p nx ((le_div_iff₀' pl).mpr ux) (by linarith only [nt] : -0.066 ≤ t))
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  rw [pe,show t=(T:ℝ)/L from (eq_div_iff pl.ne').mpr (by linarith only [xt])]
  unfold Wall.unit Crest.phi Crest.quad tilt pitch
  unfold scale at ok
  rify at ok
  field_simp
  linarith only [ok]
lemma check (p : Span δ) (e : (r:ℝ)*δ=1)
    (ok : price r Z A c k) (na : 0 ≤ u)
    (z0 : z = (Z:ℝ)*δ) (t0 : t=z+unit A*δ)
    (paid : u+2*t+z^2-unit c*t^2+unit k*δ^2 ≤ 1-δ+δ^2) :
    u+(1+unit A)*δ+1.57*t ≤ 1.004 ∧ Crest.phi δ (u+(1+unit A)*δ) t < 1+unit A := by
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
  · have g : 1000*X+1570*T ≤ 1004*L := ok'.1
    push_cast at em
    rify at g
    change u+m+1.57*t ≤ 1.004
    apply le_of_mul_le_mul_left _ pl
    linarith only [xt,xu,g]
  exact result p e pl pr xt nm xu ok'.2
theorem launch (hHolds : ∀ b, Crest.Holds δ b) [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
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
  have norm : ((a+1:ℕ):ℝ)+δ-(1+z)+D.total-(a:ℝ)=(1+unit A)*δ := by
    rw [eq,Nat.cast_add,Nat.cast_one]
    ring
  have b := hHolds a t (v.box box sub R) (gap.update v.toReady sub) pa (by
    unfold Safe
    rw [line,D.new_total sub,size,n,norm]
    exact ⟨by linarith only [u,show 0 ≤ (1+unit A)*δ by unfold unit; have := p.pd; positivity],u⟩)
  have claim := b.2
  rw [line,D.new_total sub,size,n,norm] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])
open Gem Local617 Quartz
variable {N : SimpleGraph V} {H : ℕ}
def gate (r Z : ℕ) : Gate := fun A E => price r Z A 400000 E
lemma first (hHolds : ∀ b, Crest.Holds δ b) [Fintype V] (M : Core N r X (a+1)) (pa : 0 < a)
    (p : Span δ) (rate : (r:ℝ)*δ=1) (nz : 1 ≤ Z)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (f : Few N X r H) :
    Pivot N X r Z H (a+1) δ (gate r Z) := by
  have pr : (0:ℝ) < r := pos_of_mul_pos_left (by linarith only [rate] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have ud := p.ud
  refine ⟨M,nz,pd,by linarith,rate,mi,f,?_⟩
  obtain ⟨h,size,L,en⟩ := initial M rate
  intro x hx n A E valid cr
  obtain ⟨W,i,D,v,eq,bonus⟩ := cr
  rw [← fromGraph_row N hx] at n v bonus
  have count : (∑ _j ∈ Packet617.row (fromGraph N) X x,δ) = 1+(Z:ℝ)*δ := by
    rw [sum_const,nsmul_eq_mul,n,Nat.cast_add,add_mul,rate]
  refine launch hHolds h ((Initial.density M.pal (by have := M.hr; omega) rate).box X)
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
end Hazel
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Pine
open Arcs Quartz Local617 Gem Wall
variable {N : SimpleGraph V} {Z H U A B : ℕ} {p s d : ℝ} {pay : Gate}
lemma uniform (M : Palette N r) (ny : Y.card=r+Z) :
    2*((r-1:ℕ):ℝ)*Z ≤ gone (fromGraph N) Y (fun _ => 1) := by
  have y := M.small_mass Y
  rw [ny] at y
  have z := mass_compl N Y
  rw [ny] at z
  rw [gone,fromGraph_sq,sum_const,nsmul_eq_mul,ny]
  rify at y z
  push_cast
  linarith only [y,z]
lemma preserve (cap : ∀ i ∈ Y, D.pay i ≤ 1) (_pd : 0 < δ)
    (ns : 0 < s) (us : s ≤ 1) :
    let E := (D.scale δ).scale s
    δ^2*(s^2*gone G Y (fun i => 1-D.pay i)+(1-s)^2*gone G Y (fun _ => 1)) ≤
      gone G Y ((fun _ => δ)-E.pay) := by
  intro E
  simp only [gone_rows,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have nn : 0 ≤ 1-G.hit i j := by unfold Web.hit; split <;> norm_num
  have u (k : V) : ((fun _ : V => δ)-E.pay) k=δ*(s*(1-D.pay k)+(1-s)) := by
    unfold E
    rw [Pi.sub_apply,scale_pay,scale_pay]
    ring
  rw [u i,u j]
  have f := mul_nonneg (mul_nonneg (sq_nonneg δ) (mul_nonneg ns.le (sub_nonneg.mpr us))) nn
  linarith only [mul_nonneg f (sub_nonneg.mpr (cap i hi)),mul_nonneg f (sub_nonneg.mpr (cap j hj))]
lemma sustain (cap : ∀ i ∈ Y,D.pay i ≤ 1) (nw : Nonneg Y w) (pd : 0 < δ)
    (ns : 0 < s) (us : s ≤ 1) :
    let E := (D.scale δ).scale s
    δ^2*(s^2*windfall 1 D G Y w+(1-s)^2*gone G Y (fun _ => 1)) ≤
      E.returned G Y+gone G Y ((fun _ => δ)-E.pay)+
      2*E.margin Y (fun _ => δ) (fun i => δ*w i) := by
  intro E
  have t : δ^2*(s^2*(∑ i ∈ Y,(1-D.pay i)*w i)) ≤ E.margin Y (fun _ => δ) (fun i => δ*w i) := by
    rw [margin,mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have g : δ*(s^2*(1-D.pay i)) ≤ δ-E.pay i := by
      unfold E
      rw [scale_pay,scale_pay]
      linarith only [mul_nonneg pd.le (sub_nonneg.mpr us),
        mul_nonneg (mul_nonneg (mul_nonneg pd.le ns.le) (sub_nonneg.mpr us)) (sub_nonneg.mpr (cap i hi))]
    linarith only [mul_le_mul_of_nonneg_right g (mul_nonneg pd.le (nw i hi))]
  have e : E.returned G Y=s^2*(δ^2*D.returned G Y) := by
    dsimp only [E]
    rw [scaled_return,scaled_return]
  have h := preserve (G:=G) cap pd ns us
  unfold windfall
  linarith only [e,h,t]
lemma total_value (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (sub : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) :
    D.total^2 ≤ windfall 1 D (fromGraph N) Y (excess N X r Z) := by
  apply le_trans _ (m.earns zero_le_one le_rfl M sub ny mi)
  let k := (mid D Y).card
  let h := (high D Y).card
  have n : D.total-(k:ℝ)/4 ≤ h := by
    rw [m.total]
    have l : (∑ i ∈ high D Y,D.pay i) ≤ (h:ℝ) := by
      apply le_trans (sum_le_sum fun i _ => (m.cap i).le)
      simp [h]
    change (k:ℝ)/4+_-(k:ℝ)/4 ≤ h
    linarith only [l]
  let R := (r:ℝ)+1-Z-k-h
  have u := mul_nonneg (sub_nonneg.mpr n) (le_max_left (0:ℝ) (R-(D.total-k/4)))
  have w : 0 ≤ (k:ℝ)/4*max 0 R := by positivity
  change _ ≤ 1*(D.total*(D.total+k/4))+
    2*((k:ℝ)/4*max 0 R+((h:ℝ)-(D.total-k/4))*max 0 (R-(D.total-k/4)))
  linarith only [w,u,mul_nonneg m.total_nn (Nat.cast_nonneg (α:=ℝ) k)]
def gross (r Z U A : ℕ) :=
  (100000*Z+A)^2/100000 + 2*(r-1)*Z*100000*(U-A)^2/(100000*Z+U)^2
lemma gross_bound (pu : 0 < 100000*Z+U) (s : A ≤ U) :
    unit (gross r Z U A) ≤ unit (100000*Z+A)^2+
      2*((r-1:ℕ):ℝ)*Z*(1-unit (100000*Z+A)/unit (100000*Z+U))^2 := by
  have q : 0 < ((100000*Z+U:ℕ):ℝ) := Nat.cast_pos.mpr pu
  have y := Gem.div_le (2*(r-1)*Z*100000*(U-A)^2) ((100000*Z+U)^2)
  have k : unit (2*(r-1)*Z*100000*(U-A)^2/(100000*Z+U)^2) ≤
      2*((r-1:ℕ):ℝ)*Z*(1-unit (100000*Z+A)/unit (100000*Z+U))^2 := by
    unfold unit
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_sub s,Nat.cast_ofNat] at y q ⊢
    field_simp
    linarith only [y]
  have g := add_le_add (Gem.base (Z:=Z) (U:=A)) k
  rw [show unit (gross r Z U A) = unit (baseBonus Z A)+
    unit (2*(r-1)*Z*100000*(U-A)^2/(100000*Z+U)^2) by
      rw [gross,baseBonus,unit,Nat.cast_add,add_div]; rfl]
  exact g
lemma reservoir [Fintype W] (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (sub : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) (nz : 0 < Z) (al : A ≤ U)
    (l : unit (100000*Z+U) ≤ D.total) :
    Prize (fromGraph N) Y (excess N X r Z) δ (unit (100000*Z+A)) (unit (gross r Z U A)) := by
  let p := unit (100000*Z+A)
  let u := unit (100000*Z+U)
  have pu : p ≤ u := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.add_le_add_left al (100000*Z))) (by norm_num)
  have pp : 0 < p := by unfold p unit; positivity
  have pw := (pp.trans_le pu).trans_le l
  let d := p/D.total
  have nd : 0 < d := div_pos pp pw
  have cd : d ≤ p/u := div_le_div_of_nonneg_left pp.le (pp.trans_le pu) l
  have uu : p/u ≤ 1 := (div_le_one (pp.trans_le pu)).mpr pu
  have cs := cd.trans uu
  have eq : d*D.total=p := div_mul_cancel₀ _ pw.ne'
  have g := scaled m.toReady (fun i hi => (m.exact i hi).le) pd ud
  refine ⟨W,inferInstance,_,g.scale_of ud nd cs,?_,?_⟩
  · rw [scale_total,scale_total,mul_left_comm,eq]
  refine le_trans ?_ (sustain (G:=fromGraph N) (fun i _ => (m.cap i).le) ((excess_nn mi).mono sub) pd nd cs)
  refine mul_le_mul_of_nonneg_left ((gross_bound (by omega) al).trans ?_) (sq_nonneg δ)
  have w := mul_le_mul_of_nonneg_left (total_value m M sub ny mi) (sq_nonneg d)
  have f := mul_le_mul (uniform M.pal ny)
    (pow_le_pow_left₀ (sub_nonneg.mpr uu) (sub_le_sub_left cd 1) 2)
    (sq_nonneg _) ((show (0:ℝ) ≤ 2*((r-1:ℕ):ℝ)*Z by positivity).trans (uniform M.pal ny))
  change p^2+2*((r-1:ℕ):ℝ)*Z*(1-p/u)^2 ≤ _
  linarith only [w,f,show d^2*D.total^2=p^2 by rw [← mul_pow,eq]]
lemma isolated_cost (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) (nz : 0 < Z) (za : Z*a < r)
    (e : (high D Y).card = 0) :
    let k := (mid D Y).card
    2*(r-1)*Z+3*k ≤ k^2+2*((r-1)/Z) := by
  intro k
  let T := mid D Y
  let C := low D Y
  have dj : Disjoint C T := disjoint_left.mpr fun i hi hj =>
    (mem_filter.mp hi).2.ne (mem_filter.mp hj).2
  have z : cnt Nᶜ T C=0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [← Pool.card_holes,card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun j hj => (mem_filter.mp hj).2
      ((fromGraph N).sym (m.linked (mem_filter.mp hj).1 (mem_filter.mp hi).1 (mem_filter.mp hi).2.le))
  have w : (C∪T).card=r+Z := by
    have y := partition_card D Y
    rw [ny,e] at y
    rw [card_union_of_disjoint dj]
    simpa only [Nat.add_zero] using y
  have v := M.pal.small_mass (C∪T)
  rw [w,mass_union _ dj,z,Launch.complement m.full] at v
  have l := floor_mass (M.cap.mono ((show T ⊆ Y from filter_subset ..).trans s)) 1
  have t := mass_compl N T
  have b : a ≤ (r-1)/Z := (Nat.le_div_iff_mul_le nz).mpr (by rw [mul_comm]; omega)
  change 2*(r-1)*Z+3*T.card ≤ T.card^2+2*((r-1)/Z)
  linarith only [b,t,v,l]
open Pool Jewel
lemma middle (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (k h : ℕ) (e : (mid D Y).card=k) (f : (high D Y).card=h) :
    ((mid D Y).card:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ) ≤
      ∑ i ∈ Y,(core D).pay i*excess N X r Z i := by
  rw [← core_total m]
  unfold Arcs.total Arcs.pay
  rw [(core_ready m).integrate,sum_mul]
  apply sum_le_sum
  intro i hi
  have q := core_ready m
  obtain ⟨p₁,p₂⟩ := core_within m i hi
  have j := q.left _ hi
  have g := q.right _ hi
  have a := Quartz.pair (Z:=Z) M ((show low D Y ⊆ Y from filter_subset ..).trans s)
    (s j) (s g) (fun u => (mem_filter.mp u).2.ne (mem_filter.mp p₁).2)
    (q.gap _ hi) (fun _ u => (fromGraph N).sym (m.linked u g (mem_filter.mp p₂).2.le))
  have v : Pool.holes (fromGraph N) (low D Y) ((core D).fst i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t u
    exact (mem_filter.mp u).2 ((fromGraph N).sym (m.linked (mem_filter.mp u).1 j (mem_filter.mp p₁).2.le))
  rw [v,card_empty,Nat.cast_zero] at a
  have y := partition_card D Y
  rw [ny,e,f] at y
  apply mul_le_mul_of_nonneg_left _ (q.pos _ hi).le
  rw [remMax,max_le_iff]
  unfold Arcs.cost
  push_cast
  rify at y
  exact ⟨add_nonneg (excess_nn mi _ (s j)) (excess_nn mi _ (s g)),by linarith only [a,y]⟩
lemma keep {u : ℝ} {U₀ : Type} {A : Arcs V U₀} {r : ℝ} (m : Balanced D G Y)
    (nw : Nonneg Y w) (pd : 0 < δ) (ur : r ≤ 1)
    (a : Within A (high D Y ∪ low D Y))
    (sep : Disjoint (mid D Y) (high D Y ∪ low D Y))
    (h : (join (((core D).scale δ).scale r) A).Valid G Y (fun _ => δ) δ)
    (s : u ≤ ∑ i ∈ Y,(core D).pay i*w i) :
    δ^2*u ≤ (join (((core D).scale δ).scale r) A).margin Y (fun _ => δ) (fun i => δ*w i) := by
  refine (mul_le_mul_of_nonneg_left s (sq_nonneg δ)).trans ?_
  rw [mul_sum,margin]
  refine sum_le_sum fun i hi => ?_
  have k : δ*(core D).pay i ≤ δ-(join (((core D).scale δ).scale r) A).pay i := by
    by_cases g : i ∈ mid D Y
    · rw [Arcs.pay,Arcs.pay,join_load,Pi.add_apply]
      change δ*(core D).pay i ≤ δ-((((core D).scale δ).scale r).pay i + A.both A.wt i)
      rw [a.outside _ (disjoint_left.mp sep g),scale_pay,scale_pay,core_pay m (mem_filter.mp g).2]
      linarith only [mul_le_mul_of_nonneg_right ur pd.le]
    have z : (core D).pay i = 0 := (core_within m).outside _ g
    rw [z,mul_zero]
    exact h.residual _ hi
  linarith only [mul_le_mul_of_nonneg_right k (mul_nonneg pd.le (nw _ hi))]
section
variable {B s u p L N M : ℝ}
lemma batchMoney [Fintype W] [Fintype V] (m : Balanced D G Y)
    (v : Batch G Y (high D Y) (low D Y) δ B) (ud : δ ≤ 1)
    (nw : Nonneg Y w) (pp : 0 < p)
    (bonus₀ : u ≤ ∑ i ∈ Y,(core D).pay i*w i)
    (enough : δ*p ≤ δ*((mid D Y).card/4)+(outer G (high D Y) (low D Y) δ B).total) :
    Prize G Y w δ p (p*(p-(mid D Y).card/4)+2*u) := by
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
  have pm := keep m nw pd ur wa sep h bonus₀
  refine ⟨_,inferInstance,R,h,z,?_⟩
  rw [z] at ret
  linarith only [ret,gn,pm,mul_le_mul_of_nonneg_right tr (mul_pos pd pp).le]
lemma wideBatch [Fintype W] [Fintype V] (m : Balanced D G Y)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : 1-δ=δ*B)
    (hp : 0 < ((high D Y).card:ℝ)) (hc : ((high D Y).card:ℝ) ≤ B)
    (lc : ((low D Y).card:ℝ) ≤ B)
    (nw : Nonneg Y w) (pp : 0 < p)
    (bonus₀ : u ≤ ∑ i ∈ Y,(core D).pay i*w i)
    (L0 : 0 ≤ L) (NN : L ≤ N)
    (hl : ∀ i ∈ high D Y,L ≤ ((Pool.holes G (low D Y) i).card:ℝ))
    (hu : ∀ i ∈ high D Y,((Pool.holes G (low D Y) i).card:ℝ) ≤ N)
    (sum : M ≤ ∑ i ∈ high D Y,((Pool.holes G (low D Y) i).card:ℝ))
    (enough : p ≤ (mid D Y).card/4 + chord B (high D Y).card L N M) :
    Prize G Y w δ p (p*(p-(mid D Y).card/4)+2*u) := by
  have v : Batch G Y (high D Y) (low D Y) δ B :=
    ⟨m.full,filter_subset ..,filter_subset ..,disjoint_left.mpr fun _ hi hj =>
      (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le,pd,rate,hp,hc,lc⟩
  refine batchMoney m v ud nw pp bonus₀ ?_
  linarith only [mul_le_mul_of_nonneg_left enough pd.le,fee v L0 NN hl hu sum]
end
variable {k h L I : ℕ} {o : Gem.State}
def raised (r Z k h A : ℕ) := looseBonus Z k A + 50000*k*(r+1-(Z+k+h))
lemma raised_bound (r Z h : ℕ) (v : 25000*k ≤ 100000*Z+A) :
    unit (raised r Z k h A) ≤ unit (100000*Z+A)*(unit (100000*Z+A)-k/4)+
      2*((k:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ)) := by
  unfold raised unit
  rw [Nat.cast_add,add_div]
  have y := Gem.loose v
  unfold unit at y
  push_cast at y ⊢
  linarith only [y]
def near (r Z k h I : ℕ) := r+1-(Z+k+h+2*I)
def Calm (N : SimpleGraph V) (X Y : Finset V) (r Z I : ℕ) :=
    (I = r+1 ∨ ∀ i ∈ Y,excess N X r Z i ≤ I)
lemma guard (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (ny : Y.card=r+Z) (em : (mid D Y).card=k) (eh : (high D Y).card=h)
    (wc : Calm N X Y r Z I)
    (i : V) (hi : i ∈ Y) (g : 1/2 ≤ D.pay i) :
    near r Z k h I ≤ (Pool.holes (fromGraph N) (low D Y) i).card := by
  have u : D.pay i ≠ 0 := by linarith
  obtain ⟨e,he,l⟩ := m.incident u
  obtain ⟨j,jy,p,v⟩ : ∃ j ∈ Y,D.pay j ≤ 1/2 ∧ ¬(fromGraph N).link i j := by
    rcases l with l|l
    · exact ⟨_,m.right _ he,m.down he,l ▸ m.gap _ he⟩
    exact ⟨_,m.left _ he,by linarith only [m.exact _ he,show 1/2 ≤ D.pay (D.snd e) by rwa [l]],
      fun v => m.gap _ he ((fromGraph N).sym (l.symm ▸ v))⟩
  have d := Quartz.pair (Z:=Z) M ((show low D Y ⊆ Y from filter_subset ..).trans s)
    (s hi) (s jy) (fun a => g.not_gt (mem_filter.mp a).2) v
    (fun t ht => (fromGraph N).sym (m.linked ht jy p))
  unfold near
  rcases wc with c|c
  · omega
  have t := partition_card D Y
  rw [ny,em,eh] at t
  rw [Nat.sub_le_iff_le_add]
  rify at t ⊢
  linarith only [t,d,c i hi,c j jy]
lemma quiet (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (ny : Y.card=r+Z) (em : (mid D Y).card=k) (eh : (high D Y).card=h)
    (wc : Calm N X Y r Z I) (pk : 0 < k) :
    near r Z k h I = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp (em.symm ▸ pk : 0 < (mid D Y).card)
  have e : D.pay i = 1/2 := (mem_filter.mp hi).2
  have f := guard m M s ny em eh wc i (mem_filter.mp hi).1 e.ge
  have n : Pool.holes (fromGraph N) (low D Y) i = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun j hj => (mem_filter.mp hj).2
      ((fromGraph N).sym (m.linked (mem_filter.mp hj).1 (mem_filter.mp hi).1 e.le))
  rw [n,card_empty] at f
  omega
lemma complete [Fintype V] [Fintype W] (pd : 0 < δ) (ud : δ ≤ 1)
    (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (money : ((mid D Y).card:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ) ≤ ∑ i ∈ Y,(core D).pay i*w i)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ (Pool.holes (fromGraph N) (low D Y) i).card) (nw : Nonneg Y w)
    (stop : Stop (fromGraph N) Y w δ Z pay) (nz : 0 < Z)
    (rateB : B ≠ 0 → pay B (raised r Z k h B))
    (lt : 100000*D.total < (↑(100000*Z+A:ℕ):ℝ))
    (d : ℕ) (s : Ledger D (fromGraph N) Y o)
    (run : walk r Z H k h A B d o ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (need r Z k h) (100000*Z+B))) : False := by
  have finalCase {L n : ℕ} (ne : B ≠ 0)
      (c : Gem.cover (r-1) k h L n (need r Z k h) (100000*Z+B))
      (fl : ∀ i ∈ high D Y,L ≤ (Pool.holes (fromGraph N) (low D Y) i).card)
      (fu : ∀ i ∈ high D Y,(Pool.holes (fromGraph N) (low D Y) i).card ≤ n) : False := by
    obtain ⟨hp,hb,LN,hk,good⟩ := cover_ok c
    have lr := field.t
    have n := field.size
    have v : 1 ≤ r := by omega
    have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
    have sub : (low D Y).card ≤ r-1 := by omega
    have p : 0 < unit (100000*Z+B) := by unfold unit; positivity
    have cc := field.cost
    apply stop B _ (rateB ne)
    apply Prize.weaken (p:= unit (100000*Z+B)*(unit (100000*Z+B)-k/4)+
      2*((k:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ))) _ (raised_bound _ _ _ hk)
    rw [← field.mid] at money ⊢
    apply wideBatch field.m pd ud dr _ _ (Nat.cast_le.mpr sub) nw p money
      (Nat.cast_nonneg L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (fl i hi))
      (fun i hi => Nat.cast_le.mpr (fu i hi)) (M:=↑(need r Z k h)) _ _
    · rw [field.high]; exact Nat.cast_pos.mpr hp
    · rw [field.high]; exact Nat.cast_le.mpr hb
    · have b := Nat.cast_le (α:=ℝ) |>.mpr cc
      rw [Nat.cast_sum] at b
      exact b
    · rw [field.mid,field.high]
      exact good
  have complete (o : State) (s : Ledger D (fromGraph N) Y o)
      (endp : done r Z H k h A B o) : False := by
    unfold done at endp
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at endp
    rcases endp with ((small|⟨v,f⟩)|reg)|⟨ne,c⟩
    · exact small.not_ge (s.budget field.m field.isolated field.size field.cost).1
    · have g := s.few field.m field.few field.ny v
      rw [field.mid,field.high] at g
      exact f.not_ge g
    · exact lt.not_ge (rigid_ok s field.m field.isolated field.size field.cost reg)
    exact finalCase ne c (s.lower) (s.upper field.m field.isolated field.size)
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at run
  rcases run with run|⟨ne,ok⟩
  case inr =>
    apply finalCase ne ok lower
    have a := (start field.m).upper field.m field.isolated field.size
    intro i hi
    refine (a i hi).trans ?_
    by_cases z : (high D Y).card=0 <;> simp [origin,z]
  induction d generalizing o with
  | zero => exact complete o s run
  | succ d ih =>
    rw [walk,Bool.or_eq_true] at run
    rcases run with r|r
    · exact complete o s r
    obtain ⟨a,sa,ta⟩ := children_ok s field.m field.isolated field.size lt r
    exact ih sa ta
def plan (r Z H U d k h I : ℕ) (pay : Gate) (p : ℕ × ℕ × ℕ × ℕ) :=
  let B := p.2.2.2
  let A := p.2.2.1
  let u := p.1
  let v := p.2.1
  pay u (strictBonus r Z k h U u) && pay v (strictBonus r Z k h u v) &&
    pay A (strictBonus r Z k h v A) && (decide (B=0) || pay B (raised r Z k h B)) &&
    (walk r Z H k h A B d (origin h k) ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (need r Z k h) (100000*Z+B)))
def ballot (r Z H U A d I : ℕ) (pay : Gate) (data : List (List (ℕ × ℕ × ℕ × ℕ))) : Bool :=
  decide (A ≤ U ∧ U ≤ 200000) && pay A (gross r Z U A) &&
    (List.range (4*Z+8)).all fun k =>
      decide (k=1) || (List.range (2*Z+4)).all fun h =>
        decide (k+h < Z+2 ∨ 4*Z+8 ≤ k+2*h ∨ (h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) ∨
          (0 < k ∧ 0 < near r Z k h I)) ||
          plan r Z H U d k h I pay ((data.getD k []).getD h (0,0,0,0))
def Trial (r Z H I : ℕ) (pay : Gate) :=
  ∃ U A d data, ballot r Z H U A d I pay data
lemma trial [Fintype V] [Fintype W] (m : Balanced D (fromGraph N) Y)
    (M : Core N r X a) (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (isolated : ∃ i ∈ Y,D.pay i=0) (f : Few N Y r H) (nz : 0 < Z) (za : Z*a < r)
    (wc : Calm N X Y r Z I)
    (stop : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    (ok : Trial r Z H I pay)
    (enough : Z+2 ≤ (mid D Y).card+(high D Y).card) : False := by
  obtain ⟨U,A₀,d,data,ok⟩ := ok
  rw [ballot,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨uu,base_ok⟩,all⟩ := ok
  have lim : D.total < unit (100000*Z+U) := by
    by_contra! l
    exact stop A₀ _ base_ok (reservoir m M s ny mi pd ud nz uu.1 l)
  let k := (mid D Y).card
  let h := (high D Y).card
  have kh : k+2*h < 4*Z+8 := by
    have v := m.bound_total
    unfold unit at lim
    push_cast at lim
    have n : (U:ℝ) ≤ 200000 := by exact_mod_cast uu.2
    have y : (k:ℝ)+2*h < (4:ℝ)*Z+8 := by
      dsimp only [k,h]
      linarith only [lim,v,n]
    exact_mod_cast y
  have a := all k (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at a
  have b := a.resolve_left m.mid_size
  rw [List.all_eq_true] at b
  have c := b h (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at c
  have a₀ : ¬(h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) :=
    fun x => x.2.not_ge (isolated_cost m M s ny nz za x.1)
  have q₀ : ¬(0 < k ∧ 0 < near r Z k h I) :=
    fun x => x.2.ne' (quiet m M s ny rfl rfl wc x.1)
  have g := c.resolve_left (not_or.mpr ⟨enough.not_gt,not_or.mpr ⟨kh.not_ge,not_or.mpr ⟨a₀,q₀⟩⟩⟩)
  have bound (L t : ℕ) (q : pay t (strictBonus r Z k h L t))
      (b : D.total ≤ unit (100000*Z+L)) :
      D.total < unit (100000*Z+t) := by
    by_contra! l
    exact stop t _ q (m.prize M s ny mi pd ud (by unfold unit; positivity) l _
      (Or.inr ⟨_,b,strict (by omega)⟩))
  let p := (data.getD k []).getD h (0,0,0,0)
  let A := p.2.2.1
  let B := p.2.2.2
  change plan r Z H U d k h I pay p = true at g
  simp only [plan,Bool.and_eq_true] at g
  obtain ⟨⟨⟨⟨gu,gv⟩,ga⟩,gb⟩,gw⟩ := g
  have l := bound _ A ga (bound _ _ gv (bound _ _ gu lim.le).le).le
  have l' : 100000*D.total < (↑(100000*Z+A:ℕ):ℝ) := by unfold unit at l; linarith only [l]
  have field : Arena D N Y r Z H k h := ⟨m,isolated,M.pal,f,ny,rfl,rfl,
    (Nat.le_succ _).trans enough⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq] at gb
  exact complete pd ud rate field (middle m M s ny mi k h rfl rfl)
    (fun i hi => guard m M s ny rfl rfl wc i (mem_filter.mp hi).1 (mem_filter.mp hi).2.le)
    ((excess_nn mi).mono s) stop nz (B:=B) (fun z => gb.resolve_left z) l' d (start m) gw
theorem cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (ok : Trial r Z H I pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    Calm N X (block N X x) r Z I → ∃ C : Finset V, Cluster N X C r Z := by
  intro wc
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
      (fun A s => P.few A (s.trans sub)) P.nz za wc (P.stop x hx ny) ok large).elim
  exact ⟨low D Y,(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩
end Pine
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Seed
lemma test45z1 : Pine.Trial 45 1 3 46 (Hazel.gate 45 1) := by
  refine ⟨0x278d0,0x124f8,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11aee,0xf7f9,0xf471,0),(0xf678,0xd0bc,0xcd01,0),(0xd4b8,0xac94,0xa8b2,0)],
    [],
    [(0,0,0,0),(0x114d0,0x114ab,0x114ab,0),(0x1154c,0xf713,0xf414,0),(0xf5e1,0xd0eb,0xcd55,0),(0xd4a0,0xad5a,0xa99f,0)],
    [(0x10a92,0x10a5b,0x10a5b,0),(0x10b4a,0x1088d,0x10847,0),(0x10742,0xe3f5,0xe088,0),(0xe4ef,0xbf32,0xbb9c,0),(0xc537,0x9d5e,0x99a8,0)],
    [(0x1015b,0x10111,0x10111,0),(0x1024f,0xf55f,0xf41d,0x1039c),(0xf5c3,0xd19b,0xce2b,0x10491),(0xd500,0xae9e,0xab0b,0)],
    [(0xf8ad,0xf850,0xf850,0),(0xf9dd,0xe356,0xe131,0xfb73),(0xe54c,0xc06d,0xbcfd,0xfca4),(0xc60d,0x9f26,0x9b98,0xfdd5)],
    [(0xf086,0xf016,0xf016,0),(0xf1f0,0xd269,0xcf78,0xf3cd),(0xd5d6,0xb060,0xacf3,0xf539)],
    [(0xe8e4,0xe2e6,0xe257,0),(0xe621,0xc227,0xbedd,0),(0xc758,0xa16a,0x9e03,0)],
    [(0xe1c4,0xd28f,0xd12b,0),(0xd722,0xb29e,0xaf58,0)],
    [(0xdb25,0xc346,0xc121,0),(0xc919,0xa428,0xa0e8,0)],
    [(0xd505,0xb501,0xb230,0)],
    [(0xcb4e,0xa761,0xa447,0)]],?_⟩
  decide +kernel
lemma test45z2 : Pine.Trial 45 2 4 46 (Hazel.gate 45 2) := by
  refine ⟨0x278d0,0x11f1c,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x116a7,0xf5d3,0xf2bd,0),(0xf505,0xd1d3,0xce95,0),(0xd5fd,0xb0be,0xad61,0),(0xb96f,0x926b,0x8ef5,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x1102d,0x11003,0x11003,0),(0x110a9,0xf43b,0xf19d,0),(0xf3bd,0xd142,0xce26,0),(0xd53a,0xb0c7,0xad8d,0),(0xb92b,0x9305,0x8fb4,0)],
    [(0,0,0,0),(0x1064e,0x1060d,0x1060d,0x107fb),(0x10706,0x1040c,0x103c6,0),(0x1035d,0xe251,0xdf57,0),(0xe3d6,0xc0ba,0xbd9f,0),(0xc6d1,0xa1e9,0x9eb5,0),(0xac2e,0x85bb,0x8274,0)],
    [(0,0,0,0),(0xfd75,0xfd1e,0xfd1e,0xffa7),(0xfe69,0xf208,0xf0eb,0x1009d),(0xf2f0,0xd133,0xce38,0x10192),(0xd4ef,0xb14e,0xae38,0),(0xb95b,0x941a,0x90ee,0)],
    [(0,0,0,0),(0xf525,0xf4b8,0xf4b7,0xf7d8),(0xf654,0xe122,0xdf43,0xf909),(0xe387,0xc137,0xbe3f,0xfa3b),(0xc6ff,0xa2f7,0x9fe7,0),(0xacd4,0x8751,0x842e,0)],
    [(0,0,0,0),(0xed5b,0xecd7,0xecd7,0xf08c),(0xeec5,0xd151,0xcec5,0xf1f8),(0xd51a,0xb254,0xaf60,0xf365),(0xba00,0x95aa,0x92a2,0xf4d3)],
    [(0,0,0,0),(0xe615,0xe030,0xdfad,0xe9c0),(0xe3b0,0xc233,0xbf5d,0xeb68),(0xc7a2,0xa480,0xa193,0xed10),(0xaded,0x895f,0x8660,0xeeb8)],
    [(0,0,0,0),(0xdf52,0xd0f4,0xcfbc,0xe374),(0xd5bc,0xb3d6,0xb105,0xe556),(0xbb19,0x97b3,0x94ce,0xe739)],
    [(0,0,0,0),(0xd90e,0xc2c0,0xc0e5,0xdda6),(0xc8bb,0xa684,0xa3ba,0xdfc3),(0xaf79,0x8be5,0x890a,0xe1e0)],
    [(0,0,0,0),(0xd349,0xb58b,0xb31f,0xd855),(0xbca6,0x9a35,0x9774,0xdaab)],
    [(0,0,0,0),(0xca49,0xa903,0xa65b,0),(0xb178,0x8ee3,0x8c2b,0)],
    [(0,0,0,0),(0xbea8,0x9d31,0x9a92,0)],
    [(0,0,0,0),(0xb3ec,0x9259,0x8fc3,0)],
    [(0xbdda,0xa066,0x9e23,0)],
    [(0xb6d3,0x9646,0x93d2,0)]],?_⟩
  decide +kernel
lemma test45z3 : Pine.Trial 45 3 8 46 (Hazel.gate 45 3) := by
  refine ⟨0x278d0,0x11d28,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1144e,0xf5d0,0xf329,0),(0xf579,0xd4fb,0xd234,0),(0xd925,0xb6ea,0xb40b,0),(0xbf34,0x9b79,0x9886,0),(0xa78c,0x8286,0x7f84,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10d75,0x10d47,0x10d47,0),(0x10df1,0xf384,0xf145,0),(0xf37e,0xd3a8,0xd100,0),(0xd7b1,0xb634,0xb374,0),(0xbe42,0x9b57,0x9885,0),(0xa717,0x82ef,0x8010,0)],
    [(0,0,0,0),(0,0,0,0),(0x103f0,0x103aa,0x103aa,0),(0x104a9,0x101ad,0x1016d,0),(0x1015d,0xe2c6,0xe03a,0),(0xe49c,0xc448,0xc1a3,0),(0xca44,0xa86e,0xa5b5,0),(0xb238,0x8f16,0x8c4e,0),(0x9c61,0x7822,0x754e,0)],
    [(0,0,0,0),(0xfa7d,0xfa1f,0xfa1e,0xfd9c),(0xfb71,0xfb13,0xfb13,0xfe92),(0xfc66,0xf0cc,0xefd5,0xff88),(0xf1fd,0xd2d9,0xd04f,0),(0xd6b6,0xb5fd,0xb35e,0),(0xbdc7,0x9bb0,0x98ff,0),(0xa715,0x83d2,0x8114,0)],
    [(0,0,0,0),(0xf24b,0xf1d4,0xf1d4,0xf625),(0xf37b,0xf304,0xf304,0xf757),(0xf4ab,0xe101,0xdf68,0xf889),(0xe39c,0xc407,0xc181,0xf9bb),(0xc9c4,0xa8bf,0xa626,0),(0xb234,0x8ff2,0x8d4b,0),(0x9cd5,0x7982,0x76cf,0)],
    [(0,0,0,0),(0xeaa0,0xea10,0xea10,0xef30),(0xec0a,0xeb7b,0xeb7a,0xf09d),(0xed75,0xd245,0xd01b,0xf20b),(0xd633,0xb646,0xb3c5,0xf379),(0xbdc0,0x9c85,0x99f5,0),(0xa787,0x852d,0x8290,0)],
    [(0,0,0,0),(0xe378,0xe2cf,0xe2cf,0xe8bc),(0xe51d,0xdf87,0xdf16,0xea64),(0xe314,0xc445,0xc1dd,0xec0d),(0xc9bb,0xa98d,0xa714,0xedb7),(0xb2a5,0x9148,0x8ec1,0),(0x9dba,0x7b59,0x78c7,0)],
    [(0,0,0,0),(0xdcd3,0xdc11,0xdc11,0xe2c6),(0xdeb2,0xd160,0xd057,0xe4aa),(0xd626,0xb70b,0xb4aa,0xe68e),(0xbe2f,0x9dd5,0x9b64,0xe873),(0xa86c,0x86ff,0x8483,0)],
    [(0,0,0,0),(0xd6af,0xd5d3,0xd5d2,0xdd4f),(0xd8c7,0xc43b,0xc2aa,0xdf6d),(0xca28,0xaad6,0xa87c,0xe18c),(0xb389,0x9316,0x90af,0xe3ab),(0x9f11,0x7da6,0x7b35,0)],
    [(0,0,0,0),(0xd109,0xd014,0xd013,0xd854),(0xd35a,0xb810,0xb606,0xdaac),(0xbf12,0x9f9e,0x9d4d,0xdd06),(0xa9c4,0x894a,0x86ed,0xdf60)],
    [(0,0,0,0),(0xcbe0,0xc47d,0xc3f0,0xd3d4),(0xcb0a,0xac9a,0xaa5f,0xd667),(0xb4e1,0x955d,0x9315,0xd8fa),(0xa0db,0x8069,0x7e18,0xdb8f)],
    [(0,0,0,0),(0xc733,0xb8dd,0xb7d1,0xcfcf),(0xc06a,0xa1e1,0x9fae,0xd29b),(0xab8e,0x8c0b,0x89cd,0xd569)],
    [(0,0,0,0),(0xc2ff,0xae2d,0xacaf,0xcc43),(0xb6ac,0x981b,0x95f2,0xcf49),(0xa316,0x83a2,0x8170,0xd252)],
    [(0,0,0,0),(0xbf45,0xa468,0xa284,0xc92f),(0xadcc,0x8f43,0x8d24,0xcc70)],
    [(0,0,0,0),(0xb8ec,0x9b51,0x9946,0),(0xa5c5,0x8752,0x853e,0)],
    [(0,0,0,0),(0xb07d,0x92f1,0x90f0,0)],
    [(0xb309,0x9e6b,0x9d07,0),(0xa8e6,0x8b76,0x8980,0)],
    [(0xb0f0,0x96e9,0x9530,0)],
    [(0xac7a,0x9011,0x8e38,0)]],?_⟩
  decide +kernel
lemma test45z4 : Pine.Trial 45 4 12 46 (Hazel.gate 45 4) := by
  refine ⟨0x278d0,0x11d28,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x113e8,0xf7ea,0xf5ac,0),(0xf7db,0xda31,0xd7db,0),(0xde37,0xbf19,0xbcb0,0),(0xc6e3,0xa684,0xa40b,0),(0xb1c4,0x9051,0x8dcc,0),(0x9ec6,0x7c66,0x79d7,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10caa,0x10c7a,0x10c7a,0),(0x10d27,0xf4e7,0xf303,0),(0xf527,0xd81b,0xd5e0,0),(0xdc0f,0xbda2,0xbb55,0),(0xc53f,0xa5a1,0xa346,0),(0xb0a0,0x8ffd,0x8d96,0),(0x9e1d,0x7c99,0x7a2a,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1037d,0x10333,0x10333,0),(0x10436,0x1016a,0x10132,0),(0x10149,0xe54d,0xe32a,0),(0xe748,0xc9db,0xc7a5,0),(0xcf9a,0xb0ee,0xaea8,0),(0xba26,0x9a67,0x9815,0),(0xa6d6,0x862b,0x83cf,0),(0x9594,0x7420,0x71bd,0)],
    [(0,0,0,0),(0,0,0,0),(0xfa60,0xf9fd,0xf9fd,0xfe74),(0xfb55,0xfaf2,0xfaf2,0xff6b),(0xfc4b,0xf1a4,0xf0d4,0x10062),(0xf2f0,0xd68a,0xd46a,0),(0xda60,0xbcab,0xba7a,0),(0xc412,0xa53d,0xa2ff,0),(0xaff2,0x9024,0x8ddb,0),(0x9de8,0x7d45,0x7af5,0)],
    [(0,0,0,0),(0xf154,0xf0d7,0xf0d7,0xf65c),(0xf285,0xf208,0xf207,0xf78f),(0xf3b6,0xf339,0xf339,0xf8c2),(0xf4e7,0xe2ef,0xe198,0xf9f6),(0xe593,0xc8da,0xc6bf,0),(0xce68,0xb081,0xae57,0),(0xb974,0x9a87,0x9852,0),(0xa69e,0x86d1,0x8493,0),(0x95d3,0x7548,0x7303,0)],
    [(0,0,0,0),(0xe9c4,0xe92c,0xe92c,0xefbd),(0xeb2f,0xea98,0xea98,0xf12c),(0xec9b,0xec04,0xec04,0xf29b),(0xee07,0xd542,0xd374,0xf40a),(0xd92a,0xbc34,0xba20,0xf57a),(0xc35d,0xa555,0xa334,0),(0xafb7,0x90c4,0x8e9a,0),(0x9e25,0x7e69,0x7c37,0)],
    [(0,0,0,0),(0xe2b8,0xe206,0xe206,0xe99e),(0xe45e,0xe3ac,0xe3ac,0xeb49),(0xe604,0xe0e7,0xe088,0xecf3),(0xe458,0xc85a,0xc65a,0xee9e),(0xcdaf,0xb091,0xae84,0xf04a),(0xb937,0x9b21,0x990a,0),(0xa6d9,0x87f0,0x85d0,0),(0x9684,0x76e5,0x74bf,0)],
    [(0,0,0,0),(0xdc2f,0xdb62,0xdb61,0xe3ff),(0xde0f,0xdd42,0xdd41,0xe5e4),(0xdfef,0xd3d0,0xd2f3,0xe7ca),(0xd86c,0xbc3d,0xba43,0xe9b1),(0xc31d,0xa5e9,0xa3e5,0xeb98),(0xaff1,0x91de,0x8fd1,0),(0x9ed5,0x8003,0x7dee,0)],
    [(0,0,0,0),(0xd626,0xd53e,0xd53d,0xdedd),(0xd83f,0xd757,0xd757,0xe0fd),(0xda59,0xc7b5,0xc669,0xe31e),(0xcd6c,0xb11f,0xaf2d,0xe540),(0xb96e,0x9c36,0x9a3b,0xe762),(0xa788,0x8986,0x8783,0),(0x97a6,0x78f9,0x76f0,0)],
    [(0,0,0,0),(0xd09c,0xcf99,0xcf98,0xda37),(0xd2ee,0xd1eb,0xd1eb,0xdc92),(0xd541,0xbc90,0xbae1,0xdeee),(0xc353,0xa6f8,0xa50f,0xe14b),(0xb09f,0x9370,0x917f,0),(0x9ff7,0x8213,0x801b,0)],
    [(0,0,0,0),(0xcb8f,0xca71,0xca70,0xd60d),(0xce1a,0xc768,0xc6f4,0xd8a2),(0xcda0,0xb228,0xb051,0xdb39),(0xba1b,0x9dc4,0x9be4,0xddd1),(0xa8aa,0x8b93,0x89ad,0),(0x9939,0x7b81,0x7995,0)],
    [(0,0,0,0),(0xc6fe,0xc5c4,0xc5c3,0xd25d),(0xc9c2,0xbcce,0xbbf1,0xd52d),(0xc3fe,0xa881,0xa6b4,0xd7ff),(0xb1c0,0x957a,0x93a5,0xdad1),(0xa18b,0x849a,0x82be,0)],
    [(0,0,0,0),(0xc2e8,0xc192,0xc191,0xcf27),(0xc5e3,0xb320,0xb1e7,0xd231),(0xbb3c,0x9fca,0x9e06,0xd53d),(0xaa3e,0x8e17,0x8c4c,0),(0x9b3f,0x7e7e,0x7cae,0)],
    [(0,0,0,0),(0xbf4a,0xbd9a,0xbd7e,0xcc69),(0xc27e,0xaa59,0xa8ce,0xcfae),(0xb355,0x97fc,0x9641,0xd2f5),(0xa391,0x8795,0x85d5,0)],
    [(0,0,0,0),(0xbc24,0xb471,0xb3f4,0xca24),(0xbcd2,0xa249,0xa09f,0xcda4),(0xac46,0x9111,0x8f61,0),(0x9db6,0x81f0,0x803b,0)],
    [(0,0,0,0),(0xb975,0xac2d,0xab59,0xc857),(0xb55e,0x9af4,0x9954,0xcc11),(0xa60a,0x8b07,0x8961,0)],
    [(0,0,0,0),(0xb73d,0xa4c8,0xa3a8,0xc701),(0xaec1,0x9482,0x92ec,0),(0xa0a0,0x85d7,0x843d,0)],
    [(0,0,0,0),(0xb57a,0x9e3f,0x9cdb,0xc622),(0xa8f7,0x8eee,0x8d62,0)],
    [(0,0,0,0),(0xb1af,0x9868,0x96ec,0),(0xa3fc,0x8a33,0x88b2,0)],
    [(0xaece,0xa197,0xa0d2,0),(0xac56,0x934a,0x91d8,0)],
    [(0xae2f,0x9c61,0x9b5c,0),(0xa7cc,0x8f04,0x8d9c,0)],
    [(0xae03,0x97fd,0x96c0,0)],
    [(0xac0f,0x944b,0x92fb,0)]],?_⟩
  decide +kernel
lemma test45z5 : Pine.Trial 45 5 22 46 (Hazel.gate 45 5) := by
  refine ⟨0x278d0,0x11d28,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11579,0xfc1d,0xfa43,0x11fb7),(0xfc31,0xe174,0xdf87,0),(0xe53e,0xc94f,0xc753,0),(0xd088,0xb391,0xb189,0),(0xbdf8,0xa01f,0x9e0d,0),(0xad7c,0x8ee2,0x8cc9,0),(0x9f01,0x7fc4,0x7da4,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10dd3,0x10da1,0x10da1,0),(0x10e50,0xf861,0xf6d2,0x110e6),(0xf8c1,0xde99,0xdcc4,0),(0xe25b,0xc712,0xc52f,0),(0xce2c,0xb1eb,0xaffd,0),(0xbc20,0x9f09,0x9d12,0),(0xac21,0x8e56,0x8c58,0),(0x9e21,0x7fbc,0x7db9,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x104fa,0x104ae,0x104ae,0),(0x105b4,0x1033b,0x1030f,0),(0x10324,0xe9e5,0xe823,0),(0xebe0,0xd174,0xcfa4,0),(0xd6dd,0xbb6d,0xb991,0),(0xc403,0xa7b4,0xa5cf,0),(0xb340,0x9631,0x9444,0),(0xa47f,0x86d0,0x84dd,0),(0x97b3,0x797c,0x7785,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xfc30,0xfbca,0xfbca,0x1013f),(0xfd27,0xfcc1,0xfcc0,0),(0xfe1d,0xf48b,0xf3e2,0),(0xf5d0,0xdc44,0xda87,0x10427),(0xdff4,0xc559,0xc38f,0),(0xcc4a,0xb0c5,0xaef1,0),(0xbabe,0x9e70,0x9c94,0),(0xab3c,0x8e44,0x8c62,0),(0x9db4,0x802c,0x7e45,0)],
    [(0,0,0,0),(0,0,0,0),(0xf377,0xf2f5,0xf2f5,0xf9b7),(0xf4a9,0xf428,0xf427,0xfaec),(0xf5db,0xf55a,0xf55a,0xfc20),(0xf70d,0xe6e7,0xe5cf,0xfd56),(0xe973,0xcfb1,0xcdf9,0),(0xd4f6,0xba3e,0xb87c,0),(0xc29e,0xa714,0xa549,0),(0xb257,0x961a,0x9448,0),(0xa411,0x873c,0x8564,0),(0x97bb,0x7a67,0x788c,0)],
    [(0,0,0,0),(0xeacd,0xea30,0xea30,0xf238),(0xec3a,0xeb9d,0xeb9d,0xf3a9),(0xeda7,0xed0b,0xed0a,0xf519),(0xef14,0xee78,0xee78,0xf68b),(0xf082,0xda45,0xd8cd,0xf7fc),(0xde08,0xc421,0xc270,0),(0xcae1,0xb01e,0xae63,0),(0xb9d3,0x9e53,0x9c91,0),(0xaacb,0x8eac,0x8ce4,0),(0x9dba,0x8114,0x7f48,0)],
    [(0,0,0,0),(0xe3da,0xe321,0xe321,0xec6e),(0xe581,0xe4c9,0xe4c9,0xee1a),(0xe729,0xe671,0xe671,0xefc7),(0xe8d1,0xe44b,0xe3ff,0xf174),(0xe781,0xce6f,0xccd0,0xf322),(0xd388,0xb98f,0xb7e6,0),(0xc1af,0xa6f1,0xa53f,0),(0xb1e4,0x967d,0x94c5,0),(0xa415,0x8820,0x8663,0),(0x9835,0x7bc9,0x7a08,0)],
    [(0,0,0,0),(0xdd6a,0xdc95,0xdc94,0xe723),(0xdf4b,0xde77,0xde76,0xe90b),(0xe12d,0xe059,0xe059,0xeaf3),(0xe310,0xd83f,0xd78d,0xecdc),(0xdc95,0xc36a,0xc1d1,0xeec6),(0xc9ef,0xaff4,0xae53,0),(0xb95d,0x9eb1,0x9d09,0),(0xaace,0x8f8c,0x8dde,0),(0x9e33,0x8273,0x80c1,0)],
    [(0,0,0,0),(0xd77a,0xd689,0xd689,0xe255),(0xd995,0xd8a5,0xd8a4,0xe479),(0xdbb1,0xdac1,0xdac1,0xe69d),(0xddcd,0xcd2b,0xcc1f,0xe8c1),(0xd292,0xb95e,0xb7cd,0xeae7),(0xc137,0xa749,0xa5b0,0),(0xb1e5,0x9759,0x95bb,0),(0xa48d,0x897b,0x87d9,0),(0x9921,0x7da0,0x7bfa,0)],
    [(0,0,0,0),(0xd20a,0xd0fd,0xd0fc,0xde05),(0xd45e,0xd352,0xd351,0xe063),(0xd6b3,0xd5a7,0xd5a7,0xe2c2),(0xd909,0xc309,0xc1ae,0xe523),(0xc974,0xb046,0xaebd,0xe784),(0xb95c,0x9f88,0x9df9,0),(0xab45,0x90e4,0x8f50,0),(0x9f1e,0x8448,0x82b0,0)],
    [(0,0,0,0),(0xcd17,0xcbed,0xcbec,0xda2f),(0xcfa4,0xce7b,0xce7a,0xdcc9),(0xd233,0xcc49,0xcbed,0xdf63),(0xd214,0xb9ab,0xb831,0xe1ff),(0xc135,0xa81b,0xa69b,0xe49c),(0xb25b,0x98ad,0x9728,0),(0xa578,0x8b4e,0x89c4,0),(0x9a7e,0x7fec,0x7e60,0)],
    [(0,0,0,0),(0xc8a0,0xc75a,0xc759,0xd6d5),(0xcb66,0xca21,0xca20,0xd9a9),(0xce2d,0xc2b2,0xc202,0xdc7f),(0xc96f,0xb114,0xafa3,0xdf56),(0xb9d1,0xa0d9,0x9f62,0),(0xac2f,0x92b3,0x9138,0),(0xa07c,0x8692,0x8513,0)],
    [(0,0,0,0),(0xc4a4,0xc341,0xc340,0xd3f4),(0xc7a2,0xc641,0xc63f,0xd704),(0xcaa3,0xba04,0xb90a,0xda15),(0xc1a8,0xa968,0xa800,0xdd28),(0xb345,0x9a79,0x990c,0),(0xa6d6,0x8d96,0x8c25,0),(0x9c4e,0x82ae,0x813a,0)],
    [(0,0,0,0),(0xc121,0xbfa2,0xbfa0,0xd18d),(0xc458,0xc2da,0xc2d2,0xd4d8),(0xc791,0xb23a,0xb100,0xd824),(0xbaba,0xa2a2,0xa143,0xdb72),(0xad8d,0x94f9,0x9396,0),(0xa24c,0x8952,0x87eb,0)],
    [(0,0,0,0),(0xbe16,0xbc7b,0xbc79,0xcf9f),(0xc186,0xbabf,0xba5d,0xd324),(0xc290,0xab2d,0xa9dc,0xd6ac),(0xb4a3,0x9cbd,0x9b67,0),(0xa8a7,0x9054,0x8efb,0),(0x9e90,0x85e3,0x8488,0)],
    [(0,0,0,0),(0xbb83,0xb9cb,0xb9c9,0xce29),(0xbf2b,0xb378,0xb2d1,0xd1ea),(0xbc18,0xa4e3,0xa39b,0xd5ad),(0xaf5f,0x97b5,0x966a,0),(0xa48f,0x8c86,0x8b38,0)],
    [(0,0,0,0),(0xb967,0xb792,0xb790,0xcd2a),(0xbd47,0xad0f,0xac2c,0xd127),(0xb675,0x9f77,0x9e39,0),(0xaaeb,0x9387,0x9245,0),(0xa144,0x898e,0x8849,0)],
    [(0,0,0,0),(0xb7c0,0xb53f,0xb51c,0xcca4),(0xbbd9,0xa77f,0xa668,0),(0xb1a3,0x9ae8,0x99b3,0),(0xa745,0x9030,0x8ef8,0)],
    [(0,0,0,0),(0xb68e,0xaf54,0xaef2,0xcc96),(0xb8ba,0xa2a8,0xa180,0),(0xada2,0x9731,0x9605,0),(0xa46b,0x8dad,0x8c7f,0)],
    [(0,0,0,0),(0xb5d0,0xaa41,0xa9a7,0),(0xb45c,0x9e90,0x9d71,0),(0xaa6e,0x944f,0x932d,0)],
    [(0,0,0,0),(0xb588,0xa603,0xa539,0),(0xb0cd,0x9b4f,0x9a39,0),(0xa805,0x9241,0x9129,0)],
    [(0,0,0,0),(0xb5b3,0xa297,0xa1a3,0),(0xae0a,0x98e3,0x97d7,0)],
    [(0xb11f,0xa9c4,0xa967,0),(0xb46c,0x9fe3,0x9ee3,0),(0xac14,0x974a,0x9647,0)],
    [(0xb1f7,0xa6d1,0xa648,0),(0xb21b,0x9dec,0x9cf5,0)],
    [(0xb344,0xa4ae,0xa3fe,0),(0xb096,0x9cc8,0x9bd9,0)],
    [(0xb504,0xa359,0xa287,0)],
    [(0xb58e,0xa2bc,0xa1e1,0)]],?_⟩
  decide +kernel
lemma test44z1 : Pine.Trial 44 1 3 45 (Hazel.gate 44 1) := by
  refine ⟨0x278d0,0x12624,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11bd6,0xf829,0xf478,0),(0xf698,0xd004,0xcc1d,0),(0xd430,0xab1b,0xa70a,0)],
    [],
    [(0,0,0,0),(0x1158a,0x11563,0x11563,0),(0x1160b,0xf736,0xf416,0),(0xf5f9,0xd034,0xcc75,0),(0xd417,0xabeb,0xa805,0)],
    [(0x10b0b,0x10ad1,0x10ad1,0),(0x10bcd,0x1090b,0x108c3,0),(0x107b3,0xe3aa,0xe017,0),(0xe4b3,0xbe20,0xba60,0),(0xc46b,0x9ba9,0x97c8,0)],
    [(0x101a1,0x10153,0x10153,0),(0x102a1,0xf56e,0xf41e,0x103fe),(0xf5da,0xd0ed,0xcd56,0x10500),(0xd47c,0xad3f,0xa983,0)],
    [(0xf8c7,0xf865,0xf865,0),(0xfa05,0xe306,0xe0c9,0xfbaf),(0xe514,0xbf6a,0xbbd4,0xfcef),(0xc54c,0x9d88,0x99d2,0xfe2f)],
    [(0xf07a,0xf005,0xf004,0),(0xf1f5,0xd1c6,0xceb5,0xf3ea),(0xd55c,0xaf17,0xab85,0xf568)],
    [(0xe8b8,0xe293,0xe1fd,0),(0xe5f4,0xc13a,0xbdcd,0),(0xc6a7,0x9fe8,0x9c5c,0)],
    [(0xe17f,0xd1f1,0xd07d,0),(0xd6b8,0xb172,0xae08,0)],
    [(0xdacc,0xc26a,0xc02e,0),(0xc87e,0xa2c9,0x9f67,0)],
    [(0xd49f,0xb3f4,0xb106,0)],
    [(0xcacf,0xa62b,0xa2f1,0)]],?_⟩
  decide +kernel
lemma test44z2 : Pine.Trial 44 2 4 45 (Hazel.gate 44 2) := by
  refine ⟨0x278d0,0x12048,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11786,0xf614,0xf2dd,0),(0xf53d,0xd155,0xcdf4,0),(0xd5ae,0xafa4,0xac22,0),(0xb8b6,0x90d7,0x8d3c,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x110d9,0x110ad,0x110ad,0),(0x1115b,0xf467,0xf1ae,0),(0xf3e6,0xd0bb,0xcd7e,0),(0xd4e2,0xafae,0xac52,0),(0xb86f,0x9179,0x8e05,0)],
    [(0,0,0,0),(0x106be,0x1067b,0x1067b,0x10881),(0x10780,0x1047f,0x10437,0),(0x103ca,0xe21e,0xdf05,0),(0xe3b7,0xbfe6,0xbcab,0),(0xc642,0xa097,0x9d42,0),(0xab4b,0x8409,0x80a0,0)],
    [(0,0,0,0),(0xfdb6,0xfd5c,0xfd5b,0x10005),(0xfeb7,0xf21b,0xf0f2,0x10106),(0xf30f,0xd0ab,0xcd92,0x10208),(0xd493,0xb03c,0xad06,0),(0xb8a1,0x929c,0x8f4f,0)],
    [(0,0,0,0),(0xf53e,0xf4cb,0xf4cb,0xf813),(0xf67c,0xe0e2,0xdef0,0xf954),(0xe364,0xc06a,0xbd53,0xfa94),(0xc672,0xa1b2,0x9e83,0),(0xabf9,0x85b3,0x8271,0)],
    [(0,0,0,0),(0xed52,0xecc8,0xecc8,0xf0ab),(0xeece,0xd0cb,0xce26,0xf229),(0xd4c1,0xb14e,0xae3d,0xf3a8),(0xb94e,0x9440,0x9119,0xf528)],
    [(0,0,0,0),(0xe5f1,0xdfe8,0xdf60,0xe9ca),(0xe38e,0xc173,0xbe81,0xeb86),(0xc71e,0xa34f,0xa045,0xed43),(0xad20,0x87db,0x84bf,0xef01)],
    [(0,0,0,0),(0xdf18,0xd06f,0xcf2b,0xe36e),(0xd56a,0xb2e4,0xaff7,0xe568),(0xba75,0x9663,0x9362,0xe762)],
    [(0,0,0,0),(0xd8c6,0xc209,0xc01d,0xdd96),(0xc844,0xa56d,0xa288,0xdfcd),(0xaebf,0x8a81,0x878c,0xe205)],
    [(0,0,0,0),(0xd2f8,0xb4af,0xb22d,0xd841),(0xbc15,0x9905,0x962a,0xdab5)],
    [(0,0,0,0),(0xc9e5,0xa80b,0xa54b,0),(0xb0d8,0x8da5,0x8ad5,0)],
    [(0,0,0,0),(0xbe30,0x9c27,0x9970,0)],
    [(0xc17c,0xaa54,0xa87c,0),(0xb369,0x9147,0x8e9b,0)],
    [(0xbd75,0x9f85,0x9d2f,0)],
    [(0xb674,0x9565,0x92dd,0)]],?_⟩
  decide +kernel
lemma test44z3 : Pine.Trial 44 3 8 45 (Hazel.gate 44 3) := by
  refine ⟨0x278d0,0x11d28,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1153e,0xf63e,0xf37e,0),(0xf5e4,0xd4d1,0xd1f0,0),(0xd928,0xb64b,0xb34f,0),(0xbeeb,0x9a82,0x9772,0),(0xa711,0x8155,0x7e35,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10e2d,0x10dfc,0x10dfc,0),(0x10eaf,0xf3d4,0xf181,0),(0xf3d0,0xd36d,0xd0ac,0),(0xd7a3,0xb58b,0xb2b2,0),(0xbdee,0x9a5e,0x9772,0),(0xa696,0x81c3,0x7ec8,0)],
    [(0,0,0,0),(0,0,0,0),(0x10470,0x10426,0x10426,0),(0x10532,0x10232,0x101f0,0),(0x101de,0xe2c6,0xe023,0),(0xe4b2,0xc3ce,0xc111,0),(0xca0a,0xa79a,0xa4c7,0),(0xb1c9,0x8e04,0x8b22,0),(0x9bd5,0x76ec,0x73fe,0)],
    [(0,0,0,0),(0xfac6,0xfa63,0xfa63,0xfe0d),(0xfbc6,0xfb64,0xfb63,0xff0f),(0xfcc7,0xf0fd,0xeffe,0x10011),(0xf23c,0xd293,0xcff2,0),(0xd69b,0xb552,0xb29a,0),(0xbd6d,0x9abc,0x97f3,0),(0xa695,0x82b1,0x7fda,0)],
    [(0,0,0,0),(0xf26d,0xf1f0,0xf1f0,0xf677),(0xf3ab,0xf32f,0xf32f,0xf7b8),(0xf4ea,0xe0ee,0xdf46,0xf8fa),(0xe3a5,0xc389,0xc0ed,0xfa3b),(0xc984,0xa7ef,0xa53f,0),(0xb1c5,0x8eeb,0x8c2c,0),(0x9c4e,0x785e,0x7593,0)],
    [(0,0,0,0),(0xeaa0,0xea0a,0xea09,0xef6a),(0xec1d,0xeb86,0xeb86,0xf0ea),(0xed9a,0xd1f9,0xcfbc,0xf26a),(0xd611,0xb59d,0xb307,0xf3ea),(0xbd66,0x9b9c,0x98f5,0),(0xa70d,0x841d,0x816a,0)],
    [(0,0,0,0),(0xe35f,0xe2ae,0xe2ad,0xe8e4),(0xe518,0xdf65,0xdeef,0xeaa2),(0xe317,0xc3cb,0xc14f,0xec60),(0xc97a,0xa8c7,0xa638,0xee1f),(0xb23b,0x9051,0x8db5,0),(0x9d3e,0x7a4c,0x77a5,0)],
    [(0,0,0,0),(0xdca6,0xdbda,0xdbda,0xe2e3),(0xde9c,0xd10e,0xcffb,0xe4df),(0xd605,0xb66d,0xb3f8,0xe6db),(0xbdda,0x9cfc,0x9a77,0xe8d7),(0xa7fd,0x8607,0x8376,0)],
    [(0,0,0,0),(0xd673,0xd58d,0xd58c,0xdd66),(0xd8a5,0xc3c4,0xc225,0xdf9f),(0xc9ed,0xaa20,0xa7b3,0xe1d9),(0xb32a,0x9237,0x8fbc,0xe413),(0x9ea6,0x7cb6,0x7a32,0)],
    [(0,0,0,0),(0xd0c5,0xcfc4,0xcfc3,0xd86b),(0xd333,0xb780,0xb566,0xdae1),(0xbec8,0x9edc,0x9c79,0xdd58),(0xa965,0x886e,0x85ff,0xdfd1)],
    [(0,0,0,0),(0xcb9a,0xc40f,0xc37d,0xd3f2),(0xcada,0xabfb,0xa9ae,0xd6a5),(0xb493,0x949a,0x9241,0xd959),(0xa086,0x7f9d,0x7d3a,0)],
    [(0,0,0,0),(0xc6f0,0xb85d,0xb748,0xcff8),(0xc031,0xa13c,0x9ef9,0xd2e8),(0xab46,0x8b52,0x8904,0xd5da)],
    [(0,0,0,0),(0xc2c6,0xada6,0xac1c,0xcc7e),(0xb675,0x977b,0x9542,0xcfab),(0xa2dd,0x82fe,0x80bc,0xd2da)],
    [(0,0,0,0),(0xbf1b,0xa3e4,0xa1f3,0xc982),(0xad9f,0x8eb2,0x8c85,0xccec)],
    [(0,0,0,0),(0xb8d0,0x9ada,0x98c1,0),(0xa5ad,0x86dc,0x84ba,0)],
    [(0,0,0,0),(0xb072,0x928f,0x9081,0)],
    [(0xb2fe,0x9e1f,0x9cb2,0),(0xa8f5,0x8b34,0x8932,0)],
    [(0xb108,0x96ba,0x94f6,0)],
    [(0xacb6,0x9009,0x8e25,0)]],?_⟩
  decide +kernel
lemma test44z4 : Pine.Trial 44 4 12 45 (Hazel.gate 44 4) := by
  refine ⟨0x278d0,0x11d28,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11502,0xf8a2,0xf652,0),(0xf892,0xda78,0xd80f,0),(0xdea7,0xbf0f,0xbc92,0),(0xc725,0xa645,0xa3b7,0),(0xb1f3,0x8ff9,0x8d5f,0),(0x9ef8,0x7c0e,0x796a,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10d87,0x10d54,0x10d54,0),(0x10e0a,0xf579,0xf386,0),(0xf5bc,0xd846,0xd5fa,0),(0xdc63,0xbd84,0xbb25,0),(0xc56d,0xa557,0xa2e9,0),(0xb0c1,0x8fa0,0x8d27,0),(0x9e47,0x7c44,0x79c1,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10425,0x103d8,0x103d8,0),(0x104e8,0x1021b,0x101e3,0),(0x101f7,0xe59c,0xe368,0),(0xe7ab,0xc9d6,0xc78e,0),(0xcfce,0xb0b2,0xae5a,0),(0xba43,0x9a0f,0x97aa,0),(0xa6f4,0x85d0,0x8362,0),(0x95cb,0x73dc,0x7166,0)],
    [(0,0,0,0),(0,0,0,0),(0xfad5,0xfa6d,0xfa6d,0xff1d),(0xfbd6,0xfb6f,0xfb6f,0x10020),(0xfcd8,0xf210,0xf13a,0),(0xf368,0xd6a1,0xd471,0),(0xda9e,0xbc81,0xba40,0),(0xc432,0xa4ed,0xa29f,0),(0xb009,0x8fc9,0x8d6f,0),(0x9e0f,0x7cf8,0x7a96,0)],
    [(0,0,0,0),(0xf196,0xf113,0xf113,0xf6df),(0xf2d6,0xf253,0xf253,0xf821),(0xf416,0xf393,0xf393,0xf963),(0xf556,0xe322,0xe1c2,0xfaa6),(0xe5e1,0xc8c7,0xc69d,0),(0xce8e,0xb03f,0xae05,0),(0xb988,0x9a30,0x97eb,0),(0xa6ba,0x867f,0x8431,0),(0x960d,0x7512,0x72bd,0)],
    [(0,0,0,0),(0xe9e6,0xe947,0xe947,0xf02c),(0xeb64,0xeac5,0xeac5,0xf1ad),(0xece2,0xec43,0xec43,0xf32e),(0xee60,0xd54a,0xd36e,0xf4b0),(0xd959,0xbc04,0xb9e1,0xf632),(0xc373,0xa507,0xa2d7,0),(0xafcc,0x9071,0x8e37,0),(0x9e4f,0x7e29,0x7be8,0)],
    [(0,0,0,0),(0xe2c1,0xe206,0xe206,0xe9ff),(0xe47c,0xe3c1,0xe3c1,0xebbe),(0xe637,0xe106,0xe0a4,0xed7e),(0xe496,0xc840,0xc632,0xef3f),(0xcdcb,0xb050,0xae34,0xf100),(0xb948,0x9ad2,0x98ac,0),(0xa6f8,0x87ab,0x857d,0),(0x96c6,0x76c4,0x748f,0)],
    [(0,0,0,0),(0xdc25,0xdb4e,0xdb4d,0xe458),(0xde1c,0xdd45,0xdd45,0xe655),(0xe014,0xd3ca,0xd2e7,0xe853),(0xd892,0xbc0c,0xba06,0xea52),(0xc330,0xa5a2,0xa390,0xec52),(0xb009,0x9199,0x8f7e,0),(0x9f07,0x7fd8,0x7db5,0)],
    [(0,0,0,0),(0xd60f,0xd51b,0xd51b,0xdf34),(0xd843,0xd74f,0xd74f,0xe16f),(0xda77,0xc797,0xc642,0xe3ab),(0xcd85,0xb0e4,0xaee6,0xe5e8),(0xb983,0x9bf4,0x99ec,0xe826),(0xa7af,0x8956,0x8746,0),(0x97f6,0x78f1,0x76db,0)],
    [(0,0,0,0),(0xd07e,0xcf6e,0xcf6d,0xda93),(0xd2ed,0xd1de,0xd1dd,0xdd0b),(0xd55e,0xbc65,0xbaac,0xdf85),(0xc368,0xa6be,0xa4ca,0xe201),(0xb0bf,0x933f,0x9142,0),(0xa037,0x8202,0x7ffe,0)],
    [(0,0,0,0),(0xcb70,0xca43,0xca42,0xd673),(0xce1b,0xc74c,0xc6d4,0xd929),(0xcdbb,0xb1fa,0xb019,0xdbe1),(0xba38,0x9d95,0x9bab,0xde9a),(0xa8df,0x8b7d,0x898b,0),(0x999d,0x7b99,0x79a2,0)],
    [(0,0,0,0),(0xc6e4,0xc59a,0xc599,0xd2d3),(0xc9ca,0xbcac,0xbbca,0xd5c7),(0xc41c,0xa85b,0xa683,0xd8bc),(0xb1ee,0x9562,0x9383,0xdbb3),(0xa1df,0x84a8,0x82c2,0)],
    [(0,0,0,0),(0xc2d8,0xc172,0xc170,0xcfb3),(0xc5f9,0xb302,0xb1c2,0xd2e4),(0xbb67,0x9fb5,0x9de7,0xd617),(0xaa87,0x8e20,0x8c4c,0),(0x9bbc,0x7ebc,0x7ce2,0)],
    [(0,0,0,0),(0xbf4a,0xbd88,0xbd6b,0xcd11),(0xc2a7,0xaa4b,0xa8b8,0xd080),(0xb397,0x9803,0x9640,0xd3f1),(0xa3ff,0x87c9,0x8600,0)],
    [(0,0,0,0),(0xbc3b,0xb46b,0xb3ea,0xcaed),(0xbd10,0xa253,0xa0a1,0xce9a),(0xaca9,0x9140,0x8f88,0),(0x9e52,0x8259,0x809c,0)],
    [(0,0,0,0),(0xb9a7,0xac3b,0xab63,0xc947),(0xb5ba,0x9b21,0x997a,0xcd32),(0xa697,0x8b66,0x89b9,0)],
    [(0,0,0,0),(0xb790,0xa4f6,0xa3d1,0xc81f),(0xaf43,0x94db,0x933f,0),(0xa160,0x8671,0x84d0,0)],
    [(0,0,0,0),(0xb5f3,0x9e96,0x9d2d,0xc773),(0xa9a8,0x8f7d,0x8dec,0)],
    [(0,0,0,0),(0xb256,0x98f3,0x9771,0),(0xa4e7,0x8b04,0x897e,0)],
    [(0xaf6d,0xa21e,0xa156,0),(0xad32,0x9410,0x929a,0)],
    [(0xaf03,0x9d21,0x9c19,0),(0xa8e6,0x9011,0x8ea5,0)],
    [(0xaf11,0x9900,0x97c0,0)],
    [(0xad60,0x9599,0x9448,0)]],?_⟩
  decide +kernel
lemma test44z5 : Pine.Trial 44 5 22 45 (Hazel.gate 44 5) := by
  refine ⟨0x278d0,0x11d8c,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x116d8,0xfd3c,0xfb56,0x12136),(0xfd4e,0xe249,0xe04f,0),(0xe635,0xc9f7,0xc7ed,0),(0xd171,0xb427,0xb211,0),(0xbeed,0xa0be,0x9e9e,0),(0xae94,0x8fa2,0x8d7a,0),(0xa051,0x80bd,0x7e8f,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10eef,0x10eba,0x10eba,0),(0x10f72,0xf94f,0xf7b7,0x1122a),(0xf9b2,0xdf47,0xdd67,0),(0xe32d,0xc79c,0xc5ad,0),(0xcef8,0xb26b,0xb071,0),(0xbcfd,0x9f99,0x9d96,0),(0xad27,0x8f0e,0x8d04,0),(0x9f66,0x80b3,0x7ea4,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x105e4,0x10595,0x10595,0),(0x106a8,0x10436,0x10409,0),(0x10419,0xea9d,0xe8d2,0),(0xecac,0xd1fe,0xd024,0),(0xd79a,0xbbe4,0xb9fd,0),(0xc4c9,0xa832,0xa641,0),(0xb426,0x96cf,0x94d6,0),(0xa59d,0x87a4,0x85a6,0),(0x991e,0x7a9f,0x789c,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xfceb,0xfc80,0xfc7f,0x1023b),(0xfded,0xfd82,0xfd82,0),(0xfef0,0xf54d,0xf4a0,0),(0xf69a,0xdcd3,0xdb0d,0x10549),(0xe0a7,0xc5cb,0xc3f7,0),(0xccfd,0xb135,0xaf57,0),(0xbb89,0x9ef7,0x9d11,0),(0xac36,0x8efa,0x8d0d,0),(0x9ef3,0x8129,0x7f37,0)],
    [(0,0,0,0),(0,0,0,0),(0xf402,0xf37a,0xf37a,0xfa93),(0xf543,0xf4bc,0xf4bc,0xfbd7),(0xf685,0xf5fe,0xf5fd,0xfd1c),(0xf7c7,0xe77c,0xe65f,0xfe60),(0xea20,0xd023,0xce62,0),(0xd59a,0xbaa5,0xb8d9,0),(0xc352,0xa789,0xa5b4,0),(0xb332,0x96b5,0x94d9,0),(0xa529,0x8815,0x8634,0),(0x9926,0x7b95,0x79b0,0)],
    [(0,0,0,0),(0xeb2a,0xea85,0xea85,0xf2f5),(0xeca9,0xec05,0xec04,0xf478),(0xee28,0xed84,0xed84,0xf5fb),(0xefa8,0xef04,0xef04,0xf77f),(0xf128,0xdabb,0xd93b,0xf903),(0xdea2,0xc483,0xc2ca,0),(0xcb82,0xb085,0xaec2,0),(0xba92,0x9ed8,0x9d0d,0),(0xabbf,0x8f66,0x8d95,0),(0x9ef9,0x821b,0x8046,0)],
    [(0,0,0,0),(0xe41e,0xe35d,0xe35c,0xed20),(0xe5db,0xe519,0xe519,0xeee2),(0xe797,0xe6d6,0xe6d6,0xf0a5),(0xe955,0xe4c5,0xe477,0xf268),(0xe815,0xced1,0xcd2a,0xf42b),(0xd41a,0xb9ed,0xb83b,0),(0xc257,0xa763,0xa5a9,0),(0xb2b9,0x971c,0x955c,0),(0xa52d,0x8904,0x873f,0),(0x99a5,0x7d08,0x7b3f,0)],
    [(0,0,0,0),(0xdd9c,0xdcbc,0xdcbc,0xe7d2),(0xdf95,0xdeb6,0xdeb6,0xe9d2),(0xe18f,0xe0b0,0xe0b0,0xebd3),(0xe389,0xd8a1,0xd7eb,0xedd5),(0xdd1c,0xc3c2,0xc222,0xefd7),(0xca83,0xb058,0xaeb0,0),(0xba16,0x9f3a,0x9d8a,0),(0xabc3,0x9051,0x8e9c,0),(0x9f78,0x838a,0x81d1,0)],
    [(0,0,0,0),(0xd7a0,0xd6a3,0xd6a3,0xe306),(0xd9d6,0xd8da,0xd8d9,0xe545),(0xdc0c,0xdb11,0xdb10,0xe784),(0xde43,0xcd81,0xcc70,0xe9c5),(0xd318,0xb9b9,0xb821,0xec06),(0xc1d9,0xa7bf,0xa620,0),(0xb2ba,0x9803,0x965e,0),(0xa5ab,0x8a70,0x88c6,0),(0x9a9d,0x7ef5,0x7d48,0)],
    [(0,0,0,0),(0xd22a,0xd10f,0xd10e,0xdebe),(0xd49b,0xd382,0xd381,0xe13b),(0xd70e,0xd5f5,0xd5f4,0xe3b8),(0xd982,0xc35e,0xc1fe,0xe638),(0xca02,0xb0ae,0xaf20,0xe8b8),(0xba16,0xa01b,0x9e86,0),(0xac3f,0x91b9,0x901f,0),(0xa06f,0x8576,0x83d8,0)],
    [(0,0,0,0),(0xcd37,0xcbfe,0xcbfd,0xdaf7),(0xcfe4,0xcead,0xceac,0xddb2),(0xd293,0xcc99,0xcc3b,0xe06e),(0xd294,0xba09,0xb88a,0xe32b),(0xc1d6,0xa89c,0xa717,0xe5ea),(0xb336,0x9968,0x97dd,0),(0xa6a1,0x8c58,0x8ac9,0),(0x9c0c,0x815e,0x7fcc,0)],
    [(0,0,0,0),(0xc8c6,0xc770,0xc76e,0xd7b1),(0xcbaf,0xca5a,0xca58,0xdaaa),(0xce99,0xc308,0xc255,0xdda4),(0xc9fd,0xb186,0xb010,0xe0a0),(0xba90,0xa17c,0xa001,0),(0xad35,0x939f,0x921f,0),(0xa1de,0x87dc,0x8659,0)],
    [(0,0,0,0),(0xc4d5,0xc361,0xc360,0xd4eb),(0xc7f9,0xc687,0xc685,0xd821),(0xcb20,0xba6a,0xb96e,0xdb5a),(0xc24f,0xa9f8,0xa88c,0xde95),(0xb42b,0x9b4a,0x99d9,0),(0xa810,0x8ebd,0x8d48,0),(0x9df2,0x8442,0x82ca,0)],
    [(0,0,0,0),(0xc164,0xbfd2,0xbfd0,0xd2a4),(0xc4c3,0xc333,0xc330,0xd619),(0xc825,0xb2bb,0xb17e,0xd990),(0xbb84,0xa35b,0xa1f9,0),(0xaea4,0x9601,0x949a,0),(0xa3c5,0x8abe,0x8954,0)],
    [(0,0,0,0),(0xbe70,0xbcc1,0xbcbf,0xd0db),(0xc20b,0xbb35,0xbad1,0xd48f),(0xc343,0xabd4,0xaa80,0xd844),(0xb59a,0x9daa,0x9c51,0),(0xa9f8,0x919d,0x9041,0),(0xa051,0x87a0,0x8641,0)],
    [(0,0,0,0),(0xbbfa,0xba2d,0xba2a,0xcf91),(0xbfd0,0xb40f,0xb366,0xd383),(0xbcf3,0xa5b8,0xa46e,0),(0xb08c,0x98df,0x9791,0),(0xa624,0x8e1b,0x8cca,0)],
    [(0,0,0,0),(0xba00,0xb815,0xb812,0xcec5),(0xbe11,0xadd1,0xacec,0xd2f6),(0xb782,0xa086,0x9f46,0),(0xac58,0x94f9,0x93b5,0),(0xa327,0x8b78,0x8a32,0)],
    [(0,0,0,0),(0xb881,0xb5f2,0xb5ce,0xce78),(0xbcce,0xa876,0xa75e,0),(0xb2ed,0x9c3a,0x9b04,0),(0xa8fd,0x91f3,0x90ba,0)],
    [(0,0,0,0),(0xb77d,0xb038,0xafd5,0xcea8),(0xb9e5,0xa3df,0xa2b6,0),(0xaf32,0x98d0,0x97a4,0),(0xa676,0x8fcb,0x8e9d,0)],
    [(0,0,0,0),(0xb6f3,0xab61,0xaac6,0),(0xb5c9,0xa010,0x9ef1,0),(0xac4e,0x9645,0x9524,0)],
    [(0,0,0,0),(0xb6e3,0xa768,0xa69e,0),(0xb285,0x9d22,0x9c0d,0),(0xaa3f,0x9498,0x9381,0)],
    [(0xb214,0xaed6,0xaeac,0),(0xb74d,0xa44a,0xa358,0),(0xb018,0x9b13,0x9a08,0)],
    [(0xb2bb,0xab5d,0xab00,0),(0xb652,0xa1f0,0xa0f1,0),(0xae81,0x99e1,0x98e0,0)],
    [(0xb3db,0xa8c0,0xa836,0),(0xb45d,0xa05c,0x9f66,0)],
    [(0xb575,0xa6fb,0xa64c,0),(0xb33d,0x9fa4,0x9eb9,0)],
    [(0xb788,0xa60e,0xa53f,0)],
    [(0xb876,0xa5e4,0xa50c,0)]],?_⟩
  decide +kernel
lemma test43z1 : Pine.Trial 43 1 3 44 (Hazel.gate 43 1) := by
  refine ⟨0x278d0,0x12750,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11cc9,0xf85c,0xf480,0),(0xf6ba,0xcf44,0xcb2e,0),(0xd3a4,0xa992,0xa550,0)],
    [],
    [(0,0,0,0),(0x1164c,0x11624,0x11623,0),(0x116d4,0xf75c,0xf419,0),(0xf613,0xcf77,0xcb8c,0),(0xd38b,0xaa6d,0xa659,0)],
    [(0x10b8a,0x10b4d,0x10b4d,0),(0x10c55,0x1098f,0x10946,0),(0x1082a,0xe35d,0xdfa1,0),(0xe475,0xbd03,0xb918,0),(0xc39b,0x99e3,0x95d5,0)],
    [(0x101eb,0x10199,0x10199,0),(0x102f8,0xf57f,0xf421,0x10467),(0xf5f2,0xd039,0xcc79,0x10575),(0xd3f4,0xabd3,0xa7ec,0)],
    [(0xf8e2,0xf87c,0xf87c,0),(0xfa30,0xe2b2,0xe05c,0xfbf0),(0xe4dc,0xbe5f,0xbaa0,0xfd40),(0xc487,0x9bdb,0x97fb,0)],
    [(0xf06e,0xeff3,0xeff3,0),(0xf1fc,0xd11d,0xcdea,0xf40a),(0xd4df,0xadc3,0xaa09,0xf59b)],
    [(0xe88c,0xe23d,0xe19f,0),(0xe5c7,0xc046,0xbcb3,0),(0xc5f3,0x9e5a,0x9aa7,0)],
    [(0xe139,0xd14f,0xcfca,0),(0xd64d,0xb03c,0xacae,0)],
    [(0xda73,0xc188,0xbf34,0),(0xc7e1,0xa161,0x9dda,0)],
    [(0xd439,0xb2e1,0xafd3,0)],
    [(0xca4f,0xa4ee,0xa193,0)]],?_⟩
  decide +kernel
lemma test43z2 : Pine.Trial 43 2 4 44 (Hazel.gate 43 2) := by
  refine ⟨0x278d0,0x12174,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11871,0xf65b,0xf302,0),(0xf57c,0xd0d5,0xcd4e,0),(0xd562,0xae84,0xaadb,0),(0xb7fd,0x8f3b,0x8b76,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x1118f,0x11160,0x11160,0),(0x11217,0xf497,0xf1c2,0),(0xf414,0xd033,0xccd3,0),(0xd48b,0xae8e,0xab0d,0),(0xb7b2,0x8fe5,0x8c4b,0)],
    [(0,0,0,0),(0x10735,0x106ee,0x106ee,0x1090e),(0x10800,0x104f9,0x104af,0),(0x1043d,0xe1ec,0xdeb3,0),(0xe39a,0xbf0e,0xbbb1,0),(0xc5b4,0x9f3e,0x9bc5,0),(0xaa68,0x8250,0x7ec1,0)],
    [(0,0,0,0),(0xfdfc,0xfd9d,0xfd9d,0x10068),(0xff09,0xf230,0xf0fc,0x10177),(0xf332,0xd022,0xcce9,0x10286),(0xd438,0xaf24,0xabcc,0),(0xb7e7,0x9117,0x8da7,0)],
    [(0,0,0,0),(0xf55a,0xf4e2,0xf4e2,0xf854),(0xf6a8,0xe0a2,0xde9c,0xf9a4),(0xe343,0xbf99,0xbc63,0xfaf5),(0xc5e7,0xa068,0x9d17,0),(0xab1f,0x840f,0x80ab,0)],
    [(0,0,0,0),(0xed4c,0xecba,0xecba,0xf0cf),(0xeeda,0xd045,0xcd85,0xf261),(0xd468,0xb044,0xad14,0xf3f3),(0xb89d,0x92d0,0x8f8a,0)],
    [(0,0,0,0),(0xe5ce,0xdfa0,0xdf11,0xe9d8),(0xe370,0xc0af,0xbda0,0xebab),(0xc69b,0xa21a,0x9ef2,0xed7e),(0xac55,0x8654,0x8319,0)],
    [(0,0,0,0),(0xdee0,0xcfe8,0xce97,0xe36d),(0xd51b,0xb1ee,0xaee5,0xe581),(0xb9d2,0x950f,0x91f1,0xe795)],
    [(0,0,0,0),(0xd87f,0xc151,0xbf52,0xdd8d),(0xc7d0,0xa453,0xa152,0xdfe0),(0xae09,0x891c,0x860a,0xe235)],
    [(0,0,0,0),(0xd2a8,0xb3d2,0xb138,0xd835),(0xbb87,0x97d4,0x94de,0xdac8)],
    [(0,0,0,0),(0xc986,0xa713,0xa43a,0),(0xb03b,0x8c68,0x897e,0)],
    [(0,0,0,0),(0xbdbc,0x9b1e,0x984f,0)],
    [(0xc111,0xa97d,0xa795,0),(0xb2ed,0x9039,0x8d75,0)],
    [(0xbd18,0x9ea9,0x9c3e,0)],
    [(0xb61f,0x948c,0x91ef,0)]],?_⟩
  decide +kernel
lemma test43z3 : Pine.Trial 43 3 8 44 (Hazel.gate 43 3) := by
  refine ⟨0x278d0,0x11e54,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1163d,0xf6b8,0xf3de,0),(0xf65b,0xd4af,0xd1b1,0),(0xd936,0xb5b0,0xb296,0),(0xbead,0x9990,0x9661,0),(0xa6a2,0x8029,0x7cea,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10ef0,0x10ebd,0x10ebd,0),(0x10f79,0xf42e,0xf1c5,0),(0xf42b,0xd337,0xd05c,0),(0xd79c,0xb4e6,0xb1f1,0),(0xbda3,0x996a,0x9661,0),(0xa621,0x809e,0x7d86,0)],
    [(0,0,0,0),(0,0,0,0),(0x104f8,0x104ac,0x104ab,0),(0x105c4,0x102c0,0x1027c,0),(0x10269,0xe2cc,0xe010,0),(0xe4cf,0xc358,0xc081,0),(0xc9d8,0xa6c9,0xa3dc,0),(0xb163,0x8cf7,0x89f9,0),(0x9b55,0x75c0,0x72b5,0)],
    [(0,0,0,0),(0xfb15,0xfaad,0xfaad,0xfe87),(0xfc22,0xfbbb,0xfbba,0xff96),(0xfd30,0xf136,0xf02e,0x100a5),(0xf283,0xd252,0xcf99,0),(0xd688,0xb4aa,0xb1d9,0),(0xbd1b,0x99cd,0x96ea,0),(0xa620,0x8198,0x7ea7,0)],
    [(0,0,0,0),(0xf293,0xf210,0xf210,0xf6d2),(0xf3e2,0xf35f,0xf35f,0xf823),(0xf531,0xe0df,0xdf28,0xf975),(0xe3b5,0xc30f,0xc05b,0xfac7),(0xc94b,0xa722,0xa45a,0),(0xb15f,0x8dea,0x8b12,0),(0x9bd4,0x7744,0x7460,0)],
    [(0,0,0,0),(0xeaa5,0xea07,0xea06,0xefad),(0xec35,0xeb97,0xeb96,0xf140),(0xedc5,0xd1b1,0xcf60,0xf2d3),(0xd5f7,0xb4f9,0xb24c,0xf467),(0xbd14,0x9ab8,0x97fa,0),(0xa69e,0x8317,0x804b,0)],
    [(0,0,0,0),(0xe349,0xe28f,0xe28e,0xe915),(0xe518,0xdf48,0xdecd,0xeaea),(0xe31f,0xc354,0xc0c3,0xecbe),(0xc941,0xa805,0xa561,0xee94),(0xb1db,0x8f62,0x8caf,0),(0x9cd1,0x794b,0x768d,0)],
    [(0,0,0,0),(0xdc7c,0xdba6,0xdba5,0xe309),(0xde8b,0xd0bf,0xcfa3,0xe51e),(0xd5e9,0xb5d3,0xb349,0xe734),(0xbd8e,0x9c2a,0x9990,0xe94b),(0xa79a,0x8519,0x8273,0)],
    [(0,0,0,0),(0xd63c,0xd549,0xd549,0xdd88),(0xd88a,0xc351,0xc1a5,0xdfdd),(0xc9b9,0xa970,0xa6ef,0xe234),(0xb2d6,0x9160,0x8ed1,0xe48b),(0x9e4b,0x7bd5,0x793c,0)],
    [(0,0,0,0),(0xd086,0xcf78,0xcf77,0xd88f),(0xd313,0xb6f6,0xb4ca,0xdb25),(0xbe88,0x9e23,0x9bac,0xddbc),(0xa914,0x879f,0x851d,0xe054)],
    [(0,0,0,0),(0xcb5b,0xc3a6,0xc30e,0xd41d),(0xcab3,0xab63,0xa904,0xd6f3),(0xb451,0x93e2,0x9177,0xd9cb),(0xa042,0x7ee0,0x7c6b,0)],
    [(0,0,0,0),(0xc6b6,0xb7e3,0xb6c5,0xd032),(0xc003,0xa0a1,0x9e4d,0xd348),(0xab0d,0x8aa8,0x8849,0xd660)],
    [(0,0,0,0),(0xc298,0xad28,0xab92,0xcccc),(0xb64b,0x96e9,0x94a0,0xd023),(0xa2b8,0x826e,0x801c,0)],
    [(0,0,0,0),(0xbefe,0xa36c,0xa16e,0xc9eb),(0xad84,0x8e34,0x8bf8,0xcd82)],
    [(0,0,0,0),(0xb8c4,0x9a73,0x984c,0),(0xa5ab,0x867d,0x844d,0)],
    [(0,0,0,0),(0xb07b,0x9243,0x9028,0)],
    [(0xb306,0x9de6,0x9c70,0),(0xa91d,0x8b0d,0x88ff,0)],
    [(0xb137,0x96a4,0x94d6,0)],
    [(0xad0e,0x9020,0x8e32,0)]],?_⟩
  decide +kernel
lemma test43z4 : Pine.Trial 43 4 11 44 (Hazel.gate 43 4) := by
  refine ⟨0x278d0,0x11d8c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11631,0xf96d,0xf70b,0),(0xf95b,0xdad0,0xd853,0),(0xdf2a,0xbf17,0xbc84,0),(0xc77e,0xa61a,0xa377,0),(0xb23c,0x8fb9,0x8d08,0),(0x9f4a,0x7bd4,0x7919,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10e73,0x10e3e,0x10e3e,0),(0x10efd,0xf61a,0xf418,0),(0xf660,0xd881,0xd622,0),(0xdcc8,0xbd76,0xbb04,0),(0xc5af,0xa520,0xa29e,0),(0xb0fa,0x8f5b,0x8cce,0),(0x9e90,0x7c0c,0x7975,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x104db,0x1048a,0x1048a,0),(0x105a7,0x102dc,0x102a3,0),(0x102b3,0xe5f8,0xe3b4,0),(0xe81e,0xc9de,0xc785,0),(0xd013,0xb085,0xae1b,0),(0xba77,0x99cb,0x9754,0),(0xa72e,0x8590,0x830f,0),(0x9624,0x73ba,0x7131,0)],
    [(0,0,0,0),(0,0,0,0),(0xfb55,0xfae8,0xfae8,0xffd5),(0xfc63,0xfbf6,0xfbf6,0x100e6),(0xfd72,0xf288,0xf1ad,0),(0xf3ee,0xd6c5,0xd485,0),(0xdaec,0xbc65,0xba13,0),(0xc464,0xa4b0,0xa250,0),(0xb039,0x8f86,0x8d1a,0),(0x9e55,0x7cc9,0x7a55,0)],
    [(0,0,0,0),(0xf1e1,0xf157,0xf157,0xf76f),(0xf331,0xf2a8,0xf2a7,0xf8c2),(0xf481,0xf3f8,0xf3f8,0xfa15),(0xf5d2,0xe361,0xe1f7,0xfb68),(0xe63c,0xc8c1,0xc687,0),(0xcec3,0xb00c,0xadc3,0),(0xb9b2,0x99ee,0x9798,0),(0xa6f1,0x8648,0x83e9,0),(0x9669,0x74ff,0x7299,0)],
    [(0,0,0,0),(0xea11,0xe96a,0xe969,0xf0a8),(0xeba1,0xeafb,0xeafa,0xf23c),(0xed32,0xec8c,0xec8c,0xf3d2),(0xeec4,0xd55d,0xd375,0xf567),(0xd997,0xbbe2,0xb9af,0xf6fd),(0xc39b,0xa4cb,0xa28b,0),(0xaff9,0x9037,0x8ded,0),(0x9e98,0x7e0a,0x7bb8,0)],
    [(0,0,0,0),(0xe2d2,0xe20d,0xe20d,0xea6e),(0xe4a3,0xe3df,0xe3de,0xec44),(0xe674,0xe12f,0xe0ca,0xee1b),(0xe4e1,0xc833,0xc617,0xeff2),(0xcdf6,0xb01e,0xadf4,0xf1ca),(0xb96f,0x9a98,0x9863,0),(0xa732,0x8783,0x8546,0),(0x972b,0x76c7,0x7483,0)],
    [(0,0,0,0),(0xdc22,0xdb40,0xdb40,0xe4c0),(0xde33,0xdd51,0xdd51,0xe6d7),(0xe044,0xd3d0,0xd2e7,0xe8ef),(0xd8c5,0xbbea,0xb9d7,0xeb08),(0xc355,0xa56d,0xa34e,0xed22),(0xb038,0x916d,0x8f44,0),(0x9f5a,0x7fce,0x7d9d,0)],
    [(0,0,0,0),(0xd600,0xd500,0xd4ff,0xdf9c),(0xd850,0xd750,0xd750,0xe1f4),(0xdaa0,0xc786,0xc628,0xe44e),(0xcdad,0xb0b9,0xaeaf,0xe6a8),(0xb9ac,0x9bc8,0x99b4,0),(0xa7f3,0x8943,0x8726,0),(0x986b,0x7910,0x76ed,0)],
    [(0,0,0,0),(0xd069,0xcf4b,0xcf4a,0xdb00),(0xd2f8,0xd1da,0xd1d9,0xdd9a),(0xd587,0xbc49,0xba85,0xe034),(0xc390,0xa698,0xa498,0xe2d0),(0xb0f8,0x9328,0x911f,0),(0xa099,0x8214,0x8004,0)],
    [(0,0,0,0),(0xcb5c,0xca20,0xca1f,0xd6ed),(0xce29,0xc73d,0xc6c2,0xd9c7),(0xcde6,0xb1dd,0xaff1,0xdca2),(0xba6a,0x9d7f,0x9b89,0xdf7f),(0xa932,0x8b86,0x8989,0),(0x9a28,0x7bda,0x79d7,0)],
    [(0,0,0,0),(0xc6d6,0xc57c,0xc57b,0xd360),(0xc9e1,0xbc99,0xbbb2,0xd67b),(0xc44d,0xa849,0xa667,0xd997),(0xb236,0x9567,0x937d,0),(0xa256,0x84dc,0x82ec,0)],
    [(0,0,0,0),(0xc2d7,0xc15e,0xc15d,0xd059),(0xc620,0xb2f8,0xb1b1,0xd3b4),(0xbba9,0x9fba,0x9de3,0xd711),(0xaaef,0x8e4b,0x8c6d,0),(0x9c61,0x7f25,0x7d42,0)],
    [(0,0,0,0),(0xbf5c,0xbd87,0xbd68,0xcdd7),(0xc2e4,0xaa54,0xa8b9,0xd173),(0xb3f5,0x982a,0x965e,0xd511),(0xa491,0x8825,0x8654,0)],
    [(0,0,0,0),(0xbc65,0xb479,0xb3f5,0xcbd9),(0xbd67,0xa279,0xa0c0,0xcfb6),(0xad2c,0x9193,0x8fd3,0),(0x9f19,0x82f1,0x812c,0)],
    [(0,0,0,0),(0xb9f1,0xac64,0xab87,0xca5f),(0xb632,0x9b6f,0x99c1,0),(0xa74b,0x8bf0,0x8a3d,0)],
    [(0,0,0,0),(0xb7ff,0xa543,0xa419,0xc969),(0xafe7,0x955c,0x93ba,0),(0xa24f,0x873e,0x8597,0)],
    [(0,0,0,0),(0xb68d,0x9f13,0x9da4,0),(0xaa83,0x903c,0x8ea6,0)],
    [(0,0,0,0),(0xb322,0x99a8,0x9822,0),(0xa603,0x8c0b,0x8a81,0)],
    [(0xb032,0xa2ce,0xa203,0),(0xae3a,0x950a,0x9390,0)],
    [(0xb002,0x9e11,0x9d06,0),(0xaa36,0x9159,0x8feb,0)],
    [(0xb050,0x9a3a,0x98f9,0)],
    [(0xaee9,0x9729,0x95d5,0)]],?_⟩
  decide +kernel
lemma test43z5 : Pine.Trial 43 5 21 44 (Hazel.gate 43 5) := by
  refine ⟨0x278d0,0x11eb8,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11852,0xfe78,0xfc85,0x122d1),(0xfe88,0xe33b,0xe134,0),(0xe74b,0xcabf,0xc8a8,0),(0xd27f,0xb4e3,0xb2bf,0),(0xc00d,0xa189,0x9f5b,0),(0xafdf,0x9097,0x8e61,0),(0xa1e0,0x81f6,0x7fba,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11020,0x10fe9,0x10fe9,0),(0x110aa,0xfa56,0xf8b5,0x11387),(0xfabb,0xe00f,0xde24,0),(0xe41a,0xc843,0xc649,0),(0xcfe5,0xb30f,0xb109,0),(0xbe03,0xa054,0x9e45,0),(0xae5f,0x8ffa,0x8de4,0),(0xa0e7,0x81eb,0x7fcf,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x106e3,0x1068f,0x1068f,0),(0x107b0,0x10546,0x10519,0),(0x10523,0xeb6e,0xe998,0),(0xed91,0xd2a3,0xd0be,0),(0xd874,0xbc7b,0xba89,0),(0xc5b4,0xa8d6,0xa6da,0),(0xb539,0x979b,0x9598,0),(0xa6f2,0x88b3,0x86a9,0),(0x9acb,0x7c08,0x79fa,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xfdb7,0xfd47,0xfd46,0x1034e),(0xfec7,0xfe57,0xfe57,0),(0xffd7,0xf623,0xf573,0),(0xf77b,0xdd7a,0xdbaa,0x10685),(0xe173,0xc65a,0xc47c,0),(0xcdd0,0xb1c8,0xafdf,0),(0xbc7c,0x9fa9,0x9db8,0),(0xad62,0x8fe4,0x8ded,0),(0xa06f,0x8265,0x8068,0)],
    [(0,0,0,0),(0,0,0,0),(0xf49d,0xf40f,0xf40e,0xfb86),(0xf5ef,0xf561,0xf560,0xfcda),(0xf741,0xf6b3,0xf6b3,0xfe30),(0xf893,0xe827,0xe704,0),(0xeae3,0xd0ae,0xcee4,0),(0xd65a,0xbb2b,0xb955,0),(0xc429,0xa824,0xa645,0),(0xb439,0x9780,0x959a,0),(0xa677,0x8928,0x873d,0),(0x9ad3,0x7d0a,0x7b1a,0)],
    [(0,0,0,0),(0xeb95,0xeae8,0xeae7,0xf3c6),(0xed27,0xec7b,0xec7a,0xf55d),(0xeeba,0xee0e,0xee0d,0xf6f5),(0xf04d,0xefa1,0xefa1,0xf88d),(0xf1e1,0xdb47,0xd9c0,0xfa25),(0xdf53,0xc500,0xc33e,0),(0xcc41,0xb10e,0xaf42,0),(0xbb78,0x9f87,0x9db4,0),(0xace4,0x9055,0x8e7b,0),(0xa075,0x8362,0x8184,0)],
    [(0,0,0,0),(0xe470,0xe3a4,0xe3a4,0xede9),(0xe643,0xe578,0xe577,0xefc2),(0xe816,0xe74c,0xe74b,0xf19c),(0xe9ea,0xe552,0xe503,0xf376),(0xe8bd,0xcf4a,0xcd9b,0xf551),(0xd4c6,0xba68,0xb8af,0),(0xc321,0xa7fb,0xa63a,0),(0xb3b9,0x97eb,0x9623,0),(0xa67b,0x8a22,0x8855,0),(0x9b58,0x7e8e,0x7cbd,0)],
    [(0,0,0,0),(0xdddb,0xdcf1,0xdcf0,0xe897),(0xdfee,0xdf04,0xdf03,0xeab2),(0xe201,0xe118,0xe117,0xecce),(0xe416,0xd917,0xd85e,0xeeea),(0xddba,0xc435,0xc28e,0xf107),(0xcb36,0xb0de,0xaf2e,0),(0xbaf6,0x9fed,0x9e36,0),(0xace7,0x914b,0x8f8e,0),(0xa0fa,0x84e3,0x8323,0)],
    [(0,0,0,0),(0xd7d4,0xd6ca,0xd6ca,0xe3d0),(0xda26,0xd91d,0xd91d,0xe62d),(0xdc79,0xdb71,0xdb71,0xe88a),(0xdecd,0xcded,0xccd8,0xeae8),(0xd3b7,0xba31,0xb893,0xed47),(0xc29c,0xa85b,0xa6b6,0),(0xb3ba,0x98dd,0x9731,0),(0xa6ff,0x8ba0,0x89f0,0),(0x9c5c,0x8094,0x7ee0,0)],
    [(0,0,0,0),(0xd258,0xd130,0xd12f,0xdf92),(0xd4ea,0xd3c2,0xd3c1,0xe230),(0xd77c,0xd655,0xd654,0xe4cf),(0xda10,0xc3cc,0xc267,0xe76f),(0xcaad,0xb138,0xafa3,0xea10),(0xbaf5,0xa0da,0x9f3f,0),(0xad6a,0x92c5,0x9125,0),(0xa1fd,0x86e7,0x8543,0)],
    [(0,0,0,0),(0xcd67,0xcc1f,0xcc1e,0xdbdc),(0xd037,0xcef0,0xceef,0xdebb),(0xd309,0xcd00,0xcca0,0xe19c),(0xd32c,0xba84,0xb901,0xe47e),(0xc299,0xa943,0xa7b8,0),(0xb43b,0x9a53,0x98c3,0),(0xa802,0x8da1,0x8c0d,0),(0x9ddd,0x831b,0x8184,0)],
    [(0,0,0,0),(0xc8fe,0xc796,0xc795,0xd8ae),(0xcc0c,0xcaa6,0xcaa5,0xdbce),(0xcf1d,0xc378,0xc2c3,0xdef0),(0xcaa8,0xb21a,0xb0a0,0xe214),(0xbb75,0xa24c,0xa0cc,0),(0xae6c,0x94c2,0x933e,0),(0xa37e,0x896c,0x87e4,0)],
    [(0,0,0,0),(0xc51b,0xc395,0xc393,0xd605),(0xc868,0xc6e3,0xc6e1,0xd967),(0xcbb7,0xbaef,0xb9f0,0xdcca),(0xc318,0xaab0,0xa941,0xe030),(0xb53d,0x9c4d,0x9ad8,0),(0xa983,0x9024,0x8eab,0),(0x9fdd,0x8624,0x84a8,0)],
    [(0,0,0,0),(0xc1be,0xc018,0xc016,0xd3e3),(0xc549,0xc3a5,0xc3a3,0xd786),(0xc8d7,0xb360,0xb220,0xdb2b),(0xbc76,0xa442,0xa2dd,0),(0xafed,0x9743,0x95d9,0),(0xa57e,0x8c73,0x8b06,0)],
    [(0,0,0,0),(0xbee5,0xbd20,0xbd1e,0xd245),(0xc2af,0xbbca,0xbb65,0xd62a),(0xc418,0xaca3,0xab4d,0xda11),(0xb6be,0x9ecb,0x9d71,0),(0xab83,0x9329,0x91cb,0),(0xa25a,0x89ad,0x884c,0)],
    [(0,0,0,0),(0xbc8f,0xbaab,0xbaa9,0xd12c),(0xc097,0xb4cb,0xb421,0xd553),(0xbdf7,0xa6bd,0xa572,0),(0xb1ee,0x9a46,0x98f6,0),(0xa7fc,0x8ffb,0x8ea9,0)],
    [(0,0,0,0),(0xbabb,0xb8b8,0xb8b6,0xd098),(0xbf02,0xaebe,0xadd9,0xd501),(0xb8c0,0xa1cc,0xa08b,0),(0xae03,0x96af,0x956b,0),(0xa556,0x8db7,0x8c70,0)],
    [(0,0,0,0),(0xb969,0xb6cc,0xb6a8,0xd089),(0xbdef,0xa9a0,0xa887,0),(0xb46f,0x9dcb,0x9c95,0),(0xaaf9,0x9404,0x92cb,0)],
    [(0,0,0,0),(0xb898,0xb14b,0xb0e7,0),(0xbb41,0xa54f,0xa427,0),(0xb101,0x9ab7,0x998c,0),(0xa8d0,0x9241,0x9114,0)],
    [(0,0,0,0),(0xb847,0xacb6,0xac1c,0),(0xb76f,0xa1d2,0xa0b4,0),(0xae76,0x988e,0x976e,0)],
    [(0,0,0,0),(0xb876,0xa90a,0xa841,0),(0xb480,0x9f41,0x9e2e,0),(0xacca,0x974d,0x9637,0)],
    [(0xb3a8,0xb05e,0xb033,0),(0xb926,0xa645,0xa554,0),(0xb272,0x9d9a,0x9c91,0)],
    [(0xb497,0xad39,0xacdc,0),(0xb87f,0xa44d,0xa350,0),(0xb145,0x9cda,0x9bdb,0)],
    [(0xb605,0xaaf9,0xaa71,0),(0xb6ef,0xa327,0xa234,0)],
    [(0xb7f4,0xa99d,0xa8f0,0),(0xb640,0xa2e8,0xa200,0)],
    [(0xba62,0xa923,0xa858,0)],
    [(0xbbbd,0xa978,0xa8a5,0)]],?_⟩
  decide +kernel
lemma test42z1 : Pine.Trial 42 1 3 43 (Hazel.gate 42 1) := by
  refine ⟨0x278d0,0x1287c,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11dc9,0xf894,0xf48a,0),(0xf6df,0xce7d,0xca35,0),(0xd315,0xa7fb,0xa383,0)],
    [],
    [(0,0,0,0),(0x11718,0x116ed,0x116ed,0),(0x117a7,0xf786,0xf41c,0),(0xf630,0xceb2,0xca99,0),(0xd2fb,0xa8e2,0xa49b,0)],
    [(0x10c0f,0x10bcf,0x10bcf,0),(0x10ce5,0x10a1c,0x109d0,0),(0x108a8,0xe30f,0xdf27,0),(0xe438,0xbbdc,0xb7c2,0),(0xc2c5,0x980e,0x93cf,0)],
    [(0x10238,0x101e2,0x101e2,0),(0x10353,0xf592,0xf424,0x104d5),(0xf60d,0xcf7e,0xcb93,0x105f1),(0xd36a,0xaa5a,0xa645,0)],
    [(0xf8ff,0xf894,0xf894,0),(0xfa5f,0xe25d,0xdfeb,0xfc35),(0xe4a4,0xbd4a,0xb960,0xfd97),(0xc3bd,0x9a20,0x9612,0)],
    [(0xf063,0xefe1,0xefe1,0),(0xf205,0xd06f,0xcd17,0xf42e),(0xd461,0xac64,0xa87f,0xf5d3)],
    [(0xe85f,0xe1e5,0xe140,0),(0xe59a,0xbf4b,0xbb8f,0),(0xc53c,0x9cc1,0x98e3,0)],
    [(0xe0f2,0xd0a7,0xcf10,0),(0xd5e1,0xaefe,0xab48,0)],
    [(0xda19,0xc0a1,0xbe32,0),(0xc743,0x9fef,0x9c42,0)],
    [(0xd3d3,0xb1c7,0xae98,0)],
    [(0xc9d1,0xa3ac,0xa02d,0)]],?_⟩
  decide +kernel
lemma test42z2 : Pine.Trial 42 2 4 43 (Hazel.gate 42 2) := by
  refine ⟨0x278d0,0x122a0,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1196a,0xf6aa,0xf32c,0),(0xf5c2,0xd054,0xcca6,0),(0xd518,0xad5e,0xa98b,0),(0xb745,0x8d95,0x89a6,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x1124f,0x1121d,0x1121d,0),(0x112de,0xf4ce,0xf1db,0),(0xf447,0xcfa9,0xcc25,0),(0xd437,0xad68,0xa9c1,0),(0xb6f6,0x8e49,0x8a87,0)],
    [(0,0,0,0),(0x107b2,0x10768,0x10768,0x109a5),(0x10888,0x1057c,0x1052f,0),(0x104b9,0xe1bb,0xde5f,0),(0xe380,0xbe33,0xbab1,0),(0xc526,0x9dde,0x9a3f,0),(0xa987,0x808f,0x7cd9,0)],
    [(0,0,0,0),(0xfe47,0xfde2,0xfde2,0x100d3),(0xff62,0xf24a,0xf108,0x101f0),(0xf359,0xcf97,0xcc3c,0x1030c),(0xd3e0,0xae06,0xaa8a,0),(0xb72e,0x8f8b,0x8bf7,0)],
    [(0,0,0,0),(0xf579,0xf4fb,0xf4fb,0xf89b),(0xf6d9,0xe063,0xde48,0xf9fd),(0xe325,0xbec4,0xbb6c,0xfb5f),(0xc55c,0x9f17,0x9ba4,0),(0xaa47,0x8266,0x7edd,0)],
    [(0,0,0,0),(0xed47,0xecae,0xecae,0xf0f9),(0xeeea,0xcfbc,0xcce0,0xf2a0),(0xd412,0xaf35,0xabe4,0xf447),(0xb7ed,0x915b,0x8df3,0)],
    [(0,0,0,0),(0xe5ad,0xdf58,0xdec3,0xe9ec),(0xe354,0xbfe9,0xbcbb,0xebd7),(0xc619,0xa0e0,0x9d98,0xedc3),(0xab8c,0x84c8,0x816c,0)],
    [(0,0,0,0),(0xdeaa,0xcf60,0xce01,0xe372),(0xd4ce,0xb0f6,0xadcf,0xe5a1),(0xb932,0x93b9,0x907c,0xe7d1)],
    [(0,0,0,0),(0xd83a,0xc097,0xbe84,0xdd8a),(0xc75e,0xa337,0xa019,0xdffc),(0xad56,0x87b6,0x8486,0xe270)],
    [(0,0,0,0),(0xd25c,0xb2f5,0xb042,0xd831),(0xbafe,0x96a2,0x9390,0xdae7)],
    [(0,0,0,0),(0xc92b,0xa61c,0xa328,0),(0xafa6,0x8b2e,0x8828,0)],
    [(0,0,0,0),(0xbd50,0x9a17,0x972f,0)],
    [(0xc0ac,0xa8aa,0xa6b0,0),(0xb27b,0x8f30,0x8c54,0)],
    [(0xbcc3,0x9dd2,0x9b53,0)],
    [(0xb5d6,0x93bd,0x910a,0)]],?_⟩
  decide +kernel
lemma test42z3 : Pine.Trial 42 3 7 43 (Hazel.gate 42 3) := by
  refine ⟨0x278d0,0x11f80,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1174d,0xf73f,0xf449,0),(0xf6dd,0xd494,0xd179,0),(0xd94e,0xb51a,0xb1e1,0),(0xbe7a,0x98a3,0x9554,0),(0xa641,0x7f06,0x7ba6,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10fc0,0x10f8b,0x10f8b,0),(0x11050,0xf492,0xf213,0),(0xf491,0xd308,0xd012,0),(0xd79f,0xb446,0xb134,0),(0xbd62,0x987b,0x9555,0),(0xa5ba,0x7f81,0x7c4b,0)],
    [(0,0,0,0),(0,0,0,0),(0x1058b,0x1053a,0x1053a,0),(0x10661,0x1035a,0x10314,0),(0x102fe,0xe2d9,0xe004,0),(0xe4f6,0xc2e7,0xbff5,0),(0xc9af,0xa5fc,0xa2f4,0),(0xb109,0x8bf1,0x88d7,0),(0x9ae6,0x749e,0x7177,0)],
    [(0,0,0,0),(0xfb6b,0xfafe,0xfafd,0xff0b),(0xfc86,0xfc19,0xfc19,0x10028),(0xfda2,0xf176,0xf065,0x10146),(0xf2d3,0xd216,0xcf44,0),(0xd67c,0xb406,0xb11b,0),(0xbcd3,0x98e3,0x95e5,0),(0xa5b9,0x8088,0x7d7b,0)],
    [(0,0,0,0),(0xf2bf,0xf235,0xf235,0xf737),(0xf41f,0xf396,0xf395,0xf89a),(0xf57f,0xe0d6,0xdf10,0xf9fd),(0xe3cd,0xc29a,0xbfce,0xfb60),(0xc91c,0xa65b,0xa379,0),(0xb105,0x8cf0,0x89fe,0),(0x9b6b,0x7637,0x7339,0)],
    [(0,0,0,0),(0xeaae,0xea08,0xea08,0xeff9),(0xec53,0xebac,0xebac,0xf1a1),(0xedf7,0xd16d,0xcf08,0xf34a),(0xd5e4,0xb459,0xb195,0xf4f2),(0xbccc,0x99db,0x9704,0),(0xa63d,0x821b,0x7f36,0)],
    [(0,0,0,0),(0xe337,0xe273,0xe273,0xe950),(0xe51e,0xdf2f,0xdeb0,0xeb3d),(0xe32f,0xc2e2,0xc03b,0xed2a),(0xc911,0xa749,0xa48e,0xef18),(0xb187,0x8e7d,0x8bb2,0),(0x9c75,0x7859,0x7583,0)],
    [(0,0,0,0),(0xdc56,0xdb75,0xdb74,0xe33a),(0xde80,0xd075,0xcf4f,0xe56b),(0xd5d6,0xb53f,0xb2a0,0xe79c),(0xbd4c,0x9b60,0x98b0,0xe9cf),(0xa746,0x8438,0x817b,0)],
    [(0,0,0,0),(0xd609,0xd50a,0xd509,0xddb5),(0xd875,0xc2e4,0xc129,0xe02a),(0xc98f,0xa8c7,0xa632,0xe29f),(0xb28f,0x9095,0x8df1,0xe516),(0x9e02,0x7b04,0x7856,0)],
    [(0,0,0,0),(0xd04e,0xcf31,0xcf30,0xd8c0),(0xd2fc,0xb672,0xb435,0xdb78),(0xbe54,0x9d73,0x9ae9,0xde32),(0xa8d3,0x86e0,0x8449,0)],
    [(0,0,0,0),(0xcb22,0xc343,0xc2a6,0xd459),(0xca95,0xaad4,0xa864,0xd754),(0xb41d,0x9339,0x90bb,0xda52),(0xa013,0x7e38,0x7bb0,0)],
    [(0,0,0,0),(0xc685,0xb772,0xb64b,0xd07f),(0xbfe2,0xa012,0x9dad,0xd3be),(0xaae6,0x8a11,0x87a0,0xd6ff)],
    [(0,0,0,0),(0xc275,0xacb5,0xab14,0xcd31),(0xb631,0x9667,0x940e,0xd0b4),(0xa2a9,0x81f4,0x7f92,0)],
    [(0,0,0,0),(0xbef0,0xa304,0xa0f8,0xca6e),(0xad7e,0x8dcb,0x8b80,0xce35)],
    [(0,0,0,0),(0xb8cb,0x9a20,0x97eb,0),(0xa5c3,0x8639,0x83fb,0)],
    [(0,0,0,0),(0xb09b,0x920f,0x8fe7,0)],
    [(0xb325,0x9dc6,0x9c46,0),(0xa962,0x8b05,0x88eb,0)],
    [(0xb180,0x96ac,0x94d4,0)],
    [(0xad86,0x905b,0x8e63,0)]],?_⟩
  decide +kernel
lemma test42z4 : Pine.Trial 42 4 11 43 (Hazel.gate 42 4) := by
  refine ⟨0x278d0,0x11eb8,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11775,0xfa4e,0xf7d8,0),(0xfa3a,0xdb3c,0xd8aa,0),(0xdfc2,0xbf32,0xbc89,0),(0xc7ef,0xa606,0xa34c,0),(0xb2a2,0x8f95,0x8ccd,0),(0x9fc1,0x7bbd,0x78eb,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10f71,0x10f3a,0x10f3a,0),(0x11002,0xf6cc,0xf4bb,0),(0xf716,0xd8cc,0xd65b,0),(0xdd40,0xbd7b,0xbaf5,0),(0xc608,0xa4fe,0xa268,0),(0xb14f,0x8f32,0x8c90,0),(0x9efd,0x7bf8,0x794c,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1059f,0x1054a,0x1054a,0),(0x10676,0x103ad,0x10373,0),(0x10380,0xe664,0xe40e,0x10aeb),(0xe8a2,0xc9f7,0xc78c,0),(0xd06d,0xb06d,0xadf0,0),(0xbac3,0x99a0,0x9715,0),(0xa788,0x8570,0x82db,0),(0x96a6,0x73c0,0x7123,0)],
    [(0,0,0,0),(0,0,0,0),(0xfbe1,0xfb6e,0xfb6e,0x1009f),(0xfcfe,0xfc8b,0xfc8b,0x101bd),(0xfe1b,0xf310,0xf22e,0),(0xf483,0xd6f8,0xd4a7,0),(0xdb4c,0xbc5b,0xb9f7,0),(0xc4ab,0xa488,0xa216,0),(0xb085,0x8f5e,0x8ce0,0),(0x9ebf,0x7cbe,0x7a37,0)],
    [(0,0,0,0),(0xf236,0xf1a5,0xf1a5,0xf80f),(0xf397,0xf307,0xf306,0xf973),(0xf4f9,0xf469,0xf468,0xfad8),(0xf65b,0xe3ae,0xe239,0xfc3d),(0xe6a7,0xc8ca,0xc680,0),(0xcf0b,0xafed,0xad92,0),(0xb9f4,0x99c4,0x975d,0),(0xa747,0x8630,0x83c0,0),(0x96ee,0x7516,0x729e,0)],
    [(0,0,0,0),(0xea44,0xe994,0xe994,0xf134),(0xebe9,0xeb3a,0xeb3a,0xf2dd),(0xed8f,0xece0,0xece0,0xf488),(0xef36,0xd57e,0xd388,0xf633),(0xd9e4,0xbbd0,0xb98e,0),(0xc3d8,0xa4a4,0xa254,0),(0xb041,0x9018,0x8dbe,0),(0x9f06,0x7e0f,0x7bad,0)],
    [(0,0,0,0),(0xe2eb,0xe21c,0xe21c,0xeaed),(0xe4d4,0xe405,0xe405,0xecdc),(0xe6bd,0xe164,0xe0fd,0xeecb),(0xe539,0xc834,0xc60a,0xf0bc),(0xce34,0xafff,0xadc7,0xf2ac),(0xb9ad,0x9a77,0x9833,0),(0xa78c,0x877c,0x852f,0),(0x97ba,0x76f5,0x74a1,0)],
    [(0,0,0,0),(0xdc28,0xdb3b,0xdb3a,0xe539),(0xde54,0xdd67,0xdd66,0xe76d),(0xe081,0xd3e2,0xd2f3,0xe9a1),(0xd908,0xbbd9,0xb9b8,0xebd6),(0xc38e,0xa54f,0xa321,0),(0xb084,0x915e,0x8f27,0),(0x9fd1,0x7fea,0x7dab,0)],
    [(0,0,0,0),(0xd5fa,0xd4ed,0xd4ec,0xe016),(0xd869,0xd75c,0xd75b,0xe28e),(0xdad8,0xc783,0xc61c,0xe507),(0xcde6,0xb0a2,0xae8b,0xe781),(0xb9ee,0x9bb7,0x9995,0),(0xa856,0x8953,0x8729,0),(0x990a,0x795c,0x772c,0)],
    [(0,0,0,0),(0xd05f,0xcf32,0xcf31,0xdb83),(0xd30f,0xd1e3,0xd1e2,0xde3f),(0xd5c0,0xbc3e,0xba6f,0xe0fd),(0xc3cd,0xa689,0xa47c,0xe3bc),(0xb14d,0x9330,0x911b,0),(0xa121,0x824e,0x8032,0)],
    [(0,0,0,0),(0xcb53,0xca07,0xca06,0xd77f),(0xce45,0xc73d,0xc6be,0xda7f),(0xce22,0xb1d5,0xafdf,0xdd81),(0xbab6,0x9d84,0x9b83,0xe085),(0xa9a6,0x8bb3,0x89ab,0),(0x9ade,0x7c4b,0x7a3d,0)],
    [(0,0,0,0),(0xc6d6,0xc56a,0xc569,0xd408),(0xca0a,0xbc99,0xbbac,0xd74c),(0xc493,0xa850,0xa664,0xda93),(0xb29c,0x958d,0x9399,0),(0xa2f5,0x853b,0x8340,0)],
    [(0,0,0,0),(0xc2e6,0xc15b,0xc159,0xd11e),(0xc65b,0xb303,0xb1b6,0xd4a6),(0xbc04,0x9fdc,0x9dfc,0xd831),(0xab7b,0x8e9d,0x8cb6,0),(0x9d35,0x7fc1,0x7dd5,0)],
    [(0,0,0,0),(0xbf82,0xbd9a,0xbd7a,0xcebf),(0xc338,0xaa77,0xa8d5,0xd28c),(0xb471,0x9873,0x96a0,0),(0xa54d,0x88b0,0x86d6,0)],
    [(0,0,0,0),(0xbca8,0xb49f,0xb418,0xccec),(0xbdda,0xa2c0,0xa0ff,0xd0fe),(0xadd4,0x9210,0x9049,0),(0xa011,0x83bf,0x81f3,0)],
    [(0,0,0,0),(0xba57,0xaca9,0xabc9,0xcba4),(0xb6cc,0x9be4,0x9a30,0),(0xa82b,0x8cac,0x8af2,0)],
    [(0,0,0,0),(0xb88e,0xa5b3,0xa485,0xcae6),(0xb0b4,0x960c,0x9464,0),(0xa371,0x8844,0x8698,0)],
    [(0,0,0,0),(0xb74c,0x9fb9,0x9e46,0),(0xab8d,0x9131,0x8f96,0)],
    [(0,0,0,0),(0xb41a,0x9a90,0x9906,0),(0xa756,0x8d51,0x8bc3,0)],
    [(0xb123,0xa3ac,0xa2df,0),(0xaf76,0x963e,0x94c1,0)],
    [(0xb132,0x9f37,0x9e2b,0),(0xabc1,0x92e5,0x9174,0)],
    [(0xb1c8,0x9bb5,0x9a71,0)],
    [(0xb0b3,0x9902,0x97ad,0)]],?_⟩
  decide +kernel
lemma test42z5 : Pine.Trial 42 5 20 43 (Hazel.gate 42 5) := by
  refine ⟨0x278d0,0x120ac,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x119ea,0xffd3,0xfdd5,0x12489),(0xffe1,0xe44e,0xe23b,0),(0xe884,0xcbac,0xc988,0),(0xd3b7,0xb5ca,0xb398,0),(0xc15e,0xa288,0xa04c,0),(0xb164,0x91ca,0x8f86,0),(0xa3b4,0x8378,0x812e,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1116a,0x11131,0x11131,0),(0x111fb,0xfb78,0xf9ce,0x11500),(0xfbe0,0xe0f6,0xdeff,0),(0xe528,0xc90d,0xc707,0),(0xd0f9,0xb3db,0xb1c9,0),(0xbf38,0xa141,0x9f25,0),(0xafd0,0x9123,0x8f00,0),(0xa2ae,0x836b,0x8142,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x107f7,0x107a0,0x107a0,0),(0x108d0,0x10670,0x10643,0),(0x10645,0xec58,0xea79,0),(0xee92,0xd366,0xd176,0),(0xd970,0xbd36,0xbb39,0),(0xc6c8,0xa9a7,0xa7a0,0),(0xb680,0x989f,0x9690,0),(0xa884,0x8a04,0x87ee,0),(0x9cc3,0x7dc1,0x7ba7,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xfe97,0xfe21,0xfe21,0x1047c),(0xffb6,0xff40,0xff3f,0),(0x100d4,0xf712,0xf65f,0),(0xf873,0xde3c,0xdc62,0x107de),(0xe25d,0xc709,0xc521,0),(0xcec8,0xb282,0xb08f,0),(0xbd9c,0xa08b,0x9e90,0),(0xaec5,0x910b,0x8f08,0),(0xa22e,0x83ea,0x81e2,0)],
    [(0,0,0,0),(0,0,0,0),(0xf54a,0xf4b4,0xf4b4,0xfc91),(0xf6ad,0xf618,0xf618,0xfdf8),(0xf811,0xf77c,0xf77c,0xff5f),(0xf975,0xe8e9,0xe7c0,0),(0xebbf,0xd156,0xcf83,0),(0xd73a,0xbbd3,0xb9f4,0),(0xc527,0xa8ea,0xa702,0),(0xb571,0x9881,0x9691,0),(0xa802,0x8a7e,0x8889,0),(0x9ccb,0x7ecf,0x7cd6,0)],
    [(0,0,0,0),(0xec0f,0xeb59,0xeb59,0xf4b0),(0xedb6,0xed01,0xed00,0xf65c),(0xef5e,0xeea9,0xeea9,0xf80a),(0xf107,0xf052,0xf052,0xf9b7),(0xf2b0,0xdbec,0xda5d,0xfb65),(0xe020,0xc59c,0xc3d1,0),(0xcd23,0xb1bd,0xafe9,0),(0xbc8a,0xa067,0x9e8a,0),(0xae40,0x9180,0x8f9e,0),(0xa234,0x84f4,0x830c,0)],
    [(0,0,0,0),(0xe4d1,0xe3fb,0xe3fa,0xeeca),(0xe6bc,0xe5e6,0xe5e6,0xf0bc),(0xe8a8,0xe7d3,0xe7d2,0xf2af),(0xea94,0xe5f4,0xe5a4,0xf4a3),(0xe97c,0xcfde,0xce28,0xf697),(0xd590,0xbb05,0xb944,0),(0xc412,0xa8bf,0xa6f5,0),(0xb4ea,0x98f1,0x9720,0),(0xa807,0x8b84,0x89af,0),(0x9d57,0x8066,0x7e8d,0)],
    [(0,0,0,0),(0xde2a,0xdd33,0xdd33,0xe978),(0xe058,0xdf62,0xdf62,0xebaf),(0xe287,0xe192,0xe192,0xede7),(0xe4b8,0xd9a5,0xd8e9,0xf020),(0xde71,0xc4c5,0xc317,0xf25a),(0xcc09,0xb18a,0xafd4,0),(0xbc00,0xa0d1,0x9f13,0),(0xae43,0x9282,0x90be,0),(0xa2c0,0x8688,0x84c0,0)],
    [(0,0,0,0),(0xd818,0xd701,0xd700,0xe4b7),(0xda89,0xd973,0xd972,0xe733),(0xdcfb,0xdbe6,0xdbe5,0xe9b0),(0xdf6e,0xce73,0xcd5a,0xec2f),(0xd472,0xbacb,0xb927,0xeeaf),(0xc385,0xa923,0xa777,0),(0xb4eb,0x99ed,0x983c,0),(0xa891,0x8d15,0x8b5e,0),(0x9e68,0x8286,0x80cc,0)],
    [(0,0,0,0),(0xd299,0xd161,0xd160,0xe086),(0xd54c,0xd415,0xd414,0xe347),(0xd801,0xd6cb,0xd6ca,0xe609),(0xdab7,0xc458,0xc2ed,0xe8cd),(0xcb7a,0xb1e8,0xb04e,0xeb93),(0xbbff,0xa1c9,0xa029,0),(0xaecc,0x940e,0x9269,0),(0xa3d0,0x88a5,0x86fc,0)],
    [(0,0,0,0),(0xcdaa,0xcc51,0xcc50,0xdce4),(0xd0a0,0xcf48,0xcf47,0xdfea),(0xd397,0xcd80,0xcd1f,0xe2f1),(0xd3e0,0xbb21,0xb999,0xe5fb),(0xc382,0xaa16,0xa887,0),(0xb573,0x9b76,0x99e2,0),(0xa9a1,0x8f2f,0x8d97,0),(0x9ffd,0x852f,0x8393,0)],
    [(0,0,0,0),(0xc94b,0xc7d1,0xc7d0,0xd9d0),(0xcc82,0xcb0a,0xcb08,0xdd1b),(0xcfbc,0xc406,0xc34e,0xe068),(0xcb74,0xb2d5,0xb157,0xe3b7),(0xbc86,0xa34e,0xa1ca,0),(0xafdb,0x9626,0x949e,0),(0xa565,0x8b4b,0x89c0,0)],
    [(0,0,0,0),(0xc579,0xc3df,0xc3dd,0xd74a),(0xc8f2,0xc759,0xc757,0xdad9),(0xcc6d,0xbb97,0xba95,0xde6b),(0xc407,0xab95,0xaa23,0),(0xb681,0x9d8a,0x9c13,0),(0xab36,0x91d3,0x9057,0),(0xa217,0x885f,0x86e0,0)],
    [(0,0,0,0),(0xc233,0xc078,0xc076,0xd550),(0xc5ee,0xc434,0xc432,0xd925),(0xc9ab,0xb42d,0xb2eb,0xdcfc),(0xbd94,0xa55e,0xa3f6,0),(0xb171,0x98c7,0x975b,0),(0xa780,0x8e79,0x8d0b,0)],
    [(0,0,0,0),(0xbf78,0xbd9c,0xbd9a,0xd3e2),(0xc375,0xbc84,0xbc1d,0xd7fc),(0xc514,0xada2,0xac4a,0),(0xb817,0xa029,0x9ecd,0),(0xad51,0x94ff,0x93a0,0),(0xa4b6,0x8c16,0x8ab4,0)],
    [(0,0,0,0),(0xbd47,0xbb4b,0xbb48,0xd300),(0xc185,0xb5b2,0xb506,0xd761),(0xbf29,0xa7f9,0xa6ad,0),(0xb38c,0x9bf1,0x9aa1,0),(0xaa1f,0x9230,0x90dd,0)],
    [(0,0,0,0),(0xbb9f,0xb982,0xb97f,0xd2aa),(0xc01e,0xafdd,0xaef7,0),(0xba32,0xa351,0xa20f,0),(0xaff2,0x98b4,0x9770,0),(0xa7da,0x9056,0x8f0f,0)],
    [(0,0,0,0),(0xba7e,0xb7d4,0xb7af,0xd2e0),(0xbf40,0xab03,0xa9eb,0),(0xb62e,0x9fa5,0x9e6f,0),(0xad45,0x966e,0x9535,0)],
    [(0,0,0,0),(0xb9e5,0xb292,0xb22e,0),(0xbcd5,0xa702,0xa5db,0),(0xb318,0x9cf1,0x9bc7,0),(0xab83,0x951c,0x93f0,0)],
    [(0,0,0,0),(0xb9d3,0xae48,0xadae,0),(0xb956,0xa3e1,0xa2c4,0),(0xb0f0,0x9b34,0x9a15,0)],
    [(0,0,0,0),(0xba48,0xaaf3,0xaa2b,0),(0xb6c6,0xa1b7,0xa0a6,0),(0xafb3,0x9a6b,0x9957,0)],
    [(0xb57c,0xb226,0xb1fb,0),(0xbb44,0xa88f,0xa7a0,0),(0xb522,0xa082,0x9f7c,0)],
    [(0xb6ba,0xaf5f,0xaf02,0),(0xbafa,0xa705,0xa60c,0),(0xb46a,0xa041,0x9f46,0)],
    [(0xb87f,0xad88,0xad02,0),(0xb9dc,0xa659,0xa56a,0)],
    [(0xbacb,0xaca1,0xabf7,0),(0xb9a9,0xa6a0,0xa5bc,0)],
    [(0xbd9d,0xaca7,0xabdf,0)],
    [(0xbf71,0xad88,0xacba,0)]],?_⟩
  decide +kernel
lemma test41z1 : Pine.Trial 41 1 3 42 (Hazel.gate 41 1) := by
  refine ⟨0x278d0,0x12a0c,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11ed6,0xf8d1,0xf496,0),(0xf708,0xcdaf,0xc931,0),(0xd283,0xa653,0xa1a3,0)],
    [],
    [(0,0,0,0),(0x117ee,0x117c1,0x117c1,0),(0x11885,0xf7b4,0xf421,0),(0xf650,0xcde7,0xc99b,0),(0xd268,0xa746,0xa2cb,0)],
    [(0x10c9b,0x10c57,0x10c57,0),(0x10d7b,0x10aaf,0x10a61,0),(0x1092c,0xe2be,0xdea8,0),(0xe3f9,0xbaaa,0xb65e,0),(0xc1ea,0x9627,0x91b3,0)],
    [(0x10289,0x1022f,0x1022f,0),(0x103b3,0xf5a7,0xf428,0x1054a),(0xf62b,0xcebd,0xcaa3,0x10675),(0xd2dc,0xa8d3,0xa48c,0)],
    [(0xf91f,0xf8ad,0xf8ad,0),(0xfa90,0xe205,0xdf76,0xfc80),(0xe46b,0xbc2b,0xb812,0xfdf4),(0xc2ef,0x9855,0x9417,0)],
    [(0xf058,0xefd0,0xefcf,0),(0xf211,0xcfbc,0xcc3d,0xf456),(0xd3e0,0xaaf9,0xa6e6,0xf612)],
    [(0xe832,0xe18b,0xe0dd,0),(0xe56e,0xbe47,0xba61,0),(0xc482,0x9b1a,0x9710,0)],
    [(0xe0ab,0xcffc,0xce52,0),(0xd574,0xadb7,0xa9d7,0)],
    [(0xd9bf,0xbfb3,0xbd29,0),(0xc6a4,0x9e75,0x9a9e,0)],
    [(0xd36e,0xb0a7,0xad55,0)],
    [(0xc954,0xa264,0x9ec0,0)]],?_⟩
  decide +kernel
lemma test41z2 : Pine.Trial 41 2 4 42 (Hazel.gate 41 2) := by
  refine ⟨0x278d0,0x123cc,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11a72,0xf701,0xf35c,0),(0xf610,0xcfd3,0xcbfb,0),(0xd4d1,0xac32,0xa832,0),(0xb68e,0x8be7,0x87ca,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x11319,0x112e5,0x112e5,0),(0x113b0,0xf50a,0xf1f7,0),(0xf480,0xcf1e,0xcb73,0),(0xd3e5,0xac3d,0xa86c,0),(0xb63c,0x8ca5,0x88b9,0)],
    [(0,0,0,0),(0x10837,0x107e9,0x107e9,0x10a45),(0x10918,0x10607,0x105b8,0),(0x1053c,0xe18c,0xde0c,0),(0xe36a,0xbd53,0xb9aa,0),(0xc49b,0x9c77,0x98b0,0),(0xa8a7,0x7ec6,0x7ae7,0)],
    [(0,0,0,0),(0xfe97,0xfe2d,0xfe2d,0x10146),(0xffc1,0xf268,0xf119,0x10272),(0xf386,0xcf0b,0xcb8b,0x1039e),(0xd389,0xace3,0xa941,0),(0xb677,0x8df9,0x8a3d,0)],
    [(0,0,0,0),(0xf59c,0xf517,0xf517,0xf8e8),(0xf70e,0xe025,0xddf3,0xfa5d),(0xe30a,0xbdec,0xba71,0xfbd2),(0xc4d3,0x9dc2,0x9a29,0),(0xa971,0x80b7,0x7d09,0)],
    [(0,0,0,0),(0xed45,0xeca4,0xeca4,0xf129),(0xeeff,0xcf33,0xcc39,0xf2e6),(0xd3be,0xae23,0xaaaf,0xf4a4),(0xb740,0x8fe2,0x8c56,0)],
    [(0,0,0,0),(0xe58f,0xdf11,0xde75,0xea07),(0xe33b,0xbf21,0xbbd2,0xec0c),(0xc59a,0x9fa3,0x9c39,0xee11),(0xaac7,0x833a,0x7fbc,0)],
    [(0,0,0,0),(0xde76,0xced7,0xcd69,0xe37f),(0xd484,0xaffb,0xacb5,0xe5cb),(0xb896,0x9260,0x8f02,0xe818)],
    [(0,0,0,0),(0xd7f8,0xbfdd,0xbdb4,0xdd90),(0xc6f0,0xa21a,0x9edd,0xe023),(0xaca9,0x8650,0x8300,0xe2b8)],
    [(0,0,0,0),(0xd214,0xb217,0xaf4a,0xd838),(0xba79,0x9571,0x9241,0xdb12)],
    [(0,0,0,0),(0xc8d5,0xa526,0xa216,0),(0xaf18,0x89f7,0x86d5,0)],
    [(0,0,0,0),(0xbcea,0x9915,0x9612,0)],
    [(0xc04f,0xa7dc,0xa5cf,0),(0xb212,0x8e30,0x8b3a,0)],
    [(0xbc79,0x9d05,0x9a6f,0)],
    [(0xb59a,0x92fa,0x9030,0)]],?_⟩
  decide +kernel
lemma test41z3 : Pine.Trial 41 3 8 42 (Hazel.gate 41 3) := by
  refine ⟨0x278d0,0x120ac,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1186f,0xf7d4,0xf4c1,0),(0xf76f,0xd483,0xd148,0),(0xd973,0xb48c,0xb132,0),(0xbe54,0x97be,0x944d,0),(0xa5f0,0x7ded,0x7a6a,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1109e,0x11066,0x11066,0),(0x11135,0xf502,0xf26b,0),(0xf502,0xd2e1,0xcfcd,0),(0xd7ad,0xb3ac,0xb07c,0),(0xbd2e,0x9794,0x944e,0),(0xa563,0x7e6f,0x7b19,0)],
    [(0,0,0,0),(0,0,0,0),(0x10628,0x105d3,0x105d3,0),(0x1070a,0x10400,0x103b9,0),(0x103a0,0xe2ef,0xe000,0),(0xe527,0xc27c,0xbf6d,0),(0xc991,0xa537,0xa211,0),(0xb0bd,0x8af4,0x87bc,0),(0x9a89,0x738b,0x7045,0)],
    [(0,0,0,0),(0xfbc8,0xfb55,0xfb55,0xff9a),(0xfcf3,0xfc80,0xfc80,0x100c7),(0xfe1e,0xf1c0,0xf0a4,0x101f4),(0xf32c,0xd1e1,0xcef5,0),(0xd67b,0xb368,0xb062,0),(0xbc98,0x9802,0x94e7,0),(0xa562,0x7f84,0x7c5a,0)],
    [(0,0,0,0),(0xf2f1,0xf260,0xf260,0xf7a6),(0xf464,0xf3d3,0xf3d3,0xf91c),(0xf5d7,0xe0d4,0xdefd,0xfa92),(0xe3ee,0xc22b,0xbf45,0xfc09),(0xc8f6,0xa59a,0xa29e,0),(0xb0b9,0x8c02,0x88f4,0),(0x9b15,0x753a,0x7220,0)],
    [(0,0,0,0),(0xeabd,0xea0e,0xea0d,0xf050),(0xec77,0xebc8,0xebc8,0xf20f),(0xee32,0xd130,0xceb5,0xf3ce),(0xd5db,0xb3c0,0xb0e3,0xf58d),(0xbc90,0x9907,0x9616,0),(0xa5ed,0x812c,0x7e2e,0)],
    [(0,0,0,0),(0xe32a,0xe25c,0xe25b,0xe996),(0xe52b,0xdf1d,0xde98,0xeb9d),(0xe348,0xc276,0xbfb8,0xeda5),(0xc8eb,0xa696,0xa3c3,0xefad),(0xb142,0x8da3,0x8ac0,0),(0x9c2d,0x7779,0x748a,0)],
    [(0,0,0,0),(0xdc35,0xdb48,0xdb47,0xe377),(0xde7c,0xd031,0xcf00,0xe5c6),(0xd5cc,0xb4b2,0xb1fc,0xe815),(0xbd17,0x9aa1,0x97da,0xea66),(0xa703,0x8367,0x8093,0)],
    [(0,0,0,0),(0xd5dc,0xd4d0,0xd4cf,0xddf0),(0xd869,0xc27d,0xc0b4,0xe086),(0xc970,0xa828,0xa57e,0xe31e),(0xb258,0x8fd8,0x8d1f,0xe5b6),(0x9dcf,0x7a49,0x7784,0)],
    [(0,0,0,0),(0xd01c,0xcef0,0xceef,0xd900),(0xd2ee,0xb5f7,0xb3a8,0xdbde),(0xbe2c,0x9cd0,0x9a31,0xdebd),(0xa8a6,0x8632,0x8387,0)],
    [(0,0,0,0),(0xcaf3,0xc2e9,0xc245,0xd4a6),(0xca84,0xaa51,0xa7ce,0xd7cb),(0xb3fb,0x929f,0x900e,0xdaf2),(0x9ffc,0x7da8,0x7b0d,0)],
    [(0,0,0,0),(0xc660,0xb70c,0xb5db,0xd0e1),(0xbfcf,0x9f92,0x9d1c,0xd44d),(0xaad4,0x898f,0x870c,0)],
    [(0,0,0,0),(0xc260,0xac50,0xaaa3,0xcdaf),(0xb62a,0x95f9,0x938f,0xd162),(0xa2b4,0x8197,0x7f23,0)],
    [(0,0,0,0),(0xbef3,0xa2ae,0xa094,0xcb0f),(0xad8f,0x8d7c,0x8b21,0)],
    [(0,0,0,0),(0xb8e7,0x99e4,0x97a1,0),(0xa5f8,0x8615,0x83c8,0)],
    [(0,0,0,0),(0xb0d6,0x91f9,0x8fc4,0)],
    [(0xb35e,0x9dc1,0x9c38,0),(0xa9c8,0x8b22,0x88fc,0)],
    [(0xb1e9,0x96d6,0x94f4,0)],
    [(0xae24,0x90bf,0x8ebe,0)]],?_⟩
  decide +kernel
lemma test41z4 : Pine.Trial 41 4 12 42 (Hazel.gate 41 4) := by
  refine ⟨0x278d0,0x12048,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x118d1,0xfb45,0xf8bb,0),(0xfb2f,0xdbbe,0xd916,0),(0xe074,0xbf65,0xbca5,0),(0xc87d,0xa60e,0xa33c,0),(0xb32b,0x8f92,0x8cb2,0),(0xa062,0x7bcf,0x78e5,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11083,0x11048,0x11048,0),(0x1111b,0xf793,0xf571,0),(0xf7df,0xd92b,0xd6a6,0),(0xddcf,0xbd95,0xbafa,0),(0xc67c,0xa4f6,0xa24b,0),(0xb1c6,0x8f29,0x8c71,0),(0x9f94,0x7c0d,0x794b,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10674,0x1061b,0x1061b,0),(0x10757,0x10492,0x10457,0),(0x1045f,0xe6e1,0xe47a,0x10c0a),(0xe93a,0xca23,0xc7a5,0),(0xd0de,0xb06b,0xadda,0),(0xbb2c,0x9992,0x96f3,0),(0xa807,0x8574,0x82cb,0),(0x9756,0x73f4,0x7143,0)],
    [(0,0,0,0),(0,0,0,0),(0xfc7b,0xfc02,0xfc02,0x1017b),(0xfda7,0xfd2e,0xfd2e,0x102a9),(0xfed3,0xf3a8,0xf2c0,0),(0xf529,0xd73c,0xd4da,0),(0xdbc0,0xbc64,0xb9ef,0),(0xc50c,0xa47a,0xa1f4,0),(0xb0f0,0x8f57,0x8cc6,0),(0x9f52,0x7cdd,0x7a43,0)],
    [(0,0,0,0),(0xf296,0xf1fd,0xf1fd,0xf8c0),(0xf40a,0xf372,0xf372,0xfa37),(0xf57f,0xf4e7,0xf4e6,0xfbaf),(0xf6f4,0xe40a,0xe28b,0xfd28),(0xe723,0xc8e5,0xc68a,0),(0xcf69,0xafe3,0xad78,0),(0xba52,0x99b7,0x973f,0),(0xa7c2,0x863e,0x83bc,0),(0x97a2,0x755c,0x72d2,0)],
    [(0,0,0,0),(0xea81,0xe9c8,0xe9c8,0xf1d1),(0xec3d,0xeb85,0xeb84,0xf392),(0xedfa,0xed41,0xed41,0xf553),(0xefb7,0xd5ae,0xd3ab,0xf715),(0xda45,0xbbd2,0xb980,0),(0xc42e,0xa496,0xa236,0),(0xb0a9,0x901a,0x8db0,0),(0x9f9c,0x7e40,0x7bcd,0)],
    [(0,0,0,0),(0xe30e,0xe234,0xe233,0xeb7e),(0xe511,0xe437,0xe437,0xed88),(0xe714,0xe1a8,0xe13d,0xef92),(0xe5a2,0xc846,0xc60e,0xf19d),(0xce86,0xaff6,0xadaf,0),(0xba08,0x9a73,0x9820,0),(0xa80b,0x879c,0x853f,0),(0x9879,0x7754,0x74f1,0)],
    [(0,0,0,0),(0xdc39,0xdb3e,0xdb3d,0xe5c6),(0xde82,0xdd88,0xdd87,0xe818),(0xe0cc,0xd403,0xd30e,0xea6b),(0xd95d,0xbbda,0xb9ac,0xecbf),(0xc3e0,0xa54a,0xa30e,0),(0xb0ef,0x9172,0x8f2c,0),(0xa072,0x8034,0x7de6,0)],
    [(0,0,0,0),(0xd600,0xd4e4,0xd4e3,0xe0a6),(0xd88f,0xd774,0xd773,0xe340),(0xdb1f,0xc790,0xc621,0xe5dc),(0xce35,0xb0a2,0xae7e,0xe878),(0xba4c,0x9bc4,0x9995,0),(0xa8e0,0x898b,0x8754,0),(0x99da,0x79dc,0x779e,0)],
    [(0,0,0,0),(0xd060,0xcf24,0xcf23,0xdc1e),(0xd335,0xd1f9,0xd1f8,0xdf00),(0xd60b,0xbc46,0xba6d,0xe1e4),(0xc422,0xa694,0xa47c,0xe4c9),(0xb1c3,0x935c,0x913b,0),(0xa1d4,0x82b8,0x8090,0)],
    [(0,0,0,0),(0xcb59,0xc9fb,0xc9fa,0xd82c),(0xce73,0xc74e,0xc6cc,0xdb56),(0xce74,0xb1e5,0xafe3,0xde82),(0xbb1e,0x9da9,0x9b9e,0),(0xaa41,0x8c0b,0x89f8,0),(0x9bc7,0x7cf3,0x7ada,0)],
    [(0,0,0,0),(0xc6e7,0xc568,0xc566,0xd4cf),(0xca46,0xbcad,0xbbbb,0xd840),(0xc4f2,0xa873,0xa67e,0xdbb4),(0xb324,0x95d8,0x93db,0),(0xa3c0,0x85cc,0x83c7,0)],
    [(0,0,0,0),(0xc30a,0xc169,0xc167,0xd206),(0xc6ad,0xb328,0xb1d4,0xd5bf),(0xbc7e,0xa021,0x9e38,0xd97b),(0xac2e,0x8f1d,0x8d2d,0),(0x9e3e,0x8098,0x7ea2,0)],
    [(0,0,0,0),(0xbfbf,0xbdc4,0xbda2,0xcfcf),(0xc3a7,0xaab9,0xa910,0xd3d1),(0xb512,0x98e6,0x970b,0),(0xa639,0x896f,0x878e,0)],
    [(0,0,0,0),(0xbd05,0xb4e1,0xb457,0xce2c),(0xbe6d,0xa32b,0xa164,0xd276),(0xaea8,0x92be,0x90f0,0),(0xa140,0x84cc,0x82f9,0)],
    [(0,0,0,0),(0xbadb,0xad10,0xac2c,0xcd1b),(0xb78d,0x9c86,0x9acb,0),(0xa93d,0x8da2,0x8be2,0)],
    [(0,0,0,0),(0xb941,0xa64c,0xa519,0),(0xb1ae,0x96ef,0x9542,0),(0xa4ce,0x898e,0x87dc,0)],
    [(0,0,0,0),(0xb835,0xa090,0x9f19,0),(0xacce,0x9264,0x90c5,0)],
    [(0xb27a,0xa9e5,0xa95e,0),(0xb542,0x9bb1,0x9a24,0),(0xa8e8,0x8edf,0x8d4d,0)],
    [(0xb244,0xa4c0,0xa3f0,0),(0xb0ec,0x97b5,0x9635,0)],
    [(0xb29b,0xa09d,0x9f8e,0),(0xad90,0x94bf,0x934c,0)],
    [(0xb37f,0x9d77,0x9c33,0)],
    [(0xb2c5,0x9b2e,0x99da,0)]],?_⟩
  decide +kernel
lemma test41z5 : Pine.Trial 41 5 23 9 (Hazel.gate 41 5) := by
  refine ⟨0x278d0,0x1223c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11ba3,0x10152,0xff47,0x12662),(0x1015d,0xe587,0xe367,0x12662),(0xe9e5,0xccc4,0xca92,0x12662),(0xd51d,0xb6e2,0xb4a2,0x12662),(0xc2e7,0xa3c1,0xa177,0x12662),(0xb32d,0x9344,0x90f0,0x12662),(0xa5d8,0x854f,0x82f6,0)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xa277,0x87a4,0x8605,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xa79e,0x8d84,0x8bf6,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xad33,0x93d5,0x9257,0),(0xa4ad,0x8aff,0x897f,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xb336,0x9a96,0x9929,0),(0xa9d5,0x90dd,0x8f6d,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xb9aa,0xa1cb,0xa06e,0),(0xaf6a,0x972c,0x95cb,0),(0xa770,0x8ee9,0x8d86,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xc08f,0xa973,0xa826,0),(0xb56e,0x9deb,0x9c9b,0),(0xac99,0x94c6,0x9373,0)],
    [(0,0,0,0),(0,0,0,0),(0xc16d,0xb135,0xb04f,0),(0xbbe3,0xa51d,0xa3dd,0),(0xb22f,0x9b12,0x99cf,0),(0xaabf,0x9362,0x921c,0)],
    [(0,0,0,0),(0xbbc6,0xb90f,0xb8e9,0xd588),(0xc0ca,0xaca7,0xab90,0),(0xb834,0xa1d0,0xa09c,0),(0xafe9,0x993d,0x9806,0)],
    [(0,0,0,0),(0xbb6c,0xb415,0xb3b1,0),(0xbeaa,0xa901,0xa7db,0),(0xb581,0x9f89,0x9e61,0),(0xae9c,0x9869,0x973f,0)],
    [(0,0,0,0),(0xbba0,0xb020,0xaf86,0),(0xbb88,0xa646,0xa52c,0),(0xb3c7,0x9e44,0x9d28,0)],
    [(0,0,0,0),(0xbc62,0xad2c,0xac65,0),(0xb961,0xa48f,0xa381,0),(0xb306,0x9e00,0x9cf0,0)],
    [(0xb799,0xb439,0xb40e,0),(0xbdb2,0xab35,0xaa4a,0),(0xb834,0xa3da,0xa2d8,0)],
    [(0xb930,0xb1da,0xb17e,0),(0xbdd0,0xaa25,0xa930,0),(0xb7ff,0xa426,0xa32f,0)],
    [(0xbb54,0xb079,0xaff4,0),(0xbd2f,0xaa00,0xa917,0)],
    [(0xbe06,0xb012,0xaf6b,0),(0xbd87,0xaadc,0xa9fe,0)],
    [(0xc147,0xb0a6,0xafe4,0)],
    [(0xc3a1,0xb222,0xb15b,0)]],?_⟩
  decide +kernel
lemma test40z1 : Pine.Trial 40 1 3 41 (Hazel.gate 40 1) := by
  refine ⟨0x278d0,0x12b38,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11ff1,0xf914,0xf4a4,0),(0xf736,0xccd9,0xc821,0),(0xd1ee,0xa49a,0x9fac,0)],
    [],
    [(0,0,0,0),(0x118cf,0x118a0,0x1189f,0),(0x1196e,0xf7e5,0xf427,0),(0xf673,0xcd13,0xc891,0),(0xd1d1,0xa59b,0xa0e6,0)],
    [(0x10d2d,0x10ce6,0x10ce6,0),(0x10e1a,0x10b4c,0x10afb,0x10f65),(0x109b8,0xe26c,0xde23,0),(0xe3ba,0xb96c,0xb4ea,0),(0xc10a,0x942e,0x8f82,0)],
    [(0x102df,0x1027f,0x1027f,0),(0x10418,0xf5be,0xf42d,0x105c6),(0xf64d,0xcdf6,0xc9a9,0x10701),(0xd24c,0xa73e,0xa2c2,0)],
    [(0xf940,0xf8c9,0xf8c8,0),(0xfac5,0xe1ab,0xdefd,0xfcd1),(0xe432,0xbb02,0xb6b8,0xfe59),(0xc21d,0x967c,0x9209,0)],
    [(0xf04e,0xefbf,0xefbe,0),(0xf21e,0xcf03,0xcb5b,0xf483),(0xd35e,0xa982,0xa53e,0xf657)],
    [(0xe806,0xe12e,0xe077,0),(0xe544,0xbd3c,0xb928,0),(0xc3c6,0x9967,0x952d,0)],
    [(0xe064,0xcf4b,0xcd8d,0),(0xd508,0xac67,0xa85a,0)],
    [(0xd966,0xbec0,0xbc18,0),(0xc604,0x9cf1,0x98ee,0)],
    [(0xd30a,0xaf81,0xac0a,0)],
    [(0xc8d9,0xa117,0x9d4b,0)]],?_⟩
  decide +kernel
lemma test40z2 : Pine.Trial 40 2 4 41 (Hazel.gate 40 2) := by
  refine ⟨0x278d0,0x124f8,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11b8a,0xf761,0xf393,0),(0xf666,0xcf52,0xcb4c,0),(0xd490,0xab01,0xa6d1,0),(0xb5da,0x8a32,0x85e3,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x113ef,0x113b9,0x113b9,0),(0x1148f,0xf54e,0xf219,0),(0xf4c0,0xce93,0xcabd,0),(0xd396,0xab0c,0xa710,0),(0xb584,0x8afa,0x86e0,0)],
    [(0,0,0,0),(0x108c4,0x10872,0x10872,0x10aef),(0x109b2,0x1069c,0x1064b,0),(0x105c9,0xe160,0xddb9,0),(0xe359,0xbc70,0xb89e,0),(0xc412,0x9b0a,0x9718,0),(0xa7ca,0x7cf8,0x78ed,0)],
    [(0,0,0,0),(0xfeec,0xfe7d,0xfe7d,0x101c2),(0x10026,0xf28a,0xf12d,0x102fe),(0xf3b8,0xce7e,0xcad8,0),(0xd336,0xabbc,0xa7f1,0),(0xb5c2,0x8c61,0x887b,0)],
    [(0,0,0,0),(0xf5c3,0xf537,0xf537,0xf93e),(0xf749,0xdfe8,0xdd9f,0xfac7),(0xe2f3,0xbd12,0xb970,0xfc50),(0xc44d,0x9c67,0x98a7,0),(0xa89f,0x7f04,0x7b2e,0)],
    [(0,0,0,0),(0xed46,0xec9d,0xec9d,0xf161),(0xef18,0xcea9,0xcb8f,0xf336),(0xd36e,0xad0d,0xa974,0xf50c),(0xb696,0x8e65,0x8ab3,0)],
    [(0,0,0,0),(0xe572,0xdeca,0xde27,0xea29),(0xe327,0xbe57,0xbae6,0xec4a),(0xc51f,0x9e63,0x9ad5,0xee6c),(0xaa08,0x81ab,0x7e08,0)],
    [(0,0,0,0),(0xde45,0xce4f,0xccd1,0xe393),(0xd43e,0xaeff,0xab97,0xe600),(0xb7ff,0x9106,0x8d86,0xe86d)],
    [(0,0,0,0),(0xd7bb,0xbf22,0xbce3,0xdd9f),(0xc688,0xa0fc,0x9da0,0xe056),(0xac04,0x84ec,0x817b,0xe30f)],
    [(0,0,0,0),(0xd1d2,0xb13a,0xae51,0xd84a),(0xb9fc,0x9442,0x90f3,0xdb4c)],
    [(0,0,0,0),(0xc886,0xa433,0xa107,0),(0xae93,0x88c6,0x8586,0)],
    [(0,0,0,0),(0xbc8e,0x9819,0x94fa,0)],
    [(0xbffb,0xa715,0xa4f4,0),(0xb1b7,0x8d39,0x8a2a,0)],
    [(0xbc3b,0x9c41,0x9995,0)],
    [(0xb56f,0x9246,0x8f65,0)]],?_⟩
  decide +kernel
lemma test40z3 : Pine.Trial 40 3 8 41 (Hazel.gate 40 3) := by
  refine ⟨0x278d0,0x1223c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x119a4,0xf87a,0xf548,0),(0xf810,0xd47d,0xd121,0),(0xd9a6,0xb407,0xb08a,0),(0xbe3f,0x96e4,0x934e,0),(0xa5b4,0x7ce3,0x793b,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1118b,0x11150,0x11150,0),(0x1122b,0xf57f,0xf2cf,0),(0xf581,0xd2c2,0xcf90,0),(0xd7c8,0xb31a,0xafca,0),(0xbd09,0x96b7,0x9350,0),(0xa51f,0x7d6b,0x79f3,0)],
    [(0,0,0,0),(0,0,0,0),(0x106d1,0x10678,0x10677,0),(0x107bf,0x104b4,0x1046b,0),(0x1044e,0xe30f,0xe003,0),(0xe563,0xc219,0xbeed,0),(0xc981,0xa47a,0xa135,0),(0xb081,0x8a04,0x86ac,0),(0x9a42,0x728a,0x6f24,0)],
    [(0,0,0,0),(0xfc2f,0xfbb6,0xfbb5,0x10037),(0xfd6a,0xfcf1,0xfcf1,0x10174),(0xfea5,0xf214,0xf0ee,0x102b2),(0xf391,0xd1b3,0xceac,0),(0xd685,0xb2d3,0xafaf,0),(0xbc6b,0x972b,0x93f3,0),(0xa51e,0x7e90,0x7b48,0)],
    [(0,0,0,0),(0xf32a,0xf291,0xf291,0xf822),(0xf4b1,0xf419,0xf418,0xf9ac),(0xf638,0xe0da,0xdef2,0xfb37),(0xe419,0xc1c3,0xbec2,0xfcc2),(0xc8dd,0xa4e3,0xa1cb,0),(0xb07d,0x8b20,0x87f6,0),(0x9ad7,0x7450,0x7119,0)],
    [(0,0,0,0),(0xead2,0xea19,0xea18,0xf0b3),(0xeca4,0xebeb,0xebeb,0xf28a),(0xee77,0xd0fa,0xce69,0xf462),(0xd5dc,0xb32f,0xb038,0xf63a),(0xbc63,0x983e,0x9533,0),(0xa5b0,0x804f,0x7d36,0)],
    [(0,0,0,0),(0xe323,0xe249,0xe249,0xe9e9),(0xe540,0xdf11,0xde88,0xec0c),(0xe36b,0xc212,0xbf3c,0xee30),(0xc8d2,0xa5ec,0xa300,0xf055),(0xb10d,0x8cd8,0x89dc,0),(0x9bfd,0x76af,0x73a7,0)],
    [(0,0,0,0),(0xdc1a,0xdb20,0xdb20,0xe3c2),(0xde81,0xcff4,0xceb8,0xe631),(0xd5cd,0xb42e,0xb161,0xe8a1),(0xbcf1,0x99ef,0x9710,0xeb12),(0xa6d6,0x82a9,0x7fbc,0)],
    [(0,0,0,0),(0xd5b6,0xd49b,0xd49a,0xde3b),(0xd866,0xc21f,0xc046,0xe0f5),(0xc95e,0xa795,0xa4d4,0xe3b1),(0xb233,0x8f2c,0x8c5c,0),(0x9db6,0x79a6,0x76cb,0)],
    [(0,0,0,0),(0xcff2,0xceb7,0xceb6,0xd953),(0xd2ec,0xb587,0xb325,0xdc59),(0xbe15,0x9c3c,0x9989,0xdf61),(0xa88f,0x859b,0x82db,0)],
    [(0,0,0,0),(0xcace,0xc298,0xc1ee,0xd509),(0xca81,0xa9db,0xa745,0xd85a),(0xb3ec,0x921a,0x8f76,0xdbad),(0xa001,0x7d34,0x7a85,0)],
    [(0,0,0,0),(0xc648,0xb6b3,0xb578,0xd15c),(0xbfcf,0x9f25,0x9c9c,0xd4f8),(0xaadc,0x8927,0x8692,0)],
    [(0,0,0,0),(0xc25c,0xabfd,0xaa43,0xce49),(0xb63a,0x95a2,0x9328,0xd231),(0xa2df,0x8159,0x7ed5,0)],
    [(0,0,0,0),(0xbf0a,0xa26e,0xa046,0xcbd1),(0xadbc,0x8d4a,0x8ae0,0)],
    [(0,0,0,0),(0xb91d,0x99c4,0x9773,0),(0xa650,0x8616,0x83bb,0)],
    [(0xb588,0xa5a7,0xa47c,0),(0xb131,0x9206,0x8fc4,0)],
    [(0xb3b4,0x9ddc,0x9c4a,0),(0xaa54,0x8b69,0x8937,0)],
    [(0xb276,0x9728,0x953c,0)],
    [(0xaeed,0x9154,0x8f49,0)]],?_⟩
  decide +kernel
lemma test40z4 : Pine.Trial 40 4 12 41 (Hazel.gate 40 4) := by
  refine ⟨0x278d0,0x121d8,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11a49,0xfc58,0xf9b9,0),(0xfc3f,0xdc5a,0xd99b,0),(0xe142,0xbfb3,0xbcdb,0),(0xc92c,0xa635,0xa34a,0),(0xb3dc,0x8fb6,0x8cbd,0),(0xa134,0x7c12,0x790e,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x111a9,0x1116c,0x1116c,0),(0x1124a,0xf870,0xf63e,0),(0xf8c0,0xd9a0,0xd707,0),(0xde78,0xbdc8,0xbb18,0),(0xc70e,0xa50d,0xa24c,0),(0xb263,0x8f47,0x8c78,0),(0xa05a,0x7c52,0x7979,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1075c,0x106fe,0x106fe,0),(0x1084b,0x1058b,0x10550,0),(0x10552,0xe774,0xe4fa,0x10d42),(0xe9e8,0xca65,0xc7d4,0),(0xd16a,0xb084,0xaddf,0),(0xbbb7,0x99a5,0x96f1,0),(0xa8b0,0x85a4,0x82e5,0),(0x983b,0x7460,0x7199,0)],
    [(0,0,0,0),(0,0,0,0),(0xfd24,0xfca5,0xfca5,0x1026c),(0xfe61,0xfde2,0xfde2,0x103ab),(0xff9e,0xf453,0xf365,0),(0xf5e3,0xd794,0xd520,0),(0xdc4b,0xbc86,0xb9fd,0),(0xc58a,0xa488,0xa1f0,0),(0xb181,0x8f76,0x8cd2,0),(0xa014,0x7d2d,0x7a7f,0)],
    [(0,0,0,0),(0xf302,0xf262,0xf261,0xf984),(0xf48b,0xf3eb,0xf3ea,0xfb11),(0xf614,0xf574,0xf574,0xfc9e),(0xf79e,0xe479,0xe2ef,0xfe2b),(0xe7b3,0xc915,0xc6a9,0),(0xcfe0,0xaff4,0xad77,0),(0xbad1,0x99cc,0x9741,0),(0xa867,0x8678,0x83e4,0),(0x988b,0x75db,0x733e,0)],
    [(0,0,0,0),(0xeaca,0xea07,0xea07,0xf282),(0xec9e,0xebdc,0xebdc,0xf45c),(0xee73,0xedb1,0xedb1,0xf636),(0xf049,0xd5f1,0xd3e0,0xf811),(0xdabb,0xbbea,0xb988,0),(0xc4a0,0xa4a6,0xa235,0),(0xb136,0x9044,0x8dc8,0),(0xa063,0x7ea2,0x7c1e,0)],
    [(0,0,0,0),(0xe33c,0xe257,0xe256,0xec24),(0xe55b,0xe476,0xe476,0xee4b),(0xe77b,0xe1fc,0xe18e,0xf072),(0xe61d,0xc86c,0xc626,0xf29a),(0xcef1,0xb007,0xadb1,0),(0xba82,0x9a91,0x982f,0),(0xa8b4,0x87e8,0x857c,0),(0x996e,0x77ee,0x757b,0)],
    [(0,0,0,0),(0xdc55,0xdb4d,0xdb4c,0xe669),(0xdebe,0xddb7,0xddb6,0xe8dc),(0xe128,0xd436,0xd33a,0xeb50),(0xd9c6,0xbbf2,0xb9b6,0xedc5),(0xc44d,0xa563,0xa31a,0),(0xb180,0x91ad,0x8f59,0),(0xa144,0x80b1,0x7e56,0)],
    [(0,0,0,0),(0xd612,0xd4e7,0xd4e6,0xe14f),(0xd8c5,0xd79b,0xd79a,0xe40e),(0xdb79,0xc7b2,0xc63a,0xe6cf),(0xce9a,0xb0bc,0xae8b,0xe990),(0xbac9,0x9bf4,0x99b8,0),(0xa994,0x89f2,0x87ae,0),(0x9ae2,0x7a98,0x784e,0)],
    [(0,0,0,0),(0xd071,0xcf23,0xcf21,0xdcd5),(0xd36d,0xd220,0xd21f,0xdfe0),(0xd66b,0xbc66,0xba82,0xe2ec),(0xc492,0xa6bf,0xa49b,0xe5fb),(0xb25f,0x93b2,0x9185,0),(0xa2b9,0x8358,0x8124,0)],
    [(0,0,0,0),(0xcb6f,0xc9fe,0xc9fd,0xd8f8),(0xceb4,0xc774,0xc6ef,0xdc4f),(0xcedd,0xb210,0xb004,0xdfa8),(0xbba7,0x9df3,0x9bdd,0),(0xab08,0x8c95,0x8a77,0),(0x9ce9,0x7dda,0x7bb6,0)],
    [(0,0,0,0),(0xc70b,0xc578,0xc576,0xd5b9),(0xca99,0xbcda,0xbbe2,0xd95b),(0xc56e,0xa8b8,0xa6b9,0xdd01),(0xb3d3,0x9651,0x9449,0),(0xa4c0,0x8697,0x8489,0)],
    [(0,0,0,0),(0xc344,0xc18d,0xc18b,0xd315),(0xc71a,0xb36b,0xb210,0xd704),(0xbd1b,0xa08e,0x9e9c,0),(0xad10,0x8fd1,0x8dd8,0),(0x9f83,0x81b2,0x7fb4,0)],
    [(0,0,0,0),(0xc016,0xbe08,0xbde4,0xd10d),(0xc435,0xab1f,0xa96f,0xd548),(0xb5dc,0x9989,0x97a6,0),(0xa75b,0x8a6d,0x8884,0)],
    [(0,0,0,0),(0xbd81,0xb544,0xb4b7,0xcf9f),(0xbf24,0xa3c2,0xa1f5,0),(0xafad,0x93a4,0x91d0,0),(0xa2af,0x8620,0x8446,0)],
    [(0,0,0,0),(0xbb84,0xad9f,0xacb7,0xcecc),(0xb879,0x9d5a,0x9b9b,0),(0xaa8a,0x8eda,0x8d14,0)],
    [(0,0,0,0),(0xba1e,0xa714,0xa5de,0),(0xb2dd,0x9810,0x965f,0),(0xa66f,0x8b24,0x896e,0)],
    [(0,0,0,0),(0xb94f,0xa19f,0xa025,0),(0xae4c,0x93de,0x923b,0)],
    [(0xb38e,0xaae7,0xaa5e,0),(0xb6a3,0x9d13,0x9b84,0),(0xaac3,0x90bf,0x8f2b,0)],
    [(0xb39f,0xa611,0xa53f,0),(0xb2a4,0x9979,0x97f7,0)],
    [(0xb444,0xa249,0xa139,0),(0xafac,0x96f1,0x957e,0)],
    [(0xb57e,0x9f8d,0x9e48,0)],
    [(0xb52b,0x9dba,0x9c66,0)]],?_⟩
  decide +kernel
lemma test39z1 : Pine.Trial 39 1 3 40 (Hazel.gate 39 1) := by
  refine ⟨0x278d0,0x12cc8,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1211c,0xf95c,0xf4b4,0),(0xf767,0xcbfb,0xc705,0),(0xd156,0xa2d0,0x9d9f,0)],
    [],
    [(0,0,0,0),(0x119bb,0x1198a,0x1198a,0),(0x11a64,0xf81c,0xf42f,0),(0xf69a,0xcc38,0xc77c,0),(0xd137,0xa3df,0x9eed,0)],
    [(0x10dc7,0x10d7c,0x10d7c,0),(0x10ec1,0x10bf1,0x10b9f,0x1101f),(0x10a4b,0xe218,0xdd9a,0),(0xe37c,0xb821,0xb366,0),(0xc025,0x9222,0x8d3a,0)],
    [(0x10339,0x102d4,0x102d4,0),(0x10484,0xf5d8,0xf433,0x1064a),(0xf671,0xcd27,0xc8a5,0x10797),(0xd1b9,0xa59a,0xa0e5,0)],
    [(0xf964,0xf8e6,0xf8e6,0),(0xfaff,0xe14e,0xde7f,0xfd27),(0xe3fa,0xb9cf,0xb54f,0xfec5),(0xc147,0x9491,0x8fe7,0)],
    [(0xf045,0xefae,0xefad,0),(0xf22f,0xce45,0xca70,0xf4b6),(0xd2da,0xa7ff,0xa387,0xf6a5)],
    [(0xe7d9,0xe0cf,0xe00f,0),(0xe51b,0xbc29,0xb7e4,0),(0xc307,0x97a7,0x933a,0)],
    [(0xe01d,0xce96,0xccc2,0),(0xd49c,0xab0d,0xa6d1,0)],
    [(0xd90d,0xbdc7,0xbaff,0),(0xc565,0x9b64,0x9733,0)],
    [(0xd2a8,0xae56,0xaab7,0)],
    [(0xc861,0x9fc6,0x9bcf,0)]],?_⟩
  decide +kernel
lemma test39z2 : Pine.Trial 39 2 4 40 (Hazel.gate 39 2) := by
  refine ⟨0x278d0,0x12688,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11cb3,0xf7cc,0xf3d2,0),(0xf6c6,0xced2,0xca9c,0),(0xd453,0xa9ca,0xa568,0),(0xb52a,0x8875,0x83f1,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x114d2,0x11499,0x11499,0),(0x1157b,0xf59a,0xf241,0),(0xf509,0xce07,0xca05,0),(0xd34c,0xa9d7,0xa5ab,0),(0xb4cf,0x8949,0x84ff,0)],
    [(0,0,0,0),(0x1095b,0x10903,0x10903,0x10ba5),(0x10a55,0x1073b,0x106e8,0),(0x1065f,0xe137,0xdd67,0),(0xe34d,0xbb8a,0xb78d,0),(0xc38c,0x9998,0x9578,0),(0xa6f2,0x7b25,0x76eb,0)],
    [(0,0,0,0),(0xff48,0xfed3,0xfed3,0x10247),(0x10094,0xf2b2,0xf146,0x10395),(0xf3f2,0xcdf0,0xca21,0),(0xd2e6,0xaa90,0xa69b,0),(0xb512,0x8ac5,0x86b3,0)],
    [(0,0,0,0),(0xf5ef,0xf55b,0xf55b,0xf99b),(0xf78b,0xdfae,0xdd4b,0xfb3b),(0xe2e1,0xbc35,0xb86c,0xfcda),(0xc3cb,0x9b09,0x971f,0),(0xa7d3,0x7d4f,0x794e,0)],
    [(0,0,0,0),(0xed4b,0xec99,0xec98,0xf1a1),(0xef36,0xce1f,0xcae4,0xf390),(0xd322,0xabf5,0xa835,0xf580),(0xb5f1,0x8ce6,0x890b,0)],
    [(0,0,0,0),(0xe55a,0xde86,0xdddb,0xea53),(0xe318,0xbd8c,0xb9f7,0xec93),(0xc4a9,0x9d21,0x996d,0xeed3),(0xa94f,0x801c,0x7c52,0)],
    [(0,0,0,0),(0xde18,0xcdc7,0xcc38,0xe3b2),(0xd3fd,0xae03,0xaa77,0xe641),(0xb76e,0x8fad,0x8c08,0xe8d1)],
    [(0,0,0,0),(0xd781,0xbe68,0xbc12,0xddba),(0xc625,0x9fe0,0x9c61,0xe098),(0xab67,0x838b,0x7ff7,0xe378)],
    [(0,0,0,0),(0xd195,0xb060,0xad5a,0xd869),(0xb987,0x9317,0x8fa7,0xdb96)],
    [(0,0,0,0),(0xc840,0xa345,0x9ffa,0),(0xae1b,0x879d,0x843e,0)],
    [(0,0,0,0),(0xbc3e,0x9726,0x93e9,0)],
    [(0xbfb1,0xa656,0xa421,0),(0xb16b,0x8c50,0x8925,0)],
    [(0xbc0b,0x9b8b,0x98c7,0)],
    [(0xb557,0x91a5,0x8eac,0)]],?_⟩
  decide +kernel
lemma test39z3 : Pine.Trial 39 3 8 40 (Hazel.gate 39 3) := by
  refine ⟨0x278d0,0x12368,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11af0,0xf932,0xf5df,0),(0xf8c3,0xd484,0xd105,0),(0xd9ec,0xb38e,0xafec,0),(0xbe3d,0x9616,0x925a,0),(0xa590,0x7bea,0x781a,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11289,0x1124b,0x1124b,0),(0x11332,0xf60b,0xf340,0),(0xf60f,0xd2af,0xcf5d,0),(0xd7f3,0xb293,0xaf21,0),(0xbcf6,0x95e7,0x925d,0),(0xa4f2,0x7c7a,0x78df,0)],
    [(0,0,0,0),(0,0,0,0),(0x10787,0x10729,0x10729,0),(0x10883,0x10578,0x1052d,0),(0x1050c,0xe33a,0xe012,0),(0xe5ae,0xc1c0,0xbe74,0),(0xc980,0xa3c9,0xa063,0),(0xb05a,0x8923,0x85a9,0),(0x9a16,0x719f,0x6e17,0)],
    [(0,0,0,0),(0xfc9f,0xfc1f,0xfc1f,0x100e2),(0xfdeb,0xfd6c,0xfd6c,0x10231),(0xff39,0xf273,0xf143,0x10381),(0xf403,0xd190,0xce6b,0),(0xd69d,0xb247,0xaf05,0),(0xbc4f,0x9661,0x930a,0),(0xa4f1,0x7daf,0x7a47,0)],
    [(0,0,0,0),(0xf36b,0xf2ca,0xf2c9,0xf8ab),(0xf508,0xf467,0xf467,0xfa4c),(0xf6a6,0xe0ea,0xdef0,0xfbed),(0xe451,0xc164,0xbe47,0),(0xc8d3,0xa437,0xa102,0),(0xb055,0x8a4f,0x8707,0),(0x9ab3,0x737f,0x702a,0)],
    [(0,0,0,0),(0xeaed,0xea2a,0xea2a,0xf124),(0xecda,0xec17,0xec17,0xf316),(0xeec7,0xd0cd,0xce25,0xf508),(0xd5eb,0xb2a8,0xaf96,0xf6fb),(0xbc46,0x9783,0x945d,0),(0xa58b,0x7f87,0x7c51,0)],
    [(0,0,0,0),(0xe322,0xe23d,0xe23c,0xea4a),(0xe55d,0xdf0f,0xde80,0xec8d),(0xe399,0xc1b8,0xbec9,0xeed0),(0xc8c7,0xa54f,0xa24a,0xf114),(0xb0ee,0x8c20,0x8909,0),(0x9bea,0x7600,0x72dd,0)],
    [(0,0,0,0),(0xdc07,0xdaff,0xdafe,0xe41c),(0xde90,0xcfc0,0xce79,0xe6af),(0xd5db,0xb3b5,0xb0d1,0xe942),(0xbcdc,0x994d,0x9656,0),(0xa6c2,0x8203,0x7efd,0)],
    [(0,0,0,0),(0xd598,0xd46e,0xd46d,0xde98),(0xd86f,0xc1cb,0xbfe2,0xe17a),(0xc95b,0xa70f,0xa438,0xe45e),(0xb223,0x8e95,0x8bae,0),(0x9dbb,0x7921,0x762e,0)],
    [(0,0,0,0),(0xcfd3,0xce86,0xce85,0xd9bb),(0xd2f7,0xb523,0xb2af,0xdced),(0xbe11,0x9bbb,0x98f2,0xe020),(0xa893,0x851f,0x824a,0)],
    [(0,0,0,0),(0xcab6,0xc253,0xc1a3,0xd585),(0xca8e,0xa977,0xa6cd,0xd906),(0xb3f5,0x91ad,0x8ef5,0xdc89),(0xa027,0x7ce2,0x7a1f,0)],
    [(0,0,0,0),(0xc63f,0xb668,0xb524,0xd1f3),(0xbfe3,0x9ece,0x9c33,0xd5c4),(0xab01,0x88dd,0x8636,0)],
    [(0,0,0,0),(0xc26b,0xabbd,0xa9f6,0xcf05),(0xb664,0x9568,0x92dd,0xd325),(0xa32e,0x8143,0x7ead,0)],
    [(0,0,0,0),(0xbf3a,0xa248,0xa011,0xccba),(0xae0a,0x8d3c,0x8ac2,0)],
    [(0,0,0,0),(0xb970,0x99c4,0x9765,0),(0xa6cf,0x8643,0x83da,0)],
    [(0xb5ce,0xa5b7,0xa484,0),(0xb1af,0x923b,0x8fed,0)],
    [(0xb42e,0x9e1d,0x9c82,0),(0xab0d,0x8be2,0x89a4,0)],
    [(0xb32c,0x97a9,0x95b3,0)],
    [(0xafe7,0x9222,0x900e,0)]],?_⟩
  decide +kernel
lemma test39z4 : Pine.Trial 39 4 12 40 (Hazel.gate 39 4) := by
  refine ⟨0x278d0,0x12368,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11bde,0xfd89,0xfad4,0),(0xfd6d,0xdd12,0xda3d,0),(0xe230,0xc020,0xbd31,0),(0xca01,0xa681,0xa37d,0),(0xb4bb,0x9008,0x8cf5,0),(0xa23e,0x7c8d,0x796f,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x112e8,0x112a7,0x112a7,0),(0x11392,0xf966,0xf723,0),(0xf9ba,0xda2e,0xd781,0),(0xdf3d,0xbe18,0xbb53,0),(0xc7c4,0xa547,0xa270,0),(0xb32c,0x8f91,0x8cac,0),(0xa158,0x7ccf,0x79e0,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10858,0x107f5,0x107f5,0),(0x10955,0x1069c,0x10660,0),(0x1065c,0xe81e,0xe591,0),(0xeaaf,0xcac2,0xc81c,0),(0xd215,0xb0bc,0xae02,0),(0xbc68,0x99df,0x9717,0),(0xa98a,0x8605,0x8331,0),(0x995e,0x750b,0x722f,0)],
    [(0,0,0,0),(0,0,0,0),(0xfddf,0xfd59,0xfd59,0x10375),(0xff2e,0xfea8,0xfea7,0x104c7),(0x1007d,0xf513,0xf41f,0),(0xf6b3,0xd803,0xd57d,0),(0xdcf1,0xbcc2,0xba27,0),(0xc62a,0xa4ba,0xa20e,0),(0xb23e,0x8fc2,0x8d0a,0),(0xa10e,0x7db6,0x7af4,0)],
    [(0,0,0,0),(0xf37d,0xf2d3,0xf2d3,0xfa5f),(0xf51c,0xf473,0xf472,0xfc02),(0xf6bc,0xf613,0xf612,0xfda6),(0xf85c,0xe4fc,0xe367,0xff4a),(0xe85a,0xc95d,0xc6e0,0),(0xd074,0xb023,0xad94,0),(0xbb75,0x9a08,0x976b,0),(0xa93d,0x86e5,0x843e,0),(0x99b2,0x769a,0x73eb,0)],
    [(0,0,0,0),(0xeb21,0xea53,0xea52,0xf34a),(0xed0f,0xec42,0xec42,0xf53e),(0xeeff,0xee32,0xee32,0xf734),(0xf0ef,0xd649,0xd42a,0xf92a),(0xdb4a,0xbc1d,0xb9ab,0),(0xc532,0xa4d8,0xa257,0),(0xb1ee,0x909a,0x8e0e,0),(0xa160,0x7f40,0x7cab,0)],
    [(0,0,0,0),(0xe378,0xe285,0xe285,0xece2),(0xe5b5,0xe4c4,0xe4c3,0xef28),(0xe7f4,0xe262,0xe1f2,0xf16f),(0xe6ac,0xc8aa,0xc655,0xf3b7),(0xcf77,0xb037,0xadd1,0),(0xbb21,0x9ad8,0x9866,0),(0xa98d,0x8869,0x85ed,0),(0x9aa1,0x78ca,0x7648,0)],
    [(0,0,0,0),(0xdc7f,0xdb68,0xdb67,0xe726),(0xdf0a,0xddf5,0xddf4,0xe9bd),(0xe198,0xd47e,0xd37b,0xec55),(0xda47,0xbc25,0xb9db,0xeeee),(0xc4db,0xa5a0,0xa348,0),(0xb23b,0x9218,0x8fb6,0),(0xa24e,0x816b,0x7f01,0)],
    [(0,0,0,0),(0xd633,0xd4f7,0xd4f6,0xe214),(0xd90c,0xd7d2,0xd7d1,0xe4fc),(0xdbe8,0xc7eb,0xc66a,0xe7e4),(0xcf1c,0xb0f5,0xaeb8,0xeacf),(0xbb6d,0x9c4e,0x9a06,0),(0xaa7a,0x8a8f,0x883e,0),(0x9c2b,0x7b9b,0x7943,0)],
    [(0,0,0,0),(0xd092,0xcf31,0xcf30,0xddab),(0xd3b9,0xd259,0xd258,0xe0e2),(0xd6e2,0xbca0,0xbab2,0xe41c),(0xc523,0xa70f,0xa4e0,0xe757),(0xb327,0x9439,0x9200,0),(0xa3d8,0x8438,0x81f8,0)],
    [(0,0,0,0),(0xcb99,0xca14,0xca12,0xd9e8),(0xcf0d,0xc7b2,0xc729,0xdd70),(0xcf62,0xb25c,0xb046,0xe0fa),(0xbc57,0x9e6a,0x9c49,0),(0xac03,0x8d58,0x8b30,0),(0x9e4f,0x7f0b,0x7cdc,0)],
    [(0,0,0,0),(0xc746,0xc59c,0xc59a,0xd6cb),(0xcb07,0xbd24,0xbc27,0xdaa3),(0xc60c,0xa924,0xa71c,0xde7e),(0xb4af,0x96fd,0x94ec,0),(0xa5fc,0x87a5,0x858e,0)],
    [(0,0,0,0),(0xc398,0xc1c9,0xc1c7,0xd452),(0xc7a5,0xb3d0,0xb26f,0xd87b),(0xbddf,0xa129,0x9f30,0),(0xae28,0x90c2,0x8ec1,0),(0xa10e,0x8319,0x8113,0)],
    [(0,0,0,0),(0xc08c,0xbe6c,0xbe46,0xd27e),(0xc4e6,0xabaf,0xa9f9,0xd6f8),(0xb6d5,0x9a63,0x9879,0),(0xa8bd,0x8bb1,0x89c1,0)],
    [(0,0,0,0),(0xbe22,0xb5cc,0xb53d,0xd14d),(0xc005,0xa48b,0xa2b8,0),(0xb0ea,0x94cc,0x92f2,0),(0xa468,0x87c7,0x85e8,0)],
    [(0,0,0,0),(0xbc58,0xae5b,0xad70,0xd0bf),(0xb998,0x9e6b,0x9ca6,0),(0xac19,0x905d,0x8e94,0)],
    [(0,0,0,0),(0xbb2c,0xa813,0xa6d9,0),(0xb449,0x9976,0x97c1,0),(0xa85e,0x8d13,0x8b59,0)],
    [(0,0,0,0),(0xba9f,0xa2ee,0xa171,0),(0xb012,0x95a9,0x9404,0)],
    [(0xb4da,0xac24,0xab9a,0),(0xb845,0x9ec1,0x9d30,0),(0xacf1,0x92fe,0x9169,0)],
    [(0xb53a,0xa7a8,0xa6d5,0),(0xb4a8,0x9b94,0x9a12,0)],
    [(0xb637,0xa448,0xa338,0),(0xb221,0x9988,0x9816,0)],
    [(0xb7d1,0xa201,0xa0bd,0)],
    [(0xb7f0,0xa0b3,0x9f61,0)]],?_⟩
  decide +kernel
lemma test38z1 : Pine.Trial 38 1 3 39 (Hazel.gate 38 1) := by
  refine ⟨0x278d0,0x12e58,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12259,0xf9ac,0xf4c6,0),(0xf79e,0xcb15,0xc5db,0),(0xd0bb,0xa0f2,0x9b7a,0)],
    [],
    [(0,0,0,0),(0x11ab5,0x11a81,0x11a81,0),(0x11b67,0xf858,0xf439,0),(0xf6c5,0xcb55,0xc65a,0),(0xd09b,0xa211,0x9cdd,0)],
    [(0x10e69,0x10e1a,0x10e1a,0),(0x10f72,0x10ca1,0x10c4c,0x110e5),(0x10ae8,0xe1c2,0xdd0a,0),(0xe33d,0xb6ca,0xb1d1,0),(0xbf3b,0x9003,0x8ada,0)],
    [(0x10398,0x1032e,0x1032e,0),(0x104f6,0xf5f5,0xf43c,0x106d6),(0xf69a,0xcc51,0xc795,0x10836),(0xd124,0xa3e6,0x9ef4,0)],
    [(0xf98b,0xf906,0xf905,0),(0xfb3d,0xe0f0,0xddfd,0xfd86),(0xe3c3,0xb891,0xb3d8,0xff3b),(0xc06d,0x9297,0x8db1,0)],
    [(0xf03e,0xef9e,0xef9d,0),(0xf244,0xcd81,0xc97c,0xf4f0),(0xd256,0xa66f,0xa1bf,0xf6fa)],
    [(0xe7ae,0xe06f,0xdfa4,0),(0xe4f4,0xbb0e,0xb695,0),(0xc246,0x95da,0x9137,0)],
    [(0xdfd7,0xcddd,0xcbf1,0),(0xd430,0xa9ab,0xa53b,0)],
    [(0xd8b6,0xbcc9,0xb9de,0),(0xc4c7,0x99ce,0x956b,0)],
    [(0xd249,0xad26,0xa95c,0)],
    [(0xc7ee,0x9e71,0x9a4e,0)]],?_⟩
  decide +kernel
lemma test38z2 : Pine.Trial 38 2 4 39 (Hazel.gate 38 2) := by
  refine ⟨0x278d0,0x12818,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11def,0xf843,0xf419,0),(0xf731,0xce54,0xc9ea,0),(0xd41e,0xa890,0xa3f6,0),(0xb480,0x86b2,0x81f6,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x115c4,0x11587,0x11587,0),(0x11676,0xf5ef,0xf26f,0),(0xf55a,0xcd7c,0xc94b,0),(0xd307,0xa89d,0xa43f,0),(0xb420,0x8793,0x8315,0)],
    [(0,0,0,0),(0x109fb,0x1099f,0x1099e,0x10c68),(0x10b04,0x107e7,0x10791,0),(0x10701,0xe111,0xdd16,0),(0xe347,0xbaa2,0xb676,0),(0xc30c,0x9821,0x93d0,0),(0xa620,0x794f,0x74e3,0)],
    [(0,0,0,0),(0xffac,0xff30,0xff2f,0x102d7),(0x1010b,0xf2e1,0xf164,0x10438),(0xf433,0xcd63,0xc969,0),(0xd29c,0xa961,0xa53e,0),(0xb467,0x8925,0x84e3,0)],
    [(0,0,0,0),(0xf620,0xf584,0xf584,0xfa03),(0xf7d4,0xdf76,0xdcf8,0xfbba),(0xe2d5,0xbb56,0xb763,0xfd72),(0xc34f,0x99a7,0x9591,0),(0xa70e,0x7b99,0x776a,0)],
    [(0,0,0,0),(0xed55,0xec98,0xec97,0xf1ea),(0xef5c,0xcd96,0xca37,0xf3f6),(0xd2db,0xaada,0xa6f1,0xf603),(0xb553,0x8b66,0x8760,0)],
    [(0,0,0,0),(0xe545,0xde44,0xdd91,0xea88),(0xe310,0xbcc2,0xb906,0xece9),(0xc439,0x9bdf,0x9803,0xef4b),(0xa8a0,0x7e8f,0x7a9c,0)],
    [(0,0,0,0),(0xddef,0xcd40,0xcba0,0xe3db),(0xd3c3,0xad07,0xa956,0xe690),(0xb6e5,0x8e56,0x8a8a,0xe946)],
    [(0,0,0,0),(0xd74e,0xbdb0,0xbb41,0xdde1),(0xc5cb,0x9ec7,0x9b24,0xe0ea),(0xaad7,0x8232,0x7e79,0)],
    [(0,0,0,0),(0xd161,0xaf89,0xac65,0xd899),(0xb91d,0x91f3,0x8e61,0xdbf5)],
    [(0,0,0,0),(0xc804,0xa25e,0x9ef3,0),(0xadb1,0x867f,0x82ff,0)],
    [(0,0,0,0),(0xbbfb,0x963d,0x92e2,0)],
    [(0xbf75,0xa5a2,0xa359,0),(0xb131,0x8b77,0x882f,0)],
    [(0xbbee,0x9ae5,0x9809,0)],
    [(0xb557,0x911a,0x8e08,0)]],?_⟩
  decide +kernel
lemma test38z3 : Pine.Trial 38 3 7 39 (Hazel.gate 38 3) := by
  refine ⟨0x278d0,0x124f8,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11c55,0xfa00,0xf68b,0),(0xf98b,0xd49b,0xd0f7,0),(0xda45,0xb323,0xaf5a,0),(0xbe52,0x9559,0x9175,0),(0xa587,0x7b06,0x770e,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1139a,0x11358,0x11358,0),(0x1144d,0xf6a8,0xf3c2,0),(0xf6af,0xd2a9,0xcf36,0),(0xd82e,0xb218,0xae84,0),(0xbcf8,0x9527,0x9179,0),(0xa4e0,0x7b9e,0x77de,0)],
    [(0,0,0,0),(0,0,0,0),(0x1084d,0x107e9,0x107e9,0),(0x10957,0x1064d,0x10601,0),(0x105da,0xe373,0xe02c,0),(0xe608,0xc172,0xbe06,0),(0xc991,0xa325,0x9f9e,0),(0xb04a,0x8855,0x84b9,0),(0x9a0a,0x70d0,0x6d25,0)],
    [(0,0,0,0),(0xfd1a,0xfc93,0xfc93,0x1019e),(0xfe7a,0xfdf3,0xfdf3,0x10300),(0xffda,0xf2e1,0xf1a5,0x10464),(0xf484,0xd178,0xce35,0),(0xd6c6,0xb1c8,0xae67,0),(0xbc47,0x95a8,0x9230,0),(0xa4df,0x7ce5,0x795c,0)],
    [(0,0,0,0),(0xf3b6,0xf30b,0xf30b,0xf944),(0xf56a,0xf4c0,0xf4c0,0xfafd),(0xf720,0xe105,0xdef9,0xfcb7),(0xe497,0xc111,0xbdd7,0),(0xc8db,0xa39a,0xa046,0),(0xb045,0x8993,0x862c,0),(0x9ab0,0x72cc,0x6f57,0)],
    [(0,0,0,0),(0xeb11,0xea43,0xea43,0xf1a5),(0xed1a,0xec4d,0xec4c,0xf3b4),(0xef24,0xd0ab,0xcdea,0xf5c3),(0xd609,0xb22f,0xaf00,0xf7d4),(0xbc3e,0x96db,0x9397,0),(0xa583,0x7ed9,0x7b86,0)],
    [(0,0,0,0),(0xe32a,0xe238,0xe237,0xeabd),(0xe586,0xdf16,0xde82,0xed21),(0xe3d4,0xc169,0xbe60,0xef86),(0xc8ce,0xa4c2,0xa1a2,0xf1ec),(0xb0e6,0x8b7f,0x884d,0),(0x9bf9,0x7571,0x7232,0)],
    [(0,0,0,0),(0xdbfc,0xdae5,0xdae4,0xe48a),(0xdeab,0xcf97,0xce44,0xe743),(0xd5f7,0xb34b,0xb04e,0xe9fd),(0xbcdd,0x98bf,0x95ae,0),(0xa6cb,0x8179,0x7e5a,0)],
    [(0,0,0,0),(0xd585,0xd449,0xd448,0xdf0a),(0xd885,0xc183,0xbf8b,0xe217),(0xc96a,0xa69c,0xa3ae,0xe526),(0xb22d,0x8e18,0x8b19,0),(0x9de5,0x78c1,0x75b6,0)],
    [(0,0,0,0),(0xcfc1,0xce61,0xce5f,0xda3b),(0xd312,0xb4d0,0xb248,0xdd9d),(0xbe23,0x9b51,0x9872,0xe100),(0xa8b7,0x84c4,0x81d8,0)],
    [(0,0,0,0),(0xcaad,0xc21d,0xc166,0xd61c),(0xcaae,0xa927,0xa669,0xd9d2),(0xb41a,0x915e,0x8e91,0),(0xa074,0x7cb9,0x79e1,0)],
    [(0,0,0,0),(0xc649,0xb631,0xb4e2,0xd2ab),(0xc010,0x9e91,0x9be3,0xd6b5),(0xab48,0x88b9,0x85ff,0)],
    [(0,0,0,0),(0xc291,0xab95,0xa9c2,0xcfe8),(0xb6ac,0x954f,0x92b3,0),(0xa3a6,0x815a,0x7eb3,0)],
    [(0,0,0,0),(0xbf85,0xa240,0x9ffb,0xcdd1),(0xae7d,0x8d58,0x8ace,0)],
    [(0,0,0,0),(0xb9e5,0x99ec,0x977e,0),(0xa77d,0x86a3,0x842c,0)],
    [(0xb635,0xa5eb,0xa4b0,0),(0xb258,0x92a0,0x9045,0)],
    [(0xb4d1,0x9e8b,0x9ce7,0),(0xabf9,0x8c95,0x8a4c,0)],
    [(0xb413,0x9860,0x9661,0)],
    [(0xb11b,0x9330,0x9114,0)]],?_⟩
  decide +kernel
lemma test38z4 : Pine.Trial 38 4 11 39 (Hazel.gate 38 4) := by
  refine ⟨0x278d0,0x1255c,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11d96,0xfedc,0xfc11,0),(0xfebc,0xdded,0xdaff,0),(0xe344,0xc0b3,0xbdaa,0),(0xcb01,0xa6f9,0xa3db,0),(0xb5cf,0x908f,0x8d61,0),(0xa38b,0x7d4b,0x7a11,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11442,0x113fd,0x113fd,0),(0x114f6,0xfa79,0xf825,0),(0xfad1,0xdadb,0xd818,0),(0xe024,0xbe8a,0xbbaf,0),(0xc8a3,0xa5ab,0xa2bd,0),(0xb429,0x900f,0x8d13,0),(0xa296,0x7d8f,0x7a88,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1096b,0x10903,0x10903,0),(0x10a77,0x107c8,0x1078c,0),(0x10780,0xe8e2,0xe643,0),(0xeb94,0xcb3c,0xc882,0),(0xd2e3,0xb119,0xae4a,0),(0xbd46,0x9a49,0x976b,0),(0xaa9d,0x86a2,0x83b8,0),(0x9ac9,0x7601,0x730e,0)],
    [(0,0,0,0),(0,0,0,0),(0xfeae,0xfe20,0xfe20,0x10499),(0x10010,0xff83,0xff82,0x105ff),(0x10173,0xf5ec,0xf4f1,0),(0xf79c,0xd88d,0xd5f5,0),(0xddb5,0xbd1f,0xba71,0),(0xc6f1,0xa515,0xa255,0),(0xb32c,0x9042,0x8d76,0),(0xa247,0x7e82,0x7bac,0)],
    [(0,0,0,0),(0xf409,0xf355,0xf355,0xfb53),(0xf5c0,0xf50d,0xf50c,0xfd0f),(0xf778,0xf6c5,0xf6c5,0xfecb),(0xf930,0xe597,0xe3f7,0x10088),(0xe91c,0xc9c1,0xc733,0),(0xd12a,0xb076,0xadd5,0),(0xbc45,0x9a72,0x97c3,0),(0xaa4b,0x878e,0x84d4,0),(0x9b22,0x77a6,0x74e4,0)],
    [(0,0,0,0),(0xeb87,0xeaad,0xeaad,0xf42b),(0xed92,0xecb9,0xecb9,0xf63e),(0xef9f,0xeec6,0xeec6,0xf851),(0xf1ac,0xd6bb,0xd48d,0xfa65),(0xdbf5,0xbc6f,0xb9ec,0),(0xc5ea,0xa534,0xa2a2,0),(0xb2d7,0x9126,0x8e88,0),(0xa29e,0x8021,0x7d7b,0)],
    [(0,0,0,0),(0xe3c3,0xe2c3,0xe2c2,0xedbb),(0xe622,0xe522,0xe522,0xf024),(0xe882,0xe2df,0xe26b,0xf28d),(0xe754,0xc902,0xc69e,0xf4f8),(0xd01e,0xb08a,0xae15,0),(0xbbec,0x9b4e,0x98cc,0),(0xaaa0,0x8927,0x869c,0),(0x9c1e,0x79f6,0x7763,0)],
    [(0,0,0,0),(0xdcb9,0xdb92,0xdb91,0xe801),(0xdf6a,0xde45,0xde44,0xeabf),(0xe21d,0xd4dc,0xd3d3,0xed7e),(0xdae3,0xbc77,0xba1f,0xf03f),(0xc58d,0xa606,0xa3a1,0),(0xb329,0x92b9,0x9049,0),(0xa39a,0x826d,0x7ff4,0)],
    [(0,0,0,0),(0xd666,0xd518,0xd517,0xe2fa),(0xd969,0xd81d,0xd81c,0xe60d),(0xdc6f,0xc83f,0xc6b5,0xe922),(0xcfbd,0xb152,0xaf09,0xec39),(0xbc3b,0x9cd9,0x9a84,0),(0xab9a,0x8b6d,0x890f,0),(0x9dbf,0x7cef,0x7a8b,0)],
    [(0,0,0,0),(0xd0c7,0xcf52,0xcf51,0xdea5),(0xd41c,0xd2a9,0xd2a8,0xe20d),(0xd774,0xbcfb,0xbb03,0xe578),(0xc5da,0xa78a,0xa54f,0),(0xb422,0x94f9,0x92b5,0),(0xa53a,0x8562,0x8317,0)],
    [(0,0,0,0),(0xcbda,0xca3e,0xca3c,0xdb01),(0xcf81,0xc80c,0xc77f,0xdebe),(0xd006,0xb2cd,0xb0ae,0xe27e),(0xbd33,0x9f13,0x9ce9,0),(0xad3a,0x8e5e,0x8c2c,0),(0xa002,0x8091,0x7e59,0)],
    [(0,0,0,0),(0xc79c,0xc5d9,0xc5d7,0xd80b),(0xcb94,0xbd90,0xbc8e,0xdc1e),(0xc6cf,0xa9bd,0xa7ac,0xe034),(0xb5c1,0x97e5,0x95cc,0),(0xa77e,0x8901,0x86e1,0)],
    [(0,0,0,0),(0xc40b,0xc222,0xc21f,0xd5c4),(0xc855,0xb45e,0xb2f8,0xda2c),(0xbed1,0xa1fa,0x9ffa,0),(0xaf7e,0x91f9,0x8ff2,0),(0xa2ea,0x84db,0x82ce,0)],
    [(0,0,0,0),(0xc127,0xbef4,0xbecd,0xd42a),(0xc5c1,0xac70,0xaab3,0xd8e9),(0xb806,0x9b7d,0x998d,0),(0xaa67,0x8d49,0x8b53,0)],
    [(0,0,0,0),(0xbeec,0xb681,0xb5ee,0xd33e),(0xc117,0xa58e,0xa3b6,0),(0xb269,0x963f,0x9460,0),(0xa676,0x89cd,0x87e9,0)],
    [(0,0,0,0),(0xbd5b,0xaf4c,0xae5e,0),(0xbaf2,0x9fbf,0x9df8,0),(0xadf5,0x9239,0x906c,0)],
    [(0,0,0,0),(0xbc72,0xa950,0xa814,0),(0xb5f9,0x9b2e,0x9976,0),(0xaaa7,0x8f67,0x8dab,0)],
    [(0,0,0,0),(0xbc30,0xa487,0xa309,0),(0xb229,0x97d2,0x962c,0)],
    [(0xb667,0xada6,0xad1b,0),(0xba30,0xa0c6,0x9f34,0),(0xaf7e,0x95aa,0x9414,0)],
    [(0xb720,0xa98f,0xa8bc,0),(0xb704,0x9e15,0x9c93,0)],
    [(0xb87f,0xa6a4,0xa595,0),(0xb4fc,0x9c94,0x9b24,0)],
    [(0xba84,0xa4e2,0xa3a1,0)],
    [(0xbb22,0xa429,0xa2db,0)]],?_⟩
  decide +kernel
lemma test37z1 : Pine.Trial 37 1 3 38 (Hazel.gate 37 1) := by
  refine ⟨0x278d0,0x12fe8,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x123a9,0xfa04,0xf4dc,0),(0xf7db,0xca26,0xc4a3,0),(0xd01d,0x9f00,0x993b,0)],
    [],
    [(0,0,0,0),(0x11bbd,0x11b86,0x11b86,0),(0x11c7a,0xf89a,0xf445,0),(0xf6f5,0xca69,0xc52b,0),(0xcffb,0xa031,0x9ab5,0)],
    [(0x10f14,0x10ec1,0x10ec1,0),(0x1102d,0x10d5d,0x10d05,0x111b6),(0x10b8f,0xe16b,0xdc75,0),(0xe2ff,0xb566,0xb02a,0),(0xbe4c,0x8dd0,0x8861,0)],
    [(0x103fd,0x1038c,0x1038c,0),(0x1056f,0xf615,0xf446,0x1076c),(0xf6c8,0xcb74,0xc67a,0),(0xd08c,0xa223,0x9cef,0)],
    [(0xf9b4,0xf928,0xf927,0),(0xfb80,0xe08f,0xdd76,0xfdec),(0xe38d,0xb748,0xb252,0xffbc),(0xbf90,0x908b,0x8b65,0)],
    [(0xf038,0xef8f,0xef8e,0),(0xf25c,0xccb7,0xc87f,0xf531),(0xd1d0,0xa4d2,0x9fe6,0xf75a)],
    [(0xe783,0xe00c,0xdf36,0),(0xe4d0,0xb9eb,0xb53a,0),(0xc185,0x9401,0x8f23,0)],
    [(0xdf92,0xcd1f,0xcb1a,0),(0xd3c6,0xa83f,0xa399,0)],
    [(0xd861,0xbbc5,0xb8b7,0),(0xc42a,0x9830,0x9399,0)],
    [(0xd1ee,0xabf1,0xa7fa,0)],
    [(0xc781,0x9d19,0x98c6,0)]],?_⟩
  decide +kernel
lemma test37z2 : Pine.Trial 37 2 4 38 (Hazel.gate 37 2) := by
  refine ⟨0x278d0,0x129a8,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11f41,0xf8c8,0xf46c,0),(0xf7a9,0xcdd8,0xc937,0),(0xd3f0,0xa752,0xa27e,0),(0xb3de,0x84ea,0x7ff1,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x116c5,0x11685,0x11685,0),(0x11782,0xf64f,0xf2a6,0),(0xf5b6,0xccf3,0xc88e,0),(0xd2ca,0xa760,0xa2cc,0),(0xb379,0x85d9,0x8123,0)],
    [(0,0,0,0),(0x10aa6,0x10a44,0x10a44,0),(0x10bbf,0x1089f,0x10847,0),(0x107b0,0xe0f1,0xdcc7,0),(0xe349,0xb9b9,0xb55a,0),(0xc292,0x96a7,0x9221,0),(0xa557,0x7777,0x72d5,0)],
    [(0,0,0,0),(0x10017,0xff94,0xff94,0x10373),(0x1018b,0xf317,0xf189,0x104ea),(0xf47e,0xccd7,0xc8af,0),(0xd258,0xa830,0xa3dc,0),(0xb3c3,0x8783,0x830f,0)],
    [(0,0,0,0),(0xf658,0xf5b2,0xf5b2,0xfa76),(0xf825,0xdf42,0xdca7,0xfc47),(0xe2d0,0xba78,0xb657,0xfe19),(0xc2d9,0x9844,0x93ff,0),(0xa653,0x79e4,0x7585,0)],
    [(0,0,0,0),(0xed63,0xec9b,0xec9b,0xf23e),(0xef89,0xcd0f,0xc98a,0xf46a),(0xd29b,0xa9c0,0xa5aa,0xf696),(0xb4be,0x89e7,0x85b4,0)],
    [(0,0,0,0),(0xe536,0xde05,0xdd49,0xeac8),(0xe30e,0xbbf9,0xb814,0xed4d),(0xc3d1,0x9a9e,0x9698,0xefd4),(0xa7fd,0x7d08,0x78e9,0)],
    [(0,0,0,0),(0xddcc,0xccbc,0xcb09,0xe412),(0xd391,0xac0e,0xa836,0xe6f0),(0xb667,0x8d03,0x890f,0xe9d0)],
    [(0,0,0,0),(0xd722,0xbcfc,0xba72,0xde19),(0xc57a,0x9db2,0x99ea,0xe150),(0xaa54,0x80e1,0x7d02,0)],
    [(0,0,0,0),(0xd136,0xaeb8,0xab73,0xd8db),(0xb8c1,0x90d7,0x8d21,0xdc6a)],
    [(0,0,0,0),(0xc7d5,0xa180,0x9df4,0),(0xad5a,0x8570,0x81ce,0)],
    [(0xc362,0xb104,0xaf52,0),(0xbbc9,0x9562,0x91e8,0)],
    [(0xbf4a,0xa4fc,0xa29d,0),(0xb10e,0x8ab3,0x874d,0)],
    [(0xbbe5,0x9a53,0x975d,0)],
    [(0xb571,0x90ab,0x8d80,0)]],?_⟩
  decide +kernel
lemma test37z3 : Pine.Trial 37 3 8 38 (Hazel.gate 37 3) := by
  refine ⟨0x278d0,0x126ec,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11dd5,0xfae6,0xf74c,0),(0xfa6b,0xd4c5,0xd0f9,0),(0xdab5,0xb2ca,0xaed7,0),(0xbe81,0x94b1,0x90a1,0),(0xa5a0,0x7a3e,0x761a,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x114c0,0x1147b,0x1147b,0),(0x1157e,0xf759,0xf456,0),(0xf762,0xd2b3,0xcf1c,0),(0xd87f,0xb1ae,0xadf4,0),(0xbd12,0x947b,0x90a6,0),(0xa4ef,0x7adf,0x76f8,0)],
    [(0,0,0,0),(0,0,0,0),(0x10923,0x108b9,0x108b9,0),(0x10a3d,0x10735,0x106e8,0),(0x106bc,0xe3bc,0xe054,0),(0xe675,0xc134,0xbda5,0),(0xc9b8,0xa294,0x9ee8,0),(0xb056,0x87a0,0x83de,0),(0x9a23,0x7023,0x6c52,0)],
    [(0,0,0,0),(0xfda2,0xfd13,0xfd13,0x1026c),(0xff17,0xfe88,0xfe88,0x103e4),(0x1008c,0xf35e,0xf217,0x1055c),(0xf516,0xd16e,0xce0c,0),(0xd700,0xb158,0xadd6,0),(0xbc57,0x9504,0x9169,0),(0xa4ee,0x7c3a,0x788d,0)],
    [(0,0,0,0),(0xf40b,0xf356,0xf356,0xf9ef),(0xf5da,0xf526,0xf525,0xfbc3),(0xf7a9,0xe12e,0xdf0f,0xfd97),(0xe4ee,0xc0cc,0xbd73,0),(0xc8f7,0xa30f,0x9f9b,0),(0xb050,0x88f0,0x8569,0),(0x9ad3,0x723c,0x6ea6,0)],
    [(0,0,0,0),(0xeb3f,0xea65,0xea64,0xf238),(0xed67,0xec8d,0xec8d,0xf466),(0xef90,0xd096,0xcdbc,0xf696),(0xd639,0xb1c5,0xae79,0),(0xbc4e,0x9649,0x92e7,0),(0xa59b,0x7e4b,0x7ad9,0)],
    [(0,0,0,0),(0xe33c,0xe23b,0xe23a,0xeb43),(0xe5bc,0xdf2a,0xde90,0xedcb),(0xe41f,0xc129,0xbe05,0xf055),(0xc8e9,0xa448,0xa10c,0),(0xb0fb,0x8af9,0x87aa,0),(0x9c2f,0x750a,0x71ae,0)],
    [(0,0,0,0),(0xdbfc,0xdad5,0xdad4,0xe50d),(0xded3,0xcf7b,0xce1c,0xe7ef),(0xd626,0xb2f2,0xafdb,0xead4),(0xbcf6,0x9849,0x951e,0),(0xa6f6,0x8113,0x7dd9,0)],
    [(0,0,0,0),(0xd57e,0xd430,0xd42e,0xdf95),(0xd8ab,0xc14c,0xbf42,0xe2d1),(0xc98e,0xa63e,0xa338,0xe60f),(0xb255,0x8dba,0x8aa2,0),(0x9e38,0x788b,0x7568,0)],
    [(0,0,0,0),(0xcfbc,0xce48,0xce46,0xdad8),(0xd340,0xb490,0xb1f4,0xde6d),(0xbe4f,0x9b02,0x980d,0xe205),(0xa900,0x848f,0x818c,0)],
    [(0,0,0,0),(0xcab6,0xc1f8,0xc13b,0xd6d5),(0xcae6,0xa8ef,0xa61d,0xdac4),(0xb45f,0x9131,0x8e4f,0),(0xa0ed,0x7cc0,0x79d2,0)],
    [(0,0,0,0),(0xc669,0xb610,0xb4b7,0xd38a),(0xc059,0x9e73,0x9bb3,0xd7d3),(0xabb7,0x88c0,0x85f3,0)],
    [(0,0,0,0),(0xc2d2,0xab8a,0xa9aa,0xd0f7),(0xb718,0x955e,0x92b0,0),(0xa450,0x81a7,0x7eee,0)],
    [(0,0,0,0),(0xbff0,0xa25d,0xa009,0xcf1b),(0xaf1d,0x8da5,0x8b0b,0)],
    [(0,0,0,0),(0xba81,0x9a40,0x97c5,0),(0xa861,0x8740,0x84ba,0)],
    [(0xb6c4,0xa649,0xa507,0),(0xb332,0x933d,0x90d5,0)],
    [(0xb5a2,0x9f2d,0x9d80,0),(0xad20,0x8d8c,0x8b38,0)],
    [(0xb530,0x9956,0x974e,0)],
    [(0xb290,0x948a,0x9266,0)]],?_⟩
  decide +kernel
lemma test37z4 : Pine.Trial 37 4 10 38 (Hazel.gate 37 4) := by
  refine ⟨0x278d0,0x12750,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11f73,0x10057,0xfd75,0),(0x10033,0xdeef,0xdbe8,0),(0xe483,0xc172,0xbe4e,0),(0xcc35,0xa7a5,0xa46b,0),(0xb721,0x9155,0x8e0b,0),(0xa523,0x7e56,0x7b01,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x115ba,0x11572,0x11572,0),(0x11679,0xfbad,0xf948,0),(0xfc0a,0xdbaa,0xd8d1,0),(0xe132,0xbf25,0xbc33,0),(0xc9b1,0xa641,0xa33b,0),(0xb561,0x90cc,0x8db7,0),(0xa41f,0x7e9d,0x7b7d,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10a9a,0x10a2b,0x10a2b,0),(0x10bb6,0x10913,0x108d7,0),(0x108c2,0xe9c7,0xe714,0),(0xec9a,0xcbda,0xc90b,0),(0xd3da,0xb1a1,0xaebd,0),(0xbe59,0x9ae9,0x97f5,0),(0xabf2,0x8784,0x8484,0),(0x9c87,0x774e,0x7445,0)],
    [(0,0,0,0),(0,0,0,0),(0xff93,0xfefd,0xfefd,0x105dc),(0x1010b,0x10075,0x10075,0x10757),(0x10283,0xf6e1,0xf5e0,0),(0xf8a2,0xd937,0xd68c,0),(0xde9d,0xbda2,0xbae0,0),(0xc7e4,0xa5a0,0xa2cc,0),(0xb454,0x9101,0x8e1f,0),(0xa3cb,0x7f9d,0x7cb2,0)],
    [(0,0,0,0),(0xf4a7,0xf3e9,0xf3e9,0xfc63),(0xf679,0xf5bb,0xf5bb,0xfe3a),(0xf84b,0xf78e,0xf78d,0x10012),(0xfa1e,0xe64e,0xe4a3,0x101eb),(0xe9fb,0xca47,0xc7a6,0),(0xd206,0xb0f3,0xae40,0),(0xbd47,0x9b13,0x9851,0),(0xab9b,0x887d,0x85b0,0),(0x9ce5,0x790b,0x7636,0)],
    [(0,0,0,0),(0xebff,0xeb19,0xeb18,0xf52a),(0xee2a,0xed44,0xed44,0xf75d),(0xf056,0xef71,0xef70,0xf991),(0xf283,0xd749,0xd50d,0xfbc5),(0xdcc1,0xbce6,0xba53,0),(0xc6cd,0xa5bf,0xa31d,0),(0xb3fa,0x91f1,0x8f42,0),(0xa427,0x8154,0x7e9c,0)],
    [(0,0,0,0),(0xe420,0xe311,0xe310,0xeeb4),(0xe6a3,0xe595,0xe594,0xf142),(0xe928,0xe375,0xe2fe,0xf3d1),(0xe818,0xc97b,0xc709,0xf661),(0xd0ea,0xb107,0xae83,0),(0xbce9,0x9bfb,0x996a,0),(0xabf4,0x8a2d,0x8793,0),(0x9df0,0x7b7d,0x78db,0)],
    [(0,0,0,0),(0xdd06,0xdbce,0xdbcc,0xe8fe),(0xdfe1,0xdeaa,0xdea8,0xebe6),(0xe2bd,0xd557,0xd447,0xeed0),(0xdb9f,0xbced,0xba89,0xf1bc),(0xc66b,0xa69d,0xa42a,0),(0xb450,0x939a,0x911c,0),(0xa531,0x83c1,0x813a,0)],
    [(0,0,0,0),(0xd6ad,0xd54c,0xd54a,0xe405),(0xd9df,0xd87f,0xd87e,0xe749),(0xdd13,0xc8b3,0xc720,0xea8e),(0xd083,0xb1db,0xaf85,0),(0xbd3d,0x9d9d,0x9b3b,0),(0xacfd,0x8c95,0x8a2a,0),(0x9fa9,0x7ea3,0x7c32,0)],
    [(0,0,0,0),(0xd113,0xcf89,0xcf87,0xdfca),(0xd49c,0xd313,0xd311,0xe367),(0xd827,0xbd7b,0xbb79,0xe707),(0xc6bc,0xa837,0xa5f2,0),(0xb558,0x95fc,0x93ad,0),(0xa6e9,0x86e2,0x848c,0)],
    [(0,0,0,0),(0xcc35,0xca81,0xca7f,0xdc49),(0xd014,0xc887,0xc7f7,0xe041),(0xd0d0,0xb36b,0xb143,0xe43c),(0xbe42,0x9ff8,0x9dc4,0),(0xaeb5,0x8fb2,0x8d76,0),(0xa20f,0x827b,0x803a,0)],
    [(0,0,0,0),(0xc810,0xc633,0xc631,0xd981),(0xcc45,0xbe23,0xbd1c,0xddd4),(0xc7c0,0xaa8b,0xa873,0),(0xb70f,0x9914,0x96f3,0),(0xa950,0x8ab7,0x8890,0)],
    [(0,0,0,0),(0xc4a3,0xc29d,0xc29a,0xd772),(0xc92e,0xb51b,0xb3af,0xdc20),(0xbff9,0xa30a,0xa104,0),(0xb11d,0x9384,0x9175,0),(0xa523,0x8706,0x84f2,0)],
    [(0,0,0,0),(0xc1eb,0xbfa6,0xbf7d,0xd61c),(0xc6cc,0xad69,0xaba7,0),(0xb977,0x9ce2,0x9aed,0),(0xac65,0x8f40,0x8d45,0)],
    [(0,0,0,0),(0xbfe7,0xb768,0xb6d3,0xd57d),(0xc262,0xa6d4,0xa4f8,0),(0xb433,0x9809,0x9626,0),(0xa8e6,0x8c43,0x8a5b,0)],
    [(0,0,0,0),(0xbe97,0xb07b,0xaf8a,0),(0xbc8f,0xa164,0x9f9a,0),(0xb02a,0x947b,0x92ab,0)],
    [(0,0,0,0),(0xbdf8,0xaad6,0xa998,0),(0xb7fa,0x9d42,0x9b8a,0),(0xad57,0x9232,0x9075,0)],
    [(0xb7d4,0xb45d,0xb424,0),(0xbe0a,0xa676,0xa4f7,0),(0xb49e,0x9a69,0x98c2,0)],
    [(0xb840,0xaf78,0xaeeb,0),(0xbc72,0xa32f,0xa19f,0),(0xb279,0x98d3,0x973e,0)],
    [(0xb95c,0xabd4,0xab01,0),(0xb9c4,0xa10a,0x9f8a,0)],
    [(0xbb27,0xa96e,0xa860,0),(0xb84c,0xa027,0x9eb9,0)],
    [(0xbda4,0xa841,0xa703,0)],
    [(0xbed2,0xa82e,0xa6e6,0)]],?_⟩
  decide +kernel
lemma test36z1 : Pine.Trial 36 1 3 37 (Hazel.gate 36 1) := by
  refine ⟨0x278d0,0x131dc,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1250d,0xfa65,0xf4f6,0),(0xf81f,0xc92e,0xc35c,0),(0xcf7d,0x9cfa,0x96e1,0)],
    [],
    [(0,0,0,0),(0x11cd5,0x11c9a,0x11c9a,0),(0x11d9d,0xf8e3,0xf454,0),(0xf72b,0xc974,0xc3ed,0),(0xcf5a,0x9e3e,0x9875,0)],
    [(0x10fc9,0x10f71,0x10f70,0),(0x110f3,0x10e24,0x10dcb,0x11295),(0x10c40,0xe112,0xdbd9,0),(0xe2c2,0xb3f4,0xae70,0),(0xbd59,0x8b87,0x85cd,0)],
    [(0x10467,0x103f0,0x103f0,0),(0x105f1,0xf63a,0xf453,0x1080d),(0xf6fb,0xca8f,0xc553,0),(0xcff4,0xa04e,0x9ad4,0)],
    [(0xf9e2,0xf94d,0xf94c,0),(0xfbca,0xe02c,0xdcea,0xfe5b),(0xe359,0xb5f3,0xb0bb,0x10047),(0xbeb1,0x8e6e,0x8903,0)],
    [(0xf034,0xef81,0xef80,0),(0xf279,0xcbe7,0xc778,0xf57a),(0xd14b,0xa328,0x9dfb,0xf7c5)],
    [(0xe75a,0xdfa9,0xdec6,0),(0xe4af,0xb8c0,0xb3d3,0),(0xc0c3,0x921a,0x8cfd,0)],
    [(0xdf4e,0xcc5d,0xca3d,0),(0xd35f,0xa6cb,0xa1ea,0)],
    [(0xd80f,0xbabd,0xb788,0),(0xc391,0x968b,0x91bb,0)],
    [(0xd198,0xaab9,0xa692,0)],
    [(0xc71b,0x9bc1,0x973c,0)]],?_⟩
  decide +kernel
lemma test36z2 : Pine.Trial 36 2 4 37 (Hazel.gate 36 2) := by
  refine ⟨0x278d0,0x12b38,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x120aa,0xf95d,0xf4ca,0),(0xf82f,0xcd61,0xc884,0),(0xd3cd,0xa612,0xa0ff,0),(0xb346,0x831f,0x7de4,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x117d8,0x11794,0x11794,0),(0x118a0,0xf6bb,0xf2e6,0),(0xf61e,0xcc6c,0xc7d1,0),(0xd295,0xa621,0xa154,0),(0xb2da,0x841c,0x7f2b,0)],
    [(0,0,0,0),(0x10b5d,0x10af6,0x10af6,0),(0x10c87,0x10967,0x1090d,0),(0x1086c,0xe0d8,0xdc7c,0),(0xe354,0xb8cf,0xb43b,0),(0xc220,0x952b,0x906d,0),(0xa499,0x759f,0x70c4,0)],
    [(0,0,0,0),(0x1008c,0x10001,0x10000,0x1041d),(0x10216,0xf355,0xf1b6,0x105ab),(0xf4d2,0xcc4e,0xc7f4,0),(0xd21d,0xa6fd,0xa275,0),(0xb32a,0x85e1,0x8137,0)],
    [(0,0,0,0),(0xf696,0xf5e7,0xf5e6,0xfaf6),(0xf880,0xdf12,0xdc59,0xfce4),(0xe2d4,0xb999,0xb548,0xfed2),(0xc26c,0x96e2,0x926a,0),(0xa5a5,0x7833,0x73a0,0)],
    [(0,0,0,0),(0xed78,0xeca4,0xeca3,0xf29f),(0xefbf,0xcc8b,0xc8de,0xf4ed),(0xd263,0xa8a6,0xa462,0xf73b),(0xb433,0x886b,0x8407,0)],
    [(0,0,0,0),(0xe52d,0xddcb,0xdd05,0xeb16),(0xe316,0xbb32,0xb722,0xedc3),(0xc373,0x9960,0x952d,0xf071),(0xa768,0x7b88,0x773b,0)],
    [(0,0,0,0),(0xddb0,0xcc3b,0xca75,0xe458),(0xd368,0xab18,0xa717,0xe763),(0xb5f7,0x8bb8,0x8799,0)],
    [(0,0,0,0),(0xd6ff,0xbc4c,0xb9a7,0xde62),(0xc536,0x9ca5,0x98b5,0xe1cc),(0xa9e4,0x7f9e,0x7b95,0)],
    [(0,0,0,0),(0xd117,0xadef,0xaa89,0xd933),(0xb874,0x8fc8,0x8bec,0xdcfa)],
    [(0,0,0,0),(0xc7b5,0xa0ae,0x9cff,0),(0xad18,0x8473,0x80ae,0)],
    [(0xc32b,0xb069,0xaea5,0),(0xbbac,0x949a,0x90ff,0)],
    [(0xbf31,0xa469,0xa1f3,0),(0xb105,0x8a09,0x8684,0)],
    [(0xbbf6,0x99da,0x96ca,0)],
    [(0xb5ac,0x905e,0x8d18,0)]],?_⟩
  decide +kernel
lemma test36z3 : Pine.Trial 36 3 8 37 (Hazel.gate 36 3) := by
  refine ⟨0x278d0,0x1287c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11f75,0xfbe7,0xf828,0),(0xfb65,0xd505,0xd10f,0),(0xdb41,0xb287,0xae68,0),(0xbed0,0x9423,0x8fe6,0),(0xa5e0,0x7998,0x7545,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x115fe,0x115b4,0x115b4,0),(0x116c7,0xf820,0xf4ff,0),(0xf82c,0xd2d0,0xcf14,0),(0xd8e8,0xb158,0xad77,0),(0xbd4b,0x93e9,0x8feb,0),(0xa525,0x7a43,0x7632,0)],
    [(0,0,0,0),(0,0,0,0),(0x10a0c,0x1099c,0x1099c,0),(0x10b38,0x10834,0x107e6,0),(0x107b2,0xe418,0xe08e,0),(0xe6f8,0xc108,0xbd55,0),(0xc9f9,0xa218,0x9e46,0),(0xb083,0x8708,0x8320,0),(0x9a69,0x6f9f,0x6ba7,0)],
    [(0,0,0,0),(0xfe38,0xfda1,0xfda0,0x1034f),(0xffc4,0xff2d,0xff2d,0x104de),(0x10151,0xf3ed,0xf299,0x1066e),(0xf5bb,0xd175,0xcdf2,0),(0xd752,0xb0fc,0xad57,0),(0xbc84,0x9479,0x90bb,0),(0xa523,0x7bb2,0x77e1,0)],
    [(0,0,0,0),(0xf46c,0xf3ad,0xf3ad,0xfaaf),(0xf658,0xf599,0xf598,0xfca0),(0xf844,0xe167,0xdf33,0xfe91),(0xe559,0xc099,0xbd20,0),(0xc92c,0xa29a,0x9f06,0),(0xb07d,0x886c,0x84c3,0),(0x9b23,0x71d9,0x6e21,0)],
    [(0,0,0,0),(0xeb79,0xea91,0xea91,0xf2e0),(0xedc3,0xecdb,0xecdb,0xf531),(0xf00d,0xd091,0xcd9d,0xf784),(0xd67d,0xb16e,0xae04,0),(0xbc7a,0x95d2,0x9251,0),(0xa5db,0x7de3,0x7a51,0)],
    [(0,0,0,0),(0xe359,0xe249,0xe248,0xebdf),(0xe600,0xdf4d,0xdead,0xee90),(0xe47d,0xc0fa,0xbdbb,0xf142),(0xc91d,0xa3e7,0xa08e,0),(0xb132,0x8a95,0x8729,0),(0x9c94,0x74d2,0x7158,0)],
    [(0,0,0,0),(0xdc09,0xdad0,0xdacf,0xe5a9),(0xdf0c,0xcf6e,0xce03,0xe8b9),(0xd66a,0xb2ae,0xaf7d,0xebcc),(0xbd2c,0x97f1,0x94ac,0),(0xa74b,0x80d6,0x7d81,0)],
    [(0,0,0,0),(0xd585,0xd423,0xd421,0xe03c),(0xd8e4,0xc127,0xbf0c,0xe3ab),(0xc9cc,0xa5fb,0xa2dc,0xe71d),(0xb2a2,0x8d81,0x8a50,0),(0x9ebc,0x788a,0x754d,0)],
    [(0,0,0,0),(0xcfca,0xce3f,0xce3d,0xdb95),(0xd384,0xb468,0xb1b8,0xdf64),(0xbe9a,0x9ad5,0x97c9,0),(0xa974,0x8489,0x816f,0)],
    [(0,0,0,0),(0xcad5,0xc1e9,0xc125,0xd7b4),(0xcb39,0xa8d6,0xa5ef,0xdbe1),(0xb4cb,0x912e,0x8e37,0),(0xa19c,0x7d00,0x79fd,0)],
    [(0,0,0,0),(0xc6a3,0xb60a,0xb4a6,0xd496),(0xc0c4,0x9e7c,0x9ba8,0xd923),(0xac56,0x88fb,0x861b,0)],
    [(0,0,0,0),(0xc333,0xaba2,0xa9b5,0xd23a),(0xb7ae,0x959c,0x92dd,0),(0xa534,0x8233,0x7f69,0)],
    [(0,0,0,0),(0xc082,0xa2a5,0xa043,0),(0xaff1,0x8e2c,0x8b83,0)],
    [(0,0,0,0),(0xbb4c,0x9aca,0x9841,0),(0xa984,0x8823,0x8591,0)],
    [(0xb781,0xa6d9,0xa590,0),(0xb445,0x941c,0x91a8,0)],
    [(0xb6ab,0xa00b,0x9e56,0),(0xae8e,0x8ed1,0x8c73,0)],
    [(0xb68f,0x9a95,0x9886,0)],
    [(0xb452,0x963d,0x9412,0)]],?_⟩
  decide +kernel
lemma test36z4 : Pine.Trial 36 4 12 37 (Hazel.gate 36 4) := by
  refine ⟨0x278d0,0x12944,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1217b,0x101fe,0xff04,0),(0x101d5,0xe01f,0xdcfe,0),(0xe5f3,0xc263,0xbf25,0),(0xcda4,0xa88d,0xa538,0),(0xb8bb,0x9266,0x8eff,0),(0xa714,0x7fbe,0x7c4b,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11755,0x11708,0x11708,0),(0x11820,0xfd08,0xfa90,0x11b95),(0xfd69,0xdca2,0xd9b3,0),(0xe26c,0xbfef,0xbce5,0),(0xcaf7,0xa710,0xa3f2,0),(0xb6de,0x91d1,0x8ea4,0),(0xa5ff,0x8006,0x7cce,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10be6,0x10b70,0x10b70,0),(0x10d14,0x10a80,0x10a44,0),(0x10a24,0xeacf,0xe808,0),(0xedc7,0xcca2,0xc9be,0),(0xd501,0xb25d,0xaf63,0),(0xbfa8,0x9bca,0x98bf,0),(0xad95,0x88b9,0x85a2,0),(0x9ea7,0x7902,0x75e2,0)],
    [(0,0,0,0),(0,0,0,0),(0x10093,0xfff4,0xfff3,0x10742),(0x10222,0x10183,0x10183,0x108d5),(0x103b1,0xf7f6,0xf6ee,0),(0xf9ca,0xda05,0xd747,0),(0xdfad,0xbe52,0xbb7c,0),(0xc90d,0xa664,0xa37b,0),(0xb5c0,0x9207,0x8f12,0),(0xa5a5,0x8113,0x7e14,0)],
    [(0,0,0,0),(0xf55c,0xf492,0xf491,0xfd95),(0xf74a,0xf681,0xf681,0xff8a),(0xf939,0xf871,0xf870,0x1017f),(0xfb29,0xe724,0xe56e,0),(0xeafe,0xcaf3,0xc841,0),(0xd310,0xb1a2,0xaedd,0),(0xbe85,0x9bf5,0x9920,0),(0xad37,0x89be,0x86df,0),(0x9f09,0x7ad9,0x77f1,0)],
    [(0,0,0,0),(0xec8d,0xeb98,0xeb97,0xf64c),(0xeeda,0xede6,0xede5,0xf8a2),(0xf128,0xf035,0xf034,0xfaf9),(0xf377,0xd7f8,0xd5af,0xfd51),(0xddb4,0xbd88,0xbae5,0),(0xc7e4,0xa684,0xa3d0,0),(0xb560,0x9305,0x9045,0),(0xa606,0x82e4,0x801b,0)],
    [(0,0,0,0),(0xe492,0xe373,0xe372,0xefd1),(0xe73d,0xe61f,0xe61e,0xf288),(0xe9ea,0xe428,0xe3ae,0xf540),(0xe8fc,0xca19,0xc798,0xf7fa),(0xd1e1,0xb1b6,0xaf23,0),(0xbe20,0x9ce9,0x9a49,0),(0xad96,0x8b88,0x88de,0),(0xa025,0x7d70,0x7abe,0)],
    [(0,0,0,0),(0xdd69,0xdc1e,0xdc1d,0xea22),(0xe071,0xdf27,0xdf26,0xed39),(0xe37b,0xd5f3,0xd4dd,0xf053),(0xdc7f,0xbd8f,0xbb1d,0xf36e),(0xc77b,0xa76e,0xa4ed,0),(0xb5bb,0x94c7,0x923c,0),(0xa720,0x8576,0x82e2,0)],
    [(0,0,0,0),(0xd70d,0xd596,0xd595,0xe53c),(0xda71,0xd8fc,0xd8fb,0xe8b4),(0xddd8,0xc94c,0xc7b1,0xec2e),(0xd174,0xb295,0xb034,0),(0xbe79,0x9ea4,0x9c37,0),(0xaeae,0x8e14,0x8b9e,0),(0xa1f8,0x80c5,0x7e49,0)],
    [(0,0,0,0),(0xd17b,0xcfd9,0xcfd7,0xe11f),(0xd53b,0xd39a,0xd398,0xe4f7),(0xd8fe,0xbe27,0xbc1c,0xe8d2),(0xc7d1,0xa920,0xa6d1,0),(0xb6d2,0x974d,0x94f4,0),(0xa8f3,0x88c7,0x8667,0)],
    [(0,0,0,0),(0xccb0,0xcae2,0xcadf,0xddc7),(0xd0cc,0xc928,0xc895,0xe200),(0xd1c6,0xb43e,0xb20d,0xe63c),(0xbf8e,0xa123,0x9ee7,0),(0xb081,0x9161,0x8f1d,0),(0xa484,0x84d9,0x8290,0)],
    [(0,0,0,0),(0xc8a9,0xc6b0,0xc6ad,0xdb35),(0xcd20,0xbee4,0xbdd8,0xdfce),(0xc8e4,0xab97,0xa978,0),(0xb8a5,0x9a95,0x986d,0),(0xab80,0x8cd8,0x8aa9,0)],
    [(0,0,0,0),(0xc565,0xc340,0xc33c,0xd967),(0xca37,0xb610,0xb49f,0xde61),(0xc160,0xa465,0xa258,0),(0xb30e,0x956e,0x935a,0),(0xa7c9,0x89ab,0x8792,0)],
    [(0,0,0,0),(0xc2e1,0xc08a,0xc05f,0xd85d),(0xc80f,0xaea4,0xacdf,0),(0xbb32,0x9e9d,0x9ca4,0),(0xaec6,0x91a7,0x8fa8,0)],
    [(0,0,0,0),(0xc11b,0xb88b,0xb7f5,0xd816),(0xc3ee,0xa868,0xa68a,0),(0xb656,0x9a39,0x9854,0),(0xabc7,0x8f39,0x8d4f,0)],
    [(0,0,0,0),(0xc014,0xb1f0,0xb0fe,0),(0xbe7b,0xa366,0xa19a,0),(0xb2c6,0x9733,0x9562,0)],
    [(0,0,0,0),(0xbfc9,0xacb1,0xab72,0),(0xba58,0x9fc4,0x9e0b,0),(0xb07f,0x9585,0x93c8,0)],
    [(0xb9a1,0xb61a,0xb5e0,0),(0xc03a,0xa8c9,0xa74b,0),(0xb781,0x9d7d,0x9bd8,0)],
    [(0xba71,0xb1a6,0xb119,0),(0xbf17,0xa60d,0xa47f,0),(0xb5f3,0x9c8e,0x9afc,0)],
    [(0xbbfb,0xae85,0xadb3,0),(0xbcf8,0xa486,0xa30a,0)],
    [(0xbe41,0xacb4,0xaba9,0),(0xbc23,0xa455,0xa2ec,0)],
    [(0xc143,0xac30,0xaaf7,0)],
    [(0xc312,0xacda,0xab98,0)]],?_⟩
  decide +kernel
lemma test35z1 : Pine.Trial 35 1 3 36 (Hazel.gate 35 1) := by
  refine ⟨0x278d0,0x133d0,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12687,0xfad1,0xf515,0),(0xf86b,0xc82c,0xc205,0),(0xcedc,0x9ade,0x946a,0)],
    [],
    [(0,0,0,0),(0x11dfd,0x11dbf,0x11dbf,0),(0x11ed2,0xf934,0xf466,0),(0xf767,0xc876,0xc2a1,0),(0xceb6,0x9c37,0x961a,0)],
    [(0x11089,0x1102b,0x1102a,0),(0x111c5,0x10efa,0x10e9e,0x11382),(0x10cfe,0xe0b9,0xdb38,0),(0xe287,0xb273,0xaca1,0),(0xbc62,0x8929,0x831d,0)],
    [(0x104d9,0x1045b,0x1045a,0),(0x1067b,0xf663,0xf462,0x108ba),(0xf734,0xc9a3,0xc41e,0),(0xcf5a,0x9e69,0x98a2,0)],
    [(0xfa13,0xf975,0xf975,0),(0xfc1a,0xdfc8,0xdc5a,0xfed5),(0xe327,0xb493,0xaf14,0x100e0),(0xbdcf,0x8c3f,0x868a,0)],
    [(0xf033,0xef74,0xef74,0),(0xf29c,0xcb12,0xc668,0xf5cd),(0xd0c6,0xa171,0x9bff,0xf83d)],
    [(0xe732,0xdf43,0xde53,0),(0xe492,0xb78d,0xb260,0),(0xc003,0x9027,0x8ac7,0)],
    [(0xdf0e,0xcb98,0xc95a,0),(0xd2fc,0xa54f,0xa030,0)],
    [(0xd7c1,0xb9b1,0xb652,0),(0xc2fd,0x94e0,0x8fd3,0)],
    [(0xd149,0xa97f,0xa524,0)],
    [(0xc6be,0x9a6a,0x95ae,0)]],?_⟩
  decide +kernel
lemma test35z2 : Pine.Trial 35 2 4 36 (Hazel.gate 35 2) := by
  refine ⟨0x278d0,0x12cc8,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1222d,0xfa04,0xf537,0),(0xf8c7,0xccef,0xc7d2,0),(0xd3b7,0xa4d2,0x9f7b,0),(0xb2ba,0x8152,0x7bd2,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x118fe,0x118b6,0x118b6,0),(0x119d3,0xf736,0xf331,0),(0xf694,0xcbe9,0xc714,0),(0xd26b,0xa4e1,0x9fd6,0),(0xb248,0x8260,0x7d2f,0)],
    [(0,0,0,0),(0x10c22,0x10bb5,0x10bb4,0),(0x10d5f,0x10a40,0x109e3,0),(0x10938,0xe0c6,0xdc35,0),(0xe36a,0xb7e7,0xb31a,0),(0xc1ba,0x93ae,0x8eb5,0),(0xa3eb,0x73cb,0x6eb3,0)],
    [(0,0,0,0),(0x1010b,0x10077,0x10077,0x104d7),(0x102ae,0xf39e,0xf1eb,0x1067e),(0xf533,0xcbc8,0xc73a,0),(0xd1ec,0xa5cc,0xa10c,0),(0xb29d,0x8442,0x7f5f,0)],
    [(0,0,0,0),(0xf6dd,0xf623,0xf622,0xfb84),(0xf8e6,0xdee9,0xdc0f,0xfd91),(0xe2e2,0xb8bd,0xb439,0),(0xc20a,0x9581,0x90d4,0),(0xa507,0x7689,0x71bf,0)],
    [(0,0,0,0),(0xed94,0xecb3,0xecb2,0xf30f),(0xf000,0xcc0a,0xc833,0xf582),(0xd237,0xa78f,0xa319,0xf7f6),(0xb3b7,0x86f5,0x825e,0)],
    [(0,0,0,0),(0xe52b,0xdd96,0xdcc7,0xeb74),(0xe328,0xba70,0xb632,0xee4c),(0xc322,0x9829,0x93c6,0),(0xa6e6,0x7a14,0x7596,0)],
    [(0,0,0,0),(0xdd9d,0xcbc0,0xc9e5,0xe4b0),(0xd34c,0xaa29,0xa5fb,0xe7ed),(0xb596,0x8a78,0x862b,0)],
    [(0,0,0,0),(0xd6e7,0xbba3,0xb8e1,0xdec1),(0xc501,0x9ba2,0x9788,0xe262),(0xa989,0x7e6c,0x7a38,0)],
    [(0,0,0,0),(0xd106,0xad30,0xa9a7,0xd9a5),(0xb83b,0x8ec9,0x8ac5,0xddaa)],
    [(0,0,0,0),(0xc7a8,0x9fed,0x9c19,0),(0xacf0,0x838f,0x7fa4,0)],
    [(0xc305,0xafde,0xae07,0),(0xbba6,0x93e9,0x902b,0)],
    [(0xbf30,0xa3eb,0xa15e,0),(0xb11b,0x897e,0x85d9,0)],
    [(0xbc25,0x9980,0x9655,0)],
    [(0xb60c,0x9038,0x8cd7,0)]],?_⟩
  decide +kernel
lemma test35z3 : Pine.Trial 35 3 7 36 (Hazel.gate 35 3) := by
  refine ⟨0x278d0,0x12a70,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12136,0xfd08,0xf921,0),(0xfc7e,0xd560,0xd13e,0),(0xdbed,0xb25e,0xae11,0),(0xbf45,0x93b4,0x8f47,0),(0xa64f,0x791c,0x7497,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11756,0x11708,0x11708,0),(0x1182d,0xf901,0xf5c0,0),(0xf910,0xd304,0xcf20,0),(0xd96d,0xb11b,0xad10,0),(0xbda7,0x9375,0x8f4d,0),(0xa588,0x79d0,0x7593,0)],
    [(0,0,0,0),(0,0,0,0),(0x10b0a,0x10a93,0x10a93,0),(0x10c49,0x1094d,0x108fd,0),(0x108c2,0xe48a,0xe0dc,0),(0xe794,0xc0f2,0xbd19,0),(0xca58,0xa1b7,0x9dbe,0),(0xb0d8,0x8695,0x8284,0),(0x9ae3,0x6f4d,0x6b2b,0)],
    [(0,0,0,0),(0xfedf,0xfe3e,0xfe3d,0x1044a),(0x10084,0xffe3,0xffe3,0x105f3),(0x1022a,0xf491,0xf331,0),(0xf677,0xd191,0xcdeb,0),(0xd7bd,0xb0b7,0xacee,0),(0xbcd3,0x940e,0x902a,0),(0xa586,0x7b56,0x775f,0)],
    [(0,0,0,0),(0xf4dc,0xf411,0xf411,0xfb86),(0xf6e7,0xf61c,0xf61c,0xfd97),(0xf8f2,0xe1b3,0xdf6a,0xffa9),(0xe5da,0xc07a,0xbce0,0),(0xc97d,0xa241,0x9e8a,0),(0xb0d2,0x880f,0x8443,0),(0x9ba9,0x71aa,0x6dce,0)],
    [(0,0,0,0),(0xebc0,0xeaca,0xeac9,0xf3a1),(0xee2f,0xed39,0xed38,0xf618),(0xf09e,0xd0a0,0xcd90,0xf890),(0xd6db,0xb131,0xada7,0),(0xbcc8,0x957d,0x91db,0),(0xa649,0x7dab,0x79f7,0)],
    [(0,0,0,0),(0xe384,0xe263,0xe262,0xec96),(0xe656,0xdf81,0xdedb,0xef73),(0xe4f0,0xc0e1,0xbd85,0xf252),(0xc96e,0xa3a2,0xa02b,0),(0xb192,0x8a5b,0x86d0,0),(0x9d31,0x74d3,0x713b,0)],
    [(0,0,0,0),(0xdc25,0xdad8,0xdad7,0xe662),(0xdf59,0xcf75,0xcdfd,0xe9a5),(0xd6c6,0xb283,0xaf38,0xecea),(0xbd86,0x97be,0x945c,0),(0xa7d1,0x80cd,0x7d5b,0)],
    [(0,0,0,0),(0xd59e,0xd426,0xd424,0xe104),(0xd933,0xc119,0xbeec,0xe4ac),(0xca28,0xa5d8,0xa2a0,0xe857),(0xb318,0x8d75,0x8a2b,0),(0x9f7c,0x78c7,0x7570,0)],
    [(0,0,0,0),(0xcfec,0xce48,0xce46,0xdc79),(0xd3e3,0xb45c,0xb197,0xe086),(0xbf0b,0x9ad0,0x97ad,0),(0xaa1c,0x84bb,0x818a,0)],
    [(0,0,0,0),(0xcb0d,0xc1f3,0xc128,0xd8bf),(0xcbab,0xa8e1,0xa5e5,0xdd32),(0xb564,0x915d,0x8e52,0),(0xa28a,0x7d85,0x7a6d,0)],
    [(0,0,0,0),(0xc6fc,0xb625,0xb4b6,0xd5d5),(0xc157,0x9eb1,0x9bcb,0),(0xad2c,0x8975,0x8681,0)],
    [(0,0,0,0),(0xc3b9,0xabe2,0xa9e8,0xd3ba),(0xb876,0x9612,0x9343,0),(0xa65b,0x830b,0x8030,0)],
    [(0,0,0,0),(0xc140,0xa320,0xa0b0,0),(0xb101,0x8ef9,0x8c41,0)],
    [(0,0,0,0),(0xbc4e,0x9b93,0x98fe,0),(0xaaf1,0x895b,0x86bb,0)],
    [(0xb875,0xa7a4,0xa653,0),(0xb59b,0x9547,0x92c9,0)],
    [(0xb7f4,0xa132,0x9f76,0),(0xb04c,0x9074,0x8e0d,0)],
    [(0xb839,0x9c2c,0x9a15,0)],
    [(0xb66e,0x9856,0x9626,0)]],?_⟩
  decide +kernel
lemma test35z4 : Pine.Trial 35 4 13 36 (Hazel.gate 35 4) := by
  refine ⟨0x278d0,0x12b9c,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x123b4,0x103d9,0x100c7,0),(0x103aa,0xe184,0xde49,0),(0xe79d,0xc391,0xc036,0),(0xcf57,0xa9bd,0xa64b,0),(0xbaaa,0x93ce,0x904a,0),(0xa96d,0x8191,0x7e01,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11917,0x118c5,0x118c5,0),(0x119ef,0xfe8d,0xfc04,0x11d9f),(0xfef3,0xddc9,0xdac3,0),(0xe3db,0xc0f1,0xbdcf,0),(0xcc7d,0xa825,0xa4ee,0),(0xb8ad,0x932d,0x8fe7,0),(0xa845,0x81db,0x7e8a,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10d54,0x10cd7,0x10cd7,0),(0x10e96,0x10c14,0x10bd9,0),(0x10bad,0xec01,0xe926,0),(0xef21,0xcd9a,0xcaa1,0),(0xd661,0xb355,0xb045,0),(0xc13e,0x9cf7,0x99d5,0),(0xaf91,0x8a4d,0x871f,0),(0xa138,0x7b2f,0x77f8,0)],
    [(0,0,0,0),(0,0,0,0),(0x101b0,0x10107,0x10106,0x108d0),(0x10359,0x102b0,0x102b0,0),(0x10502,0xf931,0xf823,0),(0xfb18,0xdafd,0xd82c,0),(0xe0ee,0xbf37,0xbc4d,0),(0xca73,0xa76b,0xa46e,0),(0xb77c,0x9364,0x905a,0),(0xa7e5,0x82f7,0x7fe3,0)],
    [(0,0,0,0),(0xf629,0xf553,0xf553,0xfeed),(0xf838,0xf762,0xf761,0x10102),(0xfa47,0xf972,0xf971,0x10319),(0xfc57,0xe820,0xe65f,0),(0xec29,0xcbcd,0xc90a,0),(0xd44f,0xb28c,0xafb4,0),(0xc008,0x9d23,0x9a3b,0),(0xaf2d,0x8b61,0x886f,0),(0xa1a0,0x7d21,0x7a27,0)],
    [(0,0,0,0),(0xed32,0xec2f,0xec2e,0xf795),(0xefa5,0xeea3,0xeea2,0xfa12),(0xf21a,0xf117,0xf117,0xfc90),(0xf48f,0xd8d0,0xd679,0xff10),(0xded4,0xbe5e,0xbbab,0),(0xc937,0xa78b,0xa4c7,0),(0xb714,0x9470,0x919f,0),(0xa84a,0x84e3,0x820a,0)],
    [(0,0,0,0),(0xe51e,0xe3ec,0xe3eb,0xf118),(0xe7f4,0xe6c4,0xe6c3,0xf3fc),(0xeacd,0xe4fe,0xe482,0xf6e2),(0xea06,0xcae4,0xc855,0xf9ca),(0xd30c,0xb29f,0xaffe,0),(0xbf9c,0x9e24,0x9b76,0),(0xaf91,0x8d47,0x8a8e,0),(0xa2cd,0x7fe0,0x7d21,0)],
    [(0,0,0,0),(0xdde7,0xdc87,0xdc86,0xeb74),(0xe120,0xdfc2,0xdfc0,0xeebf),(0xe45c,0xd6b4,0xd598,0xf20c),(0xdd8a,0xbe63,0xbbe5,0),(0xc8c6,0xa882,0xa5f5,0),(0xb775,0x964d,0x93b5,0),(0xa976,0x879d,0x84fd,0)],
    [(0,0,0,0),(0xd78a,0xd5fc,0xd5fa,0xe6a6),(0xdb26,0xd999,0xd997,0xea58),(0xdec4,0xca11,0xc86e,0xee0c),(0xd297,0xb38b,0xb11f,0),(0xbffa,0x9ffa,0x9d82,0),(0xb0bb,0x8ffa,0x8d79,0),(0xa4be,0x836b,0x80e4,0)],
    [(0,0,0,0),(0xd203,0xd047,0xd045,0xe2ad),(0xd601,0xd446,0xd444,0xe6c5),(0xda01,0xbf07,0xbcf4,0xeae1),(0xc921,0xaa4e,0xa7f6,0),(0xb89d,0x98fa,0x9699,0),(0xab67,0x8b23,0x88ba,0)],
    [(0,0,0,0),(0xcd50,0xcb65,0xcb62,0xdf86),(0xd1ae,0xc9f7,0xc961,0xe405),(0xd2ee,0xb54d,0xb315,0),(0xc120,0xa2a0,0xa05d,0),(0xb2ab,0x937b,0x9130,0),(0xa773,0x87c0,0x856f,0)],
    [(0,0,0,0),(0xc96d,0xc754,0xc751,0xdd31),(0xce2d,0xbfdb,0xbecc,0xe218),(0xca46,0xacec,0xaac8,0),(0xba8d,0x9c76,0x9a48,0),(0xae1c,0x8f74,0x8d40,0)],
    [(0,0,0,0),(0xc658,0xc411,0xc40d,0xdbad),(0xcb79,0xb745,0xb5d1,0),(0xc30f,0xa615,0xa405,0),(0xb561,0x97c8,0x95b1,0),(0xaaed,0x8cde,0x8ac2,0)],
    [(0,0,0,0),(0xc40f,0xc19b,0xc17b,0xdafa),(0xc992,0xb02c,0xae64,0),(0xbd44,0xa0bf,0x9ec3,0),(0xb198,0x9490,0x928f,0)],
    [(0,0,0,0),(0xc291,0xb9f4,0xb95c,0),(0xc5c7,0xaa59,0xa879,0),(0xb8de,0x9ce1,0x9afb,0),(0xaf2d,0x92c6,0x90db,0)],
    [(0,0,0,0),(0xc1dd,0xb3ba,0xb2c6,0),(0xc0c2,0xa5d3,0xa408,0),(0xb5da,0x9a75,0x98a5,0)],
    [(0,0,0,0),(0xc1f1,0xaeef,0xadb0,0),(0xbd22,0xa2c4,0xa10d,0),(0xb433,0x9977,0x97bc,0)],
    [(0xbbc7,0xb832,0xb7f7,0),(0xc2cd,0xab8f,0xaa14,0),(0xbae3,0xa125,0x9f83,0)],
    [(0xbd07,0xb43f,0xb3b2,0),(0xc22e,0xa971,0xa7e8,0),(0xba00,0xa0f2,0x9f65,0)],
    [(0xbf0f,0xb1b4,0xb0e3,0),(0xc0b4,0xa89e,0xa728,0)],
    [(0xc1dd,0xb08d,0xaf85,0),(0xc097,0xa936,0xa7d4,0)],
    [(0xc575,0xb0c7,0xaf95,0)],
    [(0xc7fa,0xb246,0xb10d,0)]],?_⟩
  decide +kernel
end Seed
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Cedar
open Local617 Quartz Gem Pine
variable {N : SimpleGraph V} {Z H I m n : ℕ} {pay : Gate}
def budget (r a Z : ℕ) :=
  r*(a*r+1)+r^2+(a*r+1)-(r*a+(a*r+1)*(r+Z))
lemma cost (M : Core N r X a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) :
    (∑ i ∈ X,(deg N X i+1-(r+Z))) ≤ budget r a Z := by
  have u : (∑ i ∈ X,(deg N X i+1-(r+Z))) + X.card*(r+Z) = mass N X+X.card := by
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    trans ∑ i ∈ X,(deg N X i+1)
    · exact sum_congr rfl fun i hi => Nat.sub_add_cancel (mi i hi)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
    rfl
  have p := M.pay
  rw [M.n] at p u
  unfold budget
  omega
lemma select (M : Core N r X a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (room : budget r a Z+(r+Z)*(budget r a Z/(I+1)) < a*r+1) :
    ∃ x ∈ X,(block N X x).card=r+Z ∧ Calm N X (block N X x) r Z I := by
  let e := fun i => deg N X i+1-(r+Z)
  let S := X.filter (fun i => I < e i)
  have su : S ⊆ X := filter_subset ..
  have c : (∑ i ∈ X,e i) ≤ budget r a Z := cost M mi
  have q : S.card ≤ budget r a Z/(I+1) := by
    rw [Nat.le_div_iff_mul_le (by omega),← smul_eq_mul,← sum_const]
    exact (sum_le_sum fun i hi => Nat.succ_le_of_lt (mem_filter.mp hi).2).trans
      ((sum_le_sum_of_subset su).trans c)
  let U := S.biUnion (block N X)
  have cu : U.card ≤ S.card*(r+Z)+∑ i ∈ U,e i := by
    have t : S ⊆ U := fun i hi => mem_biUnion.mpr ⟨i,hi,mem_insert_self ..⟩
    apply card_biUnion_le.trans
    refine le_trans ?_ (add_le_add_right (sum_le_sum_of_subset (f:=e) t) _)
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [block_card]
    dsimp only [e]
    omega
  have ux : U ⊆ X := by
    intro i hi
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hi
    exact block_subset N (su hj) h
  by_cases ex : ∃ i ∈ X\U,e i=0
  · obtain ⟨i,hi,v⟩ := ex
    obtain ⟨hi,ne⟩ := mem_sdiff.mp hi
    refine ⟨i,hi,?_,Or.inr ?_⟩
    · rw [block_card]
      have := mi i hi
      dsimp only [e] at v
      omega
    intro j hj
    have jx := block_subset N hi hj
    have b : e j ≤ I := by
      by_contra! h
      apply ne
      refine mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨jx,h⟩,?_⟩
      rcases mem_insert.mp hj with y|y
      · exact mem_insert.mpr (Or.inl y.symm)
      exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hi,(mem_filter.mp y).2.symm⟩))
    dsimp only [e] at b
    unfold excess
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (show deg N X j+1 ≤ I+(r+Z) by omega))
  push Not at ex
  have l : (X\U).card ≤ ∑ i ∈ X\U,e i := by
    simpa using sum_le_sum (s:=X\U) (f:=fun _ => 1) (g:=e) fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (ex i hi)
  have f := sum_sdiff ux (f:=e)
  have g := card_sdiff_add_card_eq_card ux
  have u := Nat.mul_le_mul_left (r+Z) q
  rw [Nat.mul_comm S.card] at cu
  have := M.n
  omega
def choice (r Z I : ℕ) :=
  decide (I=r+1) || (List.range r).all fun a =>
    decide (a < Z+3 ∨ r ≤ Z*a ∨ budget r a Z+(r+Z)*(budget r a Z/(I+1)) < a*r+1)
lemma clump [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (pa : Z+3 ≤ a) (ok : Trial r Z H I pay) (ch : choice r Z I)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z := by
  rw [choice,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ch
  rcases ch with u|v
  · exact Pine.cluster P za ok hx ny (Or.inl u)
  have ar := P.core.hi
  have t := v a (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at t
  obtain ⟨i,hi,j,l⟩ := select P.core P.mi
    ((t.resolve_left pa.not_gt).resolve_left za.not_ge)
  exact Pine.cluster P za ok hi j l
def miss (N : SimpleGraph V) (C F : Finset V) := ∑ i ∈ F,Gem.holes N C i
lemma added (P : Pivot N X r Z H a δ pay) (O : Orbit N X C Y F r Z H)
    {i : V} (ni : i ∉ Y) :
    2*(r-1)*(Z+1) ≤ 2*(miss N C F+Gem.holes N C i)+(Z+1)*(Z+2) := by
  have v := O.size
  have s := O.count
  have u : i ∉ F := fun h => ni (O.sf h)
  have l : i ∉ C := fun h => ni (O.sc h)
  have dj : Disjoint C (insert i F) := disjoint_insert_right.mpr ⟨l,O.sides.symm⟩
  have b := P.core.pal.small_mass (C ∪ insert i F)
  rw [card_union_of_disjoint dj,card_insert_of_notMem u,
    show C.card+(F.card+1)=r+(Z+1) by omega,
    mass_union _ dj,Launch.complement O.cl] at b
  have h := mass_upper Nᶜ (insert i F)
  rw [card_insert_of_notMem u,s] at h
  unfold cnt at b
  rw [sum_insert u] at b
  unfold miss
  simp_rw [show ∀ j,Gem.holes N C j=deg Nᶜ C j from fun j => Pool.card_holes _ _ _]
  linarith only [b,h]
structure Best (N : SimpleGraph V) (X C Y F : Finset V) (r Z H : ℕ)
    : Prop extends Orbit N X C Y F r Z H where
  gain : ∀ i ∈ F, (Gem.holes N C i:ℝ) ≤ ∑ j ∈ C,excess N X r Z j ∨
    2*(r-1)*(Z+1) ≤ 2*(miss N C F+Gem.holes N C i)+(Z+1)*(Z+2)
theorem best (P : Pivot N X r Z H a δ pay) (A : Cluster N X C r Z) :
    ∃ Y F,Best N X C Y F r Z H ∧ Stop (fromGraph N) Y (excess N X r Z) δ Z pay := by
  let L := C.filter fun j => (block N X j).card=r+Z
  have h : L.Nonempty := by
    obtain ⟨j,hj,v⟩ := A.witness
    exact ⟨j,mem_filter.mpr ⟨hj,v⟩⟩
  obtain ⟨i,hi,top⟩ := L.exists_max_image (fun j => miss N C (block N X j\C)) h
  obtain ⟨ic,s⟩ := mem_filter.mp hi
  have O := orbit P A ic s
  refine ⟨_,_,⟨O,?_⟩,P.stop _ (A.sub ic) s⟩
  intro j hj
  let D := Pool.holes (fromGraph N) C j
  have dc : D ⊆ C := filter_subset ..
  by_cases f : ∀ k ∈ D,(1:ℝ) ≤ excess N X r Z k
  · left
    change (D.card:ℝ) ≤ _
    have u : (∑ _ ∈ D,(1:ℝ)) ≤ ∑ k ∈ D,excess N X r Z k := sum_le_sum f
    simp only [sum_const,nsmul_eq_mul,mul_one] at u
    exact u.trans (sum_le_sum_of_subset_of_nonneg dc fun k hk _ => excess_nn P.mi k (A.sub hk))
  push Not at f
  obtain ⟨k,hk,w⟩ := f
  have kc := dc hk
  have u : (block N X k).card=r+Z := by
    rw [block_card]
    have lo := P.mi k (A.sub kc)
    unfold excess at w
    have d : deg N X k+1 < 1+(r+Z) := by exact_mod_cast (sub_lt_iff_lt_add.mp w)
    omega
  have no : j ∉ block N X k := by
    rw [← fromGraph_row N (A.sub kc)]
    exact fun h => (mem_filter.mp hk).2 ((fromGraph N).sym (mem_filter.mp h).2)
  have up := added P (orbit P A kc u) no
  have t := top k (mem_filter.mpr ⟨kc,u⟩)
  right
  omega
lemma Best.low (o : Best N X C Y F r Z H)
    {i : V} (_hi : i ∈ F) (l : ∀ j ∈ F,Gem.holes N C i ≤ Gem.holes N C j) :
    (Z+1)*Gem.holes N C i ≤ miss N C F := by
  rw [← o.count,← smul_eq_mul,← sum_const]
  exact sum_le_sum l
lemma quota (o : Orbit N X C Y F r Z H)
    (q : 2*m+Z*(Z+1) ≤ 2*(r-1)*Z+1) : m ≤ miss N C F := by
  have t := o.amount
  unfold miss
  omega
lemma Best.rich (o : Best N X C Y F r Z H) (u : n ≤ H)
    (q : 2*(Z+2)*m+(Z+1)*((Z+1)*(Z+2)) < (Z+1)*(2*(r-1)*(Z+1))+2*(Z+2)) :
    (n:ℝ) ≤ ∑ j ∈ C,excess N X r Z j ∨ m ≤ miss N C F := by
  have v : F.Nonempty := card_pos.mp (by rw [o.count];omega)
  obtain ⟨i,hi,l⟩ := F.exists_min_image (Gem.holes N C) v
  rcases o.gain _ hi with h|h
  · exact Or.inl ((Nat.cast_le.mpr (u.trans (o.small _ hi))).trans h)
  right
  have t := o.low hi l
  by_contra! no
  have z := Nat.mul_le_mul_left (Z+1) h
  have w := Nat.mul_le_mul_left (2*(Z+2)) (Nat.succ_le_iff.mpr no)
  linarith only [q,z,t,w]
end Cedar
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Oak
open Arcs Quartz Gem Local617 Sprig
variable {N : SimpleGraph V} {Z H : ℕ} {p c e B t : ℝ} {i j : V} {pay : Gate}
lemma refund (o : Orbit N X C Y F r Z H) (q : Scatter D F C c) :
    D.returned (fromGraph N) Y = D.total^2+
      ∑ i ∈ F,D.pay i*load (fromGraph N) C D.pay i := by
  let G := fromGraph N
  let w := gather D.E D.snd D.wt
  have h (i) (hi : i ∈ F) : w i=0 :=
    Pool.avoid D.wt (fun e he v => disjoint_left.mp o.sides hi (v ▸ q.back e he))
  have l (i) (hi : i ∈ C) : w i=D.pay i := by
    rw [Arcs.pay,both,Pi.add_apply,Pool.avoid D.wt (f:=D.fst) (i:=i)
      (fun e he v => disjoint_right.mp o.sides hi (v ▸ q.front e he)),zero_add]
  have w₁ (j) : (∑ i ∈ Y,w i*D.pay j*G.hit i j) = D.pay j*load G C D.pay j := by
    rw [o.add,sum_eq_zero (s:=F) (fun i hi => by rw [h i hi,zero_mul,zero_mul]),
      zero_add,load,mul_sum]
    exact sum_congr rfl fun i hi => by rw [l i hi,G.flip i j];ring
  have w₂ (j) (hj : j ∈ C) : load G C D.pay j = D.total := by
    rw [← q.back_sum o.sides]
    exact sum_congr rfl fun i hi => by rw [G.on (o.cl _ hj _ hi),mul_one]
  change (∑ i ∈ Y,∑ j ∈ Y,w i*D.pay j*G.hit i j)=_
  rw [sum_comm,sum_congr rfl fun j _ => w₁ j,o.add,add_comm]
  congr 1
  rw [pow_two]
  calc
    _ = ∑ j ∈ C,D.pay j*D.total := sum_congr rfl fun j hj => by rw [w₂ j hj]
    _ = _ := by rw [← sum_mul,q.back_sum o.sides]
lemma earn (q : Scatter D F C c) (dj : Disjoint F C) (G : Web V) (i : V) :
    D.total - c*(Pool.holes G C i).card ≤ load G C D.pay i := by
  have a : ∑ j ∈ Pool.holes G C i,D.pay j ≤ c*(Pool.holes G C i).card := by
    rw [mul_comm,← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun j hj => q.top _ (mem_filter.mp hj).1
  have h : load G C D.pay i + ∑ j ∈ Pool.holes G C i,D.pay j = D.total := by
    rw [← q.back_sum dj,load,Pool.holes,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases k : G.link i j
    · simp [k,G.on k]
    simp [k,G.off k]
  linarith only [a,h]
lemma owed (G : Web V) (q : Scatter D F C c) (dj : Disjoint F C) (i : V) :
    ((Pool.holes G C i).card:ℝ)+load G C D.pay i =
      (∑ j ∈ C,(1-D.pay j)*(1-G.hit i j)) + D.total := by
  rw [← q.back_sum dj,← sum_add_distrib,← mul_one ((Pool.holes G C i).card:ℝ),
     ← nsmul_eq_mul,← sum_const,Pool.holes,sum_filter,load,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by
    by_cases a : G.link i j
    · simp [a,G.on a]
    simp only [if_pos a,G.off a]
    ring
lemma average (G : Web V) (sc : C ⊆ Y) (nw : Nonneg Y w) (ph : 0 < H)
    (f : H ≤ (Pool.holes G C i).card) :
    ∃ j ∈ C,¬ G.link i j ∧ w j ≤ (∑ j ∈ C,w j)/H := by
  let S := Pool.holes G C i
  have l : S ⊆ C := filter_subset ..
  obtain ⟨j,hj,t⟩ := S.exists_min_image w (card_pos.mp (ph.trans_le f))
  have a : (S.card:ℝ)*w j ≤ ∑ j ∈ C,w j := by
    rw [← nsmul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ t).trans
      (sum_le_sum_of_subset_of_nonneg l fun _ hx _ => nw _ (sc hx))
  refine ⟨j,l hj,(mem_filter.mp hj).2,?_⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr ph),mul_comm]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr f) (nw _ (sc (l hj)))).trans a
lemma saving (q : Scatter D F C c) (A : Orbit N X C Y F r Z H)
    (n : D.Ready (fromGraph N) Y) (cap : ∀ i ∈ Y,D.pay i ≤ 1)
    (w : V → ℝ) (nw : Nonneg Y w) (ph : 0 < H)
    (flux : ((F.card:ℝ)-D.total)/H ≤ 1-c)
    (pairwise : ∀ i ∈ F, ∀ j ∈ C, ¬(fromGraph N).link i j →
      (r:ℝ)-2*Z ≤ w i + w j + (Gem.holes N C i:ℝ))
    (fund : e ≤ ∑ j ∈ C,w j) :
    D.total^2 + 2*(((F.card:ℝ)-D.total)*((r:ℝ)-2*Z-D.total) +
      (1-c-((F.card:ℝ)-D.total)/H)*e) + (∑ i ∈ F,load (fromGraph N) C D.pay i) ≤
      windfall 1 D (fromGraph N) Y w := by
  let R := (r:ℝ)-2*Z-D.total
  let m := ∑ j ∈ C,w j
  let v i := ∑ j ∈ C,(1-D.pay j)*(1-(fromGraph N).hit i j)
  let u i := 1-D.pay i
  let L := load (fromGraph N) C D.pay
  have c₀ : ∑ i ∈ F,u i=(F.card:ℝ)-D.total := by
    simp only [u,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,q.front_sum A.sides]
  have t (i : V) (hi : i ∈ F) : u i*(R-m/H) + L i/2 ≤
      u i*(v i+w i)+D.pay i*L i/2 := by
    obtain ⟨j,hj,k,l⟩ := average _ A.sc nw ph (A.small i hi)
    have a : (Gem.holes N C i:ℝ) + L i = v i+D.total := owed _ q A.sides _
    have e : R-m/H+L i ≤ v i+w i := by
      unfold R
      change w j ≤ m/H at l
      linarith only [l,a,pairwise i hi j hj k]
    have p : 0 ≤ u i := sub_nonneg.mpr (cap _ (A.sf hi))
    have y : 0 ≤ L i := sum_nonneg fun j _ => mul_nonneg (n.pay_nn _) ((fromGraph N).nn ..)
    have d := mul_le_mul_of_nonneg_left e p
    have h := mul_nonneg p y
    dsimp only [u] at d h ⊢
    linarith only [d,h]
  have x := sum_le_sum t
  simp only [sum_add_distrib,← sum_div,← sum_mul,c₀] at x
  simp only [mul_add,sum_add_distrib] at x
  have g : (∑ i ∈ F,u i*v i) = missing (fromGraph N) F C u := by
    simp only [missing,u,v,mul_sum,mul_assoc]
  rw [g] at x
  have y : (1-c)*m ≤ ∑ j ∈ C,u j*w j := by
    unfold m
    rw [mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (sub_le_sub_left (q.top _ hj) _) (nw j (A.sc hj))
  have b := two (G:=fromGraph N) A (v:=u) (fun i hi => sub_nonneg.mpr (cap i hi))
  have z := refund A q
  change e ≤ m at fund
  have h := mul_le_mul_of_nonneg_left fund (sub_nonneg.mpr flux)
  rw [windfall,A.add]
  change D.total^2+2*(((F.card:ℝ)-D.total)*R+(1-c-((F.card:ℝ)-D.total)/H)*e) +
    (∑ i ∈ F,L i) ≤ _
  dsimp only [L,u] at x b y ⊢
  simp only [div_eq_mul_inv] at x h ⊢
  linarith only [b,x,y,z,h]
def price (r Z H : ℕ) (p c e t : ℝ) :=
  p^2+2*(((Z:ℝ)+1-p)*((r:ℝ)-2*Z-p)+(1-c-((Z:ℝ)+1-p)/H)*e)+t
theorem exact_prize [Fintype W] (q : Scatter D F C c) (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (ph : 0 < H) (v : (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ)
    (eq : D.total=p) (ok : ((Z:ℝ)+1-p)/H ≤ 1-c)
    (gift : t ≤ 0 ∨ ∃ i ∈ F,t ≤ p-c*Gem.holes N C i)
    (fund : e ≤ ∑ j ∈ C,excess N X r Z j) :
    Prize (fromGraph N) Y (excess N X r Z) δ p (price r Z H p c e t) := by
  have n := ready P.pd v
  have w := (excess_nn P.mi).mono A.sub
  have ub (i) (hi : i ∈ Y) := Sprig.cap P.pd v hi
  have f : ((F.card:ℝ)-D.total)/H ≤ 1-c := by rw [A.count,Nat.cast_add,Nat.cast_one,eq]; exact ok
  have s := saving q A n ub _ w ph f (by
    intro i hi j hj ne
    have r₁ := Quartz.pair (Z:=Z) P.core (A.sc.trans A.sub) (A.sub (A.sf hi))
      (A.sub (A.sc hj)) (disjoint_left.mp A.sides hi) ne (A.cl _ hj)
    have d := A.size
    rify at d
    unfold Gem.holes
    linarith only [r₁,d]) fund
  have pl (i) (_ : i ∈ F) : 0 ≤ load (fromGraph N) C D.pay i :=
    sum_nonneg fun j _ => mul_nonneg (n.pay_nn _) ((fromGraph N).nn ..)
  have b : t ≤ ∑ i ∈ F,load (fromGraph N) C D.pay i := by
    rcases gift with h|⟨i,hi,h⟩
    · exact h.trans (sum_nonneg pl)
    rw [← eq] at h
    exact h.trans ((earn q A.sides _ i).trans (single_le_sum pl hi))
  have z := scaled_total n w ub P.pd (le_refl (1:ℝ))
  dsimp only at z
  rw [scaled_one,one_pow] at z
  refine ⟨_,inferInstance,_,v,?_,le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)) z⟩
  · rw [scale_total,eq]
  rw [A.count,Nat.cast_add,Nat.cast_one] at s
  unfold price
  rw [← eq]
  exact (add_le_add_right b _).trans s
theorem prize [Fintype W] (q : Scatter D F C c) (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (ph : 0 < H) (v : (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ)
    (pp : 0 < p) (enough : p ≤ D.total) (ok : ((Z:ℝ)+1-p)/H ≤ 1-c)
    (gift : t ≤ 0 ∨ ∃ i ∈ F,t ≤ p-c*Gem.holes N C i)
    (fund : e ≤ ∑ j ∈ C,excess N X r Z j) :
    Prize (fromGraph N) Y (excess N X r Z) δ p (price r Z H p c e t) := by
  let s := p/D.total
  have t := pp.trans_le enough
  have u : s ≤ 1 := (div_le_one t).mpr enough
  apply exact_prize (q.cut (ready P.pd v) s u) P A ph _ _ ok gift fund
  · rw [exchange]
    exact v.scale_of P.ud (div_pos pp t) u
  rw [scale_total]
  exact div_mul_cancel₀ _ t.ne'
lemma win (b : Bunch (fromGraph N) Y F C δ c p)
    (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (ph : 0 < H) (pp : 0 < p) (ok : ((Z:ℝ)+1-p)/H ≤ 1-c)
    (gift : t ≤ 0 ∨ ∃ i ∈ F,t ≤ p-c*Gem.holes N C i)
    (fund : e ≤ ∑ j ∈ C,excess N X r Z j) :
    Prize (fromGraph N) Y (excess N X r Z) δ p (price r Z H p c e t) := by
  obtain ⟨_,_,D,q,v,l⟩ := b
  exact prize q P A ph v pp l ok gift fund
open Pool
lemma precise [Fintype V] (m : Batch G Y F C δ B) {f : ℝ} (pf : 0 < f)
    (lo : ∀ i ∈ F,f ≤ ((Pool.holes G C i).card:ℝ))
    (good : (F.card:ℝ) ≤ c*unitCost F B f) :
    Bunch G Y F C δ c (star F.card B f) := by
  let D := outer G F C 1 B
  have h : D.scale δ = outer G F C δ B := by
    simp only [D,outer,scale,mul_one_div]
  refine ⟨_,inferInstance,D,⟨fun _ he => (edges_mem he).1,fun _ he => (edges_mem he).2.1,?_⟩,
    h.symm ▸ m.valid,?_⟩
  · intro j hj
    rw [Arcs.pay,both,Pi.add_apply]
    simp only [D,outer,Pool.left,Pool.right,if_pos hj,if_neg (disjoint_right.mp m.dis hj),zero_add]
    have a : 0 ≤ 1-(F.card:ℝ)/B := sub_nonneg.mpr ((div_le_one m.pos).mpr m.uf)
    have y : 0 < unitCost F B f := add_pos_of_pos_of_nonneg m.nz (mul_nonneg a pf.le)
    have u : ∑ _i ∈ F,(1:ℝ)/unitCost F B f ≤ c := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      exact (div_le_iff₀ y).mpr good
    refine le_trans (sum_le_sum fun i hi => ?_) u
    unfold Pool.val
    split
    · positivity
    exact div_le_div_of_nonneg_left zero_le_one y (add_le_add_right
      (mul_le_mul_of_nonneg_left (lo i hi) a) _)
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
theorem separate [Fintype V] (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (hi : i ∈ F) {d l : ℕ} (di : Gem.holes N C i=d) (pd : 0 < d)
    (pl : 0 < l) (z : Z ≤ C.card)
    (others : ∀ j ∈ F,j ≠ i → l+d ≤ Gem.holes N C j)
    (pc : 1 ≤ c*(1+(1-1/(C.card:ℝ))*d)) (uc : (Z:ℝ) ≤ c*l)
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
  have b := precise u (Nat.cast_pos.mpr pd) (c:=c) (by
    intro t ht
    rw [mem_singleton] at ht
    have l : Pool.holes (fromGraph N) S i = S :=
      filter_eq_self.mpr fun _ h => (mem_filter.mp h).2
    rw [ht,l,d₀]) (by simpa [unitCost] using pc)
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
open Gem Flower Wall
variable {L f A b h M U d m n : ℕ}
lemma seat [Fintype V] (group : Batch G Y F C δ C.card)
    (size : F.card=h) (cc : C.card=b)
    (lo : ∀ i ∈ F,L ≤ (Pool.holes G C i).card)
    (up : ∀ i ∈ F,(Pool.holes G C i).card < b)
    (quota : M ≤ ∑ i ∈ F,(Pool.holes G C i).card)
    (pl : 0 < L) (load : (h:ℝ) ≤ c*L)
    (ok : (List.range b).all (fun f => decide (f < L) || coverLine b h M A m n f)) :
    Bunch G Y F C δ c (unit A) := by
  rw [List.all_eq_true] at ok
  let w i := (Pool.holes G C i).card
  let y i := lineFee h M m (w i)
  let r i := lineRate h M A n (w i)
  have pb : 0 < (C.card:ℝ) := group.pos
  have ph : 0 < (h:ℝ) := by rw [← size]; exact group.nz
  have e (i) (hi : i ∈ F) :
      1/(C.card:ℝ) ≤ y i ∧ r i ≤ (w i:ℝ)*fee C.card (w i) (y i) := by
    have g := ok _ (List.mem_range.mpr (up i hi))
    rw [Bool.or_eq_true,decide_eq_true_eq] at g
    exact covered pb ph (by rw [cc]; exact g.resolve_left (lo i hi).not_gt)
  have k : (M:ℝ) ≤ ∑ i ∈ F,(w i:ℝ) := by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr quota
  have gate : Weights G Y F C δ y := by
    refine ⟨group,fun i hi => (e i hi).1,?_⟩
    simp only [y,lineFee,← sum_div,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,size]
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ (m:ℝ)*h by positivity)]
  apply gate.bunch (Nat.cast_pos.mpr pl)
    (fun i hi => Nat.cast_le.mpr (lo _ hi)) _ r _ (fun i hi => (e i hi).2)
  · rw [size]; exact load
  simp only [r,lineRate,← sum_div,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,size]
  rw [le_div_iff₀ (by positivity),unit]
  linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ (n:ℝ)*h by positivity)]
end Oak
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Elm
open Gem Cedar Local617 Sprig Wall Quartz
variable {N : SimpleGraph V} {Z H L M A m n d l B T R J E I u : ℕ} {pay : Gate}
def bill (r Z H E A R J u : ℕ) (pay : Gate) :=
  let T := 100000*Z+A
  decide (0 < H ∧ A ≤ 100000 ∧ 100000 + H*R ≤ A + H*100000 ∧
    u*100000*H+2*H*(100000-A)*(300000*Z+A)+2*100000*E*(H*R+100000) ≤
      H*T^2+2*H*(100000-A)*100000*r+2*100000*E*(H*100000+A)+J*100000*H) &&
    pay A u
lemma check (ok : bill r Z H E A R J u pay) :
    pay A u ∧ 0 < H ∧
    ((Z:ℝ)+1-unit (100000*Z+A))/H ≤ 1-unit R ∧
    unit u ≤ Oak.price r Z H (unit (100000*Z+A)) (unit R) E (unit J) := by
  rw [bill,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ph,w,b,t⟩,g⟩ := ok
  refine ⟨g,ph,?_,?_⟩
  · rw [div_le_iff₀ (Nat.cast_pos.mpr ph)]
    unfold unit
    push_cast
    rify at b
    linarith only [b]
  have z : 0 < (H:ℝ) := by exact_mod_cast ph
  rify [w] at t
  unfold Oak.price unit
  push_cast
  field_simp
  linarith only [t]
lemma stop (P : Pivot N X r Z H a δ pay) (O : Orbit N X C Y F r Z H)
    (s : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    (ok : bill r Z H E A R J u pay)
    (q : Bunch (fromGraph N) Y F C δ (unit R) (unit (100000*Z+A)))
    (fund : (E:ℝ) ≤ ∑ j ∈ C,excess N X r Z j)
    (gift : J=0 ∨ ∃ i ∈ F,J+R*Gem.holes N C i ≤ 100000*Z+A) : False := by
  obtain ⟨g,h,b,t⟩ := check ok
  have p : 0 < unit (100000*Z+A) := by have := P.nz; unfold unit; positivity
  refine s A u g ((Oak.win q P O h p b ?_ fund).weaken t)
  rcases gift with j|⟨i,hi,j⟩
  · exact Or.inl (by simp [unit,j])
  refine Or.inr ⟨i,hi,?_⟩
  rify at j
  unfold unit
  push_cast
  linarith only [j]
def tab (r Z H L M E A R m n u : ℕ) (pay : Gate) :=
   bill r Z H E A R 0 u pay && decide (0 < L ∧ 100000*(Z+1) ≤ R*L ∧ Z+2 ≤ r) &&
   (List.range (r-1)).all (fun f => decide (f < L) ||
     Flower.coverLine (r-1) (Z+1) M (100000*Z+A) m n f)
def Flat (r Z H L M E : ℕ) (pay : Gate) :=
  ∃ A R m n u,tab r Z H L M E A R m n u pay
lemma flat [Fintype V] (P : Pivot N X r Z H a δ pay) (O : Orbit N X C Y F r Z H)
    (s : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    (lo : ∀ i ∈ F,L ≤ Gem.holes N C i)
    (amt : M ≤ miss N C F) (fund : (E:ℝ) ≤ ∑ j ∈ C,excess N X r Z j)
    (ok : Flat r Z H L M E pay) : False := by
  obtain ⟨A,R,m,n,u,t⟩ := ok
  rw [tab,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨g,pl,uc,sz⟩,v⟩ := t
  refine stop P O s g ?_ fund (Or.inl rfl)
  have b := O.size
  have nz := P.nz
  have y : C.card=r-1 := by omega
  have k := O.count
  have z := portion P O (Subset.rfl) (Subset.rfl) (by omega) (by omega)
  refine Oak.seat z O.count y lo (fun i hi => y ▸ O.large i hi) amt pl ?_ v
  unfold unit
  rify at uc
  push_cast
  linarith only [uc]
def fork (B Z d T R : ℕ) : Bool :=
  let l := B-(2*d+1)
  let a := B+(B-1)*d
  let c := Z*B+(B-Z)*l
  decide (0 < d ∧ 0 < l ∧ 100000*B ≤ R*a ∧ 100000*Z ≤ R*l ∧
    T*a*c ≤ 100000*(B*d*c+Z*B*l*a))
lemma combine (p : 0 < Z) (u : Z ≤ B) (f : fork B Z d T R)
    (e : l=B-(2*d+1)) : 0 < d ∧ 0 < l ∧ 1 ≤ unit R*(1+(1-1/(B:ℝ))*d) ∧
      (Z:ℝ) ≤ unit R*l ∧ unit T ≤ star 1 B d+star Z B l := by
  unfold fork at f
  obtain ⟨pd,pl,i,j,g⟩ := of_decide_eq_true f
  rw [← e] at pl j g
  have w : 1 ≤ B := by omega
  have z : 0 < (Z:ℝ) := by exact_mod_cast p
  have k : (Z:ℝ) ≤ B := by exact_mod_cast u
  have m : (1:ℝ) ≤ B := by exact_mod_cast w
  have pb : 0 < (B:ℝ) := z.trans_le k
  refine ⟨pd,pl,?_,?_,?_⟩
  · rify [w] at i
    unfold unit
    field_simp
    linarith only [i]
  · rify at j; unfold unit; linarith only [j]
  rify [u,w] at g
  have b := sub_nonneg.mpr k
  have h := sub_nonneg.mpr m
  have eq := Orchid.one_star (Z:=1) (l:=d) (by decide) w
  norm_num at eq
  rw [Orchid.one_star p u,eq,div_add_div,unit,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [g]
  all_goals positivity
def spike (r Z H d E A R J u : ℕ) (pay : Gate) :=
   bill r Z H E A R J u pay && decide (Z+2 ≤ r ∧ (J=0 ∨ J+R*d ≤ 100000*Z+A)) &&
   fork (r-1) Z d (100000*Z+A) R
def Single (r Z H d E : ℕ) (pay : Gate) :=
  ∃ A R J u,spike r Z H d E A R J u pay
lemma single [Fintype V] (P : Pivot N X r Z H a δ pay) (O : Orbit N X C Y F r Z H)
    (s : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    {i : V} (hi : i ∈ F) (eq : Gem.holes N C i=d)
    (fund : (E:ℝ) ≤ ∑ j ∈ C,excess N X r Z j)
    (ok : Single r Z H d E pay) : False := by
  obtain ⟨A,R,J,u,t⟩ := ok
  rw [spike,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨g,sz,j⟩,v⟩ := t
  refine stop P O s g ?_ fund (j.imp id (fun y => ⟨i,hi,by rw [eq];exact y⟩))
  have b := O.size
  rw [show r-1=C.card by omega] at v
  obtain ⟨pd,pl,fc,sc,up⟩ := combine P.nz (by omega) v rfl
  apply Oak.separate P O hi eq pd pl (by omega) _ fc sc up
  intro k hk ne
  have x := O.pair _ hk _ hi ne
  omega
def Close (r Z H : ℕ) (pay : Gate) : Prop :=
  ∀ {V : Type} [Fintype V] {N : SimpleGraph V} {X C Y F : Finset V} {a : ℕ} {δ : ℝ},
    Pivot N X r Z H a δ pay → Best N X C Y F r Z H →
    Stop (fromGraph N) Y (excess N X r Z) δ Z pay → False
lemma old (ok : Orchid.solve r Z H L A m n pay) : Close r Z H pay :=
  fun P o s => Orchid.closed P o.toOrbit s ok
lemma basic (w : 2*M+Z*(Z+1) ≤ 2*(r-1)*Z+1) (ok : Flat r Z H H M 0 pay) :
    Close r Z H pay := by
  intro V _ N X C Y F a δ P o s
  exact flat P o.toOrbit s o.small (quota o.toOrbit w)
    (by rw [Nat.cast_zero];exact sum_nonneg fun j hj => excess_nn P.mi j (o.sub (o.sc hj))) ok
lemma twins (w : 2*M+Z*(Z+1) ≤ 2*(r-1)*Z+1)
    (q : 2*(Z+2)*m+(Z+1)*((Z+1)*(Z+2)) < (Z+1)*(2*(r-1)*(Z+1))+2*(Z+2))
    (lo : Flat r Z H H M H pay) (hi : Flat r Z H H m 0 pay) :
    Close r Z H pay := by
  intro V _ N X C Y F a δ P o s
  rcases o.rich (le_refl H) q with h|h
  · exact flat P o.toOrbit s o.small (quota o.toOrbit w) h lo
  exact flat P o.toOrbit s o.small h
    (by rw [Nat.cast_zero];exact sum_nonneg fun j hj => excess_nn P.mi j (o.sub (o.sc hj))) hi
lemma special (w : 2*M+Z*(Z+1) ≤ 2*(r-1)*Z+1)
    (q : 2*((L-1)+Z*(r-1)+(L-1))+(Z+1)*(Z+2) < 2*(r-1)*(Z+1))
    (lo : ∀ d,H ≤ d → d < L → Single r Z H d H pay) (hi : Flat r Z H L M 0 pay) :
    Close r Z H pay := by
  intro V _ N X C Y F a δ P o s
  by_cases l : ∀ i ∈ F,L ≤ Gem.holes N C i
  · exact flat P o.toOrbit s l (quota o.toOrbit w)
      (by rw [Nat.cast_zero];exact sum_nonneg fun j hj => excess_nn P.mi j (o.sub (o.sc hj))) hi
  push Not at l
  obtain ⟨i,hi,sm⟩ := l
  have atLeast := o.small i hi
  refine single P o.toOrbit s hi rfl ?_ (lo _ atLeast sm)
  rcases o.gain i hi with t|t
  · exact (Nat.cast_le.mpr atLeast).trans t
  have z : (F.erase i).card=Z := by have := card_erase_add_one hi;rw [o.count] at this;omega
  have u : (∑ j ∈ F.erase i,Gem.holes N C j) ≤ Z*(r-1) := by
    rw [← z,← smul_eq_mul]
    apply sum_le_card_nsmul
    intro j hj
    have b := o.size
    have l := o.large _ (mem_erase.mp hj).2
    omega
  unfold miss at t
  rw [← add_sum_erase _ _ hi] at t
  omega
def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H I : ℕ, (H ≤ 3 ∨ Bloom.test r Z H) ∧ Pine.Trial r Z H I pay ∧ choice r Z I ∧ Close r Z H pay
theorem run [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z)
    (set : ∀ H, Few N X r H → Pivot N X r Z H a δ pay)
    (ok : Plan r Z pay) : False := by
  obtain ⟨H,I,f,v,g,c⟩ := ok
  have w : Few N X r H := by
    rcases f with k|k
    · intro Y s t
      have e := M.three17 hr Y s t
      omega
    exact Bloom.tested M nz za pa mi k
  have P := set H w
  obtain ⟨C,h⟩ := clump P za pa v g hx ny
  obtain ⟨Y,F,q,s⟩ := best P h
  exact c P q s
lemma plan35 (p : 1 ≤ Z) (q : Z*(Z+3) < 35) : Plan 35 Z (Hazel.gate 35 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,36,Or.inl (by decide +kernel),Seed.test35z1,by decide +kernel,?_⟩
    exact special (M:=33) (L:=5) (by decide) (by decide) (by
      intro d l u
      interval_cases d
      · exact ⟨75925,26000,97925,2307513,by decide +kernel⟩
      · exact ⟨80000,26000,76000,2051998,by decide +kernel⟩)
      ⟨77124,40000,2852,503,1742507,by decide +kernel⟩
  · refine ⟨4,36,Or.inr (by decide +kernel),Seed.test35z2,by decide +kernel,?_⟩
    exact old (L:=6) (A:=75700) (m:=2665) (n:=470) (by decide +kernel)
  · refine ⟨7,36,Or.inr (by decide +kernel),Seed.test35z3,by decide +kernel,?_⟩
    exact twins (M:=96) (m:=101) (by decide) (by decide)
      ⟨73838,57143,2135,534,3267003,by decide +kernel⟩
      ⟨75172,57143,2846,393,2661268,by decide +kernel⟩
  · refine ⟨13,36,Or.inr (by decide +kernel),Seed.test35z4,by decide +kernel,?_⟩
    exact twins (M:=126) (m:=130) (by decide) (by decide)
      ⟨71970,38462,2187,306,5020495,by decide +kernel⟩
      ⟨75698,38462,2400,280,3343984,by decide +kernel⟩
lemma plan36 (p : 1 ≤ Z) (q : Z*(Z+3) < 36) : Plan 36 Z (Hazel.gate 36 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,37,Or.inl (by decide +kernel),Seed.test36z1,by decide +kernel,?_⟩
    exact special (M:=34) (L:=5) (by decide) (by decide) (by
      intro d l u
      interval_cases d
      · exact ⟨75925,26000,97925,2355663,by decide +kernel⟩
      · exact ⟨80000,26000,76000,2091998,by decide +kernel⟩)
      ⟨76640,40000,2773,484,1817969,by decide +kernel⟩
  · refine ⟨4,37,Or.inr (by decide +kernel),Seed.test36z2,by decide +kernel,?_⟩
    exact old (L:=6) (A:=75200) (m:=2612) (n:=449) (by decide +kernel)
  · refine ⟨8,37,Or.inr (by decide +kernel),Seed.test36z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2317) (n:=411) (by decide +kernel)
  · refine ⟨12,37,Or.inr (by decide +kernel),Seed.test36z4,by decide +kernel,?_⟩
    exact twins (M:=130) (m:=134) (by decide) (by decide)
      ⟨72020,41667,2142,313,4874789,by decide +kernel⟩
      ⟨75061,41667,2380,280,3416462,by decide +kernel⟩
lemma plan37 (p : 1 ≤ Z) (q : Z*(Z+3) < 37) : Plan 37 Z (Hazel.gate 37 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,38,Or.inl (by decide +kernel),Seed.test37z1,by decide +kernel,?_⟩
    exact special (M:=35) (L:=5) (by decide) (by decide) (by
      intro d l u
      interval_cases d
      · exact ⟨75925,26000,97925,2403813,by decide +kernel⟩
      · exact ⟨80000,26000,76000,2131998,by decide +kernel⟩)
      ⟨76188,40000,2698,467,1893354,by decide +kernel⟩
  · refine ⟨4,38,Or.inr (by decide +kernel),Seed.test37z2,by decide +kernel,?_⟩
    exact old (L:=6) (A:=75000) (m:=2546) (n:=438) (by decide +kernel)
  · refine ⟨8,38,Or.inr (by decide +kernel),Seed.test37z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2323) (n:=380) (by decide +kernel)
  · refine ⟨10,38,Or.inr (by decide +kernel),Seed.test37z4,by decide +kernel,?_⟩
    exact twins (M:=134) (m:=138) (by decide) (by decide)
      ⟨72470,50000,1950,389,4513817,by decide +kernel⟩
      ⟨74479,50000,2327,312,3489337,by decide +kernel⟩
lemma plan38 (p : 1 ≤ Z) (q : Z*(Z+3) < 38) : Plan 38 Z (Hazel.gate 38 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,39,Or.inl (by decide +kernel),Seed.test38z1,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75800) (m:=2627) (n:=451) (by decide +kernel)
  · refine ⟨4,39,Or.inr (by decide +kernel),Seed.test38z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2363) (n:=532) (by decide +kernel)
  · refine ⟨7,39,Or.inr (by decide +kernel),Seed.test38z3,by decide +kernel,?_⟩
    exact old (L:=7) (A:=75000) (m:=2075) (n:=462) (by decide +kernel)
  · refine ⟨11,39,Or.inr (by decide +kernel),Seed.test38z4,by decide +kernel,?_⟩
    exact basic (M:=138) (by decide) ⟨73946,45455,1913,348,3562524,by decide +kernel⟩
lemma plan39 (p : 1 ≤ Z) (q : Z*(Z+3) < 39) : Plan 39 Z (Hazel.gate 39 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,40,Or.inl (by decide +kernel),Seed.test39z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75400) (m:=2464) (n:=579) (by decide +kernel)
  · refine ⟨4,40,Or.inr (by decide +kernel),Seed.test39z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2349) (n:=504) (by decide +kernel)
  · refine ⟨8,40,Or.inr (by decide +kernel),Seed.test39z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2236) (n:=352) (by decide +kernel)
  · refine ⟨12,40,Or.inr (by decide +kernel),Seed.test39z4,by decide +kernel,?_⟩
    exact old (L:=12) (A:=75000) (m:=1927) (n:=302) (by decide +kernel)
lemma plan40 (p : 1 ≤ Z) (q : Z*(Z+3) < 40) : Plan 40 Z (Hazel.gate 40 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,41,Or.inl (by decide +kernel),Seed.test40z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75000) (m:=2488) (n:=530) (by decide +kernel)
  · refine ⟨4,41,Or.inr (by decide +kernel),Seed.test40z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2319) (n:=481) (by decide +kernel)
  · refine ⟨8,41,Or.inr (by decide +kernel),Seed.test40z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2188) (n:=344) (by decide +kernel)
  · refine ⟨12,41,Or.inr (by decide +kernel),Seed.test40z4,by decide +kernel,?_⟩
    exact old (L:=12) (A:=75000) (m:=1962) (n:=273) (by decide +kernel)
lemma plan41 (p : 1 ≤ Z) (q : Z*(Z+3) < 41) : Plan 41 Z (Hazel.gate 41 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,42,Or.inl (by decide +kernel),Seed.test41z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75000) (m:=2435) (n:=512) (by decide +kernel)
  · refine ⟨4,42,Or.inr (by decide +kernel),Seed.test41z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2284) (n:=461) (by decide +kernel)
  · refine ⟨8,42,Or.inr (by decide +kernel),Seed.test41z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2142) (n:=335) (by decide +kernel)
  · refine ⟨12,42,Or.inr (by decide +kernel),Seed.test41z4,by decide +kernel,?_⟩
    exact old (L:=12) (A:=75000) (m:=1944) (n:=260) (by decide +kernel)
  · refine ⟨23,9,Or.inr (by decide +kernel),Seed.test41z5,by decide +kernel,?_⟩
    exact basic (M:=185) (by decide) ⟨73269,26087,1734,178,4637213,by decide +kernel⟩
lemma plan42 (p : 1 ≤ Z) (q : Z*(Z+3) < 42) : Plan 42 Z (Hazel.gate 42 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,43,Or.inl (by decide +kernel),Seed.test42z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75000) (m:=2378) (n:=498) (by decide +kernel)
  · refine ⟨4,43,Or.inr (by decide +kernel),Seed.test42z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2247) (n:=443) (by decide +kernel)
  · refine ⟨7,43,Or.inr (by decide +kernel),Seed.test42z3,by decide +kernel,?_⟩
    exact old (L:=7) (A:=75000) (m:=2096) (n:=357) (by decide +kernel)
  · refine ⟨11,43,Or.inr (by decide +kernel),Seed.test42z4,by decide +kernel,?_⟩
    exact old (L:=11) (A:=75000) (m:=1908) (n:=269) (by decide +kernel)
  · refine ⟨20,43,Or.inr (by decide +kernel),Seed.test42z5,by decide +kernel,?_⟩
    exact basic (M:=190) (by decide) ⟨72789,30000,1707,193,4710652,by decide +kernel⟩
lemma plan43 (p : 1 ≤ Z) (q : Z*(Z+3) < 43) : Plan 43 Z (Hazel.gate 43 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,44,Or.inl (by decide +kernel),Seed.test43z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75000) (m:=2322) (n:=486) (by decide +kernel)
  · refine ⟨4,44,Or.inr (by decide +kernel),Seed.test43z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2210) (n:=426) (by decide +kernel)
  · refine ⟨8,44,Or.inr (by decide +kernel),Seed.test43z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2056) (n:=320) (by decide +kernel)
  · refine ⟨11,44,Or.inr (by decide +kernel),Seed.test43z4,by decide +kernel,?_⟩
    exact old (L:=11) (A:=75000) (m:=1874) (n:=263) (by decide +kernel)
  · refine ⟨21,44,Or.inr (by decide +kernel),Seed.test43z5,by decide +kernel,?_⟩
    exact old (L:=21) (A:=75000) (m:=1623) (n:=187) (by decide +kernel)
lemma plan44 (p : 1 ≤ Z) (q : Z*(Z+3) < 44) : Plan 44 Z (Hazel.gate 44 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,45,Or.inl (by decide +kernel),Seed.test44z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75000) (m:=2270) (n:=474) (by decide +kernel)
  · refine ⟨4,45,Or.inr (by decide +kernel),Seed.test44z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2163) (n:=415) (by decide +kernel)
  · refine ⟨8,45,Or.inr (by decide +kernel),Seed.test44z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2015) (n:=313) (by decide +kernel)
  · refine ⟨12,45,Or.inr (by decide +kernel),Seed.test44z4,by decide +kernel,?_⟩
    exact old (L:=12) (A:=75000) (m:=1841) (n:=246) (by decide +kernel)
  · refine ⟨22,45,Or.inr (by decide +kernel),Seed.test44z5,by decide +kernel,?_⟩
    exact old (L:=22) (A:=75000) (m:=1654) (n:=164) (by decide +kernel)
lemma plan45 (p : 1 ≤ Z) (q : Z*(Z+3) < 45) : Plan 45 Z (Hazel.gate 45 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,46,Or.inl (by decide +kernel),Seed.test45z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75000) (m:=2219) (n:=463) (by decide +kernel)
  · refine ⟨4,46,Or.inr (by decide +kernel),Seed.test45z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2117) (n:=406) (by decide +kernel)
  · refine ⟨8,46,Or.inr (by decide +kernel),Seed.test45z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=1976) (n:=306) (by decide +kernel)
  · refine ⟨12,46,Or.inr (by decide +kernel),Seed.test45z4,by decide +kernel,?_⟩
    exact old (L:=12) (A:=75000) (m:=1808) (n:=242) (by decide +kernel)
  · refine ⟨22,46,Or.inr (by decide +kernel),Seed.test45z5,by decide +kernel,?_⟩
    exact old (L:=22) (A:=75000) (m:=1629) (n:=161) (by decide +kernel)
lemma checked (hr : 35 ≤ r) (ur : r < 46) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (Hazel.gate r Z) := by
  interval_cases r
  · exact plan35 p q
  · exact plan36 p q
  · exact plan37 p q
  · exact plan38 p q
  · exact plan39 p q
  · exact plan40 p q
  · exact plan41 p q
  · exact plan42 p q
  · exact plan43 p q
  · exact plan44 p q
  · exact plan45 p q
theorem impossible (hHolds : ∀ δ, 0.02222 ≤ δ → δ ≤ 0.02858 → ∀ b, Crest.Holds δ b) [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 35 ≤ r) (ur : r < 46) : False := by
  have lo := M.lo
  have rp : (35:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.02222 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤45 by exact_mod_cast (show r ≤ 45 by omega)])
  have ud : δ ≤ 0.02858 := (div_le_iff₀ pr).mpr (by linarith only [rp])
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  exact run M (by omega) loz za pa mi hx s
    (fun _ f => Hazel.first (hHolds δ ld ud) M (by omega) ⟨ld,ud⟩ rate loz mi f) (checked hr ur loz gap)
theorem thirtyFive (hHolds : ∀ δ, 0.02222 ≤ δ → δ ≤ 0.02858 → ∀ b, Crest.Holds δ b) (r : ℕ) (hr : 35 ≤ r) (ur : r < 46) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible hHolds M hr ur
end Elm
end
end Packet617
end Bounty

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R5_H3_R1_H4_R1.H2 := by
  intro hHolds r hr ur V _ _ hV coloring
  refine Bounty.Packet617.Elm.thirtyFive (fun δ ld ud b U _ G Y v t hsys hbx hgap pb hsf => ?_) r hr ur hV coloring
  classical
  have hsq : ∀ f : U → ℝ, Bounty.Packet617.sq G Y f = ∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if G.link i j then 1 else 0 := by
    intro f
    simp only [Bounty.Packet617.sq, Bounty.Packet617.rect, Bounty.Packet617.Web.hit]
  have hA : (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - 2 * (∑ i ∈ Y, v i) + (b : ℝ) +
      1.57 * (∑ i ∈ Y, v i * (t i - 1)) ≤ 1.004 := by
    simpa only [Bounty.Packet617.energy, Bounty.Packet617.lengthCost, hsq] using hsf.1
  have hE : (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) +
      1.57 * (∑ i ∈ Y, v i * (t i - 1)) ≤ 1.004 := by
    have := hsf.2
    simp only [Bounty.Packet617.energy, Bounty.Packet617.lengthCost, hsq] at this
    linarith only [this]
  have res := hHolds δ ld ud b pb G.link Y v t G.diag (fun _ _ h => G.sym h) hsys.pos hsys.len hsys.cap
    (fun f hf => by simpa only [hsq, Bounty.Packet617.normCost] using hsys.pal f hf)
    (fun f hf hle => by simpa only [hsq] using hbx f hf hle)
    hgap hA hE
  have hEq : Bounty.Packet617.energy G Y v b + ((∑ i ∈ Y, v i) - (b : ℝ)) =
      (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) := by
    simp only [Bounty.Packet617.energy, hsq]; ring
  refine ⟨res.1, ?_⟩
  simpa only [Bounty.Packet617.Crest.Target, Bounty.Packet617.Crest.Limit, Bounty.Packet617.Crest.phi,
    Bounty.Packet617.Crest.quad, Bounty.Packet617.Crest.pitch, Bounty.Packet617.Crest.tilt,
    Bounty.Packet617.lengthCost, hEq] using res.2
