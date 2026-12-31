import OMAReductions.R_Erdos617_erdos_617_R5_H4_R1_H1_R1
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
namespace Bay
open Strong Sample
variable {δ γ ν z c k e T E P F J H n h f r U B u d a w x y j p t o : ℝ}
def den (a t k f : ℝ) := a*f+t*k*(1-f)
def hit (t k f : ℝ) := t*k*(1-f)
def base (p o : ℝ) := (1-p)*(0.75001+0.24999*o)
def off (p o : ℝ) := (1-p)*(0.5+0.5*o)
def al (p o a t k f : ℝ) :=
  off p o*den a t k f+p*hit t k f
def total (p o a t k f : ℝ) :=
  base p o*den a t k f+p*hit t k f
def share (p a k : ℝ) := p*a*k
def extraPay (d v R : ℝ) := 2*d*v+v^2*R
variable {s b m M Y v i L R H₀ : ℝ}
def overall (s b : ℝ) := s+b/2
def charge (s b x y : ℝ) := 2*s*x+b*y
def amount (M s b w z : ℝ) := M+overall s b*w^2*z
end Bay
end
end Packet617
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
namespace Bay.Haven
open Bits
variable {δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f E P J h u : ℝ} {R₀ R₁ H₁ L₀ L₁ γ₀ γ₁ u₀ a c A H : ℝ}
variable {d V₀ V₁ F N : ℝ}
def rate (δ z T : ℝ) := 2.08*δ+(2.5-1.8*T)*z*z
def reach (δ z : ℝ) := δ*z*(1.04+1.85*z)
def fee (δ T Q : ℝ) := δ*(2.05+T+1.9*Q)
end Bay.Haven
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
namespace Cedar
open Local617 Quartz Gem Pine
variable {N : SimpleGraph V} {Z H I m n : ℕ} {pay : Gate}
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
end Elm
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
namespace Iris
open Arcs
variable {N : SimpleGraph V} {n : ℕ}
def bare (w l : V → ℝ) (i : V) := w i * max 0 (2-l i)
def Bound (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∀ C ⊆ X, Full G C → ∑ i ∈ C,bare w l i ≤ 1-δ
lemma root (M : Local617.Core N r X a) (pd : 0 < δ) (rate : (r:ℝ)*δ=1) :
    Bound (fromGraph N) X (fun _ => δ) (fun _ => 1) δ := by
  intro C s c
  have h := M.cl C s (fun i hi j hj ne => (c i hi j hj).resolve_left ne)
  have := M.hr
  have w : (C.card:ℝ)+1 ≤ r := by exact_mod_cast (show C.card+1 ≤ r by omega)
  simp only [bare,show (2:ℝ)-1=1 by norm_num,max_eq_right zero_le_one,
    mul_one,sum_const,nsmul_eq_mul]
  linarith only [rate,mul_le_mul_of_nonneg_right w pd.le]
namespace Bound
variable (h : Bound G X w l δ)
include h
lemma step (d : D.Ready G Y) (s : Y ⊆ X) (len : ∀ i ∈ X,1 ≤ l i) (R : W → W → Prop) :
    Bound (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) (D.newL l) δ := by
  intro C u c
  let F := (X\Y).filter fun i => (Sum.inl i : V ⊕ W) ∈ C
  have f : F ⊆ X := (filter_subset _ _).trans sdiff_subset
  have g : Full G F := fun _ hi _ hj =>
    c _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
  have sub : F.image Sum.inl ⊆ C := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hi).2
  have zero (j : V ⊕ W) (hj : j ∈ C) (nj : j ∉ F.image Sum.inl) :
      bare (D.newW w) (D.newL l) j=0 := by
    cases j with
    | inl i =>
      exact (nj (mem_image.mpr ⟨i,mem_filter.mpr ⟨inl_mem_disjSum.mp (u hj),hj⟩,rfl⟩)).elim
    | inr e =>
      have he := inr_mem_disjSum.mp (u hj)
      have t : 2 ≤ D.newL l (.inr e) := add_le_add (len _ (s (d.left _ he))) (len _ (s (d.right _ he))) |>.trans' (by norm_num)
      unfold bare
      rw [max_eq_left (sub_nonpos.mpr t),mul_zero]
  rw [← sum_subset sub zero,sum_image (Function.Injective.injOn Sum.inl_injective)]
  exact h F f g
end Bound
end Iris
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Bay.Slate
open Strong Sample Arcs
variable {γ ν z c k e T E P J F H Q u h f q m d : ℝ}
structure Span (δ : ℝ) : Prop where
  ld : 0.02941 ≤ δ
  ud : δ ≤ 0.04167
lemma Span.pd (s : Span δ) : 0 < δ := by linarith only [s.ld]
structure Board (δ H m T z Q : ℝ) (b : ℕ) extends Span δ where
  pz : 0 < z
  nt : 0 ≤ T
  ut : T ≤ 0.67
  two : 2 ≤ b
  bm : (b:ℝ) ≤ m
  mb : m ≤ b+0.09
  eq : H+m*z=Q
  nh : 0 ≤ H
  pal : Q ≤ δ*((m+T)^2-m)
  cap : Q ≤ 1.012-1.53*T
open Haven (reach fee rate)
def loss (δ z Q : ℝ) := 0.31*δ*z*Q
end Bay.Slate
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Gale
open Strong Arcs
variable {c b z n A Q T u γ ν β k e P J E H R t₀ K B N L : ℝ}
open Strong.Sample
variable {Λ : ℝ}
variable {h u : V → ℝ} {j₀ : ℕ} {E₀ ρ : ℝ}
open Bay (den hit al total share overall amount charge extraPay)
variable {δ γ ν z c k e T E P F J H n h f r U B u d a w x y j p t o : ℝ}
variable {s b m M Y v i L R H₀ : ℝ}
def quote (t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j : ℝ) :=
  let c := 1+z-k
  L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k) -
    overall s b*(extraPay (w*z) v (1-k+e)*c + w^2*z*R) - m*γ*T - M*H₀ + s*t₀*(2*(z+δ-Λ)*c-t₀*K)
def test (t₀ Λ δ z k e s b w v x y i f : ℝ) :=
  let c := 1+z-k
  k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f) +
    charge s b x y*(w*z+v*(1-k+e-f))) + i*f*(1-k-z+2*e-f) + 2*k*t₀*s*x*(z+δ-Λ)
def mark (t₀ Λ δ z k T γ s b m a x y : ℝ) :=
  let c := 1+z-k
  (a+m)*γ-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y)-2*s*t₀*Λ
def slope (t₀ Λ δ z T γ s b m Y x y : ℝ) :=
  (m+Y)*γ-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2)-2*t₀*s*x*Λ
def primary (t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f E : ℝ) :=
  let a := 1+2*Y+j
  let W := den a t k f
  W*(quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j+test t₀ Λ δ z k e s b w v x y i f+
      mark t₀ Λ δ z k T γ s b m a x y*E) - (k*total p o a t k f + share p a k * γ * E)
def secondary (t₀ Λ δ z k T γ s b m Y j p o t x y f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*slope t₀ Λ δ z T γ s b m Y x y+al p o a t k f*γ
def third (t₀ z k ν s b M Y w v j p o t x y i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)-i*f)+al p o a t k f*ν*k
def fourth (t₀ z k ν s b M Y w j p t i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(amount M s b w z + 2*t₀*s + ν*a-i)-share p a k * ν
structure Pass (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f : ℝ) : Prop where
  nj : 0 ≤ j
  np : 0 ≤ p
  pt : p ≤ t
  nt : 0 < t
  ut : t ≤ 1
  no : 0 ≤ o
  uo : o ≤ 1
  nx : 0 ≤ x
  ux : x ≤ 1
  ny : 0 ≤ y
  uy : y ≤ 1
  ni : 0 ≤ i
  first : 0 ≤ primary t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f 0
  last : 0 ≤ primary t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f T
  two : 0 ≤ secondary t₀ Λ δ z k T γ s b m Y j p o t x y f
  three : 0 ≤ third t₀ z k ν s b M Y w v j p o t x y i f
  four : 0 ≤ fourth t₀ z k ν s b M Y w j p t i f
structure Table (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v : ℝ) : Prop where
  ns : 0 ≤ s
  nb : 0 ≤ b
  nm : 0 ≤ m
  nM : 0 ≤ M
  nY : 0 ≤ Y
  nw : 0 ≤ w
  nv : 0 ≤ v
  get : ∀ f : ℝ, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
    Pass t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f
end Gale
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
namespace Gale.Soar
open Bay.Haven (fee rate reach)
open Bay.Slate (loss)
open Bay (den hit base off al total share amount overall extraPay charge)
open Bits
def Sufficient (d a z T Q H m : ℝ) :=
  ∃ H₀, H ≤ H₀ ∧ ∃ u Λ Δ, 0 ≤ u ∧ d*(m+T) ≤ Λ ∧ d*((m+T)^2-m) ≤ Δ ∧
    ∃ s b n M Y w v, Table u Λ (Δ-Q) d z (z*a) (reach d z) T (fee d T Q) (rate d z T)
      Q H₀ (loss d z Q) s b n M Y w v
end Gale.Soar
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Glacier
open Bits
def quad (δ : ℝ) := 0.545+5.29*δ
def tilt (δ : ℝ) : ℝ := 1.606-0.38*δ
def pitch (δ : ℝ) := 2+1.04*δ
def phi (δ Q T : ℝ) := Q*(1.06+quad δ*Q)+T*(pitch δ+tilt δ*Q+T)
end Glacier
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Swell
open Strong Arcs
open Strong.Sample (sqFee)
variable {c b z n A Q T u γ ν β k e P J E H R t₀ K B N L Λ : ℝ}
variable {h u : V → ℝ} {j₀ : ℕ} {E₀ ρ : ℝ}
open Bay (den hit al total share overall amount charge extraPay)
variable {δ γ ν z c k e T E P F J H n h f r U B u d a w x y j p t o : ℝ}
variable {s b m M Y v i L R H₀ : ℝ}
def quote (t₀ Λ K δ z k e T _γ R H₀ L s b m M Y w v j : ℝ) :=
  let c := 1+z-k
  L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-L-0.24999*k) -
    overall s b*(extraPay (w*z) v (1-k+e)*c + w^2*z*R) - m*(3.5*δ)*T - M*H₀ + s*t₀*(2*(z+δ-Λ)*c-t₀*K)
def test (t₀ Λ δ z k e s b w v x y i f : ℝ) :=
  let c := 1+z-k
  k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2*y-f) +
    charge s b x y*(w*z+v*(1-k+e-f))) + i*f*(1-k-z+2*e-f) + 2*k*t₀*s*x*(z+δ-Λ)
def mark (t₀ Λ δ z k T γ s b m a x y : ℝ) :=
  let c := 1+z-k
  a*γ+m*(3.5*δ)-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y)-2*s*t₀*Λ
def slope (t₀ Λ δ z T γ s b m Y x y : ℝ) :=
  m*(3.5*δ)+Y*γ-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2)-2*t₀*s*x*Λ
def primary (t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f E : ℝ) :=
  let a := 1+2*Y+j
  let W := den a t k f
  W*(quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j+test t₀ Λ δ z k e s b w v x y i f+
      mark t₀ Λ δ z k T γ s b m a x y*E) - (k*total p o a t k f + share p a k * γ * E)
def secondary (t₀ Λ δ z k T γ s b m Y j p o t x y f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*slope t₀ Λ δ z T γ s b m Y x y+al p o a t k f*γ
def third (t₀ z k ν s b M Y w v j p o t x y i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)-i*f)+al p o a t k f*ν*k
def fourth (t₀ z k ν s b M Y w j p t i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(amount M s b w z + 2*t₀*s + ν*a-i)-share p a k * ν
structure Pass (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f : ℝ) : Prop where
  nj : 0 ≤ j
  np : 0 ≤ p
  pt : p ≤ t
  nt : 0 < t
  ut : t ≤ 1
  no : 0 ≤ o
  uo : o ≤ 1
  nx : 0 ≤ x
  ux : x ≤ 1
  ny : 0 ≤ y
  uy : y ≤ 1
  ni : 0 ≤ i
  first : 0 ≤ primary t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f 0
  last : 0 ≤ primary t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f T
  two : 0 ≤ secondary t₀ Λ δ z k T γ s b m Y j p o t x y f
  three : 0 ≤ third t₀ z k ν s b M Y w v j p o t x y i f
  four : 0 ≤ fourth t₀ z k ν s b M Y w j p t i f
structure Table (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v : ℝ) : Prop where
  ns : 0 ≤ s
  nb : 0 ≤ b
  nm : 0 ≤ m
  nM : 0 ≤ M
  nY : 0 ≤ Y
  nw : 0 ≤ w
  nv : 0 ≤ v
  get : ∀ f : ℝ, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
    Pass t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f
open Bay.Haven (reach rate fee)
open Bay.Slate (loss)
variable {R₀ R₁ H₁ L₀ L₁ γ₀ γ₁ Δ : ℝ}
def Pair (t₀ Λ Δ δ z k e T γ₀ γ₁ ν R₀ R₁ H₁ L₀ L₁ s b m M Y w v j p o t x y i f : ℝ) :=
   Pass t₀ Λ (Δ-R₀) δ z k e T γ₀ ν (5*z) 0 L₀ s b m M Y w v j p o t x y i f ∧
   0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ (5*z+H₁) H₁ L₁ s b m M Y w v j p o t x y i f 0 ∧
   0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ (5*z+H₁) H₁ L₁ s b m M Y w v j p o t x y i f T ∧
   0 ≤ secondary t₀ Λ δ z k T γ₁ s b m Y j p o t x y f
end Swell
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Swell.Heron
open Bay.Haven (fee rate reach)
open Bay.Slate (loss)
open Bay (den hit base off al total share amount overall extraPay charge)
open Bits
def Sufficient (d a z T Q H m : ℝ) :=
  ∃ H₀, H ≤ H₀ ∧ ∃ u Λ Δ, 0 ≤ u ∧ d*(m+T) ≤ Λ ∧ d*((m+T)^2-m) ≤ Δ ∧
    ∃ s b n M Y w v, Table u Λ (Δ-Q) d z (z*a) (reach d z) T (fee d T Q) (rate d z T)
      (5*z+H₀) H₀ (loss d z Q) s b n M Y w v
end Swell.Heron
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Glacier
open Bay.Slate (Span)
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}
namespace SpanPrice
variable (s : Span δ)
include s
lemma lw : 0.69 ≤ quad δ := by unfold quad; linarith only [s.ld]
lemma pw : 0 < quad δ := by linarith only [lw s]
lemma lt : 1.59 ≤ tilt δ := by unfold tilt; linarith only [s.ud]
lemma ut : tilt δ ≤ 1.61 := by unfold tilt; linarith only [s.ld]
lemma pt : 0 < tilt δ := by linarith only [lt s]
end SpanPrice
open SpanPrice
open SpanPrice
variable {X Y U V i q₀ q₁ : ℝ}
lemma phi_diff (δ X Y U V : ℝ) :
    phi δ Y V-phi δ X U =
      (Y-X)*(1.06+quad δ*(X+Y)+tilt δ*V)+(V-U)*(pitch δ+tilt δ*X+U+V) := by
  unfold phi
  ring
lemma phi_rise (s : Span δ) (nx : 0 ≤ X) (xy : X ≤ Y) (u : -0.101 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have k : 0 ≤ 1.06+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_nonneg (pw s).le (add_nonneg nx (nx.trans xy)),
      mul_le_mul_of_nonneg_left u (pt s).le,ut s]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) k]
end Glacier
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Bay.Slate
open Strong Sample Arcs
variable {γ ν z c k e T E P J F H Q u h f q m d : ℝ}
def Corridor (δ z T Q H m : ℝ) (b : ℕ) :=
  ∀ a, 1.85 ≤ a → a ≤ 4.001 → 0.098 ≤ z → 4 ≤ b → b ≤ 5 →
    Gale.Soar.Sufficient δ a z T Q H m ∨ b = 5 ∧ Swell.Heron.Sufficient δ a z T Q H m
end Bay.Slate
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Glacier
open Arcs SpanPrice
open Bay.Slate (Span Board)
def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) :=
  energy G X w a+1.53*lengthCost X w l ≤ 1.012 ∧
    energy G X w a+((∑ i ∈ X,w i)-(a:ℝ))+1.53*lengthCost X w l ≤ 1.012
variable {z d T : ℝ}
def Limit (δ A T M : ℝ) : Prop :=
  M ≤ 2.08*δ ∧ M ≤ δ*phi δ (A+M) T
def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  Limit δ (energy G X w a) (lengthCost X w l) ((∑ i ∈ X,w i)-(a:ℝ))
def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, System N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → Iris.Bound N Y v t δ → 0 < b → Safe N Y v t b → Target N Y v t δ b
def Certified (δ : ℝ) :=
  ∀ {H m T z Q : ℝ} {b : ℕ}, Board δ H m T z Q b →
    δ*phi δ Q T < m-(b:ℝ) → Bay.Slate.Corridor δ z T Q H m b
end Glacier
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Tundra
open Arcs Glacier Wall
open Bay.Slate (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}
def scale := 0x186a0
def price (r Z A c k : ℕ) : Bool :=
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  decide (1000*X+0x5fa*T ≤ 0x3f4*L ∧
    scale*(X*(0x424*r*L+(545*r+0x14aa)*X)+T*((0x7d0*r+0x410)*L+0x646*r*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2)+scale*380*T*X)
lemma result {X T L : ℕ} (p : Span δ) (e : (r:ℝ)*δ=1)
    (pl : 0 < (L:ℝ)) (pr : 0 < (r:ℝ))
    (xt : (T:ℝ) = (L:ℝ)*t)
    (nx : 0 ≤ u) (ux : (L:ℝ)*u ≤ X)
    (ok : scale*(X*(0x424*r*L+(545*r+0x14aa)*X)+T*((0x7d0*r+0x410)*L+0x646*r*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2)+scale*380*T*X) :
    Glacier.phi δ u t < 1+unit A := by
  have nt : 0 ≤ t := nonneg_of_mul_nonneg_right (xt ▸ Nat.cast_nonneg (α:=ℝ) T) pl
  apply lt_of_le_of_lt (phi_rise p nx ((le_div_iff₀' pl).mpr ux) (by linarith only [nt] : -0.101 ≤ t))
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  rw [pe,show t=(T:ℝ)/L from (eq_div_iff pl.ne').mpr (by linarith only [xt])]
  unfold Wall.unit Glacier.phi Glacier.quad tilt pitch
  unfold scale at ok
  rify at ok
  field_simp
  linarith only [ok]
lemma check (p : Span δ) (e : (r:ℝ)*δ=1)
    (ok : price r Z A c k) (na : 0 ≤ u)
    (z0 : z = (Z:ℝ)*δ) (t0 : t=z+unit A*δ)
    (paid : u+2*t+z^2-unit c*t^2+unit k*δ^2 ≤ 1-δ+δ^2) :
    u+(1+unit A)*δ+1.53*t ≤ 1.012 ∧ Glacier.phi δ (u+(1+unit A)*δ) t < 1+unit A := by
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
        (0x186a0*((b:ℝ)*(0x186a0*Z+n)+(0x186a0*Z:ℝ)^2)+k*(0x186a0:ℝ)^2) =
        0x186a0*((b:ℝ)^2+0x186a0^2)+c*(n:ℝ)^2 := by
      unfold L b n scale m
      rw [t0,z0,pe]
      unfold unit
      push_cast
      field_simp
      ring
    linarith only [h,g]
  have ok' := of_decide_eq_true ok
  constructor
  · have g : 1000*X+0x5fa*T ≤ 0x3f4*L := ok'.1
    push_cast at em
    rify at g
    change u+m+1.53*t ≤ 1.012
    apply le_of_mul_le_mul_left _ pl
    linarith only [xt,xu,g]
  exact result p e pl pr xt nm xu ok'.2
theorem launch (hHolds : ∀ b, Glacier.Holds δ b) [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (pa : 0 < a)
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
  have b := hHolds a t (v.box box sub R) (gap.update v.toReady sub) (ir.step v.toReady sub h.len R) pa (by
    unfold Safe
    rw [line,D.new_total sub,size,n,norm]
    exact ⟨by linarith only [u,show 0 ≤ (1+unit A)*δ by unfold unit; have := p.pd; positivity],u⟩)
  have claim := b.2
  rw [line,D.new_total sub,size,n,norm] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])
open Gem Local617 Quartz
variable {N : SimpleGraph V} {H : ℕ}
def gate (r Z : ℕ) : Gate := fun A E => price r Z A 0x61a80 E
lemma first (hHolds : ∀ b, Glacier.Holds δ b) [Fintype V] (M : Core N r X (a+1)) (pa : 0 < a)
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
    (Sharp.Gap.one _) (Iris.root M pd rate) pa p rate en L size hx count rfl valid v ?_ ?_
  · rw [eq]
    unfold Wall.unit
    push_cast
    ring
  rw [show Wall.unit 0x61a80=4 by norm_num [Wall.unit],sub_self,zero_mul,zero_add]
  have e : D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
      (surplus (fromGraph N) X (fun _ => δ) (Z*δ)) =
      D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
        (fun i => δ*excess N X r Z i) := by
    exact sum_congr rfl fun i hi => by rw [excess_eq rate (row_sub _ _ _ hi)]
  rw [e,mul_comm (Wall.unit E)]
  exact bonus
end Tundra
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Willow
open Quartz Local617 Gem
variable {i j : V} {N : SimpleGraph V} {Z H I m n h : ℕ} {pay : Gate}
def tax (N : SimpleGraph V) (X : Finset V) (r Z : ℕ) (i : V) :=
  deg N X i+1-(r+Z)
lemma cost (M : Core N r X a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) :
    (∑ i ∈ X,tax N X r Z i) ≤ Bloom.limit r Z a := by
  have he : (∑ i ∈ X,tax N X r Z i) + X.card*(r+Z) = mass N X+X.card := by
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    trans ∑ i ∈ X,(deg N X i+1)
    · exact sum_congr rfl fun i hi => Nat.sub_add_cancel (mi i hi)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
    rfl
  rw [M.n] at he
  apply le_min
  · have g := M.pay
    rw [M.n] at g
    apply Nat.le_sub_of_add_le
    linarith only [g,he]
  have g := M.pal.other_budget (by have := M.lo; omega) M.cap M.n
  rw [M.n] at g
  have h : r-1+1=r := by have := M.hr; omega
  have c : a-1+1=a := by have := M.lo; omega
  have k : 3*a-1+1=3*a := by have := M.lo; omega
  apply Nat.le_sub_of_add_le
  linarith only [g,he,congrArg (fun m => m*(r*a*(a-1))) h,
    congrArg (fun m => r^2*a*m) c,congrArg (fun m => r*a*m) c,congrArg (fun m => (r-1)*m) k,congrArg (· * (4*a)) h,
    congrArg (· * (3*a)) h,h]
lemma reflect (hi : i ∈ X) (hj : j ∈ X) : j ∈ block N X i ↔ i ∈ block N X j := by
  simp only [block,mem_insert,mem_filter,hi,hj,true_and]
  rw [eq_comm,SimpleGraph.adj_comm]
lemma double (w : V → ℕ) : (∑ i ∈ X,∑ j ∈ block N X i,w j) =
    ∑ i ∈ X,(deg N X i+1)*w i := by
  have a (i : V) (hi : i ∈ X) (f : V → ℕ) : (∑ j ∈ block N X i,f j) =
      ∑ j ∈ X,if j ∈ block N X i then f j else 0 := by
    rw [← sum_filter,show X.filter (· ∈ block N X i) = block N X i by
      ext j
      exact mem_filter.trans (and_iff_right_of_imp (fun h => block_subset N hi h))]
  rw [sum_congr rfl (fun i hi => a i hi w),sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← block_card,← smul_eq_mul,← sum_const,a i hi]
  exact sum_congr rfl fun j hj => by simp only [reflect (N:=N) hi hj]
lemma amount (I R t : ℕ) : (if t=0 then 0 else I)+(R+t)*min I t ≤ (R+I+1)*t := by
  split
  · subst t; simp
  rcases le_total t I with l|l
  · rw [min_eq_right l]
    have p : 1 ≤ t := by omega
    nlinarith [Nat.mul_le_mul_right (t-1) l,Nat.sub_add_cancel p,
      congrArg (· * t) (Nat.sub_add_cancel p),congrArg (· * I) (Nat.sub_add_cancel p)]
  rw [min_eq_left l]; nlinarith
def Room (r Z a I : ℕ) :=
  (r+Z+I+1)*Bloom.limit r Z a < (a*r+1)*I
def Local (N : SimpleGraph V) (X Y : Finset V) (r Z I : ℕ) :=
  I = 0 ∨ ∑ i ∈ Y,excess N X r Z i < I
lemma select (M : Core N r X a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (room : Room r Z a I) :
    ∃ x ∈ X,(block N X x).card=r+Z ∧ Local N X (block N X x) r Z I := by
  let e := tax N X r Z
  let w i := min I (e i)
  let u i := if e i = 0 then 0 else I
  have g : (∑ i ∈ X,(u i+∑ j ∈ block N X i,w j)) < ∑ _ ∈ X,I := by
    rw [sum_add_distrib,double,← sum_add_distrib,sum_const,smul_eq_mul,M.n]
    refine lt_of_le_of_lt ?_ ((Nat.mul_le_mul_left _ (cost M mi)).trans_lt room)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [show deg N X i+1=r+Z+e i from (Nat.add_sub_of_le (mi i hi)).symm]
    exact amount _ _ _
  obtain ⟨i,hi,b⟩ := exists_lt_of_sum_lt g
  have v : e i = 0 := by
    by_contra n
    rw [show u i=I by simp [u,n]] at b
    omega
  refine ⟨i,hi,?_,Or.inr ?_⟩
  · rw [block_card]
    have := mi i hi
    dsimp [e,tax] at v
    omega
  have y : (∑ j ∈ block N X i,w j) < I := by omega
  have t : (∑ j ∈ block N X i,excess N X r Z j) = ↑(∑ j ∈ block N X i,w j) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    have p := (single_le_sum (f:=w) (by intros; omega) hj).trans_lt y
    have f : e j < I := (min_lt_iff.mp p).resolve_left (lt_irrefl I)
    dsimp only [w]
    rw [min_eq_right f.le]
    unfold excess e tax
    rw [Nat.cast_sub (mi j (block_subset N hi hj))]
    push_cast
    rfl
  rw [t]
  exact_mod_cast y
def choice (r Z I : ℕ) := decide (I=0) || (List.range r).all fun a =>
  decide (a < Z+3 ∨ r ≤ Z*a ∨ (r+Z+I+1)*Bloom.limit r Z a < (a*r+1)*I)
open Jewel Arcs
lemma pair_budget (s : Y ⊆ X) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hi : i ∈ Y) (hj : j ∈ Y) (n : i ≠ j) :
    excess N X r Z i + excess N X r Z j ≤ ∑ p ∈ Y,excess N X r Z p := by
  have u := sum_le_sum_of_subset_of_nonneg (f:=excess N X r Z)
    (show ({i,j}:Finset V) ⊆ Y from insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩)
    (fun t ht _ => excess_nn mi t (s ht))
  simpa [n] using u
def near (r Z k h I : ℕ) := if I=0 then 0 else r+1-(Z+k+h+I)
lemma guard (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (ny : Y.card=r+Z) (em : (mid D Y).card=k) (eh : (high D Y).card=h)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (wc : Local N X Y r Z I)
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
  split
  · omega
  next w =>
    have c := wc.resolve_left w
    have t := partition_card D Y
    rw [ny,em,eh] at t
    rw [Nat.sub_le_iff_le_add]
    rify at t ⊢
    have b := pair_budget s mi hi jy (show i ≠ j from fun e => v (.inl e))
    linarith only [b,t,d,c]
lemma cap (m : Balanced D G Y) (i : V) : (core D).pay i ≤ 1/2 := by
  by_cases h : D.pay i = 1/2
  · exact (core_pay m h).le
  have n (e) (he : e ∈ (core D).E) := core_within m e he
  rw [Arcs.pay,both,Pi.add_apply,Pool.avoid (f:=(core D).fst) (i:=i) (core D).wt (fun e he g =>
    h (g ▸ (mem_filter.mp (n e he).1).2)), Pool.avoid (f:=(core D).snd) (i:=i) (core D).wt (fun e he g =>
    h (g ▸ (mem_filter.mp (n e he).2).2))]
  norm_num
lemma limit (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (ny : Y.card=r+Z)
    (em : (mid D Y).card=k) (eh : (high D Y).card=h) (wc : Local N X Y r Z I) :
    ¬(0 < I ∧ 2*I ≤ k*(r+1-(Z+k+h))) := by
  rintro ⟨ip,w⟩
  have c := wc.resolve_left ip.ne'
  have t := Pine.middle m M s ny mi k h em eh
  have y := sum_le_sum (s:=Y) fun i hi =>
    mul_le_mul_of_nonneg_right (cap m i) (excess_nn mi i (s hi))
  rw [em] at t
  rw [← mul_sum] at y
  have x : (2:ℝ)*I ≤ (k:ℝ)*((r+1-(Z+k+h):ℕ):ℝ) := by exact_mod_cast w
  linarith only [x,t,c,y]
open Sprig Pool
section
variable {p c B L M U : ℝ}
lemma exactWin [Fintype W] (b : Batch G Y F C δ B)
    (all : F∪C=Y) (q : Scatter D F C c)
    (v : (D.scale δ).Valid G Y (fun _ => δ) δ)
    (nw : Nonneg Y w) (eq : D.total=p)
    (lo : ∀ i ∈ F,L ≤ ((Pool.holes G C i).card:ℝ)) :
    Prize G Y w δ p (p^2+2*((F.card:ℝ)-p)*(L-p)) := by
  have n := ready b.pd v
  have ub (i) (hi : i ∈ Y) := Sprig.cap b.pd v hi
  have a := q.rebate n b.cl b.sc b.dis
  have z := scaled_total n nw ub b.pd (le_refl (1:ℝ))
  dsimp only at z
  rw [scaled_one,one_pow] at z
  refine ⟨_,inferInstance,_,v,?_,le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)) z⟩
  · rw [scale_total,eq]
  let u i := 1-D.pay i
  have nu : Nonneg Y u := fun i hi => sub_nonneg.mpr (ub _ hi)
  have t : gone G Y u =
      missing G F F u+missing G F C u+(missing G C F u+missing G C C u) := by
    rw [gone_rows,← all]
    simp only [missing,sum_union b.dis,sum_add_distrib]
  rw [flip G C F] at t
  have k (i) (hi : i ∈ F) : u i*(L-p) ≤ ∑ j ∈ C,u i*u j*(1-G.hit i j) := by
    simp only [mul_assoc,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (nu i (b.sf hi))
    rw [← eq]
    exact sub_le_iff_le_add.mpr ((lo i hi).trans (owed G n (q.back_sum b.dis) i))
  have l : ((F.card:ℝ)-p)*(L-p) ≤ missing G F C u := by
    have y := sum_le_sum k
    rw [← sum_mul,show (∑ i ∈ F,u i)=(F.card:ℝ)-p by
      simp only [u,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,q.front_sum b.dis,eq]] at y
    exact y
  have m : 0 ≤ ∑ i ∈ Y,u i*w i := sum_nonneg fun i hi => mul_nonneg (nu _ hi) (nw _ hi)
  rw [eq] at a
  unfold windfall
  change _ ≤ 1*D.returned G Y+gone G Y u+2*(∑ i ∈ Y,u i*w i)
  linarith only [a,t,l,missing_nn (G:=G) (nu.mono b.sf) (nu.mono b.sf),
    missing_nn (G:=G) (nu.mono b.sc) (nu.mono b.sc),m]
lemma win [Fintype V] (b : Batch G Y F C δ B)
    (ud : δ ≤ 1) (all : F∪C=Y) (nw : Nonneg Y w)
    (nl : 0 ≤ L) (lu : L ≤ U)
    (lo : ∀ i ∈ F,L ≤ ((Pool.holes G C i).card:ℝ))
    (hi : ∀ i ∈ F,((Pool.holes G C i).card:ℝ) ≤ U)
    (sum : M ≤ ∑ i ∈ F,((Pool.holes G C i).card:ℝ))
    (pp : 0 < p) (goal : p ≤ chord B F.card L U M) :
    Prize G Y w δ p (p^2+2*((F.card:ℝ)-p)*(L-p)) := by
  let E := outer G F C 1 B
  have h : E.scale δ = outer G F C δ B := by simp only [E,outer,scale,mul_one_div]
  have ok : (E.scale δ).Valid G Y (fun _ => δ) δ := h.symm ▸ b.valid
  have q : Scatter E F C 1 := ⟨fun _ he => (edges_mem he).1,fun _ he => (edges_mem he).2.1,
    fun _ hj => Sprig.cap b.pd ok (b.sc hj)⟩
  have f := fee b nl lu lo hi sum
  rw [← h,scale_total] at f
  have l := goal.trans (le_of_mul_le_mul_left f b.pd)
  let s := p/E.total
  have t := pp.trans_le l
  have u : s ≤ 1 := (div_le_one t).mpr l
  apply exactWin b all (q.cut (ready b.pd ok) s u) _ nw _ lo
  · rw [exchange]
    exact ok.scale_of ud (div_pos pp t) u
  rw [scale_total]
  exact div_mul_cancel₀ _ t.ne'
end
open Wall
variable {B L A U : ℕ} {o : Gem.State}
def base (Z h l : ℕ) :=
  let p := 0x186a0*Z+0x13e5c
  (p*p+2*(0x186a0*h-p)*(0x186a0*l-p))/0x186a0
def rescue (r Z k h I n : ℕ) (pay : Gate) :=
  let M := need r Z k h
  let L := max (near r Z k h I) (M-(h-1)*n)
  decide (k=0 ∧ Z+1 ≤ h ∧ Z+1 ≤ L) &&
    Gem.cover (r-1) k h L n M (0x186a0*Z+0x13e5c) && pay 0x13e5c (base Z h L)
lemma compute (h₀ : Z+1 ≤ h) (l₀ : Z+1 ≤ L) :
    unit (base Z h L) ≤ unit (0x186a0*Z+0x13e5c)^2+
      2*((h:ℝ)-unit (0x186a0*Z+0x13e5c))*((L:ℝ)-unit (0x186a0*Z+0x13e5c)) := by
  let p := 0x186a0*Z+0x13e5c
  have b : base Z h L*0x186a0 ≤ p*p+2*(0x186a0*h-p)*(0x186a0*L-p) := Nat.div_mul_le_self _ _
  rify [show p ≤ 0x186a0*h by dsimp [p]; omega,show p ≤ 0x186a0*L by dsimp [p]; omega] at b
  unfold p at b
  unfold unit
  push_cast at b ⊢
  linarith only [b]
lemma floor {F : Finset V} {f : V → ℕ} {M : ℕ}
    (s : F.card=h) (c : M ≤ ∑ i ∈ F,f i)
    (u : ∀ i ∈ F,f i ≤ n) (hi : i ∈ F) :
    M-(h-1)*n ≤ f i := by
  have v : (∑ j ∈ F.erase i,f j) ≤ (h-1)*n := by
    rw [← s,← card_erase_of_mem hi,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hj => u _ (mem_erase.mp hj).2
  have e := sum_erase_add _ f hi
  omega
lemma rescue_ok [Fintype V] (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ loadAt D (fromGraph N) Y i)
    (nw : Nonneg Y w) (stop : Stop (fromGraph N) Y w δ Z pay)
    (nz : 0 < Z) (fu : ∀ i ∈ high D Y,loadAt D (fromGraph N) Y i ≤ n)
    (ok : rescue r Z k h I n pay) : False := by
  let L := max (near r Z k h I) (need r Z k h-(h-1)*n)
  change (decide (k=0 ∧ Z+1 ≤ h ∧ Z+1 ≤ L) &&
    Gem.cover (r-1) k h L n (need r Z k h) (0x186a0*Z+0x13e5c) && pay 0x13e5c (base Z h L)) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨rfl,h₀,l₀⟩,c⟩,go⟩ := ok
  obtain ⟨hp,hb,LN,_,good⟩ := cover_ok c
  have lr := field.t
  have size := field.size
  have v : 1 ≤ r := by omega
  have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
  have sub : (low D Y).card ≤ r-1 := by omega
  have all : high D Y ∪ low D Y=Y := by
    simpa only [card_eq_zero.mp field.mid,empty_union,union_empty,union_comm] using (partition D Y).symm
  have b : Batch (fromGraph N) Y (high D Y) (low D Y) δ (r-1:ℕ) := by
    refine ⟨field.m.full,filter_subset ..,filter_subset ..,
      disjoint_left.mpr fun _ hi hj => (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le,
      pd,dr,?_,?_,Nat.cast_le.mpr sub⟩
    · rw [field.high]; exact Nat.cast_pos.mpr hp
    rw [field.high]; exact Nat.cast_le.mpr hb
  have fl (i) (hi : i ∈ high D Y) : L ≤ loadAt D (fromGraph N) Y i :=
    max_le (lower i hi) (floor field.high field.cost fu hi)
  apply stop 0x13e5c _ go
  apply Prize.weaken _ (compute h₀ l₀)
  rw [← field.high]
  refine win b ud all nw (Nat.cast_nonneg L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (fl _ hi))
    (fun i hi => Nat.cast_le.mpr (fu _ hi)) (M:=(need r Z 0 h:ℝ)) ?_ (by unfold unit; positivity) ?_
  · have t := Nat.cast_le (α:=ℝ) |>.mpr field.cost
    rw [Nat.cast_sum] at t
    exact t
  rw [field.high]
  simpa using good
def done (r Z H k h A B I : ℕ) (pay : Gate) (o : State) : Bool :=
  let M := need r Z k h
  let n := r+Z-(k+h+1)
  let t := k+h-Z
  decide (o.S+n*o.j < M ∨ (o.j=Z ∧ t^2+2*o.S < 2*H+t)) ||
    rigid n M (0x186a0*Z+A) o ||
    (decide (B ≠ 0) && Gem.cover (r-1) k h o.L (if o.j=0 then o.c else n) M (0x186a0*Z+B)) ||
    rescue r Z k h I (if o.j=0 then o.c else n) pay
def walk (r Z H k h A B I : ℕ) (pay : Gate) : ℕ → State → Bool
  | 0,o => done r Z H k h A B I pay o
  | d+1,o => done r Z H k h A B I pay o ||
    children o (0x186a0*Z+A) (r+Z-(k+h+1)) (walk r Z H k h A B I pay d)
lemma complete [Fintype V] [Fintype W] (pd : 0 < δ) (ud : δ ≤ 1)
    (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (money : ((mid D Y).card:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ) ≤ ∑ i ∈ Y,(core D).pay i*w i)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ (Pool.holes (fromGraph N) (low D Y) i).card) (nw : Nonneg Y w)
    (stop : Stop (fromGraph N) Y w δ Z pay) (nz : 0 < Z)
    (rateB : B ≠ 0 → pay B (Pine.raised r Z k h B))
    (lt : 0x186a0*D.total < (↑(0x186a0*Z+A:ℕ):ℝ))
    (d : ℕ) (s : Ledger D (fromGraph N) Y o)
    (run : walk r Z H k h A B I pay d o ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (need r Z k h) (0x186a0*Z+B)) || rescue r Z k h I (r+Z-(k+h+1)) pay) : False := by
  have finalCase {L n : ℕ} (ne : B ≠ 0)
      (c : Gem.cover (r-1) k h L n (need r Z k h) (0x186a0*Z+B))
      (fl : ∀ i ∈ high D Y,L ≤ (Pool.holes (fromGraph N) (low D Y) i).card)
      (fu : ∀ i ∈ high D Y,(Pool.holes (fromGraph N) (low D Y) i).card ≤ n) : False := by
    obtain ⟨hp,hb,LN,hk,good⟩ := cover_ok c
    have lr := field.t
    have n := field.size
    have v : 1 ≤ r := by omega
    have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
    have sub : (low D Y).card ≤ r-1 := by omega
    have p : 0 < unit (0x186a0*Z+B) := by unfold unit; positivity
    have cc := field.cost
    apply stop B _ (rateB ne)
    apply Prize.weaken (p:= unit (0x186a0*Z+B)*(unit (0x186a0*Z+B)-k/4)+
      2*((k:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ))) _ (Pine.raised_bound _ _ _ hk)
    rw [← field.mid] at money ⊢
    apply Pine.wideBatch field.m pd ud dr _ _ (Nat.cast_le.mpr sub) nw p money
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
      (endp : done r Z H k h A B I pay o) : False := by
    unfold done at endp
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at endp
    rcases endp with (((small|⟨v,f⟩)|reg)|⟨ne,c⟩)|aid
    · exact small.not_ge (s.budget field.m field.isolated field.size field.cost).1
    · have g := s.few field.m field.few field.ny v
      rw [field.mid,field.high] at g
      exact f.not_ge g
    · exact lt.not_ge (rigid_ok s field.m field.isolated field.size field.cost reg)
    · exact finalCase ne c (s.lower) (s.upper field.m field.isolated field.size)
    exact rescue_ok pd ud rate field lower nw stop nz (s.upper field.m field.isolated field.size) aid
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at run
  have top : ∀ i ∈ high D Y,loadAt D (fromGraph N) Y i ≤ r+Z-(k+h+1) := by
    have a := (start field.m).upper field.m field.isolated field.size
    intro i hi
    refine (a i hi).trans ?_
    by_cases z : (high D Y).card=0 <;> simp [origin,z]
  rcases run with (run|⟨ne,ok⟩)|aid
  case inr => exact rescue_ok pd ud rate field lower nw stop nz top aid
  case inl.inr => exact finalCase ne ok lower top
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
    pay A (strictBonus r Z k h v A) && (decide (B=0) || pay B (Pine.raised r Z k h B)) &&
    (walk r Z H k h A B I pay d (origin h k) ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (need r Z k h) (0x186a0*Z+B)) || rescue r Z k h I (r+Z-(k+h+1)) pay)
def ballot (r Z H U A d I : ℕ) (pay : Gate) (data : List (List (ℕ × ℕ × ℕ × ℕ))) : Bool :=
  decide (A ≤ U ∧ U ≤ 0x30d40) && pay A (Pine.gross r Z U A) &&
    (List.range (4*Z+8)).all fun k =>
      decide (k=1) || (List.range (2*Z+4)).all fun h =>
        decide (k+h < Z+2 ∨ 4*Z+8 ≤ k+2*h ∨ (h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) ∨
          (0 < I ∧ 2*I ≤ k*(r+1-(Z+k+h)))) ||
          plan r Z H U d k h I pay ((data.getD k []).getD h (0,0,0,0))
def Trial (r Z H I : ℕ) (pay : Gate) :=
  ∃ U A d data, ballot r Z H U A d I pay data
lemma trial [Fintype V] [Fintype W] (m : Balanced D (fromGraph N) Y)
    (M : Core N r X a) (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (isolated : ∃ i ∈ Y,D.pay i=0) (f : Few N Y r H) (nz : 0 < Z) (za : Z*a < r)
    (wc : Local N X Y r Z I)
    (stop : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    (ok : Trial r Z H I pay)
    (enough : Z+2 ≤ (mid D Y).card+(high D Y).card) : False := by
  obtain ⟨U,A₀,d,data,ok⟩ := ok
  rw [ballot,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨uu,base_ok⟩,all⟩ := ok
  have lim : D.total < unit (0x186a0*Z+U) := by
    by_contra! l
    exact stop A₀ _ base_ok (Pine.reservoir m M s ny mi pd ud nz uu.1 l)
  let k := (mid D Y).card
  let h := (high D Y).card
  have kh : k+2*h < 4*Z+8 := by
    have v := m.bound_total
    unfold unit at lim
    push_cast at lim
    have n : (U:ℝ) ≤ 0x30d40 := by exact_mod_cast uu.2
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
    fun x => x.2.not_ge (Pine.isolated_cost m M s ny nz za x.1)
  have q₀ := limit m M s mi ny rfl rfl wc
  have g := c.resolve_left (not_or.mpr ⟨enough.not_gt,not_or.mpr ⟨kh.not_ge,not_or.mpr ⟨a₀,q₀⟩⟩⟩)
  have bound (L t : ℕ) (q : pay t (strictBonus r Z k h L t))
      (b : D.total ≤ unit (0x186a0*Z+L)) :
      D.total < unit (0x186a0*Z+t) := by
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
  have l' : 0x186a0*D.total < (↑(0x186a0*Z+A:ℕ):ℝ) := by unfold unit at l; linarith only [l]
  have field : Arena D N Y r Z H k h := ⟨m,isolated,M.pal,f,ny,rfl,rfl,
    (Nat.le_succ _).trans enough⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq] at gb
  exact complete pd ud rate field (Pine.middle m M s ny mi k h rfl rfl)
    (fun i hi => guard m M s ny rfl rfl mi wc i (mem_filter.mp hi).1 (mem_filter.mp hi).2.le)
    ((excess_nn mi).mono s) stop nz (B:=B) (fun z => gb.resolve_left z) l' d (start m) gw
end Willow
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Reed
lemma test34z1 : Willow.Trial 34 1 3 0 (Tundra.gate 34 1) := by
  refine ⟨0x278d0,0x12688,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x119b4,0xec52,0xe65c,0),(0xebc0,0xb9e8,0xb38a,0),(0xc274,0x8cf1,0x8649,0)],
    [],
    [(0,0,0,0),(0x1111a,0x110d8,0x110d8,0),(0x111f6,0xeac2,0xe5bf,0),(0xeab8,0xba47,0xb440,0),(0xc251,0x8e66,0x881b,0)],
    [(0x103a2,0x10340,0x1033f,0),(0x104e9,0x1007a,0xffe8,0),(0x10032,0xd26f,0xccbe,0),(0xd5fc,0xa47e,0x9e80,0),(0xb031,0x7ba3,0x756e,0)],
    [(0xf7fe,0xf779,0xf779,0),(0xf9ad,0xe807,0xe5d4,0xfbf0),(0xea87,0xbb8e,0xb5de,0),(0xc2fe,0x90bb,0x8acb,0)],
    [(0xed4a,0xeca4,0xeca3,0),(0xef61,0xd19c,0xce01,0xf220),(0xd6a5,0xa6c1,0xa11b,0xf43d),(0xb1af,0x7ee3,0x7909,0)],
    [(0xe382,0xe2ba,0xe2ba,0),(0xe600,0xbd22,0xb850,0xe935),(0xc47b,0x93ed,0x8e57,0xebba)],
    [(0xdaa0,0xd13e,0xd022,0),(0xd821,0xa9e5,0xa495,0),(0xb3f9,0x82fb,0x7d7b,0)],
    [(0xd2a2,0xbdd6,0xbb72,0),(0xc6c7,0x97fb,0x92bd,0)],
    [(0xcb81,0xac3e,0xa8bd,0),(0xb710,0x87eb,0x82c3,0)],
    [(0xc53b,0x9c63,0x97ee,0)],
    [(0xbaf5,0x8db2,0x88e0,0)]],?_⟩
  decide +kernel
lemma test34z2 : Willow.Trial 34 2 4 0 (Tundra.gate 34 2) := by
  refine ⟨0x278d0,0x11f80,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11575,0xebef,0xe6fa,0),(0xec60,0xbf41,0xba00,0),(0xc7bb,0x97a6,0x922d,0),(0xa741,0x74bd,0x6f1e,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x10c31,0x10be5,0x10be5,0),(0x10d0e,0xe923,0xe4fa,0),(0xea1f,0xbe45,0xb950,0),(0xc669,0x97c5,0x929e,0),(0xa6d0,0x75e3,0x7098,0)],
    [(0,0,0,0),(0xff58,0xfee4,0xfee4,0x1024d),(0x1009f,0xfc09,0xfb81,0),(0xfc8d,0xd2ec,0xce3c,0),(0xd729,0xaa8d,0xa5a4,0),(0xb5fb,0x86ec,0x81da,0),(0x98c3,0x67b6,0x6287,0)],
    [(0,0,0,0),(0xf451,0xf3b5,0xf3b5,0xf82c),(0xf602,0xe59b,0xe3c3,0xf9e1),(0xe8b7,0xbe35,0xb98b,0),(0xc5ea,0x98c8,0x93f0,0),(0xa72b,0x77e4,0x72eb,0)],
    [(0,0,0,0),(0xea3b,0xe976,0xe976,0xeef4),(0xec54,0xd125,0xce2c,0xf113),(0xd6a2,0xab7c,0xa6e0,0xf333),(0xb652,0x88df,0x841d,0),(0x99ed,0x6a99,0x65bd,0)],
    [(0,0,0,0),(0xe110,0xe023,0xe022,0xe6a1),(0xe390,0xbe91,0xbaa1,0xe929),(0xc63c,0x9aab,0x9621,0xebb2),(0xa853,0x7abd,0x7614,0)],
    [(0,0,0,0),(0xd8cc,0xcff1,0xcf01,0xdf2e),(0xd6ee,0xad4d,0xa8fd,0xe21f),(0xb777,0x8bac,0x8738,0),(0x9be1,0x6e50,0x69c4,0)],
    [(0,0,0,0),(0xd169,0xbe6d,0xbc77,0xd899),(0xc75f,0x9d6b,0x992d,0xdbf2),(0xaa47,0x7e6c,0x7a12,0)],
    [(0,0,0,0),(0xcae5,0xaead,0xabd6,0xd2e0),(0xb96b,0x8f52,0x8b2a,0xd6a0),(0x9e9e,0x72db,0x6e9d,0)],
    [(0,0,0,0),(0xc53b,0xa0a0,0x9d09,0xce00),(0xad06,0x82f1,0x7ee3,0)],
    [(0,0,0,0),(0xbc2d,0x93cf,0x8ff2,0),(0xa227,0x7838,0x7445,0)],
    [(0xb795,0xa38a,0xa1a1,0),(0xb093,0x884a,0x8486,0)],
    [(0xb408,0x980f,0x9575,0),(0xa67a,0x7e67,0x7abe,0)],
    [(0xb14b,0x8e23,0x8af3,0)],
    [(0xab9a,0x8568,0x8206,0)]],?_⟩
  decide +kernel
lemma test34z3 : Willow.Trial 34 3 7 0 (Tundra.gate 34 3) := by
  refine ⟨0x278d0,0x11d8c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x114c9,0xef91,0xeb92,0),(0xf08c,0xc87c,0xc445,0),(0xd08e,0xa624,0xa1c5,0),(0xb48f,0x883a,0x83bd,0),(0x9c5a,0x6e76,0x69e4,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10ace,0x10a7b,0x10a7b,0),(0x10bac,0xeb81,0xe82b,0),(0xed05,0xc61d,0xc229,0),(0xcdfd,0xa4e6,0xa0cd,0),(0xb2e7,0x8808,0x83d4,0),(0x9b90,0x6f3e,0x6af7,0)],
    [(0,0,0,0),(0,0,0,0),(0xfe8a,0xfe0c,0xfe0c,0),(0xffd3,0xfb92,0xfb22,0),(0xfc66,0xd753,0xd395,0),(0xdbcc,0xb465,0xb07f,0),(0xbf39,0x95eb,0x91e7,0),(0xa678,0x7b9d,0x7783,0),(0x9158,0x653d,0x6115,0)],
    [(0,0,0,0),(0xf266,0xf1bb,0xf1bb,0xf7ee),(0xf419,0xf36f,0xf36f,0xf9a5),(0xf5cd,0xe718,0xe59f,0xfb5e),(0xea5b,0xc4b0,0xc0fd,0),(0xcc43,0xa490,0xa0bc,0),(0xb211,0x88b5,0x84c9,0),(0x9b92,0x70de,0x6ce0,0)],
    [(0,0,0,0),(0xe87d,0xe7a6,0xe7a5,0xef4a),(0xea99,0xe9c3,0xe9c2,0xf16d),(0xecb6,0xd489,0xd22d,0xf390),(0xda08,0xb3fb,0xb057,0),(0xbe5c,0x9689,0x92ca,0),(0xa676,0x7d32,0x7960,0),(0x9228,0x67bc,0x63dc,0)],
    [(0,0,0,0),(0xdf80,0xde7c,0xde7c,0xe78b),(0xe204,0xe101,0xe100,0xea18),(0xe489,0xc3ce,0xc0b4,0xeca6),(0xcb5e,0xa51d,0xa18c,0),(0xb20a,0x8a3e,0x8697,0),(0x9c5f,0x7354,0x6f9d,0)],
    [(0,0,0,0),(0xd76b,0xd63a,0xd639,0xe0ae),(0xda55,0xd26e,0xd1af,0xe3a4),(0xd91b,0xb476,0xb114,0xe69c),(0xbe50,0x9805,0x948a,0),(0xa741,0x7f9f,0x7c12,0),(0x93c2,0x6b0d,0x6773,0)],
    [(0,0,0,0),(0xd039,0xcedb,0xced9,0xdaaf),(0xd389,0xc2c3,0xc139,0xde0e),(0xcb4d,0xa68b,0xa33c,0xe170),(0xb2d2,0x8ca0,0x893d,0),(0x9df8,0x769e,0x732d,0)],
    [(0,0,0,0),(0xc9e7,0xc85a,0xc858,0xd58c),(0xcd9b,0xb4d0,0xb29a,0xd954),(0xbf15,0x9a5c,0x9723,0xdd1f),(0xa8d9,0x82e2,0x7f98,0),(0x9625,0x6f2f,0x6bda,0)],
    [(0,0,0,0),(0xc46f,0xc2b5,0xc2a6,0xd142),(0xc888,0xa888,0xa5c0,0xd573),(0xb469,0x8fdb,0x8cb9,0),(0xa05c,0x7abb,0x778c,0)],
    [(0,0,0,0),(0xbfd0,0xb5d8,0xb4fb,0xcdd1),(0xc0aa,0x9d8d,0x9a94,0xd26b),(0xab3d,0x86f9,0x83f0,0),(0x9952,0x7422,0x710f,0)],
    [(0,0,0,0),(0xbc07,0xaa84,0xa90c,0xcb37),(0xb6cd,0x93eb,0x9109,0),(0xa38b,0x7faa,0x7cbc,0)],
    [(0,0,0,0),(0xb910,0xa0c6,0x9ec9,0xc972),(0xae6e,0x8be3,0x8919,0),(0x9d4a,0x79e5,0x7711,0)],
    [(0,0,0,0),(0xb6ec,0x9892,0x9626,0),(0xa786,0x856b,0x82ba,0)],
    [(0xaf8f,0xa4ad,0xa3d1,0),(0xb26d,0x91a1,0x8f13,0),(0xa20c,0x8078,0x7de1,0)],
    [(0xaea5,0x9d5d,0x9c09,0),(0xac4d,0x8bfc,0x8987,0)],
    [(0xae88,0x978a,0x95d0,0),(0xa79b,0x87da,0x857e,0)],
    [(0xaf37,0x932d,0x911f,0)],
    [(0xadf8,0x900e,0x8dea,0)]],?_⟩
  decide +kernel
lemma test34z4 : Willow.Trial 34 4 15 0 (Tundra.gate 34 4) := by
  refine ⟨0x278d0,0x11f1c,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x117c2,0xf733,0xf418,0),(0xf85e,0xd59d,0xd25b,0),(0xdd0d,0xb87e,0xb51f,0),(0xc59b,0x9f94,0x9c1f,0),(0xb1d7,0x8aa4,0x871f,0),(0xa19b,0x797a,0x75ea,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10d04,0x10cad,0x10cad,0),(0x10de4,0xf1d4,0xef42,0x111ab),(0xf383,0xd1d3,0xceca,0),(0xd92f,0xb5d7,0xb2b4,0),(0xc2ac,0x9dfc,0x9ac5,0),(0xafcc,0x8a09,0x86c5,0),(0xa06b,0x79d2,0x7683,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1014e,0x100c9,0x100c9,0),(0x1029a,0xff08,0xfeb5,0),(0xffd2,0xdf9f,0xdcc1,0),(0xe402,0xc20d,0xbf13,0),(0xcc15,0xa8b2,0xa5a3,0),(0xb7dc,0x9352,0x9033,0),(0xa72e,0x81bc,0x7e91,0),(0x99eb,0x73c6,0x7094,0)],
    [(0,0,0,0),(0,0,0,0),(0xf5b6,0xf503,0xf502,0xfd02),(0xf76d,0xf6ba,0xf6ba,0xfebf),(0xf925,0xec76,0xeb57,0),(0xef8b,0xcf01,0xcc30,0),(0xd62d,0xb41e,0xb135,0),(0xc094,0x9d49,0x9a4f,0),(0xae94,0x8a4e,0x8748,0),(0xa00a,0x7b02,0x77f3,0)],
    [(0,0,0,0),(0xea3c,0xe959,0xe958,0xf335),(0xec5c,0xeb7a,0xeb79,0xf55d),(0xee7d,0xed9b,0xed9b,0xf786),(0xf09e,0xdbc1,0xd9f8,0),(0xe0f6,0xc041,0xbd80,0),(0xc9f6,0xa7f1,0xa51d,0),(0xb69e,0x938c,0x90aa,0),(0xa6ca,0x82e5,0x7ff9,0),(0x9a5a,0x75d4,0x72e1,0)],
    [(0,0,0,0),(0xe166,0xe054,0xe053,0xec09),(0xe3ef,0xe2dd,0xe2dc,0xee9c),(0xe678,0xe567,0xe566,0xf131),(0xe903,0xccd8,0xca80,0xf3c6),(0xd405,0xb34d,0xb09e,0),(0xbf50,0x9d78,0x9ab9,0),(0xae2c,0x8b6f,0x88a6,0),(0xa077,0x7d0a,0x7a39,0)],
    [(0,0,0,0),(0xd97a,0xd837,0xd836,0xe5c0),(0xdc6a,0xdb28,0xdb27,0xe8bd),(0xdf5a,0xd8ac,0xd820,0xebbd),(0xdec5,0xbf60,0xbcd6,0xeebe),(0xc8ac,0xa813,0xa578,0),(0xb633,0x94a4,0x91fd,0),(0xa735,0x84e6,0x8236,0),(0x9b94,0x78b6,0x75ff,0)],
    [(0,0,0,0),(0xd273,0xd0ff,0xd0fe,0xe055),(0xd5c8,0xd456,0xd454,0xe3bd),(0xd920,0xcad1,0xc9ac,0xe728),(0xd2b5,0xb362,0xb0ea,0),(0xbee0,0x9e85,0x9c00,0),(0xae94,0x8d69,0x8ada,0),(0xa1b1,0x7fe7,0x7d51,0)],
    [(0,0,0,0),(0xcc4b,0xcaa7,0xcaa5,0xdbc8),(0xd006,0xce64,0xce62,0xdf9b),(0xd3c4,0xbea7,0xbd02,0xe370),(0xc837,0xa915,0xa6b2,0),(0xb698,0x9696,0x9427,0),(0xa86d,0x87bd,0x8547,0),(0x9d9b,0x7c6a,0x79ee,0)],
    [(0,0,0,0),(0xc701,0xc52c,0xc52a,0xd816),(0xcb21,0xc94e,0xc94c,0xdc53),(0xcf44,0xb41f,0xb211,0xe094),(0xbf42,0xa06e,0x9e20,0),(0xafcb,0x903a,0x8de3,0),(0xa3b7,0x8397,0x813a,0)],
    [(0,0,0,0),(0xc290,0xc08b,0xc088,0xd53e),(0xc715,0xbeaf,0xbe0f,0xd9e6),(0xc896,0xaaf5,0xa8c7,0),(0xb7cd,0x9960,0x9728,0),(0xaa73,0x8b68,0x892a,0),(0xa06d,0x80f0,0x7ead,0)],
    [(0,0,0,0),(0xbef6,0xbcc1,0xbcbd,0xd33f),(0xc3e0,0xb51c,0xb40a,0xd852),(0xc075,0xa330,0xa117,0),(0xb1d0,0x93e0,0x91bf,0),(0xa689,0x8819,0x85f3,0)],
    [(0,0,0,0),(0xbc31,0xb9cc,0xb9c7,0xd218),(0xc180,0xad1a,0xaba9,0),(0xb9d1,0x9d00,0x9afc,0),(0xad45,0x8fe7,0x8ddd,0),(0xa40a,0x8647,0x8439,0)],
    [(0,0,0,0),(0xba3e,0xb719,0xb6e1,0xd1c9),(0xbff2,0xa69e,0xa4e1,0),(0xb4a3,0x985a,0x966d,0),(0xaa28,0x8d6d,0x8b7b,0)],
    [(0,0,0,0),(0xb91d,0xb000,0xaf62,0),(0xbca5,0xa175,0x9fa3,0),(0xb0e6,0x9537,0x9360,0),(0xa875,0x8c6e,0x8a93,0)],
    [(0,0,0,0),(0xb8cc,0xaa68,0xa976,0),(0xb845,0x9da7,0x9beb,0),(0xae95,0x9392,0x91d2,0)],
    [(0,0,0,0),(0xb94a,0xa64c,0xa515,0),(0xb555,0x9b59,0x99b3,0),(0xadae,0x9365,0x91bc,0)],
    [(0xb352,0xaf24,0xaee1,0),(0xba98,0xa3a4,0xa237,0),(0xb3d0,0x9a87,0x98f7,0)],
    [(0xb506,0xabe5,0xab57,0),(0xba93,0xa24d,0xa0d4,0),(0xb3b5,0x9b2d,0x99b2,0)],
    [(0xb789,0xaa1a,0xa94d,0),(0xb9db,0xa24e,0xa0ea,0)],
    [(0xbadb,0xa9bd,0xa8c0,0),(0xba8e,0xa3c6,0xa277,0)],
    [(0xbefe,0xaacd,0xa9ac,0)],
    [(0xc23a,0xad32,0xac0c,0)]],?_⟩
  decide +kernel
lemma test33z1 : Willow.Trial 33 1 3 0 (Tundra.gate 33 1) := by
  refine ⟨0x278d0,0x12818,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11b32,0xec9d,0xe64d,0),(0xebfc,0xb8ae,0xb1ed,0),(0xc1ba,0x8a90,0x837f,0)],
    [],
    [(0,0,0,0),(0x1123c,0x111f6,0x111f6,0),(0x11327,0xeaef,0xe5a3,0),(0xeae2,0xb912,0xb2b1,0),(0xc195,0x8c1e,0x8574,0)],
    [(0x10453,0x103e9,0x103e9,0),(0x105af,0x10134,0x1009c,0),(0x100e3,0xd1e8,0xcbe5,0),(0xd5ab,0xa2c3,0x9c6b,0),(0xaf23,0x7908,0x7275,0)],
    [(0xf85b,0xf7ce,0xf7cd,0),(0xfa27,0xe80a,0xe5b8,0xfc91),(0xeaae,0xba6f,0xb46d,0),(0xc24d,0x8e9b,0x8855,0)],
    [(0xed64,0xecb3,0xecb3,0),(0xef9f,0xd10c,0xcd3d,0xf28d),(0xd65f,0xa52d,0x9f36,0xf4ce),(0xb0b9,0x7c7f,0x7651,0)],
    [(0xe369,0xe294,0xe294,0),(0xe611,0xbc1f,0xb70b,0xe97d),(0xc3e3,0x9205,0x8c21,0xec2d)],
    [(0xda63,0xd0b1,0xcf84,0),(0xd7f3,0xa887,0xa2ef,0),(0xb329,0x80de,0x7b13,0)],
    [(0xd24e,0xbcea,0xba63,0),(0xc656,0x9659,0x90d5,0)],
    [(0xcb25,0xab10,0xa760,0),(0xb674,0x8623,0x80b8,0)],
    [(0xc4e5,0x9b0f,0x9661,0)],
    [(0xba9a,0x8c4d,0x8740,0)]],?_⟩
  decide +kernel
lemma test33z2 : Willow.Trial 33 2 4 0 (Tundra.gate 33 2) := by
  refine ⟨0x278d0,0x12174,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11705,0xec8b,0xe754,0),(0xecfc,0xbeb9,0xb930,0),(0xc7aa,0x964f,0x908a,0),(0xa6c4,0x72e3,0x6cf5,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x10d58,0x10d07,0x10d07,0),(0x10e44,0xe98c,0xe52e,0),(0xea94,0xbdaa,0xb874,0),(0xc641,0x9670,0x9104,0),(0xa64b,0x741d,0x6e8b,0)],
    [(0,0,0,0),(0x10016,0xff9a,0xff9a,0x1033f),(0x10173,0xfcd3,0xfc46,0),(0xfd58,0xd2c3,0xcdd8,0),(0xd73d,0xa98e,0xa465,0),(0xb59a,0x8561,0x800d,0),(0x982b,0x65e3,0x6071,0)],
    [(0,0,0,0),(0xf4c5,0xf41f,0xf41f,0xf8e4),(0xf694,0xe5cf,0xe3df,0xfab6),(0xe914,0xbd97,0xb8b4,0),(0xc5b9,0x9784,0x926f,0),(0xa6ac,0x7640,0x7109,0)],
    [(0,0,0,0),(0xea76,0xe9a4,0xe9a3,0xef81),(0xecb3,0xd0e4,0xcdc7,0xf1c4),(0xd6ad,0xaa8c,0xa5b7,0),(0xb5f7,0x8775,0x8279,0),(0x9968,0x68f8,0x63e0,0)],
    [(0,0,0,0),(0xe120,0xe024,0xe023,0xe711),(0xe3cc,0xbdfc,0xb9dd,0xe9c5),(0xc611,0x9987,0x94c7,0),(0xa7e8,0x794a,0x746a,0)],
    [(0,0,0,0),(0xd8c1,0xcfa7,0xceaa,0xdf91),(0xd6ff,0xac7c,0xa7fa,0xe2b4),(0xb730,0x8a72,0x85cb,0),(0x9b7d,0x6cf0,0x682f,0)],
    [(0,0,0,0),(0xd152,0xbde2,0xbbd4,0xd8fd),(0xc747,0x9c76,0x980a,0xdc90),(0xa9fd,0x7d39,0x78ae,0)],
    [(0,0,0,0),(0xcacf,0xadfd,0xab06,0xd353),(0xb945,0x8e57,0x8a03,0xd755),(0x9e69,0x71c8,0x6d5c,0)],
    [(0,0,0,0),(0xc535,0x9fe6,0x9c29,0xce90),(0xaceb,0x820b,0x7dd3,0)],
    [(0,0,0,0),(0xbc36,0x9321,0x8f1e,0),(0xa22d,0x7781,0x7367,0)],
    [(0xb786,0xa30f,0xa112,0),(0xb0b3,0x87bf,0x83d8,0)],
    [(0xb42a,0x97b3,0x9501,0),(0xa6ca,0x7e19,0x7a4f,0)],
    [(0xb1ac,0x8dff,0x8ab4,0)],
    [(0xac40,0x8591,0x8214,0)]],?_⟩
  decide +kernel
lemma test33z3 : Willow.Trial 33 3 7 0 (Tundra.gate 33 3) := by
  refine ⟨0x278d0,0x11f80,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x116ab,0xf0c9,0xec9d,0),(0xf1c9,0xc8ef,0xc488,0),(0xd168,0xa620,0xa18e,0),(0xb546,0x8804,0x8353,0),(0x9d27,0x6e4f,0x6988,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10c39,0x10be1,0x10be1,0),(0x10d26,0xec6f,0xe8f6,0),(0xee03,0xc664,0xc245,0),(0xceab,0xa4cb,0xa085,0),(0xb381,0x87cd,0x836c,0),(0x9c4e,0x6f23,0x6aae,0)],
    [(0,0,0,0),(0,0,0,0),(0xff94,0xff0e,0xff0d,0),(0x100f4,0xfcb3,0xfc40,0),(0xfd88,0xd7d1,0xd3ed,0),(0xdc85,0xb467,0xb059,0),(0xbfc9,0x95b7,0x9189,0),(0xa719,0x7b72,0x772e,0),(0x9240,0x6558,0x6104,0)],
    [(0,0,0,0),(0xf311,0xf25c,0xf25b,0xf8fb),(0xf4e2,0xf42d,0xf42d,0xfad1),(0xf6b4,0xe7c3,0xe63b,0),(0xeb2b,0xc4db,0xc104,0),(0xccd3,0xa46d,0xa072,0),(0xb29c,0x8885,0x8471,0),(0x9c50,0x70de,0x6cb8,0)],
    [(0,0,0,0),(0xe8f0,0xe80b,0xe80b,0xf035),(0xeb31,0xea4c,0xea4c,0xf27d),(0xed73,0xd4dd,0xd26b,0xf4c6),(0xdaa2,0xb3f4,0xb02e,0),(0xbedd,0x965e,0x927b,0),(0xa716,0x7d22,0x792b,0),(0x931d,0x6800,0x63fb,0)],
    [(0,0,0,0),(0xdfcc,0xdeb6,0xdeb5,0xe864),(0xe27b,0xe166,0xe165,0xeb1d),(0xe52b,0xc3ec,0xc0b5,0xedd8),(0xcbde,0xa502,0xa151,0),(0xb295,0x8a28,0x865f,0),(0x9d2c,0x737e,0x6fa5,0)],
    [(0,0,0,0),(0xd79e,0xd658,0xd657,0xe182),(0xdaba,0xd2ab,0xd1e5,0xe4ac),(0xd9a5,0xb476,0xb0f7,0xe7d8),(0xbed0,0x97f3,0x945a,0),(0xa7ef,0x7fb8,0x7c0c,0),(0x94d2,0x6b8a,0x67d1,0)],
    [(0,0,0,0),(0xd062,0xceeb,0xceea,0xdb8e),(0xd3ea,0xc2db,0xc143,0xdf28),(0xcbcc,0xa688,0xa31e,0xe2c5),(0xb36a,0x8cb3,0x8934,0),(0x9edf,0x7700,0x7372,0)],
    [(0,0,0,0),(0xca13,0xc86c,0xc86a,0xd683),(0xce07,0xb4e0,0xb298,0xda8e),(0xbfa2,0x9a72,0x9720,0),(0xa9a1,0x8332,0x7fcf,0),(0x975e,0x6ff2,0x6c84,0)],
    [(0,0,0,0),(0xc4ae,0xc2d7,0xc2ca,0xd262),(0xc90d,0xa8aa,0xa5ce,0xd6dc),(0xb51c,0x9024,0x8cec,0),(0xa16c,0x7b63,0x781d,0)],
    [(0,0,0,0),(0xc02f,0xb607,0xb524,0xcf26),(0xc152,0x9dd9,0x9acc,0xd412),(0xac2e,0x878f,0x8472,0),(0x9ac1,0x753a,0x7212,0)],
    [(0,0,0,0),(0xbc94,0xaad6,0xa953,0xccd0),(0xb7a9,0x9479,0x9186,0),(0xa4d1,0x80a6,0x7da6,0)],
    [(0,0,0,0),(0xb9d9,0xa153,0x9f4a,0),(0xaf96,0x8ccd,0x89f4,0),(0x9efd,0x7b5f,0x787c,0)],
    [(0,0,0,0),(0xb7fe,0x9973,0x96fb,0),(0xa910,0x86c8,0x840b,0)],
    [(0xb091,0xa58b,0xa4aa,0),(0xb3d8,0x92ec,0x9054,0),(0xa411,0x8261,0x7fc0,0)],
    [(0xb004,0x9e9e,0x9d43,0),(0xae29,0x8dc9,0x8b4c,0)],
    [(0xb052,0x9944,0x9785,0),(0xaa00,0x8a42,0x87e0,0)],
    [(0xb17a,0x9578,0x9366,0)],
    [(0xb0cb,0x9301,0x90db,0)]],?_⟩
  decide +kernel
lemma test33z4 : Willow.Trial 33 4 16 0 (Tundra.gate 33 4) := by
  refine ⟨0x278d0,0x121d8,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11a3b,0xf953,0xf61f,0),(0xfa82,0xd756,0xd3f9,0),(0xdf1e,0xba19,0xb69e,0),(0xc7d4,0xa153,0x9dc1,0),(0xb473,0x8cc5,0x8922,0),(0xa4d0,0x7c39,0x788a,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10ef6,0x10e99,0x10e99,0),(0x10fe5,0xf392,0xf0ed,0x113f1),(0xf54f,0xd344,0xd025,0),(0xdafa,0xb73f,0xb404,0),(0xc4b0,0x9f9a,0x9c4c,0),(0xb243,0x8c1b,0x88be,0),(0xa38a,0x7c91,0x792a,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x102e6,0x10259,0x10258,0),(0x10449,0x100c9,0x10076,0),(0x1018d,0xe10c,0xde1b,0),(0xe5a5,0xc35a,0xc04b,0),(0xcddd,0xaa1f,0xa6fa,0),(0xba01,0x951d,0x91e8,0),(0xa9e8,0x8420,0x80e0,0),(0x9d6f,0x76fc,0x73b4,0)],
    [(0,0,0,0),(0,0,0,0),(0xf6f6,0xf637,0xf637,0xfec7),(0xf8cc,0xf80d,0xf80d,0),(0xfaa2,0xedde,0xecba,0),(0xf111,0xd03d,0xcd5a,0),(0xd7c2,0xb564,0xb268,0),(0xc272,0x9ed8,0x9bcb,0),(0xb0f3,0x8c61,0x8948,0),(0xa321,0x7dd3,0x7ab0,0)],
    [(0,0,0,0),(0xeb27,0xea35,0xea35,0xf4c2),(0xed6c,0xec7b,0xec7b,0xf710),(0xefb3,0xeec2,0xeec2,0xf95f),(0xf1fa,0xdcf2,0xdb1e,0),(0xe262,0xc16b,0xbe99,0),(0xcb97,0xa94e,0xa669,0),(0xb8ad,0x9558,0x9265,0),(0xa97c,0x855a,0x825d,0),(0x9de4,0x792a,0x7626,0)],
    [(0,0,0,0),(0xe22b,0xe106,0xe105,0xed8c),(0xe4df,0xe3bc,0xe3bb,0xf04d),(0xe795,0xe672,0xe671,0xf30f),(0xea4d,0xcdef,0xcb8a,0),(0xd573,0xb482,0xb1c5,0),(0xc117,0x9f07,0x9c3a,0),(0xb083,0x8d93,0x8abb,0),(0xa394,0x7ffb,0x7d1b,0)],
    [(0,0,0,0),(0xda28,0xd8cf,0xd8ce,0xe748),(0xdd4a,0xdbf3,0xdbf1,0xea7b),(0xe06e,0xd9b4,0xd924,0xedb0),(0xe00a,0xc078,0xbde2,0),(0xca36,0xa970,0xa6c9,0),(0xb839,0x9680,0x93cc,0),(0xa9ed,0x877b,0x84be,0),(0x9f34,0x7c3b,0x7979,0)],
    [(0,0,0,0),(0xd318,0xd18c,0xd18a,0xe1f2),(0xd6a7,0xd51c,0xd51b,0xe597),(0xda39,0xcbd1,0xcaa7,0xe93e),(0xd40b,0xb496,0xb214,0),(0xc09f,0xa024,0x9d95,0),(0xb0f1,0x8fac,0x8d13,0),(0xa4e2,0x8306,0x8066,0)],
    [(0,0,0,0),(0xccf7,0xcb37,0xcb35,0xdd88),(0xd0f2,0xcf35,0xcf32,0xe19f),(0xd4f1,0xbfbb,0xbe10,0xe5b9),(0xc9b8,0xaa81,0xa816,0),(0xb8a4,0x9891,0x961b,0),(0xab39,0x8a81,0x8802,0),(0xa15d,0x802d,0x7daa,0)],
    [(0,0,0,0),(0xc7c1,0xc5ce,0xc5cb,0xda09),(0xcc29,0xca38,0xca35,0xde92),(0xd094,0xb561,0xb34e,0xe31f),(0xc107,0xa22c,0x9fd8,0),(0xb23c,0x92ac,0x904f,0),(0xa70b,0x86f4,0x8491,0)],
    [(0,0,0,0),(0xc373,0xc14c,0xc149,0xd772),(0xc847,0xbfd1,0xbf2f,0xdc6d),(0xca1d,0xac7f,0xaa4d,0),(0xb9ed,0x9b89,0x994d,0),(0xad62,0x8e69,0x8c26,0),(0xa460,0x8500,0x82b8,0)],
    [(0,0,0,0),(0xc00b,0xbdb0,0xbdac,0xd5c3),(0xc54a,0xb67d,0xb569,0xdb32),(0xc24e,0xa51c,0xa301,0),(0xb464,0x968f,0x946c,0),(0xaa0e,0x8bc2,0x899a,0)],
    [(0,0,0,0),(0xbd84,0xbaf7,0xbaf2,0xd4fb),(0xc330,0xaed2,0xad60,0),(0xbc14,0x9f66,0x9d62,0),(0xb065,0x9333,0x9129,0),(0xa83d,0x8ab1,0x88a3,0)],
    [(0,0,0,0),(0xbbdf,0xb8a9,0xb870,0xd51b),(0xc1f7,0xa8c6,0xa70a,0),(0xb768,0x9b54,0x9968,0),(0xadec,0x9170,0x8f80,0)],
    [(0,0,0,0),(0xbb18,0xb1f7,0xb158,0),(0xbf19,0xa426,0xa258,0),(0xb445,0x98de,0x970a,0),(0xacf5,0x9141,0x8f6a,0)],
    [(0,0,0,0),(0xbb30,0xacde,0xabed,0),(0xbb49,0xa0fa,0x9f43,0),(0xb2a6,0x97fe,0x9642,0)],
    [(0,0,0,0),(0xbc26,0xa959,0xa826,0),(0xb901,0x9f68,0x9dc8,0),(0xb28a,0x98b0,0x970d,0)],
    [(0xb632,0xb1f8,0xb1b4,0),(0xbdf9,0xa761,0xa5fa,0),(0xb83d,0x9f6a,0x9de1,0)],
    [(0xb872,0xaf5f,0xaed2,0),(0xbe9b,0xa6d2,0xa562,0),(0xb8fc,0xa0fd,0x9f8c,0)],
    [(0xbb8f,0xae51,0xad89,0),(0xbeb3,0xa7b6,0xa65c,0)],
    [(0xbf8b,0xaecb,0xadd5,0),(0xc04f,0xaa2b,0xa8e7,0)],
    [(0xc465,0xb0ca,0xafb3,0)],
    [(0xc884,0xb439,0xb320,0)]],?_⟩
  decide +kernel
lemma test32z1 : Willow.Trial 32 1 3 0 (Tundra.gate 32 1) := by
  refine ⟨0x278d0,0x12a70,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11ccc,0xecf4,0xe642,0),(0xec41,0xb768,0xb03b,0),(0xc0ff,0x8815,0x8091,0)],
    [],
    [(0,0,0,0),(0x11372,0x11328,0x11327,0),(0x1146d,0xeb26,0xe58a,0),(0xeb15,0xb7d1,0xb10e,0),(0xc0d8,0x89bf,0x82ac,0)],
    [(0x1050f,0x1049e,0x1049e,0),(0x10683,0x101fd,0x1015f,0),(0x101a3,0xd15f,0xcb02,0),(0xd55c,0xa0f7,0x9a3e,0),(0xae12,0x7654,0x6f5c,0)],
    [(0xf8bf,0xf829,0xf828,0),(0xfaab,0xe812,0xe59d,0xfd41),(0xeadd,0xb947,0xb2eb,0),(0xc19d,0x8c69,0x85c5,0)],
    [(0xed83,0xecc6,0xecc6,0),(0xefe5,0xd07a,0xcc73,0xf307),(0xd61d,0xa38c,0x9d3e,0xf570),(0xafc4,0x7a0a,0x7381,0)],
    [(0xe352,0xe270,0xe26f,0),(0xe629,0xbb17,0xb5b9,0xe9d2),(0xc34e,0x9010,0x89d7,0xecb1)],
    [(0xda28,0xd023,0xcee3,0),(0xd7cd,0xa721,0xa13b,0),(0xb25f,0x7eb6,0x789a,0)],
    [(0xd1fe,0xbbfb,0xb94f,0),(0xc5eb,0x94b1,0x8ee1,0)],
    [(0xcad1,0xa9e0,0xa5fd,0),(0xb5e2,0x8458,0x7ea5,0)],
    [(0xc49b,0x99bd,0x94d2,0)],
    [(0xba50,0x8aef,0x85a3,0)]],?_⟩
  decide +kernel
lemma test32z2 : Willow.Trial 32 2 4 0 (Tundra.gate 32 2) := by
  refine ⟨0x278d0,0x12368,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x118b7,0xed3e,0xe7c0,0),(0xedaf,0xbe3b,0xb864,0),(0xc7ad,0x94fd,0x8ee5,0),(0xa65e,0x7110,0x6acd,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x10e98,0x10e41,0x10e41,0),(0x10f94,0xea07,0xe570,0),(0xeb1c,0xbd17,0xb79b,0),(0xc62c,0x9520,0x8f6a,0),(0xa5dc,0x7260,0x6c82,0)],
    [(0,0,0,0),(0x100e5,0x10061,0x10061,0x10448),(0x1025b,0xfdb1,0xfd1f,0),(0xfe37,0xd2a6,0xcd7b,0),(0xd762,0xa894,0xa327,0),(0xb54e,0x83de,0x7e43,0),(0x97ae,0x6421,0x5e66,0)],
    [(0,0,0,0),(0xf547,0xf495,0xf495,0xf9b0),(0xf735,0xe60f,0xe408,0xfba3),(0xe981,0xbd02,0xb7e0,0),(0xc59a,0x9647,0x90f1,0),(0xa645,0x74aa,0x6f2e,0)],
    [(0,0,0,0),(0xeabb,0xe9dc,0xe9db,0xf021),(0xed20,0xd0ad,0xcd68,0xf28d),(0xd6c8,0xa9a3,0xa492,0),(0xb5b1,0x8617,0x80dc,0),(0x9901,0x676d,0x6215,0)],
    [(0,0,0,0),(0xe13c,0xe02d,0xe02c,0xe796),(0xe416,0xbd70,0xb91f,0xea7a),(0xc5f8,0x986e,0x9374,0),(0xa796,0x77e9,0x72ce,0)],
    [(0,0,0,0),(0xd8c2,0xcf67,0xce5c,0xe00b),(0xd71f,0xabb6,0xa6ff,0xe367),(0xb6ff,0x8949,0x846b,0),(0x9b3a,0x6baa,0x66b2,0)],
    [(0,0,0,0),(0xd149,0xbd62,0xbb3a,0xd97d),(0xc743,0x9b91,0x96f2,0xdd4f),(0xa9cf,0x7c1e,0x7760,0)],
    [(0,0,0,0),(0xcacc,0xad5c,0xaa43,0xd3e7),(0xb939,0x8d73,0x88f0,0xd830),(0x9e5a,0x70d9,0x6c3d,0)],
    [(0,0,0,0),(0xc546,0x9f41,0x9b5d,0xcf49),(0xacf1,0x8145,0x7ce1,0)],
    [(0,0,0,0),(0xbc5d,0x9292,0x8e67,0),(0xa25f,0x76f6,0x72b4,0)],
    [(0xb793,0xa2b1,0xa09f,0),(0xb0fb,0x875e,0x8352,0)],
    [(0xb472,0x977f,0x94b3,0),(0xa74c,0x7e02,0x7a17,0)],
    [(0xb23d,0x8e10,0x8aa8,0)],
    [(0xad23,0x85fe,0x8266,0)]],?_⟩
  decide +kernel
lemma test32z3 : Willow.Trial 32 3 8 0 (Tundra.gate 32 3) := by
  refine ⟨0x278d0,0x121d8,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x118bd,0xf22d,0xedd3,0),(0xf332,0xc98a,0xc4f1,0),(0xd275,0xa649,0xa181,0),(0xb639,0x8807,0x831e,0),(0x9e40,0x6e70,0x6971,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10dc8,0x10d6a,0x10d6a,0),(0x10ec6,0xed82,0xe9e5,0),(0xef28,0xc6ce,0xc283,0),(0xcf85,0xa4d9,0xa065,0),(0xb454,0x87ca,0x8338,0),(0x9d58,0x6f51,0x6aab,0)],
    [(0,0,0,0),(0,0,0,0),(0x100bb,0x1002c,0x1002b,0),(0x10234,0xfdf7,0xfd82,0),(0xfecb,0xd86f,0xd464,0),(0xdd64,0xb48e,0xb055,0),(0xc089,0x95b2,0x9158,0),(0xa7f9,0x7b88,0x7716,0),(0x937c,0x65c9,0x6147,0)],
    [(0,0,0,0),(0xf3d3,0xf311,0xf311,0xfa2a),(0xf5c5,0xf504,0xf503,0xfc21),(0xf7b8,0xe88c,0xe6f5,0),(0xec1b,0xc527,0xc12a,0),(0xcd8b,0xa472,0xa050,0),(0xb35e,0x888c,0x8450,0),(0x9d59,0x712a,0x6cdb,0)],
    [(0,0,0,0),(0xe979,0xe884,0xe883,0xf142),(0xebe2,0xeaed,0xeaed,0xf3b4),(0xee4c,0xd54f,0xd2c5,0xf626),(0xdb5f,0xb410,0xb026,0),(0xbf8c,0x9663,0x925c,0),(0xa7f6,0x7d54,0x7937,0),(0x9469,0x689f,0x6474,0)],
    [(0,0,0,0),(0xe02b,0xdf03,0xdf02,0xe95f),(0xe30a,0xe1e3,0xe1e1,0xec4a),(0xe5ea,0xc429,0xc0d5,0xef37),(0xcc86,0xa511,0xa13f,0),(0xb356,0x8a4b,0x8661,0),(0x9e43,0x73f7,0x6ffc,0)],
    [(0,0,0,0),(0xd7e5,0xd689,0xd688,0xe27d),(0xdb39,0xd303,0xd235,0xe5e1),(0xda51,0xb49b,0xb0fd,0xe946),(0xbf7e,0x9813,0x945b,0),(0xa8dd,0x8017,0x7c4c,0),(0x963c,0x6c67,0x688e,0)],
    [(0,0,0,0),(0xd0a2,0xcf12,0xcf10,0xdc98),(0xd469,0xc313,0xc16d,0xe074),(0xcc71,0xa6b1,0xa32b,0xe453),(0xb43a,0x8d03,0x8968,0),(0xa015,0x77b7,0x740d,0)],
    [(0,0,0,0),(0xca5b,0xc898,0xc895,0xd7ae),(0xce95,0xb517,0xb2bc,0xdc02),(0xc05e,0x9abe,0x9753,0),(0xaaae,0x83ce,0x8052,0),(0x98f5,0x711d,0x6d95,0)],
    [(0,0,0,0),(0xc50e,0xc317,0xc30f,0xd3bc),(0xc9bb,0xa8fc,0xa60c,0xd889),(0xb609,0x90b0,0x8d62,0),(0xa2cf,0x7c67,0x790b,0)],
    [(0,0,0,0),(0xc0b7,0xb661,0xb576,0xd0c0),(0xc22c,0x9e61,0x9b41,0),(0xad68,0x8878,0x8548,0),(0x9c94,0x76c1,0x7386,0)],
    [(0,0,0,0),(0xbd52,0xab5e,0xa9d1,0xceba),(0xb8c4,0x9552,0x924e,0),(0xa670,0x8207,0x7ef6,0)],
    [(0,0,0,0),(0xbadd,0xa224,0xa010,0),(0xb10c,0x8e12,0x8b2b,0),(0xa11b,0x7d52,0x7a61,0)],
    [(0,0,0,0),(0xb957,0x9aa7,0x9824,0),(0xaafb,0x8895,0x85cc,0)],
    [(0xb1db,0xa6b5,0xa5cf,0),(0xb59a,0x949c,0x91fc,0),(0xa68a,0x84d1,0x8227,0)],
    [(0xb1b8,0xa03c,0x9edc,0),(0xb06f,0x9011,0x8d8e,0)],
    [(0xb280,0x9b70,0x99ac,0),(0xace3,0x8d3c,0x8ad6,0)],
    [(0xb432,0x984b,0x9637,0)],
    [(0xb428,0x9696,0x9471,0)]],?_⟩
  decide +kernel
lemma test32z4 : Willow.Trial 32 4 15 12 (Tundra.gate 32 4) := by
  refine ⟨0x278d0,0x12494,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11cf9,0xfbbd,0xf871,0x12a69),(0xfcf1,0xd960,0xd5e9,0x12a69),(0xe186,0xbc13,0xb87b,0x12a69),(0xca79,0xa385,0x9fd5,0x12a69),(0xb793,0x8f73,0x8bb3,0x12a69),(0xa8a9,0x7fa6,0x7bd9,0)]],?_⟩
  decide +kernel
lemma test31z1 : Willow.Trial 31 1 3 0 (Tundra.gate 31 1) := by
  refine ⟨0x278d0,0x12c64,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11e85,0xed58,0xe63c,0),(0xec92,0xb615,0xae71,0),(0xc045,0x857f,0x7d7e,0)],
    [],
    [(0,0,0,0),(0x114be,0x1146e,0x1146e,0),(0x115cb,0xeb66,0xe574,0),(0xeb50,0xb685,0xaf56,0),(0xc01b,0x8749,0x7fc4,0)],
    [(0x105d8,0x1055f,0x1055f,0),(0x10767,0x102d7,0x10233,0x1098d),(0x10273,0xd0d5,0xca16,0),(0xd512,0x9f1a,0x97f7,0),(0xad01,0x7389,0x6c23,0)],
    [(0xf92c,0xf88b,0xf88a,0),(0xfb3b,0xe820,0xe585,0xfe01),(0xeb14,0xb815,0xb158,0),(0xc0ef,0x8a24,0x8319,0)],
    [(0xeda7,0xecdd,0xecdc,0),(0xf034,0xcfe6,0xcba1,0xf390),(0xd5e0,0xa1de,0x9b31,0),(0xaed2,0x7783,0x7097,0)],
    [(0xe340,0xe24d,0xe24c,0),(0xe649,0xba09,0xb45d,0xea35),(0xc2be,0x8e0e,0x8779,0)],
    [(0xd9f1,0xcf94,0xce3f,0),(0xd7ae,0xa5b5,0x9f7b,0),(0xb19b,0x7c85,0x7611,0)],
    [(0xd1b5,0xbb09,0xb836,0),(0xc58a,0x9304,0x8ce4,0)],
    [(0xca86,0xa8b0,0xa497,0),(0xb55e,0x828f,0x7c8f,0)],
    [(0xc45f,0x9870,0x9344,0)],
    [(0xba1c,0x899e,0x840f,0)]],?_⟩
  decide +kernel
lemma test31z2 : Willow.Trial 31 2 4 0 (Tundra.gate 31 2) := by
  refine ⟨0x278d0,0x1255c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11a8f,0xee0e,0xe843,0),(0xee7e,0xbdcb,0xb79f,0),(0xc7c9,0x93b4,0x8d43,0),(0xa615,0x6f4a,0x68aa,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x10ff3,0x10f96,0x10f95,0),(0x11101,0xea98,0xe5c4,0),(0xebbb,0xbc8f,0xb6c7,0),(0xc62c,0x93d9,0x8dd4,0),(0xa58b,0x70b2,0x6a82,0)],
    [(0,0,0,0),(0x101c7,0x1013a,0x1013a,0x1056a),(0x10359,0xfea7,0xfe10,0),(0xff2d,0xd297,0xcd27,0),(0xd79c,0xa7a3,0xa1ed,0),(0xb519,0x8266,0x7c7f,0),(0x9754,0x6275,0x5c6d,0)],
    [(0,0,0,0),(0xf5d8,0xf51a,0xf519,0xfa94),(0xf7ea,0xe660,0xe43e,0xfcab),(0xea02,0xbc76,0xb712,0),(0xc590,0x9515,0x8f78,0),(0xa5fb,0x7326,0x6d62,0)],
    [(0,0,0,0),(0xeb0e,0xea1f,0xea1e,0xf0d9),(0xed9f,0xd082,0xcd13,0xf372),(0xd6f6,0xa8c5,0xa374,0),(0xb584,0x84c8,0x7f4a,0),(0x98bf,0x65fd,0x6061,0)],
    [(0,0,0,0),(0xe163,0xe042,0xe041,0xe834),(0xe472,0xbcef,0xb869,0xeb4e),(0xc5f5,0x9763,0x922d,0),(0xa764,0x76a1,0x7147,0)],
    [(0,0,0,0),(0xd8d1,0xcf32,0xce19,0xe0a1),(0xd754,0xaafd,0xa60f,0xe43b),(0xb6ea,0x8835,0x831e,0),(0x9b21,0x6a89,0x6556,0)],
    [(0,0,0,0),(0xd150,0xbcef,0xbaad,0xda1c),(0xc758,0x9ac0,0x95ed,0xde36),(0xa9c6,0x7b23,0x762f,0)],
    [(0,0,0,0),(0xcade,0xaccd,0xa991,0xd4a2),(0xb94c,0x8cab,0x87f7,0),(0x9e78,0x7016,0x6b48,0)],
    [(0,0,0,0),(0xc574,0x9eb7,0x9aaa,0xd030),(0xad20,0x80a8,0x7c17,0)],
    [(0,0,0,0),(0xbca9,0x9228,0x8dd4,0),(0xa2c7,0x76a3,0x7237,0)],
    [(0xb7c5,0xa277,0xa04f,0),(0xb174,0x8730,0x82ff,0)],
    [(0xb4e8,0x977b,0x9496,0),(0xa80e,0x7e30,0x7a22,0)],
    [(0xb308,0x8e60,0x8add,0)],
    [(0xae4e,0x86bd,0x830a,0)]],?_⟩
  decide +kernel
lemma test31z3 : Willow.Trial 31 3 7 0 (Tundra.gate 31 3) := by
  refine ⟨0x278d0,0x12430,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11b04,0xf3c6,0xef3b,0),(0xf4d0,0xca58,0xc589,0),(0xd3bb,0xa6a8,0xa1a8,0),(0xb774,0x884d,0x832a,0),(0x9fb4,0x6eeb,0x69b0,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10f80,0x10f1b,0x10f1b,0),(0x11090,0xeec0,0xeafd,0),(0xf079,0xc763,0xc2ea,0),(0xd094,0xa51a,0xa075,0),(0xb56b,0x8809,0x8345,0),(0x9ebb,0x6fda,0x6b01,0)],
    [(0,0,0,0),(0,0,0,0),(0x10204,0x1016a,0x1016a,0),(0x10399,0xff63,0xfeec,0),(0x10036,0xd935,0xd501,0),(0xde71,0xb4e1,0xb07c,0),(0xc183,0x95e7,0x915f,0),(0xa927,0x7bec,0x774c,0),(0x9520,0x66a3,0x61f2,0)],
    [(0,0,0,0),(0xf4b0,0xf3e1,0xf3e0,0xfb80),(0xf6c6,0xf5f7,0xf5f7,0xfd9c),(0xf8dd,0xe978,0xe7d2,0),(0xed33,0xc59a,0xc176,0),(0xce75,0xa4aa,0xa05f,0),(0xb463,0x88d8,0x8471,0),(0x9ebc,0x71d3,0x6d58,0)],
    [(0,0,0,0),(0xea1a,0xe913,0xe912,0xf277),(0xecaf,0xebaa,0xeba9,0xf517),(0xef46,0xd5e4,0xd342,0xf7b7),(0xdc46,0xb458,0xb049,0),(0xc073,0x96a3,0x9276,0),(0xa923,0x7dd7,0x7994,0),(0x961d,0x69ac,0x6559,0)],
    [(0,0,0,0),(0xe0a3,0xdf66,0xdf65,0xea85),(0xe3b7,0xe27b,0xe279,0xeda7),(0xe6cd,0xc48b,0xc119,0xf0cb),(0xcd5c,0xa553,0xa15e,0),(0xb459,0x8ab5,0x86a8,0),(0x9fb6,0x74d2,0x70b3,0)],
    [(0,0,0,0),(0xd847,0xd6d2,0xd6d1,0xe3a7),(0xdbd8,0xd37c,0xd2a7,0xe74a),(0xdb23,0xb4eb,0xb12f,0xeaf0),(0xc063,0x9871,0x949a,0),(0xaa1a,0x80cc,0x7ce1,0),(0x9811,0x6db8,0x69c0,0)],
    [(0,0,0,0),(0xd0ff,0xcf53,0xcf51,0xddd8),(0xd50c,0xc371,0xc1bd,0xe1fc),(0xcd46,0xa70f,0xa36e,0),(0xb54d,0x8d9e,0x89e7,0),(0xa1a9,0x78d6,0x750f,0)],
    [(0,0,0,0),(0xcac6,0xc8e2,0xc8e0,0xd915),(0xcf4e,0xb57c,0xb30f,0xddbb),(0xc154,0x9b4c,0x97c9,0),(0xac0c,0x84c6,0x8132,0),(0x9afc,0x72c4,0x6f23,0)],
    [(0,0,0,0),(0xc598,0xc37d,0xc379,0xd55c),(0xca9a,0xa987,0xa684,0xda84),(0xb73e,0x918e,0x8e2b,0),(0xa495,0x7ddb,0x7a6a,0)],
    [(0,0,0,0),(0xc170,0xb6ef,0xb5fd,0xd2ac),(0xc342,0x9f31,0x9bff,0),(0xaef8,0x89c4,0x8682,0),(0x9ede,0x78ce,0x7581,0)],
    [(0,0,0,0),(0xbe4c,0xac26,0xaa8f,0xd103),(0xba2a,0x9684,0x9371,0),(0xa879,0x83e1,0x80c1,0)],
    [(0,0,0,0),(0xbc28,0xa345,0xa127,0),(0xb2df,0x8fc5,0x8cd2,0),(0xa3b9,0x7fd8,0x7cdb,0)],
    [(0,0,0,0),(0xbb04,0x9c3e,0x99b2,0),(0xad57,0x8ae6,0x8814,0)],
    [(0xb37a,0xa83b,0xa74f,0),(0xb7c0,0x96c6,0x941f,0),(0xa98c,0x87df,0x852f,0)],
    [(0xb3d3,0xa249,0xa0e5,0),(0xb330,0x92ec,0x9064,0)],
    [(0xb526,0x9e23,0x9c5d,0),(0xb05b,0x90e5,0x8e7d,0)],
    [(0xb775,0x9bbf,0x99ac,0)],
    [(0xb828,0x9aea,0x98c8,0)]],?_⟩
  decide +kernel
lemma test31z4 : Willow.Trial 31 4 14 12 (Tundra.gate 31 4) := by
  refine ⟨0x278d0,0x127b4,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12005,0xfe7f,0xfb1b,0x12da6),(0xffb7,0xdbcb,0xd838,0x12da6),(0xe456,0xbe7e,0xbac9,0x12da6),(0xcd9b,0xa640,0xa274,0x12da6),(0xbb50,0x92cb,0x8eed,0),(0xad44,0x83e4,0x7ffa,0)]],?_⟩
  decide +kernel
lemma test30z1 : Willow.Trial 30 1 3 0 (Tundra.gate 30 1) := by
  refine ⟨0x278d0,0x12ebc,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1205f,0xedcc,0xe63c,0),(0xecf1,0xb4b7,0xac90,0),(0xbf8e,0x82cd,0x7a42,0)],
    [],
    [(0,0,0,0),(0x11622,0x115cc,0x115cc,0),(0x11743,0xebb1,0xe561,0),(0xeb97,0xb52d,0xad88,0),(0xbf61,0x84ba,0x7cb8,0)],
    [(0x106b0,0x1062e,0x1062e,0),(0x1085c,0x103c5,0x1031a,0x10aad),(0x10354,0xd04a,0xc920,0),(0xd4cd,0x9d2a,0x9594,0),(0xabf3,0x70a6,0x68c8,0)],
    [(0xf9a2,0xf8f5,0xf8f5,0),(0xfbd8,0xe834,0xe571,0xfed4),(0xeb57,0xb6da,0xafb4,0),(0xc044,0x87cc,0x8051,0)],
    [(0xedd0,0xecf8,0xecf7,0),(0xf08d,0xcf50,0xcac9,0xf42a),(0xd5aa,0xa023,0x990f,0),(0xade5,0x74ec,0x6d95,0)],
    [(0xe332,0xe22e,0xe22d,0),(0xe675,0xb8f6,0xb2f4,0xeaab),(0xc236,0x8c01,0x8509,0)],
    [(0xd9c0,0xcf05,0xcd9a,0),(0xd79b,0xa444,0x9daf,0),(0xb0e3,0x7a4e,0x737b,0)],
    [(0xd174,0xba18,0xb719,0),(0xc536,0x9155,0x8ade,0)],
    [(0xca48,0xa783,0xa32f,0),(0xb4eb,0x80ca,0x7a77,0)],
    [(0xc436,0x972c,0x91ba,0)],
    [(0xba01,0x885f,0x8288,0)]],?_⟩
  decide +kernel
lemma test30z2 : Willow.Trial 30 2 4 0 (Tundra.gate 30 2) := by
  refine ⟨0x278d0,0x127b4,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11c92,0xeefe,0xe8e0,0),(0xef6d,0xbd6d,0xb6e5,0),(0xc804,0x9279,0x8ba7,0),(0xa5f1,0x6d97,0x6694,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x1116c,0x11109,0x11109,0),(0x1128f,0xeb43,0xe62d,0),(0xec74,0xbc15,0xb5fc,0),(0xc648,0x92a0,0x8c45,0),(0xa55d,0x6f1a,0x6891,0)],
    [(0,0,0,0),(0x102c0,0x10229,0x10228,0),(0x1046f,0xffb9,0xff1d,0),(0x1003f,0xd29a,0xcce1,0),(0xd7ee,0xa6bf,0xa0ba,0),(0xb503,0x8101,0x7ac8,0),(0x9725,0x60e8,0x5a8d,0)],
    [(0,0,0,0),(0xf67b,0xf5af,0xf5ae,0xfb93),(0xf8b5,0xe6c4,0xe486,0xfdd3),(0xea9a,0xbbf9,0xb64d,0),(0xc5a1,0x93f3,0x8e0b,0),(0xa5d6,0x71bc,0x6bab,0)],
    [(0,0,0,0),(0xeb71,0xea70,0xea6f,0xf1ac),(0xee33,0xd066,0xccca,0xf477),(0xd73c,0xa7f6,0xa261,0),(0xb576,0x8390,0x7dcb,0),(0x98ac,0x64b4,0x5ecf,0)],
    [(0,0,0,0),(0xe19b,0xe064,0xe063,0xe8ef),(0xe4e3,0xbc7d,0xb7bf,0xec45),(0xc60c,0x966d,0x90f5,0),(0xa759,0x757a,0x6fdd,0)],
    [(0,0,0,0),(0xd8f1,0xcf0d,0xcde5,0xe158),(0xd7a0,0xaa58,0xa52f,0xe537),(0xb6f6,0x873f,0x81ea,0),(0x9b3a,0x6996,0x6424,0)],
    [(0,0,0,0),(0xd16e,0xbc8e,0xba30,0xdae3),(0xc789,0x9a09,0x94ff,0xdf4b),(0xa9e8,0x7a51,0x7524,0)],
    [(0,0,0,0),(0xcb0b,0xac57,0xa8f6,0xd58c),(0xb985,0x8c09,0x8722,0),(0x9ed0,0x6f8c,0x6a8a,0)],
    [(0,0,0,0),(0xc5c3,0x9e50,0x9a19,0xd150),(0xad81,0x803f,0x7b7f,0)],
    [(0xbbbf,0xaf2f,0xadd8,0),(0xbd21,0x91ee,0x8d70,0),(0xa370,0x7695,0x71fe,0)],
    [(0xb822,0xa269,0xa02b,0),(0xb226,0x8743,0x82eb,0)],
    [(0xb595,0x97b4,0x94b4,0),(0xa91a,0x7eb1,0x7a81,0)],
    [(0xb418,0x8eff,0x8b5f,0)],
    [(0xafd0,0x87df,0x8412,0)]],?_⟩
  decide +kernel
lemma test30z3 : Willow.Trial 30 3 7 0 (Tundra.gate 30 3) := by
  refine ⟨0x278d0,0x126ec,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11d89,0xf59d,0xf0df,0),(0xf6ab,0xcb61,0xc659,0),(0xd548,0xa74c,0xa210,0),(0xb905,0x88e9,0x8388,0),(0xa197,0x6fd3,0x6a59,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11166,0x110fa,0x110fa,0),(0x1128c,0xf030,0xec46,0),(0xf1fe,0xc82d,0xc384,0),(0xd1e2,0xa59b,0xa0c4,0),(0xb6d4,0x889c,0x83a4,0),(0xa08a,0x70d1,0x6bc2,0)],
    [(0,0,0,0),(0,0,0,0),(0x10374,0x102cf,0x102cf,0),(0x10527,0x100fe,0x10086,0),(0x101ce,0xda2a,0xd5cb,0),(0xdfb3,0xb56c,0xb0d9,0),(0xc2c3,0x9664,0x91ad,0),(0xaab2,0x7cb0,0x77df,0),(0x973f,0x67fe,0x631c,0)],
    [(0,0,0,0),(0xf5ad,0xf4ce,0xf4cd,0xfd04),(0xf7ec,0xf70d,0xf70c,0xff49),(0xfa2b,0xea8f,0xe8da,0),(0xee77,0xc63e,0xc1f0,0),(0xcf9a,0xa520,0xa0aa,0),(0xb5b7,0x8978,0x84e5,0),(0xa08a,0x72ed,0x6e46,0)],
    [(0,0,0,0),(0xead8,0xe9be,0xe9bd,0xf3db),(0xed9f,0xec87,0xec86,0xf6ae),(0xf069,0xd6a3,0xd3e8,0xf982),(0xdd5d,0xb4d5,0xb0a1,0),(0xc19d,0x972c,0x92d7,0),(0xaaad,0x7ebe,0x7a53,0),(0x984f,0x6b3f,0x66c4,0)],
    [(0,0,0,0),(0xe139,0xdfe4,0xdfe2,0xebdd),(0xe488,0xe334,0xe332,0xef3d),(0xe7d9,0xc51c,0xc18c,0xf29e),(0xce6b,0xa5d3,0xa1bc,0),(0xb5ac,0x8b77,0x8746,0),(0xa196,0x7624,0x71e1,0)],
    [(0,0,0,0),(0xd8c8,0xd738,0xd736,0xe508),(0xdc9d,0xd41e,0xd341,0xe8f3),(0xdc24,0xb571,0xb197,0),(0xc18c,0x991a,0x9524,0),(0xabb6,0x81ea,0x7ddf,0),(0x9a68,0x6f96,0x6b7e,0)],
    [(0,0,0,0),(0xd180,0xcfb4,0xcfb2,0xdf55),(0xd5da,0xc3fe,0xc23c,0xe3cc),(0xce52,0xa7ae,0xa3f3,0),(0xb6b2,0x8e95,0x8ac3,0),(0xa3ae,0x7a72,0x7690,0)],
    [(0,0,0,0),(0xcb5a,0xc953,0xc950,0xdac3),(0xd039,0xb61a,0xb39c,0xdfc5),(0xc28e,0x9c2a,0x9890,0),(0xadcd,0x862e,0x8282,0),(0x9d8b,0x7501,0x7148,0)],
    [(0,0,0,0),(0xc653,0xc410,0xc40c,0xd750),(0xcbb5,0xaa5a,0xa744,0),(0xb8c6,0x92cf,0x8f58,0),(0xa6d1,0x7fd6,0x7c50,0)],
    [(0,0,0,0),(0xc264,0xb7bb,0xb6c2,0xd4f8),(0xc4a1,0xa058,0x9d16,0),(0xb0f0,0x8b8a,0x8837,0),(0xa1b7,0x7b7e,0x7820,0)],
    [(0,0,0,0),(0xbf8c,0xad3d,0xab9d,0),(0xbbea,0x9822,0x9502,0),(0xab00,0x864d,0x8320,0)],
    [(0,0,0,0),(0xbdc8,0xa4c7,0xa2a0,0),(0xb521,0x91fc,0x8eff,0),(0xa6ef,0x830c,0x8005,0)],
    [(0,0,0,0),(0xbd15,0x9e4c,0x9bba,0),(0xb03b,0x8dd8,0x8aff,0)],
    [(0xb581,0xaa2d,0xa93f,0),(0xba60,0x9981,0x96d6,0),(0xad33,0x8bac,0x88f8,0)],
    [(0xb667,0xa4dd,0xa376,0),(0xb685,0x9675,0x93ec,0)],
    [(0xb85a,0xa177,0x9fb0,0),(0xb486,0x955d,0x92f7,0)],
    [(0xbb5c,0x9ff4,0x9de4,0)],
    [(0xbcea,0xa021,0x9e05,0)]],?_⟩
  decide +kernel
lemma test30z4 : Willow.Trial 30 4 13 12 (Tundra.gate 30 4) := by
  refine ⟨0x278d0,0x12b38,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1236e,0x101a9,0xfe2d,0x1313e),(0x102e5,0xdea8,0xdafb,0x1313e),(0xe7a0,0xc170,0xbda0,0x1313e),(0xd156,0xa9a2,0xa5b8,0x1313e),(0xbfc8,0x96f0,0x92f5,0),(0xb2c8,0x8920,0x8518,0)]],?_⟩
  decide +kernel
lemma test29z1 : Willow.Trial 29 1 3 0 (Tundra.gate 29 1) := by
  refine ⟨0x278d0,0x13178,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12261,0xee54,0xe643,0),(0xed60,0xb34c,0xaa96,0),(0xbedb,0x8000,0x76db,0)],
    [],
    [(0,0,0,0),(0x117a2,0x11746,0x11745,0),(0x118d9,0xec0b,0xe554,0),(0xebeb,0xb3ca,0xaba4,0),(0xbeac,0x8212,0x7987,0)],
    [(0x10798,0x1070d,0x1070d,0),(0x10965,0x104c8,0x10416,0x10be6),(0x1044a,0xcfc0,0xc821,0),(0xd490,0x9b2a,0x9315,0),(0xaae9,0x6dac,0x654a,0)],
    [(0xfa23,0xf969,0xf968,0),(0xfc84,0xe850,0xe560,0xffbc),(0xeba6,0xb597,0xadfe,0),(0xbfa0,0x8562,0x7d6c,0)],
    [(0xee01,0xed18,0xed17,0),(0xf0f4,0xceba,0xc9eb,0xf4d9),(0xd57e,0x9e5e,0x96da,0),(0xad02,0x7248,0x6a7c,0)],
    [(0xe32b,0xe213,0xe211,0),(0xe6ac,0xb7e0,0xb181,0xeb37),(0xc1b8,0x89ea,0x8286,0)],
    [(0xd996,0xce78,0xccf4,0),(0xd794,0xa2d0,0x9bd9,0),(0xb039,0x7814,0x70da,0)],
    [(0xd13d,0xb929,0xb5fa,0),(0xc4f2,0x8fa8,0x88d2,0)],
    [(0xca19,0xa65c,0xa1c9,0),(0xb48f,0x7f10,0x7863,0)],
    [(0xc425,0x95f6,0x9039,0)],
    [(0xba07,0x873a,0x8116,0)]],?_⟩
  decide +kernel
lemma test29z2 : Willow.Trial 29 2 4 0 (Tundra.gate 29 2) := by
  refine ⟨0x278d0,0x12a70,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11ec6,0xf016,0xe99f,0),(0xf082,0xbd26,0xb63a,0),(0xc864,0x9153,0x8a17,0),(0xa5fc,0x6c00,0x6490,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x1130a,0x1129f,0x1129f,0),(0x11444,0xec0c,0xe6af,0),(0xed4d,0xbbb0,0xb53f,0),(0xc686,0x917b,0x8ac3,0),(0xa55d,0x6da0,0x66b8,0)],
    [(0,0,0,0),(0x103d3,0x10330,0x1032f,0),(0x105a4,0x100eb,0x1004b,0),(0x10170,0xd2b3,0xccab,0),(0xd85e,0xa5ee,0x9f94,0),(0xb514,0x7fb6,0x7925,0),(0x972d,0x5f87,0x58d1,0)],
    [(0,0,0,0),(0xf733,0xf657,0xf656,0xfcb3),(0xf999,0xe73f,0xe4e3,0xff20),(0xeb4e,0xbb8f,0xb597,0),(0xc5d2,0x92e7,0x8caf,0),(0xa5de,0x7076,0x6a12,0)],
    [(0,0,0,0),(0xebe7,0xead2,0xead1,0xf29f),(0xeedf,0xd05d,0xcc92,0xf5a3),(0xd79e,0xa73c,0xa15d,0),(0xb58f,0x8277,0x7c67,0),(0x98d1,0x639d,0x5d6b,0)],
    [(0,0,0,0),(0xe1e5,0xe097,0xe096,0xe9cd),(0xe56f,0xbc20,0xb727,0xed66),(0xc645,0x9591,0x8fd5,0),(0xa77f,0x747e,0x6e9a,0)],
    [(0,0,0,0),(0xd927,0xcefb,0xcdc3,0xe237),(0xd80a,0xa9cc,0xa466,0xe664),(0xb72d,0x866e,0x80da,0),(0x9b91,0x68df,0x632c,0)],
    [(0,0,0,0),(0xd1a5,0xbc45,0xb9ca,0xdbd8),(0xc7e0,0x9975,0x9431,0),(0xaa40,0x79b4,0x744c,0)],
    [(0,0,0,0),(0xcb59,0xac02,0xa87a,0xd6ad),(0xb9ed,0x8b97,0x867b,0),(0x9f6e,0x6f4a,0x6a11,0)],
    [(0,0,0,0),(0xc63d,0x9e15,0x99b2,0xd2b4),(0xae20,0x8017,0x7b26,0)],
    [(0xbc07,0xaf26,0xadbf,0),(0xbdd0,0x91f0,0x8d47,0),(0xa468,0x76dd,0x721a,0)],
    [(0xb8b4,0xa293,0xa03e,0),(0xb320,0x87a4,0x8326,0)],
    [(0xb687,0x9836,0x951c,0),(0xaa81,0x7f98,0x7b46,0)],
    [(0xb57d,0x8ffd,0x8c42,0)],
    [(0xb1bb,0x897a,0x8595,0)]],?_⟩
  decide +kernel
lemma test29z3 : Willow.Trial 29 3 7 0 (Tundra.gate 29 3) := by
  refine ⟨0x278d0,0x129a8,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12056,0xf7be,0xf2ca,0),(0xf8d0,0xccb3,0xc770,0),(0xd728,0xa843,0xa2c8,0),(0xbafe,0x89ec,0x844a,0),(0xa400,0x7143,0x6b87,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11384,0x11310,0x11310,0),(0x114c1,0xf1dd,0xedca,0),(0xf3c1,0xc937,0xc45b,0),(0xd37d,0xa66b,0xa15e,0),(0xb89f,0x8995,0x8466,0),(0xa2db,0x7250,0x6d0a,0)],
    [(0,0,0,0),(0,0,0,0),(0x10512,0x10460,0x10460,0),(0x106e8,0x102d1,0x10257,0),(0x1039c,0xdb58,0xd6cd,0),(0xe136,0xb63a,0xb178,0),(0xc457,0x9739,0x9251,0),(0xacad,0x7deb,0x78e9,0),(0x99f5,0x69f7,0x64e3,0)],
    [(0,0,0,0),(0xf6cf,0xf5df,0xf5de,0xfebe),(0xf93b,0xf84b,0xf84b,0x10132),(0xfba8,0xebd8,0xea13,0),(0xeff2,0xc71b,0xc2a5,0),(0xd105,0xa5e2,0xa140,0),(0xb76b,0x8a7e,0x85bf,0),(0xa2da,0x7493,0x6fbf,0)],
    [(0,0,0,0),(0xebb9,0xea8a,0xea89,0xf576),(0xeeb9,0xed8a,0xed89,0xf883),(0xf1ba,0xd795,0xd4c1,0),(0xdeb0,0xb594,0xb139,0),(0xc319,0x980e,0x9392,0),(0xaca7,0x8020,0x7b8c,0),(0x9b18,0x6d76,0x68d3,0)],
    [(0,0,0,0),(0xe1f1,0xe082,0xe080,0xed71),(0xe583,0xe415,0xe413,0xf116),(0xe917,0xc5e4,0xc236,0),(0xcfbd,0xa6a0,0xa266,0),(0xb75f,0x8ca3,0x884e,0),(0xa3fb,0x7807,0x73a0,0)],
    [(0,0,0,0),(0xd96f,0xd7c0,0xd7be,0xe6aa),(0xdd91,0xd4f0,0xd40b,0xeae6),(0xdd5d,0xb639,0xb242,0),(0xc306,0x9a20,0x960c,0),(0xadc4,0x8387,0x7f5e,0),(0x9d5a,0x7221,0x6dea,0)],
    [(0,0,0,0),(0xd22c,0xd03d,0xd03a,0xe11e),(0xd6dd,0xc4c5,0xc2f5,0xe5f0),(0xcfa2,0xa89e,0xa4c9,0),(0xb878,0x8ffd,0x8c10,0),(0xa63c,0x7ca8,0x78ab,0)],
    [(0,0,0,0),(0xcc21,0xc9f2,0xc9ef,0xdcc8),(0xd161,0xb6fd,0xb46e,0xe232),(0xc41b,0x9d6b,0x99ba,0),(0xb004,0x881f,0x845c,0),(0xa0bb,0x77f6,0x7426,0)],
    [(0,0,0,0),(0xc74a,0xc4db,0xc4d6,0xd9a7),(0xcd18,0xab82,0xa85b,0),(0xbab6,0x9489,0x90ff,0),(0xa99d,0x8275,0x7edd,0)],
    [(0,0,0,0),(0xc3a1,0xb8d4,0xb7d4,0xd7b9),(0xc657,0xa1ea,0x9e99,0),(0xb365,0x8de3,0x8a82,0),(0xa53b,0x7ef2,0x7b85,0)],
    [(0,0,0,0),(0xc123,0xaeb2,0xad0b,0),(0xbe18,0x9a43,0x9718,0),(0xae1f,0x896b,0x8633,0)],
    [(0,0,0,0),(0xbfcd,0xa6bf,0xa491,0),(0xb7e9,0x94d2,0x91ce,0),(0xaadb,0x8715,0x8407,0)],
    [(0xb79e,0xb350,0xb2f2,0),(0xbf9f,0xa0eb,0x9e54,0),(0xb3c3,0x9189,0x8ead,0)],
    [(0xb804,0xaca4,0xabb2,0),(0xbd91,0x9ceb,0x9a3f,0),(0xb19d,0x905e,0x8da9,0)],
    [(0xb98c,0xa811,0xa6a9,0),(0xba8b,0x9acf,0x9849,0)],
    [(0xbc39,0xa58c,0xa3c8,0),(0xb985,0x9acf,0x986e,0)],
    [(0xc009,0xa50e,0xa305,0)],
    [(0xc294,0xa667,0xa456,0)]],?_⟩
  decide +kernel
lemma test29z4 : Willow.Trial 29 4 15 5 (Tundra.gate 29 4) := by
  refine ⟨0x278d0,0x12f20,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12742,0x1054e,0x101bb,0),(0x1068c,0xe20f,0xde49,0),(0xeb7e,0xc506,0xc11b,0),(0xd5c6,0xadcc,0xa9c6,0),(0xc523,0x9c0e,0x97f6,0),(0xb964,0x8f8d,0x8b6a,0)]],?_⟩
  decide +kernel
lemma test28z1 : Willow.Trial 28 1 3 0 (Tundra.gate 28 1) := by
  refine ⟨0x278d0,0x13434,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1248e,0xeef2,0xe654,0),(0xede2,0xb1d6,0xa881,0),(0xbe31,0x7d16,0x7349,0)],
    [],
    [(0,0,0,0),(0x11940,0x118dd,0x118dd,0),(0x11a90,0xec75,0xe54d,0),(0xec50,0xb25c,0xa9a7,0),(0xbdfe,0x7f53,0x7631,0)],
    [(0x10893,0x107fd,0x107fd,0),(0x10a85,0x105e5,0x1052c,0x10d3b),(0x10558,0xcf37,0xc719,0),(0xd45d,0x9919,0x9079,0),(0xa9e9,0x6a9e,0x61ab,0)],
    [(0xfab0,0xf9e7,0xf9e6,0),(0xfd42,0xe876,0xe556,0x100bd),(0xec04,0xb44d,0xac35,0),(0xbf06,0x82e7,0x7a6c,0)],
    [(0xee3b,0xed40,0xed3f,0),(0xf16a,0xce26,0xc908,0xf5a0),(0xd55f,0x9c8f,0x9490,0),(0xac2b,0x6f98,0x674c,0)],
    [(0xe32b,0xe1fd,0xe1fb,0),(0xe6f4,0xb6c8,0xb005,0xebdc),(0xc147,0x87cd,0x7ff4,0)],
    [(0xd976,0xcdf0,0xcc51,0),(0xd79f,0xa15c,0x99fa,0),(0xafa3,0x75dc,0x6e32,0)],
    [(0xd114,0xb83e,0xb4dd,0),(0xc4c3,0x8e01,0x86c5,0)],
    [(0xc9ff,0xa540,0xa068,0),(0xb450,0x7d66,0x765a,0)],
    [(0xc431,0x94d5,0x8ec8,0)],
    [(0xba35,0x8636,0x7fc2,0)]],?_⟩
  decide +kernel
lemma test28z2 : Willow.Trial 28 2 4 0 (Tundra.gate 28 2) := by
  refine ⟨0x278d0,0x12d2c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12134,0xf15e,0xea85,0),(0xf1c5,0xbcfd,0xb5a5,0),(0xc8f3,0x9049,0x889b,0),(0xa641,0x6a91,0x62aa,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x114d1,0x1145d,0x1145d,0),(0x11624,0xecf9,0xe750,0),(0xee4d,0xbb64,0xb494,0),(0xc6ee,0x9072,0x8956,0),(0xa595,0x6c51,0x6502,0)],
    [(0,0,0,0),(0x10504,0x10454,0x10453,0),(0x106fa,0x10244,0x1019e,0),(0x102c6,0xd2e7,0xcc8b,0),(0xd8f4,0xa536,0x9e82,0),(0xb553,0x7e8f,0x779f,0),(0x9779,0x5e5e,0x5748,0)],
    [(0,0,0,0),(0xf804,0xf717,0xf716,0xfdf9),(0xfa9b,0xe7d6,0xe55a,0x10099),(0xec24,0xbb3e,0xb4f4,0),(0xc62b,0x91fa,0x8b6c,0),(0xa620,0x6f61,0x68a5,0)],
    [(0,0,0,0),(0xec73,0xeb48,0xeb47,0xf3b9),(0xefa9,0xd06d,0xcc6f,0xf6fc),(0xd824,0xa69d,0xa071,0),(0xb5d8,0x8188,0x7b27,0),(0x993e,0x62c8,0x5c43,0)],
    [(0,0,0,0),(0xe247,0xe0df,0xe0dd,0xead5),(0xe619,0xbbde,0xb6a5,0xeeb9),(0xc6a8,0x94db,0x8ed6,0),(0xa7e3,0x73bb,0x6d8c,0)],
    [(0,0,0,0),(0xd978,0xcf03,0xcdb9,0xe345),(0xd898,0xa962,0xa3ba,0xe7ca),(0xb797,0x85d0,0x7ff8,0),(0x9c36,0x6875,0x627d,0)],
    [(0,0,0,0),(0xd1fd,0xbc1c,0xb981,0xdd06),(0xc863,0x990e,0x938e,0),(0xaadb,0x795c,0x73b6,0)],
    [(0,0,0,0),(0xcbd0,0xabd5,0xa825,0xd813),(0xba8f,0x8b62,0x860f,0),(0xa062,0x6f63,0x69f2,0)],
    [(0,0,0,0),(0xc6eb,0x9e12,0x9981,0),(0xaf0a,0x8041,0x7b1e,0)],
    [(0xbc82,0xaf51,0xadda,0),(0xbec1,0x923c,0x8d68,0),(0xa5c1,0x7791,0x72a2,0)],
    [(0xb988,0xa303,0xa097,0),(0xb470,0x8868,0x83c4,0)],
    [(0xb7cb,0x9914,0x95e0,0),(0xac56,0x80fe,0x7c8a,0)],
    [(0xb747,0x9170,0x8d9b,0)],
    [(0xb425,0x8ba9,0x87ad,0)]],?_⟩
  decide +kernel
lemma test28z3 : Willow.Trial 28 3 7 0 (Tundra.gate 28 3) := by
  refine ⟨0x278d0,0x12d2c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12377,0xfa36,0xf50a,0),(0xfb4b,0xce5e,0xc8dc,0),(0xd96f,0xa9a1,0xa3e4,0),(0xbd77,0x8b72,0x858c,0),(0xa70b,0x735b,0x6d59,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x115e3,0x11565,0x11565,0),(0x1173a,0xf3d3,0xef96,0),(0xf5cf,0xca90,0xc580,0),(0xd574,0xa79c,0xa258,0),(0xbae4,0x8b0d,0x85a6,0),(0xa5cc,0x7477,0x6ef8,0)],
    [(0,0,0,0),(0,0,0,0),(0x106e6,0x10627,0x10626,0),(0x108e3,0x104e5,0x1046b,0),(0x105a9,0xdccc,0xd813,0),(0xe306,0xb75c,0xb269,0),(0xc652,0x987d,0x9362,0),(0xaf32,0x7fb9,0x7a83,0),(0x9d60,0x6cb4,0x676c,0)],
    [(0,0,0,0),(0xf81d,0xf71a,0xf719,0x100b8),(0xfabc,0xf9ba,0xf9b9,0x10362),(0xfd5d,0xed5e,0xeb8a,0),(0xf1ad,0xc841,0xc3a1,0),(0xd2c7,0xa702,0xa234,0),(0xb995,0x8c05,0x8718,0),(0xa5c9,0x76e4,0x71e2,0)],
    [(0,0,0,0),(0xecc5,0xeb7d,0xeb7c,0xf754),(0xf003,0xeebd,0xeebc,0xfaa2),(0xf344,0xd8c5,0xd5d8,0),(0xe04a,0xb6a4,0xb222,0),(0xc4f9,0x995f,0x94ba,0),(0xaf2a,0x8217,0x7d5b,0),(0x9e9a,0x7077,0x6bab,0)],
    [(0,0,0,0),(0xe2d5,0xe149,0xe147,0xef4c),(0xe6b1,0xe527,0xe525,0xf33f),(0xea91,0xc6f2,0xc326,0),(0xd163,0xa7cc,0xa370,0),(0xb986,0x8e52,0x89db,0),(0xa700,0x7a9c,0x7612,0)],
    [(0,0,0,0),(0xda45,0xd874,0xd871,0xe89d),(0xdebd,0xd5fe,0xd512,0xed33),(0xdeda,0xb752,0xb33e,0),(0xc4e2,0x9b98,0x9766,0),(0xb05d,0x85c2,0x817b,0),(0xa10a,0x757f,0x712a,0)],
    [(0,0,0,0),(0xd30d,0xd0f7,0xd0f3,0xe341),(0xd820,0xc5d1,0xc3f4,0xe87b),(0xd145,0xa9f0,0xa602,0),(0xbab5,0x91ee,0x8de8,0),(0xa96f,0x7f9a,0x7b84,0)],
    [(0,0,0,0),(0xcd26,0xcacb,0xcac6,0xdf36),(0xd2d3,0xb836,0xb597,0),(0xc60d,0x9f25,0x9b5f,0),(0xb2cb,0x8ab6,0x86de,0),(0xa4b1,0x7bc9,0x77e6,0)],
    [(0,0,0,0),(0xc88a,0xc5ea,0xc5e5,0xdc78),(0xced1,0xad13,0xa9dd,0),(0xbd20,0x96d5,0x933b,0),(0xad16,0x85dc,0x8234,0)],
    [(0,0,0,0),(0xc534,0xba4a,0xb943,0xdb07),(0xc876,0xa3fe,0xa0a1,0),(0xb672,0x90ef,0x8d82,0),(0xa98f,0x8354,0x7fdc,0)],
    [(0,0,0,0),(0xc321,0xb09c,0xaeee,0),(0xc0c8,0x9d04,0x99d1,0),(0xb1f6,0x8d60,0x8a20,0)],
    [(0,0,0,0),(0xc24f,0xa946,0xa713,0),(0xbb54,0x986b,0x9562,0),(0xafa5,0x8c1d,0x890c,0)],
    [(0xba11,0xb5af,0xb54e,0),(0xc2ba,0xa438,0xa1a0,0),(0xb810,0x9624,0x9347,0)],
    [(0xbb1c,0xafba,0xaec7,0),(0xc171,0xa128,0x9e7f,0),(0xb6f5,0x9625,0x9374,0)],
    [(0xbd62,0xac06,0xaaa0,0),(0xbf65,0xa027,0x9da8,0)],
    [(0xc0e4,0xaa8a,0xa8cb,0),(0xbf84,0xa16c,0x9f16,0)],
    [(0xc5a2,0xab3d,0xa93f,0)],
    [(0xc953,0xadf2,0xabf1,0)]],?_⟩
  decide +kernel
lemma test27z1 : Willow.Trial 27 1 3 0 (Tundra.gate 27 1) := by
  refine ⟨0x278d0,0x13754,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x126ee,0xefac,0xe672,0),(0xee7c,0xb056,0xa650,0),(0xbd92,0x7a10,0x6f87,0)],
    [],
    [(0,0,0,0),(0x11b02,0x11a96,0x11a96,0),(0x11c6e,0xecf4,0xe54f,0),(0xecc8,0xb0e5,0xa793,0),(0xbd5b,0x7c7e,0x72b5,0)],
    [(0x109a3,0x10901,0x10901,0),(0x10bc0,0x1071f,0x1065f,0x10eb1),(0x10681,0xceb3,0xc608,0),(0xd439,0x96f9,0x8dc0,0),(0xa8f5,0x677d,0x5dea,0)],
    [(0xfb4b,0xfa72,0xfa71,0),(0xfe14,0xe8a9,0xe554,0x101dc),(0xec76,0xb2fd,0xaa5b,0),(0xbe79,0x805f,0x7750,0)],
    [(0xee80,0xed70,0xed6e,0),(0xf1f1,0xcd95,0xc820,0xf683),(0xd54f,0x9ab8,0x9234,0),(0xab67,0x6ce2,0x640a,0)],
    [(0xe335,0xe1ef,0xe1ed,0),(0xe74e,0xb5b2,0xae80,0xeca1),(0xc0ea,0x85ad,0x7d54,0)],
    [(0xd962,0xcd6e,0xcbb2,0),(0xd7be,0x9fec,0x9817,0),(0xaf27,0x73ab,0x6b89,0)],
    [(0xd0fe,0xb75c,0xb3c3,0),(0xc4ae,0x8c65,0x84bc,0)],
    [(0xca00,0xa434,0x9f12,0),(0xb437,0x7bd6,0x7462,0)],
    [(0xc462,0x93d1,0x8d6e,0)],
    [(0xba97,0x8561,0x7e96,0)]],?_⟩
  decide +kernel
lemma test27z2 : Willow.Trial 27 2 4 0 (Tundra.gate 27 2) := by
  refine ⟨0x278d0,0x1304c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x123e5,0xf2de,0xeb9c,0),(0xf33f,0xbcfc,0xb52e,0),(0xc9bc,0x8f66,0x873b,0),(0xa6cf,0x6957,0x60f0,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x116c7,0x1164a,0x1164a,0),(0x11838,0xee14,0xe818,0),(0xef7b,0xbb3b,0xb404,0),(0xc78b,0x8f90,0x8807,0),(0xa613,0x6b3c,0x637d,0)],
    [(0,0,0,0),(0x10658,0x10599,0x10599,0),(0x10879,0x103ca,0x10320,0),(0x10448,0xd33f,0xcc88,0),(0xd9b6,0xa4a1,0x9d8b,0),(0xb5cf,0x7d98,0x7642,0),(0x981a,0x5d80,0x5602,0)],
    [(0,0,0,0),(0xf8f2,0xf7f2,0xf7f1,0xff6c),(0xfbc2,0xe890,0xe5f3,0),(0xed22,0xbb0d,0xb46b,0),(0xc6b7,0x9138,0x8a4d,0),(0xa6ab,0x6e8c,0x6771,0)],
    [(0,0,0,0),(0xed1b,0xebd7,0xebd6,0xf502),(0xf096,0xd09d,0xcc68,0xf88c),(0xd8d5,0xa625,0x9fa6,0),(0xb65e,0x80d0,0x7a19,0),(0x9a05,0x6248,0x5b6b,0)],
    [(0,0,0,0),(0xe2c6,0xe13f,0xe13d,0xec10),(0xe6ea,0xbbbe,0xb642,0xf049),(0xc73e,0x9455,0x8e02,0),(0xa892,0x7342,0x6cc4,0)],
    [(0,0,0,0),(0xd9ea,0xcf2b,0xcdcf,0xe48f),(0xd952,0xa923,0xa337,0),(0xb842,0x8573,0x7f54,0),(0x9d3c,0x686e,0x622d,0)],
    [(0,0,0,0),(0xd27d,0xbc19,0xb95e,0xde7a),(0xc91d,0x98e1,0x9322,0),(0xabc9,0x795b,0x7374,0)],
    [(0,0,0,0),(0xcc7a,0xabdd,0xa803,0xd9cd),(0xbb7a,0x8b7c,0x85ef,0),(0xa1bf,0x6fef,0x6a44,0)],
    [(0,0,0,0),(0xc7d8,0x9e55,0x9997,0),(0xb051,0x80d2,0x7b7d,0)],
    [(0xbd3d,0xafbd,0xae35,0),(0xc004,0x92e7,0x8de7,0),(0xa791,0x78ca,0x73af,0)],
    [(0xbaad,0xa3ca,0xa147,0),(0xb629,0x89a7,0x84dc,0)],
    [(0xb974,0x9a63,0x9715,0),(0xaeb3,0x82ff,0x7e6c,0)],
    [(0xb98e,0x9374,0x8f87,0)],
    [(0xb728,0x8e8d,0x8a7c,0)]],?_⟩
  decide +kernel
lemma test27z3 : Willow.Trial 27 3 7 0 (Tundra.gate 27 3) := by
  refine ⟨0x278d0,0x130b0,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x126fd,0xfd19,0xf7b3,0),(0xfe2f,0xd076,0xcab3,0),(0xdc30,0xab80,0xa57d,0),(0xc08b,0x8d9a,0x876b,0),(0xaadd,0x7643,0x6ff8,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1188e,0x11806,0x11806,0),(0x11a03,0xf61f,0xf1b8,0),(0xf836,0xcc49,0xc703,0),(0xd7db,0xa945,0xa3c8,0),(0xbdbd,0x8d24,0x8782,0),(0xa980,0x776f,0x71b5,0)],
    [(0,0,0,0),(0,0,0,0),(0x108fb,0x1082c,0x1082b,0),(0x10b24,0x10747,0x106cf,0),(0x10802,0xde93,0xd9ad,0),(0xe534,0xb8e5,0xb3c1,0),(0xc8c9,0x9a49,0x94fb,0),(0xb260,0x823e,0x7cd4,0),(0xa1ab,0x7061,0x6ae5,0)],
    [(0,0,0,0),(0xf9a1,0xf889,0xf888,0x10300),(0xfc7a,0xfb62,0xfb61,0x105e6),(0xff55,0xef2e,0xed4b,0),(0xf3b7,0xc9c0,0xc4f5,0),(0xd4f1,0xa898,0xa39d,0),(0xbc4e,0x8e2a,0x890f,0),(0xa97b,0x7a0a,0x74da,0)],
    [(0,0,0,0),(0xee04,0xeca1,0xec9f,0xf982),(0xf18a,0xf028,0xf027,0xfd1b),(0xf512,0xda42,0xd73c,0),(0xe23a,0xb817,0xb370,0),(0xc751,0x9b38,0x966c,0),(0xb254,0x84ca,0x7fe6,0),(0xa2fd,0x7470,0x6f7c,0)],
    [(0,0,0,0),(0xe3ee,0xe240,0xe23e,0xf17f),(0xe81e,0xe673,0xe671,0xf5ca),(0xec53,0xc856,0xc46d,0),(0xd36d,0xa96d,0xa4f0,0),(0xbc3c,0x90a4,0x8c0b,0),(0xaaca,0x7e0d,0x7962,0)],
    [(0,0,0,0),(0xdb54,0xd95c,0xd959,0xeaf0),(0xe02e,0xd756,0xd663,0xefee),(0xe0a9,0xb8d0,0xb4a1,0),(0xc737,0x9d9e,0x994f,0),(0xb3a0,0x88bf,0x845c,0),(0xa5a2,0x79e0,0x756f,0)],
    [(0,0,0,0),(0xd42f,0xd1ec,0xd1e8,0xe5d2),(0xd9b1,0xc734,0xc54b,0xeb82),(0xd34b,0xabbc,0xa7b8,0),(0xbd84,0x948a,0x906d,0),(0xad6d,0x8373,0x7f47,0)],
    [(0,0,0,0),(0xce76,0xcbea,0xcbe4,0xe222),(0xd4a0,0xb9d8,0xb72c,0),(0xc87a,0xa173,0x9d9c,0),(0xb641,0x8e1a,0x8a31,0),(0xa997,0x80af,0x7cba,0)],
    [(0,0,0,0),(0xca24,0xc74d,0xc747,0xdfdc),(0xd0f5,0xaf26,0xabe3,0),(0xc023,0x99d7,0x9631,0),(0xb163,0x8a39,0x8685,0)],
    [(0,0,0,0),(0xc733,0xbc32,0xbb27,0),(0xcb16,0xa6b1,0xa34c,0),(0xba37,0x94d5,0x9160,0),(0xaedf,0x88d9,0x855a,0)],
    [(0,0,0,0),(0xc59f,0xb314,0xb161,0),(0xc419,0xa088,0x9d51,0),(0xb6ad,0x925b,0x8f19,0)],
    [(0,0,0,0),(0xc566,0xac7c,0xaa48,0),(0xbf83,0x9cef,0x99e8,0),(0xb57b,0x925d,0x8f4e,0)],
    [(0xbd1f,0xb8ac,0xb849,0),(0xc686,0xa85a,0xa5c5,0),(0xbd4b,0x9bd9,0x9902,0)],
    [(0xbeea,0xb392,0xb29f,0),(0xc626,0xa666,0xa3c5,0),(0xbd6d,0x9d3c,0x9a95,0)],
    [(0xc20d,0xb0e7,0xaf84,0),(0xc542,0xa6b1,0xa43e,0)],
    [(0xc687,0xb0a1,0xaeec,0),(0xc6b9,0xa974,0xa72e,0)],
    [(0xcc5a,0xb2ba,0xb0cc,0)],
    [(0xd164,0xb707,0xb51c,0)]],?_⟩
  decide +kernel
lemma test26z1 : Willow.Trial 26 1 3 0 (Tundra.gate 26 1) := by
  refine ⟨0x278d0,0x13a74,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12987,0xf088,0xe6a1,0),(0xef31,0xaecd,0xa404,0),(0xbd04,0x76f0,0x6b96,0)],
    [],
    [(0,0,0,0),(0x11ceb,0x11c77,0x11c76,0),(0x11e78,0xed8b,0xe55d,0),(0xed57,0xaf66,0xa566,0),(0xbcc9,0x7994,0x6f12,0)],
    [(0x10acc,0x10a1c,0x10a1c,0),(0x10d17,0x1087b,0x107b5,0x1104e),(0x107c9,0xce36,0xc4ef,0),(0xd426,0x94cb,0x8aea,0),(0xa816,0x644d,0x5a0b,0)],
    [(0xfbf7,0xfb0b,0xfb0b,0),(0xfefd,0xe8eb,0xe55c,0x1031c),(0xecfe,0xb1ab,0xa871,0),(0xbdff,0x7dcb,0x741b,0)],
    [(0xeed1,0xedaa,0xeda8,0),(0xf28f,0xcd0b,0xc737,0xf789),(0xd555,0x98de,0x8fc7,0),(0xaabd,0x6a2a,0x60ba,0)],
    [(0xe34d,0xe1eb,0xe1e9,0),(0xe7c0,0xb4a1,0xacf7,0xed8b),(0xc0a6,0x8390,0x7aac,0)],
    [(0xd95f,0xccf7,0xcb1a,0),(0xd7f9,0x9e86,0x9633,0),(0xaecf,0x718a,0x68e5,0)],
    [(0xd0fe,0xb688,0xb2b3,0),(0xc4bc,0x8ade,0x82be,0)],
    [(0xca22,0xa33f,0x9dce,0),(0xb44c,0x7a6a,0x7288,0)],
    [(0xc4c2,0x92f4,0x8c35,0)],
    [(0xbb38,0x84c8,0x7da2,0)]],?_⟩
  decide +kernel
lemma test26z2 : Willow.Trial 26 2 4 0 (Tundra.gate 26 2) := by
  refine ⟨0x278d0,0x133d0,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x126e3,0xf4a3,0xecef,0),(0xf4fb,0xbd2d,0xb4df,0),(0xcacc,0x8eb9,0x8605,0),(0xa7b8,0x6866,0x5f73,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x118f6,0x1186f,0x1186e,0),(0x11a88,0xef64,0xe910,0),(0xf0e0,0xbb3d,0xb398,0),(0xc869,0x8ee3,0x86e5,0),(0xa6eb,0x6a73,0x623c,0)],
    [(0,0,0,0),(0x107d5,0x10706,0x10706,0),(0x10a27,0x10585,0x104d8,0),(0x105fd,0xd3c3,0xccaa,0),(0xdab1,0xa43a,0x9cba,0),(0xb695,0x7ce2,0x751f,0),(0x9926,0x5d05,0x5517,0)],
    [(0,0,0,0),(0xfa05,0xf8ee,0xf8ed,0x10115),(0xfd14,0xe975,0xe6b3,0),(0xee52,0xbb07,0xb408,0),(0xc782,0x90ad,0x895f,0),(0xa78f,0x6e0c,0x668b,0)],
    [(0,0,0,0),(0xede5,0xec85,0xec84,0xf683),(0xf1ae,0xd0f4,0xcc86,0xfa5e),(0xd9bb,0xa5dd,0x9f06,0),(0xb731,0x8061,0x794e,0),(0x9b3b,0x6236,0x5afd,0)],
    [(0,0,0,0),(0xe369,0xe1c0,0xe1be,0xed88),(0xe7e9,0xbbcb,0xb609,0xf223),(0xc814,0x940e,0x8d6a,0),(0xa9a1,0x732a,0x6c59,0)],
    [(0,0,0,0),(0xda85,0xcf7c,0xce0d,0xe61f),(0xda43,0xa91d,0xa2ea,0),(0xb93e,0x856a,0x7f01,0),(0x9eb9,0x68e4,0x6258,0)],
    [(0,0,0,0),(0xd330,0xbc4a,0xb96c,0xe042),(0xca1d,0x98fe,0x92ff,0),(0xad1f,0x79c9,0x73a0,0)],
    [(0,0,0,0),(0xcd62,0xac28,0xa824,0),(0xbcbd,0x8bf8,0x8632,0),(0xa3a1,0x710c,0x6b26,0)],
    [(0,0,0,0),(0xc915,0x9ef2,0x9a06,0),(0xb20b,0x81e6,0x7c5e,0)],
    [(0xbe46,0xb07c,0xaee3,0),(0xc1ac,0x9407,0x8edd,0),(0xa9f4,0x7aab,0x7564,0)],
    [(0xbc37,0xa4fe,0xa264,0),(0xb865,0x8b7d,0x868f,0)],
    [(0xbb9a,0x9c3f,0x98da,0),(0xb1b5,0x85c2,0x8111,0)],
    [(0xbc6e,0x962b,0x9228,0)],
    [(0xbae8,0x9250,0x8e2e,0)]],?_⟩
  decide +kernel
lemma test26z3 : Willow.Trial 26 3 6 70 (Tundra.gate 26 3) := by
  refine ⟨0x2a3c8,0x13308,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x13032,0x1012d,0xfaf2,0),(0x106a1,0xd3bc,0xcd23,0),(0xe477,0xae9e,0xa7c8,0),(0xc930,0x9125,0x8a26,0),(0xb462,0x7ac4,0x73ab,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11ba1,0x11b00,0x11b00,0),(0x11d3a,0xf8d8,0xf444,0),(0xffc5,0xcf0e,0xc910,0),(0xdf68,0xac13,0xa5e0,0),(0xc5ce,0x9089,0x8a33,0),(0xb295,0x7bf0,0x7585,0)],
    [(0,0,0,0),(0,0,0,0),(0x10b72,0x10a7c,0x10a7b,0),(0x10dce,0x10a0b,0x10993,0),(0x10f59,0xe151,0xdbbf,0),(0xec58,0xbb78,0xb5aa,0),(0xd043,0x9d43,0x974d,0),(0xbab0,0x8626,0x8017,0),(0xab4d,0x75b7,0x6f99,0)],
    [(0,0,0,0),(0xfb81,0xfa35,0xfa34,0x105a6),(0xfe9c,0xfd51,0xfd50,0x108cf),(0x101b8,0xf15c,0xef67,0x10bfb),(0xfa88,0xcc30,0xc6c7,0),(0xdbe9,0xab3d,0xa5a8,0),(0xc3ef,0x918f,0x8bdb,0),(0xb242,0x7eaf,0x78e9,0)],
    [(0,0,0,0),(0xefa2,0xee00,0xedfe,0xfc12),(0xf379,0xf1d9,0xf1d7,0x10000),(0xf754,0xdc20,0xd8ff,0),(0xe8c7,0xba80,0xb549,0),(0xce59,0x9e30,0x98d8,0),(0xba56,0x88d5,0x8366,0),(0xac73,0x7a0c,0x7491,0)],
    [(0,0,0,0),(0xe56d,0xe375,0xe372,0xf41b),(0xe9fe,0xe808,0xe805,0xf8cb),(0xee93,0xca27,0xc61e,0),(0xd9f2,0xac10,0xa711,0),(0xc38e,0x942b,0x8f13,0),(0xb364,0x82f8,0x7dd0,0)],
    [(0,0,0,0),(0xdcd5,0xda87,0xda83,0xedba),(0xe21f,0xd90d,0xd810,0xf32d),(0xe6c2,0xbb34,0xb68e,0),(0xcdf0,0xa0b8,0x9bf5,0),(0xbb74,0x8d10,0x883a,0),(0xaf0b,0x7fe5,0x7b04,0)],
    [(0,0,0,0),(0xd5d2,0xd32d,0xd328,0xe8ea),(0xdbd2,0xc908,0xc70e,0xef21),(0xd980,0xae80,0xaa11,0),(0xc4a8,0x9857,0x93d2,0),(0xb5fa,0x88c6,0x8434,0)],
    [(0,0,0,0),(0xd05a,0xcd60,0xcd5a,0xe5a9),(0xd712,0xbc03,0xb946,0),(0xcf03,0xa4d1,0xa09d,0),(0xbe08,0x92d2,0x8e8d,0),(0xb315,0x873c,0x82ee,0)],
    [(0,0,0,0),(0xcc68,0xc919,0xc911,0xe3f4),(0xd3d6,0xb1de,0xae8e,0),(0xc739,0x9e0b,0x9a12,0),(0xba04,0x9014,0x8c10,0)],
    [(0,0,0,0),(0xc9f5,0xbeae,0xbd99,0),(0xd192,0xaa76,0xa6c7,0),(0xc211,0x9a15,0x9659,0),(0xb891,0x9010,0x8c4c,0)],
    [(0,0,0,0),(0xc8ff,0xb641,0xb486,0),(0xcb42,0xa542,0xa1cd,0),(0xbf81,0x98df,0x9560,0)],
    [(0,0,0,0),(0xc982,0xb08f,0xae57,0),(0xc790,0xa2d7,0x9f9b,0),(0xbf82,0x9a5e,0x971b,0)],
    [(0,0,0,0),(0xcb7d,0xad87,0xaaf5,0),(0xc674,0xa325,0xa023,0)],
    [(0xc3ee,0xb85f,0xb767,0),(0xce86,0xad14,0xaa50,0),(0xc7e9,0xa625,0xa35c,0)],
    [(0xc819,0xb6ee,0xb58c,0),(0xcee0,0xaee5,0xac57,0)],
    [(0xcdbd,0xb817,0xb669,0),(0xd1cc,0xb366,0xb10d,0)],
    [(0xd4dc,0xbbd5,0xb9f6,0)],
    [(0xdd2f,0xc221,0xc030,0)]],?_⟩
  decide +kernel
lemma test25z1 : Willow.Trial 25 1 3 0 (Tundra.gate 25 1) := by
  refine ⟨0x278d0,0x13df8,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12c62,0xf18c,0xe6e6,0),(0xf00a,0xad3f,0xa19a,0),(0xbc8d,0x73b7,0x6774,0)],
    [],
    [(0,0,0,0),(0x11f03,0x11e84,0x11e84,0),(0x120b4,0xee41,0xe57b,0),(0xee04,0xade1,0xa320,0),(0xbc4d,0x7699,0x6b4a,0)],
    [(0x10c11,0x10b52,0x10b51,0),(0x10e92,0x109ff,0x10933,0),(0x10937,0xcdc3,0xc3d1,0),(0xd42b,0x9293,0x87f7,0),(0xa752,0x6114,0x560f,0)],
    [(0xfcb7,0xfbb6,0xfbb5,0),(0x10004,0xe942,0xe572,0x10486),(0xeda2,0xb059,0xa678,0),(0xbd9f,0x7b32,0x70d0,0)],
    [(0xef33,0xedf1,0xedf0,0),(0xf347,0xcc8c,0xc64f,0xf8b8),(0xd575,0x9705,0x8d4c,0),(0xaa36,0x677b,0x5d62,0)],
    [(0xe375,0xe1f3,0xe1f1,0),(0xe84e,0xb399,0xab6c,0xeea3),(0xc082,0x817d,0x7801,0)],
    [(0xd972,0xcc90,0xca8f,0),(0xd856,0x9d30,0x9454,0),(0xaea5,0x6f86,0x6651,0)],
    [(0xd11d,0xb5c9,0xb1b2,0),(0xc4f6,0x8975,0x80d5,0)],
    [(0xca6e,0xa26d,0x9ca6,0),(0xb49f,0x7932,0x70da,0)],
    [(0xc55d,0x924d,0x8b2d,0)],
    [(0xbc29,0x847f,0x7cf9,0)]],?_⟩
  decide +kernel
lemma test25z2 : Willow.Trial 25 2 4 0 (Tundra.gate 25 2) := by
  refine ⟨0x278d0,0x13754,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12a3e,0xf6bd,0xee8d,0),(0xf709,0xbda1,0xb4c7,0),(0xcc36,0x8e53,0x850a,0),(0xa914,0x67d7,0x5e4a,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x11b67,0x11ad3,0x11ad3,0),(0x11d1e,0xf0f6,0xea44,0),(0xf28a,0xbb7a,0xb35d,0),(0xc999,0x8e7c,0x85ff,0),(0xa834,0x6a10,0x6157,0)],
    [(0,0,0,0),(0x10985,0x108a3,0x108a3,0),(0x10c0e,0x10782,0x106d2,0),(0x107f1,0xd47e,0xccfd,0),(0xdbf2,0xa411,0x9c20,0),(0xb7ba,0x7c83,0x744a,0),(0x9ab9,0x5d0b,0x54a6,0)],
    [(0,0,0,0),(0xfb42,0xfa12,0xfa11,0x10300),(0xfe9a,0xea8e,0xe7a6,0),(0xefbe,0xbb38,0xb3d5,0),(0xc89c,0x906c,0x88b5,0),(0xa8e6,0x6dfa,0x660d,0)],
    [(0,0,0,0),(0xeed8,0xed59,0xed57,0xf848),(0xf2fb,0xd17e,0xccd3,0),(0xdae4,0xa5d6,0x9ea3,0),(0xb863,0x8051,0x78de,0),(0x9cfe,0x62b4,0x5b18,0)],
    [(0,0,0,0),(0xe437,0xe269,0xe266,0xef4d),(0xe922,0xbc12,0xb606,0),(0xc93b,0x941a,0x8d21,0),(0xab27,0x738e,0x6c65,0)],
    [(0,0,0,0),(0xdb54,0xd002,0xce7f,0xe808),(0xdb77,0xa95f,0xa2e2,0),(0xbaa0,0x85ce,0x7f18,0),(0xa0cd,0x69fc,0x6322,0)],
    [(0,0,0,0),(0xd422,0xbcbd,0xb9bc,0xe272),(0xcb73,0x997c,0x933a,0),(0xaef6,0x7ac6,0x7459,0)],
    [(0,0,0,0),(0xce99,0xacca,0xa89a,0),(0xbe70,0x8cf3,0x86f3,0),(0xa627,0x72e0,0x6cbf,0)],
    [(0,0,0,0),(0xcab3,0xa001,0x9ae7,0),(0xb455,0x839e,0x7de4,0)],
    [(0xbfb2,0xb1a4,0xaffa,0),(0xc3d2,0x95bd,0x9069,0),(0xad0e,0x7d5e,0x77ed,0)],
    [(0xbe3c,0xa6ba,0xa40b,0),(0xbb43,0x8e13,0x8903,0)],
    [(0xbe59,0x9ecb,0x9b50,0),(0xb584,0x8975,0x84ab,0)],
    [(0xc009,0x99bf,0x95aa,0)],
    [(0xbf8f,0x9725,0x92f9,0)]],?_⟩
  decide +kernel
lemma test25z3 : Willow.Trial 25 3 7 37 (Tundra.gate 25 3) := by
  refine ⟨0x2a3c8,0x137b8,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x134dc,0x10538,0xfeb7,0),(0x10abc,0xd70c,0xd026,0),(0xe8a8,0xb1ef,0xaac7,0),(0xce0c,0x951f,0x8dcc,0),(0xba78,0x8002,0x7895,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11f16,0x11e66,0x11e66,0),(0x120d6,0xfc11,0xf752,0),(0x10332,0xd1db,0xcba0,0),(0xe318,0xaf17,0xa8a5,0),(0xca52,0x9465,0x8dce,0),(0xb879,0x813b,0x7a8f,0)],
    [(0,0,0,0),(0,0,0,0),(0x10e34,0x10d28,0x10d27,0),(0x110ca,0x10d40,0x10ccc,0),(0x1128d,0xe406,0xde42,0),(0xef97,0xbe29,0xb827,0),(0xd424,0xa095,0x9a69,0),(0xbfbe,0x8ab1,0x846b,0),(0xb212,0x7c10,0x75ba,0)],
    [(0,0,0,0),(0xfd97,0xfc2e,0xfc2c,0x108bd),(0x100fe,0xff95,0xff94,0),(0x10467,0xf3f5,0xf1f3,0),(0xfd72,0xceaa,0xc916,0),(0xdf3f,0xae21,0xa85d,0),(0xc842,0x9576,0x8f94,0),(0xb819,0x842e,0x7e3a,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xebac,0xbd0f,0xb7b3,0),(0xd208,0xa18e,0x9c0f,0),(0xbf58,0x8d95,0x8801,0),(0xb350,0x80c1,0x7b20,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xc7d4,0x9847,0x9311,0),(0xb953,0x88d4,0x838e,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xb624,0x871c,0x8225,0)]],?_⟩
  decide +kernel
lemma test24z1 : Willow.Trial 24 1 3 0 (Tundra.gate 24 1) := by
  refine ⟨0x278d0,0x14244,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12f8b,0xf2c3,0xe746,0),(0xf10c,0xabaf,0x9f14,0),(0xbc37,0x706a,0x6321,0)],
    [],
    [(0,0,0,0),(0x12150,0x120c5,0x120c5,0),(0x1232b,0xef1c,0xe5ae,0),(0xeed4,0xac5c,0xa0c4,0),(0xbbf0,0x7391,0x675e,0)],
    [(0x10d78,0x10ca6,0x10ca5,0),(0x11036,0x10bb4,0x10ae2,0),(0x10ad1,0xcd60,0xc2b1,0),(0xd44f,0x9056,0x84ea,0),(0xa6b5,0x5ddb,0x51fe,0)],
    [(0xfd8f,0xfc76,0xfc75,0),(0x1012c,0xe9b2,0xe59c,0x10620),(0xee69,0xaf0e,0xa472,0),(0xbd62,0x789b,0x6d74,0)],
    [(0xefa9,0xee49,0xee47,0),(0xf41f,0xcc1b,0xc56b,0xfa19),(0xd5b8,0x9534,0x8aca,0),(0xa9de,0x64dd,0x5a0c,0)],
    [(0xe3b3,0xe20d,0xe20a,0),(0xe901,0xb2a2,0xa9e5,0xeff4),(0xc08b,0x7f7f,0x755c,0)],
    [(0xd9a0,0xcc3e,0xca17,0),(0xd8de,0x9bf4,0x9284,0),(0xaeb7,0x6dab,0x63dc,0)],
    [(0xd163,0xb529,0xb0ca,0),(0xc569,0x8838,0x7f0e,0)],
    [(0xcaf1,0xa1ca,0x9ba7,0),(0xb540,0x7842,0x6f6a,0)],
    [(0xc643,0x91ee,0x8a67,0)],
    [(0xbd7e,0x849f,0x7cb5,0)]],?_⟩
  decide +kernel
lemma test24z2 : Willow.Trial 24 2 4 0 (Tundra.gate 24 2) := by
  refine ⟨0x278d0,0x13ba0,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12e07,0xf93f,0xf088,0),(0xf97a,0xbe6a,0xb4f6,0),(0xce10,0x8e4d,0x8461,0),(0xab03,0x67cb,0x5d95,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x11e27,0x11d86,0x11d85,0),(0x1200a,0xf2db,0xebc2,0),(0xf488,0xbc01,0xb364,0),(0xcb31,0x8e73,0x856d,0),(0xaa0b,0x6a34,0x60ee,0)],
    [(0,0,0,0),(0x10b70,0x10a7a,0x10a79,0),(0x10e3a,0x109cd,0x1091c,0),(0x10a31,0xd581,0xcd8f,0),(0xdd8a,0xa439,0x9bce,0),(0xb957,0x7c97,0x73e0,0),(0x9cf6,0x5dbb,0x54d5,0)],
    [(0,0,0,0),(0xfcb5,0xfb68,0xfb67,0x1053a),(0x10060,0xebea,0xe8da,0),(0xf174,0xbbb1,0xb3e5,0),(0xca1b,0x908e,0x8867,0),(0xaacd,0x6e7b,0x661b,0)],
    [(0,0,0,0),(0xefff,0xee5c,0xee59,0xfa61),(0xf488,0xd249,0xcd5e,0),(0xdc61,0xa625,0x9e8f,0),(0xba0f,0x80bf,0x78e6,0),(0x9f72,0x63eb,0x5be8,0)],
    [(0,0,0,0),(0xe53e,0xe344,0xe341,0xf16f),(0xeaa2,0xbca5,0xb64b,0),(0xcac8,0x9493,0x8d41,0),(0xad45,0x7495,0x6d11,0)],
    [(0,0,0,0),(0xdc63,0xd0cb,0xcf34,0xea5e),(0xdd01,0xaa01,0xa338,0),(0xbc82,0x86bf,0x7fbb,0),(0xa39e,0x6be2,0x64b8,0)],
    [(0,0,0,0),(0xd563,0xbd83,0xba5f,0xe525),(0xcd34,0x9a76,0x93f1,0),(0xb171,0x7c7a,0x75c9,0)],
    [(0,0,0,0),(0xd033,0xadda,0xa97f,0),(0xc0ae,0x8e91,0x8857,0),(0xa97b,0x759e,0x6f42,0)],
    [(0xc416,0xc0c2,0xc06e,0),(0xcccd,0xa1a1,0x9c5b,0),(0xb752,0x8628,0x803e,0)],
    [(0xc19b,0xb351,0xb197,0),(0xc693,0x982e,0x92b4,0),(0xb10b,0x811a,0x7b82,0)],
    [(0xc0dd,0xa924,0xa661,0),(0xbeea,0x919a,0x8c6d,0)],
    [(0xc1d9,0xa234,0x9ea7,0),(0xba52,0x8e56,0x8978,0)],
    [(0xc48e,0x9e69,0x9a48,0)],
    [(0xc556,0x9d52,0x9922,0)]],?_⟩
  decide +kernel
lemma test24z3 : Willow.Trial 24 3 8 20 (Tundra.gate 24 3) := by
  refine ⟨0x2a3c8,0x13d30,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x13a34,0x10a05,0x1033f,0),(0x10f97,0xdb2f,0xd3fc,0),(0xedc1,0xb640,0xaec5,0),(0xd412,0x9a5d,0x92b5,0),(0xc20f,0x86e3,0x7f20,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12310,0x12250,0x1224f,0),(0x124fe,0xffea,0xfb01,0x12b89),(0x10742,0xd563,0xceed,0),(0xe79b,0xb30a,0xac5a,0),(0xcff1,0x997c,0x92a6,0),(0xbfd4,0x8825,0x813a,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd8f2,0xa4f7,0x9e96,0),(0xc60f,0x90a8,0x8a2c,0),(0xba84,0x8447,0x7dbd,0)]],?_⟩
  decide +kernel
end Reed
end
end Packet617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
namespace Birch
variable {C L F : Finset V} {B m n K D p q u : ℕ}
lemma card_sum {T : Type} {P : Finset T} {U : V → Finset T}
    (sub : ∀ i ∈ X,U i ⊆ P)
    (sep : ∀ i ∈ X,∀ j ∈ X,i ≠ j → ∀ c ∈ U i, c ∈ U j → ∀ d ∈ U i,d ∈ U j → c=d) :
    (∑ i ∈ X,(U i).card*((U i).card-1)) ≤ P.card*(P.card-1) := by
  classical
  have dis : Set.PairwiseDisjoint (↑X:Set V) (fun i => (U i).offDiag) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro e ei ej
    obtain ⟨a,b,c⟩ := mem_offDiag.mp ei
    obtain ⟨d,f,_⟩ := mem_offDiag.mp ej
    exact c (sep i hi j hj ne _ a d _ b f)
  have le : X.biUnion (fun i => (U i).offDiag) ⊆ P.offDiag := by
    intro e he
    obtain ⟨i,hi,k⟩ := mem_biUnion.mp he
    exact offDiag_mono (sub i hi) k
  have h := card_le_card le
  rw [card_biUnion dis] at h
  simpa only [Nat.mul_sub_left_distrib,mul_one,offDiag_card] using h
lemma pair_cover (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (n : C.card+1=r) (out : x ∉ C) (dj : Disjoint C X) (abs : x ∉ X) :
    (∑ i ∈ X,(deg G C i-1)*(deg G C i-2)) ≤
      (C.card-deg G C x)*((C.card-deg G C x)-1) := by
  obtain ⟨color,c,no,rfl⟩ := pal.realized
  let A := univ.erase c
  let W := fun i => A.filter (fun k => deg (targetGraph color k) C i=0)
  let G := targetGraph color c
  have size : A.card=C.card := by
    simp only [A,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have ext (i : V) (ni : i ∉ C) : deg G C i ≤ (W i).card := by
    have b : Disjoint C ({i}:Finset V) := by simp [ni]
    have f := others_cnt color c b
    simp only [cnt,sum_singleton] at f
    have l : (A\W i).card ≤ ∑ k ∈ A\W i,deg (targetGraph color k) C i := by
      rw [← mul_one (A\W i).card,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro k hk
      obtain ⟨v,w⟩ := mem_sdiff.mp hk
      exact Nat.one_le_iff_ne_zero.mpr fun h => w (mem_filter.mpr ⟨v,h⟩)
    have m := l.trans (sum_le_sum_of_subset (show A\W i ⊆ A from sdiff_subset))
    have g := card_sdiff_add_card_eq_card (show W i ⊆ A from filter_subset ..)
    have w := deg_compl G ni
    change (∑ k ∈ A,deg (targetGraph color k) C i) = deg Gᶜ C i at f
    omega
  have unique (i j : V) (a b : Fin r)
      (h : (targetGraph color a).Adj i j) (k : (targetGraph color b).Adj i j) : a=b := by
    obtain ⟨_,u⟩ := h
    obtain ⟨_,v⟩ := k
    exact u.symm.trans v
  have edge (i : V) (ni : i ∉ C) (j : V) (nj : j ∉ C) (ne : i ≠ j)
      (k : Fin r) (hi : k ∈ W i) (hj : k ∈ W j) : (targetGraph color k).Adj i j := by
    let F := targetGraph color k
    have nk : k ≠ c := (mem_erase.mp (mem_filter.mp hi).1).1
    have cc : F.IsIndepSet (↑C:Set V) := fun a ha b hb d link =>
      nk (unique _ _ _ _ link (cl _ ha _ hb d))
    have free (l : V) (hl : k ∈ W l) : ∀ t ∈ C,¬F.Adj l t := by
      intro t ht u
      have g : 0 < deg F C l := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,u⟩⟩
      exact g.ne' (mem_filter.mp hl).2
    by_contra h
    have cap := (palette_of_no color k pal.hr no).cap (insert i (insert j C)) _
      (Subset.refl _) (indep_insert (indep_insert cc (free j hj)) (fun t ht => by
        rcases mem_insert.mp ht with rfl|ht
        · exact h
        exact free i hi _ ht))
    rw [card_insert_of_notMem (by simp [ne,ni]),card_insert_of_notMem nj] at cap
    omega
  let D i := W i \ W x
  have l (i) (hi : i ∈ X) : deg G C i-1 ≤ (D i).card := by
    have u : (W i ∩ W x).card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      have v := disjoint_right.mp dj hi
      have e : i ≠ x := fun g => abs (g ▸ hi)
      exact unique i x _ _
        (edge _ v _ out e _ (mem_inter.mp hy).1 (mem_inter.mp hy).2)
        (edge _ v _ out e _ (mem_inter.mp hz).1 (mem_inter.mp hz).2)
    have t := card_sdiff_add_card_inter (W i) (W x)
    have a := ext i (disjoint_right.mp dj hi)
    unfold D
    omega
  have t := card_sum (P:=A\W x) (X:=X) (U:=D) (fun _ _ =>
    sdiff_subset_sdiff (filter_subset ..) (Subset.refl _)) (by
      intro i hi j hj ne a ai aj b bi bj
      have g := edge _ (disjoint_right.mp dj hi) _ (disjoint_right.mp dj hj) ne
      exact unique i j _ _ (g _ (mem_sdiff.mp ai).1 (mem_sdiff.mp aj).1)
        (g _ (mem_sdiff.mp bi).1 (mem_sdiff.mp bj).1))
  refine le_trans (sum_le_sum fun i hi => Nat.mul_le_mul (l i hi) (show deg G C i-2 ≤ (D i).card-1 by
    have := l i hi;omega)) (le_trans t ?_)
  have h := ext _ out
  unfold G at h
  have q := card_sdiff_add_card_eq_card (show W x ⊆ A from filter_subset ..)
  apply Nat.mul_le_mul <;> omega
lemma affine (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (n : C.card+1=r) (lc : L ⊆ C) (hi : x ∈ X\C)
    (size : ∀ j ∈ L,(block G X j\C).card=K)
    (floor : ∀ j ∈ L,s ≤ cnt G (block G X j\C) C)
    (ok : ∀ t ≤ C.card,(p*t-q)*t ≤ u*(t-1)*(t-2)) :
    L.card*(p*s-q*K) ≤ u*(C.card-deg G C x)*((C.card-deg G C x)-1)+
      min L.card (deg G C x)*(p*deg G C x-q) := by
  let R := X\C
  let w i := p*deg G C i-q
  have row (j : V) (hj : j ∈ L) : p*s-q*K ≤ ∑ i ∈ block G X j\C,w i := by
    apply Nat.sub_le_iff_le_add.mpr
    have a := Nat.mul_le_mul_left p (floor j hj)
    apply a.trans
    rw [cnt,mul_sum,← size j hj,Nat.mul_comm q,← smul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    unfold w
    omega
  have equal (j : V) (hj : j ∈ L) : block G X j\C = R.filter (G.Adj j) := by
    ext i
    simp only [block,mem_sdiff,mem_insert,mem_filter,R]
    constructor
    · rintro ⟨e|⟨a,b⟩,g⟩
      · exact False.elim (g (e ▸ lc hj))
      exact ⟨⟨a,g⟩,b⟩
    rintro ⟨⟨a,g⟩,b⟩
    exact ⟨Or.inr ⟨a,b⟩,g⟩
  have sum : L.card*(p*s-q*K) ≤ ∑ i ∈ R,deg G L i*w i := by
    rw [← smul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum row) ?_
    rw [sum_congr rfl (fun j hj => by rw [equal j hj,sum_filter]),sum_comm]
    apply sum_le_sum
    intro i _
    rw [deg,← smul_eq_mul,← sum_const,sum_filter]
    exact le_of_eq (sum_congr rfl fun j _ => by simp only [adj_comm (G:=G) (v:=j)])
  have l (i : V) : deg G L i ≤ min L.card (deg G C i) := by
    exact le_min (card_filter_le ..) (card_le_card (filter_subset_filter _ lc))
  have b := pair_cover (X:=R.erase x) pal cl n (mem_sdiff.mp hi).2
    (disjoint_sdiff_self_right.mono_right (erase_subset ..)) (notMem_erase _ _)
  rw [← add_sum_erase R _ hi,add_comm] at sum
  apply sum.trans
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ (l _))
  refine le_trans ?_ (show u*((∑ i ∈ R.erase x,(deg G C i-1)*(deg G C i-2))) ≤ _
    from (Nat.mul_le_mul_left u b).trans_eq (mul_assoc ..).symm)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right (w i) (le_trans (l i) (min_le_right ..))).trans
    ((Nat.mul_comm _ _).le.trans (ok _ (card_filter_le ..)))
end Birch
end
end Local617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Willow
open Local617 Quartz Gem
variable {N : SimpleGraph V} {Z H I : ℕ} {pay : Gate}
theorem rich_cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (ok : Trial r Z H I pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    Local N X (block N X x) r Z I → ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I := by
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
  refine ⟨low D Y,⟨(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩,?_⟩
  exact wc.imp_right ((sum_le_sum_of_subset_of_nonneg (show low D Y ⊆ Y from filter_subset ..)
    (fun i hi _ => excess_nn P.mi i (sub hi))).trans_lt ·)
lemma rich_clump [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (pa : Z+3 ≤ a) (ok : Trial r Z H I pay) (ch : choice r Z I)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I := by
  rw [choice,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ch
  rcases ch with u|v
  · exact rich_cluster P za ok hx ny (Or.inl u)
  have ar := P.core.hi
  have t := v a (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at t
  obtain ⟨i,hi,j,l⟩ := select P.core P.mi
    ((t.resolve_left pa.not_gt).resolve_left za.not_ge)
  exact rich_cluster P za ok hi j l
end Willow
namespace Maple
open Local617 Quartz Gem Cedar
variable {N : SimpleGraph V} {Z H I m n T d E S : ℕ} {pay : Gate} {i : V}
def Economy (r Z I H S T d E : ℕ) : Prop :=
  H ≤ d ∧ d < r-1 ∧ d+T=r-1 ∧ (I=0 ∨ E<I) ∧
    T+Z ≤ S ∧ S ≤ (Z+1)*T ∧ 2*S ≤ 2*(r-1)+Z*(Z+1) ∧
    (d ≤ E ∨ 2*S ≤ 2*d+(Z+1)*(Z+2)) ∧
    ∀ n, n ≤ max 1 (r-1-E) → ∀ p q u : ℕ,
      (∀ t ≤ r-1,(p*t-q)*t ≤ u*(t-1)*(t-2)) →
      n*(p*S-q*(Z+1)) ≤ u*d*(d-1)+min n T*(p*T-q)
lemma orbit_sum (O : Orbit N X C Y F r Z H) : cnt N F C + miss N C F=(r-1)*(Z+1) := by
  rw [cnt,miss,← sum_add_distrib,← O.count,mul_comm,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro i hi
  rw [show Gem.holes N C i = deg Nᶜ C i from Pool.card_holes ..,
    deg_compl N (disjoint_left.mp O.sides hi)]
  have := O.size
  omega
lemma tax_eq (P : Pivot N X r Z H a δ pay) (A : Cluster N X C r Z) :
    ↑(∑ j ∈ C,Willow.tax N X r Z j) = ∑ j ∈ C,excess N X r Z j := by
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  rw [Willow.tax,excess,Nat.cast_sub (P.mi j (A.sub hj))]
  push_cast
  rfl
theorem harvest (P : Pivot N X r Z H a δ pay) (A : Cluster N X C r Z)
    (cheap : Willow.Local N X C r Z I) :
    ∃ Y F i S T d,∃ E : ℕ,Best N X C Y F r Z H ∧ Stop (fromGraph N) Y (excess N X r Z) δ Z pay ∧
      i ∈ F ∧ Gem.holes N C i=d ∧ (∀ j ∈ F,d ≤ Gem.holes N C j) ∧
      (E:ℝ) = ∑ j ∈ C,excess N X r Z j ∧ S = cnt N F C ∧ Economy r Z I H S T d E := by
  let L := C.filter fun j => (block N X j).card=r+Z
  have h : L.Nonempty := by
    obtain ⟨j,hj,v⟩ := A.witness
    exact ⟨j,mem_filter.mpr ⟨hj,v⟩⟩
  obtain ⟨i,hi,top⟩ := L.exists_max_image (fun j => miss N C (block N X j\C)) h
  obtain ⟨ic,s⟩ := mem_filter.mp hi
  have O := orbit P A ic s
  have best : Best N X C (block N X i) (block N X i\C) r Z H := by
    refine ⟨O,?_⟩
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

  let F := block N X i\C
  let E := ∑ j ∈ C,Willow.tax N X r Z j
  have count : F.card = Z+1 := O.count
  have sz := O.size
  have sum := orbit_sum O
  have e : (E:ℝ) = ∑ j ∈ C,excess N X r Z j := tax_eq P A
  obtain ⟨x,hx,minx⟩ := F.exists_min_image (Gem.holes N C) (card_pos.mp (by omega))
  have f (j) (hj : j ∈ F) : deg N C j + Gem.holes N C j=C.card := by
    rw [show Gem.holes N C j=deg Nᶜ C j from Pool.card_holes ..,
      deg_compl N (disjoint_left.mp O.sides hj)]
  have h := f x hx
  refine ⟨_,_,x,_,deg N C x,_,E,best,P.stop _ (A.sub ic) s,hx,rfl,minx,e,rfl,
    O.small _ hx,by have := O.large _ hx; omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · exact cheap.imp_right (fun w => Nat.cast_lt.mp (e.trans_lt w))
  · change _ ≤ ∑ j ∈ F,deg N C j
    rw [← add_sum_erase F _ hx]
    apply Nat.add_le_add_left
    have p : Z=(F.erase x).card := by have := card_erase_add_one hx; omega
    rw [p,← mul_one (F.erase x).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    have g := (mem_erase.mp hj).2
    have := f j g
    have := O.large _ g
    omega
  · rw [← O.count,← smul_eq_mul,← sum_const,cnt]
    apply sum_le_sum
    intro j hj
    have := f j hj
    have := minx j hj
    omega
  · have g := O.amount
    unfold miss at sum
    linarith only [g,sum]
  · rcases best.gain _ hx with a|a
    · exact Or.inl (Nat.cast_le.mp (a.trans_eq e.symm))
    right
    linarith only [sum,a]
  intro n hn p q u ok
  have lc : L ⊆ C := filter_subset ..
  have ea : (C\L).card ≤ E := by
    refine le_trans ?_ (sum_le_sum_of_subset (f:=Willow.tax N X r Z) (show C\L ⊆ C from sdiff_subset))
    rw [← mul_one (C\L).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨c,l⟩ := mem_sdiff.mp hj
    have ne : (block N X j).card ≠ r+Z := fun z => l (mem_filter.mpr ⟨c,z⟩)
    rw [block_card] at ne
    have := P.mi _ (A.sub c)
    unfold Willow.tax
    omega
  have nl : n ≤ L.card := by
    have := card_sdiff_add_card_eq_card lc
    have := card_pos.mpr (show L.Nonempty from ⟨i,hi⟩)
    omega
  obtain ⟨R,rl,rr⟩ := L.exists_subset_card_eq nl
  have aux (j) (hj : j ∈ R) := orbit P A (lc (rl hj)) (mem_filter.mp (rl hj)).2
  rw [← rr,← show C.card-deg N C x=Gem.holes N C x by omega]
  apply Birch.affine P.core.pal (fun i hi j hj ne => (A.cl _ hi _ hj).resolve_left ne)
    A.size (rl.trans lc) (mem_sdiff.mpr ⟨O.sub (O.sf hx),disjoint_left.mp O.sides hx⟩)
    (fun j hj => (aux j hj).count) _ (by rw [show C.card=r-1 by omega]; exact ok)
  intro j hj
  have := orbit_sum (aux j hj)
  have := top j (rl hj)
  omega
def Offer (r Z H S d E : ℕ) (pay : Gate) : Prop :=
  ∀ {V : Type} [Fintype V] {N : SimpleGraph V} {X C Y F : Finset V}
    {a : ℕ} {δ : ℝ} {i : V},
    Pivot N X r Z H a δ pay → Orbit N X C Y F r Z H →
    Stop (fromGraph N) Y (excess N X r Z) δ Z pay →
    i ∈ F → Gem.holes N C i=d → (∀ j ∈ F,d ≤ Gem.holes N C j) →
    (E:ℝ) = ∑ j ∈ C,excess N X r Z j → S = cnt N F C → False
variable {L M e : ℕ}
lemma afford (l : L ≤ d) (ms : M+S ≤ (r-1)*(Z+1)) (le : e ≤ E)
    (ok : Elm.Flat r Z H L M e pay) : Offer r Z H S d E pay := by
  intro V _ N X C Y F a δ i P O s _ _ lo fund sum
  have h := orbit_sum O
  exact Elm.flat P O s (fun j hj => l.trans (lo j hj)) (by omega)
    ((Nat.cast_le.mpr le).trans_eq fund) ok
lemma spear (le : e ≤ E) (ok : Elm.Single r Z H d e pay) :
    Offer r Z H S d E pay := by
  intro V _ N X C Y F a δ i P O s hi eq _ fund _
  exact Elm.single P O s hi eq ((Nat.cast_le.mpr le).trans_eq fund) ok
def line (r Z n d m p q u : ℕ) : Bool :=
  (List.range r).all (fun t => decide ((p*t-q)*t ≤ u*(t-1)*(t-2))) &&
  decide (u*d*(d-1)+min n (r-1-d)*(p*(r-1-d)-q) < n*(p*(m+1)-q*(Z+1)))
lemma crop {p q u : ℕ} (b : Economy r Z I H S T d E)
    (l : n ≤ max 1 (r-1-E)) (v : line r Z n d m p q u) : S ≤ m := by
  rw [line,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at v
  obtain ⟨_,f,h,_,_,_,_,_,bound⟩ := b
  rw [show r-1-d=T by omega] at v
  have g := bound n l p q u (fun t ht => of_decide_eq_true (v.1 _ (List.mem_range.mpr (by omega))))
  by_contra! z
  exact v.2.not_ge ((Nat.mul_le_mul_left n (Nat.sub_le_sub_right (Nat.mul_le_mul_left p z) _)).trans g)
def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H I : ℕ, (H ≤ 3 ∨ Bloom.test r Z H) ∧ Willow.Trial r Z H I pay ∧ Willow.choice r Z I ∧
    (Elm.Close r Z H pay ∨ ∀ S T d E, Economy r Z I H S T d E → Offer r Z H S d E pay)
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
  obtain ⟨C,h,l⟩ := Willow.rich_clump P za pa v g hx ny
  obtain ⟨Y,F,i,S,T,d,E,o,s,hi,di,lo,b,t,e⟩ := harvest P h l
  rcases c with c|c
  · exact c P o s
  exact c S T d E e P o.toOrbit s hi di lo b t
open Elm (old basic twins)
lemma plan34 (p : 1 ≤ Z) (q : Z*(Z+3) < 34) : Plan 34 Z (Tundra.gate 34 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test34z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x124f8) (m:=0xb77) (n:=505) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test34z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xac2) (n:=478) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test34z3,by decide +kernel,?_⟩
    left
    exact basic (M:=93) (by decide) ⟨0x11796,0xdf37,0x9ce,464,0x2a2240,by decide +kernel⟩
  · refine ⟨15,0,Or.inr (by decide +kernel),Reed.test34z4,by decide +kernel,?_⟩
    left
    exact basic (M:=122) (by decide) ⟨0x11a59,0x8236,0x8b8,287,0x340889,by decide +kernel⟩
lemma plan33 (p : 1 ≤ Z) (q : Z*(Z+3) < 33) : Plan 33 Z (Tundra.gate 33 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test33z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x124f8) (m:=0xbd0) (n:=522) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test33z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xb01) (n:=502) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test33z3,by decide +kernel,?_⟩
    left
    exact basic (M:=90) (by decide) ⟨0x119ba,0xdf37,0x993,522,0x28ef36,by decide +kernel⟩
  · refine ⟨16,0,Or.inr (by decide +kernel),Reed.test33z4,by decide +kernel,?_⟩
    left
    exact basic (M:=118) (by decide) ⟨0x11d14,0x7a12,0x76b,384,0x32d995,by decide +kernel⟩
lemma plan32 (p : 1 ≤ Z) (q : Z*(Z+3) < 32) : Plan 32 Z (Tundra.gate 32 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test32z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x124f8) (m:=0xc2e) (n:=540) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test32z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xb31) (n:=535) (by decide +kernel)
  · refine ⟨8,0,Or.inr (by decide +kernel),Reed.test32z3,by decide +kernel,?_⟩
    left
    exact basic (M:=87) (by decide) ⟨0x11c15,0xc350,0xa0d,473,0x27bcb9,by decide +kernel⟩
  · refine ⟨15,12,Or.inr (by decide +kernel),Reed.test32z4,by decide +kernel,?_⟩
    left
    exact twins (M:=114) (m:=117) (by decide) (by decide)
      ⟨0x10a6c,0x8236,0x919,325,0x51bdc4,by decide +kernel⟩
      ⟨0x1201d,0x8236,0x9ae,301,0x31aca7,by decide +kernel⟩
lemma plan31 (p : 1 ≤ Z) (q : Z*(Z+3) < 31) : Plan 31 Z (Tundra.gate 31 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test31z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x124f8) (m:=0xc92) (n:=560) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test31z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xb45) (n:=578) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test31z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 9 ≤ d
    · exact afford (e:=0) (L:=9) (M:=84) (by omega) (by omega) (by omega) ⟨0x11eb0,0xad9d,0xa42,454,0x268ad6,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 20
      · have red := crop (m:=34) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=7) (M:=86) (by omega) (by omega) (by omega) ⟨0x11eb0,0xdf37,0xa89,548,0x268ad6,by decide +kernel⟩
      exact afford (e:=21) (L:=7) (M:=84) (by omega) (by omega) (by omega) ⟨0x10b20,0xdf37,0xa94,533,0x41d84a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 21
      · have red := crop (m:=35) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=8) (M:=85) (by omega) (by omega) (by omega) ⟨0x11eb0,0xc350,0xa7a,491,0x268ad6,by decide +kernel⟩
      exact afford (e:=22) (L:=8) (M:=84) (by omega) (by omega) (by omega) ⟨0x10683,0xc350,0xa94,497,0x48583e,by decide +kernel⟩
  · refine ⟨14,12,Or.inr (by decide +kernel),Reed.test31z4,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 23 ≤ d
    · exact afford (e:=0) (L:=23) (M:=115) (by omega) (by omega) (by omega) ⟨0x1237e,0x54ec,0xad9,132,0x30828c,by decide +kernel⟩
    interval_cases d
    · exact afford (e:=0) (L:=14) (M:=121) (by omega) (by omega) (by omega) ⟨0x1237e,0x8b83,0xd90,248,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=15) (M:=120) (by omega) (by omega) (by omega) ⟨0x1237e,0x8236,0xd05,239,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=16) (M:=119) (by omega) (by omega) (by omega) ⟨0x1237e,0x7a12,0xc85,232,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=17) (M:=118) (by omega) (by omega) (by omega) ⟨0x1237e,0x72e4,0xc0e,227,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=18) (M:=117) (by omega) (by omega) (by omega) ⟨0x1237e,0x6c82,0xba0,223,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=19) (M:=116) (by omega) (by omega) (by omega) ⟨0x1237e,0x66cc,0xb39,216,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=20) (M:=115) (by omega) (by omega) (by omega) ⟨0x1237e,0x61a8,0xad9,213,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=21) (M:=114) (by omega) (by omega) (by omega) ⟨0x1237e,0x5d02,0xa80,219,0x30828c,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=36) (n:=22) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=22) (M:=114) (by omega) (by omega) (by omega) ⟨0x1237e,0x58c8,0xa80,189,0x30828c,by decide +kernel⟩
      exact afford (e:=9) (L:=22) (M:=113) (by omega) (by omega) (by omega) ⟨0x1131d,0x58c8,0xa2c,190,0x46ec04,by decide +kernel⟩
lemma plan30 (p : 1 ≤ Z) (q : Z*(Z+3) < 30) : Plan 30 Z (Tundra.gate 30 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test30z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x126ec) (m:=0xcfd) (n:=587) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test30z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xae7) (n:=648) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test30z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 10 ≤ d
    · exact afford (e:=0) (L:=10) (M:=81) (by omega) (by omega) (by omega) ⟨0x12195,0x9c40,0xa07,474,0x2559c9,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 17
      · have red := crop (m:=32) (n:=12) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=7) (M:=84) (by omega) (by omega) (by omega) ⟨0x12195,0xdf37,0xb09,565,0x2559c9,by decide +kernel⟩
      exact afford (e:=18) (L:=7) (M:=81) (by omega) (by omega) (by omega) ⟨0x10f5c,0xdf37,0xad0,552,0x3ce51a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 18
      · have red := crop (m:=33) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=8) (M:=83) (by omega) (by omega) (by omega) ⟨0x12195,0xc350,0xae1,514,0x2559c9,by decide +kernel⟩
      exact afford (e:=19) (L:=8) (M:=81) (by omega) (by omega) (by omega) ⟨0x10ae6,0xc350,0xadc,508,0x42b502,by decide +kernel⟩
    · by_cases cost0 : E ≤ 18
      · have red := crop (m:=34) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=9) (M:=82) (by omega) (by omega) (by omega) ⟨0x12195,0xad9d,0xa90,483,0x2559c9,by decide +kernel⟩
      exact afford (e:=19) (L:=9) (M:=81) (by omega) (by omega) (by omega) ⟨0x10835,0xad9d,0xadc,473,0x463a2e,by decide +kernel⟩
  · refine ⟨13,12,Or.inr (by decide +kernel),Reed.test30z4,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 23 ≤ d
    · exact afford (e:=0) (L:=23) (M:=115) (by omega) (by omega) (by omega) ⟨0x12748,0x54ec,0xcee,143,0x2f5bb0,by decide +kernel⟩
    interval_cases d
    · exact afford (e:=0) (L:=13) (M:=117) (by omega) (by omega) (by omega) ⟨0x12748,0x963e,0xe0e,252,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=14) (M:=116) (by omega) (by omega) (by omega) ⟨0x12748,0x8b83,0xd78,246,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=15) (M:=115) (by omega) (by omega) (by omega) ⟨0x12748,0x8236,0xcee,243,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=16) (M:=114) (by omega) (by omega) (by omega) ⟨0x12748,0x7a12,0xc6f,242,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=17) (M:=113) (by omega) (by omega) (by omega) ⟨0x12748,0x72e4,0xbf9,238,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=18) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x6c82,0xad8,286,0x2f5bb0,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=33) (n:=21) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=19) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x66cc,0xb3d,254,0x2f5bb0,by decide +kernel⟩
      exact afford (e:=9) (L:=19) (M:=111) (by omega) (by omega) (by omega) ⟨0x1166d,0x66cc,0xb25,211,0x44ac9a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · have red := crop (m:=33) (n:=22) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=20) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x61a8,0xb8a,224,0x2f5bb0,by decide +kernel⟩
      exact afford (e:=8) (L:=20) (M:=110) (by omega) (by omega) (by omega) ⟨0x11802,0x61a8,0xac6,188,0x42a9b9,by decide +kernel⟩
    · by_cases cost0 : E ≤ 6
      · have red := crop (m:=33) (n:=23) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=21) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x5d02,0xb8b,211,0x2f5bb0,by decide +kernel⟩
      exact afford (e:=7) (L:=21) (M:=109) (by omega) (by omega) (by omega) ⟨0x119af,0x5d02,0xa6d,164,0x4088a4,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=33) (n:=25) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=22) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x58c8,0xb8b,165,0x2f5bb0,by decide +kernel⟩
      exact afford (e:=5) (L:=22) (M:=110) (by omega) (by omega) (by omega) ⟨0x11d67,0x58c8,0xac6,142,0x3bd176,by decide +kernel⟩
lemma plan29 (p : 1 ≤ Z) (q : Z*(Z+3) < 29) : Plan 29 Z (Tundra.gate 29 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test29z1,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 5 ≤ d
    · exact afford (e:=0) (L:=5) (M:=27) (by omega) (by omega) (by omega) ⟨0x1296b,0x9c40,0xd6f,618,0x171cbd,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x127f8,0x6459,0x1818d,0x18e30b,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x1280c,0x506d,0x16cf8,0x18cac2,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test29z2,by decide +kernel,?_⟩
    left
    exact old (L:=7) (A:=0x124f8) (m:=0xc74) (n:=508) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test29z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 12 ≤ d
    · exact afford (e:=0) (L:=12) (M:=78) (by omega) (by omega) (by omega) ⟨0x124d0,0x8236,0x981,488,0x2429da,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 13
      · have red := crop (m:=30) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=7) (M:=82) (by omega) (by omega) (by omega) ⟨0x124d0,0xdf37,0xb7d,589,0x2429da,by decide +kernel⟩
      by_cases cost14 : E ≤ 20
      · have red := crop (m:=33) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=14) (L:=7) (M:=79) (by omega) (by omega) (by omega) ⟨0x11553,0xdf37,0xab3,621,0x369dd7,by decide +kernel⟩
      exact afford (e:=21) (L:=7) (M:=78) (by omega) (by omega) (by omega) ⟨0x10dd1,0xdf37,0xaea,595,0x3fa493,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · have red := crop (m:=31) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=8) (M:=81) (by omega) (by omega) (by omega) ⟨0x124d0,0xc350,0xb36,544,0x2429da,by decide +kernel⟩
      exact afford (e:=16) (L:=8) (M:=78) (by omega) (by omega) (by omega) ⟨0x10ffb,0xc350,0xb29,519,0x3d0911,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · have red := crop (m:=32) (n:=12) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=9) (M:=80) (by omega) (by omega) (by omega) ⟨0x124d0,0xad9d,0xa94,531,0x2429da,by decide +kernel⟩
      exact afford (e:=17) (L:=9) (M:=78) (by omega) (by omega) (by omega) ⟨0x10c18,0xad9d,0xb29,485,0x41b860,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · have red := crop (m:=32) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=10) (M:=80) (by omega) (by omega) (by omega) ⟨0x124d0,0x9c40,0xba4,424,0x2429da,by decide +kernel⟩
      exact afford (e:=16) (L:=10) (M:=78) (by omega) (by omega) (by omega) ⟨0x10b89,0x9c40,0xb29,450,0x42644d,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · have red := crop (m:=33) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=11) (M:=79) (by omega) (by omega) (by omega) ⟨0x124d0,0x8e0c,0xaf1,431,0x2429da,by decide +kernel⟩
      exact afford (e:=16) (L:=11) (M:=78) (by omega) (by omega) (by omega) ⟨0x109ed,0x8e0c,0xb29,417,0x4456c5,by decide +kernel⟩
  · refine ⟨15,5,Or.inr (by decide +kernel),Reed.test29z4,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 22 ≤ d
    · exact afford (e:=0) (L:=22) (M:=110) (by omega) (by omega) (by omega) ⟨0x12b8b,0x58c8,0xcd5,101,0x2e3923,by decide +kernel⟩
    interval_cases d
    · exact afford (e:=0) (L:=15) (M:=110) (by omega) (by omega) (by omega) ⟨0x12b8b,0x8236,0x8da,469,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=27) (n:=24) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=16) (M:=113) (by omega) (by omega) (by omega) ⟨0x12b8b,0x7a12,0xe95,200,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=28) (n:=24) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=17) (M:=112) (by omega) (by omega) (by omega) ⟨0x12b8b,0x72e4,0xdf3,201,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=28) (n:=24) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=18) (M:=112) (by omega) (by omega) (by omega) ⟨0x12b8b,0x6c82,0xdf3,187,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=29) (n:=24) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=19) (M:=111) (by omega) (by omega) (by omega) ⟨0x12b8b,0x66cc,0xd5e,195,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=30) (n:=24) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=20) (M:=110) (by omega) (by omega) (by omega) ⟨0x12b8b,0x61a8,0xc7c,236,0x2e3923,by decide +kernel⟩
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=30) (n:=26) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=21) (M:=110) (by omega) (by omega) (by omega) ⟨0x12b8b,0x5d02,0xcd5,202,0x2e3923,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have red := crop (m:=31) (n:=25) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=3) (L:=21) (M:=109) (by omega) (by omega) (by omega) ⟨0x12528,0x5d02,0xc57,145,0x35a19a,by decide +kernel⟩
      have red := crop (m:=32) (n:=24) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
      exact afford (e:=4) (L:=21) (M:=108) (by omega) (by omega) (by omega) ⟨0x1230a,0x5d02,0xbe2,186,0x38187d,by decide +kernel⟩
lemma checked (hr : 29 ≤ r) (ur : r < 35) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (Tundra.gate r Z) := by
  interval_cases r
  · exact plan29 p q
  · exact plan30 p q
  · exact plan31 p q
  · exact plan32 p q
  · exact plan33 p q
  · exact plan34 p q
end Maple
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Ash
open Local617 Quartz Gem Sprig Maple Wall Flower
variable {N : SimpleGraph V} {Z H I m n T d E S b h U M : ℕ} {pay : Gate} {i : V}
structure Lines where
  x : ℕ
  dx : ℕ
  y : ℕ
  dy : ℕ
  z : ℕ
  dz : ℕ
def atRow (b f k m : ℕ) (l : Lines) : Bool :=
  let h := 0x186a0*k
  let t := b-f
  let u := l.x+l.dx*(k*t)-l.dx*m
  let r := h*b+(b*u-h)*f
  decide (f ≤ b ∧ l.dx*m ≤ l.x+l.dx*(k*t) ∧ h ≤ b*u ∧
    h*h*t+l.dy*m*r ≤ (l.y+l.dy*(k*t))*r ∧
    h*b*u+l.dz*m*r ≤ (l.z+l.dz*(k*t))*r)
def evalLine (k m v w t : ℕ) : ℝ :=
  (↑v+(w:ℝ)*((k:ℝ)*t-m))/(0x186a0*k)
lemma row_valid {f : ℕ} {l : Lines} (pb : 0 < (b:ℝ)) (pk : 0 < k)
    (test : atRow b f k m l) :
    let y := evalLine k m l.x l.dx (b-f)
    1/(b:ℝ) ≤ y ∧ 1-(f:ℝ)*Flower.fee b f y ≤ evalLine k m l.y l.dy (b-f) ∧
      Flower.fee b f y ≤ evalLine k m l.z l.dz (b-f) := by
  unfold atRow at test
  obtain ⟨fb,j,x,y,z⟩ := of_decide_eq_true test
  rify [j,x] at y z
  rify [j] at x
  intro u
  have a : 1/(b:ℝ) ≤ u := by
    unfold u evalLine
    rw [div_le_div_iff₀ pb (by positivity)]
    linarith only [x]
  have t : 0 < 1+(u-1/b)*(f:ℝ) := by
    have := sub_nonneg.mpr a
    positivity
  refine ⟨a,?_,?_⟩
  · rw [sub_le_comm,Flower.fee,← mul_div_assoc,le_div_iff₀ t]
    unfold u evalLine
    rw [Nat.cast_sub fb] at y ⊢
    field_simp
    linarith only [y]
  rw [Flower.fee,div_le_iff₀ t]
  unfold u evalLine
  field_simp
  linarith only [z]
lemma sum_valid (v e : ℕ) {t : V → ℕ} (z : F.card=k) (pk : 0 < k)
    (t₁ : ∑ i ∈ F,t i ≤ m) :
    (∑ i ∈ F,evalLine k m v e (t i)) ≤ unit v := by
  simp only [evalLine,← sum_div,sum_add_distrib,← mul_sum,sum_sub_distrib,
    sum_const,nsmul_eq_mul,z,← Nat.cast_sum]
  rw [div_le_iff₀ (by positivity),unit]
  have g := Nat.cast_le (α:=ℝ) |>.mpr t₁
  linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ (e:ℝ)*k by positivity)]
def depth (G : Web V) (C : Finset V) (i : V) := (Pool.holes G C i).card
lemma piece {l : Lines} (G : Web V) (C : Finset V) (pb : 0 < (C.card:ℝ))
    (z : F.card=k) (pk : 0 < k) (s : (∑ i ∈ F,(C.card-depth G C i)) ≤ m)
    (ok : ∀ i ∈ F,atRow C.card (depth G C i) k m l) :
    ∃ y : V → ℝ,(∀ i ∈ F,1/(C.card:ℝ) ≤ y i) ∧ (∑ i ∈ F,y i) ≤ unit l.x ∧
      (∑ i ∈ F,(1-(depth G C i:ℝ)*Flower.fee C.card (depth G C i) (y i))) ≤ unit l.y ∧
      (∑ i ∈ F,Flower.fee C.card (depth G C i) (y i)) ≤ unit l.z := by
  have v (i) (hi : i ∈ F) := row_valid pb pk (ok i hi)
  exact ⟨fun i => evalLine k m l.x l.dx (C.card-depth G C i),fun i hi => (v i hi).1,
    sum_valid _ _ z pk s,
    (sum_le_sum fun i hi => (v i hi).2.1).trans (sum_valid _ _ z pk s),
    (sum_le_sum fun i hi => (v i hi).2.2).trans (sum_valid _ _ z pk s)⟩
lemma bunch [Fintype V] {u : V → ℝ} {c p : ℝ} (m : Weights G Y F C δ u)
    (amount : (∑ i ∈ F,(1-(depth G C i:ℝ)*Flower.fee C.card (depth G C i) (u i))) ≤
      F.card-p)
    (load : (∑ i ∈ F,Flower.fee C.card (depth G C i) (u i)) ≤ c) :
    Bunch G Y F C δ c p := by
  have s : Scatter (Flower.batch G F C u) F C c := by
    refine ⟨fun _ h => (Pool.edges_mem h).1,fun _ h => (Pool.edges_mem h).2.1,?_⟩
    intro j hj
    rw [Arcs.pay,Arcs.both,Pi.add_apply]
    simp only [Flower.batch,Pool.left,Pool.right,if_pos hj,
      if_neg (disjoint_right.mp m.group.dis hj),zero_add]
    refine (sum_le_sum fun i hi => ?_).trans load
    unfold Pool.val
    split
    · have w := sub_nonneg.mpr (m.price i hi)
      exact div_nonneg (m.pos.nn i hi) (by positivity)
    exact le_rfl
  refine ⟨_,inferInstance,_,s,m.valid,?_⟩
  rw [← s.front_sum m.group.dis]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at amount
  rw [sum_congr rfl (fun i hi => m.pay_high hi)]
  unfold depth at amount
  linarith only [amount]
lemma tail (O : Orbit N X C Y F r Z H) (hi : i ∈ F) (eq : Gem.holes N C i=d)
    (sum : cnt N F C=S) (amt : S+d ≤ (r-1)+m) :
    (F.erase i).card=Z ∧ (∑ j ∈ F.erase i,(C.card-Gem.holes N C j)) ≤ m ∧
      ∀ j ∈ F,j ≠ i → C.card-Gem.holes N C j + Z ≤ m+1 := by
  let R := F.erase i
  let t j := C.card-Gem.holes N C j
  have card : R.card=Z := by
    have a := card_erase_add_one hi
    rw [O.count] at a
    unfold R
    omega
  have f (j) (hj : j ∈ F) : t j = deg N C j := by
    have w := deg_compl N (disjoint_left.mp O.sides hj)
    unfold t
    rw [show Gem.holes N C j = deg Nᶜ C j from Pool.card_holes ..]
    omega
  have q : (∑ j ∈ R,t j) ≤ m := by
    have h : (∑ j ∈ F,t j)=S := (sum_congr rfl f).trans sum
    rw [← add_sum_erase _ _ hi] at h
    change t i + (∑ j ∈ R,t j) = S at h
    have g : t i=C.card-d := by unfold t; rw [eq]
    have := O.size
    omega
  refine ⟨card,q,?_⟩
  intro j hj ne
  have jr : j ∈ R := mem_erase.mpr ⟨ne,hj⟩
  have k : (R.erase j).card ≤ ∑ v ∈ R.erase j,t v := by
    rw [← mul_one (R.erase j).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro v hv
    have := O.large v (mem_erase.mp (mem_erase.mp hv).2).2
    unfold t
    omega
  rw [← add_sum_erase _ _ jr] at q
  change t j + Z ≤ m+1
  have := card_erase_add_one jr
  omega
lemma merge [Fintype V] (b : Pool.Batch G Y F C δ C.card)
    (hi : i ∈ F) {u v : V → ℝ} {p j c t : ℝ}
    (h : 1/(C.card:ℝ) ≤ v i)
    (a : 1-(depth G C i:ℝ)*Flower.fee C.card (depth G C i) (v i) ≤ j)
    (l : Flower.fee C.card (depth G C i) (v i) ≤ t)
    (w : ∀ x ∈ F.erase i,1/(C.card:ℝ) ≤ u x)
    (s : (∑ x ∈ F.erase i,u x) ≤ 1-v i)
    (g : (∑ x ∈ F.erase i,(1-(depth G C x:ℝ)*Flower.fee C.card (depth G C x) (u x))) ≤
      F.card-p-j)
    (r : (∑ x ∈ F.erase i,Flower.fee C.card (depth G C x) (u x)) ≤ c-t) :
    Bunch G Y F C δ c p := by
  let y x := if x=i then v i else u x
  have yi : y i=v i := by simp [y]
  have yu (f : V → ℝ → ℝ) : (∑ x ∈ F,f x (y x)) =
      f i (v i) + ∑ x ∈ F.erase i,f x (u x) := by
    rw [← add_sum_erase _ _ hi,yi]
    exact congrArg (_ + ·) (sum_congr rfl fun x hx => by simp [y,(mem_erase.mp hx).1])
  have d : Weights G Y F C δ y := by
    refine ⟨b,?_,?_⟩
    · intro x hx
      by_cases e : x=i
      · rw [e,yi]; exact h
      rw [show y x=u x by simp [y,e]]
      exact w _ (mem_erase.mpr ⟨e,hx⟩)
    rw [yu (fun _ x => x)]
    linarith only [s]
  apply bunch d
  · rw [yu (fun x z => 1-(depth G C x:ℝ)*Flower.fee C.card (depth G C x) z)]
    linarith only [g,a]
  rw [yu (fun x z => Flower.fee C.card (depth G C x) z)]
  linarith only [r,l]
def data (r Z H d m e A U Q R J u : ℕ) (l : Lines) (pay : Gate) : Bool :=
  Elm.bill r Z H e A (R+l.z) J u pay && decide (Z+2 ≤ r ∧ U+l.x ≤ 0x186a0 ∧
    A+Q+l.y ≤ 0x186a0 ∧ (J=0 ∨ J+(R+l.z)*d ≤ 0x186a0*Z+A)) &&
  atRow (r-1) d 1 0 ⟨U,0,Q,0,R,0⟩ &&
  (List.range (r-1)).all fun f => decide (f < d ∨ d+f+1 < r-1 ∨ m+1 < r-1-f+Z) ||
    atRow (r-1) f Z m l
lemma head {Q R : ℕ} (pb : 0 < (b:ℝ)) (ok : atRow b d 1 0 ⟨U,0,Q,0,R,0⟩) :
    1/(b:ℝ) ≤ unit U ∧ 1-(d:ℝ)*Flower.fee b d (unit U) ≤ unit Q ∧
    Flower.fee b d (unit U) ≤ unit R := by
  simpa [evalLine,unit] using row_valid pb (by decide) ok
def Pass (r Z H d m e : ℕ) (pay : Gate) :=
  ∃ A U Q R J u l,data r Z H d m e A U Q R J u l pay
lemma best {e : ℕ} (amt : S+d ≤ (r-1)+m) (le : e ≤ E)
    (ok : Pass r Z H d m e pay) : Offer r Z H S d E pay := by
  obtain ⟨A,U,Q,R,J,u,l,test⟩ := ok
  simp only [data,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at test
  obtain ⟨⟨⟨bill,sz,uw,aq,j⟩,h0⟩,all⟩ := test
  intro V inst N X C Y F a δ i P O s hi eq lo fund sum
  refine Elm.stop P O s bill ?_ ((Nat.cast_le.mpr le).trans_eq fund)
    (j.imp id (fun g => ⟨i,hi,by rw [eq]; exact g⟩))
  have nz := P.nz
  have n := O.count
  have b := O.size
  have g := Oak.portion P O Subset.rfl Subset.rfl (by omega) (by omega)
  have bc : r-1=C.card := by omega
  rw [bc] at h0 all
  have di : depth (fromGraph N) C i=d := eq
  rw [← di] at h0
  obtain ⟨x,y,z⟩ := head g.pos h0
  obtain ⟨c,v,t⟩ := tail O hi eq sum.symm amt
  have good (j : V) (hj : j ∈ F.erase i) : atRow C.card (Gem.holes N C j) Z m l := by
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    have u := all _ (List.mem_range.mpr (O.large j hj))
    rw [Bool.or_eq_true,decide_eq_true_eq] at u
    have := lo _ hj
    have := O.pair _ hi _ hj (Ne.symm ne)
    have := t _ hj ne
    exact u.resolve_left (by omega)
  obtain ⟨w,pwi,pw,pq,pr⟩ := piece (fromGraph N) C g.pos c nz v good
  apply merge g hi (v:=fun _ => unit U) x y z pwi (pw.trans _) (pq.trans _) (pr.trans _)
  · unfold unit
    rify at uw
    linarith only [uw]
  · rw [n]
    unfold unit
    rify at aq
    push_cast
    linarith only [aq]
  unfold unit
  push_cast
  linarith
open Elm (bill)
variable {B T R l A J u : ℕ}
def fork (B Z d l T R : ℕ) : Bool :=
  let a := B+(B-1)*d
  let c := Z*B+(B-Z)*l
  decide (0 < d ∧ 0 < l ∧ 0x186a0*B ≤ R*a ∧ 0x186a0*Z ≤ R*l ∧
    T*a*c ≤ 0x186a0*(B*d*c+Z*B*l*a))
lemma combine (p : 0 < Z) (u : Z ≤ B) (f : fork B Z d l T R)
    : 0 < d ∧ 0 < l ∧ 1 ≤ unit R*(1+(1-1/(B:ℝ))*d) ∧
      (Z:ℝ) ≤ unit R*l ∧ unit T ≤ star 1 B d+star Z B l := by
  unfold fork at f
  obtain ⟨pd,pl,i,j,g⟩ := of_decide_eq_true f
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
def spike (r Z H d l E A R J u : ℕ) (pay : Gate) :=
   bill r Z H E A R J u pay && decide (Z+2 ≤ r ∧ (J=0 ∨ J+R*d ≤ 0x186a0*Z+A)) &&
   fork (r-1) Z d l (0x186a0*Z+A) R
def Single (r Z H d l E : ℕ) (pay : Gate) :=
  ∃ A R J u,spike r Z H d l E A R J u pay
lemma lone {e : ℕ} (amt : S+d ≤ (r-1)+m)
    (less : l+d+m+1 ≤ (r-1)+Z) (le : e ≤ E) (ok : Single r Z H d l e pay) :
    Offer r Z H S d E pay := by
  intro V inst N X C Y F a δ i P O s hi eq _ fund sum
  obtain ⟨A,R,J,u,t⟩ := ok
  rw [spike,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨g,sz,j⟩,v⟩ := t
  refine Elm.stop P O s g ?_ ((Nat.cast_le.mpr le).trans_eq fund) (j.imp id (fun y => ⟨i,hi,by rw [eq];exact y⟩))
  have b := O.size
  rw [show r-1=C.card by omega] at v
  obtain ⟨pd,pl,fc,sc,up⟩ := combine P.nz (by omega) v
  apply Oak.separate P O hi eq pd pl (by omega) _ fc sc up
  intro k hk ne
  have x := (tail O hi eq sum.symm amt).2.2 k hk ne
  omega
open Elm (old basic twins)
lemma plan28 (p : 1 ≤ Z) (q : Z*(Z+3) < 28) : Plan 28 Z (Tundra.gate 28 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test28z1,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 6 ≤ d
    · exact afford (e:=0) (L:=6) (M:=26) (by omega) (by omega) (by omega) ⟨0x12c45,0x8236,0xde9,529,0x15e0d6,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      exact spear (e:=3) (by omega) ⟨0x12466,0x6473,0x17dad,0x1eccd8,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12ac3,0x5083,0x16f57,0x1794a1,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12ad2,0x432e,0x1618c,0x17842d,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test28z2,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 7 ≤ d
    · exact afford (e:=0) (L:=7) (M:=51) (by omega) (by omega) (by omega) ⟨0x12705,0xa76a,0xc2c,594,0x1b739e,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x123fc,0x5083,0x2ef30,0x1ed499,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x1240a,0x432e,0x2e164,0x1ec4c0,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12414,0x39a3,0x2d782,0x1eb967,by decide +kernel⟩
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test28z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 19 ≤ d
    · exact afford (e:=0) (L:=19) (M:=76) (by omega) (by omega) (by omega) ⟨0x12870,0x523d,0xbe2,151,0x22fb60,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 6
      · omega
      by_cases cost7 : E ≤ 19
      · have red := crop (m:=32) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=7) (m:=12) (by omega) (by omega) ⟨0x1175f,0xd33c,0x3fef,0x2eac,0x305ff,0x372de3,⟨0xb364,0x5aa,0x2f52,805,0x3214,157⟩,by decide +kernel⟩
      exact best (e:=20) (m:=13) (by omega) (by omega) ⟨0x112fd,0xce8e,0x4124,0x2e80,0x2fe86,0x53b99b,⟨0xb812,0x546,0x327f,773,0x32b1,155⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · have red := crop (m:=29) (n:=16) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=8) (M:=79) (by omega) (by omega) (by omega) ⟨0x12870,0xc350,0xb3b,595,0x22fb60,by decide +kernel⟩
      exact best (e:=12) (m:=14) (by omega) (by omega) ⟨0x1183a,0xc351,0x3a71,0x2986,0x2bdca,0x41f20b,⟨0xc34f,0x52d,0x33f5,768,0x3444,155⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · have red := crop (m:=30) (n:=14) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=12) (by omega) (by omega) ⟨0x1289f,0xc5b0,0x31e1,0x25dd,0x29075,0x25866e,⟨0xc0f0,0x63a,0x2c20,745,0x345d,160⟩,by decide +kernel⟩
      exact afford (e:=14) (L:=9) (M:=75) (by omega) (by omega) (by omega) ⟨0x11225,0xad9d,0xb79,494,0x3b7a0a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 14
      · have red := crop (m:=31) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=14) (by omega) (by omega) ⟨0x12758,0xb632,0x2e76,0x226b,0x24124,0x255cbc,⟨0xd06e,0x5a0,0x30d2,718,0x3697,166⟩,by decide +kernel⟩
      exact afford (e:=15) (L:=10) (M:=75) (by omega) (by omega) (by omega) ⟨0x10e94,0x9c40,0xb79,465,0x3f6eab,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · have red := crop (m:=31) (n:=14) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=11) (M:=77) (by omega) (by omega) (by omega) ⟨0x12870,0x8e0c,0x9f2,540,0x22fb60,by decide +kernel⟩
      exact afford (e:=14) (L:=11) (M:=75) (by omega) (by omega) (by omega) ⟨0x10eb9,0x8e0c,0xb79,431,0x3f4640,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · have red := crop (m:=31) (n:=15) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=12) (M:=77) (by omega) (by omega) (by omega) ⟨0x12870,0x8236,0xb77,423,0x22fb60,by decide +kernel⟩
      exact afford (e:=13) (L:=12) (M:=75) (by omega) (by omega) (by omega) ⟨0x10f52,0x8236,0xb79,397,0x3e9b64,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · exact afford (e:=0) (L:=13) (M:=85) (by omega) (by omega) (by omega) ⟨0x12870,0x7832,0x1183,246,0x22fb60,by decide +kernel⟩
      exact afford (e:=13) (L:=13) (M:=75) (by omega) (by omega) (by omega) ⟨0x10e50,0x7832,0xb79,360,0x3fba36,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · exact afford (e:=0) (L:=14) (M:=84) (by omega) (by omega) (by omega) ⟨0x12870,0x6f9c,0x10a3,232,0x22fb60,by decide +kernel⟩
      exact afford (e:=14) (L:=14) (M:=75) (by omega) (by omega) (by omega) ⟨0x10b6e,0x6f9c,0xb79,313,0x42ef9e,by decide +kernel⟩
    · by_cases cost0 : E ≤ 14
      · exact afford (e:=0) (L:=15) (M:=83) (by omega) (by omega) (by omega) ⟨0x12870,0x682b,0xfd8,221,0x22fb60,by decide +kernel⟩
      exact afford (e:=15) (L:=15) (M:=75) (by omega) (by omega) (by omega) ⟨0x1088f,0x682b,0xb79,301,0x462345,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · exact afford (e:=0) (L:=16) (M:=82) (by omega) (by omega) (by omega) ⟨0x12870,0x61a8,0xf20,211,0x22fb60,by decide +kernel⟩
      exact afford (e:=16) (L:=16) (M:=75) (by omega) (by omega) (by omega) ⟨0x105b3,0x61a8,0xb79,313,0x495533,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · exact afford (e:=0) (L:=17) (M:=81) (by omega) (by omega) (by omega) ⟨0x12870,0x5bea,0xe77,202,0x22fb60,by decide +kernel⟩
      exact afford (e:=17) (L:=17) (M:=75) (by omega) (by omega) (by omega) ⟨0x102db,0x5bea,0xb79,326,0x4c850b,by decide +kernel⟩
    · by_cases cost0 : E ≤ 17
      · exact afford (e:=0) (L:=18) (M:=80) (by omega) (by omega) (by omega) ⟨0x12870,0x56cf,0xddd,193,0x22fb60,by decide +kernel⟩
      exact afford (e:=18) (L:=18) (M:=75) (by omega) (by omega) (by omega) ⟨0x10006,0x56cf,0xb79,338,0x4fb314,by decide +kernel⟩
lemma plan27 (p : 1 ≤ Z) (q : Z*(Z+3) < 27) : Plan 27 Z (Tundra.gate 27 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test27z1,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 6 ≤ d
    · exact afford (e:=0) (L:=6) (M:=25) (by omega) (by omega) (by omega) ⟨0x12f6a,0x8236,0xe6c,570,0x14a3c5,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      exact spear (e:=3) (by omega) ⟨0x126c7,0x648f,0x17fba,0x1da715,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12dc2,0x509b,0x171f6,0x165d88,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12dd1,0x4343,0x16422,0x164d29,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test27z2,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 8 ≤ d
    · exact afford (e:=0) (L:=8) (M:=49) (by omega) (by omega) (by omega) ⟨0x12a53,0x927c,0xc85,567,0x1a3f47,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 16
      · have red := crop (m:=27) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        exact lone (e:=0) (m:=5) (l:=18) (by omega) (by omega) (by omega) ⟨0x126fe,0x509b,0x2f1d2,0x1da732,by decide +kernel⟩
      exact spear (e:=17) (by omega) ⟨0xfe72,0x509b,0x2c946,0x47d080,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · have red := crop (m:=27) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact lone (e:=0) (m:=6) (l:=16) (by omega) (by omega) (by omega) ⟨0x1270e,0x4343,0x2e3ff,0x1d9727,by decide +kernel⟩
      exact spear (e:=17) (by omega) ⟨0xfca4,0x4343,0x2b995,0x49b861,by decide +kernel⟩
    · by_cases cost0 : E ≤ 18
      · have red := crop (m:=28) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x12840,0xfe09,0x4054,0x3663,0x21d3a,0x1ca601,⟨0x8897,0x6a8,0x1e0c,764,0x22fe,158⟩,by decide +kernel⟩
      exact spear (e:=19) (by omega) ⟨0xf6ed,0x3c19,0x29b97,0x4fc66e,by decide +kernel⟩
    · exact best (e:=0) (m:=10) (by omega) (by omega) ⟨0x12a86,0xeaa3,0x39d7,0x2f8b,0x1eb80,0x1c23b9,⟨0x9bfd,0x5e7,0x2243,734,0x247f,174⟩,by decide +kernel⟩
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test27z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 19 ≤ d
    · exact afford (e:=0) (L:=19) (M:=76) (by omega) (by omega) (by omega) ⟨0x12c88,0x523d,0xdc5,160,0x21cec5,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 6
      · omega
      by_cases cost7 : E ≤ 16
      · have red := crop (m:=30) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=7) (m:=11) (by omega) (by omega) ⟨0x11917,0xd3b9,0x3f17,0x2ecb,0x2f4f5,0x35ecaa,⟨0xb2e7,0x645,0x2e72,825,0x34a3,154⟩,by decide +kernel⟩
      exact best (e:=17) (m:=13) (by omega) (by omega) ⟨0x10f9d,0xc9f7,0x41a0,0x2e6e,0x2eba5,0x4c4407,⟨0xbca9,0x562,0x3563,827,0x34fa,169⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · omega
      by_cases cost8 : E ≤ 17
      · have red := crop (m:=31) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact best (e:=8) (m:=13) (by omega) (by omega) ⟨0x11957,0xc2ff,0x39b7,0x299e,0x2af3f,0x3802a2,⟨0xc3a1,0x5a5,0x3392,795,0x3621,170⟩,by decide +kernel⟩
      exact afford (e:=18) (L:=8) (M:=72) (by omega) (by omega) (by omega) ⟨0x110ac,0xc350,0xa8d,672,0x3de838,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · have red := crop (m:=28) (n:=17) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=11) (by omega) (by omega) ⟨0x12a66,0xc5e5,0x30fe,0x25f6,0x286cf,0x249005,⟨0xc0bb,0x6eb,0x2b3c,761,0x3589,166⟩,by decide +kernel⟩
      exact best (e:=10) (m:=15) (by omega) (by omega) ⟨0x1189c,0xb3b7,0x3546,0x257c,0x2652a,0x3c597e,⟨0xd2e9,0x52e,0x38be,816,0x37c6,187⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=84) (by omega) (by omega) (by omega) ⟨0x12c88,0x9c40,0x14a8,291,0x21cec5,by decide +kernel⟩
      exact afford (e:=10) (L:=10) (M:=72) (by omega) (by omega) (by omega) ⟨0x1197d,0x9c40,0x93e,663,0x34f2a6,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · exact afford (e:=0) (L:=11) (M:=83) (by omega) (by omega) (by omega) ⟨0x12c88,0x8e0c,0x1371,272,0x21cec5,by decide +kernel⟩
      exact afford (e:=11) (L:=11) (M:=72) (by omega) (by omega) (by omega) ⟨0x1164c,0x8e0c,0xbcd,443,0x382f1f,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · exact afford (e:=0) (L:=12) (M:=82) (by omega) (by omega) (by omega) ⟨0x12c88,0x8236,0x125c,254,0x21cec5,by decide +kernel⟩
      exact afford (e:=12) (L:=12) (M:=72) (by omega) (by omega) (by omega) ⟨0x1131f,0x8236,0xbcd,414,0x3b6967,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · exact afford (e:=0) (L:=13) (M:=81) (by omega) (by omega) (by omega) ⟨0x12c88,0x7832,0x1165,238,0x21cec5,by decide +kernel⟩
      exact afford (e:=13) (L:=13) (M:=72) (by omega) (by omega) (by omega) ⟨0x10ff6,0x7832,0xbcd,377,0x3ea1cc,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · exact afford (e:=0) (L:=14) (M:=80) (by omega) (by omega) (by omega) ⟨0x12c88,0x6f9c,0x1086,223,0x21cec5,by decide +kernel⟩
      exact afford (e:=14) (L:=14) (M:=72) (by omega) (by omega) (by omega) ⟨0x10cd1,0x6f9c,0xbcd,324,0x41d824,by decide +kernel⟩
    · by_cases cost0 : E ≤ 14
      · exact afford (e:=0) (L:=15) (M:=79) (by omega) (by omega) (by omega) ⟨0x12c88,0x682b,0xfbd,208,0x21cec5,by decide +kernel⟩
      exact afford (e:=15) (L:=15) (M:=72) (by omega) (by omega) (by omega) ⟨0x109b0,0x682b,0xbcd,295,0x450c6a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · exact afford (e:=0) (L:=16) (M:=78) (by omega) (by omega) (by omega) ⟨0x12c88,0x61a8,0xf06,191,0x21cec5,by decide +kernel⟩
      exact afford (e:=16) (L:=16) (M:=72) (by omega) (by omega) (by omega) ⟨0x10692,0x61a8,0xbcd,311,0x483edb,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · exact afford (e:=0) (L:=17) (M:=77) (by omega) (by omega) (by omega) ⟨0x12c88,0x5bea,0xe5e,167,0x21cec5,by decide +kernel⟩
      exact afford (e:=17) (L:=17) (M:=72) (by omega) (by omega) (by omega) ⟨0x10379,0x5bea,0xbcd,325,0x4b6f21,by decide +kernel⟩
    · by_cases cost0 : E ≤ 17
      · exact afford (e:=0) (L:=18) (M:=76) (by omega) (by omega) (by omega) ⟨0x12c88,0x56cf,0xdc5,160,0x21cec5,by decide +kernel⟩
      exact afford (e:=18) (L:=18) (M:=72) (by omega) (by omega) (by omega) ⟨0x10064,0x56cf,0xbcd,339,0x4e9d65,by decide +kernel⟩
lemma checked (hr : 27 ≤ r) (ur : r < 35) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (Tundra.gate r Z) := by
  by_cases a : 29 ≤ r
  · exact Maple.checked a ur p q
  interval_cases r
  · exact plan27 p q
  · exact plan28 p q
theorem impossible (hHolds : ∀ δ, 0.02941 ≤ δ → δ ≤ 0.04167 → ∀ b, Glacier.Holds δ b) [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 27 ≤ r) (ur : r < 35) : False := by
  have lo := M.lo
  have rp : (27:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.02941 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤34 by exact_mod_cast (show r ≤ 34 by omega)])
  have ud : δ ≤ 0.04167 := (div_le_iff₀ pr).mpr (by linarith only [rp])
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  exact run M (by omega) loz za pa mi hx s
    (fun _ f => Tundra.first (hHolds δ ld ud) M (by omega) ⟨ld,ud⟩ rate loz mi f) (checked hr ur loz gap)
end Ash
end
end Packet617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
namespace Juniper
open Bloom
variable {C L F J P : Finset V} {Z m n K D u v p q h E : ℕ}
lemma star (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (n : C.card+1=r) (out : x ∉ C) (dj : Disjoint C X) (abs : x ∉ X) :
    (∑ i ∈ X,(deg G (insert x C) i-1)*(deg G (insert x C) i-2)) ≤
      (C.card-deg G C x)*((C.card-deg G C x)-1) := by
  obtain ⟨color,c,no,rfl⟩ := pal.realized
  let A := univ.erase c
  let W := fun i => A.filter (fun k => deg (targetGraph color k) C i=0)
  let G := targetGraph color c
  have size : A.card=C.card := by
    simp only [A,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have ext (i : V) (ni : i ∉ C) : deg G C i ≤ (W i).card := by
    have b : Disjoint C ({i}:Finset V) := by simp [ni]
    have f := others_cnt color c b
    simp only [cnt,sum_singleton] at f
    have l : (A\W i).card ≤ ∑ k ∈ A\W i,deg (targetGraph color k) C i := by
      rw [← mul_one (A\W i).card,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro k hk
      obtain ⟨v,w⟩ := mem_sdiff.mp hk
      exact Nat.one_le_iff_ne_zero.mpr fun h => w (mem_filter.mpr ⟨v,h⟩)
    have m := l.trans (sum_le_sum_of_subset (show A\W i ⊆ A from sdiff_subset))
    have g := card_sdiff_add_card_eq_card (show W i ⊆ A from filter_subset ..)
    have w := deg_compl G ni
    change (∑ k ∈ A,deg (targetGraph color k) C i) = deg Gᶜ C i at f
    omega
  have unique (i j : V) (a b : Fin r)
      (h : (targetGraph color a).Adj i j) (k : (targetGraph color b).Adj i j) : a=b := by
    obtain ⟨_,u⟩ := h
    obtain ⟨_,v⟩ := k
    exact u.symm.trans v
  have edge (i : V) (ni : i ∉ C) (j : V) (nj : j ∉ C) (ne : i ≠ j)
      (k : Fin r) (hi : k ∈ W i) (hj : k ∈ W j) : (targetGraph color k).Adj i j := by
    let F := targetGraph color k
    have nk : k ≠ c := (mem_erase.mp (mem_filter.mp hi).1).1
    have cc : F.IsIndepSet (↑C:Set V) := fun a ha b hb d link =>
      nk (unique _ _ _ _ link (cl _ ha _ hb d))
    have free (l : V) (hl : k ∈ W l) : ∀ t ∈ C,¬F.Adj l t := by
      intro t ht u
      have g : 0 < deg F C l := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,u⟩⟩
      exact g.ne' (mem_filter.mp hl).2
    by_contra h
    have cap := (palette_of_no color k pal.hr no).cap (insert i (insert j C)) _
      (Subset.refl _) (indep_insert (indep_insert cc (free j hj)) (fun t ht => by
        rcases mem_insert.mp ht with rfl|ht
        · exact h
        exact free i hi _ ht))
    rw [card_insert_of_notMem (by simp [ne,ni]),card_insert_of_notMem nj] at cap
    omega
  let D i := W i \ W x
  have l (i) (hi : i ∈ X) : deg G (insert x C) i-1 ≤ (D i).card := by
    have u : (W i ∩ W x).card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      have v := disjoint_right.mp dj hi
      have e : i ≠ x := fun g => abs (g ▸ hi)
      exact unique i x _ _
        (edge _ v _ out e _ (mem_inter.mp hy).1 (mem_inter.mp hy).2)
        (edge _ v _ out e _ (mem_inter.mp hz).1 (mem_inter.mp hz).2)
    have t := card_sdiff_add_card_inter (W i) (W x)
    have a := ext i (disjoint_right.mp dj hi)
    have v := disjoint_right.mp dj hi
    have e : i ≠ x := fun g => abs (g ▸ hi)
    unfold D
    by_cases b : G.Adj i x
    · have z : W i ∩ W x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨ki,kx⟩ := mem_inter.mp hk
        exact (mem_erase.mp (mem_filter.mp ki).1).1
          (unique i x _ _ (edge _ v _ out e _ ki kx) b)
      rw [z,card_empty] at t
      have y : deg G (insert x C) i = deg G C i+1 := by
        simp only [deg,filter_insert,b,ite_true]
        rw [card_insert_of_notMem (by simp [out])]
      omega
    have y : deg G (insert x C) i = deg G C i := by simp [deg,filter_insert,b]
    omega
  have t := Birch.card_sum (P:=A\W x) (X:=X) (U:=D) (fun _ _ =>
    sdiff_subset_sdiff (filter_subset ..) (Subset.refl _)) (by
      intro i hi j hj ne a ai aj b bi bj
      have g := edge _ (disjoint_right.mp dj hi) _ (disjoint_right.mp dj hj) ne
      exact unique i j _ _ (g _ (mem_sdiff.mp ai).1 (mem_sdiff.mp aj).1)
        (g _ (mem_sdiff.mp bi).1 (mem_sdiff.mp bj).1))
  refine le_trans (sum_le_sum fun i hi => Nat.mul_le_mul (l i hi) (show deg G (insert x C) i-2 ≤ (D i).card-1 by
    have := l i hi;omega)) (le_trans t ?_)
  have h := ext _ out
  unfold G at h
  have q := card_sdiff_add_card_eq_card (show W x ⊆ A from filter_subset ..)
  apply Nat.mul_le_mul <;> omega
open Packet617.Willow
structure Near (G : SimpleGraph V) (X C : Finset V) (r Z d : ℕ) (x : V) : Prop where
  sub : C ⊆ X
  cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j
  n : C.card+1=r
  out : x ∈ X\C
  count : deg Gᶜ C x=d
  pos : 1 ≤ d
  mi : ∀ i ∈ X,r+Z ≤ deg G X i+1
  bill : d ≤ ∑ j ∈ C,tax G X r Z j
lemma Near.small (N : Near G X C r Z d x) :
    mass Gᶜ (insert x C) ≤ 2*d := by
  rw [mass_insert _ (mem_sdiff.mp N.out).2,N.count]
  have h : mass Gᶜ C = 0 := indep_mass ((isIndepSet_compl G).mpr (fun i hi j hj ne => N.cl _ hi _ hj ne))
  omega
lemma Near.inner (N : Near G X C r Z d x) (M : Core G r X a) :
    r ≤ (∑ j ∈ insert x C,tax G X r Z j)+2*Z+1 := by
  let B := C.filter (Gᶜ.Adj x)
  have bc : B ⊆ C := filter_subset ..
  have n : B.card=d := by simpa [B,deg] using N.count
  obtain ⟨y,hy,low⟩ := B.exists_min_image (tax G X r Z)
    (card_pos.mp (n.symm ▸ N.pos))
  have u : d * tax G X r Z y ≤ ∑ j ∈ C,tax G X r Z j := by
    rw [← n,← smul_eq_mul,← sum_const]
    exact (sum_le_sum low).trans (sum_le_sum_of_subset bc)
  have v := N.pos
  have b : d+tax G X r Z y ≤ (∑ j ∈ C,tax G X r Z j)+1 := by
    by_cases w : tax G X r Z y=0
    · have := N.bill
      omega
    nlinarith only [u,v,show 1 ≤ tax G X r Z y by omega]
  obtain ⟨hx,ox⟩ := mem_sdiff.mp N.out
  have ny := bc hy
  have nn : y ≠ x := by rintro rfl; contradiction
  have g := pair M (insert_subset_iff.mpr ⟨hx,N.sub⟩)
    ((card_insert_of_notMem ox).trans N.n) N.small (mem_insert_self x C)
    (mem_insert_of_mem ny) nn (mem_filter.mp hy).2.2
  rw [sum_insert ox]
  have i := N.mi _ hx
  have j := N.mi _ (N.sub ny)
  unfold tax at b ⊢
  omega
lemma Near.sq (N : Near G X C r Z d x) (M : Core G r X a) (sp : P ⊆ X\insert x C) :
    (∑ i ∈ P,(deg G (insert x C) i-1)*(deg G (insert x C) i-2)) ≤ d*(d-1) := by
  have out := (mem_sdiff.mp N.out).2
  have dj : Disjoint C P := disjoint_right.mpr fun _ hi h =>
    (mem_sdiff.mp (sp hi)).2 (mem_insert_of_mem h)
  have z : x ∉ P := fun hi => (mem_sdiff.mp (sp hi)).2 (mem_insert_self ..)
  have eq := deg_compl G out
  rw [N.count] at eq
  rw [← show C.card-deg G C x=d by omega]
  exact star M.pal N.cl N.n out dj z
def test (r d p q u v : ℕ) : Bool :=
  (List.range d).all fun j =>
    decide (p*(j+2+d/(j+1))+u*(j+1)+v ≤ p*r+q*((j+1)*j))
structure Count (r Z a d m : ℕ) : Prop where
  ma : m ≤ a
  bal : ∀ t : ℕ, 2*t*r+m ≤ 2*t*a+m^2+d*t*(t+1)
  dual : ∀ t : ℕ, 2*t*r ≤ 2*t*a+d*(d-1)+m*t*(t+1)
  fine : ∀ p q u v, test r d p q u v →
    p*(r+1)+u*r+v*m ≤ p*(limit r Z a+(a+2)*Z)+u*a+q*(d*(d-1))
lemma line (M : Core G r X a) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*d) (si : I ⊆ X\A)
    (b : Base G X I) (f : first G X A I) (hi : i ∈ I) (x : 2 ≤ deg G A i)
    (ok : test r d p q u v) :
    p*(row G (X\A) I i).card+p*deg G A i+u*deg G A i+v ≤
      p*r+u+q*((deg G A i-1)*(deg G A i-2)) := by
  let R := (row G (X\A) I i).card
  have c := Bloom.charge M n small si b f hi
  have l := row_bound M n small si b f hi x
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have k : 0 < R := card_pos.mpr ⟨i,w.row_mem hi⟩
  change R * _ ≤ R + d at c
  change R + _ ≤ d + 2 at l
  obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le x
  rw [show deg G A i=j+2 by omega] at c l ⊢
  have h : R ≤ d/(j+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [c])
  rw [test,List.all_eq_true] at ok
  have a := of_decide_eq_true (ok j (List.mem_range.mpr (by omega)))
  rw [show j+2-1=j+1 by omega,show j+2-2=j by omega]
  change p*R+_+_+_ ≤ _
  linarith only [a,Nat.mul_le_mul_left p h]
lemma tangent (k t : ℕ) (x : 2 ≤ k) :
    2*t*k ≤ 2*t+(k-1)*(k-2)+t*(t+1) := by
  obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le x
  rw [show k=j+2 by omega,show j+2-1=j+1 by omega,show j+2-2=j by omega]
  rcases lt_or_ge j t with u|u
  · nlinarith [sq_nonneg ((t:ℤ)-j-1)]
  nlinarith
lemma pressure (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (si : I ⊆ X\A) (na : I.card=a) (b : Base G X I)
    (mi : ∀ i ∈ X,r+Z ≤ deg G X i+1)
    (inner : r ≤ (∑ j ∈ A,tax G X r Z j)+2*Z+1)
    (cover : r ≤ cnt G I A) :
    a*r+(r+1) ≤ (∑ i ∈ I,(row G (X\A) I i).card)+cnt G I A+
      (limit r Z a+(a+2)*Z) := by
  have hr := M.hr
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have o := row_total w
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,na,card_sdiff_of_subset sub,n,M.n] at o
  have fc : cnt G I (X\A) + cnt G I A = cnt G I X := by
    unfold cnt
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => deg_split G sub i)
  change 2*(a*r+1-r) ≤ (∑ i ∈ I, (row G (X\A) I i).card)+(cnt G I (X\A)+a) at o
  have dj : Disjoint A I := disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si hy)).2
  have sx : A∪I ⊆ X := union_subset sub b.sub
  have all := (sum_le_sum_of_subset (f:=tax G X r Z) sx).trans (Packet617.Willow.cost M mi)
  rw [sum_union dj] at all
  have y : (∑ i ∈ I,tax G X r Z i)+a*(r+Z)=cnt G I X+a := by
    rw [← na,← smul_eq_mul,← sum_const,← sum_add_distrib]
    calc
      _ = ∑ i ∈ I,(deg G X i+1) := sum_congr rfl fun i hi =>
        Nat.sub_add_cancel (mi i (b.sub hi))
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,cnt]
  have j := Nat.sub_add_cancel (show r ≤ a*r+1 by have := M.lo; nlinarith)
  linarith only [j,o,fc,all,inner,y,cover]
lemma Near.counted (N : Near G X C r Z d x) (M : Core G r X a) :
    ∃ m, Count r Z a d m := by
  let A := insert x C
  have n : A.card=r := (card_insert_of_notMem (mem_sdiff.mp N.out).2).trans N.n
  have sub : A ⊆ X := insert_subset_iff.mpr ⟨(mem_sdiff.mp N.out).1,N.sub⟩
  have small : mass Gᶜ A ≤ 2*d := N.small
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
  have sq : (∑ i ∈ P,(deg G A i-1)*(deg G A i-2)) ≤ d*(d-1) := N.sq M (sp.trans si)
  refine ⟨P.card,by rw [← na]; exact card_le_card sp,?_,?_,?_⟩
  · intro t
    have dj : Disjoint A P :=
      disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si (sp hy))).2
    have g := M.pal.mixed dj (d:=0) (by omega) t
    linarith only [g,mass_upper Gᶜ P,Nat.mul_le_mul_left (4*t) l,
      Nat.mul_le_mul_right (t*(t+1)) small]
  · intro t
    have h := sum_le_sum (s:=P) (fun i hi => tangent (deg G A i) t (mem_filter.mp hi).2)
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul] at h
    unfold cnt at l
    linarith only [h,sq,Nat.mul_le_mul_left (2*t) l]
  intro p q u v ok
  let R := row G (X\A) I
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have main := sum_le_sum (s:=P) fun i hi => line M n small si b f (sp hi) (mem_filter.mp hi).2 ok
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at main
  have sf : (∑ i ∈ I\P,(R i).card) ≤ (I\P).card*(r-1) :=
    sum_le_card_nsmul _ _ _ (fun i hi => M.cl _ ((row_sub G _ _ _).trans sdiff_subset)
      (w.row_cl (mem_sdiff.mp hi).1))
  have rs := sum_sdiff (f:=fun i => (R i).card) sp
  have nr : (I\P).card*(r-1)+(I\P).card = (I\P).card*r := by
    rw [← mul_add_one,Nat.sub_add_cancel (by omega)]
  have aux : (∑ i ∈ I\P,(R i).card)+cnt G (I\P) A ≤ (I\P).card*r := by omega
  have pr := pressure M sub n si na b N.mi (N.inner M) cover
  have e : (I\P).card+P.card=a := cn.trans na
  unfold R at rs aux
  unfold cnt at k l pr aux
  linarith only [Nat.mul_le_mul_left p pr,Nat.mul_le_mul_left p aux,
    congrArg (p * ·) rs,congrArg (p * ·) k,congrArg (· * (p*r)) e,
    main,Nat.mul_le_mul_left u l,Nat.mul_le_mul_left q sq]
def ban (r Z d p q u v : ℕ) : Bool :=
  test r d p q u v &&
  (List.range r).all fun a =>
    decide (a < Z+3 ∨ r ≤ Z*a ∨ r ≤ 2*a) ||
    (List.range (a+1)).all fun m =>
      let t := (r-a)/d
      let s := (r-a)/max 1 m
      decide (2*t*a+m^2+d*t*(t+1)<2*t*r+m ∨ 2*s*a+d*(d-1)+m*s*(s+1)<2*s*r ∨
        p*(limit r Z a+(a+2)*Z)+u*a+q*(d*(d-1)) < p*(r+1)+u*r+v*m)
theorem Near.banned (N : Near G X C r Z d x) (M : Core G r X a)
    (za : Z*a < r) (ha : 2*a < r) (pa : Z+3 ≤ a) (ok : ban r Z d p q u v) : False := by
  obtain ⟨m,c⟩ := N.counted M
  rw [ban,Bool.and_eq_true,List.all_eq_true] at ok
  have x := ok.2 a (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at x
  have g := x.resolve_left (by omega) m (List.mem_range.mpr (by have := c.ma;omega))
  have y := of_decide_eq_true g
  exact y.elim (c.bal _).not_gt (fun z => z.elim (c.dual _).not_gt (c.fine _ _ _ _ ok.1).not_gt)
def marks (G : SimpleGraph V) (Y L : Finset V) :=
  Y.filter (fun j => ∃ y ∈ L,G.Adj y j)
lemma fixed (s : A ⊆ X) (M : Core G r X a)
    (l : L ⊆ A) (one : ∀ y ∈ L, deg G (X\A) y ≤ 1)
    (si : I ⊆ X\A) (na : I.card=a) (ind : G.IsIndepSet (I:Set V)) :
    marks G (X\A) L ⊆ I := by
  intro i hi
  obtain ⟨iy,y,hy,e⟩ := mem_filter.mp hi
  have u := M.cap.dominates (si.trans sdiff_subset) ind na
    (mem_sdiff.mpr ⟨s (l hy),fun h => (mem_sdiff.mp (si h)).2 (l hy)⟩)
  obtain ⟨j,hj⟩ := card_pos.mp u
  obtain ⟨ji,d⟩ := mem_filter.mp hj
  have ij := card_le_one.mp (one y hy) i (mem_filter.mpr ⟨iy,e⟩) j
    (mem_filter.mpr ⟨si ji,d⟩)
  exact ij.symm ▸ ji
lemma alone (si : I ⊆ X\A) (m : Base G X I) (hi : i ∈ I)
    (cap : IndepCap G ((X\A).erase i) (I.card-1)) : (row G (X\A) I i).card ≤ 1 := by
  have : Nonempty V := ⟨i⟩
  apply card_le_one_iff_subset_singleton.mpr
  refine ⟨i,?_⟩
  intro x hx
  rw [mem_singleton]
  by_contra ne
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
  have sub : insert x (I.erase i) ⊆ (X\A).erase i :=
    insert_subset_iff.mpr ⟨mem_erase.mpr ⟨ne,xx⟩,erase_subset_erase _ si⟩
  have a := cap _ sub p
  rw [card_insert_of_notMem nx,card_erase_add_one hi] at a
  have u := card_pos.mpr (show I.Nonempty from ⟨i,hi⟩)
  omega
lemma forced (s : A ⊆ X) (M : Core G r X a)
    (l : L ⊆ A) (one : ∀ y ∈ L, deg G (X\A) y ≤ 1)
    (hi : i ∈ marks G (X\A) L) :
    IndepCap G ((X\A).erase i) (a-1) := by
  intro I hI ind
  have sy := hI.trans (erase_subset _ _)
  have u := M.cap I (sy.trans sdiff_subset) ind
  by_contra! n
  have m := fixed s M l one sy (by omega) ind hi
  exact (mem_erase.mp (hI m)).1 rfl
lemma Near.dual (N : Near G X C r Z d x) (M : Core G r X a) (sp : P ⊆ X\insert x C) :
    2*cnt G P (insert x C) ≤ 4*P.card+d*(d-1) := by
  have t (i : V) (hi : i ∈ P) :
      2*deg G (insert x C) i ≤ 4+(deg G (insert x C) i-1)*(deg G (insert x C) i-2) := by
    by_cases c : 2 ≤ deg G (insert x C) i
    · have := tangent _ 1 c; omega
    omega
  have y := sum_le_sum t
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at y
  unfold cnt
  linarith only [y,N.sq M sp]
lemma Near.mass_out (N : Near G X C 24 1 3 x) (M : Core G 24 X 11) :
    mass G (X\insert x C) ≤ 0x1788 := by
  let A := insert x C
  have n : A.card=24 := (card_insert_of_notMem (mem_sdiff.mp N.out).2).trans N.n
  have sub : A ⊆ X := insert_subset_iff.mpr ⟨(mem_sdiff.mp N.out).1,N.sub⟩
  have e : (∑ i ∈ A,tax G X 24 1 i)+A.card*24=cnt G A X := by
    rw [← smul_eq_mul,← sum_const,cnt,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := N.mi _ (sub hi)
    unfold tax
    omega
  have u : 24 ≤ (∑ i ∈ A,tax G X 24 1 i)+2*1+1 := N.inner M
  have h := M.pay
  rw [M.n] at h
  have p : mass Gᶜ A=6 := by
    have c : mass Gᶜ C = 0 := indep_mass ((isIndepSet_compl G).mpr
      (fun i hi j hj ne => N.cl _ hi _ hj ne))
    unfold A
    rw [mass_insert _ (mem_sdiff.mp N.out).2,N.count,c]
  have t := mass_compl G A
  rw [n] at t e
  have o := part_cnt G sub
  change mass G (X\A) ≤ _
  omega
lemma cap_sum (M : Core G 24 X 11) (s : Y ⊆ X) (n : Y.card=241)
    (b : mass G Y ≤ 0x1788) (si : I ⊆ Y) (ni : I.card=11)
    (ind : G.IsIndepSet (I:Set V)) (sj : J ⊆ I) (nj : J.card=8)
    (cap : ∀ j ∈ J, IndepCap G (Y.erase j) 10) :
    cnt G I Y ≤ 428 := by
  have t (j : V) (hj : j ∈ J) : deg G Y j ≤ 37 := by
    have h := Half.restricted M (by decide) (by decide : 10 < 11)
      ((erase_subset _ _).trans s) (cap _ hj)
    have hjy := si (sj hj)
    have x := card_erase_add_one hjy
    have v := mass_erase G hjy
    unfold Half.Bound at h
    omega
  obtain ⟨j,hj,top⟩ := J.exists_max_image (deg G Y) (card_pos.mp (by omega))
  have u := t _ hj
  have v (i : V) (hi : i ∈ I\J) : deg G Y i ≤ 81-deg G Y j := by
    obtain ⟨ii,ej⟩ := mem_sdiff.mp hi
    have ne : i ≠ j := by rintro rfl; contradiction
    have dj := si (sj hj)
    have di := mem_erase.mpr ⟨ne,si ii⟩
    have h := Half.restricted M (by decide) (by decide : 10 < 11)
      ((erase_subset _ _).trans ((erase_subset _ _).trans s)) ((cap _ hj).mono (erase_subset i _))
    have w := card_erase_add_one dj
    have z := card_erase_add_one di
    have f := mass_erase G dj
    have g := mass_erase G di
    have l : ¬G.Adj i j := ind ii (sj hj) ne
    have d : deg G (Y.erase j) i=deg G Y i := by
      unfold deg
      rw [filter_erase,erase_eq_of_notMem (by simp [l])]
    unfold Half.Bound at h
    omega
  have a := cnt_ub G J Y _ top
  have c := cnt_ub G (I\J) Y _ v
  have e := cnt_sdiff (G:=G) sj Y
  rw [nj] at a
  rw [card_sdiff_of_subset sj,ni,nj] at c
  omega
lemma near_rows (M : Core G 24 X 11) (n : A.card=24)
    (small : mass Gᶜ A ≤ 2*3)
    (si : I ⊆ X\A) (na : I.card=11) (b : Base G X I) (f : first G X A I)
    (sq : ∀ P ⊆ I,2*cnt G P A ≤ 4*P.card+6) (cover : 24 ≤ cnt G I A)
    (sj : J ⊆ I) (nj : J.card=8)
    (cap : ∀ j ∈ J,IndepCap G ((X\A).erase j) 10) :
    (∑ i ∈ I,(row G (X\A) I i).card) ≤ 37 := by
  let R i := (row G (X\A) I i).card
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have j : (∑ i ∈ J,R i) ≤ 8 := by
    rw [← nj,← mul_one J.card,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => alone si b (sj hi) (by rw [na];exact cap _ hi)
  let P := (I\J).filter (fun i => deg G A i ≤ 1)
  have sp : P ⊆ I\J := filter_subset ..
  have pi : P ⊆ I := sp.trans sdiff_subset
  have l : P.card ≤ 1 := by
    have m := cnt_ub G P A 1 (fun _ hi => (mem_filter.mp hi).2)
    have g := sq (I\P) sdiff_subset
    have h := cnt_sdiff (G:=G) pi A
    have k := card_sdiff_add_card_eq_card pi
    omega
  have s : (∑ i ∈ P,R i) ≤ P.card*23 :=
    sum_le_card_nsmul _ _ _ fun i hi => M.cl _ ((row_sub G _ _ _).trans sdiff_subset)
      (w.row_cl (pi hi))
  have t : (∑ i ∈ (I\J)\P,R i) ≤ ((I\J)\P).card*3 := by
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    obtain ⟨hI,hP⟩ := mem_sdiff.mp hi
    have high : 2 ≤ deg G A i := by
      by_contra! low
      exact hP (mem_filter.mpr ⟨hI,by omega⟩)
    have v := row_bound M n small si b f (mem_sdiff.mp hI).1 high
    unfold R
    omega
  have e := sum_sdiff (f:=R) sp
  have g := sum_sdiff (f:=R) sj
  have q := card_sdiff_add_card_eq_card sp
  have u := card_sdiff_add_card_eq_card sj
  change (∑ i ∈ I,R i) ≤ _
  omega
theorem Near.small_case (N : Near G X C 24 1 3 x) (M : Core G 24 X a)
    (l : L ⊆ insert x C) (nl : 19 ≤ L.card)
    (one : ∀ y ∈ L,deg G (X\insert x C) y ≤ 1) : False := by
  let A := insert x C
  have n : A.card=24 := (card_insert_of_notMem (mem_sdiff.mp N.out).2).trans N.n
  have sub : A ⊆ X := insert_subset_iff.mpr ⟨(mem_sdiff.mp N.out).1,N.sub⟩
  obtain ⟨I,si,na,b,f⟩ := pick M sub n
  have la : L ⊆ A := l
  have o : ∀ y ∈ L,deg G (X\A) y ≤ 1 := one
  have cover := M.cap.le_of_cover b.sub b.ind na
    (B:=A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at cover
  have sq (P) (sp : P ⊆ I) : 2*cnt G P A ≤ 4*P.card+6 := N.dual M (sp.trans si)
  have ha := M.half17 (by decide)
  obtain rfl : a=11 := by have := sq I (Subset.refl _);omega
  let K := marks G (X\A) L
  have q : K ⊆ I := fixed sub M la o si na b.ind
  have u : 8 ≤ K.card := by
    have h : L.card ≤ cnt G L K := by
      rw [← mul_one L.card,← smul_eq_mul,← sum_const,cnt]
      refine sum_le_sum fun y hy => ?_
      have p := M.cap.dominates b.sub b.ind na
        (mem_sdiff.mpr ⟨sub (la hy),fun u => (mem_sdiff.mp (si u)).2 (la hy)⟩)
      obtain ⟨j,hj⟩ := card_pos.mp p
      obtain ⟨ji,e⟩ := mem_filter.mp hj
      exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨si ji,y,hy,e⟩,e⟩⟩
    rw [symm_cnt] at h
    have v := h.trans (sum_le_sum (s:=K) (fun i _ => show deg G L i ≤ deg G A i from
      card_le_card (filter_subset_filter _ la)))
    change L.card ≤ cnt G K A at v
    have := sq K q
    omega
  obtain ⟨J,jk,nj⟩ := K.exists_subset_card_eq u
  have sj := jk.trans q
  have cap (j) (hj : j ∈ J) : IndepCap G ((X\A).erase j) 10 := forced sub M la o (jk hj)
  have k := card_sdiff_add_card_eq_card sub
  have sz := M.n
  have ny : (X\A).card=241 := by omega
  have paid := cap_sum M (show X\A ⊆ X from sdiff_subset) ny (N.mass_out M)
    si na b.ind sj nj cap
  have low := near_rows M n N.small si na b f sq cover sj nj cap
  have e := row_total (show Base G (X\A) I from ⟨si,b.ind,b.cap.mono sdiff_subset⟩)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,na,ny] at e
  unfold cnt at paid
  omega
lemma mixed (M : Core G r X a) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*d) (si : I ⊆ X\A) :
    2*cnt G I A ≤ I.card+I.card^2+2*d := by
  have dj : Disjoint A I := disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si hy)).2
  have hr := M.hr
  have g := M.pal.mixed dj (d:=0) (by omega) 1
  linarith only [g,mass_upper Gᶜ I,small]
lemma ten (M : Core G 24 X a) (za : 3*a < 24) (pa : 6 ≤ a)
    (sub : A ⊆ X) (n : A.card=24) (small : mass Gᶜ A ≤ 2*10)
    (mi : ∀ i ∈ X,24+3 ≤ deg G X i+1)
    (inner : 24 ≤ (∑ j ∈ A,tax G X 24 3 j)+2*3+1) : False := by
  obtain ⟨I,si,na,b,f⟩ := pick M sub n
  have cover := M.cap.le_of_cover b.sub b.ind na
    (B:=A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at cover
  have pr := pressure M sub n si na b mi inner cover
  have h : limit 24 3 a+(a+2)*3 ≤ 97 := by
    have : a=6 ∨ a=7 := by omega
    rcases this with rfl|rfl <;> decide
  let R i := (row G (X\A) I i).card + deg G A i
  have tot : 24*a ≤ (∑ i ∈ I,R i)+72 := by
    unfold R
    rw [sum_add_distrib]
    unfold cnt at pr
    omega
  let P := I.filter (fun i => 2 ≤ deg G A i)
  let Q := P.filter (fun i => 3 ≤ deg G A i)
  let U := Q.filter (fun i => 7 ≤ deg G A i)
  have sp : P ⊆ I := filter_subset ..
  have sq : Q ⊆ P := filter_subset ..
  have su : U ⊆ Q := filter_subset ..
  have low (i) (hi : i ∈ I\P) : deg G A i ≤ 1 := by
    by_contra! u
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,u⟩)
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have e : (∑ i ∈ I\P,R i) ≤ (I\P).card*24 := by
    apply sum_le_card_nsmul
    intro i hi
    have u := M.cl _ ((row_sub G _ _ _).trans sdiff_subset) (w.row_cl (mem_sdiff.mp hi).1)
    have := low _ hi
    unfold R
    omega
  have reg (i) (hi : i ∈ P) : R i ≤ 12 :=
    row_bound M n small si b f (sp hi) (mem_filter.mp hi).2
  have k := sum_sdiff (f:=R) sp
  have ce := card_sdiff_add_card_eq_card sp
  have lp : 5 ≤ P.card := by
    have l := mixed M n small (sp.trans si)
    have m := cnt_sdiff (G:=G) sp A
    have u := cnt_ub G (I\P) A _ low
    by_contra! z
    have p : P.card^2 ≤ 4*P.card := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have up : P.card ≤ 6 := by
    have o : (∑ i ∈ P,R i) ≤ P.card*12 := sum_le_card_nsmul _ _ _ reg
    omega
  have lq : 4 ≤ Q.card := by
    have l := mixed M n small ((sq.trans sp).trans si)
    have m := cnt_sdiff (G:=G) sp A
    have j := cnt_sdiff (G:=G) sq A
    have s := card_sdiff_add_card_eq_card sq
    have u := cnt_ub G (I\P) A _ low
    have v := cnt_ub G (P\Q) A 2 fun i hi => by
      by_contra! z
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,z⟩)
    by_contra! z
    have p : Q.card^2 ≤ 3*Q.card := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have pairwise (i) (hi : i ∈ Q) (j) (hj : j ∈ Q) (ne : i ≠ j) :
      deg G A i+deg G A j ≤ 13 := by
    have sub : ({i,j}:Finset V) ⊆ Q := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
    have l := mixed M n small (((sub.trans sq).trans sp).trans si)
    simp only [cnt,sum_insert (show i ∉ ({j}:Finset V) by simp [ne]),
      sum_singleton,card_pair ne] at l
    omega
  have lu : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    have l := pairwise i (su hi) j (su hj) ne
    have g := (mem_filter.mp hi).2
    have h := (mem_filter.mp hj).2
    omega
  have mx (i : V) (hi : i ∈ Q) : deg G A i ≤ 10 := by
    have c := card_erase_add_one hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Q.erase i).card by omega)
    have t := pairwise j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1
    have := (mem_filter.mp (mem_erase.mp hj).2).2
    omega
  have e₁ : (∑ i ∈ U,R i) ≤ U.card*11 := by
    apply sum_le_card_nsmul
    intro i hi
    have v := mx i (su hi)
    have p := (mem_filter.mp hi).2
    have c := Bloom.charge M n small si b f (sp (sq (su hi)))
    unfold R
    interval_cases deg G A i <;> omega
  have e₂ : (∑ i ∈ Q\U,R i) ≤ (Q\U).card*8 := by
    apply sum_le_card_nsmul
    intro i hi
    obtain ⟨iq,ni⟩ := mem_sdiff.mp hi
    have p := (mem_filter.mp iq).2
    have z : deg G A i < 7 := by
      by_contra! t
      exact ni (mem_filter.mpr ⟨iq,t⟩)
    have c := Bloom.charge M n small si b f (sp (sq iq))
    unfold R
    interval_cases deg G A i <;> omega
  have e₃ : (∑ i ∈ P\Q,R i) ≤ (P\Q).card*12 :=
    sum_le_card_nsmul _ _ _ (fun _ hi => reg _ (mem_sdiff.mp hi).1)
  have z₁ := sum_sdiff (f:=R) su
  have z₂ := sum_sdiff (f:=R) sq
  have z₃ := card_sdiff_add_card_eq_card su
  have z₄ := card_sdiff_add_card_eq_card sq
  omega
end Juniper
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
namespace Palm
variable {C L J P R : Finset V} {Z m n K u v p q h E : ℕ}
lemma gram {T : Type} [DecidableEq T] {U : Finset T} {l : V → Finset T} (w : V → ℕ)
    (sub : ∀ i ∈ X,l i ⊆ U)
    (sep : ∀ i ∈ X,∀ j ∈ X,i ≠ j → (l i ∩ l j).card ≤ 1) :
    (∑ i ∈ X,(l i).card*w i)^2 ≤
    U.card*((∑ i ∈ X,w i)^2+(∑ i ∈ X,((l i).card-1)*(w i)^2)) := by
  let f (i : V) (c : T) := if c ∈ l i then w i else 0
  have h (i : V) (hi : i ∈ X) : ∑ c ∈ U,f i c=(l i).card*w i := by
    unfold f
    rw [← sum_filter,show U.filter (fun c => c ∈ l i)=l i from filter_mem_eq_inter.trans
      (inter_eq_right.mpr (sub i hi)),sum_const,smul_eq_mul]
  have e (i : V) (hi : i ∈ X) (j : V) :
      (∑ c ∈ U,f i c*f j c)=(l i ∩ l j).card*(w i*w j) := by
    have a : l i ∩ l j ⊆ U := inter_subset_left.trans (sub i hi)
    calc
      _ = ∑ c ∈ U,if c ∈ l i ∩ l j then w i*w j else 0 := by
        apply sum_congr rfl
        intro c _
        simp only [f,mem_inter]
        split_ifs <;> simp_all only [mul_zero,zero_mul] <;> tauto
      _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr a,sum_const,smul_eq_mul]
  have upper (i : V) (hi : i ∈ X) :
      (∑ j ∈ X,∑ c ∈ U,f i c*f j c) ≤ (∑ j ∈ X,w i*w j)+((l i).card-1)*(w i)^2 := by
    rw [← add_sum_erase X _ hi,← add_sum_erase X (fun j => w i*w j) hi,
      e i hi,inter_self,add_right_comm (w i*w i),pow_two]
    apply Nat.add_le_add
    · rw [← one_add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    apply sum_le_sum
    intro j hj
    rw [e i hi]
    exact mul_le_of_le_one_left (Nat.zero_le _) (sep _ hi _ (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
  rw [← sum_congr rfl h,sum_comm]
  apply (sq_sum_le_card_mul_sum_sq ..).trans
  apply Nat.mul_le_mul_left
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  simpa only [pow_two,mul_comm] using upper i hi
lemma bound (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (n : C.card+1=r) (dj : Disjoint C X) (w : V → ℕ) :
    (∑ i ∈ X,deg G C i*w i)^2 ≤
    C.card*((∑ i ∈ X,w i)^2+(∑ i ∈ X,(deg G C i-1)*(w i)^2)) := by
  obtain ⟨color,c,no,rfl⟩ := pal.realized
  let A := univ.erase c
  let W := fun i => A.filter (fun k => deg (targetGraph color k) C i=0)
  let G := targetGraph color c
  have size : A.card=C.card := by
    simp only [A,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have ext (i : V) (ni : i ∉ C) : deg G C i ≤ (W i).card := by
    have b : Disjoint C ({i}:Finset V) := by simp [ni]
    have f := others_cnt color c b
    simp only [cnt,sum_singleton] at f
    have l : (A\W i).card ≤ ∑ k ∈ A\W i,deg (targetGraph color k) C i := by
      rw [← mul_one (A\W i).card,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro k hk
      obtain ⟨v,w⟩ := mem_sdiff.mp hk
      exact Nat.one_le_iff_ne_zero.mpr fun h => w (mem_filter.mpr ⟨v,h⟩)
    have m := l.trans (sum_le_sum_of_subset (show A\W i ⊆ A from sdiff_subset))
    have g := card_sdiff_add_card_eq_card (show W i ⊆ A from filter_subset ..)
    have w := deg_compl G ni
    change (∑ k ∈ A,deg (targetGraph color k) C i) = deg Gᶜ C i at f
    omega
  have unique (i j : V) (a b : Fin r)
      (h : (targetGraph color a).Adj i j) (k : (targetGraph color b).Adj i j) : a=b := by
    obtain ⟨_,u⟩ := h
    obtain ⟨_,v⟩ := k
    exact u.symm.trans v
  have edge (i : V) (ni : i ∉ C) (j : V) (nj : j ∉ C) (ne : i ≠ j)
      (k : Fin r) (hi : k ∈ W i) (hj : k ∈ W j) : (targetGraph color k).Adj i j := by
    let F := targetGraph color k
    have nk : k ≠ c := (mem_erase.mp (mem_filter.mp hi).1).1
    have cc : F.IsIndepSet (↑C:Set V) := fun a ha b hb d link =>
      nk (unique _ _ _ _ link (cl _ ha _ hb d))
    have free (l : V) (hl : k ∈ W l) : ∀ t ∈ C,¬F.Adj l t := by
      intro t ht u
      have g : 0 < deg F C l := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,u⟩⟩
      exact g.ne' (mem_filter.mp hl).2
    by_contra h
    have cap := (palette_of_no color k pal.hr no).cap (insert i (insert j C)) _
      (Subset.refl _) (indep_insert (indep_insert cc (free j hj)) (fun t ht => by
        rcases mem_insert.mp ht with rfl|ht
        · exact h
        exact free i hi _ ht))
    rw [card_insert_of_notMem (by simp [ne,ni]),card_insert_of_notMem nj] at cap
    omega

  have hh (i : V) : ∃ L ⊆ W i,i ∈ X → L.card=deg G C i := by
    by_cases hi : i ∈ X
    · obtain ⟨L,h,e⟩ := (W i).exists_subset_card_eq (ext i (disjoint_right.mp dj hi))
      exact ⟨L,h,fun _ => e⟩
    exact ⟨∅,empty_subset _,fun h => (hi h).elim⟩
  choose l sub eq using hh
  have u := gram (X:=X) (U:=A) (l:=l) w (fun i _ => (sub i).trans (filter_subset ..)) (by
    intro i hi j hj ne
    apply card_le_one.mpr
    intro y hy z hz
    have g := edge _ (disjoint_right.mp dj hi) _ (disjoint_right.mp dj hj) ne
    exact unique i j _ _ (g _ (sub i (mem_inter.mp hy).1) (sub j (mem_inter.mp hy).2))
      (g _ (sub i (mem_inter.mp hz).1) (sub j (mem_inter.mp hz).2)))
  rw [size,sum_congr rfl (fun i hi => congrArg (· * w i) (eq i hi)),
    sum_congr rfl (fun i hi => congrArg (fun m => (m-1)*(w i)^2) (eq i hi))] at u
  exact u
structure Stats where
  v : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  w : ℕ
  H : ℕ
  T : ℕ
def weight (t : ℕ) := 420*(t-4)/(t-1)
def big (t : ℕ) := if 6 ≤ t then t else 0
def record (P : Finset V) (t : V → ℕ) : Stats :=
  ⟨∑ i ∈ P,t i,∑ i ∈ P,t i*weight (t i),∑ i ∈ P,weight (t i),
    ∑ i ∈ P,(t i-1)*weight (t i)^2,∑ i ∈ P,(t i)^2,∑ i ∈ P,big (t i),P.sup t⟩
def Stats.plus (x : Stats) (t : ℕ) : Stats :=
  ⟨t+x.v,t*weight t+x.a,weight t+x.b,(t-1)*weight t^2+x.c,
    t^2+x.w,big t+x.H,max t x.T⟩
lemma record_insert (t : V → ℕ) (hi : i ∉ P) :
    record (insert i P) t=(record P t).plus (t i) := by
  simp only [record,Stats.plus,sum_insert hi,sup_insert]
abbrev special (b n s : ℕ) : Prop := n=b ∧ n=23 ∧ s=21
def finish (n s : ℕ) (x : Stats) :=
  let r := 4*n-x.v
  decide ((r%4 ≠ 0 ∧ x.w+4*r < n*s+3) ∨ x.H<n ∨
    (x.T≤7 ∧ x.H≤25 ∧ r≤2 ∧ x.H<n+2*r) ∨ (x.T≤6 ∧ 0<r ∧ r≤2))
def test (b n s : ℕ) : ℕ → ℕ → Stats → Bool
  | 0,_,_ => false
  | d+1,h,x =>
    if n*s+h*x.v>x.w+h*(4*n) ∨ b*(x.b^2+x.c)<x.a^2 ∨
      (special b n s ∧ 4*n<x.v) then true
    else if h≤4 then decide (special b n s) && finish n s x
    else if 4*n≤x.v ∧ ¬special b n s then false
    else test b n s d (h-1) x && test b n s d h (x.plus h)
def verified (b n s T : ℕ) := test b n s 30 T ⟨0,0,0,0,0,0,0⟩
variable {t : V → ℕ} {F : V → Finset V}
structure Survey (R L : Finset V) (F : V → Finset V) (t : V → ℕ) (b n s : ℕ) : Prop where
  card : L.card=n
  sub : ∀ j ∈ L,F j ⊆ R
  size : ∀ j ∈ L,(F j).card=4
  floor : ∀ j ∈ L,s ≤ ∑ i ∈ F j,t i
  flow : ∀ f : ℕ → ℕ, (∑ j ∈ L,∑ i ∈ F j,f (t i)) ≤ ∑ i ∈ R,t i*f (t i)
  exact : special b n s → ∀ f : ℕ → ℕ, (∑ j ∈ L,∑ i ∈ F j,f (t i)) = ∑ i ∈ R,t i*f (t i)
  gram : ∀ P ⊆ R,(record P t).a^2 ≤ b*((record P t).b^2+(record P t).c)
namespace Survey
variable (D : Survey R L F t b n s)
include D
lemma cut (sp : P ⊆ R) (ge : ∀ i ∈ P,h ≤ t i) (le : ∀ i ∈ R\P,t i ≤ h) :
    n*s+h*(record P t).v ≤ (record P t).w+h*(4*n) := by
  let f (u : ℕ) := u-h
  have row (j : V) (hj : j ∈ L) : s ≤ (∑ i ∈ F j,f (t i))+4*h := by
    refine (D.floor _ hj).trans ?_
    rw [← D.size _ hj,← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold f; omega)
  have z : (∑ i ∈ R\P,t i*f (t i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [show f (t i)=0 from Nat.sub_eq_zero_of_le (le _ hi),mul_zero]
  have u := D.flow f
  rw [← sum_sdiff sp,z,zero_add] at u
  have a := sum_le_sum row
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,D.card] at a
  have g : (∑ i ∈ P,t i*f (t i))+h*(∑ i ∈ P,t i) = ∑ i ∈ P,(t i)^2 := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mul_comm h,← mul_add,Nat.sub_add_cancel (ge _ hi),pow_two]
  dsimp only [record]
  linarith only [u,a,g]
lemma amount (k : special b n s) (sp : P ⊆ R) :
    (∑ i ∈ R\P,t i)+(record P t).v=4*n := by
  have h := D.exact k (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at h
  rw [sum_congr rfl (fun j hj => D.size j hj),sum_const,smul_eq_mul,D.card] at h
  dsimp only [record]
  rw [sum_sdiff sp,← h,mul_comm]
def high (v : ℕ) := if 6 ≤ v then 1 else 0
def low (v : ℕ) := if v ≤ 2 then 1 else 0
lemma ample (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4) :
    n ≤ (record P t).H := by
  have s0 := k.2.2
  have row (j) (hj : j ∈ L) : 1 ≤ ∑ i ∈ F j,high (t i) := by
    by_contra! v
    have z : (∑ i ∈ F j,t i) ≤ (F j).card*5 := by
      apply sum_le_card_nsmul
      intro i hi
      have q := single_le_sum (f:=fun i => high (t i)) (fun _ _ => Nat.zero_le _) hi
      by_contra! h
      rw [show high (t i)=1 from if_pos h] at q
      omega
    have := D.floor _ hj
    have := D.size _ hj
    omega
  have x := sum_le_sum row
  rw [sum_const,smul_eq_mul,D.card,mul_one,D.exact k high] at x
  have u : (∑ i ∈ R\P,t i*high (t i)) = 0 :=
    sum_eq_zero fun i hi => by have := le i hi; simp [high,show ¬6 ≤ t i by omega]
  rw [← sum_sdiff sp,u,zero_add] at x
  dsimp only [record]
  simpa only [high,big,mul_ite,mul_zero,mul_one] using x
lemma limit (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4)
    (small : 4*n-(record P t).v ≤ 2) :
    (record P t).T≤7 ∧ (record P t).H≤25 → n+2*(4*n-(record P t).v) ≤ (record P t).H := by
  rintro ⟨m,z⟩
  have s0 := k.2.2
  have p (i : V) (hi : i ∈ P) : t i ≤ 7 := (le_sup hi).trans m
  have l := D.ample k sp le
  have f : 4 ≤ ∑ i ∈ P,high (t i) := by
    have u : (∑ i ∈ P,big (t i)) ≤ 7*∑ i ∈ P,high (t i) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have := p i hi
      unfold big high
      split <;> omega
    change (record P t).H ≤ _ at u
    have := k.2.1
    omega
  have w : (∑ i ∈ R,(t i-6)) ≤ 1 := by
    have u : (∑ i ∈ R\P,(t i-6)) = 0 := sum_eq_zero fun i hi =>
      Nat.sub_eq_zero_of_le (by have := le i hi; omega)
    have c : 6*(∑ i ∈ P,high (t i))+(∑ i ∈ P,(t i-6))=(record P t).H := by
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold big high
      split <;> omega
    rw [← sum_sdiff sp,u,zero_add]
    omega
  have row (j) (hj : j ∈ L) : 1+2*(∑ i ∈ F j,low (t i)) ≤ ∑ i ∈ F j,high (t i) := by
    have u (i : V) (_ : i ∈ F j) : t i+3*low (t i) ≤ 5+high (t i)+(t i-6) := by
      unfold high low
      split_ifs <;> omega
    have y := sum_le_sum u
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
      D.size _ hj] at y
    have q := (sum_le_sum_of_subset (f:=fun i => t i-6) (D.sub _ hj)).trans w
    have h := D.floor _ hj
    by_cases v : 0 < (∑ i ∈ F j,high (t i))
    · omega
    have e : (∑ i ∈ F j,t i) ≤ (F j).card*5 := by
      apply sum_le_card_nsmul
      intro i hi
      have q := single_le_sum (f:=fun i => high (t i)) (fun _ _ => Nat.zero_le _) hi
      by_contra! h
      rw [show high (t i)=1 from if_pos h] at q
      omega
    have := D.size _ hj
    omega
  have x := sum_le_sum row
  rw [sum_add_distrib,sum_const,smul_eq_mul,D.card,mul_one,← mul_sum,D.exact k low,D.exact k high] at x
  have u : (∑ i ∈ R\P,t i*high (t i)) = 0 :=
    sum_eq_zero fun i hi => by have := le i hi; simp [high,show ¬6 ≤ t i by omega]
  rw [← sum_sdiff sp (f:=fun i => t i*high (t i)),u,zero_add] at x
  have a := D.amount k sp
  have h : 4*n-(record P t).v ≤ ∑ i ∈ R,t i*low (t i) := by
    apply le_trans _ (sum_le_sum_of_subset (show R\P ⊆ R from sdiff_subset))
    rw [show 4*n-(record P t).v = ∑ i ∈ R\P,t i by omega]
    apply sum_le_sum
    intro i hi
    have g := single_le_sum (f:=t) (fun _ _ => Nat.zero_le _) hi
    simp only [low,if_pos (show t i ≤ 2 by omega),mul_one,le_refl]
  dsimp only [record] at h ⊢
  simpa only [high,big,mul_ite,mul_zero,mul_one] using
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) n) x)
lemma low_bound (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4)
    (m : (record P t).T ≤ 6) (small : 4*n-(record P t).v ≤ 2) :
    4*n-(record P t).v = 0 := by
  have p (i : V) (hi : i ∈ R) : t i ≤ 6 := by
    by_cases v : i ∈ P
    · exact (le_sup v).trans m
    exact (le _ (mem_sdiff.mpr ⟨hi,v⟩)).trans (by decide)
  have row (j) (hj : j ∈ L) : (∑ i ∈ F j,low (t i))=0 := by
    have g : (∑ i ∈ F j,(t i+4*low (t i))) ≤ (F j).card*6 := by
      apply sum_le_card_nsmul
      intro i hi
      have := p _ (D.sub _ hj hi)
      unfold low
      split <;> omega
    rw [sum_add_distrib,← mul_sum,D.size _ hj] at g
    have a := k.2.2
    have := D.floor _ hj
    omega
  have z : (∑ i ∈ R,t i*low (t i))=0 := (D.exact k low).symm.trans (sum_eq_zero row)
  have a := D.amount k sp
  have h : (∑ i ∈ R\P,t i) ≤ ∑ i ∈ R,t i*low (t i) := by
    apply le_trans _ (sum_le_sum_of_subset (show R\P ⊆ R from sdiff_subset))
    apply sum_le_sum
    intro i hi
    have g := single_le_sum (f:=t) (fun _ _ => Nat.zero_le _) hi
    simp only [low,if_pos (show t i ≤ 2 by omega),mul_one,le_refl]
  omega
lemma rem_bound (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4)
    (m : (4*n-(record P t).v)%4 ≠ 0) :
    n*s+3 ≤ (record P t).w+4*(4*n-(record P t).v) := by
  have a := D.amount k sp
  have e : (∑ i ∈ R\P,t i) = 4*n-(record P t).v := by omega
  have f : ∃ i ∈ R\P,0<t i ∧ t i<4 := by
    by_contra! none
    have p : 4 ∣ ∑ i ∈ R\P,t i :=
      dvd_sum fun i hi => by
        have u := le i hi
        by_cases g : 0 < t i
        · exact (le_antisymm u (none i hi g)).symm.dvd
        rw [show t i=0 by omega];exact dvd_zero _
    rw [e] at p
    omega
  obtain ⟨i,hi,l,r⟩ := f
  have bound (j : V) (hj : j ∈ R\P) : (t j)^2 ≤ 4*t j := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (le _ hj)
  have z := sum_le_sum (s:=(R\P).erase i) fun j hj => bound _ (mem_of_mem_erase hj)
  have v : (t i)^2+3 ≤ 4*t i := by interval_cases t i <;> decide
  have u : (∑ j ∈ R\P,(t j)^2)+3 ≤ 4*(4*n-(record P t).v) := by
    rw [← e,mul_sum,← add_sum_erase _ (fun j => (t j)^2) hi,
      ← add_sum_erase _ (fun j => 4*t j) hi]
    omega
  have h := sum_le_sum D.floor
  rw [sum_const,smul_eq_mul,D.card,D.exact k (fun z => z)] at h
  simp only [← pow_two] at h
  rw [← sum_sdiff sp] at h
  dsimp only [record] at u ⊢
  omega
lemma terminal (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4)
    (f : finish n s (record P t)) : False := by
  unfold finish at f
  rcases of_decide_eq_true f with ⟨m,z⟩|z|⟨m,h,u,z⟩|⟨m,h,z⟩
  · exact z.not_ge (D.rem_bound k sp le m)
  · exact z.not_ge (D.ample k sp le)
  · exact z.not_ge (D.limit k sp le u ⟨m,h⟩)
  exact h.ne' (D.low_bound k sp le m z)
lemma check (sp : P ⊆ R) (ge : ∀ i ∈ P,h ≤ t i) (le : ∀ i ∈ R\P,t i ≤ h)
    (ok : test b n s d h (record P t)) : False := by
  induction d generalizing h P with
  | zero => simp [test] at ok
  | succ d ih =>
    rw [test] at ok
    split at ok
    · rename_i f
      rcases f with a|a|⟨k,a⟩
      · exact a.not_ge (D.cut sp ge le)
      · exact a.not_ge (D.gram _ sp)
      have := D.amount k sp
      omega
    split at ok
    · rename_i l
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact D.terminal ok.1 sp (fun i hi => (le _ hi).trans l) ok.2
    split at ok
    · contradiction
    rw [Bool.and_eq_true] at ok
    by_cases u : ∃ i ∈ R\P,t i=h
    · obtain ⟨i,hi,rfl⟩ := u
      obtain ⟨ir,ni⟩ := mem_sdiff.mp hi
      have z := ok.2
      rw [← record_insert t ni] at z
      apply ih (insert_subset_iff.mpr ⟨ir,sp⟩) _ _ z
      · intro j hj
        rcases mem_insert.mp hj with rfl|v
        · exact le_rfl
        exact ge _ v
      intro j hj
      exact le _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,fun v =>
        (mem_sdiff.mp hj).2 (mem_insert_of_mem v)⟩)
    exact ih sp (fun i hi => by have := ge i hi; omega) (fun i hi => by
      have := le i hi
      have v : t i ≠ h := fun e => u ⟨i,hi,e⟩
      omega) ok.1
theorem reject (le : ∀ i ∈ R,t i ≤ h) (ok : verified b n s h) : False := by
  refine D.check (P:=∅) (d:=30) (empty_subset _) (h:=h) (by simp)
    (fun i hi => le i (mem_sdiff.mp hi).1) ?_
  simpa [verified,record] using ok
end Survey
theorem exclude (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (sz : C.card+1=r) (lc : L ⊆ C) (nl : L.card=n)
    (size : ∀ j ∈ L,(block G X j\C).card=4)
    (floor : ∀ j ∈ L,s ≤ cnt G (block G X j\C) C)
    (ceil : ∀ i ∈ X\C,deg G C i ≤ h) (ok : verified C.card n s h) : False := by
  let R := X\C
  have equal (j : V) (hj : j ∈ L) : block G X j\C = R.filter (G.Adj j) := by
    ext i
    simp only [block,mem_sdiff,mem_insert,mem_filter,R]
    constructor
    · rintro ⟨e|⟨a,b⟩,g⟩
      · exact False.elim (g (e ▸ lc hj))
      exact ⟨⟨a,g⟩,b⟩
    rintro ⟨⟨a,g⟩,b⟩
    exact ⟨Or.inr ⟨a,b⟩,g⟩
  let F j := block G X j\C
  let t i := deg G C i
  have flow (f : ℕ → ℕ) :
      (∑ j ∈ L,∑ i ∈ F j,f (t i)) = ∑ i ∈ R,deg G L i*f (t i) := by
    unfold F
    rw [sum_congr rfl (fun j hj => by rw [equal j hj,sum_filter]),sum_comm]
    apply sum_congr rfl
    intro i _
    rw [deg,← smul_eq_mul,← sum_const,sum_filter]
    exact sum_congr rfl fun j _ => by simp only [adj_comm (G:=G) (v:=j)]
  suffices Survey R L F t C.card n s from this.reject ceil ok
  refine ⟨nl,fun j hj => by unfold F; rw [equal j hj]; exact filter_subset ..,size,floor,?_,?_,?_⟩
  · intro f
    rw [flow]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ lc))
  · intro k f
    have e := eq_of_subset_of_card_le lc (nl.trans k.1).symm.le
    rw [flow,e]
  intro P sp
  exact bound pal cl sz (disjoint_sdiff_self_right.mono_right sp) (fun i => weight (t i))
end Palm
end
end Local617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Willow
open Local617 Quartz Gem
variable {N : SimpleGraph V} {Z H I : ℕ} {pay : Gate}
theorem first_cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (ok : Trial r Z H I pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    Local N X (block N X x) r Z I → ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I ∧
      ∃ j ∈ C,(block N X j).card=r+Z ∧ Local N X (block N X j) r Z I := by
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
  refine ⟨low D Y,⟨(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩,?_,x,mem_filter.mpr ⟨v,by linarith⟩,ny,wc⟩
  exact wc.imp_right ((sum_le_sum_of_subset_of_nonneg (show low D Y ⊆ Y from filter_subset ..)
    (fun i hi _ => excess_nn P.mi i (sub hi))).trans_lt ·)
lemma first_clump [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (pa : Z+3 ≤ a) (ok : Trial r Z H I pay) (ch : choice r Z I)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I ∧
      ∃ j ∈ C,(block N X j).card=r+Z ∧ Local N X (block N X j) r Z I := by
  rw [choice,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ch
  rcases ch with u|v
  · exact first_cluster P za ok hx ny (Or.inl u)
  have ar := P.core.hi
  have t := v a (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at t
  obtain ⟨i,hi,j,l⟩ := select P.core P.mi
    ((t.resolve_left pa.not_gt).resolve_left za.not_ge)
  exact first_cluster P za ok hi j l
end Willow
namespace Larch
open Local617 Quartz Gem Cedar Maple
variable {N : SimpleGraph V} {Z H I m n T d S p q u : ℕ} {pay : Gate} {i j : V}
def low (N : SimpleGraph V) (X C : Finset V) (r Z : ℕ) :=
  C.filter fun j => (block N X j).card=r+Z
structure Scene (N : SimpleGraph V) (X C : Finset V) (i : V) (r Z H a I S d E : ℕ) (δ : ℝ)
    (pay : Gate) : Prop where
  P : Pivot N X r Z H a δ pay
  A : Cluster N X C r Z
  large : 17 ≤ r
  za : Z*a < r
  pa : Z+3 ≤ a
  peak : i ∈ X\C
  di : Gem.holes N C i=d
  tax : E=∑ j ∈ C,Willow.tax N X r Z j
  budget : ∃ j ∈ low N X C r Z,Willow.Local N X (block N X j) r Z I
  floor : ∀ j ∈ low N X C r Z,S ≤ cnt N (block N X j\C) C
def Support (r Z H I S d E : ℕ) (pay : Gate) : Prop :=
  ∃ (V : Type) (N : SimpleGraph V) (X C : Finset V) (i : V) (a : ℕ) (δ : ℝ),
    Scene N X C i r Z H a I S d E δ pay
variable {E : ℕ}
theorem gather (P : Pivot N X r Z H a δ pay) (A : Cluster N X C r Z)
    (cheap : Willow.Local N X C r Z I)
    (budget : ∃ j ∈ C,(block N X j).card=r+Z ∧ Willow.Local N X (block N X j) r Z I)
    (large : 17 ≤ r) (za : Z*a < r) (pa : Z+3 ≤ a) :
    ∃ Y F i S T d,∃ E : ℕ,Best N X C Y F r Z H ∧ Stop (fromGraph N) Y (excess N X r Z) δ Z pay ∧
      i ∈ F ∧ Gem.holes N C i=d ∧ (∀ j ∈ F,d ≤ Gem.holes N C j) ∧
      (E:ℝ) = ∑ j ∈ C,excess N X r Z j ∧ S = cnt N F C ∧ Support r Z H I S d E pay ∧
      Economy r Z I H S T d E ∧ (∃ j ∈ X,block N X j=Y) := by
  let L := C.filter fun j => (block N X j).card=r+Z
  have h : L.Nonempty := by
    obtain ⟨j,hj,v⟩ := A.witness
    exact ⟨j,mem_filter.mpr ⟨hj,v⟩⟩
  obtain ⟨i,hi,top⟩ := L.exists_max_image (fun j => miss N C (block N X j\C)) h
  obtain ⟨ic,s⟩ := mem_filter.mp hi
  have O := orbit P A ic s
  have best : Best N X C (block N X i) (block N X i\C) r Z H := by
    refine ⟨O,?_⟩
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

  let F := block N X i\C
  let E := ∑ j ∈ C,Willow.tax N X r Z j
  have count : F.card = Z+1 := O.count
  have sz := O.size
  have sum := orbit_sum O
  have e : (E:ℝ) = ∑ j ∈ C,excess N X r Z j := tax_eq P A
  obtain ⟨x,hx,minx⟩ := F.exists_min_image (Gem.holes N C) (card_pos.mp (by omega))
  have f (j) (hj : j ∈ F) : deg N C j + Gem.holes N C j=C.card := by
    rw [show Gem.holes N C j=deg Nᶜ C j from Pool.card_holes ..,
      deg_compl N (disjoint_left.mp O.sides hj)]
  have h := f x hx
  refine ⟨_,_,x,_,deg N C x,_,E,best,P.stop _ (A.sub ic) s,hx,rfl,minx,e,rfl,?_,⟨
    O.small _ hx,by have := O.large _ hx; omega,by omega,?_,?_,?_,?_,?_,?_⟩,⟨i,A.sub ic,rfl⟩⟩
  · obtain ⟨j,hj,y,w⟩ := budget
    refine ⟨V,N,X,C,x,a,δ,P,A,large,za,pa,
      mem_sdiff.mpr ⟨O.sub (O.sf hx),disjoint_left.mp O.sides hx⟩,rfl,rfl,
      ⟨j,mem_filter.mpr ⟨hj,y⟩,w⟩,?_⟩
    intro k hk
    have v := top k hk
    have := orbit_sum (orbit P A (mem_filter.mp hk).1 (mem_filter.mp hk).2)
    omega
  · exact cheap.imp_right (fun w => Nat.cast_lt.mp (e.trans_lt w))
  · change _ ≤ ∑ j ∈ F,deg N C j
    rw [← add_sum_erase F _ hx]
    apply Nat.add_le_add_left
    have p : Z=(F.erase x).card := by have := card_erase_add_one hx; omega
    rw [p,← mul_one (F.erase x).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    have g := (mem_erase.mp hj).2
    have := f j g
    have := O.large _ g
    omega
  · rw [← O.count,← smul_eq_mul,← sum_const,cnt]
    apply sum_le_sum
    intro j hj
    have := f j hj
    have := minx j hj
    omega
  · have g := O.amount
    unfold miss at sum
    linarith only [g,sum]
  · rcases best.gain _ hx with a|a
    · exact Or.inl (Nat.cast_le.mp (a.trans_eq e.symm))
    right
    linarith only [sum,a]
  intro n hn p q u ok
  have lc : L ⊆ C := filter_subset ..
  have ea : (C\L).card ≤ E := by
    refine le_trans ?_ (sum_le_sum_of_subset (f:=Willow.tax N X r Z) (show C\L ⊆ C from sdiff_subset))
    rw [← mul_one (C\L).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨c,l⟩ := mem_sdiff.mp hj
    have ne : (block N X j).card ≠ r+Z := fun z => l (mem_filter.mpr ⟨c,z⟩)
    rw [block_card] at ne
    have := P.mi _ (A.sub c)
    unfold Willow.tax
    omega
  have nl : n ≤ L.card := by
    have := card_sdiff_add_card_eq_card lc
    have := card_pos.mpr (show L.Nonempty from ⟨i,hi⟩)
    omega
  obtain ⟨R,rl,rr⟩ := L.exists_subset_card_eq nl
  have aux (j) (hj : j ∈ R) := orbit P A (lc (rl hj)) (mem_filter.mp (rl hj)).2
  rw [← rr,← show C.card-deg N C x=Gem.holes N C x by omega]
  apply Birch.affine P.core.pal (fun i hi j hj ne => (A.cl _ hi _ hj).resolve_left ne)
    A.size (rl.trans lc) (mem_sdiff.mpr ⟨O.sub (O.sf hx),disjoint_left.mp O.sides hx⟩)
    (fun j hj => (aux j hj).count) _ (by rw [show C.card=r-1 by omega]; exact ok)
  intro j hj
  have := orbit_sum (aux j hj)
  have := top j (rl hj)
  omega
namespace Scene
variable (B : Scene N X C i r Z H a I S d E δ pay)
include B
lemma pairwise : ∀ i ∈ C,∀ j ∈ C,i ≠ j → N.Adj i j :=
  fun i hi j hj ne => (B.A.cl i hi j hj).resolve_left ne
lemma count : r-1-E ≤ (low N X C r Z).card := by
  let L := low N X C r Z
  have lc : L ⊆ C := filter_subset ..
  have ea : (C\L).card ≤ E := by
    rw [B.tax]
    refine le_trans ?_ (sum_le_sum_of_subset (f:=Willow.tax N X r Z) (show C\L ⊆ C from sdiff_subset))
    rw [← mul_one (C\L).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨c,l⟩ := mem_sdiff.mp hj
    have ne : (block N X j).card ≠ r+Z := fun z => l (mem_filter.mpr ⟨c,z⟩)
    rw [block_card] at ne
    have := B.P.mi _ (B.A.sub c)
    unfold Willow.tax
    omega
  have := card_sdiff_add_card_eq_card lc
  have := B.A.size
  change _ ≤ L.card
  omega
lemma edge (hj : j ∉ C) : deg N C j+Gem.holes N C j=r-1 := by
  rw [show Gem.holes N C j=deg Nᶜ C j from Pool.card_holes ..,deg_compl N hj]
  have := B.A.size
  omega
lemma strong (hj : j ∉ C) (large : 2*(r-1)+(Z+1)*(Z+2)<2*(S+deg N C j))
    (k : V) (hk : k ∈ low N X C r Z) : j ∈ block N X k\C := by
  refine mem_sdiff.mpr ⟨?_,hj⟩
  by_contra ne
  have O := orbit B.P B.A (mem_filter.mp hk).1 (mem_filter.mp hk).2
  have u := added B.P O ne
  have s := B.floor _ hk
  have v := orbit_sum O
  have t := B.edge hj
  linarith only [t,u,s,v,large]
lemma many (hj : j ∉ C) (large : 2*(r-1)+(Z+1)*(Z+2)<2*(S+deg N C j)) :
    r-1-E ≤ deg N C j := by
  have t : low N X C r Z ⊆ C.filter (N.Adj j) := by
    intro k hk
    have h := (mem_filter.mp hk).1
    have e := (mem_sdiff.mp (B.strong hj large _ hk)).1
    refine mem_filter.mpr ⟨h,?_⟩
    rcases mem_insert.mp e with rfl|w
    · contradiction
    exact (mem_filter.mp w).2.symm
  exact B.count.trans (card_le_card t)
lemma near (p : 1 ≤ d) (u : d ≤ E) : Juniper.Near N X C r Z d i :=
  ⟨B.A.sub,B.pairwise,B.A.size,B.peak,
    (Pool.card_holes _ _ _).symm.trans B.di,p,B.P.mi,u.trans_eq B.tax⟩
end Scene
theorem Support.banned (b : Support r Z H I S d E pay) (p0 : 1 ≤ d) (u0 : d ≤ E)
    {v : ℕ} (ok : Juniper.ban r Z d p q u v) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  exact (B.near p0 u0).banned B.P.core B.za (B.P.core.half17 B.large) B.pa ok
theorem Support.ten (b : Support 24 3 H I S 10 E pay) (u0 : 10 ≤ E) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  have q := B.near (by decide) u0
  obtain ⟨h,l⟩ := mem_sdiff.mp q.out
  exact Juniper.ten B.P.core B.za B.pa (insert_subset_iff.mpr ⟨h,q.sub⟩)
    ((card_insert_of_notMem l).trans q.n) q.small q.mi (q.inner B.P.core)
theorem Support.three (b : Support 24 1 H I S 3 E pay)
    (s : 21 ≤ S) (l : 3 ≤ E) (u : E ≤ 4) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  have q := B.near (by decide) l
  have hi := (mem_sdiff.mp B.peak).2
  have x := B.edge hi
  rw [B.di] at x
  have n := B.A.size
  have large : 2*(24-1)+(1+1)*(1+2)<2*(S+deg N C i) := by omega
  refine q.small_case B.P.core (L:=low N X C 24 1)
    (fun _ hj => mem_insert_of_mem (mem_filter.mp hj).1)
    (by have := B.count; omega) ?_
  intro y hy
  have O := orbit B.P B.A (mem_filter.mp hy).1 (mem_filter.mp hy).2
  have a := B.strong hi large _ hy
  have c := card_erase_add_one a
  have g := O.count
  refine le_trans (card_le_card (show (X\insert i C).filter (N.Adj y) ⊆
      (block N X y\C).erase i from ?_)) (by omega)
  intro j hj
  obtain ⟨k,e⟩ := mem_filter.mp hj
  obtain ⟨v,w⟩ := mem_sdiff.mp k
  simp only [mem_insert,not_or] at w
  exact mem_erase.mpr ⟨w.1,mem_sdiff.mpr ⟨mem_insert_of_mem (mem_filter.mpr ⟨v,e⟩),w.2⟩⟩
lemma toll (B : Scene N X C i 24 3 8 a I S d E δ pay)
    (O : Orbit N X C Y F 24 3 8) (hj : j ∈ F) (u : E ≤ 15) :
    (deg N C j:ℝ) ≤ 6+excess N X 24 3 j := by
  let L := Pool.holes (fromGraph N) C j
  have sub : L ⊆ C := filter_subset ..
  have l : 8 ≤ L.card := O.small _ hj
  have m : ∃ y ∈ L,Willow.tax N X 24 3 y ≤ 1 := by
    by_contra! z
    have v : L.card*2 ≤ E := by
      apply le_trans _ ((sum_le_sum_of_subset (f:=Willow.tax N X 24 3) sub).trans B.tax.symm.le)
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun y hy => z _ hy
    omega
  obtain ⟨y,hy,k⟩ := m
  have p := Quartz.pair (Z:=3) B.P.core B.A.sub (O.sub (O.sf hj))
    (B.A.sub (sub hy)) (disjoint_left.mp O.sides hj) (mem_filter.mp hy).2 (B.A.cl y (sub hy))
  have a := B.edge (disjoint_left.mp O.sides hj)
  have e : excess N X 24 3 y ≤ 1 := by
    have v : deg N X y+1 ≤ 1+(24+3) := by unfold Willow.tax at k; omega
    unfold excess
    rw [sub_le_iff_le_add]
    exact_mod_cast v
  have v := B.A.size
  norm_num at a
  rify at v a
  unfold Gem.holes at a
  norm_num at p
  linarith only [a,v,p,e]
theorem Support.rich (b : Support 24 3 8 20 S d E pay)
    (s : 28 ≤ S) (l : 11 ≤ d) (u : d ≤ 13) (e : E ≤ 15) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  obtain ⟨y,hy,w⟩ := B.budget
  let Y := block N X y
  let F := Y\C
  have O : Orbit N X C Y F 24 3 8 := orbit B.P B.A (mem_filter.mp hy).1 (mem_filter.mp hy).2
  have hi := (mem_sdiff.mp B.peak).2
  have x := B.edge hi
  rw [B.di] at x
  have v : i ∈ F := B.strong hi (by omega) _ hy
  have g : S ≤ cnt N F C := B.floor _ hy
  have k := O.count
  have c := card_erase_add_one v
  have h : ∃ j ∈ F.erase i,6 ≤ deg N C j := by
    by_contra! p
    have q := cnt_ub N (F.erase i) C 5 (fun j hj => by have := p j hj; omega)
    have := cnt_erase N C v
    omega
  obtain ⟨j,hj,p⟩ := h
  have jf := (mem_erase.mp hj).2
  have t := B.many (disjoint_left.mp O.sides jf) (by omega)
  let f := excess N X 24 3
  have a : (E:ℝ)=∑ j ∈ C,f j := by rw [B.tax]; exact tax_eq B.P B.A
  have r : (E:ℝ)+f i+f j<20 := by
    have tw : (∑ j ∈ Y,f j)<20 := by
      have := w.resolve_left (by decide)
      norm_num at this
      exact this
    rw [O.add,← a,← add_sum_erase F _ v] at tw
    have q := single_le_sum (f:=f) (s:=F.erase i)
      (fun z hz => excess_nn B.P.mi z (O.sub (O.sf (mem_of_mem_erase hz)))) hj
    linarith only [tw,q]
  have z : 33 ≤ (E:ℝ)+deg N C i+deg N C j := by exact_mod_cast (show 33 ≤ E+deg N C i+deg N C j by omega)
  unfold f at r
  linarith only [r,z,toll B O v e,toll B O jf e]
def test (b n s h p q u : ℕ) : Bool :=
  (List.range (b+1)).all (fun t => decide ((p*t-q)*t ≤ u*(t-1)*(t-2))) &&
  (List.range (b+1)).all (fun t => decide (t ≤ h ∨ b+10 < s+t ∨
      u*(b-t)*(b-t-1)+min n t*(p*t-q)<n*(p*s-q*4))) &&
  Palm.verified b n s h
lemma Support.trim {s h : ℕ} (b : Support r 3 H I S d E pay)
    (s₀ : s ≤ S) (e : E < H) (n₀ : n=r-1-E)
    (ok : test (r-1) n s h p q u) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  obtain ⟨R,rl,rr⟩ := (low N X C r 3).exists_subset_card_eq (n₀.trans_le B.count)
  have lc : R ⊆ C := rl.trans (filter_subset ..)
  have c := B.A.size
  have eq : r-1=C.card := by omega
  rw [eq,test,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at ok
  have sz (k) (hk : k ∈ R) : (block N X k\C).card=4 :=
    (orbit B.P B.A (mem_filter.mp (rl hk)).1 (mem_filter.mp (rl hk)).2).count
  have floor (k) (hk : k ∈ R) : s ≤ cnt N (block N X k\C) C :=
    s₀.trans (B.floor k (rl hk))
  refine Palm.exclude B.P.core.pal B.pairwise c lc rr sz floor ?_ ok.2
  intro j hj
  have t : deg N C j ≤ C.card := card_filter_le ..
  have v := of_decide_eq_true (ok.1.2 _ (List.mem_range.mpr (Nat.lt_succ_of_le t)))
  rcases v with y|y|y
  · exact y
  · obtain ⟨a,q⟩ := mem_sdiff.mp hj
    have w := B.many q (by omega)
    have sub := insert_subset_iff.mpr ⟨a,B.A.sub⟩
    have g := B.P.few _ sub ((card_insert_of_notMem q).trans c)
    rw [mass_insert _ q] at g
    have cl : mass Nᶜ C = 0 := indep_mass ((SimpleGraph.isIndepSet_compl N).mpr B.pairwise)
    have f := deg_compl N q
    omega
  have f := Birch.affine B.P.core.pal B.pairwise c lc hj sz floor (p:=p) (q:=q) (u:=u)
    (fun t ht => of_decide_eq_true (ok.1.1 _ (List.mem_range.mpr (Nat.lt_succ_of_le ht))))
  rw [rr] at f
  exact (y.not_ge f).elim
def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H I : ℕ, (H ≤ 3 ∨ Bloom.test r Z H) ∧ Willow.Trial r Z H I pay ∧ Willow.choice r Z I ∧
    (Elm.Close r Z H pay ∨ ∀ S T d E, Economy r Z I H S T d E → Support r Z H I S d E pay →
      Offer r Z H S d E pay ∨ r=25 ∧ Z=1 ∧ H=3 ∧ S ≤ 23 ∧ d=3 ∧ E=3)
theorem run [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z)
    (set : ∀ H, Few N X r H → Pivot N X r Z H a δ pay)
    (rescue : r=25 → Z=1 → ∀ {C Y F : Finset V} {i : V}, Pivot N X r Z 3 a δ pay →
      Orbit N X C Y F r Z 3 → (∃ j ∈ X,block N X j=Y) → i ∈ F →
      Gem.holes N C i=3 → 3=∑ j ∈ C,excess N X r Z j → cnt N F C ≤ 23 → False)
    (ok : Plan r Z pay) : False := by
  obtain ⟨H,I,f,v,g,c⟩ := ok
  have w : Few N X r H := by
    rcases f with k|k
    · intro Y s t
      have e := M.three17 hr Y s t
      omega
    exact Bloom.tested M nz za pa mi k
  have P := set H w
  obtain ⟨C,h,l,wc⟩ := Willow.first_clump P za pa v g hx ny
  obtain ⟨Y,F,i,S,T,d,E,o,s,hi,di,lo,b,t,y,e,cx⟩ := gather P h l wc hr za pa
  rcases c with c|c
  · exact c P o s
  rcases c S T d E e y with f|⟨rf,zf,hf,sf,df,ef⟩
  · exact f P o.toOrbit s hi di lo b t
  subst H E
  norm_num at b
  exact rescue rf zf P o.toOrbit cx hi (di.trans df) b (by omega)
open Ash (best lone)
lemma plan26 (p : 1 ≤ Z) (q : Z*(Z+3) < 26) : Plan 26 Z (Tundra.gate 26 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test26z1,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 7 ≤ d
    · left; exact afford (e:=0) (L:=7) (M:=24) (by omega) (by omega) (by omega) ⟨0x132e8,0x6f9c,0xef9,503,0x136513,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      by_cases cost3 : E ≤ 15
      · have red := crop (m:=24) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=3) (m:=2) (l:=20) (by omega) (by omega) (by omega) ⟨0x12962,0x64ae,0x181f8,0x1c821a,by decide +kernel⟩
      left; exact spear (e:=16) (by omega) ⟨0x10a97,0x64ae,0x1632d,0x3a685c,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x13112,0x50b6,0x174da,0x1525bf,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x13123,0x435a,0x16701,0x151529,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x1312f,0x39c9,0x15d19,0x150951,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test26z2,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 10 ≤ d
    · left; exact afford (e:=0) (L:=10) (M:=47) (by omega) (by omega) (by omega) ⟨0x12e08,0x7530,0xd7b,464,0x190ae6,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 6
      · have red := crop (m:=25) (n:=19) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=0) (m:=4) (l:=18) (by omega) (by omega) (by omega) ⟨0x12a5c,0x50b6,0x2f4c4,0x1c7a45,by decide +kernel⟩
      left; exact spear (e:=7) (by omega) ⟨0x11776,0x50b6,0x2e1de,0x2e4f57,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · have red := crop (m:=25) (n:=16) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=0) (m:=5) (l:=16) (by omega) (by omega) (by omega) ⟨0x12a6e,0x435a,0x2e6ec,0x1c6a13,by decide +kernel⟩
      left; exact spear (e:=10) (by omega) ⟨0x10e77,0x435a,0x2caf5,0x36e333,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · have red := crop (m:=25) (n:=14) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact lone (e:=0) (m:=6) (l:=14) (by omega) (by omega) (by omega) ⟨0x12a7a,0x39c9,0x2dd04,0x1c5e99,by decide +kernel⟩
      left; exact spear (e:=12) (by omega) ⟨0x10919,0x411b,0x28fb7,0x3c0882,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · have red := crop (m:=27) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=0) (m:=9) (by omega) (by omega) ⟨0x12ca4,0xec10,0x38d1,0x2fb0,0x1e516,0x1b1e65,⟨0x9a90,0x69a,0x212b,756,0x2592,192⟩,by decide +kernel⟩
      left; exact spear (e:=17) (by omega) ⟨0xfe92,0x4e20,0x1e8f2,0x4630f3,by decide +kernel⟩
    · left; exact best (e:=0) (m:=11) (by omega) (by omega) ⟨0x12ced,0xd913,0x33d3,0x2a5a,0x1aa6d,0x1ada36,⟨0xad8d,0x5ed,0x25e0,778,0x279e,202⟩,by decide +kernel⟩
    · left; exact best (e:=0) (m:=12) (by omega) (by omega) ⟨0x13021,0xcc9c,0x2eb2,0x2637,0x174a8,0x1a399d,⟨0xba04,0x5cd,0x27cd,783,0x28fa,224⟩,by decide +kernel⟩
  · refine ⟨6,70,Or.inr (by decide +kernel),Reed.test26z3,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 19 ≤ d
    · left; exact afford (e:=0) (L:=19) (M:=76) (by omega) (by omega) (by omega) ⟨0x13130,0x523d,0x1068,146,0x20a48e,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 5
      · omega
      exact (sup.banned (p:=1) (q:=0) (u:=0) (v:=18) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 6
      · omega
      by_cases cost7 : E ≤ 10
      · have red := crop (m:=27) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=7) (m:=9) (by omega) (by omega) ⟨0x11ffc,0xda63,0x3cb4,0x2f22,0x2f7d5,0x344747,⟨0xac3d,0x7d5,0x29f0,911,0x34df,172⟩,by decide +kernel⟩
      by_cases cost11 : E ≤ 15
      · have red := crop (m:=29) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=11) (m:=11) (by omega) (by omega) ⟨0x115fa,0xcefc,0x3f80,0x2ebc,0x2e058,0x3d6d8e,⟨0xb7a4,0x669,0x3126,880,0x3732,167⟩,by decide +kernel⟩
      left; exact best (e:=16) (m:=13) (by omega) (by omega) ⟨0x10be4,0xc525,0x4222,0x2e5c,0x2d69d,0x48bf2d,⟨0xc17b,0x57f,0x389a,886,0x3785,184⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · omega
      by_cases cost8 : E ≤ 14
      · have red := crop (m:=29) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=8) (m:=12) (by omega) (by omega) ⟨0x11aa3,0xc2c8,0x38e4,0x29b8,0x29f7b,0x36aeb1,⟨0xc3d8,0x634,0x3319,879,0x3829,187⟩,by decide +kernel⟩
      left; exact best (e:=15) (m:=14) (by omega) (by omega) ⟨0x110f7,0xb9a1,0x3b45,0x296c,0x28d87,0x464c9e,⟨0xccff,0x563,0x3a64,881,0x397e,184⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · left; exact afford (e:=0) (L:=9) (M:=81) (by omega) (by omega) (by omega) ⟨0x13130,0xad9d,0x15e0,285,0x20a48e,by decide +kernel⟩
      by_cases cost9 : E ≤ 14
      · have red := crop (m:=30) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=9) (m:=14) (by omega) (by omega) ⟨0x11971,0xb2c2,0x348a,0x2591,0x24c4c,0x38bbe1,⟨0xd3de,0x59f,0x38a5,853,0x3a8c,196⟩,by decide +kernel⟩
      left; exact best (e:=15) (m:=15) (by omega) (by omega) ⟨0x11475,0xaea2,0x359c,0x2573,0x2478f,0x4612ed,⟨0xd7fe,0x548,0x3c8f,897,0x3aa3,205⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · left; exact afford (e:=0) (L:=10) (M:=80) (by omega) (by omega) (by omega) ⟨0x13130,0x9c40,0x1482,269,0x20a48e,by decide +kernel⟩
      left; exact best (e:=10) (m:=16) (by omega) (by omega) ⟨0x116d0,0xa41b,0x30d2,0x222f,0x1f79e,0x3ae6c1,⟨0xe285,0x52e,0x3efe,901,0x3c86,217⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · left; exact afford (e:=0) (L:=11) (M:=79) (by omega) (by omega) (by omega) ⟨0x13130,0x8e0c,0x134d,257,0x20a48e,by decide +kernel⟩
      left; exact best (e:=11) (m:=17) (by omega) (by omega) ⟨0x117a8,0x9a03,0x2cac,0x1f74,0x1951d,0x3c92ef,⟨0xec9d,0x514,0x424c,922,0x3fad,217⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · left; exact afford (e:=0) (L:=12) (M:=78) (by omega) (by omega) (by omega) ⟨0x13130,0x8236,0x123a,248,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=12) (L:=12) (M:=69) (by omega) (by omega) (by omega) ⟨0x11590,0x8236,0xc27,438,0x3a0b5c,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · left; exact afford (e:=0) (L:=13) (M:=77) (by omega) (by omega) (by omega) ⟨0x13130,0x7832,0x1145,242,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=13) (L:=13) (M:=69) (by omega) (by omega) (by omega) ⟨0x11222,0x7832,0xc27,402,0x3d3c56,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · left; exact afford (e:=0) (L:=14) (M:=76) (by omega) (by omega) (by omega) ⟨0x13130,0x6f9c,0x1068,239,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=14) (L:=14) (M:=69) (by omega) (by omega) (by omega) ⟨0x10eba,0x6f9c,0xc27,345,0x406ad7,by decide +kernel⟩
    · by_cases cost0 : E ≤ 14
      · left; exact afford (e:=0) (L:=15) (M:=75) (by omega) (by omega) (by omega) ⟨0x13130,0x682b,0xfa0,244,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=15) (L:=15) (M:=69) (by omega) (by omega) (by omega) ⟨0x10b56,0x682b,0xc27,280,0x4396dc,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · left; exact afford (e:=0) (L:=16) (M:=74) (by omega) (by omega) (by omega) ⟨0x13130,0x61a8,0xeea,263,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=16) (L:=16) (M:=69) (by omega) (by omega) (by omega) ⟨0x107f8,0x61a8,0xc27,299,0x46c073,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · have red := crop (m:=26) (n:=20) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=17) (M:=74) (by omega) (by omega) (by omega) ⟨0x13130,0x5bea,0xeea,235,0x20a48e,by decide +kernel⟩
      by_cases cost6 : E ≤ 16
      · left; exact afford (e:=6) (L:=17) (M:=73) (by omega) (by omega) (by omega) ⟨0x12100,0x5bea,0xe44,217,0x2f7598,by decide +kernel⟩
      left; exact afford (e:=17) (L:=17) (M:=69) (by omega) (by omega) (by omega) ⟨0x1049e,0x5bea,0xc27,318,0x49e773,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=26) (n:=21) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=18) (M:=74) (by omega) (by omega) (by omega) ⟨0x13130,0x56cf,0xeea,133,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=5) (L:=18) (M:=72) (by omega) (by omega) (by omega) ⟨0x1236c,0x56cf,0xdac,191,0x2d3b44,by decide +kernel⟩
lemma plan25 (p : 1 ≤ Z) (q : Z*(Z+3) < 25) : Plan 25 Z (Tundra.gate 25 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test25z1,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 7 ≤ d
    · left; exact afford (e:=0) (L:=7) (M:=23) (by omega) (by omega) (by omega) ⟨0x136ce,0x6f9c,0xe7e,657,0x122499,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      by_cases cost3 : E ≤ 3
      · have red := crop (m:=23) (n:=21) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        right; omega
      by_cases cost4 : E ≤ 14
      · have red := crop (m:=23) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=4) (m:=2) (l:=19) (by omega) (by omega) (by omega) ⟨0x12980,0x64cf,0x181b3,0x1dc7bc,by decide +kernel⟩
      left; exact spear (e:=15) (by omega) ⟨0x10cdc,0x64cf,0x1650f,0x373950,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x134c2,0x50d2,0x1781a,0x13ed06,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x134d5,0x4373,0x16a36,0x13dc38,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x134e3,0x39df,0x16049,0x13d026,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test25z2,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 13 ≤ d
    · left; exact afford (e:=0) (L:=13) (M:=45) (by omega) (by omega) (by omega) ⟨0x1323a,0x5a25,0xdf7,405,0x17d648,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 3
      · omega
      by_cases cost4 : E ≤ 14
      · have red := crop (m:=25) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=4) (m:=5) (l:=16) (by omega) (by omega) (by omega) ⟨0x1221a,0x50d2,0x2ec12,0x25a260,by decide +kernel⟩
      left; exact spear (e:=15) (by omega) ⟨0x102c3,0x50d2,0x2ccbb,0x40f2de,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · omega
      by_cases cost5 : E ≤ 14
      · have red := crop (m:=25) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact lone (e:=5) (m:=6) (l:=14) (by omega) (by omega) (by omega) ⟨0x11e87,0x4373,0x2da88,0x28b7ca,by decide +kernel⟩
      left; exact spear (e:=15) (by omega) ⟨0x100da,0x4373,0x2bcdb,0x42a307,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · omega
      left; exact best (e:=6) (m:=9) (by omega) (by omega) ⟨0x11f81,0xeeaa,0x4259,0x360c,0x1fe8b,0x28df2c,⟨0x97f6,0x665,0x24c6,850,0x26fd,197⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · have red := crop (m:=24) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=7) (M:=48) (by omega) (by omega) (by omega) ⟨0x1323a,0xa76a,0xde4,690,0x17d648,by decide +kernel⟩
      left; exact afford (e:=10) (L:=7) (M:=45) (by omega) (by omega) (by omega) ⟨0x11d49,0xa76a,0xe27,623,0x29ca8a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · have red := crop (m:=25) (n:=12) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=0) (m:=9) (by omega) (by omega) ⟨0x13363,0xdfe8,0x3195,0x2aa2,0x1aecb,0x1960c6,⟨0xa6b8,0x72f,0x21a8,774,0x2799,213⟩,by decide +kernel⟩
      left; exact afford (e:=13) (L:=8) (M:=45) (by omega) (by omega) (by omega) ⟨0x11484,0x927c,0xe3d,539,0x3164d9,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · have red := crop (m:=26) (n:=11) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=0) (m:=11) (by omega) (by omega) ⟨0x131b4,0xcc95,0x2dbc,0x2653,0x1663c,0x194ce6,⟨0xba0b,0x664,0x2730,822,0x2aa5,236⟩,by decide +kernel⟩
      left; exact afford (e:=14) (L:=9) (M:=45) (by omega) (by omega) (by omega) ⟨0x1100c,0x8236,0xe3d,460,0x354a7f,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · have red := crop (m:=26) (n:=12) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=10) (M:=46) (by omega) (by omega) (by omega) ⟨0x1323a,0x7530,0xd1a,567,0x17d648,by decide +kernel⟩
      left; exact afford (e:=13) (L:=10) (M:=45) (by omega) (by omega) (by omega) ⟨0x110aa,0x7530,0xe3d,379,0x34bfe5,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · have red := crop (m:=26) (n:=13) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=11) (M:=46) (by omega) (by omega) (by omega) ⟨0x1323a,0x6a89,0xeb4,421,0x17d648,by decide +kernel⟩
      left; exact afford (e:=12) (L:=11) (M:=45) (by omega) (by omega) (by omega) ⟨0x111d7,0x6a89,0xe3d,362,0x33b94c,by decide +kernel⟩
    · left; exact best (e:=0) (m:=15) (by omega) (by omega) ⟨0x131f5,0xa34b,0x2368,0x1d9b,0x92d9,0x187191,⟨0xe355,0xb3c,0x3143,603,0x30c2,298⟩,by decide +kernel⟩
  · refine ⟨7,37,Or.inr (by decide +kernel),Reed.test25z3,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 19 ≤ d
    · left; exact afford (e:=0) (L:=19) (M:=76) (by omega) (by omega) (by omega) ⟨0x13684,0x523d,0x1458,120,0x1f7db0,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 6
      · omega
      exact (sup.banned (p:=1) (q:=1) (u:=5) (v:=10) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 7
      · omega
      by_cases cost8 : E ≤ 11
      · have red := crop (m:=27) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=8) (m:=11) (by omega) (by omega) ⟨0x11c5f,0xc2b5,0x37f4,0x29d6,0x2891f,0x359448,⟨0xc3eb,0x6e4,0x324d,905,0x3b0e,196⟩,by decide +kernel⟩
      by_cases cost12 : E ≤ 15
      · have red := crop (m:=29) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=12) (m:=13) (by omega) (by omega) ⟨0x111f4,0xb8e1,0x3a7c,0x2985,0x27b2c,0x3ee37d,⟨0xcdbf,0x5e2,0x3a30,919,0x3bd0,203⟩,by decide +kernel⟩
      left; exact best (e:=16) (m:=14) (by omega) (by omega) ⟨0x10cbb,0xb46f,0x3bb4,0x295e,0x2719b,0x47b225,⟨0xd231,0x580,0x3e31,950,0x3c82,202⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · left; exact afford (e:=0) (L:=9) (M:=77) (by omega) (by omega) (by omega) ⟨0x13684,0xad9d,0x15ac,263,0x1f7db0,by decide +kernel⟩
      by_cases cost9 : E ≤ 12
      · have red := crop (m:=28) (n:=12) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=9) (m:=13) (by omega) (by omega) ⟨0x11a7a,0xb1d3,0x33b4,0x25a9,0x23657,0x37b680,⟨0xd4cd,0x625,0x3872,913,0x3d02,217⟩,by decide +kernel⟩
      left; exact best (e:=13) (m:=15) (by omega) (by omega) ⟨0x10ff0,0xa94f,0x35f2,0x2569,0x22663,0x410e0d,⟨0xdd51,0x563,0x40be,965,0x3ddc,225⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · left; exact afford (e:=0) (L:=10) (M:=76) (by omega) (by omega) (by omega) ⟨0x13684,0x9c40,0x143a,268,0x1f7db0,by decide +kernel⟩
      by_cases cost10 : E ≤ 12
      · have red := crop (m:=29) (n:=12) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=10) (m:=15) (by omega) (by omega) ⟨0x11765,0xa27e,0x300b,0x2243,0x1dd3f,0x39dff9,⟨0xe422,0x59a,0x3f30,965,0x3f24,241⟩,by decide +kernel⟩
      left; exact best (e:=13) (m:=16) (by omega) (by omega) ⟨0x111b9,0x9eaa,0x310e,0x2229,0x1cfd7,0x40b00b,⟨0xe7f6,0x548,0x43d9,0x3e9,0x4004,239⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · left; exact afford (e:=0) (L:=11) (M:=75) (by omega) (by omega) (by omega) ⟨0x13684,0x8e0c,0x12e9,281,0x1f7db0,by decide +kernel⟩
      by_cases cost11 : E ≤ 11
      · have red := crop (m:=29) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=11) (m:=16) (by omega) (by omega) ⟨0x116bf,0x97ff,0x2be2,0x1f86,0x170e2,0x3b96f7,⟨0xeea1,0x579,0x43ff,975,0x42d1,241⟩,by decide +kernel⟩
      left; exact best (e:=12) (m:=17) (by omega) (by omega) ⟨0x113e0,0x9473,0x2cd0,0x1f71,0x16cfb,0x3df3ba,⟨0xf22d,0x6e7,0x45f0,884,0x42fe,261⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · left; exact afford (e:=0) (L:=12) (M:=74) (by omega) (by omega) (by omega) ⟨0x13684,0x8236,0x11aa,306,0x1f7db0,by decide +kernel⟩
      left; exact best (e:=12) (m:=18) (by omega) (by omega) ⟨0x1145c,0x8a9e,0x290c,0x1d22,0x126f8,0x3ddbc5,⟨0xfc02,0x6c5,0x4938,884,0x42f9,276⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · left; exact afford (e:=0) (L:=13) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x7832,0xfab,378,0x1f7db0,by decide +kernel⟩
      left; exact afford (e:=13) (L:=13) (M:=66) (by omega) (by omega) (by omega) ⟨0x113df,0x7832,0xc85,441,0x3c78a2,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · have red := crop (m:=23) (n:=19) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=14) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x6f9c,0x1059,324,0x1f7db0,by decide +kernel⟩
      by_cases cost6 : E ≤ 13
      · left; exact afford (e:=6) (L:=14) (M:=72) (by omega) (by omega) (by omega) ⟨0x125b4,0x6f9c,0x1046,262,0x2d7470,by decide +kernel⟩
      left; exact afford (e:=14) (L:=14) (M:=66) (by omega) (by omega) (by omega) ⟨0x11016,0x6f9c,0xc85,382,0x3faff5,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=23) (n:=20) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=15) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x682b,0x10c4,279,0x1f7db0,by decide +kernel⟩
      by_cases cost5 : E ≤ 14
      · left; exact afford (e:=5) (L:=15) (M:=71) (by omega) (by omega) (by omega) ⟨0x12814,0x682b,0xf80,263,0x2b782c,by decide +kernel⟩
      left; exact afford (e:=15) (L:=15) (M:=66) (by omega) (by omega) (by omega) ⟨0x10c53,0x682b,0xc85,267,0x42e505,by decide +kernel⟩
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=23) (n:=22) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=16) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x61a8,0x1100,233,0x1f7db0,by decide +kernel⟩
      by_cases cost3 : E ≤ 5
      · have red := crop (m:=25) (n:=19) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=16) (M:=71) (by omega) (by omega) (by omega) ⟨0x12d9a,0x61a8,0xf80,267,0x26dee0,by decide +kernel⟩
      by_cases cost6 : E ≤ 15
      · left; exact afford (e:=6) (L:=16) (M:=70) (by omega) (by omega) (by omega) ⟨0x124d5,0x61a8,0xecb,224,0x2e2ed8,by decide +kernel⟩
      left; exact afford (e:=16) (L:=16) (M:=66) (by omega) (by omega) (by omega) ⟨0x10895,0x61a8,0xc85,289,0x4617b4,by decide +kernel⟩
    · by_cases cost0 : E ≤ 1
      · have red := crop (m:=23) (n:=23) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=17) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x5bea,0x1121,182,0x1f7db0,by decide +kernel⟩
      by_cases cost2 : E ≤ 2
      · have red := crop (m:=24) (n:=22) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=2) (L:=17) (M:=72) (by omega) (by omega) (by omega) ⟨0x13070,0x5bea,0x1046,155,0x2484c4,by decide +kernel⟩
      by_cases cost3 : E ≤ 4
      · have red := crop (m:=25) (n:=20) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=17) (M:=71) (by omega) (by omega) (by omega) ⟨0x12d6c,0x5bea,0xf80,193,0x27055d,by decide +kernel⟩
      by_cases cost5 : E ≤ 5
      · have red := crop (m:=26) (n:=19) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=5) (L:=17) (M:=70) (by omega) (by omega) (by omega) ⟨0x12771,0x5bea,0xecb,172,0x2c00c0,by decide +kernel⟩
      by_cases cost6 : E ≤ 16
      · left; exact afford (e:=6) (L:=17) (M:=69) (by omega) (by omega) (by omega) ⟨0x12479,0x5bea,0xe27,173,0x2e7b96,by decide +kernel⟩
      left; exact afford (e:=17) (L:=17) (M:=68) (by omega) (by omega) (by omega) ⟨0x104dd,0x5bea,0xd90,344,0x4947eb,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have cut : S < 24 := by
          by_contra! bad
          exact sup.trim (n:=24) (h:=6) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=18) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x56cf,0x1121,101,0x1f7db0,by decide +kernel⟩
      left; exact afford (e:=1) (L:=18) (M:=72) (by omega) (by omega) (by omega) ⟨0x1336a,0x56cf,0x1046,116,0x220daa,by decide +kernel⟩
lemma plan24 (p : 1 ≤ Z) (q : Z*(Z+3) < 24) : Plan 24 Z (Tundra.gate 24 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test24z1,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 9 ≤ d
    · left; exact afford (e:=0) (L:=9) (M:=22) (by omega) (by omega) (by omega) ⟨0x13b30,0x56cf,0x1036,426,0x10e1f4,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      by_cases cost3 : E ≤ 4
      · exact (sup.three (by omega) (by omega) (by omega)).elim
      by_cases cost5 : E ≤ 13
      · have red := crop (m:=22) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=5) (m:=2) (l:=18) (by omega) (by omega) (by omega) ⟨0x1295a,0x64f3,0x18121,0x1f161b,by decide +kernel⟩
      left; exact spear (e:=14) (by omega) ⟨0x10f7a,0x64f3,0x16741,0x3406eb,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x138e5,0x50f1,0x17bc1,0x12b2f3,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x138fa,0x438e,0x16dd4,0x12a1f9,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x1390a,0x39f7,0x163e0,0x1295b1,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x13915,0x32c3,0x15c60,0x128c99,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x13a14,0x411b,0xb7dc,0x11c30c,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test24z2,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 15 ≤ d
    · left; exact afford (e:=0) (L:=15) (M:=45) (by omega) (by omega) (by omega) ⟨0x13702,0x4e20,0x102c,175,0x16a196,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 3
      · omega
      exact (sup.banned (p:=1) (q:=0) (u:=0) (v:=18) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 4
      · omega
      by_cases cost5 : E ≤ 7
      · have red := crop (m:=23) (n:=16) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=5) (m:=5) (l:=14) (by omega) (by omega) (by omega) ⟨0x1211e,0x438e,0x2dc98,0x27a27b,by decide +kernel⟩
      left; exact spear (e:=8) (by omega) ⟨0x11702,0x438e,0x2d27c,0x2f95b1,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · omega
      by_cases cost6 : E ≤ 15
      · have red := crop (m:=25) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=6) (m:=8) (by omega) (by omega) ⟨0x121f9,0xf074,0x4124,0x3640,0x1f695,0x27b286,⟨0x962c,0x743,0x2383,925,0x2886,206⟩,by decide +kernel⟩
      left; exact spear (e:=16) (by omega) ⟨0xffc9,0x4e20,0x23849,0x42184f,by decide +kernel⟩
    · by_cases cost0 : E ≤ 6
      · omega
      left; exact best (e:=7) (m:=10) (by omega) (by omega) ⟨0x122f7,0xdbc5,0x3aa5,0x2f6e,0x1ba61,0x29bcfe,⟨0xaadb,0x66a,0x2904,905,0x2a8c,230⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=23) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x135db,0xe163,0x305c,0x2ac9,0x1a713,0x186a58,⟨0xa53d,0x834,0x2069,838,0x28b8,211⟩,by decide +kernel⟩
      left; exact afford (e:=9) (L:=8) (M:=43) (by omega) (by omega) (by omega) ⟨0x11fd1,0x927c,0xebd,584,0x28a74f,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · omega
      left; exact afford (e:=9) (L:=9) (M:=43) (by omega) (by omega) (by omega) ⟨0x11e27,0x8236,0xec4,514,0x29f5f3,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · left; exact afford (e:=0) (L:=10) (M:=53) (by omega) (by omega) (by omega) ⟨0x13702,0x7530,0x1a20,282,0x16a196,by decide +kernel⟩
      left; exact afford (e:=10) (L:=10) (M:=43) (by omega) (by omega) (by omega) ⟨0x11a06,0x7530,0xec4,430,0x2d34c0,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · left; exact afford (e:=0) (L:=11) (M:=52) (by omega) (by omega) (by omega) ⟨0x13702,0x6a89,0x1843,262,0x16a196,by decide +kernel⟩
      left; exact afford (e:=11) (L:=11) (M:=43) (by omega) (by omega) (by omega) ⟨0x115f0,0x6a89,0xec4,343,0x306e98,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · left; exact afford (e:=0) (L:=12) (M:=51) (by omega) (by omega) (by omega) ⟨0x13702,0x61a8,0x16a5,244,0x16a196,by decide +kernel⟩
      left; exact afford (e:=12) (L:=12) (M:=43) (by omega) (by omega) (by omega) ⟨0x111e2,0x61a8,0xec4,366,0x33a3d2,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · left; exact afford (e:=0) (L:=13) (M:=50) (by omega) (by omega) (by omega) ⟨0x13702,0x5a25,0x153a,229,0x16a196,by decide +kernel⟩
      left; exact afford (e:=13) (L:=13) (M:=43) (by omega) (by omega) (by omega) ⟨0x10dde,0x5a25,0xec4,388,0x36d459,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · left; exact afford (e:=0) (L:=14) (M:=49) (by omega) (by omega) (by omega) ⟨0x13702,0x53b5,0x13fb,215,0x16a196,by decide +kernel⟩
      left; exact afford (e:=14) (L:=14) (M:=43) (by omega) (by omega) (by omega) ⟨0x109e3,0x53b5,0xec4,410,0x3a003f,by decide +kernel⟩
  · refine ⟨8,20,Or.inr (by decide +kernel),Reed.test24z3,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 18 ≤ d
    · left; exact afford (e:=0) (L:=18) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x56cf,0x142b,48,0x1e5afa,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 7
      · left; exact afford (e:=0) (L:=8) (M:=74) (by omega) (by omega) (by omega) ⟨0x13cad,0xc350,0x1579,404,0x1e5afa,by decide +kernel⟩
      exact (sup.banned (p:=1) (q:=1) (u:=5) (v:=9) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 8
      · left; exact afford (e:=0) (L:=9) (M:=73) (by omega) (by omega) (by omega) ⟨0x13cad,0xad9d,0x139b,424,0x1e5afa,by decide +kernel⟩
      exact (sup.banned (p:=10) (q:=3) (u:=24) (v:=106) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 9
      · left; exact afford (e:=0) (L:=10) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x9c40,0xe4f,587,0x1e5afa,by decide +kernel⟩
      exact (sup.ten (by omega)).elim
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=20) (n:=21) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=11) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x8e0c,0x10b1,460,0x1e5afa,by decide +kernel⟩
      by_cases cost3 : E ≤ 10
      · left; exact afford (e:=3) (L:=11) (M:=71) (by omega) (by omega) (by omega) ⟨0x13442,0x8e0c,0x1246,365,0x24a322,by decide +kernel⟩
      by_cases cost11 : E ≤ 15
      · by_cases hit : 28 ≤ S
        · exact (sup.rich hit (by decide) (by decide) (by omega)).elim
        left; exact best (e:=11) (m:=15) (by omega) (by omega) ⟨0x11972,0x95dd,0x2afb,0x1f9b,0x1457a,0x3a286a,⟨0xf0c3,0x7e8,0x4233,923,0x46ed,278⟩,by decide +kernel⟩
      left; exact best (e:=16) (m:=17) (by omega) (by omega) ⟨0x10d2a,0x8ea0,0x2ce9,0x1f6e,0x13528,0x459f0c,⟨0xf800,0x709,0x4c8d,0x3f4,0x4778,290⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=20) (n:=21) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=12) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x8236,0x11f1,386,0x1e5afa,by decide +kernel⟩
      by_cases cost3 : E ≤ 11
      · left; exact afford (e:=3) (L:=12) (M:=70) (by omega) (by omega) (by omega) ⟨0x133d7,0x8236,0xf6d,466,0x24f2b5,by decide +kernel⟩
      by_cases cost12 : E ≤ 15
      · by_cases hit : 28 ≤ S
        · exact (sup.rich hit (by decide) (by decide) (by omega)).elim
        left; exact afford (e:=12) (L:=12) (M:=65) (by omega) (by omega) (by omega) ⟨0x11a2b,0x8236,0xcbb,556,0x386201,by decide +kernel⟩
      left; exact afford (e:=16) (L:=12) (M:=63) (by omega) (by omega) (by omega) ⟨0x10f24,0x8236,0xbe7,591,0x40dc94,by decide +kernel⟩
    · by_cases cost0 : E ≤ 1
      · have red := crop (m:=20) (n:=22) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=13) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x7832,0x129d,336,0x1e5afa,by decide +kernel⟩
      by_cases cost2 : E ≤ 4
      · have red := crop (m:=22) (n:=19) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=2) (m:=12) (by omega) (by omega) ⟨0x13552,0x9439,0x1fa5,0x1b9e,0x11ed2,0x249806,⟨0xf267,0x7f9,0x31a9,857,0x4042,250⟩,by decide +kernel⟩
      by_cases cost5 : E ≤ 12
      · left; exact afford (e:=5) (L:=13) (M:=69) (by omega) (by omega) (by omega) ⟨0x12d73,0x7832,0x10a6,351,0x29bf66,by decide +kernel⟩
      by_cases cost13 : E ≤ 15
      · by_cases hit : 28 ≤ S
        · exact (sup.rich hit (by decide) (by decide) (by omega)).elim
        left; exact afford (e:=13) (L:=13) (M:=65) (by omega) (by omega) (by omega) ⟨0x115ee,0x7832,0xe07,414,0x3ba247,by decide +kernel⟩
      left; exact afford (e:=16) (L:=13) (M:=63) (by omega) (by omega) (by omega) ⟨0x10d5c,0x7832,0xce8,463,0x423cdf,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have red := crop (m:=20) (n:=23) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=14) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x6f9c,0x1319,293,0x1e5afa,by decide +kernel⟩
      by_cases cost1 : E ≤ 2
      · have red := crop (m:=21) (n:=21) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=1) (L:=14) (M:=71) (by omega) (by omega) (by omega) ⟨0x1397f,0x6f9c,0x10bf,383,0x20b901,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have red := crop (m:=22) (n:=20) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=14) (M:=70) (by omega) (by omega) (by omega) ⟨0x13331,0x6f9c,0x117b,312,0x256fa6,by decide +kernel⟩
      by_cases cost4 : E ≤ 5
      · have red := crop (m:=23) (n:=18) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=4) (L:=14) (M:=69) (by omega) (by omega) (by omega) ⟨0x13010,0x6f9c,0xf64,414,0x27c85b,by decide +kernel⟩
      by_cases cost6 : E ≤ 13
      · left; exact afford (e:=6) (L:=14) (M:=68) (by omega) (by omega) (by omega) ⟨0x129dc,0x6f9c,0xfe7,350,0x2c746a,by decide +kernel⟩
      left; exact afford (e:=14) (L:=14) (M:=63) (by omega) (by omega) (by omega) ⟨0x111b6,0x6f9c,0xbce,552,0x3ee06a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have cut : S < 21 := by
          by_contra! bad
          exact sup.trim (n:=23) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=15) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x682b,0x136b,253,0x1e5afa,by decide +kernel⟩
      by_cases cost1 : E ≤ 1
      · have red := crop (m:=21) (n:=22) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=1) (L:=15) (M:=71) (by omega) (by omega) (by omega) ⟨0x13968,0x682b,0x11a5,325,0x20c9c6,by decide +kernel⟩
      by_cases cost2 : E ≤ 2
      · have red := crop (m:=22) (n:=21) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=2) (m:=14) (by omega) (by omega) ⟨0x135b2,0x7d3f,0x1a59,0x184a,0xaa20,0x242d54,⟨0x10961,0x74f,0x3695,833,0x3f24,235⟩,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=20) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=15) (M:=70) (by omega) (by omega) (by omega) ⟨0x132ee,0x682b,0x11cd,254,0x25a1a7,by decide +kernel⟩
      by_cases cost4 : E ≤ 4
      · have red := crop (m:=23) (n:=19) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=4) (L:=15) (M:=69) (by omega) (by omega) (by omega) ⟨0x12fb8,0x682b,0x1088,326,0x280ae0,by decide +kernel⟩
      by_cases cost5 : E ≤ 5
      · have red := crop (m:=24) (n:=18) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=5) (m:=16) (by omega) (by omega) ⟨0x12bfe,0x7661,0x1bc4,0x1831,0x88b1,0x2b9d3e,⟨0x1103f,0x661,0x3ede,896,0x40d2,232⟩,by decide +kernel⟩
      by_cases cost6 : E ≤ 6
      · have cut : S < 25 := by
          by_contra! bad
          exact sup.trim (n:=17) (h:=8) (p:=4) (q:=8) (u:=6) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=6) (L:=15) (M:=68) (by omega) (by omega) (by omega) ⟨0x12959,0x682b,0x1022,299,0x2cd7ee,by decide +kernel⟩
      by_cases cost7 : E ≤ 14
      · left; exact afford (e:=7) (L:=15) (M:=67) (by omega) (by omega) (by omega) ⟨0x12630,0x682b,0xf2e,357,0x2f3bcd,by decide +kernel⟩
      left; exact afford (e:=15) (L:=15) (M:=63) (by omega) (by omega) (by omega) ⟨0x10d86,0x682b,0xce8,270,0x421c27,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have cut : S < 21 := by
          by_contra! bad
          exact sup.trim (n:=23) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=16) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x61a8,0x13aa,207,0x1e5afa,by decide +kernel⟩
      by_cases cost1 : E ≤ 1
      · have cut : S < 22 := by
          by_contra! bad
          exact sup.trim (n:=22) (h:=7) (p:=28) (q:=68) (u:=30) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=1) (L:=16) (M:=71) (by omega) (by omega) (by omega) ⟨0x13955,0x61a8,0x1250,270,0x20d859,by decide +kernel⟩
      by_cases cost2 : E ≤ 2
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=21) (h:=7) (p:=18) (q:=42) (u:=20) bad (by omega) (by omega) (by decide +kernel)
        left; exact best (e:=2) (m:=15) (by omega) (by omega) ⟨0x135ae,0x7226,0x17e0,0x16ed,0x66ae,0x23ef34,⟨0x1147a,0x70c,0x3912,838,0x3f41,222⟩,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=20) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=16) (M:=70) (by omega) (by omega) (by omega) ⟨0x132b4,0x61a8,0x11ed,200,0x25cd62,by decide +kernel⟩
      by_cases cost4 : E ≤ 4
      · have cut : S < 24 := by
          by_contra! bad
          exact sup.trim (n:=19) (h:=7) (p:=28) (q:=68) (u:=30) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=4) (L:=16) (M:=69) (by omega) (by omega) (by omega) ⟨0x12f6a,0x61a8,0x10fb,250,0x284529,by decide +kernel⟩
      by_cases cost5 : E ≤ 5
      · have cut : S < 25 := by
          by_contra! bad
          exact sup.trim (n:=18) (h:=7) (p:=18) (q:=42) (u:=20) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=5) (L:=16) (M:=68) (by omega) (by omega) (by omega) ⟨0x12c25,0x61a8,0xe58,431,0x2abb0b,by decide +kernel⟩
      by_cases cost6 : E ≤ 6
      · have cut : S < 25 := by
          by_contra! bad
          exact sup.trim (n:=17) (h:=8) (p:=4) (q:=8) (u:=6) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=6) (L:=16) (M:=68) (by omega) (by omega) (by omega) ⟨0x128e5,0x61a8,0x1022,230,0x2d2f14,by decide +kernel⟩
      by_cases cost7 : E ≤ 7
      · have cut : S < 26 := by
          by_contra! bad
          exact sup.trim (n:=16) (h:=7) (p:=4) (q:=8) (u:=6) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=7) (L:=16) (M:=67) (by omega) (by omega) (by omega) ⟨0x125aa,0x61a8,0xf5d,281,0x2fa149,by decide +kernel⟩
      by_cases cost8 : E ≤ 15
      · left; exact best (e:=8) (m:=19) (by omega) (by omega) ⟨0x12247,0x6689,0x1a65,0x16c4,0x22c7,0x32bef0,⟨0x12017,0x58e,0x49f4,935,0x4272,220⟩,by decide +kernel⟩
      left; exact afford (e:=16) (L:=16) (M:=64) (by omega) (by omega) (by omega) ⟨0x1095d,0x61a8,0xd72,296,0x45559b,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have cut : S < 21 := by
          by_contra! bad
          exact sup.trim (n:=23) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=17) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x5bea,0x141b,111,0x1e5afa,by decide +kernel⟩
      by_cases cost1 : E ≤ 1
      · have cut : S < 22 := by
          by_contra! bad
          exact sup.trim (n:=22) (h:=7) (p:=28) (q:=68) (u:=30) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=1) (L:=17) (M:=71) (by omega) (by omega) (by omega) ⟨0x13944,0x5bea,0x12ca,187,0x20e538,by decide +kernel⟩
      by_cases cost2 : E ≤ 2
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=21) (h:=7) (p:=18) (q:=42) (u:=20) bad (by omega) (by omega) (by decide +kernel)
        left; exact best (e:=2) (m:=16) (by omega) (by omega) ⟨0x135a6,0x6728,0x1574,0x15b8,0x2277,0x23afde,⟨0x11f78,0x6d2,0x3b86,835,0x3f67,211⟩,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=20) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=17) (M:=70) (by omega) (by omega) (by omega) ⟨0x13280,0x5bea,0x11ed,115,0x25f404,by decide +kernel⟩
      by_cases cost4 : E ≤ 4
      · have cut : S < 24 := by
          by_contra! bad
          exact sup.trim (n:=19) (h:=7) (p:=28) (q:=68) (u:=30) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=4) (L:=17) (M:=69) (by omega) (by omega) (by omega) ⟨0x12f26,0x5bea,0x10fb,132,0x28787b,by decide +kernel⟩
      left; exact afford (e:=5) (L:=17) (M:=68) (by omega) (by omega) (by omega) ⟨0x12bd0,0x5bea,0x1022,144,0x2afb2d,by decide +kernel⟩
lemma checked (hr : 24 ≤ r) (ur : r < 27) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (Tundra.gate r Z) := by
  interval_cases r
  · exact plan24 p q
  · exact plan25 p q
  · exact plan26 p q
end Larch
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Pecan
open Arcs Sprig
variable {R : W → W → Prop}
variable {c : ℝ} {i j : V}
def leads (D : Arcs V W) (i : V) (e f : W) : Prop := D.fst f=i → D.fst e=i
lemma early (D : Arcs V W) (i : V) : Early (leads D i) := by
  intro P ne
  by_cases h : ∃ e ∈ P,D.fst e=i
  · obtain ⟨e,he,g⟩ := h
    exact ⟨e,he,fun _ _ _ => g⟩
  obtain ⟨e,he⟩ := ne
  exact ⟨e,he,fun f hf w => (h ⟨f,hf,w⟩).elim⟩
def keep (D : Arcs V W) (G : Web V) (i : V) (e f : W) : ℝ :=
  if D.fst e=i then G.hit i (D.snd f) else 0
lemma edge (D : Arcs V W) (G : Web V) (i : V) (e f : W) :
    (D.ordered G (leads D i)).hit (.inr e) (.inr f)+keep D G i e f + keep D G i f e ≤
      G.hit (D.fst e) (D.fst f)+G.hit (D.fst e) (D.snd f)+G.hit (D.snd e) (D.fst f) := by
  unfold keep
  split_ifs with a b b
  · rw [a,b,Web.self,G.flip (D.snd e)]
    linarith only [(D.ordered G (leads D i)).ub (.inr e) (.inr f)]
  · have g := D.pair_count (R:=leads D i) (i:=e) (j:=f) G (fun t => b (t a))
    rw [a] at g ⊢
    linarith only [g]
  · have g := D.pair_count (R:=leads D i) (i:=f) (j:=e) G (fun t => a (t b))
    rw [Web.flip,G.flip (D.fst f),G.flip (D.snd f)] at g
    rw [b] at g ⊢
    rw [G.flip i (D.snd e)]
    linarith only [g]
  rw [add_zero,add_zero]
  have x := G.nn (D.fst e) (D.fst f)
  have y := G.nn (D.fst e) (D.snd f)
  have z := G.nn (D.snd e) (D.fst f)
  by_cases g : (D.ordered G (leads D i)).link (.inr e) (.inr f)
  · rw [Web.on g]
    rcases g with g|g|g
    · linarith only [Web.on g,y,z]
    · linarith only [Web.on g.2,x,z]
    linarith only [Web.on g.2,x,y]
  rw [Web.off g]
  exact add_nonneg (add_nonneg x y) z
lemma save (h : D.Ready G Y) (q : Scatter D F C c) (cl : Full G C)
    (dj : Disjoint F C) (hi : i ∈ F) :
    D.inside G (leads D i) D.wt + (D.total^2+2*D.pay i*load G C D.pay i) ≤
      sq G Y D.pay := by
  let p := gather D.E D.fst D.wt
  let s := gather D.E D.snd D.wt
  have left : D.pay i=p i := by
    rw [pay,both,Pi.add_apply,Pool.avoid D.wt (f:=D.snd) (i:=i)
      (fun e he h => disjoint_left.mp dj hi (h ▸ q.back _ he)),add_zero]
  have right (j : V) (hj : j ∈ C) : D.pay j=s j := by
    rw [pay,both,Pi.add_apply,Pool.avoid D.wt (f:=D.fst) (i:=j)
      (fun e he h => disjoint_right.mp dj hj (h ▸ q.front _ he)),zero_add]
  have g : load G C D.pay i = ∑ e ∈ D.E,D.wt e*G.hit i (D.snd e) := by
    rw [load,sum_congr rfl fun j hj => by rw [right j hj]]
    exact gather_sum q.back _ _
  have e : (∑ e ∈ D.E,∑ f ∈ D.E,D.wt e*D.wt f*keep D G i e f)=D.pay i*load G C D.pay i := by
    rw [left,g]
    unfold p gather
    rw [sum_mul]
    apply sum_congr rfl
    intro e _
    by_cases h : D.fst e=i <;> simp [keep,h,mul_sum,mul_assoc]
  have f : (∑ e ∈ D.E,∑ f ∈ D.E,D.wt e*D.wt f*keep D G i f e)=D.pay i*load G C D.pay i := by
    rw [sum_comm,← e]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (D.wt _)]
  have rect_eq {f g : W → V} (ff : ∀ e ∈ D.E, f e ∈ Y) (gg : ∀ e ∈ D.E, g e ∈ Y) :
      rect G Y Y (gather D.E f D.wt) (gather D.E g D.wt) =
        ∑ e ∈ D.E, ∑ j ∈ D.E, D.wt e * D.wt j * G.hit (f e) (g j) := by
    rw [rect_load,gather_sum ff]
    apply sum_congr rfl
    intro i _
    rw [load,gather_sum gg,mul_sum]
    simp only [mul_assoc]
  have a : rect G Y Y s s=D.total^2 := by
    rw [rect_eq h.right h.right,total,pow_two,sum_mul]
    apply sum_congr rfl
    intro e he
    rw [mul_sum]
    exact sum_congr rfl fun f hf => by rw [G.on (cl _ (q.back _ he) _ (q.back _ hf)),mul_one]
  have b : sq G Y D.pay = rect G Y Y p p+rect G Y Y p s+rect G Y Y s p+D.total^2 := by
    change rect G Y Y (p+s) (p+s)=_
    rw [rect_add,rect_sym G Y Y p (p+s),rect_add,rect_sym G Y Y s (p+s),rect_add,a]
    ring
  rw [b]
  suffices D.inside G (leads D i) D.wt+D.pay i*load G C D.pay i+D.pay i*load G C D.pay i ≤
       rect G Y Y p p+rect G Y Y p s+rect G Y Y s p by linarith only [this]
  unfold p s
  nth_rw 1 [← e]
  rw [← f,rect_eq h.left h.left,rect_eq h.left h.right,rect_eq h.right h.left]
  simp only [inside,← sum_add_distrib]
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (edge D G i a b) (mul_nonneg (h.pos.nn _ ha) (h.pos.nn _ hb))
open Gem Quartz Local617 Sprig.Scatter
variable {N : SimpleGraph V} {pay : Gate} {Z H : ℕ}
def value (D : Arcs V W) (G : Web V) (Y C : Finset V) (w : V → ℝ) (i : V) :=
    (D.total^2+2*D.pay i*load G C D.pay i)+
      gone G Y ((fun _ => 1)-D.pay)+2*D.margin Y (fun _ => 1) w
lemma boost (P : Pivot N X 25 1 3 a δ pay) (O : Orbit N X C Y F 25 1 3)
    (fund : 3=∑ j ∈ C,excess N X 25 1 j) (q : Scatter D F C 0.25807)
    (hi : i ∈ F) (hj : j ∈ F) (ne : j ≠ i)
    (di : Gem.holes N C i=3) (dj : 22 ≤ Gem.holes N C j)
    (v : (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ)
    (eq : D.total=1.76334) (lb : 0.77419 ≤ D.pay i) :
    19.13 ≤ value D (fromGraph N) Y C (excess N X 25 1) i := by
  let G := fromGraph N
  let w := excess N X 25 1
  let u := (fun _ : V => (1:ℝ))-D.pay
  let L := load G C D.pay
  let m k := ∑ j ∈ C,u j*(1-G.hit k j)
  have rd := ready P.pd v
  have nu : Nonneg Y u := fun k hk => sub_nonneg.mpr (Sprig.cap P.pd v hk)
  have nw : Nonneg Y w := (excess_nn P.mi).mono O.sub
  have z : 3=∑ j ∈ C,w j := fund
  have gap (k : V) (hk : k ∈ F) (t : ℕ) (pt : 0<t) (d : t ≤ Gem.holes N C k) :
      23-3/(t:ℝ)-1.76334+L k ≤ m k+w k := by
    obtain ⟨j,hj,n,l⟩ := Oak.average G O.sc nw pt d
    rw [← z] at l
    have p := Quartz.pair (Z:=1) P.core (O.sc.trans O.sub) (O.sub (O.sf hk))
      (O.sub (O.sc hj)) (disjoint_left.mp O.sides hk) n (O.cl _ hj)
    have b := O.size
    rify at b
    norm_num at p
    have a := Oak.owed G q O.sides k
    change ((Pool.holes G C k).card:ℝ)+L k=m k+D.total at a
    simp only [w,G] at a l ⊢
    linarith only [b,p,l,a,eq]
  have ui := nu i (O.sf hi)
  have uj := nu j (O.sf hj)
  have one : u i*(23-3/(3:ℝ)-1.76334+L i) ≤ u i*(m i+w i) :=
    mul_le_mul_of_nonneg_left (gap _ hi 3 (by decide) di.ge) ui
  have two' : u j*(23-3/(22:ℝ)-1.76334+L j) ≤ u j*(m j+w j) :=
    mul_le_mul_of_nonneg_left (gap _ hj 22 (by decide) dj) uj
  have pi : 0.98913 ≤ L i := by
    have h := Oak.earn q O.sides G i
    change D.total-0.25807*(Gem.holes N C i:ℝ) ≤ L i at h
    rw [di,eq] at h
    norm_num at h ⊢
    exact h
  have pj : 0 ≤ u j*L j := mul_nonneg uj (sum_nonneg fun k _ => mul_nonneg (rd.pay_nn _) (G.nn ..))
  have cost : (1-0.25807)*3 ≤ ∑ k ∈ C,u k*w k := by
    rw [z,mul_sum]
    exact sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_right (sub_le_sub_left (q.top _ hk) _) (nw k (O.sc hk))
  have f : F={i,j} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩)
    rw [card_pair ne.symm,O.count]
  have total := q.front_sum O.sides
  have x := two (G:=G) O (v:=u) nu
  have a : missing G F C u=∑ k ∈ F,u k*m k := by
    simp only [missing,m,mul_sum,mul_assoc]
  rw [a] at x
  have e : D.margin Y (fun _ => 1) w = (∑ k ∈ F,u k*w k)+∑ k ∈ C,u k*w k := by
    rw [margin,O.add]
    rfl
  have n : i ∉ ({j}:Finset V) := by simp [ne.symm]
  rw [f,sum_insert n,sum_singleton] at x e total
  change 19.13 ≤ D.total^2+2*D.pay i*L i+gone G Y u+2*D.margin Y (fun _ => 1) w
  rw [eq,e]
  dsimp only [u,Pi.sub_apply] at one two' pj cost total x ⊢
  linarith only [x,one,two',pi,pj,cost,total,eq,lb]
open Pool
def Exact (G : Web V) (Y F C : Finset V) (δ c p : ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), Scatter D F C c ∧
    (D.scale δ).Valid G Y (fun _ => δ) δ ∧ D.total=p
lemma realize {a b : ℝ} (pd : 0 < δ) (ud : δ ≤ 1) (pa : 0 < a) (la : a ≤ b)
    (x : Bunch G Y F C δ c b) : Exact G Y F C δ c a := by
  obtain ⟨W,v,D,q,h,u⟩ := x
  let s := a/D.total
  have p := pa.trans_le (la.trans u)
  have l : s ≤ 1 := (div_le_one p).mpr (la.trans u)
  refine ⟨_,v,D.scale s,q.cut (ready pd h) s l,?_,?_⟩
  · rw [exchange]
    exact h.scale_of ud (div_pos pa p) l
  rw [scale_total]
  exact div_mul_cancel₀ _ p.ne'
lemma fuse {I J : Finset V} {a b : ℝ}
    (x : Exact G Y F C δ c a) (y : Exact G Y I J δ c b)
    (sep : Disjoint (F∪C) (I∪J)) (dis : Disjoint F C) (si : F={i}) :
    ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), Scatter D (F∪I) (C∪J) c ∧
      (D.scale δ).Valid G Y (fun _ => δ) δ ∧ D.total=a+b ∧ D.pay i=a := by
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
  refine ⟨_,inferInstance,join D E,⟨?_,?_,?_⟩,?_,?_,?_⟩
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
  · rw [join_total,d₀,e₀]
  have di := d.front_sum dis
  rw [si,sum_singleton] at di
  rw [Arcs.pay,join_load,Pi.add_apply,
    we.outside _ (disjoint_left.mp sep (mem_union_left _ (show i ∈ F by simp [si]))),add_zero]
  exact di.trans d₀
theorem packet [Fintype V] (P : Pivot N X 25 1 3 a δ pay) (O : Orbit N X C Y F 25 1 3)
    (hi : i ∈ F) (di : Gem.holes N C i=3) (s : cnt N F C ≤ 23)
    (fund : 3=∑ j ∈ C,excess N X 25 1 j) :
    ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), Scatter D F C 0.25807 ∧
      (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ ∧ D.total=1.76334 ∧
      19.13 ≤ value D (fromGraph N) Y C (excess N X 25 1) i := by
  let S := Pool.holes (fromGraph N) C i
  let T := C\S
  let I := F.erase i
  have d₀ : S.card=3 := di
  have cc : C.card=24 := by have := O.size;omega
  have sc : S ⊆ C := filter_subset ..
  have n : I.card=1 := by
    have g := card_erase_add_one hi
    rw [O.count] at g
    exact Nat.succ.inj g
  obtain ⟨j,ij⟩ := card_eq_one.mp n
  have h : j ∈ I := by simp [ij]
  obtain ⟨ne,hj⟩ := mem_erase.mp h
  have dj : 22 ≤ Gem.holes N C j := by
    have g := Maple.orbit_sum O
    rw [Cedar.miss,← add_sum_erase _ _ hi,show F.erase i={j} from ij,sum_singleton,di] at g
    omega
  have u := Oak.portion P O (singleton_subset_iff.mpr hi) sc (by simp) (by simp [cc])
  have v := Oak.portion P O (S:=I) (T:=T) (erase_subset _ _) sdiff_subset (by omega) (by omega)
  have b := Oak.precise u (show (0:ℝ)<3 by norm_num) (c:=0.25807) (by
    intro t ht
    rw [mem_singleton] at ht
    have l : Pool.holes (fromGraph N) S i = S :=
      filter_eq_self.mpr fun _ h => (mem_filter.mp h).2
    rw [ht,l,d₀]
    norm_num) (by norm_num [unitCost,cc])
  have f : 19 ≤ (Pool.holes (fromGraph N) T j).card := by
    have sc : Pool.holes (fromGraph N) C j ⊆ Pool.holes (fromGraph N) T j ∪ S := by
      intro x hx
      obtain ⟨k,no⟩ := mem_filter.mp hx
      by_cases h : x ∈ S
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨k,h⟩,no⟩)
    have w := (card_le_card sc).trans (card_union_le _ _)
    unfold Gem.holes at dj
    omega
  have a := Sprig.fixed v (show (0:ℝ)<19 by norm_num) (c:=0.25807)
    (by
      intro k hk
      rw [ij,mem_singleton] at hk
      rw [hk]
      exact_mod_cast f) (by norm_num [n])
  have sep : Disjoint ({i}∪S) (I∪T) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    refine ⟨⟨?_,O.sides.mono (singleton_subset_iff.mpr hi) sdiff_subset⟩,
      O.sides.symm.mono sc (erase_subset _ _),?_⟩
    · exact disjoint_singleton_left.mpr (notMem_erase _ _)
    exact disjoint_sdiff_self_right
  have w := fuse (realize P.pd P.ud (show (0:ℝ)<0.77419 by norm_num) (by norm_num [Sprig.star,cc]) b)
    (realize P.pd P.ud (show (0:ℝ)<0.98915 by norm_num) (by norm_num [Sprig.star,cc,n]) a)
    sep (O.sides.mono (singleton_subset_iff.mpr hi) sc) (i:=i) rfl
  rw [show {i} ∪ I = F by simp [I,hi],show S∪T=C by exact union_sdiff_of_subset sc] at w
  obtain ⟨W,inst,D,q,v,eq,l⟩ := w
  have eq' : D.total=1.76334 := by rw [eq]; norm_num
  exact ⟨W,inst,D,q,v,eq',boost P O fund q hi hj ne di dj v eq' l.ge⟩
lemma drop {score : ℝ} (h : D.Valid G Y w δ) (sub : Y ⊆ X)
    (nw : Nonneg X w) (a : ℕ)
    {z : ℝ} (n : (∑ i ∈ Y, w i) = 1+z)
    (save : D.inside G R D.wt + score ≤ sq G Y D.pay) :
    energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
      2*D.total + z^2 - 4*D.total^2 + score + gone G Y (w-D.pay) +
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
lemma scale_value (D : Arcs V W) (G : Web V) (Y C : Finset V) (w : V → ℝ) (i : V) (δ : ℝ) :
    let E := D.scale δ
    δ^2*value D G Y C w i =
      (E.total^2+2*E.pay i*load G C E.pay i)+gone G Y ((fun _ => δ)-E.pay)+
        2*E.margin Y (fun _ => δ) (fun k => δ*w k) := by
  intro E
  have l : load G C E.pay i=δ*load G C D.pay i := by
    simp only [E,load,scale_pay,mul_sum,mul_assoc]
  have x : gone G Y ((fun _ => δ)-E.pay)=δ^2*gone G Y ((fun _ => 1)-D.pay) := by
    simp only [gone_rows,E,Pi.sub_apply,scale_pay,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h : E.margin Y (fun _ => δ) (fun k => δ*w k)=δ^2*D.margin Y (fun _ => 1) w := by
    simp only [margin,E,scale_pay,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [l,x,h,value]
  simp only [E,scale_pay,scale_total]
  ring
end Pecan
namespace Tundra
open Arcs Glacier Wall
open Bay.Slate (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}
theorem lead (hHolds : ∀ b, Glacier.Holds δ b) [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (pa : 0 < a)
    (p : Span δ) (rate : (r:ℝ)*δ=1)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X,w i) = ((a+1:ℕ):ℝ)+δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (z0 : z=(Z:ℝ)*δ) (ok : price r Z A c k)
    (v : D.Valid G (row G X x) w δ)
    (eq : D.total = z+unit A*δ)
    {R : W → W → Prop} (er : Early R) {score : ℝ}
    (s : D.inside G R D.wt + score ≤ sq G (row G X x) D.pay)
    (bonus : (4-unit c)*D.total^2 + unit k*δ^2 ≤
      score+gone G (row G X x) (w-D.pay)+
      2*D.margin (row G X x) w (surplus G X w z)) : False := by
  have sub := row_sub G X x
  have t := v.ordered_step h hx er
  obtain ⟨u,uc⟩ := check p rate ok (t.energy_nn pa) z0 eq (by
    linarith only [Pecan.drop v sub h.pos.nn a n (R:=R) s,bonus,en])
  have line := v.new_length sub w l
  have ef := Climb.def_le h sub v
  have nt := v.defect_nn (fun i hi => h.len _ (sub hi))
  rw [lt] at line ef
  rw [le_antisymm ef nt,zero_add,sub_zero] at line
  have norm : ((a+1:ℕ):ℝ)+δ-(1+z)+D.total-(a:ℝ)=(1+unit A)*δ := by
    rw [eq,Nat.cast_add,Nat.cast_one]
    ring
  have b := hHolds a t (v.box box sub R) (gap.update v.toReady sub) (ir.step v.toReady sub h.len R) pa (by
    unfold Safe
    rw [line,D.new_total sub,size,n,norm]
    exact ⟨by linarith only [u,show 0 ≤ (1+unit A)*δ by unfold unit; have := p.pd; positivity],u⟩)
  have claim := b.2
  rw [line,D.new_total sub,size,n,norm] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])
open Gem Local617 Quartz
variable {N : SimpleGraph V} {i : V}
theorem rescue (hHolds : ∀ b, Glacier.Holds δ b) [Fintype V] (p : Span δ) (pa : 0 < a)
    (P : Pivot N X 25 1 3 (a+1) δ (gate 25 1))
    (O : Orbit N X C Y F 25 1 3)
    (h : ∃ j ∈ X,block N X j=Y) (hi : i ∈ F)
    (di : Gem.holes N C i=3) (fund : 3=∑ j ∈ C,excess N X 25 1 j)
    (s : cnt N F C ≤ 23) : False := by
  obtain ⟨x,hx,e⟩ := h
  rw [← fromGraph_row N hx] at e
  subst Y
  obtain ⟨W,inst,D,q,v,eq,w⟩ := Pecan.packet P O hi di s fund
  let M := P.core
  have rate := P.rate
  obtain ⟨sys,size,L,en⟩ := initial M rate
  have n : (Packet617.row (fromGraph N) X x).card=25+1 := by
    rw [← O.whole,card_union_of_disjoint O.sides]
    have := O.size
    have := O.count
    omega
  have count : (∑ _j ∈ Packet617.row (fromGraph N) X x,δ) = 1+(↑(1:ℕ):ℝ)*δ := by
    rw [sum_const,nsmul_eq_mul,n,Nat.cast_add,add_mul,rate]
  have valid : price 25 1 0x12a2e 0x61a80 0x1d30a8 := by decide +kernel
  have sub := Pecan.save v.toReady (q.cut (Sprig.ready P.pd v) δ P.ud) O.cl O.sides hi
  refine lead hHolds sys ((Initial.density M.pal (by decide) rate).box X)
    (Sharp.Gap.one _) (Iris.root M P.pd rate) pa p rate en L size hx count rfl valid v ?_
      (Pecan.early _ _) sub ?_
  · rw [scale_total,eq]
    norm_num [Wall.unit]
    ring
  rw [show Wall.unit 0x61a80=4 by norm_num [Wall.unit],sub_self,zero_mul,zero_add]
  have e : (D.scale δ).margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
      (surplus (fromGraph N) X (fun _ => δ) ((↑(1:ℕ):ℝ)*δ)) =
      (D.scale δ).margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
        (fun i => δ*excess N X 25 1 i) := by
    exact sum_congr rfl fun i hi => by rw [excess_eq rate (row_sub _ _ _ hi)]
  rw [e,mul_comm (Wall.unit 0x1d30a8),show Wall.unit 0x1d30a8=19.13 by norm_num [Wall.unit]]
  exact (mul_le_mul_of_nonneg_left w (sq_nonneg δ)).trans_eq (Pecan.scale_value ..)
theorem impossible (hHolds : ∀ δ, 0.02941 ≤ δ → δ ≤ 0.04167 → ∀ b, Glacier.Holds δ b) [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 24 ≤ r) (ur : r < 35) : False := by
  by_cases w : 27 ≤ r
  · exact Ash.impossible hHolds M w ur
  have lo := M.lo
  have rp : (24:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.02941 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤34 by exact_mod_cast (show r ≤ 34 by omega)])
  have ud : δ ≤ 0.04167 := (div_le_iff₀ pr).mpr (by linarith only [rp])
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  refine Larch.run M (by omega) loz za pa mi hx s
    (fun _ f => Tundra.first (hHolds δ ld ud) M (by omega) ⟨ld,ud⟩ rate loz mi f) ?_ (Larch.checked hr (by omega) loz gap)
  intro rf zf
  subst r Z
  intro _ _ _ _
  exact rescue (hHolds δ ld ud) ⟨ld,ud⟩ (by omega)
theorem twentyFour (hHolds : ∀ δ, 0.02941 ≤ δ → δ ≤ 0.04167 → ∀ b, Glacier.Holds δ b) (r : ℕ) (hr : 24 ≤ r) (ur : r < 35) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible hHolds M hr ur
end Tundra
end
end Packet617
end Bounty


private lemma glacier_holds_to_prop {δ : ℝ} {b : ℕ} (h : Bounty.Packet617.Glacier.Holds δ b) :
    0 < b → ∀ {U : Type} [Fintype U] (a : U → U → Prop) [DecidableRel a] (Y : Finset U) (v t : U → ℝ),
      let q := fun f : U → ℝ => ∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if a i j then 1 else 0
      let g := fun f : U → ℝ => ∑ i ∈ Y, t i * f i
      (∀ x, a x x) → (∀ x y, a x y → a y x) → (∀ i ∈ Y, 0 < v i) → (∀ i ∈ Y, 1 ≤ t i) →
      (∀ I ⊆ Y, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬a x y) → I.card ≤ b) →
      (∀ f, (∀ i ∈ Y, 0 ≤ f i) → q f ≤ (1 - δ) * (∑ i ∈ Y, f i ^ 2 / v i) + δ * g f ^ 2) →
      (∀ f, (∀ i ∈ Y, 0 ≤ f i) → (∀ i ∈ Y, f i ≤ v i) → q f ≤ g f ^ 2 - 2 * (1 - δ) * (g f - 1)) →
      (∀ i ∈ Y, t i = 1 ∨ 2 ≤ t i) →
      (∀ C ⊆ Y, (∀ x ∈ C, ∀ y ∈ C, a x y) → ∑ i ∈ C, v i * max 0 (2 - t i) ≤ 1 - δ) →
      let m := ∑ i ∈ Y, v i
      let T := ∑ i ∈ Y, v i * (t i - 1)
      let E := q v - m
      q v - 2 * m + b + 1.53 * T ≤ 1.012 → E + 1.53 * T ≤ 1.012 →
      m - b ≤ 2.08 * δ ∧ m - b ≤ δ * (E * (1.06 + (0.545 + 5.29 * δ) * E) + T * (2 + 1.04 * δ + (1.606 - 0.38 * δ) * E + T)) := by
  intro pb U _ a _ Y v t q g hdiag hsym hpos hlen hcap hpal hbox hgap hiris m T E hA hE
  let G : Bounty.Packet617.Web U := ⟨a, hdiag, fun hxy => hsym _ _ hxy⟩
  have hsq : ∀ f : U → ℝ, Bounty.Packet617.sq G Y f = q f := fun f => by
    simp only [Bounty.Packet617.sq, Bounty.Packet617.rect, Bounty.Packet617.Web.hit, G, q]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  have hsys : Bounty.Packet617.System G Y v t δ b :=
    ⟨hpos, hlen, hcap, fun f hf => by simpa only [hsq, Bounty.Packet617.normCost, g] using hpal f hf⟩
  have hbx : Bounty.Packet617.Box G Y v t δ :=
    fun f hf hle => by simpa only [hsq, g] using hbox f hf hle
  have hir : Bounty.Packet617.Iris.Bound G Y v t δ :=
    fun C hC hcl => hiris C hC hcl
  have hsf : Bounty.Packet617.Glacier.Safe G Y v t b := by
    refine ⟨?_, ?_⟩
    · simpa only [Bounty.Packet617.energy, Bounty.Packet617.lengthCost, hsq] using hA
    · have : Bounty.Packet617.energy G Y v b + ((∑ i ∈ Y, v i) - (b : ℝ)) = E := by
        simp only [Bounty.Packet617.energy, hsq, E, m]; ring
      simpa only [this, Bounty.Packet617.lengthCost] using hE
  have res := h hsys hbx hgap hir pb hsf
  have hEq : Bounty.Packet617.energy G Y v b + ((∑ i ∈ Y, v i) - (b : ℝ)) = E := by
    simp only [Bounty.Packet617.energy, hsq, E, m]; ring
  refine ⟨res.1, ?_⟩
  simpa only [Bounty.Packet617.Glacier.Target, Bounty.Packet617.Glacier.Limit,
    Bounty.Packet617.Glacier.phi, Bounty.Packet617.Glacier.quad,
    Bounty.Packet617.Glacier.pitch, Bounty.Packet617.Glacier.tilt,
    Bounty.Packet617.lengthCost, hEq] using res.2

private lemma prop_to_glacier_holds {δ : ℝ} {b : ℕ}
    (hp : 0 < b → ∀ {U : Type} [Fintype U] (a : U → U → Prop) [DecidableRel a] (Y : Finset U) (v t : U → ℝ),
      let q := fun f : U → ℝ => ∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if a i j then 1 else 0
      let g := fun f : U → ℝ => ∑ i ∈ Y, t i * f i
      (∀ x, a x x) → (∀ x y, a x y → a y x) → (∀ i ∈ Y, 0 < v i) → (∀ i ∈ Y, 1 ≤ t i) →
      (∀ I ⊆ Y, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬a x y) → I.card ≤ b) →
      (∀ f, (∀ i ∈ Y, 0 ≤ f i) → q f ≤ (1 - δ) * (∑ i ∈ Y, f i ^ 2 / v i) + δ * g f ^ 2) →
      (∀ f, (∀ i ∈ Y, 0 ≤ f i) → (∀ i ∈ Y, f i ≤ v i) → q f ≤ g f ^ 2 - 2 * (1 - δ) * (g f - 1)) →
      (∀ i ∈ Y, t i = 1 ∨ 2 ≤ t i) →
      (∀ C ⊆ Y, (∀ x ∈ C, ∀ y ∈ C, a x y) → ∑ i ∈ C, v i * max 0 (2 - t i) ≤ 1 - δ) →
      let m := ∑ i ∈ Y, v i
      let T := ∑ i ∈ Y, v i * (t i - 1)
      let E := q v - m
      q v - 2 * m + b + 1.53 * T ≤ 1.012 → E + 1.53 * T ≤ 1.012 →
      m - b ≤ 2.08 * δ ∧ m - b ≤ δ * (E * (1.06 + (0.545 + 5.29 * δ) * E) + T * (2 + 1.04 * δ + (1.606 - 0.38 * δ) * E + T))) :
    Bounty.Packet617.Glacier.Holds δ b := by
  intro U _ G Y v t hsys hbx hgap hir pb hsf
  classical
  have hsq : ∀ f : U → ℝ, Bounty.Packet617.sq G Y f = ∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if G.link i j then 1 else 0 :=
    fun f => by simp only [Bounty.Packet617.sq, Bounty.Packet617.rect, Bounty.Packet617.Web.hit]
  have hA : (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - 2 * (∑ i ∈ Y, v i) + (b : ℝ) +
      1.53 * (∑ i ∈ Y, v i * (t i - 1)) ≤ 1.012 := by
    simpa only [Bounty.Packet617.energy, Bounty.Packet617.lengthCost, hsq] using hsf.1
  have hE : (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) +
      1.53 * (∑ i ∈ Y, v i * (t i - 1)) ≤ 1.012 := by
    have := hsf.2
    simp only [Bounty.Packet617.energy, Bounty.Packet617.lengthCost, hsq] at this
    linarith only [this]
  have res := hp pb G.link Y v t G.diag (fun _ _ h => G.sym h) hsys.pos hsys.len hsys.cap
    (fun f hf => by simpa only [hsq, Bounty.Packet617.normCost] using hsys.pal f hf)
    (fun f hf hle => by simpa only [hsq] using hbx f hf hle)
    hgap (fun C hC hcl => hir C hC hcl) hA hE
  have hEq : Bounty.Packet617.energy G Y v b + ((∑ i ∈ Y, v i) - (b : ℝ)) =
      (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) := by
    simp only [Bounty.Packet617.energy, hsq]; ring
  refine ⟨res.1, ?_⟩
  simpa only [Bounty.Packet617.Glacier.Target, Bounty.Packet617.Glacier.Limit,
    Bounty.Packet617.Glacier.phi, Bounty.Packet617.Glacier.quad,
    Bounty.Packet617.Glacier.pitch, Bounty.Packet617.Glacier.tilt,
    Bounty.Packet617.lengthCost, hEq] using res.2

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R5_H4_R1_H1_R1.H3 := by
  intro hHolds r hr ur V _ _ hV coloring
  exact Bounty.Packet617.Tundra.twentyFour (fun δ ld ud b => prop_to_glacier_holds (hHolds δ ld ud b)) r hr ur hV coloring
