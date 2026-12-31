import OMAReductions.R_Erdos617_erdos_617_R5_H4_R1_H2_R1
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
lemma exclude_two (C : Palette G r) (hr : 6 ≤ r) (c : IndepCap G X 2)
    (k : CliqueCap G X (r-1)) (n : X.card = 2*r) : False := by
  have h (x : V) (hx : x ∈ X) : r ≤ deg G X x := by
    have := cap2_deg c k hx
    omega
  have top : mass G X ≤ X.card*r := by
    have m := C.pay X 1
    rw [n] at m ⊢
    have e : r-1+1=r := by omega
    linarith only [m,congrArg (fun a => a*r) e]
  have eq : ∀ x ∈ X, r = deg G X x := by
    apply (sum_eq_sum_iff_of_le h).mp
    exact le_antisymm (sum_le_sum h) (by simpa [mass,cnt] using top)
  let N := fun x => X \ block G X x
  have sz (u : V) (hu : u ∈ X) : (N u).card = r-1 := by
    have e := card_sdiff_add_card_eq_card (block_subset G hu)
    rw [block_card,← eq u hu] at e
    unfold N
    omega
  have cl (u : V) (hu : u ∈ X) : G.IsClique (N u:Set V) := (c.delete_block hu).one_clique
  have dis (u v : V) (hu : u ∈ X) (hv : v ∈ N u) : Disjoint (N u) (N v) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨ne,a⟩ := block_free G hw'
    exact a (cl u hu hv hw ne.symm)
  have many (u v : V) (hu : u ∈ X) (hv : v ∈ X) (out : v ∉ N u) :
      r-3 ≤ (N u ∩ N v).card := by
    have m : ∃ w ∈ N u, w ∈ N v := by
      by_contra! no
      have larger := k (insert v (N u)) (insert_subset_iff.mpr ⟨hv,sdiff_subset⟩) (by
        rw [coe_insert]
        apply (cl u hu).insert
        intro w hw ne
        by_contra edge
        have mem := (mem_sdiff.mp hw).1
        apply no w hw
        exact mem_sdiff.mpr ⟨mem,fun h => (mem_insert.mp h).elim ne.symm
          fun e => edge (mem_filter.mp e).2⟩)
      rw [card_insert_of_notMem out,sz u hu] at larger
      omega
    obtain ⟨w,wu,wv⟩ := m
    have side : N u ∪ N v ⊆ X \ N w := union_subset
      (subset_sdiff.mpr ⟨sdiff_subset,dis u w hu wu⟩)
      (subset_sdiff.mpr ⟨sdiff_subset,dis v w hv wv⟩)
    have ub := card_le_card side
    have b := card_sdiff_add_card_eq_card (show N w ⊆ X from sdiff_subset)
    have z := card_union_add_card_inter (N u) (N v)
    rw [sz u hu,sz v hv] at z
    rw [sz w (mem_sdiff.mp wu).1] at b
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show X.card > 0 by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (N x).card by rw [sz x hx]; omega)
  have yx : y ∈ X := (mem_sdiff.mp hy).1
  have d := dis x y hx hy
  have e := card_union_of_disjoint d
  rw [sz x hx,sz y yx] at e
  obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (N x ∪ N y).card < X.card by omega)
  have a := many x z hx hz fun h => out (mem_union_left _ h)
  have b := many y z yx hz fun h => out (mem_union_right _ h)
  have l := card_le_card (show (N x ∩ N z) ∪ (N y ∩ N z) ⊆ N z from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (d.mono inter_subset_left inter_subset_left),sz z hz] at l
  omega
lemma limit_two_short (C : Palette G r) (hr : 6 ≤ r) (k : CliqueCap G X (r-1)) :
    Limit G X 2 (2*r-1) := by
  intro Y hy c
  have a := C.cap_two c
  have b : Y.card ≠ 2*r := exclude_two C hr c (k.mono hy)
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
lemma cnt_mono (G : SimpleGraph V) (a : A ⊆ X) (b : B ⊆ Y) :
    cnt G A B ≤ cnt G X Y := by
  have h := cnt_sdiff (G := G) a B
  have e := cnt_right G b X
  omega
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
lemma row_disjoint (G : SimpleGraph V) (X I : Finset V) (ne : i ≠ j) :
    Disjoint (row G X I i) (row G X I j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hu
  have h := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hu).2
  simp [ne] at h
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
lemma deg_union (G : SimpleGraph V) (dis : Disjoint A B) (x : V) :
    deg G (A ∪ B) x = deg G A x + deg G B x := by
  unfold deg
  rw [filter_union, card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]
lemma cross_complete (G : SimpleGraph V) (A B : Finset V)
    (all : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) : A.card*B.card ≤ cnt G A B := by
  apply cnt_sum
  intro u hu
  exact card_le_card fun v hv => mem_filter.mpr ⟨hv,all u hu v hv⟩
def nbrs (G : SimpleGraph V) (A : Finset V) (x : V) := A.filter (G.Adj x)
lemma nbrs_sub (G : SimpleGraph V) (A : Finset V) (x : V) : nbrs G A x ⊆ A :=
  filter_subset ..
lemma nbrs_adj (h : y ∈ nbrs G A x) : G.Adj x y := (mem_filter.mp h).2
lemma double_join (dis : Disjoint A B) (cap : IndepCap G (insert x (A ∪ B)) 2) :
    deg Gᶜ A x * deg Gᶜ B x ≤ cnt G A B := by
  refine le_trans (cross_complete G (nbrs Gᶜ A x) (nbrs Gᶜ B x) ?_)
    (cnt_mono G (nbrs_sub ..) (nbrs_sub ..))
  intro u hu v hv
  have a := nbrs_sub _ _ _ hu
  have b := nbrs_sub _ _ _ hv
  have p := nbrs_adj hu
  have q := nbrs_adj hv
  have h := unique_triangle cap (mem_insert_self _ _) (mem_insert_of_mem (mem_union_left B a))
    p.ne ((compl_adj ..).mp p).2 (mem_insert_of_mem (mem_union_right A b)) q.ne.symm
    (fun e => Finset.disjoint_left.mp dis a (e ▸ b))
  exact h.resolve_left ((compl_adj ..).mp q).2
lemma double_budget (C : Palette G r) (dis : Disjoint A B) (ca : G.IsClique (A:Set V))
    (cb : G.IsClique (B:Set V)) (oa : x ∉ A) (ob : x ∉ B)
    (p : A.card + a = r-1) (q : B.card + b = r-1)
    (cap : IndepCap G (insert x (A ∪ B)) 2) :
    deg Gᶜ A x * deg Gᶜ B x ≤ a*b + deg Gᶜ A x + deg Gᶜ B x := by
  have bill := C.small_mass (insert x (A ∪ B))
  have out : x ∉ A ∪ B := fun h => (mem_union.mp h).elim oa ob
  rw [card_insert_of_notMem out,mass_insert _ out,deg_union _ dis,card_union_of_disjoint dis] at bill
  have m := mass_compl G (A ∪ B)
  rw [mass_union G dis,card_union_of_disjoint dis,symm_cnt] at m
  have e : r-1+1=r := by have := C.hr; omega
  have bound := double_join dis cap
  linarith only [bill,m,bound,clique_mass ca,clique_mass cb,
    congrArg (fun z => z*(r-1)) e,congrArg (fun z => z*(r-1)) p,
    congrArg (fun z => z*B.card) p,congrArg (fun z => z*a) q]
lemma Base.two_cap (B : Base G X I) (hx : x ∈ X) (ne : i ≠ j)
    (d : Davis617.support G I x = {i,j}) :
    IndepCap G (insert x (row G X I i ∪ row G X I j)) 2 := by
  have sub : ({i,j}:Finset V) ⊆ I := by rw [← d]; exact filter_subset ..
  have h := B.induced sub
  rw [show ({i,j}:Finset V).card = 2 by simp [ne]] at h
  apply h.mono
  apply insert_subset_iff.mpr
  refine ⟨mem_filter.mpr ⟨hx,d.subset⟩,union_subset ?_ ?_⟩
  · intro v hv
    obtain ⟨a,b⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨a,b.subset.trans (singleton_subset_iff.mpr (by simp))⟩
  · intro v hv
    obtain ⟨a,b⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨a,b.subset.trans (by simp)⟩
def visits (G : SimpleGraph V) (X A : Finset V) (i : V) (t : ℕ) :=
  (X \ A).filter fun y => G.Adj i y ∧ deg Gᶜ A y ≤ t
lemma visits_mono (G : SimpleGraph V) (X A : Finset V) (i : V) (le : s ≤ t) :
    visits G X A i s ⊆ visits G X A i t := by
  intro x hx
  obtain ⟨u,v,w⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨u,v,w.trans le⟩
lemma visit_bound (sub : A ⊆ X) (hi : i ∈ A) (cl : G.IsClique (A:Set V)) (t : ℕ) :
    (visits G X A i t).card + A.card ≤ deg G X i + 1 := by
  have l : (visits G X A i t).card ≤ deg G (X \ A) i :=
    card_le_card fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have u := deg_split G sub i
  have b := clique_deg cl hi
  omega
lemma small_bill (C : Palette G r) (cl : G.IsClique (A:Set V))
    (d : Disjoint A B) (p : A.card + b = r-1) :
    2*(r-1)*B.card + B.card ≤
      2*(r-1)*(b+1) + B.card^2 + 2*cnt Gᶜ B A := by
  have f := C.small_mass (A ∪ B)
  have e : mass Gᶜ A = 0 := indep_mass (by simpa)
  rw [card_union_of_disjoint d, mass_union Gᶜ d, e] at f
  have h : A.card + (b+1)=r := by have := C.hr; omega
  linarith only [f, mass_upper Gᶜ B,congrArg (fun u => u*(r-1)) h]
lemma visit_bill (C : Palette G r) (X : Finset V) (i : V)
    (cl : G.IsClique (A:Set V)) (p : A.card + b = r-1) (t u : ℕ) (h : t ≤ u) :
    let k := (visits G X A i t).card
    let m := (visits G X A i u).card
    2*(r-1)*m + m + 2*k*u ≤ 2*(r-1)*(b+1) + m^2 + 2*m*u + 2*k*t := by
  let K := visits G X A i t
  let M := visits G X A i u
  have d : Disjoint A M := Finset.disjoint_right.mpr fun _ hz =>
    (mem_sdiff.mp (mem_filter.mp hz).1).2
  have l : K ⊆ M := visits_mono _ _ _ _ h
  have b1 := small_bill C cl d p
  have b2 := cnt_ub Gᶜ K A t fun _ hv => (mem_filter.mp hv).2.2
  have b3 := cnt_ub Gᶜ (M \ K) A u fun _ hv => (mem_filter.mp (mem_sdiff.mp hv).1).2.2
  have b4 := cnt_sdiff (G := Gᶜ) l A
  have b5 := card_sdiff_add_card_eq_card l
  dsimp only
  change 2*(r-1)*M.card + M.card + 2*K.card*u ≤
    2*(r-1)*(b+1) + M.card^2 + 2*M.card*u + 2*K.card*t
  linarith only [b1,b2,b3,b4,congrArg (fun z => z*u) b5]
def solo (G : SimpleGraph V) (X I : Finset V) (x : V) : ℕ :=
  ∑ i ∈ I, if x ∈ row G X I i then 1 else 0
def charge (G : SimpleGraph V) (X I : Finset V) (x i : V) (t : ℕ) : ℕ :=
  if x ∈ visits G X (row G X I i) i t then 1 else 0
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
lemma Base.double_out (B : Base G X I) (ne : i ≠ j) (h : Davis617.support G I x = {i,j}) :
    i ∈ I ∧ j ∈ I ∧ x ∉ row G X I i ∧ x ∉ row G X I j ∧ G.Adj i x ∧ G.Adj j x := by
  have hi : i ∈ Davis617.support G I x := by rw [h]; simp
  have hj : j ∈ Davis617.support G I x := by rw [h]; simp
  obtain ⟨u,p⟩ := mem_filter.mp hi
  obtain ⟨v,q⟩ := mem_filter.mp hj
  have two : (Davis617.support G I x).card = 2 := by rw [h]; simp [ne]
  have out (y : V) : x ∉ row G X I y := by
    intro e
    rw [(mem_filter.mp e).2,card_singleton] at two
    omega
  have no : x ∉ I := by
    intro e
    rw [support_pivot B.ind e,card_singleton] at two
    omega
  exact ⟨u,v,out _,out _,p.resolve_left (fun h => no (h ▸ u)),q.resolve_left (fun h => no (h ▸ v))⟩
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
lemma Few.mono (h : Few G X r t) (sub : A ⊆ X) : Few G A r t :=
  fun _ ha => h _ (ha.trans sub)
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
lemma pair_overlap (c : PairBound G X t) (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) (h : ¬G.Adj x y) :
    X.card + (block G X x ∩ block G X y).card ≤ t + (deg G X x+1) + (deg G X y+1) := by
  have f : (X \ (block G X x ∪ block G X y)).card ≤ t := by
    apply c x hx y hy ne h _ sdiff_subset
    intro z hz
    obtain ⟨u,w⟩ := mem_sdiff.mp hz
    have a := block_free G (show z ∈ X \ block G X x from
      mem_sdiff.mpr ⟨u,fun e => w (mem_union_left _ e)⟩)
    have b := block_free G (show z ∈ X \ block G X y from
      mem_sdiff.mpr ⟨u,fun e => w (mem_union_right _ e)⟩)
    exact ⟨a.1,b.1,a.2,b.2⟩
  have e := card_sdiff_add_card_eq_card (union_subset (block_subset G hx) (block_subset G hy))
  have q := card_union_add_card_inter (block G X x) (block G X y)
  rw [block_card,block_card] at q
  omega
lemma common_overlap (c : PairBound G X t) (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) (h : ¬G.Adj x y)
    (sub : A ⊆ X) (p : ∀ z ∈ A, G.Adj x z) (q : ∀ z ∈ A, G.Adj y z) :
    X.card + A.card ≤ t + (deg G X x+1) + (deg G X y+1) := by
  have l := pair_overlap c hx hy ne h
  have s : A ⊆ block G X x ∩ block G X y := fun z hz =>
    mem_inter.mpr ⟨mem_insert_of_mem (mem_filter.mpr ⟨sub hz,p z hz⟩),
      mem_insert_of_mem (mem_filter.mpr ⟨sub hz,q z hz⟩)⟩
  have := card_le_card s
  omega
lemma extend_clique (k : CliqueCap G X t) (sub : A ⊆ X)
    (n : A.card=t) (cl : G.IsClique (A:Set V)) (hx : x ∈ X \ A) :
    ∃ y ∈ A, ¬G.Adj x y := by
  obtain ⟨m,o⟩ := mem_sdiff.mp hx
  by_contra! all
  have b := k (insert x A) (insert_subset_iff.mpr ⟨m,sub⟩)
    (by rw [coe_insert]; exact cl.insert (fun _ hy _ => all _ hy))
  rw [card_insert_of_notMem o] at b
  omega
lemma max_clique (G : SimpleGraph V) (X : Finset V) :
    ∃ A ⊆ X, G.IsClique (A:Set V) ∧ CliqueCap G X A.card := by
  let P := X.powerset.filter fun (s : Finset V) => G.IsClique (s:Set V)
  have h : P.Nonempty := ⟨∅,by simp [P]⟩
  obtain ⟨A,hA,m⟩ := P.exists_max_image Finset.card h
  obtain ⟨u,v⟩ := mem_filter.mp hA
  exact ⟨A,mem_powerset.mp u,v,fun J sub cl => m _ (mem_filter.mpr ⟨mem_powerset.mpr sub,cl⟩)⟩
lemma maximum_contact (c : PairBound G X t) (ha : A ⊆ X) (cl : G.IsClique (A:Set V))
    (k : CliqueCap G X A.card) (hx : x ∈ X \ A) :
    ∃ y ∈ A, X.card + deg G A x ≤ t + (deg G X x+1) + (deg G X y+1) := by
  obtain ⟨y,hy,h⟩ := extend_clique k ha rfl cl hx
  have ne : x ≠ y := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hy)
  refine ⟨y,hy,common_overlap c (mem_sdiff.mp hx).1 (ha hy) ne h
    ((nbrs_sub G A x).trans ha) (fun _ e => nbrs_adj e) ?_⟩
  intro z hz
  exact cl hy (nbrs_sub G A x hz) (fun e => h (e.symm ▸ nbrs_adj hz))
lemma two_clique (C : Palette G r) (hr : 4 ≤ r) (i : IndepCap G X 2)
    (k : CliqueCap G X (r-1)) (n : X.card+1=2*r) :
    ∃ A ⊆ X, A.card=r-1 ∧ G.IsClique (A:Set V) := by
  obtain ⟨A,ha,cl,b⟩ := max_clique G X
  refine ⟨A,ha,?_,cl⟩
  have cap := k A ha cl
  by_contra bad
  have low : X.card*r ≤ mass G X := cnt_sum G _ _ _ fun x hx => by
    have := cap2_deg i b hx
    omega
  have bill := C.pay X 1
  have e : r-1+1=r := by omega
  linarith only [low,bill,e,n,congrArg (fun z => z*X.card) n,
    congrArg (fun z => z*r) n,congrArg (fun z => z*(r-1)) n,
    congrArg (fun z => z*r) e,hr]
lemma contact_pair (i : IndepCap G X 2) (ha : A ⊆ X)
    (hx : x ∈ X \ A) (hy : y ∈ X \ A) (ne : x ≠ y) (ed : ¬G.Adj x y) :
    A.card ≤ deg G A x + deg G A y := by
  have h := deg_paired i sdiff_subset hx hy ne ed
  have e : X \ (X \ A) = A := by
    ext z
    simp only [mem_sdiff]
    exact ⟨fun h => by_contra fun o => h.2 ⟨h.1,o⟩,fun h => ⟨ha h,fun w => w.2 h⟩⟩
  rwa [e] at h
lemma contacts_three (C : Palette G r) (hr : 8 ≤ r) (i : IndepCap G X 2)
    (h : Few G X r 3) (ha : A ⊆ X) (n : A.card=r-1) (cl : G.IsClique (A:Set V))
    (hx : x ∈ X \ A) (hy : y ∈ X \ A) (hz : z ∈ X \ A)
    (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z)
    (a : ¬G.Adj x y) (b : ¬G.Adj x z) : False := by
  have xy := contact_pair i ha hx hy nxy a
  have xz := contact_pair i ha hx hz nxz b
  have yz := unique_triangle i (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 nxy a
    (mem_sdiff.mp hz).1 nxz.symm nyz.symm
  have e := yz.resolve_left b
  have mx := h (insert x A) (insert_subset_iff.mpr ⟨(mem_sdiff.mp hx).1,ha⟩)
    (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2]; omega)
  have zero : mass Gᶜ A = 0 := indep_mass (by simpa)
  rw [mass_insert _ (mem_sdiff.mp hx).2,zero] at mx
  have dm := deg_compl G (mem_sdiff.mp hx).2
  have dis : Disjoint A ({x,y,z}:Finset V) := by
    apply Finset.disjoint_right.mpr
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact (mem_sdiff.mp hx).2
    · exact (mem_sdiff.mp hy).2
    · exact (mem_sdiff.mp hz).2
  have f := C.small_mass (A ∪ {x,y,z})
  have o : x ∉ ({y,z}:Finset V) := by simp [nxy,nxz]
  have mm : mass Gᶜ {y,z} = 0 := by
    apply indep_mass
    exact indep_insert (by simp) (by simp [e])
  have d := deg_bound Gᶜ {y,z} x
  have sum := cnt_compl G dis
  have v : cnt G {x,y,z} A = deg G A x + (deg G A y + deg G A z) := by
    rw [cnt_insert G o,cnt,sum_pair nyz]
  rw [mass_union Gᶜ dis,card_union_of_disjoint dis,mass_insert Gᶜ o,zero,mm] at f
  rw [v] at sum
  have three : ({x,y,z}:Finset V).card = 3 := by simp [nxy,nxz,nyz]
  rw [three] at f sum
  rw [show ({y,z}:Finset V).card = 2 by simp [nyz]] at d
  linarith only [f,sum,d,xy,xz,dm,mx,n,congrArg (fun a => (r-1)*a)
    (show A.card+1=r by omega)]
lemma deg_mono (G : SimpleGraph V) (sub : A ⊆ X) (x : V) : deg G A x ≤ deg G X x :=
  card_le_card (filter_subset_filter _ sub)
lemma disjoint_sides (h : B ⊆ X \ A) : Disjoint A B :=
  Finset.disjoint_right.mpr fun _ hb => (mem_sdiff.mp (h hb)).2
lemma limit_two_few (C : Palette G r) (hr : 8 ≤ r) (k : CliqueCap G X (r-1))
    (h : Few G X r 3) : Limit G X 2 (2*r-2) := by
  intro Y hy c
  by_contra! big
  have b := limit_two_short C (by omega) k Y hy c
  have n : Y.card+1=2*r := by omega
  obtain ⟨A,sa,sz,cl⟩ := two_clique C (by omega) c (k.mono hy) n
  let T := Y \ A
  have nt : T.card=r := by
    have := card_sdiff_add_card_eq_card sa; unfold T; omega
  have st : T ⊆ Y := sdiff_subset
  have adj (x : V) (hx : x ∈ T) : deg Gᶜ T x ≤ 1 := by
    apply card_le_one.mpr
    intro y hy' z hz'
    have e := nbrs_adj (show y ∈ nbrs Gᶜ T x from hy')
    have f := nbrs_adj (show z ∈ nbrs Gᶜ T x from hz')
    exact by_contra fun ne => contacts_three C hr c (h.mono hy) sa sz cl hx
      (nbrs_sub Gᶜ T x hy') (nbrs_sub Gᶜ T x hz') e.ne f.ne ne
      ((compl_adj ..).mp e).2 ((compl_adj ..).mp f).2
  obtain ⟨x,hx,y,hy',ne,u⟩ := has_gap (k.mono hy) st (by omega)
  have y' := mem_erase.mpr ⟨ne.symm,hy'⟩
  let R := (T.erase x).erase y
  have sr : R ⊆ T := (erase_subset ..).trans (erase_subset ..)
  have l : ¬G.IsClique (R:Set V) := by
    intro cl'
    have z : mass Gᶜ R = 0 := indep_mass (by simpa)
    have f := h T (st.trans hy) nt
    rw [mass_erase _ hx,mass_erase _ y',z] at f
    have p := adj x hx
    have q := adj y hy'
    have m : deg Gᶜ (T.erase x) y ≤ deg Gᶜ T y :=
      deg_mono _ (erase_subset ..) _
    omega
  have r : ∃ z ∈ R, ∃ w ∈ R, z ≠ w ∧ ¬G.Adj z w := by
    by_contra! no
    exact l (fun _ hx _ hy ne => no _ hx _ hy ne)
  obtain ⟨z,hz,w,hw,nz,uz⟩ := r
  have a := contact_pair c sa hx hy' ne u
  have a' := contact_pair c sa (sr hz) (sr hw) nz uz
  have d : Disjoint ({z,w}:Finset V) {x,y} := by
    obtain ⟨zy,mz⟩ := mem_erase.mp hz
    obtain ⟨wy,mw⟩ := mem_erase.mp hw
    have zx := (mem_erase.mp mz).1
    have wx := (mem_erase.mp mw).1
    simp [zx.symm,wx.symm,zy.symm,wy.symm]
  have s : ({z,w}:Finset V) ∪ {x,y} ⊆ T := union_subset
    (insert_subset_iff.mpr ⟨sr hz,singleton_subset_iff.mpr (sr hw)⟩)
    (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy'⟩)
  have p := C.contacts (disjoint_sides s) (d := 1) (by omega)
  rw [card_union_of_disjoint d, cnt,sum_union d,sum_pair nz,sum_pair ne] at p
  have zero : mass Gᶜ A = 0 := indep_mass (by simpa)
  simp only [card_insert_of_notMem (show z ∉ ({w}:Finset V) by simp [nz]),
    card_insert_of_notMem (show x ∉ ({y}:Finset V) by simp [ne]),card_singleton,zero] at p
  omega
lemma three_irregular (C : Palette G r) (hr : 11 ≤ r) (c : IndepCap G X 3)
    (k : CliqueCap G X (r-1)) (n : 3*r ≤ X.card+1)
    (upper : ∀ x ∈ X, 2*deg G X x + 3*r ≤ X.card + 2*(r+1)) : False := by
  obtain ⟨A,ha,cl,top⟩ := max_clique G X
  have cap := k _ ha cl
  have ell := card_sdiff_add_card_eq_card ha
  have no : ¬IndepCap G (X \ A) 2 := by
    intro i
    have := limit_two_short C (by omega) k _ sdiff_subset i
    omega
  unfold IndepCap at no
  push Not at no
  obtain ⟨I,hi,ind,z⟩ := no
  have size := c I (hi.trans sdiff_subset) ind
  have sz : I.card = 3 := by omega
  have low := c.le_of_cover (hi.trans sdiff_subset) ind sz (B := A)
    (fun _ hv => mem_sdiff.mpr ⟨ha hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
  rw [symm_cnt] at low
  have p : PairBound G X A.card := c.pair_bound fun _ hy i => top _ hy i.one_clique
  have l (x : V) (hx : x ∈ I) : 3*r + deg G A x ≤ A.card+2*(r+2) := by
    obtain ⟨y,hy,e⟩ := maximum_contact p ha cl top (hi hx)
    have u := upper y (ha hy)
    have v := upper x (mem_sdiff.mp (hi hx)).1
    omega
  have b := sum_le_sum l
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,sz] at b
  change 3*(3*r) + cnt G I A ≤ _ at b
  omega
lemma constant_degree (low : ∀ x ∈ X, d ≤ deg G X x) (pay : mass G X ≤ X.card*d) :
    ∀ x ∈ X, d = deg G X x := by
  apply (sum_eq_sum_iff_of_le low).mp
  exact le_antisymm (sum_le_sum low) (by simpa [mass,cnt] using pay)
lemma limit_three_few (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1))
    (h : Few G X r 3) : Limit G X 3 (3*r-1) := by
  intro Y hy c
  by_contra! large
  have u := C.cap_three (by omega) c
  have n : Y.card = 3*r := by omega
  have low (v : V) (hv : v ∈ Y) : r+1 ≤ deg G Y v := by
    have p := limit_two_few C (by omega) k h _ (sdiff_subset.trans hy) (c.delete_block hv)
    have l := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at l
    omega
  have pay : mass G Y ≤ Y.card*(r+1) := by
    have e := C.pay Y 3
    rw [n] at e ⊢
    linarith only [e,congrArg (fun a => r*a) (show r-1+1=r by omega)]
  exact three_irregular C hr c (k.mono hy) (by omega)
    fun v hv => by have := constant_degree low pay v hv; omega
lemma three_few_mass (C : Palette G r) (hr : 11 ≤ r) (c : IndepCap G X 3)
    (k : CliqueCap G X (r-1)) (h : Few G X r 3) (n : X.card+1=3*r) :
    r*X.card < mass G X := by
  by_contra! pay
  rw [mul_comm] at pay
  have low (v : V) (hv : v ∈ X) : r ≤ deg G X v := by
    have p := limit_two_few C (by omega) k h _ sdiff_subset (c.delete_block hv)
    have l := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at l
    omega
  exact three_irregular C hr c k n.ge fun v hv => by have := constant_degree low pay v hv; omega
lemma four_few_mass (C : Palette G r) (hr : 11 ≤ r) (c : IndepCap G X 4)
    (k : CliqueCap G X (r-1)) (h : Few G X r 3) (n : X.card=4*r) :
    r*X.card + 4*r < mass G X + 4 := by
  by_cases low : ∀ x ∈ X, r+1 ≤ deg G X x
  · have b : X.card*(r+1) ≤ mass G X := cnt_sum G X X _ low
    linarith only [b,n]
  push Not at low
  obtain ⟨x,hx,l⟩ := low
  have p := c.delete_block hx
  have m := card_sdiff_add_card_eq_card (block_subset G hx)
  have d := block_card G X x
  have high (v : V) (hv : v ∈ X) : r ≤ deg G X v := by
    have q := limit_three_few C hr k h _ sdiff_subset (c.delete_block hv)
    have e := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at e
    omega
  have e : deg G X x = r := le_antisymm (by omega) (high _ hx)
  have u := four_cost C (by omega) k (c.pair_bound (limit_two_few C (by omega) k h))
    (block_subset G hx) (by omega) (fun _ hv => high _ (block_subset G hx hv))
  have q : (X \ block G X x).card+1 = 3*r := by omega
  have b := three_few_mass C hr p (k.mono sdiff_subset) (h.mono sdiff_subset) q
  linarith only [u,b,q,congrArg (fun w => r*w) m,show 2*r-2+2=2*r by omega]
lemma five_low_few (M : Core G r X 5) (hr : 12 ≤ r) (hx : x ∈ X)
    (d : deg G X x = r) : r*X.card+8*r < mass G X+8 := by
  have h := M.three_missing (by omega)
  have c := M.cap
  have C := M.pal
  have k := M.cl
  have p := c.delete_block hx
  have m := card_sdiff_add_card_eq_card (block_subset G hx)
  have u := four_cost C (by omega) k (c.pair_bound (limit_three_few C (by omega) k h))
    (block_subset G hx) (by rw [block_card,d]) (fun _ hv => M.mindeg (block_subset G hx hv))
  have n : (X \ block G X x).card = 4*r := by
    rw [block_card,d] at m
    have := M.n
    omega
  have b := four_few_mass C (by omega) p (k.mono sdiff_subset) (h.mono sdiff_subset) n
  linarith only [u,b,n,congrArg (fun w => r*w) m,show 3*r-1+1=3*r by omega]
open Davis617
variable {i j : V} {L W : Finset V}
def Augment (G : SimpleGraph V) (L W : Finset V) (a : ℕ) :=
  ∃ I ⊆ L, I.card = a ∧ G.IsIndepSet (I:Set V) ∧
    ∃ y ∈ W, ∀ i ∈ I, ¬touch G i y
lemma no_augment (low : L ⊆ W) (h : ¬Augment G L W a) :
    IndepCap G L a := by
  intro I hi ind
  by_contra! large
  obtain ⟨J,sub,sz⟩ := I.exists_subset_card_eq (show a ≤ I.card by omega)
  obtain ⟨y,hy,o⟩ := exists_mem_notMem_of_card_lt_card (show J.card < I.card by omega)
  apply h
  refine ⟨J,sub.trans hi,sz,fun _ hx _ hy => ind (sub hx) (sub hy),y,low (hi hy),?_⟩
  intro i hv e
  have ne : i ≠ y := fun eq => o (eq ▸ hv)
  exact ind (sub hv) hy ne (e.resolve_left ne)
lemma augment_rows (h : ¬Augment G L W a) (B : Base G L I) (sz : I.card = a)
    (hi : i ∈ I) (hx : x ∈ row G L I i) (hy : y ∈ row G W I i) (ne : x ≠ y) :
    G.Adj x y := by
  by_contra missing
  have dis (v : V) (hv : v ∈ I.erase i) (A : Finset V)
      (z : V) (hz : z ∈ row G A I i) : ¬touch G v z := by
    intro p
    have e : v ∈ Davis617.support G I z :=
      mem_filter.mpr ⟨(mem_of_mem_erase hv),p⟩
    rw [(mem_filter.mp hz).2,mem_singleton] at e
    exact (mem_erase.mp hv).1 e
  have out : x ∉ I.erase i := fun h => dis x h L x hx (.inl rfl)
  apply h
  refine ⟨insert x (I.erase i),
    insert_subset_iff.mpr ⟨row_sub _ _ _ _ hx,(erase_subset _ _).trans B.sub⟩,
    by rw [card_insert_of_notMem out,card_erase_add_one hi,sz],
    indep_insert (fun _ hu _ hv => B.ind (mem_of_mem_erase hu) (mem_of_mem_erase hv)) ?_,
    y,row_sub _ _ _ _ hy,?_⟩
  · intro z hz e
    exact dis z hz L x hx (.inr e.symm)
  · intro z hz e
    rcases mem_insert.mp hz with rfl|m
    · exact missing (e.resolve_left ne)
    exact dis _ m W y hy e
lemma solo_lower (I X : Finset V) (G : SimpleGraph V)
    (dom : ∀ x ∈ X, 1 ≤ (Davis617.support G I x).card) :
    2*X.card ≤ (∑ i ∈ I, (row G X I i).card) + (∑ x ∈ X, (Davis617.support G I x).card) := by
  have lo (x : V) (hx : x ∈ X) :
      2 ≤ solo G X I x + (Davis617.support G I x).card := by
    have n := dom x hx
    by_cases eq : (Davis617.support G I x).card = 1
    · obtain ⟨i,hi⟩ := card_eq_one.mp eq
      have mem : i ∈ I := (mem_filter.mp
        (show i ∈ Davis617.support G I x by rw [hi]; simp)).1
      have solo' : x ∈ row G X I i := mem_filter.mpr ⟨hx,hi⟩
      have bound := single_le_sum (s := I)
        (f := fun j => if x ∈ row G X I j then 1 else (0:ℕ)) (fun _ _ => Nat.zero_le _) mem
      rw [if_pos solo'] at bound
      unfold solo
      omega
    omega
  have u := sum_le_sum lo
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,solo_total] at u
  exact u
lemma find_indep_max (G : SimpleGraph V) (X : Finset V) :
    ∃ I, Base G X I := by
  let allowed := X.powerset.filter fun (I : Finset V) => G.IsIndepSet (I:Set V)
  have h : allowed.Nonempty := ⟨∅,by simp [allowed]⟩
  obtain ⟨I,hi,b⟩ := allowed.exists_max_image Finset.card h
  obtain ⟨u,w⟩ := mem_filter.mp hi
  exact ⟨I,mem_powerset.mp u,w,fun J sj ind =>
    b _ (mem_filter.mpr ⟨mem_powerset.mpr sj,ind⟩)⟩
lemma augment_four (M : Core G r X 5) (hr : 11 ≤ r) (low : L ⊆ W) (sub : W ⊆ X)
    (l : ∀ x ∈ L, deg G X x ≤ r+1) (w : ∀ x ∈ W, deg G X x ≤ r+2)
    (size : 8*r+3 ≤ L.card+W.card) : Augment G L W 4 := by
  by_contra no
  have cap := no_augment low no
  have ll := M.pal.cap_four (by omega) cap
  have wl : W.card ≤ 5*r+1 := (card_le_card sub).trans M.n.le
  have ls : L ⊆ X := low.trans sub
  obtain ⟨I,B⟩ := find_indep_max G L
  have sz : I.card = 4 := by
    have m := cap _ B.sub B.ind
    by_contra e
    have i : IndepCap G L 3 := by
      intro J sj ij
      have := B.cap _ sj ij
      omega
    have u := akp (by omega) i (M.cl.mono ls)
    have t : mass G L ≤ L.card*(r+1) := cnt_ub G L L _ fun _ hx =>
      (deg_mono G ls _).trans (l _ hx)
    have pos : 0 < L.card := by omega
    have big := Nat.mul_lt_mul_of_pos_left (show 3*(r+r+1)<2*L.card by omega) pos
    linarith only [u,t,big]
  have dom (x : V) (hx : x ∈ W) : 1 ≤ (Davis617.support G I x).card := by
    by_contra! h
    apply no
    refine ⟨I,B.sub,sz,B.ind,x,hx,?_⟩
    intro v hv e
    exact h.not_ge (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩)
  let f := fun x => (Davis617.support G I x).card
  have cost : (∑ x ∈ W, f x) ≤ 4*(r+2) := by
    unfold f
    rw [Local617.support_total G W I (B.sub.trans low)]
    have e := sum_le_sum (s := I) (fun i hi => show deg G W i + 1 ≤ r+2 by
      have p := l i (B.sub hi)
      have q := deg_mono G sub i
      omega)
    rw [sum_const,smul_eq_mul,sz] at e
    exact e
  have a := solo_lower I L G (fun x hx => dom x (low hx))
  have b := solo_lower I W G dom
  have c : (W \ L).card ≤ ∑ x ∈ W \ L, f x := by
    simpa using sum_le_sum (s := W \ L) fun x hx => dom x (mem_sdiff.mp hx).1
  have s := sum_sdiff (f := f) low
  have d := card_sdiff_add_card_eq_card low
  have rowcount (i : V) (hi : i ∈ I) : r-2 ≤ (row G L I i).card := by
    let g := fun i => (row G L I i).card
    have t := sum_le_sum (s := I.erase i)
      (fun j hj => M.cl _ ((row_sub G L I j).trans ls) (B.row_cl (mem_of_mem_erase hj)))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hi,sz] at t
    have z := sum_erase_add I g hi
    unfold g at z
    unfold f at cost c s
    omega
  have pair : PairBound G X (3*r) := M.cap.pair_bound (M.pal.limit_three (by omega) X)
  have cl (i : V) (hi : i ∈ I) : G.IsClique (row G W I i:Set V) := by
    intro x hx y hy ne
    by_contra miss
    have sx := row_sub G W I i hx
    have sy := row_sub G W I i hy
    have ox : x ∉ row G L I i := fun h => miss (augment_rows no B sz hi h hy ne)
    have oy : y ∉ row G L I i := fun h => miss (augment_rows no B sz hi h hx ne.symm).symm
    have t := common_overlap pair (sub sx) (sub sy) ne miss ((row_sub G L I i).trans ls)
      (fun z hz => (augment_rows no B sz hi hz hx (fun e => ox (e ▸ hz))).symm)
      (fun z hz => (augment_rows no B sz hi hz hy (fun e => oy (e ▸ hz))).symm)
    have p := w x sx
    have q := w y sy
    rw [M.n] at t
    have := rowcount i hi
    omega
  have t := sum_le_sum (s := I) fun i hi => M.cl _ ((row_sub G W I i).trans sub) (cl i hi)
  rw [sum_const,smul_eq_mul,sz] at t
  unfold f at cost
  omega
lemma five_augment (M : Core G r X 5) (hr : 12 ≤ r) (low : ∀ x ∈ X, r+1 ≤ deg G X x)
    (cheap : mass G X ≤ r*X.card+7*r) :
    ∃ (I : Finset V) (v : V), I.card = 5 ∧ Base G X I ∧ v ∈ I ∧
      ∀ i ∈ I, deg G X i ≤ r+1+(if i=v then 1 else 0) := by
  let L := X.filter fun x => deg G X x ≤ r+1
  let W := X.filter fun x => deg G X x ≤ r+2
  have sub : W ⊆ X := filter_subset ..
  have ls : L ⊆ X := filter_subset ..
  have l (x : V) (hx : x ∈ L) : deg G X x ≤ r+1 := (mem_filter.mp hx).2
  have w (x : V) (hx : x ∈ W) : deg G X x ≤ r+2 := (mem_filter.mp hx).2
  have sw : L ⊆ W := fun x hx => mem_filter.mpr ⟨ls hx,(l x hx).trans (by omega)⟩
  have size : 8*r+3 ≤ L.card+W.card := by
    have point (x : V) (hx : x ∈ X) :
        r+3 ≤ deg G X x + (if x ∈ L then 1 else 0) + (if x ∈ W then 1 else 0) := by
      have := low x hx
      simp only [L,W,mem_filter,hx,true_and]
      split_ifs <;> omega
    have p := sum_le_sum point
    simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,filter_mem_eq_inter,
      inter_eq_right.mpr sub,inter_eq_right.mpr ls,Nat.cast_id] at p
    have n := M.n
    unfold mass cnt at cheap
    linarith only [n,p,cheap]
  obtain ⟨J,hj,cj,ind,v,hv,out⟩ := augment_four M (by omega) sw sub l w size
  have o : v ∉ J := fun h => out _ h (.inl rfl)
  have n : (insert v J).card = 5 := by rw [card_insert_of_notMem o,cj]
  refine ⟨insert v J,v,n,⟨insert_subset_iff.mpr ⟨sub hv,hj.trans ls⟩,
    indep_insert ind (fun i hi e => out i hi (.inr e.symm)),by rw [n]; exact M.cap⟩,
    mem_insert_self ..,?_⟩
  intro i hi
  rcases mem_insert.mp hi with eq|e
  · subst i; simpa using w v hv
  · have := l _ (hj e)
    omega
def major (b : ℕ) := max 2 b
def minor (b : ℕ) := max 2 (b+1)
lemma split_misses {f g : ℕ} (ineq : f*g ≤ a*b + f + g) (p : major a < f)
    (q : major b < g) : f ≤ minor a ∧ g ≤ minor b := by
  unfold major at p q
  unfold minor
  have l : f ≤ a+1 := by
    by_contra! h
    have h' : (a+2)*(g-1) ≤ f*(g-1) := Nat.mul_le_mul_right _ h
    have eq : g-1+1=g := by omega
    have m : a*b ≤ a*(g-1) := Nat.mul_le_mul_left _ (by omega)
    linarith only [ineq,h',eq,m,congrArg (fun w => f*w) eq,show 3 ≤ g by omega]
  have m : g ≤ b+1 := by
    by_contra! h
    have h' : (b+2)*(f-1) ≤ g*(f-1) := Nat.mul_le_mul_right _ h
    have eq : f-1+1=f := by omega
    have m : a*b ≤ b*(f-1) := by rw [mul_comm a]; exact Nat.mul_le_mul_left _ (by omega)
    linarith only [ineq,h',eq,m,congrArg (fun w => g*w) eq,show 3 ≤ f by omega]
  omega
lemma price_arith {m k e : ℕ} (hr : 12 ≤ r) (he : e ≤ 1) (h : k ≤ m)
    (l : m ≤ b+3+e) (z : b=0 → m=0)
    (bill : 2*(r-1)*m + m + 2*k*minor b ≤
      2*(r-1)*(b+1) + m^2 + 2*m*minor b + 2*k*major b) :
    k+m ≤ 4*b+2*e := by
  by_contra! bad
  have hb : b ≤ 2 := by omega
  have hm : b+1 ≤ m := by omega
  have pull : 22*m + m + 2*k*minor b ≤
      22*(b+1) + m^2 + 2*m*minor b + 2*k*major b := by
    have w := Nat.mul_le_mul_left (r-1-11) hm
    have q : r-1-11+11=r-1 := by omega
    linarith only [w,bill, congrArg (fun a => a*m) q, congrArg (fun a => a*(b+1)) q]
  have d : m ≤ 6 := by omega
  have e : 1 ≤ b := by omega
  interval_cases b <;> norm_num [minor,major] at pull <;> interval_cases m <;> omega
lemma price_local (C : Palette G r) (hr : 12 ≤ r) (_k : CliqueCap G X (r-1))
    (h : Few G X r 3) (sub : A ⊆ X) (hi : i ∈ A) (cl : G.IsClique (A:Set V))
    {e : ℕ} (he : e ≤ 1) (di : deg G X i ≤ r+1+e) (p : A.card+b=r-1) :
    4*A.card+(visits G X A i (major b)).card+(visits G X A i (minor b)).card ≤
      4*(r-1)+2*e := by
  have le : major b ≤ minor b := by unfold major minor; omega
  have l := visit_bound sub hi cl (minor b)
  have z (zero : b=0) : (visits G X A i (minor b)).card = 0 := by
    by_contra no
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
    obtain ⟨m,_,one⟩ := mem_filter.mp hx
    obtain ⟨u,out⟩ := mem_sdiff.mp m
    have w := h (insert x A) (insert_subset_iff.mpr ⟨u,sub⟩) (by
      rw [card_insert_of_notMem out]; omega)
    have g : mass Gᶜ A = 0 := indep_mass (by simpa)
    rw [mass_insert Gᶜ out,g] at w
    unfold minor at one
    omega
  have q := price_arith hr he (card_le_card (visits_mono G X A i le))
    (by omega : (visits G X A i (minor b)).card ≤ b+3+e) z
    (visit_bill C X i cl p _ _ le)
  omega
def deficit (G : SimpleGraph V) (X I : Finset V) (r : ℕ) (i : V) :=
  r-1-(row G X I i).card
def price (G : SimpleGraph V) (X I : Finset V) (r : ℕ) (x i : V) : ℕ :=
  charge G X I x i (major (deficit G X I r i)) +
  charge G X I x i (minor (deficit G X I r i))
lemma deficit_eq (k : CliqueCap G X (r-1)) (B : Base G X I) (hi : i ∈ I) :
    (row G X I i).card + deficit G X I r i = r-1 :=
  Nat.add_sub_of_le (k _ (row_sub ..) (B.row_cl hi))
lemma price_double (C : Palette G r) (k : CliqueCap G X (r-1)) (B : Base G X I)
    (hx : x ∈ X) (h : (Davis617.support G I x).card = 2) :
    2 ≤ ∑ i ∈ I, price G X I r x i := by
  obtain ⟨i,j,ne,w⟩ := card_eq_two.mp h
  obtain ⟨hi,hj,oi,oj,ai,aj⟩ := B.double_out ne w
  have prod := double_budget C (row_disjoint _ _ _ ne) (B.row_cl hi) (B.row_cl hj) oi oj
    (deficit_eq k B hi) (deficit_eq k B hj) (B.two_cap hx ne w)
  have sub : ({i,j}:Finset V) ⊆ I := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  apply le_trans _ (sum_le_sum_of_subset (f := price G X I r x) sub)
  rw [sum_pair ne]
  have eq (v : V) (t : ℕ) (o : x ∉ row G X I v) (ed : G.Adj v x) :
      charge G X I x v t = if deg Gᶜ (row G X I v) x ≤ t then 1 else 0 := by
    simp [charge,visits,ed,hx,o]
  have alt := split_misses prod
  have l (a : ℕ) : major a ≤ minor a := by unfold major minor; omega
  have p := l (deficit G X I r i)
  have q := l (deficit G X I r j)
  simp only [price,eq i _ oi ai,eq j _ oj aj]
  split_ifs <;> omega
lemma price_sum (G : SimpleGraph V) (X I : Finset V) (i : V) (r : ℕ) :
    ∑ x ∈ X, price G X I r x i =
      (visits G X (row G X I i) i (major (deficit G X I r i))).card +
      (visits G X (row G X I i) i (minor (deficit G X I r i))).card := by
  have eq (t : ℕ) :
      ∑ x ∈ X, charge G X I x i t = (visits G X (row G X I i) i t).card := by
    have sub : visits G X (row G X I i) i t ⊆ X := (filter_subset ..).trans sdiff_subset
    simp only [charge,sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr sub]
  simp only [price,sum_add_distrib,eq]
lemma price_bound (C : Palette G r) (hr : 12 ≤ r) (k : CliqueCap G X (r-1)) (h : Few G X r 3)
    (B : Base G X I) (e : V → ℕ) (small : ∀ i ∈ I, e i ≤ 1)
    (low : ∀ i ∈ I, deg G X i ≤ r+1+e i) :
    6*X.card ≤ I.card*(6*r)+4*∑ i ∈ I, e i := by
  have cover (x : V) (hx : x ∈ X) :
      6 ≤ 2*(Davis617.support G I x).card + 4*solo G X I x + ∑ i ∈ I, price G X I r x i := by
    have u := B.nbr hx
    by_cases one : (Davis617.support G I x).card = 1
    · have := B.solo_pos hx one; omega
    by_cases two : (Davis617.support G I x).card = 2
    · have := price_double C k B hx two; omega
    omega
  have total := sum_le_sum cover
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    Local617.support_total G X I B.sub,solo_total,sum_comm (s := X) (t := I)] at total
  have each (i : V) (hi : i ∈ I) :
      2*(deg G X i+1) + 4*(row G X I i).card + (∑ x ∈ X, price G X I r x i) ≤
        6*r+4*e i := by
    have q := price_local C hr k h (row_sub ..) (B.row_mem hi) (B.row_cl hi)
      (small i hi) (low i hi) (deficit_eq k B hi)
    rw [price_sum]
    have := low i hi
    omega
  have f := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum (a := 2), ← mul_sum (a := 4), ← mul_sum (a := 4)] at f
  rw [mul_comm X.card] at total
  exact total.trans f
lemma five_new (M : Core G r X 5) (hr : 12 ≤ r) :
    r*X.card+7*r < mass G X := by
  by_contra! cheap
  have low (x : V) (hx : x ∈ X) : r+1 ≤ deg G X x := by
    by_contra! h
    have := five_low_few M hr hx (le_antisymm (by omega) (M.mindeg hx))
    omega
  obtain ⟨I,v,n,b,hv,u⟩ := five_augment M hr low cheap
  have p := price_bound M.pal hr M.cl (M.three_missing (by omega)) b
    (fun i => if i=v then 1 else 0) (fun _ _ => by split <;> omega) u
  simp [hv,n,M.n] at p
  omega
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
lemma clique_of_max_mass (e : X.card^2 ≤ mass G X + X.card) :
    G.IsClique (X:Set V) := by
  intro x hx y hy ne
  by_contra no
  have a : Gᶜ.Adj x y := ⟨ne,no⟩
  have u := deg_le_of_mem a (show y ∈ X from hy)
  have l : deg Gᶜ X x ≤ mass Gᶜ X :=
    single_le_sum (f := deg Gᶜ X) (fun v _ => Nat.zero_le _) hx
  have := mass_compl G X
  omega
lemma tight_weight (hs : 2 ≤ s) (ht : 2 ≤ t) (i : IndepCap G X s) (c : CliqueCap G X t)
    (n : X.card = s*t+1) (eq : mass G X + 2 ≤ s*t*(t-1)+4*t)
    (w : V → ℕ) (p : ℕ)
    (h : ∀ A ⊆ X, A.card = t → G.IsClique (A:Set V) → p ≤ ∑ v ∈ A, w v) :
    (s-2)*p ≤ ∑ v ∈ X, w v := by
  induction s,hs using Nat.le_induction generalizing X with
  | base => simp
  | succ s hs ih =>
    obtain ⟨u,hu,low⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
    have t1 : t-1+1=t := by omega
    have hmin : deg G X u < t := by
      by_contra! z
      have m : X.card*t ≤ mass G X := cnt_sum G X X _ fun v hv => z.trans (low v hv)
      rw [n] at m
      nlinarith only [m,eq,Nat.mul_le_mul_right t hs,
        congrArg (fun z => (s+1)*t*z) t1]
    have sub := block_subset G hu
    have b := card_sdiff_add_card_eq_card sub
    rw [block_card,n,Nat.succ_mul] at b
    have step := i.delete_block hu
    have sz : (block G X u).card = t := by
      rw [block_card]
      by_contra no
      obtain ⟨Y,sy,ny,m⟩ := trim_cap (t := t) (by omega) step (by omega)
      have l := product_floor hs ht (step.mono sy) (c.mono (sy.trans sdiff_subset)) ny
      have a := complete_floor G (deg G X u) sub (block_card ..) (fun x hx => low x (sub hx))
      let k := (X \ block G X u).card - (s*t+1)
      have e : k + deg G X u + 1 = t := by unfold k; omega
      change mass G Y + 2*t*k ≤ _ at m
      have gain : t*(t-1) < (deg G X u)*(deg G X u+1)+2*t*k := by
        have e' : k + deg G X u = t-1 := by omega
        have : 1 ≤ k := by omega
        rw [← e',← e]
        nlinarith
      linarith only [gain,l,m,a,eq]
    have card := block_card G X u
    have nn : (X \ block G X u).card = s*t+1 := by omega
    have l := product_floor hs ht step (c.mono sdiff_subset) nn
    have a := cnt_sum G (block G X u) X (t-1) (fun x hx => by
      have := low x (sub hx)
      omega)
    have z := part_cnt G sub
    have y := mass_compl G (block G X u)
    rw [sz] at a y
    have e : mass G (X \ block G X u) + 2 ≤ s*t*(t-1)+4*t := by
      linarith only [z,a,y,eq,congrArg (fun x => t*x) t1,Nat.zero_le (mass Gᶜ (block G X u))]
    have cl : G.IsClique ((block G X u):Set V) := by
      apply clique_of_max_mass
      rw [sz]
      linarith only [l,z,a,eq,congrArg (fun x => t*x) t1]
    have rest := ih step (c.mono sdiff_subset) nn e
      (fun A ha => h _ (ha.trans sdiff_subset))
    rw [show s+1-2=s-2+1 by omega,add_one_mul,← sum_sdiff (f := w) sub]
    exact Nat.add_le_add rest (h _ sub sz cl)
lemma many_fives (M : Core G r X 5) (hr : 13 ≤ r)
    (w : V → ℕ) (price : ∀ I ⊆ X, I.card = 5 → G.IsIndepSet (I:Set V) →
      3 ≤ ∑ x ∈ I, w x) : (r-2)*3 ≤ ∑ x ∈ X, w x := by
  have c := M.pal
  have n := M.n
  have l := five_new M (by omega)
  obtain ⟨color,j,no,rfl⟩ := c.realized
  by_contra! small
  have lower (k : Fin r) (hk : k ∈ univ.erase j) :
      r*5*4+19 ≤ 2*((targetGraph color k).induce (X:Set V)).edgeFinset.card := by
    rw [← mass_eq]
    by_contra! bad
    have co (A : Finset V) (cl : (targetGraph color k).IsClique (A:Set V)) :
        (targetGraph color j).IsIndepSet (A:Set V) := by
      intro x hx y hy ne a
      obtain ⟨_,p⟩ := cl hx hy ne
      obtain ⟨_,q⟩ := a
      exact (mem_erase.mp hk).1 (p.symm.trans q)
    exact small.not_ge (tight_weight (s:=r) (t:=5) (by omega) (by decide)
      ((palette_of_no color k c.hr no).cap X)
      (fun A ha cl => M.cap _ ha (co _ cl)) (by omega) (by omega)
      w 3 fun A ha sz cl => price A ha sz (co _ cl))
  have bill := sum_le_sum lower
  rw [sum_const, ← mul_sum (a := 2), sum_other_colors,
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
  rw [n] at part l
  nlinarith [show r-1+1=r by omega]
lemma five_surplus (M : Core G r X 5) (hr : 13 ≤ r) :
    mass G X ≤ r*X.card + 6*r+18 := by
  have bill := M.pal.other_budget (by omega) M.cap M.n
  rw [M.n] at bill ⊢
  have q : r-1+1=r := by omega
  nlinarith only [bill,q,congrArg (fun a => r*a) q]
lemma five_degree (M : Core G r X 5) (hr : 13 ≤ r) (hx : x ∈ X) : r+1 ≤ deg G X x := by
  by_contra! h
  have low := five_low_few M (by omega) hx (le_antisymm (by omega) (M.mindeg hx))
  have high := five_surplus M hr
  omega
def extra (G : SimpleGraph V) (X : Finset V) (r : ℕ) (x : V) := deg G X x - (r+1)
lemma five_affordable (M : Core G r X 5) (hr : 13 ≤ r) :
    ∃ I : Finset V, I.card = 5 ∧ Base G X I ∧ ∑ i ∈ I, extra G X r i ≤ 2 := by
  by_contra! no
  have l := many_fives M hr (extra G X r) (fun I sub sz ind =>
    no I sz ⟨sub,ind,by rw [sz]; exact M.cap⟩)
  have e : ∑ i ∈ X, (extra G X r i + (r+1)) = mass G X :=
    sum_congr rfl fun i hi => Nat.sub_add_cancel (five_degree M hr hi)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at e
  have h := five_surplus M hr
  rw [M.n] at h e
  nlinarith [show r-2+2=r by omega]
def strong5 (z : Bool) (b : ℕ) := if z = true ∧ b=4 then 1 else 2
def weak5 (z : Bool) (b : ℕ) :=
  if b=0 then 2 else if z=true ∧ b=4 then 3 else if z=true ∧ b=1 then 6 else 4
lemma split5 {f g : ℕ} (z : Bool) (size : a+b ≤ 5)
    (bill : f*g ≤ a*b+f+g) (p : strong5 z a < f) (q : strong5 z b < g) :
    f ≤ weak5 z a := by
  have bad (u v d : ℕ) (hu : u ≤ f) (hv : v ≤ g) (hd : a*b ≤ d)
      (hu' : 1 ≤ u) (hv' : 1 ≤ v) (lt : d+u+v < u*v) : False := by
    nlinarith [Nat.mul_le_mul hu hv,Nat.mul_le_mul hu' (show g-v ≤ g-v from le_rfl),
      Nat.mul_le_mul hv' (show f-u ≤ f-u from le_rfl)]
  have d : a*b ≤ 6 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
  unfold strong5 at p q
  unfold weak5
  by_contra! no
  by_cases l : z=true ∧ b=4
  · have : a*b ≤ 4 := by obtain ⟨_,rfl⟩ := l; omega
    by_cases aa : a = 0
    · exact bad 3 2 0 (by split_ifs at p <;> omega) (by split_ifs at q; omega)
        (by simp [aa]) (by decide) (by decide) (by decide)
    obtain ⟨rfl,b4⟩ := l
    have : a=1 := by omega
    exact bad 7 2 4 (by simp [this] at no; omega) (by split_ifs at q <;> omega)
      (by rw [this,b4]) (by decide) (by decide) (by decide)
  have v : 3 ≤ g := by rw [if_neg l] at q; omega
  by_cases t : a=0 ∨ z=true ∧ a=4
  · have e : a*b ≤ 4 := by rcases t with u|⟨_,u⟩ <;> rw [u] <;> omega
    by_cases u : a=0
    · exact bad 3 3 0 (by simp [u] at no; omega) v (by simp [u])
        (by decide) (by decide) (by decide)
    have m : f ≤ 3 := by
      by_contra! h
      exact bad 4 3 4 h v e (by decide) (by decide) (by decide)
    split_ifs at no <;> omega
  rw [if_neg (fun u => t (.inl u)), if_neg (fun u => t (.inr u))] at no
  exact bad 5 3 6 (by split_ifs at no <;> omega) v d (by decide) (by decide) (by decide)
lemma super_bill (C : Palette G r) (cl : G.IsClique (A:Set V))
    (d : Disjoint A B) (p : A.card + b = r-1) :
    2*(r-1)*B.card + B.card + mass G B ≤
      2*(r-1)*(b+1) + B.card^2 + 2*cnt Gᶜ B A := by
  have f := C.small_mass (A ∪ B)
  have e : mass Gᶜ A = 0 := indep_mass (by simpa)
  rw [card_union_of_disjoint d, mass_union Gᶜ d, e] at f
  have h : A.card + (b+1)=r := by have := C.hr; omega
  linarith only [f, mass_compl G B,congrArg (fun u => u*(r-1)) h]
lemma super_visit (C : Palette G r) (c : IndepCap G X 5) (i : V)
    (cl : G.IsClique (A:Set V)) (p : A.card + b = r-1) (t u : ℕ) (h : t ≤ u) :
    let k := (visits G X A i t).card
    let m := (visits G X A i u).card
    2*(r-1)*m + 3*m + 2*k*u ≤ 10 + 2*(r-1)*(b+1) + m^2 + 2*m*u + 2*k*t := by
  let K := visits G X A i t
  let M := visits G X A i u
  have d : Disjoint A M := Finset.disjoint_right.mpr fun _ hz =>
    (mem_sdiff.mp (mem_filter.mp hz).1).2
  have l : K ⊆ M := visits_mono _ _ _ _ h
  have b1 := super_bill C cl d p
  have b2 := cnt_ub Gᶜ K A t fun _ hv => (mem_filter.mp hv).2.2
  have b3 := cnt_ub Gᶜ (M \ K) A u fun _ hv => (mem_filter.mp (mem_sdiff.mp hv).1).2.2
  have b4 := cnt_sdiff (G := Gᶜ) l A
  have b5 := card_sdiff_add_card_eq_card l
  dsimp only
  change 2*(r-1)*M.card + 3*M.card + 2*K.card*u ≤ 10 +
    2*(r-1)*(b+1) + M.card^2 + 2*M.card*u + 2*K.card*t
  have lo := floor_mass (c.mono (show M ⊆ X from (filter_subset ..).trans sdiff_subset)) 1
  linarith only [lo,b1,b2,b3,b4,congrArg (fun z => z*u) b5]
def premium (z : Bool) (b : ℕ) := if z=true ∧ b=1 then 1 else 0
lemma super_arith {m k e : ℕ} (hr : 13 ≤ r) (z : Bool) (he : e ≤ 2) (h : k ≤ m)
    (l : m ≤ b+3+e) (zero : b=0 → m=0)
    (tie : b=4 → e=2 → z=true) (one : z=true → b=1 → e=0)
    (bill : 2*(r-1)*m + m + 2*k*weak5 z b ≤
      2*(r-1)*(b+1) + m^2 + 2*m*weak5 z b + 2*k*strong5 z b)
    (sup : 2*(r-1)*m + 3*m + 2*k*weak5 z b ≤ 10+
      2*(r-1)*(b+1) + m^2 + 2*m*weak5 z b + 2*k*strong5 z b) :
    k+m ≤ 4*b+premium z b := by
  by_contra! bad
  have hb : b ≤ 4 := by omega
  have lb : 1 ≤ b := by omega
  have hm : b+1 ≤ m := by omega
  have pull : 24*m + m + 2*k*weak5 z b ≤
      24*(b+1) + m^2 + 2*m*weak5 z b + 2*k*strong5 z b := by
    have w := Nat.mul_le_mul_left (r-1-12) hm
    have q : r-1-12+12=r-1 := by omega
    linarith only [w,bill,congrArg (fun a => a*m) q,congrArg (fun a => a*(b+1)) q]
  have pull' : 24*m + 3*m + 2*k*weak5 z b ≤ 10+
      24*(b+1) + m^2 + 2*m*weak5 z b + 2*k*strong5 z b := by
    have w := Nat.mul_le_mul_left (r-1-12) hm
    have q : r-1-12+12=r-1 := by omega
    linarith only [w,sup,congrArg (fun a => a*m) q,congrArg (fun a => a*(b+1)) q]
  have mm : m ≤ 9 := by omega
  clear bill sup
  cases z <;> interval_cases b <;>
    norm_num [weak5,strong5,premium] at tie one pull pull' bad <;>
    first | omega | (interval_cases m <;> omega)
lemma super_local (C : Palette G r) (hr : 13 ≤ r) (c : IndepCap G X 5) (flag : Bool)
    (h : Few G X r 3) (sub : A ⊆ X) (hi : i ∈ A) (cl : G.IsClique (A:Set V))
    {e : ℕ} (he : e ≤ 2) (tie : b=4 → e=2 → flag=true)
    (one : flag=true → b=1 → e=0) (di : deg G X i ≤ r+1+e) (p : A.card+b=r-1) :
    4*A.card+(visits G X A i (strong5 flag b)).card+(visits G X A i (weak5 flag b)).card ≤
      4*(r-1)+premium flag b := by
  have le : strong5 flag b ≤ weak5 flag b := by unfold strong5 weak5; split_ifs <;> omega
  have l := visit_bound sub hi cl (weak5 flag b)
  have z (zero : b=0) : (visits G X A i (weak5 flag b)).card = 0 := by
    by_contra no
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
    obtain ⟨m,_,one⟩ := mem_filter.mp hx
    obtain ⟨u,out⟩ := mem_sdiff.mp m
    have w := h (insert x A) (insert_subset_iff.mpr ⟨u,sub⟩) (by
      rw [card_insert_of_notMem out]; omega)
    have g : mass Gᶜ A = 0 := indep_mass (by simpa)
    rw [mass_insert Gᶜ out,g] at w
    simp [weak5,zero] at one
    omega
  have q := super_arith hr flag he (card_le_card (visits_mono G X A i le))
    (by omega : (visits G X A i (weak5 flag b)).card ≤ b+3+e) z tie one
    (visit_bill C X i cl p _ _ le) (super_visit C c i cl p _ _ le)
  omega
def price5 (flag : Bool) (G : SimpleGraph V) (X I : Finset V) (r : ℕ) (x i : V) : ℕ :=
  charge G X I x i (strong5 flag (deficit G X I r i)) +
  charge G X I x i (weak5 flag (deficit G X I r i))
lemma price5_double (flag : Bool) (C : Palette G r) (k : CliqueCap G X (r-1)) (B : Base G X I)
    (small : (∑ i ∈ I, deficit G X I r i) ≤ 5) (hx : x ∈ X) (h : (Davis617.support G I x).card = 2) :
    2 ≤ ∑ i ∈ I, price5 flag G X I r x i := by
  obtain ⟨i,j,ne,w⟩ := card_eq_two.mp h
  obtain ⟨hi,hj,oi,oj,ai,aj⟩ := B.double_out ne w
  have prod := double_budget C (row_disjoint _ _ _ ne) (B.row_cl hi) (B.row_cl hj) oi oj
    (deficit_eq k B hi) (deficit_eq k B hj) (B.two_cap hx ne w)
  have sub : ({i,j}:Finset V) ⊆ I := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  apply le_trans _ (sum_le_sum_of_subset (f := price5 flag G X I r x) sub)
  rw [sum_pair ne]
  have eq (v : V) (t : ℕ) (o : x ∉ row G X I v) (ed : G.Adj v x) :
      charge G X I x v t = if deg Gᶜ (row G X I v) x ≤ t then 1 else 0 := by
    simp [charge,visits,ed,hx,o]
  have du := (sum_le_sum_of_subset (f := deficit G X I r) sub).trans small
  rw [sum_pair ne] at du
  have alt := split5 flag du prod
  rw [add_comm] at du
  rw [mul_comm,mul_comm (deficit G X I r i),add_right_comm] at prod
  have rev := split5 flag du prod
  have l (a : ℕ) : strong5 flag a ≤ weak5 flag a := by unfold strong5 weak5; split_ifs <;> omega
  have p := l (deficit G X I r i)
  have q := l (deficit G X I r j)
  simp only [price5,eq i _ oi ai,eq j _ oj aj]
  split_ifs <;> omega
lemma price5_sum (flag : Bool) (G : SimpleGraph V) (X I : Finset V) (i : V) (r : ℕ) :
    ∑ x ∈ X, price5 flag G X I r x i =
      (visits G X (row G X I i) i (strong5 flag (deficit G X I r i))).card +
      (visits G X (row G X I i) i (weak5 flag (deficit G X I r i))).card := by
  have eq (t : ℕ) :
      ∑ x ∈ X, charge G X I x i t = (visits G X (row G X I i) i t).card := by
    have sub : visits G X (row G X I i) i t ⊆ X := (filter_subset ..).trans sdiff_subset
    simp only [charge,sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr sub]
  simp only [price5,sum_add_distrib,eq]
lemma sum_deficit (M : Core G r X a) (B : Base G X I) (sz : I.card = a) :
    (∑ i ∈ I, deficit G X I r i) + 2 ≤ a + ∑ i ∈ I, extra G X r i := by
  have l := row_total B
  have u := sum_le_sum (s:=I) (fun i (_ : i ∈ I) =>
    show deg G X i + 1 ≤ r+2 + extra G X r i by unfold extra; omega)
  have e := sum_congr (s₁:=I) rfl (fun i hi => deficit_eq M.cl B hi)
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at e
  rw [sum_add_distrib (s := I) (f := fun _ => r+2),sum_const,smul_eq_mul,sz] at u
  rw [M.n] at l
  linarith only [l,u,e,congrArg (fun b => a*b) (show r-1+1=r by have := M.hr; omega)]
lemma choose_flag (I : Finset V) (b e : V → ℕ) (sb : (∑ i ∈ I, b i) ≤ 5)
    (se : (∑ i ∈ I, e i) ≤ 2) :
    ∃ flag : Bool, (∀ i ∈ I, b i = 4 → e i = 2 → flag=true) ∧
      (∀ i ∈ I, flag=true → b i = 1 → e i = 0) ∧
      (∑ i ∈ I, premium flag (b i)) ≤ 1 := by
  by_cases h : ∃ i ∈ I, b i = 4 ∧ e i = 2
  · obtain ⟨i,hi,p,q⟩ := h
    refine ⟨true,fun _ _ _ _ => rfl,?_,?_⟩
    · intro j hj _ d
      have t := sum_erase_add I e hi
      have l : e j ≤ ∑ k ∈ I.erase i, e k :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨by rintro rfl; omega,hj⟩)
      omega
    · rw [← sum_erase_add I _ hi]
      have l := sum_le_sum (s:=I.erase i)
        (fun j _ => show premium true (b j) ≤ b j by unfold premium; split <;> omega)
      have t := sum_erase_add I b hi
      rw [p]
      rw [show premium true 4 = 0 by decide]
      omega
  push Not at h
  refine ⟨false,fun i hi p q => False.elim (h _ hi p q),by simp,?_⟩
  simp [premium]
lemma no_five_core (M : Core G r X 5) (hr : 13 ≤ r) : False := by
  obtain ⟨I,sz,B,cheap⟩ := five_affordable M hr
  have small : (∑ i ∈ I, deficit G X I r i) ≤ 5 := by have := sum_deficit M B sz; omega
  obtain ⟨flag,tie,one,prem⟩ := choose_flag I _ _ small cheap
  have cover (x : V) (hx : x ∈ X) :
      6 ≤ 2*(Davis617.support G I x).card + 4*solo G X I x + ∑ i ∈ I, price5 flag G X I r x i := by
    have u := B.nbr hx
    by_cases one : (Davis617.support G I x).card = 1
    · have := B.solo_pos hx one; omega
    by_cases two : (Davis617.support G I x).card = 2
    · have := price5_double flag M.pal M.cl B small hx two; omega
    omega
  have total := sum_le_sum cover
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    Local617.support_total G X I B.sub,solo_total,sum_comm (s := X) (t := I)] at total
  have each (i : V) (hi : i ∈ I) :
      2*(deg G X i+1) + 4*(row G X I i).card + (∑ x ∈ X, price5 flag G X I r x i) ≤
        6*r + 2*extra G X r i + premium flag (deficit G X I r i) := by
    have q := super_local M.pal hr M.cap flag (M.three_missing (by omega)) (row_sub ..)
      (B.row_mem hi) (B.row_cl hi) ((single_le_sum (fun _ _ => Nat.zero_le _) hi).trans cheap)
      (tie i hi) (one i hi) (by unfold extra; omega) (deficit_eq M.cl B hi)
    rw [price5_sum]
    have u : deg G X i ≤ r+1+extra G X r i := by unfold extra; omega
    omega
  have f := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum (a := 2), ← mul_sum (a := 4), ← mul_sum (a := 2)] at f
  rw [mul_comm X.card] at total
  have t := total.trans f
  rw [M.n,sz] at t
  omega
def sur (G : SimpleGraph V) (X : Finset V) (d : ℕ) (x : V) := deg G X x - d
lemma sur_sum (lo : ∀ x ∈ X, d ≤ deg G X x) :
    (∑ x ∈ X, sur G X d x) + d*X.card = mass G X := by
  have l : ∑ x ∈ X, (sur G X d x + d) = mass G X :=
    sum_congr rfl fun x hx => Nat.sub_add_cancel (lo x hx)
  rwa [sum_add_distrib,sum_const,smul_eq_mul,mul_comm X.card] at l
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
lemma sparse_contacts (c : PairBound G X t) (sa : A ⊆ X) (cl : G.IsClique (A:Set V))
    (hx : x ∈ X) (hy : y ∈ A) (out : x ∉ A) (no : ¬G.Adj x y) :
    X.card + deg G A x ≤ t + (deg G X x+1) + (deg G X y+1) :=
  common_overlap c hx (sa hy) (fun e => out (e.symm ▸ hy)) no
    ((nbrs_sub G A x).trans sa) (fun _ h => nbrs_adj h)
    (fun _ h => cl hy (nbrs_sub G A x h) (fun e => no (e.symm ▸ nbrs_adj h)))
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
variable {L W : Finset V} {u h : ℕ}
lemma concentrated (C : Palette G r) (k : CliqueCap G Y (r-1))
    (sub : B ⊆ Y) (support : ∀ x ∈ Y, ∀ y ∈ Y, Gᶜ.Adj x y → x ∈ B)
    (little : 2*Y.card+2 < 3*r) : 2*Y.card ≤ 2*(r-1)+B.card := by
  by_contra! bad
  have l : r ≤ Y.card := by omega
  obtain ⟨x,hx,y,hy,ne,no⟩ := has_gap k Subset.rfl (by omega)
  have pos : 2 ≤ B.card := by
    have h : ({x,y}:Finset V) ⊆ B := insert_subset_iff.mpr
      ⟨support x hx y hy ⟨ne,no⟩,singleton_subset_iff.mpr
        (support y hy x hx ⟨ne.symm,fun u => no u.symm⟩)⟩
    simpa [ne] using card_le_card h
  have eq : mass Gᶜ Y = mass Gᶜ B := by
    have z : cnt Gᶜ (Y \ B) Y = 0 := by
      rw [cnt_eq]
      apply sum_eq_zero
      intro v hv
      apply sum_eq_zero
      intro u hu
      exact if_neg (fun e => (mem_sdiff.mp hv).2 (support v (mem_sdiff.mp hv).1 u hu e))
    have q := cnt_sdiff (G:=Gᶜ) sub Y
    have t := cnt_sdiff (G:=Gᶜ) sub B
    have z' := cnt_right (G:=Gᶜ) sub (Y \ B)
    rw [symm_cnt Gᶜ Y B] at t
    unfold mass
    omega
  have p := C.small_mass Y
  rw [eq] at p
  have rel : B.card ≤ 2*(Y.card-r)+1 := by omega
  have lt : 2*(Y.card-r)+1 < r-1 := by omega
  have m := mass_upper Gᶜ B
  have prod := Nat.mul_lt_mul_of_pos_left lt (show 0 < 2*(Y.card-r) by omega)
  have n : r+(Y.card-r) = Y.card := by omega
  nlinarith only [p,m,rel,prod,pos,Nat.mul_le_mul rel (show B.card-1 ≤ 2*(Y.card-r) by omega),
    congrArg (fun v => (r-1)*v) n,congrArg (fun u => u*B.card)
      (show B.card-1+1=B.card by omega)]
lemma reflected_size (C : Palette G r) (k : CliqueCap G Y (r-1))
    (w : V → ℕ) (q p : ℕ)
    (bound : ∀ x ∈ Y, ∀ y ∈ Y, Gᶜ.Adj x y → p+q+1 ≤ w x + w y)
    (le : p ≤ q) (little : 2*Y.card+2 < 3*r) :
    2*Y.card ≤ 2*(r-1)+(Y.filter fun x => p < w x).card+(Y.filter fun x => q < w x).card := by
  let P := Y.filter fun x => p < w x
  let Q := Y.filter fun x => q < w x
  have sub : Q ⊆ Y := filter_subset ..
  have inc : Q ⊆ P := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,le.trans_lt b⟩
  have size := card_sdiff_add_card_eq_card sub
  have num := card_sdiff_add_card_eq_card inc
  have c := concentrated C (k.mono sdiff_subset)
    (sdiff_subset_sdiff_left Q (show P ⊆ Y from filter_subset ..)) (by
      intro x hx y hy e
      obtain ⟨sx,ox⟩ := mem_sdiff.mp hx
      obtain ⟨sy,oy⟩ := mem_sdiff.mp hy
      have f : w y ≤ q := le_of_not_gt fun lt => oy (mem_filter.mpr ⟨sy,lt⟩)
      have b := bound _ sx _ sy e
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sx,by omega⟩,ox⟩) (by omega)
  change 2*Y.card ≤ 2*(r-1)+P.card+Q.card
  omega
lemma palette_cover (C : Palette G r) (k : CliqueCap G Y (r-1))
    (w : V → ℕ) (d : ℕ)
    (bound : ∀ x ∈ Y, ∀ y ∈ Y, Gᶜ.Adj x y → d ≤ w x + w y)
    (little : 2*Y.card+2 < 3*r) :
    Y.card*d ≤ (r-1)*d+∑ x ∈ Y, w x := by
  let f (p : ℕ) := (Y.filter fun x => p < w x).card
  have h (p : ℕ) (hp : p ∈ range d) :
      2*Y.card ≤ 2*(r-1) + f p + f (d-1-p) := by
    have u := mem_range.mp hp
    rcases le_total p (d-1-p) with e|e
    · exact reflected_size C k w _ _ (fun x hx y hy a => by
        have := bound x hx y hy a; omega) e little
    rw [add_right_comm]
    exact reflected_size C k w _ _ (fun x hx y hy a => by
      have := bound x hx y hy a; omega) e little
  have z := sum_le_sum h
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,
    card_range,smul_eq_mul,sum_range_reflect f] at z
  have b : (∑ p ∈ range d, f p) ≤ ∑ x ∈ Y, w x := by
    have e : ∀ p, f p = ∑ v ∈ Y, if p < w v then 1 else 0 := fun _ => by
      simp only [f,sum_boole,Nat.cast_id]
    simp_rw [e]
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    rw [sum_boole,Nat.cast_id]
    exact (card_le_card (show (range d).filter (fun p => p < w x) ⊆ range (w x)
      from fun _ hv => mem_range.mpr (mem_filter.mp hv).2)).trans (card_range _).le
  linarith only [b,z]
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
open Davis617
variable {u v w p q h : ℕ} {J L W : Finset V}
structure Economy (G : SimpleGraph V) (X I : Finset V) (d u : ℕ) : Prop
    extends Base G X I where
  low : ∀ x ∈ X, d ≤ deg G X x
  cheap : ∀ i ∈ I, sur G X d i ≤ u
  best : ∀ i ∈ I, ∀ x ∈ row G X I i, sur G X d i ≤ sur G X d x
lemma economic (low : ∀ x ∈ X, d ≤ deg G X x) (c : IndepCap G X s)
    (ok : ∃ I ⊆ X, G.IsIndepSet (I:Set V) ∧ I.card = s ∧ ∀ i ∈ I, sur G X d i ≤ u) :
    ∃ I : Finset V, I.card = s ∧ Economy G X I d u := by
  let z := sur G X d
  let S := X.powerset.filter fun (I : Finset V) => G.IsIndepSet (I:Set V) ∧ I.card = s ∧ ∀ i ∈ I, z i ≤ u
  have ne : S.Nonempty := by
    obtain ⟨I,hI,e⟩ := ok
    exact ⟨I,mem_filter.mpr ⟨mem_powerset.mpr hI,e⟩⟩
  obtain ⟨I,hi,best⟩ := S.exists_min_image (fun I => ∑ i ∈ I, z i) ne
  obtain ⟨sub,ind,n,t⟩ := mem_filter.mp hi
  have sb := mem_powerset.mp sub
  refine ⟨I,n,⟨⟨sb,ind,by rwa [n]⟩,low,t,?_⟩⟩
  intro i hi x hx
  change z i ≤ z x
  by_contra! cheaper
  obtain ⟨hX,sup⟩ := mem_filter.mp hx
  have out : x ∉ I := by
    intro h
    have eq := (support_pivot ind h).symm.trans sup
    obtain rfl := singleton_inj.mp eq
    exact lt_irrefl _ cheaper
  have m : x ∉ I.erase i := fun h => out (mem_of_mem_erase h)
  have h : insert x (I.erase i) ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr
      ⟨hX,(erase_subset ..).trans sb⟩),indep_insert
        (fun _ hy _ hw => ind (mem_of_mem_erase hy) (mem_of_mem_erase hw)) ?_,?_,?_⟩
    · intro y hy e
      have f : y ∈ Davis617.support G I x :=
        mem_filter.mpr ⟨mem_of_mem_erase hy,.inr e.symm⟩
      rw [sup] at f
      exact (mem_erase.mp hy).1 (mem_singleton.mp f)
    · rw [card_insert_of_notMem m,card_erase_add_one hi,n]
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact cheaper.le.trans (t _ hi)
      exact t _ (mem_of_mem_erase hy)
  have b := best _ h
  simp only [sum_insert m] at b
  have e := sum_erase_add I z hi
  omega
lemma econ_exists (low : ∀ x ∈ X, d ≤ deg G X x) (c : IndepCap G X (s+1))
    (avail : ¬IndepCap G (X.filter fun x => deg G X x ≤ d+u) s) :
    ∃ I : Finset V, I.card = s+1 ∧ Economy G X I d u := by
  apply economic low c
  unfold IndepCap at avail
  push Not at avail
  obtain ⟨I,h,ind,z⟩ := avail
  have sub := h.trans (filter_subset ..)
  have b := c _ sub ind
  exact ⟨I,sub,ind,by omega,fun i hi => by
    have := (mem_filter.mp (h hi)).2
    unfold sur; omega⟩
lemma triangle_bill (G : SimpleGraph V) (na : A.card=t) (nb : B.card=t) (nc : J.card=t)
    (cover : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ J, G.Adj x y ∨ G.Adj x z ∨ G.Adj y z) :
    t^2 ≤ cnt G A B+cnt G A J+cnt G B J := by
  by_cases pos : t = 0
  · simp [pos]
  have localBound (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) :
      t ≤ (if G.Adj x y then t else 0) + deg G J x + deg G J y := by
    by_cases adj : G.Adj x y
    · simp only [adj,↓reduceIte]; omega
    have sj : J ⊆ nbrs G J x ∪ nbrs G J y := by
      intro z hz
      rcases (cover x hx y hy z hz).resolve_left adj with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
    have h : J.card ≤ deg G J x + deg G J y := (card_le_card sj).trans (card_union_le ..)
    omega
  have w := sum_le_sum (s:=A) (fun x hx => sum_le_sum (localBound x hx))
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,na,nb,
    ← mul_sum,← sum_mul] at w
  change t*(t*t) ≤ cnt G A B * t + t*cnt G A J + t*cnt G B J at w
  apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero pos)
  linarith only [w]
lemma row_pair_budget (C : Palette G r) (dis : Disjoint A B) (ca : G.IsClique (A:Set V))
    (cb : G.IsClique (B:Set V)) (p : A.card+a = r-1) (q : B.card+b = r-1) :
    cnt G A B ≤ r-1+a*b := by
  have bill := C.small_mass (A ∪ B)
  rw [card_union_of_disjoint dis] at bill
  have m := mass_compl G (A ∪ B)
  rw [mass_union G dis,card_union_of_disjoint dis,symm_cnt] at m
  have e : r-1+1=r := by have := C.hr; omega
  linarith only [bill,m,clique_mass ca,clique_mass cb,
    congrArg (fun z => z*(r-1)) e,congrArg (fun z => z*(r-1)) p,
    congrArg (fun z => z*B.card) p,congrArg (fun z => z*a) q]
lemma two_obstruct (cap : IndepCap G Y 2) (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by
  by_contra! no
  have p := cap {x,y,z} (by simp only [insert_subset_iff,singleton_subset_iff,hx,hy,hz,and_self])
    (indep_insert (indep_insert (by simp) (by simpa using no.2.2))
      (by simpa using And.intro no.1 no.2.1))
  simp [xy,xz,yz] at p
def rowMiss (G : SimpleGraph V) (X I : Finset V) (x i : V) :=
  deg Gᶜ (row G X I i) x
lemma Base.triple (C : Palette G r) (k : CliqueCap G X (r-1))
    (B : Base G X I) (hx : x ∈ X) (n : (Davis617.support G I x).card = 3)
    (sm : ∀ i ∈ Davis617.support G I x, t ≤ rowMiss G X I x i) :
    3*t^2 ≤ 9*(r-1)+(∑ i ∈ I, deficit G X I r i)^2 := by
  let S := Davis617.support G I x
  let R := restrictRows G X I S
  let Y := R \ block G R x
  have sub : S ⊆ I := filter_subset ..
  have h : IndepCap G R 3 := by rw [← n]; exact B.induced sub
  have cap : IndepCap G Y 2 := h.delete_block (mem_filter.mpr ⟨hx,Subset.rfl⟩)
  have lists (i : V) (hi : i ∈ S) :
      ∃ A ⊆ row G X I i, A.card=t ∧ A ⊆ Y := by
    have p : t ≤ (nbrs Gᶜ (row G X I i) x).card := sm _ hi
    obtain ⟨A,sa,sz⟩ := exists_subset_card_eq p
    refine ⟨A,sa.trans (nbrs_sub ..),sz,?_⟩
    intro v hv
    have hv' := sa hv
    obtain ⟨e,s⟩ := mem_filter.mp (show v ∈ row G X I i from nbrs_sub _ _ _ hv')
    obtain ⟨ne,o⟩ := nbrs_adj hv'
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨e,s.subset.trans (singleton_subset_iff.mpr hi)⟩,?_⟩
    intro b
    exact (mem_insert.mp b).elim ne.symm (fun u => o (mem_filter.mp u).2)
  obtain ⟨u,v,w,uv,uw,vw,eq⟩ := card_eq_three.mp n
  have lu : u ∈ S := by unfold S; rw [eq]; simp
  have lv : v ∈ S := by unfold S; rw [eq]; simp
  have lw : w ∈ S := by unfold S; rw [eq]; simp
  obtain ⟨A,sa,na,ya⟩ := lists u lu
  obtain ⟨D,sd,nd,yd⟩ := lists v lv
  obtain ⟨E,se,ne,ye⟩ := lists w lw
  have z := triangle_bill G na nd ne (fun _ ha _ hd _ he =>
    two_obstruct cap (ya ha) (yd hd) (ye he)
      (fun r => Finset.disjoint_left.mp (row_disjoint _ _ _ uv) (sa ha) (r.symm ▸ sd hd))
      (fun r => Finset.disjoint_left.mp (row_disjoint _ _ _ uw) (sa ha) (r.symm ▸ se he))
      (fun r => Finset.disjoint_left.mp (row_disjoint _ _ _ vw) (sd hd) (r.symm ▸ se he)))
  let b := deficit G X I r
  have cost (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ S) (n : i ≠ j) :
      cnt G (row G X I i) (row G X I j) ≤ r-1+b i*b j :=
    row_pair_budget C (row_disjoint _ _ _ n) (B.row_cl (sub hi)) (B.row_cl (sub hj))
      (deficit_eq k B (sub hi)) (deficit_eq k B (sub hj))
  have a := (cnt_mono G sa sd).trans (cost _ lu _ lv uv)
  have d := (cnt_mono G sa se).trans (cost _ lu _ lw uw)
  have e := (cnt_mono G sd se).trans (cost _ lv _ lw vw)
  have l := sum_le_sum_of_subset (f:=b) sub
  unfold S at l
  rw [eq,sum_insert (by simp [uv,uw]),sum_pair vw] at l
  change 3*t^2 ≤ 9*(r-1)+(∑ i ∈ I, b i)^2
  nlinarith only [Nat.mul_self_le_mul_self l,z,a,d,e,
    sq_nonneg ((b u:ℤ)-b v),sq_nonneg ((b u:ℤ)-b w),sq_nonneg ((b v:ℤ)-b w)]
def posPart (b : ℕ) : ℕ := if b = 0 then 0 else 1
def twoLimit (b B p : ℕ) :=
  if B ≤ b then 1 else 1 + Nat.sqrt (1 + b*(B-b-(p-2)))
def threeLimit (r B : ℕ) := Nat.sqrt ((9*(r-1)+B^2)/3)
lemma pos_part_le (b : ℕ) : posPart b ≤ b := by unfold posPart; split <;> omega
lemma two_limit_one (b B p : ℕ) : 1 ≤ twoLimit b B p := by
  unfold twoLimit; split <;> omega
lemma pair_limit {a b f g B p : ℕ} (bill : f*g ≤ a*b+f+g)
    (sm : f ≤ g) (size : a+b ≤ B) (ex : a+b+p ≤ B+2)
    (big : a = 0 ∨ b = 0 → 3 ≤ g) :
    f ≤ twoLimit a B p ∧ (a = 0 ∨ b = 0 → f ≤ 1) := by
  have flat (zero : a=0 ∨ b=0) : f ≤ 1 := by
    by_contra! l
    have z : a*b=0 := by rcases zero with h|h <;> simp [h]
    have d : 3 ≤ g := big zero
    nlinarith only [z,bill,l,d]
  refine ⟨?_,flat⟩
  unfold twoLimit
  split
  · exact flat (.inr (by omega))
  by_cases l : f ≤ 1
  · omega
  have e : b ≤ B-a-(p-2) := by omega
  have w : (f-1)*(f-1) ≤ 1+a*(B-a-(p-2)) := by
    nlinarith only [bill,Nat.mul_le_mul_left a e,Nat.mul_le_mul_left (f-1) sm,
      congrArg (fun t => t*g) (show f-1+1=f by omega),
      congrArg (fun t => t*(f-1)) (show f-1+1=f by omega),show f-1+1=f by omega]
  have := Nat.le_sqrt.mpr w
  omega
lemma few_hit (f : Few G X r 3) (sa : A ⊆ X) (cl : G.IsClique (A:Set V))
    (n : A.card+1 = r) (hx : x ∈ X) (out : x ∉ A) :
    3 ≤ deg Gᶜ A x := by
  have h := f (insert x A) (insert_subset_iff.mpr ⟨hx,sa⟩) (by
    rwa [card_insert_of_notMem out])
  have m : mass Gᶜ A = 0 := indep_mass (by simpa)
  rw [mass_insert Gᶜ out,m] at h
  omega
def zeroHits (b : V → ℕ) (J : Finset V) := ∑ i ∈ J, if b i = 0 then 1 else 0
lemma double_limit (C : Palette G r) (k : CliqueCap G X (r-1)) (f : Few G X r 3)
    (B : Base G X I) (hx : x ∈ X) (n : (Davis617.support G I x).card=2)
    (hi : i ∈ Davis617.support G I x)
    (minim : ∀ j ∈ Davis617.support G I x, rowMiss G X I x i ≤ rowMiss G X I x j)
    (b : V → ℕ) (eqb : b = deficit G X I r) :
    rowMiss G X I x i ≤ twoLimit (b i) (∑ v ∈ I, b v) (∑ v ∈ I, posPart (b v)) ∧
    zeroHits b (Davis617.support G I x) ≤ if rowMiss G X I x i ≤ 1 then 1 else 0 := by
  have two : ∃ j, i ≠ j ∧ Davis617.support G I x = {i,j} := by
    obtain ⟨a,j,ne,eq⟩ := card_eq_two.mp n
    rw [eq] at hi
    rcases mem_insert.mp hi with rfl|h
    · exact ⟨j,ne,eq⟩
    obtain rfl := mem_singleton.mp h
    exact ⟨a,ne.symm,eq.trans (pair_comm ..)⟩
  obtain ⟨j,ne,eq⟩ := two
  obtain ⟨si,sj,oi,oj,_,_⟩ := B.double_out ne eq
  have p : (row G X I i).card + b i = r-1 := by rw [eqb]; exact deficit_eq k B si
  have q : (row G X I j).card + b j = r-1 := by rw [eqb]; exact deficit_eq k B sj
  have prod := double_budget C (row_disjoint _ _ _ ne) (B.row_cl si) (B.row_cl sj) oi oj
    p q (B.two_cap hx ne eq)
  have mi := minim j (by rw [eq]; simp)
  have sub : ({i,j}:Finset V) ⊆ I := by rw [← eq]; exact filter_subset ..
  have sz := sum_le_sum_of_subset (f:=fun v => b v) sub
  rw [sum_pair ne] at sz
  have ex := sum_le_sum_of_subset (f:=fun i => b i - posPart (b i)) sub
  rw [sum_pair ne] at ex
  have le := sum_congr (s₁:=I) rfl (fun i _ => Nat.sub_add_cancel (pos_part_le (b i)))
  rw [sum_add_distrib] at le
  change _ + _ = ∑ i ∈ I, b i at le
  have zi (z : b i=0) : 3 ≤ rowMiss G X I x i :=
    few_hit f (row_sub ..) (B.row_cl si) (by have := C.hr; omega) hx oi
  have zj (z : b j=0) : 3 ≤ rowMiss G X I x j :=
    few_hit f (row_sub ..) (B.row_cl sj) (by have := C.hr; omega) hx oj
  have w := pair_limit prod mi sz
    (p:=∑ v ∈ I, posPart (b v)) (by
      have ai : posPart (b i) ≤ 1 := by unfold posPart; split <;> omega
      have aj : posPart (b j) ≤ 1 := by unfold posPart; split <;> omega
      omega)
    (fun z => z.elim (fun e => (zi e).trans mi) zj)
  refine ⟨w.1,?_⟩
  unfold zeroHits
  rw [eq,sum_pair ne]
  have v : b i = 0 ∨ b j = 0 → rowMiss G X I x i ≤ 1 := w.2
  split_ifs <;> omega
def exterior (G : SimpleGraph V) (X I : Finset V) : Finset V :=
  X.filter fun x => 2 ≤ (Davis617.support G I x).card
def labels (G : SimpleGraph V) (X I : Finset V) (i : V) : Finset V :=
  (exterior G X I).filter fun x => i ∈ Davis617.support G I x
def allot (G : SimpleGraph V) (X I : Finset V) (F : V → V) (i : V) : Finset V :=
  (exterior G X I).filter fun x => (Davis617.support G I x).card ≤ 3 ∧ F x = i
def tier (G : SimpleGraph V) (A Y : Finset V) (t : ℕ) : Finset V :=
  Y.filter fun x => deg Gᶜ A x ≤ t
structure Picks (G : SimpleGraph V) (X I : Finset V) (F : V → V) : Prop where
  chooses : ∀ x ∈ X, F x ∈ Davis617.support G I x
  best : ∀ x ∈ X, ∀ i ∈ Davis617.support G I x, rowMiss G X I x (F x) ≤ rowMiss G X I x i
lemma pick_rows (B : Base G X I) : ∃ F : V → V, Picks G X I F := by
  have ex (x : V) : ∃ j, x ∈ X → j ∈ Davis617.support G I x ∧
      ∀ i ∈ Davis617.support G I x, rowMiss G X I x j ≤ rowMiss G X I x i := by
    by_cases hx : x ∈ X
    · obtain ⟨j,hj,u⟩ := (Davis617.support G I x).exists_min_image (rowMiss G X I x)
        (card_pos.mp (B.nbr hx))
      exact ⟨j,fun _ => ⟨hj,u⟩⟩
    exact ⟨x,fun h => absurd h hx⟩
  choose F h using ex
  exact ⟨F,fun _ hx => (h _ hx).1,fun _ hx => (h _ hx).2⟩
lemma outside_sub (G : SimpleGraph V) (X I : Finset V) : exterior G X I ⊆ X := filter_subset ..
lemma outside_disj (G : SimpleGraph V) (X I : Finset V) (i : V) :
    Disjoint (row G X I i) (exterior G X I) := by
  refine disjoint_left.mpr ?_
  intro v hv he
  have e := (mem_filter.mp he).2
  rw [(mem_filter.mp hv).2,card_singleton] at e
  omega
lemma label_bound (B : Base G X I) (hi : i ∈ I) :
    (labels G X I i).card+(row G X I i).card = deg G X i + 1 := by
  have b : labels G X I i ∪ row G X I i = block G X i := by
    ext x
    have t : x ∈ block G X i ↔ x ∈ X ∧ i ∈ Davis617.support G I x := by
      simp only [block,mem_insert,mem_filter,Davis617.support,touch]
      grind [B.sub hi]
    rw [t]
    simp only [labels,exterior,row,mem_union,mem_filter]
    constructor
    · rintro (⟨⟨a,_⟩,z⟩ | ⟨a,z⟩)
      · exact ⟨a,z⟩
      exact ⟨a,by rw [z]; simp⟩
    · rintro ⟨a,z⟩
      by_cases o : 2 ≤ (Davis617.support G I x).card
      · exact .inl ⟨⟨a,o⟩,z⟩
      have l := B.nbr a
      exact .inr ⟨a,eq_singleton_iff_unique_mem.mpr
        ⟨z,fun y hy => card_le_one.mp (show (Davis617.support G I x).card ≤ 1 by omega) y hy i z⟩⟩
  rw [← card_union_of_disjoint (Disjoint.mono_left
    (show labels G X I i ⊆ exterior G X I from filter_subset ..) (outside_disj _ _ _ _).symm),
    b,block_card]
lemma Base.row_partition (B : Base G X I) (w : V → ℕ) :
    (∑ i ∈ I, ∑ x ∈ row G X I i, w x) + (∑ x ∈ exterior G X I, w x) =
      ∑ x ∈ X, w x := by
  have eq : I.biUnion (row G X I) = X \ exterior G X I := by
    ext x
    rw [mem_biUnion,mem_sdiff]
    constructor
    · rintro ⟨i,_,h⟩
      exact ⟨(mem_filter.mp h).1,disjoint_left.mp (outside_disj ..) h⟩
    · rintro ⟨hx,ne⟩
      have c := B.nbr hx
      have u : ¬ 2 ≤ (Davis617.support G I x).card :=
        fun z => ne (mem_filter.mpr ⟨hx,z⟩)
      obtain ⟨i,t⟩ := card_eq_one.mp (show (Davis617.support G I x).card=1 by omega)
      have hi := (mem_filter.mp (show i ∈ Davis617.support G I x by rw [t]; simp)).1
      exact ⟨i,hi,mem_filter.mpr ⟨hx,t⟩⟩
  have d : (I:Set V).PairwiseDisjoint (row G X I) :=
    fun _ _ _ _ ne => row_disjoint _ _ _ ne
  rw [← sum_biUnion d,eq,sum_sdiff (outside_sub ..)]
variable {F : V → V}
lemma Picks.allot_sub (P : Picks G X I F) (i : V) : allot G X I F i ⊆ labels G X I i := by
  intro x hx
  obtain ⟨h,_,rfl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,P.chooses x (outside_sub _ _ _ h)⟩
lemma label_sub (G : SimpleGraph V) (X I : Finset V) (i : V) :
    labels G X I i ⊆ exterior G X I := filter_subset ..
lemma Picks.spending (P : Picks G X I F) (w : V → ℕ) :
    (∑ i ∈ I, ∑ x ∈ allot G X I F i, w x) ≤ ∑ x ∈ exterior G X I, w x := by
  have d : (I:Set V).PairwiseDisjoint (allot G X I F) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun x hx hy =>
      ne ((mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hy).2.2)
  rw [← sum_biUnion d]
  exact sum_le_sum_of_subset (biUnion_subset.mpr fun i _ =>
    (P.allot_sub i).trans (label_sub ..))
lemma labels_incidence (G : SimpleGraph V) (X I : Finset V) (w : V → ℕ) :
    (∑ i ∈ I, (labels G X I i).card * w i) =
      ∑ x ∈ exterior G X I, ∑ i ∈ Davis617.support G I x, w i := by
  have a (i : V) : (labels G X I i).card*w i =
      ∑ x ∈ exterior G X I, if i ∈ Davis617.support G I x then w i else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    rfl
  simp_rw [a]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show Davis617.support G I x ⊆ I from filter_subset ..)]
lemma allot_incidence (G : SimpleGraph V) (X I : Finset V) (F : V → V) (T : V → ℕ) :
    (∑ i ∈ I, (tier G (row G X I i) (allot G X I F i) (T i)).card) =
      ∑ x ∈ exterior G X I, ∑ i ∈ I, if x ∈ allot G X I F i ∧ rowMiss G X I x i ≤ T i
        then 1 else 0 := by
  rw [sum_comm (s:=exterior G X I)]
  apply sum_congr rfl
  intro i _
  rw [sum_boole,Nat.cast_id]
  congr 1
  ext x
  simp only [tier,allot,rowMiss,mem_filter]
  tauto
lemma Picks.triple_bound (P : Picks G X I F) (C : Palette G r) (k : CliqueCap G X (r-1))
    (B : Base G X I) (hx : x ∈ X) (n : (Davis617.support G I x).card=3) :
    rowMiss G X I x (F x) ≤ threeLimit r (∑ i ∈ I, deficit G X I r i) := by
  unfold threeLimit
  rw [Nat.le_sqrt',Nat.le_div_iff_mul_le (by decide : 0<3),mul_comm]
  exact B.triple C k hx n (P.best x hx)
lemma two_vs_three (hr : 4 ≤ r) (b q p : ℕ) :
    twoLimit b q p ≤ threeLimit r q := by
  unfold twoLimit threeLimit
  rw [Nat.le_sqrt',Nat.le_div_iff_mul_le (by decide : 0<3)]
  split
  · nlinarith [show 3 ≤ r-1 by omega]
  let x := Nat.sqrt (1+b*(q-b-(p-2)))
  have a : 4*(x*x) ≤ 4+q^2 := by
    have z : x*x ≤ 1+b*(q-b-(p-2)) := Nat.sqrt_le _
    nlinarith only [z,Nat.mul_le_mul_left b (show q-b-(p-2)+b ≤ q by omega),
      sq_nonneg ((q:ℤ)-2*b)]
  change (1+x)^2*3 ≤ _
  nlinarith only [a,show 3 ≤ r-1 by omega,sq_nonneg ((x:ℤ)-3)]
structure Selection (G : SimpleGraph V) (X I : Finset V) (F : V → V) (r : ℕ) : Prop where
  base : Base G X I
  pick : Picks G X I F
  pal : Palette G r
  cl : CliqueCap G X (r-1)
  few : Few G X r 3
  hr : 4 ≤ r
def totalDef (G : SimpleGraph V) (X I : Finset V) (r : ℕ) :=
  ∑ i ∈ I, deficit G X I r i
def posDef (G : SimpleGraph V) (X I : Finset V) (r : ℕ) :=
  ∑ i ∈ I, posPart (deficit G X I r i)
def threshold (G : SimpleGraph V) (X I : Finset V) (r : ℕ) (i : V) :=
  twoLimit (deficit G X I r i) (totalDef G X I r) (posDef G X I r)
def countAt (G : SimpleGraph V) (X I : Finset V) (F : V → V) (T : V → ℕ) :=
  ∑ i ∈ I, (tier G (row G X I i) (allot G X I F i) (T i)).card
def atPoint (G : SimpleGraph V) (X I : Finset V) (F : V → V) (T : V → ℕ) (x : V) :=
  ∑ i ∈ I, if x ∈ allot G X I F i ∧ rowMiss G X I x i ≤ T i then 1 else 0
lemma Picks.hits (P : Picks G X I F) (hx : x ∈ exterior G X I)
    (n : (Davis617.support G I x).card ≤ 3) (T : V → ℕ)
    (le : rowMiss G X I x (F x) ≤ T (F x)) : 1 ≤ atPoint G X I F T x := by
  have mem := P.chooses x (outside_sub _ _ _ hx)
  have a : x ∈ allot G X I F (F x) := mem_filter.mpr ⟨hx,n,rfl⟩
  have h := single_le_sum (s:=I)
    (f:=fun i => if x ∈ allot G X I F i ∧ rowMiss G X I x i ≤ T i then 1 else (0:ℕ))
    (fun _ _ => Nat.zero_le _) (mem_filter.mp mem).1
  simpa only [atPoint,a,le,and_self,↓reduceIte] using h
lemma Selection.both (S : Selection G X I F r) (hx : x ∈ X)
    (n : (Davis617.support G I x).card=2) :
    rowMiss G X I x (F x) ≤ threshold G X I r (F x) ∧
    zeroHits (deficit G X I r) (Davis617.support G I x) ≤
      if rowMiss G X I x (F x) ≤ 1 then 1 else 0 :=
  double_limit S.pal S.cl S.few S.base hx n (S.pick.chooses x hx) (S.pick.best _ hx) _ rfl
lemma Selection.threshold_max (S : Selection G X I F r) (hi : x ∈ allot G X I F i) :
    rowMiss G X I x i ≤ threeLimit r (totalDef G X I r) := by
  obtain ⟨hx,n,rfl⟩ := mem_filter.mp hi
  have v := (mem_filter.mp hx).2
  have a := outside_sub _ _ _ hx
  rcases (show (Davis617.support G I x).card = 2 ∨
    (Davis617.support G I x).card=3 by omega) with l|l
  · exact (S.both a l).1.trans (two_vs_three S.hr _ _ _)
  exact S.pick.triple_bound S.pal S.cl S.base a l
lemma Selection.point (S : Selection G X I F r) (hx : x ∈ exterior G X I) :
    let j := (Davis617.support G I x).card
    let k := zeroHits (deficit G X I r) (Davis617.support G I x)
    2 ≤ j ∧ k+3 ≤ 2*j ∧
      k+6 ≤ atPoint G X I F (fun _ => 1) x + 3*j ∧
      4 ≤ atPoint G X I F (threshold G X I r) x +
        (if (Davis617.support G I x).card ≤ 3 then 1 else 0) + j := by
  dsimp only
  have v := (mem_filter.mp hx).2
  have a := outside_sub _ _ _ hx
  by_cases two : (Davis617.support G I x).card = 2
  · obtain ⟨l,h⟩ := S.both a two
    have p := S.pick.hits hx (by omega) _ l
    split at h
    · rename_i e
      have q := S.pick.hits hx (by omega) (fun _ => 1) e
      split <;> omega
    split <;> omega
  have e : zeroHits (deficit G X I r) (Davis617.support G I x) ≤
      (Davis617.support G I x).card := by
    rw [zeroHits,sum_boole,Nat.cast_id]
    exact card_filter_le ..
  split <;> omega
def numSlots (G : SimpleGraph V) (X I : Finset V) (F : V → V) :=
  ∑ i ∈ I, (allot G X I F i).card
def numInc (G : SimpleGraph V) (X I : Finset V) :=
  ∑ i ∈ I, (labels G X I i).card
def zeroInc (G : SimpleGraph V) (X I : Finset V) (r : ℕ) :=
  ∑ i ∈ I, if deficit G X I r i = 0 then (labels G X I i).card else 0
lemma allot_total (P : Picks G X I F) :
    numSlots G X I F = ∑ x ∈ exterior G X I,
      if (Davis617.support G I x).card ≤ 3 then 1 else 0 := by
  have a (i : V) : (allot G X I F i).card =
      ∑ x ∈ exterior G X I, if (Davis617.support G I x).card ≤ 3 ∧ F x = i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]; rfl
  unfold numSlots
  simp_rw [a]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have h := (mem_filter.mp (P.chooses x (outside_sub _ _ _ hx))).1
  by_cases sm : (Davis617.support G I x).card ≤ 3 <;> simp [sm,h]
lemma Selection.bounds (S : Selection G X I F r) :
    let M := (exterior G X I).card
    let K := zeroInc G X I r
    let T := numInc G X I
    let W := numSlots G X I F
    let H := countAt G X I F (fun _ => 1)
    let D := countAt G X I F (threshold G X I r)
    2*M ≤ T ∧ K+3*M ≤ 2*T ∧ K+6*M ≤ H+3*T ∧ 4*M ≤ D+W+T ∧ W ≤ M := by
  have inc : numInc G X I = ∑ x ∈ exterior G X I, (Davis617.support G I x).card := by
    simpa [numInc] using labels_incidence G X I (fun _ => 1)
  have zero : zeroInc G X I r = ∑ x ∈ exterior G X I,
      zeroHits (deficit G X I r) (Davis617.support G I x) := by
    simpa only [zeroInc,zeroHits,mul_ite,mul_one,mul_zero] using
      labels_incidence G X I (fun v => if deficit G X I r v = 0 then 1 else 0)
  have z := sum_le_sum (s:=exterior G X I) (fun _ hx => (S.point hx).1)
  have a := sum_le_sum (s:=exterior G X I) (fun _ hx => (S.point hx).2.1)
  have b := sum_le_sum (s:=exterior G X I) (fun _ hx => (S.point hx).2.2.1)
  have c := sum_le_sum (s:=exterior G X I) (fun _ hx => (S.point hx).2.2.2)
  have d := S.pick.spending (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at d
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,
    ← inc,← zero,← allot_total S.pick] at z a b c
  have h (T : V → ℕ) : (∑ x ∈ exterior G X I, atPoint G X I F T x) =
      countAt G X I F T := (allot_incidence ..).symm
  rw [h] at b c
  dsimp only
  change numSlots G X I F ≤ _ at d
  omega
structure Strip (G : SimpleGraph V) (X A Y : Finset V)
    (r d t w b e : ℕ) : Prop where
  pal : Palette G r
  cl : CliqueCap G X (r-1)
  few : Few G X r 3
  sa : A ⊆ X
  sy : Y ⊆ X
  dis : Disjoint A Y
  complete : G.IsClique (A:Set V)
  deficit_eq : A.card+b = r-1
  low : ∀ x ∈ X, d ≤ deg G X x
  floor : ∀ x ∈ A, e ≤ sur G X d x
  pair : PairBound G X t
  overlap : w + t + 2*(d+1) ≤ X.card+(r-1)
  small : 2*(A.card+Y.card)+2 < 3*r
variable {e k m : ℕ}
def billWeight (G : SimpleGraph V) (X A : Finset V) (d e : ℕ) (v : V) :=
  sur G X d v - if v ∈ A then e else 0
def billCost (G : SimpleGraph V) (X A Y : Finset V) (d e : ℕ) :=
  ∑ x ∈ A ∪ Y, billWeight G X A d e x
lemma Strip.weight (S : Strip G X A Y r d t w b e) (hx : x ∈ A) :
    billWeight G X A d e x + e + d = deg G X x := by
  rw [billWeight,if_pos hx,Nat.sub_add_cancel (S.floor x hx)]
  exact Nat.sub_add_cancel (S.low x (S.sa hx))
lemma Strip.visit (S : Strip G X A Y r d t w b e) (hx : x ∈ Y) :
    billWeight G X A d e x + d = deg G X x := by
  rw [billWeight,if_neg (disjoint_right.mp S.dis hx),Nat.sub_zero]
  exact Nat.sub_add_cancel (S.low x (S.sy hx))
lemma Strip.cost (S : Strip G X A Y r d t w b e) :
    billCost G X A Y d e + A.card*e =
    (∑ x ∈ A, sur G X d x)+(∑ x ∈ Y, sur G X d x) := by
  have a := sum_congr (s₁:=A) rfl (fun x hx =>
    show billWeight G X A d e x + e = sur G X d x by
      rw [billWeight,if_pos hx,Nat.sub_add_cancel (S.floor _ hx)])
  have u := sum_congr (s₁:=Y) rfl (fun x hx =>
    show billWeight G X A d e x = sur G X d x by
      rw [billWeight,if_neg (disjoint_right.mp S.dis hx),Nat.sub_zero])
  rw [billCost,sum_union S.dis,u]
  rw [sum_add_distrib,sum_const,smul_eq_mul] at a
  rw [← a,add_right_comm]
lemma Strip.missed (S : Strip G X A Y r d t w b e) (hx : x ∈ Y) (hy : y ∈ A)
    (no : ¬ G.Adj x y) :
    w-b ≤ deg Gᶜ A x + e + billWeight G X A d e x + billWeight G X A d e y := by
  have out := disjoint_right.mp S.dis hx
  have h := sparse_contacts S.pair S.sa S.complete (S.sy hx) hy out no
  have m := deg_compl G out
  have z := S.weight hy
  have q := S.visit hx
  have n := S.deficit_eq
  have j := S.overlap
  omega
lemma Strip.both (S : Strip G X A Y r d t w b e) (hx : x ∈ Y) (hy : y ∈ Y) (no : Gᶜ.Adj x y) :
    w-b ≤ deg Gᶜ A x + deg Gᶜ A y + billWeight G X A d e x + billWeight G X A d e y := by
  have u := deg_compl G (disjoint_right.mp S.dis hx)
  have v := deg_compl G (disjoint_right.mp S.dis hy)
  have h := common_overlap S.pair (S.sy hx) (S.sy hy) no.ne (compl_adj .. |>.mp no).2
    (A := nbrs G A x ∩ nbrs G A y)
    (inter_subset_left.trans ((nbrs_sub ..).trans S.sa))
    (fun _ ha => nbrs_adj (mem_inter.mp ha).1)
    (fun _ ha => nbrs_adj (mem_inter.mp ha).2)
  have l : (nbrs G A x ∪ nbrs G A y).card ≤ A.card :=
    card_le_card (union_subset (nbrs_sub ..) (nbrs_sub ..))
  have m := card_union_add_card_inter (nbrs G A x) (nbrs G A y)
  change _ + _ = deg G A x + deg G A y at m
  have z := S.visit hx
  have q := S.visit hy
  have n := S.deficit_eq
  have j := S.overlap
  omega
def crowdPrice (K e b t m : ℕ) := (m-b)*(K-t-max t e)
lemma Strip.crowd (S : Strip G X A Y r d t w b e) (su : U ⊆ Y)
    (lim : ∀ x ∈ U, deg Gᶜ A x ≤ v) :
    crowdPrice (w-b) e b v U.card ≤ billCost G X A Y d e := by
  let W := billWeight G X A d e
  let L := w-b-v-max v e
  have cover (x : V) (hx : x ∈ A ∪ U) (y : V) (hy : y ∈ A ∪ U) (no : Gᶜ.Adj x y) :
      L ≤ W x + W y := by
    unfold L W
    rcases mem_union.mp hx with ax|ux <;> rcases mem_union.mp hy with ay|uy
    · exact ((compl_adj .. |>.mp no).2 (S.complete ax ay no.ne)).elim
    · have := S.missed (su uy) ax (compl_adj .. |>.mp no.symm).2
      have := lim _ uy
      omega
    · have := S.missed (su ux) ay (compl_adj .. |>.mp no).2
      have := lim _ ux
      omega
    · have := S.both (su ux) (su uy) no
      have := lim _ ux
      have := lim _ uy
      omega
  have dis := Disjoint.mono_right su S.dis
  have sub := union_subset S.sa (su.trans S.sy)
  have a := palette_cover S.pal (S.cl.mono sub) W L cover (by
    rw [card_union_of_disjoint dis]; have := card_le_card su; have := S.small; omega)
  have z := sum_le_sum_of_subset (f:=W) (union_subset_union (Subset.refl A) su)
  rw [card_union_of_disjoint dis,add_mul,← S.deficit_eq,add_mul] at a
  change (U.card-b)*L ≤ ∑ x ∈ A ∪ Y, W x
  rw [Nat.sub_mul]
  omega
def bandPrice (K e a t n : ℕ) :=
  min (n*(K-e-t)) (min (a*(K-e-a)) (t*(K-e-t)))
lemma band_price_le {K f u v : ℕ} (lo : a ≤ f) (hi : f ≤ t)
    (h : K ≤ f+e+u+v) : bandPrice K e a t m ≤ m*u+f*v := by
  unfold bandPrice
  by_cases sm : K ≤ e+t
  · rw [show K-e-t=0 by omega,mul_zero,min_eq_left (Nat.zero_le _)]
    omega
  have mf : K-e-t+t = K-e := by omega
  have af : K-e-a+a = K-e := by omega
  have ff : K-e-f+f = K-e := by omega
  have z : K-e-f ≤ u+v := by omega
  rcases le_total m f with s|s
  · have l := Nat.mul_le_mul_left m (show K-e-t ≤ u+v by omega)
    exact le_trans (min_le_left ..) (by linarith only [l,Nat.mul_le_mul_right v s])
  have z' : f*(K-e-f) ≤ m*u+f*v := by
    linarith only [Nat.mul_le_mul_left f z,Nat.mul_le_mul_right u s]
  apply le_trans _ z'
  apply le_trans (min_le_right ..)
  rcases le_total (a+f) (K-e) with q|q
  · apply le_trans (min_le_left ..)
    linarith only [congrArg (fun z => a*z) af,congrArg (fun z => f*z) ff,
      Nat.mul_le_mul (show a ≤ f from lo) (show a+f ≤ K-e from q),
      Nat.mul_le_mul_left (f-a) q,congrArg (fun v => v*(a+f)) (Nat.sub_add_cancel lo),
      congrArg (fun v => v*(K-e)) (Nat.sub_add_cancel lo)]
  · apply le_trans (min_le_right ..)
    have l := Nat.mul_le_mul_left (t-f) (show K-e ≤ t+f by omega)
    linarith only [congrArg (fun z => t*z) mf,congrArg (fun z => f*z) ff,l,
      congrArg (fun v => v*(t+f)) (Nat.sub_add_cancel hi),
      congrArg (fun v => v*(K-e)) (Nat.sub_add_cancel hi)]
lemma Strip.band (S : Strip G X A Y r d t w b e) (su : U ⊆ Y)
    (pos : 1 ≤ a) (lim : ∀ x ∈ U, a ≤ deg Gᶜ A x ∧ deg Gᶜ A x ≤ v) :
    bandPrice (w-b) e a v U.card ≤ billCost G X A Y d e := by
  by_cases h : U.card = 0
  · simp [bandPrice,h]
  let W := billWeight G X A d e
  obtain ⟨x,hx,xmin⟩ := U.exists_min_image W (card_pos.mp (Nat.pos_of_ne_zero h))
  obtain ⟨l,u⟩ := lim x hx
  let J := nbrs Gᶜ A x
  have n : J.card = deg Gᶜ A x := rfl
  have sj : J ⊆ A := nbrs_sub ..
  obtain ⟨y,hy,ymin⟩ := J.exists_min_image W (card_pos.mp (by omega))
  have p := S.missed (su hx) (sj hy) ((compl_adj ..).mp (nbrs_adj hy)).2
  have z := band_price_le (m:=U.card) l u p
  have a1 := sum_le_sum xmin
  have a2 := sum_le_sum ymin
  rw [sum_const,smul_eq_mul] at a1
  rw [sum_const,smul_eq_mul,n] at a2
  have i := sum_le_sum_of_subset (f:=W) (union_subset_union sj su)
  rw [sum_union (S.dis.mono sj su)] at i
  exact z.trans ((add_le_add a1 a2).trans ((add_comm _ _).le.trans i))
abbrev fitsPrefix (r b m f : ℕ) : Prop :=
  2*(r-1)*m + m ≤ 2*(r-1)*(b+1)+m^2+2*f ∧
    (m=b+1 → 6+m ≤ m^2+2*f)
lemma Strip.bill (S : Strip G X A Y r d t w b e) (su : U ⊆ Y) (le : cnt Gᶜ U A ≤ m) :
    fitsPrefix r b U.card m := by
  have dis := Disjoint.mono_right su S.dis
  have p := small_bill S.pal S.complete dis S.deficit_eq
  constructor
  · omega
  intro eq
  have h := S.few (A ∪ U) (union_subset S.sa (su.trans S.sy)) (by
    rw [card_union_of_disjoint dis]
    have := S.deficit_eq
    have := S.pal.hr
    omega)
  have z : mass Gᶜ A = 0 := indep_mass (by simpa using S.complete)
  rw [mass_union Gᶜ dis,z] at h
  have := mass_upper Gᶜ U
  omega
structure Entry where
  e : ℕ
  b : ℕ
  z : ℕ
  h : ℕ
  m : ℕ
  k : ℕ
abbrev Entry.legal (R : Entry) (r T U : ℕ) : Prop :=
  R.z ≤ R.h ∧ R.h ≤ R.m ∧ R.m ≤ R.k ∧
  (R.b=0 → R.m=0) ∧ (T=1 → R.m=R.h) ∧
  fitsPrefix r R.b R.z 0 ∧ fitsPrefix r R.b R.h (R.h-R.z) ∧
  fitsPrefix r R.b R.m (R.h-R.z+(R.m-R.h)*T) ∧
  fitsPrefix r R.b R.k (R.h-R.z+(R.m-R.h)*T+(R.k-R.m)*U)
def Entry.floor (R : Entry) (w T U : ℕ) : ℕ :=
  let K := w-R.b
  let C := crowdPrice K R.e R.b
  let P := bandPrice K R.e
  max (max (C 0 R.z) (max (C 1 R.h) (C T R.m)))
    (max (P 1 1 (R.h-R.z)) (max (P 2 T (R.m-R.h)) (P (T+1) U (R.k-R.m))))
lemma tier_le (G : SimpleGraph V) (A Y : Finset V) (le : t ≤ u) :
    tier G A Y t ⊆ tier G A Y u :=
  fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,le_trans (mem_filter.mp h).2 le⟩
lemma tier_cnt (G : SimpleGraph V) (A Y : Finset V) (sub : U ⊆ Y)
    (ub : ∀ x ∈ Y, deg Gᶜ A x ≤ t) :
    cnt Gᶜ Y A ≤ cnt Gᶜ U A + (Y.card-U.card)*t := by
  have p := cnt_sdiff (G:=Gᶜ) sub A
  have c := cnt_ub Gᶜ (Y \ U) A t (fun _ hx => ub _ (mem_sdiff.mp hx).1)
  rw [card_sdiff_of_subset sub] at c
  omega
def entryOf (G : SimpleGraph V) (A Y : Finset V) (e b T : ℕ) : Entry :=
  ⟨e,b,(tier G A Y 0).card,(tier G A Y 1).card,(tier G A Y T).card,Y.card⟩
lemma Strip.legal (S : Strip G X A Y r d t w b e) (T U : ℕ) (lo : 1 ≤ T)
    (zero : b=0 → T ≤ 2) (all : ∀ x ∈ Y, deg Gᶜ A x ≤ U) :
    (entryOf G A Y e b T).legal r T U := by
  let Z := tier G A Y 0
  let H := tier G A Y 1
  let M := tier G A Y T
  have zh : Z ⊆ H := tier_le _ _ _ (by decide)
  have hm : H ⊆ M := tier_le _ _ _ lo
  have my : M ⊆ Y := filter_subset ..
  have none (hb : b=0) : M.card=0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro x hx
    have p := few_hit S.few S.sa S.complete (by
      have := S.deficit_eq; have := S.pal.hr; omega)
      (S.sy (my hx)) (disjoint_right.mp S.dis (my hx))
    have l : deg Gᶜ A x ≤ T := (mem_filter.mp hx).2
    have := zero hb
    omega
  have z : cnt Gᶜ Z A ≤ 0 := by
    simpa using cnt_ub Gᶜ Z A 0 (fun _ hx => (mem_filter.mp hx).2)
  have h : cnt Gᶜ H A ≤ H.card-Z.card := by
    have a := tier_cnt G A H zh (t:=1) (fun _ hx => (mem_filter.mp hx).2)
    omega
  have m : cnt Gᶜ M A ≤ H.card-Z.card+(M.card-H.card)*T :=
    (tier_cnt G A M hm (t:=T) (fun _ hx => (mem_filter.mp hx).2)).trans
      (Nat.add_le_add_right h _)
  have y := (tier_cnt G A Y my all).trans (Nat.add_le_add_right m _)
  exact ⟨card_le_card zh,card_le_card hm,card_le_card my,none,by rintro rfl; rfl,
    S.bill (zh.trans (hm.trans my)) z,S.bill (hm.trans my) h,S.bill my m,S.bill Subset.rfl y⟩
lemma Strip.tier_bound (S : Strip G X A Y r d t w b e) (l v : ℕ)
    (su : U ⊆ Y) (sub : tier G A Y l ⊆ U) (all : ∀ x ∈ U, deg Gᶜ A x ≤ v) :
    bandPrice (w-b) e (l+1) v (U.card-(tier G A Y l).card) ≤ billCost G X A Y d e := by
  rw [← card_sdiff_of_subset sub]
  apply S.band (sdiff_subset.trans su) (by omega)
  intro x hx
  obtain ⟨a,n⟩ := mem_sdiff.mp hx
  exact ⟨Nat.lt_of_not_ge (fun f => n (mem_filter.mpr ⟨su a,f⟩)),all x a⟩
lemma Strip.lower (S : Strip G X A Y r d t w b e) (T U : ℕ) (lo : 1 ≤ T)
    (all : ∀ x ∈ Y, deg Gᶜ A x ≤ U) :
    (entryOf G A Y e b T).floor w T U ≤ billCost G X A Y d e := by
  have pr (v : ℕ) : ∀ x ∈ tier G A Y v, deg Gᶜ A x ≤ v :=
    fun _ hx => (mem_filter.mp hx).2
  have c (v : ℕ) := S.crowd (filter_subset ..) (pr v)
  exact max_le (max_le (c 0) (max_le (c 1) (c T))) (max_le
    (S.tier_bound 0 1 (filter_subset ..) (tier_le _ _ _ (by decide)) (pr 1))
    (max_le (S.tier_bound 1 T (filter_subset ..) (tier_le _ _ _ lo) (pr T))
      (S.tier_bound T U Subset.rfl (filter_subset ..) all)))
structure Window where
  r : ℕ
  s : ℕ
  c : ℕ
  u : ℕ
  w : ℕ
  h : ℕ
  S : ℕ
  low : ℕ
def incident (D : Window) (b e : ℕ) := D.c+b+e
def prepaid (D : Window) (b e : ℕ) := (D.r-1-b)*e
def zeron (e : ℕ) : ℕ := if e = 0 then 1 else 0
def zerosAt (D : Window) (b e : ℕ) : ℕ := if b = 0 then incident D b e else 0
def Entry.need (R : Entry) (D : Window) (B p : ℕ) :=
  R.floor D.w (twoLimit R.b B p) (threeLimit D.r B)
structure Feasible (D : Window) (I : Finset V) (R : V → Entry) (B p : ℕ) : Prop where
  size : I.card = D.s
  total : (∑ i ∈ I, (R i).b) = B
  pos : (∑ i ∈ I, posPart (R i).b) = p
  minCount : (∑ i ∈ I, zeron (R i).e) ≤ D.low
  valid : ∀ i ∈ I, (R i).legal D.r (twoLimit (R i).b B p) (threeLimit D.r B)
  rangeE : ∀ i ∈ I, (R i).e ≤ D.u
  rangeB : ∀ i ∈ I, (R i).b ≤ D.r-1
  slots : ∀ i ∈ I, (R i).k ≤ incident D (R i).b (R i).e
  rangeN : ∀ i ∈ I, incident D (R i).b (R i).e ≤ D.h+B
  cost : (∑ i ∈ I, (prepaid D (R i).b (R i).e + (R i).need D B p)) ≤ D.S
  counts :
    let M := D.h+B
    let T := ∑ i ∈ I, incident D (R i).b (R i).e
    let K := ∑ i ∈ I, zerosAt D (R i).b (R i).e
    let L := ∑ i ∈ I, (R i).k
    2*M ≤ T ∧ K+3*M ≤ 2*T ∧ K+6*M ≤ (∑ i ∈ I, (R i).h)+3*T ∧
      4*M ≤ (∑ i ∈ I, (R i).m)+L+T ∧ L ≤ M
def tabulate (G : SimpleGraph V) (X I : Finset V) (F : V → V) (r d : ℕ) (i : V) :=
  entryOf G (row G X I i) (allot G X I F i)
    (sur G X d i) (deficit G X I r i) (threshold G X I r i)
variable {D : Window}
structure Realizes (D : Window) (G : SimpleGraph V) (X I : Finset V)
    (F : V → V) (d t : ℕ) : Prop where
  sel : Selection G X I F D.r
  ec : Economy G X I d D.u
  pair : PairBound G X t
  offset : d+2 = D.r+D.c
  joint : D.w+t+2*(d+1) ≤ X.card+(D.r-1)
  small : 2*(d+D.u+1)+2 < 3*D.r
  cap : I.card = D.s
  minCount : (∑ i ∈ I, zeron (sur G X d i)) ≤ D.low
  size : X.card = D.s*(D.r-1)+D.h
  cost : mass G X ≤ d*X.card+D.S
lemma Realizes.ext_size (H : Realizes D G X I F d t) :
    (exterior G X I).card = D.h + totalDef G X I D.r := by
  have a := H.sel.base.row_partition (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at a
  have e := sum_congr (s₁:=I) rfl (fun _ hi => deficit_eq H.sel.cl H.sel.base hi)
  rw [sum_add_distrib,sum_const,smul_eq_mul,H.cap] at e
  unfold totalDef
  have := H.size
  omega
lemma Realizes.label_size (H : Realizes D G X I F d t) (hi : i ∈ I) :
    (labels G X I i).card =
      incident D (deficit G X I D.r i) (sur G X d i) := by
  have n := label_bound H.sel.base hi
  have b := deficit_eq H.sel.cl H.sel.base hi
  have l := H.ec.low _ (H.sel.base.sub hi)
  have := H.offset
  have := H.sel.hr
  unfold incident sur
  omega
lemma Realizes.strip (H : Realizes D G X I F d t) (hi : i ∈ I) :
    Strip G X (row G X I i) (allot G X I F i) D.r d t D.w
      (deficit G X I D.r i) (sur G X d i) := by
  have sub := H.sel.pick.allot_sub i
  have sm := sub.trans (label_sub ..)
  refine ⟨H.sel.pal,H.sel.cl,H.sel.few,row_sub ..,sm.trans (outside_sub ..),
    Disjoint.mono_right sm (outside_disj ..),H.sel.base.row_cl hi,
    deficit_eq H.sel.cl H.sel.base hi,H.ec.low,H.ec.best _ hi,H.pair,H.joint,?_⟩
  have := label_bound H.sel.base hi
  have := card_le_card sub
  have := H.small
  have z := H.ec.cheap _ hi
  unfold sur at z
  omega
lemma zero_threshold (B p : ℕ) : twoLimit 0 B p ≤ 2 := by
  unfold twoLimit
  split
  · decide
  simp
lemma Realizes.cost_bound (H : Realizes D G X I F d t) :
    let R := tabulate G X I F D.r d
    let B := totalDef G X I D.r
    let p := posDef G X I D.r
    (∑ i ∈ I, (prepaid D (R i).b (R i).e + (R i).need D B p)) ≤ D.S := by
  intro R B p
  let s := sur G X d
  have each (i : V) (hi : i ∈ I) :
      prepaid D (R i).b (R i).e + (R i).need D B p ≤
        (∑ x ∈ row G X I i, s x) + ∑ x ∈ allot G X I F i, s x := by
    have h := H.strip hi
    have low := h.lower (threshold G X I D.r i) (threeLimit D.r B)
      (two_limit_one ..) (fun _ hx => H.sel.threshold_max hx)
    have c : prepaid D (R i).b (R i).e = (row G X I i).card*s i := by
      change (D.r-1-deficit G X I D.r i)*s i = _
      rw [← h.deficit_eq,Nat.add_sub_cancel]
    rw [c]
    exact (Nat.add_le_add_left low _).trans ((add_comm ..).le.trans h.cost.le)
  have a := sum_le_sum each
  rw [sum_add_distrib (f := fun i => ∑ x ∈ row G X I i, s x)] at a
  have l := H.sel.base.row_partition s
  have u := H.sel.pick.spending s
  have h : (∑ x ∈ X, s x) + d * X.card = mass G X := sur_sum H.ec.low
  have := H.cost
  omega
lemma Realizes.feasible (H : Realizes D G X I F d t) :
    Feasible D I (tabulate G X I F D.r d) (totalDef G X I D.r) (posDef G X I D.r) := by
  refine ⟨H.cap,rfl,rfl,H.minCount,?_,H.ec.cheap,?_,?_,?_,H.cost_bound,?_⟩
  · intro i hi
    have a := H.strip hi
    exact a.legal (threshold G X I D.r i) (threeLimit D.r (totalDef G X I D.r))
      (two_limit_one ..) (fun zero => by rw [threshold,zero]; exact zero_threshold ..)
      (fun _ hx => H.sel.threshold_max hx)
  · intro i hi
    exact Nat.sub_le _ _
  · intro i hi
    exact (card_le_card (H.sel.pick.allot_sub i)).trans (H.label_size hi).le
  · intro i hi
    exact (H.label_size hi).symm.le.trans ((card_le_card (label_sub ..)).trans H.ext_size.le)
  · have l : numInc G X I = ∑ i ∈ I, incident D (deficit G X I D.r i) (sur G X d i) :=
      sum_congr rfl fun _ hi => H.label_size hi
    have z : zeroInc G X I D.r = ∑ i ∈ I, zerosAt D (deficit G X I D.r i) (sur G X d i) :=
      sum_congr rfl fun _ hi => by rw [zerosAt,H.label_size hi]
    have a := H.sel.bounds
    dsimp only at a
    rw [H.ext_size,l,z] at a
    exact a
lemma minCount_simple (I : Finset V) (f : V → ℕ) :
    (∑ x ∈ I, zeron (f x)) ≤ I.card := by
  rw [show (∑ x ∈ I, zeron (f x)) = (I.filter (fun x => f x = 0)).card by
    simp only [zeron,sum_boole,Nat.cast_id]]
  exact card_filter_le ..
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {I : Finset V}
namespace Certificate
variable {D : Window} {R : V → Entry} {p n u w k m b e T U : ℕ}
structure Rate where
  gain : ℕ
  small : ℕ
  slots : ℕ
  cost : ℕ
def profit (D : Window) (L : Rate) (v : Entry) (T U : ℕ) : ℕ :=
  L.gain*(v.m+v.k)+L.small*v.h - (L.slots*v.k+L.cost*v.floor D.w T U)
def every (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun j ok => f j && ok) n
lemma every_spec {f : ℕ → Bool} (h : every n f = true) (le : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && every n f) = true at h
    obtain ⟨e,v⟩ := Bool.and_eq_true_iff.mp h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ le) with u|u
    · exact ih v u
    rwa [u]
def plain (D : Window) (L : Rate) (b e : ℕ) :=
  (2*L.gain+L.small)*(incident D b e)
lemma plain_ok {L : Rate} (v : Entry) (legal : v.legal D.r T U)
    (limit : v.k ≤ incident D v.b v.e) :
    profit D L v T U ≤ plain D L v.b v.e := by
  have h := legal.2.1.trans legal.2.2.1
  unfold profit plain
  apply Nat.sub_le_of_le_add
  linarith only [Nat.mul_le_mul_left L.gain (legal.2.2.1.trans limit),
    Nat.mul_le_mul_left L.gain limit, Nat.mul_le_mul_left L.small (h.trans limit),
    Nat.zero_le (L.slots*v.k+L.cost*v.floor D.w T U)]
structure Grid where
  bmax : ℕ
  tmax : ℕ
  ustart : ℕ
  ulen : ℕ
structure Chart where
  L : Rate
  data : ℕ
def index (D : Window) (g : Grid) (b e T U : ℕ) :=
  (((U-g.ustart)*g.tmax+(T-1))*(g.bmax+1)+b)*(D.u+1)+e
def rawValue (D : Window) (g : Grid) (c : Chart) (b e T U : ℕ) :=
  (c.data >>> (10*index D g b e T U)) % 1024
def value (D : Window) (g : Grid) (c : Chart) (b e T U : ℕ) :=
  if b ≤ g.bmax ∧ e ≤ D.u ∧ 1 ≤ T ∧ T ≤ g.tmax ∧ g.ustart ≤ U ∧ U < g.ustart+g.ulen then
    let n := rawValue D g c b e T U
    if n = 0 then plain D c.L b e else n-1
  else plain D c.L b e
variable {g : Grid} {c : Chart}
abbrev Rows := List (ℕ × ℕ)
def gather (l : Rows) (f : ℕ → ℕ → ℕ) : ℕ :=
  (l.map fun x => f x.1 x.2).sum
def Represents (l : Rows) (I : Finset V) (R : V → Entry) : Prop :=
  ∀ f : ℕ → ℕ → ℕ, gather l f = ∑ i ∈ I, f (R i).b (R i).e
def bsum (l : Rows) := gather l (fun b _ => b)
def psum (l : Rows) := gather l (fun b _ => posPart b)
def aboveLimit (D : Window) (M b e : ℕ) := if incident D b e ≤ M then 0 else 1
def wins (D : Window) (g : Grid) (l : Rows) (c : Chart) : Bool :=
  let B := bsum l
  let p := psum l
  let M := D.h+B
  let T := gather l (incident D)
  let K := gather l (zerosAt D)
  let rest := D.S-gather l (prepaid D)
  let val := gather l (fun b e => value D g c b e (twoLimit b B p) (threeLimit D.r B))
  decide (val + c.L.slots*M + c.L.cost*rest <
    c.L.gain*(4*M-T)+c.L.small*(K+6*M-3*T))
def checkProfile (D : Window) (g : Grid) (charts : List Chart) (l : Rows) : Bool :=
  let M := D.h+bsum l
  let T := gather l (incident D)
  let K := gather l (zerosAt D)
  if 2*M ≤ T ∧ K+3*M ≤ 2*T ∧ gather l (prepaid D) ≤ D.S ∧
      gather l (fun _ e => zeron e) ≤ D.low ∧ gather l (aboveLimit D M) = 0 then
    charts.any (wins D g l)
  else true
variable {B : ℕ} {l : Rows} {charts : List Chart}
lemma Feasible_sums (H : Feasible D I R B p) (rep : Represents l I R) :
    let M := D.h+bsum l
    let T := gather l (incident D)
    let K := gather l (zerosAt D)
    2*M ≤ T ∧ K+3*M ≤ 2*T ∧ gather l (prepaid D) ≤ D.S ∧
      gather l (fun _ e => zeron e) ≤ D.low ∧ gather l (aboveLimit D M) = 0 := by
  have q := H.counts
  dsimp only at q ⊢
  unfold bsum
  rw [rep,H.total,rep,rep,rep,rep,rep]
  have a := H.cost
  rw [sum_add_distrib] at a
  exact ⟨q.1,q.2.1,by omega,H.minCount,sum_eq_zero (fun i hi => if_pos (H.rangeN i hi))⟩
def eBudget (D : Window) : ℕ :=
  (D.S + D.u*(D.s*D.c) - D.u*(2*D.h))/(D.r-1-D.u)
def bBudget (D : Window) : ℕ := D.s*D.c + eBudget D - 2*D.h
lemma bounds (H : Feasible D I R B p) (valid : D.u < D.r-1) :
    (∑ i ∈ I, (R i).b) ≤ bBudget D ∧ (∑ i ∈ I, (R i).e) ≤ eBudget D := by
  let E := ∑ i ∈ I, (R i).e
  have h : B+2*D.h ≤ D.s*D.c+E := by
    have d := H.counts.1
    unfold incident at d
    rw [sum_add_distrib,sum_add_distrib,H.total,sum_const,smul_eq_mul,H.size] at d
    unfold E
    omega
  have a := sum_le_sum (s:=I) (fun i hi =>
    show (D.r-1)*(R i).e ≤ prepaid D (R i).b (R i).e + D.u*(R i).b by
      rw [prepaid]
      linarith only [Nat.mul_le_mul_right (R i).b (H.rangeE i hi),congrArg
        (fun t => t*(R i).e) (Nat.sub_add_cancel (H.rangeB i hi))])
  rw [sum_add_distrib,← mul_sum,← mul_sum,H.total] at a
  have z := H.cost
  rw [sum_add_distrib] at z
  have y : (D.r-1)*E ≤ D.S + D.u*B := by unfold E; omega
  have b : E ≤ eBudget D := by
    rw [eBudget,Nat.le_div_iff_mul_le (by omega)]
    have m : E*(D.r-1-D.u) + D.u*(2*D.h) ≤ D.S+D.u*(D.s*D.c) := by
      linarith only [y,Nat.mul_le_mul_left D.u h,
        congrArg (fun v => v*E) (Nat.sub_add_cancel valid.le)]
    omega
  rw [H.total,bBudget]
  exact ⟨by omega,b⟩
def code (D : Window) (b e : ℕ) := b*(D.u+1)+e
def walk (D : Window) (g : Grid) (charts : List Chart) :
    ℕ → ℕ → ℕ → ℕ → Rows → Bool
  | 0, _, _, _, entries => checkProfile D g charts entries
  | n+1, B, E, lo, entries =>
    every (B+1) fun b =>
    every (min D.u E+1) fun e =>
      if lo ≤ code D b e then
        walk D g charts n (B-b) (E-e) (code D b e) ((b,e)::entries)
      else true
end Certificate
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
variable {u v w h : ℕ} {D : Window}
lemma layers (lo : ∀ x ∈ X, d ≤ deg G X x) (u : ℕ) :
    (u+1)*(X \ X.filter (fun x => deg G X x ≤ d+u)).card + d*X.card ≤ mass G X := by
  let L := X.filter (fun x => deg G X x ≤ d+u)
  have l := sum_le_sum (s:=X \ L) (fun x hx => show u+1 ≤ sur G X d x by
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    have z : ¬ deg G X x ≤ d+u := fun z => b (mem_filter.mpr ⟨a,z⟩)
    unfold sur; omega)
  have e := sur_sum lo
  have m := sum_le_sum_of_subset (f:=sur G X d) (show X \ L ⊆ X from sdiff_subset)
  rw [sum_const,smul_eq_mul,mul_comm] at l
  exact (Nat.add_le_add_right (l.trans m) _).trans e.le
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
lemma layers_avail {u n : ℕ} (lo : ∀ x ∈ X, d ≤ deg G X x) (L : Limit G X s n)
    (slack : mass G X + (u+1)*n < (d+u+1)*X.card) :
    ¬IndepCap G (X.filter fun v => deg G X v ≤ d+u) s := by
  intro c
  have j := layers lo u
  have m := card_sdiff_add_card_eq_card (filter_subset (fun v => deg G X v ≤ d+u) X)
  have h := L _ (filter_subset ..) c
  have := Nat.mul_le_mul_left (u+1) h
  linarith only [this,j,slack,congrArg (fun z => (u+1)*z) m]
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
lemma hit_exact {color : {e : Sym2 V // ¬e.IsDiag} → Fin r}
    {c k : Fin r} (no : ¬Witness color) (hr : 3 ≤ r)
    (other : k ≠ c) (gg : G=targetGraph color c)
    (n : A.card=r) (h : mass Gᶜ A < 8)
    (u : x ∉ A) (v : y ∉ A) (w : z ∉ A)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a1 : 3 ≤ deg G A x) (a2 : 3 ≤ deg G A y) (a3 : 3 ≤ deg G A z) :
    deg (targetGraph color k) A x + (if (targetGraph color k).Adj x y then 1 else 0)
      + (if (targetGraph color k).Adj x z then 1 else 0) = 1 := by
  subst G
  have e1 : z ∉ insert y A := by simp [yz.symm,w]
  have e2 : x ∉ insert z (insert y A) := by simp [xy,xz,u]
  have p := deg_compl (targetGraph color c) u
  have q := deg_compl (targetGraph color c) v
  have t := deg_compl (targetGraph color c) w
  have two : mass (targetGraph color c)ᶜ (insert z (insert y A)) < 2*(r-1)*2+2 := by
    rw [mass_insert _ e1,mass_insert _ v,deg_step _ v]
    split <;> omega
  have three : mass (targetGraph color c)ᶜ (insert x (insert z (insert y A))) < 2*(r-1)*3+2 := by
    rw [mass_insert _ e2,deg_step _ e1,deg_step _ v]
    split_ifs <;> omega
  have m := tight_other no hr other (by
    rw [card_insert_of_notMem e1,card_insert_of_notMem v,n]) two
  have l := tight_other no hr other (by
    rw [card_insert_of_notMem e2,card_insert_of_notMem e1,card_insert_of_notMem v,n]) three
  rw [mass_insert _ e2,m,deg_step _ e1,deg_step _ v] at l
  omega
lemma four_shared {w : V} (C : Palette G r) (n : A.card=r) (h : mass Gᶜ A < 8)
    (u : x ∉ A) (v : y ∉ A) (s : z ∉ A) (t : w ∉ A)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (a1 : 3 ≤ deg G A x) (a2 : 3 ≤ deg G A y) (a3 : 3 ≤ deg G A z) (a4 : 3 ≤ deg G A w)
    (ne : ¬G.Adj x y) : False := by
  obtain ⟨color,c,no,gg⟩ := C.realized
  let k := color ⟨s(x,y),fun d => xy (Sym2.mk_isDiag_iff.mp d)⟩
  have other : k ≠ c := fun e => ne (gg.symm ▸ (show (targetGraph color c).Adj x y from ⟨xy,e⟩))
  have adj : (targetGraph color k).Adj x y := ⟨xy,rfl⟩
  have p := hit_exact no C.hr other gg n h u v s xy xz yz a1 a2 a3
  have q := hit_exact no C.hr other gg n h u v t xy xw yw a1 a2 a4
  have l := hit_exact no C.hr other gg n h u s t xz xw zw a1 a3 a4
  rw [if_pos adj] at p q
  omega
lemma Core.four_missing (M : Core G r X a) (h : 2*a+3 < r) : Few G X r 4 := by
  intro A ha n
  by_contra! bad
  obtain ⟨I,hi,z,b⟩ := M.avoid ha n.le
  have pair (x : V) (hx : x ∈ I) (y : V) (hy : y ∈ I) (ne : x ≠ y) :
      deg G A x + deg G A y ≤ 6 := by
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
  have each (x : V) (hx : x ∈ I) : deg G A x ≤ 4 := by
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
  by_cases lo : ∀ v ∈ I, deg G A v ≤ 3
  · let L := I.filter fun v => 3 ≤ deg G A v
    have big : 3 < L.card := by
      have m := card_sdiff_add_card_eq_card (show L ⊆ I from filter_subset ..)
      have p := cnt_ub G L A 3 (fun v hv => lo _ (mem_filter.mp hv).1)
      have q := cnt_ub G (I \ L) A 2 (fun v hv => by
        obtain ⟨si,sl⟩ := mem_sdiff.mp hv
        exact Nat.le_of_not_gt fun e => sl (mem_filter.mpr ⟨si,e⟩))
      have e := cnt_sdiff (G:=G) (show L ⊆ I from filter_subset ..) A
      omega
    obtain ⟨x,hx,y,hy,z,hz,w,hw,xy,xz,xw,yz,yw,zw⟩ := three_lt_card.mp big
    obtain ⟨xi,px⟩ := mem_filter.mp hx
    obtain ⟨yi,py⟩ := mem_filter.mp hy
    obtain ⟨zi,pz⟩ := mem_filter.mp hz
    obtain ⟨wi,pw⟩ := mem_filter.mp hw
    exact four_shared M.pal n bad (mem_sdiff.mp (hi xi)).2 (mem_sdiff.mp (hi yi)).2
      (mem_sdiff.mp (hi zi)).2 (mem_sdiff.mp (hi wi)).2 xy xz xw yz yw zw
      px py pz pw (b.ind xi yi xy)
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
open Davis617
variable {J L W : Finset V} {u v w c : ℕ}
lemma touch_of_count (eq : 0 < cnt G A B) : ∃ x ∈ A, 0 < deg G B x := by
  by_contra! none
  have h := cnt_ub G A B 0 none
  omega
lemma triangle_exact (G : SimpleGraph V)
    (cover : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ J, G.Adj x y ∨ G.Adj x z ∨ G.Adj y z) :
    A.card * (B.card * J.card) ≤ cnt G A B * J.card + cnt G A J * B.card + A.card * cnt G B J ∧
    (0 < cnt G A B → 0 < cnt G A J → 0 < cnt G B J →
      A.card * (B.card * J.card) < cnt G A B * J.card + cnt G A J * B.card + A.card * cnt G B J) := by
  have localBound (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) :
      J.card ≤ (if G.Adj x y then J.card else 0) + deg G J x + deg G J y := by
    by_cases adj : G.Adj x y
    · simp only [adj,↓reduceIte]; omega
    have sj : J ⊆ nbrs G J x ∪ nbrs G J y := by
      intro z hz
      rcases (cover x hx y hy z hz).resolve_left adj with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
    have h : J.card ≤ deg G J x + deg G J y := (card_le_card sj).trans (card_union_le ..)
    omega
  have w := sum_le_sum (s:=A) (fun x hx => sum_le_sum (localBound x hx))
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
    ← mul_sum,← sum_mul] at w
  constructor
  · rw [mul_comm (cnt G A J)]; exact w
  intro e f g
  by_contra! bad
  have rows := sum_eq_sum_iff_of_le (s:=A) (fun x hx => sum_le_sum (localBound x hx)) |>.mp (by
    apply le_antisymm (sum_le_sum (fun x hx => sum_le_sum (localBound x hx)))
    simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,← mul_sum,← sum_mul]
    rw [mul_comm (cnt G A J)] at bad
    exact bad)
  have eq (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) :=
    sum_eq_sum_iff_of_le (localBound x hx) |>.mp (rows x hx) y hy
  obtain ⟨x,hx,hit⟩ := touch_of_count e
  obtain ⟨y,hy⟩ := card_pos.mp hit
  obtain ⟨yb,xy⟩ := mem_filter.mp hy
  have p := eq x hx y yb
  rw [if_pos xy] at p
  obtain ⟨u,hu,gu⟩ := touch_of_count f
  obtain ⟨v,hv,gv⟩ := touch_of_count g
  have q := eq u hu y yb
  have z := eq u hu v hv
  split_ifs at q z <;> omega
lemma pair_cross (C : Palette G r) (dis : Disjoint A B) (ca : G.IsClique (A:Set V))
    (cb : G.IsClique (B:Set V)) (oa : x ∉ A) (ob : x ∉ B)
    (p : A.card + a = r-1) (q : B.card + b = r-1)
    (prod : a*b=0) :
    cnt G A B ≤ deg Gᶜ A x + deg Gᶜ B x := by
  have bill := C.small_mass (insert x (A ∪ B))
  have out : x ∉ A ∪ B := fun h => (mem_union.mp h).elim oa ob
  rw [card_insert_of_notMem out,mass_insert _ out,deg_union _ dis,card_union_of_disjoint dis] at bill
  have m := mass_compl G (A ∪ B)
  rw [mass_union G dis,card_union_of_disjoint dis,symm_cnt] at m
  have e : r-1+1=r := by have := C.hr; omega
  linarith only [bill,m,prod,clique_mass ca,clique_mass cb,
    congrArg (fun z => z*(r-1)) e,congrArg (fun z => z*(r-1)) p,
    congrArg (fun z => z*B.card) p,congrArg (fun z => z*a) q]
structure Tri (a b c u v w : ℕ) : Prop where
  ab : u ≤ a+b
  ac : v ≤ a+c
  bc : w ≤ b+c
  cover : a*b*c ≤ u*c+v*b+w*a
  strict : 0<u → 0<v → 0<w → a*b*c < u*c+v*b+w*a
lemma tri_of_lists (cap : IndepCap G Y 2)
    (sa : nbrs Gᶜ A x ⊆ Y) (sb : nbrs Gᶜ B x ⊆ Y) (sc : nbrs Gᶜ J x ⊆ Y)
    (ab : Disjoint A B) (ac : Disjoint A J) (bc : Disjoint B J)
    (u : cnt G A B ≤ deg Gᶜ A x + deg Gᶜ B x)
    (v : cnt G A J ≤ deg Gᶜ A x + deg Gᶜ J x)
    (w : cnt G B J ≤ deg Gᶜ B x + deg Gᶜ J x) :
    Tri (deg Gᶜ A x) (deg Gᶜ B x) (deg Gᶜ J x) (cnt G A B) (cnt G A J) (cnt G B J) := by
  let T := nbrs Gᶜ A x
  let U := nbrs Gᶜ B x
  let W := nbrs Gᶜ J x
  have st : T ⊆ A := nbrs_sub ..
  have su : U ⊆ B := nbrs_sub ..
  have sw : W ⊆ J := nbrs_sub ..
  obtain ⟨e,f⟩ := triangle_exact G (A:=T) (B:=U) (J:=W) (fun _ ha _ hb _ hc =>
    two_obstruct cap (sa ha) (sb hb) (sc hc)
      (fun r => disjoint_left.mp ab (st ha) (r.symm ▸ su hb))
      (fun r => disjoint_left.mp ac (st ha) (r.symm ▸ sw hc))
      (fun r => disjoint_left.mp bc (su hb) (r.symm ▸ sw hc)))
  have h₁ := cnt_mono G st su
  have h₂ := cnt_mono G st sw
  have h₃ := cnt_mono G su sw
  rw [← mul_assoc,mul_comm T.card (cnt G U W)] at e
  have l := Nat.mul_le_mul_right W.card h₁
  have m := Nat.mul_le_mul_right U.card h₂
  have n := Nat.mul_le_mul_right T.card h₃
  refine ⟨u,v,w,e.trans (add_le_add (add_le_add l m) n),?_⟩
  change 0 < cnt G A B → 0 < cnt G A J → 0 < cnt G B J →
    T.card*U.card*W.card < cnt G A B*W.card + cnt G A J*U.card + cnt G B J*T.card
  intro h i j
  by_contra! le
  have sz : 0 < T.card*U.card*W.card := by
    by_contra! zero
    change cnt G A B ≤ T.card+U.card at u
    have ht : T.card = 0 := by
      by_contra! ne
      have := Nat.mul_pos j (Nat.pos_of_ne_zero ne)
      omega
    have := Nat.mul_pos i (show 0 < U.card by omega)
    omega
  have a : 0 < cnt G T U := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,zero_mul] at e
    have pos := Nat.mul_pos h (Nat.pos_of_mul_pos_left sz)
    omega
  have b : 0 < cnt G T W := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,zero_mul] at e
    have pos := Nat.mul_pos i (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right sz))
    omega
  have c : 0 < cnt G U W := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,zero_mul] at e
    have pos := Nat.mul_pos j (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right sz))
    omega
  have p := f a b c
  rw [← mul_assoc,mul_comm T.card (cnt G U W)] at p
  omega
lemma Tri.not_large (t : Tri a b c u v w) (x : 6 ≤ a) (y : 6 ≤ b) (z : 6 ≤ c) :
    False := by
  have estimate (i j k h : ℕ) (l : 6 ≤ i) (m : 6 ≤ j) (n : h ≤ i+j) :
      3*(h*k) ≤ i*j*k := by
    have r : 3*h ≤ i*j := by
      nlinarith only [n,Nat.mul_le_mul_left i m,Nat.mul_le_mul_left j l]
    linarith only [Nat.mul_le_mul_right k r]
  have i := estimate a b c u x y t.ab
  have j : 3*(v*b) ≤ a*b*c := by
    rw [mul_right_comm a b c]; exact estimate _ _ _ _ x z t.ac
  have k : 3*(w*a) ≤ a*b*c := by
    rw [mul_comm a b, mul_right_comm]; exact estimate _ _ _ _ y z t.bc
  have p : 0 < a*b*c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h := t.cover
  apply (t.strict ?_ ?_ ?_).not_ge <;> first | omega | (by_contra! eq; rw [Nat.eq_zero_of_le_zero eq, zero_mul] at h; omega)
lemma tri_cap (cap : IndepCap G Y 3) (hx : x ∈ Y)
    (sa : A ⊆ Y) (sb : B ⊆ Y) (sc : J ⊆ Y)
    (ab : Disjoint A B) (ac : Disjoint A J) (bc : Disjoint B J)
    (u : cnt G A B ≤ deg Gᶜ A x + deg Gᶜ B x)
    (v : cnt G A J ≤ deg Gᶜ A x + deg Gᶜ J x)
    (w : cnt G B J ≤ deg Gᶜ B x + deg Gᶜ J x) :
    Tri (deg Gᶜ A x) (deg Gᶜ B x) (deg Gᶜ J x) (cnt G A B) (cnt G A J) (cnt G B J) := by
  have f (L : Finset V) (l : L ⊆ Y) : nbrs Gᶜ L x ⊆ Y \ block G Y x := by
    intro z hz
    obtain ⟨ne,o⟩ := nbrs_adj hz
    exact mem_sdiff.mpr ⟨l (nbrs_sub _ _ _ hz),fun b =>
      (mem_insert.mp b).elim ne.symm (fun h => o (mem_filter.mp h).2)⟩
  exact tri_of_lists (cap.delete_block hx) (f _ sa) (f _ sb) (f _ sc) ab ac bc u v w
lemma Base.tri {k : V} (C : Palette G r) (cl : CliqueCap G X (r-1)) (H : Base G X I)
    (hx : x ∈ exterior G X I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (p : Davis617.support G I x = {i,j,k}) (small : totalDef G X I r ≤ 1) :
    Tri (rowMiss G X I x i) (rowMiss G X I x j) (rowMiss G X I x k)
      (cnt G (row G X I i) (row G X I j))
      (cnt G (row G X I i) (row G X I k))
      (cnt G (row G X I j) (row G X I k)) := by
  let S := Davis617.support G I x
  let Y := restrictRows G X I S
  have sub : S ⊆ I := filter_subset ..
  have cap : IndepCap G Y 3 := by
    have u := H.induced sub
    rwa [show S.card=3 by unfold S; rw [p]; simp [ij,ik,jk]] at u
  have h (v : V) (hv : v ∈ S) : row G X I v ⊆ Y := by
    intro y hy
    obtain ⟨f,g⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨f,g.subset.trans (singleton_subset_iff.mpr hv)⟩
  have li : i ∈ S := by unfold S; rw [p]; simp
  have lj : j ∈ S := by unfold S; rw [p]; simp
  have lk : k ∈ S := by unfold S; rw [p]; simp
  have bill (u : V) (hu : u ∈ S) (v : V) (hv : v ∈ S) (n : u ≠ v) :
      cnt G (row G X I u) (row G X I v) ≤ rowMiss G X I x u + rowMiss G X I x v := by
    apply pair_cross C (row_disjoint _ _ _ n) (H.row_cl (sub hu)) (H.row_cl (sub hv))
      (disjoint_right.mp (outside_disj ..) hx) (disjoint_right.mp (outside_disj ..) hx)
      (deficit_eq cl H (sub hu)) (deficit_eq cl H (sub hv))
    have l := sum_le_sum_of_subset (f:=deficit G X I r) (show ({u,v}:Finset V) ⊆ I by
      exact insert_subset_iff.mpr ⟨sub hu,singleton_subset_iff.mpr (sub hv)⟩)
    rw [sum_pair n] at l
    unfold totalDef at small
    rw [Nat.mul_eq_zero]
    omega
  exact tri_cap cap (mem_filter.mpr ⟨outside_sub _ _ _ hx,Subset.rfl⟩)
    (h _ li) (h _ lj) (h _ lk) (row_disjoint _ _ _ ij) (row_disjoint _ _ _ ik)
      (row_disjoint _ _ _ jk) (bill _ li _ lj ij) (bill _ li _ lk ik) (bill _ lj _ lk jk)
def third (r B : ℕ) := if B ≤ 1 then 5 else threeLimit r B
lemma Selection.sharp {F : V → V} (S : Selection G X I F r)
    (hi : x ∈ allot G X I F i) : rowMiss G X I x i ≤ third r (totalDef G X I r) := by
  unfold third
  split
  · rename_i small
    obtain ⟨hx,n,rfl⟩ := mem_filter.mp hi
    have a := outside_sub _ _ _ hx
    have m := (mem_filter.mp hx).2
    by_cases w : (Davis617.support G I x).card=2
    · have b := (S.both a w).1
      unfold threshold twoLimit at b
      split at b
      · omega
      rename_i e
      have l : deficit G X I r (F x) = 0 := by omega
      simp [l] at b
      omega
    obtain ⟨u,v,k,uv,uk,vk,p⟩ := card_eq_three.mp (show (Davis617.support G I x).card = 3 by omega)
    have t := S.base.tri S.pal S.cl hx uv uk vk p small
    by_contra! no
    refine t.not_large (no.trans_le (S.pick.best x a u ?_))
      (no.trans_le (S.pick.best x a v ?_)) (no.trans_le (S.pick.best x a k ?_)) <;> rw [p] <;> simp
  exact S.threshold_max hi
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
def quota (r b n : ℕ) := max (if n=b+1 then 4 else 0) ((r-1)*(n-(b+1)))
abbrev prefixOK (r b n F : ℕ) : Prop :=
  n+2*quota r b n+2*(n-6) ≤ n^2+2*F
def gapFee (r K b n F : ℕ) :=
  ((quota r b n-F)*K+(n-2))/(n-1)-F
abbrev Entry.exactFit (v : Entry) (D : Window) (T U : ℕ) : Prop :=
  v.legal D.r T U ∧
  (D.s=3 → v.b=1 → T=1 → v.z=0) ∧
  prefixOK D.r v.b v.z 0 ∧
  prefixOK D.r v.b v.h (v.h-v.z) ∧
  prefixOK D.r v.b v.m (v.h-v.z+(v.m-v.h)*T) ∧
  prefixOK D.r v.b v.k (v.h-v.z+(v.m-v.h)*T+(v.k-v.m)*U)
def Entry.gap (v : Entry) (r w T U : ℕ) :=
  let C := gapFee r (w-v.b) v.b
  let h := v.h-v.z
  let m := h+(v.m-v.h)*T
  max (max (C v.z 0) (C v.h h)) (max (C v.m m) (C v.k (m+(v.k-v.m)*U)))
def visitFee (q D a t : ℕ) := min (q-a-D/a) (q-t-D/t)
def Entry.hit (v : Entry) (w T U D : ℕ) :=
  let f := visitFee (w-v.b-v.e) D
  (v.h-v.z)*f 1 1 + (v.m-v.h)*f 2 T + (v.k-v.m)*f (T+1) U
def cheapest (n z : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec z (fun j recVal => min recVal (f j)) n
lemma cheapest_le {n i z : ℕ} {f : ℕ → ℕ} (h : i < n) :
    cheapest n z f ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change min (cheapest n z f) (f n) ≤ _
    by_cases eq : i=n
    · rw [eq]; exact min_le_right ..
    exact le_trans (min_le_left ..) (ih (by omega))
lemma cheapest_cap {n z : ℕ} {f : ℕ → ℕ} : cheapest n z f ≤ z := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans (min_le_left ..) ih
def Entry.fee (v : Entry) (D : Window) (T U : ℕ) :=
  let Z := v.gap D.r D.w T U
  max (v.floor D.w T U)
    (cheapest 16 (16+Z) fun d => d+max Z (v.hit D.w T U d))
def Entry.price (v : Entry) (D : Window) (B p : ℕ) :=
  v.fee D (twoLimit v.b B p) (third D.r B)
structure Hard (D : Window) (I : Finset V) (R : V → Entry) (B p : ℕ) : Prop extends
    Feasible D I R B p where
  fit : ∀ i ∈ I, (R i).exactFit D (twoLimit (R i).b B p) (third D.r B)
  amount : (∑ i ∈ I, (prepaid D (R i).b (R i).e + (R i).price D B p)) ≤ D.S
  thick : D.h+1=D.s → 0<B
namespace Advanced
open Certificate
variable {D : Window} {R : V → Entry} {p n u w k m b e T U : ℕ}
def profit (D : Window) (L : Rate) (v : Entry) (T U : ℕ) : ℕ :=
  L.gain*(v.m+v.k)+L.small*v.h - (L.slots*v.k+L.cost*v.fee D T U)
lemma cheaper (D : Window) (v : Entry) (L : Rate) (T U : ℕ) :
    profit D L v T U ≤ Certificate.profit D L v T U := by
  unfold profit Certificate.profit
  exact Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.mul_le_mul_left L.cost
    (show v.floor D.w T U ≤ v.fee D T U from le_max_left _ _)) _) _
def checkLine (D : Window) (L : Rate) (b e T U cap : ℕ) : Bool :=
  every (incident D b e + 1) fun k =>
  every (k+1) fun m =>
  every (m+1) fun h =>
  every (h+1) fun z =>
    let v : Entry := ⟨e,b,z,h,m,k⟩
    if v.exactFit D T U then
      if Certificate.profit D L v T U ≤ cap then true else decide (profit D L v T U ≤ cap)
    else true
lemma checkLine_ok {L : Rate} (v : Entry) (ok : checkLine D L v.b v.e T U n = true)
    (legal : v.exactFit D T U) (limit : v.k ≤ incident D v.b v.e) :
    profit D L v T U ≤ n := by
  have pk := every_spec ok (Nat.lt_succ_of_le limit)
  have pm := every_spec pk (Nat.lt_succ_of_le legal.1.2.2.1)
  have ph := every_spec pm (Nat.lt_succ_of_le legal.1.2.1)
  have pz := every_spec ph (Nat.lt_succ_of_le legal.1.1)
  change (if v.exactFit D T U then
    if Certificate.profit D L v T U ≤ n then true else decide (profit D L v T U ≤ n)
    else true) = true at pz
  rw [if_pos legal] at pz
  split at pz
  · exact (cheaper ..).trans (by assumption)
  exact of_decide_eq_true pz
def checkChart (D : Window) (g : Grid) (c : Chart) : Bool :=
  every (g.bmax+1) fun b =>
  every (D.u+1) fun e =>
  every g.tmax fun x =>
  every g.ulen fun y =>
    let T := 1+x
    let U := g.ustart+y
    let n := rawValue D g c b e T U
    if n = 0 then true else checkLine D c.L b e T U (n-1)
variable {g : Grid} {c : Chart}
theorem chart_ok (v : Entry) (ok : checkChart D g c = true)
    (legal : v.exactFit D T U) (limit : v.k ≤ incident D v.b v.e) :
    profit D c.L v T U ≤ value D g c v.b v.e T U := by
  have trivial := (cheaper D v c.L T U).trans (plain_ok v legal.1 limit)
  unfold value
  split
  · rename_i inside
    obtain ⟨hb,he,ht,ht',hu,hu'⟩ := inside
    have d := every_spec ok (Nat.lt_succ_of_le hb)
    have z := every_spec d (Nat.lt_succ_of_le he)
    have a := every_spec z (show T-1 < g.tmax by omega)
    have y := every_spec a (show U-g.ustart < g.ulen by omega)
    dsimp only at y ⊢
    rw [show 1+(T-1)=T by omega,show g.ustart+(U-g.ustart)=U by omega] at y
    split
    · exact trivial
    rename_i ne
    rw [if_neg ne] at y
    exact checkLine_ok v y legal limit
  exact trivial
def wins (D : Window) (g : Grid) (l : Rows) (c : Chart) : Bool :=
  let B := bsum l
  let p := psum l
  let M := D.h+B
  let T := gather l (incident D)
  let K := gather l (zerosAt D)
  let rest := D.S-gather l (prepaid D)
  let val := gather l (fun b e => value D g c b e (twoLimit b B p) (third D.r B))
  decide (val + c.L.slots*M + c.L.cost*rest <
    c.L.gain*(4*M-T)+c.L.small*(K+6*M-3*T))
def checkProfile (D : Window) (g : Grid) (charts : List Chart) (l : Rows) : Bool :=
  let M := D.h+bsum l
  let T := gather l (incident D)
  let K := gather l (zerosAt D)
  if (D.h+1=D.s → 0<bsum l) ∧ 2*M ≤ T ∧ K+3*M ≤ 2*T ∧ gather l (prepaid D) ≤ D.S ∧
      gather l (fun _ e => zeron e) ≤ D.low ∧ gather l (aboveLimit D M) = 0 then
    charts.any (wins D g l)
  else true
variable {B : ℕ} {l : Rows} {charts : List Chart}
lemma aggregate (H : Hard D I R B p) (ok : checkChart D g c = true) :
    c.L.gain * ((∑ i ∈ I, (R i).m)+(∑ i ∈ I, (R i).k)) +
      c.L.small * (∑ i ∈ I, (R i).h) ≤
    (∑ i ∈ I, value D g c (R i).b (R i).e (twoLimit (R i).b B p) (third D.r B)) +
      c.L.slots * (∑ i ∈ I, (R i).k) + c.L.cost * (∑ i ∈ I, (R i).price D B p) := by
  have w := sum_le_sum (s:=I) (fun i hi =>
    Nat.sub_le_iff_le_add.mp (chart_ok (R i) ok (H.fit i hi) (H.slots i hi)))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at w
  simp only [sum_add_distrib,← mul_sum] at w
  unfold Entry.price
  linarith only [w]
lemma wins_false (H : Hard D I R B p) (rep : Represents l I R)
    (ok : checkChart D g c = true) (win : wins D g l c = true) : False := by
  unfold wins bsum psum at win
  dsimp only at win
  rw [rep (fun b _ => b),H.total,rep (fun b _ => posPart b),H.pos,
    rep (incident D),rep (zerosAt D),rep (prepaid D),rep] at win
  have z := of_decide_eq_true win
  obtain ⟨_,_,h,m,k⟩ := H.counts
  have cst := H.amount
  rw [sum_add_distrib] at cst
  have a := Nat.mul_le_mul_left c.L.gain (Nat.sub_le_iff_le_add.mpr m)
  have b := Nat.mul_le_mul_left c.L.small (Nat.sub_le_iff_le_add.mpr h)
  have d := Nat.mul_le_mul_left c.L.cost (show (∑ i ∈ I, (R i).price D B p) ≤
    D.S - ∑ i ∈ I, prepaid D (R i).b (R i).e by omega)
  linarith only [a,b,z,d,Nat.mul_le_mul_left c.L.slots k,aggregate H ok]
lemma checkProfile_false (H : Hard D I R B p) (rep : Represents l I R)
    (checked : charts.all (checkChart D g) = true)
    (test : checkProfile D g charts l = true) : False := by
  unfold checkProfile at test
  dsimp only at test
  have pos : D.h+1=D.s → 0<bsum l := by
    unfold bsum
    rw [rep,H.total]
    exact H.thick
  rw [if_pos (And.intro pos (Feasible_sums H.toFeasible rep))] at test
  obtain ⟨c,hc,w⟩ := List.any_eq_true.mp test
  exact wins_false H rep (List.all_eq_true.mp checked _ hc) w
def walk (D : Window) (g : Grid) (charts : List Chart) :
    ℕ → ℕ → ℕ → ℕ → Rows → Bool
  | 0, _, _, _, entries => checkProfile D g charts entries
  | n+1, B, E, lo, entries =>
    every (B+1) fun b =>
    every (min D.u E+1) fun e =>
      if lo ≤ code D b e then
        walk D g charts n (B-b) (E-e) (code D b e) ((b,e)::entries)
      else true
lemma walk_false (H : Hard D I R B p) (checked : charts.all (checkChart D g) = true)
    (J : Finset V) (sub : J ⊆ I) {bmax emax lo : ℕ}
    (size : J.card=n)
    (bs : (∑ i ∈ J, (R i).b) ≤ bmax) (es : (∑ i ∈ J, (R i).e) ≤ emax)
    (low : ∀ i ∈ J, lo ≤ code D (R i).b (R i).e)
    (spent : ∀ f : ℕ → ℕ → ℕ,
      gather l f + (∑ i ∈ J, f (R i).b (R i).e) = ∑ i ∈ I, f (R i).b (R i).e)
    (ok : walk D g charts n bmax emax lo l = true) : False := by
  induction n generalizing J bmax emax lo l with
  | zero =>
    have emp := card_eq_zero.mp size
    subst J
    exact checkProfile_false H (l:=l) (fun f => by simpa using spent f) checked ok
  | succ n ih =>
    obtain ⟨i,hi,best⟩ := J.exists_min_image (fun v => code D (R v).b (R v).e)
      (card_pos.mp (by omega))
    have b := sum_erase_add J (fun v => (R v).b) hi
    have e := sum_erase_add J (fun v => (R v).e) hi
    have top := H.rangeE i (sub hi)
    rw [walk] at ok
    have h := every_spec ok (show (R i).b < bmax+1 by omega)
    have y := every_spec h (show (R i).e < min D.u emax+1 by omega)
    rw [if_pos (low i hi)] at y
    refine ih (J.erase i) ((erase_subset ..).trans sub)
      (by have := card_erase_add_one hi; omega) (by omega) (by omega)
      (fun _ hv => best _ (mem_of_mem_erase hv)) ?_ y
    intro f
    have a := spent f
    rw [← sum_erase_add J _ hi] at a
    simp only [gather,List.map_cons,List.sum_cons] at *
    omega
def allProfiles (D : Window) (g : Grid) (charts : List Chart) (E : ℕ) :=
  walk D g charts D.s (D.s*D.c+E-2*D.h) E 0 []
theorem eliminate {E : ℕ} (checked : charts.all (checkChart D g) = true)
    (test : allProfiles D g charts E = true)
    (H : Hard D I R B p) (es : (∑ i ∈ I, (R i).e) ≤ E) : False := by
  have bs : (∑ i ∈ I, (R i).b) ≤ D.s*D.c+E-2*D.h := by
    have d := H.counts.1
    unfold incident at d
    rw [sum_add_distrib,sum_add_distrib,H.total,sum_const,smul_eq_mul,H.size] at d
    rw [H.total]
    omega
  exact walk_false H checked I Subset.rfl H.size bs es
    (fun _ _ => Nat.zero_le _) (fun f => by simp [gather]) test
theorem automatic (valid : D.u < D.r-1) (checked : charts.all (checkChart D g) = true)
    (test : allProfiles D g charts (eBudget D) = true)
    (H : Hard D I R B p) : False :=
  eliminate checked test H (bounds H.toFeasible valid).2
end Advanced
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
variable {e w v m : ℕ} {F : V → V} {D : Window}
lemma all_missing (Q : V → ℕ) (h : ∀ x ∈ U, ∀ y ∈ U, Gᶜ.Adj x y → w ≤ Q x + Q y) :
    mass Gᶜ U * w ≤ 2*((U.card-1)*∑ x ∈ U, Q x) := by
  have each (x : V) (hx : x ∈ U) :
      deg Gᶜ U x * w + Q x ≤ (U.card-1)*Q x + (∑ y ∈ U, Q y) := by
    let M := nbrs Gᶜ U x
    have sub : M ⊆ U.erase x := fun y hy =>
      mem_erase.mpr ⟨(nbrs_adj hy).ne.symm,nbrs_sub _ _ _ hy⟩
    have b := sum_le_sum (s:=M) (fun y hy => h x hx y (nbrs_sub _ _ _ hy) (nbrs_adj hy))
    have l := b.trans (sum_le_sum_of_subset (f:=fun y => Q x + Q y) sub)
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hx] at l
    rw [← sum_erase_add U Q hx,← add_assoc]
    exact Nat.add_le_add_right l _
  have q := sum_le_sum each
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at q
  have t : U.card * (∑ x ∈ U, Q x) ≤ (U.card-1)*(∑ x ∈ U, Q x) + ∑ x ∈ U, Q x := by
    rw [← add_one_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold mass cnt
  omega
lemma Strip.invoices (S : Strip G X A Y r d t w b e) (few : Few G X r 4)
    (cap : IndepCap G X 6) (sub : U ⊆ Y) (lim : cnt Gᶜ U A ≤ m) :
    prefixOK r b U.card m ∧ gapFee r (w-b) b U.card m ≤ ∑ x ∈ Y, billWeight G X A d e x := by
  let W := billWeight G X A d e
  have dis := S.dis.mono_right sub
  have l : 2*quota r b U.card ≤ mass Gᶜ U + 2*cnt Gᶜ U A := by
    have p := S.pal.small_mass (A ∪ U)
    have z : mass Gᶜ A = 0 := indep_mass (by simpa using S.complete)
    rw [card_union_of_disjoint dis,mass_union _ dis,z] at p
    have sz : A.card+(b+1)=r := by have := S.deficit_eq; have := S.pal.hr; omega
    unfold quota
    rw [show ∀ i j : ℕ, 2*max i j = max (2*i) (2*j) from fun _ _ => by omega]
    refine max_le ?_ ?_
    · split
      · rename_i q
        have f := few (A ∪ U) (union_subset S.sa (sub.trans S.sy)) (by
          rw [card_union_of_disjoint dis]; omega)
        rw [mass_union _ dis,z] at f
        omega
      simp
    by_cases j : U.card ≤ b+1
    · simp [Nat.sub_eq_zero_of_le j]
    linarith only [p,congrArg (fun s => s*(r-1)) sz,congrArg (fun s => s*(r-1))
      (Nat.sub_add_cancel (show b+1 ≤ U.card by omega))]
  constructor
  · have c := floor_mass (cap.mono (sub.trans S.sy)) 1
    have q := mass_compl G U
    unfold prefixOK
    omega
  have q := all_missing (U:=U) (w:=w-b) (G:=G) (fun x => W x + deg Gᶜ A x)
    (fun _ hx _ hy o => by
      have h := S.both (sub hx) (sub hy) o
      unfold W; omega)
  rw [sum_add_distrib] at q
  have c : (∑ x ∈ U, W x) ≤ ∑ x ∈ Y, W x := sum_le_sum_of_subset sub
  change mass Gᶜ U * (w-b) ≤ 2*((U.card-1)*((∑ x ∈ U, W x)+cnt Gᶜ U A)) at q
  have bnd : (quota r b U.card-m)*(w-b) ≤ (U.card-1)*((∑ x ∈ Y, W x)+m) := by
    linarith only [q,Nat.mul_le_mul_right (w-b) (show 2*(quota r b U.card-m) ≤ mass Gᶜ U by omega),
      Nat.mul_le_mul_left (U.card-1) (add_le_add c lim)]
  unfold gapFee
  by_cases small : U.card ≤ 1
  · simp [Nat.sub_eq_zero_of_le small]
  apply Nat.sub_le_iff_le_add.mpr
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul,mul_comm _ (U.card-1)]
  unfold W at bnd
  omega
lemma visit_arith {q f M : ℕ} (lo : 1 ≤ a) (hi : a ≤ f) (lim : f ≤ t)
    (p : (q-v-f)*f ≤ M) : visitFee q M a t ≤ v := by
  by_contra! high
  obtain ⟨x,y⟩ := lt_min_iff.mp high
  have l : M < (q-v-a)*a := by
    rw [← Nat.div_lt_iff_lt_mul (by omega : 0<a)]
    omega
  have h : M < (q-v-t)*t := by
    rw [← Nat.div_lt_iff_lt_mul (by omega : 0<t)]
    omega
  have tv : t < q-v := by
    rw [Nat.lt_sub_iff_add_lt,add_comm,← Nat.lt_sub_iff_add_lt]
    exact lt_of_lt_of_le y (Nat.sub_le ..)
  have f0 : q-v-f+f = q-v := by omega
  rcases le_total (a+f) (q-v) with z|z
  · linarith only [l,p,Nat.mul_le_mul_left (f-a) z,
      congrArg (fun u => u*(q-v)) (Nat.sub_add_cancel hi),
      congrArg (fun u => u*(a+f)) (Nat.sub_add_cancel hi),congrArg (fun u => u*a)
        (show q-v-a+a=q-v by omega),congrArg (fun u => u*f) f0]
  linarith only [h,p,Nat.mul_le_mul_left (t-f) (show q-v ≤ t+f by omega),
    congrArg (fun u => u*(q-v)) (Nat.sub_add_cancel lim),
    congrArg (fun u => u*(t+f)) (Nat.sub_add_cancel lim),congrArg (fun u => u*t)
      (show q-v-t+t=q-v by omega),congrArg (fun u => u*f) f0]
lemma Strip.visitor (S : Strip G X A Y r d t w b e)
    (hx : x ∈ Y) (lo : 1 ≤ a) (hi : a ≤ deg Gᶜ A x) (lim : deg Gᶜ A x ≤ v) :
    visitFee (w-b-e) (∑ y ∈ A, billWeight G X A d e y) a v ≤ billWeight G X A d e x := by
  let L := nbrs Gᶜ A x
  let W := billWeight G X A d e
  have sa : L ⊆ A := nbrs_sub ..
  have l (y : V) (hy : y ∈ L) : w-b-e-W x-deg Gᶜ A x ≤ W y := by
    have h := S.missed hx (sa hy) ((compl_adj ..).mp (nbrs_adj hy)).2
    unfold W; omega
  have p := (sum_le_sum l).trans (sum_le_sum_of_subset (f:=W) sa)
  rw [sum_const,smul_eq_mul,mul_comm] at p
  exact visit_arith lo hi lim p
lemma Strip.hit_sum (S : Strip G X A Y r d t w b e)
    (T Z : ℕ) (lo : 1 ≤ T) (all : ∀ x ∈ Y, deg Gᶜ A x ≤ Z) :
    (entryOf G A Y e b T).hit w T Z (∑ y ∈ A, billWeight G X A d e y) ≤
      ∑ x ∈ Y, billWeight G X A d e x := by
  let W := billWeight G X A d e
  let C := visitFee (w-b-e) (∑ y ∈ A, W y)
  have cost (a v : ℕ) {U : Finset V} (su : U ⊆ Y) (sub : tier G A Y a ⊆ U)
      (ub : ∀ x ∈ U, deg Gᶜ A x ≤ v) :
      (U.card - (tier G A Y a).card) * C (a+1) v + (∑ y ∈ tier G A Y a, W y) ≤
        ∑ x ∈ U, W x := by
    have l := sum_le_sum (s:=U \ tier G A Y a) (fun x hx => by
      obtain ⟨s,o⟩ := mem_sdiff.mp hx
      exact S.visitor (su s) (show 1≤a+1 by omega)
        (Nat.lt_of_not_ge (fun f => o (mem_filter.mpr ⟨su s,f⟩))) (ub x s))
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at l
    exact (Nat.add_le_add_right l _).trans (sum_sdiff sub).le
  have p (t : ℕ) : ∀ x ∈ tier G A Y t, deg Gᶜ A x ≤ t := fun _ h => (mem_filter.mp h).2
  have h := cost 0 1 (filter_subset ..) (tier_le _ _ _ (by decide)) (p 1)
  have m := cost 1 T (filter_subset ..) (tier_le _ _ _ lo) (p T)
  have k := cost T Z Subset.rfl (filter_subset ..) all
  change ((tier G A Y 1).card-(tier G A Y 0).card)*C 1 1+
    ((tier G A Y T).card-(tier G A Y 1).card)*C 2 T+
    (Y.card-(tier G A Y T).card)*C (T+1) Z ≤ ∑ x ∈ Y, W x
  simp only [tier,Nat.reduceAdd] at h m k ⊢
  omega
lemma Strip.charge (S : Strip G X A Y D.r d t D.w b e)
    (few : Few G X D.r 4) (cap : IndepCap G X 6)
    (T L : ℕ) (lo : 1 ≤ T) (zero : b=0 → T ≤ 2)
    (all : ∀ x ∈ Y, deg Gᶜ A x ≤ L)
    (ban : D.s=3 → b=1 → T=1 → (tier G A Y 0).card=0) :
    (entryOf G A Y e b T).exactFit D T L ∧
      (entryOf G A Y e b T).fee D T L ≤ billCost G X A Y d e := by
  let Z := tier G A Y 0
  let H := tier G A Y 1
  let M := tier G A Y T
  have zh : Z ⊆ H := tier_le _ _ _ (by decide)
  have hm : H ⊆ M := tier_le _ _ _ lo
  have my : M ⊆ Y := filter_subset ..
  have z : cnt Gᶜ Z A ≤ 0 := by
    simpa using cnt_ub Gᶜ Z A 0 (fun _ hx => (mem_filter.mp hx).2)
  have h : cnt Gᶜ H A ≤ H.card-Z.card := by
    have a := tier_cnt G A H zh (t:=1) (fun _ hx => (mem_filter.mp hx).2)
    omega
  have m : cnt Gᶜ M A ≤ H.card-Z.card+(M.card-H.card)*T :=
    (tier_cnt G A M hm (t:=T) (fun _ hx => (mem_filter.mp hx).2)).trans
      (Nat.add_le_add_right h _)
  have y := (tier_cnt G A Y my all).trans (Nat.add_le_add_right m _)
  have u₀ := S.invoices few cap (zh.trans (hm.trans my)) z
  have u₁ := S.invoices few cap (hm.trans my) h
  have u₂ := S.invoices few cap my m
  have u₃ := S.invoices few cap Subset.rfl y
  refine ⟨⟨S.legal T L lo zero all,ban,u₀.1,u₁.1,u₂.1,u₃.1⟩,?_⟩
  let W := billWeight G X A d e
  let v := entryOf G A Y e b T
  have a : v.gap D.r D.w T L ≤ ∑ x ∈ Y, W x :=
    max_le (max_le u₀.2 u₁.2) (max_le u₂.2 u₃.2)
  have g : v.hit D.w T L (∑ x ∈ A, W x) ≤ ∑ x ∈ Y, W x := S.hit_sum T L lo all
  unfold Entry.fee
  refine max_le (S.lower T L lo all) ?_
  rw [billCost,sum_union S.dis]
  rcases lt_or_ge (∑ x ∈ A, W x) 16 with j|j
  · exact (cheapest_le j).trans (Nat.add_le_add_left (max_le a g) _)
  exact cheapest_cap.trans (add_le_add j a)
lemma Realizes.hard (H : Realizes D G X I F d t) (few : Few G X D.r 4)
    (cap : IndepCap G X 6)
    (ban : D.s=3 → totalDef G X I D.r=1 → ∀ i ∈ I, deficit G X I D.r i=1 →
      (tier G (row G X I i) (allot G X I F i) 0).card=0)
    (pos : D.h+1=D.s → 0 < totalDef G X I D.r) :
    let R := tabulate G X I F D.r d
    let B := totalDef G X I D.r
    let p := posDef G X I D.r
    Hard D I R B p := by
  intro R B p
  have ev (i : V) (hi : i ∈ I) :=
    (H.strip hi).charge (D:=D) few cap (threshold G X I D.r i) (third D.r B)
      (two_limit_one ..) (fun zero => by rw [threshold,zero]; exact zero_threshold ..)
      (fun _ hx => H.sel.sharp hx) (by
        intro eq e one
        apply ban eq _ i hi e
        have l := single_le_sum (f:=deficit G X I D.r) (fun _ _ => Nat.zero_le _) hi
        rw [threshold,e,twoLimit] at one
        unfold totalDef at *
        split at one
        · omega
        rename_i g
        have q : 1 ≤ Nat.sqrt (1+1*((∑ u ∈ I, deficit G X I D.r u) - 1 -
            (posDef G X I D.r-2))) := by rw [Nat.le_sqrt']; omega
        omega)
  refine ⟨H.feasible,(fun i hi => (ev i hi).1),?_,pos⟩
  let s := sur G X d
  have each (i : V) (hi : i ∈ I) :
      prepaid D (R i).b (R i).e + (R i).price D B p ≤
        (∑ x ∈ row G X I i, s x) + ∑ x ∈ allot G X I F i, s x := by
    have h := H.strip hi
    have low := (ev i hi).2
    have c : prepaid D (R i).b (R i).e = (row G X I i).card*s i := by
      change (D.r-1-deficit G X I D.r i)*s i = _
      rw [← h.deficit_eq,Nat.add_sub_cancel]
    rw [c]
    exact (Nat.add_le_add_left low _).trans ((add_comm ..).le.trans h.cost.le)
  have a := sum_le_sum each
  rw [sum_add_distrib (f := fun i => ∑ x ∈ row G X I i, s x)] at a
  have l := H.sel.base.row_partition s
  have u := H.sel.pick.spending s
  have h : (∑ x ∈ X, s x) + d * X.card = mass G X := sur_sum H.ec.low
  have := H.cost
  omega
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
open Advanced
lemma Few.weaker (f : Few G X r 4) : Few G X r 3 :=
  fun A ha sz => (show 2*3 ≤ 2*4 by decide).trans (f A ha sz)
lemma realize_pick (D : Window) (C : Palette G D.r) (k : CliqueCap G X (D.r-1))
    (f : Few G X D.r 4) (hr : 4 ≤ D.r) (pair : PairBound G X t)
    (size : X.card = D.s*(D.r-1)+D.h) (cost : mass G X ≤ d*X.card+D.S)
    (degeq : d+2 = D.r+D.c) (joint : D.w+t+2*(d+1) ≤ X.card+(D.r-1))
    (small : 2*(d+D.u+1)+2 < 3*D.r) (low : D.s ≤ D.low)
    (sz : I.card=D.s) (ec : Economy G X I d D.u) :
    ∃ F : V → V, Realizes D G X I F d t := by
  obtain ⟨F,pick⟩ := pick_rows ec.toBase
  exact ⟨F,⟨ec.toBase,pick,C,k,f.weaker,hr⟩,ec,pair,degeq,joint,small,sz,
    (minCount_simple ..).trans (sz.le.trans low),size,cost⟩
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
lemma zero_fst (hi : D.pay i < 1/2) (u : W → ℝ) : gather D.E D.fst u i = 0 := by
  exact sum_eq_zero fun e he => if_neg fun (eq : D.fst e=i) => hi.not_ge (eq ▸ m.up he)
lemma zero_snd (hi : 1/2 < D.pay i) (u : W → ℝ) : gather D.E D.snd u i = 0 := by
  exact sum_eq_zero fun e he => if_neg fun (eq : D.snd e=i) => hi.not_ge (eq ▸ m.down he)
lemma fst_high (hi : 1/2 < D.pay i) : gather D.E D.fst D.wt i=D.pay i := by
  rw [pay,both,Pi.add_apply,m.zero_snd hi,add_zero]
lemma snd_low (hi : D.pay i < 1/2) : gather D.E D.snd D.wt i=D.pay i := by
  rw [pay,both,Pi.add_apply,m.zero_fst hi,zero_add]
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
open Pool
def Bunch (G : Web V) (Y F C : Finset V) (δ c p : ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), Scatter D F C c ∧
    (D.scale δ).Valid G Y (fun _ => δ) δ ∧ p ≤ D.total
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
lemma one_star (p : 0 < Z) (u : Z ≤ B) :
    star Z B l=(Z:ℝ)*B*l/((Z:ℝ)*B+(B-Z:ℝ)*l) := by
  have pb : 0 < (B:ℝ) := by exact_mod_cast lt_of_lt_of_le p u
  unfold Sprig.star
  rw [show (Z:ℝ)+(1-(Z:ℝ)/B)*l=((Z:ℝ)*B+(B-Z:ℝ)*l)/B by field_simp,
    div_div_eq_mul_div]
  ring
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
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Glacier
open Arcs
variable {z d T : ℝ}
def value (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :=
  energy G X w a + ((∑ i ∈ X,w i)-(a:ℝ))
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
end Willow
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
lemma mixed (M : Core G r X a) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*d) (si : I ⊆ X\A) :
    2*cnt G I A ≤ I.card+I.card^2+2*d := by
  have dj : Disjoint A I := disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si hy)).2
  have hr := M.hr
  have g := M.pal.mixed dj (d:=0) (by omega) 1
  linarith only [g,mass_upper Gᶜ I,small]
end Juniper
end
end Local617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W}
variable {J : Finset V} {θ A₀ : ℝ}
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
lemma near (p : 1 ≤ d) (u : d ≤ E) : Juniper.Near N X C r Z d i :=
  ⟨B.A.sub,B.pairwise,B.A.size,B.peak,
    (Pool.card_holes _ _ _).symm.trans B.di,p,B.P.mi,u.trans_eq B.tax⟩
end Scene
end Larch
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
namespace Cutset
open Sharp (Gap)
variable {T U Q M E b a m j n K τ : ℝ}
def psi (δ T : ℝ) := (2+1.04*δ+T)*T
structure Span (δ : ℝ) : Prop where
  ld : 0.04347 ≤ δ
  ud : δ ≤ 0.05883
namespace Span
variable (s : Span δ)
include s
lemma pd : 0 < δ := by linarith only [s.ld]
end Span
end Cutset
end
end Packet617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
namespace Juniper
open Bloom Packet617.Willow
variable {C L F J P : Finset V} {Z m n K D u v p q h E : ℕ}
lemma twentyNine (M : Core G 20 X a) (za : 3*a < 20) (pa : 6 ≤ a)
    (sub : A ⊆ X) (n : A.card=20) (small : mass Gᶜ A ≤ 2*9)
    (mi : ∀ i ∈ X,20+3 ≤ deg G X i+1)
    (inner : 20 ≤ (∑ j ∈ A,tax G X 20 3 j)+2*3+1) : False := by
  obtain ⟨I,si,na,b,f⟩ := pick M sub n
  have cover := M.cap.le_of_cover b.sub b.ind na
    (B:=A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at cover
  have pr := pressure M sub n si na b mi inner cover
  have ha : a = 6 := by omega
  rw [ha] at pr na
  have h : limit 20 3 6+(6+2)*3 ≤ 62 := by decide
  let R i := (row G (X\A) I i).card + deg G A i
  have tot : 20*6 ≤ (∑ i ∈ I,R i)+41 := by
    unfold R
    rw [sum_add_distrib]
    unfold cnt at pr
    omega
  let P := I.filter (fun i => 2 ≤ deg G A i)
  let Q := P.filter (fun i => 3 ≤ deg G A i)
  have sp : P ⊆ I := filter_subset ..
  have sq : Q ⊆ P := filter_subset ..
  have low (i) (hi : i ∈ I\P) : deg G A i ≤ 1 := by
    by_contra! u
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,u⟩)
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have e : (∑ i ∈ I\P,R i) ≤ (I\P).card*20 := by
    apply sum_le_card_nsmul
    intro i hi
    have u := M.cl _ ((row_sub G _ _ _).trans sdiff_subset) (w.row_cl (mem_sdiff.mp hi).1)
    have := low _ hi
    unfold R
    omega
  have reg (i) (hi : i ∈ P) : R i ≤ 11 :=
    row_bound M n small si b f (sp hi) (mem_filter.mp hi).2
  have k := sum_sdiff (f:=R) sp
  have ce := card_sdiff_add_card_eq_card sp
  have lp : 4 ≤ P.card := by
    have l := mixed M n small (sp.trans si)
    have m := cnt_sdiff (G:=G) sp A
    have u := cnt_ub G (I\P) A _ low
    by_contra! z
    have p : P.card^2 ≤ 3*P.card := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have up : P.card ≤ 4 := by
    have o : (∑ i ∈ P,R i) ≤ P.card*11 := sum_le_card_nsmul _ _ _ reg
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
  have eq : Q=P := eq_of_subset_of_card_le sq (by omega)
  have le (i) (hi : i ∈ P) : (row G (X\A) I i).card ≤ 4 := by
    have t := Bloom.charge M n small si b f (sp hi)
    have h := (mem_filter.mp (eq.symm ▸ hi : i ∈ Q)).2
    linarith only [t,Nat.mul_le_mul_left (row G (X\A) I i).card h]
  have l := mixed M n small (sp.trans si)
  have j : P.card^2 ≤ 4*P.card := by rw [pow_two];exact Nat.mul_le_mul_right _ up
  have o : (∑ i ∈ P,R i) ≤ P.card*4+cnt G P A := by
    simp only [R,sum_add_distrib]
    exact Nat.add_le_add_right (sum_le_card_nsmul _ _ _ le) _
  omega
end Juniper
end
end Local617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Sumac
open Local617 Quartz Gem Willow Arcs
variable {i j : V} {N : SimpleGraph V} {Z H I h U A B : ℕ} {pay : Gate}
lemma save (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (em : (mid D Y).card=0) (eh : (high D Y).card=h)
    (wc : Local N X Y r Z I) (p : 0 < I) :
    h*(r+1-(Z+h))+1-I ≤ ∑ i ∈ high D Y,loadAt D (fromGraph N) Y i := by
  let C := low D Y
  let T := high D Y
  let R := r+1-(Z+h)
  let w := excess N X r Z
  let f := loadAt D (fromGraph N) Y
  let g i := max 0 ((R:ℝ)-f i-w i)
  have u : ∀ e ∈ D.E,D.fst e ∈ T := by
    intro e he
    refine mem_filter.mpr ⟨m.left _ he,lt_of_le_of_ne (m.up he) ?_⟩
    intro z
    have t : D.fst e ∈ mid D Y := mem_filter.mpr ⟨m.left _ he,z.symm⟩
    rw [card_eq_zero.mp em] at t
    exact notMem_empty _ t
  have v : ∀ e ∈ D.E,D.snd e ∈ C := by
    intro e he
    have a := (mem_filter.mp (u _ he)).2
    exact mem_filter.mpr ⟨m.right _ he,by linarith only [a,m.exact _ he]⟩
  have lowpay (i) (hi : i ∈ C) : 2*gather D.E D.snd D.wt i*w i ≤ w i := by
    have a := (mem_filter.mp hi).2
    rw [m.snd_low a]
    linarith only [mul_le_mul_of_nonneg_right a.le (excess_nn mi _ (s (mem_filter.mp hi).1))]
  have highpay (i) (hi : i ∈ T) : (R:ℝ) ≤ f i + w i + 2*gather D.E D.fst D.wt i*g i := by
    have a := (mem_filter.mp hi).2
    rw [m.fst_high a]
    have z : 0 ≤ g i := le_max_left ..
    have t : (R:ℝ)-f i-w i ≤ g i := le_max_right ..
    linarith only [t,mul_le_mul_of_nonneg_right a.le z]
  have point (e) (he : e ∈ D.E) : g (D.fst e) ≤ w (D.snd e) := by
    have t := m.right _ he
    have z := (mem_filter.mp (u _ he)).2
    have e₀ := (mem_filter.mp (v _ he)).2
    have b := Quartz.pair (Z:=Z) M ((show C ⊆ Y from filter_subset ..).trans s)
      (s (m.left _ he)) (s t) (fun x => z.not_ge (mem_filter.mp x).2.le) (m.gap _ he)
      (fun _ hj => (fromGraph N).sym (m.linked hj t e₀.le))
    have eq : C.card+h=r+Z := by
      have x := partition_card D Y
      rw [ny,em,eh] at x
      simpa only [Nat.add_zero] using x
    have a := excess_nn mi _ (s (m.left _ he))
    have c := excess_nn mi _ (s t)
    unfold g R f loadAt w
    rw [max_le_iff,remMax]
    rify at eq
    push_cast
    exact ⟨c,by rcases max_choice (0:ℝ) (↑r+1-(↑Z+↑h)) with l|l <;>
      linarith only [a,b,c,l,eq,Nat.cast_nonneg (α:=ℝ) (Pool.holes (fromGraph N) C (D.fst e)).card]⟩
  have money : (∑ i ∈ T,2*gather D.E D.fst D.wt i*g i) ≤
      ∑ i ∈ C,2*gather D.E D.snd D.wt i*w i := by
    simp only [mul_assoc,← mul_sum,gather_sum u,gather_sum v]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun e he => mul_le_mul_of_nonneg_left (point e he) (m.pos.nn _ he)) (by norm_num)
  have x := sum_le_sum highpay
  have y := sum_le_sum lowpay
  have t := wc.resolve_left p.ne'
  rw [split_sum D Y,card_eq_zero.mp em,sum_empty,add_zero] at t
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib] at x
  change T.card=h at eh
  rw [eh] at x
  change h*R+1-I ≤ ∑ i ∈ T,f i
  have b : (↑(h*R):ℝ)< (I:ℝ) + ↑(∑ i ∈ T,f i) := by
    rw [Nat.cast_mul,Nat.cast_sum]
    linarith only [money,x,y,t]
  have e := Nat.cast_lt (α:=ℝ) |>.mp (by rw [Nat.cast_add]; exact b : ((h*R:ℕ):ℝ)< ↑(I+∑ i ∈ T,f i))
  omega
def rate (r : ℕ) := if r=17 then 1103 else 916
def toll (r t : ℕ) :=
  let j := min t 9
  (rate r*j-900)/(r+2+j)
def Good (r a : ℕ) := r=17 ∨ r=18 ∨ (r=19 ∧ 9 ≤ a)
def scout (r Z a : ℕ) := Z=2 ∧ Good r a
lemma prorate (lo : 17 ≤ r) (up : r ≤ 19) (t : ℕ) :
    (if t=0 then 0 else 900)+(r+2+t)*toll r t ≤ rate r*t := by
  by_cases e : t=0
  · simp [e,toll]
  have small : ∀ u : ℕ, 1 ≤ u → u ≤ 9 → 900+(r+2+u)*toll r u ≤ rate r*u := by
    have c : (List.range 10).all (fun u => decide (u=0 ∨ 900+(r+2+u)*toll r u ≤ rate r*u)) := by
      interval_cases r <;> decide +kernel
    rw [List.all_eq_true] at c
    intro i l v
    exact (of_decide_eq_true (c i (List.mem_range.mpr (by omega)))).resolve_left (by omega)
  rw [if_neg e]
  by_cases h : t ≤ 9
  · exact small t (by omega) h
  have eq : toll r t=toll r 9 := by simp only [toll,min_eq_right (show 9 ≤ t by omega),min_self]
  rw [eq]
  have w : toll r 9 ≤ rate r := by interval_cases r <;> decide
  have : 9+(t-9)=t := by omega
  linarith only [small 9 (by decide) le_rfl,Nat.mul_le_mul_left (t-9) w,
    congrArg (rate r * ·) this,congrArg (· * toll r 9) this]
lemma cheap (l : 6 ≤ a) (z : 2*a < r) (g : Good r a) :
    rate r*Bloom.limit r 2 a < (a*r+1)*900 := by
  have k : a ≤ 9 := by unfold Good at g;omega
  rcases g with rfl|rfl|⟨rfl,p⟩ <;> interval_cases a <;> decide +kernel
def Survey (N : SimpleGraph V) (X Y : Finset V) (r Z a : ℕ) :=
  scout r Z a → (∑ i ∈ Y,toll r (tax N X r Z i)) < 900
lemma select_low (M : Core N r X a) (l : 6 ≤ a) (z : 2*a < r) (g : Good r a)
    (mi : ∀ i ∈ X,r+2 ≤ deg N X i+1) :
    ∃ x ∈ X,(block N X x).card=r+2 ∧ Survey N X (block N X x) r 2 a := by
  let t := tax N X r 2
  let w i := toll r (t i)
  let u i := if t i = 0 then 0 else 900
  have g' : 17 ≤ r ∧ r ≤ 19 := by unfold Good at g;omega
  have v : (∑ i ∈ X,(u i+∑ j ∈ block N X i,w j)) < ∑ _ ∈ X,900 := by
    rw [sum_add_distrib,Willow.double,← sum_add_distrib,sum_const,smul_eq_mul,M.n]
    refine lt_of_le_of_lt ?_ ((Nat.mul_le_mul_left _ (Willow.cost M mi)).trans_lt (cheap l z g))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [show deg N X i+1=r+2+t i from (Nat.add_sub_of_le (mi i hi)).symm]
    exact prorate g'.1 g'.2 _
  obtain ⟨i,hi,b⟩ := exists_lt_of_sum_lt v
  have f : t i = 0 := by
    by_contra n
    rw [show u i=900 by simp [u,n]] at b
    omega
  refine ⟨i,hi,?_,fun _ => ?_⟩
  · rw [block_card]
    have := mi i hi
    dsimp [t,tax] at f
    omega
  exact lt_of_le_of_lt (Nat.le_add_left ..) b
lemma isolate (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) 
    (e : (high D Y).card = 0) :
    let k := (mid D Y).card
    2*(r-1)*Z+3*k ≤ k^2+2*a := by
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
  change 2*(r-1)*Z+3*T.card ≤ T.card^2+2*a
  linarith only [t,v,l]
open Pool Jewel
def ban (r Z k h : ℕ) : Bool :=
  decide (Z=2 ∧ ((17 ≤ r ∧ r ≤ 19 ∧ k=9 ∧ h=0) ∨ (r=17 ∧ k=6 ∧ h=1)))
def bill (r p S : ℕ) := (List.range 10).all fun i => (List.range 10).all fun j =>
  decide (i+j < p ∨ S ≤ toll r i+toll r j)
lemma bill_ok (b : ban r Z k h) :
    ∃ t,1800 ≤ k*t ∧ r+1 ≤ 9+(Z+k+h) ∧ bill r (r+1-(Z+k+h)) t := by
  rw [ban,decide_eq_true_eq] at b
  rcases b with ⟨rfl,⟨l,u,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩
  · refine ⟨200,by decide,by omega,?_⟩
    interval_cases r <;> decide +kernel
  exact ⟨300,by decide,by decide,by decide +kernel⟩
lemma owes {i j S p : ℕ} (v : bill r p S) (l : p ≤ 9) (a : p ≤ i+j) :
    S ≤ toll r i+toll r j := by
  simp only [bill,List.all_eq_true,List.mem_range,decide_eq_true_eq] at v
  have h := (v (min i 9) (by omega) (min j 9) (by omega)).resolve_left (by omega)
  simpa only [toll,min_assoc,min_self] using h
open Jewel
lemma avoid (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (em : (mid D Y).card=k) (eh : (high D Y).card=h)
    (sv : Survey N X Y r Z a) (b : ban r Z k h) : False := by
  have go : scout r Z a := by
    rw [ban,decide_eq_true_eq] at b
    refine ⟨b.1,?_⟩
    rcases b with ⟨rfl,⟨l,u,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩
    · rcases show r=17 ∨ r=18 ∨ r=19 by omega with t|t|rfl
      · exact Or.inl t
      · exact Or.inr (Or.inl t)
      have := isolate m M s ny eh
      rw [em] at this
      exact Or.inr (Or.inr ⟨rfl,by norm_num at this;omega⟩)
    exact Or.inl rfl
  obtain ⟨t,u,w,v⟩ := bill_ok b
  let f i := (toll r (tax N X r Z i):ℝ)
  have highsum : (∑ i ∈ Y,f i)<900 := by unfold f; exact_mod_cast sv go
  have y := sum_le_sum (s:=Y) fun i hi =>
    mul_le_mul_of_nonneg_right (Willow.cap m i) (show 0 ≤ f i by dsimp [f]; positivity)
  rw [← mul_sum] at y
  have e : (k:ℝ)/4*t ≤ ∑ i ∈ Y,(core D).pay i*f i := by
    rw [← em,← core_total m,Arcs.total,sum_mul,Arcs.pay,(core_ready m).integrate]
    apply sum_le_sum
    intro i hi
    refine mul_le_mul_of_nonneg_left ?_ ((core_ready m).pos.nn _ hi)
    obtain ⟨p₁,p₂⟩ := core_within m i hi
    have q := core_ready m
    have j := q.left _ hi
    have g := q.right _ hi
    let C := low D Y
    have l : C ⊆ Y := filter_subset ..
    have a := Quartz.pair (Z:=Z) M (l.trans s)
      (s j) (s g) (fun e => (mem_filter.mp e).2.ne (mem_filter.mp p₁).2)
      (q.gap _ hi) (fun _ e => (fromGraph N).sym (m.linked e g (mem_filter.mp p₂).2.le))
    have z : Pool.holes (fromGraph N) C ((core D).fst i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x e
      exact (mem_filter.mp e).2 ((fromGraph N).sym (m.linked (mem_filter.mp e).1 j (mem_filter.mp p₁).2.le))
    rw [z,card_empty,Nat.cast_zero] at a
    have d := partition_card D Y
    rw [ny,em,eh] at d
    have price (i) (hi : i ∈ Y) : excess N X r Z i = ↑(tax N X r Z i) := by
      unfold excess tax
      rw [Nat.cast_sub (mi i (s hi))]
      push_cast
      rfl
    rw [price _ j,price _ g] at a
    have c : r+1 ≤ tax N X r Z ((core D).fst i)+tax N X r Z ((core D).snd i)+(Z+k+h) := by
      change C.card+k+h=r+Z at d
      rify at d ⊢
      linarith only [a,d]
    unfold Arcs.cost f
    exact_mod_cast owes v (by omega) (by omega :
      r+1-(Z+k+h) ≤ tax N X r Z ((core D).fst i)+tax N X r Z ((core D).snd i))
  have p : (1800:ℝ) ≤ k*t := by exact_mod_cast u
  linarith only [highsum,y,e,p]
open Sprig Pool Wall
variable {n : ℕ} {o : Gem.State}
def full (r Z k h I : ℕ) :=
  if k=0 ∧ 0 < I then max (need r Z k h) (h*(r+1-(Z+h))+1-I) else need r Z k h
lemma full_ok (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (field : Arena D N Y r Z H k h) (wc : Local N X Y r Z I) :
    full r Z k h I ≤ ∑ i ∈ high D Y,loadAt D (fromGraph N) Y i := by
  unfold full
  split
  next e => exact max_le field.cost (save m M s ny mi (field.mid.trans e.1) field.high wc e.2)
  exact field.cost
def rescue (r Z k h I n : ℕ) (pay : Gate) :=
  let M := full r Z k h I
  let L := max (near r Z k h I) (M-(h-1)*n)
  decide (k=0 ∧ Z+1 ≤ h ∧ Z+1 ≤ L) &&
    Gem.cover (r-1) k h L n M (100000*Z+81500) && pay 81500 (base Z h L)
lemma rescue_ok [Fintype V] (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (paid : full r Z k h I ≤ ∑ i ∈ high D Y,loadAt D (fromGraph N) Y i)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ loadAt D (fromGraph N) Y i)
    (nw : Nonneg Y w) (stop : Stop (fromGraph N) Y w δ Z pay)
    (nz : 0 < Z) (fu : ∀ i ∈ high D Y,loadAt D (fromGraph N) Y i ≤ n)
    (ok : rescue r Z k h I n pay) : False := by
  let L := max (near r Z k h I) (full r Z k h I-(h-1)*n)
  change (decide (k=0 ∧ Z+1 ≤ h ∧ Z+1 ≤ L) &&
    Gem.cover (r-1) k h L n (full r Z k h I) (100000*Z+81500) && pay 81500 (base Z h L)) = true at ok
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
    max_le (lower i hi) (floor field.high paid fu hi)
  apply stop 81500 _ go
  apply Prize.weaken _ (compute h₀ l₀)
  rw [← field.high]
  refine win b ud all nw (Nat.cast_nonneg L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (fl _ hi))
    (fun i hi => Nat.cast_le.mpr (fu _ hi)) (M:=(full r Z 0 h I:ℝ)) ?_ (by unfold unit; positivity) ?_
  · have t := Nat.cast_le (α:=ℝ) |>.mpr paid
    rw [Nat.cast_sum] at t
    exact t
  rw [field.high]
  simpa using good
def done (r Z H k h A B I : ℕ) (pay : Gate) (o : State) : Bool :=
  let M := full r Z k h I
  let n := r+Z-(k+h+1)
  let t := k+h-Z
  decide (o.S+n*o.j < M ∨ (o.j=Z ∧ t^2+2*o.S < 2*H+t)) ||
    rigid n M (100000*Z+A) o ||
    (decide (B ≠ 0) && Gem.cover (r-1) k h o.L (if o.j=0 then o.c else n) M (100000*Z+B)) ||
    rescue r Z k h I (if o.j=0 then o.c else n) pay
def walk (r Z H k h A B I : ℕ) (pay : Gate) : ℕ → State → Bool
  | 0,o => done r Z H k h A B I pay o
  | d+1,o => done r Z H k h A B I pay o ||
    children o (100000*Z+A) (r+Z-(k+h+1)) (walk r Z H k h A B I pay d)
lemma complete [Fintype V] [Fintype W] (pd : 0 < δ) (ud : δ ≤ 1)
    (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (paid : full r Z k h I ≤ ∑ i ∈ high D Y,loadAt D (fromGraph N) Y i)
    (money : ((mid D Y).card:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ) ≤ ∑ i ∈ Y,(core D).pay i*w i)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ (Pool.holes (fromGraph N) (low D Y) i).card) (nw : Nonneg Y w)
    (stop : Stop (fromGraph N) Y w δ Z pay) (nz : 0 < Z)
    (rateB : B ≠ 0 → pay B (Pine.raised r Z k h B))
    (lt : 100000*D.total < (↑(100000*Z+A:ℕ):ℝ))
    (d : ℕ) (s : Ledger D (fromGraph N) Y o)
    (run : walk r Z H k h A B I pay d o ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (full r Z k h I) (100000*Z+B)) || rescue r Z k h I (r+Z-(k+h+1)) pay) : False := by
  have finalCase {L n : ℕ} (ne : B ≠ 0)
      (c : Gem.cover (r-1) k h L n (full r Z k h I) (100000*Z+B))
      (fl : ∀ i ∈ high D Y,L ≤ (Pool.holes (fromGraph N) (low D Y) i).card)
      (fu : ∀ i ∈ high D Y,(Pool.holes (fromGraph N) (low D Y) i).card ≤ n) : False := by
    obtain ⟨hp,hb,LN,hk,good⟩ := cover_ok c
    have lr := field.t
    have n := field.size
    have v : 1 ≤ r := by omega
    have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
    have sub : (low D Y).card ≤ r-1 := by omega
    have p : 0 < unit (100000*Z+B) := by unfold unit; positivity
    have cc := paid
    apply stop B _ (rateB ne)
    apply Prize.weaken (p:= unit (100000*Z+B)*(unit (100000*Z+B)-k/4)+
      2*((k:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ))) _ (Pine.raised_bound _ _ _ hk)
    rw [← field.mid] at money ⊢
    apply Pine.wideBatch field.m pd ud dr _ _ (Nat.cast_le.mpr sub) nw p money
      (Nat.cast_nonneg L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (fl i hi))
      (fun i hi => Nat.cast_le.mpr (fu i hi)) (M:=↑(full r Z k h I)) _ _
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
    · exact small.not_ge (s.budget field.m field.isolated field.size paid).1
    · have g := s.few field.m field.few field.ny v
      rw [field.mid,field.high] at g
      exact f.not_ge g
    · exact lt.not_ge (rigid_ok s field.m field.isolated field.size paid reg)
    · exact finalCase ne c (s.lower) (s.upper field.m field.isolated field.size)
    exact rescue_ok pd ud rate field paid lower nw stop nz (s.upper field.m field.isolated field.size) aid
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at run
  have top : ∀ i ∈ high D Y,loadAt D (fromGraph N) Y i ≤ r+Z-(k+h+1) := by
    have a := (start field.m).upper field.m field.isolated field.size
    intro i hi
    refine (a i hi).trans ?_
    by_cases z : (high D Y).card=0 <;> simp [origin,z]
  rcases run with (run|⟨ne,ok⟩)|aid
  case inr => exact rescue_ok pd ud rate field paid lower nw stop nz top aid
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
        (full r Z k h I) (100000*Z+B)) || rescue r Z k h I (r+Z-(k+h+1)) pay)
def ballot (r Z H U A d I : ℕ) (pay : Gate) (data : List (List (ℕ × ℕ × ℕ × ℕ))) : Bool :=
  decide (A ≤ U ∧ U ≤ 200000) && pay A (Pine.gross r Z U A) &&
    (List.range (4*Z+8)).all fun k =>
      decide (k=1) || (List.range (2*Z+4)).all fun h =>
        ban r Z k h || decide (k+h < Z+2 ∨ 4*Z+8 ≤ k+2*h ∨ (h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) ∨
          (0 < I ∧ 2*I ≤ k*(r+1-(Z+k+h)))) ||
          plan r Z H U d k h I pay ((data.getD k []).getD h (0,0,0,0))
def Trial (r Z H I : ℕ) (pay : Gate) :=
  ∃ U A d data, ballot r Z H U A d I pay data
lemma trial [Fintype V] [Fintype W] (m : Balanced D (fromGraph N) Y)
    (M : Core N r X a) (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (isolated : ∃ i ∈ Y,D.pay i=0) (f : Few N Y r H) (nz : 0 < Z) (za : Z*a < r)
    (wc : Local N X Y r Z I) (sv : Survey N X Y r Z a)
    (stop : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    (ok : Trial r Z H I pay)
    (enough : Z+2 ≤ (mid D Y).card+(high D Y).card) : False := by
  obtain ⟨U,A₀,d,data,ok⟩ := ok
  rw [ballot,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨uu,base_ok⟩,all⟩ := ok
  have lim : D.total < unit (100000*Z+U) := by
    by_contra! l
    exact stop A₀ _ base_ok (Pine.reservoir m M s ny mi pd ud nz uu.1 l)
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
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at c
  have a₀ : ¬(h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) :=
    fun x => x.2.not_ge (Pine.isolated_cost m M s ny nz za x.1)
  have q₀ := limit m M s mi ny rfl rfl wc
  have nb : ban r Z k h ≠ true := fun t => avoid m M s ny mi rfl rfl sv t
  have g := c.resolve_left (not_or.mpr ⟨nb,not_or.mpr ⟨enough.not_gt,not_or.mpr ⟨kh.not_ge,not_or.mpr ⟨a₀,q₀⟩⟩⟩⟩)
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
  exact complete pd ud rate field (full_ok m M s ny mi field wc) (Pine.middle m M s ny mi k h rfl rfl)
    (fun i hi => guard m M s ny rfl rfl mi wc i (mem_filter.mp hi).1 (mem_filter.mp hi).2.le)
    ((excess_nn mi).mono s) stop nz (B:=B) (fun z => gb.resolve_left z) l' d (start m) gw
theorem first_cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (ok : Trial r Z H I pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    Local N X (block N X x) r Z I → Survey N X (block N X x) r Z a → ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I ∧
      ∃ j ∈ C,(block N X j).card=r+Z ∧ Local N X (block N X j) r Z I := by
  intro wc sv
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
      (fun A s => P.few A (s.trans sub)) P.nz za wc sv (P.stop x hx ny) ok large).elim
  refine ⟨low D Y,⟨(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩,?_,x,mem_filter.mpr ⟨v,by linarith⟩,ny,wc⟩
  exact wc.imp_right ((sum_le_sum_of_subset_of_nonneg (show low D Y ⊆ Y from filter_subset ..)
    (fun i hi _ => excess_nn P.mi i (sub hi))).trans_lt ·)
lemma first_clump [Fintype V] (lo : 6 ≤ a) (which : Z=2 → I=0) (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (pa : Z+3 ≤ a) (ok : Trial r Z H I pay) (ch : choice r Z I)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I ∧
      ∃ j ∈ C,(block N X j).card=r+Z ∧ Local N X (block N X j) r Z I := by
  by_cases go : scout r Z a
  · obtain ⟨rfl,g⟩ := go
    obtain ⟨i,hi,e,b⟩ := select_low P.core lo za g P.mi
    exact first_cluster P za ok hi e (Or.inl (which rfl)) b
  rw [choice,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ch
  rcases ch with u|v
  · exact first_cluster P za ok hx ny (Or.inl u) (fun z => (go z).elim)
  have ar := P.core.hi
  have t := v a (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at t
  obtain ⟨i,hi,j,l⟩ := select P.core P.mi
    ((t.resolve_left pa.not_gt).resolve_left za.not_ge)
  exact first_cluster P za ok hi j l (fun z => (go z).elim)
def enough (r Z H : ℕ) :=
  decide (H ≤ 3) || (decide (1 ≤ H) && (List.range (r/Z+1)).all fun a =>
    decide (a < 6 ∨ a < Z+3 ∨ r ≤ Z*a ∨ (H ≤ 4 ∧ 2*a+3 < r)) || Bloom.omitAt r Z a (H-1))
lemma enough_ok [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (lo : 6 ≤ a) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (f : enough r Z H) : Few N X r H := by
  simp only [enough,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at f
  rcases f with q|⟨p,v⟩
  · intro Y s t
    have e := M.three17 hr Y s t
    omega
  have u : a ≤ r/Z := (Nat.le_div_iff_mul_le nz).mpr (by rw [mul_comm];exact za.le)
  rcases v a (List.mem_range.mpr (by omega)) with c|c
  · intro Y s t
    have e := M.four_missing (by omega) Y s t
    omega
  have w := Bloom.few M mi c
  rwa [Nat.sub_add_cancel p] at w
open Maple Larch
def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H I : ℕ, enough r Z H ∧ Trial r Z H I pay ∧ Willow.choice r Z I ∧ (Z=2 → I=0) ∧
    (∀ S T d E, Economy r Z I H S T d E → Support r Z H I S d E pay →
      Offer r Z H S d E pay)
theorem run [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z)
    (set : ∀ H, Few N X r H → Pivot N X r Z H a δ pay)
    (ok : Plan r Z pay) : False := by
  obtain ⟨H,I,f,v,g,h,c⟩ := ok
  have lo : 6 ≤ a := by
    have := M.lo
    by_contra! b
    obtain rfl : a=5 := by omega
    exact no_five_core M (by omega)
  have P := set H (enough_ok M hr lo nz za pa mi f)
  obtain ⟨C,h,l,wc⟩ := first_clump lo h P za pa v g hx ny
  obtain ⟨Y,F,i,S,T,d,E,o,s,hi,di,w,b,t,y,e,_⟩ := Larch.gather P h l wc hr za pa
  exact c S T d E e y P o.toOrbit s hi di w b t
theorem nine {S E : ℕ} (b : Support 20 3 H I S 9 E pay) (u0 : 9 ≤ E) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  have q := B.near (by decide) u0
  obtain ⟨h,l⟩ := mem_sdiff.mp q.out
  exact Juniper.twentyNine B.P.core B.za B.pa (insert_subset_iff.mpr ⟨h,q.sub⟩)
    ((card_insert_of_notMem l).trans q.n) q.small q.mi (q.inner B.P.core)
end Sumac
end
end Packet617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
namespace Home
open Advanced Certificate
def dHome : Window := ⟨19,6,4,0,13,7,17,6⟩
def gHome : Grid := ⟨9,6,5,5⟩
def cHome_0 : Chart := ⟨⟨4,1,1,1⟩, 0x5d144450e42e08814000001945a13c430e02d084140240000000138420d82d084140240000000000000000000000000010000000000000000000000000000000000000000000000000000000000000e400088000000000000000430e02c070110000000000138420d82a07011024000000000000000000001102401000001243d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000270641102400000000000000000000110240100000000000cc250640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def cHome_1 : Chart := ⟨⟨5,4,0,1⟩, 0x7b1a453000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000004f0000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c010000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000003c01⟩
def sheetsHome : List Chart := [cHome_0, cHome_1]
def chartRow (c : Chart) (b : ℕ) : Bool :=
  every (dHome.u+1) fun e =>
  every gHome.tmax fun x =>
  every gHome.ulen fun y =>
    let T := 1+x
    let U := gHome.ustart+y
    let n := rawValue dHome gHome c b e T U
    if n = 0 then true else Advanced.checkLine dHome c.L b e T U (n-1)
lemma rows_succ {f : ℕ → Bool} {n : ℕ} (a : every n f = true) (t : f n = true) :
    every (n+1) f = true := by
  change (f n && every n f) = true
  exact Bool.and_eq_true_iff.mpr ⟨t, a⟩
lemma rows_ten (c : Chart)
    (h0 : chartRow c 0 = true)
    (h1 : chartRow c 1 = true)
    (h2 : chartRow c 2 = true)
    (h3 : chartRow c 3 = true)
    (h4 : chartRow c 4 = true)
    (h5 : chartRow c 5 = true)
    (h6 : chartRow c 6 = true)
    (h7 : chartRow c 7 = true)
    (h8 : chartRow c 8 = true)
    (h9 : chartRow c 9 = true) :
    Advanced.checkChart dHome gHome c = true := by
  change every 10 (chartRow c) = true
  have e0 : every 0 (chartRow c) = true := rfl
  have e1 := rows_succ e0 h0
  have e2 := rows_succ e1 h1
  have e3 := rows_succ e2 h2
  have e4 := rows_succ e3 h3
  have e5 := rows_succ e4 h4
  have e6 := rows_succ e5 h5
  have e7 := rows_succ e6 h6
  have e8 := rows_succ e7 h7
  have e9 := rows_succ e8 h8
  exact rows_succ e9 h9
theorem home_0_0 : chartRow cHome_0 0 = true := by decide +kernel
theorem home_0_1 : chartRow cHome_0 1 = true := by decide +kernel
theorem home_0_2 : chartRow cHome_0 2 = true := by decide +kernel
theorem home_0_3 : chartRow cHome_0 3 = true := by decide +kernel
theorem home_0_4 : chartRow cHome_0 4 = true := by decide +kernel
theorem home_0_5 : chartRow cHome_0 5 = true := by decide +kernel
theorem home_0_6 : chartRow cHome_0 6 = true := by decide +kernel
theorem home_0_7 : chartRow cHome_0 7 = true := by decide +kernel
theorem home_0_8 : chartRow cHome_0 8 = true := by decide +kernel
theorem home_0_9 : chartRow cHome_0 9 = true := by decide +kernel
lemma sheet_0 : Advanced.checkChart dHome gHome cHome_0 = true :=
  rows_ten _ home_0_0 home_0_1 home_0_2 home_0_3 home_0_4
    home_0_5 home_0_6 home_0_7 home_0_8 home_0_9
theorem home_1_0 : chartRow cHome_1 0 = true := by decide +kernel
theorem home_1_1 : chartRow cHome_1 1 = true := by decide +kernel
theorem home_1_2 : chartRow cHome_1 2 = true := by decide +kernel
theorem home_1_3 : chartRow cHome_1 3 = true := by decide +kernel
theorem home_1_4 : chartRow cHome_1 4 = true := by decide +kernel
theorem home_1_5 : chartRow cHome_1 5 = true := by decide +kernel
theorem home_1_6 : chartRow cHome_1 6 = true := by decide +kernel
theorem home_1_7 : chartRow cHome_1 7 = true := by decide +kernel
theorem home_1_8 : chartRow cHome_1 8 = true := by decide +kernel
theorem home_1_9 : chartRow cHome_1 9 = true := by decide +kernel
lemma sheet_1 : Advanced.checkChart dHome gHome cHome_1 = true :=
  rows_ten _ home_1_0 home_1_1 home_1_2 home_1_3 home_1_4
    home_1_5 home_1_6 home_1_7 home_1_8 home_1_9
theorem charts : sheetsHome.all (Advanced.checkChart dHome gHome) = true := by
  simp only [sheetsHome, List.all_cons, sheet_0, sheet_1]
  rfl
theorem list : Advanced.allProfiles dHome gHome sheetsHome (eBudget dHome) = true := by decide +kernel
theorem nineteen (M : Core G 19 X a) (za : 3*a < 19) (pa : 6 ≤ a)
    (mi : ∀ i ∈ X,19+3 ≤ deg G X i+1) : False := by
  obtain rfl : a=6 := by omega
  have n : X.card=115 := M.n
  have f := M.four_missing (by decide)
  have m := M.pay
  have p : PairBound G X 76 := M.cap.pair_bound (M.strict (b:=4) (by decide))
  have low : ∀ i ∈ X,21 ≤ deg G X i := fun i hi => by have := mi _ hi;omega
  obtain ⟨I,sz,ec⟩ := econ_exists (u:=0) low M.cap
    (layers_avail low (M.strict (b:=5) (by decide)) (by omega))
  obtain ⟨F,h⟩ := realize_pick dHome M.pal M.cl f (by decide) p
    n (show mass G X ≤ 21*X.card+17 by omega) (by decide) (by simp [dHome,n])
    (by decide) (by decide) sz ec
  exact automatic (by decide) charts list (h.hard f M.cap
    (by intro e; exact absurd e (by decide)) (by intro e; exact absurd e (by decide)))
end Home
end
end Local617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Hatch
open Gem Maple Ash
variable {Z : ℕ}
def scale := 0x186a0
def price (r Z A c k : ℕ) : Bool :=
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  decide (1000*X+0x5fa*T ≤ 0x402*L ∧
    scale*(X*(0x4f6*r*L+454*r*X)+T*((0x7d0*r+0x410)*L+890*r*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2))
def gate (r Z : ℕ) : Gate := fun A E => price r Z A 0x61a80 E
lemma test17z1 : Sumac.Trial 17 1 3 0 (gate 17 1) := by
  refine ⟨0x182b8,0x12430,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd66d,0xb13e,0xa907,0),(0x9858,0x6793,0x5d1e,0),(0x6896,0x2f95,0x23a7,0)],
    [],
    [(0,0,0,0),(0xf52e,0xf4b4,0xf4b3,0),(0xd304,0xafae,0xa85b,0),(0x9873,0x6aef,0x61be,0),(0x6bd9,0x3722,0x2cb7,0)],
    [(0xddd8,0xdd0f,0xdd0e,0),(0xe297,0xd4d0,0xd200,0),(0xb442,0x8ce8,0x851d,0),(0x8274,0x530e,0x49e0,0),(0x5dd9,0x28e9,0x1ed6,0)],
    [(0xcd3a,0xcc1f,0xcc1d,0),(0xd2c7,0xb1e1,0xab7e,0),(0x9b90,0x71b9,0x69c9,0),(0x7202,0x41e6,0x38f0,0)],
    [(0xbff6,0xbe88,0xbe85,0),(0xb743,0x9339,0x8c89,0),(0x8895,0x5d82,0x55aa,0),(0x66e4,0x3709,0x2e73,0)],
    [(0xb5ef,0xb1e5,0xb128,0),(0xa1a6,0x7bd1,0x7516,0),(0x7b10,0x4fc9,0x4835,0)],
    [(0xaf0d,0x9a6f,0x96d8,0),(0x91a4,0x6b1e,0x648b,0),(0x72d0,0x4831,0x4102,0)],
    [(0xaab3,0x8919,0x8384,0),(0x8705,0x60b9,0x5a71,0)],
    [(0x9da2,0x7bcd,0x7669,0),(0x81a1,0x5c53,0x5670,0)],
    [(0x95e7,0x74a6,0x6f90,0)],
    [(0x9362,0x7364,0x6eb1,0)]],?_⟩
  decide +kernel
lemma test17z2 : Sumac.Trial 17 2 4 0 (gate 17 2) := by
  refine ⟨0x23668,0x11f1c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x107d2,0xd463,0xcb0d,0),(0xd8ae,0x9eb1,0x9458,0),(0xb7f9,0x79b0,0x6eb6,0),(0xa4b9,0x6402,0x58b0,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xfb84,0xfa7a,0xfa79,0),(0xfc2d,0xcbbd,0xc3a4,0),(0xd0fc,0x9b1b,0x9238,0),(0xb3da,0x7a7c,0x711d,0),(0xa3ef,0x68b8,0x5f1b,0)],
    [(0,0,0,0),(0xe5d0,0xe437,0xe434,0),(0xeac9,0xe036,0xde7d,0),(0xe141,0xafd8,0xa7fa,0),(0xbf08,0x89a0,0x8136,0),(0xaa43,0x7286,0x69cd,0),(0xa25b,0x69c0,0x60eb,0)],
    [(0,0,0,0),(0xd717,0xd4ee,0xd4e9,0xe5f7),(0xdda3,0xc3e4,0xbfea,0xecb9),(0xcca9,0x9b62,0x93e7,0),(0xb2f8,0x7ee4,0x770b,0),(0xa64d,0x70e1,0x68dd,0)],
    [(0,0,0,0),(0xcbd5,0xc91c,0xc915,0xde0a),(0xd3ee,0xae7f,0xa904,0),(0xbe14,0x8dd1,0x86d3,0),(0xac99,0x7a8d,0x7355,0),(0xa7de,0x7558,0x6e12,0)],
    [(0,0,0,0),(0,0,0,0),(0xcb9f,0x9f4e,0x9925,0),(0xb543,0x86be,0x804f,0),(0xabca,0x7c5b,0x75d0,0)],
    [(0,0,0,0),(0xbf4c,0xaf9f,0xad84,0),(0xc051,0x9575,0x8fc8,0),(0xb20f,0x85e2,0x800d,0),(0xb07c,0x842a,0x7e50,0)],
    [(0,0,0,0),(0xbde0,0xa4b3,0xa17f,0),(0xbab1,0x91e7,0x8cc3,0),(0xb461,0x8b0a,0x85d6,0)],
    [(0,0,0,0),(0xbf9f,0x9faf,0x9bd7,0),(0xbaa1,0x9469,0x8fd4,0),(0xbc35,0x961e,0x918d,0)],
    [(0xb4c7,0xadf2,0xad28,0),(0xc33d,0xa040,0x9c45,0),(0xc014,0x9cd8,0x98d6,0)],
    [(0xbb3a,0xac84,0xaaea,0),(0xc64f,0xa60c,0xa293,0),(0xcb0e,0xab24,0xa7b5,0)],
    [(0xc4cf,0xb0af,0xaea1,0),(0xcee7,0xb1b2,0xaebc,0)],
    [(0xd190,0xba60,0xb82a,0),(0xdd11,0xc32b,0xc0b5,0)],
    [(0xe0e1,0xc987,0xc774,0)],
    [(0xf248,0xde27,0xdc7e,0)]],?_⟩
  decide +kernel
lemma test18z1 : Sumac.Trial 18 1 3 0 (gate 18 1) := by
  refine ⟨0x14c08,0x122a0,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xcc63,0xb20c,0xac86,0),(0x9076,0x6b15,0x6378,0),(0x613b,0x33c6,0x2abc,0)],
    [],
    [(0,0,0,0),(0xf555,0xf50e,0xf50d,0),(0xca1a,0xb0f0,0xabf7,0),(0x913d,0x6e40,0x6783,0),(0x64c6,0x3aa0,0x32ae,0)],
    [(0xdf41,0xdec2,0xdec2,0),(0xe371,0xd6ad,0xd431,0),(0xacb5,0x8f57,0x89c6,0),(0x7b98,0x564c,0x4f63,0),(0x563b,0x2b45,0x2374,0)],
    [(0xcf1c,0xce62,0xce61,0),(0xca97,0xb31a,0xaebc,0),(0x94a8,0x746e,0x6e91,0),(0x6ade,0x444f,0x3d6d,0)],
    [(0xc1f2,0xc0fa,0xc0f8,0),(0xb008,0x951a,0x904c,0),(0x81aa,0x5fb3,0x59c2,0),(0x5edc,0x37eb,0x3136,0)],
    [(0xb7a9,0xb485,0xb3f8,0),(0x9ab1,0x7d83,0x7883,0),(0x7383,0x50bf,0x4ae2,0)],
    [(0xb02b,0x9cd7,0x9998,0),(0x8a50,0x6be4,0x66e0,0),(0x6a05,0x473f,0x4197,0)],
    [(0xa355,0x896b,0x853e,0),(0x7eb4,0x5fe1,0x5afc,0)],
    [(0x958a,0x7acd,0x76a9,0),(0x77ba,0x5936,0x5489,0)],
    [(0x8c78,0x71ab,0x6dac,0)],
    [(0x8802,0x6dc7,0x6a03,0)]],?_⟩
  decide +kernel
lemma test18z2 : Sumac.Trial 18 2 4 0 (gate 18 2) := by
  refine ⟨0x1c908,0x11f80,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xf238,0xce37,0xc7ee,0),(0xc3ab,0x98f3,0x919f,0),(0xa1bf,0x7263,0x6a60,0),(0x8b96,0x5952,0x50e6,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf8cd,0xf826,0xf825,0),(0xe9a7,0xc73d,0xc1a9,0),(0xbe7b,0x9659,0x8ff1,0),(0x9fa3,0x739e,0x6cac,0),(0x8c5c,0x5e00,0x56bc,0)],
    [(0,0,0,0),(0xe434,0xe32b,0xe329,0),(0xe890,0xde73,0xdcda,0),(0xd02b,0xabe3,0xa645,0),(0xacd5,0x842f,0x7df7,0),(0x954c,0x69dc,0x6345,0),(0x8900,0x5c24,0x555d,0)],
    [(0,0,0,0),(0xd5bc,0xd44e,0xd44b,0xe337),(0xdb79,0xc28f,0xbed0,0),(0xbc2f,0x970e,0x918e,0),(0xa050,0x77f4,0x7207,0),(0x8fda,0x65a5,0x5f7c,0)],
    [(0,0,0,0),(0xca52,0xc87e,0xc87a,0xdace),(0xcdbf,0xac43,0xa777,0),(0xad70,0x884c,0x8307,0),(0x98c2,0x715a,0x6bcc,0),(0x8f35,0x66c8,0x611a,0)],
    [(0,0,0,0),(0xc1de,0xbf75,0xbf1f,0xd558),(0xbcb6,0x9ae7,0x9646,0),(0xa3bb,0x7f44,0x7a4f,0),(0x960a,0x7029,0x6b08,0)],
    [(0,0,0,0),(0xbc4c,0xad74,0xab7c,0),(0xb0cf,0x8f66,0x8b06,0),(0x9eeb,0x7bb7,0x7721,0),(0x9819,0x7439,0x6f8e,0)],
    [(0,0,0,0),(0xb98e,0xa0f4,0x9dd9,0),(0xa9de,0x8974,0x8565,0),(0x9eea,0x7d77,0x7949,0)],
    [(0,0,0,0),(0xb6e9,0x9962,0x95d6,0),(0xa7c7,0x88de,0x852b,0),(0xa3ae,0x8466,0x80a8,0)],
    [(0xaea3,0xa8d2,0xa826,0),(0xb2b5,0x966f,0x9332,0),(0xaa7b,0x8d7f,0x8a2e,0)],
    [(0xb2d3,0xa4c2,0xa337,0),(0xb356,0x98bd,0x95d7,0),(0xb1f7,0x9742,0x9458,0)],
    [(0xb9be,0xa5aa,0xa393,0),(0xb8c2,0xa033,0x9da7,0)],
    [(0xc19c,0xab47,0xa915,0),(0xc2fd,0xacc2,0xaa92,0)],
    [(0xc9c6,0xb587,0xb3a6,0)],
    [(0xd6c9,0xc4dc,0xc34b,0)]],?_⟩
  decide +kernel
lemma test19z1 : Sumac.Trial 19 1 3 0 (gate 19 1) := by
  refine ⟨0x14c08,0x120ac,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xce1c,0xb561,0xb073,0),(0x93d6,0x70d8,0x6a0f,0),(0x64fa,0x3a4e,0x323a,0)],
    [],
    [(0,0,0,0),(0xf5ce,0xf58f,0xf58f,0),(0xcc11,0xb45f,0xafe7,0),(0x9484,0x739b,0x6d8d,0),(0x6822,0x4059,0x392f,0)],
    [(0xe0e4,0xe074,0xe074,0),(0xe49f,0xd8a2,0xd667,0),(0xaf6a,0x93ba,0x8eb5,0),(0x7ed4,0x5b96,0x5556,0),(0x58d9,0x300e,0x28f5,0)],
    [(0xd142,0xd09f,0xd09e,0),(0xcc7e,0xb643,0xb24c,0),(0x978d,0x790d,0x73bb,0),(0x6d90,0x48eb,0x42a5,0)],
    [(0xc44a,0xc36f,0xc36e,0),(0xb25f,0x98cf,0x946d,0),(0x843d,0x63e8,0x5e79,0),(0x608c,0x3b48,0x351e,0)],
    [(0xb9e5,0xb751,0xb6e1,0),(0x9cee,0x8117,0x7c7f,0),(0x7546,0x53f4,0x4e8c,0)],
    [(0xb201,0x9f9b,0x9ca0,0),(0x8bf3,0x6eba,0x6a14,0),(0x6a81,0x48e7,0x43a2,0)],
    [(0xa4a3,0x8ba8,0x87c4,0),(0x7f44,0x6168,0x5cd3,0)],
    [(0x95f8,0x7bfc,0x7816,0),(0x76bd,0x58e5,0x5478,0)],
    [(0x8b8d,0x713f,0x6d70,0)],
    [(0x8544,0x6b39,0x6795,0)]],?_⟩
  decide +kernel
lemma test19z2 : Sumac.Trial 19 2 4 0 (gate 19 2) := by
  refine ⟨0x14c08,0x11f1c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xdbb2,0xc928,0xc60a,0),(0xae09,0x949b,0x9068,0),(0x8b82,0x6d21,0x6830,0),(0x735d,0x51a8,0x4c3c,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf6d2,0xf68f,0xf68f,0),(0xd5af,0xc386,0xc0ab,0),(0xaaf0,0x92ca,0x8f0e,0),(0x8b16,0x6eaf,0x6a59,0),(0x7573,0x5643,0x518b,0)],
    [(0,0,0,0),(0xe32a,0xe2b3,0xe2b2,0xeccd),(0xe705,0xdd7f,0xdc0a,0),(0xbd99,0xa8cc,0xa5aa,0),(0x99c0,0x803b,0x7c70,0),(0x8058,0x639c,0x5f62,0),(0x70d8,0x5234,0x4db9,0)],
    [(0,0,0,0),(0xd4f0,0xd440,0xd43f,0xe16f),(0xd24b,0xc0f9,0xbe70,0),(0xaa57,0x93d6,0x9095,0),(0x8d14,0x72f0,0x6f33,0),(0x79e6,0x5d74,0x596a,0)],
    [(0,0,0,0),(0xc96f,0xc883,0xc881,0xd8b4),(0xbce4,0xa987,0xa6d0,0),(0x9baf,0x8444,0x8104,0),(0x84c3,0x6aa5,0x670c,0),(0x77a8,0x5c09,0x5840,0)],
    [(0,0,0,0),(0xc091,0xbf0e,0xbed9,0xd296),(0xac33,0x979e,0x94d9,0),(0x9175,0x79cb,0x76a3,0),(0x80b2,0x6727,0x63c3,0)],
    [(0,0,0,0),(0xba44,0xac75,0xaaa8,0),(0xa006,0x8aeb,0x8831,0),(0x8b8a,0x7432,0x7133,0),(0x80d0,0x6851,0x6530,0)],
    [(0,0,0,0),(0xb07d,0x9e0a,0x9bbd,0),(0x9837,0x832c,0x8091,0),(0x89d7,0x734e,0x7086,0)],
    [(0,0,0,0),(0xa6c0,0x941b,0x91e1,0),(0x94ad,0x8033,0x7dc4,0),(0x8c50,0x7702,0x747b,0)],
    [(0xaa26,0xa583,0xa4fa,0),(0xa157,0x8f04,0x8ceb,0),(0x9557,0x81dc,0x7fa3,0)],
    [(0xac85,0x9f66,0x9df4,0),(0xa02c,0x8e9c,0x8caf,0),(0x9a2e,0x8811,0x8615,0)],
    [(0xacd6,0x9d43,0x9ba1,0),(0xa335,0x92c8,0x910f,0)],
    [(0xae0c,0x9f62,0x9dea,0),(0xaa6f,0x9b77,0x99f7,0)],
    [(0xb378,0xa608,0xa4c0,0)],
    [(0xbd1c,0xb12d,0xb018,0)]],?_⟩
  decide +kernel
lemma test20z1 : Sumac.Trial 20 1 3 0 (gate 20 1) := by
  refine ⟨0x14c08,0x11f1c,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xcfe5,0xb8a0,0xb434,0),(0x973c,0x7669,0x7056,0),(0x68e9,0x40cb,0x398b,0)],
    [],
    [(0,0,0,0),(0xf661,0xf629,0xf629,0),(0xce0d,0xb7b4,0xb3ab,0),(0x97d5,0x78d6,0x7360,0),(0x6bbb,0x4627,0x3fac,0)],
    [(0xe281,0xe21e,0xe21e,0),(0xe5da,0xda94,0xd892,0),(0xb224,0x9801,0x9377,0),(0x8238,0x60e5,0x5b3b,0),(0x5bed,0x3533,0x2ebd,0)],
    [(0xd35d,0xd2cd,0xd2cc,0),(0xce6d,0xb95c,0xb5c1,0xde33),(0x9a8d,0x7daa,0x78d3,0),(0x709b,0x4dc9,0x4810,0)],
    [(0xc69e,0xc5dc,0xc5db,0),(0xb4c9,0x9c83,0x9882,0),(0x8712,0x684f,0x6355,0),(0x62d7,0x3f39,0x398e,0)],
    [(0xbc30,0xba22,0xb9cc,0),(0x9f5f,0x84d3,0x809a,0),(0x7787,0x57a3,0x52a6,0)],
    [(0xb404,0xa286,0x9fc9,0),(0x8dff,0x71f8,0x6da9,0),(0x6bc9,0x4b68,0x4682,0)],
    [(0xa64a,0x8e43,0x8aa3,0),(0x8081,0x63ac,0x5f64,0)],
    [(0x96ff,0x7dd5,0x7a2b,0),(0x76c6,0x59ba,0x558e,0)],
    [(0x8b8a,0x71dc,0x6e40,0)],
    [(0x83d3,0x6a29,0x66ab,0)]],?_⟩
  decide +kernel
lemma test20z2 : Sumac.Trial 20 2 4 0 (gate 20 2) := by
  refine ⟨0x14c08,0x11bfc,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xda8d,0xc885,0xc59b,0),(0xad4e,0x94b3,0x90cb,0),(0x8a17,0x6c9f,0x6804,0),(0x703f,0x4f5a,0x4a46,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf5bf,0xf582,0xf582,0),(0xd531,0xc389,0xc0da,0),(0xaa8a,0x9318,0x8f98,0),(0x89b8,0x6e08,0x69f3,0),(0x721f,0x537f,0x4f07,0)],
    [(0,0,0,0),(0xe30e,0xe2a3,0xe2a3,0xeba4),(0xe67f,0xdd31,0xdbcf,0),(0xbd6f,0xa934,0xa640,0),(0x98fe,0x801a,0x7c85,0),(0x7dfb,0x61c7,0x5dc3,0),(0x6be7,0x4d8c,0x4943,0)],
    [(0,0,0,0),(0xd536,0xd498,0xd497,0xe059),(0xd22a,0xc146,0xbede,0),(0xaa02,0x9409,0x90f3,0),(0x8b81,0x71d7,0x6e48,0),(0x761b,0x59f1,0x5611,0)],
    [(0,0,0,0),(0xc9cd,0xc8fa,0xc8f8,0xd76b),(0xbccd,0xa9dc,0xa745,0),(0x9ab9,0x83b6,0x809a,0),(0x81f0,0x6814,0x649e,0),(0x7200,0x565c,0x52af,0)],
    [(0,0,0,0),(0xc0c1,0xbf65,0xbf37,0xd0d0),(0xabac,0x976a,0x94c1,0),(0x8f6e,0x77fb,0x74ed,0),(0x7c30,0x62a2,0x5f54,0)],
    [(0,0,0,0),(0xba03,0xac6d,0xaab0,0),(0x9e9c,0x89aa,0x8704,0),(0x8801,0x70a3,0x6db4,0),(0x7a2f,0x615e,0x5e44,0)],
    [(0,0,0,0),(0xaf83,0x9d29,0x9ae9,0),(0x957a,0x8062,0x7dd1,0),(0x845e,0x6d86,0x6ac2,0)],
    [(0,0,0,0),(0xa4a2,0x91e6,0x8fb0,0),(0x902d,0x7b65,0x78f6,0),(0x8476,0x6e89,0x6bf9,0)],
    [(0xa853,0xa3b2,0xa32b,0),(0x9da4,0x8b00,0x88e3,0),(0x8ea6,0x7a93,0x784f,0)],
    [(0xa95e,0x9bfa,0x9a83,0),(0x9a77,0x8853,0x8659,0),(0x90d9,0x7dd5,0x7bc4,0)],
    [(0xa7ef,0x97c9,0x9618,0),(0x9b0b,0x89c2,0x87f3,0)],
    [(0xa6df,0x9761,0x95d2,0),(0x9f5d,0x8f3d,0x8d9e,0)],
    [(0xa993,0x9b0c,0x99a5,0)],
    [(0xb008,0xa2bb,0xa181,0)]],?_⟩
  decide +kernel
lemma test20z3 : Sumac.Trial 20 3 8 11 (gate 20 3) := by
  refine ⟨0x23280,0x11d28,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10cb7,0xe8de,0xe42f,0),(0xeae5,0xc38e,0xbe77,0),(0xd336,0xa983,0xa428,0),(0xc530,0x9a20,0x949f,0),(0xc08c,0x950a,0x8f7c,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xccb3,0xa5ec,0xa14f,0),(0xc11d,0x994e,0x9495,0),(0xbecf,0x96cb,0x920e,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xc1af,0x9bbb,0x9767,0)],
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
    [],
    [(0,0,0,0),(0,0,0,0),(0xf4e0,0xe620,0xe53e,0)],
    [(0,0,0,0),(0xf270,0xe51b,0xe45e,0)],
    [(0xf108,0xe5dd,0xe54b,0),(0x104b4,0xfa38,0xf9b1,0)],
    [(0x102ee,0xf91e,0xf8ab,0)],
    [(0x10132,0xf9c0,0xf971,0)]],?_⟩
  decide +kernel
lemma test21z1 : Sumac.Trial 21 1 3 0 (gate 21 1) := by
  refine ⟨0x14c08,0x11d8c,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd1b2,0xbbc2,0xb7c6,0),(0x9a9c,0x7bc1,0x764b,0),(0x6cec,0x4725,0x409c,0)],
    [],
    [(0,0,0,0),(0xf705,0xf6d3,0xf6d3,0),(0xd007,0xbae8,0xb741,0),(0x9b23,0x7de4,0x78f3,0),(0x6f76,0x4bed,0x460c,0)],
    [(0xe414,0xe3bc,0xe3bc,0),(0xe719,0xdc7e,0xdaad,0),(0xb4d8,0x9c23,0x9803,0),(0x85ad,0x6623,0x60fc,0),(0x5f4b,0x3a85,0x34a0,0)],
    [(0xd569,0xd4e8,0xd4e7,0),(0xd05a,0xbc5f,0xb915,0xdf34),(0x9d94,0x8233,0x7dc9,0),(0x73db,0x52c3,0x4d87,0)],
    [(0xc8e7,0xc83a,0xc839,0),(0xb739,0xa029,0x9c7f,0xd4db),(0x8a0d,0x6cc7,0x6837,0),(0x658a,0x4385,0x3e4e,0)],
    [(0xbe7e,0xbceb,0xbcac,0),(0xa1ed,0x889d,0x84ba,0),(0x7a1c,0x5b9c,0x5702,0)],
    [(0xb621,0xa582,0xa2ff,0),(0x904e,0x7573,0x7177,0),(0x6d9f,0x4e7b,0x49ed,0)],
    [(0xa82d,0x9117,0x8db8,0),(0x8237,0x6670,0x6271,0)],
    [(0x986f,0x8020,0x7cb1,0),(0x778d,0x5b60,0x5773,0)],
    [(0x8c31,0x7337,0x6fcd,0)],
    [(0x8358,0x6a31,0x66dc,0)]],?_⟩
  decide +kernel
lemma test21z2 : Sumac.Trial 21 2 4 0 (gate 21 2) := by
  refine ⟨0x14c08,0x119a4,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd9f4,0xc87a,0xc5c1,0),(0xad3f,0x9581,0x91e0,0),(0x89a5,0x6d28,0x68de,0),(0x6e8d,0x4e99,0x49da,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf511,0xf4db,0xf4da,0),(0xd524,0xc406,0xc182,0),(0xaac3,0x9412,0x90ca,0),(0x8950,0x6e6d,0x6a98,0),(0x703e,0x5255,0x4e1e,0)],
    [(0,0,0,0),(0xe33e,0xe2de,0xe2dd,0xeaf3),(0xe656,0xdd4a,0xdbfd,0),(0xbdc1,0xaa23,0xa75d,0),(0x9901,0x80d2,0x7d73,0),(0x7cd3,0x6148,0x5d7d,0),(0x68c1,0x4ae7,0x46d3,0)],
    [(0,0,0,0),(0xd5c4,0xd538,0xd537,0xdfc6),(0xd26b,0xc1ff,0xbfb9,0),(0xaa48,0x94e9,0x91ff,0),(0x8aec,0x71da,0x6e7a,0),(0x73d4,0x5823,0x5471,0)],
    [(0,0,0,0),(0xca7d,0xc9c0,0xc9bf,0xd6b9),(0xbd2f,0xaab9,0xa844,0),(0x9a90,0x8410,0x811b,0),(0x8063,0x66f4,0x63a5,0),(0x6e3e,0x52d6,0x4f4c,0)],
    [(0,0,0,0),(0xc157,0xc02b,0xc003,0xcfc3),(0xabc8,0x97f2,0x9566,0),(0x8e74,0x7760,0x7471,0),(0x794f,0x5ff7,0x5cc6,0)],
    [(0,0,0,0),(0xba46,0xacfd,0xab53,0xcae0),(0x9e0f,0x896b,0x86dd,0),(0x85da,0x6ea9,0x6bd0,0),(0x759c,0x5cc1,0x59b9,0)],
    [(0,0,0,0),(0xaf3c,0x9d1c,0x9aed,0),(0x93e6,0x7ef0,0x7c70,0),(0x80ac,0x69c7,0x6710,0)],
    [(0,0,0,0),(0xa37c,0x90d4,0x8eaa,0),(0x8d36,0x785b,0x75f4,0),(0x7edc,0x689f,0x6612,0)],
    [(0xa765,0xa2db,0xa258,0),(0x9b41,0x8882,0x8669,0),(0x89ed,0x758b,0x7346,0)],
    [(0xa75d,0x99e0,0x9869,0),(0x9679,0x8403,0x8205,0),(0x8a00,0x766a,0x744f,0)],
    [(0xa486,0x940a,0x9252,0),(0x9514,0x833d,0x8162,0)],
    [(0xa1a4,0x9199,0x8ffd,0),(0x970d,0x861d,0x846b,0)],
    [(0xa227,0x92d7,0x915d,0)],
    [(0xa608,0x97b6,0x9662,0)]],?_⟩
  decide +kernel
lemma test21z3 : Sumac.Trial 21 3 9 12 (gate 21 3) := by
  refine ⟨0x1b198,0x11d28,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xf8e4,0xe21c,0xdf31,0),(0xd6c5,0xbc3b,0xb8df,0),(0xbdb1,0xa07d,0x9cd2,0),(0xad37,0x8e4e,0x8a72,0),(0xa50b,0x854e,0x815a,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xb92a,0x9da9,0x9a70,0),(0xaad8,0x8df8,0x8a9a,0),(0xa4c0,0x874c,0x83df,0)],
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
    [],
    [],
    [],
    [],
    [(0,0,0,0),(0xea19,0xe06e,0xdfe2,0)],
    [(0xea90,0xe1bf,0xe149,0)],
    [(0xfbfa,0xf4a3,0xf449,0)]],?_⟩
  decide +kernel
lemma test22z1 : Sumac.Trial 22 1 3 0 (gate 22 1) := by
  refine ⟨0x14c08,0x11c60,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd37c,0xbec3,0xbb29,0),(0x9deb,0x80db,0x7bed,0),(0x70f0,0x4d4f,0x4766,0)],
    [],
    [(0,0,0,0),(0xf7b3,0xf786,0xf786,0),(0xd1f6,0xbdf9,0xbaa7,0),(0x9e62,0x82c1,0x7e44,0),(0x733c,0x5199,0x4c3f,0)],
    [(0xe59b,0xe54c,0xe54c,0),(0xe858,0xde59,0xdcb4,0),(0xb77e,0xa01a,0x9c59,0),(0x8924,0x6b42,0x668f,0),(0x62d6,0x3fe5,0x3a81,0)],
    [(0xd762,0xd6ef,0xd6ee,0),(0xd241,0xbf46,0xbc43,0xe048),(0xa098,0x869d,0x8294,0),(0x7739,0x57c0,0x52f5,0)],
    [(0xcb20,0xca85,0xca84,0),(0xb9a5,0xa3b7,0xa05a,0xd5fe),(0x8d1b,0x713c,0x6d0b,0),(0x6882,0x4805,0x4337,0)],
    [(0xc0c6,0xbfa5,0xbf79,0),(0xa489,0x8c64,0x88cf,0),(0x7ce5,0x5fbc,0x5b7c,0)],
    [(0xb84a,0xa880,0xa630,0),(0x92c8,0x7911,0x755f,0),(0x6fd9,0x51ed,0x4db1,0)],
    [(0xaa34,0x940c,0x90e9,0),(0x8442,0x6986,0x65cd,0)],
    [(0x9a2a,0x82b8,0x7f81,0),(0x78de,0x5d99,0x59ea,0)],
    [(0x8d51,0x7518,0x71e0,0)],
    [(0x8394,0x6b06,0x67db,0)]],?_⟩
  decide +kernel
lemma test22z2 : Sumac.Trial 22 2 4 0 (gate 22 2) := by
  refine ⟨0x14c08,0x1174c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd9c1,0xc8da,0xc650,0),(0xadae,0x96cf,0x9370,0),(0x89e9,0x6e6d,0x6a70,0),(0x6de8,0x4ef7,0x4a89,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf4b0,0xf47e,0xf47e,0),(0xd568,0xc4d8,0xc27d,0),(0xab6f,0x9583,0x9272,0),(0x899c,0x6f92,0x6bfb,0),(0x6f70,0x5257,0x4e60,0)],
    [(0,0,0,0),(0xe3a4,0xe34d,0xe34d,0xea9a),(0xe670,0xddad,0xdc74,0),(0xbe6c,0xab72,0xa8d7,0),(0x9993,0x8224,0x7ef9,0),(0x7c8f,0x61c3,0x5e2f,0),(0x66f3,0x49bc,0x45df,0)],
    [(0,0,0,0),(0xd687,0xd608,0xd607,0xdf93),(0xd2f2,0xc304,0xc0e0,0),(0xaaff,0x9643,0x9384,0),(0x8b10,0x72a9,0x6f78,0),(0x72b0,0x5797,0x5415,0)],
    [(0,0,0,0),(0xcb66,0xcabc,0xcabb,0xd677),(0xbde7,0xabf7,0xa9a4,0),(0x9afc,0x8510,0x8242,0),(0x7fc8,0x66e3,0x63bc,0),(0x6beb,0x50eb,0x4d87,0)],
    [(0,0,0,0),(0xc235,0xc13c,0xc11d,0xcf40),(0xac59,0x9900,0x9693,0),(0x8e43,0x77a6,0x74d9,0),(0x77a5,0x5eac,0x5b9b,0)],
    [(0,0,0,0),(0xbae8,0xadf8,0xac62,0xc9e8),(0x9e26,0x89e6,0x8773,0),(0x84bb,0x6ddb,0x6b1d,0),(0x7296,0x59e5,0x56f4,0)],
    [(0,0,0,0),(0xaf7a,0x9daa,0x9b8f,0),(0x9331,0x7e7e,0x7c12,0),(0x7e50,0x678d,0x64e9,0)],
    [(0,0,0,0),(0xa30f,0x909a,0x8e7f,0),(0x8b65,0x76a2,0x7449,0),(0x7af5,0x64a4,0x6221,0)],
    [(0xa722,0xa2be,0xa240,0),(0x99da,0x8728,0x8518,0),(0x86b1,0x7236,0x6ff8,0)],
    [(0xa639,0x98c3,0x9752,0),(0x93c8,0x8132,0x7f37,0),(0x850a,0x7123,0x6f07,0)],
    [(0xa23f,0x919c,0x8fe3,0),(0x90ca,0x7ea0,0x7cc1,0)],
    [(0x9de5,0x8d84,0x8be2,0),(0x90d8,0x7f5f,0x7da2,0)],
    [(0x9c9f,0x8cc7,0x8b40,0)],
    [(0x9e65,0x8f54,0x8def,0)]],?_⟩
  decide +kernel
lemma test22z3 : Sumac.Trial 22 3 10 13 (gate 22 3) := by
  refine ⟨0x14c08,0x11b34,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xe937,0xdd0e,0xdb88,0),(0xc700,0xb6e9,0xb4ea,0x11b56),(0xacec,0x99f0,0x979c,0x11b56),(0x9a95,0x859e,0x8310,0x11b56),(0x8fb0,0x7991,0x76e2,0x11b56)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xa9bb,0x97a8,0x9593,0),(0x9951,0x8596,0x8354,0),(0x9047,0x7ba7,0x794c,0)],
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
    [],
    [],
    [],
    [],
    [],
    [],
    [(0xe343,0xde17,0xddd0,0)]],?_⟩
  decide +kernel
lemma test23z1 : Sumac.Trial 23 1 3 0 (gate 23 1) := by
  refine ⟨0x14c08,0x11b98,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd53f,0xc1a2,0xbe5c,0),(0xa123,0x85b6,0x813e,0),(0x74ea,0x5341,0x4de4,0)],
    [],
    [(0,0,0,0),(0xf867,0xf83e,0xf83e,0),(0xd3da,0xc0e6,0xbdde,0),(0xa18e,0x8768,0x8351,0),(0x7700,0x571e,0x523c,0)],
    [(0xe714,0xe6cd,0xe6cd,0),(0xe993,0xe024,0xdea5,0),(0xba12,0xa3e5,0xa077,0),(0x8c91,0x7039,0x6bed,0),(0x6679,0x453f,0x404e,0)],
    [(0xd948,0xd8e0,0xd8df,0),(0xd41c,0xc20f,0xbf4c,0xe168),(0xa390,0x8ae2,0x8730,0),(0x7aa2,0x5cb0,0x5848,0)],
    [(0xcd47,0xccbb,0xccba,0),(0xbc07,0xa727,0xa40f,0xd734),(0x902e,0x75a1,0x71c5,0),(0x6ba4,0x4c9c,0x482e,0)],
    [(0xc304,0xc249,0xc22e,0),(0xa727,0x901d,0x8cce,0xceb4),(0x7fcf,0x63ed,0x5fff,0)],
    [(0xba76,0xab74,0xa954,0),(0x955b,0x7cbb,0x794d,0),(0x7257,0x559c,0x51ac,0)],
    [(0xac52,0x970e,0x9423,0),(0x8686,0x6cd1,0x6958,0)],
    [(0x9c17,0x857f,0x827d,0),(0x7a92,0x6039,0x5cc3,0)],
    [(0x8eca,0x7756,0x744e,0)],
    [(0x8458,0x6c70,0x6970,0)]],?_⟩
  decide +kernel
lemma test23z2 : Sumac.Trial 23 2 4 0 (gate 23 2) := by
  refine ⟨0x14c08,0x115bc,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd9dc,0xc988,0xc72a,0),(0xae79,0x9876,0x9553,0),(0x8ab2,0x7037,0x6c82,0),(0x6e0c,0x5025,0x4c03,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf488,0xf45b,0xf45b,0),(0xd5e8,0xc5e7,0xc3b2,0),(0xac6d,0x9747,0x9469,0),(0x8a6b,0x713f,0x6de3,0),(0x6f71,0x5335,0x4f7c,0)],
    [(0,0,0,0),(0xe431,0xe3e3,0xe3e2,0xea84),(0xe6bb,0xde45,0xdd1f,0),(0xbf57,0xad01,0xaa90,0),(0x9a8d,0x83e3,0x80e9,0),(0x7cf4,0x62f2,0x5f94,0),(0x6628,0x49ac,0x4605,0)],
    [(0,0,0,0),(0xd76d,0xd6fa,0xd6fa,0xdfa6),(0xd3aa,0xc43d,0xc238,0),(0xac06,0x97f3,0x955d,0),(0x8bbd,0x740c,0x7109,0),(0x7266,0x57f9,0x54a6,0)],
    [(0,0,0,0),(0xcc78,0xcbde,0xcbdd,0xd688),(0xbedd,0xad78,0xab45,0xdac8),(0x9bd4,0x8688,0x83e0,0),(0x7fe3,0x6799,0x649b,0),(0x6aad,0x5032,0x4cf6,0)],
    [(0,0,0,0),(0xc346,0xc283,0xc26b,0xcf22),(0xad40,0x9a6c,0x981f,0),(0x8ea6,0x7892,0x75e7,0),(0x76e9,0x5e68,0x5b79,0)],
    [(0,0,0,0),(0xbbce,0xaf3f,0xadbe,0xc971),(0x9eb5,0x8aea,0x8893,0),(0x8463,0x6dee,0x6b4c,0),(0x70be,0x585b,0x5586,0)],
    [(0,0,0,0),(0xb018,0x9ea7,0x9ca2,0xc572),(0x9322,0x7ec9,0x7c75,0),(0x7cfa,0x667b,0x63ed,0)],
    [(0,0,0,0),(0xa32d,0x9101,0x8ef8,0),(0x8a74,0x75e9,0x73a1,0),(0x785c,0x6222,0x5faf,0)],
    [(0xa75e,0xa329,0xa2b3,0),(0x9932,0x86aa,0x84a8,0),(0x8499,0x702d,0x6dfb,0)],
    [(0xa5bc,0x9866,0x96fc,0),(0x9216,0x7f85,0x7d92,0),(0x8188,0x6d82,0x6b6b,0)],
    [(0xa0d7,0x902e,0x8e7a,0),(0x8dca,0x7b7a,0x799e,0)],
    [(0x9b4b,0x8abe,0x891b,0),(0x8c45,0x7a78,0x78b7,0)],
    [(0x988d,0x885f,0x86d3,0)],
    [(0x9897,0x8902,0x8791,0)]],?_⟩
  decide +kernel
lemma test23z3 : Sumac.Trial 23 3 10 13 (gate 23 3) := by
  refine ⟨0x14c08,0x11814,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xe6b4,0xda85,0xd907,0x11812),(0xc450,0xb447,0xb257,0x11812),(0xa95b,0x9668,0x9424,0x11812),(0x9575,0x806b,0x7dec,0x11812),(0x8857,0x71f4,0x6f50,0x11812)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x9455,0x8073,0x7e39,0),(0x88e6,0x73e9,0x7192,0)]],?_⟩
  decide +kernel
lemma plan17z1 : Sumac.Plan 17 1 (gate 17 1) := by
    refine ⟨3,0,by decide +kernel,test17z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=15) (by omega) (by omega) (by omega) ⟨0x10914,0xc350,0x15fb,0x5ba,0x115d94,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x10553,0x6676,0x15891,0x131014,by decide +kernel⟩
lemma plan17z2 : Sumac.Plan 17 2 (gate 17 2) := by
    refine ⟨4,0,by decide +kernel,test17z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 11 ≤ d
    · exact afford (e:=0) (L:=11) (M:=33) (by omega) (by omega) (by omega) ⟨0x1133f,0x6a89,0x1a72,449,0x14712a,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 3
      · omega
      by_cases cost4 : E ≤ 6
      · have red := crop (m:=17) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        exact best (e:=4) (m:=5) (by omega) (by omega) ⟨0xff4a,0xf2af,0x5a90,0x4b05,0x2038e,0x1e6cab,⟨0x93f1,0xc63,0x2cc6,0x688,0x373a,394⟩,by decide +kernel⟩
      by_cases cost7 : E ≤ 10
      · have red := crop (m:=18) (n:=6) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=7) (m:=6) (by omega) (by omega) ⟨0xf514,0xe85f,0x5d9e,0x4a41,0x1f1a0,0x23c0ab,⟨0x9e41,0xa42,0x33ee,0x722,0x39ec,383⟩,by decide +kernel⟩
      exact spear (e:=11) (by omega) ⟨0xd67f,0x6f9c,0x2254f,0x2ea28d,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · omega
      by_cases cost5 : E ≤ 9
      · have red := crop (m:=18) (n:=7) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=5) (m:=7) (by omega) (by omega) ⟨0xfffb,0xd595,0x4e7f,0x3e6e,0x1a82a,0x200355,⟨0xb10b,0x99d,0x3826,0x6e2,0x3c2f,458⟩,by decide +kernel⟩
      exact best (e:=10) (m:=8) (by omega) (by omega) ⟨0xf63b,0xcd47,0x5103,0x3ded,0x19889,0x28efdf,⟨0xb959,0x888,0x3f62,0x728,0x3ddd,452⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · exact lone (e:=0) (m:=2) (l:=9) (by omega) (by omega) (by omega) ⟨0x10d7f,0x56cf,0x211e5,0x16de01,by decide +kernel⟩
      exact best (e:=6) (m:=9) (by omega) (by omega) ⟨0xfb9e,0xbc0e,0x457d,0x3586,0x13f38,0x21b986,⟨0xca92,0x83c,0x4585,0x729,0x416b,496⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 6
      · exact afford (e:=0) (L:=7) (M:=35) (by omega) (by omega) (by omega) ⟨0x1133f,0xa76a,0x1fbd,570,0x14712a,by decide +kernel⟩
      exact afford (e:=7) (L:=7) (M:=29) (by omega) (by omega) (by omega) ⟨0xf709,0xa76a,0x13d6,0x3f1,0x20729a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · exact afford (e:=0) (L:=8) (M:=34) (by omega) (by omega) (by omega) ⟨0x1133f,0x927c,0x1cda,490,0x14712a,by decide +kernel⟩
      exact afford (e:=8) (L:=8) (M:=29) (by omega) (by omega) (by omega) ⟨0xefd0,0x927c,0x13d6,662,0x2390ac,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · exact afford (e:=0) (L:=9) (M:=33) (by omega) (by omega) (by omega) ⟨0x1133f,0x8236,0x1a72,449,0x14712a,by decide +kernel⟩
      exact afford (e:=9) (L:=9) (M:=29) (by omega) (by omega) (by omega) ⟨0xe8b3,0x8236,0x13d6,677,0x26a6dd,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=32) (by omega) (by omega) (by omega) ⟨0x1133f,0x7530,0x186a,414,0x14712a,by decide +kernel⟩
      exact afford (e:=10) (L:=10) (M:=30) (by omega) (by omega) (by omega) ⟨0xe1b2,0x7530,0x1528,782,0x29b59b,by decide +kernel⟩
lemma plan18z1 : Sumac.Plan 18 1 (gate 18 1) := by
    refine ⟨3,0,by decide +kernel,test18z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=16) (by omega) (by omega) (by omega) ⟨0x107c1,0xc350,0x158a,0x4d7,0x127b05,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x10481,0x662a,0x158a3,0x142813,by decide +kernel⟩
lemma plan18z2 : Sumac.Plan 18 2 (gate 18 2) := by
    refine ⟨4,0,by decide +kernel,test18z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 10 ≤ d
    · exact afford (e:=0) (L:=10) (M:=31) (by omega) (by omega) (by omega) ⟨0x10e1b,0x7530,0x129b,790,0x15b37d,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 3
      · omega
      by_cases cost4 : E ≤ 11
      · have red := crop (m:=19) (n:=6) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=4) (m:=6) (by omega) (by omega) ⟨0xf9fa,0xef41,0x5ced,0x4a6d,0x205e6,0x203cda,⟨0x975f,0x9e1,0x2fb9,0x67b,0x35e8,337⟩,by decide +kernel⟩
      exact spear (e:=12) (by omega) ⟨0xd1e9,0x61a8,0x25889,0x339558,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · have red := crop (m:=18) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=6) (by omega) (by omega) ⟨0x10df1,0xe60a,0x4b8a,0x3f05,0x1d196,0x178801,⟨0xa096,0xabf,0x2d25,0x617,0x361a,346⟩,by decide +kernel⟩
      exact best (e:=8) (m:=8) (by omega) (by omega) ⟨0xfc6c,0xd4d9,0x5062,0x3e0d,0x1b4ea,0x277209,⟨0xb1c7,0x83d,0x39d2,0x64f,0x394d,395⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · have red := crop (m:=19) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x10c32,0xcb82,0x42fe,0x35f1,0x170f6,0x174693,⟨0xbb1e,0x8d2,0x3770,0x626,0x3b79,402⟩,by decide +kernel⟩
      exact afford (e:=10) (L:=6) (M:=31) (by omega) (by omega) (by omega) ⟨0xf0be,0xc350,0x12ec,0x415,0x241b13,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=19) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=7) (M:=32) (by omega) (by omega) (by omega) ⟨0x10e1b,0xa76a,0x11b7,0x462,0x15b37d,by decide +kernel⟩
      exact afford (e:=9) (L:=7) (M:=31) (by omega) (by omega) (by omega) ⟨0xef18,0xa76a,0x12ec,860,0x24ec60,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · exact afford (e:=0) (L:=8) (M:=37) (by omega) (by omega) (by omega) ⟨0x10e1b,0x927c,0x1d3e,600,0x15b37d,by decide +kernel⟩
      exact afford (e:=8) (L:=8) (M:=31) (by omega) (by omega) (by omega) ⟨0xef6a,0x927c,0x12ec,621,0x24c3f9,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · exact afford (e:=0) (L:=9) (M:=36) (by omega) (by omega) (by omega) ⟨0x10e1b,0x8236,0x1ace,550,0x15b37d,by decide +kernel⟩
      exact afford (e:=9) (L:=9) (M:=31) (by omega) (by omega) (by omega) ⟨0xe933,0x8236,0x12ec,666,0x27dbc0,by decide +kernel⟩
lemma plan19z1 : Sumac.Plan 19 1 (gate 19 1) := by
    refine ⟨3,0,by decide +kernel,test19z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=17) (by omega) (by omega) (by omega) ⟨0x106e6,0xc350,0x146c,0x476,0x1390ae,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x1040c,0x65e7,0x158f7,0x153971,by decide +kernel⟩
lemma plan19z2 : Sumac.Plan 19 2 (gate 19 2) := by
    refine ⟨4,0,by decide +kernel,test19z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 7 ≤ d
    · exact afford (e:=0) (L:=7) (M:=33) (by omega) (by omega) (by omega) ⟨0x10a4e,0xa76a,0x1067,0x420,0x16f015,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=19) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        exact lone (e:=0) (m:=5) (l:=10) (by omega) (by omega) (by omega) ⟨0x10471,0x51c3,0x2caa5,0x1a2fba,by decide +kernel⟩
      exact spear (e:=9) (by omega) ⟨0xded7,0x56cf,0x290db,0x2f5a6d,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · have red := crop (m:=20) (n:=7) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=7) (by omega) (by omega) ⟨0x109ea,0xe3dd,0x4d88,0x3e9f,0x1d9ba,0x18d197,⟨0xa2c3,0x8f3,0x2f2e,0x571,0x3411,352⟩,by decide +kernel⟩
      exact spear (e:=12) (by omega) ⟨0xd914,0x6f9c,0x1b848,0x32a626,by decide +kernel⟩
    · exact best (e:=0) (m:=9) (by omega) (by omega) ⟨0x10934,0xcb80,0x44ab,0x35a9,0x18502,0x188b09,⟨0xbb20,0x7b3,0x38c1,0x5b1,0x37ea,377⟩,by decide +kernel⟩
lemma plan20z1 : Sumac.Plan 20 1 (gate 20 1) := by
    refine ⟨3,0,by decide +kernel,test20z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=18) (by omega) (by omega) (by omega) ⟨0x1065f,0xc350,0x136a,0x428,0x149ff0,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x103d8,0x65ac,0x15974,0x16452f,by decide +kernel⟩
lemma plan20z2 : Sumac.Plan 20 2 (gate 20 2) := by
    refine ⟨4,0,by decide +kernel,test20z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 6 ≤ d
    · exact afford (e:=0) (L:=6) (M:=35) (by omega) (by omega) (by omega) ⟨0x1077a,0xc350,0x1088,0x3f6,0x1826c1,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x1024f,0x5190,0x2c94f,0x1b61b7,by decide +kernel⟩
    · exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x10689,0xe25a,0x4f34,0x3e49,0x1e293,0x1a1dff,⟨0xa446,0x7b2,0x30e3,0x536,0x31f5,308⟩,by decide +kernel⟩
lemma plan20z3 : Sumac.Plan 20 3 (gate 20 3) := by
    refine ⟨8,11,by decide +kernel,test20z3,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 14 ≤ d
    · exact afford (e:=0) (L:=14) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x6f9c,0x1346,246,0x1e181d,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 7
      · exact afford (e:=0) (L:=8) (M:=58) (by omega) (by omega) (by omega) ⟨0x1159f,0xc350,0x1607,533,0x1e181d,by decide +kernel⟩
      by_cases cost8 : E ≤ 8
      · have red := crop (m:=23) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=8) (m:=12) (by omega) (by omega) ⟨0xfc4a,0x9f49,0x3ae1,0x2978,0x1c192,0x30cb22,⟨0xe757,0x711,0x4f75,0x5be,0x505b,346⟩,by decide +kernel⟩
      have red := crop (m:=24) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
      exact best (e:=9) (m:=13) (by omega) (by omega) ⟨0xf4a0,0x9a93,0x3c65,0x2948,0x1b238,0x32f592,⟨0xec0d,0x689,0x559b,0x604,0x5181,342⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · exact afford (e:=0) (L:=9) (M:=57) (by omega) (by omega) (by omega) ⟨0x1159f,0xad9d,0x148c,528,0x1e181d,by decide +kernel⟩
      exact (Sumac.nine sup (by omega)).elim
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x9c40,0x122a,642,0x1e181d,by decide +kernel⟩
      exact best (e:=10) (m:=16) (by omega) (by omega) ⟨0xf045,0x7f16,0x31a6,0x221a,0xe4dd,0x34a113,⟨0x1078a,0x7c3,0x64b5,0x59e,0x543a,403⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=20) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=11) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x8e0c,0x1323,521,0x1e181d,by decide +kernel⟩
      exact afford (e:=5) (L:=11) (M:=55) (by omega) (by omega) (by omega) ⟨0x104da,0x8e0c,0x1223,521,0x28142d,by decide +kernel⟩
    · by_cases cost0 : E ≤ 3
      · have red := crop (m:=20) (n:=16) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=12) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x8236,0x1346,461,0x1e181d,by decide +kernel⟩
      exact afford (e:=4) (L:=12) (M:=54) (by omega) (by omega) (by omega) ⟨0x1077d,0x8236,0x1121,542,0x267fef,by decide +kernel⟩
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=20) (n:=17) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=13) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x7832,0x1346,383,0x1e181d,by decide +kernel⟩
      by_cases cost3 : E ≤ 4
      · have red := crop (m:=22) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=3) (L:=13) (M:=54) (by omega) (by omega) (by omega) ⟨0x10a8f,0x7832,0x1121,533,0x24aa84,by decide +kernel⟩
      exact afford (e:=5) (L:=13) (M:=53) (by omega) (by omega) (by omega) ⟨0x1034c,0x7832,0x103b,551,0x290283,by decide +kernel⟩
lemma plan21z1 : Sumac.Plan 21 1 (gate 21 1) := by
    refine ⟨3,0,by decide +kernel,test21z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=19) (by omega) (by omega) (by omega) ⟨0x10614,0xc350,0x1280,1000,0x15a9cf,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x103d3,0x6577,0x15a0e,0x174bf8,by decide +kernel⟩
lemma plan21z2 : Sumac.Plan 21 2 (gate 21 2) := by
    refine ⟨4,0,by decide +kernel,test21z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 6 ≤ d
    · exact afford (e:=0) (L:=6) (M:=37) (by omega) (by omega) (by omega) ⟨0x1055e,0xc350,0x109a,862,0x19579b,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x100c7,0x5162,0x2c87f,0x1c8e5a,by decide +kernel⟩
    · exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x10a8d,0xe864,0x4ea9,0x3e65,0x1f51a,0x1ad095,⟨0x9e3c,0x772,0x2d6a,0x4c8,0x2ef2,275⟩,by decide +kernel⟩
lemma plan21z3 : Sumac.Plan 21 3 (gate 21 3) := by
    refine ⟨9,12,by decide +kernel,test21z3,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 15 ≤ d
    · exact afford (e:=0) (L:=15) (M:=60) (by omega) (by omega) (by omega) ⟨0x11045,0x682b,0x1388,321,0x1f4e8e,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 8
      · exact afford (e:=0) (L:=9) (M:=61) (by omega) (by omega) (by omega) ⟨0x11045,0xad9d,0x14d5,496,0x1f4e8e,by decide +kernel⟩
      exact best (e:=9) (m:=15) (by omega) (by omega) ⟨0xf2d7,0x913a,0x3725,0x2547,0x16ccf,0x348a64,⟨0xf566,0x5d6,0x5ca4,0x584,0x4f61,346⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=60) (by omega) (by omega) (by omega) ⟨0x11045,0x9c40,0x1388,473,0x1f4e8e,by decide +kernel⟩
      exact afford (e:=10) (L:=10) (M:=54) (by omega) (by omega) (by omega) ⟨0xf469,0x9c40,0xe34,703,0x3217c5,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · exact afford (e:=0) (L:=11) (M:=59) (by omega) (by omega) (by omega) ⟨0x11045,0x8e0c,0x1261,460,0x1f4e8e,by decide +kernel⟩
      exact afford (e:=11) (L:=11) (M:=54) (by omega) (by omega) (by omega) ⟨0xefc2,0x8e0c,0xe34,613,0x3544d1,by decide +kernel⟩
    · exact afford (e:=0) (L:=12) (M:=58) (by omega) (by omega) (by omega) ⟨0x11045,0x8236,0x115c,461,0x1f4e8e,by decide +kernel⟩
    · exact afford (e:=0) (L:=13) (M:=57) (by omega) (by omega) (by omega) ⟨0x11045,0x7832,0x1072,489,0x1f4e8e,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=23) (n:=16) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=14) (M:=57) (by omega) (by omega) (by omega) ⟨0x11045,0x6f9c,0x1072,302,0x1f4e8e,by decide +kernel⟩
      exact afford (e:=5) (L:=14) (M:=56) (by omega) (by omega) (by omega) ⟨0xff59,0x6f9c,0xfa0,355,0x2aac45,by decide +kernel⟩
lemma plan22z1 : Sumac.Plan 22 1 (gate 22 1) := by
    refine ⟨3,0,by decide +kernel,test22z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=20) (by omega) (by omega) (by omega) ⟨0x105f4,0xc350,0x11ab,945,0x16af26,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x103ef,0x6546,0x15abd,0x184e89,by decide +kernel⟩
lemma plan22z2 : Sumac.Plan 22 2 (gate 22 2) := by
    refine ⟨4,0,by decide +kernel,test22z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 5 ≤ d
    · exact afford (e:=0) (L:=5) (M:=39) (by omega) (by omega) (by omega) ⟨0x103cd,0xea60,0xfba,963,0x1a82d8,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0xffb0,0x5139,0x2c80c,0x1db601,by decide +kernel⟩
lemma plan22z3 : Sumac.Plan 22 3 (gate 22 3) := by
    refine ⟨10,13,by decide +kernel,test22z3,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 15 ≤ d
    · exact afford (e:=0) (L:=15) (M:=60) (by omega) (by omega) (by omega) ⟨0x10c10,0x682b,0xfcf,307,0x20865d,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=64) (by omega) (by omega) (by omega) ⟨0x10c10,0x9c40,0x13c3,452,0x20865d,by decide +kernel⟩
      exact afford (e:=10) (L:=10) (M:=57) (by omega) (by omega) (by omega) ⟨0xf2f1,0x9c40,0xdbf,646,0x33748c,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · exact afford (e:=0) (L:=11) (M:=63) (by omega) (by omega) (by omega) ⟨0x10c10,0x8e0c,0x1299,415,0x20865d,by decide +kernel⟩
      exact afford (e:=11) (L:=11) (M:=57) (by omega) (by omega) (by omega) ⟨0xeebd,0x8e0c,0xdbf,561,0x36a7dd,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · exact afford (e:=0) (L:=12) (M:=62) (by omega) (by omega) (by omega) ⟨0x10c10,0x8236,0x1191,373,0x20865d,by decide +kernel⟩
      exact afford (e:=12) (L:=12) (M:=57) (by omega) (by omega) (by omega) ⟨0xea8e,0x8236,0xdbf,450,0x39d981,by decide +kernel⟩
    · exact afford (e:=0) (L:=13) (M:=61) (by omega) (by omega) (by omega) ⟨0x10c10,0x7832,0x10a4,324,0x20865d,by decide +kernel⟩
    · exact afford (e:=0) (L:=14) (M:=60) (by omega) (by omega) (by omega) ⟨0x10c10,0x6f9c,0xfcf,307,0x20865d,by decide +kernel⟩
lemma plan23z1 : Sumac.Plan 23 1 (gate 23 1) := by
    refine ⟨3,0,by decide +kernel,test23z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=21) (by omega) (by omega) (by omega) ⟨0x105f5,0xc350,0x10e9,896,0x17b05a,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x10421,0x651b,0x15b70,0x194d96,by decide +kernel⟩
lemma plan23z2 : Sumac.Plan 23 2 (gate 23 2) := by
    refine ⟨4,0,by decide +kernel,test23z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 5 ≤ d
    · exact afford (e:=0) (L:=5) (M:=41) (by omega) (by omega) (by omega) ⟨0x102a5,0xea60,0xf55,885,0x1ba8e4,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0xfef0,0x5113,0x2c7e4,0x1ed8c8,by decide +kernel⟩
lemma plan23z3 : Sumac.Plan 23 3 (gate 23 3) := by
    refine ⟨10,13,by decide +kernel,test23z3,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 11 ≤ d
    · exact afford (e:=0) (L:=11) (M:=60) (by omega) (by omega) (by omega) ⟨0x108bc,0x8e0c,0xad9,781,0x21bdbe,by decide +kernel⟩
    interval_cases d
    · exact best (e:=0) (m:=16) (by omega) (by omega) ⟨0x10755,0x92f9,0x3176,0x221e,0x169ed,0x2343a4,⟨0xf3a7,0x927,0x4dd5,925,0x4936,313⟩,by decide +kernel⟩
theorem checked (hr : 17 ≤ r) (ur : r < 24) (p : 1 ≤ Z) (q : Z*6 < r) :
    Sumac.Plan r Z (gate r Z) ∨ r=19 ∧ Z=3 := by
  have u : Z ≤ 3 := by omega
  interval_cases r
  · have w : Z ≤ 2 := by omega
    interval_cases Z
    · exact Or.inl plan17z1
    · exact Or.inl plan17z2
  · have w : Z ≤ 2 := by omega
    interval_cases Z
    · exact Or.inl plan18z1
    · exact Or.inl plan18z2
  · interval_cases Z
    · exact Or.inl plan19z1
    · exact Or.inl plan19z2
    · exact Or.inr ⟨rfl,rfl⟩
  · interval_cases Z
    · exact Or.inl plan20z1
    · exact Or.inl plan20z2
    · exact Or.inl plan20z3
  · interval_cases Z
    · exact Or.inl plan21z1
    · exact Or.inl plan21z2
    · exact Or.inl plan21z3
  · interval_cases Z
    · exact Or.inl plan22z1
    · exact Or.inl plan22z2
    · exact Or.inl plan22z3
  · interval_cases Z
    · exact Or.inl plan23z1
    · exact Or.inl plan23z2
    · exact Or.inl plan23z3
end Hatch
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Forest
open Arcs
open Cutset (Span)
open Glacier (value)
variable {Q T Q' T' z m H M M' : ℝ}
def fare (a : ℕ) : ℝ :=
  if a ≤ 1 then 0 else if a = 2 then 0.8 else if a = 3 then 1.08 else 1.27
def quad (a : ℕ) : ℝ :=
  if a ≤ 2 then 0 else if a = 3 then 0.22 else 0.454
def tilt (a : ℕ) : ℝ :=
  if a ≤ 2 then 0 else if a = 3 then 0.865 else 0.89
def unit (a : ℕ) (Q T : ℝ) : ℝ := fare a+quad a*Q+tilt a*T
def phi (a : ℕ) (δ Q T : ℝ) : ℝ :=
  unit a Q T * Q + (2+1.04*δ+T)*T
def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  value G X w a+1.53*lengthCost X w l ≤ 1.026 ∧
    value G X w a+2.53*δ ≤ 1.026
def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  (∑ i ∈ X,w i)-(a:ℝ) ≤ δ*phi a δ (value G X w a) (lengthCost X w l)
def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, System N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → Iris.Bound N Y v t δ → 0 < b →
      (b:ℝ) ≤ ∑ i ∈ Y, v i → Safe N Y v t δ b → Target N Y v t δ b
end Forest
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Cherry
open Arcs Wall Hatch
open Cutset (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}
def full (δ Q T : ℝ) := (1.27+0.454*Q+0.89*T)*Q+(2+1.04*δ+T)*T
lemma high (a : ℕ) (la : 5 ≤ a) (δ Q T : ℝ) :
    Forest.phi a δ Q T = full δ Q T := by
  simp [Forest.phi,Forest.unit,Forest.fare,Forest.tilt,Forest.quad,full,
    show ¬a ≤ 1 by omega,show ¬a ≤ 2 by omega,show a ≠ 2 by omega,show a ≠ 3 by omega,
    show a ≠ 4 by omega]
lemma entry (p : Span δ) (nt : 0 ≤ t)
    (top : u+1.53*t ≤ 1.026) (s : full δ u t * δ ≤ t) : u+2.53*δ ≤ 1.026 := by
  by_contra! h
  have lu : 0.877 ≤ u := by linarith only [p.ud,h]
  have q : 1.461 + 2.78*t ≤ full δ u t := by
    unfold full
    linarith only [lu,nt,mul_le_mul_of_nonneg_right lu nt,
      mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.877) lu,
      mul_nonneg p.pd.le nt,sq_nonneg t]
  have f : 1.654 ≤ full δ u t := by
    linarith only [q,s,nt,mul_le_mul_of_nonneg_left p.ld
      (show 0 ≤ full δ u t by linarith only [q,nt])]
  linarith only [top,h,s,p.pd,mul_le_mul_of_nonneg_right f p.pd.le]
lemma result {X T L : ℕ} (p : Span δ) (e : (r:ℝ)*δ=1)
    (pl : 0 < (L:ℝ)) (pr : 0 < (r:ℝ))
    (xt : (T:ℝ) = (L:ℝ)*t)
    (nx : 0 ≤ u) (ux : (L:ℝ)*u ≤ X)
    (ok : Hatch.scale*(X*(1270*r*L+454*r*X)+T*((2000*r+1040)*L+890*r*X+1000*r*T)) <
      (Hatch.scale+A)*(1000*r*L^2)) :
    full δ u t < 1+unit A := by
  have nt : 0 ≤ t := nonneg_of_mul_nonneg_right (xt ▸ Nat.cast_nonneg (α:=ℝ) T) pl
  apply lt_of_le_of_lt (show full δ u t ≤ full δ (X/L) t by
    have q := (le_div_iff₀' pl).mpr ux
    unfold full
    gcongr)
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  rw [pe,show t=(T:ℝ)/L from (eq_div_iff pl.ne').mpr (by linarith only [xt])]
  unfold Wall.unit full
  unfold Hatch.scale at ok
  rify at ok
  field_simp
  linarith only [ok]
lemma check (p : Span δ) (e : (r:ℝ)*δ=1)
    (ok : price r Z A c k) (na : 0 ≤ u)
    (z0 : z = (Z:ℝ)*δ) (t0 : t=z+unit A*δ)
    (paid : u+2*t+z^2-unit c*t^2+unit k*δ^2 ≤ 1-δ+δ^2) :
    u+(1+unit A)*δ+1.53*t ≤ 1.026 ∧ full δ (u+(1+unit A)*δ) t < 1+unit A := by
  let b := Hatch.scale*r
  let n := Hatch.scale*Z+A
  let L := Hatch.scale*b^2
  let T := n*Hatch.scale*b
  let X := Hatch.scale*(b^2+Hatch.scale^2)+c*n^2-(Hatch.scale*(b*(Hatch.scale*Z+n)+(Hatch.scale*Z)^2)+k*Hatch.scale^2)
  have pr : 0 < (r:ℝ) := pos_of_mul_pos_left (by linarith only [e] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  have pl : 0 < (L:ℝ) := by unfold L b Hatch.scale; push_cast; positivity
  let m := (1+unit A)*δ
  have nm : 0 ≤ u+m := by unfold m unit; positivity
  have xt : (T:ℝ) = (L:ℝ)*t := by
    unfold T L b n Hatch.scale
    rw [t0,z0,pe]
    unfold unit
    push_cast
    field_simp
  have em : (((Hatch.scale+A)*Hatch.scale*b:ℕ):ℝ)=(L:ℝ)*m := by
    unfold L b m Hatch.scale unit
    rw [pe]
    push_cast
    field_simp
  have xu : (L:ℝ)*(u+m) ≤ X := by
    have g : Hatch.scale*(b^2+Hatch.scale^2)+c*n^2 ≤ X+(Hatch.scale*(b*(Hatch.scale*Z+n)+(Hatch.scale*Z)^2)+k*Hatch.scale^2) :=
      by unfold X; omega
    have a : (L:ℝ)*(u+m) ≤ (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) :=
      mul_le_mul_of_nonneg_left (by linarith only [paid]) pl.le
    apply a.trans
    unfold Hatch.scale at g
    rify at g
    have h : (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) +
        (100000*((b:ℝ)*(100000*Z+n)+(100000*Z:ℝ)^2)+k*(100000:ℝ)^2) =
        100000*((b:ℝ)^2+100000^2)+c*(n:ℝ)^2 := by
      unfold L b n Hatch.scale m
      rw [t0,z0,pe]
      unfold unit
      push_cast
      field_simp
      ring
    linarith only [h,g]
  have ok' := of_decide_eq_true ok
  constructor
  · have g : 1000*X+1530*T ≤ 1026*L := ok'.1
    push_cast at em
    rify at g
    change u+m+1.53*t ≤ 1.026
    apply le_of_mul_le_mul_left _ pl
    linarith only [xt,xu,g]
  exact result p e pl pr xt nm xu ok'.2
theorem launch (cert : ∀ i, Forest.Holds δ i) [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (la : 5 ≤ a)
    (p : Span δ) (rate : (r:ℝ)*δ=1)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X,w i) = ((a+1:ℕ):ℝ)+δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (nz : 1 ≤ Z) (z0 : z=(Z:ℝ)*δ) (ok : price r Z A c k)
    (v : D.Valid G (row G X x) w δ)
    (eq : D.total = z+unit A*δ)
    (bonus : (4-unit c)*D.total^2 + unit k*δ^2 ≤
      D.returned G (row G X x)+gone G (row G X x) (w-D.pay)+
      2*D.margin (row G X x) w (surplus G X w z)) : False := by
  have pa : 0 < a := by omega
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
  have ge : (a:ℝ) ≤ ∑ i ∈ (X\row G X x).disjSum D.E,D.newW w i := by
    rw [D.new_total sub,size,n]
    linarith only [norm,show 0 ≤ (1+unit A)*δ by unfold unit;have := p.pd;positivity]
  have sm : full δ (energy (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) a+
      (1+unit A)*δ) D.total * δ ≤ D.total := by
    rw [eq] at *
    linarith only [mul_le_mul_of_nonneg_right uc.le p.pd.le,z0,
      mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ Z by exact_mod_cast nz) p.pd.le]
  have claim := cert a t (v.box box sub R) (gap.update v.toReady sub) (ir.step v.toReady sub h.len R) pa ge (by
    unfold Forest.Safe Glacier.value
    rw [line,D.new_total sub,size,n,norm]
    exact ⟨u,entry p v.total_nn u sm⟩)
  unfold Forest.Target Glacier.value at claim
  rw [line,D.new_total sub,size,n,norm,high a la] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])
open Gem Local617 Quartz
variable {N : SimpleGraph V} {H : ℕ}
def gate (r Z : ℕ) : Gate := fun A E => price r Z A 400000 E
lemma first (cert : ∀ i, Forest.Holds δ i) [Fintype V] (M : Core N r X (a+1)) (la : 5 ≤ a)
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
  refine launch cert h ((Initial.density M.pal (by have := M.hr; omega) rate).box X)
    (Sharp.Gap.one _) (Iris.root M pd rate) la p rate en L size hx count nz rfl valid v ?_ ?_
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
end Cherry
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Cherry
open Arcs Wall Hatch Gem Local617 Quartz
variable {V : Type} {X : Finset V} {r a : ℕ}
theorem withoutCore (hHolds : ∀ b, Forest.Holds ((1:ℝ)/r) b)
    [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 17 ≤ r) (ur : r < 24) : False := by
  have lo : 6 ≤ a+1 := by
    have := M.lo
    by_contra! b
    obtain rfl : a=4 := by omega
    exact no_five_core M (by omega)
  have rp : (17:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have ld : 0.04347 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤23 by exact_mod_cast (show r ≤ 23 by omega)])
  have ud : δ ≤ 0.05883 := (div_le_iff₀ pr).mpr (by linarith only [rp])
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  rcases Hatch.checked hr ur loz ((Nat.mul_le_mul_left _ lo).trans_lt za) with ok | ⟨rfl,rfl⟩
  · exact Sumac.run M hr loz za pa mi hx s
      (fun _ f => first hHolds M (by omega) ⟨ld,ud⟩ rate loz mi f) ok
  exact Home.nineteen M za lo mi
theorem seventeen (r : ℕ) (hHolds : ∀ b, Forest.Holds ((1:ℝ)/r) b) (hr : 17 ≤ r) (ur : r < 24) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact withoutCore hHolds M hr ur
end Cherry
end
end Packet617
end Bounty


private lemma forest_holds_to_prop {δ : ℝ} {b : ℕ} (h : Bounty.Packet617.Forest.Holds δ b) :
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
      (b : ℝ) ≤ m → E + 1.53 * T ≤ 1.026 → E + 2.53 * δ ≤ 1.026 →
      let u := if b ≤ 1 then 0 else if b = 2 then 0.8 else if b = 3 then 1.08 + 0.22 * E + 0.865 * T else 1.27 + 0.454 * E + 0.89 * T
      m - b ≤ δ * (u * E + (2 + 1.04 * δ + T) * T) := by
  intro pb U _ a _ Y v t q g hdiag hsym hpos hlen hcap hpal hbox hgap hiris m T E hbm hE1 hE2 u
  let G : Bounty.Packet617.Web U := ⟨a, hdiag, fun hxy => hsym _ _ hxy⟩
  have hsq : ∀ f : U → ℝ, Bounty.Packet617.sq G Y f = q f := fun f => by
    simp only [Bounty.Packet617.sq, Bounty.Packet617.rect, Bounty.Packet617.Web.hit, G, q]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  have hval : Bounty.Packet617.Glacier.value G Y v b = E := by
    simp only [Bounty.Packet617.Glacier.value, Bounty.Packet617.energy, hsq, E, m]; ring
  have hsys : Bounty.Packet617.System G Y v t δ b :=
    ⟨hpos, hlen, hcap, fun f hf => by simpa only [hsq, Bounty.Packet617.normCost, g] using hpal f hf⟩
  have hbx : Bounty.Packet617.Box G Y v t δ :=
    fun f hf hle => by simpa only [hsq, g] using hbox f hf hle
  have hir : Bounty.Packet617.Iris.Bound G Y v t δ :=
    fun C hC hcl => hiris C hC hcl
  have hsf : Bounty.Packet617.Forest.Safe G Y v t δ b :=
    ⟨by simpa only [hval, Bounty.Packet617.lengthCost] using hE1,
     by simpa only [hval] using hE2⟩
  have res := h hsys hbx hgap hir pb hbm hsf
  have hu : Bounty.Packet617.Forest.unit b E (∑ i ∈ Y, v i * (t i - 1)) = u := by
    unfold Bounty.Packet617.Forest.unit Bounty.Packet617.Forest.fare
      Bounty.Packet617.Forest.quad Bounty.Packet617.Forest.tilt
    dsimp only [u, T]
    by_cases h1 : b ≤ 1
    · have h2 : b ≤ 2 := by omega
      simp [h1, h2]
    · by_cases h2 : b = 2
      · subst h2; simp
      · have h2' : ¬ b ≤ 2 := by omega
        by_cases h3 : b = 3
        · subst h3; simp
        · simp [h1, h2, h2', h3]
  simpa only [Bounty.Packet617.Forest.Target, Bounty.Packet617.Forest.phi,
    Bounty.Packet617.lengthCost, hval, hu] using res

private lemma prop_to_forest_holds {δ : ℝ} {b : ℕ}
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
      (b : ℝ) ≤ m → E + 1.53 * T ≤ 1.026 → E + 2.53 * δ ≤ 1.026 →
      let u := if b ≤ 1 then 0 else if b = 2 then 0.8 else if b = 3 then 1.08 + 0.22 * E + 0.865 * T else 1.27 + 0.454 * E + 0.89 * T
      m - b ≤ δ * (u * E + (2 + 1.04 * δ + T) * T)) :
    Bounty.Packet617.Forest.Holds δ b := by
  intro U _ G Y v t hsys hbx hgap hir pb hbm hsf
  classical
  have hsq : ∀ f : U → ℝ, Bounty.Packet617.sq G Y f = ∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if G.link i j then 1 else 0 :=
    fun f => by simp only [Bounty.Packet617.sq, Bounty.Packet617.rect, Bounty.Packet617.Web.hit]
  have hval : Bounty.Packet617.Glacier.value G Y v b =
      (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) := by
    simp only [Bounty.Packet617.Glacier.value, Bounty.Packet617.energy, hsq]; ring
  have hE1 : (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) +
      1.53 * (∑ i ∈ Y, v i * (t i - 1)) ≤ 1.026 := by
    simpa only [hval, Bounty.Packet617.lengthCost] using hsf.1
  have hE2 : (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) +
      2.53 * δ ≤ 1.026 := by
    simpa only [hval] using hsf.2
  have res := hp pb G.link Y v t G.diag (fun _ _ h => G.sym h) hsys.pos hsys.len hsys.cap
    (fun f hf => by simpa only [hsq, Bounty.Packet617.normCost] using hsys.pal f hf)
    (fun f hf hle => by simpa only [hsq] using hbx f hf hle)
    hgap (fun C hC hcl => hir C hC hcl) hbm hE1 hE2
  have hu : Bounty.Packet617.Forest.unit b
      ((∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i))
      (∑ i ∈ Y, v i * (t i - 1)) =
      if b ≤ 1 then 0 else if b = 2 then 0.8 else if b = 3 then
        1.08 + 0.22 * ((∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i)) +
          0.865 * (∑ i ∈ Y, v i * (t i - 1))
      else 1.27 + 0.454 * ((∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i)) +
        0.89 * (∑ i ∈ Y, v i * (t i - 1)) := by
    unfold Bounty.Packet617.Forest.unit Bounty.Packet617.Forest.fare
      Bounty.Packet617.Forest.quad Bounty.Packet617.Forest.tilt
    by_cases h1 : b ≤ 1
    · have h2 : b ≤ 2 := by omega
      simp [h1, h2]
    · by_cases h2 : b = 2
      · subst h2; simp
      · have h2' : ¬ b ≤ 2 := by omega
        by_cases h3 : b = 3
        · subst h3; simp
        · simp [h1, h2, h2', h3]
  simpa only [Bounty.Packet617.Forest.Target, Bounty.Packet617.Forest.phi,
    Bounty.Packet617.lengthCost, hval, hu] using res

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1.H3 := by
  intro hHolds r hr ur V _ _ hV coloring
  exact Bounty.Packet617.Cherry.seventeen r (fun b => prop_to_forest_holds (hHolds r hr ur b)) hr ur hV coloring
