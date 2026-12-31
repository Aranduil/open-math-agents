import OMAReductions.R_Erdos617_erdos_617_R5_H3_R1_H2_R1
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
lemma Positive.mono (h : Positive X v) (s : Y ⊆ X) : Positive Y v := fun i hi => h i (s hi)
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
def empty (V : Type) : Arcs V V := ⟨∅,id,id,fun _ => 0⟩
lemma empty_total : (empty V).total = 0 := by simp [empty,total]
lemma empty_pay (x : V) : (empty V).pay x = 0 := by simp [pay,empty,both,gather]
lemma empty_valid (G : Web V) (nw : Nonneg Y w) (δ : ℝ) :
    (empty V).Valid G Y w δ := by
  refine ⟨⟨by simp [Positive,empty],by simp [empty],by simp [empty],by simp [empty]⟩,
    fun x hx => by simpa [empty_pay] using nw x hx,?_⟩
  intro v hn
  simp [empty,normCost,both,gather,sq,rect]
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
lemma Ready.out (h : D.Ready G P) (hx : x ∉ P) : D.pay x = 0 := by
  have l (e : W) (he : e ∈ D.E) : D.fst e ≠ x := fun a => hx (a ▸ h.left _ he)
  have r (e : W) (he : e ∈ D.E) : D.snd e ≠ x := fun a => hx (a ▸ h.right _ he)
  unfold pay both
  simp only [Pi.add_apply,gather]
  rw [sum_eq_zero (fun e he => if_neg (l _ he)),
    sum_eq_zero (fun e he => if_neg (r _ he)),add_zero]
end Arcs
def missed (G : Web V) (C : Finset V) (x : V) :=
  C.filter (fun i => ¬G.link x i)
def holes (G : Web V) (C : Finset V) (w : V → ℝ) (x : V) :=
  ∑ i ∈ missed G C x, w i
def denom (c d f : ℝ) := f + d*(1-f/c)
variable {c : ℝ}
lemma len_nonneg (nw : Nonneg X w) (le : ∀ i ∈ X, 1 ≤ l i) : 0 ≤ lengthCost X w l :=
  sum_nonneg fun _ hi => mul_nonneg (nw _ hi) (sub_nonneg.mpr (le _ hi))
lemma len_mono (nw : Nonneg X w) (le : ∀ i ∈ X, 1 ≤ l i) (sub : Y ⊆ X) :
    lengthCost Y w l ≤ lengthCost X w l :=
  sum_le_sum_of_subset_of_nonneg sub fun _ hi _ => mul_nonneg (nw _ hi) (sub_nonneg.mpr (le _ hi))
lemma Pal.subset (h : Pal G X w l δ) (sub : Y ⊆ X) : Pal G Y w l δ := by
  intro v nv
  let u := fun i => if i ∈ Y then v i else 0
  have p := h u fun i _hi => by unfold u; split; exact nv _ ‹_›; exact le_rfl
  have a : sq G X u = sq G Y v := by
    have k (i : V) : ∑ j ∈ Y, u i * v j * G.hit i j = ∑ j ∈ X, u i * u j * G.hit i j := by
      rw [← sum_sdiff sub (f:=fun j => u i * u j * G.hit i j)]
      rw [sum_eq_zero (s:=X\Y) (fun j hj => by simp [u,(mem_sdiff.mp hj).2]),zero_add]
      exact sum_congr rfl fun j hj => by simp [u,hj]
    rw [sq,rect,sq,rect]
    simp_rw [← k]
    rw [← sum_sdiff sub (f:=fun i => ∑ j ∈ Y, u i * v j * G.hit i j)]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  have b : normCost X w u = normCost Y w v := by
    rw [normCost,← sum_sdiff sub]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  have e : (∑ i ∈ X, l i * u i) = ∑ i ∈ Y, l i * v i := by
    rw [← sum_sdiff sub]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  rwa [a,b,e] at p
lemma holes_add (G : Web V) (C : Finset V) (w : V → ℝ) (x : V) :
    holes G C w x + load G C w x = ∑ i ∈ C, w i := by
  rw [holes,missed,sum_filter,load,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by by_cases h : G.link x i <;> simp [Web.hit,h]
def extra (X : Finset V) (w l φ : V → ℝ) :=
  ∑ i ∈ X, w i * (l i-1)*φ i
namespace System
variable {q z m : ℝ}
lemma energy_nn (h : System G X w l δ a) (pa : 0 < a) :
    0 ≤ energy G X w a := by
  have p : (0:ℝ) < a := by exact_mod_cast pa
  unfold energy
  apply nonneg_of_mul_nonneg_right _ p
  linarith only [h.cap.lower h.pos.nn,sq_nonneg ((∑ i ∈ X, w i)-(a:ℝ))]
lemma energy_mass (h : System G X w l δ a) (pa : 0 < a) :
    2*(∑ i ∈ X, w i) ≤ sq G X w + a := by
  have n := h.energy_nn pa
  unfold energy at n
  linarith
lemma min_row (_h : System G X w l δ a) (tot : 0 < ∑ i ∈ X, w i) :
    ∃ (x : V) (z : ℝ), x ∈ X ∧ (∑ i ∈ row G X x, w i) = 1+z ∧
      (∀ i ∈ X, 1+z ≤ load G X w i) := by
  have ne : X.Nonempty := by
    by_contra! e
    simp [e] at tot
  obtain ⟨x,hx,u⟩ := exists_min_image X (load G X w) ne
  refine ⟨x,load G X w x-1,hx,?_,?_⟩
  · rw [row_sum]; ring
  · simpa using u
lemma test (h : System G X w l δ a) :
    sq G X w ≤ (1-δ)*(∑ i ∈ X, w i) + δ*((∑ i ∈ X, w i)+lengthCost X w l)^2 := by
  have k := h.pal w h.pos.nn
  have e : normCost X w w = ∑ i ∈ X, w i :=
    sum_congr rfl fun i hi => by have := h.pos _ hi; field_simp
  have u : (∑ i ∈ X, l i * w i) = (∑ i ∈ X, w i)+lengthCost X w l := by
    rw [lengthCost,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by ring
  rwa [e,u] at k
lemma scale (h : System G X w l δ a) (ud : δ ≤ 1)
    (pq : 0 < q) (uq : q ≤ 1) :
    System G X (fun i => q*w i) l δ a := by
  refine ⟨fun i hi => mul_pos pq (h.pos _ hi),h.len,h.cap,?_⟩
  intro v nv
  apply (h.pal _ nv).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ud)
  exact sum_le_sum fun i hi => div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos pq (h.pos _ hi))
    (mul_le_of_le_one_left (h.pos.nn _ hi) uq)
lemma clique (h : System G X w l δ 1) : Full G X := by
  intro i hi j hj
  by_contra e
  have ne : i ≠ j := by rintro rfl; exact e (G.diag _)
  have sub : ({i,j} : Finset V) ⊆ X := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have m := h.cap _ sub
  simp only [card_pair ne] at m
  apply (by decide : ¬(2 ≤ 1))
  apply m
  simp only [mem_insert,mem_singleton]
  rintro x (rfl|rfl) y (rfl|rfl) a
  · exact (a rfl).elim
  · exact e
  · exact mt G.sym e
  · exact (a rfl).elim
end System
end
end Packet617
end Bounty
namespace Bounty
namespace Topology617
open scoped Classical
section
structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)
namespace SpernerCube
abbrev G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)
end SpernerCube
variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}
def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1
def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}
def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J
def is_boundary_face I := ∃! J, @is_face SC n1 I J
def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I
def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0
def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p
def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q
def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q
lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}
section simplex_properties
lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}
lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}
lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}
lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}
end simplex_properties
lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}
section simplex_child
def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }
def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)
lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}
lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}
lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}
lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}
lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}
lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}
lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}
lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}
lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}
lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply Classical.axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}
end simplex_child
section cases_ABCD
lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := Classical.axiomOfChoice h1
  use J
  apply And.intro
  {
    funext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}
lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}
lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}
lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}
lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}
lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}
def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}
lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}
lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}
def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩
lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}
lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}
lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}
lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}
lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}
lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}
lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}
lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  funext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}
lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}
lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}
lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}
lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}
lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}
lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}
lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}
lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}
lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}
lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}
lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}
end cases_ABCD
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}
end
section
section completeness
lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}
lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}
lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}
lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}
lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}
lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}
end completeness
section handshake
variable {A B : Type*}
variable [Fintype A] [Fintype B]
lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}
lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c] [DecidablePred d]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}
lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c1] [DecidablePred c2] [DecidablePred d1]
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}
end handshake
lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  -- the predicates are given explicitly so that the decidability instances of
  -- `handshake_1` can be resolved before unification determines them
  apply handshake_1 (is_face SC) (complete_boundary_face SC) (complete_simplex SC n1)
    (simplex SC n1) (complete_simplex SC SC.n) (simplex SC SC.n)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}
section induction_step
variable (SC : SpernerCube)
variable {n1 : ℕ}
def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)
lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}
lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}
lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC (hn1 := hn1) v1]
  rw [← child_map_applied SC (hn1 := hn1) v2]
  rw [h1]
}
lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}
abbrev child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }
end induction_step
lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    funext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}
theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              show j.1 < k
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      funext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := Classical.axiomOfChoice h6
          use I
          funext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}
theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}
end
section
variable {n : ℕ}
def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }
noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n
lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}
lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}
lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}
noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩
noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }
lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}
lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}
theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := Classical.axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := Classical.axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}
end
section
lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}
theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}
lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩
lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}
end
section
theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}
end
section
open Filter
def closedGraph {X Y} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Set Y) : Prop :=
    IsClosed { z : X × Y | z.2 ∈ f z.1}
def convex_comb {V : Type*} {k: ℕ} [AddCommGroup V] [Module ℝ V]
  (x : V) (a : Fin k → ℝ) (y: Fin k → V) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ x = ∑ i, a i • y i
lemma mem_of_convex_comb {V : Type*} {k: ℕ} [AddCommGroup V] [Module ℝ V]
  (x : V) {a : Fin k → ℝ} {y: Fin k → V} (h0 : convex_comb x a y)
  s (h1 : Convex ℝ s) (h2 : ∀ i, y i ∈ s): x ∈ s := by {
  unfold convex_comb at h0
  rw [h0.2.2]
  apply Convex.sum_mem h1 (fun i _ ↦ h0.1 i) h0.2.1 fun i a ↦ h2 i
}
lemma sub_ICC_of_convex_comb {V : Type*} {k: ℕ} [AddCommGroup V] [Module ℝ V]
    (x : V) {a : Fin k → ℝ} {y: Fin k → V} (h0 : convex_comb x a y)
    : a ∈ Set.Icc 0 1 := by {
  simp only [Set.mem_Icc]
  apply And.intro h0.1
  have h2 := h0.1
  have h1 := h0.2.1
  intro i
  simp only [Pi.one_apply]
  rw [←h1]
  apply Finset.single_le_sum (fun i a ↦ h2 i)
  simp only [Finset.mem_univ]
}
lemma caratheodory_1 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) k (h1 : k = Module.finrank ℝ V) {x} (h2 : x ∈ convexHull ℝ s)
    : ∃ (z : Fin (k+1)→ V), ∃ a, Set.range z ⊆ s ∧ convex_comb x a z := by {
  obtain ⟨I ,hI,z1,α, h3⟩  := eq_pos_convex_span_of_mem_convexHull h2
  have h4 : hI.card ≤ k + 1 := by {
    apply le_trans $ AffineIndependent.card_le_finrank_succ h3.2.1
    rw [h1,add_le_add_iff_right]
    exact Submodule.finrank_le (vectorSpan ℝ (Set.range z1))
  }
  let g1 := hI.equivFin
  let g2 : Fin (hI.card) → Fin (k+1) := fun i ↦ Fin.ofNat _ i.1
  let g3 := g2 ∘ g1
  have hg3 : Function.Injective g3 := by {
    unfold g3
    refine (Equiv.injective_comp g1 g2).mpr ?_
    intro i1 i2 h5
    unfold g2 at h5
    simp only [Fin.ofNat_eq_cast] at h5
    rw [←Fin.val_eq_val] at h5 ⊢
    rwa [Fin.val_cast_of_lt, Fin.val_cast_of_lt] at h5 <;> omega
  }
  have hsne : s.Nonempty := convexHull_nonempty_iff.mp (Set.nonempty_of_mem h2)
  obtain ⟨sdef, hsdef⟩ := hsne
  let β := Function.extend g3 α (fun _ ↦ 0)
  let z2 := Function.extend g3 z1 (fun _ ↦ sdef)
  have h5 : Set.range z2 ⊆ s := by {
    intro y hy
    obtain ⟨i1, hi1⟩ := hy
    rw [← hi1]
    unfold z2
    by_cases h5 : ∃ i2, g3 i2 = i1
    {
      apply h3.1
      obtain ⟨i2, hi2⟩ := h5
      use i2
      rw [←hi2,Function.Injective.extend_apply hg3]
    }
    rwa [Function.extend_apply' _ _ _ h5]
  }
  use z2, β
  have h6 : ∑ i, β i = 1 := by {
    rw [←h3.2.2.2.1]
    symm
    apply Fintype.sum_of_injective g3 hg3
    exact fun i a ↦ Function.extend_apply' α (fun x ↦ 0) i a
    exact fun i ↦ Eq.symm (Function.Injective.extend_apply hg3 α (fun x ↦ 0) i)
  }
  have h7 : x = ∑ i, β i • z2 i := by {
    rw [←h3.2.2.2.2]
    apply Fintype.sum_of_injective g3 hg3
    intro i h7
    simp only [smul_eq_zero]
    exact Or.inl $ Function.extend_apply' α (fun x ↦ 0) i h7
    intro i
    unfold β z2
    rw [Function.Injective.extend_apply hg3,Function.Injective.extend_apply hg3]
  }
  have h9 i : 0 ≤ β i := by {
    unfold β
    have h12 : 0 ≤ α := fun i ↦ le_of_lt (h3.2.2.1 i)
    apply Function.extend_nonneg h12
    rfl
  }
  apply And.intro h5
  apply And.intro h9 (And.intro h6 h7)
}
lemma set_valued_map_approx_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcmpct : IsCompact s) (hcvx : Convex ℝ s) (hne : s.Nonempty) (f : s → Set V)
    (h1 : ∀ x, f x ⊆ s ∧ Convex ℝ (f x) ∧ (f x).Nonempty)
    k (hk : k = Module.finrank ℝ V) (eps : ℝ ) (heps : 0 < eps)
    : ∃ a : s, ∃ (y : Fin (k+1)→ s), ∃ z, ∃ α, convex_comb a.1 α z
    ∧ ∀ i, dist a (y i) < eps ∧ (z i ) ∈ f (y i)  := by {
  let eb (x : s) := Metric.ball x eps
  let G : s → Set V := fun x ↦ convexHull ℝ {z | ∃ y, dist x y < eps ∧ z ∈ f y}
  have hG1 : ∀ x, Convex ℝ (G x) := by {
    intro x
    exact convex_convexHull ℝ {z | ∃ y, dist x y < eps ∧ z ∈ f y}
  }
  have : CompactSpace ↑s := isCompact_iff_compactSpace.mp hcmpct
  have h2 := exists_continuous_forall_mem_convex_of_local_const hG1
  have h3 : ∃ g : C(s, V), ∀ x, g x ∈ G x := by {
    apply h2
    intro x
    obtain ⟨z, hz⟩ := (h1 x).2.2
    use z
    apply Metric.eventually_nhds_iff.mpr
    use eps
    apply And.intro heps
    intro y h3
    apply subset_convexHull
    use x
  }
  obtain ⟨g, hg⟩ := h3
  have h6 : ∀ x, g x ∈ s := by {
      intro x
      suffices h6 : G x ⊆ s  by {exact h6 (hg x)}
      unfold G
      apply convexHull_min _ hcvx
      intro z h5
      obtain ⟨y, hy⟩ := h5
      apply (h1 y).1 hy.2
    }
  have h5 : ∃ x, g x = x := by {
    let g2 : s → s := fun x ↦ ⟨g x, h6 x⟩
    have h7 : Continuous g2 := Continuous.subtype_mk g.continuous h6
    let g3 : C(s,s) := ⟨g2, h7⟩
    have brouwer_fpt := brouwer_fixed_point s hcvx hcmpct hne g3
    obtain ⟨x, hx⟩ := brouwer_fpt
    use x
    nth_rewrite 2 [←hx]
    rfl
  }
  obtain ⟨a, ha⟩ := h5
  have h5 : a.1 ∈ G a := by {
    rw [←ha]
    exact hg a
  }
  obtain ⟨z, ⟨α, h7⟩ ⟩ := caratheodory_1 _ k hk h5
  use a
  have h8 i : ∃ y, dist a y < eps ∧ (z i) ∈ f y := by {
    apply h7.1
    use i
  }
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice h8
  use y, z, α
  tauto
}
theorem kakutani_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : s → Set V) (hcg : closedGraph f)
    (h1 : ∀ x, f x ⊆ s ∧ Convex ℝ (f x) ∧ (f x).Nonempty)
    : ∃ x : s, x.1 ∈ f x := by {
  let k := Module.finrank ℝ V
  have h2 := set_valued_map_approx_fixed_point s hcmpct hcvx hne f h1 k rfl
  have h31 (i : ℕ) : 0 < (1:ℝ )/(i+1) := Nat.one_div_pos_of_nat
  have h3 (i : ℕ) := h2 ((1:ℝ )/(i + 1)) (h31 i)
  have h5 i := Prod.exists'.mpr (Prod.exists'.mpr (Prod.exists'.mpr (h3 i)))
  obtain ⟨B,h6⟩ := Classical.axiomOfChoice h5
  clear h2 h3 h5
  let Btype := ((↑s × (Fin (k + 1) → ↑s)) × (Fin (k + 1) → V)) × (Fin (k + 1) → ℝ)
  let sB : Set Btype := (Set.univ ×ˢ {x | ∀ i, x i ∈ s}) ×ˢ (Set.Icc 0 1)
  have hBc : IsCompact sB := by {
    have : CompactSpace ↑s := isCompact_iff_compactSpace.mp hcmpct
    apply IsCompact.prod
    apply IsCompact.prod
    {
      apply isCompact_univ_iff.mpr
      apply instCompactSpaceProd
    }
    exact isCompact_pi_infinite fun i ↦ hcmpct
    exact isCompact_Icc
  }
  have h4 i : B i ∈ sB := by {
    unfold sB
    apply And.intro
    apply And.intro trivial
    intro i2
    apply (h1 ((B i).1.1.2 i2)).1
    exact ((h6 i).2 i2).2
    exact sub_ICC_of_convex_comb _ (h6 i).1
  }
  obtain ⟨B0, hB0, φ, h3⟩ := hBc.isSeqCompact h4
  let A := B ∘ φ
  have hA2 : Tendsto A atTop (nhds B0) := h3.2
  let x i := (A i).1.1.1
  let y j i := (A i).1.1.2 j
  let z j i := (A i).1.2 j
  let α j i := (A i).2 j
  let xxx := B0.1.1.1
  have ha2 j : Tendsto (α j) atTop (nhds (B0.2 j)) := by {
    exact (continuous_apply j).seqContinuous (Tendsto.snd_nhds hA2)
  }
  have hz2 j : Tendsto (z j) atTop (nhds (B0.1.2 j)) := by {
    exact (continuous_apply j).seqContinuous (Tendsto.fst_nhds hA2).snd_nhds
  }
  have hx2 : Tendsto x atTop (nhds xxx) :=  (Tendsto.fst_nhds hA2).fst_nhds.fst_nhds
  have hy2 j: Tendsto (y j) atTop (nhds xxx) := by {
    have h8 i : dist (x i) (y j i) < 1 / (↑(φ i) + 1) := ((h6 (φ i)).2 j).1
    have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
    apply tendsto_of_tendsto_of_dist hx2
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ h7
    intro i
    apply le_trans (le_of_lt (h8 i))
    simp only [one_div]
    apply inv_anti₀ (Nat.cast_add_one_pos i)
    simp only [add_le_add_iff_right, Nat.cast_le]
    exact h3.1.le_apply
  }
  have h8 j : B0.1.2 j ∈ f (xxx) := by {
    let yzj i := (y j i, z j i)
    have h10 i: yzj i ∈ {x | x.2 ∈ f x.1} := ((h6 (φ i)).2 j).2
    have h11 : Tendsto yzj atTop (nhds (xxx, B0.1.2 j))
        := Tendsto.prodMk_nhds (hy2 j) (hz2 j)
    exact hcg.isSeqClosed h10 h11
  }
  have h9 : convex_comb xxx.1 B0.2 B0.1.2 := by {
    apply And.intro
    {
      intro j
      apply ge_of_tendsto' (ha2 j)
      exact fun i ↦ (h6 (φ i)).1.1 j
    }
    apply And.intro
    {
      have h12 := tendsto_finsetSum Finset.univ (fun i _ ↦ ha2 i)
      have h11 i : ∑ c, α c i = 1 := (h6 (φ i)).1.2.1
      simp only [h11, tendsto_const_nhds_iff] at h12
      exact h12.symm
    }
    have h11 i : x i = ∑ j, α j i • z j i := (h6 (φ i)).1.2.2
    have h12 j := Tendsto.smul (ha2 j) (hz2 j)
    have h13 := tendsto_finsetSum Finset.univ (fun i _ ↦ h12 i)
    simp only [← h11] at h13
    have h14 : Tendsto (fun i ↦ (x i).1) atTop (nhds xxx.1) := by {
      apply continuous_subtype_val.seqContinuous hx2
    }
    apply tendsto_nhds_unique h14 h13
  }
  use xxx
  apply mem_of_convex_comb xxx.1 h9 _ (h1 xxx).2.1 h8
}
end
end Topology617
namespace Game617
open Finset
open scoped Classical
noncomputable section
section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
theorem equilibrium (S : Set V) (co : Convex ℝ S) (cp : IsCompact S) (ne : S.Nonempty)
    (f : V → V → ℝ) (ct : Continuous (fun p : V × V => f p.1 p.2))
    (aff : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      f x (a • y + b • z) = a * f x y + b * f x z) :
    ∃ x ∈ S, ∀ y ∈ S, f x y ≤ f x x := by
  let F : S → Set V := fun x => {y | y ∈ S ∧ ∀ z ∈ S, f x z ≤ f x y}
  have cl : Topology617.closedGraph F := by
    have eq : {p : S × V | p.2 ∈ F p.1} =
        {p : S × V | p.2 ∈ S} ∩ (⋂ z ∈ S, {p : S × V | f p.1 z ≤ f p.1 p.2}) := by
      ext p
      simp [F]
    rw [Topology617.closedGraph,eq]
    refine (cp.isClosed.preimage continuous_snd).inter (isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_le ?_ ?_)
    · exact ct.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
    · exact ct.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have map (x : S) : F x ⊆ S ∧ Convex ℝ (F x) ∧ (F x).Nonempty := by
    refine ⟨fun y hy => hy.1,?_,?_⟩
    · intro y hy z hz a b ha hb hab
      refine ⟨co hy.1 hz.1 ha hb hab,?_⟩
      intro i hi
      rw [aff _ x.property _ hy.1 _ hz.1 a b ha hb hab]
      linarith only [congrArg (· * f x i) hab,
        mul_le_mul_of_nonneg_left (hy.2 i hi) ha,mul_le_mul_of_nonneg_left (hz.2 i hi) hb]
    · have g : Continuous (f x) := ct.comp (continuous_const.prodMk continuous_id)
      obtain ⟨y,hy,m⟩ := cp.exists_isMaxOn ne g.continuousOn
      exact ⟨y,hy,fun _ hi => m hi⟩
  obtain ⟨x,hx⟩ := Topology617.kakutani_fixed_point S co cp ne F cl map
  exact ⟨x,x.property,hx.2⟩
end
section
variable {U D T : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
theorem saddle_point (X : Set U) (Y : Set D) (Z : Set T)
    (cx : Convex ℝ X) (cy : Convex ℝ Y) (cz : Convex ℝ Z)
    (kx : IsCompact X) (ky : IsCompact Y) (kz : IsCompact Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (nz : Z.Nonempty)
    (f : U → D → T → ℝ) (h : D → T → T → ℝ)
    (cf : Continuous (fun p : U × D × T => f p.1 p.2.1 p.2.2))
    (ch : Continuous (fun p : D × T × T => h p.1 p.2.1 p.2.2))
    (af : ∀ u v y t (a b : ℝ), a+b=1 → f (a • u + b • v) y t = a*f u y t+b*f v y t)
    (bf : ∀ u y w t (a b : ℝ), a+b=1 → f u (a • y + b • w) t = a*f u y t+b*f u w t)
    (ah : ∀ y t v w (a b : ℝ), a+b=1 → h y t (a • v + b • w) = a*h y t v+b*h y t w) :
    ∃ u ∈ X, ∃ y ∈ Y, ∃ t ∈ Z,
      (∀ v ∈ X, f v y t ≤ f u y t) ∧
      (∀ d ∈ Y, f u y t ≤ f u d t) ∧
      (∀ z ∈ Z, h y t z ≤ h y t t) := by
  let S := X ×ˢ (Y ×ˢ Z)
  let g := fun (p q : U × D × T) =>
    f q.1 p.2.1 p.2.2 - f p.1 q.2.1 p.2.2 + h p.2.1 p.2.2 q.2.2
  have ct : Continuous (fun p : (U × D × T) × (U × D × T) => g p.1 p.2) := by
    have a : Continuous (fun p : (U × D × T) × (U × D × T) => (p.2.1,p.1.2)) := by fun_prop
    have b : Continuous (fun p : (U × D × T) × (U × D × T) => (p.1.1,p.2.2.1,p.1.2.2)) :=
      by fun_prop
    have c : Continuous (fun p : (U × D × T) × (U × D × T) => (p.1.2.1,p.1.2.2,p.2.2.2)) :=
      by fun_prop
    exact ((cf.comp a).sub (cf.comp b)).add (ch.comp c)
  have aff (p : U × D × T) (_ : p ∈ S) (q : U × D × T) (_ : q ∈ S)
      (r : U × D × T) (_ : r ∈ S) (a b : ℝ) (_ : 0 ≤ a) (_ : 0 ≤ b) (e : a+b=1) :
      g p (a • q+b • r) = a*g p q+b*g p r := by
    simp only [g,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    rw [af _ _ _ _ _ _ e,bf _ _ _ _ _ _ e,ah _ _ _ _ _ _ e]
    ring
  obtain ⟨⟨u,y,t⟩,⟨hu,hy,ht⟩,opt⟩ := equilibrium S (cx.prod (cy.prod cz))
    (kx.prod (ky.prod kz)) (nx.prod (ny.prod nz)) g ct aff
  refine ⟨u,hu,y,hy,t,ht,?_,?_,?_⟩
  · intro v hv
    have p := opt (v,y,t) ⟨hv,hy,ht⟩
    dsimp only [g] at p
    linarith
  · intro d hd
    have p := opt (u,d,t) ⟨hu,hd,ht⟩
    dsimp only [g] at p
    linarith
  · intro z hz
    simpa [g] using opt (u,y,z) ⟨hu,hy,hz⟩
end
abbrev Moment (I : Type) := I → I → ℝ
variable {I : Type} {Q R : Moment I} {w y t r : I → ℝ}
def pureM (x : I → ℝ) : Moment I := fun i j => x i*x j
def LinearTest (f : Moment I → ℝ) :=
  ∀ (P Q : Moment I) (a b : ℝ), f (a • P + b • Q) = a * f P + b * f Q
def Gram (Q : Moment I) :=
  ∀ f : Moment I →ₗ[ℝ] ℝ, (∀ x, 0 ≤ f (pureM x)) → 0 ≤ f Q
namespace Gram
lemma check (h : Gram Q) (f : Moment I → ℝ) (lin : LinearTest f)
    (pos : ∀ x, 0 ≤ f (pureM x)) : 0 ≤ f Q := by
  let g : Moment I →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' := fun x y => by simpa using lin x y 1 1
    map_smul' := fun a x => by simpa using lin x 0 a 0 }
  exact h g pos
lemma zero : Gram (0 : Moment I) := fun f _ => by rw [map_zero]
lemma pure (x : I → ℝ) : Gram (pureM x) := fun _ p => p x
lemma combo (h : Gram Q) (g : Gram R) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Gram (a • Q + b • R) := by
  intro f p
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (h _ p)) (mul_nonneg hb (g _ p))
lemma diag (h : Gram Q) (i : I) : 0 ≤ Q i i := h.check (fun M => M i i)
  (fun _ _ _ _ => rfl) (fun _ => mul_self_nonneg _)
lemma bound (h : Gram Q) (i j : I) : |Q i j| ≤ Q i i + Q j j := by
  have p := h.check (fun M => M i i + M j j + 2*M i j)
    (by intro A B a b; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)
    (fun x => by unfold pureM; linarith only [sq_nonneg (x i+x j)])
  have q := h.check (fun M => M i i + M j j - 2*M i j)
    (by intro A B a b; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)
    (fun x => by unfold pureM; linarith only [sq_nonneg (x i-x j)])
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma closed [Fintype I] : IsClosed {Q : Moment I | Gram Q} := by
  have e : {Q : Moment I | Gram Q} =
      ⋂ f : Moment I →ₗ[ℝ] ℝ, ⋂ _ : ∀ x, 0 ≤ f (pureM x), {Q | 0 ≤ f Q} := by
    ext Q
    simp [Gram]
  rw [e]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_le continuous_const f.continuous_of_finiteDimensional
end Gram
variable [Fintype I]
def volume (w : I → ℝ) (Q : Moment I) := ∑ i, w i * Q i i
def domain (w : I → ℝ) (M : ℝ) : Set (Moment I) := {Q | Gram Q ∧ volume w Q ≤ M}
lemma volume_linear (w : I → ℝ) : LinearTest (volume w) := by
  intro A B a b
  unfold volume
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp [mul_add,mul_left_comm]
lemma volume_cont (w : I → ℝ) : Continuous (volume w) := by
  unfold volume
  fun_prop
lemma volume_nonneg (pw : ∀ i, 0 < w i) (h : Gram Q) : 0 ≤ volume w Q :=
  sum_nonneg fun i _ => mul_nonneg (pw i).le (h.diag i)
lemma volume_pure (w y : I → ℝ) : volume w (pureM y) = ∑ i, w i * (y i)^2 := by
  simp [volume,pureM,pow_two]
lemma domain_convex (w : I → ℝ) (M : ℝ) : Convex ℝ (domain w M) := by
  intro P hP Q hQ a b ha hb hab
  refine ⟨hP.1.combo hQ.1 ha hb,?_⟩
  rw [volume_linear w]
  linarith only [congrArg (· * M) hab,mul_le_mul_of_nonneg_left hP.2 ha,
    mul_le_mul_of_nonneg_left hQ.2 hb]
lemma domain_zero (w : I → ℝ) {M : ℝ} (h : 0 ≤ M) : (0 : Moment I) ∈ domain w M :=
  ⟨Gram.zero,by simpa [volume]⟩
lemma domain_compact (pw : ∀ i, 0 < w i) (M : ℝ) : IsCompact (domain w M) := by
  let B := fun i j => M/w i + M/w j
  refine (isCompact_Icc (a:=-B) (b:=B)).of_isClosed_subset
    (Gram.closed.inter (isClosed_le (volume_cont w) continuous_const)) ?_
  intro Q hQ
  have j (i : I) : Q i i ≤ M/w i := by
    rw [le_div_iff₀ (pw i),mul_comm]
    exact (single_le_sum (f:=fun k => w k*Q k k)
      (fun k _ => mul_nonneg (pw k).le (hQ.1.diag k)) (mem_univ i)).trans hQ.2
  have b (i k : I) : -B i k ≤ Q i k ∧ Q i k ≤ B i k :=
    abs_le.mp ((hQ.1.bound i k).trans (add_le_add (j i) (j k)))
  exact ⟨fun i k => (b i k).1,fun i k => (b i k).2⟩
lemma domain_raise (pw : ∀ i, 0 < w i) {M : ℝ} (h : Gram Q) (c : volume w Q < M)
    (x : I → ℝ) :
    ∃ a : ℝ, 0 < a ∧ Q + a • pureM x ∈ domain w M := by
  have p := volume_nonneg pw (Gram.pure x)
  let a := (M-volume w Q)/(volume w (pureM x)+1)
  have pa : 0 < a := div_pos (sub_pos.mpr c) (by linarith)
  have y : a*(volume w (pureM x)+1) = M-volume w Q :=
    div_mul_cancel₀ _ (by linarith)
  refine ⟨a,pa,?_⟩
  rw [← one_smul ℝ Q]
  refine ⟨h.combo (Gram.pure x) zero_le_one pa.le,?_⟩
  rw [volume_linear w]
  linarith only [y,pa]
def spend (w y : I → ℝ) := ∑ i, w i * y i
def fees (w : I → ℝ) (M : ℝ) : Set (I → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ spend w y ≤ M}
lemma spend_combo (w y t : I → ℝ) (a b : ℝ) :
    spend w (a • y + b • t) = a*spend w y + b*spend w t := by
  unfold spend
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp [mul_add,mul_left_comm]
lemma spend_nn (pw : ∀ i, 0 < w i) (ny : ∀ i, 0 ≤ y i) : 0 ≤ spend w y :=
  sum_nonneg fun i _ => mul_nonneg (pw i).le (ny i)
lemma fees_convex (w : I → ℝ) (M : ℝ) : Convex ℝ (fees w M) := by
  intro y p t q a b ha hb e
  refine ⟨fun i => add_nonneg (mul_nonneg ha (p.1 i)) (mul_nonneg hb (q.1 i)),?_⟩
  rw [spend_combo]
  linarith only [mul_le_mul_of_nonneg_left p.2 ha,mul_le_mul_of_nonneg_left q.2 hb,
    congrArg (· * M) e]
lemma fees_zero (w : I → ℝ) {M : ℝ} (h : 0 ≤ M) : (0 : I → ℝ) ∈ fees w M :=
  ⟨fun _ => le_rfl,by simpa [spend]⟩
lemma fees_compact (pw : ∀ i, 0 < w i) (M : ℝ) : IsCompact (fees w M) := by
  have e : fees w M = Set.Ici 0 ∩ {y | spend w y ≤ M} := rfl
  rw [e]
  refine (isCompact_Icc (a:= (0 : I → ℝ)) (b:=fun i => M / w i)).of_isClosed_subset
    (isClosed_Ici.inter (isClosed_le (by unfold spend; fun_prop) continuous_const)) ?_
  intro y h
  refine ⟨h.1,fun i => ?_⟩
  rw [le_div_iff₀ (pw i),mul_comm]
  exact (single_le_sum (f:=fun k => w k*y k)
    (fun k _ => mul_nonneg (pw k).le (h.1 k)) (mem_univ i)).trans h.2
lemma fees_raise (pw : ∀ i, 0 < w i) {M : ℝ} (p : ∀ i, 0 ≤ y i) (c : spend w y < M)
    (t : I → ℝ) (nt : ∀ i, 0 ≤ t i) :
    ∃ a : ℝ, 0 < a ∧ y + a • t ∈ fees w M := by
  have nn := spend_nn pw nt
  let a := (M-spend w y)/(spend w t+1)
  have pa : 0 < a := div_pos (sub_pos.mpr c) (by linarith)
  have j : a*(spend w t+1) = M-spend w y := div_mul_cancel₀ _ (by linarith)
  refine ⟨a,pa,fun i => add_nonneg (p i) (mul_nonneg pa.le (nt i)),?_⟩
  rw [← one_smul ℝ y,spend_combo]
  linarith only [j,pa]
omit [Fintype I] in
lemma box_best (E : Finset I) (w y : I → ℝ) {M : ℝ} (by' : y ∈ Set.Icc 0 (fun _ => M))
    (best : ∀ x ∈ Set.Icc 0 (fun _ => M), (∑ i ∈ E, w i*x i) ≤ ∑ i ∈ E, w i*y i)
    {i : I} (hi : i ∈ E) :
    w i * M ≤ w i * y i ∧ 0 ≤ w i*y i := by
  have h (a : ℝ) (na : 0 ≤ a) (ua : a ≤ M) : w i * a ≤ w i * y i := by
    let x := fun j => if j=i then a else y j
    have low (j : I) : 0 ≤ x j := by unfold x; split; exact na; exact by'.1 _
    have high (j : I) : x j ≤ M := by unfold x; split; exact ua; exact by'.2 _
    have eq (j : I) : w j*x j = (if j=i then w i*a - w i*y i else 0) + w j*y j := by
      by_cases e : j=i <;> simp [x,e]
    have s := best x ⟨low,high⟩
    simp only [eq,sum_add_distrib,sum_ite_eq',if_pos hi] at s
    linarith
  have nm := (by'.1 i).trans (by'.2 i)
  exact ⟨h M nm le_rfl,by simpa using h 0 le_rfl nm⟩
structure Tester (I : Type) where
  diag : (I → ℝ) → I → Moment I → ℝ
  pair : (I → ℝ) → I × I → Moment I → ℝ
  cdiag : ∀ i, Continuous (fun p : (I → ℝ) × Moment I => diag p.1 i p.2)
  cpair : ∀ i, Continuous (fun p : (I → ℝ) × Moment I => pair p.1 i p.2)
  lin : ∀ t i, LinearTest (pair t i)
namespace Tester
variable (S : Tester I) {E : Finset (I × I)} {θ : ℝ} {u : I × I → ℝ} {c : I → ℝ}
def price (r : I → ℝ) (e : I × I) := 1-r e.1-r e.2
def value (S : Tester I) (r t : I → ℝ) (p : (I → ℝ) × Moment I) (e : I × I) :=
  price r e - p.1 e.1 - p.1 e.2 - S.pair t e p.2
def payoff (S : Tester I) (E : Finset (I × I)) (w r : I → ℝ) (u : I × I → ℝ)
    (p : (I → ℝ) × Moment I) (t : I → ℝ) : ℝ :=
  spend w p.1 + volume w p.2 + ∑ e ∈ E, S.value r t p e * u e
def coeff (S : Tester I) (r : I → ℝ) (θ : ℝ) (p : (I → ℝ) × Moment I) (t : I → ℝ) (i : I) :=
  θ - (2*S.diag t i p.2 + r i + p.1 i)
def decision (S : Tester I) (r : I → ℝ) (θ : ℝ) (p : (I → ℝ) × Moment I) (t x : I → ℝ) :=
  ∑ i, S.coeff r θ p t i*x i
omit [Fintype I] in
lemma pair_zero (t : I → ℝ) (e : I × I) : S.pair t e 0 = 0 := by
  simpa using S.lin t e 0 0 0 0
lemma payoff_left (E : Finset (I × I)) (w r : I → ℝ) (u v : I × I → ℝ)
    (p : (I → ℝ) × Moment I) (t : I → ℝ) (a b : ℝ) (h : a+b=1) :
    S.payoff E w r (a • u+b • v) p t =
      a*S.payoff E w r u p t + b*S.payoff E w r v p t := by
  have q : ∑ e ∈ E, S.value r t p e * (a • u+b • v) e =
      a*(∑ e ∈ E, S.value r t p e * u e) + b*(∑ e ∈ E, S.value r t p e * v e) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun e _ => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  unfold payoff
  rw [q]
  linarith only [congrArg (· * (spend w p.1 + volume w p.2)) h]
lemma payoff_right (E : Finset (I × I)) (w r : I → ℝ) (u : I × I → ℝ)
    (p q : (I → ℝ) × Moment I) (t : I → ℝ) (a b : ℝ) (h : a+b=1) :
    S.payoff E w r u (a • p+b • q) t =
      a*S.payoff E w r u p t + b*S.payoff E w r u q t := by
  have j : ∑ e ∈ E, S.value r t (a • p+b • q) e * u e =
      a*(∑ e ∈ E, S.value r t p e * u e) + b*(∑ e ∈ E, S.value r t q e * u e) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [value,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [S.lin t e]
    linarith only [congrArg (· * (price r e * u e)) h]
  unfold payoff
  rw [j,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_fst,Prod.smul_snd,Prod.smul_snd,
    spend_combo,volume_linear w]
  ring
lemma decision_combo (r : I → ℝ) (θ : ℝ) (p : (I → ℝ) × Moment I) (t x y : I → ℝ)
    (a b : ℝ) (_ : a+b=1) :
    S.decision r θ p t (a • x+b • y) =
      a*S.decision r θ p t x + b*S.decision r θ p t y := spend_combo .. 
lemma payoff_cont (E : Finset (I × I)) (w r : I → ℝ) :
    Continuous (fun p : (I × I → ℝ) × ((I → ℝ) × Moment I) × (I → ℝ) =>
      S.payoff E w r p.1 p.2.1 p.2.2) := by
  unfold payoff spend volume value
  apply Continuous.add
  · fun_prop
  refine continuous_finsetSum _ fun e _ => Continuous.mul (Continuous.sub ?_ ?_) ?_
  · fun_prop
  · exact (S.cpair e).comp (by fun_prop :
      Continuous (fun p : (I × I → ℝ) × ((I → ℝ) × Moment I) × (I → ℝ) =>
        (p.2.2,p.2.1.2)))
  · fun_prop
lemma decision_cont (r : I → ℝ) (θ : ℝ) :
    Continuous (fun p : ((I → ℝ) × Moment I) × (I → ℝ) × (I → ℝ) =>
      S.decision r θ p.1 p.2.1 p.2.2) := by
  unfold decision coeff
  refine continuous_finsetSum _ fun i _ => ?_
  have e : Continuous (fun p : ((I → ℝ) × Moment I) × (I → ℝ) × (I → ℝ) =>
      S.diag p.2.1 i p.1.2) := (S.cdiag i).comp (by fun_prop :
        Continuous (fun p : ((I → ℝ) × Moment I) × (I → ℝ) × (I → ℝ) => (p.2.1,p.1.2)))
  fun_prop
def ceiling (w : I → ℝ) := (∑ i, w i)+1
def Chooses (S : Tester I) (E : Finset (I × I)) (r : I → ℝ) (θ : ℝ)
    (c t : I → ℝ) (Q : Moment I) : Prop :=
  ∀ i : I, (0 < t i → ∃ j, r i = r j ∧
    (∀ a, (i,a) ∈ E → (j,a) ∈ E) ∧ (∀ a, (a,i) ∈ E → (a,j) ∈ E) ∧
    2*S.diag t j Q+r j+c j ≤ θ) ∧
    (t i < 1 → θ ≤ 2*S.diag t i Q+r i+c i)
lemma chooses_self (E : Finset (I × I)) (r : I → ℝ) (θ : ℝ)
    (c t : I → ℝ) (Q : Moment I) (ht : t ∈ Set.Icc 0 (fun _ => 1))
    (best : ∀ z ∈ Set.Icc 0 (fun _ => 1),
      S.decision r θ (c,Q) t z ≤ S.decision r θ (c,Q) t t) :
    S.Chooses E r θ c t Q := by
  intro i
  have a := box_best univ (S.coeff r θ (c,Q) t) t ht best (mem_univ i)
  simp only [coeff,mul_one] at a
  constructor
  · intro b
    have k := nonneg_of_mul_nonneg_left a.2 b
    exact ⟨i,rfl,fun _ => id,fun _ => id,by linarith only [k]⟩
  · intro b
    by_contra! lt
    linarith only [a.1,mul_pos (sub_pos.mpr lt) (sub_pos.mpr b)]
structure Equil (S : Tester I) (E : Finset (I × I)) (w r : I → ℝ) (θ : ℝ)
    (u : I × I → ℝ) (c t : I → ℝ) (Q : Moment I) : Prop where
  pw : ∀ i, 0 < w i
  nr : ∀ i, 0 ≤ r i
  box : u ∈ Set.Icc 0 (fun _ => ceiling w)
  fe : c ∈ fees w (ceiling w)
  gr : Q ∈ domain w (ceiling w)
  cube : t ∈ Set.Icc 0 (fun _ => 1)
  primal : ∀ v ∈ Set.Icc 0 (fun _ => ceiling w),
      S.payoff E w r v (c,Q) t ≤ S.payoff E w r u (c,Q) t
  dual : ∀ d ∈ fees w (ceiling w), ∀ R ∈ domain w (ceiling w),
      S.payoff E w r u (c,Q) t ≤ S.payoff E w r u (d,R) t
  threshold : S.Chooses E r θ c t Q
lemma ceiling_pos (pw : ∀ i, 0 < w i) : 0 < ceiling w := by
  unfold ceiling
  exact add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => (pw i).le) zero_lt_one
lemma play (E : Finset (I × I)) (pw : ∀ i, 0 < w i) (nr : ∀ i, 0 ≤ r i) (θ : ℝ) :
    ∃ u c t Q, S.Equil E w r θ u c t Q := by
  have pc := (ceiling_pos pw).le
  obtain ⟨u,h,⟨c,Q⟩,⟨a,b⟩,t,l,u1,d1,t1⟩ := saddle_point
    (Set.Icc 0 (fun _ : I × I => ceiling w)) (fees w (ceiling w) ×ˢ domain w (ceiling w))
    (Set.Icc 0 (fun _ : I => (1:ℝ))) (convex_Icc ..)
    ((fees_convex ..).prod (domain_convex ..)) (convex_Icc ..)
    isCompact_Icc ((fees_compact pw _).prod (domain_compact pw _)) isCompact_Icc
    ⟨0,le_rfl,fun _ => pc⟩ ⟨(0,0),fees_zero w pc,domain_zero w pc⟩
    ⟨0,le_rfl,fun _ => zero_le_one⟩
    (S.payoff E w r) (S.decision r θ) (S.payoff_cont ..) (S.decision_cont ..)
    (S.payoff_left E w r) (S.payoff_right E w r) (S.decision_combo r θ)
  exact ⟨u,c,t,Q,pw,nr,h,a,b,l,u1,fun d hd R hR => d1 (d,R) ⟨hd,hR⟩,
    S.chooses_self E r θ c t Q l t1⟩
variable {S}
lemma Equil.lower (h : S.Equil E w r θ u c t Q) :
    spend w c + volume w Q ≤ S.payoff E w r u (c,Q) t := by
  have p := h.primal 0 ⟨le_rfl,fun _ => (ceiling_pos h.pw).le⟩
  simpa [payoff] using p
lemma Equil.upper (h : S.Equil E w r θ u c t Q) :
    S.payoff E w r u (c,Q) t ≤ (∑ i, w i) - ∑ e ∈ E, u e := by
  have a : (fun _ : I => (1:ℝ)) ∈ fees w (ceiling w) := by
    refine ⟨fun _ => zero_le_one,?_⟩
    simp [spend,ceiling]
  apply (h.dual _ a _ (domain_zero w (ceiling_pos h.pw).le)).trans
  have e : spend w (fun _ => 1) + volume w 0 = ∑ i, w i := by simp [spend,volume]
  rw [payoff,e,sub_eq_add_neg,← sum_neg_distrib,add_le_add_iff_left]
  refine sum_le_sum fun e he => ?_
  simp only [value,price,S.pair_zero]
  have n : 0 ≤ u e := h.box.1 e
  linarith only [mul_nonneg (h.nr e.1) n,mul_nonneg (h.nr e.2) n]
lemma Equil.interior (h : S.Equil E w r θ u c t Q) :
    spend w c < ceiling w ∧ volume w Q < ceiling w ∧ (∑ e ∈ E, u e) < ceiling w := by
  have n : 0 ≤ ∑ e ∈ E, u e := sum_nonneg fun e _ => h.box.1 e
  have a := spend_nn h.pw h.fe.1
  have b := volume_nonneg h.pw h.gr.1
  have y := h.lower.trans h.upper
  unfold ceiling
  exact ⟨by linarith,by linarith,by linarith⟩
lemma Equil.bounds (h : S.Equil E w r θ u c t Q) (e : I × I) (he : e ∈ E) :
    price r e ≤ S.pair t e Q + c e.1 + c e.2 := by
  have v (x : I × I → ℝ) (hx : x ∈ Set.Icc 0 (fun _ => ceiling w)) :
      ∑ i ∈ E, S.value r t (c,Q) i*x i ≤ ∑ i ∈ E, S.value r t (c,Q) i*u i := by
    have a := h.primal x hx
    rwa [payoff,payoff,add_le_add_iff_left] at a
  have a := (box_best E _ _ h.box v he).1
  have l : u e < ceiling w :=
    (single_le_sum (f:=u) (fun i _ => h.box.1 i) he).trans_lt h.interior.2.2
  have b : S.value r t (c,Q) e ≤ 0 :=
    nonpos_of_mul_nonpos_left (by linarith only [a]) (sub_pos.mpr l)
  simp only [value] at b
  linarith only [b]
lemma Equil.value_bound (h : S.Equil E w r θ u c t Q) :
    spend w c + volume w Q ≤ ∑ e ∈ E, price r e * u e := by
  apply h.lower.trans
  have z := (ceiling_pos h.pw).le
  simpa [payoff,spend,volume,value,S.pair_zero] using h.dual _ (fees_zero w z) _ (domain_zero w z)
lemma Equil.charge (h : S.Equil E w r θ u c t Q) {x : I → ℝ} (nx : ∀ i, 0 ≤ x i) :
    ∑ e ∈ E, u e*(x e.1 + x e.2) ≤ spend w x := by
  obtain ⟨a,pa,ok⟩ := fees_raise h.pw h.fe.1 h.interior.1 x nx
  have y := h.dual _ ok _ h.gr
  have g : spend w (c+a • x) = spend w c + a*spend w x := by
    simpa using spend_combo w c x 1 a
  have q : (∑ e ∈ E, S.value r t (c+a • x,Q) e * u e) =
      (∑ e ∈ E, S.value r t (c,Q) e*u e) - a*∑ e ∈ E, u e*(x e.1+x e.2) := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  simp only [payoff,g,q] at y
  apply le_of_mul_le_mul_left _ pa
  linarith only [y]
lemma Equil.test (h : S.Equil E w r θ u c t Q) (x : I → ℝ) :
    ∑ e ∈ E, u e*S.pair t e (pureM x) ≤ volume w (pureM x) := by
  obtain ⟨a,pa,ok⟩ := domain_raise h.pw h.gr.1 h.interior.2.1 x
  have y := h.dual _ h.fe _ ok
  have g : volume w (Q+a • pureM x) = volume w Q+a*volume w (pureM x) := by
    simpa using volume_linear w Q (pureM x) 1 a
  have q : (∑ e ∈ E, S.value r t (c,Q+a • pureM x) e * u e) =
      (∑ e ∈ E, S.value r t (c,Q) e*u e) - a*∑ e ∈ E, u e*S.pair t e (pureM x) := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    have l : S.pair t e (Q+a • pureM x) = S.pair t e Q+a*S.pair t e (pureM x) := by
      simpa using S.lin t e Q (pureM x) 1 a
    simp only [value,l]
    ring
  simp only [payoff,g,q] at y
  apply le_of_mul_le_mul_left _ pa
  linarith only [y]
end Tester
end
end Game617
namespace Game617
open Finset
open scoped Classical
noncomputable section
namespace Projected
variable {I : Type} [Fintype I] {σ b a s : ℝ} {w t x y : I → ℝ} {Q : Moment I} {i j : I}
def root (b s : ℝ) := 1 / (b+Real.sqrt (b*(b-s)))
lemma root_pos (hb : 0 < b) (s : ℝ) : 0 < b+Real.sqrt (b*(b-s)) := by positivity
lemma identity (hb : 0 < b) (u : s ≤ b) :
    2*root b s - s*(root b s)^2 = 1/b := by
  have h := root_pos hb s
  have e := Real.sq_sqrt (mul_nonneg hb.le (sub_nonneg.mpr u))
  unfold root
  field_simp
  linarith only [e]
def square (w t : I → ℝ) := ∑ i, w i * (t i)^2
def dot (w t x : I → ℝ) := ∑ i, w i * t i * x i
def width (σ : ℝ) (w t : I → ℝ) := max σ (square w t)
def coeff (σ : ℝ) (w t : I → ℝ) := root (width σ w t) (square w t)
def adjust (σ : ℝ) (w t x : I → ℝ) :=
  fun i => x i - coeff σ w t * t i * dot w t x
lemma positive (hs : 0 < σ) (w t : I → ℝ) : 0 < width σ w t :=
  lt_of_lt_of_le hs (le_max_left ..)
lemma square_le (σ : ℝ) (w t : I → ℝ) : square w t ≤ width σ w t := le_max_right ..
lemma normalized (hs : 0 < σ) (w t : I → ℝ) :
    2*coeff σ w t - square w t*(coeff σ w t)^2 = 1/width σ w t :=
  identity (positive hs _ _) (square_le ..)
lemma dot_comm (w x y : I → ℝ) : dot w x y = dot w y x :=
  sum_congr rfl fun i hi => by ring
lemma self_dot (w x : I → ℝ) : dot w x x = square w x :=
  sum_congr rfl fun i hi => by ring
lemma right (σ : ℝ) (w t x y : I → ℝ) :
    dot w x (adjust σ w t y) =
      dot w x y - coeff σ w t * dot w t y * dot w t x := by
  simp only [dot,adjust]
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => by ring
lemma symmetry (σ : ℝ) (w t x y : I → ℝ) :
    dot w (adjust σ w t x) y = dot w x (adjust σ w t y) := by
  rw [dot_comm,right,right,dot_comm w y x]
  ring
lemma square_adjust (hs : 0 < σ) (w t x : I → ℝ) :
    square w (adjust σ w t x) = square w x - (dot w t x)^2 / width σ w t := by
  rw [← self_dot,right,dot_comm,right,right,self_dot,self_dot]
  have h := normalized hs w t
  simp only [div_eq_mul_inv] at *
  linarith only [congrArg (· * (dot w t x)^2) h]
lemma inner_width (hs : 0 < σ) (w t x : I → ℝ) :
    (dot w t (adjust σ w t x))^2 =
      (width σ w t-square w t)*((dot w t x)^2/width σ w t) := by
  have h := normalized hs w t
  have q : (width σ w t) * (width σ w t)⁻¹ = 1 := mul_inv_cancel₀ (positive hs _ _).ne'
  rw [right,self_dot]
  simp only [div_eq_mul_inv] at *
  linarith only [congrArg (· * (square w t*(dot w t x)^2)) h,congrArg (· * (dot w t x)^2) q]
def quad (v : I → ℝ) (Q : Moment I) := ∑ i, ∑ j, v i * v j * Q i j
lemma quad_linear (v : I → ℝ) : LinearTest (quad v) := by
  intro A B a b
  unfold quad
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
lemma quad_pure (v x : I → ℝ) : quad v (pureM x) = (∑ i, v i*x i)^2 := by
  rw [pow_two,sum_mul]
  unfold quad pureM
  exact sum_congr rfl fun i hi => by
    rw [mul_sum]; exact sum_congr rfl fun j hj => by ring
def vec (σ : ℝ) (w t : I → ℝ) (i j : I) :=
  (if j=i then 1 else 0) - coeff σ w t * t i * (w j*t j)
lemma vec_sum (σ : ℝ) (w t x : I → ℝ) (i : I) :
    ∑ j, vec σ w t i j*x j = adjust σ w t x i := by
  simp only [vec,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,
    ite_true,adjust,dot,mul_sum,mul_assoc]
lemma vec_cont (hs : 0 < σ) (w : I → ℝ) (i j : I) :
    Continuous (fun t => vec σ w t i j) := by
  have d : Continuous (fun t => square w t) := by unfold square; fun_prop
  have e : Continuous (fun t => width σ w t) := by unfold width; fun_prop
  have u : Continuous (fun t => coeff σ w t) := by
    unfold coeff root
    exact continuous_const.div (by fun_prop) (fun t => (root_pos (positive hs _ _) _).ne')
  unfold vec
  fun_prop
def testing (hs : 0 < σ) (w : I → ℝ) : Tester I where
  diag t i := quad (vec σ w t i)
  pair t e := quad (vec σ w t e.1 + vec σ w t e.2)
  lin _ _ := quad_linear _
  cdiag i := by
    unfold quad
    have c (j : I) : Continuous (fun p : (I → ℝ) × Moment I => vec σ w p.1 i j) :=
      (vec_cont hs w i j).comp continuous_fst
    fun_prop
  cpair e := by
    simp only [quad,Pi.add_apply]
    have c (i j : I) : Continuous (fun p : (I → ℝ) × Moment I => vec σ w p.1 i j) :=
      (vec_cont hs w i j).comp continuous_fst
    fun_prop
lemma diag_on (hs : 0 < σ) (w t : I → ℝ) (i : I) (x : I → ℝ) :
    (testing hs w).diag t i (pureM x) = (adjust σ w t x i)^2 := by
  simp only [testing,quad_pure,vec_sum]
lemma pair_on (hs : 0 < σ) (w t : I → ℝ) (e : I × I) (x : I → ℝ) :
    (testing hs w).pair t e (pureM x) =
      (adjust σ w t x e.1+adjust σ w t x e.2)^2 := by
  simp only [testing,quad_pure,Pi.add_apply,add_mul,sum_add_distrib,vec_sum]
lemma diag_linear (hs : 0 < σ) (w t : I → ℝ) (i : I) :
    LinearTest ((testing hs w).diag t i) := quad_linear _
lemma diag_pos (hs : 0 < σ) (w t : I → ℝ) (h : Gram Q) (i : I) :
    0 ≤ (testing hs w).diag t i Q :=
  h.check _ (diag_linear hs w t i) fun x => by rw [diag_on]; exact sq_nonneg _
lemma pair_le (hs : 0 < σ) (w t : I → ℝ) (h : Gram Q) (e : I × I) :
    (testing hs w).pair t e Q ≤ 2*(testing hs w).diag t e.1 Q +
      2*(testing hs w).diag t e.2 Q := by
  apply sub_nonneg.mp
  apply h.check (fun Q => 2*(testing hs w).diag t e.1 Q + 2*(testing hs w).diag t e.2 Q -
      (testing hs w).pair t e Q)
  · intro A B a b
    dsimp only
    rw [diag_linear hs w t e.1,diag_linear hs w t e.2,(testing hs w).lin t e]
    ring
  intro x
  rw [diag_on,diag_on,pair_on]
  linarith only [sq_nonneg (adjust σ w t x e.1-adjust σ w t x e.2)]
variable {E : Finset (I × I)} {u v : I × I → ℝ} {r c : I → ℝ} {θ : ℝ}
lemma primal {hs : 0 < σ} (h : (testing hs w).Equil E w r θ u c t Q)
    (p : I → ℝ) (integ : ∀ y : I → ℝ, (∑ i, p i*y i) = ∑ e ∈ E, v e*(y e.1+y e.2))
    (null : ∀ e ∈ E, u e = 0 → v e = 0) :
    (∑ i, (p i)^2/w i) - (∑ i, p i*t i)^2/width σ w t ≤ ∑ e ∈ E, (v e)^2/u e := by
  let x := fun i => p i / w i
  let z := adjust σ w t x
  let y := adjust σ w t z
  have dx (y : I → ℝ) : dot w x y = ∑ i, p i*y i :=
    sum_congr rfl fun i _ => by unfold x; have := h.pw i; field_simp
  have nx : square w x = ∑ i, (p i)^2/w i := by
    exact sum_congr rfl fun i _ => by unfold x; have := h.pw i; field_simp
  have cost : square w z = ∑ i, p i*y i := by
    rw [← dx,← self_dot]
    exact symmetry σ w t x z
  have le := h.test z
  rw [volume_pure] at le
  simp only [pair_on] at le
  have b : 2*(∑ e ∈ E, v e*(y e.1+y e.2)) ≤
      ∑ e ∈ E, (v e)^2/u e + ∑ e ∈ E, u e*(y e.1+y e.2)^2 := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro e he
    have nu : 0 ≤ u e := h.box.1 _
    rcases nu.eq_or_lt with a|a
    · rw [null _ he a.symm,← a]; simp
    field_simp
    linarith only [sq_nonneg (v e-u e*(y e.1+y e.2))]
  rw [← integ,← cost] at b
  change (∑ e ∈ E, u e*(y e.1+y e.2)^2) ≤ square w z at le
  rw [← nx,← dx,dot_comm,← square_adjust hs]
  change square w z ≤ _
  linarith only [le,b]
variable {C H L : Finset I} {f κ d : ℝ}
def vol (w : I → ℝ) (C : Finset I) (Q : Moment I) := ∑ i ∈ C, w i * Q i i
omit [Fintype I] in
lemma vol_linear (w : I → ℝ) (C : Finset I) : LinearTest (vol w C) := by
  intro A B a b
  unfold vol
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp [mul_add,mul_left_comm]
def focused (C : Finset I) (x : I → ℝ) := ∀ i ∉ C, x i = 0
lemma focus {σ : ℝ} (ht : focused C t) (hx : focused C x) (w : I → ℝ) :
    focused C (adjust σ w t x) := by
  intro j hj
  simp [adjust,ht _ hj,hx _ hj]
lemma dot_cut (w x : I → ℝ) (hy : focused C y) :
    dot w x y = ∑ i ∈ C, w i*x i*y i := by
  exact (sum_subset (subset_univ C) fun i _ hi => by rw [hy i hi,mul_zero]).symm
lemma square_cut (w : I → ℝ) (hy : focused C y) :
    square w y = ∑ i ∈ C, w i*(y i)^2 := by
  exact (sum_subset (subset_univ C) fun i _ hi => by rw [hy i hi]; ring).symm
omit [Fintype I] in
lemma weighted_Cauchy (pw : ∀ i, 0 < w i) (y : I → ℝ) (H : Finset I) :
    (∑ i ∈ H, w i*y i)^2 ≤ (∑ i ∈ H, w i) * ∑ i ∈ H, w i*(y i)^2 := by
  rcases H.eq_empty_or_nonempty with e|ne
  · simp [e]
  have p := fun (i : I) (_ : i ∈ H) => pw i
  have q := (div_le_iff₀ (sum_pos p ne)).mp
    (sq_sum_div_le_sum_sq_div H (fun i => w i*y i) p)
  rw [mul_comm]
  apply q.trans_eq
  congr 1
  exact sum_congr rfl fun i _ => by have := pw i; field_simp
lemma linear_square (pw : ∀ i, 0 < w i) (x : I → ℝ)
    (h : focused C y) (pk : 0 < κ) (d : ℝ) :
    2*d * dot w x y ≤ d^2 * vol w C (pureM x)/κ + κ*square w y := by
  rw [dot_cut w x h,square_cut w h,vol,mul_sum,mul_sum,sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold pureM
  field_simp
  linarith only [mul_nonneg (pw i).le (sq_nonneg (d*x i-κ*y i))]
lemma vector_bound (_hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (pd : 0 < d)
    (bound : ∀ v, focused H v →
      (∑ j ∈ H, w j*v j)^2 + κ * square w (adjust σ w t v) ≤ d * square w v)
    (i : I) (x : I → ℝ) :
    (∑ j ∈ H, w j*(adjust σ w t x i+adjust σ w t x j)^2) ≤
      d*((adjust σ w t x i)^2+vol w C (pureM x)/κ) := by
  let y := adjust σ w t x
  let v := fun j => if j ∈ H then y i + y j else 0
  have vh : focused H v := fun _ e => if_neg e
  have vC : focused C v := fun j e => vh _ (fun z => e (h z))
  have vi (j : I) (hj : j ∈ H) : v j = y i + y j := if_pos hj
  have weight : (∑ j ∈ H, w j*(y i+y j)^2) = square w v := by
    rw [square_cut w vh]
    exact sum_congr rfl fun j hj => by rw [vi j hj]
  have e : square w v = y i*(∑ j ∈ H, w j*v j) + dot w x (adjust σ w t v) := by
    rw [← symmetry,show adjust σ w t x = y from rfl,dot_cut w y vh,mul_sum,
      ← sum_add_distrib,square_cut w vh]
    exact sum_congr rfl fun j hj => by rw [vi j hj]; ring
  have q := linear_square pw x (focus (σ:=σ) ht vC w) pk d
  change (∑ j ∈ H, w j*(y i+y j)^2) ≤ d*((y i)^2+_)
  rw [weight]
  apply le_of_mul_le_mul_left _ pd
  rw [mul_div_assoc] at q
  linarith only [q,bound v vh,sq_nonneg (d*y i - ∑ j ∈ H, w j*v j),
    congrArg (fun z => 2*d*z) e]
lemma gram_bound (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (pd : 0 < d)
    (bound : ∀ v, focused H v →
      (∑ j ∈ H, w j*v j)^2 + κ * square w (adjust σ w t v) ≤ d * square w v)
    (i : I) (hq : Gram Q) :
    ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q ≤
      d * ((testing hs w).diag t i Q + vol w C Q / κ) := by
  apply sub_nonneg.mp
  apply hq.check (fun Q => d * ((testing hs w).diag t i Q + vol w C Q / κ) -
      ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q)
  · intro A B a b
    dsimp only
    have e : ∑ j ∈ H, w j * (testing hs w).pair t (i,j) (a • A + b • B) =
        a*(∑ j ∈ H, w j * (testing hs w).pair t (i,j) A) +
        b*(∑ j ∈ H, w j * (testing hs w).pair t (i,j) B) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [(testing hs w).lin t (i,j)]; ring
    rw [e,diag_linear hs w t i,vol_linear w C]
    ring
  intro x
  simp only [diag_on,pair_on,sub_nonneg]
  exact vector_bound hs pw ht h pk pd bound i x
lemma plain (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (i : I) (hq : Gram Q) :
    ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q ≤
      ((∑ j ∈ H, w j)+κ) * ((testing hs w).diag t i Q + vol w C Q/κ) := by
  have n : 0 ≤ ∑ j ∈ H, w j := sum_nonneg fun j _ => (pw j).le
  refine gram_bound hs pw ht h pk (by positivity) ?_ i hq
  intro v hv
  have e := weighted_Cauchy pw v H
  rw [← square_cut w hv] at e
  rw [square_adjust hs]
  linarith only [e,mul_nonneg pk.le (div_nonneg (sq_nonneg (dot w t v)) (positive hs w t).le)]
lemma sharp (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (cap : width σ w t ≤ b) (ku : κ ≤ b)
    (on : ∀ j ∈ H, t j = 1) (i : I) (hq : Gram Q) :
    let f := ∑ j ∈ H, w j
    ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q ≤
      (f+κ*(1-f/b)) * ((testing hs w).diag t i Q + vol w C Q/κ) := by
  intro f
  have n : 0 ≤ f := sum_nonneg fun j _ => (pw j).le
  have pb := pk.trans_le ku
  have m := sub_nonneg.mpr ((div_le_one pb).mpr ku)
  have d : 0 < f+κ*(1-f/b) := by
    rw [show f+κ*(1-f/b) = κ + (1-κ/b)*f by ring]
    exact add_pos_of_pos_of_nonneg pk (mul_nonneg m n)
  refine gram_bound hs pw ht h pk d ?_ i hq
  intro v hv
  have e := weighted_Cauchy pw v H
  rw [← square_cut w hv] at e
  have j : dot w t v = ∑ i ∈ H, w i*v i := by
    rw [dot_cut w t hv]
    exact sum_congr rfl fun j hj => by simp [on j hj]
  have y := div_le_div_of_nonneg_left (sq_nonneg (dot w t v)) (positive hs _ _) cap
  rw [square_adjust hs]
  rw [← j] at e ⊢
  change _ ≤ f * square w v at e
  have z := mul_le_mul_of_nonneg_left e m
  simp only [div_eq_mul_inv] at z y ⊢
  linarith only [z,mul_le_mul_of_nonneg_left y pk.le]
lemma off (hs : 0 < σ) (w : I → ℝ) (h : Gram Q) (i : I) (ti : t i = 0) :
    (testing hs w).diag t i Q ≤ Q i i := by
  apply sub_nonneg.mp
  apply h.check (fun R => R i i - (testing hs w).diag t i R)
  · intro A B a b
    dsimp only
    rw [diag_linear hs w t i]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  intro x
  simp only [diag_on,adjust,ti,mul_zero,zero_mul,sub_zero,pureM,pow_two,sub_self,le_refl]
lemma control (hs : 0 < σ) (_pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : Gram Q) :
    ∑ i ∈ C, w i * (testing hs w).diag t i Q ≤ vol w C Q := by
  apply sub_nonneg.mp
  apply h.check (fun R => vol w C R - ∑ i ∈ C, w i * (testing hs w).diag t i R)
  · intro A B a b
    dsimp only
    rw [vol_linear w C]
    have e : ∑ j ∈ C, w j * (testing hs w).diag t j (a • A+b • B) =
        a*(∑ j ∈ C, w j * (testing hs w).diag t j A)+
        b*(∑ j ∈ C, w j * (testing hs w).diag t j B) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [diag_linear hs w t j]; ring
    rw [e]; ring
  intro x
  simp only [diag_on,vol,pureM,← pow_two,sub_nonneg]
  have a : square w (adjust σ w t x) ≤ square w x := by
    rw [square_adjust hs]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (positive hs _ _).le)
  unfold square at a
  rw [← sum_sdiff (subset_univ C),← sum_sdiff (subset_univ C)
    (f:=fun i => w i*(x i)^2)] at a
  have e : ∑ i ∈ univ\C, w i*(adjust σ w t x i)^2 = ∑ i ∈ univ\C, w i*(x i)^2 := by
    exact sum_congr rfl fun i hi => by simp [adjust,ht _ (mem_sdiff.mp hi).2]
  rwa [e,add_le_add_iff_left] at a
lemma split (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : Gram Q) (s : Disjoint L C) :
    (∑ i ∈ L, w i * (testing hs w).diag t i Q) + vol w C Q ≤ volume w Q := by
  have a : vol w (L∪C) Q ≤ volume w Q := sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ => mul_nonneg (pw i).le (h.diag i))
  apply le_trans _ a
  unfold vol
  rw [sum_union s]
  exact add_le_add_left (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
    (off hs w h i (ht _ (disjoint_left.mp s hi))) (pw i).le)) _
lemma unaltered (σ : ℝ) (w : I → ℝ) (dis : ∀ i, t i=0 ∨ x i=0) :
    adjust σ w t x = x := by
  have e : dot w t x = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rcases dis i with a|a <;> simp [a]
  funext i; simp [adjust,e]
lemma outside_test {hs : 0 < σ} (h : (testing hs w).Equil E w r θ u c t Q)
    (x : I → ℝ) (dis : ∀ i, t i=0 ∨ x i=0) :
    ∑ e ∈ E, u e*(x e.1+x e.2)^2 ≤ square w x := by
  have q := h.test x
  simp only [pair_on,unaltered σ w dis,volume_pure] at q
  exact q
def norm (hs : 0 < σ) (w t c : I → ℝ) (Q : Moment I) :=
  fun i => (testing hs w).diag t i Q + c i
def budget (w c : I → ℝ) (C : Finset I) (Q : Moment I) :=
  vol w C Q + ∑ j ∈ C, w j * c j
variable {hs : 0 < σ}
lemma norm_nn (h : (testing hs w).Equil E w r θ u c t Q) (i : I) :
    0 ≤ norm hs w t c Q i :=
  add_nonneg (diag_pos hs w t h.gr.1 i) (h.fe.1 i)
lemma low (h : (testing hs w).Equil E w r θ u c t Q) (hi : t i < 1) :
    θ ≤ 2*norm hs w t c Q i + r i := by
  unfold norm
  linarith only [(h.threshold i).2 hi,h.fe.1 i]
lemma clear (h : (testing hs w).Equil E w r θ u c t Q) (lt : θ < 1/2)
    (hi : 0 < t i) (hj : 0 < t j) : (i,j) ∉ E := by
  intro e
  obtain ⟨x,_,m,_,a⟩ := (h.threshold i).1 hi
  obtain ⟨y,_,_,n,f⟩ := (h.threshold j).1 hj
  have b := h.bounds _ (n _ (m _ e))
  unfold Tester.price at b
  dsimp only at b
  have d := pair_le hs w t h.gr.1 (x,y)
  dsimp only at d
  linarith only [a,f,b,d,lt]
lemma used (h : (testing hs w).Equil E w r θ u c t Q) (ht : focused C t) :
    ∑ i ∈ C, w i*norm hs w t c Q i ≤ budget w c C Q := by
  simp only [norm,budget,mul_add,sum_add_distrib]
  exact add_le_add_left (control hs h.pw ht h.gr.1) _
lemma expense (h : (testing hs w).Equil E w r θ u c t Q) (ht : focused C t)
    (s : Disjoint L C) :
    (∑ i ∈ L, w i*norm hs w t c Q i)+budget w c C Q ≤
      ∑ e ∈ E, Tester.price r e * u e := by
  have a : (∑ i ∈ L∪C, w i*c i) ≤ spend w c :=
    sum_le_sum_of_subset_of_nonneg (subset_univ ..)
      (fun i _ _ => mul_nonneg (h.pw i).le (h.fe.1 i))
  rw [sum_union s] at a
  simp only [norm,budget,mul_add,sum_add_distrib]
  linarith only [a,split hs h.pw ht h.gr.1 s,h.value_bound]
lemma size (h : (testing hs w).Equil E w r θ u c t Q) (ht : focused C t)
    (sc : ∑ i ∈ C, w i ≤ b) (sb : σ ≤ b) : width σ w t ≤ b := by
  refine max_le sb ?_
  rw [square_cut w ht]
  refine le_trans (sum_le_sum ?_) sc
  intro i _
  exact mul_le_of_le_one_right (h.pw i).le (pow_le_one₀ (h.cube.1 i) (h.cube.2 i))
lemma adjust_fee (h : (testing hs w).Equil E w r θ u c t Q)
    (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) (kd : κ ≤ d) (fd : (∑ j ∈ H, w j) ≤ d)
    (bound : (∑ j ∈ H, w j*(testing hs w).pair t (i,j) Q) ≤
      d*((testing hs w).diag t i Q+vol w C Q/κ)) :
    (∑ j ∈ H, w j * Tester.price r (i,j)) ≤
      d*(norm hs w t c Q i+budget w c C Q/κ) := by
  have q (j : I) (hj : j ∈ H) :
      w j * Tester.price r (i,j) ≤ w j*(testing hs w).pair t (i,j) Q+w j*c i+w j*c j := by
    have u := mul_le_mul_of_nonneg_left (h.bounds _ (miss _ hj)) (h.pw j).le
    dsimp only at u
    linarith only [u]
  have p := sum_le_sum q
  rw [sum_add_distrib,sum_add_distrib,← sum_mul] at p
  have a : (∑ j ∈ H, w j*c j) ≤ (∑ j ∈ C, w j*c j) :=
    sum_le_sum_of_subset_of_nonneg sub fun j _ _ => mul_nonneg (h.pw _).le (h.fe.1 _)
  have b : (∑ j ∈ C, w j*c j) ≤ d*((∑ j ∈ C, w j*c j)/κ) := by
    rw [← mul_div_assoc,le_div_iff₀ pk,mul_comm]
    exact mul_le_mul_of_nonneg_right kd (sum_nonneg fun j _ => mul_nonneg (h.pw _).le (h.fe.1 _))
  unfold norm budget
  rw [add_div]
  linarith only [p,bound,a,b,mul_le_mul_of_nonneg_right fd (h.fe.1 i)]
lemma rough_price (h : (testing hs w).Equil E w r θ u c t Q)
    (ht : focused C t) (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) :
    (∑ j ∈ H, w j * Tester.price r (i,j)) ≤
      ((∑ j ∈ H, w j)+κ)*(norm hs w t c Q i+budget w c C Q/κ) :=
  adjust_fee h miss sub pk (le_add_of_nonneg_left (sum_nonneg fun j _ => (h.pw j).le))
    (le_add_of_nonneg_right pk.le) (plain hs h.pw ht sub pk i h.gr.1)
lemma sharp_price (h : (testing hs w).Equil E w r θ u c t Q)
    (ht : focused C t) (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) (ku : κ ≤ b) (sc : (∑ i ∈ C, w i) ≤ b) (sb : σ ≤ b)
    (on : ∀ j ∈ H, t j = 1) :
    let f := ∑ j ∈ H, w j
    (∑ j ∈ H, w j * Tester.price r (i,j)) ≤
      (f+κ*(1-f/b))*(norm hs w t c Q i+budget w c C Q/κ) := by
  intro f
  have n : 0 ≤ f := sum_nonneg fun j _ => (h.pw j).le
  have l : f ≤ b := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (h.pw i).le)).trans sc
  have b' := pk.trans_le ku
  have u : κ ≤ f+κ*(1-f/b) := by
    rw [show f+κ*(1-f/b)=κ + f*(1-κ/b) by ring]
    exact le_add_of_nonneg_right (mul_nonneg n (sub_nonneg.mpr ((div_le_one b').mpr ku)))
  have z := le_add_of_nonneg_right (a:=f) (mul_nonneg pk.le
    (sub_nonneg.mpr ((div_le_one b').mpr l)))
  exact adjust_fee h miss sub pk u z (sharp hs h.pw ht sub pk (size h ht sc sb) ku on i h.gr.1)
end Projected
end
end Game617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
open Game617
structure Book (G : Web V) (Y C J : Finset V) (w l g : V → ℝ)
    (δ θ a : ℝ) (D : Arcs V W) : Prop where
  valid : D.Valid G Y w δ
  sub : C ⊆ Y
  sub' : J ⊆ C
  cl : Full G C
  side : ∀ e ∈ D.E, D.fst e ∉ C
  heavy : ∀ e ∈ D.E, D.snd e ∉ C →
    load G Y D.pay (D.fst e) ≤ load G Y D.pay (D.snd e)
  test : ∀ v : V → ℝ, (∀ i ∈ C, v i = 0) →
    (∑ e ∈ D.E, D.wt e*(D.cost v e)^2) ≤ ∑ i ∈ Y, w i*(v i)^2
  positive : Nonneg Y g
  large : ∀ i ∈ Y\J, θ ≤ 2*g i+l i
  allocated : (∑ i ∈ C, w i*g i) ≤ a
  value : (∑ i ∈ Y\C, w i*g i) + a ≤ D.total - ∑ i ∈ Y, D.pay i*l i
  rough : ∀ i ∈ Y, ∀ H ⊆ C, (∀ j ∈ H, ¬ G.link i j) →
    ∀ κ : ℝ, 0 < κ →
      (∑ j ∈ H, w j*(1-l i-l j)) ≤ ((∑ j ∈ H, w j)+κ)*(g i + a/κ)
  sharp : ∀ i ∈ Y, ∀ H ⊆ J, (∀ j ∈ H, ¬ G.link i j) →
    ∀ κ b : ℝ, 0 < κ → κ ≤ b → (∑ i ∈ C, w i) ≤ b → 1-δ ≤ b →
      (∑ j ∈ H, w j*(1-l i-l j)) ≤ denom b κ (∑ j ∈ H, w j)*(g i + a/κ)
  pair : ∀ i ∈ Y, ∀ j ∈ Y, ¬G.link i j → ∀ b : ℝ, 0 < b →
    1-l i-l j ≤ (1+b)*g i+(1+1/b)*g j
namespace Desk
def market (G : Web V) (Y : Finset V) := (Y ×ˢ Y).filter fun e => ¬ G.link e.1 e.2
def stocked (Y : Finset V) (w : V → ℝ) := fun i => if i ∈ Y then w i else 1
def rows (C : Finset V) (p : V → ℝ) (e : V × V) :=
  e.1 ∈ C ∨ (e.2 ∉ C ∧ p e.2 < p e.1)
def select (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p : V → ℝ) :
    Arcs V (V × V) where
  E := (market G Y).filter (fun e => 0 < u e)
  fst := fun e => if rows C p e then e.2 else e.1
  snd := fun e => if rows C p e then e.1 else e.2
  wt := u
variable {u : V × V → ℝ} {i j : V} {θ : ℝ} {J : Finset V}
lemma mem {e : V × V} : e ∈ market G Y ↔ e.1 ∈ Y ∧ e.2 ∈ Y ∧ ¬ G.link e.1 e.2 := by
  simp [market,and_assoc]
lemma ready (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p : V → ℝ) :
    (select G Y C u p).Ready G Y := by
  refine ⟨fun e he => (mem_filter.mp he).2,?_,?_,?_⟩
  · intro e he
    obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
    simp only [select]; split <;> assumption
  · intro e he
    obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
    simp only [select]; split <;> assumption
  · intro e he
    obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
    simp only [select]; split
    · exact mt G.sym a
    · exact a
lemma cost (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p x : V → ℝ) (e : V × V) :
    (select G Y C u p).cost x e = x e.1 + x e.2 := by
  simp only [Arcs.cost,select]
  split
  · exact add_comm ..
  · rfl
lemma funded (nn : Nonneg (market G Y) u) (C : Finset V) (p : V → ℝ) (f : V × V → ℝ) :
    ∑ e ∈ (select G Y C u p).E, f e*u e = ∑ e ∈ market G Y, f e*u e := by
  apply sum_subset (filter_subset ..)
  intro e he a
  have zero := le_antisymm (le_of_not_gt (fun pos => a (mem_filter.mpr ⟨he,pos⟩))) (nn _ he)
  rw [zero,mul_zero]
lemma pay_eq (_nn : Nonneg (market G Y) u) (C : Finset V) (p q : V → ℝ) :
    (select G Y C u p).pay = (select G Y C u q).pay := by
  have g (x : V → ℝ) :
      ∑ i ∈ Y, (select G Y C u p).pay i*x i =
      ∑ i ∈ Y, (select G Y C u q).pay i*x i := by
    rw [Arcs.pay,Arcs.pay,(ready ..).integrate,(ready ..).integrate]
    simp only [cost]
    exact sum_congr rfl fun _ _ => rfl
  funext i
  by_cases h : i ∈ Y
  · simpa [h] using g (fun j => if i=j then 1 else 0)
  · rw [(ready ..).out h,(ready ..).out h]
lemma side (cl : Full G C) {e : V × V} (he : e ∈ (select G Y C u p).E) :
    (select G Y C u p).fst e ∉ C := by
  obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
  simp only [select]
  by_cases h : rows C p e
  · rw [if_pos h]
    rcases h with h|h
    · exact fun m => a (cl _ h _ m)
    · exact h.1
  · rw [if_neg h]; exact (not_or.mp h).1
def priority (G : Web V) (Y C : Finset V) (u : V × V → ℝ) :=
  load G Y (select G Y C u 0).pay
lemma heavy (nn : Nonneg (market G Y) u) (C : Finset V)
    (e : V × V) :
    let D := select G Y C u (priority G Y C u)
    D.snd e ∉ C → load G Y D.pay (D.fst e) ≤ load G Y D.pay (D.snd e) := by
  intro D
  have h : load G Y D.pay = priority G Y C u := by
    unfold D priority
    rw [pay_eq nn C _ 0]
  rw [h]
  simp only [D,select]
  by_cases b : rows C (priority G Y C u) e
  · rw [if_pos b,if_pos b]
    unfold rows at b
    intro a
    exact ((b.resolve_left a).2).le
  · rw [if_neg b,if_neg b]
    unfold rows at b
    intro a
    exact le_of_not_gt (fun h => b (.inr ⟨a,h⟩))
lemma stocked_here {i : V} (h : i ∈ Y) (w : V → ℝ) : stocked Y w i = w i :=
  if_pos h
lemma integrate (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p : V → ℝ)
    (v : V × V → ℝ) (x : V → ℝ) :
    (∑ i ∈ Y, (select G Y C u p).both v i*x i) =
       ∑ e ∈ (select G Y C u p).E, v e*(x e.1+x e.2) := by
  simp only [(ready ..).integrate,cost]
lemma payoff (nn : Nonneg (market G Y) u) (C : Finset V) (p l : V → ℝ) :
    (∑ e ∈ market G Y, Tester.price (stocked Y l) e*u e) =
    (select G Y C u p).total - ∑ i ∈ Y, (select G Y C u p).pay i*l i := by
  rw [← funded nn C p,Arcs.pay,integrate,Arcs.total,← sum_sub_distrib]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨a,b,k⟩ := mem.mp (mem_filter.mp he).1
  rw [Tester.price,stocked_here a,stocked_here b]
  change _ = u e - u e*(l e.1+l e.2)
  ring
variable [Fintype V]
variable {Q : Moment V} {c : V → ℝ} {hs : 0 < 1-δ}
structure Play (G : Web V) (Y C J : Finset V) (w l : V → ℝ) (hs : 0 < 1-δ) (θ : ℝ)
    (u : V × V → ℝ) (c t : V → ℝ) (Q : Moment V) : Prop where
  game : (Projected.testing hs (stocked Y w)).Equil (market G Y) (stocked Y w)
    (stocked Y l) θ u c t Q
  level : θ < 1/2
  sup : C = Y.filter (fun i => 0 < t i)
  top : J = Y.filter (fun i => t i = 1)
namespace Play
variable (h : Play G Y C J w l hs θ u c t Q)
include h
lemma sub : C ⊆ Y := h.sup.symm ▸ filter_subset ..
lemma top_sub : J ⊆ C := by
  rw [h.sup,h.top]
  exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
    (mem_filter.mp hi).2.symm ▸ zero_lt_one⟩
lemma nonneg : Nonneg (market G Y) u := fun e _ => h.game.box.1 e
lemma full : Full G C := by
  rw [h.sup]
  intro i hi j hj
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨d,e⟩ := mem_filter.mp hj
  by_contra f
  exact Projected.clear h.game h.level b e (mem.mpr ⟨a,d,f⟩)
lemma focus : Projected.focused C t := by
  intro i hi
  apply le_antisymm _ (h.game.cube.1 i)
  apply le_of_not_gt
  intro e
  by_cases y : i ∈ Y
  · exact hi (by rw [h.sup]; exact mem_filter.mpr ⟨y,e⟩)
  obtain ⟨j,u,_,_,a⟩ := (h.game.threshold i).1 e
  rw [← u,stocked,if_neg y] at a
  linarith only [a,h.level,h.game.fe.1 j,Projected.diag_pos hs (stocked Y w) t h.game.gr.1 j]
lemma pay (p : V → ℝ) (i : V) (hi : i ∈ Y) : (select G Y C u p).pay i ≤ w i := by
  let v := fun j => if i=j then (1:ℝ) else 0
  have n (j : V) : 0 ≤ v j := by unfold v; split <;> norm_num
  have a := h.game.charge n
  have eq : (∑ e ∈ market G Y, u e*(v e.1+v e.2)) =
     ∑ j ∈ Y, (select G Y C u p).pay j*v j := by
    rw [Arcs.pay,integrate]
    change _ = ∑ e ∈ (select G Y C u p).E, u e*(v e.1+v e.2)
    simp only [mul_comm (u _)]
    exact (funded h.nonneg C p (fun e => v e.1+v e.2)).symm
  rw [eq] at a
  simpa [Game617.spend,v,hi,stocked] using a
lemma test (p v : V → ℝ) (off : ∀ i ∈ C, v i = 0) :
    (∑ e ∈ (select G Y C u p).E, (select G Y C u p).wt e*((select G Y C u p).cost v e)^2)
      ≤ ∑ i ∈ Y, w i*(v i)^2 := by
  let x := fun i => if i ∈ Y then v i else 0
  have dis (i : V) : t i = 0 ∨ x i = 0 := by
    by_cases e : i ∈ C
    · right; simp [x,h.sub e,off i e]
    · exact .inl (h.focus _ e)
  have a := Projected.outside_test h.game x dis
  have r : Projected.square (stocked Y w) x = ∑ i ∈ Y, w i * (v i)^2 := by
    unfold Projected.square
    rw [← sum_subset (subset_univ Y) (fun i _ hi => by simp [x,hi])]
    exact sum_congr rfl fun i hi => by simp [stocked,x,hi]
  rw [r] at a
  apply le_trans _ a
  simp only [cost]
  have b := funded h.nonneg C p (fun e => (x e.1+x e.2)^2)
  apply le_of_eq
  simp only [mul_comm (u _)]
  rw [← b]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
  change u e * _ = _
  simp only [x,if_pos l,if_pos r,mul_comm (u e)]
lemma primal (p : V → ℝ) (v : V × V → ℝ) :
    let D := select G Y C u p
    normCost Y w (D.both v) - (∑ i ∈ Y, D.both v i*t i)^2/
      Projected.width (1-δ) (stocked Y w) t ≤ normCost D.E D.wt v := by
  intro D
  let z := fun e => if e ∈ D.E then v e else 0
  let b := D.both v
  have bz (i : V) (out : i ∉ Y) : b i = 0 :=
    (ready G Y C u p).no_load ((ready G Y C u p).out out) _
  have e (x : V → ℝ) :
      (∑ i, b i*x i) = ∑ e ∈ market G Y, z e*(x e.1+x e.2) := by
    rw [← sum_subset (subset_univ Y) (fun i _ hi => by simp [bz i hi])]
    unfold b D
    rw [integrate]
    simp only [z,D,select,ite_mul,zero_mul]
    rw [sum_filter]
    exact sum_congr rfl fun e he => by simp [he]
  have z0 (e : V × V) (he : e ∈ market G Y) (hu : u e = 0) : z e = 0 := by
    simp [z,D,select,hu]
  have t₁ : (∑ i, (b i)^2/stocked Y w i) = normCost Y w b := by
    rw [← sum_subset (subset_univ Y) (fun i _ hi => by simp [bz i hi])]
    exact sum_congr rfl fun i hi => by rw [stocked_here hi]
  have t₂ : (∑ i, b i*t i) = (∑ i ∈ Y, b i*t i) :=
    (sum_subset (subset_univ Y) (fun i _ hi => by rw [bz i hi,zero_mul])).symm
  have t₃ : (∑ e ∈ market G Y, (z e)^2/u e) = normCost D.E D.wt v := by
    rw [← sum_subset (show D.E ⊆ market G Y from filter_subset ..)
      (fun e _ hi => by simp [z,hi])]
    exact sum_congr rfl fun i hi => by rw [show z i = v i from if_pos hi]; rfl
  have m := Projected.primal h.game b e z0
  rw [t₁,t₂,t₃] at m
  exact m
lemma valid (p : V → ℝ) : (select G Y C u p).Valid G Y w δ := by
  let D := select G Y C u p
  have hD : D.Ready G Y := ready ..
  refine ⟨hD,h.pay p,?_⟩
  intro v nv
  let s := gather D.E D.snd v
  have ns : Nonneg Y s := fun i _ => gather_nn D.snd nv i
  have nn : 0 ≤ ∑ i ∈ Y, D.both v i * t i :=
    sum_nonneg fun i _ => mul_nonneg (Arcs.both_nn nv _) (h.game.cube.1 _)
  have bound : (∑ i ∈ Y, D.both v i * t i) ≤ ∑ i ∈ C, s i := by
    rw [← sum_sdiff h.sub]
    rw [sum_eq_zero (s:=Y\C) (fun i hi => by rw [h.focus i (mem_sdiff.mp hi).2,mul_zero]),zero_add]
    refine sum_le_sum fun i hi => ?_
    have g : gather D.E D.fst v i = 0 := by
      exact sum_eq_zero fun e he => if_neg (fun (eq : D.fst e = i) => side (p:=p) (u:=u) h.full he (eq.symm ▸ hi))
    rw [Arcs.both,Pi.add_apply,g,zero_add]
    exact mul_le_of_le_one_right (ns i (h.sub hi)) (h.game.cube.2 _)
  have ineq : (∑ i ∈ Y, D.both v i*t i)^2 ≤ sq G Y s := by
    apply (pow_le_pow_left₀ nn bound 2).trans
    rw [sq_split G h.sub,sq_full h.full]
    exact le_add_of_nonneg_left (add_nonneg (rect_nn G (ns.mono sdiff_subset)
      (ns.mono sdiff_subset)) (mul_nonneg (by norm_num)
        (rect_nn G (ns.mono h.sub) (ns.mono sdiff_subset))))
  have part : (1-δ)*((∑ i ∈ Y, D.both v i*t i)^2/Projected.width (1-δ) (stocked Y w) t)
      ≤ sq G Y s := by
    apply le_trans _ ineq
    rw [← mul_div_assoc,div_le_iff₀ (Projected.positive hs _ _),mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg _)
  change (1-δ)*normCost Y w (D.both v) ≤ (1-δ)*normCost D.E D.wt v + sq G Y s
  have q := h.primal p v
  dsimp only at q
  unfold D at *
  linarith only [part,mul_le_mul_of_nonneg_left q hs.le]
lemma pair (hi : i ∈ Y) (hj : j ∈ Y) (miss : ¬G.link i j) (b : ℝ) (pb : 0 < b) :
    let g := Projected.norm hs (stocked Y w) t c Q
    1-l i-l j ≤ (1+b)*g i + (1+1/b)*g j := by
  intro g
  let S := Projected.testing hs (stocked Y w)
  have u : S.pair t (i,j) Q ≤ (1+b)*S.diag t i Q + (1+1/b)*S.diag t j Q := by
    apply sub_nonneg.mp
    apply h.game.gr.1.check (fun Q =>
      (1+b)*S.diag t i Q + (1+1/b)*S.diag t j Q-S.pair t (i,j) Q)
    · intro A B a d
      dsimp only [S]
      rw [Projected.diag_linear hs _ t i,Projected.diag_linear hs _ t j,
        (Projected.testing hs _).lin t (i,j)]
      ring
    intro x
    simp only [S,Projected.pair_on,Projected.diag_on]
    field_simp
    linarith only [sq_nonneg (b*Projected.adjust (1-δ) (stocked Y w) t x i -
      Projected.adjust (1-δ) (stocked Y w) t x j)]
  have v := h.game.bounds (i,j) (mem.mpr ⟨hi,hj,miss⟩)
  simp only [Tester.price,stocked_here hi,stocked_here hj] at v
  unfold g Projected.norm
  unfold S at u
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [v,u,mul_nonneg pb.le (h.game.fe.1 i),
    mul_nonneg (inv_pos.mpr pb).le (h.game.fe.1 j)]
lemma book :
    Book G Y C J w l (Projected.norm hs (stocked Y w) t c Q) δ θ
      (Projected.budget (stocked Y w) c C Q) (select G Y C u (priority G Y C u)) := by
  let g := Projected.norm hs (stocked Y w) t c Q
  have eq (H : Finset V) (s : H ⊆ Y) (x : V → ℝ) :
      ∑ i ∈ H, stocked Y w i*x i = ∑ i ∈ H, w i*x i :=
    sum_congr rfl fun i hi => by rw [stocked_here (s hi)]
  have sz (H : Finset V) (s : H ⊆ Y) : ∑ i ∈ H, stocked Y w i = ∑ i ∈ H, w i :=
    sum_congr rfl fun i hi => stocked_here (s hi) _
  have same (H : Finset V) (s : H ⊆ Y) (i : V) (hi : i ∈ Y) :
      (∑ j ∈ H, stocked Y w j * Tester.price (stocked Y l) (i,j)) =
        ∑ j ∈ H, w j*(1-l i-l j) :=
    sum_congr rfl fun j hj => by simp only [Tester.price,stocked_here hi,stocked_here (s hj)]
  refine ⟨h.valid _,h.sub,h.top_sub,h.full,fun e he => side h.full he,fun e _ => heavy h.nonneg C e,
    h.test _,fun i _ => Projected.norm_nn h.game i,?_,?_,?_,?_,?_,fun i hi j hj => h.pair hi hj⟩
  · intro i hi
    have ti : t i < 1 := by
      apply lt_of_le_of_ne (h.game.cube.2 i)
      intro top
      exact (mem_sdiff.mp hi).2 (by rw [h.top]; exact mem_filter.mpr ⟨(mem_sdiff.mp hi).1,top⟩)
    have r := Projected.low h.game ti
    rwa [stocked_here (mem_sdiff.mp hi).1] at r
  · rw [← eq C h.sub]; exact Projected.used h.game h.focus
  · rw [← eq (Y\C) sdiff_subset,← payoff h.nonneg]
    exact Projected.expense h.game h.focus (disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2)
  · intro i hi H sub miss κ pk
    have m : ∀ j ∈ H, (i,j) ∈ market G Y :=
      fun j hj => mem.mpr ⟨hi,h.sub (sub hj),miss j hj⟩
    have r := Projected.rough_price h.game h.focus m sub pk
    rwa [same _ (sub.trans h.sub) i hi,sz _ (sub.trans h.sub)] at r
  · intro i hi H sub miss κ b pk ku ge ub
    have s := sub.trans h.top_sub
    have m : ∀ j ∈ H, (i,j) ∈ market G Y :=
      fun j hj => mem.mpr ⟨hi,h.sub (s hj),miss j hj⟩
    have on (j : V) (hj : j ∈ H) : t j=1 := by
      have a := sub hj
      rw [h.top] at a
      exact (mem_filter.mp a).2
    rw [← sz _ h.sub] at ge
    have r := Projected.sharp_price h.game h.focus m s pk ku ge ub on
    dsimp only at r
    rw [same _ (s.trans h.sub) i hi,sz _ (s.trans h.sub)] at r
    exact r
end Play
end Desk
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
structure Pattern (D : Arcs V W) (G : Web V) (Y C : Finset V) (w : V → ℝ) (δ : ℝ) : Prop
    extends D.Valid G Y w δ where
  sub : C ⊆ Y
  cl : Full G C
  side : ∀ e ∈ D.E, D.fst e ∉ C
  heavy : ∀ e ∈ D.E, D.snd e ∉ C →
    load G Y D.pay (D.fst e) ≤ load G Y D.pay (D.snd e)
  outer : ∀ v : V → ℝ, (∀ i ∈ C, v i = 0) →
    (∑ e ∈ D.E, D.wt e*(D.cost v e)^2) ≤ ∑ i ∈ Y, w i*(v i)^2
lemma Pattern.of_book (h : Book G Y C J w l g δ θ A₀ D) : D.Pattern G Y C w δ :=
  ⟨h.valid,h.sub,h.cl,h.side,h.heavy,h.test⟩
lemma Valid.margin_nn (h : D.Valid G Y w δ) (nf : Nonneg Y f) : 0 ≤ D.margin Y w f :=
  sum_nonneg fun _ hi => mul_nonneg (h.residual _ hi) (nf _ hi)
lemma Pattern.scale (h : D.Pattern G Y C w δ) (d : δ ≤ 1)
    {s : ℝ} (ps : 0 < s) (us : s ≤ 1) : (D.scale s).Pattern G Y C w δ := by
  refine ⟨h.scale_of d ps us,h.sub,h.cl,h.side,?_,?_⟩
  · intro e he hs
    have a (i : V) : load G Y (D.scale s).pay i = s*load G Y D.pay i := by
      simp only [load,scale_pay,mul_sum,mul_assoc]
    rw [a,a]
    exact mul_le_mul_of_nonneg_left (h.heavy e he hs) ps.le
  · intro v on
    apply le_trans _ (h.outer v on)
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (h.pos.nn _ hi) us) (sq_nonneg _)
lemma Pattern.thin (h : D.Pattern G Y C w δ) (d : δ ≤ 1) {q : ℝ} (p : 0 < q)
    (u : q ≤ D.total) :
    ∃ E : Arcs V W, E.Pattern G Y C w δ ∧ E.total = q ∧
      ∀ f, Nonneg Y f → D.margin Y w f ≤ E.margin Y w f := by
  have dz := p.trans_le u
  have g := (div_le_one dz).mpr u
  refine ⟨D.scale (q/D.total),h.scale d (div_pos p dz) g,?_,?_⟩
  · rw [scale_total,div_mul_cancel₀ _ dz.ne']
  intro f nf
  refine sum_le_sum fun i hi => ?_
  rw [scale_pay]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (mul_le_of_le_one_left (h.pay_nn _) g) _) (nf _ hi)
def away (D : Arcs V W) (C : Finset V) (e : W) :=
  if D.snd e ∈ C then 0 else D.wt e
def innerMass (D : Arcs V W) (C : Finset V) := ∑ e ∈ D.E, D.away C e
def inLoad (D : Arcs V W) (C : Finset V) := D.both (D.away C)
lemma Ready.away_bounds (h : D.Ready G Y) (C : Finset V) :
    Nonneg D.E (D.away C) ∧ ∀ e ∈ D.E, D.away C e ≤ D.wt e := by
  constructor <;> intro e he <;> unfold away <;> split
  · exact le_rfl
  · exact h.pos.nn e he
  · exact h.pos.nn e he
  · exact le_rfl
lemma Ready.inner_bounds (h : D.Ready G Y) (C : Finset V) :
    0 ≤ D.innerMass C ∧ D.innerMass C ≤ D.total :=
  ⟨(h.away_bounds C).1.sum,sum_le_sum (h.away_bounds C).2⟩
lemma Ready.in_bounds (h : D.Ready G Y) (C : Finset V) (i : V) :
    0 ≤ D.inLoad C i ∧ D.inLoad C i ≤ D.pay i := by
  obtain ⟨a,b⟩ := h.away_bounds C
  have g (f : W → V) : gather D.E f (D.away C) i ≤ gather D.E f D.wt i := by
    refine sum_le_sum fun e he => ?_
    split
    · exact b _ he
    · exact le_rfl
  exact ⟨both_nn a i,add_le_add (g _) (g _)⟩
lemma Pattern.in_off (h : D.Pattern G Y C w δ) (i : V) (hi : i ∈ C) :
    D.inLoad C i = 0 := by
  unfold inLoad both
  rw [Pi.add_apply]
  have a : gather D.E D.fst (D.away C) i = 0 :=
    sum_eq_zero fun j hj => by simp only [ite_eq_right_iff]; exact fun (e : D.fst j = i) => (h.side _ hj (e.symm ▸ hi)).elim
  have b : gather D.E D.snd (D.away C) i = 0 := by
    apply sum_eq_zero
    intro j _
    split
    · next e => simp [away,e,hi]
    · rfl
  rw [a,b,add_zero]
lemma Pattern.count (h : D.Pattern G Y C w δ) :
    D.total + 3*D.innerMass C ≤ ∑ i ∈ Y\C, w i := by
  let v := fun i => if i ∈ C then (0:ℝ) else 1
  have q := h.outer v (fun i hi => if_pos hi)
  rw [← sum_sdiff h.sub] at q
  have a : ∑ i ∈ C, w i*(v i)^2 = 0 :=
    sum_eq_zero fun i hi => by simp [v,hi]
  have b : ∑ i ∈ Y\C, w i*(v i)^2 = ∑ i ∈ Y\C, w i :=
    sum_congr rfl fun i hi => by simp [v,(mem_sdiff.mp hi).2]
  rw [a,b,add_zero] at q
  apply le_trans _ q
  rw [total,innerMass,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  unfold cost away v
  split_ifs with e j
  all_goals first | exact (h.side _ hi ‹_›).elim | norm_num <;> linarith
def unused (D : Arcs V W) (C : Finset V) (w : V → ℝ) (i : V) :=
  min (D.inLoad C i) (w i-D.pay i)
lemma Pattern.unused_nn (h : D.Pattern G Y C w δ) : Nonneg Y (D.unused C w) :=
  fun i hi => le_min (h.in_bounds C i).1 (h.residual i hi)
lemma Pattern.unused_total (h : D.Pattern G Y C w δ) :
    D.innerMass C ≤ ∑ i ∈ Y\C, D.unused C w i := by
  let S := (Y\C).filter (fun i => w i-D.pay i ≤ D.inLoad C i)
  let v := fun i => if i ∈ S then (1:ℝ) else 0
  let u := fun i => 1-v i
  have on (i : V) (hi : i ∈ C) : v i = 0 :=
    if_neg (fun e => (mem_sdiff.mp (mem_filter.mp e).1).2 hi)
  have eq (i : V) (hi : i ∈ Y) : D.unused C w i =
      w i*(v i)^2 - D.pay i*v i + D.inLoad C i*u i := by
    by_cases b : i ∈ C
    · have k := sub_nonneg.mpr (h.le i hi)
      simp [unused,h.in_off i b,min_eq_left k,u,on i b]
    by_cases e : w i-D.pay i ≤ D.inLoad C i
    · have a : i ∈ S := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,b⟩,e⟩
      simp [unused,u,v,a,min_eq_right e]
    · have a : i ∉ S := fun m => e (mem_filter.mp m).2
      simp [unused,u,v,a,min_eq_left (le_of_not_ge e)]
  have y : (∑ i ∈ Y\C, D.unused C w i) = ∑ i ∈ Y, D.unused C w i := by
    rw [← sum_sdiff h.sub]
    have a : (∑ i ∈ C, D.unused C w i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      simp only [unused,h.in_off i hi,min_eq_left (sub_nonneg.mpr (h.le i (h.sub hi)))]
    rw [a,add_zero]
  rw [y,sum_congr rfl eq,sum_add_distrib,sum_sub_distrib,Arcs.pay,inLoad,h.integrate,h.integrate]
  apply le_trans _ (add_le_add (sub_le_sub (h.outer v on) le_rfl) le_rfl)
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have j : D.cost u i = 2-D.cost v i := by unfold cost u; ring
  rw [j]
  have g : D.cost v i = 0 ∨ D.cost v i = 1 ∨ D.cost v i = 2 := by
    unfold cost v
    split_ifs <;> norm_num
  obtain ⟨n,m⟩ := h.away_bounds C
  rcases g with a|a|a <;> rw [a] <;> linarith only [n i hi,m i hi]
lemma Pattern.in_clique (h : D.Pattern G Y C w δ) :
    ∑ i ∈ C, D.pay i = D.total-D.innerMass C := by
  let v := fun i => if i ∈ C then (1:ℝ) else 0
  have e : ∑ i ∈ Y, D.pay i*v i = ∑ i ∈ C, D.pay i := by
    rw [← sum_sdiff h.sub]
    have a : ∑ i ∈ Y\C, D.pay i*v i = 0 :=
      sum_eq_zero fun i hi => by simp [v,(mem_sdiff.mp hi).2]
    rw [a,zero_add]
    exact sum_congr rfl fun i hi => by simp [v,hi]
  rw [← e,pay,h.integrate,total,innerMass,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [cost,v,if_neg (h.side i hi),away]
  split <;> ring
lemma Pattern.collect (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + 1/2*rect G Y Y (D.inLoad C) D.pay ≤ D.returned G Y := by
  have j (i : V) (hi : i ∈ C) : D.total-D.innerMass C ≤ load G Y D.pay i := by
    rw [← h.in_clique]
    calc
      _ = ∑ z ∈ C, D.pay z * G.hit i z :=
        sum_congr rfl fun z hz => by rw [Web.on (h.cl _ hi _ hz),mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg h.sub
        fun z _ _ => mul_nonneg (h.pay_nn _) (G.nn _ _)
  rw [returned,rect_load,rect_load,gather_sum h.right,inLoad,h.integrate,
    pow_two,show (D.total-D.innerMass C)*(D.total-D.innerMass C) =
      (∑ e ∈ D.E, (D.wt e-D.away C e)*(D.total-D.innerMass C)) by
        rw [← sum_mul,sum_sub_distrib]; rfl,
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases e : D.snd i ∈ C
  · simp only [away,if_pos e,mul_zero,sub_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (j _ e) (h.pos.nn i hi)
  simp only [away,if_neg e,sub_self,zero_mul,zero_add,cost]
  linarith only [mul_le_mul_of_nonneg_left (h.heavy _ hi e) (h.pos.nn _ hi)]
lemma gone_rows (G : Web V) (Y : Finset V) (v : V → ℝ) :
    gone G Y v = ∑ i ∈ Y, ∑ j ∈ Y, v i*v j*(1-G.hit i j) := by
  simp only [gone, pow_two, sq, rect,mul_sub,mul_one,sum_sub_distrib,← mul_sum,← sum_mul]
lemma gone_mono (G : Web V) (nv : Nonneg Y v) (h : ∀ i ∈ Y, v i ≤ w i) :
    gone G Y v ≤ gone G Y w := by
  rw [gone_rows,gone_rows]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (mul_le_mul (h _ hi) (h _ hj) (nv _ hj)
      ((nv _ hi).trans (h _ hi))) (sub_nonneg.mpr (G.ub _ _))
lemma Pattern.recovery (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + 1/2*D.innerMass C^2 ≤
      D.returned G Y + 1/2*gone G Y (w-D.pay) := by
  have a : D.innerMass C ≤ ∑ i ∈ Y, D.unused C w i :=
    h.unused_total.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun i hi _ => h.unused_nn _ hi))
  have b := pow_le_pow_left₀ (h.inner_bounds C).1 a 2
  have e := gone_mono G h.unused_nn (w := w-D.pay) (fun i _ => min_le_right ..)
  have f : sq G Y (D.unused C w) ≤ rect G Y Y (D.inLoad C) D.pay := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (mul_le_mul (min_le_left ..) ((min_le_left ..).trans (h.in_bounds C j).2)
        (h.unused_nn _ hj) (h.in_bounds C i).1) (G.nn _ _)
  unfold gone at *
  linarith only [b,e,f,h.collect]
lemma Pattern.recovery' (h : D.Pattern G Y C w δ) :
    1/3*D.total^2 ≤ D.returned G Y + gone G Y (w-D.pay) := by
  have e : 0 ≤ gone G Y (w-D.pay) :=
    sub_nonneg.mpr (sq_upper G h.residual)
  linarith only [e,h.recovery,sq_nonneg (2*D.total-3*D.innerMass C)]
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
lemma Box.mono (h : Box G X w l δ) (s : ∀ i ∈ X, v i ≤ w i) : Box G X v l δ :=
  fun f nf uf => h f nf (fun i hi => (uf i hi).trans (s _ hi))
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
lemma deep (h : Full (fromGraph N) C) (n : C.card + d = r)
    (sub : C ⊆ Y) (sc : S ⊆ Y\C) (f : Few N Y r a) (q : S.card=d) :
    2*a + d ≤ d^2 + 2*cnt Nᶜ S C := by
  have dj : Disjoint C S := disjoint_right.mpr fun i hi => (mem_sdiff.mp (sc hi)).2
  have cost := f (C∪S) (union_subset sub (sc.trans sdiff_subset))
    (by rw [card_union_of_disjoint dj,q,n])
  rw [mass_union _ dj,complement h] at cost
  have m := mass_upper Nᶜ S
  rw [q] at m
  omega
end Launch
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Loss
variable {z k A E τ T : ℝ} {i : V} {φ : V → ℝ}
lemma empty (G : Web V) (pw : Positive Y w) (δ : ℝ) :
    (Arcs.empty V).Pattern G Y ∅ w δ := by
  refine ⟨Arcs.empty_valid G pw.nn δ,empty_subset _,by simp [Full],
    by simp [Arcs.empty],by simp [Arcs.empty],?_⟩
  intro v _
  simp only [Arcs.empty,sum_empty]
  exact sum_nonneg fun i hi => mul_nonneg (pw.nn _ hi) (sq_nonneg _)
end Loss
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
namespace Upper
variable {q z m : ℝ}
theorem arranged [Fintype W] (h : System G X w l δ (a+1)) (v : D.Pattern G Y C w δ)
    (sub : Y ⊆ X) (n : (∑ i ∈ Y, w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i) :
    ∃ R, Arcs.Early R ∧
      energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
        2*D.total+z^2-11/3*D.total^2 ≤ energy G X w (a+1) := by
  obtain ⟨R,er,s⟩ := v.save_order
  have k := v.ordered_drop sub h.pos.nn a n (R:=R) s
  have t : 0 ≤ D.margin Y w (Arcs.surplus G X w z) :=
    v.margin_nn fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  exact ⟨R,er,by linarith only [k,t,v.recovery']⟩
end Upper
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Strong
variable {c k z T Q F b : ℝ} {h s : V → ℝ}
structure Sample (G : Web V) (Y C : Finset V) (w l h : V → ℝ) (c k T : ℝ) : Prop where
  pos : Positive Y w
  len : ∀ i ∈ Y, 1 ≤ l i
  sub : C ⊆ Y
  cl : Full G C
  mass : (∑ i ∈ C, w i) = c
  other : (∑ i ∈ Y\C, w i) = k
  low : Nonneg (Y\C) h
  high : ∀ i ∈ Y\C, h i ≤ 1
  up : lengthCost Y w l ≤ T
def weighted (w h : V → ℝ) (x : V) := w x * h x
def probe (C : Finset V) (w h : V → ℝ) (x : V) :=
  if x ∈ C then w x else weighted w h x
def fee (G : Web V) (Y C : Finset V) (w h : V → ℝ) :=
  ∑ i ∈ Y\C, weighted w h i * holes G C w i
namespace Sample
lemma inside (i : V) (hi : i ∈ C) : probe C w h i = w i := if_pos hi
lemma outside (i : V) (hi : i ∈ Y\C) : probe C w h i = weighted w h i :=
  if_neg (mem_sdiff.mp hi).2
variable (m : Sample G Y C w l h c k T)
include m
lemma wn : Nonneg (Y\C) (weighted w h) :=
  fun i hi => mul_nonneg (m.pos.nn i (mem_sdiff.mp hi).1) (m.low i hi)
lemma pn : Nonneg Y (probe C w h) := by
  intro i hi
  by_cases g : i ∈ C
  · rw [inside _ g]; exact m.pos.nn _ hi
  have t := mem_sdiff.mpr ⟨hi,g⟩
  rw [outside _ t]
  exact m.wn i t
lemma pu (i : V) (hi : i ∈ Y) : probe C w h i ≤ w i := by
  by_cases g : i ∈ C
  · rw [inside _ g]
  have t := mem_sdiff.mpr ⟨hi,g⟩
  rw [outside _ t]
  exact mul_le_of_le_one_right (m.pos.nn i hi) (m.high _ t)
lemma weight : (∑ i ∈ Y, l i * probe C w h i) =
    c + (∑ i ∈ Y\C, weighted w h i) + lengthCost C w l + extra (Y\C) w l h := by
  have a : (∑ i ∈ C, l i * probe C w h i) = c + lengthCost C w l := by
    rw [← m.mass,lengthCost,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [inside _ hi]; ring
  have b : (∑ i ∈ Y\C, l i * probe C w h i) =
      (∑ i ∈ Y\C, weighted w h i) + extra (Y\C) w l h := by
    rw [extra,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [outside _ hi]; unfold weighted; ring
  rw [← sum_sdiff m.sub,a,b]
  ring
lemma norm : normCost Y w (probe C w h) = c + ∑ i ∈ Y\C, w i*(h i)^2 := by
  rw [normCost,← sum_sdiff m.sub,add_comm,← m.mass]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [inside _ hi]; have := m.pos i (m.sub hi); field_simp
  · refine sum_congr rfl fun i hi => ?_
    rw [outside _ hi]; unfold weighted; have := m.pos i (mem_sdiff.mp hi).1; field_simp
lemma form : sq G Y (probe C w h) =
    sq G (Y\C) (weighted w h) + 2*(c * (∑ i ∈ Y\C, weighted w h i) - fee G Y C w h) + c^2 := by
  rw [sq_split G m.sub,sq_full m.cl,sum_congr rfl (inside (w:=w) (h:=h) (C:=C)),m.mass]
  rw [sq,sq,rect_sym G C,Arcs.rect_eq_of_agree G
      (outside (w:=w) (h:=h) (C:=C) (Y:=Y)) (outside (w:=w) (h:=h) (C:=C) (Y:=Y)),
    Arcs.rect_eq_of_agree G (outside (w:=w) (h:=h) (C:=C) (Y:=Y))
      (inside (w:=w) (h:=h) (C:=C)),rect_load G (Y\C) C,mul_sum _ _ c,fee,← sum_sub_distrib]
  congr 3
  refine sum_congr rfl fun i hi => ?_
  rw [show load G C w i = c - holes G C w i by linarith only [holes_add G C w i,m.mass]]
  ring
lemma bounds : (∑ i ∈ Y\C, weighted w h i) ≤ k ∧
    0 ≤ lengthCost C w l ∧ 0 ≤ extra (Y\C) w l h ∧
    lengthCost C w l + extra (Y\C) w l h ≤ T ∧
    (∑ i ∈ Y\C, weighted w h i)^2 ≤ k * ∑ i ∈ Y\C, w i * (h i)^2 := by
  have p := m.pos.mono (sdiff_subset (s:=Y) (t:=C))
  have a (i : V) (hi : i ∈ Y\C) : 0 ≤ w i*(l i-1) :=
    mul_nonneg (p.nn _ hi) (sub_nonneg.mpr (m.len _ (mem_sdiff.mp hi).1))
  refine ⟨?_,len_nonneg (m.pos.nn.mono m.sub) (fun _ hi => m.len _ (m.sub hi)),
    sum_nonneg fun i hi => mul_nonneg (a i hi) (m.low _ hi),?_,?_⟩
  · rw [← m.other]
    exact sum_le_sum fun i hi => mul_le_of_le_one_right (p.nn _ hi) (m.high _ hi)
  · apply le_trans _ m.up
    have u : lengthCost Y w l = lengthCost C w l + lengthCost (Y\C) w l := by
      rw [add_comm]; exact (sum_sdiff m.sub).symm
    rw [u]
    exact add_le_add le_rfl (sum_le_sum fun i hi => mul_le_of_le_one_right (a i hi) (m.high _ hi))
  · rw [← m.other]
    rcases (Y\C).eq_empty_or_nonempty with e|ne
    · simp [e]
    have l := (div_le_iff₀ (sum_pos p ne)).mp (sq_sum_div_le_sum_sq_div (Y\C) (weighted w h) p)
    rw [mul_comm]
    apply l.trans_eq
    congr 1
    exact sum_congr rfl fun i hi => by unfold weighted; have := p i hi; field_simp
omit m in
lemma charge {a e j t : ℝ} (na : a ≤ k) (ne : 0 ≤ e) (nj : 0 ≤ j) (u : e+j ≤ t) :
    (c+a+e+j)^2 ≤ (c+a)^2+(2*c+t)*e+2*a*e+(2*(c+k)+t)*j := by
  linarith only [mul_le_mul_of_nonneg_right u (add_nonneg ne nj),
    mul_le_mul_of_nonneg_right na nj]
def sqFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)*c-f+u-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*t)
lemma square (p : Pal G Y w l δ) (pd : 0 ≤ δ)
    (ret : 2*(∑ i ∈ Y\C, weighted w h i*s i) - Q ≤ sq G (Y\C) (weighted w h)) :
    (∑ i ∈ Y\C, w i * sqFee δ c k T (lengthCost C w l)
      (holes G C w i) (l i-1) (h i) (s i)) ≤
      (1-δ)*c*(1-c) + δ*(2*c+T)*lengthCost C w l + Q := by
  have t := p _ m.pn
  rw [m.weight,m.form,m.norm] at t
  obtain ⟨a,b,e,j,d⟩ := m.bounds
  have r := charge (c:=c) a b e j
  apply le_trans (b := 2*((1-δ)*c-δ*lengthCost C w l)*(∑ i ∈ Y\C, weighted w h i) -
    2*fee G Y C w h + 2*(∑ i ∈ Y\C, weighted w h i*s i) -
    (1-δ+δ*k)*(∑ i ∈ Y\C, w i*(h i)^2) -
    δ*(2*(c+k)+T)*extra (Y\C) w l h)
  · unfold fee extra
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold sqFee weighted; ring)
  · linarith only [t,ret,mul_le_mul_of_nonneg_left r pd,mul_le_mul_of_nonneg_left d pd]
def boxFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)-f+u-E)-k-(2*(c+k-(1-δ))+T)*t)
lemma box (p : Box G Y w l δ)
    (ret : 2*(∑ i ∈ Y\C, weighted w h i*s i) - Q ≤ sq G (Y\C) (weighted w h)) :
    (∑ i ∈ Y\C, w i * boxFee δ c k T (lengthCost C w l)
      (holes G C w i) (l i-1) (h i) (s i)) ≤
      2*(1-δ)*(1-c) + (2*(c-(1-δ))+T)*lengthCost C w l + Q := by
  have t := p _ m.pn m.pu
  rw [m.weight,m.form] at t
  obtain ⟨a,b,e,j,_⟩ := m.bounds
  have r := charge (c:=c) a b e j
  apply le_trans (b := (2*((1-δ)-lengthCost C w l)-k)*(∑ i ∈ Y\C, weighted w h i) -
    2*fee G Y C w h + 2*(∑ i ∈ Y\C, weighted w h i*s i) -
    (2*(c+k-(1-δ))+T)*extra (Y\C) w l h)
  · unfold fee extra
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold boxFee weighted; ring)
  · linarith only [t,ret,r,mul_le_mul_of_nonneg_right a m.wn.sum]
end Sample
def Free (G : Web V) (X : Finset V) :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬G.link x y
def Prize (G : Web V) (X : Finset V) (s : V → ℝ) (Q : ℝ) :=
  ∀ I ⊆ X, Free G I → (∑ i ∈ I, (s i)^2) ≤ Q
theorem Prize.quad (h : Prize G X s Q) (nw : Nonneg X w) :
    2*(∑ i ∈ X, w i*s i) - Q ≤ sq G X w := by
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
      rw [q]
      apply le_trans (sub_le_sub le_rfl n)
      rw [mul_sum,← sum_sub_distrib]
      exact sum_le_sum fun i _ => by linarith only [sq_nonneg (s i - w i)]
    push Not at free
    obtain ⟨i,hi,j,hj,ne,l⟩ := free
    suffices ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.link x y →
        load G X w y-s y ≤ load G X w x-s x →
        2*(∑ i ∈ X, w i*s i) - Q ≤ sq G X w by
      rcases le_total (load G X w i-s i) (load G X w j-s j) with a|a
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
    have p := ih _ (erase_ssubset hx) (fun I sub => h I (sub.trans (erase_subset ..))) hn
    rw [sq_erase G hx e,sum_erase_eq_sub hx,e,zero_mul,sub_zero] at p
    simp only [Pi.add_apply,add_mul] at p
    rw [sum_add_distrib,sq_add,rect_sym] at p
    unfold u at p
    rw [shift_sq hx hy l,shift_rect G hx hy,shift_total hx hy] at p
    linarith only [p,mul_le_mul_of_nonneg_left less (nw _ hx)]
def cover (G : Web V) (X I : Finset V) :=
  X.filter fun j => ∃ i ∈ I, G.link i j
def Wide (G : Web V) (X : Finset V) (w : V → ℝ) (b : ℝ) :=
  ∀ I ⊆ X, Free G I → (I.card:ℝ)*b ≤ ∑ j ∈ cover G X I, w j
lemma cover_sub (G : Web V) (X I : Finset V) : cover G X I ⊆ X := filter_subset ..
lemma cap_rest {I : Finset V} (cap : Cap G X a) (s : I ⊆ X) (n : Free G I) :
    Cap G (X\cover G X I) (a-I.card) := by
  intro J t g
  have cross (i : V) (hi : i ∈ I) (j : V) (hj : j ∈ J) : ¬ G.link i j :=
    fun e => (mem_sdiff.mp (t hj)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (t hj)).1,i,hi,e⟩)
  have d : Disjoint I J := disjoint_left.mpr fun i hi hj => cross i hi i hj (G.diag i)
  have m := cap (I ∪ J) (union_subset s (t.trans sdiff_subset)) (by
    intro x hx y hy ne
    rcases mem_union.mp hx with xI|xJ <;> rcases mem_union.mp hy with yI|yJ
    · exact n _ xI _ yI ne
    · exact cross _ xI _ yJ
    · exact fun e => cross _ yI _ xJ (G.sym e)
    · exact g _ xJ _ yJ ne)
  rw [card_union_of_disjoint d] at m
  omega
lemma cover_bound {I : Finset V} (G : Web V) (sub : C ⊆ X) (pw : Nonneg X w) :
    (∑ j ∈ cover G X I, w j) ≤ (∑ i ∈ C, w i) + ∑ i ∈ I, load G (X\C) w i := by
  simp only [cover,sum_filter, load]
  rw [← sum_sdiff sub,sum_comm (s:=I),add_comm]
  refine add_le_add (sum_le_sum fun j hj => ?_) (sum_le_sum fun j hj => ?_)
  · split
    · exact le_rfl
    exact pw j (sub hj)
  · have nn : ∀ i ∈ I, 0 ≤ w j * G.hit i j :=
      fun i _ => mul_nonneg (pw _ (mem_sdiff.mp hj).1) (G.nn _ _)
    split
    · rename_i e
      obtain ⟨i,hi,y⟩ := e
      simpa only [Web.on y,mul_one] using single_le_sum nn hi
    exact sum_nonneg nn
variable {I : Finset V}
lemma load_cut (G : Web V) (sub : C ⊆ X) (w : V → ℝ) (x : V) :
    load G (X\C) w x + load G C w x = load G X w x := sum_sdiff sub
lemma Wide.sum (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X)
    (sub : I ⊆ X) (h : Free G I) :
    (∑ i ∈ I, (b-load G (X\C) w i)) ≤ ∑ j ∈ C, w j := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [m I sub h,cover_bound (I:=I) G s pw]
lemma Wide.capped (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X)
    (sub : I ⊆ X) (h : Free G I) (ub : ∀ i ∈ I, t i ≤ max 0 (b-load G (X\C) w i)) :
    (∑ i ∈ I, t i) ≤ ∑ j ∈ C, w j := by
  let J := I.filter fun i => 0 ≤ b-load G (X\C) w i
  have j : J ⊆ I := filter_subset ..
  have d := m.sum pw s (j.trans sub) (fun x hx y hy => h x (j hx) y (j hy))
  apply le_trans (sum_le_sum ub)
  have u : (∑ i ∈ I, max 0 (b-load G (X\C) w i)) = ∑ i ∈ J, (b-load G (X\C) w i) := by
    rw [show J = _ from rfl,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · exact max_eq_right (by assumption)
    exact max_eq_left (le_of_not_ge (by assumption))
  rwa [u]
def net (G : Web V) (X C : Finset V) (w : V → ℝ) (b : ℝ) (i : V) :=
  max 0 (b - load G (X\C) w i)
lemma net_eq (G : Web V) (w : V → ℝ) (s : C ⊆ X) (wt : (∑ j ∈ C,w j) = c)
    (b z : ℝ) (i : V) :
    net G X C w b i = max 0 (c-z+(b-1)-holes G C w i-Arcs.surplus G X w z i) := by
  unfold net Arcs.surplus
  congr 1
  linarith only [wt,holes_add G C w i,load_cut G s w i]
lemma Wide.pair (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X) (cl : Full G C)
    (wt : (∑ i ∈ C,w i) = c) (ix : x ∈ X) (z : ℝ) (mi : ∀ i ∈ X, 1+z ≤ load G X w i) :
    holes G C w x * (c+2*(b-1)-2*z-holes G C w x-Arcs.surplus G X w z x) ≤
      ∑ i ∈ C,w i * Arcs.surplus G X w z i := by
  have y : ∀ i ∈ C, load G C w i = c := by
    intro i hi
    rw [← wt,load]
    exact sum_congr rfl fun j hj => by rw [Web.on (cl i hi j hj),mul_one]
  have nn (i : V) (hi : i ∈ C) : 0 ≤ Arcs.surplus G X w z i := by
    exact sub_nonneg.mpr (mi _ (s hi))
  unfold holes
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show missed G C x ⊆ C from filter_subset ..)
    (fun i hi _ => mul_nonneg (pw i (s hi)) (nn i hi)))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨ic,n⟩ := mem_filter.mp hi
  have ne : x ≠ i := fun e => n (e ▸ G.diag x)
  have u : Free G {x,i} := by
    intro j hj k hk nk
    simp only [mem_insert,mem_singleton] at hj hk
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl
    · exact (nk rfl).elim
    · exact n
    · exact fun h => n (G.sym h)
    · exact (nk rfl).elim
  have p := m.sum pw s (insert_subset ix (singleton_subset_iff.mpr (s ic))) u
  rw [sum_insert (by simpa using ne),sum_singleton,wt] at p
  refine mul_le_mul_of_nonneg_left ?_ (pw _ (s ic))
  unfold Arcs.surplus
  change c + 2*(b-1) - 2*z - holes G C w x - _ ≤ _
  linarith only [load_cut G s w x,load_cut G s w i,y i ic,p,holes_add G C w x,wt]
lemma box_subset (p : Box G X w l δ) (s : Y ⊆ X) (pw : Nonneg X w) :
    Box G Y w l δ := by
  intro v nv uv
  let u := fun i => if i ∈ Y then v i else 0
  have e (i : V) (hi : i ∈ Y) : u i = v i := if_pos hi
  have n (i : V) (hi : i ∈ X\Y) : u i = 0 := if_neg (mem_sdiff.mp hi).2
  have t := p u (fun i hi => by unfold u; split; exact nv _ ‹_›; exact le_rfl)
    (fun i hi => by unfold u; split; exact uv _ ‹_›; exact pw _ hi)
  have a : sq G (X\Y) u = 0 := by
    rw [sq,rect_load]; exact sum_eq_zero fun i hi => by rw [n i hi,zero_mul]
  have d : rect G Y (X\Y) u u = 0 := by
    rw [rect_sym,rect_load]; exact sum_eq_zero fun i hi => by rw [n i hi,zero_mul]
  have r : ∑ i ∈ X, l i * u i = ∑ i ∈ Y, l i * v i := by
    rw [← sum_sdiff s,sum_eq_zero (s:=X\Y) (fun i hi => by rw [n i hi,mul_zero]),zero_add]
    exact sum_congr rfl fun i hi => by rw [e i hi]
  rw [r,sq_split G s,a,d,zero_add,mul_zero,zero_add,sq,Arcs.rect_eq_of_agree G e e] at t
  exact t
lemma drop_set (pw : Nonneg X w) (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (sub : Y ⊆ X)
    {u : ℕ} (le : u ≤ a) :
    energy G (X\Y) w (a-u) + (u:ℝ) - (1-z)*(∑ i ∈ Y,w i) ≤ energy G X w a := by
  have j : (1+z)*(∑ i ∈ Y,w i) ≤ rect G Y X w w := by
    rw [mul_sum,rect_load]
    exact sum_le_sum fun i hi => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (mi _ (sub hi)) (pw _ (sub hi))
  rw [rect_right G sub] at j
  rw [energy,energy,sq_split G sub,Nat.cast_sub le,← sum_sdiff sub]
  unfold sq
  linarith only [j,rect_nn G (pw.mono sub) (pw.mono (sdiff_subset (t:=Y)))]
lemma empty_cap (cap : Cap G Y 0) : Y = ∅ := by
  by_contra! h
  obtain ⟨i,hi⟩ := h
  simpa using cap {i} (singleton_subset_iff.mpr hi) (by simp)
lemma make_wide (sys : System G X w l δ a) (box : Box G X w l δ)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (lo : 0 ≤ z) (hi : z ≤ 1)
    (pd : 0 < δ) {p e : ℝ} (np : 0 ≤ p) (ne : 0 ≤ e) (pe : e ≤ δ*p*(z-e))
    (m : (a:ℝ)+δ*(p*energy G X w a) ≤ ∑ i ∈ X,w i)
    (lower : ∀ b : ℕ, 0 < b → b < a → ∀ U ⊆ X, System G U w l δ b → Box G U w l δ →
      energy G U w b ≤ energy G X w a → (∑ i ∈ U,w i) + (a:ℝ) +
        δ*(p*(energy G X w a-energy G U w b)) ≤ (∑ i ∈ X,w i) + (b:ℝ)) :
    Wide G X w (1+e) := by
  intro I s g
  have sa := sys.cap I s g
  have sc := cover_sub G X I
  have n := cap_rest sys.cap s g
  have u := drop_set sys.pos.nn mi sc sa
  have e_le : e ≤ z := by
    by_contra! h
    linarith only [ne,pe,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg pd.le np) (sub_nonpos.mpr h.le),lo,h]
  by_contra! hu
  have i : 0 ≤ (I.card:ℝ) := by positivity
  have a' : energy G (X \ cover G X I) w (a-I.card) + (I.card:ℝ)*(z-e) ≤ energy G X w a := by
    linarith only [u,mul_le_mul_of_nonneg_left hu.le (sub_nonneg.mpr hi),
      mul_nonneg (mul_nonneg lo ne) i]
  have t := mul_le_mul_of_nonneg_left a' (mul_nonneg pd.le np)
  by_cases he : a = I.card
  · rw [he,tsub_self] at n
    have d := empty_cap n
    rw [he,tsub_self,d,energy] at a'
    simp only [sq,rect,sum_empty,Nat.cast_zero] at a'
    have w' := sum_sdiff (f:=w) sc
    rw [d,sum_empty,zero_add] at w'
    rw [he] at m
    linarith only [hu,w',m,mul_le_mul_of_nonneg_left a' (mul_nonneg pd.le np),
      mul_le_mul_of_nonneg_left pe i]
  have pa : 0 < I.card := by
    by_contra! h
    rw [show I.card = 0 by omega,Nat.cast_zero,zero_mul] at hu
    exact hu.not_ge (sys.pos.nn.mono sc).sum
  have sub := sdiff_subset (s:=X) (t:=cover G X I)
  have h := lower (a-I.card) (by omega) (by omega) _ sub
    ⟨sys.pos.mono sub,fun _ hj => sys.len _ (sub hj),n,sys.pal.subset sub⟩
    (box_subset box sub sys.pos.nn) (by linarith only [a',mul_nonneg i (sub_nonneg.mpr e_le)])
  rw [Nat.cast_sub sa] at h
  linarith only [h,t,mul_le_mul_of_nonneg_left pe i,hu,sum_sdiff (f:=w) sc]
lemma cut_weights {m : ℝ} (h : System G X w l δ a) (pa : 0 < a) (box : Box G X w l δ) (ud : δ ≤ 1)
    (lb : (a:ℝ) ≤ m) (ub : m ≤ ∑ i ∈ X, w i) :
    ∃ v, System G X v l δ a ∧ Box G X v l δ ∧ (∑ i ∈ X, v i) = m ∧
      energy G X v a ≤ energy G X w a ∧ lengthCost X v l ≤ lengthCost X w l := by
  have pm : 0 < m := lt_of_lt_of_le (by exact_mod_cast pa) lb
  let q := m / ∑ i ∈ X, w i
  have pt := pm.trans_le ub
  have pq : 0 < q := div_pos pm pt
  have uq : q ≤ 1 := (div_le_one pt).mpr ub
  let v := fun i => q*w i
  have hh := h.scale ud pq uq
  have e : ∑ i ∈ X, v i = m := by unfold v; rw [← mul_sum]; exact div_mul_cancel₀ _ pt.ne'
  refine ⟨v,hh,box.mono (fun i hi => mul_le_of_le_one_left (h.pos.nn _ hi) uq),e,?_,?_⟩
  · have u : sq G X v = q^2*sq G X w := by
      simp only [sq,rect,mul_sum]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      unfold v; ring
    have g := hh.energy_mass pa
    change 2*(∑ i ∈ X, v i) ≤ sq G X v + a at g
    rw [e,u] at g
    have j : (∑ i ∈ X, w i) ≤ sq G X w := by linarith only [h.energy_mass pa,lb,ub]
    have eq : q*(∑ i ∈ X, w i) = m := div_mul_cancel₀ _ pt.ne'
    have b : (∑ i ∈ X, w i) ≤ q*sq G X w := by
      apply le_of_mul_le_mul_left _ pq
      linarith only [g,lb,eq]
    rw [energy,energy,u,e]
    linarith only [eq,mul_le_mul_of_nonneg_left j (sub_nonneg.mpr uq),
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr uq)]
  · apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (h.pos.nn i hi) uq)
      (sub_nonneg.mpr (h.len _ hi))
end Strong
end
end Packet617
namespace Game617
open Finset
open scoped Classical
noncomputable section
namespace Projected
variable {I : Type} [Fintype I] {σ b a d f κ : ℝ} {w t x y : I → ℝ} {Q : Moment I} {i j : I} {C H : Finset I}
def piece (w t : I → ℝ) := fun i => w i * t i
def spread (w t : I → ℝ) (C : Finset I) :=
  ∑ i ∈ C, w i * t i * (1-t i)
def fraction (hs : 0 < σ) (w t : I → ℝ) (C : Finset I) (Q : Moment I) :=
  vol w C Q - ∑ i ∈ C, w i * (1-t i) * (testing hs w).diag t i Q
def portion (hs : 0 < σ) (w t c : I → ℝ) (C : Finset I) (Q : Moment I) :=
  fraction hs w t C Q + ∑ i ∈ C, piece w t i * c i
lemma spread_sum (ht : focused C t) (w : I → ℝ) :
    square w t + spread w t C = ∑ i ∈ C, piece w t i := by
  rw [square_cut w ht,spread,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold piece; ring
lemma max_range (ht : focused C t) (w : I → ℝ) :
    width σ w t + spread w t C = max (σ+spread w t C) (∑ i ∈ C, piece w t i) := by
  rw [width,max_add,spread_sum ht]
lemma signed_add {x y v A B S : ℝ} (ev : 0 ≤ v) (ea : 0 ≤ A) (eb : 0 ≤ B)
    (es : 0 ≤ S) (a : x^2 ≤ v*A) (b : y^2 ≤ B*S) :
    (x-y)^2 ≤ (v+B)*(A+S) := by
  by_contra! n
  have c : v*S+B*A < -2*x*y := by linarith only [n,a,b]
  have d := pow_lt_pow_left₀ c (by positivity) (by decide : 2 ≠ 0)
  linarith only [d,mul_le_mul a b (sq_nonneg _) (mul_nonneg ev ea),sq_nonneg (v*S-B*A)]
lemma two_sides {u v S A : ℝ} (pk : 0 < κ) (uk : κ ≤ b)
    (nf : 0 ≤ f) (uf : f ≤ b) (le : S ≤ A)
    (a : u^2 ≤ f*S) (e : u^2 ≤ (b-f)*(A-S)) :
    f*v^2+2*v*u+S ≤ (f+κ*(1-f/b))*(v^2+A/κ) := by
  have pb := pk.trans_le uk
  rcases uf.eq_or_lt with y|y
  · rw [y,sub_self,zero_mul] at e
    have g : u = 0 := by nlinarith only [e]
    rw [g,y,div_self pb.ne',sub_self,mul_zero,add_zero]
    have j : 0 ≤ S := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans a) (by linarith)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left le pk.le,mul_le_mul_of_nonneg_right uk (j.trans le)]
  have r := sub_pos.mpr y
  field_simp
  apply le_of_mul_le_mul_left _ r
  linarith only [sq_nonneg (κ*(b-f)*v-b*u),mul_le_mul_of_nonneg_left a
    (mul_nonneg (sub_nonneg.mpr uk) r.le),mul_le_mul_of_nonneg_left e
      (show 0 ≤ f*b+κ*(b-f) from add_nonneg (mul_nonneg nf pb.le) (mul_nonneg pk.le r.le))]
lemma fraction_on (hs : 0 < σ) (ht : focused C t) (w x : I → ℝ) :
    fraction hs w t C (pureM x) =
       (∑ j ∈ C, piece w t j*(adjust σ w t x j)^2) + (dot w t x)^2 / width σ w t := by
  have a := square_adjust hs w t x
  unfold square at a
  rw [← sum_sdiff (subset_univ C),← sum_sdiff (subset_univ C)
    (f:=fun i => w i*(x i)^2)] at a
  have e : ∑ i ∈ univ\C, w i*(adjust σ w t x i)^2 = ∑ i ∈ univ\C, w i*(x i)^2 := by
    exact sum_congr rfl fun i hi => by simp [adjust,ht _ (mem_sdiff.mp hi).2]
  rw [e] at a
  have r : (∑ j ∈ C, w j*(adjust σ w t x j)^2) =
      (∑ j ∈ C, piece w t j*(adjust σ w t x j)^2) +
      (∑ j ∈ C, w j*(1-t j)*(adjust σ w t x j)^2) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold piece; ring
  simp only [fraction,diag_on,vol,pureM,← pow_two]
  linarith only [a,r]
omit [Fintype I] in
lemma partial_CS (nw : ∀ i ∈ H, 0 < w i) (y : I → ℝ) :
    (∑ i ∈ H, w i*y i)^2 ≤ (∑ i ∈ H, w i) * ∑ i ∈ H, w i*(y i)^2 := by
  rcases H.eq_empty_or_nonempty with e|ne
  · simp [e]
  have q := (div_le_iff₀ (sum_pos nw ne)).mp
    (sq_sum_div_le_sum_sq_div H (fun i => w i*y i) nw)
  rw [mul_comm]
  apply q.trans_eq
  congr 1
  exact sum_congr rfl fun i hi => by have := nw i hi; field_simp
lemma fraction_pure (hs : 0 < σ) (ht : focused C t)
    (p : ∀ i ∈ C, 0 < piece w t i) (sub : H ⊆ C)
    (pk : 0 < κ) (uk : κ ≤ b) (ub : width σ w t + spread w t C ≤ b)
    (i : I) (x : I → ℝ) :
    let f := ∑ j ∈ H, piece w t j
    (∑ j ∈ H, piece w t j*(adjust σ w t x i+adjust σ w t x j)^2) ≤
      (f+κ*(1-f/b))*((adjust σ w t x i)^2+fraction hs w t C (pureM x)/κ) := by
  intro f
  let y := adjust σ w t x
  let A := fraction hs w t C (pureM x)
  let S (U : Finset I) := ∑ j ∈ U, piece w t j*(y j)^2
  let M (U : Finset I) := ∑ j ∈ U, piece w t j * y j
  let R := (dot w t x)^2 / width σ w t
  have nr : 0 ≤ R := div_nonneg (sq_nonneg _) (positive hs _ _).le
  have nf : 0 ≤ f := sum_nonneg fun j hj => (p j (sub hj)).le
  have nf' : 0 ≤ ∑ j ∈ C\H, piece w t j := sum_nonneg fun j hj => (p j (mem_sdiff.mp hj).1).le
  have gap := sub_nonneg.mpr (square_le σ w t)
  have m : (width σ w t-square w t) + (∑ j ∈ C\H,piece w t j) ≤ b-f := by
    unfold f
    linarith only [ub,spread_sum ht w,sum_sdiff sub (f:=piece w t)]
  have le : f ≤ b := by linarith only [nf',m,gap]
  have eqA : R + S (C\H) = A-S H := by
    unfold A
    rw [fraction_on hs ht]
    have eq : S (C\H)+S H=S C := sum_sdiff sub
    unfold S y at eq ⊢
    unfold R
    linarith only [eq]
  have n : 0 ≤ S (C\H) := sum_nonneg fun j hj =>
    mul_nonneg (p j (mem_sdiff.mp hj).1).le (sq_nonneg _)
  have e : (M C)^2 ≤ (width σ w t-square w t)*R := by
    have k : M C = dot w t y := by
      rw [dot_comm,dot_cut w y ht]
      exact sum_congr rfl fun j _ => by unfold piece; ring
    rw [k]
    exact (inner_width hs w t x).le
  have c := partial_CS (H:=C\H) (fun j hj => p j (mem_sdiff.mp hj).1) y
  have v := (signed_add gap nr nf' n e c).trans (mul_le_mul_of_nonneg_right m (add_nonneg nr n))
  have k : M C - M (C\H) = M H := by
    have eq : M (C\H)+M H=M C := sum_sdiff sub
    linarith
  change (M C-M (C\H))^2 ≤ (b-f)*(R+S (C\H)) at v
  rw [k,eqA] at v
  have q := two_sides (v:=y i) pk uk nf le (by linarith only [eqA,n,nr] : S H ≤ A)
    (partial_CS (H:=H) (fun j hj => p j (sub hj)) y) v
  apply le_trans _ q
  unfold S f
  rw [sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun j _ => by unfold y; ring)
lemma residual_linear (hs : 0 < σ) (w t : I → ℝ) (C : Finset I) :
    LinearTest (fraction hs w t C) := by
  intro A B a b
  simp only [fraction]
  rw [vol_linear w C]
  have q : (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i (a • A + b • B)) =
      a * (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i A) +
      b * (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i B) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [diag_linear hs w t i]; ring
  rw [q]
  ring
lemma fraction_gram (hs : 0 < σ) (ht : focused C t)
    (p : ∀ i ∈ C, 0 < piece w t i) (sub : H ⊆ C)
    (pk : 0 < κ) (uk : κ ≤ b) (ub : width σ w t + spread w t C ≤ b)
    (i : I) (hq : Gram Q) :
    let f := ∑ j ∈ H, piece w t j
    (∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) Q) ≤
      (f+κ*(1-f/b))*((testing hs w).diag t i Q+fraction hs w t C Q/κ) := by
  intro f
  let d := f+κ*(1-f/b)
  apply sub_nonneg.mp
  apply hq.check (fun Q => d*((testing hs w).diag t i Q+fraction hs w t C Q/κ) -
      ∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) Q)
  · intro A B a b
    dsimp only
    have e : ∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) (a • A+b • B) =
        a*(∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) A) +
        b*(∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) B) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [(testing hs _).lin t (i,j)]; ring
    rw [e,diag_linear hs w t i,residual_linear hs w t C]
    ring
  intro x
  simp only [diag_on,pair_on,sub_nonneg]
  exact fraction_pure hs ht p sub pk uk ub i x
variable {E : Finset (I×I)} {u : I×I → ℝ} {c r : I → ℝ} {θ : ℝ} {hs : 0 < σ}
lemma portion_eq (hs : 0 < σ) (w t c : I → ℝ) (C : Finset I) (Q : Moment I) :
    portion hs w t c C Q + (∑ i ∈ C,w i*(1-t i)*norm hs w t c Q i) = budget w c C Q := by
  unfold portion fraction budget
  have a : (∑ i ∈ C,w i*(1-t i)*norm hs w t c Q i) + (∑ i ∈ C,piece w t i*c i) =
      (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i Q) + (∑ i ∈ C, w i*c i) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold piece norm; ring
  linarith only [a]
lemma pro_rata (h : (testing hs w).Equil E w r θ u c t Q)
    (ht : focused C t) (p : ∀ i ∈ C, 0 < piece w t i)
    (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) (uk : κ ≤ b) (ub : σ + spread w t C ≤ b)
    (uc : (∑ i ∈ C,piece w t i) ≤ b) :
    let f := ∑ j ∈ H, piece w t j
    (∑ j ∈ H, piece w t j * Tester.price r (i,j)) ≤
      (f+κ*(1-f/b))*(norm hs w t c Q i+portion hs w t c C Q/κ) := by
  intro f
  let d := f+κ*(1-f/b)
  have n : 0 ≤ f := sum_nonneg fun j hj => (p j (sub hj)).le
  have l : f ≤ b := (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => (p i hi).le)).trans uc
  have b' := pk.trans_le uk
  have kd : κ ≤ d := by
    unfold d
    rw [show f+κ*(1-f/b)=κ + f*(1-κ/b) by ring]
    exact le_add_of_nonneg_right (mul_nonneg n (sub_nonneg.mpr ((div_le_one b').mpr uk)))
  have fd : f ≤ d := le_add_of_nonneg_right (mul_nonneg pk.le
    (sub_nonneg.mpr ((div_le_one b').mpr l)))
  have ub' : width σ w t + spread w t C ≤ b := by rw [max_range ht]; exact max_le ub uc
  have bound := fraction_gram hs ht p sub pk uk ub' i h.gr.1
  have q (j : I) (hj : j ∈ H) :
      piece w t j * Tester.price r (i,j) ≤ piece w t j*(testing hs w).pair t (i,j) Q+
        piece w t j*c i+piece w t j*c j := by
    have v := mul_le_mul_of_nonneg_left (h.bounds _ (miss _ hj)) (p j (sub hj)).le
    dsimp only at v
    linarith only [v]
  have z := sum_le_sum q
  rw [sum_add_distrib,sum_add_distrib,← sum_mul] at z
  have a : (∑ j ∈ H, piece w t j*c j) ≤ (∑ j ∈ C, piece w t j*c j) :=
    sum_le_sum_of_subset_of_nonneg sub fun j hj _ => mul_nonneg (p j hj).le (h.fe.1 j)
  have v : (∑ j ∈ C,piece w t j*c j) ≤ d*((∑ j ∈ C,piece w t j*c j)/κ) := by
    rw [← mul_div_assoc,le_div_iff₀ pk,mul_comm]
    exact mul_le_mul_of_nonneg_right kd (sum_nonneg fun j hj => mul_nonneg (p j hj).le (h.fe.1 j))
  unfold norm portion
  rw [add_div]
  unfold d f at v fd
  dsimp only at bound
  unfold f
  linarith only [z,bound,a,v,mul_le_mul_of_nonneg_right fd (h.fe.1 i)]
end Projected
end
end Game617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
open Game617
namespace Soft
def main (w t : V → ℝ) : V → ℝ := Projected.piece w t
def rem (w t : V → ℝ) : V → ℝ := fun i => w i * (1-t i)
def part (Y : Finset V) (t : V → ℝ) := Y.filter fun i => 0 < t i
def tail (Y : Finset V) (t : V → ℝ) := Y.filter fun i => t i < 1
def variance (Y : Finset V) (w t : V → ℝ) := Projected.spread w t (part Y t)
structure Cut (Y : Finset V) (t : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ t i
  ub : ∀ i, t i ≤ 1
  off : ∀ i ∉ Y, t i = 0
lemma main_add (w t : V → ℝ) (i : V) : main w t i + rem w t i = w i := by
  unfold main Projected.piece rem; ring
lemma part_sub (Y : Finset V) (t : V → ℝ) : part Y t ⊆ Y := filter_subset ..
lemma tail_sub (Y : Finset V) (t : V → ℝ) : tail Y t ⊆ Y := filter_subset ..
namespace Cut
variable (d : Cut Y t)
include d
lemma extend (s : Y ⊆ X) : Cut X t := ⟨d.nn,d.ub,fun _ hi => d.off _ fun h => hi (s h)⟩
lemma on_part {i : V} (hi : i ∉ part Y t) : t i = 0 := by
  by_cases g : i ∈ Y
  · exact le_antisymm (le_of_not_gt (fun h => hi (mem_filter.mpr ⟨g,h⟩))) (d.nn _)
  exact d.off i g
lemma on_tail {i : V} (hi : i ∈ Y) (h : i ∉ tail Y t) : t i = 1 :=
  le_antisymm (d.ub i) (le_of_not_gt fun e => h (mem_filter.mpr ⟨hi,e⟩))
lemma main_sum (w u : V → ℝ) :
    (∑ i ∈ part Y t,main w t i*u i) = ∑ i ∈ Y,main w t i*u i := by
  rw [← sum_sdiff (part_sub Y t),sum_eq_zero (s:=Y\part Y t) (fun i hi => by
    simp [main,Projected.piece,d.on_part (mem_sdiff.mp hi).2]),zero_add]
lemma rem_sum (w u : V → ℝ) :
    (∑ i ∈ tail Y t,rem w t i*u i) = ∑ i ∈ Y,rem w t i*u i := by
  rw [← sum_sdiff (tail_sub Y t),sum_eq_zero (s:=Y\tail Y t) (fun i hi => by
    simp [rem,d.on_tail (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2]),zero_add]
lemma split (w u : V → ℝ) :
    (∑ i ∈ part Y t,main w t i*u i)+(∑ i ∈ tail Y t,rem w t i*u i) = ∑ i ∈ Y,w i*u i := by
  rw [d.main_sum,d.rem_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← add_mul,main_add]
lemma rest (w u : V → ℝ) :
    (∑ i ∈ tail Y t,rem w t i*u i) =
      (∑ i ∈ Y\part Y t,w i*u i)+(∑ i ∈ part Y t,rem w t i*u i) := by
  rw [d.rem_sum,← sum_sdiff (part_sub Y t)]
  congr 1
  exact sum_congr rfl fun i hi => by simp [rem,d.on_part (mem_sdiff.mp hi).2]
lemma total (w : V → ℝ) :
    (∑ i ∈ part Y t,main w t i)+(∑ i ∈ tail Y t,rem w t i) = ∑ i ∈ Y,w i := by
  simpa using d.split w (fun _ => 1)
end Cut
structure Chart (G : Web V) (Y : Finset V) (w l t g : V → ℝ) (δ θ a : ℝ)
    (D : Arcs V W) : Prop where
  pat : D.Pattern G Y (part Y t) w δ
  cut : Cut Y t
  cl : Full G (part Y t)
  positive : Nonneg Y g
  large : ∀ i ∈ tail Y t, θ ≤ 2*g i+l i
  allocated : (∑ i ∈ part Y t,main w t i*g i) ≤ a
  value : (∑ i ∈ tail Y t,rem w t i*g i) + a ≤ D.total - ∑ i ∈ Y, D.pay i*l i
  sharp : ∀ i ∈ Y, ∀ κ b : ℝ, 0 < κ → κ ≤ b → (∑ j ∈ part Y t,main w t j) ≤ b →
      1-δ+variance Y w t ≤ b →
      (∑ j ∈ missed G (part Y t) i, main w t j*(1-l i-l j)) ≤
        denom b κ (holes G (part Y t) (main w t) i)*(g i + a/κ)
lemma main_pos (p : Positive Y w) (t : V → ℝ) : Positive (part Y t) (main w t) :=
  fun _ h => mul_pos (p _ (mem_filter.mp h).1) (mem_filter.mp h).2
lemma rem_pos (p : Positive Y w) (t : V → ℝ) : Positive (tail Y t) (rem w t) :=
  fun _ h => mul_pos (p _ (mem_filter.mp h).1) (sub_pos.mpr (mem_filter.mp h).2)
open Desk
lemma record [Fintype V] {u : V×V → ℝ} {c : V → ℝ} {hs : 0 < 1-δ} {Q : Moment V}
    (h : Play G Y (part Y t) J w l hs θ u c t Q) (pw : Positive Y w) :
    Chart G Y w l t (Projected.norm hs (stocked Y w) t c Q) δ θ
      (Projected.portion hs (stocked Y w) t c (part Y t) Q)
      (select G Y (part Y t) u (priority G Y (part Y t) u)) := by
  let C := part Y t
  let g := Projected.norm hs (stocked Y w) t c Q
  let A := Projected.portion hs (stocked Y w) t c C Q
  have d : Cut Y t := ⟨h.game.cube.1,h.game.cube.2,
    fun i hi => h.focus i (fun e => hi (h.sub e))⟩
  have b := h.book
  have eq (i : V) (hi : i ∈ C) : Projected.piece (stocked Y w) t i = main w t i := by
    unfold main Projected.piece; rw [stocked_here (h.sub hi)]
  have z : A + (∑ i ∈ C,rem w t i*g i) = Projected.budget (stocked Y w) c C Q := by
    rw [← Projected.portion_eq hs (stocked Y w) t]
    congr 1
    exact sum_congr rfl fun i hi => by rw [stocked_here (h.sub hi)]; rfl
  refine ⟨Arcs.Pattern.of_book b,d,b.cl,b.positive,?_,?_,?_,?_⟩
  · intro i hi
    have a := Projected.low h.game (mem_filter.mp hi).2
    rwa [stocked_here (tail_sub Y t hi)] at a
  · have y : (∑ i ∈ C,main w t i*g i) + (∑ i ∈ C,rem w t i*g i) =
        ∑ i ∈ C,w i*g i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [← add_mul,main_add]
    exact le_of_add_le_add_right (y.le.trans (b.allocated.trans z.ge))
  · rw [d.rest,add_assoc,add_comm (∑ i ∈ part Y t,rem w t i * _),z]
    exact b.value
  intro i hi κ M pk uk uc us
  let H := missed G C i
  have s : H ⊆ C := filter_subset ..
  have k : ∀ j ∈ C, 0 < Projected.piece (stocked Y w) t j :=
    fun j hj => (main_pos pw t j hj).trans_eq (eq j hj).symm
  have miss (j : V) (hj : j ∈ H) : (i,j) ∈ market G Y :=
    mem.mpr ⟨hi,h.sub (s hj),(mem_filter.mp hj).2⟩
  have v : Projected.spread (stocked Y w) t C = variance Y w t :=
    sum_congr rfl fun j hj => by rw [stocked_here (h.sub hj)]
  have r := Projected.pro_rata h.game h.focus k miss s pk uk (v.symm ▸ us)
    ((sum_congr rfl eq).le.trans uc)
  have y : (∑ j ∈ H, Projected.piece (stocked Y w) t j * Tester.price (stocked Y l) (i,j)) =
       (∑ j ∈ H, main w t j*(1-l i-l j)) := by
    refine sum_congr rfl fun j hj => ?_
    simp only [Tester.price,stocked_here hi,stocked_here (h.sub (s hj)),eq _ (s hj)]
  dsimp only at r
  rw [y,sum_congr rfl (fun j hj => eq j (s hj))] at r
  exact r
end Soft
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Soft
open Strong Game617
def copies (X : Finset V) (t : V → ℝ) := (part X t).disjSum (tail X t)
def orig : V ⊕ V → V := Sum.elim id id
def double (G : Web V) : Web (V ⊕ V) where
  link i j := G.link (orig i) (orig j)
  diag _ := G.diag _
  sym e := G.sym e
def divide (w t : V → ℝ) := Sum.elim (main w t) (rem w t)
def combine (t : V → ℝ) (v : V ⊕ V → ℝ) (i : V) :=
  (if 0 < t i then v (.inl i) else 0) + (if t i < 1 then v (.inr i) else 0)
variable {v' : V ⊕ V → ℝ} {I : Finset (V ⊕ V)} {b : ℝ}
lemma sum_fold (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ) :
    (∑ i ∈ copies X t, v i) = ∑ i ∈ X, combine t v i := by
  rw [copies,sum_disjSum]
  simp only [part,tail,sum_filter,combine,sum_add_distrib]
lemma fold_mul (t : V → ℝ) (v : V ⊕ V → ℝ) (u : V → ℝ) (i : V) :
    combine t (fun j => v j * u (orig j)) i = combine t v i * u i := by
  simp only [combine,add_mul,ite_mul,zero_mul,orig,Sum.elim_inl,Sum.elim_inr,id_eq]
lemma fold_load (G : Web V) (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ)
    (i : V ⊕ V) :
    load (double G) (copies X t) v i = load G X (combine t v) (orig i) := by
  rw [load,sum_fold,load]
  exact sum_congr rfl fun j _ => fold_mul t v (G.hit (orig i)) j
lemma fold_sq (G : Web V) (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ) :
    sq (double G) (copies X t) v = sq G X (combine t v) := by
  rw [sq,rect_load,sq,rect_load]
  simp_rw [fold_load]
  rw [sum_fold]
  exact sum_congr rfl fun i _ => fold_mul t v (load G X (combine t v)) i
lemma fold_len (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ) (l : V → ℝ) :
    (∑ i ∈ copies X t,(l ∘ orig) i * v i) = ∑ i ∈ X, l i*combine t v i := by
  rw [sum_fold]
  refine sum_congr rfl fun i _ => ?_
  simp only [combine,mul_add,mul_ite,mul_zero,orig,Sum.elim_inl,Sum.elim_inr,id_eq,Function.comp_apply]
lemma in_left (i : V) : Sum.inl i ∈ copies X t ↔ i ∈ X ∧ 0 < t i := by
  simp [copies,part]
lemma in_right (i : V) : Sum.inr i ∈ copies X t ↔ i ∈ X ∧ t i < 1 := by
  simp [copies,tail]
lemma orig_mem {i : V ⊕ V} (hi : i ∈ copies X t) : orig i ∈ X := by
  cases i with
  | inl j => exact ((in_left _).mp hi).1
  | inr j => exact ((in_right _).mp hi).1
lemma sub_copy (s : Y ⊆ X) (t : V → ℝ) : copies Y t ⊆ copies X t := by
  rintro (i|i) hi
  · obtain ⟨a,b⟩ := (in_left _).mp hi
    exact (in_left _).mpr ⟨s a,b⟩
  obtain ⟨a,b⟩ := (in_right _).mp hi
  exact (in_right _).mpr ⟨s a,b⟩
lemma copy_pos (p : Positive X w) (t : V → ℝ) : Positive (copies X t) (divide w t) := by
  rintro (i|i) hi
  · exact main_pos p t _ (inl_mem_disjSum.mp hi)
  exact rem_pos p t _ (inr_mem_disjSum.mp hi)
lemma combine_nn (hv : Nonneg (copies X t) v') : Nonneg X (combine t v') := by
  intro i hi
  unfold combine
  refine add_nonneg ?_ ?_
  · split
    · exact hv _ ((in_left i).mpr ⟨hi,by assumption⟩)
    exact le_rfl
  split
  · exact hv _ ((in_right i).mpr ⟨hi,by assumption⟩)
  exact le_rfl
lemma combine_ub (h : ∀ i ∈ copies X t, v' i ≤ divide w t i) (w' : V ⊕ V → ℝ)
    (eq : w' = divide w t) (i : V) (hi : i ∈ X) :
    combine t v' i ≤ combine t w' i := by
  subst w'
  unfold combine
  apply add_le_add
  · split
    · exact h _ ((in_left i).mpr ⟨hi,by assumption⟩)
    exact le_rfl
  split
  · exact h _ ((in_right i).mpr ⟨hi,by assumption⟩)
  exact le_rfl
lemma Cut.recombine (d : Cut X t) (w : V → ℝ) : combine t (divide w t) = w := by
  funext i
  have a : (if 0 < t i then divide w t (.inl i) else 0) = main w t i := by
    split
    · rfl
    have z : t i = 0 := le_antisymm (le_of_not_gt (by assumption)) (d.nn i)
    simp [main,Projected.piece,z]
  have b : (if t i < 1 then divide w t (.inr i) else 0) = rem w t i := by
    split
    · rfl
    have z : t i = 1 := le_antisymm (d.ub i) (le_of_not_gt (by assumption))
    simp [rem,z]
  exact (congrArg₂ (·+·) a b).trans (main_add w t i)
lemma Cut.recover (d : Cut X t) (w : V → ℝ) (J : Finset V) :
    (∑ i ∈ copies J t, divide w t i) = ∑ i ∈ J, w i := by
  rw [sum_fold,d.recombine]
lemma Cut.copy_box (d : Cut X t) (p : Box G X w l δ) :
    Box (double G) (copies X t) (divide w t) (l ∘ orig) δ := by
  intro v nv hv
  rw [fold_len,fold_sq]
  refine p _ (combine_nn nv) ?_
  intro i hi
  have k := combine_ub hv _ rfl i hi
  rwa [d.recombine] at k
lemma split_norm {x y u v : ℝ} (pu : 0 < u) (pv : 0 < v) :
    (x+y)^2/(u+v) ≤ x^2/u+y^2/v := by
  field_simp
  linarith only [sq_nonneg (x*v-y*u)]
lemma Cut.copy_norm (d : Cut X t) (pw : Positive X w) (v : V ⊕ V → ℝ) :
    normCost X w (combine t v) ≤ normCost (copies X t) (divide w t) v := by
  rw [normCost,normCost,sum_fold]
  refine sum_le_sum fun i hi => ?_
  unfold combine
  by_cases h : 0 < t i
  · by_cases g : t i < 1
    · rw [if_pos h,if_pos h,if_pos g,if_pos g]
      exact (by
        have k := split_norm (x:=v (Sum.inl i)) (y:=v (Sum.inr i))
          (main_pos pw t i (mem_filter.mpr ⟨hi,h⟩)) (rem_pos pw t i (mem_filter.mpr ⟨hi,g⟩))
        rw [main_add] at k
        exact k)
    have z : t i = 1 := le_antisymm (d.ub i) (le_of_not_gt g)
    simp [divide,main,Projected.piece,z]
  have z : t i = 0 := le_antisymm (le_of_not_gt h) (d.nn i)
  simp [divide,rem,z]
lemma Cut.copy_pal (d : Cut X t) (p : Pal G X w l δ) (pw : Positive X w) (ud : δ ≤ 1) :
    Pal (double G) (copies X t) (divide w t) (l ∘ orig) δ := by
  intro v nv
  rw [fold_len,fold_sq]
  exact (p _ (combine_nn nv)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (d.copy_norm pw v) (sub_nonneg.mpr ud)) le_rfl)
lemma Cut.copy_load (d : Cut X t) (G : Web V) (w : V → ℝ) (J : Finset V)
    (i : V ⊕ V) :
    load (double G) (copies J t) (divide w t) i = load G J w (orig i) := by
  rw [fold_load,d.recombine]
lemma Cut.copy_cost (d : Cut X t) (w l : V → ℝ) (J : Finset V) :
    lengthCost (copies J t) (divide w t) (l ∘ orig) = lengthCost J w l := by
  simp only [lengthCost,mul_sub,sum_sub_distrib,mul_one,d.recover]
  simp_rw [mul_comm (divide w t _)]
  rw [fold_len,d.recombine]
  simp_rw [mul_comm (l _)]
lemma cover_fold (G : Web V) (X : Finset V) (t : V → ℝ) (I : Finset (V ⊕ V)) :
    cover (double G) (copies X t) I = copies (cover G X (I.image orig)) t := by
  ext i
  have a : (∃ j ∈ I, (double G).link j i) ↔ ∃ j ∈ I.image orig, G.link j (orig i) := by
    constructor
    · rintro ⟨j,hj,e⟩
      exact ⟨orig j,mem_image_of_mem _ hj,e⟩
    rintro ⟨j,hj,e⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact ⟨k,hk,e⟩
  rw [cover,mem_filter,a]
  cases i <;> simp only [in_left,in_right] <;> rw [cover,mem_filter] <;> simp only [orig,Sum.elim_inl,Sum.elim_inr,id_eq] <;> tauto
lemma Cut.copy_wide (d : Cut X t) (a : Wide G X w b) :
    Wide (double G) (copies X t) (divide w t) b := by
  intro I s g
  have u : I.image orig ⊆ X := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact orig_mem (s hx)
  have e : Free G (I.image orig) := by
    intro i hi j hj ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact g _ hx _ hy (fun e => ne (congrArg _ e))
  have inj : Set.InjOn orig (I : Set (V ⊕ V)) := by
    intro x hx y hy eq
    by_contra ne
    exact g x hx y hy ne (show G.link (orig x) (orig y) by rw [eq]; exact G.diag _)
  rw [cover_fold,d.recover,← card_image_of_injOn inj]
  exact a _ u e
def front (Y : Finset V) (t : V → ℝ) := (part Y t).disjSum (∅ : Finset V)
lemma front_sub (Y : Finset V) (t : V → ℝ) : front Y t ⊆ copies Y t := by
  rintro (i|i) hi
  · exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp hi)
  simp [front] at hi
lemma rest_copy (Y : Finset V) (t : V → ℝ) :
    @SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (front Y t) = (∅ : Finset V).disjSum (tail Y t) := by
  ext i
  cases i <;> simp [front,copies]
lemma front_sum (Y : Finset V) (t : V → ℝ) (f : V ⊕ V → ℝ) :
    ∑ i ∈ front Y t,f i = ∑ i ∈ part Y t, f (.inl i) := by simp [front]
lemma back_sum (Y : Finset V) (t : V → ℝ) (f : V ⊕ V → ℝ) :
    ∑ i ∈ @SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (front Y t),f i = ∑ i ∈ tail Y t, f (.inr i) := by
  simp [rest_copy]
lemma front_full (h : Full G (part Y t)) : Full (double G) (front Y t) := by
  intro i hi j hj
  have a (k : V ⊕ V) (hk : k ∈ front Y t) : orig k ∈ part Y t := by
    cases k
    · exact inl_mem_disjSum.mp hk
    simp [front] at hk
  exact h _ (a _ hi) _ (a _ hj)
lemma front_cost (Y : Finset V) (t w l : V → ℝ) :
    lengthCost (front Y t) (divide w t) (l ∘ orig) = lengthCost (part Y t) (main w t) l := by
  rw [lengthCost,front_sum]; rfl
lemma front_holes (G : Web V) (Y : Finset V) (t w : V → ℝ) (i : V) :
    holes (double G) (front Y t) (divide w t) (.inr i) = holes G (part Y t) (main w t) i := by
  rw [holes,missed,sum_filter,front_sum,holes,missed,sum_filter]
  rfl
variable {c k T z E₀ ρ : ℝ} {h u : V → ℝ}
structure Survey (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (δ c k b T : ℝ) : Prop where
  pos : Positive X w
  len : ∀ i ∈ X, 1 ≤ l i
  sub : Y ⊆ X
  cut : Cut Y t
  cl : Full G (part Y t)
  mass : (∑ i ∈ part Y t,main w t i) = c
  other : (∑ i ∈ tail Y t,rem w t i) = k
  up : lengthCost Y w l ≤ T
  pal : Pal G X w l δ
  box : Box G X w l δ
  wide : Wide G X w b
  lo : 0 ≤ δ
  hi : δ ≤ 1
def Bonus (G : Web V) (X Y : Finset V) (w t u : V → ℝ) (c b z ρ : ℝ) :=
  0 ≤ ρ ∧ ∀ i ∈ tail Y t, (u i)^2 ≤ ρ * max 0
    (c-z+(b-1)-holes G (part Y t) (main w t) i-Arcs.surplus G X w z i)
namespace Survey
variable (m : Survey G X Y w l t δ c k b T)
include m
lemma sample (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t,h i ≤ 1) :
    Sample (double G) (copies Y t) (front Y t) (divide w t) (l ∘ orig) (h ∘ orig) c k T := by
  refine ⟨copy_pos (m.pos.mono m.sub) _,fun _ hi => m.len _ (m.sub (orig_mem hi)),front_sub ..,
    front_full m.cl,?_,?_,?_,?_,?_⟩
  · rw [front_sum]; exact m.mass
  · rw [back_sum]; exact m.other
  · rintro (i|i) hi
    · simp [rest_copy] at hi
    rw [rest_copy] at hi
    exact a _ (inr_mem_disjSum.mp hi)
  · rintro (i|i) hi
    · simp [rest_copy] at hi
    rw [rest_copy] at hi
    exact d _ (inr_mem_disjSum.mp hi)
  rw [m.cut.copy_cost]
  exact m.up
lemma reward (a : Bonus G X Y w t u c b z ρ) :
    Prize (double G) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (front Y t)) (u ∘ orig) (ρ*c) := by
  have e := m.cut.extend m.sub
  have v := e.copy_wide m.wide
  have sub := sub_copy m.sub t
  have s := (front_sub Y t).trans sub
  have wt : (∑ i ∈ front Y t, divide w t i) = c := by rw [front_sum]; exact m.mass
  intro I si g
  let : DecidableEq (V ⊕ V) := (fun _ _ => Classical.propDecidable _)
  have r := v.capped (copy_pos m.pos t).nn s ((si.trans sdiff_subset).trans sub)
    g (t:=net (double G) (copies X t) (front Y t) (divide w t) b) (fun i _ => le_rfl)
  rw [wt] at r
  apply le_trans _ (mul_le_mul_of_nonneg_left r a.1)
  rw [mul_sum]
  refine sum_le_sum ?_
  rintro (i|i) hi
  · have j := si hi
    simp [rest_copy] at j
  have j := si hi
  rw [rest_copy] at j
  rw [net_eq _ _ s wt b z,front_holes,Arcs.surplus,e.copy_load]
  exact a.2 _ (inr_mem_disjSum.mp j)
lemma square (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Bonus G X Y w t u c b z ρ) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.sqFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      (1-δ)*c*(1-c)+δ*(2*c+T)*E₀+ρ*c := by
  have j := m.sample a d
  have x := j.square (m.cut.copy_pal (m.pal.subset m.sub) (m.pos.mono m.sub) m.hi)
    m.lo ((m.reward y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x
lemma box_bound (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Bonus G X Y w t u c b z ρ) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.boxFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E₀+ρ*c := by
  have j := m.sample a d
  have x := j.box (m.cut.copy_box (box_subset m.box m.sub m.pos.nn)) ((m.reward y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x
lemma common (mi : ∀ i ∈ X,1+z ≤ load G X w i) {i : V} (hi : i ∈ tail Y t) :
    let f := holes G (part Y t) (main w t) i
    f * (c+2*(b-1)-2*z-f-Arcs.surplus G X w z i) ≤
      ∑ j ∈ part Y t,main w t j * Arcs.surplus G X w z j := by
  have e := m.cut.extend m.sub
  have v := e.copy_wide m.wide
  have s := (front_sub Y t).trans (sub_copy m.sub t)
  have wt : (∑ i ∈ front Y t,divide w t i) = c := by rw [front_sum]; exact m.mass
  have j := v.pair (copy_pos m.pos t).nn s (front_full m.cl) wt
    (sub_copy m.sub t (inr_mem_disjSum.mpr hi)) z (by
      intro i hi; rw [e.copy_load]; exact mi _ (orig_mem hi))
  rw [front_holes,front_sum] at j
  simp only [Arcs.surplus,e.copy_load] at j
  exact j
end Survey
end Soft
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Savings
open Matrix
variable [Fintype V]
def act (A : Matrix V V ℝ) (g : V → V → ℝ) := ∑ i, ∑ j, A i j * g i j
def tens (A B : Matrix V V ℝ) (g : V → V → ℝ) :=
  act A (fun i j => act B (fun k l => g i k * g j l))
lemma tens_nn {A B : Matrix V V ℝ} (pa : A.PosSemidef) (pb : B.PosSemidef)
    (g : V → V → ℝ) : 0 ≤ tens A B g := by
  have a := (pa.kronecker pb).dotProduct_mulVec_nonneg (fun i => g i.1 i.2)
  simp only [dotProduct,mulVec,star_trivial,Fintype.sum_prod_type,
    kroneckerMap_apply, mul_sum] at a
  apply a.trans_eq
  unfold tens act
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma tens_le {R A : Matrix V V ℝ} (p : (R-A).PosSemidef) (q : (R+A).PosSemidef)
    (g : V → V → ℝ) : tens A A g ≤ tens R R g := by
  have t : tens (R-A) (R+A) g + tens (R+A) (R-A) g =
      2 * tens R R g - 2 * tens A A g := by
    simp only [tens,act,Matrix.sub_apply,Matrix.add_apply,mul_sum,← sum_sub_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  linarith only [t,tens_nn p q g,tens_nn q p g]
lemma psd {A : Matrix V V ℝ} (sy : ∀ i j, A i j = A j i)
    (p : ∀ u : V → ℝ, 0 ≤ act A (fun i j => u i * u j)) : A.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact IsHermitian.ext fun i j => by simp [sy i j]
  intro u
  apply (p u).trans_eq
  simp only [act,dotProduct,mulVec,star_trivial,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
def cushion (Y : Finset V) (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if i ∈ Y then if i=j then w i else 0 else 0
omit [Fintype V] in
lemma cushion_sym (Y : Finset V) (w : V → ℝ) (i j : V) :
    cushion Y w i j = cushion Y w j i := by
  by_cases e : i=j
  · subst i; rfl
  simp [cushion,e,Ne.symm e]
lemma cushion_act (Y : Finset V) (w : V → ℝ) (g : V → V → ℝ) :
    act (cushion Y w) g = ∑ i ∈ Y,w i*g i i := by
  simp [act,cushion,ite_mul]
def joined (D : Arcs V W) (C : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j => ∑ e ∈ D.E,
    ((if D.fst e = i ∧ D.snd e = j then D.away C e else 0) +
      (if D.snd e = i ∧ D.fst e = j then D.away C e else 0))
omit [Fintype V] in
lemma joined_sym (D : Arcs V W) (C : Finset V) (i j : V) :
    joined D C i j = joined D C j i := by
  unfold joined
  simp only [Matrix.of_apply]
  exact sum_congr rfl fun _ _ => by simp only [and_comm,add_comm]
lemma joined_act (D : Arcs V W) (C : Finset V) (g : V → V → ℝ) :
    act (joined D C) g = ∑ e ∈ D.E, D.away C e*(g (D.fst e) (D.snd e)+g (D.snd e) (D.fst e)) := by
  simp only [act,joined,Matrix.of_apply,sum_mul]
  simp_rw [sum_comm (t:=D.E)]
  refine sum_congr rfl fun e _ => ?_
  simp [add_mul,ite_mul,ite_and,sum_add_distrib,mul_add]
omit [Fintype V] in
lemma boundary (h : D.Pattern G Y C w δ) (u : V → ℝ) :
    (∑ e ∈ D.E,D.away C e*(u (D.fst e)*u (D.snd e)+u (D.snd e)*u (D.fst e))) ≤
      ∑ i ∈ Y\C, (w-D.pay) i * (u i*u i) := by
  let g := fun i => if i ∈ C then 0 else u i
  have eq (i : V) (hi : i ∈ C) : g i=0 := if_pos hi
  have bound := h.outer g eq
  have a : ∑ i ∈ Y\C,(w-D.pay) i * (u i*u i) = ∑ i ∈ Y,(w i-D.pay i)*(g i)^2 := by
    rw [← sum_sdiff h.sub,sum_eq_zero (s:=C) (fun i hi => by simp [eq i hi]),add_zero]
    exact sum_congr rfl fun i hi => by simp only [Pi.sub_apply,g,if_neg (mem_sdiff.mp hi).2,pow_two]
  rw [a]
  simp only [sub_mul,sum_sub_distrib]
  rw [Arcs.pay,h.integrate]
  apply le_trans _ (sub_le_sub bound le_rfl)
  rw [← sum_sub_distrib]
  refine le_of_eq (sum_congr rfl ?_)
  intro e he
  by_cases a : D.snd e ∈ C
  · simp only [Arcs.away,if_pos a,Arcs.cost,eq _ a]; ring
  simp only [Arcs.away,if_neg a,Arcs.cost,g,if_neg (h.side e he)]
  ring
lemma psd_pair (h : D.Pattern G Y C w δ) :
    (cushion (Y\C) (w-D.pay)-joined D C).PosSemidef ∧
    (cushion (Y\C) (w-D.pay)+joined D C).PosSemidef := by
  constructor
  · refine psd (fun i j => by simp only [Matrix.sub_apply,cushion_sym _ _ i j,joined_sym _ _ i j]) ?_
    intro u
    rw [show ∀ R A : Matrix V V ℝ, ∀ g, act (R-A) g = act R g - act A g from by
      intros; simp only [act,Matrix.sub_apply,sub_mul,sum_sub_distrib],
      cushion_act,joined_act,sub_nonneg]
    exact boundary h _
  · refine psd (fun i j => by simp only [Matrix.add_apply,cushion_sym _ _ i j,joined_sym _ _ i j]) ?_
    intro u
    rw [show ∀ R A : Matrix V V ℝ, ∀ g, act (R+A) g = act R g + act A g from by
      intros; simp only [act,Matrix.add_apply,add_mul,sum_add_distrib],
      cushion_act,joined_act,← neg_le_iff_add_nonneg]
    have a := boundary h (fun i => |u i|)
    simp only [← abs_mul,abs_mul_self] at a
    apply le_trans _ a
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro e he
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ ((h.away_bounds C).1 e he)
    rw [neg_add]
    exact add_le_add (neg_le_abs _) (neg_le_abs _)
def gap (G : Web V) (i j : V) := 1-G.hit i j
lemma tens_gap (G : Web V) (Y : Finset V) (v : V → ℝ) :
    tens (cushion Y v) (cushion Y v) (gap G) = Arcs.gone G Y v := by
  rw [tens,cushion_act,Arcs.gone_rows]
  refine sum_congr rfl fun i _ => ?_
  rw [cushion_act,mul_sum]
  exact sum_congr rfl fun j _ => by
    by_cases a : G.link i j <;> simp [gap,Web.hit,a]
lemma row_join (h : D.Ready G Y) (C : Finset V) (f : V → ℝ) :
    act (joined D C) (fun i _ => f i) = ∑ i ∈ Y, D.inLoad C i*f i := by
  rw [joined_act,Arcs.inLoad,h.integrate]
  rfl
lemma col_join (h : D.Ready G Y) (C : Finset V) (f : V → ℝ) :
    act (joined D C) (fun _ j => f j) = ∑ i ∈ Y, D.inLoad C i*f i := by
  rw [joined_act,Arcs.inLoad,h.integrate]
  exact sum_congr rfl fun i _ => by rw [Arcs.cost,add_comm]
lemma join_const (D : Arcs V W) (C : Finset V) (x : ℝ) :
    act (joined D C) (fun _ _ => x) = 2*D.innerMass C*x := by
  rw [joined_act,← sum_mul,Arcs.innerMass]
  ring
omit [Fintype V] in
lemma joined_nonneg (h : D.Ready G Y) (C : Finset V) (i j : V) :
    0 ≤ joined D C i j := by
  simp only [joined,Matrix.of_apply]
  exact sum_nonneg fun e he => add_nonneg
    (by split; exact (h.away_bounds C).1 _ he; exact le_rfl)
    (by split; exact (h.away_bounds C).1 _ he; exact le_rfl)
lemma act_minus (A : Matrix V V ℝ) (u v : V → V → ℝ) :
    act A (fun i j => u i j-v i j) = act A u-act A v := by
  simp only [act,mul_sub,sum_sub_distrib]
lemma tensor_return (h : D.Pattern G Y C w δ) :
    4*D.innerMass C ^ 2 ≤ 2*sq G Y (D.inLoad C)+Arcs.gone G (Y\C) (w-D.pay) := by
  obtain ⟨a,b⟩ := psd_pair h
  have z := tens_le a b (gap G)
  rw [tens_gap] at z
  let A := joined D C
  have q (i j : V) :
      2*D.innerMass C*1 - load G Y (D.inLoad C) i - load G Y (D.inLoad C) j ≤
      act A (fun k l => gap G i k * gap G j l) := by
    change 2*D.innerMass C*1 - (∑ k ∈ Y,D.inLoad C k * G.hit i k) -
      (∑ l ∈ Y,D.inLoad C l * G.hit j l) ≤ _
    rw [← join_const,← row_join h.toReady,← col_join h.toReady,← act_minus,← act_minus]
    refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
    apply mul_le_mul_of_nonneg_left _ (joined_nonneg h.toReady C k l)
    unfold gap
    linarith only [mul_nonneg (G.nn i k) (G.nn j l)]
  have t : act A (fun i j => 2*D.innerMass C*1 - load G Y (D.inLoad C) i -
      load G Y (D.inLoad C) j) ≤ Arcs.gone G (Y\C) (w-D.pay) := by
    apply le_trans _ z
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (q i j) (joined_nonneg h.toReady C i j)
  unfold A at t
  rw [act_minus,act_minus,join_const,row_join h.toReady,col_join h.toReady] at t
  rw [sq,rect_load]
  linarith only [t]
omit [Fintype V] in
lemma gone_cut (_nv : Nonneg Y v) (sub : C ⊆ Y) :
    Arcs.gone G Y v = Arcs.gone G (Y\C) v + Arcs.gone G C v +
      2 * ∑ i ∈ Y\C,v i * holes G C v i := by
  have hh : ∑ i ∈ Y\C,v i * holes G C v i =
      (∑ i ∈ Y\C,v i)*(∑ i ∈ C,v i) - rect G C (Y\C) v v := by
    rw [rect_sym,rect_load,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sub,show (∑ i ∈ C,v i) - load G C v i = holes G C v i by
      linarith only [holes_add G C v i]]
  rw [hh,Arcs.gone,Arcs.gone,Arcs.gone,sq_split G sub,← sum_sdiff sub]
  ring
omit [Fintype V] in
lemma gone_increase (nv : Nonneg Y v) (sub : C ⊆ Y) :
    Arcs.gone G (Y\C) v + 2*(∑ i ∈ Y\C,v i * holes G C v i) ≤ Arcs.gone G Y v := by
  have b : 0 ≤ Arcs.gone G C v := sub_nonneg.mpr (sq_upper _ (nv.mono sub))
  rw [gone_cut nv sub]
  linarith only [b]
omit [Fintype V] in
lemma gone_limit (nv : Nonneg Y v) (sub : C ⊆ Y) :
    Arcs.gone G (Y\C) v ≤ Arcs.gone G Y v := by
  apply le_trans _ (gone_increase nv sub)
  apply le_add_of_nonneg_right
  exact mul_nonneg (by norm_num) (sum_nonneg fun i hi => mul_nonneg (nv _ (mem_sdiff.mp hi).1)
    (sum_nonneg fun j hj => nv j (sub (mem_filter.mp hj).1)))
theorem returned (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + D.innerMass C^2 ≤ D.returned G Y + Arcs.gone G Y (w-D.pay) / 4 := by
  have m : sq G Y (D.inLoad C) ≤ rect G Y Y (D.inLoad C) D.pay :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.in_bounds C j).2 (h.in_bounds C i).1) (G.nn _ _)
  linarith only [h.collect,m,tensor_return h,gone_limit (G:=G) h.residual h.sub]
theorem half (h : D.Pattern G Y C w δ) :
    D.total^2/2 + 3/4 * Arcs.gone G Y (w-D.pay) ≤ D.returned G Y + Arcs.gone G Y (w-D.pay) := by
  linarith only [returned h,sq_nonneg (D.total-2*D.innerMass C)]
def SpreadBound (D : Arcs V W) (Y C : Finset V) (w : V → ℝ) (δ : ℝ) :=
  ∀ F ⊆ C, ∀ a : ℝ, let P := ∑ i ∈ F,D.pay i
    2*a*P-a^2*((∑ i ∈ Y\C,w i)-4*D.innerMass C)-P^2/(1-δ) ≤ ∑ i ∈ F, (w-D.pay) i
omit [Fintype V] in
lemma support_paid (h : D.Pattern G Y C w δ) (s : F ⊆ C) :
    ∑ i ∈ F,D.pay i = ∑ e ∈ D.E,if D.snd e ∈ F then D.wt e else 0 := by
  let v : V → ℝ := fun i => if i ∈ F then 1 else 0
  have e : ∑ i ∈ Y,D.pay i*v i = ∑ i ∈ F,D.pay i := by
    rw [← sum_sdiff (s.trans h.sub),sum_eq_zero (s:=Y\F) (fun i hi => by
      simp [v,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [v,hi]
  rw [← e,Arcs.pay,h.integrate]
  exact sum_congr rfl fun i hi => by
    simp only [Arcs.cost,v,if_neg (fun e => h.side i hi (s e)),zero_add,mul_ite,mul_one,mul_zero]
omit [Fintype V] in
lemma norm_minor (pw : Positive Y w) (f x : V → ℝ) :
    2*(∑ i ∈ Y,x i*f i) - (∑ i ∈ Y,w i*(f i)^2) ≤ normCost Y w x := by
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have a := pw i hi
  apply (le_div_iff₀ a).mpr
  linarith only [sq_nonneg (w i*f i-x i)]
omit [Fintype V] in
theorem spread_of (h : D.Pattern G Y C w δ) (pw : Positive Y w)
    (ud : δ < 1) (t : V → ℝ) (nt : Nonneg Y t) (ub : ∀ i ∈ Y,t i ≤ 1)
    (off : ∀ i ∉ C,t i = 0)
    (p : ∀ v, normCost Y w (D.both v) - (∑ i ∈ Y,D.both v i*t i)^2/(1-δ) ≤
       normCost D.E D.wt v) : SpreadBound D Y C w δ := by
  intro F s a P
  let v := fun e => if D.snd e ∈ F then D.wt e else 2*a*D.away C e
  let f := fun i => if i ∈ C then if i ∈ F then (1:ℝ) else 0 else a
  have e : (∑ i ∈ Y, D.both v i*t i)^2 ≤ P^2 := by
    rw [h.integrate]
    unfold P
    rw [support_paid h s]
    apply pow_le_pow_left₀
    · refine sum_nonneg fun i hi => ?_
      unfold Arcs.cost v Arcs.away
      rw [off _ (h.side i hi),zero_add]
      by_cases b : D.snd i ∈ C
      · rw [if_pos b,mul_zero]
        apply mul_nonneg _ (nt _ (h.right i hi))
        split; exact h.pos.nn i hi; exact le_rfl
      rw [off _ b,mul_zero]
    refine sum_le_sum fun i hi => ?_
    unfold Arcs.cost v Arcs.away
    rw [off _ (h.side i hi),zero_add]
    by_cases b : D.snd i ∈ C
    · rw [if_pos b,mul_zero]
      split
      · exact mul_le_of_le_one_right (h.pos.nn i hi) (ub _ (h.right i hi))
      rw [zero_mul]
    rw [off _ b,mul_zero,if_neg (fun e => b (s e))]
  have r : (∑ i ∈ Y, w i*(f i)^2) = (∑ i ∈ Y\C,w i)*a^2+∑ i ∈ F,w i := by
    rw [← sum_sdiff h.sub,sum_mul]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [f,(mem_sdiff.mp hi).2]
    rw [← sum_sdiff s,sum_eq_zero (s:=C\F) (fun i hi => by
      simp [f,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [f,s hi,hi]
  have q : 2*(∑ i ∈ Y,D.both v i*f i) - normCost D.E D.wt v =
      (1+2*a)*P+4*a^2*D.innerMass C := by
    unfold P
    rw [h.integrate,normCost,support_paid h s,Arcs.innerMass,mul_sum,mul_sum,mul_sum,
      ← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have n := h.pos i hi
    simp only [v,Arcs.cost,f,Arcs.away,if_neg (h.side i hi)]
    by_cases g : D.snd i ∈ F
    · rw [if_pos g,if_pos (s g),if_pos g,if_pos g,if_pos (s g)]
      field_simp
      ring
    simp only [if_neg g]
    split <;> field_simp <;> ring
  have j := norm_minor pw f (D.both v)
  rw [r] at j
  simp only [Pi.sub_apply,sum_sub_distrib]
  unfold P at *
  linarith only [p v,q,j,div_le_div_of_nonneg_right e (sub_nonneg.mpr ud.le)]
open Game617 Desk Soft
open Arcs
omit [Fintype V] in
lemma split_return (h : D.Pattern G Y C w δ) :
    rect G C Y D.pay D.pay + (1/2)*rect G Y Y (D.inLoad C) D.pay ≤ D.returned G Y := by
  let v := fun i => if i ∈ C then load G Y D.pay i else 0
  have a : (∑ i ∈ Y,D.pay i*v i) = rect G C Y D.pay D.pay := by
    rw [← sum_sdiff h.sub,sum_eq_zero (s:=Y\C) (fun i hi => by simp [v,(mem_sdiff.mp hi).2]),
      zero_add,rect_load]
    exact sum_congr rfl fun i hi => by simp [v,hi]
  rw [← a,Arcs.returned,rect_load,rect_load,gather_sum h.right,Arcs.inLoad,Arcs.pay,
    h.integrate,h.integrate,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases e : D.snd i ∈ C
  · simp [Arcs.away,e,Arcs.cost,v,h.side i hi,Arcs.pay]
  have j := mul_le_mul_of_nonneg_left (h.heavy _ hi e) (h.pos.nn _ hi)
  unfold Arcs.pay at j
  simp only [Arcs.away,if_neg e,Arcs.cost,v,Arcs.pay,if_neg (h.side i hi)]
  linarith only [j]
omit [Fintype V] in
lemma mixed (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + (1/2)*sq G Y (D.inLoad C) +
      (3/2)*rect G Y C (D.inLoad C) D.pay ≤ D.returned G Y := by
  have r := split_return h
  rw [rect_right G h.sub C D.pay D.pay,rect_right G h.sub Y (D.inLoad C) D.pay] at r
  have s : rect G C C D.pay D.pay = (D.total-D.innerMass C)^2 := by
    rw [← sq, sq_full h.cl,h.in_clique]
  have a (T : Finset V) (v : V → ℝ) :
      rect G C T (D.inLoad C) v = 0 := by
    rw [rect_load]
    exact sum_eq_zero fun i hi => by rw [h.in_off i hi,zero_mul]
  have b (v : V → ℝ) : rect G Y C v (D.inLoad C) = 0 := by rw [rect_sym,a]
  have u : sq G Y (D.inLoad C) ≤ rect G Y (Y\C) (D.inLoad C) D.pay := by
    rw [sq,rect_right G h.sub,b,add_zero]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.in_bounds C j).2 (h.in_bounds C i).1) (G.nn _ _)
  have q : rect G Y C (D.inLoad C) D.pay ≤ rect G C (Y\C) D.pay D.pay := by
    rw [rect_left G h.sub,a,add_zero,rect_sym G C]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.in_bounds C i).2 (h.pay_nn _)) (G.nn _ _)
  linarith only [r,s,u,q]
lemma unit_mix {j x y L r : ℝ} (nx : 0 ≤ x) (ny : 0 ≤ y) (hx : x ≤ j) (hy : y ≤ j)
    (r0 : 0 ≤ r) (r1 : r ≤ 3/2) (r2 : r ≤ 4*L*j) :
    r*j ≤ 3/2*(j-x+(j-y))+4*L*x*y := by
  have u := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  rcases (nx.trans hx).eq_or_lt with e|pj
  · rw [← e,show x=0 by linarith,show y=0 by linarith]
    norm_num
  apply le_of_mul_le_mul_left _ pj
  linarith only [mul_le_mul_of_nonneg_left u r0,
    mul_le_mul_of_nonneg_right r2 (mul_nonneg nx ny),
    mul_le_mul_of_nonneg_left r1 (mul_nonneg pj.le (add_nonneg
      (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)))]
omit [Fintype V] in
lemma collect_scaled (h : D.Pattern G Y C w δ) {ρ r : ℝ}
    (p : 0 ≤ ρ) (nr : 0 ≤ r) (ur : r ≤ 3/2) (u : r ≤ 4*ρ*(D.total-D.innerMass C)) :
    r*(D.total-D.innerMass C)*D.innerMass C ≤
       3/2*rect G Y C (D.inLoad C) D.pay +
       2*ρ * ∑ i ∈ Y\C,(w-D.pay) i * (holes G C D.pay i * holes G C D.pay i) := by
  have t := boundary h (holes G C D.pay)
  let j := D.total-D.innerMass C
  have b (i : V) : 0 ≤ holes G C D.pay i ∧ holes G C D.pay i ≤ j := by
    refine ⟨sum_nonneg (fun _ _ => h.pay_nn _),?_⟩
    unfold j
    rw [← h.in_clique]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => h.pay_nn _)
  have e (i : V) : load G C D.pay i = j - holes G C D.pay i := by
    unfold j
    linarith only [h.in_clique,holes_add G C D.pay i]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left t (by positivity)))
  rw [Arcs.innerMass,rect_load,Arcs.inLoad,h.integrate,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [Arcs.cost,e,e]
  have a := b (D.fst i)
  have c := b (D.snd i)
  unfold j at *
  rw [← Arcs.innerMass]
  linarith only [mul_le_mul_of_nonneg_left
    (unit_mix a.1 c.1 a.2 c.2 nr ur u) ((h.away_bounds C).1 _ hi)]
omit [Fintype V] in
lemma cross_bound (h : D.Pattern G Y C w δ) (y : SpreadBound D Y C w δ)
    {l : ℝ} (pl : 0 < l) (k : (∑ i ∈ Y\C,w i)-4*D.innerMass C ≤ l) :
    2*(1/l-1/(1-δ))*(∑ i ∈ Y\C, (w-D.pay) i * (holes G C D.pay i * holes G C D.pay i)) +
      Arcs.gone G (Y\C) (w-D.pay) ≤ Arcs.gone G Y (w-D.pay) := by
  rw [add_comm]
  apply le_trans _ (gone_increase h.residual h.sub)
  refine add_le_add le_rfl ?_
  rw [mul_assoc,mul_sum,mul_sum _ _ (2:ℝ),mul_sum]
  apply sum_le_sum
  intro i hi
  let z := holes G C D.pay i
  have e := y (missed G C i) (filter_subset ..) (z/l)
  have v : (1/l-1/(1-δ))*(z*z) ≤ holes G C (w-D.pay) i := by
    change 2*(z/l)*z-(z/l)^2*((∑ i ∈ Y\C,w i)-4*D.innerMass C)-z^2/(1-δ) ≤ _ at e
    apply le_trans _ e
    have eq : (z/l)^2*l=z^2/l := by field_simp
    simp only [div_eq_mul_inv] at eq ⊢
    simp only [div_eq_mul_inv] at e
    linarith only [eq,mul_le_mul_of_nonneg_left k (sq_nonneg (z*l⁻¹))]
  have n := h.residual i (mem_sdiff.mp hi).1
  dsimp only [z] at v
  linarith only [mul_le_mul_of_nonneg_left v n]
theorem recover (h : D.Pattern G Y C w δ) (y : SpreadBound D Y C w δ)
    {l r : ℝ} (pl : 0 < l) (k : (∑ i ∈ Y\C,w i)-4*D.innerMass C ≤ l)
    (u : l ≤ 1-δ) (nr : 0 ≤ r) (ur : r ≤ 3/2)
    (cost : r*l*(1-δ) ≤ 4*(1-δ-l)*(D.total-D.innerMass C)) :
    (D.total-D.innerMass C)^2+D.innerMass C^2+r*(D.total-D.innerMass C)*D.innerMass C ≤
      D.returned G Y+Arcs.gone G Y (w-D.pay) := by
  have t := pl.trans_le u
  have c : r ≤ 4*(1/l-1/(1-δ))*(D.total-D.innerMass C) := by
    field_simp
    linarith only [cost]
  have b := collect_scaled h (sub_nonneg.mpr (one_div_le_one_div_of_le pl u)) nr ur c
  have n : 0 ≤ Arcs.gone G (Y\C) (w-D.pay) :=
    sub_nonneg.mpr (sq_upper _ (h.residual.mono sdiff_subset))
  linarith only [mixed h,tensor_return h,cross_bound h y pl k,b,n]
namespace Gain
variable {z q j n l S u a : ℝ}
structure Data (z q j n l S u : ℝ) : Prop where
  size : j+n=q
  nj : 0 ≤ j
  nn : 0 ≤ n
  row : q ≤ z
  cap : z ≤ 0.224
  sig : 0.94 ≤ S
  cover : j ≤ l
  bound : l+4*n ≤ 4.001*z
  paid : j^2+n^2 ≤ u
  extra : 0 < l → ∀ r, 0 ≤ r → r ≤ 3/2 → r*l*S ≤ 4*(S-l)*j →
    j^2+n^2+r*j*n ≤ u
namespace Data
variable (dta : Data z q j n l S u)
include dta
lemma nq : 0 ≤ q := dta.size ▸ add_nonneg dta.nj dta.nn
lemma alternative :
    q^2 ≤ u+1/2*j*n ∨
      ∀ t : ℝ, q^2 ≤ u+(2-8*t)*j*n+4*t^2*l*n+4*j^2*n/S := by
  have ps : 0 < S := by linarith only [dta.sig]
  have ls : l ≤ S := by linarith only [dta.bound,dta.nn,dta.cap,dta.sig]
  have e : q^2=j^2+n^2+2*j*n := by rw [← dta.size]; ring
  rcases (dta.nj.trans dta.cover).eq_or_lt with el|pl
  · have z : j=0 := by linarith only [el,dta.nj,dta.cover]
    left; linarith only [dta.paid,e,congrArg (· * n) z]
  let r := 4*(S-l)*j/(l*S)
  have nr : 0 ≤ r := div_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr ls)) dta.nj) (mul_pos pl ps).le
  rcases le_total (3/2:ℝ) r with h|h
  · left
    have c := dta.extra pl (3/2) (by norm_num) le_rfl (by
      rw [mul_assoc]; exact (le_div_iff₀ (mul_pos pl ps)).mp h)
    linarith only [e,c]
  right
  have c := dta.extra pl r nr h (by
    rw [mul_assoc]; exact (div_mul_cancel₀ _ (mul_pos pl ps).ne').le)
  intro t
  have hh : (8*t*j-4*t^2*l)-4*j^2/S ≤ r*j := by
    unfold r
    field_simp
    linarith only [mul_nonneg ps.le (sq_nonneg (j-t*l))]
  have g := mul_le_mul_of_nonneg_right hh dta.nn
  rw [sub_mul,div_mul_eq_mul_div] at g
  linarith only [c,e,g]
end Data
end Gain
theorem gain {z : ℝ} (h : D.Pattern G Y C w δ) (s : SpreadBound D Y C w δ)
    (ud : δ ≤ 0.06) (qz : D.total ≤ z) (uz : z ≤ 0.224)
    (sz : (∑ i ∈ Y\C,w i) ≤ 4.001*z) :
    Gain.Data z D.total (D.total-D.innerMass C) (D.innerMass C)
      ((∑ i ∈ Y\C,w i)-4*D.innerMass C) (1-δ)
      (D.returned G Y + Arcs.gone G Y (w-D.pay)) := by
  have nn : 0 ≤ D.innerMass C := sum_nonneg (h.away_bounds C).1
  have nj : 0 ≤ D.total-D.innerMass C := by
    rw [← h.in_clique]
    exact sum_nonneg fun _ _ => h.pay_nn _
  refine ⟨by ring,nj,nn,qz,uz,by linarith only [ud],by linarith only [h.count],
    by linarith only [sz],?_,?_⟩
  · have a : 0 ≤ Arcs.gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ h.residual)
    linarith only [returned h,a]
  · intro pl r nr ur hr
    exact recover h s pl le_rfl (by linarith only [ud,uz,sz,nn]) nr ur hr
end Savings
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
lemma mono (g : Gap X l) (s : Y ⊆ X) : Gap Y l := fun i hi => g i (s hi)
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
variable {T m d M S u b c : ℝ}
def den (δ T : ℝ) := (1-δ)^2+δ*T
def due (δ T : ℝ) := T*(2-3*δ+T)
def cut (δ T : ℝ) := δ*(1-δ+T)
lemma cutoff (pd : 0 ≤ δ) (ud : δ ≤ 1/2) (nt : 0 ≤ T) :
    0 < den δ T ∧ 0 ≤ cut δ T ∧ cut δ T ≤ den δ T := by
  have h : 0 < 1-δ := by linarith
  unfold den cut
  refine ⟨by positivity,by positivity,?_⟩
  linarith only [mul_nonneg h.le (by linarith only [ud] : 0 ≤ 1-2*δ)]
lemma identity (δ T m M b c : ℝ) (hb : b = den δ T) (hc : c = cut δ T) :
    let X := b*(m-1)-δ*due δ T
    (b*m-c*M)^2 - (1-δ)*(b^2*m-(2*b*c-c^2)*M) -
      δ*(b*(m+T)-c*(M+T))^2 =
      (1-δ)*((X+c*(T-M))^2+b*X+c^2*(T-M)) := by
  intro X
  simp only [X,hb,hc,den,due,cut]
  ring
lemma scalar (pd : 0 ≤ δ) (ud : δ ≤ 1/2) (nt : 0 ≤ T) (u : M ≤ T)
    (hb : b = den δ T) (hc : c = cut δ T)
    (test : (b*m-c*M)^2 ≤ (1-δ)*(b^2*m-(2*b*c-c^2)*M)+δ*(b*(m+T)-c*(M+T))^2) :
    den δ T * (m-1) ≤ δ * due δ T := by
  have p : 0 < 1-δ := by linarith
  have a := (cutoff pd ud nt).1
  have i := identity δ T m M b c hb hc
  dsimp only at i
  by_contra! h
  rw [← hb] at a h
  have v := mul_pos p (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (sq_nonneg (b*(m-1)-δ*due δ T + c*(T-M))) (mul_pos a (sub_pos.mpr h)))
      (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr u)))
  linarith only [v,i,test]
def long (l : V → ℝ) (i : V) : ℝ := if l i = 1 then 0 else 1
def tweak (w l : V → ℝ) (b c : ℝ) (i : V) := w i * (b-c*long l i)
lemma estimate (p : Pal G X w l δ) (pw : Positive X w) (g : Gap X l)
    (cl : Full G X) (pd : 0 ≤ δ) (ud : δ ≤ 1/2)
    (mass : ∑ i ∈ X,w i = m) (len : lengthCost X w l = T) :
    den δ T * (m-1) ≤ δ * due δ T := by
  have nt : 0 ≤ T := len ▸ len_nonneg pw.nn g.lower
  let M := ∑ i ∈ X,w i * long l i
  have u : M ≤ T := by
    rw [← len]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (pw.nn _ hi)
    rcases g i hi with e|e
    · simp [long,e]
    unfold long; split <;> linarith only [e]
  let b := den δ T
  let c := cut δ T
  obtain ⟨ab,nc,cb⟩ := cutoff pd ud nt
  have n : Nonneg X (tweak w l b c) := by
    intro i hi
    apply mul_nonneg (pw.nn _ hi)
    unfold long b c
    split <;> linarith only [cb,ab]
  have cost : normCost X w (tweak w l b c) = b^2*m-(2*b*c-c^2)*M := by
    unfold normCost M
    rw [← mass,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e := pw i hi
    unfold tweak long
    split <;> field_simp <;> ring
  have sum : ∑ i ∈ X, tweak w l b c i = b*m-c*M := by
    unfold M
    rw [← mass,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold tweak; ring
  have t : ∑ i ∈ X,l i*tweak w l b c i = b*(m+T)-c*(M+T) := by
    unfold M
    rw [← mass,← len,lengthCost,← sum_add_distrib,← sum_add_distrib,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold tweak long
    split
    · rw [‹l i=1›]; ring
    ring
  have q := p _ n
  rw [sq_full cl,sum,cost,t] at q
  exact scalar pd ud nt u rfl rfl q
lemma line (pd : 0 ≤ δ) (ud : δ ≤ 0.06) (nt : 0 ≤ T) :
    due δ T ≤ den δ T * ((2+1.04*δ+T)*T) := by
  have h : (2-3*δ+T) ≤ den δ T * (2+1.04*δ+T) := by
    unfold den
    linarith only [mul_le_mul_of_nonneg_left ud pd,pow_nonneg pd 3,
      mul_nonneg pd (sq_nonneg T),mul_nonneg (sq_nonneg δ) nt,pd]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h nt).trans_eq (by ring) |>.trans' (by unfold due; exact le_of_eq (by ring))
lemma last (s : System G X w l δ 1) (g : Gap X l)
    (pd : 0 ≤ δ) (ud : δ ≤ 0.06) (len : lengthCost X w l = T) :
    (∑ i ∈ X,w i) ≤ 1+δ*((2+1.04*δ+T)*T) := by
  have nt : 0 ≤ T := len ▸ len_nonneg s.pos.nn s.len
  have a := estimate s.pal s.pos g s.clique pd (by linarith) rfl len
  apply le_of_mul_le_mul_left _ (cutoff pd (by linarith : δ ≤ 1/2) nt).1
  linarith only [a,mul_le_mul_of_nonneg_left (line pd ud nt) pd]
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
open Arcs Soft Strong
variable {z γ c d e T J H P K Q k : ℝ}
lemma rest_le (u : Cut Y t) (p : Positive Y w) :
    (∑ i ∈ Y\part Y t, w i) ≤ ∑ i ∈ tail Y t,rem w t i := by
  have j := u.rest w (fun _ => 1)
  simp only [mul_one] at j
  rw [j]
  exact le_add_of_nonneg_right (sum_nonneg fun i hi =>
    mul_nonneg (p.nn i (part_sub _ _ hi)) (sub_nonneg.mpr (u.ub i)))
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
def Simple (D : Arcs V W) :=
  ∀ i ∈ D.E, ∀ j ∈ D.E,
    D.fst j ∈ ({D.fst i,D.snd i} : Finset V) →
    D.snd j ∈ ({D.fst i,D.snd i} : Finset V) → i = j
lemma no_loop (r : D.Ready G Y) (e : W) (he : e ∈ D.E) : D.fst e ≠ D.snd e := by
  intro h
  exact r.gap e he (by rw [h]; exact G.diag _)
lemma load_single {v : W → ℝ} (r : D.Ready G Y) (a : Nonneg D.E v) (i : V) :
    D.both v i ≤ ∑ e ∈ D.E, v e := by
  rw [both,Pi.add_apply,gather,gather,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have u := no_loop r _ he
  have b := a e he
  split_ifs <;> first | linarith | grind
lemma once {v : W → ℝ} (r : D.Ready G Y) (u : Simple D)
    (a : Nonneg D.E v) (i : W) (hi : i ∈ D.E) :
    D.cost (D.both v) i ≤ (∑ e ∈ D.E,v e)+v i := by
  have p := no_loop r i hi
  have h (x y : V) (b : ℝ) (nb : 0 ≤ b) (w : ℝ)
      (nw : 0 ≤ w) (e : (x=D.fst i ∨ x=D.snd i) → (y=D.fst i ∨ y=D.snd i) → w=b) :
      ((if x=D.fst i then b else 0)+(if y=D.fst i then b else 0))+
      ((if x=D.snd i then b else 0)+(if y=D.snd i then b else 0)) ≤ b+w := by
    split_ifs <;> grind
  have t : v i = ∑ j ∈ D.E,if i=j then v j else 0 := by simp [hi]
  rw [cost,both,Pi.add_apply,Pi.add_apply,gather,gather,gather,gather,t]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun j hj => h _ _ _ (a _ hj) _ ?_ ?_
  · split; exact a _ hj; exact le_rfl
  · intro x y
    exact if_pos (u i hi j hj (by simpa using x) (by simpa using y))
lemma energy_sum {v : W → ℝ} (r : D.Ready G Y) (u : Simple D) (a : Nonneg D.E v) :
    (∑ i ∈ Y,(D.both v i)^2) ≤ (D.E.card+1:ℝ)*(∑ e ∈ D.E,(v e)^2) := by
  simp only [pow_two]
  rw [r.integrate]
  apply le_trans (sum_le_sum fun e he => mul_le_mul_of_nonneg_left (once r u a _ he) (a _ he))
  simp only [mul_add,sum_add_distrib,← sum_mul]
  have h := sq_sum_le_card_mul_sum_sq (s:=D.E) (f:=v)
  simp only [pow_two] at h
  linarith only [h]
lemma diagonal {v : W → ℝ} (r : D.Ready G Y) (a : Nonneg D.E v) :
    (∑ i ∈ D.E, v i^2) ≤ sq G Y (gather D.E D.snd v) := by
  rw [sq,rect_load,gather_sum r.right]
  refine sum_le_sum fun i hi => ?_
  rw [pow_two]
  apply mul_le_mul_of_nonneg_left _ (a _ hi)
  apply le_trans _ (single_le_sum (f:=fun k => gather D.E D.snd v k*G.hit (D.snd i) k)
    (fun _ _ => mul_nonneg (gather_nn _ a _) (G.nn ..)) (r.right _ hi))
  rw [Web.on (G.diag _),mul_one]
  apply le_trans _ (single_le_sum (f:=fun e => if D.snd e = D.snd i then v e else 0)
    (s:=D.E) (by intro j hj; split; exact a _ hj; exact le_rfl) hi)
  simp
lemma uniform {B c : ℝ} (pd : 0 < δ) (r : 1-δ=δ*B) (pb : 1 ≤ B)
    (rd : D.Ready G Y) (sim : Simple D) (hc : c = (D.E.card:ℝ)+1-1/B)
    (pc : 0 < c) (wt : ∀ i ∈ D.E, D.wt i=δ/c) :
    D.Valid G Y (fun _ => δ) δ ∧ D.total=δ*((D.E.card:ℝ)/c) := by
  have bp : 0 < B := zero_lt_one.trans_le pb
  have co : (D.E.card:ℝ) ≤ c := by linarith only [hc,(div_le_one bp).mpr pb]
  have q : D.total=δ*((D.E.card:ℝ)/c) := by
    rw [total,sum_congr rfl wt,sum_const,nsmul_eq_mul]
    ring
  refine ⟨⟨rd,fun i _ => (load_single rd rd.pos.nn i).trans
    (q.le.trans (mul_le_of_le_one_right pd.le ((div_le_one pc).mpr co))),?_⟩,q⟩
  intro v nv
  have val : normCost D.E D.wt v = (∑ i ∈ D.E, v i^2)*c/δ := by
    rw [normCost,sum_mul,sum_div]
    exact sum_congr rfl fun i hi => by rw [wt i hi]; field_simp
  rw [r,val,normCost,← sum_div]
  have simp' (x : ℝ) : δ*B*(x/δ)=B*x := by field_simp
  rw [simp',simp']
  have k := mul_le_mul_of_nonneg_left (energy_sum rd sim nv) bp.le
  have u := congrArg (fun y => B*y*(∑ i ∈ D.E,v i^2)) hc
  rw [mul_sub,mul_one_div,div_self bp.ne'] at u
  linarith only [k,u,diagonal rd nv]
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
def touched (G : Web V) (S : Finset V) :=
  (pins G S).image Prod.fst ∪ (pins G S).image Prod.snd
lemma count_touched : (touched G S).card ≤ 2*(pins G S).card := by
  rw [two_mul]
  exact (card_union_le ..).trans (add_le_add card_image_le card_image_le)
lemma touch {e : V × V} (h : e ∈ pins G S) :
    e.1 ∈ touched G S ∧ e.2 ∈ touched G S :=
  ⟨mem_union_left _ (mem_image_of_mem _ h),mem_union_right _ (mem_image_of_mem _ h)⟩
lemma touched_sub : touched G S ⊆ S := by
  intro x hx
  rcases mem_union.mp hx with ha|ha
  · obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact (edges_mem (mem_filter.mp he).1).1
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  exact (edges_mem (mem_filter.mp he).1).2.1
lemma see (hx : x ∈ S \ touched G S) (hy : y ∈ S) : G.link x y := by
  by_contra c
  obtain ⟨s,n⟩ := mem_sdiff.mp hx
  have e : (x,y) ∈ edges G S S := mem_filter.mpr ⟨mem_product.mpr ⟨s,hy⟩,c⟩
  by_cases h : before (x,y)
  · exact n (touch (G:=G) (S:=S) (e:=(x,y)) (mem_filter.mpr ⟨e,h⟩)).1
  exact n (touch (G:=G) (S:=S) (e:=(x,y).swap)
      (mem_filter.mpr ⟨(flip e).1,(flip e).2.mpr h⟩)).2
def inner (G : Web V) (S : Finset V) (δ B : ℝ) : Arcs V (V × V) :=
  ⟨pins G S,Prod.fst,Prod.snd,fun _ => δ/((pins G S).card+1-1/B)⟩
lemma inner_simple : Simple (inner G S δ B) := by
  intro i hi j hj p q
  change j.1 ∈ ({i.1,i.2} : Finset V) at p
  change j.2 ∈ ({i.1,i.2} : Finset V) at q
  have u : before i := (mem_filter.mp hi).2
  have v : before j := (mem_filter.mp hj).2
  unfold before at u v
  simp only [mem_insert,mem_singleton] at p q
  rcases p with h|h <;> rcases q with k|k <;> rw [h,k] at v
  · exact (lt_irrefl _ v).elim
  · exact Prod.ext h.symm k.symm
  · exact (not_lt.mpr u.le v).elim
  · exact (lt_irrefl _ v).elim
lemma inner_good (p : 0 < δ) (s : S ⊆ Y)
    (q : 0 < (pins G S).card+(1:ℝ)-1/B) : (inner G S δ B).Ready G Y :=
  ⟨fun _ _ => div_pos p q,fun _ he => s (edges_mem (mem_filter.mp he).1).1,
    fun _ he => s (edges_mem (mem_filter.mp he).1).2.1,
    fun _ he => (edges_mem (mem_filter.mp he).1).2.2⟩
lemma shortage (M : Core N r X a) (ns : S.card = r) {i : V} (ni : i ∉ S) :
    r-1 ≤ (holes (fromGraph N) (S \ touched (fromGraph N) S) i).card +
      3*(pins (fromGraph N) S).card := by
  have t := M.pal.small_mass (insert i S)
  rw [card_insert_of_notMem ni,ns,mul_add,mul_one,mass_insert _ ni,
    ← missing_count,← two_pins] at t
  have d := deg_split Nᶜ (touched_sub (G:=fromGraph N) (S:=S)) i
  have e : deg Nᶜ (touched (fromGraph N) S) i ≤ 2*(pins (fromGraph N) S).card :=
    by rw [← card_holes]; exact (card_filter_le _ _).trans count_touched
  rw [card_holes]
  omega
def Enough (B h z u : ℝ) :=
  let k := B-3*h
  let g := h/(h+1-1/B)
  let q := z*k/(z+(1-z/B)*k)
  0 ≤ k ∧ 0 < h+1-1/B ∧ z+u ≤ g+q ∧ g ≤ q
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
open Soft Game617 Local617
variable {N : SimpleGraph V} {u v y p c s z b x e f h : ℝ} {i : V}
structure Point (x e p : ℝ) : Prop where
  nx : 0 ≤ x
  ux : x ≤ 1
  np : 0 ≤ p
  cap : e ≤ 0.75001
  direct : ∀ y : ℝ, 0 < y → (1+y*x)*(e-y*p) ≤ 1
  share : ∃ s, 0 ≤ s ∧ 0.24999*s ≤ p ∧ (∀ y : ℝ, 2 ≤ y → s ≤ x →
    (1-x+2*s+y*(x-s)*(1+s))*(e-y*p+0.24999*y*s) ≤ 1-x+2*s)
lemma share_bound (ps : 0 ≤ s) (ux : x ≤ 1) (sx : s ≤ x)
    (pb : 0 < b) (py : 2 ≤ y) (lo : b*(x-s) ≤ f)
    (hi : f ≤ b*(1+s)) (up : h+0.24999*b*s ≤ b*p)
    (mn : f ≤ denom (b*(1+s)) (b/y) f * (1-e+h/(b/y))) :
    (1-x+2*s+y*(x-s)*(1+s))*(e-y*p+0.24999*y*s) ≤ 1-x+2*s := by
  have ny : 0 < y := by linarith
  have ns : 0 < 1+s := by linarith
  have pc : 0 < b*(1+s) := by positivity
  have nf : 0 ≤ f := (mul_nonneg pb.le (sub_nonneg.mpr sx)).trans lo
  let D := 1-x+2*s+y*(x-s)*(1+s)
  have t : 0 < D := by
    have : x-s ≠ 0 ∨ x=s := ne_or_eq (x-s) 0 |>.imp_right sub_eq_zero.mp
    rcases this with u|u
    · have := mul_pos (mul_pos ny (lt_of_le_of_ne (sub_nonneg.mpr sx) (Ne.symm u))) ns
      unfold D; linarith
    rw [show D = 1+s by unfold D; rw [u]; ring]
    exact ns
  let M := b*(1+s)-f+y*f*(1+s)
  have pm : 0 < M := by
    by_cases z : f = 0
    · simpa [M,z] using pc
    have := mul_pos (mul_pos ny (lt_of_le_of_ne nf (Ne.symm z))) ns
    unfold M; linarith
  have a : M*(e-y*h/b) ≤ b*(1+s)-f := by
    unfold denom at mn
    field_simp at mn
    unfold M
    field_simp
    linarith only [mn]
  have a' : D*(e-y*h/b) ≤ 1-x+2*s := by
    apply le_of_mul_le_mul_left _ pm
    have w := mul_nonneg (sub_nonneg.mpr lo) (show (0:ℝ) ≤ y*(1+s)^2 by positivity)
    have eq : (b*(1+s)-f)*D ≤ M*(1-x+2*s) := by
      unfold D M
      linarith only [w]
    linarith only [eq,mul_le_mul_of_nonneg_right a t.le]
  have w : e-y*p+0.24999*y*s ≤ e-y*h/b := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left up ny.le]
  exact (mul_le_mul_of_nonneg_left w t.le).trans a'
structure Start (G : Web V) (Y J : Finset V) (t g : V → ℝ) (δ p h : ℝ) (D : Arcs V W) : Prop where
  pd : 0 < δ
  ud : δ < 1
  book : Book G Y (part Y t) J (fun _ => δ) (fun _ => 0) g δ 0.49998 ((1-δ)*p) D
  chart : Chart G Y (fun _ => δ) (fun _ => 0) t g δ 0.49998 h D
  pay : h+(∑ i ∈ part Y t, δ*(1-t i)*g i) = (1-δ)*p
lemma start [Fintype V] (G : Web V) (Y : Finset V) (pd : 0 < δ) (ud : δ < 1) :
    ∃ J t g p h, ∃ D : Arcs V (V×V), Start G Y J t g δ p h D := by
  let w : V → ℝ := fun _ => δ
  let l : V → ℝ := fun _ => 0
  have a (i : V) : 0 < Desk.stocked Y w i := by unfold Desk.stocked; split; exact pd; norm_num
  have u (i : V) : 0 ≤ Desk.stocked Y l i := by unfold Desk.stocked; split; exact le_rfl; norm_num
  have s := sub_pos.mpr ud
  obtain ⟨d,c,t,Q,H⟩ := (Projected.testing s (Desk.stocked Y w)).play (Desk.market G Y) a u 0.49998
  have K : Desk.Play G Y (part Y t) (Y.filter (fun i => t i=1)) w l s 0.49998 d c t Q :=
    ⟨H,by norm_num,rfl,rfl⟩
  let M := Projected.budget (Desk.stocked Y w) c (part Y t) Q
  refine ⟨Y.filter (fun i => t i=1),t,_,M/(1-δ),_,_,pd,ud,?_,record K (fun _ _ => pd),?_⟩
  · rw [mul_div_cancel₀ _ s.ne']
    exact K.book
  rw [mul_div_cancel₀ _ s.ne']
  have eq := Projected.portion_eq s (Desk.stocked Y w) t c (part Y t) Q
  refine Eq.trans ?_ eq
  refine congrArg (Projected.portion s (Desk.stocked Y w) t c (part Y t) Q + ·) (sum_congr rfl ?_)
  intro i hi
  rw [Desk.stocked_here (part_sub Y t hi)]
namespace Start
variable (m : Start G Y J t g δ p h D)
include m
lemma paid : 0 ≤ h ∧ 0.24999*(∑ i ∈ part Y t,δ*(1-t i)) ≤ (1-δ)*p-h := by
  have a : 0 ≤ h := le_trans (sum_nonneg fun i hi =>
      mul_nonneg (mul_nonneg m.pd.le (m.chart.cut.nn i)) (m.chart.positive _ (part_sub Y t hi)))
    m.chart.allocated
  refine ⟨a,?_⟩
  rw [← m.pay,mul_sum,add_sub_cancel_left]
  apply sum_le_sum
  intro i hi
  rcases eq_or_lt_of_le (m.chart.cut.ub i) with k|k
  · simp [k]
  have l := m.chart.large i (mem_filter.mpr ⟨part_sub Y t hi,k⟩)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg m.pd.le (sub_nonneg.mpr k.le))
lemma direct (hi : i ∈ Y) (eq : (1-δ)*x = δ*(missed G (part Y t) i).card)
    (py : 0 < y) :
    (1+y*x)*(1-g i-y*p) ≤ 1 := by
  have pb := sub_pos.mpr m.ud
  have z := m.book.rough i hi (missed G (part Y t) i) (filter_subset ..)
    (fun _ hj => (mem_filter.mp hj).2) ((1-δ)/y) (by positivity)
  simp only [sub_zero,mul_one,sum_const,nsmul_eq_mul] at z
  rw [mul_comm (↑(missed G (part Y t) i).card : ℝ),← eq] at z
  have e : (1-δ)*p/((1-δ)/y) = y*p := by field_simp
  rw [e] at z
  field_simp at z
  linarith only [z]
lemma point (hi : i ∈ Y\part Y t) (eq : (1-δ)*x = δ*(missed G (part Y t) i).card)
    (size : δ*(part Y t).card ≤ 1-δ) : Point x (1-g i) p := by
  let R := fun j => δ*(1-t j)
  let S := ∑ j ∈ part Y t, R j
  let s := S/(1-δ)
  have pb := sub_pos.mpr m.ud
  have r (j : V) : 0 ≤ R j := mul_nonneg m.pd.le (sub_nonneg.mpr (m.chart.cut.ub j))
  have ns : 0 ≤ S := sum_nonneg fun i _ => r i
  have ps : 0 ≤ s := div_nonneg ns pb.le
  have es : (1-δ)*s=S := mul_div_cancel₀ _ pb.ne'
  have sp : 0.24999*s ≤ p := by
    have q : 0.24999*S ≤ (1-δ)*p-h := m.paid.2
    apply le_of_mul_le_mul_left _ pb
    linarith only [q,es,m.paid.1]
  have sx : missed G (part Y t) i ⊆ part Y t := filter_subset ..
  have sz := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sx)) m.pd.le
  have ux : x ≤ 1 := by
    apply le_of_mul_le_mul_left _ pb
    linarith only [sz,eq,size]
  have nx : 0 ≤ x := nonneg_of_mul_nonneg_right (eq.ge.trans' (mul_nonneg m.pd.le
    (Nat.cast_nonneg _))) pb
  refine ⟨nx,ux,by linarith,?_,fun y => m.direct (mem_sdiff.mp hi).1 eq,
    s,ps,sp,?_⟩
  · obtain ⟨u,v⟩ := mem_sdiff.mp hi
    have l := m.book.large i (mem_sdiff.mpr ⟨u,fun j => v (m.book.sub' j)⟩)
    linarith
  intro y py sy
  let F := main (fun _ => δ) t
  have q (j : V) : F j ≤ δ := mul_le_of_le_one_right m.pd.le (m.chart.cut.ub j)
  have sumc (A : Finset V) : (∑ j ∈ A, F j) ≤ δ*A.card := by
    refine le_trans (sum_le_sum (s:=A) fun j _ => q j) ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
  have u : 1-δ ≤ (1-δ)*(1+s) := by nlinarith
  have v : 1-δ+variance Y (fun _ => δ) t ≤ (1-δ)*(1+s) := by
    have l : variance Y (fun _ => δ) t ≤ S := by
      refine sum_le_sum fun i _ => ?_
      change δ*t i*(1-t i) ≤ R i
      exact mul_le_mul_of_nonneg_right (q i) (sub_nonneg.mpr (m.chart.cut.ub i))
    linarith
  have ny : 0 < y := by linarith
  have k := m.chart.sharp i (mem_sdiff.mp hi).1 ((1-δ)/y) ((1-δ)*(1+s))
    (by positivity) ((div_le_self pb.le (by linarith : 1 ≤ y)).trans u)
    (((sumc (part Y t)).trans size).trans u) v
  let A := missed G (part Y t) i
  simp only [sub_zero,mul_one] at k
  refine share_bound (f:=holes G (part Y t) F i) (b:=1-δ) (h:=h)
    ps ux sy pb py ?_ ((sumc A).trans (sz.trans (size.trans u))) ?_ ?_
  · have b : (∑ j ∈ A,F j)+(∑ j ∈ A,R j) = δ*A.card := by
      rw [← sum_add_distrib]
      have e (i : V) : F i+R i=δ := main_add (fun _ => δ) t _
      simp only [e,sum_const,nsmul_eq_mul,mul_comm]
    have t : (∑ j ∈ A,R j) ≤ S := sum_le_sum_of_subset_of_nonneg sx (fun i _ _ => r i)
    change (1-δ)*x = δ*A.card at eq
    change (1-δ)*(x-s) ≤ ∑ j ∈ A, F j
    linarith only [b,t,es,eq]
  · have q : 0.24999*S ≤ (1-δ)*p-h := m.paid.2
    linarith only [q,es]
  rw [sub_sub_cancel]
  exact k
end Start
namespace Point
variable (m : Point x e p)
include m
lemma clip (py : 0 < y) (up : y*x ≤ 1) :
    e-y*p ≤ 0.75001-0.25001*y*x := by
  have a := mul_le_mul_of_nonneg_left m.cap (sub_nonneg.mpr up)
  rcases eq_or_lt_of_le m.nx with he|he
  · rw [← he]
    linarith only [m.cap,mul_nonneg py.le m.np]
  have b := m.direct (1/x) (by positivity)
  rw [div_mul_cancel₀ _ he.ne'] at b
  field_simp at b
  linarith only [a,mul_le_mul_of_nonneg_left b py.le,mul_nonneg py.le he.le]
lemma fine (py : 2 ≤ y) (lo : 1-0.24999*y*x ≤ u)
    (hi : 1-x ≤ (1+(y-1)*x)*u) :
    e-y*p ≤ u := by
  have ny : 0 < y := by linarith
  have nx := m.nx
  have ux := m.ux
  have A : 0 < 1+(y-1)*x := by nlinarith
  have nu : 0 ≤ u := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr ux).trans hi) A
  obtain ⟨s,ps,sp,k⟩ := m.share
  rcases le_total x s with a|a
  · linarith only [lo,m.cap,mul_le_mul_of_nonneg_left sp ny.le,mul_le_mul_of_nonneg_left a ny.le]
  have B : 0 < 1-x+2*s+y*(x-s)*(1+s) := by
    have d : 1+(y-1)*x-(y-2)*s ≤ 1-x+2*s+y*(x-s)*(1+s) := by
      linarith only [mul_nonneg (mul_nonneg ny.le (sub_nonneg.mpr a)) ps]
    linarith only [d,mul_nonneg (show 0 ≤ y-2 by linarith) (sub_nonneg.mpr a),nx]
  have w : 1-x+2*s ≤ (1-x+2*s+y*(x-s)*(1+s))*(u+0.24999*y*s) := by
    have z : 1-x+2*s ≤ (1+(y-1)*x-(y-2)*s)*(u+0.24999*y*s) := by
      rcases eq_or_lt_of_le nx with f|f
      · have hs : s=0 := by linarith
        rw [← f,hs]; rw [← f] at hi
        linarith only [hi]
      apply le_of_mul_le_mul_left _ f
      have r := mul_le_mul_of_nonneg_left lo (show 0 ≤ s*(1+x) by positivity)
      have k := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr a)
      have v := mul_nonneg (mul_nonneg (mul_nonneg ny.le
        (show 0 ≤ y-2 by linarith)) (mul_nonneg ps nx)) (sub_nonneg.mpr a)
      linarith only [r,k,v]
    have d : 1+(y-1)*x-(y-2)*s ≤ 1-x+2*s+y*(x-s)*(1+s) := by
      linarith only [mul_nonneg (mul_nonneg ny.le (sub_nonneg.mpr a)) ps]
    exact z.trans (mul_le_mul_of_nonneg_right d (by positivity))
  apply le_of_mul_le_mul_left _ B
  linarith only [w,k y py a]
end Point
structure End (c y b x : ℝ) : Prop where
  low : y*x ≤ 1 → 0.75001-0.25001*y*x ≤ b-c*x
  mid : 1 ≤ y*x → y*x ≤ 3 → 1 ≤ (1+y*x)*(b-c*x)
  high : 3 ≤ y*x → 1-0.24999*y*x ≤ b-c*x ∧ 1-x ≤ (1+(y-1)*x)*(b-c*x)
structure Line (c y b u v : ℝ) : Prop where
  pc : 0 ≤ c
  py : 0 < y
  lo : End c y b u
  hi : End c y b v
  one : u ≤ 1/y → 1/y ≤ v → End c y b (1/y)
  three : u ≤ 3/y → 3/y ≤ v → End c y b (3/y)
lemma curve {a z : ℝ} (pc : 0 ≤ c) (py : 0 ≤ y)
    (lo : u ≤ x) (hi : x ≤ v)
    (one : a+z*u ≤ (1+y*u)*(b-c*u)) (two : a+z*v ≤ (1+y*v)*(b-c*v)) :
    a+z*x ≤ (1+y*x)*(b-c*x) := by
  rcases eq_or_lt_of_le (lo.trans hi) with e|e
  · rwa [le_antisymm hi (e.ge.trans lo)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  linarith only [mul_le_mul_of_nonneg_left one (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left two (sub_nonneg.mpr lo), mul_nonneg (mul_nonneg pc py)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (sub_nonneg.mpr e.le))]
lemma straight {a z : ℝ} (lo : u ≤ x) (hi : x ≤ v)
    (one : a-z*u ≤ b-c*u) (two : a-z*v ≤ b-c*v) :
    a-z*x ≤ b-c*x := by
  rcases eq_or_lt_of_le (lo.trans hi) with e|e
  · rwa [le_antisymm hi (e.ge.trans lo)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  linarith only [mul_le_mul_of_nonneg_left one (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left two (sub_nonneg.mpr lo)]
lemma Line.apply (l : Line c y b u v) (m : Point x e p) (lo : u ≤ x) (hi : x ≤ v) :
    e+c*x ≤ b+y*p := by
  have py := l.py
  suffices e-y*p ≤ b-c*x by linarith
  have fx : x ≤ 1/y → ∃ s, x ≤ s ∧ End c y b s ∧ y*s ≤ 1 := by
    intro a
    rcases le_total v (1/y) with h|h
    · exact ⟨v,hi,l.hi,(le_div_iff₀' py).mp h⟩
    exact ⟨1/y,a,l.one (lo.trans a) h,(mul_div_cancel₀ _ py.ne').le⟩
  rcases le_total (y*x) 1 with a|a
  · have f := (le_div_iff₀' py).mpr a
    obtain ⟨s,ls,os,ys⟩ := fx f
    apply le_trans (m.clip py a)
    exact straight (z:=0.25001*y) lo ls (l.lo.low ((le_div_iff₀' py).mp (lo.trans f))) (os.low ys)
  rcases le_total (y*x) 3 with d|d
  · have ex : ∃ s, s ≤ x ∧ End c y b s ∧ 1 ≤ y*s := by
      rcases le_total (1/y) u with j|j
      · exact ⟨u,lo,l.lo,(div_le_iff₀' py).mp j⟩
      have q := (div_le_iff₀' py).mpr a
      exact ⟨1/y,q,l.one j (q.trans hi),(mul_div_cancel₀ _ py.ne').ge⟩
    have ey : ∃ s, x ≤ s ∧ End c y b s ∧ y*s ≤ 3 := by
      rcases le_total v (3/y) with j|j
      · exact ⟨v,hi,l.hi,(le_div_iff₀' py).mp j⟩
      have q := (le_div_iff₀' py).mpr d
      exact ⟨3/y,q,l.three (lo.trans q) j,(mul_div_cancel₀ _ py.ne').le⟩
    obtain ⟨s,ls,os,ys⟩ := ex
    obtain ⟨t,lt,ot,yt⟩ := ey
    have h := curve (a:=1) (z:=0) (b:=b) l.pc py.le ls lt
      (by simpa using os.mid ys ((mul_le_mul_of_nonneg_left ls py.le).trans d))
      (by simpa using ot.mid (a.trans (mul_le_mul_of_nonneg_left lt py.le)) yt)
    simp only [zero_mul,add_zero] at h
    exact le_of_mul_le_mul_left ((m.direct y py).trans h) (by have := m.nx; positivity)
  have ex : ∃ s, s ≤ x ∧ End c y b s ∧ 3 ≤ y*s := by
    rcases le_total (3/y) u with j|j
    · exact ⟨u,lo,l.lo,(div_le_iff₀' py).mp j⟩
    have q := (div_le_iff₀' py).mpr d
    exact ⟨3/y,q,l.three j (q.trans hi),(mul_div_cancel₀ _ py.ne').ge⟩
  obtain ⟨s,ls,os,ys⟩ := ex
  have j := l.hi.high (d.trans (mul_le_mul_of_nonneg_left hi py.le))
  have i := os.high ys
  have py' : 2 ≤ y := by nlinarith [m.ux]
  refine m.fine py' (straight (z:=0.24999*y) ls hi i.1 j.1) ?_
  have h := curve (a:=1) (z:=-1) (b:=b) l.pc (show 0 ≤ y-1 by linarith)
    ls hi (by linarith only [i.2]) (by linarith only [j.2])
  linarith only [h]
end Wall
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
def trial (c y M n d : ℕ) : Bool :=
  decide (100000*d < y*n ∨ 75001*100000*d+100000*c*n ≤ 100000*M*d+25001*y*n) &&
  decide (y*n < 100000*d ∨ 300000*d < y*n ∨
    100000^2*d^2+(100000*d+y*n)*c*n ≤ (100000*d+y*n)*M*d) &&
  decide (y*n < 300000*d ∨
    (100000^2*d+100000*c*n ≤ 100000*M*d+24999*y*n ∧
    100000^2*d^2+(100000*d+y*n)*c*n+100000*n*M*d ≤
      100000^2*n*d+(100000*d+y*n)*M*d+100000*n*c*n))
lemma trial_ok (ok : trial c y M n d) (pd : 0 < d) :
    End (unit c) (unit y) (unit M) ((n:ℝ)/d) := by
  unfold trial at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b⟩,g⟩ := ok
  have k : (0:ℝ) < d := by exact_mod_cast pd
  unfold unit
  constructor
  · intro f
    field_simp at f ⊢
    rcases a with a|a
    · rify at a
      linarith only [a,f]
    rify at a
    linarith only [a]
  · intro f h
    field_simp at f h ⊢
    rcases b with b|b|b <;> rify at b <;> linarith only [f,h,b]
  intro f
  field_simp at f
  rcases g with g|⟨g,w⟩
  · rify at g
    linarith only [g,f]
  rify at g w
  constructor <;> field_simp <;> linarith only [g,w]
def wire (c y M l u : ℕ) : Bool :=
  decide (0 < y) && trial c y M l 100000 && trial c y M u 100000 &&
  (decide (100000^2 < y*l ∨ y*u < 100000^2) || trial c y M 100000 y) &&
  (decide (3*100000^2 < y*l ∨ y*u < 3*100000^2) || trial c y M 300000 y)
lemma wire_ok (ok : wire c y M l u) :
    Line (unit c) (unit y) (unit M) (unit l) (unit u) := by
  simp only [wire,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨py,a⟩,b⟩,r⟩,s⟩ := ok
  have p : (0:ℝ) < y := by exact_mod_cast py
  refine ⟨by unfold unit; positivity,by unfold unit; positivity,
    by simpa [unit] using trial_ok a (by decide),
    by simpa [unit] using trial_ok b (by decide),?_,?_⟩
  · intro h g
    unfold unit at h g
    field_simp at h g
    rcases r with (r|r)|r
    · rify at r; linarith
    · rify at r; linarith
    rw [show 1/unit y = (↑(100000:ℕ):ℝ)/y by unfold unit; push_cast; field_simp]
    exact trial_ok r py
  intro h g
  unfold unit at h g
  field_simp at h g
  rcases s with (s|s)|s
  · rify at s; linarith
  · rify at s; linarith
  rw [show 3/unit y = (↑(300000:ℕ):ℝ)/y by unfold unit; push_cast; field_simp; ring]
  exact trial_ok s py
variable {S R : Finset V} {B : ℝ} {F E : V → ℝ}
structure Board (X : Finset V) (F E : V → ℝ) (p B : ℝ) (Z d H : ℕ) : Prop where
  pos : 0 < B
  zd : 1 ≤ d
  np : 0 ≤ p
  size : X.card = Z+d
  step : ∀ i ∈ X, Point (F i) (E i) p
  room : ∀ i ∈ X, B*F i+d ≤ B+1
  cap : ∀ S ⊆ X, 2*B*((S.card:ℝ)-d-∑ i ∈ S, F i) ≤ (S.card:ℝ)*(S.card-1)
  few : ∀ S ⊆ X, S.card=d →
    2*(H:ℝ) ≤ 2*B*(∑ i ∈ S, F i)+(d:ℝ)*(d-1)
def floorTest (L U d H j l : ℕ) : Bool :=
  decide (l=0 ∨
    2*L*j*l+100000*(2*L*d+j*j) ≤ 200000*L*j+100000*j ∨
    (d ≤ j ∧ 2*U*d*l+100000*d*d ≤ 200000*H+100000*d))
def topTest (U d u : ℕ) : Bool := decide (100000*(U+1) ≤ U*u+100000*d)
namespace Board
variable (brd : Board X F E p B Z d H)
include brd
lemma upper (hu : B ≤ U) (ok : topTest U d u) {i : V} (hi : i ∈ X) :
    F i ≤ unit u := by
  have a : 100000*(U+1) ≤ U*u+100000*d := of_decide_eq_true ok
  rify at a
  apply le_of_mul_le_mul_left _ (brd.pos.trans_le hu)
  unfold unit
  have w := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (brd.step i hi).ux)
  linarith only [a,brd.room i hi,w]
lemma slope (hl : (L:ℝ) ≤ B) (pl : 0 < L) (ss : S ⊆ X) :
    2*(L:ℝ)*((S.card:ℝ)-d-∑ i ∈ S, F i) ≤ (S.card:ℝ)*(S.card-1) := by
  have k : (0:ℝ) ≤ (S.card:ℝ)*(S.card-1) := by
    rcases Nat.eq_zero_or_pos S.card with e|e
    · simp [e]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast e))
  rcases le_total ((S.card:ℝ)-d-∑ i ∈ S,F i) 0 with t|t
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) t).trans k
  exact (mul_le_mul_of_nonneg_right (by linarith only [hl] : 2*(L:ℝ) ≤ 2*B) t).trans
    (brd.cap S ss)
lemma lower (hl : (L:ℝ) ≤ B) (hu : B ≤ U) (pl : 0 < L)
    (ss : S ⊆ X) (nj : S.card=j) (pj : 0 < j) (nx : 0 ≤ x)
    (ub : ∀ i ∈ S, F i ≤ x) (ok : floorTest L U d H j l) : unit l ≤ x := by
  have pL : (0:ℝ) < L := by exact_mod_cast pl
  have pU := brd.pos.trans_le hu
  have pJ : (0:ℝ) < j := by exact_mod_cast pj
  have pD : (0:ℝ) < d := by exact_mod_cast brd.zd
  unfold unit
  simp only [floorTest,decide_eq_true_eq] at ok
  rcases ok with h|h|⟨q,h⟩
  · simpa [h] using nx
  · have s := brd.slope hl pl ss
    have m := sum_le_sum ub
    rw [sum_const,nsmul_eq_mul,nj] at m
    rw [nj] at s
    rify at h
    apply le_of_mul_le_mul_left _ (mul_pos pL pJ)
    linarith only [h,s,mul_le_mul_of_nonneg_left m pL.le]
  obtain ⟨R,sr,nr⟩ := S.exists_subset_card_eq (by omega : d ≤ S.card)
  have s := brd.few R (sr.trans ss) nr
  have m := sum_le_sum (s:=R) fun i hi => ub i (sr hi)
  rw [sum_const,nsmul_eq_mul,nr] at m
  have n := mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg pD.le nx)
  rify at h
  apply le_of_mul_le_mul_left _ (mul_pos pU pD)
  linarith only [h,s,n,mul_le_mul_of_nonneg_left m brd.pos.le]
end Board
structure Ticket where
  l : ℕ
  y : ℕ
  M : ℕ
def countPay : List Ticket → ℕ
  | [] => 0
  | w::ws => w.y+countPay ws
def countCost : List Ticket → ℕ
  | [] => 0
  | w::ws => w.M+countCost ws
def tests (L U d H c u : ℕ) (j : ℕ) : List Ticket → Bool
  | [] => true
  | w::ws => floorTest L U d H j w.l && wire c w.y w.M w.l u && tests L U d H c u (j+1) ws
lemma unit_add (a b : ℕ) : unit (a+b) = unit a + unit b := by
  unfold unit
  rw [Nat.cast_add,add_div]
lemma Board.run (brd : Board X F E p B Z d H) (hl : (L:ℝ) ≤ B) (hu : B ≤ U)
    (pl : 0 < L) (up : topTest U d u) (ws : List Ticket)
    (ok : tests L U d H c u (S.card+1) ws)
    (len : R.card=ws.length) (ds : Disjoint S R) (eq : S∪R=X)
    (prior : ∀ i ∈ S, ∀ j ∈ R, F i ≤ F j) :
    (∑ i ∈ R, (E i+unit c*F i)) ≤ unit (countCost ws)+unit (countPay ws)*p := by
  induction ws generalizing S R with
  | nil =>
    have e : R=∅ := card_eq_zero.mp len
    simp [e,unit,countCost,countPay]
  | cons w ws ih =>
    simp only [tests,Bool.and_eq_true] at ok
    have r : R.Nonempty := card_pos.mp (by rw [len,List.length_cons]; omega)
    obtain ⟨i,hi,mn⟩ := R.exists_min_image F r
    have si : i ∉ S := fun h => disjoint_left.mp ds h hi
    have hx : i ∈ X := eq ▸ mem_union_right S hi
    have st : insert i S ⊆ X := insert_subset hx (eq ▸ subset_union_left)
    have s := brd.step i hx
    have fl := brd.lower hl hu pl st (card_insert_of_notMem si) (by omega) s.nx (by
      intro k hk
      rcases mem_insert.mp hk with e|h
      · rw [e]
      exact prior k h i hi) ok.1.1
    have gt := (wire_ok ok.1.2).apply s fl (brd.upper hu up hx)
    have z := ih (S:=insert i S) (R:=R.erase i)
      (by rw [card_insert_of_notMem si]; exact ok.2)
      (by rw [List.length_cons] at len; have := card_erase_add_one hi; omega)
      (by rw [disjoint_insert_left]; exact ⟨notMem_erase _ _,ds.mono_right (erase_subset ..)⟩)
      (by rw [insert_union,← union_insert,insert_erase hi,eq])
      (by
        intro k hk j hj
        have h := (mem_erase.mp hj).2
        rcases mem_insert.mp hk with e|v
        · exact e ▸ mn j h
        exact prior k v j h)
    rw [← add_sum_erase _ _ hi,countPay,countCost,unit_add,unit_add]
    linarith only [z,gt]
end Wall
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
open Local617 Soft
variable {S : Finset V} {N : SimpleGraph V} {H Z d q A L U : ℕ} {p h : ℝ}
def index (N : SimpleGraph V) (C : Finset V) (q : ℕ) (i : V) : ℝ :=
  (deg Nᶜ C i:ℝ)/q
lemma index_sum (N : SimpleGraph V) (C S : Finset V) (pq : 0 < q) :
    (q:ℝ)*(∑ i ∈ S,index N C q i) = cnt Nᶜ S C := by
  have h : (0:ℝ) < q := by exact_mod_cast pq
  rw [mul_sum,cnt,Nat.cast_sum]
  exact sum_congr rfl fun i _ => mul_div_cancel₀ _ h.ne'
lemma board (m : Start (fromGraph N) Y J t g δ p h D) (pal : Palette N (q+1))
    (pq : 0 < q) (rate : ((q:ℝ)+1)*δ=1) (nz : 1 ≤ Z) (ny : Y.card=q+1+Z)
    (n : (part Y t).card+d=q+1) (pd : 1 ≤ d) (f : Few N Y (q+1) H) :
    Board (Y\part Y t) (index N (part Y t) q) (fun i => 1-g i) p q Z d H := by
  let C := part Y t
  have sub : C ⊆ Y := part_sub _ _
  have b : (0:ℝ) < q := by exact_mod_cast pq
  have a : (q:ℝ)*δ=1-δ := by linarith
  have nc : C.card+d=q+1 := n
  have size : δ*C.card ≤ 1-δ := by
    rw [← a,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show C.card ≤ q by omega)) m.pd.le
  have step (i) (hi : i ∈ Y\C) : Point (index N C q i) (1-g i) p := by
    apply m.point hi _ size
    have w : (missed (fromGraph N) C i).card = deg Nᶜ C i := Pool.card_holes N C i
    change (1-δ)*index N C q i = δ*(missed (fromGraph N) C i).card
    rw [w,← a,index]
    field_simp
  have s : (Y\C).card=Z+d := by have := card_sdiff_add_card_eq_card sub; omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (Y\C).card by omega)
  refine ⟨b,pd,(step i hi).np,s,step,?_,?_,?_⟩
  · intro i _
    rw [index,mul_div_cancel₀ _ b.ne']
    have := deg_bound Nᶜ C i
    exact_mod_cast (show deg Nᶜ C i + d ≤ q+1 by omega)
  · intro S ss
    have dj : Disjoint C S := disjoint_right.mpr fun i h => (mem_sdiff.mp (ss h)).2
    have cost := pal.small_mass (C∪S)
    rw [mass_union _ dj,card_union_of_disjoint dj,Launch.complement m.chart.cl,
      Nat.add_sub_cancel] at cost
    have sj : 2*q*S.card+S.card ≤ 2*cnt Nᶜ S C + S.card^2+2*q*d := by
      linarith only [cost, mass_upper Nᶜ S, congrArg (q * ·) nc]
    have w := index_sum N C S pq
    rify at sj
    change 2*(q:ℝ)*(_-∑ i ∈ S,index N C q i) ≤ _
    linarith only [w,sj]
  intro S ss ns
  have w := index_sum N C S pq
  have l := Launch.deep m.chart.cl n sub ss f ns
  rify at l
  change _ ≤ 2*(q:ℝ)*(∑ i ∈ S,index N C q i)+_
  linarith only [l,w]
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
lemma arc (k d : ℕ) : (d+1)*(2*k-d) ≤ k*(k+1) := by
  rcases le_total d (2*k) with s|s
  · have e := Nat.sub_add_cancel s
    have g : (d+1)*(2*k) ≤ k*(k+1)+(d+1)*d := by
      rcases le_or_gt k d with h|h
      · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
        nlinarith
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (Nat.add_one_le_of_lt h)
      nlinarith
    linarith only [congrArg ((d+1)*·) e,g]
  simp [Nat.sub_eq_zero_of_le s]
def tip (G : SimpleGraph V) (F : Finset V) (w : V → ℕ) (k : ℕ) (i : V) :=
  (2*k-deg G F i)*w i
lemma choose (G : SimpleGraph V) (F : Finset V) (w : V → ℕ) (k : ℕ) :
    ∃ I ⊆ F, G.IsIndepSet (I:Set V) ∧
      (∑ i ∈ F, tip G F w k i) ≤ k*(k+1)*(∑ i ∈ I, w i) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,by simp,by simp,by simp⟩
    obtain ⟨x,hx,l⟩ := F.exists_max_image (tip G F w k) ne
    have s := block_subset G hx
    have q : F\block G F x ⊂ F := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      exact (block_free G (h hx)).1 rfl
    obtain ⟨I,si,ind,t⟩ := ih _ q
    have ins : G.IsIndepSet (↑(insert x I) : Set V) :=
      indep_insert ind (fun _ hi => (block_free G (si hi)).2)
    refine ⟨insert x I,insert_subset_iff.mpr ⟨hx,si.trans sdiff_subset⟩,ins,?_⟩
    rw [sum_insert (show x ∉ I from fun h => (block_free G (si h)).1 rfl),
      mul_add, add_comm, ← sum_sdiff s]
    refine add_le_add (le_trans (sum_le_sum (fun i _ => ?_)) t) ?_
    · unfold tip
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (deg_mono G sdiff_subset _) _)
    exact le_trans (sum_le_card_nsmul _ _ _ (fun i hi => l i (s hi))) (by
      rw [smul_eq_mul,block_card,tip,← mul_assoc]
      exact Nat.mul_le_mul_right _ (arc _ _))
lemma weighted (G : SimpleGraph V) (F : Finset V) (w : V → ℕ) (k : ℕ)
    (uw : ∀ i ∈ F, w i ≤ L)
    (lim : ∀ I ⊆ F, G.IsIndepSet (I:Set V) → (∑ i ∈ I,w i) ≤ M) :
    2*k*(∑ i ∈ F,w i) ≤ k*(k+1)*M+mass G F*L := by
  obtain ⟨I,si,ind,t⟩ := choose G F w k
  refine le_trans ?_ (add_le_add (t.trans (Nat.mul_le_mul_left _ (lim I si ind))) le_rfl)
  rw [mass,cnt,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  unfold tip
  have v : 2*k ≤ 2*k-deg G F i+deg G F i := by omega
  exact (Nat.mul_le_mul_right _ v).trans (by
    rw [add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (uw i hi)) _)
def lack (G : SimpleGraph V) (X C : Finset V) (r : ℕ) (i : V) :=
  r-(deg G (X\C) i + 1)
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
lemma total (M : Core G r X a) (sc : C ⊆ X)
    (si : I ⊆ X\C) (ind : G.IsIndepSet (I:Set V)) :
    (∑ i ∈ I,lack G X C r i) ≤ C.card-1 := by
  let J := I.filter (fun i => deg G (X\C) i + 1 ≤ r)
  have sj : J ⊆ I := filter_subset ..
  have eq : (∑ i ∈ I,lack G X C r i) = ∑ i ∈ J,lack G X C r i := by
    refine (sum_subset sj ?_).symm
    intro i hi hj
    simp [J,hi] at hj
    exact Nat.sub_eq_zero_of_le (show r ≤ deg G (X\C) i+1 by omega)
  rw [eq]
  rcases J.eq_empty_or_nonempty with e|ne
  · simp [e]
  have t := cover M sc (sj.trans si) (fun _ x _ y => ind (sj x) (sj y)) ne
  have b : (∑ i ∈ J,lack G X C r i)+(∑ i ∈ J,(deg G (X\C) i+1))=J.card*r := by
    rw [← sum_add_distrib, ← smul_eq_mul]
    exact sum_eq_card_nsmul (fun i hi => Nat.sub_add_cancel (mem_filter.mp hi).2)
  omega
lemma upper (M : Core G r X a) (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) :
    mass G X+X.card ≤ X.card*(r+Z)+Bloom.limit r Z a := by
  have hr := M.hr
  have u := cnt_sum G X X (r+Z-1) (fun i hi => by have := lo i hi; omega)
  change _ ≤ mass G X at u
  have er : X.card*(r+Z-1)+X.card=X.card*(r+Z) := by
    rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le
    (show X.card*(r+Z) ≤ mass G X + X.card by omega)
  rw [he]
  apply Nat.add_le_add_left
  unfold Bloom.limit
  apply le_min
  · have g := M.pay
    rw [M.n] at he g
    have l : e + Z*(a*r+1) ≤ r^2+1 := by linarith only [g,he]
    omega
  have g := M.pal.other_budget (by have := M.lo; omega) M.cap M.n
  rw [M.n] at he g
  have h : r-1+1=r := by omega
  have c : a-1+1=a := by have := M.lo; omega
  have v : 3*a-1+1=3*a := by have := M.lo; omega
  have l : e + (Z*(a*r+1)+(r-1)*(3*a-1)) ≤ (a*r+1)*a := by
    linarith only [g,he,congrArg (fun m => m*(r*a*(a-1))) h,
      congrArg (fun m => r^2*a*m) c,congrArg (fun m => r*a*m) c,
      congrArg (fun m => (r-1)*m) v,congrArg (· * (4*a)) h,congrArg (· * (3*a)) h,h]
  omega
lemma energy (M : Core G r X a) (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) (sf : F ⊆ X) :
    cnt G F X+F.card ≤ F.card*(r+Z)+Bloom.limit r Z a := by
  have u := cnt_sum G (X\F) X (r+Z-1) (fun i hi =>
    by have := lo i (mem_sdiff.mp hi).1; omega)
  have hr := M.hr
  have v : (X\F).card*(r+Z-1)+(X\F).card+F.card*(r+Z)=X.card*(r+Z) := by
    rw [← mul_add_one,Nat.sub_add_cancel (by omega),← add_mul,card_sdiff_add_card_eq_card sf]
  have c := cnt_sdiff (G:=G) sf X
  change _=mass G X at c
  linarith only [upper M lo,c,card_sdiff_add_card_eq_card sf,u,v]
lemma area (M : Core G r X a) (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1)
    (sc : C ⊆ X) (sf : F ⊆ X\C) (cl : G.IsClique (C:Set V))
    (n : C.card+F.card=r+Z) (j : ℕ) :
    let L := r-F.card
    2*j*F.card*L+L*(2*(r-1)*Z+F.card) ≤
      (2*j+2*L)*cnt Gᶜ F C+L*F.card^2+j*(j+1)*(C.card-1)+2*j*Bloom.limit r Z a := by
  let L := r-F.card
  have dj : Disjoint C F := disjoint_right.mpr (fun _ hi => (mem_sdiff.mp (sf hi)).2)
  have mass' : mass Gᶜ C = 0 := indep_mass ((isIndepSet_compl G).mpr cl)
  have u : mass G F+2*(r-1)*Z+F.card ≤ 2*cnt Gᶜ F C+F.card^2 := by
    have b := M.pal.small_mass (C∪F)
    rw [mass_union _ dj,card_union_of_disjoint dj,n,mass'] at b
    linarith only [b,mass_compl G F]
  have cap (i : V) (hi : i ∈ F) : lack G X C r i ≤ L := by
    have a := lo i (mem_sdiff.mp (sf hi)).1
    have b := deg_bound G C i
    have c := deg_split G sc i
    unfold lack L
    omega
  have w := weighted G F _ j cap
    (fun I si ind => total M sc (si.trans sf) ind)
  rcases le_total F.card r with f|f
  · have cl : (∑ i ∈ F,lack G X C r i)+cnt Gᶜ F C+Bloom.limit r Z a ≥ F.card*L := by
      have z : (∑ i ∈ F,lack G X C r i)+cnt Gᶜ F C+(cnt G F X+F.card) ≥
          F.card*(r+C.card) := by
        rw [cnt,cnt,← mul_one F.card,← smul_eq_mul,← sum_const,← sum_add_distrib,
          ← sum_add_distrib,← sum_add_distrib]
        refine le_trans (b:=∑ _i ∈ F,(r+C.card)) ?_ (sum_le_sum (fun i hi => ?_))
        · simp [smul_eq_mul]
        · have a := deg_split G sc i
          have b := deg_compl G (mem_sdiff.mp (sf hi)).2
          unfold lack
          omega
      unfold L
      linarith only [z,energy M lo (sf.trans sdiff_subset),congrArg (F.card * ·) n,
        congrArg (F.card * ·) (Nat.sub_add_cancel f)]
    change 2*j*F.card*L+L*(2*(r-1)*Z+F.card) ≤ _
    unfold L at *
    linarith only [w,Nat.mul_le_mul_left (r-F.card) u,Nat.mul_le_mul_left (2*j) cl]
  simp [Nat.sub_eq_zero_of_le f]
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
def Credit (D : Arcs V W) (G : Web V) (Y : Finset V) (w : V → ℝ) (δ z u : ℝ) :=
  D.Valid G Y w δ ∧ D.total=z+u*δ ∧
    D.total^2/2 ≤ D.returned G Y+gone G Y (w-D.pay)
lemma pattern [Fintype V] (v : D.Pattern G Y C w δ) (e : D.total=z+u*δ) :
    Credit D G Y w δ z u := by
  have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ v.residual)
  exact ⟨v.toValid,e,by linarith only [a,Savings.half v]⟩
open Pool Local617
variable {s B : ℝ} {S I : Finset V} {N : SimpleGraph V}
lemma pack (a : D.Valid G Y w δ) (b : E.Valid G Y w δ)
    (p : Within D I) (q : Within E C) (j : Disjoint I C)
    (pa : δ ≤ 1) (lb : 0 < z+u*δ)
    (bound : z+u*δ ≤ D.total+E.total) (v : D.total ≤ E.total)
    (full : ∀ e ∈ E.E, ∀ i ∈ (join D E).E, G.link (E.snd e) ((join D E).snd i)) :
    ∃ L : Arcs V (W ⊕ U), Credit L G Y w δ z u := by
  have pt := lb.trans_le bound
  let s := (z+u*δ)/(D.total+E.total)
  have ps : 0 < s := div_pos lb pt
  have d : s ≤ 1 := (div_le_one pt).mpr bound
  have A := a.scale_of pa ps d
  have B := b.scale_of pa ps d
  have R := join_valid A B (I:=I) (C:=C) p q j
  have l : (join (D.scale s) (E.scale s)).total=z+u*δ := by
    rw [join_total,scale_total,scale_total,← mul_add]
    exact div_mul_cancel₀ _ pt.ne'
  refine ⟨_,R,l,?_⟩
  have k := bonus A.toReady B.toReady full
  have g : 0 ≤ gone G Y (w-(join (D.scale s) (E.scale s)).pay) :=
    sub_nonneg.mpr (sq_upper _ R.residual)
  rw [l,scale_total] at k
  have r : z+u*δ ≤ 2*(s*E.total) := by
    rw [join_total,scale_total,scale_total] at l
    linarith only [l,mul_le_mul_of_nonneg_left v ps.le]
  rw [l]
  linarith only [k,g,mul_le_mul_of_nonneg_right r lb.le]
lemma from_pins [Fintype V] (pu : 0 < u) (M : Core N r X a) (sub : Y ⊆ X) (sy : S ⊆ Y)
    (ns : S.card = r) (ny : Y.card = r+Z) (nz : 0 < Z) (zz : Z ≤ r-1)
    (pd : 0 < δ) (rate : (r:ℝ)*δ = 1)
    (fine : Enough ((r:ℝ)-1) (pins (fromGraph N) S).card Z u) :
    ∃ D : Arcs V ((V × V) ⊕ (V × V)),
      Credit D (fromGraph N) Y (fun _ => δ) δ (Z*δ) u := by
  let G := fromGraph N
  let B : ℝ := r-1
  let I := touched G S
  let C := S \ I
  let F := Y \ S
  let D := Pool.inner G S δ B
  let E := outer G F C δ B
  let H : ℝ := (pins G S).card
  have rb : 1-δ=δ*B := by dsimp [B]; linarith
  have b : 1 ≤ B := by have := M.hr; unfold B; rw [le_sub_iff_add_le]; exact_mod_cast (show 1+1 ≤ r by omega)
  have d : δ ≤ 1 := by nlinarith
  have sc : C ⊆ S := sdiff_subset
  have uc : C.card ≤ r-1 := by
    apply M.cl C ((sc.trans sy).trans sub)
    intro x hx y hy he
    exact (show x = y ∨ N.Adj x y from see (G:=G) (S:=S) hx (sc hy)).resolve_left he
  have nf : F.card = Z := by unfold F; rw [card_sdiff_of_subset sy,ny,ns]; omega
  have bch : Batch G Y F C δ B := by
    refine ⟨fun _ hi _ hj => see hi (sc hj),sdiff_subset,sc.trans sy,?_,pd,rb,?_,?_,?_⟩
    · exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (sc hj)
    · rw [nf]; exact_mod_cast nz
    · rw [nf]; unfold B; rw [le_sub_iff_add_le]; exact_mod_cast (show Z+1 ≤ r by omega)
    · unfold B; rw [le_sub_iff_add_le]; exact_mod_cast (show C.card+1 ≤ r by omega)
  obtain ⟨hk,hc,gu,gv⟩ := fine
  obtain ⟨gd,td⟩ := uniform pd rb b (inner_good pd sy hc) inner_simple rfl hc (fun _ _ => rfl)
  have gt : D.total = δ*(H/(H+1-1/B)) := td
  have ge : δ*(Z*(B-3*H)/(Z+(1-Z/B)*(B-3*H))) ≤ E.total := by
    have sm := bch.mass (B-3*H) (by
      intro i hi
      have sh := shortage M ns (mem_sdiff.mp hi).2
      have st : r ≤ (Pool.holes G C i).card + 3*(pins G S).card + 1 := by
        change r-1 ≤ (Pool.holes G C i).card + 3*(pins G S).card at sh
        omega
      unfold B H
      rw [sub_le_iff_le_add,sub_le_iff_le_add]
      exact_mod_cast st) hk
    unfold unitCost at sm
    rw [nf] at sm
    exact sm
  have wg : Within D I := fun e he => touch he
  refine Torch.pack gd bch.valid wg outer_within ?_ d (by positivity) ?_ ?_ ?_
  · refine disjoint_left.mpr ?_
    intro i hi hj
    rcases mem_union.mp hj with h|h
    · exact (mem_sdiff.mp h).2 (touched_sub hi)
    · exact (mem_sdiff.mp h).2 hi
  · change (Z:ℝ)+u ≤ H/(H+1-1/B)+Z*(B-3*H)/(Z+(1-Z/B)*(B-3*H)) at gu
    have t := mul_le_mul_of_nonneg_left gu pd.le
    change _ ≤ D.total + E.total
    rw [gt]
    linarith only [t,ge]
  · change H/(H+1-1/B) ≤ Z*(B-3*H)/(Z+(1-Z/B)*(B-3*H)) at gv
    exact gt.le.trans ((mul_le_mul_of_nonneg_left gv pd.le).trans ge)
  rintro e he (i|i) hi
  · have h := (edges_mem (G:=G) (F:=F) (C:=C) he).2.1
    exact see h (touched_sub (wg i (inl_mem_disjSum.mp hi)).2)
  have h := (edges_mem (G:=G) (F:=F) (C:=C) he).2.1
  exact see h (sc (edges_mem (inr_mem_disjSum.mp hi)).2.1)
lemma enough_arith {B h z u m : ℝ}
    (br : 45 ≤ B) (hh : 3 ≤ h) (hi : h ≤ 9)
    (lo : 1 ≤ z) (up : z ≤ m)
    (cost : 0 ≤ (B*h-u*(B*h+B-1))*(B*(B-3*h)+3*h*m)-3*h*m^2*(B*h+B-1)) :
    Enough B h z u := by
  have pb : 0 < B := by linarith
  have ph : 0 < h := by linarith
  have pz : 0 < z := by linarith
  have pm : 0 < m := by linarith
  have p : 0 < B*h+B-1 := by nlinarith
  have k : 18 ≤ B-3*h := by linarith
  have ok : 810 ≤ B*(B-3*h) := by nlinarith
  have okz : 0 < B*(B-3*h)+3*h*z := by nlinarith
  have okm : 0 < B*(B-3*h)+3*h*m := by nlinarith
  have gp : 0 < h+1-1/B := by rw [sub_pos,div_lt_iff₀ pb]; linarith
  have go : h/(h+1-1/B) = B*h/(B*h+B-1) := by
    field_simp
  have eq : z*(B-3*h)/(z+(1-z/B)*(B-3*h)) =
      z*(B*(B-3*h))/(B*(B-3*h)+3*h*z) := by
    rw [show z+(1-z/B)*(B-3*h) = (B*(B-3*h)+3*h*z)/B by field_simp; ring]
    field_simp
  have zq : z-z*(B*(B-3*h))/(B*(B-3*h)+3*h*z) ≤ 3*h*m^2/(B*(B-3*h)+3*h*m) := by
    rw [sub_div' okz.ne',div_le_div_iff₀ okz okm]
    have e : 0 ≤ 3*h*(m-z)*(B*(B-3*h)*(z+m)+3*h*z*m) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr up))
        (add_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
    linarith only [e]
  refine ⟨by linarith,gp,?_,?_⟩ <;> rw [eq,go]
  · have cum : 3*h*m^2/(B*(B-3*h)+3*h*m) ≤ B*h/(B*h+B-1)-u := by
      rw [div_sub' p.ne',div_le_div_iff₀ okm p]
      linarith only [cost]
    linarith only [zq,cum]
  · apply le_trans (b:=0.95)
    · rw [div_le_iff₀ p]; nlinarith
    rw [le_div_iff₀ okz]
    have s : 0.95*(3*h) ≤ 0.05*(B*(B-3*h)) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right s pz.le,mul_le_mul_of_nonneg_right lo
      (by linarith : 0 ≤ B*(B-3*h))]
lemma enough (br : 55 ≤ B) (hh : 3 ≤ H) (hi : H ≤ 9)
    (lo : 1 ≤ Z) (up : Z ≤ 3) (hhz : H = 3 → Z ≤ 1) :
    Enough B H Z 0.749 := by
  have d : 0 ≤ B-55 := by linarith
  have h : B = (B-55)+55 := by ring
  have f : (3:ℝ) ≤ H := by exact_mod_cast hh
  have g : (H:ℝ) ≤ 9 := by exact_mod_cast hi
  have l : (1:ℝ) ≤ Z := by exact_mod_cast lo
  by_cases hi3 : H = 3
  · apply Torch.enough_arith (by linarith) f g l (show (Z:ℝ) ≤ 1 by exact_mod_cast hhz hi3)
    rw [hi3,h]
    generalize B-55=t at d ⊢
    linarith only [d,sq_nonneg t,pow_nonneg d 3]
  apply Torch.enough_arith (by linarith) f g l (show (Z:ℝ) ≤ 3 by exact_mod_cast up)
  have h4 : 4 ≤ H := by omega
  rw [h]
  generalize B-55=t at d ⊢
  interval_cases H <;> norm_num <;> linarith only [d,sq_nonneg t,pow_nonneg d 3]
end Torch
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Dew
open Local617 Wall Soft
variable {q Z d H j J U L A c u : ℕ} {N : SimpleGraph V} {p : ℝ}
variable {F E : V → ℝ}
def Rich (X : Finset V) (F : V → ℝ) (q Z d : ℕ) : Prop :=
  ∃ a s : ℕ, Z+3 ≤ a ∧ Z*a ≤ q ∧ (q:ℝ)*(∑ i ∈ X, F i) = s ∧
    ∀ j : ℕ,
    let k := Z+d
    let l := q+1-k
    2*j*k*l+l*(2*q*Z+k) ≤
      (2*j+2*l)*s+l*k^2+j*(j+1)*(q-d)+2*j*Bloom.limit (q+1) Z a
lemma rich (M : Core N (q+1) X a) (sy : Y ⊆ X) (pq : 0 < q)
    (sc : C ⊆ Y) (cl : Full (fromGraph N) C)
    (pa : Z+3 ≤ a) (za : Z*a < q+1) (mi : ∀ i ∈ X, q+1+Z ≤ deg N X i+1)
    (ny : Y.card=q+1+Z) (n : C.card+d=q+1) :
    Rich (Y\C) (index N C q) q Z d := by
  refine ⟨a,_,pa,by omega,index_sum N C _ pq,?_⟩
  intro j
  have sf : Y\C ⊆ X\C := sdiff_subset_sdiff sy (by rfl)
  have hcard := card_sdiff_add_card_eq_card sc
  have area := Garden.area M mi (sc.trans sy) sf
    (fun i hi k hk ne => (cl i hi k hk).resolve_left ne) (by omega) j
  simpa only [Nat.add_sub_cancel,show (Y\C).card=Z+d by omega,
    show C.card-1 = q-d by omega] using area
def richTest (q a Z d J j : ℕ) : Bool :=
  let k := Z+d
  let l := q+1-k
  decide (0 < j+l ∧
    (j+l)*(2*J+2*q*Z+k)+l*k^2+j*(j+1)*(q-d)+2*j*Bloom.limit (q+1) Z a ≤
      2*j*k*l+l*(2*q*Z+k)+(j+l)*k^2)
def allowed (L U Z d J j : ℕ) : Bool :=
  decide (J=0) || (decide (0 < Z ∧ 2*J+(Z+d) ≤ (Z+d)^2) &&
    (List.range (U+1-L)).all fun w =>
      (List.range ((L+w)/Z+1)).all fun a =>
        decide (a < Z+3) || richTest (L+w) a Z d J j)
lemma rich_test (t : Rich X F q Z d) (hl : L ≤ q) (hu : q ≤ U)
    (ok : allowed L U Z d J j) (nz : J ≠ 0) :
    2*J+(Z+d) ≤ (Z+d)^2 ∧ 2*(q:ℝ)*(Z-∑ i ∈ X,F i)+2*J ≤ ((Z:ℝ)+d)*(Z+d-1:ℝ) := by
  obtain ⟨a,s,pa,za,e,v⟩ := t
  simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at ok
  obtain ⟨⟨pz,b⟩,w⟩ := ok.resolve_left nz
  have u := w (q-L) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hl] at u
  have bnd : a ≤ q/Z := (Nat.le_div_iff_mul_le pz).mpr (by rw [mul_comm]; exact za)
  have l := (u a (List.mem_range.mpr (by omega))).resolve_left (by omega)
  obtain ⟨h,k⟩ := of_decide_eq_true l
  have y : 2*J+2*q*Z+(Z+d) ≤ 2*s+(Z+d)^2 := by
    apply Nat.le_of_mul_le_mul_left _ h
    linarith only [k,v j]
  rify at y
  exact ⟨b,by linarith only [e,y]⟩
lemma cut (m : Board X F E p q Z d H) (t : Rich X F q Z d)
    (hl : L ≤ q) (hu : q ≤ U) (pl : 0 < L)
    (ok : allowed L U Z d J j) :
    2*(L:ℝ)*(Z-∑ i ∈ X,F i)+2*J ≤ ((Z:ℝ)+d)*(Z+d-1:ℝ) := by
  have l : (L:ℝ) ≤ q := by exact_mod_cast hl
  rcases eq_or_ne J 0 with rfl|nz
  · have s := m.slope l pl (show X ⊆ X from by rfl)
    rw [m.size,Nat.cast_add] at s
    simp only [Nat.cast_zero,add_sub_cancel_right,mul_zero,add_zero] at s ⊢
    exact s
  obtain ⟨e,u⟩ := rich_test t hl hu ok nz
  rify at e
  rcases le_total (Z:ℝ) (∑ i ∈ X,F i) with i|i
  · linarith only [e,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(L:ℝ) by positivity)
      (sub_nonpos.mpr i)]
  linarith only [u,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr i)]
def port (L U Z d H A c u J j : ℕ) (ws : List Ticket) : Bool :=
  decide (0 < L ∧ ws.length=Z+d ∧ countPay ws ≤ 0x186a0*L ∧
    2*L*(countCost ws+A)+c*((Z+d)*(Z+d)) <
      2*L*(0x186a0*d+c*Z)+c*(Z+d)+2*c*J) &&
    allowed L U Z d J j &&
    topTest U d u && tests L U d H c u 1 ws
lemma close (brd : Board X F E p q Z d H) (t0 : Rich X F q Z d)
    (hl' : L ≤ q) (hu' : q ≤ U)
    {ws : List Ticket} (ok : port L U Z d H A c u J j ws) :
    (∑ i ∈ X,E i)+unit A < d+(q:ℝ)*p := by
  have hl : (L:ℝ) ≤ q := by exact_mod_cast hl'
  have hu : (q:ℝ) ≤ U := by exact_mod_cast hu'
  simp only [port,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨pl,le,py,main⟩,tst⟩,up⟩,ok⟩ := ok
  have t := brd.run hl hu pl up ws (S:=∅) (R:=X) ok (brd.size.trans le.symm)
    (by simp) (empty_union X) (by simp)
  rw [sum_add_distrib,← mul_sum] at t
  have s := cut brd t0 hl' hu' pl tst
  have pc : 0 ≤ unit c := by unfold unit; positivity
  have ep : unit (countPay ws) ≤ (q:ℝ) := by
    apply le_trans _ hl
    unfold unit
    rify at py
    linarith only [py]
  have k : (∑ i ∈ X,E i)+unit c*(∑ i ∈ X,F i) ≤ unit (countCost ws)+q*p :=
    t.trans (add_le_add_right (mul_le_mul_of_nonneg_right ep brd.np) _)
  have pL : (0:ℝ) < L := by exact_mod_cast pl
  apply lt_of_mul_lt_mul_left _ pL.le
  rify at main
  have cost := mul_le_mul_of_nonneg_left s pc
  have bound := mul_le_mul_of_nonneg_left k pL.le
  unfold unit at *
  linarith only [main,cost,bound]
structure Dock where
  high : ℕ
  c : ℕ
  u : ℕ
  gain : ℕ
  slope : ℕ
  ws : List Ticket
def links (U Z d H A : ℕ) (L : ℕ) : List Dock → Bool
  | [] => decide (U < L)
  | v::vs => port L v.high Z d H A v.c v.u v.gain v.slope v.ws && links U Z d H A (v.high+1) vs
def cubes (L U Z H A d : ℕ) : List (List Dock) → Bool
  | [] => decide (0x124f9*Z+A < 0x61a7*d)
  | vs::vss => links U Z d H A L vs && cubes L U Z H A (d+1) vss
lemma run {q : ℕ} (brd : Board X F E p q Z d H) (t0 : Rich X F q Z d)
    (hl : L ≤ q) (hu : q ≤ U)
    {vs : List Dock} (ok : links U Z d H A L vs) :
    (∑ i ∈ X,E i)+unit A < d+q*p := by
  induction vs generalizing L with
  | nil =>
    have : U < L := of_decide_eq_true ok
    omega
  | cons v vs ih =>
    rw [links,Bool.and_eq_true] at ok
    rcases le_or_gt q v.high with w|w
    · exact close brd t0 hl w ok.1
    exact ih (L:=v.high+1) w ok.2
lemma rangeB {q : ℕ} (brd : Board X F E p q Z d H) (t0 : Rich X F q Z d)
    (hl : L ≤ q) (hu : q ≤ U) (hd : j ≤ d)
    {vss : List (List Dock)} (ok : cubes L U Z H A j vss) :
    (∑ i ∈ X,E i)+unit A < d+q*p := by
  induction vss generalizing j with
  | nil =>
    have a : 0x124f9*Z+A < 0x61a7*j := of_decide_eq_true ok
    have t := sum_le_sum fun i hi => (brd.step i hi).cap
    rw [sum_const,nsmul_eq_mul,brd.size,Nat.cast_add] at t
    rify at a hd
    unfold unit
    linarith only [t,hd,a,mul_nonneg (Nat.cast_nonneg q) brd.np]
  | cons vs vss ih =>
    rw [cubes,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le hd with w|w
    · subst j
      exact run brd t0 hl hu ok.1
    exact ih w ok.2
def Proof (L U Z H A : ℕ) : Prop :=
  ∀ (V : Type) (X : Finset V) (F E : V → ℝ) (p : ℝ) (q d : ℕ),
    L ≤ q → q ≤ U → Board X F E p q Z d H → Rich X F q Z d →
      (∑ i ∈ X,E i)+unit A < d+q*p
lemma proof (vss : List (List Dock)) (ok : cubes L U Z H A 1 vss) :
    Proof L U Z H A := by
  intro V X F E p q d hl hu b t
  exact rangeB b t hl hu b.zd ok
theorem seek [Fintype V] (M : Core N (q+1) X a) (sy : Y ⊆ X) (pq : 0 < q)
    (rate : ((q:ℝ)+1)*δ=1) (pd : 0 < δ) (ud : δ < 1) (nz : 1 ≤ Z)
    (ny : Y.card=q+1+Z) (f : Few N Y (q+1) H)
    (pa : Z+3 ≤ a) (za : Z*a < q+1) (mi : ∀ i ∈ X, q+1+Z ≤ deg N X i+1)
    (hl : L ≤ q) (hu : q ≤ U) (z : Proof L U Z H A) :
    ∃ (D : Arcs V (V×V)) (C : Finset V),
      D.Pattern (fromGraph N) Y C (fun _ => δ) δ ∧ D.total=δ*(Z+unit A) := by
  obtain ⟨J,t,g,p,h,D,m⟩ := start (fromGraph N) Y pd ud
  have u := M.cl (part Y t) (m.book.sub.trans sy)
    (fun i hi j hj ne => (m.chart.cl i hi j hj).resolve_left ne)
  let d := q+1-(part Y t).card
  have w := board (d:=d) m M.pal pq rate nz ny
    (by unfold d; omega) (by unfold d; omega) f
  have e : (part Y t).card+d=q+1 := by unfold d; omega
  have cost := z V _ _ _ _ _ _ hl hu w
    (rich M sy pq m.book.sub m.chart.cl pa za mi ny e)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,w.size,Nat.cast_add] at cost
  have k := m.book.value
  simp only [mul_zero,sum_const_zero,sub_zero,← mul_sum] at k
  have total : δ*(Z+unit A) ≤ D.total := by
    linarith only [k,mul_lt_mul_of_pos_left cost pd,congrArg (· * p) rate]
  have pos : 0 < δ*(Z+unit A) := by
    have : (0:ℝ) < Z := by exact_mod_cast nz
    unfold unit
    positivity
  obtain ⟨D',pat,eq,-⟩ := m.chart.pat.thin ud.le pos total
  exact ⟨_,_,pat,eq⟩
def data1 : List (List Dock) :=
  [[⟨68,0x3bde,0x186a0,0,0,[⟨0x33b3,0x413b38,0x3bdf⟩,⟨0xbfc2,0x12b128,0x3be1⟩]⟩],
   [⟨68,0x4c8d,0x180e2,0,0,[⟨0,0x132a4,0x124fa⟩,⟨0x16fa,0x3cf578,0x791d⟩,⟨0x7b1b,0x15be68,0x4bd6⟩]⟩],
   [⟨68,0x9205,0x17b23,0,0,[⟨0,0x27eac,0x124fa⟩,⟨0,0x27eac,0x124fa⟩,⟨0xb7d,0x3d7e30,0xb70e⟩,⟨0x5700,0x116ee4,0x8ec3⟩]⟩],
   [⟨68,0x39ea,0x17565,0,0,[⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0x44e,0x174508,0x11533⟩,⟨0x3feb,0x39e838,0x37d8⟩]⟩],
   [⟨68,0x39bc,0x16fa6,0,0,[⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0x2f59,0x4f5880,0x36cf⟩]⟩],
   [⟨68,0x4f07,0x169e8,0,0,[⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0x227f,0x4c4b40,0x49d7⟩]⟩]]
lemma sector1 : Proof 55 68 1 9 0x12494 :=
  proof data1 (by decide +kernel)
def data2 : List (List Dock) :=
  [[⟨68,0x444e,0x186a0,0,0,[⟨0x33b3,0x371590,0x4514⟩,⟨0xbfc2,0x103664,0x444f⟩,⟨0xfd50,0xca06c,0x4450⟩]⟩],
   [⟨68,0x62ed,0x180e2,0,0,[⟨0,0x18c7c,0x124fa⟩,⟨0x16fa,0x371590,0x82e2⟩,⟨0x7b1b,0x100f54,0x6207⟩,⟨0xb8a8,0xb3718,0x6244⟩]⟩],
   [⟨68,0xb6f5,0x17b23,0,0,[⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0xb7d,0x358ef0,0xc598⟩,⟨0x5700,0xc8320,0xb304⟩,⟨0x8e0b,0xa567c,0xb351⟩]⟩],
   [⟨68,0x4148,0x17565,0,0,[⟨0,0x105b8,0x124fa⟩,⟨0,0x105b8,0x124fa⟩,⟨0,0x105b8,0x124fa⟩,⟨0x44e,0x10d88,0x124f4⟩,⟨0x3feb,0x3281b0,0x3ef3⟩,⟨0x7073,0x1d4c00,0x3f61⟩]⟩],
   [⟨68,0x551e,0x16fa6,0,0,[⟨0,0x155cc,0x124fa⟩,⟨0,0x155cc,0x124fa⟩,⟨0,0x155cc,0x124fa⟩,⟨0,0x155cc,0x124fa⟩,⟨0,0x155cc,0x124fa⟩,⟨0x2f59,0x323390,0x50db⟩,⟨0x5a4c,0x1b0210,0x517d⟩]⟩],
   [⟨68,0x7bd0,0x169e8,0,0,[⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0x227f,0x2f2650,0x73b6⟩,⟨0x48cc,0x18f2b8,0x7499⟩]⟩],
   [⟨68,0xa7d0,0x16429,0,0,[⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0x17f8,0x2a9270,0x9a5c⟩,⟨0x3a65,0x144b50,0x9bd4⟩]⟩],
   [⟨68,0x11073,0x15e6a,0,0,[⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0xefe,0x16cfd8,0xf765⟩,⟨0x2e2a,0x9d788,0xfb3c⟩]⟩],
   [⟨68,0x13cee,0x158ac,0,0,[⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0x71a,0x8e364,0x12065⟩,⟨0x2382,0x81650,0x1213c⟩]⟩]]
lemma sector2 : Proof 55 68 2 9 0x12494 :=
  proof data2 (by decide +kernel)
def data3 : List (List Dock) :=
  [[⟨68,0x4d09,0x186a0,0,0,[⟨0x33b3,0x307258,0x4d0d⟩,⟨0xbfc2,0xe30d0,0x4d0a⟩,⟨0xfd50,0xb2390,0x4d0a⟩,⟨0x11a50,0xa25a8,0x4d0a⟩]⟩],
   [⟨68,0x63e4,0x180e2,0,0,[⟨0,0x19064,0x124fa⟩,⟨0x16fa,0x2d78a0,0x93c7⟩,⟨0x7b1b,0x100590,0x62fa⟩,⟨0xb8a8,0xb3718,0x6337⟩,⟨0xdc2b,0x9a6b4,0x6358⟩]⟩],
   [⟨68,0xd8e5,0x17b23,0,0,[⟨0,0x51c98,0x124fa⟩,⟨0,0x51c98,0x124fa⟩,⟨0xb7d,0x2eebb8,0xd309⟩,⟨0x5700,0x975e0,0xd46b⟩,⟨0x8e0b,0x8a8cc,0xd498⟩,⟨0xb18e,0x8a8cc,0xd498⟩]⟩],
   [⟨68,0x5218,0x17565,0,0,[⟨0,0x14a14,0x124fa⟩,⟨0,0x14a14,0x124fa⟩,⟨0,0x14a14,0x124fa⟩,⟨0x44e,0x151e4,0x124f3⟩,⟨0x3feb,0x268748,0x4f32⟩,⟨0x7073,0x1681b8,0x4fbd⟩,⟨0x921a,0x11b340,0x5006⟩]⟩],
   [⟨68,0x71b1,0x16fa6,0,0,[⟨0,0x1c908,0x124fa⟩,⟨0,0x1c908,0x124fa⟩,⟨0,0x1c908,0x124fa⟩,⟨0,0x1c908,0x124fa⟩,⟨0,0x1c908,0x124fa⟩,⟨0x2f59,0x263928,0x6bfa⟩,⟨0x5a4c,0x14d408,0x6cc9⟩,⟨0x79a0,0xff208,0x6d54⟩]⟩],
   [⟨68,0x9d66,0x169e8,0,0,[⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0x227f,0x215728,0x933e⟩,⟨0x48cc,0x12b128,0x9458⟩,⟨0x65cc,0xf7cd8,0x94dc⟩]⟩],
   [⟨68,0xbd38,0x16429,0,0,[⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0x17f8,0x1bb1d8,0xc46c⟩,⟨0x3a65,0x10c8e0,0xb002⟩,⟨0x553a,0xd2924,0xb0dc⟩]⟩],
   [⟨68,0x12b46,0x15e6a,0,0,[⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0xefe,0xc6f98,0x111ea⟩,⟨0x2e2a,0x7aae4,0x11531⟩,⟨0x4705,0x7aae4,0x11531⟩]⟩],
   [⟨68,0xa0f2,0x158ac,0,0,[⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0x71a,0x2d2a8,0x1249e⟩,⟨0x2382,0x21cc58,0x905a⟩,⟨0x3a98,0x169540,0x9180⟩]⟩],
   [⟨68,0xa7a8,0x152ed,0,0,[⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0x1a0a,0x1b63b8,0xbd04⟩,⟨0x2f87,0x18a498,0x9826⟩]⟩],
   [⟨68,0xdcab,0x14d2f,0,0,[⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0x117b,0x543a8,0x11fc6⟩,⟨0x258a,0x1410b8,0xc1c4⟩]⟩],
   [⟨68,0xc1d3,0x14770,0,0,[⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0x9a3,0x3ad68,0x123f3⟩,⟨0x1c68,0x210908,0xa5ed⟩]⟩]]
lemma sector3 : Proof 55 68 3 9 0x12494 :=
  proof data3 (by decide +kernel)
def data4 : List (List Dock) :=
  [[⟨68,0x4b44,0x186a0,0,0,[⟨0x44ef,0x25c3f8,0x4b45⟩,⟨0xbfc2,0xe88b4,0x4b4e⟩,⟨0xfd50,0xb5e28,0x4b4e⟩,⟨0x11a50,0xa6040,0x4b45⟩,⟨0x12a4b,0x9e14c,0x4b4c⟩]⟩],
   [⟨68,0x6399,0x180e2,0,0,[⟨0,0x18e70,0x124fa⟩,⟨0x1f98,0x248b78,0x8d0e⟩,⟨0x7b1b,0x100f54,0x62b0⟩,⟨0xb8a8,0xb3718,0x62ed⟩,⟨0xdc2b,0x9a6b4,0x630e⟩,⟨0xf2a9,0x8e364,0x6323⟩]⟩],
   [⟨68,0xc20d,0x17b23,0,0,[⟨0,0x44d90,0x124fa⟩,⟨0,0x44d90,0x124fa⟩,⟨0x113b,0x238d90,0xc933⟩,⟨0x5700,0xb67ec,0xbdec⟩,⟨0x8e0b,0x99cf0,0xbe37⟩,⟨0xb18e,0x99cf0,0xbe37⟩,⟨0xc9e8,0x91dfc,0xbe51⟩]⟩],
   [⟨68,0x601e,0x17565,0,0,[⟨0,0x180c4,0x124fa⟩,⟨0,0x180c4,0x124fa⟩,⟨0,0x180c4,0x124fa⟩,⟨0x89d,0x184ac,0x124f4⟩,⟨0x3feb,0x1fa978,0x5cef⟩,⟨0x7073,0x12b128,0x5d58⟩,⟨0x921a,0xeb988,0x5dbd⟩,⟨0xaa74,0xcd140,0x5e03⟩]⟩],
   [⟨68,0x973c,0x16fa6,0,0,[⟨0,0x2961c,0x124fa⟩,⟨0,0x2961c,0x124fa⟩,⟨0,0x2961c,0x124fa⟩,⟨0,0x2961c,0x124fa⟩,⟨588,0x29fe0,0x124e0⟩,⟨0x2f59,0x1aa068,0x8fbc⟩,⟨0x5a4c,0x10eff0,0x9087⟩,⟨0x79a0,0xeafc4,0x90dc⟩,⟨0x9133,0xcb3f4,0x9140⟩]⟩],
   [⟨68,0xbf83,0x169e8,0,0,[⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0x227f,0x1842f0,0xb365⟩,⟨0x48cc,0xdd8ec,0xb4d7⟩,⟨0x65cc,0xb8efc,0xb57c⟩,⟨0x7c4a,0xab824,0xb5cc⟩]⟩],
   [⟨68,0x10dcd,0x16429,0,0,[⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0x17f8,0xf387c,0xf9c1⟩,⟨0x3a65,0x86e34,0xfcb9⟩,⟨0x553a,0x7f904,0xfd1a⟩,⟨0x6a88,0x7f904,0xfd1a⟩]⟩],
   [⟨68,0x11307,0x15e6a,0,0,[⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0xefe,0x6d40c,0x11ec2⟩,⟨0x2e2a,0x97fa4,0xfdca⟩,⟨0x4705,0x802c8,0xff13⟩,⟨0x5b25,0x802c8,0xff13⟩]⟩],
   [⟨68,0xbc9e,0x158ac,0,0,[⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0x71a,0x3a598,0x12429⟩,⟨0x2382,0x110378,0xd326⟩,⟨0x3a98,0x1022dc,0xb355⟩,⟨0x4d94,0xea600,0xabdb⟩]⟩],
   [⟨68,0xccde,0x152ed,0,0,[⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0x1a0a,0x48828,0x11f4c⟩,⟨0x2f87,0x127690,0xb6ef⟩,⟨0x4171,0xeafc4,0xb7d9⟩]⟩],
   [⟨68,0xb6d8,0x14d2f,0,0,[⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0x117b,0x35f48,0x12380⟩,⟨0x258a,0x150ea0,0xb980⟩,⟨0x3673,0x13c298,0xa4be⟩]⟩],
   [⟨68,0xaae9,0x14770,0,0,[⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0x9a3,0x2f5d0,0x12484⟩,⟨0x1c68,0x15f900,0xcb3e⟩,⟨0x2c63,0x14e790,0xac35⟩]⟩],
   [⟨68,0xbfa1,0x141b1,0,0,[⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨606,0x38270,0x124c9⟩,⟨0x13f9,0x39dc8,0x122f0⟩,⟨0x2317,0x1bc560,0xa577⟩]⟩],
   [⟨68,0xad04,0x13bf3,0,0,[⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0xc1d,0x2f1e8,0x1247f⟩,⟨0x1a6f,0x221a78,0xa730⟩]⟩],
   [⟨68,0x926e,0x13634,0,0,[⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0x4bc,0x253b4,0x124f5⟩,⟨0x1250,0x2a09b8,0xb155⟩]⟩]]
lemma sector4 : Proof 55 68 4 12 0x12494 :=
  proof data4 (by decide +kernel)
def data5 : List (List Dock) :=
  [[⟨68,0x4bca,0x186a0,0,0,[⟨0x5be9,0x1c7528,0x4bce⟩,⟨0xbfc2,0xe752c,0x4bcb⟩,⟨0xfd50,0xb4aa0,0x4bd0⟩,⟨0x11a50,0xa4cb8,0x4bcb⟩,⟨0x12a4b,0x9d788,0x4bcb⟩,⟨0x133c3,0x9932c,0x4bcb⟩]⟩],
   [⟨68,0x6354,0x180e2,0,0,[⟨0,0x18e70,0x124fa⟩,⟨0x2b15,0x1c1380,0x8be7⟩,⟨0x7b1b,0x100f54,0x626c⟩,⟨0xb8a8,0xb3718,0x62a9⟩,⟨0xdc2b,0x9a6b4,0x62ca⟩,⟨0xf2a9,0x8e364,0x62f9⟩,⟨0x101b6,0x877f8,0x62eb⟩]⟩],
   [⟨68,0xc454,0x17b23,0,0,[⟨0,0x46cd0,0x124fa⟩,⟨0,0x46cd0,0x124fa⟩,⟨0x18e4,0x1b3ca8,0xc345⟩,⟨0x5700,0xb2d54,0xc02d⟩,⟨0x8e0b,0x97fa4,0xc073⟩,⟨0xb18e,0x97fa4,0xc073⟩,⟨0xc9e8,0x91438,0xc089⟩,⟨0xdb48,0x89544,0xc0a6⟩]⟩],
   [⟨68,0x8780,0x17565,0,0,[⟨0,0x2385c,0x124fa⟩,⟨0,0x2385c,0x124fa⟩,⟨0,0x2385c,0x124fa⟩,⟨0xe5c,0x23a50,0x124b7⟩,⟨0x3feb,0x17f4d0,0x83a0⟩,⟨0x7073,0x103664,0x8337⟩,⟨0x921a,0xcf850,0x83a2⟩,⟨0xaa74,0xb67ec,0x83ec⟩,⟨0xbc9a,0xa7d8c,0x8421⟩]⟩],
   [⟨68,0xb609,0x16fa6,0,0,[⟨0,0x395f8,0x124fa⟩,⟨0,0x395f8,0x124fa⟩,⟨0,0x395f8,0x124fa⟩,⟨0,0x395f8,0x124fa⟩,⟨0x6e4,0x39fbc,0x12418⟩,⟨0x2f59,0x13fd30,0xad2f⟩,⟨0x5a4c,0xcee8c,0xae30⟩,⟨0x79a0,0xb5464,0xaea1⟩,⟨0x9133,0xadf34,0xaebc⟩,⟨0xa35a,0xad570,0xaebd⟩]⟩],
   [⟨68,0xf1bf,0x169e8,0,0,[⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨245,0x5af14,0x124ad⟩,⟨0x227f,0xf7314,0xe303⟩,⟨0x48cc,0x93184,0xe511⟩,⟨0x65cc,0x86470,0xe588⟩,⟨0x7c4a,0x86470,0xe588⟩,⟨0x8e0b,0x86470,0xe588⟩]⟩],
   [⟨68,0x1164d,0x16429,0,0,[⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0x17f8,0x6fb1c,0x11aa3⟩,⟨0x3a65,0x7d1f4,0x104fd⟩,⟨0x553a,0x7d1f4,0x104fd⟩,⟨0x6a88,0x7d1f4,0x104fd⟩,⟨0x7bb2,0x7d1f4,0x104fd⟩]⟩],
   [⟨68,0xc164,0x15e6a,0,0,[⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0xefe,0x3fb88,0x1229d⟩,⟨0x2e2a,0xd159c,0xd8df⟩,⟨0x4705,0xc8ce4,0xbfb3⟩,⟨0x5b25,0xbf0a4,0xb75c⟩,⟨0x6ba0,0xb7b74,0xb463⟩]⟩],
   [⟨68,0xc30d,0x158ac,0,0,[⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0x71a,0x3e800,0x123fa⟩,⟨0x2382,0x43044,0x11e56⟩,⟨0x3a98,0xea600,0xbd5a⟩,⟨0x4d94,0xde2b0,0xb1e3⟩,⟨0x5d58,0xc8ce4,0xb256⟩]⟩],
   [⟨68,0xb807,0x152ed,0,0,[⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0x1a0a,0x38270,0x12245⟩,⟨0x2f87,0xefde4,0xc852⟩,⟨0x4171,0xe57e0,0xb68b⟩,⟨0x507e,0xdbba0,0xaec4⟩]⟩],
   [⟨68,0xa8ff,0x14d2f,0,0,[⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0x117b,0x2f5d0,0x1240f⟩,⟨0x258a,0xfde80,0xd39c⟩,⟨0x3673,0xf6950,0xb9ca⟩,⟨0x44cd,0xecd10,0xadfe⟩]⟩],
   [⟨68,0x6b6d,0x14770,0,0,[⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0x9a3,0x1adb0,0x124f9⟩,⟨0x1c68,0x150ea0,0xcac8⟩,⟨0x2c63,0x1437c8,0xa81c⟩,⟨0x3a12,0x132658,0x9848⟩]⟩],
   [⟨68,0xa98f,0x141b1,0,0,[⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨606,0x2e054,0x124e3⟩,⟨0x13f9,0x2e43c,0x12431⟩,⟨0x2317,0x1360f0,0xc5b2⟩,⟨0x3023,0x129da0,0xb0ef⟩]⟩],
   [⟨68,0xc306,0x13bf3,0,0,[⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0xc1d,0x39bd4,0x123dc⟩,⟨0x1a6f,0x3b344,0x12225⟩,⟨0x26e0,0x139b88,0xbed3⟩]⟩],
   [⟨68,0xab9d,0x13634,0,0,[⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0x4bc,0x2e054,0x124d3⟩,⟨0x1250,0x2e824,0x1244c⟩,⟨0x1e2f,0x1d5f88,0xaa4d⟩]⟩],
   [⟨68,0x9c79,0x13076,0,0,[⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0xaa7,0x28488,0x124d9⟩,⟨0x15fb,0x2191c0,0xb75a⟩]⟩],
   [⟨68,0x7914,0x12ab7,0,0,[⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨865,0x1e848,0x124f7⟩,⟨0xe34,0x2c2c98,0xc2b6⟩]⟩],
   [⟨68,0xcc1d,0x124f8,0,0,[⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0x6cb,0x3b150,0x1246a⟩]⟩]]
lemma sector5 : Proof 55 68 5 16 0x12494 :=
  proof data5 (by decide +kernel)
def data6 : List (List Dock) :=
  [[⟨59,0x4514,0x186a0,0,0,[⟨0xda7c,0xe3a94,0x4515⟩,⟨0xda7c,0xe3a94,0x4515⟩,⟨0xfd50,0xc795c,0x4517⟩,⟨0x11a50,0xb5464,0x451e⟩,⟨0x12a4b,0xacbac,0x4520⟩,⟨0x133c3,0xa8750,0x4519⟩,⟨0x13983,0xa567c,0x4521⟩]⟩],
   [⟨59,0x6199,0x18002,0,0,[⟨0,0x186a0,0x124fa⟩,⟨0x69ee,0x12c4b0,0x6084⟩,⟨0x7b1b,0x105d74,0x6093⟩,⟨0xb8a8,0xb67ec,0x60dc⟩,⟨0xdc2b,0x9d788,0x60fd⟩,⟨0xf2a9,0x90a74,0x6114⟩,⟨0x101b6,0x89f08,0x6122⟩,⟨0x10c1c,0x85aac,0x612c⟩]⟩],
   [⟨59,0xb07e,0x17963,0,0,[⟨0,0x376b8,0x124fa⟩,⟨0,0x376b8,0x124fa⟩,⟨0x4235,0xfc134,0xabf6⟩,⟨0x5700,0xd5034,0xac14⟩,⟨0x8e0b,0xaf2bc,0xac6a⟩,⟨0xb18e,0xa42f4,0xac8a⟩,⟨0xc9e8,0x95894,0xacbd⟩,⟨0xdb48,0x8d9a0,0xacdc⟩,⟨0xe801,0x881bc,0xacf5⟩]⟩],
   [⟨59,0xe0a0,0x172c4,0,0,[⟨0,0x543a8,0x124ff⟩,⟨0,0x543a8,0x124ff⟩,⟨0,0x543a8,0x124ff⟩,⟨0x2cb0,0xe09c0,0xd805⟩,⟨0x3feb,0xafc80,0xd819⟩,⟨0x7073,0x89f08,0xd8f1⟩,⟨0x921a,0x89f08,0xd8f1⟩,⟨0xaa74,0x89f08,0xd8f1⟩,⟨0xbc9a,0x89f08,0xd8f1⟩,⟨0xca6a,0x89f08,0xd8f1⟩]⟩],
   [⟨59,0xe7ae,0x16c25,0,0,[⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0x1e74,0x5c29c,0x11a4c⟩,⟨0x2f59,0xd0bd8,0xdbe9⟩,⟨0x5a4c,0x8cfdc,0xdcda⟩,⟨0x79a0,0x89f08,0xdcf1⟩,⟨0x9133,0x89f08,0xdcf1⟩,⟨0xa35a,0x89f08,0xdcf1⟩,⟨0xb18e,0x89f08,0xdcf1⟩]⟩],
   [⟨59,0x102c4,0x16586,0,0,[⟨0,0x610bc,0x124fa⟩,⟨0,0x610bc,0x124fa⟩,⟨0,0x610bc,0x124fa⟩,⟨0,0x610bc,0x124fa⟩,⟨0,0x610bc,0x124fa⟩,⟨0x13dc,0x65518,0x11d86⟩,⟨0x227f,0x68fb0,0x116be⟩,⟨0x48cc,0x8339c,0xf374⟩,⟨0x65cc,0x82014,0xf384⟩,⟨0x7c4a,0x82014,0xf384⟩,⟨0x8e0b,0x82014,0xf384⟩,⟨0x9c40,0x82014,0xf384⟩]⟩],
   [⟨59,0xc606,0x15ee7,0,0,[⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0xb59,0x42a68,0x12309⟩,⟨0x17f8,0x45178,0x1202b⟩,⟨0x3a65,0xadf34,0xdac2⟩,⟨0x553a,0xa73c8,0xc7cd⟩,⟨0x6a88,0x9fe98,0xc233⟩,⟨0x7bb2,0x9a6b4,0xc0cb⟩,⟨0x89ac,0xa1220,0xbbae⟩]⟩],
   [⟨59,0xc53c,0x15848,0,0,[⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0x423,0x3f994,0x1245f⟩,⟨0xefe,0x41104,0x1228e⟩,⟨0x2e2a,0x48440,0x11a1f⟩,⟨0x4705,0xb98c0,0xc7de⟩,⟨0x5b25,0xb19cc,0xbed5⟩,⟨0x6ba0,0xaae60,0xbbba⟩,⟨0x793e,0xa6040,0xbacd⟩]⟩],
   [⟨59,0xbfc0,0x151a9,18,6,[⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0x71a,0x3b150,0x1242a⟩,⟨0x2382,0x3e418,0x11fc4⟩,⟨0x3a98,0xb5e28,0xd53d⟩,⟨0x4d94,0xb0644,0xc683⟩,⟨0x5d58,0xaae60,0xbffa⟩,⟨0x6a88,0xa6040,0xbd24⟩]⟩],
   [⟨59,0xab15,0x14b0a,24,7,[⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0x1a0a,0x2ff94,0x12396⟩,⟨0x2f87,0xca06c,0xd777⟩,⟨0x4171,0xc524c,0xc2b0⟩,⟨0x507e,0xbf0a4,0xb8c8⟩,⟨0x5d37,0xb8efc,0xb3f5⟩]⟩],
   [⟨59,0xbd48,0x1446b,31,8,[⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0x117b,0x38270,0x1236e⟩,⟨0x258a,0x3a1b0,0x120d4⟩,⟨0x3673,0xc0df0,0xd44b⟩,⟨0x44cd,0xbd358,0xc682⟩,⟨0x510c,0xb8538,0xbf7a⟩]⟩],
   [⟨59,0xad96,0x13dcc,39,9,[⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0x9a3,0x2f7c4,0x12492⟩,⟨0x1c68,0x3037c,0x12392⟩,⟨0x2c63,0xd6d80,0xd70b⟩,⟨0x3a12,0xd3cac,0xc46a⟩,⟨0x45d6,0xce4c8,0xba9f⟩]⟩],
   [⟨59,0xbc90,0x1372e,48,10,[⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨606,0x35584,0x124d3⟩,⟨0x13f9,0x3613c,0x1238e⟩,⟨0x2317,0x370dc,0x12221⟩,⟨0x3023,0xdbba0,0xd073⟩,⟨0x3b6f,0xd7744,0xc36e⟩]⟩],
   [⟨59,0xb0ab,0x1308f,58,11,[⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0xc1d,0x2fbac,0x12488⟩,⟨0x1a6f,0x3037c,0x123e1⟩,⟨0x26e0,0xf4c04,0xd51f⟩,⟨0x31b7,0xf24f4,0xc317⟩]⟩],
   [⟨59,0x9430,0x129f0,69,11,[⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0x4bc,0x2579c,0x124fa⟩,⟨0x1250,0x26548,0x124bc⟩,⟨0x1e2f,0x13e9a8,0xcdf3⟩,⟨0x2895,0x137478,0xb770⟩]⟩],
   [⟨59,0xb83f,0x12351,81,12,[⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0xaa7,0x31aec,0x12494⟩,⟨0x15fb,0x31ed4,0x1241b⟩,⟨0x1ff5,0x12d838,0xd162⟩]⟩],
   [⟨59,0xa60d,0x11cb2,93,13,[⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨865,0x2ab98,0x124ef⟩,⟨0xe34,0x2ab98,0x124cc⟩,⟨0x17c6,0x195460,0xcc6c⟩]⟩],
   [⟨59,0x8164,0x11613,106,14,[⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0x6cb,0x20f58,0x124ef⟩,⟨0xffa,0x256250,0xc868⟩]⟩],
   [⟨59,0xc701,0x10f74,121,15,[⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0x885,0x38a40,0x12460⟩]⟩],
   [⟨59,0xc36a,0x108d5,136,16,[⟨0,0x33c20,0x124fa⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨349,0x33c20,0x124ef⟩]⟩],
   [⟨59,0xbf38,0x10236,152,17,[⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩]⟩]]
lemma sector6 : Proof 55 59 6 33 0x12494 :=
  proof data6 (by decide +kernel)
def data7 : List (List Dock) :=
  [[⟨68,0x46ba,0x186a0,0,0,[⟨0x841f,0x15f900,0x46bb⟩,⟨0xc00e,0xf9060,0x46bb⟩,⟨0xfde8,0xc2178,0x46c1⟩,⟨0x11b34,0xb1008,0x46bb⟩,⟨0x12b7a,0xa8750,0x46bb⟩,⟨0x1353e,0xa3930,0x46c2⟩,⟨0x13b4a,0xa1220,0x46bc⟩]⟩],
   [⟨68,0x7133,0x180e2,0,0,[⟨0,0x1cafc,0x124fa⟩,⟨0x3f30,0x1cafc0,0x6ff8⟩,⟨0x7bb2,0xf869c,0x701c⟩,⟨0xb98c,0xaf2bc,0x7059⟩,⟨0xdd5a,0x975e0,0x707a⟩,⟨0xf424,0x8bc54,0x708d⟩,⟨0x1037c,0x850e8,0x709b⟩,⟨0x10e2e,0x81650,0x70a2⟩]⟩],
   [⟨68,0xac64,0x17b23,0,0,[⟨0,0x3519c,0x124fa⟩,⟨0,0x3519c,0x124fa⟩,⟨0x264b,0x173180,0xadc6⟩,⟨0x57e4,0xd9e54,0xa8a5⟩,⟨0x8f3a,0xb3718,0xa8ee⟩,⟨0xb309,0xa42f4,0xa913⟩,⟨0xcbae,0x95894,0xa93f⟩,⟨0xdd5a,0x8cfdc,0xa95d⟩,⟨0xea60,0x877f8,0xa972⟩]⟩],
   [⟨68,0x9262,0x17565,0,0,[⟨0,0x27ac4,0x124fa⟩,⟨0,0x27ac4,0x124fa⟩,⟨0,0x27ac4,0x124fa⟩,⟨0x186a,0x4630c,0x11c93⟩,⟨0x411a,0x14c080,0x8ffb⟩,⟨0x71ee,0xf6950,0x8db4⟩,⟨0x93e1,0xc8ce4,0x8e1b⟩,⟨0xac86,0xb19cc,0x8e64⟩,⟨0xbef8,0xa3930,0x8e9a⟩,⟨0xcd14,0x9b078,0x8ebf⟩]⟩],
   [⟨68,0x10def,0x16fa6,0,0,[⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0xeef,0x134d68,0x10011⟩,⟨0x30d4,0x88b80,0x1025f⟩,⟨0x5c13,0x7b4a8,0x102d5⟩,⟨0x7bb2,0x7aae4,0x102db⟩,⟨0x9391,0x7aae4,0x102db⟩,⟨0xa604,0x7aae4,0x102db⟩,⟨0xb484,0x7aae4,0x102db⟩]⟩],
   [⟨68,0xf25c,0x169e8,0,0,[⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0x7a8,0x5c29c,0x12280⟩,⟨0x2445,0xec34c,0xe3bf⟩,⟨0x4ade,0x90a74,0xe5b5⟩,⟨0x682a,0x86470,0xe619⟩,⟨0x7ef4,0x86470,0xe619⟩,⟨0x9101,0x86470,0xe619⟩,⟨0x9f81,0x86470,0xe619⟩]⟩],
   [⟨68,0x113cf,0x16429,0,0,[⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨420,0x67c28,0x12464⟩,⟨0x1a0a,0x6ddd0,0x11a11⟩,⟨0x3cc3,0x7dbb8,0x102ae⟩,⟨0x57e4,0x7dbb8,0x102ae⟩,⟨0x6d7e,0x7dbb8,0x102ae⟩,⟨0x7ef4,0x7dbb8,0x102ae⟩,⟨0x8d39,0x7dbb8,0x102ae⟩]⟩],
   [⟨68,0xe8bc,0x15e6a,0,0,[⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0x115c,0x59b8c,0x11fa8⟩,⟨0x30d4,0x610bc,0x1118b⟩,⟨0x49fb,0x9450c,0xe1b8⟩,⟨0x5e66,0x90a74,0xd8e0⟩,⟨0x6f2d,0x8f6ec,0xd883⟩,⟨0x7d17,0x8f6ec,0xd883⟩]⟩],
   [⟨68,0xc482,0x158ac,0,0,[⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0x9c4,0x3fd7c,0x12381⟩,⟨0x2678,0x45178,0x11d1c⟩,⟨0x3dd9,0xcbdb8,0xc757⟩,⟨0x5121,0xc2b3c,0xbbdf⟩,⟨0x6130,0xbb60c,0xb726⟩,⟨0x6ead,0xb5464,0xb589⟩]⟩],
   [⟨68,0xbcaa,0x152ed,0,0,[⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨757,0x39210,0x124ac⟩,⟨0x1d4c,0x3b72c,0x1214a⟩,⟨0x3314,0xcc77c,0xd31e⟩,⟨0x454a,0xc65d4,0xc17b⟩,⟨0x54a2,0xbf0a4,0xb9cd⟩,⟨0x61a8,0xb98c0,0xb5de⟩]⟩],
   [⟨68,0xa459,0x14d2f,0,0,[⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0x1508,0x2d2a8,0x12419⟩,⟨0x2963,0xe7ef0,0xd418⟩,⟨0x3a98,0xe1d48,0xbc44⟩,⟨0x493e,0xd9490,0xb130⟩,⟨0x55c8,0xd1f60,0xab53⟩]⟩],
   [⟨68,0xb675,0x14770,0,0,[⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0xd7c,0x34bc0,0x123fe⟩,⟨0x208d,0x35f48,0x12232⟩,⟨0x30d4,0xea600,0xc85e⟩,⟨0x3ece,0xe30d0,0xb9e2⟩,⟨0x4ade,0xdb1dc,0xb293⟩]⟩],
   [⟨68,0xacd8,0x141b1,0,0,[⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0x682,0x2f5d0,0x124b8⟩,⟨0x186a,0x30188,0x123c1⟩,⟨0x27d4,0xf116c,0xd445⟩,⟨0x352b,0xecd10,0xbfe2⟩,⟨0x40c2,0xe61a4,0xb519⟩]⟩],
   [⟨68,0x8748,0x13bf3,0,0,[⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0x10d9,0x224d4,0x124e4⟩,⟨0x1f77,0x12ff48,0xcdef⟩,⟨0x2c33,0x128a18,0xb3cc⟩,⟨0x3756,0x11d08c,0xa65b⟩]⟩],
   [⟨68,0xa158,0x13634,0,0,[⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0x9c4,0x2a3c8,0x124c9⟩,⟨0x17a4,0x2a9a4,0x1246d⟩,⟨0x23ce,0x152228,0xbae9⟩,⟨0x2e80,0x145ed8,0xaa14⟩]⟩],
   [⟨68,0x996c,0x13076,0,0,[⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨789,0x274e8,0x124f2⟩,⟨0x1046,0x274e8,0x124d2⟩,⟨0x1be6,0x157048,0xcdef⟩,⟨0x262c,0x14fb18,0xb5ab⟩]⟩],
   [⟨68,0x6127,0x12ab7,0,0,[⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0x94c,0x186a0,0x124f6⟩,⟨0x146b,0x1e70f8,0xc44d⟩,⟨0x1e49,0x1d3878,0xa4bf⟩]⟩],
   [⟨68,0xa027,0x124f8,0,0,[⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨681,0x29040,0x124f6⟩,⟨0xd4d,0x29428,0x124cf⟩,⟨0x16c9,0x2093d8,0xb751⟩]⟩],
   [⟨68,0x8739,0x11f3a,0,0,[⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0x682,0x220ec,0x124f5⟩,⟨0xfa0,0x28d138,0xc21e⟩]⟩],
   [⟨68,0xcad9,0x1197b,0,0,[⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0x8c3,0x39fbc,0x12452⟩]⟩],
   [⟨68,0xc774,0x113bd,0,0,[⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨555,0x37aa0,0x124d9⟩]⟩]]
lemma sector7 : Proof 60 68 6 23 0x12494 :=
  proof data7 (by decide +kernel)
end Dew
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Yard
open Local617 Torch
variable {q Z : ℕ} {N : SimpleGraph V}
def target (r Z : ℕ) := if Z ≤ 3 then 9 else if Z=4 then 12 else
  if Z=5 then 16 else if r ≤ 60 then 33 else 23
def lower (r Z : ℕ) := if Z ≤ 3 then 4 else target r Z
def allOK (r Z : ℕ) :=
  (decide (Z=1) || Bloom.test r Z (lower r Z)) && price r Z 74900 350000 0
lemma confirmed : (List.range 14).all (fun i => (List.range 6).all
    fun k => allOK (56+i) (1+k)) := by decide +kernel
lemma checked (hr : 56 ≤ r) (ur : r < 70) (nz : 1 ≤ Z) (uz : Z ≤ 6) :
    (Z=1 ∨ Bloom.test r Z (lower r Z)) ∧ price r Z 74900 350000 0 := by
  have c := List.all_eq_true.mp (List.all_eq_true.mp confirmed (r-56) (by simp; omega))
    (Z-1) (by simp; omega)
  simpa only [Nat.add_sub_of_le hr,Nat.add_sub_of_le nz,allOK,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq] using c
lemma estimate (hr : 56 ≤ q+1) (ur : q+1 < 70) (nz : 1 ≤ Z) (uz : Z ≤ 6) :
    Dew.Proof q q Z (target (q+1) Z) 74900 := by
  intro V X F E p b d hb ub v t
  interval_cases Z
  · exact Dew.sector1 V X F E p b d (by omega) (by omega) v t
  · exact Dew.sector2 V X F E p b d (by omega) (by omega) v t
  · exact Dew.sector3 V X F E p b d (by omega) (by omega) v t
  · exact Dew.sector4 V X F E p b d (by omega) (by omega) v t
  · exact Dew.sector5 V X F E p b d (by omega) (by omega) v t
  change Wall.Board X F E p b 6 d (if q+1 ≤ 60 then 33 else 23) at v
  split_ifs at v
  · exact Dew.sector6 V X F E p b d (by omega) (by omega) v t
  exact Dew.sector7 V X F E p b d (by omega) (by omega) v t
lemma split [Fintype V] (M : Core N r X a) (hr : 56 ≤ r) (ur : r < 70)
    (sub : Y ⊆ X) (nz : 1 ≤ Z) (up : Z ≤ 6) (ny : Y.card = r+Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X, r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (rate : (r:ℝ)*δ = 1)
    (ok : Z=1 ∨ Bloom.test r Z (lower r Z)) :
    (∃ D : Arcs V ((V × V) ⊕ (V × V)),
      Credit D (fromGraph N) Y (fun _ => δ) δ (Z*δ) 0.749) ∨
    Few N Y r (target r Z) := by
  by_cases hh : Few N Y r (target r Z)
  · exact Or.inr hh
  unfold Few at hh
  push Not at hh
  obtain ⟨S,ss,ns,sm⟩ := hh
  have pe := Pool.two_pins (fromGraph N) S
  rw [Pool.missing_count] at pe
  have le := M.three17 (by omega) S (ss.trans sub) ns
  have w : Z ≤ 3 ∧ (Pool.pins (fromGraph N) S).card ≤ 9 ∧
      ((Pool.pins (fromGraph N) S).card = 3 → Z ≤ 1) := by
    rcases ok with rfl|ok
    · change mass Nᶜ S < 2*9 at sm
      omega
    have v := Bloom.tested M nz za pa mi ok S (ss.trans sub) ns
    unfold lower at v
    split_ifs at v
    · unfold target at sm
      split_ifs at sm
      omega
    omega
  left
  apply Torch.from_pins (by norm_num) M sub ss ns ny nz (by omega) pd rate
  exact Torch.enough (by rw [le_sub_iff_add_le]; exact_mod_cast hr) (by omega)
    w.2.1 nz w.1 w.2.2
theorem impossible [Fintype V] {K : SimpleGraph V} (hHolds : ∀ δ, 0.01428 ≤ δ → 46*δ ≤ 1 → ∀ b, Mast.Holds δ b)
    (M : Local617.Core K r X (a+1)) (hr : 56 ≤ r) (ur : r < 70) : False := by
  have lo := M.lo
  have rp : (56:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.01428 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤70 by exact_mod_cast ur.le])
  have ud : 46*δ ≤ 1 := by unfold δ; field_simp; linarith
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨h,size,L,en⟩ := initial M rate
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  rw [← fromGraph_row K hx] at s
  let z : ℝ := Z*δ
  have uz : Z ≤ 6 := by nlinarith
  obtain ⟨ok,pay⟩ := checked hr ur loz uz
  have n : (∑ _i ∈ row (fromGraph K) X x, δ) = 1+z := by
    rw [sum_const,nsmul_eq_mul,s,Nat.cast_add,add_mul,rate]
  have min : ∀ i ∈ X, 1+z ≤ load (fromGraph K) X (fun _ => δ) i := by
    intro i hi
    rw [← row_sum,fromGraph_row K hi,sum_const,nsmul_eq_mul,block_card]
    have l := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (mi i hi)) pd.le
    rw [Nat.cast_add,add_mul,rate] at l
    exact l
  have finish {W : Type} [Fintype W] {D : Arcs V W}
      (cr : Credit D (fromGraph K) (row (fromGraph K) X x) (fun _ => δ) δ z 0.749) : False := by
    obtain ⟨v,e,b⟩ := cr
    have m : 0 ≤ D.margin (row (fromGraph K) X x) (fun _ => δ)
        (Arcs.surplus (fromGraph K) X (fun _ => δ) z) :=
      v.margin_nn fun i hi => sub_nonneg.mpr (min i (row_sub _ _ _ hi))
    have g : Wall.unit 74900 = 0.749 := by norm_num [Wall.unit]
    refine launch (hHolds δ ld ud) h ((Initial.density M.pal (by omega) rate).box X) (Sharp.Gap.one _)
      (by omega) ⟨ld,ud⟩ rate en L size hx n rfl pay v (by rw [g]; exact e) ?_
    rw [show Wall.unit 350000=3.5 by norm_num [Wall.unit],
      show Wall.unit 0 = 0 by norm_num [Wall.unit]]
    linarith only [b,m]
  rcases split M hr ur (row_sub _ _ _) loz uz s za pa mi pd rate ok with ⟨D,v⟩|f
  · exact finish v
  cases r with
  | zero => omega
  | succ q =>
    obtain ⟨D,C,v,k⟩ := Dew.seek M (row_sub _ _ _) (by omega) (by simpa using rate)
      pd (by linarith) loz s f pa za mi le_rfl le_rfl (estimate hr ur loz uz)
    apply finish (Torch.pattern v _)
    rw [k]
    unfold z Wall.unit
    norm_num
    ring
theorem fiftySix (hHolds : ∀ δ, 0.01428 ≤ δ → 46*δ ≤ 1 → ∀ b, Mast.Holds δ b) (r : ℕ) (hr : 56 ≤ r) (ur : r < 70) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible hHolds M hr ur
end Yard
end
end Packet617
end Bounty


theorem OMA.solution : OMA.R_Erdos617_erdos_617_R5_H3_R1_H2_R1.H4 := by
  intro hHolds r hr ur V _ _ hV coloring
  refine Bounty.Packet617.Yard.fiftySix (fun δ ld ud b U _ G Y v t hsys hbx hgap pb hsf => ?_) r hr ur hV coloring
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
