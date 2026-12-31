import OMAReductions.R_Erdos617_erdos_617_R5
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
lemma step_cost (G : SimpleGraph V) (hx : x ∈ X)
    (low : ∀ y ∈ X, deg G X x ≤ deg G X y) :
    mass G (X \ block G X x) + 2*((deg G X x+1)*deg G X x) ≤
      mass G X + mass G (block G X x) := by
  have hb := block_subset G hx
  have a := cnt_sum G (block G X x) X (deg G X x) fun _ hy => low _ (hb hy)
  rw [block_card] at a
  have b := part_cnt G hb
  omega
lemma four_cap_three (C : Palette G 4) (n : X.card = 13) (h : IndepCap G X 3) :
    56 < mass G X := by
  have a : ¬∃ A ⊆ X, A.card = 4 ∧ G.IsClique (A:Set V) := by
    rintro ⟨A,ha,sz,cl⟩
    have b := C.cap_two (C.delete_line h (by decide) ha cl sz)
    have e := card_sdiff_add_card_eq_card ha
    omega
  have k := drop_clique (C.cl X) a
  obtain ⟨x,hx,low⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  have lower : X.card * deg G X x ≤ mass G X := cnt_sum G X X _ low
  rw [n] at lower
  have e := card_sdiff_add_card_eq_card (block_subset G hx)
  rw [block_card] at e
  have c := h.delete_block hx
  have top := C.cap_two c
  by_contra! le
  have d : deg G X x = 4 := by omega
  have tail : (X \ block G X x).card = 8 := by omega
  have l (y : V) (hy : y ∈ X \ block G X x) : 4 ≤ deg G (X \ block G X x) y := by
    have := cap2_deg c (k.mono sdiff_subset) hy
    omega
  have l' : (X \ block G X x).card * 4 ≤ mass G (X \ block G X x) := cnt_sum G _ _ _ l
  have p := C.pay (block G X x) 1
  have f := step_cost G hx low
  rw [block_card,d] at p
  rw [d] at f
  omega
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
theorem small617 (r : ℕ) (hr : 3 ≤ r) (le : r ≤ 4) {W : Type} [Fintype W]
    (hn : Fintype.card W = r^2+1) (coloring : Sym2 W → Fin r) :
    ∃ (S : Finset W) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨F,D,C,budget,sz,cl⟩ := choose_sparse hr hn _ no
  have n : (univ:Finset W).card = r^2+1 := by rw [card_univ,hn]
  rw [← card_univ] at budget
  have sub := subset_univ D
  have c := C.sparse_line n budget sub cl sz
  have sm := split_mass F sub
  have e := card_sdiff_add_card_eq_card sub
  have cm := clique_mass cl
  interval_cases r
  · have p := C.cap_two c
    omega
  · have p := four_cap_three C (by omega) c
    rw [sz] at cm
    omega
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
theorem through_six (r : ℕ) (hr : 3 ≤ r) (le : r ≤ 6) {W : Type} [Fintype W]
    (hn : Fintype.card W = r^2+1) (coloring : Sym2 W → Fin r) :
    ∃ (S : Finset W) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  by_cases four : r ≤ 4
  · exact small617 r hr four hn coloring
  change Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨F,D,C,budget,sz,cl⟩ := choose_sparse hr hn _ no
  have n : (univ:Finset W).card = r^2+1 := by rw [card_univ,hn]
  rw [← card_univ] at budget
  obtain ⟨Y,_,ny,cy,_⟩ := C.reduce_three (by omega) n budget (subset_univ D) cl sz
  have h : 5 ≤ r := by omega
  interval_cases r
  · have := C.cap_two cy
    omega
  · have := C.cap_three (by omega) cy
    omega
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
lemma Limit.mono (h : Limit G X s t) (sub : A ⊆ X) : Limit G A s t :=
  fun Y hy => h Y (hy.trans sub)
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
lemma Palette.limit_four (C : Palette G r) (hr : 7 ≤ r) (X : Finset V) :
    Limit G X 4 (4*r) := fun _ _ => C.cap_four hr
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
lemma product_two_short (hr : 3 ≤ r) (i : IndepCap G X 2) (k : CliqueCap G X (r-1))
    (n : X.card+1 = 2*r) : r*X.card ≤ mass G X + r+2 := by
  have b := product_floor (by decide) (by omega) i k (by omega)
  have e : r-1+1=r := by omega
  have f : r-1-1+2=r := by omega
  linarith only [b,e,f,congrArg (fun z => z*(r-1)) f,
    congrArg (fun z => z*(r-1)) e,congrArg (fun z => z*r) e,
    congrArg (fun z => z*r) n]
lemma short_three_lower (C : Palette G r) (hr : 6 ≤ r) (c : IndepCap G X 3)
    (k : CliqueCap G X (r-1)) (n : X.card+1 = 3*r) : r*X.card ≤ mass G X + 4 := by
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  by_cases h : r ≤ deg G X x
  · have u : X.card*r ≤ mass G X := cnt_sum G X X _ fun _ hv => h.trans (hmin _ hv)
    linarith only [u]
  have a := block_subset G hx
  have p := c.delete_block hx
  have q := limit_two_short C hr k _ sdiff_subset p
  have m := card_sdiff_add_card_eq_card a
  have l := block_card G X x
  have j : PairBound G X (r-1) := c.pair_bound (fun Y hy i => k Y hy i.one_clique)
  have e : deg G X x = r-1 := by omega
  have f := two_cost k (by omega) j a (by omega) (fun v hv => e ▸ hmin v (a hv))
  have b := product_two_short (by omega) p (k.mono sdiff_subset) (by omega)
  have z : (r-1)*(block G X x).card + (block G X x).card = r*(block G X x).card := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have y : (X \ block G X x).card + 1 = 2*r := by omega
  have w : (block G X x).card = r := by omega
  linarith only [f,b,z,y,w,congrArg (fun a => r*a) m,show r-1+1=r by omega]
lemma four_lower (C : Palette G r) (hr : 6 ≤ r) (c : IndepCap G X 4)
    (k : CliqueCap G X (r-1)) (n : X.card = 4*r) : r*X.card+2*r ≤ mass G X := by
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  have a := block_subset G hx
  have p := c.delete_block hx
  have q := C.cap_three (by omega) p
  have m := card_sdiff_add_card_eq_card a
  have l := block_card G X x
  have j := c.pair_bound (limit_two_short C hr k)
  rcases lt_trichotomy (deg G X x) r with hi|hi|hi
  · have e : deg G X x = r-1 := by omega
    have f := two_cost k (by omega) j a (by omega) (fun v hv => e ▸ hmin v (a hv))
    have b := three_lower C (by omega) p (k.mono sdiff_subset) (by omega)
    have z : (r-1)*(block G X x).card + (block G X x).card = r*(block G X x).card := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have y : (X \ block G X x).card = 3*r := by omega
    have h : (block G X x).card = r := by omega
    linarith only [f,b,z,y,h,congrArg (fun w => r*w) m,show 2*r-1+1=2*r by omega]
  · have f := four_cost C (by omega) k j a (by omega) (fun v hv => hi ▸ hmin v (a hv))
    have b := short_three_lower C hr p (k.mono sdiff_subset) (by omega)
    have y : (X \ block G X x).card+1 = 3*r := by omega
    linarith only [f,b,y,hr,congrArg (fun w => r*w) m,show 2*r-1+1=2*r by omega]
  · have u : X.card*(r+1) ≤ mass G X := cnt_sum G X X _ fun _ hv => hi.trans_le (hmin _ hv)
    linarith only [u,n]
lemma short_four_lower (C : Palette G r) (hr : 6 ≤ r) (c : IndepCap G X 4)
    (k : CliqueCap G X (r-1)) (n : X.card+1 = 4*r) : r*X.card + 2 ≤ mass G X + r := by
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  by_cases h : r ≤ deg G X x
  · have u : X.card*r ≤ mass G X := cnt_sum G X X _ fun _ hv => h.trans (hmin _ hv)
    linarith only [u,hr]
  have a := block_subset G hx
  have p := c.delete_block hx
  have q := C.cap_three (by omega) p
  have m := card_sdiff_add_card_eq_card a
  have l := block_card G X x
  have j := c.pair_bound (limit_two_short C hr k)
  rcases (show deg G X x = r-2 ∨ deg G X x = r-1 by omega) with e|e
  · have b := three_lower C (by omega) p (k.mono sdiff_subset) (by omega)
    have f := complete_floor G (deg G X x) a l (fun v hv => hmin v (a hv))
    rw [← l] at f
    have z := congrArg (fun u => u*(block G X x).card)
      (show deg G X x + 2 = r by omega)
    linarith only [f,b,z,congrArg (fun w => r*w) m,
      show (block G X x).card+1 = r by omega]
  · have f := two_cost k (by omega) j a (by omega) (fun v hv => e ▸ hmin v (a hv))
    have b := short_three_lower C hr p (k.mono sdiff_subset) (by omega)
    have z : (r-1)*(block G X x).card + (block G X x).card = r*(block G X x).card := by
      rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
    have y : (X \ block G X x).card+1 = 3*r := by omega
    have w : (block G X x).card = r := by omega
    linarith only [f,b,z,y,w,hr,congrArg (fun a => r*a) m,show 2*r-1+1=2*r by omega]
lemma five_exact (C : Palette G r) (hr : 7 ≤ r) (c : IndepCap G X 5)
    (k : CliqueCap G X (r-1)) (n : X.card = 5*r) : r*X.card+3*r ≤ mass G X+10 := by
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  have a := block_subset G hx
  have p := c.delete_block hx
  have q := C.cap_four hr p
  have m := card_sdiff_add_card_eq_card a
  have l := block_card G X x
  have j := c.pair_bound (C.limit_three (by omega) X)
  rcases lt_trichotomy (deg G X x) r with hi|hi|hi
  · have e : deg G X x = r-1 := by omega
    have f := two_cost k (by omega) j a (by omega) (fun v hv => e ▸ hmin v (a hv))
    have b := four_lower C (by omega) p (k.mono sdiff_subset) (by omega)
    have z : (r-1)*(block G X x).card + (block G X x).card = r*(block G X x).card := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have y : (X \ block G X x).card = 4*r := by omega
    have h : (block G X x).card = r := by omega
    linarith only [f,b,z,y,h,congrArg (fun w => r*w) m]
  · have f := four_cost C (by omega) k j a (by omega) (fun v hv => hi ▸ hmin v (a hv))
    have b := short_four_lower C (by omega) p (k.mono sdiff_subset) (by omega)
    have y : (X \ block G X x).card+1 = 4*r := by omega
    linarith only [f,b,y,hr,congrArg (fun w => r*w) m]
  · have u : X.card*(r+1) ≤ mass G X := cnt_sum G X X _ fun _ hv => hi.trans_le (hmin _ hv)
    linarith only [u,n]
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
lemma Core.step (M : Core G r X a) (small : mass G X < r*X.card+X.card) :
    ∃ Y ⊆ X, Y.card = (a-1)*r ∧ IndepCap G Y (a-1) ∧
      mass G Y + r*X.card + 4*r ≤ mass G X + r*Y.card + 8 := by
  have lo := M.lo
  have h := M.hr
  have c := M.cap
  have n := M.n
  rw [show a=a-2+2 by omega] at c n
  rw [show a-1=a-2+1 by omega]
  exact cost_over M.pal (by omega) c M.cl n
    (M.limit (by omega) (by omega)) (M.limit (by omega) (by omega)) small
lemma Core.above_ten (M : Core G r X a) : 10 < r := by
  by_contra! top
  have lo := M.lo
  have hi := M.hi
  have hr := M.hr
  have c := M.cap
  have pay := M.pay
  have n := M.n
  have cheap : mass G X < r*X.card+X.card := by
    rw [n]
    have h : r ≤ 2*a := by omega
    nlinarith only [pay,n,h,congrArg (fun z => r*z) n,Nat.mul_le_mul_left r h]
  obtain ⟨Y,sub,m,i,b⟩ := M.step cheap
  have k := M.cl.mono sub
  rcases (show a = 5 ∨ a = 6 ∨ a = 7 by omega) with e|e|e
  · rw [e] at m i pay
    have f := four_lower M.pal (by omega) i k m
    nlinarith only [f,b,pay,Nat.mul_le_mul_left r top,hr,top]
  · rw [e] at m i pay
    have f := five_exact M.pal hr i k m
    nlinarith only [f,b,pay,Nat.mul_le_mul_left r top,hr,top]
  · rw [e] at m i pay
    have f := akp_at (by omega) i k m
    have eq : r = 10 := by omega
    nlinarith only [f,b,pay,Nat.mul_le_mul_left r top,eq]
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
lemma Core.minor_free (M : Core G r X a) (l : 2*a < r) (ha : A ⊆ X) (n : A.card = r) :
    4 ≤ mass Gᶜ A := by
  by_contra! h
  have deg2 (y : V) (hy : y ∈ X \ A) : deg G A y ≤ 2 := by
    have u := M.pal.small_mass (insert y A)
    have out := (mem_sdiff.mp hy).2
    rw [mass_insert Gᶜ out,card_insert_of_notMem out,n] at u
    have q := deg_compl G out
    rw [n] at q
    have hr := M.hr
    linarith only [h,u,q,show r-1+1=r by omega]
  have hi := M.lo
  have exist : ∃ I ⊆ X \ A, I.card = a ∧ G.IsIndepSet (I:Set V) := by
    by_contra! no
    have c : IndepCap G (X \ A) (a-1) := by
      intro J sub ind
      have u := M.cap J (sub.trans sdiff_subset) ind
      have e : J.card ≠ a := fun eq => no J sub eq ind
      omega
    have b := M.limit (b := a-1) (by omega) (by omega) _ sdiff_subset c
    have s := card_sdiff_add_card_eq_card ha
    have z := M.n
    have w : (a-1)*r+r = a*r := by rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
    omega
  obtain ⟨I,hi,sz,ind⟩ := exist
  have low := M.cap.le_of_cover (hi.trans sdiff_subset) ind sz (B := A)
    (fun _ hv => mem_sdiff.mpr ⟨ha hv,fun h' => (mem_sdiff.mp (hi h')).2 hv⟩)
  rw [symm_cnt] at low
  have u := cnt_ub G I A 2 fun _ h => deg2 _ (hi h)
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
lemma visit_arithmetic {m k : ℕ} (hr : 11 ≤ r) (h : k ≤ m) (l : m ≤ b+3)
    (z : b=0 → k=0)
    (bill : 2*(r-1)*m + m + 2*k*4 ≤ 2*(r-1)*(b+1) + m^2 + 2*m*4 + 2*k*1) :
    k+m ≤ 4*b+1 := by
  by_contra! bad
  have hb : b ≤ 2 := by omega
  have hm : b+1 ≤ m := by omega
  have pull : 20*m + m + 8*k ≤ 20*(b+1) + m^2+8*m+2*k := by
    have w := Nat.mul_le_mul_left (r-1-10) hm
    have e : r-1-10+10=r-1 := by omega
    linarith only [w, bill, congrArg (fun a => a*m) e, congrArg (fun a => a*(b+1)) e]
  have d : m ≤ 5 := by omega
  interval_cases m <;> omega
lemma row_charges (M : Core G r X a) (hr : 11 ≤ r) (ha : 2*a < r)
    (sub : A ⊆ X) (hi : i ∈ A) (cl : G.IsClique (A:Set V)) (di : deg G X i ≤ r+1) :
    4*A.card+(visits G X A i 1).card+(visits G X A i 4).card ≤ 4*(r-1)+1 := by
  have q := M.cl A sub cl
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le q
  have l := visit_bound sub hi cl 4
  have z (zero : b=0) : (visits G X A i 1).card = 0 := by
    by_contra h
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨m,_,one⟩ := mem_filter.mp hx
    obtain ⟨u,p⟩ := mem_sdiff.mp m
    have e := M.minor_free ha (insert_subset_iff.mpr ⟨u,sub⟩) (by
      rw [card_insert_of_notMem p]; omega)
    have g : mass Gᶜ A = 0 := indep_mass (by simpa)
    rw [mass_insert Gᶜ p,g] at e
    omega
  have b1 := visit_arithmetic hr (card_le_card (visits_mono G X A i (by decide : 1 ≤ 4)))
    (by omega : (visits G X A i 4).card ≤ b+3) z
    (visit_bill M.pal X i cl hb.symm 1 4 (by decide))
  omega
def solo (G : SimpleGraph V) (X I : Finset V) (x : V) : ℕ :=
  ∑ i ∈ I, if x ∈ row G X I i then 1 else 0
def charge (G : SimpleGraph V) (X I : Finset V) (x i : V) (t : ℕ) : ℕ :=
  if x ∈ visits G X (row G X I i) i t then 1 else 0
def fee (G : SimpleGraph V) (X I : Finset V) (x i : V) : ℕ :=
  charge G X I x i 1 + charge G X I x i 4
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
lemma charges_total (G : SimpleGraph V) (X I : Finset V) :
    ∑ x ∈ X, ∑ i ∈ I, fee G X I x i =
      ∑ i ∈ I, ((visits G X (row G X I i) i 1).card+(visits G X (row G X I i) i 4).card) := by
  have eq (i : V) (t : ℕ) :
      ∑ x ∈ X, charge G X I x i t = (visits G X (row G X I i) i t).card := by
    have sub : visits G X (row G X I i) i t ⊆ X := (filter_subset ..).trans sdiff_subset
    simp only [charge,sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr sub]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp only [fee,sum_add_distrib,eq]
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
lemma double_deficit (M : Core G r X a) (B : Base G X I) (sz : I.card = a)
    (u : ∀ i ∈ I, deg G X i ≤ r+1) (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    {d e : ℕ} (p : (row G X I i).card+d = r-1) (q : (row G X I j).card+e = r-1) :
    d+e+2 ≤ a := by
  have l := row_total B
  have r1 := sum_le_sum (s := I) (fun i h => show deg G X i+1 ≤ r+2 by have := u _ h; omega)
  rw [sum_const,smul_eq_mul,sz] at r1
  have z : ∑ i ∈ I, (row G X I i).card ≤
      (a-2)*(r-1) + (row G X I i).card + (row G X I j).card := by
    have d' := mem_erase.mpr ⟨ne,hi⟩
    have w := sum_le_sum (s := (I.erase j).erase i)
      (fun v hv => M.cl _ (row_sub G X I v)
        (B.row_cl (mem_of_mem_erase (mem_of_mem_erase hv))))
    rw [sum_const,smul_eq_mul,card_erase_of_mem d',card_erase_of_mem hj,sz] at w
    rw [← sum_erase_add I _ hj,← sum_erase_add (I.erase j) _ d']
    exact Nat.add_le_add_right (Nat.add_le_add_right w _) _
  have h := M.lo
  have hr := M.hr
  rw [M.n] at l
  have a' : a-2+2=a := by omega
  have r' : r-1+1=r := by omega
  linarith only [p,q,l,z,r1,congrArg (fun w => w*(r-1)) a',congrArg (fun w => a*w) r',r']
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
lemma flat_miss {f g e : ℕ} (h : d+e ≤ 3) (p : f*g ≤ d*e+f+g) :
    f ≤ 1 ∨ g ≤ 1 ∨ f ≤ 4 ∧ g ≤ 4 := by
  have b : d*e ≤ 2 := by
    have := Nat.mul_self_le_mul_self h
    nlinarith [sq_nonneg ((d:ℤ)-e)]
  by_contra! bad
  rcases bad with ⟨x,y,z⟩
  by_cases hf : f ≤ 4
  · have := z hf
    nlinarith only [p,b,x,this]
  · nlinarith only [p,b,hf,y]
lemma double_covers (M : Core G r X 5) (B : Base G X I) (sz : I.card = 5)
    (u : ∀ i ∈ I, deg G X i ≤ r+1)
    (hx : x ∈ X) (h : (Davis617.support G I x).card = 2) :
    2 ≤ ∑ i ∈ I, fee G X I x i := by
  obtain ⟨i,j,ne,w⟩ := card_eq_two.mp h
  obtain ⟨hi,hj,oi,oj,ai,aj⟩ := B.double_out ne w
  have ci := B.row_cl hi
  have cj := B.row_cl hj
  obtain ⟨d,p⟩ := Nat.exists_eq_add_of_le (M.cl _ (row_sub _ _ _ _) ci)
  obtain ⟨e,q⟩ := Nat.exists_eq_add_of_le (M.cl _ (row_sub _ _ _ _) cj)
  have z := double_deficit M B sz u hi hj ne p.symm q.symm
  have prod := double_budget M.pal (row_disjoint _ _ _ ne) ci cj oi oj p.symm q.symm (B.two_cap hx ne w)
  have sub : ({i,j}:Finset V) ⊆ I := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  apply le_trans _ (sum_le_sum_of_subset (f := fee G X I x) sub)
  rw [sum_pair ne]
  have eq (v : V) (t : ℕ) (o : x ∉ row G X I v) (ed : G.Adj v x) :
      charge G X I x v t = if deg Gᶜ (row G X I v) x ≤ t then 1 else 0 := by
    simp [charge,visits,ed,hx,o]
  have p' := flat_miss (by omega : d+e ≤ 3) prod
  simp only [fee,eq i _ oi ai,eq j _ oj aj]
  split_ifs <;> omega
lemma five_not_flat (M : Core G r X 5) (hr : 11 ≤ r) (B : Base G X I) (sz : I.card = 5)
    (u : ∀ i ∈ I, deg G X i ≤ r+1) : False := by
  have cover (x : V) (hx : x ∈ X) :
      6 ≤ 2*(Davis617.support G I x).card + 4*solo G X I x + ∑ i ∈ I, fee G X I x i := by
    have h := B.nbr hx
    by_cases one : (Davis617.support G I x).card = 1
    · have := B.solo_pos hx one; omega
    by_cases two : (Davis617.support G I x).card = 2
    · have := double_covers M B sz u hx two; omega
    omega
  have total := sum_le_sum cover
  rw [sum_const,smul_eq_mul,M.n,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    support_total G X I B.sub,solo_total,charges_total] at total
  have each (i : V) (hi : i ∈ I) :
      2*(deg G X i+1) + 4*(row G X I i).card +
      ((visits G X (row G X I i) i 1).card + (visits G X (row G X I i) i 4).card) ≤ 6*r+1 := by
    have := row_charges M hr (by omega) (row_sub ..) (B.row_mem hi) (B.row_cl hi) (u i hi)
    have := u i hi
    omega
  have f := sum_le_sum each
  rw [sum_const,smul_eq_mul,sz,sum_add_distrib,sum_add_distrib,
    ← mul_sum (a := 2), ← mul_sum (a := 4)] at f
  omega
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
lemma cheap_base (M : Core G r X a) (d : ℕ) (low : ∀ x ∈ X, d ≤ deg G X x)
    (cheap : mass G X ≤ d*X.card + r) :
    ∃ I : Finset V, I.card = a ∧ Base G X I ∧ ∀ i ∈ I, deg G X i ≤ d := by
  let A := X.filter fun x => d < deg G X x
  have sub := show A ⊆ X from filter_subset ..
  have s : A.card ≤ r := by
    have u := cnt_sum G A X (d+1) fun x hx => (mem_filter.mp hx).2
    have v := cnt_sum G (X \ A) X d fun x hx => low _ (mem_sdiff.mp hx).1
    have e := cnt_sdiff (G := G) sub X
    have n := card_sdiff_add_card_eq_card sub
    unfold mass at cheap
    linarith only [u,v,e,cheap,congrArg (fun z => z*d) n]
  obtain ⟨I,si,sz,b⟩ := M.avoid sub s
  exact ⟨I,sz,b,fun i hi => le_of_not_gt fun h =>
    (mem_sdiff.mp (si hi)).2 (mem_filter.mpr ⟨b.sub hi,h⟩)⟩
lemma three_sharp (C : Palette G r) (hr : 6 ≤ r) (c : IndepCap G X 3)
    (k : CliqueCap G X (r-1)) (n : X.card = 3*r) : r*X.card+3*r ≤ mass G X + 10 := by
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  have a := block_subset G hx
  have p := c.delete_block hx
  have q := limit_two_short C hr k _ sdiff_subset p
  have m := card_sdiff_add_card_eq_card a
  have l := block_card G X x
  have j : PairBound G X (r-1) := c.pair_bound (fun Y hy i => k Y hy i.one_clique)
  by_cases d : deg G X x = r
  · have f := four_cost C (by omega) k j a (by omega) (fun v hv => d ▸ hmin v (a hv))
    have b := product_two_short (by omega) p (k.mono sdiff_subset) (by omega)
    have y : (X \ block G X x).card+1 = 2*r := by omega
    linarith only [f,b,y,congrArg (fun w => r*w) m,show r-1+1=r by omega]
  · have u : X.card*(r+1) ≤ mass G X := cnt_sum G X X _ fun _ hv =>
      le_trans (by omega : r+1 ≤ deg G X x) (hmin _ hv)
    linarith only [u,n]
lemma four_sharp (C : Palette G r) (hr : 6 ≤ r) (c : IndepCap G X 4)
    (k : CliqueCap G X (r-1)) (n : X.card = 4*r) : r*X.card+4*r ≤ mass G X + 12 := by
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  have a := block_subset G hx
  have p := c.delete_block hx
  have q := C.cap_three (by omega) p
  have m := card_sdiff_add_card_eq_card a
  have l := block_card G X x
  have j := c.pair_bound (limit_two_short C hr k)
  rcases lt_trichotomy (deg G X x) r with hi|hi|hi
  · have e : deg G X x = r-1 := by omega
    have f := two_cost k (by omega) j a (by omega) (fun v hv => e ▸ hmin v (a hv))
    have b := three_sharp C hr p (k.mono sdiff_subset) (by omega)
    have z : (r-1)*(block G X x).card + (block G X x).card = r*(block G X x).card := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have y : (X \ block G X x).card = 3*r := by omega
    have h : (block G X x).card = r := by omega
    linarith only [f,b,z,y,h,congrArg (fun w => r*w) m,show 2*r-1+1=2*r by omega]
  · have f := four_cost C (by omega) k j a (by omega) (fun v hv => hi ▸ hmin v (a hv))
    have b := short_three_lower C hr p (k.mono sdiff_subset) (by omega)
    have y : (X \ block G X x).card+1 = 3*r := by omega
    linarith only [f,b,y,congrArg (fun w => r*w) m,show 2*r-1+1=2*r by omega]
  · have u : X.card*(r+1) ≤ mass G X := cnt_sum G X X _ fun _ hv => hi.trans_le (hmin _ hv)
    linarith only [u,n]
lemma five_sharp (M : Core G r X 5) (hr : 11 ≤ r) :
    r*X.card + min (6*r+2) (8*r-20) ≤ mass G X := by
  by_cases low : ∀ x ∈ X, r+1 ≤ deg G X x
  · have l : (r+1)*X.card+r < mass G X := by
      by_contra! e
      obtain ⟨I,sz,B,u⟩ := cheap_base M (r+1) low e
      exact five_not_flat M hr B sz u
    have n := M.n
    rw [add_mul,one_mul] at l
    omega
  push Not at low
  obtain ⟨x,hx,p⟩ := low
  have d : deg G X x = r := by have := M.mindeg hx; omega
  have f := four_cost M.pal (by omega) M.cl (M.cap.pair_bound
    (M.pal.limit_three (by omega) X)) (block_subset G hx)
    (by rw [block_card,d]) (fun _ hy => M.mindeg (block_subset G hx hy))
  have k := M.cl.mono (sdiff_subset (t := block G X x))
  have q := M.cap.delete_block hx
  have m := card_sdiff_add_card_eq_card (block_subset G hx)
  have n : (X \ block G X x).card = 4*r := by
    have := M.n
    rw [block_card,d] at m
    omega
  have b := four_sharp M.pal (by omega) q k n
  have z := congrArg (fun w => r*w) m
  rw [mul_add] at z
  omega
lemma akp_short (hr : 2 ≤ r) (i : IndepCap G X s) (c : CliqueCap G X (r-1))
    (n : X.card+1 = s*r) : r*X.card < mass G X+2*r := by
  have b := akp hr i c
  by_contra! le
  have w := congrArg (fun a => a*X.card) n
  linarith only [b,w,n,Nat.mul_le_mul_left s le]
lemma six_exact (C : Palette G r) (hr : 7 ≤ r) (c : IndepCap G X 6)
    (k : CliqueCap G X (r-1)) (n : X.card = 6*r)
    (lim : Limit G X 5 (5*r)) : r*X.card+2*r < mass G X + 12 := by
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  have a := block_subset G hx
  have p := c.delete_block hx
  have q := lim _ sdiff_subset p
  have m := card_sdiff_add_card_eq_card a
  have l := block_card G X x
  have j := c.pair_bound (C.limit_four hr X)
  rcases lt_trichotomy (deg G X x) r with hi|hi|hi
  · have e : deg G X x = r-1 := by omega
    have f := two_cost k (by omega) j a (by omega) (fun v hv => e ▸ hmin v (a hv))
    have b := five_exact C hr p (k.mono sdiff_subset) (by omega)
    have z : (r-1)*(block G X x).card + (block G X x).card = r*(block G X x).card := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have y : (X \ block G X x).card = 5*r := by omega
    have h : (block G X x).card = r := by omega
    linarith only [f,b,z,y,h,hr,congrArg (fun w => r*w) m]
  · have f := four_cost C (by omega) k j a (by omega) (fun v hv => hi ▸ hmin v (a hv))
    have b := akp_short (by omega) p (k.mono sdiff_subset) (by omega)
    have y : (X \ block G X x).card+1 = 5*r := by omega
    linarith only [f,b,y,congrArg (fun w => r*w) m]
  · have u : X.card*(r+1) ≤ mass G X := cnt_sum G X X _ fun _ hv => hi.trans_le (hmin _ hv)
    linarith only [u,n,hr]
lemma Core.above_eleven (M : Core G r X a) : 11 < r := by
  have h := M.above_ten
  by_contra! top
  have e : r=11 := by omega
  subst r
  have lo := M.lo
  have hi := M.hi
  have pay := M.pay
  by_cases u : a = 5
  · subst a
    have b := five_sharp M (by decide)
    omega
  have n := M.n
  obtain ⟨Y,sub,m,i,b⟩ := M.step (by omega)
  have k := M.cl.mono sub
  have h₀ : 6 ≤ a := by omega
  have h₁ : a ≤ 8 := by omega
  clear lo
  interval_cases a
  · have := five_exact M.pal (by decide) i k m
    omega
  · have := six_exact M.pal (by decide) i k m
      ((M.limit (b := 5) (by decide) (by decide)).mono sub)
    omega
  · have := akp_at (by decide) i k m
    omega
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
def At (G : SimpleGraph V) (r : ℕ) (X : Finset V) (s n p q : ℕ) : Prop :=
  ∀ Y ⊆ X, Y.card=n → IndepCap G Y s → r*Y.card+p ≤ mass G Y+q
lemma at_short {p q u v : ℕ} (hr : 11 ≤ r)
    (l : Limit G X (s+1) ((s+1)*r)) (j : Limit G X s (s*r))
    (k : CliqueCap G X (r-1))
    (base : At G r X (s+1) ((s+1)*r) p q)
    (off : At G r X (s+1) ((s+1)*r-1) u v)
    (p1 : 2*r+q ≤ p+2) (p2 : 4+v ≤ r+u) :
    At G r X (s+2) ((s+2)*r-1) 0 0 := by
  intro Y sy n c
  have n' : Y.card+1=s*r+2*r := by
    rw [add_mul] at n; omega
  obtain ⟨x,hx,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
  by_cases d : r ≤ deg G Y x
  · have b : Y.card*r ≤ mass G Y := cnt_sum G _ _ _ (fun _ hv => d.trans (low _ hv))
    simpa [mul_comm] using b
  have a := block_subset G hx
  have sub := (sdiff_subset (t := block G Y x)).trans sy
  have i := c.delete_block hx
  have cap := l _ sub i
  have m := card_sdiff_add_card_eq_card a
  have z := block_card G Y x
  rw [Nat.succ_mul] at cap
  have E := congrArg (fun w => r*w) m
  rw [mul_add] at E
  rcases (show deg G Y x = r-2 ∨ deg G Y x = r-1 by omega) with e|e
  · have b := base _ sub (by rw [Nat.succ_mul]; omega) i
    have f := complete_floor G (deg G Y x) a z (fun v hv => low v (a hv))
    rw [← z] at f
    have w := congrArg (fun u => u*(block G Y x).card)
      (show deg G Y x + 2 = r by omega)
    linarith only [f,b,w,E,p1,show (block G Y x).card+1=r by omega]
  · have b := off _ sub (by rw [Nat.succ_mul]; omega) i
    have f := two_cost (k.mono sy) (by omega) (c.pair_bound (j.mono sy)) a
      (by omega) (fun v hv => e ▸ low v (a hv))
    have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
      rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
    have y : (Y \ block G Y x).card+1=s*r+r := by omega
    linarith only [b,f,E,p2,y,w,show (block G Y x).card=r by omega]
lemma at_exact {p q u v w z : ℕ} (C : Palette G r) (hr : 11 ≤ r)
    (l : Limit G X (s+1) ((s+1)*r)) (j : Limit G X s (s*r))
    (k : CliqueCap G X (r-1))
    (base : At G r X (s+1) ((s+1)*r) p q)
    (off : At G r X (s+1) ((s+1)*r-1) u v)
    (p1 : w+2+q ≤ r+p+z) (p2 : w+12+v ≤ 4*r+u+z) (p3 : w ≤ (s+2)*r+z) :
    At G r X (s+2) ((s+2)*r) w z := by
  intro Y sy n c
  have n' : Y.card=s*r+2*r := by rw [n,add_mul]
  obtain ⟨x,hx,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
  have a := block_subset G hx
  have sub := (sdiff_subset (t := block G Y x)).trans sy
  have i := c.delete_block hx
  have cap := l _ sub i
  have m := card_sdiff_add_card_eq_card a
  have ht := block_card G Y x
  rw [Nat.succ_mul] at cap
  have E := congrArg (fun a => r*a) m
  rw [mul_add] at E
  rcases lt_trichotomy (deg G Y x) r with hi|hi|hi
  · have e : deg G Y x = r-1 := by omega
    have f := two_cost (k.mono sy) (by omega) (c.pair_bound (j.mono sy)) a
      (by omega) (fun v hv => e ▸ low v (a hv))
    have b := base _ sub (by rw [Nat.succ_mul]; omega) i
    have y : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  · have f := four_cost C (by omega) (k.mono sy) (c.pair_bound (j.mono sy))
      a (by omega) (fun v hv => hi ▸ low v (a hv))
    have b := off _ sub (by rw [Nat.succ_mul]; omega) i
    omega
  · have b : Y.card*(r+1) ≤ mass G Y := cnt_sum G _ _ _ (fun _ hv => hi.trans_le (low _ hv))
    linarith only [b,n,p3]
lemma short4 (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 4 (4*r-1) 0 0 := by
  exact at_short hr (C.limit_three (by omega) X) (C.limit_two X) k
    (p := 3*r) (q := 10) (u := 0) (v := 4)
    (fun _ hy e i => three_sharp C (by omega) i (k.mono hy) e)
    (fun _ hy e i => by
      rw [add_zero]
      exact short_three_lower C (by omega) i (k.mono hy) (by omega))
    (by omega) (by omega)
lemma short5 (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 5 (5*r-1) 0 0 := by
  exact at_short hr (C.limit_four (by omega) X) (C.limit_three (by omega) X) k
    (p := 4*r) (q := 12)
    (fun _ hy e i => four_sharp C (by omega) i (k.mono hy) e) (short4 C hr k)
    (by omega) (by omega)
lemma exact5 (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 5 (5*r) (4*r) 12 := by
  exact at_exact C hr (C.limit_four (by omega) X) (C.limit_three (by omega) X) k
    (p := 4*r) (q := 12)
    (fun _ hy e i => four_sharp C (by omega) i (k.mono hy) e) (short4 C hr k)
    (by omega) (by omega) (by omega)
lemma exact6 (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1))
    (l : Limit G X 5 (5*r)) : At G r X 6 (6*r) (4*r) 12 :=
  at_exact C hr l (C.limit_four (by omega) X) k
    (exact5 C hr k) (short5 C hr k) (by omega) (by omega) (by omega)
lemma exact7 (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1))
    (l : Limit G X 6 (6*r)) (j : Limit G X 5 (5*r)) :
    At G r X 7 (7*r) (2*r) 12 := by
  exact at_exact C hr l j k (exact6 C hr k j) (u := 0) (v := 2*r)
    (fun _ hy e i => by
      rw [add_zero]
      exact (akp_short (by omega) i (k.mono hy) (by omega)).le)
    (by omega) (by omega) (by omega)
lemma Core.above_twelve (M : Core G r X a) : 12 < r := by
  have h := M.above_eleven
  by_contra! top
  have e : r=12 := by omega
  subst r
  have lo := M.lo
  have hi := M.hi
  have pay := M.pay
  by_cases u : a = 5
  · subst a
    have b := five_new M (by decide)
    omega
  have n := M.n
  obtain ⟨Y,sub,m,i,b⟩ := M.step (by omega)
  have k := M.cl
  have h₀ : 6 ≤ a := by omega
  have h₁ : a ≤ 9 := by omega
  clear lo
  interval_cases a
  · have := exact5 M.pal (by decide) k _ sub m i
    omega
  · have := exact6 M.pal (by decide) k
      (M.limit (b := 5) (by decide) (by decide)) _ sub m i
    omega
  · have := exact7 M.pal (by decide) k (M.limit (b := 6) (by decide) (by decide))
      (M.limit (b := 5) (by decide) (by decide)) _ sub m i
    omega
  · have := akp_at (by decide) i (k.mono sub) m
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
lemma two_gaps_upper (C : Palette G r) (_ha : A ⊆ X) (n : A.card=r) (bad : mass Gᶜ A < 6)
    (hi : I ⊆ X \ A) : cnt G I A ≤ 2*I.card + 1 := by
  have pair (x : V) (hx : x ∈ I) (y : V) (hy : y ∈ I) (ne : x ≠ y) :
      deg G A x + deg G A y ≤ 5 := by
    have d : Disjoint A ({x,y}:Finset V) := by
      apply Finset.disjoint_right.mpr
      intro w hw
      rcases mem_insert.mp hw with rfl|m
      · exact (mem_sdiff.mp (hi hx)).2
      obtain rfl := mem_singleton.mp m
      exact (mem_sdiff.mp (hi hy)).2
    have v := C.contacts d (d := 0) (by omega)
    simp only [cnt,sum_pair ne,card_insert_of_notMem (show x ∉ ({y}:Finset V) by simp [ne]),
      card_singleton,mul_zero] at v
    omega
  have each (x : V) (hx : x ∈ I) : deg G A x ≤ 3 := by
    have out := (mem_sdiff.mp (hi hx)).2
    have v := C.small_mass (insert x A)
    rw [mass_insert _ out,card_insert_of_notMem out,n] at v
    have q := deg_compl G out
    rw [n] at q
    have hr := C.hr
    linarith only [bad,v,q,show r-1+1=r by omega]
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
lemma prevent_few (C : Palette G r) (c : IndepCap G X a)
    (a0 : 1 ≤ a) (h : 2*a+1 < r) (l : Limit G X (a-1) t)
    (big : t+r < X.card) : Few G X r 3 := by
  intro A ha n
  by_contra! bad
  have no : ¬IndepCap G (X \ A) (a-1) := by
    intro u
    have := l _ sdiff_subset u
    have e := card_sdiff_add_card_eq_card ha
    omega
  unfold IndepCap at no
  push Not at no
  obtain ⟨I,hi,ind,sz⟩ := no
  have sub : I ⊆ X := hi.trans sdiff_subset
  have cap := c I sub ind
  have cov := c.le_of_cover sub ind (by omega : I.card = a)
    (B := A) (fun _ hv => mem_sdiff.mpr ⟨ha hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
  rw [symm_cnt] at cov
  have u := two_gaps_upper C ha n bad hi
  omega
lemma three_short_limit (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1)) :
    Limit G X 3 (3*r-1) := by
  intro Y sub c
  by_contra! big
  have f := prevent_few C c (by decide) (by omega) (limit_two_short C (by omega) (k.mono sub))
    (by omega)
  exact big.not_ge (limit_three_few C hr (k.mono sub) f Y Subset.rfl c)
lemma four_exact_gain (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 4 (4*r) (4*r) 3 := by
  intro Y sub n c
  have f := prevent_few C c (by decide) (by omega) (three_short_limit C hr (k.mono sub))
    (by omega)
  have := four_few_mass C hr c (k.mono sub) f n
  omega
lemma cnt_clique_contact (C : Palette G r) (d : Disjoint A B) (n : A.card=r)
    (f : mass Gᶜ A < 6) (cl : G.IsClique (B:Set V)) :
    cnt G B A ≤ B.card+2 := by
  have u := C.small_mass (A ∪ B)
  have b : mass Gᶜ B = 0 := indep_mass (by simpa)
  rw [card_union_of_disjoint d,mass_union _ d,b,n] at u
  have t := cnt_compl G d
  rw [n] at t
  have e : r-1+1=r := by have := C.hr; omega
  linarith only [u,t,f,congrArg (fun a => a*B.card) e]
lemma row_disjoint_low (M : Core G r X a) (ha : A ⊆ X) (n : A.card=r)
    (bad : mass Gᶜ A < 6) (B : Base G X I) (sz : I.card = a) (sub : I ⊆ X \ A)
    (eq : r = 2*a+1) (hi : i ∈ I) : (row G X I i).card ≤ 5 := by
  let R := row G X I i
  have cl : G.IsClique (R:Set V) := B.row_cl hi
  have sr : R ⊆ X := row_sub ..
  have low : 2 ≤ (A ∩ R).card := by
    have l := two_gaps_upper M.pal ha n bad ((erase_subset i I).trans sub)
    have c : (A \ R).card ≤ cnt G (A \ R) (I.erase i) := by
      have l' := cnt_sum G (A \ R) (I.erase i) 1 fun x hx => by
        obtain ⟨hx',out⟩ := mem_sdiff.mp hx
        have u : x ∉ I := fun e => (mem_sdiff.mp (sub e)).2 hx'
        have v := B.nbr (ha hx')
        by_contra! poor
        apply out
        refine mem_filter.mpr ⟨ha hx',?_⟩
        apply eq_singleton_iff_unique_mem.mpr
        have h (y : V) (hy : y ∈ Davis617.support G I x) : y = i := by
          obtain ⟨a,b⟩ := mem_filter.mp hy
          by_contra ne
          have e := b.resolve_left (fun p => u (p ▸ a))
          exact poor.not_ge (deg_le_of_mem e.symm (mem_erase.mpr ⟨ne,a⟩))
        obtain ⟨y,hy⟩ := card_pos.mp v
        exact ⟨h y hy ▸ hy,h⟩
      simpa using l'
    rw [symm_cnt] at c
    have m := cnt_mono G (show I.erase i ⊆ I.erase i from Subset.rfl)
      (sdiff_subset (s:=A) (t:=R))
    have b := card_sdiff_add_card_inter A R
    have f := card_erase_add_one hi
    omega
  have d : Disjoint A (R \ A) := disjoint_sides (show R \ A ⊆ R \ A from Subset.rfl)
  have x : cnt G (R \ A) A ≤ (R \ A).card+2 :=
    cnt_clique_contact M.pal d n bad
      (fun _ hx _ hy => cl (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1)
  have y := cnt_sum G (R \ A) A 2 fun v hv => by
    apply low.trans
    apply card_le_card
    intro w hw
    obtain ⟨ma,mr⟩ := mem_inter.mp hw
    exact mem_filter.mpr ⟨ma,cl (mem_sdiff.mp hv).1 mr
      (fun p => (mem_sdiff.mp hv).2 (p ▸ ma))⟩
  have u : (R ∩ A).card ≤ 3 := by
    have q := M.pal.small_mass (insert i A)
    have out := (mem_sdiff.mp (sub hi)).2
    rw [mass_insert _ out,card_insert_of_notMem out,n] at q
    have v := deg_compl G out
    rw [n] at v
    have ro := B.row_mem hi
    have le : (R ∩ A).card ≤ deg G A i := by
      apply card_le_card
      intro j hj
      obtain ⟨a,b⟩ := mem_inter.mp hj
      exact mem_filter.mpr ⟨b,cl ro a (fun p => out (p ▸ b))⟩
    linarith only [q,v,bad,le,show r-1+1=r by have := M.hr; omega]
  have := card_sdiff_add_card_inter R A
  change R.card ≤ 5
  omega
lemma few_near_regular (M : Core G r X a) (eq : r=2*a+1)
    (lo : ∀ x ∈ X, d ≤ deg G X x)
    (pay : mass G X + a*(d+6) < d*X.card + 2*X.card) : Few G X r 3 := by
  intro A ha n
  by_contra! bad
  obtain ⟨I,sub,sz,B⟩ := M.avoid ha n.le
  have p := row_total B
  have l := sum_le_sum (s:=I) (fun i hi => row_disjoint_low M ha n bad B sz sub eq hi)
  rw [sum_const,smul_eq_mul,sz] at l
  rw [sum_add_distrib (s:=I) (f:=deg G X),sum_const,smul_eq_mul,sz] at p
  have s := cnt_sdiff (G:=G) B.sub X
  have w := cnt_sum G (X \ I) X d (fun v hv => lo v (mem_sdiff.mp hv).1)
  have c := card_sdiff_add_card_eq_card B.sub
  rw [sz] at c
  unfold mass cnt at *
  linarith only [p,l,s,w,pay,congrArg (fun a => a*d) c]
lemma few_six (M : Core G 13 X 6) (lo : ∀ x ∈ X, 14 ≤ deg G X x) : False := by
  have n := M.n
  have pay := M.pay
  have f := few_near_regular M rfl lo (by omega)
  obtain ⟨I,sz,B,u⟩ := cheap_base M 14 lo (by omega)
  have b := price_bound M.pal (by decide) M.cl f B (fun _ => 0) (by simp) u
  simp [n,sz] at b
def sur (G : SimpleGraph V) (X : Finset V) (d : ℕ) (x : V) := deg G X x - d
lemma sur_sum (lo : ∀ x ∈ X, d ≤ deg G X x) :
    (∑ x ∈ X, sur G X d x) + d*X.card = mass G X := by
  have l : ∑ x ∈ X, (sur G X d x + d) = mass G X :=
    sum_congr rfl fun x hx => Nat.sub_add_cancel (lo x hx)
  rwa [sum_add_distrib,sum_const,smul_eq_mul,mul_comm X.card] at l
lemma contact_max_low (c : PairBound G X t) (ha : A ⊆ X) (cl : G.IsClique (A:Set V))
    (k : CliqueCap G X A.card) (hx : x ∈ X \ A)
    (surp : (∑ v ∈ X, sur G X d v) ≤ b)
    (wide : t + 2*(d+1) + 3*b < X.card + A.card) :
    X.card + deg G A x ≤ t + deg G X x + d + 2 := by
  have u (v : V) (hv : v ∈ X) : deg G X v ≤ d+b := by
    have l := (single_le_sum (f:=sur G X d) (fun _ _ => Nat.zero_le _) hv).trans surp
    unfold sur at l
    omega
  obtain ⟨v,hv,hi⟩ := maximum_contact c ha cl k hx
  have upper : deg G A x + b < A.card := by
    have l := u _ (ha hv)
    have p := u _ (mem_sdiff.mp hx).1
    omega
  have n := card_sdiff_add_card_eq_card (nbrs_sub G A x)
  have ex : ∃ v ∈ A \ nbrs G A x, deg G X v ≤ d := by
    by_contra! bad
    have sub : A \ nbrs G A x ⊆ X := sdiff_subset.trans ha
    have m := (sum_le_sum_of_subset (f:=sur G X d) sub).trans surp
    have a := sum_le_sum (s:=A \ nbrs G A x)
      (fun v hv => show 1 ≤ sur G X d v by have := bad _ hv; unfold sur; omega)
    rw [sum_const,smul_eq_mul] at a
    change (A \ nbrs G A x).card + deg G A x = A.card at n
    omega
  obtain ⟨y,hy,le⟩ := ex
  have sy := (mem_sdiff.mp hy).1
  have ne : x ≠ y := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ sy)
  have h : ¬G.Adj x y := fun e => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨sy,e⟩)
  have l := common_overlap c (mem_sdiff.mp hx).1 (ha sy) ne h
    ((nbrs_sub G A x).trans ha) (fun _ e => nbrs_adj e)
    (fun z hz => cl sy (nbrs_sub G A x hz) (fun e => h (e.symm ▸ nbrs_adj hz)))
  change X.card + deg G A x ≤ _ at l
  omega
lemma four_slight (C : Palette G r) (hr : 13 ≤ r) (c : IndepCap G X 4)
    (k : CliqueCap G X (r-1)) (n : X.card + 1 = 4*r) (low : ∀ x ∈ X, r ≤ deg G X x) :
    r*X.card+4 ≤ mass G X := by
  by_contra! cheap
  have extra : ∑ v ∈ X, sur G X r v ≤ 3 := by have := sur_sum low; omega
  obtain ⟨A,sa,cl,top⟩ := max_clique G X
  have card : A.card = r-1 := by
    have h := k A sa cl
    by_contra no
    have b := akp (r:=r-1) (by omega) c (fun Y sy a => (top _ sy a).trans (by omega))
    linarith only [b,cheap,n,hr,congrArg (fun a => a*X.card) n,
      congrArg (fun a => a*X.card) (show r-1+1=r by omega)]
  have no : ¬IndepCap G (X \ A) 3 := by
    intro i
    have u := three_short_limit C (by omega) k _ sdiff_subset i
    have w := card_sdiff_add_card_eq_card sa
    omega
  unfold IndepCap at no
  push Not at no
  obtain ⟨I,hi,ind,z⟩ := no
  have s := c I (hi.trans sdiff_subset) ind
  have sz : I.card = 4 := by omega
  have cov := c.le_of_cover (hi.trans sdiff_subset) ind sz (B:=A)
    (fun _ hv => mem_sdiff.mpr ⟨sa hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
  rw [symm_cnt] at cov
  have bound := c.pair_bound (limit_two_short C (by omega) k)
  have m := (sum_le_sum_of_subset (f:=sur G X r) (hi.trans sdiff_subset)).trans extra
  have l (x : V) (hx : x ∈ I) : deg G A x ≤ 2 + sur G X r x := by
    have a := contact_max_low bound sa cl top (hi hx) extra (by omega)
    unfold sur
    omega
  have t := sum_le_sum l
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at t
  unfold cnt at cov
  omega
lemma short4_plus (C : Palette G r) (hr : 13 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 4 (4*r-1) 4 0 := by
  intro Y sy n c
  by_cases low : ∀ v ∈ Y, r ≤ deg G Y v
  · rw [add_zero]
    exact four_slight C hr c (k.mono sy) (by omega) low
  push Not at low
  obtain ⟨x,hx,h⟩ := low
  have u (v : V) (hv : v ∈ Y) : r-1 ≤ deg G Y v := by
    have b := three_short_limit C (by omega) k _ (sdiff_subset.trans sy) (c.delete_block hv)
    have m := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at m
    omega
  have eq : (block G Y x).card = r := by rw [block_card]; have := u _ hx; omega
  have a := block_subset G hx
  have sub := (sdiff_subset (t:=block G Y x)).trans sy
  have s := card_sdiff_add_card_eq_card a
  have t := two_cost (k.mono sy) (by omega) (c.pair_bound (limit_two_short C (by omega) (k.mono sy)))
    a eq (fun v hv => u _ (a hv))
  have r1 := short_three_lower C (by omega) (c.delete_block hx) (k.mono sub) (by omega)
  have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have p := congrArg (fun x => r*x) s
  rw [mul_add] at p
  omega
lemma at_exact_plus {p q u v w z : ℕ} (C : Palette G r) (hr : 11 ≤ r)
    (l : Limit G X (s+1) ((s+1)*r)) (j : Limit G X s (s*r-1))
    (k : CliqueCap G X (r-1))
    (base : At G r X (s+1) ((s+1)*r) p q)
    (off : At G r X (s+1) ((s+1)*r-1) u v)
    (p1 : w+q ≤ r+p+z) (p2 : w+8+v ≤ 4*r+u+z) (p3 : w ≤ (s+2)*r+z) :
    At G r X (s+2) ((s+2)*r) w z := by
  intro Y sy n c
  have n' : Y.card=s*r+2*r := by rw [n,add_mul]
  obtain ⟨x,hx,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
  have a := block_subset G hx
  have sub := (sdiff_subset (t := block G Y x)).trans sy
  have i := c.delete_block hx
  have cap := l _ sub i
  have m := card_sdiff_add_card_eq_card a
  have ht := block_card G Y x
  rw [Nat.succ_mul] at cap
  have ts : 1 ≤ s := by
    by_contra! zero
    have eq0 : s = 0 := by omega
    subst s
    simp only [zero_mul] at n'
    have := limit_two_short C (by omega) k Y sy c
    omega
  have pos : 0 < s*r := Nat.mul_pos ts (by omega)
  have E := congrArg (fun a => r*a) m
  rw [mul_add] at E
  rcases lt_trichotomy (deg G Y x) r with hi|hi|hi
  · have e : deg G Y x = r-1 := by omega
    have f := two_cost (k.mono sy) (by omega) (c.pair_bound (j.mono sy)) a
      (by omega) (fun v hv => e ▸ low v (a hv))
    have b := base _ sub (by rw [Nat.succ_mul]; omega) i
    have y : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  · have f := four_cost C (by omega) (k.mono sy) (c.pair_bound (j.mono sy))
      a (by omega) (fun v hv => hi ▸ low v (a hv))
    have b := off _ sub (by rw [Nat.succ_mul]; omega) i
    omega
  · have b : Y.card*(r+1) ≤ mass G Y := cnt_sum G _ _ _ (fun _ hv => hi.trans_le (low _ hv))
    linarith only [b,n,p3]
lemma sharp5 (C : Palette G r) (hr : 13 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 5 (5*r) (4*r) 4 := by
  exact at_exact_plus C (by omega) (C.limit_four (by omega) X) (three_short_limit C (by omega) k) k
    (four_exact_gain C (by omega) k) (short4_plus C hr k)
    (by omega) (by omega) (by omega)
lemma nice7 (C : Palette G r) (hr : 13 ≤ r) (k : CliqueCap G X (r-1))
    (l : Limit G X 6 (6*r)) (j : Limit G X 5 (5*r)) :
    At G r X 7 (7*r) (4*r) 12 := by
  have ss : At G r X 6 (6*r-1) 0 0 := at_short (by omega) j (C.limit_four (by omega) X)
    k (sharp5 C hr k) (short5 C (by omega) k) (by omega) (by omega)
  exact at_exact C (by omega) l j k (exact6 C (by omega) k j) ss
    (by omega) (by omega) (by omega)
lemma exact_gain (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1))
    (l : Limit G X (s+1) ((s+1)*r)) (j : Limit G X s (s*r)) :
    At G r X (s+2) ((s+2)*r) r 2 := by
  exact at_exact C hr l j k (p:=0) (q:=0) (u:=0) (v:=2*r)
    (fun _ hy e i => by simpa using akp_at (by omega) i (k.mono hy) e)
    (fun _ hy e i => by rw [add_zero]; exact (akp_short (by omega) i (k.mono hy) (by rw [Nat.succ_mul] at *; omega)).le)
    (by omega) (by omega) (by rw [add_mul]; omega)
lemma Core.above_thirteen (M : Core G r X a) : 13 < r := by
  have h := M.above_twelve
  by_contra! top
  have e : r=13 := by omega
  subst r
  have lo := M.lo
  have hi := M.hi
  have pay := M.pay
  have n := M.n
  have k := M.cl
  have small : mass G X < 13*X.card+X.card := by
    by_contra! big
    rcases (show a = 5 ∨ a = 6 by omega) with u|u
    · subst a
      exact no_five_core M (by decide)
    · subst a
      have low : ∀ x ∈ X, 14 ≤ deg G X x := by
        intro x hx
        by_contra! bad
        have m := card_sdiff_add_card_eq_card (block_subset G hx)
        have sz : (block G X x).card = 14 := by rw [block_card]; have := M.mindeg hx; omega
        have base := sharp5 M.pal (by decide) k _ sdiff_subset (by omega) (M.cap.delete_block hx)
        have f := four_cost M.pal (by decide) k (M.cap.pair_bound (M.pal.limit_four (by decide) X))
          (block_subset G hx) sz (fun v hv => M.mindeg (block_subset G hx hv))
        omega
      exact few_six M low
  obtain ⟨Y,sub,m,i,b⟩ := M.step small
  have h₀ : 5 ≤ a := by omega
  have h₁ : a ≤ 10 := by omega
  interval_cases a
  · exact no_five_core M (by decide)
  · have := sharp5 M.pal (by decide) k _ sub m i
    omega
  · have := exact6 M.pal (by decide) k
      (M.limit (b := 5) (by decide) (by decide)) _ sub m i
    omega
  · have := nice7 M.pal (by decide) k (M.limit (b := 6) (by decide) (by decide))
      (M.limit (b := 5) (by decide) (by decide)) _ sub m i
    omega
  · have := exact_gain (s:=6) M.pal (by decide) k (M.limit (by decide) (by decide))
      (M.limit (by decide) (by decide)) _ sub m i
    omega
  · have := akp_at (by decide) i (k.mono sub) m
    omega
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
lemma low_price (C : Palette G r) (hr : 12 ≤ r) (k : CliqueCap G X (r-1)) (h : Few G X r 3)
    (B : Base G X I) (low : ∀ i ∈ I, deg G X i ≤ r) :
    6*X.card ≤ I.card*(6*r-2) := by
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
        6*r-2 := by
    have q := price_local C hr k h (row_sub ..) (B.row_mem hi) (B.row_cl hi)
      (e:=0) (by decide) (by have := low i hi; omega) (deficit_eq k B hi)
    rw [price_sum]
    have := low i hi
    omega
  have f := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum (a := 2), ← mul_sum (a := 4)] at f
  rw [mul_comm X.card] at total
  exact total.trans f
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
lemma cheap_few (hr : 1 ≤ r) (k : CliqueCap G X (r-1))
    (c : PairBound G X t) (lo : ∀ x ∈ X, d ≤ deg G X x)
    (pay : mass G X + t + 2*d + 5 < d*X.card + X.card + r) : Few G X r 3 := by
  intro A ha n
  by_contra! bad
  obtain ⟨x,hx,y,hy,ne,o⟩ := has_gap k ha (by omega)
  have out := c.outside ha hx hy ne o
  have ys : y ∈ A.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  rw [mass_erase Gᶜ hx,mass_erase Gᶜ ys] at bad
  have small : deg Gᶜ A y ≤ deg Gᶜ (A.erase x) y + 1 := by
    exact deg_erase_loss Gᶜ A x y
  have dx := deg_self_compl G hx
  have dy := deg_self_compl G hy
  have sum := sur_sum lo
  have sub : ({x,y}:Finset V) ⊆ X :=
    insert_subset_iff.mpr ⟨ha hx,singleton_subset_iff.mpr (ha hy)⟩
  have tot := sum_le_sum_of_subset (f := sur G X d) sub
  rw [sum_pair ne] at tot
  unfold sur at sum tot
  have q := card_sdiff_add_card_eq_card ha
  have ex := deg_split G ha x
  have ey := deg_split G ha y
  omega
lemma low_subset_cap (C : Palette G r) (hr : 12 ≤ r) (k : CliqueCap G X (r-1))
    (f : Few G X r 3) (c : IndepCap G X (s+1)) (big : (s+1)*(6*r-2) < 6*X.card) :
    IndepCap G (X.filter fun x => deg G X x ≤ r) s := by
  intro I sub ind
  have su : I ⊆ X := sub.trans (filter_subset ..)
  have z := c _ su ind
  by_contra! larger
  have sz : I.card=s+1 := by omega
  have h := low_price C hr k f (I:=I) ⟨su,ind,by rw [sz]; exact c⟩
    (fun _ hv => (mem_filter.mp (sub hv)).2)
  rw [sz] at h
  omega
lemma low_count (lo : ∀ x ∈ X, r ≤ deg G X x) :
    X.card + r*X.card ≤ mass G X + (X.filter fun x => deg G X x ≤ r).card := by
  have b := sum_le_sum (s:=X) (fun x hx =>
    show r+1 ≤ deg G X x + if deg G X x ≤ r then 1 else 0 by have := lo _ hx; split <;> omega)
  rw [sum_const,sum_add_distrib,sum_boole,smul_eq_mul,Nat.cast_id] at b
  unfold mass cnt
  linarith only [b]
lemma five_short_strong (C : Palette G r) (hr : 14 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 5 (5*r-1) r 6 := by
  intro Y sy n c
  by_cases low : ∀ v ∈ Y, r ≤ deg G Y v
  · by_contra! cheap
    have z := c.pair_bound (C.limit_three (by omega) Y)
    have f := cheap_few (by omega) (k.mono sy) z low (by omega)
    have sc := low_subset_cap (s:=4) C (by omega) (k.mono sy) f c (by omega)
    have l := C.cap_four (by omega) sc
    have t := low_count low
    omega
  obtain ⟨x,hx,mn⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
  have h : deg G Y x < r := by
    by_contra! u
    exact low (fun _ hv => u.trans (mn _ hv))
  have u (v : V) (hv : v ∈ Y) : r-2 ≤ deg G Y v := by
    have b := C.limit_four (by omega) X _ (sdiff_subset.trans sy) (c.delete_block hv)
    have m := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at m
    omega
  have a0 := block_subset G hx
  have m0 := card_sdiff_add_card_eq_card a0
  have z0 := block_card G Y x
  have p0 := congrArg (fun x => r*x) m0
  rw [mul_add] at p0
  by_cases d : deg G Y x = r-2
  · have w := four_exact_gain C (by omega) k _ (sdiff_subset.trans sy)
      (by omega) (c.delete_block hx)
    have f := complete_floor G (deg G Y x) a0 z0 (fun v hv => mn v (a0 hv))
    rw [← z0] at f
    have e := congrArg (fun z => z*(block G Y x).card) (show deg G Y x+2 = r by omega)
    linarith only [w,f,e,p0,show (block G Y x).card+1=r by omega,hr]
  have eq : (block G Y x).card = r := by have := u _ hx; omega
  have a := block_subset G hx
  have sub := (sdiff_subset (t:=block G Y x)).trans sy
  have s := card_sdiff_add_card_eq_card a
  have t := two_cost (k.mono sy) (by omega) (c.pair_bound (three_short_limit C (by omega) (k.mono sy)))
    a eq (fun v hv => by have := mn _ (a hv); omega)
  have r1 := short4_plus C (by omega) k _ sub (by omega) (c.delete_block hx)
  have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have p := congrArg (fun x => r*x) s
  rw [mul_add] at p
  omega
lemma sparse_contacts (c : PairBound G X t) (sa : A ⊆ X) (cl : G.IsClique (A:Set V))
    (hx : x ∈ X) (hy : y ∈ A) (out : x ∉ A) (no : ¬G.Adj x y) :
    X.card + deg G A x ≤ t + (deg G X x+1) + (deg G X y+1) :=
  common_overlap c hx (sa hy) (fun e => out (e.symm ▸ hy)) no
    ((nbrs_sub G A x).trans sa) (fun _ h => nbrs_adj h)
    (fun _ h => cl hy (nbrs_sub G A x h) (fun e => no (e.symm ▸ nbrs_adj h)))
lemma reduce_sparse_clique (c : PairBound G X t) (sub : Y ⊆ X)
    (lo : ∀ v ∈ Y, deg G X v ≤ d)
    (sa : A ⊆ Y) (cl : G.IsClique (A:Set V)) (top : CliqueCap G Y A.card)
    (i : IndepCap G Y (s+1)) (lim : t+2*(d+1) ≤ X.card + a)
    (large : (s+1)*a < A.card) : IndepCap G (Y \ A) s := by
  intro I si ind
  have v := i I (si.trans sdiff_subset) ind
  by_contra! m
  have z : I.card = s+1 := by omega
  have n := i.le_of_cover (si.trans sdiff_subset) ind z (B:=A)
    (fun _ hv => mem_sdiff.mpr ⟨sa hv,fun e => (mem_sdiff.mp (si e)).2 hv⟩)
  rw [symm_cnt] at n
  have l := cnt_ub G I A a (fun x hx => by
    obtain ⟨y,hy,e⟩ := extend_clique top sa rfl cl (si hx)
    have px := (mem_sdiff.mp (si hx))
    have h := sparse_contacts c (sa.trans sub) cl (sub px.1) hy px.2 e
    have u := lo _ px.1
    have w := lo _ (sa hy)
    omega)
  rw [z] at l
  omega
lemma low_clique_size (hr : 5 ≤ r) (i : IndepCap G Y (s+1)) (k : CliqueCap G Y b)
    (n : (s+1)*(r-1) ≤ Y.card) (lo : ∀ x ∈ Y, deg G Y x ≤ r) :
    r-3 ≤ b := by
  by_contra! small
  have z := akp (r:=r-3) (by omega) i
    (fun A sa a => (k A sa a).trans (by omega))
  have b : mass G Y ≤ Y.card*r := cnt_ub G Y Y _ lo
  have q : (s+1)*(r-3+r) < 2*Y.card := by
    nlinarith only [n,congrArg (fun w => (s+1)*w) (show r-3+2+1=r by omega),
      congrArg (fun w => (s+1)*w) (show r-1+1=r by omega), Nat.zero_le s]
  have pos : 0 < Y.card := (Nat.mul_pos (Nat.succ_pos s) (show 0 < r-1 by omega)).trans_le n
  linarith only [z,Nat.mul_le_mul_left (s+1) b,Nat.mul_lt_mul_of_pos_left q pos]
lemma low_packing (c : PairBound G X t) (hr : 5 ≤ r) (k : CliqueCap G X (r-1))
    (sub : Y ⊆ X) (lo : ∀ v ∈ Y, deg G X v ≤ r) (i : IndepCap G Y s)
    (lim : t+2*(r+1) ≤ X.card + a) (small : s*a < r-3) :
    Y.card ≤ s*(r-1) := by
  induction s generalizing Y with
  | zero =>
    by_contra! h
    rw [zero_mul] at h
    obtain ⟨x,hx⟩ := card_pos.mp h
    have b := i {x} (singleton_subset_iff.mpr hx) (by simp)
    simp at b
  | succ s ih =>
    by_contra! h
    obtain ⟨A,sa,cl,top⟩ := max_clique G Y
    have b := low_clique_size hr i top h.le
      (fun v hv => (deg_mono G sub v).trans (lo v hv))
    have step := reduce_sparse_clique c sub lo sa cl top i lim (small.trans_le b)
    have m := ih (sdiff_subset.trans sub) (fun _ hv => lo _ (mem_sdiff.mp hv).1) step
      (by rw [Nat.succ_mul] at small; omega)
    have cap := k _ (sa.trans sub) cl
    have cnt := card_sdiff_add_card_eq_card sa
    rw [Nat.succ_mul] at h
    omega
lemma low_maximum (c : PairBound G X t) (hr : 5 ≤ r) (k : CliqueCap G X (r-1))
    (sub : Y ⊆ X) (lo : ∀ v ∈ Y, deg G X v ≤ r) (i : IndepCap G Y (s+1))
    (lim : t+2*(r+1) ≤ X.card + a) (small : (s+1)*a < r-3)
    (n : (s+1)*(r-1) ≤ Y.card) :
    ∃ A ⊆ Y, G.IsClique (A:Set V) ∧ A.card=r-1 := by
  obtain ⟨A,sa,cl,top⟩ := max_clique G Y
  have b := low_clique_size hr i top n
    (fun v hv => (deg_mono G sub v).trans (lo v hv))
  have step := reduce_sparse_clique c sub lo sa cl top i lim (small.trans_le b)
  have m := low_packing c hr k (sdiff_subset.trans sub) (fun _ hv => lo _ (mem_sdiff.mp hv).1)
    step lim (by rw [Nat.succ_mul] at small; omega)
  have cap := k _ (sa.trans sub) cl
  have cnt := card_sdiff_add_card_eq_card sa
  rw [Nat.succ_mul] at n
  exact ⟨A,sa,cl,by omega⟩
lemma single_extra (low : ∀ x ∈ X, r ≤ deg G X x)
    (p : mass G X + (X.filter fun x => deg G X x ≤ r).card ≤ X.card + r*X.card) :
    ∀ x ∈ X, deg G X x ≤ r+1 := by
  have point := fun x (hx : x ∈ X) =>
    show r+1 ≤ deg G X x + if deg G X x ≤ r then 1 else 0 by have := low _ hx; split <;> omega
  have l := (sum_eq_sum_iff_of_le point).mp (le_antisymm (sum_le_sum point) (by
    rw [sum_add_distrib,sum_const,sum_boole,smul_eq_mul,Nat.cast_id]
    unfold mass cnt at p
    linarith only [p]))
  intro x hx
  have := l _ hx
  omega
lemma four_low_gain (C : Palette G r) (hr : 14 ≤ r) (k : CliqueCap G X (r-1))
    (f : Few G X r 3) (n : X.card+1=4*r) (i : IndepCap G X 4)
    (low : ∀ v ∈ X, r ≤ deg G X v) :
    r*X.card+r+3 ≤ mass G X := by
  by_contra! cheap
  let L := X.filter (fun v => deg G X v ≤ r)
  have sub : L ⊆ X := filter_subset ..
  have lo : ∀ v ∈ L, deg G X v ≤ r := fun _ hv => (mem_filter.mp hv).2
  have c := i.pair_bound (limit_two_few C (by omega) k f)
  have cap : IndepCap G L 3 := low_subset_cap C (by omega) k f i (by omega)
  have l := low_packing (a:=1) c (by omega) k sub lo cap (by omega) (by omega)
  have e : X.card + r*X.card ≤ mass G X + L.card := low_count low
  have high := single_extra low (by change mass G X + L.card ≤ _; omega)
  obtain ⟨A,ha,cl,eq⟩ := low_maximum (a:=1) (s:=2) c (by omega) k sub lo cap
    (by omega) (by omega) (by omega)
  have top : CliqueCap G X A.card := by rw [eq]; exact k
  have red := reduce_sparse_clique (s:=3) (a:=3) c Subset.rfl high (ha.trans sub) cl top i
    (by omega) (by omega)
  have lim := three_short_limit C (by omega) k _ sdiff_subset red
  have u := card_sdiff_add_card_eq_card (ha.trans sub)
  omega
lemma three_low_gain (C : Palette G r) (hr : 13 ≤ r) (f : Few G X r 3) (c : IndepCap G X 3)
    (k : CliqueCap G X (r-1)) (n : X.card + 1 = 3*r) (low : ∀ x ∈ X, r ≤ deg G X x) :
    r*X.card+3 ≤ mass G X := by
  by_contra! cheap
  have extra : ∑ v ∈ X, sur G X r v ≤ 2 := by have := sur_sum low; omega
  obtain ⟨A,sa,cl,top⟩ := max_clique G X
  have card : A.card = r-1 := by
    have h := k A sa cl
    by_contra no
    have b := akp (r:=r-1) (by omega) c (fun Y sy a => (top _ sy a).trans (by omega))
    linarith only [b,cheap,n,hr,congrArg (fun a => a*X.card) n,
      congrArg (fun a => a*X.card) (show r-1+1=r by omega)]
  have no : ¬IndepCap G (X \ A) 2 := by
    intro i
    have u := limit_two_few C (by omega) k f _ sdiff_subset i
    have w := card_sdiff_add_card_eq_card sa
    omega
  unfold IndepCap at no
  push Not at no
  obtain ⟨I,hi,ind,z⟩ := no
  have s := c I (hi.trans sdiff_subset) ind
  have sz : I.card = 3 := by omega
  have cov := c.le_of_cover (hi.trans sdiff_subset) ind sz (B:=A)
    (fun _ hv => mem_sdiff.mpr ⟨sa hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
  rw [symm_cnt] at cov
  have bound := c.pair_bound (s:=1) (t:=r-1) (fun _ sy ci => k _ sy ci.one_clique)
  have m := (sum_le_sum_of_subset (f:=sur G X r) (hi.trans sdiff_subset)).trans extra
  have l (x : V) (hx : x ∈ I) : deg G A x ≤ 2 + sur G X r x := by
    have a := contact_max_low bound sa cl top (hi hx) extra (by omega)
    unfold sur
    omega
  have t := sum_le_sum l
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at t
  unfold cnt at cov
  omega
lemma short4_strong (C : Palette G r) (hr : 14 ≤ r) (k : CliqueCap G X (r-1))
    (f : Few G X r 3) :
    At G r X 4 (4*r-1) (r+3) 0 := by
  intro Y sy n c
  by_cases low : ∀ v ∈ Y, r ≤ deg G Y v
  · have w := four_low_gain C hr (k.mono sy) (f.mono sy) (by omega) c low
    omega
  push Not at low
  obtain ⟨x,hx,h⟩ := low
  have u (v : V) (hv : v ∈ Y) : r-1 ≤ deg G Y v := by
    have b := three_short_limit C (by omega) k _ (sdiff_subset.trans sy) (c.delete_block hv)
    have m := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at m
    omega
  have eq : (block G Y x).card = r := by rw [block_card]; have := u _ hx; omega
  have a := block_subset G hx
  have sub := (sdiff_subset (t:=block G Y x)).trans sy
  have s := card_sdiff_add_card_eq_card a
  have t := two_cost (k.mono sy) (by omega) (c.pair_bound (limit_two_few C (by omega) (k.mono sy) (f.mono sy)))
    a eq (fun v hv => u _ (a hv))
  have lo (v : V) (hv : v ∈ Y \ block G Y x) : r ≤ deg G (Y \ block G Y x) v := by
    have b := limit_two_few C (by omega) k f _ (sdiff_subset.trans sub)
      ((c.delete_block hx).delete_block hv)
    have d := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at d
    omega
  have r1 := three_low_gain C (by omega) (f.mono sub) (c.delete_block hx) (k.mono sub)
    (by omega) lo
  have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have p := congrArg (fun x => r*x) s
  rw [mul_add] at p
  omega
lemma exact5_strong (C : Palette G r) (hr : 14 ≤ r) (k : CliqueCap G X (r-1))
    (f : Few G X r 3) : At G r X 5 (5*r) (5*r) 5 :=
  at_exact_plus C (by omega) (C.limit_four (by omega) X) (three_short_limit C (by omega) k) k
    (four_exact_gain C (by omega) k) (short4_strong C hr k f)
    (by omega) (by omega) (by omega)
lemma at_short_gain (C : Palette G r) (hr : 14 ≤ r) (k : CliqueCap G X (r-1))
    (s3 : 3 ≤ s) (l : Limit G X (s+1) ((s+1)*r)) (j : Limit G X s (s*r))
    (base : At G r X (s+1) ((s+1)*r) (4*r) 12)
    (off : At G r X (s+1) ((s+1)*r-1) 0 0) :
    At G r X (s+2) ((s+2)*r-1) r 6 := by
  intro Y sy n c
  have n' : Y.card+1=s*r+2*r := by rw [add_mul] at n; omega
  by_cases low : ∀ v ∈ Y, r ≤ deg G Y v
  · by_contra! cheap
    have z := c.pair_bound (j.mono sy)
    have f := cheap_few (by omega) (k.mono sy) z low (by omega)
    have sc := low_subset_cap (s:=s+1) C (by omega) (k.mono sy) f c (by
      linarith only [n',s3,congrArg (fun w => (s+2)*w) (show 6*r-2+2=6*r by omega)])
    have l := l _ ((filter_subset ..).trans sy) sc
    rw [Nat.succ_mul] at l
    have t := low_count low
    omega
  obtain ⟨x,hx,mn⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
  have h : deg G Y x < r := by
    by_contra! u
    exact low (fun _ hv => u.trans (mn _ hv))
  have u (v : V) (hv : v ∈ Y) : r-2 ≤ deg G Y v := by
    have b := l _ (sdiff_subset.trans sy) (c.delete_block hv)
    rw [Nat.succ_mul] at b
    have m := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at m
    omega
  have a0 := block_subset G hx
  have m0 := card_sdiff_add_card_eq_card a0
  have z0 := block_card G Y x
  have p0 := congrArg (fun x => r*x) m0
  rw [mul_add] at p0
  by_cases d : deg G Y x = r-2
  · have w := base _ (sdiff_subset.trans sy)
      (by rw [Nat.succ_mul]; omega) (c.delete_block hx)
    have f := complete_floor G (deg G Y x) a0 z0 (fun v hv => mn v (a0 hv))
    rw [← z0] at f
    have e := congrArg (fun z => z*(block G Y x).card) (show deg G Y x+2 = r by omega)
    linarith only [w,f,e,p0,show (block G Y x).card+1=r by omega,hr]
  have eq : (block G Y x).card = r := by have := u _ hx; omega
  have a := block_subset G hx
  have sub := (sdiff_subset (t:=block G Y x)).trans sy
  have s := card_sdiff_add_card_eq_card a
  have t := two_cost (k.mono sy) (by omega) (c.pair_bound (j.mono sy))
    a eq (fun v hv => by have := mn _ (a hv); omega)
  have r1 := off _ sub (by rw [Nat.succ_mul]; omega) (c.delete_block hx)
  have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have p := congrArg (fun x => r*x) s
  rw [mul_add] at p
  omega
lemma Core.series (M : Core G r X a) (hr : 14 ≤ r) (hs : 5 ≤ s) (h : s < a) :
    At G r X s (s*r) (4*r) 4 ∧ At G r X s (s*r-1) r 6 := by
  induction s, hs using Nat.le_induction with
  | base => exact ⟨sharp5 M.pal (by omega) M.cl,five_short_strong M.pal hr M.cl⟩
  | succ s hs ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have l := M.strict (b:=s) (by omega)
    have j := M.strict (b:=s-1) (by omega)
    have z : s = s-1+1 := by omega
    have u : At G r X s (s*r) (4*r) 12 := by
      intro Y sy n i; have := p _ sy n i; omega
    have v : At G r X s (s*r-1) 0 0 := by
      intro Y sy n i; have := q _ sy n i; omega
    generalize s-1=t at j z
    subst s
    exact ⟨at_exact M.pal (by omega) l j M.cl p q (by omega) (by omega)
      (by rw [add_mul]; nlinarith),
      at_short_gain M.pal hr M.cl (by omega) l j u v⟩
lemma Core.tail (M : Core G r X a) (hr : 14 ≤ r) (hs : 6 ≤ s) (h : s < a) :
    At G r X s (s*r) (5*r) 18 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s by omega)
  rw [add_comm 2] at hs h ⊢
  obtain ⟨p,q⟩ := M.series (s:=t+1) hr (by omega) (by omega)
  exact at_exact M.pal (by omega) (M.strict (by omega)) (M.strict (by omega)) M.cl p q
    (by omega) (by omega) (by rw [add_mul]; nlinarith)
lemma Core.not_first (M : Core G r X a) (hr : 14 ≤ r) (hs : 7 ≤ a)
    (low : ∃ x ∈ X, deg G X x = r) : 9*r ≤ r*(r-a)+26 := by
  obtain ⟨x,hx,e⟩ := low
  have sub := block_subset G hx
  have c : IndepCap G X (a-2+2) := by rw [Nat.sub_add_cancel (by omega)]; exact M.cap
  have p := c.delete_block hx
  have sz := card_sdiff_add_card_eq_card sub
  have n := M.n
  have b := block_card G X x
  have m : (X \ block G X x).card = (a-2+1)*r := by
    have w : (a-2+1)*r+r = a*r := by rw [← add_one_mul,show a-2+1+1=a by omega]
    omega
  have bill := four_cost M.pal (by omega) M.cl (c.pair_bound (M.strict (by omega))) sub
    (by omega) (fun _ hv => M.mindeg (sub hv))
  have f := M.tail hr (by omega) (by omega) _ sdiff_subset m p
  have sl : (a-2)*r+r = (a-2+1)*r := by ring
  have t : r*(r-a) + r*a = r^2 := by
    rw [← mul_add, Nat.sub_add_cancel (by have := M.hi; omega), sq]
  have h := M.pay
  have u := congrArg (fun a => r*a) sz
  rw [mul_add] at u
  omega
lemma augment5 (M : Core G r X 6) (hr : 14 ≤ r) (low : L ⊆ W) (sub : W ⊆ X)
    (l : ∀ x ∈ L, deg G X x ≤ r+1) (w : ∀ x ∈ W, deg G X x ≤ r+2)
    (size : 10*r+3 ≤ L.card+W.card) : Augment G L W 5 := by
  by_contra no
  have cap := no_augment low no
  have ll := M.strict (b:=5) (by omega) _ (low.trans sub) cap
  have wl : W.card ≤ 6*r+1 := (card_le_card sub).trans M.n.le
  have ls : L ⊆ X := low.trans sub
  obtain ⟨I,B⟩ := find_indep_max G L
  have sz : I.card = 5 := by
    have m := cap _ B.sub B.ind
    by_contra e
    have i : IndepCap G L 4 := by
      intro J sj ij
      have := B.cap _ sj ij
      omega
    have := M.pal.cap_four (by omega) i
    omega
  have dom (x : V) (hx : x ∈ W) : 1 ≤ (Davis617.support G I x).card := by
    by_contra! h
    apply no
    refine ⟨I,B.sub,sz,B.ind,x,hx,?_⟩
    intro v hv e
    exact h.not_ge (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩)
  let f := fun x => (Davis617.support G I x).card
  have cost : (∑ x ∈ W, f x) ≤ 5*(r+2) := by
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
  have rowcount (i : V) (hi : i ∈ I) : r-3 ≤ (row G L I i).card := by
    let g := fun i => (row G L I i).card
    have t := sum_le_sum (s := I.erase i)
      (fun j hj => M.cl _ ((row_sub G L I j).trans ls) (B.row_cl (mem_of_mem_erase hj)))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hi,sz] at t
    have z := sum_erase_add I g hi
    unfold g at z
    unfold f at cost c s
    omega
  have pair : PairBound G X (4*r) := M.cap.pair_bound (M.strict (by omega))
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
lemma six_augment (M : Core G r X 6) (hr : 14 ≤ r) (low : ∀ x ∈ X, r+1 ≤ deg G X x)
    (cheap : mass G X ≤ r*X.card+8*r) :
    ∃ (I : Finset V) (v : V), I.card = 6 ∧ Base G X I ∧ v ∈ I ∧
      ∀ i ∈ I, deg G X i ≤ r+1+(if i=v then 1 else 0) := by
  let L := X.filter fun x => deg G X x ≤ r+1
  let W := X.filter fun x => deg G X x ≤ r+2
  have sub : W ⊆ X := filter_subset ..
  have ls : L ⊆ X := filter_subset ..
  have l (x : V) (hx : x ∈ L) : deg G X x ≤ r+1 := (mem_filter.mp hx).2
  have w (x : V) (hx : x ∈ W) : deg G X x ≤ r+2 := (mem_filter.mp hx).2
  have sw : L ⊆ W := fun x hx => mem_filter.mpr ⟨ls hx,(l x hx).trans (by omega)⟩
  have size : 10*r+3 ≤ L.card+W.card := by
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
  obtain ⟨J,hj,cj,ind,v,hv,out⟩ := augment5 M (by omega) sw sub l w size
  have o : v ∉ J := fun h => out _ h (.inl rfl)
  have n : (insert v J).card = 6 := by rw [card_insert_of_notMem o,cj]
  refine ⟨insert v J,v,n,⟨insert_subset_iff.mpr ⟨sub hv,hj.trans ls⟩,
    indep_insert ind (fun i hi e => out i hi (.inr e.symm)),by rw [n]; exact M.cap⟩,
    mem_insert_self ..,?_⟩
  intro i hi
  rcases mem_insert.mp hi with eq|e
  · subst i; simpa using w v hv
  · have := l _ (hj e)
    omega
lemma six_gain (M : Core G r X 6) (hr : 14 ≤ r) :
    r*X.card+8*r < mass G X := by
  by_contra! cheap
  have low (x : V) (hx : x ∈ X) : r+1 ≤ deg G X x := by
    by_contra! h
    have l := M.mindeg hx
    have m := card_sdiff_add_card_eq_card (block_subset G hx)
    have sz : (block G X x).card = r+1 := by rw [block_card]; omega
    have tail : (X \ block G X x).card = 5*r := by have := M.n; omega
    have f := four_cost M.pal (by omega) M.cl (M.cap.pair_bound (M.pal.limit_four (by omega) X))
      (block_subset G hx) sz (fun _ hv => M.mindeg (block_subset G hx hv))
    have t := exact5_strong M.pal hr M.cl (M.three_missing (by omega)) _
      sdiff_subset tail (M.cap.delete_block hx)
    have e := congrArg (fun a => r*a) m
    rw [mul_add] at e
    omega
  obtain ⟨I,v,n,b,hv,u⟩ := six_augment M hr low cheap
  have p := price_bound M.pal (by omega) M.cl (M.three_missing (by omega)) b
    (fun i => if i=v then 1 else 0) (fun _ _ => by split <;> omega) u
  simp [hv,n,M.n] at p
  omega
lemma Core.above_fourteen (M : Core G r X a) : 14 < r := by
  have h := M.above_thirteen
  by_contra! top
  have e : r=14 := by omega
  subst r
  have lo := M.lo
  have pay := M.pay
  have n := M.n
  by_cases u : a=5
  · subst a; exact no_five_core M (by decide)
  by_cases v : a=6
  · subst a; have := six_gain M (by decide); omega
  have min : ∃ x ∈ X, deg G X x = 14 := by
    by_contra! high
    have h : X.card*15 ≤ mass G X := cnt_sum G X X 15 (fun x hx => by
      have := high x hx; have := M.mindeg hx; omega)
    omega
  have := M.not_first (by decide) (by omega) min
  omega
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
lemma packing_general (c : PairBound G X t)
    (sub : Y ⊆ X) (lo : ∀ v ∈ Y, deg G X v ≤ d)
    (i : IndepCap G Y s) (k : CliqueCap G Y b)
    (lim : t+2*(d+1) ≤ X.card+a) (big : d+1+s*a ≤ 2*b) :
    Y.card ≤ s*b := by
  induction s generalizing Y with
  | zero =>
    by_contra! h
    rw [zero_mul] at h
    obtain ⟨x,hx⟩ := card_pos.mp h
    have u := i {x} (singleton_subset_iff.mpr hx) (by simp)
    simp at u
  | succ s ih =>
    by_contra! h
    obtain ⟨A,sa,cl,top⟩ := max_clique G Y
    have w : (s+1)*a < A.card := by
      by_contra! small
      have u := akp (r:=(s+1)*a+1) (by
        have : 0 < A.card := by
          obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Y.card by omega)
          have e := top {x} (singleton_subset_iff.mpr hx) (by simp)
          simpa using e
        omega) i (fun B sb cb => by simpa using (top B sb cb).trans small)
      have m : mass G Y ≤ Y.card*d := cnt_ub G Y Y _
        (fun v hv => (deg_mono G sub v).trans (lo v hv))
      have u' : (s+1)*((s+1)*a+1+d) < 2*Y.card := by
        linarith only [h,Nat.mul_le_mul_left (s+1) big]
      linarith only [u,Nat.mul_le_mul_left (s+1) m,
        Nat.mul_lt_mul_of_pos_left u' (show 0 < Y.card by omega)]
    have step := reduce_sparse_clique c sub lo sa cl top i lim w
    have m := ih (sdiff_subset.trans sub) (fun _ hv => lo _ (mem_sdiff.mp hv).1)
      step (k.mono sdiff_subset) (by rw [Nat.succ_mul] at big; omega)
    have cap := k _ sa cl
    have cnt := card_sdiff_add_card_eq_card sa
    rw [Nat.succ_mul] at h
    omega
variable {L W : Finset V} {u h : ℕ}
lemma clique_close (c : PairBound G X t)
    (sub : W ⊆ X) (lo : ∀ v ∈ W, deg G X v ≤ d)
    (sa : A ⊆ W) (cl : G.IsClique (A:Set V))
    (big : t+2*(d+1) < X.card+A.card) :
    ∃ B ⊆ W, A ⊆ B ∧ G.IsClique (B:Set V) ∧
      ∀ x ∈ W \ B, ∃ y ∈ A, ¬ G.Adj x y := by
  let B := W.filter fun x => ∀ y ∈ A, x=y ∨ G.Adj x y
  have inc : A ⊆ B := fun x hx => mem_filter.mpr ⟨sa hx,
    fun y hy => or_iff_not_imp_left.mpr fun ne => cl hx hy ne⟩
  refine ⟨B,filter_subset ..,inc,?_,?_⟩
  · intro x hx y hy ne
    obtain ⟨sx,px⟩ := mem_filter.mp (show x ∈ B from hx)
    obtain ⟨sy,py⟩ := mem_filter.mp (show y ∈ B from hy)
    by_contra no
    have xA : x ∉ A := fun e => (py _ e).elim (Ne.symm ne) (fun h => no h.symm)
    have yA : y ∉ A := fun e => (px _ e).elim ne no
    have z := common_overlap c (sub sx) (sub sy) ne no (sa.trans sub)
      (fun v hv => (px v hv).resolve_left (by rintro rfl; exact xA hv))
      (fun v hv => (py v hv).resolve_left (by rintro rfl; exact yA hv))
    have := lo _ sx
    have := lo _ sy
    omega
  · intro x hx
    obtain ⟨sx,ex⟩ := mem_sdiff.mp hx
    by_contra! all
    exact ex (mem_filter.mpr ⟨sx,fun y hy => Or.inr (all y hy)⟩)
def MixedCap (G : SimpleGraph V) (L W : Finset V) (h t : ℕ) : Prop :=
  ∀ I ⊆ W, G.IsIndepSet (I : Set V) → (I \ L).card ≤ h → I.card ≤ t
lemma mixed_peel (c : PairBound G X t) (lim : t+2*(d+1) ≤ X.card+a)
    (sl : L ⊆ W) (sub : W ⊆ X) (lo : ∀ v ∈ L, deg G X v ≤ d)
    (wide : ∀ v ∈ W, deg G X v ≤ d+u)
    (sa : A ⊆ L) (cl : G.IsClique (A:Set V)) (inc : A ⊆ B)
    (clos : ∀ x ∈ W \ B, ∃ y ∈ A, ¬ G.Adj x y)
    (m : MixedCap G L W h (s+1)) (size : (s+1)*a+h*u < A.card) :
    MixedCap G (L \ B) (W \ B) h s := by
  intro I hi ind le
  have out : (I \ L).card ≤ h :=
    (card_le_card (sdiff_subset_sdiff_right I sdiff_subset)).trans le
  have sb : I ⊆ W := hi.trans sdiff_subset
  have p := m I sb ind out
  by_contra! large
  have cover (y : V) (hy : y ∈ A) : 1 ≤ deg G I y := by
    have e : y ∉ I := fun q => (mem_sdiff.mp (hi q)).2 (inc hy)
    have ex : ∃ z ∈ I, G.Adj y z := by
      by_contra! no
      have eq : insert y I \ L = I \ L := by
        ext v
        simp only [mem_sdiff,mem_insert]
        exact ⟨fun z => ⟨z.1.resolve_left (by rintro rfl; exact z.2 (sa hy)),z.2⟩,
          fun z => ⟨Or.inr z.1,z.2⟩⟩
      have w := m _ (insert_subset_iff.mpr ⟨sl (sa hy),sb⟩) (indep_insert ind no)
        (by rw [eq]; exact out)
      rw [card_insert_of_notMem e] at w
      omega
    obtain ⟨z,hz,v⟩ := ex
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,v⟩⟩
  have bound (x : V) (hx : x ∈ I) :
      deg G A x ≤ a + if x ∈ I \ L then u else 0 := by
    obtain ⟨y,hy,no⟩ := clos x (hi hx)
    have q := sparse_contacts c (sa.trans (sl.trans sub)) cl (sub (sb hx)) hy
      (fun v => (mem_sdiff.mp (hi hx)).2 (inc v)) no
    have j := lo y (sa hy)
    have w := wide x (sb hx)
    simp only [mem_sdiff,hx,true_and]
    split
    · omega
    · rename_i l
      have := lo x (by simpa using l)
      omega
  have e : A.card ≤ cnt G A I := by simpa using cnt_sum G A I 1 cover
  rw [symm_cnt] at e
  have z := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sdiff_subset,sum_const,smul_eq_mul] at z
  unfold cnt at e
  rw [show I.card=s+1 by omega] at z
  have := Nat.mul_le_mul_right u out
  omega
lemma mixed_packing {q z v : ℕ} (c : PairBound G X t)
    (lim : t+2*(d+1) ≤ X.card+a) (k : CliqueCap G X b)
    (tail : Limit G X q v)
    (sl : L ⊆ W) (sub : W ⊆ X) (lo : ∀ x ∈ L, deg G X x ≤ d)
    (wide : ∀ x ∈ W, deg G X x ≤ d+u)
    (sc : IndepCap G L s) (m : MixedCap G L W (q+1) (s+q))
    (n : s*b ≤ L.card+z)
    (arith : ∀ j : ℕ, 1 ≤ j → j ≤ s → ∃ e : ℕ,
      d+1+j*a ≤ 2*e ∧ a+2*u ≤ e ∧ (j+q)*a+(q+1)*u ≤ e ∧ j*e+z < j*b) :
    W.card ≤ s*b+v := by
  induction s generalizing L W with
  | zero =>
    simp only [zero_mul,zero_add] at m ⊢
    apply tail W sub
    intro I hi ind
    by_contra! big
    obtain ⟨J,hj,sj⟩ := I.exists_subset_card_eq (show q+1 ≤ I.card from big)
    have l := m _ (hj.trans hi) (fun x hx y hy ne => ind (hj hx) (hj hy) ne)
      ((card_le_card sdiff_subset).trans sj.le)
    omega
  | succ s ih =>
    obtain ⟨e,cap,size,large,z1⟩ := arith (s+1) (by omega) le_rfl
    obtain ⟨A,sa,cl,top⟩ := max_clique G L
    have big : e < A.card := by
      by_contra! small
      have h := packing_general c (sl.trans sub) lo sc
        (fun B sb cb => (top B sb cb).trans small) lim cap
      omega
    obtain ⟨B,sb,inc,cls,clos⟩ :=
      clique_close c sub wide (sa.trans sl) cl (by omega)
    have le := k B (sb.trans sub) cls
    have bnd : (s+1)*a < A.card := by
      rw [add_mul (s+1)] at large
      omega
    have next := (reduce_sparse_clique c (sl.trans sub) lo sa cl top sc lim bnd).mono
      (sdiff_subset_sdiff_right L inc)
    rw [show s+1+q=s+q+1 by omega] at m large
    have mc := mixed_peel c lim sl sub lo wide sa cl inc clos m (large.trans_lt big)
    have card : L.card ≤ (L \ B).card+B.card := card_le_card_sdiff_add_card
    rw [Nat.succ_mul] at n ⊢
    have res := ih (sdiff_subset_sdiff_left B sl) (sdiff_subset.trans sub)
      (fun _ hx => lo _ (mem_sdiff.mp hx).1)
      (fun _ hx => wide _ (mem_sdiff.mp hx).1) next mc (by omega)
      (fun j hj lt => arith j hj (by omega))
    have eq := card_sdiff_add_card_eq_card sb
    omega
lemma short4_again (C : Palette G r) (hr : 15 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 4 (4*r-1) r 6 := by
  intro Y sy n c
  by_cases low : ∀ v ∈ Y, r ≤ deg G Y v
  · by_contra! cheap
    have f := cheap_few (by omega) (k.mono sy)
      (c.pair_bound (limit_two_short C (by omega) (k.mono sy))) low (by omega)
    have q := four_low_gain C (by omega) (k.mono sy) f (by omega) c low
    omega
  push Not at low
  obtain ⟨x,hx,h⟩ := low
  have u (v : V) (hv : v ∈ Y) : r-1 ≤ deg G Y v := by
    have b := three_short_limit C (by omega) k _ (sdiff_subset.trans sy) (c.delete_block hv)
    have m := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at m
    omega
  have eq : (block G Y x).card = r := by rw [block_card]; have := u _ hx; omega
  have a := block_subset G hx
  have sub := (sdiff_subset (t:=block G Y x)).trans sy
  have s := card_sdiff_add_card_eq_card a
  have t := two_cost (k.mono sy) (by omega) (c.pair_bound (limit_two_short C (by omega) (k.mono sy)))
    a eq (fun v hv => u _ (a hv))
  have r1 := short_three_lower C (by omega) (c.delete_block hx) (k.mono sub) (by omega)
  have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have p := congrArg (fun x => r*x) s
  rw [mul_add] at p
  omega
lemma layer_count (lo : ∀ x ∈ X, d ≤ deg G X x) :
    (d+2)*X.card ≤ mass G X + (X.filter fun x => deg G X x ≤ d).card +
      (X.filter fun x => deg G X x ≤ d+1).card := by
  have point := sum_le_sum (s:=X) (fun x hx => show d+2 ≤ deg G X x +
      (if deg G X x ≤ d then 1 else 0) + if deg G X x ≤ d+1 then 1 else 0 by
    have := lo x hx; split_ifs <;> omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,
    Nat.cast_id,Nat.cast_id,mul_comm] at point
  exact point
lemma five_low_strong (C : Palette G r) (hr : 15 ≤ r) (k : CliqueCap G X (r-1))
    (f : Few G X r 3) (n : X.card=5*r-1) (c : IndepCap G X 5)
    (low : ∀ x ∈ X, r ≤ deg G X x) :
    r*X.card+r+6 ≤ mass G X := by
  by_contra! cheap
  let L := X.filter (fun v => deg G X v ≤ r)
  let W := X.filter (fun v => deg G X v ≤ r+1)
  have sub : W ⊆ X := filter_subset ..
  have lo : ∀ v ∈ L, deg G X v ≤ r := fun _ hv => (mem_filter.mp hv).2
  have hi : ∀ v ∈ W, deg G X v ≤ r+1 := fun _ hv => (mem_filter.mp hv).2
  have sl : L ⊆ W := fun v hv =>
    mem_filter.mpr ⟨(mem_filter.mp hv).1,(lo v hv).trans (by omega)⟩
  have z := c.pair_bound (three_short_limit C (by omega) k)
  have sc : IndepCap G L 4 := low_subset_cap (s:=4) C (by omega) k f c (by omega)
  have l := low_packing (a:=2) z (by omega) k (sl.trans sub) lo sc (by omega) (by omega)
  have t : X.card+r*X.card ≤ mass G X + L.card := low_count low
  have p : (r+2)*X.card ≤ mass G X+L.card+W.card := layer_count low
  rw [add_mul] at p
  have tail : Limit G X 1 (r-1) := fun A ha i => k _ ha i.one_clique
  have w := mixed_packing (a:=2) (z:=2) z (by omega) k tail sl sub lo hi sc
    (fun _ s i _ => c _ (s.trans sub) i) (by omega) (by
      intro j sj lj
      interval_cases j
      · exact ⟨r-4,by omega⟩
      all_goals exact ⟨r-3,by omega⟩)
  omega
lemma short5_again (C : Palette G r) (hr : 15 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 5 (5*r-1) (r+6) 0 := by
  intro Y sy n c
  by_cases low : ∀ v ∈ Y, r ≤ deg G Y v
  · have z := c.pair_bound (three_short_limit C (by omega) (k.mono sy))
    by_cases f : Few G Y r 3
    · have p := five_low_strong C hr (k.mono sy) f n c low
      omega
    unfold Few at f
    push Not at f
    obtain ⟨A,ha,rA,bad⟩ := f
    have i : IndepCap G (Y \ A) 4 := by
      intro I hi ind
      by_contra! big
      have sub : I ⊆ Y := hi.trans sdiff_subset
      have le := c _ sub ind
      have cov := c.le_of_cover sub ind (by omega : I.card = 5)
        (B := A) (fun _ hv => mem_sdiff.mpr ⟨ha hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
      rw [symm_cnt] at cov
      have u := two_gaps_upper C ha rA bad hi
      omega
    have m := card_sdiff_add_card_eq_card ha
    have t := two_cost (k.mono sy) (by omega) z ha rA
      (fun v hv => by have := low _ (ha hv); omega)
    have w : (r-1)*A.card + A.card = r*A.card := by
      rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
    have p := congrArg (fun x => r*x) m
    rw [mul_add] at p
    have r1 := short4_again C (by omega) k _ (sdiff_subset.trans sy) (by omega) i
    omega
  obtain ⟨x,hx,mn⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
  have h : deg G Y x < r := by
    by_contra! u
    exact low (fun _ hv => u.trans (mn _ hv))
  have u (v : V) (hv : v ∈ Y) : r-2 ≤ deg G Y v := by
    have b := C.limit_four (by omega) X _ (sdiff_subset.trans sy) (c.delete_block hv)
    have m := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at m
    omega
  have a0 := block_subset G hx
  have m0 := card_sdiff_add_card_eq_card a0
  have z0 := block_card G Y x
  have p0 := congrArg (fun x => r*x) m0
  rw [mul_add] at p0
  by_cases d : deg G Y x = r-2
  · have w := four_exact_gain C (by omega) k _ (sdiff_subset.trans sy)
      (by omega) (c.delete_block hx)
    have f := complete_floor G (deg G Y x) a0 z0 (fun v hv => mn v (a0 hv))
    rw [← z0] at f
    have e := congrArg (fun z => z*(block G Y x).card) (show deg G Y x+2 = r by omega)
    linarith only [w,f,e,p0,show (block G Y x).card+1=r by omega,hr]
  have eq : (block G Y x).card = r := by have := u _ hx; omega
  have a := block_subset G hx
  have sub := (sdiff_subset (t:=block G Y x)).trans sy
  have s := card_sdiff_add_card_eq_card a
  have t := two_cost (k.mono sy) (by omega) (c.pair_bound (three_short_limit C (by omega) (k.mono sy)))
    a eq (fun v hv => by have := mn _ (a hv); omega)
  have r1 := short4_again C (by omega) k _ sub (by omega) (c.delete_block hx)
  have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have p := congrArg (fun x => r*x) s
  rw [mul_add] at p
  omega
lemma exact6_again (C : Palette G r) (hr : 15 ≤ r) (k : CliqueCap G X (r-1))
    (j : Limit G X 5 (5*r)) : At G r X 6 (6*r) (5*r) 6 :=
  at_exact C (by omega) j (C.limit_four (by omega) X) k
    (sharp5 C (by omega) k) (short5_again C hr k)
    (by omega) (by omega) (by omega)
lemma no_seven_15 (M : Core G 15 X 7) : False := by
  have n := M.n
  have pay := M.pay
  have lo (x : V) (hx : x ∈ X) : 16 ≤ deg G X x := by
    by_contra! h
    have l := M.mindeg hx
    have m := card_sdiff_add_card_eq_card (block_subset G hx)
    have sz : (block G X x).card = 16 := by rw [block_card]; omega
    have tail : (X \ block G X x).card = 6*15 := by omega
    have f := four_cost M.pal (by decide) M.cl
      (M.cap.pair_bound (M.strict (b:=5) (by omega)))
      (block_subset G hx) sz (fun _ hv => M.mindeg (block_subset G hx hv))
    have t := exact6_again M.pal (by decide) M.cl (M.strict (by decide)) _
      sdiff_subset tail (M.cap.delete_block hx)
    omega
  have f := few_near_regular M rfl lo (by omega)
  obtain ⟨I,sz,B,u⟩ := cheap_base M 16 lo (by omega)
  have b := price_bound M.pal (by decide) M.cl f B (fun _ => 0) (by simp) u
  simp [n,sz] at b
lemma Core.six_15 (M : Core G 15 X a) : a=6 := by
  have lo := M.lo
  have pay := M.pay
  have n := M.n
  by_cases u : a=5
  · subst a; exact (no_five_core M (by decide)).elim
  by_cases v : a=7
  · subst a; exact (no_seven_15 M).elim
  by_contra h
  have min : ∃ x ∈ X, deg G X x = 15 := by
    by_contra! high
    have w : X.card*16 ≤ mass G X := cnt_sum G X X 16 (fun x hx => by
      have := high x hx; have := M.mindeg hx; omega)
    omega
  have := M.not_first (by decide) (by omega) min
  omega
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
lemma Economy.min_one (C : Economy G X I d u) (p : PairBound G X t)
    (large : 2*(d+1)+t < X.card) : (∑ x ∈ I, zeron (sur G X d x)) ≤ 1 := by
  unfold zeron
  rw [sum_boole,Nat.cast_id]
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨ix,ex⟩ := mem_filter.mp hx
  obtain ⟨iy,ey⟩ := mem_filter.mp hy
  by_contra ne
  have z := pair_overlap p (C.sub ix) (C.sub iy) ne (C.ind ix iy ne)
  unfold sur at ex ey
  omega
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
def checkLine (D : Window) (L : Rate) (b e T U cap : ℕ) : Bool :=
  every (incident D b e + 1) fun k =>
  every (k+1) fun m =>
  every (m+1) fun h =>
  every (h+1) fun z =>
    let v : Entry := ⟨e,b,z,h,m,k⟩
    if v.legal D.r T U then decide (profit D L v T U ≤ cap) else true
lemma checkLine_ok {L : Rate} (v : Entry) (ok : checkLine D L v.b v.e T U n = true)
    (legal : v.legal D.r T U) (limit : v.k ≤ incident D v.b v.e) :
    profit D L v T U ≤ n := by
  have pk := every_spec ok (Nat.lt_succ_of_le limit)
  have pm := every_spec pk (Nat.lt_succ_of_le legal.2.2.1)
  have ph := every_spec pm (Nat.lt_succ_of_le legal.2.1)
  have pz := every_spec ph (Nat.lt_succ_of_le legal.1)
  change (if v.legal D.r T U then decide (profit D L v T U ≤ n) else true) = true at pz
  rw [if_pos legal] at pz
  exact of_decide_eq_true pz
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
    (legal : v.legal D.r T U) (limit : v.k ≤ incident D v.b v.e) :
    profit D c.L v T U ≤ value D g c v.b v.e T U := by
  have trivial := plain_ok (L:=c.L) v legal limit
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
lemma aggregate (H : Feasible D I R B p) (ok : checkChart D g c = true) :
    c.L.gain * ((∑ i ∈ I, (R i).m)+(∑ i ∈ I, (R i).k)) +
      c.L.small * (∑ i ∈ I, (R i).h) ≤
    (∑ i ∈ I, value D g c (R i).b (R i).e (twoLimit (R i).b B p) (threeLimit D.r B)) +
      c.L.slots * (∑ i ∈ I, (R i).k) + c.L.cost * (∑ i ∈ I, (R i).need D B p) := by
  have w := sum_le_sum (s:=I) (fun i hi =>
    Nat.sub_le_iff_le_add.mp (chart_ok (R i) ok (H.valid i hi) (H.slots i hi)))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at w
  simp only [sum_add_distrib,← mul_sum] at w
  unfold Entry.need
  linarith only [w]
lemma wins_false (H : Feasible D I R B p) (rep : Represents l I R)
    (ok : checkChart D g c = true) (win : wins D g l c = true) : False := by
  unfold wins bsum psum at win
  dsimp only at win
  rw [rep (fun b _ => b),H.total,rep (fun b _ => posPart b),H.pos,
    rep (incident D),rep (zerosAt D),rep (prepaid D),rep] at win
  have z := of_decide_eq_true win
  obtain ⟨_,_,h,m,k⟩ := H.counts
  have cst := H.cost
  rw [sum_add_distrib] at cst
  have a := Nat.mul_le_mul_left c.L.gain (Nat.sub_le_iff_le_add.mpr m)
  have b := Nat.mul_le_mul_left c.L.small (Nat.sub_le_iff_le_add.mpr h)
  have d := Nat.mul_le_mul_left c.L.cost (show (∑ i ∈ I, (R i).need D B p) ≤
    D.S - ∑ i ∈ I, prepaid D (R i).b (R i).e by omega)
  linarith only [a,b,z,d,Nat.mul_le_mul_left c.L.slots k,aggregate H ok]
lemma checkProfile_false (H : Feasible D I R B p) (rep : Represents l I R)
    (checked : charts.all (checkChart D g) = true)
    (test : checkProfile D g charts l = true) : False := by
  unfold checkProfile at test
  dsimp only at test
  rw [if_pos (Feasible_sums H rep)] at test
  obtain ⟨c,hc,w⟩ := List.any_eq_true.mp test
  exact wins_false H rep (List.all_eq_true.mp checked _ hc) w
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
lemma walk_false (H : Feasible D I R B p) (checked : charts.all (checkChart D g) = true)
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
def allProfiles (D : Window) (g : Grid) (charts : List Chart) :=
  walk D g charts D.s (bBudget D) (eBudget D) 0 []
theorem eliminate (valid : D.u < D.r-1)
    (checked : charts.all (checkChart D g) = true)
    (test : allProfiles D g charts = true)
    (H : Feasible D I R B p) : False :=
  walk_false H checked I Subset.rfl H.size (bounds H valid).1 (bounds H valid).2
    (fun _ _ => Nat.zero_le _) (fun f => by simp [gather]) test
def dsix : Window := ⟨15,6,3,2,11,7,44,6⟩
def gsix : Grid := ⟨7,5,6,2⟩
def csix_0 : Chart := ⟨⟨12,9,5,3⟩, 0x3b000000d02dc000008c00000000000000000000000000000000117000003b0d6300cd2d0a1228801d85c1384b00000000000000050800001173d4e23b0d3300bb2b89e228801d85c12444094210780000000000000000000000000000000000000000000005c124440942107803004010000000117000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8791d84a11c44090210780000000000000000000000000000000000000000000004a11c4409021078010040100000000000000000000000a6264001f8741a84a11c44090210780100401⟩
def csix_1 : Chart := ⟨⟨1,3,1,2⟩, 0x68000001600000034000000000000000000000000000000000000000000000000001100000034000000900009000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def csix_2 : Chart := ⟨⟨1,1,1,0⟩, 0xf00000000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def sixPrices : List Chart := [csix_0, csix_1, csix_2]
def dfive : Window := ⟨15,5,3,0,11,5,8,5⟩
def gfive : Grid := ⟨4,3,6,2⟩
def cfive_0 : Chart := ⟨⟨2,0,0,1⟩, 0x5c100240500000000090140100000000000000004009014000000002405004000380901401⟩
def fivePrices : List Chart := [cfive_0]
def dfour : Window := ⟨15,4,2,3,14,4,68,4⟩
def gfour : Grid := ⟨5,4,6,2⟩
def cfour_0 : Chart := ⟨⟨7,1,4,1⟩, 0x12846100390d8330c02d0801e0741b0400f0380d000000000000000000000000000000000000000007c1e0741a0380d0300c00401004010004c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4330c02d07c1d0701b03c0e0340c00000000000000000000000000000000000000000741c06c1a0380d0300c004010040100000000000003b0d8000002d0a8000001c06c1a0000d0300c0000000000⟩
def cfour_1 : Chart := ⟨⟨12,5,8,1⟩, 0x17c00000000000000000000000800000000000000000000000000000000000000000000000000000000210801f00001004010000000000000000000000000000000003b0000000021080000000100401⟩
def cfour_2 : Chart := ⟨⟨4,0,4,1⟩, 0x6c00000000480000000024090000000000000000000000000068000000004400000000000000000000000000001405014000000000000000000000000000000000000000000000000000000000000000000100401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000340000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000⟩
def fourPrices : List Chart := [cfour_0, cfour_1, cfour_2]
def dshort : Window := ⟨15,4,1,3,15,3,90,1⟩
def gshort : Grid := ⟨5,3,6,2⟩
def cshort_0 : Chart := ⟨⟨7,0,4,1⟩, 0xf438000000bc2b09c000701b064150380d0300b00000000000000000000000000000000000000000701b060000300b02c0b00401004010003c0000000000000000000000000000000000000000000000000000000000000000000000000000bc2b09c200701a064150340c02c0b000000000000000000000000000000000000000006819060150300b02c0b00401004010000000000000310000000026088000001805c150000b02c0b0000000000⟩
def cshort_1 : Chart := ⟨⟨10,1,1,1⟩, 0xf43c0000007c1e0741c0100300801000000000000000000000005a000000003c0ec000001e0741c0000300801⟩
def cshort_2 : Chart := ⟨⟨6,0,6,1⟩, 0x74000000004c0000000034000000001c000000000000000000000000000000000000000000000000000000000000000000000000004010000000000000000000000000000000000000000000000000000000000000000000000000000000004c000000000000000000000701c070000000000000000000000000000000000000000000000000000000000000000100401000000000000000000000000000000000000000000000000000000000000⟩
def shortPrices : List Chart := [cshort_0, cshort_1, cshort_2]
theorem sixCheck : sixPrices.all (checkChart dsix gsix) = true := by decide +kernel
theorem sixRows : allProfiles dsix gsix sixPrices = true := by decide +kernel
theorem sixElim (H : Feasible dsix I R B p) : False :=
  eliminate (by decide) sixCheck sixRows H
theorem fiveCheck : fivePrices.all (checkChart dfive gfive) = true := by decide +kernel
theorem fiveRows : allProfiles dfive gfive fivePrices = true := by decide +kernel
theorem fiveElim (H : Feasible dfive I R B p) : False :=
  eliminate (by decide) fiveCheck fiveRows H
theorem fourCheck : fourPrices.all (checkChart dfour gfour) = true := by decide +kernel
theorem fourRows : allProfiles dfour gfour fourPrices = true := by decide +kernel
theorem fourElim (H : Feasible dfour I R B p) : False :=
  eliminate (by decide) fourCheck fourRows H
theorem shortCheck : shortPrices.all (checkChart dshort gshort) = true := by decide +kernel
theorem shortRows : allProfiles dshort gshort shortPrices = true := by decide +kernel
theorem shortElim (H : Feasible dshort I R B p) : False :=
  eliminate (by decide) shortCheck shortRows H
end Certificate
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
variable {u v w h : ℕ} {D : Window}
lemma realize_rows (D : Window) (C : Palette G D.r) (k : CliqueCap G X (D.r-1))
    (f : Few G X D.r 3) (hr : 4 ≤ D.r) (low : ∀ v ∈ X, d ≤ deg G X v)
    (i : IndepCap G X (s+1)) (pair : PairBound G X t)
    (size : X.card = D.s*(D.r-1)+D.h) (cost : mass G X ≤ d*X.card+D.S)
    (degeq : d+2 = D.r+D.c) (joint : D.w+t+2*(d+1) ≤ X.card+(D.r-1))
    (small : 2*(d+D.u+1)+2 < 3*D.r)
    (cap : s+1=D.s)
    (minCase : D.s ≤ D.low ∨ 2*(d+1)+t < X.card ∧ 1 ≤ D.low)
    (avail : ¬IndepCap G (X.filter fun x => deg G X x ≤ d+D.u) s) :
    ∃ (I : Finset V) (R : V → Entry) (B p : ℕ), Feasible D I R B p := by
  obtain ⟨I,n,ec⟩ := econ_exists low i avail
  obtain ⟨F,pick⟩ := pick_rows ec.toBase
  have sel : Selection G X I F D.r := ⟨ec.toBase,pick,C,k,f,hr⟩
  have H : Realizes D G X I F d t := by
    refine ⟨sel,ec,pair,degeq,joint,small,n.trans cap,?_,size,cost⟩
    rcases minCase with e|⟨j,l⟩
    · exact (minCount_simple ..).trans ((n.trans cap).le.trans e)
    exact (ec.min_one pair j).trans l
  exact ⟨_,_,_,_,H.feasible⟩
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
lemma upper_remove (L : Finset V) (sub : L ⊆ X)
    (high : ∀ x ∈ X \ L, d ≤ deg G X x) :
    mass G L + (2*d+1)*(X \ L).card ≤ mass G X + (X \ L).card^2 := by
  have a := part_cnt G (show X \ L ⊆ X from sdiff_subset)
  rw [Finset.sdiff_sdiff_eq_self sub] at a
  have m := mass_upper G (X \ L)
  have c := cnt_sum G (X \ L) X d high
  linarith only [m,c,a]
lemma low_clique_of_joint (p : PairBound G X t) (large : 2*(d+1)+t < X.card) :
    G.IsClique (↑(X.filter fun x => deg G X x ≤ d):Set V) := by
  intro x hx y hy ne
  obtain ⟨sx,ux⟩ := mem_filter.mp hx
  obtain ⟨sy,uy⟩ := mem_filter.mp hy
  by_contra no
  have := pair_overlap p sx sy ne no
  omega
lemma lower_from_cap (i : IndepCap G Y (s+1)) (L : Limit G X s u) (sub : Y ⊆ X)
    (n : u+d+1 ≤ Y.card) (x : V) (hx : x ∈ Y) : d ≤ deg G Y x := by
  have a := L _ (sdiff_subset.trans sub) (i.delete_block hx)
  have c := card_sdiff_add_card_eq_card (block_subset G hx)
  rw [block_card] at c
  omega
lemma no_low_three (Y : Finset V) (sub : Y ⊆ X)
    (L : Limit G X 2 28) (high : ∀ x ∈ X \ Y, d ≤ deg G X x)
    (h : mass G X + (X \ Y).card^2 < (2*d+1)*(X \ Y).card + Y.card*(Y.card-29)) :
    ¬IndepCap G Y 3 := by
  intro i
  have lo (v : V) (hv : v ∈ Y) : Y.card-29 ≤ deg G Y v := by
    have a := L _ (sdiff_subset.trans sub) (i.delete_block hv)
    have c := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at c
    omega
  have c : Y.card*(Y.card-29) ≤ mass G Y := cnt_sum G Y Y _ lo
  have := upper_remove Y sub high
  omega
lemma short_list (lo : ∀ x ∈ X, 14 ≤ deg G X x) (k : CliqueCap G X 14)
    (p : PairBound G X 28) (n : X.card=59) (cost : mass G X ≤ 15*X.card+31) :
    (X \ X.filter (fun v => deg G X v ≤ 17)).card ≤ 15 := by
  let L := X.filter (fun v => deg G X v ≤ 17)
  let A := X.filter (fun v => deg G X v ≤ 14)
  have sa : A ⊆ X := filter_subset ..
  have sl : L ⊆ X := filter_subset ..
  have cl := low_clique_of_joint (d:=14) p (by omega)
  have r : A.card ≤ 14 := k A sa cl
  have u (x : V) (hx : x ∈ X) :
      15 + (if x ∈ X \ L then 3 else 0) ≤ deg G X x + if x ∈ A then 1 else 0 := by
    have := lo _ hx
    simp only [mem_sdiff,A,L,mem_filter,hx,true_and]
    split_ifs <;> omega
  have a := sum_le_sum u
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr sa,inter_eq_right.mpr sdiff_subset,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at a
  change (X \ L).card ≤ _
  unfold mass cnt at cost
  omega
lemma four_avail (L : Limit G X 2 28) (L3 : Limit G X 3 44)
    (lo : ∀ x ∈ X, 15 ≤ deg G X x) (n : X.card=60)
    (cost : mass G X ≤ 15*X.card+68) :
    ¬IndepCap G (X.filter fun x => deg G X x ≤ 18) 3 := by
  let W := X.filter fun x => deg G X x ≤ 18
  have sub : W ⊆ X := filter_subset ..
  have hi (x : V) (hx : x ∈ X \ W) : 19 ≤ deg G X x := by
    obtain ⟨sx,no⟩ := mem_sdiff.mp hx
    exact Nat.lt_of_not_ge (fun l => no (mem_filter.mpr ⟨sx,l⟩))
  intro i
  have m := card_sdiff_add_card_eq_card sub
  have l : 4*(X \ W).card+15*X.card ≤ mass G X := layers lo 3
  have y : W.card ≤ 44 := L3 W sub i
  refine no_low_three W sub L hi ?_ i
  have a : (X \ W).card = 16 ∨ (X \ W).card = 17 := by omega
  rcases a with p|p
  · rw [p,show W.card=44 by omega]; omega
  · rw [p,show W.card=43 by omega]; omega
lemma short_avail (L : Limit G X 2 28) (L3 : Limit G X 3 44)
    (lo : ∀ x ∈ X, 14 ≤ deg G X x) (k : CliqueCap G X 14)
    (p : PairBound G X 28) (n : X.card=59) (cost : mass G X ≤ 15*X.card+31) :
    ¬IndepCap G (X.filter fun x => deg G X x ≤ 17) 3 := by
  let W := X.filter fun x => deg G X x ≤ 17
  have sub : W ⊆ X := filter_subset ..
  have hi (x : V) (hx : x ∈ X \ W) : 18 ≤ deg G X x := by
    obtain ⟨sx,no⟩ := mem_sdiff.mp hx
    exact Nat.lt_of_not_ge (fun l => no (mem_filter.mpr ⟨sx,l⟩))
  intro i
  have m := card_sdiff_add_card_eq_card sub
  have l : (X \ W).card ≤ 15 := short_list lo k p n cost
  have y : W.card ≤ 44 := L3 W sub i
  refine no_low_three W sub L hi ?_ i
  rw [show (X \ W).card=15 by omega,show W.card=44 by omega]; omega
def EmptyWindow (V : Type) (D : Window) : Prop :=
  ∀ (I : Finset V) (R : V → Entry) (B p : ℕ), ¬Feasible D I R B p
lemma EmptyWindow.refute {D : Window} (h : EmptyWindow V D)
    (ex : ∃ (I : Finset V) (R : V → Entry) (B p : ℕ), Feasible D I R B p) : False := by
  obtain ⟨I,R,B,p,f⟩ := ex
  exact h _ _ _ _ f
lemma four_15 (C : Palette G 15) (k : CliqueCap G X 14)
    (f : Few G X 15 3)
    (s : EmptyWindow V ⟨15,4,2,3,14,4,68,4⟩)
    (q : EmptyWindow V ⟨15,4,1,3,15,3,90,1⟩) :
    At G 15 X 4 60 69 0 ∧ At G 15 X 4 59 32 0 := by
  have L : Limit G X 2 28 := limit_two_few C (by decide) k f
  have T : Limit G X 3 44 := three_short_limit C (by decide) k
  constructor
  · intro Y sy n i
    by_contra! cheap
    have lo := lower_from_cap (d:=15) i T sy (by omega)
    have p := i.pair_bound (L.mono sy)
    have av := four_avail (L.mono sy) (T.mono sy) lo n (by omega)
    apply s.refute
    exact realize_rows _ C (k.mono sy) (f.mono sy) (by decide) lo i p
      n (by exact (show mass G Y ≤ 15*Y.card+68 by omega)) (by decide)
      (by simp [n]) (by decide) rfl (Or.inl (by decide)) av
  · intro Y sy n i
    by_contra! cheap
    have lo := lower_from_cap (d:=14) i T sy (by omega)
    have p := i.pair_bound (L.mono sy)
    have av := short_avail (L.mono sy) (T.mono sy) lo (k.mono sy) p n (by omega)
    apply q.refute
    exact realize_rows _ C (k.mono sy) (f.mono sy) (by decide) lo i p
      n (by exact (show mass G Y ≤ 14*Y.card+90 by omega)) (by decide)
      (by simp [n]) (by decide) rfl (Or.inr ⟨by omega,by decide⟩) av
lemma five_15 (C : Palette G 15) (k : CliqueCap G X 14)
    (f : Few G X 15 3)
    (base : At G 15 X 4 60 69 0) (off : At G 15 X 4 59 32 0)
    (j : EmptyWindow V ⟨15,5,3,0,11,5,8,5⟩) : At G 15 X 5 75 84 0 := by
  intro Y sy n i
  by_contra! cheap
  have l := C.limit_four (by decide) X
  have r := three_short_limit C (by decide) k
  have p : PairBound G Y 44 := i.pair_bound (r.mono sy)
  have lo (x : V) (hx : x ∈ Y) : 16 ≤ deg G Y x := by
    obtain ⟨v,hv,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
    have a := block_subset G hv
    have sub := (sdiff_subset (t:=block G Y v)).trans sy
    have m := card_sdiff_add_card_eq_card a
    have b := block_card G Y v
    have c := i.delete_block hv
    have g := lower_from_cap (d:=14) i l sy (by omega) v hv
    have y := low _ hx
    by_contra! small
    rcases (show deg G Y v=14 ∨ deg G Y v=15 by omega) with e|e
    · have cost := two_cost (r:=15) (k.mono sy) (by decide) p a (by omega)
        (fun v' hv' => by have := low _ (a hv'); omega)
      have t := base _ sub (by omega) c
      omega
    have cost := four_cost C (by decide) (k.mono sy) p a (by omega)
      (fun v' hv' => by have := low _ (a hv'); omega)
    have t := off _ sub (by omega) c
    omega
  apply j.refute
  refine realize_rows _ C (k.mono sy) (f.mono sy) (by decide) lo i p
    n (by exact (show mass G Y ≤ 16*Y.card+8 by omega)) (by decide)
    (by simp [n]) (by decide) rfl (Or.inl (by decide)) ?_
  intro cap
  have q := l _ ((filter_subset ..).trans sy) cap
  have y := layers lo 0
  rw [card_sdiff_of_subset (filter_subset ..)] at y
  change (Y.filter fun x => deg G Y x ≤ 16+0).card ≤ 60 at q
  omega
lemma six_15 (M : Core G 15 X 6) (f : Few G X 15 3)
    (base : At G 15 X 5 75 84 0)
    (j : EmptyWindow V ⟨15,6,3,2,11,7,44,6⟩) : False := by
  have n : X.card=91 := M.n
  have pay := M.pay
  have p : PairBound G X 60 := M.cap.pair_bound (M.strict (b:=4) (by decide))
  have lo (x : V) (hx : x ∈ X) : 16 ≤ deg G X x := by
    by_contra! small
    have g := M.mindeg hx
    have a := block_subset G hx
    have m := card_sdiff_add_card_eq_card a
    have b := block_card G X x
    have c := M.cap.delete_block hx
    have cost := four_cost M.pal (by decide) M.cl p a (by omega)
      (fun _ hv => M.mindeg (a hv))
    have t := base _ sdiff_subset (by omega) c
    omega
  apply j.refute
  refine realize_rows _ M.pal M.cl f (by decide) lo M.cap p
    n (by exact (show mass G X ≤ 16*X.card+44 by omega)) (by decide)
    (by simp [n]) (by decide) rfl (Or.inl (by decide)) ?_
  intro cap
  have q := M.strict (b:=5) (by decide) _ (filter_subset ..) cap
  have y := layers lo 2
  rw [card_sdiff_of_subset (filter_subset ..)] at y
  change (X.filter fun x => deg G X x ≤ 16+2).card ≤ 75 at q
  omega
open Certificate
lemma no_core_15 (M : Core G 15 X a) : False := by
  have e := M.six_15
  subst a
  have f := M.three_missing (by decide)
  obtain ⟨p,q⟩ := four_15 M.pal M.cl f
    (fun _ _ _ _ h => fourElim h) (fun _ _ _ _ h => shortElim h)
  have b := five_15 M.pal M.cl f p q (fun _ _ _ _ h => fiveElim h)
  exact six_15 M f b (fun _ _ _ _ h => sixElim h)
theorem through_fifteen (r : ℕ) (hr : 3 ≤ r) (le : r ≤ 15) {W : Type} [Fintype W]
    (hn : Fintype.card W = r^2+1) (coloring : Sym2 W → Fin r) :
    ∃ (S : Finset W) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  by_cases six : r ≤ 6
  · exact through_six r hr six hn coloring
  change Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨_,_,_,M⟩ := get_core (by omega) hn _ no
  have := M.above_fourteen
  have eq : r=15 := by omega
  subst r
  exact no_core_15 M
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
namespace Certificate
variable {R : V → Entry} {B p : ℕ}
def dtail16 : Window := ⟨16,6,2,1,12,5,20,6⟩
def gtail16 : Grid := ⟨2,2,6,1⟩
def ctail16_0 : Chart := ⟨⟨1,0,0,0⟩, 0x20080140500802000000140000000⟩
def tail16Prices : List Chart := [ctail16_0]
theorem tail16Check : tail16Prices.all (checkChart dtail16 gtail16) = true := by decide +kernel
theorem tail16Rows : allProfiles dtail16 gtail16 tail16Prices = true := by decide +kernel
theorem tail16Elim (H : Feasible dtail16 I R B p) : False :=
  eliminate (by decide) tail16Check tail16Rows H
def dseven16 : Window := ⟨16,7,3,1,12,8,31,7⟩
def gseven16 : Grid := ⟨6,4,6,2⟩
def cseven16_0 : Chart := ⟨⟨3,0,0,1⟩, 0xc4000a02307c1a0481000000000000dc000bc2909c21074190440f01c0700000000000000000000000000440e01c0700401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380d01c0700401000000000000000060000380d01c0700000⟩
def seven16Prices : List Chart := [cseven16_0]
theorem seven16Check : seven16Prices.all (checkChart dseven16 gseven16) = true := by decide +kernel
theorem seven16Rows : allProfiles dseven16 gseven16 seven16Prices = true := by decide +kernel
theorem seven16Elim (H : Feasible dseven16 I R B p) : False :=
  eliminate (by decide) seven16Check seven16Rows H
def doff16 : Window := ⟨16,5,2,2,13,4,37,5⟩
def goff16 : Grid := ⟨5,3,6,2⟩
def coff16_0 : Chart := ⟨⟨5,0,0,1⟩, 0x45000000d82f0a8210741c0440e030000000000000000000000000000000210701b03c0d02c030040111c000003d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c06c1a0340c02c01004010000000000000000b02b0001c06c1a0340b02c0100401⟩
def off16Prices : List Chart := [coff16_0]
theorem off16Check : off16Prices.all (checkChart doff16 goff16) = true := by decide +kernel
theorem off16Rows : allProfiles doff16 goff16 off16Prices = true := by decide +kernel
theorem off16Elim (H : Feasible doff16 I R B p) : False :=
  eliminate (by decide) off16Check off16Rows H
def dfull16 : Window := ⟨16,4,2,4,15,4,67,4⟩
def gfull16 : Grid := ⟨5,3,6,2⟩
def cfull16_0 : Chart := ⟨⟨8,1,4,1⟩, 0x1545012c001183f0ec380d425090230882104c120441003c000000000000000000000000000000000000000000000000002408c2208420048110400f038010040100401000001680000000000470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c2208420048110400f0380100401004010000000000000000000000000000000d033000000002208420000000400f038000000100401⟩
def full16Prices : List Chart := [cfull16_0]
theorem full16Check : full16Prices.all (checkChart dfull16 gfull16) = true := by decide +kernel
theorem full16Rows : allProfiles dfull16 gfull16 full16Prices = true := by decide +kernel
theorem full16Elim (H : Feasible dfull16 I R B p) : False :=
  eliminate (by decide) full16Check full16Rows H
def dthin16 : Window := ⟨16,4,1,3,16,3,86,1⟩
def gthin16 : Grid := ⟨4,3,6,2⟩
def cthin16_0 : Chart := ⟨⟨6,1,0,1⟩, 0xf8380cc000942408c1c0441003c0e000000000000000000000000000000090230881b0400f0380e0040100401000450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090230881b0400f0380e00401004010000000000000370000000023088000000f0380e0000100401⟩
def thin16Prices : List Chart := [cthin16_0]
theorem thin16Check : thin16Prices.all (checkChart dthin16 gthin16) = true := by decide +kernel
theorem thin16Rows : allProfiles dthin16 gthin16 thin16Prices = true := by decide +kernel
theorem thin16Elim (H : Feasible dthin16 I R B p) : False :=
  eliminate (by decide) thin16Check thin16Rows H
end Certificate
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
lemma short6_16 (C : Palette G 16) (k : CliqueCap G X 15)
    (L : Limit G X 5 80) (j : EmptyWindow V ⟨16,6,2,1,12,5,20,6⟩) :
    At G 16 X 6 95 21 0 := by
  intro Y sy n i
  by_contra! cheap
  have p : PairBound G Y 64 := i.pair_bound ((C.limit_four (by decide) X).mono sy)
  have base := sharp5 C (by decide) k
  have off := short5_again C (by decide) k
  have lo (x : V) (hx : x ∈ Y) : 16 ≤ deg G Y x := by
    obtain ⟨v,hv,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
    have a := block_subset G hv
    have sub := (sdiff_subset (t:=block G Y v)).trans sy
    have m := card_sdiff_add_card_eq_card a
    have b := block_card G Y v
    have c := i.delete_block hv
    have g := lower_from_cap (d:=14) i L sy (by omega) v hv
    have y := low _ hx
    by_contra! small
    rcases (show deg G Y v=14 ∨ deg G Y v=15 by omega) with e|e
    · have cost := complete_floor G (deg G Y v) a b (fun v' hv' => low _ (a hv'))
      rw [e] at cost
      have t := base _ sub (by omega) c
      omega
    have cost := two_cost (r:=16) (k.mono sy) (by decide) p a (by omega)
      (fun v' hv' => by have := low _ (a hv'); omega)
    have t := off _ sub (by omega) c
    omega
  have f : Few G Y 16 3 := by
    intro A ha rA
    by_contra! bad
    have c : IndepCap G (Y \ A) 5 := by
      intro I hi ind
      by_contra! big
      have sub : I ⊆ Y := hi.trans sdiff_subset
      have le := i _ sub ind
      have cov := i.le_of_cover sub ind (by omega : I.card = 6)
        (B := A) (fun _ hv => mem_sdiff.mpr ⟨ha hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
      rw [symm_cnt] at cov
      have u := two_gaps_upper C ha rA bad hi
      omega
    have m := card_sdiff_add_card_eq_card ha
    have t := two_cost (r:=16) (k.mono sy) (by decide) p ha rA
      (fun v hv => by have := lo _ (ha hv); omega)
    have w := off _ (sdiff_subset.trans sy) (by omega) c
    omega
  apply j.refute
  exact realize_rows _ C (k.mono sy) f (by decide) lo i p
    n (show mass G Y ≤ 16*Y.card+20 by omega) (by decide)
    (by simp [n]) (by decide) rfl (Or.inl (by decide))
    (layers_avail (u:=1) lo (L.mono sy) (by omega))
lemma thin_list16 (lo : ∀ x ∈ X, 15 ≤ deg G X x) (k : CliqueCap G X 15)
    (p : PairBound G X 30) (n : X.card=63) (cost : mass G X ≤ 16*X.card+23) :
    (X \ X.filter (fun v => deg G X v ≤ 18)).card ≤ 15 := by
  let L := X.filter (fun v => deg G X v ≤ 18)
  let A := X.filter (fun v => deg G X v ≤ 15)
  have sa : A ⊆ X := filter_subset ..
  have sl : L ⊆ X := filter_subset ..
  have cl := low_clique_of_joint (d:=15) p (by omega)
  have r : A.card ≤ 15 := k A sa cl
  have u (x : V) (hx : x ∈ X) :
      16 + (if x ∈ X \ L then 3 else 0) ≤ deg G X x + if x ∈ A then 1 else 0 := by
    have := lo _ hx
    simp only [mem_sdiff,A,L,mem_filter,hx,true_and]
    split_ifs <;> omega
  have a := sum_le_sum u
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr sa,inter_eq_right.mpr sdiff_subset,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at a
  change (X \ L).card ≤ _
  unfold mass cnt at cost
  omega
lemma four_16 (C : Palette G 16) (k : CliqueCap G X 15)
    (f : Few G X 16 3)
    (s : EmptyWindow V ⟨16,4,2,4,15,4,67,4⟩)
    (q : EmptyWindow V ⟨16,4,1,3,16,3,86,1⟩) :
    At G 16 X 4 64 68 0 ∧ At G 16 X 4 63 24 0 := by
  have L : Limit G X 2 30 := limit_two_few C (by decide) k f
  have T : Limit G X 3 47 := three_short_limit C (by decide) k
  constructor
  · intro Y sy n i
    by_contra! cheap
    have lo := lower_from_cap (d:=16) i T sy (by omega)
    have p := i.pair_bound (L.mono sy)
    apply s.refute
    exact realize_rows _ C (k.mono sy) (f.mono sy) (by decide) lo i p
      n (show mass G Y ≤ 16*Y.card+67 by omega) (by decide)
      (by simp [n]) (by decide) rfl (Or.inl (by decide))
      (layers_avail (u:=4) lo (T.mono sy) (by omega))
  · intro Y sy n i
    by_contra! cheap
    have lo := lower_from_cap (d:=15) i T sy (by omega)
    have p := i.pair_bound (L.mono sy)
    apply q.refute
    refine realize_rows _ C (k.mono sy) (f.mono sy) (by decide) lo i p
      n (show mass G Y ≤ 15*Y.card+86 by omega) (by decide)
      (by simp [n]) (by decide) rfl (Or.inr ⟨by omega,by decide⟩) ?_
    intro h
    have t := T _ ((filter_subset ..).trans sy) h
    change (Y.filter fun v => deg G Y v ≤ 18).card ≤ 47 at t
    have o := thin_list16 lo (k.mono sy) p n (by omega)
    rw [card_sdiff_of_subset (filter_subset ..)] at o
    omega
lemma short5_16 (C : Palette G 16) (k : CliqueCap G X 15)
    (f : Few G X 16 3)
    (base : At G 16 X 4 64 68 0) (off : At G 16 X 4 63 24 0)
    (j : EmptyWindow V ⟨16,5,2,2,13,4,37,5⟩) :
    At G 16 X 5 79 38 0 := by
  intro Y sy n i
  by_contra! cheap
  have L : Limit G X 4 64 := C.limit_four (by decide) X
  have p : PairBound G Y 47 := i.pair_bound ((three_short_limit C (by decide) k).mono sy)
  have lo (x : V) (hx : x ∈ Y) : 16 ≤ deg G Y x := by
    obtain ⟨v,hv,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
    have a := block_subset G hv
    have sub := (sdiff_subset (t:=block G Y v)).trans sy
    have m := card_sdiff_add_card_eq_card a
    have b := block_card G Y v
    have c := i.delete_block hv
    have g := lower_from_cap (d:=14) i L sy (by omega) v hv
    have y := low _ hx
    by_contra! small
    rcases (show deg G Y v=14 ∨ deg G Y v=15 by omega) with e|e
    · have cost := complete_floor G (deg G Y v) a b (fun v' hv' => low _ (a hv'))
      rw [e] at cost
      have t := base _ sub (by omega) c
      omega
    have cost := two_cost (r:=16) (k.mono sy) (by decide) p a (by omega)
      (fun v' hv' => by have := low _ (a hv'); omega)
    have t := off _ sub (by omega) c
    omega
  apply j.refute
  exact realize_rows _ C (k.mono sy) (f.mono sy) (by decide) lo i p
    n (show mass G Y ≤ 16*Y.card+37 by omega) (by decide)
    (by simp [n]) (by decide) rfl (Or.inl (by decide))
    (layers_avail (u:=2) lo (L.mono sy) (by omega))
lemma seven_16 (M : Core G 16 X 7)
    (j : EmptyWindow V ⟨16,7,3,1,12,8,31,7⟩)
    (s : EmptyWindow V ⟨16,4,2,4,15,4,67,4⟩)
    (q : EmptyWindow V ⟨16,4,1,3,16,3,86,1⟩)
    (z : EmptyWindow V ⟨16,5,2,2,13,4,37,5⟩) : False := by
  have n : X.card=113 := M.n
  have pay := M.pay
  have f := M.three_missing (by decide)
  obtain ⟨b,o⟩ := four_16 M.pal M.cl f s q
  have w := short5_16 M.pal M.cl f b o z
  have base : At G 16 X 5 80 80 0 :=
    at_exact_plus M.pal (by decide) (M.pal.limit_four (by decide) X)
      (three_short_limit M.pal (by decide) M.cl) M.cl b o (by decide) (by decide) (by decide)
  have h : At G 16 X 6 96 90 0 :=
    at_exact M.pal (by decide) (M.strict (by decide)) (M.strict (by decide)) M.cl
      base w (by decide) (by decide) (by decide)
  have p : PairBound G X 80 := M.cap.pair_bound (M.strict (b:=5) (by decide))
  have lo (x : V) (hx : x ∈ X) : 17 ≤ deg G X x := by
    by_contra! small
    have g := M.mindeg hx
    have a := block_subset G hx
    have m := card_sdiff_add_card_eq_card a
    have k := block_card G X x
    have c := M.cap.delete_block hx
    have cost := four_cost M.pal (by decide) M.cl p a (by omega)
      (fun _ hv => M.mindeg (a hv))
    have t := h _ sdiff_subset (by omega) c
    omega
  apply j.refute
  exact realize_rows _ M.pal M.cl f (by decide) lo M.cap p
    n (show mass G X ≤ 17*X.card+31 by omega) (by decide)
    (by simp [n]) (by decide) rfl (Or.inl (by decide))
    (layers_avail (u:=1) lo (M.strict (by decide)) (by omega))
lemma eight_16 (M : Core G 16 X 8)
    (j : EmptyWindow V ⟨16,6,2,1,12,5,20,6⟩) : False := by
  have n : X.card=129 := M.n
  have pay := M.pay
  have off := short6_16 M.pal M.cl (M.strict (by decide)) j
  have base := exact6_again M.pal (by decide) M.cl (M.strict (by decide))
  have h : At G 16 X 7 112 73 0 :=
    at_exact M.pal (by decide) (M.strict (by decide)) (M.strict (by decide)) M.cl
      base off (by decide) (by decide) (by decide)
  have lo (x : V) (hx : x ∈ X) : 17 ≤ deg G X x := by
    by_contra! small
    have g := M.mindeg hx
    have a := block_subset G hx
    have m := card_sdiff_add_card_eq_card a
    have k := block_card G X x
    have c := M.cap.delete_block hx
    have cost := four_cost M.pal (by decide) M.cl
      (M.cap.pair_bound (M.strict (b:=6) (by decide))) a (by omega)
      (fun _ hv => M.mindeg (a hv))
    have t := h _ sdiff_subset (by omega) c
    omega
  have z : X.card*17 ≤ mass G X := cnt_sum G _ _ _ lo
  omega
lemma force_six_16 (M : Core G 16 X a)
    (h : EmptyWindow V ⟨16,6,2,1,12,5,20,6⟩)
    (j : EmptyWindow V ⟨16,7,3,1,12,8,31,7⟩)
    (s : EmptyWindow V ⟨16,4,2,4,15,4,67,4⟩)
    (q : EmptyWindow V ⟨16,4,1,3,16,3,86,1⟩)
    (z : EmptyWindow V ⟨16,5,2,2,13,4,37,5⟩) : a=6 := by
  have lo := M.lo
  have pay := M.pay
  have n := M.n
  by_cases u : a=5
  · subst a; exact (no_five_core M (by decide)).elim
  by_cases v : a=7
  · subst a; exact (seven_16 M j s q z).elim
  by_cases w : a=8
  · subst a; exact (eight_16 M h).elim
  by_contra eq
  have min : ∃ x ∈ X, deg G X x = 16 := by
    by_contra! high
    have b : X.card*17 ≤ mass G X := cnt_sum G X X 17 (fun x hx => by
      have := high x hx; have := M.mindeg hx; omega)
    omega
  have := M.not_first (by decide) (by omega) min
  omega
open Certificate
lemma Core.six_16 (M : Core G 16 X a) : a=6 :=
  force_six_16 M (fun _ _ _ _ h => tail16Elim h) (fun _ _ _ _ h => seven16Elim h)
    (fun _ _ _ _ h => full16Elim h) (fun _ _ _ _ h => thin16Elim h)
    (fun _ _ _ _ h => off16Elim h)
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
lemma Tri.flip (t : Tri a b c u v w) : Tri b a c u w v := by
  refine ⟨by rw [add_comm]; exact t.ab,t.bc,t.ac,?_,?_⟩
  · linarith only [t.cover]
  intro i j k
  linarith only [t.strict i k j]
lemma Tri.back (t : Tri a b c u v w) : Tri a c b v u w := by
  refine ⟨t.ac,t.ab,by rw [add_comm]; exact t.bc,?_,?_⟩
  · linarith only [t.cover]
  intro i j k
  linarith only [t.strict j i k]
lemma Tri.sorted (t : Tri a b c u v w) (x : 4 ≤ a) (y : a ≤ b) (z : b ≤ c) :
    2*(a+b+c) ≤ u+v+w+8 := by
  have f : 3*b+a ≤ a*b := by
    nlinarith only [x,y,Nat.mul_le_mul_right b x]
  have g : 2*a+4*b ≤ a*b+8 := by
    nlinarith only [Nat.mul_le_mul (show 2 ≤ b by omega) x,x,y,
      Nat.mul_le_mul_left (b-2) x,congrArg (fun z => z*a) (show b-2+2=b by omega)]
  apply le_of_mul_le_mul_left _ (show 0<b by omega)
  linarith only [t.cover,Nat.mul_le_mul_left w y,Nat.mul_le_mul_left (c-b) t.ab,
    Nat.mul_le_mul_left (c-b) f, Nat.mul_le_mul_left b g,
    congrArg (fun z => z*u) (Nat.sub_add_cancel z),
    congrArg (fun z => z*a*b) (Nat.sub_add_cancel z),
    congrArg (fun z => z*b) (Nat.sub_add_cancel z),
    congrArg (fun z => z*a) (Nat.sub_add_cancel z)]
lemma Tri.cross (t : Tri a b c u v w) (x : 4 ≤ a) (y : 4 ≤ b) (z : 4 ≤ c) :
    2*(a+b+c) ≤ u+v+w+8 := by
  rcases le_total a b with h|h
  · rcases le_total b c with e|e
    · exact t.sorted x h e
    rcases le_total a c with g|g
    · have := t.back.sorted x g e; omega
    have := t.back.flip.sorted z g h; omega
  rcases le_total a c with e|e
  · have := t.flip.sorted y h e; omega
  rcases le_total b c with g|g
  · have := t.flip.back.sorted y g e; omega
  have := t.flip.back.flip.sorted z g h; omega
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
open Certificate (eBudget Grid Chart)
def dtightThree : Window := ⟨16,3,2,1,13,2,30,3⟩
def gtightThree : Grid := ⟨4,3,5,3⟩
def ctightThree_0 : Chart := ⟨⟨11,2,5,1⟩, 0x4c0d433070000000000000000000c4310601600c000006100000000000000000000000000000000000000000000000000000000bc2f058140040100000000470002e0000000000000000000000000000000000000000000000000000000004010000000000000000000a00000⟩
def ctightThree_1 : Chart := ⟨⟨2,0,0,1⟩, 0x340002400014050000000000000000000000000004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def tightThreePrices : List Chart := [ctightThree_0, ctightThree_1]
theorem tightThreeCheck : tightThreePrices.all (checkChart dtightThree gtightThree) = true := by decide +kernel
theorem tightThreeRows : allProfiles dtightThree gtightThree tightThreePrices (eBudget dtightThree) = true := by decide +kernel
theorem tightThreeElim (H : Hard dtightThree I R B p) : False :=
  automatic (by decide) tightThreeCheck tightThreeRows H
def dtightOff : Window := ⟨16,4,2,2,14,3,49,4⟩
def gtightOff : Grid := ⟨5,4,5,3⟩
def ctightOff_0 : Chart := ⟨⟨8,2,2,1⟩, 0x15c501103e0ec2b0a427054150540000000000000000000000000000002a09c26054130440300401000690000014c4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260942504c1104401004010000000000000000003a0e40009424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100401000000000000000000000000000000000110440000000⟩
def ctightOff_1 : Chart := ⟨⟨12,0,3,1⟩, 0x781c0680000c0200000000000000000000000000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003008010000000000000000000000000000000001805c0000000⟩
def ctightOff_2 : Chart := ⟨⟨11,2,8,2⟩, 0x5b000000fc0000023000000000000000000001ac000004e000000cc000002108400044110440000000000000000000000000000000000000000000000000401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def ctightOff_3 : Chart := ⟨⟨9,2,7,1⟩, 0xb80000000000000000003c0000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def tightOffPrices : List Chart := [ctightOff_0, ctightOff_1, ctightOff_2, ctightOff_3]
theorem tightOffCheck : tightOffPrices.all (checkChart dtightOff gtightOff) = true := by decide +kernel
theorem tightOffRows : allProfiles dtightOff gtightOff tightOffPrices (eBudget dtightOff) = true := by decide +kernel
theorem tightOffElim (H : Hard dtightOff I R B p) : False :=
  automatic (by decide) tightOffCheck tightOffRows H
def dtightFour : Window := ⟨16,4,3,1,13,4,25,4⟩
def gtightFour : Grid := ⟨6,4,5,3⟩
def ctightFour_0 : Chart := ⟨⟨7,4,1,1⟩, 0x19400134000b8000000000000000001e8001845911c420b02a0581600000000000000000000000000b0290581400c01254001e40018459000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a42805012004010000000000000001003f0a428000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000481200401⟩
def ctightFour_1 : Chart := ⟨⟨7,0,0,1⟩, 0x1⟩
def tightFourPrices : List Chart := [ctightFour_0, ctightFour_1]
theorem tightFourCheck : tightFourPrices.all (checkChart dtightFour gtightFour) = true := by decide +kernel
theorem tightFourRows : allProfiles dtightFour gtightFour tightFourPrices (eBudget dtightFour) = true := by decide +kernel
theorem tightFourElim (H : Hard dtightFour I R B p) : False :=
  automatic (by decide) tightFourCheck tightFourRows H
def dtightFive : Window := ⟨16,5,3,1,12,5,24,5⟩
def gtightFive : Grid := ⟨6,4,5,3⟩
def ctightFive_0 : Chart := ⟨⟨5,2,0,1⟩, 0x1740012c430ec320942000000000001ac001645111c400d42f0881f0440f00000000000000000000000000881f0440f00c011a0001540011840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000741b03c0d004010000000000000000b82c0741b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000340d00401⟩
def tightFivePrices : List Chart := [ctightFive_0]
theorem tightFiveCheck : tightFivePrices.all (checkChart dtightFive gtightFive) = true := by decide +kernel
theorem tightFiveRows : allProfiles dtightFive gtightFive tightFivePrices (eBudget dtightFive) = true := by decide +kernel
theorem tightFiveElim (H : Hard dtightFive I R B p) : False :=
  automatic (by decide) tightFiveCheck tightFiveRows H
def dtightSix : Window := ⟨16,6,3,2,12,7,63,6⟩
def gtightSix : Grid := ⟨8,5,5,4⟩
def ctightSix_0 : Chart := ⟨⟨12,6,7,2⟩, 0x380cf000c52d09d2908f1f87b1b0610000000000000000000000122000003fc00000e0334ba2eca82649620c781a46015c480f0360881e06c000000000000000fd398d5358c72e0ab278952087b1d065178571203b0cc2106c1900000000000000000000000000000000000000000000000000000000000000000000030040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb2a099258831e069180550ec370d0000000000000000000000000000000d631cb82ac9e254821e47217c54140380d4320681906400000000000000000000000000000000000000000000000000000e0320c01a060180040100400000003f400000d4000002849a000801e47000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000340c83006018060010040100000000000000000000000000000000000000521404e0d0320c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004010040000000000000000000000000000000000000000000000000000060180600100401⟩
def ctightSix_1 : Chart := ⟨⟨11,9,11,3⟩, 0x2c0000009622c001cc62000471043d00000000000000000000000000000000000000b00000021c000005e000000fc00000290a429000000000000000000000000000000000000000000000000000000000000000000001505415000000000000000000000000000000000000000000000000000000000000000000000000401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000178000003f000000a4000000000000000000000000000000000000000000000000000000000000000000000000000150540000000000000000000000000000000000000000000000000000000000000000000000010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def ctightSix_2 : Chart := ⟨⟨7,1,3,1⟩, 0xb40000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec00000000000004400000000000000000000000000000000000000000000000000000000000000000110000d00000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c0d03400004010000000000000000000000000000000000000000000000740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100400000000000000000000000000000000000000000000000000000340d0340100401⟩
def ctightSix_3 : Chart := ⟨⟨2,4,2,1⟩, 0x2800000070000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def ctightSix_4 : Chart := ⟨⟨5,5,2,1⟩, 0x134000000000000084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def tightSixPrices : List Chart := [ctightSix_0, ctightSix_1, ctightSix_2, ctightSix_3, ctightSix_4]
theorem tightSixCheck : tightSixPrices.all (checkChart dtightSix gtightSix) = true := by decide +kernel
theorem tightSixRows : allProfiles dtightSix gtightSix tightSixPrices (eBudget dtightSix) = true := by decide +kernel
theorem tightSixElim (H : Hard dtightSix I R B p) : False :=
  automatic (by decide) tightSixCheck tightSixRows H
def dtightExtra : Window := ⟨16,6,3,3,12,7,63,6⟩
def gtightExtra : Grid := ⟨6,4,5,3⟩
def ctightExtra_0 : Chart := ⟨⟨11,6,7,1⟩, 0x2fcb128c962708f208781a864180590fc3d0ec3900000000000000000000000d3308b22c4a627c9620c7e1e47316057154530e4380d8350741d0741d000000000000000000000000000000000000000000000000000e4380d8350701a0601601403004013600000000294a00000020c7e1e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0370d8350641805c16008010040100000000000000000000000000000015855150530e0370d835000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401004010000000000000000000000000000000000000000000000000005c16058160040100401⟩
def ctightExtra_1 : Chart := ⟨⟨1,1,1,0⟩, 0x380000000000000000000000000070000000000000000000005c00000000440000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def tightExtraPrices : List Chart := [ctightExtra_0, ctightExtra_1]
theorem tightExtraCheck : tightExtraPrices.all (checkChart dtightExtra gtightExtra) = true := by decide +kernel
theorem tightExtraRows : allProfiles dtightExtra gtightExtra tightExtraPrices 3 = true := by decide +kernel
theorem tightExtraElim (H : Hard dtightExtra I R B p) (es : (∑ i ∈ I, (R i).e) ≤ 3) : False :=
  eliminate tightExtraCheck tightExtraRows H es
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
open Davis617
variable {J L W : Finset V}
lemma cnt_join (G : SimpleGraph V) (A : Finset V) (d : Disjoint B J) :
    cnt G A (B ∪ J) = cnt G A B + cnt G A J := by
  unfold cnt
  simp_rw [deg_union G d]
  rw [sum_add_distrib]
lemma fifteen_cross (C : Palette G 16) (f : Few G X 16 4)
    (cap : IndepCap G Y 3) (sy : Y ⊆ X)
    (sa : A ⊆ Y) (sb : B ⊆ Y) (sc : J ⊆ Y)
    (ab : Disjoint A B) (ac : Disjoint A J) (bc : Disjoint B J)
    (a : A.card=15) (b : B.card=15) (c : J.card=15)
    (ca : G.IsClique (A:Set V)) (cb : G.IsClique (B:Set V)) (cj : G.IsClique (J:Set V))
    (hx : x ∈ Y) (out : x ∉ A ∪ B ∪ J) :
    794 ≤ mass G (A ∪ B ∪ J) + 4 * deg G (A ∪ B ∪ J) x := by
  have l (U : Finset V) (sub : U ⊆ Y) (size : U.card=15) (cl : G.IsClique (U:Set V))
      (big : x ∉ U) : 4 ≤ deg Gᶜ U x := by
    have y := f (insert x U) (insert_subset_iff.mpr ⟨sy hx,sub.trans sy⟩)
      (by rw [card_insert_of_notMem big,size])
    rw [mass_insert _ big,show mass Gᶜ U=0 from indep_mass (by simpa)] at y
    omega
  simp only [mem_union,not_or] at out
  obtain ⟨⟨xa,xb⟩,xc⟩ := out
  have tri := tri_cap cap hx sa sb sc ab ac bc
    (pair_cross (a:=0) (b:=0) C ab ca cb xa xb a b rfl)
    (pair_cross (a:=0) (b:=0) C ac ca cj xa xc a c rfl)
    (pair_cross (a:=0) (b:=0) C bc cb cj xb xc b c rfl)
  have cr := tri.cross (l A sa a ca xa) (l B sb b cb xb) (l J sc c cj xc)
  have d : Disjoint (A ∪ B) J := disjoint_union_left.mpr ⟨ac,bc⟩
  rw [mass_union _ d,mass_union _ ab,cnt_join _ _ ab,deg_union _ d,deg_union _ ab,
    symm_cnt G J A,symm_cnt G J B,symm_cnt G B A]
  have p := clique_mass ca
  have q := clique_mass cb
  have r := clique_mass cj
  rw [a] at p
  rw [b] at q
  rw [c] at r
  have i := deg_compl G xa
  have j := deg_compl G xb
  have k := deg_compl G xc
  omega
lemma no_trio (C : Palette G 16) (f : Few G X 16 4)
    (cap : IndepCap G X 3) (n : X.card=47) (cost : mass G X ≤ 782)
    (sa : A ⊆ X) (sb : B ⊆ X) (sc : J ⊆ X)
    (ab : Disjoint A B) (ac : Disjoint A J) (bc : Disjoint B J)
    (a : A.card=15) (b : B.card=15) (c : J.card=15)
    (ca : G.IsClique (A:Set V)) (cb : G.IsClique (B:Set V)) (cj : G.IsClique (J:Set V)) :
    False := by
  let L := A ∪ B ∪ J
  have sl : L ⊆ X := union_subset (union_subset sa sb) sc
  have sz : (X \ L).card=2 := by
    rw [card_sdiff_of_subset sl]
    unfold L
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),
      card_union_of_disjoint ab,n,a,b,c]
  have h := sum_le_sum (s:=X \ L) (fun x hx =>
    fifteen_cross C f cap Subset.rfl sa sb sc ab ac bc a b c ca cb cj
      (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
  change (∑ _ ∈ X \ L, 794) ≤ ∑ x ∈ X \ L, (mass G L+4*deg G L x) at h
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul,sz,← mul_sum] at h
  change 2*794 ≤ 2*mass G L + 4*cnt G (X \ L) L at h
  have e := mass_union G (show Disjoint L (X \ L) from
    disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁))
  rw [union_sdiff_of_subset sl] at e
  omega
lemma Base.full_rows (H : Base G X I) (cl : CliqueCap G X 15)
    (z : totalDef G X I 16=0) (hi : i ∈ I) :
    (row G X I i).card=15 := by
  have l := single_le_sum (f:=deficit G X I 16) (fun _ _ => Nat.zero_le _) hi
  have h := deficit_eq (r:=16) cl H hi
  unfold totalDef at z
  omega
lemma Base.three_cost (H : Base G X I) (C : Palette G 16) (f : Few G X 16 4)
    (cl : CliqueCap G X 15) (n : X.card=47) (cost : mass G X ≤ 782) (sz : I.card=3) :
    0 < totalDef G X I 16 := by
  by_contra! h
  have b {i : V} (hi : i ∈ I) := H.full_rows cl (Nat.eq_zero_of_le_zero h) hi
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp sz
  have li : i ∈ I := by rw [eq]; simp
  have lj : j ∈ I := by rw [eq]; simp
  have lk : k ∈ I := by rw [eq]; simp
  have cap := H.cap
  rw [sz] at cap
  exact no_trio C f cap n cost (row_sub ..) (row_sub ..) (row_sub ..)
    (row_disjoint _ _ _ ij) (row_disjoint _ _ _ ik) (row_disjoint _ _ _ jk)
    (b li) (b lj) (b lk) (H.row_cl li) (H.row_cl lj) (H.row_cl lk)
lemma Base.three_ban (H : Base G X I) (C : Palette G 16) (f : Few G X 16 4)
    (cl : CliqueCap G X 15) (n : X.card=47) (cost : mass G X ≤ 782) (sz : I.card=3)
    (one : totalDef G X I 16=1) (hi : i ∈ I) (h : deficit G X I 16 i=1)
    (F : V → V) : (tier G (row G X I i) (allot G X I F i) 0).card=0 := by
  by_contra! nz
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
  obtain ⟨ha,miss⟩ := mem_filter.mp hx
  have u : x ∈ exterior G X I := (mem_filter.mp ha).1
  have out (j : V) : x ∉ row G X I j := disjoint_right.mp (outside_disj ..) u
  have l : (I.erase i).card = 2 := by rw [card_erase_of_mem hi,sz]
  obtain ⟨j,k,jk,eq⟩ := card_eq_two.mp l
  have lj : j ∈ I.erase i := by rw [eq]; simp
  have lk : k ∈ I.erase i := by rw [eq]; simp
  have oj := mem_erase.mp lj
  have ok := mem_erase.mp lk
  have a := deficit_eq (r:=16) cl H hi
  have b := deficit_eq (r:=16) cl H oj.2
  have c := deficit_eq (r:=16) cl H ok.2
  have t := sum_erase_add I (deficit G X I 16) hi
  rw [eq,sum_pair jk] at t
  unfold totalDef at one
  have cap := H.cap
  rw [sz] at cap
  have cx : G.IsClique (↑(insert x (row G X I i) : Finset V):Set V) := by
    rw [coe_insert]
    apply (H.row_cl hi).insert
    intro y hy ne
    by_contra v
    have := deg_le_of_mem (G:=Gᶜ) (show Gᶜ.Adj x y from ⟨ne,v⟩)
      (show y ∈ row G X I i from hy)
    omega
  exact no_trio C f cap n cost
    (insert_subset_iff.mpr ⟨outside_sub _ _ _ u,row_sub ..⟩) (row_sub ..) (row_sub ..)
    (disjoint_insert_left.mpr ⟨out j,row_disjoint _ _ _ oj.1.symm⟩)
    (disjoint_insert_left.mpr ⟨out k,row_disjoint _ _ _ ok.1.symm⟩)
    (row_disjoint _ _ _ jk)
    (by rw [card_insert_of_notMem (out i)]; omega) (by omega) (by omega)
    cx (H.row_cl oj.2) (H.row_cl ok.2)
lemma mass_in (G : SimpleGraph V) (sub : A ⊆ W) :
    mass G A = ∑ x ∈ W, if x ∈ A then deg G A x else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]; rfl
lemma mass_lattice (G : SimpleGraph V) (sa : A ⊆ W) (sb : B ⊆ W) :
    mass G A + mass G B ≤ mass G W + mass G (A ∩ B) := by
  rw [mass_in G sa,mass_in G sb,mass_in G (inter_subset_left.trans sa : A ∩ B ⊆ W),
    mass,cnt,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum (fun x _ => ?_)
  simp only [mem_inter]
  split_ifs with u v
  · have a : deg G (A ∪ B) x + deg G (A ∩ B) x = deg G A x + deg G B x := by
      unfold deg
      rw [filter_union,show (A ∩ B).filter (G.Adj x) = A.filter (G.Adj x) ∩ B.filter (G.Adj x)
        from by ext v; simp; tauto]
      exact card_union_add_card_inter ..
    rw [← a]
    exact Nat.add_le_add_right (deg_mono _ (union_subset sa sb) _) _
  all_goals have := deg_mono G sa x; have := deg_mono G sb x; first | omega | tauto
def region (G : SimpleGraph V) (X I : Finset V) (x : V) :=
  (Davis617.support G I x).biUnion (row G X I)
lemma region_sub (G : SimpleGraph V) (X I : Finset V) (x : V) :
    region G X I x ⊆ X \ exterior G X I := by
  intro y hy
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
  exact mem_sdiff.mpr ⟨row_sub _ _ _ _ h,disjoint_left.mp (outside_disj ..) h⟩
lemma Base.tri_region (H : Base G X I) (C : Palette G 16) (f : Few G X 16 4)
    (cl : CliqueCap G X 15) (q : totalDef G X I 16=0) (hx : x ∈ exterior G X I)
    (tri : (Davis617.support G I x).card=3) :
    (region G X I x).card = 45 ∧ 794 ≤ mass G (region G X I x)+4*deg G (X \ exterior G X I) x := by
  let Y := restrictRows G X I (Davis617.support G I x)
  have sub : Davis617.support G I x ⊆ I := filter_subset ..
  have cap : IndepCap G Y 3 := by have b := H.induced sub; rwa [tri] at b
  have h (i : V) (hi : i ∈ Davis617.support G I x) : row G X I i ⊆ Y := by
    intro v hv
    obtain ⟨a,b⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨a,b.subset.trans (singleton_subset_iff.mpr hi)⟩
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp tri
  have li : i ∈ Davis617.support G I x := by rw [eq]; simp
  have lj : j ∈ Davis617.support G I x := by rw [eq]; simp
  have lk : k ∈ Davis617.support G I x := by rw [eq]; simp
  have ci := H.full_rows cl q (sub li)
  have cj := H.full_rows cl q (sub lj)
  have ck := H.full_rows cl q (sub lk)
  have e : region G X I x = row G X I i ∪ row G X I j ∪ row G X I k := by
    rw [region,eq,biUnion_insert,biUnion_insert,singleton_biUnion,union_assoc]
  have d := region_sub G X I x
  rw [e] at d ⊢
  constructor
  · rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨row_disjoint G X I ik,row_disjoint G X I jk⟩),card_union_of_disjoint
      (row_disjoint _ _ _ ij),ci,cj,ck]
  have u := fifteen_cross C f cap (filter_subset ..) (h _ li) (h _ lj) (h _ lk)
    (row_disjoint _ _ _ ij) (row_disjoint _ _ _ ik) (row_disjoint _ _ _ jk)
    ci cj ck (H.row_cl (sub li)) (H.row_cl (sub lj)) (H.row_cl (sub lk))
    (mem_filter.mpr ⟨outside_sub _ _ _ hx,Subset.rfl⟩) (fun e => (mem_sdiff.mp (d e)).2 hx)
  exact u.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (deg_mono G d x)) _)
lemma Base.regions_cover (H : Base G X I) (cl : CliqueCap G X 15)
    (low : ∀ v ∈ X, 16 ≤ deg G X v)
    (size : (exterior G X I).card=3)
    (hx : x ∈ exterior G X I) (hy : y ∈ exterior G X I) (xy : x ≠ y) :
    region G X I x ∪ region G X I y = X \ exterior G X I := by
  refine Subset.antisymm (union_subset (region_sub ..) (region_sub ..)) ?_
  intro v hv
  obtain ⟨vx,ov⟩ := mem_sdiff.mp hv
  have z := H.nbr vx
  have small : (Davis617.support G I v).card < 2 :=
    Nat.lt_of_not_ge fun h => ov (mem_filter.mpr ⟨vx,h⟩)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (Davis617.support G I v).card=1 by omega)
  have mem : v ∈ row G X I j := mem_filter.mpr ⟨vx,hj⟩
  have hj' : j ∈ I :=
    (show Davis617.support G I v ⊆ I from filter_subset ..) (by rw [hj]; simp)
  by_cases a : j ∈ Davis617.support G I x
  · exact mem_union_left _ (mem_biUnion.mpr ⟨_,a,mem⟩)
  by_cases b : j ∈ Davis617.support G I y
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,b,mem⟩)
  have m : labels G X I j ⊆ ((exterior G X I).erase x).erase y := by
    intro p hp
    obtain ⟨e,u⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨fun r => b (r ▸ u),mem_erase.mpr ⟨fun r => a (r ▸ u),e⟩⟩
  have q := card_le_card m
  rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,hy⟩),card_erase_of_mem hx,size] at q
  have p := label_bound H hj'
  have u := cl _ (row_sub ..) (H.row_cl hj')
  have w := low _ (H.sub hj')
  omega
lemma Base.quad_pair (H : Base G X I) (C : Palette G 16) (f : Few G X 16 4)
    (cl : CliqueCap G X 15) (low : ∀ v ∈ X, 16 ≤ deg G X v)
    (n : X.card=63) (cost : mass G X ≤ 1057)
    (q : totalDef G X I 16=0)
    (hx : x ∈ exterior G X I) (hy : y ∈ exterior G X I) (xy : x ≠ y)
    (tx : (Davis617.support G I x).card=3) (ty : (Davis617.support G I y).card=3)
    (size : (exterior G X I).card=3) :
    23 ≤ sur G X 16 x + sur G X 16 y := by
  let T := exterior G X I
  let W := X \ T
  have st : T ⊆ X := outside_sub ..
  have m : W.card=60 := by rw [show W=X \ T from rfl,card_sdiff_of_subset st,n]; unfold T; omega
  obtain ⟨a,u⟩ := H.tri_region C f cl q hx tx
  obtain ⟨b,v⟩ := H.tri_region C f cl q hy ty
  have k := card_union_add_card_inter (region G X I x) (region G X I y)
  rw [H.regions_cover cl low size hx hy xy, m,a,b] at k
  have h := C.pay (region G X I x ∩ region G X I y) 1
  rw [show (region G X I x ∩ region G X I y).card = 30 by omega] at h
  have l := mass_lattice G (region_sub G X I x) (region_sub G X I y)
  have r : X = W ∪ T := (sdiff_union_of_subset st).symm
  have c := mass_union G (show Disjoint W T from
    disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 h₂))
  rw [← r] at c
  have lo (z : V) (hz : z ∈ T) : 14 ≤ deg G W z := by
    have sub := deg_split G st z
    have g := low _ (st hz)
    have e := deg_self_compl G hz
    unfold W
    change T.card=3 at size
    omega
  have sub : ({x,y}:Finset V) ⊆ T :=
    insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  have e := cnt_sdiff (G:=G) sub W
  have y1 := cnt_sum G (T \ {x,y}) W 14 (fun _ hz => lo _ (mem_sdiff.mp hz).1)
  rw [card_sdiff_of_subset sub,show ({x,y}:Finset V).card=2 by simp [xy],
    show T.card=3 from size] at y1
  rw [show cnt G {x,y} W = deg G W x + deg G W y from sum_pair xy] at e
  have x' := deg_mono G (show W ⊆ X from sdiff_subset) x
  have y' := deg_mono G (show W ⊆ X from sdiff_subset) y
  unfold sur W T at *
  omega
def qWindow : Window := ⟨16,4,2,2,14,3,49,4⟩
lemma Feasible.quad {R : V → Entry} {p : ℕ} (H : Feasible qWindow I R 0 p) :
    (∑ i ∈ I, (R i).e) ≤ 2 := by
  have zero (i : V) (hi : i ∈ I) : (R i).b=0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp H.total i hi
  have m (i : V) (hi : i ∈ I) : (R i).m=0 := (H.valid i hi).2.2.2.1 (zero i hi)
  have k (i : V) (hi : i ∈ I) (pos : 1 ≤ (R i).k) : 6 ≤ (R i).need qWindow 0 p := by
    have e : (R i).e ≤ 2 := H.rangeE i hi
    unfold Entry.need Entry.floor
    refine le_trans ?_ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    rw [m i hi,zero i hi,show twoLimit 0 0 p=1 from rfl]
    rw [show threeLimit qWindow.r 0=6 by decide +kernel]
    change 6 ≤ bandPrice 14 (R i).e 2 6 ((R i).k-0)
    have l : 6 ≤ 14-(R i).e-6 := by omega
    unfold bandPrice
    have a := Nat.mul_le_mul pos l
    rw [Nat.sub_zero]
    omega
  have cc := H.cost
  rw [sum_add_distrib,sum_congr (s₁:=I) rfl (fun i hi =>
    show prepaid qWindow (R i).b (R i).e = 15*(R i).e by rw [zero i hi]; rfl), ← mul_sum] at cc
  change _ ≤ 49 at cc
  by_contra! high
  have u : (∑ i ∈ I, (R i).k)=0 := by
    apply sum_eq_zero
    intro i hi
    by_contra! bad
    have b := k i hi (by omega)
    have l := single_le_sum (f:=fun i => (R i).need qWindow 0 p) (fun _ _ => Nat.zero_le _) hi
    omega
  have l := H.counts.2.2.2.1
  rw [sum_eq_zero m,u] at l
  unfold incident at l
  rw [sum_add_distrib,sum_add_distrib,H.total,sum_const,smul_eq_mul,H.size] at l
  change 4*(3+0) ≤ 0+0+(4*2+0+_) at l
  omega
lemma Realizes.qpos {F : V → V} (H : Realizes qWindow G X I F 16 t)
    (f : Few G X 16 4) : 0 < totalDef G X I 16 := by
  by_contra! bad
  have zero : totalDef G X I 16 = 0 := Nat.eq_zero_of_le_zero bad
  have eq : qWindow.r=16 := rfl
  have n : X.card=63 := H.size
  have size := H.ext_size
  rw [eq,zero] at size
  change (exterior G X I).card=3 at size
  have cost : mass G X ≤ 16*X.card+49 := H.cost
  have cl : CliqueCap G X 15 := H.sel.cl
  let P := sur G X 16
  let E := ∑ i ∈ I, P i
  have cap : E ≤ 2 := by
    have e := H.feasible
    rw [eq,zero] at e
    exact Feasible.quad e
  have z (i : V) (hi : i ∈ I) : deficit G X I 16 i=0 := by
    have a := H.sel.base.full_rows cl zero hi
    have b := deficit_eq (r:=16) cl H.sel.base hi
    omega
  have deg (x : V) (hx : x ∈ exterior G X I) : 3 ≤ (Davis617.support G I x).card := by
    have u := (H.sel.point hx).2.1
    rw [eq,zeroHits,sum_congr (s₁:=Davis617.support G I x) rfl
      (fun i hi => if_pos (z i (mem_filter.mp hi).1)),sum_const,smul_eq_mul,mul_one] at u
    omega
  have incid : (∑ x ∈ exterior G X I, (Davis617.support G I x).card) = 8+E := by
    have m : (∑ i ∈ I, (labels G X I i).card) =
        ∑ x ∈ exterior G X I, (Davis617.support G I x).card := by
      simpa using labels_incidence G X I (fun _ => 1)
    rw [← m,sum_congr (s₁:=I) rfl (fun i hi =>
      show (labels G X I i).card=2+P i by
        have b := H.label_size hi
        rw [eq,z i hi] at b
        exact b),sum_add_distrib,sum_const,smul_eq_mul,H.cap]
    rfl
  have bill : 15*E + (∑ x ∈ exterior G X I, P x) ≤ 49 := by
    have a := H.sel.base.row_partition P
    have p := sum_le_sum (s:=I) (fun i hi => show 15*P i ≤ ∑ x ∈ row G X I i, P x by
      have m := sum_le_sum (H.ec.best i hi)
      rw [sum_const,smul_eq_mul,H.sel.base.full_rows cl zero hi] at m
      exact m)
    rw [← mul_sum] at p
    have e : (∑ v ∈ X, P v)+16*X.card = mass G X := sur_sum H.ec.low
    unfold E
    omega
  obtain ⟨x,y,z,xy,xz,yz,ext⟩ := card_eq_three.mp size
  have hx : x ∈ exterior G X I := by rw [ext]; simp
  have hy : y ∈ exterior G X I := by rw [ext]; simp
  have hz : z ∈ exterior G X I := by rw [ext]; simp
  have pair {x y : V} (a : x ∈ exterior G X I) (b : y ∈ exterior G X I) (ne : x ≠ y) :
      (Davis617.support G I x).card=3 → (Davis617.support G I y).card=3 → 23 ≤ P x+P y :=
    fun l r => H.sel.base.quad_pair H.sel.pal f cl H.ec.low n (by omega)
      zero a b ne l r size
  have tx := deg _ hx
  have ty := deg _ hy
  have tz := deg _ hz
  have p := pair hx hy xy
  have q := pair hx hz xz
  have u := pair hy hz yz
  rw [ext,sum_insert (by simp [xy,xz]),sum_pair yz] at bill incid
  omega
end
end Local617
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V} {s t d a b : ℕ} {x y z i j : V}
open Davis617
lemma economic_total (low : ∀ x ∈ X, d ≤ deg G X x) (c : IndepCap G X s)
    (ok : ∃ I ⊆ X, G.IsIndepSet (I:Set V) ∧ I.card = s ∧ (∑ i ∈ I, sur G X d i) ≤ u) :
    ∃ I : Finset V, I.card = s ∧ Economy G X I d u ∧ (∑ i ∈ I, sur G X d i) ≤ u := by
  let z := sur G X d
  let S := X.powerset.filter fun (I : Finset V) => G.IsIndepSet (I:Set V) ∧ I.card = s ∧ (∑ i ∈ I, z i) ≤ u
  have ne : S.Nonempty := by
    obtain ⟨I,hI,e⟩ := ok
    exact ⟨I,mem_filter.mpr ⟨mem_powerset.mpr hI,e⟩⟩
  obtain ⟨I,hi,best⟩ := S.exists_min_image (fun I => ∑ i ∈ I, z i) ne
  obtain ⟨sub,ind,n,t⟩ := mem_filter.mp hi
  have sb := mem_powerset.mp sub
  refine ⟨I,n,⟨⟨sb,ind,by rwa [n]⟩,low,?_,?_⟩,t⟩
  · exact fun _ hi => (single_le_sum (f:=z) (fun _ _ => Nat.zero_le _) hi).trans t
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
    · rw [sum_insert m]
      exact le_trans (Nat.add_le_add_right cheaper.le _) (by rw [add_sum_erase _ _ hi]; exact t)
  have b := best _ h
  simp only [sum_insert m] at b
  have e := sum_erase_add I z hi
  omega
lemma strong_remove (C : Palette G r) (sub : A ⊆ X) (hi : ∀ x ∈ X \ A, d ≤ deg G X x) :
    mass G A + (2*d+1)*(X \ A).card + 2*(r-1)*(X \ A).card ≤
      mass G X + (X \ A).card^2 + 2*(r-1)*r := by
  have m := C.small_mass (X \ A)
  have z := mass_compl G (X \ A)
  have a := part_cnt G (show X \ A ⊆ X from sdiff_subset)
  rw [Finset.sdiff_sdiff_eq_self sub] at a
  have c := cnt_sum G (X \ A) X d hi
  linarith only [m,z,a,c]
lemma cheap_or_total (M : Core G 16 X 6) (low : ∀ x ∈ X, 17 ≤ deg G X x)
    (base : At G 16 X 5 80 105 0) :
    (∃ I : Finset V, I.card=6 ∧ Economy G X I 17 2) ∨
    (∃ I : Finset V, I.card=6 ∧ Economy G X I 17 3 ∧ (∑ i ∈ I, sur G X 17 i) ≤ 3) := by
  let S := sur G X 17
  let T := X.filter fun x => deg G X x ≤ 19
  by_cases y : IndepCap G T 5
  · right
    have n : X.card=97 := M.n
    have cost := M.pay
    have u : (∑ x ∈ X, S x) ≤ 63 := by
      have b := sur_sum low
      unfold S; omega
    have high (x : V) (hx : x ∈ X \ T) : 20 ≤ deg G X x := by
      obtain ⟨s,w⟩ := mem_sdiff.mp hx
      have : ¬ deg G X x ≤ 19 := fun h => w (mem_filter.mpr ⟨s,h⟩)
      omega
    have st : T ⊆ X := filter_subset ..
    have a := M.strict (b:=5) (by decide) T st y
    have t := card_sdiff_add_card_eq_card st
    have h : 19 ≤ (X \ T).card := by
      have v := strong_remove M.pal st high
      by_contra! e
      rcases (show (X \ T).card=17 ∨ (X \ T).card=18 by omega) with eq|eq
      · have j := base _ st (by omega) y
        rw [eq] at v
        omega
      have j := short5_again M.pal (by decide) M.cl _ st (by omega) y
      rw [eq] at v
      omega
    let L := X.filter fun x => S x = 0
    let W := X.filter fun x => S x ≤ 3
    have l : L ⊆ X := filter_subset ..
    have w : W ⊆ X := filter_subset ..
    have left : 72 ≤ L.card := by
      have e : ∀ v ∈ X, (if v ∈ X \ L then 1 else 0) + (if v ∈ X \ T then 2 else 0) ≤ S v := by
        intro v hv
        simp only [L,T,S,sur,mem_sdiff,mem_filter,hv,true_and]
        split_ifs <;> omega
      have q := sum_le_sum e
      rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
        inter_eq_right.mpr sdiff_subset,inter_eq_right.mpr sdiff_subset,
        sum_const,sum_const,smul_eq_mul,smul_eq_mul] at q
      have z := card_sdiff_add_card_eq_card l
      omega
    have right : 91 ≤ W.card := by
      have e : ∀ v ∈ X, (if v ∈ X \ W then 1 else 0) + (if v ∈ X \ T then 3 else 0) ≤ S v := by
        intro v hv
        simp only [W,T,S,sur,mem_sdiff,mem_filter,hv,true_and]
        split_ifs <;> omega
      have q := sum_le_sum e
      rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
        inter_eq_right.mpr sdiff_subset,inter_eq_right.mpr sdiff_subset,
        sum_const,sum_const,smul_eq_mul,smul_eq_mul] at q
      have z := card_sdiff_add_card_eq_card w
      omega
    apply economic_total low M.cap
    have more : ¬IndepCap G L 4 := by
      intro e
      have b := M.strict (b:=4) (by decide) _ l e
      omega
    unfold IndepCap at more
    push Not at more
    obtain ⟨I,si,ind,sz⟩ := more
    have le : I.card ≤ 5 := y _ (si.trans (fun v hv =>
      mem_filter.mpr ⟨l hv,by have a := (mem_filter.mp hv).2; unfold S sur at a; omega⟩)) ind
    have sz' : I.card=5 := by omega
    have sw : I ⊆ W := si.trans (fun v hv =>
      mem_filter.mpr ⟨l hv,(mem_filter.mp hv).2.le.trans (by decide)⟩)
    have lo : ∀ i ∈ I, S i = 0 := fun _ hi => (mem_filter.mp (si hi)).2
    have v : ∃ x ∈ W \ I, ∀ i ∈ I, ¬G.Adj x i := by
      by_contra! no
      have q : (W \ I).card * 1 ≤ cnt G (W \ I) I :=
        cnt_sum G _ _ _ (fun x hx => by obtain ⟨i,hi,adj⟩ := no x hx; exact deg_le_of_mem adj hi)
      rw [symm_cnt,card_sdiff_of_subset sw] at q
      have z := cnt_mono G (Subset.rfl : I ⊆ I) (show W \ I ⊆ X from sdiff_subset.trans w)
      have v := cnt_ub G I X 17 (fun i hi => by have p := lo i hi; unfold S sur at p; omega)
      omega
    obtain ⟨x,hx,o⟩ := v
    obtain ⟨xw,out⟩ := mem_sdiff.mp hx
    refine ⟨insert x I,insert_subset_iff.mpr ⟨w xw,si.trans l⟩,indep_insert ind o,?_,?_⟩
    · rw [card_insert_of_notMem out,sz']
    rw [sum_insert out,sum_eq_zero lo,Nat.add_zero]
    exact (mem_filter.mp xw).2
  exact .inl (econ_exists low M.cap y)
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
lemma six_mono (c : IndepCap G X s) (h : s ≤ 6) : IndepCap G X 6 :=
  fun I hi i => (c I hi i).trans h
lemma cap3_16 (C : Palette G 16) (k : CliqueCap G X 15)
    (f : Few G X 16 4) : Limit G X 3 46 := by
  intro Y sy i
  by_contra! big
  have bound := three_short_limit C (by decide) k Y sy i
  have n : Y.card=47 := by omega
  have m := C.pay Y 2
  rw [n] at m
  have cost : mass G Y ≤ 782 := by omega
  have L : Limit G X 2 30 := limit_two_few C (by decide) k f.weaker
  have lo := lower_from_cap (d:=16) i L sy (by omega)
  have p : PairBound G Y 15 := i.pair_bound (fun A ha h => k _ (ha.trans sy) h.one_clique)
  obtain ⟨I,sz,ec⟩ := econ_exists lo i (layers_avail (u:=1) lo (L.mono sy) (by omega))
  obtain ⟨F,h⟩ := realize_pick dtightThree C (k.mono sy) (f.mono sy) (by decide) p
    n (show mass G Y ≤ 16*Y.card+30 by omega) (by decide) (by simp [dtightThree,n])
    (by decide) (by decide) sz ec
  refine tightThreeElim (h.hard (f.mono sy) (six_mono i (by decide)) ?_ ?_)
  · intro _ one j hj e
    exact ec.toBase.three_ban C (f.mono sy) (k.mono sy) n cost sz one hj e F
  exact fun _ => ec.toBase.three_cost C (f.mono sy) (k.mono sy) n cost sz
lemma cap4_16 (C : Palette G 16) (k : CliqueCap G X 15)
    (f : Few G X 16 4) : At G 16 X 4 64 90 0 ∧ At G 16 X 4 63 50 0 := by
  have L : Limit G X 2 30 := limit_two_few C (by decide) k f.weaker
  have T := cap3_16 C k f
  constructor
  · intro Y sy n i
    by_contra! cheap
    have lo := lower_from_cap (d:=17) i T sy (by omega)
    have p := i.pair_bound (L.mono sy)
    obtain ⟨I,sz,ec⟩ := econ_exists lo i (layers_avail (u:=1) lo (T.mono sy) (by omega))
    obtain ⟨F,h⟩ := realize_pick dtightFour C (k.mono sy) (f.mono sy) (by decide) p
      n (show mass G Y ≤ 17*Y.card+25 by omega) (by decide) (by simp [dtightFour,n])
      (by decide) (by decide) sz ec
    exact tightFourElim (h.hard (f.mono sy) (six_mono i (by decide))
      (by intro e; exact absurd e (by decide)) (by intro e; exact absurd e (by decide)))
  · intro Y sy n i
    by_contra! cheap
    have lo := lower_from_cap (d:=16) i T sy (by omega)
    have p := i.pair_bound (L.mono sy)
    obtain ⟨I,sz,ec⟩ := econ_exists lo i (layers_avail (u:=2) lo (T.mono sy) (by omega))
    obtain ⟨F,h⟩ := realize_pick dtightOff C (k.mono sy) (f.mono sy) (by decide) p
      n (show mass G Y ≤ 16*Y.card+49 by omega) (by decide) (by simp [dtightOff,n])
      (by decide) (by decide) sz ec
    exact tightOffElim (h.hard (f.mono sy) (six_mono i (by decide))
      (by intro e; exact absurd e (by decide)) (fun _ => Realizes.qpos h (f.mono sy)))
lemma cap5_16 (C : Palette G 16) (k : CliqueCap G X 15)
    (f : Few G X 16 4) : At G 16 X 5 80 105 0 := by
  obtain ⟨base,off⟩ := cap4_16 C k f
  intro Y sy n i
  by_contra! cheap
  have l : Limit G X 4 64 := C.limit_four (by decide) X
  have r : Limit G X 3 47 := three_short_limit C (by decide) k
  have p : PairBound G Y 47 := i.pair_bound (r.mono sy)
  have lo (x : V) (hx : x ∈ Y) : 17 ≤ deg G Y x := by
    obtain ⟨v,hv,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
    have a := block_subset G hv
    have sub := (sdiff_subset (t:=block G Y v)).trans sy
    have m := card_sdiff_add_card_eq_card a
    have b := block_card G Y v
    have c := i.delete_block hv
    have g := lower_from_cap (d:=15) i l sy (by omega) v hv
    have y := low _ hx
    by_contra! small
    rcases (show deg G Y v=15 ∨ deg G Y v=16 by omega) with e|e
    · have cost := two_cost (r:=16) (k.mono sy) (by decide) p a (by omega)
        (fun v' hv' => by have := low _ (a hv'); omega)
      have t := base _ sub (by omega) c
      omega
    have cost := four_cost C (by decide) (k.mono sy) p a (by omega)
      (fun v' hv' => by have := low _ (a hv'); omega)
    have t := off _ sub (by omega) c
    omega
  obtain ⟨I,sz,ec⟩ := econ_exists lo i (layers_avail (u:=1) lo (l.mono sy) (by omega))
  obtain ⟨F,h⟩ := realize_pick dtightFive C (k.mono sy) (f.mono sy) (by decide) p
    n (show mass G Y ≤ 17*Y.card+24 by omega) (by decide) (by simp [dtightFive,n])
    (by decide) (by decide) sz ec
  exact tightFiveElim (h.hard (f.mono sy) (six_mono i (by decide))
    (by intro e; exact absurd e (by decide)) (by intro e; exact absurd e (by decide)))
lemma no_core_16 (M : Core G 16 X a) : False := by
  have eq := M.six_16
  subst a
  have n : X.card=97 := M.n
  have f := M.four_missing (by decide)
  have base := cap5_16 M.pal M.cl f
  have pay := M.pay
  have p : PairBound G X 64 := M.cap.pair_bound (M.strict (b:=4) (by decide))
  have lo (x : V) (hx : x ∈ X) : 17 ≤ deg G X x := by
    by_contra! small
    have g := M.mindeg hx
    have b := block_subset G hx
    have m := card_sdiff_add_card_eq_card b
    have k := block_card G X x
    have c := M.cap.delete_block hx
    have cost := four_cost M.pal (by decide) M.cl p b (by omega)
      (fun _ hv => M.mindeg (b hv))
    have t := base _ sdiff_subset (by omega) c
    omega
  rcases cheap_or_total M lo base with ⟨I,sz,ec⟩|⟨I,sz,ec,sum⟩
  · obtain ⟨F,h⟩ := realize_pick dtightSix M.pal M.cl f (by decide) p
      n (show mass G X ≤ 17*X.card+63 by omega) (by decide) (by simp [dtightSix,n])
      (by decide) (by decide) sz ec
    exact tightSixElim (h.hard f M.cap
      (by intro e; exact absurd e (by decide)) (by intro e; exact absurd e (by decide)))
  obtain ⟨F,h⟩ := realize_pick dtightExtra M.pal M.cl f (by decide) p
    n (show mass G X ≤ 17*X.card+63 by omega) (by decide) (by simp [dtightExtra,n])
    (by decide) (by decide) sz ec
  exact tightExtraElim (h.hard f M.cap
    (by intro e; exact absurd e (by decide)) (by intro e; exact absurd e (by decide))) sum
theorem through_sixteen (r : ℕ) (hr : 3 ≤ r) (le : r ≤ 16) {W : Type} [Fintype W]
    (hn : Fintype.card W = r^2+1) (coloring : Sym2 W → Fin r) :
    ∃ (S : Finset W) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  by_cases six : r ≤ 15
  · exact through_fifteen r hr six hn coloring
  change Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨_,_,_,M⟩ := get_core (by omega) hn _ no
  have eq : r=16 := by omega
  subst r
  exact no_core_16 M
end
end Local617
end Bounty

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R5.H1 := by
  intro r hr ur V _ _ hV coloring
  exact Bounty.Local617.through_sixteen r hr (by omega) hV coloring
