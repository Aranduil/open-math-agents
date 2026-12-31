import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R2
import Mathlib

/-! For this block of the upstream A1 catalogue, the two remaining hypotheses
cover charts with all support points on a five-secant and charts with an
uncovered support point, respectively. Explicit certificates rule out the
other charts before this split. The A1/A2 stages follow Lam's search as
described by Bright, Cheung, Stevens, Kotsireas and Ganesh (arXiv:2012.04715).
Representative indices here follow the imported registry's order. -/

open Finset

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R2_H2_R2

def H1 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧
      ∃ (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111),
        (∀ i, k S (a i) = 5) ∧ (∀ j, s j ∈ S) ∧
        let C := fun j => univ.filter fun i => incidence (a i) (s j) = true
        let reps : List Nat := [0x201161668, 0x600161668, 0x1010000161668, 0x100000000161668, 0x1011000061668]
        ∃ k ∈ reps, ∃ e : Equiv.Perm (Fin 6),
          ((univ.filter fun j => 2 ≤ (C j).card).image C) =
            ((univ.filter fun m : Fin 64 => k.testBit m.val).image fun m =>
              (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e)

def H2 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧
      ∃ (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111),
        (∀ i, k S (a i) = 5) ∧ (∀ j, s j ∈ S) ∧
        let C := fun j => univ.filter fun i => incidence (a i) (s j) = true
        let reps : List Nat := [0x1601161668, 0x11601161668, 0x1011601161668, 0x100001600161668, 0x10600161668, 0x1010600161668, 0x100000600161668, 0x1010200161668, 0x100000200161668, 0x100001200061668]
        ∃ k ∈ reps, ∃ e : Equiv.Perm (Fin 6),
          ((univ.filter fun j => 2 ≤ (C j).card).image C) =
            ((univ.filter fun m : Fin 64 => k.testBit m.val).image fun m =>
              (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e)


section TriangleBounds

variable (w : Fin 19 → Nat) (B : Fin 37 → Finset (Fin 19))
variable (size : ∀ b, (B b).card = 3)
variable (cover : ∀ p q, p ≠ q → w p &&& w q = 0 → ∃! b, p ∈ B b ∧ q ∈ B b)
variable (legal : ∀ b p q, p ≠ q → p ∈ B b → q ∈ B b → w p &&& w q = 0)

include size cover

/-- Each of the 37 triples covers at most two edges across any cut. -/
theorem cut_bound (U : Finset (Fin 19)) :
    (((U ×ˢ (univ \ U)).filter fun e => w e.1 &&& w e.2 = 0).card) ≤ 74 := by
  let crosses (b : Fin 37) := (B b ∩ U) ×ˢ (B b \ U)
  have sub : ((U ×ˢ (univ \ U)).filter fun e => w e.1 &&& w e.2 = 0) ⊆ univ.biUnion crosses := by
    intro e he
    obtain ⟨he, hbits⟩ := mem_filter.mp he
    obtain ⟨hp, hq⟩ := mem_product.mp he
    have hout := (mem_sdiff.mp hq).2
    have ne : e.1 ≠ e.2 := fun eq => hout (eq ▸ hp)
    obtain ⟨b, ⟨hb, hc⟩, _⟩ := cover _ _ ne hbits
    exact mem_biUnion.mpr ⟨b, mem_univ _, mem_product.mpr ⟨mem_inter.mpr ⟨hb,hp⟩,
      mem_sdiff.mpr ⟨hc,hout⟩⟩⟩
  have bound (b : Fin 37) : (crosses b).card ≤ 2 := by
    have total := card_sdiff_add_card_inter (B b) U
    rw [size] at total
    change ((B b ∩ U) ×ˢ (B b \ U)).card ≤ 2
    rw [card_product]
    have cases : (B b ∩ U).card = 0 ∨ (B b ∩ U).card = 1 ∨
        (B b ∩ U).card = 2 ∨ (B b ∩ U).card = 3 := by omega
    rcases cases with h | h | h | h <;> rw [h] <;> omega
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 2 (fun b _ => bound b)).trans (by decide))

include legal

/-- In the pencil at p, each neighbor has a unique partner on its triple. -/
theorem partner_bound (p : Fin 19) (X Y : Finset (Fin 19))
    (edges : ∀ x ∈ X, p ≠ x ∧ w p &&& w x = 0)
    (partners : ∀ x ∈ X, ∀ y, y ≠ p → y ≠ x → w p &&& w y = 0 → w x &&& w y = 0 → y ∈ Y) :
    X.card ≤ Y.card := by
  classical
  have select (x : ↥X) : ∃ (b : Fin 37) (y : Fin 19), y ≠ p ∧ y ≠ x.val ∧ y ∈ Y ∧
      B b = {p,x.val,y} := by
    obtain ⟨ne, bits⟩ := edges _ x.property
    obtain ⟨b, ⟨bp,bx⟩, _⟩ := cover _ _ ne bits
    have small : ({p,x.val} : Finset (Fin 19)).card < (B b).card := by simp [ne, size]
    obtain ⟨y, byb, out⟩ := exists_mem_notMem_of_card_lt_card small
    simp only [mem_insert, mem_singleton, not_or] at out
    have good := partners _ x.property y out.1 out.2
      (legal b _ _ (Ne.symm out.1) bp byb) (legal b _ _ (Ne.symm out.2) bx byb)
    refine ⟨b, y, out.1, out.2, good, (eq_of_subset_of_card_le ?_ ?_).symm⟩
    · exact insert_subset bp (insert_subset bx (singleton_subset_iff.mpr byb))
    · rw [size, card_insert_of_notMem (by simpa using And.intro ne (Ne.symm out.1)),
        card_insert_of_notMem (by simpa using Ne.symm out.2), card_singleton]
  choose block mate hp hx hy hblock using select
  apply card_le_card_of_injective (f := fun x : ↥X => (⟨mate x, hy x⟩ : ↥Y))
  intro x z same
  have eq : mate x = mate z := congrArg Subtype.val same
  have bx : p ∈ B (block x) ∧ mate x ∈ B (block x) := by simp [hblock]
  have bz : p ∈ B (block z) ∧ mate x ∈ B (block z) := by rw [eq]; simp [hblock]
  have bits := legal _ _ _ (hp x).symm bx.1 bx.2
  have line := (cover _ _ (hp x).symm bits).unique bx bz
  have mem : x.val ∈ B (block z) := line ▸ (by simp [hblock] : x.val ∈ B (block x))
  rw [hblock] at mem
  simp only [mem_insert, mem_singleton] at mem
  exact Subtype.ext ((mem.resolve_left (edges _ x.property).1.symm).resolve_right
    (fun h => hx x (eq.trans h.symm)))

end TriangleBounds
/-- Columns containing at least two heavy lines occur at most once. The
singleton multiplicities then follow from row sums, and the zero multiplicity
from the total of nineteen columns. -/
theorem relabel_columns (A D : Fin 19 → Finset (Fin 6))
    (large : (univ.filter fun j => 2 ≤ (A j).card).image A =
             (univ.filter fun j => 2 ≤ (D j).card).image D)
    (injA : ∀ i j, 2 ≤ (A i).card → A i = A j → i = j)
    (injD : ∀ i j, 2 ≤ (D i).card → D i = D j → i = j)
    (rows : ∀ a, (univ.filter fun j => a ∈ A j).card = (univ.filter fun j => a ∈ D j).card) :
    ∃ e : Equiv.Perm (Fin 19), ∀ j, A (e j) = D j := by
  classical
  let N (C : Fin 19 → Finset (Fin 6)) (v : Finset (Fin 6)) := (univ.filter fun j => C j = v).card
  have largeCount (v : Finset (Fin 6)) (hv : 2 ≤ v.card) : N A v = N D v := by
    have value (C : Fin 19 → Finset (Fin 6))
        (inj : ∀ i j, 2 ≤ (C i).card → C i = C j → i = j) :
        N C v = if v ∈ (univ.filter fun j => 2 ≤ (C j).card).image C then 1 else 0 := by
      have bound : N C v ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        have a := (mem_filter.mp hi).2
        have b := (mem_filter.mp hj).2
        exact inj i j (a.symm ▸ hv) (a.trans b.symm)
      split_ifs with h
      · obtain ⟨i, _, eq⟩ := mem_image.mp h
        have pos : 0 < N C v := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,eq⟩⟩
        omega
      · apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have eq := (mem_filter.mp hi).2
        exact h (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _, eq.symm ▸ hv⟩,eq⟩)
    rw [value A injA, value D injD, large]
  have nonemptyCount (v : Finset (Fin 6)) (hv : v.Nonempty) : N A v = N D v := by
    by_cases big : 2 ≤ v.card
    · exact largeCount v big
    obtain ⟨a, ha⟩ := hv
    have single : v = {a} := eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx =>
      card_le_one_iff.mp (by omega : v.card ≤ 1) hx ha⟩
    subst v
    let containing := univ.filter fun s : Finset (Fin 6) => a ∈ s
    have inside : {a} ∈ containing := by simp [containing]
    have sumEq : ∑ s ∈ containing, N A s = ∑ s ∈ containing, N D s := by
      simpa [N, containing, sum_card_fiberwise_eq_card_filter] using rows a
    have rest : ∑ s ∈ containing.erase {a}, N A s = ∑ s ∈ containing.erase {a}, N D s := by
      apply sum_congr rfl
      intro s hs
      obtain ⟨ne,mem⟩ := mem_erase.mp hs
      have h := (mem_filter.mp mem).2
      apply largeCount
      by_contra! small
      exact ne (eq_singleton_iff_unique_mem.mpr ⟨h, fun x hx => card_le_one_iff.mp (by omega) hx h⟩)
    have sA := sum_erase_add containing (N A) inside
    have sD := sum_erase_add containing (N D) inside
    omega
  have counts (v : Finset (Fin 6)) : N A v = N D v := by
    rcases v.eq_empty_or_nonempty with rfl | hv
    · have totals (C : Fin 19 → Finset (Fin 6)) : ∑ s, N C s = 19 := by
        simp [N, sum_card_fiberwise_eq_card_filter]
      have rest : ∑ s ∈ univ.erase ∅, N A s = ∑ s ∈ univ.erase ∅, N D s := by
        apply sum_congr rfl
        intro s hs
        exact nonemptyCount s (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1)
      have sA := sum_erase_add univ (N A) (mem_univ (∅ : Finset (Fin 6)))
      have sD := sum_erase_add univ (N D) (mem_univ (∅ : Finset (Fin 6)))
      have := totals A
      have := totals D
      omega
    · exact nonemptyCount v hv
  let fiber (v : Finset (Fin 6)) : {j // D j = v} ≃ {j // A j = v} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using (counts v).symm)
  let e := (Equiv.sigmaFiberEquiv D).symm.trans
    ((Equiv.sigmaCongrRight fiber).trans (Equiv.sigmaFiberEquiv A))
  exact ⟨e, fun j => (fiber (D j) ⟨j,rfl⟩).property⟩

/-- Match the registry's unlabelled set of shared columns with an explicitly
labelled 19-point chart. Relabeling preserves the graph of uncovered pairs. -/
theorem align_chart (C : Fin 19 → Finset (Fin 6)) (e : Equiv.Perm (Fin 6))
    (k : Nat) (W : List Nat)
    (row5 : ∀ i, (univ.filter fun j => i ∈ C j).card = 5)
    (meet : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1)
    (key : ((univ.filter fun j => 2 ≤ (C j).card).image C) =
      (univ.filter fun m : Fin 64 => k.testBit m.val).image
        (fun m => (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e))
    (cert : let D := fun p : Fin 19 => univ.filter fun i : Fin 6 => (W.getD p.val 0).testBit i.val
      (univ.filter fun j => 2 ≤ (D j).card).image D =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => univ.filter fun i : Fin 6 => m.val.testBit i.val) ∧
      (∀ i, (univ.filter fun j => i ∈ D j).card = 5) ∧
      (∀ i j, 2 ≤ (D i).card → D i = D j → i = j) ∧
      ∀ p q, W.getD p.val 0 &&& W.getD q.val 0 = 0 ↔ Disjoint (D p) (D q)) :
    ∃ f : Equiv.Perm (Fin 19), (∀ p i, e i ∈ C (f p) ↔ (W.getD p.val 0).testBit i.val = true) ∧
      ∀ p q, W.getD p.val 0 &&& W.getD q.val 0 = 0 ↔
      Disjoint (C (f p)) (C (f q)) := by
  classical
  let D := fun p : Fin 19 => univ.filter fun i : Fin 6 => (W.getD p.val 0).testBit i.val
  let A := fun p : Fin 19 => (C p).image e.symm
  obtain ⟨bigD, rowsD, injD, disjD⟩ := cert
  have sizeA (p : Fin 19) : (A p).card = (C p).card := card_image_of_injective _ e.symm.injective
  have bigA : (univ.filter fun p => 2 ≤ (A p).card).image A =
      ((univ.filter fun p => 2 ≤ (C p).card).image C).image (fun T => T.image e.symm) := by
    simp only [sizeA, image_image, A, Function.comp_def]
  have big : (univ.filter fun j => 2 ≤ (A j).card).image A =
      (univ.filter fun j => 2 ≤ (D j).card).image D := by
    rw [bigA, key, bigD, image_image]
    apply image_congr
    intro m _
    simp [image_image, Function.comp_def]
  have injA (i j : Fin 19) (hi : 2 ≤ (A i).card) (eq : A i = A j) : i = j := by
    by_contra ne
    have ec : C i = C j := image_injective e.symm.injective eq
    have h := meet i j ne
    rw [← ec, inter_self] at h
    rw [sizeA] at hi
    omega
  have memA (a : Fin 6) (p : Fin 19) : a ∈ A p ↔ e a ∈ C p := by
    constructor
    · intro ha
      obtain ⟨z,hz,eq⟩ := mem_image.mp ha
      simpa [← eq] using hz
    · intro ha
      exact mem_image.mpr ⟨e a, ha, e.symm_apply_apply a⟩
  have rows (a : Fin 6) : (univ.filter fun j => a ∈ A j).card = (univ.filter fun j => a ∈ D j).card := by
    rw [rowsD, ← row5 (e a)]
    simp only [memA]
  obtain ⟨f,hf⟩ := relabel_columns A D big injA injD rows
  refine ⟨f, ?_, fun p q => (disjD p q).trans ?_⟩
  · intro p i
    rw [← memA i (f p), hf p]
    simp [D]
  change Disjoint (D p) (D q) ↔ _
  rw [← hf, ← hf]
  exact disjoint_image e.symm.injective

/-- Restrict all lines to the 19 marked points. The pairs missed by the six
five-secants must be covered exactly once by the 37 three-secants. -/
theorem extract_triangles (w : Fin 19 → Nat) (K : Fin 111 → Finset (Fin 19))
    (sizes : ∀ l, (K l).card = 1 ∨ (K l).card = 3 ∨ (K l).card = 5)
    (count : (univ.filter fun l => (K l).card = 3).card = 37)
    (join : ∀ p q : Fin 19, p ≠ q → ∃! l, p ∈ K l ∧ q ∈ K l)
    (gap : ∀ p q, w p &&& w q = 0 ↔ ∀ l, (K l).card = 5 → ¬ (p ∈ K l ∧ q ∈ K l)) :
    ∃ B : Fin 37 → Finset (Fin 19), (∀ b, (B b).card = 3) ∧
      (∀ p q, p ≠ q → w p &&& w q = 0 → ∃! b, p ∈ B b ∧ q ∈ B b) ∧
      ∀ b p q, p ≠ q → p ∈ B b → q ∈ B b → w p &&& w q = 0 := by
  classical
  let T := univ.filter fun l => (K l).card = 3
  let e : Fin 37 ≃ ↥T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact count)).symm
  have three (b : Fin 37) : (K (e b).val).card = 3 := (mem_filter.mp (e b).property).2
  refine ⟨fun b => K (e b).val, three, ?_, ?_⟩
  · intro p q ne h
    obtain ⟨l, ⟨hp,hq⟩, only⟩ := join p q ne
    have size : (K l).card = 3 := by
      rcases sizes l with one | yes | five
      · exact (ne (card_le_one.mp one.le p hp q hq)).elim
      · exact yes
      · exact ((gap p q).mp h l five ⟨hp,hq⟩).elim
    let t : ↥T := ⟨l, mem_filter.mpr ⟨mem_univ _, size⟩⟩
    refine ⟨e.symm t, by simpa [t] using And.intro hp hq, ?_⟩
    intro b hb
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (only _ hb)
  · intro b p q ne hp hq
    apply (gap p q).mpr
    intro l hl both
    have same := (join p q ne).unique (show p ∈ K (e b).val ∧ q ∈ K (e b).val from ⟨hp,hq⟩) both
    have := three b
    rw [same, hl] at this
    contradiction

private theorem covers_finset {m n : Nat} (s : Fin m ↪ Fin n) (S : Finset (Fin n))
    (size : S.card = m) (incl : ∀ j, s j ∈ S) : univ.image s = S := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr (fun j _ => incl j)
  · simp [card_image_of_injective _ s.injective, size]

private theorem count_section (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (s : Fin 19 ↪ Fin 111) (size : S.card = 19) (incl : ∀ j, s j ∈ S) (l : Fin 111) :
    (univ.filter fun j => I l (s j) = true).card = (S.filter fun p => I l p = true).card := by
  rw [← covers_finset s S size incl, filter_image, card_image_of_injective _ s.injective]

/-- Convert the registry's incidence profile, including arbitrary labels on rows
and support points, to a triangle decomposition of a fixed labelled graph. -/
theorem triangles_of_profile (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111)
    (size : S.card = 19) (incl : ∀ j, s j ∈ S)
    (join : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true)
    (sizes : ∀ l, let z := (S.filter fun p => I l p = true).card; z = 1 ∨ z = 3 ∨ z = 5)
    (threes : (univ.filter fun l => (S.filter fun p => I l p = true).card = 3).card = 37)
    (fives : (univ.filter fun l => (S.filter fun p => I l p = true).card = 5).card = 6)
    (ha : ∀ i, (S.filter fun p => I (a i) p = true).card = 5)
    (k : Nat) (W : List Nat) (e : Equiv.Perm (Fin 6))
    (rep : let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
      ((univ.filter fun j => 2 ≤ (C j).card).image C) =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e))
    (cert : let D := fun p : Fin 19 => univ.filter fun i : Fin 6 => (W.getD p.val 0).testBit i.val
      (univ.filter fun j => 2 ≤ (D j).card).image D =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => univ.filter fun i : Fin 6 => m.val.testBit i.val) ∧
      (∀ i, (univ.filter fun j => i ∈ D j).card = 5) ∧
      (∀ i j, 2 ≤ (D i).card → D i = D j → i = j) ∧
      ∀ p q, W.getD p.val 0 &&& W.getD q.val 0 = 0 ↔ Disjoint (D p) (D q)) :
    let w := fun p : Fin 19 => W.getD p.val 0
    ∃ B : Fin 37 → Finset (Fin 19), (∀ b, (B b).card = 3) ∧
      (∀ p q, p ≠ q → w p &&& w q = 0 → ∃! b, p ∈ B b ∧ q ∈ B b) ∧
      ∀ b p q, p ≠ q → p ∈ B b → q ∈ B b → w p &&& w q = 0 := by
  classical
  let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
  have row5 (i : Fin 6) : (univ.filter fun j => i ∈ C j).card = 5 := by
    simpa [C] using (count_section I S s size incl (a i)).trans (ha i)
  have meet (p q : Fin 19) (ne : p ≠ q) : (C p ∩ C q).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have atBoth (z : Fin 6) (hz : z ∈ C p ∩ C q) : I (a z) (s p) = true ∧ I (a z) (s q) = true := by
      simpa [C] using hz
    exact a.injective ((join _ _ (fun eq => ne (s.injective eq))).unique (atBoth i hi) (atBoth j hj))
  obtain ⟨f, _, gap⟩ := align_chart C e k W row5 meet rep cert
  let u : Fin 19 ↪ Fin 111 := f.toEmbedding.trans s
  let K := fun l : Fin 111 => univ.filter fun p : Fin 19 => I l (u p) = true
  have ks (l : Fin 111) : (K l).card = (S.filter fun p => I l p = true).card :=
    count_section I S u size (fun j => incl (f j)) l
  have heavy := covers_finset a (univ.filter fun l => (S.filter fun p => I l p = true).card = 5)
    fives (fun i => mem_filter.mpr ⟨mem_univ _,ha i⟩)
  apply extract_triangles _ K (fun l => by rw [ks]; exact sizes l) (by simpa only [ks] using threes)
  · intro p q ne
    simpa [K] using join (u p) (u q) (fun eq => ne (u.injective eq))
  · intro p q
    rw [gap, disjoint_left]
    constructor
    · intro nogroup l hl both
      have hm : l ∈ univ.image a := by rw [heavy]; exact mem_filter.mpr ⟨mem_univ _, (ks l) ▸ hl⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp hm
      exact nogroup (a := i) (by simpa [K,C,u] using both.1) (by simpa [K,C,u] using both.2)
    · intro nogroup i ip iq
      exact nogroup (a i) ((ks _).trans (ha i)) ⟨by simpa [K,C,u] using ip, by simpa [K,C,u] using iq⟩

/-- Listed in the registry's A1 order. Each row lists the six-bit column
masks of the 19 support points after relabeling. -/
theorem excluded_layouts (W : List Nat) (listed : W ∈ ([
      [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 40, 2, 4, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 48, 4, 4, 8, 8, 16, 16, 32, 32],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 52, 4, 8, 8, 16, 16, 32, 32, 0],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 36, 48, 2, 4, 8, 8, 16, 16, 32, 32],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 52, 2, 4, 8, 8, 16, 16, 32, 32, 32]] : List (List Nat))) :
    let w := fun p : Fin 19 => W.getD p.val 0
    ¬ ∃ B : Fin 37 → Finset (Fin 19), (∀ b, (B b).card = 3) ∧
      (∀ p q, p ≠ q → w p &&& w q = 0 → ∃! b, p ∈ B b ∧ q ∈ B b) ∧
      ∀ b p q, p ≠ q → p ∈ B b → q ∈ B b → w p &&& w q = 0 := by
  dsimp only
  rintro ⟨B, size, cover, legal⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  -- Registry entry 12, 0x10200161668.
  · exact absurd (cut_bound _ B size cover {0, 1, 2, 6, 7, 8, 11, 12, 14, 15}) (by decide)
  -- Registry entry 17, 0x1000600061668.
  · exact absurd (cut_bound _ B size cover {0, 1, 2, 3, 4, 5, 11, 12, 13, 14}) (by decide)
  -- Registry entry 18, 0x10000600061668.
  · have bound := partner_bound _ B size cover legal 10 {3, 4} {18} (by decide) (by decide)
    exact absurd bound (by decide)
  -- Registry entry 19, 0x1001200061668.
  · exact absurd (cut_bound _ B size cover {0, 1, 2, 3, 4, 5, 11, 12, 13, 14}) (by decide)
  -- Registry entry 21, 0x10000200061668.
  · have bound := partner_bound _ B size cover legal 4 {9} ∅ (by decide) (by decide)
    exact absurd bound (by decide)

/-- These shared-column keys admit no weight-19 plane incidence profile, for any
choice of the six labels or any embedding of the nineteen support points. -/
theorem reject_triangle_keys
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111)
    (size : S.card = 19) (incl : ∀ j, s j ∈ S)
    (join : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true)
    (sizes : ∀ l, let z := (S.filter fun p => I l p = true).card; z = 1 ∨ z = 3 ∨ z = 5)
    (threes : (univ.filter fun l => (S.filter fun p => I l p = true).card = 3).card = 37)
    (fives : (univ.filter fun l => (S.filter fun p => I l p = true).card = 5).card = 6)
    (ha : ∀ i, (S.filter fun p => I (a i) p = true).card = 5)
    (k : Nat) (e : Equiv.Perm (Fin 6))
    (rep : let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
      ((univ.filter fun j => 2 ≤ (C j).card).image C) =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e))
    (bad : k ∈ ([0x10200161668, 0x1000600061668, 0x10000600061668, 0x1001200061668, 0x10000200061668] : List Nat)) : False := by
  obtain ⟨W,listed,hcert⟩ : ∃ W ∈ ([
      [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 40, 2, 4, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 48, 4, 4, 8, 8, 16, 16, 32, 32],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 52, 4, 8, 8, 16, 16, 32, 32, 0],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 36, 48, 2, 4, 8, 8, 16, 16, 32, 32],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 52, 2, 4, 8, 8, 16, 16, 32, 32, 32]] : List (List Nat)),
      let D := fun p : Fin 19 => univ.filter fun i : Fin 6 => (W.getD p.val 0).testBit i.val
      (univ.filter fun j => 2 ≤ (D j).card).image D =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => univ.filter fun i : Fin 6 => m.val.testBit i.val) ∧
      (∀ i, (univ.filter fun j => i ∈ D j).card = 5) ∧
      (∀ i j, 2 ≤ (D i).card → D i = D j → i = j) ∧
      ∀ p q, W.getD p.val 0 &&& W.getD q.val 0 = 0 ↔ Disjoint (D p) (D q) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact ⟨[3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 40, 2, 4, 8, 16, 16, 32, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 48, 4, 4, 8, 8, 16, 16, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 52, 4, 8, 8, 16, 16, 32, 32, 0], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 12, 17, 18, 33, 36, 48, 2, 4, 8, 8, 16, 16, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 12, 17, 18, 33, 52, 2, 4, 8, 8, 16, 16, 32, 32, 32], by decide, by decide⟩
  exact excluded_layouts W listed (triangles_of_profile I S a s size incl join sizes threes fives ha k W e rep hcert)

/-- An interior point off all five-secants lies on only two lines other
than its nine three-secants. Three pairwise intersecting missing pairs of
five-secants would require three such lines through that point. -/
theorem pencil_obstruction (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (a : Fin 6 ↪ Fin 111) (p : Fin 111) (hp : p ∈ S)
    (cols : ∀ x, (univ.filter fun l => I l x = true).card = 11)
    (rp : ∀ l m, l ≠ m → ∃! x, I l x = true ∧ I m x = true)
    (cp : ∀ x y, x ≠ y → ∃! l, I l x = true ∧ I l y = true)
    (ha : ∀ i, (S.filter fun z => I (a i) z = true).card = 5)
    (empty : ∀ l, (S.filter fun z => I l z = true).card = 5 → I l p ≠ true)
    (degree : ∀ x,
      (univ.filter fun l => (S.filter fun z => I l z = true).card = 3 ∧ I l x = true).card +
      2*(univ.filter fun l => (S.filter fun z => I l z = true).card = 5 ∧ I l x = true).card =
        if x ∈ S then 9 else 4)
    (E : Fin 3 → Finset (Fin 6)) (two : ∀ t, (E t).card = 2) (distinct : Function.Injective E)
    (overlap : ∀ t u, t ≠ u → ∃ i, i ∈ E t ∧ i ∈ E u)
    (missing : ∀ t x, x ∈ S → ¬ ∀ i ∈ E t, I (a i) x = true) : False := by
  classical
  let through (j : Nat) (x : Fin 111) := univ.filter fun l => (S.filter fun z => I l z = true).card = j ∧ I l x = true
  have intersection (t : Fin 3) : ∃ x : Fin 111, x ∉ S ∧ through 5 x = (E t).image a ∧ through 3 x = ∅ := by
    obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp (two t)
    obtain ⟨x, ⟨ix,jx⟩, _⟩ := rp (a i) (a j) (fun h => ne (a.injective h))
    have allOn : ∀ k ∈ E t, I (a k) x = true := by
      intro k hk
      rw [eq, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    have out : x ∉ S := fun inside => missing t x inside allOn
    have sub : (E t).image a ⊆ through 5 x := by
      rintro l hl
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
      exact mem_filter.mpr ⟨mem_univ _,ha k,allOn k hk⟩
    have sz : ((E t).image a).card = 2 := (card_image_of_injective _ a.injective).trans (two t)
    have hd : (through 3 x).card + 2*(through 5 x).card = 4 := by simpa [through, out] using degree x
    have bound := card_le_card sub
    exact ⟨x,out,(eq_of_subset_of_card_le sub (by omega)).symm, card_eq_zero.mp (by omega)⟩
  choose q outside heavy noMed using intersection
  have qinj : Function.Injective q := by
    intro t u h
    exact distinct (image_injective a.injective ((heavy t).symm.trans ((congrArg (through 5) h).trans (heavy u))))
  choose c hits using fun t => (cp p (q t) (fun h => outside t (h ▸ hp))).exists
  have heavyHit {t : Fin 3} {i : Fin 6} (hi : i ∈ E t) : I (a i) (q t) = true := by
    have h : a i ∈ through 5 (q t) := by rw [heavy]; exact mem_image_of_mem _ hi
    exact (mem_filter.mp h).2.2
  have cinj : Function.Injective c := by
    intro t u h
    by_contra ne
    obtain ⟨i,it,iu⟩ := overlap t u ne
    have cu : I (c t) (q u) = true := h ▸ (hits u).2
    have same := (cp _ _ (fun eq => ne (qinj eq))).unique
      (show I (c t) (q t) = true ∧ I (c t) (q u) = true from ⟨(hits t).2,cu⟩)
      (show I (a i) (q t) = true ∧ I (a i) (q u) = true from ⟨heavyHit it,heavyHit iu⟩)
    exact empty (a i) (ha i) (same ▸ (hits t).1)
  have none : through 5 p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    exact empty l (mem_filter.mp hl).2.1 (mem_filter.mp hl).2.2
  have nine : (through 3 p).card = 9 := by
    have h : (through 3 p).card + 2*(through 5 p).card = 9 := by simpa [through, hp] using degree p
    simpa [none] using h
  let pencil := univ.filter fun l => I l p = true
  have sub : through 3 p ⊆ pencil := fun l hl => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2.2⟩
  have send : univ.image c ⊆ pencil \ through 3 p := by
    rintro l hl
    obtain ⟨t,_,rfl⟩ := mem_image.mp hl
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hits t).1⟩, ?_⟩
    intro med
    have hm : c t ∈ through 3 (q t) := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp med).2.1, (hits t).2⟩
    rw [noMed] at hm
    exact notMem_empty _ hm
  have small := card_le_card send
  rw [card_image_of_injective _ cinj, card_univ, Fintype.card_fin, card_sdiff_of_subset sub, nine] at small
  have full : pencil.card = 11 := cols p
  omega

/-- Read a missing-pair certificate on a normalized chart in the original incidence matrix. -/
theorem pencil_of_profile
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111)
    (size : S.card = 19) (incl : ∀ j, s j ∈ S)
    (join : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true)
    (cols : ∀ x, (univ.filter fun l => I l x = true).card = 11)
    (rp : ∀ l m, l ≠ m → ∃! x, I l x = true ∧ I m x = true)
    (fives : (univ.filter fun l => (S.filter fun p => I l p = true).card = 5).card = 6)
    (ha : ∀ i, (S.filter fun p => I (a i) p = true).card = 5)
    (degree : ∀ x,
      (univ.filter fun l => (S.filter fun z => I l z = true).card = 3 ∧ I l x = true).card +
      2*(univ.filter fun l => (S.filter fun z => I l z = true).card = 5 ∧ I l x = true).card =
        if x ∈ S then 9 else 4)
    (k : Nat) (W : List Nat) (e : Equiv.Perm (Fin 6))
    (rep : let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
      ((univ.filter fun j => 2 ≤ (C j).card).image C) =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e))
    (cert : let D := fun p : Fin 19 => univ.filter fun i : Fin 6 => (W.getD p.val 0).testBit i.val
      (univ.filter fun j => 2 ≤ (D j).card).image D =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => univ.filter fun i : Fin 6 => m.val.testBit i.val) ∧
      (∀ i, (univ.filter fun j => i ∈ D j).card = 5) ∧
      (∀ i j, 2 ≤ (D i).card → D i = D j → i = j) ∧
      ∀ p q, W.getD p.val 0 &&& W.getD q.val 0 = 0 ↔ Disjoint (D p) (D q))
    (E : Fin 3 → Finset (Fin 6)) (two : ∀ t, (E t).card = 2) (distinct : Function.Injective E)
    (overlap : ∀ t u, t ≠ u → ∃ i, i ∈ E t ∧ i ∈ E u)
    (zero : W.getD 18 0 = 0)
    (missing : ∀ t (p : Fin 19), ¬ ∀ i ∈ E t, (W.getD p.val 0).testBit i.val = true) : False := by
  classical
  let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
  have row5 (i : Fin 6) : (univ.filter fun j => i ∈ C j).card = 5 := by
    simpa [C] using (count_section I S s size incl (a i)).trans (ha i)
  have meet (p q : Fin 19) (ne : p ≠ q) : (C p ∩ C q).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have atBoth (z : Fin 6) (hz : z ∈ C p ∩ C q) : I (a z) (s p) = true ∧ I (a z) (s q) = true := by
      simpa [C] using hz
    exact a.injective ((join _ _ (fun eq => ne (s.injective eq))).unique (atBoth i hi) (atBoth j hj))
  obtain ⟨f, labels, _⟩ := align_chart C e k W row5 meet rep cert
  let b : Fin 6 ↪ Fin 111 := e.toEmbedding.trans a
  let u : Fin 19 ↪ Fin 111 := f.toEmbedding.trans s
  have inc (j : Fin 19) (i : Fin 6) : I (b i) (u j) = true ↔ (W.getD j.val 0).testBit i.val = true := by
    simpa [b,u,C] using labels j i
  have hb (i : Fin 6) : (S.filter fun z => I (b i) z = true).card = 5 := ha (e i)
  have allHeavy := covers_finset b (univ.filter fun l => (S.filter fun z => I l z = true).card = 5)
    fives (fun i => mem_filter.mpr ⟨mem_univ _,hb i⟩)
  apply pencil_obstruction I S b (u 18) (incl _) cols rp join hb _ degree E two distinct overlap
  · intro t x hx allOn
    have hu : x ∈ univ.image u := by rw [covers_finset u S size (fun j => incl (f j))]; exact hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact missing t j (fun i hi => (inc j i).mp (allOn i hi))
  · intro l h5 h
    have hl : l ∈ univ.image b := by rw [allHeavy]; exact mem_filter.mpr ⟨mem_univ _,h5⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    have wrong := (inc 18 i).mp h
    change (W.getD 18 0).testBit i.val = true at wrong
    rw [zero] at wrong
    simp at wrong

/-- The star (entry 2) and triangle (entry 7) of missing pairs in the registry order. -/
theorem reject_pencil_keys
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111)
    (size : S.card = 19) (incl : ∀ j, s j ∈ S)
    (join : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true)
    (cols : ∀ x, (univ.filter fun l => I l x = true).card = 11)
    (rp : ∀ l m, l ≠ m → ∃! x, I l x = true ∧ I m x = true)
    (fives : (univ.filter fun l => (S.filter fun p => I l p = true).card = 5).card = 6)
    (ha : ∀ i, (S.filter fun p => I (a i) p = true).card = 5)
    (degree : ∀ x,
      (univ.filter fun l => (S.filter fun z => I l z = true).card = 3 ∧ I l x = true).card +
      2*(univ.filter fun l => (S.filter fun z => I l z = true).card = 5 ∧ I l x = true).card =
        if x ∈ S then 9 else 4)
    (k : Nat) (e : Equiv.Perm (Fin 6))
    (rep : let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
      ((univ.filter fun j => 2 ≤ (C j).card).image C) =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e))
    (bad : k ∈ ([0x601161668, 0x1600161668] : List Nat)) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
  rcases bad with rfl | rfl
  · apply pencil_of_profile I S a s size incl join cols rp fives ha degree _ [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 4, 8, 16, 32, 32, 32, 0] e rep (by decide) ![{2,5}, {3,5}, {4,5}]
    · decide
    · intro t u eq
      fin_cases t <;> fin_cases u <;> first | rfl | exact (absurd eq (by decide))
    · decide
    · decide
    · decide
  · apply pencil_of_profile I S a s size incl join cols rp fives ha degree _ [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 8, 8, 16, 16, 32, 32, 0] e rep (by decide) ![{3,4}, {3,5}, {4,5}]
    · decide
    · intro t u eq
      fin_cases t <;> fin_cases u <;> first | rfl | exact (absurd eq (by decide))
    · decide
    · decide
    · decide


theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R2.H2 := by
  intro first second I rows cols rp cp
  dsimp only
  rintro ⟨S, prof, a, s, ha, hs, k, hk, e, rep⟩
  have split : ∀ z ∈ ([0x201161668, 0x601161668, 0x1601161668, 0x11601161668, 0x1011601161668, 0x600161668, 0x1600161668, 0x100001600161668, 0x10600161668, 0x1010600161668, 0x100000600161668, 0x10200161668, 0x1010200161668, 0x100000200161668, 0x1010000161668, 0x100000000161668, 0x1000600061668, 0x10000600061668, 0x1001200061668, 0x100001200061668, 0x10000200061668, 0x1011000061668] : List Nat),
      z ∈ ([0x201161668, 0x600161668, 0x1010000161668, 0x100000000161668, 0x1011000061668] : List Nat) ∨
      z ∈ ([0x1601161668, 0x11601161668, 0x1011601161668, 0x100001600161668, 0x10600161668, 0x1010600161668, 0x100000600161668, 0x1010200161668, 0x100000200161668, 0x100001200061668] : List Nat) ∨
      z ∈ ([0x10200161668, 0x1000600061668, 0x10000600061668, 0x1001200061668, 0x10000200061668] : List Nat) ∨
      z ∈ ([0x601161668, 0x1600161668] : List Nat) := by decide
  rcases split k hk with good | good | bad | bad
  · exact first I rows cols rp cp ⟨S,prof,a,s,ha,hs,k,good,e,rep⟩
  · exact second I rows cols rp cp ⟨S,prof,a,s,ha,hs,k,good,e,rep⟩
  · obtain ⟨size,sizes,⟨_,threes,fives⟩,_⟩ := prof
    exact reject_triangle_keys I S a s size hs cp sizes threes fives ha k e rep bad
  · obtain ⟨size,_,⟨_,_,fives⟩,degree⟩ := prof
    exact reject_pencil_keys I S a s size hs cp cols rp fives ha degree k e rep bad

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R2_H2_R2
