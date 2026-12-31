import OMAStatements.S_oeis_a183631
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open OMA.S_oeis_a183631 PowerSeries Finset

abbrev Vec (m : ℕ) := Fin m → Fin 3

-- Words over an interval, then words with minimum zero.
def V (m a b : ℕ) : Finset (Vec m) :=
  Fintype.piFinset fun _ => univ.filter fun x : Fin 3 => a ≤ x.val ∧ x.val < b
def L (m b : ℕ) := V m 0 b \ V m 1 b

theorem memL {m b} {u : Vec m} : u ∈ L m b ↔ (∀ j, (u j).val < b) ∧ ∃ j, (u j).val = 0 := by
  simp only [L, V, mem_sdiff, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
  grind only

theorem cardL (m b) : (L m b).card = (V m 0 b).card - (V m 1 b).card := by
  apply card_sdiff_of_subset
  intro u hu
  simp [V, Fintype.mem_piFinset] at *
  exact fun j => (hu j).2

-- Partition the normalized column offsets by their maximum 0, 1 or 2.
-- The allowed rows then form the full word space over 3, 2 or 1 letters.
def D (m n : ℕ) :=
  L m 1 ×ˢ V n 0 3 ∪ (L m 2 \ L m 1) ×ˢ V n 0 2 ∪ (L m 3 \ L m 2) ×ˢ V n 0 1

theorem memD {m n} {u : Vec m} {v : Vec n} :
    (u,v) ∈ D m n ↔ (∃ j, (u j).val = 0) ∧ ∀ i j, (u j).val + (v i).val < 3 := by
  simp only [D, mem_union, mem_product, mem_sdiff, memL, V,
    Fintype.mem_piFinset, mem_filter, mem_univ, true_and, Nat.zero_le]
  constructor
  · intro h
    refine ⟨by grind, fun i j => ?_⟩
    grind
  · rintro ⟨z, h⟩
    by_cases h1 : ∀ j, (u j).val < 1
    · exact Or.inl (Or.inl ⟨⟨h1, z⟩, fun i => (v i).isLt⟩)
    by_cases h2 : ∀ j, (u j).val < 2
    · refine Or.inl (Or.inr ⟨⟨⟨h2,z⟩, fun e => h1 e.1⟩, fun i => ?_⟩)
      obtain ⟨j,hj⟩ := not_forall.mp h1
      have := h i j
      omega
    · refine Or.inr ⟨⟨⟨fun j => (u j).isLt,z⟩, fun e => h2 e.1⟩, fun i => ?_⟩
      obtain ⟨j,hj⟩ := not_forall.mp h2
      have := h i j
      omega

theorem size (n : ℕ) : (D 9 (n+1)).card = 3 * (6220 + 85 * 2^(2+n) + 3^n) := by
  have mono {a b} (h : a ≤ b) : L 9 a ⊆ L 9 b := by
    intro u hu
    rw [memL] at *
    exact ⟨fun j => (hu.1 j).trans_le h, hu.2⟩
  unfold D
  rw [card_union_of_disjoint, card_union_of_disjoint]
  · simp only [card_product, card_sdiff_of_subset (mono (Nat.le_succ _)), cardL, V,
      Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      card_filter, Fin.sum_univ_succ]
    norm_num
    ring
  all_goals
    simp only [disjoint_left, mem_union, mem_product, mem_sdiff, memL]
    grind

-- Complement the entries on one color of the checkerboard.
def t (n : ℕ) (x : Fin 3) := if n%2=0 then x else x.rev

theorem tt (n x) : t n (t n x) = x := by unfold t; split <;> simp

variable {n m : ℕ}
abbrev Arr (n m : ℕ) := Fin (n+1) × Fin (m+1) → Fin 3
def B (A : Arr n m) (i : Fin (n+1)) (j : Fin (m+1)) := (t (i.val+j.val) (A (i,j))).val

abbrev valid (A : Arr n m) :=
  (∀ (i : Fin n) (j : Fin m), (A (i.castSucc,j.castSucc)).val + (A (i.castSucc,j.succ)).val +
      (A (i.succ,j.castSucc)).val + (A (i.succ,j.succ)).val = 4)

theorem flat (A : Arr n m) :
    valid A ↔
    (∀ (i : Fin n) (j : Fin m), B A i.castSucc j.castSucc + B A i.succ j.succ =
      B A i.castSucc j.succ + B A i.succ j.castSucc) := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp only [B, t, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val, Fin.val_rev]
  split_ifs <;> omega

theorem total (n m : ℕ) :
    (univ.filter fun A : Arr n m => valid A).card = (D (m+1) (n+1)).card := by
  let enc (p : Vec (m+1) × Vec (n+1)) : Arr n m :=
    fun ij => t (ij.1.val+ij.2.val) (p.1 ij.2 + p.2 ij.1)
  have dec {p} (hp : p ∈ D (m+1) (n+1)) (i j) :
      B (enc p) i j = (p.1 j).val + (p.2 i).val := by
    simp only [B, enc, tt]
    exact Nat.mod_eq_of_lt (memD.mp hp |>.2 i j)
  symm
  refine card_bij (fun p _ => enc p) ?_ ?_ ?_
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _, (flat _).mpr fun i j => ?_⟩
    simp only [dec hp]
    omega
  · intro p hp q hq e
    have d (i j) : (p.1 j).val + (p.2 i).val = (q.1 j).val + (q.2 i).val := by
      rw [← dec hp, e, dec hq]
    obtain ⟨a, ha⟩ := (memD.mp hp).1
    obtain ⟨b, hb⟩ := (memD.mp hq).1
    have r (i) : p.2 i = q.2 i := by have := d i a; have := d i b; omega
    exact Prod.ext (funext fun j => by have := d 0 j; have := r 0; omega) (funext r)
  · intro A hA
    have h := (flat A).mp (mem_filter.mp hA).2
    have rect (i j) : B A i j + B A 0 0 = B A i 0 + B A 0 j := by
      induction i using Fin.induction generalizing j with
      | zero => omega
      | succ i ih =>
        induction j using Fin.induction with
        | zero => omega
        | succ j ij => have := h i j; have := ih j.castSucc; have := ih j.succ; omega
    obtain ⟨j, _, hj⟩ := exists_min_image univ (B A 0) univ_nonempty
    let u : Vec (m+1) := fun l => ⟨B A 0 l - B A 0 j, by unfold B; omega⟩
    let v : Vec (n+1) := fun i => t (i.val+j.val) (A (i,j))
    have d (i l) : (u l).val + (v i).val = B A i l := by
      change B A 0 l - B A 0 j + B A i j = _
      have := hj l (mem_univ _)
      have := rect i j
      have := rect i l
      omega
    have hp : (u,v) ∈ D (m+1) (n+1) := memD.mpr
      ⟨⟨j, Nat.sub_self _⟩, fun i l => by rw [d]; exact Fin.isLt _⟩
    refine ⟨(u,v), hp, ?_⟩
    funext ⟨i,l⟩
    have he : B (enc (u,v)) i l = B A i l := (dec hp i l).trans (d i l)
    exact (Function.Involutive.injective (tt (i.val+l.val))) (Fin.ext he)

theorem OMA.solution : type_of% @OMA.S_oeis_a183631.main := by
  have form (n) := (show A183631 n = _ from total n 8).trans (size n)
  refine ⟨fun n _ => form n, ?_⟩
  ext (_|_|_|_|k) <;>
    simp [pow_succ, mul_sub, mul_add, sub_mul, mul_assoc,
      coeff_succ_X_mul, coeff_C_mul, coeff_X, ← map_ofNat C, -eq_intCast, form]
  ring
