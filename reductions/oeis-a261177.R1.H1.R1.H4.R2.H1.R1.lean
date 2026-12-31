import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2

/- Side-nine reduction for the Delacorte maximum. Credit @Magicalliuning, AI-assisted.
The side-nine contest score is attained by the original upstream witness.
The first step asks for the two forced corner labels and the near-corner
constraint. The second eliminates a specified collection of normalized
placements by strict upper bounds. The last two ask about six adjacent
and one diagonal configuration of three labels. The 78 other labels are
unrestricted. The geometric transport is the sufficient direction of our
simultaneous score criterion. -/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1
open Finset

def H1 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val+1)
  ∀ q : I ≃ S, 298864 ≤ score q →
  let cr (s : S) := (s.1 = 0 ∨ s.1 = 8) ∧ (s.2 = 0 ∨ s.2 = 8)
  let edge (s : S) := cr s ∨
    ((s.1 = 0 ∨ s.1 = 8) ∧ (s.2 = 1 ∨ s.2 = 7)) ∨
    ((s.2 = 0 ∨ s.2 = 8) ∧ (s.1 = 1 ∨ s.1 = 7))
  cr (q 59) ∧ cr (q 71) ∧ edge (q 79)

def H2 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val+1)
  ∀ q : I ≃ S, q 59 = (0,0) →
  ((q 71 = (0,8) ∧ q 79 ∈ ({(7,0),(7,8),(8,1),(8,7)} : Finset S)) ∨
   (q 71 = (8,8) ∧ q 79 ∈ ({(0,1),(0,7),(1,8),(7,8)} : Finset S))) → score q < 298864

def H3 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val+1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (0,8) →
  q 79 ∈ ({(0,1),(0,7),(1,0),(1,8),(8,0),(8,8)} : Finset S) → score q ≤ 298864

def H4 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val+1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (8,8) → q 79 = (0,8) → score q ≤ 298864

set_option maxHeartbeats 1000000 in
theorem board_bound (a : H1) (e : H2) (c : H3) (d : H4) :
    ∀ q : Fin (9*9) ≃ Fin 9 × Fin 9, OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val+1) ≤ 298864 := by
  let S := Fin 9 × Fin 9
  let I := Fin (9*9)
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val+1)
  let D (s t : S) := (((s.1.val:ℤ)-t.1.val)^2 + ((s.2.val:ℤ)-t.2.val)^2).toNat
  let iso := fun h : Equiv.Perm S => ∀ i j, D (h i) (h j) = D i j
  have kept (q : I ≃ S) (h : Equiv.Perm S) (p : iso h) : score (q.trans h) = score q := by
    let A (r : I ≃ S) (i j : S) := Nat.gcd ((r.symm i).val+1) ((r.symm j).val+1) * D i j
    change (∑ i, ∑ j, A (q.trans h) i j) / 2 = (∑ i, ∑ j, A q i j) / 2
    rw [← Equiv.sum_comp h (fun i => ∑ j, A (q.trans h) i j)]
    apply congrArg (fun x : ℕ => x / 2)
    refine sum_congr rfl (fun i _ => ?_)
    rw [← Equiv.sum_comp h (A (q.trans h) (h i))]
    refine sum_congr rfl (fun j _ => ?_)
    change Nat.gcd ((q.symm (h.symm (h i))).val+1) ((q.symm (h.symm (h j))).val+1) * D (h i) (h j) = _
    rw [p,h.symm_apply_apply,h.symm_apply_apply]
  let orient (b : Fin 9) := if b = 0 then Equiv.refl (Fin 9) else Fin.revPerm
  let f (s : S) := Equiv.prodCongr (orient s.1) (orient s.2)
  have ax : ∀ b i j : Fin 9, (((orient b i).val : ℤ) - (orient b j).val)^2 =
      ((i.val : ℤ) - j.val)^2 := by decide +kernel
  have hf (s : S) : iso (f s) := by
    intro i j
    exact congrArg Int.toNat (congrArg₂ (· + ·) (ax s.1 i.1 j.1) (ax s.2 i.2 j.2))
  let swap := Equiv.prodComm (Fin 9) (Fin 9)
  have hs : iso swap := fun _ _ => congrArg Int.toNat (add_comm _ _)
  intro q
  change score q ≤ _
  by_contra! big
  have q0 := (a q big.le).1
  let r := q.trans (f (q 59))
  let t := r.trans swap
  have er : score r = score q := kept q _ (hf _)
  have et : score t = score q := (kept r _ hs).trans er
  have hr : 298864 ≤ score r := by omega
  have g0 : ∀ i : Fin 9, i = 0 ∨ i = 8 → orient i i = 0 := by decide +kernel
  have z : r 59 = (0,0) := Prod.ext (g0 _ q0.1) (g0 _ q0.2)
  have y : t 59 = (0,0) := by change swap (r 59) = _; rw [z];rfl
  have b := (a r hr).2.1
  have w := (a r hr).2.2
  have u : r 71 ≠ (0,0) := z ▸ r.injective.ne (by decide : (71 : I) ≠ 59)
  have v : r 79 ≠ (0,0) := z ▸ r.injective.ne (by decide : (79 : I) ≠ 59)
  have neq := r.injective.ne (by decide : (79 : I) ≠ 71)
  let cr (s : S) := (s.1 = 0 ∨ s.1 = 8) ∧ (s.2 = 0 ∨ s.2 = 8)
  let edge (s : S) := cr s ∨
    ((s.1 = 0 ∨ s.1 = 8) ∧ (s.2 = 1 ∨ s.2 = 7)) ∨
    ((s.2 = 0 ∨ s.2 = 8) ∧ (s.1 = 1 ∨ s.1 = 7))
  let A : Finset S := {(7,0),(7,8),(8,1),(8,7)}
  let B : Finset S := {(0,1),(0,7),(1,8),(7,8)}
  let C : Finset S := {(0,1),(0,7),(1,0),(1,8),(8,0),(8,8)}
  have cc : ∀ s, cr s → s ≠ (0,0) → s = (0,8) ∨ s = (8,0) ∨ s = (8,8) := by unfold cr; decide +kernel
  have ca : ∀ s, edge s → s ≠ (0,0) → s ≠ (0,8) → s ∈ A ∨ s ∈ C := by unfold edge cr; decide +kernel
  have cb : ∀ s, edge s → s ≠ (0,0) → s ≠ (8,0) → swap s ∈ A ∨ swap s ∈ C := by unfold edge cr; decide +kernel
  have co : ∀ s, edge s → s ≠ (0,0) → s ≠ (8,8) →
      (s ∈ B ∨ s = (0,8)) ∨ (swap s ∈ B ∨ swap s = (0,8)) := by unfold edge cr; decide +kernel
  have near (p : I ≃ S) (a0 : p 59 = (0,0)) (b0 : p 71 = (0,8))
      (u0 : p 79 ∈ A ∨ p 79 ∈ C) : score p ≤ 298864 := by
    rcases u0 with ha|hc
    · exact (e p a0 (.inl ⟨b0,ha⟩)).le
    · exact c p a0 b0 hc
  have far (p : I ≃ S) (a0 : p 59 = (0,0)) (b0 : p 71 = (8,8))
      (u0 : p 79 ∈ B ∨ p 79 = (0,8)) : score p ≤ 298864 := by
    rcases u0 with hb|hc
    · exact (e p a0 (.inr ⟨b0,hb⟩)).le
    · exact d p a0 b0 hc
  rcases cc _ b u with h|h|h
  · rw [h] at neq
    have := near r z h (ca _ w v neq)
    omega
  · rw [h] at neq
    have := near t y (show t 71 = (0,8) by change swap (r 71) = _; rw [h];rfl) (cb _ w v neq)
    omega
  rw [h] at neq
  rcases co _ w v neq with h1|h2
  · have := far r z h h1; omega
  · have := far t y (show t 71 = (8,8) by change swap (r 71) = _;rw [h];rfl) h2; omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1_H1_R1_H4_R2.H1 := by
  intro a b c d n h
  subst n
  apply (OMA.R_oeis_a261177_R1_H1_R1_H4_R2.records 9 298864).mp
  intro σ
  exact board_bound a b c d (σ.trans finProdFinEquiv).symm
end OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1
