import OMAReductions.R_oeis_a364969_R1_H2_R1_H1_R2

/-!
# A364969 by matching consecutive visits to the same row

Credit: @qtyan0721 with OpenAI Codex (GPT-6).
Source: https://oeis.org/A364969
The subtree recurrence and the lemmas from link through parent_label are
adapted from @GTXFerrari, PR #370318, head
70d18e09b5ceefe073851ce28e5688e50316a5ef (Apache-2.0).
The parent comparison is @TheBeems's. Sequence lemmas are by @ordinarybob.

Pair two odd output positions s,t if their preceding visits are to the
same row and have successive ranks r,r+1, where r is an odd occurrence
of x. Both visits must be even. Either output determines the other.
The hypotheses concern one layer only. They allow compensation between
different roots, and require no pointwise comparison of neighboring trees.
-/

namespace OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2
open OMA.S_oeis_a364969
open OMA.R_oeis_a364969_R1_H2_R1 (bounds read_even odd_rank rank_step rank_monotone prefix_size)
open Finset

/-- Coverage. Allow one unit per odd root, and bound the total weight of
the children for which the next visit is odd or beyond the cutoff. -/
def H1 : Prop :=
  ∀ (n x : ℕ) (w : ℕ → ℕ), 3 ≤ x → x ^ 2 ≤ (pre n).count x →
    (∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0) →
    let R := ((Ico 1 (n+1)).filter fun i => i % 2 = 1 ∧ a i = x).card
    let L := (Ico 1 n).filter fun s => s % 2 = 1 ∧ a s % 2 = 1 ∧ a (a s) = x
    let P := ((Ico 3 n) ×ˢ (Ico 3 n)).filter fun p =>
      p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ a p.1 % 2 = 1 ∧ a (a p.1) = x ∧
      a (p.1-1) = a (p.2-1) ∧ a p.2 = a p.1 + 1
    a x * (∑ s ∈ L \ P.image Prod.fst, w (s+1)) ≤
      (x - a x) * (R + ∑ p ∈ P, w (p.1+1))

/-- Distortion. Compare just the two sides of the matched pairs in
aggregate, with one unit of common mass per odd root. -/
def H2 : Prop :=
  ∀ (n x : ℕ) (w : ℕ → ℕ), 3 ≤ x → x ^ 2 ≤ (pre n).count x →
    (∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0) →
    let R := ((Ico 1 (n+1)).filter fun i => i % 2 = 1 ∧ a i = x).card
    let P := ((Ico 3 n) ×ˢ (Ico 3 n)).filter fun p =>
      p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ a p.1 % 2 = 1 ∧ a (a p.1) = x ∧
      a (p.1-1) = a (p.2-1) ∧ a p.2 = a p.1 + 1
    a x * (R + ∑ p ∈ P, w (p.1+1)) ≤ x * (R + ∑ p ∈ P, w (p.2+1))

/-- Parent links go strictly backward. -/
lemma link {i : ℕ} (hi : 1 ≤ i) : 1 ≤ a i ∧ a i ≤ i := by
  have := bounds i hi
  omega

/-- Existence of the subtree sizes, by filling the table from right to left. -/
lemma weights (n : ℕ) :
    ∃ w : ℕ → ℕ, ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0 := by
  suffices h : ∀ d, ∃ w : ℕ → ℕ, ∀ j, 1 ≤ j → j ≤ n → n < j + d →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0 by
    obtain ⟨w, hw⟩ := h n
    exact ⟨w, fun j p q => hw j p q (by omega)⟩
  intro d
  induction d with
  | zero => exact ⟨fun _ => 0, fun _ _ _ h => by omega⟩
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih
    let k := n - d
    let t := 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = k then w (i+1) else 0
    let u := Function.update w k t
    refine ⟨u, ?_⟩
    intro j hj jl jd
    have kj : k ≤ j := by unfold k; omega
    have same : (∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then u (i+1) else 0) =
        ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0 := by
      apply sum_congr rfl
      intro i hi
      have := link (mem_Ico.mp hi).1
      split
      · exact Function.update_of_ne (by omega : i+1 ≠ k) _ _
      · rfl
    rw [same]
    by_cases e : j = k
    · subst j
      exact Function.update_self _ _ _
    · rw [show u j = w j by exact Function.update_of_ne e _ _]
      exact hw j hj jl (by unfold k at e; omega)

private lemma sum_Ico_succ_top {m n : ℕ} (h : m ≤ n) (f : ℕ → ℕ) :
    (∑ i ∈ Ico m (n+1), f i) = (∑ i ∈ Ico m n, f i) + f n := by
  rw [show Ico m (n+1) = insert n (Ico m n) by ext i; simp; omega,
      sum_insert (by simp),Nat.add_comm]

/-- Sum the recurrence on a set of vertices. Each nonroot weight occurs once
on the right exactly when its parent lies in the set. -/
lemma balance {n : ℕ} {w : ℕ → ℕ}
    (hw : ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ j ∈ Ico 1 (n+1), if P j then w j else 0) =
    (∑ j ∈ Ico 1 (n+1), if P j then 1 else 0) +
    ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ P (a i) then w (i+1) else 0 := by
  have inner : ∀ i ∈ Ico 1 n,
      (∑ j ∈ Ico 1 (n+1), if P j then
        (if i % 2 = 1 ∧ a i = j then w (i+1) else 0) else 0) =
      if i % 2 = 1 ∧ P (a i) then w (i+1) else 0 := by
    intro i hi
    obtain ⟨il,iu⟩ := mem_Ico.mp hi
    have := link il
    rw [sum_eq_single_of_mem (a i) (mem_Ico.mpr (by omega))]
    · by_cases h : P (a i) <;> simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
  rw [← sum_congr (s₁ := Ico 1 n) rfl inner, sum_comm (s := Ico 1 n), ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  obtain ⟨jl,ju⟩ := mem_Ico.mp hj
  by_cases p : P j
  · simpa only [if_pos p] using hw j jl (by omega)
  · simp [p]

/-- The incoming links are indexed by odd predecessors rather than even children. -/
lemma incoming (n : ℕ) (w : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ j ∈ Ico 1 (n+1), if j % 2 = 0 ∧ P (a (j-1)) then w j else 0) =
      ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ P (a i) then w (i+1) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ n+1), ih]
    by_cases hn : 1 ≤ n
    · rw [sum_Ico_succ_top hn, Nat.add_sub_cancel]
      simp only [show (n+1)%2 = 0 ↔ n%2 = 1 by omega]
    · have hn0 : n = 0 := by omega
      subst n
      simp

lemma parent_label {j : ℕ} (hj : 1 ≤ j) (ev : j % 2 = 0) :
    a (j-1) < j ∧ a j = a (a (j-1)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have := link (by omega : 1 ≤ i)
  exact ⟨by rw [Nat.succ_sub_one]; omega, read_even (by omega) ev⟩

/-- Counting by label, without a parity restriction on the horizon. -/
private lemma count_all (n x : ℕ) :
    (∑ j ∈ Ico 1 (n+1), if a j = x then (1:ℕ) else 0) = (pre n).count x := by
  induction n with
  | zero => simp [pre]
  | succ n ih => rw [sum_Ico_succ_top (by omega : 1 ≤ n+1), ih, rank_step]

/-- The children of the odd roots and the roots themselves partition
the fiber, provided each child stands for its full subtree. -/
theorem source_mass {n : ℕ} (x : ℕ) {w : ℕ → ℕ}
    (hw : ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0) :
    (pre n).count x =
      ((Ico 1 (n+1)).filter fun i => i % 2 = 1 ∧ a i = x).card +
      ∑ s ∈ (Ico 1 n).filter (fun s => s % 2 = 1 ∧ a s % 2 = 1 ∧ a (a s) = x),
        w (s+1) := by
  have h := balance hw (fun j => a j = x)
  rw [← incoming n w (fun j => a j = x), count_all] at h
  have eq : (pre n).count x =
      ∑ j ∈ Ico 1 (n+1), if j % 2 = 1 ∧ a j = x then w j else 0 := by
    apply Nat.add_right_cancel (m := ∑ j ∈ Ico 1 (n+1),
      if j%2=0 ∧ a (a (j-1)) = x then w j else 0)
    rw [← h, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    by_cases ev : j%2=0
    · have q := (parent_label (mem_Ico.mp hj).1 ev).2
      simp [ev,q]
    · simp [show j%2=1 by omega]
  rw [eq, balance hw (fun j => j % 2 = 1 ∧ a j = x), ← sum_filter, sum_const,
    nsmul_one, Nat.cast_id, sum_filter]

/-- A single subtree at address x uses at most all visits to a(x).
Cancel its internal edges in the full label class at addresses ≥ x. -/
theorem subtree_cap {n x : ℕ} {w : ℕ → ℕ}
    (hw : ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0)
    (hx : 1 ≤ x) (xn : x ≤ n) :
    w x ≤ (pre n).count (a x) := by
  let P (j : ℕ) := x ≤ j ∧ a j = a x
  have : DecidablePred P := fun j => by unfold P; infer_instance
  have h := balance hw P
  rw [← incoming n w P] at h
  have h1 : (∑ j ∈ Ico 1 (n+1), if P j then 1 else 0) ≤ (pre n).count (a x) := by
    rw [← count_all]
    apply sum_le_sum
    intro j _
    unfold P
    split_ifs <;> omega
  have h2 : w x + (∑ j ∈ Ico 1 (n+1),
      if j % 2 = 0 ∧ P (a (j-1)) then w j else 0) ≤
      ∑ j ∈ Ico 1 (n+1), if P j then w j else 0 := by
    have hx' : w x = ∑ j ∈ Ico 1 (n+1), if j = x then w j else 0 := by
      rw [sum_eq_single_of_mem x (mem_Ico.mpr (by omega)), if_pos rfl]
      intro b _ hne
      rw [if_neg hne]
    rw [hx', ← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    by_cases ev : j % 2 = 0
    · obtain ⟨lt,eq⟩ := parent_label (mem_Ico.mp hj).1 ev
      by_cases e : j = x
      · subst j
        simp [P, not_le.mpr lt]
      · rw [if_neg e, zero_add]
        split
        · rename_i t
          rw [if_pos (show P j from ⟨by have := t.2.1;omega,eq.trans t.2.2⟩)]
        · exact Nat.zero_le _
    · by_cases e : j = x
      · subst j
        simp [ev,P]
      · simp [ev,e]
  omega

/-- The rank of an even visit and its row uniquely determine the next
odd position. -/
private lemma unique_slot {i j : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j)
    (pi : i % 2 = 1) (pj : j % 2 = 1) (row : a (i-1) = a (j-1))
    (value : a i = a j) : i = j := by
  have strict : ∀ l r : ℕ, l < r → a l = a r →
      (pre l).count (a l) < (pre r).count (a r) := by
    intro l r h e
    cases r with
    | zero => omega
    | succ r =>
      have m : (pre l).count (a (r+1)) ≤ (pre r).count (a (r+1)) :=
        rank_monotone _ (show l ≤ r by omega)
      rw [e, rank_step r, if_pos rfl]
      omega
  have slot (s : ℕ) (hs : 3 ≤ s) (p : s % 2 = 1) :
      a s = (pre (s-1)).count (a (s-1)) := by
    have h := odd_rank (index := s-1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at h
  rw [slot i hi pi, slot j hj pj] at value
  rcases lt_trichotomy i j with lt | eq | gt
  · have := strict (i-1) (j-1) (by omega) row
    omega
  · exact eq
  · have := strict (j-1) (i-1) (by omega) row.symm
    omega

/-- The full set of eligible target slots. These are the grandchildren
of x in the forest. The possible final unpaired odd root uses x itself. -/
theorem target_cap {n x : ℕ} {w : ℕ → ℕ}
    (hw : ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0)
    (hx : 1 ≤ x) (xn : x ≤ n) :
    ((Ico 1 (n+1)).filter fun i => i % 2 = 1 ∧ a i = x).card +
      (∑ t ∈ (Ico 1 n).filter (fun t => t % 2 = 1 ∧ a t % 2 = 0 ∧ a (a t-1) = x),
        w (t+1)) ≤ (pre n).count (a x) := by
  have h := balance hw (fun j => j % 2 = 0 ∧ a (j-1) = x)
  have inc (v : ℕ → ℕ) :
      (∑ j ∈ Ico 1 (n+1), if j%2=0 ∧ a (j-1) = x then v j else 0) =
      ∑ i ∈ Ico 1 n, if i%2=1 ∧ a i = x then v (i+1) else 0 :=
    incoming n v (fun j => j = x)
  have one := inc (fun _ => 1)
  rw [inc w,one] at h
  apply le_trans _ (subtree_cap hw hx xn)
  rw [hw x hx xn, h, sum_filter]
  have c : ((Ico 1 (n+1)).filter fun i => i % 2 = 1 ∧ a i = x).card ≤
      1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = x then 1 else 0 := by
    have e : ((Ico 1 (n+1)).filter fun i => i % 2 = 1 ∧ a i = x).card =
        ∑ i ∈ Ico 1 (n+1), if i % 2 = 1 ∧ a i = x then 1 else 0 := by
      rw [← sum_filter, sum_const, nsmul_one, Nat.cast_id]
    rw [e, sum_Ico_succ_top (by omega : 1 ≤ n)]
    split <;> omega
  omega

/-- Both projections of the consecutive-rank relation are injective.
This applies to any subset, not only the maximal matching used below. -/
theorem projections {n x : ℕ} {P : Finset (ℕ × ℕ)}
    (hp : ∀ p ∈ P, (3 ≤ p.1 ∧ p.1 < n) ∧ (3 ≤ p.2 ∧ p.2 < n) ∧
      p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ a p.1 % 2 = 1 ∧ a (a p.1) = x ∧
      a (p.1-1) = a (p.2-1) ∧ a p.2 = a p.1 + 1) :
    Set.InjOn Prod.fst (↑P : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (↑P : Set (ℕ × ℕ)) := by
  constructor
  · rintro ⟨i,j⟩ hi ⟨s,t⟩ hs e
    change i = s at e
    subst s
    obtain ⟨_,⟨hj,_⟩,_,pj,_,_,rj,vj⟩ := hp _ hi
    obtain ⟨_,⟨ht,_⟩,_,pt,_,_,rt,vt⟩ := hp _ hs
    exact Prod.ext rfl (unique_slot hj ht pj pt (rj.symm.trans rt) (vj.trans vt.symm))
  · rintro ⟨i,j⟩ hi ⟨s,t⟩ hs e
    change j = t at e
    subst t
    obtain ⟨⟨hj,_⟩,_,pj,_,_,_,rj,vj⟩ := hp _ hi
    obtain ⟨⟨ht,_⟩,_,pt,_,_,_,rt,vt⟩ := hp _ hs
    exact Prod.ext (unique_slot hj ht pj pt (rj.trans rt.symm)
      (Nat.add_right_cancel (vj.symm.trans vt))) rfl

/-- A coverage bound and a distortion bound multiply, without a loss
per generation. -/
theorem comparison {x y r l m v d b : ℕ}
    (hy : y ≤ x) (hd : d = r + (l + m)) (hb : r + v ≤ b)
    (hc : y * l ≤ (x-y) * (r+m)) (ht : y * (r+m) ≤ x * (r+v)) :
    y^2 * d ≤ x^2 * b := by
  have step : y * d ≤ x * (r+m) := by
    rw [hd, show r+(l+m) = l+(r+m) by omega, Nat.mul_add]
    apply le_trans (Nat.add_le_add_right hc _)
    rw [← Nat.add_mul, Nat.sub_add_cancel hy]
  calc
    y^2 * d = y * (y * d) := by rw [pow_two, Nat.mul_assoc]
    _ ≤ y * (x * (r+m)) := Nat.mul_le_mul_left _ step
    _ = x * (y * (r+m)) := by rw [Nat.mul_left_comm]
    _ ≤ x * (x * (r+v)) := Nat.mul_le_mul_left _ ht
    _ ≤ x * (x * b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
    _ = x^2 * b := by rw [pow_two,Nat.mul_assoc]

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a364969_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 n x hx large
  have xn : x ≤ n := by
    have h := List.count_le_length (l := pre n) (a := x)
    rw [prefix_size] at h
    have h' := Nat.mul_le_mul_left x (show 1 ≤ x by omega)
    rw [pow_two] at large
    omega
  obtain ⟨w,hw⟩ := weights n
  let L := (Ico 1 n).filter fun s => s % 2 = 1 ∧ a s % 2 = 1 ∧ a (a s) = x
  let T := (Ico 1 n).filter fun t => t % 2 = 1 ∧ a t % 2 = 0 ∧ a (a t-1) = x
  let P := ((Ico 3 n) ×ˢ (Ico 3 n)).filter fun p =>
    p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ a p.1 % 2 = 1 ∧ a (a p.1) = x ∧
    a (p.1-1) = a (p.2-1) ∧ a p.2 = a p.1 + 1
  have hp : ∀ p ∈ P, (3 ≤ p.1 ∧ p.1 < n) ∧ (3 ≤ p.2 ∧ p.2 < n) ∧
      p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ a p.1 % 2 = 1 ∧ a (a p.1) = x ∧
      a (p.1-1) = a (p.2-1) ∧ a p.2 = a p.1 + 1 := by
    intro p h
    obtain ⟨hmem,hq⟩ := mem_filter.mp h
    obtain ⟨hL,hT⟩ := mem_product.mp hmem
    exact ⟨mem_Ico.mp hL,mem_Ico.mp hT,hq⟩
  obtain ⟨fi,si⟩ := projections hp
  have fl : P.image Prod.fst ⊆ L := by
    intro i hi
    obtain ⟨p,h,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨hl,hu⟩,_,pis,_,pa,pe,_⟩ := hp p h
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hu⟩,pis,pa,pe⟩
  have st : P.image Prod.snd ⊆ T := by
    intro i hi
    obtain ⟨p,h,rfl⟩ := mem_image.mp hi
    obtain ⟨_,⟨hl,hu⟩,_,pit,pa,pe,_,ev⟩ := hp p h
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hu⟩,pit,by omega,
      by rw [ev,Nat.add_sub_cancel,pe]⟩
  have left := sum_sdiff (f := fun i => w (i+1)) fl
  rw [sum_image fi] at left
  have right : (∑ i ∈ P.image Prod.snd, w (i+1)) ≤ ∑ i ∈ T, w (i+1) :=
    sum_le_sum_of_subset st
  rw [sum_image si] at right
  refine comparison (link (i := x) (by omega)).2 ?_ ?_
    (h1 n x w hx large hw) (h2 n x w hx large hw)
  · exact (source_mass x hw).trans (congrArg (fun t => _ + t) left.symm)
  · exact le_trans (Nat.add_le_add_left right _) (target_cap hw (by omega : 1 ≤ x) xn)

end OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2
