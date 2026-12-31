import OMAReductions.R_oeis_a345453_R1_H1_R1_H2_R1

-- Reduction of step oeis-a345453.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a345453.R1.H1.R1.H2.R1
-- Credit: @PythonProgrammer77

-- Source: https://oeis.org/A345453 by Olivier Gérard
-- Uses @minimumnz's support and binomial lemmas, @flash631's endpoint
-- construction and @jh005479-sudo's formalization of the orbit.
--
-- Inserting two letters normally loses a factor of two in the lower
-- bound, because one must remember which endpoint was added. Restrict
-- the input to permutations moving zero. In the output, the first step
-- now reveals the endpoint. Sum over supports containing zero.

namespace OptimistEndpoint
open OMA.S_oeis_a345453 OMA.R_oeis_a345453_R1_H1_R1 Finset
open scoped Classical

-- Credit: @flash631. The three private orbit lemmas are reproduced here
-- with the last one strengthened to retain the unused positions.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a345453.R1.H1.R1.lean#L287
private theorem pad_trajectory {m n k : ℕ} (p : Equiv.Perm (Fin m)) (e : Fin m ↪o Fin n)
    (hp : IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k) :
    ∃ q : Equiv.Perm (Fin n),
      IsLeast {t : ℕ | (step^[t]) (fun i => q i) = id} k ∧
      (∀ t i, (step^[t]) (fun x => q x) (e i) = e ((step^[t]) (fun x => p x) i)) ∧
      (∀ t j, j ∉ Set.range e → (step^[t]) (fun x => q x) j = j) := by
  obtain ⟨q, agree, outside⟩ := embed_orbit p e
  refine ⟨q, ⟨?_, ?_⟩, agree, outside⟩
  · change (step^[k]) (fun i => q i) = id
    have doneP : (step^[k]) (fun i => p i) = id := hp.1
    funext j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h
      rw [agree, doneP]
      rfl
    · exact outside k j h
  · intro t ht
    change (step^[t]) (fun i => q i) = id at ht
    apply hp.2
    change (step^[t]) (fun i => p i) = id
    funext i
    apply e.injective
    rw [← agree, ht]
    rfl

/-- Start a trajectory from a derangement, using a fixed position a as the pivot. -/
private theorem lift_shift {n k : ℕ} [NeZero n] (q : Equiv.Perm (Fin n)) (a : Fin n)
    (ha : q a = a) (free : ∀ i, q (i + a) ≠ i)
    (hq : IsLeast {t : ℕ | (step^[t]) (fun i => q i) = id} k) :
    ∃ r : Equiv.Perm (Fin n),
      IsLeast {t : ℕ | (step^[t]) (fun i => r i) = id} (k+1) ∧
      (∀ i, r i ≠ i) ∧ r 0 = a ∧
      (∀ t, (step^[t+1]) (fun i => r i) = (step^[t]) (fun i => q i)) := by
  let r := (Equiv.addRight a).trans q
  have orbit (t : ℕ) : (step^[t+1]) (fun i => r i) = (step^[t]) (fun i => q i) := by
    rw [Function.iterate_succ_apply]
    exact congrArg (step^[t]) (sorting_shift q a ha free)
  refine ⟨r, ⟨?_, ?_⟩, free, by change q (0 + a) = a; rw [zero_add, ha], orbit⟩
  · exact (orbit k).trans hq.1
  · intro t ht
    change (step^[t]) (fun i => r i) = id at ht
    cases t with
    | zero => exact (free 0 (congrFun ht 0)).elim
    | succ t => exact Nat.succ_le_succ (hq.2 ((orbit t).symm.trans ht))

/-- Two additional positions suffice to prepend one move. -/
private theorem prepend_aux {m k : ℕ} (p : Equiv.Perm (Fin m))
    (hp : IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k)
    (e : Fin m ↪o Fin (m+2)) (a : Fin (m+2)) (ha : a ≠ 0)
    (hout : a ∉ Set.range e) (hn : ∀ i, e (p i) + a ≠ e i) :
    ∃ r : Equiv.Perm (Fin (m+2)),
      IsLeast {t : ℕ | (step^[t]) (fun i => r i) = id} (k+1) ∧
      (∀ i, r i ≠ i) ∧ r 0 = a ∧
      (∀ z, z ∉ Set.range e → step (fun x => r x) z = z) ∧
      (∀ t j, (step^[t+1]) (fun i => r i) (e j) = e ((step^[t]) (fun i => p i) j)) := by
  obtain ⟨q, hq, agree, outside⟩ := pad_trajectory p e hp
  have free (i : Fin (m+2)) : q (i+a) ≠ i := by
    intro h
    by_cases hmem : i+a ∈ Set.range e
    · obtain ⟨j, hj⟩ := hmem
      have eq : q (e j) = e (p j) := agree 0 j
      rw [← hj, eq] at h
      exact hn j ((congrArg (· + a) h).trans hj.symm)
    · have eq : q (i+a) = i+a := outside 0 _ hmem
      exact ha (add_left_cancel (show i+a = i+0 by rw [← eq, h, add_zero]))
  obtain ⟨r, hr, hr', atZero, hstep⟩ := lift_shift q a (outside 0 a hout) free hq
  exact ⟨r, hr, hr', atZero, fun z hz => (congrFun (hstep 0) z).trans (outside 0 z hz),
    fun t j => (congrFun (hstep t) (e j)).trans (agree t j)⟩

-- Adapted from @flash631's count_marked. The code no longer has a Fin 2 tag.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a345453.R1.H1.R1.lean#L482
theorem moved_marks (m k : ℕ) [NeZero m] :
    (∑ p ∈ (Finset.univ.filter fun p : Equiv.Perm (Fin m) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ p 0 ≠ 0),
        ((Finset.univ.filter fun i => p i = i).card + 1)) ≤
    (Finset.univ.filter (fun p : Equiv.Perm (Fin (m+2)) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} (k+1) ∧ ∀ i, p i ≠ i)).card := by
  classical
  let L := Finset.univ.filter fun p : Equiv.Perm (Fin m) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ p 0 ≠ 0
  let D := {p : Equiv.Perm (Fin (m+2)) //
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} (k+1) ∧ ∀ i, p i ≠ i}
  choose S hS choices using fun p : Equiv.Perm (Fin m) => many_ranks p
  let B : Finset (Σ _ : Equiv.Perm (Fin m), Fin (m+2)) := L.sigma S
  let P (x : ↥B) := x.val.1
  let a (x : ↥B) := x.val.2
  have hp (x : ↥B) : IsLeast {t : ℕ | (step^[t]) (fun i => P x i) = id} k :=
    (Finset.mem_filter.mp (Finset.mem_sigma.mp x.property).1).2.1
  choose e b ha hout safe rank using fun x : ↥B =>
    choices (P x) (a x) (Finset.mem_sigma.mp x.property).2
  choose r hr free pivot extra back using fun x : ↥B =>
    prepend_aux (P x) (hp x) (e x) (a x) (ha x) (hout x) (safe x)
  let code (x : ↥B) : D := ⟨r x, hr x, free x⟩
  have readBit (x : ↥B) :
      b x = 0 ↔ step (fun i => r x i) 0 ≠ 0 := by
    constructor
    · intro hz
      have hz' : (a x).val ≠ 0 := fun h => ha x (Fin.ext h)
      have h : e x 0 = 0 := by
        apply Fin.ext
        have q := rank x 0
        split at q <;> rename_i ht <;> rw [hz] at ht q <;>
          simp only [Fin.val_zero] at q ht ⊢ <;> omega
      have move : P x 0 ≠ 0 :=
        (mem_filter.mp (mem_sigma.mp x.property).1).2.2
      have hread : step (fun i => r x i) (e x 0) = e x (P x 0) := back x 0 0
      rw [← h, hread]
      exact fun he => move ((e x).injective he)
    · intro moved
      by_contra hb
      have pos : (b x).val ≠ 0 := fun h => hb (Fin.ext h)
      apply moved
      apply extra
      rintro ⟨i,hi⟩
      have h := rank x i
      rw [hi,Fin.val_zero] at h
      split at h <;> omega
  have inj : Function.Injective code := by
    intro p q hc
    have h : r p = r q := congrArg Subtype.val hc
    have hb : b p = b q := by
      have hh : b p = 0 ↔ b q = 0 := by rw [readBit, readBit, h]
      revert hh
      generalize b p = c
      generalize b q = d
      fin_cases c <;> fin_cases d <;> decide
    have he : a p = a q := by rw [← pivot p, ← pivot q, h]
    have hemb : e p = e q := by
      apply RelEmbedding.ext
      intro i
      apply Fin.ext
      rw [rank p, rank q, hb, he]
    have same : P p = P q := by
      apply Equiv.ext
      intro i
      have hread : step (fun x => r p x) (e p i) = e p (P p i) := back p 0 i
      rw [h, hemb] at hread
      exact (e q).injective (hread.symm.trans (back q 0 i))
    exact Subtype.ext (Sigma.ext same (heq_of_eq he))
  have h := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe] at h
  unfold D at h
  rw [Fintype.card_subtype] at h
  apply le_trans _ h
  unfold B
  rw [Finset.card_sigma]
  exact Finset.sum_le_sum (fun q _ => hS q)

-- Adapted from @flash631's weighted_support. Here the chosen set contains 0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a345453.R1.H1.R1.lean#L362
theorem pointed_support (n k : ℕ) (w : ℕ → ℕ) :
    (∑ j ∈ Finset.range (n + 1), n.choose j *
      (Finset.univ.filter (fun p : Equiv.Perm (Fin (j+1)) =>
        IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧
          ∀ i, p i ≠ i)).card * w (n - j)) ≤
    ∑ p ∈ (Finset.univ.filter fun p : Equiv.Perm (Fin (n+1)) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ p 0 ≠ 0),
        w ((Finset.univ.filter fun i => p i = i).card) := by
  let target := (Finset.univ : Finset (Equiv.Perm (Fin (n+1)))).filter fun q =>
    IsLeast {t : ℕ | (step^[t]) (fun i => q i) = id} k ∧ q 0 ≠ 0
  let size (q : Equiv.Perm (Fin (n+1))) :=
    ((Finset.univ : Finset (Fin (n+1))).filter fun i => q i ≠ i).card
  have per_size (j : ℕ) :
      n.choose j * (Finset.univ.filter (fun p : Equiv.Perm (Fin (j+1)) =>
        IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧
          ∀ i, p i ≠ i)).card ≤ (target.filter fun q => size q = j+1).card := by
    let sets := ((Finset.univ : Finset (Fin (n+1))).erase 0).powersetCard j
    let full (s : sets) := insert 0 s.val
    have miss (s : sets) : 0 ∉ s.val :=
      fun h => (mem_erase.mp ((mem_powersetCard.mp s.property).1 h)).1 rfl
    have full_card (s : sets) : (full s).card = j+1 := by
      rw [show full s = insert 0 s.val by rfl, card_insert_of_notMem (miss s),
        (mem_powersetCard.mp s.property).2]
    let ders := (Finset.univ : Finset (Equiv.Perm (Fin (j+1)))).filter fun p =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i
    let emb (s : sets) : Fin (j+1) ↪o Fin (n+1) :=
      (full s).orderEmbOfFin (full_card s)
    have lift (u : sets × ders) : ∃ q : Equiv.Perm (Fin (n+1)),
        IsLeast {t : ℕ | (step^[t]) (fun i => q i) = id} k ∧
        (∀ i, q (emb u.1 i) = emb u.1 (u.2.val i)) ∧
        (∀ z, z ∈ full u.1 ↔ q z ≠ z) := by
      have hp : IsLeast {t : ℕ | (step^[t]) (fun i => u.2.val i) = id} k ∧
          ∀ i, u.2.val i ≠ i := (Finset.mem_filter.mp u.2.property).2
      obtain ⟨q, hq, agree, outside⟩ := pad_trajectory u.2.val (emb u.1) hp.1
      refine ⟨q, hq, agree 0, ?_⟩
      intro z
      change z ∈ (full u.1 : Set (Fin (n+1))) ↔ q z ≠ z
      have range_eq : Set.range (emb u.1) = (full u.1 : Set (Fin (n+1))) :=
        Finset.range_orderEmbOfFin _ _
      rw [← range_eq]
      constructor
      · rintro ⟨i, rfl⟩ h
        have eq : q (emb u.1 i) = emb u.1 (u.2.val i) := agree 0 i
        exact hp.2 i ((emb u.1).injective (eq.symm.trans h))
      · intro moved
        by_contra h
        exact moved (outside 0 z h)
    let extend (u : sets × ders) : Equiv.Perm (Fin (n+1)) := Classical.choose (lift u)
    have spec (u : sets × ders) := Classical.choose_spec (lift u)
    let f (u : sets × ders) : (target.filter fun q => size q = j+1) := by
      refine ⟨extend u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (spec u).1,
        ((spec u).2.2 0).mp (mem_insert_self ..)⟩, ?_⟩⟩
      have h : ((Finset.univ : Finset (Fin (n+1))).filter fun z => extend u z ≠ z) = full u.1 := by
        ext z
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ((spec u).2.2 z).symm
      change ((Finset.univ : Finset (Fin (n+1))).filter fun z => extend u z ≠ z).card = j+1
      rw [h]
      exact full_card _
    have inj : Function.Injective f := by
      rintro ⟨s, p⟩ ⟨t, q⟩ h
      have eq : extend (s, p) = extend (t, q) := congrArg Subtype.val h
      have hs : s = t := by
        suffices eq : full s = full t by
          apply Subtype.ext
          simpa [full, miss, Finset.erase_insert] using congrArg (fun v => Finset.erase v 0) eq
        ext z
        calc
          z ∈ full s ↔ extend (s, p) z ≠ z := (spec (s, p)).2.2 z
          _ ↔ extend (t, q) z ≠ z := by rw [eq]
          _ ↔ z ∈ full t := ((spec (t, q)).2.2 z).symm
      subst t
      apply congrArg (fun r => (s, r))
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply (emb s).injective
      calc
        emb s (p.val i) = extend (s, p) (emb s i) := ((spec (s, p)).2.1 i).symm
        _ = extend (s, q) (emb s i) := congrArg (fun r : Equiv.Perm (Fin (n+1)) => r (emb s i)) eq
        _ = emb s (q.val i) := (spec (s, q)).2.1 i
    simpa only [Fintype.card_prod, Fintype.card_coe, sets, ders, card_erase_of_mem (mem_univ _), Nat.add_sub_cancel,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
      Fintype.card_le_of_injective f inj
  have fits (q : Equiv.Perm (Fin (n+1))) (_ : q ∈ target) :
      size q ∈ Finset.range (n + 1 + 1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    simpa only [size, Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter fun i => q i ≠ i)
  let G := fun j => (target.filter fun q => size q = j).card * w (n+1-j)
  calc
    _ ≤ ∑ j ∈ range (n+1), G (j+1) := by
      apply sum_le_sum
      intro j _
      dsimp only [G]
      rw [Nat.add_sub_add_right]
      exact Nat.mul_le_mul_right _ (per_size j)
    _ ≤ ∑ j ∈ range (n+1+1), G j := by
      rw [sum_range_succ' G (n+1)]
      exact Nat.le_add_right _ _
    _ = ∑ j ∈ range (n+1+1), ∑ q ∈ (target.filter fun q => size q = j), w (n+1-j) := by
      apply sum_congr rfl
      intro j _
      exact (sum_const_nat fun _ _ => rfl).symm
    _ = ∑ q ∈ target, w (n+1-size q) :=
      sum_fiberwise_of_maps_to' fits (fun j => w (n+1-j))
    _ = _ := by
      apply sum_congr rfl
      intro q _
      have h : (univ.filter (fun i => q i = i)).card + size q = n+1 := fixed_moved_card q
      rw [show n+1-size q = (univ.filter fun i => q i = i).card by omega]

theorem pointed_layer (n k : ℕ) :
    (∑ j ∈ range (n+1), n.choose j *
      (univ.filter (fun p : Equiv.Perm (Fin (j+1)) =>
        IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧
          ∀ i, p i ≠ i)).card * (n-j+1)) ≤
    (univ.filter (fun p : Equiv.Perm (Fin (n+3)) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} (k+1) ∧ ∀ i, p i ≠ i)).card :=
  le_trans (pointed_support n k (fun j => j + 1)) (moved_marks (n+1) k)

/- A polynomial times an exponential dominates the cost of retaining six
letters. At fixed a the inequality is quadratic in the remaining index b. -/
set_option maxHeartbeats 4000000 in
lemma scalar (a b : ℕ) (h : 12 ≤ a+b) :
    6*(a+b+5)*(a+b+4)*(a+3)*(a+2)*(a+1)*(a+4) ≤
    5*(b+1)*2^(a+3)*(2*(a+b+4)*(a+6)+3*(a+4)*(a+5)) := by
  by_cases small : a ≤ 12
  · obtain ⟨c,he⟩ : ∃ c, b = 12-a+c := ⟨a+b-12,by omega⟩
    subst b
    interval_cases a <;> norm_num <;> ring_nf <;> omega
  have start : 12 ≤ a := by omega
  clear small h
  induction a, start using Nat.le_induction with
  | base => norm_num; ring_nf; omega
  | succ a ha ih =>
    have twice :
        6*(a+1+b+5)*(a+1+b+4)*(a+1+3)*(a+1+2)*(a+1+1)*(a+1+4) ≤
        2 * (6*(a+b+5)*(a+b+4)*(a+3)*(a+2)*(a+1)*(a+4)) := by
      obtain ⟨c,rfl⟩ : ∃ c, a = c+12 := ⟨a-12, by omega⟩
      ring_nf
      omega
    apply twice.trans
    refine (Nat.mul_le_mul_left 2 ih).trans ?_
    rw [show a+1+3=a+3+1 by omega, pow_succ 2 (a+3)]
    rw [← mul_assoc, show 2*(5*(b+1)*2^(a+3))=5*(b+1)*(2^(a+3)*2) by ring]
    apply Nat.mul_le_mul_left
    ring_nf
    omega

set_option maxHeartbeats 1700000 in
lemma coefficient (m j : ℕ) (hm : 13 ≤ m) (hj : j < m) :
    6 * ((m+4).descFactorial 4 * m.choose (j+1)) ≤
    5 * ((m+3).choose j * ((m+3-j+2)*2^(m+3-j)) +
          3*((m+2).choose j * ((m+2-j+2)*2^(m+2-j)))) := by
  let a := m-j-1
  have ha : m = a+j+1 := by dsimp [a]; omega
  have h₀ : m.choose (j+1) * (j+1) = m.choose j * (a+1) := by
    rw [Nat.choose_succ_right_eq,show m-j=a+1 by omega]
  have h₁ : m.choose j * (m+1) = (m+1).choose j * (a+2) := by
    rw [Nat.choose_mul_succ_eq,show m+1-j=a+2 by omega]
  have h₂ : (m+1).choose j * (m+2) = (m+2).choose j * (a+3) := by
    rw [Nat.choose_mul_succ_eq (m+1), show m+1+1=m+2 by omega,show m+2-j=a+3 by omega]
  have h₃ : (m+2).choose j * (m+3) = (m+3).choose j * (a+4) := by
    rw [Nat.choose_mul_succ_eq (m+2), show m+2+1=m+3 by omega,show m+3-j=a+4 by omega]
  have df : (m+4).descFactorial 4 = (m+4)*(m+3)*(m+2)*(m+1) := by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,
      show m+4-3=m+1 by omega, show m+4-2=m+2 by omega,show m+4-1=m+3 by omega]
    ring
  have base : m.choose (j+1)*(j+1)*(m+1)*(m+2) =
      (m+2).choose j*(a+1)*(a+2)*(a+3) := by
    rw [h₀, mul_right_comm (m.choose j), h₁,
      show (m+1).choose j*(a+2)*(a+1)*(m+2) =
        (m+1).choose j*(m+2)*(a+1)*(a+2) by ring, h₂]
    ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (j+1)*(a+4) by positivity)
  rw [df, show m+3-j=a+4 by omega,show m+2-j=a+3 by omega,
    show a+4+2=a+6 by omega,show a+3+2=a+5 by omega, pow_succ 2 (a+3)]
  have cost := scalar a j (by omega)
  rw [show a+j+5=m+4 by omega,show a+j+4=m+3 by omega] at cost
  calc
    _ = (m.choose (j+1)*(j+1)*(m+1)*(m+2)) * (6*(m+4)*(m+3)*(a+4)) := by ring
    _ = (m+2).choose j*(6*(m+4)*(m+3)*(a+3)*(a+2)*(a+1)*(a+4)) := by rw [base];ring
    _ ≤ _ := Nat.mul_le_mul_left _ cost
    _ = ((m+2).choose j * (m+3)) * (5*(j+1)*2^(a+3)*2*(a+6)) +
          15*(j+1)*2^(a+3)*(a+4)*(a+5)*(m+2).choose j := by ring
    _ = _ := by rw [h₃];ring

/-- Keep four terms when expanding the last three slots by Pascal's rule. -/
lemma pascal (t i : ℕ) :
    (t+1).choose i + 3*t.choose i ≤ (t+4).choose (i+3) := by
  rw [Nat.choose_succ_succ' (t+3) (i+2),
    Nat.choose_succ_succ' (t+2) (i+1),Nat.choose_succ_succ' (t+2) (i+2),
    Nat.choose_succ_succ' (t+1) i,Nat.choose_succ_succ' (t+1) (i+1),
    Nat.choose_succ_succ' (t+1) (i+2),Nat.choose_succ_succ' t i]
  omega

open OptimistMarks

set_option maxHeartbeats 1200000 in
lemma transfer (d e : ℕ → ℕ) (m : ℕ) (hm : 13 ≤ m)
    (layer : ∀ i, (∑ j ∈ range (i+1), i.choose j * d j * (i-j+1)) ≤ e (i+3)) :
    3 * ((m+4).descFactorial 4 * ∑ j ∈ range m, m.choose (j+1) * d j) ≤
    5 * ∑ j ∈ range (m+6+1), (m+6).choose j * e j := by
  let B (t j : ℕ) := t.choose j * d j * ((t-j+2)*2^(t-j))
  let S (t : ℕ) := ∑ i ∈ range (m+3+1), t.choose i * e (i+3)
  have mark (t : ℕ) (ht : m ≤ t) (ht' : t ≤ m+3) :
      (∑ j ∈ range m, B t j) ≤ 2 * S t := by
    apply le_trans (sum_le_sum_of_subset (range_mono (show m ≤ t+1 by omega)))
    apply le_trans (binomial_marks d t)
    apply Nat.mul_le_mul_left
    apply le_trans _ (sum_le_sum_of_subset (range_mono (show t+1 ≤ m+3+1 by omega)))
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (layer i)
  have packed : S (m+3) + 3*S (m+2) ≤
      ∑ j ∈ range (m+6+1), (m+6).choose j * e j := by
    have shift := shifted (fun j => (m+6).choose j * e j) (show 3 ≤ m+6 by omega)
    rw [show m+6-3=m+3 by omega] at shift
    apply le_trans _ shift
    dsimp only [S]
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc 3, ← add_mul, add_comm 3 i]
    exact Nat.mul_le_mul_right _ (pascal (m+2) i)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = 6 * ((m+4).descFactorial 4 * ∑ j ∈ range m, m.choose (j+1) * d j) := by ring
    _ ≤ 5 * ((∑ j ∈ range m, B (m+3) j) + 3*(∑ j ∈ range m, B (m+2) j)) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
      apply sum_le_sum
      intro j hj
      dsimp only [B]
      calc
        _ = 6 * ((m+4).descFactorial 4 * m.choose (j+1)) * d j := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (coefficient m j hm (mem_range.mp hj))
        _ = _ := by ring
    _ ≤ 5 * (2*S (m+3) + 3*(2*S (m+2))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (mark _ (by omega) le_rfl)
        (Nat.mul_le_mul_left _ (mark _ (by omega) (by omega))))
    _ = 2*(5*(S (m+3) + 3*S (m+2))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ packed)

/-- Uniform six-letter estimate, independent of the upper cutoff and
of the numerical tests defining the finite exceptional set. -/
theorem six_shift (n k : ℕ) (hn : 19 ≤ n) (hk : 0 < k) :
    3 * ((n-2).descFactorial 4 * count (n-6) k) ≤ 5 * count n (k+1) := by
  let D (j l : ℕ) := (univ.filter fun p : Equiv.Perm (Fin j) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} l ∧ ∀ x, p x ≠ x).card
  have dz : D 0 k = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    have le : k ≤ 0 := (mem_filter.mp h).2.1.2
      (show (step^[0]) (fun x => p x) = id by funext x;exact Fin.elim0 x)
    omega
  obtain ⟨m,rfl⟩ : ∃ m, n=m+6 := ⟨n-6,by omega⟩
  have input : count m k = ∑ j ∈ range m, m.choose (j+1) * D (j+1) k := by
    have s : count m k = ∑ j ∈ range (m+1), m.choose j * D j k := supports m k
    rw [s,sum_range_succ',dz,mul_zero,add_zero]
  have out : count (m+6) (k+1) =
      ∑ j ∈ range (m+6+1), (m+6).choose j * D j (k+1) := supports _ _
  rw [show m+6-2=m+4 by omega, Nat.add_sub_cancel, input, out]
  exact transfer (fun j => D (j+1) k) (fun j => D j (k+1)) m (by omega)
    (fun i => pointed_layer i k)

end OptimistEndpoint

namespace OMA.R_oeis_a345453_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a345453 OptimistEndpoint

/- These are tests within a single column. Equivalently one may count
ordered sextuples of fixed letters at level k. Deleting the six marked
letters gives a permutation of order n-6 at the same level. The desired
lower bound on their average number is 5*n*(n-1)/3. -/

def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → k ≤ 4 → n ≤ 98 → 5*(k+1) ≤ n+1 → k*(k+2) ≤ n+1 →
    let q := (n-k)/(k+1)
    q^2 * (q-1) * 2^q < 16 * (n*(n-1)) →
    5 * count n k ≤ 3 * ((n-2).descFactorial 4 * count (n-6) k)

def H2 : Prop :=
  ∀ n k : ℕ, 5 ≤ k → k ≤ 9 → n ≤ 98 → 5*(k+1) ≤ n+1 → k*(k+2) ≤ n+1 →
    let q := (n-k)/(k+1)
    q^2 * (q-1) * 2^q < 16 * (n*(n-1)) →
    5 * count n k ≤ 3 * ((n-2).descFactorial 4 * count (n-6) k)

theorem main : H1 → H2 → OMA.R_oeis_a345453_R1_H1_R1_H2_R1.H1 := by
  intro low high n k hk top bound width size q remaining
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5)
  apply le_trans _ (six_shift n k (by omega) (by omega))
  by_cases h : k ≤ 4
  · exact low n k hk h bound width size remaining
  · exact high n k (by omega) top bound width size remaining

end OMA.R_oeis_a345453_R1_H1_R1_H2_R1_H1_R1
