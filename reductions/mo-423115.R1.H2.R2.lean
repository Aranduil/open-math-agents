import OMAReductions.R_mo_423115_R1
import Mathlib

-- Credit: @kumagi
/-!
# A two-choice theorem for the partial draft

Source: https://mathoverflow.net/questions/423115
Related work: https://github.com/zianyan233/mo-open-problems-notes/blob/main/mo-423115/report.md
Yan and Wang give the exchange test for domination and an exponential
family for record pruning. Here we use an exchange over two rounds.

If one player has a common descending order for own value and total,
call this order r and sort by the other player's own value for q. Both
players can be restricted to the first remaining items in r and q.
For instance, let B be the aligned player. B can always take the r head.
Suppose A starts with neither head, taking i, and B takes the r head m.
By induction A can now take the q head z or the new r head j.
* If z, exchange z and i across B's reply.
* If j, start with m instead. B can take i or j next, and A takes
  the other. The same set remains and the change in A's payoff is the
  total of m minus the total of B's new pick, which is nonnegative.

Each move removes the head of one of two fixed lists. The table has
(n+1)^2 cells, indexed by the numbers of positions skipped in the lists.
Evaluate in descending cutoff order. The entry at (0,0) is the answer.
This includes the example a_i=i, b_i=8k-2i from the report above.
The table theorem uses arbitrary rational valuations. It neither builds
a TM2 machine nor settles games with strict inversions for both players.
-/

namespace OMA.R_mo_423115_R1_H2_R2
open OMA.S_mo_423115 Finset

variable {n : ℕ} (a b : Fin n → ℚ)

private theorem high (s : Finset (Fin n)) (t : ℕ) (ev : Even (t+1))
    {i : Fin n} (hi : i ∈ s) :
    a i + value a b t (s.erase i) ≤ value a b (t+1) s := by
  rw [value,dif_pos ⟨i,hi⟩,if_pos ev]
  exact le_sup' (fun j => a j + value a b t (s.erase j)) hi

private theorem low (s : Finset (Fin n)) (t : ℕ) (od : ¬Even (t+1))
    {i : Fin n} (hi : i ∈ s) :
    value a b (t+1) s ≤ value a b t (s.erase i) - b i := by
  rw [value,dif_pos ⟨i,hi⟩,if_neg od]
  exact inf'_le (fun j => value a b t (s.erase j) - b j) hi

private theorem bestA (s : Finset (Fin n)) (t : ℕ) (ev : Even (t+1))
    (hs : s.Nonempty) :
    ∃ i ∈ s, value a b (t+1) s = a i + value a b t (s.erase i) := by
  rw [value,dif_pos hs,if_pos ev]
  exact exists_mem_eq_sup' hs _

private theorem bestB (s : Finset (Fin n)) (t : ℕ) (od : ¬Even (t+1))
    (hs : s.Nonempty) :
    ∃ i ∈ s, value a b (t+1) s = value a b t (s.erase i) - b i := by
  rw [value,dif_pos hs,if_neg od]
  exact exists_mem_eq_inf' hs _

private theorem replace_one (x y : Fin n) (c : ℚ)
    (hc : 0 ≤ c) (ha : a x - a y ≤ c) (hb : b y - b x ≤ c)
    (t : ℕ) (s : Finset (Fin n)) (hx : x ∉ s) (hy : y ∉ s) :
    value a b t (insert x s) ≤ value a b t (insert y s) + c := by
  induction t generalizing s with
  | zero => simpa [value] using hc
  | succ t ih =>
    by_cases e : Even (t+1)
    · obtain ⟨i,hi,h⟩ := bestA a b _ t e (insert_nonempty x s)
      rw [h]
      rcases mem_insert.mp hi with rfl | hi
      · have g := high a b _ t e (mem_insert_self y s)
        rw [erase_insert hx]
        rw [erase_insert hy] at g
        linarith
      · have g := high a b _ t e (mem_insert_of_mem hi : i ∈ insert y s)
        have r := ih (s.erase i) (mt mem_of_mem_erase hx) (mt mem_of_mem_erase hy)
        rw [erase_insert_of_ne (show i ≠ x from ne_of_mem_of_not_mem hi hx).symm]
        rw [erase_insert_of_ne (show i ≠ y from ne_of_mem_of_not_mem hi hy).symm] at g
        linarith
    · obtain ⟨i,hi,h⟩ := bestB a b _ t e (insert_nonempty y s)
      rw [h]
      rcases mem_insert.mp hi with rfl | hi
      · have g := low a b _ t e (mem_insert_self x s)
        rw [erase_insert hy]
        rw [erase_insert hx] at g
        linarith
      · have g := low a b _ t e (mem_insert_of_mem hi : i ∈ insert x s)
        have r := ih (s.erase i) (mt mem_of_mem_erase hx) (mt mem_of_mem_erase hy)
        rw [erase_insert_of_ne (show i ≠ y from ne_of_mem_of_not_mem hi hy).symm]
        rw [erase_insert_of_ne (show i ≠ x from ne_of_mem_of_not_mem hi hx).symm] at g
        linarith

private theorem replace_erased (s : Finset (Fin n)) {x y : Fin n}
    (hx : x ∈ s) (hy : y ∈ s) (c : ℚ)
    (hc : 0 ≤ c) (ha : a x - a y ≤ c) (hb : b y - b x ≤ c) (t : ℕ) :
    value a b t (s.erase y) ≤ value a b t (s.erase x) + c := by
  by_cases e : x = y
  · subst y; exact le_add_of_nonneg_right hc
  have h := replace_one a b x y c hc ha hb t ((s.erase y).erase x)
    (notMem_erase _ _) (mt mem_of_mem_erase (notMem_erase _ _))
  rw [insert_erase (mem_erase.mpr ⟨e,hx⟩),erase_right_comm,
    insert_erase (mem_erase.mpr ⟨Ne.symm e,hy⟩)] at h
  exact h

private theorem greedyB (s : Finset (Fin n)) {m : Fin n} (hm : m ∈ s)
    (top : ∀ i ∈ s, b i ≤ b m ∧ a i + b i ≤ a m + b m) (k : ℕ) :
    value a b (2*k+1) s = value a b (2*k) (s.erase m) - b m := by
  have e : ¬Even (2*k+1) := by simp
  refine le_antisymm (low a b s _ e hm) ?_
  obtain ⟨i,hi,h⟩ := bestB a b s _ e ⟨m,hm⟩
  obtain ⟨u,v⟩ := top i hi
  have r := replace_erased a b s hi hm (b m - b i) (by linarith) (by linarith)
    le_rfl (2*k)
  linarith

private theorem greedyA (s : Finset (Fin n)) {m : Fin n} (hm : m ∈ s)
    (top : ∀ i ∈ s, a i ≤ a m ∧ a i + b i ≤ a m + b m) (k : ℕ) :
    value a b (2*k+2) s = a m + value a b (2*k+1) (s.erase m) := by
  have e : Even (2*k+2) := ⟨k+1,by omega⟩
  refine le_antisymm ?_ (high a b s _ e hm)
  obtain ⟨i,hi,h⟩ := bestA a b s _ e ⟨m,hm⟩
  obtain ⟨u,v⟩ := top i hi
  have r := replace_erased a b s hm hi (a m - a i) (by linarith) le_rfl
    (by linarith) (2*k+1)
  linarith

private theorem leader
    (align : ∀ i j, (b i ≤ b j ∧ a i+b i ≤ a j+b j) ∨
      (b j ≤ b i ∧ a j+b j ≤ a i+b i))
    (s : Finset (Fin n)) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ i ∈ s, b i ≤ b m ∧ a i+b i ≤ a m+b m := by
  obtain ⟨m,hm,e⟩ := exists_max_image s (fun i => a i + 2*b i) hs
  refine ⟨m,hm,?_⟩
  intro i hi
  have u : a i + 2*b i ≤ a m + 2*b m := e i hi
  rcases align i m with h|⟨x,y⟩
  · exact h
  · constructor <;> linarith

/-- A can start with the common B/total leader or with a highest A item.
This holds for any choices of the two leaders, even with ties. -/
theorem two_choices
    (align : ∀ i j, (b i ≤ b j ∧ a i+b i ≤ a j+b j) ∨
      (b j ≤ b i ∧ a j+b j ≤ a i+b i))
    (k : ℕ) (s : Finset (Fin n)) (sz : 2*k+2 ≤ s.card)
    (m : Fin n) (hm : m ∈ s) (top : ∀ i ∈ s, b i ≤ b m ∧ a i+b i ≤ a m+b m)
    (z : Fin n) (hz : z ∈ s) (big : ∀ i ∈ s, a i ≤ a z) :
    value a b (2*k+2) s = a m + value a b (2*k+1) (s.erase m) ∨
    value a b (2*k+2) s = a z + value a b (2*k+1) (s.erase z) := by
  induction k using Nat.strong_induction_on generalizing s m z with
  | h k ih =>
    have ev : Even (2*k+2) := ⟨k+1,by omega⟩
    by_cases zm : z = m
    · subst z
      exact Or.inl (greedyA a b s hm (fun i hi => ⟨big i hi,(top i hi).2⟩) k)
    obtain ⟨i,hi,win⟩ := bestA a b s _ ev ⟨m,hm⟩
    by_cases im : i = m
    · subst i; exact Or.inl win
    by_cases iz : i = z
    · subst i; exact Or.inr win
    have reply (j : Fin n) (jm : j ≠ m) :
        value a b (2*k+1) (s.erase j) =
          value a b (2*k) ((s.erase m).erase j) - b m := by
      rw [greedyB a b _ (mem_erase.mpr ⟨Ne.symm jm,hm⟩)
        (fun p hp => top p (mem_of_mem_erase hp)),erase_right_comm]
    rw [reply i im] at win
    have zmoves := high a b s _ ev hz
    rw [reply z zm] at zmoves
    have mmoves := high a b s _ ev hm
    have zi := big i hi
    cases k with
    | zero =>
      right
      rw [reply z zm]
      simp only [value] at win zmoves ⊢
      linarith
    | succ k =>
      let u := s.erase m
      have ui : i ∈ u := mem_erase.mpr ⟨im,hi⟩
      have uz : z ∈ u := mem_erase.mpr ⟨zm,hz⟩
      have uz' : z ∈ u.erase i := mem_erase.mpr ⟨Ne.symm iz,uz⟩
      have card : 2*k+2 ≤ (u.erase i).card := by
        rw [card_erase_of_mem ui]
        unfold u
        rw [card_erase_of_mem hm]
        omega
      obtain ⟨p,hp,lead⟩ := leader a b align u ⟨i,ui⟩
      obtain ⟨j,hj,fst,alt⟩ :
          ∃ j ∈ u.erase i, (∀ l ∈ u.erase i, b l ≤ b j ∧ a l+b l ≤ a j+b j) ∧
            (p = i ∨ p = j) := by
        by_cases pi : p = i
        · obtain ⟨j,hj,fst⟩ := leader a b align _ ⟨z,uz'⟩
          exact ⟨j,hj,fst,Or.inl pi⟩
        · exact ⟨p,mem_erase.mpr ⟨pi,hp⟩,fun l hl => lead l (mem_of_mem_erase hl),Or.inr rfl⟩
      have recu := ih k (by omega) (u.erase i) card j hj fst z uz'
        (fun l hl => big l (mem_of_mem_erase (mem_of_mem_erase hl)))
      rw [Nat.mul_succ] at win zmoves
      rcases recu with eq | eq
      · -- If j comes next, exchange the first two rounds.
        left
        refine le_antisymm ?_ mmoves
        rw [greedyB a b u hp lead (k+1),Nat.mul_succ]
        rw [win,eq]
        rcases alt with rfl | rfl
        · have h := high a b _ _ (show Even (2*k+2) from ⟨k+1,by omega⟩) hj
          have s₁ := (top p hi).2
          linarith
        · have h := high a b _ _ (show Even (2*k+2) from ⟨k+1,by omega⟩)
            (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hj).1,ui⟩ : i ∈ u.erase p)
          rw [erase_right_comm (s := u) (b := i)] at h
          have s₁ := (top p (mem_of_mem_erase hp)).2
          linarith
      · -- If z comes next, play z before i. B still takes m.
        right
        rw [reply z zm,Nat.mul_succ]
        refine le_antisymm ?_ zmoves
        have h := high a b _ _ (show Even (2*k+2) from ⟨k+1,by omega⟩)
          (mem_erase.mpr ⟨iz,ui⟩ : i ∈ u.erase z)
        rw [erase_right_comm (s := u) (b := i)] at h
        rw [win,eq]
        linarith

/-- The dual choice with an odd number of picks, including a final B pick. -/
theorem two_choices_B
    (align : ∀ i j, (a i ≤ a j ∧ b i+a i ≤ b j+a j) ∨
      (a j ≤ a i ∧ b j+a j ≤ b i+a i))
    (k : ℕ) (s : Finset (Fin n)) (sz : 2*k+1 ≤ s.card)
    (m : Fin n) (hm : m ∈ s) (top : ∀ i ∈ s, a i ≤ a m ∧ b i+a i ≤ b m+a m)
    (z : Fin n) (hz : z ∈ s) (big : ∀ i ∈ s, b i ≤ b z) :
    value a b (2*k+1) s = value a b (2*k) (s.erase m) - b m ∨
    value a b (2*k+1) s = value a b (2*k) (s.erase z) - b z := by
  induction k using Nat.strong_induction_on generalizing s m z with
  | h k ih =>
    have ev : ¬Even (2*k+1) := by simp
    by_cases zm : z = m
    · subst z
      exact Or.inl (greedyB a b s hm (fun i hi => ⟨big i hi,by linarith [(top i hi).2]⟩) k)
    obtain ⟨i,hi,win⟩ := bestB a b s _ ev ⟨m,hm⟩
    by_cases im : i = m
    · subst i; exact Or.inl win
    by_cases iz : i = z
    · subst i; exact Or.inr win
    have zmoves := low a b s _ ev hz
    have mmoves := low a b s _ ev hm
    have zi := big i hi
    cases k with
    | zero =>
      right
      simp only [value] at win zmoves ⊢
      linarith
    | succ k =>
      have reply (j : Fin n) (jm : j ≠ m) :
          value a b (2*(k+1)) (s.erase j) =
            a m + value a b (2*k+1) ((s.erase m).erase j) := by
        rw [Nat.mul_succ,greedyA a b _ (mem_erase.mpr ⟨Ne.symm jm,hm⟩)
          (fun p hp => ⟨(top p (mem_of_mem_erase hp)).1,
            by linarith [(top p (mem_of_mem_erase hp)).2]⟩),erase_right_comm]
      rw [reply i im] at win
      rw [reply z zm] at zmoves
      let u := s.erase m
      have ui : i ∈ u := mem_erase.mpr ⟨im,hi⟩
      have uz : z ∈ u := mem_erase.mpr ⟨zm,hz⟩
      have uz' : z ∈ u.erase i := mem_erase.mpr ⟨Ne.symm iz,uz⟩
      have card : 2*k+1 ≤ (u.erase i).card := by
        rw [card_erase_of_mem ui]
        unfold u
        rw [card_erase_of_mem hm]
        omega
      obtain ⟨p,hp,lead⟩ := leader b a align u ⟨i,ui⟩
      obtain ⟨j,hj,fst,alt⟩ :
          ∃ j ∈ u.erase i, (∀ l ∈ u.erase i, a l ≤ a j ∧ b l+a l ≤ b j+a j) ∧
            (p = i ∨ p = j) := by
        by_cases pi : p = i
        · obtain ⟨j,hj,fst⟩ := leader b a align _ ⟨z,uz'⟩
          exact ⟨j,hj,fst,Or.inl pi⟩
        · exact ⟨p,mem_erase.mpr ⟨pi,hp⟩,fun l hl => lead l (mem_of_mem_erase hl),Or.inr rfl⟩
      have recu := ih k (by omega) (u.erase i) card j hj fst z uz'
        (fun l hl => big l (mem_of_mem_erase (mem_of_mem_erase hl)))
      rcases recu with eq | eq
      · -- If j comes next, exchange the first two rounds.
        left
        refine le_antisymm mmoves ?_
        rw [win,Nat.mul_succ,greedyA a b u hp (fun l hl =>
          ⟨(lead l hl).1,by linarith [(lead l hl).2]⟩) k]
        rw [eq]
        rcases alt with rfl | rfl
        · have h := low a b _ _ (show ¬Even (2*k+1) by simp) hj
          have s₁ := (top p hi).2
          linarith
        · have h := low a b _ _ (show ¬Even (2*k+1) by simp)
            (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hj).1,ui⟩ : i ∈ u.erase p)
          rw [erase_right_comm (s := u) (b := i)] at h
          have s₁ := (top p (mem_of_mem_erase hp)).2
          linarith
      · -- If z comes next, play z before i. A still takes m.
        right
        rw [reply z zm]
        refine le_antisymm zmoves ?_
        have h := low a b _ _ (show ¬Even (2*k+1) by simp)
          (mem_erase.mpr ⟨iz,ui⟩ : i ∈ u.erase z)
        rw [erase_right_comm (s := u) (b := i)] at h
        rw [win,eq]
        linarith

/-- Rank in descending order, breaking ties by the original index. -/
private theorem ranks (f : Fin n → ℚ) :
    ∃ r : Fin n → Fin n, Function.Injective r ∧ ∀ i j, r i ≤ r j → f j ≤ f i := by
  let L (i j : Fin n) := f j < f i ∨ (f j = f i ∧ i < j)
  let P (j : Fin n) := univ.filter (fun i => L i j)
  have aux (j : Fin n) : j ∉ P j := by simp [P,L]
  have bound (i : Fin n) : (P i).card < n := by
    have h : P i ⊂ univ := ⟨subset_univ _,fun g => aux i (g (mem_univ _))⟩
    simpa using card_lt_card h
  let r (i) : Fin n := ⟨(P i).card,bound i⟩
  have earlier {i j} (h : L i j) : r i < r j := by
    change (P i).card < (P j).card
    apply card_lt_card
    constructor
    · intro k hk
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have e := (mem_filter.mp hk).2
      unfold L at *
      rcases h with h|⟨h,v⟩ <;> rcases e with e|⟨e,w⟩
      · left; linarith
      · left; linarith
      · left; linarith
      · exact Or.inr ⟨h.trans e,lt_trans w v⟩
    · exact fun sub => aux i (sub (mem_filter.mpr ⟨mem_univ _,h⟩))
  have anti (i j) (h : r i ≤ r j) : f j ≤ f i :=
    le_of_not_gt (fun e => (earlier (Or.inl e : L j i)).not_ge h)
  refine ⟨r,?_,anti⟩
  intro i j h
  have e := le_antisymm (anti i j h.le) (anti j i h.ge)
  rcases lt_trichotomy i j with u|u|u
  · exact False.elim ((earlier (Or.inr ⟨e,u⟩ : L i j)).ne h)
  · exact u
  · exact False.elim ((earlier (Or.inr ⟨e.symm,u⟩ : L j i)).ne h.symm)

theorem ordered_ranks
    (align : ∀ i j, (b i ≤ b j ∧ a i+b i ≤ a j+b j) ∨
      (b j ≤ b i ∧ a j+b j ≤ a i+b i)) :
    ∃ r q : Fin n → Fin n, Function.Injective r ∧ Function.Injective q ∧
      (∀ i j, r i ≤ r j → b j ≤ b i ∧ a j+b j ≤ a i+b i) ∧
      (∀ i j, q i ≤ q j → a j ≤ a i) := by
  obtain ⟨r,ri,hr⟩ := ranks (fun i => a i + 2*b i)
  obtain ⟨q,qi,hq⟩ := ranks a
  refine ⟨r,q,ri,qi,?_,hq⟩
  intro i j h
  have e : a j + 2*b j ≤ a i + 2*b i := hr i j h
  rcases align j i with p|⟨p,f⟩
  · exact p
  · constructor <;> linarith

/-- Removing either head raises just one cutoff. -/
theorem cutoffs (r q : Fin n → Fin n) (ri : Function.Injective r) (qi : Function.Injective q)
    (u v : ℕ) (i j : Fin n) :
    let S := fun x y : ℕ => univ.filter fun h => x ≤ (r h).val ∧ y ≤ (q h).val
    i ∈ S u v → j ∈ S u v → (∀ l ∈ S u v, r i ≤ r l ∧ q j ≤ q l) →
    (S u v).erase i = S ((r i).val+1) v ∧
    (S u v).erase j = S u ((q j).val+1) := by
  intro S hi hj heads
  have ci := (mem_filter.mp hi).2
  have cj := (mem_filter.mp hj).2
  constructor
  · ext l
    constructor
    · intro h
      obtain ⟨ne,m⟩ := mem_erase.mp h
      exact mem_filter.mpr ⟨mem_univ _,Nat.succ_le_of_lt
        (Fin.lt_def.mp (lt_of_le_of_ne (heads l m).1 (fun e => ne (ri e.symm)))),
        (mem_filter.mp m).2.2⟩
    · intro h
      obtain ⟨e,f⟩ := (mem_filter.mp h).2
      exact mem_erase.mpr ⟨fun eq => by subst l; omega,mem_filter.mpr ⟨mem_univ _,by omega,f⟩⟩
  · ext l
    constructor
    · intro h
      obtain ⟨ne,m⟩ := mem_erase.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1,Nat.succ_le_of_lt
        (Fin.lt_def.mp (lt_of_le_of_ne (heads l m).2 (fun e => ne (qi e.symm))))⟩
    · intro h
      obtain ⟨e,f⟩ := (mem_filter.mp h).2
      exact mem_erase.mpr ⟨fun eq => by subst l; omega,mem_filter.mpr ⟨mem_univ _,e,by omega⟩⟩

private theorem comparable (r : Fin n → Fin n)
    (hr : ∀ i j, r i ≤ r j → b j ≤ b i ∧ a j+b j ≤ a i+b i) :
    ∀ i j, (b i ≤ b j ∧ a i+b i ≤ a j+b j) ∨
      (b j ≤ b i ∧ a j+b j ≤ a i+b i) := by
  intro i j
  exact (le_total (r j) (r i)).imp (hr j i) (hr i j)

private theorem update (r q : Fin n → Fin n)
    (ord : (((∀ i j, r i ≤ r j → b j ≤ b i ∧ a j+b j ≤ a i+b i) ∧
      (∀ i j, q i ≤ q j → a j ≤ a i)) ∨
     ((∀ i j, r i ≤ r j → a j ≤ a i ∧ b j+a j ≤ b i+a i) ∧
      (∀ i j, q i ≤ q j → b j ≤ b i))))
    (t : ℕ) (s : Finset (Fin n)) (sz : t+1 ≤ s.card)
    (i j : Fin n) (hi : i ∈ s) (hj : j ∈ s)
    (heads : ∀ l ∈ s, r i ≤ r l ∧ q j ≤ q l) :
    value a b (t+1) s =
      if Even (t+1) then max (a i + value a b t (s.erase i)) (a j + value a b t (s.erase j))
      else min (value a b t (s.erase i) - b i) (value a b t (s.erase j) - b j) := by
  rcases Nat.even_or_odd t with ⟨k,h⟩ | ⟨k,h⟩
  · have od : ¬Even (t+1) := by rw [show t = 2*k by omega]; simp
    rw [if_neg od]
    refine le_antisymm (le_min (low a b s _ od hi) (low a b s _ od hj)) ?_
    rw [show t = 2*k by omega]
    rcases ord with ⟨hr,_⟩|⟨hr,hq⟩
    · rw [greedyB a b s hi (fun l hl => hr i l (heads l hl).1)]
      exact min_le_left _ _
    · rcases two_choices_B a b (comparable b a r hr) k s (by omega) i hi
        (fun l hl => hr i l (heads l hl).1) j hj (fun l hl => hq j l (heads l hl).2) with e|e
      · rw [e]; exact min_le_left _ _
      · rw [e]; exact min_le_right _ _
  · have ev : Even (t+1) := ⟨k+1,by omega⟩
    rw [if_pos ev]
    refine le_antisymm ?_ (max_le (high a b s _ ev hi) (high a b s _ ev hj))
    rw [show t = 2*k+1 by omega]
    rcases ord with ⟨hr,hq⟩|⟨hr,_⟩
    · rcases two_choices a b (comparable a b r hr) k s (by omega) i hi
        (fun l hl => hr i l (heads l hl).1) j hj (fun l hl => hq j l (heads l hl).2) with e|e
      · rw [e]; exact le_max_left _ _
      · rw [e]; exact le_max_right _ _
    · rw [greedyA a b s hi (fun l hl =>
        ⟨(hr i l (heads l hl).1).1,by linarith [(hr i l (heads l hl).1).2]⟩)]
      exact le_max_left _ _

/-- The entire table is characterized by the local equations. The two
cutoffs each range from 0 through n. The number of remaining turns is
determined by the cell, so no separate time index is needed. -/
theorem table_iff (k : ℕ) (size : 2*k ≤ n)
    (r q : Fin n → Fin n) (D : ℕ → ℕ → ℚ) :
    Function.Injective r → Function.Injective q →
    (((∀ i j, r i ≤ r j → b j ≤ b i ∧ a j+b j ≤ a i+b i) ∧
      (∀ i j, q i ≤ q j → a j ≤ a i)) ∨
     ((∀ i j, r i ≤ r j → a j ≤ a i ∧ b j+a j ≤ b i+a i) ∧
      (∀ i j, q i ≤ q j → b j ≤ b i))) →
    ((∀ u ≤ n, ∀ v ≤ n,
      let s := univ.filter fun l => u ≤ (r l).val ∧ v ≤ (q l).val
      let t := s.card + 2*k - n
      (t = 0 → D u v = 0) ∧
      (0 < t → ∀ i ∈ s, ∀ j ∈ s, (∀ l ∈ s, r i ≤ r l ∧ q j ≤ q l) →
        D u v = if Even t then max (a i + D ((r i).val+1) v) (a j + D u ((q j).val+1))
          else min (D ((r i).val+1) v - b i) (D u ((q j).val+1) - b j))) ↔
    ∀ u ≤ n, ∀ v ≤ n,
      let s := univ.filter fun l => u ≤ (r l).val ∧ v ≤ (q l).val
      D u v = value a b (s.card + 2*k - n) s) := by
  intro ri qi ord
  let S := fun x y : ℕ => univ.filter fun l => x ≤ (r l).val ∧ y ≤ (q l).val
  let T := fun u v => (S u v).card + 2*k - n
  have step (u v i j) (hi : i ∈ S u v) (hj : j ∈ S u v)
      (heads : ∀ l ∈ S u v, r i ≤ r l ∧ q j ≤ q l)
      (t : ℕ) (e : T u v = t+1) :
      T ((r i).val+1) v = t ∧ T u ((q j).val+1) = t ∧
      value a b (t+1) (S u v) =
        if Even (t+1) then max (a i + value a b t (S ((r i).val+1) v))
          (a j + value a b t (S u ((q j).val+1)))
        else min (value a b t (S ((r i).val+1) v) - b i) (value a b t (S u ((q j).val+1)) - b j) := by
    obtain ⟨x,y⟩ : (S u v).erase i = S ((r i).val+1) v ∧
        (S u v).erase j = S u ((q j).val+1) := cutoffs r q ri qi u v i j hi hj heads
    unfold T at *
    rw [← x,← y,card_erase_of_mem hi,card_erase_of_mem hj]
    exact ⟨by omega,by omega,update a b r q ord t _ (by omega) i j hi hj heads⟩
  constructor
  · intro recu u hu v hv
    change D u v = value a b (T u v) (S u v)
    generalize e : T u v = t
    induction t generalizing u v with
    | zero => exact (recu u hu v hv).1 e
    | succ t ih =>
      have ne : (S u v).Nonempty := by
        apply card_pos.mp
        unfold T at e
        omega
      obtain ⟨i,hi,fi⟩ := exists_min_image (S u v) r ne
      obtain ⟨j,hj,fj⟩ := exists_min_image (S u v) q ne
      have heads := fun l hl => And.intro (fi l hl) (fj l hl)
      obtain ⟨h₁,h₂,bell⟩ := step u v i j hi hj heads t e
      have pos : 0 < T u v := by omega
      have c := (recu u hu v hv).2 pos i hi j hj heads
      change D u v = if Even (T u v) then max (a i + D ((r i).val+1) v) (a j + D u ((q j).val+1))
          else min (D ((r i).val+1) v - b i) (D u ((q j).val+1) - b j) at c
      rw [c,e,ih _ (r i).isLt v hv h₁,ih u hu _ (q j).isLt h₂,bell]
  · intro exactD u hu v hv s t
    have d (x) (hx : x ≤ n) (y) (hy : y ≤ n) : D x y = value a b (T x y) (S x y) :=
      exactD x hx y hy
    constructor
    · intro z
      change T u v = 0 at z
      rw [d u hu v hv,z,value]
    · intro pos i hi j hj heads
      change 0 < T u v at pos
      obtain ⟨w,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      obtain ⟨h₁,h₂,bell⟩ := step u v i j hi hj heads w e
      change D u v = if Even (T u v) then max (a i + D ((r i).val+1) v) (a j + D u ((q j).val+1))
          else min (D ((r i).val+1) v - b i) (D u ((q j).val+1) - b j)
      rw [d u hu v hv,d _ (r i).isLt v hv,d u hu _ (q j).isLt,e,h₁,h₂,bell]

/-- Implement the two-dimensional table in polynomial time whenever the
orders exist. Each nonterminal cell compares at most two continuations. -/
def H1 : Prop :=
  ∃ f : Instance → ℚ, Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat f) ∧
    ∀ g : Instance, (∀ p ∈ g.2, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1.den = 1 ∧ p.2.den = 1) →
    2 * g.1 ≤ g.2.length →
    let n := g.2.length
    let k := g.1
    let a := fun i : Fin n => (g.2.get i).1
    let b := fun i : Fin n => (g.2.get i).2
    ∀ (r q : Fin n → Fin n) (D : ℕ → ℕ → ℚ),
    Function.Injective r → Function.Injective q →
    (((∀ i j, r i ≤ r j → b j ≤ b i ∧ a j+b j ≤ a i+b i) ∧
      (∀ i j, q i ≤ q j → a j ≤ a i)) ∨
     ((∀ i j, r i ≤ r j → a j ≤ a i ∧ b j+a j ≤ b i+a i) ∧
      (∀ i j, q i ≤ q j → b j ≤ b i))) →
    (∀ u ≤ n, ∀ v ≤ n,
      let s := univ.filter fun l => u ≤ (r l).val ∧ v ≤ (q l).val
      let t := s.card + 2*k - n
      (t = 0 → D u v = 0) ∧
      (0 < t → ∀ i ∈ s, ∀ j ∈ s, (∀ l ∈ s, r i ≤ r l ∧ q j ≤ q l) →
        D u v = if Even t then max (a i + D ((r i).val+1) v) (a j + D u ((q j).val+1))
          else min (D ((r i).val+1) v - b i) (D u ((q j).val+1) - b j))) → f g = D 0 0

/-- Remaining game problem with a strict inversion for each player against total. -/
def H2 : Prop :=
  ∃ f : Instance → ℚ, Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat f) ∧
    ∀ g : Instance, (∀ p ∈ g.2, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1.den = 1 ∧ p.2.den = 1) →
    2 * g.1 ≤ g.2.length →
    let n := g.2.length
    let a := fun i : Fin n => (g.2.get i).1
    let b := fun i : Fin n => (g.2.get i).2
    ((∃ i j, b i < b j ∧ a j+b j < a i+b i) ∧
      (∃ i j, a i < a j ∧ b j+a j < b i+a i)) → f g = gameValue g

/-- Polynomial TM2 dispatch by checking for both kinds of inversion. -/
def H3 : Prop :=
  ∀ f h : Instance → ℚ,
    Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat f) →
    Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat h) →
    ∃ w : Instance → ℚ, Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat w) ∧
    ∀ g : Instance,
    let n := g.2.length
    let a := fun i : Fin n => (g.2.get i).1
    let b := fun i : Fin n => (g.2.get i).2
    (((∃ i j, b i < b j ∧ a j+b j < a i+b i) ∧
      (∃ i j, a i < a j ∧ b j+a j < b i+a i)) → w g = h g) ∧
    (¬ ((∃ i j, b i < b j ∧ a j+b j < a i+b i) ∧
      (∃ i j, a i < a j ∧ b j+a j < b i+a i)) → w g = f g)

private theorem aligned_of_no_cross
    (h : ¬ (∃ i j, b i < b j ∧ a j+b j < a i+b i)) :
    ∀ i j, (b i ≤ b j ∧ a i+b i ≤ a j+b j) ∨
      (b j ≤ b i ∧ a j+b j ≤ a i+b i) := by
  intro i j
  rcases lt_trichotomy (b i) (b j) with e|e|e
  · exact Or.inl ⟨e.le,le_of_not_gt fun p => h ⟨i,j,e,p⟩⟩
  · rcases le_total (a i+b i) (a j+b j) with u|u
    · exact Or.inl ⟨e.le,u⟩
    · exact Or.inr ⟨e.ge,u⟩
  · exact Or.inr ⟨e.le,le_of_not_gt fun p => h ⟨j,i,e,p⟩⟩

/-- The table specification is also necessary for any correct solver. -/
theorem necessary (sol : OMA.R_mo_423115_R1.H2) : H1 ∧ H2 := by
  obtain ⟨f,hf,correct⟩ := sol
  refine ⟨⟨f,hf,?_⟩,⟨f,hf,?_⟩⟩
  · intro g good size n k a b r q D ri qi ord recu
    have eq := (table_iff a b k size r q D ri qi ord).mp recu 0 (by omega) 0 (by omega)
    rw [correct g good size,eq]
    simp [gameValue,a,b,k,n]
  · intro g good size n a b cross
    exact correct g good size

theorem main : H1 → H2 → H3 → OMA.R_mo_423115_R1.H2 := by
  rintro ⟨f,hf,table⟩ ⟨h,hh,solve⟩ dispatch
  obtain ⟨w,hw,rule⟩ := dispatch f h hf hh
  refine ⟨w,hw,?_⟩
  intro g good size
  let n := g.2.length
  let k := g.1
  let a := fun i : Fin n => (g.2.get i).1
  let b := fun i : Fin n => (g.2.get i).2
  by_cases cross : (∃ i j, b i < b j ∧ a j+b j < a i+b i) ∧
      (∃ i j, a i < a j ∧ b j+a j < b i+a i)
  · exact ((rule g).1 cross).trans (solve g good size cross)
  rw [(rule g).2 cross]
  obtain ⟨r,q,ri,qi,ord⟩ :
      ∃ r q : Fin n → Fin n, Function.Injective r ∧ Function.Injective q ∧
      (((∀ i j, r i ≤ r j → b j ≤ b i ∧ a j+b j ≤ a i+b i) ∧
      (∀ i j, q i ≤ q j → a j ≤ a i)) ∨
     ((∀ i j, r i ≤ r j → a j ≤ a i ∧ b j+a j ≤ b i+a i) ∧
      (∀ i j, q i ≤ q j → b j ≤ b i))) := by
    by_cases c : ∃ i j, b i < b j ∧ a j+b j < a i+b i
    · obtain ⟨r,q,ri,qi,hr,hq⟩ :=
        ordered_ranks b a (aligned_of_no_cross b a (fun x => cross ⟨c,x⟩))
      exact ⟨r,q,ri,qi,Or.inr ⟨hr,hq⟩⟩
    · obtain ⟨r,q,ri,qi,hr,hq⟩ := ordered_ranks a b (aligned_of_no_cross a b c)
      exact ⟨r,q,ri,qi,Or.inl ⟨hr,hq⟩⟩
  let D := fun u v : ℕ =>
    let s := univ.filter fun l => u ≤ (r l).val ∧ v ≤ (q l).val
    value a b (s.card + 2*k - n) s
  have eq := table g good size r q D ri qi ord
    ((table_iff a b k size r q D ri qi ord).mpr (by intros; rfl))
  rw [eq]
  simp [D,gameValue,a,b,k,n]

end OMA.R_mo_423115_R1_H2_R2
