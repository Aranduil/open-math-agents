import OMAReductions.R_oeis_a067992_R2_H2_R3

-- Credit: @Falcury
/-!
A simultaneous parity identity for greedy walks. The parity bound itself is
already proved by @kumagi in the imported reduction. We use its separation
lemma, incident-edge image argument and summation by fibers, but stop the walk
at a different time for each vertex. This accounts for the loop, initial
vertex, terminal vertex and even pairs of early arrivals at escaping rows.
Source: https://github.com/lefttosolve2/open-math-agents/pull/404701
-/

namespace FirstDeparture
open Finset OMA.R_oeis_a067992_R2_H2_R3

/-- Last time considered at x. Stop immediately before its first departure
out of the selected row, or at the end if it never leaves. -/
def stop (w : ℕ → ℕ) (n x : ℕ) (s : Finset ℕ) : ℕ :=
  (insert n ((range n).filter fun i => w i = x ∧ w (i+1) ∉ s)).min' (by simp)

lemma stop_spec (w : ℕ → ℕ) (n x : ℕ) (s : Finset ℕ) :
    let k := stop w n x s
    (k = n ∨ (k < n ∧ w k = x ∧ w (k+1) ∉ s)) ∧
    ∀ i < k, w i = x → w (i+1) ∈ s := by
  let f := insert n ((range n).filter fun i => w i = x ∧ w (i+1) ∉ s)
  intro k
  constructor
  · have m : k ∈ f := min'_mem f (by simp [f])
    simpa [f] using m
  · intro i hi hx
    by_contra ht
    exact hi.not_ge (min'_le f i (by simp [f, hi.trans_le
      (show k ≤ n from min'_le f n (mem_insert_self _ _)), hx, ht]))

/-- Arrivals from outside the row before the stopping time, counting
the initial point as one arrival. -/
def arrivals (w : ℕ → ℕ) (k x : ℕ) (s : Finset ℕ) : ℕ :=
  ((range k).filter fun i => w (i+1) = x ∧ w i ∉ s).card + if w 0 = x then 1 else 0

def paid (w : ℕ → ℕ) (n x : ℕ) (s : Finset ℕ) : ℕ :=
  let k := stop w n x s
  let a := arrivals w k x s
  if k = n then a else 2 * (a / 2)

def credit (w : ℕ → ℕ) (n x : ℕ) (s : Finset ℕ) : ℕ :=
  if stop w n x s = n then (if w n = x then 1 else 0) else (s.erase x).card % 2

lemma telescope (w : ℕ → ℕ) (x k : ℕ) :
    ((range k).filter (fun i => w (i+1) = x)).card + (if w 0 = x then 1 else 0) =
    ((range k).filter (fun i => w i = x)).card + (if w k = x then 1 else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [range_add_one, filter_insert, filter_insert]
    by_cases h : w k = x <;> by_cases h' : w (k+1) = x <;>
      simp [h, h'] at * <;> omega

section Traffic
variable {w : ℕ → ℕ} {n : ℕ}
  (sep : ∀ i j : ℕ, i < j → j < n →
    ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j)))
  (greedy : ∀ i < n, ∀ t : ℕ, 0 < t → t < w (i+1) → Nat.Coprime (w i) t →
    ∃ j < i, (w j = w i ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w i))
  (cp : ∀ i < n, Nat.Coprime (w i) (w (i+1)))
  (pos : ∀ i ≤ n, 0 < w i)

include sep greedy cp pos in
lemma local_count (x : ℕ) (s : Finset ℕ)
    (row : ∀ t ∈ s, 0 < t ∧ Nat.Coprime x t)
    (down : ∀ t ∈ s, ∀ y : ℕ, 0 < y → y < t → Nat.Coprime x y → y ∈ s) :
    let I := (range n).filter fun i => w (i+1) = x ∧ w i ∈ s
    let O := (range n).filter fun i => w i = x ∧ w (i+1) ∈ s
    I.card + paid w n x s = O.card + credit w n x s := by
  intro I O
  let k := stop w n x s
  obtain ⟨alt,before⟩ := stop_spec w n x s
  change k = n ∨ (k < n ∧ w k = x ∧ w (k+1) ∉ s) at alt
  have kn : k ≤ n := by omega
  have cover (h : k ≠ n) (t : ℕ) (ht : t ∈ s) :
      ∃ j < k, (w j = x ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = x) := by
    obtain ⟨hk,hx,ht'⟩ := alt.resolve_left h
    have lt : t < w (k+1) := by
      by_contra! hh
      rcases hh.eq_or_lt with he|he
      · exact ht' (he.symm ▸ ht)
      exact ht' (down t ht _ (pos _ hk) he (hx ▸ cp k hk))
    simpa only [hx] using greedy k hk t (row t ht).1 lt (hx.symm ▸ (row t ht).2)
  have cutI : I = (range k).filter fun i => w (i+1) = x ∧ w i ∈ s := by
    ext i
    simp only [I, mem_filter, mem_range]
    refine ⟨fun ⟨hi,hx,ht⟩ => ⟨?_,hx,ht⟩,fun h => ⟨lt_of_lt_of_le h.1 kn,h.2⟩⟩
    by_contra! hh
    obtain ⟨j,hj,h⟩ := cover (by omega) _ ht
    rw [← hx] at h
    exact sep j i (by omega) hi h.symm
  have cutO : O = (range k).filter fun i => w i = x := by
    ext i
    simp only [O, mem_filter, mem_range]
    refine ⟨fun ⟨hi,hx,ht⟩ => ⟨?_,hx⟩,fun h => ⟨lt_of_lt_of_le h.1 kn,h.2,before _ h.1 h.2⟩⟩
    by_contra! hh
    obtain ⟨j,hj,h⟩ := cover (by omega) _ ht
    rw [← hx] at h
    exact sep j i (by omega) hi h
  have flow : I.card + arrivals w k x s = O.card + (if w k = x then 1 else 0) := by
    rw [cutI, cutO, ← telescope]
    unfold arrivals
    rw [← add_assoc, ← card_union_of_disjoint]
    · congr 2
      ext i
      simp only [mem_union,mem_filter]
      tauto
    · rw [disjoint_left]
      exact fun _ a b => (mem_filter.mp b).2.2 (mem_filter.mp a).2.2
  unfold paid credit
  change I.card + (if k = n then arrivals w k x s else 2 * (arrivals w k x s / 2)) = O.card + (if k = n then _ else _)
  split
  · rename_i h
    rw [h] at flow ⊢
    exact flow
  rename_i h
  rw [if_pos (alt.resolve_left h).2.1] at flow
  have sat : I.image w ∪ O.image (fun j => w (j+1)) = s := by
    ext t
    constructor
    · intro ht
      rcases mem_union.mp ht with ht|ht
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
        exact (mem_filter.mp hi).2.2
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
        exact (mem_filter.mp hi).2.2
    intro ht
    obtain ⟨j,hj,hj'⟩ := cover h t ht
    rcases hj' with ⟨eq,rfl⟩|⟨rfl,eq⟩
    · exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),eq,ht⟩,rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),eq,ht⟩,rfl⟩)
  have iinj : Set.InjOn w I := by
    intro i hi j hj e
    obtain ⟨hi,ei,_⟩ := mem_filter.mp hi
    obtain ⟨hj,ej,_⟩ := mem_filter.mp hj
    exact separate sep (mem_range.mp hi) (mem_range.mp hj) (.inl ⟨e,ei.trans ej.symm⟩)
  have oinj : Set.InjOn (fun j => w (j+1)) O := by
    intro i hi j hj e
    obtain ⟨hi,ei,_⟩ := mem_filter.mp hi
    obtain ⟨hj,ej,_⟩ := mem_filter.mp hj
    exact separate sep (mem_range.mp hi) (mem_range.mp hj) (.inl ⟨ei.trans ej.symm,e⟩)
  have common : I.image w ∩ O.image (fun j => w (j+1)) = s ∩ {x} := by
    ext t
    simp only [mem_inter,mem_singleton]
    constructor
    · rintro ⟨h₁,h₂⟩
      obtain ⟨i,hi,ei⟩ := mem_image.mp h₁
      obtain ⟨j,hj,ej⟩ := mem_image.mp h₂
      obtain ⟨hi,ix,hm⟩ := mem_filter.mp hi
      obtain ⟨hj,jx,_⟩ := mem_filter.mp hj
      have e := separate sep (mem_range.mp hi) (mem_range.mp hj) (.inr ⟨ei.trans ej.symm,ix.trans jx.symm⟩)
      subst j
      exact ⟨ei ▸ hm,ei.symm.trans jx⟩
    rintro ⟨hx,rfl⟩
    obtain ⟨j,hj,hj'⟩ := cover h t hx
    have hjn := mem_range.mpr (hj.trans_le kn)
    rcases hj' with g|g <;>
      exact ⟨mem_image.mpr ⟨j,mem_filter.mpr ⟨hjn,g.2,g.1.symm ▸ hx⟩,g.1⟩,
        mem_image.mpr ⟨j,mem_filter.mpr ⟨hjn,g.1,g.2.symm ▸ hx⟩,g.2⟩⟩
  have count := card_union_add_card_inter (I.image w) (O.image (fun j => w (j+1)))
  rw [sat, common, card_image_of_injOn iinj, card_image_of_injOn oinj] at count
  by_cases hx : x ∈ s
  · rw [show s ∩ {x} = {x} from inter_eq_right.mpr (singleton_subset_iff.mpr hx),
        card_singleton] at count
    rw [card_erase_of_mem hx]
    have := card_pos.mpr ⟨x,hx⟩
    omega
  · rw [show s ∩ {x} = ∅ by ext t; simp; grind,card_empty] at count
    rw [erase_eq_of_notMem hx]
    omega

include sep greedy cp pos in
/-- Every row with no departure outside contributes all its external
arrivals. Other rows contribute their external arrivals up to the first
departure outside, rounded down to an even number. The sum is exactly
the number of departing rows of odd off-diagonal degree, plus one if
the final vertex is in range and did not depart outside. -/
theorem balance (B : ℕ) (S : ℕ → Finset ℕ)
    (bd : ∀ x y, y ∈ S x → x ≤ B)
    (sym : ∀ x y, y ∈ S x ↔ x ∈ S y)
    (rows : ∀ x, ∀ t ∈ S x, 0 < t ∧ Nat.Coprime x t)
    (down : ∀ x, ∀ t ∈ S x, ∀ y : ℕ, 0 < y → y < t → Nat.Coprime x y → y ∈ S x)
    : (∑ x ∈ range (B+1), paid w n x (S x)) =
      ∑ x ∈ range (B+1), credit w n x (S x) := by
  let F := range (B+1)
  let I := fun x => (range n).filter fun i => w (i+1) = x ∧ w i ∈ S x
  let O := fun x => (range n).filter fun i => w i = x ∧ w (i+1) ∈ S x
  let E := (range n).filter fun i => w (i+1) ∈ S (w i)
  have hi : E.card = ∑ x ∈ F, (I x).card := by
    rw [card_eq_sum_card_fiberwise (f := fun i => w (i+1)) (t := F) (s := E)
      (fun i h => mem_range.mpr (Nat.lt_succ_of_le
        (bd _ _ ((sym _ _).mp (mem_filter.mp h).2))))]
    apply sum_congr rfl
    intro x _
    congr 1
    ext i
    simp only [E,I,mem_filter]
    rw [sym (w i) (w (i+1))]
    by_cases h : w (i+1) = x <;> simp [h, and_comm]
  have ho : E.card = ∑ x ∈ F, (O x).card := by
    rw [card_eq_sum_card_fiberwise (f := w) (t := F) (s := E)
      (fun i h => mem_range.mpr (Nat.lt_succ_of_le (bd _ _ (mem_filter.mp h).2)))]
    apply sum_congr rfl
    intro x _
    congr 1
    ext i
    simp only [E,O,mem_filter]
    by_cases h : w i = x <;> simp [h, and_comm]
  have e : (∑ x ∈ F, ((I x).card + paid w n x (S x))) =
      ∑ x ∈ F, ((O x).card + credit w n x (S x)) :=
    sum_congr rfl fun x _ => local_count sep greedy cp pos x (S x) (rows x) (down x)
  rw [sum_add_distrib, sum_add_distrib, ← hi, ← ho] at e
  exact Nat.add_left_cancel e

/-- Static bound. No charge at the designated vertex, no double
charge at the terminal vertex, and the loop never affects the degree. -/
def bound (u z x : ℕ) (s : Finset ℕ) : ℕ :=
  if x = u then 0 else if x = z then 1 else (s.erase x).card % 2

include sep greedy cp pos in
theorem sharper (B u v : ℕ) (S : ℕ → Finset ℕ)
    (bd : ∀ x y, y ∈ S x → x ≤ B)
    (sym : ∀ x y, y ∈ S x ↔ x ∈ S y)
    (rows : ∀ x, ∀ t ∈ S x, 0 < t ∧ Nat.Coprime x t)
    (down : ∀ x, ∀ t ∈ S x, ∀ y : ℕ, 0 < y → y < t → Nat.Coprime x y → y ∈ S x)
    (atU : ∀ t : ℕ, 0 < t → Nat.Coprime u t → (t ∈ S u ↔ t < v))
    (ub : u ≤ B) (ne : u ≠ w n)
    (small : ∀ i < n, w i = u → w (i+1) < v) :
    ((range n).filter fun i => w (i+1) = u ∧ v ≤ w i).card +
        (if w 0 = u then 1 else 0) ≤
        ∑ x ∈ range (B+1), bound u (w n) x (S x) := by
  have stay : stop w n u (S u) = n := by
    rcases (stop_spec w n u (S u)).1 with h|⟨hi,hx,ht⟩
    · exact h
    · have hc := cp _ hi
      rw [hx] at hc
      exact (ht ((atU _ (pos _ hi) hc).mpr (small _ hi hx))).elim
  have hu : u ∈ range (B+1) := mem_range.mpr (by omega)
  apply le_trans _ (le_trans (single_le_sum (f := fun x => paid w n x (S x))
    (fun _ _ => Nat.zero_le _) hu) ?_)
  · simp only [paid,stay,if_true,arrivals]
    apply Nat.add_le_add_right
    apply card_le_card
    intro i hi
    obtain ⟨hm,hx,hl⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hm,hx,fun ht => hl.not_gt ?_⟩
    have hc := (cp i (mem_range.mp hm)).symm
    rw [hx] at hc
    exact (atU _ (pos i (mem_range.mp hm).le) hc).mp ht
  rw [balance sep greedy cp pos B S bd sym rows down]
  apply sum_le_sum
  intro x _
  unfold bound credit
  by_cases h : x = u
  · subst x
    simp [stay, Ne.symm ne]
  rw [if_neg h]
  split_ifs <;> first | omega | grind

end Traffic
end FirstDeparture

open Finset FirstDeparture in
theorem OMA.solution : OMA.R_oeis_a067992_R2_H2_R3.H1 := by
  intro w n sep greedy cp pos B u v S bd sym rows down atU ub ne small
  have h := sharper sep greedy cp pos B u v S bd sym rows down atU ub ne small
  refine le_trans (Nat.le_add_right _ _) (le_trans h ?_)
  have g : (∑ x ∈ range (B+1), bound u (w n) x (S x)) ≤
      ∑ x ∈ range (B+1), ((if x = 1 then 1 else (S x).card % 2) +
        (if x = w n then 1 else 0)) := by
    refine sum_le_sum fun x _ => ?_
    unfold bound
    by_cases h1 : x = 1
    · split_ifs <;> omega
    have hn : x ∉ S x := fun hx => h1 (by simpa using (rows x x hx).2)
    rw [erase_eq_of_notMem hn, if_neg h1]
    split_ifs <;> omega
  rw [sum_add_distrib, sum_ite_eq'] at g
  split at g <;> omega
