import OMAReductions.R_oeis_a067992_R2
import Mathlib

/-!
# Parity of finite lower sets in the coprime graph
Reduction of oeis-a067992.R2.H2 by @kumagi.
Source: https://oeis.org/A067992.

Use a finite symmetric selection of coprime edges which is an initial
segment at each vertex. For a row with a departure outside it the low
edges are exhausted. Its incoming excess is at most one, hence zero
or negative for even degree. Incomplete rows can have positive excess
only at the final vertex. This replaces a count of all crossed rows
by a static count of odd degrees. Summation bounds the traffic into
a row which has never left the lower set.

We use the primitive uniqueness of @LDJAI in #70444. The symmetric
budget viewpoint comes from oeis-a067992.R4. The return matching and
large-arrival transfer are adapted from @MonMothma1ABY in
reductions/oeis-a067992.R4.H2.R1.lean.
-/

namespace OMA.R_oeis_a067992_R2_H2_R3
open Finset
open OMA.S_oeis_a067992 OMA.R_oeis_a067992_R2


/-- Finite parity bound, proved below by the theorem budget. -/
def H1 : Prop := ∀ (w : ℕ → ℕ) (n : ℕ),
    (∀ i j : ℕ, i < j → j < n →
      ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j))) →
    (∀ i < n, ∀ t : ℕ, 0 < t → t < w (i+1) → Nat.Coprime (w i) t →
      ∃ j < i, (w j = w i ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w i)) →
    (∀ i < n, Nat.Coprime (w i) (w (i+1))) → (∀ i ≤ n, 0 < w i) →
    ∀ (B u v : ℕ) (S : ℕ → Finset ℕ),
      (∀ x y, y ∈ S x → x ≤ B) →
      (∀ x y, y ∈ S x ↔ x ∈ S y) →
      (∀ x, ∀ t ∈ S x, 0 < t ∧ Nat.Coprime x t) →
      (∀ x, ∀ t ∈ S x, ∀ y : ℕ, 0 < y → y < t → Nat.Coprime x y → y ∈ S x) →
      (∀ t : ℕ, 0 < t → Nat.Coprime u t → (t ∈ S u ↔ t < v)) →
      u ≤ B → u ≠ w n → (∀ i < n, w i = u → w (i+1) < v) →
      ((range n).filter fun i => w (i+1) = u ∧ v ≤ w i).card ≤
        (∑ x ∈ range (B+1), if x = 1 then 1 else (S x).card % 2) + 1

/-- Remaining walk question only for triples surviving every static parity test. -/
def H2 : Prop :=
    ∀ d u v : ℕ, d ∈ ({2,3,4,5,6,8,10,12} : Finset ℕ) → 1 < u → u < v →
    Nat.Coprime u v →
    (∀ (B : ℕ) (S : ℕ → Finset ℕ), u ≤ B →
      (∀ x y, y ∈ S x → x ≤ B) →
      (∀ x y, y ∈ S x ↔ x ∈ S y) →
      (∀ x, ∀ t ∈ S x, 0 < t ∧ Nat.Coprime x t) →
      (∀ x, ∀ t ∈ S x, ∀ y : ℕ, 0 < y → y < t → Nat.Coprime x y → y ∈ S x) →
      (∀ t : ℕ, 0 < t → Nat.Coprime u t → (t ∈ S u ↔ t < v)) →
      ((Ico v (d*v)).filter (Nat.Coprime (d*u))).card ≤
        2*((∑ x ∈ range (B+1), if x = 1 then 1 else (S x).card % 2) + 1)) →
    ∀ (w : ℕ → ℕ) (n : ℕ),
    (∀ i j : ℕ, i < j → j < n →
      ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j))) →
    (∀ i < n, ∀ t : ℕ, 0 < t → t < w (i+1) → Nat.Coprime (w i) t →
      ∃ j < i, (w j = w i ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w i)) →
    (∀ i < n, Nat.Coprime (w i) (w (i+1))) → (∀ i ≤ n, 0 < w i) →
    w 0 = 1 → w n = d*u →
    (∀ i < n, ¬ ((w i = u ∧ w (i+1) = v) ∨ (w i = v ∧ w (i+1) = u))) →
    ∃ t : ℕ, 0 < t ∧ t < d*v ∧ Nat.Coprime (d*u) t ∧
      ∀ i < n, ¬ ((w i = d*u ∧ w (i+1) = t) ∨ (w i = t ∧ w (i+1) = d*u))

section Traffic
variable {w : ℕ → ℕ} {n : ℕ}
  (sep : ∀ i j : ℕ, i < j → j < n →
    ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j)))
  (greedy : ∀ i < n, ∀ t : ℕ, 0 < t → t < w (i+1) → Nat.Coprime (w i) t →
    ∃ j < i, (w j = w i ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w i))
  (cp : ∀ i < n, Nat.Coprime (w i) (w (i+1)))
  (pos : ∀ i ≤ n, 0 < w i)

include sep in
lemma separate {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : (w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j)) :
    i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (sep i j l hj h).elim
  · exact l
  · apply False.elim
    apply sep j i l hi
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨a.symm,b.symm⟩
    · exact .inr ⟨b.symm,a.symm⟩

include sep greedy cp pos in
lemma later (i j : ℕ) (h : i < j) (hj : j < n) (he : w (j+1) = w i) :
    w (i+1) < w j := by
  rcases lt_trichotomy (w (i+1)) (w j) with l|l|l
  · exact l
  · exact (sep i j h hj (.inr ⟨he.symm,l⟩)).elim
  · obtain ⟨k,hk,e⟩ := greedy i (h.trans hj) _ (pos j hj.le) l (he ▸ (cp j hj).symm)
    rw [← he] at e
    exact (sep k j (hk.trans h) hj e.symm).elim

include sep greedy cp pos in
lemma local_flow (x : ℕ) (S : Finset ℕ)
    (row : ∀ t ∈ S, 0 < t ∧ Nat.Coprime x t)
    (down : ∀ t ∈ S, ∀ y : ℕ, 0 < y → y < t → Nat.Coprime x y → y ∈ S) :
    let I := (range n).filter fun i => w (i+1) = x ∧ w i ∈ S
    let O := (range n).filter fun i => w i = x ∧ w (i+1) ∈ S
    I.card ≤ O.card + (if x = 1 then 1 else S.card % 2) + (if x = w n then 1 else 0) := by
  intro I O
  have inc (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) (h : i < j) : i+1 ∈ O := by
    obtain ⟨_,ei,_⟩ := mem_filter.mp hi
    obtain ⟨hj',ej,mj⟩ := mem_filter.mp hj
    have jn := mem_range.mp hj'
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),ei,?_⟩
    by_cases hh : i+1 = j
    · rw [hh, ej, ← ei, hh]; exact mj
    have lt := later sep greedy cp pos (i+1) j (by omega) jn (ej.trans ei.symm)
    exact down _ mj _ (pos _ (by omega)) lt (ei ▸ cp (i+1) (by omega))
  have bound : I.card ≤ O.card + 1 := by
    by_cases he : I.Nonempty
    · let j := I.max' he
      have hj : j ∈ I := I.max'_mem he
      have hl : (I.erase j).card ≤ O.card := by
        refine card_le_card_of_injOn (fun i => i+1) ?_ (fun i _ k _ h => Nat.succ.inj h)
        intro i hi
        obtain ⟨hne,hm⟩ := mem_erase.mp hi
        exact inc i hm j hj (lt_of_le_of_ne (I.le_max' i hm) hne)
      rw [card_erase_of_mem hj] at hl
      omega
    · simp [not_nonempty_iff_eq_empty.mp he]
  by_cases hx : x = 1
  · rw [if_pos hx]; omega
  by_cases hx' : x = w n
  · rw [if_pos hx']; omega
  by_cases leave : ∃ i < n, w i = x ∧ w (i+1) ∉ S
  · obtain ⟨k,hk,hkx,hout⟩ := leave
    have sat : I.image w ∪ O.image (fun j => w (j+1)) = S := by
      ext t
      constructor
      · intro h
        rcases mem_union.mp h with h|h
        · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
          exact (mem_filter.mp hi).2.2
        · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
          exact (mem_filter.mp hi).2.2
      intro ht
      have lt : t < w (k+1) := by
        by_contra! hh
        rcases hh.eq_or_lt with he|he
        · exact hout (he.symm ▸ ht)
        exact hout (down t ht _ (pos _ hk) he (hkx ▸ cp k hk))
      obtain ⟨j,hj,e⟩ := greedy k hk t (row t ht).1 lt (hkx.symm ▸ (row t ht).2)
      rw [hkx] at e
      rcases e with ⟨eq,rfl⟩|⟨rfl,eq⟩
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
    have dis : Disjoint (I.image w) (O.image (fun j => w (j+1))) := by
      rw [disjoint_left]
      intro t h₁ h₂
      obtain ⟨i,hi,ei⟩ := mem_image.mp h₁
      obtain ⟨j,hj,ej⟩ := mem_image.mp h₂
      obtain ⟨hi,ix,_⟩ := mem_filter.mp hi
      obtain ⟨hj,jx,_⟩ := mem_filter.mp hj
      have e := separate sep (mem_range.mp hi) (mem_range.mp hj) (.inr ⟨ei.trans ej.symm,ix.trans jx.symm⟩)
      subst j
      have h := cp i (mem_range.mp hi)
      rw [ix,jx] at h
      exact hx (by simpa using h)
    have e := congrArg Finset.card sat
    rw [card_union_of_disjoint dis,card_image_of_injOn iinj,card_image_of_injOn oinj] at e
    rw [if_neg hx]
    omega
  · push Not at leave
    have h : I.card ≤ O.card := by
      refine card_le_card_of_injOn (fun i => i+1) ?_ (fun i _ k _ e => Nat.succ.inj e)
      intro i hi
      obtain ⟨hi,ei,_⟩ := mem_filter.mp hi
      have := mem_range.mp hi
      have nlt : i+1 < n := lt_of_le_of_ne (by omega) (by intro e;rw [e] at ei;exact hx' ei.symm)
      exact mem_filter.mpr ⟨mem_range.mpr nlt,ei,leave _ nlt ei⟩
    omega

include sep greedy cp pos in
theorem budget (B u v : ℕ) (S : ℕ → Finset ℕ)
    (bd : ∀ x y, y ∈ S x → x ≤ B)
    (sym : ∀ x y, y ∈ S x ↔ x ∈ S y)
    (rows : ∀ x, ∀ t ∈ S x, 0 < t ∧ Nat.Coprime x t)
    (down : ∀ x, ∀ t ∈ S x, ∀ y : ℕ, 0 < y → y < t → Nat.Coprime x y → y ∈ S x)
    (atU : ∀ t : ℕ, 0 < t → Nat.Coprime u t → (t ∈ S u ↔ t < v))
    (ub : u ≤ B) (ne : u ≠ w n)
    (small : ∀ i < n, w i = u → w (i+1) < v) :
    ((range n).filter fun i => w (i+1) = u ∧ v ≤ w i).card ≤
      (∑ x ∈ range (B+1), if x = 1 then 1 else (S x).card % 2) + 1 := by
  let F := range (B+1)
  let A := (range n).filter fun i => w (i+1) = u ∧ v ≤ w i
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
  have sink : (I u).card + A.card ≤ (O u).card := by
    have dj : Disjoint (I u) A := by
      rw [disjoint_left]
      intro i hi ha
      obtain ⟨_,_,hm⟩ := mem_filter.mp hi
      obtain ⟨_,_,hv⟩ := mem_filter.mp ha
      exact hv.not_gt ((atU _ (rows _ _ hm).1 (rows _ _ hm).2).mp hm)
    rw [← card_union_of_disjoint dj]
    refine card_le_card_of_injOn (fun i => i+1) ?_ (fun i _ j _ h => Nat.succ.inj h)
    intro i h
    have e : i < n ∧ w (i+1) = u := by
      rcases mem_union.mp h with h|h <;>
        exact ⟨mem_range.mp (mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
    have lt : i+1 < n := lt_of_le_of_ne e.1 (by intro h;exact ne (e.2.symm.trans (congrArg w h)))
    exact mem_filter.mpr ⟨mem_range.mpr lt,e.2,(atU _ (pos _ lt) (e.2 ▸ cp _ lt)).mpr
      (small _ lt e.2)⟩
  have sumBd : (∑ x ∈ F, ((I x).card + if x = u then A.card else 0)) ≤
      ∑ x ∈ F, ((O x).card + (if x = 1 then 1 else (S x).card % 2) +
        (if x = w n then 1 else 0)) := by
    apply sum_le_sum
    intro x _
    by_cases h : x = u
    · subst x
      rw [if_pos rfl]
      omega
    rw [if_neg h,add_zero]
    exact local_flow sep greedy cp pos x (S x) (rows x) (down x)
  have hu : u ∈ F := mem_range.mpr (by omega)
  rw [sum_add_distrib, sum_ite_eq', if_pos hu, ← hi, sum_add_distrib,
    sum_add_distrib, ← ho, sum_ite_eq'] at sumBd
  change A.card ≤ (∑ x ∈ F, if x = 1 then 1 else (S x).card % 2) + 1
  split at sumBd <;> omega

end Traffic

theorem parity : H1 := fun _ _ sep greedy cp pos => budget sep greedy cp pos

lemma match_returns (w : ℕ → ℕ) (n x v : ℕ) (he : w n = x)
    (hr : ∀ i j : ℕ, i < j → j < n → w (j+1) = w i → w (i+1) < w j) :
    ((range n).filter fun i => w i = x ∧ v ≤ w (i+1)).card ≤
    ((range n).filter fun j => w (j+1) = x ∧ v ≤ w j).card := by
  classical
  have ex (i : ℕ) : ∃ k, i < k ∧ (i < n → w k = x) := by
    by_cases hi : i < n
    · exact ⟨n, hi, fun _ => he⟩
    · exact ⟨i+1, by omega, fun h => (hi h).elim⟩
  let f (i : ℕ) := Nat.find (ex i)
  have spec (i : ℕ) : i < f i ∧ (i < n → w (f i) = x) := Nat.find_spec (ex i)
  have bound {i k : ℕ} (h : i < k) (hk : w k = x) : f i ≤ k :=
    Nat.find_min' (ex i) ⟨h, fun _ => hk⟩
  apply card_le_card_of_injOn (fun i => f i - 1)
  · intro i hi
    obtain ⟨hi, hix, hv⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    obtain ⟨hlt, hw⟩ := spec i
    have hle := bound hin he
    have hret : w (f i - 1 + 1) = x := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ f i)]
      exact hw hin
    change f i - 1 ∈ ((range n).filter fun j => w (j+1) = x ∧ v ≤ w j)
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), hret, ?_⟩
    by_cases h : i = f i - 1
    · rw [← h, hix, show x = w (i+1) from by rw [h]; exact hret.symm]
      exact hv
    · exact hv.trans (hr i (f i - 1) (by omega) (by omega) (hret.trans hix.symm)).le
  · intro i hi j hj eq
    have hix := (mem_filter.mp hi).2.1
    have hjx := (mem_filter.mp hj).2.1
    have hi' := (spec i).1
    have hj' := (spec j).1
    change f i - 1 = f j - 1 at eq
    rcases lt_trichotomy i j with h | h | h
    · have := bound h hjx
      omega
    · exact h
    · have := bound h hix
      omega

/-- The number of high arrivals at x is bounded by the number at u if
every source of the former is a source of the latter. -/
lemma compare_arrivals (w : ℕ → ℕ) (n u v x : ℕ)
    (sep : ∀ i j : ℕ, i < j → j < n →
      ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j)))
    (link : ∀ i < n, w (i+1) = x → v ≤ w i →
      ∃ j < n, w j = w i ∧ w (j+1) = u) :
    ((range n).filter fun i => w (i+1) = x ∧ v ≤ w i).card ≤
    ((range n).filter fun j => w (j+1) = u ∧ v ≤ w j).card := by
  refine le_trans ?_ (card_image_le (f := w))
  apply card_le_card_of_injOn w
  · intro i hi
    obtain ⟨hi, hix, hv⟩ := mem_filter.mp hi
    obtain ⟨j, hj, hji, hju⟩ := link i (mem_range.mp hi) hix hv
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hju, hji.symm ▸ hv⟩, hji⟩
  · intro i hi j hj eq
    obtain ⟨hi, hix, _⟩ := mem_filter.mp hi
    obtain ⟨hj, hjx, _⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact (sep i j h (mem_range.mp hj) (.inl ⟨eq, hix.trans hjx.symm⟩)).elim
    · exact h
    · exact (sep j i h (mem_range.mp hi) (.inl ⟨eq.symm, hjx.trans hix.symm⟩)).elim


/- A concrete exclusion. The boundary is a self-conjugate partition.
At (2,19,20) the interval has ten eligible neighbors, but there are only
three charged rows. The final vertex costs at most one more. -/
set_option maxHeartbeats 1500000 in
theorem example_cut :
    ∃ B : ℕ, ∃ S : ℕ → Finset ℕ, 19 ≤ B ∧
      (∀ x y, y ∈ S x → x ≤ B) ∧
      (∀ x y, y ∈ S x ↔ x ∈ S y) ∧
      (∀ x, ∀ t ∈ S x, 0 < t ∧ Nat.Coprime x t) ∧
      (∀ x, ∀ t ∈ S x, ∀ y : ℕ, 0 < y → y < t → Nat.Coprime x y → y ∈ S x) ∧
      (∀ t : ℕ, 0 < t → Nat.Coprime 19 t → (t ∈ S 19 ↔ t < 20)) ∧
      2*((∑ x ∈ range (B+1), if x = 1 then 1 else (S x).card % 2) + 1) <
        ((Ico 20 (2*20)).filter (Nat.Coprime (2*19))).card := by
  let c := fun x : ℕ => if x = 0 then 0 else if x ≤ 8 then 35 else if x ≤ 14 then 30
    else if x ≤ 17 then 27 else if x = 18 then 24 else if x = 19 then 19
    else if x ≤ 24 then 18 else if x ≤ 27 then 17 else if x ≤ 30 then 14
    else if x ≤ 35 then 8 else 0
  let S := fun x => (Icc 1 (c x)).filter (Nat.Coprime x)
  have aux (x y : ℕ) (hy : 1 ≤ y) (hxy : y ≤ c x) : 1 ≤ x ∧ x ≤ 35 ∧ x ≤ c y := by
    unfold c at hxy ⊢
    grind (splits := 30)
  have bound (x y : ℕ) (h : y ∈ S x) : x ≤ 35 := by
    obtain ⟨hy,hxy⟩ := mem_Icc.mp (mem_filter.mp h).1
    exact (aux x y hy hxy).2.1
  have flip (x y : ℕ) (h : y ∈ S x) : x ∈ S y := by
    obtain ⟨hm,hc⟩ := mem_filter.mp h
    obtain ⟨hy,hxy⟩ := mem_Icc.mp hm
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,hc.symm⟩
    exact ⟨(aux x y hy hxy).1,(aux x y hy hxy).2.2⟩
  refine ⟨35,S,by decide,bound,fun x y => ⟨flip x y,flip y x⟩,?_,?_,?_,?_⟩
  · intro x t ht
    exact ⟨(mem_Icc.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
  · intro x t ht y hy hyt hc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hy,hyt.le.trans (mem_Icc.mp (mem_filter.mp ht).1).2⟩,hc⟩
  · intro t ht hc
    simp only [S,mem_filter,mem_Icc,show c 19 = 19 by rfl]
    omega
  · unfold S c
    decide +kernel



lemma test_bound (h₁ : H1) (w : ℕ → ℕ) (n d u v : ℕ)
  (sep : ∀ i j : ℕ, i < j → j < n →
    ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j)))
  (greedy : ∀ i < n, ∀ t : ℕ, 0 < t → t < w (i+1) → Nat.Coprime (w i) t →
    ∃ j < i, (w j = w i ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w i))
  (cp : ∀ i < n, Nat.Coprime (w i) (w (i+1)))
  (pos : ∀ i ≤ n, 0 < w i) (hd : 1 < d) (hu : 0 < u) (hv : 0 < v)
  (huv : Nat.Coprime u v) (endpt : w n = d*u)
  (miss : ∀ i < n, ¬ ((w i = u ∧ w (i+1) = v) ∨ (w i = v ∧ w (i+1) = u)))
  (full : ∀ t : ℕ, 0 < t → t < d*v → Nat.Coprime (w n) t →
    ∃ j < n, (w j = w n ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w n)) :
    ∀ (B : ℕ) (S : ℕ → Finset ℕ), u ≤ B →
      (∀ x y, y ∈ S x → x ≤ B) →
      (∀ x y, y ∈ S x ↔ x ∈ S y) →
      (∀ x, ∀ t ∈ S x, 0 < t ∧ Nat.Coprime x t) →
      (∀ x, ∀ t ∈ S x, ∀ y : ℕ, 0 < y → y < t → Nat.Coprime x y → y ∈ S x) →
      (∀ t : ℕ, 0 < t → Nat.Coprime u t → (t ∈ S u ↔ t < v)) →
      ((Ico v (d*v)).filter (Nat.Coprime (d*u))).card ≤
        2*((∑ x ∈ range (B+1), if x = 1 then 1 else (S x).card % 2) + 1) := by
  have ret := later sep greedy cp pos
  have small (i : ℕ) (hi : i < n) (he : w i = u) : w (i+1) < v := by
    by_contra! h
    rcases h.eq_or_lt with h|h
    · exact miss i hi (.inl ⟨he,h.symm⟩)
    obtain ⟨j,hj,hj'⟩ := greedy i hi v hv h (he.symm ▸ huv)
    rw [he] at hj'
    exact miss j (hj.trans hi) hj'

  have hux : u < d*u := by simpa using Nat.mul_lt_mul_of_pos_right hd hu
  have link : ∀ i < n, w (i+1) = d*u → v ≤ w i →
      ∃ j < n, w j = w i ∧ w (j+1) = u := by
    intro i hi hx high
    have co : Nat.Coprime (w i) u := (cp i hi).of_dvd_right (hx.symm ▸ dvd_mul_left u d)
    obtain ⟨j, hj, h | h⟩ := greedy i hi u hu (hx.symm ▸ hux) co
    · exact ⟨j, hj.trans hi, h⟩
    · obtain ⟨hju, hji⟩ := h
      have hvj := high.trans_eq hji.symm
      rcases hvj.eq_or_lt with h | h
      · exact (miss j (hj.trans hi) (.inl ⟨hju, h.symm⟩)).elim
      · obtain ⟨k, hk, hk'⟩ := greedy j (hj.trans hi) v hv h (hju.symm ▸ huv)
        rw [hju] at hk'
        exact (miss k (hk.trans (hj.trans hi)) hk').elim
  let A := (range n).filter fun i => w (i+1) = d*u ∧ v ≤ w i
  let D := (range n).filter fun i => w i = d*u ∧ v ≤ w (i+1)
  let S := (Ico v (d*v)).filter (Nat.Coprime (d*u))
  let B := (range n).filter fun i => w (i+1) = u ∧ v ≤ w i
  have cover : S ⊆ A.image w ∪ D.image (fun i => w (i+1)) := by
    intro t ht
    obtain ⟨ht, ct⟩ := mem_filter.mp ht
    obtain ⟨lo, up⟩ := mem_Ico.mp ht
    rw [endpt] at full
    obtain ⟨i, hi, h | h⟩ := full t (hv.trans_le lo) up ct
    · exact mem_union_right _ (mem_image.mpr ⟨i,
        mem_filter.mpr ⟨mem_range.mpr hi, h.1, h.2.symm ▸ lo⟩, h.2⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨i,
        mem_filter.mpr ⟨mem_range.mpr hi, h.2, h.1.symm ▸ lo⟩, h.1⟩)
  have hDA : D.card ≤ A.card := match_returns w n (d*u) v endpt ret
  have hAB : A.card ≤ B.card := compare_arrivals w n u v (d*u) sep link
  have hS : S.card ≤ 2 * B.card := calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_union_le _ _
    _ ≤ A.card + D.card := Nat.add_le_add card_image_le card_image_le

    _ ≤ _ := by omega
  intro K R hK bd sy rows down atU
  have high := h₁ w n sep greedy cp pos K u v R bd sy rows down atU hK
    (by omega) small
  exact hS.trans (Nat.mul_le_mul_left 2 high)

lemma earlier {a : ℕ → ℕ} {i t : ℕ}
    (pos : ∀ k, 0 < a k)
    (prim : ∀ j < i, Nat.Coprime (a j) (a (j+1)))
    (ht : 0 < t) (co : Nat.Coprime (a i) t) (used : ¬ Admissible a (i+1) t) :
    ∃ j < i, (a j = a i ∧ a (j+1) = t) ∨ (a j = t ∧ a (j+1) = a i) := by
  unfold Admissible at used
  push Not at used
  obtain ⟨k,hk,hki,eq⟩ := used
  cases k with
  | zero => omega
  | succ j =>
    have hji : j < i := by omega
    simp only [Nat.add_one_sub_one] at eq
    have e : ratio (a j) (a (j+1)) = ratio (a i) t :=
      (ratio_symm _ _).trans (eq.trans (ratio_symm _ _))
    exact ⟨j, hji, primitive_unique (pos _) (pos _) (pos _) ht (prim j hji) co e⟩

theorem main : H1 → H2 → OMA.R_oeis_a067992_R2.H2 := by
  intro h₁ h₂ a n a0 rule hp asc nd _ _ bad
  let d := Nat.gcd (a n) (a (n+1))
  let u := a n / d
  let v := a (n+1) / d
  have pos := positive (a := a) ⟨a0,rule⟩
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ (pos n)
  have hd : 1 < d := by
    change d ∈ _ at bad
    simp only [mem_insert,mem_singleton] at bad
    omega
  have eu : a n = d*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have ev : a (n+1) = d*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hu : 0 < u := Nat.pos_of_mul_pos_left (eu ▸ pos n : 0 < d*u)
  have hu' : 1 < u := by
    by_contra! h
    rw [show u = 1 by omega,mul_one] at eu
    exact nd ⟨v,by rw [eu];exact ev⟩
  have lt : u < v := Nat.lt_of_mul_lt_mul_left (a := d) (by omega)
  have co : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd dp
  have prim (i : ℕ) (hi : i < n) : Nat.Coprime (a i) (a (i+1)) :=
    (hp (i+1) (by omega) hi).symm
  have missing (i : ℕ) (hi : i < n) :
      ¬ ((a i = u ∧ a (i+1) = v) ∨ (a i = v ∧ a (i+1) = u)) := by
    intro used
    apply (rule (n+1) (by omega)).2.1 (i+1) (by omega) (by omega)
    rw [Nat.add_one_sub_one,Nat.add_one_sub_one,ev,eu,ratio_scale _ _ _ dp]
    rcases used with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂,ratio_symm]
  have sep (i j : ℕ) (ij : i < j) (_hj : j < n) :
      ¬ ((a i = a j ∧ a (i+1) = a (j+1)) ∨
         (a i = a (j+1) ∧ a (i+1) = a j)) := by
    intro eq
    apply (rule (j+1) (by omega)).2.1 (i+1) (by omega) (by omega)
    rw [Nat.add_one_sub_one,Nat.add_one_sub_one]
    rcases eq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂,ratio_symm]
  have front (i : ℕ) (hi : i < n) (t : ℕ) (ht : 0 < t)
      (lt : t < a (i+1)) (cop : Nat.Coprime (a i) t) :=
    earlier pos (fun j hj => prim j (lt_trans hj hi)) ht cop
      ((rule (i+1) (by omega)).2.2 t ht lt)
  have spent (t : ℕ) (ht : 0 < t) (lt : t < d*v) (cop : Nat.Coprime (a n) t) :=
    earlier pos prim ht cop ((rule (n+1) (by omega)).2.2 t ht (ev.symm ▸ lt))

  have obs := test_bound h₁ a n d u v sep front prim (fun i _ => pos i)
    hd hu (by omega) co eu missing spent
  obtain ⟨t,ht,ht',hc,hfresh⟩ := h₂ d u v bad hu' lt co obs a n sep front prim
    (fun i _ => pos i) a0 eu missing
  rw [eu] at spent
  obtain ⟨i,hi,h⟩ := spent t ht ht' hc
  exact hfresh i hi h

end OMA.R_oeis_a067992_R2_H2_R3
