import OMAReductions.R_oeis_a204137_R1_H3_R1

-- Reduction oeis-a204137.R1.H3.R1.H2.R1 of step oeis-a204137.R1.H3.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a204137_R1_H3_R1_H2_R1

open OMA.S_oeis_a204137
open OMA.R_oeis_a204137_R1 (rowList_length rowList_getD)
open OMA.R_oeis_a204137_R1_H3_R1 (fold_step)
open Finset
open scoped Classical

/-!
At each admissible rank, separate the lengths contributing a label 2k into
three classes. Distinctness bounds lengths on which the actual diagonal
meets a fixed band about 2k. The number of slots on a single diagonal
controls the part with i³ < k. For the rest, truncate both the length
and the multiplicity at doubling scales. This leaves two counting
estimates for each nonzero rank.
-/

/-- Appending a candidate preserves all earlier antidiagonals. -/
lemma old_entry (i p r c : ℕ) (h : r + c < i) :
    tab (fun a => (rowList i ++ [p]).getD a 0) r c = T r c := by
  unfold T
  induction r generalizing c with
  | zero =>
    have hc : c < i := by omega
    rw [tab, tab, List.getD_append _ _ _ _ (by rw [rowList_length]; exact hc)]
    exact rowList_getD hc
  | succ r ih =>
    rw [tab, tab, ih c (by omega), ih (c+1) (by omega)]

lemma excludes (i p r c a b : ℕ) (hv : Valid (rowList i ++ [p]))
    (hold : r+c < i) (hnew : a+b = i) :
    tab (fun z => (rowList i ++ [p]).getD z 0) a b ≠ T r c := by
  rw [← old_entry i p r c hold]
  intro e
  obtain ⟨e₁,e₂⟩ := hv.2 a b r c (by simp [hnew,rowList_length])
    (by simp [rowList_length]; omega) e
  omega

/-- A witness at this length suffices for the greedy choice to be valid. -/
lemma chosen (i p : ℕ) (hp : p.Prime) (hv : Valid (rowList i ++ [p])) :
    Valid (rowList i ++ [row i]) ∧ row i ≤ p := by
  let A := {q : ℕ | q.Prime ∧ Valid (rowList i ++ [q])}
  have mem : p ∈ A := ⟨hp,hv⟩
  have hs : row i = sInf A := by rw [row,rowList,List.getLastD_concat]
  rw [hs]
  exact ⟨(Nat.sInf_mem (show A.Nonempty from ⟨p,mem⟩)).2,Nat.sInf_le mem⟩

lemma greedy_entry (i r c : ℕ) (h : r + c = i) :
    tab (fun a => (rowList i ++ [row i]).getD a 0) r c = T r c := by
  have app : rowList i ++ [row i] = rowList (i+1) := by
    rw [row, rowList, List.getLastD_concat]
  rw [app]
  unfold T
  have aux (x y : ℕ) (hy : x+y < i+1) :
      tab (fun a => (rowList (i+1)).getD a 0) x y = tab row x y := by
    induction x generalizing y with
    | zero => exact rowList_getD (by omega)
    | succ x ih => rw [tab, tab, ih y (by omega), ih (y+1) (by omega)]
  exact aux r c (by omega)

/-- Compare the two folds at a single cell. The absolute difference operation
cannot increase the separation between their values. This uses the fold
recurrence and nonexpansion argument of @Falcury in the parent reduction. -/
lemma close_entry (i p r c : ℕ) (h : r+c=i) (hp : row i ≤ p) :
    let x := tab (fun a => (rowList i ++ [p]).getD a 0) r c
    T r c ≤ x + (p - row i) ∧ x ≤ T r c + (p - row i) := by
  let L := rowList i
  let f (u j : ℕ) := Nat.rec (motive := fun _ => ℕ) u
    (fun a x => Int.natAbs ((tab (fun b => L.getD b 0) a (L.length-1-a) : ℤ) - x)) j
  have short (j : ℕ) :
      f (row i) j ≤ f p j + (p - row i) ∧ f p j ≤ f (row i) j + (p - row i) := by
    induction j with
    | zero =>
      change row i ≤ p + (p - row i) ∧ p ≤ row i + (p - row i)
      omega
    | succ j ih =>
      let y : ℤ := tab (fun a => L.getD a 0) j (L.length-1-j)
      change (y - (f (row i) j : ℤ)).natAbs ≤ (y - (f p j : ℤ)).natAbs + (p - row i) ∧
        (y - (f p j : ℤ)).natAbs ≤ (y - (f (row i) j : ℤ)).natAbs + (p - row i)
      omega
  have len : r+c=L.length := h.trans (rowList_length i).symm
  dsimp only
  rw [← greedy_entry i r c h, fold_step L p _ _ len, fold_step L (row i) _ _ len]
  exact short r

lemma distinct_entries (i j p r c a b : ℕ) (hi : r+c=i) (hj : a+b=j)
    (lt : i<j) (hp : p.Prime) (hv : Valid (rowList j ++ [p])) :
    T a b ≠ T r c := by
  rw [← greedy_entry j a b hj]
  exact excludes j (row j) r c a b (chosen j p hp hv).1 (by omega) hj

lemma rank_unique (i p q : ℕ)
    (hp : p.Prime) (hv : Valid (rowList i ++ [p]))
    (hq : q.Prime) (hw : Valid (rowList i ++ [q]))
    (h : ((range p).filter fun z => z.Prime ∧ Valid (rowList i ++ [z])).card =
      ((range q).filter fun z => z.Prime ∧ Valid (rowList i ++ [z])).card) :
    p = q := by
  let V := fun z : ℕ => z.Prime ∧ Valid (rowList i ++ [z])
  have lt (x y : ℕ) (hx : V x) (l : x < y) :
      ((range x).filter V).card < ((range y).filter V).card := by
    apply card_lt_card
    refine ⟨filter_subset_filter _ (range_mono l.le), ?_⟩
    intro hsub
    have := hsub (mem_filter.mpr ⟨mem_range.mpr l,hx⟩)
    exact (lt_irrefl x) (mem_range.mp (mem_filter.mp this).1)
  rcases lt_trichotomy p q with l | l | l
  · exact False.elim ((lt p q ⟨hp,hv⟩ l).ne h)
  · exact l
  · exact False.elim ((lt q p ⟨hq,hw⟩ l).ne h.symm)

/-- A fixed rank gives at most one candidate, hence at most i interior labels. -/
lemma rank_volume (i t : ℕ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, ∃ p : ℕ, p.Prime ∧ Valid (rowList i ++ [p]) ∧
      ((range p).filter fun z => z.Prime ∧ Valid (rowList i ++ [z])).card = t ∧
      ∃ r ∈ Ico 1 i, tab (fun a => (rowList i ++ [p]).getD a 0) r (i-r) = 2*k) :
    s.card ≤ i := by
  choose! p hp hv hr r hmem he using hs
  rw [← card_range i]
  apply card_le_card_of_injOn r
  · intro k hk
    exact mem_range.mpr (mem_Ico.mp (hmem k hk)).2
  · intro k hk l hl e
    have eq := rank_unique i _ _ (hp k hk) (hv k hk) (hp l hl) (hv l hl)
      ((hr k hk).trans (hr l hl).symm)
    have h := he k hk
    rw [eq,e,he l hl] at h
    omega

/-- Charge each length to an actual entry in the band. The later witness
guarantees distinctness even without assuming global extendibility. -/
lemma near_count (s : Finset ℕ) (k d : ℕ)
    (hs : ∀ i ∈ s, (∃ p : ℕ, p.Prime ∧ Valid (rowList i ++ [p])) ∧
      ∃ r ∈ Ico 1 i, T r (i-r) ≤ 2*k + d ∧ 2*k ≤ T r (i-r) + d) :
    s.card ≤ 2*d+1 := by
  choose! ok r hr h₁ h₂ using hs
  apply le_trans (b := (Icc (2*k-d) (2*k+d)).card)
  · apply card_le_card_of_injOn (fun i => T (r i) (i-r i))
    · intro i hi
      exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr (h₂ i hi),h₁ i hi⟩
    · intro i hi j hj e
      obtain ⟨p,hp,hv⟩ := ok i hi
      obtain ⟨q,hq,hw⟩ := ok j hj
      have ir := Nat.add_sub_of_le (mem_Ico.mp (hr i hi)).2.le
      have jr := Nat.add_sub_of_le (mem_Ico.mp (hr j hj)).2.le
      rcases lt_trichotomy i j with l | l | l
      · exact False.elim (distinct_entries i j _ _ _ _ _ ir jr l hq hw e.symm)
      · exact l
      · exact False.elim (distinct_entries j i _ _ _ _ _ jr ir l hp hv e)
  · rw [Nat.card_Icc]
    omega

/-- If i³ < k ≤ B, the largest relevant index u has u³ ≤ B. The
total incidence count is at most u² and each multiplicity is at most u. -/
lemma cubic_part (B N : ℕ) (G : ℕ → ℕ → Prop)
    (volume : ∀ i, ((Icc 3 B).filter (fun k => G k i)).card ≤ i)
    (early : ∀ k i, G k i → i^3 < k) :
    ∑ k ∈ Icc 3 B, ((range N).filter (G k)).card ^ 2 ≤ B := by
  let L := (range N).filter fun i => i^3 ≤ B
  let u := L.sup id
  have hu : u^3 ≤ B := by
    by_cases he : L.Nonempty
    · obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup L he id
      unfold u
      rw [eq]
      exact (mem_filter.mp hi).2
    · rw [show u = 0 by simp [u,not_nonempty_iff_eq_empty.mp he]]
      simp
  have bound (k : ℕ) (hk : k ∈ Icc 3 B) :
      (range N).filter (G k) ⊆ Icc 1 u ∪ {0} := by
    intro i hi
    obtain ⟨hi,g⟩ := mem_filter.mp hi
    have im : i ∈ L := mem_filter.mpr ⟨hi,(early k i g).le.trans (mem_Icc.mp hk).2⟩
    have iu : i ≤ u := le_sup (f:=id) im
    simp
    omega
  have zero (k : ℕ) (hk : k ∈ Icc 3 B) : ¬ G k 0 := by
    intro g
    have := card_pos.mpr (show ((Icc 3 B).filter fun z => G z 0).Nonempty from
      ⟨k,mem_filter.mpr ⟨hk,g⟩⟩)
    exact (not_lt_of_ge (volume 0)) this
  have sub (k : ℕ) (hk : k ∈ Icc 3 B) :
      (range N).filter (G k) ⊆ (Icc 1 u).filter (G k) := by
    intro i hi
    have g := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨?_,g⟩
    rcases mem_union.mp (bound k hk hi) with h | h
    · exact h
    · rw [mem_singleton.mp h] at g
      exact (zero k hk g).elim
  calc
    _ ≤ ∑ k ∈ Icc 3 B, u * ((Icc 1 u).filter (G k)).card := by
      refine sum_le_sum fun k hk => ?_
      have l := card_le_card (sub k hk)
      rw [sq]
      exact Nat.mul_le_mul (l.trans ((card_filter_le _ _).trans (by rw [Nat.card_Icc];omega))) l
    _ = u * ∑ i ∈ Icc 1 u, ((Icc 3 B).filter fun k => G k i).card := by
      rw [← mul_sum]
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ u * ∑ _i ∈ Icc 1 u, u := Nat.mul_le_mul_left _ (sum_le_sum
      fun i hi => (volume i).trans (mem_Icc.mp hi).2)
    _ = u^3 := by rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; ring
    _ ≤ B := hu

/-- A union bound followed by Cauchy-Schwarz absorbs all interactions between ranks. -/
lemma rank_join (B N K : ℕ) (s : Finset ℕ) (G : ℕ → ℕ → ℕ → Prop) (E : ℕ → ℕ → Prop)
    (covers : ∀ k i, E k i → ∃ t ∈ s, G t k i)
    (est : ∀ t ∈ s, ∑ k ∈ Icc 3 B, ((range N).filter (G t k)).card ^ 2 ≤ K*B) :
    ∑ k ∈ Icc 3 B, ((range N).filter (E k)).card ^ 2 ≤ s.card^2 * K * B := by
  let f (k t : ℕ) := ((range N).filter (G t k)).card
  have point (k : ℕ) :
      ((range N).filter (E k)).card ^ 2 ≤ s.card * ∑ t ∈ s, f k t ^ 2 := by
    have sub : (range N).filter (E k) ⊆ s.biUnion (fun t => (range N).filter (G t k)) := by
      intro i hi
      obtain ⟨im,e⟩ := mem_filter.mp hi
      obtain ⟨t,tm,g⟩ := covers k i e
      exact mem_biUnion.mpr ⟨t,tm,mem_filter.mpr ⟨im,g⟩⟩
    apply le_trans (Nat.pow_le_pow_left ((card_le_card sub).trans card_biUnion_le) 2)
    simpa [f] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℕ)) (f k)
  calc
    _ ≤ ∑ k ∈ Icc 3 B, s.card * ∑ t ∈ s, f k t ^ 2 := sum_le_sum fun k _ => point k
    _ = s.card * ∑ t ∈ s, ∑ k ∈ Icc 3 B, f k t ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ s.card * ∑ _t ∈ s, K * B := Nat.mul_le_mul_left _ (sum_le_sum est)
    _ = _ := by rw [sum_const, smul_eq_mul]; ring

/-- On raising the cap from h to 2h, each additional occurrence costs
at most 4h in the square. A label previously over the cap costs at most 4h². -/
lemma cap_change (m b y h : ℕ) (le : y ≤ m+b) :
    min (2*h) y ^ 2 ≤ min h m ^ 2 + 4*h*b + (if h < m then 4*h^2 else 0) := by
  split
  · have u := Nat.pow_le_pow_left (min_le_left (2*h) y) 2
    nlinarith
  · rename_i small
    rw [min_eq_right (by omega : m ≤ h)]
    have u : min (2*h) y ≤ m+b := (min_le_right _ _).trans le
    have v := min_le_left (2*h) y
    nlinarith [Nat.mul_le_mul_right (min (2*h) y + m) u,
      Nat.mul_le_mul_left b (show min (2*h) y + m ≤ 4*h by omega)]

/-- Use at most the total number of hits less R, with natural subtraction.
The increase in this truncated count is bounded by the excess in the tail
starting at n*h. This also works if the cut is past the given horizon. -/
lemma cap_step (s : Finset ℕ) (F : ℕ → ℕ → Prop) (n h A D N R : ℕ)
    (dense : h^3 * (s.filter fun k => h < ((range (n*h)).filter (F k)).card).card ≤ A*n^2)
    (late : h^2 * (∑ k ∈ s, (((Ico (n*h) N).filter (F k)).card - R)) ≤ D*n^2) :
    let x := fun (l k : ℕ) =>
      min (((range N).filter (F k)).card - R) ((range (n*l)).filter (F k)).card
    h * (∑ k ∈ s, min (2*h) (x (2*h) k) ^ 2) ≤
    h * (∑ k ∈ s, min h (x h k) ^ 2) + 4*(A+D)*n^2 := by
  intro x
  let b (k : ℕ) := ((Ico (n*h) N).filter (F k)).card - R
  have le (k : ℕ) : x (2*h) k ≤ x h k + b k := by
    have sub : (range N).filter (F k) ⊆ (range (n*h)).filter (F k) ∪
        (Ico (n*h) N).filter (F k) := by
      intro i hi
      obtain ⟨hi,fi⟩ := mem_filter.mp hi
      by_cases l : i < n*h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr l,fi⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr
          ⟨le_of_not_gt l,mem_range.mp hi⟩,fi⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    unfold x b
    omega
  have smaller : (s.filter fun k => h < x h k) ⊆
      s.filter fun k => h < ((range (n*h)).filter (F k)).card := by
    intro k hk
    obtain ⟨ks,lt⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨ks,lt_of_lt_of_le lt (min_le_right _ _)⟩
  have d := (Nat.mul_le_mul_left (h^3) (card_le_card smaller)).trans dense
  have step := sum_le_sum (s := s) (fun k _ => cap_change (x h k) (b k) (x (2*h) k) h (le k))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul] at step
  apply (Nat.mul_le_mul_left h step).trans
  change h^2 * (∑ k ∈ s, b k) ≤ D*n^2 at late
  linarith only [d,late]

/-- Sum the doubling costs. At scale h the remaining allowance is
8*(A+D)*n²/h. Multiplication by h keeps the induction in the naturals. -/
lemma cap_total (s : Finset ℕ) (F : ℕ → ℕ → Prop) (n A D N R : ℕ)
    (pos : 0 < n) (size : s.card ≤ n^2)
    (dense : ∀ h : ℕ, 0 < h →
      h^3 * (s.filter fun k => h < ((range (n*h)).filter (F k)).card).card ≤ A*n^2)
    (late : ∀ h : ℕ, 0 < h →
      h^2 * (∑ k ∈ s, (((Ico (n*h) N).filter (F k)).card - R)) ≤ D*n^2) :
    ∑ k ∈ s, (((range N).filter (F k)).card - R) ^ 2 ≤ (1+8*(A+D))*n^2 := by
  let x := fun (l k : ℕ) =>
    min (((range N).filter (F k)).card - R) ((range (n*l)).filter (F k)).card
  let E (h : ℕ) := ∑ k ∈ s, min h (x h k) ^ 2
  let M := (1+8*(A+D))*n^2
  have bound (j : ℕ) : 2^j * E (2^j) + 8*(A+D)*n^2 ≤ 2^j * M := by
    induction j with
    | zero =>
      have e : E 1 ≤ s.card := by
        calc
          _ ≤ ∑ _k ∈ s, (1:ℕ)^2 := sum_le_sum fun _ _ =>
            Nat.pow_le_pow_left (min_le_left _ _) 2
          _ = _ := by simp
      rw [pow_zero]
      unfold M
      linarith
    | succ j ih =>
      have step : 2^j * E (2*2^j) ≤ 2^j * E (2^j) + 4*(A+D)*n^2 :=
        cap_step s F n _ A D N R (dense _ (by positivity)) (late _ (by positivity))
      rw [pow_succ']
      linarith
  have hN : N ≤ 2^N := (Nat.lt_two_pow_self (n := N)).le
  have lt : N ≤ n*2^N := hN.trans (Nat.le_mul_of_pos_left _ pos)
  calc
    _ ≤ E (2^N) := by
      refine sum_le_sum (fun k _ => Nat.pow_le_pow_left ?_ 2)
      have l := Nat.sub_le ((range N).filter (F k)).card R
      exact le_min (l.trans ((card_filter_le _ _).trans (by simpa using hN)))
        (le_min le_rfl (l.trans (card_le_card (filter_subset_filter _ (range_mono lt)))))
    _ ≤ M := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^N by positivity)
      exact (Nat.le_add_right _ _).trans (bound N)

lemma aggregate (s : Finset ℕ) (x y z : ℕ → ℕ) (d R : ℕ)
    (point : ∀ k ∈ s, x k ≤ d + y k + z k) :
    ∑ k ∈ s, x k ^ 2 ≤ 3 * (s.card * (d+R)^2 +
      (∑ k ∈ s, y k ^ 2) + ∑ k ∈ s, (z k - R)^2) := by
  have le (k : ℕ) (hk : k ∈ s) :
      x k ^ 2 ≤ 3 * ((d+R)^2 + y k^2 + (z k - R)^2) := by
    have b : x k ≤ (d+R) + y k + (z k - R) := by have := point k hk; omega
    apply (Nat.pow_le_pow_left b 2).trans
    nlinarith [sq_nonneg ((d:ℤ)+R-y k), sq_nonneg ((d:ℤ)+R-(↑(z k - R) : ℤ)),
      sq_nonneg ((y k:ℤ)-(↑(z k - R) : ℤ))]
  have h := sum_le_sum le
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at h
  exact h

/-- For a fixed nonzero rank, count only labels with more than h occurrences
before length n*h. Any fixed band around the greedy diagonal may be discarded. -/
def H1 : Prop :=
  let F := fun d t k i : ℕ => ∃ p : ℕ, k ≤ i^3 ∧
      (∀ a ∈ Ico 1 i, T a (i-a) + d < 2*k ∨ 2*k + d < T a (i-a)) ∧
      p.Prime ∧ Valid (rowList i ++ [p]) ∧ row i + d < p ∧
      ((range p).filter fun z => z.Prime ∧ Valid (rowList i ++ [z])).card = t ∧
      ∃ r ∈ Ico 1 i, tab (fun a => (rowList i ++ [p]).getD a 0) r (i-r) = 2*k
  ∃ A d : ℕ, ∀ t ∈ Ico 1 12, ∀ n h : ℕ, 0 < n → 0 < h →
    h^3 * ((Icc 3 (n^2)).filter fun k =>
      h < ((range (n*h)).filter (F d t k)).card).card ≤ A*n^2

/-- Bound the total number of occurrences from n*h onwards at a single rank,
allowing R exceptions for each label. No multiplicities are squared. -/
def H2 : Prop :=
  let F := fun d t k i : ℕ => ∃ p : ℕ, k ≤ i^3 ∧
      (∀ a ∈ Ico 1 i, T a (i-a) + d < 2*k ∨ 2*k + d < T a (i-a)) ∧
      p.Prime ∧ Valid (rowList i ++ [p]) ∧ row i + d < p ∧
      ((range p).filter fun z => z.Prime ∧ Valid (rowList i ++ [z])).card = t ∧
      ∃ r ∈ Ico 1 i, tab (fun a => (rowList i ++ [p]).getD a 0) r (i-r) = 2*k
  ∃ D d R : ℕ, ∀ t ∈ Ico 1 12, ∀ n h N : ℕ, 0 < n → 0 < h →
    h^2 * (∑ k ∈ Icc 3 (n^2), (((Ico (n*h) N).filter (F d t k)).card - R)) ≤ D*n^2

/-- Round the label cutoff up to a square and use the larger of the two bands. -/
lemma transfer (F : ℕ → ℕ → ℕ → Prop) (A D a b R B N : ℕ)
    (pos : 0 < B)
    (monoF : ∀ d e k i, d ≤ e → F e k i → F d k i)
    (dense : ∀ n h : ℕ, 0 < n → 0 < h →
      h^3 * ((Icc 3 (n^2)).filter fun k =>
        h < ((range (n*h)).filter (F a k)).card).card ≤ A*n^2)
    (late : ∀ n h N : ℕ, 0 < n → 0 < h →
      h^2 * (∑ k ∈ Icc 3 (n^2), (((Ico (n*h) N).filter (F b k)).card - R)) ≤ D*n^2) :
    ∑ k ∈ Icc 3 B, (((range N).filter (F (max a b) k)).card - R)^2 ≤
      4 * (1+8*(A+D))*B := by
  let n := B.sqrt+1
  have pn : 0 < n := by unfold n; omega
  have b1 : B ≤ n^2 := by rw [sq]; exact (Nat.lt_succ_sqrt B).le
  have b2 : n^2 ≤ 4*B := by
    have hp : 0 < B.sqrt := by
      by_contra! h
      have z := Nat.lt_succ_sqrt B
      rw [show B.sqrt = 0 by omega] at z
      omega
    have := Nat.pow_le_pow_left (show n ≤ 2*B.sqrt by unfold n;omega) 2
    nlinarith [Nat.sqrt_le B]
  let s := Icc 3 (n^2)
  have ss : Icc 3 B ⊆ s := Icc_subset_Icc le_rfl b1
  apply (sum_le_sum_of_subset ss).trans
  refine le_trans (cap_total s (F (max a b)) n A D N R pn
    (by unfold s; rw [Nat.card_Icc]; omega) ?_ ?_) ?_
  · intro h ph
    apply le_trans _ (dense n h pn ph)
    refine Nat.mul_le_mul_left _ (card_le_card ?_)
    intro k hk
    obtain ⟨ks,lt⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨ks,lt_of_lt_of_le lt (card_le_card ?_)⟩
    intro i hi
    obtain ⟨im,fi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨im,monoF _ _ k i (le_max_left a b) fi⟩
  · intro h ph
    apply le_trans _ (late n h N pn ph)
    refine Nat.mul_le_mul_left _ (sum_le_sum fun k _ => Nat.sub_le_sub_right (card_le_card ?_) _)
    intro i hi
    obtain ⟨im,fi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨im,monoF _ _ k i (le_max_right a b) fi⟩
  · calc
      _ ≤ (1+8*(A+D))*(4*B) := Nat.mul_le_mul_left _ b2
      _ = _ := by ring

lemma first_rank (i p : ℕ) (hp : p.Prime) (hv : Valid (rowList i ++ [p]))
    (lt : row i < p) :
    0 < ((range p).filter fun z => z.Prime ∧ Valid (rowList i ++ [z])).card := by
  let A := {q : ℕ | q.Prime ∧ Valid (rowList i ++ [q])}
  have hs : row i = sInf A := by rw [row, rowList, List.getLastD_concat]
  apply card_pos.mpr
  refine ⟨row i,mem_filter.mpr ⟨mem_range.mpr lt,?_⟩⟩
  rw [hs]
  exact Nat.sInf_mem (show A.Nonempty from ⟨p,hp,hv⟩)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a204137_R1_H3_R1.H2 := by
  intro hd hl
  let G := fun t k i : ℕ => ∃ p : ℕ, p.Prime ∧ Valid (rowList i ++ [p]) ∧
      ((range p).filter fun z => z.Prime ∧ Valid (rowList i ++ [z])).card = t ∧
      ∃ r ∈ Ico 1 i, tab (fun a => (rowList i ++ [p]).getD a 0) r (i-r) = 2*k
  let F := fun d t k i : ℕ => ∃ p : ℕ, k ≤ i^3 ∧
      (∀ a ∈ Ico 1 i, T a (i-a) + d < 2*k ∨ 2*k + d < T a (i-a)) ∧
      p.Prime ∧ Valid (rowList i ++ [p]) ∧ row i + d < p ∧
      ((range p).filter fun z => z.Prime ∧ Valid (rowList i ++ [z])).card = t ∧
      ∃ r ∈ Ico 1 i, tab (fun a => (rowList i ++ [p]).getD a 0) r (i-r) = 2*k
  obtain ⟨A,a,dense⟩ := hd
  obtain ⟨D,b,R,late⟩ := hl
  let d := max a b
  let K := 3*((2*d+1+R)^2 + 1 + 4*(1+8*(A+D)))
  refine ⟨(range 12).card^2*K, ?_⟩
  intro B N
  by_cases pos : 0 < B
  · refine rank_join B N K (range 12) G _ ?_ ?_
    · intro k i he
      obtain ⟨p,hp,hv,rank,w⟩ := he
      exact ⟨_,mem_range.mpr rank,p,hp,hv,rfl,w⟩
    intro t ht
    let Y := fun k i : ℕ => ∃ p : ℕ, i^3 < k ∧ p.Prime ∧ Valid (rowList i ++ [p]) ∧
      ((range p).filter fun z => z.Prime ∧ Valid (rowList i ++ [z])).card = t ∧
      ∃ r ∈ Ico 1 i, tab (fun a => (rowList i ++ [p]).getD a 0) r (i-r) = 2*k
    have light : ∑ k ∈ Icc 3 B, ((range N).filter (Y k)).card^2 ≤ B := by
      apply cubic_part B N Y
      · intro i
        apply rank_volume i t
        intro k hk
        obtain ⟨_,p,_,w⟩ := mem_filter.mp hk
        exact ⟨p,w⟩
      · rintro k i ⟨_,l,_⟩
        exact l
    have heavy : ∑ k ∈ Icc 3 B, (((range N).filter (F d t k)).card - R)^2 ≤
        4*(1+8*(A+D))*B := by
      by_cases nz : t = 0
      · have e (k : ℕ) : (range N).filter (F d t k) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨_,p,_,_,hp,hv,hg,rk,_⟩ := mem_filter.mp hi
          have := first_rank i p hp hv (by omega)
          omega
        simp [e]
      have tm : t ∈ Ico 1 12 := mem_Ico.mpr ⟨by omega,mem_range.mp ht⟩
      refine transfer (fun u => F u t) A D a b R B N pos ?_ (dense t tm) (late t tm)
      intro u v k i le h
      obtain ⟨p,l,hfar,hp,hv,gap,rest⟩ := h
      refine ⟨p,l,?_,hp,hv,by omega,rest⟩
      intro j hj
      have := hfar j hj
      omega
    have sp (k : ℕ) : ((range N).filter (G t k)).card ≤ 2*d+1 +
        ((range N).filter (Y k)).card + ((range N).filter (F d t k)).card := by
      let near := fun i => ∃ a ∈ Ico 1 i, T a (i-a) ≤ 2*k+d ∧ 2*k ≤ T a (i-a)+d
      let s := (range N).filter (fun i => G t k i ∧ near i)
      let u := (range N).filter (Y k)
      let v := (range N).filter (F d t k)
      have small : s.card ≤ 2*d+1 := by
        apply near_count s k d
        intro i hi
        obtain ⟨_,⟨p,hp,hv,_⟩,h⟩ := mem_filter.mp hi
        exact ⟨⟨p,hp,hv⟩,h⟩
      have sub : (range N).filter (G t k) ⊆ (s ∪ u) ∪ v := by
        intro i hi
        obtain ⟨im,gi⟩ := mem_filter.mp hi
        by_cases hn : near i
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨im,gi,hn⟩))
        by_cases early : i^3 < k
        · obtain ⟨p,w⟩ := gi
          exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨im,p,early,w⟩))
        apply mem_union_right
        obtain ⟨p,hp,hv,ht,r,rm,e⟩ := gi
        have far (a : ℕ) (ma : a ∈ Ico 1 i) :
            T a (i-a)+d < 2*k ∨ 2*k+d < T a (i-a) := by
          by_contra! h
          exact hn ⟨a,ma,h.2,h.1⟩
        have gap : row i + d < p := by
          have c := close_entry i p r (i-r) (Nat.add_sub_of_le (mem_Ico.mp rm).2.le)
            (chosen i p hp hv).2
          dsimp only at c
          rw [e] at c
          have := far r rm
          omega
        exact mem_filter.mpr ⟨im,p,le_of_not_gt early,far,hp,hv,gap,ht,r,rm,e⟩
      apply (card_le_card sub).trans
      apply (card_union_le _ _).trans
      exact Nat.add_le_add ((card_union_le s u).trans (Nat.add_le_add small le_rfl)) le_rfl
    apply (aggregate (Icc 3 B) (fun k => ((range N).filter (G t k)).card)
      (fun k => ((range N).filter (Y k)).card)
      (fun k => ((range N).filter (F d t k)).card)
      (2*d+1) R (fun k _ => sp k)).trans
    have hsize : (Icc 3 B).card ≤ B := by rw [Nat.card_Icc]; omega
    unfold K
    linarith only [Nat.mul_le_mul_right ((2*d+1+R)^2) hsize,light,heavy]
  · rw [show B=0 by omega]
    simp

end OMA.R_oeis_a204137_R1_H3_R1_H2_R1
