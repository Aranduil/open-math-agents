import OMAReductions.R_recaman_witness_descent_R3

-- Credit: @Qwert-ly
-- Uses: @PythonProgrammer77 for the parent reduction and its count lemmas.
-- Thanks to @Hiphex for the dip keys and to @mattdax and @TheWaler for the
-- signed labels in the search notes, including #3323252.

namespace OMA.R_recaman_witness_descent_R3_H3_R1

open OMA.S_recaman_witness_descent Finset
open OMA.R_recaman_witness_descent_R3 (counts score free_gain)

variable {u : ℕ → ℤ} {L : ℕ → ℤ → ℤ → Prop}
variable {r s t i j k n : ℕ} {q v : ℤ}

/- For a suffix beginning at height q, write d for the current height minus q.
Its label is minus its area minus d(d+1)/2. A fall preserves the label.
A rise from x subtracts 2(x-q)+1. At a witnessed departure from x the
label at q = x-1 is zero. We use L as a parameter with this specification
so the tests and the proof only need the original sums and counts. -/

lemma first_ascent (hu : IsWalk u) (rt : r ≤ t) (up : u (t+1) = u t + 1) :
    ∃ i, r ≤ i ∧ i ≤ t ∧ u (i+1) = u i + 1 ∧
      ∀ k, r ≤ k → k < i → u (k+1) = u k - 1 := by
  let S := (Icc r t).filter fun i => u (i+1) = u i + 1
  have ne : S.Nonempty := ⟨t, mem_filter.mpr ⟨mem_Icc.mpr ⟨rt,le_rfl⟩,up⟩⟩
  let i := S.min' ne
  have hi : i ∈ S := min'_mem _ _
  obtain ⟨ii,a⟩ := mem_filter.mp hi
  rw [mem_Icc] at ii
  refine ⟨i,ii.1,ii.2,a,?_⟩
  intro k rk ki
  rcases hu k with b|b
  · have h : k ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨rk,by omega⟩,b⟩
    exact False.elim (ki.not_ge (min'_le _ _ h))
  · exact b

lemma fall_height (ri : r ≤ i) (f : ∀ k, r ≤ k → k < i → u (k+1) = u k - 1) :
    u i + (i : ℤ) = u r + r := by
  induction i, ri using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have := ih (fun j rj ji => f j rj (by omega))
    have := f i hi (by omega)
    omega

lemma flat_mark (hu : IsWalk u) (ri : r ≤ i) (it : i < t)
    (eq : u r + D u r - W u r = u t + D u t - W u t)
    (a : u (i+1) = u i + 1) : HasWitness u i := by
  by_contra bad
  have := score hu ri
  have := score hu (show i+1 ≤ t from it)
  have := free_gain a bad
  omega

section

variable (spec : ∀ n q v, L n q v ↔ ∃ j < n, u j = q ∧
  2 * (∑ k ∈ Ico j n, (u k - q)) + (u n - q) * (u n - q + 1) = -2 * v)
include spec

lemma label_mark (h : HasWitness u i) : L i (u i - 1) 0 := by
  obtain ⟨s,lt,e,y⟩ := h
  rw [show u i - 1 = u s by omega]
  apply (spec _ _ _).mpr
  exact ⟨s,lt,rfl,by rw [show u i - u s = 1 by omega]; omega⟩

lemma pull_rise (a : u (i+1) = u i + 1) (y : L (i+1) q v)
    (ok : u i ≠ q ∨ v + 2 * (u i - q) + 1 ≠ 0) :
    L i q (v + 2 * (u i - q) + 1) := by
  obtain ⟨j,lt,e,z⟩ := (spec _ _ _).mp y
  rw [sum_Ico_succ_top (show j ≤ i by omega),a] at z
  have g : 2 * (∑ k ∈ Ico j i, (u k - q)) + (u i - q) * (u i - q + 1)
      = -2 * (v + 2 * (u i - q) + 1) := by linear_combination z
  have ne : j ≠ i := by
    rintro rfl
    rw [Ico_self,sum_empty,e,sub_self] at g
    omega
  exact (spec _ _ _).mpr ⟨j,by omega,e,g⟩

lemma pull_falls (ri : r ≤ i) (f : ∀ k, r ≤ k → k < i → u (k+1) = u k - 1)
    (ok : q < u i ∨ v ≠ 0) (y : L i q v) : L r q v := by
  induction i, ri using Nat.le_induction with
  | base => exact y
  | succ i hi ih =>
    have d := f i hi (by omega)
    apply ih (fun j rj ji => f j rj (by omega)) (by omega)
    obtain ⟨j,lt,e,z⟩ := (spec _ _ _).mp y
    rw [sum_Ico_succ_top (show j ≤ i by omega),d] at z
    have g : 2 * (∑ k ∈ Ico j i, (u k - q)) + (u i - q) * (u i - q + 1)
        = -2 * v := by linear_combination z
    have ne : j ≠ i := by
      rintro rfl
      rw [Ico_self,sum_empty,e,sub_self] at g
      omega
    exact (spec _ _ _).mpr ⟨j,by omega,e,g⟩

lemma first_label (ri : r ≤ i) (f : ∀ k, r ≤ k → k < i → u (k+1) = u k - 1)
    (a : HasWitness u i) : L r (u i-1) 0 :=
  pull_falls spec ri f (Or.inl (by omega)) (label_mark spec a)

lemma second_label (ri : r ≤ i) (ij : i < j)
    (fi : ∀ l, r ≤ l → l < i → u (l+1) = u l - 1)
    (fj : ∀ l, i+1 ≤ l → l < j → u (l+1) = u l - 1)
    (a : u (i+1) = u i + 1) (b : HasWitness u j) :
    u j ≤ u i + 1 ∧ L r (u j - 1) (2 * (u i - u j) + 3) := by
  have := fall_height (show i+1 ≤ j from ij) fj
  have h := first_label spec (show i+1 ≤ j from ij) fj b
  have z := pull_rise spec a h (Or.inr (by omega))
  rw [show (0:ℤ) + 2 * (u i - (u j - 1)) + 1 = 2 * (u i - u j) + 3 by omega] at z
  exact ⟨by omega,pull_falls spec ri fi (Or.inr (by omega)) z⟩

lemma upper_floor (fr : ∀ i < r, u i < u r) (y : L r (u r - 1) v) : -1 ≤ v := by
  obtain ⟨s,_,_,z⟩ := (spec _ _ _).mp y
  have w : (∑ i ∈ Ico s r, (u i - (u r - 1))) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    have := fr i (mem_Ico.mp hi).2
    omega
  rw [show u r - (u r - 1) = 1 by omega] at z
  omega

lemma tie_cost (fr : ∀ i < r, u i < u r)
    (good : ∀ j < r, 0 ≤ ∑ k ∈ Ico j r, (u k - u j)) (y : L r q v) :
    v < 0 ∧ (q ≤ u r - 3 → v < -3) := by
  obtain ⟨s,l,e,z⟩ := (spec _ _ _).mp y
  have h := good s l
  rw [e] at h
  have f := fr s l
  have d : 1 ≤ u r - q := by omega
  have a := mul_le_mul_of_nonneg_left (show 2 ≤ u r-q+1 by omega) (show 0 ≤ u r-q by omega)
  refine ⟨by omega,?_⟩
  intro deep
  have := mul_le_mul_of_nonneg_left (show 4 ≤ u r-q+1 by omega) (show 0 ≤ u r-q by omega)
  omega

end

/- Each test concerns one earlier cut. The first three cuts are strict
records. The last test is at the weak record before a five-step suffix.
The two counts agree at a tie, and slack means D minus W. -/

/-- At slack one, a label that can pay for one of the first two rises
below the record is the only nonnegative pair of level and value. -/
def H1 : Prop :=
  ∀ (u : ℕ → ℤ), IsWalk u → ∀ r : ℕ,
    (∀ i ≤ r, W u i ≤ D u i) →
    (∀ i ≤ r, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j)) →
    (∀ i < r, u i < u r) → D u r = W u r + 1 →
    let Y (q v : ℤ) := ∃ j < r, u j = q ∧
      2 * (∑ k ∈ Ico j r, (u k - q)) + (u r - q) * (u r - q + 1) = -2 * v
    ∀ q ≤ u r - 2, ∀ v, (v = 0 ∨ ∃ x, q ≤ x ∧ x < u r ∧ v = 2*(x-q)+1) →
      Y q v → ∀ p w, 0 ≤ w → Y p w → p = q ∧ w = v

/-- A fourth consecutive rise would need a label of minus three.
At slack one, rule out just the two possible earlier companions. -/
def H2 : Prop :=
  ∀ (u : ℕ → ℤ), IsWalk u → ∀ r : ℕ,
    (∀ i ≤ r, W u i ≤ D u i) →
    (∀ i ≤ r, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j)) →
    (∀ i < r, u i < u r) → D u r = W u r + 1 →
    let Y (q v : ℤ) := ∃ j < r, u j = q ∧
      2 * (∑ k ∈ Ico j r, (u k - q)) + (u r - q) * (u r - q + 1) = -2 * v
    ∀ q ≤ u r - 3, Y q (-3) → ¬ (Y (q-3) 0 ∨ Y (q-2) 1)

/-- With slack two, the first two rises and the lowest two levels
of a completely witnessed return impose simultaneous constraints. -/
def H3 : Prop :=
  ∀ (u : ℕ → ℤ), IsWalk u → ∀ r : ℕ,
    (∀ i ≤ r, W u i ≤ D u i) →
    (∀ i ≤ r, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j)) →
    (∀ i < r, u i < u r) → D u r = W u r + 2 →
    let Y (q v : ℤ) := ∃ j < r, u j = q ∧
      2 * (∑ k ∈ Ico j r, (u k - q)) + (u r - q) * (u r - q + 1) = -2 * v
    ∀ x < u r, ∀ y < u r, y ≤ x+1 → Y (x-1) 0 → Y (y-1) (2*(x-y)+3) →
      ¬ ∃ m ≤ x, m ≤ y ∧
        (∃ v, 0 ≤ v ∧ (m < x → 2*(x-m)+3 ≤ v) ∧ Y (m-1) v) ∧
        (∃ w, 2*(x-m)+1 ≤ w ∧ Y m w)

open scoped Classical in
/-- At the earlier weak record, one fixed area deficit must occur.
Count exactly how many of three other specified deficits occur there. -/
def H4 : Prop :=
  ∀ (u : ℕ → ℤ), IsWalk u → ∀ r : ℕ,
    (∀ i ≤ r, W u i ≤ D u i) →
    (∀ i ≤ r, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j)) →
    (∀ i ≤ r, u i ≤ u r) → W u r < D u r →
    let Y (q v : ℤ) := ∃ j < r, u j = q ∧
      2 * (∑ k ∈ Ico j r, (u k - q)) + (u r - q) * (u r - q + 1) = -2 * v
    Y (u r-1) 5 →
      D u r ≠ W u r + (if Y (u r-2) 0 then 1 else 0) +
        (if Y (u r-2) 3 then 1 else 0) + (if Y (u r-1) 2 then 1 else 0)

lemma first_peak (u : ℕ → ℤ) (pk : ∀ i ≤ s, u i ≤ u s) :
    ∃ r ≤ s, u r = u s ∧ ∀ i < r, u i < u r := by
  let S := (range (s+1)).filter fun i => u i = u s
  have ne : S.Nonempty := ⟨s,mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩⟩
  let r := S.min' ne
  have hr : r ∈ S := min'_mem _ _
  obtain ⟨l,e⟩ := mem_filter.mp hr
  rw [mem_range] at l
  refine ⟨r,by omega,e,?_⟩
  intro i ir
  have := pk i (by omega)
  by_contra! bad
  have hi : i ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  exact ir.not_ge (min'_le _ _ hi)

/-- Peel one down-up pair from a nonpositive suffix at a strict record. -/
lemma peel_dip (hu : IsWalk u) (fr : ∀ i < t, u i < u t) (lt : s < t)
    (eq : u s = u t - 1)
    (neg : ∑ i ∈ Ico s t, (u i - (u t - 1)) < 0)
    (lo : -2 ≤ ∑ i ∈ Ico s t, (u i - (u t - 1))) :
    s+2 < t ∧ u (s+1) = u s - 1 ∧ u (s+2) = u t - 1 ∧
    ∑ i ∈ Ico (s+2) t, (u i - (u t - 1)) =
      (∑ i ∈ Ico s t, (u i - (u t - 1))) + 1 := by
  have h1 : s+1 < t := by
    by_contra! h
    rw [sum_eq_sum_Ico_succ_bot lt, show s+1=t by omega, Ico_self, sum_empty] at neg
    omega
  have a := fr (s+1) h1
  have b := hu s
  have c := hu (s+1)
  rw [show s+1+1=s+2 by rfl] at c
  have h2 : s+2 < t := by
    by_contra! h
    rw [show s+2=t by omega] at c
    omega
  have tail : ∑ i ∈ Ico (s+3) t, (u i - (u t - 1)) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    have := fr i (mem_Ico.mp hi).2
    omega
  rw [sum_eq_sum_Ico_succ_bot lt, sum_eq_sum_Ico_succ_bot h1, show s+1+1=s+2 by rfl]
  rw [sum_eq_sum_Ico_succ_bot lt, sum_eq_sum_Ico_succ_bot h1,
    sum_eq_sum_Ico_succ_bot h2, show s+2+1=s+3 by rfl] at lo
  exact ⟨h2,by omega,by omega,by omega⟩

lemma five_steps (hu : IsWalk u) (fr : ∀ i < t, u i < u t)
    (b : ∃ j < t, u j = u t-1 ∧ ∑ i ∈ Ico j t, (u i - u j) = -2) :
    ∃ s, t = s+5 ∧ u s = u t - 1 ∧ u (s+1) = u s-1 ∧ u (s+2) = u s ∧
      u (s+3) = u s-1 ∧ u (s+4) = u s := by
  obtain ⟨s,lt,eq,g⟩ := b
  rw [eq] at g
  obtain ⟨h,d,e,a⟩ := peel_dip hu fr lt eq (by omega) (by omega)
  obtain ⟨h',d',e',a'⟩ := peel_dip hu fr h e (by omega) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h' d' e' a'
  have endpt : t = s+5 := by
    by_contra! bad
    have := fr (s+5) (by omega)
    have h5 : u (s+5) = u (s+4) + 1 ∨ u (s+5) = u (s+4) - 1 := hu (s+4)
    have z : ∑ i ∈ Ico (s+4) t, (u i - (u t - 1)) = 0 := by omega
    have c : ∑ i ∈ Ico (s+6) t, (u i - (u t - 1)) ≤ 0 := by
      apply sum_nonpos
      intro i hi
      have := fr i (mem_Ico.mp hi).2
      omega
    rw [sum_eq_sum_Ico_succ_bot h',sum_eq_sum_Ico_succ_bot (show s+5 < t by omega),
      show s+5+1=s+6 by rfl] at z
    omega
  exact ⟨s,endpt,eq,d,by omega,by omega,by omega⟩

/-- A negative area cannot start within a terminal interval above its base. -/
lemma shift_area (st : s ≤ t) (h : ∀ i, s ≤ i → i < t → q ≤ u i) (nv : v < 0) :
    (∃ j < t, u j = q ∧ ∑ k ∈ Ico j t, (u k - q) = v) ↔
    (∃ j < s, u j = q ∧ ∑ k ∈ Ico j s, (u k - q) =
      v - ∑ k ∈ Ico s t, (u k - q)) := by
  constructor
  · rintro ⟨j,jt,e,z⟩
    have js : j < s := by
      by_contra! bad
      have a : 0 ≤ ∑ k ∈ Ico j t, (u k - q) := by
        apply sum_nonneg
        intro k hk
        obtain ⟨l,r⟩ := mem_Ico.mp hk
        exact sub_nonneg.mpr (h k (by omega) r)
      omega
    rw [← sum_Ico_consecutive _ js.le st] at z
    exact ⟨j,js,e,by omega⟩
  · rintro ⟨j,js,e,z⟩
    refine ⟨j,by omega,e,?_⟩
    rw [← sum_Ico_consecutive _ js.le st]
    omega

lemma shift_witness (st : s ≤ t) (e : u t = q + 1)
    (h : ∀ i, s ≤ i → i < t → q ≤ u i) :
    HasWitness u t ↔ ∃ j < s, u j = q ∧ ∑ k ∈ Ico j s, (u k - q) =
      -1 - ∑ k ∈ Ico s t, (u k - q) := by
  rw [← shift_area st h (by decide : (-1:ℤ) < 0)]
  constructor
  · rintro ⟨j,jt,f,z⟩
    have a : u j = q := by omega
    rw [a] at z
    exact ⟨j,jt,a,z⟩
  · rintro ⟨j,jt,f,z⟩
    rw [← f] at z
    exact ⟨j,jt,by omega,z⟩

lemma down_count (d : u (s+1) = u s - 1) :
    W u (s+1) = W u s ∧ D u (s+1) = D u s + 1 := by
  have ⟨a,b⟩ := counts (u := u) s
  rw [if_pos d] at b
  rw [if_neg (fun h => (show u (s+1) ≠ u s+1 by omega) h.1)] at a
  exact ⟨a,b⟩

lemma up_count (a : u (s+1) = u s + 1) :
    W u (s+1) = W u s + (if HasWitness u s then 1 else 0) ∧ D u (s+1) = D u s := by
  have ⟨b,c⟩ := counts (u := u) s
  rw [if_neg (by omega)] at c
  simp only [and_iff_right a] at b
  exact ⟨b,c⟩

lemma five_balance (d : u (s+1) = u s-1) (a : u (s+2) = u s)
    (f : u (s+3) = u s-1) (b : u (s+4) = u s) (c : u (s+5) = u s+1)
    (two : D u (s+5) = W u (s+5) + 2) :
    D u s = W u s + (if HasWitness u (s+1) then 1 else 0) +
      (if HasWitness u (s+3) then 1 else 0) +
      (if HasWitness u (s+4) then 1 else 0) := by
  have h0 := down_count d
  have h1 := up_count (s := s+1) (u := u) (by change u (s+2) = _; omega)
  have h2 := down_count (s := s+2) (u := u) (by change u (s+3) = _; omega)
  have h3 := up_count (s := s+3) (u := u) (by change u (s+4) = _; omega)
  have h4 := up_count (s := s+4) (u := u) (by change u (s+5) = _; omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4
  omega

lemma label_area {a : ℤ} (e : 2*a + (u s - q) * (u s - q + 1) = -2*v) :
    (∃ j < s, u j = q ∧ 2 * (∑ k ∈ Ico j s, (u k - q)) +
       (u s - q) * (u s - q + 1) = -2 * v) ↔
    (∃ j < s, u j = q ∧ (∑ k ∈ Ico j s, (u k - q)) = a) := by
  constructor <;> rintro ⟨j,l,h,z⟩ <;> exact ⟨j,l,h,by omega⟩

/-- The two dips followed by a rise determine all three possible marks
by areas ending at s. The other required label pulls back to value five. -/
lemma fresh_case (h4 : H4) (hu : IsWalk u)
    (safe : ∀ i ≤ t, W u i ≤ D u i)
    (good : ∀ i ≤ t, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j))
    (fr : ∀ i < t, u i < u t) (two : D u t = W u t + 2)
    (a : ∃ j < t, u j = u t-2 ∧ ∑ i ∈ Ico j t, (u i - u j) = -3)
    (b : ∃ j < t, u j = u t-1 ∧ ∑ i ∈ Ico j t, (u i - u j) = -2) : False := by
  classical
  obtain ⟨s,rfl,h,d,e,f,g⟩ := five_steps hu fr b
  have pk : ∀ i ≤ s, u i ≤ u s := fun i l => by have := fr i (by omega); omega
  have lo : ∀ i, s ≤ i → i < s+5 → u s-1 ≤ u i := by
    intro i l r
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le l
    have : x < 5 := by omega
    interval_cases x
    · change u s-1 ≤ u s
      omega
    all_goals omega
  have h5 : ∃ j < s, u j = u s-1 ∧ ∑ k ∈ Ico j s, (u k - (u s-1)) = -6 := by
    have y := shift_area (show s ≤ s+5 by omega) lo (by decide : (-3:ℤ) < 0)
    obtain ⟨j,l,p,z⟩ := a
    have q : u j = u s-1 := by omega
    rw [q] at z
    obtain ⟨i,ii,k,r⟩ := y.mp ⟨j,l,q,z⟩
    simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_range_succ, range_zero,
      sum_empty, Nat.add_zero, d, e, f, g] at r
    simp only [sum_Ico_eq_sum_range]
    exact ⟨i,ii,k,by omega⟩
  have pos : W u s < D u s := by
    have := safe s (by omega)
    by_contra! bad
    obtain ⟨j,l,p,z⟩ := h5
    have c := good s (by omega) (by omega) j l
    rw [p] at c
    omega
  let Y (q v : ℤ) := ∃ j < s, u j = q ∧
    2 * (∑ k ∈ Ico j s, (u k - q)) + (u s - q) * (u s - q + 1) = -2 * v
  have key : Y (u s-1) 5 := (label_area (a := -6) (u := u) (s := s) (q := u s-1)
    (v := 5) (by rw [show u s-(u s-1)=1 by omega]; decide)).mpr h5
  have first : Y (u s-2) 0 ↔ HasWitness u (s+1) := by
    rw [shift_witness (u := u) (q := u s-2) (show s ≤ s+1 by omega) (by omega)
      (fun i l r => by have := lo i l (by omega); omega)]
    apply label_area
    rw [sum_Ico_succ_top le_rfl,Ico_self,sum_empty,show u s-(u s-2)=2 by omega]
    decide
  have second : Y (u s-2) 3 ↔ HasWitness u (s+3) := by
    rw [shift_witness (u := u) (q := u s-2) (show s ≤ s+3 by omega) (by omega)
      (fun i l r => by have := lo i l (by omega); omega)]
    apply label_area
    simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_range_succ, range_zero,
      sum_empty, Nat.add_zero, d, e]
    rw [show u s-(u s-2)=2 by omega]
    omega
  have third : Y (u s-1) 2 ↔ HasWitness u (s+4) := by
    rw [shift_witness (u := u) (q := u s-1) (show s ≤ s+4 by omega) (by omega)
      (fun i l r => lo i l (by omega))]
    apply label_area
    simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_range_succ, range_zero,
      sum_empty, Nat.add_zero, d, e, f]
    rw [show u s-(u s-1)=1 by omega]
    omega
  apply h4 u hu s (fun i l => safe i (by omega)) (fun i l => good i (by omega)) pk pos key
  change D u s = W u s + (if Y (u s-2) 0 then 1 else 0) +
    (if Y (u s-2) 3 then 1 else 0) + (if Y (u s-1) 2 then 1 else 0)
  simp only [first, second, third]
  exact five_balance d e f g (by omega) two

/- With the extra down-up pair at the end there are at least two rises
strictly below the record, even if the original return was a single dip. -/

lemma opening_two (hu : IsWalk u) (rs : r < s) (eq : u r = u s)
    (d : u (s+1) = u s - 1) (a : u (s+2) = u s) :
    ∃ i j, r ≤ i ∧ i < j ∧ j ≤ s+1 ∧
      (∀ l, r ≤ l → l < i → u (l+1) = u l - 1) ∧
      (∀ l, i+1 ≤ l → l < j → u (l+1) = u l - 1) ∧
      u (i+1) = u i + 1 ∧ u (j+1) = u j + 1 := by
  have z : u (s+1+1) = u (s+1) + 1 := by change u (s+2) = _; omega
  obtain ⟨i,ri,_,b,f⟩ := first_ascent hu (show r ≤ s+1 by omega) z
  have h : i < s := by
    by_contra! bad
    have := fall_height rs.le (fun l rl ls => f l rl (by omega))
    omega
  obtain ⟨j,ij,jt,c,g⟩ := first_ascent hu (show i+1 ≤ s+1 by omega) z
  exact ⟨i,j,ri,ij,jt,f,g,b,c⟩

section

variable (spec : ∀ n q v, L n q v ↔ ∃ j < n, u j = q ∧
  2 * (∑ k ∈ Ico j n, (u k - q)) + (u n - q) * (u n - q + 1) = -2 * v)
include spec

/-- At slack zero the first two rises are both free. At slack one a
single mark uses up the only possible nonnegative label. In both cases
all subsequent rises are witnessed. -/
lemma two_spent (hu : IsWalk u) (ri : r ≤ i) (ij : i < j) (jt : j < t)
    (fi : ∀ l, r ≤ l → l < i → u (l+1) = u l - 1)
    (fj : ∀ l, i+1 ≤ l → l < j → u (l+1) = u l - 1)
    (a : u (i+1) = u i + 1) (b : u (j+1) = u j + 1)
    (xi : u i < u r) (xj : u j < u r)
    (lo : W u r ≤ D u r) (hi : D u r ≤ W u r + 1)
    (cap : u t + D u t - W u t = u r+2)
    (clear : W u r = D u r → ∀ q v, L r q v → v < 0)
    (sg : D u r = W u r+1 → ∀ q ≤ u r-2, ∀ v,
      (v = 0 ∨ ∃ x, q ≤ x ∧ x < u r ∧ v = 2*(x-q)+1) →
      L r q v → ∀ p w, 0 ≤ w → L r p w → p = q ∧ w = v) :
    u (j+1) + D u (j+1) - W u (j+1) = u r + 2 ∧
    (∀ q v, 0 ≤ v → L r q v →
      (q = u i-1 ∧ v = 0) ∨ (q = u j-1 ∧ v = 2*(u i-u j)+3)) ∧
    (D u r = W u r+1 → L r (u i-1) 0 ∨ L r (u j-1) (2*(u i-u j)+3)) := by
  have c := score hu ri
  have e := score hu (show i+1 ≤ j from ij)
  have z := score hu (show j+1 ≤ t from jt)
  have first := first_label spec ri fi
  have second := second_label spec ri ij fi fj a
  by_cases h : W u r = D u r
  · have fa := free_gain a (fun w => by have := clear h _ _ (first w); omega)
    have fb := free_gain b (fun w => by
      obtain ⟨p,y⟩ := second w
      have := clear h _ _ y
      omega)
    exact ⟨by omega,fun q v hv y => by have := clear h q v y; omega,by omega⟩
  have one : D u r = W u r+1 := by omega
  by_cases w : HasWitness u i
  · have y := first w
    have un := sg one _ (by omega) _ (Or.inl rfl) y
    have fb := free_gain b (fun w' => by
      obtain ⟨p,y'⟩ := second w'
      have := un _ _ (by omega) y'
      omega)
    have := score hu (show i ≤ i+1 by omega)
    exact ⟨by omega,fun _ _ hv g => Or.inl (un _ _ hv g),fun _ => Or.inl y⟩
  have fa := free_gain a w
  have lim := score hu jt.le
  have w' := flat_mark hu (le_refl j) jt (by omega) b
  obtain ⟨p,y'⟩ := second w'
  have un := sg one _ (by omega) _ (Or.inr ⟨u i,by omega,xi,by omega⟩) y'
  have := score hu (show j ≤ j+1 by omega)
  exact ⟨by omega,fun _ _ hv g => Or.inr (un _ _ hv g),fun _ => Or.inr y'⟩

lemma spent_after_two (ri : r ≤ i) (ij : i < j)
    (fi : ∀ l, r ≤ l → l < i → u (l+1) = u l - 1)
    (fj : ∀ l, i+1 ≤ l → l < j → u (l+1) = u l - 1)
    (a : u (i+1) = u i + 1) (b : u (j+1) = u j + 1)
    (sp : ∀ q v, 0 ≤ v → L r q v →
      (q = u i-1 ∧ v = 0) ∨ (q = u j-1 ∧ v = 2*(u i-u j)+3))
    (le : q ≤ u j) (hv : 0 ≤ v) (y : L (j+1) q v) :
    q = u j ∧ u j = u i + 1 ∧ v = 0 := by
  have e := fall_height (show i+1 ≤ j from ij) fj
  have z := pull_rise spec b y (Or.inr (by omega))
  have f := pull_falls spec (show i+1 ≤ j from ij) fj (Or.inr (by omega)) z
  by_contra! bad
  have k : 0 < v + 2 * (u j - q) + 1 + 2 * (u i - q) + 1 := by omega
  have g := pull_rise spec a f (Or.inr k.ne')
  have d := pull_falls spec ri fi (Or.inr k.ne') g
  have := sp q _ k.le d
  omega

end

section

variable (spec : ∀ n q v, L n q v ↔ ∃ j < n, u j = q ∧
  2 * (∑ k ∈ Ico j n, (u k - q)) + (u n - q) * (u n - q + 1) = -2 * v)
include spec

/-- If the first two rises have exhausted the available nonnegative
labels, the third must follow both of them immediately. -/
lemma consecutive (hu : IsWalk u) (ri : r ≤ i) (ij : i < j) (jt : j < t)
    (fi : ∀ l, r ≤ l → l < i → u (l+1) = u l - 1)
    (fj : ∀ l, i+1 ≤ l → l < j → u (l+1) = u l - 1)
    (a : u (i+1) = u i + 1) (b : u (j+1) = u j + 1) (up : u (t+1) = u t + 1)
    (sp : ∀ q v, 0 ≤ v → L r q v →
      (q = u i-1 ∧ v = 0) ∨ (q = u j-1 ∧ v = 2*(u i-u j)+3))
    (flat : u (j+1) + D u (j+1) - W u (j+1) = u (t+1) + D u (t+1) - W u (t+1)) :
    j = i+1 ∧ i+2 ≤ t ∧ u (i+3) = u (i+2) + 1 := by
  obtain ⟨k,jk,kt,c,fk⟩ := first_ascent hu (show j+1 ≤ t from jt) up
  have w := flat_mark hu jk (show k < t+1 by omega) flat c
  have z := first_label spec jk fk w
  have e := fall_height jk fk
  obtain ⟨q,h,-⟩ := spent_after_two spec ri ij fi fj a b sp (by omega) le_rfl z
  have g := fall_height (show i+1 ≤ j from ij) fj
  have lk : k = i+2 := by omega
  rw [lk] at c
  exact ⟨by omega,by omega,c⟩

/-- Pull the zero needed at the fourth rise through the preceding three. -/
lemma fourth (hu : IsWalk u) (ri : r ≤ i) (it : i+3 ≤ t)
    (fi : ∀ l, r ≤ l → l < i → u (l+1) = u l - 1)
    (a : u (i+1) = u i + 1) (b : u (i+2) = u (i+1) + 1)
    (c : u (i+3) = u (i+2) + 1) (up : u (t+1) = u t + 1)
    (sp : ∀ q v, 0 ≤ v → L r q v →
      (q = u i-1 ∧ v = 0) ∨ (q = u i ∧ v = 1))
    (flat : u (i+2) + D u (i+2) - W u (i+2) = u (t+1) + D u (t+1) - W u (t+1)) :
    u (i+4) = u (i+3) + 1 ∧ L r (u i+2) (-3) := by
  obtain ⟨j,ij,jt,d,f⟩ := first_ascent hu it up
  have w := flat_mark hu (show i+2 ≤ j by omega) (show j < t+1 by omega) flat d
  have z := first_label spec ij f w
  have g := fall_height ij f
  have high : u i+1 < u j-1 := by
    by_contra! low
    have y := pull_rise spec (i := i+2) c z (Or.inr (by omega))
    have h := spent_after_two spec ri (show i < i+1 by omega) fi
      (by intro l hl ll; omega) a b
      (by rw [show u (i+1)-1=u i by omega, show 2*(u i-u (i+1))+3=1 by omega]; exact sp)
      (by omega) (by omega) y
    omega
  rw [show u j-1 = u i+2 by omega] at z
  have y := pull_rise spec (i := i+2) c z (Or.inr (by omega))
  have y' := pull_rise spec (i := i+1) b y (Or.inl (by omega))
  have y'' := pull_rise spec a y' (Or.inl (by omega))
  rw [show (0:ℤ)+2*(u (i+2)-(u i+2))+1 + 2*(u (i+1)-(u i+2))+1 +
    2*(u i-(u i+2))+1 = -3 by omega] at y''
  rw [show j = i+3 by omega] at d
  exact ⟨d,pull_falls spec ri fi (Or.inr (by decide)) y''⟩

/-- After four rises from depth four, nonnegative labels below the top
are confined to two levels. The higher one has value at least seven. -/
lemma four_bounds (ri : r ≤ i) (fi : ∀ l, r ≤ l → l < i → u (l+1) = u l - 1)
    (fr : ∀ k < r, u k < u r) (eq : u r = u i+4)
    (a : u (i+1) = u i + 1) (b : u (i+2) = u (i+1) + 1)
    (c : u (i+3) = u (i+2) + 1) (d : u (i+4) = u (i+3) + 1)
    (sp : ∀ q v, 0 ≤ v → L r q v →
      (q = u i-1 ∧ v = 0) ∨ (q = u i ∧ v = 1))
    (le : q ≤ u i+3) (hv : 0 ≤ v) (y : L (i+4) q v) :
    (q = u i+2 ∧ v = 0) ∨ (q = u i+3 ∧ 7 ≤ v) := by
  have g := pull_rise spec (i := i+3) d y (by omega)
  have z := pull_rise spec (i := i+2) c g (by omega)
  have h := pull_rise spec (i := i+1) b z (by omega)
  have f := pull_rise spec a h (by omega)
  rw [show v + 2*(u (i+3)-q)+1 + 2*(u (i+2)-q)+1 +
      2*(u (i+1)-q)+1 + 2*(u i-q)+1 = v + 8*(u i+2-q) by omega] at f
  by_contra! bad
  have p := pull_falls spec ri fi (Or.inr (by omega)) f
  by_cases l : q ≤ u i+2
  · have := sp _ _ (by omega) p
    omega
  rw [show q=u r-1 by omega] at p
  have := upper_floor spec fr p
  omega

lemma no_depth_four (hu : IsWalk u) (ri : r ≤ i) (it : i+4 ≤ t)
    (fi : ∀ l, r ≤ l → l < i → u (l+1) = u l - 1)
    (fr : ∀ k < r, u k < u r) (eq : u r = u t)
    (a : u (i+1) = u i + 1) (b : u (i+2) = u (i+1) + 1)
    (c : u (i+3) = u (i+2) + 1) (d : u (i+4) = u (i+3) + 1)
    (up : u (t+1) = u t + 1)
    (sp : ∀ q v, 0 ≤ v → L r q v →
      (q = u i-1 ∧ v = 0) ∨ (q = u i ∧ v = 1))
    (flat : u (i+2) + D u (i+2) - W u (i+2) = u (t+1) + D u (t+1) - W u (t+1)) :
    u r ≠ u i + 4 := by
  intro e
  obtain ⟨j,ij,jt,f,fj⟩ := first_ascent hu it up
  have w := flat_mark hu (show i+2 ≤ j by omega) (show j < t+1 by omega) flat f
  have z := first_label spec ij fj w
  have g := fall_height ij fj
  have key := four_bounds spec ri fi fr e a b c d sp (by omega) le_rfl z
  have lt : j < t := by
    by_contra! bad
    rw [show j=t by omega] at key
    omega
  obtain ⟨k,jk,kt,h,fk⟩ := first_ascent hu (show j+1 ≤ t from lt) up
  have n := flat_mark hu (show i+2 ≤ k by omega) (show k < t+1 by omega) flat h
  obtain ⟨l,y⟩ := second_label spec ij (show j < k from jk) fj fk f n
  have := four_bounds spec ri fi fr e a b c d sp (by omega) (by omega) y
  omega

end

section

variable (spec : ∀ n q v, L n q v ↔ ∃ j < n, u j = q ∧
  2 * (∑ k ∈ Ico j n, (u k - q)) + (u n - q) * (u n - q + 1) = -2 * v)
include spec

/-- If the first record had slack at most one, the first four rises have
to be consecutive. Their starting depth must be at least five. -/
lemma deep_start (hu : IsWalk u) (rs : r < s) (eq : u r = u s)
    (fr : ∀ k < r, u k < u r) (top : ∀ k ≤ s+2, u k ≤ u r)
    (d : u (s+1) = u s-1) (a : u (s+2) = u s)
    (up : u (s+3) = u (s+2)+1)
    (cap : u (s+3) + D u (s+3) - W u (s+3) = u r+2)
    (lo : W u r ≤ D u r) (hi : D u r ≤ W u r + 1)
    (clear : W u r = D u r → ∀ q v, L r q v → v < 0)
    (sg : D u r = W u r+1 → ∀ q ≤ u r-2, ∀ v,
      (v = 0 ∨ ∃ x, q ≤ x ∧ x < u r ∧ v = 2*(x-q)+1) →
      L r q v → ∀ p w, 0 ≤ w → L r p w → p = q ∧ w = v) :
    ∃ q ≤ u r-3, L r q (-3) ∧
      (D u r = W u r+1 → L r (q-3) 0 ∨ L r (q-2) 1) := by
  obtain ⟨i,j,ri,ij,jt,fi,fj,ai,aj⟩ := opening_two hu rs eq d a
  have xi : u i < u r := by have := top (i+1) (by omega); omega
  have xj : u j < u r := by have := top (j+1) (by omega); omega
  obtain ⟨cost,sp,used⟩ := two_spent spec hu ri ij (show j < s+3 by omega)
    fi fj ai aj xi xj lo hi cap clear sg
  have flat := cost.trans cap.symm
  obtain ⟨ji,it,c⟩ := consecutive spec hu ri ij (show j < s+2 by omega)
    fi fj ai aj up sp flat
  subst j
  have b : u (i+2) = u (i+1)+1 := aj
  have st : i+2 < s := by
    by_contra! bad
    rcases (show s = i+1 ∨ s = i+2 ∨ s = i by omega) with h|h|h
    · subst s
      change u (i+2) = _ at d
      omega
    · subst s
      change u (i+3) = _ at d
      omega
    · subst s
      omega
  rw [show u (i+1)-1=u i by omega,
    show (2:ℤ)*(u i-u (i+1))+3=1 by omega] at sp used
  obtain ⟨f,y⟩ := fourth spec hu ri (show i+3 ≤ s+2 by omega) fi ai b c up sp flat
  have ne := no_depth_four spec hu ri (show i+4 ≤ s+2 by omega) fi fr
    (show u r = u (s+2) by omega) ai b c f up sp flat
  have lim := top (i+4) (by omega)
  refine ⟨u i+2,by omega,y,?_⟩
  rw [show u i+2-3=u i-1 by omega,show u i+2-2=u i by omega]
  exact used

end

section

variable (spec : ∀ n q v, L n q v ↔ ∃ j < n, u j = q ∧
  2 * (∑ k ∈ Ico j n, (u k - q)) + (u n - q) * (u n - q + 1) = -2 * v)
include spec

/-- Pulling a label through an interval above its level can only increase
it. At an upward step, the increase is strictly positive. -/
lemma pull_above (hu : IsWalk u) (ri : r ≤ i)
    (bot : ∀ k, r ≤ k → k < i → q ≤ u k)
    (hv : 0 ≤ v) (nz : q < u i ∨ v ≠ 0) (y : L i q v) :
    ∃ w, v ≤ w ∧ L r q w := by
  induction i, ri using Nat.le_induction generalizing v with
  | base => exact ⟨v,le_refl _,y⟩
  | succ i ri ih =>
    have low := bot i ri (by omega)
    have prev : ∀ k, r ≤ k → k < i → q ≤ u k := fun k l h => bot k l (by omega)
    rcases hu i with a|d
    · have z := pull_rise spec a y (by omega)
      obtain ⟨w,hw,g⟩ := ih prev (by omega) (Or.inr (by omega)) z
      exact ⟨w,by omega,g⟩
    · have z := pull_falls spec (show i ≤ i+1 by omega)
        (fun k l h => by rw [show k=i by omega]; exact d) nz y
      exact ih prev hv (by omega) z

lemma bottom_price (hu : IsWalk u) (ri : r ≤ i) (ij : i < j)
    (a : u (i+1) = u i+1) (bot : ∀ k, r ≤ k → k ≤ j → u j-1 ≤ u k)
    (w : HasWitness u j) :
    ∃ v, 2*(u i-(u j-1))+1 ≤ v ∧ L r (u j-1) v := by
  obtain ⟨p,hp,z⟩ := pull_above spec hu (show i+1 ≤ j from ij)
    (fun k l h => bot k (by omega) h.le) le_rfl (Or.inl (by omega)) (label_mark spec w)
  have := bot i ri ij.le
  have g := pull_rise spec a z (by omega)
  obtain ⟨v,hv,y⟩ := pull_above spec hu ri (fun k l h => bot k l (by omega))
    (by omega) (Or.inr (by omega)) g
  exact ⟨v,by omega,y⟩

/-- The absolute bottom supplies a second pair of constraints, possibly
at levels quite different from the first two departure heights. -/
lemma bottom_pair (hu : IsWalk u) (ri : r ≤ i) (it : i < t)
    (fi : ∀ k, r ≤ k → k < i → u (k+1) = u k - 1)
    (a : u (i+1) = u i+1) (up : u (t+1) = u t+1)
    (lt : u i < u t) (rj : r ≤ j) (jt : j ≤ t)
    (flat : u r + D u r - W u r = u (t+1) + D u (t+1) - W u (t+1)) :
    ∃ m ≤ u i, m ≤ u j ∧
      (∃ v, 0 ≤ v ∧ (m < u i → 2*(u i-m)+3 ≤ v) ∧ L r (m-1) v) ∧
      (∃ w, 2*(u i-m)+1 ≤ w ∧ L r m w) := by
  obtain ⟨k,hk,min⟩ := exists_min_image (Icc r t) u ⟨i,mem_Icc.mpr ⟨ri,it.le⟩⟩
  obtain ⟨rk,kt⟩ := mem_Icc.mp hk
  have bot : ∀ l, r ≤ l → l ≤ t → u k ≤ u l :=
    fun l x y => min l (mem_Icc.mpr ⟨x,y⟩)
  have low := bot i ri it.le
  have ne : k < t := by
    by_contra! bad
    rw [show k=t by omega] at low
    omega
  have ak : u (k+1) = u k+1 := by
    have := bot (k+1) (by omega) ne
    have := hu k
    omega
  have ik : i ≤ k := by
    by_contra! bad
    have := fi k rk bad
    omega
  have wk := flat_mark hu rk (show k < t+1 by omega) flat ak
  refine ⟨u k,low,bot j rj jt,?_,?_⟩
  · rcases ik.eq_or_lt with e|e
    · subst k
      exact ⟨0,le_rfl,by omega,first_label spec ri fi wk⟩
    obtain ⟨v,hv,y⟩ := bottom_price spec hu ri e a
      (fun l h g => by have := bot l h (by omega); omega) wk
    exact ⟨v,by omega,by omega,y⟩
  · obtain ⟨l,kl,lt',el,al⟩ := OMA.R_recaman_witness_descent_R3.crossing hu
      (show k+1 ≤ t+1 by omega) ak.le (show u k+1 < u (t+1) by omega)
    have w := flat_mark hu (show r ≤ l by omega) lt' flat (by omega)
    obtain ⟨v,hv,y⟩ := bottom_price spec hu ri (show i < l by omega) a
      (fun p h g => by have := bot p h (by omega); omega) w
    rw [show u l-1=u k by omega] at hv y
    exact ⟨v,hv,y⟩

end

/-- The finite prefix alone determines both counts and all its suffix areas. -/
lemma prefix_data {v : ℕ → ℤ} (eq : ∀ i ≤ s, v i = u i) (is : i ≤ s) :
    W v i = W u i ∧ D v i = D u i ∧
    ∀ j < i, (∑ k ∈ Ico j i, (v k - v j)) = ∑ k ∈ Ico j i, (u k - u j) := by
  have area : ∀ n ≤ s, ∀ j < n,
      (∑ k ∈ Ico j n, (v k - v j)) = ∑ k ∈ Ico j n, (u k - u j) := by
    intro n ns j jn
    apply sum_congr rfl
    intro k hk
    have := (mem_Ico.mp hk).2
    rw [eq k (by omega),eq j (by omega)]
  have key : ∀ n < i, HasWitness v n ↔ HasWitness u n := by
    intro n ni
    constructor
    · rintro ⟨j,l,h,z⟩
      rw [eq n (by omega),eq j (by omega)] at h
      rw [area n (by omega) j l] at z
      exact ⟨j,l,h,z⟩
    · rintro ⟨j,l,h,z⟩
      refine ⟨j,l,?_,?_⟩
      · rwa [eq n (by omega),eq j (by omega)]
      · rwa [area n (by omega) j l]
  refine ⟨?_,?_,area i is⟩
  · unfold W
    congr 1
    apply filter_congr
    intro n h
    have := mem_range.mp h
    rw [eq (n+1) (by omega),eq n (by omega),key n this]
  · unfold D
    congr 1
    apply filter_congr
    intro n h
    have := mem_range.mp h
    rw [eq (n+1) (by omega),eq n (by omega)]

/-- Realize the two given signed areas as actual witnessed departures
without any assumption on the original future of the walk. -/
lemma add_dip (hu : IsWalk u)
    (two : D u s = W u s + 2)
    (a : ∃ j < s, u j = u s-2 ∧ ∑ i ∈ Ico j s, (u i - u j) = -3)
    (b : ∃ j < s, u j = u s-1 ∧ ∑ i ∈ Ico j s, (u i - u j) = -2) :
    ∃ v, IsWalk v ∧ (∀ i ≤ s, v i = u i) ∧ v (s+1) = v s-1 ∧
      v (s+2) = v s ∧ v (s+3) = v (s+2)+1 ∧
      v (s+3) + D v (s+3) - W v (s+3) = v s+2 := by
  let v (i : ℕ) := if i ≤ s then u i else u s + i - s - 2
  have eq : ∀ i ≤ s, v i = u i := fun i h => if_pos h
  have vs := eq s le_rfl
  have d : v (s+1) = v s-1 := by
    rw [vs,show v (s+1) = u s + (↑(s+1 : ℕ) : ℤ) - s - 2 from if_neg (by omega)]
    omega
  have rise : ∀ i > s, v (i+1) = v i + 1 := by
    intro i h
    unfold v
    rw [if_neg (by omega : ¬ i+1 ≤ s), if_neg (by omega : ¬ i ≤ s)]
    omega
  have hv : IsWalk v := by
    intro i
    rcases lt_trichotomy i s with l|l|l
    · rw [eq i l.le, eq (i+1) l]
      exact hu i
    · subst i
      exact Or.inr d
    · exact Or.inl (rise _ l)
  have e : v (s+2) = v (s+1)+1 := rise (s+1) (by omega)
  have f : v (s+3) = v (s+2)+1 := rise (s+2) (by omega)
  obtain ⟨ws,ds,ar⟩ := prefix_data eq (le_refl s)
  have m : HasWitness v (s+1) := by
    obtain ⟨j,l,h,z⟩ := a
    have := eq j l.le
    refine ⟨j,by omega,by omega,?_⟩
    rw [sum_Ico_succ_top l.le,ar j l]
    omega
  have n : HasWitness v (s+2) := by
    obtain ⟨j,l,h,z⟩ := b
    have := eq j l.le
    refine ⟨j,by omega,by omega,?_⟩
    rw [sum_Ico_succ_top (show j ≤ s+1 by omega),sum_Ico_succ_top l.le,ar j l]
    omega
  have h0 := down_count d
  have h1 := up_count (s := s+1) e
  have h2 := up_count (s := s+2) f
  rw [if_pos m] at h1
  rw [if_pos n] at h2
  simp only [Nat.add_assoc,Nat.reduceAdd] at h1 h2
  exact ⟨v,hv,eq,d,by omega,f,by omega⟩

/-- For a repeated maximum, carry the constraints back to its very first
visit. A tie there is excluded using just the nonnegative areas. -/
lemma repeat_cut (h1 : H1) (h2 : H2) (h3 : H3) (hu : IsWalk u)
    (safe : ∀ i ≤ r, W u i ≤ D u i)
    (good : ∀ i ≤ r, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j))
    (rs : r < s) (eq : u r = u s)
    (fr : ∀ k < r, u k < u r) (top : ∀ k ≤ s+2, u k ≤ u r)
    (d : u (s+1) = u s-1) (a : u (s+2) = u s)
    (up : u (s+3) = u (s+2)+1)
    (cap : u (s+3) + D u (s+3) - W u (s+3) = u r+2) : False := by
  let Y (n : ℕ) (q v : ℤ) := ∃ j < n, u j = q ∧
    2 * (∑ k ∈ Ico j n, (u k - q)) + (u n - q) * (u n - q + 1) = -2 * v
  have spec : ∀ n q v, Y n q v ↔ ∃ j < n, u j = q ∧
      2 * (∑ k ∈ Ico j n, (u k - q)) + (u n - q) * (u n - q + 1) = -2 * v :=
    fun _ _ _ => Iff.rfl
  have lo := safe r le_rfl
  have high := score hu (show r ≤ s+3 by omega)
  by_cases small : D u r ≤ W u r + 1
  · obtain ⟨q,hq,y,g⟩ := deep_start spec hu rs eq fr top d a up cap lo small
      (fun tie _ _ z => (tie_cost spec fr (good r le_rfl tie) z).1)
      (h1 u hu r safe good fr)
    rcases lo.eq_or_lt with e|e
    · have := (tie_cost spec fr (good r le_rfl e) y).2 hq
      omega
    have one : D u r = W u r+1 := by omega
    exact h2 u hu r safe good fr one q hq y (g one)
  have two : D u r = W u r+2 := by omega
  have flat : u r + D u r - W u r = u (s+3) + D u (s+3) - W u (s+3) := by omega
  obtain ⟨i,j,ri,ij,jt,fi,fj,ai,aj⟩ := opening_two hu rs eq d a
  have xi : u i < u r := by have := top (i+1) (by omega); omega
  have xj : u j < u r := by have := top (j+1) (by omega); omega
  have wi := flat_mark hu ri (show i < s+3 by omega) flat ai
  have wj := flat_mark hu (show r ≤ j by omega) (show j < s+3 by omega) flat aj
  have first := first_label spec ri fi wi
  obtain ⟨le,second⟩ := second_label spec ri ij fi fj ai wj
  have both := bottom_pair spec hu ri (show i < s+2 by omega) fi ai up (by omega)
    (show r ≤ j by omega) (by omega) flat
  exact h3 u hu r safe good fr two _ xi _ xj le first second both

theorem main : H1 → H2 → H3 → H4 → OMA.R_recaman_witness_descent_R3.H3 := by
  intro h1 h2 h3 h4 u hu s safe good top two a b
  obtain ⟨r,rs,eq,fr⟩ := first_peak u top
  rcases rs.eq_or_lt with e|e
  · subst r
    exact fresh_case h4 hu safe good fr two a b
  obtain ⟨v,hv,f,d,h,g,cap⟩ := add_dip hu two a b
  have vr := f r rs
  have vs := f s le_rfl
  apply repeat_cut h1 h2 h3 hv (r := r) (s := s) _ _ e (by omega) _ _ d h g (by omega)
  · intro i ir
    obtain ⟨w,z,-⟩ := prefix_data f (ir.trans rs)
    rw [w,z]
    exact safe i (ir.trans rs)
  · intro i ir tie j l
    obtain ⟨w,z,ar⟩ := prefix_data f (ir.trans rs)
    rw [w,z] at tie
    rw [ar j l]
    exact good i (ir.trans rs) tie j l
  · intro k kr
    rw [vr,f k (by omega)]
    exact fr k kr
  · intro k le
    by_cases l : k ≤ s
    · rw [vr,f k l,eq]
      exact top k l
    rcases (show k=s+1 ∨ k=s+2 by omega) with p|p <;> rw [p] <;> omega

end OMA.R_recaman_witness_descent_R3_H3_R1
