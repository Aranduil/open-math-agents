import OMAReductions.R_oeis_a055190_R3
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A055190
/-!
# Local collision tests for the time-averaged estimate

Give each occurrence of x an arrow x → j, where j is its occurrence
number among copies of x. At each vertex i the number arriving is the
column height and the number leaving is the frequency of i.

One new segment adds all the arrows x → j with c(x) < j ≤ c(x)+q(x),
where c and q are the frequencies in the old list and new segment.
H1 compares ordered pairs of new arrows. H2 compares an old arrow
with a new one. Each asks for an excess of same-end incidences over
opposite-end incidences at most linear in the current support.
Both tests use only the current list and its proposed next segment.

Together they bound even the two-sided squared discrepancy at every
stage by a constant times the cumulative support to date.
-/
namespace OMA.R_oeis_a055190_R3_H2_R1
open OMA.S_oeis_a055190
open OMA.R_oeis_a055190_R3 (support_mono)
open Finset

lemma arrivals (w u : List ℕ) (i : ℕ) (hi : 1 ≤ i) :
    ((w ++ u).toFinset.filter (fun x => i ≤ (w ++ u).count x)).card =
      (w.toFinset.filter (fun x => i ≤ w.count x)).card +
      ((w.toFinset ∪ u.toFinset).filter
        (fun x => w.count x < i ∧ i ≤ w.count x + u.count x)).card := by
  let S := w.toFinset.filter (fun x => i ≤ w.count x)
  let T := (w.toFinset ∪ u.toFinset).filter
    (fun x => w.count x < i ∧ i ≤ w.count x + u.count x)
  have ds : Disjoint S T := by
    apply disjoint_left.mpr
    intro x hx hy
    exact ((mem_filter.mp hy).2.1).not_ge (mem_filter.mp hx).2
  have e : (w ++ u).toFinset.filter (fun x => i ≤ (w ++ u).count x) = S ∪ T := by
    ext x
    simp only [S,T,mem_filter,mem_union,List.mem_toFinset,List.mem_append,List.count_append]
    by_cases h : x ∈ w
    · simp only [h,true_or,true_and];omega
    · have z := List.count_eq_zero_of_not_mem h
      simp only [h,false_or,false_and,z,zero_add]
      constructor <;> rintro ⟨a,b⟩
      · exact ⟨a,hi,b⟩
      · exact ⟨a,b.2⟩
  rw [e,card_union_of_disjoint ds]

lemma comparePairs (s : Finset ℕ) (f c r q : ℕ → ℕ) (A B : ℕ)
    (h1 : ∑ i ∈ s, (r i ^ 2 + q i ^ 2) ≤ A + 2 * ∑ i ∈ s, r i * q i)
    (h2 : ∑ i ∈ s, (f i * r i + c i * q i) ≤ B + ∑ i ∈ s, (f i * q i + c i * r i)) :
    (∑ i ∈ s, (((f i + r i : ℕ) : ℤ) - ((c i + q i : ℕ) : ℤ))^2) ≤
      (∑ i ∈ s, ((f i : ℤ) - c i)^2) + A + 2 * B := by
  zify at h1 h2
  push_cast at *
  have eq : (∑ i ∈ s, ((f i : ℤ) + r i - (c i + (q i : ℤ)))^2) =
      (∑ i ∈ s, ((f i : ℤ) - c i)^2) +
      (∑ i ∈ s, ((r i : ℤ)^2 + (q i : ℤ)^2)) -
      2 * (∑ i ∈ s, (r i : ℤ) * q i) +
      2 * (∑ i ∈ s, ((f i : ℤ) * r i + (c i : ℤ) * q i)) -
      2 * (∑ i ∈ s, ((f i : ℤ) * q i + (c i : ℤ) * r i)) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (by intros;ring)
  linarith only [eq,h1,h2]

/-- Excess of same-end pairs within one new segment. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ t : ℕ,
    let w := written t
    let u := nextSeg w
    let q := u.count
    let r := fun i => ((w.toFinset ∪ u.toFinset).filter
      (fun x => w.count x < i ∧ i ≤ w.count x + q x)).card
    let s := Icc 1 (4 + (w.length + u.length))
    (∑ i ∈ s, (r i ^ 2 + q i ^ 2)) ≤ A * w.toFinset.card + 2 * ∑ i ∈ s, r i * q i

/-- Excess of same-end pairs between the old list and the new segment. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ t : ℕ,
    let w := written t
    let u := nextSeg w
    let c := w.count
    let q := u.count
    let r := fun i => ((w.toFinset ∪ u.toFinset).filter
      (fun x => c x < i ∧ i ≤ c x + q x)).card
    let f := fun i => (w.toFinset.filter (fun x => i ≤ c x)).card
    let s := Icc 1 (4 + (w.length + u.length))
    (∑ i ∈ s, (f i * r i + c i * q i)) ≤
      B * w.toFinset.card + ∑ i ∈ s, (f i * q i + c i * r i)

lemma upper (t : ℕ) : ∀ x ∈ written t, x ≤ 4 + (written t).length := by
  induction t with
  | zero => simp [written]
  | succ t ih =>
    intro x hx
    rw [written,List.mem_append] at hx
    rw [written,List.length_append]
    rcases hx with h|h
    · have := ih x h;omega
    obtain ⟨y,hy,he⟩ := List.mem_flatMap.mp h
    simp only [List.mem_reverse,List.mem_dedup] at hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    have iy := ih y hy
    have := List.count_le_length (l:=written t) (a:=y)
    omega

lemma extend (w : List ℕ) (M : ℕ)
    (bound : ∀ x ∈ w, x ≤ 4 + w.length) (h : 4 + w.length ≤ M) :
    (∑ i ∈ Icc 1 M, (((w.toFinset.filter fun x => i ≤ w.count x).card : ℤ) - w.count i)^2) =
    (∑ i ∈ Icc 1 (4+w.length), (((w.toFinset.filter fun x => i ≤ w.count x).card : ℤ) -
      w.count i)^2) := by
  symm
  apply sum_subset (Icc_subset_Icc le_rfl h)
  intro i hi hn
  have big : 4+w.length < i := by
    rw [mem_Icc] at hi hn
    omega
  have e : w.toFinset.filter (fun x => i ≤ w.count x) = ∅ := by
    ext x
    have := List.count_le_length (a:=x) (l:=w)
    simp only [mem_filter,notMem_empty,iff_false]
    omega
  rw [e, List.count_eq_zero_of_not_mem (show i ∉ w from fun h => big.not_ge (bound i h))]
  simp

lemma changeEnergy (w u : List ℕ) (A B : ℕ) (bound : ∀ x ∈ w, x ≤ 4 + w.length) :
    let c := w.count
    let q := u.count
    let r := fun i => ((w.toFinset ∪ u.toFinset).filter
      (fun x => c x < i ∧ i ≤ c x + q x)).card
    let f := fun i => (w.toFinset.filter (fun x => i ≤ c x)).card
    let s := Icc 1 (4 + (w.length + u.length))
    (∑ i ∈ s, (r i ^ 2 + q i ^ 2)) ≤ A * w.toFinset.card + 2 * ∑ i ∈ s, r i * q i →
    (∑ i ∈ s, (f i * r i + c i * q i)) ≤
      B * w.toFinset.card + (∑ i ∈ s, (f i * q i + c i * r i)) →
    (∑ i ∈ Icc 1 (4+(w++u).length), ((((w++u).toFinset.filter fun x =>
      i ≤ (w++u).count x).card : ℤ) - (w++u).count i)^2) ≤
      (∑ i ∈ Icc 1 (4+w.length), ((f i : ℤ) - c i)^2) + (A + 2*(B:ℤ)) * w.toFinset.card := by
  intro c q r f s h1 h2
  rw [List.length_append]
  have eq : (∑ i ∈ s, ((((w++u).toFinset.filter fun x =>
      i ≤ (w++u).count x).card : ℤ) - (w++u).count i)^2) =
      (∑ i ∈ s, (((f i + r i : ℕ) : ℤ) - ((c i + q i : ℕ) : ℤ))^2) := by
    apply sum_congr rfl
    intro i hi
    rw [arrivals w u i (mem_Icc.mp hi).1,List.count_append]
  have h := comparePairs s f c r q _ _ h1 h2
  have ex : (∑ i ∈ s, ((f i : ℤ) - c i)^2) =
      (∑ i ∈ Icc 1 (4+w.length), ((f i : ℤ) - c i)^2) :=
    extend w _ bound (by omega)
  rw [← eq,ex] at h
  push_cast at h
  change (∑ i ∈ s, _) ≤ _
  linarith only [h]

theorem main : H1 → H2 → OMA.R_oeis_a055190_R3.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  let N := fun t => (written t).toFinset.card
  let C := fun t => (written t).count
  let F := fun t i => ((written t).toFinset.filter fun x => i ≤ C t x).card
  let E := fun t => ∑ i ∈ Icc 1 (4+(written t).length), ((F t i : ℤ) - C t i)^2
  let D := fun t => ∑ i ∈ Icc 1 (written t).length, (F t i - C t i)^2
  have update (t : ℕ) :
      E (t+1) ≤ E t + ((A:ℤ) + 2*B)*N t := by
    exact changeEnergy (written t) (nextSeg (written t)) A B (upper t) (hA t) (hB t)
  have energyBound (t : ℕ) :
      E t ≤ 2 + ((A:ℤ)+2*B)*↑(∑ j ∈ range t, N j) := by
    induction t with
    | zero => rw [sum_range_zero];simp only [Nat.cast_zero,mul_zero,add_zero];decide +kernel
    | succ t ih =>
      rw [sum_range_succ,Nat.cast_add,mul_add,← add_assoc]
      exact (update t).trans (add_le_add_left ih _)
  have trunc (t : ℕ) : (D t : ℤ) ≤ E t := by
    dsimp only [D,E]
    rw [Nat.cast_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc (le_refl 1) (show (written t).length ≤ 4+(written t).length by omega))
      (by intros; exact sq_nonneg _))
    apply sum_le_sum
    intro i _
    by_cases h : C t i ≤ F t i
    · rw [Nat.cast_pow,Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
      simpa using sq_nonneg ((F t i : ℤ) - C t i)
  refine ⟨A+2*B+2,?_⟩
  intro T
  change (∑ t ∈ range T, D t) ≤ _ * T * (∑ j ∈ range T, N j)
  have unif (t : ℕ) (ht : t ∈ range T) : D t ≤ (A+2*B+2)*(∑ j ∈ range T, N j) := by
    have h := mem_range.mp ht
    have sub : ∑ j ∈ range t, N j ≤ ∑ j ∈ range T, N j :=
      sum_le_sum_of_subset (range_mono h.le)
    have one : 1 ≤ ∑ j ∈ range T, N j :=
      calc
        1 = N 0 := by decide +kernel
        _ ≤ _ := single_le_sum (f:=N) (by simp) (mem_range.mpr (by omega))
    have h' := Nat.mul_le_mul_left (A+2*B) sub
    zify at one h' ⊢
    have hb := energyBound t
    rw [Nat.cast_sum] at hb
    linarith only [one,h',hb,trunc t]
  calc
    _ ≤ ∑ _t ∈ range T, (A+2*B+2)*(∑ j ∈ range T, N j) := sum_le_sum unif
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]; ring

end OMA.R_oeis_a055190_R3_H2_R1
