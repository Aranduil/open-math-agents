import OMAStatements.S_mo_294647
import Mathlib

open OMA.S_mo_294647

namespace OMA.P_mo_294647

lemma pos_succ_le {n : ℕ} (s : Fin n → Bool) {t : ℕ} (ht : t < n) :
    walkPos s (t + 1) ≤ walkPos s t + 1 := by
  let j : Fin n := ⟨t, ht⟩
  have hd : walkPos s (t + 1) - walkPos s t = stepVal (s j) := by
    unfold walkPos
    rw [← Finset.sum_sub_distrib]
    calc
      _ = (if j.val < t + 1 then stepVal (s j) else 0) -
            (if j.val < t then stepVal (s j) else 0) := by
        apply Finset.sum_eq_single j
        · intro i _ hij
          have hne : i.val ≠ t := fun h => hij (Fin.ext h)
          by_cases hi : i.val < t
          · have hi' : i.val < t + 1 := by omega
            simp [hi, hi']
          · have hi' : ¬ i.val < t + 1 := by omega
            simp [hi, hi']
        · simp
      _ = _ := by simp [j]
  have hs : stepVal (s j) ≤ 1 := by cases s j <;> decide
  omega

lemma hits_of_ge {n : ℕ} {s : Fin n → Bool} {k : ℤ} (hk : 0 < k)
    (t : ℕ) (ht : t ≤ n) (hs : k ≤ walkPos s t) : hits s k := by
  induction t with
  | zero =>
      simp [walkPos] at hs
      omega
  | succ t ih =>
      by_cases hp : k ≤ walkPos s t
      · exact ih (by omega) hp
      · have hd := pos_succ_le s (show t < n by omega)
        exact ⟨t + 1, ht, by omega⟩

def reflect {n : ℕ} (s : Fin n → Bool) (p : ℕ) : Fin n → Bool :=
  fun i => if i.val < p then s i else !(s i)

lemma reflect_prefix {n : ℕ} (s : Fin n → Bool) {t p : ℕ} (ht : t ≤ p) :
    walkPos (reflect s p) t = walkPos s t := by
  unfold walkPos
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < t
  · simp [reflect, hi, show i.val < p by omega]
  · simp [hi]

lemma reflect_end {n : ℕ} (s : Fin n → Bool) (p : ℕ) :
    walkPos (reflect s p) n + walkPos s n = walkPos s p + walkPos s p := by
  unfold walkPos
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < p
  · simp [reflect, hi, i.isLt]
  · cases he : s i <;> simp [reflect, hi, i.isLt, he, stepVal]

def first {n : ℕ} {s : Fin n → Bool} {k : ℤ} (h : hits s k) : ℕ :=
  Nat.find (p := fun t => t ≤ n ∧ walkPos s t = k) h

lemma first_spec {n : ℕ} {s : Fin n → Bool} {k : ℤ} (h : hits s k) :
    first h ≤ n ∧ walkPos s (first h) = k :=
  Nat.find_spec (p := fun t => t ≤ n ∧ walkPos s t = k) h

lemma reflect_hits {n : ℕ} {s : Fin n → Bool} {k : ℤ} (h : hits s k) :
    hits (reflect s (first h)) k :=
  ⟨first h, (first_spec h).1, (reflect_prefix s le_rfl).trans (first_spec h).2⟩

lemma reflect_first {n : ℕ} {s : Fin n → Bool} {k : ℤ} (h : hits s k)
    (hr : hits (reflect s (first h)) k) : first hr = first h := by
  unfold first
  apply (Nat.find_eq_iff hr).2
  refine ⟨⟨(first_spec h).1, (reflect_prefix s le_rfl).trans (first_spec h).2⟩, ?_⟩
  intro t ht hh
  exact Nat.find_min (p := fun u => u ≤ n ∧ walkPos s u = k) h ht
    ⟨hh.1, (reflect_prefix s (Nat.le_of_lt ht)).symm.trans hh.2⟩

lemma reflect_twice {n : ℕ} {s : Fin n → Bool} {k : ℤ} (h : hits s k)
    (hr : hits (reflect s (first h)) k) :
    reflect (reflect s (first h)) (first hr) = s := by
  rw [reflect_first h hr]
  funext i
  by_cases hi : i.val < first h <;> simp [reflect, hi]

end OMA.P_mo_294647

open OMA.P_mo_294647

theorem OMA.solution : type_of% @OMA.S_mo_294647.main := by
  intro n k m hk hm
  have right_hits (s : {s : Fin n → Bool // walkPos s n = 2 * k - m}) :
      hits s.val k :=
    hits_of_ge hk n le_rfl (by have := s.property; omega)
  apply Nat.card_congr
  refine
    { toFun := fun s => ⟨reflect s.val (first s.property.1), ?_⟩
      invFun := fun s => ⟨reflect s.val (first (right_hits s)), reflect_hits (right_hits s), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hend := reflect_end s.val (first s.property.1)
    have hfirst := (first_spec s.property.1).2
    have hpos := s.property.2
    omega
  · have hend := reflect_end s.val (first (right_hits s))
    have hfirst := (first_spec (right_hits s)).2
    have hpos := s.property
    omega
  · intro s
    apply Subtype.ext
    exact reflect_twice s.property.1 _
  · intro s
    apply Subtype.ext
    exact reflect_twice (right_hits s) _
