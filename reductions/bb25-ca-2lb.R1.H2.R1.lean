import OMAReductions.R_bb25_ca_2lb_R1
import Mathlib.Data.List.Count
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Zip
import Mathlib.Data.List.TakeDrop

-- Credit: @mikkolaaks0
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
-- Machine by @thatoneguy006. We use @MattGaiser's sweep reduction,
-- including the interpretation in the notes of @Harry-Jing and
-- the adjacent survivor-bit description observed by @Pampasgras (bw-1).

/-!
# Sparse tests for the emitted suffix of the 2LB machine

Read once, then use the surviving openings in their original order.
In any part of the output body each change 01 contributes a 3,
each 10 a 2 and a tie a 1. Thus on a prefix of p bits with predecessor a
and final bit e, the excess of threes over ones is exactly

    3 * (# rises) + a - p - e.

The first excess of six must end with a rise. It suffices to exclude
the single equality p + 7 = 3 * (# rises) + a with e = 1. In particular
only one residue class of p mod 3 can matter. No bound on earlier
sweeps, periodicity conjecture or truncation of the orbit is used.
-/

namespace OMA.R_bb25_ca_2lb_R1_H2_R1

/-- Every 3 removes one surviving 1 or contributes one unit of debt.
The debt at the end is the maximum excess of threes over ones in a prefix. -/
theorem debt_iff :
    let pop := fun z : List Bool × ℕ =>
      (z.1.replace true false, if true ∈ z.1 then z.2 else z.2+1)
    let push := fun (z : List Bool × ℕ) (x : ℕ) =>
      let t := if x = 3 then pop z else z
      (decide (x = 1) :: t.1, t.2)
    let read := fun w : List ℕ => w.foldl push ([],0)
    ∀ (w : List ℕ) (b : ℕ), (read w).2 ≤ b ↔
      ∀ p : List ℕ, p <+: w → p.count 3 ≤ p.count 1 + b := by
  intro pop push read
  have spend (s : List Bool) (h : true ∈ s) :
      (s.replace true false).count true + 1 = s.count true := by
    induction s with
    | nil => simp at h
    | cons x s ih =>
      cases x with
      | true => simp [List.replace]
      | false =>
        have hs : true ∈ s := by simpa using h
        simpa [List.replace] using ih hs
  have empty (s : List Bool) (h : true ∉ s) :
      s.count true = 0 ∧ s.replace true false = s := by
    induction s with
    | nil => simp [List.replace]
    | cons x s ih =>
      cases x with
      | true => simp at h
      | false =>
        have hs : true ∉ s := by simpa using h
        simp [List.replace, (ih hs).1, (ih hs).2]
  have charge (z : List Bool × ℕ) (x b : ℕ) :
      (push z x).2 ≤ b ↔ z.2 ≤ b ∧
        ([x] : List ℕ).count 3 + z.2 ≤ ([x] : List ℕ).count 1 + z.1.count true + b := by
    by_cases h3 : x = 3
    · subst x
      by_cases h : true ∈ z.1
      · have := spend z.1 h
        simp [push, pop, h]; omega
      · simp [push, pop, h, (empty z.1 h).1]; omega
    · by_cases h1 : x = 1
      · subst x
        simp [push]; omega
      · simp [push, h3, h1]; omega
  have balance (z : List Bool × ℕ) (x b : ℕ) (p : List ℕ) :
      p.count 3 + (push z x).2 ≤ p.count 1 + (push z x).1.count true + b ↔
        (x :: p).count 3 + z.2 ≤ (x :: p).count 1 + z.1.count true + b := by
    by_cases h3 : x = 3
    · subst x
      by_cases h : true ∈ z.1
      · have := spend z.1 h
        simp [push, pop, h]; omega
      · simp [push, pop, h]; omega
    · by_cases h1 : x = 1
      · subst x
        simp [push]; omega
      · simp [push, h3, h1]
  have scan (w : List ℕ) (z : List Bool × ℕ) (b : ℕ) :
      (w.foldl push z).2 ≤ b ↔ z.2 ≤ b ∧
        ∀ p : List ℕ, p <+: w → p.count 3 + z.2 ≤ p.count 1 + z.1.count true + b := by
    induction w generalizing z with
    | nil =>
      refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      intro p hp
      change z.2 ≤ b at h
      cases p with
      | nil => simp; omega
      | cons x p =>
        obtain ⟨q,eq⟩ := hp
        simp only [List.cons_append] at eq
        contradiction
    | cons x w ih =>
      rw [List.foldl_cons, ih, charge]
      constructor
      · rintro ⟨⟨hz,_⟩,h⟩
        refine ⟨hz, ?_⟩
        intro p hp
        cases p with
        | nil => simp; omega
        | cons a p =>
          obtain ⟨q,eq⟩ := hp
          simp only [List.cons_append, List.cons.injEq] at eq
          obtain ⟨rfl,eq⟩ := eq
          exact (balance z _ b p).mp (h p ⟨q,eq⟩)
      · rintro ⟨hz,h⟩
        refine ⟨⟨hz,h [x] ⟨w,rfl⟩⟩, ?_⟩
        rintro p ⟨q,eq⟩
        exact (balance z x b p).mpr (h (x :: p) ⟨q, by simp only [List.cons_append,eq]⟩)
  intro w b
  simpa [read] using scan w ([],0) b

set_option maxHeartbeats 1400000 in
/-- The extra 2 at the right edge, if present, has no effect on either count. -/
theorem binary_test :
    let pop := fun z : List Bool × ℕ =>
      (z.1.replace true false, if true ∈ z.1 then z.2 else z.2+1)
    let push := fun (z : List Bool × ℕ) (x : ℕ) =>
      let t := if x = 3 then pop z else z
      (decide (x = 1) :: t.1, t.2)
    let carry := fun w : List ℕ =>
      (if w.headD 0 = 3 then 1 else 2) :: w.tail
    let put := fun (w : List ℕ) (b : Bool) => if b then 3 :: carry w else 1 :: w
    let header := fun d : ℕ => match d with
      | 0 => [2] | 1 => [3] | 2 => [1]
      | 3 => [2,1,3,2,1] | 4 => [2,1,3,3,2] | _ => [2,1,3,1,1]
    let emit := fun z : List Bool × ℕ =>
      let w := z.1.foldl put []
      header z.2 ++ (if z.2 = 1 then carry w else w)
    let read := fun w : List ℕ => w.foldl push ([],0)
    ∀ z : List Bool × ℕ,
    let k := if z.2 < 3 then 8 else 4
    let a := (z.1.reverse.take k).getLastD false
    (read ((emit z).drop 9)).2 ≤ 5 ↔
      ∀ p : List Bool, p <+: z.1.reverse.drop k → p.getLastD a = true →
        p.length + 7 ≠ 3 * (((a::p).zip p).count (false,true)) + a.toNat := by
  intro pop push carry put header emit read
  let letter := fun ab : Bool × Bool =>
    if ab.1 = ab.2 then (1:ℕ) else if ab.2 then 3 else 2
  let letters := fun a (v : List Bool) => ((a::v).zip v).map letter
  let trail := fun a (v : List Bool) =>
    letters a v ++ (if v.getLastD a then [2] else [])
  let good := fun w : List ℕ => ∀ p : List ℕ, p <+: w → p.count 3 ≤ p.count 1 + 5
  let test := fun a (v : List Bool) =>
    ∀ p : List Bool, p <+: v → p.getLastD a = true →
        p.length + 7 ≠ 3 * (((a::p).zip p).count (false,true)) + a.toNat
  have link (a b : Bool) (v : List Bool) :
      trail a (b::v) = letter (a,b) :: trail b v := by
    unfold trail
    rw [List.getLastD_cons]
    simp [letters]
  have code (a : Bool) (v : List Bool) :
      (if a then carry (v.reverse.foldl put []) else v.reverse.foldl put []) = trail a v := by
    induction v generalizing a with
    | nil => cases a <;> rfl
    | cons b v ih =>
      rw [link, ← ih b, List.reverse_cons, List.foldl_append]
      cases a <;> cases b <;> rfl
  have charges (a : Bool) (v : List Bool) :
      (letters a v).count 3 + v.length + (v.getLastD a).toNat =
      (letters a v).count 1 + 3 * (((a::v).zip v).count (false,true)) + a.toNat := by
    induction v generalizing a with
    | nil => simp [letters]
    | cons b v ih =>
      specialize ih b
      rw [List.getLastD_cons]
      cases a <;> cases b <;>
        simp [letters, letter] at ih ⊢ <;> omega
  have count (a : Bool) (v : List Bool) (i x : ℕ) (hx : x ≠ 2) :
      ((trail a v).take i).count x = (letters a (v.take i)).count x := by
    induction v generalizing a i with
    | nil =>
      cases a <;> cases i <;> simp [trail, letters, Ne.symm hx]
    | cons b v ih =>
      rw [link]
      cases i with
      | zero => simp [letters]
      | succ i =>
        have cons : letters a ((b::v).take (i+1)) = letter (a,b) :: letters b (v.take i) := by
          simp [letters]
        rw [cons, List.take_succ_cons, List.count_cons, List.count_cons, ih b i]
  have pref {α : Type} (w : List α) (P : List α → Prop) :
      (∀ q : List α, q <+: w → P q) ↔ ∀ i : ℕ, P (w.take i) := by
    refine ⟨fun h i => h _ (List.take_prefix ..), ?_⟩
    rintro h q ⟨r,rfl⟩
    simpa using h q.length
  have exact_debt (a : Bool) (v : List Bool) : good (trail a v) ↔ test a v := by
    unfold good test
    rw [pref, pref]
    let w := trail a v
    have eq (i : ℕ) :
        (w.take i).count 3 + (v.take i).length + ((v.take i).getLastD a).toNat =
        (w.take i).count 1 + 3 * (((a::v.take i).zip (v.take i)).count (false,true)) + a.toNat := by
      unfold w
      rw [count a v i 3 (by decide), count a v i 1 (by decide)]
      exact charges a _
    constructor
    · intro h i he
      have e := eq i
      rw [he] at e
      have hi : (w.take i).count 3 ≤ (w.take i).count 1 + 5 := h i
      simp only [Bool.toNat_true] at e
      omega
    · intro h i
      have extend (p : List Bool) (x b : Bool) :
          ((x::(p ++ [b])).zip (p ++ [b])).count (false,true) =
          ((x::p).zip p).count (false,true) +
            (if p.getLastD x = false ∧ b = true then 1 else 0) := by
        induction p generalizing x with
        | nil => cases x <;> cases b <;> decide
        | cons d p ih =>
          simp only [List.cons_append, List.getLastD_cons, List.zip_cons_cons,
            List.count_cons, ih d]
          omega
      change (w.take i).count 3 ≤ (w.take i).count 1 + 5
      suffices bound : 3 * (((a::v.take i).zip (v.take i)).count (false,true)) + a.toNat ≤
          (v.take i).length + ((v.take i).getLastD a).toNat + 5 by
        have := eq i
        omega
      induction i with
      | zero => cases a <;> simp
      | succ i ih =>
        by_cases hi : i < v.length
        · specialize h (i+1)
          have tn : v.take (i+1) = v.take i ++ [v[i]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
          have last (p : List Bool) (x y : Bool) : (p ++ [y]).getLastD x = y := by
            induction p generalizing x with
            | nil => rfl
            | cons b p hp => rw [List.cons_append, List.getLastD_cons]; exact hp b
          have en : (v.take i ++ [v[i]]).getLastD a = v[i] := last _ _ _
          rw [tn, en, List.length_append,
              List.length_singleton, extend] at h ⊢
          cases hx : (v.take i).getLastD a <;> cases hb : v[i] <;>
            simp only [hx,hb,Bool.toNat_false,Bool.toNat_true,Bool.false_eq_true,
              Bool.true_eq_false, and_true, and_false, if_true, if_false] at h ih ⊢ <;>
            first | omega | (specialize h trivial; omega)
        · rw [List.take_of_length_le (by omega : v.length ≤ i+1)]
          rwa [List.take_of_length_le (by omega : v.length ≤ i)] at ih
  have cut (k : ℕ) (a : Bool) (v : List Bool) :
      good ((trail a v).drop k) ↔ test ((v.take k).getLastD a) (v.drop k) := by
    induction k generalizing a v with
    | zero => simpa using exact_debt a v
    | succ k ih =>
      cases v with
      | nil =>
        cases a <;> simp [trail, letters, good, test]
      | cons b v =>
        rw [link, List.drop_succ_cons, List.take_succ_cons, List.getLastD_cons, List.drop_succ_cons]
        exact ih b v
  intro z k a
  change (read ((emit z).drop 9)).2 ≤ 5 ↔ test a (z.1.reverse.drop k)
  have hc : (emit z).drop 9 = (trail false z.1.reverse).drop k := by
    have e : trail false z.1.reverse = z.1.foldl put [] := by
      simpa using (code false z.1.reverse).symm
    rw [e]
    have drop_carry (w : List ℕ) : (carry w).drop 8 = w.drop 8 := by
      cases w <;> rfl
    unfold emit k
    generalize z.2 = d
    match d with
    | 0 => rfl
    | 1 => exact drop_carry _
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | n+5 => rfl
  rw [hc]
  exact (debt_iff _ 5).trans (cut k false _)

-- Short header (one symbol) and long header (five symbols), respectively.
def H1 : Prop :=
    let pop := fun z : List Bool × ℕ =>
      (z.1.replace true false, if true ∈ z.1 then z.2 else z.2+1)
    let push := fun (z : List Bool × ℕ) (x : ℕ) =>
      let t := if x = 3 then pop z else z
      (decide (x = 1) :: t.1, t.2)
    let carry := fun w : List ℕ =>
      (if w.headD 0 = 3 then 1 else 2) :: w.tail
    let put := fun (w : List ℕ) (b : Bool) => if b then 3 :: carry w else 1 :: w
    let header := fun d : ℕ => match d with
      | 0 => [2] | 1 => [3] | 2 => [1]
      | 3 => [2,1,3,2,1] | 4 => [2,1,3,3,2] | _ => [2,1,3,1,1]
    let emit := fun z : List Bool × ℕ =>
      let w := z.1.foldl put []
      header z.2 ++ (if z.2 = 1 then carry w else w)
    let read := fun w : List ℕ => w.foldl push ([],0)
    let next := fun w : List ℕ => emit (read w)
    ∀ n : ℕ, let z := read (next^[n] [2,1,3,1,2,1,3,1,2])
    let a := (z.1.reverse.take 8).getLastD false
    z.2 < 3 → ∀ p : List Bool, p <+: z.1.reverse.drop 8 → p.getLastD a = true →
      p.length + 7 ≠ 3 * (((a::p).zip p).count (false,true)) + a.toNat

def H2 : Prop :=
    let pop := fun z : List Bool × ℕ =>
      (z.1.replace true false, if true ∈ z.1 then z.2 else z.2+1)
    let push := fun (z : List Bool × ℕ) (x : ℕ) =>
      let t := if x = 3 then pop z else z
      (decide (x = 1) :: t.1, t.2)
    let carry := fun w : List ℕ =>
      (if w.headD 0 = 3 then 1 else 2) :: w.tail
    let put := fun (w : List ℕ) (b : Bool) => if b then 3 :: carry w else 1 :: w
    let header := fun d : ℕ => match d with
      | 0 => [2] | 1 => [3] | 2 => [1]
      | 3 => [2,1,3,2,1] | 4 => [2,1,3,3,2] | _ => [2,1,3,1,1]
    let emit := fun z : List Bool × ℕ =>
      let w := z.1.foldl put []
      header z.2 ++ (if z.2 = 1 then carry w else w)
    let read := fun w : List ℕ => w.foldl push ([],0)
    let next := fun w : List ℕ => emit (read w)
    ∀ n : ℕ, let z := read (next^[n] [2,1,3,1,2,1,3,1,2])
    let a := (z.1.reverse.take 4).getLastD false
    3 ≤ z.2 → ∀ p : List Bool, p <+: z.1.reverse.drop 4 → p.getLastD a = true →
      p.length + 7 ≠ 3 * (((a::p).zip p).count (false,true)) + a.toNat

set_option maxHeartbeats 1300000 in
theorem exact_test : OMA.R_bb25_ca_2lb_R1.H2 ↔ H1 ∧ H2 := by
  let pop := fun z : List Bool × ℕ =>
    (z.1.replace true false, if true ∈ z.1 then z.2 else z.2+1)
  let push := fun (z : List Bool × ℕ) (x : ℕ) =>
    let t := if x = 3 then pop z else z
    (decide (x = 1) :: t.1, t.2)
  let carry := fun w : List ℕ =>
    (if w.headD 0 = 3 then 1 else 2) :: w.tail
  let put := fun (w : List ℕ) (b : Bool) => if b then 3 :: carry w else 1 :: w
  let header := fun d : ℕ => match d with
    | 0 => [2] | 1 => [3] | 2 => [1]
    | 3 => [2,1,3,2,1] | 4 => [2,1,3,3,2] | _ => [2,1,3,1,1]
  let emit := fun z : List Bool × ℕ =>
    let w := z.1.foldl put []
    header z.2 ++ (if z.2 = 1 then carry w else w)
  let read := fun w : List ℕ => w.foldl push ([],0)
  let next := fun w : List ℕ => emit (read w)
  let seed : List ℕ := [2,1,3,1,2,1,3,1,2]
  let z := fun n : ℕ => read (next^[n] seed)
  have link (n : ℕ) :
      (read ((next^[n+1] seed).drop 9)).2 ≤ 5 ↔
      (let k := if (z n).2 < 3 then 8 else 4
       let a := ((z n).1.reverse.take k).getLastD false
       ∀ p : List Bool, p <+: (z n).1.reverse.drop k → p.getLastD a = true →
         p.length + 7 ≠ 3 * (((a::p).zip p).count (false,true)) + a.toNat) := by
    rw [Function.iterate_succ_apply']
    exact binary_test (z n)
  constructor
  · intro h
    constructor
    · intro n
      dsimp only
      intro hk
      have t := (link n).mp (h (n+1))
      have ht : (z n).2 < 3 := hk
      rw [if_pos ht] at t
      exact t
    · intro n
      dsimp only
      intro hk
      have t := (link n).mp (h (n+1))
      have ht : ¬(z n).2 < 3 := Nat.not_lt.mpr hk
      rw [if_neg ht] at t
      exact t
  · rintro ⟨h₁,h₂⟩ n
    cases n with
    | zero => exact Nat.zero_le 5
    | succ n =>
      apply (link n).mpr
      by_cases hk : (z n).2 < 3
      · rw [if_pos hk]
        exact h₁ n hk
      · rw [if_neg hk]
        exact h₂ n (Nat.le_of_not_gt hk)

theorem main : H1 → H2 → OMA.R_bb25_ca_2lb_R1.H2 :=
  fun first second => exact_test.mpr ⟨first,second⟩

end OMA.R_bb25_ca_2lb_R1_H2_R1
