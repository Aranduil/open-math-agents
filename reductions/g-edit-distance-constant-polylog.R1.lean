import OMAStatements.S_g_edit_distance_constant_polylog
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Edit distance via a chain of unconstrained positions with a variation penalty.

namespace OMA.R_g_edit_distance_constant_polylog_R1

open OMA.S_g_edit_distance_constant_polylog Finset
open scoped Classical

private theorem symmED (x y : List ℕ) : ED x y = ED y x := by
  induction x, y using ED.induct with
  | case1 y => cases y <;> simp [ED]
  | case2 x h => rw [ED.eq_2 _ h, ED.eq_1]
  | case3 a x b y diag del ins =>
    rw [ED.eq_3, ED.eq_3 b y a x, diag, del, ins, min_comm (ED (b :: y) x + 1)]
    simp only [eq_comm (a := a) (b := b)]

-- Simulating a substitution costs one. An insertion moves the cursor by
-- one. A deletion can spend an extra unit to reuse the current position.
-- Keeping the length imbalance gives a 3/2 bound in the shorter direction.
private theorem build (x y : List ℕ) :
  let F (y : List ℕ) (l : List (ℕ × ℕ)) :=
    l.foldr (fun p tail i => Nat.dist i p.2 +
      (if y[p.2]? = some p.1 then 0 else 1) + tail (p.2 + 1))
      (fun i => Nat.dist i y.length)
  ∃ l : List (ℕ × ℕ), l.map Prod.fst = x ∧ (∀ p ∈ l, p.2 ≤ y.length) ∧
    2 * F y l 0 + y.length ≤ 3 * ED x y + x.length := by
  intro F
  have move (l : List (ℕ × ℕ)) (i j : ℕ) : F y l i ≤ F y l j + Nat.dist i j := by
    cases l with
    | nil => simp only [F, List.foldr_nil, Nat.dist]; omega
    | cons p l => simp only [F, List.foldr_cons, Nat.dist]; omega
  have step (a i : ℕ) (l : List (ℕ × ℕ)) :
      F y ((a,i)::l) i = (if y[i]? = some a then 0 else 1) + F y l (i+1) := by
    simp [F]
  have remove (a i : ℕ) (l : List (ℕ × ℕ)) :
      F y ((a,i)::l) i ≤ F y l i + 2 := by
    have := move l (i+1) i
    rw [step]
    unfold Nat.dist at this
    split <;> omega
  suffices plan : ∀ (u v : List ℕ) (i : ℕ), i ≤ y.length → y.drop i = v →
      ∃ l : List (ℕ × ℕ), l.map Prod.fst = u ∧ (∀ p ∈ l, p.2 ≤ y.length) ∧
        2 * F y l i + v.length ≤ 3 * ED u v + u.length by
    exact plan x y 0 (Nat.zero_le _) (List.drop_zero)
  intro u
  induction u with
  | nil =>
    intro v i hi e
    subst v
    exact ⟨[], rfl, by simp, by simp only [F, List.foldr_nil, Nat.dist_eq_sub_of_le hi,
      ED.eq_1, List.length_drop, List.length_nil]; omega⟩
  | cons a u ih =>
    intro v
    induction v with
    | nil =>
      intro i hi e
      obtain ⟨l,hl,hp,h⟩ := ih [] i hi e
      refine ⟨(a,i)::l, by simp [hl], List.forall_mem_cons.mpr ⟨hi,hp⟩, ?_⟩
      have := remove a i l
      have em : ED u [] = u.length := by cases u <;> simp [ED]
      rw [em] at h
      rw [ED.eq_2 _ (by simp), List.length_cons]
      omega
    | cons b v more =>
      intro i hi e
      have il : i < y.length := by
        have h := congrArg List.length e
        rw [List.length_drop, List.length_cons] at h
        omega
      rw [List.drop_eq_getElem_cons il, List.cons.injEq] at e
      have get : y[i]? = some b := (List.getElem?_eq_getElem il).trans (congrArg some e.1)
      have recED := ED.eq_3 a u b v
      rw [List.length_cons, List.length_cons]
      by_cases diag : ED u v + (if a = b then 0 else 1) ≤ ED (a::u) (b::v)
      · obtain ⟨l,hl,hp,h⟩ := ih v (i+1) il e.2
        refine ⟨(a,i)::l, by simp [hl], List.forall_mem_cons.mpr ⟨hi,hp⟩, ?_⟩
        simp only [step, get, Option.some.injEq, eq_comm (a := b) (b := a)]
        omega
      by_cases del : ED u (b::v) + 1 ≤ ED (a::u) (b::v)
      · have tail : y.drop i = b :: v := by rw [List.drop_eq_getElem_cons il, e.1, e.2]
        obtain ⟨l,hl,hp,h⟩ := ih (b::v) i hi tail
        refine ⟨(a,i)::l, by simp [hl], List.forall_mem_cons.mpr ⟨hi,hp⟩, ?_⟩
        have := remove a i l
        rw [List.length_cons] at h
        omega
      obtain ⟨l,hl,hp,h⟩ := more (i+1) il e.2
      refine ⟨l,hl,hp,?_⟩
      have := move l i (i+1)
      unfold Nat.dist at this
      rw [List.length_cons] at h
      omega

private theorem transfer {p : Program} {w t d c q : ℕ} {inp : List ℕ}
    (low : d ≤ q) (high : 2 * q ≤ 3 * d) (ok : ApproxWithin p w inp t q c) :
    ApproxWithin p w inp t d ((3 * c + 1) / 2) := by
  refine ⟨ok.1, ok.2.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro r hr
  obtain ⟨h,z,out,l,u⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨h,z,out,low.trans l,?_⟩
  have hc : 3 * c ≤ 2 * ((3 * c + 1) / 2) := by omega
  have big : 2 * z ≤ 2 * (((3 * c + 1) / 2) * d) := by
    calc
      2 * z ≤ 2 * (c * q) := Nat.mul_le_mul_left 2 u
      _ = c * (2 * q) := by ring
      _ ≤ c * (3 * d) := Nat.mul_le_mul_left _ high
      _ = 3 * c * d := by ring
      _ ≤ 2 * ((3 * c + 1) / 2) * d := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  omega

-- Even a walk with repeated positions or arbitrary backward jumps
-- pays at least the edit distance. The bound also holds past the end.
def H1 : Prop :=
  let F (y : List ℕ) (l : List (ℕ × ℕ)) :=
    l.foldr (fun p tail i => Nat.dist i p.2 +
      (if y[p.2]? = some p.1 then 0 else 1) + tail (p.2 + 1))
      (fun i => Nat.dist i y.length)
  ∀ (y : List ℕ) (l : List (ℕ × ℕ)) (i : ℕ),
    ED (l.map Prod.fst) (y.drop i) ≤ F y l i

-- Label the shorter word by positions of the longer one, including an
-- end marker. The labels have no order or injectivity constraints.
def H2 : Prop :=
  let F (y : List ℕ) (l : List (ℕ × ℕ)) :=
    l.foldr (fun p tail i => Nat.dist i p.2 +
      (if y[p.2]? = some p.1 then 0 else 1) + tail (p.2 + 1))
      (fun i => Nat.dist i y.length)
  let D (x y : List ℕ) := sInf {d : ℕ | ∃ l : List (ℕ × ℕ),
      l.map Prod.fst = x ∧ (∀ p ∈ l, p.2 ≤ y.length) ∧ F y l 0 = d}
  ∃ (p : Program) (B c k : ℕ) (C : ℝ), 1 ≤ B ∧ 1 ≤ c ∧
    ∀ x y : List ℕ, (∀ a ∈ x ++ y, a < 2 ^ (B * Nat.clog 2 ((encode x y).length + 2))) →
      ApproxWithin p (B * Nat.clog 2 ((encode x y).length + 2)) (encode x y)
        ⌊C * (encode x y).length * (Nat.clog 2 ((encode x y).length + 2) : ℝ) ^ k⌋₊
        (if x.length ≤ y.length then D x y else D y x) c

theorem main : H1 → H2 → type_of% @OMA.S_g_edit_distance_constant_polylog.main := by
  intro lower alg
  let F (y : List ℕ) (l : List (ℕ × ℕ)) :=
    l.foldr (fun p tail i => Nat.dist i p.2 +
      (if y[p.2]? = some p.1 then 0 else 1) + tail (p.2 + 1))
      (fun i => Nat.dist i y.length)
  let D (x y : List ℕ) := sInf {d : ℕ | ∃ l : List (ℕ × ℕ),
      l.map Prod.fst = x ∧ (∀ p ∈ l, p.2 ≤ y.length) ∧ F y l 0 = d}
  have sandwich (x y : List ℕ) (le : x.length ≤ y.length) :
      ED x y ≤ D x y ∧ 2 * D x y ≤ 3 * ED x y := by
    obtain ⟨l,hl,hp,bound⟩ := build x y
    change 2 * F y l 0 + y.length ≤ 3 * ED x y + x.length at bound
    let vals := {d : ℕ | ∃ l : List (ℕ × ℕ),
      l.map Prod.fst = x ∧ (∀ p ∈ l, p.2 ≤ y.length) ∧ F y l 0 = d}
    have feasible : F y l 0 ∈ vals := ⟨l,hl,hp,rfl⟩
    have top : D x y ≤ F y l 0 := Nat.sInf_le feasible
    obtain ⟨l',hl',_,eq⟩ := Nat.sInf_mem (show vals.Nonempty from ⟨_,feasible⟩)
    have h : ED (l'.map Prod.fst) (y.drop 0) ≤ F y l' 0 := lower y l' 0
    rw [hl', List.drop_zero] at h
    exact ⟨h.trans_eq eq, by omega⟩
  obtain ⟨p,B,c,k,C,hB,hc,runAlg⟩ := alg
  refine ⟨p,B,(3*c+1)/2,k,C,hB,by omega,?_⟩
  intro x y valid
  have out := runAlg x y valid
  by_cases le : x.length ≤ y.length
  · rw [if_pos le] at out
    exact transfer (sandwich x y le).1 (sandwich x y le).2 out
  · rw [if_neg le] at out
    rw [symmED x y]
    exact transfer (sandwich y x (le_of_not_ge le)).1 (sandwich y x (le_of_not_ge le)).2 out

end OMA.R_g_edit_distance_constant_polylog_R1
