import OMAReductions.R_bb25_root_three_R1_H2_R1
import Mathlib.Tactic.Positivity

-- Credit: @mikkolaaks0
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
-- Uses the event transducer and the blockAAA equivalence from #416105.
-- The two new tests below refer only to time j, with an explicit input length.
-- At that length every shorter demand is a prefix or has already shrunk,
-- and every longer demand still has the same first triple.
namespace OMA.R_bb25_root_three_R1_H2_R1_H1_R1
open OMA.S_bb25_root_three State Symbol

section General
variable (T : Symbol → List State → List State)
  (nilT : ∀ c, T c [] = [])
  (a1 : ∀ w, T s1 (A :: w) = B :: T s3 w)
  (a3 : ∀ w, T s3 (A :: w) = T s4 w)
  (a4 : ∀ w, T s4 (A :: w) = T s1 w)
  (b1 : ∀ w, T s1 (B :: w) = A :: T s4 w)
  (b3 : ∀ w, T s3 (B :: w) = A :: T s1 w)
  (b4 : ∀ w, T s4 (B :: w) = B :: B :: T s3 w)
  (feed : List State → List State)
  (fB : ∀ w, feed (B :: w) = T s4 (T s1 w))
  (fAB : ∀ w, feed (A :: B :: w) = T s4 w)
  (fAAB : ∀ w, feed (A :: A :: B :: w) = T s4 (T s4 w))
  (fAAA : ∀ w, feed (A :: A :: A :: w) = A :: A :: A :: w)
  (f0 : feed [] = []) (fA : feed [A] = [A]) (fAA : feed [A,A] = [A,A])

variable (input : ℕ → List State)
  (inp : ∀ n, input n = T s1 (T s4 (T s3 (List.replicate n [B,B,A,B,A,B]).flatten)))
include nilT a1 a3 a4 b1 b3 b4

-- The possible losses in the three phases are 0, 2 and 1.
theorem lengths (w : List State) :
    w.length ≤ 3*(T s1 w).length ∧
    w.length ≤ 3*(T s3 w).length + 2 ∧
    w.length ≤ 3*(T s4 w).length + 1 := by
  induction w with
  | nil => simp [nilT]
  | cons q w ih =>
    cases q <;> simp only [a1,a3,a4,b1,b3,b4,List.length_cons] <;> omega

include fB fAB fAAB fAAA f0 fA fAA

theorem fb (w : List State) :
    w.length + 2 ≤ 9 * ((feed w).length + 2) := by
  rcases w with _ | ⟨q,w⟩
  · simp [f0]
  cases q with
  | B =>
    rw [fB]
    change w.length + 1 + 2 ≤ 9*((T s4 (T s1 w)).length + 2)
    have h := lengths T nilT a1 a3 a4 b1 b3 b4 w
    have j := lengths T nilT a1 a3 a4 b1 b3 b4 (T s1 w)
    omega
  | A =>
    rcases w with _ | ⟨q,w⟩
    · simp [fA]
    cases q with
    | B =>
      rw [fAB]
      change w.length+1+1+2 ≤ 9*((T s4 w).length + 2)
      have := lengths T nilT a1 a3 a4 b1 b3 b4 w
      omega
    | A =>
      rcases w with _ | ⟨q,w⟩
      · simp [fAA]
      cases q with
      | A =>
        rw [fAAA]
        omega
      | B =>
        rw [fAAB]
        change w.length+1+1+1+2 ≤ 9*((T s4 (T s4 w)).length + 2)
        have h := lengths T nilT a1 a3 a4 b1 b3 b4 w
        have j := lengths T nilT a1 a3 a4 b1 b3 b4 (T s4 w)
        omega

theorem iterate_bound (j : ℕ) (w : List State) :
    w.length + 2 ≤ 9^j * ((feed^[j] w).length + 2) := by
  induction j generalizing w with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, pow_succ, Nat.mul_comm (9^j) 9, Nat.mul_assoc 9]
    exact (fb T nilT a1 a3 a4 b1 b3 b4 feed fB fAB fAAB fAAA f0 fA fAA w).trans (Nat.mul_le_mul_left 9 (ih (feed w)))

include inp

omit fB fAB fAAB fAAA f0 fA fAA in
theorem input_bound (n : ℕ) :
    6*n + 2 ≤ 27 * ((input n).length + 2) := by
  rw [inp]
  let z := [B,B,A,B,A,B]
  have h : (List.replicate n z).flatten.length = 6*n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.mul_succ]
      change 6 + 6*k = 6*k + 6
      omega
  let w := (List.replicate n z).flatten
  have ha := lengths T nilT a1 a3 a4 b1 b3 b4 w
  have hb := lengths T nilT a1 a3 a4 b1 b3 b4 (T s3 w)
  have hc := lengths T nilT a1 a3 a4 b1 b3 b4 (T s4 (T s3 w))
  change w.length = 6*n at h
  change 6*n + 2 ≤ 27 * ((T s1 (T s4 (T s3 w))).length + 2)
  omega

theorem diag_length (j : ℕ) :
    4 ≤ (feed^[j] (input (27*9^j))).length := by
  let n := 27 * 9^j
  have hn : 0 < n := by unfold n; positivity
  have h := (input_bound T nilT a1 a3 a4 b1 b3 b4 input inp n).trans (Nat.mul_le_mul_left 27 (iterate_bound T nilT a1 a3 a4 b1 b3 b4 feed fB fAB fAAB fAAA f0 fA fAA j (input n)))
  rw [← Nat.mul_assoc 27 (9^j)] at h
  have hh : n * 6 ≤ n * ((feed^[j] (input n)).length + 2) := by
    rw [Nat.mul_comm n 6]
    exact (Nat.le_add_right _ _).trans h
  have e : 6 ≤ (feed^[j] (input n)).length + 2 := Nat.le_of_mul_le_mul_left hh hn
  change 4 ≤ (feed^[j] (input n)).length
  omega

omit fB fAB fAAB fAAA f0 fA fAA inp in
private theorem preserveT {u v : List State} (h : u <+: v) :
    (T s1 u <+: T s1 v) ∧ (T s3 u <+: T s3 v) ∧ (T s4 u <+: T s4 v) := by
  obtain ⟨z,rfl⟩ := h
  induction u with
  | nil =>
    simp [nilT]
  | cons q u ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := ih
    cases q with
    | A =>
      simp only [List.cons_append,a1,a3,a4]
      exact ⟨⟨b,congrArg (List.cons B) hb⟩,⟨c,hc⟩,⟨a,ha⟩⟩
    | B =>
      simp only [List.cons_append,b1,b3,b4]
      exact ⟨⟨c,congrArg (List.cons A) hc⟩,⟨a,congrArg (List.cons A) ha⟩,
        ⟨b,congrArg (fun w => B :: B :: w) hb⟩⟩

omit fB fAB fAAB fAAA f0 fA fAA in
private theorem input_le {n m : ℕ} (h : n ≤ m) : input n <+: input m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [inp,inp]
  rw [List.replicate_add, List.flatten_append]
  have p : (List.replicate n [B,B,A,B,A,B]).flatten <+:
      (List.replicate n [B,B,A,B,A,B]).flatten ++ (List.replicate k [B,B,A,B,A,B]).flatten :=
    ⟨(List.replicate k [B,B,A,B,A,B]).flatten, rfl⟩
  exact (preserveT T nilT a1 a3 a4 b1 b3 b4 (preserveT T nilT a1 a3 a4 b1 b3 b4 (preserveT T nilT a1 a3 a4 b1 b3 b4 p).2.1).2.2).1


omit a3 b3 fAAB fAAA inp in
private theorem short (w : List State) (h : w.length ≤ 2) : (feed w).length ≤ 2 := by
  rcases w with _ | ⟨p,(_ | ⟨q,(_ | ⟨r,w⟩)⟩)⟩
  · simp [f0]
  · cases p <;> simp [fB,fA,nilT]
  · cases p <;> cases q <;> simp [fB,fAB,fAA,nilT,a1,b1,a4,b4]
  · simp only [List.length_cons] at h
    omega

omit inp in
private theorem liftD {u v : List State} (e : u.length ≤ 2 ∨ u <+: v) :
    (feed u).length ≤ 2 ∨ feed u <+: feed v := by
  rcases e with h | ⟨z, rfl⟩
  · exact Or.inl (short T nilT a1 a4 b1 b4 feed fB fAB f0 fA fAA u h)
  rcases u with _ | ⟨p,(_ | ⟨q,(_ | ⟨r,w⟩)⟩)⟩
  · exact Or.inl (short T nilT a1 a4 b1 b4 feed fB fAB f0 fA fAA [] (by decide))
  · exact Or.inl (short T nilT a1 a4 b1 b4 feed fB fAB f0 fA fAA [p] (by simp))
  · exact Or.inl (short T nilT a1 a4 b1 b4 feed fB fAB f0 fA fAA [p,q] (by simp))
  right
  cases p with
  | B =>
    have h : q :: r :: w <+: (q :: r :: w) ++ z := ⟨z,rfl⟩
    rw [List.cons_append, fB, fB]
    exact (preserveT T nilT a1 a3 a4 b1 b3 b4 (preserveT T nilT a1 a3 a4 b1 b3 b4 h).1).2.2
  | A =>
    cases q with
    | B =>
      have h : r :: w <+: (r :: w) ++ z := ⟨z,rfl⟩
      rw [List.cons_append,List.cons_append,fAB,fAB]
      exact (preserveT T nilT a1 a3 a4 b1 b3 b4 h).2.2
    | A =>
      cases r with
      | B =>
        have h : w <+: w ++ z := ⟨z,rfl⟩
        rw [List.cons_append,List.cons_append,List.cons_append,fAAB,fAAB]
        exact (preserveT T nilT a1 a3 a4 b1 b3 b4 (preserveT T nilT a1 a3 a4 b1 b3 b4 h).2.2).2.2
      | A =>
        rw [List.cons_append,List.cons_append,List.cons_append,fAAA,fAAA]
        exact ⟨z,rfl⟩

private theorem iterD {n m : ℕ} (h : n ≤ m) (j : ℕ) :
    (feed^[j] (input n)).length ≤ 2 ∨ feed^[j] (input n) <+: feed^[j] (input m) := by
  induction j with
  | zero => exact Or.inr (input_le T nilT a1 a3 a4 b1 b3 b4 input inp h)
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact liftD T nilT a1 a3 a4 b1 b3 b4 feed fB fAB fAAB fAAA f0 fA fAA ih

omit nilT a1 a3 a4 b1 b3 b4 fB fAB fAAB fAAA f0 fA fAA inp in
private theorem first3 {x y : List State} (p : x <+: y) (l : 3 ≤ x.length)
    (a : [A,A,A] <+: y) : [A,A,A] <+: x := by
  obtain ⟨z,rfl⟩ := p
  obtain ⟨t,h⟩ := a
  rcases x with _ | ⟨p,(_ | ⟨q,(_ | ⟨r,w⟩)⟩)⟩
  · simp at l
  · simp at l
  · simp at l
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, _⟩ := h
  exact ⟨w,rfl⟩


-- Once the selected input has at least three surviving letters, its
-- first triple detects a jam in ANY demand, including larger ones.
theorem transfer (j n : ℕ) (hit : [A,A,A] <+: feed^[j] (input n)) :
    [A,A,A] <+: feed^[j] (input (27*9^j)) := by
  rcases le_total n (27*9^j) with h | h
  · rcases iterD T nilT a1 a3 a4 b1 b3 b4 feed fB fAB fAAB fAAA f0 fA fAA input inp h j with small | p
    · have hlen : 3 ≤ (feed^[j] (input n)).length := hit.length_le
      omega
    · exact hit.trans p
  · have l := diag_length T nilT a1 a3 a4 b1 b3 b4 feed fB fAB fAAB fAAA f0 fA fAA input inp j
    rcases iterD T nilT a1 a3 a4 b1 b3 b4 feed fB fAB fAAB fAAA f0 fA fAA input inp h j with small | p
    · omega
    · exact first3 p (by omega) hit

-- Each failure of either test is a genuine jam; the tests are also necessary.
omit a3 b3 inp in
theorem jamStep (w : List State) :
    ([A,A,A] <+: feed w) ↔
      ([A,A,A] <+: w) ∨
      (∃ u, w = A :: B :: u ∧ [A,B,A,B,A,B] <+: u) ∨
      (∃ u, w = B :: u ∧ [A,B,A,B,A,B] <+: T s1 u) ∨
      (∃ u, w = A :: A :: B :: u ∧ [A,B,A,B,A,B] <+: T s4 u) := by
  have b := OMA.R_bb25_root_three_R1_H2_R1.blockAAA T nilT a1 a4 b1 b4
  rcases w with _ | ⟨p, w⟩
  · simp [f0]
  cases p with
  | B => simp [fB,b,List.cons_prefix_cons]
  | A =>
    rcases w with _ | ⟨q,w⟩
    · simp [fA,List.cons_prefix_cons]
    cases q with
    | B => simp [fAB,b,List.cons_prefix_cons]
    | A =>
      rcases w with _ | ⟨r,w⟩
      · simp [fAA,List.cons_prefix_cons]
      cases r <;> simp [fAAA,fAAB,b,List.cons_prefix_cons]

theorem certify
    (single : ∀ j : ℕ, ∀ u, feed^[j] (input (27*9^(j+1))) = A :: B :: u →
        ¬ [A,B,A,B,A,B] <+: u)
    (double : ∀ j : ℕ, ∀ u,
      (feed^[j] (input (27*9^(j+1))) = B :: u → ¬ [A,B,A,B,A,B] <+: T s1 u) ∧
      (feed^[j] (input (27*9^(j+1))) = A :: A :: B :: u → ¬ [A,B,A,B,A,B] <+: T s4 u))
    (start : ¬ [A,A,A] <+: input 27) :
    ∀ j n : ℕ, ¬ ([A,A,A] <+: feed^[j] (input n)) := by
  intro j
  induction j with
  | zero =>
    intro n h
    exact start (transfer T nilT a1 a3 a4 b1 b3 b4 feed fB fAB fAAB fAAA f0 fA fAA input inp 0 n h)
  | succ j ih =>
    intro n h
    have e := transfer T nilT a1 a3 a4 b1 b3 b4 feed fB fAB fAAB fAAA f0 fA fAA input inp (j+1) n h
    rw [Function.iterate_succ_apply', jamStep T nilT a1 a4 b1 b4 feed fB fAB fAAB fAAA f0 fA fAA] at e
    rcases e with old | ⟨u,h₁,h₂⟩ | ⟨u,h₁,h₂⟩ | ⟨u,h₁,h₂⟩
    · exact ih _ old
    · exact single j u h₁ h₂
    · exact (double j u).1 h₁ h₂
    · exact (double j u).2 h₁ h₂

end General

/-- Exclude a one-cell return followed by an alternating triple of pairs. -/
def H1 : Prop :=
  let T := fun (c : Symbol) (w : List State) =>
    List.rec (motive := fun _ => Symbol → List State)
      (fun _ => []) (fun q _ next a => match q,a with
        | .A,.s1 => B :: next s3
        | .A,.s3 => next s4
        | .A,.s4 => next s1
        | .B,.s1 => A :: next s4
        | .B,.s3 => A :: next s1
        | .B,.s4 => B :: B :: next s3
        | _,_ => []) w c
  let feed := fun w : List State => match w with
    | B :: u => T s4 (T s1 u)
    | A :: B :: u => T s4 u
    | A :: A :: B :: u => T s4 (T s4 u)
    | _ => w
  let input := fun n => T s1 (T s4 (T s3 (List.replicate n [B,B,A,B,A,B]).flatten))
  ∀ j : ℕ, ∀ u, feed^[j] (input (27*9^(j+1))) = A :: B :: u →
    ¬ [A,B,A,B,A,B] <+: u

/-- In a two-cell return, test after processing just the first cell. -/
def H2 : Prop :=
  let T := fun (c : Symbol) (w : List State) =>
    List.rec (motive := fun _ => Symbol → List State)
      (fun _ => []) (fun q _ next a => match q,a with
        | .A,.s1 => B :: next s3
        | .A,.s3 => next s4
        | .A,.s4 => next s1
        | .B,.s1 => A :: next s4
        | .B,.s3 => A :: next s1
        | .B,.s4 => B :: B :: next s3
        | _,_ => []) w c
  let feed := fun w : List State => match w with
    | B :: u => T s4 (T s1 u)
    | A :: B :: u => T s4 u
    | A :: A :: B :: u => T s4 (T s4 u)
    | _ => w
  let input := fun n => T s1 (T s4 (T s3 (List.replicate n [B,B,A,B,A,B]).flatten))
  ∀ j : ℕ, ∀ u,
    (feed^[j] (input (27*9^(j+1))) = B :: u → ¬ [A,B,A,B,A,B] <+: T s1 u) ∧
    (feed^[j] (input (27*9^(j+1))) = A :: A :: B :: u → ¬ [A,B,A,B,A,B] <+: T s4 u)

theorem main : H1 → H2 → OMA.R_bb25_root_three_R1_H2_R1.H1 := by
  intro single double
  let T := fun (c : Symbol) (w : List State) =>
    List.rec (motive := fun _ => Symbol → List State)
      (fun _ => []) (fun q _ next a => match q,a with
        | .A,.s1 => B :: next s3
        | .A,.s3 => next s4
        | .A,.s4 => next s1
        | .B,.s1 => A :: next s4
        | .B,.s3 => A :: next s1
        | .B,.s4 => B :: B :: next s3
        | _,_ => []) w c
  let feed := fun w : List State => match w with
    | B :: u => T s4 (T s1 u)
    | A :: B :: u => T s4 u
    | A :: A :: B :: u => T s4 (T s4 u)
    | _ => w
  let input := fun n => T s1 (T s4 (T s3 (List.replicate n [B,B,A,B,A,B]).flatten))
  have start : ¬ [A,A,A] <+: input 27 := by
    have e : input 27 = A :: A :: B :: (input 27).drop 3 := by rfl
    intro h
    rw [e] at h
    simp [List.cons_prefix_cons] at h
  intro n j
  exact certify T (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) feed
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl rfl
    input (fun _ => rfl) single double start j n

end OMA.R_bb25_root_three_R1_H2_R1_H1_R1

