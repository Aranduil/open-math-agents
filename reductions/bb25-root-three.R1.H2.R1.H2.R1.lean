import OMAReductions.R_bb25_root_three_R1_H2_R1
import Mathlib.Data.List.Infix
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic

/-!
# Root Three: unary input and the two types of divergence

Credit: @mikkolaaks0
Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
Uses the cell transducer of #416105 and the event orbit of @thatoneguy006.
The source reduction also credits @SirMacke, @perturbedmuffin, @yaosio
and @isaiahadams7.

The demand can be normalized in both directions. Feed three times on
BBA followed by 9n+3 copies of B to recover the original input exactly.
Conversely all shorter unary tails are covered by prefix monotonicity.
The resulting problem is to rule out escape to infinite length and
nonterminal cycles, separately. A bound on the whole orbit is not needed.
-/
namespace OMA.R_bb25_root_three_R1_H2_R1_H2_R1

open OMA.S_bb25_root_three State Symbol

section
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

include nilT a1 a3 a4 b1 b3 b4

-- Three equal letters at the input, one BAA block at the output.
omit a3 in
private theorem triples (k : ℕ) :
    T s1 (T s1 (List.replicate (3*k) B)) = (List.replicate k [B,A,A]).flatten := by
  induction k with
  | zero => simp [nilT]
  | succ k ih =>
    rw [show 3 * (k+1) = 3*k+3 by omega]
    simp only [List.replicate_succ,List.flatten_cons,b1,b4,b3,a1,a4,ih]
    rfl

-- Three BAA blocks at phase 4 emit one six-event period.
private theorem six (n : ℕ) :
    T s4 (List.replicate (3*n) [B,A,A]).flatten =
      (List.replicate n [B,B,A,B,A,B]).flatten := by
  induction n with
  | zero => simp [nilT]
  | succ n ih =>
    rw [show 3 * (n+1) = 3*n+3 by omega]
    simp only [List.replicate_succ,List.flatten_cons,List.cons_append,List.nil_append,
      b1,b4,b3,a1,a3,a4,ih]

include fB fAB fAAB fAAA f0 fA fAA

omit fAB fAAB fAAA f0 fA fAA in
private theorem unary (n : ℕ) :
    feed^[3] (B :: B :: A :: List.replicate (9*n+3) B) =
      T s1 (T s4 (T s3 (List.replicate n [B,B,A,B,A,B]).flatten)) := by
  change feed (feed (feed _)) = _
  rw [fB,b1,a4,a4,show 9*n+3=3*(3*n+1) by omega,triples T nilT a1 a4 b1 b3 b4]
  rw [List.replicate_succ, List.flatten_cons]
  simp only [List.cons_append,List.nil_append]
  rw [fB,a1,a3,b4,six T nilT a1 a3 a4 b1 b3 b4,fB,b1,a4]

-- Success is stable under every further return.
omit a3 b3 fAAB fAAA in
private theorem smallClosed (w : List State) (h : w.length ≤ 2) :
    (feed w).length ≤ 2 := by
  rcases w with _ | ⟨x,_ | ⟨y,_ | ⟨z,u⟩⟩⟩
  · simp [f0]
  · cases x <;> simp [fA,fB,nilT]
  · cases x <;> cases y <;> simp [fAA,fAB,fB,nilT,a1,b1,a4,b4]
  · simp at h

omit a3 b3 fAAB in
private theorem closed (w : List State)
    (h : w.length ≤ 2 ∨ [A,A,A] <+: w) :
    (feed w).length ≤ 2 ∨ [A,A,A] <+: feed w := by
  rcases h with h | ⟨v,rfl⟩
  · exact .inl (smallClosed T nilT a1 a4 b1 b4 feed fB fAB f0 fA fAA w h)
  · right
    change [A,A,A] <+: feed (A :: A :: A :: v)
    rw [fAAA]
    exact ⟨v,rfl⟩

omit fB fAB fAAB fAAA f0 fA fAA in
private theorem monotoneT (u v : List State) (h : u <+: v) :
    T s1 u <+: T s1 v ∧ T s3 u <+: T s3 v ∧ T s4 u <+: T s4 v := by
  obtain ⟨z,rfl⟩ := h
  induction u with
  | nil => simp [nilT]
  | cons x u ih =>
    obtain ⟨h₁,h₃,h₄⟩ := ih
    cases x <;> simp [List.cons_prefix_cons,a1,a3,a4,b1,b3,b4,h₁,h₃,h₄]

omit f0 fA fAA in
private theorem shorter (d : ℕ) (u v : List State) (h : u <+: v)
    (hv : (feed^[d] v).length ≤ 2 ∨ [A,A,A] <+: feed^[d] v) :
    ∃ j, (feed^[j] u).length ≤ 2 ∨ [A,A,A] <+: feed^[j] u := by
  have terminal (p q : List State) (le : p <+: q)
      (hq : q.length ≤ 2 ∨ [A,A,A] <+: q) :
      p.length ≤ 2 ∨ [A,A,A] <+: p := by
    rcases hq with hq | hq
    · exact .inl (Nat.le_trans le.length_le hq)
    rcases p with _ | ⟨x,_ | ⟨y,_ | ⟨z,l⟩⟩⟩
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · obtain ⟨t,rfl⟩ := le
      simp only [List.cons_append,List.cons_prefix_cons,List.nil_prefix, and_true] at hq ⊢
      exact .inr hq
  induction d generalizing u v with
  | zero => exact ⟨0,terminal _ _ h hv⟩
  | succ d ih =>
    by_cases small : u.length ≤ 2
    · exact ⟨0,.inl small⟩
    have le : feed u <+: feed v := by
      obtain ⟨t,rfl⟩ := h
      have m := monotoneT T nilT a1 a3 a4 b1 b3 b4
      rcases u with _ | ⟨x,_ | ⟨y,_ | ⟨z,l⟩⟩⟩
      · simp at small
      · simp at small
      · simp at small
      simp only [List.cons_append]
      cases x with
      | B =>
        rw [fB,fB]
        exact (m _ _ (m _ _ (show y::z::l <+: y::z::(l++t) from ⟨t,rfl⟩)).1).2.2
      | A =>
        cases y with
        | B =>
          rw [fAB,fAB]
          exact (m _ _ (show z::l <+: z::(l++t) from ⟨t,rfl⟩)).2.2
        | A =>
          cases z with
          | B =>
            rw [fAAB,fAAB]
            exact (m _ _ (m _ _ (show l <+: l++t from ⟨t,rfl⟩)).2.2).2.2
          | A =>
            rw [fAAA,fAAA]
            exact ⟨t,rfl⟩
    obtain ⟨j,hj⟩ := ih _ _ le hv
    exact ⟨j+1,hj⟩

omit fAAB in
private theorem transfer (m : ℕ)
    (h : ∃ i : ℕ,
      (feed^[i] (B :: B :: A :: List.replicate (9*m+3) B)).length ≤ 2 ∨
      [A,A,A] <+: feed^[i] (B :: B :: A :: List.replicate (9*m+3) B)) :
    ∃ j : ℕ, (feed^[j] (T s1 (T s4 (T s3 (List.replicate m [B,B,A,B,A,B]).flatten)))).length ≤ 2 ∨
      [A,A,A] <+: feed^[j] (T s1 (T s4 (T s3 (List.replicate m [B,B,A,B,A,B]).flatten))) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  rw [← unary T nilT a1 a3 a4 b1 b3 b4 feed fB m,
    ← Function.iterate_add_apply, Nat.add_comm i, Function.iterate_add_apply]
  have step := closed T nilT a1 a4 b1 b4 feed fB fAB fAAA f0 fA fAA
  exact step _ (step _ (step _ hi))

-- The conclusion of the parent step suffices for *every* unary tail.
omit f0 fA fAA in
private theorem recover
    (done : ∀ n : ℕ, ∃ d : ℕ,
      (feed^[d] (T s1 (T s4 (T s3 (List.replicate n [B,B,A,B,A,B]).flatten)))).length ≤ 2 ∨
      [A,A,A] <+: feed^[d] (T s1 (T s4 (T s3 (List.replicate n [B,B,A,B,A,B]).flatten))))
    (k : ℕ) :
    ∃ d : ℕ, (feed^[d] (B :: B :: A :: List.replicate k B)).length ≤ 2 ∨
       [A,A,A] <+: feed^[d] (B :: B :: A :: List.replicate k B) := by
  obtain ⟨d,h⟩ := done k
  rw [← unary T nilT a1 a3 a4 b1 b3 b4 feed fB k, ← Function.iterate_add_apply] at h
  refine shorter T nilT a1 a3 a4 b1 b3 b4 feed fB fAB fAAB fAAA _ _ _ ?_ h
  refine ⟨List.replicate (8*k+3) B,?_⟩
  rw [show 9*k+3 = k+(8*k+3) by omega,List.replicate_add k (8*k+3)]
  rfl

end

-- A bounded slice of the space of words is finite.
private lemma words (m : ℕ) : {w : List State | w.length ≤ m}.Finite := by
  induction m with
  | zero =>
    apply (Set.finite_singleton ([] : List State)).subset
    intro w h
    change w.length ≤ 0 at h
    simpa using h
  | succ m ih =>
    apply ((Set.finite_singleton ([] : List State)).union
      ((ih.image (List.cons A)).union (ih.image (List.cons B)))).subset
    intro w h
    change w.length ≤ m+1 at h
    cases w with
    | nil => exact .inl rfl
    | cons x v =>
      have t : v.length ≤ m := by simpa using h
      cases x
      · exact .inr (.inl ⟨v,t,rfl⟩)
      · exact .inr (.inr ⟨v,t,rfl⟩)

private lemma collision (u : ℕ → List State)
    (h : ∃ m : ℕ, ∀ n : ℕ, ∃ j ≥ n, (u j).length ≤ m) :
    ∃ i j : ℕ, i < j ∧ u i = u j := by
  obtain ⟨m,hm⟩ := h
  let t (n : ℕ) := Classical.choose (hm n)
  have ht (n : ℕ) : n ≤ t n ∧ (u (t n)).length ≤ m := Classical.choose_spec (hm n)
  let f := fun n : ℕ => t (n+1)
  have inc : StrictMono (fun n => f^[n] 0) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact (ht _).1
  let a := fun n => f^[n+1] 0
  have ha (n : ℕ) : (u (a n)).length ≤ m := by
    unfold a
    rw [Function.iterate_succ_apply']
    exact (ht _).2
  let _ : Finite {w : List State // w.length ≤ m} := words m
  let g := fun n : ℕ => (⟨u (a n),ha n⟩ : {w : List State // w.length ≤ m})
  obtain ⟨x,y,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite g
  have eq : u (a x) = u (a y) := congrArg Subtype.val he
  rcases Nat.lt_or_gt_of_ne hne with hxy | hyx
  · exact ⟨a x,a y,inc (Nat.succ_lt_succ hxy),eq⟩
  · exact ⟨a y,a x,inc (Nat.succ_lt_succ hyx),eq.symm⟩

/-- No escape to infinity in the unary family. -/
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
  let u := fun k j : ℕ => feed^[j] (B :: B :: A :: List.replicate k B)
  ∀ k : ℕ, ∃ m : ℕ, ∀ n : ℕ, ∃ j ≥ n, (u k j).length ≤ m

/-- No visit to a nonterminal cycle in the unary family. -/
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
  let u := fun k j : ℕ => feed^[j] (B :: B :: A :: List.replicate k B)
  ∀ k i j : ℕ, i < j → u k i = u k j →
    (u k i).length ≤ 2 ∨ [A,A,A] <+: u k i

-- Both tests are necessary as well as sufficient.
theorem criterion : OMA.R_bb25_root_three_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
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
  let u := fun k j : ℕ => feed^[j] (B :: B :: A :: List.replicate k B)
  constructor
  · intro done
    have finish := recover T (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) feed
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) done
    let P := fun w : List State => w.length ≤ 2 ∨ [A,A,A] <+: w
    have stable (w : List State) (h : P w) : P (feed w) :=
      closed T (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        feed (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl rfl w h
    have forward (k i j : ℕ) (e : P (u k i)) (le : i ≤ j) :
        P (u k j) ∧ (u k j).length ≤ (u k i).length + 2 := by
      induction j, le using Nat.le_induction with
      | base => exact ⟨e,by omega⟩
      | succ j _ ih =>
        have eq : u k (j+1) = feed (u k j) := by
          unfold u
          rw [Function.iterate_succ_apply']
        rw [eq]
        have new := stable _ ih.1
        refine ⟨new,?_⟩
        rcases ih.1 with h | ⟨v,h⟩
        · have sh : (feed (u k j)).length ≤ 2 := by
            exact smallClosed T (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              (fun _ => rfl) feed (fun _ => rfl) (fun _ => rfl) rfl rfl rfl _ h
          omega
        · have fix : feed (u k j) = u k j := by rw [← h]; rfl
          rw [fix]
          exact ih.2
    constructor
    · intro k
      obtain ⟨d,hd⟩ := finish k
      exact ⟨(u k d).length + 2,fun n => ⟨n+d,by omega,(forward k d (n+d) hd (by omega)).2⟩⟩
    · intro k i j hij eq
      change u k i = u k j at eq
      obtain ⟨d,hd⟩ := finish k
      have per (n : ℕ) : u k (n * (j-i) + i) = u k i := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show (n+1)*(j-i)+i = n*(j-i)+j by
            rw [Nat.succ_mul]; omega]
          have aux (q : ℕ) : u k (q+j) = u k (q+i) := by
            unfold u at eq ⊢
            rw [Function.iterate_add_apply,Function.iterate_add_apply,← eq]
          exact (aux _).trans ih
      have le : d ≤ d*(j-i)+i := by
        have h := Nat.mul_le_mul_left d (show 1 ≤ j-i by omega)
        omega
      have ans := (forward k d _ hd le).1
      rw [per] at ans
      exact ans
  · rintro ⟨bound,cycle⟩ n
    apply transfer T (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) feed
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl rfl n
    obtain ⟨i,j,hij,eq⟩ := collision (u (9*n+3)) (bound (9*n+3))
    exact ⟨i,cycle _ i j hij eq⟩

theorem main : H1 → H2 → OMA.R_bb25_root_three_R1_H2_R1.H2 :=
  fun h₁ h₂ => criterion.mpr ⟨h₁,h₂⟩

end OMA.R_bb25_root_three_R1_H2_R1_H2_R1
