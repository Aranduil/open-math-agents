import OMAReductions.R_bb25_two_overflows_R1_H1_R1
import Mathlib.Data.List.Count
import Mathlib.Data.List.Infix
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

-- Credit: @mikkolaaks0
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
-- Built on @PythonProgrammer77's fixed-width ordinary scan test,
-- @MattGaiser's scan model and @thatoneguy006's machine statement.

/-!
# Read the time sequence vertically

Input symbols are ordinary reads (none) and shifted reads with one
incoming bit (some b). Each pass removes a whole column. The last
column is safe exactly when no ordinary read reaches it.

On a full block of 4^(r+1) rounds, after r+3 columns the output is a
reset word with exactly 3^r ordinary reads and 3^(r+1) of each bit.
The final three symbols [none, some false, some false] come from the
last round alone. Keeping the rest U r, of length 7*3^r-3, gives the
recurrence in H1 and H2. Thus two explicit shrinking-scale tests replace
the time simulations. No rounding of the 2^k-1 endpoint is involved.

Theorem sparse gives an unconditional sublinear ordinary-read bound.
The sharper logarithmic cutoff remains open. This concerns the ordinary
reads only, not the shifted overflow budget in the other branch.
-/

namespace OMA.R_bb25_two_overflows_R1_H1_R1_H1_R1

/-- Even exponent. Only a shortened period has to be tested. -/
def H1 : Prop :=
  let tr := fun (a b : Bool) (w : List (Option Bool)) =>
    List.rec (motive := fun _ => Bool → Bool → List (Option Bool))
      (fun _ _ => []) (fun e _ recFn x y => match e with
        | none => if x && !y then recFn x true else none :: recFn x (x ^^ y)
        | some c => if c && !x then recFn true y else some y :: recFn (x ^^ c) y) w a b
  let T := tr true false
  let Z : List (Option Bool) := [none,some false,some false]
  let U := fun r : ℕ => Nat.rec (motive := fun _ => List (Option Bool))
    [some false,some true,some true,some true]
    (fun _ u => let w := u ++ Z; T (w ++ w ++ w ++ u)) r
  ∀ r : ℕ, 1 ≤ r → none ∉ T^[5*r-2] (U r)

/-- Odd exponent. The shortened period follows one full period. -/
def H2 : Prop :=
  let tr := fun (a b : Bool) (w : List (Option Bool)) =>
    List.rec (motive := fun _ => Bool → Bool → List (Option Bool))
      (fun _ _ => []) (fun e _ recFn x y => match e with
        | none => if x && !y then recFn x true else none :: recFn x (x ^^ y)
        | some c => if c && !x then recFn true y else some y :: recFn (x ^^ c) y) w a b
  let T := tr true false
  let Z : List (Option Bool) := [none,some false,some false]
  let U := fun r : ℕ => Nat.rec (motive := fun _ => List (Option Bool))
    [some false,some true,some true,some true]
    (fun _ u => let w := u ++ Z; T (w ++ w ++ w ++ u)) r
  ∀ r : ℕ, 1 ≤ r → none ∉ T^[5*r+1] (U r ++ Z ++ U r)

variable (tr : Bool → Bool → List (Option Bool) → List (Option Bool))
  (nilT : ∀ a b, tr a b [] = [])
  (ordT : ∀ a b w, tr a b (none :: w) =
    if a && !b then tr a true w else none :: tr a (a ^^ b) w)
  (shT : ∀ a b c w, tr a b (some c :: w) =
    if c && !a then tr true b w else some b :: tr (a ^^ c) b w)

section Scans

variable (g : List Bool → List Bool × ℕ)
  (empty : g [] = ([],1))
  (one : ∀ a, g [a] = ([a,!a,false],1))
  (pair : ∀ a b u, g (a :: b :: u) =
    if a && !b then (true :: true :: u,2) else
      (a :: (if a then false else b) :: (g u).1,(g u).2+2))
  (trim : List Bool → List Bool)
  (cap : ∀ z, trim z = (g z).1.take z.length)
  (ok : ℕ → List Bool → List (Option Bool) → Prop)
  (nilA : ∀ n z, ok n z [] ↔ True)
  (ordA : ∀ n z w, ok n z (none :: w) ↔ (g z).2 < 2*n ∧ ok n (g z).1 w)
  (shA : ∀ n z c w, ok n z (some c :: w) ↔ ok n (trim (c::z)).tail w)

include one pair cap in
private lemma keeps (b : Bool) (z : List Bool) :
    trim (b::z) = b :: (trim (b::z)).tail := by
  rw [cap]
  cases z with
  | nil => rw [one]; rfl
  | cons t u =>
    rw [pair]
    split
    · rename_i h
      rw [(Bool.and_eq_true _ _).mp h |>.1]
      rfl
    · rfl

include one pair cap in
private lemma shifted (c a b : Bool) (z : List Bool) :
    (trim (c :: a :: b :: z)).tail =
      if c && !a then true :: b :: z
      else (a ^^ c) :: b :: (trim (b::z)).tail := by
  have keep := keeps g one pair trim cap b z
  rw [cap, pair]
  split
  · simp
  · rename_i h
    have e : (if c then false else a) = (a ^^ c) := by
      cases c <;> cases a <;> first | rfl | contradiction
    simp only [List.length_cons,List.take_succ_cons,List.tail_cons,e]
    rw [← show trim (b::z) = (g (b::z)).1.take (z.length+1) by rw [cap];rfl]
    exact congrArg (List.cons (a ^^ c)) keep

include empty one pair cap nilA ordA shA in
private lemma lastColumn (a b : Bool) (w : List (Option Bool)) :
    ok 1 [a,b] w ↔ none ∉ w := by
  induction w generalizing a b with
  | nil => simp [nilA]
  | cons e w ih =>
    cases e with
    | none =>
      rw [ordA,pair]
      split <;> simp [empty]
    | some c =>
      rw [shA,shifted g one pair trim cap]
      have h : (trim [b]).tail = [] := by rw [cap,one];rfl
      rw [h]
      split <;> simp [ih]

-- A single pass of the transducer is exactly the removal of one
-- column. The stream records only events which reach the new front.
include ordT shT nilT one pair cap nilA ordA shA in
private lemma peel (n : ℕ) (hn : 1 ≤ n) (a b : Bool) (z : List Bool)
    (w : List (Option Bool)) :
    ok (n+1) (a::b::z) w ↔ ok n z (tr a b w) := by
  induction w generalizing a b z with
  | nil => simp [nilT,nilA]
  | cons e w ih =>
    cases e with
    | none =>
      rw [ordA,pair,ordT]
      split
      · rename_i h
        simp only [ih,true_and,show 2 < 2*(n+1) by omega]
        rw [(Bool.and_eq_true _ _).mp h |>.1]
      · rename_i h
        have eq : (if a then false else b) = (a ^^ b) := by
          cases a <;> cases b <;> first | rfl | contradiction
        rw [ordA]
        simp only [eq,ih]
        exact and_congr_left (fun _ => by omega)
    | some c =>
      rw [shA, shifted g one pair trim cap, shT]
      split
      · exact ih _ _ _
      · rw [shA];exact ih _ _ _

include nilT ordT shT empty one pair cap nilA ordA shA in
theorem columns (j : ℕ) (w : List (Option Bool)) :
    ok (j+1) (List.replicate (j+1) [true,false]).flatten w ↔
      none ∉ (tr true false)^[j] w := by
  induction j generalizing w with
  | zero => exact lastColumn g empty one pair trim cap ok nilA ordA shA _ _ w
  | succ j ih =>
    rw [List.replicate_succ,List.flatten_cons]
    change ok (j+1+1) (true::false::(List.replicate (j+1) [true,false]).flatten) w ↔ _
    rw [peel tr nilT ordT shT g one pair trim cap ok nilA ordA shA _ (by omega),
      ih, Function.iterate_succ_apply]

include one pair cap nilA ordA shA in
theorem rounds (n r : ℕ) (z : List Bool) :
    let a := fun x => (g (g x).1).1
    let tick := fun x => (trim (trim (false :: a x))).tail
    ok n z (List.replicate r [none,none,some false,some false]).flatten ↔
    ∀ i < r, (g (tick^[i] z)).2 < 2*n ∧ (g (g (tick^[i] z)).1).2 < 2*n := by
  intro a tick
  induction r generalizing z with
  | zero => simp [nilA]
  | succ r ih =>
    rw [List.replicate_succ,List.flatten_cons]
    simp only [List.cons_append,List.nil_append,ordA,shA]
    have h := keeps g one pair trim cap false (g (g z).1).1
    rw [← h, ih]
    constructor
    · rintro ⟨f,s,t⟩ (_|i) hi
      · exact ⟨f,s⟩
      · rw [Function.iterate_succ_apply]
        exact t i (by omega)
    · intro h
      refine ⟨(h 0 (by omega)).1, (h 0 (by omega)).2,?_⟩
      intro i hi
      have l := h (i+1) (by omega)
      rw [Function.iterate_succ_apply] at l
      exact l

end Scans

include nilT ordT shT in
lemma first_pass (n : ℕ) :
    tr true false (List.replicate n [none,none,some false,some false]).flatten =
      (List.replicate n [none,some false,some false]).flatten := by
  induction n with
  | zero => exact nilT _ _
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,List.cons_append,List.nil_append,
      ordT,shT,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,
      Bool.true_xor,Bool.xor_false,if_true,Bool.false_eq_true,if_false,ih]

section Period

include nilT ordT shT

-- The first coordinate changes by the parity of the ones. The second
-- changes by an offset, plus the old first coordinate for an odd Y count.
private lemma period_state (w : List (Option Bool)) :
    ∃ p q r : Bool, p.toNat = w.count (some true) % 2 ∧ q.toNat = w.count none % 2 ∧
      ∀ a b t, tr a b (w ++ t) = tr a b w ++ tr (a ^^ p) ((b ^^ (a && q)) ^^ r) t := by
  induction w with
  | nil =>
    refine ⟨false, false, false, rfl, rfl, ?_⟩
    intro a b t
    cases a <;> cases b <;> simp [nilT]
  | cons x w ih =>
    obtain ⟨p,q,r,hp,hq,h⟩ := ih
    cases x with
    | none =>
      refine ⟨p,!q,r,?_,?_,?_⟩
      · simpa [List.count_cons] using hp
      · cases q <;> simp at hq ⊢ <;> omega
      · intro a b t
        cases a <;> cases b <;> cases q <;> simp [ordT,h]
    | some c =>
      cases c with
      | false =>
        refine ⟨p,q,r,?_,?_,?_⟩
        · simpa [List.count_cons] using hp
        · simpa [List.count_cons] using hq
        · intro a b t
          cases a <;> simp [shT,h]
      | true =>
        refine ⟨!p,q,q ^^ r,?_,?_,?_⟩
        · cases p <;> simp at hp ⊢ <;> omega
        · simpa [List.count_cons] using hq
        · intro a b t
          cases a <;> cases b <;> cases q <;> simp [shT,h]

-- At every letter the four possible input states are permuted. Three
-- retain a Y. Each possible output bit occurs twice on 0 and once on 1.
private lemma period_count (w : List (Option Bool)) (c : Option Bool) :
    (tr false false w).count c + (tr false true w).count c +
      (tr true false w).count c + (tr true true w).count c =
    if c = none then 3 * w.count none
    else w.count (some true) + 2 * w.count (some false) := by
  have three (d : Option Bool) : d = none ∨ d = some false ∨ d = some true := by
    cases d with
    | none => simp
    | some b => cases b <;> simp
  induction w with
  | nil => simp [nilT]
  | cons x w ih =>
    rcases three x with rfl | rfl | rfl <;>
      rcases three c with rfl | rfl | rfl <;>
      simp [ordT,shT] at ih ⊢ <;> omega

-- Both parities are odd, so the state map of a whole word is a four-cycle.
theorem period_step (w : List (Option Bool)) (hy : w.count none % 2 = 1)
    (ho : w.count (some true) % 2 = 1) :
    (tr true false (w ++ w ++ w ++ w)).count none = 3 * w.count none ∧
    (tr true false (w ++ w ++ w ++ w)).count (some true) =
      w.count (some true) + 2 * w.count (some false) ∧
    (tr true false (w ++ w ++ w ++ w)).count (some false) =
      w.count (some true) + 2 * w.count (some false) ∧
    ∀ t, tr true false (w ++ w ++ w ++ w ++ t) =
      tr true false (w ++ w ++ w ++ w) ++ tr true false t := by
  obtain ⟨p,q,r,hp,hq,h⟩ := period_state tr nilT ordT shT w
  have ep : p = true := by cases p <;> simp [ho] at hp ⊢
  have eq : q = true := by cases q <;> simp [hy] at hq ⊢
  subst p
  subst q
  have four (t) : tr true false (w ++ w ++ w ++ w ++ t) =
      tr true false w ++ tr false (!r) w ++ tr true true w ++ tr false r w ++
        tr true false t := by
    cases r <;> simp [List.append_assoc,h]
  have full := four []
  simp only [List.append_nil,nilT] at full
  have count (c : Option Bool) :
      (tr true false (w ++ w ++ w ++ w)).count c =
      if c = none then 3 * w.count none
      else w.count (some true) + 2 * w.count (some false) := by
    rw [full]
    cases r <;> simpa [List.count_append,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      using period_count tr nilT ordT shT w c
  refine ⟨count none, count (some true), count (some false), ?_⟩
  intro t
  rw [full]
  exact four t

-- A further Y is discarded only from state (true,false). Applying this
-- test after the suffix forces its three letters to have survived intact.
theorem period_suffix (w : List (Option Bool)) (hy : w.count none % 2 = 1)
    (ho : w.count (some true) % 2 = 1) (u : List (Option Bool))
    (hu : w = u ++ [none,some false,some false]) :
    tr true false (w ++ w ++ w ++ w) =
      tr true false (w ++ w ++ w ++ u) ++ [none,some false,some false] := by
  let l := w ++ w ++ w ++ u
  let z : List (Option Bool) := [none,some false,some false]
  have ew : w ++ w ++ w ++ w = l ++ z := by
    exact (congrArg (fun v => w ++ w ++ w ++ v) hu).trans (List.append_assoc _ _ _).symm
  obtain ⟨p,q,r,_,_,h⟩ := period_state tr nilT ordT shT l
  have e := (period_step tr nilT ordT shT w hy ho).2.2.2 [none]
  rw [ew,List.append_assoc l z,h,h,List.append_assoc] at e
  have test := List.append_cancel_left e
  rw [ew]
  change tr true false (l ++ z) = tr true false l ++ z
  rw [h]
  cases p <;> cases q <;> cases r <;> simp [z,ordT,shT,nilT] at test ⊢

end Period

section Erase

include nilT ordT shT

private lemma eraseFall (w : List (Option Bool)) (a b : Bool) :
    (tr a b w).count none ≤ w.count none := by
  induction w generalizing a b with
  | nil => rw [nilT]
  | cons x w ih =>
    cases x with
    | none =>
      rw [ordT]
      split
      · exact le_trans (ih a true) (by simp)
      · simpa [List.count_cons] using ih a (a ^^ b)
    | some c =>
      rw [shT]
      split
      · simpa [List.count_cons] using ih true b
      · simpa [List.count_cons] using ih (a ^^ c) b

-- A pass without loss never switches the second state bit on.
private lemma eraseClean (w : List (Option Bool)) (a : Bool)
    (h : (tr a false w).count none = w.count none) :
    some true ∉ tr a false w := by
  induction w generalizing a with
  | nil => simp [nilT]
  | cons x w ih =>
    cases x with
    | none =>
      cases a with
      | false =>
        simp [ordT] at h ⊢
        exact ih false h
      | true =>
        have le := eraseFall tr nilT ordT shT w true true
        simp [ordT] at h
        omega
    | some c =>
      rw [shT] at h ⊢
      by_cases e : (c && !a) = true
      · rw [if_pos e] at h ⊢
        exact ih true (by simpa [List.count_cons] using h)
      · rw [if_neg e] at h ⊢
        have hn := ih (a ^^ c) (by simpa [List.count_cons] using h)
        simpa using hn

-- With no true symbols the first state bit stays on, so every other
-- occurrence is erased. The initial second bit sets the parity.
private lemma eraseHalf (w : List (Option Bool)) (b : Bool) (clean : some true ∉ w) :
    2 * (tr true b w).count none ≤ w.count none + (if b then 1 else 0) := by
  induction w generalizing b with
  | nil => simp [nilT]
  | cons x w ih =>
    have tail : some true ∉ w := fun h => clean (List.mem_cons_of_mem _ h)
    cases x with
    | none =>
      cases b with
      | false =>
        simpa [ordT, List.count_cons] using ih true tail
      | true =>
        have h := ih false tail
        simp [ordT] at h ⊢
        omega
    | some c =>
      cases c with
      | false => simpa [shT, List.count_cons] using ih b tail
      | true => exact (clean (by simp)).elim

private lemma eraseEither (w : List (Option Bool)) (n : ℕ)
    (h : 2 * w.count none ≤ n ∨ w.count none + 2 ≤ n) :
    none ∉ (tr true false)^[n] w := by
  induction n using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    cases n with
    | zero =>
      rw [Function.iterate_zero_apply]
      intro hw
      have := List.count_pos_iff.mpr hw
      omega
    | succ n =>
      rw [Function.iterate_succ_apply]
      have le := eraseFall tr nilT ordT shT w true false
      by_cases fall : (tr true false w).count none < w.count none
      · exact ih n (by omega) _ (by omega)
      by_cases empty : w.count none = 0
      · exact ih n (by omega) _ (by omega)
      have same : (tr true false w).count none = w.count none := by omega
      have clean := eraseClean tr nilT ordT shT w true same
      have half := eraseHalf tr nilT ordT shT (tr true false w) false clean
      simp only [Bool.false_eq_true, if_false, Nat.add_zero] at half
      cases n with
      | zero => omega
      | succ n =>
        rw [Function.iterate_succ_apply]
        exact ih n (by omega) _ (by omega)

lemma erase_bound (w : List (Option Bool)) (n : ℕ) (h : 2 * w.count none ≤ n) :
    none ∉ (tr true false)^[n] w :=
  eraseEither tr nilT ordT shT w n (.inl h)

lemma erase_bound_sharp (w : List (Option Bool)) (n : ℕ) (h : w.count none + 2 ≤ n) :
    none ∉ (tr true false)^[n] w :=
  eraseEither tr nilT ordT shT w n (.inr h)

end Erase

section Blocks

-- Index r corresponds to the two scales k=2r+2, 2r+3.
-- The input period is 4^(r+1) rounds. Keep the output with the
-- last Y00 deleted, so that the original strict cutoff is retained.
variable (U : ℕ → List (Option Bool))
  (U0 : U 0 = [some false,some true,some true,some true])
  (Un : ∀ i, let w := U i ++ [none,some false,some false]; U (i+1) = tr true false (w ++ w ++ w ++ U i))

include nilT ordT shT U0 Un in
theorem blocks (r : ℕ) :
    let T := tr true false
    let Z : List (Option Bool) := [none,some false,some false]
    let inp := fun n => (List.replicate n Z).flatten
    let L := 4^(r+1)
    let w := U r ++ Z
    (∀ n, T^[r+2] (inp (L+n)) = w ++ T^[r+2] (inp n)) ∧
    T^[r+2] (inp (L-1)) = U r ∧
    w.count none = 3^r ∧ w.count (some true) = 3^(r+1) ∧
    w.count (some false) = 3^(r+1) := by
  let T := tr true false
  let Z : List (Option Bool) := [none,some false,some false]
  let inp := fun n => (List.replicate n Z).flatten
  induction r with
  | zero =>
    simp only [U0]
    refine ⟨?_,?_,rfl,rfl,rfl⟩
    · intro n
      change T (T (inp (4+n))) = _ ++ T (T (inp n))
      rw [show inp (4+n)=Z++Z++Z++Z++inp n by
        unfold inp; rw [List.replicate_add,List.flatten_append];rfl]
      simp [T,Z,ordT,shT]
    · change T (T (inp 3)) = _
      rw [show inp 3 = Z++Z++Z by rfl]
      simp [T,Z,ordT,shT,nilT]
  | succ r ih =>
    let L : ℕ := 4^(r+1)
    let w := U r ++ Z
    obtain ⟨rep,cut,hY,hI,hO⟩ := ih
    change ∀ n, T^[r+2] (inp (L+n)) = w ++ T^[r+2] (inp n) at rep
    change T^[r+2] (inp (L-1)) = U r at cut
    change w.count none = 3^r at hY
    change w.count (some true) = 3^(r+1) at hI
    change w.count (some false) = 3^(r+1) at hO
    have odd (i : ℕ) : 3^i%2 = 1 := by
      induction i with
      | zero => rfl
      | succ i hi => rw [pow_succ];omega
    have oy : w.count none % 2 = 1 := by rw [hY]; exact odd r
    have oi : w.count (some true) % 2 = 1 := by rw [hI]; exact odd (r+1)
    obtain ⟨Y,I,O,reset⟩ := period_step tr nilT ordT shT w oy oi
    have plus : U (r+1) = T (w ++ w ++ w ++ U r) := Un r
    have full : T (w ++ w ++ w ++ w) = U (r+1) ++ Z := by
      rw [plus]
      exact period_suffix tr nilT ordT shT w oy oi (U r) rfl
    change (∀ n, T^[r+2+1] (inp (4^(r+1+1)+n)) = (U (r+1) ++ Z) ++ T^[r+2+1] (inp n)) ∧
      T^[r+2+1] (inp (4^(r+1+1)-1)) = U (r+1) ∧
      (U (r+1) ++ Z).count none = 3^(r+1) ∧
      (U (r+1) ++ Z).count (some true) = 3^(r+1+1) ∧
      (U (r+1) ++ Z).count (some false) = 3^(r+1+1)
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro n
      rw [show 4^(r+1+1)+n=L+(L+(L+(L+n))) by rw [pow_succ 4 (r+1)];unfold L;omega,
        Function.iterate_succ_apply', rep,rep,rep,rep, Function.iterate_succ_apply' T (r+2) (inp n),
        ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,← full]
      exact reset _
    · have hL : 0 < L := by unfold L; positivity
      rw [show 4^(r+1+1)-1=L+(L+(L+(L-1))) by rw [pow_succ 4 (r+1)];unfold L at *;omega,
        Function.iterate_succ_apply', rep,rep,rep,cut,plus]
      simp only [List.append_assoc]
    · rw [← full, Y, hY, pow_succ, Nat.mul_comm]
    · rw [← full, I, hI, hO, pow_succ 3 (r+1)]
      omega
    · rw [← full, O, hI, hO, pow_succ 3 (r+1)]
      omega

-- A uniform consequence. For arbitrary r and the first 4^(r+1) rounds
-- there are no ordinary events left beyond r + 4 + 3^r passes.
-- This does not yet attain the logarithmic envelope in the problem.
include nilT ordT shT U0 Un in
theorem sparse (r n j : ℕ) (hn : n ≤ 4^(r+1)) (hj : r+4+3^r ≤ j) :
    none ∉ (tr true false)^[j]
      (List.replicate n [none,some false,some false]).flatten := by
  let T := tr true false
  let Z : List (Option Bool) := [none,some false,some false]
  let inp := fun n => (List.replicate n Z).flatten
  have pref (x y : List (Option Bool)) (h : x <+: y) : T x <+: T y := by
    obtain ⟨t,rfl⟩ := h
    obtain ⟨_,_,_,_,_,f⟩ := period_state tr nilT ordT shT x
    exact ⟨_,(f true false t).symm⟩
  have small (i : ℕ) : T^[i] (inp n) <+: T^[i] (inp (4^(r+1))) := by
    induction i with
    | zero =>
      obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le hn
      change inp n <+: inp (4^(r+1))
      rw [e]
      exact ⟨inp d,by simp only [inp,List.replicate_add,List.flatten_append]⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact pref _ _ ih
  obtain ⟨rep,_,cnt,_,_⟩ := blocks tr nilT ordT shT U U0 Un r
  have fact : T^[r+2] (inp (4^(r+1))) = (U r ++ Z) ++ T^[r+2] [] := rep 0
  have empty (i : ℕ) : T^[i] [] = [] := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih]; exact nilT _ _
  rw [empty,List.append_nil] at fact
  have le := List.IsPrefix.count_le none (small (r+2))
  rw [fact] at le
  have top : (T^[r+2] (inp n)).count none ≤ 3^r := le.trans cnt.le
  change none ∉ T^[j] (inp n)
  rw [show j = (j-(r+2))+(r+2) by omega,Function.iterate_add_apply]
  exact erase_bound_sharp tr nilT ordT shT _ _ (by omega)

include nilT ordT shT U0 Un in
theorem even_at (r : ℕ) (hr : 1 ≤ r) :
    none ∉ (tr true false)^[3*(2*r+2)-5]
      (List.replicate (2^(2*r+2)-1) [none,none,some false,some false]).flatten ↔
    none ∉ (tr true false)^[5*r-2] (U r) := by
  obtain ⟨_,cut,_,_,_⟩ := blocks tr nilT ordT shT U U0 Un r
  have E : 2^(2*r+2)=(4:ℕ)^(r+1) := by
    rw [show 2*r+2=2*(r+1) by omega,pow_mul]
    rfl
  rw [E, show 3*(2*r+2)-5 = ((5*r-2)+(r+2))+1 by omega,Function.iterate_succ_apply,
    first_pass tr nilT ordT shT,Function.iterate_add_apply,cut]

include nilT ordT shT U0 Un in
theorem odd_at (r : ℕ) (hr : 1 ≤ r) :
    none ∉ (tr true false)^[3*(2*r+3)-5]
      (List.replicate (2^(2*r+3)-1) [none,none,some false,some false]).flatten ↔
    none ∉ (tr true false)^[5*r+1] (U r ++ [none,some false,some false] ++ U r) := by
  obtain ⟨rep,cut,_,_,_⟩ := blocks tr nilT ordT shT U U0 Un r
  have E : 2^(2*r+2)=(4:ℕ)^(r+1) := by
    rw [show 2*r+2=2*(r+1) by omega,pow_mul]
    rfl
  have F : 2^(2*r+3)-1=(4:ℕ)^(r+1)+(4^(r+1)-1) := by
    rw [pow_succ 2 (2*r+2),E]
    have : 0 < (4:ℕ)^(r+1) := by positivity
    omega
  rw [F, show 3*(2*r+3)-5 = ((5*r+1)+(r+2))+1 by omega,Function.iterate_succ_apply,
    first_pass tr nilT ordT shT,Function.iterate_add_apply,rep,cut]

end Blocks

include nilT ordT shT in
theorem machine :
    OMA.R_bb25_two_overflows_R1_H1_R1.H1 ↔
    ∀ k : ℕ, 4 ≤ k → none ∉ (tr true false)^[3*k-5]
      (List.replicate (2^k-1) [none,none,some false,some false]).flatten := by
  let g := fun w : List Bool =>
    List.rec (motive := fun _ => Option Bool → List Bool × ℕ)
      (fun p => match p with
        | none => ([],1)
        | some a => ([a,!a,false],0))
      (fun x xs recFn p => match p with
        | none =>
          let z := recFn (some x)
          (z.1,z.2+1)
        | some a =>
          if a && !x then (true :: true :: xs,1) else
          let z := recFn none
          (a :: (if a then false else x) :: z.1,z.2+1)) w none
  let trim := fun z : List Bool => (g z).1.take z.length
  have empty : g [] = ([],1) := rfl
  have one : ∀ a, g [a] = ([a,!a,false],1) := by intro a; rfl
  have pair : ∀ a b u, g (a :: b :: u) =
      if a && !b then (true :: true :: u,2) else
        (a :: (if a then false else b) :: (g u).1,(g u).2+2) := by
    intro a b u; cases a <;> cases b <;> rfl
  let ok : ℕ → List Bool → List (Option Bool) → Prop := fun n z w =>
    List.rec (motive := fun _ => List Bool → Prop)
      (fun _ => True) (fun e _ next v => match e with
        | none => (g v).2 < 2*n ∧ next (g v).1
        | some c => next (trim (c::v)).tail) w z
  have nilA : ∀ n z, ok n z [] ↔ True := by intros; rfl
  have ordA : ∀ n z w, ok n z (none :: w) ↔ (g z).2 < 2*n ∧ ok n (g z).1 w := by
    intros; rfl
  have shA : ∀ n z c w, ok n z (some c :: w) ↔ ok n (trim (c::z)).tail w := by
    intros; rfl
  unfold OMA.R_bb25_two_overflows_R1_H1_R1.H1
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  let W := 3*k-4
  let z := (List.replicate W [true,false]).flatten
  let w : List (Option Bool) := (List.replicate (2^k-1) [none,none,some false,some false]).flatten
  have ev := rounds g one pair trim (fun _ => rfl) ok nilA ordA shA W (2^k-1) z
  have col : ok W z w ↔ none ∉ (tr true false)^[3*k-5] w := by
    unfold z W
    rw [show 3*k-4=3*k-5+1 by omega]
    exact columns tr nilT ordT shT g empty one pair trim (fun _ => rfl) ok nilA ordA shA (3*k-5) w
  exact ev.symm.trans col

-- Exact equivalence at every scale, including k = 4.
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem exact_test :
    OMA.R_bb25_two_overflows_R1_H1_R1.H1 ↔ H1 ∧ H2 := by
  let tr := fun (a b : Bool) (w : List (Option Bool)) =>
    List.rec (motive := fun _ => Bool → Bool → List (Option Bool))
      (fun _ _ => []) (fun e _ recFn x y => match e with
        | none => if x && !y then recFn x true else none :: recFn x (x ^^ y)
        | some c => if c && !x then recFn true y else some y :: recFn (x ^^ c) y) w a b
  let T := tr true false
  let Z : List (Option Bool) := [none,some false,some false]
  let U := fun r : ℕ => Nat.rec (motive := fun _ => List (Option Bool))
    [some false,some true,some true,some true]
    (fun _ u => let w := u ++ Z; T (w ++ w ++ w ++ u)) r
  have nilT : ∀ a b, tr a b [] = [] := by intros; rfl
  have ordT : ∀ a b w, tr a b (none :: w) =
      if a && !b then tr a true w else none :: tr a (a ^^ b) w := by intros; rfl
  have shT : ∀ a b c w, tr a b (some c :: w) =
      if c && !a then tr true b w else some b :: tr (a ^^ c) b w := by intros; rfl
  have U0 : U 0 = [some false,some true,some true,some true] := rfl
  have Un : ∀ i, let w := U i ++ Z; U (i+1) = T (w ++ w ++ w ++ U i) := by
    intro i; rfl
  have ev := even_at tr nilT ordT shT U U0 Un
  have od := odd_at tr nilT ordT shT U U0 Un
  rw [machine tr nilT ordT shT]
  constructor
  · intro h
    constructor
    · intro r hr
      exact (ev r (by omega)).mp (h _ (by omega))
    · intro r hr
      exact (od r (by omega)).mp (h _ (by omega))
  · rintro ⟨e,o⟩ k hk
    let r := k/2-1
    have hr : 1 ≤ r := by unfold r; omega
    have cases_k : k=2*r+2 ∨ k=2*r+3 := by unfold r; omega
    rcases cases_k with eq|eq
    · rw [eq]
      apply (ev r hr).mpr
      exact e r hr
    · rw [eq]
      exact (od r hr).mpr (o r hr)

theorem main : H1 → H2 → OMA.R_bb25_two_overflows_R1_H1_R1.H1 :=
  fun e o => exact_test.mpr ⟨e,o⟩

end OMA.R_bb25_two_overflows_R1_H1_R1_H1_R1
