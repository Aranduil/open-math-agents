import OMAStatements.S_bb6_conjectured_nonhalt

-- Reduction bb6-conjectured-nonhalt.R1 of A 6-state machine conjectured never to halt after 10¹⁶ steps
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_bb6_conjectured_nonhalt_R1

-- Block recurrence suggested by @perturbedmuffin on the problem board.
-- A digit counts pairs of ones. The current digit a includes the incoming
-- carry, l is the unprocessed tail, and r records output digits minus one
-- in reverse order. Initial unit outputs are omitted.
--
-- When three digits remain and the first is odd, p is its output and e
-- is the weighted sum of the other two. The two bounds control divisibility
-- of p+e from the incoming and stored contributions separately.

-- Incoming contribution.
def H1 : Prop :=
  let f : ℕ × List ℕ × List ℕ → ℕ × List ℕ × List ℕ := fun s =>
    let (a, l, r) := s
    let k := a / 2
    if a % 2 = 1 then (k + l.headD 0, l.tail, if k = 0 ∧ r = [] then [] else k :: r)
    else
      let y := r.reverse.map Nat.succ ++ (k :: (k + l.headD 0 + 1) ::
        (l.tail.headD 0 + 1) :: l.tail.tail)
      (y.headD 0, y.tail, [])
  ∀ (t a b c j : ℕ) (r : List ℕ), f^[t] (2, [1], []) = (2*a+1, [b, c], r) →
    let p := a+1
    let e := b+2*c
    2^(j+2) ∣ p+e → 2^(j+2) < 2*p

-- Stored contribution.
def H2 : Prop :=
  let f : ℕ × List ℕ × List ℕ → ℕ × List ℕ × List ℕ := fun s =>
    let (a, l, r) := s
    let k := a / 2
    if a % 2 = 1 then (k + l.headD 0, l.tail, if k = 0 ∧ r = [] then [] else k :: r)
    else
      let y := r.reverse.map Nat.succ ++ (k :: (k + l.headD 0 + 1) ::
        (l.tail.headD 0 + 1) :: l.tail.tail)
      (y.headD 0, y.tail, [])
  ∀ (t a b c j : ℕ) (r : List ℕ), f^[t] (2, [1], []) = (2*a+1, [b, c], r) →
    let p := a+1
    let e := b+2*c
    2^(j+2) ∣ p+e → (2^(j+2))^2 < 2*(p+e)*e

open OMA.S_bb6_conjectured_nonhalt State

lemma front (n : ℕ) (l : List Bool) : List.replicate (n+1) true ++ l =
    true :: (List.replicate n true ++ l) := by rw [List.replicate_succ, List.cons_append]

lemma joinOnes (n m : ℕ) (l : List Bool) : List.replicate (n+m) true ++ l =
    List.replicate n true ++ (List.replicate m true ++ l) := by
  rw [List.replicate_add, List.append_assoc]

lemma back (n : ℕ) (l : List Bool) : List.replicate (n+1) true ++ l =
    List.replicate n true ++ true :: l := by rw [joinOnes]; rfl

-- A predicate propagated back through any one instruction.
section
variable (P : State → List Bool → List Bool → Prop)

-- A crosses two ones and restores both bits.
lemma two
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (l r : List Bool) :
    P A (true :: true :: l) r → P A l (true :: true :: r) := by
  intro h
  apply rt rfl
  apply lt rfl
  apply rt rfl
  exact rt rfl h

lemma pairs
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (m : ℕ) (l r : List Bool) :
    P A (List.replicate (2*m) true ++ l) r →
    P A l (List.replicate (2*m) true ++ r) := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    intro h
    rw [Nat.mul_succ, List.replicate_add, List.append_assoc] at h
    rw [Nat.mul_succ, Nat.add_comm, List.replicate_add, List.append_assoc]
    exact two P rt lt _ _ (ih _ h)

lemma triple
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (a : Bool) (l r : List Bool) :
    P A (true :: true :: (!a) :: l) r → P A l (a :: false :: true :: r) := by
  intro h
  cases a <;> apply rt rfl <;> apply rt rfl <;> apply lt rfl <;>
    exact two P rt lt _ _ h

-- E scans to the separator. The two stacks are written nearest cell first.
lemma sweepE
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (n : ℕ) (l r : List Bool) :
    P E l (false :: (List.replicate (n+1) true ++ r)) →
    P E (List.replicate n true ++ false :: l) (true :: r) := by
  induction n generalizing r with
  | zero => exact fun h => lt rfl h
  | succ n ih =>
    intro h
    rw [List.replicate_succ, List.cons_append]
    apply lt rfl
    apply ih
    rw [List.replicate_add, List.append_assoc] at h
    exact h

lemma sweepB
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (n : ℕ) (l r : List Bool) :
    P A (false :: true :: l) (List.replicate n true ++ false :: r) →
    P B (true :: (List.replicate n true ++ false :: l)) (true :: r) := by
  intro h
  apply lt rfl
  apply sweepE P lt
  rw [List.replicate_succ, List.cons_append]
  apply rt rfl
  exact rt rfl h
lemma sweep
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (n : ℕ) (l r : List Bool) :
    P A (false :: true :: l) (List.replicate n true ++ false :: r) →
    P A (List.replicate n true ++ false :: l) (false :: true :: r) := by
  exact fun h => rt rfl (sweepB P rt lt _ _ _ h)

-- Each peel shortens the current odd run by two and extends the next run by one.
lemma peel
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (m : ℕ) (l u : List Bool) :
    P C (List.replicate (2*m) true ++ false :: true :: l)
      (true :: false :: true :: false :: true :: u) →
    P B (true :: (List.replicate (2*(m+1)+1) true ++ false :: l))
      (true :: false :: u) := by
  intro h
  apply sweepB P rt lt
  rw [List.replicate_add, List.append_assoc]
  apply pairs P rt lt
  rw [Nat.mul_succ, Nat.add_comm, List.replicate_add, List.append_assoc]
  change P A (true :: true :: _) (true :: false :: false :: u)
  apply rt rfl
  apply rt rfl
  apply lt rfl
  apply lt rfl
  apply lt rfl
  exact lt rfl h

-- The B premise accounts for the first step already taken from A.
lemma drain
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (m : ℕ) (l u : List Bool) :
    P A (List.replicate (m+1) true ++ l)
      (false :: true :: false :: true :: false :: (List.replicate (m+1) true ++ u)) →
    P B (true :: (List.replicate (2*(m+1)+1) true ++ false :: l))
      (true :: false :: u) := by
  induction m generalizing l u with
  | zero =>
    intro h
    apply peel P rt lt
    exact lt rfl h
  | succ m ih =>
    intro h
    apply peel P rt lt
    rw [Nat.mul_succ, Nat.add_comm, List.replicate_add, List.append_assoc]
    change P C (true :: true :: _) _
    apply lt rfl
    apply two P rt lt
    apply rt rfl
    have h' := ih (true :: l) (true :: u)
    rw [front (2*(m+1))] at h'
    apply h'
    rw [back (m+1), back (m+1)] at h
    exact h

-- An even digit ends the carry chain. Two sweeps rebuild the adjacent blocks.
lemma turn
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (m n : ℕ) (l u : List Bool) :
    P A (List.replicate (2*(n+1)) true ++ false ::
      (List.replicate (2*(m+1)) true ++ false :: true :: true :: l)) u →
    P A (List.replicate (2*m) true ++ false :: l)
      (false :: true :: false :: true :: false :: (List.replicate (2*(n+1)) true ++ u)) := by
  intro h
  apply sweep P rt lt
  apply pairs P rt lt
  apply triple P rt lt
  change P A (true :: true :: true :: _) _
  rw [← front, ← front, ← front]
  change P A (List.replicate (2*(m+1)+1) true ++ false :: true :: l) _
  rw [Nat.mul_succ 2 n, front (2*n+1), front (2*n)]
  apply sweep P rt lt
  rw [back (2*(m+1))]
  apply pairs P rt lt
  apply triple P rt lt
  apply pairs P rt lt
  rw [Nat.mul_succ 2 n, joinOnes (2*n) 2] at h
  exact h

lemma launch
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (padTail : ∀ {q l r}, P q l (r ++ [false]) → P q l r)
  (padR : ∀ {q l}, P q l [false] → P q l [])
  (l : List Bool) :
    P A (true :: true :: l) [false, true, false] →
    P B (true :: true :: l) [] := by
  intro h
  apply padR
  apply rt rfl
  apply padR
  apply lt rfl
  apply lt rfl
  apply lt rfl
  apply two P rt lt
  exact padTail h

-- The first 43 instructions lead to A at the right edge with digits 2, 1.
lemma start
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (padL : ∀ {q r}, P q [false] r → P q [] r)
  (padR : ∀ {q l}, P q l [false] → P q l [])
  (blankL : ∀ {q l r}, P q (l ++ [false]) r ↔ P q l r)
  (blankR : ∀ {q l r}, P q l (r ++ [false]) ↔ P q l r) :
    P A [true,true,true,true,false,true,true,false] [] → P A [] [] := by
  intro h
  apply padR
  apply rt rfl
  apply padR
  apply rt rfl
  apply padR
  apply lt rfl
  apply lt rfl
  apply padL
  apply lt rfl
  apply rt rfl
  apply lt rfl
  apply padL
  apply lt rfl
  apply rt rfl
  apply rt rfl
  apply rt rfl
  apply rt rfl
  apply lt rfl
  apply rt rfl
  apply lt rfl
  apply rt rfl
  apply rt rfl
  apply padR
  apply rt rfl
  apply padR
  apply rt rfl
  apply padR
  apply lt rfl
  apply lt rfl
  apply lt rfl
  apply rt rfl
  apply lt rfl
  apply rt rfl
  apply rt rfl
  apply rt rfl
  apply lt rfl
  apply lt rfl
  apply lt rfl
  apply lt rfl
  apply lt rfl
  apply lt rfl
  apply rt rfl
  apply rt rfl
  apply rt rfl
  apply lt rfl
  apply rt rfl
  apply rt rfl
  apply rt rfl
  apply lt rfl
  apply rt rfl
  apply rt rfl
  apply (blankR (r := [])).mpr
  exact (blankL (l := [true,true,true,true,false,true,true])).mp h

-- Rebuild the processed digits while returning right. Stored k represents k+1.
lemma restore
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (enc stack : List ℕ → List Bool)
  (econs : ∀ x l, enc (x :: l) = List.replicate (2*x) true ++ false :: enc l)
  (snil : stack [] = [])
  (scons : ∀ x r, stack (x :: r) =
    true :: false :: (List.replicate (2*x+1) true ++ stack r))
  (l r : List ℕ) :
    P A (enc (r.reverse.map Nat.succ ++ l)) [] → P A (enc l) (stack r) := by
  induction r generalizing l with
  | nil => simp [snil]
  | cons x r ih =>
    intro h
    rw [List.reverse_cons, List.map_append, List.append_assoc] at h
    have h' := ih ((x+1) :: l) h
    rw [econs, Nat.mul_succ, back (2*x+1), back (2*x)] at h'
    rw [scons, front]
    apply triple P rt lt
    apply pairs P rt lt
    exact h'

lemma splitLeft
  (blankL : ∀ {q l r}, P q (l ++ [false]) r ↔ P q l r)
  (enc : List ℕ → List Bool)
  (enil : enc [] = [])
  (econs : ∀ x l, enc (x :: l) = List.replicate (2*x) true ++ false :: enc l)
  (a : ℕ) (xs : List ℕ) (u : List Bool) :
    P A (List.replicate (a + 2 * xs.headD 0) true ++ false :: enc xs.tail) u →
    P A (List.replicate a true ++ enc xs) u := by
  intro h
  cases xs with
  | nil =>
    rw [enil]
    apply (blankL (l := List.replicate a true ++ [])).mp
    simp only [List.headD_nil, List.tail_nil, enil, mul_zero, add_zero] at h
    simp only [List.append_nil]
    exact h
  | cons b l =>
    rw [econs]
    rw [joinOnes] at h
    exact h

lemma extra
  (blankL : ∀ {q l r}, P q (l ++ [false]) r ↔ P q l r)
  (enc : List ℕ → List Bool)
  (enil : enc [] = [])
  (econs : ∀ x l, enc (x :: l) = List.replicate (2*x) true ++ false :: enc l)
  (xs : List ℕ) (l u : List Bool) :
    P A (l ++ enc ((xs.headD 0 + 1) :: xs.tail)) u →
    P A (l ++ true :: true :: enc xs) u := by
  intro h
  rw [econs, Nat.mul_succ, front (2 * xs.headD 0+1), front] at h
  cases xs with
  | nil =>
    rw [enil]
    apply (blankL (l := l ++ [true, true])).mp
    rw [List.append_assoc]
    rw [List.tail_nil, enil] at h
    exact h
  | cons b l =>
    rw [econs]
    exact h

-- Odd input passes the quotient to the next digit, extending the list if needed.
lemma passOdd
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (blankL : ∀ {q l r}, P q (l ++ [false]) r ↔ P q l r)
  (enc stack : List ℕ → List Bool)
  (enil : enc [] = [])
  (econs : ∀ x l, enc (x :: l) = List.replicate (2*x) true ++ false :: enc l)
  (scons : ∀ x r, stack (x :: r) =
    true :: false :: (List.replicate (2*x+1) true ++ stack r))
  (k : ℕ) (l r : List ℕ) :
    P A (true :: enc ((k + l.headD 0) :: l.tail))
      (false :: true :: false :: stack (k :: r)) →
    P B (true :: true :: enc ((2*k+1) :: l)) (true :: false :: stack r) := by
  intro h
  rw [econs, ← front]
  apply drain P rt lt
  apply splitLeft P blankL enc enil econs
  rw [econs, scons, ← front] at h
  rw [show 2*k+1 + 2*l.headD 0 = 2*(k+l.headD 0)+1 by omega]
  exact h

-- Even input increments the two neighbors and starts another right-edge pass.
lemma passEven
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (blankL : ∀ {q l r}, P q (l ++ [false]) r ↔ P q l r)
  (enc stack : List ℕ → List Bool)
  (enil : enc [] = [])
  (econs : ∀ x l, enc (x :: l) = List.replicate (2*x) true ++ false :: enc l)
  (snil : stack [] = [])
  (scons : ∀ x r, stack (x :: r) =
    true :: false :: (List.replicate (2*x+1) true ++ stack r))
  (k : ℕ) (l r : List ℕ) :
    P A (enc (r.reverse.map Nat.succ ++ ((k+1) :: (k+1 + l.headD 0 + 1) ::
      (l.tail.headD 0 + 1) :: l.tail.tail))) [] →
    P B (true :: true :: enc ((2*(k+1)) :: l)) (true :: false :: stack r) := by
  intro h
  rw [econs, ← front]
  apply drain P rt lt
  apply splitLeft P blankL enc enil econs
  change P A (List.replicate (2*(k+1)+2*l.headD 0) true ++ false :: enc l.tail) _
  rw [← Nat.mul_add]
  apply turn P rt lt
  have h' := restore P rt lt enc stack econs snil scons _ _ h
  rw [econs, econs] at h'
  have h'' := extra P blankL enc enil econs l.tail
    (List.replicate (2*(k+1)) true ++ false ::
      (List.replicate (2*(k+1+l.headD 0 + 1)) true ++ [false])) (stack r)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h''
  exact h'' h'

-- Process a full string of passive digits in one induction.
lemma passive
  (rt : ∀ {q a w q' l r}, transition q a = some (w, Dir.R, q') →
    P q' (w :: l) r → P q l (a :: r))
  (lt : ∀ {q a w q' b l r}, transition q a = some (w, Dir.L, q') →
    P q' l (b :: w :: r) → P q (b :: l) (a :: r))
  (blankL : ∀ {q l r}, P q (l ++ [false]) r ↔ P q l r)
  (enc stack : List ℕ → List Bool)
  (enil : enc [] = [])
  (econs : ∀ x l, enc (x :: l) = List.replicate (2*x) true ++ false :: enc l)
  (scons : ∀ x r, stack (x :: r) =
    true :: false :: (List.replicate (2*x+1) true ++ stack r))
  (n w a : ℕ) (l : List ℕ) :
    P A (true :: enc (a :: l))
      (false :: true :: false :: stack (List.replicate (w+n) 0)) →
    P A (true :: enc (List.replicate n 1 ++ a :: l))
      (false :: true :: false :: stack (List.replicate w 0)) := by
  induction n generalizing w with
  | zero => exact fun h => h
  | succ n ih =>
    intro h
    have h' := ih (w+1) (by rw [show w+1+n = w+(n+1) by omega]; exact h)
    rw [List.replicate_succ, List.cons_append]
    apply rt rfl
    apply passOdd P rt lt blankL enc stack enil econs scons 0
    rw [List.replicate_succ] at h'
    rw [zero_add]
    cases n with
    | zero => exact h'
    | succ n =>
      rw [List.replicate_succ, List.cons_append] at h' ⊢
      exact h'
end

lemma padBit (l : List Bool) (i : ℕ) :
    ((l ++ [false])[i]?).getD false = (l[i]?).getD false := by
  induction l generalizing i with
  | nil => cases i <;> simp
  | cons a l ih => cases i <;> simp [ih]

section
variable (T : State → List Bool → List Bool → Config → Prop)

-- Interpret the stacks at all integer offsets of the actual head.
lemma goR
  (tape : ∀ q l r c, T q l r c ↔ c.st = q ∧
    (∀ i : ℕ, c.tape (c.pos - 1 - i) = (l[i]?).getD false) ∧
    (∀ i : ℕ, c.tape (c.pos + i) = (r[i]?).getD false))
  {q a w q' l r c} (h : transition q a = some (w, Dir.R, q'))
    (hc : T q l (a :: r) c) :
    ∃ d, step c = some d ∧ T q' (w :: l) r d := by
  obtain ⟨s,hl,hr⟩ := (tape _ _ _ _).mp hc
  have ha : c.tape c.pos = a := by simpa using hr 0
  refine ⟨⟨q', c.pos + 1, Function.update c.tape c.pos w⟩, ?_, ?_⟩
  · simp [step, s, ha, h, move]
  rw [tape]
  refine ⟨rfl, ?_, ?_⟩
  · rintro (_|i)
    · simp
    · change Function.update c.tape c.pos w (c.pos + 1 - 1 - ↑(i+1)) = _
      rw [show c.pos + 1 - 1 - ↑(i+1) = c.pos - 1 - i by omega,
        Function.update_of_ne (by omega), hl]
      simp
  · intro i
    change Function.update c.tape c.pos w (c.pos + 1 + i) = _
    rw [Function.update_of_ne (by omega), show c.pos+1+i = c.pos+↑(i+1) by omega]
    simpa using hr (i+1)

lemma goL
  (tape : ∀ q l r c, T q l r c ↔ c.st = q ∧
    (∀ i : ℕ, c.tape (c.pos - 1 - i) = (l[i]?).getD false) ∧
    (∀ i : ℕ, c.tape (c.pos + i) = (r[i]?).getD false))
  {q a w q' b l r c} (h : transition q a = some (w, Dir.L, q'))
    (hc : T q (b :: l) (a :: r) c) :
    ∃ d, step c = some d ∧ T q' l (b :: w :: r) d := by
  obtain ⟨s,hl,hr⟩ := (tape _ _ _ _).mp hc
  have ha : c.tape c.pos = a := by simpa using hr 0
  refine ⟨⟨q', c.pos - 1, Function.update c.tape c.pos w⟩, ?_, ?_⟩
  · simp [step, s, ha, h, move]
  rw [tape]
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    change Function.update c.tape c.pos w (c.pos - 1 - 1 - i) = _
    rw [Function.update_of_ne (by omega), show c.pos-1-1-i = c.pos-1-↑(i+1) by omega]
    simpa using hl (i+1)
  · rintro (_|(_|i))
    · change Function.update c.tape c.pos w (c.pos - 1 + ↑(0 : ℕ)) = _
      rw [Function.update_of_ne (by omega)]
      simpa using hl 0
    · simp
    · change Function.update c.tape c.pos w (c.pos - 1 + ↑(i+2)) = _
      rw [Function.update_of_ne (by omega), show c.pos-1+↑(i+2) = c.pos+↑(i+1) by omega]
      simpa using hr (i+1)
end

-- A positive invariant of the digit dynamics suffices. Induct on the requested
-- number of real steps, allowing z omitted unit digits at the right edge.
lemma fromDigits (G : ℕ → List ℕ → List ℕ → Prop)
    (base : G 2 [1] [])
    (pos : ∀ {x l r}, G x l r → 0 < x)
    (odd : ∀ {k l r}, G (2*k+1) l r → G (k + l.headD 0) l.tail (if k = 0 ∧ r = [] then [] else k :: r))
    (even : ∀ {k l r}, G (2*(k+1)) l r →
      ∃ x xs, r.reverse.map Nat.succ ++ ((k+1) :: (k+1 + l.headD 0 + 1) ::
        (l.tail.headD 0 + 1) :: l.tail.tail) = x :: xs ∧ G x xs []) :
    ∀ n : ℕ, ∃ c, run n init = some c := by
  let enc : List ℕ → List Bool := List.foldr
    (fun x u => List.replicate (2*x) true ++ false :: u) []
  let stack : List ℕ → List Bool := List.foldr
    (fun x u => true :: false :: (List.replicate (2*x+1) true ++ u)) []
  let T := fun (q : State) (l r : List Bool) (c : Config) =>
    c.st = q ∧ (∀ i : ℕ, c.tape (c.pos - 1 - i) = (l[i]?).getD false) ∧
    (∀ i : ℕ, c.tape (c.pos + i) = (r[i]?).getD false)
  let S := fun (n : ℕ) (q : State) (l r : List Bool) =>
    ∀ c, T q l r c → ∀ m ≤ n, ∃ d, run m c = some d
  have down {n q l r} (h : S (n+1) q l r) : S n q l r :=
    fun c hc m hm => h c hc m (by omega)
  have moveR {n q a w q' l r} (h : transition q a = some (w, Dir.R, q'))
      (hs : S n q' (w :: l) r) : S (n+1) q l (a :: r) := by
    intro c hc m hm
    obtain ⟨d,hd,ht⟩ := goR T (fun _ _ _ _ => Iff.rfl) h hc
    cases m with
    | zero => exact ⟨c, rfl⟩
    | succ m =>
      rw [run, hd]
      exact hs d ht m (by omega)
  have rt (n) {q a w q' l r} (h : transition q a = some (w, Dir.R, q'))
      (hs : S n q' (w :: l) r) : S n q l (a :: r) := down (moveR h hs)
  have lt (n) {q a w q' b l r} (h : transition q a = some (w, Dir.L, q'))
      (hs : S n q' l (b :: w :: r)) : S n q (b :: l) (a :: r) := by
    intro c hc m hm
    obtain ⟨d,hd,ht⟩ := goL T (fun _ _ _ _ => Iff.rfl) h hc
    cases m with
    | zero => exact ⟨c, rfl⟩
    | succ m =>
      rw [run, hd]
      exact hs d ht m (by omega)
  have bl (n) {q l r} : S n q (l ++ [false]) r ↔ S n q l r := by
    simp only [S, T, padBit]
  have br (n) {q l r} : S n q l (r ++ [false]) ↔ S n q l r := by
    simp only [S, T, padBit]
  have edge (n) (x : ℕ) (l : List ℕ) (hx : 0 < x)
      (hs : S n A (true :: enc (x :: l)) (false :: true :: false :: stack [])) :
      S n A (enc (x :: l)) [] := by
    apply (br n (r := [])).mp
    apply rt n rfl
    cases x with
    | zero => omega
    | succ k =>
      have he : enc ((k+1) :: l) = true :: true ::
          (List.replicate (2*k) true ++ false :: enc l) := by
        change List.replicate (2*(k+1)) true ++ false :: enc l = _
        rw [Nat.mul_succ, front (2*k+1), front]
      rw [he] at hs ⊢
      apply launch (S n) (rt n) (lt n) (fun h => (br n).mp h)
        (fun h => (br n (r := [])).mp h)
      exact hs
  have all (n : ℕ) (x : ℕ) (l r : List ℕ) (z : ℕ) (g : G x l r) :
      S n A (true :: enc (x :: l)) (false :: true :: false :: stack (r ++ List.replicate z 0)) := by
    induction n generalizing x l r z with
    | zero =>
      intro c _ m hm
      obtain rfl : m = 0 := by omega
      exact ⟨c, rfl⟩
    | succ n ih =>
      apply moveR rfl
      have hx := pos g
      rcases show (∃ k, x = 2*k+1) ∨ ∃ k, x = 2*(k+1) by
        by_cases ho : x % 2 = 1
        · exact Or.inl ⟨x/2, by omega⟩
        · exact Or.inr ⟨x/2 - 1, by omega⟩ with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · apply passOdd (S n) (rt n) (lt n) (bl n) enc stack rfl (fun _ _ => rfl) (fun _ _ => rfl)
        have h := odd g
        split at h
        · rename_i hkr
          obtain ⟨rfl,rfl⟩ := hkr
          have hz := ih _ _ _ (z+1) h
          simp only [List.nil_append, List.replicate_succ] at hz
          exact hz
        · exact ih _ _ _ z h
      · apply passEven (S n) (rt n) (lt n) (bl n) enc stack rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
        obtain ⟨a,as',ha,hg⟩ := even g
        rw [List.reverse_append, List.reverse_replicate, List.map_append, List.map_replicate,
          List.append_assoc, ha]
        have hs := passive (S n) (rt n) (lt n) (bl n) enc stack rfl (fun _ _ => rfl)
          (fun _ _ => rfl) z 0 a as' (by
            rw [zero_add]
            exact ih _ _ _ z hg)
        cases z with
        | zero => exact edge n a as' (pos hg) hs
        | succ z =>
          rw [List.replicate_succ, List.cons_append] at hs ⊢
          exact edge n 1 _ (by decide) hs
  intro n
  have h0 : S n A [] [] := by
    apply start (S n) (rt n) (lt n) (fun h => (bl n (l := [])).mp h)
      (fun h => (br n (r := [])).mp h) (bl n) (br n)
    exact edge n 2 [1] (by decide) (all n _ _ _ 0 base)
  exact h0 init (by simp [T, init]) n le_rfl

-- At a singleton, another odd carry divides the digit plus one by two.
-- It suffices to exclude a power of two on entry to the singleton phase.
lemma gate (f : ℕ × List ℕ × List ℕ → ℕ × List ℕ × List ℕ)
    (od : ∀ (k : ℕ) (l r : List ℕ), f (2*k+1, l, r) =
      (k + l.headD 0, l.tail, if k = 0 ∧ r = [] then [] else k :: r))
    (ev : ∀ (k : ℕ) (l r : List ℕ),
      let y := r.reverse.map Nat.succ ++ ((k+1) :: (k+1 + l.headD 0 + 1) ::
        (l.tail.headD 0 + 1) :: l.tail.tail)
      f (2*(k+1), l, r) = (y.headD 0, y.tail, []))
    (bound : ∀ (t k b j : ℕ) (r : List ℕ), f^[t] (2, [1], []) = (2*k+1, [b], r) →
      k + b + 1 ≠ 2^(j+1)) :
    ∀ n : ℕ, ∃ c, run n init = some c := by
  let G := fun (x : ℕ) (l r : List ℕ) =>
    (∃ t : ℕ, f^[t] (2, [1], []) = (x, l, r)) ∧ 0 < x ∧
    (∀ b ∈ l, 0 < b) ∧ (l = [] → ∀ j : ℕ, x+1 ≠ 2^j)
  apply fromDigits G
  · exact ⟨⟨0,rfl⟩, by decide, by simp, by simp⟩
  · exact fun g => g.2.1
  · rintro k l r ⟨⟨t, ht⟩, _, hl, hn⟩
    refine ⟨⟨t+1, ?_⟩, ?_⟩
    · rw [Function.iterate_succ_apply', ht, od]
    cases l with
    | nil =>
      have hk := hn rfl 1
      simp only [List.headD_nil, List.tail_nil, add_zero]
      refine ⟨by omega, by simp, ?_⟩
      intro _ j hj
      apply hn rfl (j+1)
      rw [pow_succ, ← hj]
      omega
    | cons b l =>
      have hb := hl b (by simp)
      refine ⟨?_, ?_, ?_⟩
      · change 0 < k + b
        omega
      · exact fun z hz => hl z (List.mem_cons_of_mem b hz)
      · intro he j
        change l = [] at he
        subst l
        change k + b + 1 ≠ 2^j
        cases j with
        | zero => simp only [pow_zero]; omega
        | succ j => exact bound t k b j r ht
  · rintro k l r ⟨⟨t,ht⟩, _, hl, _⟩
    have hstep := ev k l r
    dsimp only at hstep
    have hu : ∀ x ∈ (r.reverse.map Nat.succ ++ ((k+1) :: (k+1 + l.headD 0 + 1) ::
        (l.tail.headD 0 + 1) :: l.tail.tail)), 0 < x := by
      intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_cons] at hx
      rcases hx with ⟨z, _, rfl⟩ | rfl | rfl | rfl | hx
      · exact Nat.succ_pos _
      · omega
      · omega
      · omega
      · apply hl
        cases l with
        | nil => simp at hx
        | cons a l =>
          cases l with
          | nil => simp at hx
          | cons b l => exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)
    generalize he : r.reverse.map Nat.succ ++ ((k+1) :: (k+1 + l.headD 0 + 1) ::
        (l.tail.headD 0 + 1) :: l.tail.tail) = y at *
    cases y with
    | nil => simp at he
    | cons a ls =>
      refine ⟨a, ls, rfl, ⟨t+1, ?_⟩, hu a (by simp), ?_, ?_⟩
      · rw [Function.iterate_succ_apply', ht]
        exact hstep
      · exact fun z hz => hu z (List.mem_cons_of_mem a hz)
      · intro hempty
        have hlens := congrArg List.length he
        simp [hempty] at hlens
        omega

-- A possible obstruction would give p+e equal to the divisor itself.
theorem main : H1 → H2 → type_of% @OMA.S_bb6_conjectured_nonhalt.main := by
  intro hl hr
  let f : ℕ × List ℕ × List ℕ → ℕ × List ℕ × List ℕ := fun s =>
    let (a, l, r) := s
    let k := a / 2
    if a % 2 = 1 then (k + l.headD 0, l.tail, if k = 0 ∧ r = [] then [] else k :: r)
    else
      let y := r.reverse.map Nat.succ ++ (k :: (k + l.headD 0 + 1) ::
        (l.tail.headD 0 + 1) :: l.tail.tail)
      (y.headD 0, y.tail, [])
  apply gate f
  · intro k l r
    simp only [f, show (2*k+1)%2 = 1 by omega, if_true, show (2*k+1)/2 = k by omega]
  · intro k l r
    simp only [f, show 2*(k+1)%2 ≠ 1 by omega, if_false, show 2*(k+1)/2 = k+1 by omega]
  intro t k b j r h hv
  cases t with
  | zero =>
    change (2, [1], []) = (2*k+1, [b], r) at h
    have := congrArg Prod.fst h
    change 2 = 2*k+1 at this
    omega
  | succ t =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨a,l,u,ha⟩ : ∃ a l u, f^[t] (2, [1], []) = (a,l,u) := by
      exact ⟨_, _, _, rfl⟩
    rw [ha] at h
    dsimp only [f] at h
    split at h
    · rename_i ho
      simp only [Prod.mk.injEq] at h
      obtain ⟨hk, hlst, _⟩ := h
      cases l with
      | nil => simp at hlst
      | cons c l =>
        change l = [b] at hlst
        subst l
        change a/2+c = 2*k+1 at hk
        obtain ⟨m,rfl⟩ : ∃ m, a = 2*m+1 := ⟨a/2, by omega⟩
        have hd : m+1+(c+2*b) = 2^(j+2) := by
          rw [pow_succ _ (j+1), ← hv]
          omega
        have dd : 2^(j+2) ∣ m+1+(c+2*b) := by rw [hd]
        have left := hl t m c b j u ha dd
        have right := hr t m c b j u ha dd
        change 2^(j+2) < 2*(m+1) at left
        change (2^(j+2))^2 < 2*(m+1+(c+2*b))*(c+2*b) at right
        rw [hd] at right
        have hsmall : 2*(c+2*b) < 2^(j+2) := by omega
        nlinarith
    · have he := congrArg (fun s : ℕ × List ℕ × List ℕ => s.2.1.length) h
      simp [List.length_tail] at he
      omega

end OMA.R_bb6_conjectured_nonhalt_R1
