import OMAStatements.S_mo_358934

-- Reduction mo-358934.R1
-- Credit: @sunidhiashtekar

/-!
A negative retrospective after five ignorance announcements and a string of
positive retrospectives identifies a distance layer of the observation graph.
H1 asks for finite localization along these public histories. H2 concerns only
the bounded games on their finite sets of remaining worlds.
-/
namespace OMA.R_mo_358934_R1

open OMA.S_mo_358934 Classical

/-- Reach an early determination or a finite boundary state. -/
def H1 : Prop := ∃ π : Protocol, ∀ w : World, ∃ n : ℕ,
  let s := runAfter π w n
  (∀ k < n, legalTurn π w k ∧ ∀ t ∈ (runAfter π w k).history, t.claim ≠ .didNotKnowPrevious) ∧
    (((∀ t ∈ s.history, t.claim ≠ .didNotKnowPrevious) ∧ announcesDetermination π w n) ∨
     ∃ xs : List Turn, 5 ≤ xs.length ∧
       (∀ i : Fin xs.length, (xs[i]).speaker = nextPlayer i.val ∧
         (xs[i]).claim = (if i.val < 5 then .doesNotKnowNumbers else .knewPrevious)) ∧
       s.history = xs ++ [⟨nextPlayer xs.length, .didNotKnowPrevious⟩] ∧
       s.knowledge.possible.Finite ∧ w ∈ s.knowledge.possible)

/-- On each finite boundary, one continuation and a common finite deadline
suffice for all of its worlds. Future states are computed from that boundary. -/
def H2 : Prop := ∀ xs : List Turn, 5 ≤ xs.length →
  (∀ i : Fin xs.length, (xs[i]).speaker = nextPlayer i.val ∧
    (xs[i]).claim = (if i.val < 5 then .doesNotKnowNumbers else .knewPrevious)) →
  let h := xs ++ [⟨nextPlayer xs.length, .didNotKnowPrevious⟩]
  let s : RunState := ⟨h.foldl publicUpdate initialState, h⟩
  s.knowledge.possible.Finite → ∃ σ : Protocol, ∃ bound : ℕ, ∀ w ∈ s.knowledge.possible,
    let atTurn := fun j : ℕ => Nat.rec s (fun _ r => runStep σ w r) j
    let turn := fun j => protocolTurn σ (atTurn j) w
    ∃ k ≤ bound, (∀ j ≤ k, claimTruth (atTurn j).knowledge (turn j).speaker (turn j).claim w) ∧
      (turn k).claim = .knowsNumbers

private theorem replay_knowledge (π : Protocol) (w : World) (n : ℕ) :
    (runAfter π w n).history.foldl publicUpdate initialState = (runAfter π w n).knowledge := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((_ ++ [_]) : List Turn).foldl publicUpdate initialState = _
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    rfl

private theorem before_marker {xs : List Turn}
    (hg : ∀ i : Fin xs.length, (xs[i]).speaker = nextPlayer i.val ∧
      (xs[i]).claim = (if i.val < 5 then .doesNotKnowNumbers else .knewPrevious)) :
    ∀ t ∈ xs, t.claim ≠ .didNotKnowPrevious := by
  intro t ht
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem ht
  subst t
  have eqClaim : xs[i].claim = (if i < 5 then .doesNotKnowNumbers else .knewPrevious) :=
    (hg ⟨i,hi⟩).2
  rw [eqClaim]
  split <;> intro impossible <;> cases impossible

theorem main : H1 → H2 → type_of% @OMA.S_mo_358934.main := by
  classical
  rintro ⟨π, localize⟩ finiteGames
  let valid (xs : List Turn) :=
    5 ≤ xs.length ∧ ∀ i : Fin xs.length, (xs[i]).speaker = nextPlayer i.val ∧
      (xs[i]).claim = (if i.val < 5 then .doesNotKnowNumbers else .knewPrevious)
  let marker (xs : List Turn) : Turn := ⟨nextPlayer xs.length, .didNotKnowPrevious⟩
  let boundary (xs : List Turn) : RunState :=
    ⟨(xs ++ [marker xs]).foldl publicUpdate initialState, xs ++ [marker xs]⟩
  let ready (xs : List Turn) := valid xs ∧ (boundary xs).knowledge.possible.Finite
  let c (xs : List Turn) : Protocol := if e : ready xs then
    (finiteGames xs e.1.1 e.1.2 e.2).choose else π
  let keep (t : Turn) : Bool := decide (t.claim ≠ .didNotKnowPrevious)
  let active (h : List Turn) := ∀ t ∈ h, t.claim ≠ .didNotKnowPrevious
  let combined : Protocol := fun h => if active h then π h else c (h.takeWhile keep) h
  have priorTurn (v : World) (r : RunState) (op : active r.history) :
      protocolTurn combined r v = protocolTurn π r v := by simp [protocolTurn, combined, op]
  have laterTurn (v : World) (r : RunState) (xs tail : List Turn) (ok : valid xs)
      (hist : r.history = xs ++ marker xs :: tail) :
      protocolTurn combined r v = protocolTurn (c xs) r v := by
    have op : ¬ active r.history := by
      intro a
      exact a (marker xs) (by simp [hist]) rfl
    have clean : ∀ t ∈ xs, keep t = true := by simpa [keep] using before_marker ok.2
    have key : r.history.takeWhile keep = xs := by
      rw [hist, List.takeWhile_append_of_pos clean]
      simp [keep, marker]
    simp only [protocolTurn, combined, if_neg op, key]
  refine ⟨combined, ?_⟩
  intro w
  obtain ⟨n, before, ending⟩ := localize w
  have same (k : ℕ) (le : k ≤ n) : runAfter combined w k = runAfter π w k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have old := ih (by omega)
      simp only [runAfter, old, runStep, priorTurn w _ (before k (by omega)).2]
  have legalBefore (k : ℕ) (lt : k < n) : legalTurn combined w k := by
    simpa only [legalTurn, same k (by omega), priorTurn w _ (before k lt).2] using (before k lt).1
  rcases ending with ⟨op, done⟩ | ⟨xs, len, good, hist, finite, member⟩
  · have finalTurn := priorTurn w _ op
    have last : announcesDetermination combined w n := by
      simpa only [announcesDetermination, same n le_rfl, finalTurn] using done
    exact ⟨n, fun k hk => (Nat.lt_or_eq_of_le hk).elim (legalBefore k) (fun e => e ▸ last.2), last⟩
  · let s := runAfter π w n
    have bs : boundary xs = s := by
      have ek : (boundary xs).knowledge = s.knowledge := by
        change (xs ++ [marker xs]).foldl publicUpdate initialState = _
        rw [← show s.history = xs ++ [marker xs] from hist]
        exact replay_knowledge π w n
      have eh : (boundary xs).history = s.history := hist.symm
      exact (show ∀ a b : RunState, a.knowledge = b.knowledge → a.history = b.history → a = b
        from by rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ ek eh
    have ok : valid xs := ⟨len, good⟩
    have e : ready xs := ⟨ok, bs ▸ finite⟩
    obtain ⟨_, all⟩ := (finiteGames xs len good e.2).choose_spec
    have mem : w ∈ (boundary xs).knowledge.possible := by rw [bs]; exact member
    obtain ⟨k, _, legal, done⟩ := all w mem
    let atTurn (j : ℕ) : RunState := Nat.rec (motive := fun _ => RunState) s (fun _ r => runStep (c xs) w r) j
    have choice : c xs = (finiteGames xs len good e.2).choose := dif_pos e
    have leg (j : ℕ) (hj : j ≤ k) :
        let t := protocolTurn (c xs) (atTurn j) w
        claimTruth (atTurn j).knowledge t.speaker t.claim w := by
      simpa only [atTurn, choice, ← bs] using legal j hj
    have fin : (protocolTurn (c xs) (atTurn k) w).claim = .knowsNumbers := by
      simpa only [atTurn, choice, ← bs] using done
    have along (j : ℕ) : runAfter combined w (n+j) = atTurn j ∧
        ∃ tail, (atTurn j).history = xs ++ marker xs :: tail := by
      induction j with
      | zero => exact ⟨same n le_rfl, [], hist⟩
      | succ j ih =>
        obtain ⟨eq, tail, he⟩ := ih
        constructor
        · change runStep combined w (runAfter combined w (n+j)) = runStep (c xs) w (atTurn j)
          rw [eq]
          simp only [runStep, laterTurn w _ xs tail ok he]
        · refine ⟨tail ++ [protocolTurn (c xs) (atTurn j) w], ?_⟩
          change (atTurn j).history ++ [_] = _
          simp only [he, List.append_assoc, List.cons_append]
          rfl
    have tr (j : ℕ) : protocolTurn combined (atTurn j) w = protocolTurn (c xs) (atTurn j) w := by
      obtain ⟨tail, ht⟩ := (along j).2
      exact laterTurn w _ xs tail ok ht
    refine ⟨n+k, ?_, ?_⟩
    · intro i hi
      by_cases early : i < n
      · exact legalBefore i early
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ i)
        simpa only [legalTurn, (along j).1, tr j] using leg j (by omega)
    · simpa only [announcesDetermination, (along k).1, tr k] using And.intro fin (leg k le_rfl)

end OMA.R_mo_358934_R1
