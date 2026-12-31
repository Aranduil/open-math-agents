import OMAStatements.S_conjunctive_complement_closure

-- Reduction conjunctive-complement-closure.R1 of Are conjunctive languages closed under complement?
-- Credit: @thatoneguy006
-- Thanks to @vmancier for the inductive grammar semantics.
-- Binary normal form: Okhotin and Reitwießner,
-- https://www1.pub.informatik.uni-wuerzburg.de/pub/TRs/tr447.pdf#page=4

namespace OMA.R_conjunctive_complement_closure_R1

open OMA.S_conjunctive_complement_closure
open scoped Classical

/-- Semantic consequence of binary normal form. L w is the set of states
that accept w. On long words each binary conjunct has a proper split as
witness, so adding supported pairs cannot remove a state. -/
def H1 : Prop :=
  ∀ (T N : Type) [Fintype T] [Fintype N] (G : CGrammar T N),
    ∃ (Q : Type) (_ : Fintype Q) (L : List T → Set Q) (q : Q),
    (∀ w, w ∈ lang G ↔ q ∈ L w) ∧
    (∀ x y : List T, 2 ≤ x.length → 2 ≤ y.length →
      (∀ a b : Q,
        (∃ u v, x = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧ a ∈ L u ∧ b ∈ L v) →
        (∃ u v, y = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧ a ∈ L u ∧ b ∈ L v)) →
      L x ⊆ L y)

/-- Open refinement problem, stated entirely in terms of finite labels.
Refine L to a finite coloring c such that distinct long-word colors have
incomparable sets of supported color pairs. Equal colors need not have the
same supports. Multiple splits may realize one pair. In particular, a
missing state can then be certified by exhibiting only positive splits. -/
def H2 : Prop :=
  ∀ (T Q : Type) [Fintype T] [Fintype Q] (L : List T → Set Q),
    (∀ x y : List T, 2 ≤ x.length → 2 ≤ y.length →
      (∀ a b : Q,
        (∃ u v, x = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧ a ∈ L u ∧ b ∈ L v) →
        (∃ u v, y = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧ a ∈ L u ∧ b ∈ L v)) →
      L x ⊆ L y) →
    ∃ (K : Type) (_ : Fintype K) (c : List T → K),
    (∀ x y, c x = c y → L x = L y) ∧
    (∀ x y : List T, 2 ≤ x.length → 2 ≤ y.length →
      (∀ a b : K,
        (∃ u v, x = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧ c u = a ∧ c v = b) →
        (∃ u v, y = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧ c u = a ∧ c v = b)) →
      c x = c y)

lemma proper_cut {T : Type} {w : List T} (hw : 2 ≤ w.length) :
    ∃ u v : List T, w = u ++ v ∧ u ≠ [] ∧ v ≠ [] := by
  match w with
  | a :: b :: t => exact ⟨[a], b :: t, rfl, by simp, by simp⟩
  | [] | [_] => simp at hw

lemma one_rule {T N : Type} {R : List (N × List (List (T ⊕ N)))} {A : N} {cs}
    {w : List T} (mem : (A, cs) ∈ R) (ne : cs ≠ []) (all : ∀ β ∈ cs, Gen R β w) :
    Gen R [Sum.inr A] w := by
  simpa using Gen.nonterm mem ne all Gen.nil

lemma pair_rule {T N : Type} {R : List (N × List (List (T ⊕ N)))} {A B : N}
    {u v : List T} (a : Gen R [Sum.inr A] u) (b : Gen R [Sum.inr B] v) :
    Gen R [Sum.inr A, Sum.inr B] (u ++ v) := by
  cases a with
  | nonterm mem ne all tail =>
    cases tail
    simpa using Gen.nonterm mem ne all b

/-- The infinitely many possible witness words describe only finitely
many productions, indexed by sets of pairs of colors. -/
lemma finite_rules {T K : Type} [Fintype T] [Fintype K]
    (c : List T → K) (S : List T → Finset (K × K))
    (pat : K × K → List (T ⊕ Option K))
    (useColor : Option K → K → Prop) (eps : Prop) :
    ∃ R : List (Option K × List (List (T ⊕ Option K))), ∀ A cs,
      (A, cs) ∈ R ↔
        (A = none ∧ eps ∧ cs = [[]]) ∨
        (∃ a, useColor A (c [a]) ∧ cs = [[Sum.inl a]]) ∨
        (∃ x : List T, 2 ≤ x.length ∧ useColor A (c x) ∧ cs = (S x).toList.map pat) := by
  let rhs : Option (T ⊕ Finset (K × K)) → List (List (T ⊕ Option K))
    | none => [[]]
    | some (.inl a) => [[.inl a]]
    | some (.inr d) => d.toList.map pat
  let encode := fun a : Option K × Option (T ⊕ Finset (K × K)) => (a.1, rhs a.2)
  let P : Set (Option K × List (List (T ⊕ Option K))) := {r |
    (r.1 = none ∧ eps ∧ r.2 = [[]]) ∨
    (∃ a, useColor r.1 (c [a]) ∧ r.2 = [[Sum.inl a]]) ∨
    (∃ x : List T, 2 ≤ x.length ∧ useColor r.1 (c x) ∧ r.2 = (S x).toList.map pat)}
  have fin : P.Finite := by
    apply (Set.finite_range encode).subset
    rintro ⟨A, cs⟩ h
    change (A = none ∧ eps ∧ cs = [[]]) ∨
        (∃ a, useColor A (c [a]) ∧ cs = [[Sum.inl a]]) ∨
        (∃ x : List T, 2 ≤ x.length ∧ useColor A (c x) ∧ cs = (S x).toList.map pat) at h
    rcases h with ⟨_, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨x, _, _, rfl⟩
    · exact ⟨(A, none), rfl⟩
    · exact ⟨(A, some (.inl a)), rfl⟩
    · exact ⟨(A, some (.inr (S x))), rfl⟩
  refine ⟨fin.toFinset.toList, ?_⟩
  intro A cs
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]
  rfl

/-- A single grammar recognizes any chosen union of nonempty color classes.
Only the start symbol can derive epsilon, and it appears in no pattern. -/
lemma realize {T K : Type} [Fintype T] [Fintype K] (c : List T → K)
    (separate :
    (∀ x y : List T, 2 ≤ x.length → 2 ≤ y.length →
      (∀ a b : K,
        (∃ u v, x = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧ c u = a ∧ c v = b) →
        (∃ u v, y = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧ c u = a ∧ c v = b)) →
      c x = c y))
    (accept : K → Prop) (eps : Prop) :
    ∃ H : CGrammar T (Option K), ∀ w,
      w ∈ lang H ↔ (w = [] ∧ eps) ∨ (w ≠ [] ∧ accept (c w)) := by
  let S := fun w : List T => Finset.univ.filter (fun p : K × K =>
    ∃ u v, w = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧ c u = p.1 ∧ c v = p.2)
  have cuts (w : List T) (a b : K) :
      (a, b) ∈ (S w).toList ↔
        ∃ u v, w = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧ c u = a ∧ c v = b := by
    simp only [S, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  let pat := fun p : K × K =>
    ([Sum.inr (some p.1), Sum.inr (some p.2)] : List (T ⊕ Option K))
  let useColor : Option K → K → Prop
    | none, k => accept k
    | some j, k => k = j
  let want : Option K → List T → Prop := fun A w =>
    (A = none ∧ w = [] ∧ eps) ∨ (w ≠ [] ∧ useColor A (c w))
  obtain ⟨R, rules⟩ := finite_rules c S pat useColor eps
  let sym : T ⊕ Option K → List T → Prop := Sum.elim (fun a w => w = [a]) want
  let read := fun α : List (T ⊕ Option K) =>
    α.foldr (fun s (tail : List T → Prop) w =>
      ∃ u v, w = u ++ v ∧ sym s u ∧ tail v) (fun w => w = [])
  have single (a : T ⊕ Option K) (w : List T) (h : read [a] w) : sym a w := by
    change ∃ u v, w = u ++ v ∧ sym a u ∧ v = [] at h
    obtain ⟨u, v, rfl, ok, rfl⟩ := h
    simpa using ok
  have sound {α w} (h : Gen R α w) : read α w := by
    induction h with
    | nil => rfl
    | term a _ ih => exact ⟨[a], _, rfl, rfl, ih⟩
    | @nonterm A cs α u v mem ne pars tail ih ihv =>
      refine ⟨u, v, rfl, ?_, ihv⟩
      change want A u
      rcases (rules A cs).mp mem with ⟨eq, he, rfl⟩ | ⟨a, ok, rfl⟩ | ⟨x, hx, ok, rfl⟩
      · exact Or.inl ⟨eq, ih [] (by simp), he⟩
      · have ua : u = [a] := single (.inl a) u (ih _ (by simp))
        subst u
        exact Or.inr ⟨by simp, ok⟩
      · have includeCuts (a b : K) (hab : (a, b) ∈ (S x).toList) :
            ∃ m n, u = m ++ n ∧ m ≠ [] ∧ n ≠ [] ∧ c m = a ∧ c n = b := by
          have h := ih (pat (a, b)) (List.mem_map.mpr ⟨(a, b), hab, rfl⟩)
          change ∃ m n, u = m ++ n ∧ want (some a) m ∧ read [.inr (some b)] n at h
          obtain ⟨m, n, e, l, r⟩ := h
          have t : want (some b) n := single _ _ r
          have left := l.resolve_left (fun z => by cases z.1)
          have right := t.resolve_left (fun z => by cases z.1)
          exact ⟨m, n, e, left.1, right.1, left.2, right.2⟩
        obtain ⟨l, r, ex, nl, nr⟩ := proper_cut hx
        obtain ⟨m, n, eu, nm, nn, _, _⟩ := includeCuts (c l) (c r)
          ((cuts x _ _).mpr ⟨l, r, ex, nl, nr, rfl, rfl⟩)
        have hu : 2 ≤ u.length := by
          rw [eu, List.length_append]
          have := List.length_pos_iff.mpr nm
          have := List.length_pos_iff.mpr nn
          omega
        have eq := separate x u hx hu (fun a b h => includeCuts a b ((cuts x a b).mpr h))
        exact Or.inr ⟨List.length_pos_iff.mp (by omega), eq ▸ ok⟩
  have complete (n : ℕ) : ∀ (w : List T) (A : Option K), w.length ≤ n →
      want A w → Gen R [.inr A] w := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w A le good
      rcases good with ⟨rfl, rfl, he⟩ | ⟨ne, ok⟩
      · apply one_rule ((rules none [[]]).mpr (Or.inl ⟨rfl, he, rfl⟩)) (by simp)
        intro β mem
        simp only [List.mem_singleton] at mem
        subst β
        exact .nil
      by_cases long : 2 ≤ w.length
      · obtain ⟨l, r, ex, nl, nr⟩ := proper_cut long
        have has : pat (c l, c r) ∈ (S w).toList.map pat := List.mem_map.mpr
          ⟨_, (cuts w _ _).mpr ⟨l, r, ex, nl, nr, rfl, rfl⟩, rfl⟩
        apply one_rule ((rules A _).mpr (Or.inr (Or.inr ⟨w, long, ok, rfl⟩)))
          (List.ne_nil_of_mem has)
        intro β mem
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp mem
        obtain ⟨m, t, eq, nm, nt, ma, tb⟩ := (cuts w a b).mp hab
        have lens := congrArg List.length eq
        rw [List.length_append] at lens
        have lm := List.length_pos_iff.mpr nm
        have lt := List.length_pos_iff.mpr nt
        rw [eq]
        exact pair_rule (ih m.length (by omega) m (some a) le_rfl (Or.inr ⟨nm, ma⟩))
          (ih t.length (by omega) t (some b) le_rfl (Or.inr ⟨nt, tb⟩))
      obtain ⟨a, rfl⟩ : ∃ a, w = [a] := by
        cases w with
        | nil => contradiction
        | cons a t =>
          cases t with
          | nil => exact ⟨a, rfl⟩
          | cons => simp at long
      apply one_rule ((rules A [[.inl a]]).mpr (Or.inr (Or.inl ⟨a, ok, rfl⟩))) (by simp)
      intro β mem
      simp only [List.mem_singleton] at mem
      subst β
      exact .term _ .nil
  refine ⟨(none, R), fun w => ?_⟩
  change Gen R [.inr none] w ↔ _
  have goodIff : Gen R [.inr none] w ↔ want none w :=
    ⟨fun h => single _ _ (sound h), complete w.length w none le_rfl⟩
  simpa only [want, useColor, true_and] using goodIff

theorem main : H1 → H2 → type_of% @OMA.S_conjunctive_complement_closure.main := by
  intro normal refineColors T N _ _ G
  obtain ⟨Q, instQ, L, q, start, mono⟩ := normal T N G
  letI := instQ
  obtain ⟨K, instK, c, refines, separate⟩ := refineColors T Q L mono
  letI := instK
  let accept := fun k => ∃ x, c x = k ∧ x ∉ lang G
  obtain ⟨H, spec⟩ := realize c separate accept ([] ∉ lang G)
  refine ⟨Option K, inferInstance, H, ?_⟩
  ext w
  rw [spec, Set.mem_compl_iff]
  constructor
  · rintro (⟨rfl, he⟩ | ⟨_, x, color, out⟩)
    · exact he
    · intro yes
      apply out
      apply (start x).mpr
      rw [refines x w color]
      exact (start w).mp yes
  · intro out
    by_cases empty : w = []
    · exact Or.inl ⟨empty, empty ▸ out⟩
    · exact Or.inr ⟨empty, w, rfl, out⟩

end OMA.R_conjunctive_complement_closure_R1
