import OMAStatements.S_one_rule_srs_nonlooping

-- Reduction one-rule-srs-nonlooping.R1 of A one-rule string rewriting system that is non-terminating but non-looping?
-- Credit: @thatoneguy006
-- Geser and Zantema, Non-looping string rewriting, sections 2 and 4.
-- https://www.numdam.org/item/ITA_1999__33_3_279_0.pdf
-- Thanks to @djinyus for the fixed-seed and backtracking criteria (#3163482,
-- #3163850), and to @Allknowingroger for the length observations.

namespace OMA.R_one_rule_srs_nonlooping_R1

open OMA.S_one_rule_srs_nonlooping

/-- Short witness bound suggested by Geser–Zantema Lemmas 3 and 4.
An overlap loop touches each internal boundary of its initial word.
A rewrite touches at most |l|-1 such boundaries. Only the replacement
witness must be short, and its step count cannot exceed the given count. -/
def H1 : Prop :=
  ∀ (k : Nat) (l r : List (Fin k)), l ≠ [] →
    ∀ (n : Nat) (g : Nat → List (Fin k)) (x y : List (Fin k)),
      (∀ i, i < n + 1 → srsStep l r (g i) (g (i + 1))) →
      g (n + 1) = x ++ g 0 ++ y →
      ∃ d : Nat, d ≤ n ∧
      ∃ (f U V : Nat → List (Fin k)) (p q : List (Fin k)),
        (f 0).length + d ≤ (d + 1) * l.length ∧
        (∀ i, i < d + 1 → f i = U i ++ l ++ V i ∧ f (i + 1) = U i ++ r ++ V i) ∧
        f (d + 1) = p ++ f 0 ++ q

/-- One fixed rule and seed pass every depth. Each depth tests a finite
tree from the seed, then finitely many suffixes and finite trees from r++v.
The mandatory first rewrite l++v → r++v is omitted from the d remaining steps.
The time-indexed functions below are inspected only on the indicated prefixes. -/
def H2 : Prop :=
  ∃ (k : Nat) (l r w : List (Fin k)), l ≠ [] ∧ ∀ N : Nat,
    (∃ f : Nat → List (Fin k), f 0 = w ∧ ∀ i, i < N → srsStep l r (f i) (f (i + 1))) ∧
    (∀ d : Nat, d < N → ∀ v : List (Fin k), v.length + d ≤ d * r.length →
      ∀ g : Nat → List (Fin k), g 0 = r ++ v →
      (∀ i, i < d → srsStep l r (g i) (g (i + 1))) →
      ∀ p q, g d ≠ p ++ (l ++ v) ++ q)

lemma record_path {α : Type} {R : α → α → Prop} {x y : α}
    (h : Relation.TransGen R x y) :
    ∃ (n : Nat) (f : Nat → α), f 0 = x ∧ f (n + 1) = y ∧
      ∀ i, i < n + 1 → R (f i) (f (i + 1)) := by
  induction h with
  | @single b edge =>
    refine ⟨0, fun i => if i = 0 then x else b, rfl, rfl, ?_⟩
    intro i hi
    rw [show i = 0 by omega]
    exact edge
  | @tail b c _ edge ih =>
    obtain ⟨n, f, first, last, path⟩ := ih
    let g := fun j => if j ≤ n + 1 then f j else c
    have old (j) (hj : j ≤ n + 1) : g j = f j := if_pos hj
    have finish : g (n + 1 + 1) = c := if_neg (by omega)
    refine ⟨n + 1, g, (old 0 (by omega)).trans first, finish, ?_⟩
    intro i hi
    by_cases e : i = n + 1
    · subst i
      rw [finish, old _ (by omega), last]
      exact edge
    · rw [old i (by omega), old (i + 1) (by omega)]
      exact path i (by omega)

lemma least_start (g : Nat → Nat) (d : Nat) :
    ∃ a, a < d + 1 ∧ ∀ i, i < d + 1 → g a ≤ g i := by
  induction d with
  | zero =>
    refine ⟨0, by decide, ?_⟩
    intro i hi
    rw [show i = 0 by omega]
    exact Nat.le_refl _
  | succ d ih =>
    obtain ⟨a, ha, minA⟩ := ih
    by_cases le : g a ≤ g (d + 1)
    · refine ⟨a, by omega, ?_⟩
      intro i hi
      by_cases last : i = d + 1
      · rw [last]
        exact le
      · exact minA i (by omega)
    · refine ⟨d + 1, by omega, ?_⟩
      intro i hi
      by_cases last : i = d + 1
      · rw [last]
        exact Nat.le_refl _
      · have := minA i (by omega)
        omega

lemma trim_step {k : Nat} (l r u v : List (Fin k)) (m : Nat) (h : m ≤ u.length) :
    srsStep l r ((u ++ l ++ v).drop m) ((u ++ r ++ v).drop m) := by
  refine ⟨u.drop m, v, ?_, ?_⟩ <;>
    simp only [List.append_assoc, List.drop_append_of_le_length h]

/-- In a short loop, every possible rotation already obeys the suffix bound. -/
lemma width {k : Nat} (l r : List (Fin k)) (d : Nat)
    (f U V : Nat → List (Fin k)) (p q : List (Fin k))
    (small : (f 0).length + d ≤ (d + 1) * l.length)
    (path : ∀ i, i < d + 1 → f i = U i ++ l ++ V i ∧ f (i + 1) = U i ++ r ++ V i)
    (finish : f (d + 1) = p ++ f 0 ++ q)
    (a : Nat) (ha : a < d + 1) : (V a).length + d ≤ d * r.length := by
  have lengths (i : Nat) (hi : i ≤ d + 1) :
      (f i).length + i * l.length = (f 0).length + i * r.length := by
    induction i with
    | zero => simp
    | succ i ih =>
      have old := ih (by omega)
      obtain ⟨before, after⟩ := path i (by omega)
      rw [before] at old
      rw [after, Nat.succ_mul, Nat.succ_mul]
      simp only [List.length_append] at old ⊢
      omega
  have last := lengths (d + 1) (Nat.le_refl _)
  rw [finish] at last
  simp only [List.length_append] at last
  have grow : l.length ≤ r.length := by
    by_cases ok : l.length ≤ r.length
    · exact ok
    · have := Nat.mul_lt_mul_of_pos_left (show r.length < l.length by omega)
        (show 0 < d + 1 by omega)
      omega
  have here := lengths a (by omega)
  rw [(path a ha).1] at here
  simp only [List.length_append] at here
  have rest := Nat.mul_le_mul_left (d - a) grow
  have split : d = a + (d - a) := by omega
  have hl := congrArg (fun x => x * l.length) split
  have hr := congrArg (fun x => x * r.length) split
  change d * l.length = (a + (d - a)) * l.length at hl
  change d * r.length = (a + (d - a)) * r.length at hr
  rw [Nat.add_mul] at hl hr
  rw [Nat.succ_mul] at small
  omega

/-- Rotate at a leftmost firing. The wrapped portion runs inside p and q.
Every firing now has at least m untouched letters on the left, so dropping
that many letters makes the very first occurrence start at zero. -/
lemma rotate_loop {k : Nat} (l r : List (Fin k)) (d : Nat)
    (f U V : Nat → List (Fin k)) (p q : List (Fin k))
    (small : (f 0).length + d ≤ (d + 1) * l.length)
    (path : ∀ i, i < d + 1 → f i = U i ++ l ++ V i ∧ f (i + 1) = U i ++ r ++ V i)
    (finish : f (d + 1) = p ++ f 0 ++ q) :
    ∃ (v : List (Fin k)) (g : Nat → List (Fin k)) (x y : List (Fin k)),
      v.length + d ≤ d * r.length ∧ g 0 = r ++ v ∧
      (∀ i, i < d → srsStep l r (g i) (g (i + 1))) ∧ g d = x ++ (l ++ v) ++ y := by
  obtain ⟨a, ha, least⟩ := least_start (fun i => (U i).length) d
  let m := (U a).length
  let F := fun j => if j ≤ d + 1 then f j else p ++ f (j - (d + 1)) ++ q
  have early (j : Nat) (hj : j ≤ d + 1) : F j = f j := if_pos hj
  have late (j : Nat) (hj : d + 1 ≤ j) : F j = p ++ f (j - (d + 1)) ++ q := by
    by_cases eq : j = d + 1
    · subst j
      rw [early _ (by omega), Nat.sub_self, finish]
    · exact if_neg (by omega)
  let g := fun i => (F (a + 1 + i)).drop m
  refine ⟨V a, g, (p ++ U a).drop m, q,
    width l r d f U V p q small path finish a ha, ?_, ?_, ?_⟩
  · change (F (a + 1)).drop m = _
    rw [early _ ha, (path a ha).2, List.append_assoc]
    exact List.drop_append_length
  · intro i hi
    let j := a + 1 + i
    change srsStep l r ((F j).drop m) ((F (j + 1)).drop m)
    by_cases hj : j < d + 1
    · rw [early j (by omega), early (j + 1) (by omega), (path j hj).1, (path j hj).2]
      exact trim_step l r _ _ m (least j hj)
    · let b := j - (d + 1)
      have hb : b < d + 1 := by omega
      have hs : j + 1 - (d + 1) = b + 1 := by omega
      rw [late j (by omega), late (j + 1) (by omega), hs]
      change srsStep l r ((p ++ f b ++ q).drop m) ((p ++ f (b + 1) ++ q).drop m)
      rw [(path b hb).1, (path b hb).2]
      have hm : m ≤ (p ++ U b).length := by
        have le : m ≤ (U b).length := least b hb
        rw [List.length_append]
        omega
      simpa only [List.append_assoc] using trim_step l r (p ++ U b) (V b ++ q) m hm
  · change (F (a + 1 + d)).drop m = _
    rw [late _ (by omega), show a + 1 + d - (d + 1) = a by omega, (path a ha).1]
    have hm : m ≤ (p ++ U a).length := by simp [m]
    rw [show p ++ (U a ++ l ++ V a) ++ q =
      (p ++ U a) ++ ((l ++ V a) ++ q) by simp only [List.append_assoc]]
    rw [List.drop_append_of_le_length hm]
    simp only [List.append_assoc]

/-- A finite menu containing a choice for every depth has one choice
that works at all depths, provided the tests are downward closed. -/
lemma deep_choice {α : Type} (L : List α) (P : α → Nat → Prop)
    (weaken : ∀ x m n, m ≤ n → P x n → P x m)
    (deep : ∀ n, ∃ x ∈ L, P x n) : ∃ x, ∀ n, P x n := by
  induction L with
  | nil =>
    obtain ⟨x, hx, _⟩ := deep 0
    simp at hx
  | cons x L ih =>
    by_cases all : ∀ n, P x n
    · exact ⟨x, all⟩
    have fail : ∃ n, ¬ P x n := by
      apply Classical.byContradiction
      intro no
      exact all (fun n => Classical.byContradiction (fun bad => no ⟨n, bad⟩))
    obtain ⟨m, bad⟩ := fail
    apply ih
    intro n
    obtain ⟨y, hy, py⟩ := deep (m + n)
    rcases List.mem_cons.mp hy with eq | mem
    · subst y
      exact False.elim (bad (weaken x m (m + n) (by omega) py))
    · exact ⟨y, mem, weaken y n (m + n) (by omega) py⟩

lemma menu {k : Nat} (l r w z : List (Fin k)) (h : srsStep l r w z) :
    z ∈ (List.range (w.length + 1)).map
      (fun i => w.take i ++ r ++ w.drop (i + l.length)) := by
  obtain ⟨u, v, rfl, rfl⟩ := h
  refine List.mem_map.mpr ⟨u.length, List.mem_range.mpr ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · rw [List.append_assoc u l v, List.take_append_length, List.drop_length_add_append,
      List.drop_append_length]

lemma infinite_path {k : Nat} (l r w : List (Fin k))
    (paths : ∀ N : Nat, ∃ f : Nat → List (Fin k), f 0 = w ∧
      ∀ i, i < N → srsStep l r (f i) (f (i + 1))) :
    ∃ f : Nat → List (Fin k), ∀ i, srsStep l r (f i) (f (i + 1)) := by
  let walk := fun (x : List (Fin k)) (n : Nat) =>
    ∃ f : Nat → List (Fin k), f 0 = x ∧ ∀ i, i < n → srsStep l r (f i) (f (i + 1))
  let live := fun x => ∀ n, walk x n
  have advance (x : List (Fin k)) (hx : live x) : ∃ y, srsStep l r x y ∧ live y := by
    let L := (List.range (x.length + 1)).map
      (fun i => x.take i ++ r ++ x.drop (i + l.length))
    let P := fun y n => srsStep l r x y ∧ walk y n
    have weaken : ∀ y m n, m ≤ n → P y n → P y m := by
      rintro y m n le ⟨step, f, start, chain⟩
      exact ⟨step, f, start, fun i hi => chain i (by omega)⟩
    have deep : ∀ n, ∃ y ∈ L, P y n := by
      intro n
      obtain ⟨f, start, chain⟩ := hx (n + 1)
      have first := chain 0 (by omega)
      rw [start] at first
      refine ⟨f 1, menu l r x _ first, first, fun j => f (j + 1), rfl, ?_⟩
      intro i hi
      exact chain (i + 1) (by omega)
    obtain ⟨y, hy⟩ := deep_choice L P weaken deep
    exact ⟨y, (hy 0).1, fun n => (hy n).2⟩
  let next := fun x : {x // live x} =>
    (⟨Classical.choose (advance x.val x.property),
      (Classical.choose_spec (advance x.val x.property)).2⟩ : {x // live x})
  let F := Nat.rec (motive := fun _ => {x // live x}) ⟨w, paths⟩ (fun _ x => next x)
  exact ⟨fun i => (F i).val, fun i =>
    (Classical.choose_spec (advance (F i).val (F i).property)).1⟩

theorem main : H1 → H2 → type_of% @OMA.S_one_rule_srs_nonlooping.main := by
  intro short
  rintro ⟨k, l, r, w, ne, tests⟩
  refine ⟨k, l, r, ne, ?_, ?_⟩
  · intro terminating
    exact terminating (infinite_path l r w (fun N => (tests N).1))
  · rintro ⟨z, x, y, loop⟩
    obtain ⟨n, g, start, last, path⟩ := record_path loop
    rw [← start] at last
    obtain ⟨d, le, f, U, V, p, q, small, history, finish⟩ :=
      short k l r ne n g x y path last
    obtain ⟨v, h, a, b, bound, first, rest, eq⟩ :=
      rotate_loop l r d f U V p q small history finish
    exact (tests (n + 1)).2 d (by omega) v bound h first rest a b eq

end OMA.R_one_rule_srs_nonlooping_R1
