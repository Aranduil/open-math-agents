import OMAStatements.S_ufa_complement_exponential

-- Reduction ufa-complement-exponential.R1
-- Credit: @winsid96
-- Source: https://arxiv.org/abs/2612.32138, Section 8.3 and open problems

/-!
# Finite tests for complementing an unambiguous automaton

For each state i of an exact complement B, let X i contain all states
of A that can be reached together with i by a common word. Every edge
of B respects the inclusion A.stepSet (X i) a ⊆ X j. Add all such edges,
all possible starts and all possible final states. The new machine C
still recognizes the complement, and its joint reachable sets are
exactly X. This construction works even if A is ambiguous.

Over a finite alphabet both checks on X are finite. Each membership
has a joint witness of length below n*m.
A word missed by both machines has a witness of length below
2^(n+m). A single family X must work simultaneously at all word positions.
-/

namespace OMA.R_ufa_complement_exponential_R1

open OMA.S_ufa_complement_exponential

variable {α β : Type} {n m : ℕ}

/-- A shortest witness cannot repeat a label that permits deleting the intervening block. -/
lemma short_trace {Q : Type} [Fintype Q] (P : List α → Prop) (hex : ∃ w, P w)
    (pump : ∀ w, P w → ∃ f : Fin (w.length + 1) → Q,
      ∀ i j, i < j → f i = f j → P (w.take i.val ++ w.drop j.val)) :
    ∃ w : List α, w.length < Fintype.card Q ∧ P w := by
  classical
  have ex : ∃ t : ℕ, ∃ w : List α, w.length = t ∧ P w := by
    obtain ⟨w, hw⟩ := hex
    exact ⟨_, w, rfl, hw⟩
  obtain ⟨w, hlen, hw⟩ := Nat.find_spec ex
  obtain ⟨f, hf⟩ := pump w hw
  have sep (i j : Fin (w.length + 1)) (lt : i < j) (e : f i = f j) : False := by
    have hj := j.isLt
    change i.val < j.val at lt
    have hs : (w.take i.val ++ w.drop j.val).length < Nat.find ex := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    exact Nat.find_min ex hs ⟨_, rfl, hf i j lt e⟩
  have inj : Function.Injective f := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => sep j i h e.symm)
      (le_of_not_gt fun h => sep i j h e)
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at hc
  exact ⟨w, hc, hw⟩

lemma cut_run (A : NFA α (Fin n)) (w : List α) (s : Fin n) (hs : s ∈ A.eval w)
    (j : Fin (w.length + 1)) :
    ∃ t ∈ A.eval (w.take j.val), s ∈ A.evalFrom {t} (w.drop j.val) := by
  apply NFA.mem_evalFrom_iff_exists.mp
  unfold NFA.eval
  rw [← NFA.evalFrom_append, List.take_append_drop]
  exact hs

/-- A joint reachability witness only needs a pair of individual states at each cut. -/
lemma short_joint (A : NFA α (Fin n)) (B : NFA α (Fin m)) (s : Fin n) (t : Fin m)
    (h : ∃ w, s ∈ A.eval w ∧ t ∈ B.eval w) :
    ∃ w : List α, w.length < n * m ∧ s ∈ A.eval w ∧ t ∈ B.eval w := by
  have count : Fintype.card (Fin n × Fin m) = n * m := by simp
  rw [← count]
  refine short_trace (fun w => s ∈ A.eval w ∧ t ∈ B.eval w) h ?_
  rintro w ⟨hs, ht⟩
  choose f hf tf using cut_run A w s hs
  choose g hg tg using cut_run B w t ht
  refine ⟨fun i => (f i, g i), ?_⟩
  intro i j _ eq
  constructor
  · rw [NFA.eval, NFA.evalFrom_append]
    have e : f i = f j := congrArg Prod.fst eq
    exact NFA.mem_evalFrom_iff_exists.mpr ⟨f j, e ▸ hf i, tf j⟩
  · rw [NFA.eval, NFA.evalFrom_append]
    have e : g i = g j := congrArg Prod.snd eq
    exact NFA.mem_evalFrom_iff_exists.mpr ⟨g j, e ▸ hg i, tg j⟩

lemma splice (A : NFA α (Fin n)) (w : List α) (i j : ℕ)
    (e : A.eval (w.take i) = A.eval (w.take j)) :
    A.eval (w.take i ++ w.drop j) = A.eval w := by
  unfold NFA.eval at *
  rw [NFA.evalFrom_append, e, ← NFA.evalFrom_append, List.take_append_drop]

/-- For rejection, remember both complete reachable sets. -/
lemma finite_gap (A : NFA α (Fin n)) (B : NFA α (Fin m))
    (h : ∃ w, w ∉ A.accepts ∧ w ∉ B.accepts) :
    ∃ w : List α, w.length < 2 ^ (n + m) ∧ w ∉ A.accepts ∧ w ∉ B.accepts := by
  classical
  have count : Fintype.card (Set (Fin n) × Set (Fin m)) = 2 ^ (n + m) := by
    simp [pow_add]
  rw [← count]
  refine short_trace (fun w => w ∉ A.accepts ∧ w ∉ B.accepts) h ?_
  rintro w ⟨ha, hb⟩
  refine ⟨fun i => (A.eval (w.take i.val), B.eval (w.take i.val)), ?_⟩
  intro i j _ eq
  constructor
  · rintro ⟨s, hs, ht⟩
    rw [splice A w i.val j.val (congrArg Prod.fst eq)] at ht
    exact ha ⟨s, hs, ht⟩
  · rintro ⟨s, hs, ht⟩
    rw [splice B w i.val j.val (congrArg Prod.snd eq)] at ht
    exact hb ⟨s, hs, ht⟩

/-- Every reachable label overapproximates the entire set reached in A. -/
lemma containment (A : NFA α (Fin n)) (X : Fin m → Set (Fin n)) :
    let C := (⟨fun i a => {j | A.stepSet (X i) a ⊆ X j},
      {i | A.start ⊆ X i}, {i | Disjoint (X i) A.accept}⟩ : NFA α (Fin m))
    ∀ w i, i ∈ C.eval w → A.eval w ⊆ X i := by
  intro C w
  induction w using List.reverseRecOn with
  | nil => exact fun _ h => h
  | append_singleton w a ih =>
    intro i hi
    rw [NFA.eval_append_singleton] at hi ⊢
    obtain ⟨j, hj, hji⟩ := NFA.mem_stepSet.mp hi
    intro s hs
    obtain ⟨t, ht, he⟩ := NFA.mem_stepSet.mp hs
    exact (show A.stepSet (X j) a ⊆ X i from hji)
      (NFA.mem_stepSet.mpr ⟨t, ih j hj ht, he⟩)

lemma sound (A : NFA α (Fin n)) (X : Fin m → Set (Fin n)) :
    let C := (⟨fun i a => {j | A.stepSet (X i) a ⊆ X j},
      {i | A.start ⊆ X i}, {i | Disjoint (X i) A.accept}⟩ : NFA α (Fin m))
    ∀ w, w ∈ C.accepts → w ∉ A.accepts := by
  intro C w
  rintro ⟨i, hi, hiw⟩ ⟨s, hs, hsw⟩
  exact Set.disjoint_left.mp (show Disjoint (X i) A.accept from hi)
    (containment A X w i hiw hsw) hs

lemma joint_step (A : NFA α (Fin n)) (B : NFA α (Fin m)) (i j : Fin m)
    (a : α) (h : j ∈ B.step i a) :
    A.stepSet {s | ∃ w, s ∈ A.eval w ∧ i ∈ B.eval w} a ⊆
      {s | ∃ w, s ∈ A.eval w ∧ j ∈ B.eval w} := by
  intro s hs
  obtain ⟨t, ⟨w, ht, hi⟩, he⟩ := NFA.mem_stepSet.mp hs
  refine ⟨w ++ [a], ?_, ?_⟩
  · rw [NFA.eval_append_singleton]
    exact NFA.mem_stepSet.mpr ⟨t, ht, he⟩
  · rw [NFA.eval_append_singleton]
    exact NFA.mem_stepSet.mpr ⟨i, hi, h⟩

/-- Saturate a given complement on exactly its own state set. The witnesses
for the old machine still realize every membership in the new labels. -/
lemma saturate (A : NFA α (Fin n)) (B : NFA α (Fin m)) (h : B.accepts = A.acceptsᶜ) :
    ∃ X : Fin m → Set (Fin n),
      let C := (⟨fun i a => {j | A.stepSet (X i) a ⊆ X j},
        {i | A.start ⊆ X i}, {i | Disjoint (X i) A.accept}⟩ : NFA α (Fin m))
      C.accepts = A.acceptsᶜ ∧
      (∀ i s, s ∈ X i → ∃ w : List α, w.length < n * m ∧ s ∈ A.eval w ∧ i ∈ C.eval w) := by
  let X (i : Fin m) := {s | ∃ w, s ∈ A.eval w ∧ i ∈ B.eval w}
  let C := (⟨fun i a => {j | A.stepSet (X i) a ⊆ X j},
      {i | A.start ⊆ X i}, {i | Disjoint (X i) A.accept}⟩ : NFA α (Fin m))
  have reach (w : List α) : B.eval w ⊆ C.eval w := by
    induction w using List.reverseRecOn with
    | nil =>
      intro i hi
      change A.start ⊆ X i
      exact fun s hs => ⟨[], hs, hi⟩
    | append_singleton w a ih =>
      rw [NFA.eval_append_singleton, NFA.eval_append_singleton]
      intro j hj
      obtain ⟨i, hi, he⟩ := NFA.mem_stepSet.mp hj
      exact NFA.mem_stepSet.mpr ⟨i, ih hi, joint_step A B i j a he⟩
  have final : B.accept ⊆ C.accept := by
    intro i hi
    change Disjoint (X i) A.accept
    apply Set.disjoint_left.mpr
    rintro s ⟨w, hs, hw⟩ ha
    have hb : w ∈ B.accepts := ⟨i, hi, hw⟩
    rw [h] at hb
    exact (show w ∉ A.accepts from hb) ⟨s, ha, hs⟩
  refine ⟨X, ?_, ?_⟩
  · ext w
    refine ⟨sound A X w, ?_⟩
    rw [← h]
    rintro ⟨i, hi, hw⟩
    exact ⟨i, final hi, reach w hw⟩
  · intro i s hs
    obtain ⟨w, hl, ha, hb⟩ := short_joint A B s i hs
    exact ⟨w, hl, ha, reach w hb⟩

/-- The bounded test is exact, including for an empty state set. -/
lemma obstruction_iff (A : NFA α (Fin n)) (m : ℕ) :
    (∀ X : Fin m → Set (Fin n),
      let C := (⟨fun i a => {j | A.stepSet (X i) a ⊆ X j},
        {i | A.start ⊆ X i}, {i | Disjoint (X i) A.accept}⟩ : NFA α (Fin m))
      (∀ i s, s ∈ X i → ∃ w : List α, w.length < n * m ∧ s ∈ A.eval w ∧ i ∈ C.eval w) →
      ∃ w : List α, w.length < 2 ^ (n + m) ∧ w ∉ A.accepts ∧ w ∉ C.accepts) ↔
    ¬ ∃ B : NFA α (Fin m), B.accepts = A.acceptsᶜ := by
  constructor
  · rintro test ⟨B, hb⟩
    obtain ⟨X, he, hx⟩ := saturate A B hb
    obtain ⟨w, _, ha, hc⟩ := test X hx
    rw [he] at hc
    exact hc ha
  · intro no X C _
    apply finite_gap A C
    by_contra h
    apply no
    refine ⟨C, ?_⟩
    ext w
    refine ⟨sound A X w, ?_⟩
    intro ha
    by_contra hc
    exact h ⟨w, ha, hc⟩

/-- R covers the endpoints of any two runs once they have differed, even if
they later meet. Excluding pairs of finals forces uniqueness of the whole run. -/
lemma certified (A : NFA Bool (Fin n))
    (h : ∃ R : Fin n → Fin n → Prop,
        (∀ p ∈ A.start, ∀ q ∈ A.start, p ≠ q → R p q) ∧
        (∀ p q a s t, s ∈ A.step p a → t ∈ A.step q a →
          (R p q ∨ (p = q ∧ s ≠ t)) → R s t) ∧
        (∀ p ∈ A.accept, ∀ q ∈ A.accept, ¬ R p q)) : IsUFA A := by
  obtain ⟨R, starts, step, finals⟩ := h
  intro w r t hr ht
  obtain ⟨lr, sr, fr, er⟩ := hr
  obtain ⟨lt, st, ft, et⟩ := ht
  have trace (i : ℕ) (hi : i ≤ w.length) :
      R (r[i]'(by omega)) (t[i]'(by omega)) ∨
      ∀ j : ℕ, ∀ _hj : j ≤ i, r[j]'(by omega) = t[j]'(by omega) := by
    induction i with
    | zero =>
      by_cases he : r[0]'(by omega) = t[0]'(by omega)
      · right
        intro j hj
        obtain rfl : j = 0 := by omega
        exact he
      · exact Or.inl (starts _ sr _ st he)
    | succ i ih =>
      have hw : i < w.length := hi
      have go := step _ _ _ _ _ (er i hw) (et i hw)
      rcases ih (by omega) with diff | same
      · exact Or.inl (go (Or.inl diff))
      by_cases he : r[i+1]'(by omega) = t[i+1]'(by omega)
      · right
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with e | hlt
        · subst j
          exact he
        · exact same j (by omega)
      · exact Or.inl (go (Or.inr ⟨same i le_rfl, he⟩))
  have same := (trace w.length le_rfl).resolve_left (finals _ fr _ ft)
  apply List.ext_getElem (by omega)
  intro i _ _
  exact same i (by omega)

/-- A local simulation of one letter suffices at every code boundary. -/
lemma blocks (A : NFA α (Fin n)) (B : NFA β (Fin m)) (e : Fin n → Fin m)
    (code : α → List β) (step : ∀ i a, B.evalFrom {e i} (code a) = e '' (A.step i a))
    (w : List α) (S : Set (Fin n)) :
    B.evalFrom (e '' S) (w.flatMap code) = e '' A.evalFrom S w := by
  have block (T : Set (Fin n)) (a : α) :
      B.evalFrom (e '' T) (code a) = e '' A.stepSet T a := by
    ext t
    rw [NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, ht⟩
      rw [step] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      exact ⟨j, NFA.mem_stepSet.mpr ⟨i, hi, hj⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, hi, he⟩ := NFA.mem_stepSet.mp hj
      refine ⟨e i, ⟨i, hi, rfl⟩, ?_⟩
      rw [step]
      exact ⟨j, he, rfl⟩
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons, NFA.evalFrom_append, block, ih, NFA.evalFrom_cons]

/-- Pull a complement back along a block encoding without adding states.
No assumption about acceptance on malformed encodings is needed. -/
lemma pullback {r : ℕ} (A : NFA α (Fin n)) (B : NFA β (Fin r)) (e : Fin n → Fin r)
    (code : α → List β) (start : B.start = e '' A.start)
    (final : ∀ i, e i ∈ B.accept ↔ i ∈ A.accept)
    (step : ∀ i a, B.evalFrom {e i} (code a) = e '' (A.step i a))
    (D : NFA β (Fin m)) (h : D.accepts = B.acceptsᶜ) :
    ∃ E : NFA α (Fin m), E.accepts = A.acceptsᶜ := by
  let E : NFA α (Fin m) := ⟨fun i a => D.evalFrom {i} (code a), D.start, D.accept⟩
  have comp (w : List α) (S : Set (Fin m)) :
      E.evalFrom S w = D.evalFrom S (w.flatMap code) := by
    induction w generalizing S with
    | nil => rfl
    | cons a w ih =>
      have edge : E.stepSet S a = D.evalFrom S (code a) := by
        ext i
        rw [NFA.mem_stepSet, NFA.mem_evalFrom_iff_exists]
      rw [List.flatMap_cons, NFA.evalFrom_append, NFA.evalFrom_cons, ih, edge]
  refine ⟨E, ?_⟩
  ext w
  have coded : w.flatMap code ∈ B.accepts ↔ w ∈ A.accepts := by
    rw [NFA.mem_accepts, start, blocks A B e code step]
    constructor
    · rintro ⟨_, hi, i, hw, rfl⟩
      exact ⟨i, (final i).mp hi, hw⟩
    · rintro ⟨i, hi, hw⟩
      exact ⟨e i, (final i).mpr hi, i, hw, rfl⟩
  have dec : w ∈ E.accepts ↔ w.flatMap code ∈ D.accepts := by
    rw [NFA.mem_accepts, comp]
    rfl
  rw [dec, h]
  exact not_congr coded

/-- Finite extremal problem over one fixed alphabet. R is a local certificate
of unambiguity. The obstruction quantifies over subset labels alone. -/
def H1 : Prop :=
  ∃ k d : ℕ, 0 < k ∧ 0 < d ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ A : NFA (Fin k) (Fin n),
      (∃ R : Fin n → Fin n → Prop,
        (∀ p ∈ A.start, ∀ q ∈ A.start, p ≠ q → R p q) ∧
        (∀ p q a s t, s ∈ A.step p a → t ∈ A.step q a →
          (R p q ∨ (p = q ∧ s ≠ t)) → R s t) ∧
        (∀ p ∈ A.accept, ∀ q ∈ A.accept, ¬ R p q)) ∧
      ∀ m : ℕ, m ^ d < 2 ^ n → ∀ X : Fin m → Set (Fin n),
        let C := (⟨fun i a => {j | A.stepSet (X i) a ⊆ X j},
          {i | A.start ⊆ X i}, {i | Disjoint (X i) A.accept}⟩ : NFA (Fin k) (Fin m))
        (∀ i s, s ∈ X i →
          ∃ w : List (Fin k), w.length < n * m ∧ s ∈ A.eval w ∧ i ∈ C.eval w) →
        ∃ w : List (Fin k), w.length < 2 ^ (n + m) ∧ w ∉ A.accepts ∧ w ∉ C.accepts

/-- Local coding problem. Count true bits from 0 to k-1, then use false to
apply that letter and reset. A pair certificate can track equal counters. -/
def H2 : Prop :=
  ∀ k n : ℕ, 0 < k → ∀ A : NFA (Fin k) (Fin n),
    (∃ R : Fin n → Fin n → Prop,
      (∀ p ∈ A.start, ∀ q ∈ A.start, p ≠ q → R p q) ∧
      (∀ p q a s t, s ∈ A.step p a → t ∈ A.step q a →
        (R p q ∨ (p = q ∧ s ≠ t)) → R s t) ∧
      (∀ p ∈ A.accept, ∀ q ∈ A.accept, ¬ R p q)) →
    ∃ (B : NFA Bool (Fin (k * n))) (e : Fin n → Fin (k * n)),
      (∃ R : Fin (k * n) → Fin (k * n) → Prop,
        (∀ p ∈ B.start, ∀ q ∈ B.start, p ≠ q → R p q) ∧
        (∀ p q a s t, s ∈ B.step p a → t ∈ B.step q a →
          (R p q ∨ (p = q ∧ s ≠ t)) → R s t) ∧
        (∀ p ∈ B.accept, ∀ q ∈ B.accept, ¬ R p q)) ∧
      B.start = e '' A.start ∧ (∀ i, e i ∈ B.accept ↔ i ∈ A.accept) ∧
      ∀ i (a : Fin k), B.evalFrom {e i} (List.replicate a.val true ++ [false]) =
        e '' A.step i a

lemma convert_bound (k d n m : ℕ) (hk : 0 < k) (hd : 0 < d) (h : 2 ^ n ≤ m ^ d) :
    (2 : ℝ) ^ (1 / ((k : ℝ) * d) * ((k * n : ℕ) : ℝ)) ≤ (m : ℝ) := by
  have hh : (2 : ℝ) ^ n ≤ (m : ℝ) ^ d := by exact_mod_cast h
  have he : 1 / ((k : ℝ) * d) * ((k * n : ℕ) : ℝ) * d = (n : ℝ) := by
    push_cast
    field_simp
  by_contra! gt
  have lt := pow_lt_pow_left₀ gt (by positivity) hd.ne'
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (_ : ℝ)) d, ← Real.rpow_mul (by norm_num),
    he, Real.rpow_natCast] at lt
  exact (not_lt_of_ge hh) lt

theorem main : H1 → H2 → type_of% @OMA.S_ufa_complement_exponential.main := by
  rintro ⟨k, d, hk, hd, allN⟩ encode
  refine ⟨1 / ((k : ℝ) * d), by positivity, ?_⟩
  intro N
  obtain ⟨n, hn, A, cert, test⟩ := allN N
  obtain ⟨B, e, safe, start, final, step⟩ := encode k n hk A cert
  have size : n ≤ k * n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ k from hk)
  refine ⟨k * n, hn.trans size, B, certified B safe, ?_⟩
  intro m D comp
  apply convert_bound k d n m hk hd
  apply le_of_not_gt
  intro small
  exact (obstruction_iff A m).mp (test m small)
    (pullback A B e (fun a => List.replicate a.val true ++ [false]) start final step D comp)

end OMA.R_ufa_complement_exponential_R1
