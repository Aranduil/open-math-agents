import OMAStatements.S_bb25_root_three

-- Reduction bb25-root-three.R1 of BB(2,5): does a machine whose work grows by 1+sqrt(3) per cell ever halt?
-- Credit: @thatoneguy006
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
-- Credits: @SirMacke (#3084588) for the cell transducer, @perturbedmuffin
-- (#3162793) for wall measurements, @yaosio (#3306575) for the paired sweep
-- and the state at time 97, and @isaiahadams7 for the original tape audit.
-- https://github.com/yaosio/open-math-agents/tree/cs-open-research/research/cs/bb25-root-three

namespace OMA.R_bb25_root_three_R1

open OMA.S_bb25_root_three
open Symbol

/-- Soundness of the elementary transducer rules. An event E q X Y
enters X in state q and exits one cell left in state A, leaving Y to the right.
The first two rules describe growth at a blank right boundary. -/
def H1 : Prop :=
  ∃ E : State → List Symbol → List Symbol → Prop,
    (∀ q X Y, E q X Y → ∀ (t : ℕ) (L : List Symbol),
      run t = some ⟨q, L, X.headD s0, X.tail⟩ →
      ∃ u, t < u ∧ run u = some ⟨.A, L.tail, L.headD s0, Y⟩) ∧
    E .A [] [s4, s3] ∧ E .B [s4] [s4, s3] ∧
      (∀ X Y, E .B X Y → E .A (s1 :: X) (s3 :: Y)) ∧
      (∀ X, E .A (s3 :: X) (s4 :: X)) ∧
      (∀ X, E .A (s4 :: X) (s1 :: X)) ∧
      (∀ X Y, E .A X Y → E .B (s1 :: X) (s4 :: Y)) ∧
      (∀ X Y, E .A X Y → E .B (s3 :: X) (s1 :: Y)) ∧
      (∀ X Y Z, E .B X Y → E .B Y Z → E .B (s4 :: X) (s3 :: Z))

/-- Productivity on the four-cell suffix. Only derivations from the eight
rules are available. The input is the periodic sequence BBABAB. -/
def H2 : Prop :=
  ∀ E : State → List Symbol → List Symbol → Prop,
    (E .A [] [s4, s3] ∧ E .B [s4] [s4, s3] ∧
      (∀ X Y, E .B X Y → E .A (s1 :: X) (s3 :: Y)) ∧
      (∀ X, E .A (s3 :: X) (s4 :: X)) ∧
      (∀ X, E .A (s4 :: X) (s1 :: X)) ∧
      (∀ X Y, E .A X Y → E .B (s1 :: X) (s4 :: Y)) ∧
      (∀ X Y, E .A X Y → E .B (s3 :: X) (s1 :: Y)) ∧
      (∀ X Y Z, E .B X Y → E .B Y Z → E .B (s4 :: X) (s3 :: Z))) →
    ∃ W : ℕ → List Symbol, W 0 = [s3, s4, s1, s3] ∧
      ∀ i, ∃ P Q R S T, E .B (W i) P ∧ E .B P Q ∧ E .A Q R ∧
        E .B R S ∧ E .A S T ∧ E .B T (W (i + 1))

lemma hop {t : ℕ} {x y : Cfg} (hit : run t = some x) (h : step x = some y) :
    run (t + 1) = some y := by
  rw [run, hit]
  exact h

/-- Reading through k copies of 31 emits the same input B on the suffix,
and leaves k copies of 13 on the return. -/
lemma cross (E : State → List Symbol → List Symbol → Prop)
    (a1 : ∀ X Y, E .B X Y → E .A (s1 :: X) (s3 :: Y))
    (b3 : ∀ X Y, E .A X Y → E .B (s3 :: X) (s1 :: Y))
    (k : ℕ) (X Y : List Symbol) (e : E .B X Y) :
    E .B ((List.replicate k [s3, s1]).flatten ++ X) ((List.replicate k [s1, s3]).flatten ++ Y) := by
  induction k with
  | zero => simpa using e
  | succ k ih =>
    simpa [List.replicate_succ] using b3 _ _ (a1 _ _ ih)

lemma rotate_pairs (k : ℕ) (Y : List Symbol) :
    s3 :: ((List.replicate k [s1, s3]).flatten ++ Y) = (List.replicate k [s3, s1]).flatten ++ s3 :: Y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun W => s3 :: s1 :: W) ih

lemma grow_pairs (k : ℕ) (Y : List Symbol) :
    (List.replicate (k + 1) [s3, s1]).flatten ++ Y = (List.replicate k [s3, s1]).flatten ++ s3 :: s1 :: Y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun W => s3 :: s1 :: W) ih

/-- One physical traversal, in either phase of the wall. -/
lemma pass_wall (E : State → List Symbol → List Symbol → Prop)
    (sound : ∀ q X Y, E q X Y → ∀ (t : ℕ) (L : List Symbol),
      run t = some ⟨q, L, X.headD s0, X.tail⟩ →
      ∃ u, t < u ∧ run u = some ⟨.A, L.tail, L.headD s0, Y⟩)
    (a1 : ∀ X Y, E .B X Y → E .A (s1 :: X) (s3 :: Y))
    (b3 : ∀ X Y, E .A X Y → E .B (s3 :: X) (s1 :: Y))
    (k t : ℕ) (X Y : List Symbol) (e : E .B X Y)
    (start : run t = some ⟨.A, [], s0, s3 :: s4 :: ((List.replicate k [s3, s1]).flatten ++ X)⟩) :
    ∃ u, t < u ∧ run u = some ⟨.A, [], s0, s3 :: s4 :: ((List.replicate k [s3, s1]).flatten ++ s3 :: Y)⟩ := by
  let R := (List.replicate k [s3, s1]).flatten ++ X
  have h₁ : run (t + 1) = some ⟨.B, [s1], s3, s4 :: R⟩ := hop start rfl
  have h₂ : run (t + 2) = some ⟨.A, [s4, s1], s4, R⟩ := hop h₁ rfl
  have h₃ : run (t + 3) = some ⟨.A, [s1], s4, s1 :: R⟩ := hop h₂ rfl
  have h₄ : run (t + 4) = some ⟨.A, [], s1, s1 :: s1 :: R⟩ := hop h₃ rfl
  have h₅ : run (t + 5) = some ⟨.B, [s2], s1, s1 :: R⟩ := hop h₄ rfl
  have h₆ : run (t + 6) = some ⟨.A, [s3, s2], s1, R⟩ := hop h₅ rfl
  have h₇ : run (t + 7) = some ⟨.B, [s2, s3, s2], R.headD s0, R.tail⟩ := hop h₆ rfl
  obtain ⟨v, later, back⟩ :=
    sound .B _ _ (cross E a1 b3 k X Y e) (t + 7) [s2, s3, s2] h₇
  let Z := (List.replicate k [s1, s3]).flatten ++ Y
  have p : run (v + 1) = some ⟨.A, [s2], s3, s3 :: Z⟩ := hop back rfl
  have q : run (v + 2) = some ⟨.A, [], s2, s4 :: s3 :: Z⟩ := hop p rfl
  have r : run (v + 3) = some ⟨.A, [], s0, s3 :: s4 :: s3 :: Z⟩ := hop q rfl
  refine ⟨v + 3, by omega, ?_⟩
  rw [← rotate_pairs k Y]
  exact r

/-- The symbol at the interface toggles 4 to 3 and back. Two
traversals implement two B events while adding exactly one wall pair. -/
lemma pair_wall (E : State → List Symbol → List Symbol → Prop)
    (sound : ∀ q X Y, E q X Y → ∀ (t : ℕ) (L : List Symbol),
      run t = some ⟨q, L, X.headD s0, X.tail⟩ →
      ∃ u, t < u ∧ run u = some ⟨.A, L.tail, L.headD s0, Y⟩)
    (rules : E .A [] [s4, s3] ∧ E .B [s4] [s4, s3] ∧
      (∀ X Y, E .B X Y → E .A (s1 :: X) (s3 :: Y)) ∧
      (∀ X, E .A (s3 :: X) (s4 :: X)) ∧
      (∀ X, E .A (s4 :: X) (s1 :: X)) ∧
      (∀ X Y, E .A X Y → E .B (s1 :: X) (s4 :: Y)) ∧
      (∀ X Y, E .A X Y → E .B (s3 :: X) (s1 :: Y)) ∧
      (∀ X Y Z, E .B X Y → E .B Y Z → E .B (s4 :: X) (s3 :: Z)))
    (k t : ℕ) (X Y Z : List Symbol) (e : E .B X Y) (d : E .B Y Z)
    (start : run t = some ⟨.A, [], s0, s3 :: s4 :: ((List.replicate k [s3, s1]).flatten ++ s4 :: X)⟩) :
    ∃ u, t < u ∧ run u = some ⟨.A, [], s0, s3 :: s4 :: ((List.replicate (k + 1) [s3, s1]).flatten ++ s4 :: Z)⟩ := by
  obtain ⟨_, _, a1, a3, _, _, b3, b4⟩ := rules
  obtain ⟨v, hv, first⟩ := pass_wall E sound a1 b3 k t _ _ (b4 _ _ _ e d) start
  obtain ⟨u, hu, second⟩ :=
    pass_wall E sound a1 b3 k v _ _ (b3 _ _ (a3 Z)) first
  refine ⟨u, by omega, ?_⟩
  rw [grow_pairs]
  exact second

/-- The three-cell prefix 114 is restored after nine B events.
Its intermediate values are 433, 341, 111, 434, 343, 113, 431 and 344.
Only six events reach the remaining suffix. -/
lemma nine (E : State → List Symbol → List Symbol → Prop) (rules : E .A [] [s4, s3] ∧ E .B [s4] [s4, s3] ∧
      (∀ X Y, E .B X Y → E .A (s1 :: X) (s3 :: Y)) ∧
      (∀ X, E .A (s3 :: X) (s4 :: X)) ∧
      (∀ X, E .A (s4 :: X) (s1 :: X)) ∧
      (∀ X Y, E .A X Y → E .B (s1 :: X) (s4 :: Y)) ∧
      (∀ X Y, E .A X Y → E .B (s3 :: X) (s1 :: Y)) ∧
      (∀ X Y Z, E .B X Y → E .B Y Z → E .B (s4 :: X) (s3 :: Z)))
    (X Y : List Symbol) (block : ∃ P Q R S T, E .B X P ∧ E .B P Q ∧ E .A Q R ∧
        E .B R S ∧ E .A S T ∧ E .B T Y) :
    ∃ U₁ U₂ U₃ U₄ U₅ U₆ U₇ U₈,
      E .B (s1 :: s1 :: s4 :: X) U₁ ∧ E .B U₁ U₂ ∧ E .B U₂ U₃ ∧
      E .B U₃ U₄ ∧ E .B U₄ U₅ ∧ E .B U₅ U₆ ∧ E .B U₆ U₇ ∧ E .B U₇ U₈ ∧
      E .B U₈ (s1 :: s1 :: s4 :: Y) := by
  obtain ⟨_, _, a1, a3, a4, b1, b3, b4⟩ := rules
  obtain ⟨P, Q, R, S, T, e₁, e₂, e₃, e₄, e₅, e₆⟩ := block
  exact ⟨s4 :: s3 :: s3 :: Q, s3 :: s4 :: s1 :: Q, s1 :: s1 :: s1 :: Q,
    s4 :: s3 :: s4 :: R, s3 :: s4 :: s3 :: S, s1 :: s1 :: s3 :: S,
    s4 :: s3 :: s1 :: T, s3 :: s4 :: s4 :: Y,
    b1 _ _ (a1 _ _ (b4 _ _ _ e₁ e₂)),
    b4 _ _ _ (b3 _ _ (a3 Q)) (b1 _ _ (a4 Q)),
    b3 _ _ (a4 (s1 :: Q)),
    b1 _ _ (a1 _ _ (b1 _ _ e₃)),
    b4 _ _ _ (b3 _ _ (a4 R)) (b1 _ _ (a1 _ _ e₄)),
    b3 _ _ (a4 (s3 :: S)),
    b1 _ _ (a1 _ _ (b3 _ _ e₅)),
    b4 _ _ _ (b3 _ _ (a1 _ _ e₆)) (b1 _ _ (a3 Y)),
    b3 _ _ (a4 (s4 :: Y))⟩

set_option maxRecDepth 4096 in
lemma start97 : run 97 = some ⟨.A, [], s0,
    [s3, s4, s3, s1, s4, s1, s1, s4, s3, s4, s1, s3]⟩ := by
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_bb25_root_three.main := by
  rintro ⟨E, sound, rules⟩ supply n stop
  obtain ⟨W, initial, blocks⟩ := supply E rules
  have records (j : ℕ) : ∃ t k i : ℕ, j ≤ t ∧
      run t = some ⟨.A, [], s0, s3 :: s4 :: ((List.replicate k [s3, s1]).flatten ++ s4 :: s1 :: s1 :: s4 :: W i)⟩ := by
    induction j with
    | zero =>
      refine ⟨97, 1, 0, by decide, ?_⟩
      rw [initial]
      exact start97
    | succ j ih =>
      obtain ⟨t, k, i, ht, start⟩ := ih
      obtain ⟨_, _, _, _, _, _, _, _, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ :=
        nine E rules _ _ (blocks i)
      obtain ⟨_, _, _, _, _, _, _, _, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ :=
        nine E rules _ _ (blocks (i + 1))
      have pair := pair_wall E sound rules
      obtain ⟨t₁, h₁, r₁⟩ := pair _ _ _ _ _ a₁ a₂ start
      obtain ⟨t₂, h₂, r₂⟩ := pair _ _ _ _ _ a₃ a₄ r₁
      obtain ⟨t₃, h₃, r₃⟩ := pair _ _ _ _ _ a₅ a₆ r₂
      obtain ⟨t₄, h₄, r₄⟩ := pair _ _ _ _ _ a₇ a₈ r₃
      obtain ⟨t₅, h₅, r₅⟩ := pair _ _ _ _ _ a₉ b₁ r₄
      obtain ⟨t₆, h₆, r₆⟩ := pair _ _ _ _ _ b₂ b₃ r₅
      obtain ⟨t₇, h₇, r₇⟩ := pair _ _ _ _ _ b₄ b₅ r₆
      obtain ⟨t₈, h₈, r₈⟩ := pair _ _ _ _ _ b₆ b₇ r₇
      obtain ⟨t₉, h₉, r₉⟩ := pair _ _ _ _ _ b₈ b₉ r₈
      exact ⟨t₉, k + 9, i + 2, by omega, r₉⟩
  obtain ⟨t, _, _, ht, hit⟩ := records n
  have stays (k : ℕ) : run (n + k) = none := by
    induction k with
    | zero => exact stop
    | succ k ih =>
      rw [show n + (k + 1) = n + k + 1 by omega, run, ih]
      rfl
  have dead := stays (t - n)
  rw [show n + (t - n) = t by omega, hit] at dead
  cases dead

end OMA.R_bb25_root_three_R1
