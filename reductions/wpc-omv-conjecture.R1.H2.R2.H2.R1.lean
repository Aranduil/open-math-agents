import OMAReductions.R_wpc_omv_conjecture_R1_H2_R2
import Mathlib

-- Reduction wpc-omv-conjecture.R1.H2.R2.H2.R1 of step wpc-omv-conjecture.R1.H2.R2.H2
-- Credit: @kumagi

open OMA.S_wpc_omv_conjecture Finset
open scoped Classical

namespace OMA.R_wpc_omv_conjecture_R1_H2_R2_H2_R1

/-- Normalize the observable part of the initial state and the tape suffix
    for one fixed time horizon, simultaneously for all inputs. -/
def H1 : Prop := ∀ (a : OnlineWordRAM) (n w T B : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (s : State a.numRegs) (r : ℕ → Bool),
  (∀ i, s.reg i < 2 ^ w) → (∀ i, s.mem i < 2 ^ w) →
  (∃ U : Finset ℕ, U.card ≤ B ∧ ∀ i ∉ U, s.mem i = 0) →
  let A := (Fin a.numRegs → Fin (2 ^ w)) × (Fin (2 ^ w) → Fin (2 ^ w)) ×
    (Fin n → Bool) × (Fin T → Bool)
  let valid := fun d : A => (univ.filter fun i => (d.2.1 i).val ≠ 0).card ≤ B
  let trial := fun (d : A) (x : Fin n → Bool) =>
    (runPhase a w n M (some x) (fun i => if hi : i < T then d.2.2.2 ⟨i, hi⟩ else false) T
      { pc := a.roundEntry, reg := fun i => (d.1 i).val,
        mem := fun i => if hi : i < 2 ^ w then (d.2.1 ⟨i, hi⟩).val else 0,
        outBuf := fun i => if hi : i < n then d.2.2.1 ⟨i, hi⟩ else false,
        randPos := 0, halted := false }).1
  let good := fun (d : A) (x : Fin n → Bool) =>
    (trial d x).halted = true ∧ (fun i : Fin n => (trial d x).outBuf i.val) = boolMatVec M x
  ∃ d : A, valid d ∧ ∀ x : Fin n → Bool,
    let z := (runPhase a w n M (some x) r T { s with pc := a.roundEntry, halted := false }).1
    z.halted = true → (fun i : Fin n => z.outBuf i.val) = boolMatVec M x → good d x

/-- Worst-case lower bound against a uniform choice from a list of 6n
    finite advice records. Each trial has exactly the same time cap. -/
def H2 : Prop := ∀ (k : ℕ) (a : OnlineWordRAM) (N : ℕ),
  ∃ n : ℕ, N ≤ n ∧ 64 ≤ n ∧ ∃ M : Matrix (Fin n) (Fin n) Bool,
  let B := ⌊(n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))⌋₊
  let w := a.wordMult * (Nat.log2 n + 1)
  let T := 64 * (B + 1) / n + 1
  let A := (Fin a.numRegs → Fin (2 ^ w)) × (Fin (2 ^ w) → Fin (2 ^ w)) ×
    (Fin n → Bool) × (Fin T → Bool)
  let valid := fun d : A => (univ.filter fun i => (d.2.1 i).val ≠ 0).card ≤ B
  let trial := fun (d : A) (x : Fin n → Bool) =>
    (runPhase a w n M (some x) (fun i => if hi : i < T then d.2.2.2 ⟨i, hi⟩ else false) T
      { pc := a.roundEntry, reg := fun i => (d.1 i).val,
        mem := fun i => if hi : i < 2 ^ w then (d.2.1 ⟨i, hi⟩).val else 0,
        outBuf := fun i => if hi : i < n then d.2.2.1 ⟨i, hi⟩ else false,
        randPos := 0, halted := false }).1
  let good := fun (d : A) (x : Fin n → Bool) =>
    (trial d x).halted = true ∧ (fun i : Fin n => (trial d x).outBuf i.val) = boolMatVec M x
  ∀ f : Fin (6 * n) → {d : A // valid d}, ∃ x,
    2 * n ≤ (univ.filter fun i => ¬ good (f i).val x).card

/-- Repeated labels are precisely integer weights. -/
lemma integer_weights {X Y : Type} [Fintype X] (bad : Y → X → Prop)
    (h : ∀ m : ℕ, 0 < m → ∀ v : Fin m → X,
      ∃ y, 16 * (univ.filter fun j => bad y (v j)).card ≤ m)
    (W : X → ℕ) (hp : 0 < ∑ x, W x) :
    ∃ y, 16 * (∑ x, if bad y x then W x else 0) ≤ ∑ x, W x := by
  let L := Σ x, Fin (W x)
  have hc : Fintype.card L = ∑ x, W x := by simp [L, Fintype.card_sigma]
  let e := (Fintype.equivFin L).symm
  obtain ⟨y, hy⟩ := h _ (hc.symm ▸ hp : 0 < Fintype.card L) (fun j => (e j).1)
  have he := e.sum_comp (fun z : L => if bad y z.1 then (1 : ℕ) else 0)
  rw [Fintype.sum_sigma] at he
  have ht : (∑ x, ∑ _ : Fin (W x), if bad y x then (1 : ℕ) else 0) =
      ∑ x, if bad y x then W x else 0 := by
    apply sum_congr rfl
    intro x _
    by_cases h' : bad y x <;> simp [h']
  rw [ht, sum_boole, Nat.cast_id] at he
  refine ⟨y, ?_⟩
  rw [← he]
  exact hy.trans hc.le

/-- Doubling the weight at each miss grows total mass by a factor at most 17/16. -/
lemma mass {X Y : Type} [Fintype X] [Nonempty X] (bad : Y → X → Prop)
    (h : ∀ m : ℕ, 0 < m → ∀ v : Fin m → X,
      ∃ y, 16 * (univ.filter fun j => bad y (v j)).card ≤ m) (t : ℕ) :
    ∃ f : Fin t → Y,
      16 ^ t * (∑ x : X, 2 ^ (∑ i, if bad (f i) x then 1 else 0 : ℕ)) ≤
        17 ^ t * Fintype.card X := by
  induction t with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ t ih =>
    obtain ⟨f, hf⟩ := ih
    let W : X → ℕ := fun x : X => 2 ^ (∑ i, if bad (f i) x then 1 else 0 : ℕ)
    have hp : 0 < ∑ x, W x := sum_pos (by intro x _; unfold W; positivity) univ_nonempty
    obtain ⟨y, hy⟩ := integer_weights bad h W hp
    let g : Fin (t + 1) → Y := Fin.cons y f
    refine ⟨g, ?_⟩
    have he : (∑ x : X, 2 ^ (∑ i, if bad (g i) x then 1 else 0 : ℕ)) =
        (∑ x, W x) + (∑ x, if bad y x then W x else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [Fin.sum_univ_succ, pow_add]
      simp only [g, Fin.cons_zero, Fin.cons_succ, W]
      by_cases hx : bad y x <;> simp [hx, two_mul]
    rw [he, pow_succ, pow_succ, mul_assoc]
    have hl : 16 * ((∑ x, W x) + (∑ x, if bad y x then W x else 0)) ≤
        17 * ∑ x, W x := by omega
    exact (Nat.mul_le_mul_left _ hl).trans (by
      rw [mul_left_comm, mul_comm (17 ^ t), mul_assoc]
      exact Nat.mul_le_mul_left _ hf)

/-- A support bound linear in the bit length of the query. -/
lemma boost {Y : Type} {n : ℕ} (hn : 0 < n) (bad : Y → (Fin n → Bool) → Prop)
    (h : ∀ m : ℕ, 0 < m → ∀ v : Fin m → Fin n → Bool,
      ∃ y, 16 * (univ.filter fun j => bad y (v j)).card ≤ m) :
    ∃ f : Fin (6 * n) → Y, ∀ x, (univ.filter fun i => bad (f i) x).card < 2 * n := by
  obtain ⟨f, hf⟩ := mass bad h (6 * n)
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hf
  refine ⟨f, fun x => ?_⟩
  by_contra! hc
  have hs : 2 ^ (2 * n) ≤ ∑ z : Fin n → Bool, 2 ^ (∑ i, if bad (f i) z then 1 else 0 : ℕ) := by
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x))
    rw [sum_boole, Nat.cast_id]
    exact Nat.pow_le_pow_right (by decide) hc
  have ht := (Nat.mul_le_mul_left _ hs).trans hf
  have hl : (17 ^ 6 * 2 : ℕ) ^ n < (16 ^ 6 * 2 ^ 2) ^ n :=
    Nat.pow_lt_pow_left (by decide) hn.ne'
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hl
  exact (not_le_of_gt hl) ht

/-- A run that halts within T charged steps has the same terminal state
    at budget T, whether this increases or decreases its original budget. -/
lemma change_cap (a : OnlineWordRAM) (n w : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (x : Fin n → Bool) (r : ℕ → Bool) (b : ℕ) (s : State a.numRegs) (T : ℕ)
    (hh : (runPhase a w n M (some x) r b s).1.halted = true)
    (ht : b - (runPhase a w n M (some x) r b s).2 ≤ T) :
    (runPhase a w n M (some x) r T s).1 = (runPhase a w n M (some x) r b s).1 := by
  induction b generalizing s T with
  | zero =>
    simp only [runPhase] at hh
    cases T <;> simp [runPhase, hh]
  | succ b ih =>
    by_cases h : s.halted = true
    · cases T <;> simp [runPhase, h]
    simp only [runPhase, if_neg h] at ht hh ⊢
    have hrem : (runPhase a w n M (some x) r b (step a w n M (some x) r s)).2 ≤ b := by
      generalize step a w n M (some x) r s = u
      clear ht hh ih
      induction b generalizing u with
      | zero => simp [runPhase]
      | succ b ih =>
        rw [runPhase]
        split
        · exact le_rfl
        · exact (ih _).trans (Nat.le_succ _)
    cases T with
    | zero => omega
    | succ T =>
      rw [runPhase, if_neg h]
      exact ih _ T hh (by omega)

/-- The union of erroneous and over-cap runs occupies at most 1/16 of the labels. -/
lemma trim {m n B : ℕ} (hn : 64 ≤ n) (cost : Fin m → ℕ) (fail : Fin m → Prop)
    (he : n * (univ.filter fail).card < 2 * m)
    (hc : n * (∑ i, cost i) < 2 * (B + 1) * m) :
    16 * (univ.filter fun i => fail i ∨ 64 * (B + 1) / n + 1 ≤ cost i).card ≤ m := by
  let T := 64 * (B + 1) / n + 1
  let L := univ.filter fun i => T ≤ cost i
  have hs : L.card * T ≤ ∑ i, cost i := calc
    _ = ∑ _i ∈ L, T := by simp
    _ ≤ ∑ i ∈ L, cost i := sum_le_sum (fun i hi => (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have ht : 64 * (B + 1) ≤ n * T :=
    (Nat.lt_mul_div_succ _ (show 0 < n by omega)).le
  have hb : 32 * L.card ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * (B + 1) by omega)
    calc
      _ = 64 * (B + 1) * L.card := by ring
      _ ≤ n * T * L.card := Nat.mul_le_mul_right _ ht
      _ = n * (L.card * T) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hs).trans hc.le
  have ha := (Nat.mul_le_mul_right _ hn).trans he.le
  have hu : (univ.filter fun i => fail i ∨ 64 * (B + 1) / n + 1 ≤ cost i) =
      univ.filter fail ∪ L := by ext; simp [L, T]
  rw [hu]
  have := card_union_le (univ.filter fail) L
  omega

theorem main : H1 → H2 → OMA.R_wpc_omv_conjecture_R1_H2_R2.H2 := by
  intro normalize hard k a N
  obtain ⟨n, hn, h64, M, hM⟩ := hard k a N
  have hn0 : 0 < n := by omega
  refine ⟨n, hn, hn0, M, ?_⟩
  let B := ⌊(n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))⌋₊
  let w := a.wordMult * (Nat.log2 n + 1)
  let T := 64 * (B + 1) / n + 1
  let A := (Fin a.numRegs → Fin (2 ^ w)) × (Fin (2 ^ w) → Fin (2 ^ w)) ×
    (Fin n → Bool) × (Fin T → Bool)
  let valid := fun d : A => (univ.filter fun i => (d.2.1 i).val ≠ 0).card ≤ B
  let trial := fun (d : A) (x : Fin n → Bool) =>
    (runPhase a w n M (some x) (fun i => if hi : i < T then d.2.2.2 ⟨i, hi⟩ else false) T
      { pc := a.roundEntry, reg := fun i => (d.1 i).val,
        mem := fun i => if hi : i < 2 ^ w then (d.2.1 ⟨i, hi⟩).val else 0,
        outBuf := fun i => if hi : i < n then d.2.2.1 ⟨i, hi⟩ else false,
        randPos := 0, halted := false }).1
  let good := fun (d : A) (x : Fin n → Bool) =>
    (trial d x).halted = true ∧ (fun i : Fin n => (trial d x).outBuf i.val) = boolMatVec M x
  let bad := fun (d : {d : A // valid d}) (x : Fin n → Bool) => ¬ good d.val x
  by_contra hnone
  have weak : ∀ m : ℕ, 0 < m → ∀ v : Fin m → Fin n → Bool,
      ∃ d, 16 * (univ.filter fun i => bad d (v i)).card ≤ m := by
    intro m hm v
    by_contra hmiss
    apply hnone
    refine ⟨m, v, hm, ?_⟩
    intro _ _ s b r hreg hmem hsup
    let u : State a.numRegs := { s with pc := a.roundEntry, halted := false }
    let z := fun i => runPhase a w n M (some (v i)) r b u
    let ok := fun i => (z i).1.halted &&
      decide ((fun j : Fin n => (z i).1.outBuf j.val) = boolMatVec M (v i))
    let cost := fun i => b - (z i).2
    change n * (univ.filter fun i => ¬ ok i = true).card < 2 * m →
      2 * (B + 1) * m ≤ n * ∑ i, cost i
    intro he
    by_contra! hc
    obtain ⟨U, hU, hzero⟩ := hsup
    obtain ⟨d, hd, hsim⟩ := normalize a n w T B M s r hreg hmem
      ⟨U, (Nat.le_add_right _ b).trans hU, hzero⟩
    let D : {d : A // valid d} := ⟨d, hd⟩
    have hs : (univ.filter fun i => bad D (v i)) ⊆
        (univ.filter fun i => (¬ ok i = true) ∨ T ≤ cost i) := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra! h
      obtain ⟨hok, ht⟩ := h
      simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      have eq : (runPhase a w n M (some (v i)) r T u).1 = (z i).1 :=
        change_cap a n w M (v i) r b u T hok.1 ht.le
      apply (mem_filter.mp hi).2
      apply hsim (v i)
      · exact (congrArg State.halted eq).trans hok.1
      · exact (congrArg (fun z : State a.numRegs => fun i : Fin n => z.outBuf i.val) eq).trans hok.2
    have hh := trim h64 cost (fun i => ¬ ok i = true) (by
      convert he using 3
      all_goals first | rfl | apply filter_congr_decidable) hc
    refine hmiss ⟨D, (Nat.mul_le_mul_left _ (card_le_card hs)).trans ?_⟩
    convert hh using 3
    all_goals first | rfl | (ext i; simp only [mem_filter, T])
  obtain ⟨f, hf⟩ := boost hn0 bad (by
    intro m hm v
    obtain ⟨d, hd⟩ := weak m hm v
    refine ⟨d, ?_⟩
    convert hd using 3
    all_goals first | rfl | apply filter_congr_decidable)
  obtain ⟨x, hx⟩ := hM f
  apply not_le_of_gt (hf x)
  convert hx using 3
  all_goals rfl

end OMA.R_wpc_omv_conjecture_R1_H2_R2_H2_R1
