import OMAStatements.S_arxiv_2004_00516
import Mathlib

namespace OMA.R_arxiv_2004_00516_R1

open OMA.S_arxiv_2004_00516 Mealy

/-- A finite word test for each pair of states in a linear-sized family. -/
def H1 : Prop :=
  ∀ n s : ℕ, 2 ≤ n → 0 < s → ∀ A : Mealy n (Fin s),
    (∀ q, Function.Bijective (A.emit q)) → A.StronglySynchronizing →
    (∀ q, A.Forced q) → A.HasInfiniteOrder →
    ∀ m : ℕ, ∃ f : Fin (max 1 m) → PowerStates (Fin s) m,
      (∀ i, (A.power m).Forced (f i)) ∧
      ∀ i j, i ≠ j → ∃ w, (A.power m).read (f i) w ≠ (A.power m).read (f j) w

/-- After adding a fixed block, each distinct core action can be assigned two
    forced states, with the old action and the bit recoverable from their outputs. -/
def H2 : Prop :=
  ∀ n s : ℕ, 2 ≤ n → 0 < s → ∀ A : Mealy n (Fin s),
    (∀ q, Function.Bijective (A.emit q)) → A.StronglySynchronizing →
    (∀ q, A.Forced q) → A.HasInfiniteOrder →
    ∃ d : ℕ, 0 < d ∧ ∀ m : ℕ,
      ∃ f : Fin 2 × Set.range (fun q : {q // (A.power m).Forced q} =>
          (A.power m).read q.val) → PowerStates (Fin s) (m + d),
        (∀ i, (A.power (m + d)).Forced (f i)) ∧
        ∀ i j, i ≠ j → ∃ w,
          (A.power (m + d)).read (f i) w ≠ (A.power (m + d)).read (f j) w

lemma countTests {n s m : ℕ} (A : Mealy n (Fin s)) {I : Type}
    (f : I → PowerStates (Fin s) m) (hf : ∀ i, (A.power m).Forced (f i))
    (ht : ∀ i j, i ≠ j → ∃ w, (A.power m).read (f i) w ≠ (A.power m).read (f j) w) :
    Nat.card I ≤ (A.power m).minCoreSize := by
  have fin (k : ℕ) : Finite (PowerStates (Fin s) k) := by
    induction k with
    | zero => simp only [PowerStates]; infer_instance
    | succ k ih => simp only [PowerStates]; infer_instance
  let := fin m
  let g := fun q : {q // (A.power m).Forced q} => (A.power m).read q.val
  let : Finite (Set.range g) := Set.finite_coe_iff.mpr (Set.finite_range g)
  let e : I → Set.range g := fun i => ⟨_, ⟨⟨f i, hf i⟩, rfl⟩⟩
  apply Nat.card_le_card_of_injective e
  intro i j hij
  by_contra h
  obtain ⟨w, hw⟩ := ht i j h
  exact hw (congrFun (congrArg Subtype.val hij) w)

lemma growth (u : ℕ → ℕ) (hu : ∀ m, 1 ≤ u m) (d : ℕ) (hd : 0 < d)
    (step : ∀ m, 2 * u m ≤ u (m + d)) :
    ∃ c b : ℝ, 0 < c ∧ 1 < b ∧ ∀ m : ℕ, c * b ^ m ≤ (u m : ℝ) := by
  let b := (2 : ℝ) ^ (1 / (d : ℝ))
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by positivity)
  have powd : b ^ d = 2 := by
    unfold b
    rw [← Real.rpow_mul_natCast (by norm_num), div_mul_cancel₀ _ (by positivity),
      Real.rpow_one]
  refine ⟨1 / 2, b, by norm_num, hb, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m ≤ d
    · have hm := pow_le_pow_right₀ hb.le h
      have h1 : (1 : ℝ) ≤ u m := by exact_mod_cast hu m
      linarith
    · have hp := ih (m - d) (by omega)
      have hs := step (m - d)
      rw [Nat.sub_add_cancel (by omega : d ≤ m)] at hs
      have hs' : 2 * (u (m - d) : ℝ) ≤ u m := by exact_mod_cast hs
      have he : b ^ m = b ^ (m - d) * 2 := by
        rw [← powd, ← pow_add, Nat.sub_add_cancel (by omega : d ≤ m)]
      rw [he]
      linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2004_00516.main := by
  intro h₁ h₂ n s hn hs A he hsyn hf ho
  have lin (m : ℕ) : max 1 m ≤ (A.power m).minCoreSize := by
    obtain ⟨f, h, t⟩ := h₁ n s hn hs A he hsyn hf ho m
    simpa only [Nat.card_fin] using countTests A f h t
  refine ⟨fun m => (le_max_right _ _).trans (lin m), ?_⟩
  obtain ⟨d, hd, step⟩ := h₂ n s hn hs A he hsyn hf ho
  apply growth (fun m => (A.power m).minCoreSize)
    (fun m => (le_max_left _ _).trans (lin m)) d hd
  intro m
  obtain ⟨f, h, t⟩ := step m
  simpa only [Nat.card_prod, Nat.card_fin, minCoreSize] using countTests A f h t

end OMA.R_arxiv_2004_00516_R1
