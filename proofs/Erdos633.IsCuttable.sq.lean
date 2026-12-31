import FormalConjectures.ErdosProblems.«633»

open Affine

/-
Based on the accepted upstream proof (original solution by @ArcaneSgtPepper) and @ashikul's shared barycentric-membership
lemma in https://github.com/lefttosolve2/open-math-agents/pull/174646.
This version additionally combines the containment inequalities and clears the
positive common denominator before polynomial arithmetic.
For upright tiles, clip the grid indices to the last row. The same coordinate
formula then covers both the ordinary cells and the outer boundary.
Further shortening: the homothety definition is inlined into `f`,
the two facts about `r` are bundled into one `hr`, `sw` is inlined, `u`/`v` are proved by
`norm_cast` and `omega`, `setInterior_map` is folded into a single `simp only`, and the
`Nat.pos_of_ne_zero` cast is replaced by `Nat.cast_ne_zero`.  Statement unchanged:
`type_of% @Erdos633.IsCuttable.sq`.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2dbb70a9b968e4c145daed15a1a8611cc9003d53/proofs/Erdos633.IsCuttable.sq.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/90f218313b4e6e08b221b456d9a01244ee41e23f/proofs/Erdos633.IsCuttable.sq.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/44d8a2b9aea7b78f8bc35a7f6a6483af73168c89/proofs/Erdos633.IsCuttable.sq.lean
open scoped EuclideanGeometry

variable (T : Triangle ℝ ℝ²) (x y : ℝ)

noncomputable def b : ℝ² :=
  (1 - x - y) • T.points 0 + x • T.points 1 + y • T.points 2

lemma bc : b T x y = Finset.univ.affineCombination ℝ T.points ![1 - x - y, x, y] := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_three]; ring)]
  simp [b, Fin.sum_univ_three]

lemma mems (p : ℝ²) :
    (p ∈ T.closedInterior ↔ ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ p = b T x y) ∧
    (p ∈ T.interior ↔ ∃ x y, 0 < x ∧ 0 < y ∧ x + y < 1 ∧ p = b T x y) := by
  constructor <;> (
    constructor
    · rintro ⟨w, hw, hwI, rfl⟩
      rw [Fin.sum_univ_three] at hw
      refine ⟨w 1, w 2, (hwI 1).1, (hwI 2).1, by linarith [(hwI 0).1], ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by rw [Fin.sum_univ_three]; exact hw)]
      simp [b, Fin.sum_univ_three, show w 0 = 1 - w 1 - w 2 by linarith]
    · rintro ⟨x, y, hx, hy, hxy, rfl⟩
      refine ⟨![1 - x - y, x, y], by simp [Fin.sum_univ_three]; ring, fun i => ?_, (bc T x y).symm⟩
      fin_cases i <;> constructor <;> simp <;> linarith)

theorem OMA.solution : type_of% @Erdos633.IsCuttable.sq := by
  intro n T hn
  have N : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let r (a c : ℕ) : ℝ := if a + c < n then 1 / n else -(1 / n)
  let α (a c : ℕ) : ℝ := if a + c < n then (a : ℝ) / n else ((n : ℝ) - a) / n
  let β (a c : ℕ) : ℝ := if a + c < n then (c : ℝ) / n else ((n : ℝ) - c) / n
  have hr (a c : ℕ) : r a c ≠ 0 ∧ |r a c| = 1 / n := by
    dsimp [r]; split_ifs <;> simp [N]
  let f (a c : ℕ) : ℝ² →ᵃ[ℝ] ℝ² :=
    ⟨fun p => r a c • p + ((1 - r a c) • T.points 0 + α a c • (T.points 1 - T.points 0) +
      β a c • (T.points 2 - T.points 0)), r a c • LinearMap.id, fun _ _ => by simp [smul_add]; abel⟩
  have F (a c) : Function.Injective (f a c) := fun p q h =>
    smul_right_injective _ (hr a c).1 (add_right_cancel h)
  have H (a c : ℕ) (x y : ℝ) : f a c (b T x y) = b T (r a c * x + α a c) (r a c * y + β a c) := by
    dsimp [f, b]; module
  let U (k : Fin n × Fin n) : Triangle ℝ ℝ² := T.map (f k.1 k.2) (F k.1 k.2)
  have B {x y x' y'} (h : b T x y = b T x' y') : x = x' ∧ y = y' := by
    rw [bc, bc] at h
    have k := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ T.points).1 T.independent _ _
      (by simp [Fin.sum_univ_three]; ring) (by simp [Fin.sum_univ_three]; ring) h
    exact ⟨congrFun k 1, congrFun k 2⟩
  let e : Fin (n ^ 2) ≃ Fin n × Fin n := (finCongr (sq n)).trans finProdFinEquiv.symm
  refine ⟨fun k => U (e k), fun k l i j => ?_, fun k l w => ?_, ?_⟩
  · simp [U, f, edist_dist, dist_smul₀, hr]
  · dsimp only
    rw [Set.disjoint_left]
    intro p hp hp'
    have D := e.injective.ne w
    simp only [U, Simplex.interior, Simplex.setInterior_map] at hp hp'
    rcases hp with ⟨q, hq, rfl⟩; rcases hp' with ⟨q', hq', heq⟩
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := (mems T q).2.1 hq
    obtain ⟨s', t', hs', ht', hst', rfl⟩ := (mems T q').2.1 hq'
    rw [H, H] at heq
    obtain ⟨d, z⟩ := B heq
    have u {i j : ℕ} (a : (i : ℝ) < j + 1) (b : (j : ℝ) < i + 1) : i = j := by
      norm_cast at a b; omega
    have v (i j : ℕ) (a : (i : ℝ) + j < n) (b : (n : ℝ) < i + j + 2) :
        (i : ℝ) + j + 1 = n := by
      norm_cast at a b ⊢; omega
    dsimp [r, α, β] at d z
    split_ifs at d z <;> field_simp [N] at d z
    all_goals first
      | solve | apply D; apply Prod.ext <;> apply Fin.ext <;> apply u <;> linarith
      | have := v (e k).1 (e l).1 (by linarith) (by linarith)
        have := v (e k).2 (e l).2 (by linarith) (by linarith)
        linarith
  · rw [e.surjective.iUnion_comp (fun k => (U k).closedInterior)]
    ext p; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨⟨⟨a, ha⟩, ⟨c, hc⟩⟩, hk⟩
      simp only [U, Simplex.closedInterior, Simplex.setInterior_map] at hk
      rcases hk with ⟨q, hq, rfl⟩
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := (mems T q).1.1 hq
      rw [H, (mems T _).1]
      have A : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
      have C : (c : ℝ) + 1 ≤ n := by exact_mod_cast hc
      by_cases h : a + c < n
      · have : (a : ℝ) + c + 1 ≤ n := by exact_mod_cast h
        refine ⟨_, _, ?_, ?_, ?_, rfl⟩ <;>
          simp only [r, α, β, if_pos h] <;> field_simp <;> nlinarith
      · have : (n : ℝ) ≤ a + c := by exact_mod_cast not_lt.1 h
        refine ⟨_, _, ?_, ?_, ?_, rfl⟩ <;>
          simp only [r, α, β, if_neg h] <;> field_simp <;> nlinarith
    · intro hp
      obtain ⟨x, y, hx, hy, hxy, rfl⟩ := (mems T p).1.1 hp
      let X := (n : ℝ) * x; let Y := (n : ℝ) * y
      have : X + Y ≤ n := by dsimp [X, Y]; nlinarith
      let i := ⌊X⌋₊; let j := ⌊Y⌋₊
      have : (i : ℝ) ≤ X := Nat.floor_le (by positivity)
      have : X < i + 1 := Nat.lt_floor_add_one X
      have : (j : ℝ) ≤ Y := Nat.floor_le (by positivity)
      have : Y < j + 1 := Nat.lt_floor_add_one Y
      have m (a c : ℕ) (ha : a < n) (hc : c < n) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1)
          (hx' : x = r a c * s + α a c) (hy' : y = r a c * t + β a c) :
          ∃ k : Fin n × Fin n, b T x y ∈ (U k).closedInterior := by
        refine ⟨(⟨a, ha⟩, ⟨c, hc⟩), ?_⟩
        simp only [U, Simplex.closedInterior, Simplex.setInterior_map]
        exact ⟨b T s t, (mems T _).1.2 ⟨s, t, hs, ht, hst, rfl⟩, by rw [H, ← hx', ← hy']⟩
      by_cases d : (X - i) + (Y - j) ≤ 1
      · obtain ⟨a, c, z, ha, hc, h⟩ : ∃ a c : ℕ, a + c < n ∧ a ≤ i ∧ c ≤ j ∧
            (a + c = i + j ∨ a + c + 1 = n) :=
          ⟨min i (n - 1), min j (n - 1 - i), by omega⟩
        have A : (a : ℝ) ≤ i := by exact_mod_cast ha
        have C : (c : ℝ) ≤ j := by exact_mod_cast hc
        have g : (a : ℝ) + c = i + (j : ℝ) ∨ (a : ℝ) + c + 1 = n := by exact_mod_cast h
        exact m a c (by omega) (by omega) (X - a) (Y - c) (by linarith) (by linarith)
          (by rcases g with g | g <;> linarith)
          (by simp only [r, α, X, if_pos z]; field_simp [Fin.sum_univ_three]; ring)
          (by simp only [r, β, Y, if_pos z]; field_simp [Fin.sum_univ_three]; ring)
      · have z : i + j + 1 < n := by
          exact_mod_cast (show ((i + j + 1 : ℕ) : ℝ) < n by push_cast; linarith)
        have w : ¬ ((n - 1 - i) + (n - 1 - j) < n) := by omega
        have : ((n - 1 - i : ℕ) : ℝ) + i + 1 = n := by norm_cast; omega
        have : ((n - 1 - j : ℕ) : ℝ) + j + 1 = n := by norm_cast; omega
        exact m (n - 1 - i) (n - 1 - j) (by omega) (by omega) (i + 1 - X) (j + 1 - Y)
          (by linarith) (by linarith) (by linarith)
          (by simp only [r, α, if_neg w]; field_simp; dsimp [X] at *; linarith)
          (by simp only [r, β, if_neg w]; field_simp; dsimp [Y] at *; linarith)
