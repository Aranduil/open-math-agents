import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R1
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Bounded online challenges for the finite mesh problem

The parent by @William7743 requires one polynomial and a filling.
Here H1 asks only for a strategy against at most s adaptive rational
cocycles, where s is the number of monomial slots. A challenge sees
the history, the response is a single detected tuple, and only one
probe of it is retained. The coefficients can change at every round.
No tuple filling or global polynomial is assumed. The fitting error η
is independent of the mesh tolerance ε.

If the current coefficients cannot supply a filling, linear separation
gives a challenge whose every response fails some probe. Keeping that
probe creates a large diagonal and small later readings. After s rounds
the normalization gives one further diagonal pivot. H2 is the uniform
finite-dimensional obstruction to this approximate triangular array.
The Hodge-theoretic existence of the strategy remains open.

Credit to @Hennyrick for the statement, @AnilAlapati and @jimmyvosika
for the preceding reductions. The cocycle viewpoint is related to
@William7743's sibling reduction R1.H3.R1.H2.R2.
-/

open OMA.S_wp_hodge_conjecture

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
    let V : Chain (2*k) (HSpace n) →ₗ[ℚ] ((Fin (2*k+1) → HSpace n) →₀ ℚ) :=
      Finsupp.linearCombination ℚ (fun σ => Finsupp.single
        (fun i : Fin (2*k+1) => σ (_root_.stdSimplex.vertex i)) (1 : ℚ))
    let D := fun b : Fin (2*k+2) → HSpace n => ∑ i : Fin (2*k+2),
      ((-1 : ℚ)^i.val) • Finsupp.single (b ∘ i.succAbove) (1 : ℚ)
    ∃ (m s : ℕ) (P : Fin s → Fin m → Fin (k+1) × Fin (n+1))
      (v : Fin (k+1) → Fin (n+1) → ℂ) (B : ℝ),
    let Q := fun (w : Fin s → ℂ) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
      ∑ i, w i * ∏ l, A (P i l).1 (P i l).2
    let test := fun (x : HSpace n) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
      fun row col => A row col - ∑ h, A row h * x (h,col)
    ∀ ε > (0:ℝ), ∀ F : Finset (Fin (k+1) → Fin (n+1) → ℂ),
    ∀ η > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ ε ∧
      ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsCycle u →
        (∃ e, ChainIn X e ∧ boundary (2*k) e = c - u) →
        (∀ σ, u σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < δ) →
        ∀ S : Finset (HSpace n), (∀ x ∈ S, x ∈ X) →
          (∀ x ∈ X, ∃ y ∈ S, dist x y < δ) →
          (∀ σ, u σ ≠ 0 → ∀ i, σ (_root_.stdSimplex.vertex i) ∈ S) →
          ∃ W : Finset (Fin s → ℂ) → Prop, W ∅ ∧
            ∀ T, W T →
              (∃ w : Fin s → ℂ, ‖w‖ ≤ B ∧ Q w v = 1 ∧
                ∀ r ∈ T, ‖∑ i, w i * r i‖ < η) ∧
              (T.card < s →
                ∀ f : ((Fin (2*k+1) → HSpace n) →₀ ℚ) →ₗ[ℚ] ℚ, f (V u) ≠ 0 →
                  (∀ z, (∀ i, z i ∈ S) → (∀ i l, dist (z i) (z l) < ε) → f (D z) = 0) →
                  ∃ z, f (Finsupp.single z 1) ≠ 0 ∧ z 0 ∈ S ∧
                    ∀ A ∈ F, W (insert
                      (fun i => ∏ l, test (z 0) A (P i l).1 (P i l).2) T))

/-- A bounded square array factoring through one fewer coordinate cannot
be arbitrarily close to lower triangular with all pivots bounded below. -/
def H2 : Prop :=
  ∀ (s : ℕ) (B C ε : ℝ), 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ r w : Fin (s+1) → Fin s → ℂ,
      (∀ i, ‖r i‖ ≤ C) → (∀ j, ‖w j‖ ≤ B) →
      (∀ i, ε ≤ ‖∑ a, w i a * r i a‖) →
      ∃ i j, i < j ∧ η ≤ ‖∑ a, w j a * r i a‖

lemma challenge {U Z : Type} (D : (U →₀ ℚ) →ₗ[ℚ] (Z →₀ ℚ)) (a : Z →₀ ℚ)
    (small : U → Prop) (good : Z → Prop)
    (fail : ¬ ∃ b : U →₀ ℚ, (∀ t, b t ≠ 0 → small t) ∧
      ∀ z, (a - D b) z ≠ 0 → good z) :
    ∃ f : (Z →₀ ℚ) →ₗ[ℚ] ℚ, f a ≠ 0 ∧
      (∀ b : U →₀ ℚ, (∀ t, b t ≠ 0 → small t) → f (D b) = 0) ∧
      ∀ z, f (Finsupp.single z 1) ≠ 0 → ¬ good z := by
  classical
  let P := Finsupp.supported ℚ ℚ {z | good z}
  let Q := Finsupp.supported ℚ ℚ {t | small t}
  have ha : a ∉ P ⊔ Q.map D := by
    intro h
    obtain ⟨p, hp, _, ⟨b, hb, rfl⟩, he⟩ := Submodule.mem_sup.mp h
    apply fail
    refine ⟨b, fun t ht => (Finsupp.mem_supported ℚ b).mp hb (Finsupp.mem_support_iff.mpr ht), ?_⟩
    rw [← he, add_sub_cancel_right]
    exact fun z hz => (Finsupp.mem_supported ℚ p).mp hp (Finsupp.mem_support_iff.mpr hz)
  obtain ⟨f, hfa, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  have hk : ∀ {x}, x ∈ P ⊔ Q.map D → f x = 0 := by
    intro x hx
    have hm : f x ∈ (P ⊔ Q.map D).map f := ⟨x, hx, rfl⟩
    rwa [hf, Submodule.mem_bot] at hm
  refine ⟨f, hfa, ?_, ?_⟩
  · intro b hb
    exact hk (Submodule.mem_sup_right (Submodule.mem_map.mpr
      ⟨b, (Finsupp.mem_supported ℚ b).mpr (fun t ht => hb t (Finsupp.mem_support_iff.mp ht)), rfl⟩))
  · intro z hn hz
    exact hn (hk (Submodule.mem_sup_left (Finsupp.single_mem_supported ℚ 1 hz)))

/-- At any depth the retained rows are small on every later column.
The base case supplies the calibration pivot, even for zero slots. -/
lemma play {s : ℕ} (B C ε η : ℝ) (v : Fin s → ℂ)
    (hv : ‖v‖ ≤ C) (W : Finset (Fin s → ℂ) → Prop)
    (fit : ∀ T, W T → ∃ w : Fin s → ℂ, ‖w‖ ≤ B ∧ (∑ a, w a * v a) = 1 ∧
      ∀ r ∈ T, ‖∑ a, w a * r a‖ < η)
    (move : ∀ T, W T → T.card < s → ∀ w : Fin s → ℂ, ‖w‖ ≤ B →
      (∑ a, w a * v a) = 1 → ∃ r : Fin s → ℂ, ‖r‖ ≤ C ∧
        ε ≤ ‖∑ a, w a * r a‖ ∧ W (insert r T))
    (t : ℕ) (T : Finset (Fin s → ℂ)) (hT : W T) (ht : T.card + t ≤ s) :
    ∃ r w : Fin (t+1) → Fin s → ℂ,
      (∀ i, ‖r i‖ ≤ C) ∧ (∀ j, ‖w j‖ ≤ B) ∧
      (∀ i, min ε 1 ≤ ‖∑ a, w i a * r i a‖) ∧
      (∀ i j, i < j → ‖∑ a, w j a * r i a‖ < η) ∧
      ∀ x ∈ T, ∀ j, ‖∑ a, w j a * x a‖ < η := by
  classical
  induction t generalizing T with
  | zero =>
    obtain ⟨w, hw, he, hx⟩ := fit T hT
    refine ⟨fun _ => v, fun _ => w, fun _ => hv, fun _ => hw, ?_, ?_, fun x h _ => hx x h⟩
    · intro i
      simpa only [he, norm_one] using min_le_right ε (1:ℝ)
    · intro i j hij
      omega
  | succ t ih =>
    obtain ⟨w, hw, he, hx⟩ := fit T hT
    obtain ⟨r, hr, hd, hnext⟩ := move T hT (by omega) w hw he
    have ct := Finset.card_insert_le r T
    obtain ⟨R, U, hR, hU, diag, tri, kept⟩ := ih _ hnext (by omega)
    refine ⟨Fin.cons r R, Fin.cons w U, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hr
      | succ i => simpa using hR i
    · intro j
      cases j using Fin.cases with
      | zero => simpa using hw
      | succ j => simpa using hU j
    · intro i
      cases i using Fin.cases with
      | zero => simpa using (min_le_left ε (1:ℝ)).trans hd
      | succ i => simpa using diag i
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero i hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa using kept r (Finset.mem_insert_self _ _) j
        | succ i => simpa using tri i j (Fin.succ_lt_succ_iff.mp hij)
    · intro x h j
      cases j using Fin.cases with
      | zero => simpa using hx x h
      | succ j => simpa using kept x (Finset.mem_insert_of_mem h) j

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1.H3 := by
  classical
  intro game gap n d X hX k hd hk c hc hs hz hp V D
  obtain ⟨m, s, P, v, B, strategy⟩ := game n d X hX k hd hk c hc hs hz hp
  refine ⟨m, s, P, v, B, ?_⟩
  intro Q test ε hε F
  let v₀ : Fin s → ℂ := fun i => ∏ l, v (P i l).1 (P i l).2
  let obs : HSpace n × (Fin (k+1) → Fin (n+1) → ℂ) → Fin s → ℂ :=
    fun p i => ∏ l, test p.1 p.2 (P i l).1 (P i l).2
  have hobs : Continuous obs := by
    unfold obs test
    fun_prop
  have compact := OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1.projective_compact hX.1
  obtain ⟨M, hM⟩ := (compact.prod F.finite_toSet.isCompact).exists_bound_of_continuousOn
    hobs.continuousOn
  let C := max ‖v₀‖ M
  obtain ⟨η, hη, hgap⟩ := gap s B C (min ε 1) (lt_min hε one_pos)
  obtain ⟨δ, hδ, hδε, hδ'⟩ := strategy ε hε F η hη
  refine ⟨δ, hδ, hδε, ?_⟩
  intro u hu huc he hdiam S hS hnet hvert
  obtain ⟨W, init, win⟩ := hδ' u hu huc he hdiam S hS hnet hvert
  by_contra bad
  have move : ∀ T, W T → T.card < s → ∀ w : Fin s → ℂ, ‖w‖ ≤ B →
      (∑ a, w a * v₀ a) = 1 → ∃ r : Fin s → ℂ, ‖r‖ ≤ C ∧
        ε ≤ ‖∑ a, w a * r a‖ ∧ W (insert r T) := by
    intro T hT ht w hw hwv
    let small := fun z : Fin (2*k+2) → HSpace n =>
      (∀ i, z i ∈ S) ∧ ∀ i l, dist (z i) (z l) < ε
    let good := fun z : Fin (2*k+1) → HSpace n =>
      z 0 ∈ S ∧ ∀ A ∈ F, ‖Q w (test (z 0) A)‖ < ε
    have fail : ¬ ∃ b, (∀ z, b z ≠ 0 → small z) ∧
        ∀ z, (V u - D b) z ≠ 0 → good z := by
      rintro ⟨b, hb, hg⟩
      exact bad ⟨w, b, hw, hwv, fun z h => (hb z h).1, fun z h => (hb z h).2, hg⟩
    obtain ⟨f, hf, hbd, hbad⟩ := challenge D (V u) small good fail
    obtain ⟨z, hz', hzS, keep⟩ := (win T hT).2 ht f hf
      (by
        intro z hzs hze
        have h := hbd (Finsupp.single z 1) (by
          intro t ht
          have heq : t = z := by
            by_contra hne
            exact ht (Finsupp.single_eq_of_ne hne)
          subst t
          exact ⟨hzs, hze⟩)
        simpa [D] using h)
    have hnot : ¬ ∀ A ∈ F, ‖Q w (test (z 0) A)‖ < ε :=
      fun h => hbad z hz' ⟨hzS, h⟩
    push Not at hnot
    obtain ⟨A, hA, hfail⟩ := hnot
    exact ⟨obs (z 0, A), (hM _ ⟨hS _ hzS, hA⟩).trans (le_max_right _ _), hfail, keep A hA⟩
  obtain ⟨r, w, hr, hw, diag, tri, _⟩ :=
    play B C ε η v₀ (le_max_left _ _) W (fun T hT => (win T hT).1)
      move s ∅ init (by simp)
  obtain ⟨i, j, hij, hbig⟩ := hgap r w hr hw diag
  exact (tri i j hij).not_ge hbig

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1
