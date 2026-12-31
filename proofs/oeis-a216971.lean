import OMAStatements.S_oeis_a216971
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fintype

-- Credit: @Carson1903
-- Source: https://oeis.org/A216971
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/515b0d1a03f00bf578cb30b077893210844a2697/proofs/oeis-a216971.lean

namespace Maps216971

open Function Finset

variable {n k : ℕ}

-- A repeated iterate on a finite nonempty set supplies a periodic point.
lemma hasCycle (f : Fin (n + 1) → Fin (n + 1)) :
    (periodicPts f).Nonempty := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => f^[k] 0)
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  refine ⟨f^[i] 0, j - i, by omega, ?_⟩
  change f^[j - i] (f^[i] 0) = f^[i] 0
  rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]

def incoming (f : Fin n → Fin n) :=
  {x | x ∉ periodicPts f ∧ f x ∈ periodicPts f}

/-- Endofunctions with prescribed cycle set P and incoming count k. -/
def fiber (k : ℕ) (P : Finset (Fin n)) :=
  {f : Fin n → Fin n | periodicPts f = ↑P ∧ (incoming f).ncard = k}

-- Relabelling the vertices preserves the statistic.
lemma same_size {P Q : Finset (Fin n)} (hPQ : P.card = Q.card) :
    (fiber k P).ncard = (fiber k Q).ncard := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq P Q hPQ
  have hp : σ '' (P : Set (Fin n)) = Q := by rw [← hσ, coe_map]; rfl
  refine Set.ncard_congr' (Equiv.subtypeEquiv σ.conj (fun f => ?_))
  have h : periodicPts (σ.conj f) = σ '' periodicPts f := by
    refine Set.Subset.antisymm (fun y hy => ?_) (σ.semiconj_conj f).mapsTo_periodicPts.image_subset
    have e : Semiconj σ.symm (σ.conj f) f := by intro x; simp
    exact ⟨_, e.mapsTo_periodicPts hy, σ.apply_symm_apply y⟩
  have b : incoming (σ.conj f) = σ '' incoming f := by
    ext y
    simp only [incoming, Set.mem_ofPred_eq, h, Set.mem_image_equiv, Equiv.conj_apply, Equiv.symm_apply_apply]
  simp only [fiber, Set.mem_ofPred_eq, b, h, Set.ncard_image_of_injective _ σ.injective, ← hp,
    (Set.image_injective.mpr σ.injective).eq_iff]

-- The two restrictions of a map with cycle set P give its coordinates.
private def glue (P : Finset (Fin n)) (π : Equiv.Perm P)
    (g : {x // x ∉ P} → Fin n) : Fin n → Fin n :=
  fun x => if hx : x ∈ P then (π ⟨x, hx⟩).1 else g ⟨x, hx⟩

-- On a trajectory ending outside P, all previous vertices were outside P.
-- Thus no transition used the chosen permutation.
private lemma cycles (P : Finset (Fin n)) (π τ : Equiv.Perm P)
    (g : {x // x ∉ P} → Fin n) :
    periodicPts (glue P π g) ⊆ periodicPts (glue P τ g) := by
  rintro x ⟨i, hi, h⟩
  by_cases hx : x ∈ P
  · have hs : Semiconj (Subtype.val : P → Fin n) τ (glue P τ g) :=
      fun z => by simp [glue, z.2]
    exact hs.mapsTo_periodicPts (τ.injective.mem_periodicPts ⟨x, hx⟩)
  have eq (j : ℕ) : (glue P π g)^[j] x ∉ P →
      (glue P τ g)^[j] x = (glue P π g)^[j] x := by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      intro hn
      have hj : (glue P π g)^[j] x ∉ P := fun hz => hn (by simp [glue, hz])
      rw [ih hj]
      simp [glue, hj]
  exact ⟨i, hi, (eq i (by rwa [h.eq])).trans h.eq⟩

private lemma good_glue_iff (P : Finset (Fin n)) (π : Equiv.Perm P)
    (g : {x // x ∉ P} → Fin n) : glue P π g ∈ fiber k P ↔ glue P 1 g ∈ fiber k P := by
  simp only [fiber, incoming, Set.mem_ofPred_eq, (cycles P π 1 g).antisymm (cycles P 1 π g)]
  apply and_congr_right
  intro hp
  rw [hp]
  refine iff_of_eq (congrArg (fun S : Set (Fin n) => S.ncard = k) ?_)
  ext x
  by_cases hx : x ∈ P <;> simp [glue, hx]

-- Every permutation of P can be used with exactly the same maps off P.
private lemma card_fiber (P : Finset (Fin n)) :
    ∃ C, (fiber k P).ncard = P.card.factorial * C := by
  classical
  let G := {g : {x // x ∉ P} → Fin n // glue P 1 g ∈ fiber k P}
  let F := ↥(fiber k P)
  have e : Equiv.Perm P × G ≃ F :=
    { toFun := fun ⟨π, g⟩ => ⟨glue P π g.1, (good_glue_iff P π g.1).mpr g.2⟩
      invFun := fun ⟨f, hf⟩ =>
        have h : Set.BijOn f (↑P) (↑P) := by rw [← hf.1]; exact bijOn_periodicPts f
        let π := Set.BijOn.equiv f h
        let g : {x // x ∉ P} → Fin n := fun x => f x.1
        have hfg : glue P π g = f := by
          funext x; by_cases hx : x ∈ P <;> simp [glue, hx, π, Set.BijOn.equiv, g]
        ⟨π, ⟨g, (good_glue_iff P π g).mp (hfg.symm ▸ hf)⟩⟩
      left_inv := fun ⟨π, ⟨g, hg⟩⟩ => by
        ext x
        · change (glue P π g x.val).val = _
          simp [glue, x.2]
        · simp [glue, x.2]
      right_inv := fun ⟨f, hf⟩ => by
        ext x; by_cases hx : x ∈ P <;> simp [glue, hx, Set.BijOn.equiv] }
  refine ⟨Nat.card G, ?_⟩
  rw [← Nat.card_coe_set_eq]
  change Nat.card F = _
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe]

/-- Fix p periodic vertices by cardinality. The p! orders on a fixed
support and the choice of its p labels give a falling factorial. -/
theorem byPeriod (k p : ℕ) (hp : p ≤ n) :
    n.descFactorial p ∣ ∑ P ∈ (univ : Finset (Fin n)).powersetCard p, (fiber k P).ncard := by
  obtain ⟨P, hP⟩ := powersetCard_nonempty.mpr
    (show p ≤ (univ : Finset (Fin n)).card by simpa)
  have e := (mem_powersetCard.mp hP).2
  obtain ⟨C, hC⟩ := card_fiber (k := k) P
  rw [sum_congr rfl (fun Q hQ => same_size (k := k) ((mem_powersetCard.mp hQ).2.trans e.symm)),
      sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, hC, e,
      ← mul_assoc, mul_comm _ (Nat.factorial _), ← Nat.descFactorial_eq_factorial_mul_choose]
  exact dvd_mul_right _ _

end Maps216971

open Maps216971 Function Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a216971.main := by
  classical
  intro n k hn _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let S := {f : Fin (n + 1) → Fin (n + 1) | (incoming f).ncard = k}
  let U := (univ : Finset (Fin (n + 1)))
  have hsum : S.ncard = ∑ P ∈ U.powerset, (fiber k P).ncard := by
    rw [Set.ncard_eq_toFinset_card' S, card_eq_sum_card_fiberwise
      (f := fun f => (periodicPts f).toFinset) (t := U.powerset) (by intro f _; simp [U])]
    refine sum_congr rfl fun P _ => ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [S, fiber, ← Finset.coe_inj, and_comm]
  change n + 1 ∣ S.ncard
  rw [hsum, sum_powerset]
  apply dvd_sum
  rintro (_ | p) hp
  · have h0 : fiber (n := n + 1) k ∅ = ∅ := by
      ext f
      have h := hasCycle f
      simp [fiber, h.ne_empty]
    simp [h0]
  · apply dvd_trans _ (byPeriod (n := n + 1) k (p + 1) (by simpa [U] using mem_range.mp hp))
    rw [Nat.succ_descFactorial_succ]
    exact dvd_mul_right _ _
