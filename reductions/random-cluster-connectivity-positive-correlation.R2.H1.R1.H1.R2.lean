import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

-- Reduction random-cluster-connectivity-positive-correlation.R2.H1.R1.H1.R2 of random-cluster-connectivity-positive-correlation.R2.H1.R1.H1
-- Credit: @Magicalliuning.
-- Reuses the component, coloring, interface and small-graph lemmas of @0thomas (R2, #351913)
-- and the sparse-reduction machinery of R2.H1.R1 (#400676), combined with the three-spoke
-- exchange recurrence (SwitchStar) and deficit-invariant induction (D <= 3).

/-!
Eliminate isolated vertices and every unmarked degree-three vertex touching both
queries on the first sparse open layer (R2.H1.R1.H1, deficit D = 3), then split
the remaining connected cross-degree-three-free sparse core into graphs with a
nontrivial 2-separator (H1) and 3-connected graphs (H2).

The key observation is that every operation in the sparse reduction (dense-part
reduction, contraction quotient, loop/bridge removal, 1-separator factorization,
query-preserving 2-separator wire choice, unmarked degree-2 series reduction) AND
the three-spoke exchange recurrence (both fresh-edge insertion and existing-edge
contraction via `extra_existing`) preserve the deficit bound
  2 * CC I ≤ K.card + 2 * CC (I ∪ K) + 3
while strictly reducing K.card.
-/

namespace OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R2

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open OMA.R_random_cluster_connectivity_positive_correlation_R2 hiding H1 H2 main
open OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1 hiding H1 H2 main

/-- Connected layer-1 sparse core without unmarked cross-degree-three vertices,
admitting a nontrivial 2-separator (whose two parts necessarily have deficits 2 and 3). -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H →
      componentCount H = 1 →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ connectivityEvent u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ x y w, x ≠ y → x ≠ w → y ≠ w →
        (x = a ∨ x = b) → (y = c ∨ y = d) →
        s(v,x) ∈ H → s(v,y) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ x ∧ t ≠ y ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ P ⊂ H, P.Nonempty → componentCount P + componentCount (H \ P) < n + 1) →
      (∀ P ⊂ H, 2 ≤ P.card → connectivityEvent a b (H \ P) → connectivityEvent c d (H \ P) →
        componentCount P + componentCount (H \ P) + 1 < n + 1) →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ connectivityEvent a b U ∧ ¬ connectivityEvent c d U ∧
        connectivityEvent a b (insert f U) ∧ connectivityEvent c d (insert f U)) →
      8 ≤ n →
      H.card + 5 = 2 * n →
      (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * componentCount P ≤ 2 * n) →
      (∃ P ⊂ H, 2 ≤ P.card ∧ 2 ≤ (H \ P).card ∧
        componentCount P + componentCount (H \ P) + 1 = n + 1) →
      let x := fun A => if connectivityEvent a b A then (1:ℤ) else 0
      let y := fun A => if connectivityEvent c d A then (1:ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset with
          R.card + componentCount R = n ∧ (H \ R).card + componentCount (H \ R) = n,
        (x R - x (H \ R)) * (y R - y (H \ R))

/-- 3-connected layer-1 sparse core without unmarked cross-degree-three vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H →
      componentCount H = 1 →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ connectivityEvent u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ x y w, x ≠ y → x ≠ w → y ≠ w →
        (x = a ∨ x = b) → (y = c ∨ y = d) →
        s(v,x) ∈ H → s(v,y) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ x ∧ t ≠ y ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ P ⊂ H, P.Nonempty → componentCount P + componentCount (H \ P) < n + 1) →
      (∀ P ⊂ H, 2 ≤ P.card → connectivityEvent a b (H \ P) → connectivityEvent c d (H \ P) →
        componentCount P + componentCount (H \ P) + 1 < n + 1) →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ connectivityEvent a b U ∧ ¬ connectivityEvent c d U ∧
        connectivityEvent a b (insert f U) ∧ connectivityEvent c d (insert f U)) →
      8 ≤ n →
      H.card + 5 = 2 * n →
      (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * componentCount P ≤ 2 * n) →
      (∀ P ⊂ H, 2 ≤ P.card → 2 ≤ (H \ P).card →
        componentCount P + componentCount (H \ P) + 1 < n + 1) →
      let x := fun A => if connectivityEvent a b A then (1:ℤ) else 0
      let y := fun A => if connectivityEvent c d A then (1:ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset with
          R.card + componentCount R = n ∧ (H \ R).card + componentCount (H \ R) = n,
        (x R - x (H \ R)) * (y R - y (H \ R))

/-! ## Part 1: Three-spoke exchange recurrence (SwitchCore .. SwitchStar) -/
namespace Sw
noncomputable section

private abbrev Edges (V : Type*) := Finset (Sym2 V)
private abbrev Port (V : Type*) := V × V
private abbrev Ports (V : Type*) (k : ℕ) := Fin k → Port V

section Core
variable {V : Type*} {k : ℕ}

private def edge (p : Port V) : Sym2 V := s(p.1, p.2)
private def add (F : Edges V) (p : Port V) : Edges V := insert (edge p) F
private def extend (F : Edges V) (P : Ports V k) : Edges V :=
  F ∪ univ.image (fun i => edge (P i))
private def orient (e : Sym2 V) : Port V := Classical.choose (show ∃ p : Port V, edge p = e by
  induction e using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩)
private lemma edge_orient (e : Sym2 V) : edge (orient e) = e := Classical.choose_spec
  (show ∃ p : Port V, edge p = e by
    induction e using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩)

private lemma mem_extend {F : Edges V} {P : Ports V k} {e : Sym2 V} :
    e ∈ extend F P ↔ e ∈ F ∨ ∃ i, edge (P i) = e := by simp [extend]
private lemma base_sub (F : Edges V) (P : Ports V k) : F ⊆ extend F P := subset_union_left
private lemma probe_mem (F : Edges V) (P : Ports V k) (i : Fin k) :
    edge (P i) ∈ extend F P := mem_extend.mpr (.inr ⟨i, rfl⟩)
private lemma extend_zero (F : Edges V) (P : Ports V 0) : extend F P = F := by simp [extend]
private lemma extend_cons (F : Edges V) (P : Ports V k) (p : Port V) :
    extend F (Fin.cons p P) = add (extend F P) p := by
  ext e
  simp only [add, mem_insert, mem_extend, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
  grind
private lemma extend_add (F : Edges V) (P : Ports V k) (p : Port V) :
    extend (add F p) P = add (extend F P) p := by simp [extend, add]
private lemma erase_cons {F : Edges V} {e : Sym2 V} (he : e ∈ F) (P : Ports V k) :
    extend (F.erase e) (Fin.cons (orient e) P) = extend F P := by
  rw [extend_cons, ← extend_add, add, edge_orient, insert_erase he]

variable [Finite V]

private def Tree (A : Edges V) : Prop := A.card + 1 = Nat.card V ∧ componentCount A = 1
private def Forest (A : Edges V) : Prop := A.card + componentCount A = Nat.card V
private def Completes (F : Edges V) (P : Ports V k) : Prop :=
  F.card + k + 1 = Nat.card V ∧ componentCount (extend F P) = 1

private lemma rank_le (F : Edges V) : Nat.card V ≤ F.card + componentCount F := rank_size F

private lemma count_add (F : Edges V) (p : Port V) :
    componentCount (add F p) + (if connectivityEvent p.1 p.2 F then 0 else 1) =
      componentCount F := count_insert F p.1 p.2

private lemma rank_loss (F : Edges V) (P : Ports V k) :
    componentCount F ≤ componentCount (extend F P) + k := by
  induction k with
  | zero => rw [extend_zero, Nat.add_zero]
  | succ k ih =>
    obtain ⟨p, Q, rfl⟩ := Fin.exists_cons P
    rw [extend_cons]
    have h := count_add (extend F Q) p
    have h' := ih Q
    split at h <;> omega

private lemma erase_iff {F : Edges V} {e : Sym2 V} (he : e ∈ F) (P : Ports V k) :
    Completes (F.erase e) (Fin.cons (orient e) P) ↔ Completes F P := by
  rw [Completes, Completes, erase_cons he, card_erase_of_mem he]
  have := card_pos.mpr (show F.Nonempty from ⟨e, he⟩)
  omega

variable {F : Edges V} {P : Ports V k}

private lemma Completes.count (h : Completes F P) : componentCount F = k + 1 := by
  obtain ⟨h, h'⟩ := h
  have := rank_loss F P
  have := rank_le F
  omega

private lemma Completes.forest (h : Completes F P) : Forest F := by
  rw [Forest, h.count, ← Nat.add_assoc]
  exact h.1

private lemma Completes.cards (h : Completes F P) :
    (extend F P).card = F.card + k := by
  have hl := rank_le (extend F P)
  rw [h.2, ← h.1] at hl
  have hh := card_union_le F (univ.image (fun i => edge (P i)))
  have hh' : (univ.image (fun i => edge (P i))).card ≤ k := by
    simpa using card_image_le (s := (univ : Finset (Fin k))) (f := fun i => edge (P i))
  unfold extend at hl ⊢
  omega

private lemma Completes.tree (h : Completes F P) : Tree (extend F P) :=
  ⟨by rw [h.cards]; exact h.1, h.2⟩

private lemma Completes.disj (h : Completes F P) :
    Disjoint F (univ.image fun i => edge (P i)) := by
  have hh := card_union_add_card_inter F (univ.image fun i => edge (P i))
  have hh' := card_image_le (s := (univ : Finset (Fin k))) (f := fun i => edge (P i))
  rw [card_univ, Fintype.card_fin] at hh'
  have hc := h.cards
  unfold extend at hc
  apply disjoint_iff_inter_eq_empty.mpr
  apply card_eq_zero.mp
  omega

private lemma Completes.inj (h : Completes F P) : Function.Injective (fun i => edge (P i)) := by
  have hh := card_union_of_disjoint h.disj
  have hi := h.cards
  unfold extend at hi
  have he : (univ.image (fun i => edge (P i))).card = (univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin]; omega
  exact Set.injOn_univ.mp (by simpa only [coe_univ] using card_image_iff.mp he)

private lemma count_pos (F : Edges V) [Nonempty V] : 0 < componentCount F := by
  let : Finite (spanningGraph F).ConnectedComponent := Finite.of_surjective _ (components_onto F)
  let : Nonempty (spanningGraph F).ConnectedComponent :=
    ⟨(spanningGraph F).connectedComponentMk (Classical.arbitrary _)⟩
  exact Nat.card_pos

private lemma conn_of_one (h : componentCount F = 1) (a b : V) : connectivityEvent a b F := by
  by_contra hn
  have ht := count_insert F a b
  rw [if_neg hn] at ht
  let : Nonempty V := ⟨a⟩
  have := count_pos (insert s(a, b) F)
  omega

private lemma one_of_conn [Nonempty V] (h : ∀ a b, connectivityEvent a b F) : componentCount F = 1 := by
  have hc : componentCount F = Nat.card Unit := by
    apply count_class F (fun _ => ())
    · exact fun _ => ⟨Classical.arbitrary V, rfl⟩
    · exact fun a b => ⟨fun _ => h a b, fun _ => rfl⟩
  simpa using hc

private lemma Tree.separates (h : Tree F) (p : Port V) (he : edge p ∈ F) :
    ¬ connectivityEvent p.1 p.2 (F.erase (edge p)) := by
  intro h'
  have ht := count_insert (F.erase (edge p)) p.1 p.2
  rw [if_pos h'] at ht
  change componentCount (insert (edge p) _) + 0 = _ at ht
  rw [insert_erase he] at ht
  have hw := rank_le (F.erase (edge p))
  have hx := card_erase_lt_of_mem he
  obtain ⟨hf, hf'⟩ := h
  omega

end Core

section Path
variable {V : Type*} {k : ℕ} {F : Edges V} {P : Ports V k}

private def diff (ψ : V → ℤ) (p : Port V) := ψ p.1 - ψ p.2
private def side (T : Edges V) (x : V) (y : V) : ℤ := if connectivityEvent x y T then 1 else 0
private def cut (T : Edges V) (p : Port V) : V → ℤ := side (T.erase (edge p)) p.1
private def flux (T : Edges V) (p z : Port V) := diff (cut T p) z

private lemma side_const {x y : V} (h : connectivityEvent x y F) (v : V) :
    side F v x = side F v y := by
  have he : connectivityEvent v x F ↔ connectivityEvent v y F :=
    ⟨fun t => t.trans h, fun t => t.trans h.symm⟩
  simp only [side, he]

private lemma flux_other {p z : Port V} (hz : edge z ∈ F) (h : edge z ≠ edge p) :
    flux F p z = 0 :=
  sub_eq_zero.mpr (side_const (mem_conn (mem_erase.mpr ⟨h, hz⟩)) p.1)

variable [Finite V]

private lemma flux_self (h : Tree F) {p : Port V} (hp : edge p ∈ F) : flux F p p = 1 := by
  have h0 : connectivityEvent p.1 p.1 (F.erase (edge p)) := SimpleGraph.Reachable.rfl
  simp [flux, diff, cut, side, h0, h.separates p hp]

private lemma flux_diagonal (h : Tree F) {p z : Port V} (hp : edge p ∈ F) (he : edge p = edge z)
    (ψ : V → ℤ) : flux F p z * diff ψ p = diff ψ z := by
  have h0 := flux_self h hp
  unfold flux at *
  rcases Sym2.eq_iff.mp he with h' | h'
  · rw [← Prod.ext h'.1 h'.2, h0, one_mul]
  · have h₁ : diff ψ z = -diff ψ p := by rw [diff, diff, ← h'.1, ← h'.2, neg_sub]
    have h₂ : diff (cut F p) z = -diff (cut F p) p := by
      rw [diff, diff, ← h'.1, ← h'.2, neg_sub]
    rw [h₁, h₂, h0, neg_mul, one_mul]

private lemma Completes.flux_ij (h : Completes F P) (i j : Fin k) :
    flux (extend F P) (P i) (P j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j; rw [if_pos rfl]; exact flux_self h.tree (probe_mem _ _ _)
  · rw [if_neg hij]
    exact flux_other (probe_mem F P j) (fun he => hij (h.inj he.symm))

private lemma Completes.probe_not (h : Completes F P) (i : Fin k) : edge (P i) ∉ F :=
  fun he => disjoint_left.mp h.disj he (mem_image.mpr ⟨i, mem_univ _, rfl⟩)

private lemma Completes.recover (h : Completes F P) (ψ : V → ℤ) (z : Port V) :
    (∑ e ∈ F, flux (extend F P) (orient e) z * diff ψ (orient e)) +
      (∑ i, flux (extend F P) (P i) z * diff ψ (P i)) = diff ψ z := by
  let T := extend F P
  let φ := fun v => ψ v - (∑ e ∈ F, cut T (orient e) v * diff ψ (orient e)) -
      (∑ i, cut T (P i) v * diff ψ (P i))
  have step (p : Port V) (hp : edge p ∈ T) :
      (∑ e ∈ F, flux T (orient e) p * diff ψ (orient e)) +
      (∑ i, flux T (P i) p * diff ψ (P i)) = diff ψ p := by
    rcases mem_extend.mp hp with ha | ⟨j, hj⟩
    · rw [sum_eq_single_of_mem (edge p) ha, sum_eq_zero (s := univ), add_zero]
      · exact flux_diagonal h.tree (by rwa [edge_orient]) (edge_orient _) ψ
      · intro i _
        rw [flux_other hp (fun he => h.probe_not i (he ▸ ha)), zero_mul]
      · intro e _ he
        rw [flux_other hp (by rw [edge_orient]; exact Ne.symm he), zero_mul]
    · rw [sum_eq_zero (s := F), zero_add, sum_eq_single j]
      · exact flux_diagonal h.tree (probe_mem _ _ _) hj ψ
      · intro i _ hi
        rw [flux_other hp (fun hh => hi (h.inj (hh.symm.trans hj.symm))), zero_mul]
      · simp
      · intro e he
        rw [flux_other hp (by rw [edge_orient]; intro h'; exact h.probe_not j ((hj.trans h').symm ▸ he)), zero_mul]
  have hconst : φ z.1 = φ z.2 := by
    refine walk_const φ ?_ (conn_of_one h.2 _ _)
    intro u v he
    have ht := step (u, v) he
    simp only [φ, diff]
    simp only [flux, diff, sub_mul, sum_sub_distrib] at ht
    linarith only [ht]
  simp only [φ, diff] at hconst
  simp only [flux, diff, sub_mul, sum_sub_distrib]
  unfold T at hconst
  linarith only [hconst]

private lemma Completes.recover_probe (h : Completes F P) (ψ : V → ℤ)
    (hψ : ∀ e ∈ F, diff ψ (orient e) = 0) (z : Port V) :
    ∑ i, flux (extend F P) (P i) z * diff ψ (P i) = diff ψ z := by
  have H := h.recover ψ z
  rw [sum_eq_zero (s := F) (fun e he => by rw [hψ e he, mul_zero]), zero_add] at H
  exact H

private def response (F : Edges V) (P Z : Ports V k) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => flux (extend F P) (P i) (Z j)
private def vol (F : Edges V) (P Z : Ports V k) : ℤ :=
  if Completes F P then (response F P Z).det else 0

variable {Z : Ports V k}

private lemma response_cycle (hp : Completes F P) (hz : Completes F Z) :
    response F P Z * response F Z P = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hf : ∀ e ∈ F, diff (cut (extend F P) (P i)) (orient e) = 0 := by
    intro e he
    exact flux_other (by rw [edge_orient]; exact base_sub F P he)
      (by rw [edge_orient]; exact ne_of_mem_of_not_mem he (hp.probe_not i))
  have h := hz.recover_probe _ hf (P j)
  rw [← hp.flux_ij]
  simp only [response, Matrix.of_apply]
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans h

private lemma det_bad (hp : Completes F P) (hn : ¬ Completes F Z) : (response F P Z).det = 0 := by
  have hn' : ¬ ∀ a b, connectivityEvent a b (extend F Z) := by
    intro h
    have hnV : 0 < Nat.card V := by rw [← hp.1]; omega
    let : Nonempty V := Nat.card_pos_iff.mp hnV |>.1
    exact hn ⟨hp.1, one_of_conn h⟩
  push Not at hn'
  obtain ⟨a, b, hab⟩ := hn'
  let ψ := side (extend F Z) a
  have hψ (p : Port V) (h : edge p ∈ extend F Z) : diff ψ p = 0 :=
    sub_eq_zero.mpr (side_const (mem_conn h) a)
  have hz : ∀ e ∈ F, diff ψ (orient e) = 0 := by
    intro e he
    exact hψ _ (by rw [edge_orient]; exact base_sub _ _ he)
  let v := fun i => diff ψ (P i)
  have hv : (response F P Z).transpose.mulVec v = 0 := by
    ext j
    change (∑ i, flux (extend F P) (P i) (Z j) * diff ψ (P i)) = 0
    exact (hp.recover_probe ψ hz _).trans (hψ _ (probe_mem _ _ _))
  have hn0 : ∃ i, v i ≠ 0 := by
    by_contra! h
    have he := hp.recover_probe ψ hz (a, b)
    change (∑ i, flux (extend F P) (P i) (a, b) * v i) = ψ a - ψ b at he
    have ha : connectivityEvent a a (extend F Z) := SimpleGraph.Reachable.rfl
    simp [h, ψ, side, ha, hab] at he
  obtain ⟨i, hi⟩ := hn0
  rw [← Matrix.det_transpose]
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv
    (mem_nonZeroDivisors_of_ne_zero hi)

private lemma vol_square (F : Edges V) (P Z : Ports V k) :
    vol F P Z ^ 2 = if Completes F P ∧ Completes F Z then 1 else 0 := by
  unfold vol
  by_cases hp : Completes F P
  · by_cases hz : Completes F Z
    · have h := congrArg Matrix.det (response_cycle hp hz)
      rw [Matrix.det_mul, Matrix.det_one] at h
      have hh : (response F P Z).det ∣ 1 := ⟨_, h.symm⟩
      have hd := Int.isUnit_iff.mp (isUnit_of_dvd_one hh)
      rcases hd with e | e <;> simp [hp, hz, e]
    · simp [hp, hz, det_bad hp hz]
  · simp [hp]

private lemma vol_comm (F : Edges V) (P Z : Ports V k) : vol F P Z = vol F Z P := by
  have h₁ := vol_square F P Z
  have h₂ := vol_square F Z P
  by_cases h : Completes F P ∧ Completes F Z
  · have he := congrArg Matrix.det (response_cycle h.1 h.2)
    rw [Matrix.det_mul, Matrix.det_one] at he
    rw [if_pos h] at h₁
    have hh : vol F P Z * vol F Z P = 1 := by simp [vol, h.1, h.2, he]
    nlinarith only [h₁, hh, show vol F Z P ^ 2 = 1 by rw [h₂, if_pos ⟨h.2, h.1⟩]]
  · rw [if_neg h] at h₁
    rw [if_neg (fun hx => h ⟨hx.2, hx.1⟩)] at h₂
    exact (sq_eq_zero_iff.mp h₁).trans (sq_eq_zero_iff.mp h₂).symm

end Path

section Flow
variable {V : Type*} {k l : ℕ}

private def rest (Z : Ports V (k + 1)) (i : Fin (k + 1)) : Ports V k :=
  fun j => Z (i.succAbove j)

variable [Finite V] {F : Edges V} {P : Ports V k}

private def cof (F : Edges V) (P : Ports V k) (Z : Ports V (k + 1)) (i : Fin (k + 1)) :=
  (-1 : ℤ) ^ i.val * vol F P (rest Z i)

omit [Finite V] in
private lemma expand (T : Edges V) (e : Port V) (P : Ports V k) (Z : Ports V (k + 1)) :
    (Matrix.of fun i j => flux T ((Fin.cons e P : Ports V (k + 1)) i) (Z j)).det =
    ∑ i, (-1 : ℤ) ^ i.val * flux T e (Z i) *
      (Matrix.of fun u v => flux T (P u) (rest Z i v)).det := by
  rw [Matrix.det_succ_row_zero]
  refine sum_congr rfl fun i _ => ?_
  congr 1

private lemma vol_laplace {F : Edges V} (P : Ports V k) (Z : Ports V (k + 1)) {e : Sym2 V}
    (he : e ∈ F) :
    vol (F.erase e) (Fin.cons (orient e) P) Z =
      ∑ i, cof F P Z i * flux (extend F P) (orient e) (Z i) := by
  unfold cof vol response
  simp only [erase_iff he, erase_cons he]
  by_cases h : Completes F P
  · simp only [if_pos h, expand, rest]
    apply sum_congr rfl
    intro i _
    ring
  · simp [h]

private lemma annihilate (P : Ports V k) (Z : Ports V (k + 1)) (F : Edges V) (j : Fin k) :
    ∑ i, cof F P Z i * flux (extend F P) (P j) (Z i) = 0 := by
  by_cases h : Completes F P
  · let M := Matrix.of fun i r => flux (extend F P) ((Fin.cons (P j) P : Ports V (k + 1)) i) (Z r)
    have hd : M.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero j)
      (by ext i; simp [M])
    rw [← hd]
    unfold M
    rw [expand]
    refine sum_congr rfl fun i _ => ?_
    rw [cof, vol, if_pos h, response]
    ring
  · simp [cof, vol, h]

private lemma edge_flux (F : Edges V) (P : Ports V k) (Z : Ports V (k + 1)) (ψ : V → ℤ) :
    (∑ e ∈ F, vol (F.erase e) (Fin.cons (orient e) P) Z * diff ψ (orient e)) =
      ∑ i, cof F P Z i * diff ψ (Z i) := by
  calc
    _ = ∑ e ∈ F, ∑ i, cof F P Z i *
        (flux (extend F P) (orient e) (Z i) * diff ψ (orient e)) := by
      refine sum_congr rfl fun e he => ?_
      rw [vol_laplace P Z he, sum_mul]
      exact sum_congr rfl fun i _ => mul_assoc _ _ _
    _ = _ := by
      rw [sum_comm]
      by_cases h : Completes F P
      · have H : (∑ i, cof F P Z i * (∑ j, flux (extend F P) (P j) (Z i) * diff ψ (P j))) = 0 := by
          simp only [mul_sum, ← mul_assoc]
          rw [sum_comm]
          exact sum_eq_zero (fun j _ => by rw [← sum_mul, annihilate, zero_mul])
        conv_rhs =>
          arg 2
          ext i
          rw [← h.recover ψ (Z i)]
        simp only [mul_add, sum_add_distrib, H, add_zero]
        simp only [mul_sum]
      · simp [cof, vol, h]

private lemma vol_potential (F : Edges V) (P : Ports V k) (Z : Ports V (k + 1)) :
    ∃ ψ : V → ℤ, ∀ p : Port V, vol F (Fin.cons p P) Z = diff ψ p := by
  by_cases h : Completes F Z
  · let M := fun i : Fin (k + 1) => (response F Z (Fin.cons (Z 0) P)).submatrix i.succAbove Fin.succ
    let ψ := fun v => ∑ i, ((-1 : ℤ) ^ i.val * (M i).det) * cut (extend F Z) (Z i) v
    refine ⟨ψ, fun p => ?_⟩
    rw [vol_comm, vol, if_pos h, Matrix.det_succ_column_zero]
    simp only [ψ, diff, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hm : (response F Z (Fin.cons p P)).submatrix i.succAbove Fin.succ = M i := by
      ext a b
      simp [response, M, Matrix.submatrix_apply]
    rw [hm]
    simp only [response, Matrix.of_apply, Fin.cons_zero, flux, diff]
    ring
  · exact ⟨fun _ => 0, fun p => by rw [vol_comm, vol, if_neg h, diff, sub_zero]⟩

private lemma sum_transfers_int {α : Type*} [DecidableEq α] (H : Finset α)
    (F : Finset α → Finset α → α → ℤ) :
    (∑ R ∈ H.powerset, ∑ e ∈ R, F (R.erase e) (H \ R) e) =
      ∑ R ∈ H.powerset, ∑ e ∈ H \ R, F R ((H \ R).erase e) e := by
  have step (e : α) (he : e ∈ H) :
      (∑ R ∈ H.powerset, if e ∈ R then F (R.erase e) (H \ R) e else 0) =
       ∑ R ∈ H.powerset, if e ∈ H \ R then F R ((H \ R).erase e) e else 0 := by
    let K := H.erase e
    have hn : e ∉ K := notMem_erase _ _
    conv_lhs => arg 1; rw [← insert_erase he]
    conv_rhs => arg 1; rw [← insert_erase he]
    rw [sum_powerset_insert hn, sum_powerset_insert hn, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun R hr => ?_
    have hne : e ∉ R := fun h => hn (mem_powerset.mp hr h)
    have h₁ : H \ insert e R = (H \ R).erase e := by
      ext f
      simp only [mem_sdiff, mem_insert, mem_erase]
      grind
    rw [if_neg hne, if_pos (mem_insert_self _ _), erase_insert hne, h₁,
      if_pos (mem_sdiff.mpr ⟨he, hne⟩), if_neg (notMem_erase _ _), zero_add, add_zero]
  have h := sum_congr rfl step
  rw [sum_comm, sum_comm (s := H)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun R hr => ?_
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hr)]
  · refine sum_congr rfl fun R _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sdiff_subset]

private def pairing (H : Edges V) (P Z : Ports V k) (Q W : Ports V l) : ℤ :=
  ∑ F ∈ H.powerset, vol F P Z * vol (H \ F) Q W

private lemma pairing_flip (H : Edges V) (P Z : Ports V k) (Q W : Ports V l) :
    pairing H P Z Q W = pairing H Q W P Z := by
  unfold pairing
  refine sum_bij' (fun F _ => H \ F) (fun F _ => H \ F)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro F h
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp h), mul_comm]

private lemma flow_half (H : Edges V) (P : Ports V k) (Z : Ports V (k + 1))
    (Q : Ports V l) (W : Ports V (l + 1)) :
    (∑ F ∈ H.powerset, ∑ e ∈ F,
      vol (F.erase e) (Fin.cons (orient e) P) Z * vol (H \ F) (Fin.cons (orient e) Q) W) =
    ∑ i, (-1 : ℤ) ^ i.val * pairing H P (rest Z i) (Fin.cons (Z i) Q) W := by
  simp only [pairing, mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro F _
  obtain ⟨ψ, hψ⟩ := vol_potential (H \ F) Q W
  simp only [hψ]
  rw [edge_flux]
  simp only [cof, mul_assoc]

private lemma exchange_identity (H : Edges V) (P : Ports V k) (Z : Ports V (k + 1))
    (Q : Ports V l) (W : Ports V (l + 1)) :
    (∑ i, (-1 : ℤ) ^ i.val * pairing H P (rest Z i) (Fin.cons (Z i) Q) W) =
    ∑ j, (-1 : ℤ) ^ j.val * pairing H (Fin.cons (W j) P) Z Q (rest W j) := by
  rw [← flow_half]
  have h := sum_transfers_int H (fun R B e =>
    vol R (Fin.cons (orient e) P) Z * vol B (Fin.cons (orient e) Q) W)
  rw [h]
  conv_rhs =>
    arg 2
    ext j
    rw [pairing_flip]
  rw [← flow_half]
  refine sum_bij' (fun F _ => H \ F) (fun F _ => H \ F)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro F hF
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hF)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end Flow

section Four
variable {V : Type*} {k l : ℕ} [Finite V]

private lemma vol_permute (F : Edges V) (P Z : Ports V k) (σ : Equiv.Perm (Fin k)) :
    vol F P (Z ∘ σ) = (Equiv.Perm.sign σ : ℤ) * vol F P Z := by
  by_cases hp : Completes F P
  · simp only [vol, if_pos hp]
    exact Matrix.det_permute' σ (response F P Z)
  · simp [vol, hp]

private lemma vol_swap2 (F : Edges V) (Z : Ports V 2) (x y : Port V) :
    vol F ![y, x] Z = -vol F ![x, y] Z := by
  have he : ![y, x] = ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i <;> fin_cases i <;> rfl
  rw [vol_comm, he, vol_permute, Equiv.Perm.sign_swap (by decide), vol_comm F Z]
  simp

private lemma vol_swap4 (F : Edges V) (Z : Ports V 4) (x y u v : Port V) :
    vol F ![y, x, u, v] Z = -vol F ![x, y, u, v] Z := by
  have he : ![y, x, u, v] = ![x, y, u, v] ∘ Equiv.swap (0 : Fin 4) 1 := by
    ext i <;> fin_cases i <;> rfl
  rw [vol_comm, he, vol_permute, Equiv.Perm.sign_swap (by decide), vol_comm F Z]
  simp

private lemma pair_swap2 (H : Edges V) (Z : Ports V 2) (P W : Ports V l) (x y : Port V) :
    pairing H ![y, x] Z P W = -pairing H ![x, y] Z P W := by
  unfold pairing
  simp only [vol_swap2 (x := x) (y := y), neg_mul, sum_neg_distrib]

private lemma pair_swap4 (H : Edges V) (P Q : Ports V k) (Z : Ports V 4) (x y u v : Port V) :
    pairing H P Q ![y, x, u, v] Z = -pairing H P Q ![x, y, u, v] Z := by
  unfold pairing
  simp only [vol_swap4 (x := x) (y := y), mul_neg, sum_neg_distrib]

set_option maxHeartbeats 900000 in
private lemma e04 (H : Edges V) (z x y u v a b c : Port V) :
    pairing H ![] ![] ![z, a, b, c] ![x, y, u, v] =
      pairing H ![x] ![z] ![a, b, c] ![y, u, v] -
      pairing H ![y] ![z] ![a, b, c] ![x, u, v] +
      pairing H ![u] ![z] ![a, b, c] ![x, y, v] -
      pairing H ![v] ![z] ![a, b, c] ![x, y, u] := by
  have ht := exchange_identity H (![] : Ports V 0) ![z] ![a, b, c] ![x, y, u, v]
  have h₀ : rest ![z] 0 = ![] := Subsingleton.elim _ _
  have h₁ : rest ![x, y, u, v] 0 = ![y, u, v] := by funext i; fin_cases i <;> rfl
  have h₂ : rest ![x, y, u, v] 1 = ![x, u, v] := by funext i; fin_cases i <;> rfl
  have h₃ : rest ![x, y, u, v] 2 = ![x, y, v] := by funext i; fin_cases i <;> rfl
  have h₄ : rest ![x, y, u, v] 3 = ![x, y, u] := by funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_one, Fin.sum_univ_four] at ht
  change (-1 : ℤ) ^ 0 * pairing H ![] (rest ![z] 0) ![z, a, b, c] ![x, y, u, v] =
    (-1 : ℤ) ^ 0 * pairing H ![x] ![z] ![a, b, c] (rest ![x, y, u, v] 0) +
    (-1 : ℤ) ^ 1 * pairing H ![y] ![z] ![a, b, c] (rest ![x, y, u, v] 1) +
    (-1 : ℤ) ^ 2 * pairing H ![u] ![z] ![a, b, c] (rest ![x, y, u, v] 2) +
    (-1 : ℤ) ^ 3 * pairing H ![v] ![z] ![a, b, c] (rest ![x, y, u, v] 3) at ht
  rw [h₀, h₁, h₂, h₃, h₄] at ht
  linarith only [ht]

private lemma e13 (H : Edges V) (z x y u v a b c : Port V) :
    pairing H ![z] ![y] ![x, u, v] ![a, b, c] -
    pairing H ![z] ![x] ![y, u, v] ![a, b, c] =
      pairing H ![a, z] ![x, y] ![u, v] ![b, c] -
      pairing H ![b, z] ![x, y] ![u, v] ![a, c] +
      pairing H ![c, z] ![x, y] ![u, v] ![a, b] := by
  have ht := exchange_identity H ![z] ![x, y] ![u, v] ![a, b, c]
  have h₀ : rest ![x, y] 0 = ![y] := by funext i; fin_cases i; rfl
  have h₁ : rest ![x, y] 1 = ![x] := by funext i; fin_cases i; rfl
  have h₂ : rest ![a, b, c] 0 = ![b, c] := by funext i; fin_cases i <;> rfl
  have h₃ : rest ![a, b, c] 1 = ![a, c] := by funext i; fin_cases i <;> rfl
  have h₄ : rest ![a, b, c] 2 = ![a, b] := by funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_two, Fin.sum_univ_three] at ht
  change (-1 : ℤ) ^ 0 * pairing H ![z] (rest ![x, y] 0) ![x, u, v] ![a, b, c] +
    (-1 : ℤ) ^ 1 * pairing H ![z] (rest ![x, y] 1) ![y, u, v] ![a, b, c] =
    (-1 : ℤ) ^ 0 * pairing H ![a, z] ![x, y] ![u, v] (rest ![a, b, c] 0) +
    (-1 : ℤ) ^ 1 * pairing H ![b, z] ![x, y] ![u, v] (rest ![a, b, c] 1) +
    (-1 : ℤ) ^ 2 * pairing H ![c, z] ![x, y] ![u, v] (rest ![a, b, c] 2) at ht
  rw [h₀, h₁, h₂, h₃, h₄] at ht
  linarith only [ht]

set_option maxHeartbeats 800000 in
private lemma four_identity (H : Edges V) (x y u v : Port V) :
    pairing H ![] ![] ![x, y, u, v] ![x, y, u, v] +
    pairing H ![x, y] ![x, y] ![u, v] ![u, v] =
    pairing H ![x] ![x] ![y, u, v] ![y, u, v] +
    pairing H ![y] ![y] ![x, u, v] ![x, u, v] -
    pairing H ![x] ![y] ![x, u, v] ![y, u, v] -
    pairing H ![y] ![x] ![y, u, v] ![x, u, v] +
    pairing H ![u, v] ![x, y] ![u, v] ![x, y] := by
  have a := e04 H x x y u v y u v
  have b := e04 H y x y u v x u v
  have c := e13 H x x y u v y u v
  have d := e13 H y x y u v x u v
  have e := e13 H u x y u v x y v
  have f := e13 H v x y u v x y u
  rw [pair_swap4 H _ _ _ x y] at b
  rw [pair_swap2 H _ _ _ x y, pair_swap2 H _ _ _ x u, pair_swap2 H _ _ _ x v] at c
  rw [pair_swap2 H _ _ _ y u, pair_swap2 H _ _ _ y v] at d
  rw [pair_swap2 H _ _ _ u v] at e
  linarith only [a, b, c, d, e, f]

end Four

section Sign
variable {V : Type*} [Finite V] {k : ℕ} {F : Edges V}

private lemma vol_diag (F : Edges V) (P : Ports V k) :
    vol F P P = if Completes F P then 1 else 0 := by
  by_cases h : Completes F P
  · have hm : response F P P = 1 := by
      ext i j; exact h.flux_ij i j
    rw [vol, if_pos h, hm, Matrix.det_one, if_pos h]
  · simp [vol, h]

private lemma vol_zero_left {P Z : Ports V k} (h : ¬ Completes F P) : vol F P Z = 0 := by
  rw [vol, if_neg h]

private lemma vol_zero_right {P Z : Ports V k} (h : ¬ Completes F Z) : vol F P Z = 0 := by
  rw [vol_comm]
  exact vol_zero_left h

private lemma one_edge (F : Edges V) (x : Port V) (hx : Forest F) (hc : componentCount F = 2) :
    Completes F ![x] ↔ ¬ connectivityEvent x.1 x.2 F := by
  have he : extend F ![x] = add F x := by
    rw [show (![x] : Ports V 1) = Fin.cons x ![] from rfl, extend_cons, extend_zero]
  unfold Forest at hx
  unfold Completes
  rw [he]
  have ht := count_add F x
  split at ht <;> rename_i hh <;> simp [hh] <;> omega

omit [Finite V] in
private lemma grow₂ (F : Edges V) (u v : Port V) :
    extend F ![u, v] = add (add F v) u := by
  rw [show (![u, v] : Ports V 2) = Fin.cons u (Fin.cons v ![]) from rfl, extend_cons,
    extend_cons, extend_zero]

private lemma sep₂ {u v : Port V} (h : Completes F ![u, v]) :
    ¬ connectivityEvent u.1 u.2 (add F v) ∧ ¬ connectivityEvent v.1 v.2 F := by
  have hk : componentCount F = 3 := h.count
  have hw := h.2
  rw [grow₂] at hw
  have hv := count_add F v
  have hu := count_add (add F v) u
  split at hv <;> split at hu <;> rename_i h₁ h₂ <;> simp [h₁, h₂] <;> omega

private lemma no_pair {u v : Port V} (h : Completes F ![u, v]) :
    ¬ connectivityEvent u.1 u.2 F ∧ ¬ connectivityEvent v.1 v.2 F :=
  ⟨fun he => (sep₂ h).1 (inc_conn (subset_insert _ _) he), (sep₂ h).2⟩

omit [Finite V] in
private lemma side_here (F : Edges V) (x : V) : side F x x = 1 :=
  if_pos SimpleGraph.Reachable.rfl

omit [Finite V] in
private lemma side_disjoint {a c : V} (ha : ¬ connectivityEvent a c F) (b : V) :
    0 ≤ side F c b ∧ side F c b ≤ 1 - side F a b := by
  by_cases h : connectivityEvent c b F
  · have hn : ¬ connectivityEvent a b F := fun t => ha (t.trans h.symm)
    simp [side, h, hn]
  · by_cases hn : connectivityEvent a b F <;> simp [side, h, hn]

omit [Finite V] in
private lemma side_support (F : Edges V) (a : V) :
    ∀ e ∈ F, diff (side F a) (orient e) = 0 := by
  intro e he
  have hh : edge (orient e) ∈ F := by rwa [edge_orient]
  exact sub_eq_zero.mpr (side_const (mem_conn hh) a)

private lemma fork_sign (F : Edges V) (a b c d w : V) :
    0 ≤ vol F ![(a, w), (c, w)] ![(a, b), (c, d)] := by
  let P : Ports V 2 := ![(a, w), (c, w)]
  let Z : Ports V 2 := ![(a, b), (c, d)]
  change 0 ≤ vol F P Z
  by_cases h : Completes F P
  swap
  · rw [vol_zero_left h]
  have h₀ := sep₂ h
  have haw : ¬ connectivityEvent a w F := (no_pair h).1
  have hcw : ¬ connectivityEvent c w F := h₀.2
  have hac : ¬ connectivityEvent a c F := by
    intro hh
    have hw : connectivityEvent c w (add F (c, w)) := mem_conn (mem_insert_self _ _)
    exact h₀.1 ((inc_conn (subset_insert _ _) hh).trans hw)
  have hca : ¬ connectivityEvent c a F := fun y => hac y.symm
  have rowa (j : Fin 2) : response F P Z 0 j = diff (side F a) (Z j) := by
    have h₁ := h.recover_probe _ (side_support F a) (Z j)
    rw [Fin.sum_univ_two, show diff (side F a) (P 0) = 1 by
      change side F a a - side F a w = 1
      rw [side_here, side, if_neg haw, sub_zero], show diff (side F a) (P 1) = 0 by
      change side F a c - side F a w = 0
      simp [side, hac, haw], mul_zero, mul_one, add_zero] at h₁
    exact h₁
  have rowc (j : Fin 2) : response F P Z 1 j = diff (side F c) (Z j) := by
    have h₁ := h.recover_probe _ (side_support F c) (Z j)
    rw [Fin.sum_univ_two, show diff (side F c) (P 1) = 1 by
      change side F c c - side F c w = 1
      rw [side_here, side, if_neg hcw, sub_zero], show diff (side F c) (P 0) = 0 by
      change side F c a - side F c w = 0
      simp [side, hca, hcw], mul_zero, mul_one, zero_add] at h₁
    exact h₁
  rw [vol, if_pos h, Matrix.det_fin_two, rowa, rowc, rowa, rowc]
  change 0 ≤ (side F a a - side F a b) * (side F c c - side F c d) -
    (side F a c - side F a d) * (side F c a - side F c b)
  rw [side_here, side_here, show side F a c = 0 from if_neg hac,
    show side F c a = 0 from if_neg hca, zero_sub, zero_sub, neg_mul_neg, mul_comm (side F a d)]
  exact sub_nonneg.mpr (mul_le_mul (side_disjoint hac b).2 (side_disjoint hca d).2
    (side_disjoint hca d).1 ((side_disjoint hac b).1.trans (side_disjoint hac b).2))

end Sign

section Bound
variable {V : Type*} {F B : Edges V}

private def bit (F : Edges V) (x : Port V) : ℤ := if connectivityEvent x.1 x.2 F then 1 else 0
private def sign (F B : Edges V) (x y : Port V) : ℤ :=
  (bit F x - bit B x) * (bit F y - bit B y)

variable [Finite V]

private def fixed (B : Edges V) {k : ℕ} (U : Ports V k) : Prop :=
  B.card + k + componentCount (extend B U) = Nat.card V

private def contribution (F B : Edges V) (x y u v : Port V) : ℤ :=
  if Forest F ∧ fixed B ![u, v] then sign F (extend B ![u, v]) x y else 0

private def positivePart (F B : Edges V) (x y u v : Port V) : ℤ :=
  vol F ![] ![] * vol B ![x, y, u, v] ![x, y, u, v] +
  vol F ![x, y] ![x, y] * vol B ![u, v] ![u, v]

private def debit (F B : Edges V) (x y u v : Port V) : ℤ :=
  vol F ![x] ![x] * vol B ![y, u, v] ![y, u, v] +
  vol F ![y] ![y] * vol B ![x, u, v] ![x, u, v] -
  vol F ![x] ![y] * vol B ![x, u, v] ![y, u, v] -
  vol F ![y] ![x] * vol B ![y, u, v] ![x, u, v]

private lemma debit_nn (F B : Edges V) (x y u v : Port V) : 0 ≤ debit F B x y u v := by
  unfold debit
  rw [vol_comm F ![y] ![x], vol_comm B ![y, u, v] ![x, u, v]]
  simp only [vol_diag]
  by_cases ht : Completes F ![x] ∧ Completes F ![y] ∧
      Completes B ![x, u, v] ∧ Completes B ![y, u, v]
  · obtain ⟨ha, hb, hc, hd⟩ := ht
    rw [if_pos ha, if_pos hb, if_pos hc, if_pos hd]
    have h₁ := vol_square F ![x] ![y]
    have h₂ := vol_square B ![x, u, v] ![y, u, v]
    rw [if_pos ⟨ha, hb⟩] at h₁
    rw [if_pos ⟨hc, hd⟩] at h₂
    linarith only [h₁, h₂, sq_nonneg (vol F ![x] ![y] - vol B ![x, u, v] ![y, u, v])]
  · have he : vol F ![x] ![y] * vol B ![x, u, v] ![y, u, v] = 0 := by
      by_cases hf : Completes F ![x] ∧ Completes F ![y]
      · have hb : ¬ (Completes B ![x, u, v] ∧ Completes B ![y, u, v]) := fun hb =>
          ht ⟨hf.1, hf.2, hb⟩
        have hw := vol_square B ![x, u, v] ![y, u, v]
        rw [if_neg hb] at hw
        rw [sq_eq_zero_iff.mp hw, mul_zero]
      · have hw := vol_square F ![x] ![y]
        rw [if_neg hf] at hw
        rw [sq_eq_zero_iff.mp hw, zero_mul]
    rw [he, sub_zero, sub_zero]
    split_ifs <;> norm_num

private lemma extra_two {x y u v : Port V} (h : Completes B ![x, y, u, v]) :
    fixed B ![u, v] ∧ componentCount (extend B ![u, v]) = 3 ∧
    ¬ connectivityEvent x.1 x.2 (extend B ![u, v]) ∧
    ¬ connectivityEvent y.1 y.2 (extend B ![u, v]) := by
  have ht := h.2
  change componentCount (extend B (Fin.cons x (Fin.cons y ![u, v]))) = 1 at ht
  rw [extend_cons, extend_cons] at ht
  have h₁ := count_add (extend B ![u, v]) y
  have h₂ := count_add (add (extend B ![u, v]) y) x
  have h₃ : componentCount B ≤ componentCount (extend B ![u, v]) + 2 := rank_loss _ _
  have h₄ : componentCount B = 5 := h.count
  have h₅ : B.card + 4 + 1 = Nat.card V := h.1
  have hn : ¬ connectivityEvent x.1 x.2 (add (extend B ![u, v]) y) := by
    intro he
    rw [if_pos he] at h₂
    split at h₁ <;> omega
  have ho : ¬ connectivityEvent y.1 y.2 (extend B ![u, v]) := by
    intro he
    rw [if_pos he] at h₁
    split at h₂ <;> omega
  rw [if_neg hn] at h₂
  rw [if_neg ho] at h₁
  exact ⟨by unfold fixed; omega, by omega,
    fun h => hn (inc_conn (subset_insert _ _) h), ho⟩

private lemma extra_one {u v : Port V} (x : Port V)
    (h : fixed B ![u, v]) (hc : componentCount (extend B ![u, v]) = 2) :
    Completes B ![x, u, v] ↔ ¬ connectivityEvent x.1 x.2 (extend B ![u, v]) := by
  have he : extend B ![x, u, v] = add (extend B ![u, v]) x := extend_cons _ _ _
  have ht := count_add (extend B ![u, v]) x
  unfold fixed at h
  unfold Completes
  rw [he]
  split at ht <;> rename_i hh <;> simp [hh] <;> omega

private lemma positive_first {x y u v : Port V} (h : Completes F ![] ∧ Completes B ![x, y, u, v]) :
    positivePart F B x y u v = 1 ∧ contribution F B x y u v = 1 := by
  obtain ⟨hf, hb⟩ := h
  obtain ⟨he, _, hx, hy⟩ := extra_two hb
  have hk : componentCount F = 1 := hf.count
  have hn : ¬ Completes F ![x, y] := by
    intro h'
    have ht : componentCount F = 3 := h'.count
    omega
  have h₁ := conn_of_one hk x.1 x.2
  have h₂ := conn_of_one hk y.1 y.2
  simp [positivePart, vol_diag, hf, hb, hn, contribution, hf.forest, he, sign, bit, hx, hy, h₁, h₂]

private lemma positive_second {x y u v : Port V} (h : Completes F ![x, y] ∧ Completes B ![u, v]) :
    positivePart F B x y u v = 1 ∧ contribution F B x y u v = 1 := by
  obtain ⟨hf, hb⟩ := h
  obtain ⟨hx, hy⟩ := no_pair hf
  have hk : componentCount F = 3 := hf.count
  have hn : ¬ Completes F ![] := by
    intro h'
    have ht : componentCount F = 1 := h'.count
    omega
  have he : fixed B ![u, v] := by unfold fixed; rw [hb.2]; exact hb.1
  have h₁ := conn_of_one hb.2 x.1 x.2
  have h₂ := conn_of_one hb.2 y.1 y.2
  simp [positivePart, vol_diag, hf, hb, hn, contribution, hf.forest, he, sign, bit, hx, hy, h₁, h₂]

private lemma neg_bits (a b c d : Prop)
    (h : ((if a then 1 else 0) - (if c then 1 else 0) : ℤ) *
      ((if b then 1 else 0) - (if d then 1 else 0)) < 0) :
    (¬ a ∧ ¬¬ b ∧ ¬¬ c ∧ ¬ d) ∨ (¬¬ a ∧ ¬ b ∧ ¬ c ∧ ¬¬ d) := by
  split_ifs at h <;> first | norm_num at h; done | tauto

set_option maxHeartbeats 600000 in
private lemma local_lower {x y u v : Port V} (hm : 2 * Nat.card V ≤ F.card + B.card + 6) :
    positivePart F B x y u v - debit F B x y u v ≤ contribution F B x y u v := by
  have hpos := debit_nn F B x y u v
  by_cases h : Completes F ![] ∧ Completes B ![x, y, u, v]
  · rw [(positive_first h).1, (positive_first h).2]; omega
  by_cases h' : Completes F ![x, y] ∧ Completes B ![u, v]
  · rw [(positive_second h').1, (positive_second h').2]; omega
  have hp : positivePart F B x y u v = 0 := by
    simp only [positivePart, vol_diag]
    split_ifs <;> first | norm_num; done | tauto
  rw [hp]
  unfold contribution
  split
  swap
  · omega
  rename_i H
  obtain ⟨hf, hb⟩ := H
  by_cases hsmall : componentCount F = 2 ∧ componentCount (extend B ![u, v]) = 2
  · have h₁ := one_edge F x hf hsmall.1
    have h₂ := one_edge F y hf hsmall.1
    have h₃ := extra_one x hb hsmall.2
    have h₄ := extra_one y hb hsmall.2
    suffices hneg : sign F (extend B ![u, v]) x y < 0 →
        debit F B x y u v = 1 ∧ sign F (extend B ![u, v]) x y = -1 by
      by_cases hn : sign F (extend B ![u, v]) x y < 0
      · obtain ⟨e, f⟩ := hneg hn; rw [e, f]; norm_num
      · omega
    intro hs
    have ho : (Completes F ![x] ∧ ¬ Completes F ![y] ∧
        ¬ Completes B ![x, u, v] ∧ Completes B ![y, u, v]) ∨
        (¬ Completes F ![x] ∧ Completes F ![y] ∧
        Completes B ![x, u, v] ∧ ¬ Completes B ![y, u, v]) := by
      rw [h₁, h₂, h₃, h₄]
      exact neg_bits _ _ _ _ hs
    rcases ho with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · simp only [debit, vol_diag, if_pos a, if_neg b, if_neg c, if_pos d,
        vol_zero_left b, vol_zero_right b]
      refine ⟨by ring, ?_⟩
      rw [h₁] at a; rw [h₂] at b; rw [h₃] at c; rw [h₄] at d
      simp [sign, bit, a, not_not.mp b, not_not.mp c, d]
    · simp only [debit, vol_diag, if_neg a, if_pos b, if_pos c, if_neg d,
        vol_zero_left a, vol_zero_right a]
      refine ⟨by ring, ?_⟩
      rw [h₁] at a; rw [h₂] at b; rw [h₃] at c; rw [h₄] at d
      simp [sign, bit, not_not.mp a, b, c, not_not.mp d]
  · have hcomp : componentCount F = 1 ∨ componentCount (extend B ![u, v]) = 1 := by
      let : Nonempty V := ⟨x.1⟩
      have h₁ := count_pos F
      have h₂ := count_pos (extend B ![u, v])
      unfold Forest at hf
      unfold fixed at hb
      omega
    suffices hs : 0 ≤ sign F (extend B ![u, v]) x y by omega
    rcases hcomp with hc | hc
    · simp only [sign, bit, if_pos (conn_of_one hc _ _)]
      split_ifs <;> norm_num
    · simp only [sign, bit, if_pos (conn_of_one hc _ _)]
      split_ifs <;> norm_num

private def mono (H : Edges V) (x y u v : Port V) :=
  ∑ F ∈ H.powerset, contribution F (H \ F) x y u v

private lemma mono_lower (H : Edges V) (x y u v : Port V) (hsize : 2 * Nat.card V ≤ H.card + 6) :
    pairing H ![u, v] ![x, y] ![u, v] ![x, y] ≤ mono H x y u v := by
  have key := four_identity H x y u v
  have hid : (∑ F ∈ H.powerset,
      (positivePart F (H \ F) x y u v - debit F (H \ F) x y u v)) =
      pairing H ![u, v] ![x, y] ![u, v] ![x, y] := by
    simp only [positivePart, debit, sum_sub_distrib, sum_add_distrib]
    unfold pairing at *
    linarith only [key]
  rw [← hid, mono]
  refine sum_le_sum fun F hF => local_lower ?_
  have hs := card_sdiff_add_card_eq_card (mem_powerset.mp hF)
  omega

private lemma mono_fork (H : Edges V) (a b c d w : V) (hsize : 2 * Nat.card V ≤ H.card + 6) :
    0 ≤ mono H (a, b) (c, d) (a, w) (c, w) := by
  apply le_trans _ (mono_lower H (a, b) (c, d) (a, w) (c, w) hsize)
  exact sum_nonneg fun _ _ => mul_nonneg (fork_sign _ _ _ _ _ _) (fork_sign _ _ _ _ _ _)

end Bound

section Spoke
variable {V : Type*}

private lemma conn_equiv {K : Finset (Sym2 V)} {a b : V} (h : connectivityEvent a b K) (x : V) :
    connectivityEvent x a K ↔ connectivityEvent x b K :=
  ⟨fun hc => SimpleGraph.Reachable.trans hc h,
   fun hc => SimpleGraph.Reachable.trans hc (SimpleGraph.Reachable.symm h)⟩

private lemma meets_end [DecidableEq V] {K : Finset (Sym2 V)} {a b u v : V}
    (hn : ¬ connectivityEvent a b K) (h : connectivityEvent a b (insert s(u, v) K)) :
    connectivityEvent a u K ∨ connectivityEvent a v K := by
  by_contra! hne
  have he := walk_const (fun t => connectivityEvent a t K) (by
    intro x y he
    rcases mem_insert.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne.1, hne.2]
    · exact propext (conn_equiv (mem_conn he) a)) h
  exact hn (he.mp SimpleGraph.Reachable.rfl)

private lemma conn_add_edge [DecidableEq V] (H : Finset (Sym2 V)) (a b u v : V) :
    connectivityEvent a b (insert s(u, v) H) ↔
      connectivityEvent a b H ∨
      connectivityEvent a u H ∧ connectivityEvent b v H ∨
      connectivityEvent a v H ∧ connectivityEvent b u H := by
  constructor
  · intro h
    by_cases hn : connectivityEvent a b H
    · exact Or.inl hn
    have hn' : ¬ connectivityEvent b a H := fun he => hn (SimpleGraph.Reachable.symm he)
    have h₁ := meets_end hn h
    have h₂ := meets_end hn' (SimpleGraph.Reachable.symm h)
    rcases h₁ with ha | ha <;> rcases h₂ with hb | hb
    · exact (hn (SimpleGraph.Reachable.trans ha (SimpleGraph.Reachable.symm hb))).elim
    · exact Or.inr (Or.inl ⟨ha, hb⟩)
    · exact Or.inr (Or.inr ⟨ha, hb⟩)
    · exact (hn (SimpleGraph.Reachable.trans ha (SimpleGraph.Reachable.symm hb))).elim
  · have hs : H ⊆ insert s(u, v) H := subset_insert _ _
    have hu := mem_conn (show s(u, v) ∈ insert s(u, v) H from mem_insert_self _ _)
    rintro (h | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact inc_conn hs h
    · exact SimpleGraph.Reachable.trans (inc_conn hs ha)
        (SimpleGraph.Reachable.trans hu (SimpleGraph.Reachable.symm (inc_conn hs hb)))
    · exact SimpleGraph.Reachable.trans (inc_conn hs ha)
        (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hu)
          (SimpleGraph.Reachable.symm (inc_conn hs hb)))

private def liftEdge : Sym2 V ↪ Sym2 (Option V) := Function.Embedding.some.sym2Map
private def lift (F : Edges V) : Edges (Option V) := F.map liftEdge
private def arm (x : V) : Sym2 (Option V) := s(some x, none)
private def spoke (x : V) (F : Edges (Option V)) : Edges (Option V) := insert (arm x) F
private def star (H : Edges V) (u v w : V) := spoke u (spoke v (spoke w (lift H)))
private def projected (w : V) (x : Option V) : V := x.getD w

@[local simp] private lemma liftEdge_mk (a b : V) : liftEdge s(a, b) = s(some a, some b) := rfl
@[local simp] private lemma arm_eq (a b : V) : arm a = arm b ↔ a = b := by simp [arm]
@[local simp] private lemma arm_absent (a : V) (F : Edges V) : arm a ∉ lift F := by
  intro he
  obtain ⟨e, _, h⟩ := mem_map.mp he
  induction e using Sym2.ind; simp [arm] at h
@[local simp] private lemma lift_card (F : Edges V) : (lift F).card = F.card := card_map _

private lemma lift_reach {a b : V} {F : Edges V} (h : connectivityEvent a b F) :
    connectivityEvent (some a) (some b) (lift F) := by
  apply SimpleGraph.ConnectedComponent.exact
  refine walk_const (fun t => (spanningGraph (lift F)).connectedComponentMk (some t)) ?_ h
  intro u v he
  exact SimpleGraph.ConnectedComponent.sound (mem_conn (mem_map.mpr ⟨s(u, v), he, rfl⟩))

private lemma lift_eq (F : Edges V) (x y : Option V) :
    Option.map (spanningGraph F).connectedComponentMk x =
      Option.map (spanningGraph F).connectedComponentMk y ↔ connectivityEvent x y (lift F) := by
  constructor
  · cases x <;> cases y <;> simp only [Option.map_some, Option.map_none,
      reduceCtorEq, Option.some.injEq, false_implies, true_implies]
    · exact SimpleGraph.Reachable.rfl
    · exact fun h => lift_reach (SimpleGraph.ConnectedComponent.exact h)
  · apply walk_const
    intro u v he
    obtain ⟨e, he, eq⟩ := mem_map.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hx := congrArg some (SimpleGraph.ConnectedComponent.sound (mem_conn he))
      rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx
      · exact hx.symm

private lemma lift_iff (F : Edges V) (a b : V) :
    connectivityEvent (some a) (some b) (lift F) ↔ connectivityEvent a b F := by
  rw [← lift_eq]
  simp only [Option.map_some, Option.some.injEq, SimpleGraph.ConnectedComponent.eq]
  rfl

private def reduces (w : V) (A : Edges (Option V)) (F : Edges V) : Prop :=
  ∀ x y, connectivityEvent x y A ↔ connectivityEvent (projected w x) (projected w y) F

private lemma reduce_one (F : Edges V) (w : V) : reduces w (spoke w (lift F)) F := by
  intro x y
  unfold spoke arm
  rw [conn_add_edge]
  simp only [← lift_eq]
  cases x <;> cases y <;> simp [projected, connectivityEvent, SimpleGraph.ConnectedComponent.eq,
    SimpleGraph.Reachable.rfl]
  exact SimpleGraph.reachable_comm

private lemma reduces.more {A : Edges (Option V)} {F : Edges V} {w : V} (h : reduces w A F)
    (u : V) :
    reduces w (spoke u A) (add F (u, w)) := by
  intro x y
  unfold spoke arm add edge
  unfold reduces at h
  simp only [conn_add_edge, h]
  rfl

variable [Finite V]

private lemma cc_lift (F : Edges V) : componentCount (lift F) = componentCount F + 1 := by
  let : Finite (spanningGraph F).ConnectedComponent := Finite.of_surjective _ (components_onto F)
  rw [count_class (lift F) (Option.map (spanningGraph F).connectedComponentMk) ?_ (lift_eq F)]
  · exact Finite.card_option
  · rintro (_ | p)
    · exact ⟨none, rfl⟩
    · obtain ⟨x, rfl⟩ := components_onto F p
      exact ⟨some x, rfl⟩

private lemma reduces.count {A : Edges (Option V)} {F : Edges V} {w : V} (h : reduces w A F) :
    componentCount A = componentCount F := by
  let p := (spanningGraph F).connectedComponentMk
  refine count_class A (p ∘ projected w) ?_ (fun x y => ?_)
  · intro c
    obtain ⟨x, rfl⟩ := components_onto F c
    exact ⟨some x, rfl⟩
  · exact SimpleGraph.ConnectedComponent.eq.trans (h x y).symm

private lemma lift_forest (F : Edges V) : Forest (lift F) ↔ Forest F := by
  rw [Forest, Forest, lift_card, cc_lift, Finite.card_option]; omega

private lemma single_forest (F : Edges V) (w : V) : Forest (spoke w (lift F)) ↔ Forest F := by
  have h : (spoke w (lift F)).card = F.card + 1 := by simp [spoke]
  rw [Forest, Forest, h, (reduce_one F w).count, Finite.card_option]; omega

private lemma double_forest (F : Edges V) {v w : V} (hvw : v ≠ w) :
    Forest (spoke v (spoke w (lift F))) ↔ fixed F ![(v, w)] := by
  have h : (spoke v (spoke w (lift F))).card = F.card + 1 + 1 := by simp [spoke, hvw]
  have he : extend F ![(v, w)] = add F (v, w) := by
    rw [show (![(v, w)] : Ports V 1) = Fin.cons (v, w) ![] from rfl, extend_cons, extend_zero]
  rw [Forest, fixed, h, ((reduce_one F w).more v).count, Finite.card_option, he]; omega

private lemma star_forest (F : Edges V) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Forest (star F u v w) ↔ fixed F ![(u, w), (v, w)] := by
  have h : (star F u v w).card = F.card + 1 + 1 + 1 := by simp [star, spoke, huv, huw, hvw]
  rw [Forest, fixed, h, star, (((reduce_one F w).more v).more u).count, Finite.card_option, grow₂]
  omega

end Spoke

section Star
variable {V : Type*} [Finite V]

private def up (p : Port V) : Port (Option V) := (some p.1, some p.2)

private def raw (x y : Port V) (F B : Edges V) :=
  if Forest F ∧ Forest B then sign F B x y else (0 : ℤ)

private def coeff [DecidableEq V] (H : Edges V) (x y : Port V) :=
  ∑ F ∈ H.powerset, raw x y F (H \ F)

private def single (x y e : Port V) (F B : Edges V) :=
  if Forest F ∧ fixed B ![e] then sign F (add B e) x y else (0 : ℤ)

private def extra (H : Edges V) (x y e : Port V) :=
  ∑ F ∈ H.powerset, (single x y e F (H \ F) + single x y e (H \ F) F)

private lemma swap_raw (x y : Port V) (F B : Edges V) : raw x y F B = raw x y B F := by
  by_cases h : Forest F <;> by_cases k : Forest B <;> simp [raw, h, k, sign]
  ring

omit [Finite V] in
private lemma reduces.bit {A : Edges (Option V)} {F : Edges V} {w : V} (h : reduces w A F)
    (x : Port V) :
    Sw.bit A (up x) = Sw.bit F x := by
  unfold Sw.bit
  rw [h]; rfl

omit [Finite V] in
private lemma lift_bit (F : Edges V) (x : Port V) : bit (lift F) (up x) = bit F x := by
  unfold bit up
  simp only [lift_iff]

private lemma raw_all (F B : Edges V) (x y : Port V) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    raw (up x) (up y) (lift F) (spoke u (spoke v (spoke w (lift B)))) =
      contribution F B x y (u, w) (v, w) := by
  have h := ((reduce_one B w).more v).more u
  change raw (up x) (up y) (lift F) (star B u v w) = _
  rw [raw, contribution, lift_forest, star_forest _ huv huw hvw]
  simp only [star, grow₂, sign, lift_bit, h.bit]

private lemma raw_mixed (F B : Edges V) (x y : Port V) {u v : V} (w : V)
    (huv : u ≠ v) :
    raw (up x) (up y) (spoke w (lift F)) (spoke u (spoke v (lift B))) =
      single x y (u, v) F B := by
  have h := (reduce_one B v).more u
  rw [raw, single, single_forest, double_forest _ huv]
  simp only [sign, h.bit, (reduce_one F w).bit]

private lemma split_at {α : Type*} [DecidableEq α] {e : α} {H : Finset α}
    (he : e ∉ H) (φ : Finset α → Finset α → ℤ) :
    (∑ S ∈ (insert e H).powerset, φ S (insert e H \ S)) =
      ∑ S ∈ H.powerset, (φ S (insert e (H \ S)) + φ (insert e S) (H \ S)) := by
  rw [sum_add_distrib, sum_powerset_insert he]
  congr 1
  · exact sum_congr rfl fun S hS => by
      rw [insert_sdiff_of_notMem H (show e ∉ S from fun h => he (mem_powerset.mp hS h))]
  · exact sum_congr rfl fun S _ => by rw [insert_sdiff_insert, sdiff_insert_of_notMem he]

private lemma extra_eq (H : Edges V) (x y e : Port V) (he : edge e ∉ H) :
    extra H x y e = coeff (add H e) x y := by
  rw [extra, coeff, add, split_at he]
  have ins (F B : Edges V) (h : edge e ∉ B) :
      raw x y F (insert (edge e) B) = single x y e F B := by
    have h' : extend B ![e] = add B e := by
      rw [show (![e] : Ports V 1) = Fin.cons e ![] from rfl, extend_cons, extend_zero]
    simp only [raw, single, fixed, Forest, h', add, card_insert_of_notMem h]
  refine sum_congr rfl fun F hF => ?_
  rw [ins F _ (fun h => he (mem_sdiff.mp h).1), swap_raw x y (insert _ F),
    ins _ F (fun h => he (mem_powerset.mp hF h))]

omit [Finite V] in
private lemma lift_sum (H : Edges V) (φ : Edges (Option V) → Edges (Option V) → ℤ) :
    (∑ S ∈ (lift H).powerset, φ S (lift H \ S)) =
    ∑ F ∈ H.powerset, φ (lift F) (lift (H \ F)) := by
  symm
  refine sum_bij (fun F _ => lift F) ?_ ?_ ?_ ?_
  · exact fun F hF => mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hF))
  · exact fun _ _ _ _ h => map_inj.mp h
  · intro T ht
    obtain ⟨F, hf, rfl⟩ := subset_map_iff.mp (mem_powerset.mp ht)
    exact ⟨F, mem_powerset.mpr hf, rfl⟩
  · intro F _
    simp only [lift, map_sdiff]

private def appendArm (x : V) (φ : Edges (Option V) → Edges (Option V) → ℤ)
    (R B : Edges (Option V)) := φ R (spoke x B) + φ (spoke x R) B

omit [Finite V] in
private lemma add_arm (x : V) (L : Edges (Option V)) (h : arm x ∉ L)
    (φ : Edges (Option V) → Edges (Option V) → ℤ) :
    (∑ F ∈ (spoke x L).powerset, φ F (spoke x L \ F)) =
      ∑ F ∈ L.powerset, appendArm x φ F (L \ F) :=
  split_at h φ

private lemma star_sum (H : Edges V) (x y : Port V) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    coeff (star H u v w) (up x) (up y) =
      extra H x y (u, v) + extra H x y (u, w) + extra H x y (v, w) +
      2 * mono H x y (u, w) (v, w) := by
  have h₁ : arm u ∉ spoke v (spoke w (lift H)) := by
    simp only [spoke, mem_insert, not_or]
    exact ⟨fun h => huv (by simpa [arm, Sym2.eq_iff] using h),
      fun h => huw (by simpa [arm, Sym2.eq_iff] using h), arm_absent u H⟩
  have h₂ : arm v ∉ spoke w (lift H) := by
    simp only [spoke, mem_insert, not_or]
    exact ⟨fun h => hvw (by simpa [arm, Sym2.eq_iff] using h), arm_absent v H⟩
  have hs : (∑ F ∈ H.powerset, contribution F (H \ F) x y (u, w) (v, w)) =
      ∑ F ∈ H.powerset, contribution (H \ F) F x y (u, w) (v, w) := by
    refine sum_bij' (fun F _ => H \ F) (fun F _ => H \ F)
      (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
    intro F hF
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hF)]
  rw [coeff, star, add_arm _ _ h₁, add_arm _ _ h₂, add_arm _ _ (arm_absent _ _), lift_sum,
      extra, extra, extra, mono, two_mul]
  conv_rhs => rhs; rhs; rw [hs]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun F _ => ?_
  simp only [appendArm]
  rw [swap_raw _ _ (spoke u (spoke v (spoke w (lift F)))) (lift _),
      swap_raw _ _ (spoke v (spoke w (lift F))) _,
      swap_raw _ _ (spoke u (spoke w (lift F))) _,
      swap_raw _ _ (spoke u (spoke v (lift F))) _]
  simp only [raw_all _ _ _ _ huv huw hvw, raw_mixed _ _ _ _ _ huv,
    raw_mixed _ _ _ _ _ huw, raw_mixed _ _ _ _ _ hvw]
  ring

private lemma star_bound (H : Edges V) (a b c d w : V) (hac : a ≠ c) (haw : a ≠ w) (hcw : c ≠ w)
    (hsize : 2 * Nat.card V ≤ H.card + 6) :
    extra H (a, b) (c, d) (a, c) + extra H (a, b) (c, d) (a, w) + extra H (a, b) (c, d) (c, w) ≤
    coeff (star H a c w) (up (a, b)) (up (c, d)) := by
  rw [star_sum _ _ _ hac haw hcw]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (mono_fork H a b c d w hsize))

omit [Finite V] in
private lemma add_card (H : Edges V) (e : Port V) (he : edge e ∉ H) :
    (add H e).card = H.card + 1 :=
  card_insert_of_notMem he

omit [Finite V] in
private lemma star_card (H : Edges V) {a c w : V} (hac : a ≠ c) (haw : a ≠ w) (hcw : c ≠ w) :
    (star H a c w).card = H.card + 3 := by
  have h₁ : arm a ∉ spoke c (spoke w (lift H)) := by
    simp only [spoke, mem_insert, not_or]
    exact ⟨fun h => hac (by simpa [arm, Sym2.eq_iff] using h),
      fun h => haw (by simpa [arm, Sym2.eq_iff] using h), arm_absent a H⟩
  have h₂ : arm c ∉ spoke w (lift H) := by
    simp only [spoke, mem_insert, not_or]
    exact ⟨fun h => hcw (by simpa [arm, Sym2.eq_iff] using h), arm_absent c H⟩
  rw [star, spoke, card_insert_of_notMem h₁, spoke, card_insert_of_notMem h₂,
    spoke, card_insert_of_notMem (arm_absent w H), lift_card]

private lemma coeff_congr_dec (d₁ d₂ : DecidableEq V) (H : Edges V) (x y : Port V) :
    @coeff V _ d₁ H x y = @coeff V _ d₂ H x y := by
  unfold coeff
  refine sum_congr rfl fun F _ => ?_
  have hs : @SDiff.sdiff (Finset (Sym2 V)) (@Finset.instSDiff _ (@Sym2.instDecidableEq V d₁)) H F =
      @SDiff.sdiff (Finset (Sym2 V)) (@Finset.instSDiff _ (@Sym2.instDecidableEq V d₂)) H F := by
    ext e; simp only [mem_sdiff]
  rw [hs]

private lemma coeff_eq [DecidableEq V] (H : Edges V) (a b c d : V) :
    coeff H (a, b) (c, d) =
      let x := fun A => if connectivityEvent a b A then (1 : ℤ) else 0
      let y := fun A => if connectivityEvent c d A then (1 : ℤ) else 0
      ∑ R ∈ H.powerset with
          R.card + componentCount R = Nat.card V ∧
            (H \ R).card + componentCount (H \ R) = Nat.card V,
        (x R - x (H \ R)) * (y R - y (H \ R)) := by
  simp only [sum_filter, coeff, raw, sign, bit, Forest]
  apply sum_congr rfl
  intro F _
  split_ifs
  · rename_i h; exact if_pos h
  · rename_i h; exact if_neg h

private lemma fixed_one (F : Edges V) (e : Port V) (h : edge e ∉ F) :
    fixed F ![e] ↔ Forest (add F e) := by
  have ht : extend F ![e] = add F e := by
    rw [show (![e] : Ports V 1) = Fin.cons e ![] from rfl, extend_cons, extend_zero]
  simp only [fixed, ht, Forest, add, card_insert_of_notMem h]

private lemma fixed_repeat (F : Edges V) (e : Port V) : ¬ fixed (add F e) ![e] := by
  have ht : extend (add F e) ![e] = add F e := by
    rw [show (![e] : Ports V 1) = Fin.cons e ![] from rfl, extend_cons, extend_zero]
    simp [add]
  rw [fixed, ht]
  have := rank_le (add F e)
  omega

private lemma extra_existing (H : Edges V) (x y e : Port V) (he : edge e ∈ H) :
    extra H x y e =
      2 * ∑ F ∈ (H.erase (edge e)).powerset,
        raw x y (add F e) (add (H.erase (edge e) \ F) e) := by
  let K := H.erase (edge e)
  have hk : edge e ∉ K := notMem_erase _ _
  have hsum := split_at hk (fun F B => single x y e F B + single x y e B F)
  rw [show insert (edge e) K = H from insert_erase he] at hsum
  rw [extra, hsum, mul_sum]
  apply sum_congr rfl
  intro F hf
  let B := K \ F
  have hF : edge e ∉ F := fun ht => hk (mem_powerset.mp hf ht)
  have hB : edge e ∉ B := fun ht => hk (mem_sdiff.mp ht).1
  have repeat_zero (X Y : Edges V) : single x y e X (add Y e) = 0 :=
    if_neg fun h => fixed_repeat _ _ h.2
  have one (X Y : Edges V) (hy : edge e ∉ Y) :
      single x y e X Y = raw x y X (add Y e) := by
    simp only [single, raw, fixed_one Y e hy]
  change single x y e F (add B e) + single x y e (add B e) F +
    (single x y e (add F e) B + single x y e B (add F e)) = 2 * raw x y (add F e) (add B e)
  rw [repeat_zero, repeat_zero, one _ _ hF, one _ _ hB, swap_raw x y (add B e)]
  ring

end Star

end
end Sw

/-! ## Part 2: Deficit-preserving reductions (2 * CC I ≤ K.card + 2 * CC (I ∪ K) + 3) -/
section Deficit

variable {V : Type*} [Finite V] [DecidableEq V]

private lemma dense_oriented_def (a b c d : V) {P Q : Finset (Sym2 V)}
    (hd : Disjoint P Q) (hm : 2 ≤ P.card) (I A B : Finset (Sym2 V))
    (hA : A ⊆ I ∪ P) (hB : B ⊆ I ∪ P)
    (h₁ : CC A = CC (I ∪ P)) (h₂ : CC B ≤ CC (I ∪ P) + 1)
    (hI : I ⊆ B)
    (hbal : P.card + CC A + CC B = CC I + CC I)
    (hdef : 2 * CC I ≤ (P ∪ Q).card + 2 * CC (I ∪ (P ∪ Q)) + 3) :
    let x := fun A => if CE a b A then (1 : ℝ) else 0
    let y := fun A => if CE c d A then (1 : ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    (∀ K : Finset (Sym2 V), K.card < (P ∪ Q).card → ∀ C,
      2 * CC C ≤ K.card + 2 * CC (C ∪ K) + 3 → 0 ≤ Z K C C) →
    0 ≤ Z Q A B := by
  intro x y F Z small
  have hs : ∀ R B, F R B = F B R := by intros; unfold F; ring
  have hd' := card_union_of_disjoint hd
  have ht : Z Q A B = Z Q (I ∪ P) B := copy_left a b c d hA h₁ Q B
  rw [ht, show Z Q (I ∪ P) B = Z Q B (I ∪ P) from flip_rel F hs _ _ _]
  by_cases he : CC B = CC (I ∪ P)
  · rw [show Z Q B (I ∪ P) = Z Q (I ∪ P) (I ∪ P) from copy_left a b c d hB he Q _]
    have hdefQ : 2 * CC (I ∪ P) ≤ Q.card + 2 * CC ((I ∪ P) ∪ Q) + 3 := by
      rw [union_assoc]
      omega
    exact small Q (by omega) (I ∪ P) hdefQ
  have hleB := count_anti hB
  obtain ⟨e, he', hc⟩ := one_edge_missing hB (by omega)
  have heP : e ∈ P := by
    rcases mem_union.mp he' with h | h
    · rw [insert_eq_of_mem (hI h)] at hc
      exact (he hc).elim
    · exact h
  have heQ : e ∉ Q := fun h => disjoint_left.mp hd heP h
  have hw : Z (insert e Q) B B = 2 * Z Q B (insert e B) :=
    single_rel F hs _ _ e heQ (by omega)
  have hcopy := (copy_span (insert_subset he' hB) hc Q).1
  have hbu : B ∪ insert e Q = insert e B ∪ Q := by
    ext t; simp only [mem_union, mem_insert]; tauto
  have hdef_eQ : 2 * CC B ≤ (insert e Q).card + 2 * CC (B ∪ insert e Q) + 3 := by
    rw [card_insert_of_notMem heQ, hbu, hcopy, union_assoc]
    omega
  have hz := small (insert e Q) (by rw [card_insert_of_notMem heQ]; omega) B hdef_eQ
  have heq : Z Q (insert e B) B = Z Q (I ∪ P) B :=
    copy_left a b c d (insert_subset he' hB) hc Q _
  have hf (C : Finset (Sym2 V)) : Z Q C B = Z Q B C := flip_rel F hs Q _ _
  rw [hf, hf] at heq
  linarith only [hw, heq, hz]

private lemma dense_reduction_def (a b c d : V) {P Q : Finset (Sym2 V)}
    (hd : Disjoint P Q) (hm : 2 ≤ P.card) (I : Finset (Sym2 V))
    (hdense : 2 * CC I ≤ P.card + 2 * CC (I ∪ P) + 1)
    (hdef : 2 * CC I ≤ (P ∪ Q).card + 2 * CC (I ∪ (P ∪ Q)) + 3) :
    let x := fun A => if CE a b A then (1 : ℝ) else 0
    let y := fun A => if CE c d A then (1 : ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    (∀ K : Finset (Sym2 V), K.card < (P ∪ Q).card → ∀ C,
      2 * CC C ≤ K.card + 2 * CC (C ∪ K) + 3 → 0 ≤ Z K C C) →
    0 ≤ Z (P ∪ Q) I I := by
  intro x y F Z small
  have hs : ∀ R B, F R B = F B R := by intros; unfold F; ring
  rw [show Z (P ∪ Q) I I = _ from sum_decompose hd I I F]
  refine sum_nonneg fun A ha => ?_
  split
  swap
  · exact le_rfl
  rename_i h
  have ha' := union_subset_union (Subset.refl I) (mem_powerset.mp ha)
  have hb' : I ∪ (P \ A) ⊆ I ∪ P := union_subset_union (Subset.refl I) sdiff_subset
  have h₁ := count_anti ha'
  have h₂ := count_anti hb'
  rcases (show CC (I ∪ A) = CC (I ∪ P) ∨ CC (I ∪ (P \ A)) = CC (I ∪ P) by omega) with H | H
  · exact dense_oriented_def a b c d hd hm I _ _ ha' hb' H (by omega) subset_union_left h hdef small
  change 0 ≤ Z Q (I ∪ A) (I ∪ (P \ A))
  rw [show Z Q (I ∪ A) (I ∪ (P \ A)) = Z Q (I ∪ (P \ A)) (I ∪ A) from flip_rel F hs _ _ _]
  exact dense_oriented_def a b c d hd hm I _ _ hb' ha' H (by omega) subset_union_left
    (by omega) hdef small

private lemma interface_rel_def (a b c d : V) {P Q : Finset (Sym2 V)}
    (hd : Disjoint P Q) (hm : 2 ≤ P.card)
    (hl : Nat.card V + CC (P ∪ Q) = CC P + CC Q + 1)
    (hx : CE a b Q) (hy : CE c d Q)
    (hQdef : 2 * Nat.card V ≤ Q.card + 2 * CC Q + 3) :
    let x := fun A => if CE a b A then (1 : ℝ) else 0
    let y := fun A => if CE c d A then (1 : ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    (∀ K : Finset (Sym2 V), K.card < (P ∪ Q).card → ∀ C,
      2 * CC C ≤ K.card + 2 * CC (C ∪ K) + 3 → 0 ≤ Z K C C) →
    0 ≤ Z (P ∪ Q) ∅ ∅ := by
  intro x y F Z small
  obtain ⟨e, he, I, hi, h₀, h₁⟩ := interface_switch hl
  have hc : CC (insert e I) + 1 = CC I := by
    have ht := count_anti (subset_insert e I)
    have hr := count_anti (union_subset_union (subset_insert e I) (Subset.refl Q))
    have hd' : CC I ≤ CC (insert e I) + 1 := by
      induction e using Sym2.ind with
      | _ u v =>
        have hh := count_insert I u v
        split at hh <;> omega
    omega
  have he' : e ∉ Q := fun h => disjoint_left.mp hd he h
  have hcard := card_union_of_disjoint hd
  have hF : ∀ R B, F R B = F B R := by intros; unfold F; ring
  have hdefQI : 2 * CC I ≤ Q.card + 2 * CC (I ∪ Q) + 3 := by omega
  have hdef_eQI : 2 * CC I ≤ (insert e Q).card + 2 * CC (I ∪ insert e Q) + 3 := by
    have hu : I ∪ insert e Q = insert e I ∪ Q := by
      ext t; simp only [mem_union, mem_insert]; tauto
    rw [card_insert_of_notMem he', hu]
    omega
  have hdef_QeI : 2 * CC (insert e I) ≤ Q.card + 2 * CC (insert e I ∪ Q) + 3 := by omega
  have hZ_QI : 0 ≤ Z Q I I := small Q (by omega) I hdefQI
  have hZ_QeI : 0 ≤ Z Q (insert e I) (insert e I) := small Q (by omega) (insert e I) hdef_QeI
  have hZ_mix : 0 ≤ Z Q I (insert e I) := by
    have ht := small (insert e Q) (by rw [card_insert_of_notMem he']; omega) I hdef_eQI
    have hh : Z (insert e Q) I I = 2 * Z Q I (insert e I) := single_rel F hF _ _ e he' hc
    linarith only [ht, hh]
  have hchoose (C D : Finset (Sym2 V)) (hC : C = I ∨ C = insert e I)
      (hD : D = I ∨ D = insert e I) : 0 ≤ Z Q C D := by
    rcases hC with hC | hC <;> rcases hD with hD | hD <;> rw [hC, hD]
    · exact hZ_QI
    · exact hZ_mix
    · have hflip : Z Q (insert e I) I = Z Q I (insert e I) := flip_rel F hF Q (insert e I) I
      rw [hflip]; exact hZ_mix
    · exact hZ_QeI
  have sub (A : Finset (Sym2 V)) (ha : A ⊆ P) :
      ∃ C ⊆ P, (C = I ∨ C = insert e I) ∧
        CC (A ∪ Q) + CC C = CC (C ∪ Q) + CC A := by
    have hu := hi.trans (erase_subset _ _)
    rcases interface_binary hl.le ha with h | h
    · exact ⟨I, hu, Or.inl rfl, by omega⟩
    · exact ⟨insert e I, insert_subset he hu, Or.inr rfl, by omega⟩
  rw [show Z (P ∪ Q) ∅ ∅ = _ from sum_decompose hd ∅ ∅ F]
  apply sum_nonneg
  intro A ha
  split
  swap
  · exact le_rfl
  have ha' := mem_powerset.mp ha
  have hb : P \ A ⊆ P := sdiff_subset
  obtain ⟨C, hC, hh, h₂⟩ := sub A ha'
  obtain ⟨D, hD, hk, h₃⟩ := sub _ hb
  simp only [empty_union]
  change 0 ≤ Z Q A (P \ A)
  have hEq : Z Q A (P \ A) = Z Q C D := change_rel a b c d _ _ _ _ _
    (fun _ hr => ⟨(interface_same ha' hC hl.le h₂ hr hx).1,
      (interface_same ha' hC hl.le h₂ hr hx).2, (interface_same ha' hC hl.le h₂ hr hy).2⟩)
    (fun _ hr => ⟨(interface_same hb hD hl.le h₃ hr hx).1,
      (interface_same hb hD hl.le h₃ hr hx).2, (interface_same hb hD hl.le h₃ hr hy).2⟩)
  rw [hEq]
  exact hchoose C D hh hk

end Deficit

/-! ## Part 3: Active connected component restriction and SwitchStar bridge -/
section Transport

private lemma erase_eq_any {α : Type*} {d₁ d₂ : DecidableEq α} (A : Finset α) (x : α) :
    @Finset.erase _ d₁ A x = @Finset.erase _ d₂ A x := by
  ext y; simp only [mem_erase]

private lemma equiv_ce {V W : Type*} (σ : V ≃ W) (A : Finset (Sym2 V)) (x y : V) :
    CE x y A ↔ CE (σ x) (σ y) (A.map σ.toEmbedding.sym2Map) := by
  constructor
  · intro h
    unfold connectivityEvent at h ⊢
    rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hpq ih =>
      obtain ⟨hmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hpq
      exact ih.tail ((SimpleGraph.fromEdgeSet_adj _).mpr
        ⟨mem_map.mpr ⟨s(p, q), hmem, rfl⟩, σ.injective.ne hne⟩)
  · intro h
    unfold connectivityEvent at h ⊢
    rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
    have hlift : ∀ z : W,
        Relation.ReflTransGen (spanningGraph (A.map σ.toEmbedding.sym2Map)).Adj (σ x) z →
        Relation.ReflTransGen (spanningGraph A).Adj x (σ.symm z) := by
      intro z hz
      induction hz with
      | refl => simpa using Relation.ReflTransGen.refl
      | @tail p q _ hpq ih =>
        obtain ⟨hmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hpq
        obtain ⟨e', he', heq'⟩ := mem_map.mp hmem
        have hmem' : s(σ.symm p, σ.symm q) ∈ A := by
          induction e' using Sym2.ind with
          | _ u v =>
            change s(σ u, σ v) = s(p, q) at heq'
            rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa using he'
            · simpa [Sym2.eq_swap] using he'
        exact ih.tail ((SimpleGraph.fromEdgeSet_adj _).mpr
          ⟨hmem', fun h => hne (by simpa using congrArg σ h)⟩)
    simpa using hlift (σ y) h

private lemma equiv_cc {V W : Type*} [Finite V] [Finite W] (σ : V ≃ W) (A : Finset (Sym2 V)) :
    CC A = CC (A.map σ.toEmbedding.sym2Map) :=
  count_of_quot A (A.map σ.toEmbedding.sym2Map) σ σ.surjective (equiv_ce σ A)

private lemma Z_equiv {V W : Type*} [Finite V] [Finite W] [DecidableEq V] [DecidableEq W]
    (σ : V ≃ W) (a b c d : V) (K I : Finset (Sym2 V)) :
    let x := fun A => if CE a b A then (1 : ℝ) else 0
    let y := fun A => if CE c d A then (1 : ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    let x' := fun A => if CE (σ a) (σ b) A then (1 : ℝ) else 0
    let y' := fun A => if CE (σ c) (σ d) A then (1 : ℝ) else 0
    let F' := fun A B => (x' A - x' B) * (y' A - y' B)
    let Z' := fun (K I J : Finset (Sym2 W)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F' (I ∪ R) (J ∪ (K \ R)) else 0
    let φ := σ.toEmbedding.sym2Map
    Z K I I = Z' (K.map φ) (I.map φ) (I.map φ) := by
  intro x y F Z x' y' F' Z' φ
  have hmu (A B : Finset (Sym2 V)) : A.map φ ∪ B.map φ = (A ∪ B).map φ := by
    ext e; simp only [mem_union, mem_map]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨t, Or.inl ht, rfl⟩
      · exact ⟨t, Or.inr ht, rfl⟩
    · rintro ⟨t, ht | ht, rfl⟩
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr ⟨t, ht, rfl⟩
  unfold Z Z'
  refine sum_bij (fun R _ => R.map φ) ?_ ?_ ?_ ?_
  · intro R hR; exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hR))
  · intro R₁ _ R₂ _ heq; exact map_inj.mp heq
  · intro S hS
    obtain ⟨R, hR, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hS)
    exact ⟨R, mem_powerset.mpr hR, rfl⟩
  · intro R _
    rw [card_map, ← map_sdiff, hmu I R, hmu I (K \ R),
      ← equiv_cc σ I, ← equiv_cc σ (I ∪ R), ← equiv_cc σ (I ∪ (K \ R))]
    simp only [F, F', x, y, x', y', φ, equiv_ce σ]

private lemma cc_disjoint_support {V : Type*} [Finite V]
    {P Q : Finset (Sym2 V)} (S : V → Prop)
    (hP : ∀ x y, s(x, y) ∈ P → S x ∧ S y)
    (hQ : ∀ x y, s(x, y) ∈ Q → ¬ S x ∧ ¬ S y) :
    CC P + CC Q = Nat.card V + CC (P ∪ Q) := by
  have hS_inv : ∀ {x y}, CE x y (P ∪ Q) → (S x ↔ S y) := fun {x y} h =>
    iff_of_eq (walk_const S (fun u v huv => by
      rcases mem_union.mp huv with hp | hq
      · exact propext ⟨fun _ => (hP u v hp).2, fun _ => (hP u v hp).1⟩
      · exact propext ⟨fun hx => ((hQ u v hq).1 hx).elim, fun hy => ((hQ u v hq).2 hy).elim⟩) h)
  have hwalkP : ∀ {u w : V}, (spanningGraph (P ∪ Q)).Walk u w → S u → CE u w P := by
    intro u w p
    induction p with
    | nil => intro _; exact SimpleGraph.Reachable.rfl
    | @cons u v w huv p ih =>
      intro hu
      obtain ⟨hmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp huv
      have hmemP : s(u, v) ∈ P := by
        rcases mem_union.mp hmem with hp | hq
        · exact hp
        · exact ((hQ u v hq).1 hu).elim
      have hv : S v := (hP u v hmemP).2
      exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hmemP, hne⟩)).trans (ih hv)
  have hwalkQ : ∀ {u w : V}, (spanningGraph (P ∪ Q)).Walk u w → ¬ S u → CE u w Q := by
    intro u w p
    induction p with
    | nil => intro _; exact SimpleGraph.Reachable.rfl
    | @cons u v w huv p ih =>
      intro hu
      obtain ⟨hmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp huv
      have hmemQ : s(u, v) ∈ Q := by
        rcases mem_union.mp hmem with hp | hq
        · exact (hu (hP u v hp).1).elim
        · exact hq
      have hv : ¬ S v := (hQ u v hmemQ).2
      exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hmemQ, hne⟩)).trans (ih hv)
  have hP_ce (x y : V) : CE x y P ↔ (S x ∧ S y ∧ CE x y (P ∪ Q)) ∨ (¬ S x ∧ x = y) := by
    constructor
    · intro h
      by_cases hx : S x
      · have hy := (hS_inv (inc_conn subset_union_left h)).mp hx
        exact Or.inl ⟨hx, hy, inc_conn subset_union_left h⟩
      · refine Or.inr ⟨hx, ?_⟩
        have heq := walk_const (fun v => if S v then x else v) (fun u v huv => by
          simp [(hP u v huv).1, (hP u v huv).2]) h
        have hy : ¬ S y := fun hy => hx ((hS_inv (inc_conn subset_union_left h)).mpr hy)
        simpa [hx, hy] using heq
    · rintro (⟨hx, _, ⟨p⟩⟩ | ⟨_, rfl⟩)
      · exact hwalkP p hx
      · exact SimpleGraph.Reachable.rfl
  have hQ_ce (x y : V) : CE x y Q ↔ (¬ S x ∧ ¬ S y ∧ CE x y (P ∪ Q)) ∨ (S x ∧ x = y) := by
    constructor
    · intro h
      by_cases hx : ¬ S x
      · have hy : ¬ S y := fun hy => hx ((hS_inv (inc_conn subset_union_right h)).mpr hy)
        exact Or.inl ⟨hx, hy, inc_conn subset_union_right h⟩
      · push Not at hx
        refine Or.inr ⟨hx, ?_⟩
        have heq := walk_const (fun v => if ¬ S v then x else v) (fun u v huv => by
          simp [(hQ u v huv).1, (hQ u v huv).2]) h
        have hy : S y := (hS_inv (inc_conn subset_union_right h)).mp hx
        simpa [hx, hy] using heq
    · rintro (⟨hx, _, ⟨p⟩⟩ | ⟨_, rfl⟩)
      · exact hwalkQ p hx
      · exact SimpleGraph.Reachable.rfl
  let C := (spanningGraph (P ∪ Q)).ConnectedComponent
  let mk : V → C := (spanningGraph (P ∪ Q)).connectedComponentMk
  let : Finite C := Finite.of_surjective _ (components_onto (P ∪ Q))
  let : Fintype C := Fintype.ofFinite C
  let : Fintype V := Fintype.ofFinite V
  let CS := {c : C // ∃ v, mk v = c ∧ S v}
  let CN := {c : C // ∃ v, mk v = c ∧ ¬ S v}
  have hmkS (v : V) : (∃ u, mk u = mk v ∧ S u) ↔ S v :=
    ⟨fun ⟨u, hu, hsu⟩ => (hS_inv (SimpleGraph.ConnectedComponent.exact hu)).mp hsu,
     fun hv => ⟨v, rfl, hv⟩⟩
  have hmkN (v : V) : (∃ u, mk u = mk v ∧ ¬ S u) ↔ ¬ S v :=
    ⟨fun ⟨u, hu, hsu⟩ => fun hv => hsu ((hS_inv (SimpleGraph.ConnectedComponent.exact hu)).mpr hv),
     fun hv => ⟨v, rfl, hv⟩⟩
  let fP : V → CS ⊕ {v : V // ¬ S v} := fun v =>
    if hv : S v then Sum.inl ⟨mk v, v, rfl, hv⟩ else Sum.inr ⟨v, hv⟩
  have hcP : CC P = Nat.card CS + Nat.card {v : V // ¬ S v} := by
    rw [← Nat.card_sum]
    refine count_class P fP ?_ (fun x y => ?_)
    · rintro (⟨c, v, rfl, hv⟩ | ⟨v, hv⟩)
      · exact ⟨v, by simp [fP, hv]⟩
      · exact ⟨v, by simp [fP, hv]⟩
    · rw [hP_ce]
      by_cases hx : S x <;> by_cases hy : S y
      · simp [fP, hx, hy, CS, mk, connectivityEvent]
        exact ⟨SimpleGraph.ConnectedComponent.exact, SimpleGraph.ConnectedComponent.sound⟩
      · simp [fP, hx, hy]
      · simp [fP, hx, hy]; rintro rfl; exact hx hy
      · simp [fP, hx, hy]
  let fQ : V → {v : V // S v} ⊕ CN := fun v =>
    if hv : S v then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨mk v, v, rfl, hv⟩
  have hcQ : CC Q = Nat.card {v : V // S v} + Nat.card CN := by
    rw [← Nat.card_sum]
    refine count_class Q fQ ?_ (fun x y => ?_)
    · rintro (⟨v, hv⟩ | ⟨c, v, rfl, hv⟩)
      · exact ⟨v, by simp [fQ, hv]⟩
      · exact ⟨v, by simp [fQ, hv]⟩
    · rw [hQ_ce]
      by_cases hx : S x <;> by_cases hy : S y
      · simp [fQ, hx, hy]
      · simp [fQ, hx, hy]; rintro rfl; exact hy hx
      · simp [fQ, hx, hy]
      · simp [fQ, hx, hy, CN, mk, connectivityEvent]
        exact ⟨SimpleGraph.ConnectedComponent.exact, SimpleGraph.ConnectedComponent.sound⟩
  have hsumV : Nat.card {v : V // S v} + Nat.card {v : V // ¬ S v} = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
  have hsumC : Nat.card CS + Nat.card CN = CC (P ∪ Q) := by
    have hdisj : ∀ c : C, (∃ v, mk v = c ∧ ¬ S v) ↔ ¬ (∃ v, mk v = c ∧ S v) := fun c => by
      obtain ⟨v, rfl⟩ := components_onto (P ∪ Q) c
      rw [hmkS, hmkN]
    have hCN : Nat.card CN = Nat.card {c : C // ¬ (∃ v, mk v = c ∧ S v)} :=
      Nat.card_congr (Equiv.subtypeEquivRight hdisj)
    rw [hCN, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, componentCount, Nat.card_eq_fintype_card]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
  omega

private lemma support_subset_comp {V : Type*} [Finite V] {H : Finset (Sym2 V)} {a b : V}
    (hab : a ≠ b) (hu : CE a b H)
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) < Nat.card V + CC H) :
    ∀ u v, s(u, v) ∈ H → CE a u H ∧ CE a v H := by
  intro u v huv
  by_contra hnot
  have hna : ¬ CE a u H := fun hau => hnot ⟨hau, hau.trans (mem_conn huv)⟩
  let P := H.filter (fun e => ∀ x ∈ e, CE a x H)
  have hP_sub : P ⊆ H := filter_subset _ _
  have hnotmem : s(u, v) ∉ P := fun h => hna ((mem_filter.mp h).2 u (Sym2.mem_mk_left u v))
  have hP_ssub : P ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hP_sub, fun heq => hnotmem (heq ▸ huv)⟩
  have hP_ne : P.Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty] at hE
    have hno : ∀ x, s(a, x) ∉ H := fun x hax => by
      have hm : s(a, x) ∈ P := mem_filter.mpr ⟨hax, fun w hw => by
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact SimpleGraph.Reachable.rfl
        · exact mem_conn hax⟩
      rw [hE] at hm; exact notMem_empty _ hm
    have heq := walk_const (fun t => t = a) (fun x y hxy => by
      by_cases hxa : x = a
      · subst hxa; exact (hno y hxy).elim
      · by_cases hya : y = a
        · subst hya; rw [Sym2.eq_swap] at hxy; exact (hno x hxy).elim
        · simp [hxa, hya]) hu
    exact hab (heq.mp rfl).symm
  have hP_supp : ∀ x y, s(x, y) ∈ P → CE a x H ∧ CE a y H := fun x y hxy =>
    ⟨(mem_filter.mp hxy).2 x (Sym2.mem_mk_left x y),
     (mem_filter.mp hxy).2 y (Sym2.mem_mk_right x y)⟩
  have hQ_supp : ∀ x y, s(x, y) ∈ H \ P → ¬ CE a x H ∧ ¬ CE a y H := fun x y hxy => by
    obtain ⟨hmH, hnmP⟩ := mem_sdiff.mp hxy
    have hnx : ¬ CE a x H := fun hax => hnmP (mem_filter.mpr ⟨hmH, fun w hw => by
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hax
      · exact hax.trans (mem_conn hmH)⟩)
    exact ⟨hnx, fun hay => hnx (hay.trans (mem_conn hmH).symm)⟩
  have hcc := cc_disjoint_support (fun x => CE a x H) hP_supp hQ_supp
  rw [union_sdiff_of_subset hP_sub] at hcc
  have hlt := hs P hP_ssub hP_ne
  omega

private lemma extra_existing_real {V : Type*} [Finite V] [DecidableEq V]
    (H : Finset (Sym2 V)) (a b c d : V) (e : V × V) (he_ne : e.1 ≠ e.2)
    (he : s(e.1, e.2) ∈ H) :
    let x := fun A => if CE a b A then (1 : ℝ) else 0
    let y := fun A => if CE c d A then (1 : ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    ((Sw.extra H (a, b) (c, d) e : ℤ) : ℝ) =
      2 * Z (H.erase s(e.1, e.2)) {s(e.1, e.2)} {s(e.1, e.2)} := by
  intro x y F Z
  have hex := Sw.extra_existing H (a, b) (c, d) e he
  rw [hex]
  push_cast
  congr 1
  have her : @Finset.erase _ (@Sym2.instDecidableEq V (Classical.decEq V)) H (Sw.edge e) =
      H.erase s(e.1, e.2) := by
    ext x; simp [Sw.edge]
  let K := H.erase s(e.1, e.2)
  have hk : s(e.1, e.2) ∉ K := notMem_erase _ _
  have hcc_e : CC ({s(e.1, e.2)} : Finset (Sym2 V)) + 1 = Nat.card V := by
    have h := count_insert (∅ : Finset (Sym2 V)) e.1 e.2
    have hn : ¬ CE e.1 e.2 (∅ : Finset (Sym2 V)) := fun hr =>
      he_ne (walk_const id (by simp) hr)
    rw [if_neg hn, count_empty, insert_empty_eq] at h
    exact h
  unfold Z
  refine sum_congr (congrArg powerset her) fun R hR => ?_
  have hRsub : R ⊆ K := mem_powerset.mp (congrArg powerset her ▸ hR)
  have hs_eq : @SDiff.sdiff (Finset (Sym2 V))
      (@Finset.instSDiff _ (@Sym2.instDecidableEq V (Classical.decEq V)))
      (@Finset.erase _ (@Sym2.instDecidableEq V (Classical.decEq V)) H (Sw.edge e)) R = K \ R := by
    rw [her]; ext x; simp [K]
  rw [hs_eq]
  have hRnot : s(e.1, e.2) ∉ R := fun h => hk (hRsub h)
  have hBnot : s(e.1, e.2) ∉ K \ R := fun h => hk (mem_sdiff.mp h).1
  have hu1 : Sw.add R e = {s(e.1, e.2)} ∪ R := by ext x; simp [Sw.add, Sw.edge]
  have hu2 : Sw.add (K \ R) e = {s(e.1, e.2)} ∪ (K \ R) := by ext x; simp [Sw.add, Sw.edge]
  have hc1 : (Sw.add R e).card = R.card + 1 := Sw.add_card R e hRnot
  have hc2 : (Sw.add (K \ R) e).card = (K \ R).card + 1 := Sw.add_card (K \ R) e hBnot
  have hsum : R.card + (K \ R).card = K.card := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card hRsub
  have hb1 := budget_rel ({s(e.1, e.2)} : Finset (Sym2 V)) R
  have hb2 := budget_rel ({s(e.1, e.2)} : Finset (Sym2 V)) (K \ R)
  have hiff : (Sw.Forest (Sw.add R e) ∧ Sw.Forest (Sw.add (K \ R) e)) ↔
      K.card + CC ({s(e.1, e.2)} ∪ R) + CC ({s(e.1, e.2)} ∪ (K \ R)) =
        CC {s(e.1, e.2)} + CC {s(e.1, e.2)} := by
    rw [Sw.Forest, Sw.Forest, hc1, hc2, hu1, hu2]
    omega
  change ((if Sw.Forest (Sw.add R e) ∧ Sw.Forest (Sw.add (K \ R) e) then
      Sw.sign (Sw.add R e) (Sw.add (K \ R) e) (a, b) (c, d) else 0 : ℤ) : ℝ) = _
  simp only [hiff]
  split_ifs with h
  · simp only [Sw.sign, Sw.bit, hu1, hu2, F, x, y]
    push_cast
    split_ifs <;> ring
  · simp

private lemma star_elim_step {m : ℕ} (H : Finset (Sym2 (Fin m))) (a b c d : Fin m)
    (hm : H.card + 5 = 2 * m)
    (hb : ∀ u v, s(u, v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u, v)))
    (v : Fin m) (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d)
    (w : Fin m) (hac : a ≠ c) (haw : a ≠ w) (hcw : c ≠ w)
    (hva' : s(v, a) ∈ H) (hvc' : s(v, c) ∈ H) (hvw' : s(v, w) ∈ H)
    (hdeg3 : ∀ t, s(v, t) ∈ H → t = a ∨ t = c ∨ t = w)
    (ih : ∀ (n' : ℕ) (K : Finset (Sym2 (Fin n'))) (a' b' c' d' : Fin n'),
      K.card < H.card → ∀ I : Finset (Sym2 (Fin n')),
      2 * CC I ≤ K.card + 2 * CC (I ∪ K) + 3 →
      let x := fun A => if CE a' b' A then (1 : ℝ) else 0
      let y := fun A => if CE c' d' A then (1 : ℝ) else 0
      let F := fun A B => (x A - x B) * (y A - y B)
      let Z := fun (K I J : Finset (Sym2 (Fin n'))) =>
        ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
          then F (I ∪ R) (J ∪ (K \ R)) else 0
      0 ≤ Z K I I) :
    let x := fun A => if CE a b A then (1 : ℤ) else 0
    let y := fun A => if CE c d A then (1 : ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = m ∧ (H \ R).card + CC (H \ R) = m,
      (x R - x (H \ R)) * (y R - y (H \ R)) := by
  let V' := {u : Fin m // u ≠ v}
  have hvw_ne : v ≠ w := (hb v w hvw').1
  have hm_pos : 1 ≤ m := by
    have : 0 < m := Fin.pos a; omega
  have hcardV' : Nat.card V' = m - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {u : Fin m // u = v} = 1 := by simp
    rw [h1]
  have hσ_ex : Nonempty (V' ≃ Fin (m - 1)) := by
    apply Fintype.card_eq.mp
    rw [← Nat.card_eq_fintype_card, hcardV', Fintype.card_fin]
  obtain ⟨σ⟩ := hσ_ex
  let eqv : Option V' ≃ Fin m :=
    { toFun := fun o => o.elim v Subtype.val
      invFun := fun u => if h : u = v then none else some ⟨u, h⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some u => simp [u.2]
      right_inv := fun u => by
        by_cases h : u = v <;> simp [h] }
  let a' : V' := ⟨a, hva.symm⟩
  let b' : V' := ⟨b, hvb.symm⟩
  let c' : V' := ⟨c, hvc.symm⟩
  let d' : V' := ⟨d, hvd.symm⟩
  let w' : V' := ⟨w, hvw_ne.symm⟩
  have hac' : a' ≠ c' := fun h => hac (congrArg Subtype.val h)
  have haw' : a' ≠ w' := fun h => haw (congrArg Subtype.val h)
  have hcw' : c' ≠ w' := fun h => hcw (congrArg Subtype.val h)
  let φe : Sym2 (Fin m) ↪ Sym2 (Option V') := eqv.symm.toEmbedding.sym2Map
  let H_opt : Finset (Sym2 (Option V')) := H.map φe
  let H_ext : Finset (Sym2 V') :=
    (H.filter fun e => v ∉ e).preimage (Sym2.map Subtype.val)
      (Set.injOn_of_injective (Sym2.map.injective Subtype.val_injective))
  have hH_opt_eq : H_opt = Sw.star H_ext a' c' w' := by
    ext e
    simp only [H_opt, Sw.star, Sw.spoke, Sw.arm, Sw.lift, Sw.liftEdge, mem_insert, mem_map]
    constructor
    · rintro ⟨e0, he0, rfl⟩
      induction e0 using Sym2.ind with
      | _ p q =>
        have hφe : φe s(p, q) = s(eqv.symm p, eqv.symm q) := rfl
        rw [hφe]
        by_cases hp : p = v
        · subst hp
          have hq : q = a ∨ q = c ∨ q = w := hdeg3 q he0
          rcases hq with rfl | rfl | rfl
          · left; simp [eqv, hva.symm, a', Sym2.eq_swap]
          · right; left; simp [eqv, hvc.symm, c', Sym2.eq_swap]
          · right; right; left; simp [eqv, hvw_ne.symm, w', Sym2.eq_swap]
        · by_cases hq : q = v
          · subst hq
            rw [Sym2.eq_swap] at he0
            have hp' : p = a ∨ p = c ∨ p = w := hdeg3 p he0
            rcases hp' with rfl | rfl | rfl
            · left; simp [eqv, hva.symm, a']
            · right; left; simp [eqv, hvc.symm, c']
            · right; right; left; simp [eqv, hvw_ne.symm, w']
          · right; right; right
            refine ⟨s(⟨p, hp⟩, ⟨q, hq⟩), ?_, by simp [eqv, hp, hq]⟩
            simp only [H_ext, mem_preimage, mem_filter, Sym2.map_mk]
            exact ⟨he0, fun hmem => by rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> contradiction⟩
    · rintro (rfl | rfl | rfl | ⟨e', he', rfl⟩)
      · exact ⟨s(v, a), hva', by change s(eqv.symm v, eqv.symm a) = _; simp [eqv, hva.symm, a', Sym2.eq_swap]⟩
      · exact ⟨s(v, c), hvc', by change s(eqv.symm v, eqv.symm c) = _; simp [eqv, hvc.symm, c', Sym2.eq_swap]⟩
      · exact ⟨s(v, w), hvw', by change s(eqv.symm v, eqv.symm w) = _; simp [eqv, hvw_ne.symm, w', Sym2.eq_swap]⟩
      · induction e' using Sym2.ind with
        | _ p q =>
          simp only [H_ext, mem_preimage, mem_filter, Sym2.map_mk] at he'
          exact ⟨s(p.1, q.1), he'.1, by change s(eqv.symm p.1, eqv.symm q.1) = _; simp [eqv, p.2, q.2]⟩
  have hcard_opt : H_opt.card = H.card := card_map φe
  have hcard_ext : H_ext.card + 3 = H.card := by
    have hs := Sw.star_card H_ext hac' haw' hcw'
    rw [← hH_opt_eq, hcard_opt] at hs
    omega
  have hsize : 2 * Nat.card V' ≤ H_ext.card + 6 := by omega
  have hbd := Sw.star_bound H_ext a' b' c' d' w' hac' haw' hcw' hsize
  have hcoeff_eq : Sw.coeff (Sw.star H_ext a' c' w') (Sw.up (a', b')) (Sw.up (c', d')) =
      Sw.coeff H (a, b) (c, d) := by
    rw [← hH_opt_eq]
    change Sw.coeff H_opt (some a', some b') (some c', some d') = Sw.coeff H (a, b) (c, d)
    rw [Sw.coeff_eq H_opt (some a') (some b') (some c') (some d'), Sw.coeff_eq H a b c d]
    have hcardV : Nat.card (Option V') = Nat.card (Fin m) := Nat.card_congr eqv
    have hce_ab (S : Finset (Sym2 (Fin m))) :
        CE (some a') (some b') (S.map φe) ↔ CE a b S := by
      have h := equiv_ce eqv.symm S a b
      have hae : eqv.symm a = some a' := by simp [eqv, hva.symm, a']
      have hbe : eqv.symm b = some b' := by simp [eqv, hvb.symm, b']
      rw [hae, hbe] at h
      exact h.symm
    have hce_cd (S : Finset (Sym2 (Fin m))) :
        CE (some c') (some d') (S.map φe) ↔ CE c d S := by
      have h := equiv_ce eqv.symm S c d
      have hce : eqv.symm c = some c' := by simp [eqv, hvc.symm, c']
      have hde : eqv.symm d = some d' := by simp [eqv, hvd.symm, d']
      rw [hce, hde] at h
      exact h.symm
    symm
    simp only [sum_filter]
    refine sum_bij (fun R _ => R.map φe) ?_ ?_ ?_ ?_
    · intro R hR; exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hR))
    · intro R₁ _ R₂ _ heq; exact map_inj.mp heq
    · intro S hS
      obtain ⟨R, hR, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hS)
      exact ⟨R, mem_powerset.mpr hR, rfl⟩
    · intro R _
      rw [← map_sdiff, card_map, card_map, ← equiv_cc eqv.symm R, ← equiv_cc eqv.symm (H \ R),
        hcardV, hce_ab, hce_ab, hce_cd, hce_cd]
  let φσ : Sym2 V' ↪ Sym2 (Fin (m - 1)) := σ.toEmbedding.sym2Map
  have hchild (e : V' × V') (he_ne : e.1 ≠ e.2) :
      0 ≤ Sw.extra H_ext (a', b') (c', d') e := by
    by_cases hmem : Sw.edge e ∈ H_ext
    · have hr := extra_existing_real H_ext a' b' c' d' e he_ne hmem
      have hZ_eq := Z_equiv σ a' b' c' d' (H_ext.erase (Sw.edge e)) {Sw.edge e}
      let Kσ := (H_ext.erase (Sw.edge e)).map φσ
      let Iσ := ({Sw.edge e} : Finset (Sym2 V')).map φσ
      have hKcard : Kσ.card < H.card := by
        have hc1 : Kσ.card = (H_ext.erase (Sw.edge e)).card := card_map φσ
        have hc2 := card_erase_of_mem hmem
        omega
      have hcc_Iσ : CC Iσ = m - 2 := by
        rw [← equiv_cc σ {Sw.edge e}]
        have h := count_insert (∅ : Finset (Sym2 V')) e.1 e.2
        have hn : ¬ CE e.1 e.2 (∅ : Finset (Sym2 V')) := fun hr =>
          he_ne (walk_const id (by simp) hr)
        rw [if_neg hn, count_empty, insert_empty_eq, hcardV'] at h
        dsimp only [Sw.edge]
        omega
      have hpos_cc : 1 ≤ CC (Iσ ∪ Kσ) := by
        have hne : Nonempty (Fin (m - 1)) := ⟨σ a'⟩
        exact Sw.count_pos (Iσ ∪ Kσ)
      have hdef_σ : 2 * CC Iσ ≤ Kσ.card + 2 * CC (Iσ ∪ Kσ) + 3 := by
        have hc1 : Kσ.card = (H_ext.erase (Sw.edge e)).card := card_map φσ
        have hc2 := card_erase_of_mem hmem
        have hpos_ext : 1 ≤ H_ext.card := card_pos.mpr ⟨Sw.edge e, hmem⟩
        omega
      have hnn := ih (m - 1) Kσ (σ a') (σ b') (σ c') (σ d') hKcard Iσ hdef_σ
      have hnnR : (0 : ℝ) ≤ (Sw.extra H_ext (a', b') (c', d') e : ℤ) := by
        rw [hr]
        refine mul_nonneg (by norm_num) ?_
        dsimp only [Sw.edge] at hZ_eq
        dsimp only at hZ_eq hnn ⊢
        rw [hZ_eq]
        exact hnn
      exact_mod_cast hnnR
    · rw [Sw.extra_eq H_ext (a', b') (c', d') e hmem]
      let K1 := Sw.add H_ext e
      let Kσ := K1.map φσ
      have hK1card : K1.card = H_ext.card + 1 := Sw.add_card H_ext e hmem
      have hKcard : Kσ.card < H.card := by
        have hc1 : Kσ.card = K1.card := card_map φσ
        omega
      have hpos_cc : 1 ≤ CC Kσ := by
        have hne : Nonempty (Fin (m - 1)) := ⟨σ a'⟩
        exact Sw.count_pos Kσ
      have hdef_σ : 2 * CC (∅ : Finset (Sym2 (Fin (m - 1)))) ≤
          Kσ.card + 2 * CC (∅ ∪ Kσ) + 3 := by
        rw [empty_union, count_empty, Nat.card_fin]
        have hc1 : Kσ.card = K1.card := card_map φσ
        omega
      have hnn := ih (m - 1) Kσ (σ a') (σ b') (σ c') (σ d') hKcard ∅ hdef_σ
      have h0 : 0 ≤ (∑ R ∈ Kσ.powerset with
          R.card + CC R = m - 1 ∧ (Kσ \ R).card + CC (Kσ \ R) = m - 1,
          ((if CE (σ a') (σ b') R then (1 : ℤ) else 0) -
            (if CE (σ a') (σ b') (Kσ \ R) then 1 else 0)) *
          ((if CE (σ c') (σ d') R then 1 else 0) -
            (if CE (σ c') (σ d') (Kσ \ R) then 1 else 0))) :=
        (top_sign Kσ (σ a') (σ b') (σ c') (σ d')).mp hnn
      have hcoeff_σ : Sw.coeff K1 (a', b') (c', d') =
          ∑ R ∈ Kσ.powerset with
            R.card + CC R = m - 1 ∧ (Kσ \ R).card + CC (Kσ \ R) = m - 1,
            ((if CE (σ a') (σ b') R then (1 : ℤ) else 0) -
              (if CE (σ a') (σ b') (Kσ \ R) then 1 else 0)) *
            ((if CE (σ c') (σ d') R then 1 else 0) -
              (if CE (σ c') (σ d') (Kσ \ R) then 1 else 0)) := by
        rw [Sw.coeff_eq K1 a' b' c' d']
        simp only [sum_filter]
        refine sum_bij (fun R _ => R.map φσ) ?_ ?_ ?_ ?_
        · intro R hR; exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hR))
        · intro R₁ _ R₂ _ heq; exact map_inj.mp heq
        · intro S hS
          obtain ⟨R, hR, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hS)
          exact ⟨R, mem_powerset.mpr hR, rfl⟩
        · intro R _
          rw [← map_sdiff, card_map, card_map, ← equiv_cc σ R, ← equiv_cc σ (K1 \ R),
            hcardV', ← equiv_ce σ, ← equiv_ce σ, ← equiv_ce σ, ← equiv_ce σ]
      rw [Sw.coeff_congr_dec _ inferInstance K1, hcoeff_σ]
      exact h0
  have h1 := hchild (a', c') hac'
  have h2 := hchild (a', w') haw'
  have h3 := hchild (c', w') hcw'
  have hfin : 0 ≤ Sw.coeff H (a, b) (c, d) := by
    rw [Sw.coeff_congr_dec _ inferInstance (Sw.star H_ext a' c' w')] at hbd
    rw [← hcoeff_eq]
    linarith [hbd, h1, h2, h3]
  rw [Sw.coeff_eq, Nat.card_fin] at hfin
  exact hfin

end Transport

/-! ## Part 4: Deficit-invariant strong induction and main reduction theorem -/
section MainReduction

private lemma swap_ab_sum {n : ℕ} (H : Finset (Sym2 (Fin n))) (a b c d : Fin n) :
    (∑ R ∈ H.powerset with R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
      ((if CE b a R then (1 : ℤ) else 0) - (if CE b a (H \ R) then 1 else 0)) *
      ((if CE c d R then 1 else 0) - (if CE c d (H \ R) then 1 else 0))) =
    (∑ R ∈ H.powerset with R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
      ((if CE a b R then (1 : ℤ) else 0) - (if CE a b (H \ R) then 1 else 0)) *
      ((if CE c d R then 1 else 0) - (if CE c d (H \ R) then 1 else 0))) := by
  refine sum_congr rfl fun R _ => ?_
  simp only [show ∀ A : Finset (Sym2 (Fin n)), CE b a A ↔ CE a b A from fun _ =>
    SimpleGraph.reachable_comm]

private lemma swap_cd_sum {n : ℕ} (H : Finset (Sym2 (Fin n))) (a b c d : Fin n) :
    (∑ R ∈ H.powerset with R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
      ((if CE a b R then (1 : ℤ) else 0) - (if CE a b (H \ R) then 1 else 0)) *
      ((if CE d c R then 1 else 0) - (if CE d c (H \ R) then 1 else 0))) =
    (∑ R ∈ H.powerset with R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
      ((if CE a b R then (1 : ℤ) else 0) - (if CE a b (H \ R) then 1 else 0)) *
      ((if CE c d R then 1 else 0) - (if CE c d (H \ R) then 1 else 0))) := by
  refine sum_congr rfl fun R _ => ?_
  simp only [show ∀ A : Finset (Sym2 (Fin n)), CE d c A ↔ CE c d A from fun _ =>
    SimpleGraph.reachable_comm]

private lemma deficit_induct (h1 : H1) (h2 : H2) :
    ∀ (m n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      H.card = m →
      ∀ I : Finset (Sym2 (Fin n)),
      2 * CC I ≤ H.card + 2 * CC (I ∪ H) + 3 →
      let x := fun A => if CE a b A then (1 : ℝ) else 0
      let y := fun A => if CE c d A then (1 : ℝ) else 0
      let F := fun A B => (x A - x B) * (y A - y B)
      let Z := fun (K I J : Finset (Sym2 (Fin n))) =>
        ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
          then F (I ∪ R) (J ∪ (K \ R)) else 0
      0 ≤ Z H I I := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n H a b c d hm I hdef x y F Z
    have small (K : Finset (Sym2 (Fin n))) (hk : K.card < H.card) (C : Finset (Sym2 (Fin n)))
        (hC : 2 * CC C ≤ K.card + 2 * CC (C ∪ K) + 3) : 0 ≤ Z K C C :=
      ih K.card (by omega) n K a b c d rfl C hC
    -- 1. Eliminate any dense subset P ⊆ H (preserving deficit ≤ 3)
    by_cases hspI : ∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * CC (I ∪ P) ≤ 2 * CC I
    swap
    · push Not at hspI
      obtain ⟨P, hp, hp', hd⟩ := hspI
      have hq := dense_reduction_def a b c d (P := P) (Q := H \ P)
        disjoint_sdiff_self_right hp' I (by omega)
        (by rw [show P ∪ (H \ P) = H by rw [union_comm, sdiff_union_of_subset hp]]; exact hdef)
      rw [show P ∪ (H \ P) = H by rw [union_comm, sdiff_union_of_subset hp]] at hq
      exact hq small
    -- 2. Quotient by common wiring I to Fin r
    obtain ⟨r, p, hp, hk⟩ := number_classes I
    have hi : CC I = r := (count_class _ p hp hk).trans (Nat.card_fin r)
    let f := Sym2.map p
    have hs (P) (hP : P ⊆ H) (h₂ : 2 ≤ P.card) : P.card + 2 + 2 * CC (P.image f) ≤ 2 * r := by
      have ht := hspI P hP h₂
      rw [hi, count_of_quot _ _ p hp (contract_event I P p hp hk)] at ht
      exact ht
    have hf := sparse_inj H f hs
    let E := H.image f
    have hEcard : E.card = m := (card_image_iff.mpr hf).trans hm
    have hEcc : CC E = CC (I ∪ H) :=
      (count_of_quot _ _ p hp (contract_event I H p hp hk)).symm
    have hEdef : 2 * r ≤ E.card + 2 * CC E + 3 := by omega
    have hEsp : ∀ P ⊆ E, 2 ≤ P.card → P.card + 2 + 2 * CC P ≤ 2 * r := sparse_push H f hs
    refine le_trans ?_ (le_of_eq (through_quotient a b c d H I p hp hk hf).symm)
    -- Now prove 0 ≤ Z_E E ∅ ∅ on Fin r
    let a0 := p a; let b0 := p b; let c0 := p c; let d0 := p d
    let xE := fun A => if CE a0 b0 A then (1 : ℝ) else 0
    let yE := fun A => if CE c0 d0 A then (1 : ℝ) else 0
    let FE := fun A B => (xE A - xE B) * (yE A - yE B)
    let ZE := fun (K I J : Finset (Sym2 (Fin r))) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then FE (I ∪ R) (J ∪ (K \ R)) else 0
    suffices hZE : 0 ≤ ZE E ∅ ∅ by
      simpa only [ZE, FE, xE, yE, a0, b0, c0, d0, empty_union, count_empty, Nat.card_fin] using hZE
    have smallE (K : Finset (Sym2 (Fin r))) (hK : K.card < E.card) (C : Finset (Sym2 (Fin r)))
        (hC : 2 * CC C ≤ K.card + 2 * CC (C ∪ K) + 3) : 0 ≤ ZE K C C :=
      ih K.card (by omega) r K a0 b0 c0 d0 rfl C hC
    -- 3. Non-recursive checks: zero pivot, equal queries, marked edge in E, tightness
    by_cases hpiv : ∃ f ∈ E, ∃ U ⊆ E, ¬ CE a0 b0 U ∧ ¬ CE c0 d0 U ∧
        CE a0 b0 (insert f U) ∧ CE c0 d0 (insert f U)
    swap
    · exact le_of_eq (zero_pivot_rel a0 b0 c0 d0 E hpiv).symm
    obtain ⟨ep, hep, Up, hUp, hnx, hny, hp1, hp2⟩ := hpiv
    have hab : a0 ≠ b0 := fun h => hnx (h ▸ SimpleGraph.Reachable.rfl)
    have hcd : c0 ≠ d0 := fun h => hny (h ▸ SimpleGraph.Reachable.rfl)
    have hu : CE a0 b0 E := inc_conn (insert_subset hep hUp) hp1
    have hv : CE c0 d0 E := inc_conn (insert_subset hep hUp) hp2
    by_cases heq : s(a0, b0) = s(c0, d0)
    · have hxy (R : Finset (Sym2 (Fin r))) : xE R = yE R := by simp only [xE, yE, equal_query heq]
      refine sum_nonneg fun R _ => ?_
      split
      · unfold FE; rw [hxy, hxy]; exact mul_self_nonneg _
      · exact le_rfl
    by_cases hax : s(a0, b0) ∈ E
    · exact top_query a0 b0 c0 d0 E hax
    by_cases hcy : s(c0, d0) ∈ E
    · have hh := top_query c0 d0 a0 b0 E hcy
      refine le_trans hh (le_of_eq ?_)
      refine sum_congr rfl fun R _ => ?_
      dsimp only [FE, xE, yE]
      split <;> first | exact mul_comm _ _ | rfl
    by_cases ht : 2 * r ≤ E.card + 2 * CC E + 2
    · apply (top_sign E a0 b0 c0 d0).mpr
      have h := tight_moment E a0 b0 c0 d0 hax hu hv (by rw [Nat.card_fin]; omega)
      simpa only [Nat.card_fin] using h
    have hlayer : E.card + 2 * CC E + 3 = 2 * r := by omega
    -- 4. Eliminate loops and bridges (preserving deficit ≤ 3)
    by_cases hb : ∀ u v, s(u, v) ∈ E → u ≠ v ∧ CE u v (E.erase s(u, v))
    swap
    · push Not at hb
      obtain ⟨u, v, huv, hbr⟩ := hb
      obtain ⟨rk, hrk⟩ := special_edge (H := E) (u := u) (v := v) (fun h => hbr h.1 h.2)
      let K := E.erase s(u, v)
      have hne_K : s(u, v) ∉ K := notMem_erase _ _
      have hK_lt : K.card < E.card := card_lt_card (erase_ssubset huv)
      have hK_card : K.card + 1 = E.card := by
        have h1 : K.card = E.card - 1 := card_erase_of_mem huv
        have h2 := card_pos.mpr ⟨s(u, v), huv⟩; omega
      have hcc_K : CC E + rk = CC K := by
        have := hrk K Subset.rfl; rwa [insert_erase huv] at this
      have hcc_s : CC ({s(u, v)} : Finset (Sym2 (Fin r))) + rk = r := by
        simpa only [count_empty, insert_empty_eq, Nat.card_fin] using hrk ∅ (empty_subset _)
      have hrk_le : rk ≤ 1 := by
        have := rank_size ({s(u, v)} : Finset (Sym2 (Fin r)))
        rw [card_singleton, Nat.card_fin] at this; omega
      by_cases hrk0 : rk = 0
      · have hKE : insert s(u, v) K = E := insert_erase huv
        refine sum_nonneg fun R hR => ?_
        have hRsub := mem_powerset.mp hR
        by_cases hmem : s(u, v) ∈ R
        · have hR1 : R.erase s(u, v) ⊆ K := fun t ht =>
            mem_erase.mpr ⟨(mem_erase.mp ht).1, hRsub (mem_of_mem_erase ht)⟩
          have h1 := hrk (R.erase s(u, v)) hR1
          rw [insert_erase hmem, hrk0, Nat.add_zero] at h1
          have h2 := rank_size (R.erase s(u, v))
          have h3 := rank_size (E \ R)
          have h4 := card_sdiff_add_card_eq_card hRsub
          have h5 : (R.erase s(u, v)).card + 1 = R.card := by
            have h5a := card_erase_of_mem hmem; have h5b := card_pos.mpr ⟨s(u, v), hmem⟩; omega
          simp only [empty_union, count_empty, Nat.card_fin] at h2 h3 ⊢
          rw [if_neg (by omega)]
        · have hBmem : s(u, v) ∈ E \ R := mem_sdiff.mpr ⟨huv, hmem⟩
          have hB1 : (E \ R).erase s(u, v) ⊆ K := fun t ht =>
            mem_erase.mpr ⟨(mem_erase.mp ht).1, sdiff_subset (mem_of_mem_erase ht)⟩
          have h1 := hrk _ hB1
          rw [insert_erase hBmem, hrk0, Nat.add_zero] at h1
          have h2 := rank_size R
          have h3 := rank_size ((E \ R).erase s(u, v))
          have h4 := card_sdiff_add_card_eq_card hRsub
          have h5 : ((E \ R).erase s(u, v)).card + 1 = (E \ R).card := by
            have h5a := card_erase_of_mem hBmem; have h5b := card_pos.mpr ⟨s(u, v), hBmem⟩; omega
          simp only [empty_union, count_empty, Nat.card_fin] at h2 h3 ⊢
          rw [if_neg (by omega)]
      · have hrk1 : rk = 1 := by omega
        have hdef0 : 2 * CC (∅ : Finset (Sym2 (Fin r))) ≤ K.card + 2 * CC (∅ ∪ K) + 3 := by
          rw [empty_union, count_empty, Nat.card_fin]; omega
        have hdef1 : 2 * CC ({s(u, v)} : Finset (Sym2 (Fin r))) ≤
            K.card + 2 * CC ({s(u, v)} ∪ K) + 3 := by
          rw [singleton_union, insert_erase huv]; omega
        have hw := top_fixed a0 b0 c0 d0 s(u, v) K hne_K rk hrk
          (smallE K hK_lt ∅ hdef0) (smallE K hK_lt {s(u, v)} hdef1)
        rwa [insert_erase huv] at hw
    -- 5. Eliminate 1-separators (preserving deficit ≤ 3)
    by_cases h1sep : ∀ P ⊂ E, P.Nonempty → CC P + CC (E \ P) < r + CC E
    swap
    · push Not at h1sep
      obtain ⟨P, hP, hPne, hPcc⟩ := h1sep
      let Q := E \ P
      have huPQ : P ∪ Q = E := by rw [union_comm, sdiff_union_of_subset hP.1]
      have hdPQ : Disjoint P Q := disjoint_sdiff_self_right
      have hcardPQ : P.card + Q.card = E.card := by rw [← card_union_of_disjoint hdPQ, huPQ]
      have hQne : Q.Nonempty := sdiff_nonempty.mpr (fun h => hP.2 h)
      have hm_eq : Nat.card (Fin r) + CC (P ∪ Q) = CC P + CC Q := by
        refine le_antisymm ?_ (rank_union _ _)
        rw [Nat.card_fin, huPQ]; exact hPcc
      have hS_bd (S : Finset (Sym2 (Fin r))) (hSE : S ⊆ E) (hSne : S.Nonempty) :
          S.card + 2 * CC S + 1 ≤ 2 * r := by
        by_cases h2S : 2 ≤ S.card
        · have := hEsp S hSE h2S; omega
        · obtain ⟨e, he⟩ := hSne
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : x ≠ y := (hb x y (hSE he)).1
            have hcc1 : CC ({s(x, y)} : Finset (Sym2 (Fin r))) + 1 = r := by
              have h := count_insert (∅ : Finset (Sym2 (Fin r))) x y
              have hn : ¬ CE x y (∅ : Finset (Sym2 (Fin r))) := fun hr =>
                hxy (walk_const id (by simp) hr)
              rw [if_neg hn, count_empty, insert_empty_eq, Nat.card_fin] at h; exact h
            have hle : CC S ≤ CC ({s(x, y)} : Finset (Sym2 (Fin r))) :=
              count_anti (singleton_subset_iff.mpr he)
            have hcardS : S.card = 1 := by have := card_pos.mpr ⟨s(x, y), he⟩; omega
            omega
      have hPbd := hS_bd P hP.1 hPne
      have hQbd := hS_bd Q sdiff_subset hQne
      have hdefP : 2 * CC Q ≤ P.card + 2 * CC (Q ∪ P) + 3 := by
        rw [union_comm, huPQ]; rw [Nat.card_fin, huPQ] at hm_eq; omega
      have hdefQ : 2 * CC P ≤ Q.card + 2 * CC (P ∪ Q) + 3 := by
        rw [huPQ]; rw [Nat.card_fin, huPQ] at hm_eq; omega
      have hPlt : P.card < E.card := card_lt_card hP
      have hQlt : Q.card < E.card := by have := card_pos.mpr hPne; omega
      have hz := direct_rel a0 b0 c0 d0 hdPQ hm_eq
        (smallE P hPlt Q hdefP) (smallE Q hQlt P hdefQ)
      rwa [huPQ] at hz
    -- 6. Eliminate query-preserving 2-separators (preserving deficit ≤ 3)
    by_cases h2sep : ∀ P ⊂ E, 2 ≤ P.card → CE a0 b0 (E \ P) → CE c0 d0 (E \ P) →
        CC P + CC (E \ P) + 1 < r + CC E
    swap
    · push Not at h2sep
      obtain ⟨P, hP, hP2, hQab, hQcd, h2cc⟩ := h2sep
      let Q := E \ P
      have huPQ : P ∪ Q = E := by rw [union_comm, sdiff_union_of_subset hP.1]
      have hdPQ : Disjoint P Q := disjoint_sdiff_self_right
      have hcardPQ : P.card + Q.card = E.card := by rw [← card_union_of_disjoint hdPQ, huPQ]
      have hPne : P.Nonempty := card_pos.mp (by omega)
      have h1lt : CC P + CC Q < r + CC E := h1sep P hP hPne
      have h2cc' : r + CC E ≤ CC P + CC Q + 1 := h2cc
      have hl : Nat.card (Fin r) + CC (P ∪ Q) = CC P + CC Q + 1 := by
        rw [Nat.card_fin, huPQ]; omega
      have hPsp := hEsp P hP.1 hP2
      have hQdef : 2 * Nat.card (Fin r) ≤ Q.card + 2 * CC Q + 3 := by
        rw [Nat.card_fin]; omega
      have hsign := interface_rel_def a0 b0 c0 d0 hdPQ hP2 hl hQab hQcd hQdef
      rw [huPQ] at hsign
      exact hsign smallE
    -- 7. Eliminate unmarked degree-2 vertices (preserving deficit ≤ 3)
    by_cases hdeg2 : ∀ v, v ≠ a0 → v ≠ b0 → v ≠ c0 → v ≠ d0 →
        ∀ u w, u ≠ w → s(v, u) ∈ E → s(v, w) ∈ E →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ E
    swap
    · push Not at hdeg2
      obtain ⟨v, hva, hvb, hvc, hvd, u, w, huw, hvu, hvw, hn⟩ := hdeg2
      let e := s(v, u)
      let g := s(v, w)
      let K := (E.erase e).erase g
      have hne_ge : g ≠ e := by
        intro h; rcases Sym2.eq_iff.mp h with h | h <;> grind
      have hg' := mem_erase.mpr ⟨hne_ge, hvw⟩
      have hk : insert g K = E.erase e := insert_erase hg'
      have htE : insert e (insert g K) = E := by rw [hk, insert_erase hvu]
      have hv_abs : ∀ t, s(v, t) ∉ K := fun t hmem => by
        obtain ⟨htw, hmem⟩ := mem_erase.mp hmem
        obtain ⟨htu, hmem⟩ := mem_erase.mp hmem
        exact hn t (fun h => htu (by rw [h])) (fun h => htw (by rw [h])) hmem
      have hh : e ∉ insert g K := by rw [hk]; exact notMem_erase _ _
      have hfact : ∀ f, (f = e ∨ f = g) → ∀ A ⊆ K,
          CC (insert f A) + 1 = CC A ∧ (CE a0 b0 (insert f A) ↔ CE a0 b0 A) ∧
          (CE c0 d0 (insert f A) ↔ CE c0 d0 A) := by
        intro f hf A hA
        have hp : ∃ t, f = s(v, t) ∧ v ≠ t := by
          rcases hf with rfl | rfl
          · exact ⟨u, rfl, (hb _ _ hvu).1⟩
          · exact ⟨w, rfl, (hb _ _ hvw).1⟩
        obtain ⟨t, rfl, ht'⟩ := hp
        have hi_A : ∀ q, s(v, q) ∉ A := fun q h => hv_abs q (hA h)
        exact ⟨by simpa only [if_neg (missing_endpoint hi_A ht')] using count_insert A v t,
          pendant hi_A hva hvb, pendant hi_A hvc hvd⟩
      have hcc_gK : CC (insert g K) + 1 = CC K := (hfact g (.inr rfl) K Subset.rfl).1
      have hcc_E : CC E = CC (insert g K) := by
        have hci := count_insert (E.erase e) v u
        rw [if_pos (hb v u hvu).2, Nat.add_zero] at hci
        change CC (insert e (E.erase e)) = CC (E.erase e) at hci
        rw [insert_erase hvu, ← hk] at hci
        exact hci
      have hcc_e : CC ({e} : Finset (Sym2 (Fin r))) + 1 = r := by
        have h := count_insert (∅ : Finset (Sym2 (Fin r))) v u
        have hn' : ¬ CE v u (∅ : Finset (Sym2 (Fin r))) := fun hr =>
          (hb v u hvu).1 (walk_const id (by simp) hr)
        rw [if_neg hn', count_empty, insert_empty_eq, Nat.card_fin] at h; exact h
      have hcard_gK : (insert g K).card + 1 = E.card := by
        rw [hk, card_erase_of_mem hvu]; have := card_pos.mpr ⟨e, hvu⟩; omega
      have hcard_K : K.card + 2 = E.card := by
        have := card_insert_of_notMem (notMem_erase g (E.erase e))
        change (insert g K).card = K.card + 1 at this
        omega
      have hdefK : 2 * CC (∅ : Finset (Sym2 (Fin r))) ≤ K.card + 2 * CC (∅ ∪ K) + 3 := by
        rw [empty_union, count_empty, Nat.card_fin]; omega
      have hdef_gK : 2 * CC ({e} : Finset (Sym2 (Fin r))) ≤
          (insert g K).card + 2 * CC ({e} ∪ insert g K) + 3 := by
        rw [singleton_union, htE]; omega
      have h₀ := smallE K (by omega) ∅ hdefK
      have h₁ := smallE (insert g K) (by omega) {e} hdef_gK
      rw [← htE]
      exact series_rel a0 b0 c0 d0 hh (notMem_erase _ _) hfact h₀ h₁
    -- 8. Tight / small excess already solved in R2
    apply (top_sign E a0 b0 c0 d0).mpr
    by_cases htight : 2 * r ≤ E.card + 2 * CC E + 2
    · have h := tight_moment E a0 b0 c0 d0 hax hu hv (by rw [Nat.card_fin]; omega)
      simpa only [Nat.card_fin] using h
    by_cases hbig : 3 < E.card + CC E - r
    swap
    · by_cases h3 : 2 < E.card + CC E - r
      · have h := triple_forest E a0 b0 c0 d0 hab hcd heq hax hcy hu hv hb hdeg2
          (by simpa only [Nat.card_fin] using h1sep) (by rw [Nat.card_fin]; omega)
          (by rw [Nat.card_fin]; omega)
        simpa only [Nat.card_fin] using h
      · have hEne : E.Nonempty := by
          by_contra h
          rw [not_nonempty_iff_eq_empty] at h
          exact hab (walk_const id (by simp [h]) hu)
        have hcb := core_bound E a0 b0 c0 d0 hEne hb hdeg2
        rw [Nat.card_fin] at hcb
        have hrs := rank_size E
        rw [Nat.card_fin] at hrs
        have hcc_le : CC E ≤ r := by
          have := count_anti (empty_subset E); rwa [count_empty, Nat.card_fin] at this
        have h := seven_edge_moment E a0 b0 c0 d0 hab hax hcy hu hb hdeg2
          (by simpa only [Nat.card_fin] using h1sep) (by rw [Nat.card_fin]; omega) (by omega)
        simpa only [Nat.card_fin] using h
    -- 9. Restrict to the unique active connected component C0 (forcing CC H' = 1)
    have hsupp := support_subset_comp hab hu (fun P hP hPne => by
      have h := h1sep P hP hPne
      rw [Nat.card_fin]
      convert h using 2
      exact congrArg CC (by ext e; simp only [mem_sdiff]))
    let C0 : Finset (Fin r) := univ.filter (fun v => CE a0 v E)
    have haC0 : a0 ∈ C0 := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.rfl⟩
    have hbC0 : b0 ∈ C0 := mem_filter.mpr ⟨mem_univ _, hu⟩
    have hcC0 : c0 ∈ C0 := by
      by_contra hnc
      have hno : ∀ x, s(c0, x) ∉ E := fun x hcx =>
        hnc (mem_filter.mpr ⟨mem_univ _, (hsupp c0 x hcx).1⟩)
      have heq' := walk_const (fun t => t = c0) (fun x y hxy => by
        by_cases hxc : x = c0
        · subst hxc; exact (hno y hxy).elim
        · by_cases hyc : y = c0
          · subst hyc; rw [Sym2.eq_swap] at hxy; exact (hno x hxy).elim
          · simp [hxc, hyc]) hv
      exact hcd (heq'.mp rfl).symm
    have hdC0 : d0 ∈ C0 := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcC0).2.trans hv⟩
    let k := C0.card
    have hbij_ex : Nonempty (Fin k ≃ {v : Fin r // v ∈ C0}) := by
      apply Fintype.card_eq.mp
      rw [Fintype.card_fin, Fintype.card_coe]
    obtain ⟨σC⟩ := hbij_ex
    let emb : Fin k ↪ Fin r := ⟨fun i => (σC i).1, fun i j h => σC.injective (Subtype.ext h)⟩
    have hemb_symm (x : Fin r) (hx : x ∈ C0) : emb (σC.symm ⟨x, hx⟩) = x := by
      change (σC (σC.symm ⟨x, hx⟩)).1 = x; simp
    let φ : Sym2 (Fin k) ↪ Sym2 (Fin r) := emb.sym2Map
    let H' : Finset (Sym2 (Fin k)) := E.preimage φ (Set.injOn_of_injective φ.injective)
    have hH'_map : H'.map φ = E := by
      ext e
      simp only [H', mem_map, mem_preimage]
      constructor
      · rintro ⟨e', he', rfl⟩; exact he'
      · intro heE
        induction e using Sym2.ind with
        | _ u v =>
          have hu' : u ∈ C0 := mem_filter.mpr ⟨mem_univ _, (hsupp u v heE).1⟩
          have hv' : v ∈ C0 := mem_filter.mpr ⟨mem_univ _, (hsupp u v heE).2⟩
          refine ⟨s(σC.symm ⟨u, hu'⟩, σC.symm ⟨v, hv'⟩), ?_, ?_⟩
          · change s(emb (σC.symm ⟨u, hu'⟩), emb (σC.symm ⟨v, hv'⟩)) ∈ E
            rw [hemb_symm u hu', hemb_symm v hv']; exact heE
          · change s(emb (σC.symm ⟨u, hu'⟩), emb (σC.symm ⟨v, hv'⟩)) = s(u, v)
            rw [hemb_symm u hu', hemb_symm v hv']
    have hH'_card : H'.card = E.card := by rw [← card_map φ, hH'_map]
    -- Connectivity and component count transport for every subset R' ⊆ H'
    have hce_sub (R' : Finset (Sym2 (Fin k))) (x y : Fin k) :
        CE x y R' ↔ CE (emb x) (emb y) (R'.map φ) := by
      constructor
      · intro h
        unfold connectivityEvent at h ⊢
        rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail p q _ hpq ih =>
          obtain ⟨hmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hpq
          exact ih.tail ((SimpleGraph.fromEdgeSet_adj _).mpr
            ⟨mem_map.mpr ⟨s(p, q), hmem, rfl⟩, emb.injective.ne hne⟩)
      · intro h
        unfold connectivityEvent at h ⊢
        rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
        have hmem_emb : ∀ u v : Fin r, s(u, v) ∈ R'.map φ →
            ∃ u' v' : Fin k, u = emb u' ∧ v = emb v' ∧ s(u', v') ∈ R' := by
          intro u v huv
          obtain ⟨e', he', heq'⟩ := mem_map.mp huv
          induction e' using Sym2.ind with
          | _ p q =>
            rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨p, q, rfl, rfl, he'⟩
            · exact ⟨q, p, rfl, rfl, Sym2.eq_swap ▸ he'⟩
        have hlift : ∀ z : Fin r, Relation.ReflTransGen (spanningGraph (R'.map φ)).Adj (emb x) z →
            ∃ z' : Fin k, z = emb z' ∧ Relation.ReflTransGen (spanningGraph R').Adj x z' := by
          intro z hz
          induction hz with
          | refl => exact ⟨x, rfl, Relation.ReflTransGen.refl⟩
          | @tail p q _ hpq ih =>
            obtain ⟨p', rfl, hp'⟩ := ih
            obtain ⟨hmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hpq
            obtain ⟨u', v', hu', hv', huv'⟩ := hmem_emb _ _ hmem
            have hpu : p' = u' := emb.injective hu'
            subst hpu; subst hv'
            exact ⟨v', rfl, hp'.tail ((SimpleGraph.fromEdgeSet_adj _).mpr
              ⟨huv', fun h => hne (congrArg emb h)⟩)⟩
        obtain ⟨y', hy', hpath⟩ := hlift (emb y) h
        rw [emb.injective hy']; exact hpath
    have hcc_sub (R' : Finset (Sym2 (Fin k))) :
        CC (R'.map φ) + k = CC R' + r := by
      have hsuppR : ∀ u v : Fin r, s(u, v) ∈ R'.map φ → u ∈ C0 ∧ v ∈ C0 := by
        intro u v huv
        obtain ⟨e', _, heq'⟩ := mem_map.mp huv
        induction e' using Sym2.ind with
        | _ p q =>
          rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨(σC p).2, (σC q).2⟩
          · exact ⟨(σC q).2, (σC p).2⟩
      let CR := (spanningGraph R').ConnectedComponent
      let mkR := (spanningGraph R').connectedComponentMk
      let : Finite CR := Finite.of_surjective _ (components_onto R')
      let pR : Fin r → CR ⊕ {v : Fin r // v ∉ C0} := fun v =>
        if hv : v ∈ C0 then Sum.inl (mkR (σC.symm ⟨v, hv⟩)) else Sum.inr ⟨v, hv⟩
      have hcc : CC (R'.map φ) = Nat.card CR + Nat.card {v : Fin r // v ∉ C0} := by
        rw [← Nat.card_sum]
        refine count_class (R'.map φ) pR ?_ (fun x y => ?_)
        · rintro (c | ⟨v, hv⟩)
          · obtain ⟨i, rfl⟩ := components_onto R' c
            refine ⟨emb i, ?_⟩
            have hi : emb i ∈ C0 := (σC i).2
            have hsym : σC.symm ⟨emb i, hi⟩ = i := by
              apply σC.injective; apply Subtype.ext; exact hemb_symm (emb i) hi
            simp only [pR, dif_pos hi, hsym]; rfl
          · exact ⟨v, by simp [pR, hv]⟩
        · by_cases hx : x ∈ C0 <;> by_cases hy : y ∈ C0
          · simp only [pR, dif_pos hx, dif_pos hy, Sum.inl.injEq]
            have hx' : emb (σC.symm ⟨x, hx⟩) = x := hemb_symm x hx
            have hy' : emb (σC.symm ⟨y, hy⟩) = y := hemb_symm y hy
            have h1' : mkR (σC.symm ⟨x, hx⟩) = mkR (σC.symm ⟨y, hy⟩) ↔ CE (σC.symm ⟨x, hx⟩) (σC.symm ⟨y, hy⟩) R' :=
              ⟨SimpleGraph.ConnectedComponent.exact, SimpleGraph.ConnectedComponent.sound⟩
            exact h1'.trans ((hce_sub R' _ _).trans (by rw [hx', hy']))
          · simp only [pR, dif_pos hx, dif_neg hy, reduceCtorEq, false_iff]
            intro hxy
            have hinv := walk_const (fun v => v ∈ C0)
              (fun u v huv => propext ⟨fun _ => (hsuppR u v huv).2, fun _ => (hsuppR u v huv).1⟩) hxy
            exact hy (hinv.mp hx)
          · simp only [pR, dif_neg hx, dif_pos hy, reduceCtorEq, false_iff]
            intro hxy
            have hinv := walk_const (fun v => v ∈ C0)
              (fun u v huv => propext ⟨fun _ => (hsuppR u v huv).2, fun _ => (hsuppR u v huv).1⟩) hxy
            exact hx (hinv.mpr hy)
          · simp only [pR, dif_neg hx, dif_neg hy, Sum.inr.injEq, Subtype.mk.injEq]
            constructor
            · rintro rfl; exact SimpleGraph.Reachable.rfl
            · intro hxy
              have hconst := walk_const (fun v => if v ∈ C0 then x else v)
                (fun u v huv => by simp [(hsuppR u v huv).1, (hsuppR u v huv).2]) hxy
              simp only [hx, hy, ↓reduceIte] at hconst
              exact hconst
      have hcomp : Nat.card {v : Fin r // v ∉ C0} + k = r := by
        have hle : k ≤ r := by
          have := card_le_univ C0; simpa only [card_univ, Fintype.card_fin] using this
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
        have hcoe : Fintype.card {v : Fin r // v ∈ C0} = k := Fintype.card_coe C0
        rw [hcoe]
        exact Nat.sub_add_cancel hle
      have hcr : Nat.card CR = CC R' := rfl
      omega
    -- Transfer endpoints and structural hypotheses to H' on Fin k
    let a' : Fin k := σC.symm ⟨a0, haC0⟩
    let b' : Fin k := σC.symm ⟨b0, hbC0⟩
    let c' : Fin k := σC.symm ⟨c0, hcC0⟩
    let d' : Fin k := σC.symm ⟨d0, hdC0⟩
    have ha'_emb : emb a' = a0 := hemb_symm a0 haC0
    have hb'_emb : emb b' = b0 := hemb_symm b0 hbC0
    have hc'_emb : emb c' = c0 := hemb_symm c0 hcC0
    have hd'_emb : emb d' = d0 := hemb_symm d0 hdC0
    have hH'_conn : CC H' = 1 := by
      have : Nonempty (Fin k) := ⟨a'⟩
      refine Sw.one_of_conn fun x y => ?_
      rw [hce_sub H' x y, hH'_map]
      have hx : CE a0 (emb x) E := (mem_filter.mp (σC x).2).2
      have hy : CE a0 (emb y) E := (mem_filter.mp (σC y).2).2
      exact hx.symm.trans hy
    have hcc_E_val : CC E + k = 1 + r := by
      have := hcc_sub H'
      rwa [hH'_map, hH'_conn] at this
    have hH'_layer : H'.card + 5 = 2 * k := by omega
    have h8k : 8 ≤ k := by omega
    -- Show the signed sum on E equals the signed sum on H'
    suffices hH'_nn :
        let x' := fun A => if CE a' b' A then (1 : ℤ) else 0
        let y' := fun A => if CE c' d' A then (1 : ℤ) else 0
        0 ≤ ∑ R ∈ H'.powerset with
            R.card + CC R = k ∧ (H' \ R).card + CC (H' \ R) = k,
          (x' R - x' (H' \ R)) * (y' R - y' (H' \ R)) by
      have hsum_eq :
          (∑ R ∈ H'.powerset with
              R.card + CC R = k ∧ (H' \ R).card + CC (H' \ R) = k,
            ((if CE a' b' R then (1 : ℤ) else 0) - (if CE a' b' (H' \ R) then 1 else 0)) *
            ((if CE c' d' R then 1 else 0) - (if CE c' d' (H' \ R) then 1 else 0))) =
          (∑ R ∈ E.powerset with
              R.card + CC R = r ∧ (E \ R).card + CC (E \ R) = r,
            ((if CE a0 b0 R then (1 : ℤ) else 0) - (if CE a0 b0 (E \ R) then 1 else 0)) *
            ((if CE c0 d0 R then 1 else 0) - (if CE c0 d0 (E \ R) then 1 else 0))) := by
        simp only [sum_filter]
        refine sum_bij (fun R _ => R.map φ) ?_ ?_ ?_ ?_
        · intro R hR; exact mem_powerset.mpr (hH'_map ▸ map_subset_map.mpr (mem_powerset.mp hR))
        · intro R₁ _ R₂ _ heq; exact map_inj.mp heq
        · intro T hT
          obtain ⟨R, hR, rfl⟩ := subset_map_iff.mp (hH'_map ▸ mem_powerset.mp hT)
          exact ⟨R, mem_powerset.mpr hR, rfl⟩
        · intro R _
          have hms : E \ R.map φ = (H' \ R).map φ := by rw [← hH'_map, map_sdiff]
          rw [hms, card_map, card_map]
          have h1 := hcc_sub R
          have h2 := hcc_sub (H' \ R)
          have hce1 : CE a0 b0 (R.map φ) ↔ CE a' b' R := by
            rw [← ha'_emb, ← hb'_emb]; exact (hce_sub R a' b').symm
          have hce2 : CE a0 b0 ((H' \ R).map φ) ↔ CE a' b' (H' \ R) := by
            rw [← ha'_emb, ← hb'_emb]; exact (hce_sub (H' \ R) a' b').symm
          have hce3 : CE c0 d0 (R.map φ) ↔ CE c' d' R := by
            rw [← hc'_emb, ← hd'_emb]; exact (hce_sub R c' d').symm
          have hce4 : CE c0 d0 ((H' \ R).map φ) ↔ CE c' d' (H' \ R) := by
            rw [← hc'_emb, ← hd'_emb]; exact (hce_sub (H' \ R) c' d').symm
          have hcond : (R.card + CC R = k ∧ (H' \ R).card + CC (H' \ R) = k) ↔
              (R.card + CC (R.map φ) = r ∧ (H' \ R).card + CC ((H' \ R).map φ) = r) := by omega
          simp only [hcond, hce1, hce2, hce3, hce4]
      simpa only [← hsum_eq] using hH'_nn
    -- Verify structural hypotheses on H'
    have hab' : a' ≠ b' := fun h => hab (by rw [← ha'_emb, ← hb'_emb, h])
    have hcd' : c' ≠ d' := fun h => hcd (by rw [← hc'_emb, ← hd'_emb, h])
    have heq' : s(a', b') ≠ s(c', d') := fun h => heq (by
      have := congrArg φ h
      simpa [φ, ha'_emb, hb'_emb, hc'_emb, hd'_emb] using this)
    have hmem_iff (u v : Fin k) : s(u, v) ∈ H' ↔ s(emb u, emb v) ∈ E := by
      constructor
      · intro h; rw [← hH'_map]; exact mem_map.mpr ⟨s(u, v), h, rfl⟩
      · intro h; exact mem_preimage.mpr (by simpa [φ] using h)
    have hax' : s(a', b') ∉ H' := fun h => hax (by rw [← ha'_emb, ← hb'_emb]; exact (hmem_iff _ _).mp h)
    have hcy' : s(c', d') ∉ H' := fun h => hcy (by rw [← hc'_emb, ← hd'_emb]; exact (hmem_iff _ _).mp h)
    have hb' : ∀ u v : Fin k, s(u, v) ∈ H' → u ≠ v ∧ CE u v (H'.erase s(u, v)) := by
      intro u v huv
      have hEuv := (hmem_iff u v).mp huv
      obtain ⟨hne, hconn⟩ := hb (emb u) (emb v) hEuv
      refine ⟨fun h => hne (congrArg emb h), ?_⟩
      rw [hce_sub (H'.erase s(u, v)) u v]
      have her : (H'.erase s(u, v)).map φ = E.erase s(emb u, emb v) := by
        rw [← hH'_map, map_erase]; rfl
      rwa [her]
    have hdeg2' : ∀ v : Fin k, v ≠ a' → v ≠ b' → v ≠ c' → v ≠ d' →
        ∀ u w, u ≠ w → s(v, u) ∈ H' → s(v, w) ∈ H' →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H' := by
      intro v hva hvb hvc hvd u w huw hvu hvw
      have h1 : emb v ≠ a0 := fun h => hva (emb.injective (h.trans ha'_emb.symm))
      have h2 : emb v ≠ b0 := fun h => hvb (emb.injective (h.trans hb'_emb.symm))
      have h3 : emb v ≠ c0 := fun h => hvc (emb.injective (h.trans hc'_emb.symm))
      have h4 : emb v ≠ d0 := fun h => hvd (emb.injective (h.trans hd'_emb.symm))
      obtain ⟨t0, htu, htw, hvt0⟩ := hdeg2 (emb v) h1 h2 h3 h4 (emb u) (emb w)
        (emb.injective.ne huw) ((hmem_iff v u).mp hvu) ((hmem_iff v w).mp hvw)
      have htC0 : t0 ∈ C0 := mem_filter.mpr ⟨mem_univ _, (hsupp (emb v) t0 hvt0).2⟩
      let t : Fin k := σC.symm ⟨t0, htC0⟩
      have ht_emb : emb t = t0 := hemb_symm t0 htC0
      refine ⟨t, fun h => htu (by rw [← ht_emb, h]), fun h => htw (by rw [← ht_emb, h]), ?_⟩
      exact (hmem_iff v t).mpr (ht_emb.symm ▸ hvt0)
    -- 10. Eliminate any unmarked cross-degree-3 vertex via SwitchStar
    by_cases hcross : ∀ v : Fin k, v ≠ a' → v ≠ b' → v ≠ c' → v ≠ d' →
        ∀ x y w, x ≠ y → x ≠ w → y ≠ w →
        (x = a' ∨ x = b') → (y = c' ∨ y = d') →
        s(v, x) ∈ H' → s(v, y) ∈ H' → s(v, w) ∈ H' →
        ∃ t, t ≠ x ∧ t ≠ y ∧ t ≠ w ∧ s(v, t) ∈ H'
    swap
    · push Not at hcross
      obtain ⟨v, hva, hvb, hvc, hvd, x, y, w, hxy, hxw, hyw, hxab, hycd, hvx, hvy, hvw, hno⟩ := hcross
      have hdeg3 : ∀ t, s(v, t) ∈ H' → t = x ∨ t = y ∨ t = w := by
        intro t hvt
        by_contra hnot
        push Not at hnot
        exact hno t hnot.1 hnot.2.1 hnot.2.2 hvt
      have hih : ∀ (n' : ℕ) (K : Finset (Sym2 (Fin n'))) (a₁ b₁ c₁ d₁ : Fin n'),
          K.card < H'.card → ∀ I : Finset (Sym2 (Fin n')),
          2 * CC I ≤ K.card + 2 * CC (I ∪ K) + 3 →
          let x1 := fun A => if CE a₁ b₁ A then (1 : ℝ) else 0
          let y1 := fun A => if CE c₁ d₁ A then (1 : ℝ) else 0
          let F1 := fun A B => (x1 A - x1 B) * (y1 A - y1 B)
          let Z1 := fun (K I J : Finset (Sym2 (Fin n'))) =>
            ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
              then F1 (I ∪ R) (J ∪ (K \ R)) else 0
          0 ≤ Z1 K I I := fun n' K a₁ b₁ c₁ d₁ hK I hCI =>
        ih K.card (by omega) n' K a₁ b₁ c₁ d₁ rfl I hCI
      rcases hxab with rfl | rfl <;> rcases hycd with rfl | rfl
      · exact star_elim_step H' a' b' c' d' hH'_layer hb' v hva hvb hvc hvd w hxy hxw hyw
          hvx hvy hvw hdeg3 hih
      · dsimp only; rw [← swap_cd_sum H' a' b' c' d']
        exact star_elim_step H' a' b' d' c' hH'_layer hb' v hva hvb hvd hvc w hxy hxw hyw
          hvx hvy hvw hdeg3 hih
      · dsimp only; rw [← swap_ab_sum H' a' b' c' d']
        exact star_elim_step H' b' a' c' d' hH'_layer hb' v hvb hva hvc hvd w hxy hxw hyw
          hvx hvy hvw hdeg3 hih
      · dsimp only; rw [← swap_ab_sum H' a' b' c' d', ← swap_cd_sum H' b' a' c' d']
        exact star_elim_step H' b' a' d' c' hH'_layer hb' v hvb hva hvd hvc w hxy hxw hyw
          hvx hvy hvw hdeg3 hih
    -- Remaining structural hypotheses on H'
    have h1sep' : ∀ P ⊂ H', P.Nonempty → CC P + CC (H' \ P) < k + 1 := by
      intro P hP hPne
      have hmap_ssub : P.map φ ⊂ E := hH'_map ▸ map_ssubset_map.mpr hP
      have h1 := h1sep (P.map φ) hmap_ssub hPne.map
      have hms : E \ P.map φ = (H' \ P).map φ := by rw [← hH'_map, map_sdiff]
      rw [hms] at h1
      have hc1 := hcc_sub P
      have hc2 := hcc_sub (H' \ P)
      omega
    have h2sep' : ∀ P ⊂ H', 2 ≤ P.card → CE a' b' (H' \ P) → CE c' d' (H' \ P) →
        CC P + CC (H' \ P) + 1 < k + 1 := by
      intro P hP hP2 hQab hQcd
      have hmap_ssub : P.map φ ⊂ E := hH'_map ▸ map_ssubset_map.mpr hP
      have hms : E \ P.map φ = (H' \ P).map φ := by rw [← hH'_map, map_sdiff]
      have hQabE : CE a0 b0 (E \ P.map φ) := by
        rw [hms, ← ha'_emb, ← hb'_emb]; exact (hce_sub (H' \ P) a' b').mp hQab
      have hQcdE : CE c0 d0 (E \ P.map φ) := by
        rw [hms, ← hc'_emb, ← hd'_emb]; exact (hce_sub (H' \ P) c' d').mp hQcd
      have h2' := h2sep (P.map φ) hmap_ssub (by rw [card_map]; exact hP2) hQabE hQcdE
      rw [hms] at h2'
      have hc1 := hcc_sub P
      have hc2 := hcc_sub (H' \ P)
      omega
    have hpiv' : ∃ f ∈ H', ∃ U ⊆ H', ¬ CE a' b' U ∧ ¬ CE c' d' U ∧
        CE a' b' (insert f U) ∧ CE c' d' (insert f U) := by
      obtain ⟨ep', hep', rfl⟩ := mem_map.mp (hH'_map ▸ hep)
      obtain ⟨Up', hUp', rfl⟩ := subset_map_iff.mp (hH'_map ▸ hUp)
      refine ⟨ep', hep', Up', hUp', ?_, ?_, ?_, ?_⟩
      · intro h; exact hnx (by rw [← ha'_emb, ← hb'_emb]; exact (hce_sub Up' a' b').mp h)
      · intro h; exact hny (by rw [← hc'_emb, ← hd'_emb]; exact (hce_sub Up' c' d').mp h)
      · rw [hce_sub (insert ep' Up') a' b', ha'_emb, hb'_emb, map_insert]; exact hp1
      · rw [hce_sub (insert ep' Up') c' d', hc'_emb, hd'_emb, map_insert]; exact hp2
    have hsp' : ∀ P ⊆ H', 2 ≤ P.card → P.card + 2 + 2 * CC P ≤ 2 * k := by
      intro P hP hP2
      have hmap_sub : P.map φ ⊆ E := hH'_map ▸ map_subset_map.mpr hP
      have hspE := hEsp (P.map φ) hmap_sub (by rw [card_map]; exact hP2)
      rw [card_map] at hspE
      have hcP := hcc_sub P
      omega
    -- 11. Final split into H1 (nontrivial 2-separator) and H2 (3-connected)
    by_cases h3conn : ∀ P ⊂ H', 2 ≤ P.card → 2 ≤ (H' \ P).card →
        CC P + CC (H' \ P) + 1 < k + 1
    · exact h2 k H' a' b' c' d' hab' hcd' heq' hax' hcy' hH'_conn hb' hdeg2' hcross
        h1sep' h2sep' hpiv' h8k hH'_layer hsp' h3conn
    · push Not at h3conn
      obtain ⟨P, hP, hP2, hQ2, hge⟩ := h3conn
      have h1lt := h1sep' P hP (card_pos.mp (by omega))
      have heq_sep : CC P + CC (H' \ P) + 1 = k + 1 := by omega
      exact h1 k H' a' b' c' d' hab' hcd' heq' hax' hcy' hH'_conn hb' hdeg2' hcross
        h1sep' h2sep' hpiv' h8k hH'_layer hsp' ⟨P, hP, hP2, hQ2, heq_sep⟩

end MainReduction

theorem main : H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1.H1 := by
  intro h1 h2 n H a b c d _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlayer _
  apply (top_sign H a b c d).mp
  exact deficit_induct h1 h2 H.card n H a b c d rfl ∅
    (by rw [empty_union, count_empty, Nat.card_fin]; omega)

end OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R2
