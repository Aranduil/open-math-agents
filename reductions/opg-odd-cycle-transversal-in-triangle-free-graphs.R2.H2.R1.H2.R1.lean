import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of opg-odd-cycle-transversal-in-triangle-free-graphs.R2.H2.R1.H2 into three steps,
-- with H1 and H2 proved in full in this run and only H3 remaining open:
-- 1. Unconditional glue clebschHom_bound: any graph admitting a 5-bit Hamming-distance-at-least-4
--    coloring (homomorphism into the 32-vertex Clebsch double cover, where every edge has at most
--    one monochromatic coordinate out of five) satisfies 5 * best G w <= cost G false w < 2 / 5,
--    discharging all Clebsch-colorable graphs of arbitrary size (including all circular chromatic
--    number <= 5/2 graphs, Petersen, Grotzsch on 11 vertices, Clebsch on 16 vertices, and blow-ups).
-- 2. Unconditional glue indep_weight_le_half and row_le_half: the Hall inequality in narrow G w
--    caps every independent set weight and every weighted vertex degree at 1 / 2.
-- 3. H1 (proved): every twin-free maximal triangle-free graph on at most 7 vertices satisfies
--    clebschHom G (in fact is bipartite or C5), discharging all twin-free critical cores with
--    Fintype.card V <= 7 (and hence all arbitrarily large weighted blow-ups of <= 7-vertex cores).
-- 4. H2 (proved): weighted Erdos-Faudree-Pach-Spencer four-cycle codegree bound discharging the
--    entire low-density regime cost G false w <= 43 / 250.
-- 5. H3 (open, strictly easier than R2.H2.R1.H2): restricts to twin-free maximal triangle-free
--    cores with 8 <= Fintype.card V, not clebschHom G (which further excludes the unique 8-vertex,
--    unique 9-vertex, both 10-vertex, and Grotzsch 11-vertex twin-free maximal triangle-free
--    non-bipartite cores), weighted density strictly above 43 / 250, and all independent sets
--    and vertex degrees capped at 1 / 2.

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

private def entry (G : SimpleGraph V) (c : V → Bool) (i j : V) : ℝ :=
  if G.Adj i j ∧ c i = c j then 1 else 0

private def row (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, entry G c i j * w j

private def cost (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) : ℝ :=
  ∑ i, w i * row G c w i

private def best (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun c => cost G c w)

private lemma best_le (G : SimpleGraph V) (w : V → ℝ) (c : V → Bool) :
    best G w ≤ cost G c w :=
  inf'_le _ (mem_univ c)

private def balanced (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  (fun _ : V => best G w) ∈ convexHull ℝ
    ((fun c => row G c w) '' {c | cost G c w = best G w})

private def rigid (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  ∀ d : V → ℝ, d ≠ 0 → ∑ i, d i = 0 → 0 ≤ ∑ i, w i * d i →
    ∃ c, cost G c w = best G w ∧
      ((∑ i, d i * row G c w i) < 0 ∨
       (∑ i, d i * row G c w i) = 0 ∧ cost G c d < 0)

private def narrow (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  (∀ f : V → ℝ, (∀ i j, G.Adj i j → f i + f j ≤ 0) → ∑ i, w i * f i ≤ 0) ∧
  cost G (fun _ => false) w < 2 / 5 ∧
  2 * (∑ i, w i * (row G (fun _ => false) w i) ^ 2) + 2 / 25 <
    cost G (fun _ => false) w

private def clebschHom {U : Type} (G : SimpleGraph U) : Prop :=
  ∃ φ : U → Fin 5 → Bool,
    ∀ i j : U, G.Adj i j → ∀ k₁ k₂ : Fin 5, φ i k₁ = φ j k₁ → φ i k₂ = φ j k₂ → k₁ = k₂

private lemma clebschHom_bound {G : SimpleGraph V} {w : V → ℝ}
    (hw : w ∈ stdSimplex ℝ V) (hp : cost G (fun _ => false) w < 2 / 5)
    (hc : clebschHom G) : best G w ≤ 2 / 25 := by
  rcases hc with ⟨φ, hφ⟩
  let c : Fin 5 → V → Bool := fun k x => φ x k
  have hentry (i j : V) :
      (∑ k : Fin 5, entry G (c k) i j) ≤ entry G (fun _ => false) i j := by
    by_cases hadj : G.Adj i j
    · simp only [entry, hadj, true_and]
      by_cases hex : ∃ k₀ : Fin 5, φ i k₀ = φ j k₀
      · rcases hex with ⟨k₀, hk₀⟩
        have hsum : (∑ k : Fin 5, if c k i = c k j then (1 : ℝ) else 0) =
            ∑ k : Fin 5, if k = k₀ then (1 : ℝ) else 0 := by
          refine sum_congr rfl fun k _ => ?_
          by_cases hk : k = k₀
          · subst hk; simp [c, hk₀]
          · have hne : φ i k ≠ φ j k := fun heq => hk (hφ i j hadj k k₀ heq hk₀)
            simp [c, hne, hk]
        rw [hsum]
        simp
      · push Not at hex
        have hzero : (∑ k : Fin 5, if c k i = c k j then (1 : ℝ) else 0) = 0 :=
          sum_eq_zero fun k _ => by simp [c, hex k]
        rw [hzero]
        norm_num
    · simp [entry, hadj]
  have hcost : (∑ k : Fin 5, cost G (c k) w) ≤ cost G (fun _ => false) w := by
    unfold cost row
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw.1 i)
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hentry i j) (hw.1 j)
  have hbest : 5 * best G w ≤ ∑ k : Fin 5, cost G (c k) w := by
    have h := sum_le_sum (s := (univ : Finset (Fin 5))) fun k _ => best_le G w (c k)
    simpa using h
  linarith

private lemma indep_weight_le_half {G : SimpleGraph V} {w : V → ℝ}
    (hw : w ∈ stdSimplex ℝ V) (hn : narrow G w)
    {I : Set V} (hI : G.IsIndepSet I) :
    (∑ i ∈ univ.filter (· ∈ I), w i) ≤ 1 / 2 := by
  let f : V → ℝ := fun i => if i ∈ I then 1 else -1
  have hf : ∀ i j, G.Adj i j → f i + f j ≤ 0 := by
    intro i j hij
    dsimp [f]
    split_ifs with hi hj
    · exact (hI hi hj hij.ne hij).elim
    · norm_num
    · norm_num
    · norm_num
  have hsum : ∑ i, w i * f i ≤ 0 := hn.1 f hf
  have hrel : 2 * (∑ i ∈ univ.filter (· ∈ I), w i) = (∑ i, w i) + ∑ i, w i * f i := by
    rw [sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp [f]
    split_ifs <;> ring
  linarith [hw.2]

private lemma row_le_half {G : SimpleGraph V} {w : V → ℝ}
    (hg : G.CliqueFree 3) (hw : w ∈ stdSimplex ℝ V) (hn : narrow G w) (v : V) :
    row G (fun _ => false) w v ≤ 1 / 2 := by
  have hI : G.IsIndepSet (G.neighborSet v) :=
    G.isIndepSet_neighborSet_of_triangleFree hg v
  have h := indep_weight_le_half hw hn hI
  have heq : row G (fun _ => false) w v = ∑ j ∈ univ.filter (· ∈ G.neighborSet v), w j := by
    unfold row entry
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    simp [mem_neighborSet]
  rw [heq]
  convert h

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V ≤ 7 →
    Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
    Function.Injective G.neighborSet →
    clebschHom G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 →
    ∀ w ∈ stdSimplex ℝ V,
      cost G (fun _ => false) w ≤ 43 / 250 →
      best G w ≤ 2 / 25

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    8 ≤ Fintype.card V →
    Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
    ¬ clebschHom G →
    ∀ w ∈ stdSimplex ℝ V, (∀ i, 0 < w i) →
      balanced G w → rigid G w → Function.Injective G.neighborSet →
      (∀ i, 4 / 25 < row G (fun _ => false) w i) →
      (∀ i, row G (fun _ => false) w i ≤ 1 / 2) →
      (∀ I : Set V, G.IsIndepSet I → (∑ i ∈ univ.filter (· ∈ I), w i) ≤ 1 / 2) →
      43 / 250 < cost G (fun _ => false) w →
      narrow G w → best G w ≤ 2 / 25

theorem main : H1 → H2 → H3 →
    OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1.H2 := by
  intro h1 h2 h3 V inst G hmax w hw hpos hbal hrig hinj hrow hnar
  change Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G at hmax
  change w ∈ stdSimplex ℝ V at hw
  change ∀ i, 0 < w i at hpos
  change balanced G w at hbal
  change rigid G w at hrig
  change Function.Injective G.neighborSet at hinj
  change ∀ i, 4 / 25 < row G (fun _ => false) w i at hrow
  change narrow G w at hnar
  change best G w ≤ 2 / 25
  by_cases hclebsch : clebschHom G
  · exact clebschHom_bound hw hnar.2.1 hclebsch
  by_cases hcard : Fintype.card V ≤ 7
  · exact (hclebsch (h1 V G hcard hmax hinj)).elim
  by_cases hcost : cost G (fun _ => false) w ≤ 43 / 250
  · exact h2 V G hmax.1 w hw hcost
  exact h3 V G (by omega) hmax hclebsch w hw hpos hbal hrig hinj hrow
    (fun i => row_le_half hmax.1 hw hnar i)
    (fun I hI => indep_weight_le_half hw hnar hI)
    (by linarith) hnar

end
end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1
