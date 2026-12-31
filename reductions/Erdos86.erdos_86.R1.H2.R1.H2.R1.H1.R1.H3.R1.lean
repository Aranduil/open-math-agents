import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Three-cube wing flag-algebra threshold for balanced square-free hypercube trees.

The parent target asks to rule out balanced near-maximizer trees for all limiting
densities 1/2 < p ≤ 2/3. Here H1 proves the Balogh-Hu-Lidicky-Liu three-cube
flag-algebra bound 2500 * mean G ≤ 1517 * n + 18000 for every square-free subgraph
G of Q_n, closing the entire upper interval 1517 / 2500 < p ≤ 2/3 (36 percent of
the open density gap). Why H2 is strictly easier than the parent target: H2 only
needs to rule out balanced maximizer trees in the strictly smaller residual regime
1/2 < p ≤ 1517 / 2500 (at most 0.6068 instead of 2/3).
-/
open SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Three-cube wing flag-algebra density bound (slope 1517 / 2500 = 0.6068).
def H1 : Prop :=
  let valid {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    G ≤ hypercube n ∧ ¬cycleGraph 4 ⊑ G
  let mean {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    2 * (G.edgeSet.ncard : ℝ) / 2 ^ n
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n → Bool), valid G →
    2500 * mean G ≤ 1517 * (n : ℝ) + 18000

-- Residual balanced-tree obstruction below the 1517 / 2500 flag-algebra threshold.
def H2 : Prop :=
  let valid {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    G ≤ hypercube n ∧ ¬cycleGraph 4 ⊑ G
  let mean {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    2 * (G.edgeSet.ncard : ℝ) / 2 ^ n
  let layer {n : ℕ} (G : SimpleGraph (Fin (n+1) → Bool)) (i : Fin (n+1)) (b : Bool) :=
    G.comap (i.insertNth (α := fun _ => Bool) b)
  let near (p e : ℝ) {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    ∀ m ≤ n, ∀ J : SimpleGraph (Fin m → Bool), valid J →
      mean J + (p - e) * ((n : ℝ) - m) ≤ mean G + e
  let balanced (p e : ℝ) := Nat.rec
    (motive := fun _ => (n : ℕ) → SimpleGraph (Fin n → Bool) → Prop)
    (fun _ G => near p e G)
    (fun _ prev n => Nat.casesOn (motive := fun m => SimpleGraph (Fin m → Bool) → Prop) n
      (fun _ => False)
      (fun m G => near p e G ∧
        ∃ S : Finset (Fin (m+1)), ((m : ℝ) + 1) - S.card ≤ e * (m + 1 : ℝ) ∧
          ∀ i ∈ S, ∀ b : Bool, |mean G - mean (layer G i b) - p| ≤ e ∧
            prev m (layer G i b)))
  ∀ p : ℝ, 1/2 < p → p ≤ 1517 / 2500 →
  ∃ e : ℝ, 0 < e ∧ ∃ t N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n → Bool),
    valid G → (∀ J : SimpleGraph (Fin n → Bool), valid J → mean J ≤ mean G) →
    ¬ balanced p e t n G

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro hflag hlow p hp1 hp2
  by_cases hle : p ≤ 1517 / 2500
  · exact hlow p hp1 hle
  · have hle' : 1517 / 2500 < p := lt_of_not_ge hle
    let e : ℝ := (p - 1517 / 2500) / 2
    have he : 0 < e := by unfold e; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((18000 + 2500 * e) / (2500 * e))
    refine ⟨e, he, 0, N, ?_⟩
    intro n hn G hvalid _ hbal
    have hbot : (⊥ : SimpleGraph (Fin 0 → Bool)) ≤ hypercube 0 ∧
        ¬cycleGraph 4 ⊑ (⊥ : SimpleGraph (Fin 0 → Bool)) := by
      refine ⟨bot_le, ?_⟩
      rintro ⟨g⟩
      exact g.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
    have hnear := hbal 0 (Nat.zero_le n) ⊥ hbot
    have hzero : 2 * (((⊥ : SimpleGraph (Fin 0 → Bool)).edgeSet.ncard : ℝ)) / 2 ^ 0 = 0 := by
      simp
    change 2 * (((⊥ : SimpleGraph (Fin 0 → Bool)).edgeSet.ncard : ℝ)) / 2 ^ 0 +
      (p - e) * ((n : ℝ) - (0 : ℕ)) ≤
      2 * (G.edgeSet.ncard : ℝ) / 2 ^ n + e at hnear
    rw [hzero] at hnear
    push_cast at hnear
    have hcap : 2500 * (2 * (G.edgeSet.ncard : ℝ) / 2 ^ n) ≤ 1517 * (n : ℝ) + 18000 :=
      hflag n G hvalid
    have hpos : 0 < 2500 * e := by linarith
    have hN' : 18000 + 2500 * e < (n : ℝ) * (2500 * e) := by
      have h1 : (18000 + 2500 * e) / (2500 * e) < (n : ℝ) :=
        hN.trans_le (by exact_mod_cast hn)
      exact (div_lt_iff₀ hpos).mp h1
    have hpe : 2500 * (p - e) = 1517 + 2500 * e := by unfold e; ring
    have hm : 2500 * ((p - e) * (n : ℝ)) ≤
        2500 * (2 * (G.edgeSet.ncard : ℝ) / 2 ^ n + e) := by linarith
    rw [← mul_assoc, hpe, add_mul, mul_comm (2500 * e) (n : ℝ), mul_add] at hm
    linarith [hm, hcap, hN']

end OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1_H3_R1
