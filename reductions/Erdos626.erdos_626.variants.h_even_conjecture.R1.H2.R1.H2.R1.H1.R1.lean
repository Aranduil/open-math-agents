import OMAReductions.R_Erdos626_erdos_626_variants_h_even_conjecture_R1_H2_R1_H2_R1

/-!
Separate the girth-seven witness construction from the growth of the
orders at which witnesses are available. Induced restriction absorbs
a subpolynomial multiplicative gap in the orders.
-/

namespace OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph Filter
open scoped Topology

private theorem restrict_witness {n N : ℕ} (h : n ≤ N) (G : SimpleGraph (Fin N)) :
    ∃ H : SimpleGraph (Fin n), G.egirth ≤ H.egirth ∧ H.indepNum ≤ G.indepNum := by
  classical
  let f := Fin.castLEEmb h
  let H := G.comap f
  have contained : H ⊑ G := (SimpleGraph.Embedding.comap f G).isContained
  obtain ⟨S, hS⟩ := H.exists_isNIndepSet_indepNum
  have himage : G.IsIndepSet (↑(S.map f) : Set (Fin N)) := by
    intro u hu v hv hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    exact hS.isIndepSet ha hb (fun h => hne (congrArg f h))
  refine ⟨H,contained.egirth_le,?_⟩
  simpa only [Finset.card_map,hS.card_eq] using himage.card_le_indepNum

/-- Near-optimal witnesses are needed at arbitrarily large orders. -/
def H1 : Prop :=
  ∀ d > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
    ∃ G : SimpleGraph (Fin n), (6 : ℕ∞) < G.egirth ∧
      (G.indepNum : ℝ) ≤ (n : ℝ) ^ (3/4+d)

/-- When the good orders are unbounded, their forward gaps are subpolynomial
as a multiplicative factor. The witnessing orders need not be dyadic. -/
def H2 : Prop :=
  ∀ d > (0 : ℝ),
    let good (n : ℕ) : Prop :=
      ∃ G : SimpleGraph (Fin n), (6 : ℕ∞) < G.egirth ∧
        (G.indepNum : ℝ) ≤ (n : ℝ) ^ (3/4+d)
    (∃ᶠ n : ℕ in atTop, good n) →
      ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        ∃ N : ℕ, n ≤ N ∧ (N : ℝ) ≤ (n : ℝ) ^ (1+η) ∧ good N

theorem main : H1 → H2 → OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro sparse nearby d hd
  let δ : ℝ := d/2
  have hδ : 0 < δ := by positivity
  let a : ℝ := 3/4+δ
  have ha : 0 < a := by dsimp [a]; linarith
  let η : ℝ := δ/a
  have hη : 0 < η := div_pos hδ ha
  have expEq : (1+η)*a = 3/4+d := by
    dsimp [η]
    rw [add_mul,one_mul,div_mul_cancel₀ _ ha.ne']
    dsimp [a,δ]
    ring
  have all : ∀ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), (6 : ℕ∞) < G.egirth ∧
        (G.indepNum : ℝ) ≤ (n : ℝ)^(3/4+d) := by
    filter_upwards [nearby δ hδ (sparse δ hδ) η hη] with n hn
    obtain ⟨N,hnN,hN,G,hg,hα⟩ := hn
    obtain ⟨H,hgirth,hindep⟩ := restrict_witness hnN G
    refine ⟨H,hg.trans_le hgirth,?_⟩
    calc
      (H.indepNum : ℝ) ≤ G.indepNum := by exact_mod_cast hindep
      _ ≤ (N : ℝ)^a := hα
      _ ≤ ((n : ℝ)^(1+η))^a := Real.rpow_le_rpow (Nat.cast_nonneg N) hN ha.le
      _ = (n : ℝ)^(3/4+d) := by rw [← Real.rpow_mul (Nat.cast_nonneg n),expEq]
  have power : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ)<2)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using power.eventually all

end OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R1_H2_R1_H2_R1_H1_R1
