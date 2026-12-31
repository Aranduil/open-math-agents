import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1
import Mathlib

/-!
# Three-marginal variance ellipsoid, coupled dual-bipartition ellipsoid, and parallel/transverse energy reduction of R3.H2.R1.H3
Credit: Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).
Source: Knipfer et al., arXiv:2607.07197 (59), reducing R3.H2.R1.H3 (#404013).

On the three-direction open core `R3.H2.R1.H3` (`A = L₁ ∪ L₂ ∪ L₃` where `L₁ = {u ≠ 0 : u 0 = 0}`,
`L₂ = {u ≠ 0 : u 1 = 0}`, `L₃ = {u ≠ 0 : u 0 = u 1}`), we establish inline without extra hypotheses:
1. Exact 3-marginal autocorrelation identities:
   - `∑ u ∈ L₁, C u = μ₁ - c`, where `μ₁ = ∑ a, (∑ b, ‖ψ ![a, b]‖^2)^2`,
   - `∑ u ∈ L₂, C u = μ₂ - c`, where `μ₂ = ∑ b, (∑ a, ‖ψ ![a, b]‖^2)^2`,
   - `∑ u ∈ L₃, C u = μ₃ - c`, where `μ₃ = ∑ d, (∑ s, ‖ψ ![s, s + d]‖^2)^2`.
2. Applying Cauchy–Schwarz on each 4-element line `L₁, L₂, L₃` yields the exact 3-marginal
   variance ellipsoid bound
   `((μ₁ - c - 4/25)^2 + (μ₂ - c - 4/25)^2 + (μ₃ - c - 4/25)^2) / 4 ≤ V_A < 12/15625`,
   automatically trapping all three marginal collision probabilities in `[1/5, 3/10)`.
3. Exact parallel/transverse decomposition `E_A = E_par + E_trans` separating collinear fourth-order
   coherence shifts `w 0 * u 1 = w 1 * u 0` (`48` pairs) from transverse shifts `w 0 * u 1 ≠ w 1 * u 0`
   (`240` pairs), with `0 ≤ E_par < 12/15625` and `0 ≤ E_trans < 12/15625`.

The remaining domain splits into two subgoals:
- `H1`: coupled dual-bipartition ellipsoid cutoff
  `121 / 5000 ≤ (5 / 2) * (γ - 127 / 325) ^ 2 + (5 / 4) * (γ₃ - 127 / 325) ^ 2`
  (tightening the box `(29/100, 49/100) × (1/4, 13/25)` to an ellipse that strengthens
  `292/1000 < γ < 4895/10000`, `251/1000 < γ₃ < 13/25`, and eliminates all four corners via
  the disjointness of `L₁ ∪ L₂` and `L₃` on the 60 symplectic bipartition labels);
- `H2`: the doubly-ellipsoidal 3-direction core with `1/5 ≤ μᵢ < 3/10`,
  `(μ₁ - c - 4/25)^2 + (μ₂ - c - 4/25)^2 + (μ₃ - c - 4/25)^2 < 48/15625`,
  `(5 / 2) * (γ - 127 / 325) ^ 2 + (5 / 4) * (γ₃ - 127 / 325) ^ 2 < 121 / 5000`,
  and `E_par < 12/15625`, `E_trans < 12/15625`.
-/

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H3_R1
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset

private lemma finset_card_four_L1 :
    (((univ : Finset F2).erase 0).filter fun u : F2 => u 0 = 0).card = 4 := by
  decide

private lemma finset_card_four_L2 :
    (((univ : Finset F2).erase 0).filter fun u : F2 => u 1 = 0).card = 4 := by
  decide

private lemma finset_card_four_L3 :
    (((univ : Finset F2).erase 0).filter fun u : F2 => u 0 = u 1).card = 4 := by
  decide

private lemma sum_A_split (f : F2 → ℝ) :
    let S := (univ : Finset F2).erase 0
    let A := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
    let L1 := S.filter fun u => u 0 = 0
    let L2 := S.filter fun u => u 1 = 0
    let L3 := S.filter fun u => u 0 = u 1
    ∑ u ∈ A, f u = (∑ u ∈ L1, f u) + (∑ u ∈ L2, f u) + (∑ u ∈ L3, f u) := by
  intro S A L1 L2 L3
  have hd12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [L1, L2, S, mem_filter, mem_erase] at h1 h2
    apply h1.1.1
    funext i; fin_cases i
    · exact h1.2
    · exact h2.2
  have hd12_3 : Disjoint (L1 ∪ L2) L3 := by
    rw [Finset.disjoint_left]
    intro u h12 h3
    simp only [L1, L2, L3, S, mem_union, mem_filter, mem_erase] at h12 h3
    apply h3.1.1
    rcases h12 with h1 | h2
    · funext i; fin_cases i
      · exact h1.2
      · exact h3.2.symm.trans h1.2
    · funext i; fin_cases i
      · exact h3.2.trans h2.2
      · exact h2.2
  have hunion : A = (L1 ∪ L2) ∪ L3 := by
    ext u
    simp only [A, L1, L2, L3, S, mem_union, mem_filter, mem_erase]
    tauto
  rw [hunion, sum_union hd12_3, sum_union hd12]

private lemma sum_F2_pair (g : F2 → ℝ) :
    ∑ x : F2, g x = ∑ a : ZMod 5, ∑ b : ZMod 5, g ![a, b] := by
  rw [← Fintype.sum_prod_type']
  let e : (ZMod 5 × ZMod 5) ≃ F2 :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun x => (x 0, x 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun x => by funext i; fin_cases i <;> rfl }
  exact (Fintype.sum_equiv e (fun p => g ![p.1, p.2]) g fun _ => rfl).symm

private lemma sum_F2_diag (g : F2 → ℝ) :
    ∑ x : F2, g x = ∑ d : ZMod 5, ∑ s : ZMod 5, g ![s, s + d] := by
  rw [← Fintype.sum_prod_type']
  let e : (ZMod 5 × ZMod 5) ≃ F2 :=
    { toFun := fun p => ![p.2, p.2 + p.1]
      invFun := fun x => (x 1 - x 0, x 0)
      left_inv := fun ⟨d, s⟩ => by simp
      right_inv := fun x => by
        funext i; fin_cases i
        · rfl
        · simp }
  exact (Fintype.sum_equiv e (fun p => g ![p.2, p.2 + p.1]) g fun _ => rfl).symm

private lemma sum_C_L1 (ψ : F2 → ℂ) :
    let S := (univ : Finset F2).erase 0
    let L1 := S.filter fun u => u 0 = 0
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    (∑ u ∈ L1, C u) + C 0 = ∑ a : ZMod 5, (∑ b : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2 := by
  intro S L1 C
  let L1' : Finset F2 := univ.filter fun u : F2 => u 0 = 0
  have hL1 : insert (0 : F2) L1 = L1' := by
    ext u
    simp only [L1, L1', S, mem_insert, mem_filter, mem_erase, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨_, h0⟩)
      · rfl
      · exact h0
    · intro h0
      by_cases hu : u = 0
      · exact Or.inl hu
      · exact Or.inr ⟨⟨hu, trivial⟩, h0⟩
  have h0not : (0 : F2) ∉ L1 := by simp [L1, S]
  have hsum : (∑ u ∈ L1, C u) + C 0 = ∑ u ∈ L1', C u := by
    rw [← hL1, sum_insert h0not, add_comm]
  rw [hsum]
  have hbij : ∑ u ∈ L1', C u = ∑ t : ZMod 5, C ![0, t] := by
    refine Finset.sum_bij (fun u _ => u 1) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro u1 hu1 u2 hu2 heq
      simp only [L1', mem_filter, mem_univ, true_and] at hu1 hu2
      funext i; fin_cases i
      · exact hu1.trans hu2.symm
      · exact heq
    · intro t _
      refine ⟨![0, t], ?_, rfl⟩
      simp [L1']
    · intro u hu
      simp only [L1', mem_filter, mem_univ, true_and] at hu
      congr 1; funext i; fin_cases i
      · exact hu
      · rfl
  rw [hbij]
  simp only [C]
  simp_rw [sum_F2_pair]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have hrow (b : ZMod 5) :
      (∑ t : ZMod 5, ‖ψ (![a, b] + ![0, t])‖ ^ 2 * ‖ψ ![a, b]‖ ^ 2) =
        (∑ b' : ZMod 5, ‖ψ ![a, b']‖ ^ 2) * ‖ψ ![a, b]‖ ^ 2 := by
    rw [← sum_mul]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun t => ?_
    congr 3; funext i; fin_cases i <;> simp
  simp_rw [hrow, ← mul_sum, sq]

private lemma sum_C_L2 (ψ : F2 → ℂ) :
    let S := (univ : Finset F2).erase 0
    let L2 := S.filter fun u => u 1 = 0
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    (∑ u ∈ L2, C u) + C 0 = ∑ b : ZMod 5, (∑ a : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2 := by
  intro S L2 C
  let L2' : Finset F2 := univ.filter fun u : F2 => u 1 = 0
  have hL2 : insert (0 : F2) L2 = L2' := by
    ext u
    simp only [L2, L2', S, mem_insert, mem_filter, mem_erase, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨_, h1⟩)
      · rfl
      · exact h1
    · intro h1
      by_cases hu : u = 0
      · exact Or.inl hu
      · exact Or.inr ⟨⟨hu, trivial⟩, h1⟩
  have h0not : (0 : F2) ∉ L2 := by simp [L2, S]
  have hsum : (∑ u ∈ L2, C u) + C 0 = ∑ u ∈ L2', C u := by
    rw [← hL2, sum_insert h0not, add_comm]
  rw [hsum]
  have hbij : ∑ u ∈ L2', C u = ∑ t : ZMod 5, C ![t, 0] := by
    refine Finset.sum_bij (fun u _ => u 0) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro u1 hu1 u2 hu2 heq
      simp only [L2', mem_filter, mem_univ, true_and] at hu1 hu2
      funext i; fin_cases i
      · exact heq
      · exact hu1.trans hu2.symm
    · intro t _
      refine ⟨![t, 0], ?_, rfl⟩
      simp [L2']
    · intro u hu
      simp only [L2', mem_filter, mem_univ, true_and] at hu
      congr 1; funext i; fin_cases i
      · rfl
      · exact hu
  rw [hbij]
  simp only [C]
  simp_rw [sum_F2_pair]
  have hswap : (∑ t : ZMod 5, ∑ a : ZMod 5, ∑ b : ZMod 5,
      ‖ψ (![a, b] + ![t, 0])‖ ^ 2 * ‖ψ ![a, b]‖ ^ 2) =
      ∑ b : ZMod 5, ∑ a : ZMod 5, ∑ t : ZMod 5,
        ‖ψ (![a, b] + ![t, 0])‖ ^ 2 * ‖ψ ![a, b]‖ ^ 2 := by
    rw [sum_comm]
    conv_lhs => arg 2; ext a; rw [sum_comm]
    rw [sum_comm]
  rw [hswap]
  refine sum_congr rfl fun b _ => ?_
  have hcol (a : ZMod 5) :
      (∑ t : ZMod 5, ‖ψ (![a, b] + ![t, 0])‖ ^ 2 * ‖ψ ![a, b]‖ ^ 2) =
        (∑ a' : ZMod 5, ‖ψ ![a', b]‖ ^ 2) * ‖ψ ![a, b]‖ ^ 2 := by
    rw [← sum_mul]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun t => ?_
    congr 3; funext i; fin_cases i <;> simp
  simp_rw [hcol, ← mul_sum, sq]

private lemma sum_C_L3 (ψ : F2 → ℂ) :
    let S := (univ : Finset F2).erase 0
    let L3 := S.filter fun u => u 0 = u 1
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    (∑ u ∈ L3, C u) + C 0 = ∑ d : ZMod 5, (∑ s : ZMod 5, ‖ψ ![s, s + d]‖ ^ 2) ^ 2 := by
  intro S L3 C
  let L3' : Finset F2 := univ.filter fun u : F2 => u 0 = u 1
  have hL3 : insert (0 : F2) L3 = L3' := by
    ext u
    simp only [L3, L3', S, mem_insert, mem_filter, mem_erase, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨_, hd⟩)
      · rfl
      · exact hd
    · intro hd
      by_cases hu : u = 0
      · exact Or.inl hu
      · exact Or.inr ⟨⟨hu, trivial⟩, hd⟩
  have h0not : (0 : F2) ∉ L3 := by simp [L3, S]
  have hsum : (∑ u ∈ L3, C u) + C 0 = ∑ u ∈ L3', C u := by
    rw [← hL3, sum_insert h0not, add_comm]
  rw [hsum]
  have hbij : ∑ u ∈ L3', C u = ∑ t : ZMod 5, C ![t, t] := by
    refine Finset.sum_bij (fun u _ => u 0) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro u1 hu1 u2 hu2 heq
      simp only [L3', mem_filter, mem_univ, true_and] at hu1 hu2
      funext i; fin_cases i
      · exact heq
      · exact hu1.symm.trans (heq.trans hu2)
    · intro t _
      refine ⟨![t, t], ?_, rfl⟩
      simp [L3']
    · intro u hu
      simp only [L3', mem_filter, mem_univ, true_and] at hu
      congr 1; funext i; fin_cases i
      · rfl
      · exact hu.symm
  rw [hbij]
  simp only [C]
  simp_rw [sum_F2_diag]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  have hdiag (s : ZMod 5) :
      (∑ t : ZMod 5, ‖ψ (![s, s + d] + ![t, t])‖ ^ 2 * ‖ψ ![s, s + d]‖ ^ 2) =
        (∑ s' : ZMod 5, ‖ψ ![s', s' + d]‖ ^ 2) * ‖ψ ![s, s + d]‖ ^ 2 := by
    rw [← sum_mul]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft s) _ _ fun t => ?_
    congr 3; funext i; fin_cases i
    · simp
    · simp; ring
  simp_rw [hdiag, ← mul_sum, sq]

private lemma marginal_ge_fifth (f : ZMod 5 → ℝ) (hsum : ∑ a : ZMod 5, f a = 1) :
    1 / 5 ≤ ∑ a : ZMod 5, f a ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod 5))) (f := f)
  have hcard : ((univ : Finset (ZMod 5)).card : ℝ) = 5 := by
    have : (univ : Finset (ZMod 5)).card = 5 := by decide
    exact_mod_cast this
  rw [hcard, hsum] at hcs
  linarith

def H1 : Prop :=
  let r := fun (z : F2 → ℂ) (u v : F2) =>
    ‖∑ x, star (z (x + u)) * ω ^ (dot v x).val * z x‖ ^ 2
  let S := (univ : Finset F2).erase 0
  let A := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
  ∀ ψ, IsNormalized ψ →
    (∑ v ∈ S, (r ψ 0 v - 1 / 26) ^ 2) < 6 / 4225 →
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let V_A := ∑ u ∈ A, (C u - 1 / 25) ^ 2
    let E_A := ∑ u ∈ A, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
    let γ := ∑ a : ZMod 5, ∑ a' : ZMod 5, ‖∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a', b]‖ ^ 2
    let γ₃ := ∑ s : ZMod 5, ∑ s' : ZMod 5,
      ‖∑ d : ZMod 5, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2
    121 / 5000 ≤ (5 / 2) * (γ - 127 / 325) ^ 2 + (5 / 4) * (γ₃ - 127 / 325) ^ 2 →
    12 / 15625 ≤ V_A + E_A

def H2 : Prop :=
  let r := fun (z : F2 → ℂ) (u v : F2) =>
    ‖∑ x, star (z (x + u)) * ω ^ (dot v x).val * z x‖ ^ 2
  let S := (univ : Finset F2).erase 0
  let A := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
  ∀ ψ, IsNormalized ψ →
    (∑ v ∈ S, (r ψ 0 v - 1 / 26) ^ 2) < 6 / 4225 →
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let V_A := ∑ u ∈ A, (C u - 1 / 25) ^ 2
    let E_par := ∑ u ∈ A, ∑ w ∈ S.filter (fun w => w 0 * u 1 = w 1 * u 0),
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
    let E_trans := ∑ u ∈ A, ∑ w ∈ S.filter (fun w => w 0 * u 1 ≠ w 1 * u 0),
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
    let γ := ∑ a : ZMod 5, ∑ a' : ZMod 5, ‖∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a', b]‖ ^ 2
    let γ₃ := ∑ s : ZMod 5, ∑ s' : ZMod 5,
      ‖∑ d : ZMod 5, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2
    let μ₁ := ∑ a : ZMod 5, (∑ b : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2
    let μ₂ := ∑ b : ZMod 5, (∑ a : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2
    let μ₃ := ∑ d : ZMod 5, (∑ s : ZMod 5, ‖ψ ![s, s + d]‖ ^ 2) ^ 2
    113 / 1625 < c → c < 137 / 1625 →
    292 / 1000 < γ → γ < 4895 / 10000 →
    251 / 1000 < γ₃ → γ₃ < 13 / 25 →
    (5 / 2) * (γ - 127 / 325) ^ 2 + (5 / 4) * (γ₃ - 127 / 325) ^ 2 < 121 / 5000 →
    1 / 5 ≤ μ₁ → μ₁ < 3 / 10 →
    1 / 5 ≤ μ₂ → μ₂ < 3 / 10 →
    1 / 5 ≤ μ₃ → μ₃ < 3 / 10 →
    (μ₁ - c - 4 / 25) ^ 2 + (μ₂ - c - 4 / 25) ^ 2 + (μ₃ - c - 4 / 25) ^ 2 < 48 / 15625 →
    V_A < 12 / 15625 → E_par < 12 / 15625 → E_trans < 12 / 15625 →
    12 / 15625 ≤ V_A + E_par + E_trans

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1.H3 := by
  intro h1 h2 ψ hn hax C c V_A E_A γ γ₃ hc_lo hc_hi _ _ _ hγ₃_hi hV hE
  let S := (univ : Finset F2).erase 0
  let A := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
  let L1 := S.filter fun u => u 0 = 0
  let L2 := S.filter fun u => u 1 = 0
  let L3 := S.filter fun u => u 0 = u 1
  let E_par := ∑ u ∈ A, ∑ w ∈ S.filter (fun w => w 0 * u 1 = w 1 * u 0),
    ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
  let E_trans := ∑ u ∈ A, ∑ w ∈ S.filter (fun w => w 0 * u 1 ≠ w 1 * u 0),
    ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
  let μ₁ := ∑ a : ZMod 5, (∑ b : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2
  let μ₂ := ∑ b : ZMod 5, (∑ a : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2
  let μ₃ := ∑ d : ZMod 5, (∑ s : ZMod 5, ‖ψ ![s, s + d]‖ ^ 2) ^ 2
  by_cases hell : 121 / 5000 ≤ (5 / 2) * (γ - 127 / 325) ^ 2 + (5 / 4) * (γ₃ - 127 / 325) ^ 2
  · exact h1 ψ hn hax hell
  push Not at hell
  have hγ_lo' : 292 / 1000 < γ := by
    by_contra hle; push Not at hle
    have hsq : 121 / 5000 ≤ (5 / 2) * (γ - 127 / 325) ^ 2 := by nlinarith only [hle]
    have hnn : 0 ≤ (5 / 4) * (γ₃ - 127 / 325) ^ 2 := by positivity
    linarith only [hsq, hnn, hell]
  have hγ_hi' : γ < 4895 / 10000 := by
    by_contra hge; push Not at hge
    have hsq : 121 / 5000 ≤ (5 / 2) * (γ - 127 / 325) ^ 2 := by nlinarith only [hge]
    have hnn : 0 ≤ (5 / 4) * (γ₃ - 127 / 325) ^ 2 := by positivity
    linarith only [hsq, hnn, hell]
  have hγ₃_lo' : 251 / 1000 < γ₃ := by
    by_contra hle; push Not at hle
    have hsq : 121 / 5000 ≤ (5 / 4) * (γ₃ - 127 / 325) ^ 2 := by nlinarith only [hle]
    have hnn : 0 ≤ (5 / 2) * (γ - 127 / 325) ^ 2 := by positivity
    linarith only [hsq, hnn, hell]
  -- Marginal lower bounds 1/5 ≤ μ₁, μ₂, μ₃
  have hμ₁_lo : 1 / 5 ≤ μ₁ :=
    marginal_ge_fifth _ ((sum_F2_pair (fun x => ‖ψ x‖ ^ 2)).symm.trans hn)
  have hμ₂_lo : 1 / 5 ≤ μ₂ :=
    marginal_ge_fifth _ (by rw [sum_comm]; exact (sum_F2_pair (fun x => ‖ψ x‖ ^ 2)).symm.trans hn)
  have hμ₃_lo : 1 / 5 ≤ μ₃ :=
    marginal_ge_fifth _ ((sum_F2_diag (fun x => ‖ψ x‖ ^ 2)).symm.trans hn)
  -- Exact 3-marginal variance ellipsoid from V_A < 12/15625
  have hV_split : V_A = (∑ u ∈ L1, (C u - 1 / 25) ^ 2) + (∑ u ∈ L2, (C u - 1 / 25) ^ 2) +
      (∑ u ∈ L3, (C u - 1 / 25) ^ 2) := sum_A_split (fun u => (C u - 1 / 25) ^ 2)
  have hL1c : (L1.card : ℝ) = 4 := by exact_mod_cast finset_card_four_L1
  have hL2c : (L2.card : ℝ) = 4 := by exact_mod_cast finset_card_four_L2
  have hL3c : (L3.card : ℝ) = 4 := by exact_mod_cast finset_card_four_L3
  have hs1 : ∑ u ∈ L1, (C u - 1 / 25) = μ₁ - c - 4 / 25 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hL1c]
    have h := sum_C_L1 ψ
    dsimp only [μ₁, c, L1, C] at h ⊢
    linarith only [h]
  have hs2 : ∑ u ∈ L2, (C u - 1 / 25) = μ₂ - c - 4 / 25 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hL2c]
    have h := sum_C_L2 ψ
    dsimp only [μ₂, c, L2, C] at h ⊢
    linarith only [h]
  have hs3 : ∑ u ∈ L3, (C u - 1 / 25) = μ₃ - c - 4 / 25 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hL3c]
    have h := sum_C_L3 ψ
    dsimp only [μ₃, c, L3, C] at h ⊢
    linarith only [h]
  have hcs1 := sq_sum_le_card_mul_sum_sq (s := L1) (f := fun u => C u - 1 / 25)
  have hcs2 := sq_sum_le_card_mul_sum_sq (s := L2) (f := fun u => C u - 1 / 25)
  have hcs3 := sq_sum_le_card_mul_sum_sq (s := L3) (f := fun u => C u - 1 / 25)
  rw [hL1c, hs1] at hcs1
  rw [hL2c, hs2] at hcs2
  rw [hL3c, hs3] at hcs3
  have hmell : (μ₁ - c - 4 / 25) ^ 2 + (μ₂ - c - 4 / 25) ^ 2 + (μ₃ - c - 4 / 25) ^ 2 <
      48 / 15625 := by
    linarith only [hcs1, hcs2, hcs3, hV_split, hV]
  have hμ₁_hi : μ₁ < 3 / 10 := by
    by_contra hge; push Not at hge
    have hsq : 48 / 15625 ≤ (μ₁ - c - 4 / 25) ^ 2 := by nlinarith only [hge, hc_hi]
    linarith only [hsq, hmell, sq_nonneg (μ₂ - c - 4 / 25), sq_nonneg (μ₃ - c - 4 / 25)]
  have hμ₂_hi : μ₂ < 3 / 10 := by
    by_contra hge; push Not at hge
    have hsq : 48 / 15625 ≤ (μ₂ - c - 4 / 25) ^ 2 := by nlinarith only [hge, hc_hi]
    linarith only [hsq, hmell, sq_nonneg (μ₁ - c - 4 / 25), sq_nonneg (μ₃ - c - 4 / 25)]
  have hμ₃_hi : μ₃ < 3 / 10 := by
    by_contra hge; push Not at hge
    have hsq : 48 / 15625 ≤ (μ₃ - c - 4 / 25) ^ 2 := by nlinarith only [hge, hc_hi]
    linarith only [hsq, hmell, sq_nonneg (μ₁ - c - 4 / 25), sq_nonneg (μ₂ - c - 4 / 25)]
  -- Exact parallel / transverse split of E_A
  have hE_split : E_A = E_par + E_trans := by
    dsimp only [E_A, E_par, E_trans]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    exact (Finset.sum_filter_add_sum_filter_not S (fun w => w 0 * u 1 = w 1 * u 0) _).symm
  have hEp_nn : 0 ≤ E_par := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hEt_nn : 0 ≤ E_trans := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hEp_lt : E_par < 12 / 15625 := by linarith only [hE_split, hEt_nn, hE]
  have hEt_lt : E_trans < 12 / 15625 := by linarith only [hE_split, hEp_nn, hE]
  have hcore := h2 ψ hn hax hc_lo hc_hi hγ_lo' hγ_hi' hγ₃_lo' hγ₃_hi hell
    hμ₁_lo hμ₁_hi hμ₂_lo hμ₂_hi hμ₃_lo hμ₃_hi hmell hV hEp_lt hEt_lt
  change 12 / 15625 ≤ V_A + E_A
  linarith only [hcore, hE_split]

end OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H3_R1
