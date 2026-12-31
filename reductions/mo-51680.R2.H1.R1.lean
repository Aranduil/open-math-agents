import OMAReductions.R_mo_51680_R2
namespace OMA.R_mo_51680_R2_H1_R1
open scoped ComplexOrder InnerProductSpace ENNReal Matrix.Norms.L2Operator

lemma closed_bound (P : ℝ → Prop) (hm : Monotone P) (hc : IsClosed {r | P r}) :
    ∃ k : ℝ≥0∞, ∀ b : ℝ, 0 ≤ b → (k ≤ ENNReal.ofReal b ↔ P b) := by
  let S := {r : ℝ | 0 ≤ r ∧ P r}
  by_cases h : S.Nonempty
  · have hb : BddBelow S := ⟨0, fun _ hx => hx.1⟩
    have hm' : sInf S ∈ S := (isClosed_Ici.inter hc).csInf_mem h hb
    refine ⟨ENNReal.ofReal (sInf S), fun b h0 => ?_⟩
    rw [ENNReal.ofReal_le_ofReal_iff h0]
    exact ⟨fun he => hm he hm'.2, fun hp => csInf_le hb ⟨h0,hp⟩⟩
  · exact ⟨⊤, fun b h0 => ⟨fun he => (ENNReal.ofReal_ne_top (top_unique he)).elim,
      fun hp => (h ⟨b,h0,hp⟩).elim⟩⟩

lemma close_le {S : Set ℝ} {x y c : ℝ} (hx : x ∈ closure S)
    (h : ∀ a ∈ S, y ≤ a*c) : y ≤ x*c :=
  closure_minimal (t := {a : ℝ | y ≤ a*c}) (fun _ ha => h _ ha)
    (isClosed_le continuous_const (continuous_id.mul continuous_const)) hx

/- 所有满足自由性与小角估计的表示都有同一个最优常数，允许取无穷大。 -/
set_option maxHeartbeats 1600000 in
theorem optimal :
    ∃ k : ℝ≥0∞, ∀ b : ℝ, 0 ≤ b → (k ≤ ENNReal.ofReal b ↔
    ∀ {H B : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      (M : VonNeumannAlgebra H) (ξ : H),
    let A := M.toStarSubalgebra
    let t := fun a : A => inner ℂ ξ ((a:H →L[ℂ] H) ξ)
    (∀ a b : A, t (a*b)=t (b*a)) → (∀ a : A, t (star a*a)=0 → a=0) → t 1=1 →
    ∀ (D : VonNeumannAlgebra H) (hd : D.toStarSubalgebra ≤ A)
      (R : Bool → StarSubalgebra ℂ A),
    R false = (StarSubalgebra.inclusion hd).range →
    (∀ l : List (Bool × A), l.IsChain (fun x y => x.1 ≠ y.1) → l ≠ [] →
      (∀ x ∈ l, x.2 ∈ R x.1 ∧ t x.2 = 0) → t (l.map Prod.snd).prod = 0) →
    (∀ a : A, (a:H →L[ℂ] H) ∈ Set.centralizer (Set.centralizer
      (((iSup R).map A.subtype) : Set (H →L[ℂ] H)))) →
    ∀ (I : ℕ → Type) [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)] [∀ n,Nonempty (I n)]
      (φ : ∀ n, Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] D.toStarSubalgebra)
      (inc : ∀ {n m : ℕ}, n ≤ m → Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] Matrix (I m) (I m) ℂ),
    (∀ n m (h : n ≤ m) a, φ m (inc h a)=φ n a) →
    (∀ n q : ℕ, ∃ m, n ≤ m ∧ q ≤ Fintype.card (I m)) →
    (∀ a : D.toStarSubalgebra, (a : H →L[ℂ] H) ∈ Set.centralizer (Set.centralizer
      ((⨆ n, (D.toStarSubalgebra.subtype.comp (φ n)).range : StarSubalgebra ℂ (H →L[ℂ] H)) : Set _))) →
    (∀ p ∈ D, IsStarProjection p → p≠0 → ∃ q∈D, IsStarProjection q ∧ q≠0 ∧ q≠p ∧ q≤p) →
    ∀ (τ : B →ₚ[ℂ] ℂ) (j : B →⋆ₐ[ℂ] A), (∀ a, τ a=t (j a)) → (∀ a,j a ∈ R true) →
    ∀ (U : H →L[ℂ] H) (T : τ.GNS →L[ℂ] τ.GNS) (V : τ.GNS →ₗᵢ[ℂ] H),
    (∀ a, V (τ.toPreGNS a : τ.GNS) = (j a:H →L[ℂ] H) ξ) →
    (∀ x, U (V x)=V (T x)) → (∀ d ∈ D, Commute U d) →
    ∀ s : unitary B, τ (s:B)=0 → (s:B)*(s:B)=1 →
    ∀ c β : ℝ, 0 ≤ c → 0 < β → β ≤ 1 →
    (∀ q ∈ D, IsStarProjection q → inner ℂ ξ (q ξ) = (β:ℂ) →
      ∀ a ∈ M, q*a*q=a → ‖U*a-a*U‖ ≤ c*‖a‖) →
    ‖T*τ.gnsStarAlgHom (s:B)-τ.gnsStarAlgHom (s:B)*T‖ ≤ b*c) := by
  apply closed_bound
  · intro a b hab h H B _ _ _ _ _ _ M ξ A t ht hf ho D hd R hr hfree hg
      I _ _ _ φ inc hi hs hst hp τ j hj hj' U T V hv huv hu s h0 h2 c β hc hβ hβ' hcorner
    exact (h M ξ ht hf ho D hd R hr hfree hg I φ inc hi hs hst hp τ j hj hj'
      U T V hv huv hu s h0 h2 c β hc hβ hβ' hcorner).trans
        (mul_le_mul_of_nonneg_right hab hc)
  · apply isClosed_of_closure_subset
    intro b hb H B _ _ _ _ _ _ M ξ A t ht hf ho D hd R hr hfree hg
      I _ _ _ φ inc hi hs hst hp τ j hj hj' U T V hv huv hu s h0 h2 c β hc hβ hβ' hcorner
    refine close_le hb ?_
    intro x h
    exact h M ξ ht hf ho D hd R hr hfree hg I φ inc hi hs
      hst hp τ j hj hj' U T V hv huv hu s h0 h2 c β hc hβ hβ' hcorner


open ContinuousLinearMapWOT
def H1 : Prop := Classical.choose optimal ≤ ENNReal.ofReal 1040

def H2 : Prop := Classical.choose optimal ≤ ENNReal.ofReal 1040 →
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H) [Nontrivial M]
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ), (∀ a b : M.toStarSubalgebra, τ (a*b) = τ (b*a)) →
    (∀ C : ℝ, Continuous (fun a : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} =>
      τ ⟨a.val.toCLM,a.property.1⟩)) →
    (∀ a : M.toStarSubalgebra, τ (star a*a) = 0 → a = 0) → τ 1 = 1 →
    (∀ z∈M, z∈Set.centralizer (M : Set (H →L[ℂ] H)) → ∃ c : ℂ, z=c • (1 : H →L[ℂ] H)) →
    (∀ p∈M, IsStarProjection p → p≠0 →
      ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ q≠p ∧ q≤p) →
    ∀ (h : ℕ), 1 ≤ h → ∀ (Y : H →L[ℂ] H) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)),
    (∀ i j, X i j ∈ M) →
    let f := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin h => H)).symm.toContinuousLinearMap
    let π := PiLp.proj 2 (fun _ : Fin h => H) (𝕜 := ℂ)
    let D := f.comp (ContinuousLinearMap.pi (fun i => Y.comp (π i)))
    let B := f.comp (ContinuousLinearMap.pi (fun i => ∑ j : Fin h, (X i j).comp (π j)))
    ‖D*B-B*D‖ ≤ (3122 * sSup {r : ℝ | ∃ a : H →L[ℂ] H, a ∈ M ∧ ‖a‖ ≤ 1 ∧ r = ‖Y*a-a*Y‖}) * ‖B‖

theorem main : H1 → H2 → OMA.R_mo_51680_R2.H1 := by
  intro h k
  exact k h
end OMA.R_mo_51680_R2_H1_R1
